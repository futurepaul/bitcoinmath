module

public import RhoFloor.Secp256k1
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Finset.Interval

/-!
# Algebraic Scrambling Floor for Bitcoin's `secp256k1` (Lange–Winterhof Polynomial Degree & Arithmetic Depth)

This module proves our **first unconditional, non-generic exponential lower bound** on Bitcoin's
exact curve `secp256k1` — removing the Generic Group Model blindfold completely and working directly
with the raw affine coordinates `(x, y) ∈ 𝔽_p × 𝔽_p` of `y² = x³ + 7`:

1. **Curve Reduction (`eval_reduce_eq`, `two_mul_natDegree_reduceA_le`, `two_mul_natDegree_reduceB_le`):**
   Every bivariate polynomial `P ∈ 𝔽_p[X, Y]` agrees on all points of `y² = x³ + 7` with
   `A(X) + Y * B(X)` where `2 * deg A ≤ 3 * totalDegree P` and `2 * deg B ≤ 3 * totalDegree P`.

2. **Exact Rational Doubling on `secp256k1` (`secp256k1_double_coords`):**
   For every affine point `(x, y)` on `y² = x³ + 7` with `y ≠ 0`,
   `x(2P) = (x⁴ - 56x) / (4(x³ + 7))` and `y(2P) = y * (x⁶ + 140x³ - 392) / (8(x³ + 7)²)`.

3. **Unconditional Exponential Polynomial Degree Floor (`secp256k1_exact_poly_degree_ge`,
   `secp256k1_exact_poly_degree_gt_2pow251`):**
   Every bivariate polynomial `P ∈ 𝔽_p[X, Y]` computing exact `secp256k1` ECDLP (`P(x_k, y_k) = k mod p`
   for `1 ≤ k < n`) satisfies `n ≤ 24 * P.totalDegree + 31`, hence **`2 ^ 251 < P.totalDegree`**.
   Critically, the proof relies on `(n : ZMod p) ≠ 0` (`0 < n < p`, i.e., non-anomalousness):
   on an anomalous curve `n = p`, the wraparound discrepancy `(n : ZMod p) / 2` vanishes!

4. **Partial-Approximation Polynomial Degree Floor (`secp256k1_partial_poly_degree_gt_2pow249`):**
   Even if `P ∈ 𝔽_p[X, Y]` only agrees with `secp256k1` ECDLP on at least `7/8` of the non-zero
   points of `⟨G⟩`, it *still* requires **`2 ^ 249 < P.totalDegree`**.

5. **Unconditional Arithmetic Circuit Depth Floor (`secp256k1_exact_arith_depth_ge_252`,
   `secp256k1_partial_arith_depth_ge_250`):**
   Every fan-in-2 arithmetic circuit over `𝔽_p` (`+`, `-`, `*`, constants) computing exact
   `secp256k1` ECDLP must have depth **at least 252** (and **at least 250** even to succeed on
   `7/8` of keys).
-/

@[expose] public section

namespace RhoFloor.AlgebraicFloor

open RhoFloor.Secp256k1
open scoped Polynomial

/-! ## 1. Field & curve arithmetic helpers for `secp256k1` -/

private theorem two_ne_zero_p : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have hgt : 2 < p := by decide
  omega

private theorem seven_ne_zero_p : (7 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 7 := (ZMod.natCast_eq_zero_iff 7 p).mp h
  have hle : p ≤ 7 := Nat.le_of_dvd (by decide) hdvd
  have hgt : 7 < p := by decide
  omega

private theorem neg63_ne_zero_p : (-63 : ZMod p) ≠ 0 := by
  intro h
  have h63 : (63 : ZMod p) = 0 := by simpa using neg_eq_zero.mp h
  have hdvd : p ∣ 63 := (ZMod.natCast_eq_zero_iff 63 p).mp h63
  have hle : p ≤ 63 := Nat.le_of_dvd (by decide) hdvd
  have hgt : 63 < p := by decide
  omega

private theorem neg1323_ne_zero_p : (-1323 : ZMod p) ≠ 0 := by
  intro h
  have h1323 : (1323 : ZMod p) = 0 := by simpa using neg_eq_zero.mp h
  have hdvd : p ∣ 1323 := (ZMod.natCast_eq_zero_iff 1323 p).mp h1323
  have hle : p ≤ 1323 := Nat.le_of_dvd (by decide) hdvd
  have hgt : 1323 < p := by decide
  omega

private theorem n_lt_p : n < p := by decide

/-- Non-anomalous key fact: `(n : ZMod p) ≠ 0` because `0 < n < p` (would fail if `n = p`!). -/
theorem n_ne_zero_mod_p : (n : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ n := (ZMod.natCast_eq_zero_iff n p).mp h
  have hle : p ≤ n := Nat.le_of_dvd n_prime.pos hdvd
  have hlt : n < p := n_lt_p
  omega

private theorem secp_a₁ : affCurve.a₁ = 0 := rfl
private theorem secp_a₂ : affCurve.a₂ = 0 := rfl
private theorem secp_a₃ : affCurve.a₃ = 0 := rfl
private theorem secp_a₄ : affCurve.a₄ = 0 := rfl
private theorem secp_a₆ : affCurve.a₆ = 7 := rfl

private theorem secp_negY (x y : ZMod p) : affCurve.negY x y = -y := by
  simp [WeierstrassCurve.Affine.negY, secp_a₁, secp_a₃]

private theorem secp_equation_iff (x y : ZMod p) :
    affCurve.Equation x y ↔ y ^ 2 = x ^ 3 + 7 := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [secp_a₁, secp_a₂, secp_a₃, secp_a₄, secp_a₆]

/-! ## 2. Exact rational doubling formulas on `y² = x³ + 7` -/

/-- Exact rational doubling formula on Bitcoin's `secp256k1` (`y² = x³ + 7` over `𝔽_p`):
for any affine point `P = (x, y)` with `y ≠ 0`, `2 • P` is affine with coordinates
`x₂ = (x⁴ - 56x) / (4(x³ + 7))` and `y₂ = y * (x⁶ + 140x³ - 392) / (8(x³ + 7)²)`. -/
theorem secp256k1_double_coords {x y : ZMod p} (hns : affCurve.Nonsingular x y) (hy : y ≠ 0) :
    ∃ hns₂ : affCurve.Nonsingular
      ((x ^ 4 - 56 * x) / (4 * (x ^ 3 + 7)))
      (y * ((x ^ 6 + 140 * x ^ 3 - 392) / (8 * (x ^ 3 + 7) ^ 2))),
      (2 : ℕ) • WeierstrassCurve.Affine.Point.some x y hns =
        WeierstrassCurve.Affine.Point.some
          ((x ^ 4 - 56 * x) / (4 * (x ^ 3 + 7)))
          (y * ((x ^ 6 + 140 * x ^ 3 - 392) / (8 * (x ^ 3 + 7) ^ 2)))
          hns₂ := by
  have heq : y ^ 2 = x ^ 3 + 7 := (secp_equation_iff x y).mp hns.1
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_p
  have hy_neg : y ≠ affCurve.negY x y := by
    rw [secp_negY]
    intro h
    have : 2 * y = 0 := by linear_combination h
    exact (mul_ne_zero h2 hy) this
  have hcube : x ^ 3 + 7 ≠ 0 := heq ▸ pow_ne_zero 2 hy
  have h2y : 2 * y ≠ 0 := mul_ne_zero h2 hy
  have h4c : 4 * (x ^ 3 + 7) ≠ 0 := mul_ne_zero (by show (2 : ZMod p) * 2 ≠ 0; exact mul_ne_zero h2 h2) hcube
  have h8c2 : 8 * (x ^ 3 + 7) ^ 2 ≠ 0 :=
    mul_ne_zero (by show (2 : ZMod p) ^ 3 ≠ 0; exact pow_ne_zero 3 h2) (pow_ne_zero 2 hcube)
  have hadd : (2 : ℕ) • WeierstrassCurve.Affine.Point.some x y hns =
      WeierstrassCurve.Affine.Point.some
        (affCurve.addX x x (affCurve.slope x x y y))
        (affCurve.addY x x y (affCurve.slope x x y y))
        (affCurve.nonsingular_add hns hns (fun h => hy_neg h.2)) := by
    rw [two_nsmul, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_neg]
  have hsl : affCurve.slope x x y y = 3 * x ^ 2 / (2 * y) := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_neg, secp_negY, secp_a₁, secp_a₂, secp_a₄]
    congr 1 <;> ring
  have hx₂ : affCurve.addX x x (affCurve.slope x x y y) =
      (x ^ 4 - 56 * x) / (4 * (x ^ 3 + 7)) := by
    rw [hsl, WeierstrassCurve.Affine.addX, secp_a₁, secp_a₂]
    apply mul_right_cancel₀ h4c
    rw [div_mul_cancel₀ _ h4c]
    have hsq : (3 * x ^ 2 / (2 * y)) ^ 2 * (4 * (x ^ 3 + 7)) = 9 * x ^ 4 := by
      rw [← heq, div_pow]
      have h4y2 : (2 * y) ^ 2 = 4 * y ^ 2 := by ring
      rw [← h4y2, div_mul_cancel₀ _ (pow_ne_zero 2 h2y)]
      ring
    linear_combination hsq
  have hy₂ : affCurve.addY x x y (affCurve.slope x x y y) =
      y * ((x ^ 6 + 140 * x ^ 3 - 392) / (8 * (x ^ 3 + 7) ^ 2)) := by
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, secp_negY, hx₂, hsl]
    apply mul_right_cancel₀ h8c2
    rw [mul_assoc, div_mul_cancel₀ _ h8c2]
    have h4x₂ : (x ^ 4 - 56 * x) / (4 * (x ^ 3 + 7)) * (4 * (x ^ 3 + 7)) = x ^ 4 - 56 * x :=
      div_mul_cancel₀ _ h4c
    have hterm : 3 * x ^ 2 / (2 * y) * ((x ^ 4 - 56 * x) / (4 * (x ^ 3 + 7)) - x) *
        (8 * (x ^ 3 + 7) ^ 2) =
        3 * x ^ 2 * y * ((x ^ 4 - 56 * x) - 4 * (x ^ 3 + 7) * x) := by
      have h8 : 8 * (x ^ 3 + 7) ^ 2 = (2 * y) * y * (4 * (x ^ 3 + 7)) := by
        linear_combination -8 * (x ^ 3 + 7) * heq
      rw [h8]
      have hdiv1 : 3 * x ^ 2 / (2 * y) * (2 * y) = 3 * x ^ 2 := div_mul_cancel₀ _ h2y
      calc 3 * x ^ 2 / (2 * y) * ((x ^ 4 - 56 * x) / (4 * (x ^ 3 + 7)) - x) *
            (2 * y * y * (4 * (x ^ 3 + 7)))
          = (3 * x ^ 2 / (2 * y) * (2 * y)) * y *
              (((x ^ 4 - 56 * x) / (4 * (x ^ 3 + 7)) * (4 * (x ^ 3 + 7))) -
                x * (4 * (x ^ 3 + 7))) := by ring
        _ = 3 * x ^ 2 * y * ((x ^ 4 - 56 * x) - 4 * (x ^ 3 + 7) * x) := by
            rw [hdiv1, h4x₂]; ring
    linear_combination -hterm
  have hns₂ : affCurve.Nonsingular
      ((x ^ 4 - 56 * x) / (4 * (x ^ 3 + 7)))
      (y * ((x ^ 6 + 140 * x ^ 3 - 392) / (8 * (x ^ 3 + 7) ^ 2))) := by
    rw [← hx₂, ← hy₂]
    exact affCurve.nonsingular_add hns hns (fun h => hy_neg h.2)
  refine ⟨hns₂, ?_⟩
  rw [hadd]
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  exact ⟨hx₂, hy₂⟩

/-! ## 3. Canonical affine coordinates `(ptX k, ptY k)` of `k • G` for `1 ≤ k < n` -/

/-- `X`-coordinate of `k • G` on `secp256k1` (and `0` if `k • G = 0`). -/
noncomputable def ptX (k : ℕ) : ZMod p :=
  match k • G with
  | 0 => 0
  | .some x _ _ => x

/-- `Y`-coordinate of `k • G` on `secp256k1` (and `0` if `k • G = 0`). -/
noncomputable def ptY (k : ℕ) : ZMod p :=
  match k • G with
  | 0 => 0
  | .some _ y _ => y

private theorem nsmul_G_ne_zero {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) : k • G ≠ 0 := by
  intro h0
  have hsub : ((k : ZMod n) • gen).1 = 0 := by
    rw [zmod_smul_gen_val, ZMod.val_natCast, Nat.mod_eq_of_lt hkn]
    exact h0
  have hgen0 : (k : ZMod n) • gen = 0 := Subtype.ext hsub
  have hk0 : (k : ZMod n) = 0 := by
    have := smul_gen_bijective.1 (hgen0.trans (zero_smul (ZMod n) gen).symm)
    exact this
  have hdvd : n ∣ k := (ZMod.natCast_eq_zero_iff k n).mp hk0
  have hle : n ≤ k := Nat.le_of_dvd (by omega) hdvd
  omega

/-- Every `k • G` (`1 ≤ k < n`) is an affine point `(ptX k, ptY k)` with `ptY k ≠ 0` and
`(ptY k) ^ 2 = (ptX k) ^ 3 + 7`. -/
theorem pt_spec {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    ∃ hns : affCurve.Nonsingular (ptX k) (ptY k),
      k • G = WeierstrassCurve.Affine.Point.some (ptX k) (ptY k) hns ∧
      ptY k ≠ 0 ∧ (ptY k) ^ 2 = (ptX k) ^ 3 + 7 := by
  have hne : k • G ≠ 0 := nsmul_G_ne_zero hk1 hkn
  cases hP : k • G with
  | zero => exact absurd hP hne
  | some x y hns =>
    have hx : ptX k = x := by simp [ptX, hP]
    have hy : ptY k = y := by simp [ptY, hP]
    subst hx; subst hy
    have hy0 : ptY k ≠ 0 := by
      intro h0
      have h2G : (2 : ℕ) • (k • G) = 0 := by
        rw [hP, two_nsmul]
        apply WeierstrassCurve.Affine.Point.add_self_of_Y_eq
        rw [secp_negY, h0, neg_zero]
      rw [← mul_nsmul'] at h2G
      have hsub : ((2 * k : ℕ) : ZMod n) • gen = 0 := by
        ext
        rw [zmod_smul_gen_val, ZMod.val_natCast]
        have hmod : ((2 * k) % n) • G = (2 * k) • G := by
          conv_rhs => rw [← Nat.div_add_mod (2 * k) n, mul_comm n (2 * k / n)]
          rw [add_nsmul, mul_nsmul', n_nsmul_G, nsmul_zero, zero_add]
        rw [hmod, h2G]; rfl
      have h2k0 : ((2 * k : ℕ) : ZMod n) = 0 :=
        smul_gen_bijective.1 (hsub.trans (zero_smul (ZMod n) gen).symm)
      have hdvd : n ∣ 2 * k := (ZMod.natCast_eq_zero_iff (2 * k) n).mp h2k0
      rcases n_prime.dvd_mul.mp hdvd with h2 | hk
      · have hle : n ≤ 2 := Nat.le_of_dvd (by decide) h2
        have hgt : 2 < n := by decide
        omega
      · have hle : n ≤ k := Nat.le_of_dvd (by omega) hk
        omega
    exact ⟨hns, rfl, hy0, (secp_equation_iff _ _).mp hns.1⟩

/-- Negation symmetry on `secp256k1`: `(n - k) • G = (ptX k, -ptY k)` for `1 ≤ k < n`. -/
theorem pt_neg {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    ptX (n - k) = ptX k ∧ ptY (n - k) = -ptY k := by
  obtain ⟨hns, hP, _, _⟩ := pt_spec hk1 hkn
  obtain ⟨hns', hP', _, _⟩ := pt_spec (k := n - k) (by omega) (by omega)
  have hsum : (n - k) • G + k • G = 0 := by
    rw [← add_nsmul, Nat.sub_add_cancel (le_of_lt hkn), n_nsmul_G]
  have hneg : (n - k) • G = -(k • G) := eq_neg_of_add_eq_zero_left hsum
  rw [hP', hP, WeierstrassCurve.Affine.Point.neg_some] at hneg
  have hinj := (WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mp hneg
  rwa [secp_negY] at hinj

/-- Rational doubling on `secp256k1` coordinates for `1 ≤ k < n` and `2 * k < n`. -/
theorem pt_double {k : ℕ} (hk1 : 1 ≤ k) (h2kn : 2 * k < n) :
    ptX (2 * k) = (ptX k ^ 4 - 56 * ptX k) / (4 * (ptX k ^ 3 + 7)) ∧
    ptY (2 * k) = ptY k * ((ptX k ^ 6 + 140 * ptX k ^ 3 - 392) / (8 * (ptX k ^ 3 + 7) ^ 2)) := by
  obtain ⟨hns, hP, hy, _⟩ := pt_spec hk1 (by omega)
  obtain ⟨hns₂, hP₂, _, _⟩ := pt_spec (k := 2 * k) (by omega) h2kn
  obtain ⟨hns_d, hd⟩ := secp256k1_double_coords hns hy
  have h2eq : (2 * k) • G = (2 : ℕ) • (k • G) := mul_nsmul' G 2 k
  rw [hP₂, hP, hd] at h2eq
  exact (WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mp h2eq

/-- **Injectivity of `X`-coordinates on the first half `1 ≤ k ≤ (n - 1) / 2`:**
All `(n - 1) / 2` points `1 • G, ..., ((n - 1) / 2) • G` have pairwise distinct `X`-coordinates
in `𝔽_p`. -/
theorem ptX_injOn_half :
    Set.InjOn ptX (Finset.Icc 1 ((n - 1) / 2) : Set ℕ) := by
  intro k₁ hk₁ k₂ hk₂ hX
  simp only [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
  have hn_odd : n % 2 = 1 := by decide
  have hk₁n : k₁ < n := by omega
  have hk₂n : k₂ < n := by omega
  obtain ⟨hns₁, hP₁, _, _⟩ := pt_spec hk₁.1 hk₁n
  obtain ⟨hns₂, hP₂, _, _⟩ := pt_spec hk₂.1 hk₂n
  have hiff := (WeierstrassCurve.Affine.Point.X_eq_iff (h₁ := hns₁) (h₂ := hns₂)).mp hX
  rw [← hP₁, ← hP₂] at hiff
  rcases hiff with heq | hneg
  · have hsub : (k₁ : ZMod n) • gen = (k₂ : ZMod n) • gen := by
      ext
      rw [zmod_smul_gen_val, zmod_smul_gen_val, ZMod.val_natCast, ZMod.val_natCast,
        Nat.mod_eq_of_lt hk₁n, Nat.mod_eq_of_lt hk₂n]
      exact heq
    have hz : (k₁ : ZMod n) = (k₂ : ZMod n) := smul_gen_bijective.1 hsub
    have hval := congrArg ZMod.val hz
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hk₁n, Nat.mod_eq_of_lt hk₂n] at hval
    exact hval
  · have hsum : (k₁ + k₂) • G = 0 := by
      rw [add_nsmul, hneg, neg_add_cancel]
    have hsub : ((k₁ + k₂ : ℕ) : ZMod n) • gen = 0 := by
      ext
      rw [zmod_smul_gen_val, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : k₁ + k₂ < n)]
      exact hsum
    have hz : ((k₁ + k₂ : ℕ) : ZMod n) = 0 :=
      smul_gen_bijective.1 (hsub.trans (zero_smul (ZMod n) gen).symm)
    have hdvd : n ∣ k₁ + k₂ := (ZMod.natCast_eq_zero_iff (k₁ + k₂) n).mp hz
    have hle : n ≤ k₁ + k₂ := Nat.le_of_dvd (by omega) hdvd
    omega

/-! ## 4. Reducing `MvPolynomial (Fin 2) (ZMod p)` modulo `Y² - (X³ + 7)` -/

/-- Even-in-`Y` part `A(X)` of a bivariate polynomial `P(X, Y)` reduced modulo `Y² = X³ + 7`. -/
noncomputable def reduceA (P : MvPolynomial (Fin 2) (ZMod p)) : (ZMod p)[X] :=
  ∑ m ∈ P.support,
    if m 1 % 2 = 0 then
      Polynomial.C (P.coeff m) * Polynomial.X ^ (m 0) *
        (Polynomial.X ^ 3 + Polynomial.C 7) ^ (m 1 / 2)
    else 0

/-- Odd-in-`Y` coefficient `B(X)` of a bivariate polynomial `P(X, Y)` reduced modulo `Y² = X³ + 7`. -/
noncomputable def reduceB (P : MvPolynomial (Fin 2) (ZMod p)) : (ZMod p)[X] :=
  ∑ m ∈ P.support,
    if m 1 % 2 = 1 then
      Polynomial.C (P.coeff m) * Polynomial.X ^ (m 0) *
        (Polynomial.X ^ 3 + Polynomial.C 7) ^ (m 1 / 2)
    else 0

/-- Evaluation identity: on every point `(x, y)` of `y² = x³ + 7`,
`P(x, y) = (reduceA P)(x) + y * (reduceB P)(x)`. -/
theorem eval_reduce_eq (P : MvPolynomial (Fin 2) (ZMod p)) {x y : ZMod p}
    (hcurve : y ^ 2 = x ^ 3 + 7) :
    MvPolynomial.eval ![x, y] P =
      (reduceA P).eval x + y * (reduceB P).eval x := by
  rw [MvPolynomial.eval_eq', reduceA, reduceB, Polynomial.eval_finsetSum,
    Polynomial.eval_finsetSum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hprod : (∏ i : Fin 2, ![x, y] i ^ m i) = x ^ (m 0) * y ^ (m 1) := by
    rw [Fin.prod_univ_two]; rfl
  rw [hprod]
  have hdiv : m 1 = 2 * (m 1 / 2) + m 1 % 2 := (Nat.div_add_mod (m 1) 2).symm
  have hypow : y ^ (m 1) = (x ^ 3 + 7) ^ (m 1 / 2) * y ^ (m 1 % 2) := by
    conv_lhs => rw [hdiv, pow_add, pow_mul, hcurve]
  rw [hypow]
  rcases Nat.mod_two_eq_zero_or_one (m 1) with h0 | h1
  · simp [h0, mul_assoc]
  · simp [h1]; ring

private theorem natDegree_curveTerm_le (c : ZMod p) (a q : ℕ) :
    (Polynomial.C c * Polynomial.X ^ a * (Polynomial.X ^ 3 + Polynomial.C 7) ^ q).natDegree ≤
      a + 3 * q := by
  have h3 : (Polynomial.X ^ 3 + Polynomial.C (7 : ZMod p)).natDegree ≤ 3 := by
    calc (Polynomial.X ^ 3 + Polynomial.C (7 : ZMod p)).natDegree
        ≤ max (Polynomial.X ^ 3 : (ZMod p)[X]).natDegree (Polynomial.C (7 : ZMod p)).natDegree :=
          Polynomial.natDegree_add_le _ _
      _ ≤ 3 := by simp
  have hqpow : ((Polynomial.X ^ 3 + Polynomial.C (7 : ZMod p)) ^ q).natDegree ≤
      q * (Polynomial.X ^ 3 + Polynomial.C (7 : ZMod p)).natDegree := Polynomial.natDegree_pow_le
  calc (Polynomial.C c * Polynomial.X ^ a * (Polynomial.X ^ 3 + Polynomial.C (7 : ZMod p)) ^ q).natDegree
      ≤ (Polynomial.C c * Polynomial.X ^ a).natDegree +
          ((Polynomial.X ^ 3 + Polynomial.C (7 : ZMod p)) ^ q).natDegree := Polynomial.natDegree_mul_le
    _ ≤ ((Polynomial.C c).natDegree + (Polynomial.X ^ a : (ZMod p)[X]).natDegree) +
          q * (Polynomial.X ^ 3 + Polynomial.C (7 : ZMod p)).natDegree :=
        Nat.add_le_add Polynomial.natDegree_mul_le hqpow
    _ ≤ (0 + a) + q * 3 := by
        simp only [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left q h3) _
    _ = a + 3 * q := by ring

private theorem natDegree_sum_le_of_forall {ι : Type*} (s : Finset ι)
    (f : ι → (ZMod p)[X]) (B : ℕ) (h : ∀ i ∈ s, (f i).natDegree ≤ B) :
    (∑ i ∈ s, f i).natDegree ≤ B := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (Polynomial.natDegree_add_le _ _)
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

private theorem mem_support_sum_le_totalDegree {P : MvPolynomial (Fin 2) (ZMod p)}
    {m : Fin 2 →₀ ℕ} (hm : m ∈ P.support) :
    m 0 + m 1 ≤ P.totalDegree := by
  have h := MvPolynomial.le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h
  exact h

theorem two_mul_natDegree_reduceA_le (P : MvPolynomial (Fin 2) (ZMod p)) :
    2 * (reduceA P).natDegree ≤ 3 * P.totalDegree := by
  have hdeg : (reduceA P).natDegree ≤ 3 * P.totalDegree / 2 := by
    apply natDegree_sum_le_of_forall
    intro m hm
    split_ifs
    · have h1 := natDegree_curveTerm_le (P.coeff m) (m 0) (m 1 / 2)
      have h2 := mem_support_sum_le_totalDegree hm
      omega
    · simp
  omega

theorem two_mul_natDegree_reduceB_le (P : MvPolynomial (Fin 2) (ZMod p)) :
    2 * (reduceB P).natDegree ≤ 3 * P.totalDegree := by
  have hdeg : (reduceB P).natDegree ≤ 3 * P.totalDegree / 2 := by
    apply natDegree_sum_le_of_forall
    intro m hm
    split_ifs
    · have h1 := natDegree_curveTerm_le (P.coeff m) (m 0) (m 1 / 2)
      have h2 := mem_support_sum_le_totalDegree hm
      omega
    · simp
  omega

/-! ## 5. The Doubling-Obstruction Polynomial `F` and Its Non-Vanishing -/

private noncomputable def hPoly : (ZMod p)[X] := Polynomial.X ^ 3 + Polynomial.C 7
private noncomputable def fPoly : (ZMod p)[X] := Polynomial.X ^ 4 - Polynomial.C 56 * Polynomial.X
private noncomputable def gPoly : (ZMod p)[X] := Polynomial.C 4 * hPoly
private noncomputable def uPoly : (ZMod p)[X] :=
  Polynomial.X ^ 6 + Polynomial.C 140 * Polynomial.X ^ 3 - Polynomial.C 392
private noncomputable def vPoly : (ZMod p)[X] := Polynomial.C 8 * hPoly ^ 2

private theorem hPoly_natDegree : hPoly.natDegree = 3 := by
  unfold hPoly
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · simp
  · simp

private theorem hPoly_ne_zero : hPoly ≠ 0 := by
  intro h
  have := congrArg Polynomial.natDegree h
  rw [hPoly_natDegree, Polynomial.natDegree_zero] at this
  omega

private theorem fPoly_natDegree_le : fPoly.natDegree ≤ 4 := by
  unfold fPoly
  refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) ?_)
  exact le_trans Polynomial.natDegree_mul_le (by simp)

private theorem gPoly_natDegree_le : gPoly.natDegree ≤ 3 := by
  unfold gPoly
  exact le_trans Polynomial.natDegree_mul_le (by simp [hPoly_natDegree])

private theorem uPoly_natDegree_le : uPoly.natDegree ≤ 6 := by
  unfold uPoly
  refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (by simp))
  refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
  exact le_trans Polynomial.natDegree_mul_le (by simp)

private theorem vPoly_natDegree_le : vPoly.natDegree ≤ 6 := by
  unfold vPoly
  refine le_trans Polynomial.natDegree_mul_le ?_
  calc (Polynomial.C (8 : ZMod p)).natDegree + (hPoly ^ 2).natDegree
      ≤ 0 + 2 * hPoly.natDegree := Nat.add_le_add (by simp) Polynomial.natDegree_pow_le
    _ = 6 := by rw [hPoly_natDegree]

/-- Explicit Bézout identity: `hPoly = X³ + 7` is coprime to `X` in `𝔽_p[X]`. -/
private theorem isCoprime_hPoly_X : IsCoprime hPoly (Polynomial.X : (ZMod p)[X]) := by
  refine ⟨Polynomial.C (7⁻¹ : ZMod p), -Polynomial.C (7⁻¹ : ZMod p) * Polynomial.X ^ 2, ?_⟩
  unfold hPoly
  have h7 : (7⁻¹ : ZMod p) * 7 = 1 := inv_mul_cancel₀ seven_ne_zero_p
  calc Polynomial.C (7⁻¹ : ZMod p) * (Polynomial.X ^ 3 + Polynomial.C 7) +
        -Polynomial.C (7⁻¹ : ZMod p) * Polynomial.X ^ 2 * Polynomial.X
      = Polynomial.C ((7⁻¹ : ZMod p) * 7) := by rw [Polynomial.C_mul]; ring
    _ = 1 := by rw [h7, map_one]

/-- Homogenized numerator `B̃(X) = ∑_{i=0}^d b_i f(X)^i g(X)^(d-i)` clearing denominators from
`B(f(X) / g(X))`. -/
private noncomputable def homB (B : (ZMod p)[X]) : (ZMod p)[X] :=
  ∑ i ∈ Finset.range (B.natDegree + 1),
    Polynomial.C (B.coeff i) * fPoly ^ i * gPoly ^ (B.natDegree - i)

private theorem eval_homB (B : (ZMod p)[X]) (x : ZMod p) (hg : gPoly.eval x ≠ 0) :
    (homB B).eval x = gPoly.eval x ^ B.natDegree * B.eval (fPoly.eval x / gPoly.eval x) := by
  rw [homB, Polynomial.eval_finsetSum]
  conv_rhs => rw [Polynomial.eval_eq_sum_range (p := B)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, div_pow]
  have hpow : gPoly.eval x ^ B.natDegree = gPoly.eval x ^ (B.natDegree - i) * gPoly.eval x ^ i := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  rw [hpow]
  have hgi : gPoly.eval x ^ i ≠ 0 := pow_ne_zero i hg
  field_simp [hgi]

private theorem natDegree_homB_le (B : (ZMod p)[X]) :
    (homB B).natDegree ≤ 4 * B.natDegree := by
  apply natDegree_sum_le_of_forall
  intro i hi
  rw [Finset.mem_range] at hi
  calc (Polynomial.C (B.coeff i) * fPoly ^ i * gPoly ^ (B.natDegree - i)).natDegree
      ≤ (Polynomial.C (B.coeff i) * fPoly ^ i).natDegree +
          (gPoly ^ (B.natDegree - i)).natDegree := Polynomial.natDegree_mul_le
    _ ≤ ((Polynomial.C (B.coeff i)).natDegree + (fPoly ^ i).natDegree) +
          (B.natDegree - i) * gPoly.natDegree :=
        Nat.add_le_add Polynomial.natDegree_mul_le Polynomial.natDegree_pow_le
    _ ≤ (0 + i * fPoly.natDegree) + (B.natDegree - i) * gPoly.natDegree := by
        simp only [Polynomial.natDegree_C]
        exact Nat.add_le_add_right (Nat.add_le_add_left Polynomial.natDegree_pow_le 0) _
    _ ≤ (0 + i * 4) + (B.natDegree - i) * 3 :=
        Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left i fPoly_natDegree_le) 0)
          (Nat.mul_le_mul_left _ gPoly_natDegree_le)
    _ ≤ 4 * B.natDegree := by omega

/-- Intermediate polynomial `W(X) = u(X) B̃(X) - 2 v(X) g(X)^d B(X)`. -/
private noncomputable def wPoly (B : (ZMod p)[X]) : (ZMod p)[X] :=
  uPoly * homB B - Polynomial.C 2 * vPoly * gPoly ^ B.natDegree * B

private theorem natDegree_wPoly_le (B : (ZMod p)[X]) :
    (wPoly B).natDegree ≤ 4 * B.natDegree + 6 := by
  unfold wPoly
  refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
  · calc (uPoly * homB B).natDegree
        ≤ uPoly.natDegree + (homB B).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 6 + 4 * B.natDegree := Nat.add_le_add uPoly_natDegree_le (natDegree_homB_le B)
      _ = 4 * B.natDegree + 6 := by ring
  · calc (Polynomial.C 2 * vPoly * gPoly ^ B.natDegree * B).natDegree
        ≤ (Polynomial.C 2 * vPoly * gPoly ^ B.natDegree).natDegree + B.natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ ((Polynomial.C 2 * vPoly).natDegree + (gPoly ^ B.natDegree).natDegree) + B.natDegree :=
          Nat.add_le_add_right Polynomial.natDegree_mul_le _
      _ ≤ (((Polynomial.C (2 : ZMod p)).natDegree + vPoly.natDegree) +
            B.natDegree * gPoly.natDegree) + B.natDegree :=
          Nat.add_le_add_right
            (Nat.add_le_add Polynomial.natDegree_mul_le Polynomial.natDegree_pow_le) _
      _ ≤ ((0 + 6) + B.natDegree * 3) + B.natDegree := by
          simp only [Polynomial.natDegree_C]
          exact Nat.add_le_add_right
            (Nat.add_le_add (Nat.add_le_add_left vPoly_natDegree_le 0)
              (Nat.mul_le_mul_left _ gPoly_natDegree_le)) _
      _ = 4 * B.natDegree + 6 := by ring

/-- The squared doubling-obstruction polynomial:
`F(X) = (X³ + 7) * W(X)² - (n² / 4) * v(X)² * g(X)^(2d)`. -/
private noncomputable def fObs (B : (ZMod p)[X]) : (ZMod p)[X] :=
  hPoly * (wPoly B) ^ 2 -
    Polynomial.C (((n : ZMod p) / 2) ^ 2) * vPoly ^ 2 * gPoly ^ (2 * B.natDegree)

private theorem natDegree_fObs_le (B : (ZMod p)[X]) :
    (fObs B).natDegree ≤ 8 * B.natDegree + 15 := by
  unfold fObs
  refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
  · calc (hPoly * (wPoly B) ^ 2).natDegree
        ≤ hPoly.natDegree + ((wPoly B) ^ 2).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 3 + 2 * (wPoly B).natDegree := by
          rw [hPoly_natDegree]
          exact Nat.add_le_add_left Polynomial.natDegree_pow_le 3
      _ ≤ 3 + 2 * (4 * B.natDegree + 6) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left 2 (natDegree_wPoly_le B)) 3
      _ = 8 * B.natDegree + 15 := by ring
  · calc (Polynomial.C (((n : ZMod p) / 2) ^ 2) * vPoly ^ 2 * gPoly ^ (2 * B.natDegree)).natDegree
        ≤ (Polynomial.C (((n : ZMod p) / 2) ^ 2) * vPoly ^ 2).natDegree +
            (gPoly ^ (2 * B.natDegree)).natDegree := Polynomial.natDegree_mul_le
      _ ≤ ((Polynomial.C (((n : ZMod p) / 2) ^ 2)).natDegree + (vPoly ^ 2).natDegree) +
            (2 * B.natDegree) * gPoly.natDegree :=
          Nat.add_le_add Polynomial.natDegree_mul_le Polynomial.natDegree_pow_le
      _ ≤ (0 + 2 * vPoly.natDegree) + (2 * B.natDegree) * 3 := by
          simp only [Polynomial.natDegree_C]
          exact Nat.add_le_add (Nat.add_le_add_left Polynomial.natDegree_pow_le 0)
            (Nat.mul_le_mul_left _ gPoly_natDegree_le)
      _ ≤ (0 + 2 * 6) + (2 * B.natDegree) * 3 :=
          Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 2 vPoly_natDegree_le) 0) _
      _ ≤ 8 * B.natDegree + 15 := by omega

/-- Key congruence mod `hPoly = X³ + 7`:
`W(X) ≡ (-1323) * lead(B) * (-63 * X)^d (mod hPoly)`. -/
private theorem hPoly_dvd_wPoly_sub (B : (ZMod p)[X]) :
    hPoly ∣ wPoly B - Polynomial.C ((-1323 : ZMod p) * B.leadingCoeff * (-63 : ZMod p) ^ B.natDegree) *
        Polynomial.X ^ B.natDegree := by
  -- Step 1: `hPoly ∣ vPoly` and `hPoly ∣ gPoly`.
  have hdv : hPoly ∣ vPoly := by
    refine ⟨Polynomial.C 8 * hPoly, ?_⟩; unfold vPoly; ring
  have hdg : hPoly ∣ gPoly := ⟨Polynomial.C 4, by unfold gPoly; ring⟩
  -- Step 2: `hPoly ∣ uPoly - C (-1323)` and `hPoly ∣ fPoly - C (-63) * X`.
  have hdu : hPoly ∣ uPoly - Polynomial.C (-1323 : ZMod p) := by
    refine ⟨Polynomial.X ^ 3 + Polynomial.C 133, ?_⟩
    unfold uPoly hPoly
    have hc1 : Polynomial.C (140 : ZMod p) = Polynomial.C 133 + Polynomial.C 7 := by
      rw [← map_add]; norm_num
    have hc2 : Polynomial.C (133 : ZMod p) * Polynomial.C 7 = Polynomial.C 931 := by
      rw [← map_mul]; norm_num
    have hc3 : Polynomial.C (-1323 : ZMod p) = -Polynomial.C 392 - Polynomial.C 931 := by
      rw [← map_neg, ← map_sub]; norm_num
    rw [hc1, hc3]
    linear_combination -hc2
  have hdf : hPoly ∣ fPoly - Polynomial.C (-63 : ZMod p) * Polynomial.X := by
    refine ⟨Polynomial.X, ?_⟩
    unfold fPoly hPoly
    have hc : Polynomial.C (-63 : ZMod p) = -Polynomial.C 56 - Polynomial.C 7 := by
      rw [← map_neg, ← map_sub]; norm_num
    rw [hc]; ring
  -- Step 3: `hPoly ∣ fPoly^d - (C (-63) * X)^d`.
  have hdf_pow : hPoly ∣ fPoly ^ B.natDegree - (Polynomial.C (-63 : ZMod p) * Polynomial.X) ^ B.natDegree := by
    exact dvd_trans hdf (sub_dvd_pow_sub_pow fPoly _ B.natDegree)
  -- Step 4: `hPoly ∣ homB B - C B.leadingCoeff * fPoly ^ d` (every term `i < d` has a factor `gPoly`).
  have hd_hom : hPoly ∣ homB B - Polynomial.C B.leadingCoeff * fPoly ^ B.natDegree := by
    unfold homB
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, ← Polynomial.leadingCoeff,
      add_sub_cancel_right]
    refine Finset.dvd_sum fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hpos : 0 < B.natDegree - i := by omega
    exact dvd_mul_of_dvd_right (dvd_pow hdg (by omega)) _
  -- Step 5: Combine congruences via `wPoly B = uPoly * homB B - C 2 * vPoly * gPoly^d * B`.
  have hd_second : hPoly ∣ Polynomial.C 2 * vPoly * gPoly ^ B.natDegree * B :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdv _) _) _
  have h1 : hPoly ∣ uPoly * homB B -
      Polynomial.C (-1323 : ZMod p) * (Polynomial.C B.leadingCoeff *
        (Polynomial.C (-63 : ZMod p) * Polynomial.X) ^ B.natDegree) := by
    have hid : uPoly * homB B -
        Polynomial.C (-1323 : ZMod p) * (Polynomial.C B.leadingCoeff *
          (Polynomial.C (-63 : ZMod p) * Polynomial.X) ^ B.natDegree) =
      (uPoly - Polynomial.C (-1323)) * homB B +
        Polynomial.C (-1323) * (homB B - Polynomial.C B.leadingCoeff * fPoly ^ B.natDegree) +
        Polynomial.C (-1323) * Polynomial.C B.leadingCoeff *
          (fPoly ^ B.natDegree - (Polynomial.C (-63 : ZMod p) * Polynomial.X) ^ B.natDegree) := by
      ring
    rw [hid]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left hdu _) (dvd_mul_of_dvd_right hd_hom _))
      (dvd_mul_of_dvd_right hdf_pow _)
  have hconst : Polynomial.C (-1323 : ZMod p) * (Polynomial.C B.leadingCoeff *
        (Polynomial.C (-63 : ZMod p) * Polynomial.X) ^ B.natDegree) =
      Polynomial.C ((-1323 : ZMod p) * B.leadingCoeff * (-63 : ZMod p) ^ B.natDegree) *
        Polynomial.X ^ B.natDegree := by
    rw [mul_pow, ← Polynomial.C_pow, map_mul, map_mul]
    ring
  rw [← hconst]
  have hw : wPoly B - Polynomial.C (-1323 : ZMod p) * (Polynomial.C B.leadingCoeff *
        (Polynomial.C (-63 : ZMod p) * Polynomial.X) ^ B.natDegree) =
      (uPoly * homB B - Polynomial.C (-1323 : ZMod p) * (Polynomial.C B.leadingCoeff *
        (Polynomial.C (-63 : ZMod p) * Polynomial.X) ^ B.natDegree)) -
      Polynomial.C 2 * vPoly * gPoly ^ B.natDegree * B := by
    unfold wPoly; ring
  rw [hw]
  exact dvd_sub h1 hd_second

/-- **Non-Vanishing Theorem (`fObs B ≠ 0` whenever `B ≠ 0`):**
Because `hPoly = X³ + 7` is coprime to `W(X)` yet divides the RHS of `fObs B` to at least the
second power, `fObs B` can never be the zero polynomial! -/
private theorem fObs_ne_zero {B : (ZMod p)[X]} (hB : B ≠ 0) : fObs B ≠ 0 := by
  intro h0
  -- From `fObs B = 0`, we get `hPoly * (wPoly B)^2 = hPoly * (hPoly * ...)`, hence `hPoly ∣ (wPoly B)^2`.
  have hEq : hPoly * (wPoly B) ^ 2 =
      Polynomial.C (((n : ZMod p) / 2) ^ 2) * vPoly ^ 2 * gPoly ^ (2 * B.natDegree) :=
    sub_eq_zero.mp h0
  have hdvd_rhs : hPoly * hPoly ∣ hPoly * (wPoly B) ^ 2 := by
    rw [hEq]
    refine ⟨Polynomial.C (((n : ZMod p) / 2) ^ 2) * Polynomial.C 64 * hPoly ^ 2 *
      gPoly ^ (2 * B.natDegree), ?_⟩
    unfold vPoly
    have h64 : Polynomial.C (8 : ZMod p) ^ 2 = Polynomial.C 64 := by
      rw [← map_pow]; norm_num
    calc Polynomial.C (((n : ZMod p) / 2) ^ 2) * (Polynomial.C 8 * hPoly ^ 2) ^ 2 *
          gPoly ^ (2 * B.natDegree)
        = Polynomial.C (((n : ZMod p) / 2) ^ 2) * Polynomial.C 8 ^ 2 * hPoly ^ 4 *
          gPoly ^ (2 * B.natDegree) := by ring
      _ = hPoly * hPoly * (Polynomial.C (((n : ZMod p) / 2) ^ 2) * Polynomial.C 64 *
          hPoly ^ 2 * gPoly ^ (2 * B.natDegree)) := by rw [h64]; ring
  have hdvd_W2 : hPoly ∣ (wPoly B) ^ 2 := (mul_dvd_mul_iff_left hPoly_ne_zero).mp hdvd_rhs
  -- On the other hand, `IsCoprime hPoly (wPoly B)`!
  set c : ZMod p := (-1323 : ZMod p) * B.leadingCoeff * (-63 : ZMod p) ^ B.natDegree
  have hc_ne : c ≠ 0 :=
    mul_ne_zero (mul_ne_zero neg1323_ne_zero_p (Polynomial.leadingCoeff_ne_zero.mpr hB))
      (pow_ne_zero B.natDegree neg63_ne_zero_p)
  have hcop_pow : IsCoprime hPoly (Polynomial.X ^ B.natDegree : (ZMod p)[X]) :=
    isCoprime_hPoly_X.pow_right
  have hcop_c : IsCoprime hPoly (Polynomial.C c * Polynomial.X ^ B.natDegree) := by
    rcases hcop_pow with ⟨a, b, hab⟩
    refine ⟨a, Polynomial.C c⁻¹ * b, ?_⟩
    have hcc : Polynomial.C c⁻¹ * Polynomial.C c = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hc_ne, map_one]
    calc a * hPoly + Polynomial.C c⁻¹ * b * (Polynomial.C c * Polynomial.X ^ B.natDegree)
        = a * hPoly + (Polynomial.C c⁻¹ * Polynomial.C c) * (b * Polynomial.X ^ B.natDegree) := by
          ring
      _ = a * hPoly + b * Polynomial.X ^ B.natDegree := by rw [hcc, one_mul]
      _ = 1 := hab
  obtain ⟨R, hR⟩ := hPoly_dvd_wPoly_sub B
  have hw_eq : wPoly B = Polynomial.C c * Polynomial.X ^ B.natDegree + hPoly * R :=
    eq_add_of_sub_eq' hR
  have hcop_W : IsCoprime hPoly (wPoly B) := by
    rcases hcop_c with ⟨a, b, hab⟩
    refine ⟨a - b * R, b, ?_⟩
    rw [hw_eq]
    linear_combination hab
  have hcop_W2 : IsCoprime hPoly ((wPoly B) ^ 2) := hcop_W.pow_right
  have hunit : IsUnit hPoly := by
    rcases hcop_W2 with ⟨a, b, hab⟩
    rcases hdvd_W2 with ⟨q, hq⟩
    rw [hq] at hab
    exact isUnit_iff_exists_inv.mpr ⟨a + b * q, by linear_combination hab⟩
  have hdeg0 : hPoly.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
  rw [hPoly_natDegree] at hdeg0
  omega

/-! ## 6. Unconditional Exact & Partial Polynomial Degree Lower Bounds on `secp256k1` -/

/-- A bivariate polynomial `P ∈ 𝔽_p[X, Y]` agrees with `secp256k1` ECDLP at scalar `k`. -/
def PolyMatchesAt (P : MvPolynomial (Fin 2) (ZMod p)) (k : ℕ) : Prop :=
  MvPolynomial.eval ![ptX k, ptY k] P = (k : ZMod p)

/-- **Master Algebraic Scrambling Bound on any good subset `T ⊆ {1, ..., (n - 1) / 2}`:**
If `P ∈ 𝔽_p[X, Y]` matches `secp256k1` ECDLP at `k`, `n - k`, and `2 * k` for every `k ∈ T`,
then `T.card ≤ 12 * P.totalDegree + 15`. -/
theorem secp256k1_poly_degree_of_goodSet (P : MvPolynomial (Fin 2) (ZMod p))
    (T : Finset ℕ) (hT_sub : T ⊆ Finset.Icc 1 ((n - 1) / 2))
    (hmatch : ∀ k ∈ T, PolyMatchesAt P k ∧ PolyMatchesAt P (n - k) ∧ PolyMatchesAt P (2 * k)) :
    T.card ≤ 12 * P.totalDegree + 15 := by
  have hn_odd : n % 2 = 1 := by decide
  set A := reduceA P
  set B := reduceB P
  -- Step 1: On every `k ∈ T`, `2 * A(ptX k) = n` in `ZMod p`.
  have hA_val : ∀ k ∈ T, (Polynomial.C 2 * A - Polynomial.C (n : ZMod p)).eval (ptX k) = 0 := by
    intro k hk
    have hk_icc := Finset.mem_Icc.mp (hT_sub hk)
    have hkn : k < n := by omega
    obtain ⟨_, _, _, hcurve⟩ := pt_spec hk_icc.1 hkn
    have hneg := pt_neg hk_icc.1 hkn
    have hm1 : MvPolynomial.eval ![ptX k, ptY k] P = (k : ZMod p) := (hmatch k hk).1
    have hm2 : MvPolynomial.eval ![ptX (n - k), ptY (n - k)] P = ((n - k : ℕ) : ZMod p) :=
      (hmatch k hk).2.1
    rw [eval_reduce_eq P hcurve] at hm1
    rw [hneg.1, hneg.2, eval_reduce_eq P (by rw [neg_sq]; exact hcurve)] at hm2
    have hsum : (k : ZMod p) + ((n - k : ℕ) : ZMod p) = (n : ZMod p) := by
      rw [← Nat.cast_add, Nat.add_sub_of_le (le_of_lt hkn)]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, A]
    linear_combination hm1 + hm2 + hsum
  -- Map `T` injectively to `Z := T.image ptX` (size `T.card`).
  let Z : Finset (ZMod p) := T.image ptX
  have hZcard : Z.card = T.card := by
    apply Finset.card_image_of_injOn
    exact ptX_injOn_half.mono (by exact_mod_cast hT_sub)
  -- Case split: is `2 * A - C n` non-zero, or is `A` identically the constant `n / 2`?
  by_cases hA_const : Polynomial.C 2 * A - Polynomial.C (n : ZMod p) = 0
  · -- Subcase 1: `2 * A = C n`, so `A.eval x = n / 2` for ALL `x : ZMod p`.
    have hA_eval : ∀ x : ZMod p, A.eval x = (n : ZMod p) / 2 := by
      intro x
      have h0 := congrArg (Polynomial.eval x) hA_const
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_zero] at h0
      have h2 := two_ne_zero_p
      rw [eq_div_iff h2]
      linear_combination h0
    -- Next, show `B ≠ 0` (if `B = 0` and `T` is nonempty, then `n / 2 = 2 * (n / 2) → n = 0 mod p`!).
    by_cases hT_empty : T = ∅
    · rw [hT_empty, Finset.card_empty]; omega
    · have hB_ne : B ≠ 0 := by
        intro hB0
        obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.mpr hT_empty
        have hk_icc := Finset.mem_Icc.mp (hT_sub hk)
        have h2kn : 2 * k < n := by omega
        obtain ⟨_, _, _, hcurve⟩ := pt_spec hk_icc.1 (by omega)
        obtain ⟨_, _, _, hcurve2⟩ := pt_spec (k := 2 * k) (by omega) h2kn
        have hm1 : A.eval (ptX k) + ptY k * B.eval (ptX k) = (k : ZMod p) := by
          rw [← eval_reduce_eq P hcurve]; exact (hmatch k hk).1
        have hm2 : A.eval (ptX (2 * k)) + ptY (2 * k) * B.eval (ptX (2 * k)) =
            ((2 * k : ℕ) : ZMod p) := by
          rw [← eval_reduce_eq P hcurve2]; exact (hmatch k hk).2.2
        rw [hB0, Polynomial.eval_zero, mul_zero, add_zero, hA_eval] at hm1 hm2
        have h2 := two_ne_zero_p
        have hn0 : (n : ZMod p) = 0 := by
          have hk0 : (k : ZMod p) = 0 := by
            have h12 : (k : ZMod p) = ((2 * k : ℕ) : ZMod p) := hm1.symm.trans hm2
            rw [Nat.cast_mul, Nat.cast_ofNat] at h12
            linear_combination -h12
          have hdiv0 : (n : ZMod p) / 2 = 0 := hm1.trans hk0
          have hmul := congrArg (· * 2) hdiv0
          rwa [div_mul_cancel₀ _ h2, zero_mul] at hmul
        exact n_ne_zero_mod_p hn0
      -- Show `fObs B` vanishes at every `ptX k` for `k ∈ T`!
      have hfObs_root : ∀ z ∈ Z, z ∈ (fObs B).roots := by
        intro z hz
        rw [Finset.mem_image] at hz
        rcases hz with ⟨k, hk, rfl⟩
        rw [Polynomial.mem_roots (fObs_ne_zero hB_ne), Polynomial.IsRoot.def]
        have hk_icc := Finset.mem_Icc.mp (hT_sub hk)
        have h2kn : 2 * k < n := by omega
        obtain ⟨_, _, hy, hcurve⟩ := pt_spec hk_icc.1 (by omega)
        obtain ⟨_, _, _, hcurve2⟩ := pt_spec (k := 2 * k) (by omega) h2kn
        have hdbl := pt_double hk_icc.1 h2kn
        have hm1 : (n : ZMod p) / 2 + ptY k * B.eval (ptX k) = (k : ZMod p) := by
          rw [← hA_eval (ptX k), ← eval_reduce_eq P hcurve]; exact (hmatch k hk).1
        have hm2 : (n : ZMod p) / 2 + ptY (2 * k) * B.eval (ptX (2 * k)) =
            2 * (k : ZMod p) := by
          rw [← hA_eval (ptX (2 * k)), ← eval_reduce_eq P hcurve2]
          have h2m : MvPolynomial.eval ![ptX (2 * k), ptY (2 * k)] P = ((2 * k : ℕ) : ZMod p) :=
            (hmatch k hk).2.2
          simpa only [Nat.cast_mul, Nat.cast_ofNat] using h2m
        have hdiff : ptY (2 * k) * B.eval (ptX (2 * k)) - 2 * ptY k * B.eval (ptX k) =
            (n : ZMod p) / 2 := by
          linear_combination hm2 - 2 * hm1
        set x := ptX k
        set y := ptY k
        have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_p
        have hh_eval : hPoly.eval x = x ^ 3 + 7 := by simp [hPoly]
        have hf_eval : fPoly.eval x = x ^ 4 - 56 * x := by simp [fPoly]
        have hg_eval : gPoly.eval x = 4 * (x ^ 3 + 7) := by simp [gPoly, hPoly]
        have hu_eval : uPoly.eval x = x ^ 6 + 140 * x ^ 3 - 392 := by simp [uPoly]
        have hv_eval : vPoly.eval x = 8 * (x ^ 3 + 7) ^ 2 := by simp [vPoly, hPoly]
        have hh_ne : hPoly.eval x ≠ 0 := by rw [hh_eval, ← hcurve]; exact pow_ne_zero 2 hy
        have hg_ne : gPoly.eval x ≠ 0 := by
          rw [hg_eval, ← hcurve]
          exact mul_ne_zero (show (2 : ZMod p) * 2 ≠ 0 from mul_ne_zero h2 h2) (pow_ne_zero 2 hy)
        have hv_ne : vPoly.eval x ≠ 0 := by
          rw [hv_eval, ← hcurve]
          exact mul_ne_zero (show (2 : ZMod p) ^ 3 ≠ 0 from pow_ne_zero 3 h2)
            (pow_ne_zero 2 (pow_ne_zero 2 hy))
        have hx2_eq : ptX (2 * k) = fPoly.eval x / gPoly.eval x := by
          rw [hdbl.1, hf_eval, hg_eval]
        have hy2_eq : ptY (2 * k) = y * (uPoly.eval x / vPoly.eval x) := by
          rw [hdbl.2, hu_eval, hv_eval]
        have hhom := eval_homB B x hg_ne
        have hW_eq : (wPoly B).eval x =
            uPoly.eval x * (gPoly.eval x ^ B.natDegree * B.eval (fPoly.eval x / gPoly.eval x)) -
              2 * vPoly.eval x * gPoly.eval x ^ B.natDegree * B.eval x := by
          unfold wPoly
          simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, hhom]
        have hWy : y * (wPoly B).eval x =
            ((n : ZMod p) / 2) * vPoly.eval x * gPoly.eval x ^ B.natDegree := by
          rw [hW_eq]
          rw [hx2_eq, hy2_eq] at hdiff
          have hmul := congrArg (· * (vPoly.eval x * gPoly.eval x ^ B.natDegree)) hdiff
          have h1 : (y * (uPoly.eval x / vPoly.eval x) * B.eval (fPoly.eval x / gPoly.eval x) -
              2 * y * B.eval x) * (vPoly.eval x * gPoly.eval x ^ B.natDegree) =
            y * (uPoly.eval x * (gPoly.eval x ^ B.natDegree * B.eval (fPoly.eval x / gPoly.eval x)) -
              2 * vPoly.eval x * gPoly.eval x ^ B.natDegree * B.eval x) := by
            field_simp [hv_ne]
          rw [h1] at hmul
          linear_combination hmul
        -- Square `hWy` using `y ^ 2 = hPoly.eval x`!
        unfold fObs
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow]
        have hsq := congrArg (· ^ 2) hWy
        have hy2_h : y ^ 2 = hPoly.eval x := by rw [hh_eval]; exact hcurve
        have hpow2 : gPoly.eval x ^ (2 * B.natDegree) = (gPoly.eval x ^ B.natDegree) ^ 2 := by
          rw [mul_comm, pow_mul]
        rw [hpow2]
        linear_combination hsq - (wPoly B).eval x ^ 2 * hy2_h
      have hcard_le : Z.card ≤ (fObs B).natDegree :=
        Polynomial.card_le_degree_of_subset_roots (fun z hz => hfObs_root z hz)
      have hfdeg := natDegree_fObs_le B
      have hBdeg : 2 * B.natDegree ≤ 3 * P.totalDegree := two_mul_natDegree_reduceB_le P
      rw [hZcard] at hcard_le
      omega
  · -- Subcase 2: `2 * A - C n ≠ 0`, so `Z.card ≤ (2 * A - C n).natDegree ≤ A.natDegree`!
    have hA_root : ∀ z ∈ Z, z ∈ (Polynomial.C 2 * A - Polynomial.C (n : ZMod p)).roots := by
      intro z hz
      rw [Finset.mem_image] at hz
      rcases hz with ⟨k, hk, rfl⟩
      rw [Polynomial.mem_roots hA_const, Polynomial.IsRoot.def]
      exact hA_val k hk
    have hcard_le : Z.card ≤ (Polynomial.C 2 * A - Polynomial.C (n : ZMod p)).natDegree :=
      Polynomial.card_le_degree_of_subset_roots (fun z hz => hA_root z hz)
    have hdeg_le : (Polynomial.C 2 * A - Polynomial.C (n : ZMod p)).natDegree ≤ A.natDegree := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (by simp))
      exact le_trans Polynomial.natDegree_mul_le (by simp)
    have hAdeg : 2 * A.natDegree ≤ 3 * P.totalDegree := two_mul_natDegree_reduceA_le P
    rw [hZcard] at hcard_le
    omega

/-- **Unconditional Exact Polynomial Degree Floor on Bitcoin's `secp256k1`:**
Every bivariate polynomial `P ∈ 𝔽_p[X, Y]` interpolating exact `secp256k1` ECDLP on all
non-zero points of `⟨G⟩` satisfies `n ≤ 24 * P.totalDegree + 31`. -/
theorem secp256k1_exact_poly_degree_ge (P : MvPolynomial (Fin 2) (ZMod p))
    (hP : ∀ k : ℕ, 1 ≤ k → k < n → PolyMatchesAt P k) :
    n ≤ 24 * P.totalDegree + 31 := by
  have hn_odd : n % 2 = 1 := by decide
  have hcard : (Finset.Icc 1 ((n - 1) / 2)).card = (n - 1) / 2 := by
    rw [Nat.card_Icc]; omega
  have h := secp256k1_poly_degree_of_goodSet P (Finset.Icc 1 ((n - 1) / 2)) (Finset.Subset.refl _)
    (fun k hk => by
      rw [Finset.mem_Icc] at hk
      exact ⟨hP k hk.1 (by omega), hP (n - k) (by omega) (by omega),
        hP (2 * k) (by omega) (by omega)⟩)
  rw [hcard] at h
  omega

/-- Concrete corollary: every polynomial computing exact `secp256k1` ECDLP has
**`totalDegree > 2 ^ 251`**. -/
theorem secp256k1_exact_poly_degree_gt_2pow251 (P : MvPolynomial (Fin 2) (ZMod p))
    (hP : ∀ k : ℕ, 1 ≤ k → k < n → PolyMatchesAt P k) :
    2 ^ 251 < P.totalDegree := by
  have h := secp256k1_exact_poly_degree_ge P hP
  have hbound : 24 * 2 ^ 251 + 31 < n := by decide
  omega

/-- **Unconditional Partial-Approximation Polynomial Degree Floor (`≥ 7/8` of `secp256k1`):**
Even if `P ∈ 𝔽_p[X, Y]` is allowed to fail on up to `1/8` of all non-zero points of `⟨G⟩`
(i.e. `8 * errorCount ≤ n - 1`), it *still* satisfies `n ≤ 96 * P.totalDegree + 128`, hence
**`totalDegree > 2 ^ 249`**. -/
theorem secp256k1_partial_poly_degree_ge (P : MvPolynomial (Fin 2) (ZMod p))
    (happrox : 8 * (open Classical in
      ((Finset.Icc 1 (n - 1)).filter fun k => ¬ PolyMatchesAt P k).card) ≤ n - 1) :
    n ≤ 96 * P.totalDegree + 128 := by
  classical
  have hn_odd : n % 2 = 1 := by decide
  let half := Finset.Icc 1 ((n - 1) / 2)
  let bad := (Finset.Icc 1 (n - 1)).filter fun k => ¬ PolyMatchesAt P k
  let bad1 := half.filter fun k => ¬ PolyMatchesAt P k
  let bad2 := half.filter fun k => ¬ PolyMatchesAt P (n - k)
  let bad3 := half.filter fun k => ¬ PolyMatchesAt P (2 * k)
  let T := half \ (bad1 ∪ bad2 ∪ bad3)
  have hbad_bound : 8 * bad.card ≤ n - 1 := by
    simpa only [bad] using happrox
  have hb1 : bad1.card ≤ bad.card := Finset.card_le_card (fun k hk => by
    simp only [bad1, bad, half, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
    exact ⟨⟨hk.1.1, by omega⟩, hk.2⟩)
  have hb2 : bad2.card ≤ bad.card := by
    refine Finset.card_le_card_of_injOn (fun k => n - k) ?_ ?_
    · intro k hk
      simp only [bad2, bad, half, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      exact ⟨⟨by omega, by omega⟩, hk.2⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      dsimp only at heq
      simp only [bad2, half, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂
      omega
  have hb3 : bad3.card ≤ bad.card := by
    refine Finset.card_le_card_of_injOn (fun k => 2 * k) ?_ ?_
    · intro k hk
      simp only [bad3, bad, half, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      exact ⟨⟨by omega, by omega⟩, hk.2⟩
    · intro k₁ _ k₂ _ heq
      dsimp only at heq
      omega
  have hbad_union : (bad1 ∪ bad2 ∪ bad3).card ≤ 3 * bad.card := by
    calc (bad1 ∪ bad2 ∪ bad3).card
        ≤ (bad1 ∪ bad2).card + bad3.card := Finset.card_union_le _ _
      _ ≤ bad1.card + bad2.card + bad3.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ bad.card + bad.card + bad.card := by omega
      _ = 3 * bad.card := by ring
  have hhalf_card : half.card = (n - 1) / 2 := by
    simp only [half, Nat.card_Icc]; omega
  have hT_card : half.card - (bad1 ∪ bad2 ∪ bad3).card ≤ T.card :=
    Finset.le_card_sdiff _ _
  have hmatch : ∀ k ∈ T, PolyMatchesAt P k ∧ PolyMatchesAt P (n - k) ∧ PolyMatchesAt P (2 * k) := by
    intro k hk
    simp only [T, bad1, bad2, bad3, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter] at hk
    rcases hk with ⟨hk_half, hnot⟩
    refine ⟨?_, ?_, ?_⟩
    · by_contra h; exact hnot (Or.inl (Or.inl ⟨hk_half, h⟩))
    · by_contra h; exact hnot (Or.inl (Or.inr ⟨hk_half, h⟩))
    · by_contra h; exact hnot (Or.inr ⟨hk_half, h⟩)
  have hdeg := secp256k1_poly_degree_of_goodSet P T Finset.sdiff_subset hmatch
  omega

/-- Concrete corollary: every polynomial matching `secp256k1` ECDLP on at least `7/8` of the
curve has **`totalDegree > 2 ^ 249`**. -/
theorem secp256k1_partial_poly_degree_gt_2pow249 (P : MvPolynomial (Fin 2) (ZMod p))
    (happrox : 8 * (open Classical in
      ((Finset.Icc 1 (n - 1)).filter fun k => ¬ PolyMatchesAt P k).card) ≤ n - 1) :
    2 ^ 249 < P.totalDegree := by
  have h := secp256k1_partial_poly_degree_ge P happrox
  have hbound : 96 * 2 ^ 249 + 128 < n := by decide
  omega

/-! ## 7. Fan-in-2 Arithmetic Circuits over `𝔽_p`: Depth `≥ 252` (Exact) and `≥ 250` (`7/8`-Approx) -/

/-- A fan-in-2 arithmetic circuit (formula/DAG) over `𝔽_p` taking affine coordinates `(X, Y)` as
inputs and using field constants, addition, subtraction, and multiplication. -/
inductive ArithCircuit : Type where
  | const (c : ZMod p) : ArithCircuit
  | varX : ArithCircuit
  | varY : ArithCircuit
  | add (l r : ArithCircuit) : ArithCircuit
  | sub (l r : ArithCircuit) : ArithCircuit
  | mul (l r : ArithCircuit) : ArithCircuit

/-- Total fan-in-2 arithmetic depth of an `ArithCircuit` (counting `+`, `-`, `*`). -/
def ArithCircuit.depth : ArithCircuit → ℕ
  | .const _ => 0
  | .varX => 0
  | .varY => 0
  | .add l r => max l.depth r.depth + 1
  | .sub l r => max l.depth r.depth + 1
  | .mul l r => max l.depth r.depth + 1

/-- Pure multiplicative depth of an `ArithCircuit` (`+` and `-` have zero depth cost; only `*`
increments depth). -/
def ArithCircuit.mulDepth : ArithCircuit → ℕ
  | .const _ => 0
  | .varX => 0
  | .varY => 0
  | .add l r => max l.mulDepth r.mulDepth
  | .sub l r => max l.mulDepth r.mulDepth
  | .mul l r => max l.mulDepth r.mulDepth + 1

/-- Formal bivariate polynomial in `𝔽_p[X, Y]` computed by an `ArithCircuit`. -/
noncomputable def ArithCircuit.toPoly : ArithCircuit → MvPolynomial (Fin 2) (ZMod p)
  | .const c => MvPolynomial.C c
  | .varX => MvPolynomial.X 0
  | .varY => MvPolynomial.X 1
  | .add l r => l.toPoly + r.toPoly
  | .sub l r => l.toPoly - r.toPoly
  | .mul l r => l.toPoly * r.toPoly

/-- Direct field evaluation of an `ArithCircuit` on `(x, y) ∈ 𝔽_p × 𝔽_p`. -/
def ArithCircuit.eval (x y : ZMod p) : ArithCircuit → ZMod p
  | .const c => c
  | .varX => x
  | .varY => y
  | .add l r => l.eval x y + r.eval x y
  | .sub l r => l.eval x y - r.eval x y
  | .mul l r => l.eval x y * r.eval x y

theorem ArithCircuit.eval_eq_toPoly (C : ArithCircuit) (x y : ZMod p) :
    C.eval x y = MvPolynomial.eval ![x, y] C.toPoly := by
  induction C with
  | const c => simp [eval, toPoly]
  | varX => simp [eval, toPoly]
  | varY => simp [eval, toPoly]
  | add l r ihl ihr => simp [eval, toPoly, ihl, ihr]
  | sub l r ihl ihr => simp [eval, toPoly, ihl, ihr]
  | mul l r ihl ihr => simp [eval, toPoly, ihl, ihr]

/-- Every depth-`d` fan-in-2 arithmetic circuit computes a polynomial of `totalDegree ≤ 2 ^ d`. -/
theorem ArithCircuit.totalDegree_le_two_pow_depth (C : ArithCircuit) :
    C.toPoly.totalDegree ≤ 2 ^ C.depth := by
  induction C with
  | const c => simp [toPoly, depth]
  | varX => simp [toPoly, depth]
  | varY => simp [toPoly, depth]
  | add l r ihl ihr =>
    dsimp only [toPoly, depth]
    have hl : l.toPoly.totalDegree ≤ 2 ^ max l.depth r.depth :=
      le_trans ihl (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    have hr : r.toPoly.totalDegree ≤ 2 ^ max l.depth r.depth :=
      le_trans ihr (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    calc (l.toPoly + r.toPoly).totalDegree
        ≤ max l.toPoly.totalDegree r.toPoly.totalDegree := MvPolynomial.totalDegree_add _ _
      _ ≤ 2 ^ max l.depth r.depth := max_le hl hr
      _ ≤ 2 ^ (max l.depth r.depth + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
  | sub l r ihl ihr =>
    dsimp only [toPoly, depth]
    have hl : l.toPoly.totalDegree ≤ 2 ^ max l.depth r.depth :=
      le_trans ihl (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    have hr : r.toPoly.totalDegree ≤ 2 ^ max l.depth r.depth :=
      le_trans ihr (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    calc (l.toPoly - r.toPoly).totalDegree
        ≤ max l.toPoly.totalDegree r.toPoly.totalDegree := MvPolynomial.totalDegree_sub _ _
      _ ≤ 2 ^ max l.depth r.depth := max_le hl hr
      _ ≤ 2 ^ (max l.depth r.depth + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
  | mul l r ihl ihr =>
    dsimp only [toPoly, depth]
    have hl : l.toPoly.totalDegree ≤ 2 ^ max l.depth r.depth :=
      le_trans ihl (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    have hr : r.toPoly.totalDegree ≤ 2 ^ max l.depth r.depth :=
      le_trans ihr (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    calc (l.toPoly * r.toPoly).totalDegree
        ≤ l.toPoly.totalDegree + r.toPoly.totalDegree := MvPolynomial.totalDegree_mul _ _
      _ ≤ 2 ^ max l.depth r.depth + 2 ^ max l.depth r.depth := Nat.add_le_add hl hr
      _ = 2 ^ (max l.depth r.depth + 1) := by rw [pow_succ']; ring

/-- **Unconditional Arithmetic Circuit Depth Floor on Bitcoin's `secp256k1` (Exact):**
Every fan-in-2 arithmetic circuit over `𝔽_p` computing exact `secp256k1` ECDLP on all non-zero
points of `⟨G⟩` has **`depth ≥ 252`**. -/
theorem secp256k1_exact_arith_depth_ge_252 (C : ArithCircuit)
    (hC : ∀ k : ℕ, 1 ≤ k → k < n → C.eval (ptX k) (ptY k) = (k : ZMod p)) :
    252 ≤ C.depth := by
  have hpoly : ∀ k : ℕ, 1 ≤ k → k < n → PolyMatchesAt C.toPoly k := fun k hk1 hkn => by
    unfold PolyMatchesAt
    rw [← C.eval_eq_toPoly]
    exact hC k hk1 hkn
  have hgt : 2 ^ 251 < C.toPoly.totalDegree := secp256k1_exact_poly_degree_gt_2pow251 C.toPoly hpoly
  have hle : C.toPoly.totalDegree ≤ 2 ^ C.depth := C.totalDegree_le_two_pow_depth
  by_contra hlt
  push Not at hlt
  have hpow : 2 ^ C.depth ≤ 2 ^ 251 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- **Unconditional Arithmetic Circuit Depth Floor on Bitcoin's `secp256k1` (`7/8`-Approximate):**
Every fan-in-2 arithmetic circuit over `𝔽_p` matching `secp256k1` ECDLP on at least `7/8` of
non-zero points of `⟨G⟩` has **`depth ≥ 250`**. -/
theorem secp256k1_partial_arith_depth_ge_250 (C : ArithCircuit)
    (happrox : 8 * (open Classical in
      ((Finset.Icc 1 (n - 1)).filter fun k => C.eval (ptX k) (ptY k) ≠ (k : ZMod p)).card) ≤
        n - 1) :
    250 ≤ C.depth := by
  have hpoly_approx : 8 * (open Classical in
      ((Finset.Icc 1 (n - 1)).filter fun k => ¬ PolyMatchesAt C.toPoly k).card) ≤ n - 1 := by
    have hfilt : (open Classical in
        (Finset.Icc 1 (n - 1)).filter fun k => ¬ PolyMatchesAt C.toPoly k) =
      (open Classical in
        (Finset.Icc 1 (n - 1)).filter fun k => C.eval (ptX k) (ptY k) ≠ (k : ZMod p)) := by
      classical
      ext k
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [PolyMatchesAt, C.eval_eq_toPoly, ne_eq]
    rwa [hfilt]
  have hgt : 2 ^ 249 < C.toPoly.totalDegree :=
    secp256k1_partial_poly_degree_gt_2pow249 C.toPoly hpoly_approx
  have hle : C.toPoly.totalDegree ≤ 2 ^ C.depth := C.totalDegree_le_two_pow_depth
  by_contra hlt
  push Not at hlt
  have hpow : 2 ^ C.depth ≤ 2 ^ 249 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Pure multiplicative depth bound: even with free unbounded-depth additions and subtractions,
`C.toPoly.totalDegree ≤ 2 ^ C.mulDepth`. -/
theorem ArithCircuit.totalDegree_le_two_pow_mulDepth (C : ArithCircuit) :
    C.toPoly.totalDegree ≤ 2 ^ C.mulDepth := by
  induction C with
  | const c => simp [toPoly, mulDepth]
  | varX => simp [toPoly, mulDepth]
  | varY => simp [toPoly, mulDepth]
  | add l r ihl ihr =>
      dsimp only [toPoly, mulDepth]
      have hl : l.toPoly.totalDegree ≤ 2 ^ max l.mulDepth r.mulDepth :=
        le_trans ihl (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
      have hr : r.toPoly.totalDegree ≤ 2 ^ max l.mulDepth r.mulDepth :=
        le_trans ihr (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
      exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le hl hr)
  | sub l r ihl ihr =>
      dsimp only [toPoly, mulDepth]
      have hl : l.toPoly.totalDegree ≤ 2 ^ max l.mulDepth r.mulDepth :=
        le_trans ihl (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
      have hr : r.toPoly.totalDegree ≤ 2 ^ max l.mulDepth r.mulDepth :=
        le_trans ihr (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
      exact le_trans (MvPolynomial.totalDegree_sub _ _) (max_le hl hr)
  | mul l r ihl ihr =>
      dsimp only [toPoly, mulDepth]
      have hl : l.toPoly.totalDegree ≤ 2 ^ max l.mulDepth r.mulDepth :=
        le_trans ihl (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
      have hr : r.toPoly.totalDegree ≤ 2 ^ max l.mulDepth r.mulDepth :=
        le_trans ihr (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
      calc (l.toPoly * r.toPoly).totalDegree
          ≤ l.toPoly.totalDegree + r.toPoly.totalDegree := MvPolynomial.totalDegree_mul _ _
        _ ≤ 2 ^ max l.mulDepth r.mulDepth + 2 ^ max l.mulDepth r.mulDepth := Nat.add_le_add hl hr
        _ = 2 ^ (max l.mulDepth r.mulDepth + 1) := by rw [pow_succ']; ring

/-- Even with FREE `+` and `-` gates, exact `secp256k1` polynomial circuits need `mulDepth ≥ 252`. -/
theorem secp256k1_exact_arith_mulDepth_ge_252 (C : ArithCircuit)
    (hC : ∀ k : ℕ, 1 ≤ k → k < n → C.eval (ptX k) (ptY k) = (k : ZMod p)) :
    252 ≤ C.mulDepth := by
  have hpoly : ∀ k : ℕ, 1 ≤ k → k < n → PolyMatchesAt C.toPoly k := fun k hk1 hkn => by
    unfold PolyMatchesAt; rw [← C.eval_eq_toPoly]; exact hC k hk1 hkn
  have hgt := secp256k1_exact_poly_degree_gt_2pow251 C.toPoly hpoly
  have hle := C.totalDegree_le_two_pow_mulDepth
  by_contra hlt; push Not at hlt
  have hpow : 2 ^ C.mulDepth ≤ 2 ^ 251 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Even with FREE `+` and `-` gates, `7/8`-approx `secp256k1` polynomial circuits need `mulDepth ≥ 250`. -/
theorem secp256k1_partial_arith_mulDepth_ge_250 (C : ArithCircuit)
    (happrox : 8 * (open Classical in
      ((Finset.Icc 1 (n - 1)).filter fun k => C.eval (ptX k) (ptY k) ≠ (k : ZMod p)).card) ≤
        n - 1) :
    250 ≤ C.mulDepth := by
  have hpoly_approx : 8 * (open Classical in
      ((Finset.Icc 1 (n - 1)).filter fun k => ¬ PolyMatchesAt C.toPoly k).card) ≤ n - 1 := by
    have hfilt : (open Classical in
        (Finset.Icc 1 (n - 1)).filter fun k => ¬ PolyMatchesAt C.toPoly k) =
      (open Classical in
        (Finset.Icc 1 (n - 1)).filter fun k => C.eval (ptX k) (ptY k) ≠ (k : ZMod p)) := by
      classical
      ext k
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [PolyMatchesAt, C.eval_eq_toPoly, ne_eq]
    rwa [hfilt]
  have hgt := secp256k1_partial_poly_degree_gt_2pow249 C.toPoly hpoly_approx
  have hle := C.totalDegree_le_two_pow_mulDepth
  by_contra hlt; push Not at hlt
  have hpow : 2 ^ C.mulDepth ≤ 2 ^ 249 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

end RhoFloor.AlgebraicFloor
