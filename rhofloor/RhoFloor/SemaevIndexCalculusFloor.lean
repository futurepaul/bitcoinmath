module

public import RhoFloor.NoAlgebraicShortcutFloor
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Sym.Card
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Wave 18 Border Shield #7: Semaev Summation Polynomials, Degree Doubling, Macaulay Explosion & Free-Genie Index-Calculus Counting Floors

This module formalizes **Border Shield #7** against elliptic-curve index calculus via Semaev's
summation polynomials across four integrated pillars:

1. **Section 1 — Exact Semaev Summation Polynomials `S_2`, `S_3` on Short Weierstrass Curves &
   Mathlib `WeierstrassCurve.Affine.Point`:**
   * Explicit formulas `semaev2` and `semaev3` over any commutative ring `R`, with full `S_3`
     permutation symmetry (`semaev3_symm_12`, `semaev3_symm_23`, `semaev3_symm_13`, `semaev3_perm`).
   * **Unconditional geometric characterization (`semaev3_eq_zero_iff_signed_sum_zero`):**
     for ANY three affine nonsingular points `P₁, P₂, P₃` on ANY short Weierstrass curve
     `y² = x³ + a·x + b` over ANY field `K` with `2 ≠ 0` (covering secant addition, tangent
     doubling, negation, AND 2-torsion without extra non-degeneracy hypotheses!),
     `semaev3 a b x₁ x₂ x₃ = 0 ↔ P₁ + P₂ + P₃ = 0 ∨ P₁ + P₂ - P₃ = 0 ∨ P₁ - P₂ + P₃ = 0 ∨ P₁ - P₂ - P₃ = 0`.
   * Direct instantiation on Bitcoin's `Secp256k1.curve` (`a = 0, b = 7`) plus exact degree
     profile (`degreeOf i = 2` for every `i : Fin 3`, `totalDegree = 4`, univariate `natDegree = 2`).

2. **Section 2 — Recursive `m`-Variable Semaev Polynomials, Sylvester Resultant Degree Bounds,
   Exponential `2^{m-2}` Degree Doubling & Macaulay Matrix Explosion:**
   * General Sylvester resultant degree theorems directly on Mathlib's `Polynomial.resultant`:
     bivariate `sylvester_resultant_natDegree_le`, multivariate per-variable
     `sylvester_resultant_mv_degreeOf_le`, and the sharp **Bézout weighted resultant theorem**
     `sylvester_resultant_mv_totalDegree_bezout_le` (`≤ p * D_g + q * D_f - p * q`).
   * Genuine recursive `m`-variable Semaev summation polynomials `semaevPoly a b m : MvPolynomial (Fin m) R`
     constructed via `Polynomial.resultant` for ALL `m ≥ 2`, proving by induction:
     `(semaevPoly a b m).degreeOf i ≤ 2 ^ (m - 2)`, `(semaevPoly a b m).totalDegree ≤ (m - 1) * 2 ^ (m - 2)`,
     and geometric vanishing `semaevPoly_vanishes_on_zero_sum` on any short Weierstrass curve!
   * Macaulay / XL / Gröbner linearization matrix column count `macaulayCols v D := Nat.choose (v + D) D`,
     proved equal to `Fintype.card (Sym (Fin (v + 1)) D)`, with monotonicity, power lower bound
     `(v + 1) ^ D ≤ D! * macaulayCols v D`, and concrete kernel-certified explosions (`> 2^111`
     at `S_5, v = 128`; `> 2^141` at `S_5, v = 256`; `> 2^138` at `S_6, v = 64`; `> 2^261` at `S_6, v = 256`).

3. **Section 3 — Unconditional `m`-Summand Factor-Base Index-Calculus Counting Squeeze (Even With a
   FREE Zero-Cost Splitting Genie!):**
   * Exact unsigned (`unsignedSumset F m`) and signed (`signedSumset F m`) `m`-summand sumsets on
     ANY finite abelian group `G`, with exact stars-and-bars coverage ceilings
     `(unsignedSumset F m).card ≤ Nat.choose (F.card + m - 1) m` and
     `(signedSumset F m).card ≤ Nat.choose (2 * F.card + m) m`.
   * Sharp binomial monotonicity (`choose_two_mul_add_div_mono`) yielding a pure-`ℕ`, zero-rounding
     **Free-Genie Tradeoff Squeeze** (`indexCalculus_freeGenie_tradeoff`, `indexCalculus_wiedemann_floor`)
     and memory-capped LA-free relation floor (`indexCalculus_memoryCapped_rel_floor`).
   * Concrete kernel-verified floors on Bitcoin's `secp256k1` (`m = 2..6`: `> 2^169, 2^127, 2^102, 2^85, 2^74`
     under Wiedemann; `> 2^211, 2^169, 2^127, 2^85` for `B ≤ 2^43` with free LA) and across ALL FIVE
     `secp384k1` candidates (`m = 2..6`: `> 2^255, 2^191, 2^153, 2^128, 2^110` under Wiedemann — keeping
     even `m = 5` strictly above `2^128` with a free splitting genie!).

4. **Section 4 — Shield #7 Integration (`SemaevIndexCalculusShield` & `SevenShieldFortress`):**
   * Packages all three anti-index-calculus pillars into `SemaevIndexCalculusShield` and composes
     seamlessly with `RhoFloor.NoAlgebraicShortcutFloor`'s 6 shields into `SevenShieldFortress`,
     verified end-to-end on Bitcoin's `secp256k1` (`secp256k1_seven_shield_fortress`) and
     `Roasbeef/secp384k1 Twist-Optimal b = 11` (`roasbeefTwistOptB11_seven_shield_fortress`).
-/

@[expose] public section

set_option exponentiation.threshold 1024
set_option maxRecDepth 16384

namespace RhoFloor.SemaevIndexCalculusFloor

open RhoFloor.Secp256k1
open RhoFloor.Secp384k1CurveFloor
open RhoFloor.NoAlgebraicShortcutFloor
open RhoFloor.PadicTwoClockFloor
open OracleComp OracleSpec GroupModel DiffieHellman
open scoped Polynomial ENNReal

/-! ## Section 1: Exact Semaev Summation Polynomials `S_2`, `S_3` on Short Weierstrass Curves -/

/-- Second Semaev summation polynomial `S_2(x₁, x₂) = x₁ - x₂` over any commutative ring `R`. -/
def semaev2 {R : Type*} [CommRing R] (x₁ x₂ : R) : R :=
  x₁ - x₂

/-- Third Semaev summation polynomial `S_3(a, b; x₁, x₂, x₃)` for a short Weierstrass curve
`y² = x³ + a·x + b` over any commutative ring `R`. -/
def semaev3 {R : Type*} [CommRing R] (a b x₁ x₂ x₃ : R) : R :=
  (x₁ - x₂) ^ 2 * x₃ ^ 2 -
    2 * ((x₁ + x₂) * (x₁ * x₂ + a) + 2 * b) * x₃ +
    (x₁ * x₂ - a) ^ 2 - 4 * b * (x₁ + x₂)

/-- Manifestly symmetric expanded form of `semaev3`. -/
theorem semaev3_expanded_eq {R : Type*} [CommRing R] (a b x₁ x₂ x₃ : R) :
    semaev3 a b x₁ x₂ x₃ =
      (x₁ ^ 2 * x₂ ^ 2 + x₂ ^ 2 * x₃ ^ 2 + x₃ ^ 2 * x₁ ^ 2) -
      2 * x₁ * x₂ * x₃ * (x₁ + x₂ + x₃) -
      2 * a * (x₁ * x₂ + x₂ * x₃ + x₃ * x₁) -
      4 * b * (x₁ + x₂ + x₃) + a ^ 2 := by
  unfold semaev3
  ring

theorem semaev3_symm_12 {R : Type*} [CommRing R] (a b x₁ x₂ x₃ : R) :
    semaev3 a b x₁ x₂ x₃ = semaev3 a b x₂ x₁ x₃ := by
  unfold semaev3
  ring

theorem semaev3_symm_23 {R : Type*} [CommRing R] (a b x₁ x₂ x₃ : R) :
    semaev3 a b x₁ x₂ x₃ = semaev3 a b x₁ x₃ x₂ := by
  unfold semaev3
  ring

theorem semaev3_symm_13 {R : Type*} [CommRing R] (a b x₁ x₂ x₃ : R) :
    semaev3 a b x₁ x₂ x₃ = semaev3 a b x₃ x₂ x₁ := by
  unfold semaev3
  ring

/-- Full `S_3` permutation invariance of `semaev3` under every `σ : Equiv.Perm (Fin 3)`. -/
theorem semaev3_perm {R : Type*} [CommRing R] (a b : R) (x : Fin 3 → R)
    (σ : Equiv.Perm (Fin 3)) :
    semaev3 a b (x (σ 0)) (x (σ 1)) (x (σ 2)) = semaev3 a b (x 0) (x 1) (x 2) := by
  have h01 : σ 0 ≠ σ 1 := fun h => by have := σ.injective h; omega
  have h02 : σ 0 ≠ σ 2 := fun h => by have := σ.injective h; omega
  have h12 : σ 1 ≠ σ 2 := fun h => by have := σ.injective h; omega
  generalize ha0 : σ 0 = i0 at h01 h02
  generalize ha1 : σ 1 = i1 at h01 h12
  generalize ha2 : σ 2 = i2 at h02 h12
  fin_cases i0 <;> fin_cases i1 <;> fin_cases i2 <;> simp_all [semaev3] <;> ring

/-! ### 1A. Algebraic Factorization Identities for `S_3` (Secant, Tangent Doubling & 2-Torsion) -/

/-- **Exact Secant Factorization of `S_3`:**
When `y₁² = x₁³ + a x₁ + b`, `y₂² = x₂³ + a x₂ + b`, and `x₁ ≠ x₂` in a field `K`,
`S_3(x₁, x₂, x₃) = (x₁ - x₂)² · (x₃ - x(P₁ + P₂)) · (x₃ - x(P₁ - P₂))`. -/
theorem semaev3_secant_factorization {K : Type*} [Field K] {a b x₁ y₁ x₂ y₂ : K}
    (heq₁ : y₁ ^ 2 = x₁ ^ 3 + a * x₁ + b)
    (heq₂ : y₂ ^ 2 = x₂ ^ 3 + a * x₂ + b)
    (hx : x₁ ≠ x₂) (x₃ : K) :
    semaev3 a b x₁ x₂ x₃ =
      (x₁ - x₂) ^ 2 *
        (x₃ - (((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂)) *
        (x₃ - (((y₁ + y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂)) := by
  have hne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  have h1 : (x₁ - x₂) ^ 2 *
      (x₃ - (((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂)) *
      (x₃ - (((y₁ + y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂)) =
      (((x₁ - x₂) ^ 2 * x₃ - ((y₁ - y₂) ^ 2 - (x₁ + x₂) * (x₁ - x₂) ^ 2)) *
       ((x₁ - x₂) ^ 2 * x₃ - ((y₁ + y₂) ^ 2 - (x₁ + x₂) * (x₁ - x₂) ^ 2))) / (x₁ - x₂) ^ 2 := by
    field_simp [hne]
    ring
  have h2 : ((x₁ - x₂) ^ 2 * x₃ - ((y₁ - y₂) ^ 2 - (x₁ + x₂) * (x₁ - x₂) ^ 2)) *
      ((x₁ - x₂) ^ 2 * x₃ - ((y₁ + y₂) ^ 2 - (x₁ + x₂) * (x₁ - x₂) ^ 2)) =
      (x₁ - x₂) ^ 4 * x₃ ^ 2 -
      2 * (y₁ ^ 2 + y₂ ^ 2 - (x₁ + x₂) * (x₁ - x₂) ^ 2) * (x₁ - x₂) ^ 2 * x₃ +
      (y₁ ^ 2 + y₂ ^ 2 - (x₁ + x₂) * (x₁ - x₂) ^ 2) ^ 2 - 4 * y₁ ^ 2 * y₂ ^ 2 := by
    ring
  rw [h1, h2, heq₁, heq₂]
  unfold semaev3
  field_simp [hne]
  ring

/-- **Exact Tangent-Doubling Factorization of `S_3`:**
When `x₁ = x₂`, `y₁² = x₁³ + a x₁ + b`, `2 ≠ 0`, and `y₁ ≠ 0`,
`S_3(x₁, x₁, x₃) = -(4 · y₁²) · (x₃ - x(2 P₁))`. -/
theorem semaev3_tangent_factorization {K : Type*} [Field K] {a b x₁ y₁ : K}
    (heq₁ : y₁ ^ 2 = x₁ ^ 3 + a * x₁ + b)
    (h2 : (2 : K) ≠ 0) (hy₁ : y₁ ≠ 0) (x₃ : K) :
    semaev3 a b x₁ x₁ x₃ =
      -(4 * y₁ ^ 2) * (x₃ - (((3 * x₁ ^ 2 + a) / (2 * y₁)) ^ 2 - x₁ - x₁)) := by
  have h2y : 2 * y₁ ≠ 0 := mul_ne_zero h2 hy₁
  unfold semaev3
  field_simp [h2y]
  rw [heq₁]
  ring

/-- **Exact 2-Torsion Evaluation of `S_3`:**
When `x₁ = x₂` and `y₁ = 0` (so `x₁³ + a x₁ + b = 0`), `S_3(x₁, x₁, x₃) = (3 x₁² + a)²`. -/
theorem semaev3_two_torsion_eq {R : Type*} [CommRing R] {a b x₁ : R}
    (hroot : x₁ ^ 3 + a * x₁ + b = 0) (x₃ : R) :
    semaev3 a b x₁ x₁ x₃ = (3 * x₁ ^ 2 + a) ^ 2 := by
  unfold semaev3
  linear_combination (-4 * x₃ - 8 * x₁) * hroot

/-! ### 1B. Unconditional Geometric Characterization on Mathlib `WeierstrassCurve.Affine.Point` -/

section ShortWeierstrassGeometry

variable {K : Type*} [Field K]

private theorem short_equation_iff {W : WeierstrassCurve.Affine K} {a b : K}
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) (ha₄ : W.a₄ = a) (ha₆ : W.a₆ = b)
    (x y : K) :
    W.Equation x y ↔ y ^ 2 = x ^ 3 + a * x + b := by
  rw [WeierstrassCurve.Affine.equation_iff, ha₁, ha₂, ha₃, ha₄, ha₆]
  constructor <;> intro h <;> linear_combination h

private theorem short_negY {W : WeierstrassCurve.Affine K}
    (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0) (x y : K) :
    W.negY x y = -y := by
  rw [WeierstrassCurve.Affine.negY, ha₁, ha₃]
  ring

private theorem short_addX {W : WeierstrassCurve.Affine K}
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (x₁ x₂ ℓ : K) :
    W.addX x₁ x₂ ℓ = ℓ ^ 2 - x₁ - x₂ := by
  rw [WeierstrassCurve.Affine.addX, ha₁, ha₂]
  ring

private theorem short_slope_doubling [DecidableEq K] {W : WeierstrassCurve.Affine K} {a : K}
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) (ha₄ : W.a₄ = a)
    {x y : K} (hyneg : y ≠ W.negY x y) :
    W.slope x x y y = (3 * x ^ 2 + a) / (2 * y) := by
  rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hyneg, short_negY ha₁ ha₃, ha₁, ha₂, ha₄]
  congr 1 <;> ring

private theorem short_nonsingular_two_torsion_deriv_ne_zero {W : WeierstrassCurve.Affine K} {a : K}
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) (ha₄ : W.a₄ = a)
    {x : K} (hns : W.Nonsingular x 0) :
    3 * x ^ 2 + a ≠ 0 := by
  have hiff := (W.nonsingular_iff x 0).mp hns
  rcases hiff.2 with hX | hY
  · rw [ha₁, ha₂, ha₄] at hX
    intro h0
    apply hX
    linear_combination -h0
  · exfalso
    apply hY
    rw [ha₁, ha₃]
    ring

private theorem short_some_X_eq_iff_eq_or_eq_neg {W : WeierstrassCurve.Affine K}
    {x₁ y₁ x₂ y₂ : K} {h₁ : W.Nonsingular x₁ y₁} {h₂ : W.Nonsingular x₂ y₂} :
    x₁ = x₂ ↔
      WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ = WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ ∨
      WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ = -(WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) := by
  constructor
  · intro hx
    rcases WeierstrassCurve.Affine.Y_eq_of_X_eq h₁.1 h₂.1 hx with hy | hy
    · left
      subst hx; subst hy; rfl
    · right
      rw [WeierstrassCurve.Affine.Point.neg_some]
      subst hx; subst hy; rfl
  · rintro (heq | hneg)
    · cases heq; rfl
    · rw [WeierstrassCurve.Affine.Point.neg_some] at hneg
      cases hneg; rfl

/-- **Exact `S_2` Geometric Characterization on Mathlib `WeierstrassCurve.Affine.Point`:**
For any two affine nonsingular points `P₁ = (x₁, y₁)` and `P₂ = (x₂, y₂)` on a short Weierstrass
curve, `semaev2 x₁ x₂ = 0 ↔ P₁ + P₂ = 0 ∨ P₁ - P₂ = 0`. -/
theorem semaev2_eq_zero_iff_points [DecidableEq K] {W : WeierstrassCurve.Affine K}
    {x₁ y₁ x₂ y₂ : K} {h₁ : W.Nonsingular x₁ y₁} {h₂ : W.Nonsingular x₂ y₂} :
    semaev2 x₁ x₂ = 0 ↔
      WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ + WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ = 0 ∨
      WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ - WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ = 0 := by
  unfold semaev2
  rw [sub_eq_zero, short_some_X_eq_iff_eq_or_eq_neg (h₁ := h₁) (h₂ := h₂)]
  constructor
  · rintro (heq | hneg)
    · right; rw [heq, sub_self]
    · left; rw [hneg, neg_add_cancel]
  · rintro (hadd | hsub)
    · right; exact eq_neg_of_add_eq_zero_left hadd
    · left; exact sub_eq_zero.mp hsub

/-- **Semaev's Exact `S_3` Geometric Theorem (Unconditional Iff on Mathlib `WeierstrassCurve.Affine.Point`):**
For ANY short Weierstrass curve `y² = x³ + a·x + b` over ANY field `K` with `2 ≠ 0` and ANY three
affine nonsingular points `P₁ = (x₁, y₁)`, `P₂ = (x₂, y₂)`, `P₃ = (x₃, y₃)`:
`semaev3 a b x₁ x₂ x₃ = 0` holds **if and only if** some signed sum vanishes:
`P₁ + P₂ + P₃ = 0 ∨ P₁ + P₂ - P₃ = 0 ∨ P₁ - P₂ + P₃ = 0 ∨ P₁ - P₂ - P₃ = 0`!
(Handles secant addition `x₁ ≠ x₂`, tangent doubling `P₁ = P₂`, inverse pairs `P₁ = -P₂`,
AND 2-torsion points `y₁ = 0` uniformly with zero degenerate exclusions!) -/
theorem semaev3_eq_zero_iff_signed_sum_zero [DecidableEq K]
    {W : WeierstrassCurve.Affine K} {a b : K}
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) (ha₄ : W.a₄ = a) (ha₆ : W.a₆ = b)
    (h2 : (2 : K) ≠ 0)
    {x₁ y₁ x₂ y₂ x₃ y₃ : K}
    {h₁ : W.Nonsingular x₁ y₁} {h₂ : W.Nonsingular x₂ y₂} {h₃ : W.Nonsingular x₃ y₃} :
    semaev3 a b x₁ x₂ x₃ = 0 ↔
      WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ + WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ +
        WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ = 0 ∨
      WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ + WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ -
        WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ = 0 ∨
      WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ - WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ +
        WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ = 0 ∨
      WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ - WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ -
        WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ = 0 := by
  set P₁ : W.Point := .some x₁ y₁ h₁
  set P₂ : W.Point := .some x₂ y₂ h₂
  set P₃ : W.Point := .some x₃ y₃ h₃
  have heq₁ : y₁ ^ 2 = x₁ ^ 3 + a * x₁ + b :=
    (short_equation_iff ha₁ ha₂ ha₃ ha₄ ha₆ x₁ y₁).mp h₁.1
  have heq₂ : y₂ ^ 2 = x₂ ^ 3 + a * x₂ + b :=
    (short_equation_iff ha₁ ha₂ ha₃ ha₄ ha₆ x₂ y₂).mp h₂.1
  have hP3_ne : P₃ ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero h₃
  have hnegP2 : -P₂ = .some x₂ (-y₂) (by
      simpa only [short_negY ha₁ ha₃] using (WeierstrassCurve.Affine.nonsingular_neg x₂ y₂).mpr h₂) := by
    change -WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ = _
    rw [WeierstrassCurve.Affine.Point.neg_some]
    congr 1
    exact short_negY ha₁ ha₃ x₂ y₂
  by_cases hx : x₁ = x₂
  · -- Case `x₁ = x₂`: doubling, negation, or 2-torsion
    subst hx
    by_cases hy₁ : y₁ = 0
    · -- Subcase 2-torsion: `y₁ = 0` implies `y₂ = 0`, so `P₁ = P₂ = -P₂`, `2•P₁ = 0`
      have hy₂ : y₂ = 0 := by
        have hsq : y₂ ^ 2 = 0 := by rw [heq₂, ← heq₁, hy₁]; ring
        exact sq_eq_zero_iff.mp hsq
      have hroot : x₁ ^ 3 + a * x₁ + b = 0 := by
        rw [← heq₁, hy₁]; ring
      have hderiv : 3 * x₁ ^ 2 + a ≠ 0 := by
        have hns0 : W.Nonsingular x₁ 0 := by rwa [← hy₁]
        exact short_nonsingular_two_torsion_deriv_ne_zero ha₁ ha₂ ha₃ ha₄ hns0
      have hS3_ne : semaev3 a b x₁ x₁ x₃ ≠ 0 := by
        rw [semaev3_two_torsion_eq hroot x₃]
        exact pow_ne_zero 2 hderiv
      have hadd0 : P₁ + P₂ = 0 := by
        apply WeierstrassCurve.Affine.Point.add_of_Y_eq rfl
        rw [short_negY ha₁ ha₃, hy₁, hy₂, neg_zero]
      have hsub0 : P₁ - P₂ = 0 := by
        rw [sub_eq_add_neg, hnegP2]
        apply WeierstrassCurve.Affine.Point.add_of_Y_eq rfl
        rw [short_negY ha₁ ha₃, hy₁, hy₂, neg_zero, neg_zero]
      constructor
      · intro h0; exact absurd h0 hS3_ne
      · rintro (h | h | h | h)
        · rw [hadd0, zero_add] at h; exact absurd h hP3_ne
        · rw [hadd0, zero_sub, neg_eq_zero] at h; exact absurd h hP3_ne
        · rw [hsub0, zero_add] at h; exact absurd h hP3_ne
        · rw [hsub0, zero_sub, neg_eq_zero] at h; exact absurd h hP3_ne
    · -- Subcase `y₁ ≠ 0`: either `y₁ = y₂` (`P₁ = P₂`) or `y₁ = -y₂` (`P₁ = -P₂`)
      have hyneg₁ : y₁ ≠ W.negY x₁ y₁ := by
        rw [short_negY ha₁ ha₃]
        intro heq
        have h2y : (2 : K) * y₁ = 0 := by linear_combination heq
        exact mul_ne_zero h2 hy₁ h2y
      have hdbl_pt : P₁ + P₁ = .some (W.addX x₁ x₁ (W.slope x₁ x₁ y₁ y₁))
          (W.addY x₁ x₁ y₁ (W.slope x₁ x₁ y₁ y₁))
          (WeierstrassCurve.Affine.nonsingular_add h₁ h₁ (fun hxy => hyneg₁ hxy.2)) :=
        WeierstrassCurve.Affine.Point.add_self_of_Y_ne hyneg₁
      have hdbl_x : W.addX x₁ x₁ (W.slope x₁ x₁ y₁ y₁) =
          ((3 * x₁ ^ 2 + a) / (2 * y₁)) ^ 2 - x₁ - x₁ := by
        rw [short_addX ha₁ ha₂, short_slope_doubling ha₁ ha₂ ha₃ ha₄ hyneg₁]
      have h4y_ne : -(4 * y₁ ^ 2) ≠ 0 := by
        have h4 : (4 : K) = 2 ^ 2 := by ring
        rw [h4]
        exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 h2) (pow_ne_zero 2 hy₁))
      have hS3_iff : semaev3 a b x₁ x₁ x₃ = 0 ↔ P₃ = P₁ + P₁ ∨ P₃ = -(P₁ + P₁) := by
        rw [semaev3_tangent_factorization heq₁ h2 hy₁ x₃, mul_eq_zero,
          or_iff_right h4y_ne, sub_eq_zero, ← hdbl_x, hdbl_pt]
        exact short_some_X_eq_iff_eq_or_eq_neg
      rcases WeierstrassCurve.Affine.Y_eq_of_X_eq h₁.1 h₂.1 rfl with hy_eq | hy_neg
      · -- `y₁ = y₂`, so `P₂ = P₁`, `P₁ + P₂ = P₁ + P₁`, and `P₁ - P₂ = 0`
        have hP2_eq : P₂ = P₁ := by
          change WeierstrassCurve.Affine.Point.some x₁ y₂ h₂ =
            WeierstrassCurve.Affine.Point.some x₁ y₁ h₁
          subst hy_eq; rfl
        rw [hS3_iff, hP2_eq, sub_self]
        constructor
        · rintro (heq | hneg)
          · right; left; rw [heq, sub_self]
          · left; rw [hneg, add_neg_cancel]
        · rintro (h | h | h | h)
          · right; exact eq_neg_of_add_eq_zero_right h
          · left; exact (sub_eq_zero.mp h).symm
          · rw [zero_add] at h; exact absurd h hP3_ne
          · rw [zero_sub, neg_eq_zero] at h; exact absurd h hP3_ne
      · -- `y₁ = W.negY x₁ y₂ = -y₂`, so `P₂ = -P₁`, `P₁ + P₂ = 0`, and `P₁ - P₂ = P₁ + P₁`
        have hP2_eq : P₂ = -P₁ := by
          rw [WeierstrassCurve.Affine.Point.neg_some]
          change WeierstrassCurve.Affine.Point.some x₁ y₂ h₂ = _
          have hy2_eq : y₂ = W.negY x₁ y₁ := by
            rw [short_negY ha₁ ha₃] at hy_neg ⊢
            linear_combination hy_neg
          subst hy2_eq; rfl
        rw [hS3_iff, hP2_eq, add_neg_cancel, sub_neg_eq_add]
        constructor
        · rintro (heq | hneg)
          · right; right; right; rw [heq, sub_self]
          · right; right; left; rw [hneg, add_neg_cancel]
        · rintro (h | h | h | h)
          · rw [zero_add] at h; exact absurd h hP3_ne
          · rw [zero_sub, neg_eq_zero] at h; exact absurd h hP3_ne
          · right; exact eq_neg_of_add_eq_zero_right h
          · left; exact (sub_eq_zero.mp h).symm
  · -- Case `x₁ ≠ x₂`: distinct-`x` secant case
    have hadd_pt : P₁ + P₂ = .some (W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂))
        (W.addY x₁ x₂ y₁ (W.slope x₁ x₂ y₁ y₂))
        (WeierstrassCurve.Affine.nonsingular_add h₁ h₂ (fun hxy => hx hxy.1)) :=
      WeierstrassCurve.Affine.Point.add_of_X_ne hx
    have hns_neg2 : W.Nonsingular x₂ (-y₂) := by
      simpa only [short_negY ha₁ ha₃] using (WeierstrassCurve.Affine.nonsingular_neg x₂ y₂).mpr h₂
    have hsub_pt : P₁ - P₂ = .some (W.addX x₁ x₂ (W.slope x₁ x₂ y₁ (-y₂)))
        (W.addY x₁ x₂ y₁ (W.slope x₁ x₂ y₁ (-y₂)))
        (WeierstrassCurve.Affine.nonsingular_add h₁ hns_neg2 (fun hxy => hx hxy.1)) := by
      rw [sub_eq_add_neg, hnegP2]
      exact WeierstrassCurve.Affine.Point.add_of_X_ne hx
    have hx_plus : W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) =
        ((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂ := by
      rw [short_addX ha₁ ha₂, WeierstrassCurve.Affine.slope_of_X_ne hx]
    have hx_minus : W.addX x₁ x₂ (W.slope x₁ x₂ y₁ (-y₂)) =
        ((y₁ + y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂ := by
      rw [short_addX ha₁ ha₂, WeierstrassCurve.Affine.slope_of_X_ne hx, sub_neg_eq_add]
    have hsq_ne : (x₁ - x₂) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hx)
    rw [semaev3_secant_factorization heq₁ heq₂ hx x₃, mul_assoc, mul_eq_zero,
      or_iff_right hsq_ne, mul_eq_zero, sub_eq_zero, sub_eq_zero, ← hx_plus, ← hx_minus]
    have hplus_iff : x₃ = W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) ↔
        P₃ = P₁ + P₂ ∨ P₃ = -(P₁ + P₂) := by
      rw [hadd_pt]
      exact short_some_X_eq_iff_eq_or_eq_neg
    have hminus_iff : x₃ = W.addX x₁ x₂ (W.slope x₁ x₂ y₁ (-y₂)) ↔
        P₃ = P₁ - P₂ ∨ P₃ = -(P₁ - P₂) := by
      rw [hsub_pt]
      exact short_some_X_eq_iff_eq_or_eq_neg
    rw [hplus_iff, hminus_iff]
    constructor
    · rintro ((heq | hneg) | (heq | hneg))
      · right; left; rw [heq, sub_self]
      · left; rw [hneg, add_neg_cancel]
      · right; right; right; rw [heq, sub_self]
      · right; right; left; rw [hneg, add_neg_cancel]
    · rintro (h | h | h | h)
      · left; right; exact eq_neg_of_add_eq_zero_right h
      · left; left; exact (sub_eq_zero.mp h).symm
      · right; right; exact eq_neg_of_add_eq_zero_right h
      · right; left; exact (sub_eq_zero.mp h).symm

/-- **Forward Semaev `S_3` Theorem:** If three affine points on a short Weierstrass curve
(`2 ≠ 0`) satisfy `P₁ + P₂ + P₃ = 0`, then `semaev3 a b x₁ x₂ x₃ = 0`. -/
theorem semaev3_eq_zero_of_add_add_eq_zero [DecidableEq K]
    {W : WeierstrassCurve.Affine K} {a b : K}
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) (ha₄ : W.a₄ = a) (ha₆ : W.a₆ = b)
    (h2 : (2 : K) ≠ 0)
    {x₁ y₁ x₂ y₂ x₃ y₃ : K}
    {h₁ : W.Nonsingular x₁ y₁} {h₂ : W.Nonsingular x₂ y₂} {h₃ : W.Nonsingular x₃ y₃}
    (hsum : WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
      WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ +
      WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ = 0) :
    semaev3 a b x₁ x₂ x₃ = 0 :=
  (semaev3_eq_zero_iff_signed_sum_zero ha₁ ha₂ ha₃ ha₄ ha₆ h2).mpr (Or.inl hsum)

/-- **Converse Semaev `S_3` Theorem:** If three affine points on a short Weierstrass curve
(`2 ≠ 0`) satisfy `semaev3 a b x₁ x₂ x₃ = 0`, then some signed sum vanishes. -/
theorem exists_sign_sum_zero_of_semaev3_eq_zero [DecidableEq K]
    {W : WeierstrassCurve.Affine K} {a b : K}
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) (ha₄ : W.a₄ = a) (ha₆ : W.a₆ = b)
    (h2 : (2 : K) ≠ 0)
    {x₁ y₁ x₂ y₂ x₃ y₃ : K}
    {h₁ : W.Nonsingular x₁ y₁} {h₂ : W.Nonsingular x₂ y₂} {h₃ : W.Nonsingular x₃ y₃}
    (hS3 : semaev3 a b x₁ x₂ x₃ = 0) :
    WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ + WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ +
      WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ = 0 ∨
    WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ + WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ -
      WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ = 0 ∨
    WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ - WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ +
      WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ = 0 ∨
    WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ - WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ -
      WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ = 0 :=
  (semaev3_eq_zero_iff_signed_sum_zero ha₁ ha₂ ha₃ ha₄ ha₆ h2).mp hS3

end ShortWeierstrassGeometry

/-! ### 1C. Direct Instantiation on Bitcoin's `Secp256k1.curve` (`a = 0, b = 7`) -/

private theorem two_ne_zero_zmod_prime_ge_five {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    (2 : ZMod p) ≠ 0 := by
  intro h0
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

/-- **Bitcoin `secp256k1` Forward `S_3` Theorem:**
For any three affine points `P₁, P₂, P₃` on `Secp256k1.affCurve` (`y² = x³ + 7` over `𝔽_p`),
`P₁ + P₂ + P₃ = 0 → semaev3 0 7 x₁ x₂ x₃ = 0`. -/
theorem secp256k1_semaev3_vanishes_on_zero_sum
    {x₁ y₁ x₂ y₂ x₃ y₃ : ZMod Secp256k1.p}
    {h₁ : Secp256k1.affCurve.Nonsingular x₁ y₁}
    {h₂ : Secp256k1.affCurve.Nonsingular x₂ y₂}
    {h₃ : Secp256k1.affCurve.Nonsingular x₃ y₃}
    (hsum : WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
      WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ +
      WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ = 0) :
    semaev3 (0 : ZMod Secp256k1.p) (7 : ZMod Secp256k1.p) x₁ x₂ x₃ = 0 :=
  semaev3_eq_zero_of_add_add_eq_zero (W := Secp256k1.affCurve) rfl rfl rfl rfl rfl
    (two_ne_zero_zmod_prime_ge_five (by decide)) hsum

/-- **Bitcoin `secp256k1` Exact `S_3` Characterization (Iff):**
On `Secp256k1.affCurve`, `semaev3 0 7 x₁ x₂ x₃ = 0` iff `P₁ ± P₂ ± P₃ = 0` for some signs. -/
theorem secp256k1_semaev3_char_iff
    {x₁ y₁ x₂ y₂ x₃ y₃ : ZMod Secp256k1.p}
    {h₁ : Secp256k1.affCurve.Nonsingular x₁ y₁}
    {h₂ : Secp256k1.affCurve.Nonsingular x₂ y₂}
    {h₃ : Secp256k1.affCurve.Nonsingular x₃ y₃} :
    semaev3 (0 : ZMod Secp256k1.p) (7 : ZMod Secp256k1.p) x₁ x₂ x₃ = 0 ↔
      WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ + WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ +
        WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ = 0 ∨
      WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ + WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ -
        WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ = 0 ∨
      WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ - WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ +
        WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ = 0 ∨
      WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ - WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ -
        WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ = 0 :=
  semaev3_eq_zero_iff_signed_sum_zero (W := Secp256k1.affCurve) rfl rfl rfl rfl rfl
    (two_ne_zero_zmod_prime_ge_five (by decide))

/-! ### 1D. Multivariate & Univariate Polynomial Representations and Exact Degree Profile of `S_2, S_3` -/

section SemaevPolyDegrees

variable {R : Type*} [CommRing R]

/-- `S_2` as a formal multivariate polynomial in `MvPolynomial (Fin 2) R`. -/
noncomputable def semaev2MvPoly : MvPolynomial (Fin 2) R :=
  MvPolynomial.X 0 - MvPolynomial.X 1

/-- `S_3` as a formal multivariate polynomial in `MvPolynomial (Fin 3) R`. -/
noncomputable def semaev3MvPoly (a b : R) : MvPolynomial (Fin 3) R :=
  (MvPolynomial.X 0 - MvPolynomial.X 1) ^ 2 * MvPolynomial.X 2 ^ 2 -
    MvPolynomial.C 2 *
      ((MvPolynomial.X 0 + MvPolynomial.X 1) *
        (MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.C a) +
        MvPolynomial.C (2 * b)) * MvPolynomial.X 2 +
    (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C a) ^ 2 -
    MvPolynomial.C (4 * b) * (MvPolynomial.X 0 + MvPolynomial.X 1)

/-- `S_3` viewed as a univariate quadratic polynomial in `X₃` with parameters `a, b, x₁, x₂`. -/
noncomputable def semaev3PolyX3 (a b x₁ x₂ : R) : R[X] :=
  Polynomial.C ((x₁ - x₂) ^ 2) * Polynomial.X ^ 2 -
    Polynomial.C (2 * ((x₁ + x₂) * (x₁ * x₂ + a) + 2 * b)) * Polynomial.X +
    Polynomial.C ((x₁ * x₂ - a) ^ 2 - 4 * b * (x₁ + x₂))

theorem eval_semaev2MvPoly (x : Fin 2 → R) :
    MvPolynomial.eval x (semaev2MvPoly (R := R)) = semaev2 (x 0) (x 1) := by
  simp [semaev2MvPoly, semaev2]

theorem eval_semaev3MvPoly (a b : R) (x : Fin 3 → R) :
    MvPolynomial.eval x (semaev3MvPoly a b) = semaev3 a b (x 0) (x 1) (x 2) := by
  simp [semaev3MvPoly, semaev3]

theorem eval_semaev3PolyX3 (a b x₁ x₂ x₃ : R) :
    (semaev3PolyX3 a b x₁ x₂).eval x₃ = semaev3 a b x₁ x₂ x₃ := by
  simp [semaev3PolyX3, semaev3]
  ring

private theorem fin3_mono_ne {a0 a1 a2 b0 b1 b2 : ℕ}
    (h : a0 ≠ b0 ∨ a1 ≠ b1 ∨ a2 ≠ b2) :
    (Finsupp.single (0 : Fin 3) a0 + Finsupp.single 1 a1 + Finsupp.single 2 a2 : Fin 3 →₀ ℕ) ≠
      Finsupp.single (0 : Fin 3) b0 + Finsupp.single 1 b1 + Finsupp.single 2 b2 := by
  intro heq
  rcases h with h0 | h1 | h2
  · have := congrArg (fun f => f (0 : Fin 3)) heq; simp at this; exact h0 this
  · have := congrArg (fun f => f (1 : Fin 3)) heq; simp at this; exact h1 this
  · have := congrArg (fun f => f (2 : Fin 3)) heq; simp at this; exact h2 this

private theorem mv_monomial_pow_eq (e0 e1 e2 : ℕ) (c : R) :
    MvPolynomial.monomial
      (Finsupp.single (0 : Fin 3) e0 + Finsupp.single 1 e1 + Finsupp.single 2 e2) c =
    MvPolynomial.C c * MvPolynomial.X 0 ^ e0 * MvPolynomial.X 1 ^ e1 * MvPolynomial.X 2 ^ e2 := by
  simp only [MvPolynomial.X_pow_eq_monomial, ← MvPolynomial.monomial_zero',
    MvPolynomial.monomial_mul_monomial, zero_add, mul_one]

/-- Explicit distinct-monomial expansion of `semaev3MvPoly a b`. -/
private theorem semaev3MvPoly_eq_monomial_sum (a b : R) :
    semaev3MvPoly a b =
      MvPolynomial.monomial (Finsupp.single 0 2 + Finsupp.single 1 2 + Finsupp.single 2 0) 1 +
      MvPolynomial.monomial (Finsupp.single 0 0 + Finsupp.single 1 2 + Finsupp.single 2 2) 1 +
      MvPolynomial.monomial (Finsupp.single 0 2 + Finsupp.single 1 0 + Finsupp.single 2 2) 1 +
      MvPolynomial.monomial (Finsupp.single 0 2 + Finsupp.single 1 1 + Finsupp.single 2 1) (-2) +
      MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 2 + Finsupp.single 2 1) (-2) +
      MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 2) (-2) +
      MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 0) (-2 * a) +
      MvPolynomial.monomial (Finsupp.single 0 0 + Finsupp.single 1 1 + Finsupp.single 2 1) (-2 * a) +
      MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 0 + Finsupp.single 2 1) (-2 * a) +
      MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 0 + Finsupp.single 2 0) (-4 * b) +
      MvPolynomial.monomial (Finsupp.single 0 0 + Finsupp.single 1 1 + Finsupp.single 2 0) (-4 * b) +
      MvPolynomial.monomial (Finsupp.single 0 0 + Finsupp.single 1 0 + Finsupp.single 2 1) (-4 * b) +
      MvPolynomial.monomial (Finsupp.single 0 0 + Finsupp.single 1 0 + Finsupp.single 2 0) (a ^ 2) := by
  simp only [mv_monomial_pow_eq, semaev3MvPoly, map_neg, map_mul, map_ofNat, map_one, map_pow]
  ring

private theorem degreeOf_monomial_le {σ : Type*} (s : σ →₀ ℕ) (c : R) (i : σ) :
    (MvPolynomial.monomial s c).degreeOf i ≤ s i := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [MvPolynomial.degreeOf_monomial_eq s i hc]

private theorem totalDegree_monomial_le {σ : Type*} (s : σ →₀ ℕ) (c : R) :
    (MvPolynomial.monomial s c).totalDegree ≤ s.sum (fun _ e => e) := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [MvPolynomial.totalDegree_monomial s hc]

private theorem degreeOf_add_le_of_le {σ : Type*} {p q : MvPolynomial σ R} {i : σ} {d : ℕ}
    (hp : p.degreeOf i ≤ d) (hq : q.degreeOf i ≤ d) :
    (p + q).degreeOf i ≤ d :=
  le_trans (MvPolynomial.degreeOf_add_le i p q) (max_le hp hq)

private theorem totalDegree_add_le_of_le {σ : Type*} {p q : MvPolynomial σ R} {d : ℕ}
    (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d) :
    (p + q).totalDegree ≤ d :=
  le_trans (MvPolynomial.totalDegree_add p q) (max_le hp hq)

private theorem degreeOf_monomial_fin3_le {e0 e1 e2 : ℕ} (c : R) (i : Fin 3)
    (h0 : e0 ≤ 2) (h1 : e1 ≤ 2) (h2 : e2 ≤ 2) :
    (MvPolynomial.monomial
      (Finsupp.single (0 : Fin 3) e0 + Finsupp.single 1 e1 + Finsupp.single 2 e2) c).degreeOf i ≤ 2 := by
  refine le_trans (degreeOf_monomial_le _ _ i) ?_
  fin_cases i <;> simp [h0, h1, h2]

private theorem totalDegree_monomial_fin3_le {e0 e1 e2 : ℕ} (c : R)
    (htot : e0 + e1 + e2 ≤ 4) :
    (MvPolynomial.monomial
      (Finsupp.single (0 : Fin 3) e0 + Finsupp.single 1 e1 + Finsupp.single 2 e2) c).totalDegree ≤ 4 := by
  refine le_trans (totalDegree_monomial_le _ _) ?_
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
  exact htot

/-- Upper bound `degreeOf i (semaev3MvPoly a b) ≤ 2` over any commutative ring `R`. -/
theorem semaev3MvPoly_degreeOf_le_two (a b : R) (i : Fin 3) :
    (semaev3MvPoly a b).degreeOf i ≤ 2 := by
  rw [semaev3MvPoly_eq_monomial_sum]
  refine degreeOf_add_le_of_le (degreeOf_add_le_of_le (degreeOf_add_le_of_le (degreeOf_add_le_of_le
    (degreeOf_add_le_of_le (degreeOf_add_le_of_le (degreeOf_add_le_of_le (degreeOf_add_le_of_le
    (degreeOf_add_le_of_le (degreeOf_add_le_of_le (degreeOf_add_le_of_le (degreeOf_add_le_of_le
      (degreeOf_monomial_fin3_le _ i (by decide) (by decide) (by decide))
      (degreeOf_monomial_fin3_le _ i (by decide) (by decide) (by decide)))
      (degreeOf_monomial_fin3_le _ i (by decide) (by decide) (by decide)))
      (degreeOf_monomial_fin3_le _ i (by decide) (by decide) (by decide)))
      (degreeOf_monomial_fin3_le _ i (by decide) (by decide) (by decide)))
      (degreeOf_monomial_fin3_le _ i (by decide) (by decide) (by decide)))
      (degreeOf_monomial_fin3_le _ i (by decide) (by decide) (by decide)))
      (degreeOf_monomial_fin3_le _ i (by decide) (by decide) (by decide)))
      (degreeOf_monomial_fin3_le _ i (by decide) (by decide) (by decide)))
      (degreeOf_monomial_fin3_le _ i (by decide) (by decide) (by decide)))
      (degreeOf_monomial_fin3_le _ i (by decide) (by decide) (by decide)))
      (degreeOf_monomial_fin3_le _ i (by decide) (by decide) (by decide)))
      (degreeOf_monomial_fin3_le _ i (by decide) (by decide) (by decide))

/-- Upper bound `totalDegree (semaev3MvPoly a b) ≤ 4` over any commutative ring `R`. -/
theorem semaev3MvPoly_totalDegree_le_four (a b : R) :
    (semaev3MvPoly a b).totalDegree ≤ 4 := by
  rw [semaev3MvPoly_eq_monomial_sum]
  refine totalDegree_add_le_of_le (totalDegree_add_le_of_le (totalDegree_add_le_of_le (totalDegree_add_le_of_le
    (totalDegree_add_le_of_le (totalDegree_add_le_of_le (totalDegree_add_le_of_le (totalDegree_add_le_of_le
    (totalDegree_add_le_of_le (totalDegree_add_le_of_le (totalDegree_add_le_of_le (totalDegree_add_le_of_le
      (totalDegree_monomial_fin3_le _ (by decide))
      (totalDegree_monomial_fin3_le _ (by decide)))
      (totalDegree_monomial_fin3_le _ (by decide)))
      (totalDegree_monomial_fin3_le _ (by decide)))
      (totalDegree_monomial_fin3_le _ (by decide)))
      (totalDegree_monomial_fin3_le _ (by decide)))
      (totalDegree_monomial_fin3_le _ (by decide)))
      (totalDegree_monomial_fin3_le _ (by decide)))
      (totalDegree_monomial_fin3_le _ (by decide)))
      (totalDegree_monomial_fin3_le _ (by decide)))
      (totalDegree_monomial_fin3_le _ (by decide)))
      (totalDegree_monomial_fin3_le _ (by decide)))
      (totalDegree_monomial_fin3_le _ (by decide))

private theorem mv_coeff_add {σ : Type*} (p q : MvPolynomial σ R) (d : σ →₀ ℕ) :
    (p + q).coeff d = p.coeff d + q.coeff d := by
  simp [AddMonoidAlgebra.coeff_add]

/-- Exact coefficient `1` of `X₀² X₁²` in `semaev3MvPoly a b`. -/
theorem semaev3MvPoly_coeff_220 (a b : R) :
    (semaev3MvPoly a b).coeff
      (Finsupp.single (0 : Fin 3) 2 + Finsupp.single 1 2 + Finsupp.single 2 0) = 1 := by
  rw [semaev3MvPoly_eq_monomial_sum]
  simp only [mv_coeff_add, MvPolynomial.coeff_monomial,
    fin3_mono_ne (by decide : 0 ≠ 2 ∨ 2 ≠ 2 ∨ 2 ≠ 0),
    fin3_mono_ne (by decide : 2 ≠ 2 ∨ 0 ≠ 2 ∨ 2 ≠ 0),
    fin3_mono_ne (by decide : 2 ≠ 2 ∨ 1 ≠ 2 ∨ 1 ≠ 0),
    fin3_mono_ne (by decide : 1 ≠ 2 ∨ 2 ≠ 2 ∨ 1 ≠ 0),
    fin3_mono_ne (by decide : 1 ≠ 2 ∨ 1 ≠ 2 ∨ 2 ≠ 0),
    fin3_mono_ne (by decide : 1 ≠ 2 ∨ 1 ≠ 2 ∨ 0 ≠ 0),
    fin3_mono_ne (by decide : 0 ≠ 2 ∨ 1 ≠ 2 ∨ 1 ≠ 0),
    fin3_mono_ne (by decide : 1 ≠ 2 ∨ 0 ≠ 2 ∨ 1 ≠ 0),
    fin3_mono_ne (by decide : 1 ≠ 2 ∨ 0 ≠ 2 ∨ 0 ≠ 0),
    fin3_mono_ne (by decide : 0 ≠ 2 ∨ 1 ≠ 2 ∨ 0 ≠ 0),
    fin3_mono_ne (by decide : 0 ≠ 2 ∨ 0 ≠ 2 ∨ 1 ≠ 0),
    fin3_mono_ne (by decide : 0 ≠ 2 ∨ 0 ≠ 2 ∨ 0 ≠ 0),
    ↓reduceIte, add_zero]

/-- Exact coefficient `1` of `X₀² X₂²` in `semaev3MvPoly a b`. -/
theorem semaev3MvPoly_coeff_202 (a b : R) :
    (semaev3MvPoly a b).coeff
      (Finsupp.single (0 : Fin 3) 2 + Finsupp.single 1 0 + Finsupp.single 2 2) = 1 := by
  rw [semaev3MvPoly_eq_monomial_sum]
  simp only [mv_coeff_add, MvPolynomial.coeff_monomial,
    fin3_mono_ne (by decide : 2 ≠ 2 ∨ 2 ≠ 0 ∨ 0 ≠ 2),
    fin3_mono_ne (by decide : 0 ≠ 2 ∨ 2 ≠ 0 ∨ 2 ≠ 2),
    fin3_mono_ne (by decide : 2 ≠ 2 ∨ 1 ≠ 0 ∨ 1 ≠ 2),
    fin3_mono_ne (by decide : 1 ≠ 2 ∨ 2 ≠ 0 ∨ 1 ≠ 2),
    fin3_mono_ne (by decide : 1 ≠ 2 ∨ 1 ≠ 0 ∨ 2 ≠ 2),
    fin3_mono_ne (by decide : 1 ≠ 2 ∨ 1 ≠ 0 ∨ 0 ≠ 2),
    fin3_mono_ne (by decide : 0 ≠ 2 ∨ 1 ≠ 0 ∨ 1 ≠ 2),
    fin3_mono_ne (by decide : 1 ≠ 2 ∨ 0 ≠ 0 ∨ 1 ≠ 2),
    fin3_mono_ne (by decide : 1 ≠ 2 ∨ 0 ≠ 0 ∨ 0 ≠ 2),
    fin3_mono_ne (by decide : 0 ≠ 2 ∨ 1 ≠ 0 ∨ 0 ≠ 2),
    fin3_mono_ne (by decide : 0 ≠ 2 ∨ 0 ≠ 0 ∨ 1 ≠ 2),
    fin3_mono_ne (by decide : 0 ≠ 2 ∨ 0 ≠ 0 ∨ 0 ≠ 2),
    ↓reduceIte, add_zero, zero_add]

/-- **Exact `S_3` Per-Variable Degree (`= 2`):**
Over ANY nontrivial commutative ring `R`, `semaev3MvPoly a b` has exact degree `2` in each variable. -/
theorem semaev3MvPoly_degreeOf_eq_two [Nontrivial R] (a b : R) (i : Fin 3) :
    (semaev3MvPoly a b).degreeOf i = 2 := by
  apply le_antisymm (semaev3MvPoly_degreeOf_le_two a b i)
  fin_cases i
  · have hmem : (Finsupp.single (0 : Fin 3) 2 + Finsupp.single 1 2 + Finsupp.single 2 0) ∈
        (semaev3MvPoly a b).support := by
      rw [MvPolynomial.mem_support_iff, semaev3MvPoly_coeff_220]
      exact one_ne_zero
    have hle := MvPolynomial.le_degreeOf_of_mem_support (0 : Fin 3) hmem
    simpa using hle
  · have hmem : (Finsupp.single (0 : Fin 3) 2 + Finsupp.single 1 2 + Finsupp.single 2 0) ∈
        (semaev3MvPoly a b).support := by
      rw [MvPolynomial.mem_support_iff, semaev3MvPoly_coeff_220]
      exact one_ne_zero
    have hle := MvPolynomial.le_degreeOf_of_mem_support (1 : Fin 3) hmem
    simpa using hle
  · have hmem : (Finsupp.single (0 : Fin 3) 2 + Finsupp.single 1 0 + Finsupp.single 2 2) ∈
        (semaev3MvPoly a b).support := by
      rw [MvPolynomial.mem_support_iff, semaev3MvPoly_coeff_202]
      exact one_ne_zero
    have hle := MvPolynomial.le_degreeOf_of_mem_support (2 : Fin 3) hmem
    simpa using hle

/-- **Exact `S_3` Total Degree (`= 4`):**
Over ANY nontrivial commutative ring `R`, `semaev3MvPoly a b` has exact total degree `4`. -/
theorem semaev3MvPoly_totalDegree_eq_four [Nontrivial R] (a b : R) :
    (semaev3MvPoly a b).totalDegree = 4 := by
  apply le_antisymm (semaev3MvPoly_totalDegree_le_four a b)
  have hmem : (Finsupp.single (0 : Fin 3) 2 + Finsupp.single 1 2 + Finsupp.single 2 0) ∈
      (semaev3MvPoly a b).support := by
    rw [MvPolynomial.mem_support_iff, semaev3MvPoly_coeff_220]
    exact one_ne_zero
  have hle := MvPolynomial.le_totalDegree hmem
  simpa [Finsupp.sum_add_index'] using hle

/-- Exact degree `1` in each variable and total degree `1` for `S_2`. -/
theorem semaev2MvPoly_degree_profile [Nontrivial R] :
    (∀ i : Fin 2, (semaev2MvPoly (R := R)).degreeOf i = 1) ∧
    (semaev2MvPoly (R := R)).totalDegree = 1 := by
  have hle_deg : ∀ i : Fin 2, (semaev2MvPoly (R := R)).degreeOf i ≤ 1 := by
    intro i
    unfold semaev2MvPoly
    rw [sub_eq_add_neg]
    refine le_trans (MvPolynomial.degreeOf_add_le i _ _) (max_le ?_ ?_)
    · fin_cases i <;> simp [MvPolynomial.degreeOf_X]
    · rw [MvPolynomial.degreeOf_neg]
      fin_cases i <;> simp [MvPolynomial.degreeOf_X]
  have hle_tot : (semaev2MvPoly (R := R)).totalDegree ≤ 1 := by
    unfold semaev2MvPoly
    rw [sub_eq_add_neg]
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · simp [MvPolynomial.totalDegree_X]
    · simp [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_X]
  have hne01 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single (0 : Fin 2) 1 := by
    intro h
    have := congrArg (fun f => f (0 : Fin 2)) h
    simp at this
  have h0_mem : Finsupp.single (0 : Fin 2) 1 ∈ (semaev2MvPoly (R := R)).support := by
    rw [MvPolynomial.mem_support_iff]
    simp [semaev2MvPoly, MvPolynomial.coeff_X, hne01]
  have h1_mem : Finsupp.single (1 : Fin 2) 1 ∈ (semaev2MvPoly (R := R)).support := by
    rw [MvPolynomial.mem_support_iff]
    simp [semaev2MvPoly, MvPolynomial.coeff_X, hne01.symm]
  refine ⟨fun i => le_antisymm (hle_deg i) ?_, le_antisymm hle_tot ?_⟩
  · fin_cases i
    · simpa using MvPolynomial.le_degreeOf_of_mem_support (0 : Fin 2) h0_mem
    · simpa using MvPolynomial.le_degreeOf_of_mem_support (1 : Fin 2) h1_mem
  · simpa using MvPolynomial.le_totalDegree h0_mem

/-- Exact univariate degree `2` of `semaev3PolyX3 a b x₁ x₂` whenever `x₁ ≠ x₂` in a domain. -/
theorem semaev3PolyX3_natDegree_eq_two [IsDomain R] {a b x₁ x₂ : R} (hx : x₁ ≠ x₂) :
    (semaev3PolyX3 a b x₁ x₂).natDegree = 2 := by
  have hlead : (x₁ - x₂) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hx)
  apply le_antisymm
  · unfold semaev3PolyX3
    refine le_trans (Polynomial.natDegree_add_le _ _)
      (max_le ?_ (by rw [Polynomial.natDegree_C]; omega))
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · exact le_trans Polynomial.natDegree_mul_le
        (by simp only [Polynomial.natDegree_C, Polynomial.natDegree_X_pow, zero_add, le_refl])
    · exact le_trans Polynomial.natDegree_mul_le
        (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X]; omega)
  · apply Polynomial.le_natDegree_of_ne_zero
    unfold semaev3PolyX3
    rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    simpa using hlead

/-- Exact `S_3` degree profile instantiated on Bitcoin's `secp256k1` (`a = 0, b = 7` over `𝔽_p`). -/
theorem secp256k1_semaev3_degree_profile :
    (∀ i : Fin 3, (semaev3MvPoly (0 : ZMod Secp256k1.p) (7 : ZMod Secp256k1.p)).degreeOf i = 2) ∧
    (semaev3MvPoly (0 : ZMod Secp256k1.p) (7 : ZMod Secp256k1.p)).totalDegree = 4 :=
  ⟨semaev3MvPoly_degreeOf_eq_two 0 7, semaev3MvPoly_totalDegree_eq_four 0 7⟩

end SemaevPolyDegrees

/-! ## Section 2: Sylvester Resultant Degree Bounds, `2^{m-2}` Degree Doubling & Macaulay Explosion -/

section ResultantDegrees

variable {R : Type*} [CommRing R]

/-- Helper: integer unit `u : ℤˣ` scalar multiplication does not increase `Polynomial.natDegree`. -/
private theorem natDegree_zsmul_units_le (u : ℤˣ) (p : R[X]) :
    ((u : ℤ) • p).natDegree ≤ p.natDegree := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simp

/-- Helper: integer unit `u : ℤˣ` scalar multiplication does not increase `MvPolynomial.degreeOf`. -/
private theorem degreeOf_zsmul_units_le {σ : Type*} (v : σ) (u : ℤˣ) (p : MvPolynomial σ R) :
    ((u : ℤ) • p).degreeOf v ≤ p.degreeOf v := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simp [MvPolynomial.degreeOf_neg]

/-- Helper: integer unit `u : ℤˣ` scalar multiplication does not increase `MvPolynomial.totalDegree`. -/
private theorem totalDegree_zsmul_units_le {σ : Type*} (u : ℤˣ) (p : MvPolynomial σ R) :
    ((u : ℤ) • p).totalDegree ≤ p.totalDegree := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simp [MvPolynomial.totalDegree_neg]

/-- Helper: finset sum `natDegree` bound for `R[X]`. -/
private theorem natDegree_finset_sum_le {ι : Type*} {s : Finset ι} (f : ι → R[X]) {d : ℕ}
    (h : ∀ i ∈ s, (f i).natDegree ≤ d) :
    (∑ i ∈ s, f i).natDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (Polynomial.natDegree_add_le _ _)
      (max_le (h a (Finset.mem_insert_self a s))
        (ih (fun i hi => h i (Finset.mem_insert_of_mem hi))))

/-- Helper: finset sum `totalDegree` bound for `MvPolynomial σ R`. -/
private theorem totalDegree_finset_sum_le {ι σ : Type*} {s : Finset ι}
    (f : ι → MvPolynomial σ R) {d : ℕ} (h : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (MvPolynomial.totalDegree_add _ _)
      (max_le (h a (Finset.mem_insert_self a s))
        (ih (fun i hi => h i (Finset.mem_insert_of_mem hi))))

/-- **General Bivariate Sylvester Resultant Degree Bound on Mathlib `Polynomial.resultant`:**
If `f, g : (R[X])[X]` have coefficient degrees bounded by `d_y` and `e_y` respectively, then
the resultant `Polynomial.resultant f g p q : R[X]` has `natDegree ≤ p * e_y + q * d_y`. -/
theorem sylvester_resultant_natDegree_le
    (f g : (R[X])[X]) (p q d_y e_y : ℕ)
    (hf : ∀ k : ℕ, (f.coeff k).natDegree ≤ d_y)
    (hg : ∀ k : ℕ, (g.coeff k).natDegree ≤ e_y) :
    (Polynomial.resultant f g p q).natDegree ≤ p * e_y + q * d_y := by
  rw [Polynomial.resultant, Matrix.det_apply]
  apply natDegree_finset_sum_le
  intro π _
  refine le_trans (natDegree_zsmul_units_le (Equiv.Perm.sign π) _) ?_
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  rw [Fin.sum_univ_add]
  have h1 : ∑ j₁ : Fin p,
      (Polynomial.sylvester f g p q (π (Fin.castAdd q j₁)) (Fin.castAdd q j₁)).natDegree ≤
      p * e_y := by
    calc ∑ j₁ : Fin p,
          (Polynomial.sylvester f g p q (π (Fin.castAdd q j₁)) (Fin.castAdd q j₁)).natDegree
        ≤ ∑ _j₁ : Fin p, e_y := by
          apply Finset.sum_le_sum
          intro j₁ _
          simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
          split_ifs
          · exact hg _
          · simp
      _ = p * e_y := by simp
  have h2 : ∑ j₂ : Fin q,
      (Polynomial.sylvester f g p q (π (Fin.natAdd p j₂)) (Fin.natAdd p j₂)).natDegree ≤
      q * d_y := by
    calc ∑ j₂ : Fin q,
          (Polynomial.sylvester f g p q (π (Fin.natAdd p j₂)) (Fin.natAdd p j₂)).natDegree
        ≤ ∑ _j₂ : Fin q, d_y := by
          apply Finset.sum_le_sum
          intro j₂ _
          simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
          split_ifs
          · exact hf _
          · simp
      _ = q * d_y := by simp
  omega

/-- Exact alias for bivariate Sylvester resultant degree elimination bound (`≤ d_x * e_y + e_x * d_y`). -/
theorem sylvester_resultant_varDeg_bound
    (f g : (R[X])[X]) (d_x e_x d_y e_y : ℕ)
    (hf : ∀ k : ℕ, (f.coeff k).natDegree ≤ d_y)
    (hg : ∀ k : ℕ, (g.coeff k).natDegree ≤ e_y) :
    (Polynomial.resultant f g d_x e_x).natDegree ≤ d_x * e_y + e_x * d_y :=
  sylvester_resultant_natDegree_le f g d_x e_x d_y e_y hf hg

/-- **General Multivariate Per-Variable Sylvester Resultant Degree Bound:**
For `f, g : (MvPolynomial σ R)[X]` whose coefficients have `degreeOf v ≤ d_v` and `≤ e_v`,
`(Polynomial.resultant f g p q).degreeOf v ≤ p * e_v + q * d_v`. -/
theorem sylvester_resultant_mv_degreeOf_le {σ : Type*}
    (f g : (MvPolynomial σ R)[X]) (p q : ℕ) (v : σ) (d_v e_v : ℕ)
    (hf : ∀ k : ℕ, (f.coeff k).degreeOf v ≤ d_v)
    (hg : ∀ k : ℕ, (g.coeff k).degreeOf v ≤ e_v) :
    (Polynomial.resultant f g p q).degreeOf v ≤ p * e_v + q * d_v := by
  rw [Polynomial.resultant, Matrix.det_apply]
  refine le_trans (MvPolynomial.degreeOf_sum_le v _ _) ?_
  rw [Finset.sup_le_iff]
  intro π _
  refine le_trans (degreeOf_zsmul_units_le v (Equiv.Perm.sign π) _) ?_
  refine le_trans (MvPolynomial.degreeOf_prod_le v _ _) ?_
  rw [Fin.sum_univ_add]
  have h1 : ∑ j₁ : Fin p,
      (Polynomial.sylvester f g p q (π (Fin.castAdd q j₁)) (Fin.castAdd q j₁)).degreeOf v ≤
      p * e_v := by
    calc ∑ j₁ : Fin p,
          (Polynomial.sylvester f g p q (π (Fin.castAdd q j₁)) (Fin.castAdd q j₁)).degreeOf v
        ≤ ∑ _j₁ : Fin p, e_v := by
          apply Finset.sum_le_sum
          intro j₁ _
          simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
          split_ifs
          · exact hg _
          · simp
      _ = p * e_v := by simp
  have h2 : ∑ j₂ : Fin q,
      (Polynomial.sylvester f g p q (π (Fin.natAdd p j₂)) (Fin.natAdd p j₂)).degreeOf v ≤
      q * d_v := by
    calc ∑ j₂ : Fin q,
          (Polynomial.sylvester f g p q (π (Fin.natAdd p j₂)) (Fin.natAdd p j₂)).degreeOf v
        ≤ ∑ _j₂ : Fin q, d_v := by
          apply Finset.sum_le_sum
          intro j₂ _
          simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
          split_ifs
          · exact hf _
          · simp
      _ = q * d_v := by simp
  omega

private theorem two_mul_sum_fin_val : ∀ k : ℕ, 2 * (∑ i : Fin k, (i : ℕ)) = k * (k - 1)
  | 0 => by simp
  | k + 1 => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel]
    have ih := two_mul_sum_fin_val k
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel] at ih
      nlinarith

/-- Helper: finset product `totalDegree` bound for `MvPolynomial σ R`. -/
private theorem totalDegree_finset_prod_le {ι σ : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add_left ih _)

/-- **Bézout Weighted Sylvester Resultant Total-Degree Theorem on Mathlib `Polynomial.resultant`:**
If `f, g : (MvPolynomial σ R)[X]` obey weighted total-degree bounds `(f.coeff k).totalDegree + k ≤ D_f`
and `(g.coeff k).totalDegree + k ≤ D_g` on every nonzero coefficient, then every nonzero permutation
term of `det (sylvester f g p q)` absorbs total shift `p * q`, yielding:
`(Polynomial.resultant f g p q).totalDegree ≤ p * D_g + q * D_f - p * q`! -/
theorem sylvester_resultant_mv_totalDegree_bezout_le {σ : Type*}
    (f g : (MvPolynomial σ R)[X]) (p q D_f D_g : ℕ)
    (hf : ∀ k : ℕ, f.coeff k ≠ 0 → (f.coeff k).totalDegree + k ≤ D_f)
    (hg : ∀ k : ℕ, g.coeff k ≠ 0 → (g.coeff k).totalDegree + k ≤ D_g) :
    (Polynomial.resultant f g p q).totalDegree ≤ p * D_g + q * D_f - p * q := by
  rw [Polynomial.resultant, Matrix.det_apply]
  apply totalDegree_finset_sum_le
  intro π _
  refine le_trans (totalDegree_zsmul_units_le (Equiv.Perm.sign π) _) ?_
  set M := Polynomial.sylvester f g p q
  by_cases hzero : ∃ j : Fin (p + q), M (π j) j = 0
  · rcases hzero with ⟨j₀, hj₀⟩
    have hprod0 : (∏ j : Fin (p + q), M (π j) j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) hj₀
    rw [hprod0, MvPolynomial.totalDegree_zero]
    exact Nat.zero_le _
  · push Not at hzero
    have hle_left : ∀ j₁ : Fin p,
        (j₁ : ℕ) ≤ (π (Fin.castAdd q j₁) : ℕ) ∧
        (M (π (Fin.castAdd q j₁)) (Fin.castAdd q j₁)).totalDegree +
          ((π (Fin.castAdd q j₁) : ℕ) - (j₁ : ℕ)) ≤ D_g := by
      intro j₁
      have hne := hzero (Fin.castAdd q j₁)
      simp only [M, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Set.mem_Icc] at hne ⊢
      split_ifs at hne with hmem
      · refine ⟨hmem.1, ?_⟩
        simpa [hmem] using hg _ hne
      · exact absurd rfl hne
    have hle_right : ∀ j₂ : Fin q,
        (j₂ : ℕ) ≤ (π (Fin.natAdd p j₂) : ℕ) ∧
        (M (π (Fin.natAdd p j₂)) (Fin.natAdd p j₂)).totalDegree +
          ((π (Fin.natAdd p j₂) : ℕ) - (j₂ : ℕ)) ≤ D_f := by
      intro j₂
      have hne := hzero (Fin.natAdd p j₂)
      simp only [M, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, Set.mem_Icc] at hne ⊢
      split_ifs at hne with hmem
      · refine ⟨hmem.1, ?_⟩
        simpa [hmem] using hf _ hne
      · exact absurd rfl hne
    set S₁ : ℕ := ∑ j₁ : Fin p, ((π (Fin.castAdd q j₁) : ℕ) - (j₁ : ℕ))
    set S₂ : ℕ := ∑ j₂ : Fin q, ((π (Fin.natAdd p j₂) : ℕ) - (j₂ : ℕ))
    have hsum_deg_shift :
        (∑ j : Fin (p + q), (M (π j) j).totalDegree) + (S₁ + S₂) ≤ p * D_g + q * D_f := by
      rw [Fin.sum_univ_add]
      have h1 : (∑ j₁ : Fin p, (M (π (Fin.castAdd q j₁)) (Fin.castAdd q j₁)).totalDegree) + S₁ ≤
          p * D_g := by
        rw [← Finset.sum_add_distrib]
        calc ∑ j₁ : Fin p, ((M (π (Fin.castAdd q j₁)) (Fin.castAdd q j₁)).totalDegree +
              ((π (Fin.castAdd q j₁) : ℕ) - (j₁ : ℕ)))
            ≤ ∑ _j₁ : Fin p, D_g := Finset.sum_le_sum (fun j₁ _ => (hle_left j₁).2)
          _ = p * D_g := by simp
      have h2 : (∑ j₂ : Fin q, (M (π (Fin.natAdd p j₂)) (Fin.natAdd p j₂)).totalDegree) + S₂ ≤
          q * D_f := by
        rw [← Finset.sum_add_distrib]
        calc ∑ j₂ : Fin q, ((M (π (Fin.natAdd p j₂)) (Fin.natAdd p j₂)).totalDegree +
              ((π (Fin.natAdd p j₂) : ℕ) - (j₂ : ℕ)))
            ≤ ∑ _j₂ : Fin q, D_f := Finset.sum_le_sum (fun j₂ _ => (hle_right j₂).2)
          _ = q * D_f := by simp
      omega
    have hS1_add : S₁ + ∑ j₁ : Fin p, (j₁ : ℕ) = ∑ j₁ : Fin p, (π (Fin.castAdd q j₁) : ℕ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j₁ _ => Nat.sub_add_cancel (hle_left j₁).1
    have hS2_add : S₂ + ∑ j₂ : Fin q, (j₂ : ℕ) = ∑ j₂ : Fin q, (π (Fin.natAdd p j₂) : ℕ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j₂ _ => Nat.sub_add_cancel (hle_right j₂).1
    have hperm_sum : ∑ j : Fin (p + q), (π j : ℕ) = ∑ i : Fin (p + q), (i : ℕ) :=
      Equiv.sum_comp π (fun i : Fin (p + q) => (i : ℕ))
    have hS_total : S₁ + S₂ + (∑ j₁ : Fin p, (j₁ : ℕ)) + (∑ j₂ : Fin q, (j₂ : ℕ)) =
        ∑ i : Fin (p + q), (i : ℕ) := by
      have hsplit : ∑ j : Fin (p + q), (π j : ℕ) =
          (∑ j₁ : Fin p, (π (Fin.castAdd q j₁) : ℕ)) +
          (∑ j₂ : Fin q, (π (Fin.natAdd p j₂) : ℕ)) := Fin.sum_univ_add _
      omega
    have hS_eq : S₁ + S₂ = p * q := by
      have hp2 := two_mul_sum_fin_val p
      have hq2 := two_mul_sum_fin_val q
      have hpq2 := two_mul_sum_fin_val (p + q)
      have h2S : 2 * (S₁ + S₂) + p * (p - 1) + q * (q - 1) = (p + q) * (p + q - 1) := by
        omega
      have halg : (p + q) * (p + q - 1) = p * (p - 1) + q * (q - 1) + 2 * (p * q) := by
        cases p with
        | zero => simp
        | succ p' =>
          cases q with
          | zero => simp
          | succ q' =>
            simp only [Nat.add_sub_cancel, show p' + 1 + (q' + 1) - 1 = p' + q' + 1 by omega]
            ring
      omega
    have hprod_le : (∏ j : Fin (p + q), M (π j) j).totalDegree ≤
        ∑ j : Fin (p + q), (M (π j) j).totalDegree :=
      totalDegree_finset_prod_le _ _
    omega

/-- **Common-Root Vanishing of `Polynomial.resultant`:**
If `f, g : R[X]` have `f.natDegree ≤ m`, `g.natDegree ≤ n` (`m ≠ 0 ∨ n ≠ 0`) and share a root `r`,
then `Polynomial.resultant f g m n = 0`. -/
theorem resultant_eq_zero_of_common_root
    (f g : R[X]) {m n : ℕ} (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) (hmn : m ≠ 0 ∨ n ≠ 0)
    {r : R} (hfr : f.eval r = 0) (hgr : g.eval r = 0) :
    Polynomial.resultant f g m n = 0 := by
  obtain ⟨u, v, _, _, huv⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant f g hf hg hmn
  have heval := congrArg (Polynomial.eval r) huv
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hfr, hgr,
    zero_mul, add_zero] at heval
  exact heval.symm

end ResultantDegrees

/-! ### 2A. Exact Semaev Degree-Doubling Laws & Genuine Recursive `m`-Variable `semaevPoly` -/

/-- Exact per-variable degree `deg_{X_i}(S_m) = 2^{m-2}` of the `m`-th Semaev summation
polynomial (`m ≥ 2`). -/
def semaevVarDeg (m : ℕ) : ℕ :=
  2 ^ (m - 2)

/-- Exact total degree `deg(S_m) = (m - 1) * 2^{m-2}` of the `m`-th Semaev summation
polynomial (`m ≥ 2`). -/
def semaevTotalDeg (m : ℕ) : ℕ :=
  (m - 1) * 2 ^ (m - 2)

/-- Exact exponential doubling law: for `m ≥ 3`, `semaevVarDeg (m + 1) = 2 * semaevVarDeg m`. -/
theorem semaevVarDeg_succ_eq_two_mul {m : ℕ} (hm : 3 ≤ m) :
    semaevVarDeg (m + 1) = 2 * semaevVarDeg m := by
  unfold semaevVarDeg
  have heq : m + 1 - 2 = (m - 2) + 1 := by omega
  rw [heq, pow_succ']

/-- Exact Bézout weighted resultant recurrence for Semaev total degrees (`m ≥ 3`):
`semaevTotalDeg (m + 1) = semaevVarDeg m * 4 + 2 * semaevTotalDeg m - semaevVarDeg m * 2`. -/
theorem semaevTotalDeg_bezout_recurrence {m : ℕ} (hm : 3 ≤ m) :
    semaevTotalDeg (m + 1) =
      semaevVarDeg m * 4 + 2 * semaevTotalDeg m - semaevVarDeg m * 2 := by
  unfold semaevTotalDeg semaevVarDeg
  have h1 : m + 1 - 1 = m := by omega
  have h2 : m + 1 - 2 = (m - 2) + 1 := by omega
  rw [h1, h2, pow_succ']
  cases m with
  | zero => omega
  | succ m' =>
    simp only [Nat.add_sub_cancel]
    set P : ℕ := 2 ^ (m' + 1 - 2)
    have hadd : P * 4 + 2 * (m' * P) = (m' + 1) * (2 * P) + P * 2 := by ring
    omega

/-- Concrete kernel-verified Semaev degree table for `m = 2, 3, 4, 5, 6, 8, 10`. -/
theorem semaevDeg_concrete_values :
    (semaevVarDeg 2 = 1 ∧ semaevTotalDeg 2 = 1) ∧
    (semaevVarDeg 3 = 2 ∧ semaevTotalDeg 3 = 4) ∧
    (semaevVarDeg 4 = 4 ∧ semaevTotalDeg 4 = 12) ∧
    (semaevVarDeg 5 = 8 ∧ semaevTotalDeg 5 = 32) ∧
    (semaevVarDeg 6 = 16 ∧ semaevTotalDeg 6 = 80) ∧
    (semaevVarDeg 8 = 64 ∧ semaevTotalDeg 8 = 448) ∧
    (semaevVarDeg 10 = 256 ∧ semaevTotalDeg 10 = 2304) := by
  decide

section RecursiveSemaevPoly

variable {R : Type*} [CommRing R]

/-- Embedding `Fin (k + 3) → Option (Fin (k + 4))` sending `0..k+1` to `some 0..some (k+1)` and
the last index `k+2` to the eliminated variable `none`. -/
def semaevLeftMap (k : ℕ) (i : Fin (k + 3)) : Option (Fin (k + 4)) :=
  if h : i.1 < k + 2 then some ⟨i.1, by omega⟩ else none

/-- Embedding `Fin 3 → Option (Fin (k + 4))` sending `0 ↦ some (k+2)`, `1 ↦ some (k+3)`,
`2 ↦ none` (the eliminated variable). -/
def semaevRightMap (k : ℕ) (i : Fin 3) : Option (Fin (k + 4)) :=
  match i.1 with
  | 0 => some ⟨k + 2, by omega⟩
  | 1 => some ⟨k + 3, by omega⟩
  | _ => none

theorem semaevLeftMap_injective (k : ℕ) : Function.Injective (semaevLeftMap k) := by
  intro i j hij
  by_cases hi : i.1 < k + 2 <;> by_cases hj : j.1 < k + 2 <;>
    simp [semaevLeftMap, hi, hj, Fin.ext_iff] at hij ⊢ <;> omega

theorem semaevRightMap_injective (k : ℕ) : Function.Injective (semaevRightMap k) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [semaevRightMap, Fin.ext_iff] at hij ⊢

/-- **Genuine Recursive `m`-Variable Semaev Summation Polynomial `semaevPoly a b m`:**
Defined for ALL `m : ℕ` directly via Mathlib's `Polynomial.resultant` and `MvPolynomial.optionEquivLeft`:
- `m = 2`: `X₀ - X₁`
- `m = 3`: `semaev3MvPoly a b`
- `m = k + 4`: `Res_X(S_{k+3}(X₀, ..., X_{k+1}, X), S_3(X_{k+2}, X_{k+3}, X))`
  with Sylvester degree profile `(2^{k+1}, 2)`! -/
noncomputable def semaevPoly (a b : R) : ∀ m : ℕ, MvPolynomial (Fin m) R
  | 0 => 0
  | 1 => 0
  | 2 => semaev2MvPoly
  | 3 => semaev3MvPoly a b
  | k + 4 =>
      let f_poly : (MvPolynomial (Fin (k + 4)) R)[X] :=
        MvPolynomial.optionEquivLeft R (Fin (k + 4))
          (MvPolynomial.rename (semaevLeftMap k) (semaevPoly a b (k + 3)))
      let g_poly : (MvPolynomial (Fin (k + 4)) R)[X] :=
        MvPolynomial.optionEquivLeft R (Fin (k + 4))
          (MvPolynomial.rename (semaevRightMap k) (semaev3MvPoly a b))
      Polynomial.resultant f_poly g_poly (2 ^ (k + 1)) 2

private theorem degreeOf_coeff_optionEquivLeft_le {σ : Type*}
    (p : MvPolynomial (Option σ) R) (v : σ) (k : ℕ) :
    ((MvPolynomial.optionEquivLeft R σ p).coeff k).degreeOf v ≤ p.degreeOf (some v) := by
  rw [MvPolynomial.degreeOf_le_iff]
  intro m hm
  rw [MvPolynomial.mem_support_coeff_optionEquivLeft] at hm
  have hle := MvPolynomial.le_degreeOf_of_mem_support (some v) hm
  simpa using hle

private theorem degreeOf_rename_le_of_not_mem_range {σ τ : Type*}
    {f : σ → τ} (p : MvPolynomial σ R) {y : τ} (hy : ∀ x : σ, f x ≠ y) :
    (MvPolynomial.rename f p).degreeOf y = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [p.as_sum, map_sum]
  refine le_trans (MvPolynomial.degreeOf_sum_le y _ _) ?_
  rw [Finset.sup_le_iff]
  intro d _
  rw [MvPolynomial.rename_monomial]
  refine le_trans (degreeOf_monomial_le _ _ y) ?_
  rw [Finsupp.mapDomain, Finsupp.sum_apply]
  have hzero : (d.sum fun x a => Finsupp.single (f x) a y) = 0 := by
    rw [Finsupp.sum]
    apply Finset.sum_eq_zero
    intro x _
    exact Finsupp.single_eq_of_ne (hy x).symm
  omega

private theorem totalDegree_rename_le {σ τ : Type*} (f : σ → τ) (p : MvPolynomial σ R) :
    (MvPolynomial.rename f p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum, map_sum]
  apply totalDegree_finset_sum_le
  intro d hd
  rw [MvPolynomial.rename_monomial]
  refine le_trans (totalDegree_monomial_le _ _) ?_
  have hsum : (Finsupp.mapDomain f d).sum (fun _ e => e) = d.sum (fun _ e => e) := by
    rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
  rw [hsum]
  exact MvPolynomial.le_totalDegree hd

private theorem totalDegree_coeff_optionEquivLeft_add_le_of_ne_zero {σ : Type*}
    (p : MvPolynomial (Option σ) R) {k : ℕ}
    (hk : (MvPolynomial.optionEquivLeft R σ p).coeff k ≠ 0) :
    ((MvPolynomial.optionEquivLeft R σ p).coeff k).totalDegree + k ≤ p.totalDegree := by
  have hk_supp : k ∈ (MvPolynomial.optionEquivLeft R σ p).support :=
    Polynomial.mem_support_iff.mpr hk
  rw [MvPolynomial.support_optionEquivLeft, Finset.mem_image] at hk_supp
  rcases hk_supp with ⟨d, hd, rfl⟩
  have hle_tot : d none ≤ p.totalDegree := by
    refine le_trans ?_ (MvPolynomial.le_totalDegree hd)
    by_cases h0 : d none = 0
    · omega
    · change d none ≤ ∑ x ∈ d.support, d x
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr h0)
  exact MvPolynomial.totalDegree_coeff_optionEquivLeft_add_le R σ p (d none) hle_tot

/-- **Exact Exponential Degree-Doubling Bound on the Genuine Recursive Semaev Polynomials:**
For EVERY `m ≥ 2` and EVERY variable `i : Fin m`,
`(semaevPoly a b m).degreeOf i ≤ semaevVarDeg m = 2 ^ (m - 2)`. -/
theorem semaevPoly_degreeOf_le (a b : R) :
    ∀ (m : ℕ), 2 ≤ m → ∀ i : Fin m, (semaevPoly a b m).degreeOf i ≤ semaevVarDeg m
  | 0, hm, _ => by omega
  | 1, hm, _ => by omega
  | 2, _, i => by
    change (semaev2MvPoly (R := R)).degreeOf i ≤ 1
    unfold semaev2MvPoly
    rw [sub_eq_add_neg]
    refine le_trans (MvPolynomial.degreeOf_add_le i _ _) (max_le ?_ ?_)
    · rw [MvPolynomial.degreeOf_le_iff]
      intro m hm
      have hle : m i ≤ (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) R).degreeOf i :=
        MvPolynomial.le_degreeOf_of_mem_support i hm
      have hX : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) R).degreeOf i ≤ 1 := by
        rw [MvPolynomial.X, MvPolynomial.degreeOf_le_iff]
        intro d hd
        have hd_eq : d = Finsupp.single (0 : Fin 2) 1 := by
          have := MvPolynomial.support_monomial_subset hd
          simpa using this
        subst hd_eq
        fin_cases i <;> simp
      exact le_trans hle hX
    · rw [MvPolynomial.degreeOf_neg]
      rw [MvPolynomial.degreeOf_le_iff]
      intro d hd
      have hd_eq : d = Finsupp.single (1 : Fin 2) 1 := by
        have := MvPolynomial.support_monomial_subset hd
        simpa using this
      subst hd_eq
      fin_cases i <;> simp
  | 3, _, i => by
    change (semaev3MvPoly a b).degreeOf i ≤ 2
    exact semaev3MvPoly_degreeOf_le_two a b i
  | k + 4, _, i => by
    have ih := semaevPoly_degreeOf_le a b (k + 3) (by omega)
    unfold semaevPoly semaevVarDeg
    dsimp only
    have hexp : k + 4 - 2 = k + 2 := by omega
    rw [hexp]
    set f_mv := MvPolynomial.rename (semaevLeftMap k) (semaevPoly a b (k + 3))
    set g_mv := MvPolynomial.rename (semaevRightMap k) (semaev3MvPoly a b)
    set f_poly := MvPolynomial.optionEquivLeft R (Fin (k + 4)) f_mv
    set g_poly := MvPolynomial.optionEquivLeft R (Fin (k + 4)) g_mv
    by_cases hi : i.1 < k + 2
    · -- Old variable `i < k + 2`: `deg_i(f) ≤ 2^{k+1}`, `deg_i(g) = 0` → `2^{k+1}*0 + 2*2^{k+1} = 2^{k+2}`
      have hf : ∀ r : ℕ, (f_poly.coeff r).degreeOf i ≤ 2 ^ (k + 1) := by
        intro r
        refine le_trans (degreeOf_coeff_optionEquivLeft_le f_mv i r) ?_
        have hmap : semaevLeftMap k ⟨i.1, by omega⟩ = some i := by
          simp [semaevLeftMap, hi]
        rw [← hmap, MvPolynomial.degreeOf_rename_of_injective (semaevLeftMap_injective k)]
        simpa [semaevVarDeg] using ih ⟨i.1, by omega⟩
      have hg : ∀ r : ℕ, (g_poly.coeff r).degreeOf i ≤ 0 := by
        intro r
        refine le_trans (degreeOf_coeff_optionEquivLeft_le g_mv i r) ?_
        have hnot : ∀ j : Fin 3, semaevRightMap k j ≠ some i := by
          intro j
          fin_cases j <;> simp [semaevRightMap, Fin.ext_iff] <;> omega
        rw [degreeOf_rename_le_of_not_mem_range _ hnot]
      have hres := sylvester_resultant_mv_degreeOf_le f_poly g_poly (2 ^ (k + 1)) 2 i (2 ^ (k + 1)) 0 hf hg
      have hpow : 2 ^ (k + 1) * 0 + 2 * 2 ^ (k + 1) = 2 ^ (k + 2) := by ring
      omega
    · -- New variable `i ∈ {k+2, k+3}`: `deg_i(f) = 0`, `deg_i(g) ≤ 2` → `2^{k+1}*2 + 2*0 = 2^{k+2}`
      have hf : ∀ r : ℕ, (f_poly.coeff r).degreeOf i ≤ 0 := by
        intro r
        refine le_trans (degreeOf_coeff_optionEquivLeft_le f_mv i r) ?_
        have hnot : ∀ j : Fin (k + 3), semaevLeftMap k j ≠ some i := by
          intro j
          unfold semaevLeftMap
          split_ifs with hj
          · simp only [ne_eq, Option.some.injEq, Fin.ext_iff]
            omega
          · simp
        rw [degreeOf_rename_le_of_not_mem_range _ hnot]
      have hg : ∀ r : ℕ, (g_poly.coeff r).degreeOf i ≤ 2 := by
        intro r
        refine le_trans (degreeOf_coeff_optionEquivLeft_le g_mv i r) ?_
        have hi_cases : i.1 = k + 2 ∨ i.1 = k + 3 := by omega
        rcases hi_cases with h2 | h3
        · have hmap : semaevRightMap k 0 = some i := by
            simp [semaevRightMap, Fin.ext_iff, h2]
          rw [← hmap, MvPolynomial.degreeOf_rename_of_injective (semaevRightMap_injective k)]
          exact semaev3MvPoly_degreeOf_le_two a b 0
        · have hmap : semaevRightMap k 1 = some i := by
            simp [semaevRightMap, Fin.ext_iff, h3]
          rw [← hmap, MvPolynomial.degreeOf_rename_of_injective (semaevRightMap_injective k)]
          exact semaev3MvPoly_degreeOf_le_two a b 1
      have hres := sylvester_resultant_mv_degreeOf_le f_poly g_poly (2 ^ (k + 1)) 2 i 0 2 hf hg
      have hpow : 2 ^ (k + 1) * 2 + 2 * 0 = 2 ^ (k + 2) := by ring
      omega

/-- **Bézout Total-Degree Bound on the Genuine Recursive Semaev Polynomials:**
For EVERY `m ≥ 2`, `(semaevPoly a b m).totalDegree ≤ semaevTotalDeg m = (m - 1) * 2 ^ (m - 2)`. -/
theorem semaevPoly_totalDegree_le (a b : R) :
    ∀ (m : ℕ), 2 ≤ m → (semaevPoly a b m).totalDegree ≤ semaevTotalDeg m
  | 0, hm => by omega
  | 1, hm => by omega
  | 2, _ => by
    change (semaev2MvPoly (R := R)).totalDegree ≤ 1
    unfold semaev2MvPoly
    rw [sub_eq_add_neg]
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · rw [MvPolynomial.X]
      exact le_trans (totalDegree_monomial_le _ _) (by simp)
    · rw [MvPolynomial.totalDegree_neg, MvPolynomial.X]
      exact le_trans (totalDegree_monomial_le _ _) (by simp)
  | 3, _ => by
    change (semaev3MvPoly a b).totalDegree ≤ 4
    exact semaev3MvPoly_totalDegree_le_four a b
  | k + 4, _ => by
    have ih := semaevPoly_totalDegree_le a b (k + 3) (by omega)
    unfold semaevPoly
    dsimp only
    set f_mv := MvPolynomial.rename (semaevLeftMap k) (semaevPoly a b (k + 3))
    set g_mv := MvPolynomial.rename (semaevRightMap k) (semaev3MvPoly a b)
    set f_poly := MvPolynomial.optionEquivLeft R (Fin (k + 4)) f_mv
    set g_poly := MvPolynomial.optionEquivLeft R (Fin (k + 4)) g_mv
    have hf : ∀ r : ℕ, f_poly.coeff r ≠ 0 →
        (f_poly.coeff r).totalDegree + r ≤ semaevTotalDeg (k + 3) := by
      intro r hr
      refine le_trans (totalDegree_coeff_optionEquivLeft_add_le_of_ne_zero f_mv hr) ?_
      exact le_trans (totalDegree_rename_le _ _) ih
    have hg : ∀ r : ℕ, g_poly.coeff r ≠ 0 → (g_poly.coeff r).totalDegree + r ≤ 4 := by
      intro r hr
      refine le_trans (totalDegree_coeff_optionEquivLeft_add_le_of_ne_zero g_mv hr) ?_
      exact le_trans (totalDegree_rename_le _ _) (semaev3MvPoly_totalDegree_le_four a b)
    have hbez := sylvester_resultant_mv_totalDegree_bezout_le f_poly g_poly (2 ^ (k + 1)) 2
      (semaevTotalDeg (k + 3)) 4 hf hg
    have hrec := semaevTotalDeg_bezout_recurrence (m := k + 3) (by omega)
    have hv : semaevVarDeg (k + 3) = 2 ^ (k + 1) := by
      simp [semaevVarDeg]
    rw [hv] at hrec
    exact le_trans hbez (le_of_eq hrec.symm)

/-- **General `m`-Summand Semaev Geometric Vanishing Theorem (All `m ≥ 2`):**
On ANY short Weierstrass curve `y² = x³ + a·x + b` over ANY field `K` (`2 ≠ 0`), if `m ≥ 2` affine
nonsingular points `P : Fin m → W.Point` sum to `0` (`∑ i, P i = 0`) and every intermediate suffix
sum `∑_{i ≥ j} P i` (`2 ≤ j < m`) is nonzero, then `MvPolynomial.eval x (semaevPoly a b m) = 0`! -/
theorem semaevPoly_vanishes_on_zero_sum {K : Type*} [Field K] [DecidableEq K]
    {W : WeierstrassCurve.Affine K} {a b : K}
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) (ha₄ : W.a₄ = a) (ha₆ : W.a₆ = b)
    (h2 : (2 : K) ≠ 0) :
    ∀ (m : ℕ), 2 ≤ m →
      ∀ (x y : Fin m → K) (hns : ∀ i, W.Nonsingular (x i) (y i)),
        (∑ i : Fin m, WeierstrassCurve.Affine.Point.some (x i) (y i) (hns i)) = 0 →
        (∀ j : ℕ, 2 ≤ j → j < m →
          (∑ i ∈ Finset.univ.filter (fun i : Fin m => j ≤ i.1),
            WeierstrassCurve.Affine.Point.some (x i) (y i) (hns i)) ≠ 0) →
        MvPolynomial.eval x (semaevPoly a b m) = 0
  | 0, hm, _, _, _, _, _ => by omega
  | 1, hm, _, _, _, _, _ => by omega
  | 2, _, x, y, hns, hsum, _ => by
    change MvPolynomial.eval x (semaev2MvPoly (R := K)) = 0
    rw [eval_semaev2MvPoly, semaev2_eq_zero_iff_points (h₁ := hns 0) (h₂ := hns 1)]
    left
    simpa [Fin.sum_univ_two] using hsum
  | 3, _, x, y, hns, hsum, _ => by
    change MvPolynomial.eval x (semaev3MvPoly a b) = 0
    rw [eval_semaev3MvPoly]
    apply semaev3_eq_zero_of_add_add_eq_zero ha₁ ha₂ ha₃ ha₄ ha₆ h2 (h₁ := hns 0) (h₂ := hns 1)
      (h₃ := hns 2)
    simpa [Fin.sum_univ_three] using hsum
  | k + 4, _, x, y, hns, hsum, hsuf => by
    set P : Fin (k + 4) → W.Point := fun i => .some (x i) (y i) (hns i)
    set Q : W.Point := P ⟨k + 2, by omega⟩ + P ⟨k + 3, by omega⟩
    have hQ_ne : Q ≠ 0 := by
      have hs := hsuf (k + 2) (by omega) (by omega)
      have hfilt : Finset.univ.filter (fun i : Fin (k + 4) => k + 2 ≤ i.1) =
          ({⟨k + 2, by omega⟩, ⟨k + 3, by omega⟩} : Finset (Fin (k + 4))) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hfilt, Finset.sum_pair (Fin.ne_of_val_ne (by dsimp; omega))] at hs
      exact hs
    cases hQ_cases : Q with
    | zero => exact absurd hQ_cases hQ_ne
    | some xQ yQ hnsQ =>
      -- Build shortened `(k + 3)`-tuple `(P₀, ..., P_{k+1}, Q)`
      let x' : Fin (k + 3) → K := fun i =>
        if h : i.1 < k + 2 then x ⟨i.1, by omega⟩ else xQ
      let y' : Fin (k + 3) → K := fun i =>
        if h : i.1 < k + 2 then y ⟨i.1, by omega⟩ else yQ
      let hns' : ∀ i : Fin (k + 3), W.Nonsingular (x' i) (y' i) := fun i => by
        dsimp only [x', y']
        split_ifs with h
        · exact hns ⟨i.1, by omega⟩
        · exact hnsQ
      have hP'_eq : ∀ i : Fin (k + 3),
          WeierstrassCurve.Affine.Point.some (x' i) (y' i) (hns' i) =
            if h : i.1 < k + 2 then P ⟨i.1, by omega⟩ else Q := by
        intro i
        dsimp only [x', y', hns']
        split_ifs with h
        · rfl
        · exact hQ_cases.symm
      have hsum' : (∑ i : Fin (k + 3), WeierstrassCurve.Affine.Point.some (x' i) (y' i) (hns' i)) = 0 := by
        simp_rw [hP'_eq]
        rw [Fin.sum_univ_castSucc]
        have hlast : ¬ ((Fin.last (k + 2) : Fin (k + 3)).1 < k + 2) := by simp
        simp only [hlast, ↓reduceDIte]
        have hcast : ∀ j : Fin (k + 2),
            (if h : (j.castSucc : Fin (k + 3)).1 < k + 2
              then P ⟨(j.castSucc : Fin (k + 3)).1, by omega⟩ else Q) =
            P ⟨j.1, by omega⟩ := by
          intro j; simp [j.isLt]
        simp_rw [hcast]
        have hsplit4 : (∑ i : Fin (k + 4), P i) =
            (∑ j : Fin (k + 2), P ⟨j.1, by omega⟩) + Q := by
          rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, add_assoc]
          rfl
        rw [← hsplit4]
        exact hsum
      have hsuf' : ∀ j : ℕ, 2 ≤ j → j < k + 3 →
          (∑ i ∈ Finset.univ.filter (fun i : Fin (k + 3) => j ≤ i.1),
            WeierstrassCurve.Affine.Point.some (x' i) (y' i) (hns' i)) ≠ 0 := by
        intro j hj2 hjm
        simp_rw [hP'_eq]
        have hmain := hsuf j hj2 (by omega)
        -- Show the suffix sum of `(P₀..P_{k+1}, Q)` from `j` equals the suffix sum of `P` from `j`
        have heq_suf :
            (∑ i ∈ Finset.univ.filter (fun i : Fin (k + 3) => j ≤ i.1),
              if h : i.1 < k + 2 then P ⟨i.1, by omega⟩ else Q) =
            (∑ i ∈ Finset.univ.filter (fun i : Fin (k + 4) => j ≤ i.1), P i) := by
          have hmem_last : Fin.last (k + 2) ∈ Finset.univ.filter (fun i : Fin (k + 3) => j ≤ i.1) := by
            simp; omega
          rw [← Finset.add_sum_erase _ _ hmem_last]
          have hlast_val : (if h : (Fin.last (k + 2) : Fin (k + 3)).1 < k + 2
              then P ⟨(Fin.last (k + 2) : Fin (k + 3)).1, by omega⟩ else Q) = Q := by
            simp
          rw [hlast_val]
          have hmem3 : (⟨k + 3, by omega⟩ : Fin (k + 4)) ∈
              Finset.univ.filter (fun i : Fin (k + 4) => j ≤ i.1) := by simp; omega
          rw [← Finset.add_sum_erase _ _ hmem3]
          have hmem2 : (⟨k + 2, by omega⟩ : Fin (k + 4)) ∈
              (Finset.univ.filter (fun i : Fin (k + 4) => j ≤ i.1)).erase ⟨k + 3, by omega⟩ := by
            simp [Fin.ext_iff]; omega
          rw [← Finset.add_sum_erase _ _ hmem2, ← add_assoc, add_comm (P ⟨k + 3, by omega⟩)]
          congr 1
          refine Finset.sum_bij (fun (i : Fin (k + 3)) _ => (⟨i.1, by omega⟩ : Fin (k + 4)))
            ?_ ?_ ?_ ?_
          · intro i hi
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            have hne_last : i.1 ≠ k + 2 := fun h => hi.1 (Fin.ext (by simp [h]))
            refine ⟨Fin.ne_of_val_ne (by dsimp; omega), Fin.ne_of_val_ne (by dsimp; omega), hi.2⟩
          · intro i₁ _ i₂ _ h
            exact Fin.ext (by simpa [Fin.ext_iff] using h)
          · intro b hb
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hb
            have hne2 : b.1 ≠ k + 2 := fun h => hb.1 (Fin.ext h)
            have hne3 : b.1 ≠ k + 3 := fun h => hb.2.1 (Fin.ext h)
            refine ⟨⟨b.1, by omega⟩, ?_, rfl⟩
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨Fin.ne_of_val_ne (by simp; omega), hb.2.2⟩
          · intro i hi
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            have hne_last : i.1 ≠ k + 2 := fun h => hi.1 (Fin.ext (by simp [h]))
            have hlt : i.1 < k + 2 := by omega
            simp [hlt]
        rw [heq_suf]
        exact hmain
      -- By IH, `S_{k+3}(x') = 0`
      have hf_zero : MvPolynomial.eval x' (semaevPoly a b (k + 3)) = 0 :=
        semaevPoly_vanishes_on_zero_sum ha₁ ha₂ ha₃ ha₄ ha₆ h2 (k + 3) (by omega) x' y' hns' hsum' hsuf'
      -- And `S_3(x_{k+2}, x_{k+3}, xQ) = 0` since `P_{k+2} + P_{k+3} - Q = 0`
      have hg_zero : semaev3 a b (x ⟨k + 2, by omega⟩) (x ⟨k + 3, by omega⟩) xQ = 0 := by
        rw [semaev3_eq_zero_iff_signed_sum_zero ha₁ ha₂ ha₃ ha₄ ha₆ h2
          (h₁ := hns ⟨k + 2, by omega⟩) (h₂ := hns ⟨k + 3, by omega⟩) (h₃ := hnsQ)]
        right; left
        change Q - WeierstrassCurve.Affine.Point.some xQ yQ hnsQ = 0
        rw [← hQ_cases, sub_self]
      -- Now evaluate `semaevPoly a b (k + 4) = resultant f_poly g_poly (2^{k+1}) 2` at `x`
      unfold semaevPoly
      dsimp only
      set f_mv := MvPolynomial.rename (semaevLeftMap k) (semaevPoly a b (k + 3))
      set g_mv := MvPolynomial.rename (semaevRightMap k) (semaev3MvPoly a b)
      set f_poly := MvPolynomial.optionEquivLeft K (Fin (k + 4)) f_mv
      set g_poly := MvPolynomial.optionEquivLeft K (Fin (k + 4)) g_mv
      rw [← Polynomial.resultant_map_map (φ := MvPolynomial.eval x)]
      have hf_deg : (f_poly.map (MvPolynomial.eval x)).natDegree ≤ 2 ^ (k + 1) := by
        refine le_trans Polynomial.natDegree_map_le ?_
        rw [MvPolynomial.natDegree_optionEquivLeft]
        have hmap : semaevLeftMap k ⟨k + 2, by omega⟩ = none := by
          simp [semaevLeftMap]
        rw [← hmap, MvPolynomial.degreeOf_rename_of_injective (semaevLeftMap_injective k)]
        simpa [semaevVarDeg] using semaevPoly_degreeOf_le a b (k + 3) (by omega) ⟨k + 2, by omega⟩
      have hg_deg : (g_poly.map (MvPolynomial.eval x)).natDegree ≤ 2 := by
        refine le_trans Polynomial.natDegree_map_le ?_
        rw [MvPolynomial.natDegree_optionEquivLeft]
        have hmap : semaevRightMap k 2 = none := by simp [semaevRightMap]
        rw [← hmap, MvPolynomial.degreeOf_rename_of_injective (semaevRightMap_injective k)]
        exact semaev3MvPoly_degreeOf_le_two a b 2
      apply resultant_eq_zero_of_common_root _ _ hf_deg hg_deg (Or.inr (by decide)) (r := xQ)
      · rw [← MvPolynomial.optionEquivLeft_elim_eval]
        rw [MvPolynomial.eval_rename]
        have hcomp : (fun z => Option.elim z xQ x) ∘ semaevLeftMap k = x' := by
          funext i
          simp only [Function.comp_apply, semaevLeftMap, x']
          split_ifs <;> rfl
        rw [hcomp]
        exact hf_zero
      · rw [← MvPolynomial.optionEquivLeft_elim_eval]
        rw [MvPolynomial.eval_rename, eval_semaev3MvPoly]
        simpa [semaevRightMap] using hg_zero

/-- Helper: top-degree coefficient of a finite product of univariate polynomials is the product of
their top-degree coefficients. -/
private theorem coeff_finset_prod_top {A : Type*} [CommRing A] {ι : Type*} (s : Finset ι)
    (p : ι → A[X]) (d : ι → ℕ) (hdeg : ∀ i ∈ s, (p i).natDegree ≤ d i) :
    (∏ i ∈ s, p i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (p i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    have hpa : (p a).natDegree ≤ d a := hdeg a (Finset.mem_insert_self a s)
    have hps : (∏ i ∈ s, p i).natDegree ≤ ∑ i ∈ s, d i := by
      refine le_trans (Polynomial.natDegree_prod_le s p) ?_
      exact Finset.sum_le_sum (fun i hi => hdeg i (Finset.mem_insert_of_mem hi))
    have hmul : ((p a) * (∏ i ∈ s, p i)).coeff (d a + ∑ i ∈ s, d i) =
        (p a).coeff (d a) * (∏ i ∈ s, p i).coeff (∑ i ∈ s, d i) := by
      rw [Polynomial.coeff_mul]
      rw [Finset.sum_eq_single (d a, ∑ i ∈ s, d i)]
      · intro x hx hne
        rw [Finset.mem_antidiagonal] at hx
        by_cases h1 : d a < x.1
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hpa h1), zero_mul]
        · have h2 : ∑ i ∈ s, d i < x.2 := by
            rcases x with ⟨x1, x2⟩
            dsimp at hx h1 hne ⊢
            have hne' : ¬ (x1 = d a ∧ x2 = ∑ i ∈ s, d i) := fun h => hne (Prod.ext h.1 h.2)
            omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hps h2), mul_zero]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_antidiagonal.mpr rfl)
    rw [hmul, ih (fun i hi => hdeg i (Finset.mem_insert_of_mem hi))]

/-- Helper: top-degree coefficient of `det M` when every column `j` has `natDegree ≤ colDeg j`. -/
private theorem coeff_det_top_colDeg {A : Type*} [CommRing A] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (M : Matrix ι ι A[X]) (colDeg : ι → ℕ)
    (hdeg : ∀ i j, (M i j).natDegree ≤ colDeg j) :
    M.det.coeff (∑ j : ι, colDeg j) = (Matrix.of fun i j => (M i j).coeff (colDeg j)).det := by
  rw [Matrix.det_apply, Matrix.det_apply]
  change (Polynomial.lcoeff A (∑ j : ι, colDeg j)) _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  change ((Equiv.Perm.sign σ : ℤ) • ∏ i, M (σ i) i).coeff (∑ j : ι, colDeg j) = _
  have hsmul : ∀ (u : ℤˣ) (q : A[X]) (k : ℕ), ((u : ℤ) • q).coeff k = (u : ℤ) • (q.coeff k) := by
    intro u q k
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  rw [hsmul]
  congr 1
  simpa using coeff_finset_prod_top Finset.univ (fun j => M (σ j) j) colDeg (fun j _ => hdeg (σ j) j)

/-- Equivalence isolating `Fin.last n` as `none` and `Fin.castSucc i` as `some i`. -/
private def finLastOptionEquiv (n : ℕ) : Fin (n + 1) ≃ Option (Fin n) where
  toFun i := if h : i.1 < n then some ⟨i.1, h⟩ else none
  invFun o := match o with
    | some j => Fin.castSucc j
    | none => Fin.last n
  left_inv i := by
    dsimp only
    split_ifs with h
    · ext; rfl
    · ext; simp; omega
  right_inv o := by
    cases o with
    | none => simp
    | some j => simp [j.isLt]

/-- Algebra equivalence viewing `MvPolynomial (Fin (n + 1)) R` as a univariate polynomial in its
last variable `Fin.last n` over `MvPolynomial (Fin n) R`. -/
private noncomputable def evalLastPolyEquiv (R : Type*) [CommRing R] (n : ℕ) :
    MvPolynomial (Fin (n + 1)) R ≃ₐ[R] (MvPolynomial (Fin n) R)[X] :=
  (MvPolynomial.renameEquiv R (finLastOptionEquiv n)).trans (MvPolynomial.optionEquivLeft R (Fin n))

/-- Helper: `optionEquivLeft` commutes with `rename (Option.map Fin.castSucc)`. -/
private theorem optionEquivLeft_rename_castSucc {n : ℕ} (p : MvPolynomial (Option (Fin n)) R) :
    MvPolynomial.optionEquivLeft R (Fin (n + 1)) (MvPolynomial.rename (Option.map Fin.castSucc) p) =
      (MvPolynomial.optionEquivLeft R (Fin n) p).map (MvPolynomial.rename Fin.castSucc).toRingHom := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p v ih =>
    cases v with
    | none => simp [map_mul, ih]
    | some j => simp [map_mul, ih]

/-- Helper: `evalLastPolyEquiv` sends `rename Fin.castSucc q` to `Polynomial.C q`. -/
private theorem evalLastPolyEquiv_rename_castSucc {n : ℕ} (q : MvPolynomial (Fin n) R) :
    evalLastPolyEquiv R n (MvPolynomial.rename Fin.castSucc q) = Polynomial.C q := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [evalLastPolyEquiv]
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p j ih =>
    rw [map_mul, map_mul, ih, map_mul]
    congr 1
    simp [evalLastPolyEquiv, finLastOptionEquiv, j.isLt]

/-- Helper: `natDegree` of `evalLastPolyEquiv R n p` equals `p.degreeOf (Fin.last n)`. -/
private theorem natDegree_evalLastPolyEquiv {n : ℕ} (p : MvPolynomial (Fin (n + 1)) R) :
    (evalLastPolyEquiv R n p).natDegree = p.degreeOf (Fin.last n) := by
  dsimp only [evalLastPolyEquiv, AlgEquiv.trans_apply]
  rw [MvPolynomial.natDegree_optionEquivLeft, MvPolynomial.renameEquiv_apply]
  have hlast : finLastOptionEquiv n (Fin.last n) = none := by simp [finLastOptionEquiv]
  rw [← hlast, MvPolynomial.degreeOf_rename_of_injective (finLastOptionEquiv n).injective]

/-- Helper: top-degree coefficient of `resultant f g p q` when `f` is constant in the outer
variable (`f = f0.map C`) and every coefficient of `g` has degree `≤ 2` with `coeff 2 = g0.coeff`. -/
private theorem coeff_resultant_top_const_left {A : Type*} [CommRing A]
    (f0 g0 : A[X]) (g : (A[X])[X]) (p q : ℕ)
    (hg_deg : ∀ r : ℕ, (g.coeff r).natDegree ≤ 2)
    (hg_top : ∀ r : ℕ, (g.coeff r).coeff 2 = g0.coeff r) :
    (Polynomial.resultant (f0.map Polynomial.C) g p q).coeff (p * 2) =
      Polynomial.resultant f0 g0 p q := by
  rw [Polynomial.resultant, Polynomial.resultant]
  let colDeg : Fin (p + q) → ℕ := fun j => if j.1 < p then 2 else 0
  have hsum : ∑ j : Fin (p + q), colDeg j = p * 2 := by
    rw [Fin.sum_univ_add]
    simp [colDeg]
  rw [← hsum]
  rw [coeff_det_top_colDeg (Polynomial.sylvester (f0.map Polynomial.C) g p q) colDeg]
  · congr 1
    ext i j
    refine Fin.addCases ?_ ?_ j
    · intro j₁
      have hlt : (Fin.castAdd q j₁).1 < p := j₁.isLt
      simp only [Matrix.of_apply, Polynomial.sylvester, Fin.addCases_left, colDeg, hlt, ↓reduceIte]
      split_ifs
      · exact hg_top _
      · simp
    · intro j₂
      have hnot : ¬ (Fin.natAdd p j₂).1 < p := by simp
      simp only [Matrix.of_apply, Polynomial.sylvester, Fin.addCases_right, colDeg, hnot, ↓reduceIte]
      split_ifs
      · simp [Polynomial.coeff_map]
      · simp
  · intro i j
    refine Fin.addCases ?_ ?_ j
    · intro j₁
      have hlt : (Fin.castAdd q j₁).1 < p := j₁.isLt
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, colDeg, hlt, ↓reduceIte]
      split_ifs
      · exact hg_deg _
      · simp
    · intro j₂
      have hnot : ¬ (Fin.natAdd p j₂).1 < p := by simp
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, colDeg, hnot, ↓reduceIte]
      split_ifs
      · simp [Polynomial.coeff_map]
      · simp

private theorem coeff_quad_0 {A : Type*} [CommRing A] (u₂ u₁ u₀ : A) :
    (Polynomial.C u₂ * Polynomial.X ^ 2 + Polynomial.C u₁ * Polynomial.X + Polynomial.C u₀).coeff 0 = u₀ := by
  simp

private theorem coeff_quad_1 {A : Type*} [CommRing A] (u₂ u₁ u₀ : A) :
    (Polynomial.C u₂ * Polynomial.X ^ 2 + Polynomial.C u₁ * Polynomial.X + Polynomial.C u₀).coeff 1 = u₁ := by
  simp

private theorem coeff_quad_2 {A : Type*} [CommRing A] (u₂ u₁ u₀ : A) :
    (Polynomial.C u₂ * Polynomial.X ^ 2 + Polynomial.C u₁ * Polynomial.X + Polynomial.C u₀).coeff 2 = u₂ := by
  simp

private theorem coeff_quad_gt2 {A : Type*} [CommRing A] (u₂ u₁ u₀ : A) (r : ℕ) :
    (Polynomial.C u₂ * Polynomial.X ^ 2 + Polynomial.C u₁ * Polynomial.X + Polynomial.C u₀).coeff (r + 3) = 0 := by
  simp

/-- Exact `X_{k+3}`-leading coefficient of `semaevPoly a b (k + 4)` equals
`(semaevPoly a b (k + 3)) ^ 2` over EVERY commutative ring `R`! -/
private theorem semaevPoly_coeff_last_top (a b : R) (k : ℕ) :
    ((evalLastPolyEquiv R (k + 3) (semaevPoly a b (k + 4))).coeff (2 ^ (k + 2))) =
      (semaevPoly a b (k + 3)) ^ 2 := by
  set A := MvPolynomial (Fin (k + 3)) R
  set eL := evalLastPolyEquiv R (k + 3)
  set d := 2 ^ (k + 1)
  set f_mv := MvPolynomial.rename (semaevLeftMap k) (semaevPoly a b (k + 3))
  set g_mv := MvPolynomial.rename (semaevRightMap k) (semaev3MvPoly a b)
  set f_poly := MvPolynomial.optionEquivLeft R (Fin (k + 4)) f_mv
  set g_poly := MvPolynomial.optionEquivLeft R (Fin (k + 4)) g_mv
  change (eL.toRingHom (f_poly.resultant g_poly d 2)).coeff (2 ^ (k + 2)) =
    (semaevPoly a b (k + 3)) ^ 2
  rw [← Polynomial.resultant_map_map (φ := eL.toRingHom)]
  -- Factor `semaevLeftMap k = Option.map Fin.castSucc ∘ f0Map`
  let f0Map : Fin (k + 3) → Option (Fin (k + 3)) := fun i =>
    if h : i.1 < k + 2 then some ⟨i.1, by omega⟩ else none
  have hmap_comp : semaevLeftMap k = Option.map Fin.castSucc ∘ f0Map := by
    funext i
    simp only [semaevLeftMap, f0Map, Function.comp_apply]
    split_ifs with h <;> rfl
  set f0_mv := MvPolynomial.rename f0Map (semaevPoly a b (k + 3))
  set f0 : A[X] := MvPolynomial.optionEquivLeft R (Fin (k + 3)) f0_mv
  have hf_map : f_poly.map eL.toRingHom = f0.map Polynomial.C := by
    have hfmv : f_mv = MvPolynomial.rename (Option.map Fin.castSucc) f0_mv := by
      dsimp only [f_mv, f0_mv]
      rw [MvPolynomial.rename_rename, ← hmap_comp]
    have hfpoly : f_poly = f0.map (MvPolynomial.rename Fin.castSucc).toRingHom := by
      dsimp only [f_poly, f0]
      rw [hfmv, optionEquivLeft_rename_castSucc]
    rw [hfpoly, Polynomial.map_map]
    congr 1
    exact RingHom.ext fun q => evalLastPolyEquiv_rename_castSucc q
  -- Express `g_poly.map eL.toRingHom` explicitly as a degree-2 polynomial over `A[X]`
  set xLast : A := MvPolynomial.X (Fin.last (k + 2))
  set g0 : A[X] := (Polynomial.X - Polynomial.C xLast) ^ 2
  set c2 : A[X] := Polynomial.X ^ 2 + Polynomial.C (-2 * xLast) * Polynomial.X +
      Polynomial.C (xLast ^ 2)
  set c1 : A[X] := Polynomial.C (-2 * xLast) * Polynomial.X ^ 2 +
      Polynomial.C (-2 * (xLast ^ 2 + MvPolynomial.C a)) * Polynomial.X +
      Polynomial.C (-2 * (xLast * MvPolynomial.C a + MvPolynomial.C (2 * b)))
  set c0 : A[X] := Polynomial.C (xLast ^ 2) * Polynomial.X ^ 2 +
      Polynomial.C (-2 * xLast * MvPolynomial.C a - MvPolynomial.C (4 * b)) * Polynomial.X +
      Polynomial.C (MvPolynomial.C a ^ 2 - MvPolynomial.C (4 * b) * xLast)
  have hg_explicit :
      g_poly.map eL.toRingHom =
        Polynomial.C c2 * Polynomial.X ^ 2 + Polynomial.C c1 * Polynomial.X + Polynomial.C c0 := by
    have h0 : eL.toRingHom (MvPolynomial.X (⟨k + 2, by omega⟩ : Fin (k + 4))) =
        Polynomial.C xLast := by
      change (MvPolynomial.optionEquivLeft R (Fin (k + 3)))
        ((MvPolynomial.renameEquiv R (finLastOptionEquiv (k + 3)))
          (MvPolynomial.X (⟨k + 2, by omega⟩ : Fin (k + 4)))) = Polynomial.C xLast
      rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
      have hlt : (⟨k + 2, by omega⟩ : Fin (k + 4)).1 < k + 3 := by dsimp; omega
      simp [finLastOptionEquiv, hlt, xLast, Fin.last]
    have h1 : eL.toRingHom (MvPolynomial.X (⟨k + 3, by omega⟩ : Fin (k + 4))) = Polynomial.X := by
      change (MvPolynomial.optionEquivLeft R (Fin (k + 3)))
        ((MvPolynomial.renameEquiv R (finLastOptionEquiv (k + 3)))
          (MvPolynomial.X (⟨k + 3, by omega⟩ : Fin (k + 4)))) = Polynomial.X
      rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
      simp [finLastOptionEquiv]
    have hc : ∀ r : R, eL.toRingHom (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) := fun r => by
      change (MvPolynomial.optionEquivLeft R (Fin (k + 3)))
        ((MvPolynomial.renameEquiv R (finLastOptionEquiv (k + 3))) (MvPolynomial.C r)) = _
      rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C, MvPolynomial.optionEquivLeft_C]
    have hr0 : semaevRightMap k 0 = some ⟨k + 2, by omega⟩ := by
      simp [semaevRightMap]
    have hr1 : semaevRightMap k 1 = some ⟨k + 3, by omega⟩ := by
      simp [semaevRightMap]
    have hr2 : semaevRightMap k 2 = none := by
      simp [semaevRightMap]
    dsimp only [g_poly, g_mv, semaev3MvPoly, semaev3, c2, c1, c0]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, MvPolynomial.rename_X,
      MvPolynomial.rename_C, hr0, hr1, hr2, MvPolynomial.optionEquivLeft_X_none,
      MvPolynomial.optionEquivLeft_X_some, MvPolynomial.optionEquivLeft_C,
      Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_ofNat, Polynomial.map_X, Polynomial.map_C, h0, h1, hc]
    ring
  have hg_coeff : ∀ r : ℕ,
      (g_poly.map eL.toRingHom).coeff r =
        if r = 2 then c2 else if r = 1 then c1 else if r = 0 then c0 else 0 := by
    intro r
    rw [hg_explicit]
    rcases r with _ | _ | _ | r <;> simp [Polynomial.coeff_C]
  have hg_deg : ∀ r : ℕ, ((g_poly.map eL.toRingHom).coeff r).natDegree ≤ 2 := by
    intro r
    rw [hg_coeff]
    split_ifs
    · dsimp only [c2]; compute_degree!
    · dsimp only [c1]; compute_degree!
    · dsimp only [c0]; compute_degree!
    · simp
  have hg_top : ∀ r : ℕ, ((g_poly.map eL.toRingHom).coeff r).coeff 2 = g0.coeff r := by
    intro r
    rw [hg_coeff]
    have hg0_exp : g0 = Polynomial.C 1 * Polynomial.X ^ 2 + Polynomial.C (-2 * xLast) * Polynomial.X +
        Polynomial.C (xLast ^ 2) := by
      dsimp only [g0]; simp only [map_one, one_mul, map_mul, map_neg, map_ofNat, map_pow]; ring
    have hc2_exp : c2 = Polynomial.C 1 * Polynomial.X ^ 2 + Polynomial.C (-2 * xLast) * Polynomial.X +
        Polynomial.C (xLast ^ 2) := by
      dsimp only [c2]; simp
    rw [hg0_exp]
    match r with
    | 0 => simp only [OfNat.zero_ne_ofNat, Nat.zero_ne_one, ↓reduceIte, c0, coeff_quad_2, coeff_quad_0]
    | 1 => simp only [OfNat.one_ne_ofNat, ↓reduceIte, c1, coeff_quad_2, coeff_quad_1]
    | 2 => simp only [↓reduceIte, hc2_exp, coeff_quad_2]
    | r + 3 =>
      have h0 : r + 3 ≠ 0 := by omega
      have h1 : r + 3 ≠ 1 := by omega
      have h2 : r + 3 ≠ 2 := by omega
      simp only [h2, h1, h0, ↓reduceIte, Polynomial.coeff_zero, coeff_quad_gt2]
  rw [hf_map]
  have hpow : 2 ^ (k + 2) = d * 2 := by dsimp only [d]; ring
  rw [hpow, coeff_resultant_top_const_left f0 g0 _ d 2 hg_deg hg_top]
  -- Evaluate `resultant f0 ((X - C xLast) ^ 2) d 2 = (-1)^(d * 2) * (eval xLast f0) ^ 2`
  have hf0_deg : f0.natDegree ≤ d := by
    dsimp only [f0, f0_mv]
    rw [MvPolynomial.natDegree_optionEquivLeft]
    have hinj : Function.Injective f0Map := by
      intro i j hij
      dsimp only [f0Map] at hij
      split_ifs at hij with hi hj
      · have hval : (⟨i.1, by omega⟩ : Fin (k + 3)) = ⟨j.1, by omega⟩ := Option.some.inj hij
        exact Fin.ext (by simpa using congrArg Fin.val hval)
      · exact Fin.ext (by have := i.isLt; have := j.isLt; omega)
    have hnone : f0Map ⟨k + 2, by omega⟩ = none := by simp [f0Map]
    rw [← hnone, MvPolynomial.degreeOf_rename_of_injective hinj]
    simpa [semaevVarDeg, d] using semaevPoly_degreeOf_le a b (k + 3) (by omega) ⟨k + 2, by omega⟩
  rw [Polynomial.resultant_X_sub_C_pow_right f0 xLast d 2 hf0_deg]
  have hsign : (-1 : A) ^ (d * 2) = 1 := by
    rw [mul_comm, pow_mul]
    simp
  rw [hsign, one_mul]
  congr 1
  -- Finally, `Polynomial.eval xLast f0 = semaevPoly a b (k + 3)`
  dsimp only [f0, f0_mv, xLast]
  have heval_f0 : ∀ p : MvPolynomial (Fin (k + 3)) R,
      Polynomial.eval (MvPolynomial.X (Fin.last (k + 2)))
        (MvPolynomial.optionEquivLeft R (Fin (k + 3)) (MvPolynomial.rename f0Map p)) = p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => simp
    | add p q ihp ihq => simp [map_add, ihp, ihq]
    | mul_X p j ih =>
      simp only [map_mul, MvPolynomial.rename_X, ih, Polynomial.eval_mul]
      congr 1
      dsimp only [f0Map]
      split_ifs with hj
      · simp
      · have hjeq : j = Fin.last (k + 2) := Fin.ext (by simp; omega)
        simp [hjeq]
  exact heval_f0 (semaevPoly a b (k + 3))

/-- **Universal Non-Vanishing & Exact Last-Variable Degree `2^{m-2}` of All Recursive Semaev
Polynomials (`semaevPoly_ne_zero` & `semaevPoly_degreeOf_last_eq`):**
Over EVERY integral domain `R` (in particular Bitcoin's `𝔽_p = ZMod Secp256k1.p`), for EVERY
`m ≥ 2`, the genuine recursive Semaev polynomial `semaevPoly a b m` is strictly NON-ZERO and has
EXACT degree `2 ^ (m - 2)` in its last variable `Fin.last (m - 1)`! -/
theorem semaevPoly_ne_zero [IsDomain R] (a b : R) :
    ∀ (m : ℕ), 2 ≤ m → semaevPoly a b m ≠ 0
  | 0, hm => by omega
  | 1, hm => by omega
  | 2, _ => by
    intro h0
    have hdeg := (semaev2MvPoly_degree_profile (R := R)).1 0
    change (semaev2MvPoly (R := R)) = 0 at h0
    rw [h0, MvPolynomial.degreeOf_zero] at hdeg
    omega
  | 3, _ => by
    intro h0
    have hdeg := semaev3MvPoly_degreeOf_eq_two a b 0
    change (semaev3MvPoly a b) = 0 at h0
    rw [h0, MvPolynomial.degreeOf_zero] at hdeg
    omega
  | k + 4, _ => by
    intro h0
    have ih := semaevPoly_ne_zero a b (k + 3) (by omega)
    have htop := semaevPoly_coeff_last_top a b k
    rw [h0, map_zero, Polynomial.coeff_zero] at htop
    exact pow_ne_zero 2 ih htop.symm

/-- Exact last-variable degree `(semaevPoly a b m).degreeOf ⟨m - 1, _⟩ = 2 ^ (m - 2)` for
EVERY `m ≥ 2` over EVERY integral domain `R`. -/
theorem semaevPoly_degreeOf_last_eq [IsDomain R] (a b : R) :
    ∀ (m : ℕ) (hm : 2 ≤ m),
      (semaevPoly a b m).degreeOf ⟨m - 1, by omega⟩ = 2 ^ (m - 2)
  | 0, hm => by omega
  | 1, hm => by omega
  | 2, _ => (semaev2MvPoly_degree_profile (R := R)).1 ⟨1, by omega⟩
  | 3, _ => semaev3MvPoly_degreeOf_eq_two a b ⟨2, by omega⟩
  | k + 4, _ => by
    apply le_antisymm
    · simpa [semaevVarDeg] using semaevPoly_degreeOf_le a b (k + 4) (by omega) ⟨k + 3, by omega⟩
    · have hne : (semaevPoly a b (k + 3)) ^ 2 ≠ 0 :=
        pow_ne_zero 2 (semaevPoly_ne_zero a b (k + 3) (by omega))
      have htop : (evalLastPolyEquiv R (k + 3) (semaevPoly a b (k + 4))).coeff
          (2 ^ (k + 2)) ≠ 0 := by
        rw [semaevPoly_coeff_last_top a b k]
        exact hne
      have hnat : 2 ^ (k + 2) ≤
          (evalLastPolyEquiv R (k + 3) (semaevPoly a b (k + 4))).natDegree :=
        Polynomial.le_natDegree_of_ne_zero htop
      simpa [natDegree_evalLastPolyEquiv, Fin.last] using hnat

/-- Direct Bitcoin `secp256k1` instantiation: for EVERY `m ≥ 2`, `semaevPoly 0 7 m` over
`ZMod Secp256k1.p` is strictly non-zero and has exact degree `2 ^ (m - 2)` in its last variable! -/
theorem secp256k1_semaevPoly_ne_zero_and_exact_deg (m : ℕ) (hm : 2 ≤ m) :
    semaevPoly (0 : ZMod Secp256k1.p) (7 : ZMod Secp256k1.p) m ≠ 0 ∧
    (semaevPoly (0 : ZMod Secp256k1.p) (7 : ZMod Secp256k1.p) m).degreeOf ⟨m - 1, by omega⟩ =
      2 ^ (m - 2) :=
  ⟨semaevPoly_ne_zero 0 7 m hm, semaevPoly_degreeOf_last_eq 0 7 m hm⟩

end RecursiveSemaevPoly

/-! ### 2B. Macaulay / XL / Gröbner Linearization Matrix Column Explosion -/

/-- Exact column count of the degree-`D` Macaulay / XL linearization matrix in `v` variables:
the number of monomials in `v` variables of total degree `≤ D`, equal to `Nat.choose (v + D) D`. -/
def macaulayCols (v D : ℕ) : ℕ :=
  Nat.choose (v + D) D

/-- Exact stars-and-bars bijection: `macaulayCols v D = Fintype.card (Sym (Fin (v + 1)) D)`,
matching the count of degree-`D` homogeneous monomials in `v + 1` variables (equivalently
degree-`≤ D` monomials in `v` variables). -/
theorem macaulayCols_eq_card_sym (v D : ℕ) :
    Fintype.card (Sym (Fin (v + 1)) D) = macaulayCols v D := by
  rw [Sym.card_sym_eq_choose, Fintype.card_fin]
  unfold macaulayCols
  congr 1
  omega

theorem macaulayCols_mono_left {v₁ v₂ : ℕ} (h : v₁ ≤ v₂) (D : ℕ) :
    macaulayCols v₁ D ≤ macaulayCols v₂ D :=
  Nat.choose_le_choose D (by omega)

theorem macaulayCols_mono_right (v : ℕ) {D₁ D₂ : ℕ} (h : D₁ ≤ D₂) :
    macaulayCols v D₁ ≤ macaulayCols v D₂ := by
  unfold macaulayCols
  rw [add_comm v D₁, Nat.choose_symm_add, add_comm v D₂, Nat.choose_symm_add]
  exact Nat.choose_le_choose v (by omega)

/-- Exact descending-factorial identity `D! * macaulayCols v D = (v + D).descFactorial D`
(avoids Pascal-triangle blowup in kernel checks). -/
theorem factorial_mul_macaulayCols (v D : ℕ) :
    D.factorial * macaulayCols v D = (v + D).descFactorial D := by
  unfold macaulayCols
  exact (Nat.descFactorial_eq_factorial_mul_choose (v + D) D).symm

/-- Universal algebraic lower bound: `(v + 1) ^ D ≤ D! * macaulayCols v D`. -/
theorem macaulayCols_factorial_mul_ge_pow (v D : ℕ) :
    (v + 1) ^ D ≤ D.factorial * macaulayCols v D := by
  rw [factorial_mul_macaulayCols]
  induction D with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', show v + (d + 1) = (v + d) + 1 by omega, Nat.succ_descFactorial_succ]
    have hmul : (v + 1) * (v + 1) ^ d ≤ (v + d + 1) * (v + d).descFactorial d :=
      Nat.mul_le_mul (by omega) ih
    exact hmul

/-- Universal division-form lower bound on Macaulay columns: `(v + 1) ^ D / D! ≤ macaulayCols v D`
(and in particular `v ^ D / D! ≤ macaulayCols v D`). -/
theorem macaulayCols_ge_pow (v D : ℕ) :
    (v + 1) ^ D / D.factorial ≤ macaulayCols v D ∧ v ^ D / D.factorial ≤ macaulayCols v D := by
  have h1 : (v + 1) ^ D / D.factorial ≤ macaulayCols v D :=
    Nat.div_le_of_le_mul (macaulayCols_factorial_mul_ge_pow v D)
  have h2 : v ^ D ≤ (v + 1) ^ D := Nat.pow_le_pow_left (Nat.le_succ v) D
  exact ⟨h1, le_trans (Nat.div_le_div_right h2) h1⟩

/-- Fast kernel-friendly strict lower-bound criterion for `macaulayCols v D` via `descFactorial`. -/
theorem macaulayCols_gt_of_descFactorial {v D L : ℕ}
    (h : L * D.factorial < (v + D).descFactorial D) :
    L < macaulayCols v D := by
  have hfac := factorial_mul_macaulayCols v D
  have hpos : 0 < D.factorial := Nat.factorial_pos D
  by_contra hle
  push Not at hle
  have hmul : macaulayCols v D * D.factorial ≤ L * D.factorial :=
    Nat.mul_le_mul_right D.factorial hle
  rw [mul_comm] at hfac
  omega

/-- **Concrete Macaulay Matrix Column Explosion at Semaev `S_4, S_5, S_6` Degrees:**
For polynomial systems linearized at the Semaev total degree `D = semaevTotalDeg m`:
* `m = 4` (`D = 12`): `v = 128 ⇒ > 2^56` columns; `v = 256 ⇒ > 2^67` columns;
* `m = 5` (`D = 32`): `v = 64 ⇒ > 2^84`; `v = 128 ⇒ > 2^111`; `v = 256 ⇒ > 2^141` (`> 2^128`!);
* `m = 6` (`D = 80`): `v = 64 ⇒ > 2^138`; `v = 128 ⇒ > 2^195`; `v = 256 ⇒ > 2^261`! -/
theorem macaulayCols_semaev_explosion :
    (2 ^ 56 < macaulayCols 128 (semaevTotalDeg 4) ∧
      2 ^ 67 < macaulayCols 256 (semaevTotalDeg 4)) ∧
    (2 ^ 84 < macaulayCols 64 (semaevTotalDeg 5) ∧
      2 ^ 111 < macaulayCols 128 (semaevTotalDeg 5) ∧
      2 ^ 141 < macaulayCols 256 (semaevTotalDeg 5)) ∧
    (2 ^ 138 < macaulayCols 64 (semaevTotalDeg 6) ∧
      2 ^ 195 < macaulayCols 128 (semaevTotalDeg 6) ∧
      2 ^ 261 < macaulayCols 256 (semaevTotalDeg 6)) :=
  ⟨⟨macaulayCols_gt_of_descFactorial (by decide),
    macaulayCols_gt_of_descFactorial (by decide)⟩,
   ⟨macaulayCols_gt_of_descFactorial (by decide),
    macaulayCols_gt_of_descFactorial (by decide),
    macaulayCols_gt_of_descFactorial (by decide)⟩,
   ⟨macaulayCols_gt_of_descFactorial (by decide),
    macaulayCols_gt_of_descFactorial (by decide),
    macaulayCols_gt_of_descFactorial (by decide)⟩⟩

/-- Monotonicity corollary: ANY Macaulay system with `v ≥ 256` variables at degree `D ≥ semaevTotalDeg 5`
has strictly more than `2 ^ 141` (hence `> 2 ^ 128`) columns! -/
theorem macaulayCols_ge_2pow141_of_S5 {v D : ℕ} (hv : 256 ≤ v) (hD : semaevTotalDeg 5 ≤ D) :
    2 ^ 141 < macaulayCols v D :=
  lt_of_lt_of_le macaulayCols_semaev_explosion.2.1.2.2
    (le_trans (macaulayCols_mono_left hv (semaevTotalDeg 5)) (macaulayCols_mono_right v hD))

/-! ## Section 3: Unconditional `m`-Summand Factor-Base Index-Calculus Counting Squeeze -/

section FactorBaseCounting

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Unsigned `m`-summand sumset of a factor base `F : Finset G`: all unordered sums of `m`
elements from `F` (with repetition allowed). -/
def unsignedSumset (F : Finset G) (m : ℕ) : Finset G :=
  (F.sym m).image (fun s => s.1.sum)

/-- Signed augmented alphabet `{0} ∪ F ∪ (-F)` allowing signs `ε ∈ {-1, 0, +1}` (and hence sums
of at most `m` signed elements of `F`). -/
def signedAlphabet (F : Finset G) : Finset G :=
  insert (0 : G) (F ∪ F.image (fun x => -x))

/-- Signed `≤ m`-summand sumset of a factor base `F : Finset G`: all sums `∑_{i=1}^m ε_i p_i`
with `p_i ∈ F` and `ε_i ∈ {-1, 0, +1}`, unordered up to permutation. -/
def signedSumset (F : Finset G) (m : ℕ) : Finset G :=
  unsignedSumset (signedAlphabet F) m

/-- Every ordered `m`-tuple sum from `F` lies in `unsignedSumset F m`. -/
theorem sum_mem_unsignedSumset {F : Finset G} {m : ℕ} (f : Fin m → G) (hf : ∀ i, f i ∈ F) :
    (∑ i : Fin m, f i) ∈ unsignedSumset F m := by
  unfold unsignedSumset
  rw [Finset.mem_image]
  have hcard : (Finset.univ.val.map f).card = m := by
    rw [Multiset.card_map]
    exact Finset.card_fin m
  let s : Sym G m := ⟨Finset.univ.val.map f, hcard⟩
  refine ⟨s, ?_, ?_⟩
  · rw [Finset.mem_sym_iff]
    intro a ha
    have hmem : a ∈ Finset.univ.val.map f := ha
    rw [Multiset.mem_map] at hmem
    rcases hmem with ⟨i, _, rfl⟩
    exact hf i
  · rfl

/-- Every signed `m`-summand combination `∑_{i : Fin m} ε_i • p_i` (`p_i ∈ F`, `ε_i ∈ {-1, 0, +1}`)
lies in `signedSumset F m`. -/
theorem signed_sum_mem_signedSumset {F : Finset G} {m : ℕ}
    (p : Fin m → G) (ε : Fin m → ℤ)
    (hp : ∀ i, p i ∈ F) (hε : ∀ i, ε i = -1 ∨ ε i = 0 ∨ ε i = 1) :
    (∑ i : Fin m, ε i • p i) ∈ signedSumset F m := by
  apply sum_mem_unsignedSumset (fun i => ε i • p i)
  intro i
  unfold signedAlphabet
  rcases hε i with hneg | hzero | hpos
  · rw [hneg, neg_one_zsmul]
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hp i)))
  · rw [hzero, zero_zsmul]
    exact Finset.mem_insert_self _ _
  · rw [hpos, one_zsmul]
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (hp i))

theorem zero_mem_signedSumset (F : Finset G) (m : ℕ) : (0 : G) ∈ signedSumset F m := by
  unfold signedSumset
  have h := sum_mem_unsignedSumset (F := signedAlphabet F) (m := m) (fun _ => (0 : G))
    (fun _ => Finset.mem_insert_self 0 _)
  simpa using h

theorem signedSumset_mono_m (F : Finset G) {k m : ℕ} (hkm : k ≤ m) :
    signedSumset F k ⊆ signedSumset F m := by
  intro g hg
  unfold signedSumset unsignedSumset at hg ⊢
  rw [Finset.mem_image] at hg ⊢
  rcases hg with ⟨s, hs, rfl⟩
  rw [Finset.mem_sym_iff] at hs
  have hcard : (s.1 + Multiset.replicate (m - k) (0 : G)).card = m := by
    rw [Multiset.card_add, s.2, Multiset.card_replicate]
    omega
  let s' : Sym G m := ⟨s.1 + Multiset.replicate (m - k) (0 : G), hcard⟩
  refine ⟨s', ?_, ?_⟩
  · rw [Finset.mem_sym_iff]
    intro a ha
    have hmem : a ∈ s.1 + Multiset.replicate (m - k) (0 : G) := ha
    rw [Multiset.mem_add] at hmem
    rcases hmem with h1 | h2
    · exact hs a h1
    · rw [Multiset.eq_of_mem_replicate h2]
      exact Finset.mem_insert_self 0 _
  · change (s.1 + Multiset.replicate (m - k) (0 : G)).sum = s.1.sum
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_zero, add_zero]

private theorem multiset_pmap_subtype_mk_map_val {α : Type*} {p : α → Prop}
    (t : Multiset {x : α // p x}) (ht : ∀ a ∈ t.map Subtype.val, p a) :
    (t.map Subtype.val).pmap Subtype.mk ht = t := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons x t ih =>
    simp only [Multiset.map_cons, Multiset.pmap_cons]
    congr 1
    exact ih (fun a ha => ht a (by rw [Multiset.map_cons]; exact Multiset.mem_cons_of_mem ha))

private theorem multiset_map_val_pmap_subtype_mk {α : Type*} {p : α → Prop}
    (t : Multiset α) (ht : ∀ a ∈ t, p a) :
    (t.pmap Subtype.mk ht).map Subtype.val = t := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons x t ih =>
    simp only [Multiset.pmap_cons, Multiset.map_cons]
    congr 1
    exact ih (fun a ha => ht a (Multiset.mem_cons_of_mem ha))

/-- Exact cardinality of `F.sym m`: stars-and-bars `Nat.choose (F.card + m - 1) m`. -/
theorem card_finset_sym {α : Type*} [DecidableEq α] (F : Finset α) (m : ℕ) :
    (F.sym m).card = Nat.choose (F.card + m - 1) m := by
  have heq : (F.sym m).card = Fintype.card (Sym F m) := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨s, hs⟩ =>
          ⟨s.1.pmap Subtype.mk (fun a ha => (Finset.mem_sym_iff.mp hs) a ha),
            by rw [Multiset.card_pmap, s.2]⟩
        invFun := fun s =>
          ⟨s.map Subtype.val, Finset.mem_sym_iff.mpr (fun a ha => by
            rcases Sym.mem_map.mp ha with ⟨b, _, rfl⟩
            exact b.2)⟩
        left_inv := fun ⟨s, hs⟩ => by
          apply Subtype.ext
          apply Subtype.ext
          exact multiset_map_val_pmap_subtype_mk s.1 _
        right_inv := fun s => by
          apply Subtype.ext
          exact multiset_pmap_subtype_mk_map_val s.1 _ }
  rw [heq, Sym.card_sym_eq_choose, Fintype.card_coe]

/-- Exact cardinality ceiling for the unsigned `m`-sumset. -/
theorem card_unsignedSumset_le (F : Finset G) (m : ℕ) :
    (unsignedSumset F m).card ≤ Nat.choose (F.card + m - 1) m := by
  unfold unsignedSumset
  exact le_trans Finset.card_image_le (le_of_eq (card_finset_sym F m))

theorem card_signedAlphabet_le (F : Finset G) :
    (signedAlphabet F).card ≤ 2 * F.card + 1 := by
  unfold signedAlphabet
  have h1 : (insert (0 : G) (F ∪ F.image (fun x => -x))).card ≤
      (F ∪ F.image (fun x => -x)).card + 1 := Finset.card_insert_le _ _
  have h2 : (F ∪ F.image (fun x => -x)).card ≤ F.card + (F.image (fun x => -x)).card :=
    Finset.card_union_le _ _
  have h3 : (F.image (fun x => -x)).card ≤ F.card := Finset.card_image_le
  omega

/-- **Exact Combinatorial Coverage Ceiling for the Signed `≤ m`-Summand Sumset:**
For ANY finite abelian group `G` and ANY factor base `F : Finset G`,
`(signedSumset F m).card ≤ Nat.choose (2 * F.card + m) m`! -/
theorem card_signedSumset_le (F : Finset G) (m : ℕ) :
    (signedSumset F m).card ≤ Nat.choose (2 * F.card + m) m := by
  unfold signedSumset
  refine le_trans (card_unsignedSumset_le (signedAlphabet F) m) ?_
  have hcard : (signedAlphabet F).card + m - 1 ≤ 2 * F.card + m := by
    have := card_signedAlphabet_le F
    omega
  exact Nat.choose_le_choose m hcard

/-- Descending-factorial and power forms of the signed coverage ceiling. -/
theorem factorial_mul_card_signedSumset_le (F : Finset G) (m : ℕ) :
    m.factorial * (signedSumset F m).card ≤ (2 * F.card + m).descFactorial m ∧
    m.factorial * (signedSumset F m).card ≤ (2 * F.card + m) ^ m := by
  have h1 : m.factorial * (signedSumset F m).card ≤ m.factorial * Nat.choose (2 * F.card + m) m :=
    Nat.mul_le_mul_left m.factorial (card_signedSumset_le F m)
  rw [← Nat.descFactorial_eq_factorial_mul_choose] at h1
  exact ⟨h1, le_trans h1 (Nat.descFactorial_le_pow (2 * F.card + m) m)⟩

end FactorBaseCounting

/-! ### 3A. Exact Binomial Ratio Monotonicity & Pure-`ℕ` Free-Genie Index-Calculus Squeeze -/

/-- Exact binomial step identity: `(N + 1 - m) * C(N + 1, m) = (N + 1) * C(N, m)` for `m ≤ N`. -/
private theorem choose_succ_absorption {N m : ℕ} (hm : m ≤ N) :
    (N + 1 - m) * Nat.choose (N + 1) m = (N + 1) * Nat.choose N m := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (le_trans hm (Nat.le_succ N))
  have h2 := Nat.choose_mul_factorial_mul_factorial hm
  have hsub : N + 1 - m = (N - m) + 1 := by omega
  have hfac_n : (N + 1).factorial = (N + 1) * N.factorial := Nat.factorial_succ N
  have hfac_sub : (N + 1 - m).factorial = (N + 1 - m) * (N - m).factorial := by
    rw [hsub, Nat.factorial_succ]
  have heq : ((N + 1 - m) * Nat.choose (N + 1) m) * (m.factorial * (N - m).factorial) =
      ((N + 1) * Nat.choose N m) * (m.factorial * (N - m).factorial) := by
    calc ((N + 1 - m) * Nat.choose (N + 1) m) * (m.factorial * (N - m).factorial)
        = (Nat.choose (N + 1) m * m.factorial) * ((N + 1 - m) * (N - m).factorial) := by ring
      _ = Nat.choose (N + 1) m * m.factorial * (N + 1 - m).factorial := by rw [← hfac_sub]
      _ = (N + 1).factorial := h1
      _ = (N + 1) * N.factorial := hfac_n
      _ = (N + 1) * (Nat.choose N m * m.factorial * (N - m).factorial) := by rw [← h2]
      _ = ((N + 1) * Nat.choose N m) * (m.factorial * (N - m).factorial) := by ring
  have hpos : 0 < m.factorial * (N - m).factorial :=
    Nat.mul_pos (Nat.factorial_pos m) (Nat.factorial_pos (N - m))
  exact Nat.eq_of_mul_eq_mul_right hpos heq

/-- **Key Ratio-Monotonicity Step:**
For EVERY `B ≥ 1` and `m ≥ 2`, `C(2B + m, m) / B` is monotonically increasing in `B`:
`(B + 1) * Nat.choose (2 * B + m) m ≤ B * Nat.choose (2 * (B + 1) + m) m`. -/
theorem choose_two_mul_add_div_mono_step {B m : ℕ} (hB : 1 ≤ B) (hm : 2 ≤ m) :
    (B + 1) * Nat.choose (2 * B + m) m ≤ B * Nat.choose (2 * (B + 1) + m) m := by
  have h1 := choose_succ_absorption (N := 2 * B + m) (m := m) (by omega)
  have h2 := choose_succ_absorption (N := 2 * B + m + 1) (m := m) (by omega)
  have hsub1 : 2 * B + m + 1 - m = 2 * B + 1 := by omega
  have hsub2 : 2 * B + m + 1 + 1 - m = 2 * B + 2 := by omega
  have htop : 2 * B + m + 1 + 1 = 2 * (B + 1) + m := by omega
  rw [hsub1] at h1
  rw [hsub2, htop] at h2
  have hprod :
      (2 * B + 2) * (2 * B + 1) * Nat.choose (2 * (B + 1) + m) m =
      (2 * B + m + 2) * (2 * B + m + 1) * Nat.choose (2 * B + m) m := by
    calc (2 * B + 2) * (2 * B + 1) * Nat.choose (2 * (B + 1) + m) m
        = (2 * B + 1) * ((2 * B + 2) * Nat.choose (2 * (B + 1) + m) m) := by ring
      _ = (2 * B + 1) * ((2 * (B + 1) + m) * Nat.choose (2 * B + m + 1) m) := by rw [h2]
      _ = (2 * B + m + 2) * ((2 * B + 1) * Nat.choose (2 * B + m + 1) m) := by ring
      _ = (2 * B + m + 2) * ((2 * B + m + 1) * Nat.choose (2 * B + m) m) := by rw [h1]
      _ = (2 * B + m + 2) * (2 * B + m + 1) * Nat.choose (2 * B + m) m := by ring
  have hcoef : (B + 1) * ((2 * B + 2) * (2 * B + 1)) ≤ B * ((2 * B + m + 2) * (2 * B + m + 1)) := by
    have hge : B * ((2 * B + 4) * (2 * B + 3)) ≤ B * ((2 * B + m + 2) * (2 * B + m + 1)) :=
      Nat.mul_le_mul_left B (Nat.mul_le_mul (by omega) (by omega))
    nlinarith
  have hineq :
      (2 * B + 2) * (2 * B + 1) * ((B + 1) * Nat.choose (2 * B + m) m) ≤
      (2 * B + 2) * (2 * B + 1) * (B * Nat.choose (2 * (B + 1) + m) m) := by
    calc (2 * B + 2) * (2 * B + 1) * ((B + 1) * Nat.choose (2 * B + m) m)
        = (B + 1) * ((2 * B + 2) * (2 * B + 1)) * Nat.choose (2 * B + m) m := by ring
      _ ≤ B * ((2 * B + m + 2) * (2 * B + m + 1)) * Nat.choose (2 * B + m) m :=
          Nat.mul_le_mul_right _ hcoef
      _ = B * ((2 * B + m + 2) * (2 * B + m + 1) * Nat.choose (2 * B + m) m) := by ring
      _ = B * ((2 * B + 2) * (2 * B + 1) * Nat.choose (2 * (B + 1) + m) m) := by rw [← hprod]
      _ = (2 * B + 2) * (2 * B + 1) * (B * Nat.choose (2 * (B + 1) + m) m) := by ring
  exact Nat.le_of_mul_le_mul_left hineq (by positivity)

/-- **Global Ratio Monotonicity (`1 ≤ B ≤ B₀`, `m ≥ 2`):**
`B₀ * Nat.choose (2 * B + m) m ≤ B * Nat.choose (2 * B₀ + m) m`. -/
theorem choose_two_mul_add_div_mono {B B₀ m : ℕ} (hB : 1 ≤ B) (hle : B ≤ B₀) (hm : 2 ≤ m) :
    B₀ * Nat.choose (2 * B + m) m ≤ B * Nat.choose (2 * B₀ + m) m := by
  induction hle with
  | refl => exact le_refl _
  | @step k hBk ih =>
    have hstep := choose_two_mul_add_div_mono_step (B := k) (m := m) (le_trans hB hBk) hm
    have hk_pos : 0 < k := lt_of_lt_of_le (by decide : 0 < 1) (le_trans hB hBk)
    have hmul : k * ((k + 1) * Nat.choose (2 * B + m) m) ≤
        k * (B * Nat.choose (2 * (k + 1) + m) m) := by
      calc k * ((k + 1) * Nat.choose (2 * B + m) m)
          = (k + 1) * (k * Nat.choose (2 * B + m) m) := by ring
        _ ≤ (k + 1) * (B * Nat.choose (2 * k + m) m) := Nat.mul_le_mul_left (k + 1) ih
        _ = B * ((k + 1) * Nat.choose (2 * k + m) m) := by ring
        _ ≤ B * (k * Nat.choose (2 * (k + 1) + m) m) := Nat.mul_le_mul_left B hstep
        _ = k * (B * Nat.choose (2 * (k + 1) + m) m) := by ring
    exact Nat.le_of_mul_le_mul_left hmul hk_pos

/-- **Unconditional Memory-Capped / LA-Free Index-Calculus Relation Floor:**
For ANY finite abelian group `G` of size `n`, ANY `m ≥ 2`, and ANY factor base `F : Finset G`
with `1 ≤ F.card ≤ B_max`, EVEN WITH FREE LINEAR ALGEBRA AND A FREE ZERO-COST SPLITTING GENIE:
any relation-collection schedule obeying `F.card * n ≤ T_rel * (signedSumset F m).card` satisfies
`B_max * n ≤ T_rel * Nat.choose (2 * B_max + m) m`, and hence `W₀ < T_rel` whenever
`W₀ * (2 * B_max + m).descFactorial m < m! * B_max * n`! -/
theorem indexCalculus_memoryCapped_rel_floor
    {G : Type*} [AddCommGroup G] [DecidableEq G]
    {n m B_max W₀ T_rel : ℕ} (hm : 2 ≤ m)
    (F : Finset G) (hB1 : 1 ≤ F.card) (hBmax : F.card ≤ B_max)
    (hrel : F.card * n ≤ T_rel * (signedSumset F m).card)
    (hcert : W₀ * (2 * B_max + m).descFactorial m < m.factorial * B_max * n) :
    W₀ < T_rel := by
  have hcov : (signedSumset F m).card ≤ Nat.choose (2 * F.card + m) m := card_signedSumset_le F m
  have hmono : B_max * Nat.choose (2 * F.card + m) m ≤ F.card * Nat.choose (2 * B_max + m) m :=
    choose_two_mul_add_div_mono hB1 hBmax hm
  have hstep : F.card * (B_max * n) ≤ F.card * (T_rel * Nat.choose (2 * B_max + m) m) := by
    calc F.card * (B_max * n)
        = B_max * (F.card * n) := by ring
      _ ≤ B_max * (T_rel * (signedSumset F m).card) := Nat.mul_le_mul_left B_max hrel
      _ ≤ B_max * (T_rel * Nat.choose (2 * F.card + m) m) :=
          Nat.mul_le_mul_left B_max (Nat.mul_le_mul_left T_rel hcov)
      _ = T_rel * (B_max * Nat.choose (2 * F.card + m) m) := by ring
      _ ≤ T_rel * (F.card * Nat.choose (2 * B_max + m) m) := Nat.mul_le_mul_left T_rel hmono
      _ = F.card * (T_rel * Nat.choose (2 * B_max + m) m) := by ring
  have hB_pos : 0 < F.card := lt_of_lt_of_le (by decide : 0 < 1) hB1
  have hrel_max : B_max * n ≤ T_rel * Nat.choose (2 * B_max + m) m :=
    Nat.le_of_mul_le_mul_left hstep hB_pos
  have hrel_df : m.factorial * B_max * n ≤ T_rel * (2 * B_max + m).descFactorial m := by
    calc m.factorial * B_max * n
        = m.factorial * (B_max * n) := by ring
      _ ≤ m.factorial * (T_rel * Nat.choose (2 * B_max + m) m) :=
          Nat.mul_le_mul_left m.factorial hrel_max
      _ = T_rel * (m.factorial * Nat.choose (2 * B_max + m) m) := by ring
      _ = T_rel * (2 * B_max + m).descFactorial m := by
          rw [← Nat.descFactorial_eq_factorial_mul_choose]
  have hlt_mul : W₀ * (2 * B_max + m).descFactorial m < T_rel * (2 * B_max + m).descFactorial m :=
    lt_of_lt_of_le hcert hrel_df
  by_contra hle
  push Not at hle
  have := Nat.mul_le_mul_right ((2 * B_max + m).descFactorial m) hle
  omega

/-- **Unconditional Free-Genie `m`-Summand Factor-Base Index-Calculus Tradeoff Squeeze (General `ω`):**
For ANY finite abelian group `G`, ANY order `n`, ANY summand count `m ≥ 2`, ANY linear-algebra
exponent `ω ≥ 1`, and ANY nonempty factor base `F : Finset G` (no cap on `F.card`!):
if `F.card * n ≤ T_rel * (signedSumset F m).card` (free splitting genie!) and `F.card ^ ω ≤ T_la`,
then for ANY threshold `B₀ ≥ 1` and target `W₀` satisfying:
1. `W₀ < B₀ ^ ω`, and
2. `W₀ * (2 * B₀ + m).descFactorial m < m! * B₀ * n`,
the total work MUST satisfy **`W₀ < max T_rel T_la`**! -/
theorem indexCalculus_freeGenie_tradeoff
    {G : Type*} [AddCommGroup G] [DecidableEq G]
    {n m ω B₀ W₀ T_rel T_la : ℕ} (hm : 2 ≤ m)
    (F : Finset G) (hB1 : 1 ≤ F.card)
    (hrel : F.card * n ≤ T_rel * (signedSumset F m).card)
    (hla : F.card ^ ω ≤ T_la)
    (hcert_la : W₀ < B₀ ^ ω)
    (hcert_rel : W₀ * (2 * B₀ + m).descFactorial m < m.factorial * B₀ * n) :
    W₀ < max T_rel T_la := by
  by_cases hbig : B₀ ≤ F.card
  · have hpow : B₀ ^ ω ≤ F.card ^ ω := Nat.pow_le_pow_left hbig ω
    exact lt_of_lt_of_le (lt_of_lt_of_le hcert_la (le_trans hpow hla)) (le_max_right _ _)
  · push Not at hbig
    have hrel_lt : W₀ < T_rel :=
      indexCalculus_memoryCapped_rel_floor hm F hB1 (le_of_lt hbig) hrel hcert_rel
    exact lt_of_lt_of_le hrel_lt (le_max_left _ _)

/-- **Wiedemann (`ω = 2`) Specialization of the Unconditional Free-Genie Index-Calculus Squeeze.** -/
theorem indexCalculus_wiedemann_floor
    {G : Type*} [AddCommGroup G] [DecidableEq G]
    {n m B₀ W₀ T_rel T_la : ℕ} (hm : 2 ≤ m)
    (F : Finset G) (hB1 : 1 ≤ F.card)
    (hrel : F.card * n ≤ T_rel * (signedSumset F m).card)
    (hla : F.card ^ 2 ≤ T_la)
    (hcert_la : W₀ < B₀ ^ 2)
    (hcert_rel : W₀ * (2 * B₀ + m).descFactorial m < m.factorial * B₀ * n) :
    W₀ < max T_rel T_la :=
  indexCalculus_freeGenie_tradeoff (ω := 2) hm F hB1 hrel hla hcert_la hcert_rel

/-! ### 3B. Concrete Kernel-Verified Free-Genie Counting Floors on `secp256k1` & All 5 `secp384k1` Curves -/

/-- **Unconditional Free-Genie Wiedemann Floors on Bitcoin's `secp256k1` (`m = 2, 3, 4, 5, 6`):**
For EVERY finite abelian group `G` and EVERY nonempty factor base `F : Finset G` (of ANY size!),
even with a zero-cost 1-step Semaev splitting genie:
* `m = 2`: `2 ^ 169 < max T_rel T_la`
* `m = 3`: `2 ^ 127 < max T_rel T_la`
* `m = 4`: `2 ^ 102 < max T_rel T_la`
* `m = 5`: `2 ^ 85  < max T_rel T_la`
* `m = 6`: `2 ^ 74  < max T_rel T_la` -/
theorem secp256k1_freeGenie_wiedemann_floors
    {G : Type*} [AddCommGroup G] [DecidableEq G]
    (F : Finset G) (hB1 : 1 ≤ F.card) {T_la : ℕ} (hla : F.card ^ 2 ≤ T_la) :
    (∀ T_rel, F.card * Secp256k1.n ≤ T_rel * (signedSumset F 2).card → 2 ^ 169 < max T_rel T_la) ∧
    (∀ T_rel, F.card * Secp256k1.n ≤ T_rel * (signedSumset F 3).card → 2 ^ 127 < max T_rel T_la) ∧
    (∀ T_rel, F.card * Secp256k1.n ≤ T_rel * (signedSumset F 4).card → 2 ^ 102 < max T_rel T_la) ∧
    (∀ T_rel, F.card * Secp256k1.n ≤ T_rel * (signedSumset F 5).card → 2 ^ 85 < max T_rel T_la) ∧
    (∀ T_rel, F.card * Secp256k1.n ≤ T_rel * (signedSumset F 6).card → 2 ^ 74 < max T_rel T_la) :=
  ⟨fun _ hrel => indexCalculus_wiedemann_floor (B₀ := 3 * 2 ^ 83) (by decide) F hB1 hrel hla
      (by decide) (by decide),
   fun _ hrel => indexCalculus_wiedemann_floor (B₀ := 3 * 2 ^ 62) (by decide) F hB1 hrel hla
      (by decide) (by decide),
   fun _ hrel => indexCalculus_wiedemann_floor (B₀ := 2 ^ 51 + 1) (by decide) F hB1 hrel hla
      (by decide) (by decide),
   fun _ hrel => indexCalculus_wiedemann_floor (B₀ := 3 * 2 ^ 41) (by decide) F hB1 hrel hla
      (by decide) (by decide),
   fun _ hrel => indexCalculus_wiedemann_floor (B₀ := 2 ^ 37 + 1) (by decide) F hB1 hrel hla
      (by decide) (by decide)⟩

/-- **Direct Instantiation on Bitcoin's Actual Group `Secp256k1.Subgroup` (`Fintype.card = Secp256k1.n`):**
Wired directly into `Secp256k1.card_subgroup`. -/
theorem secp256k1_subgroup_freeGenie_floors
    (F : Finset Secp256k1.Subgroup) (hB1 : 1 ≤ F.card) {T_la : ℕ} (hla : F.card ^ 2 ≤ T_la) :
    (∀ T_rel, F.card * Fintype.card Secp256k1.Subgroup ≤ T_rel * (signedSumset F 3).card →
      2 ^ 127 < max T_rel T_la) ∧
    (∀ T_rel, F.card * Fintype.card Secp256k1.Subgroup ≤ T_rel * (signedSumset F 4).card →
      2 ^ 102 < max T_rel T_la) ∧
    (∀ T_rel, F.card * Fintype.card Secp256k1.Subgroup ≤ T_rel * (signedSumset F 5).card →
      2 ^ 85 < max T_rel T_la) := by
  rw [Secp256k1.card_subgroup]
  have h := secp256k1_freeGenie_wiedemann_floors F hB1 hla
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- **Memory-Capped (`B ≤ 2^43`) LA-Free Relation Floors on Bitcoin's `secp256k1`:**
Even if BOTH linear algebra AND Semaev splitting were 100% free, any factor base of size
`1 ≤ F.card ≤ 2 ^ 43` requires strictly more than `2^211` (`m=2`), `2^169` (`m=3`), `2^127` (`m=4`),
and **`2^85` (`m=5`)** random target tests! -/
theorem secp256k1_memoryCapped_2pow43_floors
    {G : Type*} [AddCommGroup G] [DecidableEq G]
    (F : Finset G) (hB1 : 1 ≤ F.card) (hBcap : F.card ≤ 2 ^ 43) :
    (∀ T_rel, F.card * Secp256k1.n ≤ T_rel * (signedSumset F 2).card → 2 ^ 211 < T_rel) ∧
    (∀ T_rel, F.card * Secp256k1.n ≤ T_rel * (signedSumset F 3).card → 2 ^ 169 < T_rel) ∧
    (∀ T_rel, F.card * Secp256k1.n ≤ T_rel * (signedSumset F 4).card → 2 ^ 127 < T_rel) ∧
    (∀ T_rel, F.card * Secp256k1.n ≤ T_rel * (signedSumset F 5).card → 2 ^ 85 < T_rel) :=
  ⟨fun _ hrel => indexCalculus_memoryCapped_rel_floor (by decide) F hB1 hBcap hrel (by decide),
   fun _ hrel => indexCalculus_memoryCapped_rel_floor (by decide) F hB1 hBcap hrel (by decide),
   fun _ hrel => indexCalculus_memoryCapped_rel_floor (by decide) F hB1 hBcap hrel (by decide),
   fun _ hrel => indexCalculus_memoryCapped_rel_floor (by decide) F hB1 hBcap hrel (by decide)⟩

/-- **Idealized Linear-Time Linear-Algebra (`ω = 1`) Floors on Bitcoin's `secp256k1`:**
Even if linear algebra took only `T_la ≥ B` (linear time!) AND Semaev splitting were free:
`m = 2 ⇒ > 2^127`, `m = 3 ⇒ > 2^85`, `m = 4 ⇒ > 2^64`, `m = 5 ⇒ > 2^51`. -/
theorem secp256k1_freeGenie_linearLA_floors
    {G : Type*} [AddCommGroup G] [DecidableEq G]
    (F : Finset G) (hB1 : 1 ≤ F.card) {T_la : ℕ} (hla : F.card ≤ T_la) :
    (∀ T_rel, F.card * Secp256k1.n ≤ T_rel * (signedSumset F 2).card → 2 ^ 127 < max T_rel T_la) ∧
    (∀ T_rel, F.card * Secp256k1.n ≤ T_rel * (signedSumset F 3).card → 2 ^ 85 < max T_rel T_la) ∧
    (∀ T_rel, F.card * Secp256k1.n ≤ T_rel * (signedSumset F 4).card → 2 ^ 64 < max T_rel T_la) ∧
    (∀ T_rel, F.card * Secp256k1.n ≤ T_rel * (signedSumset F 5).card → 2 ^ 51 < max T_rel T_la) := by
  have hla1 : F.card ^ 1 ≤ T_la := by simpa using hla
  exact ⟨fun _ hrel => indexCalculus_freeGenie_tradeoff (ω := 1) (B₀ := 2 ^ 127 + 1) (by decide)
      F hB1 hrel hla1 (by decide) (by decide),
    fun _ hrel => indexCalculus_freeGenie_tradeoff (ω := 1) (B₀ := 2 ^ 85 + 1) (by decide)
      F hB1 hrel hla1 (by decide) (by decide),
    fun _ hrel => indexCalculus_freeGenie_tradeoff (ω := 1) (B₀ := 2 ^ 64 + 1) (by decide)
      F hB1 hrel hla1 (by decide) (by decide),
    fun _ hrel => indexCalculus_freeGenie_tradeoff (ω := 1) (B₀ := 2 ^ 51 + 1) (by decide)
      F hB1 hrel hla1 (by decide) (by decide)⟩

/-- Helper certifying universal `m = 2..6` Free-Genie Wiedemann floors for ANY group order
`n ≥ 2 ^ 384 - 2 ^ 194` (covering ALL FIVE `secp384k1` candidates at once!). -/
private theorem secp384k1_threshold_wiedemann_floors
    {G : Type*} [AddCommGroup G] [DecidableEq G]
    {n : ℕ} (hn : 2 ^ 384 - 2 ^ 194 ≤ n)
    (F : Finset G) (hB1 : 1 ≤ F.card) {T_la : ℕ} (hla : F.card ^ 2 ≤ T_la) :
    (∀ T_rel, F.card * n ≤ T_rel * (signedSumset F 2).card → 2 ^ 255 < max T_rel T_la) ∧
    (∀ T_rel, F.card * n ≤ T_rel * (signedSumset F 3).card → 2 ^ 191 < max T_rel T_la) ∧
    (∀ T_rel, F.card * n ≤ T_rel * (signedSumset F 4).card → 2 ^ 153 < max T_rel T_la) ∧
    (∀ T_rel, F.card * n ≤ T_rel * (signedSumset F 5).card → 2 ^ 128 < max T_rel T_la) ∧
    (∀ T_rel, F.card * n ≤ T_rel * (signedSumset F 6).card → 2 ^ 110 < max T_rel T_la) := by
  have hlift : ∀ {m B₀ W₀ : ℕ},
      W₀ * (2 * B₀ + m).descFactorial m < m.factorial * B₀ * (2 ^ 384 - 2 ^ 194) →
      W₀ * (2 * B₀ + m).descFactorial m < m.factorial * B₀ * n := fun h =>
    lt_of_lt_of_le h (Nat.mul_le_mul_left _ hn)
  exact ⟨fun _ hrel => indexCalculus_wiedemann_floor (B₀ := 3 * 2 ^ 126) (by decide) F hB1 hrel hla
      (by decide) (hlift (by decide)),
    fun _ hrel => indexCalculus_wiedemann_floor (B₀ := 3 * 2 ^ 94) (by decide) F hB1 hrel hla
      (by decide) (hlift (by decide)),
    fun _ hrel => indexCalculus_wiedemann_floor (B₀ := 3 * 2 ^ 75) (by decide) F hB1 hrel hla
      (by decide) (hlift (by decide)),
    fun _ hrel => indexCalculus_wiedemann_floor (B₀ := 2 ^ 64 + 1) (by decide) F hB1 hrel hla
      (by decide) (hlift (by decide)),
    fun _ hrel => indexCalculus_wiedemann_floor (B₀ := 2 ^ 55 + 1) (by decide) F hB1 hrel hla
      (by decide) (hlift (by decide))⟩

/-- **Unconditional Free-Genie Wiedemann Floors Across ALL FIVE `secp384k1` Candidates:**
For EVERY `c ∈ allSecp384k1Candidates`, EVERY finite abelian group `G`, and EVERY nonempty factor
base `F : Finset G`, even with a zero-cost 1-step splitting genie:
* `m = 2`: `2 ^ 255 < max T_rel T_la`
* `m = 3`: `2 ^ 191 < max T_rel T_la`
* `m = 4`: `2 ^ 153 < max T_rel T_la`
* `m = 5`: **`2 ^ 128 < max T_rel T_la`** (exceeds 128-bit security even with a free `S_5` genie!)
* `m = 6`: `2 ^ 110 < max T_rel T_la` -/
theorem all_five_secp384k1_freeGenie_wiedemann_floors
    (c : J0CurveParams) (hc : c ∈ allSecp384k1Candidates)
    {G : Type*} [AddCommGroup G] [DecidableEq G]
    (F : Finset G) (hB1 : 1 ≤ F.card) {T_la : ℕ} (hla : F.card ^ 2 ≤ T_la) :
    (∀ T_rel, F.card * c.n ≤ T_rel * (signedSumset F 2).card → 2 ^ 255 < max T_rel T_la) ∧
    (∀ T_rel, F.card * c.n ≤ T_rel * (signedSumset F 3).card → 2 ^ 191 < max T_rel T_la) ∧
    (∀ T_rel, F.card * c.n ≤ T_rel * (signedSumset F 4).card → 2 ^ 153 < max T_rel T_la) ∧
    (∀ T_rel, F.card * c.n ≤ T_rel * (signedSumset F 5).card → 2 ^ 128 < max T_rel T_la) ∧
    (∀ T_rel, F.card * c.n ≤ T_rel * (signedSumset F 6).card → 2 ^ 110 < max T_rel T_la) := by
  have hn : 2 ^ 384 - 2 ^ 194 ≤ c.n := by
    simp only [allSecp384k1Candidates, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide
  exact secp384k1_threshold_wiedemann_floors hn F hB1 hla

/-! ## Section 4: Shield #7 (`SemaevIndexCalculusShield`) & 7-Shield Fortress Integration -/

/-- **Border Shield #7 — Semaev Summation-Polynomial & Factor-Base Index-Calculus Shield:**
Certifies for a `ShortWeierstrassCurveSpec` `C`:
1. Odd prime field (`5 ≤ C.p`, `Nat.Prime C.p`), giving exact `S_3` geometric iff characterization
   on `C.toWeierstrass.toAffine.Point` and exact `S_3` degree `(2, 4)` + recursive `S_m`
   `2^{m-2}` degree-doubling bounds, AND
2. Unconditional `m = 3, 4, 5` Free-Genie Wiedemann factor-base index-calculus thresholds
   `(floor3, floor4, floor5)`. -/
structure SemaevIndexCalculusShield (C : ShortWeierstrassCurveSpec)
    (floor3 floor4 floor5 : ℕ) where
  p_prime : Nat.Prime C.p
  p_ge_5 : 5 ≤ C.p
  B3 : ℕ
  B4 : ℕ
  B5 : ℕ
  la3 : 2 ^ floor3 < B3 ^ 2
  rel3 : 2 ^ floor3 * (2 * B3 + 3).descFactorial 3 < (Nat.factorial 3) * B3 * C.n
  la4 : 2 ^ floor4 < B4 ^ 2
  rel4 : 2 ^ floor4 * (2 * B4 + 4).descFactorial 4 < (Nat.factorial 4) * B4 * C.n
  la5 : 2 ^ floor5 < B5 ^ 2
  rel5 : 2 ^ floor5 * (2 * B5 + 5).descFactorial 5 < (Nat.factorial 5) * B5 * C.n

/-- **Master Extraction Theorem for Shield #7 (`SemaevIndexCalculusShield.master`):**
Derives simultaneously from any `SemaevIndexCalculusShield C floor3 floor4 floor5`:
1. Exact `S_3` geometric iff characterization on `C.toWeierstrass.toAffine.Point`,
2. Exact `S_3` degree profile (`degreeOf i = 2`, `totalDegree = 4`),
3. Recursive `S_m` degree-doubling (`degreeOf i ≤ 2^{m-2}`) and Bézout total-degree
   (`totalDegree ≤ (m - 1) * 2^{m-2}`) bounds for ALL `m ≥ 2`, AND
4. Unconditional `m = 3, 4, 5` Free-Genie Wiedemann index-calculus floors (`> 2^floor3`,
   `> 2^floor4`, `> 2^floor5`) across EVERY finite abelian group `G` and EVERY nonempty factor base! -/
theorem SemaevIndexCalculusShield.master
    {C : ShortWeierstrassCurveSpec} {floor3 floor4 floor5 : ℕ}
    (s7 : SemaevIndexCalculusShield C floor3 floor4 floor5)
    [Fact C.p.Prime] :
    -- 1. Exact S_3 geometric iff on C.toWeierstrass.toAffine.Point
    (∀ (x₁ y₁ x₂ y₂ x₃ y₃ : ZMod C.p)
      (h₁ : C.toWeierstrass.toAffine.Nonsingular x₁ y₁)
      (h₂ : C.toWeierstrass.toAffine.Nonsingular x₂ y₂)
      (h₃ : C.toWeierstrass.toAffine.Nonsingular x₃ y₃),
      semaev3 (C.a : ZMod C.p) (C.b : ZMod C.p) x₁ x₂ x₃ = 0 ↔
        WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ + WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ +
          WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ = 0 ∨
        WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ + WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ -
          WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ = 0 ∨
        WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ - WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ +
          WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ = 0 ∨
        WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ - WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ -
          WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ = 0) ∧
    -- 2. Exact S_3 degree profile over ZMod C.p
    ((∀ i : Fin 3, (semaev3MvPoly (C.a : ZMod C.p) (C.b : ZMod C.p)).degreeOf i = 2) ∧
      (semaev3MvPoly (C.a : ZMod C.p) (C.b : ZMod C.p)).totalDegree = 4) ∧
    -- 3. Recursive S_m exponential degree-doubling & Bézout total-degree bounds for all m ≥ 2
    (∀ (m : ℕ), 2 ≤ m →
      (∀ i : Fin m, (semaevPoly (C.a : ZMod C.p) (C.b : ZMod C.p) m).degreeOf i ≤ semaevVarDeg m) ∧
      (semaevPoly (C.a : ZMod C.p) (C.b : ZMod C.p) m).totalDegree ≤ semaevTotalDeg m) ∧
    -- 4. Unconditional m = 3, 4, 5 Free-Genie Wiedemann index-calculus counting floors
    (∀ (G : Type) [AddCommGroup G] [DecidableEq G] (F : Finset G),
      1 ≤ F.card → ∀ (T_la : ℕ), F.card ^ 2 ≤ T_la →
        (∀ T_rel, F.card * C.n ≤ T_rel * (signedSumset F 3).card → 2 ^ floor3 < max T_rel T_la) ∧
        (∀ T_rel, F.card * C.n ≤ T_rel * (signedSumset F 4).card → 2 ^ floor4 < max T_rel T_la) ∧
        (∀ T_rel, F.card * C.n ≤ T_rel * (signedSumset F 5).card → 2 ^ floor5 < max T_rel T_la)) := by
  have h2 : (2 : ZMod C.p) ≠ 0 := two_ne_zero_zmod_prime_ge_five s7.p_ge_5
  refine ⟨fun x₁ y₁ x₂ y₂ x₃ y₃ h₁ h₂ h₃ =>
      semaev3_eq_zero_iff_signed_sum_zero (W := C.toWeierstrass.toAffine) rfl rfl rfl rfl rfl h2,
    ⟨semaev3MvPoly_degreeOf_eq_two _ _, semaev3MvPoly_totalDegree_eq_four _ _⟩,
    fun m hm => ⟨semaevPoly_degreeOf_le _ _ m hm, semaevPoly_totalDegree_le _ _ m hm⟩,
    fun G _ _ F hB1 T_la hla =>
      ⟨fun _ hrel => indexCalculus_wiedemann_floor (B₀ := s7.B3) (by decide) F hB1 hrel hla
          s7.la3 s7.rel3,
       fun _ hrel => indexCalculus_wiedemann_floor (B₀ := s7.B4) (by decide) F hB1 hrel hla
          s7.la4 s7.rel4,
       fun _ hrel => indexCalculus_wiedemann_floor (B₀ := s7.B5) (by decide) F hB1 hrel hla
          s7.la5 s7.rel5⟩⟩

/-- **Unified 7-Shield Fortress Bundle (`SevenShieldFortress`):**
Combines all 6 algebraic/generic shields of `NoAlgebraicShortcut` (Smart `p`-adic, Pohlig–Hellman,
MOV/Frey–Rück, Cheon `n - 1`, Quadratic Twist, GLV/negation symmetry + `VCVio` GGM) with
**Border Shield #7 (`SemaevIndexCalculusShield`)**! -/
structure SevenShieldFortress (C : ShortWeierstrassCurveSpec)
    (movBound cheonFloorBits twistFloorBits ggmFloorBits floor3 floor4 floor5 : ℕ) where
  sixShields : NoAlgebraicShortcut C movBound cheonFloorBits twistFloorBits ggmFloorBits
  shield7 : SemaevIndexCalculusShield C floor3 floor4 floor5

/-- **Parameterized 7-Shield Master Theorem (`sevenShieldFortress_master`):**
For ANY short Weierstrass curve `C` equipped with `cert : SevenShieldFortress C ...`, simultaneously
derives all 6 shields of `noAlgebraicShortcut_master` (including `VCVio` Shoup–Maurer GGM) together
with Shield #7 (`S_3` geometric iff, exact `S_3` degree `(2, 4)`, recursive `S_m` degree doubling,
and unconditional `m = 3, 4, 5` Free-Genie Wiedemann counting floors)! -/
theorem sevenShieldFortress_master
    {C : ShortWeierstrassCurveSpec}
    {movBound cheonFloorBits twistFloorBits ggmFloorBits floor3 floor4 floor5 : ℕ}
    (cert : SevenShieldFortress C movBound cheonFloorBits twistFloorBits ggmFloorBits
      floor3 floor4 floor5)
    [Fact C.p.Prime] [Fact C.n.Prime] [SampleableType (ZMod C.n)] :
    -- Shields #1-#6 core conclusions
    (C.toWeierstrass.Δ ≠ 0 ∧
      movBound < orderOf (C.p : ZMod C.n) ∧
      (∀ d : ℕ, d ∣ (C.n - 1) →
        2 ^ cheonFloorBits < cheonCost C.n d ∧ 2 ^ cheonFloorBits < cheonSDHCost C.n d) ∧
      2 ^ twistFloorBits ≤ Nat.sqrt cert.sixShields.quadTwistPrime ∧
      (∀ (r : ℕ) (E : Type) [AddCommGroup E]
        (ext : AbelianExt (ZMod (C.p ^ r)) E (ZMod C.n)), ext.Splits) ∧
      (∀ (G : Type) [AddCommGroup G] [Module (ZMod C.n) G] [DecidableEq G]
        (g : G), g ≠ 0 →
        ∀ (A : OracleComp (genSpec (ZMod C.n) groupSig) (ZMod C.n)) (q : ℕ),
          IsQueryBoundP A (fun i => isGroupOp i = true) q →
          (1 : ℝ≥0∞) / 2 ≤
            Pr{let b ← dlogExperiment g (DLogAdversary.ofGeneric (F := ZMod C.n) (G := G) A)}[b = true] →
          2 ^ ggmFloorBits < q)) ∧
    -- Shield #7: Semaev S_3 iff, S_3 exact degree, recursive S_m degree doubling, Free-Genie m=3,4,5 floors
    ((∀ (x₁ y₁ x₂ y₂ x₃ y₃ : ZMod C.p)
        (h₁ : C.toWeierstrass.toAffine.Nonsingular x₁ y₁)
        (h₂ : C.toWeierstrass.toAffine.Nonsingular x₂ y₂)
        (h₃ : C.toWeierstrass.toAffine.Nonsingular x₃ y₃),
        semaev3 (C.a : ZMod C.p) (C.b : ZMod C.p) x₁ x₂ x₃ = 0 ↔
          WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ + WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ +
            WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ = 0 ∨
          WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ + WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ -
            WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ = 0 ∨
          WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ - WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ +
            WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ = 0 ∨
          WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ - WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ -
            WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ = 0) ∧
      ((∀ i : Fin 3, (semaev3MvPoly (C.a : ZMod C.p) (C.b : ZMod C.p)).degreeOf i = 2) ∧
        (semaev3MvPoly (C.a : ZMod C.p) (C.b : ZMod C.p)).totalDegree = 4) ∧
      (∀ (m : ℕ), 2 ≤ m →
        (∀ i : Fin m, (semaevPoly (C.a : ZMod C.p) (C.b : ZMod C.p) m).degreeOf i ≤ semaevVarDeg m) ∧
        (semaevPoly (C.a : ZMod C.p) (C.b : ZMod C.p) m).totalDegree ≤ semaevTotalDeg m) ∧
      (∀ (G : Type) [AddCommGroup G] [DecidableEq G] (F : Finset G),
        1 ≤ F.card → ∀ (T_la : ℕ), F.card ^ 2 ≤ T_la →
          (∀ T_rel, F.card * C.n ≤ T_rel * (signedSumset F 3).card → 2 ^ floor3 < max T_rel T_la) ∧
          (∀ T_rel, F.card * C.n ≤ T_rel * (signedSumset F 4).card → 2 ^ floor4 < max T_rel T_la) ∧
          (∀ T_rel, F.card * C.n ≤ T_rel * (signedSumset F 5).card → 2 ^ floor5 < max T_rel T_la))) := by
  have h6 := noAlgebraicShortcut_master cert.sixShields
  exact ⟨⟨h6.1, h6.2.2.2.1.1, h6.2.2.2.2.1.1, h6.2.2.2.2.1.2,
      fun r E _ ext => (h6.2.1 r E ext).1, h6.2.2.2.2.2⟩,
    cert.shield7.master⟩

/-- **Unconditional Shield #7 Certificate for Bitcoin's `secp256k1` (`m = 3, 4, 5` floors:
`> 2^127`, `> 2^102`, `> 2^85`).** -/
def secp256k1_semaev_shield : SemaevIndexCalculusShield specSecp256k1 127 102 85 where
  p_prime := Secp256k1.p_prime
  p_ge_5 := by decide
  B3 := 3 * 2 ^ 62
  B4 := 2 ^ 51 + 1
  B5 := 3 * 2 ^ 41
  la3 := by decide
  rel3 := by decide
  la4 := by decide
  rel4 := by decide
  la5 := by decide
  rel5 := by decide

/-- **Shield #7 Certificate for `Roasbeef/secp384k1 Twist-Optimal b = 11` (`m = 3, 4, 5` floors:
`> 2^191`, `> 2^153`, `> 2^128` — keeping even `m = 5` strictly above `2^128`!).** -/
def roasbeefTwistOptB11_semaev_shield
    (hp : Nat.Prime specRoasbeefTwistOptB11.p) :
    SemaevIndexCalculusShield specRoasbeefTwistOptB11 191 153 128 where
  p_prime := hp
  p_ge_5 := by decide
  B3 := 3 * 2 ^ 94
  B4 := 3 * 2 ^ 75
  B5 := 2 ^ 64 + 1
  la3 := by decide
  rel3 := by decide
  la4 := by decide
  rel4 := by decide
  la5 := by decide
  rel5 := by decide

/-- Unified 7-Shield Fortress instance for Bitcoin's `secp256k1`. -/
def secp256k1_sevenShieldFortress_cert (hqTw : Nat.Prime qTwSecp256k1) :
    SevenShieldFortress specSecp256k1 100 64 109 127 127 102 85 where
  sixShields := secp256k1_noAlgebraicShortcut hqTw
  shield7 := secp256k1_semaev_shield

/-- Unified 7-Shield Fortress instance for `Roasbeef/secp384k1 Twist-Optimal b = 11`. -/
def roasbeefTwistOptB11_sevenShieldFortress_cert
    (hp : Nat.Prime specRoasbeefTwistOptB11.p)
    (hn : Nat.Prime specRoasbeefTwistOptB11.n)
    (hq373 : Nat.Prime q373_twistOpt)
    (hqTw : Nat.Prime qTwRoasbeefTwistOpt) :
    SevenShieldFortress specRoasbeefTwistOptB11 100 186 191 191 191 153 128 where
  sixShields := roasbeefTwistOptB11_noAlgebraicShortcut hp hn hq373 hqTw
  shield7 := roasbeefTwistOptB11_semaev_shield hp

/-- **Bitcoin `secp256k1` 7-Shield Fortress Master Theorem (`secp256k1_seven_shield_fortress`):**
Composes `NoAlgebraicShortcutFloor.secp256k1_master_verified` (Shields #1–#6) with **Border Shield #7**
(exact `S_3` iff characterization on `specSecp256k1`, exact `S_3` degree `(2, 4)`, recursive `S_m`
`2^{m-2}` degree doubling, Macaulay `S_5` matrix explosion `> 2^141`, and unconditional Free-Genie
Wiedemann counting floors `> 2^127` for `m=3`, `> 2^102` for `m=4`, `> 2^85` for `m=5`)! -/
theorem secp256k1_seven_shield_fortress (hqTw : Nat.Prime qTwSecp256k1) :
    haveI : Fact specSecp256k1.p.Prime := ⟨Secp256k1.p_prime⟩
    -- Shields #1-#6 (from NoAlgebraicShortcutFloor.secp256k1_master_verified)
    (specSecp256k1.toWeierstrass.Δ ≠ 0 ∧
      100 < orderOf (specSecp256k1.p : ZMod specSecp256k1.n) ∧
      (∀ d : ℕ, d ∣ (specSecp256k1.n - 1) → 2 ^ 64 < cheonCost specSecp256k1.n d) ∧
      2 ^ 109 ≤ Nat.sqrt qTwSecp256k1 ∧
      (∀ (r : ℕ) (E : Type) [AddCommGroup E]
        (ext : AbelianExt (ZMod (specSecp256k1.p ^ r)) E (ZMod specSecp256k1.n)),
        ext.Splits)) ∧
    -- Shield #7: Semaev S_3 iff, S_m degree doubling, Macaulay S_5 explosion, Free-Genie m=3,4,5 floors
    ((∀ (x₁ y₁ x₂ y₂ x₃ y₃ : ZMod specSecp256k1.p)
        (h₁ : specSecp256k1.toWeierstrass.toAffine.Nonsingular x₁ y₁)
        (h₂ : specSecp256k1.toWeierstrass.toAffine.Nonsingular x₂ y₂)
        (h₃ : specSecp256k1.toWeierstrass.toAffine.Nonsingular x₃ y₃),
        semaev3 (specSecp256k1.a : ZMod specSecp256k1.p) (specSecp256k1.b : ZMod specSecp256k1.p)
          x₁ x₂ x₃ = 0 ↔
          WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ + WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ +
            WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ = 0 ∨
          WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ + WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ -
            WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ = 0 ∨
          WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ - WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ +
            WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ = 0 ∨
          WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ - WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ -
            WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ = 0) ∧
      (∀ (m : ℕ), 2 ≤ m →
        (∀ i : Fin m, (semaevPoly (specSecp256k1.a : ZMod specSecp256k1.p)
          (specSecp256k1.b : ZMod specSecp256k1.p) m).degreeOf i ≤ semaevVarDeg m) ∧
        (semaevPoly (specSecp256k1.a : ZMod specSecp256k1.p)
          (specSecp256k1.b : ZMod specSecp256k1.p) m).totalDegree ≤ semaevTotalDeg m) ∧
      2 ^ 141 < macaulayCols 256 (semaevTotalDeg 5) ∧
      (∀ (G : Type) [AddCommGroup G] [DecidableEq G] (F : Finset G),
        1 ≤ F.card → ∀ (T_la : ℕ), F.card ^ 2 ≤ T_la →
          (∀ T_rel, F.card * specSecp256k1.n ≤ T_rel * (signedSumset F 3).card → 2 ^ 127 < max T_rel T_la) ∧
          (∀ T_rel, F.card * specSecp256k1.n ≤ T_rel * (signedSumset F 4).card → 2 ^ 102 < max T_rel T_la) ∧
          (∀ T_rel, F.card * specSecp256k1.n ≤ T_rel * (signedSumset F 5).card → 2 ^ 85 < max T_rel T_la))) := by
  have : Fact specSecp256k1.p.Prime := ⟨Secp256k1.p_prime⟩
  have h7 := secp256k1_semaev_shield.master
  exact ⟨secp256k1_master_verified hqTw,
    ⟨h7.1, h7.2.2.1, macaulayCols_semaev_explosion.2.1.2.2, h7.2.2.2⟩⟩

/-- **`Roasbeef/secp384k1 Twist-Optimal b = 11` 7-Shield Fortress Master Theorem
(`roasbeefTwistOptB11_seven_shield_fortress`):**
Composes `NoAlgebraicShortcutFloor.roasbeefTwistOptB11_master_verified` (Shields #1–#6 + `VCVio`
`2^191` GGM) with **Border Shield #7** (exact `S_3` iff, `S_m` degree doubling, Macaulay `S_5`
explosion `> 2^141`, and unconditional Free-Genie Wiedemann counting floors `> 2^191` for `m=3`,
`> 2^153` for `m=4`, and **`> 2^128` for `m=5`**)! -/
theorem roasbeefTwistOptB11_seven_shield_fortress
    (hp : Nat.Prime specRoasbeefTwistOptB11.p)
    (hn : Nat.Prime specRoasbeefTwistOptB11.n)
    (hq373 : Nat.Prime q373_twistOpt)
    (hqTw : Nat.Prime qTwRoasbeefTwistOpt) :
    haveI : Fact specRoasbeefTwistOptB11.p.Prime := ⟨hp⟩
    haveI : Fact specRoasbeefTwistOptB11.n.Prime := ⟨hn⟩
    -- Shields #1-#6 + VCVio 2^191 GGM (from NoAlgebraicShortcutFloor.roasbeefTwistOptB11_master_verified)
    (specRoasbeefTwistOptB11.toWeierstrass.Δ ≠ 0 ∧
      100 < orderOf (specRoasbeefTwistOptB11.p : ZMod specRoasbeefTwistOptB11.n) ∧
      (∀ d : ℕ, d ∣ (specRoasbeefTwistOptB11.n - 1) →
        2 ^ 186 < cheonCost specRoasbeefTwistOptB11.n d ∧
        2 ^ 186 < cheonSDHCost specRoasbeefTwistOptB11.n d) ∧
      2 ^ 191 ≤ Nat.sqrt qTwRoasbeefTwistOpt ∧
      (∀ (r : ℕ) (E : Type) [AddCommGroup E]
        (ext : AbelianExt (ZMod (specRoasbeefTwistOptB11.p ^ r)) E (ZMod specRoasbeefTwistOptB11.n)),
        ext.Splits) ∧
      (∀ (G : Type) [AddCommGroup G] [Module (ZMod specRoasbeefTwistOptB11.n) G] [DecidableEq G]
        (g : G), g ≠ 0 →
        ∀ (A : OracleComp (genSpec (ZMod specRoasbeefTwistOptB11.n) groupSig) (ZMod specRoasbeefTwistOptB11.n))
          (q : ℕ), IsQueryBoundP A (fun i => isGroupOp i = true) q →
          (1 : ℝ≥0∞) / 2 ≤
            Pr{let b ← dlogExperiment g (DLogAdversary.ofGeneric (F := ZMod specRoasbeefTwistOptB11.n) (G := G) A)}[b = true] →
          2 ^ 191 < q)) ∧
    -- Shield #7: Semaev S_3 iff, S_m degree doubling, Macaulay S_5 explosion, Free-Genie m=3,4,5 floors
    ((∀ (x₁ y₁ x₂ y₂ x₃ y₃ : ZMod specRoasbeefTwistOptB11.p)
        (h₁ : specRoasbeefTwistOptB11.toWeierstrass.toAffine.Nonsingular x₁ y₁)
        (h₂ : specRoasbeefTwistOptB11.toWeierstrass.toAffine.Nonsingular x₂ y₂)
        (h₃ : specRoasbeefTwistOptB11.toWeierstrass.toAffine.Nonsingular x₃ y₃),
        semaev3 (specRoasbeefTwistOptB11.a : ZMod specRoasbeefTwistOptB11.p)
          (specRoasbeefTwistOptB11.b : ZMod specRoasbeefTwistOptB11.p) x₁ x₂ x₃ = 0 ↔
          WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ + WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ +
            WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ = 0 ∨
          WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ + WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ -
            WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ = 0 ∨
          WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ - WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ +
            WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ = 0 ∨
          WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ - WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ -
            WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ = 0) ∧
      (∀ (m : ℕ), 2 ≤ m →
        (∀ i : Fin m, (semaevPoly (specRoasbeefTwistOptB11.a : ZMod specRoasbeefTwistOptB11.p)
          (specRoasbeefTwistOptB11.b : ZMod specRoasbeefTwistOptB11.p) m).degreeOf i ≤ semaevVarDeg m) ∧
        (semaevPoly (specRoasbeefTwistOptB11.a : ZMod specRoasbeefTwistOptB11.p)
          (specRoasbeefTwistOptB11.b : ZMod specRoasbeefTwistOptB11.p) m).totalDegree ≤ semaevTotalDeg m) ∧
      2 ^ 141 < macaulayCols 256 (semaevTotalDeg 5) ∧
      (∀ (G : Type) [AddCommGroup G] [DecidableEq G] (F : Finset G),
        1 ≤ F.card → ∀ (T_la : ℕ), F.card ^ 2 ≤ T_la →
          (∀ T_rel, F.card * specRoasbeefTwistOptB11.n ≤ T_rel * (signedSumset F 3).card →
            2 ^ 191 < max T_rel T_la) ∧
          (∀ T_rel, F.card * specRoasbeefTwistOptB11.n ≤ T_rel * (signedSumset F 4).card →
            2 ^ 153 < max T_rel T_la) ∧
          (∀ T_rel, F.card * specRoasbeefTwistOptB11.n ≤ T_rel * (signedSumset F 5).card →
            2 ^ 128 < max T_rel T_la))) := by
  have : Fact specRoasbeefTwistOptB11.p.Prime := ⟨hp⟩
  have h7 := (roasbeefTwistOptB11_semaev_shield hp).master
  exact ⟨roasbeefTwistOptB11_master_verified hp hn hq373 hqTw,
    ⟨h7.1, h7.2.2.1, macaulayCols_semaev_explosion.2.1.2.2, h7.2.2.2⟩⟩

end RhoFloor.SemaevIndexCalculusFloor
