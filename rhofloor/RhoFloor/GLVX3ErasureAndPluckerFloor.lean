module

public import RhoFloor.XOnlyAndLsbBridgeFloor
public import RhoFloor.Secp384k1CurveFloor
public import RhoFloor.PTFFloor

/-!
# Wave 33A: GLV + Negation `x³`-Only Arbitrary-Combiner Erasure (`S = ∞`) & Shift-Tuple Pooling Obstruction

This module promotes **Wave 30A Theorem 1A** and the exact shift-tuple pooling counting obstruction
into a self-contained Lean 4 formalization on top of `RhoFloor.XOnlyAndLsbBridgeFloor`,
`RhoFloor.StructuredScissorBridgeFloor`, `RhoFloor.LSBStripAlgebraBridgeFloor`,
`RhoFloor.Secp256k1`, `RhoFloor.PTFFloor`, and `RhoFloor.Secp384k1CurveFloor`:

1. **Section 1 — General `j = 0` GLV Endomorphism & `x³`-Only (`μ₆`-Invariant) Routers:**
   * Defines `IsGLVNegInvariantRouter β route` (invariant under both `y ↦ -y` and `x ↦ β * x`),
     covering every router depending solely on `x ^ 3`.
   * Constructs the general `j = 0` GLV group endomorphism `j0GlvEndo : (j0AffCurve p b).Point →+ _`
     and proves the coordinate identity `(lam * m % n) • G = (β * x, y)` and
     `(lam ^ 2 * m % n) • G = (β ^ 2 * x, y)` for every `1 ≤ m < n`.
   * Proves `glv_orbit_sq_sub_n_sq_not_zeroOnCurve`: for any odd-in-`Y` numerator `N`, even-in-`Y`
     curve-nonzero denominator `D`, and non-anomalous order `(n : ZMod p) ≠ 0`, the bivariate
     polynomial `N ^ 2 - C (n ^ 2) * D ^ 2` CANNOT vanish identically on `y ^ 2 = x ^ 3 + b`
     (by `X`-degree parity: `3 + 2 * deg B_N` is odd while `2 * deg A_D` is even!).

2. **Section 2 — Arbitrary-Combiner `x³`-Only Degree Floors (`S = ∞`, Zero Shared Wires!):**
   * `j0_glv_x3_poly_strip_deg_floor`: for ANY `B` completely independent polynomial formulas of
     degree `≤ D`, **`n - 1 ≤ 6 * B * D`**!
   * `j0_glv_x3_rat_strip_deg_floor`: for ANY `B` completely independent rational formulas of
     degree `≤ D`, **`n - 1 ≤ 36 * B * D`**!
   * **Concrete Bitcoin `secp256k1` Flagship at `B = 2 ^ 160`, `S = ∞`:**
     - Rational strips: **`2 ^ 90 < C.maxDeg ∧ 91 ≤ C.maxDepth`**!
     - Polynomial strips: **`2 ^ 93 < C.maxDeg`** (and **`94 ≤ depth`** for expression circuits)!
   * **Concrete `secp384k1` Flagship across all 5 candidates at `B = 2 ^ 160`, `S = ∞`:**
     - Rational strips: **`2 ^ 218 < C.maxDeg ∧ 219 ≤ C.maxDepth`**!
     - Polynomial strips: **`2 ^ 221 < C.maxDeg`**!

3. **Section 3 — Paul's Anomalous `n = p` Loophole Test:**
   * Proves that on every anomalous `j = 0` curve (`n = p`, including concrete witness
     `(p = n = 61, b = 2, β = 13, λ = 47)`), `(n : ZMod p) ^ 2 = 0` and the 6-point odd-GLV orbit
     sum `H(k)` vanishes identically (`H(k) = 0` and `H(k) ^ 2 = 0` for all `1 ≤ k < p`), confirming
     that `n ≠ p` is genuinely load-bearing.

4. **Section 4 — Exact Shift-Tuple Pooling Counting Obstruction (`n / B ^ (S + 1)`):**
   * Proves the exact double-counting identity over all `(S + 1)`-tuples of shifts (`∑_δ hits(δ) =
     ∑_b M_b ^ (S + 2)`), showing that balanced routers have average shift-tuple pooling hits
     `≤ N / B ^ (S + 1)` (collapsing strictly below `1` as soon as `N < B ^ (S + 1)`, e.g.
     `Secp256k1.n < (2 ^ 160) ^ 2` at `S = 1`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024
set_option maxRecDepth 65536

namespace RhoFloor.GLVX3ErasureAndPluckerFloor

open scoped BigOperators Polynomial
open RhoFloor.AlgebraicBooleanBridgeFloor
open RhoFloor.StructuredScissorBridgeFloor
open RhoFloor.LSBStripAlgebraBridgeFloor
open RhoFloor.XOnlyAndLsbBridgeFloor
open RhoFloor.Secp384k1CurveFloor

/-! ## Section 1: `x³`-Only (`μ₆`-Invariant) Routers, General `j = 0` GLV Endomorphism, & Parity Non-Vanishing -/

section Section1GLVCore

/-- `x³`-only / `μ₆`-automorphism-invariant router on a `j = 0` curve (`β² + β + 1 = 0`):
invariant under BOTH `y`-negation `(x, y) ↦ (x, -y)` AND GLV scaling `(x, y) ↦ (β * x, y)`. -/
def IsGLVNegInvariantRouter {p B : ℕ} (β : ZMod p) (route : ZMod p × ZMod p → Fin B) : Prop :=
  (∀ x y : ZMod p, route (x, y) = route (x, -y)) ∧
  (∀ x y : ZMod p, route (β * x, y) = route (x, y))

/-- Any router depending strictly on `x ^ 3` automatically satisfies `IsGLVNegInvariantRouter β`
whenever `β ^ 3 = 1`. -/
theorem isGLVNegInvariantRouter_of_xCube {p B : ℕ} {β : ZMod p} (hβ3 : β ^ 3 = 1)
    {route : ZMod p × ZMod p → Fin B}
    (h : ∀ x₁ y₁ x₂ y₂ : ZMod p, x₁ ^ 3 = x₂ ^ 3 → route (x₁, y₁) = route (x₂, y₂)) :
    IsGLVNegInvariantRouter β route :=
  ⟨fun x y => h x y x (-y) rfl, fun x y => h (β * x) y x y (by rw [mul_pow, hβ3, one_mul])⟩

theorem IsGLVNegInvariantRouter.isXOnly {p B : ℕ} {β : ZMod p}
    {route : ZMod p × ZMod p → Fin B} (h : IsGLVNegInvariantRouter β route) :
    IsXOnlyRouter route :=
  h.1

theorem IsGLVNegInvariantRouter.glv_pow {p B : ℕ} {β : ZMod p}
    {route : ZMod p × ZMod p → Fin B} (h : IsGLVNegInvariantRouter β route)
    (x y : ZMod p) :
    ∀ i : ℕ, route (β ^ i * x, y) = route (x, y) := by
  intro i
  induction i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, h.2, ih]

private theorem two_ne_zero_of_ge5 {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h0
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

private theorem three_ne_zero_of_ge5 {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) : (3 : ZMod p) ≠ 0 := by
  intro h0
  have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h0
  have hle : p ≤ 3 := Nat.le_of_dvd (by decide) hdvd
  omega

private theorem j0_aff_a₁ {p : ℕ} {b : ZMod p} : (j0AffCurve p b).a₁ = 0 := rfl
private theorem j0_aff_a₂ {p : ℕ} {b : ZMod p} : (j0AffCurve p b).a₂ = 0 := rfl
private theorem j0_aff_a₃ {p : ℕ} {b : ZMod p} : (j0AffCurve p b).a₃ = 0 := rfl
private theorem j0_aff_a₄ {p : ℕ} {b : ZMod p} : (j0AffCurve p b).a₄ = 0 := rfl
private theorem j0_aff_a₆ {p : ℕ} {b : ZMod p} : (j0AffCurve p b).a₆ = b := rfl

private theorem j0_aff_negY {p : ℕ} {b : ZMod p} (x y : ZMod p) :
    (j0AffCurve p b).negY x y = -y := by
  rw [WeierstrassCurve.Affine.negY, j0_aff_a₁, j0_aff_a₃]; ring

private theorem j0_aff_addX {p : ℕ} {b : ZMod p} (x₁ x₂ ℓ : ZMod p) :
    (j0AffCurve p b).addX x₁ x₂ ℓ = ℓ ^ 2 - x₁ - x₂ := by
  rw [WeierstrassCurve.Affine.addX, j0_aff_a₁, j0_aff_a₂]; ring

private theorem j0_aff_addY {p : ℕ} {b : ZMod p} (x₁ x₂ y₁ ℓ : ZMod p) :
    (j0AffCurve p b).addY x₁ x₂ y₁ ℓ = -(ℓ * (ℓ ^ 2 - x₁ - x₂ - x₁) + y₁) := by
  rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, j0_aff_negY, j0_aff_addX]

theorem j0_Δ_ne_zero_of_ge5 {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) {b : ZMod p} (hb : b ≠ 0) :
    (j0AffCurve p b).Δ ≠ 0 := by
  have hΔ : (j0AffCurve p b).Δ = -((2 : ZMod p) ^ 4 * (3 : ZMod p) ^ 3) * b ^ 2 := by
    change (j0Curve p b).Δ = -((2 : ZMod p) ^ 4 * (3 : ZMod p) ^ 3) * b ^ 2
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [hΔ]
  exact mul_ne_zero
    (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 4 (two_ne_zero_of_ge5 hp5))
      (pow_ne_zero 3 (three_ne_zero_of_ge5 hp5))))
    (pow_ne_zero 2 hb)

/-- Nonsingularity preservation under `(x, y) ↦ (β * x, y)` on any nonsingular `j = 0` curve
`y² = x³ + b` (`p ≥ 5`, `b ≠ 0`, `β³ = 1`). -/
theorem j0_glv_nonsingular {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) {b β x y : ZMod p}
    (hb : b ≠ 0) (hβ3 : β ^ 3 = 1) (hns : (j0AffCurve p b).Nonsingular x y) :
    (j0AffCurve p b).Nonsingular (β * x) y := by
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero (j0_Δ_ne_zero_of_ge5 hp5 hb)]
  have heq : (j0AffCurve p b).Equation x y := hns.1
  rw [WeierstrassCurve.Affine.equation_iff, j0_aff_a₁, j0_aff_a₂, j0_aff_a₃, j0_aff_a₄,
    j0_aff_a₆] at heq ⊢
  simp only [zero_mul, add_zero] at heq ⊢
  rw [mul_pow, hβ3, one_mul]
  exact heq

/-- Underlying point map `(x, y) ↦ (β * x, y)` on any `j = 0` affine Weierstrass curve. -/
def j0GlvEndoFn {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) {b : ZMod p} (hb : b ≠ 0)
    (β : ZMod p) (hβ3 : β ^ 3 = 1) :
    (j0AffCurve p b).Point → (j0AffCurve p b).Point
  | 0 => 0
  | .some x y hns => .some (β * x) y (j0_glv_nonsingular hp5 hb hβ3 hns)

/-- Additivity of `(x, y) ↦ (β * x, y)` on any `j = 0` curve `y² = x³ + b` (`p ≥ 5`, `b ≠ 0`, `β³ = 1`). -/
theorem j0GlvEndoFn_add {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) {b : ZMod p} (hb : b ≠ 0)
    (β : ZMod p) (hβ3 : β ^ 3 = 1) (P Q : (j0AffCurve p b).Point) :
    j0GlvEndoFn hp5 hb β hβ3 (P + Q) =
      j0GlvEndoFn hp5 hb β hβ3 P + j0GlvEndoFn hp5 hb β hβ3 Q := by
  have hβne : β ≠ 0 := by intro h0; rw [h0, zero_pow (by decide)] at hβ3; exact zero_ne_one hβ3
  cases P with
  | zero =>
    change j0GlvEndoFn hp5 hb β hβ3 (0 + Q) = 0 + j0GlvEndoFn hp5 hb β hβ3 Q
    rw [zero_add, zero_add]
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      change j0GlvEndoFn hp5 hb β hβ3 (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ + 0) =
        j0GlvEndoFn hp5 hb β hβ3 (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁) + 0
      rw [add_zero, add_zero]
    | some x₂ y₂ h₂ =>
      by_cases hneg : x₁ = x₂ ∧ y₁ = (j0AffCurve p b).negY x₂ y₂
      · rcases hneg with ⟨hx, hy⟩
        have hL := WeierstrassCurve.Affine.Point.add_of_Y_eq hx hy (h₁ := h₁) (h₂ := h₂)
        have hR := WeierstrassCurve.Affine.Point.add_of_Y_eq (congrArg (β * ·) hx)
          (by rw [j0_aff_negY] at hy ⊢; exact hy)
          (h₁ := j0_glv_nonsingular hp5 hb hβ3 h₁) (h₂ := j0_glv_nonsingular hp5 hb hβ3 h₂)
        simp only [j0GlvEndoFn, hL, hR]
      · have hneg' : ¬ (β * x₁ = β * x₂ ∧ y₁ = (j0AffCurve p b).negY (β * x₂) y₂) := by
          rintro ⟨hbx, hby⟩
          apply hneg
          refine ⟨mul_left_cancel₀ hβne hbx, ?_⟩
          rw [j0_aff_negY] at hby ⊢
          exact hby
        have hL := WeierstrassCurve.Affine.Point.add_some hneg (h₁ := h₁) (h₂ := h₂)
        have hR := WeierstrassCurve.Affine.Point.add_some hneg'
          (h₁ := j0_glv_nonsingular hp5 hb hβ3 h₁) (h₂ := j0_glv_nonsingular hp5 hb hβ3 h₂)
        change j0GlvEndoFn hp5 hb β hβ3 (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
            WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) =
          WeierstrassCurve.Affine.Point.some (β * x₁) y₁ (j0_glv_nonsingular hp5 hb hβ3 h₁) +
            WeierstrassCurve.Affine.Point.some (β * x₂) y₂ (j0_glv_nonsingular hp5 hb hβ3 h₂)
        rw [hL, hR]
        simp only [j0GlvEndoFn, WeierstrassCurve.Affine.Point.some.injEq]
        have hsl : (j0AffCurve p b).slope (β * x₁) (β * x₂) y₁ y₂ =
            β ^ 2 * (j0AffCurve p b).slope x₁ x₂ y₁ y₂ := by
          by_cases hx : x₁ = x₂
          · subst hx
            have hyne : y₁ ≠ (j0AffCurve p b).negY x₁ y₂ := fun hy => hneg ⟨rfl, hy⟩
            have hyeq : y₁ = y₂ := by
              rcases WeierstrassCurve.Affine.Y_eq_of_X_eq h₁.1 h₂.1 rfl with heq | hne'
              · exact heq
              · exact absurd hne' hyne
            subst hyeq
            have hyne' : y₁ ≠ (j0AffCurve p b).negY (β * x₁) y₁ := by
              rw [j0_aff_negY] at hyne ⊢; exact hyne
            rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hyne',
              WeierstrassCurve.Affine.slope_of_Y_ne rfl hyne,
              j0_aff_negY, j0_aff_negY, j0_aff_a₁, j0_aff_a₂, j0_aff_a₄]
            ring
          · have hbxne : β * x₁ ≠ β * x₂ := fun h => hx (mul_left_cancel₀ hβne h)
            rw [WeierstrassCurve.Affine.slope_of_X_ne hbxne,
              WeierstrassCurve.Affine.slope_of_X_ne hx]
            have hdenom : β * x₁ - β * x₂ = β * (x₁ - x₂) := by ring
            have hβinv : β⁻¹ = β ^ 2 := by
              apply mul_left_cancel₀ hβne
              rw [mul_inv_cancel₀ hβne, ← pow_succ', hβ3]
            rw [hdenom, div_mul_eq_div_div, div_eq_mul_inv, div_eq_mul_inv, hβinv]
            ring
        set ℓ := (j0AffCurve p b).slope x₁ x₂ y₁ y₂
        rw [hsl]
        constructor
        · rw [j0_aff_addX, j0_aff_addX]
          calc β * (ℓ ^ 2 - x₁ - x₂) = β * 1 * ℓ ^ 2 - β * x₁ - β * x₂ := by ring
            _ = β * β ^ 3 * ℓ ^ 2 - β * x₁ - β * x₂ := by rw [hβ3]
            _ = (β ^ 2 * ℓ) ^ 2 - β * x₁ - β * x₂ := by ring
        · rw [j0_aff_addY, j0_aff_addY]
          calc -(ℓ * (ℓ ^ 2 - x₁ - x₂ - x₁) + y₁)
              = -(1 * 1 * ℓ ^ 3 - 1 * ℓ * (2 * x₁ + x₂) + y₁) := by ring
            _ = -(β ^ 3 * β ^ 3 * ℓ ^ 3 - β ^ 3 * ℓ * (2 * x₁ + x₂) + y₁) := by rw [hβ3]
            _ = -(β ^ 2 * ℓ * ((β ^ 2 * ℓ) ^ 2 - β * x₁ - β * x₂ - β * x₁) + y₁) := by ring

/-- The GLV endomorphism as a verified `AddMonoidHom` on any `j = 0` curve `y² = x³ + b`. -/
def j0GlvEndo {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) {b : ZMod p} (hb : b ≠ 0)
    (β : ZMod p) (hβ3 : β ^ 3 = 1) :
    (j0AffCurve p b).Point →+ (j0AffCurve p b).Point where
  toFun := j0GlvEndoFn hp5 hb β hβ3
  map_zero' := rfl
  map_add' := j0GlvEndoFn_add hp5 hb β hβ3

private theorem nsmul_mod_eq {p n : ℕ} [Fact p.Prime] {b : ZMod p}
    {G : (j0AffCurve p b).Point} (hord : addOrderOf G = n) (m : ℕ) :
    (m % n) • G = m • G := by
  have hnG : n • G = 0 := by rw [← hord, addOrderOf_nsmul_eq_zero]
  conv_rhs => rw [← Nat.div_add_mod m n, mul_comm n (m / n), add_nsmul, mul_nsmul', hnG,
    nsmul_zero, zero_add]

/-- General `j = 0` GLV coordinate law: if `lam • G = j0GlvEndo hp5 hb β hβ3 G`, then for every
`1 ≤ m < n`, `((lam * m) % n) • G = (β * x_m, y_m)` and `((lam ^ 2 * m) % n) • G = (β² * x_m, y_m)`. -/
theorem j0Pt_glv_coords {p n lam : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) {b β : ZMod p}
    (hb : b ≠ 0) (hβ3 : β ^ 3 = 1) {G : (j0AffCurve p b).Point}
    (hn_prime : Nat.Prime n) (hord : addOrderOf G = n)
    (hlam1 : 1 < lam) (hlamn : lam < n) (hglv_G : lam • G = j0GlvEndo hp5 hb β hβ3 G)
    {m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n) :
    (1 ≤ (lam * m) % n ∧ (lam * m) % n < n ∧
      j0PtX G ((lam * m) % n) = β * j0PtX G m ∧ j0PtY G ((lam * m) % n) = j0PtY G m) ∧
    (1 ≤ (lam ^ 2 * m) % n ∧ (lam ^ 2 * m) % n < n ∧
      j0PtX G ((lam ^ 2 * m) % n) = β ^ 2 * j0PtX G m ∧ j0PtY G ((lam ^ 2 * m) % n) = j0PtY G m) := by
  have hmod_pos : ∀ a : ℕ, ¬ n ∣ a → 1 ≤ (a * m) % n ∧ (a * m) % n < n := fun a ha => by
    have hlt := Nat.mod_lt (a * m) hn_prime.pos
    refine ⟨?_, hlt⟩
    by_contra h0
    have hrem : (a * m) % n = 0 := by omega
    rcases hn_prime.dvd_mul.mp (Nat.dvd_of_mod_eq_zero hrem) with hna | hnm
    · exact ha hna
    · have := Nat.le_of_dvd (by omega) hnm; omega
  have hndvd1 : ¬ n ∣ lam := fun h => by have := Nat.le_of_dvd (by omega) h; omega
  have hndvd2 : ¬ n ∣ lam ^ 2 := fun h => hndvd1 (hn_prime.dvd_of_dvd_pow h)
  obtain ⟨h1_lo, h1_hi⟩ := hmod_pos lam hndvd1
  obtain ⟨h2_lo, h2_hi⟩ := hmod_pos (lam ^ 2) hndvd2
  obtain ⟨hns, hP⟩ := j0Pt_spec_xonly hord hm1 hmn
  let φ := j0GlvEndo hp5 hb β hβ3
  have hstep1 : ((lam * m) % n) • G = φ (m • G) := by
    rw [nsmul_mod_eq hord, mul_comm lam m, mul_nsmul', hglv_G, map_nsmul]
  have hpt1 : ((lam * m) % n) • G =
      WeierstrassCurve.Affine.Point.some (β * j0PtX G m) (j0PtY G m)
        (j0_glv_nonsingular hp5 hb hβ3 hns) := by
    rw [hstep1, hP]; rfl
  obtain ⟨_, hP1⟩ := j0Pt_spec_xonly hord h1_lo h1_hi
  have hc1 := (WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mp (hP1.symm.trans hpt1)
  have hstep2 : ((lam ^ 2 * m) % n) • G = φ (φ (m • G)) := by
    rw [nsmul_mod_eq hord, sq, mul_assoc, mul_nsmul', ← nsmul_mod_eq hord (lam * m), hstep1,
      ← map_nsmul, ← mul_nsmul', mul_comm, mul_nsmul', hglv_G, map_nsmul, map_nsmul, map_nsmul]
  have hns2' : (j0AffCurve p b).Nonsingular (β ^ 2 * j0PtX G m) (j0PtY G m) := by
    have h := j0_glv_nonsingular hp5 hb hβ3 (j0_glv_nonsingular hp5 hb hβ3 hns)
    rwa [← mul_assoc, ← sq] at h
  have hpt2 : ((lam ^ 2 * m) % n) • G =
      WeierstrassCurve.Affine.Point.some (β ^ 2 * j0PtX G m) (j0PtY G m) hns2' := by
    rw [hstep2, hP]
    change WeierstrassCurve.Affine.Point.some (β * (β * j0PtX G m)) (j0PtY G m) _ =
      WeierstrassCurve.Affine.Point.some (β ^ 2 * j0PtX G m) (j0PtY G m) hns2'
    rw [WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨by ring, rfl⟩
  obtain ⟨_, hP2⟩ := j0Pt_spec_xonly hord h2_lo h2_hi
  have hc2 := (WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mp (hP2.symm.trans hpt2)
  exact ⟨⟨h1_lo, h1_hi, hc1.1, hc1.2⟩, ⟨h2_lo, h2_hi, hc2.1, hc2.2⟩⟩

/-! ### 1B. Bivariate GLV Substitution, Orbit Clearing, & 2-Line Parity Non-Vanishing -/

/-- Bivariate algebra endomorphism scaling the first coordinate: `(X, Y) ↦ (β * X, Y)`. -/
noncomputable def glvXSubst {p : ℕ} (β : ZMod p) :
    MvPolynomial (Fin 2) (ZMod p) →ₐ[ZMod p] MvPolynomial (Fin 2) (ZMod p) :=
  MvPolynomial.aeval ![MvPolynomial.C β * MvPolynomial.X 0, MvPolynomial.X 1]

theorem glvXSubst_eval {p : ℕ} (β : ZMod p) (P : MvPolynomial (Fin 2) (ZMod p)) (x y : ZMod p) :
    MvPolynomial.eval ![x, y] (glvXSubst β P) = MvPolynomial.eval ![β * x, y] P := by
  unfold glvXSubst
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf =>
    simp only [map_mul, hf]
    fin_cases i <;> simp

theorem glvXSubst_totalDegree_le {p : ℕ} (β : ZMod p) (P : MvPolynomial (Fin 2) (ZMod p)) :
    (glvXSubst β P).totalDegree ≤ P.totalDegree := by
  classical
  have hcoeff : ∀ m : Fin 2 →₀ ℕ, (glvXSubst β P).coeff m = β ^ (m 0) * P.coeff m := by
    induction P using MvPolynomial.induction_on' with
    | monomial d a =>
      intro m
      have heval : glvXSubst β (MvPolynomial.monomial d a) =
          MvPolynomial.monomial d (a * β ^ (d 0)) := by
        rw [MvPolynomial.monomial_eq, map_mul,
          show glvXSubst β (MvPolynomial.C a) = MvPolynomial.C a from by simp [glvXSubst],
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, map_mul, map_pow,
          map_pow]
        have h0 : glvXSubst β (MvPolynomial.X 0) = MvPolynomial.C β * MvPolynomial.X 0 := by
          simp [glvXSubst]
        have h1 : glvXSubst β (MvPolynomial.X 1) = MvPolynomial.X 1 := by
          simp [glvXSubst]
        rw [h0, h1, mul_pow, ← map_pow, MvPolynomial.monomial_eq,
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, map_mul]
        ring
      rw [heval, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      split_ifs with hdm
      · subst hdm; ring
      · simp
    | add f g ihf ihg =>
      intro m
      have h1 : (glvXSubst β f + glvXSubst β g).coeff m =
          (glvXSubst β f).coeff m + (glvXSubst β g).coeff m :=
        map_add (MvPolynomial.lcoeff (ZMod p) m) (glvXSubst β f) (glvXSubst β g)
      have h2 : (f + g).coeff m = f.coeff m + g.coeff m :=
        map_add (MvPolynomial.lcoeff (ZMod p) m) f g
      rw [map_add, h1, h2, ihf m, ihg m]; ring
  unfold MvPolynomial.totalDegree
  rw [Finset.sup_le_iff]
  intro m hm
  have hm_ne : (glvXSubst β P).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  have hP_ne : P.coeff m ≠ 0 := fun h0 => hm_ne (by rw [hcoeff, h0, mul_zero])
  exact MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hP_ne)

theorem yNegSubst_invol {p : ℕ} (P : MvPolynomial (Fin 2) (ZMod p)) :
    yNegSubst (yNegSubst P) = P := by
  unfold yNegSubst
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf =>
    simp only [map_mul, hf]
    fin_cases i <;> simp

/-! ### 1C. Homomorphic Laws for `curveReduceA` / `curveReduceB` & `glv_orbit_sq_sub_n_sq_not_zeroOnCurve` -/

private theorem curveReduceA_eq_sum {p : ℕ} (b : ZMod p) (P : MvPolynomial (Fin 2) (ZMod p))
    (s : Finset (Fin 2 →₀ ℕ)) (hs : P.support ⊆ s) :
    curveReduceA b P =
      ∑ m ∈ s, if m 1 % 2 = 0 then
        Polynomial.C (P.coeff m) * Polynomial.X ^ (m 0) * (Polynomial.X ^ 3 + Polynomial.C b) ^ (m 1 / 2)
      else 0 := by
  unfold curveReduceA
  refine Finset.sum_subset hs fun m _ hm => ?_
  have h0 : P.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm
  simp [h0]

private theorem curveReduceB_eq_sum {p : ℕ} (b : ZMod p) (P : MvPolynomial (Fin 2) (ZMod p))
    (s : Finset (Fin 2 →₀ ℕ)) (hs : P.support ⊆ s) :
    curveReduceB b P =
      ∑ m ∈ s, if m 1 % 2 = 1 then
        Polynomial.C (P.coeff m) * Polynomial.X ^ (m 0) * (Polynomial.X ^ 3 + Polynomial.C b) ^ (m 1 / 2)
      else 0 := by
  unfold curveReduceB
  refine Finset.sum_subset hs fun m _ hm => ?_
  have h0 : P.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm
  simp [h0]

private theorem curveReduceA_add {p : ℕ} (b : ZMod p) (P Q : MvPolynomial (Fin 2) (ZMod p)) :
    curveReduceA b (P + Q) = curveReduceA b P + curveReduceA b Q := by
  classical
  set s := P.support ∪ Q.support
  rw [curveReduceA_eq_sum b (P + Q) s (MvPolynomial.support_add),
    curveReduceA_eq_sum b P s Finset.subset_union_left,
    curveReduceA_eq_sum b Q s Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs
  · have hadd : (P + Q).coeff m = P.coeff m + Q.coeff m :=
      map_add (MvPolynomial.lcoeff (ZMod p) m) P Q
    rw [hadd, map_add]; ring
  · simp

private theorem curveReduceB_add {p : ℕ} (b : ZMod p) (P Q : MvPolynomial (Fin 2) (ZMod p)) :
    curveReduceB b (P + Q) = curveReduceB b P + curveReduceB b Q := by
  classical
  set s := P.support ∪ Q.support
  rw [curveReduceB_eq_sum b (P + Q) s (MvPolynomial.support_add),
    curveReduceB_eq_sum b P s Finset.subset_union_left,
    curveReduceB_eq_sum b Q s Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs
  · have hadd : (P + Q).coeff m = P.coeff m + Q.coeff m :=
      map_add (MvPolynomial.lcoeff (ZMod p) m) P Q
    rw [hadd, map_add]; ring
  · simp

private theorem curveReduce_monomial {p : ℕ} (b : ZMod p) (m : Fin 2 →₀ ℕ) (c : ZMod p) :
    curveReduceA b (MvPolynomial.monomial m c) =
      (if m 1 % 2 = 0 then
        Polynomial.C c * Polynomial.X ^ (m 0) * (Polynomial.X ^ 3 + Polynomial.C b) ^ (m 1 / 2)
      else 0) ∧
    curveReduceB b (MvPolynomial.monomial m c) =
      (if m 1 % 2 = 1 then
        Polynomial.C c * Polynomial.X ^ (m 0) * (Polynomial.X ^ 3 + Polynomial.C b) ^ (m 1 / 2)
      else 0) := by
  constructor
  · rw [curveReduceA_eq_sum b (MvPolynomial.monomial m c) {m} MvPolynomial.support_monomial_subset]
    simp [MvPolynomial.coeff_monomial]
  · rw [curveReduceB_eq_sum b (MvPolynomial.monomial m c) {m} MvPolynomial.support_monomial_subset]
    simp [MvPolynomial.coeff_monomial]

private theorem curveReduceA_C {p : ℕ} (b c : ZMod p) :
    curveReduceA b (MvPolynomial.C c) = Polynomial.C c := by
  rw [MvPolynomial.C_apply, (curveReduce_monomial b 0 c).1]
  simp

private theorem curveReduceB_C {p : ℕ} (b c : ZMod p) :
    curveReduceB b (MvPolynomial.C c) = 0 := by
  rw [MvPolynomial.C_apply, (curveReduce_monomial b 0 c).2]
  simp

private theorem curveReduceA_neg {p : ℕ} (b : ZMod p) (P : MvPolynomial (Fin 2) (ZMod p)) :
    curveReduceA b (-P) = -curveReduceA b P := by
  have h := curveReduceA_add b P (-P)
  rw [add_neg_cancel] at h
  have h0 : curveReduceA b (0 : MvPolynomial (Fin 2) (ZMod p)) = 0 := by
    unfold curveReduceA; simp
  rw [h0] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private theorem curveReduceB_neg {p : ℕ} (b : ZMod p) (P : MvPolynomial (Fin 2) (ZMod p)) :
    curveReduceB b (-P) = -curveReduceB b P := by
  have h := curveReduceB_add b P (-P)
  rw [add_neg_cancel] at h
  have h0 : curveReduceB b (0 : MvPolynomial (Fin 2) (ZMod p)) = 0 := by
    unfold curveReduceB; simp
  rw [h0] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private theorem curveReduceA_sub {p : ℕ} (b : ZMod p) (P Q : MvPolynomial (Fin 2) (ZMod p)) :
    curveReduceA b (P - Q) = curveReduceA b P - curveReduceA b Q := by
  rw [sub_eq_add_neg, curveReduceA_add, curveReduceA_neg, sub_eq_add_neg]

private theorem curveReduce_mul_X {p : ℕ} (b : ZMod p) (P : MvPolynomial (Fin 2) (ZMod p))
    (i : Fin 2) :
    curveReduceA b (P * MvPolynomial.X i) =
      (if i = 0 then Polynomial.X * curveReduceA b P
      else (Polynomial.X ^ 3 + Polynomial.C b) * curveReduceB b P) ∧
    curveReduceB b (P * MvPolynomial.X i) =
      (if i = 0 then Polynomial.X * curveReduceB b P
      else curveReduceA b P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial m c =>
    have hmul : MvPolynomial.monomial m c * MvPolynomial.X i =
        MvPolynomial.monomial (m + Finsupp.single i 1) c := by
      unfold MvPolynomial.X
      rw [MvPolynomial.monomial_mul_monomial, mul_one]
    rw [hmul, (curveReduce_monomial b (m + Finsupp.single i 1) c).1,
      (curveReduce_monomial b (m + Finsupp.single i 1) c).2,
      (curveReduce_monomial b m c).1, (curveReduce_monomial b m c).2]
    fin_cases i
    · dsimp only
      simp only [Fin.zero_eta, ↓reduceIte, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero]
      constructor
      · split_ifs
        · rw [pow_succ']; ring
        · simp
      · split_ifs
        · rw [pow_succ']; ring
        · simp
    · dsimp only
      simp only [Fin.mk_one, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Finsupp.add_apply,
        Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero]
      constructor
      · rcases Nat.mod_two_eq_zero_or_one (m 1) with h0 | h1
        · have h1' : (m 1 + 1) % 2 = 1 := by omega
          simp [h0, h1']
        · have h0' : (m 1 + 1) % 2 = 0 := by omega
          have hdiv : (m 1 + 1) / 2 = m 1 / 2 + 1 := by omega
          simp only [h0', h1, ↓reduceIte, hdiv, pow_succ']
          ring
      · rcases Nat.mod_two_eq_zero_or_one (m 1) with h0 | h1
        · have h1' : (m 1 + 1) % 2 = 1 := by omega
          have hdiv : (m 1 + 1) / 2 = m 1 / 2 := by omega
          simp [h0, h1', hdiv]
        · have h0' : (m 1 + 1) % 2 = 0 := by omega
          simp [h0', h1]
  | add f g ihf ihg =>
    rw [add_mul, curveReduceA_add, curveReduceB_add, curveReduceA_add, curveReduceB_add,
      ihf.1, ihg.1, ihf.2, ihg.2]
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte]; exact ⟨by ring, by ring⟩
    · simp only [hi, ↓reduceIte]; exact ⟨by ring, trivial⟩

private theorem curveReduce_mul_C {p : ℕ} (b c : ZMod p) (P : MvPolynomial (Fin 2) (ZMod p)) :
    curveReduceA b (P * MvPolynomial.C c) = curveReduceA b P * Polynomial.C c ∧
    curveReduceB b (P * MvPolynomial.C c) = curveReduceB b P * Polynomial.C c := by
  induction P using MvPolynomial.induction_on' with
  | monomial m a =>
    have h1 : MvPolynomial.monomial m a * MvPolynomial.C c = MvPolynomial.monomial m (a * c) := by
      rw [MvPolynomial.C_apply, MvPolynomial.monomial_mul_monomial, add_zero]
    rw [h1, (curveReduce_monomial b m (a * c)).1, (curveReduce_monomial b m (a * c)).2,
      (curveReduce_monomial b m a).1, (curveReduce_monomial b m a).2]
    constructor
    · split_ifs
      · rw [map_mul]; ring
      · simp
    · split_ifs
      · rw [map_mul]; ring
      · simp
  | add f g ihf ihg =>
    rw [add_mul, curveReduceA_add, curveReduceB_add, curveReduceA_add, curveReduceB_add,
      ihf.1, ihg.1, ihf.2, ihg.2]
    constructor <;> ring

private theorem curveReduce_mul {p : ℕ} (b : ZMod p) (P Q : MvPolynomial (Fin 2) (ZMod p)) :
    curveReduceA b (P * Q) =
      curveReduceA b P * curveReduceA b Q +
        (Polynomial.X ^ 3 + Polynomial.C b) * curveReduceB b P * curveReduceB b Q ∧
    curveReduceB b (P * Q) =
      curveReduceA b P * curveReduceB b Q + curveReduceB b P * curveReduceA b Q := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    rw [(curveReduce_mul_C b c P).1, (curveReduce_mul_C b c P).2, curveReduceA_C, curveReduceB_C]
    constructor <;> ring
  | add f g ihf ihg =>
    rw [mul_add, curveReduceA_add, curveReduceB_add, curveReduceA_add, curveReduceB_add,
      ihf.1, ihg.1, ihf.2, ihg.2]
    constructor <;> ring
  | mul_X f i ih =>
    rw [← mul_assoc, (curveReduce_mul_X b (P * f) i).1, (curveReduce_mul_X b (P * f) i).2,
      (curveReduce_mul_X b f i).1, (curveReduce_mul_X b f i).2, ih.1, ih.2]
    fin_cases i
    · dsimp only; simp only [Fin.zero_eta, ↓reduceIte]; constructor <;> ring
    · dsimp only; simp only [Fin.mk_one, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]; constructor <;> ring

private theorem curveReduce_yNegSubst {p : ℕ} (b : ZMod p) (P : MvPolynomial (Fin 2) (ZMod p)) :
    curveReduceA b (yNegSubst P) = curveReduceA b P ∧
    curveReduceB b (yNegSubst P) = -curveReduceB b P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have hC : yNegSubst (MvPolynomial.C c : MvPolynomial (Fin 2) (ZMod p)) = MvPolynomial.C c := by
      simp [yNegSubst]
    rw [hC, curveReduceB_C, neg_zero]; exact ⟨rfl, rfl⟩
  | add f g ihf ihg =>
    rw [map_add, curveReduceA_add, curveReduceB_add, curveReduceA_add, curveReduceB_add,
      ihf.1, ihg.1, ihf.2, ihg.2]
    exact ⟨rfl, by ring⟩
  | mul_X f i ih =>
    rw [map_mul]
    fin_cases i
    · dsimp only
      have hX0 : yNegSubst (MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod p)) = MvPolynomial.X 0 := by
        simp [yNegSubst]
      change curveReduceA b (yNegSubst f * yNegSubst (MvPolynomial.X 0)) =
          curveReduceA b (f * MvPolynomial.X 0) ∧
        curveReduceB b (yNegSubst f * yNegSubst (MvPolynomial.X 0)) =
          -curveReduceB b (f * MvPolynomial.X 0)
      rw [hX0, (curveReduce_mul_X b (yNegSubst f) 0).1, (curveReduce_mul_X b (yNegSubst f) 0).2,
        (curveReduce_mul_X b f 0).1, (curveReduce_mul_X b f 0).2, ih.1, ih.2]
      simp
    · dsimp only
      have hX1 : yNegSubst (MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod p)) = -MvPolynomial.X 1 := by
        simp [yNegSubst]
      change curveReduceA b (yNegSubst f * yNegSubst (MvPolynomial.X 1)) =
          curveReduceA b (f * MvPolynomial.X 1) ∧
        curveReduceB b (yNegSubst f * yNegSubst (MvPolynomial.X 1)) =
          -curveReduceB b (f * MvPolynomial.X 1)
      rw [hX1, mul_neg, curveReduceA_neg, curveReduceB_neg,
        (curveReduce_mul_X b (yNegSubst f) 1).1, (curveReduce_mul_X b (yNegSubst f) 1).2,
        (curveReduce_mul_X b f 1).1, (curveReduce_mul_X b f 1).2, ih.1, ih.2]
      simp

/-- **Key 2-Line Parity Non-Vanishing Lemma (`glv_orbit_sq_sub_n_sq_not_zeroOnCurve`):**
If `N(X, -Y) = -N(X, Y)`, `D(X, -Y) = D(X, Y)`, `¬ IsZeroOnCurve b D`, and `(n : ZMod p) ≠ 0`,
then `N ^ 2 - C (n ^ 2) * D ^ 2` CANNOT vanish identically on `y² = x³ + b`! -/
theorem glv_orbit_sq_sub_n_sq_not_zeroOnCurve {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {b : ZMod p} (hn_ne : (n : ZMod p) ≠ 0)
    (N D : MvPolynomial (Fin 2) (ZMod p))
    (hN_odd : yNegSubst N = -N) (hD_even : yNegSubst D = D) (hD_nz : ¬ IsZeroOnCurve b D) :
    ¬ IsZeroOnCurve b (N ^ 2 - MvPolynomial.C ((n : ZMod p) ^ 2) * D ^ 2) := by
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_of_ge5 hp5
  have hAN : curveReduceA b N = 0 := by
    have h1 := (curveReduce_yNegSubst b N).1
    rw [hN_odd, curveReduceA_neg] at h1
    have h2 : Polynomial.C (2 : ZMod p) * curveReduceA b N = 0 := by
      calc Polynomial.C (2 : ZMod p) * curveReduceA b N
          = curveReduceA b N + curveReduceA b N := by rw [map_ofNat]; ring
        _ = 0 := by linear_combination -h1
    exact (mul_eq_zero.mp h2).resolve_left (by simp [h2ne])
  have hBD : curveReduceB b D = 0 := by
    have h1 := (curveReduce_yNegSubst b D).2
    rw [hD_even] at h1
    have h2 : Polynomial.C (2 : ZMod p) * curveReduceB b D = 0 := by
      calc Polynomial.C (2 : ZMod p) * curveReduceB b D
          = curveReduceB b D + curveReduceB b D := by rw [map_ofNat]; ring
        _ = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h2).resolve_left (by simp [h2ne])
  have hAD_ne : curveReduceA b D ≠ 0 := fun h0 => hD_nz ⟨h0, hBD⟩
  intro hzero
  have hA0 : curveReduceA b (N ^ 2 - MvPolynomial.C ((n : ZMod p) ^ 2) * D ^ 2) = 0 := hzero.1
  rw [curveReduceA_sub, show N ^ 2 = N * N from sq N, show D ^ 2 = D * D from sq D,
    (curveReduce_mul b N N).1,
    (curveReduce_mul b (MvPolynomial.C ((n : ZMod p) ^ 2)) (D * D)).1,
    (curveReduce_mul b D D).1, (curveReduce_mul b D D).2,
    curveReduceA_C, curveReduceB_C, hAN, hBD] at hA0
  have hEq : (Polynomial.X ^ 3 + Polynomial.C b) * (curveReduceB b N) ^ 2 =
      Polynomial.C ((n : ZMod p) ^ 2) * (curveReduceA b D) ^ 2 := by
    linear_combination hA0
  have hRHS_ne : Polynomial.C ((n : ZMod p) ^ 2) * (curveReduceA b D) ^ 2 ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr (pow_ne_zero 2 hn_ne)) (pow_ne_zero 2 hAD_ne)
  have hBN_ne : curveReduceB b N ≠ 0 := by
    intro h0; rw [h0, zero_pow (by decide), mul_zero] at hEq; exact hRHS_ne hEq.symm
  have hcubic_deg : (Polynomial.X ^ 3 + Polynomial.C b : (ZMod p)[X]).natDegree = 3 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp
  have hcubic_ne : (Polynomial.X ^ 3 + Polynomial.C b : (ZMod p)[X]) ≠ 0 := by
    intro h0; have := congrArg Polynomial.natDegree h0; rw [hcubic_deg, Polynomial.natDegree_zero] at this; omega
  have hdeg := congrArg Polynomial.natDegree hEq
  rw [Polynomial.natDegree_mul hcubic_ne (pow_ne_zero 2 hBN_ne),
    Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr (pow_ne_zero 2 hn_ne)) (pow_ne_zero 2 hAD_ne),
    hcubic_deg, Polynomial.natDegree_C, zero_add,
    Polynomial.natDegree_pow, Polynomial.natDegree_pow] at hdeg
  omega

/-! ### 1D. Odd-GLV 6-Point Orbit Polynomial & Rational Clearing Operators -/

/-- Odd-GLV 6-point orbit polynomial sum `H(X, Y) = ∑_{i=0}^2 (P(β^i X, Y) - P(β^i X, -Y))`. -/
noncomputable def glvOddOrbitPoly {p : ℕ} (β : ZMod p) (P : MvPolynomial (Fin 2) (ZMod p)) :
    MvPolynomial (Fin 2) (ZMod p) :=
  (P - yNegSubst P) + (glvXSubst β P - yNegSubst (glvXSubst β P)) +
    (glvXSubst (β ^ 2) P - yNegSubst (glvXSubst (β ^ 2) P))

theorem glvOddOrbitPoly_yNeg {p : ℕ} (β : ZMod p) (P : MvPolynomial (Fin 2) (ZMod p)) :
    yNegSubst (glvOddOrbitPoly β P) = -glvOddOrbitPoly β P := by
  unfold glvOddOrbitPoly
  simp only [map_add, map_sub, yNegSubst_invol]
  ring

theorem glvOddOrbitPoly_totalDegree_le {p : ℕ} (β : ZMod p) (P : MvPolynomial (Fin 2) (ZMod p)) :
    (glvOddOrbitPoly β P).totalDegree ≤ P.totalDegree := by
  unfold glvOddOrbitPoly
  have h0 : (P - yNegSubst P).totalDegree ≤ P.totalDegree :=
    le_trans (MvPolynomial.totalDegree_sub _ _) (max_le le_rfl (yNegSubst_totalDegree_le P))
  have h1 : (glvXSubst β P - yNegSubst (glvXSubst β P)).totalDegree ≤ P.totalDegree :=
    le_trans (MvPolynomial.totalDegree_sub _ _)
      (max_le (glvXSubst_totalDegree_le β P)
        (le_trans (yNegSubst_totalDegree_le _) (glvXSubst_totalDegree_le β P)))
  have h2 : (glvXSubst (β ^ 2) P - yNegSubst (glvXSubst (β ^ 2) P)).totalDegree ≤ P.totalDegree :=
    le_trans (MvPolynomial.totalDegree_sub _ _)
      (max_le (glvXSubst_totalDegree_le (β ^ 2) P)
        (le_trans (yNegSubst_totalDegree_le _) (glvXSubst_totalDegree_le (β ^ 2) P)))
  exact le_trans (MvPolynomial.totalDegree_add _ _)
    (max_le (le_trans (MvPolynomial.totalDegree_add _ _) (max_le h0 h1)) h2)

theorem glvOddOrbitPoly_eval {p : ℕ} (β : ZMod p) (P : MvPolynomial (Fin 2) (ZMod p))
    (x y : ZMod p) :
    MvPolynomial.eval ![x, y] (glvOddOrbitPoly β P) =
      (MvPolynomial.eval ![x, y] P - MvPolynomial.eval ![x, -y] P) +
      (MvPolynomial.eval ![β * x, y] P - MvPolynomial.eval ![β * x, -y] P) +
      (MvPolynomial.eval ![β ^ 2 * x, y] P - MvPolynomial.eval ![β ^ 2 * x, -y] P) := by
  unfold glvOddOrbitPoly
  simp only [map_add, map_sub, yNegSubst_eval, glvXSubst_eval]

/-- Cleared numerator and denominator `(N, D)` of the 6-point odd-GLV orbit rational sum
`∑_{i=0}^2 (P(β^i X, Y) / Q(β^i X, Y) - P(β^i X, -Y) / Q(β^i X, -Y))`. -/
noncomputable def glvOddOrbitNumDen {p : ℕ} (β : ZMod p)
    (P Q : MvPolynomial (Fin 2) (ZMod p)) :
    MvPolynomial (Fin 2) (ZMod p) × MvPolynomial (Fin 2) (ZMod p) :=
  let P₀ := P
  let Q₀ := Q
  let P₁ := glvXSubst β P
  let Q₁ := glvXSubst β Q
  let P₂ := glvXSubst (β ^ 2) P
  let Q₂ := glvXSubst (β ^ 2) Q
  let d₀ := Q₀ * yNegSubst Q₀
  let d₁ := Q₁ * yNegSubst Q₁
  let d₂ := Q₂ * yNegSubst Q₂
  let n₀ := P₀ * yNegSubst Q₀ - yNegSubst P₀ * Q₀
  let n₁ := P₁ * yNegSubst Q₁ - yNegSubst P₁ * Q₁
  let n₂ := P₂ * yNegSubst Q₂ - yNegSubst P₂ * Q₂
  (n₀ * d₁ * d₂ + n₁ * d₀ * d₂ + n₂ * d₀ * d₁, d₀ * d₁ * d₂)

theorem glvOddOrbitNumDen_parity_and_deg {p : ℕ} (β : ZMod p)
    (P Q : MvPolynomial (Fin 2) (ZMod p)) :
    let ND := glvOddOrbitNumDen β P Q
    yNegSubst ND.1 = -ND.1 ∧
    yNegSubst ND.2 = ND.2 ∧
    ND.1.totalDegree ≤ 6 * max P.totalDegree Q.totalDegree ∧
    ND.2.totalDegree ≤ 6 * max P.totalDegree Q.totalDegree := by
  dsimp only [glvOddOrbitNumDen]
  set D := max P.totalDegree Q.totalDegree
  have hdeg_pair : ∀ A B : MvPolynomial (Fin 2) (ZMod p),
      A.totalDegree ≤ D → B.totalDegree ≤ D →
      (B * yNegSubst B).totalDegree ≤ 2 * D ∧
      (A * yNegSubst B - yNegSubst A * B).totalDegree ≤ 2 * D := fun A B hA hB => by
    have hAn : (yNegSubst A).totalDegree ≤ D := le_trans (yNegSubst_totalDegree_le A) hA
    have hBn : (yNegSubst B).totalDegree ≤ D := le_trans (yNegSubst_totalDegree_le B) hB
    refine ⟨le_trans (MvPolynomial.totalDegree_mul _ _) (by omega),
      le_trans (MvPolynomial.totalDegree_sub _ _)
        (max_le (le_trans (MvPolynomial.totalDegree_mul _ _) (by omega))
                (le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)))⟩
  have hp0 := hdeg_pair P Q (le_max_left _ _) (le_max_right _ _)
  have hp1 := hdeg_pair (glvXSubst β P) (glvXSubst β Q)
    (le_trans (glvXSubst_totalDegree_le β P) (le_max_left _ _))
    (le_trans (glvXSubst_totalDegree_le β Q) (le_max_right _ _))
  have hp2 := hdeg_pair (glvXSubst (β ^ 2) P) (glvXSubst (β ^ 2) Q)
    (le_trans (glvXSubst_totalDegree_le (β ^ 2) P) (le_max_left _ _))
    (le_trans (glvXSubst_totalDegree_le (β ^ 2) Q) (le_max_right _ _))
  have hmul3 : ∀ X Y Z : MvPolynomial (Fin 2) (ZMod p),
      X.totalDegree ≤ 2 * D → Y.totalDegree ≤ 2 * D → Z.totalDegree ≤ 2 * D →
      (X * Y * Z).totalDegree ≤ 6 * D := fun X Y Z hX hY hZ =>
    le_trans (MvPolynomial.totalDegree_mul _ _)
      (by have := MvPolynomial.totalDegree_mul X Y; omega)
  refine ⟨?_, ?_, ?_, hmul3 _ _ _ hp0.1 hp1.1 hp2.1⟩
  · simp only [map_add, map_mul, map_sub, yNegSubst_invol]; ring
  · simp only [map_mul, yNegSubst_invol]; ring
  · exact le_trans (MvPolynomial.totalDegree_add _ _)
      (max_le
        (le_trans (MvPolynomial.totalDegree_add _ _)
          (max_le (hmul3 _ _ _ hp0.2 hp1.1 hp2.1) (hmul3 _ _ _ hp1.2 hp0.1 hp2.1)))
        (hmul3 _ _ _ hp2.2 hp0.1 hp1.1))

end Section1GLVCore

/-! ## Section 2: Arbitrary-Combiner `x³`-Only Degree Floors (`S = ∞`, Zero Shared Wires!) -/

section Section2ArbitraryCombinerFloors

/-- Arbitrary-combiner polynomial bank of `B` completely independent bivariate polynomials
`poly : Fin B → MvPolynomial (Fin 2) (ZMod p)` routed by `route : ZMod p × ZMod p → Fin B`
(no shared wires `S = ∞`, no pooled offsets). -/
structure FullBitRoutedPolyBank (p B : ℕ) where
  route : ZMod p × ZMod p → Fin B
  poly : Fin B → MvPolynomial (Fin 2) (ZMod p)

namespace FullBitRoutedPolyBank

noncomputable def maxDeg {p B : ℕ} (C : FullBitRoutedPolyBank p B) : ℕ :=
  Finset.univ.sup fun i : Fin B => (C.poly i).totalDegree

theorem branch_maxDeg_le {p B : ℕ} (C : FullBitRoutedPolyBank p B) (i : Fin B) :
    (C.poly i).totalDegree ≤ C.maxDeg :=
  Finset.le_sup (f := fun j : Fin B => (C.poly j).totalDegree) (Finset.mem_univ i)

noncomputable def eval {p B : ℕ} (C : FullBitRoutedPolyBank p B) (x y : ZMod p) : ZMod p :=
  MvPolynomial.eval ![x, y] (C.poly (C.route (x, y)))

end FullBitRoutedPolyBank

private theorem zmod_natCast_ne_zero_of_ne_lt_2p {p n : ℕ} [Fact p.Prime] (hn3 : 3 < n)
    (hn_ne_p : n ≠ p) (hn_lt_2p : n < 2 * p) : (n : ZMod p) ≠ 0 := by
  intro h0
  rcases (ZMod.natCast_eq_zero_iff n p).mp h0 with ⟨q, hq⟩
  have hq1 : q = 1 := by
    by_cases hq0 : q = 0
    · subst hq0; omega
    · by_cases hq2 : 2 ≤ q
      · have := Nat.mul_le_mul_left p hq2; omega
      · omega
  subst hq1; omega

/-- **Theorem 1A (Polynomial Strips, `S = ∞` Arbitrary Independent Strips):**
On ANY prime-order non-anomalous `j = 0` curve `y² = x³ + b` (`p ≥ 5`, `b ≠ 0`, `n` prime `> 3`,
`n ≠ p`, `n < 2 * p`) with GLV endomorphism `(β * x, y) = lam • P`, EVERY `x³`-only
(`IsGLVNegInvariantRouter`) polynomial bank `C : FullBitRoutedPolyBank p B` solving exact ECDLP
obeys **`n - 1 ≤ 6 * B * C.maxDeg`**! -/
theorem j0_glv_x3_poly_strip_deg_floor {p n lam B : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {b β : ZMod p} (hb : b ≠ 0) (hβ3 : β ^ 3 = 1) {G : (j0AffCurve p b).Point}
    (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    (hn_ne_p : n ≠ p) (hn_lt_2p : n < 2 * p)
    (hlam1 : 1 < lam) (hlamn : lam < n) (hlam_eq : (lam ^ 2 + lam + 1) % n = 0)
    (hglv_G : lam • G = j0GlvEndo hp5 hb β hβ3 G)
    (C : FullBitRoutedPolyBank p B)
    (hglv : IsGLVNegInvariantRouter β C.route)
    (hC : ∀ m : ℕ, 1 ≤ m → m < n → C.eval (j0PtX G m) (j0PtY G m) = (m : ZMod p)) :
    n - 1 ≤ 6 * B * C.maxDeg := by
  classical
  have hn_nz : (n : ZMod p) ≠ 0 := zmod_natCast_ne_zero_of_ne_lt_2p hn3 hn_ne_p hn_lt_2p
  set Ω : Finset ℕ := Finset.Icc 1 (n - 1)
  have hpart : Ω.card = ∑ j : Fin B, (Ω.filter fun m => C.route (j0PtX G m, j0PtY G m) = j).card := by
    have hbi : Ω = Finset.univ.biUnion (fun j : Fin B => Ω.filter fun m => C.route (j0PtX G m, j0PtY G m) = j) := by
      ext m; simp
    conv_lhs => rw [hbi]
    rw [Finset.card_biUnion]
    intro j₁ _ j₂ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro m h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hstrip : ∀ j : Fin B,
      (Ω.filter fun m => C.route (j0PtX G m, j0PtY G m) = j).card ≤ 6 * C.maxDeg := by
    intro j
    let H := glvOddOrbitPoly β (C.poly j)
    let F : MvPolynomial (Fin 2) (ZMod p) := H ^ 2 - MvPolynomial.C ((n : ZMod p) ^ 2) * (1 : MvPolynomial (Fin 2) (ZMod p)) ^ 2
    have h1_nz : ¬ IsZeroOnCurve b (1 : MvPolynomial (Fin 2) (ZMod p)) := by
      intro h0
      have hA := h0.1
      rw [show (1 : MvPolynomial (Fin 2) (ZMod p)) = MvPolynomial.C 1 from (map_one _).symm,
        curveReduceA_C, map_one] at hA
      exact one_ne_zero hA
    have hF_nz : ¬ IsZeroOnCurve b F :=
      glv_orbit_sq_sub_n_sq_not_zeroOnCurve hp5 hn_nz H 1
        (glvOddOrbitPoly_yNeg β (C.poly j)) (map_one _) h1_nz
    have hF_deg : F.totalDegree ≤ 2 * C.maxDeg := by
      have hH_deg : H.totalDegree ≤ C.maxDeg :=
        le_trans (glvOddOrbitPoly_totalDegree_le β (C.poly j)) (C.branch_maxDeg_le j)
      have hH2 : (H ^ 2).totalDegree ≤ 2 * C.maxDeg := by
        rw [sq]; exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)
      have hC1 : (MvPolynomial.C ((n : ZMod p) ^ 2) * (1 : MvPolynomial (Fin 2) (ZMod p)) ^ 2).totalDegree = 0 := by
        rw [one_pow, mul_one, MvPolynomial.totalDegree_C]
      exact le_trans (MvPolynomial.totalDegree_sub _ _) (max_le hH2 (by omega))
    have hsub : (Ω.filter fun m => C.route (j0PtX G m, j0PtY G m) = j) ⊆
        (Ω.filter fun m => MvPolynomial.eval ![j0PtX G m, j0PtY G m] F = 0) := by
      intro m hm
      have hmf := Finset.mem_filter.mp hm
      have hmi := Finset.mem_Icc.mp hmf.1
      have hmn : m < n := by omega
      refine Finset.mem_filter.mpr ⟨hmf.1, ?_⟩
      set x := j0PtX G m
      set y := j0PtY G m
      have hrt0 : C.route (x, y) = j := hmf.2
      have hglv_m := j0Pt_glv_coords hp5 hb hβ3 hn_prime hord hlam1 hlamn hglv_G hmi.1 hmn
      set m₁ := (lam * m) % n
      set m₂ := (lam ^ 2 * m) % n
      have hev_pair : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n) (c : ZMod p),
          j0PtX G k = c * x → j0PtY G k = y → C.route (c * x, y) = j →
          MvPolynomial.eval ![c * x, y] (C.poly j) - MvPolynomial.eval ![c * x, -y] (C.poly j) =
            2 * (k : ZMod p) - (n : ZMod p) := fun k hk1 hkn c hxk hyk hrtc => by
        have hpos := hC k hk1 hkn
        have hneg := hC (n - k) (by omega) (by omega)
        obtain ⟨hxn, hyn⟩ := j0Pt_neg_xonly hord hk1 hkn
        rw [FullBitRoutedPolyBank.eval, hxk, hyk, hrtc] at hpos
        rw [FullBitRoutedPolyBank.eval, hxn, hyn, hxk, hyk, (hglv.1 (c * x) y).symm, hrtc] at hneg
        rw [hpos, hneg, Nat.cast_sub (le_of_lt hkn)]
        ring
      have hp0 := hev_pair m hmi.1 hmn 1 (by simp [x]) rfl (by simpa using hrt0)
      have hp1 := hev_pair m₁ hglv_m.1.1 hglv_m.1.2.1 β hglv_m.1.2.2.1 hglv_m.1.2.2.2
        (by rw [hglv.2, hrt0])
      have hp2 := hev_pair m₂ hglv_m.2.1 hglv_m.2.2.1 (β ^ 2) hglv_m.2.2.2.1 hglv_m.2.2.2.2
        (by rw [hglv.glv_pow x y 2, hrt0])
      have hHeval : MvPolynomial.eval ![x, y] H =
          2 * ((m + m₁ + m₂ : ℕ) : ZMod p) - 3 * (n : ZMod p) := by
        rw [glvOddOrbitPoly_eval]
        simp only [one_mul] at hp0
        rw [hp0, hp1, hp2]
        push_cast; ring
      have hdich := (glv_three_point_orbit_sum_dichotomy (p := p) hp5 hn_prime hn3 hlam1 hlamn hlam_eq
        hmi.1 hmn).1
      dsimp only at hdich
      have hHsq : (MvPolynomial.eval ![x, y] H) ^ 2 = (n : ZMod p) ^ 2 := by
        rw [hHeval]
        rcases hdich with h1 | h2
        · rw [h1]; ring
        · rw [h2, Nat.cast_mul, Nat.cast_ofNat]; ring
      dsimp only [F]
      simp only [map_sub, map_pow, MvPolynomial.eval_C, one_pow, mul_one, hHsq, sub_self]
    have hbez := j0_poly_zeros_card_le hp5 hn_prime hn3 hord F hF_nz
    calc (Ω.filter fun m => C.route (j0PtX G m, j0PtY G m) = j).card
        ≤ (Ω.filter fun m => MvPolynomial.eval ![j0PtX G m, j0PtY G m] F = 0).card :=
          Finset.card_le_card hsub
      _ ≤ 3 * F.totalDegree := hbez
      _ ≤ 3 * (2 * C.maxDeg) := Nat.mul_le_mul_left 3 hF_deg
      _ = 6 * C.maxDeg := by ring
  have hcard : Ω.card = n - 1 := by rw [Nat.card_Icc]; simp
  calc n - 1 = Ω.card := hcard.symm
    _ = ∑ j : Fin B, (Ω.filter fun m => C.route (j0PtX G m, j0PtY G m) = j).card := hpart
    _ ≤ ∑ _j : Fin B, (6 * C.maxDeg) := Finset.sum_le_sum fun j _ => hstrip j
    _ = 6 * B * C.maxDeg := by simp [Finset.sum_const]; ring

/-- **Theorem 1A (Rational Strips, `S = ∞` Arbitrary Independent Strips):**
On ANY prime-order non-anomalous `j = 0` curve `y² = x³ + b` (`p ≥ 5`, `b ≠ 0`, `n` prime `> 3`,
`n ≠ p`, `n < 2 * p`) with GLV endomorphism `(β * x, y) = lam • P`, EVERY `x³`-only
(`IsGLVNegInvariantRouter`) rational bank `C : FullBitRoutedRatBank p B` solving exact ECDLP obeys
**`n - 1 ≤ 36 * B * C.maxDeg`**! -/
theorem j0_glv_x3_rat_strip_deg_floor {p n lam B : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {b β : ZMod p} (hb : b ≠ 0) (hβ3 : β ^ 3 = 1) {G : (j0AffCurve p b).Point}
    (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    (hn_ne_p : n ≠ p) (hn_lt_2p : n < 2 * p)
    (hlam1 : 1 < lam) (hlamn : lam < n) (hlam_eq : (lam ^ 2 + lam + 1) % n = 0)
    (hglv_G : lam • G = j0GlvEndo hp5 hb β hβ3 G)
    (C : FullBitRoutedRatBank p B)
    (hglv : IsGLVNegInvariantRouter β C.route)
    (hC : ∀ m : ℕ, 1 ≤ m → m < n → C.evalOpt (j0PtX G m) (j0PtY G m) = some (m : ZMod p)) :
    n - 1 ≤ 36 * B * C.maxDeg := by
  classical
  have hn_nz : (n : ZMod p) ≠ 0 := zmod_natCast_ne_zero_of_ne_lt_2p hn3 hn_ne_p hn_lt_2p
  set Ω : Finset ℕ := Finset.Icc 1 (n - 1)
  have hpart : Ω.card = ∑ j : Fin B, (Ω.filter fun m => C.route (j0PtX G m, j0PtY G m) = j).card := by
    have hbi : Ω = Finset.univ.biUnion (fun j : Fin B => Ω.filter fun m => C.route (j0PtX G m, j0PtY G m) = j) := by
      ext m; simp
    conv_lhs => rw [hbi]
    rw [Finset.card_biUnion]
    intro j₁ _ j₂ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro m h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hstrip : ∀ j : Fin B,
      (Ω.filter fun m => C.route (j0PtX G m, j0PtY G m) = j).card ≤ 36 * C.maxDeg := by
    intro j
    set S_j := Ω.filter fun m => C.route (j0PtX G m, j0PtY G m) = j
    by_cases hne : S_j.Nonempty
    · set ND := glvOddOrbitNumDen β (C.num j) (C.den j)
      set N := ND.1
      set D := ND.2
      obtain ⟨hN_odd, hD_even, hN_deg, hD_deg⟩ := glvOddOrbitNumDen_parity_and_deg β (C.num j) (C.den j)
      have hN_le : N.totalDegree ≤ 6 * C.maxDeg :=
        le_trans hN_deg (Nat.mul_le_mul_left 6 (C.branch_maxDeg_le j))
      have hD_le : D.totalDegree ≤ 6 * C.maxDeg :=
        le_trans hD_deg (Nat.mul_le_mul_left 6 (C.branch_maxDeg_le j))
      have hpair_eval : ∀ (m : ℕ), m ∈ S_j →
          MvPolynomial.eval ![j0PtX G m, j0PtY G m] D ≠ 0 ∧
          (MvPolynomial.eval ![j0PtX G m, j0PtY G m] N) ^ 2 =
            (n : ZMod p) ^ 2 * (MvPolynomial.eval ![j0PtX G m, j0PtY G m] D) ^ 2 := by
        intro m hm
        have hmf := Finset.mem_filter.mp hm
        have hmi := Finset.mem_Icc.mp hmf.1
        have hmn : m < n := by omega
        set x := j0PtX G m
        set y := j0PtY G m
        have hrt0 : C.route (x, y) = j := hmf.2
        have hglv_m := j0Pt_glv_coords hp5 hb hβ3 hn_prime hord hlam1 hlamn hglv_G hmi.1 hmn
        set m₁ := (lam * m) % n
        set m₂ := (lam ^ 2 * m) % n
        have hterm : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n) (c : ZMod p),
            j0PtX G k = c * x → j0PtY G k = y → C.route (c * x, y) = j →
            let p1 := MvPolynomial.eval ![c * x, y] (C.num j)
            let p2 := MvPolynomial.eval ![c * x, -y] (C.num j)
            let q1 := MvPolynomial.eval ![c * x, y] (C.den j)
            let q2 := MvPolynomial.eval ![c * x, -y] (C.den j)
            q1 * q2 ≠ 0 ∧ p1 * q2 - p2 * q1 = (2 * (k : ZMod p) - (n : ZMod p)) * (q1 * q2) :=
          fun k hk1 hkn c hxk hyk hrtc => by
            have hpos := (C.evalOpt_eq_some_iff _ _ _).mp (hC k hk1 hkn)
            have hneg := (C.evalOpt_eq_some_iff _ _ _).mp (hC (n - k) (by omega) (by omega))
            obtain ⟨hxn, hyn⟩ := j0Pt_neg_xonly hord hk1 hkn
            rw [hxk, hyk, hrtc] at hpos
            rw [hxn, hyn, hxk, hyk, (hglv.1 (c * x) y).symm, hrtc] at hneg
            refine ⟨mul_ne_zero hpos.1 hneg.1, ?_⟩
            have hsub : MvPolynomial.eval ![c * x, y] (C.num j) / MvPolynomial.eval ![c * x, y] (C.den j) -
                MvPolynomial.eval ![c * x, -y] (C.num j) / MvPolynomial.eval ![c * x, -y] (C.den j) =
                2 * (k : ZMod p) - (n : ZMod p) := by
              rw [hpos.2, hneg.2, Nat.cast_sub (le_of_lt hkn)]; ring
            have hclear : (MvPolynomial.eval ![c * x, y] (C.num j) / MvPolynomial.eval ![c * x, y] (C.den j) -
                MvPolynomial.eval ![c * x, -y] (C.num j) / MvPolynomial.eval ![c * x, -y] (C.den j)) *
                (MvPolynomial.eval ![c * x, y] (C.den j) * MvPolynomial.eval ![c * x, -y] (C.den j)) =
                MvPolynomial.eval ![c * x, y] (C.num j) * MvPolynomial.eval ![c * x, -y] (C.den j) -
                MvPolynomial.eval ![c * x, -y] (C.num j) * MvPolynomial.eval ![c * x, y] (C.den j) := by
              field_simp [hpos.1, hneg.1]
            rw [← hclear, hsub]
        have ht0 := hterm m hmi.1 hmn 1 (by simp [x]) rfl (by simpa using hrt0)
        have ht1 := hterm m₁ hglv_m.1.1 hglv_m.1.2.1 β hglv_m.1.2.2.1 hglv_m.1.2.2.2
          (by rw [hglv.2, hrt0])
        have ht2 := hterm m₂ hglv_m.2.1 hglv_m.2.2.1 (β ^ 2) hglv_m.2.2.2.1 hglv_m.2.2.2.2
          (by rw [hglv.glv_pow x y 2, hrt0])
        simp only [one_mul] at ht0
        have hDeval : MvPolynomial.eval ![x, y] D =
            (MvPolynomial.eval ![x, y] (C.den j) * MvPolynomial.eval ![x, -y] (C.den j)) *
            (MvPolynomial.eval ![β * x, y] (C.den j) * MvPolynomial.eval ![β * x, -y] (C.den j)) *
            (MvPolynomial.eval ![β ^ 2 * x, y] (C.den j) * MvPolynomial.eval ![β ^ 2 * x, -y] (C.den j)) := by
          simp only [D, ND, glvOddOrbitNumDen, map_mul, yNegSubst_eval, glvXSubst_eval]
        have hDne : MvPolynomial.eval ![x, y] D ≠ 0 := by
          rw [hDeval]; exact mul_ne_zero (mul_ne_zero ht0.1 ht1.1) ht2.1
        have hNeval : MvPolynomial.eval ![x, y] N =
            (2 * ((m + m₁ + m₂ : ℕ) : ZMod p) - 3 * (n : ZMod p)) * MvPolynomial.eval ![x, y] D := by
          simp only [N, ND, glvOddOrbitNumDen, map_add, map_mul, map_sub, yNegSubst_eval, glvXSubst_eval]
          rw [ht0.2, ht1.2, ht2.2, hDeval]
          push_cast; ring
        have hdich := (glv_three_point_orbit_sum_dichotomy (p := p) hp5 hn_prime hn3 hlam1 hlamn hlam_eq
          hmi.1 hmn).1
        dsimp only at hdich
        refine ⟨hDne, ?_⟩
        rw [hNeval, mul_pow]
        rcases hdich with h1 | h2
        · rw [h1]; ring
        · rw [h2, Nat.cast_mul, Nat.cast_ofNat]; ring
      obtain ⟨m₀, hm₀⟩ := hne
      have hm₀i := Finset.mem_Icc.mp (Finset.mem_filter.mp hm₀).1
      obtain ⟨hns₀, _⟩ := j0Pt_spec_xonly hord hm₀i.1 (by omega)
      have hcurve₀ : j0PtY G m₀ ^ 2 = j0PtX G m₀ ^ 3 + b := by
        have h1 := hns₀.1
        rw [WeierstrassCurve.Affine.equation_iff, j0_aff_a₁, j0_aff_a₂, j0_aff_a₃, j0_aff_a₄,
          j0_aff_a₆] at h1
        simpa only [zero_mul, add_zero] using h1
      have hD_nz : ¬ IsZeroOnCurve b D := fun h0 =>
        (hpair_eval m₀ hm₀).1 (eval_eq_zero_of_isZeroOnCurve h0 hcurve₀)
      let F : MvPolynomial (Fin 2) (ZMod p) := N ^ 2 - MvPolynomial.C ((n : ZMod p) ^ 2) * D ^ 2
      have hF_nz : ¬ IsZeroOnCurve b F :=
        glv_orbit_sq_sub_n_sq_not_zeroOnCurve hp5 hn_nz N D hN_odd hD_even hD_nz
      have hF_deg : F.totalDegree ≤ 12 * C.maxDeg := by
        have hN2 : (N ^ 2).totalDegree ≤ 12 * C.maxDeg := by
          rw [sq]; exact le_trans (MvPolynomial.totalDegree_mul N N) (by omega)
        have hDsq : (D ^ 2).totalDegree ≤ 12 * C.maxDeg := by
          rw [sq]; exact le_trans (MvPolynomial.totalDegree_mul D D) (by omega)
        have hD2 : (MvPolynomial.C ((n : ZMod p) ^ 2) * D ^ 2).totalDegree ≤ 12 * C.maxDeg :=
          le_trans (MvPolynomial.totalDegree_mul _ _)
            (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hDsq)
        exact le_trans (MvPolynomial.totalDegree_sub _ _) (max_le hN2 hD2)
      have hsub : S_j ⊆ Ω.filter (fun m => MvPolynomial.eval ![j0PtX G m, j0PtY G m] F = 0) := by
        intro m hm
        refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1, ?_⟩
        dsimp only [F]
        simp only [map_sub, map_pow, map_mul, MvPolynomial.eval_C, (hpair_eval m hm).2, sub_self]
      have hbez := j0_poly_zeros_card_le hp5 hn_prime hn3 hord F hF_nz
      calc S_j.card ≤ (Ω.filter fun m => MvPolynomial.eval ![j0PtX G m, j0PtY G m] F = 0).card :=
            Finset.card_le_card hsub
        _ ≤ 3 * F.totalDegree := hbez
        _ ≤ 3 * (12 * C.maxDeg) := Nat.mul_le_mul_left 3 hF_deg
        _ = 36 * C.maxDeg := by ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.card_empty]
      exact Nat.zero_le _
  have hcard : Ω.card = n - 1 := by rw [Nat.card_Icc]; simp
  calc n - 1 = Ω.card := hcard.symm
    _ = ∑ j : Fin B, (Ω.filter fun m => C.route (j0PtX G m, j0PtY G m) = j).card := hpart
    _ ≤ ∑ _j : Fin B, (36 * C.maxDeg) := Finset.sum_le_sum fun j _ => hstrip j
    _ = 36 * B * C.maxDeg := by simp [Finset.sum_const]; ring

/-- **Bitcoin `secp256k1` Concrete GLV+Negation (`x³`-Only) Arbitrary-Combiner Flagship (`B = 2^160`, `S = ∞`!):**
For ANY `x³`-only circuit with `B = 2 ^ 160` completely independent strip formulas (ZERO shared-wire
restriction `S = ∞`, ZERO pooled offsets):
1. **Rational `FullBitRoutedRatCircuit`:** **`2 ^ 90 < C.maxDeg ∧ 91 ≤ C.maxDepth`**!
2. **Polynomial `FullBitRoutedPolyBank`:** **`2 ^ 93 < C.maxDeg`** (hence depth `≥ 94` for any
   expression circuit whose branch degrees satisfy `C.maxDeg ≤ 2 ^ depth`)! -/
theorem secp256k1_glv_x3_arbitrary_combiner_B2pow160 :
    (∀ C : FullBitRoutedRatCircuit Secp256k1.p (2 ^ 160),
      IsGLVNegInvariantRouter (Secp256k1.beta : ZMod Secp256k1.p) C.route →
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        C.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      2 ^ 90 < C.maxDeg ∧ 91 ≤ C.maxDepth) ∧
    (∀ C : FullBitRoutedPolyBank Secp256k1.p (2 ^ 160),
      IsGLVNegInvariantRouter (Secp256k1.beta : ZMod Secp256k1.p) C.route →
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        C.eval (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = (m : ZMod Secp256k1.p)) →
      2 ^ 93 < C.maxDeg ∧ ∀ depth : ℕ, C.maxDeg ≤ 2 ^ depth → 94 ≤ depth) := by
  have hβ3_nat : Secp256k1.beta ^ 3 % Secp256k1.p = 1 % Secp256k1.p := by decide
  have hβ3 : (Secp256k1.beta : ZMod Secp256k1.p) ^ 3 = 1 := by
    simpa only [Nat.cast_pow, Nat.cast_one] using zmod_natCast_eq_of_mod_eq hβ3_nat
  have hglv_G : Secp256k1.lam • Secp256k1.G =
      j0GlvEndo (b := (7 : ZMod Secp256k1.p)) (by decide) secp256k1_b7_ne_zero
        (Secp256k1.beta : ZMod Secp256k1.p) hβ3 Secp256k1.G := by
    rw [Secp256k1.glv_on_G]; rfl
  constructor
  · intro C hglv hC
    have hbank : ∀ m, 1 ≤ m → m < Secp256k1.n →
        C.toBank.evalOpt (j0PtX (b := 7) Secp256k1.G m) (j0PtY (b := 7) Secp256k1.G m) =
          some (m : ZMod Secp256k1.p) := fun m hm1 hmn => by
      rcases secp256k1_j0Pt_eq_pt hm1 hmn with ⟨hx, hy⟩
      rw [hx, hy]
      exact C.toBank_evalOpt (hC m hm1 hmn)
    have hb := j0_glv_x3_rat_strip_deg_floor (p := Secp256k1.p) (n := Secp256k1.n)
      (lam := Secp256k1.lam) (B := 2 ^ 160) (b := 7) (β := (Secp256k1.beta : ZMod Secp256k1.p))
      (by decide) secp256k1_b7_ne_zero hβ3 Secp256k1.n_prime (by decide) secp256k1_addOrderOf_G
      Secp256k1.n_ne_p (by decide) (by decide) (by decide) (by decide) hglv_G C.toBank hglv hbank
    rw [C.toBank_maxDeg] at hb
    have hdeg : 2 ^ 90 < C.maxDeg := by
      by_contra hle
      push Not at hle
      have hmul : 36 * 2 ^ 160 * C.maxDeg ≤ 36 * 2 ^ 160 * 2 ^ 90 := Nat.mul_le_mul_left _ hle
      have hnum : 36 * 2 ^ 160 * 2 ^ 90 < Secp256k1.n - 1 := by decide
      omega
    have hdep : 91 ≤ C.maxDepth := by
      by_contra hlt
      push Not at hlt
      have hpow : 2 ^ C.maxDepth ≤ 2 ^ 90 := Nat.pow_le_pow_right (by decide) (by omega)
      have hle := C.maxDeg_le_two_pow_maxDepth
      omega
    exact ⟨hdeg, hdep⟩
  · intro C hglv hC
    have hC' : ∀ m, 1 ≤ m → m < Secp256k1.n →
        C.eval (j0PtX (b := 7) Secp256k1.G m) (j0PtY (b := 7) Secp256k1.G m) =
          (m : ZMod Secp256k1.p) := fun m hm1 hmn => by
      rcases secp256k1_j0Pt_eq_pt hm1 hmn with ⟨hx, hy⟩
      rw [hx, hy]
      exact hC m hm1 hmn
    have hb := j0_glv_x3_poly_strip_deg_floor (p := Secp256k1.p) (n := Secp256k1.n)
      (lam := Secp256k1.lam) (B := 2 ^ 160) (b := 7) (β := (Secp256k1.beta : ZMod Secp256k1.p))
      (by decide) secp256k1_b7_ne_zero hβ3 Secp256k1.n_prime (by decide) secp256k1_addOrderOf_G
      Secp256k1.n_ne_p (by decide) (by decide) (by decide) (by decide) hglv_G C hglv hC'
    have hdeg : 2 ^ 93 < C.maxDeg := by
      by_contra hle
      push Not at hle
      have hmul : 6 * 2 ^ 160 * C.maxDeg ≤ 6 * 2 ^ 160 * 2 ^ 93 := Nat.mul_le_mul_left _ hle
      have hnum : 6 * 2 ^ 160 * 2 ^ 93 < Secp256k1.n - 1 := by decide
      omega
    refine ⟨hdeg, fun depth hdepth => ?_⟩
    by_contra hlt
    push Not at hlt
    have hpow : 2 ^ depth ≤ 2 ^ 93 := Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-- **All-Five 384-Bit `secp384k1` Concrete GLV+Negation (`x³`-Only) Arbitrary-Combiner Flagship (`B = 2^160`, `S = ∞`!):**
Across ALL FIVE candidates in `Secp384k1CurveFloor.allSecp384k1Candidates` (given primality of
`c.p` and `c.n` and a prime-order generator `G` with GLV eigenvalue `lam`):
1. **Rational `FullBitRoutedRatCircuit`:** **`2 ^ 218 < C.maxDeg ∧ 219 ≤ C.maxDepth`**!
2. **Polynomial `FullBitRoutedPolyBank`:** **`2 ^ 221 < C.maxDeg`** (depth `≥ 222`)! -/
theorem secp384k1_glv_x3_arbitrary_combiner_B2pow160
    (c : J0CurveParams) (hc : c ∈ allSecp384k1Candidates)
    [hp : Fact c.p.Prime] [hn : Fact c.n.Prime]
    (G : (j0AffCurve c.p (c.b : ZMod c.p)).Point) (hG_ne : G ≠ 0) (hG_ord : c.n • G = 0)
    (g : GLVParams) (hg : GLVCubeRootValid c g)
    (hlam1 : 1 < g.lam) (hlamn : g.lam < c.n)
    (hglv_G : g.lam • G =
      j0GlvEndo (secp384k1_candidate_core_params c hc).1
        (fun h0 => (secp384k1_candidate_core_params c hc).2.1
          (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff c.b c.p).mp h0)))
        (g.beta : ZMod c.p) hg.2.2.1.1 G) :
    (∀ C : FullBitRoutedRatCircuit c.p (2 ^ 160),
      IsGLVNegInvariantRouter (g.beta : ZMod c.p) C.route →
      (∀ m, 1 ≤ m → m < c.n → C.evalOpt (j0PtX G m) (j0PtY G m) = some (m : ZMod c.p)) →
      2 ^ 218 < C.maxDeg ∧ 219 ≤ C.maxDepth) ∧
    (∀ C : FullBitRoutedPolyBank c.p (2 ^ 160),
      IsGLVNegInvariantRouter (g.beta : ZMod c.p) C.route →
      (∀ m, 1 ≤ m → m < c.n → C.eval (j0PtX G m) (j0PtY G m) = (m : ZMod c.p)) →
      2 ^ 221 < C.maxDeg ∧ ∀ depth : ℕ, C.maxDeg ≤ 2 ^ depth → 222 ≤ depth) := by
  have hord : addOrderOf G = c.n := by
    have hdvd : addOrderOf G ∣ c.n := addOrderOf_dvd_of_nsmul_eq_zero hG_ord
    rcases hn.out.eq_one_or_self_of_dvd _ hdvd with h1 | heq
    · exact absurd (AddMonoid.addOrderOf_eq_one_iff.mp h1) hG_ne
    · exact heq
  have hpar := secp384k1_candidate_core_params c hc
  have hb_ne : (c.b : ZMod c.p) ≠ 0 := fun h0 =>
    hpar.2.1 (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff c.b c.p).mp h0))
  have hnum_rat : 36 * 2 ^ 160 * 2 ^ 218 < c.n - 1 := by
    simp only [allSecp384k1Candidates, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide
  have hnum_poly : 6 * 2 ^ 160 * 2 ^ 221 < c.n - 1 := by
    simp only [allSecp384k1Candidates, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide
  constructor
  · intro C hglv hC
    have hbank : ∀ m, 1 ≤ m → m < c.n →
        C.toBank.evalOpt (j0PtX G m) (j0PtY G m) = some (m : ZMod c.p) := fun m hm1 hmn =>
      C.toBank_evalOpt (hC m hm1 hmn)
    have hb := j0_glv_x3_rat_strip_deg_floor hpar.1 hb_ne hg.2.2.1.1 hn.out hpar.2.2.1 hord
      hpar.2.2.2.1 hpar.2.2.2.2 hlam1 hlamn hg.2.1.2.2 hglv_G C.toBank hglv hbank
    rw [C.toBank_maxDeg] at hb
    have hdeg : 2 ^ 218 < C.maxDeg := by
      by_contra hle; push Not at hle
      have hmul : 36 * 2 ^ 160 * C.maxDeg ≤ 36 * 2 ^ 160 * 2 ^ 218 := Nat.mul_le_mul_left _ hle
      omega
    have hdep : 219 ≤ C.maxDepth := by
      by_contra hlt; push Not at hlt
      have hpow : 2 ^ C.maxDepth ≤ 2 ^ 218 := Nat.pow_le_pow_right (by decide) (by omega)
      have hle := C.maxDeg_le_two_pow_maxDepth
      omega
    exact ⟨hdeg, hdep⟩
  · intro C hglv hC
    have hb := j0_glv_x3_poly_strip_deg_floor hpar.1 hb_ne hg.2.2.1.1 hn.out hpar.2.2.1 hord
      hpar.2.2.2.1 hpar.2.2.2.2 hlam1 hlamn hg.2.1.2.2 hglv_G C hglv hC
    have hdeg : 2 ^ 221 < C.maxDeg := by
      by_contra hle; push Not at hle
      have hmul : 6 * 2 ^ 160 * C.maxDeg ≤ 6 * 2 ^ 160 * 2 ^ 221 := Nat.mul_le_mul_left _ hle
      omega
    refine ⟨hdeg, fun depth hdepth => ?_⟩
    by_contra hlt; push Not at hlt
    have hpow : 2 ^ depth ≤ 2 ^ 221 := Nat.pow_le_pow_right (by decide) (by omega)
    omega

end Section2ArbitraryCombinerFloors

/-! ## Section 3: Paul's Anomalous `n = p` Loophole Test -/

section Section3AnomalousLoopholeTest

/-- **Paul's Anomalous `n = p` Loophole Test (`glv_x3_anomalous_n_eq_p_collapse`):**
On EVERY anomalous `j = 0` curve (`n = p`, prime `p ≥ 5`, GLV eigenvalue `1 < lam < p` with
`(lam ^ 2 + lam + 1) % p = 0`):
1. `(n : ZMod p) ^ 2 = 0` identically;
2. The 6-point odd-GLV orbit sum `H(k) := 2 * (k + (lam * k) % p + (lam ^ 2 * k) % p) - 3 * p`
   vanishes IDENTICALLY modulo `p` for EVERY `1 ≤ k < p`, and `H(k) ^ 2 = (n : ZMod p) ^ 2 = 0`;
3. Concrete verification on the anomalous `j = 0` curve `y² = x³ + 2` over `𝔽_61`
   (`p = n = 61, β = 13, λ = 47`). -/
theorem glv_x3_anomalous_n_eq_p_collapse :
    (∀ {p lam : ℕ} [Fact p.Prime], 5 ≤ p → 1 < lam → lam < p → (lam ^ 2 + lam + 1) % p = 0 →
      ((p : ZMod p) ^ 2 = 0) ∧
      ∀ k : ℕ, 1 ≤ k → k < p →
        let H : ZMod p :=
          2 * ((k + (lam * k) % p + (lam ^ 2 * k) % p : ℕ) : ZMod p) - 3 * (p : ZMod p)
        H = 0 ∧ H ^ 2 = (p : ZMod p) ^ 2) ∧
    (Nat.Prime 61 ∧ (13 ^ 2 + 13 + 1) % 61 = 0 ∧ (47 ^ 2 + 47 + 1) % 61 = 0 ∧
      ∀ k : ℕ, 1 ≤ k → k < 61 →
        (2 * ((k + (47 * k) % 61 + (47 ^ 2 * k) % 61 : ℕ) : ZMod 61) - 3 * (61 : ZMod 61)) = 0) := by
  have hgen : ∀ {p lam : ℕ} [hp : Fact p.Prime],
      5 ≤ p → 1 < lam → lam < p → (lam ^ 2 + lam + 1) % p = 0 →
      ((p : ZMod p) ^ 2 = 0) ∧
      ∀ k : ℕ, 1 ≤ k → k < p →
        let H : ZMod p :=
          2 * ((k + (lam * k) % p + (lam ^ 2 * k) % p : ℕ) : ZMod p) - 3 * (p : ZMod p)
        H = 0 ∧ H ^ 2 = (p : ZMod p) ^ 2 := by
    intro p lam hp hp5 hlam1 hlamp hlam_eq
    refine ⟨by simp, fun k hk1 hkp => ?_⟩
    have hS0 := (glv_three_point_orbit_sum_dichotomy (p := p) (n := p) hp5 hp.out (by omega)
      hlam1 hlamp hlam_eq hk1 hkp).2.2.2 rfl
    dsimp only at hS0 ⊢
    rw [hS0, ZMod.natCast_self]
    simp
  refine ⟨fun hp5 hlam1 hlamp hlam_eq => hgen hp5 hlam1 hlamp hlam_eq, ?_⟩
  have h61 : Fact (Nat.Prime 61) := ⟨by decide⟩
  exact ⟨by decide, by decide, by decide, fun k hk1 hk61 =>
    ((@hgen 61 47 h61 (by decide) (by decide) (by decide) (by decide)).2 k hk1 hk61).1⟩

end Section3AnomalousLoopholeTest

/-! ## Section 4: Exact Shift-Tuple Pooling Counting Obstruction (`n / B ^ (S + 1)`) -/

section Section4ShiftTuplePoolingObstruction

/-- Number of elements `x : ZMod N` whose `(S + 2)`-tuple `{x, x + δ 0, ..., x + δ S}` all land in
the same router strip `route x`. -/
def shiftTupleHits {N B S : ℕ} [NeZero N] (route : ZMod N → Fin B) (δ : Fin (S + 1) → ZMod N) : ℕ :=
  (Finset.univ.filter fun x : ZMod N => ∀ i : Fin (S + 1), route (x + δ i) = route x).card

/-- Strip cardinality `M_b = #{x : ZMod N | route x = b}`. -/
def stripCard {N B : ℕ} [NeZero N] (route : ZMod N → Fin B) (b : Fin B) : ℕ :=
  (Finset.univ.filter fun x : ZMod N => route x = b).card

/-- **Exact Shift-Tuple Pooling Double-Counting Identity (`shift_tuple_pooling_exact_double_count`):**
For ANY `N ≥ 1`, ANY `B`, ANY `S`, and ANY router `route : ZMod N → Fin B`:
`∑ δ : Fin (S + 1) → ZMod N, shiftTupleHits route δ = ∑ b : Fin B, (stripCard route b) ^ (S + 2)`. -/
theorem shift_tuple_pooling_exact_double_count {N B S : ℕ} [NeZero N]
    (route : ZMod N → Fin B) :
    ∑ δ : Fin (S + 1) → ZMod N, shiftTupleHits route δ =
      ∑ b : Fin B, (stripCard route b) ^ (S + 2) := by
  classical
  have hlhs : (∑ δ : Fin (S + 1) → ZMod N, shiftTupleHits route δ) =
      ∑ x : ZMod N, (Finset.univ.filter fun δ : Fin (S + 1) → ZMod N =>
        ∀ i : Fin (S + 1), route (x + δ i) = route x).card := by
    simp_rw [shiftTupleHits, Finset.card_filter]
    exact Finset.sum_comm
  rw [hlhs]
  have hfiber : ∀ x : ZMod N,
      (Finset.univ.filter fun δ : Fin (S + 1) → ZMod N =>
        ∀ i : Fin (S + 1), route (x + δ i) = route x).card =
      (stripCard route (route x)) ^ (S + 1) := by
    intro x
    set Sb : Finset (ZMod N) := Finset.univ.filter fun y : ZMod N => route y = route x
    have hbij : (Finset.univ.filter fun δ : Fin (S + 1) → ZMod N =>
        ∀ i : Fin (S + 1), route (x + δ i) = route x).card =
        (Fintype.piFinset fun _ : Fin (S + 1) => Sb).card := by
      refine Finset.card_bij (fun δ _ i => x + δ i) ?_ ?_ ?_
      · intro δ hδ
        rw [Fintype.mem_piFinset]
        intro i
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hδ).2 i⟩
      · intro δ₁ _ δ₂ _ heq
        funext i
        exact add_left_cancel (congrFun heq i)
      · intro f hf
        refine ⟨fun i => f i - x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩, ?_⟩
        · rw [add_sub_cancel]
          exact (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hf i)).2
        · funext i; exact add_sub_cancel x (f i)
    rw [hbij, Fintype.card_piFinset]
    simp [Sb, stripCard]
  simp_rw [hfiber]
  have hpart : (∑ x : ZMod N, (stripCard route (route x)) ^ (S + 1)) =
      ∑ b : Fin B, ∑ x ∈ Finset.univ.filter (fun x : ZMod N => route x = b),
        (stripCard route (route x)) ^ (S + 1) := by
    have hbi : (Finset.univ : Finset (ZMod N)) =
        Finset.univ.biUnion (fun b : Fin B => Finset.univ.filter fun x : ZMod N => route x = b) := by
      ext x; simp
    conv_lhs => rw [hbi]
    rw [Finset.sum_biUnion]
    intro b₁ _ b₂ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hpart]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hcongr : (∑ x ∈ Finset.univ.filter (fun x : ZMod N => route x = b),
      (stripCard route (route x)) ^ (S + 1)) =
      ∑ _x ∈ Finset.univ.filter (fun x : ZMod N => route x = b), (stripCard route b) ^ (S + 1) :=
    Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
  rw [hcongr, Finset.sum_const, smul_eq_mul]
  have hcard : (Finset.univ.filter fun x : ZMod N => route x = b).card = stripCard route b := rfl
  rw [hcard, ← pow_succ']

/-- **Exact Shift-Tuple Pooling Wall (`N / B ^ (S + 1)`):**
If a router `route : ZMod N → Fin B` is balanced (`∀ b, stripCard route b ≤ M`, e.g. `M = N / B`
when `B ∣ N`), then the average number of same-strip `(S + 2)`-tuple hits across all `N ^ (S + 1)`
shift tuples satisfies:
* `avg ≤ B * M ^ (S + 2) / N ^ (S + 1)`, and
* for exact balance `B * M = N`, `avg ≤ N / B ^ (S + 1)` (collapsing strictly below `1` as soon as
  `N < B ^ (S + 1)`, e.g. `Secp256k1.n < (2 ^ 160) ^ 2` at `S = 1`)! -/
theorem shift_tuple_pooling_avg_le {N B S M : ℕ} [NeZero N] (hN : 0 < N)
    (route : ZMod N → Fin B) (hbal : ∀ b : Fin B, stripCard route b ≤ M) :
    ((∑ δ : Fin (S + 1) → ZMod N, shiftTupleHits route δ : ℕ) : ℝ) / ((N : ℝ) ^ (S + 1)) ≤
      (B : ℝ) * (M : ℝ) ^ (S + 2) / ((N : ℝ) ^ (S + 1)) ∧
    (B * M = N → 0 < B →
      ((∑ δ : Fin (S + 1) → ZMod N, shiftTupleHits route δ : ℕ) : ℝ) / ((N : ℝ) ^ (S + 1)) ≤
        (N : ℝ) / ((B : ℝ) ^ (S + 1))) ∧
    (Secp256k1.n < (2 ^ 160) ^ (1 + 1)) := by
  have hsum_le : ∑ δ : Fin (S + 1) → ZMod N, shiftTupleHits route δ ≤ B * M ^ (S + 2) := by
    rw [shift_tuple_pooling_exact_double_count]
    calc ∑ b : Fin B, (stripCard route b) ^ (S + 2)
        ≤ ∑ _b : Fin B, M ^ (S + 2) := Finset.sum_le_sum fun b _ => Nat.pow_le_pow_left (hbal b) _
      _ = B * M ^ (S + 2) := by simp [Finset.sum_const]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h1 : ((∑ δ : Fin (S + 1) → ZMod N, shiftTupleHits route δ : ℕ) : ℝ) / ((N : ℝ) ^ (S + 1)) ≤
      (B : ℝ) * (M : ℝ) ^ (S + 2) / ((N : ℝ) ^ (S + 1)) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast hsum_le
  refine ⟨h1, ?_, by decide⟩
  intro hBM hBpos
  refine h1.trans_eq ?_
  have hBM_R : (B : ℝ) * (M : ℝ) = (N : ℝ) := by exact_mod_cast hBM
  have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hBpos)
  have hM_eq : (M : ℝ) = (N : ℝ) / (B : ℝ) := eq_div_of_mul_eq hBne (by linarith)
  rw [hM_eq, div_pow]
  field_simp [hBne, hNpos.ne']
  rw [pow_succ, pow_succ]
  ring

end Section4ShiftTuplePoolingObstruction

end RhoFloor.GLVX3ErasureAndPluckerFloor
