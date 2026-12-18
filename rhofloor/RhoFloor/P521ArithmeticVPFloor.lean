module

public import RhoFloor.BitcoinPQShrincsVsP521Floor
public import RhoFloor.P521UnconditionalECPP
public import RhoFloor.P521SchnorrAGMForkingSecurity
public import RhoFloor.P521GGMAndHardCoreSecurity
public import RhoFloor.ArithmeticVPFloor
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Data.Finset.Interval

/-!
# Unconditional General Arithmetic-Circuit (Border SLP) Floors & Honest Degree/MC Ceilings on Literal `NIST P-521`

This self-contained, 0-`sorry`, 0-`native_decide` Lean 4 module (all headline theorems strictly
within `[propext, Classical.choice, Quot.sound]`, zero custom axioms, **100% unconditional**)
lifts the Strassen border arithmetic-circuit track from `secp256k1` to **literal `NIST P-521`**
(`y² = x³ - 3x + p521_b` over `𝔽_{p521}`, `p521_p = 2^521 - 1`), and proves the exact method
ceilings that establish why `log`-degree arguments stop at `Θ(log n)`:

1. **Exact `a = -3` Rational Doubling on Literal `NIST P-521` (`p521_double_coords`):**
   Using `h(x) = x³ - 3x + b`, `h'(x) = 3x² - 3`, `f(x) = h'(x)² - 8x h(x)`, and
   `u(x) = h'(x)(4x h(x) - f(x)) - 8 h(x)²`, with 3-line Bézout coprimality `IsCoprime h h'`
   from `36 - 9 b² ≠ 0` in `ZMod p521_p`.
2. **Unconditional Exponential Interpolation-Degree Floors on Literal `NIST P-521`:**
   * `p521_exact_poly_degree_ge`: every `P ∈ 𝔽_{p521}[X, Y]` computing exact `NIST P-521` ECDLP
     on `1 ≤ k < p521_n` satisfies `p521_n ≤ 24 * P.totalDegree + 31`, hence **`2 ^ 516 < P.totalDegree`**.
   * `p521_partial_poly_degree_ge`: even agreeing on `≥ 7/8` of nonzero scalars forces
     `p521_n ≤ 96 * P.totalDegree + 128`, hence **`2 ^ 514 < P.totalDegree`**.
3. **Unconditional Border Arithmetic-Circuit (`ValiantCircuit`) Floors (`mulSize` & `mulDepth`):**
   * `p521_exact_ecdlp_border_floor`: ANY unrestricted border arithmetic SLP over `𝔽_{p521}`
     (arbitrary depth, arbitrary fan-out, free additions/subtractions/constants) computing exact
     `NIST P-521` ECDLP requires **`517 ≤ c.mulSize ∧ 517 ≤ c.mulDepth`**.
   * `p521_seven_eighths_ecdlp_border_floor`: even `7/8`-agreement requires
     **`515 ≤ c.mulSize ∧ 515 ≤ c.mulDepth`**.
4. **Honest Method Ceilings & `𝔽₂` Multiplicative-Complexity Obstruction:**
   * `p521_exact_interpolant_degree_ceiling`: constructs an explicit exact interpolant
     `P(X, Y) = (n/2) + Y · B(X)` via Lagrange interpolation with **`P.totalDegree ≤ (p521_n - 1) / 2 < 2 ^ 520`**,
     proving NO Strassen degree argument can ever certify `mulSize > 520` on `NIST P-521`!
   * `p521_and_secp256k1_lsb_support_even`: numeric parity check `n ≡ 1 (mod 8)` showing
     `⌈((n - 1) / 2) / 2⌉` is even on both curves.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

namespace RhoFloor.P521ArithmeticVPFloor

open RhoFloor.BitcoinPQShrincsVsP521Floor
open RhoFloor.P521UnconditionalECPP
open RhoFloor.P521SchnorrAGMForkingSecurity
open RhoFloor.P521GGMAndHardCoreSecurity
open RhoFloor.ArithmeticVPFloor
open scoped Polynomial

/-! ## 1. Field & Curve Arithmetic Helpers for Literal `NIST P-521` (`a = -3`) -/

private theorem two_ne_zero_p521 : (2 : ZMod p521_p) ≠ 0 := by decide

private theorem bezout_const_ne_zero_p521 :
    (36 - 9 * (p521_b : ZMod p521_p) ^ 2 : ZMod p521_p) ≠ 0 := by decide

private theorem p521_n_lt_p : p521_n < p521_p := by decide

/-- Non-anomalous key fact: `(p521_n : ZMod p521_p) ≠ 0` because `0 < p521_n < p521_p`. -/
theorem p521_n_ne_zero_mod_p : (p521_n : ZMod p521_p) ≠ 0 := by
  intro h
  have hdvd : p521_p ∣ p521_n := (ZMod.natCast_eq_zero_iff p521_n p521_p).mp h
  have hle : p521_p ≤ p521_n := Nat.le_of_dvd p521_n_prime.pos hdvd
  have hlt : p521_n < p521_p := p521_n_lt_p
  omega

private theorem p521_a₁ : p521_affCurve.a₁ = 0 := rfl
private theorem p521_a₂ : p521_affCurve.a₂ = 0 := rfl
private theorem p521_a₃ : p521_affCurve.a₃ = 0 := rfl
private theorem p521_a₄ : p521_affCurve.a₄ = (-3 : ZMod p521_p) := rfl
private theorem p521_a₆ : p521_affCurve.a₆ = (p521_b : ZMod p521_p) := rfl

private theorem p521_negY (x y : ZMod p521_p) : p521_affCurve.negY x y = -y := by
  simp [WeierstrassCurve.Affine.negY, p521_a₁, p521_a₃]

private theorem p521_equation_iff (x y : ZMod p521_p) :
    p521_affCurve.Equation x y ↔ y ^ 2 = x ^ 3 - 3 * x + (p521_b : ZMod p521_p) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [p521_a₁, p521_a₂, p521_a₃, p521_a₄, p521_a₆]
  constructor <;> intro h <;> linear_combination h

/-! ## 2. Exact Rational Doubling Formulas on `NIST P-521` (`y² = x³ - 3x + b`) -/

def hVal (x : ZMod p521_p) : ZMod p521_p := x ^ 3 - 3 * x + (p521_b : ZMod p521_p)
def hpVal (x : ZMod p521_p) : ZMod p521_p := 3 * x ^ 2 - 3
def fVal (x : ZMod p521_p) : ZMod p521_p := hpVal x ^ 2 - 8 * x * hVal x
def uVal (x : ZMod p521_p) : ZMod p521_p :=
  hpVal x * (4 * x * hVal x - fVal x) - 8 * hVal x ^ 2

/-- Exact rational doubling formula on literal `NIST P-521` (`y² = x³ - 3x + b`):
for every affine point `(x, y)` with `y ≠ 0`, `2 • P = (fVal x / (4 hVal x), y * uVal x / (8 hVal x²))`. -/
theorem p521_double_coords {x y : ZMod p521_p} (hns : p521_affCurve.Nonsingular x y) (hy : y ≠ 0) :
    ∃ hns₂ : p521_affCurve.Nonsingular
      (fVal x / (4 * hVal x))
      (y * (uVal x / (8 * hVal x ^ 2))),
      (2 : ℕ) • WeierstrassCurve.Affine.Point.some x y hns =
        WeierstrassCurve.Affine.Point.some
          (fVal x / (4 * hVal x))
          (y * (uVal x / (8 * hVal x ^ 2)))
          hns₂ := by
  have heq : y ^ 2 = hVal x := (p521_equation_iff x y).mp hns.1
  have h2 : (2 : ZMod p521_p) ≠ 0 := two_ne_zero_p521
  have hy_neg : y ≠ p521_affCurve.negY x y := by
    rw [p521_negY]
    intro h
    have : 2 * y = 0 := by linear_combination h
    exact (mul_ne_zero h2 hy) this
  have hh_ne : hVal x ≠ 0 := heq ▸ pow_ne_zero 2 hy
  have h2y : 2 * y ≠ 0 := mul_ne_zero h2 hy
  have h4h : 4 * hVal x ≠ 0 :=
    mul_ne_zero (show (2 : ZMod p521_p) * 2 ≠ 0 from mul_ne_zero h2 h2) hh_ne
  have h8h2 : 8 * hVal x ^ 2 ≠ 0 :=
    mul_ne_zero (show (2 : ZMod p521_p) ^ 3 ≠ 0 from pow_ne_zero 3 h2) (pow_ne_zero 2 hh_ne)
  have hadd : (2 : ℕ) • WeierstrassCurve.Affine.Point.some x y hns =
      WeierstrassCurve.Affine.Point.some
        (p521_affCurve.addX x x (p521_affCurve.slope x x y y))
        (p521_affCurve.addY x x y (p521_affCurve.slope x x y y))
        (p521_affCurve.nonsingular_add hns hns (fun h => hy_neg h.2)) := by
    rw [two_nsmul, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_neg]
  have hsl : p521_affCurve.slope x x y y = hpVal x / (2 * y) := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_neg, p521_negY, p521_a₁, p521_a₂, p521_a₄]
    unfold hpVal
    exact congrArg₂ (· / ·) (by ring) (by ring)
  have hx₂ : p521_affCurve.addX x x (p521_affCurve.slope x x y y) = fVal x / (4 * hVal x) := by
    rw [hsl, WeierstrassCurve.Affine.addX, p521_a₁, p521_a₂]
    apply mul_right_cancel₀ h4h
    rw [div_mul_cancel₀ _ h4h]
    have hsq : (hpVal x / (2 * y)) ^ 2 * (4 * hVal x) = hpVal x ^ 2 := by
      rw [← heq, div_pow]
      have h4y2 : (2 * y) ^ 2 = 4 * y ^ 2 := by ring
      rw [← h4y2, div_mul_cancel₀ _ (pow_ne_zero 2 h2y)]
    unfold fVal
    simp only [zero_mul, add_zero, sub_zero, sub_mul, hsq]
    ring
  have hy₂ : p521_affCurve.addY x x y (p521_affCurve.slope x x y y) =
      y * (uVal x / (8 * hVal x ^ 2)) := by
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, p521_negY, hx₂, hsl]
    apply mul_right_cancel₀ h8h2
    rw [mul_assoc, div_mul_cancel₀ _ h8h2]
    have h4x₂ : fVal x / (4 * hVal x) * (4 * hVal x) = fVal x := div_mul_cancel₀ _ h4h
    have hterm : hpVal x / (2 * y) * (fVal x / (4 * hVal x) - x) * (8 * hVal x ^ 2) =
        hpVal x * y * (fVal x - 4 * x * hVal x) := by
      have h8 : 8 * hVal x ^ 2 = (2 * y) * y * (4 * hVal x) := by
        linear_combination -8 * hVal x * heq
      rw [h8]
      have hdiv1 : hpVal x / (2 * y) * (2 * y) = hpVal x := div_mul_cancel₀ _ h2y
      calc hpVal x / (2 * y) * (fVal x / (4 * hVal x) - x) * (2 * y * y * (4 * hVal x))
          = (hpVal x / (2 * y) * (2 * y)) * y *
              ((fVal x / (4 * hVal x) * (4 * hVal x)) - x * (4 * hVal x)) := by ring
        _ = hpVal x * y * (fVal x - 4 * x * hVal x) := by rw [hdiv1, h4x₂]; ring
    unfold uVal
    linear_combination -hterm
  have hns₂ : p521_affCurve.Nonsingular (fVal x / (4 * hVal x)) (y * (uVal x / (8 * hVal x ^ 2))) := by
    rw [← hx₂, ← hy₂]
    exact p521_affCurve.nonsingular_add hns hns (fun h => hy_neg h.2)
  refine ⟨hns₂, ?_⟩
  rw [hadd]
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  exact ⟨hx₂, hy₂⟩

/-! ## 3. Canonical Affine Coordinates `(pt521X k, pt521Y k)` of `k • p521_G` -/

/-- `X`-coordinate of `k • p521_G` on `NIST P-521` (and `0` if `k • p521_G = 0`). -/
noncomputable def pt521X (k : ℕ) : ZMod p521_p :=
  match k • p521_G with
  | 0 => 0
  | .some x _ _ => x

/-- `Y`-coordinate of `k • p521_G` on `NIST P-521` (and `0` if `k • p521_G = 0`). -/
noncomputable def pt521Y (k : ℕ) : ZMod p521_p :=
  match k • p521_G with
  | 0 => 0
  | .some _ y _ => y

private theorem p521_nsmul_G_ne_zero {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < p521_n) :
    k • p521_G ≠ 0 := by
  have : NeZero p521_n := ⟨p521_n_prime.ne_zero⟩
  intro h0
  have hzm : zmodSMul p521_n (k : ZMod p521_n) p521_G = zmodSMul p521_n (0 : ZMod p521_n) p521_G := by
    unfold zmodSMul
    rw [ZMod.val_natCast_of_lt hkn, ZMod.val_zero, zero_nsmul]
    exact h0
  have hk0 : (k : ZMod p521_n) = 0 := p521_zmodSMul_G_injective hzm
  have hdvd : p521_n ∣ k := (ZMod.natCast_eq_zero_iff k p521_n).mp hk0
  have hle : p521_n ≤ k := Nat.le_of_dvd (by omega) hdvd
  omega

/-- Every `k • p521_G` (`1 ≤ k < p521_n`) is affine `(pt521X k, pt521Y k)` with `pt521Y k ≠ 0`. -/
theorem pt521_spec {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < p521_n) :
    ∃ hns : p521_affCurve.Nonsingular (pt521X k) (pt521Y k),
      k • p521_G = WeierstrassCurve.Affine.Point.some (pt521X k) (pt521Y k) hns ∧
      pt521Y k ≠ 0 ∧ (pt521Y k) ^ 2 = hVal (pt521X k) := by
  have : NeZero p521_n := ⟨p521_n_prime.ne_zero⟩
  have hne : k • p521_G ≠ 0 := p521_nsmul_G_ne_zero hk1 hkn
  cases hP : k • p521_G with
  | zero => exact absurd hP hne
  | some x y hns =>
    have hx : pt521X k = x := by simp [pt521X, hP]
    have hy : pt521Y k = y := by simp [pt521Y, hP]
    subst hx; subst hy
    have hy0 : pt521Y k ≠ 0 := by
      intro h0
      have h2G : (2 : ℕ) • (k • p521_G) = 0 := by
        rw [hP, two_nsmul]
        apply WeierstrassCurve.Affine.Point.add_self_of_Y_eq
        rw [p521_negY, h0, neg_zero]
      rw [← mul_nsmul'] at h2G
      have hzm : zmodSMul p521_n ((2 * k : ℕ) : ZMod p521_n) p521_G =
          zmodSMul p521_n (0 : ZMod p521_n) p521_G := by
        unfold zmodSMul
        rw [ZMod.val_zero, zero_nsmul, ZMod.val_natCast]
        have hdiv := Nat.div_add_mod (2 * k) p521_n
        have hmod : (2 * k) • p521_G =
            (p521_n * ((2 * k) / p521_n)) • p521_G + ((2 * k) % p521_n) • p521_G := by
          rw [← add_nsmul, hdiv]
        have hzero : (p521_n * ((2 * k) / p521_n)) • p521_G = 0 := by
          rw [mul_comm, mul_nsmul, p521_point_order_dvd_n]
        rw [hzero, zero_add] at hmod
        rw [← hmod, h2G]
      have h2k0 : ((2 * k : ℕ) : ZMod p521_n) = 0 := p521_zmodSMul_G_injective hzm
      have hdvd : p521_n ∣ 2 * k := (ZMod.natCast_eq_zero_iff (2 * k) p521_n).mp h2k0
      rcases p521_n_prime.dvd_mul.mp hdvd with h2 | hk
      · have hle : p521_n ≤ 2 := Nat.le_of_dvd (by decide) h2
        have hgt : 2 < p521_n := by decide
        omega
      · have hle : p521_n ≤ k := Nat.le_of_dvd (by omega) hk
        omega
    exact ⟨hns, rfl, hy0, (p521_equation_iff _ _).mp hns.1⟩

/-- Negation symmetry on `NIST P-521`: `(p521_n - k) • p521_G = (pt521X k, -pt521Y k)`. -/
theorem pt521_neg {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < p521_n) :
    pt521X (p521_n - k) = pt521X k ∧ pt521Y (p521_n - k) = -pt521Y k := by
  obtain ⟨hns, hP, _, _⟩ := pt521_spec hk1 hkn
  obtain ⟨hns', hP', _, _⟩ := pt521_spec (k := p521_n - k) (by omega) (by omega)
  have hsum : (p521_n - k) • p521_G + k • p521_G = 0 := by
    rw [← add_nsmul, Nat.sub_add_cancel (le_of_lt hkn), p521_point_order_dvd_n]
  have hneg : (p521_n - k) • p521_G = -(k • p521_G) := eq_neg_of_add_eq_zero_left hsum
  rw [hP', hP, WeierstrassCurve.Affine.Point.neg_some] at hneg
  have hinj := (WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mp hneg
  rwa [p521_negY] at hinj

/-- Rational doubling on `NIST P-521` coordinates for `1 ≤ k` and `2 * k < p521_n`. -/
theorem pt521_double {k : ℕ} (hk1 : 1 ≤ k) (h2kn : 2 * k < p521_n) :
    pt521X (2 * k) = fVal (pt521X k) / (4 * hVal (pt521X k)) ∧
    pt521Y (2 * k) = pt521Y k * (uVal (pt521X k) / (8 * hVal (pt521X k) ^ 2)) := by
  obtain ⟨hns, hP, hy, _⟩ := pt521_spec hk1 (by omega)
  obtain ⟨hns₂, hP₂, _, _⟩ := pt521_spec (k := 2 * k) (by omega) h2kn
  obtain ⟨hns_d, hd⟩ := p521_double_coords hns hy
  have h2eq : (2 * k) • p521_G = (2 : ℕ) • (k • p521_G) := mul_nsmul' p521_G 2 k
  rw [hP₂, hP, hd] at h2eq
  exact (WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mp h2eq

/-- **Injectivity of `X`-coordinates on `1 ≤ k ≤ (p521_n - 1) / 2`:** -/
theorem pt521X_injOn_half :
    Set.InjOn pt521X (Finset.Icc 1 ((p521_n - 1) / 2) : Set ℕ) := by
  have : NeZero p521_n := ⟨p521_n_prime.ne_zero⟩
  intro k₁ hk₁ k₂ hk₂ hX
  simp only [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
  have hn_odd : p521_n % 2 = 1 := by decide
  have hk₁n : k₁ < p521_n := by omega
  have hk₂n : k₂ < p521_n := by omega
  obtain ⟨hns₁, hP₁, _, _⟩ := pt521_spec hk₁.1 hk₁n
  obtain ⟨hns₂, hP₂, _, _⟩ := pt521_spec hk₂.1 hk₂n
  have hiff := (WeierstrassCurve.Affine.Point.X_eq_iff (h₁ := hns₁) (h₂ := hns₂)).mp hX
  rw [← hP₁, ← hP₂] at hiff
  rcases hiff with heq | hneg
  · have hzm : zmodSMul p521_n (k₁ : ZMod p521_n) p521_G =
        zmodSMul p521_n (k₂ : ZMod p521_n) p521_G := by
      unfold zmodSMul
      rw [ZMod.val_natCast_of_lt hk₁n, ZMod.val_natCast_of_lt hk₂n]
      exact heq
    have hz : (k₁ : ZMod p521_n) = (k₂ : ZMod p521_n) := p521_zmodSMul_G_injective hzm
    have hval := congrArg ZMod.val hz
    rwa [ZMod.val_natCast_of_lt hk₁n, ZMod.val_natCast_of_lt hk₂n] at hval
  · have hsum : (k₁ + k₂) • p521_G = 0 := by rw [add_nsmul, hneg, neg_add_cancel]
    have hlt : k₁ + k₂ < p521_n := by omega
    exact absurd hsum (p521_nsmul_G_ne_zero (by omega) hlt)

/-! ## 4. Generic `a = -3` Short-Weierstrass Reduction & Doubling Polynomials -/

section GenericANeg3

variable {K : Type*} [Field K]

noncomputable def hPolyG (b : K) : K[X] :=
  Polynomial.X ^ 3 - Polynomial.C (3 : K) * Polynomial.X + Polynomial.C b

noncomputable def hpPolyG : K[X] :=
  Polynomial.C (3 : K) * Polynomial.X ^ 2 - Polynomial.C (3 : K)

noncomputable def fPolyG (b : K) : K[X] :=
  hpPolyG ^ 2 - Polynomial.C (8 : K) * Polynomial.X * hPolyG b

noncomputable def gPolyG (b : K) : K[X] :=
  Polynomial.C (4 : K) * hPolyG b

noncomputable def uPolyG (b : K) : K[X] :=
  hpPolyG * (Polynomial.C (4 : K) * Polynomial.X * hPolyG b - fPolyG b) -
    Polynomial.C (8 : K) * hPolyG b ^ 2

noncomputable def vPolyG (b : K) : K[X] :=
  Polynomial.C (8 : K) * hPolyG b ^ 2

theorem eval_hPolyG (b x : K) : (hPolyG b).eval x = x ^ 3 - 3 * x + b := by simp [hPolyG]
theorem eval_hpPolyG (x : K) : (hpPolyG (K := K)).eval x = 3 * x ^ 2 - 3 := by simp [hpPolyG]
theorem eval_fPolyG (b x : K) :
    (fPolyG b).eval x = (3 * x ^ 2 - 3) ^ 2 - 8 * x * (x ^ 3 - 3 * x + b) := by
  simp [fPolyG, eval_hpPolyG, eval_hPolyG]
theorem eval_gPolyG (b x : K) : (gPolyG b).eval x = 4 * (x ^ 3 - 3 * x + b) := by
  simp [gPolyG, eval_hPolyG]
theorem eval_uPolyG (b x : K) :
    (uPolyG b).eval x =
      (3 * x ^ 2 - 3) * (4 * x * (x ^ 3 - 3 * x + b) -
        ((3 * x ^ 2 - 3) ^ 2 - 8 * x * (x ^ 3 - 3 * x + b))) -
      8 * (x ^ 3 - 3 * x + b) ^ 2 := by
  simp [uPolyG, eval_hpPolyG, eval_hPolyG, eval_fPolyG]
theorem eval_vPolyG (b x : K) : (vPolyG b).eval x = 8 * (x ^ 3 - 3 * x + b) ^ 2 := by
  simp [vPolyG, eval_hPolyG]

theorem hPolyG_natDegree (b : K) : (hPolyG b).natDegree = 3 := by
  unfold hPolyG
  have hX3 : (Polynomial.X ^ 3 : K[X]).natDegree = 3 := Polynomial.natDegree_X_pow 3
  have h3X : (Polynomial.C (3 : K) * Polynomial.X).natDegree ≤ 1 := by
    have := Polynomial.natDegree_mul_le (p := Polynomial.C (3 : K)) (q := Polynomial.X)
    simp only [Polynomial.natDegree_C, Polynomial.natDegree_X] at this; omega
  have hsub : (Polynomial.X ^ 3 - Polynomial.C (3 : K) * Polynomial.X : K[X]).natDegree = 3 := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega)]; exact hX3
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simp only [Polynomial.natDegree_C]; omega)]
  exact hsub

theorem hPolyG_ne_zero (b : K) : hPolyG b ≠ 0 := by
  intro h; have hd := hPolyG_natDegree b; rw [h, Polynomial.natDegree_zero] at hd; omega

theorem odd_degree_obstruction_ne_zero_G (b : K) {M N : K[X]} {c : K}
    (hN : N ≠ 0) (hc : c ≠ 0) :
    hPolyG b * M ^ 2 - Polynomial.C c * N ^ 2 ≠ 0 := by
  intro heq
  have heq' : hPolyG b * M ^ 2 = Polynomial.C c * N ^ 2 := sub_eq_zero.mp heq
  have hM : M ≠ 0 := fun hM0 => by
    rw [hM0, zero_pow (by norm_num), mul_zero] at heq'
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr hc) (pow_ne_zero 2 hN) heq'.symm
  have hdL : (hPolyG b * M ^ 2).natDegree = 3 + 2 * M.natDegree := by
    rw [Polynomial.natDegree_mul (hPolyG_ne_zero b) (pow_ne_zero 2 hM), hPolyG_natDegree,
      Polynomial.natDegree_pow]
  have hdR : (Polynomial.C c * N ^ 2).natDegree = 2 * N.natDegree := by
    rw [Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr hc) (pow_ne_zero 2 hN),
      Polynomial.natDegree_C, zero_add, Polynomial.natDegree_pow]
  have hdeg := congrArg Polynomial.natDegree heq'
  rw [hdL, hdR] at hdeg; omega

theorem hpPolyG_natDegree_le : (hpPolyG (K := K)).natDegree ≤ 2 := by
  unfold hpPolyG
  refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (by simp))
  have h1 := Polynomial.natDegree_mul_le (p := Polynomial.C (3 : K)) (q := Polynomial.X ^ 2)
  simp only [Polynomial.natDegree_C, Polynomial.natDegree_X_pow] at h1; omega

theorem fPolyG_natDegree_le (b : K) : (fPolyG b).natDegree ≤ 4 := by
  unfold fPolyG
  refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
  · have h1 := Polynomial.natDegree_pow_le (p := hpPolyG (K := K)) (n := 2)
    have h2 := hpPolyG_natDegree_le (K := K); omega
  · have h1 := Polynomial.natDegree_mul_le (p := Polynomial.C (8 : K) * Polynomial.X) (q := hPolyG b)
    have h2 := Polynomial.natDegree_mul_le (p := Polynomial.C (8 : K)) (q := Polynomial.X)
    simp only [Polynomial.natDegree_C, Polynomial.natDegree_X] at h2
    rw [hPolyG_natDegree] at h1; omega

theorem gPolyG_natDegree_le (b : K) : (gPolyG b).natDegree ≤ 3 := by
  unfold gPolyG
  have h1 := Polynomial.natDegree_mul_le (p := Polynomial.C (4 : K)) (q := hPolyG b)
  simp only [Polynomial.natDegree_C] at h1; rw [hPolyG_natDegree] at h1; omega

theorem uPolyG_natDegree_le (b : K) : (uPolyG b).natDegree ≤ 6 := by
  unfold uPolyG
  refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
  · have h1 := Polynomial.natDegree_mul_le (p := hpPolyG (K := K))
      (q := Polynomial.C (4 : K) * Polynomial.X * hPolyG b - fPolyG b)
    have hsub : (Polynomial.C (4 : K) * Polynomial.X * hPolyG b - fPolyG b).natDegree ≤ 4 := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (fPolyG_natDegree_le b))
      have ha := Polynomial.natDegree_mul_le (p := Polynomial.C (4 : K) * Polynomial.X) (q := hPolyG b)
      have hb := Polynomial.natDegree_mul_le (p := Polynomial.C (4 : K)) (q := Polynomial.X)
      simp only [Polynomial.natDegree_C, Polynomial.natDegree_X] at hb
      rw [hPolyG_natDegree] at ha; omega
    have hhp := hpPolyG_natDegree_le (K := K); omega
  · have h1 := Polynomial.natDegree_mul_le (p := Polynomial.C (8 : K)) (q := hPolyG b ^ 2)
    have h2 := Polynomial.natDegree_pow_le (p := hPolyG b) (n := 2)
    simp only [Polynomial.natDegree_C] at h1; rw [hPolyG_natDegree] at h2; omega

theorem vPolyG_natDegree_le (b : K) : (vPolyG b).natDegree ≤ 6 := by
  unfold vPolyG
  have h1 := Polynomial.natDegree_mul_le (p := Polynomial.C (8 : K)) (q := hPolyG b ^ 2)
  have h2 := Polynomial.natDegree_pow_le (p := hPolyG b) (n := 2)
  simp only [Polynomial.natDegree_C] at h1; rw [hPolyG_natDegree] at h2; omega

noncomputable def homDegG (b : K) (e : ℕ) (R : K[X]) : K[X] :=
  ∑ i ∈ Finset.range (e + 1), Polynomial.C (R.coeff i) * fPolyG b ^ i * gPolyG b ^ (e - i)

theorem eval_homDegG (b : K) {e : ℕ} {R : K[X]} (hR : R.natDegree ≤ e)
    (x : K) (hg : (gPolyG b).eval x ≠ 0) :
    (homDegG b e R).eval x = (gPolyG b).eval x ^ e * R.eval ((fPolyG b).eval x / (gPolyG b).eval x) := by
  unfold homDegG
  rw [Polynomial.eval_finsetSum, Polynomial.eval_eq_sum_range' (p := R) (n := e + 1) (by omega),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, div_pow]
  have hsplit : (gPolyG b).eval x ^ e = (gPolyG b).eval x ^ (e - i) * (gPolyG b).eval x ^ i := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  rw [hsplit]
  have hgi : (gPolyG b).eval x ^ i ≠ 0 := pow_ne_zero i hg
  field_simp [hgi]

theorem natDegree_homDegG_le (b : K) (e : ℕ) (R : K[X]) :
    (homDegG b e R).natDegree ≤ 4 * e := by
  unfold homDegG
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  rw [Finset.mem_range] at hi
  calc (Polynomial.C (R.coeff i) * fPolyG b ^ i * gPolyG b ^ (e - i)).natDegree
      ≤ (Polynomial.C (R.coeff i) * fPolyG b ^ i).natDegree + (gPolyG b ^ (e - i)).natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ ((Polynomial.C (R.coeff i)).natDegree + (fPolyG b ^ i).natDegree) +
          (e - i) * (gPolyG b).natDegree :=
        Nat.add_le_add Polynomial.natDegree_mul_le Polynomial.natDegree_pow_le
    _ ≤ (0 + i * (fPolyG b).natDegree) + (e - i) * (gPolyG b).natDegree := by
        simp only [Polynomial.natDegree_C]
        exact Nat.add_le_add_right (Nat.add_le_add_left Polynomial.natDegree_pow_le 0) _
    _ ≤ (0 + i * 4) + (e - i) * 3 :=
        Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left i (fPolyG_natDegree_le b)) 0)
          (Nat.mul_le_mul_left _ (gPolyG_natDegree_le b))
    _ ≤ 4 * e := by omega

noncomputable def reduceAG (b : K) (P : MvPolynomial (Fin 2) K) : K[X] :=
  ∑ m ∈ P.support,
    if m 1 % 2 = 0 then Polynomial.C (P.coeff m) * Polynomial.X ^ (m 0) * hPolyG b ^ (m 1 / 2)
    else 0

noncomputable def reduceBG (b : K) (P : MvPolynomial (Fin 2) K) : K[X] :=
  ∑ m ∈ P.support,
    if m 1 % 2 = 1 then Polynomial.C (P.coeff m) * Polynomial.X ^ (m 0) * hPolyG b ^ (m 1 / 2)
    else 0

theorem eval_reduceG_eq (b : K) (P : MvPolynomial (Fin 2) K) {x y : K}
    (hcurve : y ^ 2 = x ^ 3 - 3 * x + b) :
    MvPolynomial.eval ![x, y] P = (reduceAG b P).eval x + y * (reduceBG b P).eval x := by
  have hh_eval : (hPolyG b).eval x = x ^ 3 - 3 * x + b := eval_hPolyG b x
  rw [MvPolynomial.eval_eq']
  unfold reduceAG reduceBG
  have hev_sum : ∀ (f : (Fin 2 →₀ ℕ) → K[X]),
      Polynomial.eval x (∑ m ∈ P.support, f m) = ∑ m ∈ P.support, Polynomial.eval x (f m) :=
    fun f => map_sum (Polynomial.evalRingHom x) f P.support
  rw [hev_sum, hev_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hprod : (∏ i : Fin 2, (![x, y] i) ^ m i) = x ^ m 0 * y ^ m 1 := by simp [Fin.prod_univ_two]
  rw [hprod]
  rcases Nat.mod_two_eq_zero_or_one (m 1) with hev | hodd
  · simp only [hev, ↓reduceIte, zero_ne_one, Polynomial.eval_zero, mul_zero, add_zero,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, hh_eval]
    rw [← hcurve, ← pow_mul, show 2 * (m 1 / 2) = m 1 by omega, mul_assoc]
  · simp only [hodd, one_ne_zero, ↓reduceIte, Polynomial.eval_zero, zero_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, hh_eval]
    have hm1 : y ^ (m 1) = y * (y ^ 2) ^ (m 1 / 2) := by
      rw [← pow_mul, ← pow_succ', show 2 * (m 1 / 2) + 1 = m 1 by omega]
    rw [hm1, hcurve]; ring

private theorem natDegree_reduceG_term_le (b : K) (P : MvPolynomial (Fin 2) K)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ P.support) :
    (Polynomial.C (P.coeff m) * Polynomial.X ^ (m 0) * hPolyG b ^ (m 1 / 2)).natDegree ≤
      (3 * P.totalDegree) / 2 := by
  have hm_deg : m 0 + m 1 ≤ P.totalDegree := by
    have h1 : m.sum (fun _ e => e) ≤ P.totalDegree :=
      Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hm
    have hsum : m.sum (fun _ e => e) = m 0 + m 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    omega
  have h1 := Polynomial.natDegree_mul_le (p := Polynomial.C (P.coeff m) * Polynomial.X ^ m 0)
    (q := hPolyG b ^ (m 1 / 2))
  have h2 := Polynomial.natDegree_mul_le (p := Polynomial.C (P.coeff m)) (q := Polynomial.X ^ m 0)
  have h3 := Polynomial.natDegree_pow_le (p := hPolyG b) (n := m 1 / 2)
  simp only [Polynomial.natDegree_C, Polynomial.natDegree_X_pow] at h2
  rw [hPolyG_natDegree] at h3; omega

theorem two_mul_natDegree_reduceAG_le (b : K) (P : MvPolynomial (Fin 2) K) :
    2 * (reduceAG b P).natDegree ≤ 3 * P.totalDegree := by
  have hle : (reduceAG b P).natDegree ≤ (3 * P.totalDegree) / 2 :=
    Polynomial.natDegree_sum_le_of_forall_le P.support _ fun m hm => by
      split_ifs
      · exact natDegree_reduceG_term_le b P hm
      · simp
  omega

theorem two_mul_natDegree_reduceBG_le (b : K) (P : MvPolynomial (Fin 2) K) :
    2 * (reduceBG b P).natDegree ≤ 3 * P.totalDegree := by
  have hle : (reduceBG b P).natDegree ≤ (3 * P.totalDegree) / 2 :=
    Polynomial.natDegree_sum_le_of_forall_le P.support _ fun m hm => by
      split_ifs
      · exact natDegree_reduceG_term_le b P hm
      · simp
  omega

end GenericANeg3

/-! ## 4b. Specializations to Literal `NIST P-521` -/

noncomputable abbrev hPoly521 : (ZMod p521_p)[X] := hPolyG (p521_b : ZMod p521_p)
private noncomputable abbrev hpPoly521 : (ZMod p521_p)[X] := hpPolyG
private noncomputable abbrev fPoly521 : (ZMod p521_p)[X] := fPolyG (p521_b : ZMod p521_p)
private noncomputable abbrev gPoly521 : (ZMod p521_p)[X] := gPolyG (p521_b : ZMod p521_p)
private noncomputable abbrev uPoly521 : (ZMod p521_p)[X] := uPolyG (p521_b : ZMod p521_p)
private noncomputable abbrev vPoly521 : (ZMod p521_p)[X] := vPolyG (p521_b : ZMod p521_p)

private theorem hPoly521_natDegree : hPoly521.natDegree = 3 := hPolyG_natDegree _
private theorem hPoly521_ne_zero : hPoly521 ≠ 0 := hPolyG_ne_zero _
private theorem gPoly521_natDegree_le : gPoly521.natDegree ≤ 3 := gPolyG_natDegree_le _
private theorem uPoly521_natDegree_le : uPoly521.natDegree ≤ 6 := uPolyG_natDegree_le _
private theorem vPoly521_natDegree_le : vPoly521.natDegree ≤ 6 := vPolyG_natDegree_le _

/-- Exact 3-line Bézout coprimality `IsCoprime hPoly521 hpPoly521` from smoothness `36 - 9 b² ≠ 0`! -/
private theorem isCoprime_hPoly521_hpPoly521 : IsCoprime hPoly521 hpPoly521 := by
  set c : ZMod p521_p := 36 - 9 * (p521_b : ZMod p521_p) ^ 2
  have hc : c ≠ 0 := bezout_const_ne_zero_p521
  let L : (ZMod p521_p)[X] := Polynomial.C 6 * Polynomial.X + Polynomial.C (3 * (p521_b : ZMod p521_p))
  refine ⟨Polynomial.C c⁻¹ * (-(Polynomial.C 3 * L)),
    Polynomial.C c⁻¹ * (L * Polynomial.X - Polynomial.C 12), ?_⟩
  have hbez : -(Polynomial.C 3 * L) * hPoly521 + (L * Polynomial.X - Polynomial.C 12) * hpPoly521 =
      Polynomial.C c := by
    unfold L hPoly521 hpPoly521 hPolyG hpPolyG
    simp only [c, map_sub, map_mul, map_pow, map_ofNat]
    ring
  calc Polynomial.C c⁻¹ * -(Polynomial.C 3 * L) * hPoly521 +
        Polynomial.C c⁻¹ * (L * Polynomial.X - Polynomial.C 12) * hpPoly521
      = Polynomial.C c⁻¹ *
          (-(Polynomial.C 3 * L) * hPoly521 + (L * Polynomial.X - Polynomial.C 12) * hpPoly521) := by
        ring
    _ = Polynomial.C c⁻¹ * Polynomial.C c := by rw [hbez]
    _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hc, map_one]

/-- Even-in-`Y` part `A(X)` of `P(X, Y)` reduced modulo `Y² = X³ - 3X + b`. -/
noncomputable abbrev reduceA521 (P : MvPolynomial (Fin 2) (ZMod p521_p)) : (ZMod p521_p)[X] :=
  reduceAG (p521_b : ZMod p521_p) P

/-- Odd-in-`Y` part `B(X)` of `P(X, Y)` reduced modulo `Y² = X³ - 3X + b`. -/
noncomputable abbrev reduceB521 (P : MvPolynomial (Fin 2) (ZMod p521_p)) : (ZMod p521_p)[X] :=
  reduceBG (p521_b : ZMod p521_p) P

theorem eval_reduce521_eq (P : MvPolynomial (Fin 2) (ZMod p521_p)) {x y : ZMod p521_p}
    (hcurve : y ^ 2 = hVal x) :
    MvPolynomial.eval ![x, y] P = (reduceA521 P).eval x + y * (reduceB521 P).eval x :=
  eval_reduceG_eq (p521_b : ZMod p521_p) P hcurve

theorem two_mul_natDegree_reduceA521_le (P : MvPolynomial (Fin 2) (ZMod p521_p)) :
    2 * (reduceA521 P).natDegree ≤ 3 * P.totalDegree :=
  two_mul_natDegree_reduceAG_le (p521_b : ZMod p521_p) P

theorem two_mul_natDegree_reduceB521_le (P : MvPolynomial (Fin 2) (ZMod p521_p)) :
    2 * (reduceB521 P).natDegree ≤ 3 * P.totalDegree :=
  two_mul_natDegree_reduceBG_le (p521_b : ZMod p521_p) P

/-! ## 5. Doubling Obstruction Polynomial `fObs521` & Non-Vanishing via `IsCoprime hPoly521 hpPoly521` -/

private noncomputable abbrev homB521 (B : (ZMod p521_p)[X]) : (ZMod p521_p)[X] :=
  homDegG (p521_b : ZMod p521_p) B.natDegree B

private theorem eval_homB521 (B : (ZMod p521_p)[X]) (x : ZMod p521_p) (hg : gPoly521.eval x ≠ 0) :
    (homB521 B).eval x = gPoly521.eval x ^ B.natDegree * B.eval (fPoly521.eval x / gPoly521.eval x) :=
  eval_homDegG (p521_b : ZMod p521_p) le_rfl x hg

private theorem natDegree_homB521_le (B : (ZMod p521_p)[X]) :
    (homB521 B).natDegree ≤ 4 * B.natDegree :=
  natDegree_homDegG_le (p521_b : ZMod p521_p) B.natDegree B

private noncomputable def wPoly521 (B : (ZMod p521_p)[X]) : (ZMod p521_p)[X] :=
  uPoly521 * homB521 B - Polynomial.C 2 * vPoly521 * gPoly521 ^ B.natDegree * B

private theorem natDegree_wPoly521_le (B : (ZMod p521_p)[X]) :
    (wPoly521 B).natDegree ≤ 4 * B.natDegree + 6 := by
  unfold wPoly521
  refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
  · calc (uPoly521 * homB521 B).natDegree
        ≤ uPoly521.natDegree + (homB521 B).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 6 + 4 * B.natDegree := Nat.add_le_add uPoly521_natDegree_le (natDegree_homB521_le B)
      _ = 4 * B.natDegree + 6 := by ring
  · calc (Polynomial.C 2 * vPoly521 * gPoly521 ^ B.natDegree * B).natDegree
        ≤ (Polynomial.C 2 * vPoly521 * gPoly521 ^ B.natDegree).natDegree + B.natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ ((Polynomial.C 2 * vPoly521).natDegree + (gPoly521 ^ B.natDegree).natDegree) + B.natDegree :=
          Nat.add_le_add_right Polynomial.natDegree_mul_le _
      _ ≤ (((Polynomial.C (2 : ZMod p521_p)).natDegree + vPoly521.natDegree) +
            B.natDegree * gPoly521.natDegree) + B.natDegree :=
          Nat.add_le_add_right
            (Nat.add_le_add Polynomial.natDegree_mul_le Polynomial.natDegree_pow_le) _
      _ ≤ ((0 + 6) + B.natDegree * 3) + B.natDegree := by
          simp only [Polynomial.natDegree_C]
          exact Nat.add_le_add_right
            (Nat.add_le_add (Nat.add_le_add_left vPoly521_natDegree_le 0)
              (Nat.mul_le_mul_left _ gPoly521_natDegree_le)) _
      _ = 4 * B.natDegree + 6 := by ring

private noncomputable def fObs521 (B : (ZMod p521_p)[X]) : (ZMod p521_p)[X] :=
  hPoly521 * (wPoly521 B) ^ 2 -
    Polynomial.C (((p521_n : ZMod p521_p) / 2) ^ 2) * vPoly521 ^ 2 * gPoly521 ^ (2 * B.natDegree)

private theorem natDegree_fObs521_le (B : (ZMod p521_p)[X]) :
    (fObs521 B).natDegree ≤ 8 * B.natDegree + 15 := by
  unfold fObs521
  refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
  · calc (hPoly521 * (wPoly521 B) ^ 2).natDegree
        ≤ hPoly521.natDegree + ((wPoly521 B) ^ 2).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 3 + 2 * (wPoly521 B).natDegree := by
          rw [hPoly521_natDegree]
          exact Nat.add_le_add_left Polynomial.natDegree_pow_le 3
      _ ≤ 3 + 2 * (4 * B.natDegree + 6) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left 2 (natDegree_wPoly521_le B)) 3
      _ = 8 * B.natDegree + 15 := by ring
  · calc (Polynomial.C (((p521_n : ZMod p521_p) / 2) ^ 2) * vPoly521 ^ 2 *
            gPoly521 ^ (2 * B.natDegree)).natDegree
        ≤ (Polynomial.C (((p521_n : ZMod p521_p) / 2) ^ 2) * vPoly521 ^ 2).natDegree +
            (gPoly521 ^ (2 * B.natDegree)).natDegree := Polynomial.natDegree_mul_le
      _ ≤ ((Polynomial.C (((p521_n : ZMod p521_p) / 2) ^ 2)).natDegree + (vPoly521 ^ 2).natDegree) +
            (2 * B.natDegree) * gPoly521.natDegree :=
          Nat.add_le_add Polynomial.natDegree_mul_le Polynomial.natDegree_pow_le
      _ ≤ (0 + 2 * vPoly521.natDegree) + (2 * B.natDegree) * 3 := by
          simp only [Polynomial.natDegree_C]
          exact Nat.add_le_add (Nat.add_le_add_left Polynomial.natDegree_pow_le 0)
            (Nat.mul_le_mul_left _ gPoly521_natDegree_le)
      _ ≤ (0 + 2 * 6) + (2 * B.natDegree) * 3 :=
          Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 2 vPoly521_natDegree_le) 0) _
      _ ≤ 8 * B.natDegree + 15 := by omega

/-- Universal congruence mod `hPoly521`:
`wPoly521 B ≡ -B.leadingCoeff * hpPoly521 ^ (2 * d + 3) (mod hPoly521)`! -/
private theorem hPoly521_dvd_wPoly521_sub (B : (ZMod p521_p)[X]) :
    hPoly521 ∣ wPoly521 B -
      Polynomial.C (-B.leadingCoeff) * hpPoly521 ^ (2 * B.natDegree + 3) := by
  have hdv : hPoly521 ∣ vPoly521 := ⟨Polynomial.C 8 * hPoly521, by unfold vPoly521 vPolyG; ring⟩
  have hdg : hPoly521 ∣ gPoly521 := ⟨Polynomial.C 4, by unfold gPoly521 gPolyG; ring⟩
  have hdf : hPoly521 ∣ fPoly521 - hpPoly521 ^ 2 :=
    ⟨-(Polynomial.C 8 * Polynomial.X), by unfold fPoly521 fPolyG; ring⟩
  have hdu : hPoly521 ∣ uPoly521 - (-hpPoly521 ^ 3) := by
    refine ⟨hpPoly521 * (Polynomial.C 12 * Polynomial.X) - Polynomial.C 8 * hPoly521, ?_⟩
    unfold uPoly521 uPolyG fPolyG
    have h12 : Polynomial.C (12 : ZMod p521_p) = Polynomial.C 4 + Polynomial.C 8 := by
      rw [← map_add]; norm_num
    rw [h12]; ring
  have hdf_pow : hPoly521 ∣ fPoly521 ^ B.natDegree - (hpPoly521 ^ 2) ^ B.natDegree :=
    dvd_trans hdf (sub_dvd_pow_sub_pow fPoly521 _ B.natDegree)
  have hd_hom : hPoly521 ∣ homB521 B - Polynomial.C B.leadingCoeff * fPoly521 ^ B.natDegree := by
    unfold homB521 homDegG
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, ← Polynomial.leadingCoeff,
      add_sub_cancel_right]
    refine Finset.dvd_sum fun i hi => ?_
    rw [Finset.mem_range] at hi
    exact dvd_mul_of_dvd_right (dvd_pow hdg (by omega)) _
  have hd_second : hPoly521 ∣ Polynomial.C 2 * vPoly521 * gPoly521 ^ B.natDegree * B :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdv _) _) _
  have h1 : hPoly521 ∣ uPoly521 * homB521 B -
      (-hpPoly521 ^ 3) * (Polynomial.C B.leadingCoeff * (hpPoly521 ^ 2) ^ B.natDegree) := by
    have hid : uPoly521 * homB521 B -
        (-hpPoly521 ^ 3) * (Polynomial.C B.leadingCoeff * (hpPoly521 ^ 2) ^ B.natDegree) =
      (uPoly521 - (-hpPoly521 ^ 3)) * homB521 B +
        (-hpPoly521 ^ 3) * (homB521 B - Polynomial.C B.leadingCoeff * fPoly521 ^ B.natDegree) +
        (-hpPoly521 ^ 3) * Polynomial.C B.leadingCoeff *
          (fPoly521 ^ B.natDegree - (hpPoly521 ^ 2) ^ B.natDegree) := by ring
    rw [hid]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left hdu _) (dvd_mul_of_dvd_right hd_hom _))
      (dvd_mul_of_dvd_right hdf_pow _)
  have hrew : (-hpPoly521 ^ 3) * (Polynomial.C B.leadingCoeff * (hpPoly521 ^ 2) ^ B.natDegree) =
      Polynomial.C (-B.leadingCoeff) * hpPoly521 ^ (2 * B.natDegree + 3) := by
    rw [map_neg, ← pow_mul, pow_add]; ring
  rw [hrew] at h1
  have hw : wPoly521 B - Polynomial.C (-B.leadingCoeff) * hpPoly521 ^ (2 * B.natDegree + 3) =
      (uPoly521 * homB521 B - Polynomial.C (-B.leadingCoeff) * hpPoly521 ^ (2 * B.natDegree + 3)) -
      Polynomial.C 2 * vPoly521 * gPoly521 ^ B.natDegree * B := by
    unfold wPoly521; ring
  rw [hw]
  exact dvd_sub h1 hd_second

/-- Non-vanishing of `fObs521 B` whenever `B ≠ 0`. -/
private theorem fObs521_ne_zero {B : (ZMod p521_p)[X]} (hB : B ≠ 0) : fObs521 B ≠ 0 := by
  intro h0
  have hEq : hPoly521 * (wPoly521 B) ^ 2 =
      Polynomial.C (((p521_n : ZMod p521_p) / 2) ^ 2) * vPoly521 ^ 2 *
        gPoly521 ^ (2 * B.natDegree) := sub_eq_zero.mp h0
  have hdvd_rhs : hPoly521 * hPoly521 ∣ hPoly521 * (wPoly521 B) ^ 2 := by
    rw [hEq]
    refine ⟨Polynomial.C (((p521_n : ZMod p521_p) / 2) ^ 2) * Polynomial.C 64 * hPoly521 ^ 2 *
      gPoly521 ^ (2 * B.natDegree), ?_⟩
    unfold vPoly521
    have h64 : Polynomial.C (8 : ZMod p521_p) ^ 2 = Polynomial.C 64 := by
      rw [← map_pow]; norm_num
    calc Polynomial.C (((p521_n : ZMod p521_p) / 2) ^ 2) * (Polynomial.C 8 * hPoly521 ^ 2) ^ 2 *
          gPoly521 ^ (2 * B.natDegree)
        = Polynomial.C (((p521_n : ZMod p521_p) / 2) ^ 2) * Polynomial.C 8 ^ 2 * hPoly521 ^ 4 *
          gPoly521 ^ (2 * B.natDegree) := by ring
      _ = hPoly521 * hPoly521 * (Polynomial.C (((p521_n : ZMod p521_p) / 2) ^ 2) * Polynomial.C 64 *
          hPoly521 ^ 2 * gPoly521 ^ (2 * B.natDegree)) := by rw [h64]; ring
  have hdvd_W2 : hPoly521 ∣ (wPoly521 B) ^ 2 := (mul_dvd_mul_iff_left hPoly521_ne_zero).mp hdvd_rhs
  set c : ZMod p521_p := -B.leadingCoeff
  have hc_ne : c ≠ 0 := neg_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hB)
  have hcop_pow : IsCoprime hPoly521 (hpPoly521 ^ (2 * B.natDegree + 3)) :=
    isCoprime_hPoly521_hpPoly521.pow_right
  have hcop_c : IsCoprime hPoly521 (Polynomial.C c * hpPoly521 ^ (2 * B.natDegree + 3)) := by
    rcases hcop_pow with ⟨a, b, hab⟩
    refine ⟨a, Polynomial.C c⁻¹ * b, ?_⟩
    have hcc : Polynomial.C c⁻¹ * Polynomial.C c = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hc_ne, map_one]
    calc a * hPoly521 + Polynomial.C c⁻¹ * b * (Polynomial.C c * hpPoly521 ^ (2 * B.natDegree + 3))
        = a * hPoly521 + (Polynomial.C c⁻¹ * Polynomial.C c) *
            (b * hpPoly521 ^ (2 * B.natDegree + 3)) := by ring
      _ = a * hPoly521 + b * hpPoly521 ^ (2 * B.natDegree + 3) := by rw [hcc, one_mul]
      _ = 1 := hab
  obtain ⟨R, hR⟩ := hPoly521_dvd_wPoly521_sub B
  have hw_eq : wPoly521 B = Polynomial.C c * hpPoly521 ^ (2 * B.natDegree + 3) + hPoly521 * R :=
    eq_add_of_sub_eq' hR
  have hcop_W : IsCoprime hPoly521 (wPoly521 B) := by
    rcases hcop_c with ⟨a, b, hab⟩
    refine ⟨a - b * R, b, ?_⟩
    rw [hw_eq]; linear_combination hab
  have hcop_W2 : IsCoprime hPoly521 ((wPoly521 B) ^ 2) := hcop_W.pow_right
  have hunit : IsUnit hPoly521 := by
    rcases hcop_W2 with ⟨a, b, hab⟩
    rcases hdvd_W2 with ⟨q, hq⟩
    rw [hq] at hab
    exact isUnit_iff_exists_inv.mpr ⟨a + b * q, by linear_combination hab⟩
  have hdeg0 : hPoly521.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
  rw [hPoly521_natDegree] at hdeg0
  omega

/-! ## 6. Unconditional Exact & `7/8`-Approximate Polynomial-Degree & Border-SLP Floors on Literal `NIST P-521` -/

/-- A bivariate polynomial `P ∈ 𝔽_{p521}[X, Y]` agrees with `NIST P-521` ECDLP at scalar `k`. -/
def P521PolyMatchesAt (P : MvPolynomial (Fin 2) (ZMod p521_p)) (k : ℕ) : Prop :=
  MvPolynomial.eval ![pt521X k, pt521Y k] P = (k : ZMod p521_p)

theorem p521_poly_degree_of_goodSet (P : MvPolynomial (Fin 2) (ZMod p521_p))
    (T : Finset ℕ) (hT_sub : T ⊆ Finset.Icc 1 ((p521_n - 1) / 2))
    (hmatch : ∀ k ∈ T, P521PolyMatchesAt P k ∧ P521PolyMatchesAt P (p521_n - k) ∧
      P521PolyMatchesAt P (2 * k)) :
    T.card ≤ 12 * P.totalDegree + 15 := by
  have hn_odd : p521_n % 2 = 1 := by decide
  set A := reduceA521 P
  set B := reduceB521 P
  have hA_val : ∀ k ∈ T, (Polynomial.C 2 * A - Polynomial.C (p521_n : ZMod p521_p)).eval (pt521X k) = 0 := by
    intro k hk
    have hk_icc := Finset.mem_Icc.mp (hT_sub hk)
    have hkn : k < p521_n := by omega
    obtain ⟨_, _, _, hcurve⟩ := pt521_spec hk_icc.1 hkn
    have hneg := pt521_neg hk_icc.1 hkn
    have hm1 : MvPolynomial.eval ![pt521X k, pt521Y k] P = (k : ZMod p521_p) := (hmatch k hk).1
    have hm2 : MvPolynomial.eval ![pt521X (p521_n - k), pt521Y (p521_n - k)] P =
        ((p521_n - k : ℕ) : ZMod p521_p) := (hmatch k hk).2.1
    rw [eval_reduce521_eq P hcurve] at hm1
    rw [hneg.1, hneg.2, eval_reduce521_eq P (by rw [neg_sq]; exact hcurve)] at hm2
    have hsum : (k : ZMod p521_p) + ((p521_n - k : ℕ) : ZMod p521_p) = (p521_n : ZMod p521_p) := by
      rw [← Nat.cast_add, Nat.add_sub_of_le (le_of_lt hkn)]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, A]
    linear_combination hm1 + hm2 + hsum
  let Z : Finset (ZMod p521_p) := T.image pt521X
  have hZcard : Z.card = T.card := by
    apply Finset.card_image_of_injOn
    exact pt521X_injOn_half.mono (by exact_mod_cast hT_sub)
  by_cases hA_const : Polynomial.C 2 * A - Polynomial.C (p521_n : ZMod p521_p) = 0
  · have hA_eval : ∀ x : ZMod p521_p, A.eval x = (p521_n : ZMod p521_p) / 2 := by
      intro x
      have h0 := congrArg (Polynomial.eval x) hA_const
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_zero] at h0
      rw [eq_div_iff two_ne_zero_p521]
      linear_combination h0
    by_cases hT_empty : T = ∅
    · rw [hT_empty, Finset.card_empty]; omega
    · have hB_ne : B ≠ 0 := by
        intro hB0
        obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.mpr hT_empty
        have hk_icc := Finset.mem_Icc.mp (hT_sub hk)
        have h2kn : 2 * k < p521_n := by omega
        obtain ⟨_, _, _, hcurve⟩ := pt521_spec hk_icc.1 (by omega)
        obtain ⟨_, _, _, hcurve2⟩ := pt521_spec (k := 2 * k) (by omega) h2kn
        have hm1 : A.eval (pt521X k) + pt521Y k * B.eval (pt521X k) = (k : ZMod p521_p) := by
          rw [← eval_reduce521_eq P hcurve]; exact (hmatch k hk).1
        have hm2 : A.eval (pt521X (2 * k)) + pt521Y (2 * k) * B.eval (pt521X (2 * k)) =
            ((2 * k : ℕ) : ZMod p521_p) := by
          rw [← eval_reduce521_eq P hcurve2]; exact (hmatch k hk).2.2
        rw [hB0, Polynomial.eval_zero, mul_zero, add_zero, hA_eval] at hm1 hm2
        have hn0 : (p521_n : ZMod p521_p) = 0 := by
          have hk0 : (k : ZMod p521_p) = 0 := by
            have h12 : (k : ZMod p521_p) = ((2 * k : ℕ) : ZMod p521_p) := hm1.symm.trans hm2
            rw [Nat.cast_mul, Nat.cast_ofNat] at h12
            linear_combination -h12
          have hdiv0 : (p521_n : ZMod p521_p) / 2 = 0 := hm1.trans hk0
          have hmul := congrArg (· * 2) hdiv0
          rwa [div_mul_cancel₀ _ two_ne_zero_p521, zero_mul] at hmul
        exact p521_n_ne_zero_mod_p hn0
      have hfObs_root : ∀ z ∈ Z, z ∈ (fObs521 B).roots := by
        intro z hz
        rw [Finset.mem_image] at hz
        rcases hz with ⟨k, hk, rfl⟩
        rw [Polynomial.mem_roots (fObs521_ne_zero hB_ne), Polynomial.IsRoot.def]
        have hk_icc := Finset.mem_Icc.mp (hT_sub hk)
        have h2kn : 2 * k < p521_n := by omega
        obtain ⟨_, _, hy, hcurve⟩ := pt521_spec hk_icc.1 (by omega)
        obtain ⟨_, _, _, hcurve2⟩ := pt521_spec (k := 2 * k) (by omega) h2kn
        have hdbl := pt521_double hk_icc.1 h2kn
        have hm1 : (p521_n : ZMod p521_p) / 2 + pt521Y k * B.eval (pt521X k) = (k : ZMod p521_p) := by
          rw [← hA_eval (pt521X k), ← eval_reduce521_eq P hcurve]; exact (hmatch k hk).1
        have hm2 : (p521_n : ZMod p521_p) / 2 + pt521Y (2 * k) * B.eval (pt521X (2 * k)) =
            2 * (k : ZMod p521_p) := by
          rw [← hA_eval (pt521X (2 * k)), ← eval_reduce521_eq P hcurve2]
          have h2m : MvPolynomial.eval ![pt521X (2 * k), pt521Y (2 * k)] P =
              ((2 * k : ℕ) : ZMod p521_p) := (hmatch k hk).2.2
          simpa only [Nat.cast_mul, Nat.cast_ofNat] using h2m
        have hdiff : pt521Y (2 * k) * B.eval (pt521X (2 * k)) -
            2 * pt521Y k * B.eval (pt521X k) = (p521_n : ZMod p521_p) / 2 := by
          linear_combination hm2 - 2 * hm1
        set x := pt521X k
        set y := pt521Y k
        have h2 : (2 : ZMod p521_p) ≠ 0 := two_ne_zero_p521
        have hh_eval : hPoly521.eval x = hVal x := eval_hPolyG _ x
        have hf_eval : fPoly521.eval x = fVal x := eval_fPolyG _ x
        have hg_eval : gPoly521.eval x = 4 * hVal x := eval_gPolyG _ x
        have hu_eval : uPoly521.eval x = uVal x := eval_uPolyG _ x
        have hv_eval : vPoly521.eval x = 8 * hVal x ^ 2 := eval_vPolyG _ x
        have hg_ne : gPoly521.eval x ≠ 0 := by
          rw [hg_eval, ← hcurve]
          exact mul_ne_zero (show (2 : ZMod p521_p) * 2 ≠ 0 from mul_ne_zero h2 h2) (pow_ne_zero 2 hy)
        have hv_ne : vPoly521.eval x ≠ 0 := by
          rw [hv_eval, ← hcurve]
          exact mul_ne_zero (show (2 : ZMod p521_p) ^ 3 ≠ 0 from pow_ne_zero 3 h2)
            (pow_ne_zero 2 (pow_ne_zero 2 hy))
        have hx2_eq : pt521X (2 * k) = fPoly521.eval x / gPoly521.eval x := by
          rw [hdbl.1, hf_eval, hg_eval]
        have hy2_eq : pt521Y (2 * k) = y * (uPoly521.eval x / vPoly521.eval x) := by
          rw [hdbl.2, hu_eval, hv_eval]
        have hhom := eval_homB521 B x hg_ne
        have hW_eq : (wPoly521 B).eval x =
            uPoly521.eval x * (gPoly521.eval x ^ B.natDegree *
              B.eval (fPoly521.eval x / gPoly521.eval x)) -
              2 * vPoly521.eval x * gPoly521.eval x ^ B.natDegree * B.eval x := by
          unfold wPoly521
          simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, hhom]
        have hWy : y * (wPoly521 B).eval x =
            ((p521_n : ZMod p521_p) / 2) * vPoly521.eval x * gPoly521.eval x ^ B.natDegree := by
          rw [hW_eq]
          rw [hx2_eq, hy2_eq] at hdiff
          have hmul := congrArg (· * (vPoly521.eval x * gPoly521.eval x ^ B.natDegree)) hdiff
          have h1 : (y * (uPoly521.eval x / vPoly521.eval x) *
              B.eval (fPoly521.eval x / gPoly521.eval x) - 2 * y * B.eval x) *
              (vPoly521.eval x * gPoly521.eval x ^ B.natDegree) =
            y * (uPoly521.eval x * (gPoly521.eval x ^ B.natDegree *
              B.eval (fPoly521.eval x / gPoly521.eval x)) -
              2 * vPoly521.eval x * gPoly521.eval x ^ B.natDegree * B.eval x) := by
            field_simp [hv_ne]
          rw [h1] at hmul
          linear_combination hmul
        unfold fObs521
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow]
        have hsq := congrArg (· ^ 2) hWy
        have hy2_h : y ^ 2 = hPoly521.eval x := by rw [hh_eval]; exact hcurve
        have hpow2 : gPoly521.eval x ^ (2 * B.natDegree) = (gPoly521.eval x ^ B.natDegree) ^ 2 := by
          rw [mul_comm, pow_mul]
        rw [hpow2]
        linear_combination hsq - (wPoly521 B).eval x ^ 2 * hy2_h
      have hcard_le : Z.card ≤ (fObs521 B).natDegree :=
        Polynomial.card_le_degree_of_subset_roots (fun z hz => hfObs_root z hz)
      have hfdeg := natDegree_fObs521_le B
      have hBdeg : 2 * B.natDegree ≤ 3 * P.totalDegree := two_mul_natDegree_reduceB521_le P
      rw [hZcard] at hcard_le
      omega
  · have hA_root : ∀ z ∈ Z, z ∈ (Polynomial.C 2 * A - Polynomial.C (p521_n : ZMod p521_p)).roots := by
      intro z hz
      rw [Finset.mem_image] at hz
      rcases hz with ⟨k, hk, rfl⟩
      rw [Polynomial.mem_roots hA_const, Polynomial.IsRoot.def]
      exact hA_val k hk
    have hcard_le : Z.card ≤ (Polynomial.C 2 * A - Polynomial.C (p521_n : ZMod p521_p)).natDegree :=
      Polynomial.card_le_degree_of_subset_roots (fun z hz => hA_root z hz)
    have hdeg_le : (Polynomial.C 2 * A - Polynomial.C (p521_n : ZMod p521_p)).natDegree ≤ A.natDegree := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (by simp))
      exact le_trans Polynomial.natDegree_mul_le (by simp)
    have hAdeg : 2 * A.natDegree ≤ 3 * P.totalDegree := two_mul_natDegree_reduceA521_le P
    rw [hZcard] at hcard_le
    omega

/-- **100% UNCONDITIONAL Exact Polynomial-Degree Floor on Literal `NIST P-521`:**
Every bivariate polynomial `P ∈ 𝔽_{p521}[X, Y]` interpolating exact `NIST P-521` ECDLP on all
nonzero scalars satisfies `p521_n ≤ 24 * P.totalDegree + 31` (`2 ^ 516 < P.totalDegree`). -/
theorem p521_exact_poly_degree_ge (P : MvPolynomial (Fin 2) (ZMod p521_p))
    (hP : ∀ k : ℕ, 1 ≤ k → k < p521_n → P521PolyMatchesAt P k) :
    p521_n ≤ 24 * P.totalDegree + 31 := by
  have hn_odd : p521_n % 2 = 1 := by decide
  have hcard : (Finset.Icc 1 ((p521_n - 1) / 2)).card = (p521_n - 1) / 2 := by
    rw [Nat.card_Icc]; omega
  have h := p521_poly_degree_of_goodSet P (Finset.Icc 1 ((p521_n - 1) / 2)) (Finset.Subset.refl _)
    (fun k hk => by
      rw [Finset.mem_Icc] at hk
      exact ⟨hP k hk.1 (by omega), hP (p521_n - k) (by omega) (by omega),
        hP (2 * k) (by omega) (by omega)⟩)
  rw [hcard] at h
  omega

theorem p521_exact_poly_degree_gt_2pow516 (P : MvPolynomial (Fin 2) (ZMod p521_p))
    (hP : ∀ k : ℕ, 1 ≤ k → k < p521_n → P521PolyMatchesAt P k) :
    2 ^ 516 < P.totalDegree := by
  have h := p521_exact_poly_degree_ge P hP
  have hbound : 24 * 2 ^ 516 + 31 < p521_n := by unfold p521_n; norm_num
  omega

/-- **100% UNCONDITIONAL `7/8`-Approximate Polynomial-Degree Floor on Literal `NIST P-521`:**
Even agreeing on `≥ 7/8` of nonzero scalars forces `p521_n ≤ 96 * P.totalDegree + 128`
(`2 ^ 514 < P.totalDegree`). -/
theorem p521_partial_poly_degree_ge (P : MvPolynomial (Fin 2) (ZMod p521_p))
    (happrox : 8 * (open Classical in
      ((Finset.Icc 1 (p521_n - 1)).filter fun k => ¬ P521PolyMatchesAt P k).card) ≤ p521_n - 1) :
    p521_n ≤ 96 * P.totalDegree + 128 := by
  classical
  have hn_odd : p521_n % 2 = 1 := by decide
  let half := Finset.Icc 1 ((p521_n - 1) / 2)
  let bad := (Finset.Icc 1 (p521_n - 1)).filter fun k => ¬ P521PolyMatchesAt P k
  let bad1 := half.filter fun k => ¬ P521PolyMatchesAt P k
  let bad2 := half.filter fun k => ¬ P521PolyMatchesAt P (p521_n - k)
  let bad3 := half.filter fun k => ¬ P521PolyMatchesAt P (2 * k)
  let T := half \ (bad1 ∪ bad2 ∪ bad3)
  have hbad_bound : 8 * bad.card ≤ p521_n - 1 := by simpa only [bad] using happrox
  have hb1 : bad1.card ≤ bad.card := Finset.card_le_card (fun k hk => by
    simp only [bad1, bad, half, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
    exact ⟨⟨hk.1.1, by omega⟩, hk.2⟩)
  have hb2 : bad2.card ≤ bad.card := by
    refine Finset.card_le_card_of_injOn (fun k => p521_n - k) ?_ ?_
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
  have hhalf_card : half.card = (p521_n - 1) / 2 := by simp only [half, Nat.card_Icc]; omega
  have hT_card : half.card - (bad1 ∪ bad2 ∪ bad3).card ≤ T.card := Finset.le_card_sdiff _ _
  have hmatch : ∀ k ∈ T, P521PolyMatchesAt P k ∧ P521PolyMatchesAt P (p521_n - k) ∧
      P521PolyMatchesAt P (2 * k) := by
    intro k hk
    simp only [T, bad1, bad2, bad3, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter] at hk
    rcases hk with ⟨hk_half, hnot⟩
    refine ⟨?_, ?_, ?_⟩
    · by_contra h; exact hnot (Or.inl (Or.inl ⟨hk_half, h⟩))
    · by_contra h; exact hnot (Or.inl (Or.inr ⟨hk_half, h⟩))
    · by_contra h; exact hnot (Or.inr ⟨hk_half, h⟩)
  have hdeg := p521_poly_degree_of_goodSet P T Finset.sdiff_subset hmatch
  omega

theorem p521_partial_poly_degree_gt_2pow514 (P : MvPolynomial (Fin 2) (ZMod p521_p))
    (happrox : 8 * (open Classical in
      ((Finset.Icc 1 (p521_n - 1)).filter fun k => ¬ P521PolyMatchesAt P k).card) ≤ p521_n - 1) :
    2 ^ 514 < P.totalDegree := by
  have h := p521_partial_poly_degree_ge P happrox
  have hbound : 96 * 2 ^ 514 + 128 < p521_n := by unfold p521_n; norm_num
  omega

private theorem degree_floor' {d k n : ℕ} (hd : 2 ^ k < d) (hle : d ≤ 2 ^ n) : k + 1 ≤ n := by
  have hlt : 2 ^ k < 2 ^ n := lt_of_lt_of_le hd hle
  have hk : k < n := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
  omega

/-- **100% UNCONDITIONAL Border Arithmetic-Circuit (`ValiantCircuit`) Floor on Literal `NIST P-521` (Exact):**
ANY unrestricted border arithmetic SLP over `𝔽_{p521}` (zero depth, homogeneity, or multilinearity
restrictions; free additions/subtractions/constants) whose limit polynomial functionally agrees with
`NIST P-521` ECDLP at the `p521_n - 1` nonzero points requires **`517 ≤ c.mulSize ∧ 517 ≤ c.mulDepth`**.
*(Algebraic model over `𝔽_{p521}`; implies nothing about Boolean circuit size.)* -/
theorem p521_exact_ecdlp_border_floor
    {f : MvPolynomial (Fin 2) (ZMod p521_p)}
    {c : ValiantCircuit (LaurentSeries (ZMod p521_p)) (Fin 2)}
    (h : BorderOutput f c.toPoly)
    (hf : ∀ k : ℕ, 1 ≤ k → k < p521_n → P521PolyMatchesAt f k) :
    517 ≤ c.mulSize ∧ 517 ≤ c.mulDepth := by
  have hd : 2 ^ 516 < f.totalDegree := p521_exact_poly_degree_gt_2pow516 f hf
  exact ⟨degree_floor' hd (h.totalDegree_le.trans c.totalDegree_le_two_pow_mulSize),
    degree_floor' hd (h.totalDegree_le.trans c.totalDegree_le_two_pow_mulDepth)⟩

/-- **100% UNCONDITIONAL Border Arithmetic-Circuit Floor on Literal `NIST P-521` (`7/8`-Approximate):**
Even agreeing on `≥ 7/8` of nonzero scalars requires **`515 ≤ c.mulSize ∧ 515 ≤ c.mulDepth`**! -/
theorem p521_seven_eighths_ecdlp_border_floor
    {f : MvPolynomial (Fin 2) (ZMod p521_p)}
    {c : ValiantCircuit (LaurentSeries (ZMod p521_p)) (Fin 2)}
    (h : BorderOutput f c.toPoly)
    (happrox : 8 * (open Classical in
      ((Finset.Icc 1 (p521_n - 1)).filter fun k => ¬ P521PolyMatchesAt f k).card) ≤ p521_n - 1) :
    515 ≤ c.mulSize ∧ 515 ≤ c.mulDepth := by
  have hd : 2 ^ 514 < f.totalDegree := p521_partial_poly_degree_gt_2pow514 f happrox
  exact ⟨degree_floor' hd (h.totalDegree_le.trans c.totalDegree_le_two_pow_mulSize),
    degree_floor' hd (h.totalDegree_le.trans c.totalDegree_le_two_pow_mulDepth)⟩

/-! ## 7. Honest Method Ceilings & `𝔽₂` Multiplicative-Complexity Obstruction -/

private theorem eval_aeval_X0 (Q : (ZMod p521_p)[X]) (x y : ZMod p521_p) :
    MvPolynomial.eval ![x, y]
      (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod p521_p)) Q) =
    Q.eval x := by
  induction Q using Polynomial.induction_on' with
  | add p q ihp ihq => simp [ihp, ihq]
  | monomial m a => simp [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]

private theorem totalDegree_finset_sum_le {ι : Type*} (t : Finset ι)
    (g : ι → MvPolynomial (Fin 2) (ZMod p521_p)) (d : ℕ)
    (hle : ∀ i ∈ t, (g i).totalDegree ≤ d) : (∑ i ∈ t, g i).totalDegree ≤ d := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a u ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (MvPolynomial.totalDegree_add _ _)
      (max_le (hle a (Finset.mem_insert_self a u))
        (ih fun i hi => hle i (Finset.mem_insert_of_mem hi)))

private theorem totalDegree_aeval_X0_le (Q : (ZMod p521_p)[X]) :
    (Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod p521_p)) Q).totalDegree ≤
      Q.natDegree := by
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow Q, map_sum]
  refine totalDegree_finset_sum_le _ _ Q.natDegree fun i hi => ?_
  rw [Finset.mem_range] at hi
  simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, MvPolynomial.algebraMap_eq]
  have h1 : (MvPolynomial.C (Q.coeff i) *
      (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod p521_p)) ^ i).totalDegree ≤
      (MvPolynomial.C (Q.coeff i) : MvPolynomial (Fin 2) (ZMod p521_p)).totalDegree +
      ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod p521_p)) ^ i).totalDegree :=
    MvPolynomial.totalDegree_mul _ _
  have h2 : (MvPolynomial.C (Q.coeff i) : MvPolynomial (Fin 2) (ZMod p521_p)).totalDegree = 0 := by simp
  have h3 : ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod p521_p)) ^ i).totalDegree ≤ i := by
    rw [MvPolynomial.totalDegree_X_pow]
  omega

private theorem totalDegree_C_add_Y_mul_aeval_X0 (c : ZMod p521_p) (Q : (ZMod p521_p)[X]) :
    (MvPolynomial.C c + MvPolynomial.X (1 : Fin 2) *
      Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod p521_p)) Q).totalDegree ≤
      Q.natDegree + 1 := by
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by simp) ?_)
  have h1 := MvPolynomial.totalDegree_mul
    (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod p521_p))
    (Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod p521_p)) Q)
  have h2 : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod p521_p)).totalDegree = 1 := by simp
  have h3 := totalDegree_aeval_X0_le Q
  omega

private theorem exact_interpolant_degree_ceiling_aux
    (N : ℕ) (hN_odd : N % 2 = 1) (hN_half_pos : 0 < (N - 1) / 2)
    (px py : ℕ → ZMod p521_p)
    (hinj : Set.InjOn px (Finset.Icc 1 ((N - 1) / 2) : Set ℕ))
    (hy_ne : ∀ k, 1 ≤ k → k < N → py k ≠ 0)
    (hneg : ∀ k, 1 ≤ k → k < N → px (N - k) = px k ∧ py (N - k) = -py k) :
    ∃ P : MvPolynomial (Fin 2) (ZMod p521_p),
      (∀ k : ℕ, 1 ≤ k → k < N → MvPolynomial.eval ![px k, py k] P = (k : ZMod p521_p)) ∧
      P.totalDegree ≤ (N - 1) / 2 := by
  classical
  let s : Finset ℕ := Finset.Icc 1 ((N - 1) / 2)
  have hs_card : s.card = (N - 1) / 2 := by simp [s, Nat.card_Icc]
  have hs_pos : 0 < s.card := hs_card ▸ hN_half_pos
  let r : ℕ → ZMod p521_p := fun k => ((k : ZMod p521_p) - (N : ZMod p521_p) / 2) / py k
  let B : (ZMod p521_p)[X] := Lagrange.interpolate s px r
  let P : MvPolynomial (Fin 2) (ZMod p521_p) :=
    MvPolynomial.C ((N : ZMod p521_p) / 2) +
      MvPolynomial.X (1 : Fin 2) *
        Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod p521_p)) B
  have hB_deg : B.natDegree < s.card := by
    have hlt := Lagrange.degree_interpolate_lt r hinj
    by_cases hB0 : B = 0
    · rw [hB0, Polynomial.natDegree_zero]; exact hs_pos
    · rw [Polynomial.degree_eq_natDegree hB0] at hlt
      exact WithBot.coe_lt_coe.mp hlt
  have hB_eval : ∀ k ∈ s, B.eval (px k) = r k := fun k hk =>
    Lagrange.eval_interpolate_at_node r hinj hk
  have hP_eval : ∀ x y : ZMod p521_p,
      MvPolynomial.eval ![x, y] P = (N : ZMod p521_p) / 2 + y * B.eval x := by
    intro x y
    simp only [P, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [eval_aeval_X0 B x y]
  have hP_deg_le : P.totalDegree ≤ B.natDegree + 1 :=
    totalDegree_C_add_Y_mul_aeval_X0 ((N : ZMod p521_p) / 2) B
  have hP_deg_half : P.totalDegree ≤ (N - 1) / 2 := by
    have h1 : B.natDegree + 1 ≤ s.card := Nat.succ_le_of_lt hB_deg
    rw [hs_card] at h1
    exact le_trans hP_deg_le h1
  refine ⟨P, fun k hk1 hkN => ?_, hP_deg_half⟩
  rw [hP_eval]
  by_cases hhalf : k ≤ (N - 1) / 2
  · have hks : k ∈ s := Finset.mem_Icc.mpr ⟨hk1, hhalf⟩
    have hy := hy_ne k hk1 hkN
    rw [hB_eval k hks]
    dsimp only [r]
    rw [mul_div_cancel₀ _ hy]
    ring
  · set j := N - k
    have hj1 : 1 ≤ j := by omega
    have hj_half : j ≤ (N - 1) / 2 := by omega
    have hjs : j ∈ s := Finset.mem_Icc.mpr ⟨hj1, hj_half⟩
    have hyj := hy_ne j hj1 (by omega)
    have hnegj := hneg j hj1 (by omega)
    have hkj : N - j = k := by omega
    rw [hkj] at hnegj
    rw [hnegj.1, hnegj.2, hB_eval j hjs]
    dsimp only [r]
    have hsum : (j : ZMod p521_p) + (k : ZMod p521_p) = (N : ZMod p521_p) := by
      rw [← Nat.cast_add, show j + k = N by omega]
    have h2 := two_ne_zero_p521
    have hhalf2 : 2 * ((N : ZMod p521_p) / 2) = (N : ZMod p521_p) := by
      field_simp [h2]
    have hcancel : -py j * (((j : ZMod p521_p) - (N : ZMod p521_p) / 2) / py j) =
        -((j : ZMod p521_p) - (N : ZMod p521_p) / 2) := by
      rw [neg_mul, mul_div_cancel₀ _ hyj]
    rw [hcancel]
    linear_combination hhalf2 - hsum

/-- **Exact Degree-Method Ceiling on Literal `NIST P-521` (`p521_exact_interpolant_degree_ceiling`):**
Constructs an explicit exact bivariate interpolant `P(X, Y) = (n/2) + Y · B(X)` via Lagrange
interpolation on the `(p521_n - 1) / 2` distinct `X`-coordinates, with
**`P.totalDegree ≤ (p521_n - 1) / 2 < 2 ^ 520`**!
Therefore, NO Strassen degree bound (`deg ≤ 2^{mulSize}`) can EVER certify `mulSize > 520` on
`NIST P-521` (and we are already at `517` vs. ceiling `520`)! -/
theorem p521_exact_interpolant_degree_ceiling :
    ∃ P : MvPolynomial (Fin 2) (ZMod p521_p),
      (∀ k : ℕ, 1 ≤ k → k < p521_n → P521PolyMatchesAt P k) ∧
      P.totalDegree ≤ (p521_n - 1) / 2 ∧
      P.totalDegree < 2 ^ 520 := by
  obtain ⟨P, hmatch, hdeg⟩ := exact_interpolant_degree_ceiling_aux p521_n
    (by unfold p521_n; norm_num) (by unfold p521_n; norm_num)
    pt521X pt521Y pt521X_injOn_half
    (fun k hk1 hkn => (pt521_spec hk1 hkn).2.2.1)
    (fun k hk1 hkn => pt521_neg hk1 hkn)
  have hlt : (p521_n - 1) / 2 < 2 ^ 520 := by unfold p521_n; norm_num
  exact ⟨P, hmatch, hdeg, lt_of_le_of_lt hdeg hlt⟩

/-- **Numeric Parity Check (`p521_and_secp256k1_lsb_support_even`):**
Verifies `p521_n ≡ 1 (mod 8)` and `Secp256k1.n ≡ 1 (mod 8)`, so the integer count
`⌈((n - 1) / 2) / 2⌉` is even on both curves (the numeric precondition behind why the standard
odd-support maximal-`𝔽₂`-degree criterion does not apply to `x(kG) ↦ lsb(min(k, n - k))`). -/
theorem p521_and_secp256k1_lsb_support_even :
    p521_n % 8 = 1 ∧
    ((p521_n - 1) / 2 + 1) / 2 % 2 = 0 ∧
    Secp256k1.n % 8 = 1 ∧
    ((Secp256k1.n - 1) / 2 + 1) / 2 % 2 = 0 := by
  exact ⟨by decide, by decide, by decide, by decide⟩

end RhoFloor.P521ArithmeticVPFloor
