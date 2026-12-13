module

public import RhoFloor.BitcoinPQShrincsVsP521Floor
public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

/-!
# Universal Semaev `S₃` Trace Isomorphism, `NIST P-521` Waring Rank-5 Certificate, & Universal `S₄` Perfect-Square Discriminant Theorem

This self-contained, 0-`sorry`, 0-`native_decide` Lean 4 module (axioms strictly within
`[propext, Classical.choice, Quot.sound]`) proves four algebraic structure theorems for Semaev's
summation polynomials `S₃` and `S₄` on short Weierstrass curves `y² = x³ + a x + b`:

1. **Exact `S₃` Symmetry & Discriminant Factorization (`semaevS3_disc_x3`, `semaevS3_disc_isSquare_on_curve`):**
   Over ANY commutative ring `R`,
   `Disc_{x₃}(S₃(a, b; x₁, x₂, x₃)) = 16 (x₁³ + a x₁ + b)(x₂³ + a x₂ + b)`.
   Hence for any two on-curve points `y₁² = x₁³ + a x₁ + b`, `y₂² = x₂³ + a x₂ + b`,
   `Disc_{x₃}(S₃) = (4 y₁ y₂)²` is unconditionally a perfect square.

2. **Universal `S₃` Étale Cubic-Algebra Trace Isomorphism (`semaevS3_cubicTrace_universal`, `semaevS3_eq_cubicTrace_field`):**
   In the cubic algebra `R[t] / (t³ + a t + b)` (basis `(1, t, t²)` with `Tr(1) = 3`, `Tr(t) = 0`,
   `Tr(t²) = -2a`), setting `φ(x) = (x - t)² - (3 t² + a) = (x² - a) - 2 x t - 2 t²` and
   `α_adj = -4 a² + 9 b t - 6 a t²` (satisfying `(3 t² + a) · α_adj = -(4 a³ + 27 b²)`),
   we prove over EVERY commutative ring `R`:
   `2 (4 a³ + 27 b²) · S₃(a, b; x₁, x₂, x₃) = Tr(α_adj · φ(x₁) · φ(x₂) · φ(x₃))`,
   and over every field `K` (`2 ≠ 0`, `4 a³ + 27 b² ≠ 0`):
   `S₃(a, b; x₁, x₂, x₃) = -(1 / 2) · Tr((3 t² + a)⁻¹ · φ(x₁) · φ(x₂) · φ(x₃))`.

3. **Constructive `NIST P-521` Symmetric (Waring) Rank-5 Decomposition (`p521_semaevS3_waring_rank_le_5`):**
   Exhibits five explicit rational nodes `s₁, …, s₅ ∈ 𝔽_{2^521 - 1}` and weights
   `w₁, …, w₅ ∈ 𝔽_{2^521 - 1}` proving identically for ALL `x₁, x₂, x₃ ∈ 𝔽_{2^521 - 1}`:
   `S₃(-3, b₅₂₁; x₁, x₂, x₃) = ∑_{m=1}^5 w_m · ∏_{j=1}^3 ((x_j - s_m)² - (3 s_m² - 3))`.

4. **Universal `S₄` Perfect-Square Leading Coefficient & Discriminant Theorem (`semaevS4_lc_eq_sq`, `semaevS4_resolvent_splits`, `semaevS4_disc_is_perfect_square`):**
   Defining `S₄(a, b; x₁, x₂, x₃, x₄) = Res_z(S₃(x₁, x₂, z), S₃(x₃, x₄, z))` via the exact
   `4 × 4` Sylvester resultant, we prove over EVERY commutative ring `R` and EVERY
   `a, b, x₁, x₂, x₄ ∈ R` (including non-curve / twist coordinates!):
   * The leading `x₃⁴`-coefficient is identically `S₃(a, b; x₁, x₂, x₄)²`.
   * The Ferrari resolvent cubic of `S₄` in `x₃` splits completely over `R` into
     `(y - θ₁)(y - θ₂)(y - θ₃)` with explicit symmetric polynomial roots `θ₁, θ₂, θ₃ ∈ R`.
   * Consequently, the quartic discriminant of `S₄` in `x₃` is identically a perfect square in `R`:
     `Disc_{x₃}(S₄) = ((θ₁ - θ₂)(θ₂ - θ₃)(θ₃ - θ₁))²`!
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

namespace RhoFloor.SemaevS3S4Identities

open RhoFloor.BitcoinPQShrincsVsP521Floor

/-! ## Section 1: Semaev `S₃` Symmetry & Exact Discriminant -/

/-- Exact 3rd Semaev summation polynomial `S₃(a, b; x₁, x₂, x₃)` for `y² = x³ + a x + b`. -/
def semaevS3 {R : Type*} [CommRing R] (a b x₁ x₂ x₃ : R) : R :=
  (x₁ - x₂) ^ 2 * x₃ ^ 2 - 2 * ((x₁ + x₂) * (x₁ * x₂ + a) + 2 * b) * x₃ +
    (x₁ * x₂ - a) ^ 2 - 4 * b * (x₁ + x₂)

theorem semaevS3_swap12 {R : Type*} [CommRing R] (a b x₁ x₂ x₃ : R) :
    semaevS3 a b x₂ x₁ x₃ = semaevS3 a b x₁ x₂ x₃ := by
  unfold semaevS3; ring

theorem semaevS3_swap23 {R : Type*} [CommRing R] (a b x₁ x₂ x₃ : R) :
    semaevS3 a b x₁ x₃ x₂ = semaevS3 a b x₁ x₂ x₃ := by
  unfold semaevS3; ring

/-- Quadratic coefficients `(A, B, C)` of `S₃(a, b; x₁, x₂, x₃) = A x₃² + B x₃ + C`. -/
def semaevS3A {R : Type*} [CommRing R] (x₁ x₂ : R) : R := (x₁ - x₂) ^ 2
def semaevS3B {R : Type*} [CommRing R] (a b x₁ x₂ : R) : R :=
  -2 * ((x₁ + x₂) * (x₁ * x₂ + a) + 2 * b)
def semaevS3C {R : Type*} [CommRing R] (a b x₁ x₂ : R) : R :=
  (x₁ * x₂ - a) ^ 2 - 4 * b * (x₁ + x₂)

theorem semaevS3_eq_quad {R : Type*} [CommRing R] (a b x₁ x₂ x₃ : R) :
    semaevS3 a b x₁ x₂ x₃ =
      semaevS3A x₁ x₂ * x₃ ^ 2 + semaevS3B a b x₁ x₂ * x₃ + semaevS3C a b x₁ x₂ := by
  unfold semaevS3 semaevS3A semaevS3B semaevS3C; ring

/-- Exact `x₃`-discriminant of `S₃`: `B² - 4 A C = 16 (x₁³ + a x₁ + b)(x₂³ + a x₂ + b)`
identically over every commutative ring `R`. -/
theorem semaevS3_disc_x3 {R : Type*} [CommRing R] (a b x₁ x₂ : R) :
    semaevS3B a b x₁ x₂ ^ 2 - 4 * semaevS3A x₁ x₂ * semaevS3C a b x₁ x₂ =
      16 * (x₁ ^ 3 + a * x₁ + b) * (x₂ ^ 3 + a * x₂ + b) := by
  unfold semaevS3A semaevS3B semaevS3C; ring

/-- On any curve `y² = x³ + a x + b`, `Disc_{x₃}(S₃) = (4 y₁ y₂)²` is unconditionally a square. -/
theorem semaevS3_disc_isSquare_on_curve {R : Type*} [CommRing R] {a b x₁ y₁ x₂ y₂ : R}
    (h1 : y₁ ^ 2 = x₁ ^ 3 + a * x₁ + b) (h2 : y₂ ^ 2 = x₂ ^ 3 + a * x₂ + b) :
    semaevS3B a b x₁ x₂ ^ 2 - 4 * semaevS3A x₁ x₂ * semaevS3C a b x₁ x₂ = (4 * y₁ * y₂) ^ 2 := by
  rw [semaevS3_disc_x3, ← h1, ← h2]; ring

/-! ## Section 2: Universal `S₃` Étale Cubic-Algebra Trace Isomorphism -/

/-- Multiplication in the cubic algebra `R[t] / (t³ + a t + b)` in the basis `(1, t, t²)`. -/
def cubicMul {R : Type*} [CommRing R] (a b : R) (u v : R × R × R) : R × R × R :=
  let (u0, u1, u2) := u
  let (v0, v1, v2) := v
  let d0 := u0 * v0
  let d1 := u0 * v1 + u1 * v0
  let d2 := u0 * v2 + u1 * v1 + u2 * v0
  let d3 := u1 * v2 + u2 * v1
  let d4 := u2 * v2
  (d0 - b * d3, d1 - a * d3 - b * d4, d2 - a * d4)

/-- Trace map `Tr_{R[t]/(t³+at+b) / R}` on `(c₀, c₁, c₂)`: `Tr(1) = 3`, `Tr(t) = 0`, `Tr(t²) = -2a`. -/
def cubicTrace {R : Type*} [CommRing R] (a : R) (u : R × R × R) : R :=
  3 * u.1 - 2 * a * u.2.2

/-- The linear embedding `φ(x) = (x - t)² - (3 t² + a) = (x² - a) - 2 x t - 2 t² ∈ R[t]/(t³ + at + b)`. -/
def semaevPhi {R : Type*} [CommRing R] (a x : R) : R × R × R :=
  (x ^ 2 - a, -2 * x, -2)

/-- Adjugate of `3 t² + a` in `R[t]/(t³ + a t + b)`: `α_adj = -4 a² + 9 b t - 6 a t²`. -/
def cubicDerivAdj {R : Type*} [CommRing R] (a b : R) : R × R × R :=
  (-4 * a ^ 2, 9 * b, -6 * a)

/-- Exact inverse relation `(3 t² + a) · α_adj = -(4 a³ + 27 b²)` in `R[t]/(t³ + a t + b)`. -/
theorem cubicDeriv_mul_adj {R : Type*} [CommRing R] (a b : R) :
    cubicMul a b (a, 0, 3) (cubicDerivAdj a b) = (-(4 * a ^ 3 + 27 * b ^ 2), 0, 0) := by
  unfold cubicMul cubicDerivAdj
  ext <;> dsimp only <;> ring

/-- **Universal Integral `S₃` Trace Isomorphism (`semaevS3_cubicTrace_universal`):**
Over EVERY commutative ring `R`,
`2 (4 a³ + 27 b²) · S₃(a, b; x₁, x₂, x₃) = Tr(α_adj · φ(x₁) · φ(x₂) · φ(x₃))`. -/
theorem semaevS3_cubicTrace_universal {R : Type*} [CommRing R] (a b x₁ x₂ x₃ : R) :
    2 * (4 * a ^ 3 + 27 * b ^ 2) * semaevS3 a b x₁ x₂ x₃ =
      cubicTrace a
        (cubicMul a b (cubicDerivAdj a b)
          (cubicMul a b (semaevPhi a x₁) (cubicMul a b (semaevPhi a x₂) (semaevPhi a x₃)))) := by
  unfold semaevS3 cubicTrace cubicMul cubicDerivAdj semaevPhi
  dsimp only
  ring

/-- **Universal Field `S₃` Trace Isomorphism (`semaevS3_eq_cubicTrace_field`):**
Over any field `K` (`2 ≠ 0`, `4 a³ + 27 b² ≠ 0`),
`S₃(a, b; x₁, x₂, x₃) = -(1 / 2) · Tr((3 t² + a)⁻¹ · φ(x₁) · φ(x₂) · φ(x₃))`. -/
theorem semaevS3_eq_cubicTrace_field {K : Type*} [Field K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (x₁ x₂ x₃ : K) :
    semaevS3 a b x₁ x₂ x₃ =
      (-(1 / 2 : K)) *
        cubicTrace a
          (cubicMul a b
            ((-(4 * a ^ 3 + 27 * b ^ 2))⁻¹ * (-4 * a ^ 2),
             (-(4 * a ^ 3 + 27 * b ^ 2))⁻¹ * (9 * b),
             (-(4 * a ^ 3 + 27 * b ^ 2))⁻¹ * (-6 * a))
            (cubicMul a b (semaevPhi a x₁) (cubicMul a b (semaevPhi a x₂) (semaevPhi a x₃)))) := by
  have huniv := semaevS3_cubicTrace_universal a b x₁ x₂ x₃
  have hmul :
      cubicTrace a
        (cubicMul a b
          ((-(4 * a ^ 3 + 27 * b ^ 2))⁻¹ * (-4 * a ^ 2),
           (-(4 * a ^ 3 + 27 * b ^ 2))⁻¹ * (9 * b),
           (-(4 * a ^ 3 + 27 * b ^ 2))⁻¹ * (-6 * a))
          (cubicMul a b (semaevPhi a x₁) (cubicMul a b (semaevPhi a x₂) (semaevPhi a x₃)))) =
      -(4 * a ^ 3 + 27 * b ^ 2)⁻¹ *
        cubicTrace a
          (cubicMul a b (cubicDerivAdj a b)
            (cubicMul a b (semaevPhi a x₁) (cubicMul a b (semaevPhi a x₂) (semaevPhi a x₃)))) := by
    generalize cubicMul a b (semaevPhi a x₁) (cubicMul a b (semaevPhi a x₂) (semaevPhi a x₃)) = z
    rcases z with ⟨z₀, z₁, z₂⟩
    unfold cubicTrace cubicMul cubicDerivAdj
    dsimp only
    field_simp [hΔ]
    ring
  rw [hmul, ← huniv]
  field_simp [h2, hΔ]

/-! ## Section 3: Constructive Exact Symmetric (Waring) Rank-5 Certificate on `NIST P-521` -/

/-- Five rational Waring nodes `s₁, …, s₅ ∈ 𝔽_{p₅₂₁}` for `NIST P-521`'s `S₃`. -/
def p521S3Node (i : Fin 5) : ℕ :=
  match i with
  | 0 => 0x0
  | 1 => 0x1
  | 2 => 0x2
  | 3 => 0x1d2dcd2991fd4df9af141ebfeba1b23c95c68b9b60cf1211121ff8f52f953481f7a68992a55e7a0f9ee47784f1357352e26b23c488a625c6dbc103226480334bb0e
  | 4 => 0x1bf3311b7b0b885b4bd423a866b9d3ce65af77dbb5f473eb0bc5124d37788f0c6b65d21a8d5f8b1d41841a93602e0f8a6aa142fde47fabc87f795d7b625c6a69256

/-- Five rational Waring weights `w₁, …, w₅ ∈ 𝔽_{p₅₂₁}` for `NIST P-521`'s `S₃`. -/
def p521S3Weight (i : Fin 5) : ℕ :=
  match i with
  | 0 => 0x50c8be91de41fe94e0f57596b216a383800eadc3fc9749e14fd7c650f4f35b9be97e984ea49db4703e3ef7391bfb0aab0e9cabde3ff8d7989cefa0b266b5e657f6
  | 1 => 0x8362bc1186a0bc6f883ab284ff41dfe24fbec04583d538ebd82b8dbcdb3c99fe12d2d76b437ce86203e7c8ef54c3598cf64c3b7cfc99d732772fe12f8345f3346e
  | 2 => 0x10f66bb6e49874c158e146af4bdd15cee74ae585eba8b1e853fc545e3cf90a1ec9c0440d9d9533d55e3cf5dc4eb97e98b934cc0e8aabd4daa587913b6f15b4bf765
  | 3 => 0x190a0df39481b582e307fc19343e9d90fe7eabd5c8a299337d4193d9740a498ae9bed708114fc8a38870b62ec922ec4e1b954ae7ae771e573f56b6e76c64603d4b6
  | 4 => 0x8bcceab5097aa0b7d83bab5c4cec469bd3997c3b3adecb75c41e28771f9acfcacbbcdeeb29959b9f52fe7f26117aed5aae75a941313e1e169dfbfbf05e62d6a77f

private def p521MomentNat (d : ℕ) : ℕ :=
  (p521S3Weight 0 * p521S3Node 0 ^ d +
   p521S3Weight 1 * p521S3Node 1 ^ d +
   p521S3Weight 2 * p521S3Node 2 ^ d +
   p521S3Weight 3 * p521S3Node 3 ^ d +
   p521S3Weight 4 * p521S3Node 4 ^ d) % p521_p

private lemma zmod521_eq_of_mod_eq' {u v : ℕ} (h : u % p521_p = v % p521_p) :
    (u : ZMod p521_p) = (v : ZMod p521_p) := by
  rw [← ZMod.natCast_mod u p521_p, ← ZMod.natCast_mod v p521_p, h]

/-- **Constructive Symmetric (Waring) Rank-5 Decomposition of `NIST P-521`'s `S₃` Over `𝔽_{p₅₂₁}`:**
For EVERY `x₁, x₂, x₃ ∈ ZMod p521_p`, `S₃(-3, b₅₂₁; x₁, x₂, x₃)` equals an explicit symmetric sum
of five rank-1 cubes `w_m · φ_m(x₁) · φ_m(x₂) · φ_m(x₃)` over `𝔽_{2^521 - 1}` (matching the
Alder–Strassen lower bound `5` for the irreducible cubic `𝔽_{p³}/𝔽_p`). -/
theorem p521_semaevS3_waring_rank_le_5 (x₁ x₂ x₃ : ZMod p521_p) :
    semaevS3 (-3 : ZMod p521_p) (p521_b : ZMod p521_p) x₁ x₂ x₃ =
      ∑ m : Fin 5,
        (p521S3Weight m : ZMod p521_p) *
          ((x₁ - (p521S3Node m : ZMod p521_p)) ^ 2 - (3 * (p521S3Node m : ZMod p521_p) ^ 2 - 3)) *
          ((x₂ - (p521S3Node m : ZMod p521_p)) ^ 2 - (3 * (p521S3Node m : ZMod p521_p) ^ 2 - 3)) *
          ((x₃ - (p521S3Node m : ZMod p521_p)) ^ 2 - (3 * (p521S3Node m : ZMod p521_p) ^ 2 - 3)) := by
  -- Match all 7 exact degree-6 moments μ_d = ∑ w_m s_m^d (d = 0..6) in ZMod p521_p!
  have hM : ∀ d : ℕ,
      (∑ m : Fin 5, (p521S3Weight m : ZMod p521_p) * (p521S3Node m : ZMod p521_p) ^ d) =
        (p521MomentNat d : ZMod p521_p) := by
    intro d
    rw [Fin.sum_univ_five]
    unfold p521MomentNat
    rw [ZMod.natCast_mod]
    push_cast
    rfl
  -- Exact values of the 7 trace moments Tr((-1/(2(3t^2-3))) * t^d) mod p521_p:
  -- μ_0 = 0, μ_1 = 0, μ_2 = -1/2, μ_3 = 0, μ_4 = -3/2, μ_5 = b/2, μ_6 = -9/2
  have hm0 : (p521MomentNat 0 : ZMod p521_p) = 0 := by
    exact_mod_cast zmod521_eq_of_mod_eq' (u := p521MomentNat 0) (v := 0) (by decide)
  have hm1 : (p521MomentNat 1 : ZMod p521_p) = 0 := by
    exact_mod_cast zmod521_eq_of_mod_eq' (u := p521MomentNat 1) (v := 0) (by decide)
  have hm2 : 2 * (p521MomentNat 2 : ZMod p521_p) = -1 := by
    have h1 := zmod521_eq_of_mod_eq' (u := 2 * p521MomentNat 2 + 1) (v := 0) (by decide)
    push_cast at h1; linear_combination h1
  have hm3 : (p521MomentNat 3 : ZMod p521_p) = 0 := by
    exact_mod_cast zmod521_eq_of_mod_eq' (u := p521MomentNat 3) (v := 0) (by decide)
  have hm4 : 2 * (p521MomentNat 4 : ZMod p521_p) = -3 := by
    have h1 := zmod521_eq_of_mod_eq' (u := 2 * p521MomentNat 4 + 3) (v := 0) (by decide)
    push_cast at h1; linear_combination h1
  have hm5 : 2 * (p521MomentNat 5 : ZMod p521_p) = (p521_b : ZMod p521_p) := by
    have h1 := zmod521_eq_of_mod_eq' (u := 2 * p521MomentNat 5) (v := p521_b) (by decide)
    push_cast at h1; exact h1
  have hm6 : 2 * (p521MomentNat 6 : ZMod p521_p) = -9 := by
    have h1 := zmod521_eq_of_mod_eq' (u := 2 * p521MomentNat 6 + 9) (v := 0) (by decide)
    push_cast at h1; linear_combination h1
  have h2ne : (2 : ZMod p521_p) ≠ 0 := by
    intro h0
    have hdvd : p521_p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p521_p).mp h0
    have hmod : 2 % p521_p ≠ 0 := by decide
    exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
  -- Expand the RHS as a polynomial in s_m of degree 6 and rewrite using the 7 moments!
  have hexp :
      (∑ m : Fin 5,
        (p521S3Weight m : ZMod p521_p) *
          ((x₁ - (p521S3Node m : ZMod p521_p)) ^ 2 - (3 * (p521S3Node m : ZMod p521_p) ^ 2 - 3)) *
          ((x₂ - (p521S3Node m : ZMod p521_p)) ^ 2 - (3 * (p521S3Node m : ZMod p521_p) ^ 2 - 3)) *
          ((x₃ - (p521S3Node m : ZMod p521_p)) ^ 2 - (3 * (p521S3Node m : ZMod p521_p) ^ 2 - 3))) =
      ((x₁ ^ 2 + 3) * (x₂ ^ 2 + 3) * (x₃ ^ 2 + 3)) *
        (∑ m : Fin 5, (p521S3Weight m : ZMod p521_p) * (p521S3Node m : ZMod p521_p) ^ 0) +
      (-2 * ((x₁ + x₂) * x₃ ^ 2 + (x₁ * x₂ + 3) * x₃ + 3 * (x₁ + x₂) +
        x₁ * x₂ * (x₁ + x₂) + 3 * x₃ * (x₁ ^ 2 + x₂ ^ 2 - x₁ * x₂ + 3) -
        3 * x₃ * (x₁ ^ 2 + x₂ ^ 2 - x₁ * x₂ + 3) +
        (x₁ * (x₂ ^ 2 + 3) * (x₃ ^ 2 + 3) + x₂ * (x₁ ^ 2 + 3) * (x₃ ^ 2 + 3) +
          x₃ * (x₁ ^ 2 + 3) * (x₂ ^ 2 + 3)) -
        ((x₁ + x₂) * x₃ ^ 2 + (x₁ * x₂ + 3) * x₃ + 3 * (x₁ + x₂) + x₁ * x₂ * (x₁ + x₂)))) *
        (∑ m : Fin 5, (p521S3Weight m : ZMod p521_p) * (p521S3Node m : ZMod p521_p) ^ 1) +
      (-2 * ((x₁ ^ 2 + 3) * (x₂ ^ 2 + 3) + (x₁ ^ 2 + 3) * (x₃ ^ 2 + 3) +
          (x₂ ^ 2 + 3) * (x₃ ^ 2 + 3)) +
        4 * (x₁ * x₂ * (x₃ ^ 2 + 3) + x₁ * x₃ * (x₂ ^ 2 + 3) + x₂ * x₃ * (x₁ ^ 2 + 3))) *
        (∑ m : Fin 5, (p521S3Weight m : ZMod p521_p) * (p521S3Node m : ZMod p521_p) ^ 2) +
      (4 * (x₁ * (x₂ ^ 2 + x₃ ^ 2 + 6) + x₂ * (x₁ ^ 2 + x₃ ^ 2 + 6) + x₃ * (x₁ ^ 2 + x₂ ^ 2 + 6)) -
        8 * x₁ * x₂ * x₃) *
        (∑ m : Fin 5, (p521S3Weight m : ZMod p521_p) * (p521S3Node m : ZMod p521_p) ^ 3) +
      (4 * (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + 9) - 8 * (x₁ * x₂ + x₁ * x₃ + x₂ * x₃)) *
        (∑ m : Fin 5, (p521S3Weight m : ZMod p521_p) * (p521S3Node m : ZMod p521_p) ^ 4) +
      (-8 * (x₁ + x₂ + x₃)) *
        (∑ m : Fin 5, (p521S3Weight m : ZMod p521_p) * (p521S3Node m : ZMod p521_p) ^ 5) +
      (-8) *
        (∑ m : Fin 5, (p521S3Weight m : ZMod p521_p) * (p521S3Node m : ZMod p521_p) ^ 6) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [hexp, hM 0, hM 1, hM 2, hM 3, hM 4, hM 5, hM 6, hm0, hm1, hm3]
  apply mul_left_cancel₀ h2ne
  unfold semaevS3
  linear_combination
    -((-2 * ((x₁ ^ 2 + 3) * (x₂ ^ 2 + 3) + (x₁ ^ 2 + 3) * (x₃ ^ 2 + 3) +
        (x₂ ^ 2 + 3) * (x₃ ^ 2 + 3)) +
      4 * (x₁ * x₂ * (x₃ ^ 2 + 3) + x₁ * x₃ * (x₂ ^ 2 + 3) + x₂ * x₃ * (x₁ ^ 2 + 3))) * hm2)
    - ((4 * (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + 9) - 8 * (x₁ * x₂ + x₁ * x₃ + x₂ * x₃)) * hm4)
    - ((-8 * (x₁ + x₂ + x₃)) * hm5)
    - ((-8) * hm6)

/-! ## Section 4: Universal `S₄` Perfect-Square Leading Coefficient & Discriminant Theorem -/

/-- Exact resultant of two quadratics `A₁ z² + B₁ z + C₁` and `A₂ z² + B₂ z + C₂` in `z`. -/
def quadResultant {R : Type*} [CommRing R] (A₁ B₁ C₁ A₂ B₂ C₂ : R) : R :=
  (A₁ * C₂ - A₂ * C₁) ^ 2 - (A₁ * B₂ - A₂ * B₁) * (B₁ * C₂ - B₂ * C₁)

/-- Exact 4th Semaev summation polynomial `S₄(a, b; x₁, x₂, x₃, x₄) = Res_z(S₃(x₁, x₂, z), S₃(x₃, x₄, z))`. -/
def semaevS4 {R : Type*} [CommRing R] (a b x₁ x₂ x₃ x₄ : R) : R :=
  quadResultant
    (semaevS3A x₁ x₂) (semaevS3B a b x₁ x₂) (semaevS3C a b x₁ x₂)
    (semaevS3A x₃ x₄) (semaevS3B a b x₃ x₄) (semaevS3C a b x₃ x₄)

/-- Generic quartic coefficients `(c₄, c₃, c₂, c₁, c₀)` of `Res_z(A z² + B z + C, S₃(x₃, x₄, z))` in `x₃`. -/
def semaevS4GenCoeffs {R : Type*} [CommRing R] (a b x₄ A B C : R) : R × R × R × R × R :=
  let a2 := (1 : R)
  let a1 := -2 * x₄
  let a0 := x₄ ^ 2
  let b2 := -2 * x₄
  let b1 := -2 * (x₄ ^ 2 + a)
  let b0 := -2 * a * x₄ - 4 * b
  let c2 := x₄ ^ 2
  let c1 := -2 * a * x₄ - 4 * b
  let c0 := a ^ 2 - 4 * b * x₄
  let p2 := A * c2 - C * a2
  let p1 := A * c1 - C * a1
  let p0 := A * c0 - C * a0
  let q2 := A * b2 - B * a2
  let q1 := A * b1 - B * a1
  let q0 := A * b0 - B * a0
  let r2 := B * c2 - C * b2
  let r1 := B * c1 - C * b1
  let r0 := B * c0 - C * b0
  (p2 ^ 2 - q2 * r2,
   2 * p2 * p1 - (q2 * r1 + q1 * r2),
   p1 ^ 2 + 2 * p2 * p0 - (q2 * r0 + q1 * r1 + q0 * r2),
   2 * p1 * p0 - (q1 * r0 + q0 * r1),
   p0 ^ 2 - q0 * r0)

/-- Exact quartic coefficients `(c₄, c₃, c₂, c₁, c₀)` of `S₄(a, b; x₁, x₂, x₃, x₄)` in `x₃`. -/
def semaevS4Coeffs {R : Type*} [CommRing R] (a b x₁ x₂ x₄ : R) : R × R × R × R × R :=
  semaevS4GenCoeffs a b x₄ (semaevS3A x₁ x₂) (semaevS3B a b x₁ x₂) (semaevS3C a b x₁ x₂)

/-- `semaevS4Coeffs` gives the exact expansion of `S₄(a, b; x₁, x₂, x₃, x₄)` in `x₃`. -/
theorem semaevS4_eq_poly {R : Type*} [CommRing R] (a b x₁ x₂ x₃ x₄ : R) :
    let (c₄, c₃, c₂, c₁, c₀) := semaevS4Coeffs a b x₁ x₂ x₄
    semaevS4 a b x₁ x₂ x₃ x₄ = c₄ * x₃ ^ 4 + c₃ * x₃ ^ 3 + c₂ * x₃ ^ 2 + c₁ * x₃ + c₀ := by
  unfold semaevS4 quadResultant semaevS4Coeffs semaevS4GenCoeffs semaevS3A semaevS3B semaevS3C
  dsimp only
  ring

/-- **Exact Perfect-Square Leading Coefficient of `S₄` (`semaevS4_lc_eq_sq`):**
Over EVERY commutative ring `R`, the `x₃⁴`-coefficient of `S₄(a, b; x₁, x₂, x₃, x₄)` equals
`S₃(a, b; x₁, x₂, x₄)²` identically! -/
theorem semaevS4_lc_eq_sq {R : Type*} [CommRing R] (a b x₁ x₂ x₄ : R) :
    (semaevS4Coeffs a b x₁ x₂ x₄).1 = semaevS3 a b x₁ x₂ x₄ ^ 2 := by
  unfold semaevS4Coeffs semaevS4GenCoeffs semaevS3 semaevS3A semaevS3B semaevS3C
  dsimp only
  ring

/-- Exact discriminant of a quartic `c₄ X⁴ + c₃ X³ + c₂ X² + c₁ X + c₀`. -/
def quarticDisc {R : Type*} [CommRing R] (c₄ c₃ c₂ c₁ c₀ : R) : R :=
  256 * c₄ ^ 3 * c₀ ^ 3 - 192 * c₄ ^ 2 * c₃ * c₁ * c₀ ^ 2 - 128 * c₄ ^ 2 * c₂ ^ 2 * c₀ ^ 2 +
  144 * c₄ ^ 2 * c₂ * c₁ ^ 2 * c₀ - 27 * c₄ ^ 2 * c₁ ^ 4 + 144 * c₄ * c₃ ^ 2 * c₂ * c₀ ^ 2 -
  6 * c₄ * c₃ ^ 2 * c₁ ^ 2 * c₀ - 80 * c₄ * c₃ * c₂ ^ 2 * c₁ * c₀ + 18 * c₄ * c₃ * c₂ * c₁ ^ 3 +
  16 * c₄ * c₂ ^ 4 * c₀ - 4 * c₄ * c₂ ^ 3 * c₁ ^ 2 - 27 * c₃ ^ 4 * c₀ ^ 2 +
  18 * c₃ ^ 3 * c₂ * c₁ * c₀ - 4 * c₃ ^ 3 * c₁ ^ 3 - 4 * c₃ ^ 2 * c₂ ^ 3 * c₀ +
  c₃ ^ 2 * c₂ ^ 2 * c₁ ^ 2

/-- Exact discriminant of a monic cubic `Y³ + p₂ Y² + p₁ Y + p₀`. -/
def monicCubicDisc {R : Type*} [CommRing R] (p₂ p₁ p₀ : R) : R :=
  p₂ ^ 2 * p₁ ^ 2 - 4 * p₁ ^ 3 - 4 * p₂ ^ 3 * p₀ - 27 * p₀ ^ 2 + 18 * p₂ * p₁ * p₀

/-- Universal Ferrari resolvent discriminant identity: the discriminant of any quartic equals the
discriminant of its monic Ferrari resolvent cubic
`Y³ - c₂ Y² + (c₁ c₃ - 4 c₄ c₀) Y - (c₁² c₄ + c₀ c₃² - 4 c₄ c₂ c₀)`. -/
theorem quarticDisc_eq_ferrari_resolvent_disc {R : Type*} [CommRing R] (c₄ c₃ c₂ c₁ c₀ : R) :
    quarticDisc c₄ c₃ c₂ c₁ c₀ =
      monicCubicDisc (-c₂) (c₁ * c₃ - 4 * c₄ * c₀) (-(c₁ ^ 2 * c₄ + c₀ * c₃ ^ 2 - 4 * c₄ * c₂ * c₀)) := by
  unfold quarticDisc monicCubicDisc; ring

/-- If a monic cubic splits as `(Y - θ₁)(Y - θ₂)(Y - θ₃)`, its discriminant is the exact square
`((θ₁ - θ₂)(θ₂ - θ₃)(θ₃ - θ₁))²`. -/
theorem monicCubicDisc_of_roots {R : Type*} [CommRing R] (θ₁ θ₂ θ₃ : R) :
    monicCubicDisc (-(θ₁ + θ₂ + θ₃)) (θ₁ * θ₂ + θ₂ * θ₃ + θ₃ * θ₁) (-(θ₁ * θ₂ * θ₃)) =
      ((θ₁ - θ₂) * (θ₂ - θ₃) * (θ₃ - θ₁)) ^ 2 := by
  unfold monicCubicDisc; ring

/-- Generic Ferrari resolvent root of `Res_z(A z² + B z + C, S₃(x₃, w, z))` in terms of `(A, B, C)`. -/
def semaevS4GenResolventRoot {R : Type*} [CommRing R] (a b w A B C : R) : R :=
  let p2 := w ^ 2
  let p1 := -(2 * a * w + 4 * b)
  let p0 := a ^ 2 - 4 * b * w
  2 * p2 * C ^ 2 + (-2 * w * p2 + p1) * (-B * C) + (w ^ 2 * p2 + p0) * (B ^ 2 - 2 * A * C) +
    (-2 * w * p1) * (2 * A * C) + (w ^ 2 * p1 - 2 * w * p0) * (-A * B) + 2 * w ^ 2 * p0 * A ^ 2

/-- Explicit symmetric polynomial root `θ(u, v; w)` of the Ferrari resolvent cubic of `S₄`. -/
def semaevS4ResolventRoot {R : Type*} [CommRing R] (a b u v w : R) : R :=
  semaevS4GenResolventRoot a b w (semaevS3A u v) (semaevS3B a b u v) (semaevS3C a b u v)

/-- Commutative ring `R[w] / (w² + B w + AC)` represented as pairs `(u, v)` for `u + v w`. -/
@[ext]
private structure QuadSplit (R : Type*) (B AC : R) where
  u : R
  v : R

namespace QuadSplit

private def zero {R : Type*} [CommRing R] {B AC : R} : QuadSplit R B AC := ⟨0, 0⟩
private def one {R : Type*} [CommRing R] {B AC : R} : QuadSplit R B AC := ⟨1, 0⟩
private def add {R : Type*} [CommRing R] {B AC : R} (x y : QuadSplit R B AC) : QuadSplit R B AC :=
  ⟨x.u + y.u, x.v + y.v⟩
private def neg {R : Type*} [CommRing R] {B AC : R} (x : QuadSplit R B AC) : QuadSplit R B AC :=
  ⟨-x.u, -x.v⟩
private def sub {R : Type*} [CommRing R] {B AC : R} (x y : QuadSplit R B AC) : QuadSplit R B AC :=
  ⟨x.u - y.u, x.v - y.v⟩
private def mul {R : Type*} [CommRing R] {B AC : R} (x y : QuadSplit R B AC) : QuadSplit R B AC :=
  ⟨x.u * y.u - AC * x.v * y.v, x.u * y.v + x.v * y.u - B * x.v * y.v⟩

private instance instZero {R : Type*} [CommRing R] {B AC : R} : Zero (QuadSplit R B AC) := ⟨zero⟩
private instance instOne {R : Type*} [CommRing R] {B AC : R} : One (QuadSplit R B AC) := ⟨one⟩
private instance instAdd {R : Type*} [CommRing R] {B AC : R} : Add (QuadSplit R B AC) := ⟨add⟩
private instance instNeg {R : Type*} [CommRing R] {B AC : R} : Neg (QuadSplit R B AC) := ⟨neg⟩
private instance instSub {R : Type*} [CommRing R] {B AC : R} : Sub (QuadSplit R B AC) := ⟨sub⟩
private instance instMul {R : Type*} [CommRing R] {B AC : R} : Mul (QuadSplit R B AC) := ⟨mul⟩

@[simp] private lemma zero_u {R : Type*} [CommRing R] {B AC : R} : (0 : QuadSplit R B AC).u = 0 := rfl
@[simp] private lemma zero_v {R : Type*} [CommRing R] {B AC : R} : (0 : QuadSplit R B AC).v = 0 := rfl
@[simp] private lemma one_u {R : Type*} [CommRing R] {B AC : R} : (1 : QuadSplit R B AC).u = 1 := rfl
@[simp] private lemma one_v {R : Type*} [CommRing R] {B AC : R} : (1 : QuadSplit R B AC).v = 0 := rfl
@[simp] private lemma add_u {R : Type*} [CommRing R] {B AC : R} (x y : QuadSplit R B AC) :
    (x + y).u = x.u + y.u := rfl
@[simp] private lemma add_v {R : Type*} [CommRing R] {B AC : R} (x y : QuadSplit R B AC) :
    (x + y).v = x.v + y.v := rfl
@[simp] private lemma neg_u {R : Type*} [CommRing R] {B AC : R} (x : QuadSplit R B AC) :
    (-x).u = -x.u := rfl
@[simp] private lemma neg_v {R : Type*} [CommRing R] {B AC : R} (x : QuadSplit R B AC) :
    (-x).v = -x.v := rfl
@[simp] private lemma sub_u {R : Type*} [CommRing R] {B AC : R} (x y : QuadSplit R B AC) :
    (x - y).u = x.u - y.u := rfl
@[simp] private lemma sub_v {R : Type*} [CommRing R] {B AC : R} (x y : QuadSplit R B AC) :
    (x - y).v = x.v - y.v := rfl
@[simp] private lemma mul_u {R : Type*} [CommRing R] {B AC : R} (x y : QuadSplit R B AC) :
    (x * y).u = x.u * y.u - AC * x.v * y.v := rfl
@[simp] private lemma mul_v {R : Type*} [CommRing R] {B AC : R} (x y : QuadSplit R B AC) :
    (x * y).v = x.u * y.v + x.v * y.u - B * x.v * y.v := rfl

private instance instCommRing {R : Type*} [CommRing R] (B AC : R) :
    CommRing (QuadSplit R B AC) where
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring

private def ofHom {R : Type*} [CommRing R] (B AC : R) : R →+* QuadSplit R B AC where
  toFun r := ⟨r, 0⟩
  map_one' := rfl
  map_mul' x y := by ext <;> simp
  map_zero' := rfl
  map_add' x y := by ext <;> simp

end QuadSplit

private lemma ferrari_root_of_quad_prod {R : Type*} [CommRing R] (α₁ β₁ γ₁ α₂ β₂ γ₂ : R) :
    let c₄ := α₁ * α₂
    let c₃ := α₁ * β₂ + α₂ * β₁
    let c₂ := α₁ * γ₂ + α₂ * γ₁ + β₁ * β₂
    let c₁ := β₁ * γ₂ + β₂ * γ₁
    let c₀ := γ₁ * γ₂
    let θ := α₁ * γ₂ + α₂ * γ₁
    θ ^ 3 - c₂ * θ ^ 2 + (c₁ * c₃ - 4 * c₄ * c₀) * θ -
      (c₁ ^ 2 * c₄ + c₀ * c₃ ^ 2 - 4 * c₄ * c₂ * c₀) = 0 := by
  dsimp only; ring

private lemma q1_mul_q2 {R : Type*} [CommRing R] (B AC p q r : R) :
    (⟨r - p * AC, q - p * B⟩ : QuadSplit R B AC) *
      ⟨r - q * B + p * (B ^ 2 - AC), p * B - q⟩ =
    QuadSplit.ofHom B AC
      (p ^ 2 * AC ^ 2 - p * q * B * AC + p * r * (B ^ 2 - 2 * AC) +
        q ^ 2 * AC - q * r * B + r ^ 2) := by
  change _ = (⟨_, 0⟩ : QuadSplit R B AC)
  ext <;> simp <;> ring

private lemma q1_mul_q2_symm {R : Type*} [CommRing R] (B AC p₁ q₁ r₁ p₂ q₂ r₂ : R) :
    (⟨r₁ - p₁ * AC, q₁ - p₁ * B⟩ : QuadSplit R B AC) *
      ⟨r₂ - q₂ * B + p₂ * (B ^ 2 - AC), p₂ * B - q₂⟩ +
    (⟨r₂ - p₂ * AC, q₂ - p₂ * B⟩ : QuadSplit R B AC) *
      ⟨r₁ - q₁ * B + p₁ * (B ^ 2 - AC), p₁ * B - q₁⟩ =
    QuadSplit.ofHom B AC
      (2 * p₁ * p₂ * AC ^ 2 - (p₁ * q₂ + p₂ * q₁) * B * AC +
        (p₁ * r₂ + p₂ * r₁) * (B ^ 2 - 2 * AC) +
        2 * q₁ * q₂ * AC - (q₁ * r₂ + q₂ * r₁) * B + 2 * r₁ * r₂) := by
  change _ = (⟨_, 0⟩ : QuadSplit R B AC)
  ext <;> simp <;> ring

/-- Blazing-fast proof that `A⁶ · R(θ₁) = 0` for FREE `(a, b, x₄, A, B, C)` via `QuadSplit`. -/
private lemma semaevS4_gen_mul_A_pow_resolvent_zero {R : Type*} [CommRing R]
    (a b x₄ A B C : R) :
    let (c₄, c₃, c₂, c₁, c₀) := semaevS4GenCoeffs a b x₄ A B C
    let θ₁ := semaevS4GenResolventRoot a b x₄ A B C
    A ^ 6 *
      (θ₁ ^ 3 - c₂ * θ₁ ^ 2 + (c₁ * c₃ - 4 * c₄ * c₀) * θ₁ -
        (c₁ ^ 2 * c₄ + c₀ * c₃ ^ 2 - 4 * c₄ * c₂ * c₀)) = 0 := by
  let of : R →+* QuadSplit R B (A * C) := QuadSplit.ofHom B (A * C)
  let pa : R := 1
  let qa : R := A * (-2 * x₄)
  let ra : R := A ^ 2 * x₄ ^ 2
  let pb : R := -2 * x₄
  let qb : R := A * (-2 * (x₄ ^ 2 + a))
  let rb : R := A ^ 2 * (-2 * a * x₄ - 4 * b)
  let pg : R := x₄ ^ 2
  let qg : R := A * (-2 * a * x₄ - 4 * b)
  let rg : R := A ^ 2 * (a ^ 2 - 4 * b * x₄)
  let al1 : QuadSplit R B (A * C) := ⟨ra - pa * (A * C), qa - pa * B⟩
  let be1 : QuadSplit R B (A * C) := ⟨rb - pb * (A * C), qb - pb * B⟩
  let ga1 : QuadSplit R B (A * C) := ⟨rg - pg * (A * C), qg - pg * B⟩
  let al2 : QuadSplit R B (A * C) := ⟨ra - qa * B + pa * (B ^ 2 - A * C), pa * B - qa⟩
  let be2 : QuadSplit R B (A * C) := ⟨rb - qb * B + pb * (B ^ 2 - A * C), pb * B - qb⟩
  let ga2 : QuadSplit R B (A * C) := ⟨rg - qg * B + pg * (B ^ 2 - A * C), pg * B - qg⟩
  have hc4 : al1 * al2 = of (A ^ 2 * (semaevS4GenCoeffs a b x₄ A B C).1) := by
    change _ = QuadSplit.ofHom B (A * C) _
    rw [q1_mul_q2]; congr 1; unfold semaevS4GenCoeffs; dsimp only [pa, qa, ra]; ring
  have hc3 : al1 * be2 + al2 * be1 = of (A ^ 2 * (semaevS4GenCoeffs a b x₄ A B C).2.1) := by
    change al1 * be2 + al2 * be1 = QuadSplit.ofHom B (A * C) _
    rw [mul_comm al2 be1, q1_mul_q2_symm]; congr 1
    unfold semaevS4GenCoeffs; dsimp only [pa, qa, ra, pb, qb, rb]; ring
  have hth : al1 * ga2 + al2 * ga1 = of (A ^ 2 * semaevS4GenResolventRoot a b x₄ A B C) := by
    change al1 * ga2 + al2 * ga1 = QuadSplit.ofHom B (A * C) _
    rw [mul_comm al2 ga1, q1_mul_q2_symm]; congr 1
    unfold semaevS4GenResolventRoot; dsimp only [pa, qa, ra, pg, qg, rg]; ring
  have hc2 : al1 * ga2 + al2 * ga1 + be1 * be2 =
      of (A ^ 2 * (semaevS4GenCoeffs a b x₄ A B C).2.2.1) := by
    rw [hth]
    have hbb : be1 * be2 = of
        (pb ^ 2 * (A * C) ^ 2 - pb * qb * B * (A * C) + pb * rb * (B ^ 2 - 2 * (A * C)) +
          qb ^ 2 * (A * C) - qb * rb * B + rb ^ 2) := q1_mul_q2 B (A * C) pb qb rb
    rw [hbb, ← map_add]; congr 1
    unfold semaevS4GenCoeffs semaevS4GenResolventRoot; dsimp only [pb, qb, rb]; ring
  have hc1 : be1 * ga2 + be2 * ga1 = of (A ^ 2 * (semaevS4GenCoeffs a b x₄ A B C).2.2.2.1) := by
    change be1 * ga2 + be2 * ga1 = QuadSplit.ofHom B (A * C) _
    rw [mul_comm be2 ga1, q1_mul_q2_symm]; congr 1
    unfold semaevS4GenCoeffs; dsimp only [pb, qb, rb, pg, qg, rg]; ring
  have hc0 : ga1 * ga2 = of (A ^ 2 * (semaevS4GenCoeffs a b x₄ A B C).2.2.2.2) := by
    change _ = QuadSplit.ofHom B (A * C) _
    rw [q1_mul_q2]; congr 1; unfold semaevS4GenCoeffs; dsimp only [pg, qg, rg]; ring
  have hroot := ferrari_root_of_quad_prod al1 be1 ga1 al2 be2 ga2
  rw [hc4, hc3, hc2, hc1, hc0, hth] at hroot
  set c₄ := (semaevS4GenCoeffs a b x₄ A B C).1
  set c₃ := (semaevS4GenCoeffs a b x₄ A B C).2.1
  set c₂ := (semaevS4GenCoeffs a b x₄ A B C).2.2.1
  set c₁ := (semaevS4GenCoeffs a b x₄ A B C).2.2.2.1
  set c₀ := (semaevS4GenCoeffs a b x₄ A B C).2.2.2.2
  set θ₁ := semaevS4GenResolventRoot a b x₄ A B C
  have hpull : of
      ((A ^ 2 * θ₁) ^ 3 - (A ^ 2 * c₂) * (A ^ 2 * θ₁) ^ 2 +
        ((A ^ 2 * c₁) * (A ^ 2 * c₃) - 4 * (A ^ 2 * c₄) * (A ^ 2 * c₀)) * (A ^ 2 * θ₁) -
        ((A ^ 2 * c₁) ^ 2 * (A ^ 2 * c₄) + (A ^ 2 * c₀) * (A ^ 2 * c₃) ^ 2 -
          4 * (A ^ 2 * c₄) * (A ^ 2 * c₂) * (A ^ 2 * c₀))) = 0 := by
    simpa only [map_sub, map_add, map_mul, map_pow, map_ofNat] using hroot
  have h0 :
      (A ^ 2 * θ₁) ^ 3 - (A ^ 2 * c₂) * (A ^ 2 * θ₁) ^ 2 +
        ((A ^ 2 * c₁) * (A ^ 2 * c₃) - 4 * (A ^ 2 * c₄) * (A ^ 2 * c₀)) * (A ^ 2 * θ₁) -
        ((A ^ 2 * c₁) ^ 2 * (A ^ 2 * c₄) + (A ^ 2 * c₀) * (A ^ 2 * c₃) ^ 2 -
          4 * (A ^ 2 * c₄) * (A ^ 2 * c₂) * (A ^ 2 * c₀)) = 0 :=
    congrArg QuadSplit.u hpull
  dsimp only
  linear_combination h0

private lemma semaevS4_mul_A_pow_resolvent_zero {R : Type*} [CommRing R] (a b x₁ x₂ x₄ : R) :
    let (c₄, c₃, c₂, c₁, c₀) := semaevS4Coeffs a b x₁ x₂ x₄
    let θ₁ := semaevS4ResolventRoot a b x₁ x₂ x₄
    (semaevS3A x₁ x₂) ^ 6 *
      (θ₁ ^ 3 - c₂ * θ₁ ^ 2 + (c₁ * c₃ - 4 * c₄ * c₀) * θ₁ -
        (c₁ ^ 2 * c₄ + c₀ * c₃ ^ 2 - 4 * c₄ * c₂ * c₀)) = 0 :=
  semaevS4_gen_mul_A_pow_resolvent_zero a b x₄
    (semaevS3A x₁ x₂) (semaevS3B a b x₁ x₂) (semaevS3C a b x₁ x₂)

private lemma semaevS4Coeffs_swap24 {R : Type*} [CommRing R] (a b x₁ x₂ x₄ : R) :
    semaevS4Coeffs a b x₁ x₄ x₂ = semaevS4Coeffs a b x₁ x₂ x₄ := by
  unfold semaevS4Coeffs semaevS4GenCoeffs semaevS3A semaevS3B semaevS3C
  refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring))))

private lemma semaevS4Coeffs_swap14 {R : Type*} [CommRing R] (a b x₁ x₂ x₄ : R) :
    semaevS4Coeffs a b x₄ x₂ x₁ = semaevS4Coeffs a b x₁ x₂ x₄ := by
  unfold semaevS4Coeffs semaevS4GenCoeffs semaevS3A semaevS3B semaevS3C
  refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring))))

private lemma semaevS4ResolventRoot_swap12 {R : Type*} [CommRing R] (a b u v w : R) :
    semaevS4ResolventRoot a b v u w = semaevS4ResolventRoot a b u v w := by
  unfold semaevS4ResolventRoot semaevS4GenResolventRoot semaevS3A semaevS3B semaevS3C; ring

private lemma cubic_vieta_of_three_roots {D : Type*} [CommRing D] [IsDomain D]
    {s₁ s₂ s₃ θ₁ θ₂ θ₃ : D}
    (h12 : θ₁ ≠ θ₂) (h23 : θ₂ ≠ θ₃) (h31 : θ₃ ≠ θ₁)
    (hr1 : θ₁ ^ 3 - s₁ * θ₁ ^ 2 + s₂ * θ₁ - s₃ = 0)
    (hr2 : θ₂ ^ 3 - s₁ * θ₂ ^ 2 + s₂ * θ₂ - s₃ = 0)
    (hr3 : θ₃ ^ 3 - s₁ * θ₃ ^ 2 + s₂ * θ₃ - s₃ = 0) :
    s₁ = θ₁ + θ₂ + θ₃ ∧ s₂ = θ₁ * θ₂ + θ₂ * θ₃ + θ₃ * θ₁ ∧ s₃ = θ₁ * θ₂ * θ₃ := by
  have hd12 : θ₁ - θ₂ ≠ 0 := sub_ne_zero.mpr h12
  have hd13 : θ₁ - θ₃ ≠ 0 := sub_ne_zero.mpr h31.symm
  have hd23 : θ₂ - θ₃ ≠ 0 := sub_ne_zero.mpr h23
  have hq12 : θ₁ ^ 2 + θ₁ * θ₂ + θ₂ ^ 2 - s₁ * (θ₁ + θ₂) + s₂ = 0 := by
    apply (mul_eq_zero.mp (show (θ₁ - θ₂) * (θ₁ ^ 2 + θ₁ * θ₂ + θ₂ ^ 2 - s₁ * (θ₁ + θ₂) + s₂) = 0 by
      linear_combination hr1 - hr2)).resolve_left hd12
  have hq13 : θ₁ ^ 2 + θ₁ * θ₃ + θ₃ ^ 2 - s₁ * (θ₁ + θ₃) + s₂ = 0 := by
    apply (mul_eq_zero.mp (show (θ₁ - θ₃) * (θ₁ ^ 2 + θ₁ * θ₃ + θ₃ ^ 2 - s₁ * (θ₁ + θ₃) + s₂) = 0 by
      linear_combination hr1 - hr3)).resolve_left hd13
  have hs1 : s₁ = θ₁ + θ₂ + θ₃ := by
    have hlin : θ₁ + θ₂ + θ₃ - s₁ = 0 :=
      (mul_eq_zero.mp (show (θ₂ - θ₃) * (θ₁ + θ₂ + θ₃ - s₁) = 0 by
        linear_combination hq12 - hq13)).resolve_left hd23
    linear_combination -hlin
  have hs2 : s₂ = θ₁ * θ₂ + θ₂ * θ₃ + θ₃ * θ₁ := by
    linear_combination hq12 + (θ₁ + θ₂) * hs1
  have hs3 : s₃ = θ₁ * θ₂ * θ₃ := by
    linear_combination -hr1 - θ₁ ^ 2 * hs1 + θ₁ * hs2
  exact ⟨hs1, hs2, hs3⟩

private theorem semaevS4_resolvent_splits_mv :
    let a : MvPolynomial (Fin 5) ℤ := MvPolynomial.X 0
    let b : MvPolynomial (Fin 5) ℤ := MvPolynomial.X 1
    let x₁ : MvPolynomial (Fin 5) ℤ := MvPolynomial.X 2
    let x₂ : MvPolynomial (Fin 5) ℤ := MvPolynomial.X 3
    let x₄ : MvPolynomial (Fin 5) ℤ := MvPolynomial.X 4
    let (c₄, c₃, c₂, c₁, c₀) := semaevS4Coeffs a b x₁ x₂ x₄
    let θ₁ := semaevS4ResolventRoot a b x₁ x₂ x₄
    let θ₂ := semaevS4ResolventRoot a b x₁ x₄ x₂
    let θ₃ := semaevS4ResolventRoot a b x₂ x₄ x₁
    c₂ = θ₁ + θ₂ + θ₃ ∧
    c₁ * c₃ - 4 * c₄ * c₀ = θ₁ * θ₂ + θ₂ * θ₃ + θ₃ * θ₁ ∧
    c₁ ^ 2 * c₄ + c₀ * c₃ ^ 2 - 4 * c₄ * c₂ * c₀ = θ₁ * θ₂ * θ₃ := by
  let a : MvPolynomial (Fin 5) ℤ := MvPolynomial.X 0
  let b : MvPolynomial (Fin 5) ℤ := MvPolynomial.X 1
  let x₁ : MvPolynomial (Fin 5) ℤ := MvPolynomial.X 2
  let x₂ : MvPolynomial (Fin 5) ℤ := MvPolynomial.X 3
  let x₄ : MvPolynomial (Fin 5) ℤ := MvPolynomial.X 4
  let ev : MvPolynomial (Fin 5) ℤ →+* ℤ := MvPolynomial.eval ![-3, 5, 2, 7, 11]
  have hA_ne : ∀ {u v : MvPolynomial (Fin 5) ℤ}, ev u ≠ ev v → semaevS3A u v ≠ 0 := by
    intro u v huv h0
    have h1 := congrArg ev h0
    simp only [semaevS3A, map_pow, map_sub, map_zero, sq_eq_zero_iff, sub_eq_zero] at h1
    exact huv h1
  have hr1 :
      let c := semaevS4Coeffs a b x₁ x₂ x₄
      let θ₁ := semaevS4ResolventRoot a b x₁ x₂ x₄
      θ₁ ^ 3 - c.2.2.1 * θ₁ ^ 2 + (c.2.2.2.1 * c.2.1 - 4 * c.1 * c.2.2.2.2) * θ₁ -
        (c.2.2.2.1 ^ 2 * c.1 + c.2.2.2.2 * c.2.1 ^ 2 - 4 * c.1 * c.2.2.1 * c.2.2.2.2) = 0 :=
    (mul_eq_zero.mp (semaevS4_mul_A_pow_resolvent_zero a b x₁ x₂ x₄)).resolve_left
      (pow_ne_zero 6 (hA_ne (by simp [ev, x₁, x₂])))
  have hr2_raw :
      let c := semaevS4Coeffs a b x₁ x₄ x₂
      let θ₂ := semaevS4ResolventRoot a b x₁ x₄ x₂
      θ₂ ^ 3 - c.2.2.1 * θ₂ ^ 2 + (c.2.2.2.1 * c.2.1 - 4 * c.1 * c.2.2.2.2) * θ₂ -
        (c.2.2.2.1 ^ 2 * c.1 + c.2.2.2.2 * c.2.1 ^ 2 - 4 * c.1 * c.2.2.1 * c.2.2.2.2) = 0 :=
    (mul_eq_zero.mp (semaevS4_mul_A_pow_resolvent_zero a b x₁ x₄ x₂)).resolve_left
      (pow_ne_zero 6 (hA_ne (by simp [ev, x₁, x₄])))
  have hr2 :
      let c := semaevS4Coeffs a b x₁ x₂ x₄
      let θ₂ := semaevS4ResolventRoot a b x₁ x₄ x₂
      θ₂ ^ 3 - c.2.2.1 * θ₂ ^ 2 + (c.2.2.2.1 * c.2.1 - 4 * c.1 * c.2.2.2.2) * θ₂ -
        (c.2.2.2.1 ^ 2 * c.1 + c.2.2.2.2 * c.2.1 ^ 2 - 4 * c.1 * c.2.2.1 * c.2.2.2.2) = 0 := by
    have hsw := semaevS4Coeffs_swap24 a b x₁ x₂ x₄
    simpa only [hsw] using hr2_raw
  have hr3_raw :
      let c := semaevS4Coeffs a b x₄ x₂ x₁
      let θ₃ := semaevS4ResolventRoot a b x₄ x₂ x₁
      θ₃ ^ 3 - c.2.2.1 * θ₃ ^ 2 + (c.2.2.2.1 * c.2.1 - 4 * c.1 * c.2.2.2.2) * θ₃ -
        (c.2.2.2.1 ^ 2 * c.1 + c.2.2.2.2 * c.2.1 ^ 2 - 4 * c.1 * c.2.2.1 * c.2.2.2.2) = 0 :=
    (mul_eq_zero.mp (semaevS4_mul_A_pow_resolvent_zero a b x₄ x₂ x₁)).resolve_left
      (pow_ne_zero 6 (hA_ne (by simp [ev, x₄, x₂])))
  have hr3 :
      let c := semaevS4Coeffs a b x₁ x₂ x₄
      let θ₃ := semaevS4ResolventRoot a b x₂ x₄ x₁
      θ₃ ^ 3 - c.2.2.1 * θ₃ ^ 2 + (c.2.2.2.1 * c.2.1 - 4 * c.1 * c.2.2.2.2) * θ₃ -
        (c.2.2.2.1 ^ 2 * c.1 + c.2.2.2.2 * c.2.1 ^ 2 - 4 * c.1 * c.2.2.1 * c.2.2.2.2) = 0 := by
    have hsw := semaevS4Coeffs_swap14 a b x₁ x₂ x₄
    have hrt := semaevS4ResolventRoot_swap12 a b x₂ x₄ x₁
    simpa only [hsw, hrt] using hr3_raw
  have hne : ∀ {p q : MvPolynomial (Fin 5) ℤ}, ev p ≠ ev q → p ≠ q := fun h heq => h (congrArg ev heq)
  have h12 : semaevS4ResolventRoot a b x₁ x₂ x₄ ≠ semaevS4ResolventRoot a b x₁ x₄ x₂ :=
    hne (by
      simp only [ev, semaevS4ResolventRoot, semaevS4GenResolventRoot, semaevS3A, semaevS3B,
        semaevS3C, a, b, x₁, x₂, x₄, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
        MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      decide)
  have h23 : semaevS4ResolventRoot a b x₁ x₄ x₂ ≠ semaevS4ResolventRoot a b x₂ x₄ x₁ :=
    hne (by
      simp only [ev, semaevS4ResolventRoot, semaevS4GenResolventRoot, semaevS3A, semaevS3B,
        semaevS3C, a, b, x₁, x₂, x₄, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
        MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      decide)
  have h31 : semaevS4ResolventRoot a b x₂ x₄ x₁ ≠ semaevS4ResolventRoot a b x₁ x₂ x₄ :=
    hne (by
      simp only [ev, semaevS4ResolventRoot, semaevS4GenResolventRoot, semaevS3A, semaevS3B,
        semaevS3C, a, b, x₁, x₂, x₄, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
        MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      decide)
  exact cubic_vieta_of_three_roots h12 h23 h31 hr1 hr2 hr3

private lemma ringHom_map_semaevS3A {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (u v : R) :
    φ (semaevS3A u v) = semaevS3A (φ u) (φ v) := by
  simp [semaevS3A]

private lemma ringHom_map_semaevS3B {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (a b u v : R) :
    φ (semaevS3B a b u v) = semaevS3B (φ a) (φ b) (φ u) (φ v) := by
  simp [semaevS3B, map_ofNat]

private lemma ringHom_map_semaevS3C {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (a b u v : R) :
    φ (semaevS3C a b u v) = semaevS3C (φ a) (φ b) (φ u) (φ v) := by
  simp [semaevS3C, map_ofNat]

private lemma ringHom_map_semaevS4GenResolventRoot {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (a b w A B C : R) :
    φ (semaevS4GenResolventRoot a b w A B C) =
      semaevS4GenResolventRoot (φ a) (φ b) (φ w) (φ A) (φ B) (φ C) := by
  simp [semaevS4GenResolventRoot, map_ofNat]

/-- **Universal Ferrari Resolvent Splitting of `S₄` (`semaevS4_resolvent_splits`):**
Over EVERY commutative ring `R` and EVERY `a, b, x₁, x₂, x₄ ∈ R`, the Ferrari resolvent cubic of
`S₄(a, b; x₁, x₂, X, x₄)` splits completely over `R` into `(Y - θ₁)(Y - θ₂)(Y - θ₃)` where
`θ₁ = θ(x₁, x₂; x₄)`, `θ₂ = θ(x₁, x₄; x₂)`, `θ₃ = θ(x₂, x₄; x₁)`. -/
theorem semaevS4_resolvent_splits {R : Type*} [CommRing R] (a b x₁ x₂ x₄ : R) :
    let (c₄, c₃, c₂, c₁, c₀) := semaevS4Coeffs a b x₁ x₂ x₄
    let θ₁ := semaevS4ResolventRoot a b x₁ x₂ x₄
    let θ₂ := semaevS4ResolventRoot a b x₁ x₄ x₂
    let θ₃ := semaevS4ResolventRoot a b x₂ x₄ x₁
    c₂ = θ₁ + θ₂ + θ₃ ∧
    c₁ * c₃ - 4 * c₄ * c₀ = θ₁ * θ₂ + θ₂ * θ₃ + θ₃ * θ₁ ∧
    c₁ ^ 2 * c₄ + c₀ * c₃ ^ 2 - 4 * c₄ * c₂ * c₀ = θ₁ * θ₂ * θ₃ := by
  let φ : MvPolynomial (Fin 5) ℤ →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R) ![a, b, x₁, x₂, x₄]
  obtain ⟨h1, h2, h3⟩ := semaevS4_resolvent_splits_mv
  have hth_eq : ∀ (p q u v w : MvPolynomial (Fin 5) ℤ),
      φ (semaevS4ResolventRoot p q u v w) = semaevS4ResolventRoot (φ p) (φ q) (φ u) (φ v) (φ w) := by
    intro p q u v w
    simpa only [semaevS4ResolventRoot, ringHom_map_semaevS3A, ringHom_map_semaevS3B,
      ringHom_map_semaevS3C]
      using ringHom_map_semaevS4GenResolventRoot φ p q w (semaevS3A u v) (semaevS3B p q u v) (semaevS3C p q u v)
  have hX0 : φ (MvPolynomial.X 0) = a := by simp [φ]
  have hX1 : φ (MvPolynomial.X 1) = b := by simp [φ]
  have hX2 : φ (MvPolynomial.X 2) = x₁ := by simp [φ]
  have hX3 : φ (MvPolynomial.X 3) = x₂ := by simp [φ]
  have hX4 : φ (MvPolynomial.X 4) = x₄ := by simp [φ]
  have h1' := congrArg φ h1
  have h2' := congrArg φ h2
  have h3' := congrArg φ h3
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat,
    ringHom_map_semaevS3A, ringHom_map_semaevS3B, ringHom_map_semaevS3C,
    hth_eq, hX0, hX1, hX2, hX3, hX4] at h1' h2' h3'
  exact ⟨h1', h2', h3'⟩

/-- **HEADLINE — Universal `S₄` Perfect-Square Discriminant Theorem (`semaevS4_disc_is_perfect_square`):**
Over EVERY commutative ring `R`, for EVERY curve `y² = x³ + a x + b` and EVERY triple
`x₁, x₂, x₄ ∈ R` (including non-curve / quadratic-twist coordinates!), the `x₃`-discriminant of
Semaev's 4th summation polynomial `S₄(a, b; x₁, x₂, x₃, x₄)` is identically the perfect square
`((θ₁ - θ₂)(θ₂ - θ₃)(θ₃ - θ₁))²` (eliminating quadratic-residue filtering on `Disc_{x₃}(S₄)`
100% identically). -/
theorem semaevS4_disc_is_perfect_square {R : Type*} [CommRing R] (a b x₁ x₂ x₄ : R) :
    let (c₄, c₃, c₂, c₁, c₀) := semaevS4Coeffs a b x₁ x₂ x₄
    let θ₁ := semaevS4ResolventRoot a b x₁ x₂ x₄
    let θ₂ := semaevS4ResolventRoot a b x₁ x₄ x₂
    let θ₃ := semaevS4ResolventRoot a b x₂ x₄ x₁
    quarticDisc c₄ c₃ c₂ c₁ c₀ = ((θ₁ - θ₂) * (θ₂ - θ₃) * (θ₃ - θ₁)) ^ 2 := by
  dsimp only
  obtain ⟨h1, h2, h3⟩ := semaevS4_resolvent_splits a b x₁ x₂ x₄
  rw [quarticDisc_eq_ferrari_resolvent_disc]
  simp only [semaevS4Coeffs, semaevS4GenCoeffs] at h1 h2 h3 ⊢
  rw [h3, h2, h1]
  exact monicCubicDisc_of_roots _ _ _

end RhoFloor.SemaevS3S4Identities
