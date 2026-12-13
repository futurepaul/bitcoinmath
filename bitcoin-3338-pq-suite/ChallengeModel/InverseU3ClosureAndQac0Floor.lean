module

public import ChallengeModel.Core

@[expose] public section

open scoped BigOperators Polynomial

/-! ## Inverse maps, Walsh bounds, and curve comparisons -/

namespace RhoFloor.InverseU3ClosureAndQac0Floor

open RhoFloor.Secp256k1

/-- Coefficient of `dx` in the invariant differential pullback. -/
def delta3DiffCoeff {F : Type*} [Field F] (y₀ y₁ y₂ y₃ : F) : F :=
  (2 * y₀)⁻¹ - (2 * y₁)⁻¹ - (2 * y₂)⁻¹ + (2 * y₃)⁻¹

/-- Exact NIST `P-521` field prime `p₅₂₁ = 2^521 - 1`. -/
def p521 : ℕ := 2 ^ 521 - 1

/-- Exact NIST `P-521` curve parameter `b₅₂₁`. -/
def b521 : ℕ :=
  0x0051953EB9618E1C9A1F929A21A0B68540EEA2DA725B99B315F3B8B489918EF109E156193951EC7E937B1652C0BD3BB1BF073573DF883D2C34F1EF451FD46B503F00

/-- Boolean Walsh character `χ_S(x) = ∏_{i ∈ S} (if x i then -1 else 1) ∈ {-1, +1}`. -/
def walshChar {m : ℕ} (S : Finset (Fin m)) (x : Fin m → Bool) : ℝ :=
  ∏ i ∈ S, if x i then (-1 : ℝ) else (1 : ℝ)

/-- Walsh–Fourier coefficient `f̂(S) = 2^{-m} ∑_{x : Fin m → Bool} f(x) χ_S(x)`. -/
noncomputable def walshCoeff {m : ℕ} (f : (Fin m → Bool) → ℝ) (S : Finset (Fin m)) : ℝ :=
  ((2 : ℝ) ^ m)⁻¹ * ∑ x : Fin m → Bool, f x * walshChar S x

/-- High-degree Walsh–Fourier tail `W_{≥ k}[f] = ∑_{|S| ≥ k} f̂(S)²`. -/
noncomputable def walshWeightGe {m : ℕ} (f : (Fin m → Bool) → ℝ) (k : ℕ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun S => k ≤ S.card),
    (walshCoeff f S) ^ 2

/-- Real coordinate `c` of `secp256k1`'s exact Frobenius Eisenstein prime `π_Frob = c - v ω ∈ ℤ[ω]`. -/
def secpPiC : ℕ := 64502973549206556628585045361533709078

/-- Imaginary coordinate `v` of `secp256k1`'s exact Frobenius Eisenstein prime `π_Frob = c - v ω ∈ ℤ[ω]`. -/
def secpPiV : ℕ := 303414439467246543595250775667605759171

end RhoFloor.InverseU3ClosureAndQac0Floor
