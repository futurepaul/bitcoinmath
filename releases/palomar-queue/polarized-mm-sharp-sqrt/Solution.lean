module

public import PolarizedMMSharp

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PolarizedMMSharp

open scoped BigOperators Matrix

/-! ### Headline Theorems -/

/-- Exact pointwise-sharp single-stage rectangular matrix compression over every field `K`
(finite or infinite, any characteristic), removing Strassen's large-field restriction. -/
theorem rect_row_filtration_sharp {K : Type*} [Field K] {n d k p : ℕ}
    (hk_pos : 1 ≤ k) (hk_le : k ≤ d) (hp_le : p ≤ n)
    (W : Submodule K (Matrix (Fin n) (Fin d) K))
    (hcodim : n * d - Module.finrank K W < (n - p + 1) * (d - k + 1)) :
    ∃ (P : Matrix (Fin p) (Fin n) K)
      (T : Matrix (Fin d) (Fin k) K)
      (Φ : Matrix (Fin p) (Fin k) K →ₗ[K] Matrix (Fin n) (Fin d) K),
      (∀ X, Φ X ∈ W) ∧
      (∀ X, P * Φ X * T = X) :=
  Proofs.rect_row_filtration_sharp hk_pos hk_le hp_le W hcodim

/-- Exact pointwise-sharp square polarized `MM_n` extraction `c = n - ⌊√h⌋` over every field `K`
with zero `ε`-loss, zero `n ≥ N₀` threshold, and zero Strassen cubing. -/
theorem polarized_sharp_square_extraction {K : Type*} [Field K] {n h : ℕ}
    (V : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K))
    (hcodim : (n * n + n * n) - Module.finrank K V ≤ h) :
    let c := n - Nat.sqrt h
    ∃ (ΦA : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (ΦB : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (Λ : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (P : Matrix (Fin c) (Fin n) K)
      (Q : Matrix (Fin n) (Fin c) K),
      (∀ X Y, (ΦA X + Λ (ΦB Y), ΦB Y) ∈ V) ∧
      (∀ X Y, P * (ΦA X * ΦB Y) * Q = X * Y) :=
  Proofs.polarized_sharp_square_extraction V hcodim

/-- Exact matching `D × D` block obstruction over every field `K`, proving that the codimension-`D²`
subspace `V_D = {(A, B) | ∀ i < D, ∀ j < D, A i j = 0}` admits no polarized `MM_{c, c, c}` extraction
for any `c > n - D`, establishing `c*(n, h, K) = n - ⌊√h⌋` across all fields. -/
theorem polarized_sharp_square_obstruction (K : Type*) [Field K] {n D c : ℕ}
    (hD : D ≤ n) (hc : n - D < c) :
    ∃ V_D : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K),
      (n * n + n * n) - Module.finrank K V_D = D * D ∧
      ¬ ∃ (ΦA : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K)
          (ΦB : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K)
          (Λ : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K)
          (P : Matrix (Fin c) (Fin n) K)
          (Q : Matrix (Fin n) (Fin c) K),
        (∀ X Y, (ΦA X + Λ (ΦB Y), ΦB Y) ∈ V_D) ∧
        (∀ X Y, P * (ΦA X * ΦB Y) * Q = X * Y) :=
  Proofs.polarized_sharp_square_obstruction K hD hc

/-- Exact `h = n²` polarized annihilation and `MM_{1, 1, 1}` extraction threshold over every field `K`. -/
theorem polarized_annihilation_threshold_exact_any_field (K : Type*) [Field K] (n : ℕ) :
    (∀ (V : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K)),
      (n * n + n * n) - Module.finrank K V < n * n →
      (∃ p q : Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K,
        p ∈ V ∧ q ∈ V ∧ p.1 * q.2 + q.1 * p.2 ≠ 0) ∧
      (∃ (ΦA : Matrix (Fin 1) (Fin 1) K →ₗ[K] Matrix (Fin n) (Fin n) K)
         (ΦB : Matrix (Fin 1) (Fin 1) K →ₗ[K] Matrix (Fin n) (Fin n) K)
         (Λ : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K)
         (P : Matrix (Fin 1) (Fin n) K)
         (Q : Matrix (Fin n) (Fin 1) K),
        (∀ X Y, (ΦA X + Λ (ΦB Y), ΦB Y) ∈ V) ∧
        (∀ X Y, P * (ΦA X * ΦB Y) * Q = X * Y))) ∧
    (∃ (V₀ : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K)),
      (n * n + n * n) - Module.finrank K V₀ = n * n ∧
      (∀ p ∈ V₀, ∀ q ∈ V₀, p.1 * q.2 + q.1 * p.2 = 0) ∧
      ¬ ∃ (ΦA : Matrix (Fin 1) (Fin 1) K →ₗ[K] Matrix (Fin n) (Fin n) K)
          (ΦB : Matrix (Fin 1) (Fin 1) K →ₗ[K] Matrix (Fin n) (Fin n) K)
          (Λ : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K)
          (P : Matrix (Fin 1) (Fin n) K)
          (Q : Matrix (Fin n) (Fin 1) K),
        (∀ X Y, (ΦA X + Λ (ΦB Y), ΦB Y) ∈ V₀) ∧
        (∀ X Y, P * (ΦA X * ΦB Y) * Q = X * Y)) :=
  Proofs.polarized_annihilation_threshold_exact_any_field K n

/-- Direct square arbitrary-field tensor-rank preservation (no cubing): any rank-`R` bilinear
decomposition of `p₁.1 * p₂.2 + p₂.1 * p₁.2` on `V × V` (`codim V ≤ h`) forces
`mmTensorRank K (n - Nat.sqrt h) ≤ R`. -/
theorem polarized_sharp_square_tensor_rank_lb_any_field {K : Type*} [Field K] {n h R : ℕ}
    (V : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K))
    (hcodim : (n * n + n * n) - Module.finrank K V ≤ h)
    (u v : Fin R → (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K) →ₗ[K] K)
    (W : Fin R → Matrix (Fin n) (Fin n) K)
    (hdecomp : ∀ p₁ ∈ V, ∀ p₂ ∈ V,
      p₁.1 * p₂.2 + p₂.1 * p₁.2 = ∑ t : Fin R, (u t p₁ * v t p₂) • W t) :
    mmTensorRank K (n - Nat.sqrt h) ≤ R :=
  Proofs.polarized_sharp_square_tensor_rank_lb_any_field V hcodim u v W hdecomp

/-- Direct square `𝔽₂` Boolean-circuit tensor-rank bound (no cubing, no `n ≥ N₀` threshold):
any `f2MM n` circuit whose wires drop to `IsDegLe 2` on `V ≤ 𝔽₂^{2n²}` of codimension `≤ h`
satisfies `f2MMTensorRank (n - Nat.sqrt h) ≤ 2 * C.mcSize`. -/
theorem track19_subspace_deg2_sharp_square_tensor_rank_le {n h : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (hcodim : (n * n + n * n) - Module.finrank (ZMod 2) V ≤ h)
    (hdeg2 : ∀ i : Fin (n * n + n * n + C.mcSize), IsDegLe 2 (fun x : V => C.program.wireZ2 i x.1)) :
    f2MMTensorRank (n - Nat.sqrt h) ≤ 2 * C.mcSize :=
  Proofs.track19_subspace_deg2_sharp_square_tensor_rank_le C hcomp V hcodim hdeg2

/-- Direct linear-scale square corollary for every fixed fractional gap `num < den` and all `n : ℕ`:
whenever `den * h ≤ num * n²`, unconditionally yields `((den - num) * n) / (2 * den) ≤ n - Nat.sqrt h`
and `f2MMTensorRank (n - Nat.sqrt h) ≤ 2 * C.mcSize`. -/
theorem track19_subspace_deg2_sharp_linear_scale {num den n h : ℕ}
    (hden : 0 < den) (hnd : num < den)
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (hcodim : (n * n + n * n) - Module.finrank (ZMod 2) V ≤ h)
    (hfrac : den * h ≤ num * (n * n))
    (hdeg2 : ∀ i : Fin (n * n + n * n + C.mcSize), IsDegLe 2 (fun x : V => C.program.wireZ2 i x.1)) :
    ((den - num) * n) / (2 * den) ≤ n - Nat.sqrt h ∧
    f2MMTensorRank (n - Nat.sqrt h) ≤ 2 * C.mcSize :=
  Proofs.track19_subspace_deg2_sharp_linear_scale hden hnd C hcomp V hcodim hfrac hdeg2

end PolarizedMMSharp
