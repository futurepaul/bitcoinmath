module

public import MultiformCubicKoszul

/-!
# Solution Module for `multiform-cubic-koszul-deg6-mm`

Exports complete, kernel-checked proofs of all 26 headline theorems stated in `Challenge.lean`
under the exact same declaration names and syntactically identical types in namespace
`MultiformCubicKoszul`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MultiformCubicKoszul

open scoped BigOperators Matrix
open Module Submodule

/-! ### Section 1 — Front A: Sharpened Single-Form `Λ³ ∧ Λ³ → Λ⁶` Rigidity (`14` & Exact `N = 10`) -/

/-- Sufficient single-form cubic × cubic Koszul rigidity at uniform contraction rank `≥ 14`. -/
theorem cubic_wedge_cubic_koszul_rigidity_14 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] (τ : AltFormOn E 3) (hτ : τ ≠ 0)
    (hrk : ∀ v : E, v ≠ 0 → 14 ≤ finrank (ZMod 2) (LinearMap.range (contractAlt3 τ v).bilin)) :
    (∀ u : AltFormOn E 3, wedgeAlt τ u = 0 → u = 0 ∨ u = τ) ∧
    finrank (ZMod 2) (LinearMap.ker (wedgeLeftAlt3 τ)) = 1 :=
  Proofs.cubic_wedge_cubic_koszul_rigidity_14 τ hτ hrk

/-- Boolean degree-6 cubic × cubic rigidity corollary at uniform contraction rank `≥ 14`. -/
theorem cubic_mul_cubic_deg5_koszul_rigidity_14 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {c₁ c₂ : E → ZMod 2} (hc₁ : IsDegLe 3 c₁) (hc₂ : IsDegLe 3 c₂)
    (hτne : topFormOn 3 c₁ hc₁ ≠ 0)
    (hrk : ∀ v : E, v ≠ 0 → 14 ≤ finrank (ZMod 2) (LinearMap.range (contractAlt3 (topFormOn 3 c₁ hc₁) v).bilin))
    (h5 : IsDegLe 5 (fun x => c₁ x * c₂ x)) :
    IsDegLe 2 c₂ ∨ IsDegLe 2 (fun x => c₁ x + c₂ x) :=
  Proofs.cubic_mul_cubic_deg5_koszul_rigidity_14 hc₁ hc₂ hτne hrk h5

/-- Infinite non-vacuous single-form rigidity family on `𝔽₂^{3m}` for every `m ≥ 7` (`N ≥ 21`). -/
theorem galois_det3_koszul_rigidity_all_m_ge_7 (m : ℕ) (hm : 7 ≤ m) :
    ∃ τ : AltFormOn (Fin (3 * m) → ZMod 2) 3,
      (∀ v : Fin (3 * m) → ZMod 2, v ≠ 0 → finrank (ZMod 2) (LinearMap.range (contractAlt3 τ v).bilin) = 2 * m) ∧
      (∀ u : AltFormOn (Fin (3 * m) → ZMod 2) 3, wedgeAlt τ u = 0 → u = 0 ∨ u = τ) ∧
      finrank (ZMod 2) (LinearMap.ker (wedgeLeftAlt3 τ)) = 1 :=
  Proofs.galois_det3_koszul_rigidity_all_m_ge_7 m hm

/-- Existence of a rigid alternating 3-form `τ ∈ Λ³(𝔽₂^{10})` with `finrank (ker (τ ∧ ·)) = 1`. -/
theorem exists_rigid_alt3_f2_10 :
    ∃ τ : AltFormOn (Fin 10 → ZMod 2) 3,
      τ ≠ 0 ∧
      (∀ u : AltFormOn (Fin 10 → ZMod 2) 3, wedgeAlt τ u = 0 → u = 0 ∨ u = τ) ∧
      finrank (ZMod 2) (LinearMap.ker (wedgeLeftAlt3 τ)) = 1 :=
  Proofs.exists_rigid_alt3_f2_10

/-- Exact minimal rigid ambient dimension `N = 10` among `N ≥ 4`: every nonzero 3-form on `𝔽₂^N`
for `4 ≤ N ≤ 9` has `dim ker ≥ 2`, while `𝔽₂^{10}` has a rigid 3-form with `dim ker = 1`. -/
theorem cubic_wedge_cubic_exact_min_dim_10 :
    (∀ N : ℕ, 4 ≤ N → N ≤ 9 → ∀ τ : AltFormOn (Fin N → ZMod 2) 3, τ ≠ 0 →
      2 ≤ finrank (ZMod 2) (LinearMap.ker (wedgeLeftAlt3 τ))) ∧
    (∃ τ : AltFormOn (Fin 10 → ZMod 2) 3, τ ≠ 0 ∧
      finrank (ZMod 2) (LinearMap.ker (wedgeLeftAlt3 τ)) = 1) :=
  Proofs.cubic_wedge_cubic_exact_min_dim_10

/-! ### Section 2 — Front B: Multi-Form `Λ¹ ∧ Λ³`, `Λ² ∧ Λ³`, `Λ³ ∧ Λ³` Rigidity & All-`s` `6s` Obstruction -/

/-- Multi-form linear × cubic rigidity (`Λ¹ ∧ Λ³ → Λ⁴`) at uniform contraction rank `≥ 2s + 2`. -/
theorem multiform_lin_wedge_cubic_rigidity {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {s : ℕ} (hs : 1 ≤ s)
    (τ : Fin s → AltFormOn E 3)
    (hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 → ∀ v : E, v ≠ 0 →
      2 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (contractAlt3 (∑ i, c i • τ i) v).bilin))
    (ℓ : Fin s → E →ₗ[ZMod 2] ZMod 2)
    (hsyz : ∑ i : Fin s, wedgeAlt (linToAlt1 (ℓ i)) (τ i) = 0) :
    ∀ i : Fin s, ℓ i = 0 :=
  Proofs.multiform_lin_wedge_cubic_rigidity hs τ hrk ℓ hsyz

/-- Multi-form quadratic × cubic rigidity (`Λ² ∧ Λ³ → Λ⁵`) at uniform contraction rank `≥ 6s + 2`,
with zero rank assumption on the 2-forms `ω_i`. -/
theorem multiform_quad_wedge_cubic_rigidity {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {s : ℕ} (hs : 1 ≤ s)
    (τ : Fin s → AltFormOn E 3)
    (hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 → ∀ v : E, v ≠ 0 →
      6 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (contractAlt3 (∑ i, c i • τ i) v).bilin))
    (ω : Fin s → Alt2FormOn E)
    (hsyz : ∑ i : Fin s, wedgeAlt (alt2ToAltForm (ω i)) (τ i) = 0) :
    ∀ i : Fin s, (ω i).bilin = 0 :=
  Proofs.multiform_quad_wedge_cubic_rigidity hs τ hrk ω hsyz

/-- Multi-form cubic × cubic Koszul rigidity (`Λ³ ∧ Λ³ → Λ⁶`) at uniform contraction rank
`≥ 9 s² + 9 s + 2`: for nonzero `τ`, every degree-6 syzygy is symmetric Koszul-trivial and
`finrank (ker (multiWedgeAlt3 τ)) = s(s + 1)/2`. -/
theorem multiform_cubic_wedge_cubic_koszul_rigidity {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {s : ℕ} (hs : 1 ≤ s)
    (τ : Fin s → AltFormOn E 3) (hτ : τ ≠ 0)
    (hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 → ∀ v : E, v ≠ 0 →
      9 * s ^ 2 + 9 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (contractAlt3 (∑ i, c i • τ i) v).bilin)) :
    (∀ u : Fin s → AltFormOn E 3, ∑ i : Fin s, wedgeAlt (τ i) (u i) = 0 →
      ∃ c : Fin s → Fin s → ZMod 2, (∀ i j, c i j = c j i) ∧ ∀ i, u i = ∑ j : Fin s, c i j • τ j) ∧
    finrank (ZMod 2) (LinearMap.ker (multiWedgeAlt3 τ)) = s * (s + 1) / 2 :=
  Proofs.multiform_cubic_wedge_cubic_koszul_rigidity hs τ hτ hrk

/-- Exact multi-form uniform contraction rank `2m` on `𝔽₂^{3m}` for every `1 ≤ s ≤ m`. -/
theorem galois_det3_multiform_contraction_rank_exact (s m : ℕ) (hs : 1 ≤ s) (hsm : s ≤ m) :
    ∃ τ : Fin s → AltFormOn (Fin (3 * m) → ZMod 2) 3,
      ∀ c : Fin s → ZMod 2, c ≠ 0 → ∀ v : Fin (3 * m) → ZMod 2, v ≠ 0 →
        finrank (ZMod 2) (LinearMap.range (contractAlt3 (∑ i, c i • τ i) v).bilin) = 2 * m :=
  Proofs.galois_det3_multiform_contraction_rank_exact s m hs hsm

/-- Infinite non-vacuous multi-form cubic × cubic rigidity family on `𝔽₂^{3m}` for every
`s ≥ 1` and `2m ≥ 9 s² + 9 s + 2`. -/
theorem galois_det3_multiform_koszul_rigidity (s m : ℕ) (hs : 1 ≤ s)
    (hm : 9 * s ^ 2 + 9 * s + 2 ≤ 2 * m) :
    ∃ τ : Fin s → AltFormOn (Fin (3 * m) → ZMod 2) 3,
      (∀ c : Fin s → ZMod 2, c ≠ 0 → ∀ v : Fin (3 * m) → ZMod 2, v ≠ 0 →
        finrank (ZMod 2) (LinearMap.range (contractAlt3 (∑ i, c i • τ i) v).bilin) = 2 * m) ∧
      (∀ u : Fin s → AltFormOn (Fin (3 * m) → ZMod 2) 3, ∑ i : Fin s, wedgeAlt (τ i) (u i) = 0 →
        ∃ c : Fin s → Fin s → ZMod 2, (∀ i j, c i j = c j i) ∧ ∀ i, u i = ∑ j : Fin s, c i j • τ j) ∧
      finrank (ZMod 2) (LinearMap.ker (multiWedgeAlt3 τ)) = s * (s + 1) / 2 :=
  Proofs.galois_det3_multiform_koszul_rigidity s m hs hm

/-- Universal all-`s` non-Koszul cubic × cubic obstruction family on `𝔽₂^{9s}` with exact
uniform contraction rank `6s`. -/
theorem galois_cubic_obstruction_family_all_s (s : ℕ) (hs : 1 ≤ s) :
    ∃ (τ u : Fin s → AltFormOn (Fin (9 * s) → ZMod 2) 3),
      (∀ c : Fin s → ZMod 2, c ≠ 0 → ∀ v : Fin (9 * s) → ZMod 2, v ≠ 0 →
        finrank (ZMod 2) (LinearMap.range (contractAlt3 (∑ i, c i • τ i) v).bilin) = 6 * s) ∧
      (∑ i : Fin s, wedgeAlt (τ i) (u i) = 0) ∧
      ¬ ∃ c : Fin s → Fin s → ZMod 2, ∀ i : Fin s, u i = ∑ j : Fin s, c i j • τ j :=
  Proofs.galois_cubic_obstruction_family_all_s s hs

/-- Unified all-`s` multi-form cubic × cubic Koszul threshold bounds: sufficient upper bounds
(`14` for `s = 1`, `9 s² + 9 s + 2` for all `s ≥ 1`) paired with the universal `6s` obstruction. -/
theorem multiform_cubic_koszul_bounds_all_s :
    (∀ (E : Type) [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
      (τ : AltFormOn E 3), τ ≠ 0 →
      (∀ v : E, v ≠ 0 → 14 ≤ finrank (ZMod 2) (LinearMap.range (contractAlt3 τ v).bilin)) →
      (∀ u : AltFormOn E 3, wedgeAlt τ u = 0 → u = 0 ∨ u = τ) ∧
      finrank (ZMod 2) (LinearMap.ker (wedgeLeftAlt3 τ)) = 1) ∧
    (∀ (E : Type) [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
      (s : ℕ), 1 ≤ s → ∀ (τ : Fin s → AltFormOn E 3), τ ≠ 0 →
      (∀ c : Fin s → ZMod 2, c ≠ 0 → ∀ v : E, v ≠ 0 →
        9 * s ^ 2 + 9 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (contractAlt3 (∑ i, c i • τ i) v).bilin)) →
      (∀ u : Fin s → AltFormOn E 3, ∑ i : Fin s, wedgeAlt (τ i) (u i) = 0 →
        ∃ c : Fin s → Fin s → ZMod 2, (∀ i j, c i j = c j i) ∧ ∀ i, u i = ∑ j : Fin s, c i j • τ j) ∧
      finrank (ZMod 2) (LinearMap.ker (multiWedgeAlt3 τ)) = s * (s + 1) / 2) ∧
    (∀ (s : ℕ), 1 ≤ s →
      ∃ (τ u : Fin s → AltFormOn (Fin (9 * s) → ZMod 2) 3),
        (∀ c : Fin s → ZMod 2, c ≠ 0 → ∀ v : Fin (9 * s) → ZMod 2, v ≠ 0 →
          finrank (ZMod 2) (LinearMap.range (contractAlt3 (∑ i, c i • τ i) v).bilin) = 6 * s) ∧
        (∑ i : Fin s, wedgeAlt (τ i) (u i) = 0) ∧
        ¬ ∃ c : Fin s → Fin s → ZMod 2, ∀ i : Fin s, u i = ∑ j : Fin s, c i j • τ j) :=
  Proofs.multiform_cubic_koszul_bounds_all_s

/-! ### Section 3 — Front C: Zero-Cut `(3, 3) → 3` & Hybrid `(2, 2) + (3, 3)` `MM_n` / `f2MatSq` Collapse + Rim Wall 42A -/

/-- Stage 1 (`6 → (2, 3)`): zero-cut Boolean cubic × cubic collapse under `cubicKoszulRankBound s`. -/
theorem multiform_cubic_mul_cubic_deg5_collapse {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {s : ℕ}
    (c d : Fin s → E → ZMod 2) (hc : ∀ i, IsDegLe 3 (c i)) (hd : ∀ i, IsDegLe 3 (d i))
    (hrk : ∀ a : Fin s → ZMod 2, a ≠ 0 → ∀ v : E, v ≠ 0 →
      cubicKoszulRankBound s ≤
        finrank (ZMod 2) (LinearMap.range (contractAlt3 (∑ i, a i • topFormOn 3 (c i) (hc i)) v).bilin))
    (hdeg5 : IsDegLe 5 (fun x => ∑ i : Fin s, c i x * d i x)) :
    ∃ (C : Fin s → Fin s → ZMod 2) (q : Fin s → E → ZMod 2),
      (∀ i j, C i j = C j i) ∧
      (∀ i, IsDegLe 2 (q i)) ∧
      (∀ i x, d i x = (∑ j : Fin s, C i j * c j x) + q i x) ∧
      (∀ x, ∑ i : Fin s, c i x * d i x =
        (∑ i : Fin s, C i i * c i x) + ∑ i : Fin s, q i x * c i x) ∧
      (∀ i, d i = 0 → (∀ j, C i j = 0) ∧ q i = 0) :=
  Proofs.multiform_cubic_mul_cubic_deg5_collapse c d hc hd hrk hdeg5

/-- Stage 2 (`(2, 3) → (1, 3)`): zero-cut quadratic × cubic collapse under rank `≥ 6s + 2`. -/
theorem multiform_quad_mul_cubic_deg4_collapse {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {s : ℕ}
    (c q : Fin s → E → ZMod 2) (hc : ∀ i, IsDegLe 3 (c i)) (hq : ∀ i, IsDegLe 2 (q i))
    (hrk : ∀ a : Fin s → ZMod 2, a ≠ 0 → ∀ v : E, v ≠ 0 →
      6 * s + 2 ≤
        finrank (ZMod 2) (LinearMap.range (contractAlt3 (∑ i, a i • topFormOn 3 (c i) (hc i)) v).bilin))
    (hdeg4 : IsDegLe 4 (fun x => ∑ i : Fin s, q i x * c i x)) :
    ∀ i : Fin s, IsDegLe 1 (q i) :=
  Proofs.multiform_quad_mul_cubic_deg4_collapse c q hc hq hrk hdeg4

/-- Stage 3 (`(1, 3) → 3`): zero-cut affine × cubic collapse to pure scalars under rank `≥ 2s + 2`. -/
theorem multiform_lin_mul_cubic_deg3_collapse {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {s : ℕ}
    (c ℓ : Fin s → E → ZMod 2) (hc : ∀ i, IsDegLe 3 (c i)) (hℓ : ∀ i, IsDegLe 1 (ℓ i))
    (hrk : ∀ a : Fin s → ZMod 2, a ≠ 0 → ∀ v : E, v ≠ 0 →
      2 * s + 2 ≤
        finrank (ZMod 2) (LinearMap.range (contractAlt3 (∑ i, a i • topFormOn 3 (c i) (hc i)) v).bilin))
    (hdeg3 : IsDegLe 3 (fun x => ∑ i : Fin s, ℓ i x * c i x)) :
    ∃ e : Fin s → ZMod 2, (∀ i x, ℓ i x = e i) ∧
      (∀ x, ∑ i : Fin s, ℓ i x * c i x = ∑ i : Fin s, e i * c i x) :=
  Proofs.multiform_lin_mul_cubic_deg3_collapse c ℓ hc hℓ hrk hdeg3

/-- Complete zero-cut 3-stage `(3, 3) → 3` Boolean cascade collapsing a degree-`≤ 3` sum of
cubic products identically to a support-preserving scalar linear combination on all of `E`. -/
theorem multiform_cubic_mul_cubic_deg3_zero_cut_collapse {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {s : ℕ}
    (c d : Fin s → E → ZMod 2) (hc : ∀ i, IsDegLe 3 (c i)) (hd : ∀ i, IsDegLe 3 (d i))
    (hrk : ∀ a : Fin s → ZMod 2, a ≠ 0 → ∀ v : E, v ≠ 0 →
      cubicKoszulRankBound s ≤
        finrank (ZMod 2) (LinearMap.range (contractAlt3 (∑ i, a i • topFormOn 3 (c i) (hc i)) v).bilin))
    (hdeg3 : IsDegLe 3 (fun x => ∑ i : Fin s, c i x * d i x)) :
    ∃ coeff : Fin s → ZMod 2,
      (∀ x : E, ∑ i : Fin s, c i x * d i x = ∑ i : Fin s, coeff i * c i x) ∧
      (∀ i : Fin s, d i = 0 → coeff i = 0) :=
  Proofs.multiform_cubic_mul_cubic_deg3_zero_cut_collapse c d hc hd hrk hdeg3

/-- Hybrid `(1, 3) + (2, 2)` degree-4 decoupling: forces all linear multipliers `L_a = 0`. -/
theorem hybrid_lin_cubic_plus_quad_quad_decoupling {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    [FiniteDimensional (ZMod 2) W] {s₂ s₆ : ℕ}
    (ω : Fin s₂ → Alt2FormOn W) (η : Fin s₂ → AltFormOn W 2)
    (L : Fin s₆ → W →ₗ[ZMod 2] ZMod 2) (τ : Fin s₆ → AltFormOn W 3)
    (hrk_ω : ∀ b : Fin s₂ → ZMod 2, b ≠ 0 →
      4 * s₂ + 2 * s₆ + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i, b i • (ω i).bilin)))
    (hrk_τ : ∀ a : Fin s₆ → ZMod 2, a ≠ 0 → ∀ v : W, v ≠ 0 →
      2 * s₂ + 2 * s₆ + 2 ≤ finrank (ZMod 2) (LinearMap.range (contractAlt3 (∑ r, a r • τ r) v).bilin))
    (hsyz : ∑ i : Fin s₂, wedgeAlt (alt2ToAltForm (ω i)) (η i) +
            ∑ a : Fin s₆, wedgeAlt (linToAlt1 (L a)) (τ a) = 0) :
    ∀ a : Fin s₆, L a = 0 :=
  Proofs.hybrid_lin_cubic_plus_quad_quad_decoupling ω η L τ hrk_ω hrk_τ hsyz

/-- Hybrid Boolean degree-6 `(3, 3)` and degree-4 `(2, 2)` simultaneous collapse on `W`. -/
theorem hybrid_deg6_cubic_and_deg4_quad_collapse {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    [FiniteDimensional (ZMod 2) W] {s₂ s₆ : ℕ}
    (q : Fin s₂ → W → ZMod 2) (hq : ∀ i, IsDegLe 2 (q i))
    (ω : Fin s₂ → Alt2FormOn W) (hω : ∀ i x y, (ω i).bilin x y = polarForm (q i) x y)
    (c : Fin s₆ → W → ZMod 2) (hc : ∀ a, IsDegLe 3 (c a))
    (hrk_ω : ∀ b : Fin s₂ → ZMod 2, b ≠ 0 →
      4 * s₂ + 2 * s₆ + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i, b i • (ω i).bilin)))
    (hrk_τ : ∀ a : Fin s₆ → ZMod 2, a ≠ 0 → ∀ v : W, v ≠ 0 →
      max (cubicKoszulRankBound s₆) (2 * s₂ + 2 * s₆ + 2) ≤
        finrank (ZMod 2) (LinearMap.range (contractAlt3 (∑ r, a r • topFormOn 3 (c r) (hc r)) v).bilin))
    (p : Fin s₂ → W → ZMod 2) (hp : ∀ i, IsDegLe 2 (p i))
    (d : Fin s₆ → W → ZMod 2) (hd : ∀ a, IsDegLe 3 (d a))
    (hdeg3 : IsDegLe 3 (fun x => (∑ i : Fin s₂, q i x * p i x) + ∑ a : Fin s₆, c a x * d a x)) :
    ∃ (coeff : Fin s₆ → ZMod 2) (L : Fin s₂ → W →ₗ[ZMod 2] ZMod 2) (e : Fin s₂ → ZMod 2),
      (∀ x : W, ∑ a : Fin s₆, c a x * d a x = ∑ a : Fin s₆, coeff a * c a x) ∧
      (∀ a : Fin s₆, d a = 0 → coeff a = 0) ∧
      (∀ x : W, ∑ i : Fin s₂, q i x * p i x = ∑ i : Fin s₂, (L i x + e i) * q i x) :=
  Proofs.hybrid_deg6_cubic_and_deg4_quad_collapse q hq ω hω c hc hrk_ω hrk_τ p hp d hd hdeg3

/-- Zero-cut `(3, 3)` cubic × cubic circuit collapse to a pure `IsDegLe 3` program on all of `𝔽₂^N`
with `degQuotDim P' 2 ≤ degQuotDim P 2`. -/
theorem deg6_cubic_cubic_zero_cut_collapse_to_deg3 {N m : ℕ} (P : MCProgram N m)
    (h33 : IsDeg3OrHighRankCubicCubicProgram P) :
    ∃ P' : MCProgram N m,
      (∀ i : Fin (N + m), IsDegLe 3 (P'.wireZ2 i)) ∧
      (∀ i : Fin (N + m), (∀ x, P'.wireZ2 i x = P.wireZ2 i x) ∨ (∀ x, P'.wireZ2 i x = 0)) ∧
      degQuotDim P' 2 ≤ degQuotDim P 2 ∧
      (∀ (c₀ : ZMod 2) (α : Fin (N + m) → ZMod 2),
        IsDegLe 3 (fun x => c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x) →
        ∃ (c' : ZMod 2) (β : Fin (N + m) → ZMod 2),
          ∀ x, c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x = c' + ∑ j : Fin (N + m), β j * P'.wireZ2 j x) :=
  Proofs.deg6_cubic_cubic_zero_cut_collapse_to_deg3 P h33

/-- Zero-cut degree-6 `(3, 3)` `MM_n` tensor-rank extraction bound. -/
theorem track42_deg6_cubic_cubic_mm {n : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n)) (hcomp : C.computes (f2MM n))
    (h33 : IsDeg3OrHighRankCubicCubicProgram C.program) :
    f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2)) ≤ 3150 * C.mcSize :=
  Proofs.track42_deg6_cubic_cubic_mm C hcomp h33

/-- Zero-cut degree-6 `(3, 3)` binary matrix squaring `f2MatSq n` tensor-rank extraction bound. -/
theorem track42_deg6_cubic_cubic_matsq_quarter_nsq {n : ℕ}
    (C : MCCircuit (n * n) (n * n)) (hcomp : C.computes (f2MatSq n))
    (h33 : IsDeg3OrHighRankCubicCubicProgram C.program) :
    f2MMTensorRank (n / 2 - Nat.sqrt (degQuotDim C.program 2)) ≤ 3150 * C.mcSize :=
  Proofs.track42_deg6_cubic_cubic_matsq_quarter_nsq C hcomp h33

/-- Simultaneous hybrid `(2, 2) + (3, 3)` circuit collapse to a pure `IsDegLe 3` program on a
subspace `W₂ ≤ 𝔽₂^N` of codimension `≤ 3 t₂² + 2 t₂ t₆ + 2 t₂`. -/
theorem hybrid_deg6_cubic_and_deg4_collapse_to_deg3 {N m t₂ t₆ : ℕ}
    (P : MCProgram N m) (hhyb : IsDeg3OrHybridDeg4AndHighRankDeg6Program t₂ t₆ P) :
    ∃ (W₂ : Submodule (ZMod 2) (Fin N → ZMod 2)) (P' : MCProgram N m),
      N - finrank (ZMod 2) W₂ ≤ 3 * t₂ ^ 2 + 2 * t₂ * t₆ + 2 * t₂ ∧
      (∀ i : Fin (N + m), IsDegLe 3 (fun x : W₂ => P'.wireZ2 i x.1)) ∧
      (∀ i : Fin (N + m), (∀ x : W₂, P'.wireZ2 i x.1 = P.wireZ2 i x.1) ∨ (∀ x : W₂, P'.wireZ2 i x.1 = 0)) ∧
      degQuotDimOn P' 2 W₂ ≤ degQuotDim P 2 ∧
      (∀ (c₀ : ZMod 2) (α : Fin (N + m) → ZMod 2),
        IsDegLe 3 (fun x : Fin N → ZMod 2 => c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x) →
        ∃ (c' : ZMod 2) (β : Fin (N + m) → ZMod 2),
          ∀ x : W₂, c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x.1 = c' + ∑ j : Fin (N + m), β j * P'.wireZ2 j x.1) :=
  Proofs.hybrid_deg6_cubic_and_deg4_collapse_to_deg3 P hhyb

/-- Simultaneous hybrid `(2, 2) + (3, 3)` `MM_n` tensor-rank extraction bound. -/
theorem track42_hybrid_deg6_deg4_mm {n t₂ t₆ : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n)) (hcomp : C.computes (f2MM n))
    (hhyb : IsDeg3OrHybridDeg4AndHighRankDeg6Program t₂ t₆ C.program) :
    f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2 + (3 * t₂ ^ 2 + 2 * t₂ * t₆ + 2 * t₂))) ≤
      3150 * C.mcSize :=
  Proofs.track42_hybrid_deg6_deg4_mm C hcomp hhyb

/-- Simultaneous hybrid `(2, 2) + (3, 3)` binary matrix squaring `f2MatSq n` tensor-rank extraction bound. -/
theorem track42_hybrid_deg6_deg4_matsq_quarter_nsq {n t₂ t₆ : ℕ}
    (C : MCCircuit (n * n) (n * n)) (hcomp : C.computes (f2MatSq n))
    (hhyb : IsDeg3OrHybridDeg4AndHighRankDeg6Program t₂ t₆ C.program) :
    f2MMTensorRank (n / 2 - Nat.sqrt (degQuotDim C.program 2 + (3 * t₂ ^ 2 + 2 * t₂ * t₆ + 2 * t₂))) ≤
      3150 * C.mcSize :=
  Proofs.track42_hybrid_deg6_deg4_matsq_quarter_nsq C hcomp hhyb

/-- Rim Wall 42A: for every `m ≥ 1`, there exists an alternating 3-form on `𝔽₂^{3 + 3m}` possessing
a nonzero vector whose contraction has rank `2` that cannot be annihilated on any subspace of
codimension `< m`. -/
theorem low_contraction_rank_cubic_unbounded_kill_codim (m : ℕ) (hm : 1 ≤ m) :
    ∃ (τ : AltFormOn (Fin (3 + 3 * m) → ZMod 2) 3) (v₀ : Fin (3 + 3 * m) → ZMod 2),
      v₀ ≠ 0 ∧
      finrank (ZMod 2) (LinearMap.range (contractAlt3 τ v₀).bilin) = 2 ∧
      ∀ W : Submodule (ZMod 2) (Fin (3 + 3 * m) → ZMod 2),
        (3 + 3 * m) - finrank (ZMod 2) W < m →
        τ.compLinearMap W.subtype ≠ 0 :=
  Proofs.low_contraction_rank_cubic_unbounded_kill_codim m hm

/-! ### Section 4 — Zero-Hypothesis Master Capstone -/

/-- Master capstone packaging Front A (`m ≥ 7` rigidity and exact `N = 9 → 10` transition),
Front B (universal all-`s` `9 s² + 9 s + 2` multi-form rigidity and `6s` obstruction), and
Front C (zero-cut `(3, 3)` and hybrid `(2, 2) + (3, 3)` `MM_n` / `f2MatSq` extraction bounds plus
unbounded annihilation codimension for rank-`2` contractions). -/
theorem track42_master_capstone :
    (∀ m : ℕ, 7 ≤ m →
      ∃ τ : AltFormOn (Fin (3 * m) → ZMod 2) 3,
        (∀ v : Fin (3 * m) → ZMod 2, v ≠ 0 →
          finrank (ZMod 2) (LinearMap.range (contractAlt3 τ v).bilin) = 2 * m) ∧
        (∀ u : AltFormOn (Fin (3 * m) → ZMod 2) 3, wedgeAlt τ u = 0 → u = 0 ∨ u = τ) ∧
        finrank (ZMod 2) (LinearMap.ker (wedgeLeftAlt3 τ)) = 1) ∧
    ((∀ N : ℕ, 4 ≤ N → N ≤ 9 → ∀ τ : AltFormOn (Fin N → ZMod 2) 3, τ ≠ 0 →
        2 ≤ finrank (ZMod 2) (LinearMap.ker (wedgeLeftAlt3 τ))) ∧
      ∃ τ : AltFormOn (Fin 10 → ZMod 2) 3,
        τ ≠ 0 ∧
        (∀ u : AltFormOn (Fin 10 → ZMod 2) 3, wedgeAlt τ u = 0 → u = 0 ∨ u = τ) ∧
        finrank (ZMod 2) (LinearMap.ker (wedgeLeftAlt3 τ)) = 1) ∧
    (∀ (s : ℕ), 1 ≤ s →
      (∀ m : ℕ, 9 * s ^ 2 + 9 * s + 2 ≤ 2 * m →
        ∃ τ : Fin s → AltFormOn (Fin (3 * m) → ZMod 2) 3,
          (∀ c : Fin s → ZMod 2, c ≠ 0 → ∀ v : Fin (3 * m) → ZMod 2, v ≠ 0 →
            finrank (ZMod 2) (LinearMap.range (contractAlt3 (∑ i, c i • τ i) v).bilin) = 2 * m) ∧
          (∀ u : Fin s → AltFormOn (Fin (3 * m) → ZMod 2) 3, ∑ i, wedgeAlt (τ i) (u i) = 0 →
            ∃ c : Fin s → Fin s → ZMod 2, (∀ i j, c i j = c j i) ∧ ∀ i, u i = ∑ j, c i j • τ j) ∧
          finrank (ZMod 2) (LinearMap.ker (multiWedgeAlt3 τ)) = s * (s + 1) / 2) ∧
      (∃ (τ u : Fin s → AltFormOn (Fin (9 * s) → ZMod 2) 3),
        (∀ c : Fin s → ZMod 2, c ≠ 0 → ∀ v : Fin (9 * s) → ZMod 2, v ≠ 0 →
          finrank (ZMod 2) (LinearMap.range (contractAlt3 (∑ i, c i • τ i) v).bilin) = 6 * s) ∧
        ∑ i : Fin s, wedgeAlt (τ i) (u i) = 0 ∧
        ¬ ∃ c : Fin s → Fin s → ZMod 2, ∀ i : Fin s, u i = ∑ j : Fin s, c i j • τ j)) ∧
    (∀ (n : ℕ) (C : MCCircuit (n * n + n * n) (n * n)),
      C.computes (f2MM n) → IsDeg3OrHighRankCubicCubicProgram C.program →
      f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2)) ≤ 3150 * C.mcSize) ∧
    (∀ (n : ℕ) (C : MCCircuit (n * n) (n * n)),
      C.computes (f2MatSq n) → IsDeg3OrHighRankCubicCubicProgram C.program →
      f2MMTensorRank (n / 2 - Nat.sqrt (degQuotDim C.program 2)) ≤ 3150 * C.mcSize) ∧
    (∀ (n t₂ t₆ : ℕ) (C : MCCircuit (n * n + n * n) (n * n)),
      C.computes (f2MM n) → IsDeg3OrHybridDeg4AndHighRankDeg6Program t₂ t₆ C.program →
      f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2 + (3 * t₂ ^ 2 + 2 * t₂ * t₆ + 2 * t₂))) ≤
        3150 * C.mcSize) ∧
    (∀ (n t₂ t₆ : ℕ) (C : MCCircuit (n * n) (n * n)),
      C.computes (f2MatSq n) → IsDeg3OrHybridDeg4AndHighRankDeg6Program t₂ t₆ C.program →
      f2MMTensorRank (n / 2 - Nat.sqrt (degQuotDim C.program 2 + (3 * t₂ ^ 2 + 2 * t₂ * t₆ + 2 * t₂))) ≤
        3150 * C.mcSize) ∧
    (∀ m : ℕ, 1 ≤ m →
      ∃ (τ : AltFormOn (Fin (3 + 3 * m) → ZMod 2) 3) (v₀ : Fin (3 + 3 * m) → ZMod 2),
        v₀ ≠ 0 ∧
        finrank (ZMod 2) (LinearMap.range (contractAlt3 τ v₀).bilin) = 2 ∧
        ∀ W : Submodule (ZMod 2) (Fin (3 + 3 * m) → ZMod 2),
          (3 + 3 * m) - finrank (ZMod 2) W < m →
          τ.compLinearMap W.subtype ≠ 0) :=
  Proofs.track42_master_capstone

end MultiformCubicKoszul
