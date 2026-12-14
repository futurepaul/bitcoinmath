module

public import RectAvoidAndHyperbolicGrowth

/-!
# Solution Module for `exact-rect-avoid-and-q2k1-growth`

Exports complete, kernel-checked proofs of all 25 headline theorems stated in `Challenge.lean`
under the exact same declaration names and syntactically identical types in namespace
`RectAvoidAndHyperbolicGrowth`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RectAvoidAndHyperbolicGrowth

open scoped BigOperators Matrix

/-- Universal rectangular codimension-`(b - m + 2)` surjectivity for `(X, Y) ↦ X * Yᵀ` over every field `K` and all `3 ≤ m < b`. -/
theorem matmul_surjective_of_codim_le_b_sub_m_add_2 {K : Type*} [Field K] {m b : ℕ}
    (hm : 3 ≤ m) (hmb : m < b)
    (z₀ : Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K)
    (W : Submodule K (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K))
    (hW : 2 * m * b - (b - m + 2) ≤ Module.finrank K W)
    (T : Matrix (Fin m) (Fin m) K) :
    ∃ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ = T :=
  Proofs.matmul_surjective_of_codim_le_b_sub_m_add_2 hm hmb z₀ W hW T

/-- Exact avoiding codimension `minAvoidCodim(3, b, K) = b` for all `b ≥ 4` and every field `K`. -/
theorem matmul_m3_rect_exact_min_avoid_codim {K : Type*} [Field K] {b : ℕ} (hb : 4 ≤ b) :
    (∀ (z₀ : Matrix (Fin 3) (Fin b) K × Matrix (Fin 3) (Fin b) K)
       (W : Submodule K (Matrix (Fin 3) (Fin b) K × Matrix (Fin 3) (Fin b) K)),
       2 * 3 * b - (b - 1) ≤ Module.finrank K W →
       ∀ T : Matrix (Fin 3) (Fin 3) K, ∃ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ = T) ∧
    (∃ (z₀ : Matrix (Fin 3) (Fin b) K × Matrix (Fin 3) (Fin b) K)
       (W : Submodule K (Matrix (Fin 3) (Fin b) K × Matrix (Fin 3) (Fin b) K))
       (T : Matrix (Fin 3) (Fin 3) K),
       Module.finrank K W + b = 2 * 3 * b ∧ ∀ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ ≠ T) :=
  Proofs.matmul_m3_rect_exact_min_avoid_codim hb

/-- Finite-field avoiding affine sheet-cover lower bound `≥ |K|^{b - m + 3}` for all `3 ≤ m < b`. -/
theorem matmul_rect_sheet_cover_lb_m3 {K : Type*} [Field K] [Fintype K] {m b : ℕ}
    (hm : 3 ≤ m) (hmb : m < b)
    {ι : Type*} (I : Finset ι)
    (z : ι → Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K)
    (W : ι → Submodule K (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K))
    (havoid : ∀ α ∈ I, ∃ T : Matrix (Fin m) (Fin m) K, ∀ w ∈ W α, (z α + w).1 * (z α + w).2ᵀ ≠ T)
    (hcover : ∀ p : Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K, ∃ α ∈ I, p - z α ∈ W α) :
    Fintype.card K ^ (b - m + 3) ≤ I.card :=
  Proofs.matmul_rect_sheet_cover_lb_m3 hm hmb I z W havoid hcover

/-- Exact avoiding codimension `minAvoidCodim(3, 5, K) = 5` over every field `K`. -/
theorem matmul_35_exact_min_avoid_codim {K : Type*} [Field K] :
    (∀ (z₀ : Matrix (Fin 3) (Fin 5) K × Matrix (Fin 3) (Fin 5) K)
       (W : Submodule K (Matrix (Fin 3) (Fin 5) K × Matrix (Fin 3) (Fin 5) K)),
       26 ≤ Module.finrank K W →
       ∀ T : Matrix (Fin 3) (Fin 3) K, ∃ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ = T) ∧
    (∃ (z₀ : Matrix (Fin 3) (Fin 5) K × Matrix (Fin 3) (Fin 5) K)
       (W : Submodule K (Matrix (Fin 3) (Fin 5) K × Matrix (Fin 3) (Fin 5) K))
       (T : Matrix (Fin 3) (Fin 3) K),
       Module.finrank K W + 5 = 30 ∧ ∀ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ ≠ T) :=
  Proofs.matmul_35_exact_min_avoid_codim

/-- Rectangular avoiding codimension bracket `minAvoidCodim(4, 5, K) ∈ [4, 5]` over every field `K`. -/
theorem matmul_45_min_avoid_codim_bracket_4_5 {K : Type*} [Field K] :
    (∀ (z₀ : Matrix (Fin 4) (Fin 5) K × Matrix (Fin 4) (Fin 5) K)
       (W : Submodule K (Matrix (Fin 4) (Fin 5) K × Matrix (Fin 4) (Fin 5) K)),
       37 ≤ Module.finrank K W →
       ∀ T : Matrix (Fin 4) (Fin 4) K, ∃ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ = T) ∧
    (∃ (z₀ : Matrix (Fin 4) (Fin 5) K × Matrix (Fin 4) (Fin 5) K)
       (W : Submodule K (Matrix (Fin 4) (Fin 5) K × Matrix (Fin 4) (Fin 5) K))
       (T : Matrix (Fin 4) (Fin 4) K),
       Module.finrank K W + 5 = 40 ∧ ∀ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ ≠ T) :=
  Proofs.matmul_45_min_avoid_codim_bracket_4_5

/-- Rectangular avoiding codimension bracket `minAvoidCodim(6, 7, K) ∈ [4, 6]` over every field `K`. -/
theorem matmul_67_min_avoid_codim_bracket_4_6 {K : Type*} [Field K] :
    (∀ (z₀ : Matrix (Fin 6) (Fin 7) K × Matrix (Fin 6) (Fin 7) K)
       (W : Submodule K (Matrix (Fin 6) (Fin 7) K × Matrix (Fin 6) (Fin 7) K)),
       81 ≤ Module.finrank K W →
       ∀ T : Matrix (Fin 6) (Fin 6) K, ∃ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ = T) ∧
    (∃ (z₀ : Matrix (Fin 6) (Fin 7) K × Matrix (Fin 6) (Fin 7) K)
       (W : Submodule K (Matrix (Fin 6) (Fin 7) K × Matrix (Fin 6) (Fin 7) K))
       (T : Matrix (Fin 6) (Fin 6) K),
       Module.finrank K W + 6 = 84 ∧ ∀ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ ≠ T) :=
  Proofs.matmul_67_min_avoid_codim_bracket_4_6

/-- Universal finite-field `Q_5` coupled numerical incidence inequalities for a deduplicated family of 5-dimensional totally singular subspaces covering `Q_5⁻¹(0)` under the concentration trigger. -/
theorem hyperbolic_b5_fq_wstar_obstruction {K : Type*} [Field K] [Fintype K]
    (S : Finset (Submodule K ((Fin 5 → K) × (Fin 5 → K))))
    (hdim : ∀ U ∈ S, Module.finrank K U = 5)
    (hQ : ∀ U ∈ S, ∀ w ∈ U, hyperbolicQ K 5 w = 0)
    (hcov : ∀ p : (Fin 5 → K) × (Fin 5 → K), hyperbolicQ K 5 p = 0 → ∃ U ∈ S, p ∈ U)
    (hc2 : 2 ≤ S.card - Fintype.card K ^ 4)
    (htrig : let q := Fintype.card K; let M := S.card; let c := M - q ^ 4
      2 * ((c - 1) ^ 2 * (q ^ 5 - 1) + (c - 1) * (q ^ 4 - 1)) < M * (M - 2) * (q - 1)) :
    let q := Fintype.card K; let M := S.card; let c := M - q ^ 4
    ∃ g' l' l4 : ℕ, g' + l' = M ∧ l4 ≤ l' ∧
      (q - 1) * l' * (l' - 1) ≤ (c - 1) * (l' * (q ^ 2 - 1) + l4 * (q ^ 4 - q ^ 2)) ∧
      (q - 1) * (g' * (g' - 1) + l' * (l' - 1)) + l4 * (l4 - 1) * (q ^ 3 - q) ≤
        c * (c - 1) * (q ^ 5 - 1) :=
  Proofs.hyperbolic_b5_fq_wstar_obstruction S hdim hQ hcov hc2 htrig

/-- All-affine cover lower bound `≥ 268` for `Q_5⁻¹(0)` over `𝔽₄`. -/
theorem hyperbolic_b5_f4_cover_ge_268 {ι : Type*} (I : Finset ι)
    (z : ι → (Fin 5 → F4) × (Fin 5 → F4))
    (W : ι → Submodule F4 ((Fin 5 → F4) × (Fin 5 → F4)))
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ F4 5 (z α + w) = 0)
    (hcov : ∀ p : (Fin 5 → F4) × (Fin 5 → F4),
      hyperbolicQ F4 5 p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    268 ≤ I.card :=
  Proofs.hyperbolic_b5_f4_cover_ge_268 I z W hin hcov

/-- All-affine cover lower bound `≥ 643` for `Q_5⁻¹(0)` over any field of cardinality `5`. -/
theorem hyperbolic_b5_f5_cover_ge_643 {K : Type*} [Field K] [Fintype K]
    (hK5 : Fintype.card K = 5) {ι : Type*} (I : Finset ι)
    (z : ι → (Fin 5 → K) × (Fin 5 → K))
    (W : ι → Submodule K ((Fin 5 → K) × (Fin 5 → K)))
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ K 5 (z α + w) = 0)
    (hcov : ∀ p : (Fin 5 → K) × (Fin 5 → K),
      hyperbolicQ K 5 p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    643 ≤ I.card :=
  Proofs.hyperbolic_b5_f5_cover_ge_643 hK5 I z W hin hcov

/-- All-affine cover lower bound `≥ 6617` for `Q_5⁻¹(0)` over any field of cardinality `9`. -/
theorem hyperbolic_b5_f9_cover_ge_6617 {K : Type*} [Field K] [Fintype K]
    (hK9 : Fintype.card K = 9) {ι : Type*} (I : Finset ι)
    (z : ι → (Fin 5 → K) × (Fin 5 → K))
    (W : ι → Submodule K ((Fin 5 → K) × (Fin 5 → K)))
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ K 5 (z α + w) = 0)
    (hcov : ∀ p : (Fin 5 → K) × (Fin 5 → K),
      hyperbolicQ K 5 p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    6617 ≤ I.card :=
  Proofs.hyperbolic_b5_f9_cover_ge_6617 hK9 I z W hin hcov

/-- All-affine cover lower bound `≥ 28678` for `Q_5⁻¹(0)` over any field of cardinality `13`. -/
theorem hyperbolic_b5_f13_cover_ge_28678 {K : Type*} [Field K] [Fintype K]
    (hK13 : Fintype.card K = 13) {ι : Type*} (I : Finset ι)
    (z : ι → (Fin 5 → K) × (Fin 5 → K))
    (W : ι → Submodule K ((Fin 5 → K) × (Fin 5 → K)))
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ K 5 (z α + w) = 0)
    (hcov : ∀ p : (Fin 5 → K) × (Fin 5 → K),
      hyperbolicQ K 5 p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    28678 ≤ I.card :=
  Proofs.hyperbolic_b5_f13_cover_ge_28678 hK13 I z W hin hcov

/-- Maximal extension of every affine sheet contained in `Q_b⁻¹(0)` over `𝔽₂` to a `b`-dimensional affine sheet contained in `Q_b⁻¹(0)`. -/
theorem hyperbolic_f2_affine_sheet_extends_to_dim_b {b : ℕ}
    (z : (Fin b → ZMod 2) × (Fin b → ZMod 2))
    (W : Submodule (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2)))
    (hQ : ∀ w ∈ W, hyperbolicQ (ZMod 2) b (z + w) = 0) :
    ∃ W' : Submodule (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2)),
      Module.finrank (ZMod 2) W' = b ∧ W ≤ W' ∧ ∀ w ∈ W', hyperbolicQ (ZMod 2) b (z + w) = 0 :=
  Proofs.hyperbolic_f2_affine_sheet_extends_to_dim_b z W hQ

/-- Quadratic and linear Corrádi incidence inequalities over `ℤ` for any bounded-codegree incidence relation `R ⊆ H × I`. -/
theorem corradi_subset_bounds {α β : Type*} [DecidableEq α] [DecidableEq β]
    (H : Finset α) (I : Finset β) (R : α → β → Prop) [∀ a b, Decidable (R a b)]
    (s : ℕ) (hpair : ∀ p ∈ H, ∀ q ∈ H.erase p, (I.filter fun γ => R p γ ∧ R q γ).card ≤ s) :
    let S_H : ℤ := ∑ p ∈ H, ((I.filter fun γ => R p γ).card : ℤ)
    let n : ℤ := I.card; let h : ℤ := H.card
    S_H ^ 2 - n * S_H ≤ (s : ℤ) * n * h * (h - 1) ∧
    2 * (S_H - n) ≤ (s : ℤ) * h * (h - 1) :=
  Proofs.corradi_subset_bounds H I R s hpair

/-- Super-constant all-affine odd-`b` cover lower bound `2^{2k} < 10 (|I| - 2^{2k})³` for `Q_{2k+1}⁻¹(0)` over `𝔽₂` (`k ≥ 2`). -/
theorem ip_f2_odd_affine_cover_cube_lb {k : ℕ} (hk : 2 ≤ k)
    {ι : Type*} (I : Finset ι)
    (z : ι → (Fin (2 * k + 1) → ZMod 2) × (Fin (2 * k + 1) → ZMod 2))
    (W : ι → Submodule (ZMod 2) ((Fin (2 * k + 1) → ZMod 2) × (Fin (2 * k + 1) → ZMod 2)))
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ (ZMod 2) (2 * k + 1) (z α + w) = 0)
    (hcov : ∀ p : (Fin (2 * k + 1) → ZMod 2) × (Fin (2 * k + 1) → ZMod 2),
      hyperbolicQ (ZMod 2) (2 * k + 1) p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    2 ^ (2 * k) < 10 * (I.card - 2 ^ (2 * k)) ^ 3 :=
  Proofs.ip_f2_odd_affine_cover_cube_lb hk I z W hin hcov

/-- All-affine cover lower bound `≥ 68` for `Q_7⁻¹(0)` over `𝔽₂`. -/
theorem ip_f2_b7_affine_cover_ge_68 {ι : Type*} (I : Finset ι)
    (z : ι → (Fin 7 → ZMod 2) × (Fin 7 → ZMod 2))
    (W : ι → Submodule (ZMod 2) ((Fin 7 → ZMod 2) × (Fin 7 → ZMod 2)))
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ (ZMod 2) 7 (z α + w) = 0)
    (hcov : ∀ p : (Fin 7 → ZMod 2) × (Fin 7 → ZMod 2),
      hyperbolicQ (ZMod 2) 7 p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    68 ≤ I.card :=
  Proofs.ip_f2_b7_affine_cover_ge_68 I z W hin hcov

/-- Full 14-bit cube monochromatic affine cover lower bound `≥ 195` for `Q_7` over `𝔽₂`. -/
theorem ip_f2_b7_full_cube_cover_ge_195 {ι : Type*} (I : Finset ι)
    (z : ι → (Fin 7 → ZMod 2) × (Fin 7 → ZMod 2))
    (W : ι → Submodule (ZMod 2) ((Fin 7 → ZMod 2) × (Fin 7 → ZMod 2)))
    (hmono : ∀ α ∈ I, ∃ val : ZMod 2, ∀ w ∈ W α, hyperbolicQ (ZMod 2) 7 (z α + w) = val)
    (hcov : ∀ p : (Fin 7 → ZMod 2) × (Fin 7 → ZMod 2), ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    195 ≤ I.card :=
  Proofs.ip_f2_b7_full_cube_cover_ge_195 I z W hmono hcov

/-- All-affine cover lower bound `≥ 261` for `Q_9⁻¹(0)` over `𝔽₂`. -/
theorem ip_f2_b9_affine_cover_ge_261 {ι : Type*} (I : Finset ι)
    (z : ι → (Fin 9 → ZMod 2) × (Fin 9 → ZMod 2))
    (W : ι → Submodule (ZMod 2) ((Fin 9 → ZMod 2) × (Fin 9 → ZMod 2)))
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ (ZMod 2) 9 (z α + w) = 0)
    (hcov : ∀ p : (Fin 9 → ZMod 2) × (Fin 9 → ZMod 2),
      hyperbolicQ (ZMod 2) 9 p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    261 ≤ I.card :=
  Proofs.ip_f2_b9_affine_cover_ge_261 I z W hin hcov

/-- Full 18-bit cube monochromatic affine cover lower bound `≥ 772` for `Q_9` over `𝔽₂`. -/
theorem ip_f2_b9_full_cube_cover_ge_772 {ι : Type*} (I : Finset ι)
    (z : ι → (Fin 9 → ZMod 2) × (Fin 9 → ZMod 2))
    (W : ι → Submodule (ZMod 2) ((Fin 9 → ZMod 2) × (Fin 9 → ZMod 2)))
    (hmono : ∀ α ∈ I, ∃ val : ZMod 2, ∀ w ∈ W α, hyperbolicQ (ZMod 2) 9 (z α + w) = val)
    (hcov : ∀ p : (Fin 9 → ZMod 2) × (Fin 9 → ZMod 2), ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    772 ≤ I.card :=
  Proofs.ip_f2_b9_full_cube_cover_ge_772 I z W hmono hcov

open Classical in
/-- Multiplicity window for any 19-sheet affine cover of `Q_5⁻¹(0)` over `𝔽₂`: pointwise multiplicity is `≤ 18` unconditionally, and at least one point has multiplicity `≥ 6` when every sheet has dimension `5`. -/
theorem ip_f2_b5_affine19_mult_window {ι : Type*} (I : Finset ι)
    (z : ι → (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2))
    (W : ι → Submodule (ZMod 2) ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)))
    (hcard : I.card = 19)
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ (ZMod 2) 5 (z α + w) = 0)
    (hcov : ∀ p : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2),
      hyperbolicQ (ZMod 2) 5 p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    (∀ p : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2), hyperbolicQ (ZMod 2) 5 p = 0 →
      (I.filter fun α => p ∈ affineSheetSet (z α) (W α)).card ≤ 18) ∧
    ((∀ α ∈ I, Module.finrank (ZMod 2) (W α) = 5) →
      ∃ p : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2), hyperbolicQ (ZMod 2) 5 p = 0 ∧
        6 ≤ (I.filter fun α => p ∈ affineSheetSet (z α) (W α)).card) :=
  Proofs.ip_f2_b5_affine19_mult_window I z W hcard hin hcov

open Classical in
/-- Existence of a 6-sheet genuinely non-linear 3-dimensional affine cover of `Q_3⁻¹(0)` over `𝔽₂` with pointwise multiplicity `≤ 3`. -/
theorem q3_f2_nonlinear_cover_6_wall :
    ∃ (z : Fin 6 → (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2))
      (W : Fin 6 → Submodule (ZMod 2) ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2))),
      (∀ i, Module.finrank (ZMod 2) (W i) = 3) ∧
      (∀ i, ∀ w ∈ W i, hyperbolicQ (ZMod 2) 3 (z i + w) = 0) ∧
      (∀ p : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2), hyperbolicQ (ZMod 2) 3 p = 0 →
        ∃ i, p ∈ affineSheetSet (z i) (W i)) ∧
      (∀ p : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2), hyperbolicQ (ZMod 2) 3 p = 0 →
        (Finset.univ.filter fun i : Fin 6 => p ∈ affineSheetSet (z i) (W i)).card ≤ 3) :=
  Proofs.q3_f2_nonlinear_cover_6_wall

open Classical in
/-- Non-vacuous `t`-block `Q_5` `𝔽₄`-sound `Res(⊕)` first-capture seam-step lower bound `≥ 268 · 257^{t - 1}`, paired with a simultaneous satisfiability witness at `n = 4(5t) + 1`. -/
theorem res_xor_f4_tblock_q5_seam_cover_ge_268 {t : ℕ} (ht : 1 ≤ t) :
    (∀ {n : ℕ} (F : Set (MvPolynomial (Fin n) (ZMod 2))) (Clauses : Set (List (LinLit n)))
      (_hsound : KSoundEncoding F4 F Clauses) (pf : GhostRefutation n Clauses)
      (π : (Fin n → F4) →ₗ[F4] (Fin t → (Fin 5 → F4) × (Fin 5 → F4))),
      (∀ f : Fin t → (Fin 5 → F4) × (Fin 5 → F4),
        (∀ i : Fin t, hyperbolicQ F4 5 (f i) = 0) → ∃ z ∈ variety F4 F, π z = f) →
      (∀ u : Fin pf.lines.length, IsFirstCaptureSeamStep F4 F pf.lines u.1 →
        ∀ z ∈ sheet F4 pf.lines[u.1], ∀ i : Fin t, hyperbolicQ F4 5 (π z i) = 0) →
      268 * 257 ^ (t - 1) ≤ (Finset.univ.filter fun u : Fin pf.lines.length =>
        IsFirstCaptureSeamStep F4 F pf.lines u.1).card) ∧
    (let n := 4 * (t * 5) + 1
     ∃ (F : Set (MvPolynomial (Fin n) (ZMod 2))) (Clauses : Set (List (LinLit n)))
       (_hsound : KSoundEncoding F4 F Clauses) (pf : GhostRefutation n Clauses)
       (π : (Fin n → F4) →ₗ[F4] (Fin t → (Fin 5 → F4) × (Fin 5 → F4))),
       variety (ZMod 2) F = ∅ ∧
       (∀ f : Fin t → (Fin 5 → F4) × (Fin 5 → F4),
         (∀ i : Fin t, hyperbolicQ F4 5 (f i) = 0) → ∃ z ∈ variety F4 F, π z = f) ∧
       (∀ u : Fin pf.lines.length, IsFirstCaptureSeamStep F4 F pf.lines u.1 →
         ∀ z ∈ sheet F4 pf.lines[u.1], ∀ i : Fin t, hyperbolicQ F4 5 (π z i) = 0)) :=
  Proofs.res_xor_f4_tblock_q5_seam_cover_ge_268 ht

open Classical in
/-- General-`(m, b)` (`3 ≤ m < b`) `𝔽₄`-sound `Res(⊕)` rectangular lower bounds: codimension and literal width `≥ b - m + 3` for nonempty-sheet input clauses, `≥ 2^{b - m + 3}` input-clause line indices, and `≥ 4^{b - m + 3}` sheets in any avoiding `𝔽₄`-domain cover. -/
theorem res_xor_f4_rect_matmul_m3_upgraded_width_and_count {m b : ℕ}
    (hm : 3 ≤ m) (hmb : m < b) :
    (∀ (Clauses : Set (List (LinLit (2 * m * b)))),
      KSoundEncoding F4 {rectMatmulUnsatPoly (m := m) (b := b) (by omega)} Clauses →
      ∀ (pf : GhostRefutation (2 * m * b) Clauses),
        (∀ C ∈ Clauses, (sheet F4 C).Nonempty →
          b - m + 3 ≤ 2 * m * b - Module.finrank F4 (clauseDir F4 C) ∧ b - m + 3 ≤ C.length) ∧
        2 ^ (b - m + 3) ≤ (Finset.univ.filter fun u : Fin pf.lines.length =>
          pf.lines[u.1] ∈ Clauses).card) ∧
    (∀ {ι : Type*} (I : Finset ι) (C : ι → List (LinLit (2 * m * b))),
      (∀ α ∈ I, ∃ T : Matrix (Fin m) (Fin m) F4,
        ∀ z ∈ sheet F4 (C α), (vecToMatPairEquiv F4 m b z).1 * (vecToMatPairEquiv F4 m b z).2ᵀ ≠ T) →
      (∀ z : Fin (2 * m * b) → F4, ∃ α ∈ I, z ∈ sheet F4 (C α)) →
      4 ^ (b - m + 3) ≤ I.card) :=
  Proofs.res_xor_f4_rect_matmul_m3_upgraded_width_and_count hm hmb

open Classical in
/-- `m = 3` (`b ≥ 4`) `𝔽₄`-sound `Res(⊕)` lower bounds (`b / 2^b / 4^b`) paired with a codimension-`b` avoiding sheet over `𝔽₄`. -/
theorem res_xor_f4_matmul_m3_exact_threshold {b : ℕ} (hb : 4 ≤ b) :
    (∃ (z₀ : Matrix (Fin 3) (Fin b) F4 × Matrix (Fin 3) (Fin b) F4)
       (W : Submodule F4 (Matrix (Fin 3) (Fin b) F4 × Matrix (Fin 3) (Fin b) F4))
       (T : Matrix (Fin 3) (Fin 3) F4),
       Module.finrank F4 W + b = 6 * b ∧ ∀ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ ≠ T) ∧
    (∀ (Clauses : Set (List (LinLit (2 * 3 * b)))),
      KSoundEncoding F4 {rectMatmulUnsatPoly (m := 3) (b := b) (by omega)} Clauses →
      ∀ (pf : GhostRefutation (2 * 3 * b) Clauses),
        (∀ C ∈ Clauses, (sheet F4 C).Nonempty →
          b ≤ 2 * 3 * b - Module.finrank F4 (clauseDir F4 C) ∧ b ≤ C.length) ∧
        2 ^ b ≤ (Finset.univ.filter fun u : Fin pf.lines.length => pf.lines[u.1] ∈ Clauses).card) ∧
    (∀ {ι : Type*} (I : Finset ι) (C : ι → List (LinLit (2 * 3 * b))),
      (∀ α ∈ I, ∃ T : Matrix (Fin 3) (Fin 3) F4,
        ∀ z ∈ sheet F4 (C α), (vecToMatPairEquiv F4 3 b z).1 * (vecToMatPairEquiv F4 3 b z).2ᵀ ≠ T) →
      (∀ z : Fin (2 * 3 * b) → F4, ∃ α ∈ I, z ∈ sheet F4 (C α)) →
      4 ^ b ≤ I.card) :=
  Proofs.res_xor_f4_matmul_m3_exact_threshold hb

open Classical in
/-- Concrete `(3, 5)` `𝔽₄`-sound `Res(⊕)` lower bounds: nonempty-sheet codimension and width `≥ 5`, Boolean input-clause line indices `≥ 32`, and avoiding `𝔽₄`-domain cover `≥ 1024`. -/
theorem res_xor_f4_matmul_35_exact_lb :
    (∀ (Clauses : Set (List (LinLit 30))),
      KSoundEncoding F4 {rectMatmulUnsatPoly (m := 3) (b := 5) (by omega)} Clauses →
      ∀ (pf : GhostRefutation 30 Clauses),
        (∀ C ∈ Clauses, (sheet F4 C).Nonempty → 5 ≤ 30 - Module.finrank F4 (clauseDir F4 C) ∧ 5 ≤ C.length) ∧
        32 ≤ (Finset.univ.filter fun u : Fin pf.lines.length => pf.lines[u.1] ∈ Clauses).card) ∧
    (∀ {ι : Type*} (I : Finset ι) (C : ι → List (LinLit 30)),
      (∀ α ∈ I, ∃ T : Matrix (Fin 3) (Fin 3) F4,
        ∀ z ∈ sheet F4 (C α), (vecToMatPairEquiv F4 3 5 z).1 * (vecToMatPairEquiv F4 3 5 z).2ᵀ ≠ T) →
      (∀ z : Fin 30 → F4, ∃ α ∈ I, z ∈ sheet F4 (C α)) →
      1024 ≤ I.card) :=
  Proofs.res_xor_f4_matmul_35_exact_lb

open Classical in
/-- Concrete `(4, 5)` `𝔽₄`-sound `Res(⊕)` lower bounds: nonempty-sheet codimension and width `≥ 4`, Boolean input-clause line indices `≥ 16`, and avoiding `𝔽₄`-domain cover `≥ 256`. -/
theorem res_xor_f4_matmul_45_upgraded_lb :
    (∀ (Clauses : Set (List (LinLit 40))),
      KSoundEncoding F4 {rectMatmulUnsatPoly (m := 4) (b := 5) (by omega)} Clauses →
      ∀ (pf : GhostRefutation 40 Clauses),
        (∀ C ∈ Clauses, (sheet F4 C).Nonempty → 4 ≤ 40 - Module.finrank F4 (clauseDir F4 C) ∧ 4 ≤ C.length) ∧
        16 ≤ (Finset.univ.filter fun u : Fin pf.lines.length => pf.lines[u.1] ∈ Clauses).card) ∧
    (∀ {ι : Type*} (I : Finset ι) (C : ι → List (LinLit 40)),
      (∀ α ∈ I, ∃ T : Matrix (Fin 4) (Fin 4) F4,
        ∀ z ∈ sheet F4 (C α), (vecToMatPairEquiv F4 4 5 z).1 * (vecToMatPairEquiv F4 4 5 z).2ᵀ ≠ T) →
      (∀ z : Fin 40 → F4, ∃ α ∈ I, z ∈ sheet F4 (C α)) →
      256 ≤ I.card) :=
  Proofs.res_xor_f4_matmul_45_upgraded_lb

end RectAvoidAndHyperbolicGrowth
