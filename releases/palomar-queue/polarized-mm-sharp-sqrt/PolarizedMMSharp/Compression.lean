module

public import PolarizedMMSharp.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic

/-!
# Exact Pointwise-Sharp Polarized `MM_n` Compression Over Every Field `K`

Sections 1–4 of the standalone `PolarizedMMSharp` formalization:
1. Arbitrary-field linear algebra, dual-free Rank-Nullity split (`polarized_rank_nullity_split`),
   and Strassen's cyclic-Kronecker cube bound (`mmTensorRank_cube_le_rect`).
2. Rectangular row-filtration back-substitution and exact pointwise-sharp 1-D line-projection
   telescoping (`rect_row_filtration_sharp`) over every field `K`.
3. Exact pointwise-sharp square polarized extraction `c = n - ⌊√h⌋`
   (`polarized_sharp_square_extraction`), linear-scale bound (`sub_sqrt_ge_half_gap`), and
   direct arbitrary-field tensor-rank preservation (`polarized_sharp_square_tensor_rank_lb_any_field`).
4. Exact matching `D × D` block obstruction (`polarized_sharp_square_obstruction`) and exact
   `h = n²` polarized annihilation threshold (`polarized_annihilation_threshold_exact_any_field`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PolarizedMMSharp.Proofs

open scoped BigOperators Matrix
open Module Submodule

/-! ## Section 1: Arbitrary-Field Linear Algebra, Rank-Nullity Split, & Polymorphic `MM` Tensor Rank -/

section ArbitraryFieldInfra

/-- Row-major flattening index equivalence `Fin p × Fin q ≃ Fin (p * q)`. -/
def matRectIdxEquiv (p q : ℕ) : Fin p × Fin q ≃ Fin (p * q) := finProdFinEquiv
def matRectIdx {p q : ℕ} (i : Fin p) (j : Fin q) : Fin (p * q) := matRectIdxEquiv p q (i, j)
def matIdx {n : ℕ} (i j : Fin n) : Fin (n * n) := matRectIdx i j

lemma matRectIdx_val {p q : ℕ} (i : Fin p) (j : Fin q) : (matRectIdx i j).1 = i.1 * q + j.1 := by
  simp [matRectIdx, matRectIdxEquiv, finProdFinEquiv]; ring

/-- Linear equivalence flattening `Matrix (Fin p) (Fin q) K` to `Fin (p * q) → K` over any field `K`. -/
def matRectFlattenEquivK (K : Type*) [Field K] (p q : ℕ) :
    Matrix (Fin p) (Fin q) K ≃ₗ[K] (Fin (p * q) → K) where
  toFun A idx := let ij := (matRectIdxEquiv p q).symm idx; A ij.1 ij.2
  invFun v i j := v (matRectIdx i j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv A := by ext i j; simp [matRectIdx]
  right_inv v := by funext idx; simp [matRectIdx]

lemma matRectFlattenEquivK_apply {K : Type*} [Field K] {p q : ℕ}
    (A : Matrix (Fin p) (Fin q) K) (i : Fin p) (j : Fin q) :
    matRectFlattenEquivK K p q A (matRectIdx i j) = A i j := by
  change A ((matRectIdxEquiv p q).symm (matRectIdxEquiv p q (i, j))).1
      ((matRectIdxEquiv p q).symm (matRectIdxEquiv p q (i, j))).2 = A i j
  simp

lemma matRectFlattenEquivK_symm_apply {K : Type*} [Field K] {p q : ℕ}
    (v : Fin (p * q) → K) (i : Fin p) (j : Fin q) :
    (matRectFlattenEquivK K p q).symm v i j = v (matRectIdx i j) := rfl

lemma finrank_matrix_fin (K : Type*) [Field K] (p q : ℕ) :
    finrank K (Matrix (Fin p) (Fin q) K) = p * q := by
  rw [(matRectFlattenEquivK K p q).finrank_eq, Module.finrank_fin_fun]

/-- Dot-product orthogonal complement of `W ≤ (Fin d → K)` over any field `K`. -/
def vecPerpK {K : Type*} [Field K] {d : ℕ} (W : Submodule K (Fin d → K)) :
    Submodule K (Fin d → K) where
  carrier := { v | ∀ w ∈ W, dotProduct v w = 0 }
  zero_mem' _ _ := by simp
  add_mem' h1 h2 w hw := by rw [add_dotProduct, h1 w hw, h2 w hw, add_zero]
  smul_mem' c _ h w hw := by rw [smul_dotProduct, h w hw, smul_zero]

/-- Standard dot-product isomorphism `(Fin d → K) ≃ₗ[K] Dual K (Fin d → K)`. -/
def vecDotToDualK (K : Type*) [Field K] (d : ℕ) :
    (Fin d → K) ≃ₗ[K] Module.Dual K (Fin d → K) where
  toFun v :=
    { toFun := fun w => dotProduct v w
      map_add' := fun w₁ w₂ => dotProduct_add v w₁ w₂
      map_smul' := fun c w => by simp [dotProduct_smul] }
  invFun φ i := φ (Pi.single i 1)
  map_add' v₁ v₂ := by apply LinearMap.ext; intro w; exact add_dotProduct v₁ v₂ w
  map_smul' c v := by apply LinearMap.ext; intro w; simp [smul_dotProduct]
  left_inv v := by ext i; simp [dotProduct_single]
  right_inv φ := by
    apply LinearMap.ext; intro w
    have hw : w = ∑ i : Fin d, w i • Pi.single i (1 : K) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hw, map_sum]
    simp [dotProduct, map_smul, mul_comm]

lemma vecDotToDualK_apply {K : Type*} [Field K] {d : ℕ} (v w : Fin d → K) :
    vecDotToDualK K d v w = dotProduct v w := rfl

lemma finrank_vecPerpK_add {K : Type*} [Field K] {d : ℕ} (W : Submodule K (Fin d → K)) :
    finrank K (vecPerpK W) + finrank K W = d := by
  let rest : (Fin d → K) →ₗ[K] (W →ₗ[K] K) :=
    { toFun := fun v => (vecDotToDualK K d v).comp W.subtype
      map_add' := fun _ _ => by ext w; simp
      map_smul' := fun _ _ => by ext w; simp }
  have hker : LinearMap.ker rest = vecPerpK W := by
    ext v
    change rest v = 0 ↔ ∀ w ∈ W, dotProduct v w = 0
    constructor
    · intro h w hw; simpa [rest, vecDotToDualK_apply] using LinearMap.congr_fun h ⟨w, hw⟩
    · intro h; ext ⟨w, hw⟩; simpa [rest, vecDotToDualK_apply] using h w hw
  have hsurj : Function.Surjective rest := by
    intro φ
    obtain ⟨ret, hret⟩ := LinearMap.exists_leftInverse_of_injective W.subtype (Submodule.ker_subtype W)
    refine ⟨(vecDotToDualK K d).symm (φ.comp ret), ?_⟩
    ext ⟨w, hw⟩
    change (vecDotToDualK K d ((vecDotToDualK K d).symm (φ.comp ret))) w = φ ⟨w, hw⟩
    rw [(vecDotToDualK K d).apply_symm_apply]
    change φ (ret w) = φ ⟨w, hw⟩
    have hretw : ret w = ⟨w, hw⟩ := LinearMap.congr_fun hret ⟨w, hw⟩
    rw [hretw]
  have hrn := LinearMap.finrank_range_add_finrank_ker rest
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker, Module.finrank_linearMap,
    Module.finrank_self, mul_one, Module.finrank_fin_fun] at hrn
  omega

/-- Every proper subspace `U < (Fin k → K)` has a nonzero orthogonal vector `c` (`∀ y ∈ U, y ⬝ᵥ c = 0`). -/
lemma exists_ne_zero_mem_vecPerpK_of_ne_top {K : Type*} [Field K] {k : ℕ}
    {U : Submodule K (Fin k → K)} (hU : U ≠ ⊤) :
    ∃ c : Fin k → K, c ≠ 0 ∧ ∀ y ∈ U, dotProduct y c = 0 := by
  have hne_bot : vecPerpK U ≠ ⊥ := by
    intro hbot
    have h1 := finrank_vecPerpK_add U
    rw [hbot, finrank_bot, zero_add] at h1
    exact hU (Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact h1))
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  exact ⟨c, hc_ne, fun y hy => by rw [dotProduct_comm]; exact hc_mem y hy⟩

/-- **Dual-Free Rank-Nullity Split Over Every Field `K`:**
Splits any subspace `V ≤ Mat_n(K) × Mat_n(K)` via `π₂|_V` into
`V_A = {A | (A, 0) ∈ V}`, `V_B = {B | ∃ A, (A, B) ∈ V}`, and a linear section
`Λ : Mat_n(K) →ₗ[K] Mat_n(K)` satisfying `finrank V_A + finrank V_B = finrank V`,
`∀ A ∈ V_A, (A, 0) ∈ V`, and `∀ B ∈ V_B, (Λ B, B) ∈ V`! -/
theorem polarized_rank_nullity_split {K : Type*} [Field K] {n : ℕ}
    (V : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K)) :
    ∃ (V_A V_B : Submodule K (Matrix (Fin n) (Fin n) K))
      (Λ : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K),
      finrank K V_A + finrank K V_B = finrank K V ∧
      (∀ A ∈ V_A, (A, (0 : Matrix (Fin n) (Fin n) K)) ∈ V) ∧
      (∀ B ∈ V_B, (Λ B, B) ∈ V) := by
  let φ₂ : V →ₗ[K] Matrix (Fin n) (Fin n) K :=
    (LinearMap.snd K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K)).comp V.subtype
  let V_B : Submodule K (Matrix (Fin n) (Fin n) K) := LinearMap.range φ₂
  let V_A : Submodule K (Matrix (Fin n) (Fin n) K) :=
    V.comap (LinearMap.inl K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K))
  -- `V_A ≃ₗ[K] ker φ₂`
  let eKer : V_A ≃ₗ[K] LinearMap.ker φ₂ :=
    { toFun := fun A => ⟨⟨(A.1, 0), A.2⟩, rfl⟩
      invFun := fun x => ⟨x.1.1.1, by
        change (x.1.1.1, (0 : Matrix (Fin n) (Fin n) K)) ∈ V
        have h0 : x.1.1.2 = 0 := x.2
        have hx : (x.1.1.1, x.1.1.2) ∈ V := x.1.2
        rwa [h0] at hx⟩
      map_add' := fun _ _ => Subtype.ext (Subtype.ext (Prod.ext rfl (add_zero _).symm))
      map_smul' := fun c _ => Subtype.ext (Subtype.ext (Prod.ext rfl (smul_zero c).symm))
      left_inv := fun _ => rfl
      right_inv := fun x => by
        apply Subtype.ext; apply Subtype.ext; apply Prod.ext
        · rfl
        · exact x.2.symm }
  have hsum : finrank K V_A + finrank K V_B = finrank K V := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ₂
    rw [← eKer.finrank_eq] at hrn
    change finrank K V_B + finrank K V_A = finrank K V at hrn
    omega
  -- Linear section `secB : V_B →ₗ[K] V` of `φ₂.rangeRestrict`
  have hφ₂_surj : Function.Surjective φ₂.rangeRestrict := fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩
  obtain ⟨secB, hsecB⟩ := LinearMap.exists_rightInverse_of_surjective φ₂.rangeRestrict
    (LinearMap.range_eq_top.mpr hφ₂_surj)
  let Λsub : V_B →ₗ[K] Matrix (Fin n) (Fin n) K :=
    (LinearMap.fst K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K)).comp
      (V.subtype.comp secB)
  -- Extend `Λsub` from `V_B` to all of `Matrix (Fin n) (Fin n) K` via a complement
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl V_B
  let Λ : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    Λsub.comp (Submodule.projectionOnto V_B C hC)
  refine ⟨V_A, V_B, Λ, hsum, fun A hA => hA, fun B hB => ?_⟩
  have hproj : Submodule.projectionOnto V_B C hC B = ⟨B, hB⟩ :=
    Submodule.projectionOnto_apply_left hC ⟨B, hB⟩
  have hΛB : Λ B = (secB ⟨B, hB⟩).1.1 := by
    change Λsub (Submodule.projectionOnto V_B C hC B) = (secB ⟨B, hB⟩).1.1
    rw [hproj]; rfl
  have hsec_snd : (secB ⟨B, hB⟩).1.2 = B := by
    have h := LinearMap.congr_fun hsecB ⟨B, hB⟩
    exact congrArg Subtype.val h
  have hmem : ((secB ⟨B, hB⟩).1.1, (secB ⟨B, hB⟩).1.2) ∈ V := (secB ⟨B, hB⟩).2
  rwa [← hΛB, hsec_snd] at hmem

noncomputable abbrev f2MMRectTensorRank (p k q : ℕ) : ℕ := mmRectTensorRank (ZMod 2) p k q

open Classical in
noncomputable def mmRectTensorRank_decomp (K : Type*) [Field K] (p k q : ℕ) :
    MMRectBilinearDecomp K p k q (mmRectTensorRank K p k q) :=
  Classical.choice (Nat.find_spec (⟨p * k * q, ⟨mmRectBilinearDecomp_schoolbook K p k q⟩⟩ :
    ∃ R, Nonempty (MMRectBilinearDecomp K p k q R)))

open Classical in
lemma mmRectTensorRank_le_of_decomp {K : Type*} [Field K] {p k q R : ℕ}
    (D : MMRectBilinearDecomp K p k q R) :
    mmRectTensorRank K p k q ≤ R :=
  Nat.find_min' (⟨p * k * q, ⟨mmRectBilinearDecomp_schoolbook K p k q⟩⟩ :
    ∃ R, Nonempty (MMRectBilinearDecomp K p k q R)) ⟨D⟩

lemma mmRectTensorRank_cyclic (K : Type*) [Field K] (p k q : ℕ) :
    mmRectTensorRank K p k q = mmRectTensorRank K k q p := by
  have hcyc : ∀ a b c : ℕ, mmRectTensorRank K b c a ≤ mmRectTensorRank K a b c := fun a b c => by
    let D := mmRectTensorRank_decomp K a b c
    exact mmRectTensorRank_le_of_decomp
      { U := fun t i j => D.V t i j
        V := fun t j l => D.W t l j
        W := fun t i l => D.U t l i
        spec := fun i l x y z w => by
          have heq : (∑ t : Fin (mmRectTensorRank K a b c),
              D.V t x y * D.W t w z * D.U t l i) =
              ∑ t : Fin (mmRectTensorRank K a b c),
              D.U t l i * D.V t x y * D.W t w z := by
            refine Finset.sum_congr rfl fun t _ => by ring
          rw [heq, D.spec]
          by_cases h1 : i = x ∧ y = z ∧ w = l
          · rcases h1 with ⟨rfl, rfl, rfl⟩; simp
          · have h2 : ¬ (w = l ∧ i = x ∧ y = z) := fun ⟨a1, a2, a3⟩ => h1 ⟨a2, a3, a1⟩
            simp [h1, h2] }
  exact le_antisymm (le_trans (hcyc q p k) (hcyc k q p)) (hcyc p k q)

lemma mmRectTensorRank_kron_le (K : Type*) [Field K] (p₁ k₁ q₁ p₂ k₂ q₂ : ℕ) :
    mmRectTensorRank K (p₁ * p₂) (k₁ * k₂) (q₁ * q₂) ≤
      mmRectTensorRank K p₁ k₁ q₁ * mmRectTensorRank K p₂ k₂ q₂ := by
  let D₁ := mmRectTensorRank_decomp K p₁ k₁ q₁
  let D₂ := mmRectTensorRank_decomp K p₂ k₂ q₂
  let R₁ := mmRectTensorRank K p₁ k₁ q₁
  let R₂ := mmRectTensorRank K p₂ k₂ q₂
  let eR : Fin (R₁ * R₂) ≃ Fin R₁ × Fin R₂ := finProdFinEquiv.symm
  let eP : Fin (p₁ * p₂) ≃ Fin p₁ × Fin p₂ := finProdFinEquiv.symm
  let eK : Fin (k₁ * k₂) ≃ Fin k₁ × Fin k₂ := finProdFinEquiv.symm
  let eQ : Fin (q₁ * q₂) ≃ Fin q₁ × Fin q₂ := finProdFinEquiv.symm
  exact mmRectTensorRank_le_of_decomp
    { U := fun t a b => D₁.U (eR t).1 (eP a).1 (eK b).1 * D₂.U (eR t).2 (eP a).2 (eK b).2
      V := fun t c d => D₁.V (eR t).1 (eK c).1 (eQ d).1 * D₂.V (eR t).2 (eK c).2 (eQ d).2
      W := fun t i j => D₁.W (eR t).1 (eP i).1 (eQ j).1 * D₂.W (eR t).2 (eP i).2 (eQ j).2
      spec := fun i j a b c d => by
        rw [← Equiv.sum_comp eR.symm, Fintype.sum_prod_type]
        have hfac : (∑ t₁ : Fin R₁, ∑ t₂ : Fin R₂,
            (D₁.U t₁ (eP a).1 (eK b).1 * D₂.U t₂ (eP a).2 (eK b).2) *
            (D₁.V t₁ (eK c).1 (eQ d).1 * D₂.V t₂ (eK c).2 (eQ d).2) *
            (D₁.W t₁ (eP i).1 (eQ j).1 * D₂.W t₂ (eP i).2 (eQ j).2)) =
            (∑ t₁ : Fin R₁, D₁.U t₁ (eP a).1 (eK b).1 * D₁.V t₁ (eK c).1 (eQ d).1 * D₁.W t₁ (eP i).1 (eQ j).1) *
            (∑ t₂ : Fin R₂, D₂.U t₂ (eP a).2 (eK b).2 * D₂.V t₂ (eK c).2 (eQ d).2 * D₂.W t₂ (eP i).2 (eQ j).2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun t₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t₂ _ => by ring
        simp only [Equiv.apply_symm_apply]
        rw [hfac, D₁.spec, D₂.spec]
        by_cases h : i = a ∧ b = c ∧ d = j
        · rcases h with ⟨rfl, rfl, rfl⟩; simp
        · have hnot : ¬ ((eP i).1 = (eP a).1 ∧ (eK b).1 = (eK c).1 ∧ (eQ d).1 = (eQ j).1) ∨
              ¬ ((eP i).2 = (eP a).2 ∧ (eK b).2 = (eK c).2 ∧ (eQ d).2 = (eQ j).2) := by
            by_contra hboth; push Not at hboth; apply h
            exact ⟨eP.injective (Prod.ext hboth.1.1 hboth.2.1),
              eK.injective (Prod.ext hboth.1.2.1 hboth.2.2.1),
              eQ.injective (Prod.ext hboth.1.2.2 hboth.2.2.2)⟩
          rcases hnot with h1 | h2
          · simp [h, h1]
          · simp [h, h2] }

/-- Exact Strassen cyclic-Kronecker cube bound over EVERY field `K`:
`R_K(MM_{p * k * q}) ≤ (R_K(MM_{p, k, q}))^3`. -/
theorem mmTensorRank_cube_le_rect (K : Type*) [Field K] (p k q : ℕ) :
    mmTensorRank K (p * k * q) ≤ (mmRectTensorRank K p k q) ^ 3 := by
  have h1 := mmRectTensorRank_kron_le K p k q k q p
  have h2 := mmRectTensorRank_kron_le K (p * k) (k * q) (q * p) q p k
  have hc1 : mmRectTensorRank K k q p = mmRectTensorRank K p k q :=
    (mmRectTensorRank_cyclic K p k q).symm
  have hc2 : mmRectTensorRank K q p k = mmRectTensorRank K p k q :=
    mmRectTensorRank_cyclic K q p k
  have hdim1 : k * q * p = p * k * q := by ring
  have hdim2 : q * p * k = p * k * q := by ring
  have hle : mmRectTensorRank K (p * k * q) (k * q * p) (q * p * k) ≤
      (mmRectTensorRank K p k q) ^ 3 := by
    calc mmRectTensorRank K (p * k * q) (k * q * p) (q * p * k)
        ≤ mmRectTensorRank K (p * k) (k * q) (q * p) * mmRectTensorRank K q p k := h2
      _ ≤ (mmRectTensorRank K p k q * mmRectTensorRank K k q p) * mmRectTensorRank K q p k :=
          Nat.mul_le_mul_right _ h1
      _ = (mmRectTensorRank K p k q) ^ 3 := by rw [hc1, hc2]; ring
  rwa [hdim1, hdim2] at hle

end ArbitraryFieldInfra

/-! ## Section 2: Rectangular Row-Filtration Back-Substitution Over EVERY Field `K` -/

section RectRowFiltration

/-- Row-filtration submodules `F r = {A ∈ W | ∀ i < r, A i = 0}` for `W ≤ Mat_{n × d}(K)`. -/
def rowFiltSub {K : Type*} [Field K] {n d : ℕ}
    (W : Submodule K (Matrix (Fin n) (Fin d) K)) (r : ℕ) :
    Submodule K (Matrix (Fin n) (Fin d) K) where
  carrier := { A | A ∈ W ∧ ∀ i : Fin n, i.1 < r → A i = 0 }
  zero_mem' := ⟨W.zero_mem, fun _ _ => rfl⟩
  add_mem' h1 h2 := ⟨W.add_mem h1.1 h2.1, fun i hi => by
    funext j; simp [Matrix.add_apply, h1.2 i hi, h2.2 i hi]⟩
  smul_mem' c _ h := ⟨W.smul_mem c h.1, fun i hi => by
    funext j; simp [Matrix.smul_apply, h.2 i hi]⟩

/-- Pivot row-evaluation map `F i →ₗ[K] (Fin d → K)` taking `A ↦ A i`. -/
def rowFiltRowMap {K : Type*} [Field K] {n d : ℕ}
    (W : Submodule K (Matrix (Fin n) (Fin d) K)) (i : Fin n) :
    rowFiltSub W i.1 →ₗ[K] (Fin d → K) where
  toFun A := A.1 i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Pivot row space `S i = range (rowFiltRowMap W i) ≤ (Fin d → K)`. -/
def rowFiltPivotSpace {K : Type*} [Field K] {n d : ℕ}
    (W : Submodule K (Matrix (Fin n) (Fin d) K)) (i : Fin n) :
    Submodule K (Fin d → K) :=
  LinearMap.range (rowFiltRowMap W i)

/-- Column-projection evaluation map `v ↦ vᵀ T` restricted to `S i →ₗ[K] (Fin k → K)`. -/
def rowFiltEvalT {K : Type*} [Field K] {n d k : ℕ}
    (W : Submodule K (Matrix (Fin n) (Fin d) K))
    (T : Matrix (Fin d) (Fin k) K) (i : Fin n) :
    rowFiltPivotSpace W i →ₗ[K] (Fin k → K) where
  toFun v r := dotProduct v.1 (fun j => T j r)
  map_add' _ _ := by funext r; exact add_dotProduct _ _ _
  map_smul' c v := by
    funext r
    change dotProduct (c • v.1) (fun j => T j r) = c * dotProduct v.1 (fun j => T j r)
    rw [smul_dotProduct, smul_eq_mul]

/-- Exact sum of pivot row-space dimensions equals `finrank K W`. -/
lemma sum_finrank_rowFiltPivotSpace {K : Type*} [Field K] {n d : ℕ}
    (W : Submodule K (Matrix (Fin n) (Fin d) K)) :
    ∑ i : Fin n, finrank K (rowFiltPivotSpace W i) = finrank K W := by
  have hF_step : ∀ r : ℕ, (hr : r < n) →
      finrank K (rowFiltPivotSpace W ⟨r, hr⟩) + finrank K (rowFiltSub W (r + 1)) =
        finrank K (rowFiltSub W r) := by
    intro r hr
    let i : Fin n := ⟨r, hr⟩
    let eKer : LinearMap.ker (rowFiltRowMap W i) ≃ₗ[K] rowFiltSub W (r + 1) :=
      { toFun := fun A => ⟨A.1.1, A.1.2.1, fun j hj => by
          by_cases hlt : j.1 < r
          · exact A.1.2.2 j hlt
          · have hji : j = i := Fin.ext (by change j.1 = r; omega)
            subst hji; exact A.2⟩
        invFun := fun A => ⟨⟨A.1, A.2.1, fun j hj => A.2.2 j (Nat.lt_succ_of_lt hj)⟩,
          A.2.2 i (show i.1 < r + 1 by change r < r + 1; omega)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hrn := LinearMap.finrank_range_add_finrank_ker (rowFiltRowMap W i)
    rwa [eKer.finrank_eq] at hrn
  have hF0 : finrank K (rowFiltSub W 0) = finrank K W := by
    have heq : rowFiltSub W 0 = W := by
      ext A
      change (A ∈ W ∧ ∀ i : Fin n, i.1 < 0 → A i = 0) ↔ A ∈ W
      exact ⟨fun h => h.1, fun h => ⟨h, fun _ hi => by omega⟩⟩
    rw [heq]
  have hFn : finrank K (rowFiltSub W n) = 0 := by
    have heq : rowFiltSub W n = ⊥ := by
      ext A
      change (A ∈ W ∧ ∀ i : Fin n, i.1 < n → A i = 0) ↔ A = 0
      constructor
      · intro h; ext i j; exact congrFun (h.2 i i.isLt) j
      · intro h; subst h; exact ⟨W.zero_mem, fun _ _ => rfl⟩
    rw [heq, finrank_bot]
  have htel : ∀ r : ℕ, r ≤ n →
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < r), finrank K (rowFiltPivotSpace W i)) +
        finrank K (rowFiltSub W r) = finrank K W := by
    intro r
    induction r with
    | zero => intro _; simp [hF0]
    | succ r ih =>
        intro hr
        have hfilt : Finset.univ.filter (fun i : Fin n => i.1 < r + 1) =
            insert ⟨r, by omega⟩ (Finset.univ.filter (fun i : Fin n => i.1 < r)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro h; by_cases hlt : i.1 < r
            · exact Or.inr hlt
            · exact Or.inl (Fin.ext (by change i.1 = r; omega))
          · rintro (rfl | hlt)
            · change r < r + 1; omega
            · omega
        have hnot : (⟨r, by omega⟩ : Fin n) ∉ Finset.univ.filter (fun i : Fin n => i.1 < r) := by
          simp
        rw [hfilt, Finset.sum_insert hnot]
        have h1 := ih (by omega)
        have h2 := hF_step r (by omega)
        omega
  have h := htel n (le_refl n)
  have hall : Finset.univ.filter (fun i : Fin n => i.1 < n) = Finset.univ := by ext i; simp
  rw [hall, hFn, add_zero] at h
  exact h

/-- Markov counting bound on pivot rows with dimension `≥ k + 1`. -/
lemma card_rowFiltPivotSpace_ge {K : Type*} [Field K] {n d k m : ℕ}
    (hd_pos : 0 < d)
    (W : Submodule K (Matrix (Fin n) (Fin d) K))
    (hdim : n * k + m * d ≤ finrank K W) :
    m ≤ (Finset.univ.filter fun i : Fin n => k + 1 ≤ finrank K (rowFiltPivotSpace W i)).card := by
  classical
  let I₀ : Finset (Fin n) :=
    Finset.univ.filter fun i : Fin n => k + 1 ≤ finrank K (rowFiltPivotSpace W i)
  have hS_le : ∀ i : Fin n, finrank K (rowFiltPivotSpace W i) ≤ d := fun i => by
    have h := Submodule.finrank_le (rowFiltPivotSpace W i)
    rwa [Module.finrank_fin_fun] at h
  have hsum_ub : ∑ i : Fin n, finrank K (rowFiltPivotSpace W i) ≤ I₀.card * d + n * k := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun i : Fin n => k + 1 ≤ finrank K (rowFiltPivotSpace W i))]
    have h1 : ∑ i ∈ I₀, finrank K (rowFiltPivotSpace W i) ≤ I₀.card * d := by
      calc ∑ i ∈ I₀, finrank K (rowFiltPivotSpace W i)
          ≤ ∑ _i ∈ I₀, d := Finset.sum_le_sum fun i _ => hS_le i
        _ = I₀.card * d := by simp
    have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ k + 1 ≤ finrank K (rowFiltPivotSpace W i)),
        finrank K (rowFiltPivotSpace W i) ≤ n * k := by
      calc _ ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin n => ¬ k + 1 ≤ finrank K (rowFiltPivotSpace W i)), k :=
            Finset.sum_le_sum fun i hi => by have := (Finset.mem_filter.mp hi).2; omega
        _ = (Finset.univ.filter (fun i : Fin n => ¬ k + 1 ≤ finrank K (rowFiltPivotSpace W i))).card * k := by simp
        _ ≤ n * k := Nat.mul_le_mul_right k (by
            simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _)
    exact Nat.add_le_add h1 h2
  rw [sum_finrank_rowFiltPivotSpace] at hsum_ub
  have hmul : m * d ≤ I₀.card * d := by omega
  exact Nat.le_of_mul_le_mul_right hmul hd_pos

/-- **Universal Linear Back-Substitution Step (Over Every Field `K`, Any Characteristic!):**
Given ANY column-projection matrix `T : Mat_{d × k}(K)` with at least `p` surjective pivot rows,
constructs a row-selector matrix `P : Mat_{p × n}(K)` and linear embedding
`Φ : Mat_{p × k}(K) →ₗ[K] Mat_{n × d}(K)` into `W` with **`P * Φ X * T = X` identically**! -/
lemma row_filtration_backsub_of_good_T {K : Type*} [Field K] {n d k p : ℕ}
    (W : Submodule K (Matrix (Fin n) (Fin d) K))
    (T : Matrix (Fin d) (Fin k) K)
    (goodSet : Finset (Fin n))
    (hgood : ∀ i ∈ goodSet, Function.Surjective (rowFiltEvalT W T i))
    (hcard : p ≤ goodSet.card) :
    ∃ (P : Matrix (Fin p) (Fin n) K)
      (Φ : Matrix (Fin p) (Fin k) K →ₗ[K] Matrix (Fin n) (Fin d) K),
      (∀ X, Φ X ∈ W) ∧
      (∀ X, P * Φ X * T = X) := by
  classical
  let emb : Fin goodSet.card ↪o Fin n := goodSet.orderEmbOfFin rfl
  let idx : Fin p → Fin n := fun a => emb ⟨a.1, lt_of_lt_of_le a.isLt hcard⟩
  have hidx_mono : ∀ {a₁ a₂ : Fin p}, a₁.1 < a₂.1 → (idx a₁).1 < (idx a₂).1 := fun h =>
    emb.strictMono (by exact h)
  have hidx_good : ∀ a : Fin p, Function.Surjective (rowFiltEvalT W T (idx a)) := fun a =>
    hgood (idx a) (goodSet.orderEmbOfFin_mem rfl ⟨a.1, lt_of_lt_of_le a.isLt hcard⟩)
  let Pmat : Matrix (Fin p) (Fin n) K := Matrix.of fun a j => if j = idx a then 1 else 0
  let ψ : ∀ a : Fin p, rowFiltSub W (idx a).1 →ₗ[K] (Fin k → K) := fun a =>
    { toFun := fun A r => dotProduct (A.1 (idx a)) (fun j => T j r)
      map_add' := fun _ _ => by funext r; exact add_dotProduct _ _ _
      map_smul' := fun c A => by
        funext r
        change dotProduct (c • A.1 (idx a)) (fun j => T j r) =
          c * dotProduct (A.1 (idx a)) (fun j => T j r)
        rw [smul_dotProduct, smul_eq_mul] }
  have hψ_surj : ∀ a : Fin p, Function.Surjective (ψ a) := by
    intro a y
    obtain ⟨⟨v, hv⟩, hvy⟩ := hidx_good a y
    rcases hv with ⟨A, rfl⟩
    exact ⟨A, hvy⟩
  have hex_sec : ∀ a : Fin p, ∃ sec : (Fin k → K) →ₗ[K] rowFiltSub W (idx a).1,
      ∀ y, ψ a (sec y) = y := fun a => by
    obtain ⟨sec, hsec⟩ := LinearMap.exists_rightInverse_of_surjective (ψ a)
      (LinearMap.range_eq_top.mpr (hψ_surj a))
    exact ⟨sec, fun y => LinearMap.congr_fun hsec y⟩
  choose sec hsec using hex_sec
  -- Inductive linear back-substitution over arbitrary field `K` (using subtraction!)
  have hex_build : ∀ (r : ℕ), r ≤ p →
      ∃ build : Matrix (Fin p) (Fin k) K →ₗ[K] W,
        ∀ (X : Matrix (Fin p) (Fin k) K) (a : Fin p), a.1 < r → ∀ j : Fin k,
          dotProduct ((build X).1 (idx a)) (fun c => T c j) = X a j := by
    intro r
    induction r with
    | zero => exact fun _ => ⟨0, fun _ _ ha => by omega⟩
    | succ r ih =>
        intro hr
        obtain ⟨prev, hprev⟩ := ih (by omega)
        let a_cur : Fin p := ⟨r, by omega⟩
        let resid : Matrix (Fin p) (Fin k) K →ₗ[K] (Fin k → K) :=
          { toFun := fun X j => X a_cur j - dotProduct ((prev X).1 (idx a_cur)) (fun c => T c j)
            map_add' := fun X₁ X₂ => by
              funext j
              have hrow : (prev (X₁ + X₂)).1 (idx a_cur) =
                  (prev X₁).1 (idx a_cur) + (prev X₂).1 (idx a_cur) := by
                rw [map_add]; rfl
              change (X₁ a_cur j + X₂ a_cur j) -
                  dotProduct ((prev (X₁ + X₂)).1 (idx a_cur)) (fun c => T c j) =
                (X₁ a_cur j - dotProduct ((prev X₁).1 (idx a_cur)) (fun c => T c j)) +
                (X₂ a_cur j - dotProduct ((prev X₂).1 (idx a_cur)) (fun c => T c j))
              rw [hrow, add_dotProduct]; ring
            map_smul' := fun s X => by
              funext j
              have hrow : (prev (s • X)).1 (idx a_cur) = s • (prev X).1 (idx a_cur) := by
                rw [map_smul]; rfl
              change s * X a_cur j - dotProduct ((prev (s • X)).1 (idx a_cur)) (fun c => T c j) =
                s * (X a_cur j - dotProduct ((prev X).1 (idx a_cur)) (fun c => T c j))
              rw [hrow, smul_dotProduct, smul_eq_mul]; ring }
        let liftF : rowFiltSub W (idx a_cur).1 →ₗ[K] W :=
          { toFun := fun A => ⟨A.1, A.2.1⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        refine ⟨prev + liftF.comp ((sec a_cur).comp resid), fun X a ha j => ?_⟩
        set stepA : rowFiltSub W (idx a_cur).1 := sec a_cur (resid X)
        have hrow_add : ((prev + liftF.comp ((sec a_cur).comp resid)) X).1 (idx a) =
            (prev X).1 (idx a) + stepA.1 (idx a) := rfl
        rw [hrow_add, add_dotProduct]
        by_cases hlt : a.1 < r
        · have hzero : stepA.1 (idx a) = 0 := stepA.2.2 (idx a) (hidx_mono hlt)
          rw [hzero, zero_dotProduct, add_zero]
          exact hprev X a hlt j
        · have ha_eq : a = a_cur := Fin.ext (by change a.1 = r; omega)
          subst ha_eq
          have hhit : dotProduct (stepA.1 (idx a_cur)) (fun c => T c j) = resid X j :=
            congrFun (hsec a_cur (resid X)) j
          rw [hhit]
          change dotProduct ((prev X).1 (idx a_cur)) (fun c => T c j) +
            (X a_cur j - dotProduct ((prev X).1 (idx a_cur)) (fun c => T c j)) = X a_cur j
          ring
  obtain ⟨buildP, hbuildP⟩ := hex_build p (le_refl p)
  let Φ : Matrix (Fin p) (Fin k) K →ₗ[K] Matrix (Fin n) (Fin d) K := W.subtype.comp buildP
  refine ⟨Pmat, Φ, fun X => (buildP X).2, fun X => ?_⟩
  ext a j
  rw [Matrix.mul_apply]
  have hPA : ∀ c : Fin d, (Pmat * Φ X) a c = (Φ X) (idx a) c := fun c => by
    rw [Matrix.mul_apply, Finset.sum_eq_single (idx a)]
    · simp [Pmat]
    · intro r _ hne; simp [Pmat, hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [hPA]
  exact hbuildP X a a.isLt j

/-- **Rectangular Row-Filtration Back-Substitution Over Every Finite Field `K` (`Fintype K`):**
For any `W ≤ Mat_{n × d}(K)` (`0 < d`) and any `k, p` with `n * k + 2 * p * d ≤ finrank K W`,
exact uniform averaging over `T ∈ Mat_{d × k}(K)` yields `P : Mat_{p × n}(K)`,
`T : Mat_{d × k}(K)`, and `Φ : Mat_{p × k}(K) →ₗ[K] Mat_{n × d}(K)` into `W` with
**`P * Φ X * T = X` identically**! -/
theorem rect_row_filtration_backsub_finfield {K : Type*} [Field K] [Fintype K]
    {n d k p : ℕ} (hd_pos : 0 < d)
    (W : Submodule K (Matrix (Fin n) (Fin d) K))
    (hdim : n * k + 2 * p * d ≤ finrank K W) :
    ∃ (P : Matrix (Fin p) (Fin n) K)
      (T : Matrix (Fin d) (Fin k) K)
      (Φ : Matrix (Fin p) (Fin k) K →ₗ[K] Matrix (Fin n) (Fin d) K),
      (∀ X, Φ X ∈ W) ∧
      (∀ X, P * Φ X * T = X) := by
  classical
  by_cases hp0 : p = 0
  · subst hp0
    exact ⟨0, 0, 0, fun _ => W.zero_mem, fun X => by ext i j; exact Fin.elim0 i⟩
  · let q : ℕ := Fintype.card K
    have hq_ge2 : 2 ≤ q := Fintype.one_lt_card
    let I₀ : Finset (Fin n) :=
      Finset.univ.filter fun i : Fin n => k + 1 ≤ finrank K (rowFiltPivotSpace W i)
    have hI₀_card : 2 * p ≤ I₀.card := card_rowFiltPivotSpace_ge hd_pos W hdim
    -- Average over `T : Fin k → (Fin d → K)` (columns of the `d × k` matrix `T`)
    let matOfCols : (Fin k → (Fin d → K)) → Matrix (Fin d) (Fin k) K :=
      fun Tcols => Matrix.of fun j r => Tcols r j
    have hbad_count : ∀ i ∈ I₀,
        2 * (Finset.univ.filter fun Tcols : Fin k → (Fin d → K) =>
          ¬ Function.Surjective (rowFiltEvalT W (matOfCols Tcols) i)).card ≤
          Fintype.card (Fin k → (Fin d → K)) := by
      intro i hi
      have hmi : k + 1 ≤ finrank K (rowFiltPivotSpace W i) := (Finset.mem_filter.mp hi).2
      let Ki : Submodule K (Fin d → K) := vecPerpK (rowFiltPivotSpace W i)
      have hKi_dim : finrank K Ki + finrank K (rowFiltPivotSpace W i) = d :=
        finrank_vecPerpK_add (rowFiltPivotSpace W i)
      let nzC : Finset (Fin k → K) := Finset.univ.filter (· ≠ 0)
      have hnzC_card : nzC.card = q ^ k - 1 := by
        have h0 : (0 : Fin k → K) ∈ (Finset.univ : Finset (Fin k → K)) := Finset.mem_univ 0
        have hfilt : nzC = Finset.univ.erase 0 := by ext c; simp [nzC]
        rw [hfilt, Finset.card_erase_of_mem h0, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      have hsub_union :
          (Finset.univ.filter fun Tcols : Fin k → (Fin d → K) =>
            ¬ Function.Surjective (rowFiltEvalT W (matOfCols Tcols) i)) ⊆
          nzC.biUnion (fun c =>
            Finset.univ.filter fun Tcols : Fin k → (Fin d → K) =>
              (∑ r : Fin k, c r • Tcols r) ∈ Ki) := by
        intro Tcols hT
        have hns := (Finset.mem_filter.mp hT).2
        have hne_top : LinearMap.range (rowFiltEvalT W (matOfCols Tcols) i) ≠ ⊤ :=
          fun htop => hns (LinearMap.range_eq_top.mp htop)
        obtain ⟨c, hc_ne, hc_orth⟩ := exists_ne_zero_mem_vecPerpK_of_ne_top hne_top
        refine Finset.mem_biUnion.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_ne⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => ?_⟩⟩
        have h0 := hc_orth (rowFiltEvalT W (matOfCols Tcols) i ⟨v, hv⟩) ⟨⟨v, hv⟩, rfl⟩
        rw [sum_dotProduct]
        have hsum_eq : ∑ r : Fin k, dotProduct (c r • Tcols r) v =
            dotProduct (rowFiltEvalT W (matOfCols Tcols) i ⟨v, hv⟩) c := by
          unfold dotProduct
          refine Finset.sum_congr rfl fun r _ => ?_
          change ∑ j : Fin d, (c r * Tcols r j) * v j =
            (∑ j : Fin d, v j * Tcols r j) * c r
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hsum_eq, h0]
      have hfiber_card : ∀ c ∈ nzC,
          (Finset.univ.filter fun Tcols : Fin k → (Fin d → K) =>
            (∑ r : Fin k, c r • Tcols r) ∈ Ki).card * q ^ (k + 1) ≤
            Fintype.card (Fin k → (Fin d → K)) := by
        intro c hc
        have hc_ne : c ≠ 0 := (Finset.mem_filter.mp hc).2
        have hex_r0 : ∃ r₀ : Fin k, c r₀ ≠ 0 := by
          by_contra hall; push Not at hall; exact hc_ne (funext hall)
        obtain ⟨r₀, hr₀⟩ := hex_r0
        let Lc : (Fin k → (Fin d → K)) →ₗ[K] (Fin d → K) :=
          { toFun := fun Tcols => ∑ r : Fin k, c r • Tcols r
            map_add' := fun _ _ => by simp [smul_add, Finset.sum_add_distrib]
            map_smul' := fun s Tcols => by
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun r _ => by rw [smul_comm]; rfl }
        have hLc_surj : Function.Surjective Lc := fun w => by
          refine ⟨fun r => if r = r₀ then (c r₀)⁻¹ • w else 0, ?_⟩
          change ∑ r : Fin k, c r • (if r = r₀ then (c r₀)⁻¹ • w else 0) = w
          rw [Finset.sum_eq_single r₀]
          · simp [smul_smul, mul_inv_cancel₀ hr₀]
          · intro r _ hne; simp [hne]
          · intro hm; exact absurd (Finset.mem_univ r₀) hm
        let Pre : Submodule K (Fin k → (Fin d → K)) := Ki.comap Lc
        have hPre_dim : finrank K Pre + finrank K (rowFiltPivotSpace W i) =
            finrank K (Fin k → (Fin d → K)) := by
          let qMap : (Fin k → (Fin d → K)) →ₗ[K] ((Fin d → K) ⧸ Ki) := Ki.mkQ.comp Lc
          have hq_surj : Function.Surjective qMap := (Submodule.mkQ_surjective Ki).comp hLc_surj
          have hq_ker : LinearMap.ker qMap = Pre := by
            ext Tcols; simp [qMap, Pre, Submodule.Quotient.mk_eq_zero]
          have hrn := LinearMap.finrank_range_add_finrank_ker qMap
          have hquot := Submodule.finrank_quotient_add_finrank Ki
          rw [LinearMap.range_eq_top.mpr hq_surj, finrank_top, hq_ker] at hrn
          rw [Module.finrank_fin_fun] at hquot
          omega
        have hcard_Pre :
            (Finset.univ.filter fun Tcols : Fin k → (Fin d → K) => Lc Tcols ∈ Ki).card =
              q ^ finrank K Pre := by
          change (Finset.univ.filter fun Tcols => Tcols ∈ Pre).card = _
          rw [← Fintype.card_subtype]
          exact Module.card_eq_pow_finrank (K := K) (V := Pre)
        have hcard_dom :
            Fintype.card (Fin k → (Fin d → K)) = q ^ finrank K (Fin k → (Fin d → K)) :=
          Module.card_eq_pow_finrank (K := K) (V := Fin k → (Fin d → K))
        change (Finset.univ.filter fun Tcols => Lc Tcols ∈ Ki).card * q ^ (k + 1) ≤ _
        rw [hcard_Pre, hcard_dom, ← pow_add]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      have hbad_mul :
          (Finset.univ.filter fun Tcols : Fin k → (Fin d → K) =>
            ¬ Function.Surjective (rowFiltEvalT W (matOfCols Tcols) i)).card * q ^ (k + 1) ≤
            (q ^ k - 1) * Fintype.card (Fin k → (Fin d → K)) := by
        calc _ ≤ (nzC.biUnion fun c => Finset.univ.filter fun Tcols : Fin k → (Fin d → K) =>
              (∑ r : Fin k, c r • Tcols r) ∈ Ki).card * q ^ (k + 1) :=
              Nat.mul_le_mul_right _ (Finset.card_le_card hsub_union)
          _ ≤ (∑ c ∈ nzC, (Finset.univ.filter fun Tcols : Fin k → (Fin d → K) =>
                (∑ r : Fin k, c r • Tcols r) ∈ Ki).card) * q ^ (k + 1) :=
              Nat.mul_le_mul_right _ Finset.card_biUnion_le
          _ = ∑ c ∈ nzC, (Finset.univ.filter fun Tcols : Fin k → (Fin d → K) =>
                (∑ r : Fin k, c r • Tcols r) ∈ Ki).card * q ^ (k + 1) := Finset.sum_mul _ _ _
          _ ≤ ∑ _c ∈ nzC, Fintype.card (Fin k → (Fin d → K)) := Finset.sum_le_sum hfiber_card
          _ = (q ^ k - 1) * Fintype.card (Fin k → (Fin d → K)) := by
              rw [Finset.sum_const, smul_eq_mul, hnzC_card]
      have h2le : 2 * (q ^ k - 1) ≤ q ^ (k + 1) := by
        have h1 : 2 * q ^ k ≤ q * q ^ k := Nat.mul_le_mul_right (q ^ k) hq_ge2
        rw [pow_succ, mul_comm (q ^ k) q]
        omega
      have hmul_tot :
          2 * (Finset.univ.filter fun Tcols : Fin k → (Fin d → K) =>
            ¬ Function.Surjective (rowFiltEvalT W (matOfCols Tcols) i)).card * q ^ (k + 1) ≤
            Fintype.card (Fin k → (Fin d → K)) * q ^ (k + 1) := by
        calc 2 * (Finset.univ.filter fun Tcols => ¬ Function.Surjective (rowFiltEvalT W (matOfCols Tcols) i)).card *
              q ^ (k + 1)
            = 2 * ((Finset.univ.filter fun Tcols => ¬ Function.Surjective (rowFiltEvalT W (matOfCols Tcols) i)).card *
              q ^ (k + 1)) := by ring
          _ ≤ 2 * ((q ^ k - 1) * Fintype.card (Fin k → (Fin d → K))) :=
              Nat.mul_le_mul_left 2 hbad_mul
          _ = (2 * (q ^ k - 1)) * Fintype.card (Fin k → (Fin d → K)) := by ring
          _ ≤ q ^ (k + 1) * Fintype.card (Fin k → (Fin d → K)) := Nat.mul_le_mul_right _ h2le
          _ = Fintype.card (Fin k → (Fin d → K)) * q ^ (k + 1) := mul_comm _ _
      exact Nat.le_of_mul_le_mul_right hmul_tot (by positivity)
    let goodSet : (Fin k → (Fin d → K)) → Finset (Fin n) := fun Tcols =>
      I₀.filter fun i => Function.Surjective (rowFiltEvalT W (matOfCols Tcols) i)
    have hsum_good :
        I₀.card * Fintype.card (Fin k → (Fin d → K)) ≤
          2 * ∑ Tcols : Fin k → (Fin d → K), (goodSet Tcols).card := by
      have hswap : ∑ Tcols : Fin k → (Fin d → K), (goodSet Tcols).card =
          ∑ i ∈ I₀, (Finset.univ.filter fun Tcols : Fin k → (Fin d → K) =>
            Function.Surjective (rowFiltEvalT W (matOfCols Tcols) i)).card := by
        simp only [goodSet, Finset.card_filter]; exact Finset.sum_comm
      rw [hswap, Finset.mul_sum]
      calc I₀.card * Fintype.card (Fin k → (Fin d → K))
          = ∑ _i ∈ I₀, Fintype.card (Fin k → (Fin d → K)) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ i ∈ I₀, 2 * (Finset.univ.filter fun Tcols : Fin k → (Fin d → K) =>
              Function.Surjective (rowFiltEvalT W (matOfCols Tcols) i)).card := by
            refine Finset.sum_le_sum fun i hi => ?_
            have htot : (Finset.univ.filter fun Tcols : Fin k → (Fin d → K) =>
                  Function.Surjective (rowFiltEvalT W (matOfCols Tcols) i)).card +
                (Finset.univ.filter fun Tcols : Fin k → (Fin d → K) =>
                  ¬ Function.Surjective (rowFiltEvalT W (matOfCols Tcols) i)).card =
                Fintype.card (Fin k → (Fin d → K)) := by
              simpa using Finset.sum_filter_add_sum_filter_not
                (s := (Finset.univ : Finset (Fin k → (Fin d → K))))
                (p := fun Tcols => Function.Surjective (rowFiltEvalT W (matOfCols Tcols) i))
                (f := fun _ => (1 : ℕ))
            have hbad := hbad_count i hi
            omega
    have hex_T : ∃ Tcols : Fin k → (Fin d → K), p ≤ (goodSet Tcols).card := by
      by_contra hall; push Not at hall
      have hcardT_pos : 0 < Fintype.card (Fin k → (Fin d → K)) := Fintype.card_pos
      have hsum_le : ∑ Tcols : Fin k → (Fin d → K), (goodSet Tcols).card ≤
          (p - 1) * Fintype.card (Fin k → (Fin d → K)) := by
        calc ∑ Tcols : Fin k → (Fin d → K), (goodSet Tcols).card
            ≤ ∑ _Tcols : Fin k → (Fin d → K), (p - 1) :=
              Finset.sum_le_sum fun Tcols _ => by have := hall Tcols; omega
          _ = (p - 1) * Fintype.card (Fin k → (Fin d → K)) := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      have h1 : 2 * p * Fintype.card (Fin k → (Fin d → K)) ≤
          2 * (p - 1) * Fintype.card (Fin k → (Fin d → K)) := by
        calc 2 * p * Fintype.card (Fin k → (Fin d → K))
            ≤ I₀.card * Fintype.card (Fin k → (Fin d → K)) := Nat.mul_le_mul_right _ hI₀_card
          _ ≤ 2 * ∑ Tcols : Fin k → (Fin d → K), (goodSet Tcols).card := hsum_good
          _ ≤ 2 * ((p - 1) * Fintype.card (Fin k → (Fin d → K))) := Nat.mul_le_mul_left 2 hsum_le
          _ = 2 * (p - 1) * Fintype.card (Fin k → (Fin d → K)) := by ring
      have h2 := Nat.le_of_mul_le_mul_right h1 hcardT_pos
      omega
    obtain ⟨Tcols, hTcols⟩ := hex_T
    obtain ⟨P, Φ, hΦW, hPΦT⟩ := row_filtration_backsub_of_good_T W (matOfCols Tcols) (goodSet Tcols)
      (fun i hi => (Finset.mem_filter.mp hi).2) hTcols
    exact ⟨P, matOfCols Tcols, Φ, hΦW, hPΦT⟩

/-- **Univariate Polynomial Line-Stepping Zariski-Density Lemma (Every Infinite Field `K`):**
Given any finite family of `k × d` matrices `M i` (`i ∈ J`) each admitting a matrix `R i` with
`(M i * R i).det ≠ 0`, there exists a SINGLE matrix `T : Mat_{d × k}(K)` making
`(M i * T).det ≠ 0` simultaneously for ALL `i ∈ J`! -/
lemma exists_mat_forall_det_mul_ne_zero {K ι : Type*} [Field K] [Infinite K] {d k : ℕ}
    (J : Finset ι) (M : ι → Matrix (Fin k) (Fin d) K)
    (hR : ∀ i ∈ J, ∃ R : Matrix (Fin d) (Fin k) K, (M i * R).det ≠ 0) :
    ∃ T : Matrix (Fin d) (Fin k) K, ∀ i ∈ J, (M i * T).det ≠ 0 := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨0, fun _ hi => absurd hi (Finset.notMem_empty _)⟩
  | @insert a s ha ih =>
      obtain ⟨T₀, hT₀⟩ := ih fun i hi => hR i (Finset.mem_insert_of_mem hi)
      obtain ⟨T₁, hT₁⟩ := hR a (Finset.mem_insert_self a s)
      -- Univariate polynomial `P i (X) = det(M i * T₀ + X * (M i * (T₁ - T₀)))`
      let P : ι → Polynomial K := fun i =>
        ((M i * T₀).map Polynomial.C +
          (Polynomial.X : Polynomial K) • (M i * (T₁ - T₀)).map Polynomial.C).det
      have hP_eval : ∀ (i : ι) (t : K),
          (P i).eval t = (M i * (T₀ + t • (T₁ - T₀))).det := by
        intro i t
        change (Polynomial.evalRingHom t) (P i) = _
        dsimp only [P]
        rw [RingHom.map_det]
        congr 1
        ext r c
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul, map_add, Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, Matrix.mul_add, Matrix.mul_smul]
      have hP_ne : ∀ i ∈ insert a s, P i ≠ 0 := by
        intro i hi hzero
        rcases Finset.mem_insert.mp hi with rfl | his
        · have h1 := hP_eval i 1
          rw [hzero, Polynomial.eval_zero, one_smul, add_sub_cancel] at h1
          exact hT₁ h1.symm
        · have h0 := hP_eval i 0
          rw [hzero, Polynomial.eval_zero, zero_smul, add_zero] at h0
          exact hT₀ i his h0.symm
      let bad : Finset K := (insert a s).biUnion fun i => (P i).roots.toFinset
      obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
      refine ⟨T₀ + t • (T₁ - T₀), fun i hi => ?_⟩
      rw [← hP_eval i t]
      intro heval0
      apply ht
      refine Finset.mem_biUnion.mpr ⟨i, hi, ?_⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (hP_ne i hi), Polynomial.IsRoot.def]
      exact heval0

/-- **Rectangular Row-Filtration Back-Substitution Over Every Infinite Field `K` (`Infinite K`):**
Even sharper by a factor of `2` (`n * k + p * d ≤ finrank K W`) since univariate line-stepping
makes ALL rows in `I₀` simultaneously surjective! -/
theorem rect_row_filtration_backsub_infinite {K : Type*} [Field K] [Infinite K]
    {n d k p : ℕ} (hd_pos : 0 < d)
    (W : Submodule K (Matrix (Fin n) (Fin d) K))
    (hdim : n * k + p * d ≤ finrank K W) :
    ∃ (P : Matrix (Fin p) (Fin n) K)
      (T : Matrix (Fin d) (Fin k) K)
      (Φ : Matrix (Fin p) (Fin k) K →ₗ[K] Matrix (Fin n) (Fin d) K),
      (∀ X, Φ X ∈ W) ∧
      (∀ X, P * Φ X * T = X) := by
  classical
  let I₀ : Finset (Fin n) :=
    Finset.univ.filter fun i : Fin n => k + 1 ≤ finrank K (rowFiltPivotSpace W i)
  have hI₀_card : p ≤ I₀.card := card_rowFiltPivotSpace_ge hd_pos W hdim
  -- For each `i ∈ I₀`, choose `k` linearly independent vectors in `rowFiltPivotSpace W i`.
  have hex_li : ∀ i : Fin n, i ∈ I₀ →
      ∃ v : Fin k → rowFiltPivotSpace W i, LinearIndependent K v := by
    intro i hi
    have hge : k ≤ finrank K (rowFiltPivotSpace W i) := by
      have := (Finset.mem_filter.mp hi).2; omega
    let b := Module.finBasis K (rowFiltPivotSpace W i)
    refine ⟨fun r => b ⟨r.1, lt_of_lt_of_le r.isLt hge⟩, ?_⟩
    exact b.linearIndependent.comp
      (fun r : Fin k => (⟨r.1, lt_of_lt_of_le r.isLt hge⟩ : Fin (finrank K (rowFiltPivotSpace W i))))
      (fun r₁ r₂ h => Fin.ext (by simpa using congrArg Fin.val h))
  let vFam : ∀ i : Fin n, Fin k → rowFiltPivotSpace W i := fun i =>
    if hi : i ∈ I₀ then Classical.choose (hex_li i hi) else fun _ => 0
  have hvFam_li : ∀ i ∈ I₀, LinearIndependent K (vFam i) := fun i hi => by
    simp only [vFam, hi, ↓reduceDIte]
    exact Classical.choose_spec (hex_li i hi)
  let M : Fin n → Matrix (Fin k) (Fin d) K := fun i => Matrix.of fun r j => (vFam i r).1 j
  have hM_rightInv : ∀ i ∈ I₀, ∃ R : Matrix (Fin d) (Fin k) K, (M i * R).det ≠ 0 := by
    intro i hi
    -- `M i` has `k` linearly independent rows, so `(M i).mulVecLin : K^d → K^k` is surjective!
    have hsurj : Function.Surjective (M i).mulVecLin := by
      rw [← LinearMap.range_eq_top]
      by_contra hne
      obtain ⟨c, hc_ne, hc_orth⟩ := exists_ne_zero_mem_vecPerpK_of_ne_top hne
      have hsum0 : ∑ r : Fin k, c r • vFam i r = 0 := by
        apply Subtype.ext; funext j
        have hj := hc_orth ((M i).mulVecLin (Pi.single j 1)) ⟨Pi.single j 1, rfl⟩
        have hmv : ∀ r : Fin k, (M i).mulVecLin (Pi.single j 1) r = (vFam i r).1 j := fun r => by
          simp [Matrix.mulVec, M, dotProduct_single]
        have hdot : dotProduct ((M i).mulVecLin (Pi.single j 1)) c =
            (∑ r : Fin k, c r • vFam i r).1 j := by
          rw [Submodule.coe_sum, Finset.sum_apply]
          unfold dotProduct
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [hmv r, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, mul_comm]
        change (∑ r : Fin k, c r • vFam i r).1 j = 0
        rw [← hdot, hj]
      have hc0 := Fintype.linearIndependent_iff.mp (hvFam_li i hi) c hsum0
      exact hc_ne (funext hc0)
    obtain ⟨sec, hsec⟩ := LinearMap.exists_rightInverse_of_surjective (M i).mulVecLin
      (LinearMap.range_eq_top.mpr hsurj)
    let R : Matrix (Fin d) (Fin k) K := Matrix.of fun j c => sec (Pi.single c 1) j
    have hMR : M i * R = 1 := by
      ext r c
      have h1 := congrFun (LinearMap.congr_fun hsec (Pi.single c 1)) r
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, R, Matrix.one_apply, Pi.single_apply,
        eq_comm] using h1
    refine ⟨R, ?_⟩
    rw [hMR, Matrix.det_one]
    exact one_ne_zero
  obtain ⟨T, hT⟩ := exists_mat_forall_det_mul_ne_zero I₀ M hM_rightInv
  have hT_good : ∀ i ∈ I₀, Function.Surjective (rowFiltEvalT W T i) := by
    intro i hi y
    have hunit : IsUnit (M i * T) :=
      (Matrix.isUnit_iff_isUnit_det (M i * T)).mpr (isUnit_iff_ne_zero.mpr (hT i hi))
    rcases hunit with ⟨u, hu⟩
    let U : Matrix (Fin k) (Fin k) K := ↑u⁻¹
    have hUMT : U * (M i * T) = 1 := by
      have : (↑u⁻¹ : Matrix (Fin k) (Fin k) K) * (↑u : Matrix (Fin k) (Fin k) K) = 1 := by
        exact_mod_cast Units.inv_mul u
      rwa [hu] at this
    -- Take `v = ∑ r, (∑ c, y c * U c r) • vFam i r ∈ rowFiltPivotSpace W i`!
    refine ⟨∑ r : Fin k, (∑ c : Fin k, y c * U c r) • vFam i r, ?_⟩
    funext j
    rw [map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    have hrow : ∀ r : Fin k, rowFiltEvalT W T i (vFam i r) j = (M i * T) r j := fun r => by
      simp [rowFiltEvalT, Matrix.mul_apply, dotProduct, M]
    simp_rw [hrow]
    calc ∑ r : Fin k, (∑ c : Fin k, y c * U c r) * (M i * T) r j
        = ∑ c : Fin k, y c * (∑ r : Fin k, U c r * (M i * T) r j) := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
      _ = ∑ c : Fin k, y c * (U * (M i * T)) c j := by simp [Matrix.mul_apply]
      _ = ∑ c : Fin k, y c * (1 : Matrix (Fin k) (Fin k) K) c j := by rw [hUMT]
      _ = y j := by
            rw [Finset.sum_eq_single j]
            · simp
            · intro c _ hne; simp [hne]
            · intro hm; exact absurd (Finset.mem_univ j) hm
  obtain ⟨P, Φ, hΦW, hPΦT⟩ := row_filtration_backsub_of_good_T W T I₀ hT_good hI₀_card
  exact ⟨P, T, Φ, hΦW, hPΦT⟩

/-- **Unified Rectangular Row-Filtration Back-Substitution Over EVERY Field `K` (Finite or Infinite!):**
For ANY field `K`, ANY `W ≤ Mat_{n × d}(K)` (`0 < d`), and ANY `k, p` with
`n * k + 2 * p * d ≤ finrank K W`, constructs `P : Mat_{p × n}(K)`, `T : Mat_{d × k}(K)`,
and `Φ : Mat_{p × k}(K) →ₗ[K] Mat_{n × d}(K)` into `W` with **`P * Φ X * T = X` identically**! -/
theorem rect_row_filtration_backsub {K : Type*} [Field K]
    {n d k p : ℕ} (hd_pos : 0 < d)
    (W : Submodule K (Matrix (Fin n) (Fin d) K))
    (hdim : n * k + 2 * p * d ≤ finrank K W) :
    ∃ (P : Matrix (Fin p) (Fin n) K)
      (T : Matrix (Fin d) (Fin k) K)
      (Φ : Matrix (Fin p) (Fin k) K →ₗ[K] Matrix (Fin n) (Fin d) K),
      (∀ X, Φ X ∈ W) ∧
      (∀ X, P * Φ X * T = X) := by
  by_cases hfin : Finite K
  · have : Fintype K := Fintype.ofFinite K
    exact rect_row_filtration_backsub_finfield hd_pos W hdim
  · have : Infinite K := not_finite_iff_infinite.mp hfin
    have hdim' : n * k + p * d ≤ finrank K W := by nlinarith
    exact rect_row_filtration_backsub_infinite hd_pos W hdim'

/-! ### 2.2 `[FLAGSHIP]` Exact Sharp Single-Stage Lemma via 1-D Line-Projection Telescoping -/

/-- Coordinate linear equivalence `E ≃ₗ[K] (Fin m → K)` whenever `finrank K E = m`. -/
noncomputable def finEquivOfFinrankEq {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] {m : ℕ} (hm : finrank K E = m) :
    E ≃ₗ[K] (Fin m → K) :=
  let b := Module.finBasis K E
  let e : Fin (finrank K E) ≃ Fin m := finCongr hm
  { toFun := fun x i => b.equivFun x (e.symm i)
    invFun := fun f => b.equivFun.symm (fun j => f (e j))
    map_add' := fun x y => by funext i; simp [map_add]
    map_smul' := fun c x => by funext i; simp [map_smul]
    left_inv := fun x => by
      dsimp only
      have h : (fun j => b.equivFun x (e.symm (e j))) = b.equivFun x := by
        funext j; simp
      rw [h, b.equivFun.symm_apply_apply]
    right_inv := fun f => by
      funext i
      have h := congrFun (b.equivFun.apply_symm_apply (fun j => f (e j))) (e.symm i)
      simpa using h }

/-- Elementary pure-`ℕ` inequality `r + 1 ≤ 2 ^ r` for all `r : ℕ`. -/
lemma nat_add_one_le_two_pow : ∀ r : ℕ, r + 1 ≤ 2 ^ r
  | 0 => by simp
  | r + 1 => by
      have ih := nat_add_one_le_two_pow r
      have h2 : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ, mul_comm]
      omega

/-- Key pure-`ℕ` finite-field 1-D line-projection weight inequality:
for `2 ≤ Q`, `k ≤ m`, and `k ≤ s ≤ m + 1`: `(m - k + 2) * (Q^s - 1) ≤ (s + 1 - k) * (Q^(m + 1) - 1)`. -/
lemma finfield_line_proj_weight_ineq {Q k s m : ℕ}
    (hQ : 2 ≤ Q) (hkm : k ≤ m) (hks : k ≤ s) (hsm : s ≤ m + 1) :
    (m - k + 2) * (Q ^ s - 1) ≤ (s + 1 - k) * (Q ^ (m + 1) - 1) := by
  let r : ℕ := m + 1 - s
  let a : ℕ := s + 1 - k
  have ha_pos : 1 ≤ a := by dsimp only [a]; omega
  have hmk : m - k + 2 = r + a := by dsimp only [r, a]; omega
  have hsr : s + r = m + 1 := by dsimp only [r]; omega
  have hQ_pos : 1 ≤ Q := by omega
  have hQr_ge : r + 1 ≤ Q ^ r :=
    le_trans (nat_add_one_le_two_pow r) (Nat.pow_le_pow_left hQ r)
  have hra_le : r + a ≤ a * Q ^ r := by
    have h1 : r ≤ a * r := Nat.le_mul_of_pos_left r ha_pos
    have h2 : r + a ≤ a * (r + 1) := by
      rw [mul_add, mul_one]; omega
    exact le_trans h2 (Nat.mul_le_mul_left a hQr_ge)
  have hQr_sub : Q ^ r * (Q ^ s - 1) ≤ Q ^ (m + 1) - 1 := by
    have hQs_pos : 1 ≤ Q ^ s := Nat.one_le_pow s Q hQ_pos
    have hQr_pos : 1 ≤ Q ^ r := Nat.one_le_pow r Q hQ_pos
    have hprod : Q ^ r * (Q ^ s - 1) + Q ^ r = Q ^ (m + 1) := by
      calc Q ^ r * (Q ^ s - 1) + Q ^ r
          = Q ^ r * ((Q ^ s - 1) + 1) := by rw [mul_add, mul_one]
        _ = Q ^ r * Q ^ s := by rw [Nat.sub_add_cancel hQs_pos]
        _ = Q ^ (r + s) := (pow_add Q r s).symm
        _ = Q ^ (m + 1) := by rw [add_comm, hsr]
    omega
  rw [hmk]
  calc (r + a) * (Q ^ s - 1)
      ≤ (a * Q ^ r) * (Q ^ s - 1) := Nat.mul_le_mul_right _ hra_le
    _ = a * (Q ^ r * (Q ^ s - 1)) := by ring
    _ ≤ a * (Q ^ (m + 1) - 1) := Nat.mul_le_mul_left a hQr_sub

/-- Over an infinite field `K`, a finite union of proper submodules never covers `E`. -/
lemma exists_notMem_finset_proper_submodules {K E ι : Type*} [Field K] [Infinite K]
    [AddCommGroup E] [Module K E]
    (J : Finset ι) (S : ι → Submodule K E) (hproper : ∀ i ∈ J, S i ≠ ⊤) :
    ∃ v : E, ∀ i ∈ J, v ∉ S i := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨0, fun _ hi => absurd hi (Finset.notMem_empty _)⟩
  | @insert a s ha ih =>
      obtain ⟨u, hu⟩ := ih fun i hi => hproper i (Finset.mem_insert_of_mem hi)
      by_cases hua : u ∉ S a
      · exact ⟨u, fun i hi => by
          rcases Finset.mem_insert.mp hi with rfl | his
          · exact hua
          · exact hu i his⟩
      · push Not at hua
        have hex_w : ∃ w : E, w ∉ S a := by
          by_contra hall; push Not at hall
          exact hproper a (Finset.mem_insert_self a s) (Submodule.eq_top_iff'.mpr hall)
        obtain ⟨w, hw⟩ := hex_w
        -- For each `i ∈ s`, at most one `t : K` satisfies `u + t • w ∈ S i`!
        have huniq : ∀ i ∈ s, ∀ t₁ t₂ : K, u + t₁ • w ∈ S i → u + t₂ • w ∈ S i → t₁ = t₂ := by
          intro i hi t₁ t₂ h1 h2
          by_contra hne
          have hsub : (t₁ - t₂) • w ∈ S i := by
            have hd := (S i).sub_mem h1 h2
            have heq : (u + t₁ • w) - (u + t₂ • w) = (t₁ - t₂) • w := by
              rw [sub_smul]; abel
            rwa [heq] at hd
          have hw_in : w ∈ S i := by
            have hne0 : t₁ - t₂ ≠ 0 := sub_ne_zero.mpr hne
            have hsm := (S i).smul_mem (t₁ - t₂)⁻¹ hsub
            rwa [smul_smul, inv_mul_cancel₀ hne0, one_smul] at hsm
          have hu_in : u ∈ S i := by
            have hd := (S i).sub_mem h1 ((S i).smul_mem t₁ hw_in)
            simpa using hd
          exact hu i hi hu_in
        let bad : Finset K := insert (0 : K) (s.image fun i =>
          if h : ∃ t : K, u + t • w ∈ S i then Classical.choose h else 0)
        obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
        refine ⟨u + t • w, fun i hi => ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | his
        · intro hmem
          have ht0 : t ≠ 0 := fun h0 => ht (Finset.mem_insert.mpr (Or.inl h0))
          have htw : t • w ∈ S i := by
            have hd := (S i).sub_mem hmem hua
            simpa using hd
          have hw_in : w ∈ S i := by
            have hsm := (S i).smul_mem t⁻¹ htw
            rwa [smul_smul, inv_mul_cancel₀ ht0, one_smul] at hsm
          exact hw hw_in
        · intro hmem
          have hex_t : ∃ t' : K, u + t' • w ∈ S i := ⟨t, hmem⟩
          let t₀ : K := Classical.choose hex_t
          have ht₀ : u + t₀ • w ∈ S i := Classical.choose_spec hex_t
          have heq : t = t₀ := huniq i his t t₀ hmem ht₀
          apply ht
          refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, his, ?_⟩)
          simp only [hex_t, ↓reduceDIte]
          exact heq.symm

/-- **Single 1-D Line-Projection Step Over EVERY Field `K`:**
Given `1 ≤ k ≤ m`, `finrank K E = m + 1`, and subspaces `S : Fin n → Submodule K E`,
there exists a linear map `π : E →ₗ[K] (Fin m → K)` preserving average excess weight:
`(m - k + 1) * ∑ i, (dim (S i) + 1 - k) ≤ (m - k + 2) * ∑ i, (dim ((S i).map π) + 1 - k)`. -/
lemma exists_linMap_dim_pred_weight_step {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] {n k m : ℕ}
    (hkm : k ≤ m) (hE : finrank K E = m + 1)
    (S : Fin n → Submodule K E) :
    ∃ π : E →ₗ[K] (Fin m → K),
      (m - k + 1) * (∑ i : Fin n, (finrank K (S i) + 1 - k)) ≤
        (m - k + 2) * (∑ i : Fin n, (finrank K ((S i).map π) + 1 - k)) := by
  classical
  -- For any `v ≠ 0`, quotienting by `K ∙ v` drops `finrank (S i)` by 1 iff `v ∈ S i`.
  have hproj_of_ne : ∀ (v : E), v ≠ 0 →
      ∃ π : E →ₗ[K] (Fin m → K),
        ∀ i : Fin n,
          (finrank K ((S i).map π) + 1 - k) +
            (if v ∈ S i ∧ k ≤ finrank K (S i) then 1 else 0) =
            finrank K (S i) + 1 - k := by
    intro v hv
    let Lv : Submodule K E := Submodule.span K {v}
    have hLv_dim : finrank K Lv = 1 := finrank_span_singleton hv
    have hQ_dim : finrank K (E ⧸ Lv) = m := by
      have hq := Submodule.finrank_quotient_add_finrank Lv
      omega
    let eQ : (E ⧸ Lv) ≃ₗ[K] (Fin m → K) := finEquivOfFinrankEq hQ_dim
    let π : E →ₗ[K] (Fin m → K) := eQ.toLinearMap.comp Lv.mkQ
    refine ⟨π, fun i => ?_⟩
    -- Compute `finrank K ((S i).map π)` via Rank-Nullity on `Lv.mkQ |_{S i}`
    have hmap_dim : finrank K ((S i).map π) = finrank K ((S i).map Lv.mkQ) := by
      dsimp only [π]
      rw [Submodule.map_comp]
      exact eQ.finrank_map_eq ((S i).map Lv.mkQ)
    let φ : S i →ₗ[K] (E ⧸ Lv) := Lv.mkQ.comp (S i).subtype
    have hrg : LinearMap.range φ = (S i).map Lv.mkQ := by
      ext y; simp [φ, LinearMap.mem_range, Submodule.mem_map]
    let eKer : LinearMap.ker φ ≃ₗ[K] ↥(S i ⊓ Lv) :=
      { toFun := fun x => ⟨x.1.1, x.1.2, by
          have hx : Lv.mkQ x.1.1 = 0 := x.2
          exact (Submodule.Quotient.mk_eq_zero Lv).mp hx⟩
        invFun := fun x => ⟨⟨x.1, x.2.1⟩, (Submodule.Quotient.mk_eq_zero Lv).mpr x.2.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrg, eKer.finrank_eq] at hrn
    by_cases hvS : v ∈ S i
    · have hinf : S i ⊓ Lv = Lv :=
        inf_eq_right.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvS))
      have hdim_sub : finrank K ((S i).map π) + 1 = finrank K (S i) := by
        rw [hmap_dim]; rw [hinf, hLv_dim] at hrn; exact hrn
      by_cases hks : k ≤ finrank K (S i)
      · simp only [hvS, hks, and_self, ↓reduceIte]; omega
      · simp only [hvS, hks, and_false, ↓reduceIte]; omega
    · have hinf : S i ⊓ Lv = ⊥ := by
        rw [eq_bot_iff]
        rintro x ⟨hxS, hxLv⟩
        change x ∈ Submodule.span K {v} at hxLv
        rw [Submodule.mem_span_singleton] at hxLv
        rcases hxLv with ⟨c, rfl⟩
        by_cases hc : c = 0
        · simp [hc]
        · have hv_in : v ∈ S i := by
            have hsm := (S i).smul_mem c⁻¹ hxS
            rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hsm
          exact absurd hv_in hvS
      have hdim_eq : finrank K ((S i).map π) = finrank K (S i) := by
        rw [hmap_dim]; rw [hinf, finrank_bot, add_zero] at hrn; exact hrn
      simp only [hvS, false_and, ↓reduceIte, hdim_eq, add_zero]
  by_cases hfin : Finite K
  · have : Fintype K := Fintype.ofFinite K
    let eE : E ≃ₗ[K] (Fin (m + 1) → K) := finEquivOfFinrankEq hE
    have : Fintype E := Fintype.ofEquiv (Fin (m + 1) → K) eE.symm.toEquiv
    let Q : ℕ := Fintype.card K
    have hQ_ge2 : 2 ≤ Q := Fintype.one_lt_card
    have hcardE : Fintype.card E = Q ^ (m + 1) := by
      simpa [Q, hE] using Module.card_eq_pow_finrank (K := K) (V := E)
    let Ω : Finset E := Finset.univ.filter (· ≠ 0)
    have hΩ_card : Ω.card = Q ^ (m + 1) - 1 := by
      have h0 : (0 : E) ∈ (Finset.univ : Finset E) := Finset.mem_univ 0
      have hfilt : Ω = Finset.univ.erase 0 := by ext v; simp [Ω]
      rw [hfilt, Finset.card_erase_of_mem h0, Finset.card_univ, hcardE]
    have hΩ_pos : 0 < Ω.card := by
      rw [hΩ_card]
      have hpow : 2 ≤ Q ^ (m + 1) := by
        calc 2 ≤ Q := hQ_ge2
          _ = Q ^ 1 := (pow_one Q).symm
          _ ≤ Q ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    -- Choose `π_v` for every `v ∈ Ω`
    let πOf : ∀ v : E, E →ₗ[K] (Fin m → K) := fun v =>
      if hv : v ≠ 0 then Classical.choose (hproj_of_ne v hv) else 0
    have hπOf : ∀ v ∈ Ω, ∀ i : Fin n,
        (finrank K ((S i).map (πOf v)) + 1 - k) +
          (if v ∈ S i ∧ k ≤ finrank K (S i) then 1 else 0) =
          finrank K (S i) + 1 - k := by
      intro v hv i
      have hv0 : v ≠ 0 := (Finset.mem_filter.mp hv).2
      have hπ_eq : πOf v = Classical.choose (hproj_of_ne v hv0) := by
        dsimp only [πOf]; split_ifs; rfl
      rw [hπ_eq]
      exact Classical.choose_spec (hproj_of_ne v hv0) i
    -- Per-row averaging inequality over `v ∈ Ω`
    have hrow_avg : ∀ i : Fin n,
        (m - k + 1) * (finrank K (S i) + 1 - k) * Ω.card ≤
          (m - k + 2) * ∑ v ∈ Ω, (finrank K ((S i).map (πOf v)) + 1 - k) := by
      intro i
      by_cases hks : k ≤ finrank K (S i)
      · have hsm : finrank K (S i) ≤ m + 1 := by
          have h1 := Submodule.finrank_le (S i); omega
        have hdrop_card : (Ω.filter fun v => v ∈ S i).card = Q ^ finrank K (S i) - 1 := by
          have hfilt : Ω.filter (fun v => v ∈ S i) =
              (Finset.univ.filter fun v : E => v ∈ S i).erase 0 := by
            ext v; simp [Ω, and_comm]
          have h0 : (0 : E) ∈ Finset.univ.filter (fun v : E => v ∈ S i) := by simp
          rw [hfilt, Finset.card_erase_of_mem h0, ← Fintype.card_subtype]
          simpa [Q] using congrArg (· - 1) (Module.card_eq_pow_finrank (K := K) (V := S i))
        have hsum_id :
            (∑ v ∈ Ω, (finrank K ((S i).map (πOf v)) + 1 - k)) + (Q ^ finrank K (S i) - 1) =
              (finrank K (S i) + 1 - k) * Ω.card := by
          rw [← hdrop_card]
          have h1 : (Ω.filter fun v => v ∈ S i).card =
              ∑ v ∈ Ω, (if v ∈ S i ∧ k ≤ finrank K (S i) then 1 else 0) := by
            rw [Finset.card_filter]
            refine Finset.sum_congr rfl fun v _ => by simp [hks]
          rw [h1, ← Finset.sum_add_distrib]
          calc ∑ v ∈ Ω, ((finrank K ((S i).map (πOf v)) + 1 - k) +
                (if v ∈ S i ∧ k ≤ finrank K (S i) then 1 else 0))
              = ∑ _v ∈ Ω, (finrank K (S i) + 1 - k) :=
                Finset.sum_congr rfl fun v hv => hπOf v hv i
            _ = (finrank K (S i) + 1 - k) * Ω.card := by
                rw [Finset.sum_const, smul_eq_mul, mul_comm]
        have hineq := finfield_line_proj_weight_ineq hQ_ge2 hkm hks hsm
        rw [← hΩ_card] at hineq
        have hmul := congrArg (fun x => (m - k + 2) * x) hsum_id
        rw [mul_add] at hmul
        have hsplit : (m - k + 2) * ((finrank K (S i) + 1 - k) * Ω.card) =
            (m - k + 1) * (finrank K (S i) + 1 - k) * Ω.card +
              (finrank K (S i) + 1 - k) * Ω.card := by ring
        omega
      · have hw0 : finrank K (S i) + 1 - k = 0 := by omega
        rw [hw0, mul_zero, zero_mul]
        exact Nat.zero_le _
    -- Sum over `i : Fin n` and extract witness `v ∈ Ω` by pigeonhole
    have htot_avg :
        (m - k + 1) * (∑ i : Fin n, (finrank K (S i) + 1 - k)) * Ω.card ≤
          ∑ v ∈ Ω, (m - k + 2) * (∑ i : Fin n, (finrank K ((S i).map (πOf v)) + 1 - k)) := by
      calc (m - k + 1) * (∑ i : Fin n, (finrank K (S i) + 1 - k)) * Ω.card
          = ∑ i : Fin n, (m - k + 1) * (finrank K (S i) + 1 - k) * Ω.card := by
              rw [Finset.mul_sum, Finset.sum_mul]
        _ ≤ ∑ i : Fin n, (m - k + 2) * ∑ v ∈ Ω, (finrank K ((S i).map (πOf v)) + 1 - k) :=
              Finset.sum_le_sum fun i _ => hrow_avg i
        _ = (m - k + 2) * ∑ i : Fin n, ∑ v ∈ Ω, (finrank K ((S i).map (πOf v)) + 1 - k) := by
              rw [← Finset.mul_sum]
        _ = (m - k + 2) * ∑ v ∈ Ω, ∑ i : Fin n, (finrank K ((S i).map (πOf v)) + 1 - k) := by
              rw [Finset.sum_comm]
        _ = ∑ v ∈ Ω, (m - k + 2) * ∑ i : Fin n, (finrank K ((S i).map (πOf v)) + 1 - k) := by
              rw [Finset.mul_sum]
    have hex_v : ∃ v ∈ Ω,
        (m - k + 1) * (∑ i : Fin n, (finrank K (S i) + 1 - k)) ≤
          (m - k + 2) * (∑ i : Fin n, (finrank K ((S i).map (πOf v)) + 1 - k)) := by
      by_contra hall; push Not at hall
      have hsum_lt :
          ∑ v ∈ Ω, (m - k + 2) * (∑ i : Fin n, (finrank K ((S i).map (πOf v)) + 1 - k)) <
            ∑ _v ∈ Ω, (m - k + 1) * (∑ i : Fin n, (finrank K (S i) + 1 - k)) :=
        Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hΩ_pos) hall
      rw [Finset.sum_const, smul_eq_mul, mul_comm] at hsum_lt
      omega
    obtain ⟨v, _, hv⟩ := hex_v
    exact ⟨πOf v, hv⟩
  · -- Infinite field branch: avoid `⊥` and every proper `S i ≠ ⊤` simultaneously!
    have : Infinite K := not_finite_iff_infinite.mp hfin
    let J : Finset (Option (Fin n)) :=
      insert none ((Finset.univ.filter fun i : Fin n => S i ≠ ⊤).image some)
    let Sext : Option (Fin n) → Submodule K E
      | none => ⊥
      | some i => S i
    have hproper : ∀ o ∈ J, Sext o ≠ ⊤ := by
      intro o ho
      rcases Finset.mem_insert.mp ho with rfl | himg
      · intro htop
        have h0 : finrank K E = 0 := by rw [← finrank_top (R := K) (M := E), ← htop, finrank_bot]
        omega
      · rcases Finset.mem_image.mp himg with ⟨i, hi, rfl⟩
        exact (Finset.mem_filter.mp hi).2
    obtain ⟨v, hv_not⟩ := exists_notMem_finset_proper_submodules J Sext hproper
    have hv0 : v ≠ 0 := fun h0 => hv_not none (Finset.mem_insert_self none _) (by simp [Sext, h0])
    obtain ⟨π, hπ⟩ := hproj_of_ne v hv0
    refine ⟨π, ?_⟩
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases htop : S i = ⊤
    · have hdimS : finrank K (S i) = m + 1 := by rw [htop, finrank_top, hE]
      have hhi := hπ i
      have hv_in : v ∈ S i := by rw [htop]; trivial
      have hcond : v ∈ S i ∧ k ≤ finrank K (S i) := ⟨hv_in, by omega⟩
      have hite : (if v ∈ S i ∧ k ≤ finrank K (S i) then 1 else 0) = 1 :=
        ite_eq_left_iff.mpr fun h => absurd hcond h
      rw [hite, hdimS] at hhi
      rw [hdimS]
      have hLHS : m + 1 + 1 - k = m - k + 2 := by omega
      have hRHS : finrank K ((S i).map π) + 1 - k = m - k + 1 := by omega
      rw [hLHS, hRHS, mul_comm]
    · have hv_out : v ∉ S i :=
        hv_not (some i) (Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, htop⟩, rfl⟩))
      have hhi := hπ i
      simp only [hv_out, false_and, ↓reduceIte, add_zero] at hhi
      rw [hhi]
      exact Nat.mul_le_mul_right _ (by omega)

/-- **Telescoped Projection from Dimension `k + r` Down to `k` Over EVERY Field `K`:**
Iterates `exists_linMap_dim_pred_weight_step` `r` times to produce `π : E →ₗ[K] (Fin k → K)` with
`∑ i, (dim (S i) + 1 - k) ≤ (r + 1) * ∑ i, (dim ((S i).map π) + 1 - k)`. -/
lemma exists_linMap_to_fin_k_weight {K : Type*} [Field K] {n k : ℕ} :
    ∀ (r : ℕ) (S : Fin n → Submodule K (Fin (k + r) → K)),
      ∃ π : (Fin (k + r) → K) →ₗ[K] (Fin k → K),
        ∑ i : Fin n, (finrank K (S i) + 1 - k) ≤
          (r + 1) * ∑ i : Fin n, (finrank K ((S i).map π) + 1 - k) := by
  intro r
  induction r with
  | zero =>
      intro S
      refine ⟨LinearMap.id, ?_⟩
      rw [zero_add, one_mul]
      exact le_of_eq (Finset.sum_congr rfl fun i _ => by rw [Submodule.map_id]; rfl)
  | succ r ih =>
      intro S
      have hE' : finrank K (Fin (k + (r + 1)) → K) = (k + r) + 1 := by
        rw [Module.finrank_fin_fun]; omega
      obtain ⟨π₁, hπ₁⟩ := exists_linMap_dim_pred_weight_step (by omega : k ≤ k + r) hE' S
      obtain ⟨π₂, hπ₂⟩ := ih (fun i => (S i).map π₁)
      refine ⟨π₂.comp π₁, ?_⟩
      have hπ₂' : ∑ i : Fin n, (finrank K ((S i).map π₁) + 1 - k) ≤
          (r + 1) * ∑ i : Fin n, (finrank K ((S i).map (π₂.comp π₁)) + 1 - k) := by
        have hsum_eq :
            ∑ i : Fin n, (finrank K (((S i).map π₁).map π₂) + 1 - k) =
            ∑ i : Fin n, (finrank K ((S i).map (π₂.comp π₁)) + 1 - k) :=
          Finset.sum_congr rfl fun i _ => by rw [Submodule.map_comp]
        rwa [hsum_eq] at hπ₂
      have hstep : (r + 1) * ∑ i : Fin n, (finrank K (S i) + 1 - k) ≤
          (r + 1) * ((r + 2) * ∑ i : Fin n, (finrank K ((S i).map (π₂.comp π₁)) + 1 - k)) := by
        have h1 : k + r - k + 1 = r + 1 := by omega
        have h2 : k + r - k + 2 = r + 2 := by omega
        rw [h1, h2] at hπ₁
        calc (r + 1) * ∑ i : Fin n, (finrank K (S i) + 1 - k)
            ≤ (r + 2) * ∑ i : Fin n, (finrank K ((S i).map π₁) + 1 - k) := hπ₁
          _ ≤ (r + 2) * ((r + 1) * ∑ i : Fin n, (finrank K ((S i).map (π₂.comp π₁)) + 1 - k)) :=
                Nat.mul_le_mul_left (r + 2) hπ₂'
          _ = (r + 1) * ((r + 2) * ∑ i : Fin n, (finrank K ((S i).map (π₂.comp π₁)) + 1 - k)) := by ring
      exact Nat.le_of_mul_le_mul_left hstep (Nat.succ_pos r)

/-- **`[FLAGSHIP — EXACT POINTWISE-SHARP RECTANGULAR EXTRACTION OVER EVERY FIELD K]`:**
Removes Strassen's large-field restriction completely: for **EVERY field `K`** (finite or infinite,
any characteristic), `1 ≤ k ≤ d`, `p ≤ n`, and any `W ≤ Mat_{n × d}(K)` with
`n * d - finrank K W < (n - p + 1) * (d - k + 1)`:
there exist `P : Mat_{p × n}(K)`, `T : Mat_{d × k}(K)`, and
`Φ : Mat_{p × k}(K) →ₗ[K] Mat_{n × d}(K)` into `W` with **`P * Φ X * T = X` identically**! -/
theorem rect_row_filtration_sharp {K : Type*} [Field K] {n d k p : ℕ}
    (hk_pos : 1 ≤ k) (hk_le : k ≤ d) (hp_le : p ≤ n)
    (W : Submodule K (Matrix (Fin n) (Fin d) K))
    (hcodim : n * d - finrank K W < (n - p + 1) * (d - k + 1)) :
    ∃ (P : Matrix (Fin p) (Fin n) K)
      (T : Matrix (Fin d) (Fin k) K)
      (Φ : Matrix (Fin p) (Fin k) K →ₗ[K] Matrix (Fin n) (Fin d) K),
      (∀ X, Φ X ∈ W) ∧
      (∀ X, P * Φ X * T = X) := by
  classical
  by_cases hp0 : p = 0
  · subst hp0
    exact ⟨0, 0, 0, fun _ => W.zero_mem, fun X => by ext i j; exact Fin.elim0 i⟩
  · have hp_pos : 1 ≤ p := by omega
    have hdk : k + (d - k) = d := Nat.add_sub_cancel' hk_le
    let eCast : (Fin d → K) ≃ₗ[K] (Fin (k + (d - k)) → K) :=
      finEquivOfFinrankEq (by rw [Module.finrank_fin_fun]; exact hdk.symm)
    obtain ⟨π₀, hπ₀⟩ :=
      exists_linMap_to_fin_k_weight (d - k) (fun i => (rowFiltPivotSpace W i).map eCast.toLinearMap)
    let π : (Fin d → K) →ₗ[K] (Fin k → K) := π₀.comp eCast.toLinearMap
    have hπ : ∑ i : Fin n, (finrank K (rowFiltPivotSpace W i) + 1 - k) ≤
        (d - k + 1) * ∑ i : Fin n, (finrank K ((rowFiltPivotSpace W i).map π) + 1 - k) := by
      have hLHS : ∑ i : Fin n, (finrank K ((rowFiltPivotSpace W i).map eCast.toLinearMap) + 1 - k) =
          ∑ i : Fin n, (finrank K (rowFiltPivotSpace W i) + 1 - k) :=
        Finset.sum_congr rfl fun i _ => by rw [eCast.finrank_map_eq]
      have hRHS :
          ∑ i : Fin n, (finrank K (((rowFiltPivotSpace W i).map eCast.toLinearMap).map π₀) + 1 - k) =
          ∑ i : Fin n, (finrank K ((rowFiltPivotSpace W i).map π) + 1 - k) :=
        Finset.sum_congr rfl fun i _ => by rw [← Submodule.map_comp]
      rwa [hLHS, hRHS] at hπ₀
    -- Represent `π : (Fin d → K) →ₗ (Fin k → K)` by matrix `T : Mat_{d × k}(K)`.
    let T : Matrix (Fin d) (Fin k) K := Matrix.of fun j r => π (Pi.single j 1) r
    have hπ_eq : ∀ (v : Fin d → K) (r : Fin k), π v r = dotProduct v (fun j => T j r) := by
      intro v r
      have hv : v = ∑ j : Fin d, v j • Pi.single j (1 : K) := by
        ext j'; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv, map_sum]
      simp [Finset.sum_apply, map_smul, dotProduct, T]
    have hrange_eq : ∀ i : Fin n,
        LinearMap.range (rowFiltEvalT W T i) = (rowFiltPivotSpace W i).map π := by
      intro i
      ext y
      simp only [LinearMap.mem_range, Submodule.mem_map]
      constructor
      · rintro ⟨⟨v, hv⟩, rfl⟩
        exact ⟨v, hv, funext fun r => hπ_eq v r⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨⟨v, hv⟩, funext fun r => (hπ_eq v r).symm⟩
    let goodSet : Finset (Fin n) :=
      Finset.univ.filter fun i : Fin n => Function.Surjective (rowFiltEvalT W T i)
    have hsum_good :
        ∑ i : Fin n, (finrank K ((rowFiltPivotSpace W i).map π) + 1 - k) = goodSet.card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hle_k : finrank K ((rowFiltPivotSpace W i).map π) ≤ k := by
        have h1 := Submodule.finrank_le ((rowFiltPivotSpace W i).map π)
        rwa [Module.finrank_fin_fun] at h1
      by_cases hsurj : Function.Surjective (rowFiltEvalT W T i)
      · have htop : (rowFiltPivotSpace W i).map π = ⊤ := by
          rw [← hrange_eq i]; exact LinearMap.range_eq_top.mpr hsurj
        have hdim_k : finrank K ((rowFiltPivotSpace W i).map π) = k := by
          rw [htop, finrank_top, Module.finrank_fin_fun]
        simp only [hsurj, ↓reduceIte, hdim_k]; omega
      · have hlt_k : finrank K ((rowFiltPivotSpace W i).map π) < k := by
          by_contra hge
          have heq_k : finrank K ((rowFiltPivotSpace W i).map π) = k := by omega
          have htop : (rowFiltPivotSpace W i).map π = ⊤ :=
            Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact heq_k)
          rw [← hrange_eq i, LinearMap.range_eq_top] at htop
          exact hsurj htop
        simp only [hsurj, ↓reduceIte]; omega
    rw [hsum_good] at hπ
    -- Connect `finrank K W = ∑ finrank (S i)` to `goodSet.card`
    have hW_bound : finrank K W ≤ (d - k + 1) * goodSet.card + n * (k - 1) := by
      have h1 : finrank K W ≤
          (∑ i : Fin n, (finrank K (rowFiltPivotSpace W i) + 1 - k)) + n * (k - 1) := by
        rw [← sum_finrank_rowFiltPivotSpace W]
        calc ∑ i : Fin n, finrank K (rowFiltPivotSpace W i)
            ≤ ∑ i : Fin n, ((finrank K (rowFiltPivotSpace W i) + 1 - k) + (k - 1)) :=
              Finset.sum_le_sum fun i _ => by omega
          _ = (∑ i : Fin n, (finrank K (rowFiltPivotSpace W i) + 1 - k)) + n * (k - 1) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                smul_eq_mul]
      omega
    have hW_le : finrank K W ≤ n * d := by
      have h1 := Submodule.finrank_le W
      rwa [finrank_matrix_fin] at h1
    have hnd_id : (n - p + 1) * (d - k + 1) + (p - 1) * (d - k + 1) + n * (k - 1) = n * d := by
      have hn_split : (n - p + 1) + (p - 1) = n := by omega
      have hd_split : (d - k + 1) + (k - 1) = d := by omega
      calc (n - p + 1) * (d - k + 1) + (p - 1) * (d - k + 1) + n * (k - 1)
          = ((n - p + 1) + (p - 1)) * (d - k + 1) + n * (k - 1) := by rw [← add_mul]
        _ = n * (d - k + 1) + n * (k - 1) := by rw [hn_split]
        _ = n * ((d - k + 1) + (k - 1)) := by rw [← mul_add]
        _ = n * d := by rw [hd_split]
    have hlt_mul : (d - k + 1) * (p - 1) < (d - k + 1) * goodSet.card := by
      have h1 : (p - 1) * (d - k + 1) < (d - k + 1) * goodSet.card := by omega
      rwa [mul_comm] at h1
    have hcard_ge : p ≤ goodSet.card := by
      have hlt : p - 1 < goodSet.card := Nat.lt_of_mul_lt_mul_left hlt_mul
      omega
    obtain ⟨P, Φ, hΦW, hPΦT⟩ := row_filtration_backsub_of_good_T W T goodSet
      (fun i hi => (Finset.mem_filter.mp hi).2) hcard_ge
    exact ⟨P, T, Φ, hΦW, hPΦT⟩

end RectRowFiltration

/-! ## Section 3: `[HEADLINE]` Two-Stage Cascaded Polarized `MM_{p, k, q}` Extraction Up to `h < n²` -/

section CascadedPolarizedExtraction

/-- **`[HEADLINE — CLOSING THE POLARIZED MM_n GAP ALL THE WAY TO h < n² OVER EVERY FIELD K!]`:**
Over **EVERY field `K`** (finite or infinite, any characteristic), for **EVERY** rational
`num / den < 1` (`0 < den`, `num < den`), every `n` with `8 * den ≤ (den - num) * n`, and
**EVERY** subspace `V ≤ Mat_n(K) × Mat_n(K)` of codimension `≤ h` with `den * h ≤ num * n²`:
two-stage cascaded row-filtration factorization extracts exact polarized rectangular
`MM_{p, k, q}` inside `V` with **`p, k, q ≥ ((den - num) * n) / (8 * den)`** (`≥ 1`, `= Ω(n)`):
- `∀ X Y, (ΦA X + Λ (ΦB Y), ΦB Y) ∈ V`, AND
- `∀ X Y, P * (ΦA X * ΦB Y) * Q = X * Y` identically! -/
theorem polarized_cascaded_extraction_to_nsq {K : Type*} [Field K] {num den n h : ℕ}
    (hden : 0 < den) (hnd : num < den)
    (hn_large : 8 * den ≤ (den - num) * n)
    (V : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K))
    (hcodim : (n * n + n * n) - finrank K V ≤ h)
    (hfrac : den * h ≤ num * (n * n)) :
    let c := ((den - num) * n) / (8 * den)
    ∃ (p k q : ℕ)
      (ΦA : Matrix (Fin p) (Fin k) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (ΦB : Matrix (Fin k) (Fin q) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (Λ : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (P : Matrix (Fin p) (Fin n) K)
      (Q : Matrix (Fin n) (Fin q) K),
      c ≤ p ∧ c ≤ k ∧ c ≤ q ∧
      (∀ X Y, (ΦA X + Λ (ΦB Y), ΦB Y) ∈ V) ∧
      (∀ X Y, P * (ΦA X * ΦB Y) * Q = X * Y) := by
  intro c
  set δ : ℕ := den - num with hδ_def
  have hδ_pos : 0 < δ := by omega
  have hnum_add_δ : num + δ = den := Nat.add_sub_cancel' (le_of_lt hnd)
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    rw [hn0, mul_zero] at hn_large
    omega
  -- Step 1: Dual-free Rank-Nullity split `V_A, V_B, Λ` with `h_A + h_B = codim V ≤ h`.
  obtain ⟨V_A, V_B, Λ, hsum_dim, hVA_mem, hVB_mem⟩ := polarized_rank_nullity_split V
  have hVA_le : finrank K V_A ≤ n * n := by
    have h1 := Submodule.finrank_le V_A
    rwa [finrank_matrix_fin] at h1
  have hVB_le : finrank K V_B ≤ n * n := by
    have h1 := Submodule.finrank_le V_B
    rwa [finrank_matrix_fin] at h1
  set h_A : ℕ := n * n - finrank K V_A
  set h_B : ℕ := n * n - finrank K V_B
  have hh_sum : h_A + h_B ≤ h := by omega
  have hh_frac : den * (h_A + h_B) ≤ num * (n * n) :=
    le_trans (Nat.mul_le_mul_left den hh_sum) hfrac
  -- Step 2: Intermediate width `k' := (2 * den * h_B + δ * n²) / (2 * den * n)` & dimensions.
  let k' : ℕ := (2 * den * h_B + δ * (n * n)) / (2 * den * n)
  let p : ℕ := (δ * n) / (4 * den)
  let k'' : ℕ := (δ * n) / (8 * den)
  let q : ℕ := (δ * n) / (8 * den)
  have h2dn_pos : 0 < 2 * den * n := by positivity
  have hk'_pos : 0 < k' := by
    dsimp only [k']
    rw [Nat.div_pos_iff]
    refine ⟨h2dn_pos, ?_⟩
    have h1 : 2 * den * n ≤ δ * (n * n) := by nlinarith
    omega
  have hk'_le_n : k' ≤ n := by
    dsimp only [k']
    rw [Nat.div_le_iff_le_mul_add_pred h2dn_pos]
    have h1 : 2 * den * h_B ≤ 2 * num * (n * n) := by nlinarith
    have h2 : 2 * num * (n * n) + δ * (n * n) ≤ 2 * den * n * n := by nlinarith
    omega
  have hp_pos : 0 < p := by
    dsimp only [p]
    rw [Nat.div_pos_iff]
    exact ⟨by positivity, by omega⟩
  have hc_le_p : c ≤ p := by
    dsimp only [c, p]
    rw [← hδ_def, Nat.le_div_iff_mul_le (by positivity)]
    have h1 : 8 * den * ((δ * n) / (8 * den)) ≤ δ * n := Nat.mul_div_le _ _
    calc (δ * n) / (8 * den) * (4 * den)
        ≤ (δ * n) / (8 * den) * (8 * den) := Nat.mul_le_mul_left _ (by omega)
      _ = 8 * den * ((δ * n) / (8 * den)) := mul_comm _ _
      _ ≤ δ * n := h1
  -- Stage 1 budget: `n * k' + 2 * p * n ≤ finrank K V_A`.
  have hstage1_dim : n * k' + 2 * p * n ≤ finrank K V_A := by
    have hk'_mul : 2 * den * n * k' ≤ 2 * den * h_B + δ * (n * n) := Nat.mul_div_le _ _
    have hp_mul : 4 * den * p ≤ δ * n := Nat.mul_div_le _ _
    have h2 : 2 * den * (n * k' + 2 * p * n + h_A) ≤ 2 * den * (n * n) := by nlinarith
    have h3 : n * k' + 2 * p * n + h_A ≤ n * n :=
      Nat.le_of_mul_le_mul_left h2 (by positivity)
    omega
  -- Stage 1: Rectangular row-filtration back-substitution on `V_A ≤ Mat_{n × n}(K)`!
  obtain ⟨P, T, Φ_A, hΦA_in, hPΦAT⟩ := rect_row_filtration_backsub hn_pos V_A hstage1_dim
  -- Automatic full column rank of `T` ⇒ `mulT : C ↦ T * C` is injective!
  let mulT : Matrix (Fin k') (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun C => T * C
      map_add' := fun C₁ C₂ => Matrix.mul_add T C₁ C₂
      map_smul' := fun s C => Matrix.mul_smul T s C }
  have hmulT_inj : Function.Injective mulT := by
    rw [injective_iff_map_eq_zero]
    intro C hTC
    change T * C = 0 at hTC
    ext r j
    let i₀ : Fin p := ⟨0, hp_pos⟩
    let Z : Matrix (Fin p) (Fin k') K := Matrix.single i₀ r (1 : K)
    have hZC0 : Z * C = 0 := by
      calc Z * C = (P * Φ_A Z * T) * C := by rw [hPΦAT Z]
        _ = P * Φ_A Z * (T * C) := by simp [Matrix.mul_assoc]
        _ = 0 := by rw [hTC, Matrix.mul_zero]
    have hent : (Z * C) i₀ j = C r j := by
      rw [Matrix.mul_apply, Finset.sum_eq_single r]
      · simp [Z, Matrix.single]
      · intro r' _ hne; simp [Z, Matrix.single, hne.symm]
      · intro hm; exact absurd (Finset.mem_univ r) hm
    rw [← hent, hZC0]; rfl
  -- Step 3: Pull back `V_B` along `mulT` and transpose to `W_Cᵀ ≤ Mat_{n × k'}(K)`.
  let W_C : Submodule K (Matrix (Fin k') (Fin n) K) := V_B.comap mulT
  have hWC_dim : k' * n ≤ finrank K W_C + h_B := by
    let fWC : W_C →ₗ[K] ↥(V_B ⊓ LinearMap.range mulT) :=
      { toFun := fun C => ⟨mulT C.1, C.2, C.1, rfl⟩
        map_add' := fun _ _ => Subtype.ext (map_add mulT _ _)
        map_smul' := fun s _ => Subtype.ext (map_smul mulT s _) }
    let eWC : W_C ≃ₗ[K] ↥(V_B ⊓ LinearMap.range mulT) :=
      LinearEquiv.ofBijective fWC
        ⟨fun C₁ C₂ h => Subtype.ext (hmulT_inj (congrArg Subtype.val h)),
         fun ⟨M, hMVB, C, hCM⟩ => ⟨⟨C, by change mulT C ∈ V_B; rwa [hCM]⟩, Subtype.ext hCM⟩⟩
    have hrange_dim : finrank K (LinearMap.range mulT) = k' * n := by
      rw [LinearMap.finrank_range_of_inj hmulT_inj, finrank_matrix_fin]
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq V_B (LinearMap.range mulT)
    have hsup_le : finrank K ↥(V_B ⊔ LinearMap.range mulT) ≤ n * n := by
      have h1 := Submodule.finrank_le (V_B ⊔ LinearMap.range mulT)
      rwa [finrank_matrix_fin] at h1
    rw [hrange_dim, ← eWC.finrank_eq] at hsup
    omega
  let transpEquiv : Matrix (Fin k') (Fin n) K ≃ₗ[K] Matrix (Fin n) (Fin k') K :=
    { toFun := fun C => Cᵀ
      invFun := fun M => Mᵀ
      map_add' := fun _ _ => Matrix.transpose_add _ _
      map_smul' := fun _ _ => Matrix.transpose_smul _ _
      left_inv := fun _ => Matrix.transpose_transpose _
      right_inv := fun _ => Matrix.transpose_transpose _ }
  let W_CT : Submodule K (Matrix (Fin n) (Fin k') K) := W_C.map transpEquiv.toLinearMap
  have hWCT_dim : finrank K W_CT = finrank K W_C := transpEquiv.finrank_map_eq W_C
  -- Stage 2 budget: `n * k'' + 2 * q * k' ≤ finrank K W_CT`.
  have hstage2_dim : n * k'' + 2 * q * k' ≤ finrank K W_CT := by
    have hk'_gt : 2 * den * h_B + δ * (n * n) < 2 * den * n * (k' + 1) := by
      dsimp only [k']
      exact Nat.lt_mul_div_succ (2 * den * h_B + δ * (n * n)) h2dn_pos
    have h2dn_k : 2 * den * n * k' ≤ 2 * den * finrank K W_CT + 2 * den * h_B := by
      have h1 := Nat.mul_le_mul_left (2 * den) hWC_dim
      rw [← hWCT_dim, mul_add] at h1
      calc 2 * den * n * k' = 2 * den * (k' * n) := by ring
        _ ≤ 2 * den * finrank K W_CT + 2 * den * h_B := h1
    have hWCT_ge : δ * (n * n) ≤ 2 * den * finrank K W_CT + 2 * den * n := by
      have hsplit : 2 * den * n * (k' + 1) = 2 * den * n * k' + 2 * den * n := by ring
      omega
    have h8dn : 8 * den * n ≤ δ * (n * n) := by
      calc 8 * den * n ≤ (δ * n) * n := Nat.mul_le_mul_right n hn_large
        _ = δ * (n * n) := by ring
    have h3δ : 3 * (δ * (n * n)) ≤ 8 * den * finrank K W_CT := by
      have h4 := Nat.mul_le_mul_left 4 hWCT_ge
      have h4a : 4 * (2 * den * finrank K W_CT + 2 * den * n) =
          8 * den * finrank K W_CT + 8 * den * n := by ring
      omega
    have hk''_mul : 8 * den * k'' * n ≤ δ * (n * n) := by
      calc 8 * den * k'' * n ≤ (δ * n) * n := Nat.mul_le_mul_right n (Nat.mul_div_le _ _)
        _ = δ * (n * n) := by ring
    have hq_mul : 8 * den * q * n ≤ δ * (n * n) := by
      calc 8 * den * q * n ≤ (δ * n) * n := Nat.mul_le_mul_right n (Nat.mul_div_le _ _)
        _ = δ * (n * n) := by ring
    have hle_n : n * k'' + 2 * q * k' ≤ n * k'' + 2 * q * n :=
      Nat.add_le_add_left (Nat.mul_le_mul_left (2 * q) hk'_le_n) _
    have h8 : 8 * den * (n * k'' + 2 * q * k') ≤ 8 * den * finrank K W_CT := by
      calc 8 * den * (n * k'' + 2 * q * k')
          ≤ 8 * den * (n * k'' + 2 * q * n) := Nat.mul_le_mul_left _ hle_n
        _ = 8 * den * k'' * n + 2 * (8 * den * q * n) := by ring
        _ ≤ δ * (n * n) + 2 * (δ * (n * n)) := by omega
        _ = 3 * (δ * (n * n)) := by ring
        _ ≤ 8 * den * finrank K W_CT := h3δ
    exact Nat.le_of_mul_le_mul_left h8 (by positivity)
  -- Stage 2: Rectangular row-filtration back-substitution on `W_CT ≤ Mat_{n × k'}(K)`!
  obtain ⟨QT, MLT, Ψ_CT, hΨCT_in, hQTΨMLT⟩ := rect_row_filtration_backsub hk'_pos W_CT hstage2_dim
  -- Step 4: Transpose Stage 2 outputs and assemble exact polarized `MM_{p, k'', q}` extraction!
  let Q : Matrix (Fin n) (Fin q) K := QTᵀ
  let M_left : Matrix (Fin k'') (Fin k') K := MLTᵀ
  let Ψ_C : Matrix (Fin k'') (Fin q) K →ₗ[K] Matrix (Fin k') (Fin n) K :=
    { toFun := fun Y => (Ψ_CT Yᵀ)ᵀ
      map_add' := fun Y₁ Y₂ => by rw [Matrix.transpose_add, map_add, Matrix.transpose_add]
      map_smul' := fun s Y => by rw [Matrix.transpose_smul, map_smul, Matrix.transpose_smul]; rfl }
  have hΨC_in_WC : ∀ Y, Ψ_C Y ∈ W_C := fun Y => by
    rcases hΨCT_in Yᵀ with ⟨C, hC, hCT⟩
    have heq : Ψ_C Y = C := by
      change (Ψ_CT Yᵀ)ᵀ = C
      rw [← hCT]
      exact Matrix.transpose_transpose C
    rwa [heq]
  have hMΨQ : ∀ Y, M_left * Ψ_C Y * Q = Y := fun Y => by
    calc M_left * Ψ_C Y * Q
        = MLTᵀ * (Ψ_CT Yᵀ)ᵀ * QTᵀ := rfl
      _ = (QT * (Ψ_CT Yᵀ * MLT))ᵀ := by
            rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (QT * Ψ_CT Yᵀ * MLT)ᵀ := by rw [Matrix.mul_assoc]
      _ = (Yᵀ)ᵀ := by rw [hQTΨMLT Yᵀ]
      _ = Y := Matrix.transpose_transpose Y
  let ΦA' : Matrix (Fin p) (Fin k'') K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun X => Φ_A (X * M_left)
      map_add' := fun X₁ X₂ => by rw [Matrix.add_mul, map_add]
      map_smul' := fun s X => by rw [Matrix.smul_mul, map_smul]; rfl }
  let ΦB' : Matrix (Fin k'') (Fin q) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun Y => T * Ψ_C Y
      map_add' := fun Y₁ Y₂ => by rw [map_add, Matrix.mul_add]
      map_smul' := fun s Y => by rw [map_smul, Matrix.mul_smul]; rfl }
  refine ⟨p, k'', q, ΦA', ΦB', Λ, P, Q, hc_le_p, le_refl c, le_refl c, fun X Y => ?_, fun X Y => ?_⟩
  · have hA : (ΦA' X, (0 : Matrix (Fin n) (Fin n) K)) ∈ V := hVA_mem (ΦA' X) (hΦA_in (X * M_left))
    have hB : (Λ (ΦB' Y), ΦB' Y) ∈ V := hVB_mem (ΦB' Y) (hΨC_in_WC Y)
    have hadd := V.add_mem hA hB
    simpa only [Prod.mk_add_mk, zero_add] using hadd
  · calc P * (ΦA' X * ΦB' Y) * Q
        = P * (Φ_A (X * M_left) * (T * Ψ_C Y)) * Q := rfl
      _ = (P * Φ_A (X * M_left) * T) * (Ψ_C Y * Q) := by simp [Matrix.mul_assoc]
      _ = (X * M_left) * (Ψ_C Y * Q) := by rw [hPΦAT (X * M_left)]
      _ = X * (M_left * Ψ_C Y * Q) := by simp [Matrix.mul_assoc]
      _ = X * Y := by rw [hMΨQ Y]

/-- **Single-Stage Pure-`A` Extraction Up to `h_A < n²` Over Every Field `K`:**
On a pure-`A` subspace `V_A × ⊤` with `den * codim V_A ≤ num * n²` (`4 * den ≤ (den - num) * n`),
a single application of `rect_row_filtration_backsub` extracts `MM_{p, k, n}` preserving the
full third dimension `q = n` with `p, k ≥ ((den - num) * n) / (4 * den)`! -/
theorem polarized_pureA_to_nsq_any_field {K : Type*} [Field K] {num den n h_A : ℕ}
    (hden : 0 < den) (hnd : num < den)
    (hn_large : 4 * den ≤ (den - num) * n)
    (V_A : Submodule K (Matrix (Fin n) (Fin n) K))
    (hcodim : n * n - finrank K V_A ≤ h_A)
    (hfrac : den * h_A ≤ num * (n * n)) :
    let c := ((den - num) * n) / (4 * den)
    ∃ (p k : ℕ)
      (ΦA : Matrix (Fin p) (Fin k) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (ΦB : Matrix (Fin k) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (P : Matrix (Fin p) (Fin n) K),
      c ≤ p ∧ c ≤ k ∧
      (∀ X, ΦA X ∈ V_A) ∧
      (∀ X Y, P * (ΦA X * ΦB Y) = X * Y) := by
  intro c
  set δ : ℕ := den - num with hδ_def
  have hnum_add_δ : num + δ = den := Nat.add_sub_cancel' (le_of_lt hnd)
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    rw [hn0, mul_zero] at hn_large
    omega
  let p : ℕ := c
  let k : ℕ := (δ * n) / (2 * den)
  have hVA_le : finrank K V_A ≤ n * n := by
    have h1 := Submodule.finrank_le V_A
    rwa [finrank_matrix_fin] at h1
  have hdim : n * k + 2 * p * n ≤ finrank K V_A := by
    have hp_mul : 4 * den * p ≤ δ * n := Nat.mul_div_le _ _
    have hk_mul : 2 * den * k ≤ δ * n := Nat.mul_div_le _ _
    have h1 : den * (n * k + 2 * p * n + h_A) ≤ den * (n * n) := by nlinarith
    have h2 : n * k + 2 * p * n + h_A ≤ n * n := Nat.le_of_mul_le_mul_left h1 hden
    omega
  obtain ⟨P, T, ΦA, hΦA_mem, hPΦAT⟩ := rect_row_filtration_backsub hn_pos V_A hdim
  let ΦB : Matrix (Fin k) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun Y => T * Y
      map_add' := fun _ _ => Matrix.mul_add _ _ _
      map_smul' := fun _ _ => Matrix.mul_smul _ _ _ }
  refine ⟨p, k, ΦA, ΦB, P, le_refl c, ?_, hΦA_mem, fun X Y => ?_⟩
  · dsimp only [c, k]
    rw [← hδ_def, Nat.le_div_iff_mul_le (by positivity)]
    have h1 : 4 * den * ((δ * n) / (4 * den)) ≤ δ * n := Nat.mul_div_le _ _
    calc (δ * n) / (4 * den) * (2 * den)
        ≤ (δ * n) / (4 * den) * (4 * den) := Nat.mul_le_mul_left _ (by omega)
      _ = 4 * den * ((δ * n) / (4 * den)) := mul_comm _ _
      _ ≤ δ * n := h1
  · calc P * (ΦA X * ΦB Y) = P * (ΦA X * (T * Y)) := rfl
      _ = (P * ΦA X * T) * Y := by simp [Matrix.mul_assoc]
      _ = X * Y := by rw [hPΦAT X]

/-- **Arbitrary-Field Polarized Tensor-Rank Preservation All the Way to `h < n²`:**
Over **EVERY field `K`**, if the polarized matrix-multiplication bilinear form
`((A₁, B₁), (A₂, B₂)) ↦ A₁ * B₂ + A₂ * B₁` restricted to `V × V` (`den * codim V ≤ num * n²`)
admits a rank-`R` bilinear decomposition, then:
`R_K(MM_{p, k, q}) ≤ R` AND `R_K(MM_{p * k * q}) ≤ R^3` with `p, k, q ≥ ((den - num) * n) / (8 * den)`! -/
theorem polarized_cascaded_tensor_rank_lb_any_field {K : Type*} [Field K] {num den n h R : ℕ}
    (hden : 0 < den) (hnd : num < den)
    (hn_large : 8 * den ≤ (den - num) * n)
    (V : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K))
    (hcodim : (n * n + n * n) - finrank K V ≤ h)
    (hfrac : den * h ≤ num * (n * n))
    (u v : Fin R → (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K) →ₗ[K] K)
    (W : Fin R → Matrix (Fin n) (Fin n) K)
    (hdecomp : ∀ p₁ ∈ V, ∀ p₂ ∈ V,
      p₁.1 * p₂.2 + p₂.1 * p₁.2 = ∑ t : Fin R, (u t p₁ * v t p₂) • W t) :
    let c := ((den - num) * n) / (8 * den)
    ∃ p k q : ℕ, c ≤ p ∧ c ≤ k ∧ c ≤ q ∧
      mmRectTensorRank K p k q ≤ R ∧
      mmTensorRank K (p * k * q) ≤ R ^ 3 := by
  intro c
  obtain ⟨p, k, q, ΦA, ΦB, Λ, P, Q, hp, hk, hq, hMem, hEx⟩ :=
    polarized_cascaded_extraction_to_nsq hden hnd hn_large V hcodim hfrac
  have hA_mem : ∀ X : Matrix (Fin p) (Fin k) K, (ΦA X, (0 : Matrix (Fin n) (Fin n) K)) ∈ V := by
    intro X
    simpa [map_zero] using hMem X 0
  have hB_mem : ∀ Y : Matrix (Fin k) (Fin q) K, (Λ (ΦB Y), ΦB Y) ∈ V := by
    intro Y
    simpa [map_zero] using hMem 0 Y
  have hrect : mmRectTensorRank K p k q ≤ R :=
    mmRectTensorRank_le_of_decomp
      { U := fun t a b => u t (ΦA (Matrix.single a b 1), 0)
        V := fun t c' d => v t (Λ (ΦB (Matrix.single c' d 1)), ΦB (Matrix.single c' d 1))
        W := fun t i j => (P * W t * Q) i j
        spec := fun i j a b c' d => by
          let X : Matrix (Fin p) (Fin k) K := Matrix.single a b 1
          let Y : Matrix (Fin k) (Fin q) K := Matrix.single c' d 1
          have h1 := hdecomp (ΦA X, 0) (hA_mem X) (Λ (ΦB Y), ΦB Y) (hB_mem Y)
          simp only [Matrix.mul_zero, add_zero] at h1
          have hPQ : P * (ΦA X * ΦB Y) * Q =
              ∑ t : Fin R, (u t (ΦA X, 0) * v t (Λ (ΦB Y), ΦB Y)) • (P * W t * Q) := by
            rw [h1, Matrix.mul_sum, Matrix.sum_mul]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Matrix.mul_smul, Matrix.smul_mul]
          rw [hEx X Y] at hPQ
          have hent := congrArg (fun M : Matrix (Fin p) (Fin q) K => M i j) hPQ.symm
          simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hent
          rw [hent, Matrix.mul_apply]
          by_cases hcond : i = a ∧ b = c' ∧ d = j
          · rcases hcond with ⟨rfl, rfl, rfl⟩
            simp only [and_self, ↓reduceIte]
            rw [Finset.sum_eq_single b]
            · simp [X, Y, Matrix.single]
            · intro r _ hrb; simp [X, Y, Matrix.single, hrb.symm]
            · intro hm; exact absurd (Finset.mem_univ b) hm
          · simp only [hcond, ↓reduceIte]
            refine Finset.sum_eq_zero fun r _ => ?_
            simp only [X, Y, Matrix.single, Matrix.of_apply]
            by_cases h1' : a = i ∧ b = r
            · by_cases h2' : c' = r ∧ d = j
              · exact absurd ⟨h1'.1.symm, h1'.2.trans h2'.1.symm, h2'.2⟩ hcond
              · simp [h2']
            · simp [h1'] }
  exact ⟨p, k, q, hp, hk, hq, hrect,
    le_trans (mmTensorRank_cube_le_rect K p k q) (Nat.pow_le_pow_left hrect 3)⟩

/-- **`[FLAGSHIP — EXACT POINTWISE-SHARP SQUARE POLARIZED EXTRACTION c = n - ⌊√h⌋ OVER EVERY FIELD K]`:**
Over **EVERY field `K`** (finite or infinite, any characteristic), for EVERY `n, h : ℕ` and EVERY
subspace `V ≤ Mat_n(K) × Mat_n(K)` with `(n * n + n * n) - finrank K V ≤ h`, directly extracts
exact **square** polarized `MM_{c, c, c}` inside `V` with **`c = n - Nat.sqrt h`** —
ZERO `ε`-loss, ZERO `n ≥ N₀` threshold, matching `polarized_sharp_square_obstruction` on the nose! -/
theorem polarized_sharp_square_extraction {K : Type*} [Field K] {n h : ℕ}
    (V : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K))
    (hcodim : (n * n + n * n) - finrank K V ≤ h) :
    let c := n - Nat.sqrt h
    ∃ (ΦA : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (ΦB : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (Λ : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (P : Matrix (Fin c) (Fin n) K)
      (Q : Matrix (Fin n) (Fin c) K),
      (∀ X Y, (ΦA X + Λ (ΦB Y), ΦB Y) ∈ V) ∧
      (∀ X Y, P * (ΦA X * ΦB Y) * Q = X * Y) := by
  intro c
  by_cases hc0 : c = 0
  · refine ⟨0, 0, 0, 0, 0, fun _ _ => by simp only [LinearMap.zero_apply, add_zero]; exact V.zero_mem, fun X Y => ?_⟩
    ext i j
    exact Fin.elim0 (hc0 ▸ i)
  · have hc_pos : 1 ≤ c := by omega
    have hsqrt_lt : Nat.sqrt h < n := by omega
    let D : ℕ := Nat.sqrt h + 1
    have hD_pos : 0 < D := Nat.succ_pos _
    have hD_le_n : D ≤ n := hsqrt_lt
    have hh_lt_DD : h < D * D := Nat.lt_succ_sqrt h
    have hnc1 : n - c + 1 = D := by dsimp only [c, D]; omega
    -- Step 1: Dual-free Rank-Nullity split
    obtain ⟨V_A, V_B, Λ, hsum_dim, hVA_mem, hVB_mem⟩ := polarized_rank_nullity_split V
    have hVA_le : finrank K V_A ≤ n * n := by
      have h1 := Submodule.finrank_le V_A
      rwa [finrank_matrix_fin] at h1
    have hVB_le : finrank K V_B ≤ n * n := by
      have h1 := Submodule.finrank_le V_B
      rwa [finrank_matrix_fin] at h1
    set h_A : ℕ := n * n - finrank K V_A
    set h_B : ℕ := n * n - finrank K V_B
    have hh_sum : h_A + h_B ≤ h := by omega
    -- Step 2: Sharp width split `a := h_A / D`, `w := n - a`
    let a : ℕ := h_A / D
    let w : ℕ := n - a
    have ha_lt_D : a < D := Nat.div_lt_of_lt_mul (lt_of_le_of_lt (by omega : h_A ≤ h) hh_lt_DD)
    have hc_le_w : c ≤ w := by dsimp only [c, w]; omega
    have hw_pos : 1 ≤ w := le_trans hc_pos hc_le_w
    have hw_le_n : w ≤ n := Nat.sub_le n a
    have hc_le_n : c ≤ n := le_trans hc_le_w hw_le_n
    -- Stage 1 sharp budget: `h_A < (n - c + 1) * (n - w + 1) = D * (a + 1)`
    have hstage1 : n * n - finrank K V_A < (n - c + 1) * (n - w + 1) := by
      have hnw1 : n - w + 1 = a + 1 := by dsimp only [w]; omega
      rw [hnc1, hnw1]
      exact Nat.lt_mul_div_succ h_A hD_pos
    obtain ⟨P, T, Φ_A, hΦA_in, hPΦAT⟩ :=
      rect_row_filtration_sharp hw_pos hw_le_n hc_le_n V_A hstage1
    -- Automatic full column rank of `T` (`1 ≤ c` ⇒ `mulT : C ↦ T * C` injective!)
    let mulT : Matrix (Fin w) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
      { toFun := fun C => T * C
        map_add' := fun C₁ C₂ => Matrix.mul_add T C₁ C₂
        map_smul' := fun s C => Matrix.mul_smul T s C }
    have hmulT_inj : Function.Injective mulT := by
      rw [injective_iff_map_eq_zero]
      intro C hTC
      change T * C = 0 at hTC
      ext r j
      let i₀ : Fin c := ⟨0, hc_pos⟩
      let Z : Matrix (Fin c) (Fin w) K := Matrix.single i₀ r (1 : K)
      have hZC0 : Z * C = 0 := by
        calc Z * C = (P * Φ_A Z * T) * C := by rw [hPΦAT Z]
          _ = P * Φ_A Z * (T * C) := by simp [Matrix.mul_assoc]
          _ = 0 := by rw [hTC, Matrix.mul_zero]
      have hent : (Z * C) i₀ j = C r j := by
        rw [Matrix.mul_apply, Finset.sum_eq_single r]
        · simp [Z, Matrix.single]
        · intro r' _ hne; simp [Z, Matrix.single, hne.symm]
        · intro hm; exact absurd (Finset.mem_univ r) hm
      rw [← hent, hZC0]; rfl
    -- Step 3: Pull back `V_B` along `mulT` and transpose to `W_CT ≤ Mat_{n × w}(K)`
    let W_C : Submodule K (Matrix (Fin w) (Fin n) K) := V_B.comap mulT
    have hWC_dim : w * n ≤ finrank K W_C + h_B := by
      let fWC : W_C →ₗ[K] ↥(V_B ⊓ LinearMap.range mulT) :=
        { toFun := fun C => ⟨mulT C.1, C.2, C.1, rfl⟩
          map_add' := fun _ _ => Subtype.ext (map_add mulT _ _)
          map_smul' := fun s _ => Subtype.ext (map_smul mulT s _) }
      let eWC : W_C ≃ₗ[K] ↥(V_B ⊓ LinearMap.range mulT) :=
        LinearEquiv.ofBijective fWC
          ⟨fun C₁ C₂ h => Subtype.ext (hmulT_inj (congrArg Subtype.val h)),
           fun ⟨M, hMVB, C, hCM⟩ => ⟨⟨C, by change mulT C ∈ V_B; rwa [hCM]⟩, Subtype.ext hCM⟩⟩
      have hrange_dim : finrank K (LinearMap.range mulT) = w * n := by
        rw [LinearMap.finrank_range_of_inj hmulT_inj, finrank_matrix_fin]
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq V_B (LinearMap.range mulT)
      have hsup_le : finrank K ↥(V_B ⊔ LinearMap.range mulT) ≤ n * n := by
        have h1 := Submodule.finrank_le (V_B ⊔ LinearMap.range mulT)
        rwa [finrank_matrix_fin] at h1
      rw [hrange_dim, ← eWC.finrank_eq] at hsup
      omega
    let transpEquiv : Matrix (Fin w) (Fin n) K ≃ₗ[K] Matrix (Fin n) (Fin w) K :=
      { toFun := fun C => Cᵀ
        invFun := fun M => Mᵀ
        map_add' := fun _ _ => Matrix.transpose_add _ _
        map_smul' := fun _ _ => Matrix.transpose_smul _ _
        left_inv := fun _ => Matrix.transpose_transpose _
        right_inv := fun _ => Matrix.transpose_transpose _ }
    let W_CT : Submodule K (Matrix (Fin n) (Fin w) K) := W_C.map transpEquiv.toLinearMap
    have hWCT_dim : finrank K W_CT = finrank K W_C := transpEquiv.finrank_map_eq W_C
    -- Stage 2 sharp budget: `n * w - finrank K W_CT ≤ h_B < D * (D - a) = (n - c + 1) * (w - c + 1)`
    have hstage2 : n * w - finrank K W_CT < (n - c + 1) * (w - c + 1) := by
      have hwc1 : w - c + 1 = D - a := by dsimp only [c, w, D]; omega
      have hDa_le : D * a ≤ h_A := Nat.mul_div_le h_A D
      have hDD_split : D * a + D * (D - a) = D * D := by
        rw [← mul_add, Nat.add_sub_cancel' (le_of_lt ha_lt_D)]
      have hhB_lt : h_B < D * (D - a) := by omega
      have hcodim_WCT : n * w - finrank K W_CT ≤ h_B := by
        rw [hWCT_dim, mul_comm n w]; omega
      rw [hnc1, hwc1]
      exact lt_of_le_of_lt hcodim_WCT hhB_lt
    obtain ⟨QT, MLT, Ψ_CT, hΨCT_in, hQTΨMLT⟩ :=
      rect_row_filtration_sharp hc_pos hc_le_w hc_le_n W_CT hstage2
    -- Step 4: Transpose Stage 2 outputs and assemble exact square polarized `MM_{c, c, c}`
    let Q : Matrix (Fin n) (Fin c) K := QTᵀ
    let M_left : Matrix (Fin c) (Fin w) K := MLTᵀ
    let Ψ_C : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin w) (Fin n) K :=
      { toFun := fun Y => (Ψ_CT Yᵀ)ᵀ
        map_add' := fun Y₁ Y₂ => by rw [Matrix.transpose_add, map_add, Matrix.transpose_add]
        map_smul' := fun s Y => by rw [Matrix.transpose_smul, map_smul, Matrix.transpose_smul]; rfl }
    have hΨC_in_WC : ∀ Y, Ψ_C Y ∈ W_C := fun Y => by
      rcases hΨCT_in Yᵀ with ⟨C, hC, hCT⟩
      have heq : Ψ_C Y = C := by
        change (Ψ_CT Yᵀ)ᵀ = C
        rw [← hCT]
        exact Matrix.transpose_transpose C
      rwa [heq]
    have hMΨQ : ∀ Y, M_left * Ψ_C Y * Q = Y := fun Y => by
      calc M_left * Ψ_C Y * Q
          = MLTᵀ * (Ψ_CT Yᵀ)ᵀ * QTᵀ := rfl
        _ = (QT * (Ψ_CT Yᵀ * MLT))ᵀ := by
              rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = (QT * Ψ_CT Yᵀ * MLT)ᵀ := by rw [Matrix.mul_assoc]
        _ = (Yᵀ)ᵀ := by rw [hQTΨMLT Yᵀ]
        _ = Y := Matrix.transpose_transpose Y
    let ΦA' : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
      { toFun := fun X => Φ_A (X * M_left)
        map_add' := fun X₁ X₂ => by rw [Matrix.add_mul, map_add]
        map_smul' := fun s X => by rw [Matrix.smul_mul, map_smul]; rfl }
    let ΦB' : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
      { toFun := fun Y => T * Ψ_C Y
        map_add' := fun Y₁ Y₂ => by rw [map_add, Matrix.mul_add]
        map_smul' := fun s Y => by rw [map_smul, Matrix.mul_smul]; rfl }
    refine ⟨ΦA', ΦB', Λ, P, Q, fun X Y => ?_, fun X Y => ?_⟩
    · have hA : (ΦA' X, (0 : Matrix (Fin n) (Fin n) K)) ∈ V :=
        hVA_mem (ΦA' X) (hΦA_in (X * M_left))
      have hB : (Λ (ΦB' Y), ΦB' Y) ∈ V := hVB_mem (ΦB' Y) (hΨC_in_WC Y)
      simpa only [Prod.mk_add_mk, zero_add] using V.add_mem hA hB
    · calc P * (ΦA' X * ΦB' Y) * Q
          = P * (Φ_A (X * M_left) * (T * Ψ_C Y)) * Q := rfl
        _ = (P * Φ_A (X * M_left) * T) * (Ψ_C Y * Q) := by simp [Matrix.mul_assoc]
        _ = (X * M_left) * (Ψ_C Y * Q) := by rw [hPΦAT (X * M_left)]
        _ = X * (M_left * Ψ_C Y * Q) := by simp [Matrix.mul_assoc]
        _ = X * Y := by rw [hMΨQ Y]

/-- Pure-`ℕ` linear-scale bound: if `den * h ≤ num * n²` (`num < den`), then
`((den - num) * n) / (2 * den) ≤ n - Nat.sqrt h` unconditionally for ALL `n : ℕ`. -/
lemma sub_sqrt_ge_half_gap {num den n h : ℕ}
    (hden : 0 < den) (hnd : num < den) (hfrac : den * h ≤ num * (n * n)) :
    ((den - num) * n) / (2 * den) ≤ n - Nat.sqrt h := by
  set δ : ℕ := den - num
  set s : ℕ := (δ * n) / (2 * den)
  have hnum_add_δ : num + δ = den := Nat.add_sub_cancel' (le_of_lt hnd)
  have hs_mul : 2 * den * s ≤ δ * n := Nat.mul_div_le (δ * n) (2 * den)
  have hs_le_n : s ≤ n := by
    have h1 : 2 * den * s ≤ 2 * den * n := by
      have hδ_le : δ ≤ 2 * den := by omega
      calc 2 * den * s ≤ δ * n := hs_mul
        _ ≤ (2 * den) * n := Nat.mul_le_mul_right n hδ_le
    exact Nat.le_of_mul_le_mul_left h1 (by positivity)
  have hlin : (den + num) * n ≤ 2 * den * (n - s) := by
    have hmul_sub : 2 * den * (n - s) + 2 * den * s = 2 * den * n := by
      rw [← mul_add, Nat.sub_add_cancel hs_le_n]
    have hdn : (den + num) * n + δ * n = 2 * den * n := by
      calc (den + num) * n + δ * n = (den + (num + δ)) * n := by ring
        _ = (den + den) * n := by rw [hnum_add_δ]
        _ = 2 * den * n := by ring
    omega
  have hsq : (2 * den) * (2 * den) * h ≤ (2 * den) * (2 * den) * ((n - s) * (n - s)) := by
    have h1 : (2 * den) * (2 * den) * h ≤ 4 * den * num * (n * n) := by
      calc (2 * den) * (2 * den) * h = 4 * den * (den * h) := by ring
        _ ≤ 4 * den * (num * (n * n)) := Nat.mul_le_mul_left (4 * den) hfrac
        _ = 4 * den * num * (n * n) := by ring
    have h2 : 4 * den * num ≤ (den + num) * (den + num) := by
      have hsq_diff : (den + num) * (den + num) = 4 * den * num + δ * δ := by
        calc (den + num) * (den + num)
            = (num + δ + num) * (num + δ + num) := by rw [← hnum_add_δ]
          _ = 4 * (num + δ) * num + δ * δ := by ring
          _ = 4 * den * num + δ * δ := by rw [hnum_add_δ]
      omega
    have h3 : 4 * den * num * (n * n) ≤ ((den + num) * n) * ((den + num) * n) := by
      calc 4 * den * num * (n * n)
          ≤ ((den + num) * (den + num)) * (n * n) := Nat.mul_le_mul_right (n * n) h2
        _ = ((den + num) * n) * ((den + num) * n) := by ring
    have h4 : ((den + num) * n) * ((den + num) * n) ≤
        (2 * den * (n - s)) * (2 * den * (n - s)) := Nat.mul_le_mul hlin hlin
    calc (2 * den) * (2 * den) * h ≤ ((den + num) * n) * ((den + num) * n) := le_trans h1 h3
      _ ≤ (2 * den * (n - s)) * (2 * den * (n - s)) := h4
      _ = (2 * den) * (2 * den) * ((n - s) * (n - s)) := by ring
  have hh_le_sq : h ≤ (n - s) * (n - s) := Nat.le_of_mul_le_mul_left hsq (by positivity)
  have hsqrt_le : Nat.sqrt h ≤ n - s :=
    calc Nat.sqrt h ≤ Nat.sqrt ((n - s) * (n - s)) := Nat.sqrt_le_sqrt hh_le_sq
      _ = n - s := Nat.sqrt_eq (n - s)
  omega

/-- **`[FLAGSHIP — DIRECT SQUARE ARBITRARY-FIELD TENSOR-RANK PRESERVATION (NO CUBING!)]`:**
Over **EVERY field `K`**, for every `n, h : ℕ` and every `V ≤ Mat_n(K)²` of codimension `≤ h`,
any rank-`R` bilinear decomposition of `p₁.1 * p₂.2 + p₂.1 * p₁.2` on `V × V` directly forces:
`mmTensorRank K (n - Nat.sqrt h) ≤ R`! -/
theorem polarized_sharp_square_tensor_rank_lb_any_field {K : Type*} [Field K] {n h R : ℕ}
    (V : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K))
    (hcodim : (n * n + n * n) - finrank K V ≤ h)
    (u v : Fin R → (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K) →ₗ[K] K)
    (W : Fin R → Matrix (Fin n) (Fin n) K)
    (hdecomp : ∀ p₁ ∈ V, ∀ p₂ ∈ V,
      p₁.1 * p₂.2 + p₂.1 * p₁.2 = ∑ t : Fin R, (u t p₁ * v t p₂) • W t) :
    mmTensorRank K (n - Nat.sqrt h) ≤ R := by
  let c : ℕ := n - Nat.sqrt h
  obtain ⟨ΦA, ΦB, Λ, P, Q, hMem, hEx⟩ := polarized_sharp_square_extraction V hcodim
  have hA_mem : ∀ X : Matrix (Fin c) (Fin c) K, (ΦA X, (0 : Matrix (Fin n) (Fin n) K)) ∈ V := by
    intro X; simpa [map_zero] using hMem X 0
  have hB_mem : ∀ Y : Matrix (Fin c) (Fin c) K, (Λ (ΦB Y), ΦB Y) ∈ V := by
    intro Y; simpa [map_zero] using hMem 0 Y
  exact mmRectTensorRank_le_of_decomp
    { U := fun t a b => u t (ΦA (Matrix.single a b 1), 0)
      V := fun t c' d => v t (Λ (ΦB (Matrix.single c' d 1)), ΦB (Matrix.single c' d 1))
      W := fun t i j => (P * W t * Q) i j
      spec := fun i j a b c' d => by
        let X : Matrix (Fin c) (Fin c) K := Matrix.single a b 1
        let Y : Matrix (Fin c) (Fin c) K := Matrix.single c' d 1
        have h1 := hdecomp (ΦA X, 0) (hA_mem X) (Λ (ΦB Y), ΦB Y) (hB_mem Y)
        simp only [Matrix.mul_zero, add_zero] at h1
        have hPQ : P * (ΦA X * ΦB Y) * Q =
            ∑ t : Fin R, (u t (ΦA X, 0) * v t (Λ (ΦB Y), ΦB Y)) • (P * W t * Q) := by
          rw [h1, Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Matrix.mul_smul, Matrix.smul_mul]
        rw [hEx X Y] at hPQ
        have hent := congrArg (fun M : Matrix (Fin c) (Fin c) K => M i j) hPQ.symm
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hent
        rw [hent, Matrix.mul_apply]
        by_cases hcond : i = a ∧ b = c' ∧ d = j
        · rcases hcond with ⟨rfl, rfl, rfl⟩
          simp only [and_self, ↓reduceIte]
          rw [Finset.sum_eq_single b]
          · simp [X, Y, Matrix.single]
          · intro r _ hrb; simp [X, Y, Matrix.single, hrb.symm]
          · intro hm; exact absurd (Finset.mem_univ b) hm
        · simp only [hcond, ↓reduceIte]
          refine Finset.sum_eq_zero fun r _ => ?_
          simp only [X, Y, Matrix.single, Matrix.of_apply]
          by_cases h1' : a = i ∧ b = r
          · by_cases h2' : c' = r ∧ d = j
            · exact absurd ⟨h1'.1.symm, h1'.2.trans h2'.1.symm, h2'.2⟩ hcond
            · simp [h2']
          · simp [h1'] }

end CascadedPolarizedExtraction

/-! ## Section 4: `[WALL]` Exact Matching Polarized Annihilation Threshold at `h = n²` Over EVERY Field `K` -/

section PolarizedAnnihilationWall

/-- If `A * B = 0` for all `A ∈ V_A` and `B ∈ V_B`, then `finrank V_A + finrank V_B ≤ n²`
over EVERY field `K`. -/
lemma mat_mul_zero_finrank_sum_le_any_field {K : Type*} [Field K] {n : ℕ}
    (V_A V_B : Submodule K (Matrix (Fin n) (Fin n) K))
    (hzero : ∀ A ∈ V_A, ∀ B ∈ V_B, A * B = 0) :
    finrank K V_A + finrank K V_B ≤ n * n := by
  let C_B : Submodule K (Fin n → K) :=
    Submodule.span K { v : Fin n → K | ∃ B ∈ V_B, ∃ j : Fin n, v = fun i => B i j }
  -- Every `B ∈ V_B` has all columns in `C_B`, so `V_B` embeds into `Fin n → C_B`.
  let embB : V_B →ₗ[K] (Fin n → C_B) :=
    { toFun := fun B j => ⟨fun i => B.1 i j, Submodule.subset_span ⟨B.1, B.2, j, rfl⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hembB_inj : Function.Injective embB := by
    intro B₁ B₂ h
    apply Subtype.ext; ext i j
    exact congrFun (congrArg Subtype.val (congrFun h j)) i
  have hVB_dim : finrank K V_B ≤ n * finrank K C_B := by
    have h1 := LinearMap.finrank_le_finrank_of_injective hembB_inj
    rwa [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at h1
  -- Every `A ∈ V_A` has all rows in `vecPerpK C_B`, so `V_A` embeds into `Fin n → vecPerpK C_B`.
  have hrow_perp : ∀ A ∈ V_A, ∀ i : Fin n, A i ∈ vecPerpK C_B := by
    intro A hA i w hw
    induction hw using Submodule.span_induction with
    | mem v hv =>
        rcases hv with ⟨B, hB, j, rfl⟩
        have hAB := congrArg (fun M : Matrix (Fin n) (Fin n) K => M i j) (hzero A hA B hB)
        simpa [Matrix.mul_apply, dotProduct] using hAB
    | zero => simp
    | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
    | smul c x _ hx => rw [dotProduct_smul, hx, smul_zero]
  let embA : V_A →ₗ[K] (Fin n → vecPerpK C_B) :=
    { toFun := fun A i => ⟨A.1 i, hrow_perp A.1 A.2 i⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hembA_inj : Function.Injective embA := by
    intro A₁ A₂ h
    apply Subtype.ext; ext i j
    exact congrFun (congrArg Subtype.val (congrFun h i)) j
  have hVA_dim : finrank K V_A ≤ n * finrank K (vecPerpK C_B) := by
    have h1 := LinearMap.finrank_le_finrank_of_injective hembA_inj
    rwa [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at h1
  have hperp := finrank_vecPerpK_add C_B
  have hmul : n * finrank K (vecPerpK C_B) + n * finrank K C_B = n * n := by
    rw [← mul_add, hperp]
  omega

/-- **`[WALL — EXACT POLARIZED ANNIHILATION THRESHOLD AT h = n² OVER EVERY FIELD K]`:**
Over **EVERY field `K`** and every `n : ℕ`:
1. Every `V ≤ Mat_n(K) × Mat_n(K)` with `codim V < n²` is strictly non-annihilating
   (`∃ p q ∈ V, p.1 * q.2 + q.1 * p.2 ≠ 0`) AND admits an exact polarized `MM_{1, 1, 1}` extraction;
2. The explicit codimension-`n²` subspace `V₀ = {(0, B)}` has `codim V₀ = n²`, annihilates
   `p.1 * q.2 + q.1 * p.2` identically, and admits **ZERO** polarized `MM_{1, 1, 1}` extraction! -/
theorem polarized_annihilation_threshold_exact_any_field (K : Type*) [Field K] (n : ℕ) :
    (∀ (V : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K)),
      (n * n + n * n) - finrank K V < n * n →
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
      (n * n + n * n) - finrank K V₀ = n * n ∧
      (∀ p ∈ V₀, ∀ q ∈ V₀, p.1 * q.2 + q.1 * p.2 = 0) ∧
      ¬ ∃ (ΦA : Matrix (Fin 1) (Fin 1) K →ₗ[K] Matrix (Fin n) (Fin n) K)
          (ΦB : Matrix (Fin 1) (Fin 1) K →ₗ[K] Matrix (Fin n) (Fin n) K)
          (Λ : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K)
          (P : Matrix (Fin 1) (Fin n) K)
          (Q : Matrix (Fin n) (Fin 1) K),
        (∀ X Y, (ΦA X + Λ (ΦB Y), ΦB Y) ∈ V₀) ∧
        (∀ X Y, P * (ΦA X * ΦB Y) * Q = X * Y)) := by
  constructor
  · intro V hlt
    obtain ⟨V_A, V_B, Λ, hsum, hVA_mem, hVB_mem⟩ := polarized_rank_nullity_split V
    have hex : ∃ A ∈ V_A, ∃ B ∈ V_B, A * B ≠ 0 := by
      by_contra hall; push Not at hall
      have hle := mat_mul_zero_finrank_sum_le_any_field V_A V_B hall
      omega
    obtain ⟨A, hA, B, hB, hAB⟩ := hex
    refine ⟨⟨(A, 0), (Λ B, B), hVA_mem A hA, hVB_mem B hB, by simpa using hAB⟩, ?_⟩
    -- Pick a nonzero entry `(A * B) i₀ j₀ ≠ 0` to extract exact polarized `MM_{1, 1, 1}`!
    have hex_ij : ∃ i₀ j₀ : Fin n, (A * B) i₀ j₀ ≠ 0 := by
      by_contra hall; push Not at hall
      exact hAB (Matrix.ext fun i j => hall i j)
    obtain ⟨i₀, j₀, hij⟩ := hex_ij
    let ΦA : Matrix (Fin 1) (Fin 1) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
      { toFun := fun X => X 0 0 • A
        map_add' := fun _ _ => add_smul _ _ _
        map_smul' := fun c X => mul_smul c (X 0 0) A }
    let ΦB : Matrix (Fin 1) (Fin 1) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
      { toFun := fun Y => Y 0 0 • B
        map_add' := fun _ _ => add_smul _ _ _
        map_smul' := fun c Y => mul_smul c (Y 0 0) B }
    let P : Matrix (Fin 1) (Fin n) K := Matrix.of fun _ r => if r = i₀ then 1 else 0
    let Q : Matrix (Fin n) (Fin 1) K := Matrix.of fun r _ => if r = j₀ then ((A * B) i₀ j₀)⁻¹ else 0
    refine ⟨ΦA, ΦB, Λ, P, Q, fun X Y => ?_, fun X Y => ?_⟩
    · have h1 : (ΦA X, (0 : Matrix (Fin n) (Fin n) K)) ∈ V :=
        hVA_mem (ΦA X) (V_A.smul_mem (X 0 0) hA)
      have h2 : (Λ (ΦB Y), ΦB Y) ∈ V :=
        hVB_mem (ΦB Y) (V_B.smul_mem (Y 0 0) hB)
      simpa only [Prod.mk_add_mk, zero_add] using V.add_mem h1 h2
    · ext a b
      have ha : a = 0 := Subsingleton.elim a 0
      have hb : b = 0 := Subsingleton.elim b 0
      subst ha; subst hb
      have hP : ∀ c : Fin n, (P * (ΦA X * ΦB Y)) 0 c = X 0 0 * Y 0 0 * (A * B) i₀ c := fun c => by
        rw [Matrix.mul_apply, Finset.sum_eq_single i₀]
        · have hΦA : ΦA X = X 0 0 • A := rfl
          have hΦB : ΦB Y = Y 0 0 • B := rfl
          rw [hΦA, hΦB, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, Matrix.smul_apply]
          simp [P, mul_assoc]
        · intro r _ hne; simp [P, hne]
        · intro hm; exact absurd (Finset.mem_univ i₀) hm
      rw [Matrix.mul_apply, Finset.sum_eq_single j₀]
      · rw [hP j₀]
        simp only [Q, Matrix.of_apply, ↓reduceIte]
        rw [mul_assoc, mul_inv_cancel₀ hij, mul_one, Matrix.mul_apply, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton]
      · intro r _ hne; simp [Q, hne]
      · intro hm; exact absurd (Finset.mem_univ j₀) hm
  · -- Explicit codimension-`n²` annihilation witness `V₀ = {(0, B)}`
    let V₀ : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K) :=
      LinearMap.ker (LinearMap.fst K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K))
    have hV₀_dim : finrank K V₀ = n * n := by
      let e : V₀ ≃ₗ[K] Matrix (Fin n) (Fin n) K :=
        { toFun := fun p => p.1.2
          invFun := fun B => ⟨(0, B), rfl⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun ⟨⟨A, B⟩, hA⟩ => by
            have hA0 : A = 0 := hA
            subst hA0; rfl
          right_inv := fun _ => rfl }
      rw [e.finrank_eq, finrank_matrix_fin]
    have hV₀_codim : (n * n + n * n) - finrank K V₀ = n * n := by omega
    refine ⟨V₀, hV₀_codim, fun p hp q hq => by
      have hp0 : p.1 = 0 := hp
      have hq0 : q.1 = 0 := hq
      simp [hp0, hq0], ?_⟩
    rintro ⟨ΦA, ΦB, Λ, P, Q, hMem, hEx⟩
    have h1 : (ΦA 1 + Λ (ΦB 0), ΦB 0) ∈ V₀ := hMem 1 0
    have hΦA1 : ΦA 1 = 0 := by
      have h0 : ΦA 1 + Λ (ΦB 0) = 0 := h1
      simpa [map_zero] using h0
    have h2 := congrArg (fun M : Matrix (Fin 1) (Fin 1) K => M 0 0) (hEx 1 1)
    rw [hΦA1, Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one] at h2
    simp at h2

/-- **`[FLAGSHIP WALL — EXACT MATCHING D × D BLOCK OBSTRUCTION AT h = D² OVER EVERY FIELD K]`:**
Over **EVERY field `K`**, every `D ≤ n`, and every `c > n - D`, the explicit codimension-`D²`
subspace `V_D = {(A, B) ∈ Mat_n(K)² | ∀ i < D, ∀ j < D, A i j = 0}` admits **NO** polarized
`MM_{c, c, c}` extraction! Combined with `polarized_sharp_square_extraction`, this proves the
exact extremal formula `c*(n, h, K) = n - ⌊√h⌋` across ALL fields `K`. -/
theorem polarized_sharp_square_obstruction (K : Type*) [Field K] {n D c : ℕ}
    (hD : D ≤ n) (hc : n - D < c) :
    ∃ V_D : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K),
      (n * n + n * n) - finrank K V_D = D * D ∧
      ¬ ∃ (ΦA : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K)
          (ΦB : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K)
          (Λ : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K)
          (P : Matrix (Fin c) (Fin n) K)
          (Q : Matrix (Fin n) (Fin c) K),
        (∀ X Y, (ΦA X + Λ (ΦB Y), ΦB Y) ∈ V_D) ∧
        (∀ X Y, P * (ΦA X * ΦB Y) * Q = X * Y) := by
  let res : (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K) →ₗ[K]
      Matrix (Fin D) (Fin D) K :=
    { toFun := fun p a b => p.1 ⟨a.1, lt_of_lt_of_le a.isLt hD⟩ ⟨b.1, lt_of_lt_of_le b.isLt hD⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let V_D : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K) :=
    LinearMap.ker res
  have hres_surj : Function.Surjective res := fun M => by
    let A : Matrix (Fin n) (Fin n) K := Matrix.of fun i j =>
      if hi : i.1 < D then if hj : j.1 < D then M ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 else 0
    refine ⟨(A, 0), ?_⟩
    ext a b
    change A ⟨a.1, lt_of_lt_of_le a.isLt hD⟩ ⟨b.1, lt_of_lt_of_le b.isLt hD⟩ = M a b
    simp [A, a.isLt, b.isLt]
  have hVD_codim : (n * n + n * n) - finrank K V_D = D * D := by
    have hrn := LinearMap.finrank_range_add_finrank_ker res
    rw [LinearMap.range_eq_top.mpr hres_surj, finrank_top, finrank_matrix_fin,
      Module.finrank_prod, finrank_matrix_fin] at hrn
    change D * D + finrank K V_D = n * n + n * n at hrn
    omega
  refine ⟨V_D, hVD_codim, ?_⟩
  rintro ⟨ΦA, ΦB, Λ, P, Q, hMem, hEx⟩
  -- Plug `Y = 0`: every `ΦA X` vanishes on the top-left `D × D` block!
  have hΦA_zero : ∀ (X : Matrix (Fin c) (Fin c) K) (i j : Fin n),
      i.1 < D → j.1 < D → ΦA X i j = 0 := by
    intro X i j hi hj
    have hmem0 : (ΦA X, (0 : Matrix (Fin n) (Fin n) K)) ∈ V_D := by
      simpa [map_zero] using hMem X 0
    have hres0 : res (ΦA X, 0) = 0 := hmem0
    have hent := congrArg (fun M : Matrix (Fin D) (Fin D) K => M ⟨i.1, hi⟩ ⟨j.1, hj⟩) hres0
    change ΦA X ⟨i.1, lt_of_lt_of_le hi hD⟩ ⟨j.1, lt_of_lt_of_le hj hD⟩ = 0 at hent
    exact hent
  -- Plug `Y = 1`: `P * ΦA X * R = X` for all `X`, where `R = ΦB 1 * Q`.
  let R : Matrix (Fin n) (Fin c) K := ΦB 1 * Q
  have hPΦAR : ∀ X : Matrix (Fin c) (Fin c) K, P * ΦA X * R = X := fun X => by
    calc P * ΦA X * R = P * ΦA X * (ΦB 1 * Q) := rfl
      _ = P * (ΦA X * ΦB 1) * Q := by simp [Matrix.mul_assoc]
      _ = X * 1 := hEx X 1
      _ = X := Matrix.mul_one X
  -- Project `u ↦ (uᵀ P)|_{≥ D}` and `v ↦ (R v)|_{≥ D}` into `K^{n - D}`; both have nontrivial kernels!
  let L_P : (Fin c → K) →ₗ[K] (Fin (n - D) → K) :=
    { toFun := fun u t => ∑ a : Fin c, u a * P a ⟨D + t.1, by omega⟩
      map_add' := fun u₁ u₂ => by
        funext t; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun s u => by
        funext t
        change ∑ a : Fin c, (s * u a) * P a ⟨D + t.1, by omega⟩ =
          s * ∑ a : Fin c, u a * P a ⟨D + t.1, by omega⟩
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring }
  let L_R : (Fin c → K) →ₗ[K] (Fin (n - D) → K) :=
    { toFun := fun v t => ∑ b : Fin c, R ⟨D + t.1, by omega⟩ b * v b
      map_add' := fun v₁ v₂ => by
        funext t; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun s v => by
        funext t
        change ∑ b : Fin c, R ⟨D + t.1, by omega⟩ b * (s * v b) =
          s * ∑ b : Fin c, R ⟨D + t.1, by omega⟩ b * v b
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring }
  have hker_ne : ∀ (L : (Fin c → K) →ₗ[K] (Fin (n - D) → K)), LinearMap.ker L ≠ ⊥ := by
    intro L hbot
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    have hrg_le : finrank K (LinearMap.range L) ≤ n - D := by
      have h1 := Submodule.finrank_le (LinearMap.range L)
      rwa [Module.finrank_fin_fun] at h1
    rw [hbot, finrank_bot, add_zero, Module.finrank_fin_fun] at hrn
    omega
  obtain ⟨u, hu_ker, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hker_ne L_P)
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hker_ne L_R)
  have hex_a₀ : ∃ a₀ : Fin c, u a₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hu_ne (funext hall)
  have hex_b₀ : ∃ b₀ : Fin c, v b₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hv_ne (funext hall)
  obtain ⟨a₀, ha₀⟩ := hex_a₀
  obtain ⟨b₀, hb₀⟩ := hex_b₀
  let X : Matrix (Fin c) (Fin c) K := Matrix.single a₀ b₀ (1 : K)
  have hsum_ne : ∑ a : Fin c, ∑ b : Fin c, u a * X a b * v b ≠ 0 := by
    have heval : ∑ a : Fin c, ∑ b : Fin c, u a * X a b * v b = u a₀ * v b₀ := by
      rw [Finset.sum_eq_single a₀]
      · rw [Finset.sum_eq_single b₀]
        · simp [X, Matrix.single]
        · intro b _ hne; simp [X, Matrix.single, hne.symm]
        · intro hm; exact absurd (Finset.mem_univ b₀) hm
      · intro a _ hne
        refine Finset.sum_eq_zero fun b _ => ?_
        simp [X, Matrix.single, hne.symm]
      · intro hm; exact absurd (Finset.mem_univ a₀) hm
    rw [heval]
    exact mul_ne_zero ha₀ hb₀
  have hsum_eq0 : ∑ a : Fin c, ∑ b : Fin c, u a * X a b * v b = 0 := by
    rw [← hPΦAR X]
    have hfactor :
        ∑ a : Fin c, ∑ b : Fin c, u a * (P * ΦA X * R) a b * v b =
        ∑ i : Fin n, ∑ j : Fin n,
          (∑ a : Fin c, u a * P a i) * ΦA X i j * (∑ b : Fin c, R j b * v b) := by
      have hexp : ∀ a b : Fin c,
          u a * (P * ΦA X * R) a b * v b =
          ∑ i : Fin n, ∑ j : Fin n, (u a * P a i) * ΦA X i j * (R j b * v b) := fun a b => by
        simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hexp]
      calc ∑ a : Fin c, ∑ b : Fin c, ∑ i : Fin n, ∑ j : Fin n,
              (u a * P a i) * ΦA X i j * (R j b * v b)
          = ∑ a : Fin c, ∑ i : Fin n, ∑ b : Fin c, ∑ j : Fin n,
              (u a * P a i) * ΦA X i j * (R j b * v b) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ i : Fin n, ∑ a : Fin c, ∑ b : Fin c, ∑ j : Fin n,
              (u a * P a i) * ΦA X i j * (R j b * v b) := Finset.sum_comm
        _ = ∑ i : Fin n, ∑ a : Fin c, ∑ j : Fin n, ∑ b : Fin c,
              (u a * P a i) * ΦA X i j * (R j b * v b) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin c, ∑ b : Fin c,
              (u a * P a i) * ΦA X i j * (R j b * v b) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ i : Fin n, ∑ j : Fin n,
              (∑ a : Fin c, u a * P a i) * ΦA X i j * (∑ b : Fin c, R j b * v b) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [hfactor]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hi : i.1 < D
    · by_cases hj : j.1 < D
      · rw [hΦA_zero X i j hi hj, mul_zero, zero_mul]
      · have hj_eq : j = ⟨D + (j.1 - D), by omega⟩ := Fin.ext (by dsimp; omega)
        have h0 : ∑ b : Fin c, R j b * v b = 0 := by
          rw [hj_eq]
          exact congrFun hv_ker ⟨j.1 - D, by omega⟩
        rw [h0, mul_zero]
    · have hi_eq : i = ⟨D + (i.1 - D), by omega⟩ := Fin.ext (by dsimp; omega)
      have h0 : ∑ a : Fin c, u a * P a i = 0 := by
        rw [hi_eq]
        exact congrFun hu_ker ⟨i.1 - D, by omega⟩
      rw [h0, zero_mul, zero_mul]
  exact hsum_ne hsum_eq0

end PolarizedAnnihilationWall

end PolarizedMMSharp.Proofs
