module

public import RectAvoidAndHyperbolicGrowth.Track20Rect

/-!
# Universal Rectangular Codim-`(b - m + 2)` Surjectivity (`3 ≤ m < b`, Every Field `K`)
# & Exact Infinite-Family Classification `minAvoidCodim(3, b, K) = b` (`b ≥ 4`)

Self-contained pure-Mathlib4 proofs of:
- `matmul_surjective_of_codim_le_b_sub_m_add_2` (`3 ≤ m < b`, every field `K`)
- `matmul_m3_rect_exact_min_avoid_codim` (`minAvoidCodim(3, b, K) = b` for all `b ≥ 4`)
- `matmul_rect_sheet_cover_lb_m3` (`≥ |K|^{b - m + 3}` finite-field avoiding sheet-cover lower bound)
- `matmul_35_exact_min_avoid_codim` (`minAvoidCodim(3, 5, K) = 5`)
- `matmul_45_min_avoid_codim_bracket_4_5` (`minAvoidCodim(4, 5, K) ∈ [4, 5]`)
- `matmul_67_min_avoid_codim_bracket_4_6` (`minAvoidCodim(6, 7, K) ∈ [4, 6]`)
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RectAvoidAndHyperbolicGrowth.Proofs

open scoped BigOperators Matrix
open Module Submodule

/-!
================================================================================
SECTION 1: FRONT B — UNIVERSAL RECTANGULAR CODIM-`(b - m + 2)` SURJECTIVITY
(`3 ≤ m < b`, EVERY FIELD `K`) & EXACT `minAvoidCodim(3, b, K) = b` (`b ≥ 4`)
================================================================================
-/

section Section1FrontBRectMatmul

/-! ### 1.1 General-`m` Matrix Dot-Product, Linear-Algebra, & Basis-Extension Primitives -/

private lemma matDot_zero_left {K : Type*} [Field K] {m b : ℕ} (B : Matrix (Fin m) (Fin b) K) :
    matDot (0 : Matrix (Fin m) (Fin b) K) B = 0 := by
  simp [matDot]

private lemma matDot_single_right {K : Type*} [Field K] {m b : ℕ}
    (A : Matrix (Fin m) (Fin b) K) (r : Fin m) (s : Fin b) (v : K) :
    matDot A (Matrix.single r s v) = A r s * v := by
  unfold matDot; rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single s]
    · simp [Matrix.single]
    · intro j _ hjs; simp [Matrix.single, hjs.symm]
    · intro hm; exact absurd (Finset.mem_univ s) hm
  · intro i _ hir; exact Finset.sum_eq_zero fun _ _ => by simp [Matrix.single, hir.symm]
  · intro hm; exact absurd (Finset.mem_univ r) hm

private lemma matDot_mul_right {K : Type*} [Field K] {m k n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (X : Matrix (Fin m) (Fin k) K) (P : Matrix (Fin k) (Fin n) K) :
    matDot A (X * P) = matDot (A * Pᵀ) X := by
  simp only [matDot, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma matDot_mul_left {K : Type*} [Field K] {m k n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (P : Matrix (Fin m) (Fin k) K) (X : Matrix (Fin k) (Fin n) K) :
    matDot A (P * X) = matDot (Pᵀ * A) X := by
  simp only [matDot, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  calc ∑ i : Fin m, ∑ j : Fin n, ∑ r : Fin k, A i j * (P i r * X r j)
      = ∑ i : Fin m, ∑ r : Fin k, ∑ j : Fin n, P i r * A i j * X r j :=
        Finset.sum_congr rfl fun i _ => by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ r : Fin k, ∑ i : Fin m, ∑ j : Fin n, P i r * A i j * X r j := Finset.sum_comm
    _ = ∑ r : Fin k, ∑ j : Fin n, ∑ i : Fin m, P i r * A i j * X r j :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private lemma matDot_transpose {K : Type*} [Field K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin n) (Fin m) K) :
    matDot A Bᵀ = matDot Aᵀ B := by
  simp only [matDot, Matrix.transpose_apply]; rw [Finset.sum_comm]

private lemma matDot_add_left {K : Type*} [Field K] {m b : ℕ}
    (A₁ A₂ B : Matrix (Fin m) (Fin b) K) :
    matDot (A₁ + A₂) B = matDot A₁ B + matDot A₂ B := by
  rw [matDot_comm, matDot_add_right, matDot_comm, matDot_comm B]

private lemma matDot_smul_left {K : Type*} [Field K] {m b : ℕ}
    (c : K) (A B : Matrix (Fin m) (Fin b) K) :
    matDot (c • A) B = c * matDot A B := by
  rw [matDot_comm, matDot_smul_right, matDot_comm]

private lemma matDot_sum_left {K : Type*} [Field K] {m b : ℕ} {ι : Type*} (s : Finset ι)
    (A : ι → Matrix (Fin m) (Fin b) K) (B : Matrix (Fin m) (Fin b) K) :
    matDot (∑ i ∈ s, A i) B = ∑ i ∈ s, matDot (A i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [matDot_zero_left]
  | insert a t ha ih => rw [Finset.sum_insert ha, matDot_add_left, ih, Finset.sum_insert ha]

private def evalMatRight {K : Type*} [Field K] {m b : ℕ} (n : Fin b → K) :
    Matrix (Fin m) (Fin b) K →ₗ[K] (Fin m → K) where
  toFun M := M *ᵥ n
  map_add' A B := Matrix.add_mulVec A B n
  map_smul' c A := by simp [Matrix.smul_mulVec]

private def evalOnTuple {K : Type*} [Field K] {m b d : ℕ} (n : Fin d → (Fin b → K)) :
    Matrix (Fin m) (Fin b) K →ₗ[K] (Fin d → Fin m → K) where
  toFun M j := M *ᵥ n j
  map_add' A B := funext fun j => Matrix.add_mulVec A B (n j)
  map_smul' c A := funext fun j => by simp [Matrix.smul_mulVec]

private def dotLin {K : Type*} [Field K] {k b : ℕ} (v : Fin k → (Fin b → K)) :
    (Fin b → K) →ₗ[K] (Fin k → K) where
  toFun w r := dotProduct (v r) w
  map_add' _ _ := funext fun _ => dotProduct_add _ _ _
  map_smul' _ _ := funext fun _ => by simp [dotProduct_smul]

private lemma dotLin_ker_finrank_ge {K : Type*} [Field K] {k b : ℕ} (v : Fin k → (Fin b → K)) :
    b - k ≤ finrank K (LinearMap.ker (dotLin v)) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (dotLin v)
  have hr : finrank K (LinearMap.range (dotLin v)) ≤ k := (Submodule.finrank_le _).trans (by simp)
  have hb : finrank K (Fin b → K) = b := by simp
  omega

private lemma exists_ker_ne_zero {K : Type*} [Field K] {k b : ℕ} (hkb : k < b)
    (v : Fin k → (Fin b → K)) :
    ∃ w : Fin b → K, w ≠ 0 ∧ ∀ r, dotProduct (v r) w = 0 := by
  classical
  have hpos : 0 < finrank K (LinearMap.ker (dotLin v)) := by
    have := dotLin_ker_finrank_ge v; omega
  obtain ⟨w, hw, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := LinearMap.ker (dotLin v))
    (fun hbot => by rw [hbot, finrank_bot] at hpos; omega)
  exact ⟨w, hne, fun r => congrFun hw r⟩

private lemma li_singleton {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {v : V}
    (hv : v ≠ 0) : LinearIndependent K ![v] := by
  rw [Fintype.linearIndependent_iff]; intro g hg i
  fin_cases i; exact (smul_eq_zero.mp (by simpa [Fin.sum_univ_one] using hg)).resolve_right hv

private lemma li_two_of_not_smul {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {v₁ v₂ : V} (hv₁ : v₁ ≠ 0) (hnot : ∀ c : K, v₂ ≠ c • v₁) :
    LinearIndependent K ![v₁, v₂] := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  by_cases hg1 : g 1 = 0
  · rw [hg1, zero_smul, add_zero] at hg
    have hg0 := (smul_eq_zero.mp hg).resolve_right hv₁
    intro i; fin_cases i <;> assumption
  · exfalso; refine hnot (-(g 1)⁻¹ * g 0) ?_
    have h := congrArg ((g 1)⁻¹ • ·) (eq_neg_of_add_eq_zero_right hg)
    rw [smul_smul, inv_mul_cancel₀ hg1, one_smul, smul_neg, smul_smul] at h
    rw [h]; simp [neg_mul]

private lemma li_snoc_of_not_mem_span {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {d : ℕ} {v : Fin d → V} (hv : LinearIndependent K v) {w : V}
    (hw : w ∉ Submodule.span K (Set.range v)) :
    LinearIndependent K (Fin.snoc v w) := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  rw [Fin.sum_univ_castSucc] at hg
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at hg
  have hglast : g (Fin.last d) = 0 := by
    by_contra hne; apply hw
    have h := congrArg ((g (Fin.last d))⁻¹ • ·) (eq_neg_of_add_eq_zero_right hg)
    rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at h; rw [h]
    exact Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)))
  rw [hglast, zero_smul, add_zero] at hg
  have hg_init := Fintype.linearIndependent_iff.mp hv (fun i => g i.castSucc) hg
  intro i
  refine Fin.lastCases hglast (fun j => hg_init j) i

private lemma finrank_span_singleton_le1 {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (v : V) : finrank K (Submodule.span K {v}) ≤ 1 := by
  by_cases h : v = 0
  · subst h; rw [Submodule.span_zero_singleton, finrank_bot]; omega
  · rw [finrank_span_singleton h]

private lemma dot_surj_of_li {K : Type*} [Field K] {k b : ℕ}
    (v : Fin k → (Fin b → K)) (hv : LinearIndependent K v) (c : Fin k → K) :
    ∃ y : Fin b → K, ∀ r : Fin k, dotProduct (v r) y = c r := by
  classical
  let ψ : (Fin k → K) →ₗ[K] (Fin b → K) :=
    { toFun := fun g => ∑ r : Fin k, g r • v r
      map_add' := fun _ _ => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum] }
  have hker : LinearMap.ker ψ = ⊥ := (Submodule.eq_bot_iff _).mpr fun g hg =>
    funext (Fintype.linearIndependent_iff.mp hv g hg)
  obtain ⟨ret, hret⟩ := LinearMap.exists_leftInverse_of_injective ψ hker
  refine ⟨fun j => dotProduct c (ret (Pi.single j 1)), fun r => ?_⟩
  have hvr : v r = ∑ j : Fin b, v r j • Pi.single j (1 : K) := by
    funext s; simp [Finset.sum_apply, Pi.single_apply]
  have hret_vr : ret (v r) = Pi.single r (1 : K) := by
    have hψe : ψ (Pi.single r (1 : K)) = v r := by
      simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single r] <;> simp (config := { contextual := true }) [Pi.single_eq_of_ne]
    rw [← hψe]; exact LinearMap.congr_fun hret (Pi.single r 1)
  have hdot : dotProduct (v r) (fun j => dotProduct c (ret (Pi.single j 1))) =
      dotProduct c (ret (v r)) := by
    conv_rhs => rw [hvr, map_sum]
    simp only [dotProduct, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hdot, hret_vr, dotProduct_single, mul_one]

/-- Given linearly independent `n : Fin d → (Fin b → K)` (`d ≤ b`), construct `P ∈ GL_b(K)`
whose first `d` rows are `n 0, ..., n (d - 1)`. -/
private lemma exists_unit_first_rows {K : Type*} [Field K] {d b : ℕ} (hdb : d ≤ b)
    (n : Fin d → (Fin b → K)) (hn : LinearIndependent K n) :
    ∃ P : Units (Matrix (Fin b) (Fin b) K), ∀ j : Fin d, P.1 ⟨j.1, by omega⟩ = n j := by
  classical
  let N : Submodule K (Fin b → K) := Submodule.span K (Set.range n)
  obtain ⟨C, hNC⟩ := Submodule.exists_isCompl N
  have hNdim : finrank K N = d := by rw [finrank_span_eq_card hn, Fintype.card_fin]
  have hCdim : finrank K C = b - d := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq N C
    rw [hNC.sup_eq_top, hNC.inf_eq_bot, finrank_top, finrank_bot, add_zero, hNdim] at h
    have hV : finrank K (Fin b → K) = b := by simp
    omega
  let bC := (Module.finBasis K C).reindex (finCongr hCdim)
  let Pmat : Matrix (Fin b) (Fin b) K := Matrix.of fun i =>
    if hi : i.1 < d then n ⟨i.1, hi⟩ else (bC ⟨i.1 - d, by omega⟩).1
  have hrows : ∀ j : Fin d, Pmat ⟨j.1, by omega⟩ = n j := fun j => by
    funext t; simp [Pmat, j.2]
  have hlin : LinearIndependent K (fun i : Fin b => Pmat i) := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    let S1 : Finset (Fin b) := Finset.univ.filter fun i => i.1 < d
    let S2 : Finset (Fin b) := Finset.univ.filter fun i => ¬ (i.1 < d)
    have hsplit : ∑ i ∈ S1, g i • Pmat i + ∑ i ∈ S2, g i • Pmat i = 0 := by
      rw [← hg]; exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin b => i.1 < d) _
    have hmemN : ∑ i ∈ S1, g i • Pmat i ∈ N := N.sum_mem fun i hi => by
      have hi' : i.1 < d := (Finset.mem_filter.mp hi).2
      have hPi : Pmat i = n ⟨i.1, hi'⟩ := by funext t; simp [Pmat, hi']
      rw [hPi]; exact N.smul_mem _ (Submodule.subset_span ⟨⟨i.1, hi'⟩, rfl⟩)
    have hmemC : ∑ i ∈ S2, g i • Pmat i ∈ C := C.sum_mem fun i hi => by
      have hi' : ¬ (i.1 < d) := (Finset.mem_filter.mp hi).2
      have hPi : Pmat i = (bC ⟨i.1 - d, by omega⟩).1 := by funext t; simp [Pmat, hi']
      rw [hPi]; exact C.smul_mem _ (bC ⟨i.1 - d, by omega⟩).2
    have hS1_zero : ∑ i ∈ S1, g i • Pmat i = 0 := by
      have hinf : ∑ i ∈ S1, g i • Pmat i ∈ N ⊓ C :=
        ⟨hmemN, (eq_neg_of_add_eq_zero_left hsplit) ▸ C.neg_mem hmemC⟩
      rwa [hNC.inf_eq_bot, Submodule.mem_bot] at hinf
    have hS2_zero : ∑ i ∈ S2, g i • Pmat i = 0 := by rwa [hS1_zero, zero_add] at hsplit
    have hsumN : ∑ j : Fin d, g ⟨j.1, by omega⟩ • n j = 0 := by
      rw [← hS1_zero]
      refine Finset.sum_nbij (fun j : Fin d => (⟨j.1, by omega⟩ : Fin b))
        (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun i hi => by
          have hi' : i.1 < d := (Finset.mem_filter.mp hi).2
          exact ⟨⟨i.1, hi'⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun j _ => by rw [hrows j])
    have hsumC : ∑ j : Fin (b - d), g ⟨j.1 + d, by omega⟩ • bC j = 0 := by
      apply Subtype.ext; rw [Submodule.coe_sum, ZeroMemClass.coe_zero, ← hS2_zero]
      refine Finset.sum_nbij (fun j : Fin (b - d) => (⟨j.1 + d, by omega⟩ : Fin b))
        (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
        (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun i hi => by
          have hi' : ¬ (i.1 < d) := (Finset.mem_filter.mp hi).2
          exact ⟨⟨i.1 - d, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
        (fun j _ => by
          have hP : Pmat ⟨j.1 + d, by omega⟩ = (bC j).1 := by
            funext t; simp only [Pmat, Matrix.of_apply, show ¬ (j.1 + d < d) by omega, ↓reduceDIte]
            have hidx : (⟨j.1 + d - d, by omega⟩ : Fin (b - d)) = j := Fin.ext (by dsimp; omega)
            rw [hidx]
          change (g ⟨j.1 + d, by omega⟩ • bC j).1 = _; rw [SetLike.val_smul, hP])
    have hgN := Fintype.linearIndependent_iff.mp hn _ hsumN
    have hgC := Fintype.linearIndependent_iff.mp bC.linearIndependent _ hsumC
    intro i
    by_cases hi : i.1 < d
    · exact hgN ⟨i.1, hi⟩
    · rw [show i = ⟨(i.1 - d) + d, by omega⟩ from Fin.ext (by dsimp; omega)]
      exact hgC ⟨i.1 - d, by omega⟩
  have hdet_ne : Pmat.det ≠ 0 := fun hd => by
    have hdT : Pmatᵀ.det = 0 := by rwa [Matrix.det_transpose]
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdT
    have h0 : ∑ i : Fin b, v i • Pmat i = 0 := funext fun j => by
      simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
        using congrFun hv0 j
    exact hv_ne (funext (Fintype.linearIndependent_iff.mp hlin v h0))
  exact ⟨((Matrix.isUnit_iff_isUnit_det Pmat).mpr (isUnit_iff_ne_zero.mpr hdet_ne)).unit, hrows⟩

private lemma exists_unit_row0 {K : Type*} [Field K] {m : ℕ} (hm : 0 < m)
    (u : Fin m → K) (hu : u ≠ 0) :
    ∃ P : Units (Matrix (Fin m) (Fin m) K), P.1 ⟨0, hm⟩ = u := by
  obtain ⟨P, hP⟩ := exists_unit_first_rows (d := 1) hm ![u] (li_singleton hu)
  exact ⟨P, by simpa using hP 0⟩

private lemma row0_inv_mulVec {K : Type*} [Field K] {m : ℕ} (hm : 0 < m)
    (P : Units (Matrix (Fin m) (Fin m) K)) (u : Fin m → K) (hP : P.1 ⟨0, hm⟩ = u) :
    ((P⁻¹).1)ᵀ *ᵥ u = Pi.single ⟨0, hm⟩ 1 := by
  have h1 : P.1ᵀ *ᵥ Pi.single ⟨0, hm⟩ (1 : K) = u := funext fun k => by
    simp [Matrix.mulVec_single, hP]
  rw [← h1, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, P.mul_inv,
    Matrix.transpose_one, Matrix.one_mulVec]

private lemma row0_outer_dot {K : Type*} [Field K] {m b : ℕ} (hm : 0 < m)
    (P : Units (Matrix (Fin m) (Fin m) K)) (u : Fin m → K) (hP : P.1 ⟨0, hm⟩ = u)
    (a : Fin b → K) (X : Matrix (Fin m) (Fin b) K) :
    matDot (Matrix.of fun i j => u i * a j) ((P⁻¹).1 * X) = dotProduct a (X ⟨0, hm⟩) := by
  have hPu := row0_inv_mulVec hm P u hP
  rw [matDot_mul_left]
  have hM : ((P⁻¹).1)ᵀ * (Matrix.of fun i j => u i * a j) =
      Matrix.of fun i j => (Pi.single (⟨0, hm⟩ : Fin m) (1 : K) : Fin m → K) i * a j :=
    Matrix.ext fun i j => by
      simp only [Matrix.mul_apply, Matrix.of_apply]
      have hi : ∑ k : Fin m, ((P⁻¹).1)ᵀ i k * u k =
          (Pi.single (⟨0, hm⟩ : Fin m) (1 : K) : Fin m → K) i := congrFun hPu i
      rw [← hi, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hM]; simp only [matDot, Matrix.of_apply, dotProduct]
  rw [Finset.sum_eq_single ⟨0, hm⟩]
  · simp
  · intro i _ hi0; exact Finset.sum_eq_zero fun _ _ => by simp [Pi.single_eq_of_ne hi0]
  · intro hm'; exact absurd (Finset.mem_univ _) hm'

/-- Row-reduction helper: given `f : Fin k → W` (linearly independent or not) into a `K`-vector
space `W`, produce `E ∈ GL_k(K)` such that the first `r = finrank K (span (range f))` transformed
vectors `f' i = ∑ s, E i s • f s` (`i < r`) are linearly independent and the remaining `k - r`
transformed vectors (`r ≤ i`) are `0`. -/
private lemma exists_row_reduction_split {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {k : ℕ} (f : Fin k → W) :
    let r := finrank K (Submodule.span K (Set.range f))
    ∃ (E : Units (Matrix (Fin k) (Fin k) K)) (hr : r ≤ k),
      LinearIndependent K (fun i : Fin r => ∑ s : Fin k, E.1 ⟨i.1, by omega⟩ s • f s) ∧
      (∀ j : Fin (k - r), ∑ s : Fin k, E.1 ⟨r + j.1, by omega⟩ s • f s = 0) := by
  classical
  let φ : (Fin k → K) →ₗ[K] W :=
    { toFun := fun g => ∑ s : Fin k, g s • f s
      map_add' := fun _ _ => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum] }
  have hrg : LinearMap.range φ = Submodule.span K (Set.range f) := by
    ext w; simp only [LinearMap.mem_range, φ, LinearMap.coe_mk, AddHom.coe_mk,
      Submodule.mem_span_range_iff_exists_fun]
  let r := finrank K (Submodule.span K (Set.range f))
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrg] at hrn
  have hkdim : finrank K (Fin k → K) = k := by simp
  have hr_le : r ≤ k := by omega
  have hker_dim : finrank K (LinearMap.ker φ) = k - r := by omega
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker φ)
  have hCdim : finrank K C = r := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker φ) C
    rw [hC.sup_eq_top, hC.inf_eq_bot, finrank_top, finrank_bot, add_zero, hker_dim, hkdim] at h
    omega
  let bC := (Module.finBasis K C).reindex (finCongr hCdim)
  let bK := (Module.finBasis K (LinearMap.ker φ)).reindex (finCongr hker_dim)
  let Emat : Matrix (Fin k) (Fin k) K := Matrix.of fun i =>
    if hi : i.1 < r then (bC ⟨i.1, hi⟩).1 else (bK ⟨i.1 - r, by omega⟩).1
  have hlin_rows : LinearIndependent K (fun i : Fin k => Emat i) := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    let S1 : Finset (Fin k) := Finset.univ.filter fun i => i.1 < r
    let S2 : Finset (Fin k) := Finset.univ.filter fun i => ¬ (i.1 < r)
    have hsplit : ∑ i ∈ S1, g i • Emat i + ∑ i ∈ S2, g i • Emat i = 0 := by
      rw [← hg]; exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k => i.1 < r) _
    have hmemC : ∑ i ∈ S1, g i • Emat i ∈ C := C.sum_mem fun i hi => by
      have hi' : i.1 < r := (Finset.mem_filter.mp hi).2
      have hEi : Emat i = (bC ⟨i.1, hi'⟩).1 := by funext t; simp [Emat, hi']
      rw [hEi]; exact C.smul_mem _ (bC ⟨i.1, hi'⟩).2
    have hmemK : ∑ i ∈ S2, g i • Emat i ∈ LinearMap.ker φ := (LinearMap.ker φ).sum_mem fun i hi => by
      have hi' : ¬ (i.1 < r) := (Finset.mem_filter.mp hi).2
      have hEi : Emat i = (bK ⟨i.1 - r, by omega⟩).1 := by funext t; simp [Emat, hi']
      rw [hEi]; exact (LinearMap.ker φ).smul_mem _ (bK ⟨i.1 - r, by omega⟩).2
    have hS1_0 : ∑ i ∈ S1, g i • Emat i = 0 := by
      have hinf : ∑ i ∈ S1, g i • Emat i ∈ LinearMap.ker φ ⊓ C :=
        ⟨(eq_neg_of_add_eq_zero_left hsplit) ▸ (LinearMap.ker φ).neg_mem hmemK, hmemC⟩
      rwa [hC.inf_eq_bot, Submodule.mem_bot] at hinf
    have hS2_0 : ∑ i ∈ S2, g i • Emat i = 0 := by rwa [hS1_0, zero_add] at hsplit
    have hsumC : ∑ j : Fin r, g ⟨j.1, by omega⟩ • bC j = 0 := by
      apply Subtype.ext; rw [Submodule.coe_sum, ZeroMemClass.coe_zero, ← hS1_0]
      refine Finset.sum_nbij (fun j : Fin r => (⟨j.1, by omega⟩ : Fin k))
        (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun i hi => ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun j _ => by
          have hE : Emat ⟨j.1, by omega⟩ = (bC j).1 := by funext t; simp [Emat, j.2]
          change (g ⟨j.1, by omega⟩ • bC j).1 = _; rw [SetLike.val_smul, hE])
    have hsumK : ∑ j : Fin (k - r), g ⟨r + j.1, by omega⟩ • bK j = 0 := by
      apply Subtype.ext; rw [Submodule.coe_sum, ZeroMemClass.coe_zero, ← hS2_0]
      refine Finset.sum_nbij (fun j : Fin (k - r) => (⟨r + j.1, by omega⟩ : Fin k))
        (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
        (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun i hi => by
          have hi' : ¬ (i.1 < r) := (Finset.mem_filter.mp hi).2
          exact ⟨⟨i.1 - r, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
        (fun j _ => by
          have hE : Emat ⟨r + j.1, by omega⟩ = (bK j).1 := by
            funext t; simp only [Emat, Matrix.of_apply, show ¬ (r + j.1 < r) by omega, ↓reduceDIte]
            have hidx : (⟨r + j.1 - r, by omega⟩ : Fin (k - r)) = j := Fin.ext (by dsimp; omega)
            rw [hidx]
          change (g ⟨r + j.1, by omega⟩ • bK j).1 = _; rw [SetLike.val_smul, hE])
    have hgC := Fintype.linearIndependent_iff.mp bC.linearIndependent _ hsumC
    have hgK := Fintype.linearIndependent_iff.mp bK.linearIndependent _ hsumK
    intro i
    by_cases hi : i.1 < r
    · exact hgC ⟨i.1, hi⟩
    · rw [show i = ⟨r + (i.1 - r), by omega⟩ from Fin.ext (by dsimp; omega)]
      exact hgK ⟨i.1 - r, by omega⟩
  have hdet : Emat.det ≠ 0 := fun hd => by
    have hdT : Ematᵀ.det = 0 := by rwa [Matrix.det_transpose]
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdT
    have h0 : ∑ i : Fin k, v i • Emat i = 0 := funext fun j => by
      simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
        using congrFun hv0 j
    exact hv_ne (funext (Fintype.linearIndependent_iff.mp hlin_rows v h0))
  let E : Units (Matrix (Fin k) (Fin k) K) :=
    ((Matrix.isUnit_iff_isUnit_det Emat).mpr (isUnit_iff_ne_zero.mpr hdet)).unit
  refine ⟨E, hr_le, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]; intro g hg
    have hφ0 : φ (∑ i : Fin r, g i • (bC i).1) = 0 := by
      rw [map_sum]; convert hg using 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]; congr 1
      change ∑ s : Fin k, (bC i).1 s • f s = ∑ s : Fin k, Emat ⟨i.1, by omega⟩ s • f s
      refine Finset.sum_congr rfl fun s _ => by simp [Emat, i.2]
    have hmemC : ∑ i : Fin r, g i • (bC i).1 ∈ C := C.sum_mem fun i _ => C.smul_mem _ (bC i).2
    have h0 : ∑ i : Fin r, g i • (bC i).1 = 0 := by
      have hinf : ∑ i : Fin r, g i • (bC i).1 ∈ LinearMap.ker φ ⊓ C := ⟨hφ0, hmemC⟩
      rwa [hC.inf_eq_bot, Submodule.mem_bot] at hinf
    exact Fintype.linearIndependent_iff.mp bC.linearIndependent g
      (Subtype.ext (by rw [Submodule.coe_sum, ZeroMemClass.coe_zero]; exact h0))
  · intro j
    have hrow : E.1 ⟨r + j.1, by omega⟩ = (bK j).1 := by
      funext s; change Emat ⟨r + j.1, by omega⟩ s = _; simp only [Emat, Matrix.of_apply,
        show ¬ (r + j.1 < r) by omega, ↓reduceDIte]
      have hidx : (⟨r + j.1 - r, by omega⟩ : Fin (k - r)) = j := Fin.ext (by dsimp; omega)
      rw [hidx]
    change φ (E.1 ⟨r + j.1, by omega⟩) = 0
    rw [hrow]; exact (bK j).2

private lemma li_of_unit_row_transform {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {k : ℕ} (E : Units (Matrix (Fin k) (Fin k) K)) (f : Fin k → W) (hf : LinearIndependent K f) :
    LinearIndependent K (fun i : Fin k => ∑ s : Fin k, E.1 i s • f s) := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hsum : ∑ s : Fin k, (∑ i : Fin k, g i * E.1 i s) • f s = 0 := by
    rw [← hg]; simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]; rw [Finset.sum_comm]
  have hcoef := Fintype.linearIndependent_iff.mp hf _ hsum
  have hmul : E.1ᵀ *ᵥ g = 0 := funext fun s => by
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hcoef s
  have hg0 : g = 0 := by
    have := congrArg (((E⁻¹).1)ᵀ *ᵥ ·) hmul
    rwa [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, E.mul_inv,
      Matrix.transpose_one, Matrix.one_mulVec, Matrix.mulVec_zero] at this
  intro i; exact congrFun hg0 i

private lemma eq_of_unit_row_transform_eq {K : Type*} [Field K] {k : ℕ}
    (E : Units (Matrix (Fin k) (Fin k) K)) (lhs rhs : Fin k → K)
    (h : ∀ i : Fin k, ∑ s : Fin k, E.1 i s * lhs s = ∑ s : Fin k, E.1 i s * rhs s) :
    ∀ s : Fin k, lhs s = rhs s := by
  have hmv : E.1 *ᵥ lhs = E.1 *ᵥ rhs := funext fun i => by simpa [Matrix.mulVec, dotProduct] using h i
  have hEq : lhs = rhs := by
    have := congrArg ((E⁻¹).1 *ᵥ ·) hmv
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, E.inv_mul,
      Matrix.one_mulVec, Matrix.one_mulVec] at this
  intro s; exact congrFun hEq s

/-! ### 1.2 General-`m` (`m ≥ 3`) Determinant-Free `GL_m(K)` Codim-1, Transvection, & Codim-2 Surjectivity -/

private def transv {K : Type*} [Field K] {m : ℕ} (i j : Fin m) (hij : i ≠ j) (t : K) :
    Units (Matrix (Fin m) (Fin m) K) where
  val := 1 + t • Matrix.single i j 1
  inv := 1 + (-t) • Matrix.single i j 1
  val_inv := by
    have hsq : Matrix.single i j (1 : K) * Matrix.single i j (1 : K) = 0 := by
      ext r s; simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply, Matrix.zero_apply]
      exact Finset.sum_eq_zero fun k _ => by
        split_ifs with h1 h2
        · exact absurd (h1.2.trans h2.1.symm) hij.symm
        · simp
        · simp
        · simp
    simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, hsq,
      smul_zero, add_zero, add_assoc, ← add_smul]
    rw [add_neg_cancel, zero_smul, add_zero]
  inv_val := by
    have hsq : Matrix.single i j (1 : K) * Matrix.single i j (1 : K) = 0 := by
      ext r s; simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply, Matrix.zero_apply]
      exact Finset.sum_eq_zero fun k _ => by
        split_ifs with h1 h2
        · exact absurd (h1.2.trans h2.1.symm) hij.symm
        · simp
        · simp
        · simp
    simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, hsq,
      smul_zero, add_zero, add_assoc, ← add_smul]
    rw [neg_add_cancel, zero_smul, add_zero]

private lemma glm_hits_codim1 {K : Type*} [Field K] {m : ℕ} (hm : 2 ≤ m)
    (A : Matrix (Fin m) (Fin m) K) (hA : A ≠ 0) (c : K) :
    ∃ P : Units (Matrix (Fin m) (Fin m) K), matDot A P.1 = c := by
  have ⟨i, j, hij⟩ : ∃ i j : Fin m, A i j ≠ 0 := by
    by_contra h; push Not at h; exact hA (Matrix.ext fun i j => h i j)
  by_cases hne : i ≠ j
  · refine ⟨transv i j hne ((c - matDot A 1) * (A i j)⁻¹), ?_⟩
    simp only [transv, matDot_add_right, matDot_smul_right, matDot_single_right, mul_one]
    field_simp [hij]; ring
  · push Not at hne; subst hne
    let k : Fin m := if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hik : i ≠ k := fun h => by
      have hv := congrArg Fin.val h; dsimp only [k] at hv
      split_ifs at hv with h0 <;> simp at hv <;> omega
    let Smat : Matrix (Fin m) (Fin m) K := Matrix.of fun r s => if Equiv.swap i k r = s then 1 else 0
    have hSS : Smat * Smat = 1 := by
      ext r s; simp only [Smat, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (Equiv.swap i k r)]
      · simp
      · intro l _ hl; simp [Ne.symm hl]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    let S : Units (Matrix (Fin m) (Fin m) K) := ⟨Smat, Smat, hSS, hSS⟩
    have hES : Matrix.single i k (1 : K) * Smat = Matrix.single i i 1 := by
      ext r s; simp only [Matrix.mul_apply, Matrix.single, Smat, Matrix.of_apply]
      rw [Finset.sum_eq_single k]
      · by_cases hri : i = r <;> by_cases hsi : i = s <;> simp [hri, hsi, Equiv.swap_apply_right]
      · intro l _ hlk; simp [Ne.symm hlk]
      · intro h'; exact absurd (Finset.mem_univ k) h'
    let t := (c - matDot A Smat) * (A i i)⁻¹
    refine ⟨transv i k hik t * S, ?_⟩
    change matDot A ((1 + t • Matrix.single i k 1) * Smat) = c
    rw [add_mul, one_mul, Matrix.smul_mul, hES, matDot_add_right, matDot_smul_right,
      matDot_single_right, mul_one]
    dsimp only [t]; field_simp [hij]; ring

private lemma trace_inv_add_trace_surjective_glm {K : Type*} [Field K] {m : ℕ} (hm : 3 ≤ m)
    (A B : Matrix (Fin m) (Fin m) K) (hAB : A ≠ 0 ∨ B ≠ 0) (c : K) :
    ∃ P : Units (Matrix (Fin m) (Fin m) K), matDot A P.1 + matDot B (P⁻¹).1 = c := by
  let slope : Units (Matrix (Fin m) (Fin m) K) → Fin m → Fin m → K :=
    fun P₀ i j => matDot A (P₀.1 * Matrix.single i j 1) - matDot B (Matrix.single i j 1 * (P₀⁻¹).1)
  have hslope_eq : ∀ P₀ i j, slope P₀ i j = (Aᵀ * P₀.1 - (P₀⁻¹).1 * Bᵀ) j i := fun P₀ i j => by
    simp only [slope, Matrix.sub_apply]
    rw [matDot_mul_left A P₀.1 (Matrix.single i j 1), matDot_single_right, mul_one,
      matDot_mul_right B (Matrix.single i j 1) (P₀⁻¹).1, matDot_single_right, mul_one]
    have h1 : (P₀.1ᵀ * A) i j = (Aᵀ * P₀.1) j i := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have h2 : (B * ((P₀⁻¹).1)ᵀ) i j = ((P₀⁻¹).1 * Bᵀ) j i := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [h1, h2]
  by_cases hex : ∃ (P₀ : Units (Matrix (Fin m) (Fin m) K)) (i j : Fin m), i ≠ j ∧ slope P₀ i j ≠ 0
  · obtain ⟨P₀, i, j, hij, hne⟩ := hex
    let t := (c - (matDot A P₀.1 + matDot B (P₀⁻¹).1)) * (slope P₀ i j)⁻¹
    refine ⟨P₀ * transv i j hij t, ?_⟩
    have h1 : (P₀ * transv i j hij t).1 = P₀.1 + t • (P₀.1 * Matrix.single i j 1) := by
      change P₀.1 * (1 + t • Matrix.single i j 1) = _; rw [mul_add, mul_one, Matrix.mul_smul]
    have h2 : ((P₀ * transv i j hij t)⁻¹).1 = (P₀⁻¹).1 + (-t) • (Matrix.single i j 1 * (P₀⁻¹).1) := by
      rw [mul_inv_rev]; change (1 + (-t) • Matrix.single i j 1) * (P₀⁻¹).1 = _
      rw [add_mul, one_mul, Matrix.smul_mul]
    rw [h1, h2, matDot_add_right, matDot_smul_right, matDot_add_right, matDot_smul_right]
    have hrew : matDot A P₀.1 + t * matDot A (P₀.1 * Matrix.single i j 1) +
        (matDot B (P₀⁻¹).1 + -t * matDot B (Matrix.single i j 1 * (P₀⁻¹).1)) =
        (matDot A P₀.1 + matDot B (P₀⁻¹).1) + t * slope P₀ i j := by simp only [slope]; ring
    rw [hrew]; dsimp only [t]; field_simp [hne]; ring
  · exfalso; push Not at hex
    have hD0 : ∀ (P₀ : Units (Matrix (Fin m) (Fin m) K)) (i j : Fin m), i ≠ j →
        (Aᵀ * P₀.1 - (P₀⁻¹).1 * Bᵀ) j i = 0 := fun P₀ i j hij => by
      rw [← hslope_eq]; exact hex P₀ i j hij
    have h1_off : ∀ i j : Fin m, i ≠ j → A i j = B i j := fun i j hij => by
      have h := hD0 1 i j hij
      simp only [Units.val_one, inv_one, mul_one, one_mul, Matrix.sub_apply, Matrix.transpose_apply] at h
      exact sub_eq_zero.mp h
    have htr : ∀ a b i j : Fin m, a ≠ b → i ≠ j →
        (if i = b then A a j else 0) + (if j = a then B i b else 0) = 0 := fun a b i j hab hij => by
      have h1 := hD0 (transv a b hab 1) i j hij
      have h0 : (Aᵀ * (1 : Matrix (Fin m) (Fin m) K) - (1 : Matrix (Fin m) (Fin m) K) * Bᵀ) j i = 0 := by
        simpa using hD0 1 i j hij
      have hdiff : ((Aᵀ * (transv a b hab 1).1 - ((transv a b hab 1)⁻¹).1 * Bᵀ) -
          (Aᵀ * (1 : Matrix (Fin m) (Fin m) K) - (1 : Matrix (Fin m) (Fin m) K) * Bᵀ) : Matrix (Fin m) (Fin m) K) j i = 0 := by
        simp only [Matrix.sub_apply] at h1 h0 ⊢; rw [h1, h0, sub_self]
      have hsimp : (Aᵀ * (transv a b hab 1).1 - ((transv a b hab 1)⁻¹).1 * Bᵀ) -
          (Aᵀ * (1 : Matrix (Fin m) (Fin m) K) - (1 : Matrix (Fin m) (Fin m) K) * Bᵀ) =
          Aᵀ * Matrix.single a b 1 + Matrix.single a b 1 * Bᵀ := by
        change (Aᵀ * (1 + (1 : K) • Matrix.single a b 1) - (1 + (-1 : K) • Matrix.single a b 1) * Bᵀ) -
          (Aᵀ * 1 - 1 * Bᵀ) = _
        simp only [one_smul, neg_smul, mul_add, add_mul, mul_one, one_mul, Matrix.neg_mul]; abel
      rw [hsimp, Matrix.add_apply] at hdiff
      have hL : (Aᵀ * Matrix.single a b (1 : K)) j i = if i = b then A a j else 0 := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.single, Matrix.of_apply]
        rw [Finset.sum_eq_single a]
        · by_cases hib : i = b
          · subst hib; simp
          · simp [hib, Ne.symm hib]
        · intro l _ hla; simp [Ne.symm hla]
        · intro h'; exact absurd (Finset.mem_univ a) h'
      have hR : (Matrix.single a b (1 : K) * Bᵀ) j i = if j = a then B i b else 0 := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.single, Matrix.of_apply]
        rw [Finset.sum_eq_single b]
        · by_cases hja : j = a
          · subst hja; simp
          · simp [hja, Ne.symm hja]
        · intro l _ hlb; simp [Ne.symm hlb]
        · intro h'; exact absurd (Finset.mem_univ b) h'
      rwa [hL, hR] at hdiff
    have hdiag_sum : ∀ a b : Fin m, a ≠ b → A a a + B b b = 0 := fun a b hab => by
      simpa using htr a b b a hab hab.symm
    have hthird : ∀ a d : Fin m, ∃ b : Fin m, a ≠ b ∧ b ≠ d := fun a d => by
      by_cases h0 : a.1 ≠ 0 ∧ d.1 ≠ 0
      · exact ⟨⟨0, by omega⟩, fun h => h0.1 (congrArg Fin.val h), fun h => h0.2 (congrArg Fin.val h).symm⟩
      · by_cases h1 : a.1 ≠ 1 ∧ d.1 ≠ 1
        · exact ⟨⟨1, by omega⟩, fun h => h1.1 (congrArg Fin.val h), fun h => h1.2 (congrArg Fin.val h).symm⟩
        · exact ⟨⟨2, by omega⟩, fun h => by have hv := congrArg Fin.val h; simp at hv; omega,
            fun h => by have hv := congrArg Fin.val h; simp at hv; omega⟩
    have hA_off : ∀ a d : Fin m, a ≠ d → A a d = 0 := fun a d had => by
      obtain ⟨b, hba, hbd⟩ := hthird a d
      have h := htr a b b d hba hbd; simp [had.symm] at h; exact h
    let i0 : Fin m := ⟨0, by omega⟩
    have hA_diag : ∀ a : Fin m, A a a = A i0 i0 := fun a => by
      obtain ⟨b, hab, hb0⟩ := hthird a i0
      have h1 := hdiag_sum a b hab; have h0 := hdiag_sum i0 b hb0.symm
      linear_combination h1 - h0
    have hB_diag : ∀ b : Fin m, B b b = -A i0 i0 := fun b => by
      obtain ⟨a, hba, _⟩ := hthird b i0
      have h := hdiag_sum a b hba.symm; rw [hA_diag a] at h; linear_combination h
    let lam := A i0 i0
    have hA_eq : A = lam • (1 : Matrix (Fin m) (Fin m) K) := Matrix.ext fun i j => by
      by_cases hij : i = j
      · subst hij; simp [lam, hA_diag i]
      · simp [hij, hA_off i j hij]
    have hB_eq : B = (-lam) • (1 : Matrix (Fin m) (Fin m) K) := Matrix.ext fun i j => by
      by_cases hij : i = j
      · subst hij; simp [lam, hB_diag i]
      · simp [hij, ← h1_off i j hij, hA_off i j hij]
    let C0 : Matrix (Fin 3) (Fin 3) K := ![![0, 1, 0], ![0, 0, 1], ![1, 1, 0]]
    let C0i : Matrix (Fin 3) (Fin 3) K := ![![-1, 0, 1], ![1, 0, 0], ![0, 1, 0]]
    let Cmat : Matrix (Fin m) (Fin m) K := Matrix.of fun i j =>
      if hi : i.1 < 3 then if hj : j.1 < 3 then C0 ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
      else if i = j then 1 else 0
    let Cimat : Matrix (Fin m) (Fin m) K := Matrix.of fun i j =>
      if hi : i.1 < 3 then if hj : j.1 < 3 then C0i ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
      else if i = j then 1 else 0
    have hC0_mul : C0 * C0i = 1 := by
      ext i j; rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp [C0, C0i]
    have hC0i_mul : C0i * C0 = 1 := by
      ext i j; rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp [C0, C0i]
    have hblock_mul : ∀ (M₁ M₂ : Matrix (Fin 3) (Fin 3) K), M₁ * M₂ = 1 →
        (Matrix.of fun i j : Fin m =>
          if hi : i.1 < 3 then if hj : j.1 < 3 then M₁ ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
          else if i = j then 1 else 0) *
        (Matrix.of fun i j : Fin m =>
          if hi : i.1 < 3 then if hj : j.1 < 3 then M₂ ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
          else if i = j then 1 else 0) = 1 := fun M₁ M₂ h12 => by
      ext i j; simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
      by_cases hi : i.1 < 3
      · by_cases hj : j.1 < 3
        · have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin m => k.1 < 3)
            (fun k => (if hk : k.1 < 3 then M₁ ⟨i.1, hi⟩ ⟨k.1, hk⟩ else 0) *
              (if hk : k.1 < 3 then if hj' : j.1 < 3 then M₂ ⟨k.1, hk⟩ ⟨j.1, hj'⟩ else 0
               else if k = j then 1 else 0))).symm
          have htail : ∑ k ∈ Finset.univ.filter (fun k : Fin m => ¬ (k.1 < 3)),
              (if hk : k.1 < 3 then M₁ ⟨i.1, hi⟩ ⟨k.1, hk⟩ else 0) *
              (if hk : k.1 < 3 then if hj' : j.1 < 3 then M₂ ⟨k.1, hk⟩ ⟨j.1, hj'⟩ else 0
               else if k = j then 1 else 0) = 0 :=
            Finset.sum_eq_zero fun k hk => by simp [(Finset.mem_filter.mp hk).2]
          simp only [hi, ↓reduceDIte]
          rw [hsplit, htail, add_zero]
          have hsum3 : ∑ k ∈ Finset.univ.filter (fun k : Fin m => k.1 < 3),
              (if hk : k.1 < 3 then M₁ ⟨i.1, hi⟩ ⟨k.1, hk⟩ else 0) *
              (if hk : k.1 < 3 then if hj' : j.1 < 3 then M₂ ⟨k.1, hk⟩ ⟨j.1, hj'⟩ else 0
               else if k = j then 1 else 0) = (M₁ * M₂) ⟨i.1, hi⟩ ⟨j.1, hj⟩ := by
            rw [Matrix.mul_apply]
            refine Finset.sum_nbij (fun k : Fin m => if hk : k.1 < 3 then (⟨k.1, hk⟩ : Fin 3) else 0)
              (fun _ _ => Finset.mem_univ _)
              (fun a ha b hb h => by
                have ha3 : a.1 < 3 := (Finset.mem_filter.mp ha).2
                have hb3 : b.1 < 3 := (Finset.mem_filter.mp hb).2
                simp only [ha3, hb3, ↓reduceDIte] at h
                exact Fin.ext (by simpa using congrArg Fin.val h))
              (fun r _ => ⟨⟨r.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩, by simp [r.2]⟩)
              (fun k hk => by
                have hk3 : k.1 < 3 := (Finset.mem_filter.mp hk).2
                simp [hk3, hj])
          rw [hsum3, h12, Matrix.one_apply]
          by_cases hij : i = j
          · subst hij; simp
          · have hne : (⟨i.1, hi⟩ : Fin 3) ≠ ⟨j.1, hj⟩ := fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))
            simp [hij, hne]
        · simp only [hi, ↓reduceDIte]
          have hne : i ≠ j := fun h => hj (h ▸ hi)
          rw [ite_eq_right_iff.mpr fun h => absurd h hne]
          exact Finset.sum_eq_zero fun k _ => by
            by_cases hk : k.1 < 3 <;> simp [hk, hj]
      · simp only [hi, ↓reduceDIte]
        rw [Finset.sum_eq_single i]
        · simp [hi]
        · intro k _ hki; simp [Ne.symm hki]
        · intro h'; exact absurd (Finset.mem_univ i) h'
    let P₀ : Units (Matrix (Fin m) (Fin m) K) :=
      ⟨Cmat, Cimat, hblock_mul C0 C0i hC0_mul, hblock_mul C0i C0 hC0i_mul⟩
    have hlam0 := hD0 P₀ ⟨1, by omega⟩ ⟨0, by omega⟩ (fun h => by have hv := congrArg Fin.val h; simp at hv)
    rw [hA_eq, hB_eq] at hlam0
    simp only [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, one_mul, Matrix.mul_smul,
      mul_one, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, neg_mul, sub_neg_eq_add] at hlam0
    have h01 : P₀.1 ⟨0, by omega⟩ ⟨1, by omega⟩ = 1 ∧ (P₀⁻¹).1 ⟨0, by omega⟩ ⟨1, by omega⟩ = 0 := by
      constructor
      · change Cmat ⟨0, by omega⟩ ⟨1, by omega⟩ = 1; simp [Cmat, C0]
      · change Cimat ⟨0, by omega⟩ ⟨1, by omega⟩ = 0; simp [Cimat, C0i]
    rw [h01.1, h01.2, mul_one, mul_zero, add_zero] at hlam0
    rcases hAB with hA0 | hB0
    · exact hA0 (by rw [hA_eq, hlam0, zero_smul])
    · exact hB0 (by rw [hB_eq, hlam0, neg_zero, zero_smul])

private lemma matmul_mm_codim1_surjective {K : Type*} [Field K] {m : ℕ} (hm : 3 ≤ m)
    (A B T : Matrix (Fin m) (Fin m) K) (hAB : A ≠ 0 ∨ B ≠ 0) (c : K) :
    ∃ X Y : Matrix (Fin m) (Fin m) K, X * Yᵀ = T ∧ matDot A X + matDot B Y = c := by
  by_cases h1 : A ≠ 0 ∨ (T * B)ᵀ ≠ 0
  · obtain ⟨P, hP⟩ := trace_inv_add_trace_surjective_glm hm A (T * B)ᵀ h1 c
    refine ⟨P.1, ((P⁻¹).1 * T)ᵀ, ?_, ?_⟩
    · rw [Matrix.transpose_transpose, ← Matrix.mul_assoc, P.mul_inv, one_mul]
    · have hBY : matDot B ((P⁻¹).1 * T)ᵀ = matDot (T * B)ᵀ (P⁻¹).1 := by
        rw [matDot_transpose, matDot_mul_right Bᵀ (P⁻¹).1 T, Matrix.transpose_mul]
      rw [hBY]; exact hP
  · push Not at h1
    obtain ⟨P, hP⟩ := glm_hits_codim1 (by omega) B (hAB.resolve_left (not_not.mpr h1.1)) c
    refine ⟨T * ((P⁻¹).1)ᵀ, P.1, ?_, ?_⟩
    · rw [Matrix.mul_assoc, ← Matrix.transpose_mul, P.mul_inv, Matrix.transpose_one, mul_one]
    · rw [h1.1, matDot_zero_left, zero_add]; exact hP

/-- General-`(m, b)` pointwise rank-1 rigidity: if `finrank K S ≥ 2` and `dim(S *ᵥ n) ≤ 1` for
every `n ∈ K^b`, then `S` lies in a common 1-row family `{ u ⊗ wᵀ }`. -/
private lemma rank_one_rigidity_general {K : Type*} [Field K] {m b : ℕ}
    (S : Submodule K (Matrix (Fin m) (Fin b) K)) (hdim : 2 ≤ finrank K S)
    (hle1 : ∀ n : Fin b → K, finrank K (S.map (evalMatRight n)) ≤ 1) :
    ∃ u : Fin m → K, u ≠ 0 ∧ ∀ M ∈ S, ∃ w : Fin b → K, M = Matrix.of fun i j => u i * w j := by
  classical
  have hcollin : ∀ (n : Fin b → K) (M₁ M₂ : Matrix (Fin m) (Fin b) K),
      M₁ ∈ S → M₂ ∈ S → M₁ *ᵥ n ≠ 0 → ∃ c : K, M₂ *ᵥ n = c • (M₁ *ᵥ n) := fun n M₁ M₂ h₁ h₂ hne => by
    have hle : Submodule.span K {M₁ *ᵥ n} ≤ S.map (evalMatRight n) :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.mem_map.mpr ⟨M₁, h₁, rfl⟩))
    have hEq := Submodule.eq_of_le_of_finrank_le hle (by rw [finrank_span_singleton hne]; exact hle1 n)
    rcases Submodule.mem_span_singleton.mp (hEq ▸ Submodule.mem_map.mpr ⟨M₂, h₂, rfl⟩) with ⟨c, hc⟩
    exact ⟨c, hc.symm⟩
  have hrank1 : ∀ M ∈ S, ∀ n₁ n₂ : Fin b → K, M *ᵥ n₁ ≠ 0 → ∃ c : K, M *ᵥ n₂ = c • (M *ᵥ n₁) := by
    intro M hM n₁ n₂ hne1; by_contra hnot; push Not at hnot
    have hind : LinearIndependent K ![M *ᵥ n₁, M *ᵥ n₂] := li_two_of_not_smul hne1 hnot
    have hne2 : M *ᵥ n₂ ≠ 0 := fun h0 => one_ne_zero (Fintype.linearIndependent_iff.mp hind ![0, 1] (by simp [h0]) 1)
    have hS_le : S ≤ Submodule.span K {M} := fun M₂ hM₂ => by
      obtain ⟨c₁, hc₁⟩ := hcollin n₁ M M₂ hM hM₂ hne1; obtain ⟨c₂, hc₂⟩ := hcollin n₂ M M₂ hM hM₂ hne2
      have hne12 : M *ᵥ (n₁ + n₂) ≠ 0 := fun h0 => by
        rw [Matrix.mulVec_add] at h0; exact one_ne_zero (Fintype.linearIndependent_iff.mp hind ![1, 1] (by simp [h0]) 0)
      obtain ⟨c₃, hc₃⟩ := hcollin (n₁ + n₂) M M₂ hM hM₂ hne12
      rw [Matrix.mulVec_add, Matrix.mulVec_add, smul_add, hc₁, hc₂] at hc₃
      have hsub12 : (c₁ - c₃) • (M *ᵥ n₁) + (c₂ - c₃) • (M *ᵥ n₂) = 0 := by
        have h : (c₁ - c₃) • (M *ᵥ n₁) + (c₂ - c₃) • (M *ᵥ n₂) =
            (c₁ • (M *ᵥ n₁) + c₂ • (M *ᵥ n₂)) - (c₃ • (M *ᵥ n₁) + c₃ • (M *ᵥ n₂)) := by
          simp only [sub_smul]; abel
        rw [h, hc₃, sub_self]
      have hcoef := Fintype.linearIndependent_iff.mp hind ![c₁ - c₃, c₂ - c₃] (by simpa using hsub12)
      have hc12 : c₁ = c₂ := (sub_eq_zero.mp (by simpa using hcoef 0)).trans
        (sub_eq_zero.mp (by simpa using hcoef 1)).symm
      rw [Submodule.mem_span_singleton]; refine ⟨c₁, Matrix.ext fun i j => ?_⟩
      suffices hmv : ∀ n : Fin b → K, M₂ *ᵥ n = c₁ • (M *ᵥ n) by
        simpa [Matrix.mulVec_single, mul_one, Matrix.smul_apply] using (congrFun (hmv (Pi.single j 1)) i).symm
      intro n
      by_cases hMn : M *ᵥ n = 0
      · obtain ⟨d₁, hd₁⟩ := hcollin (n₁ + n) M M₂ hM hM₂ (by rw [Matrix.mulVec_add, hMn, add_zero]; exact hne1)
        obtain ⟨d₂, hd₂⟩ := hcollin (n₂ + n) M M₂ hM hM₂ (by rw [Matrix.mulVec_add, hMn, add_zero]; exact hne2)
        rw [Matrix.mulVec_add, Matrix.mulVec_add, hMn, add_zero, hc₁] at hd₁
        rw [Matrix.mulVec_add, Matrix.mulVec_add, hMn, add_zero, hc₂] at hd₂
        have hm1 : M₂ *ᵥ n = (d₁ - c₁) • (M *ᵥ n₁) := by rw [sub_smul]; exact eq_sub_of_add_eq' hd₁
        have hm2 : M₂ *ᵥ n = (d₂ - c₂) • (M *ᵥ n₂) := by rw [sub_smul]; exact eq_sub_of_add_eq' hd₂
        have h0 : (d₁ - c₁) • (M *ᵥ n₁) + (-(d₂ - c₂)) • (M *ᵥ n₂) = 0 := by
          rw [← hm1, neg_smul, ← hm2, add_neg_cancel]
        have hdc := Fintype.linearIndependent_iff.mp hind ![d₁ - c₁, -(d₂ - c₂)] (by simpa using h0)
        rw [hm1, show d₁ - c₁ = 0 by simpa using hdc 0, zero_smul, hMn, smul_zero]
      · obtain ⟨cn, hcn⟩ := hcollin n M M₂ hM hM₂ hMn
        by_cases hdep1 : ∃ t : K, M *ᵥ n = t • (M *ᵥ n₁)
        · rcases hdep1 with ⟨t, ht⟩; have ht0 : t ≠ 0 := fun h0 => hMn (by rw [ht, h0, zero_smul])
          have hne_n2 : M *ᵥ (n + n₂) ≠ 0 := fun h0 => by
            rw [Matrix.mulVec_add, ht] at h0; exact one_ne_zero (Fintype.linearIndependent_iff.mp hind ![t, 1] (by simp [h0]) 1)
          obtain ⟨d, hd⟩ := hcollin (n + n₂) M M₂ hM hM₂ hne_n2
          rw [Matrix.mulVec_add, Matrix.mulVec_add, smul_add, hcn, hc₂, ht, smul_smul, smul_smul] at hd
          have hsub_n : (cn * t - d * t) • (M *ᵥ n₁) + (c₂ - d) • (M *ᵥ n₂) = 0 := by
            have h : (cn * t - d * t) • (M *ᵥ n₁) + (c₂ - d) • (M *ᵥ n₂) =
                ((cn * t) • (M *ᵥ n₁) + c₂ • (M *ᵥ n₂)) - ((d * t) • (M *ᵥ n₁) + d • (M *ᵥ n₂)) := by
              simp only [sub_smul]; abel
            rw [h, hd, sub_self]
          have hc' := Fintype.linearIndependent_iff.mp hind ![cn * t - d * t, c₂ - d] (by simpa using hsub_n)
          have hd_eq : c₂ = d := sub_eq_zero.mp (by simpa using hc' 1)
          have hcn_eq : cn = d := mul_right_cancel₀ ht0 (sub_eq_zero.mp (by simpa using hc' 0))
          rw [hcn, hcn_eq, ← hd_eq, hc12]
        · have hne_n1 : M *ᵥ (n + n₁) ≠ 0 := fun h0 =>
            hdep1 ⟨-1, by rw [Matrix.mulVec_add] at h0; rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_left h0⟩
          obtain ⟨d, hd⟩ := hcollin (n + n₁) M M₂ hM hM₂ hne_n1
          rw [Matrix.mulVec_add, Matrix.mulVec_add, smul_add, hcn, hc₁] at hd
          have h0 : (cn - d) • (M *ᵥ n) = (d - c₁) • (M *ᵥ n₁) := by
            have h : (cn - d) • (M *ᵥ n) - (d - c₁) • (M *ᵥ n₁) =
                (cn • (M *ᵥ n) + c₁ • (M *ᵥ n₁)) - (d • (M *ᵥ n) + d • (M *ᵥ n₁)) := by
              simp only [sub_smul]; abel
            exact sub_eq_zero.mp (by rw [h, hd, sub_self])
          have hcd : cn = d := by
            by_contra hne_cd; refine hdep1 ⟨(cn - d)⁻¹ * (d - c₁), ?_⟩
            have h := congrArg ((cn - d)⁻¹ • ·) h0
            rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne_cd), one_smul, smul_smul] at h
          have hdc : d = c₁ := by
            rw [hcd, sub_self, zero_smul] at h0
            exact sub_eq_zero.mp ((smul_eq_zero.mp h0.symm).resolve_right hne1)
          rw [hcn, hcd, hdc]
    have hle : finrank K S ≤ 1 := (Submodule.finrank_mono hS_le).trans (finrank_span_singleton_le1 M)
    omega
  obtain ⟨M₀, hM₀S, hM₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := S)
    (fun hbot => by rw [hbot, finrank_bot] at hdim; omega)
  have hfactor : ∀ M ∈ S, M ≠ 0 → ∃ u : Fin m → K, ∃ w : Fin b → K,
      u ≠ 0 ∧ w ≠ 0 ∧ M = Matrix.of fun i j => u i * w j := fun M hMS hMne => by
    have ⟨i₀, j₀, hij₀⟩ : ∃ i₀ j₀, M i₀ j₀ ≠ 0 := by
      by_contra h; push Not at h; exact hMne (Matrix.ext fun i j => h i j)
    let u : Fin m → K := fun i => M i j₀
    have hu_ne : u ≠ 0 := fun h0 => hij₀ (congrFun h0 i₀)
    have hM_e : M *ᵥ Pi.single j₀ 1 ≠ 0 := fun h0 =>
      hu_ne (funext fun i => by simpa [u, Matrix.mulVec_single] using congrFun h0 i)
    choose w hw using fun j : Fin b => hrank1 M hMS (Pi.single j₀ 1) (Pi.single j 1) hM_e
    have hEq : M = Matrix.of fun i j => u i * w j := Matrix.ext fun i j => by
      simpa [u, Matrix.mulVec_single, mul_comm] using congrFun (hw j) i
    exact ⟨u, w, hu_ne, fun h0 => hMne (by rw [hEq]; ext i j; simp [h0]), hEq⟩
  obtain ⟨u₀, w₀, hu₀, hw₀, hM₀_eq⟩ := hfactor M₀ hM₀S hM₀_ne
  refine ⟨u₀, hu₀, fun M hMS => ?_⟩
  by_cases hM0 : M = 0
  · exact ⟨0, by rw [hM0]; ext i j; simp⟩
  · obtain ⟨u, w, _, hw, hMeq⟩ := hfactor M hMS hM0
    have ⟨n, hn₀, hn⟩ : ∃ n : Fin b → K, dotProduct w₀ n ≠ 0 ∧ dotProduct w n ≠ 0 := by
      by_cases hdep : ∃ a : K, w = a • w₀
      · rcases hdep with ⟨a, rfl⟩
        have ha0 : a ≠ 0 := fun h0 => hw (by rw [h0, zero_smul])
        have ⟨j, hj⟩ : ∃ j, w₀ j ≠ 0 := by by_contra h; push Not at h; exact hw₀ (funext h)
        exact ⟨Pi.single j 1, by simpa [dotProduct_single] using hj,
          by simpa [dotProduct_single, Pi.smul_apply, smul_eq_mul] using mul_ne_zero ha0 hj⟩
      · push Not at hdep
        obtain ⟨n, hn⟩ := dot_surj_of_li ![w₀, w] (li_two_of_not_smul hw₀ hdep) ![1, 1]
        exact ⟨n, by simpa using hn 0 ▸ one_ne_zero, by simpa using hn 1 ▸ one_ne_zero⟩
    have hM₀n : M₀ *ᵥ n = dotProduct w₀ n • u₀ := funext fun i => by
      simp only [hM₀_eq, Matrix.mulVec, Matrix.of_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hMn : M *ᵥ n = dotProduct w n • u := funext fun i => by
      simp only [hMeq, Matrix.mulVec, Matrix.of_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    obtain ⟨c, hc⟩ := hcollin n M₀ M hM₀S hMS (by rw [hM₀n]; exact smul_ne_zero hn₀ hu₀)
    rw [hMn, hM₀n] at hc
    have hu_eq : u = ((dotProduct w n)⁻¹ * c * dotProduct w₀ n) • u₀ := by
      have h := congrArg ((dotProduct w n)⁻¹ • ·) hc
      rwa [smul_smul, inv_mul_cancel₀ hn, one_smul, smul_smul, smul_smul] at h
    refine ⟨((dotProduct w n)⁻¹ * c * dotProduct w₀ n) • w, ?_⟩
    rw [hMeq, hu_eq]; ext i j; simp only [Matrix.of_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Determinant-free `GL_m(K)` codim-2 surjectivity (`m ≥ 3`, EVERY field `K`). -/
private lemma glm_hits_codim2 {K : Type*} [Field K] {m : ℕ} (hm : 3 ≤ m)
    (A₀ A₁ : Matrix (Fin m) (Fin m) K) (hli : LinearIndependent K ![A₀, A₁]) (c₀ c₁ : K) :
    ∃ P : Units (Matrix (Fin m) (Fin m) K), matDot A₀ P.1 = c₀ ∧ matDot A₁ P.1 = c₁ := by
  classical
  by_cases hex : ∃ n : Fin m → K, LinearIndependent K ![A₀ *ᵥ n, A₁ *ᵥ n]
  · obtain ⟨n, hlin⟩ := hex
    have hn_ne : n ≠ 0 := fun h0 =>
      one_ne_zero (Fintype.linearIndependent_iff.mp hlin ![1, 0] (by simp [h0]) 0)
    obtain ⟨Q, hQ0⟩ := exists_unit_row0 (by omega : 0 < m) n hn_ne
    let B₀ := A₀ * Q.1ᵀ; let B₁ := A₁ * Q.1ᵀ
    let i0 : Fin m := ⟨0, by omega⟩
    have hBcol0 : ∀ (A : Matrix (Fin m) (Fin m) K) (i : Fin m), (A * Q.1ᵀ) i i0 = (A *ᵥ n) i :=
      fun A i => by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
        exact Finset.sum_congr rfl fun k _ => by rw [show Q.1 i0 k = n k from congrFun hQ0 k]
    let span2 : Submodule K (Fin m → K) := Submodule.span K (Set.range ![A₀ *ᵥ n, A₁ *ᵥ n])
    have hdim2 : finrank K span2 = 2 := by rw [finrank_span_eq_card hlin, Fintype.card_fin]
    have ⟨h, hh_not⟩ : ∃ h : Fin m → K, h ∉ span2 := by
      by_contra hall; push Not at hall
      have htop : span2 = ⊤ := Submodule.eq_top_iff'.mpr hall
      have hV : finrank K (Fin m → K) = m := by simp
      rw [htop, finrank_top, hV] at hdim2; omega
    have hh_ne : h ≠ 0 := fun h0 => hh_not (h0 ▸ span2.zero_mem)
    have hli3 : LinearIndependent K ![A₀ *ᵥ n, A₁ *ᵥ n, h] := by
      rw [show ![A₀ *ᵥ n, A₁ *ᵥ n, h] = Fin.snoc ![A₀ *ᵥ n, A₁ *ᵥ n] h by
        funext i; fin_cases i <;> rfl]
      exact li_snoc_of_not_mem_span hlin hh_not
    let Kh := LinearMap.ker (dotLin ![h])
    have hKh_dim : finrank K Kh = m - 1 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker (dotLin ![h])
      have hsurj : Function.Surjective (dotLin ![h]) := fun y => by
        obtain ⟨x, hx⟩ := dot_surj_of_li ![h] (li_singleton hh_ne) y; exact ⟨x, funext hx⟩
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrn
      dsimp only [Kh]; omega
    let bKh := (Module.finBasis K Kh).reindex (finCongr hKh_dim)
    let Xbase : Matrix (Fin m) (Fin m) K := Matrix.of fun i j =>
      if hj : j.1 = 0 then 0 else (bKh ⟨j.1 - 1, by omega⟩).1 i
    obtain ⟨x₀, hx₀⟩ := dot_surj_of_li ![A₀ *ᵥ n, A₁ *ᵥ n, h] hli3
      ![c₀ - matDot B₀ Xbase, c₁ - matDot B₁ Xbase, 1]
    let Xmat : Matrix (Fin m) (Fin m) K := Matrix.of fun i j =>
      if hj : j.1 = 0 then x₀ i else (bKh ⟨j.1 - 1, by omega⟩).1 i
    have hXdet : Xmat.det ≠ 0 := fun hd => by
      obtain ⟨g, hg_ne, hg0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
      have hcolsum : ∑ j : Fin m, g j • (fun i => Xmat i j) = 0 := funext fun i => by
        simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
          using congrFun hg0 i
      have hdot_h : dotProduct h (∑ j : Fin m, g j • (fun i => Xmat i j)) = 0 := by
        rw [hcolsum, dotProduct_zero]
      rw [dotProduct_sum] at hdot_h
      have hterm0 : g i0 = 0 := by
        rw [Finset.sum_eq_single i0] at hdot_h
        · rw [dotProduct_smul, smul_eq_mul] at hdot_h
          have hx0h : dotProduct h (fun i => Xmat i i0) = 1 := by
            have heq : (fun i => Xmat i i0) = x₀ := funext fun i => by simp [Xmat, i0]
            rw [heq]; simpa using hx₀ 2
          rw [hx0h, mul_one] at hdot_h; exact hdot_h
        · intro j _ hji0
          have hj0 : j.1 ≠ 0 := fun h0 => hji0 (Fin.ext h0)
          rw [dotProduct_smul, smul_eq_mul]
          have hxj : dotProduct h (fun i => Xmat i j) = 0 := by
            have heq : (fun i => Xmat i j) = (bKh ⟨j.1 - 1, by omega⟩).1 :=
              funext fun i => by simp [Xmat, hj0]
            rw [heq]; exact congrFun (bKh ⟨j.1 - 1, by omega⟩).2 0
          rw [hxj, mul_zero]
        · intro hm'; exact absurd (Finset.mem_univ i0) hm'
      have hsumK : ∑ j : Fin (m - 1), g ⟨j.1 + 1, by omega⟩ • bKh j = 0 := by
        apply Subtype.ext; rw [Submodule.coe_sum, ZeroMemClass.coe_zero, ← hcolsum]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), hterm0, zero_smul, zero_add]
        refine Finset.sum_nbij (fun j : Fin (m - 1) => (⟨j.1 + 1, by omega⟩ : Fin m))
          (fun j _ => Finset.mem_erase.mpr ⟨fun h => by
            have := congrArg Fin.val h; dsimp [i0] at this; omega, Finset.mem_univ _⟩)
          (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun j hj => by
            have hj0 : j.1 ≠ 0 := fun h0 => Finset.ne_of_mem_erase hj (Fin.ext h0)
            exact ⟨⟨j.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
          (fun j _ => by
            have hcol : (fun i => Xmat i ⟨j.1 + 1, by omega⟩) = (bKh j).1 :=
              funext fun i => by simp [Xmat]
            change (g ⟨j.1 + 1, by omega⟩ • bKh j).1 = _; rw [SetLike.val_smul, hcol])
      have hg_rest := Fintype.linearIndependent_iff.mp bKh.linearIndependent _ hsumK
      apply hg_ne; funext j
      by_cases hj0 : j.1 = 0
      · exact (Fin.ext hj0 : j = i0) ▸ hterm0
      · rw [show j = ⟨(j.1 - 1) + 1, by omega⟩ from Fin.ext (by dsimp; omega)]
        exact hg_rest ⟨j.1 - 1, by omega⟩
    let Xunit : Units (Matrix (Fin m) (Fin m) K) :=
      ((Matrix.isUnit_iff_isUnit_det Xmat).mpr (isUnit_iff_ne_zero.mpr hXdet)).unit
    have hsplit_dot : ∀ A : Matrix (Fin m) (Fin m) K,
        matDot (A * Q.1ᵀ) Xmat = dotProduct (A *ᵥ n) x₀ + matDot (A * Q.1ᵀ) Xbase := fun A => by
      simp only [matDot, dotProduct]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      have h0L : (A * Q.1ᵀ) i i0 * Xmat i i0 = (A *ᵥ n) i * x₀ i := by
        rw [hBcol0 A i]; simp [Xmat, i0]
      have h0R : (A * Q.1ᵀ) i i0 * Xbase i i0 = 0 := by simp [Xbase, i0]
      have hrest : ∑ j ∈ Finset.univ.erase i0, (A * Q.1ᵀ) i j * Xmat i j =
          ∑ j ∈ Finset.univ.erase i0, (A * Q.1ᵀ) i j * Xbase i j :=
        Finset.sum_congr rfl fun j hj => by
          have hj0 : j.1 ≠ 0 := fun h0 => Finset.ne_of_mem_erase hj (Fin.ext h0)
          simp [Xmat, Xbase, hj0]
      rw [h0L, h0R, zero_add, hrest]
    refine ⟨Xunit * Q, ?_, ?_⟩
    · change matDot A₀ (Xmat * Q.1) = c₀
      rw [matDot_mul_right, hsplit_dot A₀, show dotProduct (A₀ *ᵥ n) x₀ = c₀ - matDot B₀ Xbase by
        simpa using hx₀ 0]
      simp only [B₀]; ring
    · change matDot A₁ (Xmat * Q.1) = c₁
      rw [matDot_mul_right, hsplit_dot A₁, show dotProduct (A₁ *ᵥ n) x₀ = c₁ - matDot B₁ Xbase by
        simpa using hx₀ 1]
      simp only [B₁]; ring
  · push Not at hex
    let S : Submodule K (Matrix (Fin m) (Fin m) K) := Submodule.span K (Set.range ![A₀, A₁])
    have hdimS : 2 ≤ finrank K S := by rw [finrank_span_eq_card hli, Fintype.card_fin]
    have hle1 : ∀ n : Fin m → K, finrank K (S.map (evalMatRight n)) ≤ 1 := fun n => by
      have hmap_eq : S.map (evalMatRight n) = Submodule.span K (Set.range ![A₀ *ᵥ n, A₁ *ᵥ n]) := by
        rw [Submodule.map_span]; congr 1; ext v; constructor
        · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
          exact ⟨i, by fin_cases i <;> rfl⟩
        · rintro ⟨i, rfl⟩
          exact ⟨![A₀, A₁] i, ⟨i, rfl⟩, by fin_cases i <;> rfl⟩
      rw [hmap_eq]
      by_cases h0 : A₀ *ᵥ n = 0
      · refine (Submodule.finrank_mono (Submodule.span_le.mpr ?_)).trans (finrank_span_singleton_le1 (A₁ *ᵥ n))
        rintro _ ⟨i, rfl⟩; fin_cases i
        · simp [h0]
        · exact Submodule.subset_span rfl
      · refine (Submodule.finrank_mono (Submodule.span_le.mpr ?_)).trans (finrank_span_singleton_le1 (A₀ *ᵥ n))
        rintro _ ⟨i, rfl⟩; fin_cases i
        · exact Submodule.subset_span rfl
        · change A₁ *ᵥ n ∈ Submodule.span K {A₀ *ᵥ n}; rw [Submodule.mem_span_singleton]
          by_contra hnot; push Not at hnot
          exact hex n (li_two_of_not_smul h0 fun c h => hnot c h.symm)
    obtain ⟨u, hu_ne, hu_spec⟩ := rank_one_rigidity_general S hdimS hle1
    obtain ⟨a₀, ha₀⟩ := hu_spec A₀ (Submodule.subset_span ⟨0, rfl⟩)
    obtain ⟨a₁, ha₁⟩ := hu_spec A₁ (Submodule.subset_span ⟨1, rfl⟩)
    have ha_li : LinearIndependent K ![a₀, a₁] := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      refine Fintype.linearIndependent_iff.mp hli g (Matrix.ext fun i j => ?_)
      have hj := congrFun hg j
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, ha₀, ha₁, Matrix.of_apply, Matrix.zero_apply]
      linear_combination u i * hj
    obtain ⟨R, hR0⟩ := exists_unit_row0 (by omega : 0 < m) u hu_ne
    obtain ⟨x₀₀, hx₀₀⟩ := dot_surj_of_li ![a₀, a₁] ha_li ![c₀, c₁]
    obtain ⟨w, hw_ne, hwk⟩ := exists_ker_ne_zero (by omega : 2 < m) ![a₀, a₁]
    let x₀ := if x₀₀ = 0 then w else x₀₀
    have hx₀_ne : x₀ ≠ 0 := by dsimp only [x₀]; split_ifs with h <;> assumption
    have hx₀_eq : dotProduct a₀ x₀ = c₀ ∧ dotProduct a₁ x₀ = c₁ := by
      dsimp only [x₀]; split_ifs with h
      · exact ⟨by rw [show dotProduct a₀ w = 0 by simpa using hwk 0, ← (by simpa using hx₀₀ 0 : dotProduct a₀ x₀₀ = c₀), h, dotProduct_zero],
               by rw [show dotProduct a₁ w = 0 by simpa using hwk 1, ← (by simpa using hx₀₀ 1 : dotProduct a₁ x₀₀ = c₁), h, dotProduct_zero]⟩
      · exact ⟨by simpa using hx₀₀ 0, by simpa using hx₀₀ 1⟩
    obtain ⟨X, hX0⟩ := exists_unit_row0 (by omega : 0 < m) x₀ hx₀_ne
    refine ⟨R⁻¹ * X, ?_, ?_⟩
    · change matDot A₀ ((R⁻¹).1 * X.1) = c₀
      rw [ha₀, row0_outer_dot (by omega) R u hR0 a₀ X.1, hX0]; exact hx₀_eq.1
    · change matDot A₁ ((R⁻¹).1 * X.1) = c₁
      rw [ha₁, row0_outer_dot (by omega) R u hR0 a₁ X.1, hX0]; exact hx₀_eq.2

/-! ### 1.3 Full-Row-Rank Affine Sheets up to Codim `b' - m + 2` (`3 ≤ m ≤ b'`, Every Field `K`) -/

/-- For ALL `3 ≤ m ≤ b'` and EVERY field `K`, every codim-`k` (`k ≤ b' - m + 2`) affine sheet
in `K^{m × b'}` contains a full-row-rank matrix `X` (explicitly witnessed by `X * R = 1`). -/
private lemma full_row_rank_of_codim_le_b_sub_m_add_2 {K : Type*} [Field K] {m : ℕ} (hm : 3 ≤ m) :
    ∀ (d' : ℕ) {k : ℕ}, k ≤ d' + 2 →
      ∀ (A : Fin k → Matrix (Fin m) (Fin (m + d')) K), LinearIndependent K A → ∀ (c : Fin k → K),
      ∃ (X : Matrix (Fin m) (Fin (m + d')) K) (R : Matrix (Fin (m + d')) (Fin m) K),
        X * R = 1 ∧ ∀ r : Fin k, matDot (A r) X = c r := by
  intro d'
  induction d' with
  | zero =>
    intro k hk A hli c
    have hk_le2 : k ≤ 2 := hk
    match k with
    | 0 => exact ⟨1, 1, mul_one 1, fun r => Fin.elim0 r⟩
    | 1 =>
      have hA0 : A 0 ≠ 0 := fun h0 =>
        one_ne_zero (Fintype.linearIndependent_iff.mp hli ![1] (by simp [h0]) 0)
      obtain ⟨P, hP⟩ := glm_hits_codim1 (by omega) (A 0) hA0 (c 0)
      refine ⟨P.1, (P⁻¹).1, P.mul_inv, fun r => by fin_cases r; exact hP⟩
    | 2 =>
      have hli2 : LinearIndependent K ![A 0, A 1] := by
        convert hli using 1; funext i; fin_cases i <;> rfl
      obtain ⟨P, hP0, hP1⟩ := glm_hits_codim2 hm (A 0) (A 1) hli2 (c 0) (c 1)
      refine ⟨P.1, (P⁻¹).1, P.mul_inv, fun r => by fin_cases r <;> assumption⟩
    | k' + 3 => omega
  | succ d ih =>
    intro k hk A hli c
    by_cases hk0 : k = 0
    · subst hk0
      let X : Matrix (Fin m) (Fin (m + (d + 1))) K := Matrix.of fun i j => if i.1 = j.1 then 1 else 0
      let R : Matrix (Fin (m + (d + 1))) (Fin m) K := Matrix.of fun j i => if j.1 = i.1 then 1 else 0
      refine ⟨X, R, ?_, fun r => Fin.elim0 r⟩
      ext i j; simp only [Matrix.mul_apply, X, R, Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single ⟨i.1, by omega⟩]
      · by_cases hij : i = j
        · subst hij; simp
        · have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
          simp [hij, hne]
      · intro l _ hli'; have hne : i.1 ≠ l.1 := fun h => hli' (Fin.ext h.symm); simp [hne]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · have hkpos : 0 < k := by omega
      have hA0 : A ⟨0, hkpos⟩ ≠ 0 := fun h0 =>
        one_ne_zero (Fintype.linearIndependent_iff.mp hli (Pi.single ⟨0, hkpos⟩ 1) (by simp [h0]) ⟨0, hkpos⟩)
      have ⟨n, hn_ne⟩ : ∃ n : Fin (m + (d + 1)) → K, A ⟨0, hkpos⟩ *ᵥ n ≠ 0 := by
        by_contra h; push Not at h; apply hA0; ext i j
        have := congrFun (h (Pi.single j 1)) i; simpa [Matrix.mulVec_single] using this
      have hn0 : n ≠ 0 := fun h0 => hn_ne (by simp [h0])
      obtain ⟨Q, hQ0⟩ := exists_unit_row0 (by omega : 0 < m + (d + 1)) n hn0
      let B : Fin k → Matrix (Fin m) (Fin (m + (d + 1))) K := fun r => A r * Q.1ᵀ
      let i0 : Fin (m + (d + 1)) := ⟨0, by omega⟩
      have hBcol0 : ∀ r i, B r i i0 = (A r *ᵥ n) i := fun r i => by
        simp only [B, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
        exact Finset.sum_congr rfl fun l _ => by rw [show Q.1 i0 l = n l from congrFun hQ0 l]
      have hB_li : LinearIndependent K B := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        have hA0' : ∑ r : Fin k, g r • A r = 0 := by
          have h := congrArg (· * ((Q⁻¹).1)ᵀ) hg
          rw [Matrix.zero_mul] at h
          have hsm : (∑ r : Fin k, g r • B r) * ((Q⁻¹).1)ᵀ = ∑ r : Fin k, g r • A r := by
            ext i j; simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
              Finset.sum_mul]
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => ?_
            have hBQ : B r * ((Q⁻¹).1)ᵀ = A r := by
              dsimp only [B]; rw [Matrix.mul_assoc, ← Matrix.transpose_mul, Q.inv_mul,
                Matrix.transpose_one, Matrix.mul_one]
            rw [← hBQ, Matrix.mul_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
          exact hsm.symm.trans h
        exact Fintype.linearIndependent_iff.mp hli g hA0'
      let col0 : Fin k → (Fin m → K) := fun r => A r *ᵥ n
      let t := finrank K (Submodule.span K (Set.range col0))
      have ht_pos : 1 ≤ t := by
        have hle : Submodule.span K {col0 ⟨0, hkpos⟩} ≤ Submodule.span K (Set.range col0) :=
          Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span ⟨⟨0, hkpos⟩, rfl⟩))
        have h1 : finrank K (Submodule.span K {col0 ⟨0, hkpos⟩}) = 1 := finrank_span_singleton hn_ne
        exact h1 ▸ Submodule.finrank_mono hle
      obtain ⟨E, ht_le, hcol_li, hcol_zero⟩ := exists_row_reduction_split (K := K) col0
      let B' : Fin k → Matrix (Fin m) (Fin (m + (d + 1))) K := fun i => ∑ s : Fin k, E.1 i s • B s
      let c' : Fin k → K := fun i => ∑ s : Fin k, E.1 i s * c s
      have hB'_li : LinearIndependent K B' := li_of_unit_row_transform E B hB_li
      have hB'col0 : ∀ i, (fun a => B' i a i0) = ∑ s : Fin k, E.1 i s • col0 s := fun i => funext fun a => by
        simp only [B', Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_apply,
          Pi.smul_apply, hBcol0, col0]
      let C : Fin (k - t) → Matrix (Fin m) (Fin (m + d)) K := fun j =>
        Matrix.of fun a l => B' ⟨t + j.1, by omega⟩ a ⟨l.1 + 1, by omega⟩
      have hC_li : LinearIndependent K C := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        let g' : Fin k → K := fun i => if hi : t ≤ i.1 then g ⟨i.1 - t, by omega⟩ else 0
        have hg'0 : ∑ i : Fin k, g' i • B' i = 0 := by
          ext a l; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
          by_cases hl0 : l.1 = 0
          · have hl_eq : l = i0 := Fin.ext hl0
            subst hl_eq
            refine Finset.sum_eq_zero fun i _ => ?_
            by_cases hi : t ≤ i.1
            · have hi_eq : i = ⟨t + (i.1 - t), by omega⟩ := Fin.ext (by dsimp; omega)
              have hz := hcol_zero ⟨i.1 - t, by omega⟩
              rw [← hi_eq] at hz
              have h0 := congrFun ((hB'col0 i).trans hz) a
              rw [h0, Pi.zero_apply, mul_zero]
            · simp [g', hi]
          · have hl_eq : l = ⟨(l.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            have hC0 := congrFun (congrFun hg a) ⟨l.1 - 1, by omega⟩
            simp only [C, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
              Matrix.zero_apply] at hC0
            rw [← hC0, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k => t ≤ i.1)]
            have hlt_zero : ∑ i ∈ Finset.univ.filter (fun i : Fin k => ¬ (t ≤ i.1)), g' i * B' i a l = 0 :=
              Finset.sum_eq_zero fun i hi => by simp [g', (Finset.mem_filter.mp hi).2]
            rw [hlt_zero, add_zero]; symm
            refine Finset.sum_nbij (fun j : Fin (k - t) => (⟨t + j.1, by omega⟩ : Fin k))
              (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
              (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
              (fun i hi => by
                have hi' : t ≤ i.1 := (Finset.mem_filter.mp hi).2
                exact ⟨⟨i.1 - t, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
              (fun j _ => by
                have hgt : t ≤ t + j.1 := by omega
                have hidx : (⟨t + j.1 - t, by omega⟩ : Fin (k - t)) = j := Fin.ext (by dsimp; omega)
                simp only [g', hgt, ↓reduceDIte, hidx, ← hl_eq])
        have hg'z := Fintype.linearIndependent_iff.mp hB'_li g' hg'0
        intro j; simpa [g'] using hg'z ⟨t + j.1, by omega⟩
      obtain ⟨Xrest, Rrest, hXR_rest, hC_eq⟩ := ih (by omega : k - t ≤ d + 2) C hC_li
        (fun j => c' ⟨t + j.1, by omega⟩)
      let Xbase : Matrix (Fin m) (Fin (m + (d + 1))) K := Matrix.of fun a l =>
        if hl : l.1 = 0 then 0 else Xrest a ⟨l.1 - 1, by omega⟩
      obtain ⟨x₀, hx₀⟩ := dot_surj_of_li
        (fun i : Fin t => ∑ s : Fin k, E.1 ⟨i.1, by omega⟩ s • col0 s) hcol_li
        (fun i : Fin t => c' ⟨i.1, by omega⟩ - matDot (B' ⟨i.1, by omega⟩) Xbase)
      let Xtilde : Matrix (Fin m) (Fin (m + (d + 1))) K := Matrix.of fun a l =>
        if hl : l.1 = 0 then x₀ a else Xrest a ⟨l.1 - 1, by omega⟩
      let Rtilde : Matrix (Fin (m + (d + 1))) (Fin m) K := Matrix.of fun l a =>
        if hl : l.1 = 0 then 0 else Rrest ⟨l.1 - 1, by omega⟩ a
      have hXtilde_Rtilde : Xtilde * Rtilde = 1 := by
        ext a b; simp only [Matrix.mul_apply, Matrix.one_apply]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
        have h0 : Xtilde a i0 * Rtilde i0 b = 0 := by simp [Rtilde, i0]
        rw [h0, zero_add]
        have hsum : ∑ l ∈ Finset.univ.erase i0, Xtilde a l * Rtilde l b = (Xrest * Rrest) a b := by
          rw [Matrix.mul_apply]; symm
          refine Finset.sum_nbij (fun l : Fin (m + d) => (⟨l.1 + 1, by omega⟩ : Fin (m + (d + 1))))
            (fun l _ => Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp [i0] at this; omega, Finset.mem_univ _⟩)
            (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
            (fun l hl => by
              have hl0 : l.1 ≠ 0 := fun h0 => Finset.ne_of_mem_erase hl (Fin.ext h0)
              exact ⟨⟨l.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
            (fun l _ => by simp [Xtilde, Rtilde])
        rw [hsum, hXR_rest, Matrix.one_apply]
      have hdot_split : ∀ i : Fin k,
          matDot (B' i) Xtilde = dotProduct (fun a => B' i a i0) x₀ + matDot (B' i) Xbase := fun i => by
        simp only [matDot, dotProduct, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
        have h0L : B' i a i0 * Xtilde a i0 = B' i a i0 * x₀ a := by simp [Xtilde, i0]
        have h0R : B' i a i0 * Xbase a i0 = 0 := by simp [Xbase, i0]
        have hrest : ∑ l ∈ Finset.univ.erase i0, B' i a l * Xtilde a l =
            ∑ l ∈ Finset.univ.erase i0, B' i a l * Xbase a l :=
          Finset.sum_congr rfl fun l hl => by
            have hl0 : l.1 ≠ 0 := fun h0 => Finset.ne_of_mem_erase hl (Fin.ext h0)
            simp only [Xtilde, Xbase, Matrix.of_apply, hl0, ↓reduceDIte]
        rw [h0L, h0R, zero_add, hrest]
      have hB'_eq : ∀ i : Fin k, matDot (B' i) Xtilde = c' i := fun i => by
        by_cases hi : i.1 < t
        · rw [hdot_split i, hB'col0 i]
          have h1 := hx₀ ⟨i.1, hi⟩
          have hidx : (⟨i.1, by omega⟩ : Fin k) = i := Fin.ext rfl
          rw [hidx] at h1; rw [h1]; ring
        · have hi_eq : i = ⟨t + (i.1 - t), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hdot_split i, hB'col0 i]
          have hz := hcol_zero ⟨i.1 - t, by omega⟩
          rw [← hi_eq] at hz; rw [hz, zero_dotProduct, zero_add]
          have hbase_eq : matDot (B' i) Xbase = matDot (C ⟨i.1 - t, by omega⟩) Xrest := by
            simp only [matDot, C, Matrix.of_apply]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
            have h0 : B' i a i0 * Xbase a i0 = 0 := by simp [Xbase, i0]
            rw [h0, zero_add]; symm
            refine Finset.sum_nbij (fun l : Fin (m + d) => (⟨l.1 + 1, by omega⟩ : Fin (m + (d + 1))))
              (fun l _ => Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp [i0] at this; omega, Finset.mem_univ _⟩)
              (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
              (fun l hl => by
                have hl0 : l.1 ≠ 0 := fun h0 => Finset.ne_of_mem_erase hl (Fin.ext h0)
                exact ⟨⟨l.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
              (fun l _ => by simp [Xbase, ← hi_eq])
          rw [hbase_eq, hC_eq ⟨i.1 - t, by omega⟩, ← hi_eq]
      refine ⟨Xtilde * Q.1, (Q⁻¹).1 * Rtilde, ?_, ?_⟩
      · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q.1 (Q⁻¹).1, Q.mul_inv, Matrix.one_mul, hXtilde_Rtilde]
      · refine eq_of_unit_row_transform_eq E (fun s => matDot (A s) (Xtilde * Q.1)) c fun i => ?_
        have h1 : matDot (B' i) Xtilde = ∑ s : Fin k, E.1 i s * matDot (A s) (Xtilde * Q.1) := by
          simp only [B', B, matDot_sum_left, matDot_smul_left, matDot_mul_right]
        rw [← h1, hB'_eq i]

/-- Submodule-form wrapper of `full_row_rank_of_codim_le_b_sub_m_add_2`. -/
private lemma affine_sheet_full_row_rank_m3 {K : Type*} [Field K] {m b' : ℕ}
    (hm : 3 ≤ m) (hmb : m ≤ b')
    (X₀ : Matrix (Fin m) (Fin b') K) (U : Submodule K (Matrix (Fin m) (Fin b') K))
    (hcod : m * b' - finrank K U ≤ b' - m + 2) :
    ∃ u ∈ U, LinearIndependent K (fun i : Fin m => (X₀ + u) i) := by
  classical
  rcases Nat.exists_eq_add_of_le hmb with ⟨d', rfl⟩
  let k := finrank K (Matrix (Fin m) (Fin (m + d')) K ⧸ U)
  have hk_le : k ≤ d' + 2 := by
    have hq := Submodule.finrank_quotient_add_finrank U
    have hM : finrank K (Matrix (Fin m) (Fin (m + d')) K) = m * (m + d') := by
      rw [Module.finrank_matrix]; simp
    dsimp only [k] at hq ⊢; omega
  let Bq := Module.finBasisOfFinrankEq K (Matrix (Fin m) (Fin (m + d')) K ⧸ U) rfl
  let φ : Fin k → Matrix (Fin m) (Fin (m + d')) K →ₗ[K] K := fun r => (Bq.coord r).comp U.mkQ
  let A : Fin k → Matrix (Fin m) (Fin (m + d')) K := fun r =>
    Matrix.of fun i j => φ r (Matrix.single i j 1)
  have hmat_decomp : ∀ M : Matrix (Fin m) (Fin (m + d')) K,
      M = ∑ i : Fin m, ∑ j : Fin (m + d'), M i j • Matrix.single i j (1 : K) := fun M => by
    ext i j; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single, Matrix.of_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro s _ hsj; simp [hsj]
      · intro h'; exact absurd (Finset.mem_univ j) h'
    · intro r _ hri; exact Finset.sum_eq_zero fun _ _ => by simp [hri]
    · intro h'; exact absurd (Finset.mem_univ i) h'
  have hφ_eq : ∀ r M, φ r M = matDot (A r) M := fun r M => by
    conv_lhs => rw [hmat_decomp M]
    simp only [map_sum, map_smul, smul_eq_mul, matDot, A, Matrix.of_apply]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hA_li : LinearIndependent K A := by
    rw [Fintype.linearIndependent_iff]; intro g hg r
    obtain ⟨M, hM⟩ := Submodule.mkQ_surjective U (Bq r)
    have hsum0 : ∑ s : Fin k, g s * φ s M = 0 := by
      have h1 : matDot (∑ s : Fin k, g s • A s) M = 0 := by rw [hg, matDot_zero_left]
      rw [matDot_sum_left] at h1
      simpa only [matDot_smul_left, hφ_eq] using h1
    have hφM : ∀ s : Fin k, φ s M = if s = r then 1 else 0 := fun s => by
      change Bq.coord s (U.mkQ M) = _
      rw [hM, Module.Basis.coord_apply, Bq.repr_self, Finsupp.single_apply]
      by_cases hsr : s = r
      · subst hsr; simp
      · simp [hsr, Ne.symm hsr]
    simpa [hφM] using hsum0
  obtain ⟨X, R, hXR, hAX⟩ := full_row_rank_of_codim_le_b_sub_m_add_2 hm d' hk_le A hA_li (fun r => φ r X₀)
  have hmemU : X - X₀ ∈ U := by
    rw [← Submodule.Quotient.mk_eq_zero]; change U.mkQ (X - X₀) = 0
    rw [← Bq.sum_repr (U.mkQ (X - X₀))]
    exact Finset.sum_eq_zero fun r _ => by
      have hr : Bq.repr (U.mkQ (X - X₀)) r = 0 := by
        change φ r (X - X₀) = 0; rw [map_sub, hφ_eq r X]; exact sub_eq_zero.mpr (hAX r)
      rw [hr, zero_smul]
  refine ⟨X - X₀, hmemU, ?_⟩
  rw [add_sub_cancel, Fintype.linearIndependent_iff]; intro g hg
  have hXt : Xᵀ *ᵥ g = 0 := funext fun j => by
    simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
      using congrFun hg j
  have hg0 : g = 0 := by
    have := congrArg (Rᵀ *ᵥ ·) hXt
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hXR, Matrix.transpose_one,
      Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact this
  intro i; exact congrFun hg0 i

/-! ### 1.4 Left-Split Surjectivity for `3 ≤ m ≤ b`, `d_Y ≤ b - m`, `a + d_Y ≤ b - m + 2` -/

private def matFrobPerp37 {K : Type*} [Field K] {m b : ℕ}
    (D : Submodule K (Matrix (Fin m) (Fin b) K)) : Submodule K (Matrix (Fin m) (Fin b) K) where
  carrier := { A | ∀ B ∈ D, matDot A B = 0 }
  zero_mem' B _ := matDot_zero_left B
  add_mem' h1 h2 B hB := by rw [matDot_add_left, h1 B hB, h2 B hB, add_zero]
  smul_mem' c _ h B hB := by rw [matDot_smul_left, h B hB, mul_zero]

private lemma finrank_add_finrank_matFrobPerp37 {K : Type*} [Field K] {m b : ℕ}
    (D : Submodule K (Matrix (Fin m) (Fin b) K)) :
    finrank K D + finrank K (matFrobPerp37 D) = m * b := by
  classical
  let e : Matrix (Fin m) (Fin b) K ≃ₗ[K] (Fin m × Fin b → K) :=
    { toFun := fun M p => M p.1 p.2
      invFun := fun f => Matrix.of fun i j => f (i, j)
      left_inv := fun M => by ext i j; rfl
      right_inv := fun f => by funext ⟨i, j⟩; rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let bD := Module.finBasis K D
  let φ : Matrix (Fin m) (Fin b) K →ₗ[K] (Fin (finrank K D) → K) :=
    { toFun := fun A r => matDot A (bD r).1
      map_add' := fun A₁ A₂ => funext fun r => matDot_add_left A₁ A₂ (bD r).1
      map_smul' := fun c A => funext fun r => matDot_smul_left c A (bD r).1 }
  have hker : LinearMap.ker φ = matFrobPerp37 D := by
    ext A; simp only [LinearMap.mem_ker, matFrobPerp37, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    constructor
    · intro h B hB
      have hB_eq : B = ∑ r, bD.repr ⟨B, hB⟩ r • (bD r).1 := by
        have h1 := congrArg Subtype.val (bD.sum_repr ⟨B, hB⟩); rw [Submodule.coe_sum] at h1; exact h1.symm
      rw [hB_eq, matDot_comm, matDot_sum_left]
      exact Finset.sum_eq_zero fun r _ => by
        have hr : matDot A (bD r).1 = 0 := congrFun h r
        rw [matDot_smul_left, matDot_comm, hr, mul_zero]
    · intro h; funext r; exact h (bD r).1 (bD r).2
  have hsurj : Function.Surjective φ := fun c => by
    have hli : LinearIndependent K (fun r => e (bD r).1) :=
      (bD.linearIndependent.map' (e.toLinearMap.comp D.subtype)
        (by rw [LinearMap.ker_comp, e.ker, Submodule.comap_bot, Submodule.ker_subtype]))
    let ev : Fin (finrank K D) → (Fin (m * b) → K) := fun r t =>
      e (bD r).1 (finProdFinEquiv.symm t)
    have hev_li : LinearIndependent K ev := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      refine Fintype.linearIndependent_iff.mp hli g (funext fun p => ?_)
      have ht := congrFun hg (finProdFinEquiv p)
      simp only [ev, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Equiv.symm_apply_apply] at ht
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using ht
    obtain ⟨y, hy⟩ := dot_surj_of_li ev hev_li c
    refine ⟨e.symm (fun p => y (finProdFinEquiv p)), funext fun r => ?_⟩
    change matDot (e.symm (fun p => y (finProdFinEquiv p))) (bD r).1 = c r
    rw [← hy r]; simp only [matDot, dotProduct, ev]
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp finProdFinEquiv.symm]
    refine Finset.sum_congr rfl fun t _ => ?_
    change y (finProdFinEquiv (finProdFinEquiv.symm t)) * (bD r).1 (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2 =
      (bD r).1 (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2 * y t
    rw [Equiv.apply_symm_apply, mul_comm]
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun, hker,
    Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin, Module.finrank_self, mul_one] at hrn
  exact hrn

private lemma mul_transpose_surjective_of_avoids_perp37 {K : Type*} [Field K] {m b : ℕ}
    (D : Submodule K (Matrix (Fin m) (Fin b) K)) (X : Matrix (Fin m) (Fin b) K)
    (hXlin : LinearIndependent K (fun i : Fin m => X i))
    (havoid : ∀ M ∈ matFrobPerp37 D,
      (∀ i : Fin m, M i ∈ Submodule.span K (Set.range fun r : Fin m => X r)) → M = 0)
    (M0 : Matrix (Fin m) (Fin m) K) :
    ∃ B ∈ D, X * Bᵀ = M0 := by
  classical
  let ΦX : D →ₗ[K] Matrix (Fin m) (Fin m) K :=
    { toFun := fun B => X * B.1ᵀ
      map_add' := fun B₁ B₂ => by simp [Matrix.transpose_add, Matrix.mul_add]
      map_smul' := fun c B => by simp [Matrix.transpose_smul, Matrix.mul_smul] }
  have hsurj : Function.Surjective ΦX := by
    by_contra hns
    have hne_top : LinearMap.range ΦX ≠ ⊤ := fun h => hns (LinearMap.range_eq_top.mp h)
    have hq_pos : 0 < finrank K (Matrix (Fin m) (Fin m) K ⧸ LinearMap.range ΦX) := by
      by_contra h0; push Not at h0
      have hq0 : finrank K (Matrix (Fin m) (Fin m) K ⧸ LinearMap.range ΦX) = 0 := by omega
      have hsum := Submodule.finrank_quotient_add_finrank (LinearMap.range ΦX)
      rw [hq0, zero_add] at hsum; exact hne_top (Submodule.eq_top_of_finrank_eq hsum)
    let Bq := Module.finBasis K (Matrix (Fin m) (Fin m) K ⧸ LinearMap.range ΦX)
    let idx : Fin (finrank K (Matrix (Fin m) (Fin m) K ⧸ LinearMap.range ΦX)) := ⟨0, hq_pos⟩
    let ψ : Matrix (Fin m) (Fin m) K →ₗ[K] K := (Bq.coord idx).comp (LinearMap.range ΦX).mkQ
    let C : Matrix (Fin m) (Fin m) K := Matrix.of fun i j => ψ (Matrix.single i j 1)
    have hψ_dot : ∀ M : Matrix (Fin m) (Fin m) K, ψ M = matDot C M := fun M => by
      have hdecomp : M = ∑ i : Fin m, ∑ j : Fin m, M i j • Matrix.single i j (1 : K) := by
        ext i' j'; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single i']
        · rw [Finset.sum_eq_single j']
          · simp [Matrix.single]
          · intro j _ hjs; simp [Matrix.single, hjs]
          · intro hm; exact absurd (Finset.mem_univ j') hm
        · intro i _ hir; exact Finset.sum_eq_zero fun _ _ => by simp [Matrix.single, hir]
        · intro hm; exact absurd (Finset.mem_univ i') hm
      conv_lhs => rw [hdecomp]
      simp only [map_sum, map_smul, smul_eq_mul, matDot, C, Matrix.of_apply]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hC_ne : C ≠ 0 := fun hC0 => by
      have h1 : Bq.coord idx (Bq idx) = 1 := by simp
      obtain ⟨M, hM⟩ := Submodule.mkQ_surjective (LinearMap.range ΦX) (Bq idx)
      have h0 : ψ M = 0 := by rw [hψ_dot, hC0, matDot_zero_left]
      change Bq.coord idx ((LinearMap.range ΦX).mkQ M) = 0 at h0
      rw [hM, h1] at h0; exact one_ne_zero h0
    have hCtX_mem : Cᵀ * X ∈ matFrobPerp37 D := fun B hB => by
      rw [matDot_transpose_mul_eq, ← hψ_dot (X * Bᵀ)]
      change Bq.coord idx ((LinearMap.range ΦX).mkQ (ΦX ⟨B, hB⟩)) = 0
      have : (LinearMap.range ΦX).mkQ (ΦX ⟨B, hB⟩) = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact ⟨⟨B, hB⟩, rfl⟩
      rw [this, map_zero]
    have hCtX_rows : ∀ j : Fin m, (Cᵀ * X) j ∈ Submodule.span K (Set.range fun r : Fin m => X r) := fun j => by
      have hrow : (Cᵀ * X) j = ∑ r : Fin m, C r j • X r := funext fun t => by
        simp [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [hrow]; exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
    have hCtX0 : Cᵀ * X = 0 := havoid (Cᵀ * X) hCtX_mem hCtX_rows
    apply hC_ne; ext i j
    have hrow0 : ∑ r : Fin m, C r j • X r = 0 := funext fun t => by
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        using congrFun (congrFun hCtX0 j) t
    exact Fintype.linearIndependent_iff.mp hXlin (fun r => C r j) hrow0 i
  obtain ⟨⟨B, hB⟩, hEq⟩ := hsurj M0
  exact ⟨B, hB, hEq⟩

private def zeroSliceRight {K : Type*} [Field K] {m b : ℕ}
    (W : Submodule K (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K)) :
    Submodule K (Matrix (Fin m) (Fin b) K) where
  carrier := { Y | ((0 : Matrix (Fin m) (Fin b) K), Y) ∈ W }
  zero_mem' := W.zero_mem
  add_mem' h1 h2 := by simpa using W.add_mem h1 h2
  smul_mem' c _ h := by simpa using W.smul_mem c h

/-- Upgraded left-split surjectivity (`3 ≤ m ≤ b`, `d_Y ≤ b - m`, `a + d_Y ≤ b - m + 2`). -/
private lemma matmul_surjective_from_left_split_m3 {K : Type*} [Field K] {m b : ℕ}
    (hm : 3 ≤ m) (hmb : m ≤ b)
    (z₀ : Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K)
    (W : Submodule K (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K))
    (hDY_le : m * b - finrank K (zeroSliceRight W) ≤ b - m)
    (hcod : 2 * m * b - (b - m + 2) ≤ finrank K W)
    (T : Matrix (Fin m) (Fin m) K) :
    ∃ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ = T := by
  classical
  have hdimMat : finrank K (Matrix (Fin m) (Fin b) K) = m * b := by rw [Module.finrank_matrix]; simp
  let U : Submodule K (Matrix (Fin m) (Fin b) K) := W.map (LinearMap.fst K _ _)
  let D : Submodule K (Matrix (Fin m) (Fin b) K) := zeroSliceRight W
  have hUD : finrank K U + finrank K D = finrank K W := by
    let φ : W →ₗ[K] Matrix (Fin m) (Fin b) K := (LinearMap.fst K _ _).comp W.subtype
    have hrg : LinearMap.range φ = U := by
      ext X; simp only [LinearMap.mem_range, φ, LinearMap.comp_apply, Submodule.coe_subtype,
        LinearMap.fst_apply, U, Submodule.mem_map]
      exact ⟨fun ⟨⟨p, hp⟩, h⟩ => ⟨p, hp, h⟩, fun ⟨p, hp, h⟩ => ⟨⟨p, hp⟩, h⟩⟩
    let eD : LinearMap.ker φ ≃ₗ[K] D :=
      { toFun := fun v => ⟨v.1.1.2, by
          have heq : ((0 : Matrix (Fin m) (Fin b) K), v.1.1.2) = v.1.1 := Prod.ext (v.2 : v.1.1.1 = 0).symm rfl
          change ((0 : Matrix (Fin m) (Fin b) K), v.1.1.2) ∈ W; rw [heq]; exact v.1.2⟩
        invFun := fun y => ⟨⟨(0, y.1), y.2⟩, rfl⟩
        left_inv := fun v => by apply Subtype.ext; apply Subtype.ext; exact Prod.ext (v.2 : v.1.1.1 = 0).symm rfl
        right_inv := fun _ => by apply Subtype.ext; rfl
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rwa [hrg, eD.finrank_eq] at hrn
  have hU_le : finrank K U ≤ m * b := by rw [← hdimMat]; exact Submodule.finrank_le _
  have hD_le : finrank K D ≤ m * b := by rw [← hdimMat]; exact Submodule.finrank_le _
  let a := m * b - finrank K U
  let d := m * b - finrank K D
  have had : a + d ≤ b - m + 2 := by
    have h2mb : 2 * m * b = m * b + m * b := by ring
    dsimp only [a, d]; omega
  have hdimDperp : finrank K (matFrobPerp37 D) = d := by
    have h := finrank_add_finrank_matFrobPerp37 D; dsimp only [d]; omega
  obtain ⟨H, hdimH', hH_nonzero⟩ := row_filtration_hitting_subspace (matFrobPerp37 D)
  have hdimH : finrank K H ≤ d := by omega
  let b' : ℕ := finrank K ((Fin b → K) ⧸ H)
  have hb'_eq : b' + finrank K H = b := by
    have h := Submodule.finrank_quotient_add_finrank H; simpa using h
  have hmb' : m ≤ b' := by dsimp only [d, D] at hdimH; omega
  let eQ : ((Fin b → K) ⧸ H) ≃ₗ[K] (Fin b' → K) := LinearEquiv.ofFinrankEq _ _ (by simp [b'])
  let qVec : (Fin b → K) →ₗ[K] (Fin b' → K) := eQ.toLinearMap.comp H.mkQ
  have hqVec_surj : Function.Surjective qVec := eQ.surjective.comp (Submodule.mkQ_surjective H)
  have hqVec_ker : ∀ v, qVec v = 0 ↔ v ∈ H := fun v => by simp [qVec, Submodule.Quotient.mk_eq_zero]
  let proj : Matrix (Fin m) (Fin b) K →ₗ[K] Matrix (Fin m) (Fin b') K :=
    { toFun := fun A => Matrix.of fun i => qVec (A i)
      map_add' := fun A B => by ext i t; change qVec (A i + B i) t = qVec (A i) t + qVec (B i) t; rw [map_add]; rfl
      map_smul' := fun c A => by ext i t; change qVec (c • A i) t = c * qVec (A i) t; rw [map_smul]; rfl }
  have hproj_surj : Function.Surjective proj := fun A' => by
    choose f hf using fun i : Fin m => hqVec_surj (A' i)
    exact ⟨Matrix.of f, by ext i t; exact congrFun (hf i) t⟩
  let U' : Submodule K (Matrix (Fin m) (Fin b') K) := U.map proj
  have hU'_codim : m * b' - finrank K U' ≤ b' - m + 2 := by
    let ψ : Matrix (Fin m) (Fin b) K →ₗ[K] (Matrix (Fin m) (Fin b') K ⧸ U') := U'.mkQ.comp proj
    have hψ_surj : Function.Surjective ψ := (Submodule.mkQ_surjective U').comp hproj_surj
    have hU_le_ker : U ≤ LinearMap.ker ψ := fun u hu => by
      change U'.mkQ (proj u) = 0; rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact ⟨u, hu, rfl⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker ψ
    rw [LinearMap.range_eq_top.mpr hψ_surj, finrank_top, hdimMat] at hrn
    have hq_dim := Submodule.finrank_quotient_add_finrank U'
    have hdimMat' : finrank K (Matrix (Fin m) (Fin b') K) = m * b' := by rw [Module.finrank_matrix]; simp
    rw [hdimMat'] at hq_dim
    have hker_ge : finrank K U ≤ finrank K (LinearMap.ker ψ) := Submodule.finrank_mono hU_le_ker
    dsimp only [a] at had; omega
  obtain ⟨u', ⟨u, hu, rfl⟩, hlin'⟩ := affine_sheet_full_row_rank_m3 hm hmb' (proj z₀.1) U' hU'_codim
  obtain ⟨w₁, hw₁, hw₁_fst⟩ := hu
  let X : Matrix (Fin m) (Fin b) K := z₀.1 + w₁.1
  let Y₀ : Matrix (Fin m) (Fin b) K := z₀.2 + w₁.2
  have hX_modH : ∀ c : Fin m → K, (∑ i : Fin m, c i • X i) ∈ H → c = 0 := fun c hc => by
    have hq0 : ∑ i : Fin m, c i • (proj z₀.1 + proj u) i = 0 := by
      have heq : (∑ i : Fin m, c i • (proj z₀.1 + proj u) i) = qVec (∑ i : Fin m, c i • X i) := by
        rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul]; congr 1
        change qVec (z₀.1 i) + qVec (u i) = qVec (z₀.1 i + w₁.1 i)
        rw [← map_add, show w₁.1 = u from hw₁_fst]
      rw [heq]; exact (hqVec_ker _).mpr hc
    funext i; exact Fintype.linearIndependent_iff.mp hlin' c hq0 i
  have hXlin : LinearIndependent K (fun i : Fin m => X i) := by
    rw [Fintype.linearIndependent_iff]; intro c hc; exact congrFun (hX_modH c (hc ▸ H.zero_mem))
  have havoid : ∀ M ∈ matFrobPerp37 D,
      (∀ i : Fin m, M i ∈ Submodule.span K (Set.range fun r : Fin m => X r)) → M = 0 := fun M hM hrows => by
    by_contra hMne
    obtain ⟨j, hjne, hjH⟩ := hH_nonzero M hM hMne
    have hj_sp := hrows j
    rw [Submodule.mem_span_range_iff_exists_fun] at hj_sp
    obtain ⟨c, hc⟩ := hj_sp
    have hc0 : c = 0 := hX_modH c (hc.symm ▸ hjH)
    apply hjne; rw [← hc, hc0]; simp
  obtain ⟨B, hBD, hB⟩ := mul_transpose_surjective_of_avoids_perp37 D X hXlin havoid (T - X * Y₀ᵀ)
  refine ⟨w₁ + (0, B), W.add_mem hw₁ hBD, ?_⟩
  have h1 : (z₀ + (w₁ + (0, B))).1 = X := by change z₀.1 + (w₁.1 + 0) = z₀.1 + w₁.1; simp
  have h2 : (z₀ + (w₁ + (0, B))).2 = Y₀ + B := by change z₀.2 + (w₁.2 + B) = (z₀.2 + w₁.2) + B; abel
  rw [h1, h2, Matrix.transpose_add, Matrix.mul_add, hB, add_sub_cancel]

/-! ### 1.5 Greedy Subspace Separation & Avoiding `d`-Subspace Lemma -/

/-- Any `q`-dim matrix subspace `S ≤ K^{m × b}` has a linearly independent `q`-tuple
`w : Fin q → K^b` (`q ≤ b`) on which `evalOnTuple w` is injective on `S`. -/
private lemma greedy_injective_tuple {K : Type*} [Field K] {m b : ℕ}
    (S : Submodule K (Matrix (Fin m) (Fin b) K)) :
    ∀ (j : ℕ) (_hj : j ≤ b),
      ∃ (t : ℕ) (_ht : t ≤ j) (w : Fin t → (Fin b → K)),
        LinearIndependent K w ∧
        min j (finrank K S) ≤ finrank K (S.map (evalOnTuple w)) := by
  intro j
  induction j with
  | zero =>
    intro _; exact ⟨0, le_rfl, Fin.elim0, linearIndependent_empty_type, by simp⟩
  | succ j ih =>
    intro hj
    obtain ⟨t, ht, w, hw_li, hrank⟩ := ih (by omega)
    by_cases hfull : finrank K S ≤ finrank K (S.map (evalOnTuple w))
    · exact ⟨t, by omega, w, hw_li, by omega⟩
    · by_cases halready : j + 1 ≤ finrank K (S.map (evalOnTuple w))
      · exact ⟨t, by omega, w, hw_li, by omega⟩
      · let φ : S →ₗ[K] (Fin t → Fin m → K) := (evalOnTuple w).comp S.subtype
        have hrg : LinearMap.range φ = S.map (evalOnTuple w) := by
          ext x; simp [φ, Submodule.mem_map]
        have hrn := LinearMap.finrank_range_add_finrank_ker φ
        rw [hrg] at hrn
        have hker_pos : 0 < finrank K (LinearMap.ker φ) := by omega
        obtain ⟨⟨M, hMS⟩, hMker, hMne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
          (p := LinearMap.ker φ) (fun hbot => by rw [hbot, finrank_bot] at hker_pos; omega)
        have hM_ne0 : M ≠ 0 := fun h0 => hMne (Subtype.ext h0)
        have ⟨v, hv_ne⟩ : ∃ v : Fin b → K, M *ᵥ v ≠ 0 := by
          by_contra h; push Not at h; apply hM_ne0; ext i l
          have := congrFun (h (Pi.single l 1)) i; simpa [Matrix.mulVec_single] using this
        have hv_not : v ∉ Submodule.span K (Set.range w) := fun hv => by
          rw [Submodule.mem_span_range_iff_exists_fun] at hv
          obtain ⟨g, hg⟩ := hv
          apply hv_ne; rw [← hg, Matrix.mulVec_sum]
          exact Finset.sum_eq_zero fun i _ => by
            rw [Matrix.mulVec_smul, show M *ᵥ w i = 0 from congrFun hMker i, smul_zero]
        let w' : Fin (t + 1) → (Fin b → K) := Fin.snoc (α := fun _ => Fin b → K) w v
        have hw'_li : LinearIndependent K w' := li_snoc_of_not_mem_span hw_li hv_not
        let φ' : S →ₗ[K] (Fin (t + 1) → Fin m → K) := (evalOnTuple w').comp S.subtype
        have hrg' : LinearMap.range φ' = S.map (evalOnTuple w') := by
          ext x; simp [φ', Submodule.mem_map]
        have hker_lt : LinearMap.ker φ' < LinearMap.ker φ := by
          refine lt_of_le_of_ne (fun x hx => ?_) (fun heq => ?_)
          · funext i
            have hi := congrFun hx i.castSucc
            change x.1 *ᵥ w i = 0
            simpa [φ', evalOnTuple, w', Fin.snoc_castSucc] using hi
          · have hmem' : (⟨M, hMS⟩ : S) ∈ LinearMap.ker φ' := heq ▸ hMker
            have hlast := congrFun hmem' (Fin.last t)
            exact hv_ne (by simpa [φ', evalOnTuple, w', Fin.snoc_last] using hlast)
        have hker_dim_lt : finrank K (LinearMap.ker φ') < finrank K (LinearMap.ker φ) :=
          Submodule.finrank_lt_finrank_of_lt hker_lt
        have hrn' := LinearMap.finrank_range_add_finrank_ker φ'
        rw [hrg'] at hrn'
        exact ⟨t + 1, by omega, w', hw'_li, by omega⟩

/-- **Greedy Subspace Separation:** If `d ≥ 1`, `d ≤ b`, `d + 1 ≤ finrank K S`, and some
`v₀ ∈ K^b` gives `2 ≤ finrank K (S.map (evalMatRight v₀))`, then there is a linearly independent
`d`-tuple `n : Fin d → K^b` achieving `d + 1 ≤ finrank K (S.map (evalOnTuple n))`. -/
private lemma greedy_subspace_separation {K : Type*} [Field K] {m b d : ℕ}
    (hd : 1 ≤ d) (hdb : d ≤ b)
    (S : Submodule K (Matrix (Fin m) (Fin b) K)) (hdim : d + 1 ≤ finrank K S)
    (h2 : ∃ v₀ : Fin b → K, 2 ≤ finrank K (S.map (evalMatRight v₀))) :
    ∃ n : Fin d → (Fin b → K), LinearIndependent K n ∧
      d + 1 ≤ finrank K (S.map (evalOnTuple n)) := by
  classical
  have hstep : ∀ (j : ℕ), 1 ≤ j → j ≤ d →
      ∃ n : Fin j → (Fin b → K), LinearIndependent K n ∧
        j + 1 ≤ finrank K (S.map (evalOnTuple n)) := by
    intro j hj1
    induction j with
    | zero => omega
    | succ j' ih =>
      intro hjd
      by_cases hj'0 : j' = 0
      · subst hj'0
        obtain ⟨v₀, hv₀⟩ := h2
        have hv₀_ne : v₀ ≠ 0 := fun h0 => by
          have hbot : S.map (evalMatRight (0 : Fin b → K)) = ⊥ :=
            Submodule.eq_bot_iff _ |>.mpr fun y hy => by
              rcases Submodule.mem_map.mp hy with ⟨M, _, rfl⟩; simp [evalMatRight]
          rw [h0, hbot, finrank_bot] at hv₀; omega
        refine ⟨![v₀], li_singleton hv₀_ne, ?_⟩
        let e1 : (Fin 1 → Fin m → K) ≃ₗ[K] (Fin m → K) :=
          { toFun := fun f => f 0
            invFun := fun y _ => y
            left_inv := fun f => funext fun i => by fin_cases i; rfl
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        have hmap : (S.map (evalOnTuple ![v₀])).map e1.toLinearMap = S.map (evalMatRight v₀) := by
          ext y; simp only [Submodule.mem_map, e1, LinearMap.coe_mk, AddHom.coe_mk, evalOnTuple, evalMatRight]
          constructor
          · rintro ⟨_, ⟨M, hM, rfl⟩, rfl⟩; exact ⟨M, hM, rfl⟩
          · rintro ⟨M, hM, rfl⟩; exact ⟨fun _ => M *ᵥ v₀, ⟨M, hM, funext fun i => by fin_cases i; rfl⟩, rfl⟩
        rw [← LinearEquiv.finrank_map_eq e1, hmap]; exact hv₀
      · obtain ⟨w, hw_li, hw_rk⟩ := ih (by omega) (by omega)
        by_cases halready : j' + 2 ≤ finrank K (S.map (evalOnTuple w))
        · have hsp_lt : finrank K (Submodule.span K (Set.range w)) < b := by
            rw [finrank_span_eq_card hw_li, Fintype.card_fin]; omega
          have ⟨v, hv_not⟩ : ∃ v : Fin b → K, v ∉ Submodule.span K (Set.range w) := by
            by_contra hall; push Not at hall
            rw [Submodule.eq_top_iff'.mpr hall, finrank_top, Module.finrank_fin_fun] at hsp_lt; omega
          let w' : Fin (j' + 1) → (Fin b → K) := Fin.snoc (α := fun _ => Fin b → K) w v
          refine ⟨w', li_snoc_of_not_mem_span hw_li hv_not, ?_⟩
          let proj : (Fin (j' + 1) → Fin m → K) →ₗ[K] (Fin j' → Fin m → K) :=
            { toFun := fun f i => f i.castSucc
              map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          have hmap : (S.map (evalOnTuple w')).map proj = S.map (evalOnTuple w) := by
            ext y; simp only [Submodule.mem_map, proj, LinearMap.coe_mk, AddHom.coe_mk, evalOnTuple, w']
            constructor
            · rintro ⟨_, ⟨M, hM, rfl⟩, rfl⟩
              exact ⟨M, hM, funext fun i => by simp [Fin.snoc_castSucc]⟩
            · rintro ⟨M, hM, rfl⟩
              exact ⟨fun i => M *ᵥ Fin.snoc (α := fun _ => Fin b → K) w v i, ⟨M, hM, rfl⟩,
                funext fun i => by simp [Fin.snoc_castSucc]⟩
          have hle := Submodule.finrank_map_le proj (S.map (evalOnTuple w'))
          rw [hmap] at hle; omega
        · let φ : S →ₗ[K] (Fin j' → Fin m → K) := (evalOnTuple w).comp S.subtype
          have hrg : LinearMap.range φ = S.map (evalOnTuple w) := by
            ext x; simp [φ, Submodule.mem_map]
          have hrn := LinearMap.finrank_range_add_finrank_ker φ
          rw [hrg] at hrn
          have hker_pos : 0 < finrank K (LinearMap.ker φ) := by omega
          obtain ⟨⟨M, hMS⟩, hMker, hMne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
            (p := LinearMap.ker φ) (fun hbot => by rw [hbot, finrank_bot] at hker_pos; omega)
          have hM_ne0 : M ≠ 0 := fun h0 => hMne (Subtype.ext h0)
          have ⟨v, hv_ne⟩ : ∃ v : Fin b → K, M *ᵥ v ≠ 0 := by
            by_contra h; push Not at h; apply hM_ne0; ext i l
            have := congrFun (h (Pi.single l 1)) i; simpa [Matrix.mulVec_single] using this
          have hv_not : v ∉ Submodule.span K (Set.range w) := fun hv => by
            rw [Submodule.mem_span_range_iff_exists_fun] at hv
            obtain ⟨g, hg⟩ := hv
            apply hv_ne; rw [← hg, Matrix.mulVec_sum]
            exact Finset.sum_eq_zero fun i _ => by
              rw [Matrix.mulVec_smul, show M *ᵥ w i = 0 from congrFun hMker i, smul_zero]
          let w' : Fin (j' + 1) → (Fin b → K) := Fin.snoc (α := fun _ => Fin b → K) w v
          let φ' : S →ₗ[K] (Fin (j' + 1) → Fin m → K) := (evalOnTuple w').comp S.subtype
          have hrg' : LinearMap.range φ' = S.map (evalOnTuple w') := by
            ext x; simp [φ', Submodule.mem_map]
          have hker_lt : LinearMap.ker φ' < LinearMap.ker φ := by
            refine lt_of_le_of_ne (fun x hx => funext fun i => by
              change x.1 *ᵥ w i = 0
              simpa [φ', evalOnTuple, w', Fin.snoc_castSucc] using congrFun hx i.castSucc) (fun heq => ?_)
            have hmem' : (⟨M, hMS⟩ : S) ∈ LinearMap.ker φ' := heq ▸ hMker
            exact hv_ne (by simpa [φ', evalOnTuple, w', Fin.snoc_last] using congrFun hmem' (Fin.last j'))
          have hrn' := LinearMap.finrank_range_add_finrank_ker φ'
          rw [hrg'] at hrn'
          have hlt := Submodule.finrank_lt_finrank_of_lt hker_lt
          exact ⟨w', li_snoc_of_not_mem_span hw_li hv_not, by omega⟩
  exact hstep d hd le_rfl

/-- **Avoiding `d`-Subspace Lemma (Subcase 2b, `3 ≤ m`, `1 ≤ d`, `b = m + d`, EVERY field `K`):**
If `U : Fin (d + 1) → Mat_{m × b}(K)` has linearly independent evaluations on some `d`-tuple `n`,
then for EVERY nonzero `v₀ ∈ K^b`, there exists a linearly independent `d`-tuple `n'` with
`v₀ ∉ span(n')` on which `U` STILL has linearly independent evaluations! -/
private lemma exists_avoiding_d_subspace_rank_d_add_1 {K : Type*} [Field K] {m d : ℕ}
    (hm : 3 ≤ m) (hd : 1 ≤ d)
    (U : Fin (d + 1) → Matrix (Fin m) (Fin (m + d)) K)
    (n : Fin d → (Fin (m + d) → K)) (hn : LinearIndependent K n)
    (hU_n : LinearIndependent K (fun r : Fin (d + 1) => evalOnTuple n (U r)))
    (v₀ : Fin (m + d) → K) (hv₀ : v₀ ≠ 0) :
    ∃ n' : Fin d → (Fin (m + d) → K), LinearIndependent K n' ∧
      v₀ ∉ Submodule.span K (Set.range n') ∧
      LinearIndependent K (fun r : Fin (d + 1) => evalOnTuple n' (U r)) := by
  classical
  let b := m + d
  let N : Submodule K (Fin b → K) := Submodule.span K (Set.range n)
  by_cases hv₀N : v₀ ∉ N
  · exact ⟨n, hn, hv₀N, hU_n⟩
  push Not at hv₀N
  -- Split `K^b = (K ∙ v₀) ⊕ H`, `N = (K ∙ v₀) ⊕ N_H`.
  let Lv : Submodule K (Fin b → K) := Submodule.span K {v₀}
  obtain ⟨H, hLH⟩ := Submodule.exists_isCompl Lv
  have hLv_dim : finrank K Lv = 1 := finrank_span_singleton hv₀
  have hH_dim : finrank K H = b - 1 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq Lv H
    rw [hLH.sup_eq_top, hLH.inf_eq_bot, finrank_top, finrank_bot, add_zero, hLv_dim,
      Module.finrank_fin_fun] at h
    omega
  have hv₀_not_H : v₀ ∉ H := fun hH => hv₀ <| by
    have hinf : v₀ ∈ Lv ⊓ H := ⟨Submodule.subset_span rfl, hH⟩
    rwa [hLH.inf_eq_bot, Submodule.mem_bot] at hinf
  let NH : Submodule K (Fin b → K) := N ⊓ H
  have hN_dim : finrank K N = d := by rw [finrank_span_eq_card hn, Fintype.card_fin]
  have hNH_dim : finrank K NH = d - 1 := by
    have hsup : N ⊔ H = ⊤ := top_unique (by
      rw [← hLH.sup_eq_top]; exact sup_le_sup_right (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv₀N)) H)
    have h := Submodule.finrank_sup_add_finrank_inf_eq N H
    rw [hsup, finrank_top, Module.finrank_fin_fun, hN_dim, hH_dim] at h; dsimp only [NH]; omega
  have hN_eq : Lv ⊔ NH = N := by
    refine le_antisymm (sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv₀N)) inf_le_left) fun x hx => ?_
    have htop : x ∈ Lv ⊔ H := by rw [hLH.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp htop with ⟨a, ha, y, hy, rfl⟩
    have haN : a ∈ N := (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv₀N)) ha
    have hyN : y ∈ N := by simpa using N.sub_mem hx haN
    exact Submodule.mem_sup.mpr ⟨a, ha, y, ⟨hyN, hy⟩, rfl⟩
  let S : Submodule K (Matrix (Fin m) (Fin b) K) := Submodule.span K (Set.range U)
  have hU_li : LinearIndependent K U := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    refine Fintype.linearIndependent_iff.mp hU_n g ?_
    simp only [← map_smul, ← map_sum, hg, map_zero]
  have hS_dim : finrank K S = d + 1 := by rw [finrank_span_eq_card hU_li, Fintype.card_fin]
  have hS_inj_N : ∀ M ∈ S, M *ᵥ v₀ = 0 → (∀ y ∈ NH, M *ᵥ y = 0) → M = 0 := fun M hMS hMv hMNH => by
    rw [Submodule.mem_span_range_iff_exists_fun] at hMS
    obtain ⟨g, rfl⟩ := hMS
    have heval0 : ∑ r : Fin (d + 1), g r • evalOnTuple n (U r) = 0 := by
      simp only [← map_smul, ← map_sum]; funext j
      change (∑ r : Fin (d + 1), g r • U r) *ᵥ n j = 0
      have hnj : n j ∈ Lv ⊔ NH := hN_eq.symm ▸ Submodule.subset_span ⟨j, rfl⟩
      rcases Submodule.mem_sup.mp hnj with ⟨a, ha, y, hy, hEq⟩
      rcases Submodule.mem_span_singleton.mp ha with ⟨t, rfl⟩
      rw [← hEq, Matrix.mulVec_add, Matrix.mulVec_smul, hMv, hMNH y hy, smul_zero, add_zero]
    have hg0 := Fintype.linearIndependent_iff.mp hU_n g heval0
    exact Finset.sum_eq_zero fun r _ => by rw [hg0 r, zero_smul]
  -- Helper: from injective `evalOnTuple n'` on `S`, conclude `LinearIndependent K (evalOnTuple n' ∘ U)`.
  have hli_of_inj : ∀ (n' : Fin d → (Fin b → K)),
      (∀ M ∈ S, evalOnTuple n' M = 0 → M = 0) →
      LinearIndependent K (fun r : Fin (d + 1) => evalOnTuple n' (U r)) := fun n' hinj => by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hM0 : ∑ r : Fin (d + 1), g r • U r = 0 := hinj _ (S.sum_mem fun r _ =>
      S.smul_mem _ (Submodule.subset_span ⟨r, rfl⟩)) (by rw [map_sum]; simpa only [map_smul] using hg)
    exact Fintype.linearIndependent_iff.mp hU_li g hM0
  -- Coordinate basis `eH` for `H` (`b - 1 = m + d - 1`).
  let bH := (Module.finBasis K H).reindex (finCongr hH_dim)
  let eH : Fin (b - 1) → (Fin b → K) := fun j => (bH j).1
  let resH : Matrix (Fin m) (Fin b) K →ₗ[K] Matrix (Fin m) (Fin (b - 1)) K :=
    { toFun := fun M => Matrix.of fun i j => (M *ᵥ eH j) i
      map_add' := fun A B => by ext i j; simp [Matrix.add_mulVec]
      map_smul' := fun c A => by ext i j; simp [Matrix.smul_mulVec] }
  have hresH_mulVec : ∀ (M : Matrix (Fin m) (Fin b) K) (x : Fin (b - 1) → K),
      resH M *ᵥ x = M *ᵥ (∑ j : Fin (b - 1), x j • eH j) := fun M x => by
    ext i; simp only [resH, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, Matrix.of_apply,
      dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hresH_zero_iff : ∀ M : Matrix (Fin m) (Fin b) K, resH M = 0 ↔ ∀ h ∈ H, M *ᵥ h = 0 := fun M => by
    constructor
    · intro h0 h hh
      have hh_eq : h = ∑ j : Fin (b - 1), bH.repr ⟨h, hh⟩ j • eH j := by
        have h1 := congrArg Subtype.val (bH.sum_repr ⟨h, hh⟩); rw [Submodule.coe_sum] at h1; exact h1.symm
      rw [hh_eq, ← hresH_mulVec, h0, Matrix.zero_mulVec]
    · intro hall; ext i j; change (M *ᵥ eH j) i = 0; rw [hall (eH j) (bH j).2]; rfl
  let SH : Submodule K (Matrix (Fin m) (Fin (b - 1)) K) := S.map resH
  -- Helper for building `n' = Fin.cons (v₀ + h) w` when `w : Fin (d - 1) → H` separates `SH`!
  have hbuild_from_sep_H : ∀ (t : ℕ) (ht : t ≤ d - 1) (w0 : Fin t → (Fin (b - 1) → K)),
      LinearIndependent K w0 → (∀ A ∈ SH, evalOnTuple w0 A = 0 → A = 0) →
      ∃ n' : Fin d → (Fin b → K), LinearIndependent K n' ∧
        v₀ ∉ Submodule.span K (Set.range n') ∧
        LinearIndependent K (fun r : Fin (d + 1) => evalOnTuple n' (U r)) := fun t ht w0 hw0_li hw0_inj => by
    -- Lift `w0` to `H` and extend to `d - 1` linearly independent vectors in `H`, plus one more `h ∈ H \ span(w)`.
    let liftH : (Fin (b - 1) → K) →ₗ[K] (Fin b → K) :=
      { toFun := fun x => ∑ j : Fin (b - 1), x j • eH j
        map_add' := fun _ _ => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun _ _ => by
          simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum] }
    have hlift_mem : ∀ x, liftH x ∈ H := fun x => by
      change ∑ j : Fin (b - 1), x j • (bH j).1 ∈ H; exact H.sum_mem fun j _ => H.smul_mem _ (bH j).2
    have hlift_inj : Function.Injective liftH := fun x₁ x₂ hEq => by
      have h0 : ∑ j : Fin (b - 1), (x₁ j - x₂ j) • bH j = 0 := Subtype.ext <| by
        rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
        simp only [SetLike.val_smul, sub_smul, Finset.sum_sub_distrib]; exact sub_eq_zero.mpr hEq
      funext j; exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp bH.linearIndependent _ h0 j)
    -- Extend `w0` to `d` linearly independent vectors `wfull : Fin d → (Fin (b - 1) → K)` (since `d ≤ b - 1`).
    have hext : ∀ (s : ℕ) (hs : t ≤ s) (hsb : s ≤ b - 1),
        ∃ wf : Fin s → (Fin (b - 1) → K), LinearIndependent K wf ∧
          ∀ i : Fin t, wf ⟨i.1, by omega⟩ = w0 i := by
      intro s hs
      induction s with
      | zero =>
        intro _; have ht0 : t = 0 := by omega
        subst ht0; exact ⟨Fin.elim0, linearIndependent_empty_type, fun i => Fin.elim0 i⟩
      | succ s' ih =>
        intro hs'b
        by_cases hts : t = s' + 1
        · subst hts; exact ⟨w0, hw0_li, fun _ => rfl⟩
        · obtain ⟨wf, hwf_li, hwf_eq⟩ := ih (by omega) (by omega)
          have hlt : finrank K (Submodule.span K (Set.range wf)) < b - 1 := by
            rw [finrank_span_eq_card hwf_li, Fintype.card_fin]; omega
          have ⟨u, hu⟩ : ∃ u : Fin (b - 1) → K, u ∉ Submodule.span K (Set.range wf) := by
            by_contra hall; push Not at hall
            rw [Submodule.eq_top_iff'.mpr hall, finrank_top, Module.finrank_fin_fun] at hlt; omega
          refine ⟨Fin.snoc (α := fun _ => Fin (b - 1) → K) wf u, li_snoc_of_not_mem_span hwf_li hu, fun i => ?_⟩
          have hi : i.1 < s' := by omega
          have hcast : (⟨i.1, by omega⟩ : Fin (s' + 1)) = (⟨i.1, hi⟩ : Fin s').castSucc := rfl
          rw [hcast, Fin.snoc_castSucc]; exact hwf_eq i
    obtain ⟨wf, hwf_li, hwf_eq⟩ := hext d (by omega) (by omega)
    let hvec : Fin b → K := liftH (wf (Fin.last (d - 1) |> fun j => ⟨j.1, by omega⟩))
    let wH : Fin (d - 1) → (Fin b → K) := fun i => liftH (wf ⟨i.1, by omega⟩)
    let n' : Fin d → (Fin b → K) := fun j =>
      if hj : j.1 < d - 1 then wH ⟨j.1, hj⟩ else v₀ + hvec
    have hwf_lift_li : LinearIndependent K (fun j : Fin d => liftH (wf j)) :=
      hwf_li.map' liftH (LinearMap.ker_eq_bot.mpr hlift_inj)
    have hn'_li : LinearIndependent K n' := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      let ilast : Fin d := ⟨d - 1, by omega⟩
      have hsplit := Finset.add_sum_erase Finset.univ (fun j : Fin d => g j • n' j) (Finset.mem_univ ilast)
      rw [hg] at hsplit
      have hnlast : n' ilast = v₀ + hvec := by simp [n', ilast]
      have hrestH : g ilast • hvec + ∑ j ∈ Finset.univ.erase ilast, g j • n' j ∈ H :=
        H.add_mem (H.smul_mem _ (hlift_mem _)) (H.sum_mem fun j hj => by
          have hjlt : j.1 < d - 1 := by
            have hne : j ≠ ilast := Finset.ne_of_mem_erase hj
            have hne' : j.1 ≠ d - 1 := fun h => hne (Fin.ext h)
            omega
          simp only [n', hjlt, ↓reduceDIte]; exact H.smul_mem _ (hlift_mem _))
      have hgv_eq : g ilast • v₀ = -(g ilast • hvec + ∑ j ∈ Finset.univ.erase ilast, g j • n' j) := by
        rw [hnlast, smul_add, add_assoc] at hsplit; exact eq_neg_of_add_eq_zero_left hsplit
      have hglast0 : g ilast = 0 := by
        by_contra hne; apply hv₀_not_H
        have h := congrArg ((g ilast)⁻¹ • ·) hgv_eq
        rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at h; rw [h]; exact H.smul_mem _ (H.neg_mem hrestH)
      have hsum_wf : ∑ j : Fin d, g j • liftH (wf j) = 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ilast), hglast0, zero_smul, zero_add]
        rw [hglast0, zero_smul, zero_add] at hsplit
        rw [← hsplit]; refine Finset.sum_congr rfl fun j hj => ?_
        have hjlt : j.1 < d - 1 := by
          have hne : j ≠ ilast := Finset.ne_of_mem_erase hj
          have hne' : j.1 ≠ d - 1 := fun h => hne (Fin.ext h)
          omega
        simp [n', wH, hjlt]
      exact Fintype.linearIndependent_iff.mp hwf_lift_li g hsum_wf
    have hv₀_not_n' : v₀ ∉ Submodule.span K (Set.range n') := fun hmem => by
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem
      obtain ⟨g, hg⟩ := hmem
      let ilast : Fin d := ⟨d - 1, by omega⟩
      have hsplit := Finset.add_sum_erase Finset.univ (fun j : Fin d => g j • n' j) (Finset.mem_univ ilast)
      rw [hg] at hsplit
      have hnlast : n' ilast = v₀ + hvec := by simp [n', ilast]
      have hrestH : g ilast • hvec + ∑ j ∈ Finset.univ.erase ilast, g j • n' j ∈ H :=
        H.add_mem (H.smul_mem _ (hlift_mem _)) (H.sum_mem fun j hj => by
          have hjlt : j.1 < d - 1 := by
            have hne : j ≠ ilast := Finset.ne_of_mem_erase hj
            have hne' : j.1 ≠ d - 1 := fun h => hne (Fin.ext h)
            omega
          simp only [n', hjlt, ↓reduceDIte]; exact H.smul_mem _ (hlift_mem _))
      have h1a : (1 - g ilast) • v₀ = g ilast • hvec + ∑ j ∈ Finset.univ.erase ilast, g j • n' j := by
        rw [hnlast, smul_add, add_assoc] at hsplit
        rw [sub_smul, one_smul]; exact (eq_sub_of_add_eq' hsplit).symm
      have hg_one : g ilast = 1 := by
        by_contra hne; apply hv₀_not_H
        have hsub_ne : 1 - g ilast ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
        have h := congrArg ((1 - g ilast)⁻¹ • ·) h1a
        rw [smul_smul, inv_mul_cancel₀ hsub_ne, one_smul] at h; rw [h]; exact H.smul_mem _ hrestH
      rw [hg_one, sub_self, zero_smul] at h1a
      have hsum_wf : ∑ j : Fin d, g j • liftH (wf j) = 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ilast), ← h1a.symm, hg_one]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjlt : j.1 < d - 1 := by
          have hne : j ≠ ilast := Finset.ne_of_mem_erase hj
          have hne' : j.1 ≠ d - 1 := fun h => hne (Fin.ext h)
          omega
        simp [n', wH, hjlt]
      have hg0 := Fintype.linearIndependent_iff.mp hwf_lift_li g hsum_wf ilast
      exact one_ne_zero (hg_one.symm.trans hg0)
    refine ⟨n', hn'_li, hv₀_not_n', hli_of_inj n' fun M hMS hMn' => ?_⟩
    have hres0 : resH M = 0 := hw0_inj (resH M) (Submodule.mem_map_of_mem hMS) (funext fun i => by
      have hi : i.1 < d - 1 := by omega
      have h0 := congrFun hMn' ⟨i.1, by omega⟩
      simp only [evalOnTuple, LinearMap.coe_mk, AddHom.coe_mk, n', hi, ↓reduceDIte, wH, hwf_eq i,
        Pi.zero_apply] at h0
      change resH M *ᵥ w0 i = 0; rw [hresH_mulVec]; exact h0)
    have hMH : ∀ h ∈ H, M *ᵥ h = 0 := (hresH_zero_iff M).mp hres0
    have hMv₀ : M *ᵥ v₀ = 0 := by
      have hlast := congrFun hMn' ⟨d - 1, by omega⟩
      simp only [evalOnTuple, LinearMap.coe_mk, AddHom.coe_mk, n', lt_irrefl, ↓reduceDIte,
        Matrix.mulVec_add, hMH hvec (hlift_mem _), add_zero] at hlast
      exact hlast
    exact hS_inj_N M hMS hMv₀ fun y hy => hMH y hy.2
  -- Helper for the 1-row `SH` case (covers BOTH `p = 1, d ≥ 2` and `p = 0` in ONE shot!).
  have hbuild_from_1row_H : (∃ u : Fin m → K, u ≠ 0 ∧ ∀ M ∈ S, ∀ h ∈ H, ∃ c : K, M *ᵥ h = c • u) →
      ∃ n' : Fin d → (Fin b → K), LinearIndependent K n' ∧
        v₀ ∉ Submodule.span K (Set.range n') ∧
        LinearIndependent K (fun r : Fin (d + 1) => evalOnTuple n' (U r)) := fun ⟨u, hu_ne, hu_1row⟩ => by
    let S₀ : Submodule K (Matrix (Fin m) (Fin b) K) :=
      { carrier := { M | M ∈ S ∧ ∀ y ∈ NH, M *ᵥ y = 0 }
        zero_mem' := ⟨S.zero_mem, fun _ _ => Matrix.zero_mulVec _⟩
        add_mem' := fun h1 h2 => ⟨S.add_mem h1.1 h2.1, fun y hy => by rw [Matrix.add_mulVec, h1.2 y hy, h2.2 y hy, add_zero]⟩
        smul_mem' := fun c _ h => ⟨S.smul_mem c h.1, fun y hy => by rw [Matrix.smul_mulVec, h.2 y hy, smul_zero]⟩ }
    let Φ : S₀ →ₗ[K] (Fin m → K) := (evalMatRight v₀).comp S₀.subtype
    have hΦ_inj : Function.Injective Φ := fun ⟨M₁, h1⟩ ⟨M₂, h2⟩ hEq => by
      apply Subtype.ext; apply sub_eq_zero.mp
      exact hS_inj_N (M₁ - M₂) (S.sub_mem h1.1 h2.1)
        (by rw [Matrix.sub_mulVec]; exact sub_eq_zero.mpr hEq)
        (fun y hy => by rw [Matrix.sub_mulVec, h1.2 y hy, h2.2 y hy, sub_self])
    -- Pick `h₀ ∈ H \ NH` such that if `u ∈ range Φ` (`M_u *ᵥ v₀ = u`), then `M_u *ᵥ h₀ = 0`.
    have ⟨h₀, hh₀H, hh₀_not_NH, hh₀_good⟩ : ∃ h₀ ∈ H, h₀ ∉ NH ∧
        ∀ M ∈ S₀, M *ᵥ (v₀ + h₀) = 0 → M = 0 := by
      by_cases hu_rg : ∃ M_u : S₀, Φ M_u = u
      · obtain ⟨⟨Mu, hMuS, hMuNH⟩, hMu_v0⟩ := hu_rg
        let kerMu : Submodule K (Fin b → K) := H ⊓ LinearMap.ker (Matrix.mulVecLin Mu)
        have hkerMu_dim : b - 2 ≤ finrank K kerMu := by
          let ψ : H →ₗ[K] (Fin m → K) := (Matrix.mulVecLin Mu).comp H.subtype
          have hrg_le : LinearMap.range ψ ≤ Submodule.span K {u} := by
            rintro _ ⟨⟨h, hh⟩, rfl⟩
            obtain ⟨c, hc⟩ := hu_1row Mu hMuS h hh
            exact Submodule.mem_span_singleton.mpr ⟨c, hc.symm⟩
          have hrg_le1 : finrank K (LinearMap.range ψ) ≤ 1 :=
            (Submodule.finrank_mono hrg_le).trans (finrank_span_singleton_le1 u)
          have hrn := LinearMap.finrank_range_add_finrank_ker ψ
          have heq_ker : finrank K (LinearMap.ker ψ) = finrank K kerMu := by
            let e : LinearMap.ker ψ ≃ₗ[K] kerMu :=
              { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
                invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
                left_inv := fun _ => rfl, right_inv := fun _ => rfl
                map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
            exact e.finrank_eq
          rw [hH_dim, heq_ker] at hrn; omega
        have ⟨h₀, hh₀_ker, hh₀_not⟩ : ∃ h₀ ∈ kerMu, h₀ ∉ NH := by
          by_contra hall; push Not at hall
          have hle : finrank K kerMu ≤ finrank K NH := Submodule.finrank_mono (show kerMu ≤ NH from hall)
          rw [hNH_dim] at hle; omega
        refine ⟨h₀, hh₀_ker.1, hh₀_not, fun M hMS₀ hMvh => ?_⟩
        obtain ⟨c, hc⟩ := hu_1row M hMS₀.1 h₀ hh₀_ker.1
        have hΦ0 : Φ ⟨M + c • Mu, S₀.add_mem hMS₀ (S₀.smul_mem c ⟨hMuS, hMuNH⟩)⟩ = 0 := by
          change (M + c • Mu) *ᵥ v₀ = 0
          have hMu_v0' : Mu *ᵥ v₀ = u := hMu_v0
          rw [Matrix.add_mulVec, Matrix.smul_mulVec, hMu_v0', ← hc, ← Matrix.mulVec_add]; exact hMvh
        have hMc : M + c • Mu = 0 := congrArg Subtype.val (hΦ_inj (hΦ0.trans (map_zero Φ).symm))
        have hM_eq : M = (-c) • Mu := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hMc
        have hc0 : c = 0 := by
          have h1 : c • u = 0 := by
            rw [← hc, hM_eq, Matrix.smul_mulVec, show Mu *ᵥ h₀ = 0 from hh₀_ker.2, smul_zero]
          exact (smul_eq_zero.mp h1).resolve_right hu_ne
        rw [hM_eq, hc0, neg_zero, zero_smul]
      · have ⟨h₀, hh₀H, hh₀_not⟩ : ∃ h₀ ∈ H, h₀ ∉ NH := by
          by_contra hall; push Not at hall
          have hle : finrank K H ≤ finrank K NH := Submodule.finrank_mono (show H ≤ NH from hall)
          rw [hH_dim, hNH_dim] at hle; omega
        refine ⟨h₀, hh₀H, hh₀_not, fun M hMS₀ hMvh => ?_⟩
        obtain ⟨c, hc⟩ := hu_1row M hMS₀.1 h₀ hh₀H
        have hMv : M *ᵥ v₀ + c • u = 0 := by rw [← hc, ← Matrix.mulVec_add]; exact hMvh
        have hc0 : c = 0 := by
          by_contra hcne; apply hu_rg
          refine ⟨⟨(-c⁻¹) • M, S₀.smul_mem _ hMS₀⟩, ?_⟩
          change ((-c⁻¹) • M) *ᵥ v₀ = u
          rw [Matrix.smul_mulVec, eq_neg_of_add_eq_zero_left hMv, smul_neg, smul_smul, neg_mul,
            inv_mul_cancel₀ hcne, neg_one_smul, neg_neg]
        rw [hc0, zero_smul, add_zero] at hMv
        have hΦM : Φ ⟨M, hMS₀⟩ = Φ 0 := hMv.trans (map_zero Φ).symm
        exact congrArg Subtype.val (hΦ_inj hΦM)
    let bNH := (Module.finBasis K NH).reindex (finCongr hNH_dim)
    let n' : Fin d → (Fin b → K) := fun j =>
      if hj : j.1 < d - 1 then (bNH ⟨j.1, hj⟩).1 else v₀ + h₀
    let ilast : Fin d := ⟨d - 1, by omega⟩
    have hn'_li : LinearIndependent K n' := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have hsplit := Finset.add_sum_erase Finset.univ (fun j : Fin d => g j • n' j) (Finset.mem_univ ilast)
      rw [hg] at hsplit
      have hnlast : n' ilast = v₀ + h₀ := by simp [n', ilast]
      have hrestH : g ilast • h₀ + ∑ j ∈ Finset.univ.erase ilast, g j • n' j ∈ H :=
        H.add_mem (H.smul_mem _ hh₀H) (H.sum_mem fun j hj => by
          have hjlt : j.1 < d - 1 := by
            have hne : j ≠ ilast := Finset.ne_of_mem_erase hj
            have hne' : j.1 ≠ d - 1 := fun h => hne (Fin.ext h)
            omega
          simp only [n', hjlt, ↓reduceDIte]; exact H.smul_mem _ (bNH ⟨j.1, hjlt⟩).2.2)
      have hglast0 : g ilast = 0 := by
        by_contra hne; apply hv₀_not_H
        rw [hnlast, smul_add, add_assoc] at hsplit
        have h := congrArg ((g ilast)⁻¹ • ·) (eq_neg_of_add_eq_zero_left hsplit)
        rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at h; rw [h]; exact H.smul_mem _ (H.neg_mem hrestH)
      rw [hglast0, zero_smul, zero_add] at hsplit
      have hsumNH : ∑ i : Fin (d - 1), g ⟨i.1, by omega⟩ • bNH i = 0 := by
        apply Subtype.ext; rw [Submodule.coe_sum, ZeroMemClass.coe_zero, ← hsplit]
        refine Finset.sum_nbij (fun i : Fin (d - 1) => (⟨i.1, by omega⟩ : Fin d))
          (fun i _ => Finset.mem_erase.mpr ⟨fun h => by
            have := congrArg Fin.val h; dsimp [ilast] at this; omega, Finset.mem_univ _⟩)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j hj => by
            have hjlt : j.1 < d - 1 := by
              have hne : j ≠ ilast := Finset.ne_of_mem_erase hj
              have hne' : j.1 ≠ d - 1 := fun h => hne (Fin.ext h)
              omega
            exact ⟨⟨j.1, hjlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun i _ => by simp [n', i.2])
      have hgNH := Fintype.linearIndependent_iff.mp bNH.linearIndependent _ hsumNH
      intro j
      by_cases hj : j.1 < d - 1
      · exact hgNH ⟨j.1, hj⟩
      · exact (Fin.ext (by dsimp [ilast]; omega) : j = ilast) ▸ hglast0
    have hv₀_not_n' : v₀ ∉ Submodule.span K (Set.range n') := fun hmem => by
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem
      obtain ⟨g, hg⟩ := hmem
      have hsplit := Finset.add_sum_erase Finset.univ (fun j : Fin d => g j • n' j) (Finset.mem_univ ilast)
      rw [hg] at hsplit
      have hnlast : n' ilast = v₀ + h₀ := by simp [n', ilast]
      have hrestNH : ∑ j ∈ Finset.univ.erase ilast, g j • n' j ∈ NH := NH.sum_mem fun j hj => by
        have hjlt : j.1 < d - 1 := by
          have hne : j ≠ ilast := Finset.ne_of_mem_erase hj
          have hne' : j.1 ≠ d - 1 := fun h => hne (Fin.ext h)
          omega
        simp only [n', hjlt, ↓reduceDIte]; exact NH.smul_mem _ (bNH ⟨j.1, hjlt⟩).2
      have hrestH : g ilast • h₀ + ∑ j ∈ Finset.univ.erase ilast, g j • n' j ∈ H :=
        H.add_mem (H.smul_mem _ hh₀H) hrestNH.2
      have h1a : (1 - g ilast) • v₀ = g ilast • h₀ + ∑ j ∈ Finset.univ.erase ilast, g j • n' j := by
        rw [hnlast, smul_add, add_assoc] at hsplit
        rw [sub_smul, one_smul]; exact (eq_sub_of_add_eq' hsplit).symm
      have hg_one : g ilast = 1 := by
        by_contra hne; apply hv₀_not_H
        have hsub_ne : 1 - g ilast ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
        have h := congrArg ((1 - g ilast)⁻¹ • ·) h1a
        rw [smul_smul, inv_mul_cancel₀ hsub_ne, one_smul] at h; rw [h]; exact H.smul_mem _ hrestH
      rw [hg_one, sub_self, zero_smul, one_smul] at h1a
      exact hh₀_not_NH ((eq_neg_of_add_eq_zero_left h1a.symm) ▸ NH.neg_mem hrestNH)
    refine ⟨n', hn'_li, hv₀_not_n', hli_of_inj n' fun M hMS hMn' => ?_⟩
    have hMNH : ∀ y ∈ NH, M *ᵥ y = 0 := fun y hy => by
      have hy_eq : y = ∑ i : Fin (d - 1), bNH.repr ⟨y, hy⟩ i • (bNH i).1 := by
        have h1 := congrArg Subtype.val (bNH.sum_repr ⟨y, hy⟩); rw [Submodule.coe_sum] at h1; exact h1.symm
      rw [hy_eq, Matrix.mulVec_sum]
      exact Finset.sum_eq_zero fun i _ => by
        rw [Matrix.mulVec_smul]
        have h0 := congrFun hMn' ⟨i.1, by omega⟩
        simp only [evalOnTuple, LinearMap.coe_mk, AddHom.coe_mk, n', i.2, ↓reduceDIte, Pi.zero_apply] at h0
        rw [h0, smul_zero]
    have hMlast : M *ᵥ (v₀ + h₀) = 0 := by
      have h0 := congrFun hMn' ilast
      simpa [evalOnTuple, n', ilast] using h0
    exact hh₀_good M ⟨hMS, hMNH⟩ hMlast
  -- Now dispatch cleanly on `finrank K SH ≤ d + 1`!
  have hSH_le : finrank K SH ≤ d + 1 := (Submodule.finrank_map_le resH S).trans (by omega)
  by_cases hSH_small : finrank K SH ≤ d - 1
  · -- Subcase A (`p ≥ 2`, `finrank K SH ≤ d - 1`): greedy separates `SH` in `≤ d - 1` vectors!
    obtain ⟨t, ht, w0, hw0_li, hrank⟩ := greedy_injective_tuple SH (finrank K SH) (by omega)
    rw [min_self] at hrank
    have hw0_inj : ∀ A ∈ SH, evalOnTuple w0 A = 0 → A = 0 := fun A hA hA0 => by
      let φ : SH →ₗ[K] (Fin t → Fin m → K) := (evalOnTuple w0).comp SH.subtype
      have hrg : LinearMap.range φ = SH.map (evalOnTuple w0) := by ext x; simp [φ, Submodule.mem_map]
      have hrn := LinearMap.finrank_range_add_finrank_ker φ
      rw [hrg] at hrn
      have hker0 : finrank K (LinearMap.ker φ) = 0 := by omega
      have hbot : LinearMap.ker φ = ⊥ := Submodule.finrank_eq_zero.mp hker0
      have hmem : (⟨A, hA⟩ : SH) ∈ LinearMap.ker φ := hA0
      rw [hbot, Submodule.mem_bot] at hmem; exact congrArg Subtype.val hmem
    exact hbuild_from_sep_H t (by omega) w0 hw0_li hw0_inj
  · by_cases hSH_eq_d : finrank K SH = d
    · -- Subcase B (`p = 1`, `finrank K SH = d`).
      by_cases hd1 : d = 1
      · -- Subcase B1 (`d = 1`, `p = 1`): 3-candidate trick `h₁, h₂, h₁ - h₂`!
        subst hd1
        let ψ : S →ₗ[K] Matrix (Fin m) (Fin (b - 1)) K := resH.comp S.subtype
        have hrg : LinearMap.range ψ = SH := by ext x; simp [ψ, SH, Submodule.mem_map]
        have hrn := LinearMap.finrank_range_add_finrank_ker ψ
        rw [hrg, hSH_eq_d, hS_dim] at hrn
        obtain ⟨⟨M₀, hM₀S⟩, hM₀ker, hM₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
          (p := LinearMap.ker ψ) (fun hbot => by rw [hbot, finrank_bot] at hrn; omega)
        have hM₀_ne0 : M₀ ≠ 0 := fun h0 => hM₀ne (Subtype.ext h0)
        have hM₀H : ∀ h ∈ H, M₀ *ᵥ h = 0 := (hresH_zero_iff M₀).mp hM₀ker
        have ⟨M₁, hM₁S, hM₁_not⟩ : ∃ M₁ ∈ S, M₁ ∉ Submodule.span K {M₀} := by
          by_contra hall; push Not at hall
          have hle := (Submodule.finrank_mono (show S ≤ Submodule.span K {M₀} from hall)).trans
            (finrank_span_singleton_le1 M₀)
          omega
        have hu₀_ne : M₀ *ᵥ v₀ ≠ 0 := fun h0 =>
          hM₀_ne0 (hS_inj_N M₀ hM₀S h0 fun y hy => hM₀H y hy.2)
        have hv₁_not : M₁ *ᵥ v₀ ∉ Submodule.span K {M₀ *ᵥ v₀} := fun hmem => by
          rcases Submodule.mem_span_singleton.mp hmem with ⟨a, ha⟩
          have h0 : (M₁ - a • M₀) *ᵥ v₀ = 0 := by rw [Matrix.sub_mulVec, Matrix.smul_mulVec, ha, sub_self]
          have hNH0 : ∀ y ∈ NH, (M₁ - a • M₀) *ᵥ y = 0 := fun y hy => by
            have hbot : NH = ⊥ := Submodule.finrank_eq_zero.mp hNH_dim
            rw [hbot, Submodule.mem_bot] at hy; rw [hy, Matrix.mulVec_zero]
          have hdiff0 := hS_inj_N (M₁ - a • M₀) (S.sub_mem hM₁S (S.smul_mem a hM₀S)) h0 hNH0
          exact hM₁_not (Submodule.mem_span_singleton.mpr ⟨a, (sub_eq_zero.mp hdiff0).symm⟩)
        let h₁ := eH ⟨0, by omega⟩; let h₂ := eH ⟨1, by omega⟩
        have hh1_ne : h₁ ≠ 0 := fun h0 => one_ne_zero
          (Fintype.linearIndependent_iff.mp bH.linearIndependent (Pi.single ⟨0, by omega⟩ 1)
            (Subtype.ext (by simp [h₁, eH, h0])) ⟨0, by omega⟩)
        have hh2_ne : h₂ ≠ 0 := fun h0 => one_ne_zero
          (Fintype.linearIndependent_iff.mp bH.linearIndependent (Pi.single ⟨1, by omega⟩ 1)
            (Subtype.ext (by simp [h₂, eH, h0])) ⟨1, by omega⟩)
        have hh12_ne : h₁ - h₂ ≠ 0 := fun h0 => by
          have hEq : bH ⟨0, by omega⟩ = bH ⟨1, by omega⟩ := Subtype.ext (sub_eq_zero.mp h0)
          have hv := congrArg Fin.val (bH.injective hEq); simp at hv
        have ⟨h, hhH, hh_ne, hgood⟩ : ∃ h ∈ H, h ≠ 0 ∧ M₁ *ᵥ (v₀ + h) ∉ Submodule.span K {M₀ *ᵥ v₀} := by
          by_cases g1 : M₁ *ᵥ (v₀ + h₁) ∉ Submodule.span K {M₀ *ᵥ v₀}
          · exact ⟨h₁, (bH ⟨0, by omega⟩).2, hh1_ne, g1⟩
          · by_cases g2 : M₁ *ᵥ (v₀ + h₂) ∉ Submodule.span K {M₀ *ᵥ v₀}
            · exact ⟨h₂, (bH ⟨1, by omega⟩).2, hh2_ne, g2⟩
            · refine ⟨h₁ - h₂, H.sub_mem (bH ⟨0, by omega⟩).2 (bH ⟨1, by omega⟩).2, hh12_ne, fun g3 => ?_⟩
              push Not at g1 g2
              have heq : M₁ *ᵥ v₀ = M₁ *ᵥ (v₀ + (h₁ - h₂)) - M₁ *ᵥ (v₀ + h₁) + M₁ *ᵥ (v₀ + h₂) := by
                simp only [Matrix.mulVec_add, Matrix.mulVec_sub]; abel
              exact hv₁_not (heq ▸ Submodule.add_mem _ (Submodule.sub_mem _ g3 g1) g2)
        have hv₀h_ne : v₀ + h ≠ 0 := fun h0 => hv₀_not_H (by
          have : v₀ = -h := eq_neg_of_add_eq_zero_left h0; rw [this]; exact H.neg_mem hhH)
        refine ⟨![v₀ + h], li_singleton hv₀h_ne, ?_, hli_of_inj ![v₀ + h] fun M hMS hM0 => ?_⟩
        · intro hmem
          rw [Submodule.mem_span_range_iff_exists_fun] at hmem
          rcases hmem with ⟨g, hg⟩
          simp only [Fin.sum_univ_one, Matrix.cons_val_zero, smul_add] at hg
          have h1a : (1 - g 0) • v₀ = g 0 • h := by rw [sub_smul, one_smul]; exact (eq_sub_of_add_eq' hg).symm
          have hg1 : g 0 = 1 := by
            by_contra hne; apply hv₀_not_H
            have h := congrArg ((1 - g 0)⁻¹ • ·) h1a
            rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm hne)), one_smul] at h
            rw [h]; exact H.smul_mem _ (H.smul_mem _ hhH)
          rw [hg1, sub_self, zero_smul, one_smul] at h1a; exact hh_ne h1a.symm
        · have hS_eq : S = Submodule.span K {M₀, M₁} := by
            have hli01 : LinearIndependent K ![M₀, M₁] := li_two_of_not_smul hM₀_ne0 fun c hc =>
              hM₁_not (Submodule.mem_span_singleton.mpr ⟨c, hc.symm⟩)
            have hle : Submodule.span K {M₀, M₁} ≤ S := Submodule.span_le.mpr (by
              rintro x (rfl | rfl) <;> assumption)
            have hdim01 : finrank K (Submodule.span K {M₀, M₁}) = 2 := by
              rw [show ({M₀, M₁} : Set _) = Set.range ![M₀, M₁] by
                ext x; simp; tauto, finrank_span_eq_card hli01, Fintype.card_fin]
            exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
          rcases Submodule.mem_span_pair.mp (hS_eq ▸ hMS) with ⟨a₀, a₁, rfl⟩
          have hmv : a₀ • (M₀ *ᵥ v₀) + a₁ • (M₁ *ᵥ (v₀ + h)) = 0 := by
            have h0 := congrFun hM0 0
            simp only [evalOnTuple, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
              Matrix.add_mulVec, Matrix.smul_mulVec, Pi.zero_apply] at h0
            rw [Matrix.mulVec_add, hM₀H h hhH, add_zero] at h0
            exact h0
          have ha₁ : a₁ = 0 := by
            by_contra hne; apply hgood
            have h := congrArg (a₁⁻¹ • ·) (eq_neg_of_add_eq_zero_right hmv)
            rw [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_neg, smul_smul] at h
            exact Submodule.mem_span_singleton.mpr ⟨-(a₁⁻¹ * a₀), by rw [h, neg_smul]⟩
          rw [ha₁, zero_smul, add_zero] at hmv
          have ha₀ : a₀ = 0 := (smul_eq_zero.mp hmv).resolve_right hu₀_ne
          rw [ha₀, ha₁, zero_smul, zero_smul, add_zero]
      · -- Subcase B2 (`d ≥ 2`, `p = 1`, `finrank K SH = d`): greedy OR 1-row!
        by_cases h2 : ∃ w₀ : Fin (b - 1) → K, 2 ≤ finrank K (SH.map (evalMatRight w₀))
        · obtain ⟨w, hw_li, hrank⟩ := greedy_subspace_separation (d := d - 1) (by omega) (by omega)
            SH (by omega) h2
          have hw_inj : ∀ A ∈ SH, evalOnTuple w A = 0 → A = 0 := fun A hA hA0 => by
            let φ : SH →ₗ[K] (Fin (d - 1) → Fin m → K) := (evalOnTuple w).comp SH.subtype
            have hrg : LinearMap.range φ = SH.map (evalOnTuple w) := by ext x; simp [φ, Submodule.mem_map]
            have hrn := LinearMap.finrank_range_add_finrank_ker φ; rw [hrg] at hrn
            have hker0 : finrank K (LinearMap.ker φ) = 0 := by omega
            have hmem : (⟨A, hA⟩ : SH) ∈ LinearMap.ker φ := hA0
            rw [Submodule.finrank_eq_zero.mp hker0, Submodule.mem_bot] at hmem
            exact congrArg Subtype.val hmem
          exact hbuild_from_sep_H (d - 1) le_rfl w hw_li hw_inj
        · push Not at h2
          have hle1 : ∀ w₀ : Fin (b - 1) → K, finrank K (SH.map (evalMatRight w₀)) ≤ 1 := fun w₀ => by
            have := h2 w₀; omega
          obtain ⟨u, hu_ne, hu_spec⟩ := rank_one_rigidity_general SH (by omega) hle1
          refine hbuild_from_1row_H ⟨u, hu_ne, fun M hMS h hh => ?_⟩
          obtain ⟨wM, hwM⟩ := hu_spec (resH M) (Submodule.mem_map_of_mem hMS)
          let x : Fin (b - 1) → K := fun j => bH.repr ⟨h, hh⟩ j
          have hh_eq : h = ∑ j : Fin (b - 1), x j • eH j := by
            have h1 := congrArg Subtype.val (bH.sum_repr ⟨h, hh⟩); rw [Submodule.coe_sum] at h1; exact h1.symm
          refine ⟨dotProduct wM x, ?_⟩
          rw [hh_eq, ← hresH_mulVec, hwM]; ext i
          simp only [Matrix.mulVec, Matrix.of_apply, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => by ring
    · -- Subcase C (`p = 0`, `finrank K SH = d + 1`): greedy inside `H` OR 1-row!
      have hSH_eq : finrank K SH = d + 1 := by omega
      by_cases h2 : ∃ w₀ : Fin (b - 1) → K, 2 ≤ finrank K (SH.map (evalMatRight w₀))
      · obtain ⟨w, hw_li, hrank⟩ := greedy_subspace_separation (d := d) hd (by omega) SH (by omega) h2
        let liftH : (Fin (b - 1) → K) →ₗ[K] (Fin b → K) :=
          { toFun := fun x => ∑ j : Fin (b - 1), x j • eH j
            map_add' := fun _ _ => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
            map_smul' := fun _ _ => by
              simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum] }
        have hlift_mem : ∀ x, liftH x ∈ H := fun x => by
          change ∑ j : Fin (b - 1), x j • (bH j).1 ∈ H; exact H.sum_mem fun j _ => H.smul_mem _ (bH j).2
        have hlift_inj : Function.Injective liftH := fun x₁ x₂ hEq => by
          have h0 : ∑ j : Fin (b - 1), (x₁ j - x₂ j) • bH j = 0 := Subtype.ext <| by
            rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
            simp only [SetLike.val_smul, sub_smul, Finset.sum_sub_distrib]; exact sub_eq_zero.mpr hEq
          funext j; exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp bH.linearIndependent _ h0 j)
        let n' : Fin d → (Fin b → K) := fun i => liftH (w i)
        have hn'_li : LinearIndependent K n' := hw_li.map' liftH (LinearMap.ker_eq_bot.mpr hlift_inj)
        have hv₀_not : v₀ ∉ Submodule.span K (Set.range n') := fun hmem => hv₀_not_H <|
          (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hlift_mem (w i))) hmem
        have hresH_inj : ∀ M ∈ S, resH M = 0 → M = 0 := fun M hMS h0 => by
          let ψ : S →ₗ[K] Matrix (Fin m) (Fin (b - 1)) K := resH.comp S.subtype
          have hrg : LinearMap.range ψ = SH := by ext x; simp [ψ, SH, Submodule.mem_map]
          have hrn := LinearMap.finrank_range_add_finrank_ker ψ; rw [hrg, hSH_eq, hS_dim] at hrn
          have hker0 : finrank K (LinearMap.ker ψ) = 0 := by omega
          have hmem : (⟨M, hMS⟩ : S) ∈ LinearMap.ker ψ := h0
          rw [Submodule.finrank_eq_zero.mp hker0, Submodule.mem_bot] at hmem
          exact congrArg Subtype.val hmem
        refine ⟨n', hn'_li, hv₀_not, hli_of_inj n' fun M hMS hMn' => hresH_inj M hMS ?_⟩
        let φ : SH →ₗ[K] (Fin d → Fin m → K) := (evalOnTuple w).comp SH.subtype
        have hrg : LinearMap.range φ = SH.map (evalOnTuple w) := by ext x; simp [φ, Submodule.mem_map]
        have hrn := LinearMap.finrank_range_add_finrank_ker φ; rw [hrg] at hrn
        have hker0 : finrank K (LinearMap.ker φ) = 0 := by omega
        have hmem : (⟨resH M, Submodule.mem_map_of_mem hMS⟩ : SH) ∈ LinearMap.ker φ := funext fun i => by
          change resH M *ᵥ w i = 0; rw [hresH_mulVec]; exact congrFun hMn' i
        rw [Submodule.finrank_eq_zero.mp hker0, Submodule.mem_bot] at hmem
        exact congrArg Subtype.val hmem
      · push Not at h2
        have hle1 : ∀ w₀ : Fin (b - 1) → K, finrank K (SH.map (evalMatRight w₀)) ≤ 1 := fun w₀ => by
          have := h2 w₀; omega
        obtain ⟨u, hu_ne, hu_spec⟩ := rank_one_rigidity_general SH (by omega) hle1
        refine hbuild_from_1row_H ⟨u, hu_ne, fun M hMS h hh => ?_⟩
        obtain ⟨wM, hwM⟩ := hu_spec (resH M) (Submodule.mem_map_of_mem hMS)
        let x : Fin (b - 1) → K := fun j => bH.repr ⟨h, hh⟩ j
        have hh_eq : h = ∑ j : Fin (b - 1), x j • eH j := by
          have h1 := congrArg Subtype.val (bH.sum_repr ⟨h, hh⟩); rw [Submodule.coe_sum] at h1; exact h1.symm
        refine ⟨dotProduct wM x, ?_⟩
        rw [hh_eq, ← hresH_mulVec, hwM]; ext i
        simp only [Matrix.mulVec, Matrix.of_apply, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring

/-! ### 1.6 Uniform `K^b × K^b` Codim-`≤ b - 1` Nonzero Inner-Product Lemma & Schur Extension -/

private lemma nondeg_realize_rr {K : Type*} [Field K] {r b : ℕ}
    (A₁ A₂ : Submodule K (Fin b → K)) (hdim : r ≤ finrank K A₁)
    (hnd : ∀ v ∈ A₁, (∀ w ∈ A₂, dotProduct v w = 0) → v = 0)
    (M : Matrix (Fin r) (Fin r) K) :
    ∃ (u v : Fin r → (Fin b → K)), (∀ i, u i ∈ A₁) ∧ (∀ j, v j ∈ A₂) ∧
      ∀ i j, dotProduct (u i) (v j) = M i j := by
  classical
  let b1 := Module.finBasis K A₁
  let x : Fin r → (Fin b → K) := fun i => (b1 ⟨i.1, by omega⟩).1
  have hx_mem : ∀ i, x i ∈ A₁ := fun i => (b1 ⟨i.1, by omega⟩).2
  have hx_li : LinearIndependent K x := by
    have hsub := b1.linearIndependent.comp (fun i : Fin r => (⟨i.1, by omega⟩ : Fin (finrank K A₁)))
      (fun a c h => Fin.ext (by simpa using congrArg Fin.val h))
    rw [Fintype.linearIndependent_iff] at hsub ⊢; intro g hg
    exact hsub g (Subtype.ext (by rw [Submodule.coe_sum, ZeroMemClass.coe_zero]; exact hg))
  let φ : A₂ →ₗ[K] (Fin r → K) :=
    { toFun := fun w i => dotProduct (x i) w.1
      map_add' := fun _ _ => funext fun _ => dotProduct_add _ _ _
      map_smul' := fun _ _ => funext fun _ => by simp [dotProduct_smul] }
  have hφ_surj : Function.Surjective φ := by
    by_contra hns
    have hne : LinearMap.range φ ≠ ⊤ := fun h => hns (LinearMap.range_eq_top.mp h)
    have hlt : finrank K (LinearMap.range φ) < r := by
      have hle : finrank K (LinearMap.range φ) ≤ r := (Submodule.finrank_le _).trans (by simp)
      by_contra hge
      exact hne (Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega))
    let bR := Module.finBasis K (LinearMap.range φ)
    obtain ⟨c, hc_ne, hc_orth⟩ := exists_ker_ne_zero (k := finrank K (LinearMap.range φ)) (b := r) hlt
      (fun idx => (bR idx).1)
    have hc_all : ∀ w ∈ A₂, ∑ i : Fin r, c i * dotProduct (x i) w = 0 := fun w hw => by
      have hmem : φ ⟨w, hw⟩ ∈ LinearMap.range φ := LinearMap.mem_range_self φ ⟨w, hw⟩
      have heq : φ ⟨w, hw⟩ = ∑ idx, bR.repr ⟨φ ⟨w, hw⟩, hmem⟩ idx • (bR idx).1 := by
        have h1 := congrArg Subtype.val (bR.sum_repr ⟨φ ⟨w, hw⟩, hmem⟩)
        rw [Submodule.coe_sum] at h1; exact h1.symm
      have hdot0 : dotProduct (φ ⟨w, hw⟩) c = 0 := by
        rw [heq, sum_dotProduct]
        exact Finset.sum_eq_zero fun idx _ => by
          rw [smul_dotProduct, smul_eq_mul, hc_orth idx, mul_zero]
      simpa [dotProduct, φ, mul_comm] using hdot0
    have hv0 : ∑ i : Fin r, c i • x i = 0 := hnd _ (A₁.sum_mem fun i _ => A₁.smul_mem _ (hx_mem i))
      fun w hw => by
        rw [sum_dotProduct]
        simpa [smul_dotProduct, smul_eq_mul] using hc_all w hw
    exact hc_ne (funext (Fintype.linearIndependent_iff.mp hx_li c hv0))
  choose y hy using fun j : Fin r => hφ_surj (fun i => M i j)
  exact ⟨x, fun j => (y j).1, hx_mem, fun j => (y j).2, fun i j => congrFun (hy j) i⟩

/-- General Schur extension (`2 ≤ m < b`, EVERY field `K`): any nonzero `x₀, y₀ ∈ K^b` with
`x₀ · y₀ = T 0 0` extend to `X, Y ∈ K^{m × b}` with `X 0 = x₀, Y 0 = y₀, X * Yᵀ = T`. -/
private lemma schur_extend_mb {K : Type*} [Field K] {m b : ℕ} (hm : 2 ≤ m) (hmb : m < b)
    (x₀ y₀ : Fin b → K) (hx₀ : x₀ ≠ 0) (hy₀ : y₀ ≠ 0)
    (T : Matrix (Fin m) (Fin m) K) (h00 : dotProduct x₀ y₀ = T ⟨0, by omega⟩ ⟨0, by omega⟩) :
    ∃ X Y : Matrix (Fin m) (Fin b) K,
      X ⟨0, by omega⟩ = x₀ ∧ Y ⟨0, by omega⟩ = y₀ ∧ X * Yᵀ = T := by
  classical
  let i0 : Fin m := ⟨0, by omega⟩
  have hperp_orth : ∀ (v : Fin b → K) (S : Submodule K (Fin b → K)),
      (∀ w : Fin b → K, (∀ s ∈ S, dotProduct s w = 0) → dotProduct v w = 0) → v ∈ S := fun v S hv => by
    by_contra hnot; let bS := Module.finBasis K S
    have hli : LinearIndependent K (Fin.cons v (fun i => (bS i).1)) := by
      rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_succ] at hg
      simp only [Fin.cons_zero, Fin.cons_succ] at hg
      have hg0 : g 0 = 0 := by
        by_contra hne; apply hnot
        have h := congrArg ((g 0)⁻¹ • ·) (eq_neg_of_add_eq_zero_left hg)
        rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at h; rw [h]
        exact S.smul_mem _ (S.neg_mem (S.sum_mem fun i _ => S.smul_mem _ (bS i).2))
      rw [hg0, zero_smul, zero_add] at hg
      exact Fin.cases hg0 (Fintype.linearIndependent_iff.mp bS.linearIndependent (fun i => g i.succ)
        (Subtype.ext (by rw [Submodule.coe_sum, ZeroMemClass.coe_zero]; exact hg)))
    obtain ⟨w, hw⟩ := dot_surj_of_li _ hli (Pi.single 0 1)
    have hSw : ∀ s ∈ S, dotProduct s w = 0 := fun s hs => by
      have hs_eq : s = ∑ i, bS.repr ⟨s, hs⟩ i • (bS i).1 := by
        have h := congrArg Subtype.val (bS.sum_repr ⟨s, hs⟩); rw [Submodule.coe_sum] at h; exact h.symm
      rw [hs_eq, sum_dotProduct]
      exact Finset.sum_eq_zero fun i _ => by
        rw [smul_dotProduct, smul_eq_mul]; have hi := hw i.succ; simp at hi; rw [hi, mul_zero]
    exact one_ne_zero ((show dotProduct v w = 1 by simpa using hw 0).symm.trans (hv w hSw))
  by_cases ht : T i0 i0 ≠ 0
  · let A₁ := LinearMap.ker (dotLin ![y₀]); let A₂ := LinearMap.ker (dotLin ![x₀])
    have hnd : ∀ v ∈ A₁, (∀ w ∈ A₂, dotProduct v w = 0) → v = 0 := fun v hv1 hv2 => by
      have hv_span := hperp_orth v (Submodule.span K {x₀}) fun w hw =>
        hv2 w (funext fun i => by fin_cases i; exact hw x₀ (Submodule.subset_span rfl))
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv_span
      have hcy : c * T i0 i0 = 0 := by
        have h : dotProduct y₀ (c • x₀) = 0 := congrFun hv1 0
        rwa [dotProduct_comm, smul_dotProduct, smul_eq_mul, h00] at h
      rw [(mul_eq_zero.mp hcy).resolve_right ht, zero_smul]
    let M : Matrix (Fin (m - 1)) (Fin (m - 1)) K := Matrix.of fun i j =>
      T ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩ -
      T ⟨i.1 + 1, by omega⟩ i0 * T i0 ⟨j.1 + 1, by omega⟩ * (T i0 i0)⁻¹
    obtain ⟨u, v, hu, hv, huv⟩ := nondeg_realize_rr A₁ A₂
      (by change m - 1 ≤ finrank K (LinearMap.ker (dotLin ![y₀])); have h := dotLin_ker_finrank_ge ![y₀]; simp at h; omega) hnd M
    let X : Matrix (Fin m) (Fin b) K := Matrix.of fun i =>
      if hi : i.1 = 0 then x₀ else (T i i0 * (T i0 i0)⁻¹) • x₀ + u ⟨i.1 - 1, by omega⟩
    let Y : Matrix (Fin m) (Fin b) K := Matrix.of fun j =>
      if hj : j.1 = 0 then y₀ else (T i0 j * (T i0 i0)⁻¹) • y₀ + v ⟨j.1 - 1, by omega⟩
    have h00' : dotProduct x₀ y₀ = T i0 i0 := h00
    refine ⟨X, Y, funext fun t => by simp [X, i0], funext fun t => by simp [Y, i0], Matrix.ext fun i j => ?_⟩
    change dotProduct (X i) (Y j) = T i j
    by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
    · have hi0 : i = i0 := Fin.ext hi; have hj0 : j = i0 := Fin.ext hj
      subst hi0; subst hj0
      have hX0 : X i0 = x₀ := funext fun t => by simp [X, i0]
      have hY0 : Y i0 = y₀ := funext fun t => by simp [Y, i0]
      rw [hX0, hY0]; exact h00'
    · have hi0 : i = i0 := Fin.ext hi; subst hi0
      have hX0 : X i0 = x₀ := funext fun t => by simp [X, i0]
      have hYj : Y j = (T i0 j * (T i0 i0)⁻¹) • y₀ + v ⟨j.1 - 1, by omega⟩ :=
        funext fun t => by simp [Y, hj]
      have hvj : dotProduct x₀ (v ⟨j.1 - 1, by omega⟩) = 0 := congrFun (hv ⟨j.1 - 1, by omega⟩) 0
      rw [hX0, hYj, dotProduct_add, dotProduct_smul, smul_eq_mul, h00', hvj, add_zero]; field_simp [ht]
    · have hj0 : j = i0 := Fin.ext hj; subst hj0
      have hXi : X i = (T i i0 * (T i0 i0)⁻¹) • x₀ + u ⟨i.1 - 1, by omega⟩ :=
        funext fun t => by simp [X, hi]
      have hY0 : Y i0 = y₀ := funext fun t => by simp [Y, i0]
      have hui : dotProduct (u ⟨i.1 - 1, by omega⟩) y₀ = 0 := by
        rw [dotProduct_comm]; exact congrFun (hu ⟨i.1 - 1, by omega⟩) 0
      rw [hXi, hY0, add_dotProduct, smul_dotProduct, smul_eq_mul, h00', hui, add_zero]; field_simp [ht]
    · have hXi : X i = (T i i0 * (T i0 i0)⁻¹) • x₀ + u ⟨i.1 - 1, by omega⟩ :=
        funext fun t => by simp [X, hi]
      have hYj : Y j = (T i0 j * (T i0 i0)⁻¹) • y₀ + v ⟨j.1 - 1, by omega⟩ :=
        funext fun t => by simp [Y, hj]
      have hui : dotProduct (u ⟨i.1 - 1, by omega⟩) y₀ = 0 := by
        rw [dotProduct_comm]; exact congrFun (hu ⟨i.1 - 1, by omega⟩) 0
      have hvj : dotProduct x₀ (v ⟨j.1 - 1, by omega⟩) = 0 := congrFun (hv ⟨j.1 - 1, by omega⟩) 0
      have hi_eq : (⟨(i.1 - 1) + 1, by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
      have hj_eq : (⟨(j.1 - 1) + 1, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
      rw [hXi, hYj, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, smul_dotProduct,
        dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        h00', hui, hvj, huv ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩]
      simp only [M, Matrix.of_apply, hi_eq, hj_eq, mul_zero, zero_add, add_zero]; field_simp [ht]; ring
  · push Not at ht; have hxy0 : dotProduct x₀ y₀ = 0 := h00.trans ht
    obtain ⟨ex0, hex0⟩ := dot_surj_of_li ![y₀] (li_singleton hy₀) ![1]
    obtain ⟨ey, hey⟩ := dot_surj_of_li ![x₀] (li_singleton hx₀) ![1]
    have hex0' : dotProduct ex0 y₀ = 1 := by rw [dotProduct_comm]; simpa using hex0 0
    have hey' : dotProduct x₀ ey = 1 := by simpa using hey 0
    let ex : Fin b → K := ex0 - dotProduct ex0 ey • x₀
    have hex_y0 : dotProduct ex y₀ = 1 := by
      simp only [ex, sub_dotProduct, smul_dotProduct, smul_eq_mul, hex0', hxy0, mul_zero, sub_zero]
    have hex_ey : dotProduct ex ey = 0 := by
      simp only [ex, sub_dotProduct, smul_dotProduct, smul_eq_mul, hey', mul_one, sub_self]
    let A₁ := LinearMap.ker (dotLin ![y₀, ey]); let A₂ := LinearMap.ker (dotLin ![x₀, ex])
    have hnd : ∀ v ∈ A₁, (∀ w ∈ A₂, dotProduct v w = 0) → v = 0 := fun v hv1 hv2 => by
      have hv_span := hperp_orth v (Submodule.span K {x₀, ex}) fun w hw =>
        hv2 w (funext fun i => by
          fin_cases i
          · exact hw x₀ (Submodule.subset_span (Or.inl rfl))
          · exact hw ex (Submodule.subset_span (Or.inr rfl)))
      rcases Submodule.mem_span_pair.mp hv_span with ⟨c₁, c₂, rfl⟩
      have h1 : dotProduct (c₁ • x₀ + c₂ • ex) y₀ = 0 := by rw [dotProduct_comm]; exact congrFun hv1 0
      have h2 : dotProduct (c₁ • x₀ + c₂ • ex) ey = 0 := by rw [dotProduct_comm]; exact congrFun hv1 1
      rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, hxy0, hex_y0,
        mul_zero, zero_add, mul_one] at h1
      rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, hey', hex_ey,
        mul_one, mul_zero, add_zero] at h2
      rw [h1, h2, zero_smul, zero_smul, add_zero]
    obtain ⟨u, v, hu, hv, huv⟩ := nondeg_realize_rr A₁ A₂
      (by change m - 1 ≤ finrank K (LinearMap.ker (dotLin ![y₀, ey])); have h := dotLin_ker_finrank_ge ![y₀, ey]; simp at h; omega) hnd
      (Matrix.of fun i j : Fin (m - 1) => T ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩)
    let X : Matrix (Fin m) (Fin b) K := Matrix.of fun i =>
      if hi : i.1 = 0 then x₀ else T i i0 • ex + u ⟨i.1 - 1, by omega⟩
    let Y : Matrix (Fin m) (Fin b) K := Matrix.of fun j =>
      if hj : j.1 = 0 then y₀ else T i0 j • ey + v ⟨j.1 - 1, by omega⟩
    refine ⟨X, Y, funext fun t => by simp [X, i0], funext fun t => by simp [Y, i0], Matrix.ext fun i j => ?_⟩
    change dotProduct (X i) (Y j) = T i j
    by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
    · have hi0 : i = i0 := Fin.ext hi; have hj0 : j = i0 := Fin.ext hj
      subst hi0; subst hj0
      have hX0 : X i0 = x₀ := funext fun t => by simp [X, i0]
      have hY0 : Y i0 = y₀ := funext fun t => by simp [Y, i0]
      rw [hX0, hY0]; exact h00
    · have hi0 : i = i0 := Fin.ext hi; subst hi0
      have hX0 : X i0 = x₀ := funext fun t => by simp [X, i0]
      have hYj : Y j = T i0 j • ey + v ⟨j.1 - 1, by omega⟩ := funext fun t => by simp [Y, hj]
      rw [hX0, hYj, dotProduct_add, dotProduct_smul, smul_eq_mul, hey', mul_one,
        show dotProduct x₀ (v ⟨j.1 - 1, by omega⟩) = 0 from congrFun (hv ⟨j.1 - 1, by omega⟩) 0, add_zero]
    · have hj0 : j = i0 := Fin.ext hj; subst hj0
      have hXi : X i = T i i0 • ex + u ⟨i.1 - 1, by omega⟩ := funext fun t => by simp [X, hi]
      have hY0 : Y i0 = y₀ := funext fun t => by simp [Y, i0]
      rw [hXi, hY0, add_dotProduct, smul_dotProduct, smul_eq_mul, hex_y0, mul_one,
        show dotProduct (u ⟨i.1 - 1, by omega⟩) y₀ = 0 by
          rw [dotProduct_comm]; exact congrFun (hu ⟨i.1 - 1, by omega⟩) 0, add_zero]
    · have hXi : X i = T i i0 • ex + u ⟨i.1 - 1, by omega⟩ := funext fun t => by simp [X, hi]
      have hYj : Y j = T i0 j • ey + v ⟨j.1 - 1, by omega⟩ := funext fun t => by simp [Y, hj]
      have hi_eq : (⟨(i.1 - 1) + 1, by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
      have hj_eq : (⟨(j.1 - 1) + 1, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
      rw [hXi, hYj, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, smul_dotProduct,
        dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hex_ey,
        show dotProduct (u ⟨i.1 - 1, by omega⟩) ey = 0 by
          rw [dotProduct_comm]; exact congrFun (hu ⟨i.1 - 1, by omega⟩) 1,
        show dotProduct ex (v ⟨j.1 - 1, by omega⟩) = 0 from congrFun (hv ⟨j.1 - 1, by omega⟩) 1,
        huv ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩]
      simp [hi_eq, hj_eq]

/-- Uniform `K^b × K^b` codim-`≤ b - 1` nonzero inner-product lemma (`b ≥ 4`, `k ≤ b - 1`, EVERY field `K`). -/
private lemma codim_le_b_sub_1_kb_hits_nonzero {K : Type*} [Field K] {b k : ℕ}
    (hb : 4 ≤ b) (hk : k ≤ b - 1)
    (a bv : Fin k → (Fin b → K)) (c : Fin k → K)
    (hli : LinearIndependent K (fun r : Fin k => (a r, bv r))) (t : K) :
    ∃ x y : Fin b → K, x ≠ 0 ∧ y ≠ 0 ∧ dotProduct x y = t ∧
      ∀ r : Fin k, dotProduct (a r) x + dotProduct (bv r) y = c r := by
  classical
  have hshift_nz : ∀ {j : ℕ} (_ : j < b) (v : Fin j → (Fin b → K)) (y₀ : Fin b → K),
      ∃ y : Fin b → K, y ≠ 0 ∧ ∀ r, dotProduct (v r) y = dotProduct (v r) y₀ := fun {j} hj v y₀ => by
    obtain ⟨w, hne, hker⟩ := exists_ker_ne_zero hj v
    by_cases h0 : y₀ = 0
    · exact ⟨w, hne, fun r => by rw [h0, dotProduct_zero, hker r]⟩
    · exact ⟨y₀, h0, fun _ => rfl⟩
  have hnot_li : ∀ (a bv : Fin k → (Fin b → K)) (c : Fin k → K),
      LinearIndependent K (fun r : Fin k => (a r, bv r)) → ¬ LinearIndependent K bv →
      ∃ x y : Fin b → K, x ≠ 0 ∧ y ≠ 0 ∧ dotProduct x y = t ∧
        ∀ r : Fin k, dotProduct (a r) x + dotProduct (bv r) y = c r := by
    intro a bv c hli hnd
    let s := finrank K (Submodule.span K (Set.range bv))
    obtain ⟨E, hs_le, hb'_li, hb'_zero⟩ := exists_row_reduction_split (K := K) bv
    have hs_lt : s < k := by
      by_contra hge
      have hseq : s = k := by omega
      apply hnd; rw [Fintype.linearIndependent_iff]; intro g hg
      have hE_li : LinearIndependent K (fun i : Fin k => ∑ r : Fin k, E.1 i r • bv r) := by
        convert hb'_li.comp (finCongr hseq.symm) (finCongr hseq.symm).injective using 1
        funext i; simp [finCongr]
      have hlin := li_of_unit_row_transform E⁻¹ (fun i : Fin k => ∑ r : Fin k, E.1 i r • bv r) hE_li
      have hback : (fun i : Fin k => ∑ l : Fin k, (E⁻¹).1 i l • ∑ r : Fin k, E.1 l r • bv r) = bv := by
        funext i
        calc ∑ l : Fin k, (E⁻¹).1 i l • ∑ r : Fin k, E.1 l r • bv r
            = ∑ r : Fin k, ((E⁻¹).1 * E.1) i r • bv r := by
              simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]; rw [Finset.sum_comm]
          _ = bv i := by
              rw [E.inv_mul, Finset.sum_eq_single i]
              · simp
              · intro r _ hri; simp [Ne.symm hri]
              · intro h'; exact absurd (Finset.mem_univ i) h'
      rw [hback] at hlin
      exact Fintype.linearIndependent_iff.mp hlin g hg
    let a' : Fin k → (Fin b → K) := fun i => ∑ r : Fin k, E.1 i r • a r
    let bv' : Fin k → (Fin b → K) := fun i => ∑ r : Fin k, E.1 i r • bv r
    let c' : Fin k → K := fun i => ∑ r : Fin k, E.1 i r * c r
    have hli' : LinearIndependent K (fun i : Fin k => (a' i, bv' i)) := by
      convert li_of_unit_row_transform E (fun r : Fin k => (a r, bv r)) hli using 1
      funext i; ext t <;> simp [a', bv', Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]
    let a_tail : Fin (k - s) → (Fin b → K) := fun j => a' ⟨s + j.1, by omega⟩
    have ha_tail_li : LinearIndependent K a_tail := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      let g' : Fin k → K := fun i => if hi : s ≤ i.1 then g ⟨i.1 - s, by omega⟩ else 0
      have hg'0 : ∑ i : Fin k, g' i • (a' i, bv' i) = 0 := by
        apply Prod.ext
        · rw [Prod.fst_sum]; change ∑ c : Fin k, (g' c • (a' c, bv' c)).1 = 0
          rw [← hg, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k => s ≤ i.1)]
          have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin k => ¬ (s ≤ i.1)), (g' i • (a' i, bv' i)).1 = 0 :=
            Finset.sum_eq_zero fun i hi => by simp [g', (Finset.mem_filter.mp hi).2]
          rw [h0, add_zero]
          refine Finset.sum_nbij (fun i : Fin k => (⟨i.1 - s, by omega⟩ : Fin (k - s)))
            (fun _ _ => Finset.mem_univ _)
            (fun x hx y hy h => by
              have hx' : s ≤ x.1 := (Finset.mem_filter.mp hx).2
              have hy' : s ≤ y.1 := (Finset.mem_filter.mp hy).2
              have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
            (fun j _ => ⟨⟨s + j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
              Fin.ext (by dsimp; omega)⟩)
            (fun i hi => by
              have hi' : s ≤ i.1 := (Finset.mem_filter.mp hi).2
              have hidx : (⟨s + (i.1 - s), by omega⟩ : Fin k) = i := Fin.ext (by dsimp; omega)
              simp only [g', hi', ↓reduceDIte, Prod.smul_fst, a_tail, hidx])
        · rw [Prod.snd_sum]
          refine Finset.sum_eq_zero fun i _ => ?_
          by_cases hi : s ≤ i.1
          · have hidx : (⟨s + (i.1 - s), by omega⟩ : Fin k) = i := Fin.ext (by dsimp; omega)
            have hbz : bv' i = 0 := hidx ▸ hb'_zero ⟨i.1 - s, by omega⟩
            simp [hbz]
          · simp [g', hi]
      have hg'z := Fintype.linearIndependent_iff.mp hli' g' hg'0
      intro j; simpa [g'] using hg'z ⟨s + j.1, by omega⟩
    obtain ⟨x₀, hx₀⟩ := dot_surj_of_li a_tail ha_tail_li (fun j => c' ⟨s + j.1, by omega⟩)
    let bv_head : Fin s → (Fin b → K) := fun i => bv' ⟨i.1, by omega⟩
    let Sb : Submodule K (Fin b → K) := Submodule.span K (Set.range bv_head)
    have hSb_dim : finrank K Sb = s := by rw [finrank_span_eq_card hb'_li, Fintype.card_fin]
    have ⟨v, hv_ker, hv_not⟩ : ∃ v ∈ LinearMap.ker (dotLin a_tail), v ∉ Sb := by
      by_contra hall; push Not at hall
      have h1 := dotLin_ker_finrank_ge a_tail
      have h2 := Submodule.finrank_mono (show LinearMap.ker (dotLin a_tail) ≤ Sb from hall)
      rw [hSb_dim] at h2; omega
    let x := if x₀ ∈ Sb then x₀ + v else x₀
    have hx_not : x ∉ Sb := by
      dsimp only [x]; split_ifs with h
      · exact fun ha => hv_not (by simpa using Sb.sub_mem ha h)
      · exact h
    have hx_eq : ∀ j : Fin (k - s), dotProduct (a_tail j) x = c' ⟨s + j.1, by omega⟩ := fun j => by
      dsimp only [x]; split_ifs
      · rw [dotProduct_add, hx₀ j, show dotProduct (a_tail j) v = 0 from congrFun hv_ker j, add_zero]
      · exact hx₀ j
    have hli_s1 : LinearIndependent K (Fin.snoc bv_head x) := li_snoc_of_not_mem_span hb'_li hx_not
    obtain ⟨y₀, hy₀⟩ := dot_surj_of_li (Fin.snoc bv_head x) hli_s1
      (Fin.snoc (fun i : Fin s => c' ⟨i.1, by omega⟩ - dotProduct (a' ⟨i.1, by omega⟩) x) t)
    obtain ⟨y, hy_ne, hy_eq⟩ := hshift_nz (by omega : s + 1 < b) (Fin.snoc bv_head x) y₀
    have hxy : dotProduct x y = t := by
      have h1 := hy_eq (Fin.last s); have h2 := hy₀ (Fin.last s)
      simp only [Fin.snoc_last] at h1 h2; exact h1.trans h2
    refine ⟨x, y, fun h0 => hx_not (h0 ▸ Sb.zero_mem), hy_ne, hxy, ?_⟩
    refine eq_of_unit_row_transform_eq E (fun r => dotProduct (a r) x + dotProduct (bv r) y) c fun i => ?_
    have hlhs : ∑ r : Fin k, E.1 i r * (dotProduct (a r) x + dotProduct (bv r) y) =
        dotProduct (a' i) x + dotProduct (bv' i) y := by
      simp only [a', bv', sum_dotProduct, smul_dotProduct, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    rw [hlhs]; change dotProduct (a' i) x + dotProduct (bv' i) y = c' i
    by_cases hi : i.1 < s
    · have h1 := hy_eq (⟨i.1, hi⟩ : Fin s).castSucc
      have h2 := hy₀ (⟨i.1, hi⟩ : Fin s).castSucc
      simp only [Fin.snoc_castSucc, bv_head] at h1 h2
      have hidx : (⟨i.1, by omega⟩ : Fin k) = i := Fin.ext rfl
      rw [hidx] at h1 h2; rw [h1.trans h2]; ring
    · have hidx : (⟨s + (i.1 - s), by omega⟩ : Fin k) = i := Fin.ext (by dsimp; omega)
      have hbz : bv' i = 0 := hidx ▸ hb'_zero ⟨i.1 - s, by omega⟩
      have hax : dotProduct (a' i) x = c' i := hidx ▸ hx_eq ⟨i.1 - s, by omega⟩
      rw [hbz, zero_dotProduct, add_zero, hax]
  by_cases hbli : LinearIndependent K bv
  · by_cases hali : LinearIndependent K a
    · by_cases hk_lt : k + 1 < b
      · have ⟨x, hx_not⟩ : ∃ x : Fin b → K, x ∉ Submodule.span K (Set.range bv) := by
          by_contra hall; push Not at hall
          have h1 := finrank_span_eq_card hbli
          rw [Submodule.eq_top_iff'.mpr hall, finrank_top, Module.finrank_fin_fun, Fintype.card_fin] at h1
          omega
        have hli_k1 : LinearIndependent K (Fin.snoc bv x) := li_snoc_of_not_mem_span hbli hx_not
        obtain ⟨y₀, hy₀⟩ := dot_surj_of_li (Fin.snoc bv x) hli_k1
          (Fin.snoc (fun r : Fin k => c r - dotProduct (a r) x) t)
        obtain ⟨y, hy_ne, hy_eq⟩ := hshift_nz hk_lt (Fin.snoc bv x) y₀
        refine ⟨x, y, fun h0 => hx_not (h0 ▸ Submodule.zero_mem _), hy_ne, ?_, fun r => ?_⟩
        · have h1 := hy_eq (Fin.last k); have h2 := hy₀ (Fin.last k)
          simp only [Fin.snoc_last] at h1 h2; exact h1.trans h2
        · have h1 := hy_eq r.castSucc; have h2 := hy₀ r.castSucc
          simp only [Fin.snoc_castSucc] at h1 h2; rw [h1.trans h2]; ring
      · have hk_eq : k = b - 1 := by omega
        have ⟨u, hu⟩ : ∃ u : Fin b → K, u ∉ Submodule.span K (Set.range bv) := by
          by_contra hall; push Not at hall
          have h1 := finrank_span_eq_card hbli
          rw [Submodule.eq_top_iff'.mpr hall, finrank_top, Module.finrank_fin_fun, Fintype.card_fin] at h1
          omega
        have ⟨x, hx_not, hx_good⟩ : ∃ x : Fin b → K, x ∉ Submodule.span K (Set.range bv) ∧
            (t ≠ 0 ∨ ∃ r : Fin k, dotProduct (a r) x ≠ c r) := by
          by_cases ht0 : t ≠ 0
          · exact ⟨u, hu, Or.inl ht0⟩
          · push Not at ht0; by_contra hall; push Not at hall
            have hnm : ∀ w ∈ Submodule.span K (Set.range bv), u + w ∉ Submodule.span K (Set.range bv) :=
              fun w hw ha => hu (by simpa using Submodule.sub_mem _ ha hw)
            have hker_le1 : finrank K (LinearMap.ker (dotLin a)) ≤ 1 := by
              have hrn := LinearMap.finrank_range_add_finrank_ker (dotLin a)
              have hsurj : Function.Surjective (dotLin a) := fun d => by
                obtain ⟨y, hy⟩ := dot_surj_of_li a hali d; exact ⟨y, funext hy⟩
              rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrn
              omega
            have hbv_ker : Submodule.span K (Set.range bv) ≤ LinearMap.ker (dotLin a) :=
              Submodule.span_le.mpr (by
                rintro _ ⟨r, rfl⟩; funext s
                have h1 := (hall (u + bv r) (hnm _ (Submodule.subset_span ⟨r, rfl⟩))).2 s
                rw [dotProduct_add, (hall u hu).2 s] at h1
                change dotProduct (a s) (bv r) = 0; linear_combination h1)
            have hle := Submodule.finrank_mono hbv_ker
            rw [finrank_span_eq_card hbli, Fintype.card_fin] at hle; omega
        have hli_k1 : LinearIndependent K (Fin.snoc bv x) := li_snoc_of_not_mem_span hbli hx_not
        obtain ⟨y, hy⟩ := dot_surj_of_li (Fin.snoc bv x) hli_k1
          (Fin.snoc (fun r : Fin k => c r - dotProduct (a r) x) t)
        have hxy : dotProduct x y = t := by simpa [Fin.snoc_last] using hy (Fin.last k)
        have hyr : ∀ r : Fin k, dotProduct (bv r) y = c r - dotProduct (a r) x := fun r => by
          simpa [Fin.snoc_castSucc] using hy r.castSucc
        refine ⟨x, y, fun h0 => hx_not (h0 ▸ Submodule.zero_mem _), fun h0 => ?_, hxy, fun r => by rw [hyr r]; ring⟩
        rcases hx_good with ht0 | ⟨r, hr⟩
        · rw [h0, dotProduct_zero] at hxy; exact ht0 hxy.symm
        · have h := hyr r; rw [h0, dotProduct_zero] at h; exact hr (sub_eq_zero.mp h.symm).symm
    · have hli_sw : LinearIndependent K (fun r : Fin k => (bv r, a r)) :=
        Fintype.linearIndependent_iff.mpr fun g hg =>
          Fintype.linearIndependent_iff.mp hli g (Prod.ext
            (by simpa [Prod.fst_sum, Prod.snd_sum] using congrArg Prod.snd hg)
            (by simpa [Prod.fst_sum, Prod.snd_sum] using congrArg Prod.fst hg))
      obtain ⟨y, x, hy, hx, hyx, heq⟩ := hnot_li bv a c hli_sw hali
      exact ⟨x, y, hx, hy, by rw [dotProduct_comm]; exact hyx, fun r => by rw [add_comm]; exact heq r⟩
  · exact hnot_li a bv c hli hbli

/-! ### 1.7 Master Case-1/2 Handler & Headline Theorem `matmul_surjective_of_codim_le_b_sub_m_add_2` -/

private lemma matmul_case2_alpha {K : Type*} [Field K] {m d : ℕ} (hm : 3 ≤ m) (hd : 1 ≤ d)
    (U V : Fin (d + 2) → Matrix (Fin m) (Fin (m + d)) K) (c : Fin (d + 2) → K)
    (T : Matrix (Fin m) (Fin m) K) (n : Fin d → (Fin (m + d) → K))
    (hn : LinearIndependent K n)
    (hli_head : LinearIndependent K (fun r : Fin (d + 1) => evalOnTuple n (U r.castSucc)))
    (hUlast_n : evalOnTuple n (U (Fin.last (d + 1))) = 0)
    (hnot_bad : ¬ (U (Fin.last (d + 1)) = 0 ∧
      ∀ i : Fin m, (V (Fin.last (d + 1))) i ∈ Submodule.span K (Set.range n))) :
    ∃ X Y : Matrix (Fin m) (Fin (m + d)) K, X * Yᵀ = T ∧
      ∀ r : Fin (d + 2), matDot (U r) X + matDot (V r) Y = c r := by
  classical
  let b := m + d
  obtain ⟨P, hP⟩ := exists_unit_first_rows (by omega : d ≤ b) n hn
  let Utilde : Fin (d + 2) → Matrix (Fin m) (Fin b) K := fun r => U r * P.1ᵀ
  let Vtilde : Fin (d + 2) → Matrix (Fin m) (Fin b) K := fun r => V r * (P⁻¹).1
  have hUcols : ∀ r (i : Fin m) (j : Fin d), Utilde r i ⟨j.1, by omega⟩ = (U r *ᵥ n j) i :=
    fun r i j => by
      simp only [Utilde, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun l _ => by rw [show P.1 ⟨j.1, by omega⟩ l = n j l from congrFun (hP j) l]
  let A : Matrix (Fin m) (Fin m) K := Matrix.of fun i j => Utilde (Fin.last (d + 1)) i ⟨d + j.1, by omega⟩
  let B : Matrix (Fin m) (Fin m) K := Matrix.of fun i j => Vtilde (Fin.last (d + 1)) i ⟨d + j.1, by omega⟩
  have hAB : A ≠ 0 ∨ B ≠ 0 := by
    by_contra h0; push Not at h0; apply hnot_bad
    have hUt_last : Utilde (Fin.last (d + 1)) = 0 := Matrix.ext fun i l => by
      by_cases hl : l.1 < d
      · have hidx : (⟨l.1, by omega⟩ : Fin b) = l := Fin.ext rfl
        rw [← hidx, hUcols _ i ⟨l.1, hl⟩, show U (Fin.last (d + 1)) *ᵥ n ⟨l.1, hl⟩ = 0 from
          congrFun hUlast_n ⟨l.1, hl⟩]; rfl
      · have hidx : (⟨d + (l.1 - d), by omega⟩ : Fin b) = l := Fin.ext (by dsimp; omega)
        rw [← hidx]; simpa [A] using congrFun (congrFun h0.1 i) ⟨l.1 - d, by omega⟩
    have hUlast_0 : U (Fin.last (d + 1)) = 0 := by
      have h := congrArg (· * ((P⁻¹).1)ᵀ) hUt_last; rw [Matrix.zero_mul] at h
      dsimp only [Utilde] at h
      rwa [Matrix.mul_assoc, ← Matrix.transpose_mul, P.inv_mul, Matrix.transpose_one, Matrix.mul_one] at h
    refine ⟨hUlast_0, fun i => ?_⟩
    have hV_eq : V (Fin.last (d + 1)) = Vtilde (Fin.last (d + 1)) * P.1 := by
      dsimp only [Vtilde]; rw [Matrix.mul_assoc, P.inv_mul, Matrix.mul_one]
    have hrow : (V (Fin.last (d + 1))) i = ∑ j : Fin d, Vtilde (Fin.last (d + 1)) i ⟨j.1, by omega⟩ • n j := by
      funext t; rw [hV_eq, Matrix.mul_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin b => l.1 < d)]
      have htail : ∑ l ∈ Finset.univ.filter (fun l : Fin b => ¬ (l.1 < d)),
          Vtilde (Fin.last (d + 1)) i l * P.1 l t = 0 := Finset.sum_eq_zero fun l hl => by
        have hl' : ¬ (l.1 < d) := (Finset.mem_filter.mp hl).2
        have hidx : (⟨d + (l.1 - d), by omega⟩ : Fin b) = l := Fin.ext (by dsimp; omega)
        have hv0 : Vtilde (Fin.last (d + 1)) i l = 0 := by
          rw [← hidx]; simpa [B] using congrFun (congrFun h0.2 i) ⟨l.1 - d, by omega⟩
        rw [hv0, zero_mul]
      rw [htail, add_zero, Finset.sum_apply]
      refine Finset.sum_nbij (fun l : Fin b => if hl : l.1 < d then (⟨l.1, hl⟩ : Fin d) else ⟨0, by omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun x hx y hy h => by
          have hx' : x.1 < d := (Finset.mem_filter.mp hx).2
          have hy' : y.1 < d := (Finset.mem_filter.mp hy).2
          simp only [hx', hy', ↓reduceDIte] at h
          exact Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, by simp [j.2]⟩)
        (fun l hl => by
          have hl' : l.1 < d := (Finset.mem_filter.mp hl).2
          have hidx : (⟨l.1, by omega⟩ : Fin b) = l := Fin.ext rfl
          have hPl : P.1 l t = n ⟨l.1, hl'⟩ t := by convert congrFun (hP ⟨l.1, hl'⟩) t
          simp only [hl', ↓reduceDIte, Pi.smul_apply, smul_eq_mul, hPl])
    rw [hrow]; exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨Xm, Ym, hXYm, hdot_last⟩ := matmul_mm_codim1_surjective hm A B T hAB (c (Fin.last (d + 1)))
  let Xbase : Matrix (Fin m) (Fin b) K := Matrix.of fun i l =>
    if hl : l.1 < d then 0 else Xm i ⟨l.1 - d, by omega⟩
  let Ytilde : Matrix (Fin m) (Fin b) K := Matrix.of fun i l =>
    if hl : l.1 < d then 0 else Ym i ⟨l.1 - d, by omega⟩
  -- Flatten `Fin d → Fin m → K` into `Fin (d * m) → K` to apply `dot_surj_of_li`.
  let flatU : Fin (d + 1) → (Fin (d * m) → K) := fun r t =>
    let p := finProdFinEquiv.symm t; (U r.castSucc *ᵥ n p.1) p.2
  have hflat_li : LinearIndependent K flatU := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    refine Fintype.linearIndependent_iff.mp hli_head g (funext fun j => funext fun i => ?_)
    have ht := congrFun hg (finProdFinEquiv (j, i))
    simp only [flatU, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Equiv.symm_apply_apply] at ht
    simpa only [evalOnTuple, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply] using ht
  obtain ⟨xflat, hxflat⟩ := dot_surj_of_li flatU hflat_li
    (fun r : Fin (d + 1) => c r.castSucc - (matDot (Utilde r.castSucc) Xbase + matDot (Vtilde r.castSucc) Ytilde))
  let Xtilde : Matrix (Fin m) (Fin b) K := Matrix.of fun i l =>
    if hl : l.1 < d then xflat (finProdFinEquiv (⟨l.1, hl⟩, i)) else Xm i ⟨l.1 - d, by omega⟩
  refine ⟨Xtilde * P.1, Ytilde * ((P⁻¹).1)ᵀ, ?_, fun r => ?_⟩
  · rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc P.1 (P⁻¹).1, P.mul_inv, Matrix.one_mul]
    ext i j; rw [Matrix.mul_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin b => l.1 < d)]
    have hhead : ∑ l ∈ Finset.univ.filter (fun l : Fin b => l.1 < d), Xtilde i l * Ytildeᵀ l j = 0 :=
      Finset.sum_eq_zero fun l hl => by simp [Ytilde, (Finset.mem_filter.mp hl).2]
    rw [hhead, zero_add]
    have hsum : ∑ l ∈ Finset.univ.filter (fun l : Fin b => ¬ (l.1 < d)), Xtilde i l * Ytildeᵀ l j =
        (Xm * Ymᵀ) i j := by
      rw [Matrix.mul_apply]
      refine Finset.sum_nbij (fun l : Fin b => (⟨l.1 - d, by omega⟩ : Fin m))
        (fun _ _ => Finset.mem_univ _)
        (fun x hx y hy h => by
          have hx' : ¬ (x.1 < d) := (Finset.mem_filter.mp hx).2
          have hy' : ¬ (y.1 < d) := (Finset.mem_filter.mp hy).2
          have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
        (fun k _ => ⟨⟨d + k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          Fin.ext (by dsimp; omega)⟩)
        (fun l hl => by
          have hl' : ¬ (l.1 < d) := (Finset.mem_filter.mp hl).2
          simp [Xtilde, Ytilde, hl'])
    rw [hsum, hXYm]
  · rw [matDot_mul_right (U r) Xtilde P.1, matDot_mul_right (V r) Ytilde ((P⁻¹).1)ᵀ,
      Matrix.transpose_transpose]
    change matDot (Utilde r) Xtilde + matDot (Vtilde r) Ytilde = c r
    have hsplit : matDot (Utilde r) Xtilde =
        (∑ j : Fin d, ∑ i : Fin m, (U r *ᵥ n j) i * xflat (finProdFinEquiv (j, i))) +
        matDot (Utilde r) Xbase := by
      simp only [matDot]
      have hrow : ∀ i : Fin m, ∑ l : Fin b, Utilde r i l * Xtilde i l =
          (∑ j : Fin d, (U r *ᵥ n j) i * xflat (finProdFinEquiv (j, i))) +
          ∑ l : Fin b, Utilde r i l * Xbase i l := fun i => by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin b => l.1 < d),
          ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin b => l.1 < d) (fun l => Utilde r i l * Xbase i l)]
        have hbase0 : ∑ l ∈ Finset.univ.filter (fun l : Fin b => l.1 < d), Utilde r i l * Xbase i l = 0 :=
          Finset.sum_eq_zero fun l hl => by simp [Xbase, (Finset.mem_filter.mp hl).2]
        have htail_eq : ∑ l ∈ Finset.univ.filter (fun l : Fin b => ¬ (l.1 < d)), Utilde r i l * Xtilde i l =
            ∑ l ∈ Finset.univ.filter (fun l : Fin b => ¬ (l.1 < d)), Utilde r i l * Xbase i l :=
          Finset.sum_congr rfl fun l hl => by simp [Xtilde, Xbase, (Finset.mem_filter.mp hl).2]
        rw [hbase0, zero_add, htail_eq]; congr 1
        refine Finset.sum_nbij (fun l : Fin b => if hl : l.1 < d then (⟨l.1, hl⟩ : Fin d) else ⟨0, by omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun x hx y hy h => by
            have hx' : x.1 < d := (Finset.mem_filter.mp hx).2
            have hy' : y.1 < d := (Finset.mem_filter.mp hy).2
            simp only [hx', hy', ↓reduceDIte] at h
            exact Fin.ext (by simpa using congrArg Fin.val h))
          (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, by simp [j.2]⟩)
          (fun l hl => by
            have hl' : l.1 < d := (Finset.mem_filter.mp hl).2
            have hidx : (⟨l.1, by omega⟩ : Fin b) = l := Fin.ext rfl
            have hUc : Utilde r i l = (U r *ᵥ n ⟨l.1, hl'⟩) i := by convert hUcols r i ⟨l.1, hl'⟩
            simp only [Xtilde, Matrix.of_apply, hl', ↓reduceDIte, hUc])
      rw [Finset.sum_congr rfl fun i _ => hrow i, Finset.sum_add_distrib, Finset.sum_comm]
    rw [hsplit]
    refine Fin.lastCases ?_ (fun r' => ?_) r
    · have h0 : ∑ j : Fin d, ∑ i : Fin m, (U (Fin.last (d + 1)) *ᵥ n j) i * xflat (finProdFinEquiv (j, i)) = 0 :=
        Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ => by
          rw [show U (Fin.last (d + 1)) *ᵥ n j = 0 from congrFun hUlast_n j]; simp
      rw [h0, zero_add]
      have hU_A : matDot (Utilde (Fin.last (d + 1))) Xbase = matDot A Xm := by
        simp only [matDot, A, Matrix.of_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin b => l.1 < d)]
        have hlt0 : ∑ l ∈ Finset.univ.filter (fun l : Fin b => l.1 < d), Utilde (Fin.last (d + 1)) i l * Xbase i l = 0 :=
          Finset.sum_eq_zero fun l hl => by simp [Xbase, (Finset.mem_filter.mp hl).2]
        rw [hlt0, zero_add]
        refine Finset.sum_nbij (fun l : Fin b => (⟨l.1 - d, by omega⟩ : Fin m))
          (fun _ _ => Finset.mem_univ _)
          (fun x hx y hy h => by
            have hx' : ¬ (x.1 < d) := (Finset.mem_filter.mp hx).2
            have hy' : ¬ (y.1 < d) := (Finset.mem_filter.mp hy).2
            have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
          (fun k _ => ⟨⟨d + k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
            Fin.ext (by dsimp; omega)⟩)
          (fun l hl => by
            have hl' : ¬ (l.1 < d) := (Finset.mem_filter.mp hl).2
            have hidx : (⟨d + (l.1 - d), by omega⟩ : Fin b) = l := Fin.ext (by dsimp; omega)
            simp only [Xbase, Matrix.of_apply, hl', ↓reduceDIte, hidx])
      have hV_B : matDot (Vtilde (Fin.last (d + 1))) Ytilde = matDot B Ym := by
        simp only [matDot, B, Matrix.of_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin b => l.1 < d)]
        have hlt0 : ∑ l ∈ Finset.univ.filter (fun l : Fin b => l.1 < d), Vtilde (Fin.last (d + 1)) i l * Ytilde i l = 0 :=
          Finset.sum_eq_zero fun l hl => by simp [Ytilde, (Finset.mem_filter.mp hl).2]
        rw [hlt0, zero_add]
        refine Finset.sum_nbij (fun l : Fin b => (⟨l.1 - d, by omega⟩ : Fin m))
          (fun _ _ => Finset.mem_univ _)
          (fun x hx y hy h => by
            have hx' : ¬ (x.1 < d) := (Finset.mem_filter.mp hx).2
            have hy' : ¬ (y.1 < d) := (Finset.mem_filter.mp hy).2
            have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
          (fun k _ => ⟨⟨d + k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
            Fin.ext (by dsimp; omega)⟩)
          (fun l hl => by
            have hl' : ¬ (l.1 < d) := (Finset.mem_filter.mp hl).2
            have hidx : (⟨d + (l.1 - d), by omega⟩ : Fin b) = l := Fin.ext (by dsimp; omega)
            simp only [Ytilde, Matrix.of_apply, hl', ↓reduceDIte, hidx])
      rw [hU_A, hV_B]; exact hdot_last
    · have hdot_r : ∑ j : Fin d, ∑ i : Fin m, (U r'.castSucc *ᵥ n j) i * xflat (finProdFinEquiv (j, i)) =
          dotProduct (flatU r') xflat := by
        simp only [dotProduct, flatU]
        rw [← Fintype.sum_prod_type', ← Equiv.sum_comp finProdFinEquiv.symm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Equiv.apply_symm_apply]
      rw [hdot_r, hxflat r']; ring

private lemma matmul_case_rank_ge_d_add_1_U {K : Type*} [Field K] {m d : ℕ} (hm : 3 ≤ m) (hd : 1 ≤ d)
    (U V : Fin (d + 2) → Matrix (Fin m) (Fin (m + d)) K) (c : Fin (d + 2) → K)
    (T : Matrix (Fin m) (Fin m) K)
    (hli : LinearIndependent K (fun r : Fin (d + 2) => (U r, V r)))
    (n : Fin d → (Fin (m + d) → K)) (hn : LinearIndependent K n)
    (hrk : d + 1 ≤ finrank K ((Submodule.span K (Set.range U)).map (evalOnTuple n))) :
    ∃ X Y : Matrix (Fin m) (Fin (m + d)) K, X * Yᵀ = T ∧
      ∀ r : Fin (d + 2), matDot (U r) X + matDot (V r) Y = c r := by
  classical
  let b := m + d
  have hsp_eq : (Submodule.span K (Set.range U)).map (evalOnTuple n) =
      Submodule.span K (Set.range fun r => evalOnTuple n (U r)) := by
    rw [Submodule.map_span]; congr 1; ext x; simp
  rw [hsp_eq] at hrk
  let rk := finrank K (Submodule.span K (Set.range fun r => evalOnTuple n (U r)))
  obtain ⟨E, hrk_le, hU'_li, hU'_zero⟩ := exists_row_reduction_split (K := K) (fun r => evalOnTuple n (U r))
  let U' : Fin (d + 2) → Matrix (Fin m) (Fin b) K := fun i => ∑ s : Fin (d + 2), E.1 i s • U s
  let V' : Fin (d + 2) → Matrix (Fin m) (Fin b) K := fun i => ∑ s : Fin (d + 2), E.1 i s • V s
  let c' : Fin (d + 2) → K := fun i => ∑ s : Fin (d + 2), E.1 i s * c s
  have hUV'_li : LinearIndependent K (fun i : Fin (d + 2) => (U' i, V' i)) := by
    convert li_of_unit_row_transform E (fun s => (U s, V s)) hli using 1
    funext i; ext a l <;> simp [U', V', Prod.fst_sum, Prod.snd_sum]
  have heval_U' : ∀ i : Fin (d + 2), evalOnTuple n (U' i) = ∑ s : Fin (d + 2), E.1 i s • evalOnTuple n (U s) :=
    fun i => by simp only [U', map_sum, map_smul]
  suffices hsolve : ∃ X Y : Matrix (Fin m) (Fin b) K, X * Yᵀ = T ∧
      ∀ i : Fin (d + 2), matDot (U' i) X + matDot (V' i) Y = c' i by
    obtain ⟨X, Y, hXY, heq'⟩ := hsolve
    refine ⟨X, Y, hXY, eq_of_unit_row_transform_eq E (fun s => matDot (U s) X + matDot (V s) Y) c fun i => ?_⟩
    have hlhs : ∑ s : Fin (d + 2), E.1 i s * (matDot (U s) X + matDot (V s) Y) =
        matDot (U' i) X + matDot (V' i) Y := by
      simp only [U', V', matDot_sum_left, matDot_smul_left, mul_add, Finset.sum_add_distrib]
    rw [hlhs]; exact heq' i
  by_cases hrk_full : rk = d + 2
  · -- Case 1: full rank `d + 2` on `n`!
    have hU'_all_li : LinearIndependent K (fun i : Fin (d + 2) => evalOnTuple n (U' i)) := by
      convert hU'_li.comp (finCongr hrk_full.symm) (finCongr hrk_full.symm).injective using 1
      funext i; rw [heval_U']; rfl
    obtain ⟨P, hP⟩ := exists_unit_first_rows (by omega : d ≤ b) n hn
    let Xbase : Matrix (Fin m) (Fin b) K := Matrix.of fun i l =>
      if hl : l.1 < d then 0 else T i ⟨l.1 - d, by omega⟩
    let Ytilde : Matrix (Fin m) (Fin b) K := Matrix.of fun i l =>
      if hl : l.1 < d then 0 else if i.1 = l.1 - d then 1 else 0
    let flatU : Fin (d + 2) → (Fin (d * m) → K) := fun r t =>
      let p := finProdFinEquiv.symm t; (U' r *ᵥ n p.1) p.2
    have hflat_li : LinearIndependent K flatU := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      refine Fintype.linearIndependent_iff.mp hU'_all_li g (funext fun j => funext fun i => ?_)
      have ht := congrFun hg (finProdFinEquiv (j, i))
      simp only [flatU, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Equiv.symm_apply_apply] at ht
      simpa only [evalOnTuple, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Pi.zero_apply] using ht
    let Utilde : Fin (d + 2) → Matrix (Fin m) (Fin b) K := fun r => U' r * P.1ᵀ
    let Vtilde : Fin (d + 2) → Matrix (Fin m) (Fin b) K := fun r => V' r * (P⁻¹).1
    obtain ⟨xflat, hxflat⟩ := dot_surj_of_li flatU hflat_li
      (fun r : Fin (d + 2) => c' r - (matDot (Utilde r) Xbase + matDot (Vtilde r) Ytilde))
    let Xtilde : Matrix (Fin m) (Fin b) K := Matrix.of fun i l =>
      if hl : l.1 < d then xflat (finProdFinEquiv (⟨l.1, hl⟩, i)) else T i ⟨l.1 - d, by omega⟩
    refine ⟨Xtilde * P.1, Ytilde * ((P⁻¹).1)ᵀ, ?_, fun r => ?_⟩
    · rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
        ← Matrix.mul_assoc P.1 (P⁻¹).1, P.mul_inv, Matrix.one_mul]
      ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single ⟨d + j.1, by omega⟩]
      · simp [Xtilde, Ytilde]
      · intro l _ hlj
        by_cases hl : l.1 < d
        · simp [Ytilde, hl]
        · have hne : j.1 ≠ l.1 - d := fun h => hlj (Fin.ext (by dsimp; omega))
          simp [Ytilde, hl, hne]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · rw [matDot_mul_right (U' r) Xtilde P.1, matDot_mul_right (V' r) Ytilde ((P⁻¹).1)ᵀ,
        Matrix.transpose_transpose]
      change matDot (Utilde r) Xtilde + matDot (Vtilde r) Ytilde = c' r
      have hUcols : ∀ (i : Fin m) (j : Fin d), Utilde r i ⟨j.1, by omega⟩ = (U' r *ᵥ n j) i := fun i j => by
        simp only [Utilde, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
        exact Finset.sum_congr rfl fun l _ => by rw [show P.1 ⟨j.1, by omega⟩ l = n j l from congrFun (hP j) l]
      have hsplit : matDot (Utilde r) Xtilde = dotProduct (flatU r) xflat + matDot (Utilde r) Xbase := by
        have hdot : dotProduct (flatU r) xflat =
            ∑ i : Fin m, ∑ j : Fin d, (U' r *ᵥ n j) i * xflat (finProdFinEquiv (j, i)) := by
          simp only [dotProduct, flatU]
          rw [← Equiv.sum_comp finProdFinEquiv]
          simp only [Equiv.symm_apply_apply]
          rw [Fintype.sum_prod_type, Finset.sum_comm]
        rw [hdot]; simp only [matDot, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin b => l.1 < d),
          ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin b => l.1 < d) (fun l => Utilde r i l * Xbase i l)]
        have hbase0 : ∑ l ∈ Finset.univ.filter (fun l : Fin b => l.1 < d), Utilde r i l * Xbase i l = 0 :=
          Finset.sum_eq_zero fun l hl => by simp [Xbase, (Finset.mem_filter.mp hl).2]
        have htail_eq : ∑ l ∈ Finset.univ.filter (fun l : Fin b => ¬ (l.1 < d)), Utilde r i l * Xtilde i l =
            ∑ l ∈ Finset.univ.filter (fun l : Fin b => ¬ (l.1 < d)), Utilde r i l * Xbase i l :=
          Finset.sum_congr rfl fun l hl => by simp [Xtilde, Xbase, (Finset.mem_filter.mp hl).2]
        rw [hbase0, zero_add, htail_eq]; congr 1
        refine Finset.sum_nbij (fun l : Fin b => if hl : l.1 < d then (⟨l.1, hl⟩ : Fin d) else ⟨0, by omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun x hx y hy h => by
            have hx' : x.1 < d := (Finset.mem_filter.mp hx).2
            have hy' : y.1 < d := (Finset.mem_filter.mp hy).2
            simp only [hx', hy', ↓reduceDIte] at h
            exact Fin.ext (by simpa using congrArg Fin.val h))
          (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, by simp [j.2]⟩)
          (fun l hl => by
            have hl' : l.1 < d := (Finset.mem_filter.mp hl).2
            have hidx : (⟨l.1, by omega⟩ : Fin b) = l := Fin.ext rfl
            have hUc : Utilde r i l = (U' r *ᵥ n ⟨l.1, hl'⟩) i := by convert hUcols i ⟨l.1, hl'⟩
            simp only [Xtilde, Matrix.of_apply, hl', ↓reduceDIte, hUc])
      rw [hsplit, hxflat r]; ring
  · -- Case 2: rank = `d + 1` on `n`!
    have hrk_eq : rk = d + 1 := by omega
    have hli_head : LinearIndependent K (fun r : Fin (d + 1) => evalOnTuple n (U' r.castSucc)) := by
      convert hU'_li.comp (finCongr hrk_eq.symm) (finCongr hrk_eq.symm).injective using 1
      funext r; rw [heval_U']; rfl
    have hUlast_n : evalOnTuple n (U' (Fin.last (d + 1))) = 0 := by
      rw [heval_U']
      have hz := hU'_zero ⟨0, by omega⟩
      have hidx : (⟨rk + 0, by omega⟩ : Fin (d + 2)) = Fin.last (d + 1) := Fin.ext (by dsimp; omega)
      rwa [hidx] at hz
    by_cases hbad : U' (Fin.last (d + 1)) = 0 ∧
        ∀ i : Fin m, (V' (Fin.last (d + 1))) i ∈ Submodule.span K (Set.range n)
    · rcases hbad with ⟨hUlast0, hVlast_rows⟩
      have hVlast_ne : V' (Fin.last (d + 1)) ≠ 0 := fun hV0 => by
        let g : Fin (d + 2) → K := Pi.single (Fin.last (d + 1)) (1 : K)
        have hsum0 : ∑ r : Fin (d + 2), g r • (U' r, V' r) = 0 := by
          rw [Finset.sum_eq_single (Fin.last (d + 1))]
          · simp [g, hUlast0, hV0]
          · intro r _ hne; simp [g, Pi.single_eq_of_ne hne]
          · intro h'; exact absurd (Finset.mem_univ _) h'
        have h1 := Fintype.linearIndependent_iff.mp hUV'_li g hsum0 (Fin.last (d + 1))
        simp [g] at h1
      have ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, (V' (Fin.last (d + 1))) i₀ ≠ 0 := by
        by_contra h; push Not at h; apply hVlast_ne; ext i j; exact congrFun (h i) j
      obtain ⟨n', hn'_li, hv₀_not, hli_head'⟩ := exists_avoiding_d_subspace_rank_d_add_1 hm hd
        (fun r : Fin (d + 1) => U' r.castSucc) n hn hli_head ((V' (Fin.last (d + 1))) i₀) hi₀
      exact matmul_case2_alpha hm hd U' V' c' T n' hn'_li hli_head'
        (by rw [hUlast0, map_zero]) (fun ⟨_, hrows'⟩ => hv₀_not (hrows' i₀))
    · exact matmul_case2_alpha hm hd U' V' c' T n hn hli_head hUlast_n hbad

/-- **`[HEADLINE FRONT B — UNIVERSAL RECTANGULAR CODIM-(b - m + 2) SURJECTIVITY (3 ≤ m < b, EVERY FIELD K)]`:**
Over **EVERY** field `K` (finite or infinite, any characteristic, including `𝔽₂` and `𝔽₄`) and
**ALL** `3 ≤ m < b`, **EVERY** affine sheet `z₀ + W ⊆ (K^{m × b})²` of codimension `≤ b - m + 2`
(`2 * m * b - (b - m + 2) ≤ finrank K W`) maps **SURJECTIVELY** onto `K^{m × m}` under `(X, Y) ↦ X * Yᵀ`!
Upgrades Track 20's universal `b - m + 1` surjectivity by `+1` for ALL `3 ≤ m < b`! -/
theorem matmul_surjective_of_codim_le_b_sub_m_add_2 {K : Type*} [Field K] {m b : ℕ}
    (hm : 3 ≤ m) (hmb : m < b)
    (z₀ : Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K)
    (W : Submodule K (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K))
    (hW : 2 * m * b - (b - m + 2) ≤ finrank K W)
    (T : Matrix (Fin m) (Fin m) K) :
    ∃ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ = T := by
  classical
  -- Step 1: If codim ≤ b - m + 1, delegate immediately to Track 20!
  by_cases hle1 : 2 * m * b - (b - m + 1) ≤ finrank K W
  · exact matmul_surjective_of_codim_le_b_sub_m_add_one (by omega) hmb z₀ W hle1 T
  -- Step 2: Check left-split (`d_Y ≤ b - m`) and right-split (`d_X ≤ b - m`) via `full_row_rank_of_codim_le_b_sub_m_add_2`!
  let DY : Submodule K (Matrix (Fin m) (Fin b) K) := zeroSliceRight W
  by_cases hDY_le : m * b - finrank K DY ≤ b - m
  · exact matmul_surjective_from_left_split_m3 hm (le_of_lt hmb) z₀ W hDY_le hW T
  let DX : Submodule K (Matrix (Fin m) (Fin b) K) :=
    { carrier := { X | (X, (0 : Matrix (Fin m) (Fin b) K)) ∈ W }
      zero_mem' := W.zero_mem
      add_mem' := fun h1 h2 => by simpa using W.add_mem h1 h2
      smul_mem' := fun c _ h => by simpa using W.smul_mem c h }
  by_cases hDX_le : m * b - finrank K DX ≤ b - m
  · let swap : (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K) ≃ₗ[K]
        (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K) := LinearEquiv.prodComm K _ _
    let W' := W.map swap.toLinearMap
    have hW'_dim : finrank K W' = finrank K W := LinearEquiv.finrank_map_eq swap W
    have hDY'_eq : zeroSliceRight W' = DX := by
      ext X; simp only [zeroSliceRight, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
        Set.mem_ofPred_eq, W', Submodule.mem_map, swap, LinearEquiv.coe_toLinearMap,
        LinearEquiv.prodComm_apply, DX]
      exact ⟨fun ⟨p, hp, hEq⟩ => by
        have hp1 : p.2 = 0 := congrArg Prod.fst hEq; have hp2 : p.1 = X := congrArg Prod.snd hEq
        rwa [← hp2, ← hp1], fun hX => ⟨(X, 0), hX, rfl⟩⟩
    obtain ⟨w', ⟨w, hw, rfl⟩, hEq⟩ := matmul_surjective_from_left_split_m3 hm (le_of_lt hmb)
      (z₀.2, z₀.1) W' (by rw [hDY'_eq]; exact hDX_le) (by omega) Tᵀ
    refine ⟨w, hw, ?_⟩
    have hEq' : ((z₀.2, z₀.1) + swap w).1 * ((z₀.2, z₀.1) + swap w).2ᵀ = Tᵀ := hEq
    calc (z₀ + w).1 * (z₀ + w).2ᵀ = ((z₀ + w).2 * (z₀ + w).1ᵀ)ᵀ := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = (((z₀.2, z₀.1) + swap w).1 * ((z₀.2, z₀.1) + swap w).2ᵀ)ᵀ := rfl
      _ = Tᵀᵀ := by rw [hEq']
      _ = T := Matrix.transpose_transpose T
  -- Step 3: Exact codim `d + 2` (`b = m + d`), with BOTH `finrank (span U) ≥ d + 1` AND `finrank (span V) ≥ d + 1`!
  rcases Nat.exists_eq_add_of_le (le_of_lt hmb) with ⟨d, rfl⟩
  have hd : 1 ≤ d := by omega
  have hdimMat : finrank K (Matrix (Fin m) (Fin (m + d)) K) = m * (m + d) := by
    rw [Module.finrank_matrix]; simp
  have hdimAmb : finrank K (Matrix (Fin m) (Fin (m + d)) K × Matrix (Fin m) (Fin (m + d)) K) =
      2 * m * (m + d) := by rw [Module.finrank_prod, hdimMat]; ring
  have hq_eq : finrank K ((Matrix (Fin m) (Fin (m + d)) K × Matrix (Fin m) (Fin (m + d)) K) ⧸ W) = d + 2 := by
    have h := Submodule.finrank_quotient_add_finrank W; rw [hdimAmb] at h; omega
  let Bq := Module.finBasisOfFinrankEq K _ hq_eq
  let φ : Fin (d + 2) → (Matrix (Fin m) (Fin (m + d)) K × Matrix (Fin m) (Fin (m + d)) K) →ₗ[K] K :=
    fun r => (Bq.coord r).comp W.mkQ
  let U : Fin (d + 2) → Matrix (Fin m) (Fin (m + d)) K :=
    fun r => Matrix.of fun i j => φ r (Matrix.single i j 1, 0)
  let V : Fin (d + 2) → Matrix (Fin m) (Fin (m + d)) K :=
    fun r => Matrix.of fun i j => φ r (0, Matrix.single i j 1)
  let c : Fin (d + 2) → K := fun r => φ r z₀
  have hmat_decomp : ∀ M : Matrix (Fin m) (Fin (m + d)) K,
      M = ∑ i : Fin m, ∑ j : Fin (m + d), M i j • Matrix.single i j (1 : K) := fun M => by
    ext i j; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single, Matrix.of_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro s _ hsj; simp [hsj]
      · intro h'; exact absurd (Finset.mem_univ j) h'
    · intro r _ hri; exact Finset.sum_eq_zero fun _ _ => by simp [hri]
    · intro h'; exact absurd (Finset.mem_univ i) h'
  have hφ_eq : ∀ r (p : Matrix (Fin m) (Fin (m + d)) K × Matrix (Fin m) (Fin (m + d)) K),
      φ r p = matDot (U r) p.1 + matDot (V r) p.2 := fun r ⟨X, Y⟩ => by
    have hXY : (X, Y) = (∑ i : Fin m, ∑ j : Fin (m + d),
          X i j • (Matrix.single i j (1 : K), (0 : Matrix (Fin m) (Fin (m + d)) K))) +
        (∑ i : Fin m, ∑ j : Fin (m + d),
          Y i j • ((0 : Matrix (Fin m) (Fin (m + d)) K), Matrix.single i j (1 : K))) :=
      Prod.ext
        (by simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero, Finset.sum_const_zero, add_zero]; exact hmat_decomp X)
        (by simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_zero, Finset.sum_const_zero, zero_add]; exact hmat_decomp Y)
    conv_lhs => rw [hXY]
    simp only [map_add, map_sum, map_smul, smul_eq_mul, matDot, U, V, Matrix.of_apply]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _)
      (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _)
  have hmemW : ∀ X Y : Matrix (Fin m) (Fin (m + d)) K,
      (∀ r : Fin (d + 2), matDot (U r) X + matDot (V r) Y = c r) → (X, Y) - z₀ ∈ W := fun X Y heq => by
    rw [← Submodule.Quotient.mk_eq_zero]; change W.mkQ ((X, Y) - z₀) = 0
    rw [← Bq.sum_repr (W.mkQ ((X, Y) - z₀))]
    exact Finset.sum_eq_zero fun r _ => by
      have hr : Bq.repr (W.mkQ ((X, Y) - z₀)) r = 0 := by
        change φ r ((X, Y) - z₀) = 0; rw [map_sub, hφ_eq r (X, Y)]; exact sub_eq_zero.mpr (heq r)
      rw [hr, zero_smul]
  have hUV_li : LinearIndependent K (fun r : Fin (d + 2) => (U r, V r)) := by
    rw [Fintype.linearIndependent_iff]; intro g hg r
    obtain ⟨p, hp⟩ := Submodule.mkQ_surjective W (Bq r)
    have hsum0 : ∑ s : Fin (d + 2), g s * φ s p = 0 := by
      have h1 : matDot (∑ s : Fin (d + 2), g s • U s) p.1 +
          matDot (∑ s : Fin (d + 2), g s • V s) p.2 = 0 := by
        rw [show ∑ s : Fin (d + 2), g s • U s = 0 by simpa [Prod.fst_sum] using congrArg Prod.fst hg,
          show ∑ s : Fin (d + 2), g s • V s = 0 by simpa [Prod.snd_sum] using congrArg Prod.snd hg,
          matDot_zero_left, matDot_zero_left, add_zero]
      rw [← h1]; simp only [hφ_eq, mul_add, Finset.sum_add_distrib, matDot_sum_left, matDot_smul_left]
    have hφp : ∀ s : Fin (d + 2), φ s p = if s = r then 1 else 0 := fun s => by
      change Bq.coord s (W.mkQ p) = _
      rw [hp, Module.Basis.coord_apply, Bq.repr_self, Finsupp.single_apply]
      by_cases hsr : s = r
      · subst hsr; simp
      · simp [hsr, Ne.symm hsr]
    simpa [hφp] using hsum0
  have hUdim_ge : d + 1 ≤ finrank K (Submodule.span K (Set.range U)) := by
    have hDX_eq : DX = matFrobPerp37 (Submodule.span K (Set.range U)) := by
      ext X; simp only [DX, matFrobPerp37, Submodule.mem_mk, AddSubmonoid.mem_mk,
        AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
      constructor
      · intro hX M hM
        rw [Submodule.mem_span_range_iff_exists_fun] at hM
        obtain ⟨g, rfl⟩ := hM
        rw [matDot_comm, matDot_sum_left]
        exact Finset.sum_eq_zero fun r _ => by
          rw [matDot_smul_left]
          have h0 : φ r (X, 0) = 0 := by
            change Bq.coord r (W.mkQ (X, 0)) = 0
            rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hX, map_zero]
          rw [hφ_eq r (X, 0), matDot_comm (V r), matDot_zero_left, add_zero] at h0
          rw [h0, mul_zero]
      · intro hX
        have hmem := hmemW (X + z₀.1) z₀.2 fun r => by
          rw [matDot_add_right, matDot_comm (U r) X, hX (U r) (Submodule.subset_span ⟨r, rfl⟩),
            zero_add, ← hφ_eq r z₀]
        have heq : (X + z₀.1, z₀.2) - z₀ = (X, 0) := Prod.ext (by simp) (by simp)
        rwa [heq] at hmem
    have hsum := finrank_add_finrank_matFrobPerp37 (Submodule.span K (Set.range U))
    rw [← hDX_eq] at hsum; omega
  have hVdim_ge : d + 1 ≤ finrank K (Submodule.span K (Set.range V)) := by
    have hDY_eq : DY = matFrobPerp37 (Submodule.span K (Set.range V)) := by
      ext Y; simp only [DY, zeroSliceRight, matFrobPerp37, Submodule.mem_mk, AddSubmonoid.mem_mk,
        AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
      constructor
      · intro hY M hM
        rw [Submodule.mem_span_range_iff_exists_fun] at hM
        obtain ⟨g, rfl⟩ := hM
        rw [matDot_comm, matDot_sum_left]
        exact Finset.sum_eq_zero fun r _ => by
          rw [matDot_smul_left]
          have h0 : φ r (0, Y) = 0 := by
            change Bq.coord r (W.mkQ (0, Y)) = 0
            rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hY, map_zero]
          rw [hφ_eq r (0, Y), matDot_comm (U r), matDot_zero_left, zero_add] at h0
          rw [h0, mul_zero]
      · intro hY
        have hmem := hmemW z₀.1 (Y + z₀.2) fun r => by
          rw [matDot_add_right, matDot_comm (V r) Y, hY (V r) (Submodule.subset_span ⟨r, rfl⟩),
            zero_add, ← hφ_eq r z₀]
        have heq : (z₀.1, Y + z₀.2) - z₀ = (0, Y) := Prod.ext (by simp) (by simp)
        rwa [heq] at hmem
    have hsum := finrank_add_finrank_matFrobPerp37 (Submodule.span K (Set.range V))
    rw [← hDY_eq] at hsum; omega
  suffices hsolve : ∃ X Y : Matrix (Fin m) (Fin (m + d)) K, X * Yᵀ = T ∧
      ∀ r : Fin (d + 2), matDot (U r) X + matDot (V r) Y = c r by
    obtain ⟨X, Y, hXY, heq⟩ := hsolve
    exact ⟨(X, Y) - z₀, hmemW X Y heq, by simpa [add_sub_cancel] using hXY⟩
  -- Case 1/2: `U` achieves rank `≥ d + 1` on some `d`-tuple `n`.
  by_cases hU_hi : ∃ n : Fin d → (Fin (m + d) → K), LinearIndependent K n ∧
      d + 1 ≤ finrank K ((Submodule.span K (Set.range U)).map (evalOnTuple n))
  · obtain ⟨n, hn, hrk⟩ := hU_hi
    exact matmul_case_rank_ge_d_add_1_U hm hd U V c T hUV_li n hn hrk
  -- Case 3: `V` achieves rank `≥ d + 1` on some `d`-tuple `n`.
  by_cases hV_hi : ∃ n : Fin d → (Fin (m + d) → K), LinearIndependent K n ∧
      d + 1 ≤ finrank K ((Submodule.span K (Set.range V)).map (evalOnTuple n))
  · obtain ⟨n, hn, hrk⟩ := hV_hi
    have hli_sw : LinearIndependent K (fun r : Fin (d + 2) => (V r, U r)) :=
      Fintype.linearIndependent_iff.mpr fun g hg =>
        Fintype.linearIndependent_iff.mp hUV_li g (Prod.ext
          (by simpa [Prod.fst_sum, Prod.snd_sum] using congrArg Prod.snd hg)
          (by simpa [Prod.fst_sum, Prod.snd_sum] using congrArg Prod.fst hg))
    obtain ⟨Y, X, hYX, heq⟩ := matmul_case_rank_ge_d_add_1_U hm hd V U c Tᵀ hli_sw n hn hrk
    exact ⟨X, Y, by rw [← Matrix.transpose_transpose X, ← Matrix.transpose_mul, hYX, Matrix.transpose_transpose],
      fun r => by rw [add_comm]; exact heq r⟩
  -- Case 4: BOTH `span U` and `span V` have rank `≤ d` on every `d`-tuple ⇒ BOTH are 1-row!
  have hU_le1 : ∀ v₀ : Fin (m + d) → K,
      finrank K ((Submodule.span K (Set.range U)).map (evalMatRight v₀)) ≤ 1 := fun v₀ => by
    by_contra hgt; push Not at hgt
    exact hU_hi (greedy_subspace_separation hd (by omega) (Submodule.span K (Set.range U)) hUdim_ge ⟨v₀, hgt⟩)
  have hV_le1 : ∀ v₀ : Fin (m + d) → K,
      finrank K ((Submodule.span K (Set.range V)).map (evalMatRight v₀)) ≤ 1 := fun v₀ => by
    by_contra hgt; push Not at hgt
    exact hV_hi (greedy_subspace_separation hd (by omega) (Submodule.span K (Set.range V)) hVdim_ge ⟨v₀, hgt⟩)
  obtain ⟨uX, huX, hU1⟩ := rank_one_rigidity_general (Submodule.span K (Set.range U)) (by omega) hU_le1
  obtain ⟨uY, huY, hV1⟩ := rank_one_rigidity_general (Submodule.span K (Set.range V)) (by omega) hV_le1
  choose a haU using fun r => hU1 (U r) (Submodule.subset_span ⟨r, rfl⟩)
  choose bv hbvV using fun r => hV1 (V r) (Submodule.subset_span ⟨r, rfl⟩)
  have hab_li : LinearIndependent K (fun r : Fin (d + 2) => (a r, bv r)) := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    exact Fintype.linearIndependent_iff.mp hUV_li g (Prod.ext
      (Matrix.ext fun i j => by
        have hj := congrFun (congrArg Prod.fst hg) j
        simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Prod.fst_zero, Pi.zero_apply] at hj
        simp only [Prod.fst_sum, Prod.smul_fst, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          haU, Matrix.of_apply, Prod.fst_zero]
        change ∑ r : Fin (d + 2), g r * (uX i * a r j) = 0
        rw [show ∑ r : Fin (d + 2), g r * (uX i * a r j) = uX i * ∑ r : Fin (d + 2), g r * a r j by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, hj, mul_zero])
      (Matrix.ext fun i j => by
        have hj := congrFun (congrArg Prod.snd hg) j
        simp only [Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Prod.snd_zero, Pi.zero_apply] at hj
        simp only [Prod.snd_sum, Prod.smul_snd, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          hbvV, Matrix.of_apply, Prod.snd_zero]
        change ∑ r : Fin (d + 2), g r * (uY i * bv r j) = 0
        rw [show ∑ r : Fin (d + 2), g r * (uY i * bv r j) = uY i * ∑ r : Fin (d + 2), g r * bv r j by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, hj, mul_zero]))
  obtain ⟨P₁, hP₁0⟩ := exists_unit_row0 (by omega : 0 < m) uX huX
  obtain ⟨P₂, hP₂0⟩ := exists_unit_row0 (by omega : 0 < m) uY huY
  let T' := P₁.1 * T * P₂.1ᵀ
  obtain ⟨x₀, y₀, hx₀, hy₀, hxy, heq0⟩ := codim_le_b_sub_1_kb_hits_nonzero
    (b := m + d) (k := d + 2) (by omega) (by omega) a bv c hab_li (T' ⟨0, by omega⟩ ⟨0, by omega⟩)
  obtain ⟨X', Y', hX'0, hY'0, hXY'⟩ := schur_extend_mb (by omega) (by omega) x₀ y₀ hx₀ hy₀ T' hxy
  refine ⟨(P₁⁻¹).1 * X', (P₂⁻¹).1 * Y', ?_, fun r => ?_⟩
  · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc X', hXY']
    dsimp only [T']
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc (P₁⁻¹).1 P₁.1 T, P₁.inv_mul,
      Matrix.one_mul, Matrix.mul_assoc, ← Matrix.transpose_mul, P₂.inv_mul, Matrix.transpose_one, mul_one]
  · rw [haU r, hbvV r, row0_outer_dot (by omega) P₁ uX hP₁0 (a r) X',
      row0_outer_dot (by omega) P₂ uY hP₂0 (bv r) Y', hX'0, hY'0]
    exact heq0 r

/-! ### 1.8 Exact Infinite Family `minAvoidCodim(3, b, K) = b`, Upgraded Sheet-Cover Lower Bound, & Open-Fence Brackets -/

/-- **`[HEADLINE FRONT B.2 — COMPLETE EXACT CLASSIFICATION `minAvoidCodim(3, b, K) = b` FOR ALL `b ≥ 4` AND EVERY FIELD `K`]`:**
Closes Open Fence #5 (`(3, 5) = 5`) and the ENTIRE infinite `m = 3` family (`(3, 4) = 4`, `(3, 5) = 5`,
`(3, 6) = 6`, ...) to an **EXACT** equality over **EVERY** field `K`! -/
theorem matmul_m3_rect_exact_min_avoid_codim {K : Type*} [Field K] {b : ℕ} (hb : 4 ≤ b) :
    (∀ (z₀ : Matrix (Fin 3) (Fin b) K × Matrix (Fin 3) (Fin b) K)
       (W : Submodule K (Matrix (Fin 3) (Fin b) K × Matrix (Fin 3) (Fin b) K)),
       2 * 3 * b - (b - 1) ≤ finrank K W →
       ∀ T : Matrix (Fin 3) (Fin 3) K, ∃ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ = T) ∧
    (∃ (z₀ : Matrix (Fin 3) (Fin b) K × Matrix (Fin 3) (Fin b) K)
       (W : Submodule K (Matrix (Fin 3) (Fin b) K × Matrix (Fin 3) (Fin b) K))
       (T : Matrix (Fin 3) (Fin 3) K),
       finrank K W + b = 2 * 3 * b ∧ ∀ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ ≠ T) :=
  ⟨fun z₀ W hW T => matmul_surjective_of_codim_le_b_sub_m_add_2 (m := 3) (b := b)
    (by omega) (by omega) z₀ W (by rw [show b - 3 + 2 = b - 1 by omega]; exact hW) T,
   matmul_rect_zero_row_avoiding_witness (m := 3) (b := b) (by omega) (by omega)⟩

/-- **`[FRONT B.3 — UPGRADED FINITE-FIELD SHEET-COVER LOWER BOUND `≥ |K|^{b - m + 3}` FOR ALL `3 ≤ m < b`]`:** -/
theorem matmul_rect_sheet_cover_lb_m3 {K : Type*} [Field K] [Fintype K] {m b : ℕ}
    (hm : 3 ≤ m) (hmb : m < b)
    {ι : Type*} (I : Finset ι)
    (z : ι → Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K)
    (W : ι → Submodule K (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K))
    (havoid : ∀ α ∈ I, ∃ T : Matrix (Fin m) (Fin m) K, ∀ w ∈ W α, (z α + w).1 * (z α + w).2ᵀ ≠ T)
    (hcover : ∀ p : Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K, ∃ α ∈ I, p - z α ∈ W α) :
    Fintype.card K ^ (b - m + 3) ≤ I.card := by
  classical
  set q := Fintype.card K
  have hq_pos : 0 < q := Fintype.card_pos
  have hcard_amb : Fintype.card (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K) = q ^ (2 * m * b) := by
    rw [Fintype.card_prod]
    have hmat : Fintype.card (Matrix (Fin m) (Fin b) K) = q ^ (m * b) := by
      change Fintype.card (Fin m → Fin b → K) = q ^ (m * b)
      simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, q, ← pow_mul, mul_comm]
    rw [hmat, ← pow_add]; congr 1; ring
  have hbm_le : b - m + 3 ≤ 2 * m * b := by
    have h1 : b ≤ m * b := Nat.le_mul_of_pos_left b (by omega)
    have h2 : 2 * m * b = m * b + m * b := by ring
    omega
  have hsheet_le : ∀ α ∈ I, Fintype.card (W α) * q ^ (b - m + 3) ≤ q ^ (2 * m * b) := fun α hα => by
    have hdim : finrank K (W α) ≤ 2 * m * b - (b - m + 3) := by
      by_contra hgt; push Not at hgt
      obtain ⟨T, hT⟩ := havoid α hα
      obtain ⟨w, hw, hEq⟩ := matmul_surjective_of_codim_le_b_sub_m_add_2 hm hmb (z α) (W α) (by omega) T
      exact hT w hw hEq
    rw [Module.card_eq_pow_finrank (K := K) (V := W α), ← pow_add]
    exact Nat.pow_le_pow_right hq_pos (by omega)
  let S : ι → Finset (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K) :=
    fun α => Finset.univ.filter fun p => p - z α ∈ W α
  have hunion : q ^ (2 * m * b) ≤ ∑ α ∈ I, Fintype.card (W α) := by
    have hsub : Finset.univ ⊆ I.biUnion S := fun p _ => by
      obtain ⟨α, hα, hp⟩ := hcover p
      exact Finset.mem_biUnion.mpr ⟨α, hα, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
    have hcardS : ∀ α, (S α).card = Fintype.card (W α) := fun α => by
      have heq : S α = Finset.univ.image (fun w : W α => z α + w.1) := by
        ext p; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hp => ⟨⟨p - z α, hp⟩, add_sub_cancel (z α) p⟩, fun ⟨w, hw⟩ => by rw [← hw]; simp [w.2]⟩
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (add_left_cancel h))]; simp
    calc q ^ (2 * m * b) = Finset.univ.card := by rw [Finset.card_univ, hcard_amb]
      _ ≤ (I.biUnion S).card := Finset.card_le_card hsub
      _ ≤ ∑ α ∈ I, (S α).card := Finset.card_biUnion_le
      _ = ∑ α ∈ I, Fintype.card (W α) := Finset.sum_congr rfl fun α _ => hcardS α
  have hmul : q ^ (2 * m * b) * q ^ (b - m + 3) ≤ I.card * q ^ (2 * m * b) := calc
    q ^ (2 * m * b) * q ^ (b - m + 3) ≤ (∑ α ∈ I, Fintype.card (W α)) * q ^ (b - m + 3) :=
      Nat.mul_le_mul_right _ hunion
    _ = ∑ α ∈ I, Fintype.card (W α) * q ^ (b - m + 3) := Finset.sum_mul _ _ _
    _ ≤ ∑ _α ∈ I, q ^ (2 * m * b) := Finset.sum_le_sum hsheet_le
    _ = I.card * q ^ (2 * m * b) := by simp
  rw [mul_comm] at hmul; exact Nat.le_of_mul_le_mul_right hmul (pow_pos hq_pos _)

/-- **`[FRONT B.4]` Exact `(3, 5)` Classification `minAvoidCodim(3, 5, K) = 5` (Closing Open Fence #5)!** -/
theorem matmul_35_exact_min_avoid_codim {K : Type*} [Field K] :
    (∀ (z₀ : Matrix (Fin 3) (Fin 5) K × Matrix (Fin 3) (Fin 5) K)
       (W : Submodule K (Matrix (Fin 3) (Fin 5) K × Matrix (Fin 3) (Fin 5) K)),
       26 ≤ finrank K W →
       ∀ T : Matrix (Fin 3) (Fin 3) K, ∃ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ = T) ∧
    (∃ (z₀ : Matrix (Fin 3) (Fin 5) K × Matrix (Fin 3) (Fin 5) K)
       (W : Submodule K (Matrix (Fin 3) (Fin 5) K × Matrix (Fin 3) (Fin 5) K))
       (T : Matrix (Fin 3) (Fin 3) K),
       finrank K W + 5 = 30 ∧ ∀ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ ≠ T) := by
  simpa using matmul_m3_rect_exact_min_avoid_codim (K := K) (b := 5) (by omega)

/-- **`[FRONT B.5]` Upgraded `(4, 5)` Bracket `minAvoidCodim(4, 5, K) ∈ [4, 5]` (Was `[3, 5]`) Over Every Field `K`:** -/
theorem matmul_45_min_avoid_codim_bracket_4_5 {K : Type*} [Field K] :
    (∀ (z₀ : Matrix (Fin 4) (Fin 5) K × Matrix (Fin 4) (Fin 5) K)
       (W : Submodule K (Matrix (Fin 4) (Fin 5) K × Matrix (Fin 4) (Fin 5) K)),
       37 ≤ finrank K W →
       ∀ T : Matrix (Fin 4) (Fin 4) K, ∃ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ = T) ∧
    (∃ (z₀ : Matrix (Fin 4) (Fin 5) K × Matrix (Fin 4) (Fin 5) K)
       (W : Submodule K (Matrix (Fin 4) (Fin 5) K × Matrix (Fin 4) (Fin 5) K))
       (T : Matrix (Fin 4) (Fin 4) K),
       finrank K W + 5 = 40 ∧ ∀ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ ≠ T) :=
  ⟨fun z₀ W hW T => matmul_surjective_of_codim_le_b_sub_m_add_2 (m := 4) (b := 5)
    (by omega) (by omega) z₀ W (by omega) T,
   matmul_rect_zero_row_avoiding_witness (m := 4) (b := 5) (by omega) (by omega)⟩

/-- **`[FRONT B.6]` Upgraded `(6, 7)` Bracket `minAvoidCodim(6, 7, K) ∈ [4, 6]` (Was `[3, 6]`) Over Every Field `K`:** -/
theorem matmul_67_min_avoid_codim_bracket_4_6 {K : Type*} [Field K] :
    (∀ (z₀ : Matrix (Fin 6) (Fin 7) K × Matrix (Fin 6) (Fin 7) K)
       (W : Submodule K (Matrix (Fin 6) (Fin 7) K × Matrix (Fin 6) (Fin 7) K)),
       81 ≤ finrank K W →
       ∀ T : Matrix (Fin 6) (Fin 6) K, ∃ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ = T) ∧
    (∃ (z₀ : Matrix (Fin 6) (Fin 7) K × Matrix (Fin 6) (Fin 7) K)
       (W : Submodule K (Matrix (Fin 6) (Fin 7) K × Matrix (Fin 6) (Fin 7) K))
       (T : Matrix (Fin 6) (Fin 6) K),
       finrank K W + 6 = 84 ∧ ∀ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ ≠ T) :=
  ⟨fun z₀ W hW T => matmul_surjective_of_codim_le_b_sub_m_add_2 (m := 6) (b := 7)
    (by omega) (by omega) z₀ W (by omega) T,
   by simpa using matmul_rect_upper_triangular_avoiding_witness (K := K) (m := 6) (b := 7)
        (by omega) (by omega) (by omega)⟩

end Section1FrontBRectMatmul


end RectAvoidAndHyperbolicGrowth.Proofs
