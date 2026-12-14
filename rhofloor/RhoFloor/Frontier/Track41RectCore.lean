module

public import RhoFloor.Frontier.Track20
public import RhoFloor.Frontier.Track31
public import RhoFloor.Frontier.Track37Rect

/-!
# Track 41 — Part I (`Front A / Open Problem #6`):
# Universal Affine `GL_m` & Full-Row-Rank Hitting (`codim < b`),
# Codim-2 `(P⁻¹, P)` Surjectivity on `GL_m(K)` (`m ≥ 3`),
# Universal Rectangular Codim-`(b - m + 3)` Surjectivity (`4 ≤ m < b`, Every Field `K`),
# & Complete Exact Classification `minAvoidCodim(4, b, K) = b` (`b ≥ 5`, Closing `(4, 5) = 5`)

100% lightweight, zero-shard Lean 4 formalization importing ONLY `RhoFloor.Frontier.Track20`,
`RhoFloor.Frontier.Track31`, and `RhoFloor.Frontier.Track37Rect`.
Re-exported by `RhoFloor.Frontier.Track41` under `namespace RhoFloor.Frontier.Track41`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.Frontier.Track41

open scoped BigOperators Matrix
open Module Submodule
open RhoFloor.Frontier.Track20
open RhoFloor.Frontier.Track31
open RhoFloor.Frontier.Track37

section Section1FrontARectMatmul

/-! ### 1.1 Matrix Dot-Product, Linear-Algebra, Basis-Extension, & Row-Reduction Primitives -/

lemma matDot_zero_left {K : Type*} [Field K] {m b : ℕ} (B : Matrix (Fin m) (Fin b) K) :
    matDot (0 : Matrix (Fin m) (Fin b) K) B = 0 := by
  simp [matDot]

lemma matDot_single_right {K : Type*} [Field K] {m b : ℕ}
    (A : Matrix (Fin m) (Fin b) K) (r : Fin m) (s : Fin b) (v : K) :
    matDot A (Matrix.single r s v) = A r s * v := by
  unfold matDot; rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single s]
    · simp [Matrix.single]
    · intro j _ hjs; simp [Matrix.single, hjs.symm]
    · intro hm; exact absurd (Finset.mem_univ s) hm
  · intro i _ hir; exact Finset.sum_eq_zero fun _ _ => by simp [Matrix.single, hir.symm]
  · intro hm; exact absurd (Finset.mem_univ r) hm

lemma matDot_mul_right {K : Type*} [Field K] {m k n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (X : Matrix (Fin m) (Fin k) K) (P : Matrix (Fin k) (Fin n) K) :
    matDot A (X * P) = matDot (A * Pᵀ) X := by
  simp only [matDot, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma matDot_mul_left {K : Type*} [Field K] {m k n : ℕ}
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

lemma matDot_transpose {K : Type*} [Field K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin n) (Fin m) K) :
    matDot A Bᵀ = matDot Aᵀ B := by
  simp only [matDot, Matrix.transpose_apply]; rw [Finset.sum_comm]

lemma matDot_add_left {K : Type*} [Field K] {m b : ℕ}
    (A₁ A₂ B : Matrix (Fin m) (Fin b) K) :
    matDot (A₁ + A₂) B = matDot A₁ B + matDot A₂ B := by
  rw [matDot_comm, matDot_add_right, matDot_comm, matDot_comm B]

lemma matDot_smul_left {K : Type*} [Field K] {m b : ℕ}
    (c : K) (A B : Matrix (Fin m) (Fin b) K) :
    matDot (c • A) B = c * matDot A B := by
  rw [matDot_comm, matDot_smul_right, matDot_comm]

lemma matDot_sum_left {K : Type*} [Field K] {m b : ℕ} {ι : Type*} (s : Finset ι)
    (A : ι → Matrix (Fin m) (Fin b) K) (B : Matrix (Fin m) (Fin b) K) :
    matDot (∑ i ∈ s, A i) B = ∑ i ∈ s, matDot (A i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [matDot_zero_left]
  | insert a t ha ih => rw [Finset.sum_insert ha, matDot_add_left, ih, Finset.sum_insert ha]

private lemma matDot_outer_right {K : Type*} [Field K] {m b : ℕ}
    (A : Matrix (Fin m) (Fin b) K) (u : Fin m → K) (v : Fin b → K) :
    matDot A (Matrix.of fun i j => u i * v j) = dotProduct u (A *ᵥ v) := by
  simp only [matDot, Matrix.of_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma matDot_outer_left {K : Type*} [Field K] {m b : ℕ}
    (u : Fin m → K) (v : Fin b → K) (X : Matrix (Fin m) (Fin b) K) :
    matDot (Matrix.of fun i j => u i * v j) X = dotProduct u (X *ᵥ v) := by
  rw [matDot_comm, matDot_outer_right]

private lemma matDot_eq_trace_transpose_mul {K : Type*} [Field K] {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) K) :
    matDot A B = (Aᵀ * B).trace := by
  simp only [matDot, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

def evalMatRight {K : Type*} [Field K] {m b : ℕ} (n : Fin b → K) :
    Matrix (Fin m) (Fin b) K →ₗ[K] (Fin m → K) where
  toFun M := M *ᵥ n
  map_add' _ _ := Matrix.add_mulVec _ _ _
  map_smul' _ _ := Matrix.smul_mulVec _ _ _

def evalOnTuple {K : Type*} [Field K] {m b d : ℕ} (n : Fin d → (Fin b → K)) :
    Matrix (Fin m) (Fin b) K →ₗ[K] (Fin d → Fin m → K) where
  toFun M i := M *ᵥ n i
  map_add' _ _ := funext fun _ => Matrix.add_mulVec _ _ _
  map_smul' _ _ := funext fun _ => Matrix.smul_mulVec _ _ _

def dotLin {K : Type*} [Field K] {k b : ℕ} (v : Fin k → (Fin b → K)) :
    (Fin b → K) →ₗ[K] (Fin k → K) where
  toFun x i := dotProduct (v i) x
  map_add' _ _ := funext fun _ => dotProduct_add _ _ _
  map_smul' _ _ := funext fun _ => by simp [dotProduct_smul]

lemma dotLin_ker_finrank_ge {K : Type*} [Field K] {k b : ℕ} (v : Fin k → (Fin b → K)) :
    b - k ≤ finrank K (LinearMap.ker (dotLin v)) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (dotLin v)
  have hrg : finrank K (LinearMap.range (dotLin v)) ≤ k :=
    (Submodule.finrank_le _).trans (by simp)
  have hdom : finrank K (Fin b → K) = b := by simp
  omega

lemma li_singleton {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {v : V}
    (hv : v ≠ 0) : LinearIndependent K ![v] := by
  rw [Fintype.linearIndependent_iff]; intro g hg i
  fin_cases i; simp only [Fin.sum_univ_one, Matrix.cons_val_zero] at hg
  exact (smul_eq_zero.mp hg).resolve_right hv

lemma li_two_of_not_smul {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {u v : V} (hu : u ≠ 0) (hnot : ∀ c : K, v ≠ c • u) : LinearIndependent K ![u, v] := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  have hg1 : g 1 = 0 := by
    by_contra h1
    have h := congrArg ((g 1)⁻¹ • ·) (eq_neg_of_add_eq_zero_right hg)
    rw [smul_smul, inv_mul_cancel₀ h1, one_smul, smul_neg, smul_smul] at h
    exact hnot (-(g 1)⁻¹ * g 0) (by simpa [neg_mul] using h)
  rw [hg1, zero_smul, add_zero] at hg
  have hg0 : g 0 = 0 := (smul_eq_zero.mp hg).resolve_right hu
  intro i; fin_cases i <;> assumption

lemma li_snoc_of_not_mem_span {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {k : ℕ} {f : Fin k → V} (hf : LinearIndependent K f) {v : V}
    (hv : v ∉ Submodule.span K (Set.range f)) : LinearIndependent K (Fin.snoc f v) := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  rw [Fin.sum_univ_castSucc] at hg
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at hg
  have hlast : g (Fin.last k) = 0 := by
    by_contra hne; apply hv
    have h := congrArg ((g (Fin.last k))⁻¹ • ·) (eq_neg_of_add_eq_zero_right hg)
    rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at h; rw [h]
    exact Submodule.smul_mem _ _ (Submodule.neg_mem _
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)))
  rw [hlast, zero_smul, add_zero] at hg
  have hinit := Fintype.linearIndependent_iff.mp hf (fun i => g i.castSucc) hg
  intro i; refine Fin.lastCases hlast (fun j => hinit j) i

lemma dot_surj_of_li {K : Type*} [Field K] {k b : ℕ}
    (v : Fin k → (Fin b → K)) (hli : LinearIndependent K v) (c : Fin k → K) :
    ∃ x : Fin b → K, ∀ i : Fin k, dotProduct (v i) x = c i := by
  classical
  have hsurj : Function.Surjective (dotLin v) := by
    by_contra hns
    have hne : LinearMap.range (dotLin v) ≠ ⊤ := fun h => hns (LinearMap.range_eq_top.mp h)
    have hpos : 0 < finrank K ((Fin k → K) ⧸ LinearMap.range (dotLin v)) := by
      have h := Submodule.finrank_quotient_add_finrank (LinearMap.range (dotLin v))
      by_contra h0; push Not at h0
      have h0' : finrank K ((Fin k → K) ⧸ LinearMap.range (dotLin v)) = 0 := by omega
      rw [h0', zero_add] at h; exact hne (Submodule.eq_top_of_finrank_eq h)
    let Bq := Module.finBasis K ((Fin k → K) ⧸ LinearMap.range (dotLin v))
    let ψ : (Fin k → K) →ₗ[K] K := (Bq.coord ⟨0, hpos⟩).comp (LinearMap.range (dotLin v)).mkQ
    let g : Fin k → K := fun i => ψ (Pi.single i 1)
    have hψ : ∀ y : Fin k → K, ψ y = ∑ i : Fin k, g i * y i := fun y => by
      have hy : y = ∑ i : Fin k, y i • Pi.single i (1 : K) := by
        funext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hy]
      simp only [map_sum, map_smul, smul_eq_mul, g]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hg_ne : g ≠ 0 := fun hg0 => by
      obtain ⟨y, hy⟩ := Submodule.mkQ_surjective (LinearMap.range (dotLin v)) (Bq ⟨0, hpos⟩)
      have h1 : ψ y = 1 := by change Bq.coord ⟨0, hpos⟩ ((LinearMap.range (dotLin v)).mkQ y) = 1; rw [hy]; simp
      rw [hψ, hg0] at h1; simp at h1
    have hcomb : ∑ i : Fin k, g i • v i = 0 := funext fun j => by
      have h0 : ψ (dotLin v (Pi.single j 1)) = 0 := by
        change Bq.coord ⟨0, hpos⟩ ((LinearMap.range (dotLin v)).mkQ (dotLin v (Pi.single j 1))) = 0
        have : (LinearMap.range (dotLin v)).mkQ (dotLin v (Pi.single j 1)) = 0 := by
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact ⟨Pi.single j 1, rfl⟩
        rw [this, map_zero]
      rw [hψ] at h0
      simpa [dotLin, dotProduct, Pi.single_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h0
    exact hg_ne (funext (Fintype.linearIndependent_iff.mp hli g hcomb))
  obtain ⟨x, hx⟩ := hsurj c
  exact ⟨x, fun i => congrFun hx i⟩

lemma exists_unit_first_rows {K : Type*} [Field K] {d b : ℕ} (hdb : d ≤ b)
    (n : Fin d → (Fin b → K)) (hn : LinearIndependent K n) :
    ∃ Q : Units (Matrix (Fin b) (Fin b) K), ∀ i : Fin d, Q.1 ⟨i.1, by omega⟩ = n i := by
  classical
  have hstep : ∀ (t : ℕ) (ht : t ≤ b),
      (f : Fin t → (Fin b → K)) → LinearIndependent K f →
      ∃ full : Fin b → (Fin b → K), LinearIndependent K full ∧
        ∀ i : Fin t, full ⟨i.1, by omega⟩ = f i := by
    intro t
    have : ∀ r : ℕ, ∀ (t : ℕ), r = b - t → (ht : t ≤ b) →
        (f : Fin t → (Fin b → K)) → LinearIndependent K f →
        ∃ full : Fin b → (Fin b → K), LinearIndependent K full ∧
          ∀ i : Fin t, full ⟨i.1, by omega⟩ = f i := by
      intro r
      induction r with
      | zero =>
        intro t hr ht f hf
        have htb : t = b := by omega
        subst htb
        exact ⟨f, hf, fun _ => rfl⟩
      | succ r ih =>
        intro t hr ht f hf
        have hlt : t < b := by omega
        have hsp_lt : finrank K (Submodule.span K (Set.range f)) < b := by
          rw [finrank_span_eq_card hf, Fintype.card_fin]; exact hlt
        have ⟨v, hv⟩ : ∃ v : Fin b → K, v ∉ Submodule.span K (Set.range f) := by
          by_contra hall; push Not at hall
          have htop : Submodule.span K (Set.range f) = ⊤ := Submodule.eq_top_iff'.mpr hall
          rw [htop, finrank_top, Module.finrank_fin_fun] at hsp_lt; omega
        obtain ⟨full, hfull_li, hfull_eq⟩ := ih (t + 1) (by omega) (by omega)
          (Fin.snoc f v) (li_snoc_of_not_mem_span hf hv)
        refine ⟨full, hfull_li, fun i => ?_⟩
        have hi := hfull_eq i.castSucc
        simpa [Fin.snoc_castSucc] using hi
    intro ht f hf; exact this (b - t) t rfl ht f hf
  obtain ⟨full, hfull_li, hfull_eq⟩ := hstep d hdb n hn
  let M : Matrix (Fin b) (Fin b) K := Matrix.of full
  have hdet : M.det ≠ 0 := by
    rw [← Matrix.det_transpose]
    intro h0
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hsum : ∑ i : Fin b, v i • full i = 0 := funext fun j => by
      simpa [M, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using congrFun hv0 j
    exact hv_ne (funext (Fintype.linearIndependent_iff.mp hfull_li v hsum))
  exact ⟨((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet)).unit,
    fun i => by change full ⟨i.1, by omega⟩ = n i; exact hfull_eq i⟩

lemma exists_unit_row0 {K : Type*} [Field K] {m : ℕ} (hm : 0 < m)
    (u : Fin m → K) (hu : u ≠ 0) :
    ∃ P : Units (Matrix (Fin m) (Fin m) K), P.1 ⟨0, hm⟩ = u := by
  obtain ⟨P, hP⟩ := exists_unit_first_rows (d := 1) (b := m) hm ![u] (li_singleton hu)
  exact ⟨P, hP 0⟩

lemma exists_unit_mapping_li {K : Type*} [Field K] {k m : ℕ} (hkm : k ≤ m)
    (u v : Fin k → (Fin m → K)) (hu : LinearIndependent K u) (hv : LinearIndependent K v) :
    ∃ P : Units (Matrix (Fin m) (Fin m) K), ∀ i : Fin k, P.1 *ᵥ u i = v i := by
  obtain ⟨Qu, hQu⟩ := exists_unit_first_rows hkm u hu
  obtain ⟨Qv, hQv⟩ := exists_unit_first_rows hkm v hv
  let Pu : Units (Matrix (Fin m) (Fin m) K) :=
    ((Matrix.isUnit_iff_isUnit_det Qu.1ᵀ).mpr (by rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det Qu.1).mp Qu.isUnit)).unit
  let Pv : Units (Matrix (Fin m) (Fin m) K) :=
    ((Matrix.isUnit_iff_isUnit_det Qv.1ᵀ).mpr (by rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det Qv.1).mp Qv.isUnit)).unit
  refine ⟨Pv * Pu⁻¹, fun i => ?_⟩
  have hcol : ∀ (Q : Units (Matrix (Fin m) (Fin m) K)) (w : Fin k → (Fin m → K)),
      (∀ r : Fin k, Q.1 ⟨r.1, by omega⟩ = w r) →
      Q.1ᵀ *ᵥ Pi.single ⟨i.1, by omega⟩ (1 : K) = w i := fun Q w hQ => by
    funext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [Finset.sum_eq_single ⟨i.1, by omega⟩]
    · simp only [Pi.single_eq_same, mul_one]; exact congrFun (hQ i) j
    · intro l _ hl; simp [Pi.single_eq_of_ne hl]
    · intro hm'; exact absurd (Finset.mem_univ _) hm'
  have h1 : Pu.1 *ᵥ Pi.single ⟨i.1, by omega⟩ (1 : K) = u i := hcol Qu u hQu
  have h2 : Pv.1 *ᵥ Pi.single ⟨i.1, by omega⟩ (1 : K) = v i := hcol Qv v hQv
  have h3 : (Pu⁻¹).1 *ᵥ u i = Pi.single ⟨i.1, by omega⟩ (1 : K) := by
    rw [← h1, Matrix.mulVec_mulVec]
    have hinv : (Pu⁻¹).1 * Pu.1 = 1 := Pu.inv_mul
    rw [hinv, Matrix.one_mulVec]
  change (Pv.1 * (Pu⁻¹).1) *ᵥ u i = v i
  rw [← Matrix.mulVec_mulVec, h3, h2]

lemma exists_row_reduction_split {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {k : ℕ} (f : Fin k → W) :
    ∃ (E : Units (Matrix (Fin k) (Fin k) K)) (r : ℕ) (_hr : r ≤ k),
      LinearIndependent K (fun i : Fin r => ∑ s : Fin k, E.1 ⟨i.1, by omega⟩ s • f s) ∧
      ∀ j : Fin k, r ≤ j.1 → ∑ s : Fin k, E.1 j s • f s = 0 := by
  classical
  let S : Submodule K W := Submodule.span K (Set.range f)
  let r : ℕ := finrank K S
  let φ : (Fin k → K) →ₗ[K] S :=
    { toFun := fun g => ⟨∑ s : Fin k, g s • f s,
        S.sum_mem fun s _ => S.smul_mem _ (Submodule.subset_span ⟨s, rfl⟩)⟩
      map_add' := fun g₁ g₂ => Subtype.ext (by simp [add_smul, Finset.sum_add_distrib])
      map_smul' := fun c g => Subtype.ext (by simp [Finset.smul_sum, mul_smul]) }
  have hφ_surj : Function.Surjective φ := fun ⟨w, hw⟩ => by
    rw [Submodule.mem_span_range_iff_exists_fun] at hw
    obtain ⟨g, rfl⟩ := hw; exact ⟨g, rfl⟩
  have : Module.Finite K S := Module.Finite.of_surjective φ hφ_surj
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Module.finrank_fin_fun] at hrn
  have hr_le : r ≤ k := by dsimp only [r]; omega
  let BS := Module.finBasis K S
  let BK := Module.finBasis K (LinearMap.ker φ)
  choose pre hpre using fun i : Fin r => hφ_surj (BS i)
  have hkr : finrank K (LinearMap.ker φ) = k - r := by dsimp only [r]; omega
  let eK : Fin (k - r) ≃ Fin (finrank K (LinearMap.ker φ)) := finCongr hkr.symm
  let rows : Fin k → (Fin k → K) := fun j =>
    if hj : j.1 < r then pre ⟨j.1, hj⟩ else (BK (eK ⟨j.1 - r, by omega⟩)).1
  have hrows_li : LinearIndependent K rows := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hφ0 : φ (∑ j : Fin k, g j • rows j) = 0 := by rw [hg, map_zero]
    rw [map_sum] at hφ0
    have hker0 : ∀ j : Fin k, ¬ j.1 < r → φ (rows j) = 0 := fun j hj => by
      simp only [rows, hj, ↓reduceDIte]; exact (BK (eK ⟨j.1 - r, by omega⟩)).2
    have hsumBS : ∑ i : Fin r, g ⟨i.1, by omega⟩ • BS i = 0 := by
      rw [← hφ0]
      symm
      calc ∑ j : Fin k, φ (g j • rows j)
          = ∑ j : Fin k, if hj : j.1 < r then g j • BS ⟨j.1, hj⟩ else 0 :=
            Finset.sum_congr rfl fun j _ => by
              rw [map_smul]; split_ifs with hj
              · simp only [rows, hj, ↓reduceDIte, hpre]
              · rw [hker0 j hj, smul_zero]
        _ = ∑ i : Fin r, g ⟨i.1, by omega⟩ • BS i := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin k => j.1 < r)]
            have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin k => ¬ j.1 < r),
                (if hj : j.1 < r then g j • BS ⟨j.1, hj⟩ else 0) = 0 :=
              Finset.sum_eq_zero fun j hj => by simp [(Finset.mem_filter.mp hj).2]
            rw [h2, add_zero]
            symm
            refine Finset.sum_nbij (fun i : Fin r => (⟨i.1, by omega⟩ : Fin k))
              (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
              (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun j hj => ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              (fun i _ => by simp [i.isLt])
    have hg_top : ∀ i : Fin r, g ⟨i.1, by omega⟩ = 0 :=
      Fintype.linearIndependent_iff.mp BS.linearIndependent _ hsumBS
    have hsumBK : ∑ i : Fin (k - r), g ⟨r + i.1, by omega⟩ • BK (eK i) = 0 := by
      apply Subtype.ext; rw [Submodule.coe_sum, ZeroMemClass.coe_zero, ← hg]
      symm
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin k => j.1 < r)]
      have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < r), g j • rows j = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have hlt : j.1 < r := (Finset.mem_filter.mp hj).2
          rw [hg_top ⟨j.1, hlt⟩, zero_smul]
      rw [h1, zero_add]
      symm
      refine Finset.sum_nbij (fun i : Fin (k - r) => (⟨r + i.1, by omega⟩ : Fin k))
        (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
        (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun j hj => by
          have hge : ¬ j.1 < r := (Finset.mem_filter.mp hj).2
          exact ⟨⟨j.1 - r, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
        (fun i _ => by
          have hnot : ¬ r + i.1 < r := by omega
          have hsub : r + i.1 - r = i.1 := by omega
          simp only [rows, hnot, ↓reduceDIte, hsub, Fin.eta]; rfl)
    have hg_bot : ∀ i : Fin (k - r), g ⟨r + i.1, by omega⟩ = 0 := fun i => by
      have hliK : LinearIndependent K (fun t : Fin (k - r) => BK (eK t)) :=
        BK.linearIndependent.comp eK eK.injective
      exact Fintype.linearIndependent_iff.mp hliK _ hsumBK i
    intro j
    by_cases hj : j.1 < r
    · exact hg_top ⟨j.1, hj⟩
    · have hjeq : j = ⟨r + (j.1 - r), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hjeq]; exact hg_bot ⟨j.1 - r, by omega⟩
  let Emat : Matrix (Fin k) (Fin k) K := Matrix.of rows
  have hEdet : Emat.det ≠ 0 := by
    rw [← Matrix.det_transpose]; intro h0
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hsum : ∑ i : Fin k, v i • rows i = 0 := funext fun j => by
      simpa [Emat, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using congrFun hv0 j
    exact hv_ne (funext (Fintype.linearIndependent_iff.mp hrows_li v hsum))
  let Eunit : Units (Matrix (Fin k) (Fin k) K) :=
    ((Matrix.isUnit_iff_isUnit_det Emat).mpr (isUnit_iff_ne_zero.mpr hEdet)).unit
  refine ⟨Eunit, r, hr_le, ?_, ?_⟩
  · have heq : (fun i : Fin r => ∑ s : Fin k, Eunit.1 ⟨i.1, by omega⟩ s • f s) = fun i : Fin r => (BS i).1 := by
      funext i
      have h1 : Eunit.1 ⟨i.1, by omega⟩ = pre i := by change rows ⟨i.1, by omega⟩ = pre i; simp [rows, i.isLt]
      rw [h1]; exact congrArg Subtype.val (hpre i)
    rw [heq]
    exact (Submodule.subtype S).linearIndependent_iff_of_injOn (Subtype.val_injective.injOn) |>.mpr BS.linearIndependent
  · intro j hj
    have h1 : Eunit.1 j = (BK (eK ⟨j.1 - r, by omega⟩)).1 := by
      change rows j = _; simp [rows, show ¬ j.1 < r by omega]
    rw [h1]; exact congrArg Subtype.val (BK (eK ⟨j.1 - r, by omega⟩)).2

lemma li_of_unit_row_transform {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {k : ℕ} (E : Units (Matrix (Fin k) (Fin k) K)) (f : Fin k → W) (hf : LinearIndependent K f) :
    LinearIndependent K (fun i : Fin k => ∑ s : Fin k, E.1 i s • f s) := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hsum : ∑ s : Fin k, (∑ i : Fin k, g i * E.1 i s) • f s = 0 := by
    rw [← hg]; simp_rw [Finset.smul_sum, Finset.sum_smul, smul_smul]; exact Finset.sum_comm
  have hcoeff := Fintype.linearIndependent_iff.mp hf _ hsum
  intro r
  calc g r = ∑ i : Fin k, g i * (E.1 * (E⁻¹).1) i r := by
        rw [show E.1 * (E⁻¹).1 = 1 from E.mul_inv]
        rw [Finset.sum_eq_single r]
        · simp
        · intro i _ hir; simp [hir]
        · intro hm; exact absurd (Finset.mem_univ r) hm
    _ = ∑ s : Fin k, (∑ i : Fin k, g i * E.1 i s) * (E⁻¹).1 s r := by
        simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = 0 := Finset.sum_eq_zero fun s _ => by rw [hcoeff s, zero_mul]

lemma eq_of_unit_row_transform_eq {K : Type*} [Field K] {k : ℕ}
    (E : Units (Matrix (Fin k) (Fin k) K)) (a b : Fin k → K)
    (h : ∀ i : Fin k, ∑ s : Fin k, E.1 i s * a s = ∑ s : Fin k, E.1 i s * b s) :
    ∀ s : Fin k, a s = b s := fun s => by
  have hvec : E.1 *ᵥ a = E.1 *ᵥ b := funext fun i => h i
  have h2 := congrArg ((E⁻¹).1 *ᵥ ·) hvec
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, show (E⁻¹).1 * E.1 = 1 from E.inv_mul,
    Matrix.one_mulVec, Matrix.one_mulVec] at h2
  exact congrFun h2 s

lemma not_mem_two_proper_subspaces {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (A B : Submodule K V) (hA : A ≠ ⊤) (hB : B ≠ ⊤) : ∃ v : V, v ∉ A ∧ v ∉ B := by
  by_contra hall; push Not at hall
  have ⟨a, ha⟩ : ∃ a : V, a ∉ A := by
    by_contra h; push Not at h; exact hA (Submodule.eq_top_iff'.mpr h)
  have ⟨b, hb⟩ : ∃ b : V, b ∉ B := by
    by_contra h; push Not at h; exact hB (Submodule.eq_top_iff'.mpr h)
  have haB : a ∈ B := hall a ha
  have hbA : b ∈ A := by by_contra hb'; exact hb (hall b hb')
  by_cases hsum : a + b ∈ A
  · exact ha (by simpa [add_sub_cancel_right] using A.sub_mem hsum hbA)
  · have hsumB : a + b ∈ B := hall (a + b) hsum
    exact hb (by simpa [add_sub_cancel_left] using B.sub_mem hsumB haB)

/-! ### 1.2 Universal Affine `GL_m` Hitting (`codim < m`) & Characteristic-Free Affine Flanders (`codim < b`) -/

/-- The `H_bad` dimension bound: for any subspace `B ≤ K^{m × n}`, the span of all left vectors
`h ∈ K^m` appearing in nonzero rank-1 matrices `h wᵀ ∈ B` has dimension `≤ finrank K B`. -/
private lemma col_rank1_span_finrank_le {K : Type*} [Field K] {m n : ℕ}
    (B : Submodule K (Matrix (Fin m) (Fin n) K)) :
    finrank K (Submodule.span K { h : Fin m → K | ∃ w : Fin n → K, w ≠ 0 ∧
      Matrix.of (fun i j => h i * w j) ∈ B }) ≤ finrank K B := by
  classical
  let trEquiv : Matrix (Fin m) (Fin n) K ≃ₗ[K] Matrix (Fin n) (Fin m) K :=
    { toFun := Matrix.transpose, invFun := Matrix.transpose,
      left_inv := Matrix.transpose_transpose, right_inv := Matrix.transpose_transpose,
      map_add' := fun _ _ => Matrix.transpose_add _ _,
      map_smul' := fun _ _ => Matrix.transpose_smul _ _ }
  let BT : Submodule K (Matrix (Fin n) (Fin m) K) := B.map trEquiv.toLinearMap
  have hBT_dim : finrank K BT = finrank K B :=
    LinearEquiv.finrank_eq (trEquiv.submoduleMap B).symm
  obtain ⟨H, hH_dim, hH_hit⟩ := Track20.row_filtration_hitting_subspace BT
  have hle : Submodule.span K { h : Fin m → K | ∃ w : Fin n → K, w ≠ 0 ∧
      Matrix.of (fun i j => h i * w j) ∈ B } ≤ H := by
    rw [Submodule.span_le]
    intro h ⟨w, hw_ne, hmem⟩
    by_cases hh0 : h = 0
    · rw [hh0]; exact H.zero_mem
    · let M : Matrix (Fin n) (Fin m) K := (Matrix.of fun i j => h i * w j)ᵀ
      have hM_mem : M ∈ BT := Submodule.mem_map.mpr ⟨_, hmem, rfl⟩
      have hM_ne : M ≠ 0 := fun h0 => by
        have ⟨i0, hi0⟩ : ∃ i0, h i0 ≠ 0 := by by_contra ha; push Not at ha; exact hh0 (funext ha)
        have ⟨j0, hj0⟩ : ∃ j0, w j0 ≠ 0 := by by_contra ha; push Not at ha; exact hw_ne (funext ha)
        have hEntry := congrFun (congrFun h0 j0) i0
        simp only [M, Matrix.transpose_apply, Matrix.of_apply, Matrix.zero_apply] at hEntry
        exact mul_ne_zero hi0 hj0 hEntry
      obtain ⟨j0, hj0_ne, hj0_H⟩ := hH_hit M hM_mem hM_ne
      have hrow : M j0 = w j0 • h := funext fun i => by
        simp [M, mul_comm]
      have hwj : w j0 ≠ 0 := fun h0 => hj0_ne (by rw [hrow, h0, zero_smul])
      have hEq : h = (w j0)⁻¹ • M j0 := by rw [hrow, smul_smul, inv_mul_cancel₀ hwj, one_smul]
      rw [hEq]; exact H.smul_mem _ hj0_H
  exact (Submodule.finrank_mono hle).trans (hH_dim.trans hBT_dim.le)

/-- **`[ADVANCE A.1 — EXACT UNIVERSAL AFFINE GL_m HITTING THEOREM (`codim < m`, EVERY FIELD `K`)]`:**
Over **EVERY** field `K` (finite or infinite, arbitrary characteristic, including `𝔽₂` and `𝔽₄`),
for **EVERY** `m ≥ 1` and **EVERY** `k < m`, EVERY codimension-`k` affine sheet in `M_m(K)`
contains an invertible matrix `P ∈ GL_m(K)`! (Sharp: matches the zero-row witness at codim `m`.) -/
theorem glm_hits_codim_lt_m {K : Type*} [Field K] :
    ∀ (m : ℕ) {k : ℕ}, k < m →
      ∀ (A : Fin k → Matrix (Fin m) (Fin m) K), LinearIndependent K A → ∀ (c : Fin k → K),
      ∃ P : Units (Matrix (Fin m) (Fin m) K), ∀ r : Fin k, matDot (A r) P.1 = c r := by
  intro m
  induction m with
  | zero => intro k hk; omega
  | succ m' ih =>
    intro k hk A hli c
    by_cases hk0 : k = 0
    · subst hk0; exact ⟨1, fun r => Fin.elim0 r⟩
    · classical
      -- Pick `n ∈ K^{m'+1}` with `A 0 *ᵥ n ≠ 0` (exists since `A 0 ≠ 0`)!
      have hA0 : A ⟨0, by omega⟩ ≠ 0 := fun h0 =>
        one_ne_zero (Fintype.linearIndependent_iff.mp hli (Pi.single ⟨0, by omega⟩ 1) (by
          rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · simp [h0]
          · intro i _ hi; simp [hi]
          · intro hm; exact absurd (Finset.mem_univ _) hm) ⟨0, by omega⟩)
      have ⟨n, hn_ne0⟩ : ∃ n : Fin (m' + 1) → K, A ⟨0, by omega⟩ *ᵥ n ≠ 0 := by
        by_contra hall; push Not at hall; apply hA0; ext i j
        have := congrFun (hall (Pi.single j 1)) i; simpa [Matrix.mulVec_single] using this
      have hn_ne : n ≠ 0 := fun h0 => hn_ne0 (by simp [h0])
      -- Row-reduce `A` on `evalMatRight n`: first `t` evaluations LI (`1 ≤ t ≤ k`), rest `0`!
      obtain ⟨E, t, ht_le, hEt_li, hEt_zero⟩ := exists_row_reduction_split (K := K) (fun r : Fin k => A r *ᵥ n)
      have ht_pos : 1 ≤ t := by
        by_contra ht0; push Not at ht0
        have ht0' : t = 0 := by omega
        have hall0 : ∀ r : Fin k, ∑ s : Fin k, E.1 r s • (A s *ᵥ n) = 0 :=
          fun r => hEt_zero r (by omega)
        have hA0n : A ⟨0, by omega⟩ *ᵥ n = 0 := by
          have hvec : ∀ i : Fin (m' + 1), (A ⟨0, by omega⟩ *ᵥ n) i = 0 := fun i => by
            have := eq_of_unit_row_transform_eq E (fun s => (A s *ᵥ n) i) (fun _ => 0) (fun r => by
              have hr := congrFun (hall0 r) i
              simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hr) ⟨0, by omega⟩
            exact this
          exact funext hvec
        exact hn_ne0 hA0n
      let A' : Fin k → Matrix (Fin (m' + 1)) (Fin (m' + 1)) K := fun r => ∑ s : Fin k, E.1 r s • A s
      let c' : Fin k → K := fun r => ∑ s : Fin k, E.1 r s * c s
      have hA'_li : LinearIndependent K A' := li_of_unit_row_transform E A hli
      have hA'n : ∀ r : Fin k, A' r *ᵥ n = ∑ s : Fin k, E.1 r s • (A s *ᵥ n) := fun r => by
        simp only [A', Matrix.sum_mulVec, Matrix.smul_mulVec]
      -- Complete `n` to row 0 of `Q ∈ GL_{m'+1}(K)`, set `B r = A' r * Qᵀ`!
      obtain ⟨Q, hQ0⟩ := exists_unit_row0 (by omega : 0 < m' + 1) n hn_ne
      let B : Fin k → Matrix (Fin (m' + 1)) (Fin (m' + 1)) K := fun r => A' r * Q.1ᵀ
      have hB_li : LinearIndependent K B := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        apply Fintype.linearIndependent_iff.mp hA'_li g
        have hmul : (∑ r : Fin k, g r • A' r) * Q.1ᵀ = 0 := by
          rw [Matrix.sum_mul]; simpa [B, Matrix.smul_mul] using hg
        have hmul2 := congrArg (· * (Q⁻¹).1ᵀ) hmul
        rw [Matrix.mul_assoc, ← Matrix.transpose_mul, show (Q⁻¹).1 * Q.1 = 1 from Q.inv_mul,
          Matrix.transpose_one, Matrix.mul_one, Matrix.zero_mul] at hmul2
        exact hmul2
      have hB_col0 : ∀ (r : Fin k) (i : Fin (m' + 1)), B r i 0 = (A' r *ᵥ n) i := fun r i => by
        simp only [B, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
        exact Finset.sum_congr rfl fun l _ => by
          have := congrFun hQ0 l; change A' r i l * Q.1 ⟨0, by omega⟩ l = A' r i l * n l; rw [this]
      -- Subspace `Bbot = span { B r | t ≤ r }` of dim `k - t`, and its `H_bad` of dim `≤ k - t`!
      let Bbot : Submodule K (Matrix (Fin (m' + 1)) (Fin (m' + 1)) K) :=
        Submodule.span K (Set.range fun j : Fin (k - t) => B ⟨t + j.1, by omega⟩)
      have hBbot_dim : finrank K Bbot = k - t := by
        have hli_bot : LinearIndependent K (fun j : Fin (k - t) => B ⟨t + j.1, by omega⟩) :=
          hB_li.comp (fun j : Fin (k - t) => ⟨t + j.1, by omega⟩)
            (fun a b hab => Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega))
        rw [finrank_span_eq_card hli_bot, Fintype.card_fin]
      let Hbad : Submodule K (Fin (m' + 1) → K) :=
        Submodule.span K { h : Fin (m' + 1) → K | ∃ w : Fin (m' + 1) → K, w ≠ 0 ∧
          Matrix.of (fun i j => h i * w j) ∈ Bbot }
      have hHbad_dim : finrank K Hbad ≤ k - t := by
        calc finrank K Hbad ≤ finrank K Bbot := col_rank1_span_finrank_le Bbot
          _ = k - t := hBbot_dim
      let Utop : Submodule K (Fin (m' + 1) → K) :=
        Submodule.span K (Set.range fun i : Fin t => A' ⟨i.1, by omega⟩ *ᵥ n)
      have hUtop_dim : finrank K Utop = t := by
        have hli_top : LinearIndependent K (fun i : Fin t => A' ⟨i.1, by omega⟩ *ᵥ n) := by
          convert hEt_li using 1; funext i; exact hA'n ⟨i.1, by omega⟩
        rw [finrank_span_eq_card hli_top, Fintype.card_fin]
      let Uav : Submodule K (Fin (m' + 1) → K) := Utop ⊔ Hbad
      have hUavoid_lt : finrank K Uav < m' + 1 := by
        have hsup := Submodule.finrank_sup_add_finrank_inf_eq Utop Hbad
        dsimp only [Uav]; omega
      have ⟨h, hh_not⟩ : ∃ h : Fin (m' + 1) → K, h ∉ Uav := by
        by_contra hall; push Not at hall
        rw [Submodule.eq_top_iff'.mpr hall, finrank_top, Module.finrank_fin_fun] at hUavoid_lt; omega
      have hh_not_Utop : h ∉ Utop := fun hm => hh_not (Submodule.mem_sup_left hm)
      have hh_not_Hbad : h ∉ Hbad := fun hm => hh_not (Submodule.mem_sup_right hm)
      have hh_ne : h ≠ 0 := fun h0 => hh_not (h0 ▸ Submodule.zero_mem _)
      -- Basis of `Kh = ker(hᵀ)` (dim `m'`) as `Eh : Matrix (Fin (m' + 1)) (Fin m') K`!
      let Kh := LinearMap.ker (dotLin ![h])
      have hKh_dim : finrank K Kh = m' := by
        have hrn := LinearMap.finrank_range_add_finrank_ker (dotLin ![h])
        have hsurj : Function.Surjective (dotLin ![h]) := fun y => by
          obtain ⟨x, hx⟩ := dot_surj_of_li ![h] (li_singleton hh_ne) y; exact ⟨x, funext hx⟩
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun,
          Module.finrank_fin_fun] at hrn
        dsimp only [Kh]; omega
      let bKh := (Module.finBasis K Kh).reindex (finCongr hKh_dim)
      let Eh : Matrix (Fin (m' + 1)) (Fin m') K := Matrix.of fun i j => (bKh j).1 i
      let Bsub : Fin (k - t) → Matrix (Fin m') (Fin m') K := fun r =>
        Ehᵀ * Matrix.of (fun i j => B ⟨t + r.1, by omega⟩ i j.succ)
      have hBsub_li : LinearIndependent K Bsub := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        let M : Matrix (Fin (m' + 1)) (Fin (m' + 1)) K :=
          ∑ r : Fin (k - t), g r • B ⟨t + r.1, by omega⟩
        have hM_mem : M ∈ Bbot :=
          Bbot.sum_mem fun r _ => Bbot.smul_mem _ (Submodule.subset_span ⟨r, rfl⟩)
        have hM_col0 : ∀ i : Fin (m' + 1), M i 0 = 0 := fun i => by
          simp only [M, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
          exact Finset.sum_eq_zero fun r _ => by
            rw [hB_col0, hA'n, hEt_zero _ (by dsimp; omega), Pi.zero_apply, mul_zero]
        have hEhM : ∀ j : Fin (m' + 1), ∀ v ∈ Kh, dotProduct (fun i => M i j) v = 0 := fun j v hv => by
          by_cases hj0 : j = 0
          · subst hj0; simp [dotProduct, hM_col0]
          · obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj0
            have hv_eq : v = ∑ l : Fin m', bKh.repr ⟨v, hv⟩ l • (bKh l).1 := by
              have h1 := congrArg Subtype.val (bKh.sum_repr ⟨v, hv⟩)
              rw [Submodule.coe_sum] at h1; exact h1.symm
            rw [hv_eq, dotProduct_sum]
            refine Finset.sum_eq_zero fun l _ => ?_
            rw [dotProduct_smul, smul_eq_mul]
            have hEntry := congrFun (congrFun hg l) j'
            simp only [Bsub, Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply,
              Matrix.transpose_apply, Eh, Matrix.of_apply, smul_eq_mul, Matrix.zero_apply] at hEntry
            have hdot : dotProduct (fun i => M i j'.succ) (bKh l).1 = 0 := by
              rw [← hEntry]; simp only [M, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
                smul_eq_mul, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
            rw [hdot, mul_zero]
        -- Therefore every column of `M` is a scalar multiple of `h`!
        have hcol_span : ∀ j : Fin (m' + 1), (fun i => M i j) ∈ Submodule.span K ({h} : Set (Fin (m' + 1) → K)) := fun j => by
          by_contra hnot
          have hli2 : LinearIndependent K ![h, fun i => M i j] :=
            li_two_of_not_smul hh_ne fun c heq => hnot (Submodule.mem_span_singleton.mpr ⟨c, heq.symm⟩)
          obtain ⟨v, hv⟩ := dot_surj_of_li ![h, fun i => M i j] hli2 ![0, 1]
          have hvKh : v ∈ Kh := funext fun r => by
            fin_cases r; change dotProduct h v = 0; simpa using hv 0
          have h0 := hEhM j v hvKh
          have h1 : dotProduct (fun i => M i j) v = 1 := by simpa using hv 1
          exact one_ne_zero (h1.symm.trans h0)
        choose w hw using fun j : Fin (m' + 1) => Submodule.mem_span_singleton.mp (hcol_span j)
        have hM_eq : M = Matrix.of (fun i j => h i * w j) := Matrix.ext fun i j => by
          have hj := congrFun (hw j) i; simp only [Pi.smul_apply, smul_eq_mul] at hj
          rw [← hj]; simp [mul_comm]
        have hw0 : w = 0 := by
          by_contra hw_ne
          exact hh_not_Hbad (Submodule.subset_span ⟨w, hw_ne, hM_eq ▸ hM_mem⟩)
        have hM0 : M = 0 := by rw [hM_eq, hw0]; ext i j; simp
        have hli_bot : LinearIndependent K (fun r : Fin (k - t) => B ⟨t + r.1, by omega⟩) :=
          hB_li.comp (fun r : Fin (k - t) => ⟨t + r.1, by omega⟩)
            (fun a b hab => Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega))
        exact Fintype.linearIndependent_iff.mp hli_bot g hM0
      -- Apply induction hypothesis at `m'` for `k - t < m'`!
      obtain ⟨Y, hY⟩ := ih (k := k - t) (by omega) Bsub hBsub_li (fun r => c' ⟨t + r.1, by omega⟩)
      let Xbase : Matrix (Fin (m' + 1)) (Fin (m' + 1)) K := Matrix.of fun i j =>
        if hj : j = 0 then 0 else (Eh * Y.1) i (j.pred hj)
      have hdot_base_bot : ∀ r : Fin (k - t), matDot (B ⟨t + r.1, by omega⟩) Xbase = c' ⟨t + r.1, by omega⟩ := fun r => by
        rw [← hY r]
        simp only [Bsub, matDot, Matrix.mul_apply, Matrix.transpose_apply, Eh, Xbase, Matrix.of_apply]
        calc ∑ i : Fin (m' + 1), ∑ j : Fin (m' + 1), B ⟨t + r.1, by omega⟩ i j *
                (if hj : j = 0 then 0 else ∑ l : Fin m', (bKh l).1 i * Y.1 l (j.pred hj))
            = ∑ i : Fin (m' + 1), ∑ j' : Fin m', B ⟨t + r.1, by omega⟩ i j'.succ *
                ∑ l : Fin m', (bKh l).1 i * Y.1 l j' :=
              Finset.sum_congr rfl fun i _ => by
                rw [Fin.sum_univ_succ]; simp
          _ = ∑ l : Fin m', ∑ j' : Fin m',
                (∑ i : Fin (m' + 1), (bKh l).1 i * B ⟨t + r.1, by omega⟩ i j'.succ) * Y.1 l j' := by
              simp_rw [Finset.mul_sum, Finset.sum_mul]
              rw [Finset.sum_comm]
              conv_rhs => rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j' _ => ?_
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring
          _ = ∑ l : Fin m', ∑ j' : Fin m',
                (∑ i : Fin (m' + 1), (bKh l).1 i * B ⟨t + r.1, by omega⟩ i j'.succ) * Y.1 l j' := rfl
      -- Solve for column 0 `x₀` of `X` against the `t` LI vectors `A' i *ᵥ n` and `h`!
      have hli_top : LinearIndependent K (fun i : Fin t => A' ⟨i.1, by omega⟩ *ᵥ n) := by
        convert hEt_li using 1; funext i; exact hA'n ⟨i.1, by omega⟩
      have hli_x0 : LinearIndependent K (Fin.snoc (fun i : Fin t => A' ⟨i.1, by omega⟩ *ᵥ n) h) :=
        li_snoc_of_not_mem_span hli_top hh_not_Utop
      let rhs_x0 : Fin (t + 1) → K := Fin.snoc (fun i : Fin t =>
        c' ⟨i.1, by omega⟩ - matDot (B ⟨i.1, by omega⟩) Xbase) 1
      obtain ⟨x₀, hx₀⟩ := dot_surj_of_li _ hli_x0 rhs_x0
      let Xmat : Matrix (Fin (m' + 1)) (Fin (m' + 1)) K := Matrix.of fun i j =>
        if hj : j = 0 then x₀ i else (Eh * Y.1) i (j.pred hj)
      have hXdet : Xmat.det ≠ 0 := fun hd => by
        obtain ⟨g, hg_ne, hg0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
        have hcolsum : ∑ j : Fin (m' + 1), g j • (fun i => Xmat i j) = 0 := funext fun i => by
          simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
            using congrFun hg0 i
        have hdot_h : dotProduct h (∑ j : Fin (m' + 1), g j • (fun i => Xmat i j)) = 0 := by
          rw [hcolsum, dotProduct_zero]
        rw [dotProduct_sum, Fin.sum_univ_succ] at hdot_h
        have hterm_rest : ∑ j' : Fin m', dotProduct h (g j'.succ • fun i => Xmat i j'.succ) = 0 :=
          Finset.sum_eq_zero fun j' _ => by
            rw [dotProduct_smul, smul_eq_mul]
            have h0 : dotProduct h (fun i => (Eh * Y.1) i j') = 0 := by
              simp only [dotProduct, Matrix.mul_apply, Eh, Matrix.of_apply, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_eq_zero fun l _ => ?_
              have hbl : dotProduct h (bKh l).1 = 0 := congrFun (bKh l).2 0
              calc ∑ i : Fin (m' + 1), h i * ((bKh l).1 i * Y.1 l j')
                  = dotProduct h (bKh l).1 * Y.1 l j' := by
                    simp only [dotProduct, Finset.sum_mul]
                    exact Finset.sum_congr rfl fun _ _ => by ring
                _ = 0 := by rw [hbl, zero_mul]
            have hcol : (fun i => Xmat i j'.succ) = fun i => (Eh * Y.1) i j' :=
              funext fun i => by simp [Xmat]
            rw [hcol, h0, mul_zero]
        rw [hterm_rest, add_zero, dotProduct_smul, smul_eq_mul] at hdot_h
        have hx0h : dotProduct h (fun i => Xmat i 0) = 1 := by
          have hcol : (fun i => Xmat i 0) = x₀ := funext fun i => by simp [Xmat]
          rw [hcol]; simpa [rhs_x0, Fin.snoc_last] using hx₀ (Fin.last t)
        rw [hx0h, mul_one] at hdot_h
        -- Now `g 0 = 0`, so `Eh * (Y * g_rest) = 0` ⇒ `Y * g_rest = 0` ⇒ `g_rest = 0`!
        let grest : Fin m' → K := fun j' => g j'.succ
        have hYg0 : ∑ l : Fin m', (Y.1 *ᵥ grest) l • bKh l = 0 := by
          apply Subtype.ext; rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
          funext i
          have hi := congrFun hcolsum i
          rw [Finset.sum_apply, Fin.sum_univ_succ, hdot_h, zero_smul, Pi.zero_apply, zero_add] at hi
          rw [Finset.sum_apply, Pi.zero_apply, ← hi]
          simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, Xmat, Matrix.of_apply,
            Fin.succ_ne_zero, ↓reduceDIte, Fin.pred_succ, Matrix.mul_apply, Eh, Matrix.mulVec,
            dotProduct, grest, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        have hYg_vec : Y.1 *ᵥ grest = 0 := funext (Fintype.linearIndependent_iff.mp bKh.linearIndependent _ hYg0)
        have hgr0 : grest = 0 := by
          have := congrArg ((Y⁻¹).1 *ᵥ ·) hYg_vec
          rw [Matrix.mulVec_mulVec, show (Y⁻¹).1 * Y.1 = 1 from Y.inv_mul, Matrix.one_mulVec,
            Matrix.mulVec_zero] at this
          exact this
        apply hg_ne; funext j
        refine Fin.cases hdot_h (fun j' => congrFun hgr0 j') j
      let Xunit : Units (Matrix (Fin (m' + 1)) (Fin (m' + 1)) K) :=
        ((Matrix.isUnit_iff_isUnit_det Xmat).mpr (isUnit_iff_ne_zero.mpr hXdet)).unit
      have hsplit_dot : ∀ r : Fin k, matDot (B r) Xmat = dotProduct (A' r *ᵥ n) x₀ + matDot (B r) Xbase := fun r => by
        simp only [matDot, dotProduct, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        have h0L : B r i 0 * Xmat i 0 = (A' r *ᵥ n) i * x₀ i := by rw [hB_col0]; simp [Xmat]
        have h0R : B r i 0 * Xbase i 0 = 0 := by simp [Xbase]
        have hrest : ∑ j' : Fin m', B r i j'.succ * Xmat i j'.succ =
            ∑ j' : Fin m', B r i j'.succ * Xbase i j'.succ :=
          Finset.sum_congr rfl fun j' _ => by simp [Xmat, Xbase]
        rw [h0L, h0R, zero_add, hrest]
      refine ⟨Xunit * Q, fun s => ?_⟩
      have hA'_eq : ∀ r : Fin k, matDot (A' r) (Xunit * Q).1 = c' r := fun r => by
        change matDot (A' r) (Xmat * Q.1) = c' r
        rw [matDot_mul_right]; change matDot (B r) Xmat = c' r
        rw [hsplit_dot r]
        by_cases hr : r.1 < t
        · have hxr := hx₀ (Fin.castSucc ⟨r.1, hr⟩)
          simp only [rhs_x0, Fin.snoc_castSucc, show (⟨r.1, by omega⟩ : Fin k) = r from Fin.ext rfl] at hxr
          rw [hxr]; ring
        · have h0 : A' r *ᵥ n = 0 := by rw [hA'n]; exact hEt_zero r (by omega)
          rw [h0, zero_dotProduct, zero_add]
          have hreq : r = ⟨t + (r.1 - t), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hreq]; exact hdot_base_bot ⟨r.1 - t, by omega⟩
      exact eq_of_unit_row_transform_eq E (fun s => matDot (A s) (Xunit * Q).1) c (fun r => by
        have hr := hA'_eq r
        simp only [A', c', matDot_sum_left, matDot_smul_left] at hr
        exact hr) s

/-- **`[ADVANCE A.2 — CHARACTERISTIC-FREE EXACT AFFINE FLANDERS THEOREM (`codim < b`, ALL `1 ≤ m ≤ b`)]`:**
Over **EVERY** field `K` and **ALL** `1 ≤ m ≤ b`, EVERY codimension-`k` (`k < b`) affine sheet
in `K^{m × b}` contains a full-row-rank matrix `X` (witnessed explicitly by `X * R = 1`)! -/
theorem full_row_rank_of_codim_lt_b {K : Type*} [Field K] {m : ℕ} :
    ∀ (d' : ℕ) {k : ℕ}, k < m + d' →
      ∀ (A : Fin k → Matrix (Fin m) (Fin (m + d')) K), LinearIndependent K A → ∀ (c : Fin k → K),
      ∃ (X : Matrix (Fin m) (Fin (m + d')) K) (R : Matrix (Fin (m + d')) (Fin m) K),
        X * R = 1 ∧ ∀ r : Fin k, matDot (A r) X = c r := by
  intro d'
  induction d' with
  | zero =>
    intro k hk A hli c
    obtain ⟨P, hP⟩ := glm_hits_codim_lt_m m (by omega) A hli c
    exact ⟨P.1, (P⁻¹).1, P.mul_inv, hP⟩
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
        · have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h); simp [hij, hne]
      · intro l _ hli'; have hne : i.1 ≠ l.1 := fun h => hli' (Fin.ext h.symm); simp [hne]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · classical
      have hA0 : A ⟨0, by omega⟩ ≠ 0 := fun h0 =>
        one_ne_zero (Fintype.linearIndependent_iff.mp hli (Pi.single ⟨0, by omega⟩ 1) (by
          rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · simp [h0]
          · intro i _ hi; simp [hi]
          · intro hm'; exact absurd (Finset.mem_univ _) hm') ⟨0, by omega⟩)
      have ⟨n, hn_ne0⟩ : ∃ n : Fin (m + (d + 1)) → K, A ⟨0, by omega⟩ *ᵥ n ≠ 0 := by
        by_contra hall; push Not at hall; apply hA0; ext i j
        have := congrFun (hall (Pi.single j 1)) i; simpa [Matrix.mulVec_single] using this
      have hn_ne : n ≠ 0 := fun h0 => hn_ne0 (by simp [h0])
      obtain ⟨E, t, ht_le, hEt_li, hEt_zero⟩ := exists_row_reduction_split (K := K) (fun r : Fin k => A r *ᵥ n)
      have ht_pos : 1 ≤ t := by
        by_contra ht0; push Not at ht0
        have hA0n : A ⟨0, by omega⟩ *ᵥ n = 0 := funext fun i =>
          eq_of_unit_row_transform_eq E (fun s => (A s *ᵥ n) i) (fun _ => 0) (fun r => by
            have hr := congrFun (hEt_zero r (by omega)) i
            simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hr) ⟨0, by omega⟩
        exact hn_ne0 hA0n
      let A' : Fin k → Matrix (Fin m) (Fin (m + (d + 1))) K := fun r => ∑ s : Fin k, E.1 r s • A s
      let c' : Fin k → K := fun r => ∑ s : Fin k, E.1 r s * c s
      have hA'_li : LinearIndependent K A' := li_of_unit_row_transform E A hli
      have hA'n : ∀ r : Fin k, A' r *ᵥ n = ∑ s : Fin k, E.1 r s • (A s *ᵥ n) := fun r => by
        simp only [A', Matrix.sum_mulVec, Matrix.smul_mulVec]
      obtain ⟨Q, hQ0⟩ := exists_unit_row0 (by omega : 0 < m + (d + 1)) n hn_ne
      let B : Fin k → Matrix (Fin m) (Fin (m + (d + 1))) K := fun r => A' r * Q.1ᵀ
      have hB_li : LinearIndependent K B := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        apply Fintype.linearIndependent_iff.mp hA'_li g
        have hmul : (∑ r : Fin k, g r • A' r) * Q.1ᵀ = 0 := by
          rw [Matrix.sum_mul]; simpa [B, Matrix.smul_mul] using hg
        have hmul2 := congrArg (· * (Q⁻¹).1ᵀ) hmul
        rw [Matrix.mul_assoc, ← Matrix.transpose_mul, show (Q⁻¹).1 * Q.1 = 1 from Q.inv_mul,
          Matrix.transpose_one, Matrix.mul_one, Matrix.zero_mul] at hmul2
        exact hmul2
      have hB_col0 : ∀ (r : Fin k) (i : Fin m), B r i 0 = (A' r *ᵥ n) i := fun r i => by
        simp only [B, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
        exact Finset.sum_congr rfl fun l _ => by
          have := congrFun hQ0 l; change A' r i l * Q.1 ⟨0, by omega⟩ l = A' r i l * n l; rw [this]
      let Bsub : Fin (k - t) → Matrix (Fin m) (Fin (m + d)) K := fun r =>
        Matrix.of fun i j => B ⟨t + r.1, by omega⟩ i j.succ
      have hBsub_li : LinearIndependent K Bsub := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        have hli_bot : LinearIndependent K (fun r : Fin (k - t) => B ⟨t + r.1, by omega⟩) :=
          hB_li.comp (fun r : Fin (k - t) => ⟨t + r.1, by omega⟩)
            (fun a b hab => Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega))
        refine Fintype.linearIndependent_iff.mp hli_bot g (Matrix.ext fun i j => ?_)
        by_cases hj0 : j = 0
        · subst hj0
          simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
          exact Finset.sum_eq_zero fun r _ => by
            rw [hB_col0, hA'n, hEt_zero _ (by dsimp; omega), Pi.zero_apply, mul_zero]
        · obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj0
          simpa [Bsub] using congrFun (congrFun hg i) j'
      obtain ⟨Xsub, Rsub, hXRsub, hXsub_eq⟩ := ih (k := k - t) (by omega) Bsub hBsub_li
        (fun r => c' ⟨t + r.1, by omega⟩)
      let Xbase : Matrix (Fin m) (Fin (m + (d + 1))) K := Matrix.of fun i j =>
        if hj : j = 0 then 0 else Xsub i (j.pred hj)
      have hli_top : LinearIndependent K (fun i : Fin t => A' ⟨i.1, by omega⟩ *ᵥ n) := by
        convert hEt_li using 1; funext i; exact hA'n ⟨i.1, by omega⟩
      obtain ⟨x₀, hx₀⟩ := dot_surj_of_li _ hli_top (fun i : Fin t =>
        c' ⟨i.1, by omega⟩ - matDot (B ⟨i.1, by omega⟩) Xbase)
      let Xmat : Matrix (Fin m) (Fin (m + (d + 1))) K := Matrix.of fun i j =>
        if hj : j = 0 then x₀ i else Xsub i (j.pred hj)
      let Rmat : Matrix (Fin (m + (d + 1))) (Fin m) K := Matrix.of fun j i =>
        if hj : j = 0 then 0 else Rsub (j.pred hj) i
      have hXR : (Xmat * Q.1) * ((Q⁻¹).1 * Rmat) = 1 := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q.1, show Q.1 * (Q⁻¹).1 = 1 from Q.mul_inv,
          Matrix.one_mul]
        ext i j; simp only [Matrix.mul_apply, Xmat, Rmat, Matrix.of_apply]
        change ∑ l : Fin ((m + d) + 1), _ = _
        rw [Fin.sum_univ_succ]; simp only [Fin.succ_ne_zero, ↓reduceDIte, Fin.pred_succ, mul_zero, zero_add]
        exact congrFun (congrFun hXRsub i) j
      refine ⟨Xmat * Q.1, (Q⁻¹).1 * Rmat, hXR, fun s => ?_⟩
      have hA'_eq : ∀ r : Fin k, matDot (A' r) (Xmat * Q.1) = c' r := fun r => by
        rw [matDot_mul_right]; change matDot (B r) Xmat = c' r
        have hsplit : matDot (B r) Xmat = dotProduct (A' r *ᵥ n) x₀ + matDot (B r) Xbase := by
          simp only [matDot, dotProduct, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          change ∑ l : Fin ((m + d) + 1), B r i l * Xmat i l =
            (A' r *ᵥ n) i * x₀ i + ∑ l : Fin ((m + d) + 1), B r i l * Xbase i l
          rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
          have h0L : B r i 0 * Xmat i 0 = (A' r *ᵥ n) i * x₀ i := by rw [hB_col0]; simp [Xmat]
          have h0R : B r i 0 * Xbase i 0 = 0 := by simp [Xbase]
          have hrest : ∑ j' : Fin (m + d), B r i j'.succ * Xmat i j'.succ =
              ∑ j' : Fin (m + d), B r i j'.succ * Xbase i j'.succ :=
            Finset.sum_congr rfl fun j' _ => by simp [Xmat, Xbase]
          rw [h0L, h0R, zero_add, hrest]
        rw [hsplit]
        by_cases hr : r.1 < t
        · have hxr := hx₀ ⟨r.1, hr⟩
          rw [show (⟨r.1, by omega⟩ : Fin k) = r from Fin.ext rfl] at hxr
          rw [hxr]; ring
        · have h0 : A' r *ᵥ n = 0 := by rw [hA'n]; exact hEt_zero r (by omega)
          rw [h0, zero_dotProduct, zero_add]
          have hsub : matDot (B r) Xbase = matDot (Bsub ⟨r.1 - t, by omega⟩) Xsub := by
            simp only [matDot, Bsub, Xbase, Matrix.of_apply]
            refine Finset.sum_congr rfl fun i _ => ?_
            change ∑ l : Fin ((m + d) + 1), _ = _
            rw [Fin.sum_univ_succ]; simp [show (⟨t + (r.1 - t), by omega⟩ : Fin k) = r from Fin.ext (by dsimp; omega)]
          rw [hsub, hXsub_eq ⟨r.1 - t, by omega⟩,
            show (⟨t + (r.1 - t), by omega⟩ : Fin k) = r from Fin.ext (by dsimp; omega)]
      exact eq_of_unit_row_transform_eq E (fun s => matDot (A s) (Xmat * Q.1)) c (fun r => by
        have hr := hA'_eq r
        simp only [A', c', matDot_sum_left, matDot_smul_left] at hr
        exact hr) s

/-- Affine-submodule form of `full_row_rank_of_codim_lt_b` (`1 ≤ m ≤ b'`, `codim < b'`). -/
lemma affine_sheet_full_row_rank_lt_b {K : Type*} [Field K] {m b' : ℕ}
    (hmb : m ≤ b')
    (X₀ : Matrix (Fin m) (Fin b') K) (U : Submodule K (Matrix (Fin m) (Fin b') K))
    (hcod : m * b' - finrank K U < b') :
    ∃ u ∈ U, LinearIndependent K (fun i : Fin m => (X₀ + u) i) := by
  classical
  rcases Nat.exists_eq_add_of_le hmb with ⟨d', rfl⟩
  let k := finrank K (Matrix (Fin m) (Fin (m + d')) K ⧸ U)
  have hdimMat : finrank K (Matrix (Fin m) (Fin (m + d')) K) = m * (m + d') := by
    rw [Module.finrank_matrix]; simp
  have hk_lt : k < m + d' := by
    have h := Submodule.finrank_quotient_add_finrank U; rw [hdimMat] at h; dsimp only [k]; omega
  let Bq := Module.finBasis K (Matrix (Fin m) (Fin (m + d')) K ⧸ U)
  let φ : Fin k → Matrix (Fin m) (Fin (m + d')) K →ₗ[K] K := fun r => (Bq.coord r).comp U.mkQ
  let A : Fin k → Matrix (Fin m) (Fin (m + d')) K := fun r => Matrix.of fun i j => φ r (Matrix.single i j 1)
  have hφ_dot : ∀ r M, φ r M = matDot (A r) M := fun r M => by
    have hdec : M = ∑ i : Fin m, ∑ j : Fin (m + d'), M i j • Matrix.single i j (1 : K) := by
      ext i j; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single, Matrix.of_apply]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro s _ hsj; simp [hsj]
        · intro hm'; exact absurd (Finset.mem_univ j) hm'
      · intro r' _ hri; exact Finset.sum_eq_zero fun _ _ => by simp [hri]
      · intro hm'; exact absurd (Finset.mem_univ i) hm'
    conv_lhs => rw [hdec]
    simp only [map_sum, map_smul, smul_eq_mul, matDot, A, Matrix.of_apply]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hA_li : LinearIndependent K A := by
    rw [Fintype.linearIndependent_iff]; intro g hg r
    obtain ⟨M, hM⟩ := Submodule.mkQ_surjective U (Bq r)
    have h0 : ∑ s : Fin k, g s * φ s M = 0 := by
      have h1 : matDot (∑ s : Fin k, g s • A s) M = 0 := by rw [hg, matDot_zero_left]
      rw [← h1, matDot_sum_left]
      exact Finset.sum_congr rfl fun s _ => by rw [matDot_smul_left, hφ_dot]
    have hφM : ∀ s : Fin k, φ s M = if s = r then 1 else 0 := fun s => by
      change Bq.coord s (U.mkQ M) = _
      rw [hM, Module.Basis.coord_apply, Bq.repr_self, Finsupp.single_apply]
      by_cases hsr : s = r
      · subst hsr; simp
      · simp [hsr, Ne.symm hsr]
    simpa [hφM] using h0
  obtain ⟨X, R, hXR, hXeq⟩ := full_row_rank_of_codim_lt_b d' hk_lt A hA_li (fun r => φ r X₀)
  have hu_mem : X - X₀ ∈ U := by
    rw [← Submodule.Quotient.mk_eq_zero]; change U.mkQ (X - X₀) = 0
    rw [← Bq.sum_repr (U.mkQ (X - X₀))]
    exact Finset.sum_eq_zero fun r _ => by
      have hr : Bq.repr (U.mkQ (X - X₀)) r = 0 := by
        change φ r (X - X₀) = 0; rw [map_sub, hφ_dot, hXeq r, sub_self]
      rw [hr, zero_smul]
  refine ⟨X - X₀, hu_mem, ?_⟩
  rw [add_sub_cancel, Fintype.linearIndependent_iff]; intro g hg i
  have hvec : g ᵥ* X = 0 := funext fun j => by
    simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hg j
  have h2 := congrArg (· ᵥ* R) hvec
  rw [Matrix.vecMul_vecMul, hXR, Matrix.vecMul_one, Matrix.zero_vecMul] at h2
  exact congrFun h2 i

/-! ### 1.3 Single Abelian Transvection Engine: Codim-2 `(P⁻¹, P)` Surjectivity on `GL_m(K)` (`m ≥ 3`) -/

/-- For any `u, v ∈ K^m` with `v · u = 0`, `I + u vᵀ ∈ GL_m(K)` with inverse `I - u vᵀ`. -/
private lemma rank1_transvection_unit {K : Type*} [Field K] {m : ℕ}
    (u v : Fin m → K) (hvu : dotProduct v u = 0) :
    ∃ T : Units (Matrix (Fin m) (Fin m) K),
      T.1 = 1 + Matrix.of (fun i j => u i * v j) ∧
      (T⁻¹).1 = 1 - Matrix.of (fun i j => u i * v j) := by
  let N : Matrix (Fin m) (Fin m) K := Matrix.of fun i j => u i * v j
  have hN2 : N * N = 0 := by
    ext i j; simp only [N, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
    calc ∑ l : Fin m, u i * v l * (u l * v j)
        = u i * dotProduct v u * v j := by
          simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [hvu, mul_zero, zero_mul]
  let T : Units (Matrix (Fin m) (Fin m) K) :=
    { val := 1 + N, inv := 1 - N
      val_inv := by rw [mul_sub, add_mul, add_mul, mul_one, one_mul, mul_one, hN2, add_zero, add_sub_cancel_right]
      inv_val := by rw [sub_mul, mul_add, mul_add, mul_one, one_mul, mul_one, hN2, add_zero, add_sub_cancel_right] }
  exact ⟨T, rfl, rfl⟩

/-- Key single-transvection surjectivity lemma: if `u, (B₀ P - P⁻¹ A₀) u, (B₁ P - P⁻¹ A₁) u`
are linearly independent for some `P ∈ GL_m(K)` and `u ∈ K^m`, then `P ↦ (tr(A₀ P⁻¹ + B₀ P), tr(A₁ P⁻¹ + B₁ P))`
hits EVERY `(c₀, c₁) ∈ K²`! -/
private lemma trace_inv_add_trace_codim2_of_li_transvection {K : Type*} [Field K] {m : ℕ}
    (A₀ B₀ A₁ B₁ : Matrix (Fin m) (Fin m) K)
    (P : Units (Matrix (Fin m) (Fin m) K)) (u : Fin m → K)
    (hli : LinearIndependent K ![u, (B₀ * P.1 - (P⁻¹).1 * A₀) *ᵥ u, (B₁ * P.1 - (P⁻¹).1 * A₁) *ᵥ u])
    (c₀ c₁ : K) :
    ∃ Q : Units (Matrix (Fin m) (Fin m) K),
      (A₀ * (Q⁻¹).1 + B₀ * Q.1).trace = c₀ ∧ (A₁ * (Q⁻¹).1 + B₁ * Q.1).trace = c₁ := by
  let M₀ := B₀ * P.1 - (P⁻¹).1 * A₀
  let M₁ := B₁ * P.1 - (P⁻¹).1 * A₁
  obtain ⟨v, hv⟩ := dot_surj_of_li ![u, M₀ *ᵥ u, M₁ *ᵥ u] hli
    ![0, c₀ - (A₀ * (P⁻¹).1 + B₀ * P.1).trace, c₁ - (A₁ * (P⁻¹).1 + B₁ * P.1).trace]
  have hvu : dotProduct v u = 0 := by rw [dotProduct_comm]; simpa using hv 0
  obtain ⟨T, hT, hTinv⟩ := rank1_transvection_unit u v hvu
  let N : Matrix (Fin m) (Fin m) K := Matrix.of fun i j => u i * v j
  have htr_N : ∀ X : Matrix (Fin m) (Fin m) K, (X * N).trace = dotProduct (X *ᵥ u) v := fun X => by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, N, Matrix.of_apply, dotProduct,
      Matrix.mulVec, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have htr_shift : ∀ A B : Matrix (Fin m) (Fin m) K,
      (A * ((P * T)⁻¹).1 + B * (P * T).1).trace =
        (A * (P⁻¹).1 + B * P.1).trace + dotProduct ((B * P.1 - (P⁻¹).1 * A) *ᵥ u) v := fun A B => by
    have h1 : ((P * T)⁻¹).1 = (1 - N) * (P⁻¹).1 := by
      change (T⁻¹ * P⁻¹).1 = _; rw [Units.val_mul, hTinv]
    have h2 : (P * T).1 = P.1 * (1 + N) := by rw [Units.val_mul, hT]
    rw [h1, h2, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one,
      Matrix.mul_add, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_add]
    have hcyc : (A * (N * (P⁻¹).1)).trace = (((P⁻¹).1 * A) * N).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.mul_assoc]
    rw [hcyc, ← Matrix.mul_assoc B P.1 N, htr_N, htr_N, Matrix.sub_mulVec, sub_dotProduct]; ring
  refine ⟨P * T, ?_, ?_⟩
  · rw [htr_shift A₀ B₀]
    have h0 : dotProduct (M₀ *ᵥ u) v = c₀ - (A₀ * (P⁻¹).1 + B₀ * P.1).trace := hv 1
    rw [h0]; ring
  · rw [htr_shift A₁ B₁]
    have h1 : dotProduct (M₁ *ᵥ u) v = c₁ - (A₁ * (P⁻¹).1 + B₁ * P.1).trace := hv 2
    rw [h1]; ring

lemma finrank_span_singleton_le1 {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (v : V) : finrank K (Submodule.span K ({v} : Set V)) ≤ 1 := by
  by_cases hv : v = 0
  · subst hv; rw [Submodule.span_zero_singleton, finrank_bot]; exact Nat.zero_le 1
  · rw [finrank_span_singleton hv]

/-- Helper for 2-vector `GL` quotient lifting in Case 3b (`dim V ≥ 2`, EVERY field `K`!):
given any two vectors `b₀, b₁` in a vector space `V` of dimension `≥ 2`, there exist linearly independent
`z₀, z₁ ∈ V` such that `b₀ - z₀, b₁ - z₁` are ALSO linearly independent! -/
private lemma exists_li_pair_shift_li {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V]
    (hdim : 2 ≤ finrank K V) (b₀ b₁ : V) :
    ∃ z₀ z₁ : V, LinearIndependent K ![z₀, z₁] ∧ LinearIndependent K ![b₀ - z₀, b₁ - z₁] := by
  classical
  let B := Module.finBasis K V
  let e₀ : V := B ⟨0, by omega⟩
  let e₁ : V := B ⟨1, by omega⟩
  have he_li : LinearIndependent K ![e₀, e₁] := by
    convert B.linearIndependent.comp (fun i : Fin 2 => ⟨i.1, by omega⟩)
      (fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)) using 1
    funext i; fin_cases i <;> rfl
  -- Case 1: `b₀, b₁` are linearly independent!
  by_cases hb_li : LinearIndependent K ![b₀, b₁]
  · -- Pick `z₀ = b₁`, `z₁ = b₀ + b₁`!
    -- Check: `![b₁, b₀ + b₁]` is LI (`det = -1`), and `![b₀ - b₁, -b₀]` is LI (`det = 1`)!
    refine ⟨b₁, b₀ + b₁, ?_, ?_⟩
    · rw [Fintype.linearIndependent_iff]; intro g hg
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, smul_add] at hg
      have hcomb : g 1 • b₀ + (g 0 + g 1) • b₁ = 0 := by
        rw [add_smul]; rw [← hg]; abel
      have hli0 := Fintype.linearIndependent_iff.mp hb_li ![g 1, g 0 + g 1] (by simpa using hcomb)
      have hg1 : g 1 = 0 := hli0 0
      have hg0 : g 0 = 0 := by have := hli0 1; simp [hg1] at this; exact this
      intro i; fin_cases i <;> assumption
    · rw [Fintype.linearIndependent_iff]; intro g hg
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
      have hsub1 : b₁ - (b₀ + b₁) = -b₀ := by abel
      rw [hsub1, smul_sub, smul_neg] at hg
      have hcomb : (g 0 - g 1) • b₀ + (-g 0) • b₁ = 0 := by
        rw [sub_smul, neg_smul]; rw [← hg]; abel
      have hli0 := Fintype.linearIndependent_iff.mp hb_li ![g 0 - g 1, -g 0] (by simpa using hcomb)
      have hg0 : g 0 = 0 := by have := hli0 1; simp at this; exact this
      have hg1 : g 1 = 0 := by have := hli0 0; simp [hg0] at this; exact this
      intro i; fin_cases i <;> assumption
  · -- Case 2: `b₀, b₁` are linearly dependent ⇒ `dim span {b₀, b₁} ≤ 1`!
    by_cases h00 : b₀ = 0 ∧ b₁ = 0
    · rcases h00 with ⟨rfl, rfl⟩
      refine ⟨e₀, e₁, he_li, ?_⟩
      rw [Fintype.linearIndependent_iff]; intro g hg
      have hg' : ∑ i : Fin 2, (-g i) • (![e₀, e₁] i) = 0 := by
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, zero_sub,
          smul_neg, neg_smul] at hg ⊢
        exact hg
      have h0 := Fintype.linearIndependent_iff.mp he_li (fun i => -g i) hg'
      intro i; exact neg_eq_zero.mp (h0 i)
    have hsp_le1 : finrank K (Submodule.span K ({b₀, b₁} : Set V)) ≤ 1 := by
      by_cases hb0 : b₀ = 0
      · subst hb0
        have heq : Submodule.span K ({(0 : V), b₁} : Set V) = Submodule.span K ({b₁} : Set V) := by
          apply le_antisymm
          · exact Submodule.span_le.mpr (Set.pair_subset (Submodule.zero_mem _) (Submodule.subset_span rfl))
          · exact Submodule.span_mono (Set.singleton_subset_iff.mpr (Or.inr rfl))
        rw [heq]; exact finrank_span_singleton_le1 b₁
      · have hb1_in : b₁ ∈ Submodule.span K ({b₀} : Set V) := by
          by_contra hnot
          exact hb_li (li_two_of_not_smul hb0 fun c h => hnot (Submodule.mem_span_singleton.mpr ⟨c, h.symm⟩))
        have heq : Submodule.span K ({b₀, b₁} : Set V) = Submodule.span K ({b₀} : Set V) := by
          apply le_antisymm
          · exact Submodule.span_le.mpr (Set.pair_subset (Submodule.subset_span rfl) hb1_in)
          · exact Submodule.span_mono (Set.singleton_subset_iff.mpr (Or.inl rfl))
        rw [heq]; exact finrank_span_singleton_le1 b₀
    have ⟨v₁, hv₁⟩ : ∃ v₁ : V, v₁ ∉ Submodule.span K ({b₀, b₁} : Set V) := by
      by_contra hall; push Not at hall
      rw [Submodule.eq_top_iff'.mpr hall, finrank_top] at hsp_le1; omega
    have ⟨v₀, hv₀_ne, hb0_sp, hb1_sp⟩ : ∃ v₀ : V, v₀ ≠ 0 ∧
        b₀ ∈ Submodule.span K ({v₀} : Set V) ∧ b₁ ∈ Submodule.span K ({v₀} : Set V) := by
      by_cases hb0 : b₀ = 0
      · have hb1 : b₁ ≠ 0 := fun h => h00 ⟨hb0, h⟩
        exact ⟨b₁, hb1, by rw [hb0]; exact Submodule.zero_mem _, Submodule.subset_span rfl⟩
      · have hb1_in : b₁ ∈ Submodule.span K ({b₀} : Set V) := by
          by_contra hnot
          exact hb_li (li_two_of_not_smul hb0 fun c h => hnot (Submodule.mem_span_singleton.mpr ⟨c, h.symm⟩))
        exact ⟨b₀, hb0, Submodule.subset_span rfl, hb1_in⟩
    have hv1_not_v0 : v₁ ∉ Submodule.span K ({v₀} : Set V) := by
      have hsp_eq : Submodule.span K ({v₀} : Set V) = Submodule.span K ({b₀, b₁} : Set V) := by
        apply le_antisymm
        · rw [Submodule.span_singleton_le_iff_mem]
          by_cases hb0 : b₀ = 0
          · have hb1 : b₁ ≠ 0 := fun h => h00 ⟨hb0, h⟩
            rcases Submodule.mem_span_singleton.mp hb1_sp with ⟨c, hc⟩
            have hc0 : c ≠ 0 := fun h => hb1 (by rw [← hc, h, zero_smul])
            have : v₀ = c⁻¹ • b₁ := by rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
            rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl))
          · rcases Submodule.mem_span_singleton.mp hb0_sp with ⟨c, hc⟩
            have hc0 : c ≠ 0 := fun h => hb0 (by rw [← hc, h, zero_smul])
            have : v₀ = c⁻¹ • b₀ := by rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
            rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl))
        · exact Submodule.span_le.mpr (Set.pair_subset hb0_sp hb1_sp)
      rwa [hsp_eq]
    -- Now `b₀ = α₀ • v₀`, `b₁ = α₁ • v₀`, and `![v₀, v₁]` is LI!
    obtain ⟨α₀, hα₀⟩ := Submodule.mem_span_singleton.mp hb0_sp
    obtain ⟨α₁, hα₁⟩ := Submodule.mem_span_singleton.mp hb1_sp
    have hv_li : LinearIndependent K ![v₀, v₁] :=
      li_two_of_not_smul hv₀_ne fun c h => hv1_not_v0 (Submodule.mem_span_singleton.mpr ⟨c, h.symm⟩)
    -- If `α₀ = α₁ = 0`: `z₀ = v₀, z₁ = v₁` works!
    -- If `α₀ ≠ 0` or `α₁ ≠ 0`:
    --   - If `α₀ = 0`: `α₁ ≠ 0`, pick `z₀ = v₁`, `z₁ = v₀`! Then `b₀ - z₀ = -v₁`, `b₁ - z₁ = (α₁ - 1) v₀`? Careful if `α₁ = 1`!
    --     Instead pick `z₀ = v₁`, `z₁ = v₀ + v₁`!
    --     Then `b₀ - z₀ = -v₁`, `b₁ - z₁ = (α₁ - 1) v₀ - v₁` — oops, LD if `α₁ = 1`!
    --     Instead: if `α₁ = 1` and `α₀ = 0`, pick `z₀ = v₀`, `z₁ = v₁`!
    --     Then `b₀ - z₀ = -v₀`, `b₁ - z₁ = v₀ - v₁` — LI!!
    --   - In general, pick `z₀ = v₁`, `z₁ = c • v₀ + v₁`? Even simpler:
    --     Take `z₀ = v₁`, `z₁ = v₀`: `b₀ - z₀ = α₀ v₀ - v₁`, `b₁ - z₁ = (α₁ - 1) v₀` -> LI iff `α₁ ≠ 1`!
    --     Take `z₀ = v₀`, `z₁ = v₁`: `b₀ - z₀ = (α₀ - 1) v₀`, `b₁ - z₁ = α₁ v₀ - v₁` -> LI iff `α₀ ≠ 1`!
    --     If `α₀ = 1` AND `α₁ = 1`: take `z₀ = v₁`, `z₁ = v₀ + v₁`!
    --       Then `b₀ - z₀ = v₀ - v₁`, `b₁ - z₁ = -v₁` -> LI (`det = -1`)!!
    --     BOOM!! 3 tiny cases covering ALL `(α₀, α₁)` over EVERY field `K`!!
    by_cases h1 : α₁ ≠ 1
    · refine ⟨v₁, v₀, ?_, ?_⟩
      · rw [Fintype.linearIndependent_iff]; intro g hg
        have hli0 := Fintype.linearIndependent_iff.mp hv_li ![g 1, g 0] (by
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg ⊢
          rw [add_comm]; exact hg)
        intro i; fin_cases i
        · exact hli0 1
        · exact hli0 0
      · rw [Fintype.linearIndependent_iff]; intro g hg
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ← hα₀, ← hα₁] at hg
        have hcomb : (g 0 * α₀ + g 1 * (α₁ - 1)) • v₀ + (-g 0) • v₁ = 0 := by
          rw [add_smul, mul_smul, mul_smul, sub_smul, one_smul, neg_smul]; rw [← hg]
          rw [smul_sub, smul_sub, smul_smul]; abel
        have hli0 := Fintype.linearIndependent_iff.mp hv_li ![g 0 * α₀ + g 1 * (α₁ - 1), -g 0] (by simpa using hcomb)
        have hg0 : g 0 = 0 := by have := hli0 1; simp at this; exact this
        have hg1 : g 1 = 0 := by
          have := hli0 0; simp [hg0] at this
          exact this.resolve_right (sub_ne_zero.mpr h1)
        intro i; fin_cases i <;> assumption
    · push Not at h1
      by_cases h0 : α₀ ≠ 1
      · refine ⟨v₀, v₁, hv_li, ?_⟩
        rw [Fintype.linearIndependent_iff]; intro g hg
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ← hα₀, ← hα₁] at hg
        have hcomb : (g 0 * (α₀ - 1) + g 1 * α₁) • v₀ + (-g 1) • v₁ = 0 := by
          rw [add_smul, mul_smul, mul_smul, sub_smul, one_smul, neg_smul]; rw [← hg]
          rw [smul_sub, smul_sub, smul_smul]; abel
        have hli0 := Fintype.linearIndependent_iff.mp hv_li ![g 0 * (α₀ - 1) + g 1 * α₁, -g 1] (by simpa using hcomb)
        have hg1 : g 1 = 0 := by have := hli0 1; simp at this; exact this
        have hg0 : g 0 = 0 := by
          have := hli0 0; simp [hg1] at this
          exact this.resolve_right (sub_ne_zero.mpr h0)
        intro i; fin_cases i <;> assumption
      · push Not at h0
        -- `α₀ = 1` and `α₁ = 1`! Take `z₀ = v₁`, `z₁ = v₀ + v₁`!
        refine ⟨v₁, v₀ + v₁, ?_, ?_⟩
        · rw [Fintype.linearIndependent_iff]; intro g hg
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, smul_add] at hg
          have hcomb : g 1 • v₀ + (g 0 + g 1) • v₁ = 0 := by rw [add_smul, ← hg]; abel
          have hli0 := Fintype.linearIndependent_iff.mp hv_li ![g 1, g 0 + g 1] (by simpa using hcomb)
          have hg1 : g 1 = 0 := hli0 0
          have hg0 : g 0 = 0 := by have := hli0 1; simp [hg1] at this; exact this
          intro i; fin_cases i <;> assumption
        · rw [Fintype.linearIndependent_iff]; intro g hg
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ← hα₀, ← hα₁,
            h0, h1, one_smul] at hg
          have hsub : v₀ - (v₀ + v₁) = -v₁ := by abel
          rw [hsub, smul_sub, smul_neg] at hg
          have hcomb : g 0 • v₀ + (-g 0 - g 1) • v₁ = 0 := by
            rw [sub_smul, neg_smul, ← hg]; abel
          have hli0 := Fintype.linearIndependent_iff.mp hv_li ![g 0, -g 0 - g 1] (by simpa using hcomb)
          have hg0 : g 0 = 0 := hli0 0
          have hg1 : g 1 = 0 := by have := hli0 1; simp [hg0] at this; exact this
          intro i; fin_cases i <;> assumption


lemma exists_mulVec_ne_zero {K : Type*} [Field K] {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) K} (hA : A ≠ 0) : ∃ u : Fin n → K, A *ᵥ u ≠ 0 := by
  by_contra hall; push Not at hall; apply hA; ext i j
  have h0 := congrFun (hall (Pi.single j (1 : K))) i
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h0
  rw [Finset.sum_eq_single j] at h0
  · simpa using h0
  · intro l _ hl; simp [Pi.single_eq_of_ne hl]
  · intro hm'; exact absurd (Finset.mem_univ j) hm'

private lemma li_three_of_snoc_mid {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {u v w : V} (huv : LinearIndependent K ![u, v])
    (hw : w ∉ Submodule.span K (Set.range ![u, v])) :
    LinearIndependent K ![u, w, v] := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  rw [Fin.sum_univ_three] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at hg
  have hg1 : g 1 = 0 := by
    by_contra hne
    apply hw
    have hw_eq : w = (-(g 1)⁻¹ * g 0) • u + (-(g 1)⁻¹ * g 2) • v := by
      have h1 : g 1 • w = -(g 0 • u + g 2 • v) := eq_neg_of_add_eq_zero_left (by rw [← hg]; abel)
      have h2 := congrArg ((g 1)⁻¹ • ·) h1
      rw [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_neg, smul_add, smul_smul, smul_smul] at h2
      rw [h2]; simp only [neg_mul, neg_smul]; abel
    rw [hw_eq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  rw [hg1, zero_smul, add_zero] at hg
  have h0 := Fintype.linearIndependent_iff.mp huv ![g 0, g 2] (by simpa [Fin.sum_univ_two] using hg)
  intro i; fin_cases i
  · exact h0 0
  · exact hg1
  · exact h0 1

private lemma li_three_of_snoc_head {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {u v w : V} (huv : LinearIndependent K ![u, v])
    (hw : w ∉ Submodule.span K (Set.range ![u, v])) :
    LinearIndependent K ![w, u, v] := by
  have hmid := li_three_of_snoc_mid huv hw
  rw [Fintype.linearIndependent_iff]; intro g hg
  have h0 := Fintype.linearIndependent_iff.mp hmid ![g 1, g 0, g 2] (by
    rw [Fin.sum_univ_three] at hg ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at hg ⊢
    rw [← hg]; abel)
  intro i; fin_cases i
  · exact h0 1
  · exact h0 0
  · exact h0 2

/-- Elementary 2-matrix rank-1 rigidity: if `A₀, A₁ ∈ K^{m × n}` are LI and `![A₀ *ᵥ u, A₁ *ᵥ u]`
is never LI for any `u ∈ K^n`, then `A₀ = a w₀ᵀ` and `A₁ = a w₁ᵀ` for some `a ≠ 0` and LI `w₀, w₁`. -/
lemma rank_one_rigidity_pair {K : Type*} [Field K] {m n : ℕ}
    (A₀ A₁ : Matrix (Fin m) (Fin n) K) (hli : LinearIndependent K ![A₀, A₁])
    (hdep : ∀ u : Fin n → K, ¬ LinearIndependent K ![A₀ *ᵥ u, A₁ *ᵥ u]) :
    ∃ (a : Fin m → K) (w₀ w₁ : Fin n → K), a ≠ 0 ∧ LinearIndependent K ![w₀, w₁] ∧
      A₀ = Matrix.of (fun i j => a i * w₀ j) ∧ A₁ = Matrix.of (fun i j => a i * w₁ j) := by
  have hA0_ne : A₀ ≠ 0 := fun h0 =>
    one_ne_zero (Fintype.linearIndependent_iff.mp hli ![1, 0] (by simp [h0]) 0)
  have hA1_ne : A₁ ≠ 0 := fun h0 =>
    one_ne_zero (Fintype.linearIndependent_iff.mp hli ![0, 1] (by simp [h0]) 1)
  obtain ⟨u₀, ha_ne⟩ := exists_mulVec_ne_zero hA0_ne
  let a : Fin m → K := A₀ *ᵥ u₀
  have hcomb2_li : ∀ (x y : Fin m → K) (p q r s : K),
      LinearIndependent K ![x, y] → p * s - q * r ≠ 0 →
      LinearIndependent K ![p • x + q • y, r • x + s • y] := fun x y p q r s hxy hdet => by
    rw [Fintype.linearIndependent_iff]; intro g hg
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, smul_add, smul_smul] at hg
    have hxy0 : (g 0 * p + g 1 * r) • x + (g 0 * q + g 1 * s) • y = 0 := by
      rw [add_smul, add_smul, ← hg]; abel
    have h0 := Fintype.linearIndependent_iff.mp hxy ![g 0 * p + g 1 * r, g 0 * q + g 1 * s] (by simpa using hxy0)
    have he1 : g 0 * p + g 1 * r = 0 := h0 0
    have he2 : g 0 * q + g 1 * s = 0 := h0 1
    have hg0 : g 0 = 0 := by
      have hmul : g 0 * (p * s - q * r) = 0 := by linear_combination s * he1 - r * he2
      exact (mul_eq_zero.mp hmul).resolve_right hdet
    have hg1 : g 1 = 0 := by
      have hmul : g 1 * (p * s - q * r) = 0 := by linear_combination p * he2 - q * he1
      exact (mul_eq_zero.mp hmul).resolve_right hdet
    intro i; fin_cases i <;> assumption
  have ⟨lam, hlam⟩ : ∃ lam : K, A₁ *ᵥ u₀ = lam • a := by
    by_contra hall; push Not at hall
    exact hdep u₀ (li_two_of_not_smul ha_ne hall)
  -- Claim 1: `∀ u, A₁ *ᵥ u ∈ span {a}`!
  have hA1_in : ∀ u : Fin n → K, A₁ *ᵥ u ∈ Submodule.span K ({a} : Set (Fin m → K)) := fun u => by
    by_contra hnot
    by_cases hx_in : A₀ *ᵥ u ∈ Submodule.span K ({a} : Set (Fin m → K))
    · rcases Submodule.mem_span_singleton.mp hx_in with ⟨α, hα⟩
      have hx0 : A₀ *ᵥ u = 0 := by
        by_cases hα0 : α = 0
        · rw [← hα, hα0, zero_smul]
        · exfalso; apply hdep u
          refine li_two_of_not_smul (by rw [← hα]; exact smul_ne_zero hα0 ha_ne) fun c hc => hnot ?_
          rw [hc, ← hα, smul_smul]; exact Submodule.mem_span_singleton.mpr ⟨c * α, rfl⟩
      apply hdep (u₀ + u)
      rw [Matrix.mulVec_add, Matrix.mulVec_add, hx0, add_zero, hlam]
      refine li_two_of_not_smul ha_ne fun c hc => hnot ?_
      have hy_eq : A₁ *ᵥ u = (c - lam) • a := by rw [sub_smul, ← hc]; abel
      exact Submodule.mem_span_singleton.mpr ⟨c - lam, hy_eq.symm⟩
    · have hax_li : LinearIndependent K ![a, A₀ *ᵥ u] :=
        li_two_of_not_smul ha_ne fun c hc => hx_in (Submodule.mem_span_singleton.mpr ⟨c, hc.symm⟩)
      have hx_ne : A₀ *ᵥ u ≠ 0 := fun h0 => hx_in (h0 ▸ Submodule.zero_mem _)
      have ⟨mu, hmu⟩ : ∃ mu : K, A₁ *ᵥ u = mu • (A₀ *ᵥ u) := by
        by_contra hall; push Not at hall
        exact hdep u (li_two_of_not_smul hx_ne hall)
      by_cases hml : mu ≠ lam
      · apply hdep (u₀ + u)
        rw [Matrix.mulVec_add, Matrix.mulVec_add, hlam, hmu]
        have h1 : A₀ *ᵥ u₀ + A₀ *ᵥ u = (1 : K) • a + (1 : K) • (A₀ *ᵥ u) := by simp [a]
        rw [h1]; exact hcomb2_li a (A₀ *ᵥ u) 1 1 lam mu hax_li (by
          have : (1 : K) * mu - 1 * lam = mu - lam := by ring
          rw [this]; exact sub_ne_zero.mpr hml)
      · push Not at hml
        have hdiff_ne : A₁ - lam • A₀ ≠ 0 := fun h0 =>
          one_ne_zero (Fintype.linearIndependent_iff.mp hli ![-lam, 1] (by
            simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, neg_smul, one_smul]
            rw [← sub_eq_neg_add]; exact h0) 1)
        obtain ⟨u₂, hd_ne⟩ := exists_mulVec_ne_zero hdiff_ne
        have hA1_u2 : A₁ *ᵥ u₂ = lam • (A₀ *ᵥ u₂) + (A₁ - lam • A₀) *ᵥ u₂ := by
          simp only [Matrix.sub_mulVec, Matrix.smul_mulVec]; abel
        have ⟨nu, hnu⟩ : ∃ nu : K, A₀ *ᵥ u₂ = nu • ((A₁ - lam • A₀) *ᵥ u₂) := by
          by_contra hall; push Not at hall
          have hli_d : LinearIndependent K ![(A₁ - lam • A₀) *ᵥ u₂, A₀ *ᵥ u₂] := li_two_of_not_smul hd_ne hall
          apply hdep u₂
          have h1 : A₀ *ᵥ u₂ = (0 : K) • ((A₁ - lam • A₀) *ᵥ u₂) + (1 : K) • (A₀ *ᵥ u₂) := by simp
          have h2 : A₁ *ᵥ u₂ = (1 : K) • ((A₁ - lam • A₀) *ᵥ u₂) + lam • (A₀ *ᵥ u₂) := by
            rw [hA1_u2, one_smul, add_comm]
          have h3 := hcomb2_li ((A₁ - lam • A₀) *ᵥ u₂) (A₀ *ᵥ u₂) 0 1 1 lam hli_d (by norm_num)
          rwa [← h1, ← h2] at h3
        by_cases hd_in : (A₁ - lam • A₀) *ᵥ u₂ ∈ Submodule.span K ({a} : Set (Fin m → K))
        · rcases Submodule.mem_span_singleton.mp hd_in with ⟨c, hc⟩
          have hc_ne : c ≠ 0 := fun h0 => hd_ne (by rw [← hc, h0, zero_smul])
          have hxa_li : LinearIndependent K ![A₀ *ᵥ u, a] :=
            li_two_of_not_smul hx_ne fun k hk => hx_in (by
              by_cases hk0 : k = 0
              · rw [hk0, zero_smul] at hk; exact absurd hk ha_ne
              · exact Submodule.mem_span_singleton.mpr ⟨k⁻¹, by rw [hk, smul_smul, inv_mul_cancel₀ hk0, one_smul]⟩)
          apply hdep (u + u₂)
          have h1 : A₀ *ᵥ (u + u₂) = (1 : K) • (A₀ *ᵥ u) + (nu * c) • a := by
            rw [Matrix.mulVec_add, hnu, ← hc, smul_smul, one_smul]
          have h2 : A₁ *ᵥ (u + u₂) = lam • (A₀ *ᵥ u) + (lam * (nu * c) + c) • a := by
            rw [Matrix.mulVec_add, hmu, hml, hA1_u2, hnu, ← hc, smul_smul, smul_smul, mul_assoc, add_smul]
          rw [h1, h2]
          exact hcomb2_li (A₀ *ᵥ u) a 1 (nu * c) lam (lam * (nu * c) + c) hxa_li (by
            have : (1 : K) * (lam * (nu * c) + c) - nu * c * lam = c := by ring
            rw [this]; exact hc_ne)
        · have had_li : LinearIndependent K ![a, (A₁ - lam • A₀) *ᵥ u₂] :=
            li_two_of_not_smul ha_ne fun k hk => hd_in (Submodule.mem_span_singleton.mpr ⟨k, hk.symm⟩)
          apply hdep (u₀ + u₂)
          have h1 : A₀ *ᵥ (u₀ + u₂) = (1 : K) • a + nu • ((A₁ - lam • A₀) *ᵥ u₂) := by
            rw [Matrix.mulVec_add, hnu, one_smul]
          have h2 : A₁ *ᵥ (u₀ + u₂) = lam • a + (lam * nu + 1) • ((A₁ - lam • A₀) *ᵥ u₂) := by
            rw [Matrix.mulVec_add, hlam, hA1_u2, hnu, smul_smul, add_smul, one_smul]
          rw [h1, h2]
          exact hcomb2_li a ((A₁ - lam • A₀) *ᵥ u₂) 1 nu lam (lam * nu + 1) had_li (by
            have : (1 : K) * (lam * nu + 1) - nu * lam = 1 := by ring
            rw [this]; exact one_ne_zero)
  -- Claim 2: `∀ u, A₀ *ᵥ u ∈ span {a}`!
  obtain ⟨u₁, hu₁_ne⟩ := exists_mulVec_ne_zero hA1_ne
  obtain ⟨gam, hgam⟩ := Submodule.mem_span_singleton.mp (hA1_in u₁)
  have hgam_ne : gam ≠ 0 := fun h0 => hu₁_ne (by rw [← hgam, h0, zero_smul])
  have hA0_u1 : A₀ *ᵥ u₁ ∈ Submodule.span K ({a} : Set (Fin m → K)) := by
    by_contra hnot
    apply hdep u₁
    rw [← hgam]
    refine li_two_of_not_smul (fun h0 => hnot (h0 ▸ Submodule.zero_mem _)) fun c hc => hnot ?_
    by_cases hc0 : c = 0
    · rw [hc0, zero_smul] at hc; exact absurd hc (smul_ne_zero hgam_ne ha_ne)
    · exact Submodule.mem_span_singleton.mpr ⟨c⁻¹ * gam, by
        rw [mul_smul, hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩
  obtain ⟨del, hdel⟩ := Submodule.mem_span_singleton.mp hA0_u1
  have hA0_in : ∀ u : Fin n → K, A₀ *ᵥ u ∈ Submodule.span K ({a} : Set (Fin m → K)) := fun u => by
    by_contra hnot
    obtain ⟨eta, heta⟩ := Submodule.mem_span_singleton.mp (hA1_in u)
    by_cases heta0 : eta = 0
    · apply hdep (u + u₁)
      rw [Matrix.mulVec_add, Matrix.mulVec_add, ← heta, heta0, zero_smul, zero_add, ← hgam, ← hdel]
      refine li_two_of_not_smul (fun h0 => hnot ?_) fun c hc => hnot ?_
      · have : A₀ *ᵥ u = (-del) • a := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h0
        exact Submodule.mem_span_singleton.mpr ⟨-del, this.symm⟩
      · by_cases hc0 : c = 0
        · rw [hc0, zero_smul] at hc; exact absurd hc (smul_ne_zero hgam_ne ha_ne)
        · have h1 : A₀ *ᵥ u + del • a = (c⁻¹ * gam) • a := by
            rw [mul_smul, hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
          have h2 : A₀ *ᵥ u = (c⁻¹ * gam - del) • a := by rw [sub_smul, ← h1]; abel
          exact Submodule.mem_span_singleton.mpr ⟨c⁻¹ * gam - del, h2.symm⟩
    · apply hdep u; rw [← heta]
      refine li_two_of_not_smul (fun h0 => hnot (h0 ▸ Submodule.zero_mem _)) fun c hc => hnot ?_
      by_cases hc0 : c = 0
      · rw [hc0, zero_smul] at hc; exact absurd hc (smul_ne_zero heta0 ha_ne)
      · exact Submodule.mem_span_singleton.mpr ⟨c⁻¹ * eta, by
          rw [mul_smul, hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩
  choose w₀ hw₀ using fun j : Fin n => Submodule.mem_span_singleton.mp (hA0_in (Pi.single j 1))
  choose w₁ hw₁ using fun j : Fin n => Submodule.mem_span_singleton.mp (hA1_in (Pi.single j 1))
  have hA0_eq : A₀ = Matrix.of (fun i j => a i * w₀ j) := Matrix.ext fun i j => by
    have hj := congrFun (hw₀ j) i
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at hj
    rw [Finset.sum_eq_single j] at hj
    · simp only [Pi.single_eq_same, mul_one] at hj; rw [← hj, mul_comm]; rfl
    · intro l _ hl; simp [Pi.single_eq_of_ne hl]
    · intro hm'; exact absurd (Finset.mem_univ j) hm'
  have hA1_eq : A₁ = Matrix.of (fun i j => a i * w₁ j) := Matrix.ext fun i j => by
    have hj := congrFun (hw₁ j) i
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at hj
    rw [Finset.sum_eq_single j] at hj
    · simp only [Pi.single_eq_same, mul_one] at hj; rw [← hj, mul_comm]; rfl
    · intro l _ hl; simp [Pi.single_eq_of_ne hl]
    · intro hm'; exact absurd (Finset.mem_univ j) hm'
  refine ⟨a, w₀, w₁, ha_ne, ?_, hA0_eq, hA1_eq⟩
  rw [Fintype.linearIndependent_iff]; intro g hg
  refine Fintype.linearIndependent_iff.mp hli g (Matrix.ext fun i j => ?_)
  have hj := congrFun hg j
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hA0_eq, hA1_eq,
    Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.zero_apply]
  calc g 0 * (a i * w₀ j) + g 1 * (a i * w₁ j) = a i * (g 0 * w₀ j + g 1 * w₁ j) := by ring
    _ = 0 := by rw [hj, mul_zero]

private lemma li_three_of_quotient_li {K : Type*} [Field K] {m : ℕ}
    {u z₀ z₁ : Fin m → K} (hu : u ≠ 0)
    (hq : LinearIndependent K ![(Submodule.span K ({u} : Set (Fin m → K))).mkQ z₀,
      (Submodule.span K ({u} : Set (Fin m → K))).mkQ z₁]) :
    LinearIndependent K ![u, z₀, z₁] := by
  let U := Submodule.span K ({u} : Set (Fin m → K))
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hmq : U.mkQ (∑ i : Fin 3, g i • ![u, z₀, z₁] i) = 0 := by rw [hg, map_zero]
  rw [Fin.sum_univ_three, map_add, map_add, map_smul, map_smul, map_smul] at hmq
  have hmu : U.mkQ u = 0 := (Submodule.Quotient.mk_eq_zero U).mpr (Submodule.subset_span rfl)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, hmu, smul_zero, zero_add] at hmq
  have hq0 := Fintype.linearIndependent_iff.mp hq ![g 1, g 2] (by simpa using hmq)
  have hg1 : g 1 = 0 := hq0 0
  have hg2 : g 2 = 0 := hq0 1
  rw [Fin.sum_univ_three, hg1, hg2] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, zero_smul, add_zero] at hg
  have hg0 : g 0 = 0 := (smul_eq_zero.mp hg).resolve_right hu
  intro i; fin_cases i <;> assumption

private lemma trace_inv_add_trace_codim2_branch3 {K : Type*} [Field K] {m : ℕ} (hm : 3 ≤ m)
    (A₀ B₀ B₁ : Matrix (Fin m) (Fin m) K) (hA0 : A₀ ≠ 0) (hB1 : B₁ ≠ 0) (c₀ c₁ : K) :
    ∃ P : Units (Matrix (Fin m) (Fin m) K),
      (A₀ * (P⁻¹).1 + B₀ * P.1).trace = c₀ ∧ (0 * (P⁻¹).1 + B₁ * P.1).trace = c₁ := by
  classical
  -- Step 1: pick `u` with `A₀ *ᵥ u ≠ 0` and `∃ w', B₁ *ᵥ w' ∉ span {u}`!
  have ⟨u, hAu, hB1_not⟩ : ∃ u : Fin m → K, A₀ *ᵥ u ≠ 0 ∧
      ∃ w' : Fin m → K, B₁ *ᵥ w' ∉ Submodule.span K ({u} : Set (Fin m → K)) := by
    by_cases hrk : 2 ≤ finrank K (LinearMap.range B₁.mulVecLin)
    · obtain ⟨u, hu⟩ := exists_mulVec_ne_zero hA0
      refine ⟨u, hu, ?_⟩
      by_contra hall; push Not at hall
      have hle : LinearMap.range B₁.mulVecLin ≤ Submodule.span K ({u} : Set (Fin m → K)) := by
        rintro _ ⟨w', rfl⟩; exact hall w'
      have h1 := (Submodule.finrank_mono hle).trans (finrank_span_singleton_le1 u); omega
    · obtain ⟨w0, hw0⟩ := exists_mulVec_ne_zero hB1
      let b := B₁ *ᵥ w0
      have hker_ne : LinearMap.ker A₀.mulVecLin ≠ ⊤ := fun htop => by
        obtain ⟨x, hx⟩ := exists_mulVec_ne_zero hA0
        exact hx (LinearMap.mem_ker.mp (htop.symm ▸ Submodule.mem_top : x ∈ _))
      have hsp_ne : Submodule.span K ({b} : Set (Fin m → K)) ≠ ⊤ := fun htop => by
        have h1 : finrank K (Submodule.span K ({b} : Set (Fin m → K))) ≤ 1 :=
          finrank_span_singleton_le1 (K := K) b
        rw [htop, finrank_top, Module.finrank_fin_fun] at h1; omega
      obtain ⟨u, hu_ker, hu_b⟩ := not_mem_two_proper_subspaces _ _ hker_ne hsp_ne
      refine ⟨u, hu_ker, w0, fun hb_u => hu_b ?_⟩
      rcases Submodule.mem_span_singleton.mp hb_u with ⟨c, hc⟩
      have hc0 : c ≠ 0 := fun h0 => hw0 (by rw [← hc, h0, zero_smul])
      exact Submodule.mem_span_singleton.mpr ⟨c⁻¹, by
        change c⁻¹ • (B₁ *ᵥ w0) = u; rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩
  have hu_ne : u ≠ 0 := fun h0 => hAu (by simp [h0])
  let a := A₀ *ᵥ u
  let S₁ : Submodule K (Fin m → K) :=
    (Submodule.span K ({u} : Set (Fin m → K))).comap B₁.mulVecLin
  let S₂ : Submodule K (Fin m → K) := Submodule.span K ({a} : Set (Fin m → K))
  have hS1_ne : S₁ ≠ ⊤ := fun htop => by
    obtain ⟨w', hw'⟩ := hB1_not
    exact hw' (htop.symm ▸ Submodule.mem_top : w' ∈ S₁)
  have hS2_ne : S₂ ≠ ⊤ := fun htop => by
    have h1 : finrank K S₂ ≤ 1 := finrank_span_singleton_le1 (K := K) a
    rw [htop, finrank_top, Module.finrank_fin_fun] at h1; omega
  obtain ⟨w₁, hw₁_S1, hw₁_S2⟩ := not_mem_two_proper_subspaces S₁ S₂ hS1_ne hS2_ne
  let y₁ := B₁ *ᵥ w₁
  have hy₁_not : y₁ ∉ Submodule.span K ({u} : Set (Fin m → K)) := hw₁_S1
  have huy1_li : LinearIndependent K ![u, y₁] :=
    li_two_of_not_smul hu_ne fun c hc => hy₁_not (Submodule.mem_span_singleton.mpr ⟨c, hc.symm⟩)
  have hwa_li : LinearIndependent K ![w₁, a] := by
    have ha_w : LinearIndependent K ![a, w₁] :=
      li_two_of_not_smul hAu fun c hc => hw₁_S2 (Submodule.mem_span_singleton.mpr ⟨c, hc.symm⟩)
    rw [Fintype.linearIndependent_iff]; intro g hg
    have h0 := Fintype.linearIndependent_iff.mp ha_w ![g 1, g 0] (by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg ⊢
      rw [add_comm]; exact hg)
    intro i; fin_cases i
    · exact h0 1
    · exact h0 0
  let y₀ := B₀ *ᵥ w₁
  let Uuy1 : Submodule K (Fin m → K) := Submodule.span K (Set.range ![u, y₁])
  have ⟨z, hz_li, htri_li⟩ : ∃ z : Fin m → K,
      LinearIndependent K ![u, z] ∧ LinearIndependent K ![u, y₀ - z, y₁] := by
    by_cases hy0_in : y₀ ∈ Uuy1
    · have ⟨z, hz_not⟩ : ∃ z : Fin m → K, z ∉ Uuy1 := by
        by_contra hall; push Not at hall
        have hdim : finrank K Uuy1 = 2 := by rw [finrank_span_eq_card huy1_li, Fintype.card_fin]
        rw [Submodule.eq_top_iff'.mpr hall, finrank_top, Module.finrank_fin_fun] at hdim; omega
      have hsub_not : y₀ - z ∉ Uuy1 := fun hm' =>
        hz_not (by simpa [sub_sub_cancel] using Uuy1.sub_mem hy0_in hm')
      refine ⟨z, li_two_of_not_smul hu_ne fun c hc => hz_not (by
        rw [hc]; exact Uuy1.smul_mem c (Submodule.subset_span ⟨0, rfl⟩)),
        li_three_of_snoc_mid huy1_li hsub_not⟩
    · refine ⟨y₁, huy1_li, ?_⟩
      have hsub_not : y₀ - y₁ ∉ Uuy1 := fun hm' =>
        hy0_in (by simpa [sub_add_cancel] using Uuy1.add_mem hm' (Submodule.subset_span ⟨1, rfl⟩))
      exact li_three_of_snoc_mid huy1_li hsub_not
  obtain ⟨Q, hQ⟩ := exists_unit_mapping_li (by omega : 2 ≤ m) ![w₁, a] ![u, z] hwa_li hz_li
  let P := Q⁻¹
  have hPu : P.1 *ᵥ u = w₁ := by
    have h0 : Q.1 *ᵥ w₁ = u := hQ 0
    rw [← h0, Matrix.mulVec_mulVec]; change ((Q⁻¹ * Q : Units _).1) *ᵥ w₁ = w₁; simp
  have hPinv_a : (P⁻¹).1 *ᵥ a = z := by
    change Q.1 *ᵥ a = z; exact hQ 1
  have hM0 : (B₀ * P.1 - (P⁻¹).1 * A₀) *ᵥ u = y₀ - z := by
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPu, hPinv_a]
  have hM1 : (B₁ * P.1 - (P⁻¹).1 * 0) *ᵥ u = y₁ := by
    rw [Matrix.mul_zero, sub_zero, ← Matrix.mulVec_mulVec, hPu]
  exact trace_inv_add_trace_codim2_of_li_transvection A₀ B₀ 0 B₁ P u (by rwa [hM0, hM1]) c₀ c₁

/-- **`[ADVANCE A.3 — UNIVERSAL CODIM-2 `(P⁻¹, P)` TRACE SURJECTIVITY ON `GL_m(K)` (`m ≥ 3`, EVERY FIELD `K`)]`:**
Over **EVERY** field `K` (including `𝔽₂` and `𝔽₄`) and **EVERY** `m ≥ 3`, for **ANY** two linearly
independent pairs `(A₀, B₀), (A₁, B₁) ∈ M_m(K)²`, the map `P ↦ (tr(A₀ P⁻¹ + B₀ P), tr(A₁ P⁻¹ + B₁ P))`
from `GL_m(K)` to `K²` is **SURJECTIVE**! -/
theorem trace_inv_add_trace_codim2_surjective_glm {K : Type*} [Field K] {m : ℕ} (hm : 3 ≤ m)
    (A₀ B₀ A₁ B₁ : Matrix (Fin m) (Fin m) K)
    (hli : LinearIndependent K ![(A₀, B₀), (A₁, B₁)])
    (c₀ c₁ : K) :
    ∃ P : Units (Matrix (Fin m) (Fin m) K),
      (A₀ * (P⁻¹).1 + B₀ * P.1).trace = c₀ ∧ (A₁ * (P⁻¹).1 + B₁ * P.1).trace = c₁ := by
  classical
  -- Helper: `tr(M * P) = matDot Mᵀ P`
  have htr_dot : ∀ M X : Matrix (Fin m) (Fin m) K, (M * X).trace = matDot Mᵀ X := fun M X => by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, matDot, Matrix.transpose_apply]
    rw [Finset.sum_comm]
  -- Branch 1: `A₀ = 0 ∧ A₁ = 0` ⇒ `glm_hits_codim_lt_m` on `B₀ᵀ, B₁ᵀ`!
  by_cases hA00 : A₀ = 0 ∧ A₁ = 0
  · rcases hA00 with ⟨rfl, rfl⟩
    have hBT_li : LinearIndependent K ![B₀ᵀ, B₁ᵀ] := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      refine Fintype.linearIndependent_iff.mp hli g ?_
      apply Prod.ext
      · simp
      · have ht := congrArg Matrix.transpose hg
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.transpose_add,
          Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.transpose_zero] at ht ⊢
        exact ht
    obtain ⟨P, hP⟩ := glm_hits_codim_lt_m m (by omega : 2 < m) ![B₀ᵀ, B₁ᵀ] hBT_li ![c₀, c₁]
    refine ⟨P, ?_, ?_⟩
    · simp only [Matrix.zero_mul, zero_add, htr_dot]; exact hP 0
    · simp only [Matrix.zero_mul, zero_add, htr_dot]; exact hP 1
  -- Branch 2: `B₀ = 0 ∧ B₁ = 0` ⇒ `glm_hits_codim_lt_m` on `A₀ᵀ, A₁ᵀ`, then invert!
  by_cases hB00 : B₀ = 0 ∧ B₁ = 0
  · rcases hB00 with ⟨rfl, rfl⟩
    have hAT_li : LinearIndependent K ![A₀ᵀ, A₁ᵀ] := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      refine Fintype.linearIndependent_iff.mp hli g ?_
      apply Prod.ext
      · have ht := congrArg Matrix.transpose hg
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.transpose_add,
          Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.transpose_zero] at ht ⊢
        exact ht
      · simp
    obtain ⟨Q, hQ⟩ := glm_hits_codim_lt_m m (by omega : 2 < m) ![A₀ᵀ, A₁ᵀ] hAT_li ![c₀, c₁]
    refine ⟨Q⁻¹, ?_, ?_⟩
    · simp only [Matrix.zero_mul, add_zero, inv_inv, htr_dot]; exact hQ 0
    · simp only [Matrix.zero_mul, add_zero, inv_inv, htr_dot]; exact hQ 1
  -- Branch 3: `A₀, A₁` LD ⇒ row-reduce to `(A*, B*), (0, B₁')` and call `branch3`!
  by_cases hA_li : LinearIndependent K ![A₀, A₁]
  · -- Branch 4: `B₀, B₁` LD ⇒ swap `(A, B)` via `P ↦ P⁻¹` and call `branch3`!
    by_cases hB_li : LinearIndependent K ![B₀, B₁]
    · -- Branch 5: BOTH `![A₀, A₁]` and `![B₀, B₁]` are LI!
      -- Subcase 5a: `∃ u, LI ![A₀ *ᵥ u, A₁ *ᵥ u]`
      by_cases h5a : ∃ u : Fin m → K, LinearIndependent K ![A₀ *ᵥ u, A₁ *ᵥ u]
      · obtain ⟨u, hu_li⟩ := h5a
        have hu_ne : u ≠ 0 := fun h0 =>
          one_ne_zero (Fintype.linearIndependent_iff.mp hu_li ![1, 0] (by simp [h0]) 0)
        let S_Au : Submodule K (Fin m → K) := Submodule.span K (Set.range ![A₀ *ᵥ u, A₁ *ᵥ u])
        have hSAu_dim : finrank K S_Au = 2 := by rw [finrank_span_eq_card hu_li, Fintype.card_fin]
        have ⟨w, hw_not⟩ : ∃ w : Fin m → K, w ∉ S_Au := by
          by_contra hall; push Not at hall
          rw [Submodule.eq_top_iff'.mpr hall, finrank_top, Module.finrank_fin_fun] at hSAu_dim; omega
        have hwA_li : LinearIndependent K ![w, A₀ *ᵥ u, A₁ *ᵥ u] :=
          li_three_of_snoc_head hu_li hw_not
        let U₁ := Submodule.span K ({u} : Set (Fin m → K))
        have hdimV : 2 ≤ finrank K ((Fin m → K) ⧸ U₁) := by
          have hq := Submodule.finrank_quotient_add_finrank U₁
          rw [Module.finrank_fin_fun, finrank_span_singleton hu_ne] at hq; omega
        obtain ⟨q₀, q₁, hq_li, hqs_li⟩ := exists_li_pair_shift_li hdimV (U₁.mkQ (B₀ *ᵥ w)) (U₁.mkQ (B₁ *ᵥ w))
        obtain ⟨z₀, hz₀⟩ := Submodule.mkQ_surjective U₁ q₀
        obtain ⟨z₁, hz₁⟩ := Submodule.mkQ_surjective U₁ q₁
        have huz_li : LinearIndependent K ![u, z₀, z₁] :=
          li_three_of_quotient_li hu_ne (by simpa [U₁, hz₀, hz₁] using hq_li)
        have hM_li : LinearIndependent K ![u, B₀ *ᵥ w - z₀, B₁ *ᵥ w - z₁] :=
          li_three_of_quotient_li hu_ne (by simpa [U₁, map_sub, hz₀, hz₁] using hqs_li)
        obtain ⟨Q, hQ⟩ := exists_unit_mapping_li hm ![w, A₀ *ᵥ u, A₁ *ᵥ u] ![u, z₀, z₁] hwA_li huz_li
        let P := Q⁻¹
        have hPu : P.1 *ᵥ u = w := by
          have h0 : Q.1 *ᵥ w = u := hQ 0
          rw [← h0, Matrix.mulVec_mulVec]; change ((Q⁻¹ * Q : Units _).1) *ᵥ w = w; simp
        have hPinv0 : (P⁻¹).1 *ᵥ (A₀ *ᵥ u) = z₀ := hQ 1
        have hPinv1 : (P⁻¹).1 *ᵥ (A₁ *ᵥ u) = z₁ := hQ 2
        have hM0 : (B₀ * P.1 - (P⁻¹).1 * A₀) *ᵥ u = B₀ *ᵥ w - z₀ := by
          rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPu, hPinv0]
        have hM1 : (B₁ * P.1 - (P⁻¹).1 * A₁) *ᵥ u = B₁ *ᵥ w - z₁ := by
          rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPu, hPinv1]
        exact trace_inv_add_trace_codim2_of_li_transvection A₀ B₀ A₁ B₁ P u (by rwa [hM0, hM1]) c₀ c₁
      -- Subcase 5b: `∃ w, LI ![B₀ *ᵥ w, B₁ *ᵥ w]` (exact `P ↦ P⁻¹` symmetry to 5a!)
      by_cases h5b : ∃ w : Fin m → K, LinearIndependent K ![B₀ *ᵥ w, B₁ *ᵥ w]
      · obtain ⟨w, hw_li⟩ := h5b
        have hw_ne : w ≠ 0 := fun h0 =>
          one_ne_zero (Fintype.linearIndependent_iff.mp hw_li ![1, 0] (by simp [h0]) 0)
        let S_Bw : Submodule K (Fin m → K) := Submodule.span K (Set.range ![B₀ *ᵥ w, B₁ *ᵥ w])
        have hSBw_dim : finrank K S_Bw = 2 := by rw [finrank_span_eq_card hw_li, Fintype.card_fin]
        have ⟨u, hu_not⟩ : ∃ u : Fin m → K, u ∉ S_Bw := by
          by_contra hall; push Not at hall
          rw [Submodule.eq_top_iff'.mpr hall, finrank_top, Module.finrank_fin_fun] at hSBw_dim; omega
        have huB_li : LinearIndependent K ![u, B₀ *ᵥ w, B₁ *ᵥ w] :=
          li_three_of_snoc_head hw_li hu_not
        let W₁ := Submodule.span K ({w} : Set (Fin m → K))
        have hdimV : 2 ≤ finrank K ((Fin m → K) ⧸ W₁) := by
          have hq := Submodule.finrank_quotient_add_finrank W₁
          rw [Module.finrank_fin_fun, finrank_span_singleton hw_ne] at hq; omega
        obtain ⟨q₀, q₁, hq_li, hqs_li⟩ := exists_li_pair_shift_li hdimV (W₁.mkQ (A₀ *ᵥ u)) (W₁.mkQ (A₁ *ᵥ u))
        obtain ⟨z₀, hz₀⟩ := Submodule.mkQ_surjective W₁ q₀
        obtain ⟨z₁, hz₁⟩ := Submodule.mkQ_surjective W₁ q₁
        have hwz_li : LinearIndependent K ![w, z₀, z₁] :=
          li_three_of_quotient_li hw_ne (by simpa [W₁, hz₀, hz₁] using hq_li)
        have hM_li : LinearIndependent K ![w, A₀ *ᵥ u - z₀, A₁ *ᵥ u - z₁] :=
          li_three_of_quotient_li hw_ne (by simpa [W₁, map_sub, hz₀, hz₁] using hqs_li)
        obtain ⟨Q, hQ⟩ := exists_unit_mapping_li hm ![u, B₀ *ᵥ w, B₁ *ᵥ w] ![w, z₀, z₁] huB_li hwz_li
        let R := Q⁻¹
        have hRw : R.1 *ᵥ w = u := by
          have h0 : Q.1 *ᵥ u = w := hQ 0
          rw [← h0, Matrix.mulVec_mulVec]; change ((Q⁻¹ * Q : Units _).1) *ᵥ u = u; simp
        have hRinv0 : (R⁻¹).1 *ᵥ (B₀ *ᵥ w) = z₀ := hQ 1
        have hRinv1 : (R⁻¹).1 *ᵥ (B₁ *ᵥ w) = z₁ := hQ 2
        have hM0 : (A₀ * R.1 - (R⁻¹).1 * B₀) *ᵥ w = A₀ *ᵥ u - z₀ := by
          rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hRw, hRinv0]
        have hM1 : (A₁ * R.1 - (R⁻¹).1 * B₁) *ᵥ w = A₁ *ᵥ u - z₁ := by
          rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hRw, hRinv1]
        obtain ⟨P', hP'0, hP'1⟩ :=
          trace_inv_add_trace_codim2_of_li_transvection B₀ A₀ B₁ A₁ R w (by rwa [hM0, hM1]) c₀ c₁
        exact ⟨P'⁻¹, by simpa [add_comm] using hP'0, by simpa [add_comm] using hP'1⟩
      -- Subcase 5c: BOTH `(A₀, A₁)` and `(B₀, B₁)` are 1-row!
      · push Not at h5a h5b
        obtain ⟨a, w₀, w₁, ha_ne, hw_li, hA0_eq, hA1_eq⟩ := rank_one_rigidity_pair A₀ A₁ hA_li h5a
        obtain ⟨b, z₀, z₁, hb_ne, hz_li, hB0_eq, hB1_eq⟩ := rank_one_rigidity_pair B₀ B₁ hB_li h5b
        -- Helper: pick `x ∉ span {v}` with `f₀ · x = r₀, f₁ · x = r₁` whenever `(r₀, r₁) ≠ (0, 0)` and `f₀, f₁` LI!
        have hpick : ∀ (f₀ f₁ v : Fin m → K) (r₀ r₁ : K), LinearIndependent K ![f₀, f₁] →
            (r₀ ≠ 0 ∨ r₁ ≠ 0) → ∃ x : Fin m → K,
              dotProduct f₀ x = r₀ ∧ dotProduct f₁ x = r₁ ∧ x ∉ Submodule.span K ({v} : Set (Fin m → K)) := by
          intro f₀ f₁ v r₀ r₁ hf_li hr_ne
          obtain ⟨x₀, hx₀⟩ := dot_surj_of_li ![f₀, f₁] hf_li ![r₀, r₁]
          have hker_pos : 0 < finrank K (LinearMap.ker (dotLin ![f₀, f₁])) := by
            have hrn := LinearMap.finrank_range_add_finrank_ker (dotLin ![f₀, f₁])
            have hle : finrank K (LinearMap.range (dotLin ![f₀, f₁])) ≤ 2 := by
              have h1 := Submodule.finrank_le (LinearMap.range (dotLin ![f₀, f₁]))
              simpa using h1
            rw [Module.finrank_fin_fun] at hrn; omega
          have ⟨d, hd_ker, hd_ne⟩ : ∃ d ∈ LinearMap.ker (dotLin ![f₀, f₁]), d ≠ 0 := by
            by_contra hall; push Not at hall
            have hbot : LinearMap.ker (dotLin ![f₀, f₁]) = ⊥ :=
              (Submodule.eq_bot_iff _).mpr fun d hd => hall d hd
            rw [hbot, finrank_bot] at hker_pos; omega
          have hd0 : dotProduct f₀ d = 0 := congrFun hd_ker 0
          have hd1 : dotProduct f₁ d = 0 := congrFun hd_ker 1
          have hx0_0 : dotProduct f₀ x₀ = r₀ := hx₀ 0
          have hx0_1 : dotProduct f₁ x₀ = r₁ := hx₀ 1
          by_cases hx0_in : x₀ ∈ Submodule.span K ({v} : Set (Fin m → K))
          · refine ⟨x₀ + d, by rw [dotProduct_add, hx0_0, hd0, add_zero],
              by rw [dotProduct_add, hx0_1, hd1, add_zero], fun hxd_in => ?_⟩
            rcases Submodule.mem_span_singleton.mp hx0_in with ⟨c₁, hc₁⟩
            rcases Submodule.mem_span_singleton.mp hxd_in with ⟨c₂, hc₂⟩
            have hd_v : d = (c₂ - c₁) • v := by rw [sub_smul, hc₂, hc₁]; abel
            have hc21 : c₂ - c₁ ≠ 0 := fun h0 => hd_ne (by rw [hd_v, h0, zero_smul])
            have hv0 : dotProduct f₀ v = 0 := by
              have := hd0; rw [hd_v, dotProduct_smul, smul_eq_mul] at this
              exact (mul_eq_zero.mp this).resolve_left hc21
            have hv1 : dotProduct f₁ v = 0 := by
              have := hd1; rw [hd_v, dotProduct_smul, smul_eq_mul] at this
              exact (mul_eq_zero.mp this).resolve_left hc21
            rcases hr_ne with hr0 | hr1
            · apply hr0; have := hx0_0; rw [← hc₁, dotProduct_smul, smul_eq_mul, hv0, mul_zero] at this
              exact this.symm
            · apply hr1; have := hx0_1; rw [← hc₁, dotProduct_smul, smul_eq_mul, hv1, mul_zero] at this
              exact this.symm
          · exact ⟨x₀, hx0_0, hx0_1, hx0_in⟩
        obtain ⟨u, hu0, hu1, hu_not_b⟩ := hpick w₀ w₁ b 1 0 hw_li (Or.inl one_ne_zero)
        obtain ⟨w, hw0, hw1, hw_not_a⟩ := hpick z₀ z₁ a 0 1 hz_li (Or.inr one_ne_zero)
        have hub_li : LinearIndependent K ![u, b] := by
          have hbu : LinearIndependent K ![b, u] :=
            li_two_of_not_smul hb_ne fun c hc => hu_not_b (Submodule.mem_span_singleton.mpr ⟨c, hc.symm⟩)
          rw [Fintype.linearIndependent_iff]; intro g hg
          have h0 := Fintype.linearIndependent_iff.mp hbu ![g 1, g 0] (by
            simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg ⊢
            rw [add_comm]; exact hg)
          intro i; fin_cases i
          · exact h0 1
          · exact h0 0
        have hwa_li : LinearIndependent K ![w, a] := by
          have haw : LinearIndependent K ![a, w] :=
            li_two_of_not_smul ha_ne fun c hc => hw_not_a (Submodule.mem_span_singleton.mpr ⟨c, hc.symm⟩)
          rw [Fintype.linearIndependent_iff]; intro g hg
          have h0 := Fintype.linearIndependent_iff.mp haw ![g 1, g 0] (by
            simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg ⊢
            rw [add_comm]; exact hg)
          intro i; fin_cases i
          · exact h0 1
          · exact h0 0
        let Sub_ub : Submodule K (Fin m → K) := Submodule.span K (Set.range ![u, b])
        have ⟨y, hy_not⟩ : ∃ y : Fin m → K, y ∉ Sub_ub := by
          by_contra hall; push Not at hall
          have hdim : finrank K Sub_ub = 2 := by rw [finrank_span_eq_card hub_li, Fintype.card_fin]
          rw [Submodule.eq_top_iff'.mpr hall, finrank_top, Module.finrank_fin_fun] at hdim; omega
        have hu_ne : u ≠ 0 := fun h0 => hu_not_b (h0 ▸ Submodule.zero_mem _)
        have huy_li : LinearIndependent K ![u, y] :=
          li_two_of_not_smul hu_ne fun c hc => hy_not (by
            rw [hc]; exact Sub_ub.smul_mem c (Submodule.subset_span ⟨0, rfl⟩))
        have htri_li : LinearIndependent K ![u, -y, b] := by
          have hmid := li_three_of_snoc_mid hub_li hy_not
          rw [Fintype.linearIndependent_iff]; intro g hg
          have h0 := Fintype.linearIndependent_iff.mp hmid ![g 0, -g 1, g 2] (by
            rw [Fin.sum_univ_three] at hg ⊢
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.head_cons, Matrix.tail_cons, smul_neg, neg_smul] at hg ⊢
            exact hg)
          intro i; fin_cases i
          · exact h0 0
          · exact neg_eq_zero.mp (h0 1)
          · exact h0 2
        obtain ⟨Q, hQ⟩ := exists_unit_mapping_li (by omega : 2 ≤ m) ![w, a] ![u, y] hwa_li huy_li
        let P := Q⁻¹
        have hPu : P.1 *ᵥ u = w := by
          have h0 : Q.1 *ᵥ w = u := hQ 0
          rw [← h0, Matrix.mulVec_mulVec]; change ((Q⁻¹ * Q : Units _).1) *ᵥ w = w; simp
        have hPinv_a : (P⁻¹).1 *ᵥ a = y := hQ 1
        have hmul_rank1 : ∀ (p q v : Fin m → K),
            Matrix.of (fun i j => p i * q j) *ᵥ v = dotProduct q v • p := fun p q v => funext fun i => by
          simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => by ring
        have hM0 : (B₀ * P.1 - (P⁻¹).1 * A₀) *ᵥ u = -y := by
          rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPu,
            hA0_eq, hB0_eq, hmul_rank1, hmul_rank1, hw0, hu0, zero_smul, one_smul, hPinv_a, zero_sub]
        have hM1 : (B₁ * P.1 - (P⁻¹).1 * A₁) *ᵥ u = b := by
          rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPu,
            hA1_eq, hB1_eq, hmul_rank1, hmul_rank1, hw1, hu1, one_smul, zero_smul, Matrix.mulVec_zero, sub_zero]
        exact trace_inv_add_trace_codim2_of_li_transvection A₀ B₀ A₁ B₁ P u (by rwa [hM0, hM1]) c₀ c₁
    · -- Branch 4: `B₀, B₁` LD, not both 0 ⇒ reduce to `branch3` via `P ↦ P⁻¹`!
      by_cases hB0 : B₀ = 0
      · have hB1_ne : B₁ ≠ 0 := fun h1 => hB00 ⟨hB0, h1⟩
        have hA0_ne : A₀ ≠ 0 := fun h0 =>
          one_ne_zero (Fintype.linearIndependent_iff.mp hli ![1, 0] (by simp [h0, hB0]) 0)
        obtain ⟨Q, hQ0, hQ1⟩ := trace_inv_add_trace_codim2_branch3 hm B₁ A₁ A₀ hB1_ne hA0_ne c₁ c₀
        refine ⟨Q⁻¹, ?_, ?_⟩
        · simp only [hB0, Matrix.zero_mul, add_zero, inv_inv]; simpa using hQ1
        · simp only [inv_inv]; rw [add_comm]; exact hQ0
      · have ⟨lam, hlam⟩ : ∃ lam : K, B₁ = lam • B₀ := by
          by_contra hall; push Not at hall; exact hB_li (li_two_of_not_smul hB0 hall)
        have hA1'_ne : A₁ - lam • A₀ ≠ 0 := fun h0 =>
          one_ne_zero (Fintype.linearIndependent_iff.mp hli ![-lam, 1] (by
            rw [Fin.sum_univ_two]; apply Prod.ext
            · change (-lam) • A₀ + (1 : K) • A₁ = 0
              rw [neg_smul, one_smul, ← sub_eq_neg_add]; exact h0
            · change (-lam) • B₀ + (1 : K) • B₁ = 0
              rw [neg_smul, one_smul, hlam, neg_add_cancel]) 1)
        obtain ⟨Q, hQ0, hQ1⟩ := trace_inv_add_trace_codim2_branch3 hm B₀ A₀ (A₁ - lam • A₀) hB0 hA1'_ne c₀ (c₁ - lam * c₀)
        refine ⟨Q⁻¹, ?_, ?_⟩
        · simp only [inv_inv]; rw [add_comm]; exact hQ0
        · simp only [inv_inv, hlam, Matrix.smul_mul]
          have h1 : (A₀ * Q.1 + B₀ * (Q⁻¹).1).trace = c₀ := by rw [add_comm]; exact hQ0
          have h2 : ((A₁ - lam • A₀) * Q.1).trace = c₁ - lam * c₀ := by simpa using hQ1
          rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul] at h2
          rw [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
          rw [Matrix.trace_add] at h1
          linear_combination h2 + lam * h1
  · -- Branch 3: `A₀, A₁` LD, not both 0 ⇒ reduce directly to `branch3`!
    by_cases hA0 : A₀ = 0
    · have hA1_ne : A₁ ≠ 0 := fun h1 => hA00 ⟨hA0, h1⟩
      have hB0_ne : B₀ ≠ 0 := fun h0 =>
        one_ne_zero (Fintype.linearIndependent_iff.mp hli ![1, 0] (by simp [hA0, h0]) 0)
      obtain ⟨P, hP1, hP0⟩ := trace_inv_add_trace_codim2_branch3 hm A₁ B₁ B₀ hA1_ne hB0_ne c₁ c₀
      exact ⟨P, by simpa [hA0] using hP0, hP1⟩
    · have ⟨lam, hlam⟩ : ∃ lam : K, A₁ = lam • A₀ := by
        by_contra hall; push Not at hall; exact hA_li (li_two_of_not_smul hA0 hall)
      have hB1'_ne : B₁ - lam • B₀ ≠ 0 := fun h0 =>
        one_ne_zero (Fintype.linearIndependent_iff.mp hli ![-lam, 1] (by
          rw [Fin.sum_univ_two]; apply Prod.ext
          · change (-lam) • A₀ + (1 : K) • A₁ = 0
            rw [neg_smul, one_smul, hlam, neg_add_cancel]
          · change (-lam) • B₀ + (1 : K) • B₁ = 0
            rw [neg_smul, one_smul, ← sub_eq_neg_add]; exact h0) 1)
      obtain ⟨P, hP0, hP1⟩ := trace_inv_add_trace_codim2_branch3 hm A₀ B₀ (B₁ - lam • B₀) hA0 hB1'_ne c₀ (c₁ - lam * c₀)
      refine ⟨P, hP0, ?_⟩
      have h2 : ((B₁ - lam • B₀) * P.1).trace = c₁ - lam * c₀ := by simpa using hP1
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul] at h2
      rw [hlam, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
      rw [Matrix.trace_add] at hP0
      linear_combination h2 + lam * hP0

/-- Direct codim-1 corollary (`m ≥ 3`, EVERY field `K`). -/
private lemma trace_inv_add_trace_surjective_glm {K : Type*} [Field K] {m : ℕ} (hm : 3 ≤ m)
    (A B : Matrix (Fin m) (Fin m) K) (hAB : A ≠ 0 ∨ B ≠ 0) (c : K) :
    ∃ P : Units (Matrix (Fin m) (Fin m) K), (A * (P⁻¹).1 + B * P.1).trace = c := by
  -- Pick any pair `(A₁, B₁)` outside `span {(A, B)}`!
  have hAB_ne : (A, B) ≠ (0, 0) := fun h => by
    rcases hAB with hA | hB
    · exact hA (congrArg Prod.fst h)
    · exact hB (congrArg Prod.snd h)
  have ⟨p, hp_not⟩ : ∃ p : Matrix (Fin m) (Fin m) K × Matrix (Fin m) (Fin m) K,
      p ∉ Submodule.span K ({(A, B)} : Set _) := by
    by_contra hall; push Not at hall
    have h1 := finrank_span_singleton_le1 (K := K) (A, B)
    rw [Submodule.eq_top_iff'.mpr hall, finrank_top, Module.finrank_prod, Module.finrank_matrix] at h1
    simp only [Fintype.card_fin, Module.finrank_self, mul_one] at h1; nlinarith
  have hli : LinearIndependent K ![(A, B), (p.1, p.2)] :=
    li_two_of_not_smul hAB_ne fun k hk => hp_not (Submodule.mem_span_singleton.mpr ⟨k, hk.symm⟩)
  obtain ⟨P, hP, _⟩ := trace_inv_add_trace_codim2_surjective_glm hm A B p.1 p.2 hli c 0
  exact ⟨P, hP⟩

lemma matmul_mm_codim1_surjective {K : Type*} [Field K] {m : ℕ} (hm : 3 ≤ m)
    (A B T : Matrix (Fin m) (Fin m) K) (hAB : A ≠ 0 ∨ B ≠ 0) (c : K) :
    ∃ X Y : Matrix (Fin m) (Fin m) K, X * Yᵀ = T ∧ matDot A X + matDot B Y = c := by
  have htr_dot : ∀ M X : Matrix (Fin m) (Fin m) K, (M * X).trace = matDot Mᵀ X := fun M X => by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, matDot, Matrix.transpose_apply]
    rw [Finset.sum_comm]
  by_cases h1 : (T * B) ≠ 0 ∨ Aᵀ ≠ 0
  · obtain ⟨P, hP⟩ := trace_inv_add_trace_surjective_glm hm (T * B) Aᵀ h1 c
    refine ⟨P.1, ((P⁻¹).1 * T)ᵀ, ?_, ?_⟩
    · rw [Matrix.transpose_transpose, ← Matrix.mul_assoc, P.mul_inv, Matrix.one_mul]
    · have hBY : matDot B ((P⁻¹).1 * T)ᵀ = ((T * B) * (P⁻¹).1).trace := by
        rw [matDot_transpose, matDot_mul_right, ← Matrix.transpose_mul, ← htr_dot]
      have hAX : matDot A P.1 = (Aᵀ * P.1).trace := by rw [htr_dot, Matrix.transpose_transpose]
      rw [hAX, hBY, ← Matrix.trace_add, add_comm]; exact hP
  · push Not at h1
    have hA0 : A = 0 := by rw [← Matrix.transpose_transpose A, h1.2, Matrix.transpose_zero]
    have hBne : B ≠ 0 := hAB.resolve_left (not_not.mpr hA0)
    obtain ⟨P, hP⟩ := glm_hits_codim_lt_m m (by omega : 1 < m) ![B] (li_singleton hBne) ![c]
    refine ⟨T * ((P⁻¹).1)ᵀ, P.1, ?_, ?_⟩
    · rw [Matrix.mul_assoc, ← Matrix.transpose_mul, P.mul_inv, Matrix.transpose_one, Matrix.mul_one]
    · rw [hA0, matDot_zero_left, zero_add]; exact hP 0

/-- **`[ADVANCE A.4 — UNIVERSAL SQUARE CODIM-2 INVERTIBLE-TARGET SURJECTIVITY (`m ≥ 3`, EVERY FIELD `K`)]`:**
Over **EVERY** field `K` and **EVERY** `m ≥ 3`, EVERY codimension-2 affine sheet in `M_m(K)²` hits
EVERY invertible target `T ∈ GL_m(K)` under `(X, Y) ↦ X * Yᵀ`! -/
theorem matmul_mm_codim2_surjective_of_isUnit {K : Type*} [Field K] {m : ℕ} (hm : 3 ≤ m)
    (A₀ B₀ A₁ B₁ : Matrix (Fin m) (Fin m) K) (T : Units (Matrix (Fin m) (Fin m) K))
    (hli : LinearIndependent K ![(A₀, B₀), (A₁, B₁)])
    (c₀ c₁ : K) :
    ∃ X Y : Matrix (Fin m) (Fin m) K, X * Yᵀ = T.1 ∧
      matDot A₀ X + matDot B₀ Y = c₀ ∧ matDot A₁ X + matDot B₁ Y = c₁ := by
  have htr_dot : ∀ M X : Matrix (Fin m) (Fin m) K, (M * X).trace = matDot Mᵀ X := fun M X => by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, matDot, Matrix.transpose_apply]
    rw [Finset.sum_comm]
  have hli' : LinearIndependent K ![(T.1 * B₀, A₀ᵀ), (T.1 * B₁, A₁ᵀ)] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    refine Fintype.linearIndependent_iff.mp hli g ?_
    have hfst := congrArg Prod.fst hg
    have hsnd := congrArg Prod.snd hg
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, Prod.fst_zero, Prod.snd_zero] at hfst hsnd
    apply Prod.ext
    · have ht := congrArg Matrix.transpose hsnd
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.fst_add,
        Prod.smul_fst, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_transpose,
        Matrix.transpose_zero] at ht ⊢
      exact ht
    · have hm' := congrArg ((T⁻¹).1 * ·) hfst
      simp only [Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc,
        show (T⁻¹).1 * T.1 = 1 from T.inv_mul, Matrix.one_mul, Matrix.mul_zero] at hm'
      simpa [Fin.sum_univ_two] using hm'
  obtain ⟨P, hP0, hP1⟩ := trace_inv_add_trace_codim2_surjective_glm hm (T.1 * B₀) A₀ᵀ (T.1 * B₁) A₁ᵀ hli' c₀ c₁
  refine ⟨P.1, ((P⁻¹).1 * T.1)ᵀ, ?_, ?_, ?_⟩
  · rw [Matrix.transpose_transpose, ← Matrix.mul_assoc, P.mul_inv, Matrix.one_mul]
  · have hBY : matDot B₀ ((P⁻¹).1 * T.1)ᵀ = ((T.1 * B₀) * (P⁻¹).1).trace := by
      rw [matDot_transpose, matDot_mul_right, ← Matrix.transpose_mul, ← htr_dot]
    have hAX : matDot A₀ P.1 = (A₀ᵀ * P.1).trace := by rw [htr_dot, Matrix.transpose_transpose]
    rw [hAX, hBY, ← Matrix.trace_add, add_comm]; exact hP0
  · have hBY : matDot B₁ ((P⁻¹).1 * T.1)ᵀ = ((T.1 * B₁) * (P⁻¹).1).trace := by
      rw [matDot_transpose, matDot_mul_right, ← Matrix.transpose_mul, ← htr_dot]
    have hAX : matDot A₁ P.1 = (A₁ᵀ * P.1).trace := by rw [htr_dot, Matrix.transpose_transpose]
    rw [hAX, hBY, ← Matrix.trace_add, add_comm]; exact hP1

/-- Standard `GL_m × GL_m` rank normal form: for ANY `T ∈ M_m(K)` with `r = finrank range(T)`,
there exist `L, R ∈ GL_m(K)` such that `L * T * Rᵀ = diag(I_r, 0_{m - r})`. -/
lemma exists_diag_normal_form {K : Type*} [Field K] {m : ℕ} (T : Matrix (Fin m) (Fin m) K) :
    ∃ (L R : Units (Matrix (Fin m) (Fin m) K)),
      L.1 * T * R.1ᵀ = Matrix.of (fun i j => if i = j ∧ i.1 < finrank K (LinearMap.range T.mulVecLin) then 1 else 0) := by
  classical
  let r := finrank K (LinearMap.range T.mulVecLin)
  let s := finrank K (LinearMap.ker T.mulVecLin)
  have hrs : r + s = m := by
    have h := LinearMap.finrank_range_add_finrank_ker T.mulVecLin
    rw [Module.finrank_fin_fun] at h; exact h
  let BR := Module.finBasis K (LinearMap.range T.mulVecLin)
  let BK := Module.finBasis K (LinearMap.ker T.mulVecLin)
  choose pre hpre using fun i : Fin r => (BR i).2
  let xcol : Fin m → (Fin m → K) := fun j =>
    if hj : j.1 < r then pre ⟨j.1, hj⟩ else (BK ⟨j.1 - r, by omega⟩).1
  have hxcol_li : LinearIndependent K xcol := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hT0 : T *ᵥ (∑ j : Fin m, g j • xcol j) = 0 := by rw [hg, Matrix.mulVec_zero]
    rw [Matrix.mulVec_sum] at hT0
    have hsumR : ∑ i : Fin r, g ⟨i.1, by omega⟩ • BR i = 0 := by
      apply Subtype.ext; rw [Submodule.coe_sum, ZeroMemClass.coe_zero, ← hT0]; symm
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin m => j.1 < r)]
      have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin m => ¬ j.1 < r), T *ᵥ (g j • xcol j) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have hge : ¬ j.1 < r := (Finset.mem_filter.mp hj).2
          rw [Matrix.mulVec_smul]; simp only [xcol, hge, ↓reduceDIte]
          have hker : T *ᵥ (BK ⟨j.1 - r, by omega⟩).1 = 0 := (BK ⟨j.1 - r, by omega⟩).2
          rw [hker, smul_zero]
      rw [h2, add_zero]; symm
      refine Finset.sum_nbij (fun i : Fin r => (⟨i.1, by omega⟩ : Fin m))
        (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
        (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j hj => ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun i _ => by
          rw [Matrix.mulVec_smul]; simp only [xcol, i.isLt, ↓reduceDIte]
          change g ⟨i.1, by omega⟩ • (BR i).1 = g ⟨i.1, by omega⟩ • (T.mulVecLin (pre i))
          rw [hpre i])
    have hg_top : ∀ i : Fin r, g ⟨i.1, by omega⟩ = 0 :=
      Fintype.linearIndependent_iff.mp BR.linearIndependent _ hsumR
    have hsumK : ∑ i : Fin s, g ⟨r + i.1, by omega⟩ • BK i = 0 := by
      apply Subtype.ext; rw [Submodule.coe_sum, ZeroMemClass.coe_zero, ← hg]; symm
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin m => j.1 < r)]
      have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < r), g j • xcol j = 0 :=
        Finset.sum_eq_zero fun j hj => by
          rw [hg_top ⟨j.1, (Finset.mem_filter.mp hj).2⟩, zero_smul]
      rw [h1, zero_add]; symm
      refine Finset.sum_nbij (fun i : Fin s => (⟨r + i.1, by omega⟩ : Fin m))
        (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
        (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun j hj => by
          have hge : ¬ j.1 < r := (Finset.mem_filter.mp hj).2
          exact ⟨⟨j.1 - r, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
        (fun i _ => by
          have hnot : ¬ r + i.1 < r := by omega
          have hsub : r + i.1 - r = i.1 := by omega
          simp only [xcol, hnot, ↓reduceDIte, hsub, Fin.eta]; rfl)
    have hg_bot : ∀ i : Fin s, g ⟨r + i.1, by omega⟩ = 0 :=
      Fintype.linearIndependent_iff.mp BK.linearIndependent _ hsumK
    intro j
    by_cases hj : j.1 < r
    · exact hg_top ⟨j.1, hj⟩
    · have hjeq : (⟨r + (j.1 - r), by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
      rw [← hjeq]; exact hg_bot ⟨j.1 - r, by omega⟩
  obtain ⟨R, hR⟩ := exists_unit_first_rows (le_refl m) xcol hxcol_li
  have hBR_li : LinearIndependent K (fun i : Fin r => (BR i).1) := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    exact Fintype.linearIndependent_iff.mp BR.linearIndependent g (Subtype.ext (by simpa using hg))
  obtain ⟨LinvT, hLinvT⟩ := exists_unit_first_rows (by omega : r ≤ m) (fun i : Fin r => (BR i).1) hBR_li
  let Linv : Units (Matrix (Fin m) (Fin m) K) :=
    ((Matrix.isUnit_iff_isUnit_det LinvT.1ᵀ).mpr (by
      rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det LinvT.1).mp LinvT.isUnit)).unit
  refine ⟨Linv⁻¹, R, ?_⟩
  -- Check `(Linv⁻¹ * T * Rᵀ) *ᵥ e_j = if j < r then e_j else 0`!
  have hcol_R : ∀ j : Fin m, R.1ᵀ *ᵥ Pi.single j (1 : K) = xcol j := fun j => funext fun l => by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [Finset.sum_eq_single j]
    · simp only [Pi.single_eq_same, mul_one]; exact congrFun (hR j) l
    · intro t _ ht; simp [Pi.single_eq_of_ne ht]
    · intro hm'; exact absurd (Finset.mem_univ j) hm'
  have hcol_L : ∀ i : Fin r, Linv.1 *ᵥ Pi.single (⟨i.1, by omega⟩ : Fin m) (1 : K) = (BR i).1 := fun i => funext fun l => by
    simp only [Linv, IsUnit.unit_spec, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [Finset.sum_eq_single ⟨i.1, by omega⟩]
    · simp only [Pi.single_eq_same, mul_one]; exact congrFun (hLinvT i) l
    · intro t _ ht; simp [Pi.single_eq_of_ne ht]
    · intro hm'; exact absurd (Finset.mem_univ _) hm'
  ext i j
  have hv : ((Linv⁻¹).1 * T * R.1ᵀ) *ᵥ Pi.single j (1 : K) =
      if j.1 < r then Pi.single j (1 : K) else 0 := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hcol_R j]
    by_cases hj : j.1 < r
    · simp only [xcol, hj, ↓reduceDIte]
      have hTpre : T *ᵥ pre ⟨j.1, hj⟩ = (BR ⟨j.1, hj⟩).1 := hpre ⟨j.1, hj⟩
      rw [hTpre, ← hcol_L ⟨j.1, hj⟩, Matrix.mulVec_mulVec]
      have hinv : (Linv⁻¹).1 * Linv.1 = 1 := Linv.inv_mul
      rw [hinv, Matrix.one_mulVec]; simp [Fin.eta]
    · simp only [xcol, hj, ↓reduceDIte, ↓reduceIte]
      have hker : T *ᵥ (BK ⟨j.1 - r, by omega⟩).1 = 0 := (BK ⟨j.1 - r, by omega⟩).2
      rw [hker, Matrix.mulVec_zero]
  have hij := congrFun hv i
  have hlhs : (((Linv⁻¹).1 * T * R.1ᵀ) *ᵥ Pi.single j (1 : K)) i = ((Linv⁻¹).1 * T * R.1ᵀ) i j := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single j]
    · simp
    · intro t _ ht; simp [Pi.single_eq_of_ne ht]
    · intro hm'; exact absurd (Finset.mem_univ j) hm'
  rw [hlhs] at hij; rw [hij]
  by_cases hj : j.1 < r
  · simp only [hj, ↓reduceIte, Matrix.of_apply, Pi.single_apply]
    by_cases hij' : i = j
    · subst hij'; have hj' : i.1 < finrank K (LinearMap.range T.mulVecLin) := hj; simp [hj']
    · simp [hij']
  · simp only [hj, ↓reduceIte, Pi.zero_apply, Matrix.of_apply]
    by_cases hij' : i = j
    · subst hij'; have hj' : ¬ i.1 < finrank K (LinearMap.range T.mulVecLin) := hj; simp [hj']
    · simp [hij']

/-- Universal dual-orthogonal block lemma (`v · z = 0`, `r₀ + 2 ≤ b`): builds `E_X, E_Y ∈ K^{r₀ × b}`
with `E_X * E_Yᵀ = 1`, `E_X *ᵥ z = 0`, and `E_Y *ᵥ v = 0`! -/
lemma exists_dual_orth_block {K : Type*} [Field K] {r₀ b : ℕ}
    (hrb : r₀ + 2 ≤ b) (v z : Fin b → K) :
    ∃ E_X E_Y : Matrix (Fin r₀) (Fin b) K,
      E_X * E_Yᵀ = 1 ∧ (∀ i : Fin r₀, dotProduct (E_X i) z = 0) ∧
      (∀ i : Fin r₀, dotProduct (E_Y i) v = 0) := by
  classical
  let Wx : Submodule K (Fin b → K) := LinearMap.ker (dotLin ![z])
  have hWx_dim : b - 1 ≤ finrank K Wx := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (dotLin ![z])
    have hle : finrank K (LinearMap.range (dotLin ![z])) ≤ 1 := by
      have h1 := Submodule.finrank_le (LinearMap.range (dotLin ![z])); simpa using h1
    rw [Module.finrank_fin_fun] at hrn; dsimp only [Wx]; omega
  let Vv : Submodule K (Fin b → K) := Submodule.span K ({v} : Set (Fin b → K))
  obtain ⟨C0, hC0⟩ := Submodule.exists_isCompl Vv
  have hC0_dim : b - 1 ≤ finrank K C0 := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq Vv C0
    rw [hC0.sup_eq_top, hC0.inf_eq_bot, finrank_top, finrank_bot, add_zero, Module.finrank_fin_fun] at hsum
    have hVv_le : finrank K Vv ≤ 1 := finrank_span_singleton_le1 v
    omega
  let C : Submodule K (Fin b → K) := Wx ⊓ C0
  have hC_dim : r₀ ≤ finrank K C := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq Wx C0
    have hsup : finrank K (Wx ⊔ C0 : Submodule K (Fin b → K)) ≤ b := by
      have h1 := Submodule.finrank_le (Wx ⊔ C0); simpa using h1
    dsimp only [C]; omega
  let BC := Module.finBasis K C
  let e : Fin r₀ → (Fin b → K) := fun i => (BC ⟨i.1, by omega⟩).1
  have he_li : LinearIndependent K e := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hC0' : ∑ i : Fin r₀, g i • BC ⟨i.1, by omega⟩ = 0 :=
      Subtype.ext (by simpa [e] using hg)
    have hliC : LinearIndependent K (fun i : Fin r₀ => BC ⟨i.1, by omega⟩) :=
      BC.linearIndependent.comp (fun i : Fin r₀ => ⟨i.1, by omega⟩)
        (fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    exact Fintype.linearIndependent_iff.mp hliC g hC0'
  have he_z : ∀ i : Fin r₀, dotProduct (e i) z = 0 := fun i => by
    rw [dotProduct_comm]; exact congrFun (BC ⟨i.1, by omega⟩).2.1 0
  have hv_not_e : v ≠ 0 → v ∉ Submodule.span K (Set.range e) := fun hv_ne hmem => by
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨g, hg⟩ := hmem
    have hvC : v ∈ C0 := by
      rw [← hg]; exact C0.sum_mem fun i _ => C0.smul_mem _ (BC ⟨i.1, by omega⟩).2.2
    have hbot : v ∈ Vv ⊓ C0 := ⟨Submodule.subset_span rfl, hvC⟩
    rw [hC0.inf_eq_bot, Submodule.mem_bot] at hbot
    exact hv_ne hbot
  have hf_ex : ∀ j : Fin r₀, ∃ f : Fin b → K,
      dotProduct f v = 0 ∧ ∀ i : Fin r₀, dotProduct (e i) f = if i = j then 1 else 0 := fun j => by
    by_cases hv0 : v = 0
    · obtain ⟨f, hf⟩ := dot_surj_of_li e he_li (fun i => if i = j then 1 else 0)
      exact ⟨f, by simp [hv0], hf⟩
    · have hli_snoc : LinearIndependent K (Fin.snoc e v) := li_snoc_of_not_mem_span he_li (hv_not_e hv0)
      obtain ⟨f, hf⟩ := dot_surj_of_li (Fin.snoc e v) hli_snoc (Fin.snoc (fun i => if i = j then 1 else 0) 0)
      refine ⟨f, ?_, fun i => ?_⟩
      · rw [dotProduct_comm]; simpa [Fin.snoc_last] using hf (Fin.last r₀)
      · have hi := hf i.castSucc; simpa [Fin.snoc_castSucc] using hi
  choose f hf_v hf_e using hf_ex
  refine ⟨Matrix.of fun i l => e i l, Matrix.of fun j l => f j l, ?_, he_z, hf_v⟩
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
  exact hf_e j i

/-- **`[ADVANCE A.5 — UNIVERSAL SQUARE CODIM-2 SURJECTIVITY FOR EVERY `rank(T) ≠ m - 1` (`m ≥ 3`, EVERY FIELD `K`)]`:**
Over **EVERY** field `K` and **EVERY** `m ≥ 3`, for **EVERY** target `T ∈ M_m(K)` with `finrank ker(T) ≠ 1`
(i.e. `T` invertible OR `rank(T) ≤ m - 2`), EVERY codimension-2 affine sheet in `M_m(K)²` hits `T`! -/
lemma matmul_mm_codim2_surjective_unless_rank_m_sub_1 {K : Type*} [Field K] {m : ℕ} (hm : 3 ≤ m)
    (A₀ B₀ A₁ B₁ T : Matrix (Fin m) (Fin m) K)
    (hker_ne1 : finrank K (LinearMap.ker T.mulVecLin) ≠ 1)
    (hli : LinearIndependent K ![(A₀, B₀), (A₁, B₁)])
    (c₀ c₁ : K) :
    ∃ X Y : Matrix (Fin m) (Fin m) K, X * Yᵀ = T ∧
      matDot A₀ X + matDot B₀ Y = c₀ ∧ matDot A₁ X + matDot B₁ Y = c₁ := by
  classical
  have htr_dot : ∀ M X : Matrix (Fin m) (Fin m) K, (M * X).trace = matDot Mᵀ X := fun M X => by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, matDot, Matrix.transpose_apply]
    rw [Finset.sum_comm]
  -- Choice A: `X = P, Y = (P⁻¹ T)ᵀ` (`P ∈ GL_m(K)`)
  by_cases hA : LinearIndependent K ![(T * B₀, A₀ᵀ), (T * B₁, A₁ᵀ)]
  · obtain ⟨P, hP0, hP1⟩ := trace_inv_add_trace_codim2_surjective_glm hm (T * B₀) A₀ᵀ (T * B₁) A₁ᵀ hA c₀ c₁
    refine ⟨P.1, ((P⁻¹).1 * T)ᵀ, ?_, ?_, ?_⟩
    · rw [Matrix.transpose_transpose, ← Matrix.mul_assoc, P.mul_inv, Matrix.one_mul]
    · have hBY : matDot B₀ ((P⁻¹).1 * T)ᵀ = ((T * B₀) * (P⁻¹).1).trace := by
        rw [matDot_transpose, matDot_mul_right, ← Matrix.transpose_mul, ← htr_dot]
      have hAX : matDot A₀ P.1 = (A₀ᵀ * P.1).trace := by rw [htr_dot, Matrix.transpose_transpose]
      rw [hAX, hBY, ← Matrix.trace_add, add_comm]; exact hP0
    · have hBY : matDot B₁ ((P⁻¹).1 * T)ᵀ = ((T * B₁) * (P⁻¹).1).trace := by
        rw [matDot_transpose, matDot_mul_right, ← Matrix.transpose_mul, ← htr_dot]
      have hAX : matDot A₁ P.1 = (A₁ᵀ * P.1).trace := by rw [htr_dot, Matrix.transpose_transpose]
      rw [hAX, hBY, ← Matrix.trace_add, add_comm]; exact hP1
  -- Choice B: `Y = Q, X = T (Q⁻¹)ᵀ` (`Q ∈ GL_m(K)`)
  by_cases hB : LinearIndependent K ![(Tᵀ * A₀, B₀ᵀ), (Tᵀ * A₁, B₁ᵀ)]
  · obtain ⟨Q, hQ0, hQ1⟩ := trace_inv_add_trace_codim2_surjective_glm hm (Tᵀ * A₀) B₀ᵀ (Tᵀ * A₁) B₁ᵀ hB c₀ c₁
    refine ⟨T * ((Q⁻¹).1)ᵀ, Q.1, ?_, ?_, ?_⟩
    · rw [Matrix.mul_assoc, ← Matrix.transpose_mul, Q.mul_inv, Matrix.transpose_one, Matrix.mul_one]
    · have hAX : matDot A₀ (T * ((Q⁻¹).1)ᵀ) = ((Tᵀ * A₀) * (Q⁻¹).1).trace := by
        rw [matDot_mul_left, matDot_transpose, ← htr_dot]
      have hBY : matDot B₀ Q.1 = (B₀ᵀ * Q.1).trace := by rw [htr_dot, Matrix.transpose_transpose]
      rw [hAX, hBY, ← Matrix.trace_add]; exact hQ0
    · have hAX : matDot A₁ (T * ((Q⁻¹).1)ᵀ) = ((Tᵀ * A₁) * (Q⁻¹).1).trace := by
        rw [matDot_mul_left, matDot_transpose, ← htr_dot]
      have hBY : matDot B₁ Q.1 = (B₁ᵀ * Q.1).trace := by rw [htr_dot, Matrix.transpose_transpose]
      rw [hAX, hBY, ← Matrix.trace_add]; exact hQ1
  -- Both Choice A and Choice B fail ⇒ get nonzero `(A_*, 0)` with `Tᵀ A_* = 0` AND `(0, B_*)` with `T B_* = 0`!
  · rw [Fintype.linearIndependent_iff] at hA hB
    push Not at hA hB
    obtain ⟨gB, hgB_sum, iB, hiB⟩ := hA
    obtain ⟨gA, hgA_sum, iA, hiA⟩ := hB
    let Astar := gA 0 • A₀ + gA 1 • A₁
    let Bstar := gB 0 • B₀ + gB 1 • B₁
    have hA_B0 : gA 0 • B₀ + gA 1 • B₁ = 0 := by
      have hsnd := congrArg (fun p => p.2ᵀ) hgA_sum
      simpa [Fin.sum_univ_two, Matrix.transpose_add, Matrix.transpose_smul] using hsnd
    have hA_TA0 : Tᵀ * Astar = 0 := by
      have hfst := congrArg Prod.fst hgA_sum
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.fst_add,
        Prod.smul_fst, Prod.fst_zero] at hfst
      simpa [Astar, Matrix.mul_add, Matrix.mul_smul] using hfst
    have hB_A0 : gB 0 • A₀ + gB 1 • A₁ = 0 := by
      have hsnd := congrArg (fun p => p.2ᵀ) hgB_sum
      simpa [Fin.sum_univ_two, Matrix.transpose_add, Matrix.transpose_smul] using hsnd
    have hB_TB0 : T * Bstar = 0 := by
      have hfst := congrArg Prod.fst hgB_sum
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.fst_add,
        Prod.smul_fst, Prod.fst_zero] at hfst
      simpa [Bstar, Matrix.mul_add, Matrix.mul_smul] using hfst
    have hAstar_ne : Astar ≠ 0 := fun h0 => hiA (Fintype.linearIndependent_iff.mp hli gA (by
      apply Prod.ext
      · simpa [Fin.sum_univ_two, Astar] using h0
      · simpa [Fin.sum_univ_two] using hA_B0) iA)
    have hBstar_ne : Bstar ≠ 0 := fun h0 => hiB (Fintype.linearIndependent_iff.mp hli gB (by
      apply Prod.ext
      · simpa [Fin.sum_univ_two] using hB_A0
      · simpa [Fin.sum_univ_two, Bstar] using h0) iB)
    have hdet_ne : gA 0 * gB 1 - gA 1 * gB 0 ≠ 0 := fun hdet => by
      have hpair_li : LinearIndependent K ![(Astar, (0 : Matrix (Fin m) (Fin m) K)), (0, Bstar)] := by
        rw [Fintype.linearIndependent_iff]; intro h hh
        have h1 : h 0 • Astar = 0 := by simpa [Fin.sum_univ_two] using congrArg Prod.fst hh
        have h2 : h 1 • Bstar = 0 := by simpa [Fin.sum_univ_two] using congrArg Prod.snd hh
        intro i; fin_cases i
        · exact (smul_eq_zero.mp h1).resolve_right hAstar_ne
        · exact (smul_eq_zero.mp h2).resolve_right hBstar_ne
      by_cases h0 : gA 0 = 0 ∧ gA 1 = 0
      · rcases h0 with ⟨h00, h01⟩; fin_cases iA <;> exact hiA (by assumption)
      · push Not at h0
        have hcomb : ∃ α β : K, (α ≠ 0 ∨ β ≠ 0) ∧ α * gA 0 + β * gB 0 = 0 ∧ α * gA 1 + β * gB 1 = 0 := by
          by_cases hgA0 : gA 0 ≠ 0
          · exact ⟨-gB 0, gA 0, Or.inr hgA0, by ring, by linear_combination hdet⟩
          · push Not at hgA0
            have hgA1 : gA 1 ≠ 0 := h0 hgA0
            exact ⟨-gB 1, gA 1, Or.inr hgA1, by rw [hgA0] at hdet; rw [hgA0]; linear_combination -hdet, by ring⟩
        obtain ⟨α, β, hne, he0, he1⟩ := hcomb
        have hsum0 : α • (Astar, (0 : Matrix (Fin m) (Fin m) K)) + β • (0, Bstar) = 0 := by
          apply Prod.ext
          · simp only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero, Astar, Prod.fst_zero]
            have : α • (gA 0 • A₀ + gA 1 • A₁) + β • (gB 0 • A₀ + gB 1 • A₁) =
                (α * gA 0 + β * gB 0) • A₀ + (α * gA 1 + β * gB 1) • A₁ := by
              rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, add_smul, add_smul]; abel
            rw [hB_A0, smul_zero, add_zero, he0, he1, zero_smul, zero_smul, add_zero] at this
            exact this
          · simp only [Prod.snd_add, Prod.smul_snd, smul_zero, zero_add, Bstar, Prod.snd_zero]
            have : α • (gA 0 • B₀ + gA 1 • B₁) + β • (gB 0 • B₀ + gB 1 • B₁) =
                (α * gA 0 + β * gB 0) • B₀ + (α * gA 1 + β * gB 1) • B₁ := by
              rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, add_smul, add_smul]; abel
            rw [hA_B0, smul_zero, zero_add, he0, he1, zero_smul, zero_smul, add_zero] at this
            exact this
        have h0' := Fintype.linearIndependent_iff.mp hpair_li ![α, β] (by simpa [Fin.sum_univ_two] using hsum0)
        rcases hne with hα | hβ
        · exact hα (h0' 0)
        · exact hβ (h0' 1)
    -- Reduce `T` to `D = diag(I_r, 0_s)` via `L * T * Rᵀ = D`, with `s = finrank ker T ≥ 2`!
    obtain ⟨L, R, hLTR⟩ := exists_diag_normal_form T
    let r₀ := finrank K (LinearMap.range T.mulVecLin)
    let s := finrank K (LinearMap.ker T.mulVecLin)
    have hrs : r₀ + s = m := by
      have h := LinearMap.finrank_range_add_finrank_ker T.mulVecLin
      rw [Module.finrank_fin_fun] at h; exact h
    have hs_ge1 : 1 ≤ s := by
      by_contra hs0; push Not at hs0
      have hs_eq0 : s = 0 := by omega
      have hker_bot : LinearMap.ker T.mulVecLin = ⊥ :=
        Submodule.finrank_eq_zero.mp hs_eq0
      have hB_col0 : ∀ j : Fin m, (fun i => Bstar i j) = 0 := fun j => by
        have hmem : (fun i => Bstar i j) ∈ LinearMap.ker T.mulVecLin := funext fun i => by
          have := congrFun (congrFun hB_TB0 i) j
          simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
        rwa [hker_bot, Submodule.mem_bot] at hmem
      exact hBstar_ne (Matrix.ext fun i j => congrFun (hB_col0 j) i)
    have hs_ge2 : 2 ≤ s := by omega
    -- Transformed matrices `A' = (L⁻¹)ᵀ * Astar`, `B' = (R⁻¹)ᵀ * Bstar` vanish on top `r₀` rows!
    let A' : Matrix (Fin m) (Fin m) K := ((L⁻¹).1)ᵀ * Astar
    let B' : Matrix (Fin m) (Fin m) K := ((R⁻¹).1)ᵀ * Bstar
    let D : Matrix (Fin m) (Fin m) K := Matrix.of fun i j => if i = j ∧ i.1 < r₀ then 1 else 0
    have hD_eq : L.1 * T * R.1ᵀ = D := hLTR
    have hA'_top0 : ∀ i : Fin m, i.1 < r₀ → A' i = 0 := fun i hi => funext fun j => by
      have hDT : Dᵀ * A' = 0 := by
        rw [← hD_eq, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
        calc R.1 * (Tᵀ * L.1ᵀ) * (((L⁻¹).1)ᵀ * Astar)
            = R.1 * Tᵀ * ((L.1ᵀ * ((L⁻¹).1)ᵀ) * Astar) := by simp only [Matrix.mul_assoc]
          _ = R.1 * (Tᵀ * Astar) := by
              rw [← Matrix.transpose_mul, L.inv_mul, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_assoc]
          _ = 0 := by rw [hA_TA0, Matrix.mul_zero]
      have hij := congrFun (congrFun hDT i) j
      simp only [Matrix.mul_apply, D, Matrix.transpose_apply, Matrix.of_apply, Matrix.zero_apply] at hij
      rw [Finset.sum_eq_single i] at hij
      · simpa [hi] using hij
      · intro l _ hl; simp [hl]
      · intro hm'; exact absurd (Finset.mem_univ i) hm'
    have hB'_top0 : ∀ i : Fin m, i.1 < r₀ → B' i = 0 := fun i hi => funext fun j => by
      have hDT : D * B' = 0 := by
        rw [← hD_eq]
        calc L.1 * T * R.1ᵀ * (((R⁻¹).1)ᵀ * Bstar)
            = L.1 * (T * ((R.1ᵀ * ((R⁻¹).1)ᵀ) * Bstar)) := by simp only [Matrix.mul_assoc]
          _ = L.1 * (T * Bstar) := by
              rw [← Matrix.transpose_mul, R.inv_mul, Matrix.transpose_one, Matrix.one_mul]
          _ = 0 := by rw [hB_TB0, Matrix.mul_zero]
      have hij := congrFun (congrFun hDT i) j
      simp only [Matrix.mul_apply, D, Matrix.of_apply, Matrix.zero_apply] at hij
      rw [Finset.sum_eq_single i] at hij
      · simpa [hi] using hij
      · intro l _ hl; simp [Ne.symm hl]
      · intro hm'; exact absurd (Finset.mem_univ i) hm'
    have hA'_ne : A' ≠ 0 := fun h0 => hAstar_ne (by
      have h1 := congrArg (L.1ᵀ * ·) h0
      rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, L.inv_mul, Matrix.transpose_one,
        Matrix.one_mul, Matrix.mul_zero] at h1; exact h1)
    have hB'_ne : B' ≠ 0 := fun h0 => hBstar_ne (by
      have h1 := congrArg (R.1ᵀ * ·) h0
      rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, R.inv_mul, Matrix.transpose_one,
        Matrix.one_mul, Matrix.mul_zero] at h1; exact h1)
    -- Pick a nonzero row `i_A` of `A'` (must have `r₀ ≤ i_A`) and `i_B` of `B'` (`r₀ ≤ i_B`)!
    have ⟨iA0, hiA0⟩ : ∃ i : Fin m, A' i ≠ 0 := by
      by_contra hall; push Not at hall; exact hA'_ne (Matrix.ext fun i j => congrFun (hall i) j)
    have ⟨iB0, hiB0⟩ : ∃ i : Fin m, B' i ≠ 0 := by
      by_contra hall; push Not at hall; exact hB'_ne (Matrix.ext fun i j => congrFun (hall i) j)
    have hiA0_ge : r₀ ≤ iA0.1 := by by_contra hlt; exact hiA0 (hA'_top0 iA0 (by omega))
    have hiB0_ge : r₀ ≤ iB0.1 := by by_contra hlt; exact hiB0 (hB'_top0 iB0 (by omega))
    let u := A' iA0; let w := B' iB0
    let cA := gA 0 * c₀ + gA 1 * c₁
    let cB := gB 0 * c₀ + gB 1 * c₁
    -- Pick `v` with `u · v = cA` and `v ∉ span {w}` (possible since `dim ker(u) = m - 1 ≥ 2 > 1 = dim span {w}`)!
    obtain ⟨v0, hv0⟩ := dot_surj_of_li ![u] (li_singleton hiA0) ![cA]
    have ⟨d, hd_ker, hd_not_w⟩ : ∃ d : Fin m → K, dotProduct u d = 0 ∧
        d ∉ Submodule.span K ({w} : Set (Fin m → K)) := by
      by_contra hall; push Not at hall
      have hle : LinearMap.ker (dotLin ![u]) ≤ Submodule.span K ({w} : Set (Fin m → K)) := fun d hd =>
        hall d (congrFun hd 0)
      have hrn := LinearMap.finrank_range_add_finrank_ker (dotLin ![u])
      have hle1 : finrank K (LinearMap.range (dotLin ![u])) ≤ 1 := by
        have h1 := Submodule.finrank_le (LinearMap.range (dotLin ![u])); simpa using h1
      have hle2 := (Submodule.finrank_mono hle).trans (finrank_span_singleton_le1 w)
      rw [Module.finrank_fin_fun] at hrn; omega
    have hv0_eq : dotProduct u v0 = cA := hv0 0
    have ⟨v, hv_eq, hv_not_w⟩ : ∃ v : Fin m → K, dotProduct u v = cA ∧
        v ∉ Submodule.span K ({w} : Set (Fin m → K)) := by
      by_cases hv0_in : v0 ∈ Submodule.span K ({w} : Set (Fin m → K))
      · refine ⟨v0 + d, by rw [dotProduct_add, hv0_eq, hd_ker, add_zero], fun hm' => ?_⟩
        exact hd_not_w (by simpa [add_sub_cancel_left] using Submodule.sub_mem _ hm' hv0_in)
      · exact ⟨v0, hv0_eq, hv0_in⟩
    have hwv_li : LinearIndependent K ![w, v] :=
      li_two_of_not_smul hiB0 fun c hc => hv_not_w (Submodule.mem_span_singleton.mpr ⟨c, hc.symm⟩)
    obtain ⟨z, hz⟩ := dot_surj_of_li ![w, v] hwv_li ![cB, 0]
    have hvz : dotProduct v z = 0 := hz 1
    -- Build dual orthogonal block `E_X, E_Y : Matrix (Fin r₀) (Fin m) K` (`r₀ + 2 ≤ m`)!
    obtain ⟨EX, EY, hEXY, hEX_z, hEY_v⟩ := exists_dual_orth_block (by omega : r₀ + 2 ≤ m) v z
    let X' : Matrix (Fin m) (Fin m) K := Matrix.of fun i l =>
      if hi : i.1 < r₀ then EX ⟨i.1, hi⟩ l else if i = iA0 then v l else 0
    let Y' : Matrix (Fin m) (Fin m) K := Matrix.of fun i l =>
      if hi : i.1 < r₀ then EY ⟨i.1, hi⟩ l else if i = iB0 then z l else 0
    have hXY' : X' * Y'ᵀ = D := Matrix.ext fun i j => by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, D, Matrix.of_apply]
      by_cases hi : i.1 < r₀ <;> by_cases hj : j.1 < r₀
      · simp only [X', Y', Matrix.of_apply, hi, hj, ↓reduceDIte]
        have h1 := congrFun (congrFun hEXY ⟨i.1, hi⟩) ⟨j.1, hj⟩
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h1
        rw [h1]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : (⟨i.1, hi⟩ : Fin r₀) ≠ ⟨j.1, hj⟩ := fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))
          simp [hij, hne]
      · simp only [X', Y', Matrix.of_apply, hi, hj, ↓reduceDIte]
        have hij : i ≠ j := fun h => hj (h ▸ hi)
        simp only [hij, false_and, ↓reduceIte]
        by_cases hjB : j = iB0
        · simp only [hjB, ↓reduceIte]; exact hEX_z ⟨i.1, hi⟩
        · simp [hjB]
      · simp only [X', Y', Matrix.of_apply, hi, hj, ↓reduceDIte]
        have hij : i ≠ j := fun h => hi (h ▸ hj)
        simp only [hij, false_and, ↓reduceIte]
        by_cases hiA : i = iA0
        · simp only [hiA, ↓reduceIte]
          change dotProduct v (EY ⟨j.1, hj⟩) = 0; rw [dotProduct_comm]; exact hEY_v ⟨j.1, hj⟩
        · simp [hiA]
      · simp only [X', Y', Matrix.of_apply, hi, hj, ↓reduceDIte, and_false, ↓reduceIte]
        by_cases hiA : i = iA0 <;> by_cases hjB : j = iB0
        · simp only [hiA, hjB, ↓reduceIte]; exact hvz
        · simp [hiA, hjB]
        · simp [hiA, hjB]
        · simp [hiA, hjB]
    have hdotA' : matDot A' X' = cA := by
      simp only [matDot]
      rw [Finset.sum_eq_single iA0]
      · have hnot : ¬ iA0.1 < r₀ := by omega
        simp only [X', Matrix.of_apply, hnot, ↓reduceDIte, ↓reduceIte]; exact hv_eq
      · intro i _ hi
        by_cases hlt : i.1 < r₀
        · exact Finset.sum_eq_zero fun l _ => by rw [congrFun (hA'_top0 i hlt) l, Pi.zero_apply, zero_mul]
        · exact Finset.sum_eq_zero fun l _ => by simp [X', hlt, hi]
      · intro hm'; exact absurd (Finset.mem_univ iA0) hm'
    have hdotB' : matDot B' Y' = cB := by
      simp only [matDot]
      rw [Finset.sum_eq_single iB0]
      · have hnot : ¬ iB0.1 < r₀ := by omega
        simp only [Y', Matrix.of_apply, hnot, ↓reduceDIte, ↓reduceIte]; exact hz 0
      · intro i _ hi
        by_cases hlt : i.1 < r₀
        · exact Finset.sum_eq_zero fun l _ => by rw [congrFun (hB'_top0 i hlt) l, Pi.zero_apply, zero_mul]
        · exact Finset.sum_eq_zero fun l _ => by simp [Y', hlt, hi]
      · intro hm'; exact absurd (Finset.mem_univ iB0) hm'
    let X := (L⁻¹).1 * X'
    let Y := (R⁻¹).1 * Y'
    refine ⟨X, Y, ?_, ?_, ?_⟩
    · calc X * Yᵀ = (L⁻¹).1 * (X' * Y'ᵀ) * ((R⁻¹).1)ᵀ := by
            simp only [X, Y, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = (L⁻¹).1 * (L.1 * T * R.1ᵀ) * ((R⁻¹).1)ᵀ := by rw [hXY', hD_eq]
        _ = ((L⁻¹).1 * L.1) * T * (R.1ᵀ * ((R⁻¹).1)ᵀ) := by simp only [Matrix.mul_assoc]
        _ = T := by
            rw [L.inv_mul, Matrix.one_mul, ← Matrix.transpose_mul, R.inv_mul, Matrix.transpose_one,
              Matrix.mul_one]
    · have h1 : gA 0 * (matDot A₀ X + matDot B₀ Y) + gA 1 * (matDot A₁ X + matDot B₁ Y) = cA := by
        have hAx : matDot Astar X = cA := by
          rw [← hdotA']; simp only [X, A', matDot_mul_left]
        have hBy : matDot (gA 0 • B₀ + gA 1 • B₁) Y = 0 := by rw [hA_B0, matDot_zero_left]
        simp only [Astar, matDot_add_left, matDot_smul_left] at hAx hBy
        linear_combination hAx + hBy
      have h2 : gB 0 * (matDot A₀ X + matDot B₀ Y) + gB 1 * (matDot A₁ X + matDot B₁ Y) = cB := by
        have hBy : matDot Bstar Y = cB := by
          rw [← hdotB']; simp only [Y, B', matDot_mul_left]
        have hAx : matDot (gB 0 • A₀ + gB 1 • A₁) X = 0 := by rw [hB_A0, matDot_zero_left]
        simp only [Bstar, matDot_add_left, matDot_smul_left] at hAx hBy
        linear_combination hAx + hBy
      have hmul : (matDot A₀ X + matDot B₀ Y - c₀) * (gA 0 * gB 1 - gA 1 * gB 0) = 0 := by
        dsimp only [cA, cB] at h1 h2; linear_combination gB 1 * h1 - gA 1 * h2
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hdet_ne)
    · have h1 : gA 0 * (matDot A₀ X + matDot B₀ Y) + gA 1 * (matDot A₁ X + matDot B₁ Y) = cA := by
        have hAx : matDot Astar X = cA := by
          rw [← hdotA']; simp only [X, A', matDot_mul_left]
        have hBy : matDot (gA 0 • B₀ + gA 1 • B₁) Y = 0 := by rw [hA_B0, matDot_zero_left]
        simp only [Astar, matDot_add_left, matDot_smul_left] at hAx hBy
        linear_combination hAx + hBy
      have h2 : gB 0 * (matDot A₀ X + matDot B₀ Y) + gB 1 * (matDot A₁ X + matDot B₁ Y) = cB := by
        have hBy : matDot Bstar Y = cB := by
          rw [← hdotB']; simp only [Y, B', matDot_mul_left]
        have hAx : matDot (gB 0 • A₀ + gB 1 • A₁) X = 0 := by rw [hB_A0, matDot_zero_left]
        simp only [Bstar, matDot_add_left, matDot_smul_left] at hAx hBy
        linear_combination hAx + hBy
      have hmul : (matDot A₁ X + matDot B₁ Y - c₁) * (gA 0 * gB 1 - gA 1 * gB 0) = 0 := by
        dsimp only [cA, cB] at h1 h2; linear_combination gA 0 * h2 - gB 0 * h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hdet_ne)



end Section1FrontARectMatmul

end RhoFloor.Frontier.Track41
