module

public import HyperbolicResXor.Track20Rect
public import HyperbolicResXor.F4ResXorSeam

/-!
# Exact Field-Universal `minAvoidCodim(3, 4, K) = 4` & Upgraded `(3, 4)` `Res(⊕)` Bounds

Self-contained pure-Mathlib4 proofs of:
- Field-universal codimension-3 surjectivity `matmul_34_surjective_of_codim_le_3` for `(3, 4)`
  rectangular matrix multiplication `(X, Y) ↦ X * Yᵀ` over every field `K` (finite or infinite,
  arbitrary characteristic).
- Exact classification `minAvoidCodim(3, 4, K) = 4` (`matmul_34_exact_min_avoid_codim`).
- Upgraded finite-field avoiding sheet-cover lower bound `≥ |K|⁴` (`matmul_34_sheet_cover_lb`).
- Upgraded `(3, 4)` `𝔽₄`-sound `Res(⊕)` lower bounds (`res_xor_f4_matmul_34_upgraded_lb`):
  nonempty-sheet codimension & width `≥ 4`, Boolean input-line-index count `≥ 16`, and
  `𝔽₄`-domain cover `≥ 256`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace HyperbolicResXor.Proofs

open scoped BigOperators Matrix
open Module Submodule

/-!
================================================================================
SECTION 4: FRONT B2 — EXACT `minAvoidCodim(3, 4, K) = 4` OVER EVERY FIELD `K`
& UPGRADED `(3, 4)` `𝔽₄`-SOUND `Res(⊕)` LOWER BOUNDS
================================================================================
-/

section Section4FrontB2MinAvoid34

/-! ### 4.1 Compact Matrix / Linear-Algebra Primitives & `GL_3(K)` Surjectivity Lemmas -/

private def matDot31 {K : Type*} [Field K] {m b : ℕ} (A B : Matrix (Fin m) (Fin b) K) : K :=
  ∑ i : Fin m, ∑ j : Fin b, A i j * B i j

private lemma matDot31_add_right {K : Type*} [Field K] {m b : ℕ} (A B C : Matrix (Fin m) (Fin b) K) :
    matDot31 A (B + C) = matDot31 A B + matDot31 A C := by
  simp only [matDot31, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

private lemma matDot31_smul_right {K : Type*} [Field K] {m b : ℕ} (c : K) (A B : Matrix (Fin m) (Fin b) K) :
    matDot31 A (c • B) = c * matDot31 A B := by
  simp only [matDot31, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma matDot31_comm {K : Type*} [Field K] {m b : ℕ} (A B : Matrix (Fin m) (Fin b) K) :
    matDot31 A B = matDot31 B A := by simp only [matDot31, mul_comm]

private lemma matDot31_zero_left {K : Type*} [Field K] {m b : ℕ} (B : Matrix (Fin m) (Fin b) K) :
    matDot31 (0 : Matrix (Fin m) (Fin b) K) B = 0 := by simp [matDot31]

private lemma matDot31_single_right {K : Type*} [Field K] {m b : ℕ}
    (A : Matrix (Fin m) (Fin b) K) (r : Fin m) (s : Fin b) (v : K) :
    matDot31 A (Matrix.single r s v) = A r s * v := by
  unfold matDot31; rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single s]
    · simp [Matrix.single]
    · intro j _ hjs; simp [Matrix.single, hjs.symm]
    · intro hm; exact absurd (Finset.mem_univ s) hm
  · intro i _ hir; exact Finset.sum_eq_zero fun _ _ => by simp [Matrix.single, hir.symm]
  · intro hm; exact absurd (Finset.mem_univ r) hm

private lemma matDot31_mul_right {K : Type*} [Field K] {m k n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (X : Matrix (Fin m) (Fin k) K) (P : Matrix (Fin k) (Fin n) K) :
    matDot31 A (X * P) = matDot31 (A * Pᵀ) X := by
  simp only [matDot31, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma matDot31_mul_left {K : Type*} [Field K] {m k n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (P : Matrix (Fin m) (Fin k) K) (X : Matrix (Fin k) (Fin n) K) :
    matDot31 A (P * X) = matDot31 (Pᵀ * A) X := by
  simp only [matDot31, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  calc ∑ i : Fin m, ∑ j : Fin n, ∑ r : Fin k, A i j * (P i r * X r j)
      = ∑ i : Fin m, ∑ r : Fin k, ∑ j : Fin n, P i r * A i j * X r j :=
        Finset.sum_congr rfl fun i _ => by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ r : Fin k, ∑ i : Fin m, ∑ j : Fin n, P i r * A i j * X r j := Finset.sum_comm
    _ = ∑ r : Fin k, ∑ j : Fin n, ∑ i : Fin m, P i r * A i j * X r j := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private lemma matDot31_transpose {K : Type*} [Field K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin n) (Fin m) K) :
    matDot31 A Bᵀ = matDot31 Aᵀ B := by simp only [matDot31, Matrix.transpose_apply]; rw [Finset.sum_comm]

private lemma matDot31_outer_right {K : Type*} [Field K] {m b : ℕ}
    (A : Matrix (Fin m) (Fin b) K) (u : Fin m → K) (v : Fin b → K) :
    matDot31 A (Matrix.of fun i j => u i * v j) = dotProduct u (A *ᵥ v) := by
  simp only [matDot31, Matrix.of_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private def evalMatRight {K : Type*} [Field K] {b : ℕ} (n : Fin b → K) :
    Matrix (Fin 3) (Fin b) K →ₗ[K] (Fin 3 → K) where
  toFun M := M *ᵥ n
  map_add' A B := Matrix.add_mulVec A B n
  map_smul' c A := by simp [Matrix.smul_mulVec]

private def dotLin {K : Type*} [Field K] {k b : ℕ} (v : Fin k → (Fin b → K)) :
    (Fin b → K) →ₗ[K] (Fin k → K) where
  toFun w r := dotProduct (v r) w
  map_add' _ _ := funext fun _ => dotProduct_add _ _ _
  map_smul' _ _ := funext fun _ => by simp [dotProduct_smul]

private lemma dotLin_ker_finrank_ge {K : Type*} [Field K] {k b : ℕ} (v : Fin k → (Fin b → K)) :
    b - k ≤ finrank K (LinearMap.ker (dotLin v)) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (dotLin v); have hr : finrank K (LinearMap.range (dotLin v)) ≤ k := (Submodule.finrank_le _).trans (by simp); have hb : finrank K (Fin b → K) = b := by simp
  omega

private lemma exists_ker_ne_zero {K : Type*} [Field K] {k b : ℕ} (hkb : k < b) (v : Fin k → (Fin b → K)) :
    ∃ w : Fin b → K, w ≠ 0 ∧ ∀ r, dotProduct (v r) w = 0 := by
  classical
  have hpos : 0 < finrank K (LinearMap.ker (dotLin v)) := by have := dotLin_ker_finrank_ge v; omega
  obtain ⟨w, hw, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := LinearMap.ker (dotLin v))
    (fun hbot => by rw [hbot, finrank_bot] at hpos; omega)
  exact ⟨w, hne, fun r => congrFun hw r⟩

private lemma li_singleton {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {v : V} (hv : v ≠ 0) :
    LinearIndependent K ![v] := by
  rw [Fintype.linearIndependent_iff]; intro g hg i
  fin_cases i; exact (smul_eq_zero.mp (by simpa [Fin.sum_univ_one] using hg)).resolve_right hv

private lemma li_two_of_not_smul {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {v₁ v₂ : V}
    (hv₁ : v₁ ≠ 0) (hnot : ∀ c : K, v₂ ≠ c • v₁) : LinearIndependent K ![v₁, v₂] := by
  rw [Fintype.linearIndependent_iff]; intro g hg; simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  by_cases hg1 : g 1 = 0
  · rw [hg1, zero_smul, add_zero] at hg; have hg0 := (smul_eq_zero.mp hg).resolve_right hv₁; intro i; fin_cases i <;> assumption
  · exfalso; refine hnot (-(g 1)⁻¹ * g 0) ?_
    have h := congrArg ((g 1)⁻¹ • ·) (eq_neg_of_add_eq_zero_right hg)
    rw [smul_smul, inv_mul_cancel₀ hg1, one_smul, smul_neg, smul_smul] at h; rw [h]; simp [neg_mul]

private lemma finrank_span_singleton_le1 {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (v : V) :
    finrank K (Submodule.span K {v}) ≤ 1 := by
  by_cases h : v = 0
  · subst h; rw [Submodule.span_zero_singleton, finrank_bot]; omega
  · rw [finrank_span_singleton h]

private lemma fin3_third {r₀ r₁ : Fin 3} (hr01 : r₀ ≠ r₁) :
    ∃ r₂ : Fin 3, r₂ ≠ r₀ ∧ r₂ ≠ r₁ ∧ ∀ r : Fin 3, r = r₀ ∨ r = r₁ ∨ r = r₂ := by
  fin_cases r₀ <;> fin_cases r₁
  · exact absurd rfl hr01
  · exact ⟨2, by decide, by decide, fun r => by fin_cases r <;> simp⟩
  · exact ⟨1, by decide, by decide, fun r => by fin_cases r <;> simp⟩
  · exact ⟨2, by decide, by decide, fun r => by fin_cases r <;> simp⟩
  · exact absurd rfl hr01
  · exact ⟨0, by decide, by decide, fun r => by fin_cases r <;> simp⟩
  · exact ⟨1, by decide, by decide, fun r => by fin_cases r <;> simp⟩
  · exact ⟨0, by decide, by decide, fun r => by fin_cases r <;> simp⟩
  · exact absurd rfl hr01

private lemma fin3_other2 (r₀ : Fin 3) :
    ∃ r₁ r₂ : Fin 3, r₁ ≠ r₀ ∧ r₂ ≠ r₀ ∧ r₁ ≠ r₂ ∧ ∀ r : Fin 3, r = r₀ ∨ r = r₁ ∨ r = r₂ := by
  fin_cases r₀
  · exact ⟨1, 2, by decide, by decide, by decide, fun r => by fin_cases r <;> simp⟩
  · exact ⟨0, 2, by decide, by decide, by decide, fun r => by fin_cases r <;> simp⟩
  · exact ⟨0, 1, by decide, by decide, by decide, fun r => by fin_cases r <;> simp⟩

private lemma fin3_sum_split {M : Type*} [AddCommMonoid M] {r₀ r₁ r₂ : Fin 3}
    (hr01 : r₀ ≠ r₁) (hr20 : r₂ ≠ r₀) (hr21 : r₂ ≠ r₁) (hcov : ∀ r : Fin 3, r = r₀ ∨ r = r₁ ∨ r = r₂)
    (f : Fin 3 → M) : ∑ r : Fin 3, f r = f r₀ + f r₁ + f r₂ := by
  have hfin : (Finset.univ : Finset (Fin 3)) = {r₀, r₁, r₂} := by ext r; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]; exact hcov r
  rw [hfin, Finset.sum_insert (by simp [hr01, hr20.symm]), Finset.sum_insert (by simp [hr21.symm]),
    Finset.sum_singleton, add_assoc]

private lemma dot_surj_of_li {K : Type*} [Field K] {k b : ℕ}
    (v : Fin k → (Fin b → K)) (hv : LinearIndependent K v) (c : Fin k → K) :
    ∃ y : Fin b → K, ∀ r : Fin k, dotProduct (v r) y = c r := by
  classical
  let ψ : (Fin k → K) →ₗ[K] (Fin b → K) :=
    { toFun := fun g => ∑ r : Fin k, g r • v r
      map_add' := fun _ _ => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum] }
  have hker : LinearMap.ker ψ = ⊥ := (Submodule.eq_bot_iff _).mpr fun g hg =>
    funext (Fintype.linearIndependent_iff.mp hv g hg)
  obtain ⟨ret, hret⟩ := LinearMap.exists_leftInverse_of_injective ψ hker; refine ⟨fun j => dotProduct c (ret (Pi.single j 1)), fun r => ?_⟩
  have hvr : v r = ∑ j : Fin b, v r j • Pi.single j (1 : K) := by funext s; simp [Finset.sum_apply, Pi.single_apply]
  have hret_vr : ret (v r) = Pi.single r (1 : K) := by
    have hψe : ψ (Pi.single r (1 : K)) = v r := by simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk]; rw [Finset.sum_eq_single r] <;> simp (config := { contextual := true }) [Pi.single_eq_of_ne]
    rw [← hψe]; exact LinearMap.congr_fun hret (Pi.single r 1)
  have hdot : dotProduct (v r) (fun j => dotProduct c (ret (Pi.single j 1))) = dotProduct c (ret (v r)) := by
    conv_rhs => rw [hvr, map_sum]
    simp only [dotProduct, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hdot, hret_vr, dotProduct_single, mul_one]

private lemma exists_unit_row0 {K : Type*} [Field K] {m : ℕ} (hm : 0 < m)
    (u : Fin m → K) (hu : u ≠ 0) :
    ∃ P : Units (Matrix (Fin m) (Fin m) K), P.1 ⟨0, hm⟩ = u := by
  classical
  let L : Submodule K (Fin m → K) := Submodule.span K {u}; obtain ⟨C, hLC⟩ := Submodule.exists_isCompl L
  have hC : finrank K C = m - 1 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq L C; rw [hLC.sup_eq_top, hLC.inf_eq_bot, finrank_top, finrank_bot, add_zero, finrank_span_singleton hu] at h; have hV : finrank K (Fin m → K) = m := by simp
    omega
  let bC := (Module.finBasis K C).reindex (finCongr hC); let Pmat : Matrix (Fin m) (Fin m) K := Matrix.of fun i => if hi : i.1 = 0 then u else (bC ⟨i.1 - 1, by omega⟩).1; have hrow0 : Pmat ⟨0, hm⟩ = u := by funext j; simp [Pmat]
  have hlin : LinearIndependent K (fun i : Fin m => Pmat i) := by
    rw [Fintype.linearIndependent_iff]; intro g hg; let i0 : Fin m := ⟨0, hm⟩; have hsplit := Finset.add_sum_erase Finset.univ (fun i : Fin m => g i • Pmat i) (Finset.mem_univ i0); rw [hg] at hsplit
    have hmemL : g i0 • Pmat i0 ∈ L := hrow0 ▸ L.smul_mem _ (Submodule.subset_span rfl)
    have hmemC : ∑ i ∈ Finset.univ.erase i0, g i • Pmat i ∈ C := C.sum_mem fun i hi => by
      have hne0 : i.1 ≠ 0 := fun h0 => Finset.ne_of_mem_erase hi (Fin.ext h0); have hPi : Pmat i = (bC ⟨i.1 - 1, by omega⟩).1 := by funext j; simp [Pmat, hne0]
      rw [hPi]; exact C.smul_mem _ (bC ⟨i.1 - 1, by omega⟩).2
    have h0L : g i0 • Pmat i0 = 0 := by have hinf : g i0 • Pmat i0 ∈ L ⊓ C := ⟨hmemL, (eq_neg_of_add_eq_zero_left hsplit) ▸ C.neg_mem hmemC⟩; rwa [hLC.inf_eq_bot, Submodule.mem_bot] at hinf
    have hg0 : g i0 = 0 := (smul_eq_zero.mp (by rwa [hrow0] at h0L)).resolve_right hu
    have hsumC0 : ∑ j : Fin (m - 1), g ⟨j.1 + 1, by omega⟩ • bC j = 0 := by
      apply Subtype.ext; rw [Submodule.coe_sum, ZeroMemClass.coe_zero]; have hser : ∑ i ∈ Finset.univ.erase i0, g i • Pmat i = 0 := by rwa [h0L, zero_add] at hsplit
      rw [← hser]
      refine Finset.sum_nbij (fun j : Fin (m - 1) => (⟨j.1 + 1, by omega⟩ : Fin m))
        (fun j _ => Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp [i0] at this; omega, Finset.mem_univ _⟩)
        (fun j₁ _ j₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun i hi => by
          have hne0 : i.1 ≠ 0 := fun h0 => Finset.ne_of_mem_erase hi (Fin.ext h0)
          exact ⟨⟨i.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
        (fun j _ => by
          have hP : Pmat ⟨j.1 + 1, by omega⟩ = (bC j).1 := by funext t; simp [Pmat]
          change (g ⟨j.1 + 1, by omega⟩ • bC j).1 = _; rw [SetLike.val_smul, hP])
    have hg_rest := Fintype.linearIndependent_iff.mp bC.linearIndependent _ hsumC0; intro i; by_cases hi0 : i.1 = 0
    · exact (Fin.ext hi0 : i = i0) ▸ hg0
    · rw [show i = ⟨(i.1 - 1) + 1, by omega⟩ from Fin.ext (by dsimp; omega)]; exact hg_rest ⟨i.1 - 1, by omega⟩
  have hdet_ne : Pmat.det ≠ 0 := fun hd => by
    have hdT : Pmatᵀ.det = 0 := by rwa [Matrix.det_transpose]
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdT; have h0 : ∑ i : Fin m, v i • Pmat i = 0 := funext fun j => by simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using congrFun hv0 j
    exact hv_ne (funext (Fintype.linearIndependent_iff.mp hlin v h0))
  exact ⟨((Matrix.isUnit_iff_isUnit_det Pmat).mpr (isUnit_iff_ne_zero.mpr hdet_ne)).unit, hrow0⟩

private lemma row0_inv_mulVec {K : Type*} [Field K] {m : ℕ} (hm : 0 < m)
    (P : Units (Matrix (Fin m) (Fin m) K)) (u : Fin m → K) (hP : P.1 ⟨0, hm⟩ = u) :
    ((P⁻¹).1)ᵀ *ᵥ u = Pi.single ⟨0, hm⟩ 1 := by
  have h1 : P.1ᵀ *ᵥ Pi.single ⟨0, hm⟩ (1 : K) = u := funext fun k => by simp [Matrix.mulVec_single, hP]
  rw [← h1, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, P.mul_inv, Matrix.transpose_one, Matrix.one_mulVec]

private lemma row0_outer_dot {K : Type*} [Field K] {b : ℕ}
    (P : Units (Matrix (Fin 3) (Fin 3) K)) (u : Fin 3 → K) (hP : P.1 0 = u)
    (a : Fin b → K) (X : Matrix (Fin 3) (Fin b) K) :
    matDot31 (Matrix.of fun i j => u i * a j) ((P⁻¹).1 * X) = dotProduct a (X 0) := by
  have hPu : ((P⁻¹).1)ᵀ *ᵥ u = (Pi.single (0 : Fin 3) (1 : K) : Fin 3 → K) := row0_inv_mulVec (by omega : 0 < 3) P u hP; rw [matDot31_mul_left]
  have hM : ((P⁻¹).1)ᵀ * (Matrix.of fun i j => u i * a j) =
      Matrix.of fun i j => (Pi.single (0 : Fin 3) (1 : K) : Fin 3 → K) i * a j :=
    Matrix.ext fun i j => by
      simp only [Matrix.mul_apply, Matrix.of_apply]; have hi : ∑ k : Fin 3, ((P⁻¹).1)ᵀ i k * u k = (Pi.single (0 : Fin 3) (1 : K) : Fin 3 → K) i := congrFun hPu i; rw [← hi, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hM]; simp only [matDot31, Matrix.of_apply, dotProduct]; rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi0; exact Finset.sum_eq_zero fun _ _ => by simp [Pi.single_eq_of_ne hi0]
  · intro hm; exact absurd (Finset.mem_univ 0) hm

private def transv3 {K : Type*} [Field K] (i j : Fin 3) (hij : i ≠ j) (t : K) :
    Units (Matrix (Fin 3) (Fin 3) K) where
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

private lemma gl3_hits_codim1 {K : Type*} [Field K]
    (A : Matrix (Fin 3) (Fin 3) K) (hA : A ≠ 0) (c : K) :
    ∃ P : Units (Matrix (Fin 3) (Fin 3) K), matDot31 A P.1 = c := by
  have ⟨i, j, hij⟩ : ∃ i j : Fin 3, A i j ≠ 0 := by by_contra h; push Not at h; exact hA (Matrix.ext fun i j => h i j)
  by_cases hne : i ≠ j
  · refine ⟨transv3 i j hne ((c - matDot31 A 1) * (A i j)⁻¹), ?_⟩
    simp only [transv3, matDot31_add_right, matDot31_smul_right, matDot31_single_right, mul_one]; field_simp [hij]; ring
  · push Not at hne; subst hne; let k : Fin 3 := if i = 0 then 1 else 0; have hik : i ≠ k := by fin_cases i <;> decide
    let Smat : Matrix (Fin 3) (Fin 3) K := Matrix.of fun r s => if Equiv.swap i k r = s then 1 else 0
    have hSS : Smat * Smat = 1 := by
      ext r s; simp only [Smat, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]; rw [Finset.sum_eq_single (Equiv.swap i k r)]
      · simp
      · intro m _ hm; simp [Ne.symm hm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    let S : Units (Matrix (Fin 3) (Fin 3) K) := ⟨Smat, Smat, hSS, hSS⟩
    have hES : Matrix.single i k (1 : K) * Smat = Matrix.single i i 1 := by
      ext r s; simp only [Matrix.mul_apply, Matrix.single, Smat, Matrix.of_apply]; rw [Finset.sum_eq_single k]
      · by_cases hri : i = r <;> by_cases hsi : i = s <;> simp [hri, hsi, Equiv.swap_apply_right]
      · intro m _ hmk; simp [Ne.symm hmk]
      · intro hm; exact absurd (Finset.mem_univ k) hm
    let t := (c - matDot31 A Smat) * (A i i)⁻¹; refine ⟨transv3 i k hik t * S, ?_⟩
    change matDot31 A ((1 + t • Matrix.single i k 1) * Smat) = c
    rw [add_mul, one_mul, Matrix.smul_mul, hES, matDot31_add_right, matDot31_smul_right,
      matDot31_single_right, mul_one]
    dsimp only [t]; field_simp [hij]; ring

private lemma trace_inv_add_trace_surjective_gl3 {K : Type*} [Field K]
    (A B : Matrix (Fin 3) (Fin 3) K) (hAB : A ≠ 0 ∨ B ≠ 0) (c : K) :
    ∃ P : Units (Matrix (Fin 3) (Fin 3) K), matDot31 A P.1 + matDot31 B (P⁻¹).1 = c := by
  let slope : Units (Matrix (Fin 3) (Fin 3) K) → Fin 3 → Fin 3 → K := fun P₀ i j => matDot31 A (P₀.1 * Matrix.single i j 1) - matDot31 B (Matrix.single i j 1 * (P₀⁻¹).1)
  have hslope_eq : ∀ P₀ i j, slope P₀ i j = (Aᵀ * P₀.1 - (P₀⁻¹).1 * Bᵀ) j i := fun P₀ i j => by
    simp only [slope, Matrix.sub_apply]
    rw [matDot31_mul_left A P₀.1 (Matrix.single i j 1), matDot31_single_right, mul_one,
      matDot31_mul_right B (Matrix.single i j 1) (P₀⁻¹).1, matDot31_single_right, mul_one]
    have h1 : (P₀.1ᵀ * A) i j = (Aᵀ * P₀.1) j i := by simp only [Matrix.mul_apply, Matrix.transpose_apply]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have h2 : (B * ((P₀⁻¹).1)ᵀ) i j = ((P₀⁻¹).1 * Bᵀ) j i := by simp only [Matrix.mul_apply, Matrix.transpose_apply]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [h1, h2]
  by_cases hex : ∃ (P₀ : Units (Matrix (Fin 3) (Fin 3) K)) (i j : Fin 3), i ≠ j ∧ slope P₀ i j ≠ 0
  · obtain ⟨P₀, i, j, hij, hne⟩ := hex; let t := (c - (matDot31 A P₀.1 + matDot31 B (P₀⁻¹).1)) * (slope P₀ i j)⁻¹; refine ⟨P₀ * transv3 i j hij t, ?_⟩
    have h1 : (P₀ * transv3 i j hij t).1 = P₀.1 + t • (P₀.1 * Matrix.single i j 1) := by change P₀.1 * (1 + t • Matrix.single i j 1) = _; rw [mul_add, mul_one, Matrix.mul_smul]
    have h2 : ((P₀ * transv3 i j hij t)⁻¹).1 = (P₀⁻¹).1 + (-t) • (Matrix.single i j 1 * (P₀⁻¹).1) := by rw [mul_inv_rev]; change (1 + (-t) • Matrix.single i j 1) * (P₀⁻¹).1 = _; rw [add_mul, one_mul, Matrix.smul_mul]
    rw [h1, h2, matDot31_add_right, matDot31_smul_right, matDot31_add_right, matDot31_smul_right]
    have hrew : matDot31 A P₀.1 + t * matDot31 A (P₀.1 * Matrix.single i j 1) +
        (matDot31 B (P₀⁻¹).1 + -t * matDot31 B (Matrix.single i j 1 * (P₀⁻¹).1)) =
        (matDot31 A P₀.1 + matDot31 B (P₀⁻¹).1) + t * slope P₀ i j := by simp only [slope]; ring
    rw [hrew]; dsimp only [t]; field_simp [hne]; ring
  · exfalso; push Not at hex
    have hD0 : ∀ (P₀ : Units (Matrix (Fin 3) (Fin 3) K)) (i j : Fin 3), i ≠ j →
        (Aᵀ * P₀.1 - (P₀⁻¹).1 * Bᵀ) j i = 0 := fun P₀ i j hij => by rw [← hslope_eq]; exact hex P₀ i j hij
    have h1_off : ∀ i j : Fin 3, i ≠ j → A i j = B i j := fun i j hij => by have h := hD0 1 i j hij; simp only [Units.val_one, inv_one, mul_one, one_mul, Matrix.sub_apply, Matrix.transpose_apply] at h; exact sub_eq_zero.mp h
    have htr : ∀ a b i j : Fin 3, a ≠ b → i ≠ j →
        (if i = b then A a j else 0) + (if j = a then B i b else 0) = 0 := fun a b i j hab hij => by
      have h1 := hD0 (transv3 a b hab 1) i j hij; have h0 : (Aᵀ * (1 : Matrix (Fin 3) (Fin 3) K) - (1 : Matrix (Fin 3) (Fin 3) K) * Bᵀ) j i = 0 := by simpa using hD0 1 i j hij
      have hdiff : ((Aᵀ * (transv3 a b hab 1).1 - ((transv3 a b hab 1)⁻¹).1 * Bᵀ) -
          (Aᵀ * (1 : Matrix (Fin 3) (Fin 3) K) - (1 : Matrix (Fin 3) (Fin 3) K) * Bᵀ) : Matrix (Fin 3) (Fin 3) K) j i = 0 := by
        simp only [Matrix.sub_apply] at h1 h0 ⊢; rw [h1, h0, sub_self]
      have hsimp : (Aᵀ * (transv3 a b hab 1).1 - ((transv3 a b hab 1)⁻¹).1 * Bᵀ) -
          (Aᵀ * (1 : Matrix (Fin 3) (Fin 3) K) - (1 : Matrix (Fin 3) (Fin 3) K) * Bᵀ) =
          Aᵀ * Matrix.single a b 1 + Matrix.single a b 1 * Bᵀ := by
        change (Aᵀ * (1 + (1 : K) • Matrix.single a b 1) - (1 + (-1 : K) • Matrix.single a b 1) * Bᵀ) -
          (Aᵀ * 1 - 1 * Bᵀ) = _
        simp only [one_smul, neg_smul, mul_add, add_mul, mul_one, one_mul, Matrix.neg_mul]; abel
      rw [hsimp, Matrix.add_apply] at hdiff
      have hL : (Aᵀ * Matrix.single a b (1 : K)) j i = if i = b then A a j else 0 := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.single, Matrix.of_apply]; rw [Finset.sum_eq_single a]
        · by_cases hib : i = b
          · subst hib; simp
          · simp [hib, Ne.symm hib]
        · intro k _ hka; simp [Ne.symm hka]
        · intro hm; exact absurd (Finset.mem_univ a) hm
      have hR : (Matrix.single a b (1 : K) * Bᵀ) j i = if j = a then B i b else 0 := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.single, Matrix.of_apply]; rw [Finset.sum_eq_single b]
        · by_cases hja : j = a
          · subst hja; simp
          · simp [hja, Ne.symm hja]
        · intro k _ hkb; simp [Ne.symm hkb]
        · intro hm; exact absurd (Finset.mem_univ b) hm
      rwa [hL, hR] at hdiff
    have hdiag_sum : ∀ a b : Fin 3, a ≠ b → A a a + B b b = 0 := fun a b hab => by simpa using htr a b b a hab hab.symm
    have hA_off : ∀ a d : Fin 3, a ≠ d → A a d = 0 := fun a d had => by
      have ⟨b, hba, hbd⟩ : ∃ b : Fin 3, a ≠ b ∧ b ≠ d := by fin_cases a <;> fin_cases d <;> decide
      have h := htr a b b d hba hbd; simp [had.symm] at h; exact h
    have hA_diag : ∀ a : Fin 3, A a a = A 0 0 := fun a => by
      fin_cases a
      · rfl
      · change A 1 1 = A 0 0; have h1 := hdiag_sum 1 2 (by decide); have h0 := hdiag_sum 0 2 (by decide); linear_combination h1 - h0
      · change A 2 2 = A 0 0; have h2 := hdiag_sum 2 1 (by decide); have h0 := hdiag_sum 0 1 (by decide); linear_combination h2 - h0
    have hB_diag : ∀ b : Fin 3, B b b = -A 0 0 := fun b => by
      fin_cases b
      · change B 0 0 = -A 0 0; have h := hdiag_sum 1 0 (by decide); rw [hA_diag 1] at h; linear_combination h
      · change B 1 1 = -A 0 0; have h := hdiag_sum 0 1 (by decide); linear_combination h
      · change B 2 2 = -A 0 0; have h := hdiag_sum 0 2 (by decide); linear_combination h
    let lam := A 0 0
    have hA_eq : A = lam • (1 : Matrix (Fin 3) (Fin 3) K) := Matrix.ext fun i j => by
      by_cases hij : i = j
      · subst hij; simp [lam, hA_diag i]
      · simp [hij, hA_off i j hij]
    have hB_eq : B = (-lam) • (1 : Matrix (Fin 3) (Fin 3) K) := Matrix.ext fun i j => by
      by_cases hij : i = j
      · subst hij; simp [lam, hB_diag i]
      · simp [hij, ← h1_off i j hij, hA_off i j hij]
    let C0 : Matrix (Fin 3) (Fin 3) K := ![![0, 1, 0], ![0, 0, 1], ![1, 1, 0]]; let C0i : Matrix (Fin 3) (Fin 3) K := ![![-1, 0, 1], ![1, 0, 0], ![0, 1, 0]]
    have hC1 : C0 * C0i = 1 := by
      ext i j; rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp [C0, C0i]
    have hC2 : C0i * C0 = 1 := by
      ext i j; rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp [C0, C0i]
    let P₀ : Units (Matrix (Fin 3) (Fin 3) K) := ⟨C0, C0i, hC1, hC2⟩; have hlam0 := hD0 P₀ 1 0 (by decide); rw [hA_eq, hB_eq] at hlam0
    simp only [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, one_mul, Matrix.mul_smul,
      mul_one, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, neg_mul, sub_neg_eq_add] at hlam0
    have h01 : P₀.1 0 1 = 1 ∧ (P₀⁻¹).1 0 1 = 0 := ⟨by change C0 0 1 = 1; simp [C0], by change C0i 0 1 = 0; simp [C0i]⟩; rw [h01.1, h01.2, mul_one, mul_zero, add_zero] at hlam0; rcases hAB with hA0 | hB0
    · exact hA0 (by rw [hA_eq, hlam0, zero_smul])
    · exact hB0 (by rw [hB_eq, hlam0, neg_zero, zero_smul])

private lemma matmul_33_codim1_surjective {K : Type*} [Field K]
    (A B T : Matrix (Fin 3) (Fin 3) K) (hAB : A ≠ 0 ∨ B ≠ 0) (c : K) :
    ∃ X Y : Matrix (Fin 3) (Fin 3) K, X * Yᵀ = T ∧ matDot31 A X + matDot31 B Y = c := by
  by_cases h1 : A ≠ 0 ∨ (T * B)ᵀ ≠ 0
  · obtain ⟨P, hP⟩ := trace_inv_add_trace_surjective_gl3 A (T * B)ᵀ h1 c; refine ⟨P.1, ((P⁻¹).1 * T)ᵀ, ?_, ?_⟩
    · rw [Matrix.transpose_transpose, ← Matrix.mul_assoc, P.mul_inv, one_mul]
    · have hBY : matDot31 B ((P⁻¹).1 * T)ᵀ = matDot31 (T * B)ᵀ (P⁻¹).1 := by
        rw [matDot31_transpose, matDot31_mul_right Bᵀ (P⁻¹).1 T, Matrix.transpose_mul]
      rw [hBY]; exact hP
  · push Not at h1; obtain ⟨P, hP⟩ := gl3_hits_codim1 B (hAB.resolve_left (not_not.mpr h1.1)) c; refine ⟨T * ((P⁻¹).1)ᵀ, P.1, ?_, ?_⟩
    · rw [Matrix.mul_assoc, ← Matrix.transpose_mul, P.mul_inv, Matrix.transpose_one, mul_one]
    · rw [h1.1, matDot31_zero_left, zero_add]; exact hP

/-! ### 4.2 Rank-1 Rigidity & Avoiding-`n` Lemma for `3 × 4` Pencils -/

private lemma rank_one_rigidity_general {K : Type*} [Field K] {b : ℕ}
    (S : Submodule K (Matrix (Fin 3) (Fin b) K)) (hdim : 2 ≤ finrank K S)
    (hle1 : ∀ n : Fin b → K, finrank K (S.map (evalMatRight n)) ≤ 1) :
    ∃ u : Fin 3 → K, u ≠ 0 ∧ ∀ M ∈ S, ∃ w : Fin b → K, M = Matrix.of fun i j => u i * w j := by
  classical
  have hcollin : ∀ (n : Fin b → K) (M₁ M₂ : Matrix (Fin 3) (Fin b) K),
      M₁ ∈ S → M₂ ∈ S → M₁ *ᵥ n ≠ 0 → ∃ c : K, M₂ *ᵥ n = c • (M₁ *ᵥ n) := fun n M₁ M₂ h₁ h₂ hne => by
    have hle : Submodule.span K {M₁ *ᵥ n} ≤ S.map (evalMatRight n) := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.mem_map.mpr ⟨M₁, h₁, rfl⟩))
    have hEq := Submodule.eq_of_le_of_finrank_le hle (by rw [finrank_span_singleton hne]; exact hle1 n); rcases Submodule.mem_span_singleton.mp (hEq ▸ Submodule.mem_map.mpr ⟨M₂, h₂, rfl⟩) with ⟨c, hc⟩; exact ⟨c, hc.symm⟩
  have hrank1 : ∀ M ∈ S, ∀ n₁ n₂ : Fin b → K, M *ᵥ n₁ ≠ 0 → ∃ c : K, M *ᵥ n₂ = c • (M *ᵥ n₁) := by
    intro M hM n₁ n₂ hne1; by_contra hnot; push Not at hnot; have hind : LinearIndependent K ![M *ᵥ n₁, M *ᵥ n₂] := li_two_of_not_smul hne1 hnot
    have hne2 : M *ᵥ n₂ ≠ 0 := fun h0 => one_ne_zero (Fintype.linearIndependent_iff.mp hind ![0, 1] (by simp [h0]) 1)
    have hS_le : S ≤ Submodule.span K {M} := fun M₂ hM₂ => by
      obtain ⟨c₁, hc₁⟩ := hcollin n₁ M M₂ hM hM₂ hne1; obtain ⟨c₂, hc₂⟩ := hcollin n₂ M M₂ hM hM₂ hne2
      have hne12 : M *ᵥ (n₁ + n₂) ≠ 0 := fun h0 => by rw [Matrix.mulVec_add] at h0; exact one_ne_zero (Fintype.linearIndependent_iff.mp hind ![1, 1] (by simp [h0]) 0)
      obtain ⟨c₃, hc₃⟩ := hcollin (n₁ + n₂) M M₂ hM hM₂ hne12; rw [Matrix.mulVec_add, Matrix.mulVec_add, smul_add, hc₁, hc₂] at hc₃
      have hsub12 : (c₁ - c₃) • (M *ᵥ n₁) + (c₂ - c₃) • (M *ᵥ n₂) = 0 := by
        have h : (c₁ - c₃) • (M *ᵥ n₁) + (c₂ - c₃) • (M *ᵥ n₂) = (c₁ • (M *ᵥ n₁) + c₂ • (M *ᵥ n₂)) - (c₃ • (M *ᵥ n₁) + c₃ • (M *ᵥ n₂)) := by simp only [sub_smul]; abel
        rw [h, hc₃, sub_self]
      have hcoef := Fintype.linearIndependent_iff.mp hind ![c₁ - c₃, c₂ - c₃] (by simpa using hsub12); have hc12 : c₁ = c₂ := (sub_eq_zero.mp (by simpa using hcoef 0)).trans (sub_eq_zero.mp (by simpa using hcoef 1)).symm
      rw [Submodule.mem_span_singleton]; refine ⟨c₁, Matrix.ext fun i j => ?_⟩
      suffices hmv : ∀ n : Fin b → K, M₂ *ᵥ n = c₁ • (M *ᵥ n) by
        simpa [Matrix.mulVec_single, mul_one, Matrix.smul_apply] using (congrFun (hmv (Pi.single j 1)) i).symm
      intro n
      by_cases hMn : M *ᵥ n = 0
      · obtain ⟨d₁, hd₁⟩ := hcollin (n₁ + n) M M₂ hM hM₂ (by rw [Matrix.mulVec_add, hMn, add_zero]; exact hne1); obtain ⟨d₂, hd₂⟩ := hcollin (n₂ + n) M M₂ hM hM₂ (by rw [Matrix.mulVec_add, hMn, add_zero]; exact hne2)
        rw [Matrix.mulVec_add, Matrix.mulVec_add, hMn, add_zero, hc₁] at hd₁; rw [Matrix.mulVec_add, Matrix.mulVec_add, hMn, add_zero, hc₂] at hd₂; have hm1 : M₂ *ᵥ n = (d₁ - c₁) • (M *ᵥ n₁) := by rw [sub_smul]; exact eq_sub_of_add_eq' hd₁
        have hm2 : M₂ *ᵥ n = (d₂ - c₂) • (M *ᵥ n₂) := by rw [sub_smul]; exact eq_sub_of_add_eq' hd₂
        have h0 : (d₁ - c₁) • (M *ᵥ n₁) + (-(d₂ - c₂)) • (M *ᵥ n₂) = 0 := by rw [← hm1, neg_smul, ← hm2, add_neg_cancel]
        have hdc := Fintype.linearIndependent_iff.mp hind ![d₁ - c₁, -(d₂ - c₂)] (by simpa using h0); rw [hm1, show d₁ - c₁ = 0 by simpa using hdc 0, zero_smul, hMn, smul_zero]
      · obtain ⟨cn, hcn⟩ := hcollin n M M₂ hM hM₂ hMn
        by_cases hdep1 : ∃ t : K, M *ᵥ n = t • (M *ᵥ n₁)
        · rcases hdep1 with ⟨t, ht⟩; have ht0 : t ≠ 0 := fun h0 => hMn (by rw [ht, h0, zero_smul])
          have hne_n2 : M *ᵥ (n + n₂) ≠ 0 := fun h0 => by rw [Matrix.mulVec_add, ht] at h0; exact one_ne_zero (Fintype.linearIndependent_iff.mp hind ![t, 1] (by simp [h0]) 1)
          obtain ⟨d, hd⟩ := hcollin (n + n₂) M M₂ hM hM₂ hne_n2; rw [Matrix.mulVec_add, Matrix.mulVec_add, smul_add, hcn, hc₂, ht, smul_smul, smul_smul] at hd
          have hsub_n : (cn * t - d * t) • (M *ᵥ n₁) + (c₂ - d) • (M *ᵥ n₂) = 0 := by
            have h : (cn * t - d * t) • (M *ᵥ n₁) + (c₂ - d) • (M *ᵥ n₂) =
                ((cn * t) • (M *ᵥ n₁) + c₂ • (M *ᵥ n₂)) - ((d * t) • (M *ᵥ n₁) + d • (M *ᵥ n₂)) := by simp only [sub_smul]; abel
            rw [h, hd, sub_self]
          have hc' := Fintype.linearIndependent_iff.mp hind ![cn * t - d * t, c₂ - d] (by simpa using hsub_n); have hd_eq : c₂ = d := sub_eq_zero.mp (by simpa using hc' 1)
          have hcn_eq : cn = d := mul_right_cancel₀ ht0 (sub_eq_zero.mp (by simpa using hc' 0)); rw [hcn, hcn_eq, ← hd_eq, hc12]
        · have hne_n1 : M *ᵥ (n + n₁) ≠ 0 := fun h0 => hdep1 ⟨-1, by rw [Matrix.mulVec_add] at h0; rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_left h0⟩
          obtain ⟨d, hd⟩ := hcollin (n + n₁) M M₂ hM hM₂ hne_n1; rw [Matrix.mulVec_add, Matrix.mulVec_add, smul_add, hcn, hc₁] at hd
          have h0 : (cn - d) • (M *ᵥ n) = (d - c₁) • (M *ᵥ n₁) := by
            have h : (cn - d) • (M *ᵥ n) - (d - c₁) • (M *ᵥ n₁) = (cn • (M *ᵥ n) + c₁ • (M *ᵥ n₁)) - (d • (M *ᵥ n) + d • (M *ᵥ n₁)) := by simp only [sub_smul]; abel
            exact sub_eq_zero.mp (by rw [h, hd, sub_self])
          have hcd : cn = d := by
            by_contra hne_cd; refine hdep1 ⟨(cn - d)⁻¹ * (d - c₁), ?_⟩
            have h := congrArg ((cn - d)⁻¹ • ·) h0
            rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne_cd), one_smul, smul_smul] at h
          have hdc : d = c₁ := by rw [hcd, sub_self, zero_smul] at h0; exact sub_eq_zero.mp ((smul_eq_zero.mp h0.symm).resolve_right hne1)
          rw [hcn, hcd, hdc]
    have hle : finrank K S ≤ 1 := (Submodule.finrank_mono hS_le).trans (finrank_span_singleton_le1 M); omega
  obtain ⟨M₀, hM₀S, hM₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := S)
    (fun hbot => by rw [hbot, finrank_bot] at hdim; omega)
  have hfactor : ∀ M ∈ S, M ≠ 0 → ∃ u : Fin 3 → K, ∃ w : Fin b → K,
      u ≠ 0 ∧ w ≠ 0 ∧ M = Matrix.of fun i j => u i * w j := fun M hMS hMne => by
    have ⟨i₀, j₀, hij₀⟩ : ∃ i₀ j₀, M i₀ j₀ ≠ 0 := by by_contra h; push Not at h; exact hMne (Matrix.ext fun i j => h i j)
    let u : Fin 3 → K := fun i => M i j₀; have hu_ne : u ≠ 0 := fun h0 => hij₀ (congrFun h0 i₀); have hM_e : M *ᵥ Pi.single j₀ 1 ≠ 0 := fun h0 => hu_ne (funext fun i => by simpa [u, Matrix.mulVec_single] using congrFun h0 i)
    choose w hw using fun j : Fin b => hrank1 M hMS (Pi.single j₀ 1) (Pi.single j 1) hM_e; have hEq : M = Matrix.of fun i j => u i * w j := Matrix.ext fun i j => by simpa [u, Matrix.mulVec_single, mul_comm] using congrFun (hw j) i
    exact ⟨u, w, hu_ne, fun h0 => hMne (by rw [hEq]; ext i j; simp [h0]), hEq⟩
  obtain ⟨u₀, w₀, hu₀, hw₀, hM₀_eq⟩ := hfactor M₀ hM₀S hM₀_ne; refine ⟨u₀, hu₀, fun M hMS => ?_⟩
  by_cases hM0 : M = 0
  · exact ⟨0, by rw [hM0]; ext i j; simp⟩
  · obtain ⟨u, w, _, hw, hMeq⟩ := hfactor M hMS hM0
    have ⟨n, hn₀, hn⟩ : ∃ n : Fin b → K, dotProduct w₀ n ≠ 0 ∧ dotProduct w n ≠ 0 := by
      by_cases hdep : ∃ a : K, w = a • w₀
      · rcases hdep with ⟨a, rfl⟩; have ha0 : a ≠ 0 := fun h0 => hw (by rw [h0, zero_smul]); have ⟨j, hj⟩ : ∃ j, w₀ j ≠ 0 := by by_contra h; push Not at h; exact hw₀ (funext h)
        exact ⟨Pi.single j 1, by simpa [dotProduct_single] using hj, by simpa [dotProduct_single, Pi.smul_apply, smul_eq_mul] using mul_ne_zero ha0 hj⟩
      · push Not at hdep; obtain ⟨n, hn⟩ := dot_surj_of_li ![w₀, w] (li_two_of_not_smul hw₀ hdep) ![1, 1]; exact ⟨n, by simpa using hn 0 ▸ one_ne_zero, by simpa using hn 1 ▸ one_ne_zero⟩
    have hM₀n : M₀ *ᵥ n = dotProduct w₀ n • u₀ := funext fun i => by simp only [hM₀_eq, Matrix.mulVec, Matrix.of_apply, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hMn : M *ᵥ n = dotProduct w n • u := funext fun i => by simp only [hMeq, Matrix.mulVec, Matrix.of_apply, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    obtain ⟨c, hc⟩ := hcollin n M₀ M hM₀S hMS (by rw [hM₀n]; exact smul_ne_zero hn₀ hu₀); rw [hMn, hM₀n] at hc
    have hu_eq : u = ((dotProduct w n)⁻¹ * c * dotProduct w₀ n) • u₀ := by
      have h := congrArg ((dotProduct w n)⁻¹ • ·) hc
      rwa [smul_smul, inv_mul_cancel₀ hn, one_smul, smul_smul, smul_smul] at h
    refine ⟨((dotProduct w n)⁻¹ * c * dotProduct w₀ n) • w, ?_⟩
    rw [hMeq, hu_eq]; ext i j; simp only [Matrix.of_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma exists_two_avoiding_n_of_dim2 {K : Type*} [Field K]
    (U₀ U₁ : Matrix (Fin 3) (Fin 4) K) (n₁ : Fin 4 → K) (hli1 : LinearIndependent K ![U₀ *ᵥ n₁, U₁ *ᵥ n₁]) :
    ∃ n₂ : Fin 4 → K, (∀ a : K, n₂ ≠ a • n₁) ∧ LinearIndependent K ![U₀ *ᵥ n₂, U₁ *ᵥ n₂] := by
  classical
  have hn1_ne : n₁ ≠ 0 := fun h0 => one_ne_zero (Fintype.linearIndependent_iff.mp hli1 ![1, 0] (by simp [h0]) 0); by_contra hbad; push Not at hbad
  obtain ⟨P, hP0⟩ := exists_unit_row0 (by omega : 0 < 4) n₁ hn1_ne; let hvec : Fin 3 → (Fin 4 → K) := fun k => P.1 k.succ
  have hP_li : LinearIndependent K (fun i : Fin 4 => P.1 i) := by
    rw [Fintype.linearIndependent_iff]; intro g hg; have hmul : P.1ᵀ *ᵥ g = 0 := funext fun j => by simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using congrFun hg j
    have hg0 : g = 0 := by
      have := congrArg (((P⁻¹).1)ᵀ *ᵥ ·) hmul
      rwa [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, P.mul_inv, Matrix.transpose_one, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    intro i; exact congrFun hg0 i
  have hnot_col : ∀ x : Fin 3 → K, x ≠ 0 → ∀ a : K, ∑ k : Fin 3, x k • hvec k ≠ a • n₁ := fun x hx a heq => by
    let g : Fin 4 → K := Fin.cons (-a) x
    have hg0 : ∑ i : Fin 4, g i • P.1 i = 0 := by rw [Fin.sum_univ_succ]; simp only [g, Fin.cons_zero, Fin.cons_succ]; change (-a) • P.1 ⟨0, by omega⟩ + ∑ k : Fin 3, x k • hvec k = 0; rw [hP0, neg_smul, heq, neg_add_cancel]
    exact hx (funext fun k => by simpa [g] using Fintype.linearIndependent_iff.mp hP_li g hg0 k.succ)
  have hnot_col_add : ∀ x : Fin 3 → K, x ≠ 0 → ∀ a : K, n₁ + ∑ k : Fin 3, x k • hvec k ≠ a • n₁ := fun x hx a heq =>
    hnot_col x hx (a - 1) (by rw [sub_smul, one_smul]; exact eq_sub_of_add_eq' heq)
  let A₀ : Matrix (Fin 3) (Fin 3) K := Matrix.of fun i k => (U₀ *ᵥ hvec k) i; let A₁ : Matrix (Fin 3) (Fin 3) K := Matrix.of fun i k => (U₁ *ᵥ hvec k) i
  have hAmul : ∀ (U : Matrix (Fin 3) (Fin 4) K) (x : Fin 3 → K),
      (Matrix.of fun i k => (U *ᵥ hvec k) i) *ᵥ x = U *ᵥ (∑ k : Fin 3, x k • hvec k) := fun U x => by
    ext i; simp only [Matrix.mulVec, Matrix.of_apply, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hdep_all : ∀ x : Fin 3 → K, finrank K ((Submodule.span K {A₀, A₁}).map (evalMatRight x)) ≤ 1 := fun x => by
    have hsp : (Submodule.span K {A₀, A₁}).map (evalMatRight x) = Submodule.span K {A₀ *ᵥ x, A₁ *ᵥ x} := by rw [Submodule.map_span, Set.image_pair]; rfl
    rw [hsp]
    by_cases hx0 : x = 0
    · subst hx0; have hbot : Submodule.span K {A₀ *ᵥ (0 : Fin 3 → K), A₁ *ᵥ 0} = ⊥ := by simp
      rw [hbot, finrank_bot]; omega
    · by_cases h0 : A₀ *ᵥ x = 0
      · rw [h0, show ({(0 : Fin 3 → K), A₁ *ᵥ x} : Set (Fin 3 → K)) = insert 0 {A₁ *ᵥ x} from rfl, Submodule.span_insert_zero]; exact finrank_span_singleton_le1 _
      · have hex : ∃ c : K, A₁ *ᵥ x = c • (A₀ *ᵥ x) := by
          by_contra hc; push Not at hc
          exact hbad (∑ k : Fin 3, x k • hvec k) (hnot_col x hx0)
            (by rw [← hAmul U₀ x, ← hAmul U₁ x]; exact li_two_of_not_smul h0 hc)
        rcases hex with ⟨c, hc⟩
        have hle : Submodule.span K {A₀ *ᵥ x, A₁ *ᵥ x} ≤ Submodule.span K {A₀ *ᵥ x} :=
          Submodule.span_le.mpr (Set.pair_subset (Submodule.subset_span rfl)
            (hc ▸ Submodule.smul_mem _ c (Submodule.subset_span rfl)))
        exact (Submodule.finrank_mono hle).trans (finrank_span_singleton_le1 _)
  by_cases hdim2 : 2 ≤ finrank K (Submodule.span K {A₀, A₁})
  · obtain ⟨u, _, hfact⟩ := rank_one_rigidity_general (Submodule.span K {A₀, A₁}) hdim2 hdep_all; obtain ⟨w₀, hw₀⟩ := hfact A₀ (Submodule.subset_span (Or.inl rfl))
    obtain ⟨w₁, hw₁⟩ := hfact A₁ (Submodule.subset_span (Or.inr rfl)); obtain ⟨x, hxne, hwx⟩ := exists_ker_ne_zero (by omega : 2 < 3) ![w₀, w₁]
    have hU0x : U₀ *ᵥ (∑ k : Fin 3, x k • hvec k) = 0 := by
      rw [← hAmul U₀ x]; change A₀ *ᵥ x = 0; rw [hw₀]; ext i; simp only [Matrix.mulVec, Matrix.of_apply, dotProduct, Pi.zero_apply]
      rw [show ∑ j : Fin 3, u i * w₀ j * x j = u i * dotProduct w₀ x by simp [dotProduct, Finset.mul_sum, mul_assoc],
        show dotProduct w₀ x = 0 from hwx 0, mul_zero]
    have hU1x : U₁ *ᵥ (∑ k : Fin 3, x k • hvec k) = 0 := by
      rw [← hAmul U₁ x]; change A₁ *ᵥ x = 0; rw [hw₁]; ext i; simp only [Matrix.mulVec, Matrix.of_apply, dotProduct, Pi.zero_apply]
      rw [show ∑ j : Fin 3, u i * w₁ j * x j = u i * dotProduct w₁ x by simp [dotProduct, Finset.mul_sum, mul_assoc],
        show dotProduct w₁ x = 0 from hwx 1, mul_zero]
    exact hbad (n₁ + ∑ k : Fin 3, x k • hvec k) (hnot_col_add x hxne)
      (by simpa [Matrix.mulVec_add, hU0x, hU1x] using hli1)
  · have hdepA : ∃ c₀ c₁ : K, (c₀ ≠ 0 ∨ c₁ ≠ 0) ∧ c₀ • A₀ + c₁ • A₁ = 0 := by
      by_contra hliA; push Not at hliA
      have hli : LinearIndependent K ![A₀, A₁] := by
        rw [Fintype.linearIndependent_iff]; intro g hg; by_contra hne; push Not at hne; rcases hne with ⟨i, hi⟩; exact hliA (g 0) (g 1) (by fin_cases i; exact Or.inl hi; exact Or.inr hi) (by simpa [Fin.sum_univ_two] using hg)
      have hfr := finrank_span_eq_card hli
      have hrg : Set.range ![A₀, A₁] = {A₀, A₁} := by
        ext M; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨fun h => h.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm),
               fun h => h.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)⟩
      rw [hrg] at hfr; simp at hfr; omega
    obtain ⟨c₀, c₁, hcne, hcA⟩ := hdepA; let M' : Matrix (Fin 3) (Fin 4) K := c₀ • U₀ + c₁ • U₁; let M'' : Matrix (Fin 3) (Fin 4) K := if c₀ ≠ 0 then U₁ else U₀
    have hM'_H : ∀ x : Fin 3 → K, M' *ᵥ (∑ k : Fin 3, x k • hvec k) = 0 := fun x => by
      simp only [M', Matrix.add_mulVec, Matrix.smul_mulVec, ← hAmul U₀ x, ← hAmul U₁ x]; change c₀ • (A₀ *ᵥ x) + c₁ • (A₁ *ᵥ x) = 0; rw [← Matrix.smul_mulVec, ← Matrix.smul_mulVec, ← Matrix.add_mulVec, hcA, Matrix.zero_mulVec]
    have hliM : LinearIndependent K ![M' *ᵥ n₁, M'' *ᵥ n₁] := by
      rw [Fintype.linearIndependent_iff]; intro g hg; simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
      by_cases hc0 : c₀ ≠ 0
      · have hEq : (g 0 * c₀) • (U₀ *ᵥ n₁) + (g 0 * c₁ + g 1) • (U₁ *ᵥ n₁) = 0 := by
          dsimp only [M', M''] at hg; split_ifs at hg; simp only [Matrix.add_mulVec, Matrix.smul_mulVec, smul_add, smul_smul] at hg; rw [add_smul]; convert hg using 1; abel
        have hcoef := Fintype.linearIndependent_iff.mp hli1 ![g 0 * c₀, g 0 * c₁ + g 1] (by simpa using hEq)
        have hg0 : g 0 = 0 := (mul_eq_zero.mp (by simpa using hcoef 0)).resolve_right hc0; have hg1 : g 1 = 0 := by have h := hcoef 1; simp [hg0] at h; exact h
        intro i; fin_cases i <;> assumption
      · push Not at hc0; have hc1 : c₁ ≠ 0 := hcne.resolve_left (not_not.mpr hc0)
        have hEq : g 1 • (U₀ *ᵥ n₁) + (g 0 * c₁) • (U₁ *ᵥ n₁) = 0 := by simp only [M', M'', hc0, ne_eq, not_true_eq_false, ↓reduceIte] at hg; simp only [zero_smul, zero_add, Matrix.smul_mulVec, smul_smul] at hg; rw [add_comm]; exact hg
        have hcoef := Fintype.linearIndependent_iff.mp hli1 ![g 1, g 0 * c₁] (by simpa using hEq); have hg1 : g 1 = 0 := by simpa using hcoef 0
        have hg0 : g 0 = 0 := (mul_eq_zero.mp (by simpa using hcoef 1)).resolve_right hc1; intro i; fin_cases i <;> assumption
    have hM'n1_ne : M' *ᵥ n₁ ≠ 0 := fun h0 => one_ne_zero (Fintype.linearIndependent_iff.mp hliM ![1, 0] (by simp [h0]) 0)
    have hcomb_bad : ∀ x : Fin 3 → K, x ≠ 0 → ∃ t : K, M'' *ᵥ (n₁ + ∑ k : Fin 3, x k • hvec k) = t • (M' *ᵥ n₁) := fun x hx => by
      let v := n₁ + ∑ k : Fin 3, x k • hvec k; have hM'v : M' *ᵥ v = M' *ᵥ n₁ := by simp only [v, Matrix.mulVec_add, hM'_H x, add_zero]
      by_contra hnot; push Not at hnot; apply hbad v (hnot_col_add x hx); have hliMv : LinearIndependent K ![M' *ᵥ v, M'' *ᵥ v] := hM'v ▸ li_two_of_not_smul hM'n1_ne hnot
      rw [Fintype.linearIndependent_iff]; intro g hg; simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
      by_cases hc0 : c₀ ≠ 0
      · have hab : (c₀⁻¹ * g 0) • (M' *ᵥ v) + (g 1 - c₀⁻¹ * g 0 * c₁) • (M'' *ᵥ v) = 0 := by
          dsimp only [M', M'']; split_ifs; simp only [Matrix.add_mulVec, Matrix.smul_mulVec, smul_add, smul_smul, sub_smul]; have h1 : c₀⁻¹ * g 0 * c₀ = g 0 := by field_simp [hc0]
          have h2 : (c₀⁻¹ * g 0 * c₀) • (U₀ *ᵥ v) + (c₀⁻¹ * g 0 * c₁) • (U₁ *ᵥ v) + (g 1 • (U₁ *ᵥ v) - (c₀⁻¹ * g 0 * c₁) • (U₁ *ᵥ v)) = g 0 • (U₀ *ᵥ v) + g 1 • (U₁ *ᵥ v) := by rw [h1]; abel
          rw [h2, hg]
        have hcf := Fintype.linearIndependent_iff.mp hliMv ![c₀⁻¹ * g 0, g 1 - c₀⁻¹ * g 0 * c₁] (by simpa using hab)
        have hg0 : g 0 = 0 := (mul_eq_zero.mp (by simpa using hcf 0)).resolve_left (inv_ne_zero hc0); have hg1 : g 1 = 0 := by have h := hcf 1; simp [hg0] at h; exact h
        intro i; fin_cases i <;> assumption
      · push Not at hc0; have hc1 : c₁ ≠ 0 := hcne.resolve_left (not_not.mpr hc0)
        have hab : (c₁⁻¹ * g 1) • (M' *ᵥ v) + g 0 • (M'' *ᵥ v) = 0 := by
          simp only [M', M'', hc0, ne_eq, not_true_eq_false, ↓reduceIte]; simp only [zero_smul, zero_add, Matrix.smul_mulVec, smul_smul]; rw [show c₁⁻¹ * g 1 * c₁ = g 1 by field_simp [hc1], add_comm]; exact hg
        have hcf := Fintype.linearIndependent_iff.mp hliMv ![c₁⁻¹ * g 1, g 0] (by simpa using hab); have hg1 : g 1 = 0 := (mul_eq_zero.mp (by simpa using hcf 0)).resolve_left (inv_ne_zero hc1); have hg0 : g 0 = 0 := by simpa using hcf 1
        intro i; fin_cases i <;> assumption
    obtain ⟨t₁, ht₁⟩ := hcomb_bad ![1, 0, 0] (fun h => one_ne_zero (congrFun h 0)); obtain ⟨t₂, ht₂⟩ := hcomb_bad ![0, 1, 0] (fun h => one_ne_zero (congrFun h 1)); obtain ⟨t₃, ht₃⟩ := hcomb_bad ![1, 1, 0] (fun h => one_ne_zero (congrFun h 0))
    have hsum_v : M'' *ᵥ n₁ = (t₁ + t₂ - t₃) • (M' *ᵥ n₁) := by
      have hs : (∑ k : Fin 3, (![1, 1, 0] : Fin 3 → K) k • hvec k) =
          (∑ k : Fin 3, (![1, 0, 0] : Fin 3 → K) k • hvec k) + (∑ k : Fin 3, (![0, 1, 0] : Fin 3 → K) k • hvec k) := by
        simp [Fin.sum_univ_three]
      rw [Matrix.mulVec_add] at ht₁ ht₂ ht₃; rw [hs, Matrix.mulVec_add] at ht₃
      have hsub := congrArg₂ (· - ·) (congrArg₂ (· + ·) ht₁ ht₂) ht₃
      have hL : (M'' *ᵥ n₁ + M'' *ᵥ ∑ k : Fin 3, (![1, 0, 0] : Fin 3 → K) k • hvec k) +
          (M'' *ᵥ n₁ + M'' *ᵥ ∑ k : Fin 3, (![0, 1, 0] : Fin 3 → K) k • hvec k) -
          (M'' *ᵥ n₁ + (M'' *ᵥ ∑ k : Fin 3, (![1, 0, 0] : Fin 3 → K) k • hvec k +
            M'' *ᵥ ∑ k : Fin 3, (![0, 1, 0] : Fin 3 → K) k • hvec k)) = M'' *ᵥ n₁ := by abel
      rw [hL, show t₁ • (M' *ᵥ n₁) + t₂ • (M' *ᵥ n₁) - t₃ • (M' *ᵥ n₁) = (t₁ + t₂ - t₃) • (M' *ᵥ n₁) by rw [sub_smul, add_smul]] at hsub; exact hsub
    exact neg_ne_zero.mpr one_ne_zero (Fintype.linearIndependent_iff.mp hliM ![t₁ + t₂ - t₃, -1] (by simp [hsum_v]) 1)

/-! ### 4.3 One-Row Codim-3 Surjectivity (`K^4 × K^4` + `3 × 4` Schur Extension) -/

private lemma nondeg_realize_22 {K : Type*} [Field K]
    (A₁ A₂ : Submodule K (Fin 4 → K)) (hdim₁ : 2 ≤ finrank K A₁)
    (hnd : ∀ v ∈ A₁, (∀ w ∈ A₂, dotProduct v w = 0) → v = 0) (M : Matrix (Fin 2) (Fin 2) K) :
    ∃ (x y : Fin 2 → (Fin 4 → K)), (∀ i, x i ∈ A₁) ∧ (∀ j, y j ∈ A₂) ∧ ∀ i j, dotProduct (x i) (y j) = M i j := by
  classical
  let b₁ := Module.finBasis K A₁; let x : Fin 2 → (Fin 4 → K) := fun i => (b₁ ⟨i.1, by omega⟩).1; have hx_mem : ∀ i, x i ∈ A₁ := fun i => (b₁ ⟨i.1, by omega⟩).2
  have hx_li : LinearIndependent K x := by
    have hsub := b₁.linearIndependent.comp (fun i : Fin 2 => (⟨i.1, by omega⟩ : Fin (finrank K A₁)))
      (fun a b h => Fin.ext (by simpa using congrArg Fin.val h))
    rw [Fintype.linearIndependent_iff] at hsub ⊢; intro g hg; exact hsub g (Subtype.ext (by rw [Submodule.coe_sum, ZeroMemClass.coe_zero]; exact hg))
  let φ : A₂ →ₗ[K] (Fin 2 → K) := (dotLin x).comp A₂.subtype
  have hφ_surj : Function.Surjective φ := by
    by_contra hns
    have hlt : finrank K (LinearMap.range φ) < 2 := by
      have hle : finrank K (LinearMap.range φ) ≤ 2 := (Submodule.finrank_le _).trans (by simp); by_contra hge; exact hns (LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega)))
    have ⟨c, hcne, hcorth⟩ : ∃ c : Fin 2 → K, c ≠ 0 ∧ ∀ w ∈ A₂, c 0 * dotProduct (x 0) w + c 1 * dotProduct (x 1) w = 0 := by
      by_cases hbot : LinearMap.range φ = ⊥
      · refine ⟨![1, 0], fun h0 => one_ne_zero (congrFun h0 0), fun w hw => ?_⟩
        have h0 : φ ⟨w, hw⟩ = 0 := (Submodule.mem_bot K).mp (hbot ▸ LinearMap.mem_range_self φ ⟨w, hw⟩); have h00 : dotProduct (x 0) w = 0 := congrFun h0 0; simp [h00]
      · obtain ⟨u, huR, hune⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
        have hEq := (Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr huR))
          (by rw [finrank_span_singleton hune]; omega)).symm
        refine ⟨![-u 1, u 0], fun h0 => hune (funext fun i => by
            fin_cases i
            · exact congrFun h0 1
            · exact neg_eq_zero.mp (congrFun h0 0)), fun w hw => ?_⟩
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hEq ▸ LinearMap.mem_range_self φ ⟨w, hw⟩); have h0 : a * u 0 = dotProduct (x 0) w := congrFun ha 0
        have h1 : a * u 1 = dotProduct (x 1) w := congrFun ha 1; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← h0, ← h1]; ring
    have hv0 : c 0 • x 0 + c 1 • x 1 = 0 := hnd _ (A₁.add_mem (A₁.smul_mem _ (hx_mem 0)) (A₁.smul_mem _ (hx_mem 1))) fun w hw => by rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]; exact hcorth w hw
    exact hcne (funext (Fintype.linearIndependent_iff.mp hx_li c (by simpa [Fin.sum_univ_two] using hv0)))
  choose y hy using fun j : Fin 2 => hφ_surj (fun i => M i j); exact ⟨x, fun j => (y j).1, hx_mem, fun j => (y j).2, fun i j => congrFun (hy j) i⟩

private lemma schur_extend_34 {K : Type*} [Field K]
    (x₀ y₀ : Fin 4 → K) (hx₀ : x₀ ≠ 0) (hy₀ : y₀ ≠ 0)
    (T : Matrix (Fin 3) (Fin 3) K) (h00 : dotProduct x₀ y₀ = T 0 0) :
    ∃ X Y : Matrix (Fin 3) (Fin 4) K, X 0 = x₀ ∧ Y 0 = y₀ ∧ X * Yᵀ = T := by
  classical
  have hperp_orth : ∀ (v : Fin 4 → K) (S : Submodule K (Fin 4 → K)),
      (∀ w : Fin 4 → K, (∀ s ∈ S, dotProduct s w = 0) → dotProduct v w = 0) → v ∈ S := fun v S hv => by
    by_contra hnot; let bS := Module.finBasis K S
    have hli : LinearIndependent K (Fin.cons v (fun i => (bS i).1)) := by
      rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_succ] at hg; simp only [Fin.cons_zero, Fin.cons_succ] at hg
      have hg0 : g 0 = 0 := by
        by_contra hne; apply hnot
        have h := congrArg ((g 0)⁻¹ • ·) (eq_neg_of_add_eq_zero_left hg)
        rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at h; rw [h]; exact S.smul_mem _ (S.neg_mem (S.sum_mem fun i _ => S.smul_mem _ (bS i).2))
      rw [hg0, zero_smul, zero_add] at hg
      exact Fin.cases hg0 (Fintype.linearIndependent_iff.mp bS.linearIndependent (fun i => g i.succ)
        (Subtype.ext (by rw [Submodule.coe_sum, ZeroMemClass.coe_zero]; exact hg)))
    obtain ⟨w, hw⟩ := dot_surj_of_li _ hli (Pi.single 0 1)
    have hSw : ∀ s ∈ S, dotProduct s w = 0 := fun s hs => by
      have hs_eq : s = ∑ i, bS.repr ⟨s, hs⟩ i • (bS i).1 := by have h := congrArg Subtype.val (bS.sum_repr ⟨s, hs⟩); rw [Submodule.coe_sum] at h; exact h.symm
      rw [hs_eq, sum_dotProduct]; exact Finset.sum_eq_zero fun i _ => by rw [smul_dotProduct, smul_eq_mul]; have hi := hw i.succ; simp at hi; rw [hi, mul_zero]
    exact one_ne_zero ((show dotProduct v w = 1 by simpa using hw 0).symm.trans (hv w hSw))
  by_cases ht : T 0 0 ≠ 0
  · let A₁ := LinearMap.ker (dotLin ![y₀]); let A₂ := LinearMap.ker (dotLin ![x₀])
    have hnd : ∀ v ∈ A₁, (∀ w ∈ A₂, dotProduct v w = 0) → v = 0 := fun v hv1 hv2 => by
      have hv_span := hperp_orth v (Submodule.span K {x₀}) fun w hw =>
        hv2 w (funext fun i => by fin_cases i; exact hw x₀ (Submodule.subset_span rfl))
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv_span; have hcy : c * T 0 0 = 0 := by have h : dotProduct y₀ (c • x₀) = 0 := congrFun hv1 0; rwa [dotProduct_comm, smul_dotProduct, smul_eq_mul, h00] at h
      rw [(mul_eq_zero.mp hcy).resolve_right ht, zero_smul]
    let M : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j => T i.succ j.succ - T i.succ 0 * T 0 j.succ * (T 0 0)⁻¹
    obtain ⟨u, v, hu, hv, huv⟩ := nondeg_realize_22 A₁ A₂
      (by change 2 ≤ finrank K (LinearMap.ker (dotLin ![y₀])); have h := dotLin_ker_finrank_ge ![y₀]; simp at h; omega) hnd M
    refine ⟨Matrix.of (Fin.cases x₀ fun i => (T i.succ 0 * (T 0 0)⁻¹) • x₀ + u i),
      Matrix.of (Fin.cases y₀ fun j => (T 0 j.succ * (T 0 0)⁻¹) • y₀ + v j), rfl, rfl, Matrix.ext fun i j => ?_⟩
    change dotProduct _ _ = T i j; refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · exact h00
    · change dotProduct x₀ ((T 0 j'.succ * (T 0 0)⁻¹) • y₀ + v j') = T 0 j'.succ; have hvj : dotProduct x₀ (v j') = 0 := congrFun (hv j') 0; rw [dotProduct_add, dotProduct_smul, smul_eq_mul, h00, hvj, add_zero]; field_simp [ht]
    · change dotProduct ((T i'.succ 0 * (T 0 0)⁻¹) • x₀ + u i') y₀ = T i'.succ 0; have hui : dotProduct (u i') y₀ = 0 := by rw [dotProduct_comm]; exact congrFun (hu i') 0
      rw [add_dotProduct, smul_dotProduct, smul_eq_mul, h00, hui, add_zero]; field_simp [ht]
    · change dotProduct ((T i'.succ 0 * (T 0 0)⁻¹) • x₀ + u i') ((T 0 j'.succ * (T 0 0)⁻¹) • y₀ + v j') = T i'.succ j'.succ; have hui : dotProduct (u i') y₀ = 0 := by rw [dotProduct_comm]; exact congrFun (hu i') 0
      have hvj : dotProduct x₀ (v j') = 0 := congrFun (hv j') 0
      rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, smul_dotProduct,
        dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        h00, hui, hvj, huv i' j']
      simp only [M, Matrix.of_apply, mul_zero, zero_add, add_zero]; field_simp [ht]; ring
  · push Not at ht; have hxy0 : dotProduct x₀ y₀ = 0 := h00.trans ht; obtain ⟨ex0, hex0⟩ := dot_surj_of_li ![y₀] (li_singleton hy₀) ![1]
    obtain ⟨ey, hey⟩ := dot_surj_of_li ![x₀] (li_singleton hx₀) ![1]; have hex0' : dotProduct ex0 y₀ = 1 := by rw [dotProduct_comm]; simpa using hex0 0
    have hey' : dotProduct x₀ ey = 1 := by simpa using hey 0
    let ex : Fin 4 → K := ex0 - dotProduct ex0 ey • x₀; have hex_y0 : dotProduct ex y₀ = 1 := by simp only [ex, sub_dotProduct, smul_dotProduct, smul_eq_mul, hex0', hxy0, mul_zero, sub_zero]
    have hex_ey : dotProduct ex ey = 0 := by simp only [ex, sub_dotProduct, smul_dotProduct, smul_eq_mul, hey', mul_one, sub_self]
    let A₁ := LinearMap.ker (dotLin ![y₀, ey]); let A₂ := LinearMap.ker (dotLin ![x₀, ex])
    have hnd : ∀ v ∈ A₁, (∀ w ∈ A₂, dotProduct v w = 0) → v = 0 := fun v hv1 hv2 => by
      have hv_span := hperp_orth v (Submodule.span K {x₀, ex}) fun w hw =>
        hv2 w (funext fun i => by fin_cases i; exact hw x₀ (Submodule.subset_span (Or.inl rfl)); exact hw ex (Submodule.subset_span (Or.inr rfl)))
      rcases Submodule.mem_span_pair.mp hv_span with ⟨c₁, c₂, rfl⟩; have h1 : dotProduct (c₁ • x₀ + c₂ • ex) y₀ = 0 := by rw [dotProduct_comm]; exact congrFun hv1 0
      have h2 : dotProduct (c₁ • x₀ + c₂ • ex) ey = 0 := by rw [dotProduct_comm]; exact congrFun hv1 1
      rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, hxy0, hex_y0, mul_zero, zero_add, mul_one] at h1
      rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, hey', hex_ey, mul_one, mul_zero, add_zero] at h2; rw [h1, h2, zero_smul, zero_smul, add_zero]
    obtain ⟨u, v, hu, hv, huv⟩ := nondeg_realize_22 A₁ A₂
      (by change 2 ≤ finrank K (LinearMap.ker (dotLin ![y₀, ey])); have h := dotLin_ker_finrank_ge ![y₀, ey]; simp at h; omega) hnd
      (Matrix.of fun i j => T i.succ j.succ)
    refine ⟨Matrix.of (Fin.cases x₀ fun i => T i.succ 0 • ex + u i),
      Matrix.of (Fin.cases y₀ fun j => T 0 j.succ • ey + v j), rfl, rfl, Matrix.ext fun i j => ?_⟩
    change dotProduct _ _ = T i j; refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · exact h00
    · change dotProduct x₀ (T 0 j'.succ • ey + v j') = T 0 j'.succ; rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hey', mul_one, show dotProduct x₀ (v j') = 0 from congrFun (hv j') 0, add_zero]
    · change dotProduct (T i'.succ 0 • ex + u i') y₀ = T i'.succ 0
      rw [add_dotProduct, smul_dotProduct, smul_eq_mul, hex_y0, mul_one,
        show dotProduct (u i') y₀ = 0 by rw [dotProduct_comm]; exact congrFun (hu i') 0, add_zero]
    · change dotProduct (T i'.succ 0 • ex + u i') (T 0 j'.succ • ey + v j') = T i'.succ j'.succ
      rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, smul_dotProduct,
        dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hex_ey,
        show dotProduct (u i') ey = 0 by rw [dotProduct_comm]; exact congrFun (hu i') 1,
        show dotProduct ex (v j') = 0 from congrFun (hv j') 1, huv i' j']; simp

/-- Every codim-3 affine sheet in `K^4 × K^4` hits every `t ∈ K` with nonzero `(x, y)` (for EVERY field `K`). -/
private lemma codim3_k4_hits_nonzero {K : Type*} [Field K]
    (a b : Fin 3 → (Fin 4 → K)) (c : Fin 3 → K)
    (hli : LinearIndependent K (fun r : Fin 3 => (a r, b r))) (t : K) :
    ∃ x y : Fin 4 → K, x ≠ 0 ∧ y ≠ 0 ∧ dotProduct x y = t ∧
      ∀ r : Fin 3, dotProduct (a r) x + dotProduct (b r) y = c r := by
  classical
  have hshift_nz : ∀ {k : ℕ} (_ : k < 4) (v : Fin k → (Fin 4 → K)) (y₀ : Fin 4 → K),
      ∃ y : Fin 4 → K, y ≠ 0 ∧ ∀ r, dotProduct (v r) y = dotProduct (v r) y₀ := fun {k} hk v y₀ => by
    obtain ⟨w, hne, hker⟩ := exists_ker_ne_zero hk v
    by_cases h0 : y₀ = 0
    · exact ⟨w, hne, fun r => by rw [h0, dotProduct_zero, hker r]⟩
    · exact ⟨y₀, h0, fun _ => rfl⟩
  have hle2 : ∀ (a b : Fin 3 → (Fin 4 → K)) (c : Fin 3 → K),
      LinearIndependent K (fun r : Fin 3 => (a r, b r)) → ¬ LinearIndependent K b →
      ∃ x y : Fin 4 → K, x ≠ 0 ∧ y ≠ 0 ∧ dotProduct x y = t ∧
        ∀ r : Fin 3, dotProduct (a r) x + dotProduct (b r) y = c r := by
    intro a b c hli hnd
    by_cases hb0 : ∀ r : Fin 3, b r = 0
    · have ha_li : LinearIndependent K a := by
        rw [Fintype.linearIndependent_iff]; intro g hg; exact Fintype.linearIndependent_iff.mp hli g (Prod.ext hg (by simp [Prod.snd_sum, hb0]))
      obtain ⟨x₀, hx₀⟩ := dot_surj_of_li a ha_li c; obtain ⟨x, hx_ne, hax⟩ := hshift_nz (by omega) a x₀; obtain ⟨y₀, hy₀⟩ := dot_surj_of_li ![x] (li_singleton hx_ne) ![t]; obtain ⟨y, hy_ne, hyx⟩ := hshift_nz (by omega) ![x] y₀
      have hxy : dotProduct x y = t := (by simpa using hyx 0 : dotProduct x y = dotProduct x y₀).trans (by simpa using hy₀ 0); exact ⟨x, y, hx_ne, hy_ne, hxy, fun r => by rw [hax r, hx₀ r, hb0 r, zero_dotProduct, add_zero]⟩
    · push Not at hb0
      by_cases hex2 : ∃ r₀ r₁ : Fin 3, r₀ ≠ r₁ ∧ LinearIndependent K ![b r₀, b r₁]
      · obtain ⟨r₀, r₁, hr01, hbr01⟩ := hex2; obtain ⟨r₂, hr20, hr21, hcov3⟩ := fin3_third hr01
        have ⟨α₀, α₁, hbr2⟩ : ∃ α₀ α₁ : K, b r₂ = α₀ • b r₀ + α₁ • b r₁ := by
          by_contra hnot; apply hnd; rw [Fintype.linearIndependent_iff]; intro g hg; have h3 : g r₀ • b r₀ + g r₁ • b r₁ + g r₂ • b r₂ = 0 := by rw [← fin3_sum_split hr01 hr20 hr21 hcov3 (fun r => g r • b r)]; exact hg
          by_cases hg2 : g r₂ = 0
          · rw [hg2, zero_smul, add_zero] at h3; have hc := Fintype.linearIndependent_iff.mp hbr01 ![g r₀, g r₁] (by simpa using h3); intro r; rcases hcov3 r with h | h | h
            · rw [h]; simpa using hc 0
            · rw [h]; simpa using hc 1
            · rw [h]; exact hg2
          · exfalso; refine hnot ⟨-(g r₂)⁻¹ * g r₀, -(g r₂)⁻¹ * g r₁, ?_⟩
            have h := congrArg ((g r₂)⁻¹ • ·) (eq_neg_of_add_eq_zero_right h3)
            rw [smul_smul, inv_mul_cancel₀ hg2, one_smul, smul_neg, smul_add, smul_smul, smul_smul] at h; rw [h]; simp [neg_mul]; abel
        let a'2 := a r₂ - α₀ • a r₀ - α₁ • a r₁; let c'2 := c r₂ - α₀ * c r₀ - α₁ * c r₁
        have ha'2_ne : a'2 ≠ 0 := fun h0 => by
          let g : Fin 3 → K := fun r => if r = r₂ then 1 else if r = r₀ then -α₀ else -α₁
          have hg0 : ∑ r : Fin 3, g r • (a r, b r) = 0 := by
            rw [fin3_sum_split hr01 hr20 hr21 hcov3]; simp only [g, hr20.symm, hr21.symm, hr01.symm, ↓reduceIte, one_smul, neg_smul]; apply Prod.ext
            · change -(α₀ • a r₀) + -(α₁ • a r₁) + a r₂ = 0; rw [← h0]; simp only [a'2]; abel
            · change -(α₀ • b r₀) + -(α₁ • b r₁) + b r₂ = 0; rw [hbr2]; abel
          have := Fintype.linearIndependent_iff.mp hli g hg0 r₂; simp [g] at this
        obtain ⟨x₀, hx₀⟩ := dot_surj_of_li ![a'2] (li_singleton ha'2_ne) ![c'2]
        have hS_dim : finrank K (Submodule.span K {b r₀, b r₁}) ≤ 2 := by
          rw [show Submodule.span K {b r₀, b r₁} = Submodule.span K (Set.range ![b r₀, b r₁]) by
            congr 1; ext v; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
              Matrix.cons_val_zero, Matrix.cons_val_one]; tauto,
            finrank_span_eq_card hbr01]; simp
        have ⟨v, hvH, hv_not⟩ : ∃ v ∈ LinearMap.ker (dotLin ![a'2]), v ∉ Submodule.span K {b r₀, b r₁} := by
          by_contra hsub; push Not at hsub; have h1 := dotLin_ker_finrank_ge ![a'2]; simp at h1; have h2 := Submodule.finrank_mono (show LinearMap.ker (dotLin ![a'2]) ≤ _ from hsub); omega
        let x := if x₀ ∈ Submodule.span K {b r₀, b r₁} then x₀ + v else x₀
        have hx_not : x ∉ Submodule.span K {b r₀, b r₁} := by
          dsimp only [x]; split_ifs with h
          · exact fun ha => hv_not (by simpa using Submodule.sub_mem _ ha h)
          · exact h
        have hx_eq : dotProduct a'2 x = c'2 := by
          dsimp only [x]; split_ifs
          · rw [dotProduct_add, show dotProduct a'2 x₀ = c'2 by simpa using hx₀ 0, show dotProduct a'2 v = 0 from congrFun hvH 0, add_zero]
          · simpa using hx₀ 0
        have hli3 : LinearIndependent K ![b r₀, b r₁, x] := by
          rw [Fintype.linearIndependent_iff]; intro g hg; simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hg
          have hg2 : g 2 = 0 := by
            by_contra hne; apply hx_not
            have h := congrArg ((g 2)⁻¹ • ·) (eq_neg_of_add_eq_zero_right hg)
            rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at h; rw [h]
            exact (Submodule.span K _).smul_mem _ ((Submodule.span K _).neg_mem ((Submodule.span K _).add_mem
              ((Submodule.span K _).smul_mem _ (Submodule.subset_span (Or.inl rfl)))
              ((Submodule.span K _).smul_mem _ (Submodule.subset_span (Or.inr rfl)))))
          rw [hg2, zero_smul, add_zero] at hg; have hc := Fintype.linearIndependent_iff.mp hbr01 ![g 0, g 1] (by simpa using hg); intro i; fin_cases i
          · simpa using hc 0
          · simpa using hc 1
          · exact hg2
        obtain ⟨y₀, hy₀⟩ := dot_surj_of_li ![b r₀, b r₁, x] hli3 ![c r₀ - dotProduct (a r₀) x, c r₁ - dotProduct (a r₁) x, t]; obtain ⟨y, hy_ne, hy_eq⟩ := hshift_nz (by omega) ![b r₀, b r₁, x] y₀
        have hy_r0 : dotProduct (b r₀) y = c r₀ - dotProduct (a r₀) x := (by simpa using hy_eq 0 : dotProduct (b r₀) y = dotProduct (b r₀) y₀).trans (by simpa using hy₀ 0)
        have hy_r1 : dotProduct (b r₁) y = c r₁ - dotProduct (a r₁) x := (by simpa using hy_eq 1 : dotProduct (b r₁) y = dotProduct (b r₁) y₀).trans (by simpa using hy₀ 1)
        have hxy : dotProduct x y = t := (by simpa using hy_eq 2 : dotProduct x y = dotProduct x y₀).trans (by simpa using hy₀ 2); refine ⟨x, y, fun h0 => hx_not (h0 ▸ Submodule.zero_mem _), hy_ne, hxy, fun r => ?_⟩
        rcases hcov3 r with h | h | h
        · rw [h, hy_r0]; ring
        · rw [h, hy_r1]; ring
        · rw [h, hbr2, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, hy_r0, hy_r1]
          have h2 : dotProduct (a r₂) x = c'2 + α₀ * dotProduct (a r₀) x + α₁ * dotProduct (a r₁) x := by simp only [a'2, sub_dotProduct, smul_dotProduct, smul_eq_mul] at hx_eq; linear_combination hx_eq
          rw [h2]; simp only [c'2]; ring
      · obtain ⟨r₀, hbr0⟩ := hb0; obtain ⟨r₁, r₂, hr10, hr20, hr12, hcov3⟩ := fin3_other2 r₀
        have hmult : ∀ r : Fin 3, r ≠ r₀ → ∃ α : K, b r = α • b r₀ := fun r hrr0 => by by_contra hnot; push Not at hnot; exact hex2 ⟨r₀, r, hrr0.symm, li_two_of_not_smul hbr0 hnot⟩
        obtain ⟨α₁, hbr1⟩ := hmult r₁ hr10; obtain ⟨α₂, hbr2⟩ := hmult r₂ hr20; let a'1 := a r₁ - α₁ • a r₀; let c'1 := c r₁ - α₁ * c r₀; let a'2 := a r₂ - α₂ • a r₀; let c'2 := c r₂ - α₂ * c r₀
        have ha12_li : LinearIndependent K ![a'1, a'2] := by
          rw [Fintype.linearIndependent_iff]; intro g hg; simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg; let h : Fin 3 → K := fun r => if r = r₁ then g 0 else if r = r₂ then g 1 else -(g 0 * α₁ + g 1 * α₂)
          have hh0 : ∑ r : Fin 3, h r • (a r, b r) = 0 := by
            rw [fin3_sum_split hr10.symm hr20 hr12.symm hcov3]; simp only [h, hr10.symm, hr20.symm, hr12.symm, ↓reduceIte]; apply Prod.ext
            · change (-(g 0 * α₁ + g 1 * α₂)) • a r₀ + g 0 • a r₁ + g 1 • a r₂ = 0; simp only [a'1, a'2, smul_sub, smul_smul] at hg; rw [neg_smul, add_smul, neg_add, ← hg]; abel
            · change (-(g 0 * α₁ + g 1 * α₂)) • b r₀ + g 0 • b r₁ + g 1 • b r₂ = 0; rw [hbr1, hbr2, smul_smul, smul_smul, neg_smul, add_smul, neg_add]; abel
          have hhi := Fintype.linearIndependent_iff.mp hli h hh0; intro i; fin_cases i
          · simpa [h] using hhi r₁
          · simpa [h, hr12.symm] using hhi r₂
        obtain ⟨x₀, hx₀⟩ := dot_surj_of_li ![a'1, a'2] ha12_li ![c'1, c'2]
        have ⟨v, hvH, hv_not⟩ : ∃ v ∈ LinearMap.ker (dotLin ![a'1, a'2]), v ∉ Submodule.span K {b r₀} := by
          by_contra hsub; push Not at hsub; have h1 := dotLin_ker_finrank_ge ![a'1, a'2]; simp at h1; have h2 := (Submodule.finrank_mono (show LinearMap.ker (dotLin ![a'1, a'2]) ≤ _ from hsub)).trans (finrank_span_singleton_le1 _); omega
        let x := if x₀ ∈ Submodule.span K {b r₀} then x₀ + v else x₀
        have hx_not : x ∉ Submodule.span K {b r₀} := by
          dsimp only [x]; split_ifs with h
          · exact fun ha => hv_not (by simpa using Submodule.sub_mem _ ha h)
          · exact h
        have hx1 : dotProduct a'1 x = c'1 := by
          dsimp only [x]; split_ifs
          · rw [dotProduct_add, show dotProduct a'1 x₀ = c'1 by simpa using hx₀ 0, show dotProduct a'1 v = 0 from congrFun hvH 0, add_zero]
          · simpa using hx₀ 0
        have hx2 : dotProduct a'2 x = c'2 := by
          dsimp only [x]; split_ifs
          · rw [dotProduct_add, show dotProduct a'2 x₀ = c'2 by simpa using hx₀ 1, show dotProduct a'2 v = 0 from congrFun hvH 1, add_zero]
          · simpa using hx₀ 1
        have hli2 : LinearIndependent K ![b r₀, x] := li_two_of_not_smul hbr0 (fun α h => hx_not (h ▸ Submodule.smul_mem _ α (Submodule.subset_span rfl)))
        obtain ⟨y₀, hy₀⟩ := dot_surj_of_li ![b r₀, x] hli2 ![c r₀ - dotProduct (a r₀) x, t]; obtain ⟨y, hy_ne, hy_eq⟩ := hshift_nz (by omega) ![b r₀, x] y₀
        have hy_r0 : dotProduct (b r₀) y = c r₀ - dotProduct (a r₀) x := (by simpa using hy_eq 0 : dotProduct (b r₀) y = dotProduct (b r₀) y₀).trans (by simpa using hy₀ 0)
        have hxy : dotProduct x y = t := (by simpa using hy_eq 1 : dotProduct x y = dotProduct x y₀).trans (by simpa using hy₀ 1); refine ⟨x, y, fun h0 => hx_not (h0 ▸ Submodule.zero_mem _), hy_ne, hxy, fun r => ?_⟩
        rcases hcov3 r with h | h | h
        · rw [h, hy_r0]; ring
        · rw [h, hbr1, smul_dotProduct, smul_eq_mul, hy_r0]; have h1 : dotProduct (a r₁) x = c'1 + α₁ * dotProduct (a r₀) x := by simp only [a'1, sub_dotProduct, smul_dotProduct, smul_eq_mul] at hx1; linear_combination hx1
          rw [h1]; simp only [c'1]; ring
        · rw [h, hbr2, smul_dotProduct, smul_eq_mul, hy_r0]; have h2 : dotProduct (a r₂) x = c'2 + α₂ * dotProduct (a r₀) x := by simp only [a'2, sub_dotProduct, smul_dotProduct, smul_eq_mul] at hx2; linear_combination hx2
          rw [h2]; simp only [c'2]; ring
  by_cases hbli : LinearIndependent K b
  · by_cases hali : LinearIndependent K a
    · obtain ⟨u, hu⟩ : ∃ u : Fin 4 → K, u ∉ Submodule.span K (Set.range b) := by
        by_contra h; push Not at h; have h1 := finrank_span_eq_card hbli; rw [Submodule.eq_top_iff'.mpr h, finrank_top] at h1; simp at h1
      have ⟨x, hx_not, hx_good⟩ : ∃ x : Fin 4 → K, x ∉ Submodule.span K (Set.range b) ∧
          (t ≠ 0 ∨ ∃ r : Fin 3, dotProduct (a r) x ≠ c r) := by
        by_cases ht0 : t ≠ 0
        · exact ⟨u, hu, Or.inl ht0⟩
        · push Not at ht0; by_contra hall; push Not at hall; have hnm : ∀ w ∈ Submodule.span K (Set.range b), u + w ∉ Submodule.span K (Set.range b) := fun w hw ha => hu (by simpa using Submodule.sub_mem _ ha hw)
          have hker_le1 : finrank K (LinearMap.ker (dotLin a)) ≤ 1 := by
            have hrn := LinearMap.finrank_range_add_finrank_ker (dotLin a); have hsurj : Function.Surjective (dotLin a) := fun d => by obtain ⟨y, hy⟩ := dot_surj_of_li a hali d; exact ⟨y, funext hy⟩
            rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrn; simp only [Module.finrank_fin_fun] at hrn; omega
          have hbk : ∀ i : Fin 2, b ⟨i.1, by omega⟩ ∈ LinearMap.ker (dotLin a) := fun i => funext fun r => by
            have h1 := (hall (u + b ⟨i.1, by omega⟩) (hnm _ (Submodule.subset_span ⟨_, rfl⟩))).2 r; rw [dotProduct_add, (hall u hu).2 r] at h1; change dotProduct (a r) (b ⟨i.1, by omega⟩) = 0; linear_combination h1
          have hli01 : LinearIndependent K (fun i : Fin 2 => b ⟨i.1, by omega⟩) := hbli.comp _ (fun x y h => Fin.ext (by simpa using congrArg Fin.val h))
          have h2le := finrank_span_eq_card hli01 ▸ Submodule.finrank_mono
            (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hbk i) : _ ≤ LinearMap.ker (dotLin a))
          simp only [Fintype.card_fin] at h2le; omega
      have hli4 : LinearIndependent K ![b 0, b 1, b 2, x] := by
        rw [Fintype.linearIndependent_iff]; intro g hg; simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hg
        have hg3 : g 3 = 0 := by
          by_contra hne; apply hx_not
          have h := congrArg ((g 3)⁻¹ • ·) (eq_neg_of_add_eq_zero_right hg)
          rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at h; rw [h]
          exact (Submodule.span K _).smul_mem _ ((Submodule.span K _).neg_mem ((Submodule.span K _).add_mem
            ((Submodule.span K _).add_mem ((Submodule.span K _).smul_mem _ (Submodule.subset_span ⟨0, rfl⟩))
              ((Submodule.span K _).smul_mem _ (Submodule.subset_span ⟨1, rfl⟩)))
            ((Submodule.span K _).smul_mem _ (Submodule.subset_span ⟨2, rfl⟩))))
        rw [hg3, zero_smul, add_zero] at hg; have hc := Fintype.linearIndependent_iff.mp hbli ![g 0, g 1, g 2] (by simpa [Fin.sum_univ_three] using hg); intro i; fin_cases i
        · simpa using hc 0
        · simpa using hc 1
        · simpa using hc 2
        · exact hg3
      obtain ⟨y, hy⟩ := dot_surj_of_li ![b 0, b 1, b 2, x] hli4
        ![c 0 - dotProduct (a 0) x, c 1 - dotProduct (a 1) x, c 2 - dotProduct (a 2) x, t]
      have hy_r : ∀ r : Fin 3, dotProduct (b r) y = c r - dotProduct (a r) x := fun r => by
        fin_cases r <;> [simpa using hy 0; simpa using hy 1; simpa using hy 2]
      have hxy : dotProduct x y = t := by simpa using hy 3
      refine ⟨x, y, fun h0 => hx_not (h0 ▸ Submodule.zero_mem _), fun h0 => ?_, hxy, fun r => by rw [hy_r r]; ring⟩
      rcases hx_good with ht0 | ⟨r, hr⟩
      · rw [h0, dotProduct_zero] at hxy; exact ht0 hxy.symm
      · have h := hy_r r; rw [h0, dotProduct_zero] at h; exact hr (sub_eq_zero.mp h.symm).symm
    · have hli_sw : LinearIndependent K (fun r : Fin 3 => (b r, a r)) :=
        Fintype.linearIndependent_iff.mpr fun g hg => Fintype.linearIndependent_iff.mp hli g (Prod.ext (congrArg Prod.snd hg) (congrArg Prod.fst hg))
      obtain ⟨y, x, hy, hx, hyx, heq⟩ := hle2 b a c hli_sw hali; exact ⟨x, y, hx, hy, by rw [dotProduct_comm]; exact hyx, fun r => by rw [add_comm]; exact heq r⟩
  · exact hle2 a b c hli hbli

/-! ### 4.4 Master Theorem `matmul_34_surjective_of_codim_le_3` & Exact `minAvoidCodim(3, 4, K) = 4` -/

private lemma matmul_34_case2_alpha {K : Type*} [Field K]
    (U V : Fin 3 → Matrix (Fin 3) (Fin 4) K) (c : Fin 3 → K) (T : Matrix (Fin 3) (Fin 3) K)
    (n : Fin 4 → K) (hli : LinearIndependent K ![U 0 *ᵥ n, U 1 *ᵥ n]) (hU2n : U 2 *ᵥ n = 0)
    (hnot_bad : ¬ (U 2 = 0 ∧ ∃ v₂ : Fin 3 → K, V 2 = Matrix.of fun i j => v₂ i * n j)) :
    ∃ X Y : Matrix (Fin 3) (Fin 4) K, X * Yᵀ = T ∧ ∀ r : Fin 3, matDot31 (U r) X + matDot31 (V r) Y = c r := by
  have hn_ne : n ≠ 0 := fun h0 => one_ne_zero (Fintype.linearIndependent_iff.mp hli ![1, 0] (by simp [h0]) 0); obtain ⟨P, hP0⟩ := exists_unit_row0 (by omega : 0 < 4) n hn_ne
  let Utilde : Fin 3 → Matrix (Fin 3) (Fin 4) K := fun r => U r * P.1ᵀ; let Vtilde : Fin 3 → Matrix (Fin 3) (Fin 4) K := fun r => V r * (P⁻¹).1
  let A : Matrix (Fin 3) (Fin 3) K := Matrix.of fun i j => Utilde 2 i j.succ; let B : Matrix (Fin 3) (Fin 3) K := Matrix.of fun i j => Vtilde 2 i j.succ
  have hUcol0 : ∀ r i, Utilde r i 0 = (U r *ᵥ n) i := fun r i => by simp only [Utilde, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]; exact Finset.sum_congr rfl fun k _ => by rw [show P.1 0 k = n k from congrFun hP0 k]
  have hAB : A ≠ 0 ∨ B ≠ 0 := by
    by_contra h0; push Not at h0; apply hnot_bad
    have hUt2 : Utilde 2 = 0 := Matrix.ext fun i j => Fin.cases (by rw [hUcol0 2 i, hU2n]; rfl)
      (fun j' => by simpa [A] using congrFun (congrFun h0.1 i) j') j
    have hU2_0 : U 2 = 0 := by
      have h := congrArg (· * ((P⁻¹).1)ᵀ) hUt2; rw [Matrix.zero_mul] at h
      dsimp only [Utilde] at h; rwa [Matrix.mul_assoc, ← Matrix.transpose_mul, P.inv_mul, Matrix.transpose_one, Matrix.mul_one] at h
    refine ⟨hU2_0, fun i => Vtilde 2 i 0, Matrix.ext fun i j => ?_⟩
    have hV2 : V 2 = Vtilde 2 * P.1 := by dsimp only [Vtilde]; rw [Matrix.mul_assoc, P.inv_mul, Matrix.mul_one]
    rw [hV2, Matrix.mul_apply, Fin.sum_univ_succ]; have htail : ∑ k : Fin 3, Vtilde 2 i k.succ * P.1 k.succ j = 0 := Finset.sum_eq_zero fun k _ => by rw [show Vtilde 2 i k.succ = 0 by simpa [B] using congrFun (congrFun h0.2 i) k, zero_mul]
    rw [htail, add_zero, show P.1 0 j = n j from congrFun hP0 j]; rfl
  obtain ⟨X3, Y3, hXY3, hdot2⟩ := matmul_33_codim1_surjective A B T hAB (c 2); let Xbase : Matrix (Fin 3) (Fin 4) K := Matrix.of fun i => Fin.cases 0 (fun j => X3 i j)
  let Ytilde : Matrix (Fin 3) (Fin 4) K := Matrix.of fun i => Fin.cases 0 (fun j => Y3 i j); let rhs0 := c 0 - (matDot31 (Utilde 0) Xbase + matDot31 (Vtilde 0) Ytilde)
  let rhs1 := c 1 - (matDot31 (Utilde 1) Xbase + matDot31 (Vtilde 1) Ytilde); obtain ⟨x0, hx0⟩ := dot_surj_of_li ![U 0 *ᵥ n, U 1 *ᵥ n] hli ![rhs0, rhs1]
  let Xtilde : Matrix (Fin 3) (Fin 4) K := Matrix.of fun i => Fin.cases (x0 i) (fun j => X3 i j); refine ⟨Xtilde * P.1, Ytilde * ((P⁻¹).1)ᵀ, ?_, fun r => ?_⟩
  · rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc P.1 (P⁻¹).1, P.mul_inv, Matrix.one_mul]
    ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ, Xtilde, Ytilde,
      Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add]
    exact congrFun (congrFun hXY3 i) j
  · rw [matDot31_mul_right (U r) Xtilde P.1, matDot31_mul_right (V r) Ytilde ((P⁻¹).1)ᵀ, Matrix.transpose_transpose]; change matDot31 (Utilde r) Xtilde + matDot31 (Vtilde r) Ytilde = c r
    have hsplit : matDot31 (Utilde r) Xtilde = dotProduct (U r *ᵥ n) x0 + matDot31 (Utilde r) Xbase := by
      simp only [matDot31, dotProduct, Fin.sum_univ_succ, Xtilde, Xbase, Matrix.of_apply,
        Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add, hUcol0 r, Finset.sum_add_distrib]
    rw [hsplit]; fin_cases r
    · change dotProduct (U 0 *ᵥ n) x0 + matDot31 (Utilde 0) Xbase + matDot31 (Vtilde 0) Ytilde = c 0; rw [show dotProduct (U 0 *ᵥ n) x0 = rhs0 by simpa using hx0 0]; simp only [rhs0]; ring
    · change dotProduct (U 1 *ᵥ n) x0 + matDot31 (Utilde 1) Xbase + matDot31 (Vtilde 1) Ytilde = c 1; rw [show dotProduct (U 1 *ᵥ n) x0 = rhs1 by simpa using hx0 1]; simp only [rhs1]; ring
    · change dotProduct (U 2 *ᵥ n) x0 + matDot31 (Utilde 2) Xbase + matDot31 (Vtilde 2) Ytilde = c 2; rw [hU2n, zero_dotProduct, zero_add]
      have hU2_eq : matDot31 (Utilde 2) Xbase = matDot31 A X3 := by simp only [matDot31, Fin.sum_univ_succ, Xbase, A, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add]
      have hV2_eq : matDot31 (Vtilde 2) Ytilde = matDot31 B Y3 := by simp only [matDot31, Fin.sum_univ_succ, Ytilde, B, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add]
      rw [hU2_eq, hV2_eq]; exact hdot2

private lemma matmul_34_case_ge2_U {K : Type*} [Field K]
    (U V : Fin 3 → Matrix (Fin 3) (Fin 4) K) (c : Fin 3 → K) (T : Matrix (Fin 3) (Fin 3) K)
    (hli : LinearIndependent K (fun r : Fin 3 => (U r, V r)))
    (hU2 : ∃ n : Fin 4 → K, ∃ r₀ r₁ : Fin 3, r₀ ≠ r₁ ∧ LinearIndependent K ![U r₀ *ᵥ n, U r₁ *ᵥ n]) :
    ∃ X Y : Matrix (Fin 3) (Fin 4) K, X * Yᵀ = T ∧ ∀ r : Fin 3, matDot31 (U r) X + matDot31 (V r) Y = c r := by
  classical
  rcases hU2 with ⟨n, r₀, r₁, hr01, hli2⟩
  by_cases h3 : LinearIndependent K (fun r : Fin 3 => U r *ᵥ n)
  · have hn_ne : n ≠ 0 := fun h0 => one_ne_zero (Fintype.linearIndependent_iff.mp h3 ![1, 0, 0] (by simp [h0]) 0)
    obtain ⟨P, hP0⟩ := exists_unit_row0 (by omega : 0 < 4) n hn_ne; let Ytilde : Matrix (Fin 3) (Fin 4) K := Matrix.of fun i => Fin.cases 0 (fun j => if i = j then 1 else 0)
    let Xbase : Matrix (Fin 3) (Fin 4) K := Matrix.of fun i => Fin.cases 0 (fun j => T i j); let Y := Ytilde * ((P⁻¹).1)ᵀ; let X0 := Xbase * P.1
    obtain ⟨x0, hx0⟩ := dot_surj_of_li (fun r => U r *ᵥ n) h3 (fun r => c r - (matDot31 (U r) X0 + matDot31 (V r) Y))
    refine ⟨X0 + Matrix.of fun i j => x0 i * n j, Y, ?_, fun r => by rw [matDot31_add_right, matDot31_outer_right, dotProduct_comm, hx0 r]; ring⟩
    have hX0Y : X0 * Yᵀ = T := by
      simp only [X0, Y, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc P.1 (P⁻¹).1, P.mul_inv]; rw [Matrix.one_mul]
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_succ]; simp only [Matrix.transpose_apply, Xbase, Ytilde, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add]; rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Ne.symm hkj]
      · intro hm; exact absurd (Finset.mem_univ j) hm
    have hYn : Y *ᵥ n = 0 := by
      rw [show Y *ᵥ n = Ytilde *ᵥ (((P⁻¹).1)ᵀ *ᵥ n) from (Matrix.mulVec_mulVec _ _ _).symm,
        row0_inv_mulVec (by omega : 0 < 4) P n hP0]
      ext i; simp [Matrix.mulVec_single, Ytilde, Function.swap]
    rw [Matrix.add_mul, hX0Y]
    have h0 : (Matrix.of fun i j => x0 i * n j) * Yᵀ = 0 := Matrix.ext fun i j => by
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.zero_apply]
      rw [show ∑ k : Fin 4, x0 i * n k * Y j k = x0 i * (Y *ᵥ n) j by simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc], hYn]; simp
    rw [h0, add_zero]
  · obtain ⟨r₂, hr20, hr21, hcov3⟩ := fin3_third hr01
    have ⟨α₀, α₁, hUr2⟩ : ∃ α₀ α₁ : K, U r₂ *ᵥ n = α₀ • (U r₀ *ᵥ n) + α₁ • (U r₁ *ᵥ n) := by
      by_contra hnot; apply h3; rw [Fintype.linearIndependent_iff]; intro g hg; have hsum : g r₀ • (U r₀ *ᵥ n) + g r₁ • (U r₁ *ᵥ n) + g r₂ • (U r₂ *ᵥ n) = 0 := by rw [← fin3_sum_split hr01 hr20 hr21 hcov3 (fun r => g r • (U r *ᵥ n))]; exact hg
      by_cases hg2 : g r₂ = 0
      · rw [hg2, zero_smul, add_zero] at hsum; have hc := Fintype.linearIndependent_iff.mp hli2 ![g r₀, g r₁] (by simpa using hsum); intro r; rcases hcov3 r with h | h | h
        · rw [h]; simpa using hc 0
        · rw [h]; simpa using hc 1
        · rw [h]; exact hg2
      · exfalso; refine hnot ⟨-(g r₂)⁻¹ * g r₀, -(g r₂)⁻¹ * g r₁, ?_⟩
        have h := congrArg ((g r₂)⁻¹ • ·) (eq_neg_of_add_eq_zero_right hsum)
        rw [smul_smul, inv_mul_cancel₀ hg2, one_smul, smul_neg, smul_add, smul_smul, smul_smul] at h; rw [h]; simp [neg_mul]; abel
    let U' : Fin 3 → Matrix (Fin 3) (Fin 4) K := ![U r₀, U r₁, U r₂ - α₀ • U r₀ - α₁ • U r₁]; let V' : Fin 3 → Matrix (Fin 3) (Fin 4) K := ![V r₀, V r₁, V r₂ - α₀ • V r₀ - α₁ • V r₁]; let c' : Fin 3 → K := ![c r₀, c r₁, c r₂ - α₀ * c r₀ - α₁ * c r₁]
    have hU'2n : U' 2 *ᵥ n = 0 := by simp only [U', Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.sub_mulVec, Matrix.smul_mulVec, hUr2]; abel
    have hback : ∀ X Y, (∀ r : Fin 3, matDot31 (U' r) X + matDot31 (V' r) Y = c' r) →
        ∀ r : Fin 3, matDot31 (U r) X + matDot31 (V r) Y = c r := fun X Y h r => by
      have h0 : matDot31 (U r₀) X + matDot31 (V r₀) Y = c r₀ := by simpa [U', V', c'] using h 0
      have h1 : matDot31 (U r₁) X + matDot31 (V r₁) Y = c r₁ := by simpa [U', V', c'] using h 1
      have h2 := h 2; simp only [U', V', c', Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h2
      have hlin_sub : ∀ (M₀ M₁ M₂ Z : Matrix (Fin 3) (Fin 4) K),
          matDot31 (M₂ - α₀ • M₀ - α₁ • M₁) Z = matDot31 M₂ Z - α₀ * matDot31 M₀ Z - α₁ * matDot31 M₁ Z := fun M₀ M₁ M₂ Z => by
        rw [matDot31_comm, sub_eq_add_neg, sub_eq_add_neg, matDot31_add_right, matDot31_add_right,
          ← neg_one_smul K (α₀ • M₀), ← neg_one_smul K (α₁ • M₁), matDot31_smul_right, matDot31_smul_right,
          matDot31_smul_right, matDot31_smul_right, matDot31_comm Z, matDot31_comm Z, matDot31_comm Z]; ring
      rw [hlin_sub, hlin_sub] at h2; rcases hcov3 r with h | h | h
      · rw [h]; exact h0
      · rw [h]; exact h1
      · rw [h]; linear_combination h2 + α₀ * h0 + α₁ * h1
    by_cases hbad : U' 2 = 0 ∧ ∃ v₂ : Fin 3 → K, V' 2 = Matrix.of fun i j => v₂ i * n j
    · rcases hbad with ⟨hU'2_0, v₂, hV'2_eq⟩
      have hv₂_ne : v₂ ≠ 0 := fun h0 => by
        have hV'2_0 : V' 2 = 0 := by rw [hV'2_eq, h0]; ext i j; simp
        let g : Fin 3 → K := fun r => if r = r₂ then 1 else if r = r₀ then -α₀ else -α₁
        have hg0 : ∑ r : Fin 3, g r • (U r, V r) = 0 := by
          rw [fin3_sum_split hr01 hr20 hr21 hcov3]; simp only [g, hr20.symm, hr21.symm, hr01.symm, ↓reduceIte, one_smul, neg_smul]; apply Prod.ext
          · change -(α₀ • U r₀) + -(α₁ • U r₁) + U r₂ = 0; have h : U r₂ - α₀ • U r₀ - α₁ • U r₁ = 0 := hU'2_0; rw [← h]; abel
          · change -(α₀ • V r₀) + -(α₁ • V r₁) + V r₂ = 0; have h : V r₂ - α₀ • V r₀ - α₁ • V r₁ = 0 := hV'2_0; rw [← h]; abel
        have := Fintype.linearIndependent_iff.mp hli g hg0 r₂; simp [g] at this
      obtain ⟨n', hn'_not, hli2'⟩ := exists_two_avoiding_n_of_dim2 (U r₀) (U r₁) n hli2
      have hnot_bad' : ¬ (U' 2 = 0 ∧ ∃ v₂' : Fin 3 → K, V' 2 = Matrix.of fun i j => v₂' i * n' j) := fun ⟨_, v₂', hEq'⟩ => by
        have ⟨i, hi⟩ : ∃ i, v₂ i ≠ 0 := by by_contra h; push Not at h; exact hv₂_ne (funext h)
        have hrow : ∀ j, v₂ i * n j = v₂' i * n' j := fun j => by simpa using congrFun (congrFun (hV'2_eq.symm.trans hEq') i) j
        have hv'i : v₂' i ≠ 0 := fun h0 => by have hn0 : n = 0 := funext fun j => (mul_eq_zero.mp (by rw [hrow j, h0, zero_mul])).resolve_left hi; exact one_ne_zero (Fintype.linearIndependent_iff.mp hli2 ![1, 0] (by simp [hn0]) 0)
        exact hn'_not ((v₂' i)⁻¹ * v₂ i) (funext fun j => by simp only [Pi.smul_apply, smul_eq_mul]; rw [mul_assoc, hrow j, inv_mul_cancel_left₀ hv'i])
      obtain ⟨X, Y, hXY, heq'⟩ := matmul_34_case2_alpha U' V' c' T n' (by simpa [U'] using hli2') (by rw [hU'2_0, Matrix.zero_mulVec]) hnot_bad'; exact ⟨X, Y, hXY, hback X Y heq'⟩
    · obtain ⟨X, Y, hXY, heq'⟩ := matmul_34_case2_alpha U' V' c' T n (by simpa [U'] using hli2) hU'2n hbad; exact ⟨X, Y, hXY, hback X Y heq'⟩

private lemma matmul_34_case4b {K : Type*} [Field K]
    (U V : Fin 3 → Matrix (Fin 3) (Fin 4) K) (c : Fin 3 → K) (T : Matrix (Fin 3) (Fin 3) K)
    (hli : LinearIndependent K (fun r : Fin 3 => (U r, V r)))
    (hVrow : ∃ uY : Fin 3 → K, uY ≠ 0 ∧ ∀ r : Fin 3, ∃ b : Fin 4 → K, V r = Matrix.of fun i j => uY i * b j)
    (hUdim : finrank K (Submodule.span K (Set.range U)) ≤ 1) :
    ∃ X Y : Matrix (Fin 3) (Fin 4) K, X * Yᵀ = T ∧ ∀ r : Fin 3, matDot31 (U r) X + matDot31 (V r) Y = c r := by
  classical
  rcases hVrow with ⟨uY, huY, hV1⟩; choose b hbV using hV1; obtain ⟨P₂, hP₂0⟩ := exists_unit_row0 (by omega : 0 < 3) uY huY; let T' := T * P₂.1ᵀ
  suffices h' : ∃ X Y' : Matrix (Fin 3) (Fin 4) K, X * Y'ᵀ = T' ∧ ∀ r : Fin 3, matDot31 (U r) X + dotProduct (b r) (Y' 0) = c r by
    obtain ⟨X, Y', hXY', heq'⟩ := h'; refine ⟨X, (P₂⁻¹).1 * Y', ?_, fun r => by rw [hbV r, row0_outer_dot P₂ uY hP₂0 (b r) Y']; exact heq' r⟩
    rw [Matrix.transpose_mul, ← Matrix.mul_assoc, hXY']; dsimp only [T']; rw [Matrix.mul_assoc, ← Matrix.transpose_mul, P₂.inv_mul, Matrix.transpose_one, mul_one]
  by_cases hU0 : ∀ r : Fin 3, U r = 0
  · have hb_li : LinearIndependent K b := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      exact Fintype.linearIndependent_iff.mp hli g (Prod.ext (by simp [Prod.fst_sum, hU0]) (Matrix.ext fun i j => by
        have hj := congrFun hg j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj; simp only [Prod.snd_sum, Prod.smul_snd, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hbV, Matrix.of_apply, Prod.snd_zero]
        change ∑ r : Fin 3, g r * (uY i * b r j) = 0
        rw [show ∑ r : Fin 3, g r * (uY i * b r j) = uY i * ∑ r : Fin 3, g r * b r j by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, hj, mul_zero]))
    obtain ⟨y₀, hy₀⟩ := dot_surj_of_li b hb_li c; obtain ⟨w₀, hw₀ne, hw₀k⟩ := exists_ker_ne_zero (by omega : 3 < 4) b; let y := if y₀ = 0 then w₀ else y₀
    have hy_ne : y ≠ 0 := by
      dsimp only [y]; split_ifs with h
      · exact hw₀ne
      · exact h
    have hby : ∀ r, dotProduct (b r) y = c r := fun r => by
      dsimp only [y]; split_ifs with h
      · rw [hw₀k r, ← hy₀ r, h, dotProduct_zero]
      · exact hy₀ r
    obtain ⟨Q, hQ0⟩ := exists_unit_row0 (by omega : 0 < 4) y hy_ne; let Xtilde : Matrix (Fin 3) (Fin 4) K := Matrix.of fun i => Fin.cases (T' i 0) (fun j => if i = j then 1 else 0)
    let Ytilde : Matrix (Fin 3) (Fin 4) K := Matrix.of fun i => Fin.cases (if i = 0 then 1 else 0) (fun j => if i = 0 then 0 else T' j i); refine ⟨Xtilde * ((Q⁻¹).1)ᵀ, Ytilde * Q.1, ?_, fun r => ?_⟩
    · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc ((Q⁻¹).1)ᵀ Q.1ᵀ, ← Matrix.transpose_mul, Q.mul_inv, Matrix.transpose_one, Matrix.one_mul]
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_succ]; simp only [Matrix.transpose_apply, Xtilde, Ytilde, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
      by_cases hj : j = 0
      · subst hj; simp
      · simp only [hj, ↓reduceIte, mul_zero, zero_add]; rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki; simp [Ne.symm hki]
        · intro hm; exact absurd (Finset.mem_univ i) hm
    · have hY0 : (Ytilde * Q.1) 0 = y := funext fun j => by
        have h0 : Q.1 0 j = y j := congrFun hQ0 j; simp [Matrix.mul_apply, Fin.sum_univ_succ, Ytilde, h0]
      rw [hU0 r, matDot31_zero_left, zero_add, hY0, hby r]
  · push Not at hU0; obtain ⟨r₀, hUr0⟩ := hU0; obtain ⟨r₁, r₂, hr10, hr20, hr12, hcov3⟩ := fin3_other2 r₀
    have hUmult : ∀ r : Fin 3, ∃ α : K, U r = α • U r₀ := fun r => by
      have hle : Submodule.span K {U r₀} ≤ Submodule.span K (Set.range U) := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span ⟨r₀, rfl⟩))
      have hEq := Submodule.eq_of_le_of_finrank_le hle (by rw [finrank_span_singleton hUr0]; exact hUdim)
      have hmem : U r ∈ Submodule.span K (Set.range U) := Submodule.subset_span ⟨r, rfl⟩; rw [← hEq] at hmem; rcases Submodule.mem_span_singleton.mp hmem with ⟨α, hα⟩; exact ⟨α, hα.symm⟩
    obtain ⟨α₁, hUr1⟩ := hUmult r₁; obtain ⟨α₂, hUr2⟩ := hUmult r₂; let b'1 := b r₁ - α₁ • b r₀; let c'1 := c r₁ - α₁ * c r₀; let b'2 := b r₂ - α₂ • b r₀; let c'2 := c r₂ - α₂ * c r₀
    have hb12_li : LinearIndependent K ![b'1, b'2] := by
      rw [Fintype.linearIndependent_iff]; intro g hg; simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg; let h : Fin 3 → K := fun r => if r = r₁ then g 0 else if r = r₂ then g 1 else -(g 0 * α₁ + g 1 * α₂)
      have hh0 : ∑ r : Fin 3, h r • (U r, V r) = 0 := by
        rw [fin3_sum_split hr10.symm hr20 hr12.symm hcov3]; simp only [h, hr10.symm, hr20.symm, hr12.symm, ↓reduceIte]; apply Prod.ext
        · change (-(g 0 * α₁ + g 1 * α₂)) • U r₀ + g 0 • U r₁ + g 1 • U r₂ = 0; rw [hUr1, hUr2, smul_smul, smul_smul, neg_smul, add_smul, neg_add]; abel
        · change (-(g 0 * α₁ + g 1 * α₂)) • V r₀ + g 0 • V r₁ + g 1 • V r₂ = 0; ext i j; simp only [hbV, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.zero_apply]
          have hj := congrFun hg j; simp only [b'1, b'2, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply] at hj; linear_combination uY i * hj
      have hhi := Fintype.linearIndependent_iff.mp hli h hh0; intro i; fin_cases i
      · simpa [h] using hhi r₁
      · simpa [h, hr12.symm] using hhi r₂
    obtain ⟨y₀, hy₀⟩ := dot_surj_of_li ![b'1, b'2] hb12_li ![c'1, c'2]; let Hy := LinearMap.ker (dotLin ![b'1, b'2]); have hHy_dim : 2 ≤ finrank K Hy := by have h := dotLin_ker_finrank_ge ![b'1, b'2]; simp at h; omega
    let bHy := Module.finBasis K Hy
    have hli_hy : LinearIndependent K ![(bHy ⟨0, by omega⟩).1, (bHy ⟨1, by omega⟩).1] := by
      have hsub := bHy.linearIndependent.comp (fun i : Fin 2 => (⟨i.1, by omega⟩ : Fin (finrank K Hy)))
        (fun a b h => Fin.ext (by simpa using congrArg Fin.val h))
      rw [Fintype.linearIndependent_iff] at hsub ⊢; intro g hg; exact hsub g (Subtype.ext (by rw [Submodule.coe_sum, ZeroMemClass.coe_zero]; convert hg using 1; simp [Fin.sum_univ_two]))
    have ⟨y₁, y₂, hli12, hy1_ok, hy2_ok⟩ : ∃ y₁ y₂ : Fin 4 → K, LinearIndependent K ![y₁, y₂] ∧
        (dotProduct b'1 y₁ = c'1 ∧ dotProduct b'2 y₁ = c'2) ∧ (dotProduct b'1 y₂ = c'1 ∧ dotProduct b'2 y₂ = c'2) := by
      by_cases hy0H : y₀ ∈ Hy
      · have hc10 : c'1 = 0 := by simpa [show dotProduct b'1 y₀ = 0 from congrFun hy0H 0] using (hy₀ 0).symm
        have hc20 : c'2 = 0 := by simpa [show dotProduct b'2 y₀ = 0 from congrFun hy0H 1] using (hy₀ 1).symm
        exact ⟨(bHy ⟨0, by omega⟩).1, (bHy ⟨1, by omega⟩).1, hli_hy,
          ⟨by rw [hc10]; exact congrFun (bHy ⟨0, by omega⟩).2 0, by rw [hc20]; exact congrFun (bHy ⟨0, by omega⟩).2 1⟩,
          ⟨by rw [hc10]; exact congrFun (bHy ⟨1, by omega⟩).2 0, by rw [hc20]; exact congrFun (bHy ⟨1, by omega⟩).2 1⟩⟩
      · let v₁ := (bHy ⟨0, by omega⟩).1; have hv₁_ne : v₁ ≠ 0 := fun h0 => one_ne_zero (Fintype.linearIndependent_iff.mp hli_hy ![1, 0] (by simp [v₁, h0]) 0)
        refine ⟨y₀, y₀ + v₁, ?_, ⟨by simpa using hy₀ 0, by simpa using hy₀ 1⟩,
          ⟨by rw [dotProduct_add, show dotProduct b'1 y₀ = c'1 by simpa using hy₀ 0, show dotProduct b'1 v₁ = 0 from congrFun (bHy ⟨0, by omega⟩).2 0, add_zero],
           by rw [dotProduct_add, show dotProduct b'2 y₀ = c'2 by simpa using hy₀ 1, show dotProduct b'2 v₁ = 0 from congrFun (bHy ⟨0, by omega⟩).2 1, add_zero]⟩⟩
        rw [Fintype.linearIndependent_iff]; intro g hg; simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, smul_add] at hg; have hadd : (g 0 + g 1) • y₀ + g 1 • v₁ = 0 := by rw [add_smul]; rw [← hg]; abel
        have hg01 : g 0 + g 1 = 0 := by
          by_contra hne; apply hy0H
          have h := congrArg ((g 0 + g 1)⁻¹ • ·) (eq_neg_of_add_eq_zero_left hadd)
          rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at h; rw [h]; exact Hy.smul_mem _ (Hy.neg_mem (Hy.smul_mem _ (bHy ⟨0, by omega⟩).2))
        rw [hg01, zero_smul, zero_add] at hadd; have hg1 := (smul_eq_zero.mp hadd).resolve_right hv₁_ne; have hg0 : g 0 = 0 := by rw [hg1, add_zero] at hg01; exact hg01
        intro i; fin_cases i <;> assumption
    have ⟨y, hy_ne, hy1, hy2, hnot_outer⟩ : ∃ y : Fin 4 → K, y ≠ 0 ∧
        dotProduct b'1 y = c'1 ∧ dotProduct b'2 y = c'2 ∧ ¬ ∃ u : Fin 3 → K, U r₀ = Matrix.of fun i j => u i * y j := by
      have hy1_ne : y₁ ≠ 0 := fun h0 => one_ne_zero (Fintype.linearIndependent_iff.mp hli12 ![1, 0] (by simp [h0]) 0); have hy2_ne : y₂ ≠ 0 := fun h0 => one_ne_zero (Fintype.linearIndependent_iff.mp hli12 ![0, 1] (by simp [h0]) 1)
      by_cases h1 : ∃ u : Fin 3 → K, U r₀ = Matrix.of fun i j => u i * y₁ j
      · rcases h1 with ⟨u₁, h1⟩; refine ⟨y₂, hy2_ne, hy2_ok.1, hy2_ok.2, fun ⟨u₂, h2⟩ => ?_⟩
        have ⟨i, hi⟩ : ∃ i, u₁ i ≠ 0 := by by_contra h; push Not at h; exact hUr0 (by rw [h1]; ext i j; simp [h i])
        have hrow : u₁ i • y₁ + (-u₂ i) • y₂ = 0 := funext fun j => by have h := congrFun (congrFun (h1.symm.trans h2) i) j; simp only [Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul, Pi.zero_apply] at h ⊢; linear_combination h
        exact hi (by simpa using Fintype.linearIndependent_iff.mp hli12 ![u₁ i, -u₂ i] (by simpa using hrow) 0)
      · exact ⟨y₁, hy1_ne, hy1_ok.1, hy1_ok.2, h1⟩
    obtain ⟨Q, hQ0⟩ := exists_unit_row0 (by omega : 0 < 4) y hy_ne; let Mtilde : Matrix (Fin 3) (Fin 4) K := U r₀ * (Q⁻¹).1; let A3 : Matrix (Fin 3) (Fin 3) K := Matrix.of fun i j => Mtilde i j.succ
    have hA3_ne : A3 ≠ 0 := fun h0 => hnot_outer ⟨fun i => Mtilde i 0, Matrix.ext fun i j => by
      have hM : U r₀ = Mtilde * Q.1 := by dsimp only [Mtilde]; rw [Matrix.mul_assoc, Q.inv_mul, Matrix.mul_one]
      rw [hM, Matrix.mul_apply, Fin.sum_univ_succ]; have htail : ∑ k : Fin 3, Mtilde i k.succ * Q.1 k.succ j = 0 := Finset.sum_eq_zero fun k _ => by rw [show Mtilde i k.succ = 0 by simpa [A3] using congrFun (congrFun h0 i) k, zero_mul]
      rw [htail, add_zero, show Q.1 0 j = y j from congrFun hQ0 j]; rfl⟩
    let rhs := c r₀ - dotProduct (b r₀) y - ∑ i : Fin 3, Mtilde i 0 * T' i 0; obtain ⟨P3, hP3⟩ := gl3_hits_codim1 A3 hA3_ne rhs; let Xtilde : Matrix (Fin 3) (Fin 4) K := Matrix.of fun i => Fin.cases (T' i 0) (fun j => P3.1 i j)
    let Ytilde : Matrix (Fin 3) (Fin 4) K := Matrix.of fun i => Fin.cases (if i = 0 then 1 else 0) (fun j => if i = 0 then 0 else ((P3⁻¹).1 * T') j i); refine ⟨Xtilde * ((Q⁻¹).1)ᵀ, Ytilde * Q.1, ?_, fun r => ?_⟩
    · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc ((Q⁻¹).1)ᵀ Q.1ᵀ, ← Matrix.transpose_mul, Q.mul_inv, Matrix.transpose_one, Matrix.one_mul]
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_succ]; simp only [Matrix.transpose_apply, Xtilde, Ytilde, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
      by_cases hj : j = 0
      · subst hj; simp
      · simp only [hj, ↓reduceIte, mul_zero, zero_add]; change (P3.1 * ((P3⁻¹).1 * T')) i j = T' i j; rw [← Matrix.mul_assoc, P3.mul_inv, one_mul]
    · have hY0 : (Ytilde * Q.1) 0 = y := funext fun j => by
        have h0 : Q.1 0 j = y j := congrFun hQ0 j; simp [Matrix.mul_apply, Fin.sum_univ_succ, Ytilde, h0]
      have hr0_eq : matDot31 (U r₀) (Xtilde * ((Q⁻¹).1)ᵀ) + dotProduct (b r₀) y = c r₀ := by
        rw [matDot31_mul_right (U r₀) Xtilde ((Q⁻¹).1)ᵀ, Matrix.transpose_transpose]; change matDot31 Mtilde Xtilde + dotProduct (b r₀) y = c r₀
        have hsp : matDot31 Mtilde Xtilde = (∑ i : Fin 3, Mtilde i 0 * T' i 0) + matDot31 A3 P3.1 := by simp only [matDot31, Fin.sum_univ_succ, Xtilde, A3, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Finset.sum_add_distrib]
        rw [hsp, hP3]; simp only [rhs]; ring
      rw [hY0]; rcases hcov3 r with h | h | h
      · rw [h]; exact hr0_eq
      · rw [h, hUr1, matDot31_comm, matDot31_smul_right, matDot31_comm]; have hb1 : dotProduct (b r₁) y = c'1 + α₁ * dotProduct (b r₀) y := by simp only [b'1, sub_dotProduct, smul_dotProduct, smul_eq_mul] at hy1; linear_combination hy1
        rw [hb1]; simp only [c'1]; linear_combination α₁ * hr0_eq
      · rw [h, hUr2, matDot31_comm, matDot31_smul_right, matDot31_comm]; have hb2 : dotProduct (b r₂) y = c'2 + α₂ * dotProduct (b r₀) y := by simp only [b'2, sub_dotProduct, smul_dotProduct, smul_eq_mul] at hy2; linear_combination hy2
        rw [hb2]; simp only [c'2]; linear_combination α₂ * hr0_eq

/-- **`[ADVANCE B2.1 — HEADLINE CODIM-3 SURJECTIVITY FOR (3, 4) OVER EVERY FIELD K]`:**
Over **EVERY** field `K` (finite or infinite, any characteristic, including `𝔽₂` and `𝔽₄`),
**EVERY** affine sheet `z₀ + W ⊆ (K^{3 × 4})²` of codimension `≤ 3` (`21 ≤ finrank K W`) maps
**surjectively** onto `K^{3 × 3}` under `(X, Y) ↦ X * Yᵀ`! -/
theorem matmul_34_surjective_of_codim_le_3 {K : Type*} [Field K]
    (z₀ : Matrix (Fin 3) (Fin 4) K × Matrix (Fin 3) (Fin 4) K)
    (W : Submodule K (Matrix (Fin 3) (Fin 4) K × Matrix (Fin 3) (Fin 4) K))
    (hdim : 21 ≤ finrank K W) (T : Matrix (Fin 3) (Fin 3) K) :
    ∃ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ = T := by
  classical
  by_cases h22 : 22 ≤ finrank K W
  · exact matmul_surjective_of_codim_le_b_sub_m_add_one (m := 3) (b := 4) (by omega) (by omega) z₀ W h22 T
  have hq3 : finrank K ((Matrix (Fin 3) (Fin 4) K × Matrix (Fin 3) (Fin 4) K) ⧸ W) = 3 := by
    have h := Submodule.finrank_quotient_add_finrank W; have hV : finrank K (Matrix (Fin 3) (Fin 4) K × Matrix (Fin 3) (Fin 4) K) = 24 := by rw [Module.finrank_prod, Module.finrank_matrix]; simp
    omega
  let Bq := Module.finBasisOfFinrankEq K _ hq3; let φ : Fin 3 → (Matrix (Fin 3) (Fin 4) K × Matrix (Fin 3) (Fin 4) K) →ₗ[K] K := fun r => (Bq.coord r).comp W.mkQ
  let U : Fin 3 → Matrix (Fin 3) (Fin 4) K := fun r => Matrix.of fun i j => φ r (Matrix.single i j 1, 0); let V : Fin 3 → Matrix (Fin 3) (Fin 4) K := fun r => Matrix.of fun i j => φ r (0, Matrix.single i j 1); let c : Fin 3 → K := fun r => φ r z₀
  have hmat_decomp : ∀ M : Matrix (Fin 3) (Fin 4) K, M = ∑ i : Fin 3, ∑ j : Fin 4, M i j • Matrix.single i j (1 : K) := fun M => by
    ext i j; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single, Matrix.of_apply]; rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro s _ hsj; simp [hsj]
      · intro hm; exact absurd (Finset.mem_univ j) hm
    · intro r _ hri; exact Finset.sum_eq_zero fun _ _ => by simp [hri]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  have hφ_eq : ∀ r (p : Matrix (Fin 3) (Fin 4) K × Matrix (Fin 3) (Fin 4) K),
      φ r p = matDot31 (U r) p.1 + matDot31 (V r) p.2 := fun r ⟨X, Y⟩ => by
    have hXY : (X, Y) = (∑ i : Fin 3, ∑ j : Fin 4, X i j • (Matrix.single i j (1 : K), (0 : Matrix (Fin 3) (Fin 4) K))) +
        (∑ i : Fin 3, ∑ j : Fin 4, Y i j • ((0 : Matrix (Fin 3) (Fin 4) K), Matrix.single i j (1 : K))) :=
      Prod.ext (by simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero, Finset.sum_const_zero, add_zero]; exact hmat_decomp X)
               (by simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_zero, Finset.sum_const_zero, zero_add]; exact hmat_decomp Y)
    conv_lhs => rw [hXY]
    simp only [map_add, map_sum, map_smul, smul_eq_mul, matDot31, U, V, Matrix.of_apply]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _)
      (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _)
  have hmemW : ∀ X Y : Matrix (Fin 3) (Fin 4) K, (∀ r : Fin 3, matDot31 (U r) X + matDot31 (V r) Y = c r) → (X, Y) - z₀ ∈ W := fun X Y heq => by
    rw [← Submodule.Quotient.mk_eq_zero]; change W.mkQ ((X, Y) - z₀) = 0; rw [← Bq.sum_repr (W.mkQ ((X, Y) - z₀))]
    exact Finset.sum_eq_zero fun r _ => by
      have hr : Bq.repr (W.mkQ ((X, Y) - z₀)) r = 0 := by change φ r ((X, Y) - z₀) = 0; rw [map_sub, hφ_eq r (X, Y)]; exact sub_eq_zero.mpr (heq r)
      rw [hr, zero_smul]
  have hUV_li : LinearIndependent K (fun r : Fin 3 => (U r, V r)) := by
    rw [Fintype.linearIndependent_iff]; intro g hg r; obtain ⟨p, hp⟩ := Submodule.mkQ_surjective W (Bq r)
    have hsum0 : ∑ s : Fin 3, g s * φ s p = 0 := by
      have h1 : matDot31 (∑ s : Fin 3, g s • U s) p.1 + matDot31 (∑ s : Fin 3, g s • V s) p.2 = 0 := by
        rw [show ∑ s : Fin 3, g s • U s = 0 by simpa [Prod.fst_sum] using congrArg Prod.fst hg,
          show ∑ s : Fin 3, g s • V s = 0 by simpa [Prod.snd_sum] using congrArg Prod.snd hg,
          matDot31_zero_left, matDot31_zero_left, add_zero]
      rw [← h1]; simp only [hφ_eq, mul_add, Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) ?_ ?_ <;>
        (simp only [matDot31, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
         rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
         rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
    have hφp : ∀ s : Fin 3, φ s p = if s = r then 1 else 0 := fun s => by
      change Bq.coord s (W.mkQ p) = _; rw [hp, Module.Basis.coord_apply, Bq.repr_self, Finsupp.single_apply]
      by_cases hsr : s = r
      · subst hsr; simp
      · simp [hsr, Ne.symm hsr]
    simpa [hφp] using hsum0
  suffices hsolve : ∃ X Y : Matrix (Fin 3) (Fin 4) K, X * Yᵀ = T ∧ ∀ r : Fin 3, matDot31 (U r) X + matDot31 (V r) Y = c r by
    obtain ⟨X, Y, hXY, heq⟩ := hsolve; exact ⟨(X, Y) - z₀, hmemW X Y heq, by simpa [add_sub_cancel] using hXY⟩
  by_cases hU2 : ∃ n : Fin 4 → K, ∃ r₀ r₁ : Fin 3, r₀ ≠ r₁ ∧ LinearIndependent K ![U r₀ *ᵥ n, U r₁ *ᵥ n]
  · exact matmul_34_case_ge2_U U V c T hUV_li hU2
  by_cases hV2 : ∃ n : Fin 4 → K, ∃ r₀ r₁ : Fin 3, r₀ ≠ r₁ ∧ LinearIndependent K ![V r₀ *ᵥ n, V r₁ *ᵥ n]
  · have hli_sw : LinearIndependent K (fun r : Fin 3 => (V r, U r)) :=
      Fintype.linearIndependent_iff.mpr fun g hg => Fintype.linearIndependent_iff.mp hUV_li g (Prod.ext (congrArg Prod.snd hg) (congrArg Prod.fst hg))
    obtain ⟨Y, X, hYX, heq⟩ := matmul_34_case_ge2_U V U c Tᵀ hli_sw hV2; exact ⟨X, Y, by rw [← Matrix.transpose_transpose X, ← Matrix.transpose_mul, hYX, Matrix.transpose_transpose], fun r => by rw [add_comm]; exact heq r⟩
  have hle1_of : ∀ (M : Fin 3 → Matrix (Fin 3) (Fin 4) K),
      (¬ ∃ n : Fin 4 → K, ∃ r₀ r₁ : Fin 3, r₀ ≠ r₁ ∧ LinearIndependent K ![M r₀ *ᵥ n, M r₁ *ᵥ n]) →
      ∀ n : Fin 4 → K, finrank K ((Submodule.span K (Set.range M)).map (evalMatRight n)) ≤ 1 := fun M hnot n => by
    rw [show (Submodule.span K (Set.range M)).map (evalMatRight n) = Submodule.span K (Set.range fun r => M r *ᵥ n) by rw [Submodule.map_span]; congr 1; ext v; simp [evalMatRight]]
    by_cases hall0 : ∀ r : Fin 3, M r *ᵥ n = 0
    · rw [Submodule.span_eq_bot.mpr (by rintro _ ⟨r, rfl⟩; exact hall0 r), finrank_bot]; omega
    · push Not at hall0; obtain ⟨r₀, hr0⟩ := hall0; refine (Submodule.finrank_mono (Submodule.span_le.mpr ?_)).trans (finrank_span_singleton_le1 (M r₀ *ᵥ n))
      rintro _ ⟨r, rfl⟩; change M r *ᵥ n ∈ Submodule.span K {M r₀ *ᵥ n}; rw [Submodule.mem_span_singleton]
      by_cases hrr0 : r = r₀
      · exact ⟨1, by rw [hrr0, one_smul]⟩
      · by_contra hno; push Not at hno; exact hnot ⟨n, r₀, r, Ne.symm hrr0, li_two_of_not_smul hr0 (fun a h => hno a h.symm)⟩
  have hsum_ge3 : 3 ≤ finrank K (Submodule.span K (Set.range U)) + finrank K (Submodule.span K (Set.range V)) := by
    let SU := Submodule.span K (Set.range U); let SV := Submodule.span K (Set.range V); have hfr : finrank K (Submodule.span K (Set.range fun r : Fin 3 => (U r, V r))) = 3 := by simpa using finrank_span_eq_card hUV_li
    have hle : Submodule.span K (Set.range fun r : Fin 3 => (U r, V r)) ≤ SU.prod SV := Submodule.span_le.mpr (by rintro _ ⟨r, rfl⟩; exact ⟨Submodule.subset_span ⟨r, rfl⟩, Submodule.subset_span ⟨r, rfl⟩⟩)
    have h3 : 3 ≤ finrank K (SU.prod SV) := le_of_eq_of_le hfr.symm (Submodule.finrank_mono hle)
    have hprod : finrank K (SU.prod SV) = finrank K (Submodule.span K (Set.range U)) + finrank K (Submodule.span K (Set.range V)) := by rw [← Module.finrank_prod]; exact LinearEquiv.finrank_eq (Submodule.prodEquiv SU SV)
    omega
  by_cases hUdim2 : 2 ≤ finrank K (Submodule.span K (Set.range U))
  · by_cases hVdim2 : 2 ≤ finrank K (Submodule.span K (Set.range V))
    · obtain ⟨uX, huX, hU1⟩ := rank_one_rigidity_general _ hUdim2 (hle1_of U hU2); obtain ⟨uY, huY, hV1⟩ := rank_one_rigidity_general _ hVdim2 (hle1_of V hV2)
      choose a haU using fun r => hU1 (U r) (Submodule.subset_span ⟨r, rfl⟩); choose b hbV using fun r => hV1 (V r) (Submodule.subset_span ⟨r, rfl⟩)
      have hab_li : LinearIndependent K (fun r : Fin 3 => (a r, b r)) := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        exact Fintype.linearIndependent_iff.mp hUV_li g (Prod.ext
          (Matrix.ext fun i j => by
            have hj := congrFun (congrArg Prod.fst hg) j; simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_zero, Pi.zero_apply] at hj
            simp only [Prod.fst_sum, Prod.smul_fst, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, haU, Matrix.of_apply, Prod.fst_zero]; change ∑ r : Fin 3, g r * (uX i * a r j) = 0
            rw [show ∑ r : Fin 3, g r * (uX i * a r j) = uX i * ∑ r : Fin 3, g r * a r j by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, hj, mul_zero])
          (Matrix.ext fun i j => by
            have hj := congrFun (congrArg Prod.snd hg) j; simp only [Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Prod.snd_zero, Pi.zero_apply] at hj
            simp only [Prod.snd_sum, Prod.smul_snd, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hbV, Matrix.of_apply, Prod.snd_zero]; change ∑ r : Fin 3, g r * (uY i * b r j) = 0
            rw [show ∑ r : Fin 3, g r * (uY i * b r j) = uY i * ∑ r : Fin 3, g r * b r j by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, hj, mul_zero]))
      obtain ⟨P₁, hP₁0⟩ := exists_unit_row0 (by omega : 0 < 3) uX huX; obtain ⟨P₂, hP₂0⟩ := exists_unit_row0 (by omega : 0 < 3) uY huY; let T' := P₁.1 * T * P₂.1ᵀ
      obtain ⟨x₀, y₀, hx₀, hy₀, hxy, heq0⟩ := codim3_k4_hits_nonzero a b c hab_li (T' 0 0); obtain ⟨X', Y', hX'0, hY'0, hXY'⟩ := schur_extend_34 x₀ y₀ hx₀ hy₀ T' hxy; refine ⟨(P₁⁻¹).1 * X', (P₂⁻¹).1 * Y', ?_, fun r => ?_⟩
      · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc X', hXY']
        dsimp only [T']; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc (P₁⁻¹).1 P₁.1 T, P₁.inv_mul, Matrix.one_mul, Matrix.mul_assoc, ← Matrix.transpose_mul, P₂.inv_mul, Matrix.transpose_one, Matrix.mul_one]
      · rw [haU r, hbV r, row0_outer_dot P₁ uX hP₁0 (a r) X', row0_outer_dot P₂ uY hP₂0 (b r) Y', hX'0, hY'0]; exact heq0 r
    · obtain ⟨uX, huX, hU1⟩ := rank_one_rigidity_general _ hUdim2 (hle1_of U hU2)
      have hli_sw : LinearIndependent K (fun r : Fin 3 => (V r, U r)) := Fintype.linearIndependent_iff.mpr fun g hg => Fintype.linearIndependent_iff.mp hUV_li g (Prod.ext (congrArg Prod.snd hg) (congrArg Prod.fst hg))
      obtain ⟨Y, X, hYX, heq⟩ := matmul_34_case4b V U c Tᵀ hli_sw ⟨uX, huX, fun r => hU1 (U r) (Submodule.subset_span ⟨r, rfl⟩)⟩ (by omega)
      exact ⟨X, Y, by rw [← Matrix.transpose_transpose X, ← Matrix.transpose_mul, hYX, Matrix.transpose_transpose], fun r => by rw [add_comm]; exact heq r⟩
  · obtain ⟨uY, huY, hV1⟩ := rank_one_rigidity_general _ (by omega) (hle1_of V hV2); exact matmul_34_case4b U V c T hUV_li ⟨uY, huY, fun r => hV1 (V r) (Submodule.subset_span ⟨r, rfl⟩)⟩ (by omega)

/-- **`[ADVANCE B2.2 — EXACT CLASSIFICATION `minAvoidCodim(3, 4, K) = 4` OVER EVERY FIELD K]`:**
Closes Track 20's open `(3, 4)` rectangular fence (`[3, 4]`) to an **EXACT** equality over **EVERY** field `K`. -/
theorem matmul_34_exact_min_avoid_codim {K : Type*} [Field K] :
    (∀ (z₀ : Matrix (Fin 3) (Fin 4) K × Matrix (Fin 3) (Fin 4) K)
       (W : Submodule K (Matrix (Fin 3) (Fin 4) K × Matrix (Fin 3) (Fin 4) K)),
       21 ≤ finrank K W →
       ∀ T : Matrix (Fin 3) (Fin 3) K, ∃ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ = T) ∧
    (∃ (z₀ : Matrix (Fin 3) (Fin 4) K × Matrix (Fin 3) (Fin 4) K)
       (W : Submodule K (Matrix (Fin 3) (Fin 4) K × Matrix (Fin 3) (Fin 4) K))
       (T : Matrix (Fin 3) (Fin 3) K),
       finrank K W + 4 = 24 ∧ ∀ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ ≠ T) :=
  ⟨fun z₀ W hW T => matmul_34_surjective_of_codim_le_3 z₀ W hW T,
   matmul_rect_zero_row_avoiding_witness (m := 3) (b := 4) (by omega) (by omega)⟩

/-- **`[ADVANCE B2.3 — UPGRADED `(3, 4)` FINITE-FIELD SHEET-COVER LOWER BOUND `≥ |K|^4`]`:** -/
theorem matmul_34_sheet_cover_lb {K : Type*} [Field K] [Fintype K]
    {ι : Type*} (I : Finset ι)
    (z : ι → Matrix (Fin 3) (Fin 4) K × Matrix (Fin 3) (Fin 4) K)
    (W : ι → Submodule K (Matrix (Fin 3) (Fin 4) K × Matrix (Fin 3) (Fin 4) K))
    (havoid : ∀ α ∈ I, ∃ T : Matrix (Fin 3) (Fin 3) K, ∀ w ∈ W α, (z α + w).1 * (z α + w).2ᵀ ≠ T)
    (hcover : ∀ p : Matrix (Fin 3) (Fin 4) K × Matrix (Fin 3) (Fin 4) K, ∃ α ∈ I, p - z α ∈ W α) :
    Fintype.card K ^ 4 ≤ I.card := by
  classical
  set q := Fintype.card K
  have hq_pos : 0 < q := Fintype.card_pos
  have hcard_amb : Fintype.card (Matrix (Fin 3) (Fin 4) K × Matrix (Fin 3) (Fin 4) K) = q ^ 24 := by
    rw [Fintype.card_prod]; have hm : Fintype.card (Matrix (Fin 3) (Fin 4) K) = q ^ 12 := by change Fintype.card (Fin 3 → Fin 4 → K) = q ^ 12; simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, q]; ring
    rw [hm]; ring
  have hsheet_le : ∀ α ∈ I, Fintype.card (W α) * q ^ 4 ≤ q ^ 24 := fun α hα => by
    have hdim : finrank K (W α) ≤ 20 := by by_contra hgt; push Not at hgt; obtain ⟨T, hT⟩ := havoid α hα; obtain ⟨w, hw, hEq⟩ := matmul_34_surjective_of_codim_le_3 (z α) (W α) (by omega) T; exact hT w hw hEq
    rw [Module.card_eq_pow_finrank (K := K) (V := W α), ← pow_add]; exact Nat.pow_le_pow_right hq_pos (by omega)
  let S : ι → Finset (Matrix (Fin 3) (Fin 4) K × Matrix (Fin 3) (Fin 4) K) := fun α => Finset.univ.filter fun p => p - z α ∈ W α
  have hunion : q ^ 24 ≤ ∑ α ∈ I, Fintype.card (W α) := by
    have hsub : Finset.univ ⊆ I.biUnion S := fun p _ => by obtain ⟨α, hα, hp⟩ := hcover p; exact Finset.mem_biUnion.mpr ⟨α, hα, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
    have hcardS : ∀ α, (S α).card = Fintype.card (W α) := fun α => by
      have heq : S α = Finset.univ.image (fun w : W α => z α + w.1) := by
        ext p; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]; exact ⟨fun hp => ⟨⟨p - z α, hp⟩, add_sub_cancel (z α) p⟩, fun ⟨w, hw⟩ => by rw [← hw]; simp [w.2]⟩
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (add_left_cancel h))]; simp
    calc q ^ 24 = Finset.univ.card := by rw [Finset.card_univ, hcard_amb]
      _ ≤ (I.biUnion S).card := Finset.card_le_card hsub
      _ ≤ ∑ α ∈ I, (S α).card := Finset.card_biUnion_le
      _ = ∑ α ∈ I, Fintype.card (W α) := Finset.sum_congr rfl fun α _ => hcardS α
  have hmul : q ^ 24 * q ^ 4 ≤ I.card * q ^ 24 := calc
    q ^ 24 * q ^ 4 ≤ (∑ α ∈ I, Fintype.card (W α)) * q ^ 4 := Nat.mul_le_mul_right _ hunion
    _ = ∑ α ∈ I, Fintype.card (W α) * q ^ 4 := Finset.sum_mul _ _ _
    _ ≤ ∑ _α ∈ I, q ^ 24 := Finset.sum_le_sum hsheet_le
    _ = I.card * q ^ 24 := by simp
  rw [mul_comm] at hmul; exact Nat.le_of_mul_le_mul_right hmul (pow_pos hq_pos _)

open Classical in
/-- **`[ADVANCE B2.4 — UPGRADED `(3, 4)` `𝔽₄`-SOUND `Res(⊕)` LOWER BOUNDS (NONEMPTY-SHEET WIDTH ≥ 4, ≥ 16 INPUT LINE INDICES, ≥ 256 `𝔽₄` SHEETS)]`:**
*(Note: width `≥ 4` holds for every input clause with nonempty falsifier sheet `(sheet F4 C).Nonempty`,
derived purely from `minAvoidCodim(3, 4, F4) = 4`; on `rectMatmulUnsatPoly`, Track 14's monochromatic
cube-cover bound gives the stronger `≥ 24` Boolean input bound, while part 2 allows clause-dependent `T_α`.)* -/
theorem res_xor_f4_matmul_34_upgraded_lb :
    (∀ (Clauses : Set (List (LinLit 24))),
      KSoundEncoding F4 {rectMatmulUnsatPoly (m := 3) (b := 4) (by omega)} Clauses →
      ∀ (pf : GhostRefutation 24 Clauses),
        (∀ C ∈ Clauses, (sheet F4 C).Nonempty → 4 ≤ 24 - finrank F4 (clauseDir F4 C) ∧ 4 ≤ C.length) ∧
        16 ≤ (Finset.univ.filter fun u : Fin pf.lines.length => pf.lines[u.1] ∈ Clauses).card) ∧
    (∀ {ι : Type*} (I : Finset ι) (C : ι → List (LinLit 24)),
      (∀ α ∈ I, ∃ T : Matrix (Fin 3) (Fin 3) F4,
        ∀ z ∈ sheet F4 (C α), (vecToMatPairEquiv F4 3 4 z).1 * (vecToMatPairEquiv F4 3 4 z).2ᵀ ≠ T) →
      (∀ z : Fin 24 → F4, ∃ α ∈ I, z ∈ sheet F4 (C α)) →
      256 ≤ I.card) := by
  classical
  let e := vecToMatPairEquiv F4 3 4; refine ⟨fun Clauses hsound pf => ?_, fun I C havoid hcover => ?_⟩
  · let T₀ : Matrix (Fin 3) (Fin 3) F4 := Matrix.single 0 0 F4.omega; have hT00 : T₀ 0 0 = F4.omega := by simp [T₀, Matrix.single]
    have hcod4 : ∀ C ∈ Clauses, (sheet F4 C).Nonempty → 4 ≤ 24 - finrank F4 (clauseDir F4 C) ∧ 4 ≤ C.length := fun C hC ⟨z₀, hz₀⟩ => by
      have hcod_ub : 24 - finrank F4 (clauseDir F4 C) ≤ C.length := (sheet_eq_affine_and_codim_invariance F4 C).2.1
      have hdim_le : finrank F4 (clauseDir F4 C) ≤ 20 := by
        by_contra hgt; push Not at hgt
        obtain ⟨w, hw, hEq⟩ := matmul_34_surjective_of_codim_le_3 (e z₀) ((clauseDir F4 C).map e.toLinearMap)
          (by rw [LinearEquiv.finrank_map_eq]; exact hgt) T₀
        rcases Submodule.mem_map.mp hw with ⟨v, hv, rfl⟩; have hz_mem : z₀ + v ∈ sheet F4 C := by rw [(sheet_eq_affine_and_codim_invariance F4 C).1 z₀ hz₀]; simpa using hv
        have hz_var : z₀ + v ∈ variety F4 {rectMatmulUnsatPoly (m := 3) (b := 4) (by omega)} := rectMatmulUnsatPoly_f4_contains_fiber (m := 3) (b := 4) (by omega) T₀ hT00 (z₀ + v) (by simpa [e, map_add] using hEq)
        have hdisj := hsound C hC; have : z₀ + v ∈ sheet F4 C ∩ variety F4 {rectMatmulUnsatPoly (m := 3) (b := 4) (by omega)} := ⟨hz_mem, hz_var⟩; rw [hdisj] at this; exact this
      have h4 : 4 ≤ 24 - finrank F4 (clauseDir F4 C) := by omega
      exact ⟨h4, h4.trans hcod_ub⟩
    refine ⟨hcod4, ?_⟩
    let I : Finset (Fin pf.lines.length) := Finset.univ.filter fun u => pf.lines[u.1] ∈ Clauses; let S : Fin pf.lines.length → Finset (Fin 24 → ZMod 2) := fun u => Finset.univ.filter fun x => x ∈ sheet (ZMod 2) pf.lines[u.1]
    have hcov : (Finset.univ : Finset (Fin 24 → ZMod 2)) ⊆ I.biUnion S := fun x _ => by
      obtain ⟨u, huC, hxu⟩ := refutation_inputClauses_cover_bool pf x; exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huC⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxu⟩⟩
    have hcard_le : ∀ u ∈ I, (S u).card * 16 ≤ 2 ^ 24 := fun u hu => by
      have huC : pf.lines[u.1] ∈ Clauses := (Finset.mem_filter.mp hu).2
      by_cases hne2 : (S u).Nonempty
      · obtain ⟨x₀, hx₀⟩ := hne2; have hx₀S : x₀ ∈ sheet (ZMod 2) pf.lines[u.1] := (Finset.mem_filter.mp hx₀).2
        have hne4 : (sheet F4 pf.lines[u.1]).Nonempty := ⟨fun i => algebraMap (ZMod 2) F4 (x₀ i), fun l hl => by
          have h0 : ∑ i, l.coeff i * x₀ i = l.rhs + 1 := by simpa [isFalsified, evalLin] using hx₀S l hl
          change ∑ i, algebraMap (ZMod 2) F4 (l.coeff i) * algebraMap (ZMod 2) F4 (x₀ i) = algebraMap (ZMod 2) F4 (l.rhs + 1)
          rw [← h0, map_sum]; exact Finset.sum_congr rfl fun i _ => (map_mul _ _ _).symm⟩
        have hcod := (hcod4 _ huC hne4).1; have hinv := (sheet_eq_affine_and_codim_invariance F4 pf.lines[u.1]).2.2
        have hcardS : (S u).card = 2 ^ finrank (ZMod 2) (clauseDir (ZMod 2) pf.lines[u.1]) := by
          have hbij : S u = Finset.univ.image (fun w : clauseDir (ZMod 2) pf.lines[u.1] => x₀ + w.1) := by
            ext x; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]; rw [(sheet_eq_affine_and_codim_invariance (ZMod 2) pf.lines[u.1]).1 x₀ hx₀S]
            exact ⟨fun h => ⟨⟨x - x₀, h⟩, add_sub_cancel x₀ x⟩, fun ⟨w, hw⟩ => by rw [← hw]; simp [w.2]⟩
          rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (add_left_cancel h)), Finset.card_univ]; simpa [Nat.card_eq_fintype_card, ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := clauseDir (ZMod 2) pf.lines[u.1])
        have hle : finrank F4 (clauseDir F4 pf.lines[u.1]) ≤ 24 := (Submodule.finrank_le _).trans (by simp); rw [hcardS, show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne2]; simp
    have hunion : 2 ^ 24 ≤ ∑ u ∈ I, (S u).card := by
      have htot : (Finset.univ : Finset (Fin 24 → ZMod 2)).card = 2 ^ 24 := by rw [Finset.card_univ, Fintype.card_pi]; simp [ZMod.card]
      rw [← htot]; exact (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    have hmul : 2 ^ 24 * 16 ≤ I.card * 2 ^ 24 := calc
      2 ^ 24 * 16 ≤ (∑ u ∈ I, (S u).card) * 16 := Nat.mul_le_mul_right _ hunion
      _ = ∑ u ∈ I, (S u).card * 16 := Finset.sum_mul _ _ _
      _ ≤ ∑ _u ∈ I, 2 ^ 24 := Finset.sum_le_sum hcard_le
      _ = I.card * 2 ^ 24 := by simp
    rw [mul_comm] at hmul; exact Nat.le_of_mul_le_mul_right hmul (by positivity)
  · let I' := I.filter fun α => (sheet F4 (C α)).Nonempty
    have hpick : ∀ α, ∃ z₀ : Fin 24 → F4, α ∈ I' → z₀ ∈ sheet F4 (C α) := fun α => by
      by_cases h : α ∈ I'
      · obtain ⟨z₀, hz₀⟩ := (Finset.mem_filter.mp h).2; exact ⟨z₀, fun _ => hz₀⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose z₀ hz₀ using hpick
    have hlb := matmul_34_sheet_cover_lb (K := F4) I' (fun α => e (z₀ α)) (fun α => (clauseDir F4 (C α)).map e.toLinearMap)
      (fun α hα => by
        obtain ⟨T, hT⟩ := havoid α (Finset.mem_filter.mp hα).1; refine ⟨T, fun w hw => ?_⟩; rcases Submodule.mem_map.mp hw with ⟨v, hv, rfl⟩
        have hz_mem : z₀ α + v ∈ sheet F4 (C α) := by rw [(sheet_eq_affine_and_codim_invariance F4 (C α)).1 (z₀ α) (hz₀ α hα)]; simpa using hv
        simpa [e, map_add] using hT (z₀ α + v) hz_mem)
      (fun p => by
        obtain ⟨α, hα, hz⟩ := hcover (e.symm p); have hα' : α ∈ I' := Finset.mem_filter.mpr ⟨hα, ⟨e.symm p, hz⟩⟩; refine ⟨α, hα', ?_⟩
        have hdiff : e.symm p - z₀ α ∈ clauseDir F4 (C α) := ((sheet_eq_affine_and_codim_invariance F4 (C α)).1 (z₀ α) (hz₀ α hα') (e.symm p)).mp hz; rw [show p - e (z₀ α) = e (e.symm p - z₀ α) by rw [map_sub, e.apply_symm_apply]]
        exact Submodule.mem_map_of_mem hdiff)
    rw [F4.card_eq_four] at hlb; have h256 : (256 : ℕ) = 4 ^ 4 := by norm_num
    rw [h256]; exact hlb.trans (Finset.card_le_card (Finset.filter_subset _ I))

end Section4FrontB2MinAvoid34

end HyperbolicResXor.Proofs
