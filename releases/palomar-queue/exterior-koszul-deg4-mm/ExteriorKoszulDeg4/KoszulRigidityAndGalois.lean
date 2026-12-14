module

public import ExteriorKoszulDeg4.RM3Peeling
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Exterior Algebra `Λ² ∧ Λ² → Λ⁴` Bridge, General-`s` `4s + 2` Koszul Rigidity, & Universal `𝔽_{2^s}^4` Galois Family

Sections 1–2 of the standalone `ExteriorKoszulDeg4` formalization:
1. Coordinate-free and matrix-coordinate alternating 2-forms, graded Leibniz contraction rule,
   and exact algebraic bridge `IsDegLe 3 (∑ q_i r_i) ↔ ∑ ω_i ∧ u_i = 0`.
2. Three-step binary contraction engine at `min_rank ≥ 2s + 2` (L1: 3-form contraction rigidity;
   L2: local-to-global linear span rigidity; L3: wedge-pair symmetry and independence),
   pointwise-sharp general-`s` exterior 4-form Koszul rigidity at `4s + 2` with exact syzygy
   kernel dimension `s(s + 1)/2`, universal sharp Galois obstruction family over `𝔽_{2^s}^4`
   at `min_rank = 4s` for every `s ≥ 1`, and the exact `4s` vs `4s + 2` threshold dichotomy.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ExteriorKoszulDeg4

open scoped BigOperators Matrix
open Module Submodule
open ExteriorKoszulDeg4.Proofs

lemma Alt2FormOn.symm {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (ω : Alt2FormOn E) (x y : E) : ω.bilin x y = ω.bilin y x := by
  have h := alternating_skew ω.bilin ω.alt x y
  rw [zmod2_neg_eq] at h
  exact h.symm

/-- Symplectic rank of a coordinate-free alternating 2-form `ω : Alt2FormOn E`. -/
noncomputable def Alt2FormOn.sympRank {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (ω : Alt2FormOn E) : ℕ :=
  finrank (ZMod 2) (LinearMap.range ω.bilin)

/-- Restriction of a bilinear form `B : E →ₗ E →ₗ 𝔽₂` to a linear subspace `H ≤ E`. -/
def restrictBilin {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) (H : Submodule (ZMod 2) E) :
    H →ₗ[ZMod 2] H →ₗ[ZMod 2] ZMod 2 where
  toFun x := (B x.1).comp H.subtype
  map_add' _ _ := LinearMap.ext fun _ => by change B (_ + _) _ = _; simp [map_add]
  map_smul' _ _ := LinearMap.ext fun _ => by change B (_ • _) _ = _; simp [map_smul]

/-- Restriction of an alternating 2-form `ω : Alt2FormOn E` to a linear subspace `H ≤ E`. -/
def Alt2FormOn.restrict {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (ω : Alt2FormOn E) (H : Submodule (ZMod 2) E) : Alt2FormOn H where
  bilin := restrictBilin ω.bilin H
  alt x := ω.alt x.1


/-- Scalar multiple of an alternating 2-form on `𝔽₂^N`. -/
def Alt2Form.smul {N : ℕ} (c : ZMod 2) (ω : Alt2Form N) : Alt2Form N where
  mat := c • ω.mat
  symm i j := by simp [ω.symm]
  diag_zero i := by simp [ω.diag_zero]

/-- Bilinear form `(x, y) ↦ xᵀ ω.mat y` associated to `ω : Alt2Form N`. -/
def Alt2Form.toBilin {N : ℕ} (ω : Alt2Form N) :
    (Fin N → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun x :=
    { toFun := fun y => ∑ i : Fin N, ∑ j : Fin N, x i * ω.mat i j * y j
      map_add' := fun y₁ y₂ => by
        simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c y => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring }
  map_add' x₁ x₂ := LinearMap.ext fun y => by
    change ∑ i : Fin N, ∑ j : Fin N, (x₁ i + x₂ i) * ω.mat i j * y j =
      (∑ i : Fin N, ∑ j : Fin N, x₁ i * ω.mat i j * y j) +
      (∑ i : Fin N, ∑ j : Fin N, x₂ i * ω.mat i j * y j)
    simp_rw [add_mul, Finset.sum_add_distrib]
  map_smul' c x := LinearMap.ext fun y => by
    change ∑ i : Fin N, ∑ j : Fin N, (c * x i) * ω.mat i j * y j =
      c * ∑ i : Fin N, ∑ j : Fin N, x i * ω.mat i j * y j
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma Alt2Form.toBilin_apply {N : ℕ} (ω : Alt2Form N) (x y : Fin N → ZMod 2) :
    ω.toBilin x y = ∑ i : Fin N, ∑ j : Fin N, x i * ω.mat i j * y j := rfl

lemma Alt2Form.toBilin_single {N : ℕ} (ω : Alt2Form N) (a b : Fin N) :
    ω.toBilin (Pi.single a 1) (Pi.single b 1) = ω.mat a b := by
  rw [Alt2Form.toBilin_apply]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hjb; simp [Pi.single_eq_of_ne hjb]
    · intro h; exact absurd (Finset.mem_univ b) h
  · intro i _ hia
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [Pi.single_eq_of_ne hia]
  · intro h; exact absurd (Finset.mem_univ a) h

lemma Alt2Form.toBilin_self {N : ℕ} (ω : Alt2Form N) (x : Fin N → ZMod 2) :
    ω.toBilin x x = 0 := by
  rw [Alt2Form.toBilin_apply]
  -- Pair off-diagonal terms `(i, j)` and `(j, i)` using `ω.symm`, kill diagonal via `ω.diag_zero`.
  have h1 : (∑ i : Fin N, ∑ j : Fin N, x i * ω.mat i j * x j) =
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), x i * ω.mat i j * x j) +
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => j < i), x i * ω.mat i j * x j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsplit : Finset.univ =
        insert i ((Finset.univ.filter fun j : Fin N => i < j) ∪
          (Finset.univ.filter fun j : Fin N => j < i)) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union,
        Finset.mem_filter, true_and, true_iff]
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact Or.inr (Or.inl hlt)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hgt)
    have hnot : i ∉ (Finset.univ.filter fun j : Fin N => i < j) ∪
        (Finset.univ.filter fun j : Fin N => j < i) := by
      simp
    have hdisj : Disjoint (Finset.univ.filter fun j : Fin N => i < j)
        (Finset.univ.filter fun j : Fin N => j < i) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
      exact lt_asymm hj1 hj2
    conv_lhs => rw [hsplit]
    rw [Finset.sum_insert hnot, ω.diag_zero, mul_zero, zero_mul, zero_add, Finset.sum_union hdisj]
  rw [h1]
  have hswap : (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => j < i), x i * ω.mat i j * x j) =
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), x i * ω.mat i j * x j) := by
    have hleft : (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => j < i), x i * ω.mat i j * x j) =
        ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.2 < p.1),
          x p.1 * ω.mat p.1 p.2 * x p.2 := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_filter]
    have hright : (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), x i * ω.mat i j * x j) =
        ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
          x p.1 * ω.mat p.1 p.2 * x p.2 := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_filter]
    rw [hleft, hright]
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq; refine ⟨(q.2, q.1), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hq
    · intro p _; dsimp only; rw [ω.symm]; ring
  rw [hswap, zmod2_add_self]

/-- View `ω : Alt2Form N` as a coordinate-free `Alt2FormOn (Fin N → ZMod 2)`. -/
def Alt2Form.toAlt2FormOn {N : ℕ} (ω : Alt2Form N) : Alt2FormOn (Fin N → ZMod 2) where
  bilin := ω.toBilin
  alt := ω.toBilin_self

/-- Coordinate linear equivalence `(Fin N → ZMod 2) ≃ₗ ((Fin N → ZMod 2) →ₗ ZMod 2)` via dot product. -/
def dualEquivFin (N : ℕ) : (Fin N → ZMod 2) ≃ₗ[ZMod 2] ((Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2) where
  toFun v :=
    { toFun := fun y => ∑ j : Fin N, v j * y j
      map_add' := fun y₁ y₂ => by simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c y => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring }
  invFun φ j := φ (Pi.single j 1)
  map_add' v₁ v₂ := LinearMap.ext fun y => by
    change ∑ j : Fin N, (v₁ j + v₂ j) * y j =
      (∑ j : Fin N, v₁ j * y j) + (∑ j : Fin N, v₂ j * y j)
    simp_rw [add_mul, Finset.sum_add_distrib]
  map_smul' c v := LinearMap.ext fun y => by
    change ∑ j : Fin N, (c * v j) * y j = c * ∑ j : Fin N, v j * y j
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  left_inv v := by
    funext j
    change ∑ k : Fin N, v k * (Pi.single j (1 : ZMod 2) : Fin N → ZMod 2) k = v j
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
    · intro h; exact absurd (Finset.mem_univ j) h
  right_inv φ := LinearMap.ext fun y => by
    have hy : y = ∑ j : Fin N, y j • (Pi.single j (1 : ZMod 2) : Fin N → ZMod 2) := by
      funext k
      rw [Finset.sum_apply, Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [Pi.single_eq_of_ne (Ne.symm hjk)]
      · intro h; exact absurd (Finset.mem_univ k) h
    change ∑ j : Fin N, φ (Pi.single j 1) * y j = φ y
    conv_rhs => rw [hy]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]

lemma toLin'_eq_dualEquiv_comp_toBilin {N : ℕ} (ω : Alt2Form N) :
    (dualEquivFin N).toLinearMap.comp (Matrix.toLin' ω.mat) = ω.toBilin := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  change ∑ j : Fin N, (Matrix.mulVec ω.mat x) j * y j =
    ∑ i : Fin N, ∑ j : Fin N, x i * ω.mat i j * y j
  simp only [Matrix.mulVec, dotProduct]
  calc ∑ j : Fin N, (∑ i : Fin N, ω.mat j i * x i) * y j
      = ∑ j : Fin N, ∑ i : Fin N, x i * ω.mat i j * y j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by rw [ω.symm j i]; ring
    _ = ∑ i : Fin N, ∑ j : Fin N, x i * ω.mat i j * y j := Finset.sum_comm

lemma Alt2Form.sympRank_eq_toAlt2FormOn {N : ℕ} (ω : Alt2Form N) :
    ω.sympRank = ω.toAlt2FormOn.sympRank := by
  change finrank (ZMod 2) (LinearMap.range (Matrix.toLin' ω.mat)) =
    finrank (ZMod 2) (LinearMap.range ω.toBilin)
  rw [← toLin'_eq_dualEquiv_comp_toBilin ω, LinearMap.range_comp]
  exact ((dualEquivFin N).finrank_map_eq _).symm

lemma sum_toBilin_eq_mat_sum {N s : ℕ} (ω : Fin s → Alt2Form N) (c : Fin s → ZMod 2) :
    (∑ i : Fin s, c i • (ω i).toBilin) =
      (Alt2Form.mk (∑ i : Fin s, c i • (ω i).mat)
        (fun a b => by simp only [Matrix.sum_apply, Matrix.smul_apply]; exact Finset.sum_congr rfl fun i _ => by rw [(ω i).symm])
        (fun a => by simp only [Matrix.sum_apply, Matrix.smul_apply]; exact Finset.sum_eq_zero fun i _ => by rw [(ω i).diag_zero, smul_zero])).toBilin := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Alt2Form.toBilin_apply, Matrix.sum_apply, Matrix.smul_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma finrank_range_sum_toBilin {N s : ℕ} (ω : Fin s → Alt2Form N) (c : Fin s → ZMod 2) :
    finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).toBilin)) =
      finrank (ZMod 2) (LinearMap.range (Matrix.toLin' (∑ i : Fin s, c i • (ω i).mat))) := by
  let Ω : Alt2Form N :=
    ⟨∑ i : Fin s, c i • (ω i).mat,
      fun a b => by simp only [Matrix.sum_apply, Matrix.smul_apply]; exact Finset.sum_congr rfl fun i _ => by rw [(ω i).symm],
      fun a => by simp only [Matrix.sum_apply, Matrix.smul_apply]; exact Finset.sum_eq_zero fun i _ => by rw [(ω i).diag_zero, smul_zero]⟩
  have h1 : (∑ i : Fin s, c i • (ω i).toBilin) = Ω.toBilin := sum_toBilin_eq_mat_sum ω c
  rw [h1]
  exact (Ω.sympRank_eq_toAlt2FormOn).symm

/-- Build an `Alt2Form N` from a coordinate-free `Alt2FormOn (Fin N → ZMod 2)`. -/
def Alt2Form.ofAlt2FormOn {N : ℕ} (ω : Alt2FormOn (Fin N → ZMod 2)) : Alt2Form N where
  mat i j := ω.bilin (Pi.single i 1) (Pi.single j 1)
  symm _ _ := ω.symm _ _
  diag_zero _ := ω.alt _

lemma Alt2Form.ofAlt2FormOn_toBilin {N : ℕ} (ω : Alt2FormOn (Fin N → ZMod 2)) :
    (Alt2Form.ofAlt2FormOn ω).toBilin = ω.bilin := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  have hx : x = ∑ i : Fin N, x i • (Pi.single i (1 : ZMod 2) : Fin N → ZMod 2) := by
    funext k; rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [Pi.single_eq_of_ne (Ne.symm hjk)]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hy : y = ∑ j : Fin N, y j • (Pi.single j (1 : ZMod 2) : Fin N → ZMod 2) := by
    funext k; rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [Pi.single_eq_of_ne (Ne.symm hjk)]
    · intro h; exact absurd (Finset.mem_univ k) h
  conv_rhs => rw [hx, hy]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, Alt2Form.toBilin_apply, Alt2Form.ofAlt2FormOn]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring


end ExteriorKoszulDeg4

namespace ExteriorKoszulDeg4.Proofs

open scoped BigOperators Matrix
open Module Submodule

section ExteriorAlgebra

lemma wedge22EvalBilin_comm {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (B₁ B₂ : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) (v₁ v₂ v₃ v₄ : E) :
    wedge22EvalBilin B₁ B₂ v₁ v₂ v₃ v₄ = wedge22EvalBilin B₂ B₁ v₁ v₂ v₃ v₄ := by
  unfold wedge22EvalBilin; ring

lemma wedge22EvalBilin_self {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) (v₁ v₂ v₃ v₄ : E) :
    wedge22EvalBilin B B v₁ v₂ v₃ v₄ = 0 := by
  unfold wedge22EvalBilin
  calc B v₁ v₂ * B v₃ v₄ + B v₁ v₃ * B v₂ v₄ + B v₁ v₄ * B v₂ v₃ +
        B v₃ v₄ * B v₁ v₂ + B v₂ v₄ * B v₁ v₃ + B v₂ v₃ * B v₁ v₄
      = (B v₁ v₂ * B v₃ v₄ + B v₁ v₂ * B v₃ v₄) +
        (B v₁ v₃ * B v₂ v₄ + B v₁ v₃ * B v₂ v₄) +
        (B v₁ v₄ * B v₂ v₃ + B v₁ v₄ * B v₂ v₃) := by ring
    _ = 0 := by simp [zmod2_add_self]

/-- Graded Leibniz contraction rule: `ι_v(B₁ ∧ B₂) = (ι_v B₁) ∧ B₂ + (ι_v B₂) ∧ B₁` in `Λ³(E)`. -/
lemma wedge22EvalBilin_contraction {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (B₁ B₂ : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) (v w₁ w₂ w₃ : E) :
    wedge22EvalBilin B₁ B₂ v w₁ w₂ w₃ =
      wedge12Eval (B₁ v) B₂ w₁ w₂ w₃ + wedge12Eval (B₂ v) B₁ w₁ w₂ w₃ := by
  unfold wedge22EvalBilin wedge12Eval; ring

lemma wedge22EvalBilin_add_right {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (B₁ B₂ B₃ : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) (v₁ v₂ v₃ v₄ : E) :
    wedge22EvalBilin B₁ (B₂ + B₃) v₁ v₂ v₃ v₄ =
      wedge22EvalBilin B₁ B₂ v₁ v₂ v₃ v₄ + wedge22EvalBilin B₁ B₃ v₁ v₂ v₃ v₄ := by
  unfold wedge22EvalBilin
  simp only [LinearMap.add_apply]; ring

lemma wedge22EvalBilin_smul_right {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (B₁ B₂ : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) (c : ZMod 2) (v₁ v₂ v₃ v₄ : E) :
    wedge22EvalBilin B₁ (c • B₂) v₁ v₂ v₃ v₄ =
      c * wedge22EvalBilin B₁ B₂ v₁ v₂ v₃ v₄ := by
  unfold wedge22EvalBilin
  simp only [LinearMap.smul_apply, smul_eq_mul]; ring

lemma wedge22EvalBilin_sum_right {E ι : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (B₁ : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) (s : Finset ι)
    (F : ι → E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) (v₁ v₂ v₃ v₄ : E) :
    wedge22EvalBilin B₁ (∑ i ∈ s, F i) v₁ v₂ v₃ v₄ =
      ∑ i ∈ s, wedge22EvalBilin B₁ (F i) v₁ v₂ v₃ v₄ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wedge22EvalBilin]
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha, wedge22EvalBilin_add_right, ih, Finset.sum_insert ha]

lemma wedge22EvalBilin_sum_left {E ι : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (s : Finset ι) (F : ι → E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2)
    (B₂ : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) (v₁ v₂ v₃ v₄ : E) :
    wedge22EvalBilin (∑ i ∈ s, F i) B₂ v₁ v₂ v₃ v₄ =
      ∑ i ∈ s, wedge22EvalBilin (F i) B₂ v₁ v₂ v₃ v₄ := by
  rw [wedge22EvalBilin_comm, wedge22EvalBilin_sum_right]
  exact Finset.sum_congr rfl fun i _ => wedge22EvalBilin_comm _ _ _ _ _ _

lemma wedge22EvalBilin_smul_left {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (c : ZMod 2) (B₁ B₂ : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) (v₁ v₂ v₃ v₄ : E) :
    wedge22EvalBilin (c • B₁) B₂ v₁ v₂ v₃ v₄ =
      c * wedge22EvalBilin B₁ B₂ v₁ v₂ v₃ v₄ := by
  rw [wedge22EvalBilin_comm, wedge22EvalBilin_smul_right, wedge22EvalBilin_comm]

/-- Every Koszul syzygy is automatically a 4-form syzygy in `Λ⁴(E)`. -/
lemma isFourFormSyzygyOn_of_isKoszulSyzygyOn {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {s : ℕ} {ω u : Fin s → Alt2FormOn E} (hk : IsKoszulSyzygyOn ω u) :
    IsFourFormSyzygyOn ω u := by
  obtain ⟨α, hsymm, hu⟩ := hk
  intro v₁ v₂ v₃ v₄
  have h1 : ∑ i : Fin s, wedge22EvalBilin (ω i).bilin (u i).bilin v₁ v₂ v₃ v₄ =
      ∑ i : Fin s, ∑ j : Fin s, α i j * wedge22EvalBilin (ω i).bilin (ω j).bilin v₁ v₂ v₃ v₄ := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hu i, wedge22EvalBilin_sum_right]
    refine Finset.sum_congr rfl fun j _ => wedge22EvalBilin_smul_right _ _ _ _ _ _ _
  rw [h1]
  have hsplit : (∑ i : Fin s, ∑ j : Fin s, α i j * wedge22EvalBilin (ω i).bilin (ω j).bilin v₁ v₂ v₃ v₄) =
      (∑ i : Fin s, ∑ j ∈ Finset.univ.filter (fun j : Fin s => i < j),
        α i j * wedge22EvalBilin (ω i).bilin (ω j).bilin v₁ v₂ v₃ v₄) +
      (∑ i : Fin s, ∑ j ∈ Finset.univ.filter (fun j : Fin s => j < i),
        α i j * wedge22EvalBilin (ω i).bilin (ω j).bilin v₁ v₂ v₃ v₄) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs : Finset.univ =
        insert i ((Finset.univ.filter fun j : Fin s => i < j) ∪
          (Finset.univ.filter fun j : Fin s => j < i)) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union,
        Finset.mem_filter, true_and, true_iff]
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact Or.inr (Or.inl hlt)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hgt)
    have hnot : i ∉ (Finset.univ.filter fun j : Fin s => i < j) ∪
        (Finset.univ.filter fun j : Fin s => j < i) := by simp
    have hdisj : Disjoint (Finset.univ.filter fun j : Fin s => i < j)
        (Finset.univ.filter fun j : Fin s => j < i) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact lt_asymm h1 h2
    conv_lhs => rw [hs]
    rw [Finset.sum_insert hnot, wedge22EvalBilin_self, mul_zero, zero_add, Finset.sum_union hdisj]
  rw [hsplit]
  have hswap : (∑ i : Fin s, ∑ j ∈ Finset.univ.filter (fun j : Fin s => j < i),
        α i j * wedge22EvalBilin (ω i).bilin (ω j).bilin v₁ v₂ v₃ v₄) =
      (∑ i : Fin s, ∑ j ∈ Finset.univ.filter (fun j : Fin s => i < j),
        α i j * wedge22EvalBilin (ω i).bilin (ω j).bilin v₁ v₂ v₃ v₄) := by
    have hL : (∑ i : Fin s, ∑ j ∈ Finset.univ.filter (fun j : Fin s => j < i),
          α i j * wedge22EvalBilin (ω i).bilin (ω j).bilin v₁ v₂ v₃ v₄) =
        ∑ p ∈ (Finset.univ : Finset (Fin s × Fin s)).filter (fun p => p.2 < p.1),
          α p.1 p.2 * wedge22EvalBilin (ω p.1).bilin (ω p.2).bilin v₁ v₂ v₃ v₄ := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_filter]
    have hR : (∑ i : Fin s, ∑ j ∈ Finset.univ.filter (fun j : Fin s => i < j),
          α i j * wedge22EvalBilin (ω i).bilin (ω j).bilin v₁ v₂ v₃ v₄) =
        ∑ p ∈ (Finset.univ : Finset (Fin s × Fin s)).filter (fun p => p.1 < p.2),
          α p.1 p.2 * wedge22EvalBilin (ω p.1).bilin (ω p.2).bilin v₁ v₂ v₃ v₄ := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_filter]
    rw [hL, hR]
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq; refine ⟨(q.2, q.1), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hq
    · intro p _; dsimp only; rw [hsymm p.1 p.2, wedge22EvalBilin_comm]
  rw [hswap, zmod2_add_self]

/-! #### Symmetry, Alternating Property, & Coordinate Basis Equivalence for `wedge22Eval` -/

lemma wedge22Eval_swap12 {N : ℕ} (ω₁ ω₂ : Alt2Form N) (a b c d : Fin N) :
    wedge22Eval ω₁ ω₂ b a c d = wedge22Eval ω₁ ω₂ a b c d := by
  unfold wedge22Eval
  rw [ω₁.symm b a, ω₂.symm b a]; ring

lemma wedge22Eval_swap23 {N : ℕ} (ω₁ ω₂ : Alt2Form N) (a b c d : Fin N) :
    wedge22Eval ω₁ ω₂ a c b d = wedge22Eval ω₁ ω₂ a b c d := by
  unfold wedge22Eval
  rw [ω₁.symm c b, ω₂.symm c b]; ring

lemma wedge22Eval_swap34 {N : ℕ} (ω₁ ω₂ : Alt2Form N) (a b c d : Fin N) :
    wedge22Eval ω₁ ω₂ a b d c = wedge22Eval ω₁ ω₂ a b c d := by
  unfold wedge22Eval
  rw [ω₁.symm d c, ω₂.symm d c]; ring

lemma wedge22Eval_eq_zero_of_eq12 {N : ℕ} (ω₁ ω₂ : Alt2Form N) (a c d : Fin N) :
    wedge22Eval ω₁ ω₂ a a c d = 0 := by
  unfold wedge22Eval
  rw [ω₁.diag_zero, ω₂.diag_zero, zero_mul, mul_zero, zero_add]
  calc ω₁.mat a c * ω₂.mat a d + ω₁.mat a d * ω₂.mat a c + 0 +
        ω₁.mat a d * ω₂.mat a c + ω₁.mat a c * ω₂.mat a d
      = (ω₁.mat a c * ω₂.mat a d + ω₁.mat a c * ω₂.mat a d) +
        (ω₁.mat a d * ω₂.mat a c + ω₁.mat a d * ω₂.mat a c) := by ring
    _ = 0 := by simp [zmod2_add_self]

lemma wedge22Eval_eq_zero_of_not_distinct {N : ℕ} (ω₁ ω₂ : Alt2Form N) (a b c d : Fin N)
    (h : a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d) :
    wedge22Eval ω₁ ω₂ a b c d = 0 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact wedge22Eval_eq_zero_of_eq12 ω₁ ω₂ a c d
  · rw [← wedge22Eval_swap23]; exact wedge22Eval_eq_zero_of_eq12 ω₁ ω₂ a b d
  · rw [← wedge22Eval_swap34, ← wedge22Eval_swap23]; exact wedge22Eval_eq_zero_of_eq12 ω₁ ω₂ a b c
  · rw [← wedge22Eval_swap12, ← wedge22Eval_swap23]; exact wedge22Eval_eq_zero_of_eq12 ω₁ ω₂ b a d
  · rw [← wedge22Eval_swap34, ← wedge22Eval_swap12, ← wedge22Eval_swap23]
    exact wedge22Eval_eq_zero_of_eq12 ω₁ ω₂ b a c
  · rw [← wedge22Eval_swap23, ← wedge22Eval_swap12, ← wedge22Eval_swap34, ← wedge22Eval_swap23]
    exact wedge22Eval_eq_zero_of_eq12 ω₁ ω₂ c a b

lemma wedge22Eval_all_of_ordered {N s : ℕ} {ω u : Fin s → Alt2Form N}
    (hord : IsFourFormSyzygy ω u) (a b c d : Fin N) :
    ∑ i : Fin s, wedge22Eval (ω i) (u i) a b c d = 0 := by
  -- Bubble-sort `(a, b, c, d)` into sorted order using adjacent swaps (which preserve `wedge22Eval`).
  have hswap12 : ∀ x y z w,
      (∑ i : Fin s, wedge22Eval (ω i) (u i) x y z w) =
      (∑ i : Fin s, wedge22Eval (ω i) (u i) y x z w) := fun x y z w =>
    Finset.sum_congr rfl fun i _ => (wedge22Eval_swap12 (ω i) (u i) x y z w).symm
  have hswap23 : ∀ x y z w,
      (∑ i : Fin s, wedge22Eval (ω i) (u i) x y z w) =
      (∑ i : Fin s, wedge22Eval (ω i) (u i) x z y w) := fun x y z w =>
    Finset.sum_congr rfl fun i _ => (wedge22Eval_swap23 (ω i) (u i) x y z w).symm
  have hswap34 : ∀ x y z w,
      (∑ i : Fin s, wedge22Eval (ω i) (u i) x y z w) =
      (∑ i : Fin s, wedge22Eval (ω i) (u i) x y w z) := fun x y z w =>
    Finset.sum_congr rfl fun i _ => (wedge22Eval_swap34 (ω i) (u i) x y z w).symm
  have hsorted : ∀ x y z w : Fin N, x ≤ y → y ≤ z → z ≤ w →
      ∑ i : Fin s, wedge22Eval (ω i) (u i) x y z w = 0 := by
    intro x y z w hxy hyz hzw
    rcases eq_or_lt_of_le hxy with rfl | h1
    · exact Finset.sum_eq_zero fun i _ => wedge22Eval_eq_zero_of_not_distinct _ _ _ _ _ _ (Or.inl rfl)
    rcases eq_or_lt_of_le hyz with rfl | h2
    · exact Finset.sum_eq_zero fun i _ =>
        wedge22Eval_eq_zero_of_not_distinct _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    rcases eq_or_lt_of_le hzw with rfl | h3
    · exact Finset.sum_eq_zero fun i _ =>
        wedge22Eval_eq_zero_of_not_distinct _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    exact hord x y z w h1 h2 h3
  -- Sort 4 elements via 5 comparisons (sorting network).
  have hstep1 : ∀ x y z w : Fin N,
      (x ≤ y → ∑ i : Fin s, wedge22Eval (ω i) (u i) x y z w = 0) →
      (y ≤ x → ∑ i : Fin s, wedge22Eval (ω i) (u i) y x z w = 0) →
      ∑ i : Fin s, wedge22Eval (ω i) (u i) x y z w = 0 := fun x y z w h1 h2 => by
    rcases le_total x y with h | h
    · exact h1 h
    · rw [hswap12]; exact h2 h
  have hstep2 : ∀ x y z w : Fin N,
      (z ≤ w → ∑ i : Fin s, wedge22Eval (ω i) (u i) x y z w = 0) →
      (w ≤ z → ∑ i : Fin s, wedge22Eval (ω i) (u i) x y w z = 0) →
      ∑ i : Fin s, wedge22Eval (ω i) (u i) x y z w = 0 := fun x y z w h1 h2 => by
    rcases le_total z w with h | h
    · exact h1 h
    · rw [hswap34]; exact h2 h
  have h3 : ∀ x y z w : Fin N, x ≤ y → z ≤ w →
      ∑ i : Fin s, wedge22Eval (ω i) (u i) x y z w = 0 := by
    intro x y z w hxy hzw
    rcases le_total y z with hyz | hzy
    · exact hsorted x y z w hxy hyz hzw
    · rcases le_total x z with hxz | hzx
      · rcases le_total y w with hyw | hwy
        · rw [hswap23]; exact hsorted x z y w hxz hzy hyw
        · rw [hswap23, hswap34]; exact hsorted x z w y hxz hzw hwy
      · rcases le_total y w with hyw | hwy
        · rw [hswap23, hswap12]; exact hsorted z x y w hzx hxy hyw
        · rcases le_total x w with hxw | hwx
          · rw [hswap23, hswap12, hswap34]; exact hsorted z x w y hzx hxw hwy
          · rw [hswap23, hswap12, hswap34, hswap23]; exact hsorted z w x y hzw hwx hxy
  exact hstep1 a b c d
    (fun hab => hstep2 a b c d (fun hcd => h3 a b c d hab hcd) (fun hdc => h3 a b d c hab hdc))
    (fun hba => hstep2 b a c d (fun hcd => h3 b a c d hba hcd) (fun hdc => h3 b a d c hba hdc))

lemma wedge22EvalBilin_toBilin_expand {N : ℕ} (ω₁ ω₂ : Alt2Form N) (v₁ v₂ v₃ v₄ : Fin N → ZMod 2) :
    wedge22EvalBilin ω₁.toBilin ω₂.toBilin v₁ v₂ v₃ v₄ =
      ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
        v₁ a * v₂ b * v₃ c * v₄ d * wedge22Eval ω₁ ω₂ a b c d := by
  have hterm : ∀ (f₁ f₂ : Alt2Form N) (p₁ p₂ p₃ p₄ : Fin N → ZMod 2),
      f₁.toBilin p₁ p₂ * f₂.toBilin p₃ p₄ =
        ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
          p₁ a * p₂ b * p₃ c * p₄ d * (f₁.mat a b * f₂.mat c d) := by
    intro f₁ f₂ p₁ p₂ p₃ p₄
    simp only [Alt2Form.toBilin_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => by ring
  have h2 : ∀ (f₁ f₂ : Alt2Form N),
      f₁.toBilin v₁ v₃ * f₂.toBilin v₂ v₄ =
        ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
          v₁ a * v₂ b * v₃ c * v₄ d * (f₁.mat a c * f₂.mat b d) := by
    intro f₁ f₂
    rw [hterm f₁ f₂ v₁ v₃ v₂ v₄]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun d _ => by ring
  have h3 : ∀ (f₁ f₂ : Alt2Form N),
      f₁.toBilin v₁ v₄ * f₂.toBilin v₂ v₃ =
        ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
          v₁ a * v₂ b * v₃ c * v₄ d * (f₁.mat a d * f₂.mat b c) := by
    intro f₁ f₂
    rw [hterm f₁ f₂ v₁ v₄ v₂ v₃]
    refine Finset.sum_congr rfl fun a _ => ?_
    calc ∑ d : Fin N, ∑ b : Fin N, ∑ c : Fin N, v₁ a * v₄ d * v₂ b * v₃ c * (f₁.mat a d * f₂.mat b c)
        = ∑ b : Fin N, ∑ d : Fin N, ∑ c : Fin N, v₁ a * v₄ d * v₂ b * v₃ c * (f₁.mat a d * f₂.mat b c) :=
          Finset.sum_comm
      _ = ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, v₁ a * v₂ b * v₃ c * v₄ d * (f₁.mat a d * f₂.mat b c) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  have h4 : ∀ (f₁ f₂ : Alt2Form N),
      f₁.toBilin v₃ v₄ * f₂.toBilin v₁ v₂ =
        ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
          v₁ a * v₂ b * v₃ c * v₄ d * (f₁.mat c d * f₂.mat a b) := by
    intro f₁ f₂
    rw [mul_comm, hterm f₂ f₁ v₁ v₂ v₃ v₄]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  have h5 : ∀ (f₁ f₂ : Alt2Form N),
      f₁.toBilin v₂ v₄ * f₂.toBilin v₁ v₃ =
        ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
          v₁ a * v₂ b * v₃ c * v₄ d * (f₁.mat b d * f₂.mat a c) := by
    intro f₁ f₂
    rw [mul_comm, h2 f₂ f₁]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  have h6 : ∀ (f₁ f₂ : Alt2Form N),
      f₁.toBilin v₂ v₃ * f₂.toBilin v₁ v₄ =
        ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
          v₁ a * v₂ b * v₃ c * v₄ d * (f₁.mat b c * f₂.mat a d) := by
    intro f₁ f₂
    rw [mul_comm, h3 f₂ f₁]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  unfold wedge22EvalBilin wedge22Eval
  rw [hterm ω₁ ω₂ v₁ v₂ v₃ v₄, h2 ω₁ ω₂, h3 ω₁ ω₂, h4 ω₁ ω₂, h5 ω₁ ω₂, h6 ω₁ ω₂]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring

/-- Exact equivalence between coordinate `IsFourFormSyzygy` (on `a < b < c < d`) and
coordinate-free `IsFourFormSyzygyOn` (on all 4-tuples `(v₁, v₂, v₃, v₄)`). -/
theorem isFourFormSyzygy_iff_on {N s : ℕ} (ω u : Fin s → Alt2Form N) :
    IsFourFormSyzygy ω u ↔
      IsFourFormSyzygyOn (fun i => (ω i).toAlt2FormOn) (fun i => (u i).toAlt2FormOn) := by
  constructor
  · intro hsyz v₁ v₂ v₃ v₄
    change ∑ i : Fin s, wedge22EvalBilin (ω i).toBilin (u i).toBilin v₁ v₂ v₃ v₄ = 0
    simp_rw [wedge22EvalBilin_toBilin_expand]
    calc ∑ i : Fin s, ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
            v₁ a * v₂ b * v₃ c * v₄ d * wedge22Eval (ω i) (u i) a b c d
        = ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
            v₁ a * v₂ b * v₃ c * v₄ d * (∑ i : Fin s, wedge22Eval (ω i) (u i) a b c d) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => by rw [Finset.mul_sum]
      _ = 0 := by
          refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
            Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
          rw [wedge22Eval_all_of_ordered hsyz a b c d, mul_zero]
  · intro hon a b c d _ _ _
    have h := hon (Pi.single a 1) (Pi.single b 1) (Pi.single c 1) (Pi.single d 1)
    convert h using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    change wedge22Eval (ω i) (u i) a b c d =
      wedge22EvalBilin (ω i).toBilin (u i).toBilin
        (Pi.single a 1) (Pi.single b 1) (Pi.single c 1) (Pi.single d 1)
    unfold wedge22Eval wedge22EvalBilin
    simp only [Alt2Form.toBilin_single]

lemma isKoszulSyzygy_iff_on {N s : ℕ} (ω u : Fin s → Alt2Form N) :
    IsKoszulSyzygy ω u ↔
      IsKoszulSyzygyOn (fun i => (ω i).toAlt2FormOn) (fun i => (u i).toAlt2FormOn) := by
  constructor
  · rintro ⟨α, hsymm, hu⟩
    refine ⟨α, hsymm, fun i => LinearMap.ext fun x => LinearMap.ext fun y => ?_⟩
    change (u i).toBilin x y = (∑ j : Fin s, α i j • (ω j).toBilin) x y
    rw [sum_toBilin_eq_mat_sum ω (fun j => α i j)]
    simp only [Alt2Form.toBilin_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hu i a b]
  · rintro ⟨α, hsymm, hu⟩
    refine ⟨α, hsymm, fun i a b => ?_⟩
    have h := LinearMap.congr_fun (LinearMap.congr_fun (hu i) (Pi.single a 1)) (Pi.single b 1)
    change (u i).toBilin (Pi.single a 1) (Pi.single b 1) =
      (∑ j : Fin s, α i j • (ω j).toBilin) (Pi.single a 1) (Pi.single b 1) at h
    rw [Alt2Form.toBilin_single] at h
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Alt2Form.toBilin_single] at h
    exact h

/-! ### 1.3 Exact Algebraic Bridge (`quad_mul_deg4_part_eq_wedge`) -/

/-- For any quadratic `q : E → 𝔽₂` (`IsDegLe 2 q`), the second discrete derivative
`f2Deriv a (f2Deriv b q) x` is independent of `x` and equals `polarForm q a b`. -/
lemma f2Deriv_two_eq_polarForm_of_isDegLe2 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {q : E → ZMod 2} (hq : IsDegLe 2 q) (a b x : E) :
    f2Deriv a (f2Deriv b q) x = polarForm q a b := by
  have h3 := hq ![x, a, b] 0
  change f2Deriv x (f2Deriv a (f2Deriv b q)) 0 = 0 at h3
  simp only [f2Deriv, zero_add] at h3
  have h1 : f2Deriv a (f2Deriv b q) x = q (x + a + b) + q (x + a) + q (x + b) + q x :=
    f2Deriv_two_eq a b q x
  have h2 : f2Deriv a (f2Deriv b q) 0 = polarForm q a b := by
    rw [f2Deriv_two_eq, zero_add, zero_add]; rfl
  have h3' : f2Deriv a (f2Deriv b q) x + f2Deriv a (f2Deriv b q) 0 = 0 := by
    rw [h1, f2Deriv_two_eq, zero_add, zero_add]
    calc q (x + a + b) + q (x + a) + q (x + b) + q x + (q (a + b) + q a + q b + q 0)
        = q (x + a + b) + q (x + a) + (q (x + b) + q x) + (q (a + b) + q a + (q b + q 0)) := by ring
      _ = 0 := by simpa [add_assoc] using h3
  calc f2Deriv a (f2Deriv b q) x
      = (f2Deriv a (f2Deriv b q) x + f2Deriv a (f2Deriv b q) 0) + f2Deriv a (f2Deriv b q) 0 := by
        rw [add_assoc, zmod2_add_self, add_zero]
    _ = polarForm q a b := by rw [h3', zero_add, h2]

lemma f2Deriv_mul_symm {E : Type*} [AddCommGroup E] (a : E) (f g : E → ZMod 2) (x : E) :
    f2Deriv a (fun z => f z * g z) x =
      f2Deriv a f x * g x + f x * f2Deriv a g x + f2Deriv a f x * f2Deriv a g x := by
  rw [f2Deriv_mul]
  have hg : g (x + a) = g x + f2Deriv a g x := by
    unfold f2Deriv
    calc g (x + a) = g (x + a) + (g x + g x) := by rw [zmod2_add_self, add_zero]
      _ = g x + (g (x + a) + g x) := by ring
  rw [hg]; ring

lemma f2Deriv_const_mul {E : Type*} [AddCommGroup E] (a : E) (c : ZMod 2) (f : E → ZMod 2) :
    f2Deriv a (fun x => c * f x) = fun x => c * f2Deriv a f x :=
  f2Deriv_smul a c f

lemma f2DerivIter_const_mul {E : Type*} [AddCommGroup E] :
    ∀ {k : ℕ} (dirs : Fin k → E) (c : ZMod 2) (f : E → ZMod 2),
      f2DerivIter dirs (fun x => c * f x) = fun x => c * f2DerivIter dirs f x :=
  fun dirs c f => f2DerivIter_smul dirs c f

lemma f2Deriv_three_mul_deg1_deg2 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {f g : E → ZMod 2} (hf : IsDegLe 1 f) (hg : IsDegLe 2 g) (a b c x : E) :
    f2Deriv a (f2Deriv b (f2Deriv c (fun z => f z * g z))) x =
      f2Deriv a f x * polarForm g b c +
      f2Deriv b f x * polarForm g a c +
      f2Deriv c f x * polarForm g a b := by
  have hstep : ∀ u (p q : E → ZMod 2),
      f2Deriv u (fun z => p z * q z) =
        (fun z => f2Deriv u p z * q z) + (fun z => p z * f2Deriv u q z) +
        (fun z => f2Deriv u p z * f2Deriv u q z) := fun u p q =>
    funext fun z => f2Deriv_mul_symm u p q z
  have hkill2 : ∀ (p : E → ZMod 2), IsDegLe 1 p → f2Deriv a (f2Deriv b p) x = 0 := fun p hp =>
    hp ![a, b] x
  have hkill1 : ∀ (p : E → ZMod 2), IsDegLe 0 p → f2Deriv a p x = 0 := fun p hp =>
    hp ![a] x
  have hconst_deriv1 : ∀ u (p : E → ZMod 2), IsDegLe 1 p → ∀ z, f2Deriv u p z = f2Deriv u p x := by
    intro u p hp z
    have h0 := hp ![z + x, u] x
    change f2Deriv (z + x) (f2Deriv u p) x = 0 at h0
    simp only [f2Deriv] at h0
    have hzx : x + (z + x) = z := by
      have hxx : x + x = 0 := by
        have h := add_smul (1 : ZMod 2) (1 : ZMod 2) x
        have h11 : (1 : ZMod 2) + 1 = 0 := rfl
        rw [h11, zero_smul, one_smul] at h; exact h.symm
      calc x + (z + x) = z + (x + x) := by abel
        _ = z := by rw [hxx, add_zero]
    rw [hzx] at h0
    calc f2Deriv u p z
        = (f2Deriv u p z + f2Deriv u p x) + f2Deriv u p x := by rw [add_assoc, zmod2_add_self, add_zero]
      _ = f2Deriv u p x := by
        have h0' : f2Deriv u p z + f2Deriv u p x = 0 := by simpa [f2Deriv] using h0
        rw [h0', zero_add]
  -- Expand `f2Deriv c (f * g)` and kill the `deg ≤ 1` cross-term under `f2Deriv a (f2Deriv b _)`.
  rw [hstep c f g, f2Deriv_add, f2Deriv_add, f2Deriv_add, f2Deriv_add, Pi.add_apply, Pi.add_apply]
  have hcross_c : f2Deriv a (f2Deriv b (fun z => f2Deriv c f z * f2Deriv c g z)) x = 0 :=
    hkill2 _ (by simpa using isDegLe_mul (isDegLe_deriv hf c) (isDegLe_deriv hg c))
  rw [hcross_c, add_zero]
  -- First term: `f2Deriv c f` is constant!
  have hfc_const : (fun z => f2Deriv c f z * g z) = fun z => f2Deriv c f x * g z :=
    funext fun z => by rw [hconst_deriv1 c f hf z]
  have hterm1 : f2Deriv a (f2Deriv b (fun z => f2Deriv c f z * g z)) x =
      f2Deriv c f x * polarForm g a b := by
    rw [hfc_const, f2Deriv_smul, f2Deriv_smul]; dsimp only
    rw [f2Deriv_two_eq_polarForm_of_isDegLe2 hg]
  rw [hterm1]
  -- Second term: `f * f2Deriv c g`, expand `f2Deriv b`!
  rw [hstep b f (f2Deriv c g), f2Deriv_add, f2Deriv_add, Pi.add_apply, Pi.add_apply]
  have hcross_b : f2Deriv a (fun z => f2Deriv b f z * f2Deriv b (f2Deriv c g) z) x = 0 :=
    hkill1 _ (by simpa using isDegLe_mul (isDegLe_deriv hf b) (isDegLe_deriv (isDegLe_deriv hg c) b))
  rw [hcross_b, add_zero]
  have hfb_const : (fun z => f2Deriv b f z * f2Deriv c g z) = fun z => f2Deriv b f x * f2Deriv c g z :=
    funext fun z => by rw [hconst_deriv1 b f hf z]
  have hterm2 : f2Deriv a (fun z => f2Deriv b f z * f2Deriv c g z) x =
      f2Deriv b f x * polarForm g a c := by
    rw [hfb_const, f2Deriv_smul]; dsimp only
    rw [f2Deriv_two_eq_polarForm_of_isDegLe2 hg]
  rw [hterm2]
  -- Third term: `f2Deriv b (f2Deriv c g)` is constant `polarForm g b c`!
  have hgbc_const : (fun z => f z * f2Deriv b (f2Deriv c g) z) =
      fun z => polarForm g b c * f z :=
    funext fun z => by rw [f2Deriv_two_eq_polarForm_of_isDegLe2 hg b c z, mul_comm]
  rw [hgbc_const, f2Deriv_smul]
  ring

/-- **`[EXACT ALGEBRAIC BRIDGE — SINGLE PRODUCT]`:**
For ANY two quadratic functions `q₁, q₂ : E → 𝔽₂` (`IsDegLe 2`) with alternating bilinear polar
forms `B₁, B₂`, the 4th discrete Boolean derivative of `q₁ · q₂` in directions `(v₁, v₂, v₃, v₄)`
equals the exterior 4-form wedge product `wedge22EvalBilin B₁ B₂ v₁ v₂ v₃ v₄` identically! -/
theorem quad_mul_deg4_part_eq_wedge {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {q₁ q₂ : E → ZMod 2} (hq₁ : IsDegLe 2 q₁) (hq₂ : IsDegLe 2 q₂)
    {B₁ B₂ : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2}
    (hB₁ : ∀ x y, B₁ x y = polarForm q₁ x y) (hB₂ : ∀ x y, B₂ x y = polarForm q₂ x y)
    (v₁ v₂ v₃ v₄ x : E) :
    f2DerivIter ![v₁, v₂, v₃, v₄] (fun z => q₁ z * q₂ z) x =
      wedge22EvalBilin B₁ B₂ v₁ v₂ v₃ v₄ := by
  change f2Deriv v₁ (f2Deriv v₂ (f2Deriv v₃ (f2Deriv v₄ (fun z => q₁ z * q₂ z)))) x = _
  have hstep : f2Deriv v₄ (fun z => q₁ z * q₂ z) =
      (fun z => f2Deriv v₄ q₁ z * q₂ z) + (fun z => q₁ z * f2Deriv v₄ q₂ z) +
      (fun z => f2Deriv v₄ q₁ z * f2Deriv v₄ q₂ z) :=
    funext fun z => f2Deriv_mul_symm v₄ q₁ q₂ z
  rw [hstep]
  simp only [f2Deriv_add, Pi.add_apply]
  have hcross : f2Deriv v₁ (f2Deriv v₂ (f2Deriv v₃ (fun z => f2Deriv v₄ q₁ z * f2Deriv v₄ q₂ z))) x = 0 :=
    (isDegLe_mul (isDegLe_deriv hq₁ v₄) (isDegLe_deriv hq₂ v₄)) ![v₁, v₂, v₃] x
  rw [hcross, add_zero]
  have hA := f2Deriv_three_mul_deg1_deg2 (isDegLe_deriv hq₁ v₄) hq₂ v₁ v₂ v₃ x
  have hB_comm : (fun z => q₁ z * f2Deriv v₄ q₂ z) = fun z => f2Deriv v₄ q₂ z * q₁ z :=
    funext fun z => mul_comm _ _
  rw [hB_comm]
  have hB := f2Deriv_three_mul_deg1_deg2 (isDegLe_deriv hq₂ v₄) hq₁ v₁ v₂ v₃ x
  rw [hA, hB]
  have h14 : f2Deriv v₁ (f2Deriv v₄ q₁) x = B₁ v₁ v₄ := by
    rw [f2Deriv_two_eq_polarForm_of_isDegLe2 hq₁, hB₁]
  have h24 : f2Deriv v₂ (f2Deriv v₄ q₁) x = B₁ v₂ v₄ := by
    rw [f2Deriv_two_eq_polarForm_of_isDegLe2 hq₁, hB₁]
  have h34 : f2Deriv v₃ (f2Deriv v₄ q₁) x = B₁ v₃ v₄ := by
    rw [f2Deriv_two_eq_polarForm_of_isDegLe2 hq₁, hB₁]
  have g14 : f2Deriv v₁ (f2Deriv v₄ q₂) x = B₂ v₁ v₄ := by
    rw [f2Deriv_two_eq_polarForm_of_isDegLe2 hq₂, hB₂]
  have g24 : f2Deriv v₂ (f2Deriv v₄ q₂) x = B₂ v₂ v₄ := by
    rw [f2Deriv_two_eq_polarForm_of_isDegLe2 hq₂, hB₂]
  have g34 : f2Deriv v₃ (f2Deriv v₄ q₂) x = B₂ v₃ v₄ := by
    rw [f2Deriv_two_eq_polarForm_of_isDegLe2 hq₂, hB₂]
  rw [h14, h24, h34, g14, g24, g34, ← hB₁ v₁ v₂, ← hB₁ v₁ v₃, ← hB₁ v₂ v₃,
    ← hB₂ v₁ v₂, ← hB₂ v₁ v₃, ← hB₂ v₂ v₃]
  unfold wedge22EvalBilin; ring

/-- **`[EXACT ALGEBRAIC BRIDGE — SINGLE PRODUCT EQUIVALENCE]`:**
`q₁ · q₂` lies in `RM(3)` (`IsDegLe 3`) if and only if `ω₁ ∧ ω₂ = 0` in `Λ⁴(E)`! -/
theorem quad_mul_isDegLe3_iff_wedge_zero {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {q₁ q₂ : E → ZMod 2} (hq₁ : IsDegLe 2 q₁) (hq₂ : IsDegLe 2 q₂)
    {B₁ B₂ : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2}
    (hB₁ : ∀ x y, B₁ x y = polarForm q₁ x y) (hB₂ : ∀ x y, B₂ x y = polarForm q₂ x y) :
    IsDegLe 3 (fun z => q₁ z * q₂ z) ↔
      ∀ v₁ v₂ v₃ v₄ : E, wedge22EvalBilin B₁ B₂ v₁ v₂ v₃ v₄ = 0 := by
  constructor
  · intro h3 v₁ v₂ v₃ v₄
    rw [← quad_mul_deg4_part_eq_wedge hq₁ hq₂ hB₁ hB₂ v₁ v₂ v₃ v₄ 0]
    exact h3 ![v₁, v₂, v₃, v₄] 0
  · intro hw dirs x
    have hdirs : dirs = ![dirs 0, dirs 1, dirs 2, dirs 3] := by
      funext i; fin_cases i <;> rfl
    rw [hdirs, quad_mul_deg4_part_eq_wedge hq₁ hq₂ hB₁ hB₂]
    exact hw _ _ _ _

lemma f2DerivIter_sum {E ι : Type*} [AddCommGroup E] (s : Finset ι) :
    ∀ {k : ℕ} (dirs : Fin k → E) (F : ι → E → ZMod 2) (x : E),
      f2DerivIter dirs (fun z => ∑ i ∈ s, F i z) x = ∑ i ∈ s, f2DerivIter dirs (F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro k
      induction k with
      | zero => intro _ _ _; rfl
      | succ k ih =>
          intro dirs F x
          simp only [Finset.sum_empty, f2DerivIter, f2Deriv]
          have h0 : ∀ y, f2DerivIter (fun i : Fin k => dirs i.succ) (fun _ => (0 : ZMod 2)) y = 0 := fun y => by
            simpa [Finset.sum_empty] using ih (fun i => dirs i.succ) F y
          rw [h0, h0, add_zero]
  | @insert a t ha ih =>
      intro k dirs F x
      have hfn : (fun z => ∑ i ∈ insert a t, F i z) = F a + (fun z => ∑ i ∈ t, F i z) :=
        funext fun z => Finset.sum_insert ha
      rw [hfn, f2DerivIter_add, Pi.add_apply, ih, Finset.sum_insert ha]

/-- **`[EXACT ALGEBRAIC BRIDGE — GENERAL s-SUM SYZYGY EQUIVALENCE]`:**
A sum `∑_{i=1}^s q_i · r_i` of products of quadratics lies in `RM(3)` (`IsDegLe 3`)
if and only if `∑_{i=1}^s ω_i ∧ u_i = 0` in `Λ⁴(E)`! -/
theorem sum_quad_mul_isDegLe3_iff_syzygy {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {s : ℕ} {q r : Fin s → E → ZMod 2}
    (hq : ∀ i, IsDegLe 2 (q i)) (hr : ∀ i, IsDegLe 2 (r i))
    {Bq Br : Fin s → E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2}
    (hBq : ∀ i x y, Bq i x y = polarForm (q i) x y)
    (hBr : ∀ i x y, Br i x y = polarForm (r i) x y) :
    IsDegLe 3 (fun z => ∑ i : Fin s, q i z * r i z) ↔
      ∀ v₁ v₂ v₃ v₄ : E, ∑ i : Fin s, wedge22EvalBilin (Bq i) (Br i) v₁ v₂ v₃ v₄ = 0 := by
  constructor
  · intro h3 v₁ v₂ v₃ v₄
    have h0 := h3 ![v₁, v₂, v₃, v₄] 0
    rw [f2DerivIter_sum] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (quad_mul_deg4_part_eq_wedge (hq i) (hr i) (hBq i) (hBr i) v₁ v₂ v₃ v₄ 0).symm
  · intro hw dirs x
    have hdirs : dirs = ![dirs 0, dirs 1, dirs 2, dirs 3] := by
      funext i; fin_cases i <;> rfl
    rw [hdirs, f2DerivIter_sum]
    calc ∑ i : Fin s, f2DerivIter ![dirs 0, dirs 1, dirs 2, dirs 3] (fun z => q i z * r i z) x
        = ∑ i : Fin s, wedge22EvalBilin (Bq i) (Br i) (dirs 0) (dirs 1) (dirs 2) (dirs 3) :=
          Finset.sum_congr rfl fun i _ =>
            quad_mul_deg4_part_eq_wedge (hq i) (hr i) (hBq i) (hBr i) _ _ _ _ x
      _ = 0 := hw _ _ _ _

/-! ### 1.4 Core Linear-Algebraic Engine (Rank-Restriction & Kernel-Inclusion Duality) -/

/-- Generic rank inequality for linear composition over any field `K`:
`rank(f) ≤ rank(g ∘ f) + dim(ker g)`. -/
lemma finrank_range_le_comp_add_ker {K A B C : Type*} [Field K]
    [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [AddCommGroup B] [Module K B] [FiniteDimensional K B]
    [AddCommGroup C] [Module K C]
    (f : A →ₗ[K] B) (g : B →ₗ[K] C) :
    finrank K (LinearMap.range f) ≤
      finrank K (LinearMap.range (g.comp f)) + finrank K (LinearMap.ker g) := by
  let gR : LinearMap.range f →ₗ[K] C := g.comp (LinearMap.range f).subtype
  have hrg : LinearMap.range gR = LinearMap.range (g.comp f) := by
    ext z; simp [gR, LinearMap.mem_range]
  have hker : finrank K (LinearMap.ker gR) ≤ finrank K (LinearMap.ker g) := by
    have hle : (LinearMap.ker gR).map (LinearMap.range f).subtype ≤ LinearMap.ker g := by
      rintro _ ⟨x, hx, rfl⟩; exact hx
    rw [← Submodule.finrank_map_subtype_eq (LinearMap.range f) (LinearMap.ker gR)]
    exact Submodule.finrank_mono hle
  have hrn := LinearMap.finrank_range_add_finrank_ker gR
  rw [hrg] at hrn
  omega

/-- Restricting ANY bilinear form `B : E →ₗ E →ₗ 𝔽₂` to a subspace `H ≤ E` drops its rank
by at most `2 * codim(H)`: `rank(B) ≤ rank(B|_H) + 2 * (dim E - dim H)`. -/
lemma finrank_range_restrict_ge {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E]
    (B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) (H : Submodule (ZMod 2) E) :
    finrank (ZMod 2) (LinearMap.range B) ≤
      finrank (ZMod 2) (LinearMap.range (restrictBilin B H)) +
        2 * (finrank (ZMod 2) E - finrank (ZMod 2) H) := by
  let B₁ : H →ₗ[ZMod 2] (E →ₗ[ZMod 2] ZMod 2) := B.comp H.subtype
  have hker₁ : finrank (ZMod 2) (LinearMap.ker B₁) ≤ finrank (ZMod 2) (LinearMap.ker B) := by
    have hle : (LinearMap.ker B₁).map H.subtype ≤ LinearMap.ker B := by
      rintro _ ⟨x, hx, rfl⟩; exact hx
    rw [← Submodule.finrank_map_subtype_eq H (LinearMap.ker B₁)]
    exact Submodule.finrank_mono hle
  have hrnB := LinearMap.finrank_range_add_finrank_ker B
  have hrnB₁ := LinearMap.finrank_range_add_finrank_ker B₁
  have hH_le : finrank (ZMod 2) H ≤ finrank (ZMod 2) E := Submodule.finrank_le H
  let res : (E →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] (H →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun φ => φ.comp H.subtype
      map_add' := fun _ _ => LinearMap.ext fun _ => rfl
      map_smul' := fun _ _ => LinearMap.ext fun _ => rfl }
  have hres_surj : Function.Surjective res := by
    intro ψ
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl H
    refine ⟨ψ.comp (Submodule.projectionOnto H C hC), LinearMap.ext fun x => ?_⟩
    change ψ (Submodule.projectionOnto H C hC x.1) = ψ x
    rw [Submodule.projectionOnto_apply_left hC x]
  have hker_res : finrank (ZMod 2) (LinearMap.ker res) = finrank (ZMod 2) E - finrank (ZMod 2) H := by
    have hrn := LinearMap.finrank_range_add_finrank_ker res
    rw [LinearMap.range_eq_top.mpr hres_surj, finrank_top,
      Subspace.dual_finrank_eq, Subspace.dual_finrank_eq] at hrn
    omega
  have hcomp : restrictBilin B H = res.comp B₁ := LinearMap.ext fun _ => LinearMap.ext fun _ => rfl
  have hstep2 := finrank_range_le_comp_add_ker B₁ res
  rw [← hcomp] at hstep2
  omega

/-- If a bilinear form `B : E →ₗ E →ₗ 𝔽₂` vanishes identically on `K × K`, then
`rank(B) ≤ 2 * (dim E - dim K)`. -/
lemma finrank_range_le_two_mul_codim_of_vanish {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E]
    (B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) (K : Submodule (ZMod 2) E)
    (hvan : ∀ x ∈ K, ∀ y ∈ K, B x y = 0) :
    finrank (ZMod 2) (LinearMap.range B) ≤ 2 * (finrank (ZMod 2) E - finrank (ZMod 2) K) := by
  have h0 : restrictBilin B K = 0 := LinearMap.ext fun x => LinearMap.ext fun y => hvan x.1 x.2 y.1 y.2
  have h := finrank_range_restrict_ge B K
  rw [h0, LinearMap.range_zero, finrank_bot, zero_add] at h
  exact h

/-- Codimension of an intersection of `s` linear functional kernels is at most `s`. -/
lemma codim_iInf_ker_le {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {s : ℕ} (g : Fin s → (E →ₗ[ZMod 2] ZMod 2)) :
    finrank (ZMod 2) E - finrank (ZMod 2) (↥(⨅ j : Fin s, LinearMap.ker (g j))) ≤ s := by
  let Φ : E →ₗ[ZMod 2] (Fin s → ZMod 2) :=
    { toFun := fun x j => g j x
      map_add' := fun x y => by funext j; exact map_add (g j) x y
      map_smul' := fun c x => by funext j; exact map_smul (g j) c x }
  have hker : LinearMap.ker Φ = ⨅ j : Fin s, LinearMap.ker (g j) := by
    ext x; simp only [LinearMap.mem_ker, Submodule.mem_iInf]
    exact ⟨fun h j => congrFun h j, fun h => funext h⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  rw [hker] at hrn
  have hrg : finrank (ZMod 2) (LinearMap.range Φ) ≤ s := by
    have hle := Submodule.finrank_le (LinearMap.range Φ)
    rwa [Module.finrank_fin_fun] at hle
  omega

/-- Finite-dimensional kernel-inclusion duality: if `⋂_j ker(g j) ≤ ker f`, then `f` lies in
`span {g j}`. -/
lemma exists_linComb_of_iInf_ker_le_ker {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {s : ℕ} (f : E →ₗ[ZMod 2] ZMod 2) (g : Fin s → (E →ₗ[ZMod 2] ZMod 2))
    (hle : (⨅ j : Fin s, LinearMap.ker (g j)) ≤ LinearMap.ker f) :
    ∃ a : Fin s → ZMod 2, f = ∑ j : Fin s, a j • g j := by
  let Φ : E →ₗ[ZMod 2] (Fin s → ZMod 2) :=
    { toFun := fun x j => g j x
      map_add' := fun x y => by funext j; exact map_add (g j) x y
      map_smul' := fun c x => by funext j; exact map_smul (g j) c x }
  have hker : LinearMap.ker Φ ≤ LinearMap.ker f := by
    intro x hx
    apply hle
    rw [Submodule.mem_iInf]
    exact fun j => congrFun hx j
  -- Factor `f` through `range Φ` and extend via a direct complement in `Fin s → ZMod 2`.
  have hex_bar : ∀ y : LinearMap.range Φ, ∃ z : ZMod 2, ∀ x : E, Φ x = y.1 → f x = z := by
    rintro ⟨_, x₀, rfl⟩
    refine ⟨f x₀, fun x hx => ?_⟩
    have hsub : x - x₀ ∈ LinearMap.ker Φ := by
      rw [LinearMap.mem_ker, map_sub, hx, sub_self]
    have hf0 : f (x - x₀) = 0 := hker hsub
    rw [map_sub, sub_eq_zero] at hf0
    exact hf0
  let fbar : LinearMap.range Φ →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun y => Classical.choose (hex_bar y)
      map_add' := fun y₁ y₂ => by
        obtain ⟨x₁, hx₁⟩ := y₁.2
        obtain ⟨x₂, hx₂⟩ := y₂.2
        have h1 := Classical.choose_spec (hex_bar y₁) x₁ hx₁
        have h2 := Classical.choose_spec (hex_bar y₂) x₂ hx₂
        have h12 := Classical.choose_spec (hex_bar (y₁ + y₂)) (x₁ + x₂) (by rw [map_add, hx₁, hx₂]; rfl)
        rw [← h12, map_add, h1, h2]
      map_smul' := fun c y => by
        obtain ⟨x, hx⟩ := y.2
        have h1 := Classical.choose_spec (hex_bar y) x hx
        have h2 := Classical.choose_spec (hex_bar (c • y)) (c • x) (by rw [map_smul, hx]; rfl)
        rw [← h2, map_smul, h1]; rfl }
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range Φ)
  let ftilde : (Fin s → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    fbar.comp (Submodule.projectionOnto (LinearMap.range Φ) C hC)
  refine ⟨fun j => ftilde (Pi.single j 1), LinearMap.ext fun x => ?_⟩
  have hfx : f x = ftilde (Φ x) := by
    have hproj : Submodule.projectionOnto (LinearMap.range Φ) C hC (Φ x) = ⟨Φ x, ⟨x, rfl⟩⟩ :=
      Submodule.projectionOnto_apply_left hC ⟨Φ x, ⟨x, rfl⟩⟩
    change f x = fbar (Submodule.projectionOnto (LinearMap.range Φ) C hC (Φ x))
    rw [hproj]
    exact Classical.choose_spec (hex_bar ⟨Φ x, ⟨x, rfl⟩⟩) x rfl
  rw [hfx]
  have hΦx : Φ x = ∑ j : Fin s, (g j x) • Pi.single j (1 : ZMod 2) := by
    funext k
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp [Φ]
    · intro j _ hjk; simp [Pi.single_eq_of_ne (Ne.symm hjk)]
    · intro h; exact absurd (Finset.mem_univ k) h
  conv_lhs => rw [hΦx]
  rw [map_sum]
  simp only [LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- Dual surjectivity: linearly independent functionals `β : Fin r → H*` possess dual vectors
`w ∈ H` with `β k w = 1` and `β j w = 0` for all `j ≠ k`. -/
lemma exists_dual_vector_of_linearIndependent {H : Type*} [AddCommGroup H] [Module (ZMod 2) H]
    {r : ℕ} (β : Fin r → (H →ₗ[ZMod 2] ZMod 2)) (hli : LinearIndependent (ZMod 2) β)
    (k : Fin r) :
    ∃ w : H, β k w = 1 ∧ ∀ j : Fin r, j ≠ k → β j w = 0 := by
  let Φ : H →ₗ[ZMod 2] (Fin r → ZMod 2) :=
    { toFun := fun x j => β j x
      map_add' := fun x y => by funext j; exact map_add (β j) x y
      map_smul' := fun c x => by funext j; exact map_smul (β j) c x }
  have hsurj : Function.Surjective Φ := by
    by_contra hns
    have hrg_ne : LinearMap.range Φ ≠ ⊤ := fun htop => hns (LinearMap.range_eq_top.mp htop)
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range Φ)
    have hC_ne : C ≠ ⊥ := by
      intro hbot
      apply hrg_ne
      have hsup := hC.sup_eq_top
      rwa [hbot, sup_bot_eq] at hsup
    obtain ⟨v₀, hv₀C, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC_ne
    let v₀C : C := ⟨v₀, hv₀C⟩
    obtain ⟨D, hD⟩ := Submodule.exists_isCompl (Submodule.span (ZMod 2) ({v₀C} : Set C))
    have hex_ψ : ∃ ψ : (Fin r → ZMod 2) →ₗ[ZMod 2] ZMod 2,
        ψ v₀ = 1 ∧ ∀ y ∈ LinearMap.range Φ, ψ y = 0 := by
      let L₀ : Submodule (ZMod 2) (Fin r → ZMod 2) := LinearMap.range Φ
      let pC : (Fin r → ZMod 2) →ₗ[ZMod 2] C := Submodule.projectionOnto C L₀ hC.symm
      let pSpan : C →ₗ[ZMod 2] Submodule.span (ZMod 2) ({v₀C} : Set C) :=
        Submodule.projectionOnto _ D hD
      let coord : Submodule.span (ZMod 2) ({v₀C} : Set C) →ₗ[ZMod 2] ZMod 2 :=
        { toFun := fun z => if z.1 = 0 then 0 else 1
          map_add' := fun z₁ z₂ => by
            have hz : ∀ z : Submodule.span (ZMod 2) ({v₀C} : Set C),
                z.1 = 0 ∨ z.1 = v₀C := fun z => by
              rcases Submodule.mem_span_singleton.mp z.2 with ⟨c, hc⟩
              rcases zmod2_eq_zero_or_one c with rfl | rfl
              · left; simpa using hc.symm
              · right; simpa using hc.symm
            have hne0 : v₀C ≠ 0 := fun h => hv₀_ne (congrArg Subtype.val h)
            rcases hz z₁ with h1 | h1 <;> rcases hz z₂ with h2 | h2
            · simp [h1, h2]
            · simp [h1, h2, hne0]
            · simp [h1, h2, hne0]
            · have hsum : (z₁ + z₂).1 = 0 := by
                change z₁.1 + z₂.1 = 0; rw [h1, h2]
                have h := add_smul (1 : ZMod 2) (1 : ZMod 2) v₀C
                have h11 : (1 : ZMod 2) + 1 = 0 := rfl
                rw [h11, zero_smul, one_smul] at h; exact h.symm
              simp [h1, h2, hne0, hsum, zmod2_add_self]
          map_smul' := fun c z => by
            rcases zmod2_eq_zero_or_one c with rfl | rfl
            · simp
            · simp }
      refine ⟨coord.comp (pSpan.comp pC), ?_, fun y hy => ?_⟩
      · have hp1 : pC v₀ = v₀C := Submodule.projectionOnto_apply_left hC.symm v₀C
        have hmemS : v₀C ∈ Submodule.span (ZMod 2) ({v₀C} : Set C) :=
          Submodule.subset_span (Set.mem_singleton _)
        have hp2 : pSpan v₀C = ⟨v₀C, hmemS⟩ :=
          Submodule.projectionOnto_apply_left hD ⟨v₀C, hmemS⟩
        change coord (pSpan (pC v₀)) = 1
        rw [hp1, hp2]
        have hne0 : v₀C ≠ 0 := fun h => hv₀_ne (congrArg Subtype.val h)
        simp [coord, hne0]
      · have hp1 : pC y = 0 := Submodule.projectionOnto_apply_right hC.symm ⟨y, hy⟩
        change coord (pSpan (pC y)) = 0
        rw [hp1, map_zero, map_zero]
    obtain ⟨ψ, hψ1, hψ0⟩ := hex_ψ
    let c : Fin r → ZMod 2 := fun j => ψ (Pi.single j 1)
    have hc_ne : c ≠ 0 := by
      intro hc0
      have hψ_zero : ψ = 0 := by
        refine LinearMap.ext fun y => ?_
        have hy : y = ∑ j : Fin r, y j • (Pi.single j (1 : ZMod 2) : Fin r → ZMod 2) := by
          funext m; rw [Finset.sum_apply, Finset.sum_eq_single m]
          · simp
          · intro j _ hjm; simp [Pi.single_eq_of_ne (Ne.symm hjm)]
          · intro h; exact absurd (Finset.mem_univ m) h
        conv_lhs => rw [hy]
        rw [map_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [map_smul, show ψ (Pi.single j 1) = 0 from congrFun hc0 j, smul_zero]
      rw [hψ_zero] at hψ1
      simp at hψ1
    have hlin : ∑ j : Fin r, c j • β j = 0 := by
      refine LinearMap.ext fun x => ?_
      have h0 : ψ (Φ x) = 0 := hψ0 (Φ x) ⟨x, rfl⟩
      have hΦx : Φ x = ∑ j : Fin r, (β j x) • (Pi.single j (1 : ZMod 2) : Fin r → ZMod 2) := by
        funext m; rw [Finset.sum_apply, Finset.sum_eq_single m]
        · simp [Φ]
        · intro j _ hjm; simp [Pi.single_eq_of_ne (Ne.symm hjm)]
        · intro h; exact absurd (Finset.mem_univ m) h
      rw [hΦx, map_sum] at h0
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
      rw [← h0]
      refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]
    have hzero := (Fintype.linearIndependent_iff.mp hli) c hlin
    exact hc_ne (funext hzero)
  obtain ⟨w, hw⟩ := hsurj (Pi.single k 1)
  refine ⟨w, ?_, fun j hjk => ?_⟩
  · have h := congrFun hw k; simpa [Φ] using h
  · have h := congrFun hw j; simpa [Φ, Pi.single_eq_of_ne hjk] using h

end ExteriorAlgebra

/-! ## Section 2: Flagship General-`s` Exterior 4-Form Koszul Rigidity (`4s + 2`) & Sharp Galois Family `𝔽_{2^s}^4` -/

section KoszulRigidityAndGalois

/-! ### 2.1 Generic Linear-Algebra Helpers & Three Core Rigidity Lemmas (L1, L2, L3) -/

/-- Generic preimage dimension bound over any field `K`:
`dim(f⁻¹(U)) ≤ dim(ker f) + dim(U)`. -/
lemma finrank_comap_le_ker_add {K A B : Type*} [Field K]
    [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [AddCommGroup B] [Module K B] [FiniteDimensional K B]
    (f : A →ₗ[K] B) (U : Submodule K B) :
    finrank K (U.comap f) ≤ finrank K (LinearMap.ker f) + finrank K U := by
  let fU : U.comap f →ₗ[K] U :=
    { toFun := fun x => ⟨f x.1, x.2⟩
      map_add' := fun _ _ => Subtype.ext (map_add f _ _)
      map_smul' := fun c _ => Subtype.ext (map_smul f c _) }
  have hrn := LinearMap.finrank_range_add_finrank_ker fU
  have hrg : finrank K (LinearMap.range fU) ≤ finrank K U := Submodule.finrank_le _
  have hker : finrank K (LinearMap.ker fU) ≤ finrank K (LinearMap.ker f) := by
    have hle : (LinearMap.ker fU).map (U.comap f).subtype ≤ LinearMap.ker f := by
      rintro _ ⟨x, hx, rfl⟩
      exact congrArg Subtype.val hx
    rw [← Submodule.finrank_map_subtype_eq (U.comap f) (LinearMap.ker fU)]
    exact Submodule.finrank_mono hle
  omega

/-- Generic finite-spanning basis extraction over ANY field `K`:
any nonzero tuple `α : Fin s → M` spans an `r`-dimensional subspace (`1 ≤ r ≤ s`) with a basis
`β : Fin r → M` such that `α i = ∑ j, M i j • β j` and column `0` of `M` is nonzero. -/
lemma exists_basis_of_nonzero_tuple {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    {s : ℕ} (α : Fin s → M) (hne : ∃ i : Fin s, α i ≠ 0) :
    ∃ (r : ℕ) (hr1 : 1 ≤ r) (_ : r ≤ s) (β : Fin r → M) (Mat : Fin s → Fin r → K),
      LinearIndependent K β ∧
      (∀ i : Fin s, α i = ∑ j : Fin r, Mat i j • β j) ∧
      (∃ i : Fin s, Mat i ⟨0, by omega⟩ ≠ 0) := by
  classical
  obtain ⟨i₀, hi₀⟩ := hne
  let W : Submodule K M := Submodule.span K (Set.range α)
  let ψ : (Fin s → K) →ₗ[K] M :=
    { toFun := fun c => ∑ i : Fin s, c i • α i
      map_add' := fun _ _ => by simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun k _ => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  have hrg : LinearMap.range ψ = W := by
    ext f; simp only [LinearMap.mem_range, W, Submodule.mem_span_range_iff_exists_fun]; rfl
  have : FiniteDimensional K W := by
    rw [← hrg]; infer_instance
  have hW_ne : W ≠ ⊥ := by
    intro hbot
    have hmem : α i₀ ∈ W := Submodule.subset_span ⟨i₀, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact hi₀ hmem
  have hr_pos : 1 ≤ finrank K W := by
    have h0 : finrank K W ≠ 0 := fun hz => hW_ne (Submodule.finrank_eq_zero.mp hz)
    omega
  have hr_le : finrank K W ≤ s := by
    rw [← hrg]
    have hrn := LinearMap.finrank_range_add_finrank_ker ψ
    rw [Module.finrank_fin_fun] at hrn
    omega
  set r : ℕ := finrank K W
  let b := Module.finBasis K W
  let β : Fin r → M := fun j => (b j).1
  have hβ_li : LinearIndependent K β := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcW : ∑ j : Fin r, c j • b j = 0 := by
      apply Subtype.ext
      change (∑ j : Fin r, c j • b j).1 = 0
      rw [Submodule.coe_sum]
      simpa [β] using hc
    exact (Fintype.linearIndependent_iff.mp b.linearIndependent) c hcW
  let Mat : Fin s → Fin r → K := fun i j =>
    b.repr ⟨α i, Submodule.subset_span ⟨i, rfl⟩⟩ j
  have hα_exp : ∀ i : Fin s, α i = ∑ j : Fin r, Mat i j • β j := fun i => by
    have h := b.sum_repr ⟨α i, Submodule.subset_span ⟨i, rfl⟩⟩
    have hv := congrArg Subtype.val h
    rw [Submodule.coe_sum] at hv
    simpa [Mat, β] using hv.symm
  let k₀ : Fin r := ⟨0, by omega⟩
  have hcol : ∃ i : Fin s, Mat i k₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have hb0_mem : (b k₀).1 ∈ Submodule.span K (Set.range α) := (b k₀).2
    rw [Submodule.mem_span_range_iff_exists_fun] at hb0_mem
    obtain ⟨lam, hlam⟩ := hb0_mem
    have hbk : b k₀ = ∑ j : Fin r, (∑ i : Fin s, lam i * Mat i j) • b j := by
      apply Subtype.ext
      rw [← hlam, Submodule.coe_sum]
      calc ∑ i : Fin s, lam i • α i
          = ∑ i : Fin s, lam i • (∑ j : Fin r, Mat i j • β j) :=
            Finset.sum_congr rfl fun i _ => by rw [hα_exp i]
        _ = ∑ i : Fin s, ∑ j : Fin r, (lam i * Mat i j) • β j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun j _ => by rw [smul_smul]
        _ = ∑ j : Fin r, ∑ i : Fin s, (lam i * Mat i j) • β j := Finset.sum_comm
        _ = ∑ j : Fin r, (∑ i : Fin s, lam i * Mat i j) • (b j).1 :=
            Finset.sum_congr rfl fun j _ => by rw [Finset.sum_smul]
    have hrepr := congrArg (b.coord k₀) hbk
    rw [b.coord_apply, b.repr_self, Finsupp.single_eq_same, map_sum] at hrepr
    rw [Finset.sum_eq_single k₀] at hrepr
    · rw [map_smul, b.coord_apply, b.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hrepr
      have hzero : ∑ i : Fin s, lam i * Mat i k₀ = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hall i, mul_zero]
      rw [hzero] at hrepr
      exact one_ne_zero hrepr
    · intro j _ hjk
      rw [map_smul, b.coord_apply, b.repr_self, Finsupp.single_eq_of_ne (Ne.symm hjk), smul_zero]
    · intro h; exact absurd (Finset.mem_univ k₀) h
  exact ⟨r, hr_pos, hr_le, β, Mat, hβ_li, hα_exp, hcol⟩

/-- **`[LEMMA L1 — 3-FORM CONTRACTION RIGIDITY AT min_rank ≥ 2s + 2]`:**
If `Ω₁, …, Ω_s ∈ Λ²(H)` satisfy `rank(∑ c_i Ω_i) ≥ 2s + 2` for every nonzero `c : Fin s → 𝔽₂`,
then `∑_i α_i ∧ Ω_i = 0` in `Λ³(H)` forces `α_i = 0` for all `i`. -/
theorem exterior_threeForm_contraction_rigidity
    {H : Type*} [AddCommGroup H] [Module (ZMod 2) H] [FiniteDimensional (ZMod 2) H]
    {s : ℕ} (Ω : Fin s → Alt2FormOn H)
    (hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 →
      2 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (Ω i).bilin)))
    (α : Fin s → (H →ₗ[ZMod 2] ZMod 2))
    (h3 : ∀ w₁ w₂ w₃ : H, ∑ i : Fin s, wedge12Eval (α i) (Ω i).bilin w₁ w₂ w₃ = 0) :
    ∀ i : Fin s, α i = 0 := by
  by_contra hnot
  push Not at hnot
  obtain ⟨r, hr1, hr_le, β, Mat, hβ_li, hα_exp, i_col, hi_col⟩ :=
    exists_basis_of_nonzero_tuple (K := ZMod 2) α hnot
  let k₀ : Fin r := ⟨0, by omega⟩
  let c₀ : Fin s → ZMod 2 := fun i => Mat i k₀
  have hc₀_ne : c₀ ≠ 0 := fun hc0 => hi_col (congrFun hc0 i_col)
  obtain ⟨w, hw1, hw0⟩ := exists_dual_vector_of_linearIndependent β hβ_li k₀
  let K : Submodule (ZMod 2) H := ⨅ j : Fin r, LinearMap.ker (β j)
  have hK_codim : finrank (ZMod 2) H - finrank (ZMod 2) K ≤ r := codim_iInf_ker_le β
  have hvan : ∀ x ∈ K, ∀ y ∈ K, (∑ i : Fin s, c₀ i • (Ω i).bilin) x y = 0 := by
    intro x hx y hy
    have hβx : ∀ j : Fin r, β j x = 0 := fun j => by
      have hx' : x ∈ ⨅ m : Fin r, LinearMap.ker (β m) := hx
      rw [Submodule.mem_iInf] at hx'
      exact hx' j
    have hβy : ∀ j : Fin r, β j y = 0 := fun j => by
      have hy' : y ∈ ⨅ m : Fin r, LinearMap.ker (β m) := hy
      rw [Submodule.mem_iInf] at hy'
      exact hy' j
    have hαx : ∀ i : Fin s, α i x = 0 := fun i => by
      rw [hα_exp i, LinearMap.sum_apply]
      exact Finset.sum_eq_zero fun j _ => by simp [hβx j]
    have hαy : ∀ i : Fin s, α i y = 0 := fun i => by
      rw [hα_exp i, LinearMap.sum_apply]
      exact Finset.sum_eq_zero fun j _ => by simp [hβy j]
    have hαw : ∀ i : Fin s, α i w = c₀ i := fun i => by
      rw [hα_exp i, LinearMap.sum_apply]
      rw [Finset.sum_eq_single k₀]
      · simp [c₀, hw1]
      · intro j _ hjk; simp [hw0 j hjk]
      · intro h; exact absurd (Finset.mem_univ k₀) h
    have heval := h3 w x y
    simp only [wedge12Eval, hαw, hαx, hαy, zero_mul, add_zero] at heval
    simpa [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using heval
  have hle := finrank_range_le_two_mul_codim_of_vanish (∑ i : Fin s, c₀ i • (Ω i).bilin) K hvan
  have hge := hrk c₀ hc₀_ne
  omega

/-- **`[LEMMA L2 — LOCAL-TO-GLOBAL LINEAR SPAN AT min_rank ≥ 2s + 2]`:**
If `T₁, …, T_s : E →ₗ W` over `𝔽₂` satisfy `rank(∑ c_i T_i) ≥ 2s + 2` for every nonzero `c`,
and `Tu : E →ₗ W` satisfies `∀ v ∈ E, Tu v ∈ span{T_1 v, …, T_s v}`, then
`Tu ∈ span{T_1, …, T_s}` globally! -/
theorem local_span_implies_global_span
    {E W : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    [AddCommGroup W] [Module (ZMod 2) W] [FiniteDimensional (ZMod 2) W]
    {s : ℕ} (T : Fin s → (E →ₗ[ZMod 2] W))
    (hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 →
      2 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • T i)))
    (Tu : E →ₗ[ZMod 2] W)
    (hloc : ∀ v : E, ∃ a : Fin s → ZMod 2, Tu v = ∑ j : Fin s, a j • T j v) :
    ∃ a : Fin s → ZMod 2, Tu = ∑ j : Fin s, a j • T j := by
  classical
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · refine ⟨0, LinearMap.ext fun v => ?_⟩
    obtain ⟨a, ha⟩ := hloc v
    simpa using ha
  let eE : E ≃ₗ[ZMod 2] (Fin (finrank (ZMod 2) E) → ZMod 2) := finEquivOfFinrankEq rfl
  have : Fintype E := Fintype.ofEquiv (Fin (finrank (ZMod 2) E) → ZMod 2) eE.symm.toEquiv
  let N : ℕ := finrank (ZMod 2) E
  have hN_eq : finrank (ZMod 2) E = N := rfl
  have hcardE : Fintype.card E = 2 ^ N := by
    simpa [ZMod.card, hN_eq] using Module.card_eq_pow_finrank (K := ZMod 2) (V := E)
  have hN_ge : 2 * s + 2 ≤ N := by
    let c1 : Fin s → ZMod 2 := Pi.single ⟨0, hs_pos⟩ 1
    have hc1 : c1 ≠ 0 := fun h0 => by
      have h := congrFun h0 ⟨0, hs_pos⟩; simp [c1] at h
    have h1 := hrk c1 hc1
    have hrn := LinearMap.finrank_range_add_finrank_ker (∑ i : Fin s, c1 i • T i)
    rw [hN_eq] at hrn
    omega
  choose a ha using hloc
  let Tc : (Fin s → ZMod 2) → (E →ₗ[ZMod 2] W) := fun c => ∑ i : Fin s, c i • T i
  let Sv : E → Submodule (ZMod 2) W := fun v =>
    Submodule.span (ZMod 2) (Set.range fun j : Fin s => T j v)
  have hSv_dim : ∀ v : E, finrank (ZMod 2) (Sv v) ≤ s := fun v => by
    let ψ : (Fin s → ZMod 2) →ₗ[ZMod 2] W :=
      { toFun := fun c => ∑ j : Fin s, c j • T j v
        map_add' := fun _ _ => by simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun k _ => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
    have hrg : LinearMap.range ψ = Sv v := by
      ext z; simp only [LinearMap.mem_range, Sv, Submodule.mem_span_range_iff_exists_fun]; rfl
    rw [← hrg]
    have hrn := LinearMap.finrank_range_add_finrank_ker ψ
    rw [Module.finrank_fin_fun] at hrn
    omega
  let isReg : E → Prop := fun v => ∀ c : Fin s → ZMod 2, c ≠ 0 → Tc c v ≠ 0
  have hpair : ∀ v w : E, isReg v → isReg w → Sv v ⊓ Sv w = ⊥ → a v = a w := by
    intro v w hv hw hdisj
    have heq1 : Tu (v + w) = (∑ j : Fin s, a v j • T j v) + (∑ j : Fin s, a w j • T j w) := by
      rw [map_add, ha v, ha w]
    have heq2 : Tu (v + w) = (∑ j : Fin s, a (v + w) j • T j v) + (∑ j : Fin s, a (v + w) j • T j w) := by
      rw [ha (v + w)]
      simp_rw [map_add, smul_add, Finset.sum_add_distrib]
    have hdiff : ∑ j : Fin s, (a v j - a (v + w) j) • T j v =
        ∑ j : Fin s, (a (v + w) j - a w j) • T j w := by
      have h := heq1.symm.trans heq2
      simp_rw [sub_smul, Finset.sum_sub_distrib]
      rw [sub_eq_sub_iff_add_eq_add]
      calc (∑ j : Fin s, a v j • T j v) + (∑ j : Fin s, a w j • T j w)
          = (∑ j : Fin s, a (v + w) j • T j v) + (∑ j : Fin s, a (v + w) j • T j w) := h
        _ = (∑ j : Fin s, a (v + w) j • T j w) + (∑ j : Fin s, a (v + w) j • T j v) := add_comm _ _
    have hmem_v : (∑ j : Fin s, (a v j - a (v + w) j) • T j v) ∈ Sv v := by
      dsimp only [Sv]; rw [Submodule.mem_span_range_iff_exists_fun]
      exact ⟨fun j => a v j - a (v + w) j, rfl⟩
    have hmem_w : (∑ j : Fin s, (a v j - a (v + w) j) • T j v) ∈ Sv w := by
      rw [hdiff]; dsimp only [Sv]; rw [Submodule.mem_span_range_iff_exists_fun]
      exact ⟨fun j => a (v + w) j - a w j, rfl⟩
    have h0 : ∑ j : Fin s, (a v j - a (v + w) j) • T j v = 0 := by
      have hinf : (∑ j : Fin s, (a v j - a (v + w) j) • T j v) ∈ Sv v ⊓ Sv w := ⟨hmem_v, hmem_w⟩
      rwa [hdisj, Submodule.mem_bot] at hinf
    have h0w : ∑ j : Fin s, (a (v + w) j - a w j) • T j w = 0 := by rw [← hdiff, h0]
    have hav : a v = a (v + w) := by
      by_contra hne
      have hcne : (fun j => a v j - a (v + w) j) ≠ 0 := fun hz =>
        hne (funext fun j => sub_eq_zero.mp (congrFun hz j))
      exact hv _ hcne (by simpa [Tc, LinearMap.sum_apply, LinearMap.smul_apply] using h0)
    have haw : a (v + w) = a w := by
      by_contra hne
      have hcne : (fun j => a (v + w) j - a w j) ≠ 0 := fun hz =>
        hne (funext fun j => sub_eq_zero.mp (congrFun hz j))
      exact hw _ hcne (by simpa [Tc, LinearMap.sum_apply, LinearMap.smul_apply] using h0w)
    exact hav.trans haw
  have hpre_card : ∀ (v : E) (c : Fin s → ZMod 2), c ≠ 0 →
      (Finset.univ.filter fun w : E => Tc c w ∈ Sv v).card ≤ 2 ^ (N - (s + 2)) := by
    intro v c hc
    have hdim_ker : finrank (ZMod 2) (LinearMap.ker (Tc c)) ≤ N - (2 * s + 2) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker (Tc c)
      rw [hN_eq] at hrn
      have hge : 2 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (Tc c)) := hrk c hc
      omega
    have hdim_pre : finrank (ZMod 2) ((Sv v).comap (Tc c)) ≤ N - (s + 2) := by
      have h1 := finrank_comap_le_ker_add (Tc c) (Sv v)
      have h2 := hSv_dim v
      omega
    have hcard_pre : (Finset.univ.filter fun w : E => Tc c w ∈ Sv v).card =
        2 ^ finrank (ZMod 2) ((Sv v).comap (Tc c)) := by
      rw [← Fintype.card_subtype]
      simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := (Sv v).comap (Tc c))
    rw [hcard_pre]
    exact Nat.pow_le_pow_right (by omega) hdim_pre
  have hker_card : ∀ (c : Fin s → ZMod 2), c ≠ 0 →
      (Finset.univ.filter fun v : E => Tc c v = 0).card ≤ 2 ^ (N - (2 * s + 2)) := by
    intro c hc
    have hdim_ker : finrank (ZMod 2) (LinearMap.ker (Tc c)) ≤ N - (2 * s + 2) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker (Tc c)
      rw [hN_eq] at hrn
      have hge : 2 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (Tc c)) := hrk c hc
      omega
    have hcard_ker : (Finset.univ.filter fun v : E => Tc c v = 0).card =
        2 ^ finrank (ZMod 2) (LinearMap.ker (Tc c)) := by
      rw [← Fintype.card_subtype]
      simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker (Tc c))
    rw [hcard_ker]
    exact Nat.pow_le_pow_right (by omega) hdim_ker
  let nzC : Finset (Fin s → ZMod 2) := Finset.univ.filter (· ≠ 0)
  have hnzC_card : nzC.card < 2 ^ s := by
    have h0 : (0 : Fin s → ZMod 2) ∈ (Finset.univ : Finset (Fin s → ZMod 2)) := Finset.mem_univ 0
    have hfilt : nzC = Finset.univ.erase 0 := by ext c; simp [nzC]
    rw [hfilt, Finset.card_erase_of_mem h0, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have hpos : 0 < 2 ^ s := Nat.pos_of_ne_zero (by positivity)
    omega
  have hex_bridge : ∀ v₁ v₂ : E, ∃ w : E, isReg w ∧ Sv v₁ ⊓ Sv w = ⊥ ∧ Sv v₂ ⊓ Sv w = ⊥ := by
    intro v₁ v₂
    let bad : Finset E :=
      (nzC.biUnion fun c => Finset.univ.filter fun w : E => Tc c w ∈ Sv v₁) ∪
      (nzC.biUnion fun c => Finset.univ.filter fun w : E => Tc c w ∈ Sv v₂)
    have hbad_le : bad.card < Fintype.card E := by
      have h1 : (nzC.biUnion fun c => Finset.univ.filter fun w : E => Tc c w ∈ Sv v₁).card ≤
          nzC.card * 2 ^ (N - (s + 2)) :=
        le_trans Finset.card_biUnion_le
          (by simpa [Finset.sum_const, smul_eq_mul] using
            Finset.sum_le_sum fun c hc => hpre_card v₁ c (Finset.mem_filter.mp hc).2)
      have h2 : (nzC.biUnion fun c => Finset.univ.filter fun w : E => Tc c w ∈ Sv v₂).card ≤
          nzC.card * 2 ^ (N - (s + 2)) :=
        le_trans Finset.card_biUnion_le
          (by simpa [Finset.sum_const, smul_eq_mul] using
            Finset.sum_le_sum fun c hc => hpre_card v₂ c (Finset.mem_filter.mp hc).2)
      have hu : bad.card ≤ 2 * (nzC.card * 2 ^ (N - (s + 2))) := by
        dsimp only [bad]
        have := Finset.card_union_le
          (nzC.biUnion fun c => Finset.univ.filter fun w : E => Tc c w ∈ Sv v₁)
          (nzC.biUnion fun c => Finset.univ.filter fun w : E => Tc c w ∈ Sv v₂)
        omega
      have hpow : 2 * (2 ^ s * 2 ^ (N - (s + 2))) = 2 ^ (N - 1) := by
        calc 2 * (2 ^ s * 2 ^ (N - (s + 2)))
            = 2 ^ (1 + (s + (N - (s + 2)))) := by rw [pow_add, pow_add, pow_one]
          _ = 2 ^ (N - 1) := by congr 1; omega
      have hlt1 : 2 * (nzC.card * 2 ^ (N - (s + 2))) < 2 * (2 ^ s * 2 ^ (N - (s + 2))) := by
        have hpos : 0 < 2 ^ (N - (s + 2)) := Nat.pos_of_ne_zero (by positivity)
        nlinarith
      have hlt2 : 2 ^ (N - 1) < 2 ^ N :=
        Nat.pow_lt_pow_right (by omega) (by omega)
      rw [hcardE]
      calc bad.card ≤ 2 * (nzC.card * 2 ^ (N - (s + 2))) := hu
        _ < 2 * (2 ^ s * 2 ^ (N - (s + 2))) := hlt1
        _ = 2 ^ (N - 1) := hpow
        _ < 2 ^ N := hlt2
    have hne : (Finset.univ \ bad).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : (Finset.univ : Finset E) ⊆ bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have hle := Finset.card_le_card hsub
      rw [Finset.card_univ] at hle
      omega
    obtain ⟨w, hw⟩ := hne
    have hw_not : w ∉ bad := (Finset.mem_sdiff.mp hw).2
    have hnot1 : ∀ c : Fin s → ZMod 2, c ≠ 0 → Tc c w ∉ Sv v₁ := fun c hc hmem =>
      hw_not (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩⟩))
    have hnot2 : ∀ c : Fin s → ZMod 2, c ≠ 0 → Tc c w ∉ Sv v₂ := fun c hc hmem =>
      hw_not (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩⟩))
    refine ⟨w, fun c hc h0 => hnot1 c hc (h0 ▸ (Sv v₁).zero_mem), ?_, ?_⟩
    · rw [eq_bot_iff]; rintro z ⟨hz1, hz2⟩
      have hz2' : z ∈ Submodule.span (ZMod 2) (Set.range fun j : Fin s => T j w) := hz2
      rw [Submodule.mem_span_range_iff_exists_fun] at hz2'
      obtain ⟨c, rfl⟩ := hz2'
      by_cases hc : c = 0
      · subst hc; simp
      · exact absurd (by simpa [Tc, LinearMap.sum_apply, LinearMap.smul_apply] using hz1) (hnot1 c hc)
    · rw [eq_bot_iff]; rintro z ⟨hz1, hz2⟩
      have hz2' : z ∈ Submodule.span (ZMod 2) (Set.range fun j : Fin s => T j w) := hz2
      rw [Submodule.mem_span_range_iff_exists_fun] at hz2'
      obtain ⟨c, rfl⟩ := hz2'
      by_cases hc : c = 0
      · subst hc; simp
      · exact absurd (by simpa [Tc, LinearMap.sum_apply, LinearMap.smul_apply] using hz1) (hnot2 c hc)
  let nonReg : Finset E := nzC.biUnion fun c => Finset.univ.filter fun v : E => Tc c v = 0
  have hnonReg_lt : nonReg.card < 2 ^ (N - 1) := by
    have h1 : nonReg.card ≤ nzC.card * 2 ^ (N - (2 * s + 2)) :=
      le_trans Finset.card_biUnion_le
        (by simpa [Finset.sum_const, smul_eq_mul] using
          Finset.sum_le_sum fun c hc => hker_card c (Finset.mem_filter.mp hc).2)
    have hpos : 0 < 2 ^ (N - (2 * s + 2)) := Nat.pos_of_ne_zero (by positivity)
    have hlt1 : nzC.card * 2 ^ (N - (2 * s + 2)) < 2 ^ s * 2 ^ (N - (2 * s + 2)) := by nlinarith
    have hpow : 2 ^ s * 2 ^ (N - (2 * s + 2)) ≤ 2 ^ (N - 1) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    omega
  let Reg : Finset E := Finset.univ \ nonReg
  have hReg_gt : 2 ^ (N - 1) < Reg.card := by
    have hcard : Reg.card = Fintype.card E - nonReg.card := by
      simp [Reg, Finset.card_sdiff]
    rw [hcard, hcardE]
    have h2 : 2 ^ N = 2 ^ (N - 1) + 2 ^ (N - 1) := by
      have hN1 : N = (N - 1) + 1 := by omega
      conv_lhs => rw [hN1, pow_succ]
      ring
    omega
  have hReg_mem : ∀ v ∈ Reg, isReg v := by
    intro v hv c hc h0
    have hnot : v ∉ nonReg := (Finset.mem_sdiff.mp hv).2
    exact hnot (Finset.mem_biUnion.mpr
      ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩)
  have hReg_ne : Reg.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v₀, hv₀⟩ := hReg_ne
  refine ⟨a v₀, ?_⟩
  let D : E →ₗ[ZMod 2] W := Tu - Tc (a v₀)
  have hReg_ker : Reg ⊆ Finset.univ.filter fun v : E => D v = 0 := by
    intro v hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    obtain ⟨w, hw_reg, hdisj1, hdisj2⟩ := hex_bridge v₀ v
    have hav : a v = a v₀ :=
      (hpair v w (hReg_mem v hv) hw_reg hdisj2).trans (hpair v₀ w (hReg_mem v₀ hv₀) hw_reg hdisj1).symm
    change Tu v - Tc (a v₀) v = 0
    rw [sub_eq_zero, ha v, hav]
    simp [Tc, LinearMap.sum_apply, LinearMap.smul_apply]
  have hker_card_D : (Finset.univ.filter fun v : E => D v = 0).card =
      2 ^ finrank (ZMod 2) (LinearMap.ker D) := by
    rw [← Fintype.card_subtype]
    simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker D)
  have hdim_D : finrank (ZMod 2) (LinearMap.ker D) = N := by
    have hcard_le := Finset.card_le_card hReg_ker
    rw [hker_card_D] at hcard_le
    have hlt : 2 ^ (N - 1) < 2 ^ finrank (ZMod 2) (LinearMap.ker D) := lt_of_lt_of_le hReg_gt hcard_le
    have hgt : N - 1 < finrank (ZMod 2) (LinearMap.ker D) :=
      (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt
    have hle : finrank (ZMod 2) (LinearMap.ker D) ≤ N := Submodule.finrank_le _
    omega
  have hker_top : LinearMap.ker D = ⊤ :=
    Submodule.eq_top_of_finrank_eq hdim_D
  refine LinearMap.ext fun v => ?_
  have hv0 : D v = 0 := by
    have : v ∈ LinearMap.ker D := by rw [hker_top]; trivial
    exact this
  exact sub_eq_zero.mp hv0

/-- **`[LEMMA L3 — WEDGE PAIR SYMMETRY / INDEPENDENCE AT min_rank ≥ 2s + 2]`:**
If `ω₁, …, ω_s ∈ Λ²(E)` satisfy `rank(∑ c_i ω_i) ≥ 2s + 2` for every nonzero `c : Fin s → 𝔽₂`,
and `∑_{i, j} α_{i, j} (ω_i ∧ ω_j) = 0` in `Λ⁴(E)`, then `α` is symmetric (`α i j = α j i`)!
Equivalently, the `C(s, 2)` wedge products `{ω_i ∧ ω_j : i < j}` are linearly independent in `Λ⁴(E)`. -/
theorem exterior_wedge_pair_symmetric_of_sum_zero
    {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    {s : ℕ} (ω : Fin s → Alt2FormOn E)
    (hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 →
      2 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin)))
    (α : Matrix (Fin s) (Fin s) (ZMod 2))
    (hsum : ∀ v₁ v₂ v₃ v₄ : E,
      ∑ i : Fin s, ∑ j : Fin s, α i j * wedge22EvalBilin (ω i).bilin (ω j).bilin v₁ v₂ v₃ v₄ = 0) :
    ∀ i j : Fin s, α i j = α j i := by
  classical
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · intro i; exact Fin.elim0 i
  let eE : E ≃ₗ[ZMod 2] (Fin (finrank (ZMod 2) E) → ZMod 2) := finEquivOfFinrankEq rfl
  have : Fintype E := Fintype.ofEquiv (Fin (finrank (ZMod 2) E) → ZMod 2) eE.symm.toEquiv
  let N : ℕ := finrank (ZMod 2) E
  have hN_eq : finrank (ZMod 2) E = N := rfl
  have hcardE : Fintype.card E = 2 ^ N := by
    simpa [ZMod.card, hN_eq] using Module.card_eq_pow_finrank (K := ZMod 2) (V := E)
  have hN_ge : 2 * s + 2 ≤ N := by
    let c1 : Fin s → ZMod 2 := Pi.single ⟨0, hs_pos⟩ 1
    have hc1 : c1 ≠ 0 := fun h0 => by have h := congrFun h0 ⟨0, hs_pos⟩; simp [c1] at h
    have h1 := hrk c1 hc1
    have hrn := LinearMap.finrank_range_add_finrank_ker (∑ i : Fin s, c1 i • (ω i).bilin)
    rw [hN_eq] at hrn
    omega
  let Tc : (Fin s → ZMod 2) → (E →ₗ[ZMod 2] (E →ₗ[ZMod 2] ZMod 2)) :=
    fun c => ∑ i : Fin s, c i • (ω i).bilin
  let nzC : Finset (Fin s → ZMod 2) := Finset.univ.filter (· ≠ 0)
  have hnzC_card : nzC.card < 2 ^ s := by
    have h0 : (0 : Fin s → ZMod 2) ∈ (Finset.univ : Finset (Fin s → ZMod 2)) := Finset.mem_univ 0
    have hfilt : nzC = Finset.univ.erase 0 := by ext c; simp [nzC]
    rw [hfilt, Finset.card_erase_of_mem h0, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have hpos : 0 < 2 ^ s := Nat.pos_of_ne_zero (by positivity)
    omega
  let nonReg : Finset E := nzC.biUnion fun c => Finset.univ.filter fun v : E => Tc c v = 0
  have hnonReg_lt : nonReg.card < Fintype.card E := by
    have hker : ∀ c ∈ nzC, (Finset.univ.filter fun v : E => Tc c v = 0).card ≤ 2 ^ (N - (2 * s + 2)) := by
      intro c hc
      have hdim_ker : finrank (ZMod 2) (LinearMap.ker (Tc c)) ≤ N - (2 * s + 2) := by
        have hrn := LinearMap.finrank_range_add_finrank_ker (Tc c)
        rw [hN_eq] at hrn
        have hge : 2 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (Tc c)) := hrk c (Finset.mem_filter.mp hc).2
        omega
      have hcard_ker : (Finset.univ.filter fun v : E => Tc c v = 0).card =
          2 ^ finrank (ZMod 2) (LinearMap.ker (Tc c)) := by
        rw [← Fintype.card_subtype]
        simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker (Tc c))
      rw [hcard_ker]
      exact Nat.pow_le_pow_right (by omega) hdim_ker
    have h1 : nonReg.card ≤ nzC.card * 2 ^ (N - (2 * s + 2)) :=
      le_trans Finset.card_biUnion_le
        (by simpa [Finset.sum_const, smul_eq_mul] using Finset.sum_le_sum hker)
    have hpos : 0 < 2 ^ (N - (2 * s + 2)) := Nat.pos_of_ne_zero (by positivity)
    have hlt1 : nzC.card * 2 ^ (N - (2 * s + 2)) < 2 ^ s * 2 ^ (N - (2 * s + 2)) := by nlinarith
    have hpow : 2 ^ s * 2 ^ (N - (2 * s + 2)) ≤ 2 ^ N := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    rw [hcardE]; omega
  have hex_reg : ∃ v₀ : E, v₀ ∉ nonReg := by
    by_contra hall; push Not at hall
    have hsub : (Finset.univ : Finset E) ⊆ nonReg := fun v _ => hall v
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ] at hle
    omega
  obtain ⟨v₀, hv₀⟩ := hex_reg
  let β : Fin s → (E →ₗ[ZMod 2] ZMod 2) := fun k => (ω k).bilin v₀
  have hβ_li : LinearIndependent (ZMod 2) β := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    have hc_ne : c ≠ 0 := fun h0 => hne (fun i => congrFun h0 i)
    have hTc0 : Tc c v₀ = 0 := by
      simpa [Tc, β, LinearMap.sum_apply, LinearMap.smul_apply] using hc
    exact hv₀ (Finset.mem_biUnion.mpr
      ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_ne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTc0⟩⟩)
  let K : Submodule (ZMod 2) E := ⨅ ℓ : Fin s, LinearMap.ker (β ℓ)
  have hK_codim : finrank (ZMod 2) E - finrank (ZMod 2) K ≤ s := codim_iInf_ker_le β
  intro k j
  obtain ⟨w, hw1, hw0⟩ := exists_dual_vector_of_linearIndependent β hβ_li k
  let γ : Fin s → ZMod 2 := fun m => α k m + α m k
  have hvan : ∀ x ∈ K, ∀ y ∈ K, (∑ m : Fin s, γ m • (ω m).bilin) x y = 0 := by
    intro x hx y hy
    have hβx : ∀ ℓ : Fin s, β ℓ x = 0 := fun ℓ => by
      have hx' : x ∈ ⨅ m : Fin s, LinearMap.ker (β m) := hx
      rw [Submodule.mem_iInf] at hx'
      exact hx' ℓ
    have hβy : ∀ ℓ : Fin s, β ℓ y = 0 := fun ℓ => by
      have hy' : y ∈ ⨅ m : Fin s, LinearMap.ker (β m) := hy
      rw [Submodule.mem_iInf] at hy'
      exact hy' ℓ
    have h0 := hsum v₀ w x y
    have hcontr : ∀ a b : Fin s,
        wedge22EvalBilin (ω a).bilin (ω b).bilin v₀ w x y =
          β a w * (ω b).bilin x y + β b w * (ω a).bilin x y := fun a b => by
      rw [wedge22EvalBilin_contraction]
      unfold wedge12Eval
      change β a w * (ω b).bilin x y + β a x * (ω b).bilin w y + β a y * (ω b).bilin w x +
        (β b w * (ω a).bilin x y + β b x * (ω a).bilin w y + β b y * (ω a).bilin w x) = _
      rw [hβx a, hβy a, hβx b, hβy b]; ring
    simp_rw [hcontr] at h0
    have hsplit : (∑ a : Fin s, ∑ b : Fin s, α a b * (β a w * (ω b).bilin x y + β b w * (ω a).bilin x y)) =
        (∑ a : Fin s, ∑ b : Fin s, α a b * β a w * (ω b).bilin x y) +
        (∑ a : Fin s, ∑ b : Fin s, α a b * β b w * (ω a).bilin x y) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hsplit] at h0
    have hfirst : (∑ a : Fin s, ∑ b : Fin s, α a b * β a w * (ω b).bilin x y) =
        ∑ m : Fin s, α k m * (ω m).bilin x y := by
      rw [Finset.sum_eq_single k]
      · refine Finset.sum_congr rfl fun m _ => by rw [hw1, mul_one]
      · intro a _ hak
        exact Finset.sum_eq_zero fun m _ => by rw [hw0 a hak, mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hsecond : (∑ a : Fin s, ∑ b : Fin s, α a b * β b w * (ω a).bilin x y) =
        ∑ m : Fin s, α m k * (ω m).bilin x y := by
      rw [Finset.sum_comm, Finset.sum_eq_single k]
      · refine Finset.sum_congr rfl fun m _ => by rw [hw1, mul_one]
      · intro b _ hbk
        exact Finset.sum_eq_zero fun m _ => by rw [hw0 b hbk, mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ k) h
    rw [hfirst, hsecond, ← Finset.sum_add_distrib] at h0
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, γ]
    rw [← h0]
    refine Finset.sum_congr rfl fun m _ => by ring
  have hγ0 : γ = 0 := by
    by_contra hne
    have hle := finrank_range_le_two_mul_codim_of_vanish (∑ m : Fin s, γ m • (ω m).bilin) K hvan
    have hge := hrk γ hne
    omega
  have hkj : α k j + α j k = 0 := congrFun hγ0 j
  calc α k j = (α k j + α j k) + α j k := by rw [add_assoc, zmod2_add_self, add_zero]
    _ = α j k := by rw [hkj, zero_add]

/-- Corollary of Lemma L3: when `min_rank ≥ 2s + 2`, the `C(s, 2)` wedge products
`{ω_i ∧ ω_j : i < j}` are linearly independent in `Λ⁴(E)`. -/
theorem exterior_wedge_pair_linear_independent
    {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    {s : ℕ} (ω : Fin s → Alt2FormOn E)
    (hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 →
      2 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin)))
    (γ : Fin s → Fin s → ZMod 2)
    (hsum : ∀ v₁ v₂ v₃ v₄ : E,
      ∑ i : Fin s, ∑ j ∈ Finset.univ.filter (fun j : Fin s => i < j),
        γ i j * wedge22EvalBilin (ω i).bilin (ω j).bilin v₁ v₂ v₃ v₄ = 0) :
    ∀ i j : Fin s, i < j → γ i j = 0 := by
  let α : Matrix (Fin s) (Fin s) (ZMod 2) := fun i j => if i < j then γ i j else 0
  have hα_sum : ∀ v₁ v₂ v₃ v₄ : E,
      ∑ i : Fin s, ∑ j : Fin s, α i j * wedge22EvalBilin (ω i).bilin (ω j).bilin v₁ v₂ v₃ v₄ = 0 := by
    intro v₁ v₂ v₃ v₄
    rw [← hsum v₁ v₂ v₃ v₄]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => by
      dsimp only [α]; split_ifs <;> simp
  have hsymm := exterior_wedge_pair_symmetric_of_sum_zero ω hrk α hα_sum
  intro i j hij
  have h := hsymm i j
  have hnot : ¬ j < i := lt_asymm hij
  simpa [α, hij, hnot] using h

/-! ### 2.2 Flagship Theorem (`B2.3`): Sharp General-`s` Exterior 4-Form Koszul Rigidity (`4s + 2`) -/

/-- **`[FLAGSHIP — COORDINATE-FREE GENERAL-s EXTERIOR 4-FORM KOSZUL RIGIDITY AT 4s + 2]`:**
For EVERY `s : ℕ`, EVERY finite-dimensional `𝔽₂`-vector space `E`, and EVERY tuple
`ω₁, …, ω_s ∈ Λ²(E)` whose every nonzero `𝔽₂`-linear combination has symplectic rank `≥ 4s + 2`,
EVERY 4-form syzygy `∑_{i=1}^s ω_i ∧ u_i = 0` in `Λ⁴(E)` is Koszul-trivial! -/
theorem exterior_4form_koszul_rigidity_on
    {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    {s : ℕ} (ω u : Fin s → Alt2FormOn E)
    (hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 →
      4 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin)))
    (hsyz : IsFourFormSyzygyOn ω u) :
    IsKoszulSyzygyOn ω u := by
  have hloc : ∀ (i : Fin s) (v : E), ∃ a : Fin s → ZMod 2,
      (u i).bilin v = ∑ j : Fin s, a j • (ω j).bilin v := by
    intro i v
    let Hv : Submodule (ZMod 2) E := ⨅ j : Fin s, LinearMap.ker ((ω j).bilin v)
    have hHv_codim : finrank (ZMod 2) E - finrank (ZMod 2) Hv ≤ s :=
      codim_iInf_ker_le (fun j => (ω j).bilin v)
    have hrk_Hv : ∀ c : Fin s → ZMod 2, c ≠ 0 →
        2 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ j : Fin s, c j • ((ω j).restrict Hv).bilin)) := by
      intro c hc
      have hres_eq : (∑ j : Fin s, c j • ((ω j).restrict Hv).bilin) =
          restrictBilin (∑ j : Fin s, c j • (ω j).bilin) Hv := by
        refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
        simp [Alt2FormOn.restrict, restrictBilin, LinearMap.sum_apply, LinearMap.smul_apply]
      rw [hres_eq]
      have h1 := finrank_range_restrict_ge (∑ j : Fin s, c j • (ω j).bilin) Hv
      have h2 := hrk c hc
      omega
    have h3_Hv : ∀ w₁ w₂ w₃ : Hv,
        ∑ j : Fin s, wedge12Eval (((u j).bilin v).comp Hv.subtype) ((ω j).restrict Hv).bilin w₁ w₂ w₃ = 0 := by
      intro w₁ w₂ w₃
      have h0 := hsyz v w₁.1 w₂.1 w₃.1
      rw [← h0]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [wedge22EvalBilin_contraction]
      have hmem1 : w₁.1 ∈ ⨅ m : Fin s, LinearMap.ker ((ω m).bilin v) := w₁.2
      have hmem2 : w₂.1 ∈ ⨅ m : Fin s, LinearMap.ker ((ω m).bilin v) := w₂.2
      have hmem3 : w₃.1 ∈ ⨅ m : Fin s, LinearMap.ker ((ω m).bilin v) := w₃.2
      rw [Submodule.mem_iInf] at hmem1 hmem2 hmem3
      have h1 : (ω j).bilin v w₁.1 = 0 := hmem1 j
      have h2 : (ω j).bilin v w₂.1 = 0 := hmem2 j
      have h3 : (ω j).bilin v w₃.1 = 0 := hmem3 j
      have hvan1 : wedge12Eval ((ω j).bilin v) (u j).bilin w₁.1 w₂.1 w₃.1 = 0 := by
        unfold wedge12Eval; rw [h1, h2, h3]; ring
      rw [hvan1, zero_add]; rfl
    have hzero := exterior_threeForm_contraction_rigidity
      (fun j => (ω j).restrict Hv) hrk_Hv
      (fun j => ((u j).bilin v).comp Hv.subtype) h3_Hv i
    have hle : Hv ≤ LinearMap.ker ((u i).bilin v) := fun x hx => by
      have := LinearMap.congr_fun hzero ⟨x, hx⟩
      exact this
    exact exists_linComb_of_iInf_ker_le_ker ((u i).bilin v) (fun j => (ω j).bilin v) hle
  have hrk_2s : ∀ c : Fin s → ZMod 2, c ≠ 0 →
      2 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ j : Fin s, c j • (ω j).bilin)) := fun c hc => by
    have := hrk c hc; omega
  have hex_α : ∀ i : Fin s, ∃ a : Fin s → ZMod 2, (u i).bilin = ∑ j : Fin s, a j • (ω j).bilin :=
    fun i => local_span_implies_global_span (fun j => (ω j).bilin) hrk_2s (u i).bilin (hloc i)
  choose α hα using hex_α
  have hsum_α : ∀ v₁ v₂ v₃ v₄ : E,
      ∑ i : Fin s, ∑ j : Fin s, α i j * wedge22EvalBilin (ω i).bilin (ω j).bilin v₁ v₂ v₃ v₄ = 0 := by
    intro v₁ v₂ v₃ v₄
    have h0 := hsyz v₁ v₂ v₃ v₄
    rw [← h0]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hα i, wedge22EvalBilin_sum_right]
    refine Finset.sum_congr rfl fun j _ => (wedge22EvalBilin_smul_right _ _ _ _ _ _ _).symm
  exact ⟨α, exterior_wedge_pair_symmetric_of_sum_zero ω hrk_2s α hsum_α, hα⟩

/-- **`[FLAGSHIP — MATRIX-COORDINATE GENERAL-s KOSZUL RIGIDITY (B2.3)]`:**
For EVERY `N, s : ℕ` and EVERY `ω, u : Fin s → Alt2Form N`:
if every nonzero `𝔽₂`-linear combination `∑ i, c i • ω i` has symplectic rank `≥ 4s + 2`,
then EVERY 4-form syzygy `∑_i ω_i ∧ u_i = 0` in `Λ⁴(𝔽₂^N)` is Koszul-trivial! -/
theorem exterior_4form_koszul_rigidity_general_s
    {N s : ℕ} (ω u : Fin s → Alt2Form N)
    (hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 →
      4 * s + 2 ≤ finrank (ZMod 2)
        (LinearMap.range (Matrix.toLin' (∑ i : Fin s, c i • (ω i).mat))))
    (hsyz : IsFourFormSyzygy ω u) :
    IsKoszulSyzygy ω u := by
  rw [isKoszulSyzygy_iff_on]
  refine exterior_4form_koszul_rigidity_on (fun i => (ω i).toAlt2FormOn) (fun i => (u i).toAlt2FormOn)
    (fun c hc => ?_) ((isFourFormSyzygy_iff_on ω u).mp hsyz)
  change 4 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).toBilin))
  rw [finrank_range_sum_toBilin]
  exact hrk c hc

/-- **`[s = 1 COROLLARY — SHARP min_rank ≥ 6 BASE CASE]`:**
For any alternating 2-form `ω : Alt2Form N` with `sympRank ω ≥ 6`, `ω ∧ u = 0` in `Λ⁴(𝔽₂^N)`
forces `u = 0` or `u = ω`. -/
theorem exterior_4form_koszul_rigidity_s1
    {N : ℕ} (ω u : Alt2Form N)
    (hrk : 6 ≤ ω.sympRank)
    (hsyz : IsFourFormSyzygy ![ω] ![u]) :
    u = Alt2Form.zero N ∨ u = ω := by
  have hrk1 : ∀ c : Fin 1 → ZMod 2, c ≠ 0 →
      4 * 1 + 2 ≤ finrank (ZMod 2)
        (LinearMap.range (Matrix.toLin' (∑ i : Fin 1, c i • (![ω] i).mat))) := by
    intro c hc
    rcases zmod2_eq_zero_or_one (c 0) with h0 | h1
    · exfalso; exact hc (funext fun i => by fin_cases i; exact h0)
    · have hmat : (∑ i : Fin 1, c i • (![ω] i).mat) = ω.mat := by
        rw [Fin.sum_univ_one]; simp [h1]
      rw [hmat]; exact hrk
  obtain ⟨α, _, hu⟩ := exterior_4form_koszul_rigidity_general_s ![ω] ![u] hrk1 hsyz
  rcases zmod2_eq_zero_or_one (α 0 0) with h0 | h1
  · left
    cases u with
    | mk mat _ _ =>
      congr 1; ext a b
      have := hu 0 a b
      simpa [h0, Alt2Form.zero] using this
  · right
    cases u with
    | mk mat _ _ =>
      cases ω with
      | mk wmat _ _ =>
        congr 1; ext a b
        have := hu 0 a b
        simpa [h1] using this

/-- **`[FLAGSHIP COROLLARY (B2.2b) — SHARP s = 2 KOSZUL RIGIDITY AT min_rank ≥ 10]`:**
For ANY `N : ℕ` and ANY two alternating 2-forms `ω₁, ω₂ : Alt2Form N` with
`rank(ω₁) ≥ 10`, `rank(ω₂) ≥ 10`, and `rank(ω₁ + ω₂) ≥ 10`, EVERY 4-form syzygy
`ω₁ ∧ u + ω₂ ∧ v = 0` in `Λ⁴(𝔽₂^N)` is Koszul-trivial! -/
theorem exterior_4form_koszul_rigidity_s2
    {N : ℕ} (ω₁ ω₂ u v : Alt2Form N)
    (hr1 : 10 ≤ ω₁.sympRank)
    (hr2 : 10 ≤ ω₂.sympRank)
    (hr12 : 10 ≤ (Alt2Form.add ω₁ ω₂).sympRank)
    (hsyz : IsFourFormSyzygy ![ω₁, ω₂] ![u, v]) :
    IsKoszulSyzygy ![ω₁, ω₂] ![u, v] := by
  refine exterior_4form_koszul_rigidity_general_s ![ω₁, ω₂] ![u, v] ?_ hsyz
  intro c hc
  rcases zmod2_eq_zero_or_one (c 0) with h0 | h0 <;>
    rcases zmod2_eq_zero_or_one (c 1) with h1 | h1
  · exfalso; exact hc (funext fun i => by fin_cases i <;> assumption)
  · have hmat : (∑ i : Fin 2, c i • (![ω₁, ω₂] i).mat) = ω₂.mat := by
      rw [Fin.sum_univ_two]; simp [h0, h1]
    rw [hmat]; exact hr2
  · have hmat : (∑ i : Fin 2, c i • (![ω₁, ω₂] i).mat) = ω₁.mat := by
      rw [Fin.sum_univ_two]; simp [h0, h1]
    rw [hmat]; exact hr1
  · have hmat : (∑ i : Fin 2, c i • (![ω₁, ω₂] i).mat) = (Alt2Form.add ω₁ ω₂).mat := by
      rw [Fin.sum_univ_two]; simp [h0, h1, Alt2Form.add]
    rw [hmat]; exact hr12

/-! ### 2.3 Exact Syzygy Kernel Dimension `s(s + 1) / 2` -/

/-- Exact triangular-pair cardinality: `|{ (i, j) : Fin s × Fin s | i ≤ j }| = s * (s + 1) / 2`. -/
lemma card_upperTriPairs (s : ℕ) :
    ((Finset.univ : Finset (Fin s × Fin s)).filter (fun p => p.1 ≤ p.2)).card = s * (s + 1) / 2 := by
  have hdouble : 2 * ((Finset.univ : Finset (Fin s × Fin s)).filter (fun p => p.1 ≤ p.2)).card =
      s * (s + 1) := by
    have hle : ((Finset.univ : Finset (Fin s × Fin s)).filter (fun p => p.1 ≤ p.2)).card =
        ((Finset.univ : Finset (Fin s × Fin s)).filter (fun p => p.1 < p.2)).card + s := by
      have hdisj : Disjoint
          ((Finset.univ : Finset (Fin s × Fin s)).filter (fun p => p.1 < p.2))
          ((Finset.univ : Finset (Fin s × Fin s)).filter (fun p => p.1 = p.2)) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact ne_of_lt h1 h2
      have hunion : (Finset.univ : Finset (Fin s × Fin s)).filter (fun p => p.1 ≤ p.2) =
          ((Finset.univ : Finset (Fin s × Fin s)).filter (fun p => p.1 < p.2)) ∪
          ((Finset.univ : Finset (Fin s × Fin s)).filter (fun p => p.1 = p.2)) := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        exact le_iff_lt_or_eq
      have hdiag : ((Finset.univ : Finset (Fin s × Fin s)).filter (fun p => p.1 = p.2)).card = s := by
        have hbij : ((Finset.univ : Finset (Fin s × Fin s)).filter (fun p => p.1 = p.2)).card =
            (Finset.univ : Finset (Fin s)).card := by
          refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro p₁ hp₁ p₂ hp₂ h
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
            exact Prod.ext h (hp₁.symm.trans (h.trans hp₂))
          · intro i _; exact ⟨(i, i), by simp, rfl⟩
        rw [hbij, Finset.card_univ, Fintype.card_fin]
      rw [hunion, Finset.card_union_of_disjoint hdisj, hdiag]
    have hlt_gt : ((Finset.univ : Finset (Fin s × Fin s)).filter (fun p => p.1 < p.2)).card =
        ((Finset.univ : Finset (Fin s × Fin s)).filter (fun p => p.2 < p.1)).card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
      · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro q hq; refine ⟨(q.2, q.1), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hq
    have hall : ((Finset.univ : Finset (Fin s × Fin s)).filter (fun p => p.1 ≤ p.2)).card +
        ((Finset.univ : Finset (Fin s × Fin s)).filter (fun p => p.2 < p.1)).card = s * s := by
      have hdisj : Disjoint
          ((Finset.univ : Finset (Fin s × Fin s)).filter (fun p => p.1 ≤ p.2))
          ((Finset.univ : Finset (Fin s × Fin s)).filter (fun p => p.2 < p.1)) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact not_lt_of_ge h1 h2
      have hunion : ((Finset.univ : Finset (Fin s × Fin s)).filter (fun p => p.1 ≤ p.2)) ∪
          ((Finset.univ : Finset (Fin s × Fin s)).filter (fun p => p.2 < p.1)) = Finset.univ := by
        ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact le_or_gt p.1 p.2
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin]
    have hmul : s * (s + 1) = s * s + s := by ring
    omega
  omega

/-- **`[EXACT KERNEL DIMENSION]`:**
Whenever every nonzero `𝔽₂`-combination of `ω₁, …, ω_s` has symplectic rank `≥ 4s + 2`,
the space of 4-form syzygies `syzygySubmodule ω` has exact dimension `s * (s + 1) / 2`
(`1` at `s = 1`, `3` at `s = 2`, `6` at `s = 3`). -/
theorem finrank_syzygySubmodule_eq
    {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    {s : ℕ} (ω : Fin s → Alt2FormOn E)
    (hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 →
      4 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin))) :
    finrank (ZMod 2) (syzygySubmodule ω) = s * (s + 1) / 2 := by
  let U := { p : Fin s × Fin s // p.1 ≤ p.2 }
  let toSym : (U → ZMod 2) → Matrix (Fin s) (Fin s) (ZMod 2) := fun f i j =>
    if h : i ≤ j then f ⟨(i, j), h⟩ else f ⟨(j, i), le_of_not_ge h⟩
  have htoSym_symm : ∀ f i j, toSym f i j = toSym f j i := fun f i j => by
    dsimp only [toSym]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have h1 : i ≤ j := le_of_lt hlt
      have h2 : ¬ j ≤ i := not_le_of_gt hlt
      simp [h1, h2]
    · simp
    · have h1 : ¬ i ≤ j := not_le_of_gt hgt
      have h2 : j ≤ i := le_of_lt hgt
      simp [h1, h2]
  have hω_li : ∀ c : Fin s → ZMod 2, ∑ j : Fin s, c j • (ω j).bilin = 0 → c = 0 := by
    intro c h0
    by_contra hne
    have hge := hrk c hne
    rw [h0, LinearMap.range_zero, finrank_bot] at hge
    omega
  let Φ : (U → ZMod 2) →ₗ[ZMod 2] syzygySubmodule ω :=
    { toFun := fun f =>
        ⟨fun i => ∑ j : Fin s, toSym f i j • (ω j).bilin,
         ⟨fun i x => by
            simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
            exact Finset.sum_eq_zero fun j _ => by rw [(ω j).alt x, mul_zero],
          isFourFormSyzygyOn_of_isKoszulSyzygyOn
            (u := fun i => ⟨∑ j : Fin s, toSym f i j • (ω j).bilin, fun x => by
              simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
              exact Finset.sum_eq_zero fun j _ => by rw [(ω j).alt x, mul_zero]⟩)
            ⟨toSym f, htoSym_symm f, fun _ => rfl⟩⟩⟩
      map_add' := fun f₁ f₂ => by
        apply Subtype.ext; funext i
        change (∑ j : Fin s, toSym (f₁ + f₂) i j • (ω j).bilin) =
          (∑ j : Fin s, toSym f₁ i j • (ω j).bilin) + (∑ j : Fin s, toSym f₂ i j • (ω j).bilin)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hadd : toSym (f₁ + f₂) i j = toSym f₁ i j + toSym f₂ i j := by
          dsimp only [toSym]; split_ifs <;> rfl
        rw [hadd, add_smul]
      map_smul' := fun c f => by
        apply Subtype.ext; funext i
        change (∑ j : Fin s, toSym (c • f) i j • (ω j).bilin) =
          c • (∑ j : Fin s, toSym f i j • (ω j).bilin)
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hsm : toSym (c • f) i j = c * toSym f i j := by
          dsimp only [toSym]; split_ifs <;> rfl
        rw [hsm, smul_smul] }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    funext ⟨⟨i, j⟩, hij⟩
    have hi : ∑ m : Fin s, toSym f i m • (ω m).bilin = 0 := congrArg (fun z : syzygySubmodule ω => z.1 i) hf
    have hc0 := hω_li (fun m => toSym f i m) hi
    have hval := congrFun hc0 j
    simpa [toSym, hij] using hval
  have hΦ_surj : Function.Surjective Φ := by
    rintro ⟨u, hu_alt, hu_syz⟩
    let uForm : Fin s → Alt2FormOn E := fun i => ⟨u i, hu_alt i⟩
    obtain ⟨α, hsymm, hα⟩ := exterior_4form_koszul_rigidity_on ω uForm hrk hu_syz
    refine ⟨fun p => α p.1.1 p.1.2, ?_⟩
    apply Subtype.ext; funext i
    change ∑ j : Fin s, toSym (fun p => α p.1.1 p.1.2) i j • (ω j).bilin = (uForm i).bilin
    rw [hα i]
    refine Finset.sum_congr rfl fun j _ => ?_
    have heq : toSym (fun p => α p.1.1 p.1.2) i j = α i j := by
      dsimp only [toSym]
      split_ifs with h
      · rfl
      · exact hsymm j i
    rw [heq]
  let e : (U → ZMod 2) ≃ₗ[ZMod 2] syzygySubmodule ω := LinearEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩
  rw [← e.finrank_eq, Module.finrank_fintype_fun_eq_card]
  change Fintype.card { p : Fin s × Fin s // p.1 ≤ p.2 } = s * (s + 1) / 2
  rw [Fintype.card_subtype]
  exact card_upperTriPairs s

/-! ### 2.4 Universal Sharp Galois Obstruction Family `𝔽_{2^s}^4 ≅ 𝔽₂^{4s}` (Sharp for ALL `s ≥ 1`!) -/

/-- Char-2 exterior identity `Ω ∧_K Ω' = 0` on `K^4` for `Ω = e₀*∧e₁* + e₂*∧e₃*`, `Ω' = e₀*∧e₂*`. -/
private lemma galois_omega_wedge_zero {K : Type*} [Field K] [CharP K 2] (v₁ v₂ v₃ v₄ : Fin 4 → K) :
    (v₁ 0 * v₂ 1 + v₁ 1 * v₂ 0 + v₁ 2 * v₂ 3 + v₁ 3 * v₂ 2) * (v₃ 0 * v₄ 2 + v₃ 2 * v₄ 0) +
    (v₁ 0 * v₃ 1 + v₁ 1 * v₃ 0 + v₁ 2 * v₃ 3 + v₁ 3 * v₃ 2) * (v₂ 0 * v₄ 2 + v₂ 2 * v₄ 0) +
    (v₁ 0 * v₄ 1 + v₁ 1 * v₄ 0 + v₁ 2 * v₄ 3 + v₁ 3 * v₄ 2) * (v₂ 0 * v₃ 2 + v₂ 2 * v₃ 0) +
    (v₃ 0 * v₄ 1 + v₃ 1 * v₄ 0 + v₃ 2 * v₄ 3 + v₃ 3 * v₄ 2) * (v₁ 0 * v₂ 2 + v₁ 2 * v₂ 0) +
    (v₂ 0 * v₄ 1 + v₂ 1 * v₄ 0 + v₂ 2 * v₄ 3 + v₂ 3 * v₄ 2) * (v₁ 0 * v₃ 2 + v₁ 2 * v₃ 0) +
    (v₂ 0 * v₃ 1 + v₂ 1 * v₃ 0 + v₂ 2 * v₃ 3 + v₂ 3 * v₃ 2) * (v₁ 0 * v₄ 2 + v₁ 2 * v₄ 0) = 0 := by
  have h2 : (2 : K) = 0 := by
    have := CharP.cast_eq_zero K 2; simpa using this
  have hexp :
      (v₁ 0 * v₂ 1 + v₁ 1 * v₂ 0 + v₁ 2 * v₂ 3 + v₁ 3 * v₂ 2) * (v₃ 0 * v₄ 2 + v₃ 2 * v₄ 0) +
      (v₁ 0 * v₃ 1 + v₁ 1 * v₃ 0 + v₁ 2 * v₃ 3 + v₁ 3 * v₃ 2) * (v₂ 0 * v₄ 2 + v₂ 2 * v₄ 0) +
      (v₁ 0 * v₄ 1 + v₁ 1 * v₄ 0 + v₁ 2 * v₄ 3 + v₁ 3 * v₄ 2) * (v₂ 0 * v₃ 2 + v₂ 2 * v₃ 0) +
      (v₃ 0 * v₄ 1 + v₃ 1 * v₄ 0 + v₃ 2 * v₄ 3 + v₃ 3 * v₄ 2) * (v₁ 0 * v₂ 2 + v₁ 2 * v₂ 0) +
      (v₂ 0 * v₄ 1 + v₂ 1 * v₄ 0 + v₂ 2 * v₄ 3 + v₂ 3 * v₄ 2) * (v₁ 0 * v₃ 2 + v₁ 2 * v₃ 0) +
      (v₂ 0 * v₃ 1 + v₂ 1 * v₃ 0 + v₂ 2 * v₃ 3 + v₂ 3 * v₃ 2) * (v₁ 0 * v₄ 2 + v₁ 2 * v₄ 0) =
      2 * (v₁ 0 * v₂ 0 * v₃ 1 * v₄ 2 + v₁ 0 * v₂ 0 * v₃ 2 * v₄ 1 +
           v₁ 0 * v₂ 1 * v₃ 0 * v₄ 2 + v₁ 0 * v₂ 1 * v₃ 2 * v₄ 0 +
           v₁ 0 * v₂ 2 * v₃ 0 * v₄ 1 + v₁ 0 * v₂ 2 * v₃ 1 * v₄ 0 +
           v₁ 0 * v₂ 2 * v₃ 2 * v₄ 3 + v₁ 0 * v₂ 2 * v₃ 3 * v₄ 2 +
           v₁ 0 * v₂ 3 * v₃ 2 * v₄ 2 +
           v₁ 1 * v₂ 0 * v₃ 0 * v₄ 2 + v₁ 1 * v₂ 0 * v₃ 2 * v₄ 0 +
           v₁ 1 * v₂ 2 * v₃ 0 * v₄ 0 +
           v₁ 2 * v₂ 0 * v₃ 0 * v₄ 1 + v₁ 2 * v₂ 0 * v₃ 1 * v₄ 0 +
           v₁ 2 * v₂ 0 * v₃ 2 * v₄ 3 + v₁ 2 * v₂ 0 * v₃ 3 * v₄ 2 +
           v₁ 2 * v₂ 1 * v₃ 0 * v₄ 0 +
           v₁ 2 * v₂ 2 * v₃ 0 * v₄ 3 + v₁ 2 * v₂ 2 * v₃ 3 * v₄ 0 +
           v₁ 2 * v₂ 3 * v₃ 0 * v₄ 2 + v₁ 2 * v₂ 3 * v₃ 2 * v₄ 0 +
           v₁ 3 * v₂ 0 * v₃ 2 * v₄ 2 +
           v₁ 3 * v₂ 2 * v₃ 0 * v₄ 2 + v₁ 3 * v₂ 2 * v₃ 2 * v₄ 0) := by ring
  rw [hexp, h2, zero_mul]

/-- Coordinate-free Galois obstruction on `V = Fin 4 → K` for any char-2 field `K` of dim `s`. -/
private lemma galois_obstruction_on_field_space
    (K : Type*) [Field K] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K] [CharP K 2]
    (s : ℕ) (hs : 1 ≤ s) (hK_dim : finrank (ZMod 2) K = s) :
    ∃ (ω u : Fin s → Alt2FormOn (Fin 4 → K)),
      (∀ c : Fin s → ZMod 2, c ≠ 0 →
        finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin)) = 4 * s) ∧
      IsFourFormSyzygyOn ω u ∧
      ¬ IsKoszulSyzygyOn ω u := by
  classical
  have hchar2 : ∀ z : K, z + z = 0 := fun z => by
    have h2 : ((2 : ℕ) : K) = 0 := CharP.cast_eq_zero K 2
    calc z + z = ((2 : ℕ) : K) * z := by push_cast; ring
      _ = 0 := by rw [h2, zero_mul]
  let b : Module.Basis (Fin s) (ZMod 2) K :=
    (Module.finBasis (ZMod 2) K).reindex (finCongr hK_dim)
  let k₀ : Fin s := ⟨0, by omega⟩
  let τ : K →ₗ[ZMod 2] ZMod 2 := b.coord k₀
  let V := Fin 4 → K
  have hV_dim : finrank (ZMod 2) V = 4 * s := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, hK_dim]
  let Ω : V → V → K := fun x y => x 0 * y 1 + x 1 * y 0 + x 2 * y 3 + x 3 * y 2
  let Ω' : V → V → K := fun x y => x 0 * y 2 + x 2 * y 0
  have hΩ_self : ∀ x : V, Ω x x = 0 := fun x => by
    dsimp only [Ω]
    calc x 0 * x 1 + x 1 * x 0 + x 2 * x 3 + x 3 * x 2
        = (x 0 * x 1 + x 0 * x 1) + (x 2 * x 3 + x 2 * x 3) := by ring
      _ = 0 := by rw [hchar2, hchar2, add_zero]
  have hΩ'_self : ∀ x : V, Ω' x x = 0 := fun x => by
    dsimp only [Ω']
    calc x 0 * x 2 + x 2 * x 0 = x 0 * x 2 + x 0 * x 2 := by ring
      _ = 0 := hchar2 _
  let ωV : Fin s → Alt2FormOn V := fun i =>
    { bilin :=
        { toFun := fun x =>
            { toFun := fun y => b.coord i (Ω x y)
              map_add' := fun y₁ y₂ => by
                have h : Ω x (y₁ + y₂) = Ω x y₁ + Ω x y₂ := by
                  change x 0 * (y₁ 1 + y₂ 1) + x 1 * (y₁ 0 + y₂ 0) +
                    x 2 * (y₁ 3 + y₂ 3) + x 3 * (y₁ 2 + y₂ 2) = _
                  dsimp only [Ω]; ring
                rw [h, map_add]
              map_smul' := fun c y => by
                have h : Ω x (c • y) = c • Ω x y := by
                  change x 0 * (c • y 1) + x 1 * (c • y 0) +
                    x 2 * (c • y 3) + x 3 * (c • y 2) = c • Ω x y
                  dsimp only [Ω]; simp only [Algebra.smul_def]; ring
                rw [h, map_smul]; rfl }
          map_add' := fun x₁ x₂ => LinearMap.ext fun y => by
            change b.coord i (Ω (x₁ + x₂) y) = b.coord i (Ω x₁ y) + b.coord i (Ω x₂ y)
            have h : Ω (x₁ + x₂) y = Ω x₁ y + Ω x₂ y := by
              change (x₁ 0 + x₂ 0) * y 1 + (x₁ 1 + x₂ 1) * y 0 +
                (x₁ 2 + x₂ 2) * y 3 + (x₁ 3 + x₂ 3) * y 2 = _
              dsimp only [Ω]; ring
            rw [h, map_add]
          map_smul' := fun c x => LinearMap.ext fun y => by
            change b.coord i (Ω (c • x) y) = c • b.coord i (Ω x y)
            have h : Ω (c • x) y = c • Ω x y := by
              change (c • x 0) * y 1 + (c • x 1) * y 0 +
                (c • x 2) * y 3 + (c • x 3) * y 2 = c • Ω x y
              dsimp only [Ω]; simp only [Algebra.smul_def]; ring
            rw [h, map_smul] }
      alt := fun x => by change b.coord i (Ω x x) = 0; rw [hΩ_self x, map_zero] }
  let uV : Fin s → Alt2FormOn V := fun i =>
    { bilin :=
        { toFun := fun x =>
            { toFun := fun y => τ (b i * Ω' x y)
              map_add' := fun y₁ y₂ => by
                have h : b i * Ω' x (y₁ + y₂) = b i * Ω' x y₁ + b i * Ω' x y₂ := by
                  change b i * (x 0 * (y₁ 2 + y₂ 2) + x 2 * (y₁ 0 + y₂ 0)) = _
                  dsimp only [Ω']; ring
                rw [h, map_add]
              map_smul' := fun c y => by
                have h : b i * Ω' x (c • y) = c • (b i * Ω' x y) := by
                  change b i * (x 0 * (c • y 2) + x 2 * (c • y 0)) = c • (b i * Ω' x y)
                  dsimp only [Ω']; simp only [Algebra.smul_def]; ring
                rw [h, map_smul]; rfl }
          map_add' := fun x₁ x₂ => LinearMap.ext fun y => by
            change τ (b i * Ω' (x₁ + x₂) y) = τ (b i * Ω' x₁ y) + τ (b i * Ω' x₂ y)
            have h : b i * Ω' (x₁ + x₂) y = b i * Ω' x₁ y + b i * Ω' x₂ y := by
              change b i * ((x₁ 0 + x₂ 0) * y 2 + (x₁ 2 + x₂ 2) * y 0) = _
              dsimp only [Ω']; ring
            rw [h, map_add]
          map_smul' := fun c x => LinearMap.ext fun y => by
            change τ (b i * Ω' (c • x) y) = c • τ (b i * Ω' x y)
            have h : b i * Ω' (c • x) y = c • (b i * Ω' x y) := by
              change b i * ((c • x 0) * y 2 + (c • x 2) * y 0) = c • (b i * Ω' x y)
              dsimp only [Ω']; simp only [Algebra.smul_def]; ring
            rw [h, map_smul] }
      alt := fun x => by change τ (b i * Ω' x x) = 0; rw [hΩ'_self x, mul_zero, map_zero] }
  have hrkV : ∀ c : Fin s → ZMod 2, c ≠ 0 →
      finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ωV i).bilin)) = 4 * s := by
    intro c hc
    let φ : K →ₗ[ZMod 2] ZMod 2 := ∑ i : Fin s, c i • b.coord i
    have hφ_ne : φ ≠ 0 := by
      intro h0
      apply hc; funext i
      have hi := LinearMap.congr_fun h0 (b i)
      simp only [φ, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at hi
      rw [Finset.sum_eq_single i] at hi
      · simpa [b.coord_apply] using hi
      · intro j _ hji
        rw [b.coord_apply, b.repr_self, Finsupp.single_eq_of_ne hji, mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hex_z : ∃ z : K, φ z = 1 := by
      by_contra hall; push Not at hall
      apply hφ_ne; refine LinearMap.ext fun z => ?_
      rcases zmod2_eq_zero_or_one (φ z) with h0 | h1
      · exact h0
      · exact absurd h1 (hall z)
    obtain ⟨z, hz⟩ := hex_z
    have hker_bot : LinearMap.ker (∑ i : Fin s, c i • (ωV i).bilin) = ⊥ := by
      rw [eq_bot_iff]; intro x hx
      rw [Submodule.mem_bot]
      have hx0 : ∀ y : V, φ (Ω x y) = 0 := fun y => by
        have h := LinearMap.congr_fun hx y
        simpa [φ, ωV, LinearMap.sum_apply, LinearMap.smul_apply] using h
      funext idx; fin_cases idx
      · by_contra hne
        have hne' : x 0 ≠ 0 := hne
        have h := hx0 ![0, (x 0)⁻¹ * z, 0, 0]
        have hΩv : Ω x ![0, (x 0)⁻¹ * z, 0, 0] = z := by
          dsimp only [Ω]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          calc x 0 * ((x 0)⁻¹ * z) + x 1 * 0 + x 2 * 0 + x 3 * 0
              = (x 0 * (x 0)⁻¹) * z := by ring
            _ = z := by rw [mul_inv_cancel₀ hne', one_mul]
        rw [hΩv, hz] at h; exact one_ne_zero h
      · by_contra hne
        have hne' : x 1 ≠ 0 := hne
        have h := hx0 ![(x 1)⁻¹ * z, 0, 0, 0]
        have hΩv : Ω x ![(x 1)⁻¹ * z, 0, 0, 0] = z := by
          dsimp only [Ω]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          calc x 0 * 0 + x 1 * ((x 1)⁻¹ * z) + x 2 * 0 + x 3 * 0
              = (x 1 * (x 1)⁻¹) * z := by ring
            _ = z := by rw [mul_inv_cancel₀ hne', one_mul]
        rw [hΩv, hz] at h; exact one_ne_zero h
      · by_contra hne
        have hne' : x 2 ≠ 0 := hne
        have h := hx0 ![0, 0, 0, (x 2)⁻¹ * z]
        have hΩv : Ω x ![0, 0, 0, (x 2)⁻¹ * z] = z := by
          dsimp only [Ω]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          calc x 0 * 0 + x 1 * 0 + x 2 * ((x 2)⁻¹ * z) + x 3 * 0
              = (x 2 * (x 2)⁻¹) * z := by ring
            _ = z := by rw [mul_inv_cancel₀ hne', one_mul]
        rw [hΩv, hz] at h; exact one_ne_zero h
      · by_contra hne
        have hne' : x 3 ≠ 0 := hne
        have h := hx0 ![0, 0, (x 3)⁻¹ * z, 0]
        have hΩv : Ω x ![0, 0, (x 3)⁻¹ * z, 0] = z := by
          dsimp only [Ω]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          calc x 0 * 0 + x 1 * 0 + x 2 * 0 + x 3 * ((x 3)⁻¹ * z)
              = (x 3 * (x 3)⁻¹) * z := by ring
            _ = z := by rw [mul_inv_cancel₀ hne', one_mul]
        rw [hΩv, hz] at h; exact one_ne_zero h
    have hrn := LinearMap.finrank_range_add_finrank_ker (∑ i : Fin s, c i • (ωV i).bilin)
    rw [hker_bot, finrank_bot, add_zero, hV_dim] at hrn
    exact hrn
  have hprod_id : ∀ a d : K, ∑ i : Fin s, b.coord i a * τ (b i * d) = τ (a * d) := fun a d => by
    have ha : a = ∑ i : Fin s, b.coord i a • b i := (b.sum_repr a).symm
    conv_rhs => rw [ha, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_mul_assoc, map_smul, smul_eq_mul]
  have hsyzV : IsFourFormSyzygyOn ωV uV := by
    intro v₁ v₂ v₃ v₄
    unfold wedge22EvalBilin
    simp only [Finset.sum_add_distrib]
    change (∑ i : Fin s, b.coord i (Ω v₁ v₂) * τ (b i * Ω' v₃ v₄)) +
      (∑ i : Fin s, b.coord i (Ω v₁ v₃) * τ (b i * Ω' v₂ v₄)) +
      (∑ i : Fin s, b.coord i (Ω v₁ v₄) * τ (b i * Ω' v₂ v₃)) +
      (∑ i : Fin s, b.coord i (Ω v₃ v₄) * τ (b i * Ω' v₁ v₂)) +
      (∑ i : Fin s, b.coord i (Ω v₂ v₄) * τ (b i * Ω' v₁ v₃)) +
      (∑ i : Fin s, b.coord i (Ω v₂ v₃) * τ (b i * Ω' v₁ v₄)) = 0
    simp_rw [hprod_id, ← map_add]
    rw [galois_omega_wedge_zero v₁ v₂ v₃ v₄, map_zero]
  have hnotKoszulV : ¬ IsKoszulSyzygyOn ωV uV := by
    rintro ⟨α, _, hα⟩
    have hu0_ne : (uV k₀).bilin ≠ 0 := by
      intro h0
      have h := LinearMap.congr_fun (LinearMap.congr_fun h0 ![1, 0, 0, 0]) ![0, 0, 1, 0]
      change τ (b k₀ * Ω' ![1, 0, 0, 0] ![0, 0, 1, 0]) = 0 at h
      have h1 : Ω' ![1, 0, 0, 0] ![0, 0, 1, 0] = 1 := by dsimp only [Ω']; simp
      rw [h1, mul_one] at h
      have h2 : τ (b k₀) = 1 := by simp [τ, b.coord_apply]
      rw [h2] at h
      exact one_ne_zero h
    have hα_ne : (fun j => α k₀ j) ≠ 0 := by
      intro h0
      apply hu0_ne
      rw [hα k₀]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj : α k₀ j = 0 := congrFun h0 j
      rw [hj, zero_smul]
    have hker_mem : (![0, 1, 0, 0] : V) ∈ LinearMap.ker (uV k₀).bilin := by
      refine LinearMap.ext fun y => ?_
      change τ (b k₀ * Ω' ![0, 1, 0, 0] y) = 0
      have h0 : Ω' ![0, 1, 0, 0] y = 0 := by dsimp only [Ω']; simp
      rw [h0, mul_zero, map_zero]
    have hx_ne : (![0, 1, 0, 0] : V) ≠ 0 := fun h0 => by
      have h := congrFun h0 1; simp at h
    have hker_pos : 1 ≤ finrank (ZMod 2) (LinearMap.ker (uV k₀).bilin) := by
      have hne_bot : LinearMap.ker (uV k₀).bilin ≠ ⊥ := fun hbot => by
        rw [hbot, Submodule.mem_bot] at hker_mem; exact hx_ne hker_mem
      have h0 : finrank (ZMod 2) (LinearMap.ker (uV k₀).bilin) ≠ 0 := fun hz =>
        hne_bot (Submodule.finrank_eq_zero.mp hz)
      omega
    have hrn := LinearMap.finrank_range_add_finrank_ker (uV k₀).bilin
    have hrg_eq : finrank (ZMod 2) (LinearMap.range (uV k₀).bilin) = 4 * s := by
      rw [hα k₀]; exact hrkV (fun j => α k₀ j) hα_ne
    rw [hrg_eq, hV_dim] at hrn
    omega
  exact ⟨ωV, uV, hrkV, hsyzV, hnotKoszulV⟩

/-- Transport a coordinate-free full-rank non-Koszul obstruction along a linear equivalence
`eV : V ≃ₗ[ZMod 2] (Fin N → ZMod 2)` into matrix coordinates `Alt2Form N`. -/
private lemma transport_alt2Form_obstruction
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    {N s : ℕ} (eV : V ≃ₗ[ZMod 2] (Fin N → ZMod 2))
    (ωV uV : Fin s → Alt2FormOn V)
    (hrkV : ∀ c : Fin s → ZMod 2, c ≠ 0 →
      finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ωV i).bilin)) = N)
    (hsyzV : IsFourFormSyzygyOn ωV uV)
    (hnotKoszulV : ¬ IsKoszulSyzygyOn ωV uV) :
    ∃ (ω u : Fin s → Alt2Form N),
      (∀ c : Fin s → ZMod 2, c ≠ 0 →
        finrank (ZMod 2) (LinearMap.range (Matrix.toLin' (∑ i : Fin s, c i • (ω i).mat))) = N) ∧
      IsFourFormSyzygy ω u ∧
      ¬ IsKoszulSyzygy ω u := by
  have hV_dim : finrank (ZMod 2) V = N := by
    rw [eV.finrank_eq, Module.finrank_fin_fun]
  let transport : Alt2FormOn V → Alt2FormOn (Fin N → ZMod 2) := fun F =>
    { bilin :=
        { toFun := fun x => (F.bilin (eV.symm x)).comp eV.symm.toLinearMap
          map_add' := fun _ _ => LinearMap.ext fun _ => by simp [map_add]
          map_smul' := fun _ _ => LinearMap.ext fun _ => by simp [map_smul] }
      alt := fun x => F.alt (eV.symm x) }
  let ωOn : Fin s → Alt2FormOn (Fin N → ZMod 2) := fun i => transport (ωV i)
  let uOn : Fin s → Alt2FormOn (Fin N → ZMod 2) := fun i => transport (uV i)
  let ω : Fin s → Alt2Form N := fun i => Alt2Form.ofAlt2FormOn (ωOn i)
  let u : Fin s → Alt2Form N := fun i => Alt2Form.ofAlt2FormOn (uOn i)
  have hω_bilin : ∀ i, (ω i).toBilin = (ωOn i).bilin := fun i => Alt2Form.ofAlt2FormOn_toBilin (ωOn i)
  have hu_bilin : ∀ i, (u i).toBilin = (uOn i).bilin := fun i => Alt2Form.ofAlt2FormOn_toBilin (uOn i)
  refine ⟨ω, u, ?_, ?_, ?_⟩
  · intro c hc
    rw [← finrank_range_sum_toBilin ω c]
    have hsum_eq : (∑ i : Fin s, c i • (ω i).toBilin) = ∑ i : Fin s, c i • (ωOn i).bilin :=
      Finset.sum_congr rfl fun i _ => by rw [hω_bilin i]
    rw [hsum_eq]
    let B_V : V →ₗ[ZMod 2] (V →ₗ[ZMod 2] ZMod 2) := ∑ i : Fin s, c i • (ωV i).bilin
    let B_F : (Fin N → ZMod 2) →ₗ[ZMod 2] ((Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2) :=
      ∑ i : Fin s, c i • (ωOn i).bilin
    have hB_eq : ∀ x y, B_F x y = B_V (eV.symm x) (eV.symm y) := fun x y => by
      change ((∑ i : Fin s, c i • (ωOn i).bilin) x) y =
        ((∑ i : Fin s, c i • (ωV i).bilin) (eV.symm x)) (eV.symm y)
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      rfl
    have hkerV : LinearMap.ker B_V = ⊥ := by
      have hrn := LinearMap.finrank_range_add_finrank_ker B_V
      have hrg : finrank (ZMod 2) (LinearMap.range B_V) = N := hrkV c hc
      rw [hrg, hV_dim] at hrn
      exact Submodule.finrank_eq_zero.mp (by omega)
    have hkerF : LinearMap.ker B_F = ⊥ := by
      rw [eq_bot_iff]; intro x hx
      rw [Submodule.mem_bot]
      have hBV0 : B_V (eV.symm x) = 0 := LinearMap.ext fun y => by
        have h := LinearMap.congr_fun hx (eV y)
        rw [hB_eq, eV.symm_apply_apply] at h; exact h
      have hmem : eV.symm x ∈ LinearMap.ker B_V := hBV0
      rw [hkerV, Submodule.mem_bot] at hmem
      have h2 := congrArg eV hmem
      rw [eV.apply_symm_apply, map_zero] at h2
      exact h2
    have hrnF := LinearMap.finrank_range_add_finrank_ker B_F
    rw [hkerF, finrank_bot, add_zero, Module.finrank_fin_fun] at hrnF
    exact hrnF
  · rw [isFourFormSyzygy_iff_on]
    intro v₁ v₂ v₃ v₄
    change ∑ i : Fin s, wedge22EvalBilin (ω i).toBilin (u i).toBilin v₁ v₂ v₃ v₄ = 0
    simp_rw [hω_bilin, hu_bilin]
    exact hsyzV (eV.symm v₁) (eV.symm v₂) (eV.symm v₃) (eV.symm v₄)
  · rw [isKoszulSyzygy_iff_on]
    rintro ⟨α, hsymm, hα⟩
    apply hnotKoszulV
    refine ⟨α, hsymm, fun i => LinearMap.ext fun x => LinearMap.ext fun y => ?_⟩
    have h := LinearMap.congr_fun (LinearMap.congr_fun (hα i) (eV x)) (eV y)
    change (u i).toBilin (eV x) (eV y) = (∑ j : Fin s, α i j • (ω j).toBilin) (eV x) (eV y) at h
    rw [hu_bilin] at h
    have hL : (uOn i).bilin (eV x) (eV y) = (uV i).bilin x y := by
      change (uV i).bilin (eV.symm (eV x)) (eV.symm (eV y)) = (uV i).bilin x y
      rw [eV.symm_apply_apply, eV.symm_apply_apply]
    have hR : (∑ j : Fin s, α i j • (ω j).toBilin) (eV x) (eV y) =
        (∑ j : Fin s, α i j • (ωV j).bilin) x y := by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hω_bilin j]
      change α i j * (ωV j).bilin (eV.symm (eV x)) (eV.symm (eV y)) = α i j * (ωV j).bilin x y
      rw [eV.symm_apply_apply, eV.symm_apply_apply]
    rw [← hL, ← hR]; exact h

/-- **`[FLAGSHIP SHARPNESS — UNIVERSAL GALOIS OBSTRUCTION FAMILY 𝔽_{2^s}^4]`:**
For **EVERY** `s ≥ 1`, over `GaloisField 2 s`, there exist `ω, u : Fin s → Alt2Form (4 * s)` such that:
1. EVERY nonzero `𝔽₂`-linear combination `∑ i, c i • ω i` has full symplectic rank **`4 * s`**,
2. `IsFourFormSyzygy ω u` holds,
3. `¬ IsKoszulSyzygy ω u` holds!

Combined with `exterior_4form_koszul_rigidity_general_s`, this proves that **`4s + 2` is the
exact pointwise-sharp threshold for EVERY `s ≥ 1`**! -/
theorem galois_obstruction_family_general_s (s : ℕ) (hs : 1 ≤ s) :
    ∃ (ω u : Fin s → Alt2Form (4 * s)),
      (∀ c : Fin s → ZMod 2, c ≠ 0 →
        finrank (ZMod 2) (LinearMap.range (Matrix.toLin' (∑ i : Fin s, c i • (ω i).mat))) = 4 * s) ∧
      IsFourFormSyzygy ω u ∧
      ¬ IsKoszulSyzygy ω u := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hK_dim : finrank (ZMod 2) (GaloisField 2 s) = s := GaloisField.finrank 2 (by omega)
  have hV_dim : finrank (ZMod 2) (Fin 4 → GaloisField 2 s) = 4 * s := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, hK_dim]
  obtain ⟨ωV, uV, hrkV, hsyzV, hnkV⟩ :=
    galois_obstruction_on_field_space (GaloisField 2 s) s hs hK_dim
  exact transport_alt2Form_obstruction (finEquivOfFinrankEq hV_dim) ωV uV hrkV hsyzV hnkV

/-- **`[SHARP s = 1 COUNTEREXAMPLE AT RANK 4 (𝔽₂^4)]`:** -/
theorem s1_f2_4_counterexample_rank4 :
    ∃ (ω u : Alt2Form 4),
      ω.sympRank = 4 ∧
      IsFourFormSyzygy ![ω] ![u] ∧
      ¬ IsKoszulSyzygy ![ω] ![u] := by
  obtain ⟨ωf, uf, hrk, hsyz, hnk⟩ := galois_obstruction_family_general_s 1 (le_refl 1)
  have hω : ωf = ![ωf 0] := funext fun i => by fin_cases i; rfl
  have hu : uf = ![uf 0] := funext fun i => by fin_cases i; rfl
  refine ⟨ωf 0, uf 0, ?_, ?_, ?_⟩
  · have h := hrk (fun _ => 1) (fun h0 => by have := congrFun h0 0; simp at this)
    have hmat : (∑ i : Fin 1, (1 : ZMod 2) • (ωf i).mat) = (ωf 0).mat := by
      rw [Fin.sum_univ_one]; simp
    rw [hmat] at h; exact h
  · rwa [← hω, ← hu]
  · rwa [← hω, ← hu]

/-- **`[SHARP s = 2 COUNTEREXAMPLE AT RANK 8 (𝔽₄^4, B2.2a)]`:**
Exact sharpness witness for `s = 2` Exterior 4-Form Koszul Rigidity at `min_rank = 8`. -/
theorem s2_f4_4_counterexample_rank8 :
    ∃ (ω₁ ω₂ u v : Alt2Form 8),
      ω₁.sympRank = 8 ∧ ω₂.sympRank = 8 ∧
      (Alt2Form.add ω₁ ω₂).sympRank = 8 ∧
      IsFourFormSyzygy ![ω₁, ω₂] ![u, v] ∧
      ¬ IsKoszulSyzygy ![ω₁, ω₂] ![u, v] := by
  obtain ⟨ωf, uf, hrk, hsyz, hnk⟩ := galois_obstruction_family_general_s 2 (by omega)
  have hω : ωf = ![ωf 0, ωf 1] := funext fun i => by fin_cases i <;> rfl
  have hu : uf = ![uf 0, uf 1] := funext fun i => by fin_cases i <;> rfl
  refine ⟨ωf 0, ωf 1, uf 0, uf 1, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hrk (![1, 0] : Fin 2 → ZMod 2) (fun h0 => by have := congrFun h0 0; simp at this)
    have hmat : (∑ i : Fin 2, (![1, 0] : Fin 2 → ZMod 2) i • (ωf i).mat) = (ωf 0).mat := by
      rw [Fin.sum_univ_two]; simp
    rw [hmat] at h; exact h
  · have h := hrk (![0, 1] : Fin 2 → ZMod 2) (fun h0 => by have := congrFun h0 1; simp at this)
    have hmat : (∑ i : Fin 2, (![0, 1] : Fin 2 → ZMod 2) i • (ωf i).mat) = (ωf 1).mat := by
      rw [Fin.sum_univ_two]; simp
    rw [hmat] at h; exact h
  · have h := hrk (![1, 1] : Fin 2 → ZMod 2) (fun h0 => by have := congrFun h0 0; simp at this)
    have hmat : (∑ i : Fin 2, (![1, 1] : Fin 2 → ZMod 2) i • (ωf i).mat) = (Alt2Form.add (ωf 0) (ωf 1)).mat := by
      rw [Fin.sum_univ_two]; simp [Alt2Form.add]
    rw [hmat] at h; exact h
  · rwa [← hω, ← hu]
  · rwa [← hω, ← hu]

/-- **`[SHARP s = 3 COUNTEREXAMPLE AT RANK 12 (𝔽₈^4)]`:** -/
theorem s3_f8_4_counterexample_rank12 :
    ∃ (ω u : Fin 3 → Alt2Form 12),
      (∀ c : Fin 3 → ZMod 2, c ≠ 0 →
        finrank (ZMod 2) (LinearMap.range (Matrix.toLin' (∑ i : Fin 3, c i • (ω i).mat))) = 12) ∧
      IsFourFormSyzygy ω u ∧
      ¬ IsKoszulSyzygy ω u :=
  galois_obstruction_family_general_s 3 (by omega)

/-- **`[EXACT POINTWISE-SHARP DICHOTOMY FOR EVERY s ≥ 1]`:**
1. Above threshold (`min_rank ≥ 4s + 2`): EVERY 4-form syzygy is Koszul-trivial!
2. At threshold (`min_rank = 4s`): `𝔽_{2^s}^4 ≅ 𝔽₂^{4s}` exhibits a non-Koszul 4-form syzygy! -/
theorem exterior_4form_koszul_threshold_exact_dichotomy (s : ℕ) (hs : 1 ≤ s) :
    (∀ {N : ℕ} (ω u : Fin s → Alt2Form N),
      (∀ c : Fin s → ZMod 2, c ≠ 0 →
        4 * s + 2 ≤ finrank (ZMod 2)
          (LinearMap.range (Matrix.toLin' (∑ i : Fin s, c i • (ω i).mat)))) →
      IsFourFormSyzygy ω u → IsKoszulSyzygy ω u) ∧
    (∃ (ω u : Fin s → Alt2Form (4 * s)),
      (∀ c : Fin s → ZMod 2, c ≠ 0 →
        finrank (ZMod 2) (LinearMap.range (Matrix.toLin' (∑ i : Fin s, c i • (ω i).mat))) = 4 * s) ∧
      IsFourFormSyzygy ω u ∧ ¬ IsKoszulSyzygy ω u) :=
  ⟨fun ω u hrk hsyz => exterior_4form_koszul_rigidity_general_s ω u hrk hsyz,
   galois_obstruction_family_general_s s hs⟩

end KoszulRigidityAndGalois


end ExteriorKoszulDeg4.Proofs
