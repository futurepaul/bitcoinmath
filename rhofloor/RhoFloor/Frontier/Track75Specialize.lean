import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Module
import Mathlib.Tactic.ComputeDegree
import Mathlib.Algebra.Polynomial.BigOperators

/-! A highest-rank specialization argument for cubic arcs. -/
noncomputable section
namespace RhoFloor.Track75
open LinearMap Module Polynomial

variable {K E F I : Type} [Field K]
  [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]

/-- The determinant of an augmented cubic arc, multiplied by X, has degree at most
three times the augmented rank plus one. -/
def ArcSize (K : Type) (s : ℕ) : Prop := ↑(3*(s+1)+1 : ℕ) < Cardinal.mk K

omit [Field K] in
theorem infinite_size [Infinite K] (s : ℕ) : ArcSize K s :=
  Cardinal.natCast_lt_aleph0.trans_le (Cardinal.aleph0_le_mk K)

omit [Field K] in
theorem smaller_size {r s : ℕ} (h : ArcSize K s) (e : r ≤ s) : ArcSize K r :=
  lt_of_le_of_lt (Nat.cast_le.mpr (by omega)) h

theorem independent_arc [Fintype I]
    (size : ↑(3*Fintype.card I+1 : ℕ) < Cardinal.mk K) (a b c d : I → F) (ha : LinearIndependent K a) :
    ∃ t : K, t ≠ 0 ∧ LinearIndependent K
      (fun i => a i + t • b i + t^2 • c i + t^3 • d i) := by
  classical
  obtain ⟨g,hg⟩ := (Fintype.linearCombination K a).exists_leftInverse_of_injective
    (ker_eq_bot.mpr (linearIndependent_iff_injective_fintypeLinearCombination.mp ha))
  have ga (j : I) : g (a j) = Pi.single j 1 := by
    simpa only [comp_apply, Fintype.linearCombination_apply_single, one_smul, id_apply]
      using LinearMap.congr_fun hg (Pi.single j 1)
  let P : Matrix I I K[X] := Matrix.of fun i j =>
    C (g (a j) i) + X * C (g (b j) i) + X^2 * C (g (c j) i) + X^3 * C (g (d j) i)
  have p0 : (evalRingHom (0 : K)).mapMatrix P = 1 := by
    ext i j
    by_cases h : i = j <;> simp [P, ga, Pi.single_apply, Matrix.one_apply, h]
  have nz : P.det ≠ 0 := by
    intro h
    have e := (evalRingHom (0 : K)).map_det P
    rw [p0,h,map_zero,Matrix.det_one] at e
    exact zero_ne_one e
  have deg : P.det.natDegree ≤ 3*Fintype.card I := by
    rw [Matrix.det_apply]
    refine natDegree_sum_le_of_forall_le _ _ fun σ _ =>
      (natDegree_smul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
    calc
      _ ≤ ∑ _ : I, (3 : ℕ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        simp only [P, Matrix.of_apply]
        compute_degree
      _ = _ := by simp [mul_comm]
  have bound : (P.det * X).natDegree ≤ 3*Fintype.card I + 1 :=
    natDegree_mul_le.trans (Nat.add_le_add deg natDegree_X.le)
  obtain ⟨t,ht'⟩ := exists_eval_ne_zero_of_natDegree_lt_card (P.det * X)
    (mul_ne_zero nz X_ne_zero) ((Nat.cast_le.mpr bound).trans_lt size)
  rw [eval_mul,eval_X] at ht'
  obtain ⟨he,ht⟩ := mul_ne_zero_iff.mp ht'
  refine ⟨t,ht, LinearIndependent.of_comp g ?_⟩
  change evalRingHom t P.det ≠ 0 at he
  rw [RingHom.map_det] at he
  convert Matrix.linearIndependent_cols_of_det_ne_zero he using 1
  ext i j
  simp [P, Matrix.col]
  ring

variable [FiniteDimensional K F]

def arc (A B C D : E →ₗ[K] F) (t : K) : E →ₗ[K] F :=
  A + t • B + t^2 • C + t^3 • D

/-- A polynomial section of the varying range specializes into the maximal range. -/
theorem specialize_range {A B C D : E →ₗ[K] F}
    (size : ArcSize K (finrank K (range A)))
    (hr : ∀ t, finrank K (range (arc A B C D t)) ≤ finrank K (range A))
    (a b c d : F)
    (h : ∀ t : K, t ≠ 0 → a + t • b + t^2 • c + t^3 • d ∈ range (arc A B C D t)) :
    a ∈ range A := by
  classical
  by_contra bad
  let e := finBasis K (range A)
  choose x hx using fun i => (e i).property
  have li : LinearIndependent K (fun i => A (x i)) := by
    simp_rw [hx]
    exact e.linearIndependent.map' (range A).subtype (Submodule.ker_subtype _)
  have no : a ∉ Submodule.span K (Set.range fun i => A (x i)) :=
    fun ha => bad (Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact ⟨_,rfl⟩) ha)
  obtain ⟨t,ht,hli⟩ := independent_arc (by simpa [ArcSize] using size)
    (fun o => Option.casesOn' o a (fun i => A (x i)))
    (fun o => Option.casesOn' o b (fun i => B (x i)))
    (fun o => Option.casesOn' o c (fun i => C (x i)))
    (fun o => Option.casesOn' o d (fun i => D (x i)))
    (linearIndependent_option'.mpr ⟨li,no⟩)
  let v : Option (Fin (finrank K (range A))) → range (arc A B C D t)
    | none => ⟨_, h t ht⟩
    | some i => (arc A B C D t).rangeRestrict (x i)
  have hv : LinearIndependent K v := by
    apply LinearIndependent.of_comp (range (arc A B C D t)).subtype
    convert hli using 1
    funext o
    cases o <;> rfl
  have card := hv.fintype_card_le_finrank.trans (hr t)
  simp at card

theorem tangent_range {A B C D : E →ₗ[K] F}
    (size : ArcSize K (finrank K (range A)))
    (hr : ∀ t, finrank K (range (arc A B C D t)) ≤ finrank K (range A))
    {x : E} (hx : A x = 0) : B x ∈ range A := by
  apply specialize_range size hr (B x) (C x) (D x) 0
  intro t ht
  rw [smul_zero,add_zero, ← Submodule.smul_mem_iff _ ht]
  refine ⟨x,?_⟩
  simp only [arc, LinearMap.add_apply, LinearMap.smul_apply, hx]
  module

theorem cubic_range {A B C D : E →ₗ[K] F}
    (size : ArcSize K (finrank K (range A)))
    (hr : ∀ t, finrank K (range (arc A B C D t)) ≤ finrank K (range A))
    {x : E} (hx : A x = 0) (hb : B x = 0) :
    D x ∈ range A ⊔ range B := by
  have hc : C x ∈ range A := by
    apply specialize_range size hr (C x) (D x) 0 0
    intro t ht
    rw [← Submodule.smul_mem_iff _ (pow_ne_zero 2 ht)]
    refine ⟨x,?_⟩
    simp only [arc, LinearMap.add_apply, LinearMap.smul_apply, hx,hb]
    module
  obtain ⟨y,hy⟩ := hc
  have hd : D x - B y ∈ range A := by
    apply specialize_range size hr (D x - B y) (-C y) (-D y) 0
    intro t ht
    rw [← Submodule.smul_mem_iff _ (pow_ne_zero 3 ht)]
    refine ⟨x - t^2 • y,?_⟩
    simp only [arc, LinearMap.add_apply, LinearMap.smul_apply, map_sub, map_smul, hy,hx,hb]
    module
  exact Submodule.mem_sup.mpr ⟨_,hd,B y,⟨y,rfl⟩,sub_add_cancel _ _⟩

end RhoFloor.Track75
