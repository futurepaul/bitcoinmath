module
public import Mathlib.Algebra.Order.Star.Real
public import RhoFloor.Frontier.Track106Gram
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section
noncomputable section
namespace RhoFloor.Track106
open Finset Real

open Matrix
open scoped Classical
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

def realRows (A : Matrix J I ℤ) : Matrix J I ℝ := A.map (Int.castRingHom ℝ)

theorem gram_denominator [DecidableEq J] (A : Matrix J I ℤ)
    (ind : LinearIndependent ℝ (realRows A).row) :
    0 < (A*Aᵀ).det := by
  have h := (PosDef.mul_conjTranspose_self _ (Matrix.vecMul_injective_iff.mpr ind)).det_pos
  have eq : ((A*Aᵀ).det : ℝ) = (realRows A * (realRows A)ᴴ).det := by
    change Int.castRingHom ℝ _ = _
    rw [RingHom.map_det]
    change ((A*Aᵀ).map (Int.castRingHom ℝ)).det = _
    rw [Matrix.map_mul]
    simp [realRows]
    rfl
  rw [← eq] at h
  exact_mod_cast h

theorem rational_projection [DecidableEq J] (A : Matrix J I ℤ) (d : J → ℤ)
    (ind : LinearIndependent ℝ (realRows A).row) (x : I → ℝ)
    (active : realRows A *ᵥ x = fun j => (d j : ℝ))
    (minimal : ∀ v, realRows A *ᵥ v = 0 → ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      x ⬝ᵥ x ≤ (x - t • v) ⬝ᵥ (x - t • v)) :
    let G := A*Aᵀ
    ∀ i, x i = ((Aᵀ *ᵥ cramer G d) i : ℝ) / G.det := by
  let G := A*Aᵀ
  let σ := Int.castRingHom ℝ
  let y := (G.det:ℝ)⁻¹ • (σ ∘ cramer G d)
  have nz : (G.det:ℝ) ≠ 0 := by exact_mod_cast (gram_denominator A ind).ne'
  have eq : realRows A*(realRows A)ᵀ = G.map σ := by
    unfold G
    rw [Matrix.map_mul]
    rfl
  have solve : (realRows A*(realRows A)ᵀ) *ᵥ y = realRows A *ᵥ x := by
    rw [eq,active]
    unfold y
    rw [mulVec_smul]
    funext j
    rw [Pi.smul_apply,← RingHom.map_mulVec,mulVec_cramer,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
      map_mul]
    change (G.det:ℝ)⁻¹ * ((G.det:ℝ) * (d j:ℝ)) = _
    rw [inv_mul_cancel_left₀ nz]
  have hx := gram_projection _ _ y solve minimal
  dsimp only
  intro i
  rw [hx]
  unfold y
  rw [mulVec_smul,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]
  exact congrArg ((G.det:ℝ)⁻¹ * ·) (σ.map_mulVec Aᵀ (cramer G d) i).symm

omit [Fintype J] in
theorem gram_entries (A : Matrix J I ℤ) (unit : ∀ j i, |A j i| ≤ 1) (j k : J) :
    |(A*Aᵀ) j k| ≤ Fintype.card I := by
  rw [Matrix.mul_apply]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (show ∑ _ : I, (1:ℤ) ≤ Fintype.card I by simp)
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul,Matrix.transpose_apply]
  exact (mul_le_of_le_one_left (abs_nonneg _) (unit j i)).trans (unit k i)

theorem grid_compression (B : Matrix K I ℤ) (d : K → ℤ) (H : ℤ)
    (unit : ∀ j i, |B j i| ≤ 1) (size : (Fintype.card I:ℤ) ≤ H) (rhs : ∀ j, |d j| ≤ H)
    (feasible : ∃ x, ∀ j, realRows B j ⬝ᵥ x ≤ d j) :
    ∃ n ≤ Fintype.card I, ∃ D : ℤ, ∃ P : I → ℤ,
      0 < D ∧ D ≤ n.factorial * H^n ∧
      (∀ i, |P i| ≤ (n:ℤ)*(n.factorial*H^n)) ∧
      ∀ j, realRows B j ⬝ᵥ (fun i => (P i:ℝ)/D) ≤ d j := by
  let S := {x | ∀ j, realRows B j ⬝ᵥ x ≤ (d j:ℝ)}
  have closed : IsClosed S := by
    unfold S
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le (by unfold dotProduct; fun_prop) continuous_const
  obtain ⟨x,hx,hmin⟩ := minimum_point S closed feasible
  let T := {j // realRows B j ⬝ᵥ x = (d j:ℝ)}
  let f := fun j : T => realRows B j.val
  obtain ⟨U,u,inj,span,ind⟩ := exists_linearIndependent' ℝ f
  have : Finite U := Finite.of_injective u inj
  let _ : Fintype U := Fintype.ofFinite U
  let A : Matrix U I ℤ := Matrix.of fun j => B (u j).val
  let b := fun j => d (u j).val
  have li : LinearIndependent ℝ (realRows A).row := ind
  have count : Fintype.card U ≤ Fintype.card I := by
    simpa using li.fintype_card_le_finrank
  have act : realRows A *ᵥ x = fun j => (b j:ℝ) := funext fun j => (u j).property
  have eq := rational_projection A b li x act (by
    intro v hv
    have dir (j : K) (hj : realRows B j ⬝ᵥ x = (d j:ℝ)) : realRows B j ⬝ᵥ v = 0 := by
      have mem : realRows B j ∈ Submodule.span ℝ (Set.range (f ∘ u)) := by
        rw [span]; exact Submodule.subset_span ⟨⟨j,hj⟩,rfl⟩
      generalize realRows B j = w at mem ⊢
      induction mem using Submodule.span_induction with
      | mem z hz => obtain ⟨a,rfl⟩ := hz; exact congrFun hv a
      | zero => exact zero_dotProduct _
      | add a b _ _ ha hb => rw [add_dotProduct,ha,hb,add_zero]
      | smul a b _ hb => rw [smul_dotProduct,hb,smul_zero]
    obtain ⟨t,ht,small,ok⟩ := active_step (realRows B) (fun j => (d j:ℝ)) x v hx dir
    exact ⟨t,ht,small,hmin _ ok⟩)
  have entry (j i) : |A j i| ≤ 1 := unit _ _
  have pos := gram_denominator A li
  obtain ⟨_,det,num⟩ := gram_numerators A b H
    (fun a c => (gram_entries A entry a c).trans size) (fun j => rhs _)
  refine ⟨_,count,_,Aᵀ *ᵥ cramer (A*Aᵀ) b,pos,(le_abs_self _).trans det,?_,?_⟩
  · intro i
    simp only [Matrix.mulVec,dotProduct,transpose_apply]
    apply (abs_sum_le_sum_abs _ _).trans
    rw [← nsmul_eq_mul,← card_univ,← sum_const]
    refine sum_le_sum fun j _ => ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (entry j i)).trans (num j)
  intro j
  rw [← funext eq]
  exact hx j

end RhoFloor.Track106
