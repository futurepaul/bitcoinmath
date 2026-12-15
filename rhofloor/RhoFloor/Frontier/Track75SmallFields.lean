import RhoFloor.Frontier.Track75EGOW
import RhoFloor.Frontier.Track75Equality
import Mathlib.Tactic.IntervalCases

/-! Results independent of the size of the field. -/
noncomputable section
namespace RhoFloor.Track75
open Module LinearMap
variable {K I J : Type} [Field K] [Fintype J] {m s : ℕ}

private theorem subadditive (A B : Matrix I J K) : (A+B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank,Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

private theorem finite_bound {D : Type} [Fintype D] (M : D → Matrix I J K)
    (hs : ∀ d, (M d).rank ≤ s) : (∑ d, M d).rank ≤ Fintype.card D * s := by
  classical
  rw [← Finset.card_univ]
  generalize (Finset.univ : Finset D) = t
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha,Finset.card_insert_of_notMem ha,add_comm t.card,add_mul,one_mul]
    exact (subadditive _ _).trans (Nat.add_le_add (hs _) ih)

/-- Two basis indices suffice. The third vector is the corresponding tensor slice. -/
theorem slice_bound (L : Tensor3 m K →ₗ[K] Matrix I J K)
    (hs : ∀ u v w, (L (pure3 u v w)).rank ≤ s) (T : Tensor3 m K) :
    (L T).rank ≤ m*m*s := by
  let U := fun p : Fin m × Fin m =>
    pure3 (Pi.single p.1 1) (Pi.single p.2 1) (fun k => T (p.1,p.2,k))
  have e : T = ∑ p, U p := by
    funext ⟨i,j,k⟩
    simp [Finset.sum_apply,Fintype.sum_prod_type,U,pure3,Pi.single_apply,ite_mul]
  rw [e,map_sum]
  simpa using finite_bound (fun p => L (U p)) (s := s) (fun _ => hs _ _ _)

theorem tensor_small (hm : m ≤ 5) (L : Tensor3 m K →ₗ[K] Matrix I J K)
    (hs : ∀ u v w, (L (pure3 u v w)).rank ≤ s) (T : Tensor3 m K) :
    (L T).rank ≤ (6*m-4)*s :=
  (slice_bound L hs T).trans (Nat.mul_le_mul_right _ (by interval_cases m <;> decide))

def amplified : (Fin 4 → ZMod 2) →ₗ[ZMod 2] Matrix (Fin 5) (Fin 5) (ZMod 2) :=
  { toFun := fun x => (x 1 - x 2) • 1
    map_add' := by intros; simp [add_sub_add_comm, add_smul]
    map_smul' := by intros; simp [mul_sub,smul_smul] }

theorem positive_counterexample :
    (∀ u v, (amplified (binaryCube u v)).rank ≤ 1) ∧
    (amplified ![0,1,0,0]).rank > 2*2*1 := by
  have h : ∀ u v, binaryCube u v 1 - binaryCube u v 2 = 0 := by decide
  constructor
  · intro u v
    simp [amplified,h]
  · simp [amplified]

theorem equality_singular (h2 : (2 : K) ≠ 0) (k : ℕ) (hk : 1 + (2 : K)^k = 0) :
    (inverseTable k K).rank = 2^k - 1 := by
  let w : Bits k → K := fun _ => 1
  let U := Matrix.replicateCol Unit w
  let V := Matrix.replicateRow Unit (-w)
  have e : (2 : K) • inverseTable k K + U * V = 1 := by
    ext i j
    simp [inverseTable, bool_input, Matrix.one_apply, Matrix.mul_apply,U,V,w]
    split <;> field_simp <;> ring
  have b := subadditive ((2 : K) • inverseTable k K) (U * V)
  rw [e,Matrix.rank_one,Matrix.rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero h2)] at b
  have u : (U*V).rank ≤ 1 := (Matrix.rank_mul_le_left _ _).trans (by
    simpa using U.rank_le_card_width)
  have z : (inverseTable k K).det = 0 := by rw [inverse_det h2,hk,mul_zero]
  have ne : (inverseTable k K).rank ≠ Fintype.card (Bits k) := by
    intro h
    have unit := Matrix.mulVec_surjective_iff_isUnit.mp
      (Matrix.mulVec_surjective_iff_rank_eq_card.mpr h)
    rw [Matrix.isUnit_iff_isUnit_det,z] at unit
    exact not_isUnit_zero unit
  have h := (inverseTable k K).rank_le_card_width
  simp [Bits] at ne h b
  omega

end RhoFloor.Track75
