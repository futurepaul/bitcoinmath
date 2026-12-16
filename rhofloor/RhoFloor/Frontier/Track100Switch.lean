module

public import Mathlib.Tactic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section
noncomputable section
open Finset Module
namespace RhoFloor.Track100

variable {K I J : Type} [Field K] [CharP K 2] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem switch_cancel (f : (I → Bool) → K) (i : I)
    (free : ∀ x y, (∀ j, j ≠ i → x j = y j) → f x = f y) :
    ∑ x, f x = 0 := by
  classical
  let flip (x : I → Bool) := Function.update x i (!(x i))
  refine sum_involution (fun x _ => flip x) ?_ ?_ (by simp) ?_
  · intro x _
    have eq : f x = f (flip x) := free x _ fun j hj => (Function.update_of_ne hj _ _).symm
    rw [← eq,CharTwo.add_self_eq_zero]
  · intro x _ _ h
    have e := congrFun h i
    simp [flip] at e
  intro x _
  ext j
  by_cases hj : j = i <;> simp [flip,hj]

omit [CharP K 2] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
def switchValue (c : J → K) (A : Matrix I J K) (x : I → Bool) (j : J) :
    Option I → K := fun s => s.elim (c j) fun i => if x i then A i j else 0

omit [CharP K 2] in
theorem switch_expand (c : J → K) (A : Matrix I J K) :
    (∑ x : I → Bool, ∏ j, (c j + ∑ i, if x i then A i j else 0)) =
      ∑ f : J → Option I, ∑ x, ∏ j, switchValue c A x j (f j) := by
  classical
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← Fintype.prod_sum (switchValue c A x)]
  simp [Fintype.sum_option,switchValue]

omit [DecidableEq J] in
private theorem covers (c : J → K) (A : Matrix I J K) (f : J → Option I)
    (nz : ∑ x, ∏ j, switchValue c A x j (f j) ≠ 0) :
    ∃ g : I → J, Function.Injective g ∧ ∀ i, f (g i) = some i ∧ A i (g i) ≠ 0 := by
  classical
  have pick (i : I) : ∃ j, f j = some i ∧ A i j ≠ 0 := by
    by_contra! h
    apply nz
    apply switch_cancel _ i
    intro x y e
    apply prod_congr rfl
    intro j _
    cases eq : f j with
    | none => rfl
    | some a =>
      by_cases ha : a = i
      · subst a; simp [switchValue,h j eq]
      simp [switchValue,e _ ha]
  choose g hg using pick
  refine ⟨g,?_,hg⟩
  intro a b e
  exact Option.some.inj ((hg a).1.symm.trans (e ▸ (hg b).1))

theorem switch_capacity (c : J → K) (A : Matrix I J K) (w : I → ℝ) (v : J → ℝ)
    (pos : ∀ j, 0 ≤ v j) (cross : ∀ i j, A i j ≠ 0 → w i ≤ v j)
    (gap : ∑ j, v j < ∑ i, w i) :
    (∑ x : I → Bool, ∏ j, (c j + ∑ i, if x i then A i j else 0)) = 0 := by
  classical
  rw [switch_expand]
  apply sum_eq_zero
  intro f _
  by_contra h
  obtain ⟨g,hi,hg⟩ := covers c A f h
  apply gap.not_ge
  calc
    _ ≤ ∑ i, v (g i) := sum_le_sum fun i _ => cross _ _ (hg i).2
    _ = ∑ j ∈ univ.image g, v j := (sum_image hi.injOn).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => pos j

theorem switch_det (c : I → K) (A : Matrix I I K) :
    (∑ x : I → Bool, ∏ j, (c j + ∑ i, if x i then A i j else 0)) = A.det := by
  classical
  let emb (σ : Equiv.Perm I) (j : I) := some (σ j)
  have inj : Function.Injective emb := by
    intro σ τ eq
    ext j
    exact Option.some.inj (congrFun eq j)
  rw [switch_expand,Matrix.det_apply]
  trans ∑ f ∈ univ.image emb, ∑ x, ∏ j, switchValue c A x j (f j)
  · symm
    apply sum_subset (subset_univ _)
    intro f _ out
    by_contra hn
    obtain ⟨g,hi,hg⟩ := covers c A f hn
    let e := Equiv.ofBijective g hi.bijective_of_finite
    apply out
    refine mem_image.mpr ⟨e.symm,mem_univ _,?_⟩
    funext j
    have h : f (e (e.symm j)) = some (e.symm j) := (hg _).1
    rw [e.apply_symm_apply] at h
    exact h.symm
  rw [sum_image inj.injOn]
  refine sum_congr rfl fun σ _ => ?_
  rw [sum_eq_single (fun _ => true)]
  · have neg (x : K) : -x = x := neg_eq_iff_add_eq_zero.mpr (CharTwo.add_self_eq_zero _)
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;>
      simp [switchValue,emb,h,Units.smul_def,neg]
  · intro x _ h
    obtain ⟨i,ne⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ (σ.symm i)) (by simpa [switchValue,emb] using
      (show (if x i then A i (σ.symm i) else 0) = 0 by simp [ne]))
  simp

end RhoFloor.Track100
