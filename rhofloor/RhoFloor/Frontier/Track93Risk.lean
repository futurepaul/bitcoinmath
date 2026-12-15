module

public import RhoFloor.Frontier.Track93Events
public import RhoFloor.Frontier.Track93Table

@[expose] public section
noncomputable section
namespace RhoFloor.Track93
open Track67 Finset Submodule

open scoped Classical
variable {l t : ℕ} {I : Type} [Fintype I]

theorem joint_zeroes (x : I → Cube l) (inj : Function.Injective x)
    (small : Fintype.card I ≤ 2*l^2) (a : I → Fin (l+1)) :
    (avg (fair (Lists l)) fun Q => flag (∀ i, (a i).val + height (values Q (x i)) ≤ l)) =
      ((2:ℝ)^(∑ i, (a i).val))⁻¹ := by
  let f (i : I) (w : Cube l) := flag (height w ≤ l-(a i).val)
  have eq (Q : Lists l) :
      flag (∀ i, (a i).val + height (values Q (x i)) ≤ l) = ∏ i, f i (values Q (x i)) := by
    unfold flag
    split
    next h =>
      symm
      apply prod_eq_one
      intro i _
      have := h i
      exact ite_eq_left (by omega)
    next h =>
      push Not at h
      obtain ⟨i,hi⟩ := h
      exact (prod_eq_zero (mem_univ i) (show f i (values Q (x i)) = 0 from ite_eq_right (by omega))).symm
  simp_rw [eq]
  rw [eval_fair x inj small f,← prod_pow_eq_pow_sum,← prod_inv_distrib]
  apply prod_congr rfl
  intro i _
  unfold f
  rw [height_prob (Nat.sub_le ..)]
  have e := pow_add (2:ℝ) (l-(a i).val) (a i).val
  rw [Nat.sub_add_cancel (Nat.le_of_lt_succ (a i).isLt)] at e
  rw [e]; field_simp

theorem savings_tail (x : I → Cube l) (inj : Function.Injective x)
    (small : Fintype.card I ≤ 2*l^2) (k : ℕ) :
    (avg (fair (Lists l)) fun Q => flag (k ≤ ∑ i, (l-height (values Q (x i))))) ≤
      ((l:ℝ)+1)^Fintype.card I / 2^k := by
  let bad (a : I → Fin (l+1)) (Q : Lists l) :=
    k ≤ ∑ i, (a i).val ∧ ∀ i, (a i).val + height (values Q (x i)) ≤ l
  have risk (a : I → Fin (l+1)) (_ : a ∈ univ) :
      (avg (fair (Lists l)) fun Q => flag (bad a Q)) ≤ ((2:ℝ)^k)⁻¹ := by
    by_cases h : k ≤ ∑ i, (a i).val
    · simp only [bad,h,true_and]
      rw [joint_zeroes x inj small]
      exact (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) h))
    simp [bad,h,flag,avg]
  apply le_trans _ ((union_bound univ bad _ risk).trans (by
    simp [div_eq_mul_inv]))
  apply avg_mono fair_prob
  intro Q
  unfold flag
  split
  next h =>
    let a (i : I) : Fin (l+1) := ⟨l-height (values Q (x i)),by omega⟩
    refine (ite_eq_left (show ∃ a ∈ univ, bad a Q from ⟨a,mem_univ _,h,fun i => ?_⟩)).symm.le
    have e : height (values Q (x i)) ≤ l :=
      score_cap (fun j => (Q j).val) (x i)
    dsimp [a]; omega
  exact flag_pos _

theorem count_mean (hl : 0 < l) (j : ℕ) (hj : j ≤ l) :
    (avg (fair (Lists l)) fun Q =>
      ((univ.filter (fun x => height (values Q x) ≤ j)).card:ℝ)) = 2^j := by
  have eq (Q : Lists l) : ((univ.filter (fun x => height (values Q x) ≤ j)).card:ℝ) =
      ∑ x, flag (height (values Q x) ≤ j) := by
    have e (x : Cube l) : flag (height (values Q x) ≤ j) =
        if height (values Q x) ≤ j then (1:ℝ) else 0 := by
      by_cases h : height (values Q x) ≤ j <;> simp [flag,h]
    simp_rw [e]; rw [sum_boole]
  simp_rw [eq]
  simp only [avg,mul_sum]
  rw [sum_comm]
  have e (x : Cube l) :
      (avg (fair (Lists l)) fun Q => flag (height (values Q x) ≤ j)) = (2:ℝ)^j/2^l :=
    (single_fair hl x (fun w => flag (height w ≤ j))).trans (height_prob hj)
  simp only [avg] at e
  simp_rw [e]
  rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,ZMod.card,nsmul_eq_mul]
  push_cast
  field_simp


end RhoFloor.Track93
