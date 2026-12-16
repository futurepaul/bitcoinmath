module
public import RhoFloor.Frontier.Track103Backward
public import RhoFloor.Frontier.Track104Isolation
public import RhoFloor.Frontier.Track105Degree

@[expose] public section
noncomputable section
namespace RhoFloor.Track106
open Finset Real

open scoped Classical
variable {V Z W : Type} [Fintype V] [Fintype Z]

theorem constant_pullback (row f : Z → ℝ) (e : V → V) (r : ℝ) (hr : 0 < r) :
    let A := fun (_ : V) z => row z
    let F := fun v => ∑ z, A v z * f z
    (∑ v, |F v - F (e v)| ^ r) = 0 := by
  simp [zero_rpow hr.ne']

theorem split_equality :
    ¬ ∃ f g : Bool → ℝ, ∀ x y, f x * g y = if x = y then 1 else 0 := by
  rintro ⟨f,g,h⟩
  have e : (f true*g true)*(f false*g false) = (f true*g false)*(f false*g true) := by ring
  simp [h] at e

theorem column_product (A : V → Z → ℝ) (B : Z → W → ℝ) (w : W)
    (pos : ∀ z, 0 ≤ B z w) {k s : ℝ}
    (ha : ∀ z, ∑ v, A v z ≤ k) (hk : 0 ≤ k) (hb : ∑ z, B z w ≤ s) :
    (∑ v, ∑ z, A v z * B z w) ≤ k*s := by
  rw [sum_comm]
  exact (sum_le_sum (g := fun z => k * B z w) (fun z _ => by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (ha z) (pos z))).trans
    (by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hb hk)

theorem support_product [DecidableEq V] (A : V → Z → ℝ) (b : Z → ℝ) {k s : ℕ}
    (ha : ∀ z, #{v | A v z ≠ 0} ≤ k) (hb : #{z | b z ≠ 0} ≤ s) :
    #{v | (∑ z, A v z*b z) ≠ 0} ≤ s*k := by
  let T := univ.filter fun z => b z ≠ 0
  have sub : univ.filter (fun v => (∑ z, A v z*b z) ≠ 0) ⊆
      T.biUnion (fun z => univ.filter fun v => A v z ≠ 0) := by
    intro v hv
    obtain ⟨z,_,hz⟩ := exists_ne_zero_of_sum_ne_zero (mem_filter.mp hv).2
    simp only [mem_biUnion,T,mem_filter,mem_univ,true_and]
    exact ⟨z,right_ne_zero_of_mul hz,left_ne_zero_of_mul hz⟩
  exact (card_le_card sub).trans (card_biUnion_le.trans ((sum_le_sum fun z _ => ha z).trans
    (by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right k hb)))

theorem threshold_cap (a : V → ℝ) (ha : ∀ v, 0 ≤ a v) {k t : ℝ}
    (cap : ∑ v, a v ≤ k) :
    (#{v | t < a v} : ℝ)*t ≤ k := by
  have h := sum_le_sum (s := {v | t < a v}) fun v hv => (mem_filter.mp hv).2.le
  rw [sum_const,nsmul_eq_mul] at h
  exact h.trans ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => ha i)).trans cap)

theorem threshold_retains (a : Z → ℝ) (total : ∑ z, a z = 1) {t : ℝ} (ht : 0 ≤ t)
    (small : (#{z | a z ≠ 0} : ℝ)*t ≤ 1/2) :
    1/2 ≤ ∑ z, max (a z - t) 0 := by
  have h : ∑ z, (a z - max (a z - t) 0) ≤ ∑ z, if a z ≠ 0 then t else 0 := by
    refine sum_le_sum fun i _ => ?_
    split <;> grind
  rw [sum_sub_distrib,total,← sum_filter,sum_const,nsmul_eq_mul] at h
  linarith

theorem entropy_tail (a : Z → ℝ) (ha : ∀ i, 0 ≤ a i) (small : ∀ i, a i ≤ 1)
    {t : ℝ} (_ht : 0 < t) :
    (∑ i ∈ univ.filter (fun i => a i < t), a i) * (-log t) ≤
      ∑ i, a i * (-log (a i)) := by
  rw [sum_mul]
  refine (sum_le_sum (fun i hi => ?_)).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ =>
      mul_nonneg (ha i) (neg_nonneg.mpr (log_nonpos (ha i) (small i)))))
  rcases (ha i).eq_or_lt with h|h
  · simp [← h]
  exact mul_le_mul_of_nonneg_left (neg_le_neg (log_le_log h (mem_filter.mp hi).2.le)) h.le

theorem half_threshold (a : Z → ℝ) (total : ∑ z, a z = 1) (t : ℝ) :
    1 - (∑ i ∈ univ.filter (fun i => a i < t), a i) ≤ 2 * ∑ i, max (a i-t/2) 0 := by
  rw [← total,sum_filter,← sum_sub_distrib,mul_sum]
  exact sum_le_sum fun i _ => by split <;> grind

def twoGroups (v : Bool × Fin 26) (z : Bool × Fin 13) : ℚ :=
  if v.1 = z.1 then 1/13 else 0

theorem split_witness :
    (∀ v, ∑ z, twoGroups v z = 1) ∧ (∀ z, ∑ v, twoGroups v z = 2) ∧
    (∀ z, #{v | twoGroups v z ≠ 0} = 26) ∧
    twoGroups (true,0) (true,0) ≠ twoGroups (false,0) (true,0) := by
  refine ⟨?_,?_,?_,by norm_num [twoGroups]⟩
  · rintro ⟨a,b⟩; cases a <;> norm_num [Fintype.sum_prod_type,twoGroups]
  · rintro ⟨a,b⟩; cases a <;> norm_num [Fintype.sum_prod_type,twoGroups]
  rintro ⟨a,b⟩; rw [card_filter,Fintype.sum_prod_type]; cases a <;> norm_num [twoGroups]

-- Inclusion moments for a uniformly random 26-subset of 52.
theorem group_variance (y : V → ℝ) (center : ∑ i, y i = 0) :
    (∑ i, ∑ j, (if i = j then (1:ℝ)/2 else 25/102) * y i * y j) / 26^2 =
      (∑ i, y i^2)/52/51 := by
  classical
  have h (i j : V) : (if i = j then (1:ℝ)/2 else 25/102) * y i * y j =
      (if j = i then (13:ℝ)/51 * y i^2 else 0) + 25/102*y i*y j := by
    by_cases e : i = j <;> simp [e,Ne.symm]; ring
  simp_rw [h,sum_add_distrib,← mul_sum,center]
  simp only [sum_ite_eq',mem_univ,ite_true,mul_zero,sum_const_zero,add_zero,← mul_sum]
  ring

theorem sharp_factor (input child variance : ℝ)
    (edge : input ≤ 4*variance/51) (pairs : child = 2*variance) :
    input ≤ 2/51*child ∧ 2*(2/51:ℝ) < (1-1/2)^2 := by
  constructor <;> linarith

end RhoFloor.Track106
