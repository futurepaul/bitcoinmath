module
public import RhoFloor.Frontier.Track115Dispatch

@[expose] public section
namespace RhoFloor.Track115
open Finset Module Track105 Track114
open scoped Classical
noncomputable section

theorem isolated : ∀ a c : Bit, (∑ x : Bit, signBit (a*x+c)) =
    if a = 0 then 2*signBit c else 0 := by unfold Bit; decide +kernel

theorem gaussian_pivot {X : Type} [Fintype X] (A B C : X → Bit) (test : X → Prop)
    [DecidablePred test] :
    (∑ x, ∑ u : Bit, ∑ v : Bit,
      if test x then signBit (u*v+u*A x+v*B x+C x) else 0) =
    2*∑ x, if test x then signBit (C x+A x*B x) else 0 := by
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  by_cases t : test x
  · simp only [t,ite_true,cross_term]
  simp [t]

theorem full_scan {l f q : ℕ} {K : Type} [Fintype K]
    (P : Finset (Cube (l+f))) (e : Cube (l+f) ≃ (Fin q → Bit) × K)
    (z : Cube (l+f) → ℕ)
    (pivot : ∀ x ∈ P, #{i | (e x).1 i = 0} ≤ z x)
    (mass : ∑ x ∈ P, (2:ℝ)^(sigma*z x) ≤ 2^((l:ℝ)+(1+2777/4000)*f))
    (j b : ℕ) (loss : j ≤ b) (high : l+f < 2*q+j) :
    (P.card : ℝ) ≤ (2:ℝ)^(jointBill (l+b) f b+13/4*sigma) := by
  have h := projected_moment P e z pivot (13/4) (5871/10000) (by norm_num) general_moment.le
  apply (holder_clock P z _ _ _ (by norm_num) mass h).trans
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have d := binary_ceiling l f q j b (by positivity) (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast loss)
  have gt : (l:ℝ)+f < 2*q+j := by exact_mod_cast high
  simpa [dispatchCost,not_le.mpr gt] using d

theorem joint_trials (q j M : ℕ) :
    (2:ℝ)^(q+j)*(∑ i ∈ range (q+1), if i < M then (q.choose i:ℝ) else 0) ≤
      2^((q:ℝ)+j+q*(5871/10000)+13/4*sigma*M) := by
  apply (mul_le_mul_of_nonneg_left
    (rare_cost q M (13/4) (5871/10000) (by norm_num) general_moment.le) (by positivity)).trans
  rw [← Real.rpow_natCast,← Real.rpow_add (by norm_num)]
  exact le_of_eq (by congr 1; push_cast; ring)

theorem split_domains {X : Type} [Fintype X] (z : X → ℕ) (cut : ℕ) (cost : X → ℤ) :
    (∑ x with z x < cut, cost x) + (∑ x with cut ≤ z x, cost x) = ∑ x, cost x := by
  simpa using sum_filter_add_sum_filter_not univ (fun x => z x < cut) cost

theorem prune_sound (z rem final cut : ℕ) (reachable : final ≤ z+rem)
    (discard : z+rem < cut) : final < cut := by omega

theorem all_skipped (b : ℝ) : jointBill b 0 b = gain*b := by
  unfold jointBill discount
  ring

theorem exact_work (s : ℕ) (tree : HistoryTree) (work overhead : ℝ)
    (poly : 0 ≤ overhead) (ledger : work ≤ overhead * total (best s) tree 0 0 0) :
    work ≤ overhead * (2:ℝ)^(19993991891/20000000000*(s:ℝ)) :=
  ledger.trans (mul_le_mul_of_nonneg_left (translated_clock s tree) poly)

end
end RhoFloor.Track115
