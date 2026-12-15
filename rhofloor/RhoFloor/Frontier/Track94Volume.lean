module

public import RhoFloor.Frontier.Track94Entropy

@[expose] public section
noncomputable section
namespace RhoFloor.Track94
open Track67 Finset
open scoped Classical

open Real

def pointMass (x : ℝ) (n i : ℕ) := x^i*(1-x)^(n-i)

private theorem log_mass {x : ℝ} {i n : ℕ} (p : 0 < x) (q : x < 1) (hi : i ≤ n) :
    log (pointMass x n i) = -n*binEntropy x +
      (i-n*x)*(log x-log (1-x)) := by
  rw [pointMass,Real.log_mul (by positivity) (pow_ne_zero _ (sub_pos.mpr q).ne'),
    log_pow,log_pow,Nat.cast_sub hi,binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog_def]
  ring

private theorem total_mass {x : ℝ} {n : ℕ} :
    ∑ i ∈ range (n+1), pointMass x n i*n.choose i = 1 := by
  unfold pointMass
  rw [← add_pow,add_sub_cancel,one_pow]

/-- A joint cutoff. Spending less on the prefix allows more on the suffix.
The likelihood comparison accounts for this trade. -/
theorem split_volume {x y : ℝ} {n m : ℕ} (px : 0 < x) (order : x ≤ y) (py : y ≤ 1/2)
    (S : Finset (ℕ × ℕ)) (rect : S ⊆ range (n+1) ×ˢ range (m+1))
    (budget : ∀ z ∈ S, (z.1:ℝ) ≤ n*x ∧ (z.1:ℝ)+z.2 ≤ n*x+m*y) :
    (∑ z ∈ S, (n.choose z.1:ℝ)*m.choose z.2) ≤ exp (n*binEntropy x+m*binEntropy y) := by
  have qx : x < 1 := by linarith
  have pos : 0 < y := by linarith
  have qy : y < 1 := by linarith
  let E := (n:ℝ)*binEntropy x+m*binEntropy y
  have mass {p : ℝ} (a : 0 < p) (b : p < 1) (k i : ℕ) : 0 < pointMass p k i :=
    mul_pos (pow_pos a _) (pow_pos (sub_pos.mpr b) _)
  have ll (z) (hz : z ∈ S) : exp (-E) ≤ pointMass x n z.1 * pointMass y m z.2 := by
    obtain ⟨i,j⟩ := mem_product.mp (rect hz)
    have p := mul_pos (mass px qx n z.1) (mass pos qy m z.2)
    rw [← Real.le_log_iff_exp_le p,Real.log_mul (mass px qx _ _).ne' (mass pos qy _ _).ne',
      log_mass px qx (Nat.le_of_lt_succ (mem_range.mp i)),
      log_mass pos qy (Nat.le_of_lt_succ (mem_range.mp j))]
    have one := Real.log_le_log pos (show y ≤ 1-y by linarith)
    have two := Real.log_le_log px order
    have three := Real.log_le_log (sub_pos.mpr qy) (show 1-y ≤ 1-x by linarith)
    obtain ⟨u,v⟩ := budget z hz
    unfold E
    linarith [mul_nonneg (sub_nonneg.mpr u)
      (show 0 ≤ (log y-log (1-y))-(log x-log (1-x)) by linarith),
      mul_nonneg (sub_nonneg.mpr v) (sub_nonneg.mpr one)]
  let term (z : ℕ × ℕ) := (pointMass x n z.1*n.choose z.1)*(pointMass y m z.2*m.choose z.2)
  have total : ∑ z ∈ range (n+1) ×ˢ range (m+1), term z = 1 := by
    rw [sum_product]
    simp only [term,← mul_sum,total_mass,mul_one]
  apply le_of_mul_le_mul_left _ (exp_pos (-E))
  rw [mul_sum,← exp_add,neg_add_cancel,exp_zero,← total]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg rect (fun z _ _ =>
    mul_nonneg (mul_nonneg (mass px qx _ _).le (by positivity))
      (mul_nonneg (mass pos qy _ _).le (by positivity))))
  apply sum_le_sum
  intro z hz
  exact (mul_le_mul_of_nonneg_right (ll z hz) (by positivity :
    0 ≤ (n.choose z.1:ℝ)*m.choose z.2)).trans_eq (by ring)

end RhoFloor.Track94
