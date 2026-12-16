module

public import RhoFloor.Frontier.Track94Logs

@[expose] public section
noncomputable section
namespace RhoFloor.Track94
open Track67 Finset
open scoped Classical

open Real

/-- The rank budget is available only through size M. -/
theorem sample_cost {M n r m : ℕ} (cost : ℕ → ℚ) (size : n ≤ M)
    (table : ∀ j ≤ M, cost j ≤ r*m) (matching : m+r ≤ n) :
    4*cost n ≤ (n:ℚ)^2 := by
  have h : (m:ℚ)+r ≤ n := by exact_mod_cast matching
  nlinarith [table n size,sq_nonneg ((r:ℚ)-m)]

def optimum := (61-√(1001:ℝ))/136

theorem crossing_value : 0 < optimum ∧ optimum < 1/2 ∧
    (1/2+7*optimum/20)*(3-4*optimum) = 2*(1-optimum)^2 ∧
    1/2+7*optimum/20 < 0.575563 := by
  unfold optimum
  have s := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1001)
  have l : 31.6385 < √(1001:ℝ) := by nlinarith [Real.sqrt_nonneg (1001:ℝ)]
  have h : √(1001:ℝ) < 32 := by nlinarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem simplex_optimum {a σ E : ℝ} (half : a ≤ 1/2)
    (thin : 2*E ≤ 1+a-σ) (four : 6*E ≤ 3+7*σ)
    (triangle : E*(3-4*a) ≤ 2*(1-a)^2) :
    E ≤ 1/2+7*optimum/20 ∧ E < 0.575563 := by
  obtain ⟨_,ho,eq,lt⟩ := crossing_value
  suffices E ≤ 1/2+7*optimum/20 from ⟨this,this.trans_lt lt⟩
  rcases le_total a optimum with h|h
  · linarith
  have nonneg : 0 ≤ (a-optimum)*(2-4*optimum-4*(a-optimum)/2-7*optimum/5) :=
    mul_nonneg (by linarith) (by linarith)
  apply le_of_mul_le_mul_right _ (show 0 < 3-4*a by linarith)
  linarith

private theorem floor_rates :
    binEntropy 0.1595442194 < 0.6332184 * log 2 ∧
    0.1595442194*log 2 + (1-2*0.1595442194)*binEntropy 0.1872327929 <
      0.6332184 * log 2 := by
  have a4 := checked_log 0.1595442194 3 9 (0.244007384116) (0.244007384118)
    (by unfold checkLog; decide +kernel)
  have b4 := checked_log (1-0.1595442194) 0 9 (-0.173810938345) (-0.173810938343)
    (by unfold checkLog; decide +kernel)
  have a5 := checked_log 0.1872327929 2 9 (-0.289108193413) (-0.289108193411)
    (by unfold checkLog; decide +kernel)
  have b5 := checked_log (1-0.1872327929) 0 9 (-0.207310548568) (-0.207310548566)
    (by unfold checkLog; decide +kernel)
  norm_num [binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog_def] at a4 b4 a5 b5 ⊢
  constructor <;> linarith [log_two_bounds]

theorem paired_rate {s b p : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 2⁻¹)
    (hb : b ∈ Set.Icc (0:ℝ) 2⁻¹) (first : p*log 2 ≤ binEntropy s)
    (second : p*log 2 ≤ s*log 2+(1-2*s)*binEntropy b)
    (feasible : p+s+2*(1-2*s)*b*(1-b) ≤ 1) : 1+2*p < 2.266437 := by
  by_contra! h
  have hp : 0.6332184*log 2 ≤ p*log 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.log_pos (by norm_num)).le
  have sl : 0.1595442194 ≤ s := by
    by_contra! e
    have := binEntropy_strictMonoOn hs (by constructor <;> norm_num) e
    linarith [floor_rates.1]
  have su : s ≤ 1/2 := by simpa [one_div] using hs.2
  have bu : b ≤ 1/2 := by simpa [one_div] using hb.2
  have bl : 0.1872327929 ≤ b := by
    by_contra! e
    have t := binEntropy_strictMonoOn hb (by constructor <;> norm_num) e
    have hi := mul_le_mul_of_nonneg_left t.le (show 0 ≤ 1-2*s by linarith)
    have lo : 0 ≤ 2*binEntropy 0.1872327929-log 2 := by
      by_contra! neg
      linarith [log_two_bounds,mul_nonneg (show 0 ≤ 1-2*s by linarith)
        (show 0 ≤ log 2-2*binEntropy 0.1872327929 by linarith)]
    linarith [floor_rates.2,mul_nonneg (sub_nonneg.mpr sl) lo]
  have bb : (0.1872327929:ℝ)*(1-0.1872327929) ≤ b*(1-b) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr bl) (show 0 ≤ 1-b-0.1872327929 by linarith)]
  linarith [mul_le_mul_of_nonneg_left bb (show 0 ≤ 1-2*s by linarith)]

end RhoFloor.Track94
