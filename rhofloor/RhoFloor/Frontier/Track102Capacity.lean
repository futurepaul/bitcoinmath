module
public import RhoFloor.Frontier.Track102Contract
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

@[expose] public section
namespace RhoFloor.Track102
open Finset Real
def capacity (r D : ℕ) := ∑ i ∈ range (D+1), r.choose i

theorem coefficient_count (r D m : ℕ) (encode : Cube (2^m) → Cube (capacity r D))
    (lossless : Function.Injective encode) : 2^m ≤ capacity r D := by
  have h := Fintype.card_le_of_injective encode lossless
  simp only [Cube,Fintype.card_fun,Fintype.card_fin,Bit,ZMod.card] at h
  exact le_of_not_gt (fun bad => (Nat.pow_lt_pow_right (by decide : 1 < 2) bad).not_ge h)

theorem binomial_tail (r D : ℕ) (t : ℝ) (hr : 0 < r) (ht : 0 ≤ t)
    (cut : (D:ℝ) + t ≤ r/2) :
    (capacity r D:ℝ) / 2^r ≤ exp (-2*t^2/r) := by
  let z := 2*t/r
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hz : 0 ≤ z := by unfold z; positivity
  have dr : D ≤ r := by exact_mod_cast (show (D:ℝ) ≤ r by linarith)
  have moment : (capacity r D:ℝ)*exp (2*t*z) ≤ (exp (-z)+exp z)^r := by
    unfold capacity
    rw [add_pow,Nat.cast_sum,sum_mul]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (range_mono (Nat.add_le_add_right dr 1)) (by intros; positivity))
    apply sum_le_sum
    intro i hi
    have id : i ≤ D := Nat.le_of_lt_succ (mem_range.mp hi)
    have id' : (i:ℝ) ≤ D := by exact_mod_cast id
    rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← exp_add,mul_comm _ (r.choose i:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [exp_le_exp,Nat.cast_sub (id.trans dr)]
    nlinarith [mul_le_mul_of_nonneg_right cut hz,mul_le_mul_of_nonneg_right id' hz]
  have cos : exp (-z) + exp z ≤ 2*exp (z^2/2) := by
    have c := Real.cosh_le_exp_half_sq z
    rw [Real.cosh_eq] at c
    linarith
  have h := moment.trans (pow_le_pow_left₀ (by positivity) cos r)
  rw [mul_pow,← Real.exp_nat_mul] at h
  rw [div_le_iff₀ (by positivity),mul_comm]
  apply le_of_mul_le_mul_right _ (exp_pos (2*t*z))
  rw [mul_assoc ((2:ℝ)^r),← exp_add,show -2*t^2/r + 2*t*z = r*(z^2/2) by unfold z; field_simp; ring]
  exact h

theorem capacity_slack (m r D : ℕ) (t : ℝ) (hr : 0 < r) (ht : 0 ≤ t)
    (cut : (D:ℝ)+t ≤ r/2) (room : 2^m ≤ capacity r D) :
    2*t^2 ≤ (r:ℝ)*(r-m)*Real.log 2 := by
  have h := (div_le_div_of_nonneg_right
    (show (2:ℝ)^m ≤ capacity r D by exact_mod_cast room) (by positivity : (0:ℝ) ≤ 2^r)).trans
      (binomial_tail r D t hr ht cut)
  have z := Real.log_le_log (by positivity) h
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_exp,
    le_div_iff₀ (by positivity)] at z
  linarith

theorem logarithmic_redundancy (m r D : ℕ) (K t : ℝ) (hr : 0 < r) (ht : 0 ≤ t)
    (cut : (D:ℝ)+t ≤ r/2) (room : 2^m ≤ capacity r D)
    (padBound : (r:ℝ)-m ≤ K*Real.log r) :
    t ≤ Real.sqrt (r*(K*Real.log r)*Real.log 2/2) := by
  apply Real.le_sqrt_of_sq_le
  have pos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have le := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left padBound
    (by positivity : (0:ℝ) ≤ r)) pos
  linarith [capacity_slack m r D t hr ht cut room]

theorem capacity_example : capacity 5 2 = 2^4 ∧ capacity 5 1 < 2^4 := by decide

end RhoFloor.Track102
