module

public import RhoFloor.Frontier.Track88Degree

@[expose] public section
noncomputable section
namespace RhoFloor.Track88
open RhoFloor.Track74 Finset

open Real

theorem central75 : Nat.choose 74 37 = 1746130564335626209832 ∧
    48 * 2^148 < (75 * Nat.choose 74 37)^2 := by
  rw [Nat.choose_eq_factorial_div_factorial (by decide : 37 ≤ 74)]
  decide

def deleted : ℝ := 75 / 2^75

def correction : ℝ := √3 / (2 * (Nat.choose 74 37 : ℝ))

theorem small_correction : correction < deleted / 4 := by
  unfold correction deleted
  rw [central75.1]
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  norm_num
  nlinarith [Real.sqrt_nonneg 3]

theorem weighted_tail (B t : ℕ) (h : ℝ) (hh : 0 ≤ h) :
    4^(t+1) * (∑ j ∈ range (B+1) with t < j,
      (B.choose j : ℝ)*h^j*(1+h)^(B-j)) ≤ (1+5*h)^B := by
  rw [show 1+5*h = 4*h+(1+h) by ring,add_pow,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun j => t < j) _)
    (fun _ _ _ => by positivity))
  apply sum_le_sum
  intro j hj
  rw [mul_pow]
  have a := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (mem_filter.mp hj).2
  exact (mul_le_mul_of_nonneg_right a (by positivity :
    0 ≤ (B.choose j : ℝ)*h^j*(1+h)^(B-j))).trans_eq (by ring)

theorem log_four : 112/81 < log 4 := by
  have h := (abs_le.mp (exp_bound (x := 56/81) (by norm_num) (n := 6) (by decide))).2
  norm_num [sum_range_succ,Nat.factorial] at h
  have e : 56/81 < log 2 := by
    rw [← exp_lt_exp,exp_log (by norm_num : (0:ℝ) < 2)]
    linarith
  rw [show (4:ℝ) = 2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
  linarith

theorem discard_error (B t : ℕ) (ht : 15/16 * deleted * B ≤ (t:ℝ)+1) :
    (∑ j ∈ range (B+1) with t < j,
      (B.choose j : ℝ)*correction^j*(1+correction)^(B-j)) ≤ exp (-deleted * B / 24) := by
  have hc : 0 ≤ correction := by unfold correction; positivity
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 4^(t+1))
  refine (weighted_tail B t _ hc).trans ?_
  have h : 1+5*correction ≤ exp (5*deleted/4) := by
    linarith [add_one_le_exp (5*deleted/4),small_correction]
  refine (pow_le_pow_left₀ (by positivity) h B).trans ?_
  rw [← exp_nat_mul,← exp_log (by positivity : (0:ℝ) < 4^(t+1)),log_pow,← exp_add,exp_le_exp]
  push_cast
  have h0 : 0 ≤ deleted := by unfold deleted; positivity
  nlinarith [mul_nonneg h0 (Nat.cast_nonneg (α := ℝ) B),
    mul_le_mul_of_nonneg_left log_four.le (by positivity : 0 ≤ (t:ℝ)+1)]

def binLower (B t : ℕ) (p : ℝ) :=
  ∑ j ∈ range (B+1) with j ≤ t, p^j*(1-p)^(B-j)*(B.choose j : ℝ)

theorem markov_masks (B t : ℕ) (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1)
    (ht : (t:ℝ) ≤ 15/16 * p * B) : binLower B t p ≤ exp (-p * B / 512) := by
  have he : exp (-1/16) ≤ 1-1/16+(1/16)^2/2 := by
    have e := (abs_le.mp (exp_bound (x := -1/16) (by norm_num) (n := 4) (by decide))).2
    norm_num [sum_range_succ,Nat.factorial] at e
    linarith
  have h0 := sub_nonneg.mpr hu
  have ha : p*exp (-1/16)+(1-p) ≤ exp (-31*p/512) := by
    linarith [mul_le_mul_of_nonneg_left he hp,add_one_le_exp (-31*p/512)]
  apply le_of_mul_le_mul_left _ (exp_pos ((t:ℝ)*(-1/16)))
  calc
    _ ≤ (p*exp (-1/16)+(1-p))^B := by
      rw [add_pow,binLower,mul_sum]
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun j => j ≤ t) _)
        (fun _ _ _ => by positivity))
      apply sum_le_sum
      intro j hj
      rw [mul_pow,← exp_nat_mul]
      have h : exp ((t:ℝ)*(-1/16)) ≤ exp ((j:ℝ)*(-1/16)) := by
        rw [exp_le_exp]
        have a : (j:ℝ) ≤ t := by exact_mod_cast (mem_filter.mp hj).2
        linarith
      exact (mul_le_mul_of_nonneg_right h (by positivity :
        0 ≤ p^j*(1-p)^(B-j)*(B.choose j : ℝ))).trans_eq (by ring)
    _ ≤ exp (-31*p/512)^B := pow_le_pow_left₀ (by positivity) ha B
    _ ≤ _ := by rw [← exp_nat_mul,← exp_add,exp_le_exp]; linarith

theorem saved_bits (B : ℕ) : deleted * B / 512 = 75*B / (2:ℝ)^84 := by
  unfold deleted
  ring

end RhoFloor.Track88
