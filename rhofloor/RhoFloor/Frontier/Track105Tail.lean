module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

@[expose] public section
namespace RhoFloor.Track105
open Finset Module
open Real
noncomputable section

theorem half_cube (n a : ℕ) (odd : n = 2*a+1) :
    2 * (∑ j ∈ range (a+1), n.choose j) = 2^n := by
  have h : (∑ j ∈ range (a+1), n.choose (a+1+j)) =
      ∑ j ∈ range (a+1), n.choose j := by
    rw [← sum_range_reflect (fun j => n.choose j) (a+1)]
    apply sum_congr rfl
    intro i hi
    have le := mem_range.mp hi
    rw [show a+1-1-i = n-(a+1+i) by omega,Nat.choose_symm (by omega)]
  rw [← Nat.sum_range_choose n, show n+1 = a+1+(a+1) by omega,sum_range_add _ (a+1) (a+1),h,two_mul]

theorem shift_one (n a e k : ℕ) (odd : n = 2*a+1) (small : 8*e ≤ n) (le : k ≤ a+2*e) :
    (n.choose k : ℝ) ≤ exp (16*e/n) * n.choose (k+1) := by
  have h := Nat.choose_succ_right_eq n k
  have kn : k < n := by omega
  have pos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have unit : (n:ℝ)/4 ≤ n-k := by
    have r : (4:ℝ)*k ≤ 3*n := by exact_mod_cast (show 4*k ≤ 3*n by omega)
    linarith
  have gap : (k:ℝ)+1 ≤ (n-k : ℝ)+4*e := by
    have r : (2:ℝ)*k+1 ≤ n+4*e := by exact_mod_cast (show 2*k+1 ≤ n+4*e by omega)
    linarith
  have ratio : (k:ℝ)+1 ≤ exp (16*e/n) * (n-k) := by
    refine gap.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp _)
      (by linarith : (0:ℝ) ≤ n-k)))
    rw [add_mul,one_mul,div_mul_eq_mul_div]
    have aux : (4:ℝ)*e ≤ 16*e*(n-k)/n := by
      rw [le_div_iff₀ pos]
      nlinarith [mul_le_mul_of_nonneg_left unit (Nat.cast_nonneg (α := ℝ) e)]
    linarith
  have eq := congrArg Nat.cast (α := ℕ) (β := ℝ) h
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub kn.le,Nat.cast_add,Nat.cast_one] at eq
  apply le_of_mul_le_mul_right _ (by linarith : (0:ℝ) < n-k)
  rw [← eq,mul_assoc,mul_left_comm]
  exact mul_le_mul_of_nonneg_left ratio (by positivity)

theorem block_shift (n a e : ℕ) (odd : n = 2*a+1) (small : 8*e ≤ n) :
    (∑ j ∈ range e, (n.choose (a+1+j) : ℝ)) ≤
    exp (16*e^2/(n:ℝ)) * ∑ j ∈ range e, (n.choose (a+1+e+j) : ℝ) := by
  have step (k d : ℕ) (h : k+d ≤ a+1+2*e) :
      (n.choose k : ℝ) ≤ exp (16*e/n)^d * n.choose (k+d) := by
    induction d generalizing k with
    | zero => simp
    | succ d ih =>
      rw [pow_succ',mul_assoc,show k+d.succ = k+1+d by omega]
      exact (shift_one n a e k odd small (by omega)).trans
        (mul_le_mul_of_nonneg_left (ih (k+1) (by omega)) (exp_pos _).le)
  rw [show (16:ℝ)*e^2/n = e*(16*e/n) by ring,exp_nat_mul,mul_sum]
  apply sum_le_sum
  intro i hi
  have := mem_range.mp hi
  rw [show a+1+e+i = a+1+i+e by omega]
  exact step _ _ (by omega)

/-- Comparing two adjacent blocks eliminates the square-root loss from one mass. -/
theorem binomial_tail (n a e : ℕ) (odd : n = 2*a+1) (small : 8*e ≤ n) :
    (2:ℝ)^n ≤ 4 * exp (16*e^2/(n:ℝ)) *
      (2^n - ∑ j ∈ range (a+e+1), (n.choose j : ℝ)) := by
  let S := fun k => ∑ j ∈ range k, (n.choose j : ℝ)
  let C := fun k => ∑ j ∈ range e, (n.choose (k+j) : ℝ)
  let R := exp (16*e^2/(n:ℝ))
  have half : 2*S (a+1) = 2^n := by unfold S; exact_mod_cast half_cube n a odd
  have total : S (n+1) = 2^n := by unfold S; exact_mod_cast Nat.sum_range_choose n
  have inc (k : ℕ) : S (k+e) = S k + C k := sum_range_add _ _ _
  have le : S (a+1+e+e) ≤ S (n+1) :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by intros; positivity)
  have ge : 1 ≤ R := one_le_exp (by positivity)
  have h : C (a+1) ≤ R * C (a+1+e) := block_shift n a e odd small
  have tail : C (a+1+e) ≤ 2^n-S (a+1+e) := by linarith [inc (a+1+e)]
  have pos : 0 ≤ C (a+1+e) := by unfold C; positivity
  rw [show a+e+1 = a+1+e by omega]
  change (2:ℝ)^n ≤ 4*R*(2^n-S (a+1+e))
  linarith [inc (a+1),mul_le_mul_of_nonneg_left tail (by linarith : 0 ≤ R),
    mul_le_mul_of_nonneg_right ge (show 0 ≤ 2^n-S (a+1+e) by linarith)]

/-- The explicit window log 16 ≤ c * log N ≤ n (equivalently log N ≤ n/c and N^c ≥ 16 when c > 0)
absorbs both the large-degree case and the factor four. A constant evaluation loss can be
absorbed by halving c. -/
theorem polynomial_error (n a e : ℕ) (odd : n = 2*a+1) (N c : ℝ)
    (pos : 0 < N) (slack : log 16 ≤ c*log N) (width : c*log N ≤ n)
    (err : (2:ℝ)^n - (∑ j ∈ range (a+e+1), (n.choose j : ℝ)) ≤
      2^n / N^c) :
    Real.sqrt (c*n*log N)/8 ≤ e := by
  rw [div_le_iff₀ (by norm_num),Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  by_cases small : 8*e ≤ n
  · have h := (binomial_tail n a e odd small).trans (mul_le_mul_of_nonneg_left err (by positivity))
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm _ ((2:ℝ)^n)] at h
    have bound := le_of_mul_le_mul_left h (by positivity : (0:ℝ) < 2^n)
    have l := log_le_log (by positivity) bound
    rw [log_rpow pos,log_mul (by norm_num) (by positivity),log_exp] at l
    rw [show (16:ℝ) = 4^2 by norm_num,log_pow] at slack
    norm_num only [Nat.cast_ofNat] at slack
    have r : c*log N ≤ 2*(16*e^2/(n:ℝ)) := by linarith
    rw [← mul_div_assoc,le_div_iff₀ (by exact_mod_cast (show 0 < n by omega) : (0:ℝ) < n)] at r
    nlinarith
  have large : (n:ℝ) < 8*e := by exact_mod_cast lt_of_not_ge small
  nlinarith [mul_le_mul_of_nonneg_right width (Nat.cast_nonneg (α := ℝ) n)]
end

end RhoFloor.Track105
