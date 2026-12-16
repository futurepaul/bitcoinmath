module
public import RhoFloor.Frontier.Track114Splits

@[expose] public section
namespace RhoFloor.Track114
open Finset Module Track105
open scoped Classical
noncomputable section

theorem fibonacci_floor (p : ℝ)
    (split : (2:ℝ)^(-p)+((2:ℝ)^(-p))^2 ≤ 1) : 69/100 < p := by
  have e : (2:ℝ)^((69:ℝ)/100) < 1618/1000 := by
    apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 100 ≠ 0)).mp
    rw [← Real.rpow_mul_natCast (by norm_num),Nat.cast_ofNat,
      div_mul_cancel₀ _ (by norm_num),Real.rpow_ofNat]
    norm_num
  by_contra! h
  have lt := lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) h) e
  have lb : 1000/1618 < (2:ℝ)^(-p) := by
    rw [Real.rpow_neg (by norm_num),← one_div,div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith
  nlinarith

theorem primal_barrier (u v p : ℝ)
    (fib : (2:ℝ)^(-p)+((2:ℝ)^(-p))^2 ≤ 1)
    (pay : 1 ≤ 2*v+u)
    (cover : ∀ d : ℝ, 0 ≤ d → d ≤ 2 → min (p*d) (2-d) ≤ v*d+u) :
    9/10 < v*(39/25)+u := by
  have h := cover (200/169) (by norm_num) (by norm_num)
  rw [min_eq_right (by linarith [fibonacci_floor _ fib])] at h
  linarith

theorem branch_entropy (x y a b t : ℝ) (ha : 0 < a) (hb : 0 < b) (sum : a+b = 1)
    (pay : (2:ℝ)^(-x)+2^(-y) ≤ 1)
    (cert : a^a*b^b < (2:ℝ)^(-t)) : t < a*x+b*y := by
  have am := Real.geom_mean_le_arith_mean2_weighted ha.le hb.le
    (show 0 ≤ (2:ℝ)^(-x)/a by positivity) (show 0 ≤ (2:ℝ)^(-y)/b by positivity) sum
  rw [mul_div_cancel₀ _ ha.ne',mul_div_cancel₀ _ hb.ne',
    Real.div_rpow (by positivity) ha.le,Real.div_rpow (by positivity) hb.le,
    div_mul_div_comm] at am
  have h := (div_le_one (by positivity)).mp (am.trans pay)
  rw [← Real.rpow_mul (by norm_num),← Real.rpow_mul (by norm_num),
    ← Real.rpow_add (by norm_num)] at h
  by_contra! he
  exact (h.trans_lt cert).not_ge (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))

theorem dual_barrier (a b x : ℝ) (hb : 0 ≤ b)
    (first : (2:ℝ)^(-(2*a+b))+2^(-(a+b)) ≤ 1)
    (second : (2:ℝ)^(-(2*x+a+b))+2^(-(x+b)) ≤ 1) :
    9/10 < a+b+11/25*x := by
  have h := branch_entropy _ _ (2/5) (3/5) (97/100) (by norm_num) (by norm_num)
    (by norm_num) first (by
      apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 500 ≠ 0)).mp
      rw [mul_pow,← Real.rpow_mul_natCast (by positivity),← Real.rpow_mul_natCast (by positivity),
        ← Real.rpow_mul_natCast (by positivity)]
      rw [Nat.cast_ofNat,show (2:ℝ)/5*500 = 200 by norm_num,
        show (3:ℝ)/5*500 = 300 by norm_num,show -((97:ℝ)/100)*500 = -485 by norm_num,
        Real.rpow_ofNat,Real.rpow_ofNat,Real.rpow_neg (by norm_num),Real.rpow_ofNat,
        div_pow,div_pow,div_mul_div_comm,← one_div,div_lt_div_iff₀ (by positivity) (by positivity)]
      simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using
        (Nat.cast_lt (α := ℝ)).mpr (show (2:ℕ)^200*3^300*2^485 < 1*(5^200*5^300) by decide +kernel))
  have k := branch_entropy _ _ (1/3) (2/3) (918/1000) (by norm_num) (by norm_num)
    (by norm_num) second (by
      apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 1500 ≠ 0)).mp
      rw [mul_pow,← Real.rpow_mul_natCast (by positivity),← Real.rpow_mul_natCast (by positivity),
        ← Real.rpow_mul_natCast (by positivity)]
      rw [Nat.cast_ofNat,show (1:ℝ)/3*1500 = 500 by norm_num,
        show (2:ℝ)/3*1500 = 1000 by norm_num,show -((918:ℝ)/1000)*1500 = -1377 by norm_num,
        Real.rpow_ofNat,Real.rpow_ofNat,Real.rpow_neg (by norm_num),Real.rpow_ofNat,
        div_pow,div_pow,div_mul_div_comm,← one_div,div_lt_div_iff₀ (by positivity) (by positivity)]
      simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using
        (Nat.cast_lt (α := ℝ)).mpr (show (1:ℕ)^500*2^1000*2^1377 < 1*(3^500*3^1000) by decide +kernel))
  linarith [mul_lt_mul_of_pos_left h (by norm_num : (0:ℝ) < 89/140),
    mul_lt_mul_of_pos_left k (by norm_num : (0:ℝ) < 33/100)]

end
end RhoFloor.Track114
