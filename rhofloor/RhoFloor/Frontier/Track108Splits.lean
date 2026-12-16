module
public import RhoFloor.Frontier.Track108Clock

@[expose] public section
namespace RhoFloor.Track108
open Finset Module Track105
open scoped Classical
noncomputable section

def discount (n : ℕ) : ℝ := (2:ℝ)^(-(n:ℝ)/2000)

theorem discount_add (m n : ℕ) : discount (m+n) = discount m * discount n := by
  unfold discount
  rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2),Nat.cast_add]
  congr 1
  ring

theorem rounded_upper (u p : ℕ) (h : bracket u p) : discount p ≤ u/10000000 := by
  apply (pow_le_pow_iff_left₀ (by unfold discount; positivity) (by positivity)
    (by decide : 2000 ≠ 0)).mp
  rw [discount,← Real.rpow_mul_natCast (by norm_num),Nat.cast_ofNat,
    div_mul_cancel₀ _ (by norm_num),Real.rpow_neg (by norm_num),Real.rpow_natCast,
    div_pow,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast h.2

theorem paid (u v p : ℕ) (pos : 0 < v) (cert : u^2000 < 2^p*v^2000) :
    discount p * ((u:ℝ)/v) < 1 := by
  apply (pow_lt_pow_iff_left₀ (by unfold discount; positivity) (by positivity)
    (by decide : 2000 ≠ 0)).mp
  rw [mul_pow,one_pow,discount,← Real.rpow_mul_natCast (by norm_num),Nat.cast_ofNat,
    div_mul_cancel₀ _ (by norm_num),Real.rpow_neg (by norm_num),Real.rpow_natCast,
    div_pow,inv_mul_lt_iff₀ (by positivity),mul_one,div_lt_iff₀ (by positivity)]
  exact_mod_cast cert

theorem rank_two_price : discount (465+1056) + discount (465+1056+1056) < 1 := by
  have h := rounded_upper _ _ rounding.1
  have pos : 0 ≤ discount 1056 := by unfold discount; positivity
  rw [discount_add (465+1056),discount_add,mul_assoc,← mul_add]
  apply lt_of_le_of_lt _ (paid (6935155*(10000000+6935155)) (10000000^2) 465
    (by decide) (by decide +kernel))
  push_cast
  apply mul_le_mul_of_nonneg_left _ (by unfold discount; positivity)
  norm_num only [Nat.cast_ofNat] at h
  nlinarith

theorem rank_three_price :
    discount (465+766) + discount (465+766+(766+1056)) < 1 := by
  obtain ⟨a,x,_⟩ := rounding
  have ha := rounded_upper _ _ a
  have hx := rounded_upper _ _ x
  norm_num only [Nat.cast_ofNat] at ha hx
  have nn (n : ℕ) : 0 ≤ discount n := by unfold discount; positivity
  rw [discount_add (465+766),discount_add,discount_add,mul_assoc,← mul_add]
  apply lt_of_le_of_lt _ (paid (7668414*(10000000^2+7668414*6935155)) (10000000^3) 465
    (by decide) (by decide +kernel))
  push_cast
  apply mul_le_mul_of_nonneg_left _ (nn _)
  have h := mul_le_mul hx ha (nn _) (by positivity)
  have hh := mul_le_mul hx h (mul_nonneg (nn _) (nn _)) (by positivity)
  linarith

theorem unary_price : 2*discount 3544 + 2*discount (3544+1000) < 1 := by
  have hr := rounded_upper _ _ rounding.2.2.2
  norm_num only [Nat.cast_ofNat] at hr
  rw [discount_add,mul_left_comm (2:ℝ) (discount 3544),mul_comm (2:ℝ) (discount 3544),← mul_add]
  apply lt_of_le_of_lt _ (paid (2*(10000000+7071068)) 10000000 3544 (by decide) ?_)
  · apply mul_le_mul_of_nonneg_left _ (by unfold discount; positivity)
    push_cast
    linarith
  decide +kernel

theorem fibonacci_price : discount 1400 + discount (1400+1400) < 1 := by
  have hf := rounded_upper _ _ rounding.2.2.1
  norm_num only [Nat.cast_ofNat] at hf
  rw [discount_add]
  have nn : 0 ≤ discount 1400 := by unfold discount; positivity
  nlinarith

/-- A tree of arbitrary finite depth. A unary edge also covers one surviving
child after an inconsistent restriction. -/
theorem paid_tree (work : ℕ → ℝ → ℝ)
    (base : ∀ v, work 0 v ≤ 2^v)
    (step : ∀ n v, work (n+1) v ≤ 2^v ∨
      ∃ J : Finset ℕ, ∃ child : ℕ → ℝ,
        work (n+1) v ≤ ∑ j ∈ J, work n (child j) ∧ ∑ j ∈ J, (2:ℝ)^(child j-v) ≤ 1)
    (n : ℕ) (v : ℝ) : work n v ≤ 2^v := by
  induction n generalizing v with
  | zero => exact base _
  | succ n ih =>
    rcases step n v with e|⟨J,u,h,charge⟩
    · exact e
    apply (h.trans (sum_le_sum (fun i _ => ih (u i)))).trans
    simp_rw [Real.rpow_sub (by norm_num : (0:ℝ) < 2),← sum_div] at charge
    exact (div_le_one (by positivity)).mp charge

end
end RhoFloor.Track108
