module
public import RhoFloor.Frontier.Track108Base

@[expose] public section
namespace RhoFloor.Track108
open Finset Module Track105
open scoped Classical
noncomputable section

/-- Clear entropy denominators before applying the integer certificate. -/
theorem small_ball (d k a b c : ℕ) (z : ℝ) (pos : 0 < z) (unit : z ≤ 1)
    (den : b ≠ 0) (cap : k ≤ d+1) (cut : b*(k-1) ≤ c*d)
    (cert : (z+1)^b ≤ 2^a*z^c) :
    (∑ j ∈ range k, (d.choose j : ℝ)) ≤ (2:ℝ)^((a:ℝ)*d/b) := by
  have h : (∑ j ∈ range k, (d.choose j : ℝ))*z^(k-1) ≤ (z+1)^d := by
    rw [sum_mul,add_pow]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono cap) (by intros; positivity))
    apply sum_le_sum
    intro j hj
    rw [one_pow,mul_one,mul_comm]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact pow_le_pow_of_le_one pos.le unit (by have := mem_range.mp hj; omega)
  have h' := pow_le_pow_left₀ (by positivity) h b
  rw [mul_pow,← pow_mul,← pow_mul,mul_comm d b,pow_mul (z+1)] at h'
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) den).mp
  rw [← Real.rpow_mul_natCast (by norm_num),div_mul_cancel₀ _ (by exact_mod_cast den),
    ← Nat.cast_mul,Real.rpow_natCast]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < z^((k-1)*b))
  apply h'.trans
  have h'' := pow_le_pow_left₀ (by positivity) cert d
  rw [mul_pow,← pow_mul (2:ℝ),← pow_mul z] at h''
  exact h''.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one pos.le unit
    (by rw [mul_comm (k-1)]; exact cut)) (by positivity))

theorem first_ball (r w : ℕ) (hr : w ≤ r) (cut : 16*(w-1) < 5*r) :
    (∑ j ∈ range w, (r.choose j : ℝ)) ≤ (2:ℝ)^(9*(r:ℝ)/10) := by
  have e := small_ball r w 144 160 50 (5/11) (by norm_num) (by norm_num) (by decide)
    (by omega) (by omega) (by norm_num)
  convert e using 2
  push_cast
  ring

theorem second_ball (w τ : ℕ) (hw : τ ≤ w) (cut : 5*(τ-1) < w) :
    (∑ j ∈ range τ, (w.choose j : ℝ)) ≤ (2:ℝ)^(3*(w:ℝ)/4) := by
  have e := small_ball w τ 15 20 4 (1/4) (by norm_num) (by norm_num) (by decide)
    (by omega) (by omega) (by norm_num)
  convert e using 2
  push_cast
  ring

theorem reverse_clock (s b m r w τ : ℝ) (split : b+m = s)
    (high : s < 5*r) (first : s ≤ 16*w) (stop : s ≤ 80*τ) (pos : 0 ≤ s) :
    b+(m-r)+9*r/10 ≤ 79*s/80 ∧ b+(m-w)+3*w/4 ≤ 79*s/80 ∧
    s-τ ≤ 79*s/80 := by
  constructor
  · linarith
  constructor <;> linarith

end
end RhoFloor.Track108
