module

public import RhoFloor.Frontier.Track67Program
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section
namespace RhoFloor.Track90
open Track67 Finset Module Submodule

def lg (x : ℝ) := Real.log x / Real.log 2

def entropy (p : ℝ) := p * lg (1/p) + (1-p) * lg (1/(1-p))

def seriesQ (x : ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => seriesQ x n + x^(2*n+1)/(2*n+1:ℚ)

private theorem series_real (x : ℚ) (n : ℕ) :
    (seriesQ x n : ℝ) = ∑ i ∈ range n, (x:ℝ)^(2*i+1)/(2*i+1:ℝ) := by
  induction n with
  | zero => simp [seriesQ]
  | succ n ih => rw [seriesQ,sum_range_succ]; push_cast; rw [ih]

def intervalTest (x a b : ℚ) (n : ℕ) : Bool :=
  let t := (x - 2^n)/(x + 2^n)
  let l := seriesQ t 11
  decide (0 < x ∧ 0 ≤ t ∧ t < 1 ∧ (n:ℚ) ≤ a ∧ a ≤ b ∧
    (a-n)*6931471808/10000000000 ≤ 2*l ∧
    2*(l + t^23/(1-t^2)) ≤ (b-n)*6931471803/10000000000)

theorem log_interval (x a b : ℚ) (n : ℕ) (h : intervalTest x a b n = true) :
    (a : ℝ) ≤ lg x ∧ lg x ≤ (b : ℝ) := by
  let t := (x - 2^n)/(x + 2^n)
  unfold intervalTest at h
  dsimp only at h
  obtain ⟨hx,ht,ht',ha,hb,hl,hu⟩ := of_decide_eq_true h
  have hx' : 0 < (x:ℝ) := by exact_mod_cast hx
  have h₀ : 0 ≤ (t:ℝ) := by unfold t; exact_mod_cast ht
  have h₁ : (t:ℝ) < 1 := by unfold t; exact_mod_cast ht'
  have ha' : (n:ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (a:ℝ) ≤ b := by exact_mod_cast hb
  have he : (1+(t:ℝ))/(1-t) = (x:ℝ)/2^n := by
    unfold t
    push_cast
    field_simp
    ring
  have lo := Real.sum_range_le_log_div h₀ h₁ 11
  have up := Real.log_div_le_sum_range_add h₀ h₁ 11
  rw [he,Real.log_div hx'.ne' (by positivity),Real.log_pow,← series_real] at lo up
  change _ ≤ (seriesQ t 11 : ℝ) + (t:ℝ)^23 / _ at up
  have lo' : ((a:ℝ)-n)*6931471808/10000000000 ≤ 2*(seriesQ t 11:ℝ) := by unfold t; exact_mod_cast hl
  have up' : 2*((seriesQ t 11:ℝ) + (t:ℝ)^23/(1-(t:ℝ)^2)) ≤
      ((b:ℝ)-n)*6931471803/10000000000 := by unfold t; exact_mod_cast hu
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold lg
  rw [le_div_iff₀ hp,div_le_iff₀ hp]
  constructor
  · linarith [mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (sub_nonneg.mpr ha')]
  · linarith [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (sub_nonneg.mpr (ha'.trans hb'))]

theorem entropy_tangent {p y : ℝ} (hp : 0 < p) (hp' : p < 1) (hy : 0 < y) (hy' : y < 1) :
    entropy y ≤ y * lg (1/p) + (1-y) * lg (1/(1-p)) := by
  have t (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      a * (Real.log (1/a) - Real.log (1/b)) ≤ b-a := by
    have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hb ha)) ha.le
    rw [Real.log_div hb.ne' ha.ne',mul_sub,mul_sub,mul_div_cancel₀ _ ha.ne'] at h
    rw [one_div,one_div,Real.log_inv,Real.log_inv]
    linarith
  unfold entropy lg
  simp only [← mul_div_assoc,← add_div]
  rw [div_le_div_iff_of_pos_right (Real.log_pos (by norm_num))]
  linarith [t y p hy hp,t (1-y) (1-p) (by linarith) (by linarith)]

end RhoFloor.Track90
