module

public import RhoFloor.Frontier.Track77Cuts
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
noncomputable section
namespace RhoFloor.Track77
open Real Filter Topology

/-- A scalar obeying the self-product law, used for both distance and gain. -/
theorem square_recursion (a : ℕ → ℝ) (step : ∀ j, a (j+1) = a j ^ 2) (j : ℕ) :
    a j = a 0 ^ (2^j) ∧ log (a j) = (2:ℝ)^j * log (a 0) := by
  have e : a j = a 0 ^ (2^j) := by
    induction j with
    | zero => simp
    | succ j ih => rw [step, ih, pow_succ (2:ℕ) j, pow_mul]
  exact ⟨e,by rw [e,log_pow]; push_cast; rfl⟩

/-- The size law is an explicit hypothesis on a cover family. Multiplying
log-size by the squared distance up to constant factors gives bounded
additive error at each step on the log-log scale. -/
def CoverGrowth (n b : ℕ → ℝ) (K : ℝ) :=
  ∀ j, |log (log (n (j+1))) - log (log (n j)) - 2 * log (b j)| ≤ K

theorem cover_growth_of_bounds (n b : ℕ → ℝ) (K : ℝ) (hn : ∀ j, 1 < n j)
    (hb : ∀ j, 0 < b j)
    (lo : ∀ j, exp (-K) * b j ^ 2 * log (n j) ≤ log (n (j+1)))
    (hi : ∀ j, log (n (j+1)) ≤ exp K * b j ^ 2 * log (n j)) :
    CoverGrowth n b K := by
  intro j
  have bp := hb j
  have np := log_pos (hn j)
  have l := log_le_log (by positivity) (lo j)
  have u := log_le_log (log_pos (hn _)) (hi j)
  rw [log_mul (by positivity) np.ne',log_mul (by positivity) (by positivity),log_exp,
      log_pow] at l u
  norm_num at l u
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem growth_error {n b : ℕ → ℝ} {K : ℝ} (hg : CoverGrowth n b K)
    (hb : ∀ j, b (j+1) = b j ^ 2) (j : ℕ) :
    |log (log (n j)) - 2^j * (2 * log (b 0))| ≤
      |log (log (n 0)) - 2 * log (b 0)| + j*K := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := hg j
    rw [(square_recursion b hb j).2] at h
    rw [pow_succ,Nat.cast_succ]
    apply abs_le.mpr
    obtain ⟨hl,hu⟩ := abs_le.mp h
    obtain ⟨il,iu⟩ := abs_le.mp ih
    constructor <;> linarith

private theorem normalized_limit (u v err : ℕ → ℝ) (c : ℝ)
    (hv : ∀ᶠ j in atTop, 0 < v j)
    (he : ∀ᶠ j in atTop, |u j - v j * c| ≤ err j)
    (hz : Tendsto (fun j => err j / v j) atTop (𝓝 0)) :
    Tendsto (fun j => u j / v j) atTop (𝓝 c) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [hv,he] with j hj h
  rw [Real.norm_eq_abs,div_sub' hj.ne',abs_div,abs_of_pos hj]
  exact div_le_div_of_nonneg_right h hj.le

theorem binary_growth {n b : ℕ → ℝ} {K : ℝ} (hg : CoverGrowth n b K)
    (hb : ∀ j, b (j+1) = b j ^ 2) :
    Tendsto (fun j : ℕ => log (log (n j)) / 2^j) atTop (𝓝 (2 * log (b 0))) := by
  apply normalized_limit _ _ _ _ (Eventually.of_forall fun _ => by positivity)
    (Eventually.of_forall (growth_error hg hb))
  have t := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  have z := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ) < 2)
  simp only [pow_one] at z
  simp only [add_div, mul_div_right_comm (↑_ : ℝ) K]
  simpa using (tendsto_const_nhds.div_atTop t
    (a := |log (log (n 0)) - 2 * log (b 0)|)).add (z.mul_const K)

theorem binary_exponent {n b γ : ℕ → ℝ} {K : ℝ} (hg : CoverGrowth n b K)
    (hb : ∀ j, b (j+1) = b j ^ 2) (hγ : ∀ j, γ (j+1) = γ j ^ 2) (h : 1 < b 0) :
    Tendsto (fun j => log (γ j) / log (log (n j))) atTop (𝓝 (binary (γ 0) (b 0))) := by
  have hp := log_pos h
  have ht := (tendsto_const_nhds (x := log (γ 0))).div (binary_growth hg hb)
    (by positivity)
  apply ht.congr'
  filter_upwards with j
  rw [(square_recursion γ hγ j).2, Pi.div_apply, div_div_eq_mul_div, mul_comm]

theorem flat_growth {n : ℕ → ℝ} {b K : ℝ}
    (hg : ∀ r : ℕ, 0 < r → |log (log (n r)) - r * log b - log r| ≤ K) :
    Tendsto (fun r : ℕ => log (log (n r)) / r) atTop (𝓝 (log b)) := by
  apply normalized_limit _ _ (fun r : ℕ => log r + K) _ _ _ _
  · filter_upwards [eventually_gt_atTop 0] with r hr using by exact_mod_cast hr
  · filter_upwards [eventually_gt_atTop 0] with r hr
    have hp := log_nonneg (show (1:ℝ) ≤ r by exact_mod_cast hr)
    obtain ⟨hl,hu⟩ := abs_le.mp (hg r hr)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have z : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
      simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simp only [add_div]
    simpa [Function.comp_def] using (z.comp tendsto_natCast_atTop_atTop).add
      (tendsto_const_nhds.div_atTop (a := K) tendsto_natCast_atTop_atTop)

theorem flat_exponent {n : ℕ → ℝ} {b K : ℝ} (γ : ℝ) (hb : 1 < b)
    (hg : ∀ r : ℕ, 0 < r → |log (log (n r)) - r * log b - log r| ≤ K) :
    Tendsto (fun r : ℕ => log (γ^r) / log (log (n r))) atTop (𝓝 (flat γ b)) := by
  apply ((tendsto_const_nhds (x := log γ)).div (flat_growth hg) (log_pos hb).ne').congr'
  filter_upwards with r
  rw [log_pow,Pi.div_apply,div_div_eq_mul_div,mul_comm]

end RhoFloor.Track77
