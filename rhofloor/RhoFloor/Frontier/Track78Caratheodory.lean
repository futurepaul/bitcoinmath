module

public import Mathlib

/-! The sharp one-sided Carathéodory coefficient estimate, by pairing
opposite Fourier modes on the circle. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Frontier.Track78

open Real Metric Complex MeasureTheory
open scoped ComplexConjugate

def taylorRe (f : ℂ → ℂ) (n : ℕ) := ((n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0).re

variable {R : ℝ} {f : ℂ → ℂ}

theorem cauchy_average (hR : 0 < R) (hf : DiffContOnCl ℂ f (ball 0 R)) (n : ℕ) :
    circleAverage (fun z ↦ (z⁻¹)^n * f z) 0 R =
      (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 := by
  rw [circleAverage_eq_circleIntegral hR.ne']
  have he (z : ℂ) : (z-0)⁻¹ • ((z⁻¹)^n * f z) = (1/(z-0)^(n+1)) • f z := by
    simp only [sub_zero, smul_eq_mul, one_div, pow_succ']
    ring
  simp_rw [he]
  rw [DiffContOnCl.circleIntegral_one_div_sub_center_pow_smul hR n hf, smul_eq_mul, smul_eq_mul]
  have hpi : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

theorem cauchy_upper (hR : 0 < R) (hf : DifferentiableOn ℂ f (closedBall 0 R))
    (hp : ∀ z ∈ sphere 0 R, 0 ≤ (f z).re) (n : ℕ) (hn : n ≠ 0) :
    taylorRe f n ≤ 2 * (1/R)^n * (f 0).re := by
  let u (z : ℂ) := (z⁻¹)^n
  let v (z : ℂ) := (z/(R:ℂ)^2)^n
  have hc : ContinuousOn f (sphere 0 R) := hf.continuousOn.mono sphere_subset_closedBall
  have hu : ContinuousOn u (sphere 0 R) := by
    refine (continuousOn_id.inv₀ ?_).pow n
    intro z hz
    exact norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hz).trans_ne hR.ne')
  have hv : Differentiable ℂ v := by unfold v; fun_prop
  have hu' : CircleIntegrable (fun z ↦ (u z * f z).re) 0 R := (continuous_re.comp_continuousOn (hu.mul hc)).circleIntegrable hR.le
  have hv' : CircleIntegrable (fun z ↦ (v z * f z).re) 0 R := (continuous_re.comp_continuousOn (hv.continuous.continuousOn.mul hc)).circleIntegrable hR.le
  have hi := (continuousOn_const (c := 2*(1/R)^n) |>.smul (continuous_re.comp_continuousOn hc)).circleIntegrable hR.le
  have ha := circleAverage_mono (hu'.add hv') hi (by
    intro z hz
    rw [abs_of_pos hR] at hz
    change (u z * f z).re + (v z * f z).re ≤ 2 * (1/R)^n * (f z).re
    have h := mem_sphere_zero_iff_norm.mp hz
    have he : v z = conj (u z) := by
      unfold v u
      rw [map_pow, Complex.inv_def, normSq_eq_norm_sq, h]
      simp [div_eq_mul_inv]
    have hb := re_le_norm (u z)
    simp only [u, norm_pow, norm_inv, h] at hb
    rw [he, mul_re, mul_re, conj_re, conj_im, one_div]
    unfold u
    linarith [mul_le_mul_of_nonneg_right hb (hp z hz)])
  have ha' : circleAverage (fun z ↦ (u z * f z).re + (v z * f z).re) 0 R ≤
      circleAverage (fun z ↦ (2*(1/R)^n) • (f z).re) 0 R := ha
  rw [circleAverage_fun_add hu' hv', circleAverage_fun_smul] at ha'
  have hm (g : ℂ → ℂ) (hg : ContinuousOn g (sphere 0 R)) :
      circleAverage (fun z ↦ (g z).re) 0 R = (circleAverage g 0 R).re :=
    reCLM.circleAverage_comp_comm (hg.circleIntegrable hR.le)
  have mean (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (closedBall 0 R)) :
      circleAverage g 0 R = g 0 := by
    apply DiffContOnCl.circleAverage
    rw [abs_of_pos hR]
    exact hg.diffContOnCl_ball Set.Subset.rfl
  rw [hm (fun z ↦ u z * f z) (hu.mul hc), hm (fun z ↦ v z * f z) (hv.continuous.continuousOn.mul hc), hm f hc, mean f hf,
    mean (fun z ↦ v z * f z) (hv.differentiableOn.mul hf)] at ha'
  have hz : v 0 = 0 := by simp [v, hn]
  simp only [u, hz, zero_mul, zero_re, add_zero, smul_eq_mul,
    cauchy_average hR (hf.diffContOnCl_ball Set.Subset.rfl)] at ha'
  exact ha'

theorem coefficient_lower {M : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (closedBall 0 R))
    (hp : ∀ z ∈ sphere 0 R, (f z).re ≤ M) (h0 : 0 ≤ (f 0).re)
    (n : ℕ) (hn : n ≠ 0) : -(2*M*(1/R)^n) ≤ taylorRe f n := by
  have h := cauchy_upper hR (hf.const_sub (M:ℂ)) (fun z hz ↦ by
    rw [sub_re, ofReal_re]; exact sub_nonneg.mpr (hp z hz)) n hn
  have hc := ((hf.mono ball_subset_closedBall).analyticOnNhd isOpen_ball) 0 (mem_ball_self hR)
  simp only [taylorRe, iteratedDeriv_fun_sub contDiffAt_const hc.contDiffAt, iteratedDeriv_const,
    ite_eq_right hn, zero_sub, mul_neg, neg_re, sub_re, ofReal_re] at h
  unfold taylorRe
  linarith [mul_nonneg (show 0 ≤ (1/R)^n by positivity) h0]

end RhoFloor.Frontier.Track78
