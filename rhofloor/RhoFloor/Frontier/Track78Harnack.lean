module

public import Mathlib

/-! A one-sided estimate on a zero-free disc. A continuous logarithm is
holomorphic by the local inverse theorem. Its choice at the centre cancels. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Frontier.Track78

open Metric Complex Filter
open scoped Topology

theorem disc_log {F : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hd : DifferentiableOn ℂ F (ball 0 R))
    (hz : ∀ z ∈ ball 0 R, F z ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 R) ∧
      (∀ z ∈ ball 0 R, (g z).re = Real.log ‖F z‖) ∧ ∀ z ∈ ball 0 R, cexp (g z) = F z := by
  have hc : IsSimplyConnected (ball (0 : ℂ) R) := by
    have := (convex_ball (0 : ℂ) R).contractibleSpace ⟨0, mem_ball_self hR⟩
    exact inferInstanceAs (SimplyConnectedSpace ↥(ball (0 : ℂ) R))
  obtain ⟨g,hg,he⟩ := exists_continuousOn_eqOn_exp_comp hc isOpen_ball hd.continuousOn
    (by rintro ⟨z,hz',he'⟩; exact hz z hz' he')
  refine ⟨g, ?_, ?_, fun _ h ↦ he h⟩
  · intro z h
    have hn := isOpen_ball.mem_nhds h
    exact (HasDerivAt.of_comp_left (hg.continuousAt hn) (hasDerivAt_exp _)
      (hd.differentiableAt hn).hasDerivAt (exp_ne_zero _)
      (he.eventuallyEq_of_mem hn)).differentiableAt.differentiableWithinAt
  · intro z h
    rw [← he h, Function.comp_apply, norm_exp, Real.log_exp]

theorem disc_growth {F : ℂ → ℂ} {R M : ℝ} (hR : 0 < R) (hM : 0 < M)
    (hd : DifferentiableOn ℂ F (ball 0 R)) (hz : ∀ z ∈ ball 0 R, F z ≠ 0)
    (hu : ∀ z ∈ ball 0 R, ‖F z‖ ≤ ‖F 0‖ * Real.exp M)
    {z : ℂ} (h : ‖z‖ < R) :
    Real.log ‖F z‖ - Real.log ‖F 0‖ ≤ 2 * M * ‖z‖ / (R - ‖z‖) := by
  obtain ⟨g,hg,he,_⟩ := disc_log hR hd hz
  have h0 := mem_ball_self (x := (0 : ℂ)) hR
  have ha : Set.MapsTo (fun t ↦ g t - g 0) (ball 0 R) {x | x.re ≤ M} := by
    intro t ht
    have hl := Real.log_le_log (norm_pos_iff.mpr (hz t ht)) (hu t ht)
    rw [Real.log_mul (norm_ne_zero_iff.mpr (hz 0 h0)) (Real.exp_pos _).ne', Real.log_exp] at hl
    change (g t - g 0).re ≤ M
    rw [sub_re, he _ ht, he _ h0]
    linarith
  have hm := mem_ball_zero_iff.mpr h
  have hh := borelCaratheodory_zero hM (hg.sub_const (g 0)) ha hR hm (sub_self _)
  rw [← he z hm, ← he 0 h0, ← sub_re]
  exact (re_le_norm _).trans hh

def height (D : ℕ) := 8 + Real.log D + Real.log D / 2

theorem height_bound {D : ℕ} (h : 1 ≤ D) :
    2000 * (D : ℝ) * Real.sqrt D ≤ Real.exp (height D) := by
  have hd : (0 : ℝ) < D := by exact_mod_cast h
  have h8 : 2000 ≤ Real.exp 8 := by
    rw [show (8 : ℝ) = (8 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    exact le_trans (by norm_num : (2000 : ℝ) ≤ (2.7 : ℝ)^8)
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _)
  rw [height, Real.exp_add, Real.exp_add, Real.exp_log hd, ← Real.log_sqrt hd.le,
    Real.exp_log (Real.sqrt_pos.mpr hd)]
  gcongr

theorem sample_lower {F : ℂ → ℂ} {M : ℝ} (hM : 8 ≤ M)
    (hd : DifferentiableOn ℂ F (ball 0 (49/100)))
    (hz : ∀ z ∈ ball 0 (49/100), F z ≠ 0)
    (hu : ∀ z ∈ ball 0 (49/100), ‖F z‖ ≤ ‖F 0‖ * Real.exp M)
    (hl : ∀ t : ℝ, 0 < t → t ≤ ‖F t‖) :
    1 < (9/2) * Real.exp 1 * M * ‖F 0‖ := by
  have hm : 0 < M := by linarith
  let t := 2/(9*M)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t < 49/100 := by unfold t; rw [div_lt_iff₀ (by positivity)]; linarith
  have hnorm : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht.le]
  have hb := disc_growth (by norm_num) hm hd hz hu (z := t) (hnorm.trans_lt ht')
  rw [hnorm] at hb
  have he : 2*M*t/(49/100-t) < 1 := by
    rw [div_lt_iff₀ (by linarith)]
    unfold t
    field_simp
    linarith
  have hlog : Real.log t < 1 + Real.log ‖F 0‖ := by
    linarith [Real.log_le_log ht (hl t ht)]
  have ht0 := norm_pos_iff.mpr (hz 0 (mem_ball_self (by norm_num)))
  rw [Real.log_lt_iff_lt_exp ht, Real.exp_add, Real.exp_log ht0] at hlog
  unfold t at hlog
  rw [div_lt_iff₀ (by positivity)] at hlog
  linarith

end RhoFloor.Frontier.Track78
