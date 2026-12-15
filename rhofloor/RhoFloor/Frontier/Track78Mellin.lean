module

public import Mathlib

/-! Mellin continuation with an explicit norm estimate for a square-root remainder. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Frontier.Track78

open Filter Asymptotics MeasureTheory Set Complex
open scoped Topology

def remainder (f : ℕ → ℝ) (c t : ℝ) : ℂ :=
  (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (f n : ℂ)) - c * (t : ℂ)

def transform (f : ℕ → ℝ) (c : ℝ) (s : ℂ) :=
  ∫ t : ℝ in Ioi 1, (t : ℂ)^(-s-1) * remainder f c t

variable {f : ℕ → ℝ} {c B : ℝ} {s : ℂ}

private theorem local_remainder (f : ℕ → ℝ) (c : ℝ) :
    LocallyIntegrableOn ((Ioi 1).indicator (remainder f c)) (Ioi 0) := by
  have h : LocallyIntegrableOn (remainder f c) (Ici 0) := by
    apply LocallyIntegrableOn.sub
    · simpa using (locallyIntegrableOn_mul_sum_Icc (fun n ↦ (f n : ℂ)) (m := 1)
        (le_refl (0 : ℝ)) (g := fun _ ↦ 1)
        (continuousOn_const.locallyIntegrableOn measurableSet_Ici))
    · exact (by fun_prop : ContinuousOn (fun t : ℝ ↦ (c : ℂ) * t) (Ici 0)).locallyIntegrableOn
        measurableSet_Ici
  apply (locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).mpr
  intro k hsub hk
  rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
    Measure.restrict_restrict measurableSet_Ioi]
  exact ((locallyIntegrableOn_iff isClosed_Ici.isLocallyClosed).mp h k
    (hsub.trans Ioi_subset_Ici_self) hk).mono_set inter_subset_right

private theorem cutoff_top (h : ∀ t : ℝ, 1 ≤ t → ‖remainder f c t‖ ≤ B * Real.sqrt t) :
    (Ioi 1).indicator (remainder f c) =O[atTop] fun t ↦ t ^ (-(-(1/2) : ℝ)) := by
  refine IsBigO.of_bound B ?_
  filter_upwards [eventually_gt_atTop 1] with t ht
  rw [indicator_of_mem (mem_Ioi.mpr ht), neg_neg, ← Real.sqrt_eq_rpow, Real.norm_of_nonneg
    (Real.sqrt_nonneg _)]
  exact h t ht.le

private theorem cutoff_bot (f : ℕ → ℝ) (c b : ℝ) :
    (Ioi 1).indicator (remainder f c) =O[𝓝[>] 0] fun t ↦ t ^ (-b) := by
  refine IsBigO.of_bound 0 ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
    with t ht
  rw [indicator_of_notMem (show t ∉ Ioi (1 : ℝ) from not_lt.mpr (le_of_lt ht)), norm_zero, zero_mul]

private theorem transform_mellin (f : ℕ → ℝ) (c : ℝ) (s : ℂ) :
    transform f c s = mellin ((Ioi 1).indicator (remainder f c)) (-s) := by
  unfold mellin transform
  simp_rw [smul_eq_mul, ← indicator_mul_right (Ioi 1) (fun t : ℝ ↦ (t : ℂ)^(-s-1)) (remainder f c)]
  rw [setIntegral_indicator measurableSet_Ioi, inter_eq_self_of_subset_right
    (Ioi_subset_Ioi zero_le_one)]

theorem transform_analytic (h : ∀ t : ℝ, 1 ≤ t → ‖remainder f c t‖ ≤ B * Real.sqrt t)
    (hs : 1/2 < s.re) : DifferentiableAt ℂ (transform f c) s := by
  have ha := mellin_differentiableAt_of_isBigO_rpow (local_remainder f c) (cutoff_top h)
    (s := -s) (by rw [neg_re]; linarith) (cutoff_bot f c (-s.re-1)) (by rw [neg_re]; linarith)
  simp_rw [show transform f c = fun z ↦ mellin ((Ioi 1).indicator (remainder f c)) (-z)
    from funext (transform_mellin _ _)]
  exact ha.comp s differentiableAt_id.neg

theorem transform_integrable (h : ∀ t : ℝ, 1 ≤ t → ‖remainder f c t‖ ≤ B * Real.sqrt t)
    (hs : 1/2 < s.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ)^(-s-1) * remainder f c t) (Ioi 1) := by
  have ha := mellinConvergent_of_isBigO_rpow (local_remainder f c) (cutoff_top h)
    (s := -s) (by rw [neg_re]; linarith) (cutoff_bot f c (-s.re-1)) (by rw [neg_re]; linarith)
  refine (IntegrableOn.mono_set ha (Ioi_subset_Ioi zero_le_one)).congr_fun ?_ measurableSet_Ioi
  intro t ht
  simp [ht]

theorem transform_bound (h : ∀ t : ℝ, 1 ≤ t → ‖remainder f c t‖ ≤ B * Real.sqrt t)
    (hs : 1/2 < s.re) : ‖transform f c s‖ ≤ B / (s.re - 1/2) := by
  have hlt : -s.re-1/2 < -1 := by linarith
  have hb := (integrableOn_Ioi_rpow_of_lt hlt zero_lt_one).const_mul B
  unfold transform
  refine (norm_integral_le_of_norm_le hb ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (1 : ℝ)))] with t ht
    have ht' : 0 < t := zero_lt_one.trans ht
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht', sub_re, neg_re, one_re]
    refine (mul_le_mul_of_nonneg_left (h t (le_of_lt ht)) (Real.rpow_nonneg ht'.le _)).trans_eq ?_
    rw [Real.sqrt_eq_rpow, mul_left_comm, ← Real.rpow_add ht']
    ring_nf
  · rw [integral_const_mul, integral_Ioi_rpow_of_lt hlt zero_lt_one, Real.one_rpow,
      show -s.re-1/2+1 = -(s.re-1/2) by ring, div_neg, neg_div, neg_neg, ← mul_div_assoc, mul_one]

def regular (f : ℕ → ℝ) (c : ℝ) (s : ℂ) : ℂ := s * (c + (s - 1) * transform f c s)

theorem regular_eq (ho : (fun n ↦ ∑ k ∈ Finset.Icc 1 n, f k) =O[atTop] fun n ↦ (n : ℝ) ^ (1 : ℝ))
    (hf : ∀ n, 0 ≤ f n) (h : ∀ t : ℝ, 1 ≤ t → ‖remainder f c t‖ ≤ B * Real.sqrt t)
    (hs : 1 < s.re) :
    regular f c s = (s-1) * LSeries (fun n ↦ f n) s := by
  have hs' : (-s).re < -1 := by simpa
  have hi := (integrableOn_Ioi_cpow_of_lt hs' zero_lt_one).const_mul (c : ℂ)
  have he : (∫ t : ℝ in Ioi 1, (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (f k : ℂ)) * (t : ℂ) ^ (-(s+1))) =
      transform f c s + (c : ℂ) * (-(1 : ℂ) ^ (-s + 1) / (-s + 1)) := by
    rw [← show (∫ t : ℝ in Ioi 1, (t : ℂ)^(-s)) = -(1 : ℂ)^(-s+1)/(-s+1) from
      by simpa using integral_Ioi_cpow_of_lt hs' zero_lt_one, ← integral_const_mul,
      transform, ← integral_add (transform_integrable h (by linarith : 1/2 < s.re)) hi]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
    rw [neg_add', show (t : ℂ)^(-s) = (t : ℂ)^(-s-1) * t by
      simpa using Complex.cpow_add (-s-1) 1 ht']
    unfold remainder
    ring
  have hne : -s+1 ≠ 0 := by
    intro hn
    have := congrArg Complex.re hn
    simp at this
    linarith
  rw [regular, LSeries_eq_mul_integral_of_nonneg _ zero_le_one hs ho hf, he, one_cpow]
  field_simp
  ring

end RhoFloor.Frontier.Track78
