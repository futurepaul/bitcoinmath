module
public import RhoFloor.Frontier.Track106Dual

@[expose] public section
noncomputable section
namespace RhoFloor.Track106
open Finset Real

open ProbabilityTheory MeasureTheory Track103
variable {p r : ℝ} {I J : Type} [Fintype I] [Fintype J]

theorem gaussian_positive (hr : 0 < r) :
    0 < ∫ t : ℝ, |t|^r ∂gaussianReal 0 1 := by
  have h := (IsGaussian.memLp_dual (gaussianReal 0 1) (ContinuousLinearMap.id ℝ ℝ) (ENNReal.ofReal r)
    ENNReal.ofReal_ne_top).integrable_norm_rpow'
  simp only [ContinuousLinearMap.id_apply,Real.norm_eq_abs,ENNReal.toReal_ofReal hr.le] at h
  rw [integral_pos_iff_support_of_nonneg (fun _ => by positivity) h]
  have e : Function.support (fun x : ℝ => |x|^r) = ({0} : Set ℝ)ᶜ := by
    ext t
    simp [Function.mem_support,hr.ne']
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [e,measure_compl (measurableSet_singleton _) (measure_ne_top _ _)]
  simp

theorem gaussian_lift {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (hr : 0 < r)
    (L : I → StrongDual ℝ E) (R : J → StrongDual ℝ E) (u : I → ℝ) (v : J → ℝ)
    (scalar : ∀ x, ∑ i, u i * |L i x|^r ≤ ∑ j, v j * |R j x|^r) :
    ∑ i, u i*(‖L i‖^2)^(r/2) ≤ ∑ j, v j*(‖R j‖^2)^(r/2) := by
  have ok (a : ℝ) (A : StrongDual ℝ E) :
      Integrable (fun x => a * |A x|^r) (stdGaussian E) := by
    simpa only [Real.norm_eq_abs,ENNReal.toReal_ofReal hr.le] using
      ((IsGaussian.memLp_dual (stdGaussian E) A (ENNReal.ofReal r)
        ENNReal.ofReal_ne_top).integrable_norm_rpow').const_mul a
  have h := integral_mono (integrable_finsetSum univ (fun i _ => ok (u i) (L i)))
    (integrable_finsetSum univ (fun j _ => ok (v j) (R j))) scalar
  rw [integral_finsetSum univ (fun i _ => ok (u i) (L i)),
    integral_finsetSum univ (fun j _ => ok (v j) (R j))] at h
  simp_rw [integral_const_mul,gaussian_projection _ hr,← mul_assoc,← sum_mul] at h
  exact le_of_mul_le_mul_right h (gaussian_positive hr)

theorem slot_identity (h : HolderConjugate p r) (w a s x : ℝ) (hw : 0 ≤ w) (ha : 0 ≤ a)
    (hs : 0 ≤ s) (kill : s = 0 → x = 0) :
    (w*(a/s)^(p-1))^p⁻¹ * ((w*s)^r⁻¹*x) = a^r⁻¹*(w*x) := by
  by_cases z : s = 0
  · simp [kill z]
  have e : (p-1)*p⁻¹ = r⁻¹ := by rw [← h.div_conj_eq_sub_one]; field_simp [h.ne_zero,h.symm.ne_zero]
  rw [Real.mul_rpow hw (rpow_nonneg (div_nonneg ha hs) _),← rpow_mul (div_nonneg ha hs),e,
    div_rpow ha hs,Real.mul_rpow hw hs]
  have inv := rpow_pos_of_pos (lt_of_le_of_ne hs (Ne.symm z)) r⁻¹
  have eq : w^p⁻¹ * w^r⁻¹ = w := by
    rw [← rpow_add' hw (by rw [h.inv_add_inv_eq_one]; norm_num),h.inv_add_inv_eq_one,rpow_one]
  field_simp
  simp only [one_div]
  linear_combination a^r⁻¹ * x * eq

theorem weighted_slots (h : HolderConjugate p r) (w s x : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ i, 0 ≤ s i) (erase : ∀ i, s i = 0 → x i = 0) {a b H : ℝ}
    (ha : 0 ≤ a) (hh : 0 ≤ H) (price : ∑ i, w i*(a/s i)^(p-1) ≤ b) :
    H*(a*|∑ i, w i*x i|^r) ≤ H*b^(1/(p-1))*∑ i, w i*s i*|x i|^r := by
  let u := fun i => (w i*(a/s i)^(p-1))^p⁻¹
  let v := fun i => (w i*s i)^r⁻¹*x i
  have cost : ∑ i, |u i|^p ≤ b := by
    apply le_trans _ price
    refine sum_le_sum fun i _ => ?_
    have e := mul_nonneg (hw i) (rpow_nonneg (div_nonneg ha (hs i)) (p-1))
    unfold u
    rw [abs_of_nonneg (rpow_nonneg e _),rpow_inv_rpow e h.ne_zero]
  have energy (i : I) : |v i|^r = w i*s i*|x i|^r := by
    have e := mul_nonneg (hw i) (hs i)
    unfold v
    rw [abs_mul,abs_of_nonneg (rpow_nonneg e _),Real.mul_rpow (rpow_nonneg e _) (abs_nonneg _),
      rpow_inv_rpow e h.symm.ne_zero]
  have pair : (∑ i, u i*v i) = a^r⁻¹*(∑ i, w i*x i) := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => slot_identity h _ _ _ _ (hw i) ha (hs i) (erase i)
  have e := pull_power h u v hh (show 0 ≤ H*(a*|∑ i, w i*x i|^r) by positivity) cost (by
    rw [pair,abs_mul,abs_of_nonneg (rpow_nonneg ha _),Real.mul_rpow (rpow_nonneg ha _) (abs_nonneg _),
      rpow_inv_rpow ha h.symm.ne_zero])
  simpa only [energy] using e

theorem regimes (hr : 1 < r) :
    (2 ≤ r → r/max 2 r = 1) ∧ (r < 2 → r/max 2 r = r/2) := by
  constructor
  · intro e; rw [max_eq_right e,div_self (by linarith : r ≠ 0)]
  intro e; rw [max_eq_left e.le]

end RhoFloor.Track106
