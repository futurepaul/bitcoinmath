module
public import RhoFloor.Frontier.Track106Split
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

@[expose] public section
noncomputable section
namespace RhoFloor.Track106
open Finset Real

open Track103 ProbabilityTheory MeasureTheory Filter Topology
variable {I J : Type} [Fintype I] [Fintype J] {p r : ℝ}

-- w = m^(1/r) u, so the width cost is the ordinary p-power of u.
theorem signed_dual (h : HolderConjugate p r) (u m d : I → ℝ) (hm : ∀ i, 0 ≤ m i)
    (unit : ∑ i, |u i| ^ p ≤ 1) :
    ∑ i, u i * (m i ^ r⁻¹ * d i) ≤ (∑ i, m i * |d i| ^ r) ^ (1/r) := by
  have e (i : I) : |m i ^ r⁻¹ * d i| ^ r = m i * |d i| ^ r := by
    rw [abs_mul,abs_of_nonneg (rpow_nonneg (hm i) _),Real.mul_rpow (by exact rpow_nonneg (hm i) _) (abs_nonneg _),
      rpow_inv_rpow (hm i) h.symm.ne_zero]
  have b := inner_le_Lp_mul_Lq univ u (fun i => m i ^ r⁻¹ * d i) h
  simp_rw [e] at b
  exact b.trans (mul_le_of_le_one_left (rpow_nonneg (sum_nonneg fun i _ =>
    mul_nonneg (hm i) (by positivity)) _) (rpow_le_one (by positivity) unit h.one_div_nonneg))

theorem dual_attained (h : HolderConjugate p r) (d : I → ℝ) :
    ∃ u : I → ℝ, (∑ i, |u i|^p) = ∑ i, |d i|^r ∧ (∑ i, u i*d i) = ∑ i, |d i|^r := by
  refine ⟨fun i => if d i < 0 then - |d i|^(r-1) else |d i|^(r-1),?_,?_⟩
  · refine sum_congr rfl fun i _ => ?_
    dsimp only
    split <;> simp only [abs_neg,abs_of_nonneg (rpow_nonneg (abs_nonneg (d i)) _),
      ← rpow_mul (abs_nonneg (d i)),h.symm.sub_one_mul_conj]
  refine sum_congr rfl fun i _ => ?_
  have a := rpow_add' (abs_nonneg (d i)) (show r-1+1 ≠ 0 by simpa using h.symm.ne_zero)
  rw [sub_add_cancel,rpow_one] at a
  rw [a]
  dsimp only
  split <;> rename_i hi
  · rw [neg_mul,← mul_neg,← abs_of_neg hi]
  rw [abs_of_nonneg (le_of_not_gt hi)]

theorem full_ball [Nonempty I] [Nonempty J] (m : I → ℝ) (s : J → I → ℝ) (b : ℝ)
    (hm : ∀ i, 0 ≤ m i) (hs : ∀ j i, 0 ≤ s j i) :
    (∀ u ∈ laws I, ∃ j, ∑ i, u i * (m i/s j i)^(p-1) ≤ b) ↔
      ∃ μ ∈ laws J, ∀ i, ∑ j, μ j * (m i/s j i)^(p-1) ≤ b := by
  simp_rw [div_rpow (hm _) (hs _ _)]
  exact layout_minimax _ _ _

theorem pull_power (h : HolderConjugate p r) (u v : I → ℝ) {H b a : ℝ}
    (hh : 0 ≤ H) (ha : 0 ≤ a) (price : ∑ i, |u i|^p ≤ b)
    (lift : a ≤ H * |∑ i, u i*v i|^r) :
    a ≤ H * b^(1/(p-1)) * ∑ i, |v i|^r := by
  have _ := ha
  have hb : 0 ≤ b := le_trans (by positivity) price
  have bound := inner_le_Lp_mul_Lq univ (fun i => |u i|) (fun i => |v i|) h
  simp only [abs_abs,← abs_mul] at bound
  have q := (abs_sum_le_sum_abs _ _).trans bound
  apply lift.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hh
  apply (rpow_le_rpow (abs_nonneg _) q h.symm.nonneg).trans
  rw [Real.mul_rpow (by positivity) (by positivity),one_div,one_div,
    rpow_inv_rpow (by positivity) h.symm.ne_zero,← rpow_mul (by positivity),
    show p⁻¹*r = (p-1)⁻¹ by rw [h.conjugate_eq]; field_simp [h.ne_zero],one_div]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow (by positivity) price
    (inv_nonneg.mpr h.sub_one_pos.le)) (by positivity)

theorem coordinate_lift (A : I → J → ℝ) (B : I → J → ℝ) (θ : ℝ)
    (scalar : ∀ j, ∑ i, |A i j|^r ≤ θ * ∑ i, |B i j|^r) :
    ∑ i, ∑ j, |A i j|^r ≤ θ * ∑ i, ∑ j, |B i j|^r := by
  rw [sum_comm,sum_comm (f := fun i j => |B i j|^r),mul_sum]
  exact sum_le_sum fun j _ => scalar j

theorem gaussian_projection {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (L : StrongDual ℝ E)
    (hr : 0 < r) :
    (∫ x, |L x|^r ∂stdGaussian E) =
      (‖L‖^2)^(r/2) * ∫ t : ℝ, |t|^r ∂gaussianReal 0 1 := by
  have eq : (stdGaussian E).map L = (gaussianReal 0 1).map (fun t => ‖L‖ * t) := by
    rw [IsGaussian.map_eq_gaussianReal,variance_dual_stdGaussian,integral_strongDual_stdGaussian,
      gaussianReal_map_const_mul,mul_zero,mul_one]
    congr 1
    ext
    simp
  have e := congrArg (fun μ : Measure ℝ => ∫ t, |t|^r ∂μ) eq
  rw [integral_map (by fun_prop) (by fun_prop),integral_map (by fun_prop) (by fun_prop)] at e
  rw [e,rpow_div_two_eq_sqrt _ (by positivity),sqrt_sq (norm_nonneg _),← integral_const_mul]
  simp_rw [abs_mul,abs_of_nonneg (norm_nonneg _),Real.mul_rpow (norm_nonneg _) (abs_nonneg _)]

theorem power_obstruction (s : I → ℝ) (hr : 1 ≤ r) (pos : ∀ i, 0 ≤ s i)
    {c θ M α : ℝ} (hc : 0 ≤ c) [Nonempty I]
    (sep : (Fintype.card I : ℝ)*c ≤ ∑ i, s i)
    (back : ∑ i, (s i)^r ≤ Fintype.card I * θ * M^α) :
    c^r ≤ θ*M^α := by
  have n : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have j := rpow_sum_le_const_mul_sum_rpow univ s hr
  simp_rw [card_univ,abs_of_nonneg (pos _)] at j
  have e := (rpow_le_rpow (by positivity) sep (by linarith : 0 ≤ r)).trans
    (j.trans (mul_le_mul_of_nonneg_left back (by positivity)))
  rw [Real.mul_rpow n.le hc,rpow_sub_one n.ne'] at e
  field_simp at e
  exact e

theorem whole_girth {D V H Z : Type} [Fintype D] [Nonempty D] [Fintype V] [Nonempty V]
    [DecidableEq V] [Fintype H] [Fintype Z] [DecidableEq Z] {σ : D → Equiv.Perm V} {M : ℕ}
    (thin : Thin σ M) {μ : H → ℝ} (hp : μ ∈ laws H) (layout : H → V → Z)
    (cap : ∀ h z, #{x | layout h x = z} ≤ M) (hr : 1 ≤ r) (θ : ℝ)
    (test : ∑ a : D × V, separation μ layout (σ a.1 a.2) a.2 ^ r ≤
      Fintype.card (D × V) * θ * (M:ℝ)^(r/max 2 r)) :
    (1-1/(Fintype.card D : ℝ))^r ≤ θ*(M:ℝ)^(r/max 2 r) := by
  have d : 1 ≤ (Fintype.card D : ℝ) := by exact_mod_cast Fintype.card_pos
  refine power_obstruction _ hr (fun a => sum_nonneg fun i _ =>
    mul_nonneg (hp.1 i) (by split <;> norm_num)) (by rw [sub_nonneg,div_le_iff₀ (by linarith)]; linarith) ?_ test
  apply le_trans _ (mean_separation thin hp layout cap)
  rw [Fintype.card_prod,Nat.cast_mul]
  have d' : 0 < (Fintype.card D : ℝ) := by linarith
  field_simp
  exact le_of_eq (by ring)

theorem repeated_floor (hr : 0 < r) {c k ν : ℝ} (hc : 0 < c) (hn : 0 < ν)
    (every : ∀ l : ℕ, c ≤ ((2:ℝ)^(-r*ν))^l * ((2:ℝ)^(k*(r/max 2 r)))^l) :
    max 2 r ≤ k/ν := by
  have h : 1 ≤ (2:ℝ)^(-r*ν) * (2:ℝ)^(k*(r/max 2 r)) := by
    by_contra! bad
    obtain ⟨l,hl⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) bad).eventually
      (gt_mem_nhds hc)).exists
    rw [mul_pow] at hl
    exact (not_lt_of_ge (every l)) hl
  rw [← rpow_add (by norm_num : (0:ℝ) < 2),← rpow_zero (2:ℝ),rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 2)] at h
  have e := h
  rw [le_div_iff₀ hn]
  field_simp at e
  nlinarith

theorem minimizing_p (hp : 1 < p) :
    (max 2 (p/(p-1)) = 2 ↔ 2 ≤ p) ∧
    (p/(p-1) = 2 ↔ p = 2) ∧ max 2 ((3:ℝ)/(3-1)) = 2 := by
  rw [max_eq_left_iff,div_le_iff₀ (by linarith),div_eq_iff (by linarith : p-1 ≠ 0)]
  exact ⟨by constructor <;> intro <;> linarith,by constructor <;> intro <;> linarith,by norm_num⟩

end RhoFloor.Track106
