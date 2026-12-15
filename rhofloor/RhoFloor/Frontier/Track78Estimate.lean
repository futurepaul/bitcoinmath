module

public import RhoFloor.Frontier.Track78IdealClass

/-! Effective discrepancy in a single ideal class. The leading coefficient comes
from the ideal-counting limit. Only the error uses the dilation argument. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Frontier.Track78

open NumberField NumberField.InfinitePlace NumberField.Units Ideal Filter
open scoped Topology

variable {D : ℕ} (h : Fundamental D)

def mainCoeff (D : ℕ) := Real.pi / Real.sqrt D

include h in
theorem sqrt_ge : 1 ≤ Real.sqrt D :=
  Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ D by have := h.large; omega))

include h in
theorem main_pos : 0 < mainCoeff D :=
  div_pos Real.pi_pos (lt_of_lt_of_le zero_lt_one (sqrt_ge h))

include h in
theorem class_limit (C : Cl D) :
    Tendsto (fun s : ℝ ↦ (classCount C s : ℝ) / s) atTop (𝓝 (mainCoeff D)) := by
  have ht := NumberField.Ideal.tendsto_norm_le_and_mk_eq_div_atTop (K D) C
  rw [real_places h, complex_places h, regulator_one h, torsion_two h, field_discr h] at ht
  unfold classCount mainCoeff
  convert ht using 2
  simp
  ring

theorem lattice_density {C : Cl D} {J : NI D} (hJ : ClassGroup.mk0 J = C⁻¹) :
    density (latticeIdeal h J) (embedding h) (2 * mainCoeff D / absNorm J.val) := by
  let m : ℝ := absNorm J.val
  have hm : 0 < m := Nat.cast_pos.mpr (absNorm_pos_of_nonZeroDivisors J)
  have hs : Tendsto (fun r : ℝ ↦ r^2) atTop atTop := tendsto_pow_atTop (by decide)
  have hl : Tendsto (fun r : ℝ ↦ (classCount C (r^2/m) : ℝ) * 2 / r^2)
      atTop (𝓝 (2 * mainCoeff D / m)) := by
    refine (((class_limit h C).comp (hs.atTop_div_const hm)).const_mul 2 |>.div_const m).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    simp only [Function.comp_apply]
    field_simp
  have h0 := tendsto_const_nhds (x := (1 : ℝ)) |>.div_atTop hs
  have hu := hl.add h0
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact_mod_cast (point_count h hJ hr).symm.trans_le (Nat.sub_le _ _)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have hl : Nat.card (points (latticeIdeal h J) (embedding h) r) ≤
        classCount C (r^2 / absNorm J.val) * 2 + 1 := by
      rw [← point_count h hJ hr]
      omega
    dsimp [m]
    exact_mod_cast hl

include h in
theorem small_ideal (C : Cl D) :
    ∃ J : NI D, ClassGroup.mk0 J = C⁻¹ ∧ (absNorm J.val : ℝ) ≤ Real.sqrt D := by
  obtain ⟨J,hJ,he⟩ := exists_ideal_in_class_of_norm_le C⁻¹
  refine ⟨J,hJ,he.trans ?_⟩
  rw [complex_places h, QuadraticAlgebra.finrank_eq_two, field_discr h]
  norm_num [Nat.factorial]
  field_simp
  nlinarith [Real.pi_gt_three, sqrt_ge h]

private theorem discrepancy_aux {c m d y r R n a : ℝ}
    (hc : 0 < c) (hm : 1 ≤ m) (hd : 1 ≤ d) (hy : 1 ≤ y)
    (hr : r = Real.sqrt m * y) (hR : R = 2*m*d)
    (h1 : 1 ≤ c*d) (hm' : m ≤ d)
    (hlo : 2*c/m * (r^2 - 2*r*R) ≤ n) (hhi : n ≤ 2*c/m * (r+R)^2)
    (hn : 2*a ≤ n) (hn' : n ≤ 2*a+1) :
    |a - c*y^2| ≤ 9*c*d^2*d*y := by
  have hm0 : 0 < m := by linarith
  have hd0 : 0 < d := by linarith
  have hy0 : 0 < y := by linarith
  have he : 2*c/m * r^2 = 2*(c*y^2) := by
    rw [hr, mul_pow, Real.sq_sqrt hm0.le]; field_simp
  have he' : r ≤ d*y := by
    rw [hr]; gcongr
    exact (Real.sqrt_le_iff.mpr ⟨hm0.le, by nlinarith⟩).trans hm'
  have hcross : 2*c/m * (2*r*R) ≤ 8*c*d^2*d*y := by
    rw [hR, show 2*c/m * (2*r*(2*m*d)) = 8*c*r*d by field_simp; ring]
    calc
      _ ≤ 8*c*(d*y)*d := by gcongr
      _ = 8*c*d^2*1*y := by ring
      _ ≤ _ := by gcongr
  have hsq : 2*c/m * R^2 ≤ 8*c*d^2*d*y := by
    rw [hR, show 2*c/m * (2*m*d)^2 = 8*c*d^2*m*1 by field_simp; ring]
    gcongr
  have hone : 1 ≤ c*d^2*d*y := by
    calc
      _ ≤ c*d := h1
      _ = c*1^2*d*1 := by ring
      _ ≤ _ := by gcongr
  rw [abs_le]
  constructor <;> linarith

include h in
theorem class_discrepancy (C : Cl D) {x : ℝ} (hx : 1 ≤ x) :
    |(classCount C x : ℝ) - mainCoeff D*x| ≤
      9 * mainCoeff D * D * Real.sqrt D * Real.sqrt x := by
  obtain ⟨J,hJ,hm⟩ := small_ideal h C
  let m : ℝ := absNorm J.val
  let d := Real.sqrt D
  let r := Real.sqrt m * Real.sqrt x
  let R := 2*m*d
  let n := Nat.card (points (latticeIdeal h J) (embedding h) r)
  have hm0 := absNorm_pos_of_nonZeroDivisors J
  have hm1 : 1 ≤ m := by unfold m; exact_mod_cast hm0
  have hm2 : 0 < m := by linarith
  have hd : 1 ≤ d := sqrt_ge h
  have hx0 : 0 < x := by linarith
  have hr : 0 < r := by unfold r; positivity
  have hc := main_pos h
  have hR : m * (1 + ‖embedding h QuadraticAlgebra.omega‖) ≤ R := by
    have : ‖embedding h QuadraticAlgebra.omega‖ ≤ d := omega_bound h
    unfold R
    nlinarith
  have hj : (absNorm J.val : Order D) ∈ latticeIdeal h J := by
    change orderEquiv h _ ∈ J.val
    rw [map_natCast]
    exact absNorm_mem _
  have hs := fun {t : ℝ} (ht : 0 < t) ↦ points_sandwich _ _
    (show 0 < 2 * mainCoeff D / m by positivity) (lattice_density h hJ) hm0 hj hR ht
  have hlo : 2*mainCoeff D/m * (r^2-2*r*R) ≤ n := by
    rcases lt_or_ge R r with hl | hl
    · have hl' := (hs (sub_pos.mpr hl)).2
      rw [sub_add_cancel] at hl'
      exact le_trans (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg R])
        (by positivity)) hl'
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by nlinarith))
        (Nat.cast_nonneg _)
  have eq : r^2 / m = x := by
    unfold r
    rw [mul_pow, Real.sq_sqrt hm2.le, Real.sq_sqrt hx0.le]
    field_simp
  have hn : n - 1 = classCount C x * 2 := by
    have hct := point_count h hJ hr.le
    rw [show r^2 / (absNorm J.val : ℝ) = x from eq] at hct
    exact hct
  have he : 1 ≤ mainCoeff D * d := by
    unfold mainCoeff
    rw [div_mul_cancel₀ _ (show d ≠ 0 by linarith)]
    linarith [Real.pi_gt_three]
  have hh := discrepancy_aux (n := (n : ℝ)) (a := (classCount C x : ℝ)) hc hm1 hd
    (Real.one_le_sqrt.mpr hx) (r := r) (R := R) rfl rfl he hm hlo (hs hr).1
    (by norm_cast; omega) (by norm_cast; omega)
  unfold d at hh
  rwa [Real.sq_sqrt hx0.le, Real.sq_sqrt (Nat.cast_nonneg D)] at hh

end RhoFloor.Frontier.Track78
