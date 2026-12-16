module
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.ZMod.Basic

@[expose] public section
noncomputable section
namespace RhoFloor.Track101
open Real Filter Topology Finset

def ell (u : ℝ) := 2/(3-u^2)
def price (u : ℝ) := (2+ell u*(1-u+u^2))*3/4
def optimum := 1+√13/4

theorem tuning {u : ℝ} (hu : 0 < u) (hv : u < 1) :
    2/ell u+u^2 = 3 ∧
    ell u*(1-u)+ell u*u+(1-ell u*u*(1-u))+1 = price u*(4/3) := by
  have h : 0 < 3-u^2 := by nlinarith
  unfold price ell
  constructor <;> field_simp <;> ring

-- The only geometric inputs are the two CAT(0) segment inequalities, the
-- midpoint quadrilateral inequality and the triangle through U and V.
theorem six_party {u AB CD AC AM CM DN BC BN CN DM AU BV MN : ℝ}
    (hu : 0 < u) (hv : u < 1) (hAB : 0 ≤ AB)
    (left : AU^2+u*(1-u)*CM^2 ≤ (1-u)*AC^2+u*AM^2)
    (right : BV^2+u*(1-u)*CN^2 ≤ (1-u)*BC^2+u*BN^2)
    (quad : CD^2+MN^2 ≤ CM^2+CN^2+DM^2+DN^2)
    (tri : AB ≤ AU+BV+u*MN) :
    AB^2/3+CD^2 ≤ ell u*(1-u)*(AC^2+BC^2)+ell u*u*(AM^2+BN^2)+
      (1-ell u*u*(1-u))*(CM^2+CN^2)+DN^2+DM^2 := by
  have h : 0 < 3-u^2 := by nlinarith
  have e : 0 ≤ ell u := by unfold ell; positivity
  have c : (AU+BV+u*MN)^2 ≤ 3*(ell u*(AU^2+BV^2)+MN^2) := by
    unfold ell
    field_simp
    linarith only [sq_nonneg (u*(AU+BV)-(3-u^2)*MN),sq_nonneg (AU-BV)]
  linarith only [quad,c,pow_le_pow_left₀ hAB tri 2,mul_le_mul_of_nonneg_left left e,
    mul_le_mul_of_nonneg_left right e]

theorem minimum {u : ℝ} (hu : 0 < u) (hv : u < 1) :
    optimum ≤ price u ∧ (price u = optimum ↔ u = 4-√13) := by
  have h : 0 < 3-u^2 := by nlinarith
  have hp : 0 < optimum := by unfold optimum; positivity
  have e : (price u-optimum)*(3-u^2) = optimum*(u-(4-√13))^2 := by
    unfold price ell optimum
    field_simp
    have he := sq_sqrt (show (0:ℝ) ≤ 13 by norm_num)
    linear_combination (norm := ring) (4-2*u-√13)*he
  have hn := mul_nonneg hp.le (sq_nonneg (u-(4-√13)))
  constructor
  · exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (e ▸ hn) h)
  constructor
  · intro eq
    rw [eq,sub_self,zero_mul] at e
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp e.symm).resolve_left hp.ne'))
  · intro eq
    rw [eq] at h ⊢
    rw [eq,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero] at e
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right h.ne')

theorem optimal_value :
    0 < 4-√13 ∧ 4-√13 < 1 ∧ price (4-√13) = optimum ∧
    optimum < 135/71 ∧ (135:ℝ)/71 < 31/16 := by
  have e := sq_sqrt (show (0:ℝ) ≤ 13 by norm_num)
  have h := sqrt_nonneg (13:ℝ)
  have a : 0 < 4-√13 := by nlinarith
  have b : 4-√13 < 1 := by nlinarith
  exact ⟨a,b,(minimum a b).2.mpr rfl,by unfold optimum; nlinarith,by norm_num⟩

theorem retune :
    let u : ℝ := 2/5
    price u = 135/71 ∧ ell u*(1-u)/price u = 30/135 ∧ ell u*u/price u = 20/135 ∧
      (1-ell u*u*(1-u))/price u = 59/135 ∧ 1/price u = 71/135 := by
  norm_num [price,ell]

-- Reflection supplies the other four lengths. The plane can be scaled by
-- the common length without affecting its Rayleigh quotient.
theorem plane_edges (s h : ℝ) :
    ((s+√3*h)/2)^2+((h+√3*s)/2-h)^2 = s^2+h^2 ∧
    ((s+√3*h)/2-s)^2+((h+√3*s)/2)^2 = s^2+h^2 ∧
    (0-s)^2+(h-0)^2 = s^2+h^2 ∧ (0+s)^2+(-h-0)^2 = s^2+h^2 := by
  have e := sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  constructor
  · linear_combination (h^2/4+s^2/4)*e
  refine ⟨?_,by ring,by ring⟩
  linear_combination (h^2/4+s^2/4)*e

theorem plane_tight :
    ∃ s h : ℝ, 0 < s ∧ 0 < h ∧
      (s+√3*h)^2/3+4*h^2 = ((8+2*√13)/3)*(s^2+h^2) ∧
      (∀ C : ℝ, (s+√3*h)^2/3+4*h^2 ≤ C*(8/3)*(s^2+h^2) → optimum ≤ C) := by
  let s := 2*√13-7
  have h := sq_sqrt (show (0:ℝ) ≤ 13 by norm_num)
  have t := sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hs : 0 < s := by unfold s; nlinarith [sqrt_nonneg (13:ℝ)]
  have e : (s+√3*√3)^2/3+4*√3^2 = ((8+2*√13)/3)*(s^2+√3^2) := by
    rw [mul_self_sqrt (by norm_num),t]
    unfold s
    linear_combination (28/3-8*√13/3)*h
  refine ⟨s,√3,hs,by positivity,e,?_⟩
  intro C hc
  rw [e] at hc
  have he := le_of_mul_le_mul_right hc (show 0 < s^2+√3^2 by positivity)
  unfold optimum
  linarith

theorem relaxed_improvement :
    let old := logb 2 (32/31)/2
    let new := logb 2 (2/optimum)/2
    old/(11+old) < new/(6+new) := by
  intro old new
  have p : 0 < optimum := by unfold optimum; positivity
  have q : optimum < 31/16 := optimal_value.2.2.2.1.trans optimal_value.2.2.2.2
  have ho : 0 < old := by unfold old; exact half_pos (logb_pos (by norm_num) (by norm_num))
  have hn : old < new := by
    unfold old new
    apply div_lt_div_of_pos_right _ (by norm_num)
    exact logb_lt_logb (by norm_num : (1:ℝ) < 2) (by norm_num)
      ((lt_div_iff₀ p).mpr (by linarith))
  rw [div_lt_div_iff₀ (by positivity) (by linarith)]
  linarith

end RhoFloor.Track101
