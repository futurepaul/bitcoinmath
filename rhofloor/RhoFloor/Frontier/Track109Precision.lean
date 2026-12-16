module
public import RhoFloor.Frontier.Track109Thinning
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section
noncomputable section
namespace RhoFloor.Track109

open Finset Real
variable {I : Type} [Fintype I]

def dyadic (H : ℕ) (w : I → ℝ) := ∑ i, ⌊2^H*w i⌋₊

theorem exponential_precision (h p : ℕ) (paths : Fintype.card I ≤ 2^h)
    (w : I → ℝ) (pos : ∀ i, 0 ≤ w i) :
    let D : ℝ := 2^(h+p)
    0 ≤ (∑ i, w i) - dyadic (h+p) w / D ∧
    (∑ i, w i) - dyadic (h+p) w / D ≤ 1/2^p ∧
    ((∑ i, w i) = 0 → dyadic (h+p) w = 0) := by
  intro D
  have hd : 0 < D := by unfold D; positivity
  have bounds (i) : 0 ≤ D*w i - ⌊D*w i⌋₊ ∧ D*w i - ⌊D*w i⌋₊ ≤ 1 :=
    ⟨sub_nonneg.mpr (Nat.floor_le (mul_nonneg hd.le (pos i))),
      by linarith [Nat.lt_floor_add_one (D*w i)]⟩
  have lo := sum_nonneg (s := univ) fun i _ => (bounds i).1
  have hi := sum_le_sum (s := univ) fun i _ => (bounds i).2
  rw [sum_sub_distrib,← mul_sum] at lo hi
  rw [sum_const,card_univ,nsmul_eq_mul,mul_one] at hi
  have eq : (dyadic (h+p) w : ℝ) = ∑ i, (⌊D*w i⌋₊ : ℝ) := by simp [dyadic,D]
  refine ⟨?_,?_,?_⟩
  · rw [eq,sub_nonneg,div_le_iff₀' hd]; linarith
  · rw [eq,sub_div' hd.ne',div_le_iff₀ hd]
    rw [mul_comm (∑ i, w i)]
    apply hi.trans
    have e : 1/(2:ℝ)^p * D = 2^h := by unfold D; rw [pow_add]; field_simp
    rw [e]; exact_mod_cast paths
  · intro z
    rw [z,mul_zero] at lo
    have : (dyadic (h+p) w : ℝ) ≤ 0 := by rw [eq]; linarith
    exact Nat.eq_zero_of_le_zero (by exact_mod_cast this)

theorem product_loss (w : I → ℝ) {δ : ℝ}
    (bounds : ∀ i, 0 ≤ w i ∧ w i ≤ 1 ∧ 1-w i ≤ δ) :
    1 - ∏ i, w i ≤ Fintype.card I * δ := by
  classical
  suffices ∀ s : Finset I, 1 - ∏ i ∈ s, w i ≤ (#s:ℝ)*δ by simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha,card_insert_of_notMem ha]
    push_cast
    have h : ∏ i ∈ s, w i ≤ 1 := prod_le_one₀ (fun i _ => (bounds i).1) (fun i _ => (bounds i).2.1)
    nlinarith [(bounds a).2.1,(bounds a).2.2]

theorem log_cell {x y γ : ℝ} (step : |x-y| ≤ 2*γ) (small : γ ≤ 1/8) :
    |exp x - exp y| ≤ 4*γ*exp y := by
  have h := abs_le.mp step
  have c := abs_le.mp (abs_exp_sub_one_sub_id_le (x := x-y) (by linarith))
  have sq : (x-y)^2 ≤ 4*γ^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr h.1)]
  have g : 0 ≤ γ := by linarith [abs_nonneg (x-y)]
  have m : |exp (x-y)-1| ≤ 4*γ := abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  convert mul_le_mul_of_nonneg_right m (exp_pos y).le using 1
  rw [← abs_of_pos (exp_pos y),← abs_mul,sub_mul,one_mul,exp_sub,div_mul_cancel₀ _ (exp_pos y).ne']
  rw [abs_of_pos (exp_pos y)]

theorem precision_budget (w approx : I → ℝ) {η γ δ : ℝ}
    (unit : ∑ i, w i = 1)
    (e : 16*γ ≤ η) (loss : Fintype.card I*δ ≤ η/2)
    (per : ∀ i, |approx i-w i| ≤ 8*γ*w i + δ) :
    |(∑ i, approx i)-1| ≤ η := by
  have base := abs_sum_le_sum_abs (fun i => approx i-w i) univ
  have h := base.trans (sum_le_sum (s := univ) (fun i _ => per i))
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,unit] at h
  linarith

-- On a full row rank tight subsystem the advice solves a Gram system.
theorem tight_rows {J : Type} [Fintype J] [DecidableEq J]
    (A : Matrix J I ℝ) (d : J → ℝ)
    (h : IsUnit (A*A.transpose).det) :
    A.mulVec (A.transpose.mulVec ((A*A.transpose)⁻¹.mulVec d)) = d := by
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ h,Matrix.one_mulVec]

theorem bit_schedule (h p : ℕ) :
    (p+8)*(p+8+Nat.log 2 (p+8)+1) + h+p+8 ≤ (h+2*p+20)^2 := by
  have u := Nat.log_le_self 2 (p+8)
  nlinarith

end RhoFloor.Track109
