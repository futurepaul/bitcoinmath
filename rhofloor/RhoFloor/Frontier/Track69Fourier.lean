module

public import RhoFloor.Frontier.Track69Bounds
import all RhoFloor.Frontier.Track6

/-! Exact finite Fourier norms and the two conservation inequalities. -/

@[expose] public section

namespace RhoFloor.Frontier.Track69

set_option exponentiation.threshold 1024

open Finset RhoFloor.ForsterSignRankFloor
open RhoFloor.FixedGenWeilTransferFloor hiding p521_p p521_n p521_b p521_a p521_Gx p521_Gy
open RhoFloor.GoldreichLevin RhoFloor.PTFFloor
open RhoFloor.Frontier.Track6
open RhoFloor.BitcoinPQShrincsVsP521Floor RhoFloor.WeilCharSumEngine

private theorem plateau_l1 {q : ℕ} [NeZero q] (ho : Odd q)
    (hinj : Function.Injective (plateauFreq1D q)) :
    ∑ a : ZMod q, ‖zmodNormFourier (fun t => (plateauMask q t : ℂ)) a‖ = 11 / 10 := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hfour (a : ZMod q) :
      zmodNormFourier (fun t => (plateauMask q t : ℂ)) a =
        ∑ j, if a = -plateauFreq1D q j then plateauCoeff1D j else 0 := by
    unfold zmodNormFourier zmodFourier
    simp_rw [plateauMask_eq_exp ho, sum_mul]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp_rw [mul_assoc, ← AddChar.map_add_eq_mul, ← add_mul, ← mul_sum, sum_stdAddChar_mul]
    simp only [add_comm (plateauFreq1D q j), add_eq_zero_iff_eq_neg]
    split_ifs <;> field_simp; ring
  have hnorm (a : ZMod q) :
      ‖zmodNormFourier (fun t => (plateauMask q t : ℂ)) a‖ =
        ∑ j, if a = -plateauFreq1D q j then ‖plateauCoeff1D j‖ else 0 := by
    rw [hfour]
    by_cases hex : ∃ j, a = -plateauFreq1D q j
    · obtain ⟨j, rfl⟩ := hex
      simp [hinj.eq_iff]
    · push Not at hex
      simp [hex]
  simp_rw [hnorm]
  rw [sum_comm]
  simpa using plateauCoeff1D_L1

/-- Both scalar and ordinate spectra have four distinct lines. -/
theorem p521_plateau_fourier :
    (∑ a : ZMod p521_n, ‖zmodNormFourier (fun t => (plateauMask p521_n t : ℂ)) a‖ = 11 / 10) ∧
    (∑ a : ZMod p521_p, ‖zmodNormFourier (fun t => (plateauMask p521_p t : ℂ)) a‖ = 11 / 10) := by
  refine ⟨plateau_l1 (Nat.odd_iff.mpr (by decide)) ?_, plateau_l1 (Nat.odd_iff.mpr (by decide)) ?_⟩
  all_goals intro i j; fin_cases i <;> fin_cases j <;> decide

theorem p521_paired_fourier :
    ∑ α : ZMod p521_n, ∑ η : ZMod p521_p,
      ‖zmod2DNormFourier (fun xy =>
        ((plateauMask p521_n xy.1 * plateauMask p521_p xy.2 : ℝ) : ℂ)) α η‖ = 121 / 100 := by
  have h (α : ZMod p521_n) (η : ZMod p521_p) :
      zmod2DNormFourier (fun xy =>
        ((plateauMask p521_n xy.1 * plateauMask p521_p xy.2 : ℝ) : ℂ)) α η =
      zmodNormFourier (fun k => (plateauMask p521_n k : ℂ)) α *
        zmodNormFourier (fun y => (plateauMask p521_p y : ℂ)) η := by
    unfold zmod2DNormFourier zmodNormFourier zmodFourier
    rw [mul_inv, mul_mul_mul_comm _ (∑ _ : ZMod p521_n, _) _ (∑ _ : ZMod p521_p, _), sum_mul_sum]
    refine congrArg (fun z : ℂ => (p521_n : ℂ)⁻¹ * (p521_p : ℂ)⁻¹ * z) ?_
    refine sum_congr rfl fun k _ => sum_congr rfl fun y _ => ?_
    simp only [Complex.ofReal_mul]; ring
  simp_rw [h, norm_mul, ← mul_sum, ← sum_mul, p521_plateau_fourier.1, p521_plateau_fourier.2]
  norm_num

def MaskWalls (q : ℕ) [NeZero q] : Prop :=
  (∀ w : ZMod q → ℝ, w 0 = 0 → (∀ t, 0 ≤ w t * oddParitySign q t) →
    (q : ℝ)⁻¹ * ∑ t, |w t| ≤ (∑ α, ‖zmodNormFourier (fun t => (w t : ℂ)) α‖) *
      ((Real.cos (Real.pi / (2 * q)) / Real.sin (Real.pi / (2 * q))) / q)) ∧
  (∀ w : ZMod q → ℝ, w 0 = 0 → (q : ℝ)⁻¹ * ∑ t, |w t| ≤
    ∑ α ∈ (univ : Finset (ZMod q)).erase 0, ‖zmodNormFourier (fun t => ((|w t| : ℝ) : ℂ)) α‖)

theorem p521_walls : MaskWalls p521_p ∧ MaskWalls p521_n := by
  constructor <;> exact ⟨(wall6A_1d_oddSine_light_to_L1_optimal
    (Nat.odd_iff.mpr (by decide)) (by decide)).1, wall6B_zeroCrossing_flattening_wall⟩

end RhoFloor.Frontier.Track69
