module

public import RhoFloor.Frontier.Track69Transfer
public import RhoFloor.Frontier.Track69Bounds
import all RhoFloor.Frontier.Track6

/-! Gram bounds for the 396 low bits and 124 high bits of a 520-bit abscissa. -/

@[expose] public section

namespace RhoFloor.Frontier.Track69

set_option exponentiation.threshold 1024

open Finset RhoFloor.ForsterSignRankFloor
open RhoFloor.FixedGenWeilTransferFloor hiding p521_p p521_n p521_b p521_a p521_Gx p521_Gy
open RhoFloor.GoldreichLevin RhoFloor.PTFFloor
open RhoFloor.Frontier.Track6
open RhoFloor.BitcoinPQShrincsVsP521Floor RhoFloor.WeilCharSumEngine

abbrev Row := Fin (2 ^ 396)
abbrev Col := Fin (2 ^ 124)
abbrev Curve := PrimeWeierstrassFixedGen p521_p p521_n

def Correct (E : Curve) (F : Row → Col → Bool) : Prop :=
  ∀ u v, E.isValidX (boxX p521_p 396 124 u v) → F u v = E.yEvenLsb (boxX p521_p 396 124 u v)

def splitMatrix (f : ZMod p521_p → ℝ) : Matrix Row Col ℝ :=
  Matrix.of fun u v => f (boxX p521_p 396 124 u v)

noncomputable def scale : ℝ := Real.sqrt ((2 : ℝ) ^ 396 * 2 ^ 124)

private theorem box_lt : 2 ^ (396 + 124) < p521_p := by decide
private theorem twice_lt : 2 * 2 ^ 124 < p521_p := by decide

theorem gram (f : ZMod p521_p → ℝ) {D C t : ℝ} (hd : 0 ≤ D) (hc : 0 ≤ C) (ht : 0 ≤ t)
    (hdiag : ∀ I : Finset (ZMod p521_p), IsArithProgression I → I.card = 2 ^ 396 →
      ∑ x ∈ I, f x ^ 2 ≤ D)
    (hoff : ∀ c : ZMod p521_p, c ≠ 0 → ∀ ξ : ZMod p521_p,
      ‖∑ x : ZMod p521_p, (ZMod.stdAddChar (ξ * x) : ℂ) * (f x : ℂ) * (f (x + c) : ℂ)‖ ≤
        C * Real.sqrt (p521_p : ℝ))
    (hnum : D + 2 ^ 124 * (C * rootBound * (176627 / 1000)) ≤ t ^ 2 * (2 ^ 396 * 2 ^ 124)) :
    HasOpNormLe (splitMatrix f) (t * scale) := by
  have hr := mul_le_mul_of_nonneg_left sqrt_p_le hc
  have hop := boxX_mat_hasOpNormLe_of_complete_corr (by decide) (by decide) box_lt twice_lt
    f hd (mul_nonneg hc (Real.sqrt_nonneg _ ) |>.trans hr)
    hdiag (fun c h ξ => (hoff c h ξ).trans hr)
  refine hasOpNormLe_of_sq_norm_bound ht hop (le_trans ?_ hnum)
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left completion124 ((mul_nonneg hc (Real.sqrt_nonneg _)).trans hr))
    (by positivity)) _

theorem chi_norm (E : Curve) :
    HasOpNormLe (chiMat p521_p E.a_c E.b_c 396 124) ((25390 / 10 ^ 23 : ℝ) * scale) := by
  have h := chiMat_hasOpNormLe_freqSplit E.hp5 E.a_c E.b_c (by decide) box_lt twice_lt
  refine hasOpNormLe_of_sq_norm_bound (by positivity) h ?_
  rw [mul_assoc 6]
  refine (add_le_add_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left column_factor (by norm_num : (0 : ℝ) ≤ 6))
    (by norm_num : (0 : ℝ) ≤ 2 ^ 124 - 1)) _).trans ?_
  norm_num [rootBound]

theorem valid_column (E : Curve) {I : Finset (ZMod p521_p)} (hi : IsArithProgression I)
    (hc : I.card = 2 ^ 396) :
    ∑ x ∈ I, (if E.isValidX x then (1 : ℝ) else 0) ≤ 2 ^ 396 / 2 + 2 ^ 270 := by
  have h := col_valid_sum_le E (by decide) box_lt twice_lt hi hc
  rw [mul_assoc (3 / 2 : ℝ)] at h
  exact h.trans (add_le_add_right ((mul_le_mul_of_nonneg_left column_factor
    (by norm_num : (0 : ℝ) ≤ 3 / 2)).trans (by norm_num [rootBound])) _)

private theorem small_column (f : ZMod p521_p → ℝ)
    (hf : ∀ ξ : ZMod p521_p,
      ‖∑ x : ZMod p521_p, (ZMod.stdAddChar (ξ * x) : ℂ) * (f x : ℂ)‖ ≤
        3 * Real.sqrt (p521_p : ℝ))
    {I : Finset (ZMod p521_p)} (hi : IsArithProgression I) (hc : I.card = 2 ^ 396) :
    |∑ x ∈ I, f x| ≤ 2 ^ 270 := by
  have h := col_single_sum_le (by decide) (by decide) box_lt twice_lt f (by positivity) hf hi hc
  rw [mul_assoc] at h
  exact h.trans ((mul_le_mul_of_nonneg_left column_factor (by norm_num : (0 : ℝ) ≤ 3)).trans
    (by norm_num [rootBound]))

/-- Use the E1 second moment and the pointwise variance estimate to improve both diagonals. -/
theorem sine_diagonals (E : Curve) (h1 : HasLangSheafEllipticBound E)
    {I : Finset (ZMod p521_p)} (hi : IsArithProgression I) (hc : I.card = 2 ^ 396) :
    (∑ x ∈ I, pairedSineVal E x ^ 2 ≤ (2 : ℝ) ^ 396 / 8 + 2 ^ 271) ∧
    (∑ x ∈ I, pairedAbsDev E 10000 x ^ 2 ≤
      (1 / 4 - (63658 / 100000 : ℝ) ^ 4) * (2 ^ 396 / 2) + 2 ^ 272) := by
  have ha : absSinMean 10000 ^ 2 ≤ (63659 / 100000 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (absSinMean_nonneg _) sine_mean.2 _
  have hs := abs_le.mp (small_column (pairedSineSqDev E)
    (fun ξ => (complete_pairedSineSqDev_single_le E h1 ξ).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))) hi hc)
  have hd := abs_le.mp (small_column (pairedAbsDev E 10000)
    (fun ξ => (complete_pairedAbsDev_single_le E h1 (by decide) (by decide) ξ).trans
      (mul_le_mul_of_nonneg_right (by linarith only [ha]) (Real.sqrt_nonneg _))) hi hc)
  have hv := valid_column E hi hc
  constructor
  · have heq : ∀ x, pairedSineVal E x ^ 2 =
        1 / 4 * (if E.isValidX x then (1 : ℝ) else 0) + pairedSineSqDev E x := fun x => by
      rw [(pairedSine_pointwise_identities E 10000 x).2.2.1]
      split_ifs <;> ring
    simp_rw [heq, sum_add_distrib, ← mul_sum]
    linarith only [hs.2, hv]
  · have hp := sum_le_sum (s := I) fun x _ => (pairedSine_pointwise_identities E 10000 x).2.2.2.2.1
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum] at hp
    have hlow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 63658 / 100000) sine_mean.1 4
    have hterm := mul_le_mul (sub_le_sub_left hlow (1 / 4 : ℝ)) hv
      (sum_nonneg fun _ _ => by split_ifs <;> norm_num) (by norm_num)
    have hneg := mul_le_mul_of_nonneg_left hd.1 (show 0 ≤ 2 * absSinMean 10000 ^ 2 by positivity)
    linarith only [hp, hterm, hs.2, hneg, ha]

/-- Combine the character term and the minorant deviation into one error matrix. -/
theorem assemble (E : Curve) (f d : ZMod p521_p → ℝ) {a μ t u e : ℝ}
    (hf : HasOpNormLe (splitMatrix f) (t * scale))
    (hd : HasOpNormLe (splitMatrix d) (u * scale))
    (hag : ∀ x, 0 ≤ f x * (boolSign (E.yEvenLsb x) : ℝ))
    (hz : ∀ x, ¬ E.isValidX x → f x = 0)
    (hmin : ∀ x, a + a * (quadraticChar (ZMod p521_p) (x ^ 3 + E.a_c * x + E.b_c) : ℝ)
        + d x ≤ |f x|)
    (ha : 0 ≤ a) (hμ : μ ≤ a) (herr : a * (25390 / 10 ^ 23) + u ≤ e) :
    Witness (Correct E) (splitMatrix f) μ t e := by
  unfold Witness
  simp only [Row, Col, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  refine ⟨hf, ?_, a • chiMat p521_p E.a_c E.b_c 396 124 + splitMatrix d, ?_, ?_⟩
  · intro F hF x y
    simp only [splitMatrix, Matrix.of_apply]
    by_cases h : E.isValidX (boxX p521_p 396 124 x y)
    · rw [hF x y h]; exact hag _
    · rw [hz _ h, zero_mul]
  · have h := FixedGenWeilTransferFloor.hasOpNormLe_add
      (FixedGenWeilTransferFloor.hasOpNormLe_smul (chi_norm E) a) hd
    rw [abs_of_nonneg ha, ← mul_assoc, ← add_mul] at h
    exact hasOpNormLe_mono h (mul_le_mul_of_nonneg_right herr (Real.sqrt_nonneg _))
  · intro x y
    simp only [splitMatrix, chiMat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
    linarith only [hμ, hmin (boxX p521_p 396 124 x y)]

end RhoFloor.Frontier.Track69
