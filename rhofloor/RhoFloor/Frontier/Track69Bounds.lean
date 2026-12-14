module

public import RhoFloor.P521UnconditionalWeil
public import RhoFloor.Frontier.Track6
import all RhoFloor.Frontier.Track6

/-! Rational enclosures at the two- and three-party P-521 splits. -/

@[expose] public section

namespace RhoFloor.Frontier.Track69

set_option exponentiation.threshold 1024

open Finset RhoFloor.ForsterSignRankFloor
open RhoFloor.FixedGenWeilTransferFloor hiding p521_p p521_n p521_b p521_a p521_Gx p521_Gy
open RhoFloor.GoldreichLevin RhoFloor.PTFFloor
open RhoFloor.Frontier.Track6
open RhoFloor.BitcoinPQShrincsVsP521Floor RhoFloor.WeilCharSumEngine

noncomputable def rootBound : ℝ := 1414214 / 1000000 * 2 ^ 260

theorem sqrt_p_le : Real.sqrt (p521_p : ℝ) ≤ rootBound := by
  unfold rootBound
  rw [Real.sqrt_le_left (by positivity)]
  have h : (p521_p : ℝ) ≤ 2 ^ 521 := by exact_mod_cast (by decide : p521_p ≤ 2 ^ 521)
  exact h.trans (by norm_num)

private theorem inv_pi_le : 2 / Real.pi ≤ 2 / (314159265358979323846 / 10 ^ 20 : ℝ) :=
  div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [Real.pi_gt_d20])

theorem sine_mean :
    63658 / 100000 ≤ absSinMean 10000 ∧ absSinMean 10000 ≤ 63659 / 100000 := by
  unfold absSinMean
  have h : 2 / (314159265358979323847 / 10 ^ 20 : ℝ) ≤ 2 / Real.pi :=
    div_le_div_of_nonneg_left (by norm_num) Real.pi_pos (by linarith [Real.pi_lt_d20])
  have h0 : (0 : ℝ) ≤ 1 - 1 / (2 * ((10000 : ℕ) : ℝ) + 1) := by norm_num
  exact ⟨le_trans (by norm_num) (mul_le_mul_of_nonneg_right h h0),
    (mul_le_mul_of_nonneg_right inv_pi_le h0).trans (by norm_num)⟩

theorem plateau_mean :
    65780 / 100000 ≤ plateauAbsMean 10000 ∧ plateauAbsMean 10000 ≤ 65781 / 100000 :=
  plateauAbsMean_bounds_10000

theorem stair_le : stairConst (2 ^ 124) ≤ 55775 / 1000 := by
  refine (stairConst_two_pow_sharp (by decide : 1 ≤ 124)).trans ?_
  have h4 : 4 / Real.pi ≤ 4 / (314159265358979323846 / 10 ^ 20 : ℝ) := by
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [Real.pi_gt_d20])
  refine (add_le_add (mul_le_mul h4
    (add_le_add_right (mul_le_mul_of_nonneg_left log_two_lt_d20.le (by positivity)) _)
    (by positivity) (by norm_num)) (div_le_div_of_nonneg_right Real.pi_lt_d20.le
      (by norm_num : (0 : ℝ) ≤ 14))).trans ?_
  norm_num

/-- Use the short interval in the logarithm. Keep its DC contribution separate. -/
private theorem completion {b k : ℕ} (hb : b ≤ 521) :
    PoffStar p521_p (2 ^ b) + (2 : ℝ) ^ k / p521_p ≤
      1 + (2 / (314159265358979323846 / 10 ^ 20 : ℝ)) *
        (((522 - b : ℕ) : ℝ) * (69314718055994530942 / 10 ^ 20)) + 2 ^ k / (2 : ℝ) ^ 520 := by
  have hp : (2 : ℝ) ^ 520 ≤ p521_p := by exact_mod_cast (by decide : 2 ^ 520 ≤ p521_p)
  have h2p : 2 * (p521_p : ℝ) ≤ 2 ^ 522 := by exact_mod_cast (by decide : 2 * p521_p ≤ 2 ^ 522)
  have hlt : 2 * (p521_p : ℝ) / ((2 ^ b : ℕ) : ℝ) ≤ (2 : ℝ) ^ (522 - b) := by
    rw [div_le_iff₀ (by positivity), Nat.cast_pow, Nat.cast_ofNat, ← pow_add,
      Nat.sub_add_cancel (by omega)]
    exact h2p
  have hlog := Real.log_le_log (by positivity) hlt
  rw [Real.log_pow] at hlog
  have hlog' := hlog.trans (mul_le_mul_of_nonneg_left log_two_lt_d20.le (Nat.cast_nonneg _))
  unfold PoffStar
  exact add_le_add (add_le_add_right
    ((mul_le_mul_of_nonneg_left hlog' (by positivity : 0 ≤ 2 / Real.pi)).trans
      (mul_le_mul_of_nonneg_right inv_pi_le (by positivity))) _)
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hp)

theorem completion124 : PoffStar p521_p (2 ^ 124) + 2 ^ 396 / (p521_p : ℝ) ≤ 176627 / 1000 :=
  (completion (k := 396) (by decide : 124 ≤ 521)).trans (by norm_num)

theorem completion198 : PoffStar p521_p (2 ^ 198) + 2 ^ 322 / (p521_p : ℝ) ≤ 143972 / 1000 :=
  (completion (k := 322) (by decide : 198 ≤ 521)).trans (by norm_num)

theorem completion199 : PoffStar p521_p (2 ^ 199) + 2 ^ 321 / (p521_p : ℝ) ≤ 143531 / 1000 :=
  (completion (k := 321) (by decide : 199 ≤ 521)).trans (by norm_num)

theorem column_factor :
    Real.sqrt (p521_p : ℝ) * PStar p521_p (2 ^ 124) ≤ rootBound * 178 := by
  have h : PStar p521_p (2 ^ 124) ≤ 178 := by
    unfold PStar
    linarith only [completion124, show 0 ≤ 2 ^ 396 / (p521_p : ℝ) by positivity]
  exact (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)).trans
    (mul_le_mul_of_nonneg_right sqrt_p_le (by norm_num))

end RhoFloor.Frontier.Track69
