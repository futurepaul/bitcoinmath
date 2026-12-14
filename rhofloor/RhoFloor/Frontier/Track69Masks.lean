module

public import RhoFloor.Frontier.Track69Gram
import all RhoFloor.Frontier.Track6

/-! Exact Track 6 masks and two-party circuit certificates at P-521 sizes. -/

@[expose] public section

namespace RhoFloor.Frontier.Track69

set_option exponentiation.threshold 1024

open Finset RhoFloor.ForsterSignRankFloor
open RhoFloor.FixedGenWeilTransferFloor hiding p521_p p521_n p521_b p521_a p521_Gx p521_Gy
open RhoFloor.GoldreichLevin RhoFloor.PTFFloor
open RhoFloor.Frontier.Track6
open RhoFloor.BitcoinPQShrincsVsP521Floor RhoFloor.WeilCharSumEngine

variable (E : Curve)

theorem plateau_peak (x : ZMod p521_p) : |plateauVal E x| ≤ 81 / 100 := by
  obtain ⟨hl, hu⟩ := plateau_mean
  exact (plateau_pointwise_identities E (by decide : 1 ≤ 10000)
    (by nlinarith) (by nlinarith) x).2.1.trans (by split_ifs <;> norm_num)

private theorem plateau_norm (h4 : HasLangSheafGenus4Bound E) :
    HasOpNormLe (splitMatrix (plateauVal E)) (17355 / 10 ^ 23 * scale) := by
  obtain ⟨hl, hu⟩ := plateau_mean
  have hp := plateau_pointwise_identities E (by decide : 1 ≤ 10000)
    (by nlinarith) (by nlinarith)
  refine gram _ (D := (81 / 100 : ℝ) ^ 2 * (2 ^ 396 / 2 + 2 ^ 270))
    (C := 7 / 2 * (121 / 100) ^ 2) (by positivity) (by positivity) (by positivity) ?_
    (fun _ hc => complete_plateau_corr_le E h4 (by decide) hc) (by norm_num [rootBound])
  intro I hi hc
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (valid_column E hi hc) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  have h := pow_le_pow_left₀ (abs_nonneg _) (hp x).2.1 2
  rw [sq_abs] at h
  split_ifs at h ⊢ <;> norm_num at h ⊢ <;> exact h

private theorem plateau_dev_norm (h4 : HasLangSheafGenus4Bound E) :
    HasOpNormLe (splitMatrix (plateauAbsDev E 10000)) (14508 / 10 ^ 23 * scale) := by
  obtain ⟨hl, hu⟩ := plateau_mean
  have hp := plateau_pointwise_identities E (by decide : 1 ≤ 10000)
    (by nlinarith) (by nlinarith)
  have hq := pow_le_pow_left₀ (le_trans (by norm_num) hl) hu 4
  refine gram _ (D := (65781 / 100000 : ℝ) ^ 4 * (2 ^ 396 / 2 + 2 ^ 270))
    (C := 31 * (65781 / 100000) ^ 4) (by positivity) (by positivity) (by positivity)
    ?_ ?_ (by norm_num [rootBound])
  · intro I hi hc
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (valid_column E hi hc) (by positivity))
    rw [mul_sum]
    exact sum_le_sum fun x _ => (hp x).2.2.2.trans
      (mul_le_mul_of_nonneg_right hq (by split_ifs <;> norm_num))
  · intro c hc ξ
    exact (complete_plateauAbsDev_corr_le E h4 (by decide : 1 ≤ 10000) (by decide)
      (by decide) hc ξ).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hq (by norm_num)) (Real.sqrt_nonneg _))

theorem plateau_witness (h4 : HasLangSheafGenus4Bound E) :
    Witness (Correct E) (splitMatrix (plateauVal E))
      ((65780 / 100000) ^ 2 / 2) (17355 / 10 ^ 23) (20002 / 10 ^ 23) := by
  obtain ⟨hl, hu⟩ := plateau_mean
  have hp := plateau_pointwise_identities E (by decide : 1 ≤ 10000)
    (by nlinarith) (by nlinarith)
  refine assemble E _ _ (a := plateauAbsMean 10000 ^ 2 / 2) (plateau_norm E h4)
    (plateau_dev_norm E h4) (fun x => (hp x).1) (fun x hx => by simp [plateauVal, hx])
    (fun x => (hp x).2.2.1) (by positivity) (by nlinarith) ?_
  nlinarith

theorem sine_witness (h4 : HasLangSheafGenus4Bound E) (h1 : HasLangSheafEllipticBound E) :
    Witness (Correct E) (splitMatrix (pairedSineVal E))
      ((63658 / 100000) ^ 2 / 2) (12615 / 10 ^ 23) (18036 / 10 ^ 23) := by
  obtain ⟨hl, hu⟩ := sine_mean
  have hp := pairedSine_pointwise_identities E 10000
  refine assemble E _ (pairedAbsDev E 10000) (a := absSinMean 10000 ^ 2 / 2)
    (u := 12891 / 10 ^ 23) ?_ ?_ (fun x => (hp x).1)
    (fun x hx => by simp [pairedSineVal, hx]) (fun x => (hp x).2.2.2.1)
    (by positivity) (by nlinarith) (by nlinarith)
  · exact gram _ (D := 2 ^ 396 / 8 + 2 ^ 271) (C := 7 / 2)
      (by positivity) (by positivity) (by positivity)
      (fun _ hi hc => (sine_diagonals E h1 hi hc).1)
      (fun _ hc => complete_pairedSine_corr_le E h4 hc) (by norm_num [rootBound])
  · refine gram _ (D := (1 / 4 - (63658 / 100000) ^ 4) * (2 ^ 396 / 2) + 2 ^ 272)
      (C := 31 * (63659 / 100000) ^ 4) (by norm_num) (by positivity) (by positivity)
      (fun _ hi hc => (sine_diagonals E h1 hi hc).2) ?_ (by norm_num [rootBound])
    intro c hc ξ
    have hq := pow_le_pow_left₀ (absSinMean_nonneg _) hu 4
    exact (complete_pairedAbsDev_corr_le E h4 (by decide : 10000 < p521_n) (by decide) hc ξ).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq (by norm_num)) (Real.sqrt_nonneg _))

theorem plateau_floors (h4 : HasLangSheafGenus4Bound E) :
    TwoFloors (Correct E) 579142918328559574 21957150655471942 60 := by
  apply (plateau_witness E h4).floors (st := 55775 / 1000)
  · rw [Fintype.card_fin]; exact stair_le
  all_goals norm_num

theorem sine_floors (h4 : HasLangSheafGenus4Bound E) (h1 : HasLangSheafEllipticBound E) :
    TwoFloors (Correct E) 661045473883396953 28289911337927963 60 := by
  apply (sine_witness E h4 h1).floors (st := 55775 / 1000)
  · rw [Fintype.card_fin]; exact stair_le
  all_goals norm_num

/-- Both placements of the parity bit, with correctness required at both parities. -/
def CompressedTwo (rank weight gates : ℕ) : Prop :=
  TwoFloors (fun F : Row × Bool → Col → Bool => ∀ u v b,
    E.isValidX (boxX p521_p 396 124 u v) →
      F (u, b) v = compressedKeyLsb E (boxX p521_p 396 124 u v) b) rank weight gates ∧
  TwoFloors (fun F : Row → Col × Bool → Bool => ∀ u v b,
    E.isValidX (boxX p521_p 396 124 u v) →
      F u (v, b) = compressedKeyLsb E (boxX p521_p 396 124 u v) b) rank weight gates

theorem compressed_two {rank weight gates : ℕ} (h : TwoFloors (Correct E) rank weight gates) :
    CompressedTwo E rank weight gates := by
  constructor
  · exact h.pullback (fun u => (u, false)) id fun _ hf u v hv =>
      (hf u v false hv).trans (compressedKeyLsb_false_eq E hv)
  · exact h.pullback id (fun v => (v, false)) fun _ hf u v hv =>
      (hf u v false hv).trans (compressedKeyLsb_false_eq E hv)

end RhoFloor.Frontier.Track69
