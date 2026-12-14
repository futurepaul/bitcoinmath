module

public import RhoFloor.Frontier.Track69Masks
import all RhoFloor.Frontier.Track6

/-! Mixed-radix mass, bias and box norm, with a distinct four-shift input. -/

@[expose] public section

namespace RhoFloor.Frontier.Track69

set_option exponentiation.threshold 1024

open Finset RhoFloor.ForsterSignRankFloor
open RhoFloor.FixedGenWeilTransferFloor hiding p521_p p521_n p521_b p521_a p521_Gx p521_Gy
open RhoFloor.GoldreichLevin RhoFloor.PTFFloor
open RhoFloor.Frontier.Track6
open RhoFloor.BitcoinPQShrincsVsP521Floor RhoFloor.WeilCharSumEngine

abbrev Blocks (b : Fin 3 → ℕ) (j : Fin 3) := Fin (2 ^ b j)

def plateauSplit : Fin 3 → ℕ := ![99, 99, 322]
def sineSplit : Fin 3 → ℕ := ![99, 100, 321]

def mixed (b : Fin 3 → ℕ) (f : ZMod p521_p → ℝ) (x : ∀ j, Blocks b j) : ℝ :=
  f (mixedRadixX p521_p b x)

theorem mixed_mass_bias {E : Curve} {f : ZMod p521_p → ℝ} {μ t e : ℝ}
    (h : Witness (Correct E) (splitMatrix f) μ t e)
    (b : Fin 3 → ℕ) (hs : ∑ j, b j = 396 + 124) :
    let N := (Fintype.card (∀ j, Blocks b j) : ℝ)
    μ - e ≤ N⁻¹ * ∑ x, |mixed b f x| ∧ |N⁻¹ * ∑ x, mixed b f x| ≤ t := by
  intro N
  have hn : N = (Fintype.card Row : ℝ) * Fintype.card Col := by
    unfold N
    rw [Fintype.card_pi]
    simp only [Row, Col, Blocks, Fintype.card_fin, prod_pow_eq_pow_sum, hs, pow_add, Nat.cast_mul]
  have hp : 0 < N := by rw [hn]; positivity
  obtain ⟨hm, hb⟩ := h.mass_bias
  rw [← hn] at hm hb
  rw [abs_mul, abs_inv, abs_of_pos hp, le_inv_mul_iff₀ hp, inv_mul_le_iff₀ hp,
    mul_comm N, mul_comm N t]
  unfold mixed
  rw [mixedRadix_sum_eq_boxX_sum b hs f,
    mixedRadix_sum_eq_boxX_sum b hs (fun z => |f z|)]
  exact ⟨hm, hb⟩

/-- The complete correlation needed before restricting the last coordinate. -/
def FourCorr (f : ZMod p521_p → ℝ) (C : ℝ) : Prop :=
  ∀ s : Fin 4 → ZMod p521_p, Function.Injective s → ∀ ξ : ZMod p521_p,
    ‖∑ x : ZMod p521_p, (ZMod.stdAddChar (ξ * x) : ℂ) * ∏ i : Fin 4, (f (x + s i) : ℂ)‖ ≤
      C * Real.sqrt (p521_p : ℝ)

private theorem four_window {f : ZMod p521_p → ℝ} {l k : ℕ} {C P : ℝ}
    (h : FourCorr f C) (hc : 0 < C) (hl : 4 ≤ 2 ^ l) (hd : 4 ∣ 2 ^ l)
    (hp : 2 * 2 ^ l < p521_p) (hkl : 2 ^ k * 2 ^ l < p521_p)
    (hP : PoffStar p521_p (2 ^ l) + 2 ^ k / (p521_p : ℝ) ≤ P)
    (s : (Fin 2 → Bool) → ZMod p521_p) (hs : Function.Injective s) :
    |∑ z : Fin (2 ^ k), ∏ ε : Fin 2 → Bool, f ((z.val : ZMod p521_p) + s ε)| ≤
      P * (C * rootBound) := by
  let e : (Fin 2 → Bool) ≃ Fin 4 := Fintype.equivOfCardEq (by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Fintype.card_fin]; decide)
  have hr : 0 < rootBound := by unfold rootBound; positivity
  refine le_trans (interval_fin_pow_sum_abs_le (by decide) hl hd hp hkl
    (fun x => ∏ ε : Fin 2 → Bool, f (x + s ε)) (mul_pos hc hr).le ?_)
    (mul_le_mul_of_nonneg_right hP (mul_pos hc hr).le)
  intro ξ
  have hprod (x : ZMod p521_p) :
      ((∏ ε : Fin 2 → Bool, f (x + s ε) : ℝ) : ℂ) =
        ∏ i : Fin 4, (f (x + (s ∘ e.symm) i) : ℂ) := by
    rw [Complex.ofReal_prod]; exact Fintype.prod_equiv e _ _ fun ε => by simp
  simp_rw [hprod]
  exact (h _ (hs.comp e.symm.injective) ξ).trans (mul_le_mul_of_nonneg_left sqrt_p_le hc.le)

private theorem box_bound (b : Fin 3 → ℕ) (hs : ∑ j, b j = 520)
    {f : ZMod p521_p → ℝ} {B K z : ℝ} (hb : 0 < B) (hf : ∀ x, |f x| ≤ B)
    (hw : ∀ s : (Fin 2 → Bool) → ZMod p521_p, Function.Injective s →
      |∑ i : Fin (2 ^ b (Fin.last 2)), ∏ ε : Fin 2 → Bool, f ((i.val : ZMod p521_p) + s ε)| ≤ K)
    (hz : 0 < z)
    (hnum : B ^ 8 * ((2 ^ b 0 : ℝ)⁻¹ + (2 ^ b 1 : ℝ)⁻¹) + (K / 2 ^ b 2) ^ 2 ≤ z ^ 8) :
    boxDNorm (d := 2) (X := Blocks b) (fun x => (mixed b f x : ℂ)) ≤ z := by
  have hp : 2 ^ (∑ j, b j) < p521_p := by rw [hs]; decide
  have h := mixedRadixD_boxDNormPow_le_bound (d := 2) b hp f hb hf hw
  rw [Fin.sum_univ_two] at h
  simp only [Nat.cast_pow, Nat.cast_ofNat] at h
  have h8 : boxDNormPow (d := 2) (X := Blocks b) (fun x => (mixed b f x : ℂ)) ≤ z ^ 8 :=
    h.trans hnum
  unfold boxDNorm
  rw [show ((2 ^ (2 + 1) : ℝ)) = 8 by norm_num]
  have hle := Real.rpow_le_rpow (boxDNormPow_nonneg _) h8 (by norm_num : (0 : ℝ) ≤ (8 : ℝ)⁻¹)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hz.le] at hle
  norm_num at hle ⊢
  exact hle

theorem plateau_box (E : Curve) (h : HasLangSheaf4ShiftBound E) :
    boxDNorm (d := 2) (X := Blocks plateauSplit)
      (fun x => (mixed plateauSplit (plateauVal E) x : ℂ)) ≤ 176994895 / 10 ^ 12 := by
  have hh : FourCorr (plateauVal E) (13 / 2 * (121 / 100) ^ 4) :=
    complete_4shift_plateau_corr_le E h
  apply box_bound plateauSplit (by decide) (by norm_num) (plateau_peak E)
    (four_window hh (by positivity) (by decide) (by decide) (by decide) (by decide) completion198)
    (by positivity)
  norm_num [plateauSplit, rootBound]

theorem sine_box (E : Curve) (h : HasLangSheaf4ShiftBound E) :
    boxDNorm (d := 2) (X := Blocks sineSplit)
      (fun x => (mixed sineSplit (pairedSineVal E) x : ℂ)) ≤ 201279483 / 10 ^ 12 := by
  have hh : FourCorr (pairedSineVal E) (13 / 2) := complete_4shift_pairedSine_corr_le E h
  have hp (x) : |pairedSineVal E x| ≤ 1 :=
    (pairedSine_pointwise_identities E 10000 x).2.1.trans (by split_ifs <;> norm_num)
  apply box_bound sineSplit (by decide) (by norm_num) hp
    (four_window hh (by positivity) (by decide) (by decide) (by decide) (by decide) completion199)
    (by positivity)
  norm_num [sineSplit, rootBound]

end RhoFloor.Frontier.Track69
