module

public import RhoFloor.Frontier.Track69Curve
public import RhoFloor.Frontier.Track21

/-! The untwisted P-521 estimate and Track 21's Lang twist together give
the complete single-curve input in Track 6's interval convention. -/

@[expose] public section

namespace RhoFloor.Frontier.Track69

set_option exponentiation.threshold 1024

open Finset RhoFloor.ForsterSignRankFloor
open RhoFloor.FixedGenWeilTransferFloor hiding p521_p p521_n p521_b p521_a p521_Gx p521_Gy
open RhoFloor.GoldreichLevin RhoFloor.PTFFloor
open RhoFloor.Frontier.Track6
open RhoFloor.BitcoinPQShrincsVsP521Floor RhoFloor.WeilCharSumEngine

private theorem reindex {n : ℕ} [NeZero n] (f : ℕ → ℂ) :
    ∑ k ∈ Icc 1 (n - 1), f k = ∑ k ∈ (univ : Finset (ZMod n)).erase 0, f k.val := by
  have hn : 0 < n := NeZero.pos _
  have hv (k : ℕ) (hk : k ∈ Icc 1 (n - 1)) : (k : ZMod n).val = k :=
    ZMod.val_natCast_of_lt (by have := mem_Icc.mp hk; omega)
  refine sum_bij (fun k _ => (k : ZMod n)) ?_ ?_ ?_ ?_
  · intro k hk
    exact mem_erase.mpr ⟨ZMod.val_pos.mp (by rw [hv k hk]; exact (mem_Icc.mp hk).1), mem_univ _⟩
  · intro i hi j hj hij
    exact (hv i hi).symm.trans ((congrArg ZMod.val hij).trans (hv j hj))
  · intro k hk
    exact ⟨k.val, mem_Icc.mpr ⟨ZMod.val_pos.mpr (mem_erase.mp hk).1,
      Nat.le_sub_one_of_lt k.val_lt⟩, ZMod.natCast_zmod_val k⟩
  · intro k hk; rw [hv k hk]

theorem p521_full_E1 : HasLangSheafEllipticBound p521FixedGen := by
  intro α ξ η h
  rw [reindex, ite_mul]
  simp only [ZMod.natCast_zmod_val]
  by_cases hα : α = 0
  · simp only [hα, zero_mul, AddChar.map_zero_eq_one, mul_one, Track18.stdAddChar_eq_complex_exp]
    exact P521UnconditionalWeil.p521_expSum_sharp_weil h
  · have hb := Track21.nist_type_a_neg3_full_E1_sharp_weil (by decide) (p521_b : ZMod p521_p)
      p521_curve_Δ_ne_zero p521_G p521_G_ne_zero p521_n_nsmul_G (by decide) (by decide) α ξ η h
    simp_rw [← Track21.stdAddChar_eq_complex_exp, mul_comm (ZMod.stdAddChar (α * _) : ℂ)] at hb
    exact hb

theorem p521_paired_single (ξ : ZMod p521_p) :
    ‖∑ x : ZMod p521_p, (ZMod.stdAddChar (ξ * x) : ℂ) * (pairedSineVal p521FixedGen x : ℂ)‖ ≤
      2 * Real.sqrt (p521_p : ℝ) :=
  complete_pairedSine_single_le p521FixedGen p521_full_E1 ξ

end RhoFloor.Frontier.Track69
