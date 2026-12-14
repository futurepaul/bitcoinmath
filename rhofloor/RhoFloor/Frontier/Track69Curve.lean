module

public import RhoFloor.Frontier.Track69Gram
public import RhoFloor.Frontier.Track24

/-! The odd prime order supplies the no-root condition for the fixed generator
and for every translated two-shift cover in Track 24. -/

@[expose] public section

namespace RhoFloor.Frontier.Track69

set_option exponentiation.threshold 1024

open Finset RhoFloor.ForsterSignRankFloor
open RhoFloor.FixedGenWeilTransferFloor hiding p521_p p521_n p521_b p521_a p521_Gx p521_Gy
open RhoFloor.GoldreichLevin RhoFloor.PTFFloor
open RhoFloor.Frontier.Track6
open RhoFloor.BitcoinPQShrincsVsP521Floor RhoFloor.WeilCharSumEngine

open RhoFloor.P521UnconditionalWeil
open RhoFloor.Frontier.Track24 (shortWeierstrassFixedGen cubicPoly
  cubicPoly_monic_deg3 shiftedCubic_monic_deg3)

theorem p521_generates : AddSubgroup.zmultiples p521_G = ⊤ := by
  apply AddSubgroup.eq_top_of_card_eq
  rw [Nat.card_zmultiples, p521_addOrderOf_G, p521_cofactor_one_card_and_sum.1]

/-- An affine root would give a nonidentity point fixed by negation. -/
theorem p521_no_root (x : ZMod p521_p) :
    x ^ 3 + (-3 : ZMod p521_p) * x + (p521_b : ZMod p521_p) ≠ 0 := by
  intro h
  have heq : p521_affCurve.Equation x 0 := by
    rw [WeierstrassCurve.Affine.equation_iff]
    change (0 : ZMod p521_p) ^ 2 + 0 * x * 0 + 0 * 0 =
      x ^ 3 + 0 * x ^ 2 + (-3) * x + p521_b
    linear_combination -h
  have hns : p521_affCurve.Nonsingular x 0 :=
    (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero p521_curve_Δ_ne_zero).mp heq
  let P : p521_affCurve.Point := .some x 0 hns
  have hn : -P = P := by
    have hy : -(p521_affCurve.a₁ * x) - p521_affCurve.a₃ = 0 := by
      change -(0 * x) - 0 = 0; ring
    dsimp only [P]
    rw [WeierstrassCurve.Affine.Point.neg_some]
    simp [hy]
  have h2 : 2 • P = 0 := by rw [two_nsmul]; exact (congrArg (P + ·) hn.symm).trans (add_neg_cancel P)
  have hd := addOrderOf_dvd_of_nsmul_eq_zero h2
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2'
  · have hz := addOrderOf_nsmul_eq_zero P
    rw [h1, one_nsmul] at hz
    dsimp only [P] at hz
    cases hz
  · have hcard := addOrderOf_dvd_card (x := P)
    rw [h2', p521_fintype_card_eq_n] at hcard
    exact (by decide : ¬ 2 ∣ p521_n) hcard

/-- No choice of generator remains in the results below. -/
noncomputable def p521FixedGen : Curve :=
  shortWeierstrassFixedGen (by decide) (by decide)
    (a := -3) (b := p521_b) p521_curve_Δ_ne_zero p521_G p521_G_ne_zero
    p521_n_nsmul_G p521_generates p521_no_root

theorem p521_coordinates (k : ℕ) :
    p521FixedGen.ptX k = Track24.affPointX (k • p521_G) ∧
    p521FixedGen.ptY k = Track24.affPointY (k • p521_G) := ⟨rfl, rfl⟩

/-- Two monic irreducible cubics can have a common factor only if equal.
The second finite difference of their difference is six times the shift. -/
theorem shifted_squarefree {K : Type} [Field K] {a b c : K}
    (h6 : (6 : K) ≠ 0) (hc : c ≠ 0) (h : ∀ x : K, x ^ 3 + a * x + b ≠ 0) :
    Squarefree (cubicPoly a b * Track24.TwoShiftRing.shiftedCubic a b c) := by
  obtain ⟨hm, hd⟩ := cubicPoly_monic_deg3 a b
  obtain ⟨hm', hd'⟩ := shiftedCubic_monic_deg3 a b c
  have hi : Irreducible (cubicPoly a b) := by
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide)
    intro x
    simpa [Polynomial.IsRoot, cubicPoly] using h x
  have hi' : Irreducible (Track24.TwoShiftRing.shiftedCubic a b c) := by
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hd']; decide)
    intro x
    simpa [Polynomial.IsRoot, Track24.TwoShiftRing.shiftedCubic, Polynomial.eval_comp,
      cubicPoly] using h (x + c)
  refine squarefree_mul_iff.mpr ⟨hi.isRelPrime_iff_not_dvd.mpr ?_, hi.squarefree, hi'.squarefree⟩
  intro hdiv
  have heq := Polynomial.eq_of_monic_of_associated hm hm' (hi.associated_of_dvd hi' hdiv)
  have ev (x : K) : (x + c) ^ 3 + a * (x + c) + b = x ^ 3 + a * x + b := by
    simpa [Track24.TwoShiftRing.shiftedCubic, Polynomial.eval_comp, cubicPoly]
      using congrArg (Polynomial.eval x) heq.symm
  apply mul_ne_zero h6 hc
  linear_combination ev 1 + ev (-1) - 2 * ev 0

theorem p521_shift_squarefree {c : ZMod p521_p} (hc : c ≠ 0) :
    Squarefree (cubicPoly (-3 : ZMod p521_p) p521_b *
      Track24.TwoShiftRing.shiftedCubic (-3 : ZMod p521_p) p521_b c) := by
  apply shifted_squarefree _ hc p521_no_root
  exact fun h => (by decide : ¬p521_p ∣ 6) ((ZMod.natCast_eq_zero_iff 6 p521_p).mp h)

/-- Unconditional two-shift cancellation on the literal P-521 generator. -/
theorem p521_full_G4 : HasLangSheafGenus4Bound p521FixedGen := by
  intro c hc α β ξ η₁ η₂ h
  exact Track24.shortWeierstrass_primeOrder_full_G4_unconditional
    (p := p521_p) (n := p521_n) (by decide) (by decide) (a := -3) (b := p521_b)
    p521_curve_Δ_ne_zero p521_G p521_G_ne_zero p521_n_nsmul_G p521_fintype_card_eq_n
    hc (p521_shift_squarefree hc) α β ξ η₁ η₂ h

theorem p521_cc_cos_y : p521FixedGen.HasCcCosYWeilBound (7 / 2) :=
  Track24.hasCcCosYWeilBound_of_hasLangSheafGenus4Bound p521FixedGen p521_full_G4

end RhoFloor.Frontier.Track69
