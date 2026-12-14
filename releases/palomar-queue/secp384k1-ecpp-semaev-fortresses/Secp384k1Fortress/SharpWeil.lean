module

public import Secp384k1Fortress.Model
public import Secp384k1Fortress.TraceWeilFence1

/-!
# Sharp Weil Additive Exponential-Sum Assembly (`≤ 4√p` / `≤ 3√p`)

Assembles Fence 1 (`TraceWeilFence1`) and Fence 2 (`BombieriFence2`) into the unconditional
cofactor-1 sharp Weil additive exponential-sum bound `cofactor_one_expSum_sharp_weil`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

namespace Secp384k1Fortress

open scoped BigOperators

/-- Unconditional sharp Weil bound (`η ≠ 0`, all `m ≥ 1` and `m = 1`): for every prime `p ≥ 5`,
every smooth short Weierstrass elliptic curve `y² = x³ + a x + b` over `𝔽_p`, and every
`(ξ, η) ∈ 𝔽_p²` with `η ≠ 0`, `‖S_m(ξ, η)‖ ≤ 4 p^{m/2}` for all `m ≥ 1` and
`‖∑_{(x,y) ∈ E_aff(𝔽_p)} ψ_p(ξ x + η y)‖ ≤ 4 √p`. -/
theorem elliptic_expSum_sharp_weil_eta_ne_zero
    {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    {a b ξ η : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0) (hη : η ≠ 0) :
    (∀ m ≥ 1, ‖twistedEllipticSumSeq a b ξ η m‖ ≤ 4 * (Real.sqrt (p : ℝ)) ^ m) ∧
    ‖∑ xy ∈ Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b),
        (ZMod.stdAddChar (ξ * xy.1 + η * xy.2) : ℂ)‖ ≤ 4 * Real.sqrt (p : ℝ) := by
  obtain ⟨R, hR_card, hL_trace⟩ := exists_Lpoly_roots_of_eta_ne_zero (ξ := ξ) hp5 hΔ hη
  have htwists := twistedEllipticSumSeq_fence2_twists (ξ := ξ) hp5 hΔ (Or.inr hη)
  have hmaster := bombieri_stepanov_langSheaf_master_assembly (p := p) (D := 4) (d₀ := 2) (k₀ := 3)
    hp.out.pos (by decide) (twistedEllipticSumSeq a b ξ η) R hR_card hL_trace
    ((4 * p - 1 : ℕ) : ℝ) 3 htwists
  refine ⟨?_, ?_⟩
  · simpa using hmaster.2.1
  · have h1 := hmaster.2.2
    have hS1 : twistedEllipticSumSeq a b ξ η 1 =
        ∑ xy ∈ Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b),
          (ZMod.stdAddChar (ξ * xy.1 + η * xy.2) : ℂ) := by
      unfold twistedEllipticSumSeq
      rw [ite_eq_left rfl, twistedEllipticCharSum_one]
    rw [hS1] at h1
    simpa using h1

/-- Unconditional sharp Weil bound (`η = 0, ξ ≠ 0`, all `m ≥ 1` and `m = 1`): for every prime
`p ≥ 5`, every smooth short Weierstrass elliptic curve `y² = x³ + a x + b` over `𝔽_p`, and every
`ξ ∈ 𝔽_p \ {0}`, `‖S_m(ξ, 0)‖ ≤ 3 p^{m/2}` for all `m ≥ 1` and
`‖∑_{(x,y) ∈ E_aff(𝔽_p)} ψ_p(ξ x)‖ ≤ 3 √p`. -/
theorem elliptic_expSum_sharp_weil_eta_eq_zero
    {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    {a b ξ : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0) (hξ : ξ ≠ 0) :
    (∀ m ≥ 1, ‖twistedEllipticSumSeq a b ξ 0 m‖ ≤ 3 * (Real.sqrt (p : ℝ)) ^ m) ∧
    ‖∑ xy ∈ Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b),
        (ZMod.stdAddChar (ξ * xy.1) : ℂ)‖ ≤ 3 * Real.sqrt (p : ℝ) := by
  obtain ⟨R, hR_card, hL_trace⟩ := exists_Lpoly_roots_of_eta_eq_zero hp5 hΔ hξ
  have htwists := twistedEllipticSumSeq_fence2_twists (ξ := ξ) (η := 0) hp5 hΔ (Or.inl hξ)
  have hmaster := bombieri_stepanov_langSheaf_master_assembly (p := p) (D := 3) (d₀ := 2) (k₀ := 3)
    hp.out.pos (by decide) (twistedEllipticSumSeq a b ξ 0) R hR_card hL_trace
    ((4 * p - 1 : ℕ) : ℝ) 3 htwists
  refine ⟨?_, ?_⟩
  · simpa using hmaster.2.1
  · have h1 := hmaster.2.2
    have hS1 : twistedEllipticSumSeq a b ξ 0 1 =
        ∑ xy ∈ Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b),
          (ZMod.stdAddChar (ξ * xy.1) : ℂ) := by
      unfold twistedEllipticSumSeq
      rw [ite_eq_left rfl, twistedEllipticCharSum_one]
      refine Finset.sum_congr ?_ fun xy _ => by simp
      ext xy; simp
    rw [hS1] at h1
    simpa using h1

/-- Unconditional sharp Weil bound for cofactor-1 prime-order smooth curves satisfying the explicit
Hasse upper-margin inequalities `p + 1 ≤ 2 n` and `4 p < (2 n - (p + 1))²`. -/
theorem cofactor_one_expSum_sharp_weil
    {p n : ℕ} [Fact p.Prime] [Fact n.Prime] (hp5 : 5 ≤ p)
    (a b : ZMod p) (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (G : (shortWeierstrass a b).toAffine.Point) (hG_ne : G ≠ 0) (hnG : n • G = 0)
    (hle : p + 1 ≤ 2 * n) (hsq : 4 * p < (2 * n - (p + 1)) ^ 2)
    (ξ η : ZMod p) (hξη : ξ ≠ 0 ∨ η ≠ 0) :
    ‖∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
        Complex.exp (2 * Real.pi * Complex.I *
          ((ξ * affPointX (k.val • G) + η * affPointY (k.val • G)).val : ℂ) / (p : ℂ))‖ ≤
      if η ≠ 0 then 4 * Real.sqrt (p : ℝ) else 3 * Real.sqrt (p : ℝ) := by
  have hsum := (shortWeierstrass_cofactor_one_card_and_sum hp5 a b hΔ G hG_ne hnG hle hsq).2.2
    (fun x y => (ZMod.stdAddChar (ξ * x + η * y) : ℂ))
  simp_rw [← stdAddChar_eq_complex_exp]
  rw [hsum]
  by_cases hη : η ≠ 0
  · rw [ite_eq_left hη]
    exact (elliptic_expSum_sharp_weil_eta_ne_zero hp5 hΔ hη).2
  · rw [ite_eq_right hη]
    push Not at hη
    subst hη
    have hξ : ξ ≠ 0 := hξη.resolve_right (not_not.mpr rfl)
    have hrew : (∑ xy ∈ Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b),
        (ZMod.stdAddChar (ξ * xy.1 + 0 * xy.2) : ℂ)) =
        ∑ xy ∈ Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b),
          (ZMod.stdAddChar (ξ * xy.1) : ℂ) :=
      Finset.sum_congr rfl fun xy _ => by simp
    rw [hrew]
    exact (elliptic_expSum_sharp_weil_eta_eq_zero hp5 hΔ hξ).2

/-- Specialization of `cofactor_one_expSum_sharp_weil` to general NIST-type `a = -3` curves
(`y² = x³ - 3 x + b`). -/
theorem nist_type_a_neg3_expSum_sharp_weil
    {p n : ℕ} [Fact p.Prime] [Fact n.Prime] (hp5 : 5 ≤ p)
    (b : ZMod p) (hΔ : (shortWeierstrass (-3 : ZMod p) b).Δ ≠ 0)
    (G : (shortWeierstrass (-3 : ZMod p) b).toAffine.Point) (hG_ne : G ≠ 0) (hnG : n • G = 0)
    (hle : p + 1 ≤ 2 * n) (hsq : 4 * p < (2 * n - (p + 1)) ^ 2)
    (ξ η : ZMod p) (hξη : ξ ≠ 0 ∨ η ≠ 0) :
    ‖∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
        Complex.exp (2 * Real.pi * Complex.I *
          ((ξ * affPointX (k.val • G) + η * affPointY (k.val • G)).val : ℂ) / (p : ℂ))‖ ≤
      if η ≠ 0 then 4 * Real.sqrt (p : ℝ) else 3 * Real.sqrt (p : ℝ) :=
  cofactor_one_expSum_sharp_weil hp5 (-3) b hΔ G hG_ne hnG hle hsq ξ η hξη


end Secp384k1Fortress
