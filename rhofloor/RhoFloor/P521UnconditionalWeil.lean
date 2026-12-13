module

public import RhoFloor.P521UnconditionalECPP
public import RhoFloor.Frontier.Track18

/-!
# 100% Unconditional Cofactor-1 Cardinality & Sharp Weil Additive Exponential-Sum Bounds on NIST `P-521`

This self-contained, 0-`sorry`, 0-`native_decide` Lean 4 module (axioms strictly within
`[propext, Classical.choice, Quot.sound]`) plugs our kernel-verified 27-step Goldwasser–Kilian
ECPP primality proof of `p521_n` (`RhoFloor.P521UnconditionalECPP.p521_n_prime`) directly into
Track 18's unconditional Bombieri–Stepanov / divisor-ideal trace Weil engine
(`RhoFloor.Frontier.Track18.nist_type_a_neg3_expSum_sharp_weil`), establishing the exact NIST
`P-521` (`secp521r1`, `y² = x³ - 3x + b` over `𝔽_{2^521 - 1}`) peer to
`Track18.secp256k1_expSum_sharp_weil`:

1. **`p521_addOrderOf_G`:** Unconditional exact generator order `addOrderOf p521_G = p521_n`.
2. **`p521_cofactor_one_card_and_sum` / `p521_fintype_card_eq_n`:** Unconditional cofactor-1 group
   order `#E_{P-521}(𝔽_p) = p521_n` and exact affine-point sum bijections over
   `Icc 1 (p521_n - 1)` and `(Finset.univ : Finset (ZMod p521_n)).erase 0`.
3. **`p521_expSum_sharp_weil_eta_ne_zero` (`≤ 4√p`) & `p521_expSum_sharp_weil_eta_eq_zero` (`≤ 3√p`):**
   100% unconditional sharp Weil additive exponential-sum bounds on literal NIST `P-521`
   (zero unproved primality, cofactor, Hasse, `L`-series, or étale-cohomology hypotheses).
4. **`p521_expSum_sharp_weil`:** Unified 100% unconditional sharp Weil bound in literal
   `Complex.exp (2πi (ξ x(kG) + η y(kG)) / p)` form over `k ∈ (ℤ / p521_n ℤ) \ {0}`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024
set_option maxRecDepth 65536

namespace RhoFloor.P521UnconditionalWeil

open scoped BigOperators Classical
open RhoFloor.BitcoinPQShrincsVsP521Floor
open RhoFloor.P521UnconditionalECPP
open RhoFloor.Frontier.Track18

instance p521_p_fact_prime : Fact p521_p.Prime := ⟨p521_p_prime⟩
instance p521_n_fact_prime : Fact p521_n.Prime := ⟨p521_n_prime⟩

private theorem p521_p_ge_five : 5 ≤ p521_p := by decide

private theorem p521_hasse_hle : p521_p + 1 ≤ 2 * p521_n := by decide

private theorem p521_hasse_hsq : 4 * p521_p < (2 * p521_n - (p521_p + 1)) ^ 2 := by decide

private lemma nat_card_of_fintype_card {α : Type*} {inst : Fintype α} {n : ℕ}
    (h : @Fintype.card α inst = n) : Nat.card α = n :=
  (@Nat.card_eq_fintype_card α inst).trans h

private lemma fintype_card_of_nat_card {α : Type*} {inst : Fintype α} {n : ℕ}
    (h : Nat.card α = n) : @Fintype.card α inst = n :=
  (@Nat.card_eq_fintype_card α inst).symm.trans h

/-- **100% Unconditional exact additive order of the NIST `P-521` base point:**
`addOrderOf p521_G = p521_n`. -/
theorem p521_addOrderOf_G : addOrderOf p521_G = p521_n := by
  have hdvd : addOrderOf p521_G ∣ p521_n := addOrderOf_dvd_of_nsmul_eq_zero p521_n_nsmul_G
  rcases (Nat.dvd_prime p521_n_prime).mp hdvd with h1 | hn
  · exfalso
    have h1G : 1 • p521_G = 0 := h1 ▸ addOrderOf_nsmul_eq_zero p521_G
    simp only [one_nsmul] at h1G
    exact p521_G_ne_zero h1G
  · exact hn

/-- **100% Unconditional Cofactor-1 Group Order `#E_{P-521}(𝔽_p) = p521_n` and Exact Affine-Point
Sum Bijections:**
Zero unproved primality or Hasse hypotheses — combines Lucas–Lehmer `p521_p_prime`, 27-step ECPP
`p521_n_prime`, `p521_n_nsmul_G`, and Track 18's `shortWeierstrass_cofactor_one_card_and_sum`. -/
theorem p521_cofactor_one_card_and_sum :
    Nat.card p521_affCurve.Point = p521_n ∧
    (∀ f : ZMod p521_p → ZMod p521_p → ℂ,
      ∑ k ∈ Finset.Icc 1 (p521_n - 1), f (affPointX (k • p521_G)) (affPointY (k • p521_G)) =
        ∑ xy ∈ Finset.univ.filter (fun xy : ZMod p521_p × ZMod p521_p =>
            xy.2 ^ 2 = xy.1 ^ 3 + (-3 : ZMod p521_p) * xy.1 + (p521_b : ZMod p521_p)),
          f xy.1 xy.2) ∧
    (∀ f : ZMod p521_p → ZMod p521_p → ℂ,
      ∑ k ∈ (Finset.univ : Finset (ZMod p521_n)).erase 0,
          f (affPointX (k.val • p521_G)) (affPointY (k.val • p521_G)) =
        ∑ xy ∈ Finset.univ.filter (fun xy : ZMod p521_p × ZMod p521_p =>
            xy.2 ^ 2 = xy.1 ^ 3 + (-3 : ZMod p521_p) * xy.1 + (p521_b : ZMod p521_p)),
          f xy.1 xy.2) := by
  have h := shortWeierstrass_cofactor_one_card_and_sum p521_p_ge_five (-3 : ZMod p521_p)
    (p521_b : ZMod p521_p) p521_curve_Δ_ne_zero p521_G p521_G_ne_zero p521_n_nsmul_G
    p521_hasse_hle p521_hasse_hsq
  exact ⟨nat_card_of_fintype_card h.1, h.2.1, h.2.2⟩

/-- `Fintype.card` version of cofactor-1 cardinality on `p521_affCurve.Point`. -/
theorem p521_fintype_card_eq_n :
    Fintype.card p521_affCurve.Point = p521_n :=
  fintype_card_of_nat_card p521_cofactor_one_card_and_sum.1

/-- **100% Unconditional Sharp Weil Bound on Literal NIST `P-521` (`η ≠ 0`, `≤ 4√p`):**
Exact `P-521` peer to `Track18.secp256k1_expSum_sharp_weil_eta_ne_zero`. -/
theorem p521_expSum_sharp_weil_eta_ne_zero
    {ξ η : ZMod p521_p} (hη : η ≠ 0) :
    ‖∑ k ∈ Finset.Icc 1 (p521_n - 1),
        (ZMod.stdAddChar (ξ * affPointX (k • p521_G) + η * affPointY (k • p521_G)) : ℂ)‖ ≤
      4 * Real.sqrt (p521_p : ℝ) := by
  rw [p521_cofactor_one_card_and_sum.2.1 (fun x y => (ZMod.stdAddChar (ξ * x + η * y) : ℂ))]
  exact (elliptic_expSum_sharp_weil_eta_ne_zero p521_p_ge_five p521_curve_Δ_ne_zero hη).2

/-- **100% Unconditional Sharp Weil Bound on Literal NIST `P-521` (`η = 0, ξ ≠ 0`, `≤ 3√p`):**
Exact `P-521` peer to `Track18.secp256k1_expSum_sharp_weil_eta_eq_zero`. -/
theorem p521_expSum_sharp_weil_eta_eq_zero
    {ξ : ZMod p521_p} (hξ : ξ ≠ 0) :
    ‖∑ k ∈ Finset.Icc 1 (p521_n - 1),
        (ZMod.stdAddChar (ξ * affPointX (k • p521_G)) : ℂ)‖ ≤
      3 * Real.sqrt (p521_p : ℝ) := by
  rw [p521_cofactor_one_card_and_sum.2.1 (fun x _ => (ZMod.stdAddChar (ξ * x) : ℂ))]
  exact (elliptic_expSum_sharp_weil_eta_eq_zero p521_p_ge_five p521_curve_Δ_ne_zero hξ).2

/-- **Unified 100% Unconditional Sharp Weil Additive Exponential-Sum Bound on Literal NIST `P-521`
in `exp(2πi (ξ x(kG) + η y(kG)) / p)` Form Over `k ∈ (ℤ / p521_n ℤ) \ {0}`:**
Exact `P-521` peer to `Track18.secp256k1_expSum_sharp_weil` — zero unproved primality, cofactor,
Hasse, `L`-series, or étale-cohomology hypotheses! -/
theorem p521_expSum_sharp_weil
    {ξ η : ZMod p521_p} (hξη : ξ ≠ 0 ∨ η ≠ 0) :
    ‖∑ k ∈ (Finset.univ : Finset (ZMod p521_n)).erase 0,
        Complex.exp (2 * Real.pi * Complex.I *
          ((ξ * affPointX (k.val • p521_G) + η * affPointY (k.val • p521_G)).val : ℂ) /
          (p521_p : ℂ))‖ ≤
      if η ≠ 0 then 4 * Real.sqrt (p521_p : ℝ) else 3 * Real.sqrt (p521_p : ℝ) :=
  nist_type_a_neg3_expSum_sharp_weil p521_p_ge_five (p521_b : ZMod p521_p)
    p521_curve_Δ_ne_zero p521_G p521_G_ne_zero p521_n_nsmul_G p521_hasse_hle p521_hasse_hsq
    ξ η hξη

end RhoFloor.P521UnconditionalWeil
