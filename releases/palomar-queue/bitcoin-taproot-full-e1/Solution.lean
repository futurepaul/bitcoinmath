module

public import BitcoinTaprootFullE1.Model
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import BitcoinTaprootFullE1

/-!
# Solution Module for `bitcoin-taproot-full-e1`

Proves all 14 headline theorems stated in `Challenge.lean` with zero `sorry`, zero `admit`,
zero custom `axiom`, zero `native_decide`, zero `unsafe`, and axioms strictly within
`[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

namespace BitcoinTaprootFullE1

open scoped BigOperators

/-! ### Full `E1` Lang-Twisted Sharp Weil Bounds -/

/-- Full `E1` sharp Weil bound (`η ≠ 0`, all `m ≥ 1` and `m = 1`). -/
theorem elliptic_lang_expSum_sharp_weil_eta_ne_zero
    {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    {a b ξ η : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ) (hη : η ≠ 0) :
    (∀ m ≥ 1, ‖langEllipticSumSeq a b χ ξ η m‖ ≤ 4 * (Real.sqrt (p : ℝ)) ^ m) ∧
    open Classical in
    ‖∑ P ∈ (Finset.univ : Finset (shortWeierstrass a b).toAffine.Point).erase 0,
        χ P * (ZMod.stdAddChar (ξ * affPointX P + η * affPointY P) : ℂ)‖ ≤
      4 * Real.sqrt (p : ℝ) :=
  elliptic_lang_expSum_sharp_weil_eta_ne_zero_impl hp5 hΔ χ hη

/-- Full `E1` sharp Weil bound (`η = 0, ξ ≠ 0`, all `m ≥ 1` and `m = 1`). -/
theorem elliptic_lang_expSum_sharp_weil_eta_eq_zero
    {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    {a b ξ : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ) (hξ : ξ ≠ 0) :
    (∀ m ≥ 1, ‖langEllipticSumSeq a b χ ξ 0 m‖ ≤ 3 * (Real.sqrt (p : ℝ)) ^ m) ∧
    open Classical in
    ‖∑ P ∈ (Finset.univ : Finset (shortWeierstrass a b).toAffine.Point).erase 0,
        χ P * (ZMod.stdAddChar (ξ * affPointX P) : ℂ)‖ ≤
      3 * Real.sqrt (p : ℝ) :=
  elliptic_lang_expSum_sharp_weil_eta_eq_zero_impl hp5 hΔ χ hξ

/-- Pure Lang character identity (`ξ = η = 0, χ ≠ 1`). -/
theorem elliptic_lang_expSum_zero_zero_eq_neg_one
    {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (χ : AddChar (shortWeierstrass a b).toAffine.Point ℂ) (hχ : χ ≠ 1) :
    (∀ m ≥ 1, langEllipticSumSeq a b χ 0 0 m = -1) ∧
    open Classical in
    (∑ P ∈ (Finset.univ : Finset (shortWeierstrass a b).toAffine.Point).erase 0, χ P) = -1 :=
  elliptic_lang_expSum_zero_zero_eq_neg_one_impl hp5 hΔ χ hχ

/-- Full `E1` sharp Weil bound for cofactor-1 prime-order smooth curves satisfying explicit Hasse margins. -/
theorem cofactor_one_full_E1_sharp_weil
    {p n : ℕ} [Fact p.Prime] [hn : Fact n.Prime] (hp5 : 5 ≤ p)
    (a b : ZMod p) (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (G : (shortWeierstrass a b).toAffine.Point) (hG_ne : G ≠ 0) (hnG : n • G = 0)
    (hle : p + 1 ≤ 2 * n) (hsq : 4 * p < (2 * n - (p + 1)) ^ 2)
    (α : ZMod n) (ξ η : ZMod p) (hξη : ξ ≠ 0 ∨ η ≠ 0) :
    ‖∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
        Complex.exp (2 * Real.pi * Complex.I * ((α * k).val : ℂ) / (n : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((ξ * affPointX (k.val • G) + η * affPointY (k.val • G)).val : ℂ) / (p : ℂ))‖ ≤
      if η ≠ 0 then 4 * Real.sqrt (p : ℝ) else 3 * Real.sqrt (p : ℝ) :=
  cofactor_one_full_E1_sharp_weil_impl hp5 a b hΔ G hG_ne hnG hle hsq α ξ η hξη

/-- Specialization of `cofactor_one_full_E1_sharp_weil` to general NIST-type `a = -3` curves. -/
theorem nist_type_a_neg3_full_E1_sharp_weil
    {p n : ℕ} [Fact p.Prime] [Fact n.Prime] (hp5 : 5 ≤ p)
    (b : ZMod p) (hΔ : (shortWeierstrass (-3 : ZMod p) b).Δ ≠ 0)
    (G : (shortWeierstrass (-3 : ZMod p) b).toAffine.Point) (hG_ne : G ≠ 0) (hnG : n • G = 0)
    (hle : p + 1 ≤ 2 * n) (hsq : 4 * p < (2 * n - (p + 1)) ^ 2)
    (α : ZMod n) (ξ η : ZMod p) (hξη : ξ ≠ 0 ∨ η ≠ 0) :
    ‖∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
        Complex.exp (2 * Real.pi * Complex.I * ((α * k).val : ℂ) / (n : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((ξ * affPointX (k.val • G) + η * affPointY (k.val • G)).val : ℂ) / (p : ℂ))‖ ≤
      if η ≠ 0 then 4 * Real.sqrt (p : ℝ) else 3 * Real.sqrt (p : ℝ) :=
  nist_type_a_neg3_full_E1_sharp_weil_impl hp5 b hΔ G hG_ne hnG hle hsq α ξ η hξη

/-- Unified full `E1` sharp Weil bound on Bitcoin's literal `secp256k1`. -/
theorem secp256k1_full_E1_sharp_weil
    (α : ZMod secp256k1_n) {ξ η : ZMod secp256k1_p} (hξη : ξ ≠ 0 ∨ η ≠ 0) :
    ‖∑ k ∈ (Finset.univ : Finset (ZMod secp256k1_n)).erase 0,
        Complex.exp (2 * Real.pi * Complex.I * ((α * k).val : ℂ) / (secp256k1_n : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((ξ * affPointX (k.val • secp256k1_G) + η * affPointY (k.val • secp256k1_G)).val : ℂ) /
          (secp256k1_p : ℂ))‖ ≤
      if η ≠ 0 then 4 * Real.sqrt (secp256k1_p : ℝ) else 3 * Real.sqrt (secp256k1_p : ℝ) :=
  secp256k1_full_E1_sharp_weil_impl α hξη

/-- Unified full `E1` sharp Weil bound on literal `NIST P-521` (ECPP-verified prime order `p521_n`). -/
theorem p521_full_E1_sharp_weil
    (α : ZMod p521_n) {ξ η : ZMod p521_p} (hξη : ξ ≠ 0 ∨ η ≠ 0) :
    ‖∑ k ∈ (Finset.univ : Finset (ZMod p521_n)).erase 0,
        Complex.exp (2 * Real.pi * Complex.I * ((α * k).val : ℂ) / (p521_n : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((ξ * affPointX (k.val • p521_G) + η * affPointY (k.val • p521_G)).val : ℂ) /
          (p521_p : ℂ))‖ ≤
      if η ≠ 0 then 4 * Real.sqrt (p521_p : ℝ) else 3 * Real.sqrt (p521_p : ℝ) :=
  p521_full_E1_sharp_weil_impl α hξη

/-! ### Coordinate Balance & Equidistribution on Literal Bitcoin `secp256k1` -/

/-- Exact 50/50 balance of BIP-340 `y_parity(k • secp256k1_G)`. -/
theorem secp256k1_yParity_exact_balance :
    (∑ k ∈ Finset.Icc 1 (secp256k1_n - 1),
        (boolSign (decide ((affPointY (k • secp256k1_G)).val % 2 = 1)) : ℤ) = 0) ∧
    (((Finset.Icc 1 (secp256k1_n - 1)).filter fun k =>
        (affPointY (k • secp256k1_G)).val % 2 = 0).card = (secp256k1_n - 1) / 2) ∧
    (((Finset.Icc 1 (secp256k1_n - 1)).filter fun k =>
        (affPointY (k • secp256k1_G)).val % 2 = 1).card = (secp256k1_n - 1) / 2) ∧
    (∑ k ∈ Finset.Icc 1 (secp256k1_n - 1),
        sineMask secp256k1_p (affPointY (k • secp256k1_G)) = 0) :=
  secp256k1_yParity_exact_balance_impl

/-- Unconditional equidistribution of `sineMask(x(k • secp256k1_G))` and `LSB(x(k • secp256k1_G))`. -/
theorem secp256k1_xLsb_unconditional_equidistribution :
    (|∑ k ∈ Finset.Icc 1 (secp256k1_n - 1),
        sineMask secp256k1_p (affPointX (k • secp256k1_G))| ≤
      3 * Real.sqrt (secp256k1_p : ℝ)) ∧
    (|∑ k ∈ Finset.Icc 1 (secp256k1_n - 1),
        (boolSign (decide ((affPointX (k • secp256k1_G)).val % 2 = 1)) : ℝ)| ≤
      3 * Real.sqrt (secp256k1_p : ℝ) *
        ((2 / Real.pi) * Real.log (secp256k1_p : ℝ) + 1)) ∧
    (|∑ k ∈ Finset.Icc 1 (secp256k1_n - 1),
        (boolSign (decide ((affPointX (k • secp256k1_G)).val % 2 = 1)) : ℝ)| <
      345 * Real.sqrt (secp256k1_p : ℝ)) ∧
    (|∑ k ∈ Finset.Icc 1 (secp256k1_n - 1),
        (boolSign (decide ((affPointX (k • secp256k1_G)).val % 2 = 1)) : ℝ)| <
      ((secp256k1_n - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 119) :=
  secp256k1_xLsb_unconditional_equidistribution_impl

/-! ### Unconditional Exponential Taproot / Key-Tweak Circuit & Sign-Rank Lower Bounds -/

/-- Unconditional circuit and sign-rank lower bounds for `y_parity((a + b) • secp256k1_G)`. -/
theorem secp256k1_taproot_yParity_unconditional_floors :
    (2 ^ 124 < signRank (boolSignMatrix secpTaprootYParity)) ∧
    (∀ P : UPPProtocol (ZMod secp256k1_n) (ZMod secp256k1_n),
      P.Computes secpTaprootYParity → 125 ≤ P.depth) ∧
    (2 ^ 123 < signRank (boolSignMatrix secpTaprootYParityBits)) ∧
    (∀ P : UPPProtocol (Cube 255) (Cube 255),
      P.Computes secpTaprootYParityBits → 124 ≤ P.depth) ∧
    (∀ {s : ℕ} (C : ThrOfLTF s (Cube 255) (Cube 255)),
      (∀ u v, C.eval u v = secpTaprootYParityBits u v) → 2 ^ 117 < C.weightSum) ∧
    (∀ {s : ℕ} (C : MajOfLTF s (Cube 255) (Cube 255)),
      (∀ u v, C.eval u v = secpTaprootYParityBits u v) → 2 ^ 117 < s) ∧
    (∀ {s : ℕ} (w : Fin s → Fin (255 + 255) → ℤ) (θ : Fin s → ℤ) (topThr : ℤ),
      (∀ u v : Cube 255,
        decide (topThr ≤ ∑ i : Fin s, if evalLTF (w i) (θ i) (Fin.append u v) then (1 : ℤ) else 0) =
          secpTaprootYParityBits u v) →
      2 ^ 117 < s) ∧
    (∀ {s : ℕ} (C : RealThrOfLTF s (Cube 255) (Cube 255)),
      (∀ u v, C.eval u v = secpTaprootYParityBits u v) → 57 ≤ s) :=
  secp256k1_taproot_yParity_unconditional_floors_impl

/-- Unconditional circuit and sign-rank lower bounds for `LSB(x((a + b) • secp256k1_G))`. -/
theorem secp256k1_taproot_xLsb_unconditional_floors :
    (2 ^ 125 < signRank (boolSignMatrix secpTaprootXLsb)) ∧
    (∀ P : UPPProtocol (ZMod secp256k1_n) (ZMod secp256k1_n),
      P.Computes secpTaprootXLsb → 126 ≤ P.depth) ∧
    (2 ^ 124 < signRank (boolSignMatrix secpTaprootXLsbBits)) ∧
    (∀ P : UPPProtocol (Cube 255) (Cube 255),
      P.Computes secpTaprootXLsbBits → 125 ≤ P.depth) ∧
    (∀ {s : ℕ} (C : ThrOfLTF s (Cube 255) (Cube 255)),
      (∀ u v, C.eval u v = secpTaprootXLsbBits u v) → 2 ^ 117 < C.weightSum) ∧
    (∀ {s : ℕ} (C : MajOfLTF s (Cube 255) (Cube 255)),
      (∀ u v, C.eval u v = secpTaprootXLsbBits u v) → 2 ^ 117 < s) ∧
    (∀ {s : ℕ} (w : Fin s → Fin (255 + 255) → ℤ) (θ : Fin s → ℤ) (topThr : ℤ),
      (∀ u v : Cube 255,
        decide (topThr ≤ ∑ i : Fin s, if evalLTF (w i) (θ i) (Fin.append u v) then (1 : ℤ) else 0) =
          secpTaprootXLsbBits u v) →
      2 ^ 117 < s) ∧
    (∀ {s : ℕ} (C : RealThrOfLTF s (Cube 255) (Cube 255)),
      (∀ u v, C.eval u v = secpTaprootXLsbBits u v) → 57 ≤ s) :=
  secp256k1_taproot_xLsb_unconditional_floors_impl

/-- Unconditional direct unweighted `±1` sign-matrix spectral operator-norm bounds on `secp256k1`. -/
theorem secp256k1_taproot_direct_signMatrix_opNorm_unconditional :
    HasOpNormLe (boolSignMatrix secpTaprootYParity)
      (1 + 4 * Real.sqrt (secp256k1_p : ℝ) * ((2 / Real.pi) * Real.log (secp256k1_p : ℝ) + 1)) ∧
    HasOpNormLe (boolSignMatrix secpTaprootXLsb)
      (1 + 3 * Real.sqrt (secp256k1_p : ℝ) * ((2 / Real.pi) * Real.log (secp256k1_p : ℝ) + 1)) ∧
    HasOpNormLe (boolSignMatrix secpTaprootYParity) (460 * Real.sqrt (secp256k1_p : ℝ)) ∧
    HasOpNormLe (boolSignMatrix secpTaprootXLsb) (346 * Real.sqrt (secp256k1_p : ℝ)) :=
  secp256k1_taproot_direct_signMatrix_opNorm_unconditional_impl

/-- Unconditional circuit and sign-rank lower bounds for `y_parity((a + b) • p521_G)` on literal `NIST P-521`. -/
theorem p521_taproot_yParity_unconditional_floors :
    (2 ^ 257 < signRank (boolSignMatrix p521TaprootYParity)) ∧
    (∀ P : UPPProtocol (ZMod p521_n) (ZMod p521_n),
      P.Computes p521TaprootYParity → 258 ≤ P.depth) ∧
    (2 ^ 256 < signRank (boolSignMatrix p521TaprootYParityBits)) ∧
    (∀ P : UPPProtocol (Cube 520) (Cube 520),
      P.Computes p521TaprootYParityBits → 257 ≤ P.depth) ∧
    (∀ {s : ℕ} (C : ThrOfLTF s (Cube 520) (Cube 520)),
      (∀ u v, C.eval u v = p521TaprootYParityBits u v) → 2 ^ 248 < C.weightSum) ∧
    (∀ {s : ℕ} (C : MajOfLTF s (Cube 520) (Cube 520)),
      (∀ u v, C.eval u v = p521TaprootYParityBits u v) → 2 ^ 248 < s) ∧
    (∀ {s : ℕ} (w : Fin s → Fin (520 + 520) → ℤ) (θ : Fin s → ℤ) (topThr : ℤ),
      (∀ u v : Cube 520,
        decide (topThr ≤ ∑ i : Fin s, if evalLTF (w i) (θ i) (Fin.append u v) then (1 : ℤ) else 0) =
          p521TaprootYParityBits u v) →
      2 ^ 248 < s) ∧
    (∀ {s : ℕ} (C : RealThrOfLTF s (Cube 520) (Cube 520)),
      (∀ u v, C.eval u v = p521TaprootYParityBits u v) → 102 ≤ s) :=
  p521_taproot_yParity_unconditional_floors_impl

/-- Unconditional circuit and sign-rank lower bounds for `LSB(x((a + b) • p521_G))` on literal `NIST P-521`. -/
theorem p521_taproot_xLsb_unconditional_floors :
    (2 ^ 257 < signRank (boolSignMatrix p521TaprootXLsb)) ∧
    (∀ P : UPPProtocol (ZMod p521_n) (ZMod p521_n),
      P.Computes p521TaprootXLsb → 258 ≤ P.depth) ∧
    (2 ^ 256 < signRank (boolSignMatrix p521TaprootXLsbBits)) ∧
    (∀ P : UPPProtocol (Cube 520) (Cube 520),
      P.Computes p521TaprootXLsbBits → 257 ≤ P.depth) ∧
    (∀ {s : ℕ} (C : ThrOfLTF s (Cube 520) (Cube 520)),
      (∀ u v, C.eval u v = p521TaprootXLsbBits u v) → 9 * 2 ^ 246 < C.weightSum) ∧
    (∀ {s : ℕ} (C : MajOfLTF s (Cube 520) (Cube 520)),
      (∀ u v, C.eval u v = p521TaprootXLsbBits u v) → 9 * 2 ^ 246 < s) ∧
    (∀ {s : ℕ} (w : Fin s → Fin (520 + 520) → ℤ) (θ : Fin s → ℤ) (topThr : ℤ),
      (∀ u v : Cube 520,
        decide (topThr ≤ ∑ i : Fin s, if evalLTF (w i) (θ i) (Fin.append u v) then (1 : ℤ) else 0) =
          p521TaprootXLsbBits u v) →
      9 * 2 ^ 246 < s) ∧
    (∀ {s : ℕ} (C : RealThrOfLTF s (Cube 520) (Cube 520)),
      (∀ u v, C.eval u v = p521TaprootXLsbBits u v) → 103 ≤ s) :=
  p521_taproot_xLsb_unconditional_floors_impl

end BitcoinTaprootFullE1
