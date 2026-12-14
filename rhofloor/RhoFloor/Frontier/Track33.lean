module

public import Mathlib
public import RhoFloor.WeilCharSumEngine
public import RhoFloor.P521UnconditionalWeil
public import RhoFloor.ForsterSignRankFloor
public import RhoFloor.Frontier.Track21
public import RhoFloor.Frontier.Track25
public import RhoFloor.Frontier.Track33Core

/-!
# Track 33: Unconditional Arbitrary-Depth Bitcoin `secp256k1` & `NIST P-521` `MC`, `MAJ ∘ XOR`,
Taproot Symmetric ECDLP, BIP-340 `lift_x`, Arbitrary-Partition `signRank`, & Multi-Output Floors

Imports the finite-sum Riesz–Weil + affine-collapse engine (no `MeasureTheory` lemmas invoked) from
`RhoFloor.Frontier.Track33Core` and proves all Tier A-I (`A1.4`) and Tier A-II (`A2.1`, `A2.2`)
zero-hypothesis unconditional theorems on literal Bitcoin `secp256k1` and `NIST P-521`:

- **Section 4 (`A1.4`):** Zero-hypothesis full `E1` sharp Weil on `NIST P-521`, curve membership
  (`MC ≥ 21 / 46`, `MAJ ∘ XOR > 2^{20.92} / 2^{45.83}`), Taproot symmetric ECDLP (`MC ≥ 19 / 44`),
  BIP-340 `lift_x(x) ↦ lsb(k)` (`y` even, `MC ≥ 18 / 43`, zero `G4`!), and scalar multiplication
  single output bits `k ↦ x_j(kG)` (LSB `MC ≥ 20 / 45`, MSB `MC ≥ 20 / 45`, EVERY bit `j`: `MC ≥ 12 / 36`).
- **Section 5 (`A2.1`, `A2.2`, & Capstone):** Arbitrary `(242, 13)` / `(491, 29)` bit-partition
  `signRank(isValidX)` (`≥ 54`, `UPP ≥ 6` on `secp256k1`; `≥ 11760`, `UPP ≥ 14` on `NIST P-521`),
  truncated multi-output `k ↦ x_{0..d-1}(kG)` via `Track25` (`MC, C_{B₂}^{nl} ≥ 25` at `d = 22` on
  `secp256k1`, `MC, C_{B₂}^{nl} ≥ 84` at `d = 81` on `NIST P-521`), and the Unified Master Capstone
  Theorem (20 top-level conjuncts bundling all 22 concrete zero-hypothesis unconditional lower-bound theorems).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024

namespace RhoFloor.Frontier.Track33

open scoped BigOperators Classical
open RhoFloor.Frontier.Track25 (boolToZ2 MCCircuit MCProgram MCAffine MCGate)

/-! ## Section 4: Zero-Hypothesis Unconditional Literal `secp256k1` & `NIST P-521` Flagships (`A1.4`) -/

section Section4BitcoinAndP521Flagships

open RhoFloor.Secp256k1
open RhoFloor.BitcoinPQShrincsVsP521Floor
open RhoFloor.P521UnconditionalECPP
open RhoFloor.P521UnconditionalWeil
open RhoFloor.WeilCharSumEngine
open RhoFloor.Frontier.Track21 (shortWeierstrass shortWeierstrass_equation_iff affPointX affPointY
  shortWeierstrass_cofactor_one_addEquiv cofactor_one_full_E1_sharp_weil
  cofactor_one_zero_additive_nontriv_eq_neg_one nist_type_a_neg3_full_E1_sharp_weil
  secp256k1_full_E1_sharp_weil secp256k1_pure_lang_eq_neg_one)

/-! ### 4.1 Small-Integer Power Arithmetic & Concrete Curve Parameter Bounds (Zero Giant `norm_num`!) -/

lemma pow_53_40_16_le : (53 / 40 : ℝ) ^ 16 ≤ (141018 / 100000 : ℝ) * 2 ^ 6 := by
  norm_num

lemma pow_53_40_128_le : (53 / 40 : ℝ) ^ 128 ≤ (39101 / 40000 : ℝ) * 2 ^ 52 := by
  have h1 : (53 / 40 : ℝ) ^ 128 = ((53 / 40 : ℝ) ^ 16) ^ 8 := by rw [← pow_mul]
  rw [h1]
  calc ((53 / 40 : ℝ) ^ 16) ^ 8
      ≤ ((141018 / 100000 : ℝ) * 2 ^ 6) ^ 8 :=
        pow_le_pow_left₀ (by positivity) pow_53_40_16_le 8
    _ = (141018 / 100000 : ℝ) ^ 8 * 2 ^ 48 := by rw [mul_pow, ← pow_mul]
    _ ≤ (156404 / 10000 : ℝ) * 2 ^ 48 := by
        refine mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = (39101 / 40000 : ℝ) * 2 ^ 52 := by
        rw [show (2 : ℝ) ^ 52 = (2 : ℝ) ^ 4 * (2 : ℝ) ^ 48 by rw [← pow_add]]
        ring

lemma pow_53_40_255_le :
    (53 / 40 : ℝ) ^ 255 ≤ (40 / 53 : ℝ) * (39101 / 40000 : ℝ) ^ 2 * (2 : ℝ) ^ 104 := by
  have h1 : (53 / 40 : ℝ) ^ 255 = (40 / 53 : ℝ) * ((53 / 40 : ℝ) ^ 128) ^ 2 := by
    have : (53 / 40 : ℝ) ^ 256 = ((53 / 40 : ℝ) ^ 128) ^ 2 := by rw [← pow_mul]
    rw [← this, show (256 : ℕ) = 255 + 1 by rfl, pow_succ]
    ring
  rw [h1]
  calc (40 / 53 : ℝ) * ((53 / 40 : ℝ) ^ 128) ^ 2
      ≤ (40 / 53 : ℝ) * ((39101 / 40000 : ℝ) * 2 ^ 52) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) pow_53_40_128_le 2) (by positivity)
    _ = (40 / 53 : ℝ) * (39101 / 40000 : ℝ) ^ 2 * (2 : ℝ) ^ 104 := by
        rw [mul_pow, ← pow_mul]; ring

lemma pow_53_40_520_le :
    (53 / 40 : ℝ) ^ 520 ≤ (53 / 40 : ℝ) ^ 8 * (39101 / 40000 : ℝ) ^ 4 * (2 : ℝ) ^ 208 := by
  have h1 : (53 / 40 : ℝ) ^ 520 = (53 / 40 : ℝ) ^ 8 * ((53 / 40 : ℝ) ^ 128) ^ 4 := by
    rw [← pow_mul, ← pow_add]
  rw [h1]
  calc (53 / 40 : ℝ) ^ 8 * ((53 / 40 : ℝ) ^ 128) ^ 4
      ≤ (53 / 40 : ℝ) ^ 8 * ((39101 / 40000 : ℝ) * 2 ^ 52) ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) pow_53_40_128_le 4) (by positivity)
    _ = (53 / 40 : ℝ) ^ 8 * (39101 / 40000 : ℝ) ^ 4 * (2 : ℝ) ^ 208 := by
        rw [mul_pow, ← pow_mul]; ring

lemma sqrt_two_le_14143 : Real.sqrt 2 ≤ 14143 / 10000 := by
  rw [Real.sqrt_le_left (by norm_num)]; norm_num

lemma K_half_le_of_gap {m q : ℕ} (hq : q < 2 ^ (m + 1))
    (hgap : 800000 * (2 ^ (m + 1) - q) ≤ 2 ^ (m + 1)) :
    (5 / 3 : ℝ) + (8 / 3 : ℝ) * (1 - (q : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ)) ≤ 500001 / 300000 := by
  have h2pos : (0 : ℝ) < ((2 ^ (m + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
  have hgapR : 800000 * (((2 ^ (m + 1) : ℕ) : ℝ) - (q : ℝ)) ≤ ((2 ^ (m + 1) : ℕ) : ℝ) := by
    have hcast : ((800000 * (2 ^ (m + 1) - q) : ℕ) : ℝ) ≤ ((2 ^ (m + 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hgap
    rw [Nat.cast_mul, Nat.cast_sub hq.le] at hcast
    simpa using hcast
  have h1 : 1 - (q : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ) ≤ 1 / 800000 := by
    rw [show 1 - (q : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ) =
        (((2 ^ (m + 1) : ℕ) : ℝ) - (q : ℝ)) / ((2 ^ (m + 1) : ℕ) : ℝ) by field_simp]
    rw [div_le_div_iff₀ h2pos (by norm_num)]
    linarith
  linarith

lemma secp_p_nat_bounds :
    5 ≤ Secp256k1.p ∧ 2 ^ 255 < Secp256k1.p ∧ Secp256k1.p < 2 ^ 256 ∧
    800000 * (2 ^ 256 - Secp256k1.p) ≤ 2 ^ 256 ∧
    100 * (2 ^ 256 - Secp256k1.p) ≤ Secp256k1.p := by decide

lemma secp_n_nat_bounds :
    5 ≤ Secp256k1.n ∧ 2 ^ 255 < Secp256k1.n ∧ Secp256k1.n < 2 ^ 256 ∧
    800000 * (2 ^ 256 - Secp256k1.n) ≤ 2 ^ 256 ∧
    Secp256k1.p + 1 ≤ 2 * Secp256k1.n ∧
    4 * Secp256k1.p < (2 * Secp256k1.n - (Secp256k1.p + 1)) ^ 2 := by decide

lemma p521_p_nat_bounds :
    5 ≤ p521_p ∧ 2 ^ 520 < p521_p ∧ p521_p < 2 ^ 521 ∧
    800000 * (2 ^ 521 - p521_p) ≤ 2 ^ 521 ∧
    100 * (2 ^ 521 - p521_p) ≤ p521_p := by decide

lemma p521_n_nat_bounds :
    5 ≤ p521_n ∧ 2 ^ 520 < p521_n ∧ p521_n < 2 ^ 521 ∧
    800000 * (2 ^ 521 - p521_n) ≤ 2 ^ 521 ∧
    p521_p + 1 ≤ 2 * p521_n ∧
    4 * p521_p < (2 * p521_n - (p521_p + 1)) ^ 2 := by decide

lemma sqrt_secp_p_le : Real.sqrt (Secp256k1.p : ℝ) ≤ (2 : ℝ) ^ 128 := by
  rw [Real.sqrt_le_left (by positivity)]
  have h1 : (Secp256k1.p : ℝ) ≤ ((2 ^ 256 : ℕ) : ℝ) := by exact_mod_cast secp_p_nat_bounds.2.2.1.le
  rw [Nat.cast_pow, Nat.cast_ofNat] at h1
  calc (Secp256k1.p : ℝ) ≤ (2 : ℝ) ^ 256 := h1
    _ = ((2 : ℝ) ^ 128) ^ 2 := by rw [← pow_mul]

lemma sqrt_p521_p_le : Real.sqrt (p521_p : ℝ) ≤ (14143 / 10000 : ℝ) * (2 : ℝ) ^ 260 := by
  have h1 : (p521_p : ℝ) ≤ 2 * ((2 : ℝ) ^ 260) ^ 2 := by
    have hc : (p521_p : ℝ) ≤ ((2 ^ 521 : ℕ) : ℝ) := by exact_mod_cast p521_p_nat_bounds.2.2.1.le
    rw [Nat.cast_pow, Nat.cast_ofNat] at hc
    calc (p521_p : ℝ) ≤ (2 : ℝ) ^ 521 := hc
      _ = 2 * ((2 : ℝ) ^ 260) ^ 2 := by rw [← pow_mul, ← pow_succ']
  calc Real.sqrt (p521_p : ℝ)
      ≤ Real.sqrt (2 * ((2 : ℝ) ^ 260) ^ 2) := Real.sqrt_le_sqrt h1
    _ = Real.sqrt 2 * Real.sqrt (((2 : ℝ) ^ 260) ^ 2) := Real.sqrt_mul (by norm_num) _
    _ = Real.sqrt 2 * (2 : ℝ) ^ 260 := by rw [Real.sqrt_sq (by positivity)]
    _ ≤ (14143 / 10000 : ℝ) * (2 : ℝ) ^ 260 :=
        mul_le_mul_of_nonneg_right sqrt_two_le_14143 (by positivity)

lemma log_secp_p_le : Real.log (Secp256k1.p : ℝ) ≤ 178 := by
  have h1 : (Secp256k1.p : ℝ) ≤ (2 : ℝ) ^ 256 := by
    have := secp_p_nat_bounds.2.2.1.le; exact_mod_cast this
  have h2 : Real.log (Secp256k1.p : ℝ) ≤ 256 * Real.log 2 := by
    calc Real.log (Secp256k1.p : ℝ) ≤ Real.log ((2 : ℝ) ^ 256) :=
          Real.log_le_log (Nat.cast_pos.mpr (by have := secp_p_nat_bounds.1; omega)) h1
      _ = 256 * Real.log 2 := by rw [Real.log_pow]; norm_num
  linarith [Real.log_two_lt_d9]

lemma log_p521_p_le : Real.log (p521_p : ℝ) ≤ 362 := by
  have h1 : (p521_p : ℝ) ≤ (2 : ℝ) ^ 521 := by
    have := p521_p_nat_bounds.2.2.1.le; exact_mod_cast this
  have h2 : Real.log (p521_p : ℝ) ≤ 521 * Real.log 2 := by
    calc Real.log (p521_p : ℝ) ≤ Real.log ((2 : ℝ) ^ 521) :=
          Real.log_le_log (Nat.cast_pos.mpr (by have := p521_p_nat_bounds.1; omega)) h1
      _ = 521 * Real.log 2 := by rw [Real.log_pow]; norm_num
  linarith [Real.log_two_lt_d9]

/-- Concrete `secp256k1` `L¹` ceiling for `walshRieszSum a` on `Fin q` (`q = Secp256k1.p` or `n`). -/
noncomputable def secpL1Bound : ℝ :=
  (500001 / 300000 : ℝ) * (164143 / 140000 : ℝ) * (40 / 53 : ℝ) * (39101 / 40000 : ℝ) ^ 2 * (2 : ℝ) ^ 104

/-- Concrete `NIST P-521` `L¹` ceiling for `walshRieszSum a` on `Fin q` (`q = p521_p` or `p521_n`). -/
noncomputable def p521L1Bound : ℝ :=
  (500001 / 300000 : ℝ) * (164143 / 140000 : ℝ) * (53 / 40 : ℝ) ^ 8 * (39101 / 40000 : ℝ) ^ 4 * (2 : ℝ) ^ 208

lemma secp_p_walsh_L1_le (a : Fin 255 → Bool) :
    (Secp256k1.p : ℝ)⁻¹ * ∑ ξ : Fin Secp256k1.p, ‖walshRieszSum a ((ξ.val : ℝ) / (Secp256k1.p : ℝ))‖ ≤
      secpL1Bound := by
  have h1 := modulus_walsh_riesz_L1_le_tight (m := 255) (p := Secp256k1.p) (by omega)
    secp_p_nat_bounds.2.1 secp_p_nat_bounds.2.2.1 a
  have hK := K_half_le_of_gap secp_p_nat_bounds.2.2.1 secp_p_nat_bounds.2.2.2.1
  have hp := pow_53_40_255_le
  unfold secpL1Bound
  calc _ ≤ _ := h1
    _ ≤ (500001 / 300000 : ℝ) * (164143 / 140000 : ℝ) * (53 / 40 : ℝ) ^ 255 := by gcongr
    _ ≤ (500001 / 300000 : ℝ) * (164143 / 140000 : ℝ) *
          ((40 / 53 : ℝ) * (39101 / 40000 : ℝ) ^ 2 * (2 : ℝ) ^ 104) := by gcongr
    _ = _ := by ring

lemma secp_n_walsh_L1_le (a : Fin 255 → Bool) :
    (Secp256k1.n : ℝ)⁻¹ * ∑ ξ : Fin Secp256k1.n, ‖walshRieszSum a ((ξ.val : ℝ) / (Secp256k1.n : ℝ))‖ ≤
      secpL1Bound := by
  have h1 := modulus_walsh_riesz_L1_le_tight (m := 255) (p := Secp256k1.n) (by omega)
    secp_n_nat_bounds.2.1 secp_n_nat_bounds.2.2.1 a
  have hK := K_half_le_of_gap secp_n_nat_bounds.2.2.1 secp_n_nat_bounds.2.2.2.1
  have hp := pow_53_40_255_le
  unfold secpL1Bound
  calc _ ≤ _ := h1
    _ ≤ (500001 / 300000 : ℝ) * (164143 / 140000 : ℝ) * (53 / 40 : ℝ) ^ 255 := by gcongr
    _ ≤ (500001 / 300000 : ℝ) * (164143 / 140000 : ℝ) *
          ((40 / 53 : ℝ) * (39101 / 40000 : ℝ) ^ 2 * (2 : ℝ) ^ 104) := by gcongr
    _ = _ := by ring

lemma p521_p_walsh_L1_le (a : Fin 520 → Bool) :
    (p521_p : ℝ)⁻¹ * ∑ ξ : Fin p521_p, ‖walshRieszSum a ((ξ.val : ℝ) / (p521_p : ℝ))‖ ≤
      p521L1Bound := by
  have h1 := modulus_walsh_riesz_L1_le_tight (m := 520) (p := p521_p) (by omega)
    p521_p_nat_bounds.2.1 p521_p_nat_bounds.2.2.1 a
  have hK := K_half_le_of_gap p521_p_nat_bounds.2.2.1 p521_p_nat_bounds.2.2.2.1
  have hp := pow_53_40_520_le
  unfold p521L1Bound
  calc _ ≤ _ := h1
    _ ≤ (500001 / 300000 : ℝ) * (164143 / 140000 : ℝ) * (53 / 40 : ℝ) ^ 520 := by gcongr
    _ ≤ (500001 / 300000 : ℝ) * (164143 / 140000 : ℝ) *
          ((53 / 40 : ℝ) ^ 8 * (39101 / 40000 : ℝ) ^ 4 * (2 : ℝ) ^ 208) := by gcongr
    _ = _ := by ring

lemma p521_n_walsh_L1_le (a : Fin 520 → Bool) :
    (p521_n : ℝ)⁻¹ * ∑ ξ : Fin p521_n, ‖walshRieszSum a ((ξ.val : ℝ) / (p521_n : ℝ))‖ ≤
      p521L1Bound := by
  have h1 := modulus_walsh_riesz_L1_le_tight (m := 520) (p := p521_n) (by omega)
    p521_n_nat_bounds.2.1 p521_n_nat_bounds.2.2.1 a
  have hK := K_half_le_of_gap p521_n_nat_bounds.2.2.1 p521_n_nat_bounds.2.2.2.1
  have hp := pow_53_40_520_le
  unfold p521L1Bound
  calc _ ≤ _ := h1
    _ ≤ (500001 / 300000 : ℝ) * (164143 / 140000 : ℝ) * (53 / 40 : ℝ) ^ 520 := by gcongr
    _ ≤ (500001 / 300000 : ℝ) * (164143 / 140000 : ℝ) *
          ((53 / 40 : ℝ) ^ 8 * (39101 / 40000 : ℝ) ^ 4 * (2 : ℝ) ^ 208) := by gcongr
    _ = _ := by ring

/-! ### 4.2 Zero-Hypothesis Unconditional Full `E1` Sharp Weil on Literal `NIST P-521` & Cofactor-1 Geometry -/

/-- **100% Unconditional Full `E1` Sharp Weil Bound on Literal `NIST P-521`** (`secp521r1`,
`y² = x³ - 3x + b₅₂₁` over `𝔽_{2^521 - 1}`), for EVERY `α ∈ ℤ/p521_n ℤ` and `(ξ, η) ≠ (0, 0)`.
Combines Ben Carman's `P521UnconditionalECPP` / `P521UnconditionalWeil` with Track 21's
`nist_type_a_neg3_full_E1_sharp_weil` — ZERO unproved hypotheses! -/
theorem p521_full_E1_sharp_weil
    (α : ZMod p521_n) {ξ η : ZMod p521_p} (hξη : ξ ≠ 0 ∨ η ≠ 0) :
    ‖∑ k ∈ (Finset.univ : Finset (ZMod p521_n)).erase 0,
        Complex.exp (2 * Real.pi * Complex.I * ((α * k).val : ℂ) / (p521_n : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((ξ * affPointX (k.val • p521_G) + η * affPointY (k.val • p521_G)).val : ℂ) /
          (p521_p : ℂ))‖ ≤
      if η ≠ 0 then 4 * Real.sqrt (p521_p : ℝ) else 3 * Real.sqrt (p521_p : ℝ) :=
  nist_type_a_neg3_full_E1_sharp_weil p521_p_nat_bounds.1 (p521_b : ZMod p521_p)
    p521_curve_Δ_ne_zero p521_G p521_G_ne_zero p521_n_nsmul_G
    p521_n_nat_bounds.2.2.2.2.1 p521_n_nat_bounds.2.2.2.2.2 α ξ η hξη

/-- Pure Lang twist (`ξ = η = 0, α ≠ 0`) on literal `NIST P-521`: exact `= -1`. -/
theorem p521_pure_lang_eq_neg_one {α : ZMod p521_n} (hα : α ≠ 0) :
    (∑ k ∈ (Finset.univ : Finset (ZMod p521_n)).erase 0,
        Complex.exp (2 * Real.pi * Complex.I * ((α * k).val : ℂ) / (p521_n : ℂ))) = -1 :=
  cofactor_one_zero_additive_nontriv_eq_neg_one p521_p_nat_bounds.1 (-3 : ZMod p521_p)
    (p521_b : ZMod p521_p) p521_curve_Δ_ne_zero p521_G p521_G_ne_zero p521_n_nsmul_G
    p521_n_nat_bounds.2.2.2.2.1 p521_n_nat_bounds.2.2.2.2.2 hα

/-- On any cofactor-1 odd-prime-order elliptic curve, the cubic `x³ + a x + b` NEVER vanishes,
every nonzero point `k • G` (`1 ≤ k < n`) has `y ≠ 0`, `(-k) • G` negates `y` and fixes `x`, and
summing a function of `x` over `k ∈ (ZMod n) \ {0}` equals `∑_x (1 + χ₂(x³ + ax + b)) f(x)`. -/
lemma cofactor_one_geometry
    {p n : ℕ} [hp : Fact p.Prime] [hn : Fact n.Prime] (hp5 : 5 ≤ p) (hn3 : 3 ≤ n)
    (a b : ZMod p) (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (G : (shortWeierstrass a b).toAffine.Point) (hG_ne : G ≠ 0) (hnG : n • G = 0)
    (hle : p + 1 ≤ 2 * n) (hsq : 4 * p < (2 * n - (p + 1)) ^ 2) :
    (∀ x : ZMod p, x ^ 3 + a * x + b ≠ 0) ∧
    (∀ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℝ) = 1 ∨
      (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℝ) = -1) ∧
    (∀ k : ZMod n, k ≠ 0 →
      affPointY (k.val • G) ≠ 0 ∧
      affPointX ((-k).val • G) = affPointX (k.val • G) ∧
      affPointY ((-k).val • G) = -affPointY (k.val • G)) ∧
    (∀ f : ZMod p → ℂ,
      (∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0, f (affPointX (k.val • G))) =
        ∑ x : ZMod p, (1 + (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℂ)) * f x) := by
  have : NeZero n := ⟨hn.out.ne_zero⟩
  obtain ⟨e, he_val, _⟩ := shortWeierstrass_cofactor_one_addEquiv hp5 a b hΔ G hG_ne hnG hle hsq
  have h2p : (2 : ZMod p) ≠ 0 := by
    intro h0; have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h0); omega
  have h2n : (2 : ZMod n) ≠ 0 := by
    intro h0; have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 n).mp h0); omega
  have hneg_pt : ∀ (x y : ZMod p) (h : (shortWeierstrass a b).toAffine.Nonsingular x y),
      -(WeierstrassCurve.Affine.Point.some x y h) =
        WeierstrassCurve.Affine.Point.some x (-y) (by
          rw [← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ,
            shortWeierstrass_equation_iff] at h ⊢
          linear_combination h) := by
    intro x y h
    change WeierstrassCurve.Affine.Point.some x ((shortWeierstrass a b).toAffine.negY x y) _ = _
    congr 1
    simp [WeierstrassCurve.Affine.negY, shortWeierstrass]
  have hno2tors : ∀ P : (shortWeierstrass a b).toAffine.Point, P ≠ 0 → -P ≠ P := by
    intro P hP hnegP
    have h2P : (2 : ZMod n) * e.symm P = 0 := by
      have hsum : e.symm P + e.symm P = 0 := by
        apply e.injective
        rw [map_add, map_zero, e.apply_symm_apply]
        have : P + (-P) = 0 := add_neg_cancel P
        rwa [hnegP] at this
      rw [two_mul]; exact hsum
    have he0 : e.symm P = 0 := (mul_eq_zero.mp h2P).resolve_left h2n
    exact hP (by rw [← e.apply_symm_apply P, he0, map_zero])
  have hcubic_ne : ∀ x : ZMod p, x ^ 3 + a * x + b ≠ 0 := by
    intro x h0
    have heq : (shortWeierstrass a b).toAffine.Equation x 0 :=
      (shortWeierstrass_equation_iff a b x 0).mpr (by linear_combination -h0)
    have hns := (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp heq
    let P : (shortWeierstrass a b).toAffine.Point := .some x 0 hns
    have hne : P ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero hns
    have hneg : -P = P := by
      rw [hneg_pt]; simp [P]
    exact hno2tors P hne hneg
  have hqpm : ∀ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℝ) = 1 ∨
      (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℝ) = -1 := by
    intro x
    have hne := hcubic_ne x
    rw [quadraticChar_apply]
    unfold quadraticCharFun
    rw [ite_eq_right hne]
    by_cases hsq' : IsSquare (x ^ 3 + a * x + b)
    · left; rw [ite_eq_left hsq']; norm_num
    · right; rw [ite_eq_right hsq']; norm_num
  have hcoords : ∀ k : ZMod n, k ≠ 0 →
      affPointY (k.val • G) ≠ 0 ∧
      affPointX ((-k).val • G) = affPointX (k.val • G) ∧
      affPointY ((-k).val • G) = -affPointY (k.val • G) := by
    intro k hk
    have hPk : e k ≠ 0 := fun h0 => hk (e.injective (h0.trans (map_zero e).symm))
    rw [he_val k] at hPk
    rcases hP : (k.val • G) with _ | ⟨x, y, hns⟩
    · exact absurd hP hPk
    · have hneg_eq : (-k).val • G = -(k.val • G) := by
        rw [← he_val (-k), ← he_val k, map_neg]
      rw [hneg_eq, hP, hneg_pt x y hns]
      refine ⟨?_, rfl, rfl⟩
      intro hy0
      subst hy0
      have hneg_self : -(WeierstrassCurve.Affine.Point.some x 0 hns) =
          WeierstrassCurve.Affine.Point.some x 0 hns := by
        rw [hneg_pt]; simp
      exact hno2tors _ (WeierstrassCurve.Affine.Point.some_ne_zero hns) hneg_self
  have hsum_x : ∀ f : ZMod p → ℂ,
      (∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0, f (affPointX (k.val • G))) =
        ∑ x : ZMod p, (1 + (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℂ)) * f x := by
    intro f
    have hbij1 : (∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0, f (affPointX (k.val • G))) =
        ∑ P ∈ (Finset.univ : Finset (shortWeierstrass a b).toAffine.Point).erase 0, f (affPointX P) := by
      refine Finset.sum_bij (fun k _ => e k) ?_ ?_ ?_ ?_
      · intro k hk
        exact Finset.mem_erase.mpr ⟨fun h0 => (Finset.mem_erase.mp hk).1
          (e.injective (h0.trans (map_zero e).symm)), Finset.mem_univ _⟩
      · intro k₁ _ k₂ _ h; exact e.injective h
      · intro P hP
        refine ⟨e.symm P, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, e.apply_symm_apply P⟩
        intro h0; exact (Finset.mem_erase.mp hP).1 (by rw [← e.apply_symm_apply P, h0, map_zero])
      · intro k _; rw [he_val k]
    rw [hbij1]
    have hns_iff : ∀ x y : ZMod p,
        (shortWeierstrass a b).toAffine.Nonsingular x y ↔ y ^ 2 = x ^ 3 + a * x + b := by
      intro x y
      rw [← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ,
        shortWeierstrass_equation_iff]
    have hbij2 : (∑ P ∈ (Finset.univ : Finset (shortWeierstrass a b).toAffine.Point).erase 0, f (affPointX P)) =
        ∑ xy ∈ (Finset.univ : Finset (ZMod p × ZMod p)).filter
          (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b), f xy.1 := by
      refine Finset.sum_bij (fun P _ => (affPointX P, affPointY P)) ?_ ?_ ?_ ?_
      · intro P hP
        rcases P with _ | ⟨x, y, hns⟩
        · exact absurd rfl (Finset.mem_erase.mp hP).1
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, affPointX, affPointY]
          exact (hns_iff x y).mp hns
      · intro P₁ hP₁ P₂ hP₂ heq
        rcases P₁ with _ | ⟨x₁, y₁, hns₁⟩
        · exact absurd rfl (Finset.mem_erase.mp hP₁).1
        · rcases P₂ with _ | ⟨x₂, y₂, hns₂⟩
          · exact absurd rfl (Finset.mem_erase.mp hP₂).1
          · simp only [affPointX, affPointY, Prod.mk.injEq] at heq
            rcases heq with ⟨rfl, rfl⟩; rfl
      · intro ⟨x, y⟩ hxy
        have hns : (shortWeierstrass a b).toAffine.Nonsingular x y :=
          (hns_iff x y).mpr (Finset.mem_filter.mp hxy).2
        exact ⟨.some x y hns, Finset.mem_erase.mpr ⟨WeierstrassCurve.Affine.Point.some_ne_zero hns,
          Finset.mem_univ _⟩, rfl⟩
      · intro P _; rfl
    rw [hbij2]
    have hfib : (∑ xy ∈ (Finset.univ : Finset (ZMod p × ZMod p)).filter
          (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b), f xy.1) =
        ∑ x : ZMod p, ((Finset.univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 + a * x + b)).card : ℂ) * f x := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hcongr : ∑ xy ∈ ((Finset.univ : Finset (ZMod p × ZMod p)).filter
            (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b)).filter (fun xy => xy.1 = x), f xy.1 =
          ∑ _xy ∈ ((Finset.univ : Finset (ZMod p × ZMod p)).filter
            (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b)).filter (fun xy => xy.1 = x), f x :=
        Finset.sum_congr rfl fun xy hxy => by rw [(Finset.mem_filter.mp hxy).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hcard_eq : (((Finset.univ : Finset (ZMod p × ZMod p)).filter
            (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b)).filter (fun xy => xy.1 = x)).card =
          (Finset.univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 + a * x + b)).card := by
        refine Finset.card_bij (fun xy _ => xy.2) ?_ ?_ ?_
        · intro xy hxy
          have h1 := Finset.mem_filter.mp hxy
          have h2 := (Finset.mem_filter.mp h1.1).2
          rw [h1.2] at h2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
        · intro xy₁ h₁ xy₂ h₂ hy
          ext
          · exact (Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm
          · exact hy
        · intro y hy
          exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp hy).2⟩, rfl⟩, rfl⟩
      rw [hcard_eq]
    rw [hfib]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    have hsq_card : ((Finset.univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 + a * x + b)).card : ℤ) =
        1 + (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℤ) := by
      have hne := hcubic_ne x
      by_cases hsq : IsSquare (x ^ 3 + a * x + b)
      · rcases hsq with ⟨r, hr⟩
        have hr0 : r ≠ 0 := by intro h0; subst h0; simp at hr; exact hne hr
        have hpair : Finset.univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 + a * x + b) = {r, -r} := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
          rw [hr, ← sq, sq_eq_sq_iff_eq_or_eq_neg]
        have hrne : r ≠ -r := by
          intro h
          have : (2 : ZMod p) * r = 0 := by linear_combination h
          exact hr0 ((mul_eq_zero.mp this).resolve_left h2p)
        rw [hpair, Finset.card_pair hrne, quadraticChar_apply]
        unfold quadraticCharFun
        rw [ite_eq_right hne, ite_eq_left ⟨r, hr⟩]; norm_num
      · have hemp : Finset.univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 + a * x + b) = ∅ := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro hy; exact hsq ⟨y, by rw [← sq, hy]⟩
        rw [hemp, Finset.card_empty, quadraticChar_apply]
        unfold quadraticCharFun
        rw [ite_eq_right hne, ite_eq_right hsq]
        norm_num
    exact_mod_cast hsq_card
  exact ⟨hcubic_ne, hqpm, hcoords, hsum_x⟩

/-! ### 4.3 Universal Fourier Bridge Lemmas (Prime-to-Cube Transfer) -/

lemma norm_walshRieszSum_neg {m : ℕ} (a : Fin m → Bool) (θ : ℝ) :
    ‖walshRieszSum a (-θ)‖ = ‖walshRieszSum a θ‖ := by
  have hconj : walshRieszSum a (-θ) = starRingEnd ℂ (walshRieszSum a θ) := by
    unfold walshRieszSum
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, Complex.conj_ofReal, eCircle_conj, mul_neg]
  rw [hconj, Complex.norm_conj]

/-- Exact finite-Fourier expansion of a cube-restricted Walsh sum on `ZMod q` (`2^m ≤ q`):
`∑_{x : Fin m → Bool} f(bitDecode x) (-1)^{⟨a, x⟩} = (1/q) ∑_{ξ : Fin q} (∑_{u : ZMod q} f(u) ψ_q(ξ u)) F_a(-ξ/q)`. -/
lemma sum_cube_mul_z2SignR_eq_fourier {m q : ℕ} [NeZero q] (h2m : 2 ^ m ≤ q)
    (f : ZMod q → ℂ) (a : Fin m → Bool) :
    (∑ x : Fin m → Bool, f (bitDecode x : ZMod q) * (z2SignR (bitInner a x) : ℂ)) =
      ((q : ℝ) : ℂ)⁻¹ * ∑ ξ : Fin q,
        (∑ u : ZMod q, f u * (ZMod.stdAddChar ((ξ.val : ZMod q) * u) : ℂ)) *
          walshRieszSum a (-((ξ.val : ℝ) / (q : ℝ))) := by
  have hqpos : 0 < q := NeZero.pos q
  have hqne : ((q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hqpos.ne'
  have horth : ∀ x : Fin m → Bool, ∀ u : ZMod q,
      ∑ ξ : Fin q, (ZMod.stdAddChar ((ξ.val : ZMod q) * u) : ℂ) *
          eCircle (-((bitDecode x : ℝ) * ((ξ.val : ℝ) / (q : ℝ)))) =
        if u = (bitDecode x : ZMod q) then (q : ℂ) else 0 := by
    intro x u
    have hterm : ∀ ξ : Fin q,
        (ZMod.stdAddChar ((ξ.val : ZMod q) * u) : ℂ) *
          eCircle (-((bitDecode x : ℝ) * ((ξ.val : ℝ) / (q : ℝ)))) =
        eCircle ((((u.val : ℤ) - (bitDecode x : ℤ) : ℤ) : ℝ) * (ξ.val : ℝ) / (q : ℝ)) := by
      intro ξ
      have h1 : (ZMod.stdAddChar ((ξ.val : ZMod q) * u) : ℂ) =
          eCircle (((ξ.val : ℝ) * (u.val : ℝ)) / (q : ℝ)) := by
        have hmul : (ξ.val : ZMod q) * u = (((ξ.val * u.val : ℕ) : ℤ) : ZMod q) := by
          rw [Int.cast_natCast, Nat.cast_mul, ZMod.natCast_zmod_val]
        rw [hmul, ← eCircle_div_eq_stdAddChar]
        congr 1; push_cast; ring
      rw [h1, ← eCircle_add]
      congr 1; push_cast; ring
    simp_rw [hterm]
    rw [sum_eCircle_fin_eq q hqpos ((u.val : ℤ) - (bitDecode x : ℤ))]
    have hiff : ((q : ℤ) ∣ ((u.val : ℤ) - (bitDecode x : ℤ))) ↔ u = (bitDecode x : ZMod q) := by
      have hxlt : bitDecode x < q := lt_of_lt_of_le (bitDecode_lt_two_pow x) h2m
      have hult : u.val < q := u.val_lt
      constructor
      · rintro ⟨r, hr⟩
        have hr0 : r = 0 := by
          by_contra hrne
          rcases lt_or_gt_of_ne hrne with hlt | hgt <;> nlinarith
        subst hr0
        have hval : u.val = bitDecode x := by omega
        rw [← ZMod.natCast_zmod_val u, hval]
      · intro hu
        have hval : u.val = bitDecode x := by rw [hu, ZMod.val_natCast_of_lt hxlt]
        rw [hval, sub_self]; exact dvd_zero _
    by_cases h : u = (bitDecode x : ZMod q)
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun hd => h (hiff.mp hd)), ite_eq_right h]
  have hRHS :
      (∑ ξ : Fin q,
        (∑ u : ZMod q, f u * (ZMod.stdAddChar ((ξ.val : ZMod q) * u) : ℂ)) *
          walshRieszSum a (-((ξ.val : ℝ) / (q : ℝ)))) =
      ∑ x : Fin m → Bool, (z2SignR (bitInner a x) : ℂ) *
        ∑ u : ZMod q, f u *
          ∑ ξ : Fin q, (ZMod.stdAddChar ((ξ.val : ZMod q) * u) : ℂ) *
            eCircle (-((bitDecode x : ℝ) * ((ξ.val : ℝ) / (q : ℝ)))) := by
    unfold walshRieszSum
    have h1' : ∀ ξ : Fin q,
        (∑ u : ZMod q, f u * (ZMod.stdAddChar ((ξ.val : ZMod q) * u) : ℂ)) *
          (∑ x : Fin m → Bool, (z2SignR (bitInner a x) : ℂ) *
            eCircle ((bitDecode x : ℝ) * -((ξ.val : ℝ) / (q : ℝ)))) =
        ∑ x : Fin m → Bool, ∑ u : ZMod q,
          (z2SignR (bitInner a x) : ℂ) * (f u *
            ((ZMod.stdAddChar ((ξ.val : ZMod q) * u) : ℂ) *
              eCircle (-((bitDecode x : ℝ) * ((ξ.val : ℝ) / (q : ℝ)))))) := by
      intro ξ
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [mul_neg]; ring
    simp_rw [h1']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [hRHS]
  simp_rw [horth]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hsum_u : (∑ u : ZMod q, f u * if u = (bitDecode x : ZMod q) then (q : ℂ) else 0) =
      f (bitDecode x : ZMod q) * (q : ℂ) := by
    rw [Finset.sum_eq_single (bitDecode x : ZMod q)]
    · simp
    · intro u _ hne; simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [hsum_u]
  rw [show ((q : ℝ) : ℂ)⁻¹ * ((z2SignR (bitInner a x) : ℂ) * (f (bitDecode x : ZMod q) * (q : ℂ))) =
      (((q : ℝ) : ℂ)⁻¹ * ((q : ℝ) : ℂ)) * (f (bitDecode x : ZMod q) * (z2SignR (bitInner a x) : ℂ)) by
    push_cast; ring, inv_mul_cancel₀ hqne, one_mul]

/-- Universal elliptic Walsh-twist bound on `x(kG) ∈ [0, 2^m)` from `Track21` `E1`!
For EVERY cofactor-1 prime-order curve, EVERY `α : ZMod n`, EVERY `η : ZMod p`, EVERY mask `u`:
- If `η ≠ 0`: norm `≤ 4 √p * L1p`.
- If `η = 0` and `α ≠ 0`: norm `≤ 3 √p * L1p + 2^m / p`. -/
lemma cofactor_one_elliptic_walsh_x_twist_le
    {p n m : ℕ} [hp : Fact p.Prime] [hn : Fact n.Prime] (hp5 : 5 ≤ p)
    (a b : ZMod p) (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (G : (shortWeierstrass a b).toAffine.Point) (hG_ne : G ≠ 0) (hnG : n • G = 0)
    (hle : p + 1 ≤ 2 * n) (hsq : 4 * p < (2 * n - (p + 1)) ^ 2)
    (h2m : 2 ^ m < p) {L1p : ℝ} (hL1p : ∀ u : Fin m → Bool,
      (p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖walshRieszSum u ((ξ.val : ℝ) / (p : ℝ))‖ ≤ L1p)
    (α : ZMod n) (η : ZMod p) (hαη : α ≠ 0 ∨ η ≠ 0) (u : Fin m → Bool) :
    ‖∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
        (if hlt : (affPointX (k.val • G)).val < 2 ^ m then
          (z2SignR (bitInner u ((Equiv.ofBijective _ (@bitDecode_bijective_fin m)).symm
            ⟨(affPointX (k.val • G)).val, hlt⟩)) : ℂ) else 0) *
        (ZMod.stdAddChar (α * k) : ℂ) * (ZMod.stdAddChar (η * affPointY (k.val • G)) : ℂ)‖ ≤
      if η ≠ 0 then 4 * Real.sqrt (p : ℝ) * L1p
      else 3 * Real.sqrt (p : ℝ) * L1p + ((2 ^ m : ℕ) : ℝ) / (p : ℝ) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : NeZero n := ⟨hn.out.ne_zero⟩
  let eBit := Equiv.ofBijective _ (@bitDecode_bijective_fin m)
  let f : ZMod p → ℂ := fun x =>
    ∑ k ∈ ((Finset.univ : Finset (ZMod n)).erase 0).filter (fun k => affPointX (k.val • G) = x),
      (ZMod.stdAddChar (α * k) : ℂ) * (ZMod.stdAddChar (η * affPointY (k.val • G)) : ℂ)
  have hsum_eq :
      (∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
        (if hlt : (affPointX (k.val • G)).val < 2 ^ m then
          (z2SignR (bitInner u (eBit.symm ⟨(affPointX (k.val • G)).val, hlt⟩)) : ℂ) else 0) *
        (ZMod.stdAddChar (α * k) : ℂ) * (ZMod.stdAddChar (η * affPointY (k.val • G)) : ℂ)) =
      ∑ x : Fin m → Bool, f (bitDecode x : ZMod p) * (z2SignR (bitInner u x) : ℂ) := by
    have hfib :
        (∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
          (if hlt : (affPointX (k.val • G)).val < 2 ^ m then
            (z2SignR (bitInner u (eBit.symm ⟨(affPointX (k.val • G)).val, hlt⟩)) : ℂ) else 0) *
          (ZMod.stdAddChar (α * k) : ℂ) * (ZMod.stdAddChar (η * affPointY (k.val • G)) : ℂ)) =
        ∑ x : ZMod p,
          (if hlt : x.val < 2 ^ m then (z2SignR (bitInner u (eBit.symm ⟨x.val, hlt⟩)) : ℂ) else 0) *
            f x := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun k : ZMod n => affPointX (k.val • G))
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [f]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hx : affPointX (k.val • G) = x := (Finset.mem_filter.mp hk).2
      rw [hx, mul_assoc]
    rw [hfib]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (fun x : Fin m → Bool => (bitDecode x : ZMod p))))]
    · rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun x _ => ?_
        have hlt : (bitDecode x : ZMod p).val < 2 ^ m := by
          rw [ZMod.val_natCast_of_lt (lt_trans (bitDecode_lt_two_pow x) h2m)]
          exact bitDecode_lt_two_pow x
        rw [dite_eq_left hlt]
        have hsymm : eBit.symm ⟨(bitDecode x : ZMod p).val, hlt⟩ = x := by
          apply eBit.injective
          rw [eBit.apply_symm_apply]
          ext
          change (bitDecode x : ZMod p).val = bitDecode x
          exact ZMod.val_natCast_of_lt (lt_trans (bitDecode_lt_two_pow x) h2m)
        rw [hsymm, mul_comm]
      · intro x₁ _ x₂ _ heq
        dsimp only at heq
        have h1 := ZMod.val_natCast_of_lt (lt_trans (bitDecode_lt_two_pow x₁) h2m)
        have h2 := ZMod.val_natCast_of_lt (lt_trans (bitDecode_lt_two_pow x₂) h2m)
        exact bitDecode_injective (by rw [← h1, ← h2, heq])
    · intro x _ hnot
      have hge : ¬ x.val < 2 ^ m := by
        intro hlt
        apply hnot
        rw [Finset.mem_image]
        refine ⟨eBit.symm ⟨x.val, hlt⟩, Finset.mem_univ _, ?_⟩
        have hv : bitDecode (eBit.symm ⟨x.val, hlt⟩) = x.val :=
          congrArg Fin.val (eBit.apply_symm_apply ⟨x.val, hlt⟩)
        rw [hv, ZMod.natCast_zmod_val]
      rw [dite_eq_right hge, zero_mul]
  rw [hsum_eq, sum_cube_mul_z2SignR_eq_fourier h2m.le f u]
  -- Evaluate the inner Fourier sum `∑_{x : ZMod p} f(x) ψ_p(ξ x)` as a Track21 `E1` sum!
  have hfour : ∀ ξ : Fin p,
      (∑ x : ZMod p, f x * (ZMod.stdAddChar ((ξ.val : ZMod p) * x) : ℂ)) =
      ∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
        Complex.exp (2 * Real.pi * Complex.I * ((α * k).val : ℂ) / (n : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I *
          (((ξ.val : ZMod p) * affPointX (k.val • G) + η * affPointY (k.val • G)).val : ℂ) / (p : ℂ)) := by
    intro ξ
    have h1 : (∑ x : ZMod p, f x * (ZMod.stdAddChar ((ξ.val : ZMod p) * x) : ℂ)) =
        ∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
          (ZMod.stdAddChar (α * k) : ℂ) *
          (ZMod.stdAddChar ((ξ.val : ZMod p) * affPointX (k.val • G) + η * affPointY (k.val • G)) : ℂ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun k : ZMod n => affPointX (k.val • G))
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [f]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hx : affPointX (k.val • G) = x := (Finset.mem_filter.mp hk).2
      rw [hx, AddChar.map_add_eq_mul]; ring
    rw [h1]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eCircle_stdAddChar, eCircle_stdAddChar]; unfold eCircle; congr 1 <;> congr 1 <;> push_cast <;> ring
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg p)]
  by_cases hη : η ≠ 0
  · rw [ite_eq_left hη]
    have htri : ‖∑ ξ : Fin p, (∑ x : ZMod p, f x * (ZMod.stdAddChar ((ξ.val : ZMod p) * x) : ℂ)) *
        walshRieszSum u (-((ξ.val : ℝ) / (p : ℝ)))‖ ≤
        ∑ ξ : Fin p, (4 * Real.sqrt (p : ℝ)) * ‖walshRieszSum u ((ξ.val : ℝ) / (p : ℝ))‖ := by
      calc _ ≤ ∑ ξ : Fin p, ‖(∑ x : ZMod p, f x * (ZMod.stdAddChar ((ξ.val : ZMod p) * x) : ℂ)) *
              walshRieszSum u (-((ξ.val : ℝ) / (p : ℝ)))‖ := norm_sum_le _ _
        _ = ∑ ξ : Fin p, ‖∑ x : ZMod p, f x * (ZMod.stdAddChar ((ξ.val : ZMod p) * x) : ℂ)‖ *
              ‖walshRieszSum u ((ξ.val : ℝ) / (p : ℝ))‖ :=
            Finset.sum_congr rfl fun ξ _ => by rw [norm_mul, norm_walshRieszSum_neg]
        _ ≤ ∑ ξ : Fin p, (4 * Real.sqrt (p : ℝ)) * ‖walshRieszSum u ((ξ.val : ℝ) / (p : ℝ))‖ := by
            refine Finset.sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            rw [hfour ξ]
            have hw := cofactor_one_full_E1_sharp_weil hp5 a b hΔ G hG_ne hnG hle hsq α (ξ.val : ZMod p) η (Or.inr hη)
            rwa [ite_eq_left hη] at hw
    calc (p : ℝ)⁻¹ * ‖_‖
        ≤ (p : ℝ)⁻¹ * ∑ ξ : Fin p, (4 * Real.sqrt (p : ℝ)) * ‖walshRieszSum u ((ξ.val : ℝ) / (p : ℝ))‖ :=
          mul_le_mul_of_nonneg_left htri (by positivity)
      _ = (4 * Real.sqrt (p : ℝ)) * ((p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖walshRieszSum u ((ξ.val : ℝ) / (p : ℝ))‖) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ 4 * Real.sqrt (p : ℝ) * L1p := mul_le_mul_of_nonneg_left (hL1p u) (by positivity)
  · rw [ite_eq_right hη]
    push Not at hη; subst hη
    have hα : α ≠ 0 := hαη.resolve_right (not_not.mpr rfl)
    have htri : ‖∑ ξ : Fin p, (∑ x : ZMod p, f x * (ZMod.stdAddChar ((ξ.val : ZMod p) * x) : ℂ)) *
        walshRieszSum u (-((ξ.val : ℝ) / (p : ℝ)))‖ ≤
        ∑ ξ : Fin p, ((3 * Real.sqrt (p : ℝ)) * ‖walshRieszSum u ((ξ.val : ℝ) / (p : ℝ))‖) +
          ((2 ^ m : ℕ) : ℝ) := by
      have h0 : ‖(∑ x : ZMod p, f x * (ZMod.stdAddChar (((⟨0, hp.out.pos⟩ : Fin p).val : ZMod p) * x) : ℂ)) *
          walshRieszSum u (-((((⟨0, hp.out.pos⟩ : Fin p).val : ℝ) / (p : ℝ))))‖ ≤ ((2 ^ m : ℕ) : ℝ) := by
        rw [norm_mul, hfour ⟨0, hp.out.pos⟩]
        simp only [Nat.cast_zero, zero_mul, add_zero, ZMod.val_zero, zero_div, mul_zero,
          Complex.exp_zero, mul_one, neg_zero]
        rw [cofactor_one_zero_additive_nontriv_eq_neg_one hp5 a b hΔ G hG_ne hnG hle hsq hα,
          norm_neg, norm_one, one_mul]
        unfold walshRieszSum
        calc ‖∑ x : Fin m → Bool, (z2SignR (bitInner u x) : ℂ) * eCircle ((bitDecode x : ℝ) * 0)‖
            ≤ ∑ x : Fin m → Bool, ‖(z2SignR (bitInner u x) : ℂ) * eCircle ((bitDecode x : ℝ) * 0)‖ :=
              norm_sum_le _ _
          _ = ((2 ^ m : ℕ) : ℝ) := by
              simp [Complex.norm_real, Real.norm_eq_abs, abs_z2SignR, norm_eCircle,
                Fintype.card_pi]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hp.out.pos⟩ : Fin p))]
      have hrest : ‖∑ ξ ∈ Finset.univ.erase (⟨0, hp.out.pos⟩ : Fin p),
            (∑ x : ZMod p, f x * (ZMod.stdAddChar ((ξ.val : ZMod p) * x) : ℂ)) *
              walshRieszSum u (-((ξ.val : ℝ) / (p : ℝ)))‖ ≤
          ∑ ξ : Fin p, (3 * Real.sqrt (p : ℝ)) * ‖walshRieszSum u ((ξ.val : ℝ) / (p : ℝ))‖ := by
        calc _ ≤ ∑ ξ ∈ Finset.univ.erase (⟨0, hp.out.pos⟩ : Fin p),
                ‖∑ x : ZMod p, f x * (ZMod.stdAddChar ((ξ.val : ZMod p) * x) : ℂ)‖ *
                  ‖walshRieszSum u ((ξ.val : ℝ) / (p : ℝ))‖ := by
              calc _ ≤ ∑ ξ ∈ Finset.univ.erase _, ‖_ * _‖ := norm_sum_le _ _
                _ = _ := Finset.sum_congr rfl fun ξ _ => by rw [norm_mul, norm_walshRieszSum_neg]
          _ ≤ ∑ ξ ∈ Finset.univ.erase (⟨0, hp.out.pos⟩ : Fin p),
                (3 * Real.sqrt (p : ℝ)) * ‖walshRieszSum u ((ξ.val : ℝ) / (p : ℝ))‖ := by
              refine Finset.sum_le_sum fun ξ hξ => mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
              have hξne : (ξ.val : ZMod p) ≠ 0 := by
                intro h0'
                have hdvd : p ∣ ξ.val := (ZMod.natCast_eq_zero_iff ξ.val p).mp h0'
                have hv0 : ξ.val = 0 := by
                  rcases Nat.eq_zero_or_pos ξ.val with hv | hpos
                  · exact hv
                  · have := Nat.le_of_dvd hpos hdvd; have := ξ.isLt; omega
                exact (Finset.mem_erase.mp hξ).1 (Fin.ext hv0)
              rw [hfour ξ]
              have hw := cofactor_one_full_E1_sharp_weil hp5 a b hΔ G hG_ne hnG hle hsq α (ξ.val : ZMod p) 0 (Or.inl hξne)
              rwa [ite_eq_right (not_not.mpr rfl)] at hw
          _ ≤ ∑ ξ : Fin p, (3 * Real.sqrt (p : ℝ)) * ‖walshRieszSum u ((ξ.val : ℝ) / (p : ℝ))‖ :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => by positivity)
      calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
        _ ≤ ((2 ^ m : ℕ) : ℝ) + ∑ ξ : Fin p, (3 * Real.sqrt (p : ℝ)) * ‖walshRieszSum u ((ξ.val : ℝ) / (p : ℝ))‖ :=
            add_le_add h0 hrest
        _ = _ := add_comm _ _
    calc (p : ℝ)⁻¹ * ‖_‖
        ≤ (p : ℝ)⁻¹ * (∑ ξ : Fin p, (3 * Real.sqrt (p : ℝ)) * ‖walshRieszSum u ((ξ.val : ℝ) / (p : ℝ))‖ +
            ((2 ^ m : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left htri (by positivity)
      _ = (3 * Real.sqrt (p : ℝ)) * ((p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖walshRieszSum u ((ξ.val : ℝ) / (p : ℝ))‖) +
            ((2 ^ m : ℕ) : ℝ) / (p : ℝ) := by rw [mul_add, ← Finset.mul_sum]; ring
      _ ≤ 3 * Real.sqrt (p : ℝ) * L1p + ((2 ^ m : ℕ) : ℝ) / (p : ℝ) := by
          gcongr; exact hL1p u

/-- Dual elliptic Walsh-twist bound on scalar inputs `k ∈ {0, 1}^m \ {0}` (`2^m < n`, `ξ ≠ 0`):
`‖∑_{k ≠ 0} (-1)^{⟨u, k⟩} ψ_p(ξ x(kG))‖ ≤ 3 √p * L1n` (with ZERO `k = 0` error!). -/
lemma cofactor_one_elliptic_walsh_k_twist_le
    {p n m : ℕ} [hp : Fact p.Prime] [hn : Fact n.Prime] (hp5 : 5 ≤ p)
    (a b : ZMod p) (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (G : (shortWeierstrass a b).toAffine.Point) (hG_ne : G ≠ 0) (hnG : n • G = 0)
    (hle : p + 1 ≤ 2 * n) (hsq : 4 * p < (2 * n - (p + 1)) ^ 2)
    (h2m : 2 ^ m < n) {L1n : ℝ} (hL1n : ∀ u : Fin m → Bool,
      (n : ℝ)⁻¹ * ∑ α : Fin n, ‖walshRieszSum u ((α.val : ℝ) / (n : ℝ))‖ ≤ L1n)
    {ξ : ZMod p} (hξ : ξ ≠ 0) (u : Fin m → Bool) :
    ‖∑ k ∈ (Finset.univ : Finset (Fin m → Bool)).erase (fun _ => false),
        (z2SignR (bitInner u k) : ℂ) * (ZMod.stdAddChar (ξ * affPointX (bitDecode k • G)) : ℂ)‖ ≤
      3 * Real.sqrt (p : ℝ) * L1n := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : NeZero n := ⟨hn.out.ne_zero⟩
  let f : ZMod n → ℂ := fun k =>
    if k = 0 then 0 else (ZMod.stdAddChar (ξ * affPointX (k.val • G)) : ℂ)
  have hsum_eq :
      (∑ k ∈ (Finset.univ : Finset (Fin m → Bool)).erase (fun _ => false),
        (z2SignR (bitInner u k) : ℂ) * (ZMod.stdAddChar (ξ * affPointX (bitDecode k • G)) : ℂ)) =
      ∑ k : Fin m → Bool, f (bitDecode k : ZMod n) * (z2SignR (bitInner u k) : ℂ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (fun _ : Fin m => false))]
    have h0 : bitDecode (fun _ : Fin m => false) = 0 := by simp [bitDecode]
    rw [h0, Nat.cast_zero]
    simp only [f, ↓reduceIte, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_ne : k ≠ fun _ => false := (Finset.mem_erase.mp hk).1
    have hbd_ne : bitDecode k ≠ 0 := fun h0' => hk_ne (bitDecode_injective (h0'.trans h0.symm))
    have hlt : bitDecode k < n := lt_trans (bitDecode_lt_two_pow k) h2m
    have hcast_ne : (bitDecode k : ZMod n) ≠ 0 := by
      intro h0'
      have hdvd := (ZMod.natCast_eq_zero_iff (bitDecode k) n).mp h0'
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hbd_ne) hdvd; omega
    rw [ite_eq_right hcast_ne, ZMod.val_natCast_of_lt hlt, mul_comm]
  rw [hsum_eq, sum_cube_mul_z2SignR_eq_fourier h2m.le f u]
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)]
  have hfour : ∀ α : Fin n,
      ‖∑ k : ZMod n, f k * (ZMod.stdAddChar ((α.val : ZMod n) * k) : ℂ)‖ ≤ 3 * Real.sqrt (p : ℝ) := by
    intro α
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod n))]
    simp only [f, ↓reduceIte, zero_mul, zero_add]
    have hrew : (∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
        (if k = 0 then (0 : ℂ) else (ZMod.stdAddChar (ξ * affPointX (k.val • G)) : ℂ)) *
          (ZMod.stdAddChar ((α.val : ZMod n) * k) : ℂ)) =
        ∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
          Complex.exp (2 * Real.pi * Complex.I * (((α.val : ZMod n) * k).val : ℂ) / (n : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I *
            ((ξ * affPointX (k.val • G) + (0 : ZMod p) * affPointY (k.val • G)).val : ℂ) / (p : ℂ)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [ite_eq_right (Finset.mem_erase.mp hk).1, zero_mul, add_zero, mul_comm,
        eCircle_stdAddChar, eCircle_stdAddChar]
      unfold eCircle; congr 1 <;> congr 1 <;> push_cast <;> ring
    rw [hrew]
    have hw := cofactor_one_full_E1_sharp_weil hp5 a b hΔ G hG_ne hnG hle hsq (α.val : ZMod n) ξ 0 (Or.inl hξ)
    rwa [ite_eq_right (not_not.mpr rfl)] at hw
  calc (n : ℝ)⁻¹ * ‖∑ α : Fin n, _‖
      ≤ (n : ℝ)⁻¹ * ∑ α : Fin n, ‖(∑ k : ZMod n, f k * (ZMod.stdAddChar ((α.val : ZMod n) * k) : ℂ)) *
          walshRieszSum u (-((α.val : ℝ) / (n : ℝ)))‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (n : ℝ)⁻¹ * ∑ α : Fin n, (3 * Real.sqrt (p : ℝ)) * ‖walshRieszSum u ((α.val : ℝ) / (n : ℝ))‖ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ => ?_) (by positivity)
        rw [norm_mul, norm_walshRieszSum_neg]
        exact mul_le_mul_of_nonneg_right (hfour α) (norm_nonneg _)
    _ = (3 * Real.sqrt (p : ℝ)) * ((n : ℝ)⁻¹ * ∑ α : Fin n, ‖walshRieszSum u ((α.val : ℝ) / (n : ℝ))‖) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ 3 * Real.sqrt (p : ℝ) * L1n := mul_le_mul_of_nonneg_left (hL1n u) (by positivity)

/-! ### 4.4 Universal Generic Cofactor-1 Arbitrary-Depth `MC` & `MAJ ∘ XOR` Engine -/

/-- Universal curve-membership Walsh flatness:
`|∑_{x < 2^m} χ₂(x³ + ax + b) (-1)^{⟨u, x⟩}| ≤ 3 √p * L1p`. -/
theorem cofactor_one_validX_walsh_flat
    {p m : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) (a b : ZMod p)
    (h2m : 2 ^ m ≤ p) {L1p : ℝ} (hL1p : ∀ u : Fin m → Bool,
      (p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖walshRieszSum u ((ξ.val : ℝ) / (p : ℝ))‖ ≤ L1p)
    (u : Fin m → Bool) :
    |∑ x : Fin m → Bool,
      (quadraticChar (ZMod p) ((bitDecode x : ZMod p) ^ 3 + a * (bitDecode x : ZMod p) + b) : ℝ) *
        z2SignR (bitInner u x)| ≤
      3 * Real.sqrt (p : ℝ) * L1p := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let poly : Polynomial (ZMod p) := Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b
  have hpoly_deg : poly.natDegree = 3 := by
    have hrem : (Polynomial.C a * Polynomial.X + Polynomial.C b : Polynomial (ZMod p)).natDegree < 3 := by
      have h1 : (Polynomial.C a * Polynomial.X : Polynomial (ZMod p)).natDegree ≤ 1 := by
        calc (Polynomial.C a * Polynomial.X : Polynomial (ZMod p)).natDegree
            ≤ (Polynomial.C a).natDegree + Polynomial.X.natDegree := Polynomial.natDegree_mul_le
          _ = 1 := by simp
      have h2 : (Polynomial.C b : Polynomial (ZMod p)).natDegree ≤ 1 := by simp
      have h3 := Polynomial.natDegree_add_le (Polynomial.C a * Polynomial.X) (Polynomial.C b)
      omega
    have heq : poly = Polynomial.X ^ 3 + (Polynomial.C a * Polynomial.X + Polynomial.C b) := by
      dsimp [poly]; ring
    rw [heq, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simpa using hrem),
      Polynomial.natDegree_X_pow]
  have hpoly_mon : poly.Monic := by
    have hrem : (Polynomial.C a * Polynomial.X + Polynomial.C b : Polynomial (ZMod p)).natDegree < 3 := by
      have h1 : (Polynomial.C a * Polynomial.X : Polynomial (ZMod p)).natDegree ≤ 1 := by
        calc _ ≤ (Polynomial.C a).natDegree + Polynomial.X.natDegree := Polynomial.natDegree_mul_le
          _ = 1 := by simp
      have h2 : (Polynomial.C b : Polynomial (ZMod p)).natDegree ≤ 1 := by simp
      have h3 := Polynomial.natDegree_add_le (Polynomial.C a * Polynomial.X) (Polynomial.C b)
      omega
    have heq : poly = Polynomial.X ^ 3 + (Polynomial.C a * Polynomial.X + Polynomial.C b) := by
      dsimp [poly]; ring
    rw [heq, Polynomial.Monic,
      Polynomial.leadingCoeff_add_of_degree_lt' (Polynomial.degree_lt_degree (by simpa using hrem)),
      (Polynomial.monic_X_pow 3).leadingCoeff]
  have hpoly_nsq : ¬ IsSquare poly := by
    rintro ⟨h, hh⟩
    have hne : h ≠ 0 := fun h0 => by rw [h0, mul_zero] at hh; exact hpoly_mon.ne_zero hh
    have hd := congrArg Polynomial.natDegree hh
    rw [hpoly_deg, Polynomial.natDegree_mul hne hne] at hd; omega
  let f : ZMod p → ℂ := fun x => (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℂ)
  have hnorm_eq : |∑ x : Fin m → Bool,
      (quadraticChar (ZMod p) ((bitDecode x : ZMod p) ^ 3 + a * (bitDecode x : ZMod p) + b) : ℝ) *
        z2SignR (bitInner u x)| =
      ‖∑ x : Fin m → Bool, f (bitDecode x : ZMod p) * (z2SignR (bitInner u x) : ℂ)‖ := by
    rw [show (∑ x : Fin m → Bool, f (bitDecode x : ZMod p) * (z2SignR (bitInner u x) : ℂ)) =
        (((∑ x : Fin m → Bool,
          (quadraticChar (ZMod p) ((bitDecode x : ZMod p) ^ 3 + a * (bitDecode x : ZMod p) + b) : ℝ) *
            z2SignR (bitInner u x) : ℝ)) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq, sum_cube_mul_z2SignR_eq_fourier h2m f u, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg p)]
  have hweil : ∀ ξ : Fin p,
      ‖∑ x : ZMod p, f x * (ZMod.stdAddChar ((ξ.val : ZMod p) * x) : ℂ)‖ ≤ 3 * Real.sqrt (p : ℝ) := by
    intro ξ
    have hw := norm_sum_quadraticChar_eval_mul_stdAddChar_le (p := p) hp3 hpoly_mon hpoly_nsq (ξ.val : ZMod p)
    have heval : ∀ x : ZMod p, poly.eval x = x ^ 3 + a * x + b := fun x => by simp [poly]
    simp_rw [heval] at hw
    rw [hpoly_deg] at hw
    have hcoeff : ((if (ξ.val : ZMod p) = 0 then 3 - 1 else 3 : ℕ) : ℝ) ≤ 3 := by
      split_ifs <;> norm_num
    exact hw.trans (mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg _))
  calc (p : ℝ)⁻¹ * ‖∑ ξ : Fin p, _‖
      ≤ (p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖(∑ x : ZMod p, f x * (ZMod.stdAddChar ((ξ.val : ZMod p) * x) : ℂ)) *
          walshRieszSum u (-((ξ.val : ℝ) / (p : ℝ)))‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (p : ℝ)⁻¹ * ∑ ξ : Fin p, (3 * Real.sqrt (p : ℝ)) * ‖walshRieszSum u ((ξ.val : ℝ) / (p : ℝ))‖ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ => ?_) (by positivity)
        rw [norm_mul, norm_walshRieszSum_neg]
        exact mul_le_mul_of_nonneg_right (hweil ξ) (norm_nonneg _)
    _ = (3 * Real.sqrt (p : ℝ)) * ((p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖walshRieszSum u ((ξ.val : ℝ) / (p : ℝ))‖) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ 3 * Real.sqrt (p : ℝ) * L1p := mul_le_mul_of_nonneg_left (hL1p u) (by positivity)

/-- Binary decoding inverse: canonical `m`-bit representation of any natural `v < 2^m`. -/
noncomputable def decodeFinBits {m : ℕ} (v : ℕ) (hlt : v < 2 ^ m) : Fin m → Bool :=
  (Equiv.ofBijective _ (@bitDecode_bijective_fin m)).symm ⟨v, hlt⟩

lemma bitDecode_decodeFinBits {m : ℕ} (v : ℕ) (hlt : v < 2 ^ m) :
    bitDecode (decodeFinBits v hlt) = v :=
  congrArg Fin.val ((Equiv.ofBijective _ (@bitDecode_bijective_fin m)).apply_symm_apply ⟨v, hlt⟩)

lemma decodeFinBits_bitDecode {m : ℕ} (x : Fin m → Bool) :
    decodeFinBits (bitDecode x) (bitDecode_lt_two_pow x) = x :=
  (Equiv.ofBijective _ (@bitDecode_bijective_fin m)).symm_apply_apply x

/-- Total projection `ZMod n → (Fin m → Bool)` taking `x(kG) < 2^m` to its `m`-bit vector. -/
noncomputable def projPointX {p n m : ℕ} [Fact p.Prime] {a b : ZMod p}
    (G : (shortWeierstrass a b).toAffine.Point) (k : ZMod n) : Fin m → Bool :=
  if hlt : (affPointX (k.val • G)).val < 2 ^ m then
    decodeFinBits (affPointX (k.val • G)).val hlt
  else fun _ => false

lemma zmod_val_neg_of_ne_zero {q : ℕ} [NeZero q] {a : ZMod q} (ha : a ≠ 0) :
    (-a).val = q - a.val := by
  have ha0 : a.val ≠ 0 := fun h0 => ha ((ZMod.val_eq_zero a).mp h0)
  have hna0 : (-a).val ≠ 0 := fun h0 => neg_ne_zero.mpr ha ((ZMod.val_eq_zero (-a)).mp h0)
  have hsum : (a.val + (-a).val) % q = 0 := by
    rw [← ZMod.val_add, add_neg_cancel, ZMod.val_zero]
  have hdvd : q ∣ a.val + (-a).val := Nat.dvd_of_mod_eq_zero hsum
  rcases hdvd with ⟨k, hk⟩
  have hlt1 : a.val < q := a.val_lt
  have hlt2 : (-a).val < q := (-a).val_lt
  have hk1 : k = 1 := by
    rcases k with _ | _ | k'
    · omega
    · rfl
    · nlinarith
  rw [hk1, mul_one] at hk
  omega

lemma sum_z2SignR_bitInner_eq {m : ℕ} (u : Fin m → Bool) :
    ∑ x : Fin m → Bool, z2SignR (bitInner u x) =
      if u = (fun _ => false) then ((2 ^ m : ℕ) : ℝ) else 0 := by
  by_cases hu : u = fun _ => false
  · rw [ite_eq_left hu, hu]
    have h0 : ∀ x : Fin m → Bool, bitInner (fun _ => false) x = 0 := fun x => by
      simp [bitInner, boolToZ2]
    simp_rw [h0, z2SignR_zero]
    simp [Fintype.card_pi]
  · rw [ite_eq_right hu]
    have hex : ∃ i : Fin m, u i = true := by
      by_contra hall
      push Not at hall
      apply hu; funext i
      cases h : u i
      · rfl
      · exact absurd h (hall i)
    rcases hex with ⟨i₀, hi₀⟩
    let flip : (Fin m → Bool) ≃ (Fin m → Bool) :=
      { toFun := fun x => Function.update x i₀ (!x i₀)
        invFun := fun x => Function.update x i₀ (!x i₀)
        left_inv := fun x => by
          funext j; by_cases hj : j = i₀
          · subst hj; simp
          · simp [hj]
        right_inv := fun x => by
          funext j; by_cases hj : j = i₀
          · subst hj; simp
          · simp [hj] }
    have hneg : ∀ x : Fin m → Bool, z2SignR (bitInner u (flip x)) = -z2SignR (bitInner u x) := by
      intro x
      have hdiff : bitInner u (flip x) = bitInner u x + 1 := by
        unfold bitInner
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        have hrest : ∑ j ∈ Finset.univ.erase i₀, boolToZ2 (u j) * boolToZ2 (flip x j) =
            ∑ j ∈ Finset.univ.erase i₀, boolToZ2 (u j) * boolToZ2 (x j) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
          simp [flip, hne]
        rw [hrest, hi₀]
        simp only [flip, Equiv.coe_fn_mk, Function.update_self, boolToZ2, one_mul]
        set S := ∑ j ∈ Finset.univ.erase i₀, boolToZ2 (u j) * boolToZ2 (x j)
        cases hxi : x i₀
        · simp only [Bool.not_false]
          change (1 : ZMod 2) + S = (0 + S) + 1; ring
        · simp only [Bool.not_true]
          change (0 : ZMod 2) + S = (1 + S) + 1
          rw [zero_add, add_assoc, add_comm S 1, ← add_assoc, show (1 : ZMod 2) + 1 = 0 by decide, zero_add]
      rw [hdiff, z2SignR_add, z2SignR_one]; ring
    have hsum_neg : (∑ x : Fin m → Bool, z2SignR (bitInner u x)) =
        -(∑ x : Fin m → Bool, z2SignR (bitInner u x)) := by
      calc ∑ x : Fin m → Bool, z2SignR (bitInner u x)
          = ∑ x : Fin m → Bool, z2SignR (bitInner u (flip x)) :=
            (Fintype.sum_equiv flip _ _ (fun _ => rfl)).symm
        _ = ∑ x : Fin m → Bool, -z2SignR (bitInner u x) :=
            Finset.sum_congr rfl fun x _ => hneg x
        _ = -(∑ x : Fin m → Bool, z2SignR (bitInner u x)) := by rw [Finset.sum_neg_distrib]
    linarith

lemma sum_linearSubspace_indicator_eq {m : ℕ} (K : Submodule (ZMod 2) (Fin m → ZMod 2)) :
    ∑ x : Fin m → Bool,
        (((Fintype.card K : ℕ) : ℝ)⁻¹ * ∑ w : K, z2SignR (bitInner (vecToBool w.1) x)) =
      (2 ^ m : ℝ) / (2 ^ (Module.finrank (ZMod 2) K) : ℝ) := by
  have hcardK : Fintype.card K = 2 ^ Module.finrank (ZMod 2) K := by
    have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := K)
    rw [ZMod.card] at h
    exact h
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hterm : ∀ w : K, ∑ x : Fin m → Bool, z2SignR (bitInner (vecToBool w.1) x) =
      if w = (0 : K) then ((2 ^ m : ℕ) : ℝ) else 0 := by
    intro w
    rw [sum_z2SignR_bitInner_eq]
    have hiff : vecToBool w.1 = (fun _ => false) ↔ w = (0 : K) := by
      constructor
      · intro h
        apply Subtype.ext; funext i
        have hi := congrFun h i
        simp only [vecToBool] at hi
        rcases Track25.z2_eq_zero_or_one (w.1 i) with h0 | h1
        · exact h0
        · rw [h1] at hi; exact absurd hi (by decide)
      · intro hw; subst hw; funext i; exact (by decide : Track25.z2ToBool 0 = false)
    by_cases hw : w = 0
    · rw [ite_eq_left (hiff.mpr hw), ite_eq_left hw]
    · rw [ite_eq_right (fun h => hw (hiff.mp h)), ite_eq_right hw]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' Finset.univ (0 : K), ite_eq_left (Finset.mem_univ _), hcardK]
  push_cast; ring

/-- Helper: subspace-indicator elliptic Walsh-twist bound on `x(kG) < 2^m`. -/
lemma cofactor_one_indV_elliptic_x_twist_le
    {p n m : ℕ} [hp : Fact p.Prime] [hn : Fact n.Prime] (hp5 : 5 ≤ p)
    (a b : ZMod p) (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (G : (shortWeierstrass a b).toAffine.Point) (hG_ne : G ≠ 0) (hnG : n • G = 0)
    (hle : p + 1 ≤ 2 * n) (hsq : 4 * p < (2 * n - (p + 1)) ^ 2)
    (h2m : 2 ^ m < p) {L1p : ℝ} (hL1p : ∀ u : Fin m → Bool,
      (p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖walshRieszSum u ((ξ.val : ℝ) / (p : ℝ))‖ ≤ L1p)
    (K : Submodule (ZMod 2) (Fin m → ZMod 2))
    (α : ZMod n) (η : ZMod p) (hαη : α ≠ 0 ∨ η ≠ 0) :
    let S_idx := ((Finset.univ : Finset (ZMod n)).erase 0).filter
      (fun k => (affPointX (k.val • G)).val < 2 ^ m)
    let indV : (Fin m → Bool) → ℝ := fun x =>
      ((Fintype.card K : ℕ) : ℝ)⁻¹ * ∑ w : K, z2SignR (bitInner (vecToBool w.1) x)
    ‖∑ k ∈ S_idx, (indV (projPointX G k) : ℂ) *
        (ZMod.stdAddChar (α * k) : ℂ) * (ZMod.stdAddChar (η * affPointY (k.val • G)) : ℂ)‖ ≤
      if η ≠ 0 then 4 * Real.sqrt (p : ℝ) * L1p
      else 3 * Real.sqrt (p : ℝ) * L1p + ((2 ^ m : ℕ) : ℝ) / (p : ℝ) := by
  intro S_idx indV
  have hKpos : (0 : ℝ) < (Fintype.card K : ℕ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨0, K.zero_mem⟩⟩)
  have hexpand :
      (∑ k ∈ S_idx, (indV (projPointX G k) : ℂ) *
          (ZMod.stdAddChar (α * k) : ℂ) * (ZMod.stdAddChar (η * affPointY (k.val • G)) : ℂ)) =
      (((Fintype.card K : ℕ) : ℝ)⁻¹ : ℂ) *
        ∑ w : K, ∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
          (if hlt : (affPointX (k.val • G)).val < 2 ^ m then
            (z2SignR (bitInner (vecToBool w.1) (decodeFinBits (affPointX (k.val • G)).val hlt)) : ℂ)
           else 0) *
          (ZMod.stdAddChar (α * k) : ℂ) * (ZMod.stdAddChar (η * affPointY (k.val • G)) : ℂ) := by
    have hfilt : ∀ w : K,
        (∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
          (if hlt : (affPointX (k.val • G)).val < 2 ^ m then
            (z2SignR (bitInner (vecToBool w.1) (decodeFinBits (affPointX (k.val • G)).val hlt)) : ℂ)
           else 0) *
          (ZMod.stdAddChar (α * k) : ℂ) * (ZMod.stdAddChar (η * affPointY (k.val • G)) : ℂ)) =
        ∑ k ∈ S_idx,
          (z2SignR (bitInner (vecToBool w.1) (projPointX G k)) : ℂ) *
          (ZMod.stdAddChar (α * k) : ℂ) * (ZMod.stdAddChar (η * affPointY (k.val • G)) : ℂ) := by
      intro w
      rw [← Finset.sum_filter_add_sum_filter_not ((Finset.univ : Finset (ZMod n)).erase 0)
        (fun k => (affPointX (k.val • G)).val < 2 ^ m)]
      have hzero : ∑ k ∈ ((Finset.univ : Finset (ZMod n)).erase 0).filter
          (fun k => ¬ (affPointX (k.val • G)).val < 2 ^ m),
            (if hlt : (affPointX (k.val • G)).val < 2 ^ m then
              (z2SignR (bitInner (vecToBool w.1) (decodeFinBits (affPointX (k.val • G)).val hlt)) : ℂ)
             else 0) *
            (ZMod.stdAddChar (α * k) : ℂ) * (ZMod.stdAddChar (η * affPointY (k.val • G)) : ℂ) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [dite_eq_right (Finset.mem_filter.mp hk).2, zero_mul, zero_mul]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hlt : (affPointX (k.val • G)).val < 2 ^ m := (Finset.mem_filter.mp hk).2
      simp only [projPointX, dite_eq_left hlt]
    simp_rw [hfilt]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [indV]
    push_cast
    rw [mul_assoc (((Fintype.card K : ℕ) : ℂ)⁻¹), mul_assoc (((Fintype.card K : ℕ) : ℂ)⁻¹)]
    congr 1
    rw [Finset.sum_mul, Finset.sum_mul]
  rw [hexpand, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hKpos.le]
  calc ((Fintype.card K : ℕ) : ℝ)⁻¹ * ‖∑ w : K, _‖
      ≤ ((Fintype.card K : ℕ) : ℝ)⁻¹ * ∑ w : K, ‖∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
          (if hlt : (affPointX (k.val • G)).val < 2 ^ m then
            (z2SignR (bitInner (vecToBool w.1) (decodeFinBits (affPointX (k.val • G)).val hlt)) : ℂ)
           else 0) *
          (ZMod.stdAddChar (α * k) : ℂ) * (ZMod.stdAddChar (η * affPointY (k.val • G)) : ℂ)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ ((Fintype.card K : ℕ) : ℝ)⁻¹ * ∑ _w : K,
          (if η ≠ 0 then 4 * Real.sqrt (p : ℝ) * L1p
           else 3 * Real.sqrt (p : ℝ) * L1p + ((2 ^ m : ℕ) : ℝ) / (p : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ =>
          cofactor_one_elliptic_walsh_x_twist_le hp5 a b hΔ G hG_ne hnG hle hsq h2m hL1p α η hαη
            (vecToBool w.1)) (by positivity)
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp

/-- Helper: DC subspace-indicator count of elliptic points with `x(kG) < 2^m`:
`∑_{k ∈ S_idx} indV(projPointX G k) ≥ 2^m / 2^{finrank K} - 3 √p * L1p`! -/
lemma cofactor_one_subspace_x_count_lb
    {p n m : ℕ} [hp : Fact p.Prime] [hn : Fact n.Prime] (hp5 : 5 ≤ p) (hn3 : 3 ≤ n)
    (a b : ZMod p) (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (G : (shortWeierstrass a b).toAffine.Point) (hG_ne : G ≠ 0) (hnG : n • G = 0)
    (hle : p + 1 ≤ 2 * n) (hsq : 4 * p < (2 * n - (p + 1)) ^ 2)
    (h2m : 2 ^ m < p) {L1p : ℝ} (hL1p : ∀ u : Fin m → Bool,
      (p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖walshRieszSum u ((ξ.val : ℝ) / (p : ℝ))‖ ≤ L1p)
    (K : Submodule (ZMod 2) (Fin m → ZMod 2)) :
    let S_idx := ((Finset.univ : Finset (ZMod n)).erase 0).filter
      (fun k => (affPointX (k.val • G)).val < 2 ^ m)
    let indV : (Fin m → Bool) → ℝ := fun x =>
      ((Fintype.card K : ℕ) : ℝ)⁻¹ * ∑ w : K, z2SignR (bitInner (vecToBool w.1) x)
    (2 ^ m : ℝ) / (2 ^ (Module.finrank (ZMod 2) K) : ℝ) - 3 * Real.sqrt (p : ℝ) * L1p ≤
      ∑ k ∈ S_idx, indV (projPointX G k) := by
  intro S_idx indV
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hKpos : (0 : ℝ) < (Fintype.card K : ℕ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨0, K.zero_mem⟩⟩)
  let f : ZMod p → ℂ := fun x =>
    if hlt : x.val < 2 ^ m then (indV (decodeFinBits x.val hlt) : ℂ) else 0
  have hsum_C : ((∑ k ∈ S_idx, indV (projPointX G k) : ℝ) : ℂ) =
      ∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0, f (affPointX (k.val • G)) := by
    rw [← Finset.sum_filter_add_sum_filter_not ((Finset.univ : Finset (ZMod n)).erase 0)
      (fun k => (affPointX (k.val • G)).val < 2 ^ m)]
    have hzero : ∑ k ∈ ((Finset.univ : Finset (ZMod n)).erase 0).filter
        (fun k => ¬ (affPointX (k.val • G)).val < 2 ^ m), f (affPointX (k.val • G)) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      dsimp only [f]; exact dite_eq_right (Finset.mem_filter.mp hk).2
    rw [hzero, add_zero, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hlt : (affPointX (k.val • G)).val < 2 ^ m := (Finset.mem_filter.mp hk).2
    simp only [f, projPointX, dite_eq_left hlt]
  have hgeom := (cofactor_one_geometry hp5 hn3 a b hΔ G hG_ne hnG hle hsq).2.2.2 f
  have hsum_cube :
      (∑ x : ZMod p, (1 + (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℂ)) * f x) =
      (((∑ x : Fin m → Bool, indV x) +
        (∑ x : Fin m → Bool,
          (quadraticChar (ZMod p) ((bitDecode x : ZMod p) ^ 3 + a * (bitDecode x : ZMod p) + b) : ℝ) *
            indV x) : ℝ) : ℂ) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (fun x : Fin m → Bool => (bitDecode x : ZMod p))))]
    · rw [Finset.sum_image]
      · push_cast; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hlt : (bitDecode x : ZMod p).val < 2 ^ m := by
          rw [ZMod.val_natCast_of_lt (lt_trans (bitDecode_lt_two_pow x) h2m)]
          exact bitDecode_lt_two_pow x
        have hdec : decodeFinBits (bitDecode x : ZMod p).val hlt = x := by
          apply bitDecode_injective
          rw [bitDecode_decodeFinBits, ZMod.val_natCast_of_lt (lt_trans (bitDecode_lt_two_pow x) h2m)]
        simp only [f, dite_eq_left hlt, hdec]
        ring
      · intro x₁ _ x₂ _ heq
        dsimp only at heq
        have h1 := ZMod.val_natCast_of_lt (lt_trans (bitDecode_lt_two_pow x₁) h2m)
        have h2 := ZMod.val_natCast_of_lt (lt_trans (bitDecode_lt_two_pow x₂) h2m)
        exact bitDecode_injective (by rw [← h1, ← h2, heq])
    · intro x _ hnot
      have hge : ¬ x.val < 2 ^ m := by
        intro hlt; apply hnot; rw [Finset.mem_image]
        refine ⟨decodeFinBits x.val hlt, Finset.mem_univ _, ?_⟩
        rw [bitDecode_decodeFinBits, ZMod.natCast_zmod_val]
      simp only [f, dite_eq_right hge, mul_zero]
  have hreal_eq : ∑ k ∈ S_idx, indV (projPointX G k) =
      (∑ x : Fin m → Bool, indV x) +
        ∑ x : Fin m → Bool,
          (quadraticChar (ZMod p) ((bitDecode x : ZMod p) ^ 3 + a * (bitDecode x : ZMod p) + b) : ℝ) *
            indV x := by
    have hC := hsum_C.trans (hgeom.trans hsum_cube)
    exact Complex.ofReal_injective hC
  rw [hreal_eq, sum_linearSubspace_indicator_eq K]
  have herr : |∑ x : Fin m → Bool,
      (quadraticChar (ZMod p) ((bitDecode x : ZMod p) ^ 3 + a * (bitDecode x : ZMod p) + b) : ℝ) *
        indV x| ≤ 3 * Real.sqrt (p : ℝ) * L1p := by
    have hexp : ∑ x : Fin m → Bool,
        (quadraticChar (ZMod p) ((bitDecode x : ZMod p) ^ 3 + a * (bitDecode x : ZMod p) + b) : ℝ) *
          indV x =
        ((Fintype.card K : ℕ) : ℝ)⁻¹ * ∑ w : K, ∑ x : Fin m → Bool,
          (quadraticChar (ZMod p) ((bitDecode x : ZMod p) ^ 3 + a * (bitDecode x : ZMod p) + b) : ℝ) *
            z2SignR (bitInner (vecToBool w.1) x) := by
      have hterm : ∀ x : Fin m → Bool,
          (quadraticChar (ZMod p) ((bitDecode x : ZMod p) ^ 3 + a * (bitDecode x : ZMod p) + b) : ℝ) * indV x =
          ∑ w : K, ((Fintype.card K : ℕ) : ℝ)⁻¹ *
            ((quadraticChar (ZMod p) ((bitDecode x : ZMod p) ^ 3 + a * (bitDecode x : ZMod p) + b) : ℝ) *
              z2SignR (bitInner (vecToBool w.1) x)) := fun x => by
        dsimp only [indV]
        rw [← mul_assoc, mul_comm _ (((Fintype.card K : ℕ) : ℝ)⁻¹), mul_assoc, Finset.mul_sum, Finset.mul_sum]
      simp_rw [hterm]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => (Finset.mul_sum _ _ _).symm
    rw [hexp, abs_mul, abs_of_nonneg (inv_nonneg.mpr hKpos.le)]
    calc ((Fintype.card K : ℕ) : ℝ)⁻¹ * |∑ w : K, _|
        ≤ ((Fintype.card K : ℕ) : ℝ)⁻¹ * ∑ w : K, |∑ x : Fin m → Bool,
            (quadraticChar (ZMod p) ((bitDecode x : ZMod p) ^ 3 + a * (bitDecode x : ZMod p) + b) : ℝ) *
              z2SignR (bitInner (vecToBool w.1) x)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ ((Fintype.card K : ℕ) : ℝ)⁻¹ * ∑ _w : K, (3 * Real.sqrt (p : ℝ) * L1p) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ =>
            cofactor_one_validX_walsh_flat (by omega : 3 ≤ p) a b h2m.le hL1p (vecToBool w.1))
            (by positivity)
      _ = 3 * Real.sqrt (p : ℝ) * L1p := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp
  linarith [neg_abs_le (∑ x : Fin m → Bool,
    (quadraticChar (ZMod p) ((bitDecode x : ZMod p) ^ 3 + a * (bitDecode x : ZMod p) + b) : ℝ) * indV x)]

/-- Taproot symmetric ECDLP bit `1_{n/4 < k < 3n/4}`: genuinely invariant under `k ↔ -k`! -/
def taprootMidScalarBit (n : ℕ) (k : ZMod n) : Bool :=
  decide (n < 4 * k.val ∧ 4 * k.val < 3 * n)

lemma taprootMidScalarBit_neg {n : ℕ} [NeZero n] {k : ZMod n} (hk : k ≠ 0) :
    taprootMidScalarBit n (-k) = taprootMidScalarBit n k := by
  have hval : (-k).val = n - k.val := zmod_val_neg_of_ne_zero hk
  have hk_lt : k.val < n := k.val_lt
  have hk_pos : 0 < k.val := Nat.pos_of_ne_zero (fun h0 => hk ((ZMod.val_eq_zero k).mp h0))
  unfold taprootMidScalarBit
  rw [hval]
  have hiff : (n < 4 * (n - k.val) ∧ 4 * (n - k.val) < 3 * n) ↔ (n < 4 * k.val ∧ 4 * k.val < 3 * n) := by
    omega
  simp [hiff]

/-- Universal Taproot Symmetric ECDLP `MC` floor (`2^m ≤ 2^{C.mcSize} * (12 √p L1p + 3)`),
using the zero-log symmetric cosine `cos²` minorant and `Track21` `E1`! -/
theorem cofactor_one_taproot_sym_mc_bound
    {p n m : ℕ} [hp : Fact p.Prime] [hn : Fact n.Prime] (hp5 : 5 ≤ p) (hn3 : 3 ≤ n)
    (a b : ZMod p) (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (G : (shortWeierstrass a b).toAffine.Point) (hG_ne : G ≠ 0) (hnG : n • G = 0)
    (hle : p + 1 ≤ 2 * n) (hsq : 4 * p < (2 * n - (p + 1)) ^ 2)
    (h2m : 2 ^ m < p) {L1p : ℝ} (hL1p_nn : 0 ≤ L1p) (hL1p : ∀ u : Fin m → Bool,
      (p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖walshRieszSum u ((ξ.val : ℝ) / (p : ℝ))‖ ≤ L1p)
    (C : MCCircuit m 1)
    (hC : ∀ (k : ZMod n), k ≠ 0 → ∀ (hlt : (affPointX (k.val • G)).val < 2 ^ m),
      C.eval (decodeFinBits (affPointX (k.val • G)).val hlt) ⟨0, Nat.zero_lt_one⟩ =
        taprootMidScalarBit n k) :
    (2 ^ m : ℝ) ≤ (2 ^ C.mcSize : ℝ) * (12 * Real.sqrt (p : ℝ) * L1p + 3) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : NeZero n := ⟨hn.out.ne_zero⟩
  have h1n : (1 : ZMod n) ≠ 0 := one_ne_zero
  have hm1n : (-1 : ZMod n) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have h2n : (2 : ZMod n) ≠ 0 := by
    intro h0; have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 n).mp h0); omega
  have hm2n : (-2 : ZMod n) ≠ 0 := neg_ne_zero.mpr h2n
  let S_idx : Finset (ZMod n) := ((Finset.univ : Finset (ZMod n)).erase 0).filter
    (fun k => (affPointX (k.val • G)).val < 2 ^ m)
  let W_agree : ZMod n → ℝ := fun k => Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ))
  let W_minor : ZMod n → ℝ := fun k => (Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ))) ^ 2
  have h2m_div : ((2 ^ m : ℕ) : ℝ) / (p : ℝ) ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr (by omega))]; exact_mod_cast h2m.le
  have hbase := mc_lower_of_weighted_minorant S_idx (projPointX G) C W_agree W_minor
    (1 / 2) (3 * Real.sqrt (p : ℝ) * L1p + 1) (3 * Real.sqrt (p : ℝ) * L1p + 1 / 2)
    (by positivity) ?_ ?_ ?_
  · linarith
  · intro k hk
    have hk_ne : k ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hk).1).1
    have hk_pos : 1 ≤ k.val := Nat.pos_of_ne_zero (fun h0 => hk_ne ((ZMod.val_eq_zero k).mp h0))
    have hlt : (affPointX (k.val • G)).val < 2 ^ m := (Finset.mem_filter.mp hk).2
    have hproj : projPointX G k = decodeFinBits (affPointX (k.val • G)).val hlt := by
      simp only [projPointX, dite_eq_left hlt]
    rw [hproj, hC k hk_ne hlt]
    have hsgn : z2SignR (boolToZ2 (taprootMidScalarBit n k)) * W_agree k =
        (-Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ))) *
          (if n < 4 * k.val ∧ 4 * k.val < 3 * n then (1 : ℝ) else -1) := by
      unfold taprootMidScalarBit
      dsimp only [W_agree]
      by_cases h : n < 4 * k.val ∧ 4 * k.val < 3 * n
      · simp [h, boolToZ2, z2SignR_one]
      · simp [h, boolToZ2, z2SignR_zero]
    rw [hsgn]
    exact (taproot_cos_sq_minorant hk_pos k.val_lt).1
  · intro u
    set T1 : ℂ := ∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
      (if hlt : (affPointX (k.val • G)).val < 2 ^ m then
        (z2SignR (bitInner u (decodeFinBits (affPointX (k.val • G)).val hlt)) : ℂ) else 0) *
      (ZMod.stdAddChar ((1 : ZMod n) * k) : ℂ) * (ZMod.stdAddChar ((0 : ZMod p) * affPointY (k.val • G)) : ℂ)
    set T2 : ℂ := ∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
      (if hlt : (affPointX (k.val • G)).val < 2 ^ m then
        (z2SignR (bitInner u (decodeFinBits (affPointX (k.val • G)).val hlt)) : ℂ) else 0) *
      (ZMod.stdAddChar ((-1 : ZMod n) * k) : ℂ) * (ZMod.stdAddChar ((0 : ZMod p) * affPointY (k.val • G)) : ℂ)
    have hrew : ((∑ k ∈ S_idx, z2SignR (bitInner u (projPointX G k)) * W_agree k : ℝ) : ℂ) =
        (1 / 2 : ℂ) * T1 + (1 / 2 : ℂ) * T2 := by
      dsimp only [T1, T2]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      rw [← Finset.sum_filter_add_sum_filter_not ((Finset.univ : Finset (ZMod n)).erase 0)
        (fun k => (affPointX (k.val • G)).val < 2 ^ m)]
      have hzero : ∑ k ∈ ((Finset.univ : Finset (ZMod n)).erase 0).filter
          (fun k => ¬ (affPointX (k.val • G)).val < 2 ^ m),
            ((1 / 2 : ℂ) * ((if hlt : (affPointX (k.val • G)).val < 2 ^ m then
                (z2SignR (bitInner u (decodeFinBits (affPointX (k.val • G)).val hlt)) : ℂ) else 0) *
              (ZMod.stdAddChar ((1 : ZMod n) * k) : ℂ) *
              (ZMod.stdAddChar ((0 : ZMod p) * affPointY (k.val • G)) : ℂ)) +
             (1 / 2 : ℂ) * ((if hlt : (affPointX (k.val • G)).val < 2 ^ m then
                (z2SignR (bitInner u (decodeFinBits (affPointX (k.val • G)).val hlt)) : ℂ) else 0) *
              (ZMod.stdAddChar ((-1 : ZMod n) * k) : ℂ) *
              (ZMod.stdAddChar ((0 : ZMod p) * affPointY (k.val • G)) : ℂ))) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [dite_eq_right (Finset.mem_filter.mp hk).2]; ring
      rw [hzero, add_zero, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_ne : k ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hk).1).1
      have hk_pos : 1 ≤ k.val := Nat.pos_of_ne_zero (fun h0 => hk_ne ((ZMod.val_eq_zero k).mp h0))
      have hlt : (affPointX (k.val • G)).val < 2 ^ m := (Finset.mem_filter.mp hk).2
      simp only [projPointX, dite_eq_left hlt, zero_mul, AddChar.map_zero_eq_one,
        Complex.ofReal_mul, one_mul, mul_one]
      have hcos_neg := (taproot_cos_sq_minorant hk_pos k.val_lt).2.1
      have hcos : ((Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ)) : ℝ) : ℂ) =
          (1 / 2 : ℂ) * eCircle ((k.val : ℝ) / (n : ℝ)) +
            (1 / 2 : ℂ) * eCircle (-(k.val : ℝ) / (n : ℝ)) := by
        rw [Complex.ofReal_neg] at hcos_neg; linear_combination -hcos_neg
      have he1 : eCircle ((k.val : ℝ) / (n : ℝ)) = (ZMod.stdAddChar k : ℂ) := by
        have hkZ : (k : ZMod n) = (((k.val : ℕ) : ℤ) : ZMod n) := by simp
        rw [hkZ, ← eCircle_div_eq_stdAddChar]; simp
      have he2 : eCircle (-(k.val : ℝ) / (n : ℝ)) = (ZMod.stdAddChar (-k) : ℂ) := by
        have hkZ : (-k : ZMod n) = ((-(k.val : ℤ) : ℤ) : ZMod n) := by simp
        rw [hkZ, ← eCircle_div_eq_stdAddChar]; simp
      dsimp only [W_agree]
      rw [hcos, he1, he2]; simp only [neg_one_mul]; ring
    have hnorm : |∑ k ∈ S_idx, z2SignR (bitInner u (projPointX G k)) * W_agree k| =
        ‖((∑ k ∈ S_idx, z2SignR (bitInner u (projPointX G k)) * W_agree k : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm, hrew]
    have hb1 : ‖T1‖ ≤ 3 * Real.sqrt (p : ℝ) * L1p + ((2 ^ m : ℕ) : ℝ) / (p : ℝ) := by
      have h := cofactor_one_elliptic_walsh_x_twist_le hp5 a b hΔ G hG_ne hnG hle hsq h2m hL1p
        (1 : ZMod n) 0 (Or.inl h1n) u
      rwa [ite_eq_right (not_not.mpr rfl)] at h
    have hb2 : ‖T2‖ ≤ 3 * Real.sqrt (p : ℝ) * L1p + ((2 ^ m : ℕ) : ℝ) / (p : ℝ) := by
      have h := cofactor_one_elliptic_walsh_x_twist_le hp5 a b hΔ G hG_ne hnG hle hsq h2m hL1p
        (-1 : ZMod n) 0 (Or.inl hm1n) u
      rwa [ite_eq_right (not_not.mpr rfl)] at h
    calc ‖(1 / 2 : ℂ) * T1 + (1 / 2 : ℂ) * T2‖
        ≤ ‖(1 / 2 : ℂ) * T1‖ + ‖(1 / 2 : ℂ) * T2‖ := norm_add_le _ _
      _ = (1 / 2 : ℝ) * ‖T1‖ + (1 / 2 : ℝ) * ‖T2‖ := by
          simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
      _ ≤ (1 / 2 : ℝ) * (3 * Real.sqrt (p : ℝ) * L1p + ((2 ^ m : ℕ) : ℝ) / (p : ℝ)) +
          (1 / 2 : ℝ) * (3 * Real.sqrt (p : ℝ) * L1p + ((2 ^ m : ℕ) : ℝ) / (p : ℝ)) := by linarith
      _ ≤ 3 * Real.sqrt (p : ℝ) * L1p + 1 := by linarith
  · intro K indV
    have hrew : ((∑ k ∈ S_idx, indV (projPointX G k) * W_minor k : ℝ) : ℂ) =
        (1 / 2 : ℂ) * ((∑ k ∈ S_idx, indV (projPointX G k) : ℝ) : ℂ) +
        (1 / 4 : ℂ) * (∑ k ∈ S_idx, (indV (projPointX G k) : ℂ) *
          (ZMod.stdAddChar ((2 : ZMod n) * k) : ℂ) * (ZMod.stdAddChar ((0 : ZMod p) * affPointY (k.val • G)) : ℂ)) +
        (1 / 4 : ℂ) * (∑ k ∈ S_idx, (indV (projPointX G k) : ℂ) *
          (ZMod.stdAddChar ((-2 : ZMod n) * k) : ℂ) * (ZMod.stdAddChar ((0 : ZMod p) * affPointY (k.val • G)) : ℂ)) := by
      rw [Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_ne : k ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hk).1).1
      have hk_pos : 1 ≤ k.val := Nat.pos_of_ne_zero (fun h0 => hk_ne ((ZMod.val_eq_zero k).mp h0))
      simp only [zero_mul, AddChar.map_zero_eq_one, mul_one, Complex.ofReal_mul]
      have hcsq := (taproot_cos_sq_minorant hk_pos k.val_lt).2.2
      have he1 : eCircle ((2 * (k.val : ℝ)) / (n : ℝ)) = (ZMod.stdAddChar ((2 : ZMod n) * k) : ℂ) := by
        have hkZ : ((2 : ZMod n) * k : ZMod n) = (((2 * k.val : ℕ) : ℤ) : ZMod n) := by
          rw [Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
        rw [hkZ, ← eCircle_div_eq_stdAddChar]; congr 1; push_cast; ring
      have he2 : eCircle (-(2 * (k.val : ℝ)) / (n : ℝ)) = (ZMod.stdAddChar ((-2 : ZMod n) * k) : ℂ) := by
        have hkZ : ((-2 : ZMod n) * k : ZMod n) = ((-((2 * k.val : ℕ) : ℤ) : ℤ) : ZMod n) := by
          rw [Int.cast_neg, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]; ring
        rw [hkZ, ← eCircle_div_eq_stdAddChar]; congr 1; push_cast; ring
      dsimp only [W_minor]
      rw [hcsq, he1, he2]; ring
    have hre := congrArg Complex.re hrew
    simp only [Complex.ofReal_re, Complex.add_re] at hre
    have hdc := cofactor_one_subspace_x_count_lb hp5 hn3 a b hΔ G hG_ne hnG hle hsq h2m hL1p K
    dsimp only at hdc
    have hb1 := cofactor_one_indV_elliptic_x_twist_le hp5 a b hΔ G hG_ne hnG hle hsq h2m hL1p K
      (2 : ZMod n) 0 (Or.inl h2n)
    have hb2 := cofactor_one_indV_elliptic_x_twist_le hp5 a b hΔ G hG_ne hnG hle hsq h2m hL1p K
      (-2 : ZMod n) 0 (Or.inl hm2n)
    dsimp only at hb1 hb2
    rw [ite_eq_right (not_not.mpr rfl)] at hb1 hb2
    set U1 : ℂ := ∑ k ∈ S_idx, (indV (projPointX G k) : ℂ) *
      (ZMod.stdAddChar ((2 : ZMod n) * k) : ℂ) * (ZMod.stdAddChar ((0 : ZMod p) * affPointY (k.val • G)) : ℂ)
    set U2 : ℂ := ∑ k ∈ S_idx, (indV (projPointX G k) : ℂ) *
      (ZMod.stdAddChar ((-2 : ZMod n) * k) : ℂ) * (ZMod.stdAddChar ((0 : ZMod p) * affPointY (k.val • G)) : ℂ)
    have hre1 : -((1 / 4 : ℝ) * (3 * Real.sqrt (p : ℝ) * L1p + 1)) ≤ ((1 / 4 : ℂ) * U1).re := by
      have habs : |((1 / 4 : ℂ) * U1).re| ≤ (1 / 4 : ℝ) * (3 * Real.sqrt (p : ℝ) * L1p + 1) := by
        calc |((1 / 4 : ℂ) * U1).re| ≤ ‖(1 / 4 : ℂ) * U1‖ := Complex.abs_re_le_norm _
          _ = (1 / 4 : ℝ) * ‖U1‖ := by simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
          _ ≤ (1 / 4 : ℝ) * (3 * Real.sqrt (p : ℝ) * L1p + ((2 ^ m : ℕ) : ℝ) / (p : ℝ)) :=
              mul_le_mul_of_nonneg_left hb1 (by norm_num)
          _ ≤ (1 / 4 : ℝ) * (3 * Real.sqrt (p : ℝ) * L1p + 1) := by linarith
      linarith [neg_abs_le ((1 / 4 : ℂ) * U1).re]
    have hre2 : -((1 / 4 : ℝ) * (3 * Real.sqrt (p : ℝ) * L1p + 1)) ≤ ((1 / 4 : ℂ) * U2).re := by
      have habs : |((1 / 4 : ℂ) * U2).re| ≤ (1 / 4 : ℝ) * (3 * Real.sqrt (p : ℝ) * L1p + 1) := by
        calc |((1 / 4 : ℂ) * U2).re| ≤ ‖(1 / 4 : ℂ) * U2‖ := Complex.abs_re_le_norm _
          _ = (1 / 4 : ℝ) * ‖U2‖ := by simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
          _ ≤ (1 / 4 : ℝ) * (3 * Real.sqrt (p : ℝ) * L1p + ((2 ^ m : ℕ) : ℝ) / (p : ℝ)) :=
              mul_le_mul_of_nonneg_left hb2 (by norm_num)
          _ ≤ (1 / 4 : ℝ) * (3 * Real.sqrt (p : ℝ) * L1p + 1) := by linarith
      linarith [neg_abs_le ((1 / 4 : ℂ) * U2).re]
    have hre0 : ((1 / 2 : ℂ) * ((∑ k ∈ S_idx, indV (projPointX G k) : ℝ) : ℂ)).re =
        (1 / 2 : ℝ) * ∑ k ∈ S_idx, indV (projPointX G k) := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul, Complex.ofReal_re]
    change (1 / 2 : ℝ) * (2 ^ m : ℝ) / (2 ^ (Module.finrank (ZMod 2) K) : ℝ) -
        (3 * Real.sqrt (p : ℝ) * L1p + 1 / 2) ≤ ∑ k ∈ S_idx, indV (projPointX G k) * W_minor k
    rw [hre, hre0, mul_div_assoc]
    linarith

/-- Universal BIP-340 `lift_x(x) ↦ lsb(k)` (`y` even!) arbitrary-depth `MC` floor:
`2^m ≤ 2^{C.mcSize} * (30 √p L1p + 1)` — 100% unconditional from `Track21` `E1` + Paired-Sine `sin²`
minorant (ZERO log factors, ZERO `G4`)! -/
theorem cofactor_one_bip340_lift_x_mc_bound
    {p n m : ℕ} [hp : Fact p.Prime] [hn : Fact n.Prime] (hp5 : 5 ≤ p) (hn3 : 3 ≤ n)
    (a b : ZMod p) (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (G : (shortWeierstrass a b).toAffine.Point) (hG_ne : G ≠ 0) (hnG : n • G = 0)
    (hle : p + 1 ≤ 2 * n) (hsq : 4 * p < (2 * n - (p + 1)) ^ 2)
    (h2m : 2 ^ m < p) {L1p : ℝ} (hL1p_nn : 0 ≤ L1p) (hL1p : ∀ u : Fin m → Bool,
      (p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖walshRieszSum u ((ξ.val : ℝ) / (p : ℝ))‖ ≤ L1p)
    (C : MCCircuit m 1)
    (hC : ∀ (k : ZMod n), k ≠ 0 → (affPointY (k.val • G)).val % 2 = 0 →
      ∀ (hlt : (affPointX (k.val • G)).val < 2 ^ m),
        C.eval (decodeFinBits (affPointX (k.val • G)).val hlt) ⟨0, Nat.zero_lt_one⟩ =
          decide (k.val % 2 = 1)) :
    (2 ^ m : ℝ) ≤ (2 ^ C.mcSize : ℝ) * (30 * Real.sqrt (p : ℝ) * L1p + 1) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : NeZero n := ⟨hn.out.ne_zero⟩
  have hp_odd : Odd p := hp.out.odd_of_ne_two (by omega)
  have hn_odd : Odd n := hn.out.odd_of_ne_two (by omega)
  have hhp_ne : halfFreq p ≠ 0 := halfFreq_ne_zero (by omega)
  have hmhp_ne : -(halfFreq p) ≠ 0 := neg_halfFreq_ne_zero (by omega)
  have h1n : (1 : ZMod n) ≠ 0 := one_ne_zero
  have hm1n : (-1 : ZMod n) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have h1p : (1 : ZMod p) ≠ 0 := one_ne_zero
  have hm1p : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hgeom := cofactor_one_geometry hp5 hn3 a b hΔ G hG_ne hnG hle hsq
  have h2m_div : ((2 ^ m : ℕ) : ℝ) / (p : ℝ) ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr (by omega))]; exact_mod_cast h2m.le
  let S_idx : Finset (ZMod n) := ((Finset.univ : Finset (ZMod n)).erase 0).filter
    (fun k => (affPointX (k.val • G)).val < 2 ^ m)
  let W_agree : ZMod n → ℝ := fun k => sineMask n k * sineMask p (affPointY (k.val • G))
  let W_minor : ZMod n → ℝ := fun k =>
    (Real.sin (Real.pi * (k.val : ℝ) / (n : ℝ))) ^ 2 *
    (Real.sin (Real.pi * ((affPointY (k.val • G)).val : ℝ) / (p : ℝ))) ^ 2
  have hbase := mc_lower_of_weighted_minorant S_idx (projPointX G) C W_agree W_minor
    (1 / 4) (4 * Real.sqrt (p : ℝ) * L1p) ((7 / 2) * Real.sqrt (p : ℝ) * L1p + 1 / 4)
    (by positivity) ?_ ?_ ?_
  · linarith
  · -- Pointwise sign-alignment on BOTH even-`y` and odd-`y` twins!
    intro k hk
    have hk_ne : k ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hk).1).1
    have hlt : (affPointX (k.val • G)).val < 2 ^ m := (Finset.mem_filter.mp hk).2
    have hproj : projPointX G k = decodeFinBits (affPointX (k.val • G)).val hlt := by
      simp only [projPointX, dite_eq_left hlt]
    obtain ⟨hy_ne, hx_neg, hy_neg⟩ := hgeom.2.2.1 k hk_ne
    have hk_pos : 1 ≤ k.val := Nat.pos_of_ne_zero (fun h0 => hk_ne ((ZMod.val_eq_zero k).mp h0))
    have hy_pos : 1 ≤ (affPointY (k.val • G)).val :=
      Nat.pos_of_ne_zero (fun h0 => hy_ne ((ZMod.val_eq_zero _).mp h0))
    have hsk := sineMask_mul_lsb_eq_sin hn_odd k
    have hsy := sineMask_mul_lsb_eq_sin hp_odd (affPointY (k.val • G))
    have hsign_prod :
        z2SignR (boolToZ2 (C.eval (projPointX G k) ⟨0, Nat.zero_lt_one⟩)) *
          (if k.val % 2 = 0 then (1 : ℝ) else -1) *
          (if (affPointY (k.val • G)).val % 2 = 0 then (1 : ℝ) else -1) = 1 := by
      by_cases hyv : (affPointY (k.val • G)).val % 2 = 0
      · rw [hproj, hC k hk_ne hyv hlt, ite_eq_left hyv, mul_one]
        by_cases hkv : k.val % 2 = 0
        · simp [hkv, boolToZ2, z2SignR_zero]
        · have heq1 : k.val % 2 = 1 := by omega
          simp [heq1, boolToZ2, z2SignR_one]
      · have hmk_ne : -k ≠ 0 := neg_ne_zero.mpr hk_ne
        have hlt' : (affPointX ((-k).val • G)).val < 2 ^ m := by rw [hx_neg]; exact hlt
        have hyv' : (affPointY ((-k).val • G)).val % 2 = 0 := by
          rw [hy_neg, zmod_val_neg_of_ne_zero hy_ne]
          rcases hp_odd with ⟨r, hr⟩
          have := (affPointY (k.val • G)).val_lt; omega
        have hproj' : projPointX G k = decodeFinBits (affPointX ((-k).val • G)).val hlt' := by
          apply bitDecode_injective
          rw [hproj, bitDecode_decodeFinBits, bitDecode_decodeFinBits, hx_neg]
        rw [hproj', hC (-k) hmk_ne hyv' hlt', ite_eq_right hyv]
        have hmk_val : (-k).val = n - k.val := zmod_val_neg_of_ne_zero hk_ne
        rw [hmk_val]
        rcases hn_odd with ⟨r, hr⟩
        have hkl := k.val_lt
        by_cases hkv : k.val % 2 = 0
        · have hne1 : (n - k.val) % 2 = 1 := by omega
          simp [hkv, hne1, boolToZ2, z2SignR_one]
        · have hne0 : (n - k.val) % 2 ≠ 1 := by omega
          simp [hkv, hne0, boolToZ2, z2SignR_zero]
    have hW_eq : z2SignR (boolToZ2 (C.eval (projPointX G k) ⟨0, Nat.zero_lt_one⟩)) * W_agree k =
        Real.sin (Real.pi * (k.val : ℝ) / (n : ℝ)) *
        Real.sin (Real.pi * ((affPointY (k.val • G)).val : ℝ) / (p : ℝ)) := by
      have h1 : (if k.val % 2 = 0 then (1 : ℝ) else -1) *
          (if k.val % 2 = 0 then (1 : ℝ) else -1) = 1 := by split_ifs <;> norm_num
      have h2 : (if (affPointY (k.val • G)).val % 2 = 0 then (1 : ℝ) else -1) *
          (if (affPointY (k.val • G)).val % 2 = 0 then (1 : ℝ) else -1) = 1 := by
        split_ifs <;> norm_num
      dsimp only [W_agree]
      calc z2SignR (boolToZ2 (C.eval (projPointX G k) ⟨0, Nat.zero_lt_one⟩)) *
              (sineMask n k * sineMask p (affPointY (k.val • G)))
          = (z2SignR (boolToZ2 (C.eval (projPointX G k) ⟨0, Nat.zero_lt_one⟩)) *
              (if k.val % 2 = 0 then (1 : ℝ) else -1) *
              (if (affPointY (k.val • G)).val % 2 = 0 then (1 : ℝ) else -1)) *
            ((sineMask n k * (if k.val % 2 = 0 then (1 : ℝ) else -1)) *
             (sineMask p (affPointY (k.val • G)) *
              (if (affPointY (k.val • G)).val % 2 = 0 then (1 : ℝ) else -1))) := by
            linear_combination
              -(z2SignR (boolToZ2 (C.eval (projPointX G k) ⟨0, Nat.zero_lt_one⟩)) *
                sineMask n k * sineMask p (affPointY (k.val • G)) *
                (if (affPointY (k.val • G)).val % 2 = 0 then (1 : ℝ) else -1) ^ 2) * h1 -
              (z2SignR (boolToZ2 (C.eval (projPointX G k) ⟨0, Nat.zero_lt_one⟩)) *
                sineMask n k * sineMask p (affPointY (k.val • G))) * h2
        _ = 1 * (Real.sin (Real.pi * (k.val : ℝ) / (n : ℝ)) *
              Real.sin (Real.pi * ((affPointY (k.val • G)).val : ℝ) / (p : ℝ))) := by
            rw [hsign_prod, hsk, hsy]
        _ = _ := one_mul _
    rw [hW_eq]
    have hmk := sin_sq_le_sin_and_eCircle hk_pos k.val_lt
    have hmy := sin_sq_le_sin_and_eCircle hy_pos (affPointY (k.val • G)).val_lt
    dsimp only [W_minor]
    exact mul_le_mul hmk.1 hmy.1 (sq_nonneg _) hmk.2.1
  · -- `E_agree = 4 √p L1p`: 4 modes `(±h_n, ±h_p)`, all with `η = ±h_p ≠ 0` and `|coeff| = 1/4`
    intro u
    let T : ZMod n → ZMod p → ℂ := fun α η =>
      ∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
        (if hlt : (affPointX (k.val • G)).val < 2 ^ m then
          (z2SignR (bitInner u (decodeFinBits (affPointX (k.val • G)).val hlt)) : ℂ) else 0) *
        (ZMod.stdAddChar (α * k) : ℂ) * (ZMod.stdAddChar (η * affPointY (k.val • G)) : ℂ)
    have hrew : ((∑ k ∈ S_idx, z2SignR (bitInner u (projPointX G k)) * W_agree k : ℝ) : ℂ) =
        (-(1 / 4 : ℂ)) * T (halfFreq n) (halfFreq p) +
        (1 / 4 : ℂ) * T (halfFreq n) (-(halfFreq p)) +
        (1 / 4 : ℂ) * T (-(halfFreq n)) (halfFreq p) +
        (-(1 / 4 : ℂ)) * T (-(halfFreq n)) (-(halfFreq p)) := by
      dsimp only [T]
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      rw [← Finset.sum_filter_add_sum_filter_not ((Finset.univ : Finset (ZMod n)).erase 0)
        (fun k => (affPointX (k.val • G)).val < 2 ^ m)]
      have hzero : ∀ k ∈ ((Finset.univ : Finset (ZMod n)).erase 0).filter
          (fun k => ¬ (affPointX (k.val • G)).val < 2 ^ m),
          (-(1 / 4 : ℂ)) * ((if hlt : (affPointX (k.val • G)).val < 2 ^ m then
            (z2SignR (bitInner u (decodeFinBits (affPointX (k.val • G)).val hlt)) : ℂ) else 0) *
            (ZMod.stdAddChar (halfFreq n * k) : ℂ) * (ZMod.stdAddChar (halfFreq p * affPointY (k.val • G)) : ℂ)) +
          (1 / 4 : ℂ) * ((if hlt : (affPointX (k.val • G)).val < 2 ^ m then
            (z2SignR (bitInner u (decodeFinBits (affPointX (k.val • G)).val hlt)) : ℂ) else 0) *
            (ZMod.stdAddChar (halfFreq n * k) : ℂ) * (ZMod.stdAddChar (-(halfFreq p) * affPointY (k.val • G)) : ℂ)) +
          (1 / 4 : ℂ) * ((if hlt : (affPointX (k.val • G)).val < 2 ^ m then
            (z2SignR (bitInner u (decodeFinBits (affPointX (k.val • G)).val hlt)) : ℂ) else 0) *
            (ZMod.stdAddChar (-(halfFreq n) * k) : ℂ) * (ZMod.stdAddChar (halfFreq p * affPointY (k.val • G)) : ℂ)) +
          (-(1 / 4 : ℂ)) * ((if hlt : (affPointX (k.val • G)).val < 2 ^ m then
            (z2SignR (bitInner u (decodeFinBits (affPointX (k.val • G)).val hlt)) : ℂ) else 0) *
            (ZMod.stdAddChar (-(halfFreq n) * k) : ℂ) * (ZMod.stdAddChar (-(halfFreq p) * affPointY (k.val • G)) : ℂ)) = 0 := by
        intro k hk
        rw [dite_eq_right (Finset.mem_filter.mp hk).2]; ring
      rw [Finset.sum_eq_zero hzero, add_zero, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hlt : (affPointX (k.val • G)).val < 2 ^ m := (Finset.mem_filter.mp hk).2
      simp only [projPointX, dite_eq_left hlt, W_agree, Complex.ofReal_mul]
      rw [sineMask_eq_stdAddChar k, sineMask_eq_stdAddChar (affPointY (k.val • G))]
      linear_combination
        (z2SignR (bitInner u (decodeFinBits (affPointX (k.val • G)).val hlt)) : ℂ) *
        ((1 / 4 : ℂ) * (ZMod.stdAddChar (halfFreq n * k) : ℂ) * (ZMod.stdAddChar (halfFreq p * affPointY (k.val • G)) : ℂ) -
         (1 / 4 : ℂ) * (ZMod.stdAddChar (halfFreq n * k) : ℂ) * (ZMod.stdAddChar (-(halfFreq p) * affPointY (k.val • G)) : ℂ) -
         (1 / 4 : ℂ) * (ZMod.stdAddChar (-(halfFreq n) * k) : ℂ) * (ZMod.stdAddChar (halfFreq p * affPointY (k.val • G)) : ℂ) +
         (1 / 4 : ℂ) * (ZMod.stdAddChar (-(halfFreq n) * k) : ℂ) * (ZMod.stdAddChar (-(halfFreq p) * affPointY (k.val • G)) : ℂ)) *
        Complex.I_sq
    have hT_le : ∀ α η, η ≠ 0 → ‖T α η‖ ≤ 4 * Real.sqrt (p : ℝ) * L1p := fun α η hη => by
      have h := cofactor_one_elliptic_walsh_x_twist_le hp5 a b hΔ G hG_ne hnG hle hsq h2m hL1p
        α η (Or.inr hη) u
      rwa [ite_eq_left hη] at h
    have hnorm : |∑ k ∈ S_idx, z2SignR (bitInner u (projPointX G k)) * W_agree k| =
        ‖((∑ k ∈ S_idx, z2SignR (bitInner u (projPointX G k)) * W_agree k : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm, hrew]
    have h1 := hT_le (halfFreq n) (halfFreq p) hhp_ne
    have h2 := hT_le (halfFreq n) (-(halfFreq p)) hmhp_ne
    have h3 := hT_le (-(halfFreq n)) (halfFreq p) hhp_ne
    have h4 := hT_le (-(halfFreq n)) (-(halfFreq p)) hmhp_ne
    calc ‖_‖
        ≤ ‖(-(1 / 4 : ℂ)) * T (halfFreq n) (halfFreq p) +
            (1 / 4 : ℂ) * T (halfFreq n) (-(halfFreq p)) +
            (1 / 4 : ℂ) * T (-(halfFreq n)) (halfFreq p)‖ +
          ‖(-(1 / 4 : ℂ)) * T (-(halfFreq n)) (-(halfFreq p))‖ := norm_add_le _ _
      _ ≤ ‖(-(1 / 4 : ℂ)) * T (halfFreq n) (halfFreq p) +
            (1 / 4 : ℂ) * T (halfFreq n) (-(halfFreq p))‖ +
          ‖(1 / 4 : ℂ) * T (-(halfFreq n)) (halfFreq p)‖ +
          ‖(-(1 / 4 : ℂ)) * T (-(halfFreq n)) (-(halfFreq p))‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖(-(1 / 4 : ℂ)) * T (halfFreq n) (halfFreq p)‖ +
          ‖(1 / 4 : ℂ) * T (halfFreq n) (-(halfFreq p))‖ +
          ‖(1 / 4 : ℂ) * T (-(halfFreq n)) (halfFreq p)‖ +
          ‖(-(1 / 4 : ℂ)) * T (-(halfFreq n)) (-(halfFreq p))‖ := by gcongr; exact norm_add_le _ _
      _ = (1 / 4 : ℝ) * ‖T (halfFreq n) (halfFreq p)‖ +
          (1 / 4 : ℝ) * ‖T (halfFreq n) (-(halfFreq p))‖ +
          (1 / 4 : ℝ) * ‖T (-(halfFreq n)) (halfFreq p)‖ +
          (1 / 4 : ℝ) * ‖T (-(halfFreq n)) (-(halfFreq p))‖ := by
          simp only [norm_mul, norm_neg]; norm_num
      _ ≤ 4 * Real.sqrt (p : ℝ) * L1p := by linarith
  · -- `E_minor = (7/2) √p L1p + 1/4`: DC `1/4`, two `(±1, 0)` modes, six `(0/±1, ±1)` modes
    intro K indV
    let U : ZMod n → ZMod p → ℂ := fun α η =>
      ∑ k ∈ S_idx, (indV (projPointX G k) : ℂ) *
        (ZMod.stdAddChar (α * k) : ℂ) * (ZMod.stdAddChar (η * affPointY (k.val • G)) : ℂ)
    have hrew : ((∑ k ∈ S_idx, indV (projPointX G k) * W_minor k : ℝ) : ℂ) =
        (1 / 4 : ℂ) * ((∑ k ∈ S_idx, indV (projPointX G k) : ℝ) : ℂ) +
        ((-(1 / 8 : ℂ)) * U 1 0 + (-(1 / 8 : ℂ)) * U (-1) 0 +
         (-(1 / 8 : ℂ)) * U 0 1 + (-(1 / 8 : ℂ)) * U 0 (-1) +
         (1 / 16 : ℂ) * U 1 1 + (1 / 16 : ℂ) * U 1 (-1) +
         (1 / 16 : ℂ) * U (-1) 1 + (1 / 16 : ℂ) * U (-1) (-1)) := by
      dsimp only [U]
      rw [Complex.ofReal_sum, Complex.ofReal_sum]
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_ne : k ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hk).1).1
      have hy_ne : affPointY (k.val • G) ≠ 0 := (hgeom.2.2.1 k hk_ne).1
      have hk_pos : 1 ≤ k.val := Nat.pos_of_ne_zero (fun h0 => hk_ne ((ZMod.val_eq_zero k).mp h0))
      have hy_pos : 1 ≤ (affPointY (k.val • G)).val :=
        Nat.pos_of_ne_zero (fun h0 => hy_ne ((ZMod.val_eq_zero _).mp h0))
      have hmk := (sin_sq_le_sin_and_eCircle hk_pos k.val_lt).2.2
      have hmy := (sin_sq_le_sin_and_eCircle hy_pos (affPointY (k.val • G)).val_lt).2.2
      have hek1 : eCircle ((k.val : ℝ) / (n : ℝ)) = (ZMod.stdAddChar ((1 : ZMod n) * k) : ℂ) := by
        have hkZ : (1 : ZMod n) * k = (((k.val : ℕ) : ℤ) : ZMod n) := by simp
        rw [hkZ, ← eCircle_div_eq_stdAddChar]; simp
      have hek2 : eCircle (-(k.val : ℝ) / (n : ℝ)) = (ZMod.stdAddChar ((-1 : ZMod n) * k) : ℂ) := by
        have hkZ : (-1 : ZMod n) * k = ((-(k.val : ℤ) : ℤ) : ZMod n) := by simp
        rw [hkZ, ← eCircle_div_eq_stdAddChar]; simp
      have hey1 : eCircle (((affPointY (k.val • G)).val : ℝ) / (p : ℝ)) =
          (ZMod.stdAddChar ((1 : ZMod p) * affPointY (k.val • G)) : ℂ) := by
        have hyZ : (1 : ZMod p) * affPointY (k.val • G) =
            ((((affPointY (k.val • G)).val : ℕ) : ℤ) : ZMod p) := by simp
        rw [hyZ, ← eCircle_div_eq_stdAddChar]; simp
      have hey2 : eCircle (-((affPointY (k.val • G)).val : ℝ) / (p : ℝ)) =
          (ZMod.stdAddChar ((-1 : ZMod p) * affPointY (k.val • G)) : ℂ) := by
        have hyZ : (-1 : ZMod p) * affPointY (k.val • G) =
            ((-((affPointY (k.val • G)).val : ℤ) : ℤ) : ZMod p) := by simp
        rw [hyZ, ← eCircle_div_eq_stdAddChar]; simp
      simp only [W_minor, Complex.ofReal_mul]
      rw [hmk, hmy, hek1, hek2, hey1, hey2]
      simp only [zero_mul, AddChar.map_zero_eq_one, mul_one, one_mul]
      ring
    have hU0 : ∀ α : ZMod n, α ≠ 0 → ‖U α 0‖ ≤ 3 * Real.sqrt (p : ℝ) * L1p + 1 := fun α hα => by
      have h := cofactor_one_indV_elliptic_x_twist_le hp5 a b hΔ G hG_ne hnG hle hsq h2m hL1p K
        α 0 (Or.inl hα)
      rw [ite_eq_right (not_not.mpr rfl)] at h
      linarith
    have hU1 : ∀ α : ZMod n, ∀ η : ZMod p, η ≠ 0 → ‖U α η‖ ≤ 4 * Real.sqrt (p : ℝ) * L1p :=
      fun α η hη => by
        have h := cofactor_one_indV_elliptic_x_twist_le hp5 a b hΔ G hG_ne hnG hle hsq h2m hL1p K
          α η (Or.inr hη)
        rwa [ite_eq_left hη] at h
    set R_osc : ℂ :=
      (-(1 / 8 : ℂ)) * U 1 0 + (-(1 / 8 : ℂ)) * U (-1) 0 +
      (-(1 / 8 : ℂ)) * U 0 1 + (-(1 / 8 : ℂ)) * U 0 (-1) +
      (1 / 16 : ℂ) * U 1 1 + (1 / 16 : ℂ) * U 1 (-1) +
      (1 / 16 : ℂ) * U (-1) 1 + (1 / 16 : ℂ) * U (-1) (-1)
    have hR_le : ‖R_osc‖ ≤ (11 / 4 : ℝ) * Real.sqrt (p : ℝ) * L1p + 1 / 4 := by
      have h1 := hU0 1 h1n
      have h2 := hU0 (-1) hm1n
      have h3 := hU1 0 1 h1p
      have h4 := hU1 0 (-1) hm1p
      have h5 := hU1 1 1 h1p
      have h6 := hU1 1 (-1) hm1p
      have h7 := hU1 (-1) 1 h1p
      have h8 := hU1 (-1) (-1) hm1p
      have htri : ‖R_osc‖ ≤
          (1 / 8 : ℝ) * ‖U 1 0‖ + (1 / 8 : ℝ) * ‖U (-1) 0‖ +
          (1 / 8 : ℝ) * ‖U 0 1‖ + (1 / 8 : ℝ) * ‖U 0 (-1)‖ +
          (1 / 16 : ℝ) * ‖U 1 1‖ + (1 / 16 : ℝ) * ‖U 1 (-1)‖ +
          (1 / 16 : ℝ) * ‖U (-1) 1‖ + (1 / 16 : ℝ) * ‖U (-1) (-1)‖ := by
        dsimp only [R_osc]
        refine (norm_add_le _ _).trans (add_le_add ?_ (by rw [norm_mul]; norm_num))
        refine (norm_add_le _ _).trans (add_le_add ?_ (by rw [norm_mul]; norm_num))
        refine (norm_add_le _ _).trans (add_le_add ?_ (by rw [norm_mul]; norm_num))
        refine (norm_add_le _ _).trans (add_le_add ?_ (by rw [norm_mul]; norm_num))
        refine (norm_add_le _ _).trans (add_le_add ?_ (by rw [norm_mul, norm_neg]; norm_num))
        refine (norm_add_le _ _).trans (add_le_add ?_ (by rw [norm_mul, norm_neg]; norm_num))
        refine (norm_add_le _ _).trans (add_le_add
          (by rw [norm_mul, norm_neg]; norm_num) (by rw [norm_mul, norm_neg]; norm_num))
      linarith
    have hre := congrArg Complex.re hrew
    simp only [Complex.ofReal_re, Complex.add_re] at hre
    have hre0 : ((1 / 4 : ℂ) * ((∑ k ∈ S_idx, indV (projPointX G k) : ℝ) : ℂ)).re =
        (1 / 4 : ℝ) * ∑ k ∈ S_idx, indV (projPointX G k) := by
      rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hdc := cofactor_one_subspace_x_count_lb hp5 hn3 a b hΔ G hG_ne hnG hle hsq h2m hL1p K
    dsimp only at hdc
    have hR_re : -‖R_osc‖ ≤ R_osc.re := by linarith [neg_abs_le R_osc.re, Complex.abs_re_le_norm R_osc]
    rw [hre, hre0]
    change (1 / 4 : ℝ) * (2 ^ m : ℝ) / (2 ^ (Module.finrank (ZMod 2) K) : ℝ) -
        ((7 / 2) * Real.sqrt (p : ℝ) * L1p + 1 / 4) ≤
      (1 / 4 : ℝ) * ∑ k ∈ S_idx, indV (projPointX G k) + R_osc.re
    rw [mul_div_assoc]
    linarith

/-- Helper: subspace-indicator dual elliptic Walsh-twist bound on scalar inputs `k ∈ {0, 1}^m \ {0}`. -/
lemma cofactor_one_indV_elliptic_k_twist_le
    {p n m : ℕ} [hp : Fact p.Prime] [hn : Fact n.Prime] (hp5 : 5 ≤ p)
    (a b : ZMod p) (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (G : (shortWeierstrass a b).toAffine.Point) (hG_ne : G ≠ 0) (hnG : n • G = 0)
    (hle : p + 1 ≤ 2 * n) (hsq : 4 * p < (2 * n - (p + 1)) ^ 2)
    (h2m : 2 ^ m < n) {L1n : ℝ} (hL1n : ∀ u : Fin m → Bool,
      (n : ℝ)⁻¹ * ∑ α : Fin n, ‖walshRieszSum u ((α.val : ℝ) / (n : ℝ))‖ ≤ L1n)
    (K : Submodule (ZMod 2) (Fin m → ZMod 2))
    {ξ : ZMod p} (hξ : ξ ≠ 0) :
    let indV : (Fin m → Bool) → ℝ := fun x =>
      ((Fintype.card K : ℕ) : ℝ)⁻¹ * ∑ w : K, z2SignR (bitInner (vecToBool w.1) x)
    ‖∑ k ∈ (Finset.univ : Finset (Fin m → Bool)).erase (fun _ => false),
        (indV k : ℂ) * (ZMod.stdAddChar (ξ * affPointX (bitDecode k • G)) : ℂ)‖ ≤
      3 * Real.sqrt (p : ℝ) * L1n := by
  intro indV
  have hKpos : (0 : ℝ) < (Fintype.card K : ℕ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨0, K.zero_mem⟩⟩)
  have hexp :
      (∑ k ∈ (Finset.univ : Finset (Fin m → Bool)).erase (fun _ => false),
          (indV k : ℂ) * (ZMod.stdAddChar (ξ * affPointX (bitDecode k • G)) : ℂ)) =
      (((Fintype.card K : ℕ) : ℝ)⁻¹ : ℂ) *
        ∑ w : K, ∑ k ∈ (Finset.univ : Finset (Fin m → Bool)).erase (fun _ => false),
          (z2SignR (bitInner (vecToBool w.1) k) : ℂ) *
            (ZMod.stdAddChar (ξ * affPointX (bitDecode k • G)) : ℂ) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [indV]; push_cast
    rw [mul_assoc (((Fintype.card K : ℕ) : ℂ)⁻¹)]
    congr 1
    rw [Finset.sum_mul]
  rw [hexp, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hKpos.le]
  calc ((Fintype.card K : ℕ) : ℝ)⁻¹ * ‖∑ w : K, _‖
      ≤ ((Fintype.card K : ℕ) : ℝ)⁻¹ * ∑ w : K, ‖∑ k ∈ (Finset.univ : Finset (Fin m → Bool)).erase (fun _ => false),
          (z2SignR (bitInner (vecToBool w.1) k) : ℂ) *
            (ZMod.stdAddChar (ξ * affPointX (bitDecode k • G)) : ℂ)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ ((Fintype.card K : ℕ) : ℝ)⁻¹ * ∑ _w : K, (3 * Real.sqrt (p : ℝ) * L1n) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ =>
          cofactor_one_elliptic_walsh_k_twist_le hp5 a b hΔ G hG_ne hnG hle hsq h2m hL1n hξ
            (vecToBool w.1)) (by positivity)
    _ = 3 * Real.sqrt (p : ℝ) * L1n := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp

lemma sum_indV_erase_zero {m : ℕ} (K : Submodule (ZMod 2) (Fin m → ZMod 2)) :
    let indV : (Fin m → Bool) → ℝ := fun x =>
      ((Fintype.card K : ℕ) : ℝ)⁻¹ * ∑ w : K, z2SignR (bitInner (vecToBool w.1) x)
    ∑ k ∈ (Finset.univ : Finset (Fin m → Bool)).erase (fun _ => false), indV k =
      (2 ^ m : ℝ) / (2 ^ (Module.finrank (ZMod 2) K) : ℝ) - 1 := by
  intro indV
  have hKpos : (0 : ℝ) < (Fintype.card K : ℕ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨0, K.zero_mem⟩⟩)
  have h0 : indV (fun _ => false) = 1 := by
    dsimp only [indV]
    have hb : ∀ w : K, bitInner (vecToBool w.1) (fun _ => false) = 0 := fun w => by
      simp [bitInner, boolToZ2]
    simp_rw [hb, z2SignR_zero]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    field_simp
  have htot := sum_linearSubspace_indicator_eq K
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (fun _ : Fin m => false))] at htot
  change indV (fun _ => false) + ∑ k ∈ (Finset.univ : Finset (Fin m → Bool)).erase (fun _ => false), indV k = _ at htot
  linarith

/-- Universal Scalar Multiplication LSB `k ↦ x_0(kG)` arbitrary-depth `MC` floor:
`2^m ≤ 2^{C.mcSize} * (9 √p L1n + 1)` (zero log factor via `sineMask` + `sin²` minorant)! -/
theorem cofactor_one_smul_x_lsb_mc_bound
    {p n m : ℕ} [hp : Fact p.Prime] [hn : Fact n.Prime] (hp5 : 5 ≤ p)
    (a b : ZMod p) (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (G : (shortWeierstrass a b).toAffine.Point) (hG_ne : G ≠ 0) (hnG : n • G = 0)
    (hle : p + 1 ≤ 2 * n) (hsq : 4 * p < (2 * n - (p + 1)) ^ 2)
    (h2m : 2 ^ m < n) {L1n : ℝ} (hL1n_nn : 0 ≤ L1n) (hL1n : ∀ u : Fin m → Bool,
      (n : ℝ)⁻¹ * ∑ α : Fin n, ‖walshRieszSum u ((α.val : ℝ) / (n : ℝ))‖ ≤ L1n)
    (C : MCCircuit m 1)
    (hC : ∀ k : Fin m → Bool, k ≠ (fun _ => false) →
      C.eval k ⟨0, Nat.zero_lt_one⟩ = decide ((affPointX (bitDecode k • G)).val % 2 = 1)) :
    (2 ^ m : ℝ) ≤ (2 ^ C.mcSize : ℝ) * (9 * Real.sqrt (p : ℝ) * L1n + 1) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : NeZero n := ⟨hn.out.ne_zero⟩
  have hp_odd : Odd p := hp.out.odd_of_ne_two (by omega)
  have hhp_ne : halfFreq p ≠ 0 := halfFreq_ne_zero (by omega)
  have hmhp_ne : -(halfFreq p) ≠ 0 := neg_halfFreq_ne_zero (by omega)
  have h1p : (1 : ZMod p) ≠ 0 := one_ne_zero
  have hm1p : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  let S_idx : Finset (Fin m → Bool) := (Finset.univ : Finset (Fin m → Bool)).erase (fun _ => false)
  let W_agree : (Fin m → Bool) → ℝ := fun k => sineMask p (affPointX (bitDecode k • G))
  let W_minor : (Fin m → Bool) → ℝ := fun k =>
    (Real.sin (Real.pi * ((affPointX (bitDecode k • G)).val : ℝ) / (p : ℝ))) ^ 2
  have hbase := mc_lower_of_weighted_minorant S_idx id C W_agree W_minor
    (1 / 2) (3 * Real.sqrt (p : ℝ) * L1n) ((3 / 2) * Real.sqrt (p : ℝ) * L1n + 1 / 2)
    (by positivity) ?_ ?_ ?_
  · linarith
  · intro k hk
    have hk_ne : k ≠ fun _ => false := (Finset.mem_erase.mp hk).1
    dsimp only [id_eq, W_agree, W_minor]
    rw [hC k hk_ne]
    set x := affPointX (bitDecode k • G)
    have hsgn : z2SignR (boolToZ2 (decide (x.val % 2 = 1))) =
        if x.val % 2 = 0 then (1 : ℝ) else -1 := by
      by_cases h0 : x.val % 2 = 0
      · simp [h0, boolToZ2, z2SignR_zero]
      · have heq1 : x.val % 2 = 1 := by omega
        simp [heq1, boolToZ2, z2SignR_one]
    rw [hsgn, mul_comm (if x.val % 2 = 0 then (1 : ℝ) else -1), sineMask_mul_lsb_eq_sin hp_odd x]
    rcases Nat.eq_zero_or_pos x.val with hx0 | hxpos
    · simp [hx0]
    · exact (sin_sq_le_sin_and_eCircle hxpos x.val_lt).1
  · intro u
    dsimp only [id_eq]
    set X1 : ℂ := ∑ k ∈ S_idx, (z2SignR (bitInner u k) : ℂ) *
      (ZMod.stdAddChar (halfFreq p * affPointX (bitDecode k • G)) : ℂ)
    set X2 : ℂ := ∑ k ∈ S_idx, (z2SignR (bitInner u k) : ℂ) *
      (ZMod.stdAddChar (-(halfFreq p) * affPointX (bitDecode k • G)) : ℂ)
    have hrew : ((∑ k ∈ S_idx, z2SignR (bitInner u k) * W_agree k : ℝ) : ℂ) =
        (Complex.I / 2) * X1 + (-(Complex.I / 2)) * X2 := by
      dsimp only [X1, X2]
      rw [Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [W_agree, Complex.ofReal_mul, sineMask_eq_stdAddChar]
      ring
    have hnorm : |∑ k ∈ S_idx, z2SignR (bitInner u k) * W_agree k| =
        ‖((∑ k ∈ S_idx, z2SignR (bitInner u k) * W_agree k : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm, hrew]
    have hb1 : ‖X1‖ ≤ 3 * Real.sqrt (p : ℝ) * L1n :=
      cofactor_one_elliptic_walsh_k_twist_le hp5 a b hΔ G hG_ne hnG hle hsq h2m hL1n hhp_ne u
    have hb2 : ‖X2‖ ≤ 3 * Real.sqrt (p : ℝ) * L1n :=
      cofactor_one_elliptic_walsh_k_twist_le hp5 a b hΔ G hG_ne hnG hle hsq h2m hL1n hmhp_ne u
    calc ‖(Complex.I / 2) * X1 + (-(Complex.I / 2)) * X2‖
        ≤ ‖(Complex.I / 2) * X1‖ + ‖(-(Complex.I / 2)) * X2‖ := norm_add_le _ _
      _ = (1 / 2 : ℝ) * ‖X1‖ + (1 / 2 : ℝ) * ‖X2‖ := by
          simp only [norm_mul, norm_neg, norm_div, Complex.norm_I, Complex.norm_ofNat]
      _ ≤ 3 * Real.sqrt (p : ℝ) * L1n := by linarith
  · intro K indV
    dsimp only [id_eq]
    set U1 : ℂ := ∑ k ∈ S_idx, (indV k : ℂ) *
      (ZMod.stdAddChar ((1 : ZMod p) * affPointX (bitDecode k • G)) : ℂ)
    set U2 : ℂ := ∑ k ∈ S_idx, (indV k : ℂ) *
      (ZMod.stdAddChar ((-1 : ZMod p) * affPointX (bitDecode k • G)) : ℂ)
    have hrew : ((∑ k ∈ S_idx, indV k * W_minor k : ℝ) : ℂ) =
        (1 / 2 : ℂ) * ((∑ k ∈ S_idx, indV k : ℝ) : ℂ) +
        ((-(1 / 4 : ℂ)) * U1 + (-(1 / 4 : ℂ)) * U2) := by
      dsimp only [U1, U2]
      rw [Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      set x := affPointX (bitDecode k • G)
      have hsq_eq : (((Real.sin (Real.pi * (x.val : ℝ) / (p : ℝ))) ^ 2 : ℝ) : ℂ) =
          (1 / 2 : ℂ) - (1 / 4 : ℂ) * (ZMod.stdAddChar ((1 : ZMod p) * x) : ℂ) -
            (1 / 4 : ℂ) * (ZMod.stdAddChar ((-1 : ZMod p) * x) : ℂ) := by
        have hx1 : eCircle ((x.val : ℝ) / (p : ℝ)) = (ZMod.stdAddChar ((1 : ZMod p) * x) : ℂ) := by
          have hxZ : (1 : ZMod p) * x = (((x.val : ℕ) : ℤ) : ZMod p) := by simp
          rw [hxZ, ← eCircle_div_eq_stdAddChar]; simp
        have hx2 : eCircle (-(x.val : ℝ) / (p : ℝ)) = (ZMod.stdAddChar ((-1 : ZMod p) * x) : ℂ) := by
          have hxZ : (-1 : ZMod p) * x = ((-(x.val : ℤ) : ℤ) : ZMod p) := by simp
          rw [hxZ, ← eCircle_div_eq_stdAddChar]; simp
        rcases Nat.eq_zero_or_pos x.val with hx0 | hxpos
        · have hxZ0 : x = 0 := (ZMod.val_eq_zero x).mp hx0
          simp [hxZ0]; norm_num
        · rw [← hx1, ← hx2]; exact (sin_sq_le_sin_and_eCircle hxpos x.val_lt).2.2
      simp only [W_minor, Complex.ofReal_mul]
      rw [hsq_eq]; ring
    have hb1 : ‖U1‖ ≤ 3 * Real.sqrt (p : ℝ) * L1n :=
      cofactor_one_indV_elliptic_k_twist_le hp5 a b hΔ G hG_ne hnG hle hsq h2m hL1n K h1p
    have hb2 : ‖U2‖ ≤ 3 * Real.sqrt (p : ℝ) * L1n :=
      cofactor_one_indV_elliptic_k_twist_le hp5 a b hΔ G hG_ne hnG hle hsq h2m hL1n K hm1p
    set R_osc : ℂ := (-(1 / 4 : ℂ)) * U1 + (-(1 / 4 : ℂ)) * U2
    have hR_le : ‖R_osc‖ ≤ (3 / 2 : ℝ) * Real.sqrt (p : ℝ) * L1n := by
      calc ‖R_osc‖ ≤ ‖(-(1 / 4 : ℂ)) * U1‖ + ‖(-(1 / 4 : ℂ)) * U2‖ := norm_add_le _ _
        _ = (1 / 4 : ℝ) * ‖U1‖ + (1 / 4 : ℝ) * ‖U2‖ := by
            simp only [norm_mul, norm_neg, norm_div, norm_one, Complex.norm_ofNat]
        _ ≤ (3 / 2 : ℝ) * Real.sqrt (p : ℝ) * L1n := by linarith
    have hre := congrArg Complex.re hrew
    simp only [Complex.ofReal_re, Complex.add_re] at hre
    have hre0 : ((1 / 2 : ℂ) * ((∑ k ∈ S_idx, indV k : ℝ) : ℂ)).re =
        (1 / 2 : ℝ) * ∑ k ∈ S_idx, indV k := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hdc := sum_indV_erase_zero K
    dsimp only at hdc
    have hR_re : -‖R_osc‖ ≤ R_osc.re := by linarith [neg_abs_le R_osc.re, Complex.abs_re_le_norm R_osc]
    change (1 / 2 : ℝ) * (2 ^ m : ℝ) / (2 ^ (Module.finrank (ZMod 2) K) : ℝ) -
        ((3 / 2) * Real.sqrt (p : ℝ) * L1n + 1 / 2) ≤ ∑ k ∈ S_idx, indV k * W_minor k
    rw [hre, hre0, hdc, mul_div_assoc]
    linarith

/-- Universal Scalar Multiplication MSB `k ↦ x_m(kG)` (`2^m < p < 2^{m+1}`) arbitrary-depth `MC` floor:
`2^m ≤ 2^{C.mcSize} * (9 √p L1n + 1 + 8 * (2^{m+1} - p))` (zero log factor via `sin(2π x / p)`!). -/
theorem cofactor_one_smul_x_msb_mc_bound
    {p n m : ℕ} [hp : Fact p.Prime] [hn : Fact n.Prime] (hp5 : 5 ≤ p) (hn3 : 3 ≤ n)
    (a b : ZMod p) (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (G : (shortWeierstrass a b).toAffine.Point) (hG_ne : G ≠ 0) (hnG : n • G = 0)
    (hle : p + 1 ≤ 2 * n) (hsq : 4 * p < (2 * n - (p + 1)) ^ 2)
    (hp2m1 : p < 2 ^ (m + 1)) (h2mn : 2 ^ m < n)
    {L1n : ℝ} (hL1n_nn : 0 ≤ L1n) (hL1n : ∀ u : Fin m → Bool,
      (n : ℝ)⁻¹ * ∑ α : Fin n, ‖walshRieszSum u ((α.val : ℝ) / (n : ℝ))‖ ≤ L1n)
    (C : MCCircuit m 1)
    (hC : ∀ k : Fin m → Bool, k ≠ (fun _ => false) →
      C.eval k ⟨0, Nat.zero_lt_one⟩ = decide (((affPointX (bitDecode k • G)).val / 2 ^ m) % 2 = 1)) :
    (2 ^ m : ℝ) ≤ (2 ^ C.mcSize : ℝ) *
      (9 * Real.sqrt (p : ℝ) * L1n + 1 + 8 * ((2 ^ (m + 1) - p : ℕ) : ℝ)) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : NeZero n := ⟨hn.out.ne_zero⟩
  have h1p : (1 : ZMod p) ≠ 0 := one_ne_zero
  have hm1p : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have h2p : (2 : ZMod p) ≠ 0 := by
    intro h0; have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h0); omega
  have hm2p : (-2 : ZMod p) ≠ 0 := neg_ne_zero.mpr h2p
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  let S_idx : Finset (Fin m → Bool) := (Finset.univ : Finset (Fin m → Bool)).erase (fun _ => false)
  let W_agree : (Fin m → Bool) → ℝ := fun k =>
    Real.sin (2 * Real.pi * ((affPointX (bitDecode k • G)).val : ℝ) / (p : ℝ))
  let W_bad : (Fin m → Bool) → ℝ := fun k =>
    if p ≤ 2 * (affPointX (bitDecode k • G)).val ∧ (affPointX (bitDecode k • G)).val < 2 ^ m
    then 2 else 0
  let W_minor : (Fin m → Bool) → ℝ := fun k => (W_agree k) ^ 2 - W_bad k
  have hbase := mc_lower_of_weighted_minorant S_idx id C W_agree W_minor
    (1 / 2) (3 * Real.sqrt (p : ℝ) * L1n)
    ((3 / 2) * Real.sqrt (p : ℝ) * L1n + 1 / 2 + 4 * ((2 ^ (m + 1) - p : ℕ) : ℝ))
    (by positivity) ?_ ?_ ?_
  · linarith
  · intro k hk
    have hk_ne : k ≠ fun _ => false := (Finset.mem_erase.mp hk).1
    dsimp only [id_eq, W_minor, W_agree, W_bad]
    rw [hC k hk_ne]
    set x := (affPointX (bitDecode k • G)).val
    have hx_lt : x < p := (affPointX (bitDecode k • G)).val_lt
    set θ : ℝ := 2 * Real.pi * (x : ℝ) / (p : ℝ)
    by_cases hbad : p ≤ 2 * x ∧ x < 2 ^ m
    · rw [ite_eq_left hbad]
      have hs1 : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
      have hpm : z2SignR (boolToZ2 (decide ((x / 2 ^ m) % 2 = 1))) = 1 ∨
          z2SignR (boolToZ2 (decide ((x / 2 ^ m) % 2 = 1))) = -1 := by
        rcases Track25.z2_eq_zero_or_one (boolToZ2 (decide ((x / 2 ^ m) % 2 = 1))) with h0 | h1
        · left; rw [h0, z2SignR_zero]
        · right; rw [h1, z2SignR_one]
      have hsq1 : (Real.sin θ) ^ 2 ≤ 1 := by nlinarith [abs_le.mp hs1]
      rcases hpm with h | h <;> rw [h] <;> nlinarith [abs_le.mp hs1]
    · rw [ite_eq_right hbad, sub_zero]
      by_cases hlow : 2 * x < p
      · have hlt2m : x < 2 ^ m := by omega
        have hdiv0 : x / 2 ^ m = 0 := Nat.div_eq_of_lt hlt2m
        simp only [hdiv0, Nat.zero_mod, zero_ne_one, decide_false, boolToZ2, z2SignR_zero, one_mul]
        have hθ_nn : 0 ≤ θ := by dsimp [θ]; positivity
        have hθ_le : θ ≤ Real.pi := by
          dsimp [θ]; rw [div_le_iff₀ hp_pos]
          have : 2 * (x : ℝ) ≤ (p : ℝ) := by exact_mod_cast hlow.le
          nlinarith [Real.pi_pos]
        have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ_nn hθ_le
        have hsin_le : Real.sin θ ≤ 1 := Real.sin_le_one θ
        nlinarith
      · have hge2m : 2 ^ m ≤ x := by omega
        have hlt2m1 : x < 2 ^ (m + 1) := lt_trans hx_lt hp2m1
        have hdiv1 : x / 2 ^ m = 1 := by
          have : 1 * 2 ^ m ≤ x ∧ x < 2 * 2 ^ m := by rw [pow_succ'] at hlt2m1; omega
          exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by positivity)).mpr this.2))
            ((Nat.le_div_iff_mul_le (by positivity)).mpr this.1)
        simp only [hdiv1, Nat.one_mod, decide_true, boolToZ2, z2SignR_one]
        have hθ_ge : Real.pi ≤ θ := by
          dsimp [θ]; rw [le_div_iff₀ hp_pos]
          have : (p : ℝ) ≤ 2 * (x : ℝ) := by exact_mod_cast (by omega : p ≤ 2 * x)
          nlinarith [Real.pi_pos]
        have hθ_le : θ ≤ 2 * Real.pi := by
          dsimp [θ]; rw [div_le_iff₀ hp_pos]
          have : (x : ℝ) ≤ (p : ℝ) := by exact_mod_cast hx_lt.le
          nlinarith [Real.pi_pos]
        have hsin_np : Real.sin θ ≤ 0 := by
          rw [show θ = (θ - Real.pi) + Real.pi by ring, Real.sin_add_pi]
          linarith [Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ θ - Real.pi)
            (by linarith : θ - Real.pi ≤ Real.pi)]
        have hsin_ge : -1 ≤ Real.sin θ := Real.neg_one_le_sin θ
        nlinarith
  · intro u
    set X1 : ℂ := ∑ k ∈ S_idx, (z2SignR (bitInner u k) : ℂ) *
      (ZMod.stdAddChar ((1 : ZMod p) * affPointX (bitDecode k • G)) : ℂ)
    set X2 : ℂ := ∑ k ∈ S_idx, (z2SignR (bitInner u k) : ℂ) *
      (ZMod.stdAddChar ((-1 : ZMod p) * affPointX (bitDecode k • G)) : ℂ)
    have hrew : ((∑ k ∈ S_idx, z2SignR (bitInner u k) * W_agree k : ℝ) : ℂ) =
        (-(Complex.I / 2)) * X1 + (Complex.I / 2) * X2 := by
      dsimp only [X1, X2]
      rw [Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      set x := affPointX (bitDecode k • G)
      set θ : ℝ := 2 * Real.pi * (x.val : ℝ) / (p : ℝ)
      have he1 : (ZMod.stdAddChar ((1 : ZMod p) * x) : ℂ) = Complex.exp ((θ : ℂ) * Complex.I) := by
        have hxZ : (1 : ZMod p) * x = (((x.val : ℕ) : ℤ) : ZMod p) := by simp
        rw [hxZ, ← eCircle_div_eq_stdAddChar]; unfold eCircle; congr 1; dsimp [θ]; push_cast; ring
      have he2 : (ZMod.stdAddChar ((-1 : ZMod p) * x) : ℂ) = Complex.exp ((-(θ : ℝ) : ℂ) * Complex.I) := by
        have hxZ : (-1 : ZMod p) * x = ((-(x.val : ℤ) : ℤ) : ZMod p) := by simp
        rw [hxZ, ← eCircle_div_eq_stdAddChar]; unfold eCircle; congr 1; dsimp [θ]; push_cast; ring
      have hsinC : ((Real.sin θ : ℝ) : ℂ) =
          (-(Complex.I / 2)) * (ZMod.stdAddChar ((1 : ZMod p) * x) : ℂ) +
          (Complex.I / 2) * (ZMod.stdAddChar ((-1 : ZMod p) * x) : ℂ) := by
        rw [he1, he2, Complex.exp_mul_I, Complex.exp_mul_I]
        simp only [Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_sin]
        linear_combination (Real.sin θ : ℂ) * Complex.I_sq
      simp only [W_agree, Complex.ofReal_mul]
      change (z2SignR (bitInner u k) : ℂ) * ((Real.sin θ : ℝ) : ℂ) = _
      rw [hsinC]; ring
    have hnorm : |∑ k ∈ S_idx, z2SignR (bitInner u k) * W_agree k| =
        ‖((∑ k ∈ S_idx, z2SignR (bitInner u k) * W_agree k : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    dsimp only [id_eq]
    rw [hnorm, hrew]
    have hb1 : ‖X1‖ ≤ 3 * Real.sqrt (p : ℝ) * L1n :=
      cofactor_one_elliptic_walsh_k_twist_le hp5 a b hΔ G hG_ne hnG hle hsq h2mn hL1n h1p u
    have hb2 : ‖X2‖ ≤ 3 * Real.sqrt (p : ℝ) * L1n :=
      cofactor_one_elliptic_walsh_k_twist_le hp5 a b hΔ G hG_ne hnG hle hsq h2mn hL1n hm1p u
    calc ‖(-(Complex.I / 2)) * X1 + (Complex.I / 2) * X2‖
        ≤ ‖(-(Complex.I / 2)) * X1‖ + ‖(Complex.I / 2) * X2‖ := norm_add_le _ _
      _ = (1 / 2 : ℝ) * ‖X1‖ + (1 / 2 : ℝ) * ‖X2‖ := by
          simp only [norm_mul, norm_neg, norm_div, Complex.norm_I, Complex.norm_ofNat]
      _ ≤ 3 * Real.sqrt (p : ℝ) * L1n := by linarith
  · intro K indV
    dsimp only [id_eq]
    have hind_le : ∀ k, indV k ≤ 1 := fun k => by
      dsimp only [indV]; rw [linearSubspace_indicator K k]; split_ifs <;> norm_num
    have hind_nn : ∀ k, 0 ≤ indV k := fun k => by
      dsimp only [indV]; rw [linearSubspace_indicator K k]; split_ifs <;> norm_num
    have hsplit : ∑ k ∈ S_idx, indV k * W_minor k =
        (∑ k ∈ S_idx, indV k * (W_agree k) ^ 2) - (∑ k ∈ S_idx, indV k * W_bad k) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ => by dsimp [W_minor]; ring
    -- Bound the tiny bad-interval sum `∑ indV k * W_bad k ≤ 4 * (2^{m+1} - p)`
    have hbad_le : ∑ k ∈ S_idx, indV k * W_bad k ≤ 4 * ((2 ^ (m + 1) - p : ℕ) : ℝ) := by
      let fbad : ZMod p → ℂ := fun x =>
        if p ≤ 2 * x.val ∧ x.val < 2 ^ m then (2 : ℂ) else 0
      have hbad_nn : ∀ k, 0 ≤ W_bad k := fun k => by dsimp [W_bad]; split_ifs <;> norm_num
      have hstep1 : ∑ k ∈ S_idx, indV k * W_bad k ≤ ∑ k ∈ S_idx, W_bad k :=
        Finset.sum_le_sum fun k _ => by nlinarith [hind_le k, hbad_nn k]
      have hstep2 : ∑ k ∈ S_idx, W_bad k ≤
          ∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
            (if p ≤ 2 * (affPointX (k.val • G)).val ∧ (affPointX (k.val • G)).val < 2 ^ m then (2 : ℝ) else 0) := by
        let g : (Fin m → Bool) → ZMod n := fun k => (bitDecode k : ZMod n)
        have hmaps : ∀ k ∈ S_idx, g k ∈ (Finset.univ : Finset (ZMod n)).erase 0 := by
          intro k hk
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
          have hk_ne : k ≠ fun _ => false := (Finset.mem_erase.mp hk).1
          have h0 : bitDecode (fun _ : Fin m => false) = 0 := by simp [bitDecode]
          have hbd_ne : bitDecode k ≠ 0 := fun h => hk_ne (bitDecode_injective (h.trans h0.symm))
          intro hcast
          have hdvd := (ZMod.natCast_eq_zero_iff (bitDecode k) n).mp hcast
          have := Nat.le_of_dvd (Nat.pos_of_ne_zero hbd_ne) hdvd
          have := lt_trans (bitDecode_lt_two_pow k) h2mn
          omega
        have hinj : ∀ k₁ ∈ S_idx, ∀ k₂ ∈ S_idx, g k₁ = g k₂ → k₁ = k₂ := by
          intro k₁ _ k₂ _ heq
          have h1 := ZMod.val_natCast_of_lt (lt_trans (bitDecode_lt_two_pow k₁) h2mn)
          have h2 := ZMod.val_natCast_of_lt (lt_trans (bitDecode_lt_two_pow k₂) h2mn)
          exact bitDecode_injective (by rw [← h1, ← h2]; exact congrArg ZMod.val heq)
        have hsum_img : ∑ k ∈ S_idx, W_bad k =
            ∑ k ∈ S_idx.image g,
              (if p ≤ 2 * (affPointX (k.val • G)).val ∧ (affPointX (k.val • G)).val < 2 ^ m then (2 : ℝ) else 0) := by
          rw [Finset.sum_image hinj]
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only [W_bad, g]
          rw [ZMod.val_natCast_of_lt (lt_trans (bitDecode_lt_two_pow k) h2mn)]
        rw [hsum_img]
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
          (fun _ _ _ => by split_ifs <;> norm_num)
      have hgeom := (cofactor_one_geometry hp5 hn3 a b hΔ G hG_ne hnG hle hsq).2.2.2 fbad
      have hgeom_re := congrArg Complex.re hgeom
      have hLHS_re : (∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0, fbad (affPointX (k.val • G))).re =
          ∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0,
            (if p ≤ 2 * (affPointX (k.val • G)).val ∧ (affPointX (k.val • G)).val < 2 ^ m then (2 : ℝ) else 0) := by
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ => by dsimp [fbad]; split_ifs <;> simp
      have hRHS_re : (∑ x : ZMod p, (1 + (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℂ)) * fbad x).re ≤
          4 * ((2 ^ (m + 1) - p : ℕ) : ℝ) := by
        rw [Complex.re_sum]
        have hterm : ∀ x : ZMod p,
            ((1 + (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℂ)) * fbad x).re ≤
            if p ≤ 2 * x.val ∧ x.val < 2 ^ m then (4 : ℝ) else 0 := by
          intro x
          have hqle : (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℝ) ≤ 1 := by
            rcases (cofactor_one_geometry hp5 hn3 a b hΔ G hG_ne hnG hle hsq).2.1 x with h | h <;> linarith
          dsimp only [fbad]
          split_ifs
          · rw [show (1 + (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℂ)) * 2 =
                (((1 + (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℝ)) * 2 : ℝ) : ℂ) by push_cast; ring,
              Complex.ofReal_re]
            linarith
          · simp
        calc ∑ x : ZMod p, ((1 + (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℂ)) * fbad x).re
            ≤ ∑ x : ZMod p, (if p ≤ 2 * x.val ∧ x.val < 2 ^ m then (4 : ℝ) else 0) :=
              Finset.sum_le_sum fun x _ => hterm x
          _ = 4 * ((Finset.univ.filter (fun x : ZMod p => p ≤ 2 * x.val ∧ x.val < 2 ^ m)).card : ℝ) := by
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ 4 * ((2 ^ (m + 1) - p : ℕ) : ℝ) := by
              gcongr
              have hcard_le : (Finset.univ.filter (fun x : ZMod p => p ≤ 2 * x.val ∧ x.val < 2 ^ m)).card ≤
                  2 ^ (m + 1) - p := by
                have hinj : (Finset.univ.filter (fun x : ZMod p => p ≤ 2 * x.val ∧ x.val < 2 ^ m)).card ≤
                    (Finset.Ico (p / 2) (2 ^ m)).card := by
                  refine Finset.card_le_card_of_injOn ZMod.val ?_ ?_
                  · intro x hx
                    have h := (Finset.mem_filter.mp hx).2
                    exact Finset.mem_Ico.mpr ⟨by omega, h.2⟩
                  · intro x₁ _ x₂ _ hv; exact ZMod.val_injective p hv
                rw [Nat.card_Ico] at hinj
                have : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
                omega
              exact_mod_cast hcard_le
      linarith
    -- Main `sin²(2π x / p) = 1/2 - (1/4)(ψ_p(2x) + ψ_p(-2x))` bound
    have hrew : ((∑ k ∈ S_idx, indV k * (W_agree k) ^ 2 : ℝ) : ℂ) =
        (1 / 2 : ℂ) * ((∑ k ∈ S_idx, indV k : ℝ) : ℂ) +
        ((-(1 / 4 : ℂ)) * (∑ k ∈ S_idx, (indV k : ℂ) *
            (ZMod.stdAddChar ((2 : ZMod p) * affPointX (bitDecode k • G)) : ℂ)) +
         (-(1 / 4 : ℂ)) * (∑ k ∈ S_idx, (indV k : ℂ) *
            (ZMod.stdAddChar ((-2 : ZMod p) * affPointX (bitDecode k • G)) : ℂ))) := by
      rw [Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      set x := affPointX (bitDecode k • G)
      set θ : ℝ := 2 * Real.pi * (x.val : ℝ) / (p : ℝ)
      have he1 : (ZMod.stdAddChar ((2 : ZMod p) * x) : ℂ) = Complex.exp ((2 * θ : ℝ) * Complex.I) := by
        have hxZ : (2 : ZMod p) * x = (((2 * x.val : ℕ) : ℤ) : ZMod p) := by
          rw [Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
        rw [hxZ, ← eCircle_div_eq_stdAddChar]; unfold eCircle; congr 1; dsimp [θ]; push_cast; ring
      have he2 : (ZMod.stdAddChar ((-2 : ZMod p) * x) : ℂ) = Complex.exp ((-(2 * θ) : ℝ) * Complex.I) := by
        have hxZ : (-2 : ZMod p) * x = ((-((2 * x.val : ℕ) : ℤ) : ℤ) : ZMod p) := by
          rw [Int.cast_neg, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]; ring
        rw [hxZ, ← eCircle_div_eq_stdAddChar]; unfold eCircle; congr 1; dsimp [θ]; push_cast; ring
      have hsqC : (((Real.sin θ) ^ 2 : ℝ) : ℂ) =
          (1 / 2 : ℂ) - (1 / 4 : ℂ) * (ZMod.stdAddChar ((2 : ZMod p) * x) : ℂ) -
            (1 / 4 : ℂ) * (ZMod.stdAddChar ((-2 : ZMod p) * x) : ℂ) := by
        rw [he1, he2, Complex.exp_mul_I, Complex.exp_mul_I]
        simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos]
        have hcos2 : Real.cos (2 * θ) = 1 - 2 * (Real.sin θ) ^ 2 := by
          linarith [Real.cos_two_mul' θ, Real.cos_sq_add_sin_sq θ]
        have hcos2C : ((Real.cos (2 * θ) : ℝ) : ℂ) = 1 - 2 * ((Real.sin θ : ℝ) : ℂ) ^ 2 := by
          rw [hcos2]; push_cast; ring
        rw [hcos2C]; push_cast; ring
      simp only [W_agree, Complex.ofReal_mul]
      change (indV k : ℂ) * (((Real.sin θ) ^ 2 : ℝ) : ℂ) = _
      rw [hsqC]; ring
    have hb1 := cofactor_one_indV_elliptic_k_twist_le hp5 a b hΔ G hG_ne hnG hle hsq h2mn hL1n K h2p
    have hb2 := cofactor_one_indV_elliptic_k_twist_le hp5 a b hΔ G hG_ne hnG hle hsq h2mn hL1n K hm2p
    set U1 : ℂ := ∑ k ∈ S_idx, (indV k : ℂ) *
      (ZMod.stdAddChar ((2 : ZMod p) * affPointX (bitDecode k • G)) : ℂ)
    set U2 : ℂ := ∑ k ∈ S_idx, (indV k : ℂ) *
      (ZMod.stdAddChar ((-2 : ZMod p) * affPointX (bitDecode k • G)) : ℂ)
    set R_osc : ℂ := (-(1 / 4 : ℂ)) * U1 + (-(1 / 4 : ℂ)) * U2
    have hb1' : ‖U1‖ ≤ 3 * Real.sqrt (p : ℝ) * L1n := hb1
    have hb2' : ‖U2‖ ≤ 3 * Real.sqrt (p : ℝ) * L1n := hb2
    have hR_le : ‖R_osc‖ ≤ (3 / 2 : ℝ) * Real.sqrt (p : ℝ) * L1n := by
      calc ‖R_osc‖ ≤ ‖(-(1 / 4 : ℂ)) * U1‖ + ‖(-(1 / 4 : ℂ)) * U2‖ := norm_add_le _ _
        _ = (1 / 4 : ℝ) * ‖U1‖ + (1 / 4 : ℝ) * ‖U2‖ := by
            simp only [norm_mul, norm_neg, norm_div, norm_one, Complex.norm_ofNat]
        _ ≤ (3 / 2 : ℝ) * Real.sqrt (p : ℝ) * L1n := by linarith
    have hre := congrArg Complex.re hrew
    simp only [Complex.ofReal_re, Complex.add_re] at hre
    have hre0 : ((1 / 2 : ℂ) * ((∑ k ∈ S_idx, indV k : ℝ) : ℂ)).re =
        (1 / 2 : ℝ) * ∑ k ∈ S_idx, indV k := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hdc := sum_indV_erase_zero K
    dsimp only at hdc
    have hR_re : -‖R_osc‖ ≤ R_osc.re := by linarith [neg_abs_le R_osc.re, Complex.abs_re_le_norm R_osc]
    change (1 / 2 : ℝ) * (2 ^ m : ℝ) / (2 ^ (Module.finrank (ZMod 2) K) : ℝ) -
        ((3 / 2) * Real.sqrt (p : ℝ) * L1n + 1 / 2 + 4 * ((2 ^ (m + 1) - p : ℕ) : ℝ)) ≤
      ∑ k ∈ S_idx, indV k * W_minor k
    rw [hsplit, hre, hre0, hdc, mul_div_assoc]
    linarith

/-- Helper: discrete Fourier expansion of dyadic exponential `e(sgn * (x + 1/2) / 2^r)` on `ZMod p`
(`1 ≤ r ≤ m + 1`, `2^m < p < 2^{m+1}`), separating the tiny DC mode `≤ (2^{m+1} - p) / p` from the
nonzero modes whose `L¹` norm is `≤ ln p + 3`! -/
lemma dyadic_shifted_exp_zmod_fourier
    {p m r : ℕ} [NeZero p] (hp3 : 3 ≤ p) (hp_odd : Odd p) (hr1 : 1 ≤ r) (hrm : r ≤ m + 1)
    (hp2m1 : p < 2 ^ (m + 1)) (sgn : ℤ) (hsgn : sgn = 1 ∨ sgn = -1) :
    let φ : ZMod p → ℂ := fun x =>
      eCircle ((sgn : ℝ) * ((x.val : ℝ) + 1 / 2) / ((2 ^ r : ℕ) : ℝ))
    let c : Fin p → ℂ := fun ξ =>
      ((p : ℝ) : ℂ)⁻¹ * ∑ u : ZMod p, φ u * (ZMod.stdAddChar (-(ξ.val : ZMod p) * u) : ℂ)
    (∀ x : ZMod p, φ x = ∑ ξ : Fin p, c ξ * (ZMod.stdAddChar ((ξ.val : ZMod p) * x) : ℂ)) ∧
    ‖c ⟨0, NeZero.pos p⟩‖ ≤ ((2 ^ (m + 1) - p : ℕ) : ℝ) / (p : ℝ) ∧
    ∑ ξ ∈ (Finset.univ : Finset (Fin p)).erase ⟨0, NeZero.pos p⟩, ‖c ξ‖ ≤ Real.log (p : ℝ) + 3 := by
  intro φ c
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hp_neC : ((p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (NeZero.pos p).ne'
  -- 1. Exact Fourier inversion on `ZMod p`
  have hinv : ∀ x : ZMod p, φ x = ∑ ξ : Fin p, c ξ * (ZMod.stdAddChar ((ξ.val : ZMod p) * x) : ℂ) := by
    intro x
    dsimp only [c]
    simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    have horth : ∀ u : ZMod p,
        ∑ ξ : Fin p, (ZMod.stdAddChar (-(ξ.val : ZMod p) * u) : ℂ) *
            (ZMod.stdAddChar ((ξ.val : ZMod p) * x) : ℂ) =
          if u = x then (p : ℂ) else 0 := by
      intro u
      have hterm : ∀ ξ : Fin p,
          (ZMod.stdAddChar (-(ξ.val : ZMod p) * u) : ℂ) *
            (ZMod.stdAddChar ((ξ.val : ZMod p) * x) : ℂ) =
          eCircle ((((x.val : ℤ) - (u.val : ℤ) : ℤ) : ℝ) * (ξ.val : ℝ) / (p : ℝ)) := by
        intro ξ
        rw [← AddChar.map_add_eq_mul]
        have hmul : -(ξ.val : ZMod p) * u + (ξ.val : ZMod p) * x =
            ((((x.val : ℤ) - (u.val : ℤ)) * (ξ.val : ℤ) : ℤ) : ZMod p) := by
          push_cast; simp only [ZMod.natCast_zmod_val]; ring
        rw [hmul, ← eCircle_div_eq_stdAddChar]; congr 1; push_cast; ring
      simp_rw [hterm]
      rw [sum_eCircle_fin_eq p (NeZero.pos p) ((x.val : ℤ) - (u.val : ℤ))]
      have hiff : ((p : ℤ) ∣ ((x.val : ℤ) - (u.val : ℤ))) ↔ u = x := by
        have hx := x.val_lt; have hu := u.val_lt
        constructor
        · rintro ⟨q, hq⟩
          have hq0 : q = 0 := by
            by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
          subst hq0
          exact ZMod.val_injective p (by omega)
        · rintro rfl; rw [sub_self]; exact dvd_zero _
      by_cases h : u = x
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
      · rw [ite_eq_right (fun hd => h (hiff.mp hd)), ite_eq_right h]
    have hpull : (∑ u : ZMod p, ∑ ξ : Fin p,
          φ u * ((ZMod.stdAddChar (-(ξ.val : ZMod p) * u) : ℂ) *
            (ZMod.stdAddChar ((ξ.val : ZMod p) * x) : ℂ))) =
        ∑ u : ZMod p, φ u * (if u = x then (p : ℂ) else 0) :=
      Finset.sum_congr rfl fun u _ => by rw [← Finset.mul_sum, horth u]
    rw [hpull, Finset.sum_eq_single x]
    · simp only [↓reduceIte]
      rw [show ((p : ℝ) : ℂ)⁻¹ * (φ x * (p : ℂ)) = (((p : ℝ) : ℂ)⁻¹ * ((p : ℝ) : ℂ)) * φ x by
        push_cast; ring, inv_mul_cancel₀ hp_neC, one_mul]
    · intro u _ hne; simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ x) hnot
  -- 2. DC coefficient `‖c 0‖ ≤ (2^{m+1} - p) / p`
  have hc0 : ‖c ⟨0, NeZero.pos p⟩‖ ≤ ((2 ^ (m + 1) - p : ℕ) : ℝ) / (p : ℝ) := by
    dsimp only [c, φ]
    simp only [Nat.cast_zero, neg_zero, zero_mul, AddChar.map_zero_eq_one, mul_one]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp_pos.le]
    have hsum_range :
        (∑ u : ZMod p, eCircle ((sgn : ℝ) * ((u.val : ℝ) + 1 / 2) / ((2 ^ r : ℕ) : ℝ))) =
        eCircle ((sgn : ℝ) * (1 / 2) / ((2 ^ r : ℕ) : ℝ)) *
          ∑ u ∈ Finset.range p, eCircle ((sgn : ℝ) * (u : ℝ) / ((2 ^ r : ℕ) : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun u _ => u.val) ?_ ?_ ?_ ?_
      · intro u _; exact Finset.mem_range.mpr u.val_lt
      · intro u₁ _ u₂ _ h; exact ZMod.val_injective p h
      · intro u hu; exact ⟨(u : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hu)⟩
      · intro u _; rw [← eCircle_add]; congr 1; ring
    have hcancel := sum_range_two_pow_eCircle_dyadic_eq_zero hr1 hrm sgn hsgn
    have hsplit_range :
        (∑ u ∈ Finset.range p, eCircle ((sgn : ℝ) * (u : ℝ) / ((2 ^ r : ℕ) : ℝ))) +
        (∑ u ∈ Finset.Ico p (2 ^ (m + 1)), eCircle ((sgn : ℝ) * (u : ℝ) / ((2 ^ r : ℕ) : ℝ))) = 0 := by
      rw [Finset.sum_range_add_sum_Ico _ hp2m1.le]; exact hcancel
    have hneg_eq : (∑ u ∈ Finset.range p, eCircle ((sgn : ℝ) * (u : ℝ) / ((2 ^ r : ℕ) : ℝ))) =
        -(∑ u ∈ Finset.Ico p (2 ^ (m + 1)), eCircle ((sgn : ℝ) * (u : ℝ) / ((2 ^ r : ℕ) : ℝ))) :=
      eq_neg_of_add_eq_zero_left hsplit_range
    rw [hsum_range, norm_mul, norm_eCircle, one_mul, hneg_eq, norm_neg, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ‖∑ u ∈ Finset.Ico p (2 ^ (m + 1)), eCircle ((sgn : ℝ) * (u : ℝ) / ((2 ^ r : ℕ) : ℝ))‖
        ≤ ∑ u ∈ Finset.Ico p (2 ^ (m + 1)), ‖eCircle ((sgn : ℝ) * (u : ℝ) / ((2 ^ r : ℕ) : ℝ))‖ :=
          norm_sum_le _ _
      _ = ((2 ^ (m + 1) - p : ℕ) : ℝ) := by simp [norm_eCircle, Nat.card_Ico]
  -- 3. Nonzero-mode `L¹` norm `≤ ln p + 3` via `shifted_geometric_modulus_L1_le`
  have hL1 : ∑ ξ ∈ (Finset.univ : Finset (Fin p)).erase ⟨0, NeZero.pos p⟩, ‖c ξ‖ ≤
      Real.log (p : ℝ) + 3 := by
    have hle_all : ∑ ξ ∈ (Finset.univ : Finset (Fin p)).erase ⟨0, NeZero.pos p⟩, ‖c ξ‖ ≤
        ∑ ξ : Fin p, ‖c ξ‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => norm_nonneg _)
    refine hle_all.trans ?_
    set α : ℝ := (sgn : ℝ) / ((2 ^ r : ℕ) : ℝ)
    have hterm_eq : ∀ ξ : Fin p, ‖c ξ‖ =
        (p : ℝ)⁻¹ * ‖∑ x ∈ Finset.range p, eCircle ((x : ℝ) * (α - (ξ.val : ℝ) / (p : ℝ)))‖ := by
      intro ξ
      dsimp only [c, φ]
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp_pos.le]
      congr 1
      have h1 : (∑ u : ZMod p, eCircle ((sgn : ℝ) * ((u.val : ℝ) + 1 / 2) / ((2 ^ r : ℕ) : ℝ)) *
            (ZMod.stdAddChar (-(ξ.val : ZMod p) * u) : ℂ)) =
          eCircle ((sgn : ℝ) * (1 / 2) / ((2 ^ r : ℕ) : ℝ)) *
            ∑ x ∈ Finset.range p, eCircle ((x : ℝ) * (α - (ξ.val : ℝ) / (p : ℝ))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun u _ => u.val) ?_ ?_ ?_ ?_
        · intro u _; exact Finset.mem_range.mpr u.val_lt
        · intro u₁ _ u₂ _ h; exact ZMod.val_injective p h
        · intro x hx; exact ⟨(x : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hx)⟩
        · intro u _
          have hch : (ZMod.stdAddChar (-(ξ.val : ZMod p) * u) : ℂ) =
              eCircle (-((ξ.val : ℝ) * (u.val : ℝ)) / (p : ℝ)) := by
            have hmul : -(ξ.val : ZMod p) * u = ((-((ξ.val * u.val : ℕ) : ℤ) : ℤ) : ZMod p) := by
              rw [Int.cast_neg, Int.cast_natCast, Nat.cast_mul, ZMod.natCast_zmod_val]; ring
            rw [hmul, ← eCircle_div_eq_stdAddChar]; congr 1; push_cast; ring
          rw [hch, ← eCircle_add, ← eCircle_add]
          congr 1; dsimp [α]; ring
      rw [h1, norm_mul, norm_eCircle, one_mul]
    simp_rw [hterm_eq]
    rw [← Finset.mul_sum]
    exact shifted_geometric_modulus_L1_le hp3 hp_odd α
  exact ⟨hinv, hc0, hL1⟩

/-- Universal Scalar Multiplication EVERY bit `j` (`1 ≤ j ≤ m`) arbitrary-depth `MC` floor:
`(1/2 - (1/2) * ((2^{m+1} - p) / p)) * 2^m ≤ 2^{C.mcSize} * ((9/2) √p L1n (ln p + 3) + (2^{m+1} - p) + 1/2)`.
Uses the shifted-sine `sin(π (x + 1/2) / 2^j)` minorant + `shifted_geometric_modulus_L1_le` (SINGLE `ln p`!) -/
theorem cofactor_one_smul_x_any_bit_mc_bound
    {p n m j : ℕ} [hp : Fact p.Prime] [hn : Fact n.Prime] (hp5 : 5 ≤ p)
    (a b : ZMod p) (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (G : (shortWeierstrass a b).toAffine.Point) (hG_ne : G ≠ 0) (hnG : n • G = 0)
    (hle : p + 1 ≤ 2 * n) (hsq : 4 * p < (2 * n - (p + 1)) ^ 2)
    (h2mp : 2 ^ m < p) (hp2m1 : p < 2 ^ (m + 1)) (h2mn : 2 ^ m < n)
    (hj1 : 1 ≤ j) (hjm : j ≤ m)
    {L1n : ℝ} (hL1n_nn : 0 ≤ L1n) (hL1n : ∀ u : Fin m → Bool,
      (n : ℝ)⁻¹ * ∑ α : Fin n, ‖walshRieszSum u ((α.val : ℝ) / (n : ℝ))‖ ≤ L1n)
    (C : MCCircuit m 1)
    (hC : ∀ k : Fin m → Bool, k ≠ (fun _ => false) →
      C.eval k ⟨0, Nat.zero_lt_one⟩ = decide (((affPointX (bitDecode k • G)).val / 2 ^ j) % 2 = 1)) :
    (1 / 2 - (1 / 2) * (((2 ^ (m + 1) - p : ℕ) : ℝ) / (p : ℝ))) * (2 ^ m : ℝ) ≤
      (2 ^ C.mcSize : ℝ) *
        ((9 / 2 : ℝ) * Real.sqrt (p : ℝ) * L1n * (Real.log (p : ℝ) + 3) +
          ((2 ^ (m + 1) - p : ℕ) : ℝ) + 1 / 2) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : NeZero n := ⟨hn.out.ne_zero⟩
  have hp_odd : Odd p := hp.out.odd_of_ne_two (by omega)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hlog_nn : 0 ≤ Real.log (p : ℝ) + 3 := by
    have : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    linarith
  let S_idx : Finset (Fin m → Bool) := (Finset.univ : Finset (Fin m → Bool)).erase (fun _ => false)
  let W_agree : (Fin m → Bool) → ℝ := fun k =>
    Real.sin (Real.pi * (((affPointX (bitDecode k • G)).val : ℝ) + 1 / 2) / ((2 ^ j : ℕ) : ℝ))
  let W_minor : (Fin m → Bool) → ℝ := fun k => (W_agree k) ^ 2
  have hbase := mc_lower_of_weighted_minorant S_idx id C W_agree W_minor
    (1 / 2 - (1 / 2) * (((2 ^ (m + 1) - p : ℕ) : ℝ) / (p : ℝ)))
    (3 * Real.sqrt (p : ℝ) * L1n * (Real.log (p : ℝ) + 3) + ((2 ^ (m + 1) - p : ℕ) : ℝ))
    ((3 / 2 : ℝ) * Real.sqrt (p : ℝ) * L1n * (Real.log (p : ℝ) + 3) + 1 / 2)
    (by positivity) ?_ ?_ ?_
  · linarith
  · intro k hk
    have hk_ne : k ≠ fun _ => false := (Finset.mem_erase.mp hk).1
    dsimp only [id_eq, W_minor, W_agree]
    rw [hC k hk_ne]
    set x := (affPointX (bitDecode k • G)).val
    have hsgn : z2SignR (boolToZ2 (decide ((x / 2 ^ j) % 2 = 1))) =
        if (x / 2 ^ j) % 2 = 0 then (1 : ℝ) else -1 := by
      by_cases h0 : (x / 2 ^ j) % 2 = 0
      · simp [h0, boolToZ2, z2SignR_zero]
      · have heq1 : (x / 2 ^ j) % 2 = 1 := by omega
        simp [heq1, boolToZ2, z2SignR_one]
    rw [hsgn]
    exact (bit_j_shifted_sin_minorant j x).1
  · -- `E_agree = 3 √p L1n (ln p + 3) + (2^{m+1} - p)`
    intro u
    have hExp_bound : ∀ sgn : ℤ, sgn = 1 ∨ sgn = -1 →
        ‖∑ k ∈ S_idx, (z2SignR (bitInner u k) : ℂ) *
            eCircle ((sgn : ℝ) * (((affPointX (bitDecode k • G)).val : ℝ) + 1 / 2) /
              ((2 ^ (j + 1) : ℕ) : ℝ))‖ ≤
          3 * Real.sqrt (p : ℝ) * L1n * (Real.log (p : ℝ) + 3) + ((2 ^ (m + 1) - p : ℕ) : ℝ) := by
      intro sgn hsgn
      obtain ⟨hinv, hc0, hL1⟩ := dyadic_shifted_exp_zmod_fourier (p := p) (m := m) (r := j + 1)
        (by omega) hp_odd (by omega) (by omega) hp2m1 sgn hsgn
      dsimp only at hinv
      set c : Fin p → ℂ := fun ξ =>
        ((p : ℝ) : ℂ)⁻¹ * ∑ v : ZMod p,
          eCircle ((sgn : ℝ) * ((v.val : ℝ) + 1 / 2) / ((2 ^ (j + 1) : ℕ) : ℝ)) *
            (ZMod.stdAddChar (-(ξ.val : ZMod p) * v) : ℂ)
      have hswap :
          (∑ k ∈ S_idx, (z2SignR (bitInner u k) : ℂ) *
              eCircle ((sgn : ℝ) * (((affPointX (bitDecode k • G)).val : ℝ) + 1 / 2) /
                ((2 ^ (j + 1) : ℕ) : ℝ))) =
          ∑ ξ : Fin p, c ξ * ∑ k ∈ S_idx, (z2SignR (bitInner u k) : ℂ) *
            (ZMod.stdAddChar ((ξ.val : ZMod p) * affPointX (bitDecode k • G)) : ℂ) := by
        have h1 : ∀ k ∈ S_idx,
            (z2SignR (bitInner u k) : ℂ) *
              eCircle ((sgn : ℝ) * (((affPointX (bitDecode k • G)).val : ℝ) + 1 / 2) /
                ((2 ^ (j + 1) : ℕ) : ℝ)) =
            ∑ ξ : Fin p, c ξ * ((z2SignR (bitInner u k) : ℂ) *
              (ZMod.stdAddChar ((ξ.val : ZMod p) * affPointX (bitDecode k • G)) : ℂ)) := by
          intro k _
          rw [hinv (affPointX (bitDecode k • G)), Finset.mul_sum]
          refine Finset.sum_congr rfl fun ξ _ => by ring
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun ξ _ => by rw [← Finset.mul_sum]
      rw [hswap, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hp.out.pos⟩ : Fin p))]
      have h0_bound : ‖c ⟨0, hp.out.pos⟩ * ∑ k ∈ S_idx, (z2SignR (bitInner u k) : ℂ) *
            (ZMod.stdAddChar (((⟨0, hp.out.pos⟩ : Fin p).val : ZMod p) *
              affPointX (bitDecode k • G)) : ℂ)‖ ≤ ((2 ^ (m + 1) - p : ℕ) : ℝ) := by
        rw [norm_mul]
        have hsum_le : ‖∑ k ∈ S_idx, (z2SignR (bitInner u k) : ℂ) *
              (ZMod.stdAddChar (((⟨0, hp.out.pos⟩ : Fin p).val : ZMod p) *
                affPointX (bitDecode k • G)) : ℂ)‖ ≤ (p : ℝ) := by
          calc ‖∑ k ∈ S_idx, _‖
              ≤ ∑ k ∈ S_idx, ‖(z2SignR (bitInner u k) : ℂ) *
                  (ZMod.stdAddChar (((⟨0, hp.out.pos⟩ : Fin p).val : ZMod p) *
                    affPointX (bitDecode k • G)) : ℂ)‖ := norm_sum_le _ _
            _ = (S_idx.card : ℝ) := by
                simp [Complex.norm_real, Real.norm_eq_abs, abs_z2SignR]
            _ ≤ ((2 ^ m : ℕ) : ℝ) := by
                have : S_idx.card ≤ Fintype.card (Fin m → Bool) := Finset.card_le_univ _
                rw [Fintype.card_pi] at this; simp at this; exact_mod_cast this
            _ ≤ (p : ℝ) := by exact_mod_cast h2mp.le
        calc ‖c ⟨0, hp.out.pos⟩‖ * ‖_‖
            ≤ (((2 ^ (m + 1) - p : ℕ) : ℝ) / (p : ℝ)) * (p : ℝ) :=
              mul_le_mul hc0 hsum_le (norm_nonneg _) (by positivity)
          _ = ((2 ^ (m + 1) - p : ℕ) : ℝ) := div_mul_cancel₀ _ hp_pos.ne'
      have hrest_bound : ‖∑ ξ ∈ Finset.univ.erase (⟨0, hp.out.pos⟩ : Fin p),
            c ξ * ∑ k ∈ S_idx, (z2SignR (bitInner u k) : ℂ) *
              (ZMod.stdAddChar ((ξ.val : ZMod p) * affPointX (bitDecode k • G)) : ℂ)‖ ≤
          3 * Real.sqrt (p : ℝ) * L1n * (Real.log (p : ℝ) + 3) := by
        calc _ ≤ ∑ ξ ∈ Finset.univ.erase (⟨0, hp.out.pos⟩ : Fin p),
                ‖c ξ * ∑ k ∈ S_idx, (z2SignR (bitInner u k) : ℂ) *
                  (ZMod.stdAddChar ((ξ.val : ZMod p) * affPointX (bitDecode k • G)) : ℂ)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ ξ ∈ Finset.univ.erase (⟨0, hp.out.pos⟩ : Fin p),
                ‖c ξ‖ * (3 * Real.sqrt (p : ℝ) * L1n) := by
              refine Finset.sum_le_sum fun ξ hξ => ?_
              rw [norm_mul]
              have hξne : (ξ.val : ZMod p) ≠ 0 := by
                intro h0
                have hdvd := (ZMod.natCast_eq_zero_iff ξ.val p).mp h0
                rcases Nat.eq_zero_or_pos ξ.val with hv | hpos
                · exact (Finset.mem_erase.mp hξ).1 (Fin.ext hv)
                · have := Nat.le_of_dvd hpos hdvd; have := ξ.isLt; omega
              exact mul_le_mul_of_nonneg_left
                (cofactor_one_elliptic_walsh_k_twist_le hp5 a b hΔ G hG_ne hnG hle hsq h2mn hL1n hξne u)
                (norm_nonneg _)
          _ = (∑ ξ ∈ Finset.univ.erase (⟨0, hp.out.pos⟩ : Fin p), ‖c ξ‖) * (3 * Real.sqrt (p : ℝ) * L1n) :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ (Real.log (p : ℝ) + 3) * (3 * Real.sqrt (p : ℝ) * L1n) :=
              mul_le_mul_of_nonneg_right hL1 (by positivity)
          _ = 3 * Real.sqrt (p : ℝ) * L1n * (Real.log (p : ℝ) + 3) := by ring
      calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
        _ ≤ _ := by linarith
    set X1 : ℂ := ∑ k ∈ S_idx, (z2SignR (bitInner u k) : ℂ) *
      eCircle (((1 : ℤ) : ℝ) * (((affPointX (bitDecode k • G)).val : ℝ) + 1 / 2) /
        ((2 ^ (j + 1) : ℕ) : ℝ))
    set X2 : ℂ := ∑ k ∈ S_idx, (z2SignR (bitInner u k) : ℂ) *
      eCircle (((-1 : ℤ) : ℝ) * (((affPointX (bitDecode k • G)).val : ℝ) + 1 / 2) /
        ((2 ^ (j + 1) : ℕ) : ℝ))
    have hrew : ((∑ k ∈ S_idx, z2SignR (bitInner u k) * W_agree k : ℝ) : ℂ) =
        (-Complex.I / 2) * X1 + (Complex.I / 2) * X2 := by
      dsimp only [X1, X2]
      rw [Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [W_agree, Complex.ofReal_mul]
      rw [(bit_j_shifted_sin_minorant j (affPointX (bitDecode k • G)).val).2.1]
      have h1 : (((1 : ℤ) : ℝ) * (((affPointX (bitDecode k • G)).val : ℝ) + 1 / 2) /
            ((2 ^ (j + 1) : ℕ) : ℝ)) =
          (((affPointX (bitDecode k • G)).val : ℝ) + 1 / 2) / ((2 ^ (j + 1) : ℕ) : ℝ) := by norm_num
      have h2 : (((-1 : ℤ) : ℝ) * (((affPointX (bitDecode k • G)).val : ℝ) + 1 / 2) /
            ((2 ^ (j + 1) : ℕ) : ℝ)) =
          -((((affPointX (bitDecode k • G)).val : ℝ) + 1 / 2) / ((2 ^ (j + 1) : ℕ) : ℝ)) := by ring
      rw [h1, h2]; ring
    have hnorm : |∑ k ∈ S_idx, z2SignR (bitInner u k) * W_agree k| =
        ‖((∑ k ∈ S_idx, z2SignR (bitInner u k) * W_agree k : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    dsimp only [id_eq]
    rw [hnorm, hrew]
    have hb1 : ‖X1‖ ≤ 3 * Real.sqrt (p : ℝ) * L1n * (Real.log (p : ℝ) + 3) + ((2 ^ (m + 1) - p : ℕ) : ℝ) :=
      hExp_bound 1 (Or.inl rfl)
    have hb2 : ‖X2‖ ≤ 3 * Real.sqrt (p : ℝ) * L1n * (Real.log (p : ℝ) + 3) + ((2 ^ (m + 1) - p : ℕ) : ℝ) :=
      hExp_bound (-1) (Or.inr rfl)
    calc ‖(-Complex.I / 2) * X1 + (Complex.I / 2) * X2‖
        ≤ ‖(-Complex.I / 2) * X1‖ + ‖(Complex.I / 2) * X2‖ := norm_add_le _ _
      _ = (1 / 2 : ℝ) * ‖X1‖ + (1 / 2 : ℝ) * ‖X2‖ := by
          simp only [norm_mul, norm_div, norm_neg, Complex.norm_I, Complex.norm_ofNat]
      _ ≤ 3 * Real.sqrt (p : ℝ) * L1n * (Real.log (p : ℝ) + 3) + ((2 ^ (m + 1) - p : ℕ) : ℝ) := by linarith
  · -- `W_minor`: DC `1/2 - (1/2) * (2^{m+1}-p)/p`, `E_minor = (3/2) √p L1n (ln p + 3) + 1/2`
    intro K indV
    dsimp only [id_eq]
    have hind_nn : ∀ k, 0 ≤ indV k := fun k => by
      dsimp only [indV]; rw [linearSubspace_indicator K k]; split_ifs <;> norm_num
    have hdc := sum_indV_erase_zero K
    dsimp only at hdc
    have hExp_indV : ∀ sgn : ℤ, sgn = 1 ∨ sgn = -1 →
        ‖∑ k ∈ S_idx, (indV k : ℂ) *
            eCircle ((sgn : ℝ) * (((affPointX (bitDecode k • G)).val : ℝ) + 1 / 2) /
              ((2 ^ j : ℕ) : ℝ))‖ ≤
          (((2 ^ (m + 1) - p : ℕ) : ℝ) / (p : ℝ)) * ((2 ^ m : ℝ) / (2 ^ (Module.finrank (ZMod 2) K) : ℝ)) +
          3 * Real.sqrt (p : ℝ) * L1n * (Real.log (p : ℝ) + 3) := by
      intro sgn hsgn
      obtain ⟨hinv, hc0, hL1⟩ := dyadic_shifted_exp_zmod_fourier (p := p) (m := m) (r := j)
        (by omega) hp_odd hj1 (by omega) hp2m1 sgn hsgn
      dsimp only at hinv
      set c : Fin p → ℂ := fun ξ =>
        ((p : ℝ) : ℂ)⁻¹ * ∑ v : ZMod p,
          eCircle ((sgn : ℝ) * ((v.val : ℝ) + 1 / 2) / ((2 ^ j : ℕ) : ℝ)) *
            (ZMod.stdAddChar (-(ξ.val : ZMod p) * v) : ℂ)
      have hswap :
          (∑ k ∈ S_idx, (indV k : ℂ) *
              eCircle ((sgn : ℝ) * (((affPointX (bitDecode k • G)).val : ℝ) + 1 / 2) /
                ((2 ^ j : ℕ) : ℝ))) =
          ∑ ξ : Fin p, c ξ * ∑ k ∈ S_idx, (indV k : ℂ) *
            (ZMod.stdAddChar ((ξ.val : ZMod p) * affPointX (bitDecode k • G)) : ℂ) := by
        have h1 : ∀ k ∈ S_idx,
            (indV k : ℂ) *
              eCircle ((sgn : ℝ) * (((affPointX (bitDecode k • G)).val : ℝ) + 1 / 2) /
                ((2 ^ j : ℕ) : ℝ)) =
            ∑ ξ : Fin p, c ξ * ((indV k : ℂ) *
              (ZMod.stdAddChar ((ξ.val : ZMod p) * affPointX (bitDecode k • G)) : ℂ)) := by
          intro k _
          rw [hinv (affPointX (bitDecode k • G)), Finset.mul_sum]
          refine Finset.sum_congr rfl fun ξ _ => by ring
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun ξ _ => by rw [← Finset.mul_sum]
      rw [hswap, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hp.out.pos⟩ : Fin p))]
      have h0_bound : ‖c ⟨0, hp.out.pos⟩ * ∑ k ∈ S_idx, (indV k : ℂ) *
            (ZMod.stdAddChar (((⟨0, hp.out.pos⟩ : Fin p).val : ZMod p) *
              affPointX (bitDecode k • G)) : ℂ)‖ ≤
          (((2 ^ (m + 1) - p : ℕ) : ℝ) / (p : ℝ)) *
            ((2 ^ m : ℝ) / (2 ^ (Module.finrank (ZMod 2) K) : ℝ)) := by
        rw [norm_mul]
        have hsum_le : ‖∑ k ∈ S_idx, (indV k : ℂ) *
              (ZMod.stdAddChar (((⟨0, hp.out.pos⟩ : Fin p).val : ZMod p) *
                affPointX (bitDecode k • G)) : ℂ)‖ ≤
            (2 ^ m : ℝ) / (2 ^ (Module.finrank (ZMod 2) K) : ℝ) := by
          simp only [Nat.cast_zero, zero_mul, AddChar.map_zero_eq_one, mul_one, ← Complex.ofReal_sum,
            Complex.norm_real, Real.norm_eq_abs]
          have hnn : 0 ≤ ∑ k ∈ S_idx, indV k := Finset.sum_nonneg fun k _ => hind_nn k
          rw [abs_of_nonneg hnn]
          change ∑ k ∈ S_idx, indV k ≤ _
          rw [hdc]; linarith
        exact mul_le_mul hc0 hsum_le (norm_nonneg _) (by positivity)
      have hrest_bound : ‖∑ ξ ∈ Finset.univ.erase (⟨0, hp.out.pos⟩ : Fin p),
            c ξ * ∑ k ∈ S_idx, (indV k : ℂ) *
              (ZMod.stdAddChar ((ξ.val : ZMod p) * affPointX (bitDecode k • G)) : ℂ)‖ ≤
          3 * Real.sqrt (p : ℝ) * L1n * (Real.log (p : ℝ) + 3) := by
        calc _ ≤ ∑ ξ ∈ Finset.univ.erase (⟨0, hp.out.pos⟩ : Fin p),
                ‖c ξ * ∑ k ∈ S_idx, (indV k : ℂ) *
                  (ZMod.stdAddChar ((ξ.val : ZMod p) * affPointX (bitDecode k • G)) : ℂ)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ ξ ∈ Finset.univ.erase (⟨0, hp.out.pos⟩ : Fin p),
                ‖c ξ‖ * (3 * Real.sqrt (p : ℝ) * L1n) := by
              refine Finset.sum_le_sum fun ξ hξ => ?_
              rw [norm_mul]
              have hξne : (ξ.val : ZMod p) ≠ 0 := by
                intro h0
                have hdvd := (ZMod.natCast_eq_zero_iff ξ.val p).mp h0
                rcases Nat.eq_zero_or_pos ξ.val with hv | hpos
                · exact (Finset.mem_erase.mp hξ).1 (Fin.ext hv)
                · have := Nat.le_of_dvd hpos hdvd; have := ξ.isLt; omega
              exact mul_le_mul_of_nonneg_left
                (cofactor_one_indV_elliptic_k_twist_le hp5 a b hΔ G hG_ne hnG hle hsq h2mn hL1n K hξne)
                (norm_nonneg _)
          _ = (∑ ξ ∈ Finset.univ.erase (⟨0, hp.out.pos⟩ : Fin p), ‖c ξ‖) * (3 * Real.sqrt (p : ℝ) * L1n) :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ (Real.log (p : ℝ) + 3) * (3 * Real.sqrt (p : ℝ) * L1n) :=
              mul_le_mul_of_nonneg_right hL1 (by positivity)
          _ = 3 * Real.sqrt (p : ℝ) * L1n * (Real.log (p : ℝ) + 3) := by ring
      exact (norm_add_le _ _).trans (add_le_add h0_bound hrest_bound)
    have hrew : ((∑ k ∈ S_idx, indV k * W_minor k : ℝ) : ℂ) =
        (1 / 2 : ℂ) * ((∑ k ∈ S_idx, indV k : ℝ) : ℂ) +
        ((-(1 / 4 : ℂ)) * (∑ k ∈ S_idx, (indV k : ℂ) *
            eCircle (((1 : ℤ) : ℝ) * (((affPointX (bitDecode k • G)).val : ℝ) + 1 / 2) /
              ((2 ^ j : ℕ) : ℝ))) +
         (-(1 / 4 : ℂ)) * (∑ k ∈ S_idx, (indV k : ℂ) *
            eCircle (((-1 : ℤ) : ℝ) * (((affPointX (bitDecode k • G)).val : ℝ) + 1 / 2) /
              ((2 ^ j : ℕ) : ℝ)))) := by
      rw [Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [W_minor, W_agree, Complex.ofReal_mul]
      rw [(bit_j_shifted_sin_minorant j (affPointX (bitDecode k • G)).val).2.2]
      have h1 : (((1 : ℤ) : ℝ) * (((affPointX (bitDecode k • G)).val : ℝ) + 1 / 2) /
            ((2 ^ j : ℕ) : ℝ)) =
          (((affPointX (bitDecode k • G)).val : ℝ) + 1 / 2) / ((2 ^ j : ℕ) : ℝ) := by norm_num
      have h2 : (((-1 : ℤ) : ℝ) * (((affPointX (bitDecode k • G)).val : ℝ) + 1 / 2) /
            ((2 ^ j : ℕ) : ℝ)) =
          -((((affPointX (bitDecode k • G)).val : ℝ) + 1 / 2) / ((2 ^ j : ℕ) : ℝ)) := by ring
      rw [h1, h2]; ring
    set U1 : ℂ := ∑ k ∈ S_idx, (indV k : ℂ) *
      eCircle (((1 : ℤ) : ℝ) * (((affPointX (bitDecode k • G)).val : ℝ) + 1 / 2) /
        ((2 ^ j : ℕ) : ℝ))
    set U2 : ℂ := ∑ k ∈ S_idx, (indV k : ℂ) *
      eCircle (((-1 : ℤ) : ℝ) * (((affPointX (bitDecode k • G)).val : ℝ) + 1 / 2) /
        ((2 ^ j : ℕ) : ℝ))
    set R_osc : ℂ := (-(1 / 4 : ℂ)) * U1 + (-(1 / 4 : ℂ)) * U2
    have hb1 : ‖U1‖ ≤ (((2 ^ (m + 1) - p : ℕ) : ℝ) / (p : ℝ)) *
          ((2 ^ m : ℝ) / (2 ^ (Module.finrank (ZMod 2) K) : ℝ)) +
        3 * Real.sqrt (p : ℝ) * L1n * (Real.log (p : ℝ) + 3) := hExp_indV 1 (Or.inl rfl)
    have hb2 : ‖U2‖ ≤ (((2 ^ (m + 1) - p : ℕ) : ℝ) / (p : ℝ)) *
          ((2 ^ m : ℝ) / (2 ^ (Module.finrank (ZMod 2) K) : ℝ)) +
        3 * Real.sqrt (p : ℝ) * L1n * (Real.log (p : ℝ) + 3) := hExp_indV (-1) (Or.inr rfl)
    have hR_le : ‖R_osc‖ ≤
        (1 / 2) * (((2 ^ (m + 1) - p : ℕ) : ℝ) / (p : ℝ)) *
          ((2 ^ m : ℝ) / (2 ^ (Module.finrank (ZMod 2) K) : ℝ)) +
        (3 / 2 : ℝ) * Real.sqrt (p : ℝ) * L1n * (Real.log (p : ℝ) + 3) := by
      calc ‖R_osc‖ ≤ ‖(-(1 / 4 : ℂ)) * U1‖ + ‖(-(1 / 4 : ℂ)) * U2‖ := norm_add_le _ _
        _ = (1 / 4 : ℝ) * ‖U1‖ + (1 / 4 : ℝ) * ‖U2‖ := by
            simp only [norm_mul, norm_neg, norm_div, norm_one, Complex.norm_ofNat]
        _ ≤ _ := by linarith
    have hre := congrArg Complex.re hrew
    simp only [Complex.ofReal_re, Complex.add_re] at hre
    have hre0 : ((1 / 2 : ℂ) * ((∑ k ∈ S_idx, indV k : ℝ) : ℂ)).re =
        (1 / 2 : ℝ) * ∑ k ∈ S_idx, indV k := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hR_re : -‖R_osc‖ ≤ R_osc.re := by linarith [neg_abs_le R_osc.re, Complex.abs_re_le_norm R_osc]
    change (1 / 2 - (1 / 2) * (((2 ^ (m + 1) - p : ℕ) : ℝ) / (p : ℝ))) * (2 ^ m : ℝ) /
        (2 ^ (Module.finrank (ZMod 2) K) : ℝ) -
        ((3 / 2 : ℝ) * Real.sqrt (p : ℝ) * L1n * (Real.log (p : ℝ) + 3) + 1 / 2) ≤
      ∑ k ∈ S_idx, indV k * W_minor k
    rw [hre, hre0, hdc]
    have hmul_div : (1 / 2 - (1 / 2) * (((2 ^ (m + 1) - p : ℕ) : ℝ) / (p : ℝ))) * (2 ^ m : ℝ) /
        (2 ^ (Module.finrank (ZMod 2) K) : ℝ) =
      (1 / 2) * ((2 ^ m : ℝ) / (2 ^ (Module.finrank (ZMod 2) K) : ℝ)) -
      (1 / 2) * (((2 ^ (m + 1) - p : ℕ) : ℝ) / (p : ℝ)) *
        ((2 ^ m : ℝ) / (2 ^ (Module.finrank (ZMod 2) K) : ℝ)) := by ring
    rw [hmul_div]
    linarith

/-! ### 4.5 Zero-Hypothesis Unconditional Flagship Theorems on Literal Bitcoin `secp256k1` & `NIST P-521` -/

/-- Helper: strict power-of-two threshold `k < mcSize` from `2^e ≤ 2^{mcSize} * B` when `B < 2^{e - k}`. -/
lemma mcSize_ge_of_pow_mul_lt {k m e : ℕ} {B : ℝ}
    (hB : B < (2 : ℝ) ^ (e - k)) (hle : (2 : ℝ) ^ e ≤ (2 : ℝ) ^ m * B) (hke : k ≤ e) :
    k + 1 ≤ m := by
  by_contra hlt
  have hm_le : m ≤ k := by omega
  have h2m_le : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hm_le
  have hBpos : 0 < (2 : ℝ) ^ (e - k) := by positivity
  have h1 : (2 : ℝ) ^ m * B < (2 : ℝ) ^ k * (2 : ℝ) ^ (e - k) := by
    rcases le_or_gt B 0 with hB0 | hBgt
    · have : (2 : ℝ) ^ m * B ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hB0
      have : (0 : ℝ) < (2 : ℝ) ^ k * (2 : ℝ) ^ (e - k) := by positivity
      linarith
    · calc (2 : ℝ) ^ m * B ≤ (2 : ℝ) ^ k * B := mul_le_mul_of_nonneg_right h2m_le hBgt.le
        _ < (2 : ℝ) ^ k * (2 : ℝ) ^ (e - k) := mul_lt_mul_of_pos_left hB (by positivity)
  have h2 : (2 : ℝ) ^ k * (2 : ℝ) ^ (e - k) = (2 : ℝ) ^ e := by
    rw [← pow_add, Nat.add_sub_of_le hke]
  linarith

/-- Classical Boolean indicator of `IsSquare y` (avoids synthesizing `Fintype.decidableExistsFintype`
on 256-bit / 521-bit `ZMod p` moduli). -/
noncomputable def isSquareBool {α : Type*} [Mul α] (y : α) : Bool :=
  @decide (IsSquare y) (Classical.propDecidable _)

lemma isSquareBool_eq_true {α : Type*} [Mul α] {y : α} (h : IsSquare y) :
    isSquareBool y = true :=
  decide_eq_true h

lemma isSquareBool_eq_false {α : Type*} [Mul α] {y : α} (h : ¬ IsSquare y) :
    isSquareBool y = false :=
  decide_eq_false h

/-- Curve membership predicate `isValidSecpX`: whether `x³ + 7` is a square in `𝔽_{Secp256k1.p}`. -/
noncomputable def isValidSecpX (x : Fin 255 → Bool) : Bool :=
  isSquareBool ((bitDecode x : ZMod Secp256k1.p) ^ 3 + 7)

/-- Signed curve membership `χ₂(x³ + 7) ∈ {-1, +1}` on `[0, 2^255)` for literal `secp256k1`. -/
noncomputable def secpValidSign (x : Fin 255 → Bool) : ℝ :=
  (quadraticChar (ZMod Secp256k1.p) ((bitDecode x : ZMod Secp256k1.p) ^ 3 + 7) : ℝ)

/-- Curve membership predicate `isValidP521X`: whether `x³ - 3x + b₅₂₁` is a square in `𝔽_{p521_p}`. -/
noncomputable def isValidP521X (x : Fin 520 → Bool) : Bool :=
  isSquareBool ((bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (bitDecode x : ZMod p521_p) +
    (p521_b : ZMod p521_p))

/-- Signed curve membership `χ₂(x³ - 3x + b₅₂₁) ∈ {-1, +1}` on `[0, 2^520)` for literal `NIST P-521`. -/
noncomputable def p521ValidSign (x : Fin 520 → Bool) : ℝ :=
  (quadraticChar (ZMod p521_p)
    ((bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (bitDecode x : ZMod p521_p) +
      (p521_b : ZMod p521_p)) : ℝ)

lemma validSign_eq_neg_z2SignR {p : ℕ} [Fact p.Prime] (y : ZMod p) (hy : y ≠ 0) :
    (quadraticChar (ZMod p) y : ℝ) = -z2SignR (boolToZ2 (isSquareBool y)) := by
  rw [quadraticChar_apply]
  unfold quadraticCharFun
  rw [ite_eq_right hy]
  by_cases hsq : IsSquare y
  · rw [ite_eq_left hsq, isSquareBool_eq_true hsq]
    simp only [Int.cast_one, boolToZ2, z2SignR_one, neg_neg]
  · rw [ite_eq_right hsq, isSquareBool_eq_false hsq]
    simp only [Int.cast_neg, Int.cast_one, boolToZ2, z2SignR_zero]

lemma secpValidSign_eq_z2SignR (x : Fin 255 → Bool) :
    secpValidSign x = -z2SignR (boolToZ2 (isValidSecpX x)) := by
  have hne := (cofactor_one_geometry secp_p_nat_bounds.1 (by have := secp_n_nat_bounds.1; omega)
    (0 : ZMod Secp256k1.p) 7 Secp256k1.curve_Δ_ne_zero Secp256k1.G Secp256k1.G_ne_zero
    Secp256k1.n_nsmul_G secp_n_nat_bounds.2.2.2.2.1 secp_n_nat_bounds.2.2.2.2.2).1
    (bitDecode x : ZMod Secp256k1.p)
  simp only [zero_mul, add_zero] at hne
  exact validSign_eq_neg_z2SignR _ hne

lemma p521ValidSign_eq_z2SignR (x : Fin 520 → Bool) :
    p521ValidSign x = -z2SignR (boolToZ2 (isValidP521X x)) := by
  have hne := (cofactor_one_geometry p521_p_nat_bounds.1 (by have := p521_n_nat_bounds.1; omega)
    (-3 : ZMod p521_p) (p521_b : ZMod p521_p) p521_curve_Δ_ne_zero p521_G p521_G_ne_zero
    p521_n_nsmul_G p521_n_nat_bounds.2.2.2.2.1 p521_n_nat_bounds.2.2.2.2.2).1
    (bitDecode x : ZMod p521_p)
  exact validSign_eq_neg_z2SignR _ hne

/-- Compact rational constant `C_secp` such that `√p * secpL1Bound ≤ C_secp * 2^232`. -/
noncomputable def secpC : ℝ :=
  (500001 / 300000 : ℝ) * (164143 / 140000 : ℝ) * (40 / 53 : ℝ) * (39101 / 40000 : ℝ) ^ 2

/-- Compact rational constant `C_p521` such that `√p * p521L1Bound ≤ C_p521 * 2^468`. -/
noncomputable def p521C : ℝ :=
  (14143 / 10000 : ℝ) * (500001 / 300000 : ℝ) * (164143 / 140000 : ℝ) *
    (53 / 40 : ℝ) ^ 8 * (39101 / 40000 : ℝ) ^ 4

lemma sqrt_secp_mul_L1_le :
    Real.sqrt (Secp256k1.p : ℝ) * secpL1Bound ≤ secpC * (2 : ℝ) ^ 232 := by
  have h1 := sqrt_secp_p_le
  unfold secpL1Bound secpC
  have hnn : 0 ≤ (500001 / 300000 : ℝ) * (164143 / 140000 : ℝ) * (40 / 53 : ℝ) *
      (39101 / 40000 : ℝ) ^ 2 * (2 : ℝ) ^ 104 := by positivity
  calc Real.sqrt (Secp256k1.p : ℝ) * _ ≤ (2 : ℝ) ^ 128 * _ := mul_le_mul_of_nonneg_right h1 hnn
    _ = ((500001 / 300000 : ℝ) * (164143 / 140000 : ℝ) * (40 / 53 : ℝ) * (39101 / 40000 : ℝ) ^ 2) *
          ((2 : ℝ) ^ 128 * (2 : ℝ) ^ 104) := by
        set P1 := (2 : ℝ) ^ 128; set P2 := (2 : ℝ) ^ 104; ring
    _ = _ := by rw [← pow_add]

lemma sqrt_p521_mul_L1_le :
    Real.sqrt (p521_p : ℝ) * p521L1Bound ≤ p521C * (2 : ℝ) ^ 468 := by
  have h1 := sqrt_p521_p_le
  unfold p521L1Bound p521C
  have hnn : 0 ≤ (500001 / 300000 : ℝ) * (164143 / 140000 : ℝ) * (53 / 40 : ℝ) ^ 8 *
      (39101 / 40000 : ℝ) ^ 4 * (2 : ℝ) ^ 208 := by positivity
  calc Real.sqrt (p521_p : ℝ) * _ ≤ ((14143 / 10000 : ℝ) * (2 : ℝ) ^ 260) * _ :=
        mul_le_mul_of_nonneg_right h1 hnn
    _ = ((14143 / 10000 : ℝ) * (500001 / 300000 : ℝ) * (164143 / 140000 : ℝ) *
          (53 / 40 : ℝ) ^ 8 * (39101 / 40000 : ℝ) ^ 4) * ((2 : ℝ) ^ 260 * (2 : ℝ) ^ 208) := by
        set P1 := (2 : ℝ) ^ 260; set P2 := (2 : ℝ) ^ 208; ring
    _ = _ := by rw [← pow_add]

/-- **Zero-Hypothesis Uniform Walsh Flatness of Literal `secp256k1` Curve Membership:**
for EVERY 255-bit mask `u`, `|∑_{x < 2^255} χ₂(x³ + 7) (-1)^{⟨u, x⟩}| ≤ 3 * secpC * 2^232`. -/
theorem secp256k1_isValidX_walsh_flat (u : Fin 255 → Bool) :
    |∑ x : Fin 255 → Bool, secpValidSign x * z2SignR (bitInner u x)| ≤ 3 * secpC * (2 : ℝ) ^ 232 := by
  have h := cofactor_one_validX_walsh_flat (p := Secp256k1.p) (m := 255)
    (by have := secp_p_nat_bounds.1; omega) (0 : ZMod Secp256k1.p) 7
    secp_p_nat_bounds.2.1.le secp_p_walsh_L1_le u
  simp only [zero_mul, add_zero] at h
  have hmul := sqrt_secp_mul_L1_le
  unfold secpValidSign
  linarith

/-- **Zero-Hypothesis Uniform Walsh Flatness of Literal `NIST P-521` Curve Membership:**
for EVERY 520-bit mask `u`, `|∑_{x < 2^520} χ₂(x³ - 3x + b₅₂₁) (-1)^{⟨u, x⟩}| ≤ 3 * p521C * 2^468`. -/
theorem p521_isValidX_walsh_flat (u : Fin 520 → Bool) :
    |∑ x : Fin 520 → Bool, p521ValidSign x * z2SignR (bitInner u x)| ≤ 3 * p521C * (2 : ℝ) ^ 468 := by
  have h := cofactor_one_validX_walsh_flat (p := p521_p) (m := 520)
    (by have := p521_p_nat_bounds.1; omega) (-3 : ZMod p521_p) (p521_b : ZMod p521_p)
    p521_p_nat_bounds.2.1.le p521_p_walsh_L1_le u
  have hmul := sqrt_p521_mul_L1_le
  unfold p521ValidSign
  linarith

/-- **[FLAGSHIP A1.4a — Bitcoin `secp256k1` `isValidSecpX` `MC ≥ 21`]:**
Every arbitrary-depth `XOR/AND/1` circuit computing literal `secp256k1` curve membership on `[0, 2^255)`
uses at least **21 AND gates** — ZERO unproved hypotheses! -/
theorem secp256k1_isValidX_mc_ge_21 (C : MCCircuit 255 1)
    (hC : ∀ x : Fin 255 → Bool, C.eval x ⟨0, Nat.zero_lt_one⟩ = isValidSecpX x) :
    21 ≤ C.mcSize := by
  have hbase := mc_lower_of_walsh_flat (target := fun x => -secpValidSign x) (B := 3 * secpC * (2 : ℝ) ^ 232)
    (fun x => by
      rw [secpValidSign_eq_z2SignR, neg_neg]
      rcases Track25.z2_eq_zero_or_one (boolToZ2 (isValidSecpX x)) with h0 | h1
      · left; rw [h0, z2SignR_zero]
      · right; rw [h1, z2SignR_one])
    (fun u => by
      have h := secp256k1_isValidX_walsh_flat u
      have hneg : ∑ x : Fin 255 → Bool, -secpValidSign x * z2SignR (bitInner u x) =
          -(∑ x : Fin 255 → Bool, secpValidSign x * z2SignR (bitInner u x)) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun x _ => by ring
      rw [hneg, abs_neg]; exact h)
    C (fun x => by rw [hC x, secpValidSign_eq_z2SignR, neg_neg])
  have hB : 3 * secpC * (2 : ℝ) ^ 232 < (2 : ℝ) ^ (255 - 20) := by
    rw [show (255 - 20 : ℕ) = 235 by rfl, show (2 : ℝ) ^ 235 = (2 : ℝ) ^ 3 * (2 : ℝ) ^ 232 by rw [← pow_add]]
    have hc : 3 * secpC < (2 : ℝ) ^ 3 := by unfold secpC; norm_num
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ 232 by positivity]
  exact mcSize_ge_of_pow_mul_lt (k := 20) (e := 255) hB hbase (by omega)

/-- **[FLAGSHIP A1.4a' — Bitcoin `secp256k1` `isValidSecpX` `MAJ ∘ XOR > 1,984,197 > 2^{20.92}`]:**
Every `MAJ_s ∘ Poly_1` (`MAJ ∘ XOR`) circuit computing literal `secp256k1` curve membership has
`1,984,197 < s`, `2^20 < s`, and `2^2092 < s^100` (`s > 2^{20.92}`) — ZERO unproved hypotheses! -/
theorem secp256k1_isValidX_maj_xor_gt {s : ℕ}
    (hmaj : ComputedByMajOfPolyDeg 1 s secpValidSign) :
    1984197 < s ∧ 2 ^ 20 < s ∧ 2 ^ 2092 < s ^ 100 := by
  have hpm : ∀ x, secpValidSign x = 1 ∨ secpValidSign x = -1 := fun x => by
    rw [secpValidSign_eq_z2SignR]
    rcases Track25.z2_eq_zero_or_one (boolToZ2 (isValidSecpX x)) with h0 | h1
    · right; rw [h0, z2SignR_zero]
    · left; rw [h1, z2SignR_one]; norm_num
  have hbase := maj_poly1_lower_of_walsh_flat hpm secp256k1_isValidX_walsh_flat hmaj
  have hlt_num : (1984197 : ℝ) * (3 * secpC) < (2 : ℝ) ^ 23 := by unfold secpC; norm_num
  have hgt : 1984197 < s := by
    have hR : (1984197 : ℝ) < (s : ℝ) := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ 232 := by positivity
      have h1 : (1984197 : ℝ) * (3 * secpC * (2 : ℝ) ^ 232) < (2 : ℝ) ^ 255 := by
        rw [show (2 : ℝ) ^ 255 = (2 : ℝ) ^ 23 * (2 : ℝ) ^ 232 by rw [← pow_add]]
        nlinarith
      have hBpos : 0 < 3 * secpC * (2 : ℝ) ^ 232 := by unfold secpC; positivity
      nlinarith
    exact_mod_cast hR
  have hpow100 : 2 ^ 2092 < s ^ 100 := by
    have h1 : (189227 : ℕ) * 2 ^ 20 ≤ 1984197 * 100000 := by norm_num
    have h2 : (189227 : ℕ) * 2 ^ 20 ≤ s * 100000 := le_trans h1 (Nat.mul_le_mul_right _ hgt.le)
    have hstep5 : (2426 : ℕ) * 100000 ^ 5 ≤ 189227 ^ 5 * 100 := by norm_num
    have hstep20 : (346385 : ℕ) * 100 ^ 4 ≤ 2426 ^ 4 := by norm_num
    have hstep100 : 2 ^ 92 < 346385 ^ 5 := by norm_num
    have hR : (2 : ℝ) ^ 2092 < (s : ℝ) ^ 100 := by
      have hs1 : (189227 / 100000 : ℝ) * (2 : ℝ) ^ 20 ≤ (s : ℝ) := by
        have : ((189227 * 2 ^ 20 : ℕ) : ℝ) ≤ ((s * 100000 : ℕ) : ℝ) := Nat.cast_le.mpr h2
        push_cast at this; linarith
      have hs5 : (2426 / 100 : ℝ) ≤ (189227 / 100000 : ℝ) ^ 5 := by norm_num
      have hs20 : (346385 : ℝ) ≤ (2426 / 100 : ℝ) ^ 4 := by norm_num
      have hs100 : (2 : ℝ) ^ 92 < (346385 : ℝ) ^ 5 := by norm_num
      have hchain : (2 : ℝ) ^ 92 < (189227 / 100000 : ℝ) ^ 100 := by
        calc (2 : ℝ) ^ 92 < (346385 : ℝ) ^ 5 := hs100
          _ ≤ ((2426 / 100 : ℝ) ^ 4) ^ 5 := pow_le_pow_left₀ (by positivity) hs20 5
          _ = ((2426 / 100 : ℝ) ^ 5) ^ 4 := by rw [← pow_mul, ← pow_mul]
          _ ≤ (((189227 / 100000 : ℝ) ^ 5) ^ 5) ^ 4 := by
              have := pow_le_pow_left₀ (by positivity) hs5 5
              exact pow_le_pow_left₀ (by positivity) this 4
          _ = (189227 / 100000 : ℝ) ^ 100 := by rw [← pow_mul, ← pow_mul]
      calc (2 : ℝ) ^ 2092 = (2 : ℝ) ^ 92 * ((2 : ℝ) ^ 20) ^ 100 := by
            rw [← pow_mul, ← pow_add]
        _ < (189227 / 100000 : ℝ) ^ 100 * ((2 : ℝ) ^ 20) ^ 100 :=
            mul_lt_mul_of_pos_right hchain (by positivity)
        _ = ((189227 / 100000 : ℝ) * (2 : ℝ) ^ 20) ^ 100 := by rw [← mul_pow]
        _ ≤ (s : ℝ) ^ 100 := pow_le_pow_left₀ (by positivity) hs1 100
    exact_mod_cast hR
  exact ⟨hgt, by omega, hpow100⟩

/-- **[FLAGSHIP A1.4b — `NIST P-521` `isValidP521X` `MC ≥ 46`]:**
Every arbitrary-depth `XOR/AND/1` circuit computing literal `NIST P-521` curve membership on `[0, 2^520)`
uses at least **46 AND gates** — ZERO unproved hypotheses! -/
theorem p521_isValidX_mc_ge_46 (C : MCCircuit 520 1)
    (hC : ∀ x : Fin 520 → Bool, C.eval x ⟨0, Nat.zero_lt_one⟩ = isValidP521X x) :
    46 ≤ C.mcSize := by
  have hbase := mc_lower_of_walsh_flat (target := fun x => -p521ValidSign x) (B := 3 * p521C * (2 : ℝ) ^ 468)
    (fun x => by
      rw [p521ValidSign_eq_z2SignR, neg_neg]
      rcases Track25.z2_eq_zero_or_one (boolToZ2 (isValidP521X x)) with h0 | h1
      · left; rw [h0, z2SignR_zero]
      · right; rw [h1, z2SignR_one])
    (fun u => by
      have h := p521_isValidX_walsh_flat u
      have hneg : ∑ x : Fin 520 → Bool, -p521ValidSign x * z2SignR (bitInner u x) =
          -(∑ x : Fin 520 → Bool, p521ValidSign x * z2SignR (bitInner u x)) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun x _ => by ring
      rw [hneg, abs_neg]; exact h)
    C (fun x => by rw [hC x, p521ValidSign_eq_z2SignR, neg_neg])
  have hB : 3 * p521C * (2 : ℝ) ^ 468 < (2 : ℝ) ^ (520 - 45) := by
    rw [show (520 - 45 : ℕ) = 475 by rfl, show (2 : ℝ) ^ 475 = (2 : ℝ) ^ 7 * (2 : ℝ) ^ 468 by rw [← pow_add]]
    have hc : 3 * p521C < (2 : ℝ) ^ 7 := by unfold p521C; norm_num
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ 468 by positivity]
  exact mcSize_ge_of_pow_mul_lt (k := 45) (e := 520) hB hbase (by omega)

/-- **[FLAGSHIP A1.4b' — `NIST P-521` `isValidP521X` `MAJ ∘ XOR > 6.26 × 10^{13} > 2^{45.83}`]:**
Every `MAJ_s ∘ Poly_1` (`MAJ ∘ XOR`) circuit computing literal `NIST P-521` curve membership has
`62,620,208,638,354 < s`, `2^45 < s`, and `2^4583 < s^100` (`s > 2^{45.83}`) — ZERO unproved hypotheses! -/
theorem p521_isValidX_maj_xor_gt {s : ℕ}
    (hmaj : ComputedByMajOfPolyDeg 1 s p521ValidSign) :
    62620208638354 < s ∧ 2 ^ 45 < s ∧ 2 ^ 4583 < s ^ 100 := by
  have hpm : ∀ x, p521ValidSign x = 1 ∨ p521ValidSign x = -1 := fun x => by
    rw [p521ValidSign_eq_z2SignR]
    rcases Track25.z2_eq_zero_or_one (boolToZ2 (isValidP521X x)) with h0 | h1
    · right; rw [h0, z2SignR_zero]
    · left; rw [h1, z2SignR_one]; norm_num
  have hbase := maj_poly1_lower_of_walsh_flat hpm p521_isValidX_walsh_flat hmaj
  have hlt_num : (62620208638354 : ℝ) * (3 * p521C) < (2 : ℝ) ^ 52 := by unfold p521C; norm_num
  have hgt : 62620208638354 < s := by
    have hR : (62620208638354 : ℝ) < (s : ℝ) := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ 468 := by positivity
      have h1 : (62620208638354 : ℝ) * (3 * p521C * (2 : ℝ) ^ 468) < (2 : ℝ) ^ 520 := by
        rw [show (2 : ℝ) ^ 520 = (2 : ℝ) ^ 52 * (2 : ℝ) ^ 468 by rw [← pow_add]]
        nlinarith
      have hBpos : 0 < 3 * p521C * (2 : ℝ) ^ 468 := by unfold p521C; positivity
      nlinarith
    exact_mod_cast hR
  have hpow100 : 2 ^ 4583 < s ^ 100 := by
    have h1 : (177976 : ℕ) * 2 ^ 45 ≤ 62620208638354 * 100000 := by norm_num
    have h2 : (177976 : ℕ) * 2 ^ 45 ≤ s * 100000 := le_trans h1 (Nat.mul_le_mul_right _ hgt.le)
    have hR : (2 : ℝ) ^ 4583 < (s : ℝ) ^ 100 := by
      have hs1 : (177976 / 100000 : ℝ) * (2 : ℝ) ^ 45 ≤ (s : ℝ) := by
        have : ((177976 * 2 ^ 45 : ℕ) : ℝ) ≤ ((s * 100000 : ℕ) : ℝ) := Nat.cast_le.mpr h2
        push_cast at this; linarith
      have hs5 : (1785 / 100 : ℝ) ≤ (177976 / 100000 : ℝ) ^ 5 := by norm_num
      have hs20 : (101510 : ℝ) ≤ (1785 / 100 : ℝ) ^ 4 := by norm_num
      have hs100 : (2 : ℝ) ^ 83 < (101510 : ℝ) ^ 5 := by norm_num
      have hchain : (2 : ℝ) ^ 83 < (177976 / 100000 : ℝ) ^ 100 := by
        calc (2 : ℝ) ^ 83 < (101510 : ℝ) ^ 5 := hs100
          _ ≤ ((1785 / 100 : ℝ) ^ 4) ^ 5 := pow_le_pow_left₀ (by positivity) hs20 5
          _ = ((1785 / 100 : ℝ) ^ 5) ^ 4 := by rw [← pow_mul, ← pow_mul]
          _ ≤ (((177976 / 100000 : ℝ) ^ 5) ^ 5) ^ 4 := by
              have := pow_le_pow_left₀ (by positivity) hs5 5
              exact pow_le_pow_left₀ (by positivity) this 4
          _ = (177976 / 100000 : ℝ) ^ 100 := by rw [← pow_mul, ← pow_mul]
      calc (2 : ℝ) ^ 4583 = (2 : ℝ) ^ 83 * ((2 : ℝ) ^ 45) ^ 100 := by
            rw [← pow_mul, ← pow_add]
        _ < (177976 / 100000 : ℝ) ^ 100 * ((2 : ℝ) ^ 45) ^ 100 :=
            mul_lt_mul_of_pos_right hchain (by positivity)
        _ = ((177976 / 100000 : ℝ) * (2 : ℝ) ^ 45) ^ 100 := by rw [← mul_pow]
        _ ≤ (s : ℝ) ^ 100 := pow_le_pow_left₀ (by positivity) hs1 100
    exact_mod_cast hR
  exact ⟨hgt, by omega, hpow100⟩

/-- **[FLAGSHIP A1.4c — Bitcoin `secp256k1` Taproot Symmetric ECDLP `MC ≥ 19` (beats Blueprint `15`!)]:**
Computing `1_{n/4 < k < 3n/4}` from the x-only Taproot pubkey `x(kG) < 2^255` alone requires at least
**19 AND gates** at arbitrary depth — ZERO unproved hypotheses! -/
theorem secp256k1_taproot_sym_ecdlp_mc_ge_19 (C : MCCircuit 255 1)
    (hC : ∀ (k : ZMod Secp256k1.n), k ≠ 0 →
      ∀ (hlt : (affPointX (k.val • Secp256k1.G)).val < 2 ^ 255),
        C.eval (decodeFinBits (affPointX (k.val • Secp256k1.G)).val hlt) ⟨0, Nat.zero_lt_one⟩ =
          taprootMidScalarBit Secp256k1.n k) :
    19 ≤ C.mcSize := by
  have hbase := cofactor_one_taproot_sym_mc_bound secp_p_nat_bounds.1
    (by have := secp_n_nat_bounds.1; omega) (0 : ZMod Secp256k1.p) 7
    Secp256k1.curve_Δ_ne_zero Secp256k1.G Secp256k1.G_ne_zero Secp256k1.n_nsmul_G
    secp_n_nat_bounds.2.2.2.2.1 secp_n_nat_bounds.2.2.2.2.2 secp_p_nat_bounds.2.1
    (by unfold secpL1Bound; positivity) secp_p_walsh_L1_le C hC
  have hB : 12 * Real.sqrt (Secp256k1.p : ℝ) * secpL1Bound + 3 < (2 : ℝ) ^ (255 - 18) := by
    have hmul := sqrt_secp_mul_L1_le
    have h3 : (3 : ℝ) ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ 232 := by
      have h12 : (2 : ℝ) ^ 12 ≤ (2 : ℝ) ^ 232 := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [show (3 : ℝ) ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ 12 by norm_num]
    rw [show (255 - 18 : ℕ) = 237 by rfl, show (2 : ℝ) ^ 237 = (2 : ℝ) ^ 5 * (2 : ℝ) ^ 232 by rw [← pow_add]]
    have hc : 12 * secpC + (1 / 1000 : ℝ) < (2 : ℝ) ^ 5 := by unfold secpC; norm_num
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ 232 by positivity]
  exact mcSize_ge_of_pow_mul_lt (k := 18) (e := 255) hB hbase (by omega)

/-- **[FLAGSHIP A1.4d — `NIST P-521` Taproot Symmetric ECDLP `MC ≥ 44` (beats Blueprint `38`!)]:**
Computing `1_{n/4 < k < 3n/4}` from `x(kG) < 2^520` alone requires at least **44 AND gates** at
arbitrary depth — ZERO unproved hypotheses! -/
theorem p521_taproot_sym_ecdlp_mc_ge_44 (C : MCCircuit 520 1)
    (hC : ∀ (k : ZMod p521_n), k ≠ 0 →
      ∀ (hlt : (affPointX (k.val • p521_G)).val < 2 ^ 520),
        C.eval (decodeFinBits (affPointX (k.val • p521_G)).val hlt) ⟨0, Nat.zero_lt_one⟩ =
          taprootMidScalarBit p521_n k) :
    44 ≤ C.mcSize := by
  have hbase := cofactor_one_taproot_sym_mc_bound p521_p_nat_bounds.1
    (by have := p521_n_nat_bounds.1; omega) (-3 : ZMod p521_p) (p521_b : ZMod p521_p)
    p521_curve_Δ_ne_zero p521_G p521_G_ne_zero p521_n_nsmul_G
    p521_n_nat_bounds.2.2.2.2.1 p521_n_nat_bounds.2.2.2.2.2 p521_p_nat_bounds.2.1
    (by unfold p521L1Bound; positivity) p521_p_walsh_L1_le C hC
  have hB : 12 * Real.sqrt (p521_p : ℝ) * p521L1Bound + 3 < (2 : ℝ) ^ (520 - 43) := by
    have hmul := sqrt_p521_mul_L1_le
    have h3 : (3 : ℝ) ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ 468 := by
      have h12 : (2 : ℝ) ^ 12 ≤ (2 : ℝ) ^ 468 := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [show (3 : ℝ) ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ 12 by norm_num]
    rw [show (520 - 43 : ℕ) = 477 by rfl, show (2 : ℝ) ^ 477 = (2 : ℝ) ^ 9 * (2 : ℝ) ^ 468 by rw [← pow_add]]
    have hc : 12 * p521C + (1 / 1000 : ℝ) < (2 : ℝ) ^ 9 := by unfold p521C; norm_num
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ 468 by positivity]
  exact mcSize_ge_of_pow_mul_lt (k := 43) (e := 520) hB hbase (by omega)

/-- **[FLAGSHIP A1.4e — Bitcoin `secp256k1` BIP-340 `lift_x(x) ↦ lsb(k)` `MC ≥ 18`]:**
Every arbitrary-depth `XOR/AND/1` circuit inverting literal BIP-340 `lift_x(x)` (`y` even!) to `lsb(k)`
on `x < 2^255` uses at least **18 AND gates** — 100% unconditional from `Track21` `E1`, ZERO `G4`! -/
theorem secp256k1_bip340_lift_x_mc_ge_18 (C : MCCircuit 255 1)
    (hC : ∀ (k : ZMod Secp256k1.n), k ≠ 0 →
      (affPointY (k.val • Secp256k1.G)).val % 2 = 0 →
      ∀ (hlt : (affPointX (k.val • Secp256k1.G)).val < 2 ^ 255),
        C.eval (decodeFinBits (affPointX (k.val • Secp256k1.G)).val hlt) ⟨0, Nat.zero_lt_one⟩ =
          decide (k.val % 2 = 1)) :
    18 ≤ C.mcSize := by
  have hbase := cofactor_one_bip340_lift_x_mc_bound secp_p_nat_bounds.1
    (by have := secp_n_nat_bounds.1; omega) (0 : ZMod Secp256k1.p) 7
    Secp256k1.curve_Δ_ne_zero Secp256k1.G Secp256k1.G_ne_zero Secp256k1.n_nsmul_G
    secp_n_nat_bounds.2.2.2.2.1 secp_n_nat_bounds.2.2.2.2.2 secp_p_nat_bounds.2.1
    (by unfold secpL1Bound; positivity) secp_p_walsh_L1_le C hC
  have hB : 30 * Real.sqrt (Secp256k1.p : ℝ) * secpL1Bound + 1 < (2 : ℝ) ^ (255 - 17) := by
    have hmul := sqrt_secp_mul_L1_le
    have h1 : (1 : ℝ) ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ 232 := by
      have h10 : (2 : ℝ) ^ 10 ≤ (2 : ℝ) ^ 232 := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [show (1 : ℝ) ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ 10 by norm_num]
    rw [show (255 - 17 : ℕ) = 238 by rfl, show (2 : ℝ) ^ 238 = (2 : ℝ) ^ 6 * (2 : ℝ) ^ 232 by rw [← pow_add]]
    have hc : 30 * secpC + (1 / 1000 : ℝ) < (2 : ℝ) ^ 6 := by unfold secpC; norm_num
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ 232 by positivity]
  exact mcSize_ge_of_pow_mul_lt (k := 17) (e := 255) hB hbase (by omega)

/-- **[FLAGSHIP A1.4f — `NIST P-521` BIP-340 `lift_x(x) ↦ lsb(k)` `MC ≥ 43`]:**
Every arbitrary-depth `XOR/AND/1` circuit inverting literal `NIST P-521` `lift_x(x)` (`y` even!) to `lsb(k)`
on `x < 2^520` uses at least **43 AND gates** — 100% unconditional from `Track21` `E1`, ZERO `G4`! -/
theorem p521_bip340_lift_x_mc_ge_43 (C : MCCircuit 520 1)
    (hC : ∀ (k : ZMod p521_n), k ≠ 0 →
      (affPointY (k.val • p521_G)).val % 2 = 0 →
      ∀ (hlt : (affPointX (k.val • p521_G)).val < 2 ^ 520),
        C.eval (decodeFinBits (affPointX (k.val • p521_G)).val hlt) ⟨0, Nat.zero_lt_one⟩ =
          decide (k.val % 2 = 1)) :
    43 ≤ C.mcSize := by
  have hbase := cofactor_one_bip340_lift_x_mc_bound p521_p_nat_bounds.1
    (by have := p521_n_nat_bounds.1; omega) (-3 : ZMod p521_p) (p521_b : ZMod p521_p)
    p521_curve_Δ_ne_zero p521_G p521_G_ne_zero p521_n_nsmul_G
    p521_n_nat_bounds.2.2.2.2.1 p521_n_nat_bounds.2.2.2.2.2 p521_p_nat_bounds.2.1
    (by unfold p521L1Bound; positivity) p521_p_walsh_L1_le C hC
  have hB : 30 * Real.sqrt (p521_p : ℝ) * p521L1Bound + 1 < (2 : ℝ) ^ (520 - 42) := by
    have hmul := sqrt_p521_mul_L1_le
    have h1 : (1 : ℝ) ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ 468 := by
      have h10 : (2 : ℝ) ^ 10 ≤ (2 : ℝ) ^ 468 := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [show (1 : ℝ) ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ 10 by norm_num]
    rw [show (520 - 42 : ℕ) = 478 by rfl, show (2 : ℝ) ^ 478 = (2 : ℝ) ^ 10 * (2 : ℝ) ^ 468 by rw [← pow_add]]
    have hc : 30 * p521C + (1 / 1000 : ℝ) < (2 : ℝ) ^ 10 := by unfold p521C; norm_num
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ 468 by positivity]
  exact mcSize_ge_of_pow_mul_lt (k := 42) (e := 520) hB hbase (by omega)

/-- **[FLAGSHIP A1.4g — Bitcoin `secp256k1` Scalar Mult LSB `k ↦ x_0(kG)` `MC ≥ 20` (beats Blueprint `15`!)]:** -/
theorem secp256k1_smul_x_lsb_mc_ge_20 (C : MCCircuit 255 1)
    (hC : ∀ k : Fin 255 → Bool, k ≠ (fun _ => false) →
      C.eval k ⟨0, Nat.zero_lt_one⟩ = decide ((affPointX (bitDecode k • Secp256k1.G)).val % 2 = 1)) :
    20 ≤ C.mcSize := by
  have hbase := cofactor_one_smul_x_lsb_mc_bound secp_p_nat_bounds.1 (0 : ZMod Secp256k1.p) 7
    Secp256k1.curve_Δ_ne_zero Secp256k1.G Secp256k1.G_ne_zero Secp256k1.n_nsmul_G
    secp_n_nat_bounds.2.2.2.2.1 secp_n_nat_bounds.2.2.2.2.2 secp_n_nat_bounds.2.1
    (by unfold secpL1Bound; positivity) secp_n_walsh_L1_le C hC
  have hB : 9 * Real.sqrt (Secp256k1.p : ℝ) * secpL1Bound + 1 < (2 : ℝ) ^ (255 - 19) := by
    have hmul := sqrt_secp_mul_L1_le
    have h1 : (1 : ℝ) ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ 232 := by
      have h10 : (2 : ℝ) ^ 10 ≤ (2 : ℝ) ^ 232 := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [show (1 : ℝ) ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ 10 by norm_num]
    rw [show (255 - 19 : ℕ) = 236 by rfl, show (2 : ℝ) ^ 236 = (2 : ℝ) ^ 4 * (2 : ℝ) ^ 232 by rw [← pow_add]]
    have hc : 9 * secpC + (1 / 1000 : ℝ) < (2 : ℝ) ^ 4 := by unfold secpC; norm_num
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ 232 by positivity]
  exact mcSize_ge_of_pow_mul_lt (k := 19) (e := 255) hB hbase (by omega)

/-- **[FLAGSHIP A1.4h — Bitcoin `secp256k1` Scalar Mult MSB `k ↦ x_{255}(kG)` `MC ≥ 20` (beats Blueprint `15`!)]:** -/
theorem secp256k1_smul_x_msb_mc_ge_20 (C : MCCircuit 255 1)
    (hC : ∀ k : Fin 255 → Bool, k ≠ (fun _ => false) →
      C.eval k ⟨0, Nat.zero_lt_one⟩ =
        decide (((affPointX (bitDecode k • Secp256k1.G)).val / 2 ^ 255) % 2 = 1)) :
    20 ≤ C.mcSize := by
  have hbase := cofactor_one_smul_x_msb_mc_bound secp_p_nat_bounds.1
    (by have := secp_n_nat_bounds.1; omega) (0 : ZMod Secp256k1.p) 7
    Secp256k1.curve_Δ_ne_zero Secp256k1.G Secp256k1.G_ne_zero Secp256k1.n_nsmul_G
    secp_n_nat_bounds.2.2.2.2.1 secp_n_nat_bounds.2.2.2.2.2
    secp_p_nat_bounds.2.2.1 secp_n_nat_bounds.2.1
    (by unfold secpL1Bound; positivity) secp_n_walsh_L1_le C hC
  have hgap : 2 ^ 256 - Secp256k1.p ≤ 2 ^ 33 := by decide
  have hB : 9 * Real.sqrt (Secp256k1.p : ℝ) * secpL1Bound + 1 +
      8 * ((2 ^ 256 - Secp256k1.p : ℕ) : ℝ) < (2 : ℝ) ^ (255 - 19) := by
    have hmul := sqrt_secp_mul_L1_le
    have htail : 1 + 8 * ((2 ^ 256 - Secp256k1.p : ℕ) : ℝ) ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ 232 := by
      have hgR : ((2 ^ 256 - Secp256k1.p : ℕ) : ℝ) ≤ (2 : ℝ) ^ 33 := by exact_mod_cast hgap
      have h50 : (2 : ℝ) ^ 50 ≤ (2 : ℝ) ^ 232 := pow_le_pow_right₀ (by norm_num) (by omega)
      calc 1 + 8 * ((2 ^ 256 - Secp256k1.p : ℕ) : ℝ)
          ≤ 1 + 8 * (2 : ℝ) ^ 33 := by linarith
        _ ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ 50 := by norm_num
        _ ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ 232 := by linarith
    rw [show (255 - 19 : ℕ) = 236 by rfl, show (2 : ℝ) ^ 236 = (2 : ℝ) ^ 4 * (2 : ℝ) ^ 232 by rw [← pow_add]]
    have hc : 9 * secpC + (1 / 1000 : ℝ) < (2 : ℝ) ^ 4 := by unfold secpC; norm_num
    calc 9 * Real.sqrt (Secp256k1.p : ℝ) * secpL1Bound + 1 + 8 * ((2 ^ 256 - Secp256k1.p : ℕ) : ℝ)
        ≤ 9 * (secpC * (2 : ℝ) ^ 232) + (1 / 1000 : ℝ) * (2 : ℝ) ^ 232 := by linarith
      _ = (9 * secpC + 1 / 1000) * (2 : ℝ) ^ 232 := by rw [← mul_assoc, ← add_mul]
      _ < (2 : ℝ) ^ 4 * (2 : ℝ) ^ 232 := mul_lt_mul_of_pos_right hc (by positivity)
  exact mcSize_ge_of_pow_mul_lt (k := 19) (e := 255) hB hbase (by omega)

/-- **[FLAGSHIP A1.4i — Bitcoin `secp256k1` Scalar Mult EVERY Bit `j < 256`, `k ↦ x_j(kG)` `MC ≥ 12` (beats Blueprint `9`!)]:** -/
theorem secp256k1_smul_x_any_bit_mc_ge_12 (j : ℕ) (hj : j < 256) (C : MCCircuit 255 1)
    (hC : ∀ k : Fin 255 → Bool, k ≠ (fun _ => false) →
      C.eval k ⟨0, Nat.zero_lt_one⟩ =
        decide (((affPointX (bitDecode k • Secp256k1.G)).val / 2 ^ j) % 2 = 1)) :
    12 ≤ C.mcSize := by
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · simp only [pow_zero, Nat.div_one] at hC
    exact (by omega : 12 ≤ 20).trans (secp256k1_smul_x_lsb_mc_ge_20 C hC)
  · have hbase := cofactor_one_smul_x_any_bit_mc_bound (j := j) secp_p_nat_bounds.1
      (0 : ZMod Secp256k1.p) 7 Secp256k1.curve_Δ_ne_zero Secp256k1.G Secp256k1.G_ne_zero
      Secp256k1.n_nsmul_G secp_n_nat_bounds.2.2.2.2.1 secp_n_nat_bounds.2.2.2.2.2
      secp_p_nat_bounds.2.1 secp_p_nat_bounds.2.2.1 secp_n_nat_bounds.2.1
      hjpos (by omega) (by unfold secpL1Bound; positivity) secp_n_walsh_L1_le C hC
    have hdc_ge : (99 / 200 : ℝ) ≤ 1 / 2 - (1 / 2) * (((2 ^ 256 - Secp256k1.p : ℕ) : ℝ) / (Secp256k1.p : ℝ)) := by
      have hppos : (0 : ℝ) < Secp256k1.p := Nat.cast_pos.mpr (by have := secp_p_nat_bounds.1; omega)
      have h100 : 100 * ((2 ^ 256 - Secp256k1.p : ℕ) : ℝ) ≤ (Secp256k1.p : ℝ) := by
        exact_mod_cast secp_p_nat_bounds.2.2.2.2
      have hdiv : ((2 ^ 256 - Secp256k1.p : ℕ) : ℝ) / (Secp256k1.p : ℝ) ≤ 1 / 100 := by
        rw [div_le_div_iff₀ hppos (by norm_num)]; linarith
      linarith
    have hgap : 2 ^ 256 - Secp256k1.p ≤ 2 ^ 33 := by decide
    have hlog := log_secp_p_le
    have hmul := sqrt_secp_mul_L1_le
    have htail : ((2 ^ 256 - Secp256k1.p : ℕ) : ℝ) + 1 / 2 ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ 232 := by
      have hgR : ((2 ^ 256 - Secp256k1.p : ℕ) : ℝ) ≤ (2 : ℝ) ^ 33 := by exact_mod_cast hgap
      have h50 : (2 : ℝ) ^ 50 ≤ (2 : ℝ) ^ 232 := pow_le_pow_right₀ (by norm_num) (by omega)
      calc ((2 ^ 256 - Secp256k1.p : ℕ) : ℝ) + 1 / 2
          ≤ (2 : ℝ) ^ 33 + 1 / 2 := add_le_add hgR (le_refl (1 / 2 : ℝ))
        _ ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ 50 := by norm_num
        _ ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ 232 := mul_le_mul_of_nonneg_left h50 (by norm_num)
    have hRHS_le : (9 / 2 : ℝ) * Real.sqrt (Secp256k1.p : ℝ) * secpL1Bound *
          (Real.log (Secp256k1.p : ℝ) + 3) + ((2 ^ 256 - Secp256k1.p : ℕ) : ℝ) + 1 / 2 ≤
        ((9 / 2 : ℝ) * 181 * secpC + 1 / 1000) * (2 : ℝ) ^ 232 := by
      have h1 : Real.sqrt (Secp256k1.p : ℝ) * secpL1Bound * (Real.log (Secp256k1.p : ℝ) + 3) ≤
          (secpC * (2 : ℝ) ^ 232) * 181 := by
        have hnn1 : 0 ≤ Real.sqrt (Secp256k1.p : ℝ) * secpL1Bound := by unfold secpL1Bound; positivity
        have hnn2 : 0 ≤ Real.log (Secp256k1.p : ℝ) + 3 := by
          have : 0 ≤ Real.log (Secp256k1.p : ℝ) := Real.log_nonneg (by exact_mod_cast (by have := secp_p_nat_bounds.1; omega : 1 ≤ Secp256k1.p))
          linarith
        exact mul_le_mul hmul (by linarith) hnn2 (by unfold secpC; positivity)
      linarith
    have hcomb : (2 : ℝ) ^ 255 ≤ (2 : ℝ) ^ C.mcSize *
        (((200 / 99 : ℝ) * ((9 / 2 : ℝ) * 181 * secpC + 1 / 1000)) * (2 : ℝ) ^ 232) := by
      have h1 : (99 / 200 : ℝ) * (2 : ℝ) ^ 255 ≤ (2 : ℝ) ^ C.mcSize *
          (((9 / 2 : ℝ) * 181 * secpC + 1 / 1000) * (2 : ℝ) ^ 232) := by
        calc (99 / 200 : ℝ) * (2 : ℝ) ^ 255
            ≤ (1 / 2 - (1 / 2) * (((2 ^ 256 - Secp256k1.p : ℕ) : ℝ) / (Secp256k1.p : ℝ))) * (2 : ℝ) ^ 255 :=
              mul_le_mul_of_nonneg_right hdc_ge (by positivity)
          _ ≤ (2 : ℝ) ^ C.mcSize * _ := hbase
          _ ≤ (2 : ℝ) ^ C.mcSize * (((9 / 2 : ℝ) * 181 * secpC + 1 / 1000) * (2 : ℝ) ^ 232) :=
              mul_le_mul_of_nonneg_left hRHS_le (by positivity)
      linarith
    have hB : ((200 / 99 : ℝ) * ((9 / 2 : ℝ) * 181 * secpC + 1 / 1000)) * (2 : ℝ) ^ 232 <
        (2 : ℝ) ^ (255 - 11) := by
      rw [show (255 - 11 : ℕ) = 244 by rfl, show (2 : ℝ) ^ 244 = (2 : ℝ) ^ 12 * (2 : ℝ) ^ 232 by rw [← pow_add]]
      have hc : (200 / 99 : ℝ) * ((9 / 2 : ℝ) * 181 * secpC + 1 / 1000) < (2 : ℝ) ^ 12 := by
        unfold secpC; norm_num
      nlinarith [show (0 : ℝ) < (2 : ℝ) ^ 232 by positivity]
    exact mcSize_ge_of_pow_mul_lt (k := 11) (e := 255) hB hcomb (by omega)

/-- **[FLAGSHIP A1.4j — `NIST P-521` Scalar Mult LSB `k ↦ x_0(kG)` `MC ≥ 45` (beats Blueprint `38`!)]:** -/
theorem p521_smul_x_lsb_mc_ge_45 (C : MCCircuit 520 1)
    (hC : ∀ k : Fin 520 → Bool, k ≠ (fun _ => false) →
      C.eval k ⟨0, Nat.zero_lt_one⟩ = decide ((affPointX (bitDecode k • p521_G)).val % 2 = 1)) :
    45 ≤ C.mcSize := by
  have hbase := cofactor_one_smul_x_lsb_mc_bound p521_p_nat_bounds.1 (-3 : ZMod p521_p)
    (p521_b : ZMod p521_p) p521_curve_Δ_ne_zero p521_G p521_G_ne_zero p521_n_nsmul_G
    p521_n_nat_bounds.2.2.2.2.1 p521_n_nat_bounds.2.2.2.2.2 p521_n_nat_bounds.2.1
    (by unfold p521L1Bound; positivity) p521_n_walsh_L1_le C hC
  have hB : 9 * Real.sqrt (p521_p : ℝ) * p521L1Bound + 1 < (2 : ℝ) ^ (520 - 44) := by
    have hmul := sqrt_p521_mul_L1_le
    have h1 : (1 : ℝ) ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ 468 := by
      have h10 : (2 : ℝ) ^ 10 ≤ (2 : ℝ) ^ 468 := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [show (1 : ℝ) ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ 10 by norm_num]
    rw [show (520 - 44 : ℕ) = 476 by rfl, show (2 : ℝ) ^ 476 = (2 : ℝ) ^ 8 * (2 : ℝ) ^ 468 by rw [← pow_add]]
    have hc : 9 * p521C + (1 / 1000 : ℝ) < (2 : ℝ) ^ 8 := by unfold p521C; norm_num
    calc 9 * Real.sqrt (p521_p : ℝ) * p521L1Bound + 1
        ≤ 9 * (p521C * (2 : ℝ) ^ 468) + (1 / 1000 : ℝ) * (2 : ℝ) ^ 468 := by linarith
      _ = (9 * p521C + 1 / 1000) * (2 : ℝ) ^ 468 := by rw [← mul_assoc, ← add_mul]
      _ < (2 : ℝ) ^ 8 * (2 : ℝ) ^ 468 := mul_lt_mul_of_pos_right hc (by positivity)
  exact mcSize_ge_of_pow_mul_lt (k := 44) (e := 520) hB hbase (by omega)

/-- **[FLAGSHIP A1.4k — `NIST P-521` Scalar Mult MSB `k ↦ x_{520}(kG)` `MC ≥ 45` (beats Blueprint `38`!)]:** -/
theorem p521_smul_x_msb_mc_ge_45 (C : MCCircuit 520 1)
    (hC : ∀ k : Fin 520 → Bool, k ≠ (fun _ => false) →
      C.eval k ⟨0, Nat.zero_lt_one⟩ =
        decide (((affPointX (bitDecode k • p521_G)).val / 2 ^ 520) % 2 = 1)) :
    45 ≤ C.mcSize := by
  have hbase := cofactor_one_smul_x_msb_mc_bound p521_p_nat_bounds.1
    (by have := p521_n_nat_bounds.1; omega) (-3 : ZMod p521_p) (p521_b : ZMod p521_p)
    p521_curve_Δ_ne_zero p521_G p521_G_ne_zero p521_n_nsmul_G
    p521_n_nat_bounds.2.2.2.2.1 p521_n_nat_bounds.2.2.2.2.2
    p521_p_nat_bounds.2.2.1 p521_n_nat_bounds.2.1
    (by unfold p521L1Bound; positivity) p521_n_walsh_L1_le C hC
  have hgap : 2 ^ 521 - p521_p = 1 := by decide
  have hB : 9 * Real.sqrt (p521_p : ℝ) * p521L1Bound + 1 +
      8 * ((2 ^ 521 - p521_p : ℕ) : ℝ) < (2 : ℝ) ^ (520 - 44) := by
    have hmul := sqrt_p521_mul_L1_le
    rw [hgap]
    have htail : (1 : ℝ) + 8 * ((1 : ℕ) : ℝ) ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ 468 := by
      have h14 : (2 : ℝ) ^ 14 ≤ (2 : ℝ) ^ 468 := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [show (1 : ℝ) + 8 * ((1 : ℕ) : ℝ) ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ 14 by norm_num]
    rw [show (520 - 44 : ℕ) = 476 by rfl, show (2 : ℝ) ^ 476 = (2 : ℝ) ^ 8 * (2 : ℝ) ^ 468 by rw [← pow_add]]
    have hc : 9 * p521C + (1 / 1000 : ℝ) < (2 : ℝ) ^ 8 := by unfold p521C; norm_num
    calc 9 * Real.sqrt (p521_p : ℝ) * p521L1Bound + 1 + 8 * ((1 : ℕ) : ℝ)
        ≤ 9 * (p521C * (2 : ℝ) ^ 468) + (1 / 1000 : ℝ) * (2 : ℝ) ^ 468 := by linarith
      _ = (9 * p521C + 1 / 1000) * (2 : ℝ) ^ 468 := by rw [← mul_assoc, ← add_mul]
      _ < (2 : ℝ) ^ 8 * (2 : ℝ) ^ 468 := mul_lt_mul_of_pos_right hc (by positivity)
  exact mcSize_ge_of_pow_mul_lt (k := 44) (e := 520) hB hbase (by omega)

/-- **[FLAGSHIP A1.4l — `NIST P-521` Scalar Mult EVERY Bit `j < 521`, `k ↦ x_j(kG)` `MC ≥ 36` (beats Blueprint `32`!)]:** -/
theorem p521_smul_x_any_bit_mc_ge_36 (j : ℕ) (hj : j < 521) (C : MCCircuit 520 1)
    (hC : ∀ k : Fin 520 → Bool, k ≠ (fun _ => false) →
      C.eval k ⟨0, Nat.zero_lt_one⟩ =
        decide (((affPointX (bitDecode k • p521_G)).val / 2 ^ j) % 2 = 1)) :
    36 ≤ C.mcSize := by
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · simp only [pow_zero, Nat.div_one] at hC
    exact (by omega : 36 ≤ 45).trans (p521_smul_x_lsb_mc_ge_45 C hC)
  · have hbase := cofactor_one_smul_x_any_bit_mc_bound (j := j) p521_p_nat_bounds.1
      (-3 : ZMod p521_p) (p521_b : ZMod p521_p) p521_curve_Δ_ne_zero p521_G p521_G_ne_zero
      p521_n_nsmul_G p521_n_nat_bounds.2.2.2.2.1 p521_n_nat_bounds.2.2.2.2.2
      p521_p_nat_bounds.2.1 p521_p_nat_bounds.2.2.1 p521_n_nat_bounds.2.1
      hjpos (by omega) (by unfold p521L1Bound; positivity) p521_n_walsh_L1_le C hC
    have hdc_ge : (99 / 200 : ℝ) ≤ 1 / 2 - (1 / 2) * (((2 ^ 521 - p521_p : ℕ) : ℝ) / (p521_p : ℝ)) := by
      have hppos : (0 : ℝ) < p521_p := Nat.cast_pos.mpr (by have := p521_p_nat_bounds.1; omega)
      have h100 : 100 * ((2 ^ 521 - p521_p : ℕ) : ℝ) ≤ (p521_p : ℝ) := by
        exact_mod_cast p521_p_nat_bounds.2.2.2.2
      have hdiv : ((2 ^ 521 - p521_p : ℕ) : ℝ) / (p521_p : ℝ) ≤ 1 / 100 := by
        rw [div_le_div_iff₀ hppos (by norm_num)]; linarith
      linarith
    have hgap : 2 ^ 521 - p521_p = 1 := by decide
    have hlog := log_p521_p_le
    have hmul := sqrt_p521_mul_L1_le
    have htail : ((2 ^ 521 - p521_p : ℕ) : ℝ) + 1 / 2 ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ 468 := by
      rw [hgap]
      have h12 : (2 : ℝ) ^ 12 ≤ (2 : ℝ) ^ 468 := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [show ((1 : ℕ) : ℝ) + 1 / 2 ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ 12 by norm_num]
    have hRHS_le : (9 / 2 : ℝ) * Real.sqrt (p521_p : ℝ) * p521L1Bound *
          (Real.log (p521_p : ℝ) + 3) + ((2 ^ 521 - p521_p : ℕ) : ℝ) + 1 / 2 ≤
        ((9 / 2 : ℝ) * 365 * p521C + 1 / 1000) * (2 : ℝ) ^ 468 := by
      have h1 : Real.sqrt (p521_p : ℝ) * p521L1Bound * (Real.log (p521_p : ℝ) + 3) ≤
          (p521C * (2 : ℝ) ^ 468) * 365 := by
        have hnn2 : 0 ≤ Real.log (p521_p : ℝ) + 3 := by
          have : 0 ≤ Real.log (p521_p : ℝ) := Real.log_nonneg (by exact_mod_cast (by have := p521_p_nat_bounds.1; omega : 1 ≤ p521_p))
          linarith
        exact mul_le_mul hmul (by linarith) hnn2 (by unfold p521C; positivity)
      linarith
    have hcomb : (2 : ℝ) ^ 520 ≤ (2 : ℝ) ^ C.mcSize *
        (((200 / 99 : ℝ) * ((9 / 2 : ℝ) * 365 * p521C + 1 / 1000)) * (2 : ℝ) ^ 468) := by
      have h1 : (99 / 200 : ℝ) * (2 : ℝ) ^ 520 ≤ (2 : ℝ) ^ C.mcSize *
          (((9 / 2 : ℝ) * 365 * p521C + 1 / 1000) * (2 : ℝ) ^ 468) := by
        calc (99 / 200 : ℝ) * (2 : ℝ) ^ 520
            ≤ (1 / 2 - (1 / 2) * (((2 ^ 521 - p521_p : ℕ) : ℝ) / (p521_p : ℝ))) * (2 : ℝ) ^ 520 :=
              mul_le_mul_of_nonneg_right hdc_ge (by positivity)
          _ ≤ (2 : ℝ) ^ C.mcSize * _ := hbase
          _ ≤ (2 : ℝ) ^ C.mcSize * (((9 / 2 : ℝ) * 365 * p521C + 1 / 1000) * (2 : ℝ) ^ 468) :=
              mul_le_mul_of_nonneg_left hRHS_le (by positivity)
      linarith
    have hB : ((200 / 99 : ℝ) * ((9 / 2 : ℝ) * 365 * p521C + 1 / 1000)) * (2 : ℝ) ^ 468 <
        (2 : ℝ) ^ (520 - 35) := by
      rw [show (520 - 35 : ℕ) = 485 by rfl, show (2 : ℝ) ^ 485 = (2 : ℝ) ^ 17 * (2 : ℝ) ^ 468 by rw [← pow_add]]
      have hc : (200 / 99 : ℝ) * ((9 / 2 : ℝ) * 365 * p521C + 1 / 1000) < (2 : ℝ) ^ 17 := by
        unfold p521C; norm_num
      nlinarith [show (0 : ℝ) < (2 : ℝ) ^ 468 by positivity]
    exact mcSize_ge_of_pow_mul_lt (k := 35) (e := 520) hB hcomb (by omega)

end Section4BitcoinAndP521Flagships

/-! ## Section 5: Tier A-II (`A2.1` Arbitrary Bit-Partition `signRank`/`UPP`, `A2.2` Multi-Output `k ↦ x_{0..d-1}(kG)` via `Track25`, & Unified Master Capstone) -/

section Section5TierA2AndCapstone

open RhoFloor.Secp256k1
open RhoFloor.BitcoinPQShrincsVsP521Floor
open RhoFloor.P521UnconditionalECPP
open RhoFloor.P521UnconditionalWeil
open RhoFloor.WeilCharSumEngine
open RhoFloor.ForsterSignRankFloor
open RhoFloor.GoldreichLevin
open RhoFloor.Frontier.Track21 (shortWeierstrass affPointX affPointY)

/-! ### 5.1 `A2.1` — Arbitrary Bit-Partition `signRank(isValidX)` & Unbounded-Error `UPP` Floors -/

/-- Left-player bit-vector type for an arbitrary subset `S ⊆ Fin m` of bit coordinates:
supported strictly inside `S` (zero outside `S`), of cardinality `2 ^ S.card`. -/
def PartitionLeft {m : ℕ} (S : Finset (Fin m)) : Type :=
  {u : Fin m → Bool // ∀ j : Fin m, j ∉ S → u j = false}

/-- Right-player bit-vector type for the complement `Sᶜ`:
supported strictly outside `S` (zero inside `S`), of cardinality `2 ^ (m - S.card)`. -/
def PartitionRight {m : ℕ} (S : Finset (Fin m)) : Type :=
  {v : Fin m → Bool // ∀ j : Fin m, j ∈ S → v j = false}

noncomputable instance instFintypePartitionLeft {m : ℕ} (S : Finset (Fin m)) :
    Fintype (PartitionLeft S) := by
  unfold PartitionLeft; infer_instance

noncomputable instance instFintypePartitionRight {m : ℕ} (S : Finset (Fin m)) :
    Fintype (PartitionRight S) := by
  unfold PartitionRight; infer_instance

/-- Merge Alice's bit vector on `S` with Bob's bit vector on `Sᶜ`. -/
def mergePartitionBits {m : ℕ} (S : Finset (Fin m))
    (u : PartitionLeft S) (v : PartitionRight S) : Fin m → Bool :=
  fun j => if j ∈ S then u.1 j else v.1 j

lemma card_partitionLeft {m : ℕ} (S : Finset (Fin m)) :
    Fintype.card (PartitionLeft S) = 2 ^ S.card := by
  let e : PartitionLeft S ≃ (S → Bool) :=
    { toFun := fun u j => u.1 j.1
      invFun := fun f => ⟨fun j => if hj : j ∈ S then f ⟨j, hj⟩ else false,
        fun j hj => dite_eq_right hj⟩
      left_inv := fun u => Subtype.ext <| funext fun j => by
        by_cases hj : j ∈ S
        · simp [hj]
        · simp [hj, u.2 j hj]
      right_inv := fun f => funext fun j => by simp [j.2] }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]

lemma card_partitionRight {m : ℕ} (S : Finset (Fin m)) :
    Fintype.card (PartitionRight S) = 2 ^ (m - S.card) := by
  set Sc : Finset (Fin m) := Sᶜ
  let e : PartitionRight S ≃ (Sc → Bool) :=
    { toFun := fun v j => v.1 j.1
      invFun := fun f => ⟨fun j => if hj : j ∈ Sc then f ⟨j, hj⟩ else false,
        fun j hj => dite_eq_right (by simpa [Sc] using hj)⟩
      left_inv := fun v => Subtype.ext <| funext fun j => by
        by_cases hj : j ∈ S
        · have hnot : j ∉ Sc := by simpa [Sc] using hj
          simp [hnot, v.2 j hj]
        · have hmem : j ∈ Sc := by simpa [Sc] using hj
          simp [hmem]
      right_inv := fun f => funext fun j => by simp [j.2] }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  simp [Sc, Finset.card_compl, Fintype.card_fin]

lemma bitDecode_mergePartitionBits {m : ℕ} (S : Finset (Fin m))
    (u : PartitionLeft S) (v : PartitionRight S) :
    bitDecode (mergePartitionBits S u v) = bitDecode u.1 + bitDecode v.1 := by
  unfold bitDecode mergePartitionBits
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ S
  · simp [hj, v.2 j hj]
  · simp [hj, u.2 j hj]

/-- Elementary Gershgorin `HasOpNormLe` bound from Gram row-sum ceiling:
if `∑_{y₂} |∑_x M x y₁ * M x y₂| ≤ R` for every `y₁`, then `HasOpNormLe M √R`. -/
lemma hasOpNormLe_of_gram_rowSum_le {X Y : Type*} [Fintype X] [Fintype Y]
    (M : Matrix X Y ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hrow : ∀ y₁ : Y, ∑ y₂ : Y, |∑ x : X, M x y₁ * M x y₂| ≤ R) :
    HasOpNormLe M (Real.sqrt R) := by
  refine ⟨Real.sqrt_nonneg R, fun v => ?_⟩
  rw [Real.sq_sqrt hR]
  set G : Y → Y → ℝ := fun y₁ y₂ => ∑ x : X, M x y₁ * M x y₂
  have hsymm : ∀ y₁ y₂ : Y, G y₁ y₂ = G y₂ y₁ := fun y₁ y₂ =>
    Finset.sum_congr rfl fun x _ => mul_comm _ _
  have hexpand : (∑ x : X, (∑ y : Y, M x y * v y) ^ 2) =
      ∑ y₁ : Y, ∑ y₂ : Y, G y₁ y₂ * (v y₁ * v y₂) := by
    calc (∑ x : X, (∑ y : Y, M x y * v y) ^ 2)
        = ∑ x : X, (∑ y₁ : Y, M x y₁ * v y₁) * (∑ y₂ : Y, M x y₂ * v y₂) := by
            simp_rw [sq]
      _ = ∑ x : X, ∑ y₁ : Y, ∑ y₂ : Y, (M x y₁ * M x y₂) * (v y₁ * v y₂) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun y₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y₂ _ => by ring
      _ = ∑ y₁ : Y, ∑ y₂ : Y, G y₁ y₂ * (v y₁ * v y₂) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y₂ _ => ?_
            rw [← Finset.sum_mul]
  have hpt : ∀ y₁ y₂ : Y,
      G y₁ y₂ * (v y₁ * v y₂) ≤ |G y₁ y₂| * ((v y₁ ^ 2 + v y₂ ^ 2) / 2) := by
    intro y₁ y₂
    have habs_mul : |v y₁ * v y₂| ≤ (v y₁ ^ 2 + v y₂ ^ 2) / 2 := by
      rcases le_or_gt 0 (v y₁ * v y₂) with h | h
      · rw [abs_of_nonneg h]; nlinarith [sq_nonneg (v y₁ - v y₂)]
      · rw [abs_of_neg h]; nlinarith [sq_nonneg (v y₁ + v y₂)]
    calc G y₁ y₂ * (v y₁ * v y₂)
        ≤ |G y₁ y₂ * (v y₁ * v y₂)| := le_abs_self _
      _ = |G y₁ y₂| * |v y₁ * v y₂| := abs_mul _ _
      _ ≤ |G y₁ y₂| * ((v y₁ ^ 2 + v y₂ ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left habs_mul (abs_nonneg _)
  have h1 : (∑ y₁ : Y, ∑ y₂ : Y, |G y₁ y₂| * (v y₁ ^ 2 / 2)) ≤ (R / 2) * ∑ y : Y, v y ^ 2 := by
    calc (∑ y₁ : Y, ∑ y₂ : Y, |G y₁ y₂| * (v y₁ ^ 2 / 2))
        = ∑ y₁ : Y, (∑ y₂ : Y, |G y₁ y₂|) * (v y₁ ^ 2 / 2) := by
            refine Finset.sum_congr rfl fun y₁ _ => (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ y₁ : Y, R * (v y₁ ^ 2 / 2) :=
            Finset.sum_le_sum fun y₁ _ => mul_le_mul_of_nonneg_right (hrow y₁) (by positivity)
      _ = (R / 2) * ∑ y : Y, v y ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
  have h2 : (∑ y₁ : Y, ∑ y₂ : Y, |G y₁ y₂| * (v y₂ ^ 2 / 2)) ≤ (R / 2) * ∑ y : Y, v y ^ 2 := by
    rw [Finset.sum_comm]
    calc (∑ y₂ : Y, ∑ y₁ : Y, |G y₁ y₂| * (v y₂ ^ 2 / 2))
        = ∑ y₂ : Y, (∑ y₁ : Y, |G y₂ y₁|) * (v y₂ ^ 2 / 2) := by
            refine Finset.sum_congr rfl fun y₂ _ => ?_
            rw [← Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun y₁ _ => by rw [hsymm]
      _ ≤ ∑ y₂ : Y, R * (v y₂ ^ 2 / 2) :=
            Finset.sum_le_sum fun y₂ _ => mul_le_mul_of_nonneg_right (hrow y₂) (by positivity)
      _ = (R / 2) * ∑ y : Y, v y ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
  rw [hexpand]
  calc (∑ y₁ : Y, ∑ y₂ : Y, G y₁ y₂ * (v y₁ * v y₂))
      ≤ ∑ y₁ : Y, ∑ y₂ : Y, |G y₁ y₂| * ((v y₁ ^ 2 + v y₂ ^ 2) / 2) :=
        Finset.sum_le_sum fun y₁ _ => Finset.sum_le_sum fun y₂ _ => hpt y₁ y₂
    _ = (∑ y₁ : Y, ∑ y₂ : Y, |G y₁ y₂| * (v y₁ ^ 2 / 2)) +
        (∑ y₁ : Y, ∑ y₂ : Y, |G y₁ y₂| * (v y₂ ^ 2 / 2)) := by
          simp_rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => by ring
    _ ≤ (R / 2) * (∑ y : Y, v y ^ 2) + (R / 2) * (∑ y : Y, v y ^ 2) := add_le_add h1 h2
    _ = R * ∑ y : Y, v y ^ 2 := by ring

/-- Polymorphic Gershgorin operator-norm bound for any sign matrix with uniform off-diagonal Gram bound `B_off`. -/
lemma hasOpNormLe_of_signMatrix_offdiag_le {X Y : Type*} [Fintype X] [Fintype Y]
    {M : Matrix X Y ℝ} (hM : IsSignMatrix M) {B_off R : ℝ} (hB_nn : 0 ≤ B_off)
    (hoff : ∀ y₁ y₂ : Y, y₁ ≠ y₂ → |∑ x : X, M x y₁ * M x y₂| ≤ B_off)
    (hR_eq : (Fintype.card X : ℝ) + (Fintype.card Y : ℝ) * B_off ≤ R) :
    HasOpNormLe M (Real.sqrt R) := by
  have hR_nn : 0 ≤ R := by
    have : 0 ≤ (Fintype.card X : ℝ) + (Fintype.card Y : ℝ) * B_off := by positivity
    linarith
  refine hasOpNormLe_of_gram_rowSum_le M R hR_nn fun y₁ => ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y₁)]
  have hdiag : |∑ x : X, M x y₁ * M x y₁| = (Fintype.card X : ℝ) := by
    have hsq : ∀ x : X, M x y₁ * M x y₁ = 1 := fun x => by rw [← sq]; exact hM.sq_eq_one x y₁
    simp_rw [hsq]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, abs_of_nonneg (Nat.cast_nonneg _)]
  have hrest : ∑ y₂ ∈ Finset.univ.erase y₁, |∑ x : X, M x y₁ * M x y₂| ≤ (Fintype.card Y : ℝ) * B_off := by
    calc ∑ y₂ ∈ Finset.univ.erase y₁, |∑ x : X, M x y₁ * M x y₂|
        ≤ ∑ _y₂ ∈ Finset.univ.erase y₁, B_off :=
          Finset.sum_le_sum fun y₂ hy₂ => hoff y₁ y₂ (Finset.mem_erase.mp hy₂).1.symm
      _ = ((Finset.univ.erase y₁).card : ℝ) * B_off := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card Y : ℝ) * B_off :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ _) hB_nn
  linarith

/-- Finite character orthogonality on `ZMod p` summed over `Fin p`. -/
lemma sum_stdAddChar_fin_mul_eq_ite {p : ℕ} [NeZero p] (d : ZMod p) :
    (∑ ξ : Fin p, (ZMod.stdAddChar ((ξ.val : ZMod p) * d) : ℂ)) =
      if d = 0 then (p : ℂ) else 0 := by
  have hterm : ∀ ξ : Fin p,
      (ZMod.stdAddChar ((ξ.val : ZMod p) * d) : ℂ) =
      eCircle (((d.val : ℤ) : ℝ) * (ξ.val : ℝ) / (p : ℝ)) := by
    intro ξ
    have hmul : (ξ.val : ZMod p) * d = ((((d.val : ℤ) * (ξ.val : ℤ)) : ℤ) : ZMod p) := by
      push_cast; simp only [ZMod.natCast_zmod_val]; ring
    rw [hmul, ← eCircle_div_eq_stdAddChar]
    congr 1; push_cast; ring
  simp_rw [hterm]
  rw [sum_eCircle_fin_eq p (NeZero.pos p) (d.val : ℤ)]
  have hiff : ((p : ℤ) ∣ (d.val : ℤ)) ↔ d = 0 := by
    constructor
    · intro hdvd
      have hdN : p ∣ d.val := Int.ofNat_dvd.mp hdvd
      have h0 : d.val = 0 := Nat.eq_zero_of_dvd_of_lt hdN d.val_lt
      exact (ZMod.val_eq_zero d).mp h0
    · rintro rfl; simp
  by_cases hd : d = 0
  · rw [ite_eq_left (hiff.mpr hd), ite_eq_left hd]
  · rw [ite_eq_right (fun h => hd (hiff.mp h)), ite_eq_right hd]

/-- **Universal Smooth-Cubic Arbitrary Bit-Partition Gram Off-Diagonal Bound:**
for EVERY smooth short Weierstrass cubic `H(X) = X³ + aX + b` over `𝔽_p` (`p ≥ 5`, `4a³ + 27b² ≠ 0`,
no `𝔽_p`-roots) with `2^m < p < 2^{m+1}`, EVERY bit-subset `S ⊆ Fin m`, and EVERY distinct pair
`v₁ ≠ v₂` supported on `Sᶜ`, the Gram off-diagonal entry is bounded via `smooth_cubic_shift_prod_not_isSquare`
+ `WeilCharSumEngine` (`6 √p`) + `modulus_subset_riesz_L1_le` (`(9/7)(53/40)^{|S|}`)! -/
theorem arbitrary_bit_partition_gram_offdiag_le
    {p m : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) (hm : 1 ≤ m)
    (hlo : 2 ^ m < p) (hhi : p < 2 ^ (m + 1))
    (a b : ZMod p) (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (hno_zero : ∀ x : ZMod p, x ^ 3 + a * x + b ≠ 0)
    (S : Finset (Fin m)) (v₁ v₂ : PartitionRight S) (hv : v₁ ≠ v₂) :
    let pred : (Fin m → Bool) → Bool := fun x =>
      isSquareBool ((bitDecode x : ZMod p) ^ 3 + a * (bitDecode x : ZMod p) + b)
    let M := boolSignMatrix (fun (u : PartitionLeft S) (v : PartitionRight S) =>
      pred (mergePartitionBits S u v))
    |∑ u : PartitionLeft S, M u v₁ * M u v₂| ≤
      6 * Real.sqrt (p : ℝ) *
        ((5 / 3 : ℝ) + (8 / 3 : ℝ) * (1 - (p : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ))) *
        (9 / 7 : ℝ) * (53 / 40 : ℝ) ^ S.card := by
  intro pred M
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hsign_eq : ∀ x : Fin m → Bool,
      (boolSign (pred x) : ℝ) =
        -(quadraticChar (ZMod p) ((bitDecode x : ZMod p) ^ 3 + a * (bitDecode x : ZMod p) + b) : ℝ) := by
    intro x
    unfold pred boolSign
    rw [quadraticChar_apply]
    unfold quadraticCharFun
    rw [ite_eq_right (hno_zero (bitDecode x : ZMod p))]
    by_cases hsq : IsSquare ((bitDecode x : ZMod p) ^ 3 + a * (bitDecode x : ZMod p) + b)
    · rw [ite_eq_left hsq, isSquareBool_eq_true hsq]; norm_num
    · rw [ite_eq_right hsq, isSquareBool_eq_false hsq]; norm_num
  set c₁ : ZMod p := (bitDecode v₁.1 : ZMod p)
  set c₂ : ZMod p := (bitDecode v₂.1 : ZMod p)
  have hc_ne : c₁ ≠ c₂ := by
    intro heq
    have hlt1 : bitDecode v₁.1 < p := lt_trans (bitDecode_lt_two_pow v₁.1) hlo
    have hlt2 : bitDecode v₂.1 < p := lt_trans (bitDecode_lt_two_pow v₂.1) hlo
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
    exact hv (Subtype.ext (bitDecode_injective hval))
  set g₁ : Polynomial (ZMod p) :=
    (Polynomial.X + Polynomial.C c₁) ^ 3 + Polynomial.C a * (Polynomial.X + Polynomial.C c₁) + Polynomial.C b
  set g₂ : Polynomial (ZMod p) :=
    (Polynomial.X + Polynomial.C c₂) ^ 3 + Polynomial.C a * (Polynomial.X + Polynomial.C c₂) + Polynomial.C b
  set g : Polynomial (ZMod p) := g₁ * g₂
  have hg_prop := smooth_cubic_shift_prod_not_isSquare hp5 hΔ hc_ne
  have hg_monic : g.Monic := hg_prop.1
  have hg_deg : g.natDegree = 6 := hg_prop.2.1
  have hg_nsq : ¬ IsSquare g := hg_prop.2.2
  have hM_prod : ∀ u : PartitionLeft S,
      M u v₁ * M u v₂ = (quadraticChar (ZMod p) (g.eval (bitDecode u.1 : ZMod p)) : ℝ) := by
    intro u
    change (boolSign (pred (mergePartitionBits S u v₁)) : ℝ) *
        (boolSign (pred (mergePartitionBits S u v₂)) : ℝ) = _
    rw [hsign_eq, hsign_eq, neg_mul_neg]
    have hev1 : g₁.eval (bitDecode u.1 : ZMod p) =
        (bitDecode (mergePartitionBits S u v₁) : ZMod p) ^ 3 +
        a * (bitDecode (mergePartitionBits S u v₁) : ZMod p) + b := by
      rw [bitDecode_mergePartitionBits, Nat.cast_add]
      simp [g₁, c₁]
    have hev2 : g₂.eval (bitDecode u.1 : ZMod p) =
        (bitDecode (mergePartitionBits S u v₂) : ZMod p) ^ 3 +
        a * (bitDecode (mergePartitionBits S u v₂) : ZMod p) + b := by
      rw [bitDecode_mergePartitionBits, Nat.cast_add]
      simp [g₂, c₂]
    rw [show g.eval (bitDecode u.1 : ZMod p) =
        g₁.eval (bitDecode u.1 : ZMod p) * g₂.eval (bitDecode u.1 : ZMod p) by
        simp [g, Polynomial.eval_mul],
      map_mul (quadraticChar (ZMod p)), Int.cast_mul, hev1, hev2]
  have hcast :
      ((∑ u : PartitionLeft S, M u v₁ * M u v₂ : ℝ) : ℂ) =
      ((p : ℝ) : ℂ)⁻¹ * ∑ ξ : Fin p,
        (∑ x : ZMod p, (quadraticChar (ZMod p) (g.eval x) : ℂ) *
          (ZMod.stdAddChar (-(ξ.val : ZMod p) * x) : ℂ)) *
        subsetRieszProd S (fun _ => false) ((ξ.val : ℝ) / (p : ℝ)) := by
    have hriesz_eq : ∀ ξ : Fin p,
        subsetRieszProd S (fun _ => false) ((ξ.val : ℝ) / (p : ℝ)) =
        ∑ u : PartitionLeft S, (ZMod.stdAddChar ((ξ.val : ZMod p) * (bitDecode u.1 : ZMod p)) : ℂ) := by
      intro ξ
      rw [subsetRieszProd_eq_trigPoly]
      have hfilt : (∑ x : Fin m → Bool,
          (if ∀ j : Fin m, j ∉ S → x j = false then (z2SignR (bitInner (fun _ => false) x) : ℂ) else 0) *
            eCircle ((bitDecode x : ℝ) * ((ξ.val : ℝ) / (p : ℝ)))) =
          ∑ x ∈ Finset.univ.filter (fun x : Fin m → Bool => ∀ j : Fin m, j ∉ S → x j = false),
            eCircle ((bitDecode x : ℝ) * ((ξ.val : ℝ) / (p : ℝ))) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hbi : bitInner (fun _ => false) x = 0 := by simp [bitInner, boolToZ2]
        split_ifs
        · simp [hbi, z2SignR_zero]
        · simp
      rw [hfilt]
      symm
      refine Finset.sum_bij (fun (u : PartitionLeft S) _ => u.1)
        (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩)
        (fun u₁ _ u₂ _ h => Subtype.ext h)
        (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
        (fun u _ => ?_)
      rw [show (bitDecode u.1 : ℝ) * ((ξ.val : ℝ) / (p : ℝ)) =
          ((((ξ.val * bitDecode u.1 : ℕ) : ℤ) : ℝ) / (p : ℝ)) by push_cast; ring,
        eCircle_div_eq_stdAddChar]
      push_cast; rfl
    simp_rw [hriesz_eq, hM_prod]
    rw [Complex.ofReal_sum]
    have hpt_orth : ∀ u : PartitionLeft S,
        ((quadraticChar (ZMod p) (g.eval (bitDecode u.1 : ZMod p)) : ℝ) : ℂ) =
        ((p : ℝ) : ℂ)⁻¹ * ∑ ξ : Fin p,
          (∑ x : ZMod p, (quadraticChar (ZMod p) (g.eval x) : ℂ) *
            (ZMod.stdAddChar (-(ξ.val : ZMod p) * x) : ℂ)) *
          (ZMod.stdAddChar ((ξ.val : ZMod p) * (bitDecode u.1 : ZMod p)) : ℂ) := by
      intro u
      have hswap : (∑ ξ : Fin p,
          (∑ x : ZMod p, (quadraticChar (ZMod p) (g.eval x) : ℂ) *
            (ZMod.stdAddChar (-(ξ.val : ZMod p) * x) : ℂ)) *
          (ZMod.stdAddChar ((ξ.val : ZMod p) * (bitDecode u.1 : ZMod p)) : ℂ)) =
          ∑ x : ZMod p, (quadraticChar (ZMod p) (g.eval x) : ℂ) *
            ∑ ξ : Fin p, (ZMod.stdAddChar ((ξ.val : ZMod p) * ((bitDecode u.1 : ZMod p) - x)) : ℂ) := by
        calc _ = ∑ ξ : Fin p, ∑ x : ZMod p, (quadraticChar (ZMod p) (g.eval x) : ℂ) *
                ((ZMod.stdAddChar (-(ξ.val : ZMod p) * x) : ℂ) *
                 (ZMod.stdAddChar ((ξ.val : ZMod p) * (bitDecode u.1 : ZMod p)) : ℂ)) := by
              refine Finset.sum_congr rfl fun ξ _ => ?_
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => by ring
          _ = ∑ x : ZMod p, ∑ ξ : Fin p, (quadraticChar (ZMod p) (g.eval x) : ℂ) *
                (ZMod.stdAddChar ((ξ.val : ZMod p) * ((bitDecode u.1 : ZMod p) - x)) : ℂ) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun ξ _ => ?_
              rw [← AddChar.map_add_eq_mul]
              congr 2; ring
          _ = ∑ x : ZMod p, (quadraticChar (ZMod p) (g.eval x) : ℂ) *
                ∑ ξ : Fin p, (ZMod.stdAddChar ((ξ.val : ZMod p) * ((bitDecode u.1 : ZMod p) - x)) : ℂ) := by
              refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      rw [hswap]
      have horth : ∀ x : ZMod p,
          (∑ ξ : Fin p, (ZMod.stdAddChar ((ξ.val : ZMod p) * ((bitDecode u.1 : ZMod p) - x)) : ℂ)) =
          if x = (bitDecode u.1 : ZMod p) then (p : ℂ) else 0 := by
        intro x
        rw [sum_stdAddChar_fin_mul_eq_ite]
        by_cases hx : x = (bitDecode u.1 : ZMod p)
        · subst hx; simp
        · rw [ite_eq_right (sub_ne_zero.mpr (Ne.symm hx)), ite_eq_right hx]
      simp_rw [horth]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hpC : ((p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp_pos.ne'
      simp only [Complex.ofReal_intCast]
      rw [show (p : ℂ) = ((p : ℝ) : ℂ) by simp, ← mul_assoc, mul_comm (((p : ℝ) : ℂ)⁻¹),
        mul_assoc, inv_mul_cancel₀ hpC, mul_one]
    simp_rw [hpt_orth]
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξ _ => (Finset.mul_sum _ _ _).symm
  have hnorm : |∑ u : PartitionLeft S, M u v₁ * M u v₂| =
      ‖((∑ u : PartitionLeft S, M u v₁ * M u v₂ : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, hcast, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp_pos]
  have hWeil : ∀ ξ : Fin p,
      ‖∑ x : ZMod p, (quadraticChar (ZMod p) (g.eval x) : ℂ) *
        (ZMod.stdAddChar (-(ξ.val : ZMod p) * x) : ℂ)‖ ≤ 6 * Real.sqrt (p : ℝ) := by
    intro ξ
    have hw := norm_sum_quadraticChar_eval_mul_stdAddChar_le (p := p) (by omega)
      hg_monic hg_nsq (-(ξ.val : ZMod p))
    rw [hg_deg] at hw
    have hcoeff : ((if -(ξ.val : ZMod p) = 0 then 6 - 1 else 6 : ℕ) : ℝ) ≤ 6 := by
      split_ifs <;> norm_num
    exact hw.trans (mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg _))
  have hRiesz := modulus_subset_riesz_L1_le hm hlo hhi S (fun _ => false)
  calc (p : ℝ)⁻¹ * ‖∑ ξ : Fin p, _‖
      ≤ (p : ℝ)⁻¹ * ∑ ξ : Fin p,
          ‖(∑ x : ZMod p, (quadraticChar (ZMod p) (g.eval x) : ℂ) *
            (ZMod.stdAddChar (-(ξ.val : ZMod p) * x) : ℂ)) *
           subsetRieszProd S (fun _ => false) ((ξ.val : ℝ) / (p : ℝ))‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (p : ℝ)⁻¹ * ∑ ξ : Fin p,
          (6 * Real.sqrt (p : ℝ)) * ‖subsetRieszProd S (fun _ => false) ((ξ.val : ℝ) / (p : ℝ))‖ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ => ?_) (by positivity)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hWeil ξ) (norm_nonneg _)
    _ = (6 * Real.sqrt (p : ℝ)) *
          ((p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖subsetRieszProd S (fun _ => false) ((ξ.val : ℝ) / (p : ℝ))‖) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ (6 * Real.sqrt (p : ℝ)) *
          (((5 / 3 : ℝ) + (8 / 3 : ℝ) * (1 - (p : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ))) *
            (9 / 7 : ℝ) * (53 / 40 : ℝ) ^ S.card) :=
        mul_le_mul_of_nonneg_left hRiesz (by positivity)
    _ = _ := by ring

/-- Fast small-exponent power bound `(53/40)^242 ≤ (5577/1000)^3 * (53/40)^2 * 2^90`. -/
lemma pow_53_40_242_le :
    (53 / 40 : ℝ) ^ 242 ≤ ((5577 / 1000 : ℝ) ^ 3 * (53 / 40 : ℝ) ^ 2 / 2 ^ 8) * (2 : ℝ) ^ 98 := by
  have h5 : (141018 / 100000 : ℝ) ^ 5 ≤ 5577 / 1000 := by norm_num
  have h15 : (141018 / 100000 : ℝ) ^ 15 ≤ (5577 / 1000 : ℝ) ^ 3 := by
    rw [show (15 : ℕ) = 5 * 3 by rfl, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h5 3
  have h1 : (53 / 40 : ℝ) ^ 242 = ((53 / 40 : ℝ) ^ 16) ^ 15 * (53 / 40 : ℝ) ^ 2 := by
    rw [← pow_mul, ← pow_add]
  rw [h1]
  calc ((53 / 40 : ℝ) ^ 16) ^ 15 * (53 / 40 : ℝ) ^ 2
      ≤ ((141018 / 100000 : ℝ) * 2 ^ 6) ^ 15 * (53 / 40 : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) pow_53_40_16_le 15) (by positivity)
    _ = (141018 / 100000 : ℝ) ^ 15 * (53 / 40 : ℝ) ^ 2 * (2 : ℝ) ^ 90 := by
        rw [mul_pow, ← pow_mul]; ring
    _ ≤ (5577 / 1000 : ℝ) ^ 3 * (53 / 40 : ℝ) ^ 2 * (2 : ℝ) ^ 90 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h15 (by positivity)) (by positivity)
    _ = ((5577 / 1000 : ℝ) ^ 3 * (53 / 40 : ℝ) ^ 2 / 2 ^ 8) * (2 : ℝ) ^ 98 := by
        rw [show (2 : ℝ) ^ 98 = (2 : ℝ) ^ 8 * (2 : ℝ) ^ 90 by rw [← pow_add]]; ring

/-- Fast small-exponent power bound `(53/40)^491 ≤ c491 * 2^199`. -/
lemma pow_53_40_491_le :
    (53 / 40 : ℝ) ^ 491 ≤
      ((39101 / 40000 : ℝ) ^ 3 * (786407 / 100000 : ℝ) * (2209911 / 100000 : ℝ) / 2 ^ 7) *
        (2 : ℝ) ^ 199 := by
  have h6 : (141018 / 100000 : ℝ) ^ 6 ≤ 786407 / 100000 := by norm_num
  have h11 : (53 / 40 : ℝ) ^ 11 ≤ 2209911 / 100000 := by norm_num
  have h1 : (53 / 40 : ℝ) ^ 491 =
      ((53 / 40 : ℝ) ^ 128) ^ 3 * ((53 / 40 : ℝ) ^ 16) ^ 6 * (53 / 40 : ℝ) ^ 11 := by
    simp only [← pow_mul, ← pow_add]
  rw [h1]
  have hA : ((53 / 40 : ℝ) ^ 128) ^ 3 ≤ ((39101 / 40000 : ℝ) * 2 ^ 52) ^ 3 :=
    pow_le_pow_left₀ (by positivity) pow_53_40_128_le 3
  have hB : ((53 / 40 : ℝ) ^ 16) ^ 6 ≤ ((141018 / 100000 : ℝ) * 2 ^ 6) ^ 6 :=
    pow_le_pow_left₀ (by positivity) pow_53_40_16_le 6
  calc ((53 / 40 : ℝ) ^ 128) ^ 3 * ((53 / 40 : ℝ) ^ 16) ^ 6 * (53 / 40 : ℝ) ^ 11
      ≤ ((39101 / 40000 : ℝ) * 2 ^ 52) ^ 3 * ((141018 / 100000 : ℝ) * 2 ^ 6) ^ 6 * (2209911 / 100000 : ℝ) := by
        gcongr
    _ = (39101 / 40000 : ℝ) ^ 3 * (141018 / 100000 : ℝ) ^ 6 * (2209911 / 100000 : ℝ) * (2 : ℝ) ^ 192 := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
        rw [show (39101 / 40000 : ℝ) ^ 3 * (2 : ℝ) ^ (52 * 3) *
            ((141018 / 100000 : ℝ) ^ 6 * (2 : ℝ) ^ (6 * 6)) * (2209911 / 100000 : ℝ) =
            (39101 / 40000 : ℝ) ^ 3 * (141018 / 100000 : ℝ) ^ 6 * (2209911 / 100000 : ℝ) *
            ((2 : ℝ) ^ (52 * 3) * (2 : ℝ) ^ (6 * 6)) by ring, ← pow_add]
    _ ≤ (39101 / 40000 : ℝ) ^ 3 * (786407 / 100000 : ℝ) * (2209911 / 100000 : ℝ) * (2 : ℝ) ^ 192 := by
        gcongr
    _ = ((39101 / 40000 : ℝ) ^ 3 * (786407 / 100000 : ℝ) * (2209911 / 100000 : ℝ) / 2 ^ 7) *
        (2 : ℝ) ^ 199 := by
        rw [show (2 : ℝ) ^ 199 = (2 : ℝ) ^ 7 * (2 : ℝ) ^ 192 by rw [← pow_add]]; ring

lemma shortWeierstrass_disc_ne_zero {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (hΔ : (shortWeierstrass a b).Δ ≠ 0) :
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := by
  intro h0
  apply hΔ
  simp only [shortWeierstrass, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  linear_combination -16 * h0

lemma secp256k1_disc_short_ne_zero :
    4 * (0 : ZMod Secp256k1.p) ^ 3 + 27 * (7 : ZMod Secp256k1.p) ^ 2 ≠ 0 :=
  shortWeierstrass_disc_ne_zero Secp256k1.curve_Δ_ne_zero

lemma p521_disc_short_ne_zero :
    4 * (-3 : ZMod p521_p) ^ 3 + 27 * (p521_b : ZMod p521_p) ^ 2 ≠ 0 :=
  shortWeierstrass_disc_ne_zero p521_curve_Δ_ne_zero

/-- **[FLAGSHIP A2.1a — Bitcoin `secp256k1` Arbitrary `(242, 13)` Bit-Partition `signRank ≥ 54` (`> 2^{5.73}`)]:**
For EVERY subset `S ⊆ Fin 255` of size `|S| = 242` (NO contiguity / bit-ordering assumption!),
the `2^{242} × 2^{13}` sign matrix of `isValidSecpX` has `signRank ≥ 54`. -/
theorem secp256k1_isValidX_arbitrary_partition_signRank_ge_54
    (S : Finset (Fin 255)) (hS : S.card = 242) :
    54 ≤ signRank (boolSignMatrix (fun (u : PartitionLeft S) (v : PartitionRight S) =>
      isValidSecpX (mergePartitionBits S u v))) := by
  set M := boolSignMatrix (fun (u : PartitionLeft S) (v : PartitionRight S) =>
    isValidSecpX (mergePartitionBits S u v))
  have hno_zero : ∀ x : ZMod Secp256k1.p, x ^ 3 + (0 : ZMod Secp256k1.p) * x + 7 ≠ 0 :=
    (cofactor_one_geometry secp_p_nat_bounds.1 (by have := secp_n_nat_bounds.1; omega)
      (0 : ZMod Secp256k1.p) 7 Secp256k1.curve_Δ_ne_zero Secp256k1.G Secp256k1.G_ne_zero
      Secp256k1.n_nsmul_G secp_n_nat_bounds.2.2.2.2.1 secp_n_nat_bounds.2.2.2.2.2).1
  set c242 : ℝ := (5577 / 1000 : ℝ) ^ 3 * (53 / 40 : ℝ) ^ 2 / 2 ^ 8
  set Rcoeff : ℝ := 8 + 6 * (500001 / 300000 : ℝ) * (9 / 7 : ℝ) * c242
  set R : ℝ := Rcoeff * (2 : ℝ) ^ 239
  have hR_nn : 0 ≤ R := by dsimp [R, Rcoeff, c242]; positivity
  have hoff : ∀ v₁ v₂ : PartitionRight S, v₁ ≠ v₂ →
      |∑ u : PartitionLeft S, M u v₁ * M u v₂| ≤
        (6 * (500001 / 300000 : ℝ) * (9 / 7 : ℝ) * c242) * (2 : ℝ) ^ 226 := by
    intro v₁ v₂ hv
    have h1 := arbitrary_bit_partition_gram_offdiag_le (p := Secp256k1.p) (m := 255)
      secp_p_nat_bounds.1 (by omega) secp_p_nat_bounds.2.1 secp_p_nat_bounds.2.2.1
      (0 : ZMod Secp256k1.p) 7 secp256k1_disc_short_ne_zero hno_zero S v₁ v₂ hv
    have hM_eq : (boolSignMatrix (fun (u : PartitionLeft S) (v : PartitionRight S) =>
        isSquareBool ((bitDecode (mergePartitionBits S u v) : ZMod Secp256k1.p) ^ 3 +
          (0 : ZMod Secp256k1.p) * (bitDecode (mergePartitionBits S u v) : ZMod Secp256k1.p) + 7))) = M := by
      ext u v; simp only [M, boolSignMatrix, isValidSecpX, Matrix.of_apply, zero_mul, add_zero]
    dsimp only at h1
    rw [hM_eq, hS] at h1
    have hsqrt := sqrt_secp_p_le
    have hK := K_half_le_of_gap secp_p_nat_bounds.2.2.1 secp_p_nat_bounds.2.2.2.1
    have hKnn : 0 ≤ (5 / 3 : ℝ) + (8 / 3 : ℝ) * (1 - (Secp256k1.p : ℝ) / ((2 ^ 256 : ℕ) : ℝ)) := by
      have : (Secp256k1.p : ℝ) / ((2 ^ 256 : ℕ) : ℝ) ≤ 1 :=
        (div_le_one (Nat.cast_pos.mpr (by positivity))).mpr (by exact_mod_cast secp_p_nat_bounds.2.2.1.le)
      linarith
    have hpow := pow_53_40_242_le
    calc |∑ u : PartitionLeft S, M u v₁ * M u v₂|
        ≤ 6 * Real.sqrt (Secp256k1.p : ℝ) *
            ((5 / 3 : ℝ) + (8 / 3 : ℝ) * (1 - (Secp256k1.p : ℝ) / ((2 ^ 256 : ℕ) : ℝ))) *
            (9 / 7 : ℝ) * (53 / 40 : ℝ) ^ 242 := h1
      _ ≤ 6 * (2 : ℝ) ^ 128 * (500001 / 300000 : ℝ) * (9 / 7 : ℝ) * (c242 * (2 : ℝ) ^ 98) := by
          gcongr
      _ = (6 * (500001 / 300000 : ℝ) * (9 / 7 : ℝ) * c242) * ((2 : ℝ) ^ 128 * (2 : ℝ) ^ 98) := by
          set P1 := (2 : ℝ) ^ 128; set P2 := (2 : ℝ) ^ 98; ring
      _ = (6 * (500001 / 300000 : ℝ) * (9 / 7 : ℝ) * c242) * (2 : ℝ) ^ 226 := by rw [← pow_add]
  have hop : HasOpNormLe M (Real.sqrt R) := by
    refine hasOpNormLe_of_signMatrix_offdiag_le (isSignMatrix_boolSignMatrix _) (by dsimp [c242]; positivity) hoff ?_
    rw [card_partitionLeft, card_partitionRight, hS]
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    dsimp only [R, Rcoeff]
    rw [show (2 : ℝ) ^ 242 = 8 * (2 : ℝ) ^ 239 by
          rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_add],
        show (2 : ℝ) ^ (255 - 242) * ((6 * (500001 / 300000 : ℝ) * (9 / 7 : ℝ) * c242) * (2 : ℝ) ^ 226) =
          (6 * (500001 / 300000 : ℝ) * (9 / 7 : ℝ) * c242) * ((2 : ℝ) ^ 13 * (2 : ℝ) ^ 226) by
          rw [show (255 - 242 : ℕ) = 13 by rfl]; set P1 := (2 : ℝ) ^ 13; set P2 := (2 : ℝ) ^ 226; ring,
        ← pow_add]
    exact le_of_eq (by set P := (2 : ℝ) ^ 239; ring)
  have hforster := forster_signRank_lower_bound_signRank (isSignMatrix_boolSignMatrix _) hop
  have hcardXY : (Fintype.card (PartitionLeft S) : ℝ) * (Fintype.card (PartitionRight S) : ℝ) =
      (2 : ℝ) ^ 255 := by
    rw [card_partitionLeft, card_partitionRight, hS, ← Nat.cast_mul, ← pow_add]
    norm_cast
  rw [hcardXY] at hforster
  have hsq_le : (2 : ℝ) ^ 255 ≤ (signRank M : ℝ) ^ 2 * R := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hforster 2
    rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hR_nn] at h1
    exact h1
  by_contra hlt
  have hsr_le : (signRank M : ℝ) ≤ 53 := by exact_mod_cast (show signRank M ≤ 53 by omega)
  have hnum : (53 : ℝ) ^ 2 * Rcoeff < (2 : ℝ) ^ 16 := by
    dsimp [Rcoeff, c242]; norm_num
  have hstrict : (signRank M : ℝ) ^ 2 * R < (2 : ℝ) ^ 255 := by
    calc (signRank M : ℝ) ^ 2 * R
        ≤ (53 : ℝ) ^ 2 * (Rcoeff * (2 : ℝ) ^ 239) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hsr_le 2) hR_nn
      _ = ((53 : ℝ) ^ 2 * Rcoeff) * (2 : ℝ) ^ 239 := by rw [mul_assoc]
      _ < (2 : ℝ) ^ 16 * (2 : ℝ) ^ 239 := mul_lt_mul_of_pos_right hnum (by positivity)
      _ = (2 : ℝ) ^ 255 := by rw [← pow_add]
  linarith

/-- **[FLAGSHIP A2.1b — Bitcoin `secp256k1` Arbitrary `(242, 13)` Bit-Partition `UPP ≥ 6`]:**
Every unbounded-error `UPPProtocol` computing `isValidSecpX` across ANY `(242, 13)` bit-partition
requires depth `≥ 6` (`= ⌈log₂ 54⌉`, Paturi–Simon `upp_ge_log_signRank`). -/
theorem secp256k1_isValidX_arbitrary_partition_upp_ge_6
    (S : Finset (Fin 255)) (hS : S.card = 242)
    (P : UPPProtocol (PartitionLeft S) (PartitionRight S))
    (hP : P.Computes (fun u v => isValidSecpX (mergePartitionBits S u v))) :
    6 ≤ P.depth := by
  have hsr := secp256k1_isValidX_arbitrary_partition_signRank_ge_54 S hS
  have hlog := upp_ge_log_signRank P _ hP
  have h6 : 6 ≤ Nat.clog 2 54 := by decide
  exact h6.trans ((Nat.clog_mono_right 2 hsr).trans hlog)

/-- **[FLAGSHIP A2.1c — `NIST P-521` Arbitrary `(491, 29)` Bit-Partition `signRank ≥ 11760` (`> 2^{13.52}`)]:**
For EVERY subset `S ⊆ Fin 520` of size `|S| = 491`, the `2^{491} × 2^{29}` sign matrix of
`isValidP521X` has `signRank ≥ 11760`. -/
theorem p521_isValidX_arbitrary_partition_signRank_ge_11760
    (S : Finset (Fin 520)) (hS : S.card = 491) :
    11760 ≤ signRank (boolSignMatrix (fun (u : PartitionLeft S) (v : PartitionRight S) =>
      isValidP521X (mergePartitionBits S u v))) := by
  set M := boolSignMatrix (fun (u : PartitionLeft S) (v : PartitionRight S) =>
    isValidP521X (mergePartitionBits S u v))
  have hno_zero : ∀ x : ZMod p521_p, x ^ 3 + (-3 : ZMod p521_p) * x + (p521_b : ZMod p521_p) ≠ 0 :=
    (cofactor_one_geometry p521_p_nat_bounds.1 (by have := p521_n_nat_bounds.1; omega)
      (-3 : ZMod p521_p) (p521_b : ZMod p521_p) p521_curve_Δ_ne_zero p521_G p521_G_ne_zero
      p521_n_nsmul_G p521_n_nat_bounds.2.2.2.2.1 p521_n_nat_bounds.2.2.2.2.2).1
  set c491 : ℝ :=
    (39101 / 40000 : ℝ) ^ 3 * (786407 / 100000 : ℝ) * (2209911 / 100000 : ℝ) / 2 ^ 7
  set Rcoeff : ℝ := 8 + 6 * (14143 / 10000 : ℝ) * (500001 / 300000 : ℝ) * (9 / 7 : ℝ) * c491
  set R : ℝ := Rcoeff * (2 : ℝ) ^ 488
  have hR_nn : 0 ≤ R := by dsimp [R, Rcoeff, c491]; positivity
  have hoff : ∀ v₁ v₂ : PartitionRight S, v₁ ≠ v₂ →
      |∑ u : PartitionLeft S, M u v₁ * M u v₂| ≤
        (6 * (14143 / 10000 : ℝ) * (500001 / 300000 : ℝ) * (9 / 7 : ℝ) * c491) * (2 : ℝ) ^ 459 := by
    intro v₁ v₂ hv
    have h1 := arbitrary_bit_partition_gram_offdiag_le (p := p521_p) (m := 520)
      p521_p_nat_bounds.1 (by omega) p521_p_nat_bounds.2.1 p521_p_nat_bounds.2.2.1
      (-3 : ZMod p521_p) (p521_b : ZMod p521_p) p521_disc_short_ne_zero hno_zero S v₁ v₂ hv
    have hM_eq : (boolSignMatrix (fun (u : PartitionLeft S) (v : PartitionRight S) =>
        isSquareBool ((bitDecode (mergePartitionBits S u v) : ZMod p521_p) ^ 3 +
          (-3 : ZMod p521_p) * (bitDecode (mergePartitionBits S u v) : ZMod p521_p) +
          (p521_b : ZMod p521_p)))) = M := by
      ext u v; rfl
    dsimp only at h1
    rw [hM_eq, hS] at h1
    have hsqrt := sqrt_p521_p_le
    have hK := K_half_le_of_gap p521_p_nat_bounds.2.2.1 p521_p_nat_bounds.2.2.2.1
    have hKnn : 0 ≤ (5 / 3 : ℝ) + (8 / 3 : ℝ) * (1 - (p521_p : ℝ) / ((2 ^ 521 : ℕ) : ℝ)) := by
      have : (p521_p : ℝ) / ((2 ^ 521 : ℕ) : ℝ) ≤ 1 :=
        (div_le_one (Nat.cast_pos.mpr (by positivity))).mpr (by exact_mod_cast p521_p_nat_bounds.2.2.1.le)
      linarith
    have hpow := pow_53_40_491_le
    calc |∑ u : PartitionLeft S, M u v₁ * M u v₂|
        ≤ 6 * Real.sqrt (p521_p : ℝ) *
            ((5 / 3 : ℝ) + (8 / 3 : ℝ) * (1 - (p521_p : ℝ) / ((2 ^ 521 : ℕ) : ℝ))) *
            (9 / 7 : ℝ) * (53 / 40 : ℝ) ^ 491 := h1
      _ ≤ 6 * ((14143 / 10000 : ℝ) * (2 : ℝ) ^ 260) * (500001 / 300000 : ℝ) *
            (9 / 7 : ℝ) * (c491 * (2 : ℝ) ^ 199) := by
          gcongr
      _ = (6 * (14143 / 10000 : ℝ) * (500001 / 300000 : ℝ) * (9 / 7 : ℝ) * c491) *
            ((2 : ℝ) ^ 260 * (2 : ℝ) ^ 199) := by
          set P1 := (2 : ℝ) ^ 260; set P2 := (2 : ℝ) ^ 199; ring
      _ = (6 * (14143 / 10000 : ℝ) * (500001 / 300000 : ℝ) * (9 / 7 : ℝ) * c491) * (2 : ℝ) ^ 459 := by
          rw [← pow_add]
  have hop : HasOpNormLe M (Real.sqrt R) := by
    refine hasOpNormLe_of_signMatrix_offdiag_le (isSignMatrix_boolSignMatrix _) (by dsimp [c491]; positivity) hoff ?_
    rw [card_partitionLeft, card_partitionRight, hS]
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    dsimp only [R, Rcoeff]
    rw [show (2 : ℝ) ^ 491 = 8 * (2 : ℝ) ^ 488 by
          rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_add],
        show (2 : ℝ) ^ (520 - 491) * ((6 * (14143 / 10000 : ℝ) * (500001 / 300000 : ℝ) * (9 / 7 : ℝ) * c491) * (2 : ℝ) ^ 459) =
          (6 * (14143 / 10000 : ℝ) * (500001 / 300000 : ℝ) * (9 / 7 : ℝ) * c491) * ((2 : ℝ) ^ 29 * (2 : ℝ) ^ 459) by
          rw [show (520 - 491 : ℕ) = 29 by rfl]; set P1 := (2 : ℝ) ^ 29; set P2 := (2 : ℝ) ^ 459; ring,
        ← pow_add]
    exact le_of_eq (by set P := (2 : ℝ) ^ 488; ring)
  have hforster := forster_signRank_lower_bound_signRank (isSignMatrix_boolSignMatrix _) hop
  have hcardXY : (Fintype.card (PartitionLeft S) : ℝ) * (Fintype.card (PartitionRight S) : ℝ) =
      (2 : ℝ) ^ 520 := by
    rw [card_partitionLeft, card_partitionRight, hS, ← Nat.cast_mul, ← pow_add]
    norm_cast
  rw [hcardXY] at hforster
  have hsq_le : (2 : ℝ) ^ 520 ≤ (signRank M : ℝ) ^ 2 * R := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hforster 2
    rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hR_nn] at h1
    exact h1
  by_contra hlt
  have hsr_le : (signRank M : ℝ) ≤ 11759 := by exact_mod_cast (show signRank M ≤ 11759 by omega)
  have hnum : (11759 : ℝ) ^ 2 * Rcoeff < (2 : ℝ) ^ 32 := by
    dsimp [Rcoeff, c491]; norm_num
  have hstrict : (signRank M : ℝ) ^ 2 * R < (2 : ℝ) ^ 520 := by
    calc (signRank M : ℝ) ^ 2 * R
        ≤ (11759 : ℝ) ^ 2 * (Rcoeff * (2 : ℝ) ^ 488) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hsr_le 2) hR_nn
      _ = ((11759 : ℝ) ^ 2 * Rcoeff) * (2 : ℝ) ^ 488 := by rw [mul_assoc]
      _ < (2 : ℝ) ^ 32 * (2 : ℝ) ^ 488 := mul_lt_mul_of_pos_right hnum (by positivity)
      _ = (2 : ℝ) ^ 520 := by rw [← pow_add]
  linarith

/-- **[FLAGSHIP A2.1d — `NIST P-521` Arbitrary `(491, 29)` Bit-Partition `UPP ≥ 14`]:**
Every unbounded-error `UPPProtocol` computing `isValidP521X` across ANY `(491, 29)` bit-partition
requires depth `≥ 14` (`= ⌈log₂ 11760⌉`). -/
theorem p521_isValidX_arbitrary_partition_upp_ge_14
    (S : Finset (Fin 520)) (hS : S.card = 491)
    (P : UPPProtocol (PartitionLeft S) (PartitionRight S))
    (hP : P.Computes (fun u v => isValidP521X (mergePartitionBits S u v))) :
    14 ≤ P.depth := by
  have hsr := p521_isValidX_arbitrary_partition_signRank_ge_11760 S hS
  have hlog := upp_ge_log_signRank P _ hP
  have h14 : 14 ≤ Nat.clog 2 11760 := by decide
  exact h14.trans ((Nat.clog_mono_right 2 hsr).trans hlog)

/-! ### 5.2 `A2.2` — Truncated Multi-Output `k ↦ x_{0..d-1}(kG)` via `Track25` Bias-Sharing -/

lemma bitDecode_div_two_pow_mod_two {d : ℕ} (y : Fin d → Bool) (i : Fin d) :
    (bitDecode y / 2 ^ i.val) % 2 = if y i then 1 else 0 := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    have hdecomp : bitDecode y = bitDecode (fun j : Fin d => y j.castSucc) +
        if y (Fin.last d) then 2 ^ d else 0 := by
      unfold bitDecode; rw [Fin.sum_univ_castSucc]; rfl
    rw [hdecomp]
    refine Fin.lastCases ?_ ?_ i
    · have hlt : bitDecode (fun j : Fin d => y j.castSucc) < 2 ^ d := bitDecode_lt_two_pow _
      simp only [Fin.val_last]
      cases hlast : y (Fin.last d)
      · simp [Nat.div_eq_of_lt hlt]
      · simp only [↓reduceIte]
        have hpos : 0 < 2 ^ d := by positivity
        rw [Nat.add_div_right _ hpos, Nat.div_eq_of_lt hlt]
    · intro j
      simp only [Fin.val_castSucc]
      have hdiv_eq : (bitDecode (fun k : Fin d => y k.castSucc) +
            if y (Fin.last d) then 2 ^ d else 0) / 2 ^ j.val % 2 =
          (bitDecode (fun k : Fin d => y k.castSucc) / 2 ^ j.val) % 2 := by
        cases hlast : y (Fin.last d)
        · simp
        · simp only [↓reduceIte]
          have hpow : 2 ^ d = (2 ^ (d - j.val)) * 2 ^ j.val := by
            rw [← pow_add, Nat.sub_add_cancel j.isLt.le]
          have heven : 2 ∣ 2 ^ (d - j.val) := by
            obtain ⟨k, hk⟩ : ∃ k, d - j.val = k + 1 := ⟨d - j.val - 1, by omega⟩
            rw [hk, pow_succ]; exact dvd_mul_left 2 _
          rw [hpow, Nat.add_mul_div_right _ _ (by positivity)]
          rcases heven with ⟨q, hq⟩
          rw [hq, Nat.add_mul_mod_self_left]
      rw [hdiv_eq]
      exact ih (fun k => y k.castSucc) j

/-- Factorized `L¹` bound for the low-`d`-bit Walsh character `x ↦ (-1)^{⟨c, x_{0..d-1}⟩}` on
`[0, Q * 2^d)` evaluated at `ξ / p` (`2^m < p < 2^{m+1}`, `Q * 2^d ≤ 2^{m+1}`).
Uses `trigPoly_modulus_L1_le_grid_L1` (`A = 2^{m+1}, B = 2^m, M = 2^{m+2}`),
2D grid split `t = t₀ + r * L` (`L = 2^{m+2-d}`), `subset_riesz_shifted_dyadic_L1_le`,
and `discrete_dirichlet_even_grid_L1_le`! -/
theorem low_d_block_factorized_L1_le
    {m d p Q : ℕ} (hdm : d ≤ m)
    (hlo : 2 ^ m < p) (hhi : p < 2 ^ (m + 1)) (hQ_le : Q * 2 ^ d ≤ 2 ^ (m + 1))
    (c : Fin d → Bool) :
    let g_nat : ℕ → ℝ := fun x =>
      z2SignR (∑ i : Fin d, boolToZ2 (c i) * boolToZ2 (decide ((x / 2 ^ i.val) % 2 = 1)))
    (p : ℝ)⁻¹ * ∑ ξ : Fin p,
        ‖∑ x ∈ Finset.range (Q * 2 ^ d), (g_nat x : ℂ) * eCircle ((x : ℝ) * ((ξ.val : ℝ) / (p : ℝ)))‖ ≤
      (3 + 4 * (1 - (p : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ))) *
        ((9 / 7 : ℝ) * (53 / 40 : ℝ) ^ d *
          ((2 / Real.pi) * Real.log ((2 ^ (m + 2 - d) : ℕ) : ℝ) + 2)) := by
  intro g_nat
  have hfactor : ∀ φ : ℝ,
      (∑ x ∈ Finset.range (Q * 2 ^ d), (g_nat x : ℂ) * eCircle ((x : ℝ) * φ)) =
      walshRieszSum c φ * ∑ q ∈ Finset.range Q, eCircle ((q : ℝ) * (((2 ^ d : ℕ) : ℝ) * φ)) := by
    intro φ
    have hsplit : (∑ x ∈ Finset.range (Q * 2 ^ d), (g_nat x : ℂ) * eCircle ((x : ℝ) * φ)) =
        ∑ q ∈ Finset.range Q, ∑ r ∈ Finset.range (2 ^ d),
          (g_nat (q * 2 ^ d + r) : ℂ) * eCircle (((q * 2 ^ d + r : ℕ) : ℝ) * φ) := by
      rw [← Finset.sum_product']
      symm
      refine Finset.sum_bij (fun qr _ => qr.1 * 2 ^ d + qr.2)
        (fun qr hqr => by
          rcases Finset.mem_product.mp hqr with ⟨hq, hr⟩
          rw [Finset.mem_range] at hq hr ⊢
          have h1 : (qr.1 + 1) * 2 ^ d ≤ Q * 2 ^ d := Nat.mul_le_mul_right _ hq
          linarith)
        (fun qr₁ h₁ qr₂ h₂ heq => by
          rcases Finset.mem_product.mp h₁ with ⟨_, hr₁⟩
          rcases Finset.mem_product.mp h₂ with ⟨_, hr₂⟩
          rw [Finset.mem_range] at hr₁ hr₂
          have hq : qr₁.1 = qr₂.1 := by
            have := congrArg (· / 2 ^ d) heq
            rw [mul_comm qr₁.1 (2 ^ d), mul_comm qr₂.1 (2 ^ d),
                Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hr₁, add_zero,
                Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hr₂, add_zero] at this
            exact this
          have hr : qr₁.2 = qr₂.2 := by
            have := congrArg (· % 2 ^ d) heq
            rwa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr₁,
                 Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr₂] at this
          exact Prod.ext hq hr)
        (fun x hx => by
          rw [Finset.mem_range] at hx
          refine ⟨(x / 2 ^ d, x % 2 ^ d), Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
            Finset.mem_range.mpr (Nat.mod_lt x (by positivity))⟩, ?_⟩
          · exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr hx
          · rw [mul_comm]; exact Nat.div_add_mod x (2 ^ d))
        (fun _ _ => rfl)
    rw [hsplit]
    have hgnat_per : ∀ q r : ℕ, g_nat (q * 2 ^ d + r) = g_nat r := by
      intro q r
      dsimp only [g_nat]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have hmod : ((q * 2 ^ d + r) / 2 ^ i.val) % 2 = (r / 2 ^ i.val) % 2 := by
        have hpow : 2 ^ d = 2 ^ (d - i.val) * 2 ^ i.val := by
          rw [← pow_add, Nat.sub_add_cancel i.isLt.le]
        have heven : 2 ∣ 2 ^ (d - i.val) := by
          obtain ⟨k, hk⟩ : ∃ k, d - i.val = k + 1 := ⟨d - i.val - 1, by omega⟩
          rw [hk, pow_succ]; exact dvd_mul_left 2 _
        rcases heven with ⟨s, hs⟩
        rw [hpow, ← mul_assoc, mul_comm (q * 2 ^ (d - i.val)), Nat.mul_add_div (by positivity), hs,
          show q * (2 * s) = 2 * (q * s) by ring, Nat.mul_add_mod]
      rw [hmod]
    have hinner : ∀ q : ℕ,
        (∑ r ∈ Finset.range (2 ^ d), (g_nat (q * 2 ^ d + r) : ℂ) * eCircle (((q * 2 ^ d + r : ℕ) : ℝ) * φ)) =
        walshRieszSum c φ * eCircle ((q : ℝ) * (((2 ^ d : ℕ) : ℝ) * φ)) := by
      intro q
      simp_rw [hgnat_per]
      have hterm : ∀ r : ℕ,
          (g_nat r : ℂ) * eCircle (((q * 2 ^ d + r : ℕ) : ℝ) * φ) =
          ((g_nat r : ℂ) * eCircle ((r : ℝ) * φ)) * eCircle ((q : ℝ) * (((2 ^ d : ℕ) : ℝ) * φ)) := by
        intro r
        rw [show (((q * 2 ^ d + r : ℕ) : ℝ) * φ) = (r : ℝ) * φ + (q : ℝ) * (((2 ^ d : ℕ) : ℝ) * φ) by
          push_cast; ring, eCircle_add, mul_assoc]
      simp_rw [hterm, ← Finset.sum_mul]
      congr 1
      let e := Equiv.ofBijective _ (@bitDecode_bijective_fin d)
      rw [← Fin.sum_univ_eq_sum_range (fun r => (g_nat r : ℂ) * eCircle ((r : ℝ) * φ)) (2 ^ d)]
      symm
      unfold walshRieszSum
      refine Fintype.sum_equiv e _ _ fun y => ?_
      have hev : (e y).val = bitDecode y := rfl
      rw [hev]
      congr 2
      dsimp only [g_nat]
      congr 1
      unfold bitInner
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [bitDecode_div_two_pow_mod_two y i]
      cases y i <;> simp
    simp_rw [hinner, ← Finset.mul_sum]
  set N : ℕ := Q * 2 ^ d
  set B : ℕ := 2 ^ m
  set A : ℕ := 2 ^ (m + 1)
  set M : ℕ := 2 ^ (m + 2)
  have hA_eq : A = 2 * B := by dsimp [A, B]; rw [pow_succ]; ring
  have hM_eq : M = 4 * B := by dsimp [M, B]; rw [pow_succ, pow_succ]; ring
  have htr := trigPoly_modulus_L1_le_grid_L1 (N := N) (p := p) (A := A) (B := B) (c := B) (M := M)
    (by omega) (by dsimp [B]; positivity) hlo.le (by omega) (by omega)
    (by dsimp [M]; positivity) (le_refl B) (by omega) (by omega) (by omega)
    (fun x : Fin N => (g_nat x.val : ℂ))
  dsimp only at htr
  have hP_eq : ∀ φ : ℝ,
      (∑ x : Fin N, (g_nat x.val : ℂ) * eCircle ((x.val : ℝ) * φ)) =
      ∑ x ∈ Finset.range N, (g_nat x : ℂ) * eCircle ((x : ℝ) * φ) := fun φ =>
    Fin.sum_univ_eq_sum_range (fun x => (g_nat x : ℂ) * eCircle ((x : ℝ) * φ)) N
  simp_rw [hP_eq] at htr
  have hK_eq :
      ((A : ℝ) / ((A - B : ℕ) : ℝ)) * (1 + 2 * max 0 (1 - (p : ℝ) / (A : ℝ))) +
        ((B : ℝ) / ((A - B : ℕ) : ℝ)) =
      3 + 4 * (1 - (p : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ)) := by
    have hmax : max (0 : ℝ) (1 - (p : ℝ) / (A : ℝ)) = 1 - (p : ℝ) / (A : ℝ) := by
      apply max_eq_right
      have : (p : ℝ) / (A : ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr (by omega))).mpr (by exact_mod_cast hhi.le)
      linarith
    have hAB : (A - B : ℕ) = B := by omega
    have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp [B]; positivity)
    have hA_div_B : (A : ℝ) / (B : ℝ) = 2 := by
      rw [hA_eq, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ _ hBne]
    rw [hmax, hAB, hA_div_B, div_self hBne]
    have hA_cast : (A : ℝ) = ((2 ^ (m + 1) : ℕ) : ℝ) := rfl
    rw [hA_cast]; ring
  rw [hK_eq] at htr
  -- Bound the grid L¹ norm on M = 2^{m+2} by 2D split t = t₀ + r * L (L = 2^{m+2-d})
  set L : ℕ := 2 ^ (m + 2 - d)
  set H : ℕ := 2 ^ (m + 1 - d)
  have hL_eq : L = 2 * H := by
    dsimp [L, H]
    rw [show m + 2 - d = (m + 1 - d) + 1 by omega, pow_succ]; ring
  have hML : M = L * 2 ^ d := by
    dsimp [M, L]; rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (by dsimp [L]; positivity)
  have h2dpos : (0 : ℝ) < ((2 ^ d : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
  have hgrid_le :
      (M : ℝ)⁻¹ * ∑ t : Fin M, ‖∑ x ∈ Finset.range N, (g_nat x : ℂ) * eCircle ((x : ℝ) * ((t.val : ℝ) / (M : ℝ)))‖ ≤
      (9 / 7 : ℝ) * (53 / 40 : ℝ) ^ d * ((2 / Real.pi) * Real.log (L : ℝ) + 2) := by
    simp_rw [hfactor, norm_mul]
    have hbij :
        (∑ t : Fin M, ‖walshRieszSum c ((t.val : ℝ) / (M : ℝ))‖ *
          ‖∑ q ∈ Finset.range Q, eCircle ((q : ℝ) * (((2 ^ d : ℕ) : ℝ) * ((t.val : ℝ) / (M : ℝ))))‖) =
        ∑ t₀ : Fin L,
          ‖∑ q ∈ Finset.range Q, eCircle ((q : ℝ) * ((t₀.val : ℝ) / (L : ℝ)))‖ *
          ∑ r : Fin (2 ^ d), ‖walshRieszSum c (((t₀.val : ℝ) / (L : ℝ) + (r.val : ℝ)) / ((2 ^ d : ℕ) : ℝ))‖ := by
      have hprod :
          (∑ t : Fin M, ‖walshRieszSum c ((t.val : ℝ) / (M : ℝ))‖ *
            ‖∑ q ∈ Finset.range Q, eCircle ((q : ℝ) * (((2 ^ d : ℕ) : ℝ) * ((t.val : ℝ) / (M : ℝ))))‖) =
          ∑ p_tr : Fin L × Fin (2 ^ d),
            ‖walshRieszSum c ((((p_tr.1.val + p_tr.2.val * L : ℕ) : ℝ) / (M : ℝ)))‖ *
            ‖∑ q ∈ Finset.range Q, eCircle ((q : ℝ) * (((2 ^ d : ℕ) : ℝ) *
              (((p_tr.1.val + p_tr.2.val * L : ℕ) : ℝ) / (M : ℝ))))‖ := by
        symm
        refine Finset.sum_bij (fun p_tr _ => ⟨p_tr.1.val + p_tr.2.val * L, by
            have h1 : p_tr.1.val < L := p_tr.1.isLt
            have h2 : p_tr.2.val + 1 ≤ 2 ^ d := p_tr.2.isLt
            have h3 : (p_tr.2.val + 1) * L ≤ 2 ^ d * L := Nat.mul_le_mul_right L h2
            rw [hML]; linarith⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ heq => by
            have hval := congrArg Fin.val heq
            dsimp only at hval
            have hmod : a.1.val = b.1.val := by
              have := congrArg (· % L) hval
              rwa [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.1.isLt,
                   Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.1.isLt] at this
            have hdiv : a.2.val = b.2.val := by
              have := congrArg (· / L) hval
              rwa [Nat.add_mul_div_right _ _ (by dsimp [L]; positivity), Nat.div_eq_of_lt a.1.isLt, zero_add,
                   Nat.add_mul_div_right _ _ (by dsimp [L]; positivity), Nat.div_eq_of_lt b.1.isLt, zero_add] at this
            exact Prod.ext (Fin.ext hmod) (Fin.ext hdiv))
          (fun t _ => by
            have hdiv_lt : t.val / L < 2 ^ d := (Nat.div_lt_iff_lt_mul (by dsimp [L]; positivity)).mpr (by
              rw [mul_comm, ← hML]; exact t.isLt)
            refine ⟨(⟨t.val % L, Nat.mod_lt t.val (by dsimp [L]; positivity)⟩, ⟨t.val / L, hdiv_lt⟩),
              Finset.mem_univ _, Fin.ext ?_⟩
            dsimp only
            rw [mul_comm, add_comm]; exact Nat.div_add_mod t.val L)
          (fun _ _ => rfl)
      rw [hprod, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t₀ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hM_cast : (M : ℝ) = (L : ℝ) * ((2 ^ d : ℕ) : ℝ) := by exact_mod_cast hML
      have harg1 : (((t₀.val + r.val * L : ℕ) : ℝ) / (M : ℝ)) =
          ((t₀.val : ℝ) / (L : ℝ) + (r.val : ℝ)) / ((2 ^ d : ℕ) : ℝ) := by
        rw [hM_cast]; push_cast; field_simp
      have hdir : (∑ q ∈ Finset.range Q, eCircle ((q : ℝ) * (((2 ^ d : ℕ) : ℝ) *
            (((t₀.val + r.val * L : ℕ) : ℝ) / (M : ℝ))))) =
          ∑ q ∈ Finset.range Q, eCircle ((q : ℝ) * ((t₀.val : ℝ) / (L : ℝ))) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        have harg2 : (q : ℝ) * (((2 ^ d : ℕ) : ℝ) * (((t₀.val + r.val * L : ℕ) : ℝ) / (M : ℝ))) =
            (q : ℝ) * ((t₀.val : ℝ) / (L : ℝ)) + ((q * r.val : ℤ) : ℝ) := by
          rw [hM_cast]; push_cast; field_simp
        rw [harg2, eCircle_add_int]
      rw [hdir, harg1, mul_comm]
    rw [hbij]
    have hM_inv : (M : ℝ)⁻¹ = (L : ℝ)⁻¹ * (((2 ^ d : ℕ) : ℝ))⁻¹ := by
      have hM_cast : (M : ℝ) = (L : ℝ) * ((2 ^ d : ℕ) : ℝ) := by exact_mod_cast hML
      rw [hM_cast, mul_inv]
    have hinner_le : ∀ t₀ : Fin L,
        (((2 ^ d : ℕ) : ℝ))⁻¹ *
          ∑ r : Fin (2 ^ d), ‖walshRieszSum c (((t₀.val : ℝ) / (L : ℝ) + (r.val : ℝ)) / ((2 ^ d : ℕ) : ℝ))‖ ≤
        (9 / 7 : ℝ) * (53 / 40 : ℝ) ^ d := by
      intro t₀
      have hsub := subset_riesz_shifted_dyadic_L1_le (m := d) (q := 1) (le_refl 1)
        Finset.univ c ((t₀.val : ℝ) / (L : ℝ))
      simp only [Finset.card_univ, Fintype.card_fin] at hsub
      have hsum_eq :
          (((2 ^ d : ℕ) : ℝ))⁻¹ *
            ∑ r : Fin (2 ^ d), ‖walshRieszSum c (((t₀.val : ℝ) / (L : ℝ) + (r.val : ℝ)) / ((2 ^ d : ℕ) : ℝ))‖ =
          ((1 * 2 ^ d : ℕ) : ℝ)⁻¹ *
            ∑ r : Fin (1 * 2 ^ d), ‖subsetRieszProd Finset.univ c (((t₀.val : ℝ) / (L : ℝ) + (r.val : ℝ)) / ((1 * 2 ^ d : ℕ) : ℝ))‖ := by
        simp only [one_mul]
        congr 1
        refine Fintype.sum_equiv (finCongr (one_mul (2 ^ d)).symm) _ _ fun r => ?_
        rw [walshRieszSum_eq_subsetRieszProd_univ]; rfl
      rw [hsum_eq]
      exact hsub
    have hQ_le_L : Q ≤ 2 * H := by
      have hQ_le_H : Q ≤ H := by
        have h1 : Q * 2 ^ d ≤ H * 2 ^ d := by
          dsimp [H]; rwa [← pow_add, Nat.sub_add_cancel (by omega)]
        exact Nat.le_of_mul_le_mul_right h1 (by positivity)
      omega
    have hdir_le := discrete_dirichlet_even_grid_L1_le (H := H) (Q := Q)
      (Nat.one_le_pow _ _ (by omega)) hQ_le_L
    rw [← hL_eq] at hdir_le
    calc (M : ℝ)⁻¹ * ∑ t₀ : Fin L,
            ‖∑ q ∈ Finset.range Q, eCircle ((q : ℝ) * ((t₀.val : ℝ) / (L : ℝ)))‖ *
            ∑ r : Fin (2 ^ d), ‖walshRieszSum c (((t₀.val : ℝ) / (L : ℝ) + (r.val : ℝ)) / ((2 ^ d : ℕ) : ℝ))‖
        = (L : ℝ)⁻¹ * ∑ t₀ : Fin L,
            ‖∑ q ∈ Finset.range Q, eCircle ((q : ℝ) * ((t₀.val : ℝ) / (L : ℝ)))‖ *
            ((((2 ^ d : ℕ) : ℝ))⁻¹ *
              ∑ r : Fin (2 ^ d), ‖walshRieszSum c (((t₀.val : ℝ) / (L : ℝ) + (r.val : ℝ)) / ((2 ^ d : ℕ) : ℝ))‖) := by
          rw [hM_inv, mul_assoc, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun t₀ _ => by ring
      _ ≤ (L : ℝ)⁻¹ * ∑ t₀ : Fin L,
            ‖∑ q ∈ Finset.range Q, eCircle ((q : ℝ) * ((t₀.val : ℝ) / (L : ℝ)))‖ *
            ((9 / 7 : ℝ) * (53 / 40 : ℝ) ^ d) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t₀ _ => ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left (hinner_le t₀) (norm_nonneg _)
      _ = ((9 / 7 : ℝ) * (53 / 40 : ℝ) ^ d) *
            ((L : ℝ)⁻¹ * ∑ t₀ : Fin L, ‖∑ q ∈ Finset.range Q, eCircle ((q : ℝ) * ((t₀.val : ℝ) / (L : ℝ)))‖) := by
          rw [← Finset.sum_mul]; ring
      _ ≤ ((9 / 7 : ℝ) * (53 / 40 : ℝ) ^ d) * ((2 / Real.pi) * Real.log (L : ℝ) + 2) :=
          mul_le_mul_of_nonneg_left hdir_le (by positivity)
  have hKnn : 0 ≤ 3 + 4 * (1 - (p : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ)) := by
    have : (p : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr (by positivity))).mpr (by exact_mod_cast hhi.le)
    linarith
  exact htr.trans (mul_le_mul_of_nonneg_left hgrid_le hKnn)

/-- **Universal Cofactor-1 Multi-Output `k ↦ x_{0..d-1}(kG)` Uniform Walsh-Bias & `Track25` Bridge:**
for EVERY nonzero `c : Fin d → ZMod 2` and EVERY affine function `w_aff ∈ Track25.affSubspace m`,
bounds `|∑_k chi((linComb c F + w_aff) k)| ≤ 1 + (Q*2^d - p) + 3 √p L1n * (gL1 + (Q*2^d - p))`,
simultaneously yielding BOTH `hFindep` AND `Track25.HasBiasBound` for `sharing_mcCircuit_ge_d_add_m`! -/
theorem cofactor_one_low_d_block_walsh_le
    {p n m d Q : ℕ} [hp : Fact p.Prime] [hn : Fact n.Prime] (hp5 : 5 ≤ p)
    (a b : ZMod p) (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (G : (shortWeierstrass a b).toAffine.Point) (hG_ne : G ≠ 0) (hnG : n • G = 0)
    (hle : p + 1 ≤ 2 * n) (hsq : 4 * p < (2 * n - (p + 1)) ^ 2)
    (hdm : d ≤ m)
    (hlo : 2 ^ m < p) (hhi : p < 2 ^ (m + 1)) (h2mn : 2 ^ m < n)
    (hpQ : p ≤ Q * 2 ^ d) (hQ_le : Q * 2 ^ d ≤ 2 ^ (m + 1))
    {L1n gL1 : ℝ} (hL1n_nn : 0 ≤ L1n)
    (hL1n : ∀ u : Fin m → Bool, (n : ℝ)⁻¹ * ∑ α : Fin n, ‖walshRieszSum u ((α.val : ℝ) / (n : ℝ))‖ ≤ L1n)
    (hgL1 : (3 + 4 * (1 - (p : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ))) *
      ((9 / 7 : ℝ) * (53 / 40 : ℝ) ^ d *
        ((2 / Real.pi) * Real.log ((2 ^ (m + 2 - d) : ℕ) : ℝ) + 2)) ≤ gL1)
    (c : Fin d → ZMod 2) (hc : c ≠ 0)
    (w_aff : (Fin m → Bool) → ZMod 2) (hw_aff : w_aff ∈ Track25.affSubspace m) :
    let F : (Fin m → Bool) → Fin d → Bool := fun k i =>
      decide (((affPointX (bitDecode k • G)).val / 2 ^ i.val) % 2 = 1)
    |∑ k : Fin m → Bool,
        (Track25.chi ((Track25.linComb c (fun i x => boolToZ2 (F x i)) + w_aff) k) : ℝ)| ≤
      1 + ((Q * 2 ^ d - p : ℕ) : ℝ) +
        3 * Real.sqrt (p : ℝ) * L1n * (gL1 + ((Q * 2 ^ d - p : ℕ) : ℝ)) := by
  intro F
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : NeZero n := ⟨hn.out.ne_zero⟩
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  -- Extract affine form `w_aff k = b₀ + bitInner u k`
  obtain ⟨b₀, ℓ, hℓ⟩ := Track25.mem_affSubspace_iff_affine hw_aff
  let u : Fin m → Bool := fun j => Track25.z2ToBool (ℓ (Pi.single j 1))
  have hℓ_eq : ∀ k : Fin m → Bool, ℓ (Track25.boolVecToZ2 m k) = bitInner u k := by
    intro k
    have hdecomp : Track25.boolVecToZ2 m k = ∑ j : Fin m, boolToZ2 (k j) • Pi.single j (1 : ZMod 2) := by
      funext j
      simp [Track25.boolVecToZ2, Pi.single_apply]
    rw [hdecomp, map_sum]
    unfold bitInner
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
    simp [u]
  let c_bool : Fin d → Bool := fun i => Track25.z2ToBool (c i)
  have hc_bool : c_bool ≠ fun _ => false := by
    intro h0; apply hc; funext i
    have hi := congrFun h0 i
    dsimp [c_bool] at hi
    have h1 := congrArg boolToZ2 hi
    rw [Track25.boolToZ2_z2ToBool] at h1
    exact h1
  let g_nat : ℕ → ℝ := fun x =>
    z2SignR (∑ i : Fin d, boolToZ2 (c_bool i) * boolToZ2 (decide ((x / 2 ^ i.val) % 2 = 1)))
  have hchi_eq : ∀ b : ZMod 2, (Track25.chi b : ℝ) = z2SignR b := fun b => by
    unfold Track25.chi z2SignR; split_ifs <;> norm_num
  have hsum_abs :
      |∑ k : Fin m → Bool,
          (Track25.chi ((Track25.linComb c (fun i x => boolToZ2 (F x i)) + w_aff) k) : ℝ)| =
      |∑ k : Fin m → Bool, z2SignR (bitInner u k) * g_nat (affPointX (bitDecode k • G)).val| := by
    have hfac : ∀ k : Fin m → Bool,
        (Track25.chi ((Track25.linComb c (fun i x => boolToZ2 (F x i)) + w_aff) k) : ℝ) =
        z2SignR b₀ * (z2SignR (bitInner u k) * g_nat (affPointX (bitDecode k • G)).val) := by
      intro k
      rw [hchi_eq, Pi.add_apply, hℓ k, hℓ_eq k, Track25.linComb_apply]
      have hlin : (∑ i : Fin d, c i * boolToZ2 (F k i)) =
          ∑ i : Fin d, boolToZ2 (c_bool i) *
            boolToZ2 (decide (((affPointX (bitDecode k • G)).val / 2 ^ i.val) % 2 = 1)) :=
        Finset.sum_congr rfl fun i _ => by simp [c_bool, F]
      rw [hlin, z2SignR_add, z2SignR_add]
      dsimp only [g_nat]; ring
    simp_rw [hfac, ← Finset.mul_sum, abs_mul, abs_z2SignR, one_mul]
  rw [hsum_abs]
  set k0 : Fin m → Bool := fun _ => false
  set S_idx : Finset (Fin m → Bool) := Finset.univ.erase k0
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0)]
  have hk0_le : |z2SignR (bitInner u k0) * g_nat (affPointX (bitDecode k0 • G)).val| ≤ 1 := by
    dsimp only [g_nat]; rw [abs_mul, abs_z2SignR, abs_z2SignR, one_mul]
  -- Discrete Fourier expansion of `f_mod(x) = g_nat x.val` on `ZMod p`
  let coeff : Fin p → ℂ := fun ξ =>
    ((p : ℝ) : ℂ)⁻¹ * ∑ x : ZMod p, (g_nat x.val : ℂ) * (ZMod.stdAddChar ((ξ.val : ZMod p) * x) : ℂ)
  have hinv : ∀ x : ZMod p,
      (g_nat x.val : ℂ) = ∑ ξ : Fin p, coeff ξ * (ZMod.stdAddChar (-(ξ.val : ZMod p) * x) : ℂ) := by
    intro x
    have h1 : (∑ ξ : Fin p, coeff ξ * (ZMod.stdAddChar (-(ξ.val : ZMod p) * x) : ℂ)) =
        ((p : ℝ) : ℂ)⁻¹ * ∑ y : ZMod p, (g_nat y.val : ℂ) *
          ∑ ξ : Fin p, (ZMod.stdAddChar ((ξ.val : ZMod p) * (y - x)) : ℂ) := by
      dsimp only [coeff]
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      calc (∑ ξ : Fin p, (∑ y : ZMod p, (g_nat y.val : ℂ) * (ZMod.stdAddChar ((ξ.val : ZMod p) * y) : ℂ)) *
              (ZMod.stdAddChar (-(ξ.val : ZMod p) * x) : ℂ))
          = ∑ ξ : Fin p, ∑ y : ZMod p, (g_nat y.val : ℂ) *
              (ZMod.stdAddChar ((ξ.val : ZMod p) * (y - x)) : ℂ) := by
            refine Finset.sum_congr rfl fun ξ _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [mul_assoc, ← AddChar.map_add_eq_mul]; congr 2; ring
        _ = ∑ y : ZMod p, (g_nat y.val : ℂ) * ∑ ξ : Fin p, (ZMod.stdAddChar ((ξ.val : ZMod p) * (y - x)) : ℂ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    rw [h1]
    have horth : ∀ y : ZMod p, (∑ ξ : Fin p, (ZMod.stdAddChar ((ξ.val : ZMod p) * (y - x)) : ℂ)) =
        if y = x then (p : ℂ) else 0 := by
      intro y
      rw [sum_stdAddChar_fin_mul_eq_ite]
      by_cases hy : y = x
      · subst hy; simp
      · rw [ite_eq_right (sub_ne_zero.mpr hy), ite_eq_right hy]
    simp_rw [horth]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hpC : ((p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp_pos.ne'
    rw [show (p : ℂ) = ((p : ℝ) : ℂ) by simp, ← mul_assoc, mul_comm (((p : ℝ) : ℂ)⁻¹),
      mul_assoc, inv_mul_cancel₀ hpC, mul_one]
  -- Split `∑_{x < p} = ∑_{x < Q*2^d} - ∑_{x ∈ [p, Q*2^d)}`
  have hcoeff_split : ∀ ξ : Fin p,
      coeff ξ = ((p : ℝ) : ℂ)⁻¹ *
        ((∑ x ∈ Finset.range (Q * 2 ^ d), (g_nat x : ℂ) * eCircle ((x : ℝ) * ((ξ.val : ℝ) / (p : ℝ)))) -
         (∑ x ∈ Finset.Ico p (Q * 2 ^ d), (g_nat x : ℂ) * eCircle ((x : ℝ) * ((ξ.val : ℝ) / (p : ℝ))))) := by
    intro ξ
    dsimp only [coeff]
    congr 1
    have hrange : (∑ x : ZMod p, (g_nat x.val : ℂ) * (ZMod.stdAddChar ((ξ.val : ZMod p) * x) : ℂ)) =
        ∑ x ∈ Finset.range p, (g_nat x : ℂ) * eCircle ((x : ℝ) * ((ξ.val : ℝ) / (p : ℝ))) := by
      refine Finset.sum_bij (fun (x : ZMod p) _ => x.val)
        (fun x _ => Finset.mem_range.mpr x.val_lt)
        (fun x₁ _ x₂ _ h => ZMod.val_injective p h)
        (fun x hx => ⟨(x : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hx)⟩)
        (fun x _ => ?_)
      congr 1
      rw [show (x.val : ℝ) * ((ξ.val : ℝ) / (p : ℝ)) = ((((ξ.val * x.val : ℕ) : ℤ) : ℝ) / (p : ℝ)) by
        push_cast; ring, eCircle_div_eq_stdAddChar]
      simp
    rw [hrange]
    have hadd := Finset.sum_range_add_sum_Ico
      (fun x => (g_nat x : ℂ) * eCircle ((x : ℝ) * ((ξ.val : ℝ) / (p : ℝ)))) hpQ
    linear_combination hadd
  -- DC mode bound: `‖coeff 0‖ ≤ (Q * 2^d - p) / p`
  have hc0 : ‖coeff ⟨0, hp.out.pos⟩‖ ≤ ((Q * 2 ^ d - p : ℕ) : ℝ) / (p : ℝ) := by
    rw [hcoeff_split ⟨0, hp.out.pos⟩]
    have hzero_block : (∑ x ∈ Finset.range (Q * 2 ^ d),
        (g_nat x : ℂ) * eCircle ((x : ℝ) * (((⟨0, hp.out.pos⟩ : Fin p).val : ℝ) / (p : ℝ)))) = 0 := by
      simp only [Nat.cast_zero, zero_div, mul_zero, eCircle_zero, mul_one]
      have hsplit : (∑ x ∈ Finset.range (Q * 2 ^ d), (g_nat x : ℂ)) =
          ∑ q ∈ Finset.range Q, ∑ r ∈ Finset.range (2 ^ d), (g_nat (q * 2 ^ d + r) : ℂ) := by
        rw [← Finset.sum_product']
        symm
        refine Finset.sum_bij (fun qr _ => qr.1 * 2 ^ d + qr.2)
          (fun qr hqr => by
            rcases Finset.mem_product.mp hqr with ⟨hq, hr⟩
            rw [Finset.mem_range] at hq hr ⊢
            have h1 : (qr.1 + 1) * 2 ^ d ≤ Q * 2 ^ d := Nat.mul_le_mul_right _ hq
            linarith)
          (fun qr₁ h₁ qr₂ h₂ heq => by
            rcases Finset.mem_product.mp h₁ with ⟨_, hr₁⟩
            rcases Finset.mem_product.mp h₂ with ⟨_, hr₂⟩
            rw [Finset.mem_range] at hr₁ hr₂
            have hq : qr₁.1 = qr₂.1 := by
              have := congrArg (· / 2 ^ d) heq
              rw [mul_comm qr₁.1 (2 ^ d), mul_comm qr₂.1 (2 ^ d),
                  Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hr₁, add_zero,
                  Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hr₂, add_zero] at this
              exact this
            have hr : qr₁.2 = qr₂.2 := by
              have := congrArg (· % 2 ^ d) heq
              rwa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr₁,
                   Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr₂] at this
            exact Prod.ext hq hr)
          (fun x hx => by
            rw [Finset.mem_range] at hx
            refine ⟨(x / 2 ^ d, x % 2 ^ d), Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
              Finset.mem_range.mpr (Nat.mod_lt x (by positivity))⟩, ?_⟩
            · exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr hx
            · rw [mul_comm]; exact Nat.div_add_mod x (2 ^ d))
          (fun _ _ => rfl)
      rw [hsplit]
      refine Finset.sum_eq_zero fun q _ => ?_
      have hper : ∀ r : ℕ, g_nat (q * 2 ^ d + r) = g_nat r := by
        intro r; dsimp only [g_nat]; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        have hmod : ((q * 2 ^ d + r) / 2 ^ i.val) % 2 = (r / 2 ^ i.val) % 2 := by
          have hpow : 2 ^ d = 2 ^ (d - i.val) * 2 ^ i.val := by
            rw [← pow_add, Nat.sub_add_cancel i.isLt.le]
          have heven : 2 ∣ 2 ^ (d - i.val) := by
            obtain ⟨k, hk⟩ : ∃ k, d - i.val = k + 1 := ⟨d - i.val - 1, by omega⟩
            rw [hk, pow_succ]; exact dvd_mul_left 2 _
          rcases heven with ⟨s, hs⟩
          rw [hpow, ← mul_assoc, mul_comm (q * 2 ^ (d - i.val)), Nat.mul_add_div (by positivity), hs,
            show q * (2 * s) = 2 * (q * s) by ring, Nat.mul_add_mod]
        rw [hmod]
      simp_rw [hper]
      let e := Equiv.ofBijective _ (@bitDecode_bijective_fin d)
      rw [← Fin.sum_univ_eq_sum_range (fun r => (g_nat r : ℂ)) (2 ^ d)]
      have hsum_y : (∑ r : Fin (2 ^ d), (g_nat r.val : ℂ)) =
          ((∑ y : Fin d → Bool, z2SignR (bitInner c_bool y) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        symm
        refine Fintype.sum_equiv e _ _ fun y => ?_
        have hev : (e y).val = bitDecode y := rfl
        rw [hev]; dsimp only [g_nat]; congr 2; unfold bitInner
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [bitDecode_div_two_pow_mod_two y i]; cases y i <;> simp
      rw [hsum_y, sum_z2SignR_bitInner_eq, ite_eq_right hc_bool, Complex.ofReal_zero]
    rw [hzero_block, zero_sub, norm_mul, norm_inv, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hp_pos, inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ hp_pos.le
    calc ‖∑ x ∈ Finset.Ico p (Q * 2 ^ d), (g_nat x : ℂ) * eCircle _‖
        ≤ ∑ x ∈ Finset.Ico p (Q * 2 ^ d), ‖(g_nat x : ℂ) * eCircle _‖ := norm_sum_le _ _
      _ = ((Q * 2 ^ d - p : ℕ) : ℝ) := by
          have h1 : ∀ x ∈ Finset.Ico p (Q * 2 ^ d),
              ‖(g_nat x : ℂ) * eCircle ((x : ℝ) * (((⟨0, hp.out.pos⟩ : Fin p).val : ℝ) / (p : ℝ)))‖ = 1 :=
            fun x _ => by dsimp only [g_nat]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_z2SignR, norm_eCircle, one_mul]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
  -- Total `L¹` norm of `coeff`: `∑ ξ : Fin p, ‖coeff ξ‖ ≤ gL1 + (Q * 2^d - p)`
  have hL1_coeff : ∑ ξ : Fin p, ‖coeff ξ‖ ≤ gL1 + ((Q * 2 ^ d - p : ℕ) : ℝ) := by
    have hterm : ∀ ξ : Fin p,
        ‖coeff ξ‖ ≤ (p : ℝ)⁻¹ * ‖∑ x ∈ Finset.range (Q * 2 ^ d), (g_nat x : ℂ) *
            eCircle ((x : ℝ) * ((ξ.val : ℝ) / (p : ℝ)))‖ +
          (p : ℝ)⁻¹ * ((Q * 2 ^ d - p : ℕ) : ℝ) := by
      intro ξ
      rw [hcoeff_split ξ, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp_pos]
      have htail : ‖∑ x ∈ Finset.Ico p (Q * 2 ^ d),
            (g_nat x : ℂ) * eCircle ((x : ℝ) * ((ξ.val : ℝ) / (p : ℝ)))‖ ≤ ((Q * 2 ^ d - p : ℕ) : ℝ) := by
        calc _ ≤ ∑ x ∈ Finset.Ico p (Q * 2 ^ d), ‖(g_nat x : ℂ) * eCircle ((x : ℝ) * ((ξ.val : ℝ) / (p : ℝ)))‖ :=
              norm_sum_le _ _
          _ = ((Q * 2 ^ d - p : ℕ) : ℝ) := by
              have h1 : ∀ x, ‖(g_nat x : ℂ) * eCircle ((x : ℝ) * ((ξ.val : ℝ) / (p : ℝ)))‖ = 1 :=
                fun x => by dsimp only [g_nat]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_z2SignR, norm_eCircle, one_mul]
              simp_rw [h1]; rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      have hsub := norm_sub_le
        (∑ x ∈ Finset.range (Q * 2 ^ d), (g_nat x : ℂ) * eCircle ((x : ℝ) * ((ξ.val : ℝ) / (p : ℝ))))
        (∑ x ∈ Finset.Ico p (Q * 2 ^ d), (g_nat x : ℂ) * eCircle ((x : ℝ) * ((ξ.val : ℝ) / (p : ℝ))))
      nlinarith [inv_nonneg.mpr hp_pos.le]
    have hfacL1 := (low_d_block_factorized_L1_le hdm hlo hhi hQ_le c_bool).trans hgL1
    calc ∑ ξ : Fin p, ‖coeff ξ‖
        ≤ ∑ ξ : Fin p, ((p : ℝ)⁻¹ * ‖∑ x ∈ Finset.range (Q * 2 ^ d), (g_nat x : ℂ) *
            eCircle ((x : ℝ) * ((ξ.val : ℝ) / (p : ℝ)))‖ +
          (p : ℝ)⁻¹ * ((Q * 2 ^ d - p : ℕ) : ℝ)) := Finset.sum_le_sum fun ξ _ => hterm ξ
      _ = ((p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖∑ x ∈ Finset.range (Q * 2 ^ d), (g_nat x : ℂ) *
            eCircle ((x : ℝ) * ((ξ.val : ℝ) / (p : ℝ)))‖) +
          ((p : ℝ) * ((p : ℝ)⁻¹ * ((Q * 2 ^ d - p : ℕ) : ℝ))) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ ≤ gL1 + ((Q * 2 ^ d - p : ℕ) : ℝ) := by
          rw [← mul_assoc, mul_inv_cancel₀ hp_pos.ne', one_mul]
          linarith
  -- Bound the non-zero scalar sum via Fourier swap + `cofactor_one_elliptic_walsh_k_twist_le`
  have hS_bound : |∑ k ∈ S_idx, z2SignR (bitInner u k) * g_nat (affPointX (bitDecode k • G)).val| ≤
      ((Q * 2 ^ d - p : ℕ) : ℝ) + 3 * Real.sqrt (p : ℝ) * L1n * (gL1 + ((Q * 2 ^ d - p : ℕ) : ℝ)) := by
    have hnorm : |∑ k ∈ S_idx, z2SignR (bitInner u k) * g_nat (affPointX (bitDecode k • G)).val| =
        ‖((∑ k ∈ S_idx, z2SignR (bitInner u k) * g_nat (affPointX (bitDecode k • G)).val : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm]
    have hswap : ((∑ k ∈ S_idx, z2SignR (bitInner u k) * g_nat (affPointX (bitDecode k • G)).val : ℝ) : ℂ) =
        ∑ ξ : Fin p, coeff ξ * ∑ k ∈ S_idx, (z2SignR (bitInner u k) : ℂ) *
          (ZMod.stdAddChar (-(ξ.val : ZMod p) * affPointX (bitDecode k • G)) : ℂ) := by
      rw [Complex.ofReal_sum]
      calc (∑ k ∈ S_idx, ((z2SignR (bitInner u k) * g_nat (affPointX (bitDecode k • G)).val : ℝ) : ℂ))
          = ∑ k ∈ S_idx, ∑ ξ : Fin p, coeff ξ * ((z2SignR (bitInner u k) : ℂ) *
              (ZMod.stdAddChar (-(ξ.val : ZMod p) * affPointX (bitDecode k • G)) : ℂ)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Complex.ofReal_mul, hinv (affPointX (bitDecode k • G)), Finset.mul_sum]
            refine Finset.sum_congr rfl fun ξ _ => by ring
        _ = ∑ ξ : Fin p, coeff ξ * ∑ k ∈ S_idx, (z2SignR (bitInner u k) : ℂ) *
              (ZMod.stdAddChar (-(ξ.val : ZMod p) * affPointX (bitDecode k • G)) : ℂ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ξ _ => (Finset.mul_sum _ _ _).symm
    rw [hswap, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hp.out.pos⟩ : Fin p))]
    have h0_term : ‖coeff ⟨0, hp.out.pos⟩ * ∑ k ∈ S_idx, (z2SignR (bitInner u k) : ℂ) *
          (ZMod.stdAddChar (-((⟨0, hp.out.pos⟩ : Fin p).val : ZMod p) * affPointX (bitDecode k • G)) : ℂ)‖ ≤
        ((Q * 2 ^ d - p : ℕ) : ℝ) := by
      rw [norm_mul]
      have hcard_le : ‖∑ k ∈ S_idx, (z2SignR (bitInner u k) : ℂ) *
            (ZMod.stdAddChar (-((⟨0, hp.out.pos⟩ : Fin p).val : ZMod p) * affPointX (bitDecode k • G)) : ℂ)‖ ≤
          (p : ℝ) := by
        calc _ ≤ ∑ k ∈ S_idx, ‖(z2SignR (bitInner u k) : ℂ) *
                (ZMod.stdAddChar (-((⟨0, hp.out.pos⟩ : Fin p).val : ZMod p) * affPointX (bitDecode k • G)) : ℂ)‖ :=
              norm_sum_le _ _
          _ = (S_idx.card : ℝ) := by simp [Complex.norm_real, Real.norm_eq_abs, abs_z2SignR]
          _ ≤ ((2 ^ m : ℕ) : ℝ) := by
              have : S_idx.card ≤ Fintype.card (Fin m → Bool) := Finset.card_le_univ _
              rw [Fintype.card_pi] at this; simp at this; exact_mod_cast this
          _ ≤ (p : ℝ) := by exact_mod_cast hlo.le
      calc ‖coeff ⟨0, hp.out.pos⟩‖ * ‖_‖
          ≤ (((Q * 2 ^ d - p : ℕ) : ℝ) / (p : ℝ)) * (p : ℝ) :=
            mul_le_mul hc0 hcard_le (norm_nonneg _) (by positivity)
        _ = ((Q * 2 ^ d - p : ℕ) : ℝ) := div_mul_cancel₀ _ hp_pos.ne'
    have hrest_term : ‖∑ ξ ∈ Finset.univ.erase (⟨0, hp.out.pos⟩ : Fin p),
          coeff ξ * ∑ k ∈ S_idx, (z2SignR (bitInner u k) : ℂ) *
            (ZMod.stdAddChar (-(ξ.val : ZMod p) * affPointX (bitDecode k • G)) : ℂ)‖ ≤
        3 * Real.sqrt (p : ℝ) * L1n * (gL1 + ((Q * 2 ^ d - p : ℕ) : ℝ)) := by
      calc _ ≤ ∑ ξ ∈ Finset.univ.erase (⟨0, hp.out.pos⟩ : Fin p),
              ‖coeff ξ * ∑ k ∈ S_idx, (z2SignR (bitInner u k) : ℂ) *
                (ZMod.stdAddChar (-(ξ.val : ZMod p) * affPointX (bitDecode k • G)) : ℂ)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ ξ ∈ Finset.univ.erase (⟨0, hp.out.pos⟩ : Fin p),
              ‖coeff ξ‖ * (3 * Real.sqrt (p : ℝ) * L1n) := by
            refine Finset.sum_le_sum fun ξ hξ => ?_
            rw [norm_mul]
            have hξne : -(ξ.val : ZMod p) ≠ 0 := by
              intro h0
              have h0' : (ξ.val : ZMod p) = 0 := neg_eq_zero.mp h0
              have hval0 : ξ.val = 0 := by
                have := (ZMod.natCast_eq_zero_iff ξ.val p).mp h0'
                exact Nat.eq_zero_of_dvd_of_lt this ξ.isLt
              exact (Finset.mem_erase.mp hξ).1 (Fin.ext hval0)
            have htw := cofactor_one_elliptic_walsh_k_twist_le hp5 a b hΔ G hG_ne hnG hle hsq
              h2mn hL1n hξne u
            exact mul_le_mul_of_nonneg_left htw (norm_nonneg _)
        _ = (3 * Real.sqrt (p : ℝ) * L1n) *
              ∑ ξ ∈ Finset.univ.erase (⟨0, hp.out.pos⟩ : Fin p), ‖coeff ξ‖ := by
            rw [← Finset.sum_mul, mul_comm]
        _ ≤ (3 * Real.sqrt (p : ℝ) * L1n) * (∑ ξ : Fin p, ‖coeff ξ‖) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => norm_nonneg _)
        _ ≤ (3 * Real.sqrt (p : ℝ) * L1n) * (gL1 + ((Q * 2 ^ d - p : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hL1_coeff (by positivity)
    exact (norm_add_le _ _).trans (add_le_add h0_term hrest_term)
  have htri := abs_add_le (z2SignR (bitInner u k0) * g_nat (affPointX (bitDecode k0 • G)).val)
    (∑ k ∈ S_idx, z2SignR (bitInner u k) * g_nat (affPointX (bitDecode k • G)).val)
  linarith

/-- Clean bridge from uniform Walsh bound `E ≤ 2^m / 2^{m_bias}` (`m_bias ≥ 1`) to BOTH
`hFindep` AND `Track25.HasBiasBound`, directly feeding `Track25.sharing_mcCircuit_ge_d_add_m`
and `Track25.sharing_b2Circuit_nl_ge_d_add_m`! -/
lemma track25_indep_and_bias_of_walsh_le {m d m_bias : ℕ} (hmb : 1 ≤ m_bias)
    (F : (Fin m → Bool) → Fin d → Bool)
    (hW : ∀ (c : Fin d → ZMod 2), c ≠ 0 →
      ∀ (w_aff : (Fin m → Bool) → ZMod 2), w_aff ∈ Track25.affSubspace m →
        |∑ k : Fin m → Bool,
            (Track25.chi ((Track25.linComb c (fun i x => boolToZ2 (F x i)) + w_aff) k) : ℝ)| ≤
          ((2 ^ m : ℕ) : ℝ) * (((2 : ℝ) ^ m_bias)⁻¹)) :
    (∀ c : Fin d → ZMod 2, Track25.linComb c (fun i x => boolToZ2 (F x i)) ∈ Track25.affSubspace m → c = 0) ∧
    Track25.HasBiasBound (Track25.affSubspace m)
      (Track25.affSubspace m ⊔
        Submodule.span (ZMod 2) (Set.range fun i : Fin d => fun x => boolToZ2 (F x i))) m_bias := by
  constructor
  · intro c hc_aff
    by_contra hc_ne
    have hbound := hW c hc_ne (Track25.linComb c (fun i x => boolToZ2 (F x i))) hc_aff
    have hzero : ∀ k : Fin m → Bool,
        (Track25.linComb c (fun i x => boolToZ2 (F x i)) +
          Track25.linComb c (fun i x => boolToZ2 (F x i))) k = 0 := fun k => by
      simp only [Pi.add_apply, Track25.z2_add_self]
    simp_rw [hzero, Track25.chi_zero, Rat.cast_one] at hbound
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi] at hbound
    simp only [Fintype.card_bool, Finset.prod_const, Finset.card_fin, nsmul_eq_mul, mul_one,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 ^ m : ℕ))] at hbound
    have h2pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
    have hinv_lt : ((2 : ℝ) ^ m_bias)⁻¹ < 1 := by
      have hge2 : (2 : ℝ) ≤ (2 : ℝ) ^ m_bias := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ m_bias := pow_le_pow_right₀ (by norm_num) hmb
      exact inv_lt_one_of_one_lt₀ (by linarith)
    nlinarith
  · intro w hw_sup hw_not
    rcases Submodule.mem_sup.mp hw_sup with ⟨w_aff, hw_aff, w_sp, hw_sp, rfl⟩
    rcases Finsupp.mem_span_range_iff_exists_finsupp.mp hw_sp with ⟨c_fs, hc_fs⟩
    let c : Fin d → ZMod 2 := fun i => c_fs i
    have hw_sp_eq : w_sp = Track25.linComb c (fun i x => boolToZ2 (F x i)) := by
      rw [← hc_fs, Finsupp.sum_fintype _ _ (fun _ => by simp)]
      rfl
    have hc_ne : c ≠ 0 := by
      intro hc0
      apply hw_not
      have hw0 : w_sp = 0 := by rw [hw_sp_eq, hc0, Track25.linComb_zero]
      rwa [hw0, add_zero]
    have hbound := hW c hc_ne w_aff hw_aff
    have hw_eq : w_aff + w_sp = Track25.linComb c (fun i x => boolToZ2 (F x i)) + w_aff := by
      rw [hw_sp_eq, add_comm]
    rw [hw_eq]
    have hcard : Fintype.card (Fin m → Bool) = 2 ^ m := by
      rw [Fintype.card_pi]; simp
    rw [hcard]
    have hR : ((|∑ x : Fin m → Bool, Track25.chi ((Track25.linComb c (fun i x => boolToZ2 (F x i)) + w_aff) x)| : ℚ) : ℝ) ≤
        ((((2 ^ m : ℕ) : ℚ) * ((2 : ℚ) ^ m_bias)⁻¹ : ℚ) : ℝ) := by
      push_cast
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hbound
    exact_mod_cast hR

lemma K_full_le_of_gap {m q : ℕ} (hq : q < 2 ^ (m + 1))
    (hgap : 800000 * (2 ^ (m + 1) - q) ≤ 2 ^ (m + 1)) :
    3 + 4 * (1 - (q : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ)) ≤ 3000005 / 1000000 := by
  have h2pos : (0 : ℝ) < ((2 ^ (m + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
  have hgapR : 800000 * (((2 ^ (m + 1) : ℕ) : ℝ) - (q : ℝ)) ≤ ((2 ^ (m + 1) : ℕ) : ℝ) := by
    have hcast : ((800000 * (2 ^ (m + 1) - q) : ℕ) : ℝ) ≤ ((2 ^ (m + 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hgap
    rw [Nat.cast_mul, Nat.cast_sub hq.le] at hcast
    simpa using hcast
  have h1 : 1 - (q : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ) ≤ 1 / 800000 := by
    rw [show 1 - (q : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ) =
        (((2 ^ (m + 1) : ℕ) : ℝ) - (q : ℝ)) / ((2 ^ (m + 1) : ℕ) : ℝ) by field_simp]
    rw [div_le_div_iff₀ h2pos (by norm_num)]
    linarith
  linarith

lemma pow_53_40_22_le :
    (53 / 40 : ℝ) ^ 22 ≤ (141018 / 100000 : ℝ) * (53 / 40 : ℝ) ^ 6 * (2 : ℝ) ^ 6 := by
  rw [show (53 / 40 : ℝ) ^ 22 = (53 / 40 : ℝ) ^ 16 * (53 / 40 : ℝ) ^ 6 by rw [← pow_add]]
  calc (53 / 40 : ℝ) ^ 16 * (53 / 40 : ℝ) ^ 6
      ≤ ((141018 / 100000 : ℝ) * 2 ^ 6) * (53 / 40 : ℝ) ^ 6 :=
        mul_le_mul_of_nonneg_right pow_53_40_16_le (by positivity)
    _ = (141018 / 100000 : ℝ) * (53 / 40 : ℝ) ^ 6 * (2 : ℝ) ^ 6 := by ring

lemma pow_53_40_81_le :
    (53 / 40 : ℝ) ^ 81 ≤ (5577 / 1000 : ℝ) * (53 / 40 : ℝ) * (2 : ℝ) ^ 30 := by
  have h5 : (141018 / 100000 : ℝ) ^ 5 ≤ 5577 / 1000 := by norm_num
  rw [show (53 / 40 : ℝ) ^ 81 = ((53 / 40 : ℝ) ^ 16) ^ 5 * (53 / 40 : ℝ) by
    rw [← pow_mul, ← pow_succ]]
  calc ((53 / 40 : ℝ) ^ 16) ^ 5 * (53 / 40 : ℝ)
      ≤ ((141018 / 100000 : ℝ) * 2 ^ 6) ^ 5 * (53 / 40 : ℝ) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) pow_53_40_16_le 5) (by positivity)
    _ = (141018 / 100000 : ℝ) ^ 5 * (53 / 40 : ℝ) * (2 : ℝ) ^ 30 := by
        rw [mul_pow, ← pow_mul]; ring
    _ ≤ (5577 / 1000 : ℝ) * (53 / 40 : ℝ) * (2 : ℝ) ^ 30 := by gcongr

/-- Truncated 22-bit scalar multiplication output `k ↦ x_{0..21}(kG)` on literal Bitcoin `secp256k1`. -/
def secp256k1SmulLow22 (k : Fin 255 → Bool) (i : Fin 22) : Bool :=
  decide (((affPointX (bitDecode k • Secp256k1.G)).val / 2 ^ i.val) % 2 = 1)

/-- Truncated 81-bit scalar multiplication output `k ↦ x_{0..80}(kG)` on literal `NIST P-521`. -/
def p521SmulLow81 (k : Fin 520 → Bool) (i : Fin 81) : Bool :=
  decide (((affPointX (bitDecode k • p521_G)).val / 2 ^ i.val) % 2 = 1)

lemma secp256k1_smul_low22_indep_and_bias :
    (∀ c : Fin 22 → ZMod 2,
      Track25.linComb c (fun i x => boolToZ2 (secp256k1SmulLow22 x i)) ∈ Track25.affSubspace 255 → c = 0) ∧
    Track25.HasBiasBound (Track25.affSubspace 255)
      (Track25.affSubspace 255 ⊔
        Submodule.span (ZMod 2) (Set.range fun i : Fin 22 => fun x => boolToZ2 (secp256k1SmulLow22 x i))) 3 := by
  refine track25_indep_and_bias_of_walsh_le (by omega) secp256k1SmulLow22 fun c hc w_aff hw_aff => ?_
  set Q : ℕ := 2 ^ 234 - 2 ^ 10
  have hQ_eq : Q * 2 ^ 22 = Secp256k1.p + 977 := by decide
  have hQ_le : Q * 2 ^ 22 ≤ 2 ^ 256 := by decide
  have hlog : (2 / Real.pi) * Real.log ((2 ^ (255 + 2 - 22) : ℕ) : ℝ) + 2 ≤ 106 := by
    have hlog2 : Real.log ((2 ^ 235 : ℕ) : ℝ) = 235 * Real.log 2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]; norm_num
    have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have hinv : 2 / Real.pi ≤ 2 / 3.14 := by
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi.le
    rw [show 255 + 2 - 22 = 235 by rfl, hlog2]
    have hl2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have hl2_nn : 0 ≤ 235 * Real.log 2 := by positivity
    calc (2 / Real.pi) * (235 * Real.log 2) + 2
        ≤ (2 / 3.14) * (235 * Real.log 2) + 2 := by
          linarith [mul_le_mul_of_nonneg_right hinv hl2_nn]
      _ ≤ (2 / 3.14) * (235 * 0.6931471808) + 2 := by linarith
      _ ≤ 106 := by norm_num
  have hgL1 : (3 + 4 * (1 - (Secp256k1.p : ℝ) / ((2 ^ 256 : ℕ) : ℝ))) *
      ((9 / 7 : ℝ) * (53 / 40 : ℝ) ^ 22 *
        ((2 / Real.pi) * Real.log ((2 ^ (255 + 2 - 22) : ℕ) : ℝ) + 2)) ≤ 200000 := by
    have hK := K_full_le_of_gap secp_p_nat_bounds.2.2.1 secp_p_nat_bounds.2.2.2.1
    have hp22 := pow_53_40_22_le
    calc _ ≤ (3000005 / 1000000 : ℝ) *
            ((9 / 7 : ℝ) * ((141018 / 100000 : ℝ) * (53 / 40 : ℝ) ^ 6 * (2 : ℝ) ^ 6) * 106) := by
          gcongr
      _ ≤ 200000 := by norm_num
  have hw := cofactor_one_low_d_block_walsh_le (p := Secp256k1.p) (n := Secp256k1.n) (m := 255)
    (d := 22) (Q := Q) secp_p_nat_bounds.1 (0 : ZMod Secp256k1.p) 7 Secp256k1.curve_Δ_ne_zero
    Secp256k1.G Secp256k1.G_ne_zero Secp256k1.n_nsmul_G
    secp_n_nat_bounds.2.2.2.2.1 secp_n_nat_bounds.2.2.2.2.2
    (by omega) secp_p_nat_bounds.2.1 secp_p_nat_bounds.2.2.1 secp_n_nat_bounds.2.1
    (by omega) hQ_le (by unfold secpL1Bound; positivity) secp_n_walsh_L1_le hgL1 c hc w_aff hw_aff
  have hsub : Q * 2 ^ 22 - Secp256k1.p = 977 := by omega
  dsimp only at hw
  rw [hsub] at hw
  have hmul := sqrt_secp_mul_L1_le
  have htail : (1 : ℝ) + ((977 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 232 := by
    have h10 : (2 : ℝ) ^ 10 ≤ (2 : ℝ) ^ 232 := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith [show (1 : ℝ) + ((977 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 10 by norm_num]
  have hnum : 3 * secpC * (200000 + 977) + 1 ≤ (2 : ℝ) ^ 20 := by unfold secpC; norm_num
  calc _ ≤ 1 + ((977 : ℕ) : ℝ) + 3 * Real.sqrt (Secp256k1.p : ℝ) * secpL1Bound * (200000 + ((977 : ℕ) : ℝ)) := hw
    _ ≤ (2 : ℝ) ^ 232 + 3 * (secpC * (2 : ℝ) ^ 232) * (200000 + 977) := by
        have hmul2 : 3 * Real.sqrt (Secp256k1.p : ℝ) * secpL1Bound * (200000 + ((977 : ℕ) : ℝ)) ≤
            3 * (secpC * (2 : ℝ) ^ 232) * (200000 + 977) := by
          have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 3))
            (by norm_num : (0 : ℝ) ≤ 200000 + 977)
          simpa only [mul_assoc, Nat.cast_ofNat] using h1
        exact add_le_add htail hmul2
    _ = (3 * secpC * (200000 + 977) + 1) * (2 : ℝ) ^ 232 := by set P := (2 : ℝ) ^ 232; ring
    _ ≤ (2 : ℝ) ^ 20 * (2 : ℝ) ^ 232 := mul_le_mul_of_nonneg_right hnum (by positivity)
    _ = ((2 ^ 255 : ℕ) : ℝ) * (((2 : ℝ) ^ 3)⁻¹) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add,
          show (2 : ℝ) ^ 255 = (2 : ℝ) ^ 252 * (2 : ℝ) ^ 3 by rw [← pow_add],
          mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]

/-- **[FLAGSHIP A2.2a — Bitcoin `secp256k1` Truncated Multi-Output `k ↦ x_{0..21}(kG)` `MC ≥ 25`]:**
Wired directly into `Track25.sharing_mcCircuit_ge_d_add_m` (`d = 22, m_bias = 3`). -/
theorem secp256k1_smul_low22_mc_ge_25 (C : MCCircuit 255 22)
    (hC : C.computes secp256k1SmulLow22) :
    25 ≤ C.mcSize :=
  Track25.sharing_mcCircuit_ge_d_add_m (by omega) (by omega)
    secp256k1_smul_low22_indep_and_bias.1 secp256k1_smul_low22_indep_and_bias.2 C hC

/-- **[FLAGSHIP A2.2b — Bitcoin `secp256k1` Truncated Multi-Output `k ↦ x_{0..21}(kG)` Full-`B₂` `C_{B₂}^{nl} ≥ 25`]:** -/
theorem secp256k1_smul_low22_b2_nl_ge_25 (C : Track25.B2Circuit 255 22)
    (hC : C.computes secp256k1SmulLow22) :
    25 ≤ C.nonlinearGateCount :=
  Track25.sharing_b2Circuit_nl_ge_d_add_m (by omega) (by omega)
    secp256k1_smul_low22_indep_and_bias.1 secp256k1_smul_low22_indep_and_bias.2 C hC

lemma p521_smul_low81_indep_and_bias :
    (∀ c : Fin 81 → ZMod 2,
      Track25.linComb c (fun i x => boolToZ2 (p521SmulLow81 x i)) ∈ Track25.affSubspace 520 → c = 0) ∧
    Track25.HasBiasBound (Track25.affSubspace 520)
      (Track25.affSubspace 520 ⊔
        Submodule.span (ZMod 2) (Set.range fun i : Fin 81 => fun x => boolToZ2 (p521SmulLow81 x i))) 3 := by
  refine track25_indep_and_bias_of_walsh_le (by omega) p521SmulLow81 fun c hc w_aff hw_aff => ?_
  set Q : ℕ := 2 ^ 440
  have hQ_eq : Q * 2 ^ 81 = p521_p + 1 := by decide
  have hQ_le : Q * 2 ^ 81 ≤ 2 ^ 521 := by decide
  have hlog : (2 / Real.pi) * Real.log ((2 ^ (520 + 2 - 81) : ℕ) : ℝ) + 2 ≤ 197 := by
    have hlog2 : Real.log ((2 ^ 441 : ℕ) : ℝ) = 441 * Real.log 2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]; norm_num
    have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have hinv : 2 / Real.pi ≤ 2 / 3.14 := by
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi.le
    rw [show 520 + 2 - 81 = 441 by rfl, hlog2]
    have hl2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have hl2_nn : 0 ≤ 441 * Real.log 2 := by positivity
    calc (2 / Real.pi) * (441 * Real.log 2) + 2
        ≤ (2 / 3.14) * (441 * Real.log 2) + 2 := by
          linarith [mul_le_mul_of_nonneg_right hinv hl2_nn]
      _ ≤ (2 / 3.14) * (441 * 0.6931471808) + 2 := by linarith
      _ ≤ 197 := by norm_num
  set gL1_val : ℝ := (3000005 / 1000000 : ℝ) * ((9 / 7 : ℝ) * ((5577 / 1000 : ℝ) * (53 / 40 : ℝ) * (2 : ℝ) ^ 30) * 197)
  have hgL1 : (3 + 4 * (1 - (p521_p : ℝ) / ((2 ^ 521 : ℕ) : ℝ))) *
      ((9 / 7 : ℝ) * (53 / 40 : ℝ) ^ 81 *
        ((2 / Real.pi) * Real.log ((2 ^ (520 + 2 - 81) : ℕ) : ℝ) + 2)) ≤ gL1_val := by
    have hK := K_full_le_of_gap p521_p_nat_bounds.2.2.1 p521_p_nat_bounds.2.2.2.1
    have hp81 := pow_53_40_81_le
    dsimp only [gL1_val]
    gcongr
  have hw := cofactor_one_low_d_block_walsh_le (p := p521_p) (n := p521_n) (m := 520)
    (d := 81) (Q := Q) p521_p_nat_bounds.1 (-3 : ZMod p521_p) (p521_b : ZMod p521_p)
    p521_curve_Δ_ne_zero p521_G p521_G_ne_zero p521_n_nsmul_G
    p521_n_nat_bounds.2.2.2.2.1 p521_n_nat_bounds.2.2.2.2.2
    (by omega) p521_p_nat_bounds.2.1 p521_p_nat_bounds.2.2.1 p521_n_nat_bounds.2.1
    (by omega) hQ_le (by unfold p521L1Bound; positivity) p521_n_walsh_L1_le hgL1 c hc w_aff hw_aff
  have hsub : Q * 2 ^ 81 - p521_p = 1 := by omega
  dsimp only at hw
  rw [hsub] at hw
  have hmul := sqrt_p521_mul_L1_le
  have htail : (1 : ℝ) + ((1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 468 := by
    have h2 : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 468 := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith [show (1 : ℝ) + ((1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 2 by norm_num]
  have hnum : 3 * p521C * (gL1_val + 1) + 1 ≤ (2 : ℝ) ^ 49 := by
    dsimp only [gL1_val]; unfold p521C; norm_num
  calc _ ≤ 1 + ((1 : ℕ) : ℝ) + 3 * Real.sqrt (p521_p : ℝ) * p521L1Bound * (gL1_val + ((1 : ℕ) : ℝ)) := hw
    _ ≤ (2 : ℝ) ^ 468 + 3 * (p521C * (2 : ℝ) ^ 468) * (gL1_val + 1) := by
        have hg_nn : 0 ≤ gL1_val + 1 := by dsimp [gL1_val]; positivity
        have hmul2 : 3 * Real.sqrt (p521_p : ℝ) * p521L1Bound * (gL1_val + ((1 : ℕ) : ℝ)) ≤
            3 * (p521C * (2 : ℝ) ^ 468) * (gL1_val + 1) := by
          have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 3)) hg_nn
          simpa only [mul_assoc, Nat.cast_one] using h1
        exact add_le_add htail hmul2
    _ = (3 * p521C * (gL1_val + 1) + 1) * (2 : ℝ) ^ 468 := by set P := (2 : ℝ) ^ 468; ring
    _ ≤ (2 : ℝ) ^ 49 * (2 : ℝ) ^ 468 := mul_le_mul_of_nonneg_right hnum (by positivity)
    _ = ((2 ^ 520 : ℕ) : ℝ) * (((2 : ℝ) ^ 3)⁻¹) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add,
          show (2 : ℝ) ^ 520 = (2 : ℝ) ^ 517 * (2 : ℝ) ^ 3 by rw [← pow_add],
          mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]

/-- **[FLAGSHIP A2.2c — `NIST P-521` Truncated Multi-Output `k ↦ x_{0..80}(kG)` `MC ≥ 84`]:**
Wired directly into `Track25.sharing_mcCircuit_ge_d_add_m` (`d = 81, m_bias = 3`). -/
theorem p521_smul_low81_mc_ge_84 (C : MCCircuit 520 81)
    (hC : C.computes p521SmulLow81) :
    84 ≤ C.mcSize :=
  Track25.sharing_mcCircuit_ge_d_add_m (by omega) (by omega)
    p521_smul_low81_indep_and_bias.1 p521_smul_low81_indep_and_bias.2 C hC

/-- **[FLAGSHIP A2.2d — `NIST P-521` Truncated Multi-Output `k ↦ x_{0..80}(kG)` Full-`B₂` `C_{B₂}^{nl} ≥ 84`]:** -/
theorem p521_smul_low81_b2_nl_ge_84 (C : Track25.B2Circuit 520 81)
    (hC : C.computes p521SmulLow81) :
    84 ≤ C.nonlinearGateCount :=
  Track25.sharing_b2Circuit_nl_ge_d_add_m (by omega) (by omega)
    p521_smul_low81_indep_and_bias.1 p521_smul_low81_indep_and_bias.2 C hC

/-! ### 5.3 Unified Master Capstone Theorem (All Zero-Hypothesis `secp256k1` + `NIST P-521` Floors) -/

/-- **[UNIFIED TRACK 33 MASTER CAPSTONE — Zero-Hypothesis Unconditional Arbitrary-Depth Bitcoin
`secp256k1` & `NIST P-521` Lower Bounds (Blueprint A Tier A-I + A-II)]:**
Bundles all 22 concrete zero-hypothesis unconditional lower-bound theorems (20 top-level conjuncts)
proved purely from the 1-term rational Lyapunov Riesz–Weil engine (transfer upper bound `λ = 53/40`)
with zero unproved primality, order, cofactor, Weil, or `G4` hypotheses:
1. Curve membership `isValidX` (255/520-bit domain): `MC ≥ 21` / `MAJ ∘ XOR > 2^{20.92}` (`secp256k1`),
   `MC ≥ 46` / `MAJ ∘ XOR > 2^{45.83}` (`NIST P-521`);
2. Taproot symmetric ECDLP (`1_{n/4 < k < 3n/4}` from `x(kG) < 2^255 / 2^520`): `MC ≥ 19` (`secp256k1`),
   `MC ≥ 44` (`NIST P-521`);
3. BIP-340 / even-`y` `lift_x(x) ↦ lsb(k)` (`x < 2^255 / 2^520`, zero `G4`): `MC ≥ 18` (`secp256k1`),
   `MC ≥ 43` (`NIST P-521`);
4. Scalar multiplication single output bits `k ↦ x_j(kG)` (`k ∈ [1, 2^255 / 2^520)`):
   LSB `MC ≥ 20`, MSB `MC ≥ 20`, EVERY bit `MC ≥ 12` (`secp256k1`);
   LSB `MC ≥ 45`, MSB `MC ≥ 45`, EVERY bit `MC ≥ 36` (`NIST P-521`);
5. Arbitrary `(242, 13)` / `(491, 29)` bit-partition `signRank(isValidX)` & `UPP`:
   `signRank ≥ 54`, `UPP ≥ 6` (`secp256k1`); `signRank ≥ 11760`, `UPP ≥ 14` (`NIST P-521`);
6. Truncated multi-output `k ↦ x_{0..d-1}(kG)` (`MCCircuit` & `B2Circuit`):
   `MC, C_{B₂}^{nl} ≥ 25` at `d = 22` (`secp256k1`); `MC, C_{B₂}^{nl} ≥ 84` at `d = 81` (`NIST P-521`). -/
theorem track33_unconditional_bitcoin_p521_master_capstone :
    -- 1. Curve membership `isValidX` (`MC` & `MAJ ∘ XOR`)
    (∀ C : MCCircuit 255 1, (∀ x, C.eval x ⟨0, Nat.zero_lt_one⟩ = isValidSecpX x) → 21 ≤ C.mcSize) ∧
    (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s secpValidSign → 1984197 < s ∧ 2 ^ 2092 < s ^ 100) ∧
    (∀ C : MCCircuit 520 1, (∀ x, C.eval x ⟨0, Nat.zero_lt_one⟩ = isValidP521X x) → 46 ≤ C.mcSize) ∧
    (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s p521ValidSign → 2 ^ 45 < s ∧ 2 ^ 4583 < s ^ 100) ∧
    -- 2. Taproot symmetric ECDLP (`1_{n/4 < k < 3n/4}` from `x(kG)`)
    (∀ C : MCCircuit 255 1,
      (∀ k : ZMod Secp256k1.n, k ≠ 0 →
        ∀ hlt : (affPointX (k.val • Secp256k1.G)).val < 2 ^ 255,
          C.eval (decodeFinBits (affPointX (k.val • Secp256k1.G)).val hlt) ⟨0, Nat.zero_lt_one⟩ =
            taprootMidScalarBit Secp256k1.n k) → 19 ≤ C.mcSize) ∧
    (∀ C : MCCircuit 520 1,
      (∀ k : ZMod p521_n, k ≠ 0 →
        ∀ hlt : (affPointX (k.val • p521_G)).val < 2 ^ 520,
          C.eval (decodeFinBits (affPointX (k.val • p521_G)).val hlt) ⟨0, Nat.zero_lt_one⟩ =
            taprootMidScalarBit p521_n k) → 44 ≤ C.mcSize) ∧
    -- 3. BIP-340 / even-`y` `lift_x(x) ↦ lsb(k)` (`y` even, zero `G4`!)
    (∀ C : MCCircuit 255 1,
      (∀ k : ZMod Secp256k1.n, k ≠ 0 → (affPointY (k.val • Secp256k1.G)).val % 2 = 0 →
        ∀ hlt : (affPointX (k.val • Secp256k1.G)).val < 2 ^ 255,
          C.eval (decodeFinBits (affPointX (k.val • Secp256k1.G)).val hlt) ⟨0, Nat.zero_lt_one⟩ =
            decide (k.val % 2 = 1)) → 18 ≤ C.mcSize) ∧
    (∀ C : MCCircuit 520 1,
      (∀ k : ZMod p521_n, k ≠ 0 → (affPointY (k.val • p521_G)).val % 2 = 0 →
        ∀ hlt : (affPointX (k.val • p521_G)).val < 2 ^ 520,
          C.eval (decodeFinBits (affPointX (k.val • p521_G)).val hlt) ⟨0, Nat.zero_lt_one⟩ =
            decide (k.val % 2 = 1)) → 43 ≤ C.mcSize) ∧
    -- 4. Scalar multiplication single output bits `k ↦ x_j(kG)` (LSB, MSB, & EVERY bit `j`)
    (∀ C : MCCircuit 255 1,
      (∀ k, k ≠ (fun _ => false) →
        C.eval k ⟨0, Nat.zero_lt_one⟩ = decide ((affPointX (bitDecode k • Secp256k1.G)).val % 2 = 1)) →
      20 ≤ C.mcSize) ∧
    (∀ C : MCCircuit 255 1,
      (∀ k, k ≠ (fun _ => false) →
        C.eval k ⟨0, Nat.zero_lt_one⟩ = decide (((affPointX (bitDecode k • Secp256k1.G)).val / 2 ^ 255) % 2 = 1)) →
      20 ≤ C.mcSize) ∧
    (∀ j < 256, ∀ C : MCCircuit 255 1,
      (∀ k, k ≠ (fun _ => false) →
        C.eval k ⟨0, Nat.zero_lt_one⟩ = decide (((affPointX (bitDecode k • Secp256k1.G)).val / 2 ^ j) % 2 = 1)) →
      12 ≤ C.mcSize) ∧
    (∀ C : MCCircuit 520 1,
      (∀ k, k ≠ (fun _ => false) →
        C.eval k ⟨0, Nat.zero_lt_one⟩ = decide ((affPointX (bitDecode k • p521_G)).val % 2 = 1)) →
      45 ≤ C.mcSize) ∧
    (∀ C : MCCircuit 520 1,
      (∀ k, k ≠ (fun _ => false) →
        C.eval k ⟨0, Nat.zero_lt_one⟩ = decide (((affPointX (bitDecode k • p521_G)).val / 2 ^ 520) % 2 = 1)) →
      45 ≤ C.mcSize) ∧
    (∀ j < 521, ∀ C : MCCircuit 520 1,
      (∀ k, k ≠ (fun _ => false) →
        C.eval k ⟨0, Nat.zero_lt_one⟩ = decide (((affPointX (bitDecode k • p521_G)).val / 2 ^ j) % 2 = 1)) →
      36 ≤ C.mcSize) ∧
    -- 5. Arbitrary bit-partition `signRank` & `UPP`
    (∀ S : Finset (Fin 255), S.card = 242 →
      54 ≤ signRank (boolSignMatrix (fun u v => isValidSecpX (mergePartitionBits S u v))) ∧
      ∀ P : UPPProtocol (PartitionLeft S) (PartitionRight S),
        P.Computes (fun u v => isValidSecpX (mergePartitionBits S u v)) → 6 ≤ P.depth) ∧
    (∀ S : Finset (Fin 520), S.card = 491 →
      11760 ≤ signRank (boolSignMatrix (fun u v => isValidP521X (mergePartitionBits S u v))) ∧
      ∀ P : UPPProtocol (PartitionLeft S) (PartitionRight S),
        P.Computes (fun u v => isValidP521X (mergePartitionBits S u v)) → 14 ≤ P.depth) ∧
    -- 6. Truncated multi-output `k ↦ x_{0..d-1}(kG)` (`MCCircuit` & `B2Circuit`)
    (∀ C : MCCircuit 255 22, C.computes secp256k1SmulLow22 → 25 ≤ C.mcSize) ∧
    (∀ C : Track25.B2Circuit 255 22, C.computes secp256k1SmulLow22 → 25 ≤ C.nonlinearGateCount) ∧
    (∀ C : MCCircuit 520 81, C.computes p521SmulLow81 → 84 ≤ C.mcSize) ∧
    (∀ C : Track25.B2Circuit 520 81, C.computes p521SmulLow81 → 84 ≤ C.nonlinearGateCount) :=
  ⟨secp256k1_isValidX_mc_ge_21,
   fun _ h => ⟨(secp256k1_isValidX_maj_xor_gt h).1, (secp256k1_isValidX_maj_xor_gt h).2.2⟩,
   p521_isValidX_mc_ge_46,
   fun _ h => ⟨(p521_isValidX_maj_xor_gt h).2.1, (p521_isValidX_maj_xor_gt h).2.2⟩,
   secp256k1_taproot_sym_ecdlp_mc_ge_19,
   p521_taproot_sym_ecdlp_mc_ge_44,
   secp256k1_bip340_lift_x_mc_ge_18,
   p521_bip340_lift_x_mc_ge_43,
   secp256k1_smul_x_lsb_mc_ge_20,
   secp256k1_smul_x_msb_mc_ge_20,
   fun j hj C hC => secp256k1_smul_x_any_bit_mc_ge_12 j hj C hC,
   p521_smul_x_lsb_mc_ge_45,
   p521_smul_x_msb_mc_ge_45,
   fun j hj C hC => p521_smul_x_any_bit_mc_ge_36 j hj C hC,
   fun S hS => ⟨secp256k1_isValidX_arbitrary_partition_signRank_ge_54 S hS,
     fun P hP => secp256k1_isValidX_arbitrary_partition_upp_ge_6 S hS P hP⟩,
   fun S hS => ⟨p521_isValidX_arbitrary_partition_signRank_ge_11760 S hS,
     fun P hP => p521_isValidX_arbitrary_partition_upp_ge_14 S hS P hP⟩,
   secp256k1_smul_low22_mc_ge_25,
   secp256k1_smul_low22_b2_nl_ge_25,
   p521_smul_low81_mc_ge_84,
   p521_smul_low81_b2_nl_ge_84⟩

end Section5TierA2AndCapstone

end RhoFloor.Frontier.Track33
