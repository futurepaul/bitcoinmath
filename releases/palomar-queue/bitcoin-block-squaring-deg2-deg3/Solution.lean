module

public import BlockSquaring.Defs
import BlockSquaring

/-!
# Solution Module for `bitcoin-block-squaring-deg2-deg3`

Exports complete, kernel-checked proofs of all 60 headline theorems stated in `Challenge.lean`
under the exact same declaration names and syntactically identical types in namespace
`BlockSquaring`, strictly within `[propext, Classical.choice, Quot.sound]`, with zero
placeholders and default recursion/heartbeat limits.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024

namespace BlockSquaring

open scoped BigOperators Polynomial

/-- Exact finite-grid reproduction of `walshRieszSum` by the shifted trapezoidal kernel `trapKernel`. -/
theorem trapKernel_reproduces_walshRieszSum
    {m A M : ℕ} (hm : 1 ≤ m) (hBA : 2 ^ (m - 1) < A) (hAlias : A + 2 ^ (m - 1) ≤ M) (hM : 0 < M)
    (a : Fin m → Bool) (θ : ℝ) :
    walshRieszSum a θ =
      ((M : ℝ) : ℂ)⁻¹ *
        ∑ t : Fin M, walshRieszSum a ((t.val : ℝ) / (M : ℝ)) *
          trapKernel A (2 ^ (m - 1)) (2 ^ (m - 1)) (θ - (t.val : ℝ) / (M : ℝ)) :=
  Proofs.trapKernel_reproduces_walshRieszSum hm hBA hAlias hM a θ

/-- Sub-prime prime-modulus `L¹` bound `(A + B) / (A - B)` for `trapKernel` whenever `A ≤ p`. -/
theorem trapKernel_prime_L1_subprime_le
    {p A B c : ℕ} (hp : 0 < p) (hB : 0 < B) (hBA : B < A) (hAp : A ≤ p) (φ : ℝ) :
    ((p : ℝ)⁻¹) * ∑ ξ : Fin p, ‖trapKernel A B c ((ξ.val : ℝ) / (p : ℝ) - φ)‖ ≤
      ((A : ℝ) + (B : ℝ)) / ((A - B : ℕ) : ℝ) :=
  Proofs.trapKernel_prime_L1_subprime_le hp hB hBA hAp φ

/-- Dyadic-grid Walsh–Riesz `L¹` bound `(9/7) * (53/40)^m` for all `q ≥ 1`. -/
theorem walshRiesz_dyadic_L1_le_1term {m q : ℕ} (hq : 1 ≤ q) (a : Fin m → Bool) :
    ((q * 2 ^ m : ℕ) : ℝ)⁻¹ *
      ∑ t : Fin (q * 2 ^ m), ‖walshRieszSum a ((t.val : ℝ) / ((q * 2 ^ m : ℕ) : ℝ))‖ ≤
        (9 / 7 : ℝ) * (53 / 40 : ℝ) ^ m :=
  Proofs.walshRiesz_dyadic_L1_le_1term hq a

/-- Sharper dyadic-grid Walsh–Riesz `L¹` bound `(263/200) * (1323/1000)^m` for all `q ≥ 1`. -/
theorem walshRiesz_dyadic_L1_le_2term {m q : ℕ} (hq : 1 ≤ q) (a : Fin m → Bool) :
    ((q * 2 ^ m : ℕ) : ℝ)⁻¹ *
      ∑ t : Fin (q * 2 ^ m), ‖walshRieszSum a ((t.val : ℝ) / ((q * 2 ^ m : ℕ) : ℝ))‖ ≤
        (263 / 200 : ℝ) * (1323 / 1000 : ℝ) ^ m :=
  Proofs.walshRiesz_dyadic_L1_le_2term hq a

/-- Sub-prime prime-modulus Walsh–Riesz `L¹` bound with base `53/40` whenever `2^{k + s - 1} ≤ p`. -/
theorem prime_walshRiesz_L1_subprime_1term
    {k s p : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) (hAp : 2 ^ (k + s - 1) ≤ p) (a : Fin k → Bool) :
    ((p : ℝ)⁻¹) * ∑ ξ : Fin p, ‖walshRieszSum a ((ξ.val : ℝ) / (p : ℝ))‖ ≤
      (((2 ^ s : ℕ) : ℝ) + 1) / (((2 ^ s : ℕ) : ℝ) - 1) * ((9 / 7 : ℝ) * (53 / 40 : ℝ) ^ k) :=
  Proofs.prime_walshRiesz_L1_subprime_1term hk hs hAp a

/-- Sub-prime prime-modulus Walsh–Riesz `L¹` bound with base `1323/1000` whenever `2^{k + s - 1} ≤ p`. -/
theorem prime_walshRiesz_L1_subprime_2term
    {k s p : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) (hAp : 2 ^ (k + s - 1) ≤ p) (a : Fin k → Bool) :
    ((p : ℝ)⁻¹) * ∑ ξ : Fin p, ‖walshRieszSum a ((ξ.val : ℝ) / (p : ℝ))‖ ≤
      (((2 ^ s : ℕ) : ℝ) + 1) / (((2 ^ s : ℕ) : ℝ) - 1) * ((263 / 200 : ℝ) * (1323 / 1000 : ℝ) ^ k) :=
  Proofs.prime_walshRiesz_L1_subprime_2term hk hs hAp a

/-- Universal 2-shift non-squareness of `H(X) * H(X + c)` for every prime `p ≥ 5`, every `(a, b)`, and every `c ≠ 0`. -/
theorem weierstrass_cubic_shift_not_isSquare {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (a b : ZMod p) {c : ZMod p} (hc : c ≠ 0) :
    let f₁ := shiftedWeierstrassPoly a b 0
    let f₂ := shiftedWeierstrassPoly a b c
    (f₁ * f₂).Monic ∧ (f₁ * f₂).natDegree = 6 ∧ ¬ IsSquare (f₁ * f₂) :=
  Proofs.weierstrass_cubic_shift_not_isSquare hp5 a b hc

/-- Nonvanishing of the `NIST P-521` shift-resultant factor `(c³ - 9 c)² - 27(4 - b₅₂₁²)` for all `c : ZMod p521_p`. -/
theorem p521_shift_resultant_no_roots (c : ZMod p521_p) :
    (c ^ 3 - 9 * c) ^ 2 ≠ 27 * (4 - (p521_b : ZMod p521_p) ^ 2) :=
  Proofs.p521_shift_resultant_no_roots c

/-- Nonvanishing of the `NIST P-521` curve cubic `x³ - 3 x + b₅₂₁` for all `x : ZMod p521_p`. -/
theorem p521_cubic_ne_zero (x : ZMod p521_p) :
    x ^ 3 + (-3 : ZMod p521_p) * x + (p521_b : ZMod p521_p) ≠ 0 :=
  Proofs.p521_cubic_ne_zero x

/-- Global 2-shift smoothness of `NIST P-521` over every field `K` of characteristic `p521_p`. -/
theorem p521_2shift_globally_smooth
    {K : Type*} [Field K] [CharP K p521_p]
    {c : ZMod p521_p} (hc : c ≠ 0) :
    let φ : ZMod p521_p →+* K := ZMod.castHom (dvd_refl p521_p) K
    let cK : K := φ c
    let bK : K := φ (p521_b : ZMod p521_p)
    (∀ x : K, ¬ (x ^ 3 + (-3 : K) * x + bK = 0 ∧ (x + cK) ^ 3 + (-3 : K) * (x + cK) + bK = 0)) ∧
    (∀ x : K, ¬ (x ^ 3 + (-3 : K) * x + bK = 0 ∧ 3 * x ^ 2 + (-3 : K) = 0)) :=
  Proofs.p521_2shift_globally_smooth hc

/-- `GloballyShiftSmooth` predicate for `NIST P-521`. -/
theorem p521_globallyShiftSmooth :
    GloballyShiftSmooth (p := p521_p) (-3 : ZMod p521_p) (p521_b : ZMod p521_p) :=
  Proofs.p521_globallyShiftSmooth

/-- Nonvanishing of the Bitcoin `secp256k1` shift-resultant factor `c⁶ + 27 · 7²` for all `c : ZMod secp256k1_p`. -/
theorem secp256k1_shift_resultant_no_roots (c : ZMod secp256k1_p) :
    c ^ 6 + 27 * (7 : ZMod secp256k1_p) ^ 2 ≠ 0 :=
  Proofs.secp256k1_shift_resultant_no_roots c

/-- Nonvanishing of the Bitcoin `secp256k1` curve cubic `x³ + 7` for all `x : ZMod secp256k1_p`. -/
theorem secp256k1_cubic_ne_zero (x : ZMod secp256k1_p) :
    x ^ 3 + (7 : ZMod secp256k1_p) ≠ 0 :=
  Proofs.secp256k1_cubic_ne_zero x

/-- Global 2-shift smoothness of Bitcoin `secp256k1` over every field `K` of characteristic `secp256k1_p`. -/
theorem secp256k1_2shift_globally_smooth
    {K : Type*} [Field K] [CharP K secp256k1_p]
    {c : ZMod secp256k1_p} (hc : c ≠ 0) :
    let φ : ZMod secp256k1_p →+* K := ZMod.castHom (dvd_refl secp256k1_p) K
    let cK : K := φ c
    (∀ x : K, ¬ (x ^ 3 + (0 : K) * x + (7 : K) = 0 ∧ (x + cK) ^ 3 + (0 : K) * (x + cK) + (7 : K) = 0)) ∧
    (∀ x : K, ¬ (x ^ 3 + (0 : K) * x + (7 : K) = 0 ∧ 3 * x ^ 2 + (0 : K) = 0)) :=
  Proofs.secp256k1_2shift_globally_smooth hc

/-- `GloballyShiftSmooth` predicate for Bitcoin `secp256k1`. -/
theorem secp256k1_globallyShiftSmooth :
    GloballyShiftSmooth (p := secp256k1_p) (0 : ZMod secp256k1_p) (7 : ZMod secp256k1_p) :=
  Proofs.secp256k1_globallyShiftSmooth

/-- Arbitrary-cardinality shifted-cubic product non-squareness for any globally shift-smooth cubic and nonempty `S : Finset (ZMod p)`. -/
theorem shifted_cubic_finset_prod_not_isSquare {p : ℕ} [Fact p.Prime]
    {a b : ZMod p} (hsmooth : GloballyShiftSmooth a b)
    {S : Finset (ZMod p)} (hS : S.Nonempty) :
    let P : (ZMod p)[X] := ∏ s ∈ S, shiftedWeierstrassPoly a b s
    P.Monic ∧ P.natDegree = 3 * S.card ∧ ¬ IsSquare P :=
  Proofs.shifted_cubic_finset_prod_not_isSquare hsmooth hS

/-- Universal degree-`≤ 2` Boolean polynomial correlation bound for any prime `p ≥ 5` and short Weierstrass cubic. -/
theorem deg2_block_squaring_corr_le
    {p k r : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (hrp : 2 ^ r ≤ p)
    (a_c b_c : ZMod p)
    {L1_bound : ℝ} (hL1_nn : 0 ≤ L1_bound)
    (hL1 : ∀ mask : Fin k → Bool,
      ((p : ℝ)⁻¹) * ∑ ξ : Fin p, ‖walshRieszSum mask ((ξ.val : ℝ) / (p : ℝ))‖ ≤ L1_bound)
    (q : (Fin (k + r) → Bool) → ZMod 2) (hq : HasBoolDegLe 2 q) :
    (((2 ^ (k + r) : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin (k + r) → Bool,
        (quadraticChar (ZMod p) ((bitDecode x : ZMod p) ^ 3 + a_c * (bitDecode x : ZMod p) + b_c) : ℝ) *
        z2SignR (q x)|) ^ 2 ≤
      ((2 ^ r : ℕ) : ℝ)⁻¹ + 6 * Real.sqrt (p : ℝ) * L1_bound * ((2 ^ k : ℕ) : ℝ)⁻¹ :=
  Proofs.deg2_block_squaring_corr_le hp5 hrp a_c b_c hL1_nn hL1 q hq

/-- General constant-degree-`d` iterated block-squaring correlation bound on any globally shift-smooth cubic. -/
theorem deg_d_block_squaring_corr_le
    {p k : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {a_c b_c : ZMod p} (hsmooth : GloballyShiftSmooth a_c b_c)
    {L1_bound : ℝ} (hL1_nn : 0 ≤ L1_bound)
    (hL1 : ∀ mask : Fin k → Bool,
      ((p : ℝ)⁻¹) * ∑ ξ : Fin p, ‖walshRieszSum mask ((ξ.val : ℝ) / (p : ℝ))‖ ≤ L1_bound) :
    ∀ (rs : List ℕ) (R : ℕ) (S : Finset ℕ),
      S.Nonempty → (∀ s ∈ S, s < 2 ^ R) → 2 ^ (R + rs.sum) ≤ p →
      ∀ (q : (Fin (k + rs.sum) → Bool) → ZMod 2), HasBoolDegLe (rs.length + 1) q →
        ((2 ^ (k + rs.sum) : ℕ) : ℝ)⁻¹ *
          |∑ x : Fin (k + rs.sum) → Bool,
            (∏ s ∈ S, (quadraticChar (ZMod p)
              ((((2 ^ R : ℕ) : ZMod p) * (bitDecode x : ZMod p) + (s : ZMod p)) ^ 3 +
                a_c * (((2 ^ R : ℕ) : ZMod p) * (bitDecode x : ZMod p) + (s : ZMod p)) + b_c) : ℝ)) *
            z2SignR (q x)| ≤
          iterBlockBound
            (((3 * S.card * 2 ^ rs.length : ℕ) : ℝ) * Real.sqrt (p : ℝ) * L1_bound * ((2 ^ k : ℕ) : ℝ)⁻¹)
            rs :=
  Proofs.deg_d_block_squaring_corr_le hp3 hsmooth hL1_nn hL1

/-- Explicit degree-`≤ 3` two-level block-squaring correlation bound on any globally shift-smooth cubic. -/
theorem deg3_block_squaring_corr_le
    {p k r₁ r₂ : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (hrp : 2 ^ (r₁ + r₂) ≤ p)
    {a_c b_c : ZMod p} (hsmooth : GloballyShiftSmooth a_c b_c)
    {L1_bound : ℝ} (hL1_nn : 0 ≤ L1_bound)
    (hL1 : ∀ mask : Fin k → Bool,
      ((p : ℝ)⁻¹) * ∑ ξ : Fin p, ‖walshRieszSum mask ((ξ.val : ℝ) / (p : ℝ))‖ ≤ L1_bound)
    (q : (Fin (k + (r₁ + r₂)) → Bool) → ZMod 2) (hq : HasBoolDegLe 3 q) :
    (((2 ^ (k + (r₁ + r₂)) : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin (k + (r₁ + r₂)) → Bool,
        (quadraticChar (ZMod p) ((bitDecode x : ZMod p) ^ 3 + a_c * (bitDecode x : ZMod p) + b_c) : ℝ) *
        z2SignR (q x)|) ^ 2 ≤
      ((2 ^ r₁ : ℕ) : ℝ)⁻¹ +
        Real.sqrt (((2 ^ r₂ : ℕ) : ℝ)⁻¹ + 12 * Real.sqrt (p : ℝ) * L1_bound * ((2 ^ k : ℕ) : ℝ)⁻¹) :=
  Proofs.deg3_block_squaring_corr_le hp3 hrp hsmooth hL1_nn hL1 q hq

/-- Correlation-to-weight lower bound for `THR_W ∘ Poly_d`. -/
theorem intThreshold_polyDeg_nat_ge {m d W N : ℕ} {target : (Fin m → Bool) → ℝ}
    (htarget : ∀ x, target x = 1 ∨ target x = -1)
    (hN : 0 < N)
    (hcorr : ∀ q : (Fin m → Bool) → ZMod 2, HasBoolDegLe d q →
      ((2 ^ m : ℕ) : ℝ)⁻¹ * |∑ x : Fin m → Bool, target x * z2SignR (q x)| < (N : ℝ)⁻¹)
    (hcomp : ComputedByIntThresholdOfPolyDeg d W target) :
    N + 1 ≤ W :=
  Proofs.intThreshold_polyDeg_nat_ge htarget hN hcorr hcomp

/-- Correlation-to-fan-in lower bound for `MAJ_s ∘ Poly_d`. -/
theorem majOfPolyDeg_nat_ge {m d s N : ℕ} {target : (Fin m → Bool) → ℝ}
    (htarget : ∀ x, target x = 1 ∨ target x = -1)
    (hN : 0 < N)
    (hcorr : ∀ q : (Fin m → Bool) → ZMod 2, HasBoolDegLe d q →
      ((2 ^ m : ℕ) : ℝ)⁻¹ * |∑ x : Fin m → Bool, target x * z2SignR (q x)| < (N : ℝ)⁻¹)
    (hcomp : ComputedByMajOfPolyDeg d s target) :
    N + 1 ≤ s :=
  Proofs.majOfPolyDeg_nat_ge htarget hN hcorr hcomp

/-- Structural collapse of any `MCCircuit m 1` onto a codimension-`≤ h` affine subspace where it agrees with a degree-`≤ 2` polynomial. -/
theorem mcCircuit_helper_collapse_deg2 {m : ℕ} (C : MCCircuit m 1) :
    ∃ (eqs : List ((Fin m → Bool) × ZMod 2)) (q : (Fin m → Bool) → ZMod 2),
      eqs.length ≤ mcCircuitHelperCount C ∧
      2 ^ eqs.length * (affSubspace eqs).card = 2 ^ m ∧
      HasBoolDegLe 2 q ∧
      ∀ x ∈ affSubspace eqs, boolSign (C.eval x 0) = z2SignR (q x) :=
  Proofs.mcCircuit_helper_collapse_deg2 C

/-- Degree-`≤ 2` non-correlation implies helper-AND gate lower bound `h ≥ h₀ + 1` even with unlimited free terminal AND gates. -/
theorem helperGateCount_nat_ge_of_deg2_corr {m h₀ : ℕ} (F : (Fin m → Bool) → Bool)
    (hcorr : ∀ q : (Fin m → Bool) → ZMod 2, HasBoolDegLe 2 q →
      ((2 ^ m : ℕ) : ℝ)⁻¹ * |∑ x : Fin m → Bool, boolSign (F x) * z2SignR (q x)| <
        ((2 ^ h₀ : ℕ) : ℝ)⁻¹)
    (C : MCCircuit m 1) (hC : C.computes fun x _ => F x) :
    h₀ + 1 ≤ mcCircuitHelperCount C :=
  Proofs.helperGateCount_nat_ge_of_deg2_corr F hcorr C hC

/-- Exact square characterization of `isValidSecpXMod`. -/
theorem isValidSecpXMod_eq_true_iff (m : ℕ) (x : Fin m → Bool) :
    isValidSecpXMod m x = true ↔
      IsSquare ((bitDecode x : ZMod secp256k1_p) ^ 3 + (7 : ZMod secp256k1_p)) :=
  Proofs.isValidSecpXMod_eq_true_iff m x

/-- Exact canonical-range and square characterization of `isValidSecpXStrict`. -/
theorem isValidSecpXStrict_eq_true_iff (x : Fin 256 → Bool) :
    isValidSecpXStrict x = true ↔
      bitDecode x < secp256k1_p ∧
      IsSquare ((bitDecode x : ZMod secp256k1_p) ^ 3 + (7 : ZMod secp256k1_p)) :=
  Proofs.isValidSecpXStrict_eq_true_iff x

/-- Exact square characterization of `isValidP521XMod`. -/
theorem isValidP521XMod_eq_true_iff (m : ℕ) (x : Fin m → Bool) :
    isValidP521XMod m x = true ↔
      IsSquare ((bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (bitDecode x : ZMod p521_p) +
        (p521_b : ZMod p521_p)) :=
  Proofs.isValidP521XMod_eq_true_iff m x

/-- Exact canonical-range and square characterization of `isValidP521XStrict`. -/
theorem isValidP521XStrict_eq_true_iff (x : Fin 521 → Bool) :
    isValidP521XStrict x = true ↔
      bitDecode x < p521_p ∧
      IsSquare ((bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (bitDecode x : ZMod p521_p) +
        (p521_b : ZMod p521_p)) :=
  Proofs.isValidP521XStrict_eq_true_iff x

/-- Bitcoin `secp256k1` (`m = 255`): every degree-`≤ 2` polynomial has correlation `< 1/61`. -/
theorem secp256k1_deg2_corr_1term_255
    (q : (Fin 255 → Bool) → ZMod 2) (hq : HasBoolDegLe 2 q) :
    ((2 ^ 255 : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin 255 → Bool, boolSign (isValidSecpXMod 255 x) * z2SignR (q x)| < (61 : ℝ)⁻¹ :=
  Proofs.secp256k1_deg2_corr_1term_255 q hq

/-- Bitcoin `secp256k1` (`m = 255`): every degree-`≤ 2` polynomial has correlation `< 1/68`. -/
theorem secp256k1_deg2_corr_2term_255
    (q : (Fin 255 → Bool) → ZMod 2) (hq : HasBoolDegLe 2 q) :
    ((2 ^ 255 : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin 255 → Bool, boolSign (isValidSecpXMod 255 x) * z2SignR (q x)| < (68 : ℝ)⁻¹ :=
  Proofs.secp256k1_deg2_corr_2term_255 q hq

/-- Literal full-width 256-bit Bitcoin `secp256k1` (`isValidSecpXStrict`): every degree-`≤ 2` polynomial has correlation `< 1/78`. -/
theorem secp256k1_deg2_corr_2term_256_strict
    (q : (Fin 256 → Bool) → ZMod 2) (hq : HasBoolDegLe 2 q) :
    ((2 ^ 256 : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin 256 → Bool, boolSign (isValidSecpXStrict x) * z2SignR (q x)| < (78 : ℝ)⁻¹ :=
  Proofs.secp256k1_deg2_corr_2term_256_strict q hq

/-- Literal `NIST P-521` (`m = 520`): every degree-`≤ 2` polynomial has correlation `< 1/13642`. -/
theorem p521_deg2_corr_1term_520
    (q : (Fin 520 → Bool) → ZMod 2) (hq : HasBoolDegLe 2 q) :
    ((2 ^ 520 : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin 520 → Bool, boolSign (isValidP521XMod 520 x) * z2SignR (q x)| < (13642 : ℝ)⁻¹ :=
  Proofs.p521_deg2_corr_1term_520 q hq

/-- Literal `NIST P-521` (`m = 520`): every degree-`≤ 2` polynomial has correlation `< 1/17329`. -/
theorem p521_deg2_corr_2term_520
    (q : (Fin 520 → Bool) → ZMod 2) (hq : HasBoolDegLe 2 q) :
    ((2 ^ 520 : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin 520 → Bool, boolSign (isValidP521XMod 520 x) * z2SignR (q x)| < (17329 : ℝ)⁻¹ :=
  Proofs.p521_deg2_corr_2term_520 q hq

/-- Literal full-width 521-bit `NIST P-521` (`isValidP521XStrict`): every degree-`≤ 2` polynomial has correlation `< 1/19928`. -/
theorem p521_deg2_corr_2term_521_strict
    (q : (Fin 521 → Bool) → ZMod 2) (hq : HasBoolDegLe 2 q) :
    ((2 ^ 521 : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin 521 → Bool, boolSign (isValidP521XStrict x) * z2SignR (q x)| < (19928 : ℝ)⁻¹ :=
  Proofs.p521_deg2_corr_2term_521_strict q hq

/-- Bitcoin `secp256k1` (`m = 255`): every degree-`≤ 3` polynomial has correlation `< 1/4`. -/
theorem secp256k1_deg3_corr_2term_255
    (q : (Fin 255 → Bool) → ZMod 2) (hq : HasBoolDegLe 3 q) :
    ((2 ^ 255 : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin 255 → Bool, boolSign (isValidSecpXMod 255 x) * z2SignR (q x)| < (4 : ℝ)⁻¹ :=
  Proofs.secp256k1_deg3_corr_2term_255 q hq

/-- Literal full-width 256-bit Bitcoin `secp256k1` (`isValidSecpXStrict`): every degree-`≤ 3` polynomial has correlation `< 1/4`. -/
theorem secp256k1_deg3_corr_2term_256_strict
    (q : (Fin 256 → Bool) → ZMod 2) (hq : HasBoolDegLe 3 q) :
    ((2 ^ 256 : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin 256 → Bool, boolSign (isValidSecpXStrict x) * z2SignR (q x)| < (4 : ℝ)⁻¹ :=
  Proofs.secp256k1_deg3_corr_2term_256_strict q hq

/-- Literal `NIST P-521` (`m = 520`): every degree-`≤ 3` polynomial has correlation `< 1/40`. -/
theorem p521_deg3_corr_1term_520
    (q : (Fin 520 → Bool) → ZMod 2) (hq : HasBoolDegLe 3 q) :
    ((2 ^ 520 : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin 520 → Bool, boolSign (isValidP521XMod 520 x) * z2SignR (q x)| < (40 : ℝ)⁻¹ :=
  Proofs.p521_deg3_corr_1term_520 q hq

/-- Literal `NIST P-521` (`m = 520`): every degree-`≤ 3` polynomial has correlation `< 1/44`. -/
theorem p521_deg3_corr_2term_520
    (q : (Fin 520 → Bool) → ZMod 2) (hq : HasBoolDegLe 3 q) :
    ((2 ^ 520 : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin 520 → Bool, boolSign (isValidP521XMod 520 x) * z2SignR (q x)| < (44 : ℝ)⁻¹ :=
  Proofs.p521_deg3_corr_2term_520 q hq

/-- Literal full-width 521-bit `NIST P-521` (`isValidP521XStrict`): every degree-`≤ 3` polynomial has correlation `< 1/47`. -/
theorem p521_deg3_corr_2term_521_strict
    (q : (Fin 521 → Bool) → ZMod 2) (hq : HasBoolDegLe 3 q) :
    ((2 ^ 521 : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin 521 → Bool, boolSign (isValidP521XStrict x) * z2SignR (q x)| < (47 : ℝ)⁻¹ :=
  Proofs.p521_deg3_corr_2term_521_strict q hq

/-- Literal Bitcoin `secp256k1` (`m = 255`): `THR_W ∘ Poly₂` requires `W ≥ 62`. -/
theorem secp256k1_255_thr_poly2_ge_62 {W : ℕ}
    (h : ComputedByIntThresholdOfPolyDeg 2 W fun x => boolSign (isValidSecpXMod 255 x)) :
    62 ≤ W :=
  Proofs.secp256k1_255_thr_poly2_ge_62 h

/-- Literal Bitcoin `secp256k1` (`m = 255`): `THR_W ∘ Poly₂` requires `W ≥ 69`. -/
theorem secp256k1_255_thr_poly2_ge_69 {W : ℕ}
    (h : ComputedByIntThresholdOfPolyDeg 2 W fun x => boolSign (isValidSecpXMod 255 x)) :
    69 ≤ W :=
  Proofs.secp256k1_255_thr_poly2_ge_69 h

/-- Literal Bitcoin `secp256k1` (`m = 255`): `MAJ_s ∘ Poly₂` requires `s ≥ 69`. -/
theorem secp256k1_255_maj_poly2_ge_69 {s : ℕ}
    (h : ComputedByMajOfPolyDeg 2 s fun x => boolSign (isValidSecpXMod 255 x)) :
    69 ≤ s :=
  Proofs.secp256k1_255_maj_poly2_ge_69 h

/-- Literal full-width 256-bit Bitcoin `secp256k1` (`isValidSecpXStrict`): `THR_W ∘ Poly₂` requires `W ≥ 79`. -/
theorem secp256k1_256_strict_thr_poly2_ge_79 {W : ℕ}
    (h : ComputedByIntThresholdOfPolyDeg 2 W fun x => boolSign (isValidSecpXStrict x)) :
    79 ≤ W :=
  Proofs.secp256k1_256_strict_thr_poly2_ge_79 h

/-- Literal full-width 256-bit Bitcoin `secp256k1` (`isValidSecpXStrict`): `MAJ_s ∘ Poly₂` requires `s ≥ 79`. -/
theorem secp256k1_256_strict_maj_poly2_ge_79 {s : ℕ}
    (h : ComputedByMajOfPolyDeg 2 s fun x => boolSign (isValidSecpXStrict x)) :
    79 ≤ s :=
  Proofs.secp256k1_256_strict_maj_poly2_ge_79 h

/-- Literal Bitcoin `secp256k1` (`m = 255`): `mcCircuitHelperCount ≥ 6` even with unlimited free terminal AND gates. -/
theorem secp256k1_255_helper_ands_ge_6 (C : MCCircuit 255 1)
    (hC : C.computes fun x _ => isValidSecpXMod 255 x) :
    6 ≤ mcCircuitHelperCount C :=
  Proofs.secp256k1_255_helper_ands_ge_6 C hC

/-- Literal Bitcoin `secp256k1` (`m = 255`): `mcCircuitHelperCount ≥ 7` even with unlimited free terminal AND gates. -/
theorem secp256k1_255_helper_ands_ge_7 (C : MCCircuit 255 1)
    (hC : C.computes fun x _ => isValidSecpXMod 255 x) :
    7 ≤ mcCircuitHelperCount C :=
  Proofs.secp256k1_255_helper_ands_ge_7 C hC

/-- Literal full-width 256-bit Bitcoin `secp256k1` (`isValidSecpXStrict`): `mcCircuitHelperCount ≥ 7` even with unlimited free terminal AND gates. -/
theorem secp256k1_256_strict_helper_ands_ge_7 (C : MCCircuit 256 1)
    (hC : C.computes fun x _ => isValidSecpXStrict x) :
    7 ≤ mcCircuitHelperCount C :=
  Proofs.secp256k1_256_strict_helper_ands_ge_7 C hC

/-- Literal Bitcoin `secp256k1` (`m = 255`): `THR_W ∘ Poly₃` (hence `MAJ ∘ Poly₃`) requires `≥ 5`. -/
theorem secp256k1_255_thr_poly3_ge_5 {W : ℕ}
    (h : ComputedByIntThresholdOfPolyDeg 3 W fun x => boolSign (isValidSecpXMod 255 x)) :
    5 ≤ W :=
  Proofs.secp256k1_255_thr_poly3_ge_5 h

/-- Literal full-width 256-bit Bitcoin `secp256k1` (`isValidSecpXStrict`): `THR_W ∘ Poly₃` (hence `MAJ ∘ Poly₃`) requires `≥ 5`. -/
theorem secp256k1_256_strict_thr_poly3_ge_5 {W : ℕ}
    (h : ComputedByIntThresholdOfPolyDeg 3 W fun x => boolSign (isValidSecpXStrict x)) :
    5 ≤ W :=
  Proofs.secp256k1_256_strict_thr_poly3_ge_5 h

/-- Literal `NIST P-521` (`m = 520`): `THR_W ∘ Poly₂` requires `W ≥ 13,643`. -/
theorem p521_520_thr_poly2_ge_13643 {W : ℕ}
    (h : ComputedByIntThresholdOfPolyDeg 2 W fun x => boolSign (isValidP521XMod 520 x)) :
    13643 ≤ W :=
  Proofs.p521_520_thr_poly2_ge_13643 h

/-- Literal `NIST P-521` (`m = 520`): `THR_W ∘ Poly₂` requires `W ≥ 17,330`. -/
theorem p521_520_thr_poly2_ge_17330 {W : ℕ}
    (h : ComputedByIntThresholdOfPolyDeg 2 W fun x => boolSign (isValidP521XMod 520 x)) :
    17330 ≤ W :=
  Proofs.p521_520_thr_poly2_ge_17330 h

/-- Literal `NIST P-521` (`m = 520`): `MAJ_s ∘ Poly₂` requires `s ≥ 17,330`. -/
theorem p521_520_maj_poly2_ge_17330 {s : ℕ}
    (h : ComputedByMajOfPolyDeg 2 s fun x => boolSign (isValidP521XMod 520 x)) :
    17330 ≤ s :=
  Proofs.p521_520_maj_poly2_ge_17330 h

/-- Literal full-width 521-bit `NIST P-521` (`isValidP521XStrict`): `THR_W ∘ Poly₂` requires `W ≥ 19,929`. -/
theorem p521_521_strict_thr_poly2_ge_19929 {W : ℕ}
    (h : ComputedByIntThresholdOfPolyDeg 2 W fun x => boolSign (isValidP521XStrict x)) :
    19929 ≤ W :=
  Proofs.p521_521_strict_thr_poly2_ge_19929 h

/-- Literal full-width 521-bit `NIST P-521` (`isValidP521XStrict`): `MAJ_s ∘ Poly₂` requires `s ≥ 19,929`. -/
theorem p521_521_strict_maj_poly2_ge_19929 {s : ℕ}
    (h : ComputedByMajOfPolyDeg 2 s fun x => boolSign (isValidP521XStrict x)) :
    19929 ≤ s :=
  Proofs.p521_521_strict_maj_poly2_ge_19929 h

/-- Literal `NIST P-521` (`m = 520`): `mcCircuitHelperCount ≥ 14` even with unlimited free terminal AND gates. -/
theorem p521_520_helper_ands_ge_14 (C : MCCircuit 520 1)
    (hC : C.computes fun x _ => isValidP521XMod 520 x) :
    14 ≤ mcCircuitHelperCount C :=
  Proofs.p521_520_helper_ands_ge_14 C hC

/-- Literal `NIST P-521` (`m = 520`): `mcCircuitHelperCount ≥ 15` even with unlimited free terminal AND gates. -/
theorem p521_520_helper_ands_ge_15 (C : MCCircuit 520 1)
    (hC : C.computes fun x _ => isValidP521XMod 520 x) :
    15 ≤ mcCircuitHelperCount C :=
  Proofs.p521_520_helper_ands_ge_15 C hC

/-- Literal full-width 521-bit `NIST P-521` (`isValidP521XStrict`): `mcCircuitHelperCount ≥ 15` even with unlimited free terminal AND gates. -/
theorem p521_521_strict_helper_ands_ge_15 (C : MCCircuit 521 1)
    (hC : C.computes fun x _ => isValidP521XStrict x) :
    15 ≤ mcCircuitHelperCount C :=
  Proofs.p521_521_strict_helper_ands_ge_15 C hC

/-- Literal `NIST P-521` (`m = 520`): `THR_W ∘ Poly₃` (hence `MAJ ∘ Poly₃`) requires `≥ 41`. -/
theorem p521_520_thr_poly3_ge_41 {W : ℕ}
    (h : ComputedByIntThresholdOfPolyDeg 3 W fun x => boolSign (isValidP521XMod 520 x)) :
    41 ≤ W :=
  Proofs.p521_520_thr_poly3_ge_41 h

/-- Literal `NIST P-521` (`m = 520`): `THR_W ∘ Poly₃` (hence `MAJ ∘ Poly₃`) requires `≥ 45`. -/
theorem p521_520_thr_poly3_ge_45 {W : ℕ}
    (h : ComputedByIntThresholdOfPolyDeg 3 W fun x => boolSign (isValidP521XMod 520 x)) :
    45 ≤ W :=
  Proofs.p521_520_thr_poly3_ge_45 h

/-- Literal full-width 521-bit `NIST P-521` (`isValidP521XStrict`): `THR_W ∘ Poly₃` (hence `MAJ ∘ Poly₃`) requires `≥ 48`. -/
theorem p521_521_strict_thr_poly3_ge_48 {W : ℕ}
    (h : ComputedByIntThresholdOfPolyDeg 3 W fun x => boolSign (isValidP521XStrict x)) :
    48 ≤ W :=
  Proofs.p521_521_strict_thr_poly3_ge_48 h

/-- Master capstone bundling `NIST P-521` and `secp256k1` `GloballyShiftSmooth` and zero-2-torsion theorems together with the strongest `THR_W ∘ Poly₂`, `THR_W ∘ Poly₃`, and `mcCircuitHelperCount` floors on both `m = 255/256` strict and `m = 520/521` strict. -/
theorem track34_master_capstone :
    GloballyShiftSmooth (p := p521_p) (-3 : ZMod p521_p) (p521_b : ZMod p521_p) ∧
    (∀ x : ZMod p521_p, x ^ 3 + (-3 : ZMod p521_p) * x + (p521_b : ZMod p521_p) ≠ 0) ∧
    GloballyShiftSmooth (p := secp256k1_p) (0 : ZMod secp256k1_p) (7 : ZMod secp256k1_p) ∧
    (∀ x : ZMod secp256k1_p, x ^ 3 + (7 : ZMod secp256k1_p) ≠ 0) ∧
    ((∀ W, ComputedByIntThresholdOfPolyDeg 2 W (fun x => boolSign (isValidSecpXMod 255 x)) → 69 ≤ W) ∧
     (∀ W, ComputedByIntThresholdOfPolyDeg 2 W (fun x => boolSign (isValidSecpXStrict x)) → 79 ≤ W) ∧
     (∀ C : MCCircuit 255 1, (C.computes fun x _ => isValidSecpXMod 255 x) → 7 ≤ mcCircuitHelperCount C) ∧
     (∀ C : MCCircuit 256 1, (C.computes fun x _ => isValidSecpXStrict x) → 7 ≤ mcCircuitHelperCount C) ∧
     (∀ W, ComputedByIntThresholdOfPolyDeg 3 W (fun x => boolSign (isValidSecpXMod 255 x)) → 5 ≤ W) ∧
     (∀ W, ComputedByIntThresholdOfPolyDeg 3 W (fun x => boolSign (isValidSecpXStrict x)) → 5 ≤ W)) ∧
    ((∀ W, ComputedByIntThresholdOfPolyDeg 2 W (fun x => boolSign (isValidP521XMod 520 x)) → 17330 ≤ W) ∧
     (∀ W, ComputedByIntThresholdOfPolyDeg 2 W (fun x => boolSign (isValidP521XStrict x)) → 19929 ≤ W) ∧
     (∀ C : MCCircuit 520 1, (C.computes fun x _ => isValidP521XMod 520 x) → 15 ≤ mcCircuitHelperCount C) ∧
     (∀ C : MCCircuit 521 1, (C.computes fun x _ => isValidP521XStrict x) → 15 ≤ mcCircuitHelperCount C) ∧
     (∀ W, ComputedByIntThresholdOfPolyDeg 3 W (fun x => boolSign (isValidP521XMod 520 x)) → 45 ≤ W) ∧
     (∀ W, ComputedByIntThresholdOfPolyDeg 3 W (fun x => boolSign (isValidP521XStrict x)) → 48 ≤ W)) :=
  Proofs.track34_master_capstone

end BlockSquaring
