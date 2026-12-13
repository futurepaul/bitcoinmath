module

public import Mathlib
public import RhoFloor.XOnlyAndLsbBridgeFloor
public import RhoFloor.SingleKeyExpMajTC0Floor
public import RhoFloor.MurogaThrThrFloor
public import RhoFloor.WeilCharSumEngine
public import RhoFloor.Secp384k1CurveFloor
public import RhoFloor.AC0Floor

/-!
# Wave 33-Lean (Module 2): General Short Weierstrass Bézout–Schatten-4 Generator-Averaged
# `lsb(k)` Floors, Partial-to-Total Forster `signRank` Transfer, NIST `P-521` (`secp521r1`),
# and Paul's `n = p` Transfer-Operator Loophole Test

Promotes Wave 30A Theorems 2A, 2B, 2C across **Bitcoin `secp256k1`**, **all five 384-bit
`secp384k1` candidates**, AND **NIST `P-521` (`secp521r1`, `y² = x³ - 3x + b`)**:

1. **Exact NIST `P-521` (`secp521r1`) Curve Specification (`namespace P521`)** & general
   short Weierstrass curve machinery `swCurve p a b` (`y² = x³ + a x + b`) unifying `a = 0`
   (`secp256k1`, `secp384k1`) and `a = -3` (`P-521`).
2. **Exact General Short Weierstrass Cubic Bézout Collision Bound
   (`weierstrass_x_shift_collision_le_four` / `_le_five`):**
   For ANY prime `p ≥ 5`, `4 a³ + 27 b² ≠ 0`, prime-order generator `G` (`addOrderOf G = n > 3`),
   nonzero shift `c ≠ 0` in `ZMod p`, and `1 ≤ Δ < n`: the number of `1 ≤ k < n` with
   `(k + Δ) % n ≠ 0` and `x((k + Δ) • G) = x(k • G) + c` is **≤ 4** (hence **≤ 5**), proved via
   an explicit monic degree-4 polynomial `swShiftQuartic`.
3. **General Short Weierstrass Shifted-Cubic Non-Squareness & Cofactor-1 Bijection:**
   Proves `weierstrass_shifted_cubic_prod_not_isSquare` for ALL `a, b` with `4 a³ + 27 b² ≠ 0`,
   feeding `WeilCharSumEngine.abs_sum_fin_quadraticChar_eval_le` for `P-521` (`a = -3`) as well as
   `j = 0` curves, and derives exact cofactor-1 validity characterization (`V ↔ quadraticChar = 1`).
4. **Exact `ZMod n` LSB Fourier `L¹` Bound (`≤ (2/π) (log n + 2)`) & Bézout–Schatten-4
   Generator-Averaging Engine (`generator_avg_lsb_opNorm_le`):**
   ZERO Stepanov–Weil needed for `MAJ_s ∘ RealLTF` and `THR_s ∘ THR`!
5. **Theorem 2B (`partial_to_total_forster_signRank_lb`) + Refutation Witness
   (`secp_totalPad1_opNorm_gt_2pow127`):**
   Kronecker-square Forster bound `√(|X| · |Y|) / (2 B_lsb + B_chi) ≤ signRank S_F` for EVERY
   total Boolean extension `F`, plus explicit refutation of the naive total-extension `≤ 2^{101}`
   operator-norm formulation on `Secp_TotalPad1`.
6. **Concrete Unconditional Milestones (`≥ 50%` of ALL generators `G' = α⁻¹ • G`, EVERY total
   extension `F`):**
   * **Bitcoin `secp256k1`:** `MAJ_s ∘ RealLTF` **`94000 < s`** (`2^16 < s`, ZERO Weil!),
     unrestricted `THR_s ∘ THR` **`13 ≤ s`**, total-extension **`2^12 ≤ signRank`** (`6018 < signRank`)!
   * **All five `secp384k1` candidates:** `MAJ_s ∘ RealLTF` **`2^31 < s`** (`> 2.8B`, ZERO Weil!),
     unrestricted `THR_s ∘ THR` **`21 ≤ s`**, total-extension **`2^22 ≤ signRank`** (`> 4M`)!
   * **NIST `P-521` (`secp521r1`):** `MAJ_s ∘ RealLTF` **`2^48 < s`** (`> 2.8 × 10^{14}`, ZERO Weil!),
     unrestricted `THR_s ∘ THR` **`29 ≤ s`**, total-extension **`2^34 ≤ signRank`**!
7. **Paul's `n = p` Loophole Test:**
   `+G`-vs-`+c` circulant transfer RMS contrast (`≤ √(8/n) ≤ √(20/n)` on prime-order curves vs.
   Smart `n = p` commuting `M_{G,c}^{(L)} = S_c` with exact `opNorm = 1`, collision count `p - 2`,
   `signRank ≤ 2`, `MAJ_3 ∘ RealLTF`, and exact spectral ratio `R_FKLMS ≤ π / 2`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option linter.concreteInstances false

namespace RhoFloor.BezoutSchatten4LsbFloor

open Finset Polynomial
open scoped BigOperators
open RhoFloor.FormulaHittingFloor
open RhoFloor.GoldreichLevin
open RhoFloor.KaneWilliamsTC0Floor
open RhoFloor.AC0Floor
open RhoFloor.AlgebraicBooleanBridgeFloor
open RhoFloor.StructuredScissorBridgeFloor
open RhoFloor.ForsterSignRankFloor
open RhoFloor.SingleKeyForsterTC0Floor
open RhoFloor.SingleKeyExpMajTC0Floor
open RhoFloor.MurogaThrThrFloor
open RhoFloor.WeilCharSumEngine
open RhoFloor.Secp384k1CurveFloor
open RhoFloor.XOnlyAndLsbBridgeFloor

/-! ## Section 1: General Short Weierstrass Curves & Exact NIST `P-521` (`secp521r1`) -/

section Section1ShortWeierstrassAndP521

/-- General short Weierstrass curve `y² = x³ + a x + b` over `ZMod p`. -/
def swCurve (p : ℕ) (a b : ZMod p) : WeierstrassCurve (ZMod p) where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := a
  a₆ := b

/-- Affine short Weierstrass curve `y² = x³ + a x + b` over `ZMod p`. -/
abbrev swAffCurve (p : ℕ) (a b : ZMod p) : WeierstrassCurve.Affine (ZMod p) :=
  (swCurve p a b).toAffine

@[simp] theorem swCurve_zero_eq_j0Curve (p : ℕ) (b : ZMod p) :
    swCurve p 0 b = j0Curve p b := rfl

@[simp] theorem swAffCurve_zero_eq_j0AffCurve (p : ℕ) (b : ZMod p) :
    swAffCurve p 0 b = j0AffCurve p b := rfl

/-- `x`-coordinate of `k • G` on a short Weierstrass curve (`0` for the point at infinity). -/
noncomputable def swPtX {p : ℕ} [Fact p.Prime] {a b : ZMod p} (G : (swAffCurve p a b).Point) (k : ℕ) : ZMod p :=
  match k • G with
  | 0 => 0
  | .some x _ _ => x

/-- `y`-coordinate of `k • G` on a short Weierstrass curve (`0` for the point at infinity). -/
noncomputable def swPtY {p : ℕ} [Fact p.Prime] {a b : ZMod p} (G : (swAffCurve p a b).Point) (k : ℕ) : ZMod p :=
  match k • G with
  | 0 => 0
  | .some _ y _ => y

private theorem swPtX_eq_of_zero {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    {G : (swAffCurve p a b).Point} {k : ℕ} (h : k • G = 0) : swPtX G k = 0 := by
  unfold swPtX; rw [h]

private theorem swPtX_eq_of_some {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    {G : (swAffCurve p a b).Point} {k : ℕ} {x y : ZMod p} {hns}
    (h : k • G = .some x y hns) : swPtX G k = x := by
  unfold swPtX; rw [h]

private theorem swPtY_eq_of_zero {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    {G : (swAffCurve p a b).Point} {k : ℕ} (h : k • G = 0) : swPtY G k = 0 := by
  unfold swPtY; rw [h]

private theorem swPtY_eq_of_some {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    {G : (swAffCurve p a b).Point} {k : ℕ} {x y : ZMod p} {hns}
    (h : k • G = .some x y hns) : swPtY G k = y := by
  unfold swPtY; rw [h]

@[simp] theorem swPtX_zero_eq_j0PtX {p : ℕ} [Fact p.Prime] {b : ZMod p}
    (G : (j0AffCurve p b).Point) (k : ℕ) :
    swPtX (a := 0) G k = j0PtX G k := by
  rcases h : (k • G : (j0AffCurve p b).Point) with _ | ⟨x, y, hns⟩
  · rw [swPtX_eq_of_zero h]; unfold j0PtX; rw [h]
  · rw [swPtX_eq_of_some h]; unfold j0PtX; rw [h]

@[simp] theorem swPtY_zero_eq_j0PtY {p : ℕ} [Fact p.Prime] {b : ZMod p}
    (G : (j0AffCurve p b).Point) (k : ℕ) :
    swPtY (a := 0) G k = j0PtY G k := by
  rcases h : (k • G : (j0AffCurve p b).Point) with _ | ⟨x, y, hns⟩
  · rw [swPtY_eq_of_zero h]; unfold j0PtY; rw [h]
  · rw [swPtY_eq_of_some h]; unfold j0PtY; rw [h]

/-- For prime `p ≥ 5` and `4 a³ + 27 b² ≠ 0`, `swCurve p a b` has nonzero discriminant `Δ`. -/
theorem sw_Δ_ne_zero {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) {a b : ZMod p}
    (hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    (swCurve p a b).Δ ≠ 0 := by
  have h16 : (-16 : ZMod p) ≠ 0 := by
    intro h0
    have h16_pos : (16 : ZMod p) = 0 := by
      have := congrArg Neg.neg h0; simpa using this
    have hdvd : p ∣ 16 := (ZMod.natCast_eq_zero_iff 16 p).mp (by simpa using h16_pos)
    have hp_prime : Nat.Prime p := Fact.out
    have h2 : p ∣ 2 := hp_prime.dvd_of_dvd_pow (n := 4) (by simpa [show (16 : ℕ) = 2 ^ 4 by decide] using hdvd)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) h2
    omega
  have hΔ : (swCurve p a b).Δ = (-16 : ZMod p) * (4 * a ^ 3 + 27 * b ^ 2) := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, swCurve]
    ring
  rw [hΔ]
  exact mul_ne_zero h16 hdisc

/-- Explicit affine equation for `swAffCurve p a b`: `y² = x³ + a x + b`. -/
theorem swAffCurve_equation_iff {p : ℕ} {a b x y : ZMod p} :
    (swAffCurve p a b).Equation x y ↔ y ^ 2 = x ^ 3 + a * x + b := by
  simp only [WeierstrassCurve.Affine.equation_iff, swAffCurve, swCurve,
    WeierstrassCurve.toAffine, zero_mul, add_zero]

/-- Every solution of `y² = x³ + a x + b` is nonsingular when `p ≥ 5` and `4 a³ + 27 b² ≠ 0`. -/
theorem swAffCurve_nonsingular_iff {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) {x y : ZMod p} :
    (swAffCurve p a b).Nonsingular x y ↔ y ^ 2 = x ^ 3 + a * x + b := by
  have hΔ : (swAffCurve p a b).Δ ≠ 0 := by
    exact sw_Δ_ne_zero hp5 hdisc
  rw [← (swAffCurve p a b).equation_iff_nonsingular_of_Δ_ne_zero hΔ, swAffCurve_equation_iff]

/-- Point coordinates and curve equation for `1 ≤ k < n` on a prime-order short Weierstrass curve. -/
theorem swPt_spec {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} {G : (swAffCurve p a b).Point}
    (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    ∃ hns : (swAffCurve p a b).Nonsingular (swPtX G k) (swPtY G k),
      k • G = .some (swPtX G k) (swPtY G k) hns ∧
      (swPtY G k) ^ 2 = (swPtX G k) ^ 3 + a * swPtX G k + b ∧
      swPtY G k ≠ 0 := by
  have hne0 : k • G ≠ 0 := by
    intro h0
    have hdvd : n ∣ k := hord ▸ addOrderOf_dvd_of_nsmul_eq_zero h0
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  cases hP : k • G with
  | zero => exact absurd hP hne0
  | some x y hns =>
    have hx : swPtX G k = x := by simp [swPtX, hP]
    have hy : swPtY G k = y := by simp [swPtY, hP]
    have heq : y ^ 2 = x ^ 3 + a * x + b := swAffCurve_equation_iff.mp hns.1
    have hy0 : y ≠ 0 := by
      intro hyz
      have hneg : -(k • G) = k • G := by
        rw [hP, WeierstrassCurve.Affine.Point.neg_some]
        congr 1
        simp only [WeierstrassCurve.Affine.negY, swAffCurve, swCurve,
          WeierstrassCurve.toAffine, hyz]
        ring
      have h2k : (2 * k) • G = 0 := by
        rw [two_mul, add_nsmul]
        calc k • G + k • G = k • G + -(k • G) := by rw [hneg]
          _ = 0 := add_neg_cancel _
      have hdvd : n ∣ 2 * k := hord ▸ addOrderOf_dvd_of_nsmul_eq_zero h2k
      have hndvd2 : ¬ n ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
      have hndvdk : n ∣ k := (hn_prime.dvd_mul.mp hdvd).resolve_left hndvd2
      exact absurd (Nat.le_of_dvd (by omega) hndvdk) (by omega)
    have _ := hp5
    exact ⟨hx ▸ hy ▸ hns, by simp [hx, hy], by rw [hx, hy]; exact heq, by rw [hy]; exact hy0⟩

/-- Negation on `swAffCurve`: `((n - k) • G) = (x, -y)`. -/
theorem swPt_neg {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} {G : (swAffCurve p a b).Point}
    (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    swPtX G (n - k) = swPtX G k ∧ swPtY G (n - k) = -swPtY G k := by
  obtain ⟨hns, hP, _, _⟩ := swPt_spec hp5 hn_prime hn3 hord hk1 hkn
  have hneg : (n - k) • G = -(k • G) := by
    have hsum : (n - k) • G + k • G = 0 := by
      rw [← add_nsmul, Nat.sub_add_cancel (le_of_lt hkn), ← hord, addOrderOf_nsmul_eq_zero]
    exact eq_neg_of_add_eq_zero_left hsum
  have hny : (swAffCurve p a b).negY (swPtX G k) (swPtY G k) = -swPtY G k := by
    simp only [WeierstrassCurve.Affine.negY, swAffCurve, swCurve, WeierstrassCurve.toAffine]; ring
  refine ⟨?_, ?_⟩
  · unfold swPtX; rw [hneg, hP, WeierstrassCurve.Affine.Point.neg_some]
  · unfold swPtY; rw [hneg, hP, WeierstrassCurve.Affine.Point.neg_some]; exact hny

/-- Scalar reduction modulo `n = addOrderOf G`. -/
theorem sw_nsmul_mod_eq {p n : ℕ} [Fact p.Prime] {a b : ZMod p} {G : (swAffCurve p a b).Point}
    (hord : addOrderOf G = n) (m : ℕ) :
    (m % n) • G = m • G := by
  have hdiv : m % n + n * (m / n) = m := Nat.mod_add_div m n
  conv_rhs => rw [← hdiv]
  rw [add_nsmul, mul_comm n (m / n), mul_nsmul', ← hord, addOrderOf_nsmul_eq_zero,
    smul_zero, add_zero]

/-- Two scalars `k₁, k₂ ∈ {1, ..., n-1}` have equal `x`-coordinates iff `k₁ = k₂` or `k₁ + k₂ = n`. -/
theorem swPtX_eq_iff {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} {G : (swAffCurve p a b).Point}
    (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    {k₁ k₂ : ℕ} (hk₁1 : 1 ≤ k₁) (hk₁n : k₁ < n) (hk₂1 : 1 ≤ k₂) (hk₂n : k₂ < n) :
    swPtX G k₁ = swPtX G k₂ ↔ k₁ = k₂ ∨ k₁ + k₂ = n := by
  constructor
  · intro hx
    obtain ⟨hns₁, hP₁, heq₁, _⟩ := swPt_spec hp5 hn_prime hn3 hord hk₁1 hk₁n
    obtain ⟨hns₂, hP₂, heq₂, _⟩ := swPt_spec hp5 hn_prime hn3 hord hk₂1 hk₂n
    have hysq : swPtY G k₁ ^ 2 = swPtY G k₂ ^ 2 := by rw [heq₁, heq₂, hx]
    have hfac : (swPtY G k₁ - swPtY G k₂) * (swPtY G k₁ + swPtY G k₂) = 0 := by
      linear_combination hysq
    rcases mul_eq_zero.mp hfac with hy_eq | hy_neg
    · have hy : swPtY G k₁ = swPtY G k₂ := sub_eq_zero.mp hy_eq
      have hpt : k₁ • G = k₂ • G := by rw [hP₁, hP₂]; congr 1
      have hdiff : (k₁ + (n - k₂)) • G = 0 := by
        rw [add_nsmul, hpt, ← add_nsmul, Nat.add_sub_of_le (le_of_lt hk₂n),
          ← hord, addOrderOf_nsmul_eq_zero]
      have hdvd : n ∣ k₁ + (n - k₂) := by
        have h := addOrderOf_dvd_of_nsmul_eq_zero hdiff; rwa [hord] at h
      rcases hdvd with ⟨q, hq⟩
      have hq1 : q = 1 := by
        by_contra hne
        rcases (show q = 0 ∨ 2 ≤ q by omega) with rfl | h2
        · omega
        · have : 2 * n ≤ n * q := by calc 2 * n = n * 2 := by ring
            _ ≤ n * q := Nat.mul_le_mul_left n h2
          omega
      subst hq1; left; omega
    · have hy : swPtY G k₁ = -swPtY G k₂ := eq_neg_of_add_eq_zero_left hy_neg
      obtain ⟨hx_neg, hy_neg'⟩ := swPt_neg hp5 hn_prime hn3 hord hk₂1 hk₂n
      obtain ⟨hns₃, hP₃, _, _⟩ := swPt_spec hp5 hn_prime hn3 hord (by omega : 1 ≤ n - k₂) (by omega)
      have hpt : k₁ • G = (n - k₂) • G := by
        rw [hP₁, hP₃]
        simp only [hx, hx_neg, hy, hy_neg']
      have hdiff : (k₁ + k₂) • G = 0 := by
        rw [add_nsmul, hpt, ← add_nsmul, Nat.sub_add_cancel (le_of_lt hk₂n),
          ← hord, addOrderOf_nsmul_eq_zero]
      have hdvd : n ∣ k₁ + k₂ := by
        have h := addOrderOf_dvd_of_nsmul_eq_zero hdiff; rwa [hord] at h
      rcases hdvd with ⟨q, hq⟩
      have hq1 : q = 1 := by
        by_contra hne
        rcases (show q = 0 ∨ 2 ≤ q by omega) with rfl | h2
        · omega
        · have : 2 * n ≤ n * q := by calc 2 * n = n * 2 := by ring
            _ ≤ n * q := Nat.mul_le_mul_left n h2
          omega
      subst hq1; right; omega
  · rintro (rfl | hsum)
    · rfl
    · have h2 : k₂ = n - k₁ := by omega
      rw [h2]
      exact (swPt_neg hp5 hn_prime hn3 hord hk₁1 hk₁n).1.symm

/-- On an odd prime-order short Weierstrass curve, `swPtX G` is injective on the even-`y` scalars
`{k ∈ Icc 1 (n - 1) | (swPtY G k).val % 2 = 0}` and its cardinality is `(n - 1) / 2`. -/
theorem sw_evenY_card_and_inj {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} {G : (swAffCurve p a b).Point}
    (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n) :
    let E := (Finset.Icc 1 (n - 1)).filter fun k => (swPtY G k).val % 2 = 0
    Set.InjOn (swPtX G) E ∧ E.card = (n - 1) / 2 := by
  intro E
  have hp_odd : p % 2 = 1 := by
    have hp_pr : Nat.Prime p := Fact.out
    rcases hp_pr.eq_two_or_odd with h2 | hodd
    · omega
    · exact hodd
  have hneg_parity : ∀ k ∈ Finset.Icc 1 (n - 1),
      (swPtY G (n - k)).val % 2 = 1 - (swPtY G k).val % 2 := fun k hk => by
    have hki := Finset.mem_Icc.mp hk
    obtain ⟨_, _, _, hy_ne⟩ := swPt_spec hp5 hn_prime hn3 hord hki.1 (by omega)
    have hny := (swPt_neg hp5 hn_prime hn3 hord hki.1 (by omega)).2
    rw [hny]
    have hy_pos : 0 < (swPtY G k).val := Nat.pos_of_ne_zero fun h0 =>
      hy_ne (by rw [← ZMod.natCast_zmod_val (swPtY G k), h0]; simp)
    have hy_lt : (swPtY G k).val < p := ZMod.val_lt _
    have hval_neg : (-swPtY G k).val = p - (swPtY G k).val := by
      have : NeZero p := ⟨by omega⟩
      rw [ZMod.neg_val']
      exact Nat.mod_eq_of_lt (by omega)
    rw [hval_neg]; omega
  constructor
  · intro k₁ hk₁ k₂ hk₂ hx
    simp only [Finset.mem_coe, E, Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂
    rcases (swPtX_eq_iff hp5 hn_prime hn3 hord hk₁.1.1 (by omega) hk₂.1.1 (by omega)).mp hx with
      rfl | hsum
    · rfl
    · have hk2_eq : k₂ = n - k₁ := by omega
      have hp1 := hneg_parity k₁ (Finset.mem_Icc.mpr hk₁.1)
      rw [← hk2_eq, hk₁.2, hk₂.2] at hp1
      omega
  · set O := (Finset.Icc 1 (n - 1)).filter fun k => (swPtY G k).val % 2 = 1
    have hbij : E.card = O.card := by
      refine Finset.card_bij (fun k _ => n - k) ?_ ?_ ?_
      · intro k hk
        simp only [E, O, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
        have hp1 := hneg_parity k (Finset.mem_Icc.mpr hk.1)
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · intro k₁ hk₁ k₂ hk₂ h
        simp only [E, Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂
        omega
      · intro k hk
        simp only [O, Finset.mem_filter, Finset.mem_Icc] at hk
        refine ⟨n - k, ?_, by omega⟩
        simp only [E, Finset.mem_filter, Finset.mem_Icc]
        have hp1 := hneg_parity (n - k) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have hnk : n - (n - k) = k := by omega
        rw [hnk, hk.2] at hp1
        exact ⟨⟨by omega, by omega⟩, by omega⟩
    have hunion : E ∪ O = Finset.Icc 1 (n - 1) := by
      ext k; simp only [E, O, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; rcases Nat.mod_two_eq_zero_or_one (swPtY G k).val with h0 | h1
        · exact Or.inl ⟨h, h0⟩
        · exact Or.inr ⟨h, h1⟩
    have hdisj : Disjoint E O := Finset.disjoint_left.mpr fun k h1 h2 => by
      simp only [E, O, Finset.mem_filter] at h1 h2; omega
    have hsum : E.card + O.card = n - 1 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Nat.card_Icc]; omega
    omega

/-! ### 1B. Exact NIST `P-521` (`secp521r1` — Bitcoin's Delving Bitcoin #3338 Upgrade Curve!) -/

namespace P521

/-- Exact NIST `P-521` Mersenne prime field modulus `p = 2^521 - 1`. -/
def p : ℕ := 0x01ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

/-- Exact NIST `P-521` short Weierstrass linear coefficient `a = p - 3 ≡ -3 (mod p)`. -/
def a : ℕ := p - 3

/-- Exact NIST `P-521` short Weierstrass constant coefficient `b` (SEC 2 / FIPS 186-4). -/
def b : ℕ :=
  0x0051953eb9618e1c9a1f929a21a0b68540eea2da725b99b315f3b8b489918ef109e156193951ec7e937b1652c0bd3bb1bf073573df883d2c34f1ef451fd46b503f00

/-- Exact NIST `P-521` prime subgroup order `n` (SEC 2 / FIPS 186-4). -/
def n : ℕ :=
  0x01fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409

/-- Exact NIST `P-521` standard generator `x`-coordinate `Gx`. -/
def Gx : ℕ :=
  0x00c6858e06b70404e9cd9e3ecb662395b4429c648139053fb521f828af606b4d3dbaa14b5e77efe75928fe1dc127a2ffa8de3348b3c1856a429bf97e7e31c2e5bd66

/-- Exact NIST `P-521` standard generator `y`-coordinate `Gy`. -/
def Gy : ℕ :=
  0x011839296a789a3bc0045c8a5fb42c7d1bd998f54449579b446817afbd17273e662c97ee72995ef42640c550b9013fad0761353c7086a272c24088be94769fd16650

/-- Exact NIST `P-521` short Weierstrass curve `y² = x³ - 3x + b (mod 2^521 - 1)`. -/
def curve : WeierstrassCurve (ZMod p) := swCurve p (a : ZMod p) (b : ZMod p)

/-- Affine NIST `P-521` curve. -/
abbrev affCurve : WeierstrassCurve.Affine (ZMod p) := swAffCurve p (a : ZMod p) (b : ZMod p)

theorem p_ge_five : 5 ≤ p := by decide
theorem n_gt_three : 3 < n := by decide
theorem p_eq_mersenne : p = 2 ^ 256 * 2 ^ 256 * 2 ^ 9 - 1 := by decide
theorem n_gt_2pow520 : 2 ^ 520 < n := by
  have h1 : 2 ^ 256 * 2 ^ 256 * 2 ^ 8 < n := by decide
  have heq : 2 ^ 256 * 2 ^ 256 * 2 ^ 8 = 2 ^ 520 := by rw [← pow_add, ← pow_add]
  rwa [heq] at h1
theorem n_lt_p : n < p := by decide
theorem p_lt_2pow521 : p < 2 ^ 521 := by
  have h1 : p < 2 ^ 256 * 2 ^ 256 * 2 ^ 9 := by decide
  have heq : 2 ^ 256 * 2 ^ 256 * 2 ^ 9 = 2 ^ 521 := by rw [← pow_add, ← pow_add]
  rwa [heq] at h1
theorem pow520_lt_p : 2 ^ 520 < p := by
  have h1 : 2 ^ 256 * 2 ^ 256 * 2 ^ 8 < p := by decide
  have heq : 2 ^ 256 * 2 ^ 256 * 2 ^ 8 = 2 ^ 520 := by rw [← pow_add, ← pow_add]
  rwa [heq] at h1

theorem a_eq_neg_three : (a : ZMod p) = -3 := by
  have h : (a + 3) % p = 0 := by decide
  have hz : ((a + 3 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (a + 3) p).mpr (Nat.dvd_of_mod_eq_zero h)
  push_cast at hz
  exact eq_neg_of_add_eq_zero_left hz

theorem disc_mod_ne_zero : (4 * a ^ 3 + 27 * b ^ 2) % p ≠ 0 := by decide

theorem disc_ne_zero : 4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2 ≠ 0 := by
  intro h0
  have hnat : ((4 * a ^ 3 + 27 * b ^ 2 : ℕ) : ZMod p) = 0 := by
    push_cast; exact h0
  have hdvd : p ∣ 4 * a ^ 3 + 27 * b ^ 2 := (ZMod.natCast_eq_zero_iff _ p).mp hnat
  exact disc_mod_ne_zero (Nat.mod_eq_zero_of_dvd hdvd)

theorem G_on_curve_mod : (Gy ^ 2) % p = (Gx ^ 3 + a * Gx + b) % p := by decide

theorem G_equation : ((Gy : ZMod p)) ^ 2 = (Gx : ZMod p) ^ 3 + (a : ZMod p) * (Gx : ZMod p) + (b : ZMod p) := by
  have h := zmod_natCast_eq_of_mod_eq G_on_curve_mod
  push_cast at h
  exact h

/-- The standard NIST `P-521` generator `G = (Gx, Gy)` on `P521.affCurve`. -/
def G [Fact p.Prime] : affCurve.Point :=
  .some (Gx : ZMod p) (Gy : ZMod p) ((swAffCurve_nonsingular_iff p_ge_five disc_ne_zero).mpr G_equation)

theorem G_ne_zero [Fact p.Prime] : G ≠ 0 := by
  intro h; cases h

end P521

end Section1ShortWeierstrassAndP521

/-! ## Section 2: Exact General Short Weierstrass Cubic Bézout Collision Bound (`≤ 4 ≤ 5`) -/

section Section2WeierstrassBezout

/-- Explicit monic degree-4 polynomial `H(t) = (3 x₀² + a - c t - t²)² - 4 y₀² (c + 3 x₀ + 2 t)`
encoding ALL solutions `P = (x₀ + t, y)` of `x(P + Q) = x(P) + c` on `y² = x³ + a x + b`
(both chord `t ≠ 0` AND doubling `t = 0` simultaneously!). -/
noncomputable def swShiftQuartic {p : ℕ} (a x₀ y₀ c : ZMod p) : Polynomial (ZMod p) :=
  (C (3 * x₀ ^ 2 + a) - C c * X - X ^ 2) ^ 2 - C (4 * y₀ ^ 2) * (C (c + 3 * x₀) + C 2 * X)

theorem swShiftQuartic_monic_deg4 {p : ℕ} [Fact p.Prime] (a x₀ y₀ c : ZMod p) :
    (swShiftQuartic a x₀ y₀ c).Monic ∧ (swShiftQuartic a x₀ y₀ c).natDegree = 4 := by
  have hinner_deg : (X ^ 2 + C c * X - C (3 * x₀ ^ 2 + a) : (ZMod p)[X]).natDegree = 2 ∧
      (X ^ 2 + C c * X - C (3 * x₀ ^ 2 + a) : (ZMod p)[X]).Monic := by
    have h1 : (X ^ 2 + C c * X : (ZMod p)[X]).Monic := by
      have hlt : (C c * X : (ZMod p)[X]).degree < (X ^ 2 : (ZMod p)[X]).degree := by
        calc (C c * X : (ZMod p)[X]).degree ≤ (C c : (ZMod p)[X]).degree + X.degree := degree_mul_le _ _
          _ ≤ 0 + 1 := add_le_add degree_C_le (by rw [degree_X])
          _ < 2 := by decide
          _ = (X ^ 2 : (ZMod p)[X]).degree := by rw [degree_X_pow]; rfl
      exact (monic_X_pow 2).add_of_left hlt
    have h1_deg : (X ^ 2 + C c * X : (ZMod p)[X]).natDegree = 2 := by
      have hlt : (C c * X : (ZMod p)[X]).natDegree < (X ^ 2 : (ZMod p)[X]).natDegree := by
        have hle : (C c * X : (ZMod p)[X]).natDegree ≤ 1 := by
          calc (C c * X : (ZMod p)[X]).natDegree ≤ (C c : (ZMod p)[X]).natDegree + X.natDegree :=
                natDegree_mul_le
            _ ≤ 0 + 1 := by rw [natDegree_C, natDegree_X]
            _ = 1 := by omega
        rw [natDegree_X_pow]; omega
      rw [natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
    have hlt2 : (C (3 * x₀ ^ 2 + a) : (ZMod p)[X]).degree < (X ^ 2 + C c * X : (ZMod p)[X]).degree := by
      calc (C (3 * x₀ ^ 2 + a) : (ZMod p)[X]).degree ≤ 0 := degree_C_le
        _ < 2 := by decide
        _ = (X ^ 2 + C c * X : (ZMod p)[X]).degree := by
            rw [Polynomial.degree_eq_natDegree h1.ne_zero, h1_deg]; rfl
    have hmon2 : (X ^ 2 + C c * X - C (3 * x₀ ^ 2 + a) : (ZMod p)[X]).Monic := by
      rw [sub_eq_add_neg]
      exact h1.add_of_left (by rw [degree_neg]; exact hlt2)
    have hdeg2 : (X ^ 2 + C c * X - C (3 * x₀ ^ 2 + a) : (ZMod p)[X]).natDegree = 2 := by
      have hlt2n : (C (3 * x₀ ^ 2 + a) : (ZMod p)[X]).natDegree <
          (X ^ 2 + C c * X : (ZMod p)[X]).natDegree := by
        rw [natDegree_C, h1_deg]; omega
      rw [sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_neg]; exact hlt2n),
        h1_deg]
    exact ⟨hdeg2, hmon2⟩
  have hsq_eq : (C (3 * x₀ ^ 2 + a) - C c * X - X ^ 2 : (ZMod p)[X]) ^ 2 =
      (X ^ 2 + C c * X - C (3 * x₀ ^ 2 + a)) ^ 2 := by ring
  have hsq_mon : ((C (3 * x₀ ^ 2 + a) - C c * X - X ^ 2 : (ZMod p)[X]) ^ 2).Monic := by
    rw [hsq_eq]; exact hinner_deg.2.pow 2
  have hsq_deg : ((C (3 * x₀ ^ 2 + a) - C c * X - X ^ 2 : (ZMod p)[X]) ^ 2).natDegree = 4 := by
    rw [hsq_eq, hinner_deg.2.natDegree_pow, hinner_deg.1]
  have hlin_deg : (C (4 * y₀ ^ 2) * (C (c + 3 * x₀) + C 2 * X) : (ZMod p)[X]).natDegree ≤ 1 := by
    calc (C (4 * y₀ ^ 2) * (C (c + 3 * x₀) + C 2 * X) : (ZMod p)[X]).natDegree
        ≤ (C (4 * y₀ ^ 2) : (ZMod p)[X]).natDegree + (C (c + 3 * x₀) + C 2 * X).natDegree :=
          natDegree_mul_le
      _ ≤ 0 + max (C (c + 3 * x₀) : (ZMod p)[X]).natDegree (C 2 * X : (ZMod p)[X]).natDegree := by
          rw [natDegree_C]; exact add_le_add le_rfl (natDegree_add_le _ _)
      _ ≤ 1 := by
          have hC : (C (c + 3 * x₀) : (ZMod p)[X]).natDegree = 0 := natDegree_C _
          have hCX : (C 2 * X : (ZMod p)[X]).natDegree ≤ 1 :=
            natDegree_mul_le.trans (by rw [natDegree_C, natDegree_X])
          omega
  have hlt_deg : (C (4 * y₀ ^ 2) * (C (c + 3 * x₀) + C 2 * X) : (ZMod p)[X]).degree <
      ((C (3 * x₀ ^ 2 + a) - C c * X - X ^ 2 : (ZMod p)[X]) ^ 2).degree := by
    calc (C (4 * y₀ ^ 2) * (C (c + 3 * x₀) + C 2 * X) : (ZMod p)[X]).degree
        ≤ (C (4 * y₀ ^ 2) * (C (c + 3 * x₀) + C 2 * X) : (ZMod p)[X]).natDegree := degree_le_natDegree
      _ ≤ (1 : WithBot ℕ) := by exact_mod_cast hlin_deg
      _ < (4 : WithBot ℕ) := by decide
      _ = ((C (3 * x₀ ^ 2 + a) - C c * X - X ^ 2 : (ZMod p)[X]) ^ 2).degree := by
          rw [Polynomial.degree_eq_natDegree hsq_mon.ne_zero, hsq_deg]; rfl
  unfold swShiftQuartic
  constructor
  · rw [sub_eq_add_neg]
    exact hsq_mon.add_of_left (by simpa [degree_neg] using hlt_deg)
  · rw [sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt
      (by rw [natDegree_neg, hsq_deg]; omega), hsq_deg]

/-- **Sharp General Short Weierstrass Bézout Shift-Collision Bound (`≤ 4`!):**
For ANY prime `p ≥ 5`, ANY nonsingular short Weierstrass curve `y² = x³ + a x + b`
(`4 a³ + 27 b² ≠ 0`, covering `secp256k1`, all five `secp384k1`, AND `P-521`!),
ANY prime-order generator `G` (`addOrderOf G = n > 3`), ANY `c ≠ 0` in `ZMod p`, and ANY `1 ≤ Δ < n`:
the number of scalars `k ∈ {1, ..., n - 1}` with `(k + Δ) % n ≠ 0` and
`x((k + Δ) • G) = x(k • G) + c` is **at most `4`**! -/
theorem weierstrass_x_shift_collision_le_four {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} {G : (swAffCurve p a b).Point}
    (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    {c : ZMod p} (_hc : c ≠ 0) {Δ : ℕ} (hΔ1 : 1 ≤ Δ) (hΔn : Δ < n) :
    ((Finset.Icc 1 (n - 1)).filter fun k =>
      (k + Δ) % n ≠ 0 ∧ swPtX G ((k + Δ) % n) = swPtX G k + c).card ≤ 4 := by
  classical
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hdvd; omega
  obtain ⟨hnsQ, hQ_eq, heqQ, hyQ_ne⟩ := swPt_spec hp5 hn_prime hn3 hord hΔ1 hΔn
  set x₀ : ZMod p := swPtX G Δ
  set y₀ : ZMod p := swPtY G Δ
  set H : (ZMod p)[X] := swShiftQuartic a x₀ y₀ c
  obtain ⟨hH_mon, hH_deg⟩ := swShiftQuartic_monic_deg4 a x₀ y₀ c
  have hH_ne : H ≠ 0 := hH_mon.ne_zero
  set S := (Finset.Icc 1 (n - 1)).filter fun k =>
    (k + Δ) % n ≠ 0 ∧ swPtX G ((k + Δ) % n) = swPtX G k + c
  -- Key algebraic bridge: for every `k ∈ S`, `(swPtX G k - x₀)` is a root of `H` AND `swPtY G k`
  -- is UNIQUELY determined by `swPtX G k` (so `k ↦ swPtX G k - x₀` is injective on `S`!).
  have hmem_and_y : ∀ k ∈ S,
      H.eval (swPtX G k - x₀) = 0 ∧
      (swPtX G k = x₀ → k = Δ) ∧
      (swPtX G k ≠ x₀ →
        2 * y₀ * swPtY G k = 2 * y₀ ^ 2 + (3 * x₀ ^ 2 + a) * (swPtX G k - x₀) -
          c * (swPtX G k - x₀) ^ 2 - (swPtX G k - x₀) ^ 3) := by
    intro k hk
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hk
    rcases hk with ⟨⟨hk1, hkn1⟩, hsum_ne, hx_add⟩
    have hkn : k < n := by omega
    obtain ⟨hnsP, hP_eq, heqP, hyP_ne⟩ := swPt_spec hp5 hn_prime hn3 hord hk1 hkn
    set x : ZMod p := swPtX G k
    set y : ZMod p := swPtY G k
    have hkd1 : 1 ≤ (k + Δ) % n := Nat.pos_of_ne_zero hsum_ne
    have hkdn : (k + Δ) % n < n := Nat.mod_lt _ (by omega)
    obtain ⟨hnsR, hR_eq, _, _⟩ := swPt_spec hp5 hn_prime hn3 hord hkd1 hkdn
    have hadd_pt : k • G + Δ • G = ((k + Δ) % n) • G := by
      rw [← add_nsmul, sw_nsmul_mod_eq hord]
    rw [hP_eq, hQ_eq, hR_eq] at hadd_pt
    by_cases hxeq : x = x₀
    · -- Doubling case: `x = x₀` with `P + Q ≠ 0` forces `y = y₀` (`P = Q`, `k = Δ`).
      have hy_not_neg : y ≠ (swAffCurve p a b).negY x₀ y₀ := by
        intro hyn
        have hzero : (WeierstrassCurve.Affine.Point.some x y hnsP) +
            (WeierstrassCurve.Affine.Point.some x₀ y₀ hnsQ) = 0 :=
          WeierstrassCurve.Affine.Point.add_of_Y_eq hxeq hyn
        rw [hadd_pt] at hzero
        cases hzero
      have hysq : y ^ 2 = y₀ ^ 2 := by rw [heqP, heqQ, hxeq]
      have hnegY : (swAffCurve p a b).negY x₀ y₀ = -y₀ := by
        simp only [WeierstrassCurve.Affine.negY, swAffCurve, swCurve,
          WeierstrassCurve.toAffine]; ring
      have hy_eq : y = y₀ := by
        have hfac : (y - y₀) * (y + y₀) = 0 := by linear_combination hysq
        rcases mul_eq_zero.mp hfac with h1 | h2
        · exact sub_eq_zero.mp h1
        · exact absurd (eq_neg_of_add_eq_zero_left h2) (hnegY ▸ hy_not_neg)
      have hkeq : k = Δ := by
        rcases (swPtX_eq_iff hp5 hn_prime hn3 hord hk1 hkn hΔ1 hΔn).mp hxeq with rfl | hsum
        · rfl
        · have hk_eq : k = n - Δ := by omega
          have hy_neg := (swPt_neg hp5 hn_prime hn3 hord hΔ1 hΔn).2
          have : y = -y₀ := by dsimp only [y, y₀]; rw [hk_eq]; exact hy_neg
          have : (2 : ZMod p) * y₀ = 0 := by linear_combination -hy_eq + this
          exact absurd ((mul_eq_zero.mp this).resolve_left h2_ne) hyQ_ne
      -- Compute `addX` for doubling `x = x₀, y = y₀`.
      have hslope_eq : (swAffCurve p a b).slope x x₀ y y₀ = (3 * x₀ ^ 2 + a) / (2 * y₀) := by
        rw [WeierstrassCurve.Affine.slope_of_Y_ne hxeq hy_not_neg]
        simp only [swAffCurve, swCurve, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY, hxeq, hy_eq]
        ring_nf
      have hneg_pair : ¬ (x = x₀ ∧ y = (swAffCurve p a b).negY x₀ y₀) := fun ⟨_, hy⟩ => hy_not_neg hy
      have hadd_formula := WeierstrassCurve.Affine.Point.add_some hneg_pair (h₁ := hnsP) (h₂ := hnsQ)
      rw [hadd_pt] at hadd_formula
      have hx_eq : swPtX G ((k + Δ) % n) = (swAffCurve p a b).addX x x₀ ((swAffCurve p a b).slope x x₀ y y₀) :=
        (WeierstrassCurve.Affine.Point.some.inj hadd_formula).1
      rw [hx_add, WeierstrassCurve.Affine.addX, hslope_eq, hxeq] at hx_eq
      simp only [swAffCurve, swCurve, WeierstrassCurve.toAffine,
        zero_mul, add_zero, sub_zero] at hx_eq
      have h2y_ne : 2 * y₀ ≠ 0 := mul_ne_zero h2_ne hyQ_ne
      have hmul : (x₀ + c) * (2 * y₀) ^ 2 = (3 * x₀ ^ 2 + a) ^ 2 - (x₀ + x₀) * (2 * y₀) ^ 2 := by
        have h1 := congrArg (· * (2 * y₀) ^ 2) hx_eq
        field_simp [h2y_ne] at h1
        linear_combination h1
      have hH0 : H.eval (x - x₀) = 0 := by
        rw [hxeq, sub_self]
        simp only [H, swShiftQuartic, eval_sub, eval_pow, eval_mul, eval_add, eval_C, eval_X]
        linear_combination -hmul
      exact ⟨hH0, fun _ => hkeq, fun hne => absurd hxeq hne⟩
    · -- Chord case: `x ≠ x₀`.
      have hneg_pair : ¬ (x = x₀ ∧ y = (swAffCurve p a b).negY x₀ y₀) := fun ⟨hx, _⟩ => hxeq hx
      have hadd_formula := WeierstrassCurve.Affine.Point.add_some hneg_pair (h₁ := hnsP) (h₂ := hnsQ)
      rw [hadd_pt] at hadd_formula
      have hx_eq : swPtX G ((k + Δ) % n) = (swAffCurve p a b).addX x x₀ ((swAffCurve p a b).slope x x₀ y y₀) :=
        (WeierstrassCurve.Affine.Point.some.inj hadd_formula).1
      have hslope_eq : (swAffCurve p a b).slope x x₀ y y₀ = (y - y₀) / (x - x₀) := by
        rw [WeierstrassCurve.Affine.slope_of_X_ne hxeq]
      rw [hx_add, WeierstrassCurve.Affine.addX, hslope_eq] at hx_eq
      simp only [swAffCurve, swCurve, WeierstrassCurve.toAffine,
        zero_mul, add_zero, sub_zero] at hx_eq
      set t : ZMod p := x - x₀
      have ht_ne : t ≠ 0 := sub_ne_zero.mpr hxeq
      have hchord : (y - y₀) ^ 2 = (2 * x + x₀ + c) * t ^ 2 := by
        have h1 := congrArg (· * t ^ 2) hx_eq
        field_simp [ht_ne] at h1
        linear_combination -h1
      have hdiff_curve : y ^ 2 - y₀ ^ 2 = t * (t ^ 2 + 3 * x₀ * t + 3 * x₀ ^ 2 + a) := by
        have hx_sub : x = x₀ + t := by ring
        rw [heqP, heqQ, hx_sub]; ring
      have h2y_eq : 2 * y₀ * y = 2 * y₀ ^ 2 + (3 * x₀ ^ 2 + a) * t - c * t ^ 2 - t ^ 3 := by
        have hx_sub : x = x₀ + t := by ring
        rw [hx_sub] at hchord
        have hlin : (y - y₀) ^ 2 = (y ^ 2 - y₀ ^ 2) + 2 * y₀ ^ 2 - 2 * y₀ * y := by ring
        linear_combination hdiff_curve - hchord + hlin
      have hsq_id : (2 * y₀ * y) ^ 2 - 4 * y₀ ^ 2 * (x ^ 3 + a * x + b) = 0 := by
        rw [← heqP]; ring
      have hH_mul : t ^ 2 * H.eval t = 0 := by
        have hx_sub : x = x₀ + t := by ring
        have hsq_id' : (2 * y₀ * y) ^ 2 - 4 * y₀ ^ 2 * ((x₀ + t) ^ 3 + a * (x₀ + t) + b) = 0 := by
          rw [← hx_sub]; exact hsq_id
        have hpoly : (2 * y₀ ^ 2 + (3 * x₀ ^ 2 + a) * t - c * t ^ 2 - t ^ 3) ^ 2 -
            4 * y₀ ^ 2 * ((x₀ + t) ^ 3 + a * (x₀ + t) + b) =
            t ^ 2 * ((3 * x₀ ^ 2 + a - c * t - t ^ 2) ^ 2 - 4 * y₀ ^ 2 * (c + 3 * x₀ + 2 * t)) +
            4 * y₀ ^ 2 * (y₀ ^ 2 - (x₀ ^ 3 + a * x₀ + b)) := by ring
        have hHev : H.eval t = (3 * x₀ ^ 2 + a - c * t - t ^ 2) ^ 2 -
            4 * y₀ ^ 2 * (c + 3 * x₀ + 2 * t) := by
          simp [H, swShiftQuartic]
        rw [hHev]
        linear_combination -hpoly - (2 * y₀ * y + (2 * y₀ ^ 2 + (3 * x₀ ^ 2 + a) * t - c * t ^ 2 - t ^ 3)) * h2y_eq
          + hsq_id' - 4 * y₀ ^ 2 * heqQ
      have hHt : H.eval t = 0 := (mul_eq_zero.mp hH_mul).resolve_left (pow_ne_zero 2 ht_ne)
      exact ⟨hHt, fun h => absurd h hxeq, fun _ => h2y_eq⟩
  -- Injectivity of `k ↦ swPtX G k - x₀` from `S` into `H.roots.toFinset`.
  have hcard_le : S.card ≤ H.roots.toFinset.card := by
    refine Finset.card_le_card_of_injOn (fun k => swPtX G k - x₀) ?_ ?_
    · intro k hk
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hH_ne]
      exact (hmem_and_y k hk).1
    · intro k₁ hk₁ k₂ hk₂ htx
      have hx_eq : swPtX G k₁ = swPtX G k₂ := sub_left_inj.mp htx
      have h1 := hmem_and_y k₁ hk₁
      have h2 := hmem_and_y k₂ hk₂
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂
      by_cases hx0 : swPtX G k₁ = x₀
      · rw [h1.2.1 hx0, h2.2.1 (hx_eq ▸ hx0)]
      · have hy_eq : swPtY G k₁ = swPtY G k₂ := by
          have he1 := h1.2.2 hx0
          have he2 := h2.2.2 (hx_eq ▸ hx0)
          rw [hx_eq] at he1
          have hsub : (2 * y₀) * (swPtY G k₁ - swPtY G k₂) = 0 := by linear_combination he1 - he2
          exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left (mul_ne_zero h2_ne hyQ_ne))
        rcases (swPtX_eq_iff hp5 hn_prime hn3 hord hk₁.1.1 (by omega) hk₂.1.1 (by omega)).mp hx_eq with
          rfl | hsum
        · rfl
        · have hk2_eq : k₂ = n - k₁ := by omega
          have hy_neg := (swPt_neg hp5 hn_prime hn3 hord hk₁.1.1 (by omega)).2
          rw [hk2_eq, hy_neg] at hy_eq
          obtain ⟨_, _, _, hy1_ne⟩ := swPt_spec hp5 hn_prime hn3 hord hk₁.1.1 (by omega)
          have : (2 : ZMod p) * swPtY G k₁ = 0 := by linear_combination hy_eq
          exact absurd ((mul_eq_zero.mp this).resolve_left h2_ne) hy1_ne
  calc S.card ≤ H.roots.toFinset.card := hcard_le
    _ ≤ H.roots.card := Multiset.toFinset_card_le _
    _ ≤ H.natDegree := Polynomial.card_roots' H
    _ = 4 := hH_deg

/-- General short Weierstrass Bézout shift-collision bound (`≤ 5`, immediate from `≤ 4`). -/
theorem weierstrass_x_shift_collision_le_five {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} {G : (swAffCurve p a b).Point}
    (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    {c : ZMod p} (hc : c ≠ 0) {Δ : ℕ} (hΔ1 : 1 ≤ Δ) (hΔn : Δ < n) :
    ((Finset.Icc 1 (n - 1)).filter fun k =>
      (k + Δ) % n ≠ 0 ∧ swPtX G ((k + Δ) % n) = swPtX G k + c).card ≤ 5 :=
  (weierstrass_x_shift_collision_le_four hp5 hn_prime hn3 hord hc hΔ1 hΔn).trans (by decide)

/-- `j = 0` specialization of the sharp Bézout shift-collision bound (`≤ 4`). -/
theorem j0_x_shift_collision_le_four {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {b : ZMod p} {G : (j0AffCurve p b).Point}
    (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    {c : ZMod p} (hc : c ≠ 0) {Δ : ℕ} (hΔ1 : 1 ≤ Δ) (hΔn : Δ < n) :
    ((Finset.Icc 1 (n - 1)).filter fun k =>
      (k + Δ) % n ≠ 0 ∧ j0PtX G ((k + Δ) % n) = j0PtX G k + c).card ≤ 4 := by
  have h := weierstrass_x_shift_collision_le_four (a := 0) hp5 hn_prime hn3 hord hc hΔ1 hΔn
  have heq : ((Finset.Icc 1 (n - 1)).filter fun k =>
      (k + Δ) % n ≠ 0 ∧ j0PtX G ((k + Δ) % n) = j0PtX G k + c) =
      ((Finset.Icc 1 (n - 1)).filter fun k =>
      (k + Δ) % n ≠ 0 ∧ swPtX (a := 0) G ((k + Δ) % n) = swPtX (a := 0) G k + c) := by
    ext k; simp only [Finset.mem_filter, swPtX_zero_eq_j0PtX]
  rw [heq]; exact h

/-- `j = 0` specialization (`≤ 5`). -/
theorem j0_x_shift_collision_le_five {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {b : ZMod p} {G : (j0AffCurve p b).Point}
    (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    {c : ZMod p} (hc : c ≠ 0) {Δ : ℕ} (hΔ1 : 1 ≤ Δ) (hΔn : Δ < n) :
    ((Finset.Icc 1 (n - 1)).filter fun k =>
      (k + Δ) % n ≠ 0 ∧ j0PtX G ((k + Δ) % n) = j0PtX G k + c).card ≤ 5 :=
  (j0_x_shift_collision_le_four hp5 hn_prime hn3 hord hc hΔ1 hΔn).trans (by decide)

end Section2WeierstrassBezout

/-! ## Section 3: General Short Weierstrass Shifted-Cubic Non-Squareness & Cofactor-1 Bijection -/

section Section3WeierstrassWeilAndCofactorOne

/-- Shifted short Weierstrass cubic `g_c(X) = (X + c)³ + a (X + c) + b`. -/
noncomputable def swShiftedCubic {p : ℕ} (a b c : ZMod p) : (ZMod p)[X] :=
  (X + C c) ^ 3 + C a * (X + C c) + C b

/-- For ANY prime `p ≥ 5` and `4 a³ + 27 b² ≠ 0`, every shifted cubic `swShiftedCubic a b c` is
monic of degree `3`, `Squarefree`, and not a square (unifies `a = 0` and `P-521` `a = -3`!). -/
theorem weierstrass_cubic_props {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (c : ZMod p) :
    (swShiftedCubic a b c).Monic ∧ (swShiftedCubic a b c).natDegree = 3 ∧
      Squarefree (swShiftedCubic a b c) ∧ ¬ IsSquare (swShiftedCubic a b c) := by
  set T : (ZMod p)[X] := X + C c
  set g : (ZMod p)[X] := T ^ 3 + C a * T + C b
  have hT_mon : T.Monic := monic_X_add_C c
  have hT_deg : T.natDegree = 1 := natDegree_X_add_C c
  have hT3_mon : (T ^ 3).Monic := hT_mon.pow 3
  have hT3_deg : (T ^ 3).natDegree = 3 := by rw [hT_mon.natDegree_pow, hT_deg]
  have htail_deg : (C a * T + C b : (ZMod p)[X]).natDegree ≤ 1 := by
    have h1 : (C a * T : (ZMod p)[X]).natDegree ≤ 1 :=
      natDegree_mul_le.trans (by rw [natDegree_C, hT_deg])
    exact (natDegree_add_le _ _).trans (by rw [natDegree_C]; omega)
  have htail_lt : (C a * T + C b : (ZMod p)[X]).degree < (T ^ 3).degree := by
    calc (C a * T + C b : (ZMod p)[X]).degree ≤ (C a * T + C b : (ZMod p)[X]).natDegree :=
          degree_le_natDegree
      _ ≤ (1 : WithBot ℕ) := by exact_mod_cast htail_deg
      _ < (3 : WithBot ℕ) := by decide
      _ = (T ^ 3).degree := by rw [Polynomial.degree_eq_natDegree hT3_mon.ne_zero, hT3_deg]; rfl
  have hg_mon : g.Monic := by
    have : g = T ^ 3 + (C a * T + C b) := by ring
    rw [this]; exact hT3_mon.add_of_left htail_lt
  have hg_deg : g.natDegree = 3 := by
    have : g = T ^ 3 + (C a * T + C b) := by ring
    rw [this, natDegree_add_eq_left_of_natDegree_lt (by rw [hT3_deg]; omega), hT3_deg]
  have hderiv : Polynomial.derivative g = C 3 * T ^ 2 + C a := by
    dsimp only [g, T]
    simp only [derivative_add, derivative_pow, derivative_mul, derivative_C, derivative_X,
      zero_mul, zero_add, add_zero, mul_one]
    push_cast; ring
  -- Exact discriminant Bézout identity: `(-18 a T + 27 b) g + (6 a T² - 9 b T + 4 a²) g' = 4 a³ + 27 b²`.
  have hbez : (-C (18 * a) * T + C (27 * b)) * g +
      (C (6 * a) * T ^ 2 - C (9 * b) * T + C (4 * a ^ 2)) * Polynomial.derivative g =
      C (4 * a ^ 3 + 27 * b ^ 2) := by
    rw [hderiv]; dsimp only [g]
    have hc18 : C (18 * a) = C 18 * C a := map_mul C 18 a
    have hc27 : C (27 * b) = C 27 * C b := map_mul C 27 b
    have hc6 : C (6 * a) = C 6 * C a := map_mul C 6 a
    have hc9 : C (9 * b) = C 9 * C b := map_mul C 9 b
    have hc4 : C (4 * a ^ 2) = C 4 * C a ^ 2 := by rw [map_mul, map_pow]
    have hcD : C (4 * a ^ 3 + 27 * b ^ 2) = C 4 * C a ^ 3 + C 27 * C b ^ 2 := by
      rw [map_add, map_mul, map_mul, map_pow, map_pow]
    rw [hc18, hc27, hc6, hc9, hc4, hcD]
    have h18 : C (18 : ZMod p) = 18 := map_ofNat C 18
    have h27 : C (27 : ZMod p) = 27 := map_ofNat C 27
    have h6 : C (6 : ZMod p) = 6 := map_ofNat C 6
    have h9 : C (9 : ZMod p) = 9 := map_ofNat C 9
    have h4 : C (4 : ZMod p) = 4 := map_ofNat C 4
    have h3 : C (3 : ZMod p) = 3 := map_ofNat C 3
    rw [h18, h27, h6, h9, h4, h3]; ring
  have hcop : IsCoprime g (Polynomial.derivative g) := by
    set invD : ZMod p := (4 * a ^ 3 + 27 * b ^ 2)⁻¹
    refine ⟨C invD * (-C (18 * a) * T + C (27 * b)),
      C invD * (C (6 * a) * T ^ 2 - C (9 * b) * T + C (4 * a ^ 2)), ?_⟩
    calc C invD * (-C (18 * a) * T + C (27 * b)) * g +
          C invD * (C (6 * a) * T ^ 2 - C (9 * b) * T + C (4 * a ^ 2)) * Polynomial.derivative g
        = C invD * ((-C (18 * a) * T + C (27 * b)) * g +
            (C (6 * a) * T ^ 2 - C (9 * b) * T + C (4 * a ^ 2)) * Polynomial.derivative g) := by ring
      _ = C invD * C (4 * a ^ 3 + 27 * b ^ 2) := by rw [hbez]
      _ = C (invD * (4 * a ^ 3 + 27 * b ^ 2)) := (map_mul C _ _).symm
      _ = 1 := by rw [inv_mul_cancel₀ hdisc, map_one]
  have hsqf : Squarefree g := Polynomial.Separable.squarefree hcop
  have hnsq : ¬ IsSquare g := by
    rintro ⟨r, hr⟩
    have hr_ne : r ≠ 0 := by intro h0; rw [h0, mul_zero] at hr; exact hg_mon.ne_zero hr
    have hdeg := congrArg Polynomial.natDegree hr
    rw [hg_deg, Polynomial.natDegree_mul hr_ne hr_ne] at hdeg
    omega
  have _ := hp5
  exact ⟨hg_mon, hg_deg, hsqf, hnsq⟩

/-- **General Short Weierstrass Shifted-Cubic Pair Non-Squareness (Covers `P-521` `a = -3`!):**
For ANY prime `p ≥ 5`, `4 a³ + 27 b² ≠ 0`, and `c₁ ≠ c₂` in `ZMod p`, the product
`swShiftedCubic a b c₁ * swShiftedCubic a b c₂` is monic of degree `6` and NOT a square! -/
theorem weierstrass_shifted_cubic_prod_not_isSquare {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b c₁ c₂ : ZMod p} (hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (hc : c₁ ≠ c₂) :
    let g₁ := swShiftedCubic a b c₁
    let g₂ := swShiftedCubic a b c₂
    (g₁ * g₂).Monic ∧ (g₁ * g₂).natDegree = 6 ∧ ¬ IsSquare (g₁ * g₂) := by
  intro g₁ g₂
  obtain ⟨hm₁, hd₁, hsqf₁, _⟩ := weierstrass_cubic_props hp5 hdisc c₁
  obtain ⟨hm₂, hd₂, _, _⟩ := weierstrass_cubic_props hp5 hdisc c₂
  refine ⟨hm₁.mul hm₂, by rw [Polynomial.natDegree_mul hm₁.ne_zero hm₂.ne_zero, hd₁, hd₂], ?_⟩
  rintro ⟨r, hr⟩
  have h3_ne : (3 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hdvd; omega
  have hne : g₁ ≠ g₂ := by
    intro heq
    have hcoeff2 := congrArg (fun f : (ZMod p)[X] => f.coeff 2) heq
    have hc2 : ∀ c : ZMod p, (swShiftedCubic a b c).coeff 2 = 3 * c := fun c => by
      have hexp : swShiftedCubic a b c =
          X ^ 3 + C (3 * c) * X ^ 2 + C (3 * c ^ 2 + a) * X + C (c ^ 3 + a * c + b) := by
        unfold swShiftedCubic
        simp only [map_mul, map_pow, map_add, map_ofNat]; ring
      rw [hexp, coeff_add, coeff_add, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
      simp
    rw [hc2 c₁, hc2 c₂] at hcoeff2
    exact hc (mul_left_cancel₀ h3_ne hcoeff2)
  have hr_ne : r ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hr; exact (hm₁.mul hm₂).ne_zero hr
  have hg₁_dvd_g₂ : g₁ ∣ g₂ := by
    have hfac_dvd : ∀ q ∈ UniqueFactorizationMonoid.normalizedFactors g₁, q ∣ g₂ := fun q hq => by
      have hqi := UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq
      have hqd1 : q ∣ g₁ := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hq
      have hnq2 : ¬ q ^ 2 ∣ g₁ := fun h2 => hqi.not_isUnit (hsqf₁ q (by simpa [sq] using h2))
      have hfin1 := FiniteMultiplicity.of_not_isUnit hqi.not_isUnit hm₁.ne_zero
      have hfin2 := FiniteMultiplicity.of_not_isUnit hqi.not_isUnit hm₂.ne_zero
      have hfinr := FiniteMultiplicity.of_not_isUnit hqi.not_isUnit hr_ne
      have hm1 : multiplicity q g₁ = 1 := le_antisymm (by
        by_contra hge
        exact hnq2 (dvd_trans (pow_dvd_pow q (by omega : 2 ≤ _)) (pow_multiplicity_dvd q g₁)))
        (hfin1.le_multiplicity_of_pow_dvd (by simpa using hqd1))
      have hmeq := congrArg (emultiplicity q) hr
      rw [emultiplicity_mul hqi.prime, emultiplicity_mul hqi.prime,
        hfin1.emultiplicity_eq_multiplicity, hfin2.emultiplicity_eq_multiplicity,
        hfinr.emultiplicity_eq_multiplicity, hm1] at hmeq
      have hmeq_nat : 1 + multiplicity q g₂ = multiplicity q r + multiplicity q r := by
        exact_mod_cast hmeq
      have hm2_pos : 1 ≤ multiplicity q g₂ := by omega
      exact dvd_trans (by simpa [pow_one] using pow_dvd_pow q hm2_pos) (pow_multiplicity_dvd q g₂)
    have hnodup : (UniqueFactorizationMonoid.normalizedFactors g₁).Nodup :=
      (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hm₁.ne_zero).mp hsqf₁
    have hprod_assoc := UniqueFactorizationMonoid.prod_normalizedFactors hm₁.ne_zero
    have hprod_dvd : (UniqueFactorizationMonoid.normalizedFactors g₁).prod ∣ g₂ := by
      rw [show (UniqueFactorizationMonoid.normalizedFactors g₁).prod =
          ∏ q ∈ (UniqueFactorizationMonoid.normalizedFactors g₁).toFinset, q by
        rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup,
          Multiset.map_id']]
      refine Finset.prod_dvd_of_coprime ?_ fun q hq => hfac_dvd q (Multiset.mem_toFinset.mp hq)
      intro q₁ hq₁ q₂ hq₂ hne'
      have hq₁_i := UniqueFactorizationMonoid.irreducible_of_normalized_factor q₁ (Multiset.mem_toFinset.mp hq₁)
      have hq₂_i := UniqueFactorizationMonoid.irreducible_of_normalized_factor q₂ (Multiset.mem_toFinset.mp hq₂)
      have hq₁_m := ((Polynomial.mem_normalizedFactors_iff hm₁.ne_zero).mp (Multiset.mem_toFinset.mp hq₁)).2.1
      have hq₂_m := ((Polynomial.mem_normalizedFactors_iff hm₁.ne_zero).mp (Multiset.mem_toFinset.mp hq₂)).2.1
      exact hq₁_i.coprime_iff_not_dvd.mpr fun hd =>
        hne' (eq_of_monic_of_associated hq₁_m hq₂_m (hq₁_i.associated_of_dvd hq₂_i hd))
    exact hprod_assoc.dvd_iff_dvd_left.mp hprod_dvd
  rcases hg₁_dvd_g₂ with ⟨u, hu⟩
  have hu_ne : u ≠ 0 := fun h0 => by rw [h0, mul_zero] at hu; exact hm₂.ne_zero hu
  have hu_deg : u.natDegree = 0 := by
    have := congrArg Polynomial.natDegree hu
    rw [hd₂, Polynomial.natDegree_mul hm₁.ne_zero hu_ne, hd₁] at this; omega
  have hu_eq_C : u = C (u.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hu_deg
  have hu_lc : u.leadingCoeff = 1 := by
    have := congrArg Polynomial.leadingCoeff hu
    rw [hm₂.leadingCoeff, Polynomial.leadingCoeff_mul, hm₁.leadingCoeff, one_mul] at this
    exact this.symm
  have hu1 : u = 1 := by
    rw [hu_eq_C]
    have hlc : (C (u.coeff 0) : (ZMod p)[X]).leadingCoeff = u.coeff 0 := Polynomial.leadingCoeff_C _
    rw [← hu_eq_C, hu_lc] at hlc
    rw [← hlc, map_one]
  exact hne (by rw [hu, hu1, mul_one])

/-- Single-cubic Weil–Stepanov bound on `Fin H` for ANY short Weierstrass curve
(`y² = x³ + a x + b`, `4 a³ + 27 b² ≠ 0`). -/
theorem weierstrass_cubic_fin_quadChar_le {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b c : ZMod p} (hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) {H : ℕ} (hH : H ≤ p) :
    |∑ u : Fin H, (quadraticChar (ZMod p) (((u.val : ZMod p) + c) ^ 3 +
      a * ((u.val : ZMod p) + c) + b) : ℝ)| ≤
      (2 + 3 * Real.log p) * Real.sqrt p := by
  obtain ⟨hmon, hdeg, _, hnsq⟩ := weierstrass_cubic_props hp5 hdisc c
  have hb := abs_sum_fin_quadraticChar_eval_le (by omega) hmon hnsq hH
  rw [hdeg] at hb
  have heq : ∀ u : Fin H, (swShiftedCubic a b c).eval (u.val : ZMod p) =
      ((u.val : ZMod p) + c) ^ 3 + a * ((u.val : ZMod p) + c) + b := fun u => by
    simp [swShiftedCubic]
  simp_rw [heq] at hb
  push_cast at hb
  linarith

/-- Pair-cubic Weil–Stepanov bound on `Fin H` for ANY short Weierstrass curve (`c₁ ≠ c₂`). -/
theorem weierstrass_pair_fin_quadChar_le {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b c₁ c₂ : ZMod p} (hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (hc : c₁ ≠ c₂)
    {H : ℕ} (hH : H ≤ p) :
    |∑ u : Fin H,
      (quadraticChar (ZMod p) (((u.val : ZMod p) + c₁) ^ 3 + a * ((u.val : ZMod p) + c₁) + b) : ℝ) *
      (quadraticChar (ZMod p) (((u.val : ZMod p) + c₂) ^ 3 + a * ((u.val : ZMod p) + c₂) + b) : ℝ)| ≤
      (5 + 6 * Real.log p) * Real.sqrt p := by
  obtain ⟨hmon, hdeg, hnsq⟩ := weierstrass_shifted_cubic_prod_not_isSquare hp5 hdisc hc
  have hb := abs_sum_fin_quadraticChar_eval_le (by omega) hmon hnsq hH
  rw [hdeg] at hb
  have heq : ∀ u : Fin H,
      (quadraticChar (ZMod p) (((swShiftedCubic a b c₁) * (swShiftedCubic a b c₂)).eval (u.val : ZMod p)) : ℝ) =
      (quadraticChar (ZMod p) (((u.val : ZMod p) + c₁) ^ 3 + a * ((u.val : ZMod p) + c₁) + b) : ℝ) *
      (quadraticChar (ZMod p) (((u.val : ZMod p) + c₂) ^ 3 + a * ((u.val : ZMod p) + c₂) + b) : ℝ) := fun u => by
    rw [eval_mul, map_mul]
    simp [swShiftedCubic]
  simp_rw [heq] at hb
  push_cast at hb
  linarith

/-- Number of solutions `y : ZMod p` to `y² = d` equals `1 + quadraticChar (ZMod p) d`. -/
private theorem card_sq_eq_eq_one_add_quadChar {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (d : ZMod p) :
    ((Finset.univ.filter fun y : ZMod p => y ^ 2 = d).card : ℝ) =
      1 + (quadraticChar (ZMod p) d : ℝ) := by
  have hp_odd : Odd p := by
    have hp_pr : Nat.Prime p := Fact.out
    rcases hp_pr.eq_two_or_odd with rfl | hodd
    · omega
    · exact Nat.odd_iff.mpr hodd
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hdvd; omega
  by_cases hd0 : d = 0
  · subst hd0
    have hfilt : (Finset.univ.filter fun y : ZMod p => y ^ 2 = 0) = {0} := by
      ext y; simp
    rw [hfilt, Finset.card_singleton, quadraticChar_zero]; norm_num
  · by_cases hsq : IsSquare d
    · rcases hsq with ⟨r, hr⟩
      have hr_ne : r ≠ 0 := fun h0 => hd0 (by rw [hr, h0, mul_zero])
      have hne_neg : r ≠ -r := fun h => by
        have : (2 : ZMod p) * r = 0 := by linear_combination h
        exact hr_ne ((mul_eq_zero.mp this).resolve_left h2_ne)
      have hfilt : (Finset.univ.filter fun y : ZMod p => y ^ 2 = d) = {r, -r} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        rw [hr, ← sq]
        constructor
        · intro h
          have hfac : (y - r) * (y + r) = 0 := by linear_combination h
          rcases mul_eq_zero.mp hfac with h1 | h2
          · exact Or.inl (sub_eq_zero.mp h1)
          · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
        · rintro (rfl | rfl) <;> ring
      rw [hfilt, Finset.card_pair hne_neg]
      have hchi : quadraticChar (ZMod p) d = 1 :=
        (quadraticChar_one_iff_isSquare hd0).mpr ⟨r, hr⟩
      rw [hchi]; norm_num
    · have hfilt : (Finset.univ.filter fun y : ZMod p => y ^ 2 = d) = ∅ := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        intro h; exact hsq ⟨y, by rw [← sq, h]⟩
      rw [hfilt, Finset.card_empty]
      have hchi : quadraticChar (ZMod p) d = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hsq
      rw [hchi]; norm_num

/-- **General Short Weierstrass Cofactor-1 & Validity-Legendre Bijection (via `WeilCharSumEngine`):**
For ANY nonsingular short Weierstrass curve `y² = x³ + a x + b` (`p ≥ 5` prime, `4 a³ + 27 b² ≠ 0`)
and prime-order generator `G` (`addOrderOf G = n > 3`) satisfying `1 + p + (2 + 3 log p) √p < 2 n`:
1. Every point on `swAffCurve p a b` lies in `⟨G⟩` (`Fintype.card = n`),
2. `x³ + a x + b ≠ 0` for EVERY `x : ZMod p`,
3. `x` is the `x`-coordinate of an even-`y` point `k • G` (`1 ≤ k < n`) **IFF**
   `quadraticChar (ZMod p) (x³ + a x + b) = 1`! -/
theorem weierstrass_cofactor_one_of_weil {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    {G : (swAffCurve p a b).Point}
    (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    (hwin : (1 : ℝ) + (p : ℝ) + (2 + 3 * Real.log p) * Real.sqrt p < 2 * (n : ℝ)) :
    (∀ P : (swAffCurve p a b).Point, ∃ k < n, k • G = P) ∧
    (∀ x : ZMod p, x ^ 3 + a * x + b ≠ 0) ∧
    (∀ x : ZMod p,
      (∃ k ∈ Finset.Icc 1 (n - 1), (swPtY G k).val % 2 = 0 ∧ swPtX G k = x) ↔
        quadraticChar (ZMod p) (x ^ 3 + a * x + b) = 1) := by
  let Aff := {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b}
  let toOpt : (swAffCurve p a b).Point → Option Aff := fun P =>
    match P with
    | .zero => none
    | .some x y hns => some ⟨(x, y), swAffCurve_equation_iff.mp hns.1⟩
  let ofOpt : Option Aff → (swAffCurve p a b).Point := fun o =>
    match o with
    | none => .zero
    | some ⟨(x, y), heq⟩ => .some x y ((swAffCurve_nonsingular_iff hp5 hdisc).mpr heq)
  let ePt : (swAffCurve p a b).Point ≃ Option Aff :=
    { toFun := toOpt
      invFun := ofOpt
      left_inv := fun P => by cases P <;> rfl
      right_inv := fun o => by rcases o with _ | ⟨⟨x, y⟩, heq⟩ <;> rfl }
  have hcard_aff : (Fintype.card Aff : ℝ) =
      (p : ℝ) + ∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℝ) := by
    have hcard_nat : Fintype.card Aff =
        ∑ x : ZMod p, (Finset.univ.filter fun y : ZMod p => y ^ 2 = x ^ 3 + a * x + b).card := by
      rw [Fintype.card_subtype]
      have hbi : (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b) =
          Finset.univ.biUnion fun x : ZMod p =>
            (Finset.univ.filter fun y : ZMod p => y ^ 2 = x ^ 3 + a * x + b).map
              ⟨fun y => (x, y), fun _ _ h => (Prod.mk.inj h).2⟩ := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_map]
        exact ⟨fun h => ⟨x, y, h, rfl⟩, fun ⟨_, _, h, heq⟩ => by rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact h⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun x _ => Finset.card_map _
      · intro x₁ _ x₂ _ hne
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro ⟨x, y⟩ h1 h2
        simp only [Finset.mem_map] at h1 h2
        rcases h1 with ⟨_, _, hx1⟩; rcases h2 with ⟨_, _, hx2⟩
        exact hne ((Prod.mk.inj hx1).1.trans (Prod.mk.inj hx2).1.symm)
    rw [hcard_nat, Nat.cast_sum]
    calc ∑ x : ZMod p, ((Finset.univ.filter fun y : ZMod p => y ^ 2 = x ^ 3 + a * x + b).card : ℝ)
        = ∑ x : ZMod p, (1 + (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℝ)) :=
          Finset.sum_congr rfl fun x _ => by convert card_sq_eq_eq_one_add_quadChar (by omega) (x ^ 3 + a * x + b)
      _ = (p : ℝ) + ∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
            mul_one]
  have hsum_weil : |∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℝ)| ≤
      (2 + 3 * Real.log p) * Real.sqrt p := by
    have hb := weierstrass_cubic_fin_quadChar_le hp5 (c := 0) hdisc (H := p) le_rfl
    have heq : (∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 + a * x + b) : ℝ)) =
        ∑ u : Fin p, (quadraticChar (ZMod p) (((u.val : ZMod p) + 0) ^ 3 +
          a * ((u.val : ZMod p) + 0) + b) : ℝ) := by
      refine Finset.sum_bij (fun x _ => ⟨x.val, ZMod.val_lt x⟩) (fun _ _ => Finset.mem_univ _)
        (fun x₁ _ x₂ _ h => ZMod.val_injective p (congrArg Fin.val h))
        (fun u _ => ⟨(u.val : ZMod p), Finset.mem_univ _, Fin.ext (ZMod.val_natCast_of_lt u.isLt)⟩)
        (fun x _ => by simp only [add_zero, ZMod.natCast_zmod_val])
    rw [heq]; exact hb
  let : Fintype (swAffCurve p a b).Point := Fintype.ofEquiv (Option Aff) ePt.symm
  have hcard_lt : Fintype.card (swAffCurve p a b).Point < 2 * n := by
    have hcard_R : (Fintype.card (swAffCurve p a b).Point : ℝ) < (2 * n : ℕ) := by
      have hopt : Fintype.card (swAffCurve p a b).Point = 1 + Fintype.card Aff := by
        rw [Fintype.card_congr ePt, Fintype.card_option]; omega
      rw [hopt, Nat.cast_add, Nat.cast_one, hcard_aff]
      have hle := (abs_le.mp hsum_weil).2
      push_cast; linarith
    exact_mod_cast hcard_R
  have hdvd : n ∣ Fintype.card (swAffCurve p a b).Point := by
    rw [← hord]; exact addOrderOf_dvd_card
  have hcard_pos : 0 < Fintype.card (swAffCurve p a b).Point :=
    Fintype.card_pos_iff.mpr ⟨0⟩
  have hcard_eq : Fintype.card (swAffCurve p a b).Point = n := by
    rcases hdvd with ⟨q, hq⟩
    have hq_pos : 0 < q := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hq; omega
    have hq_lt : q < 2 := by
      by_contra hge
      have h2 : 2 * n ≤ n * q := by rw [mul_comm n q]; exact Nat.mul_le_mul_right n (show 2 ≤ q by omega)
      omega
    have hq_eq : q = 1 := by omega
    rw [hq, hq_eq, mul_one]
  -- Part 1: Every point `P` is `k • G` for some `k < n`.
  have hsurj : ∀ P : (swAffCurve p a b).Point, ∃ k < n, k • G = P := by
    have hinj : Function.Injective (fun k : Fin n => k.val • G) := by
      intro k₁ k₂ h
      dsimp only at h
      have hdiff : (k₁.val + (n - k₂.val)) • G = 0 := by
        rw [add_nsmul, h, ← add_nsmul, Nat.add_sub_cancel' (le_of_lt k₂.isLt),
          ← hord, addOrderOf_nsmul_eq_zero]
      have hdvd' : n ∣ k₁.val + (n - k₂.val) := by
        have hd := addOrderOf_dvd_of_nsmul_eq_zero hdiff
        rwa [hord] at hd
      rcases hdvd' with ⟨q, hq⟩
      have hq_pos : 0 < q := Nat.pos_of_ne_zero fun h0 => by
        rw [h0, mul_zero] at hq; have := k₂.isLt; omega
      have hq_lt : q < 2 := by
        by_contra hge
        have h2 : 2 * n ≤ n * q := by rw [mul_comm n q]; exact Nat.mul_le_mul_right n (show 2 ≤ q by omega)
        have := k₁.isLt; have := k₂.isLt; omega
      have hq_eq : q = 1 := by omega
      rw [hq_eq, mul_one] at hq
      exact Fin.ext (by have := k₂.isLt; omega)
    have hbij : Function.Bijective (fun k : Fin n => k.val • G) :=
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by rw [Fintype.card_fin, hcard_eq]⟩
    intro P
    obtain ⟨k, hk⟩ := hbij.2 P
    exact ⟨k.val, k.isLt, hk⟩
  -- Part 2: `x³ + a x + b ≠ 0` everywhere (otherwise `(x, 0)` has order 2, contradicting odd prime `n`).
  have hcubic_ne : ∀ x : ZMod p, x ^ 3 + a * x + b ≠ 0 := by
    intro x h0
    let P : (swAffCurve p a b).Point :=
      .some x 0 ((swAffCurve_nonsingular_iff hp5 hdisc).mpr (by rw [h0]; ring))
    obtain ⟨k, hkn, hkP⟩ := hsurj P
    have hk0 : k ≠ 0 := fun h => by rw [h, zero_nsmul] at hkP; dsimp only [P] at hkP; cases hkP
    obtain ⟨_, hPk, _, hy_ne⟩ := swPt_spec hp5 hn_prime hn3 hord (Nat.pos_of_ne_zero hk0) hkn
    rw [hPk] at hkP
    have hy0 : swPtY G k = 0 := by injection hkP
    exact hy_ne hy0
  -- Part 3: Validity ↔ `quadraticChar = 1`.
  have hiff : ∀ x : ZMod p,
      (∃ k ∈ Finset.Icc 1 (n - 1), (swPtY G k).val % 2 = 0 ∧ swPtX G k = x) ↔
        quadraticChar (ZMod p) (x ^ 3 + a * x + b) = 1 := by
    intro x
    constructor
    · rintro ⟨k, hk, _, hxk⟩
      have hki := Finset.mem_Icc.mp hk
      obtain ⟨_, _, heq, _⟩ := swPt_spec hp5 hn_prime hn3 hord hki.1 (by omega)
      rw [hxk] at heq
      exact (quadraticChar_one_iff_isSquare (hcubic_ne x)).mpr ⟨swPtY G k, by rw [← sq, heq]⟩
    · intro hchi
      obtain ⟨y, hy⟩ := (quadraticChar_one_iff_isSquare (hcubic_ne x)).mp hchi
      have heq : y ^ 2 = x ^ 3 + a * x + b := by rw [sq, ← hy]
      let P : (swAffCurve p a b).Point := .some x y ((swAffCurve_nonsingular_iff hp5 hdisc).mpr heq)
      obtain ⟨k, hkn, hkP⟩ := hsurj P
      have hk0 : k ≠ 0 := fun h => by rw [h, zero_nsmul] at hkP; dsimp only [P] at hkP; cases hkP
      obtain ⟨_, hPk, _, hy_ne⟩ := swPt_spec hp5 hn_prime hn3 hord (Nat.pos_of_ne_zero hk0) hkn
      have hxk : swPtX G k = x := by rw [hPk] at hkP; injection hkP
      rcases Nat.mod_two_eq_zero_or_one (swPtY G k).val with hev | hodd
      · exact ⟨k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hev, hxk⟩
      · have hp_odd : p % 2 = 1 := by
          have hp_pr : Nat.Prime p := Fact.out
          rcases hp_pr.eq_two_or_odd with h2 | ho
          · omega
          · exact ho
        obtain ⟨hx_neg, hy_neg⟩ := swPt_neg hp5 hn_prime hn3 hord (by omega) hkn
        have hy_pos : 0 < (swPtY G k).val := Nat.pos_of_ne_zero fun h0 =>
          hy_ne (by rw [← ZMod.natCast_zmod_val (swPtY G k), h0]; simp)
        have hy_lt : (swPtY G k).val < p := ZMod.val_lt _
        have hval_neg : (-swPtY G k).val = p - (swPtY G k).val := by
          have : NeZero p := ⟨by omega⟩
          rw [ZMod.neg_val']; exact Nat.mod_eq_of_lt (by omega)
        refine ⟨n - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_, by rw [hx_neg, hxk]⟩
        rw [hy_neg, hval_neg]; omega
  exact ⟨hsurj, hcubic_ne, hiff⟩

end Section3WeierstrassWeilAndCofactorOne

/-! ## Section 4: Sharp `ZMod n` LSB Fourier `L¹` Bound & Bézout–Schatten-4 Generator-Averaging -/

section Section4Schatten4GeneratorAverage

/-- Elementary bound `1 / sin x ≤ 1 / x + (2 / 7) x` on `(0, π / 2]` (reusable across modules!). -/
theorem inv_sin_le_inv_add_two_sevenths {x : ℝ} (hx0 : 0 < x) (hxpi : x ≤ Real.pi / 2) :
    1 / Real.sin x ≤ 1 / x + (2 / 7 : ℝ) * x := by
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hx_lt : x < 1.58 := by linarith
  have hx2 : x ^ 2 < 2.5 := by nlinarith
  have hsub_pos : 0 < x - x ^ 3 / 6 := by
    have : x - x ^ 3 / 6 = x * (1 - x ^ 2 / 6) := by ring
    rw [this]; nlinarith
  have hsin_gt : x - x ^ 3 / 6 < Real.sin x := Real.sin_gt_sub_cube hx0
  have h1 : 1 / Real.sin x ≤ 1 / (x - x ^ 3 / 6) :=
    one_div_le_one_div_of_le hsub_pos hsin_gt.le
  refine h1.trans ?_
  have h6x_pos : 0 < 6 - x ^ 2 := by linarith
  have hrew : 1 / (x - x ^ 3 / 6) = 1 / x + x / (6 - x ^ 2) := by
    field_simp [hx0.ne', hsub_pos.ne', h6x_pos.ne']; ring
  rw [hrew]
  have h2 : x / (6 - x ^ 2) ≤ (2 / 7 : ℝ) * x := by
    rw [div_le_iff₀ h6x_pos]; nlinarith
  linarith

/-- Odd harmonic step inequality `2 / (2 r + 1) ≤ log (r + 1) - log r` for `r ≥ 1`. -/
theorem two_div_odd_le_log_ratio (r : ℕ) (hr : 1 ≤ r) :
    2 / (2 * (r : ℝ) + 1) ≤ Real.log ((r : ℝ) + 1) - Real.log (r : ℝ) := by
  have hmono : MonotoneOn (fun t : ℝ => Real.log (1 + t) - Real.log (1 - t) - 2 * t) (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · intro t ht
      have ht1 : 1 + t ≠ 0 := by linarith [ht.1]
      have ht2 : 1 - t ≠ 0 := by linarith [ht.2]
      exact (((continuousAt_const.add continuousAt_id).log ht1).sub
        ((continuousAt_const.sub continuousAt_id).log ht2)).sub
        (continuousAt_const.mul continuousAt_id) |>.continuousWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      have ht1 : 1 + t ≠ 0 := by linarith [ht.1]
      have ht2 : 1 - t ≠ 0 := by linarith [ht.2]
      exact ((((differentiableAt_const 1).add differentiableAt_id).log ht1).sub
        (((differentiableAt_const 1).sub differentiableAt_id).log ht2)).sub
        ((differentiableAt_const 2).mul differentiableAt_id) |>.differentiableWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      have ht1 : 0 < 1 + t := by linarith [ht.1]
      have ht2 : 0 < 1 - t := by linarith [ht.2]
      have hd1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).log ht1.ne'
      have hd2 : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-1 / (1 - t)) t := by
        simpa [neg_div] using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log ht2.ne'
      have hd3 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      have htot : HasDerivAt (fun s : ℝ => Real.log (1 + s) - Real.log (1 - s) - 2 * s)
          (1 / (1 + t) - -1 / (1 - t) - 2) t := (hd1.sub hd2).sub hd3
      rw [htot.deriv]
      have hsimp : 1 / (1 + t) - -1 / (1 - t) - 2 = 2 * t ^ 2 / (1 - t ^ 2) := by
        have h1t2 : 1 - t ^ 2 ≠ 0 := by nlinarith
        field_simp [ht1.ne', ht2.ne', h1t2]; ring
      rw [hsimp]
      exact div_nonneg (by positivity) (by nlinarith)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hr1 : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr
  set t : ℝ := 1 / (2 * (r : ℝ) + 1)
  have ht_pos : 0 < t := by positivity
  have ht_lt : t < 1 := by dsimp [t]; rw [div_lt_one (by linarith)]; linarith
  have hge := hmono ⟨le_rfl, by norm_num⟩ ⟨ht_pos.le, ht_lt⟩ ht_pos.le
  have hg0 : Real.log (1 + (0 : ℝ)) - Real.log (1 - 0) - 2 * 0 = 0 := by simp
  have h1p : 1 + t = (2 * ((r : ℝ) + 1)) / (2 * (r : ℝ) + 1) := by
    dsimp [t]; field_simp [show (2 * (r : ℝ) + 1) ≠ 0 by linarith]; ring
  have h1m : 1 - t = (2 * (r : ℝ)) / (2 * (r : ℝ) + 1) := by
    dsimp [t]; field_simp [show (2 * (r : ℝ) + 1) ≠ 0 by linarith]; ring
  have hlog_eq : Real.log (1 + t) - Real.log (1 - t) = Real.log ((r : ℝ) + 1) - Real.log (r : ℝ) := by
    rw [h1p, h1m, Real.log_div (by positivity) (by linarith), Real.log_div (by positivity) (by linarith),
      Real.log_mul two_ne_zero (by positivity), Real.log_mul two_ne_zero hr_pos.ne']
    ring
  have h2t : 2 * t = 2 / (2 * (r : ℝ) + 1) := by dsimp [t]; ring
  linarith

/-- Odd harmonic sum upper bound: `∑_{r=0}^{m-1} 1/(2r+1) ≤ 1 + (1/2) * log m` for `m ≥ 1`. -/
theorem sum_inv_odd_le_log {m : ℕ} (hm : 1 ≤ m) :
    ∑ r ∈ Finset.range m, 1 / (2 * (r : ℝ) + 1) ≤ 1 + (1 / 2 : ℝ) * Real.log (m : ℝ) := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ j =>
      have hk1 : 1 ≤ j + 1 := by omega
      rw [Finset.sum_range_succ]
      have hih := ih hk1
      have hstep := two_div_odd_le_log_ratio (j + 1) hk1
      have hcast1 : ((j + 1 + 1 : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      have h2eq : 2 / (2 * ((j + 1 : ℕ) : ℝ) + 1) = 2 * (1 / (2 * ((j + 1 : ℕ) : ℝ) + 1)) := by ring
      rw [hcast1]
      linarith

/-- Exact zero-DC LSB sign function on `ZMod n`: `0` at `0`, `(-1)^{k.val}` for `1 ≤ k < n`. -/
def lsbPhi (n : ℕ) (k : ZMod n) : ℝ :=
  if k = 0 then 0 else (boolSign (decide (k.val % 2 = 1)) : ℝ)

theorem lsbPhi_eq_neg_one_pow {n : ℕ} {k : ZMod n} (hk : k ≠ 0) :
    lsbPhi n k = (-1 : ℝ) ^ k.val := by
  simp only [lsbPhi, hk, ↓reduceIte, boolSign]
  rcases Nat.mod_two_eq_zero_or_one k.val with h0 | h1
  · have hev : Even k.val := Nat.even_iff.mpr h0
    simp [h0, hev.neg_one_pow]
  · have hodd : Odd k.val := Nat.odd_iff.mpr h1
    simp [h1, hodd.neg_one_pow]

/-- Discrete Fourier coefficient of `lsbPhi n` on `ZMod n`. -/
noncomputable def lsbPhiHat (n : ℕ) [NeZero n] (γ : ZMod n) : ℂ :=
  (1 / (n : ℂ)) * ∑ k : ZMod n, (lsbPhi n k : ℂ) * (ZMod.stdAddChar (-(γ * k)) : ℂ)

theorem lsbPhiHat_zero {n : ℕ} [NeZero n] (hodd : Odd n) :
    lsbPhiHat n 0 = 0 := by
  unfold lsbPhiHat
  simp only [zero_mul, neg_zero, AddChar.map_zero_eq_one, mul_one]
  suffices hsum : (∑ k : ZMod n, (lsbPhi n k : ℂ)) = 0 by rw [hsum, mul_zero]
  have h1 : (∑ k : ZMod n, (lsbPhi n k : ℂ)) =
      ∑ j ∈ Finset.Icc 1 (n - 1), ((-1 : ℂ) ^ j) := by
    have heq : (∑ k : ZMod n, (lsbPhi n k : ℂ)) =
        ∑ j ∈ Finset.range n, (lsbPhi n (j : ZMod n) : ℂ) := by
      refine Finset.sum_bij (fun k _ => k.val)
        (fun k _ => Finset.mem_range.mpr (ZMod.val_lt k))
        (fun _ _ _ _ h => ZMod.val_injective n h)
        (fun j hj => ⟨(j : ZMod n), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)⟩)
        (fun k _ => by rw [ZMod.natCast_zmod_val])
    rw [heq]
    have hsplit : Finset.range n = insert 0 (Finset.Icc 1 (n - 1)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      have hn : 0 < n := NeZero.pos n; omega
    rw [hsplit, Finset.sum_insert (by simp), Nat.cast_zero, lsbPhi, ite_eq_left rfl,
      Complex.ofReal_zero, zero_add]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hji := Finset.mem_Icc.mp hj
    have hn : 0 < n := NeZero.pos n
    have hj_lt : j < n := by omega
    have hj_ne : (j : ZMod n) ≠ 0 := by
      intro h0
      have hdvd : n ∣ j := (ZMod.natCast_eq_zero_iff j n).mp h0
      have := Nat.le_of_dvd (by omega) hdvd; omega
    rw [lsbPhi_eq_neg_one_pow hj_ne, ZMod.val_natCast_of_lt hj_lt]
    push_cast; rfl
  rw [h1]
  rcases hodd with ⟨m, hm⟩
  have hsub : n - 1 = 2 * m := by omega
  rw [hsub]
  clear h1 hsub hm
  induction m with
  | zero => simp
  | succ k ih =>
    have h1 : Finset.Icc 1 (2 * (k + 1)) =
        insert (2 * k + 2) (insert (2 * k + 1) (Finset.Icc 1 (2 * k))) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih]
    have he : (-1 : ℂ) ^ (2 * k + 2) = 1 := Even.neg_one_pow ⟨k + 1, by omega⟩
    have ho : (-1 : ℂ) ^ (2 * k + 1) = -1 := Odd.neg_one_pow ⟨k, rfl⟩
    rw [he, ho]; ring

/-- Exact Fourier inversion for `lsbPhi n` on `ZMod n` (`n` odd, zero DC mode!). -/
theorem lsbPhi_fourier_inversion {n : ℕ} [NeZero n] (hodd : Odd n) (t : ZMod n) :
    (lsbPhi n t : ℂ) =
      ∑ γ ∈ Finset.univ.erase (0 : ZMod n), lsbPhiHat n γ * (ZMod.stdAddChar (γ * t) : ℂ) := by
  have h0 : lsbPhiHat n 0 * (ZMod.stdAddChar (0 * t) : ℂ) = 0 := by rw [lsbPhiHat_zero hodd, zero_mul]
  have herase : (∑ γ ∈ Finset.univ.erase (0 : ZMod n), lsbPhiHat n γ * (ZMod.stdAddChar (γ * t) : ℂ)) =
      ∑ γ : ZMod n, lsbPhiHat n γ * (ZMod.stdAddChar (γ * t) : ℂ) := by
    rw [← Finset.add_sum_erase Finset.univ (fun γ => lsbPhiHat n γ * (ZMod.stdAddChar (γ * t) : ℂ))
      (Finset.mem_univ 0), h0, zero_add]
  rw [herase]
  unfold lsbPhiHat
  simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ k : ZMod n,
      (∑ γ : ZMod n, (lsbPhi n k : ℂ) * ((ZMod.stdAddChar (-(γ * k)) : ℂ) *
        (ZMod.stdAddChar (γ * t) : ℂ))) =
      (lsbPhi n k : ℂ) * if t - k = 0 then (n : ℂ) else 0 := fun k => by
    rw [← Finset.mul_sum]
    congr 1
    have hch : ∀ γ : ZMod n,
        (ZMod.stdAddChar (-(γ * k)) : ℂ) * (ZMod.stdAddChar (γ * t) : ℂ) =
        (ZMod.stdAddChar ((t - k) * γ) : ℂ) := fun γ => by
      rw [← AddChar.map_add_eq_mul]; congr 1; ring
    simp_rw [hch]
    exact sum_stdAddChar_mul (t - k)
  simp_rw [mul_assoc, hinner]
  have hfilt : (∑ k : ZMod n, (lsbPhi n k : ℂ) * if t - k = 0 then (n : ℂ) else 0) =
      (lsbPhi n t : ℂ) * (n : ℂ) := by
    rw [Finset.sum_eq_single t]
    · simp only [sub_self, ↓reduceIte]
    · intro k _ hne
      have : t - k ≠ 0 := sub_ne_zero.mpr hne.symm
      simp [this]
    · intro h; exact absurd (Finset.mem_univ t) h
  rw [hfilt]
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  field_simp [hn_ne]

/-- Exact algebraic closed-form for `‖lsbPhiHat n γ‖` (`n` odd, `γ ≠ 0`):
`‖lsbPhiHat n γ‖ = (1 / n) * |sin (π γ.val / n) / cos (π γ.val / n)|`. -/
theorem lsbPhiHat_norm_eq {n : ℕ} [NeZero n] (hodd : Odd n) {γ : ZMod n} (hγ : γ ≠ 0) :
    ‖lsbPhiHat n γ‖ =
      (1 / (n : ℝ)) * |Real.sin (Real.pi * (γ.val : ℝ) / (n : ℝ)) /
        Real.cos (Real.pi * (γ.val : ℝ) / (n : ℝ))| := by
  have hn_pos : 0 < n := NeZero.pos n
  have hn_posR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  set θ : ℝ := Real.pi * (γ.val : ℝ) / (n : ℝ)
  set z : ℂ := ZMod.stdAddChar (-γ)
  -- Express `z = exp(-2 i θ)` (up to `2 π i` sign in `stdAddChar`).
  have hz_eq : z = Complex.exp (-(2 * Real.pi * (γ.val : ℝ) / (n : ℝ)) * Complex.I) := by
    have hval_neg : (-γ).val = n - γ.val := by
      have hpos : 0 < γ.val := Nat.pos_of_ne_zero fun h0 =>
        hγ (by rw [← ZMod.natCast_zmod_val γ, h0]; simp)
      have hlt : γ.val < n := ZMod.val_lt γ
      rw [ZMod.neg_val']; exact Nat.mod_eq_of_lt (by omega)
    dsimp only [z]
    have hlt : γ.val < n := ZMod.val_lt γ
    rw [← ZMod.natCast_zmod_val (-γ), hval_neg, ← Int.cast_natCast (n - γ.val), ZMod.stdAddChar_coe]
    have hcast : (((n - γ.val : ℕ) : ℤ) : ℂ) = (n : ℂ) - (γ.val : ℂ) := by
      rw [Int.cast_natCast, Nat.cast_sub (le_of_lt hlt)]
    have hexp_diff :
        2 * ↑Real.pi * Complex.I * (((n - γ.val : ℕ) : ℤ) : ℂ) / (n : ℂ) =
        -(2 * ↑Real.pi * (γ.val : ℂ) / (n : ℂ)) * Complex.I + 2 * ↑Real.pi * Complex.I := by
      rw [hcast]
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
      field_simp [hnC]
      ring
    rw [hexp_diff, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    push_cast; rfl
  have hzn : z ^ n = 1 := by
    dsimp only [z]
    rw [← AddChar.map_nsmul_eq_pow]
    have : n • (-γ) = 0 := by
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rw [this, AddChar.map_zero_eq_one]
  -- Core telescoping identity: `(1 + z) * ∑_{k=1}^{n-1} (-1)^k z^k = 1 - z`.
  have hsum_eq : (∑ k : ZMod n, (lsbPhi n k : ℂ) * (ZMod.stdAddChar (-(γ * k)) : ℂ)) =
      ∑ j ∈ Finset.Icc 1 (n - 1), ((-z) ^ j) := by
    have h1 : (∑ k : ZMod n, (lsbPhi n k : ℂ) * (ZMod.stdAddChar (-(γ * k)) : ℂ)) =
        ∑ j ∈ Finset.range n, (lsbPhi n (j : ZMod n) : ℂ) *
          (ZMod.stdAddChar (-(γ * (j : ZMod n))) : ℂ) :=
      Finset.sum_bij (fun k _ => k.val)
        (fun k _ => Finset.mem_range.mpr (ZMod.val_lt k))
        (fun _ _ _ _ h => ZMod.val_injective n h)
        (fun j hj => ⟨(j : ZMod n), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)⟩)
        (fun k _ => by rw [ZMod.natCast_zmod_val])
    rw [h1]
    have hsplit : Finset.range n = insert 0 (Finset.Icc 1 (n - 1)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), Nat.cast_zero, lsbPhi, ite_eq_left rfl,
      Complex.ofReal_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hji := Finset.mem_Icc.mp hj
    have hj_lt : j < n := by omega
    have hj_ne : (j : ZMod n) ≠ 0 := by
      intro h0
      have hdvd : n ∣ j := (ZMod.natCast_eq_zero_iff j n).mp h0
      have := Nat.le_of_dvd (by omega) hdvd; omega
    rw [lsbPhi_eq_neg_one_pow hj_ne, ZMod.val_natCast_of_lt hj_lt]
    have hch : (ZMod.stdAddChar (-(γ * (j : ZMod n))) : ℂ) = z ^ j := by
      dsimp only [z]
      rw [← AddChar.map_nsmul_eq_pow]
      congr 1; rw [nsmul_eq_mul]; ring
    rw [hch, neg_pow]; push_cast; ring
  have htelesc : (1 + z) * (∑ j ∈ Finset.Icc 1 (n - 1), (-z) ^ j) = 1 - z := by
    have hgeom : ∀ m : ℕ, (1 + z) * (∑ j ∈ Finset.range m, (-z) ^ j) = 1 - (-z) ^ m := fun m => by
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
    have hsplit : Finset.range n = insert 0 (Finset.Icc 1 (n - 1)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have hfull := hgeom n
    rw [hsplit, Finset.sum_insert (by simp), pow_zero, mul_add, mul_one] at hfull
    have hneg_odd : (-z) ^ n = -1 := by
      rw [neg_pow, hodd.neg_one_pow, hzn, mul_one]
    rw [hneg_odd] at hfull
    linear_combination hfull
  -- Compute `‖1 - z‖ = 2 |sin θ|` and `‖1 + z‖ = 2 |cos θ|`.
  have h1m : ‖1 - z‖ = 2 * |Real.sin θ| := by
    rw [hz_eq]
    have hexp : Complex.exp (-(2 * Real.pi * (γ.val : ℝ) / (n : ℝ)) * Complex.I) =
        Complex.exp (-(2 * θ : ℝ) * Complex.I) := by
      congr 1; dsimp only [θ]; push_cast; ring
    rw [hexp]
    have hfac : (1 : ℂ) - Complex.exp (-(2 * θ : ℝ) * Complex.I) =
        Complex.exp (-(θ : ℂ) * Complex.I) * (Complex.exp ((θ : ℂ) * Complex.I) -
          Complex.exp (-(θ : ℂ) * Complex.I)) := by
      rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      · rw [show -(θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 by ring, Complex.exp_zero]
      · congr 1; push_cast; ring
    rw [hfac, norm_mul]
    have hunit : ‖Complex.exp (-(θ : ℂ) * Complex.I)‖ = 1 := by
      rw [show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I (-θ)
    have hsin : Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-(θ : ℂ) * Complex.I) =
        2 * Complex.I * (Real.sin θ : ℂ) := by
      rw [Complex.exp_mul_I, show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I]
      have hc : Complex.cos ((-θ : ℝ) : ℂ) = Complex.cos (θ : ℂ) := by
        rw [show ((-θ : ℝ) : ℂ) = -(θ : ℂ) by push_cast; rfl, Complex.cos_neg]
      have hs : Complex.sin ((-θ : ℝ) : ℂ) = -Complex.sin (θ : ℂ) := by
        rw [show ((-θ : ℝ) : ℂ) = -(θ : ℂ) by push_cast; rfl, Complex.sin_neg]
      rw [hc, hs, ← Complex.ofReal_sin]; ring
    rw [hunit, one_mul, hsin, norm_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
  have h1p : ‖1 + z‖ = 2 * |Real.cos θ| := by
    rw [hz_eq]
    have hexp : Complex.exp (-(2 * Real.pi * (γ.val : ℝ) / (n : ℝ)) * Complex.I) =
        Complex.exp (-(2 * θ : ℝ) * Complex.I) := by
      congr 1; dsimp only [θ]; push_cast; ring
    rw [hexp]
    have hfac : (1 : ℂ) + Complex.exp (-(2 * θ : ℝ) * Complex.I) =
        Complex.exp (-(θ : ℂ) * Complex.I) * (Complex.exp ((θ : ℂ) * Complex.I) +
          Complex.exp (-(θ : ℂ) * Complex.I)) := by
      rw [mul_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      · rw [show -(θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 by ring, Complex.exp_zero]
      · congr 1; push_cast; ring
    rw [hfac, norm_mul]
    have hunit : ‖Complex.exp (-(θ : ℂ) * Complex.I)‖ = 1 := by
      rw [show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I (-θ)
    have hcos : Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-(θ : ℂ) * Complex.I) =
        2 * (Real.cos θ : ℂ) := by
      rw [Complex.exp_mul_I, show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I]
      have hc : Complex.cos ((-θ : ℝ) : ℂ) = Complex.cos (θ : ℂ) := by
        rw [show ((-θ : ℝ) : ℂ) = -(θ : ℂ) by push_cast; rfl, Complex.cos_neg]
      have hs : Complex.sin ((-θ : ℝ) : ℂ) = -Complex.sin (θ : ℂ) := by
        rw [show ((-θ : ℝ) : ℂ) = -(θ : ℂ) by push_cast; rfl, Complex.sin_neg]
      rw [hc, hs, ← Complex.ofReal_cos]; ring
    rw [hunit, one_mul, hcos, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
  have hcos_ne : Real.cos θ ≠ 0 := by
    intro h0
    rw [Real.cos_eq_zero_iff] at h0
    rcases h0 with ⟨k, hk⟩
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hmul : (2 : ℝ) * (γ.val : ℝ) = ((2 * k + 1 : ℤ) : ℝ) * (n : ℝ) := by
      dsimp only [θ] at hk
      have h1 := congrArg (· * (2 * (n : ℝ))) hk
      field_simp [hn_posR.ne', hpi_ne] at h1
      push_cast; linarith
    have hint : (2 * (γ.val : ℤ)) = (2 * k + 1) * (n : ℤ) := by exact_mod_cast hmul
    have hlt : (γ.val : ℤ) < n := Int.ofNat_lt.mpr (ZMod.val_lt γ)
    have hpos : (0 : ℤ) < γ.val := Int.natCast_pos.mpr (Nat.pos_of_ne_zero fun h0 =>
      hγ (by rw [← ZMod.natCast_zmod_val γ, h0]; simp))
    have hk0 : k = 0 := by nlinarith
    rw [hk0] at hint
    rcases hodd with ⟨m, hm⟩; omega
  have h1p_ne : ‖1 + z‖ ≠ 0 := by rw [h1p]; exact mul_ne_zero two_ne_zero (abs_ne_zero.mpr hcos_ne)
  unfold lsbPhiHat
  rw [hsum_eq, norm_mul, norm_div, norm_one, Complex.norm_natCast]
  have hnorm_sum : ‖∑ j ∈ Finset.Icc 1 (n - 1), (-z) ^ j‖ = |Real.sin θ / Real.cos θ| := by
    have h1 := congrArg norm htelesc
    rw [norm_mul, h1m, h1p] at h1
    rw [abs_div]
    have hc_pos : 0 < |Real.cos θ| := abs_pos.mpr hcos_ne
    field_simp [hc_pos.ne']
    linarith
  rw [hnorm_sum]

/-- **Sharp `ZMod n` LSB Fourier `L¹` Bound (`L₁(φ) ≤ (2 / π) · (log n + 2)`):**
Valid for EVERY odd integer `n ≥ 3`! -/
theorem lsbPhi_L1_le {n : ℕ} [NeZero n] (hodd : Odd n) (hn3 : 3 ≤ n) :
    ∑ γ ∈ Finset.univ.erase (0 : ZMod n), ‖lsbPhiHat n γ‖ ≤
      (2 / Real.pi) * (Real.log (n : ℝ) + 2) := by
  have hn_posR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rcases hodd with ⟨m, hm⟩
  have hm1 : 1 ≤ m := by omega
  have hm_posR : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  -- Rewrite the sum over `γ ≠ 0` as a sum over `j ∈ Icc 1 (2*m)` and fold the two symmetric halves!
  have hsum_Icc : (∑ γ ∈ Finset.univ.erase (0 : ZMod n), ‖lsbPhiHat n γ‖) =
      ∑ j ∈ Finset.Icc 1 (2 * m),
        (1 / (n : ℝ)) * |Real.sin (Real.pi * (j : ℝ) / (n : ℝ)) /
          Real.cos (Real.pi * (j : ℝ) / (n : ℝ))| := by
    refine Finset.sum_bij (fun γ _ => γ.val) ?_ ?_ ?_ ?_
    · intro γ hγ
      have hne : γ ≠ 0 := (Finset.mem_erase.mp hγ).1
      have hpos : 0 < γ.val := Nat.pos_of_ne_zero fun h0 =>
        hne (by rw [← ZMod.natCast_zmod_val γ, h0]; simp)
      have hlt : γ.val < n := ZMod.val_lt γ
      exact Finset.mem_Icc.mpr ⟨hpos, by omega⟩
    · intro γ₁ _ γ₂ _ hval
      exact ZMod.val_injective n hval
    · intro j hj
      have hji := Finset.mem_Icc.mp hj
      have hj_lt : j < n := by omega
      have hj_ne : (j : ZMod n) ≠ 0 := by
        intro h0
        have hdvd : n ∣ j := (ZMod.natCast_eq_zero_iff j n).mp h0
        have := Nat.le_of_dvd (by omega) hdvd; omega
      exact ⟨(j : ZMod n), Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_univ _⟩,
        ZMod.val_natCast_of_lt hj_lt⟩
    · intro γ hγ
      exact lsbPhiHat_norm_eq ⟨m, hm⟩ (Finset.mem_erase.mp hγ).1
  rw [hsum_Icc]
  -- Fold `Icc 1 (2*m) = Icc 1 m ∪ Icc (m + 1) (2*m)` using `sin(π - x)/cos(π - x) = -sin x / cos x`.
  have hsp : Finset.Icc 1 (2 * m) = Finset.Icc 1 m ∪ Finset.Icc (m + 1) (2 * m) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) (2 * m)) :=
    Finset.disjoint_left.mpr fun j h1 h2 => by simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hsp, Finset.sum_union hdisj]
  have hsym : (∑ j ∈ Finset.Icc (m + 1) (2 * m),
      (1 / (n : ℝ)) * |Real.sin (Real.pi * (j : ℝ) / (n : ℝ)) /
        Real.cos (Real.pi * (j : ℝ) / (n : ℝ))|) =
      ∑ j ∈ Finset.Icc 1 m,
        (1 / (n : ℝ)) * |Real.sin (Real.pi * (j : ℝ) / (n : ℝ)) /
          Real.cos (Real.pi * (j : ℝ) / (n : ℝ))| := by
    refine Finset.sum_bij (fun j _ => n - j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro j₁ h₁ j₂ h₂ h; simp only [Finset.mem_Icc] at h₁ h₂; omega
    · intro k hk; exact ⟨n - k, Finset.mem_Icc.mpr (by simp only [Finset.mem_Icc] at hk; omega),
        by simp only [Finset.mem_Icc] at hk; omega⟩
    · intro j hj
      have hji := Finset.mem_Icc.mp hj
      have hang : Real.pi * ((n - j : ℕ) : ℝ) / (n : ℝ) = Real.pi - Real.pi * (j : ℝ) / (n : ℝ) := by
        rw [Nat.cast_sub (by omega)]; field_simp [hn_posR.ne']
      rw [hang, Real.sin_pi_sub, Real.cos_pi_sub, div_neg, abs_neg]
  rw [hsym, ← two_mul]
  -- Reindex `j ∈ Icc 1 m` via `r = m - j ∈ Finset.range m`:
  -- `π * (m - r) / n = π/2 - π * (2*r + 1) / (2*n)`.
  have hreindex : (∑ j ∈ Finset.Icc 1 m,
      (1 / (n : ℝ)) * |Real.sin (Real.pi * (j : ℝ) / (n : ℝ)) /
        Real.cos (Real.pi * (j : ℝ) / (n : ℝ))|) ≤
      ∑ r ∈ Finset.range m,
        (1 / (n : ℝ)) * (1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (n : ℝ)))) := by
    have heq : (∑ j ∈ Finset.Icc 1 m,
        (1 / (n : ℝ)) * |Real.sin (Real.pi * (j : ℝ) / (n : ℝ)) /
          Real.cos (Real.pi * (j : ℝ) / (n : ℝ))|) =
        ∑ r ∈ Finset.range m,
          (1 / (n : ℝ)) * |Real.cos ((2 * (r : ℝ) + 1) * Real.pi / (2 * (n : ℝ))) /
            Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (n : ℝ)))| := by
      refine Finset.sum_bij (fun j _ => m - j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
      · intro j₁ h₁ j₂ h₂ h; simp only [Finset.mem_Icc] at h₁ h₂; omega
      · intro r hr; simp only [Finset.mem_range] at hr
        exact ⟨m - r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        have hji := Finset.mem_Icc.mp hj
        have hang : Real.pi * (j : ℝ) / (n : ℝ) =
            Real.pi / 2 - (2 * ((m - j : ℕ) : ℝ) + 1) * Real.pi / (2 * (n : ℝ)) := by
          rw [Nat.cast_sub hji.2, show (n : ℝ) = 2 * (m : ℝ) + 1 by exact_mod_cast hm]
          field_simp [show (2 * (m : ℝ) + 1) ≠ 0 by positivity]; ring
        rw [hang, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
    rw [heq]
    refine Finset.sum_le_sum fun r hr => ?_
    have hr_lt : r < m := Finset.mem_range.mp hr
    set x : ℝ := (2 * (r : ℝ) + 1) * Real.pi / (2 * (n : ℝ))
    have hx0 : 0 < x := by positivity
    have hxpi : x ≤ Real.pi / 2 := by
      dsimp only [x]
      rw [div_le_div_iff₀ (by positivity) two_pos]
      have h2r : 2 * (r : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * r + 1 ≤ n)
      nlinarith [Real.pi_pos]
    have hsin_pos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith [Real.pi_pos])
    have hcos_le : |Real.cos x| ≤ 1 := Real.abs_cos_le_one x
    rw [abs_div, abs_of_pos hsin_pos]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcos_le hsin_pos.le) (by positivity)
  -- Apply `inv_sin_le_inv_add_two_sevenths` and `sum_inv_odd_le_log`!
  have hsum_bound : (∑ r ∈ Finset.range m,
      (1 / (n : ℝ)) * (1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (n : ℝ))))) ≤
      (2 / Real.pi) * (1 + (1 / 2 : ℝ) * Real.log (m : ℝ)) + Real.pi / 28 := by
    have hterm : ∀ r ∈ Finset.range m,
        (1 / (n : ℝ)) * (1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (n : ℝ)))) ≤
        (2 / Real.pi) * (1 / (2 * (r : ℝ) + 1)) +
        (Real.pi / (7 * (n : ℝ) ^ 2)) * (2 * (r : ℝ) + 1) := fun r hr => by
      have hr_lt : r < m := Finset.mem_range.mp hr
      set x : ℝ := (2 * (r : ℝ) + 1) * Real.pi / (2 * (n : ℝ))
      have hx0 : 0 < x := by positivity
      have hxpi : x ≤ Real.pi / 2 := by
        dsimp only [x]
        rw [div_le_div_iff₀ (by positivity) two_pos]
        have h2r : 2 * (r : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * r + 1 ≤ n)
        nlinarith [Real.pi_pos]
      have h1 := inv_sin_le_inv_add_two_sevenths hx0 hxpi
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
      refine h2.trans_eq ?_
      dsimp only [x]
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      have h2r_ne : (2 * (r : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hn_posR.ne', hpi_ne, h2r_ne]
    have hsum1 : ∑ r ∈ Finset.range m,
        (1 / (n : ℝ)) * (1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (n : ℝ)))) ≤
        (2 / Real.pi) * (∑ r ∈ Finset.range m, 1 / (2 * (r : ℝ) + 1)) +
        (Real.pi / (7 * (n : ℝ) ^ 2)) * (∑ r ∈ Finset.range m, (2 * (r : ℝ) + 1)) := by
      calc _ ≤ ∑ r ∈ Finset.range m, ((2 / Real.pi) * (1 / (2 * (r : ℝ) + 1)) +
              (Real.pi / (7 * (n : ℝ) ^ 2)) * (2 * (r : ℝ) + 1)) := Finset.sum_le_sum hterm
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hodd_sum : ∀ K : ℕ, (∑ r ∈ Finset.range K, (2 * (r : ℝ) + 1)) = (K : ℝ) ^ 2 := fun K => by
      induction K with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    rw [hodd_sum m] at hsum1
    have hpart1 : (2 / Real.pi) * (∑ r ∈ Finset.range m, 1 / (2 * (r : ℝ) + 1)) ≤
        (2 / Real.pi) * (1 + (1 / 2 : ℝ) * Real.log (m : ℝ)) :=
      mul_le_mul_of_nonneg_left (sum_inv_odd_le_log hm1) (by positivity)
    have hpart2 : Real.pi / (7 * (n : ℝ) ^ 2) * (m : ℝ) ^ 2 ≤ Real.pi / 28 := by
      have h2m : 2 * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * m ≤ n)
      have hsq : 4 * (m : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
      have h1 : (m : ℝ) ^ 2 / (n : ℝ) ^ 2 ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hrew : Real.pi / (7 * (n : ℝ) ^ 2) * (m : ℝ) ^ 2 = (Real.pi / 7) * ((m : ℝ) ^ 2 / (n : ℝ) ^ 2) := by
        ring
      rw [hrew]; nlinarith [Real.pi_pos]
    linarith
  have h2m_lt_n : (2 : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * m ≤ n)
  have hlog_m : Real.log (m : ℝ) ≤ Real.log (n : ℝ) - Real.log 2 := by
    have h1 : Real.log (2 * (m : ℝ)) ≤ Real.log (n : ℝ) := Real.log_le_log (by positivity) h2m_lt_n
    rw [Real.log_mul two_ne_zero hm_posR.ne'] at h1
    linarith
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hlog2_lo : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hconst : (4 / Real.pi) * (1 - (1 / 2 : ℝ) * Real.log 2) + Real.pi / 14 ≤ 4 / Real.pi := by
    have h1 : Real.pi / 14 < (2 * Real.log 2) / Real.pi := by
      rw [div_lt_div_iff₀ (by norm_num) Real.pi_pos]
      nlinarith
    have h2 : (4 / Real.pi) * (1 - (1 / 2 : ℝ) * Real.log 2) = 4 / Real.pi - (2 * Real.log 2) / Real.pi := by
      ring
    linarith
  have hcomb : 2 * ((2 / Real.pi) * (1 + (1 / 2 : ℝ) * Real.log (m : ℝ)) + Real.pi / 28) ≤
      (2 / Real.pi) * (Real.log (n : ℝ) + 2) := by
    have hmul := mul_le_mul_of_nonneg_left hlog_m (by positivity : (0 : ℝ) ≤ 2 / Real.pi)
    have hstep1 : 2 * ((2 / Real.pi) * (1 + (1 / 2 : ℝ) * Real.log (m : ℝ)) + Real.pi / 28) =
        (4 / Real.pi) + (2 / Real.pi) * Real.log (m : ℝ) + Real.pi / 14 := by ring
    have hstep2 : (4 / Real.pi) * (1 - (1 / 2 : ℝ) * Real.log 2) + Real.pi / 14 =
        (4 / Real.pi) - (2 / Real.pi) * Real.log 2 + Real.pi / 14 := by ring
    have hstep3 : (2 / Real.pi) * (Real.log (n : ℝ) + 2) = (2 / Real.pi) * Real.log (n : ℝ) + 4 / Real.pi := by ring
    linarith
  calc 2 * ∑ j ∈ Finset.Icc 1 m,
          (1 / (n : ℝ)) * |Real.sin (Real.pi * (j : ℝ) / (n : ℝ)) /
            Real.cos (Real.pi * (j : ℝ) / (n : ℝ))|
      ≤ 2 * ∑ r ∈ Finset.range m,
          (1 / (n : ℝ)) * (1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (n : ℝ)))) :=
        mul_le_mul_of_nonneg_left hreindex zero_le_two
    _ ≤ 2 * ((2 / Real.pi) * (1 + (1 / 2 : ℝ) * Real.log (m : ℝ)) + Real.pi / 28) :=
        mul_le_mul_of_nonneg_left hsum_bound zero_le_two
    _ ≤ (2 / Real.pi) * (Real.log (n : ℝ) + 2) := hcomb

/-! ### 4B. Complex Operator-Norm & Schatten-4 Fourth-Moment Engine -/

/-- Complex `ℓ² → ℓ²` operator-norm upper bound `‖E‖_{2 → 2} ≤ B`. -/
def HasComplexOpNormLe {X Y : Type*} [Fintype X] [Fintype Y] (E : Matrix X Y ℂ) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ v : Y → ℂ, ∑ x : X, ‖∑ y : Y, E x y * v y‖ ^ 2 ≤ B ^ 2 * ∑ y : Y, ‖v y‖ ^ 2

/-- Fourth-moment (Schatten-4) column-Gram sum `∑_{y₁, y₂} ‖∑_x star (E x y₁) * E x y₂‖²`. -/
noncomputable def schatten4Sum {X Y : Type*} [Fintype X] [Fintype Y] (E : Matrix X Y ℂ) : ℝ :=
  ∑ y₁ : Y, ∑ y₂ : Y, ‖∑ x : X, starRingEnd ℂ (E x y₁) * E x y₂‖ ^ 2

theorem schatten4Sum_nonneg {X Y : Type*} [Fintype X] [Fintype Y] (E : Matrix X Y ℂ) :
    0 ≤ schatten4Sum E :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **Complex Schatten-4 ≥ Operator Norm:** `‖E‖_{op} ≤ (schatten4Sum E)^{1/4}`! -/
theorem hasComplexOpNormLe_of_schatten4 {X Y : Type*} [Fintype X] [Fintype Y]
    (E : Matrix X Y ℂ) :
    HasComplexOpNormLe E ((schatten4Sum E) ^ ((1 : ℝ) / 4)) := by
  have hS_nn : 0 ≤ schatten4Sum E := schatten4Sum_nonneg E
  refine ⟨Real.rpow_nonneg hS_nn _, fun v => ?_⟩
  let G : Y → Y → ℂ := fun y₁ y₂ => ∑ x : X, starRingEnd ℂ (E x y₁) * E x y₂
  have hlhs_eq : (∑ x : X, ‖∑ y : Y, E x y * v y‖ ^ 2 : ℝ) =
      (∑ y₁ : Y, ∑ y₂ : Y, G y₁ y₂ * (starRingEnd ℂ (v y₁) * v y₂)).re := by
    have hC : (↑(∑ x : X, ‖∑ y : Y, E x y * v y‖ ^ 2) : ℂ) =
        ∑ y₁ : Y, ∑ y₂ : Y, G y₁ y₂ * (starRingEnd ℂ (v y₁) * v y₂) := by
      rw [Complex.ofReal_sum]
      calc ∑ x : X, (↑(‖∑ y : Y, E x y * v y‖ ^ 2) : ℂ)
          = ∑ x : X, starRingEnd ℂ (∑ y : Y, E x y * v y) * (∑ y : Y, E x y * v y) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        _ = ∑ x : X, ∑ y₁ : Y, ∑ y₂ : Y,
              (starRingEnd ℂ (E x y₁) * E x y₂) * (starRingEnd ℂ (v y₁) * v y₂) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [map_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun y₁ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y₂ _ => by rw [map_mul]; ring
        _ = ∑ y₁ : Y, ∑ y₂ : Y, G y₁ y₂ * (starRingEnd ℂ (v y₁) * v y₂) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y₁ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y₂ _ => by
                dsimp only [G]; rw [Finset.sum_mul]
    rw [← hC, Complex.ofReal_re]
  rw [hlhs_eq]
  have hle_norm : (∑ y₁ : Y, ∑ y₂ : Y, G y₁ y₂ * (starRingEnd ℂ (v y₁) * v y₂)).re ≤
      ∑ y₁ : Y, ∑ y₂ : Y, ‖G y₁ y₂‖ * (‖v y₁‖ * ‖v y₂‖) := by
    calc (∑ y₁ : Y, ∑ y₂ : Y, G y₁ y₂ * (starRingEnd ℂ (v y₁) * v y₂)).re
        ≤ ‖∑ y₁ : Y, ∑ y₂ : Y, G y₁ y₂ * (starRingEnd ℂ (v y₁) * v y₂)‖ := Complex.re_le_norm _
      _ ≤ ∑ y₁ : Y, ‖∑ y₂ : Y, G y₁ y₂ * (starRingEnd ℂ (v y₁) * v y₂)‖ := norm_sum_le _ _
      _ ≤ ∑ y₁ : Y, ∑ y₂ : Y, ‖G y₁ y₂ * (starRingEnd ℂ (v y₁) * v y₂)‖ :=
            Finset.sum_le_sum fun y₁ _ => norm_sum_le _ _
      _ = ∑ y₁ : Y, ∑ y₂ : Y, ‖G y₁ y₂‖ * (‖v y₁‖ * ‖v y₂‖) := by
            refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => by
              rw [norm_mul, norm_mul, Complex.norm_conj]
  refine hle_norm.trans ?_
  -- Cauchy–Schwarz on `Y × Y`!
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Y × Y))
    (fun q => ‖G q.1 q.2‖) (fun q => ‖v q.1‖ * ‖v q.2‖)
  have hsum1 : (∑ q : Y × Y, ‖G q.1 q.2‖ ^ 2) = schatten4Sum E := by
    rw [Fintype.sum_prod_type]; rfl
  have hsum2 : (∑ q : Y × Y, (‖v q.1‖ * ‖v q.2‖) ^ 2) = (∑ y : Y, ‖v y‖ ^ 2) ^ 2 := by
    rw [Fintype.sum_prod_type, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y₂ _ => by ring
  have hsum_lhs : (∑ q : Y × Y, ‖G q.1 q.2‖ * (‖v q.1‖ * ‖v q.2‖)) =
      ∑ y₁ : Y, ∑ y₂ : Y, ‖G y₁ y₂‖ * (‖v y₁‖ * ‖v y₂‖) := Fintype.sum_prod_type _
  rw [hsum1, hsum2, hsum_lhs] at hcs
  have hBsq : ((schatten4Sum E) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt (schatten4Sum E) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hS_nn]
    congr 1; norm_num
  rw [hBsq]
  have hrhs_nn : 0 ≤ Real.sqrt (schatten4Sum E) * ∑ y : Y, ‖v y‖ ^ 2 :=
    mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  apply le_of_sq_le_sq _ hrhs_nn
  rw [mul_pow, Real.sq_sqrt hS_nn]
  exact hcs

/-- Elementary `ℓ²` Minkowski triangle inequality for finite sums of complex vectors. -/
private theorem sqrt_sum_norm_sum_le {ι X : Type*} [Fintype X]
    (s : Finset ι) (f : ι → X → ℂ) :
    Real.sqrt (∑ x : X, ‖∑ i ∈ s, f i x‖ ^ 2) ≤
      ∑ i ∈ s, Real.sqrt (∑ x : X, ‖f i x‖ ^ 2) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    have h2 : ∀ g h : X → ℂ,
        Real.sqrt (∑ x : X, ‖g x + h x‖ ^ 2) ≤
          Real.sqrt (∑ x : X, ‖g x‖ ^ 2) + Real.sqrt (∑ x : X, ‖h x‖ ^ 2) := fun g h => by
      have hg_nn : 0 ≤ ∑ x : X, ‖g x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hh_nn : 0 ≤ ∑ x : X, ‖h x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      apply le_of_sq_le_sq _ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), add_sq,
        Real.sq_sqrt hg_nn, Real.sq_sqrt hh_nn]
      have hpt : (∑ x : X, ‖g x + h x‖ ^ 2) ≤
          (∑ x : X, ‖g x‖ ^ 2) + 2 * (∑ x : X, ‖g x‖ * ‖h x‖) + (∑ x : X, ‖h x‖ ^ 2) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun x _ => ?_
        have htri : ‖g x + h x‖ ≤ ‖g x‖ + ‖h x‖ := norm_add_le _ _
        nlinarith [norm_nonneg (g x + h x), norm_nonneg (g x), norm_nonneg (h x)]
      have hcs : ∑ x : X, ‖g x‖ * ‖h x‖ ≤
          Real.sqrt (∑ x : X, ‖g x‖ ^ 2) * Real.sqrt (∑ x : X, ‖h x‖ ^ 2) := by
        apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        rw [mul_pow, Real.sq_sqrt hg_nn, Real.sq_sqrt hh_nn]
        exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => ‖g x‖) (fun x => ‖h x‖)
      linarith
    have hstep := h2 (f a) (fun x => ∑ i ∈ t, f i x)
    simp_rw [Finset.sum_insert ha]
    linarith

/-- Operator-norm triangle inequality: if `(M x y : ℂ) = ∑ γ ∈ s, c γ * E γ x y` with
`HasComplexOpNormLe (E γ) (B γ)`, then `HasOpNormLe M (∑ γ ∈ s, ‖c γ‖ * B γ)`. -/
theorem hasOpNormLe_of_complex_linear_comb {ι X Y : Type*} [Fintype X] [Fintype Y]
    (s : Finset ι) (M : Matrix X Y ℝ) (c : ι → ℂ) (E : ι → Matrix X Y ℂ) (B : ι → ℝ)
    (hM : ∀ x y, (M x y : ℂ) = ∑ γ ∈ s, c γ * E γ x y)
    (hE : ∀ γ ∈ s, HasComplexOpNormLe (E γ) (B γ)) :
    HasOpNormLe M (∑ γ ∈ s, ‖c γ‖ * B γ) := by
  have hB_nn : 0 ≤ ∑ γ ∈ s, ‖c γ‖ * B γ :=
    Finset.sum_nonneg fun γ hγ => mul_nonneg (norm_nonneg _) (hE γ hγ).1
  refine ⟨hB_nn, fun v => ?_⟩
  let vC : Y → ℂ := fun y => (v y : ℂ)
  have hv_norm : (∑ y : Y, ‖vC y‖ ^ 2) = ∑ y : Y, v y ^ 2 := by
    refine Finset.sum_congr rfl fun y _ => by simp [vC, Complex.norm_real]
  have hlhs_eq : (∑ x : X, (∑ y : Y, M x y * v y) ^ 2) =
      ∑ x : X, ‖∑ γ ∈ s, c γ * (∑ y : Y, E γ x y * vC y)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have hsum : ((∑ y : Y, M x y * v y : ℝ) : ℂ) =
        ∑ γ ∈ s, c γ * (∑ y : Y, E γ x y * vC y) := by
      rw [Complex.ofReal_sum]
      calc ∑ y : Y, ((M x y * v y : ℝ) : ℂ)
          = ∑ y : Y, (∑ γ ∈ s, c γ * E γ x y) * vC y := by
              refine Finset.sum_congr rfl fun y _ => by rw [Complex.ofReal_mul, hM x y]
        _ = ∑ y : Y, ∑ γ ∈ s, c γ * (E γ x y * vC y) := by
              refine Finset.sum_congr rfl fun y _ => by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun γ _ => by ring
        _ = ∑ γ ∈ s, ∑ y : Y, c γ * (E γ x y * vC y) := Finset.sum_comm
        _ = ∑ γ ∈ s, c γ * (∑ y : Y, E γ x y * vC y) := by
              refine Finset.sum_congr rfl fun γ _ => (Finset.mul_sum _ _ _).symm
    have hnorm : ‖((∑ y : Y, M x y * v y : ℝ) : ℂ)‖ = |∑ y : Y, M x y * v y| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [← sq_abs, ← hnorm, hsum]
  rw [hlhs_eq]
  have htri : Real.sqrt (∑ x : X, ‖∑ γ ∈ s, c γ * (∑ y : Y, E γ x y * vC y)‖ ^ 2) ≤
      (∑ γ ∈ s, ‖c γ‖ * B γ) * Real.sqrt (∑ y : Y, v y ^ 2) := by
    calc Real.sqrt (∑ x : X, ‖∑ γ ∈ s, c γ * (∑ y : Y, E γ x y * vC y)‖ ^ 2)
        ≤ ∑ γ ∈ s, Real.sqrt (∑ x : X, ‖c γ * (∑ y : Y, E γ x y * vC y)‖ ^ 2) :=
          sqrt_sum_norm_sum_le s (fun γ x => c γ * (∑ y : Y, E γ x y * vC y))
      _ ≤ ∑ γ ∈ s, (‖c γ‖ * B γ) * Real.sqrt (∑ y : Y, v y ^ 2) := by
          refine Finset.sum_le_sum fun γ hγ => ?_
          have hpull : (∑ x : X, ‖c γ * (∑ y : Y, E γ x y * vC y)‖ ^ 2) =
              ‖c γ‖ ^ 2 * (∑ x : X, ‖∑ y : Y, E γ x y * vC y‖ ^ 2) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by rw [norm_mul, mul_pow]
          rw [hpull, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
          have hEγ := (hE γ hγ).2 vC
          rw [hv_norm] at hEγ
          have hsq : Real.sqrt (∑ x : X, ‖∑ y : Y, E γ x y * vC y‖ ^ 2) ≤
              B γ * Real.sqrt (∑ y : Y, v y ^ 2) := by
            apply le_of_sq_le_sq _ (mul_nonneg (hE γ hγ).1 (Real.sqrt_nonneg _))
            rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), mul_pow,
              Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
            exact hEγ
          have := mul_le_mul_of_nonneg_left hsq (norm_nonneg (c γ))
          linarith
      _ = (∑ γ ∈ s, ‖c γ‖ * B γ) * Real.sqrt (∑ y : Y, v y ^ 2) := (Finset.sum_mul _ _ _).symm
  have hsq_all := pow_le_pow_left₀ (Real.sqrt_nonneg _) htri 2
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), mul_pow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq_all
  exact hsq_all

/-- Fourth-power Hölder / double Cauchy–Schwarz average inequality:
`((1/m) ∑_{i ∈ s} a_i^{1/4}) ≤ ((1/m) ∑_{i ∈ s} a_i)^{1/4}` for nonneg `a_i`. -/
theorem avg_rpow_quarter_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∑ i ∈ s, (a i) ^ ((1 : ℝ) / 4)) / (s.card : ℝ) ≤
      ((∑ i ∈ s, a i) / (s.card : ℝ)) ^ ((1 : ℝ) / 4) := by
  have hm_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have h1 : (∑ i ∈ s, (a i) ^ ((1 : ℝ) / 4)) ^ 2 ≤
      (s.card : ℝ) * ∑ i ∈ s, (a i) ^ ((1 : ℝ) / 2) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => (a i) ^ ((1 : ℝ) / 4))
    have hlhs : (∑ i ∈ s, (1 : ℝ) * (a i) ^ ((1 : ℝ) / 4)) = ∑ i ∈ s, (a i) ^ ((1 : ℝ) / 4) := by
      simp
    have h1s : (∑ _i ∈ s, (1 : ℝ) ^ 2) = (s.card : ℝ) := by simp
    have hsq : ∀ i ∈ s, ((a i) ^ ((1 : ℝ) / 4)) ^ 2 = (a i) ^ ((1 : ℝ) / 2) := fun i hi => by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (ha i hi)]; congr 1; norm_num
    rw [hlhs, h1s, Finset.sum_congr rfl hsq] at hcs
    exact hcs
  have h2 : (∑ i ∈ s, (a i) ^ ((1 : ℝ) / 2)) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, a i := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => (a i) ^ ((1 : ℝ) / 2))
    have hlhs : (∑ i ∈ s, (1 : ℝ) * (a i) ^ ((1 : ℝ) / 2)) = ∑ i ∈ s, (a i) ^ ((1 : ℝ) / 2) := by
      simp
    have h1s : (∑ _i ∈ s, (1 : ℝ) ^ 2) = (s.card : ℝ) := by simp
    have hsq : ∀ i ∈ s, ((a i) ^ ((1 : ℝ) / 2)) ^ 2 = a i := fun i hi => by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (ha i hi)]
      norm_num
    rw [hlhs, h1s, Finset.sum_congr rfl hsq] at hcs
    exact hcs
  have h4 : ((∑ i ∈ s, (a i) ^ ((1 : ℝ) / 4)) / (s.card : ℝ)) ^ 4 ≤
      (∑ i ∈ s, a i) / (s.card : ℝ) := by
    have hsum1_nn : 0 ≤ ∑ i ∈ s, (a i) ^ ((1 : ℝ) / 4) :=
      Finset.sum_nonneg fun i hi => Real.rpow_nonneg (ha i hi) _
    have hsq1 : (∑ i ∈ s, (a i) ^ ((1 : ℝ) / 4)) ^ 4 ≤
        (s.card : ℝ) ^ 2 * (∑ i ∈ s, (a i) ^ ((1 : ℝ) / 2)) ^ 2 := by
      have h1sq := pow_le_pow_left₀ (sq_nonneg _) h1 2
      have h4eq : ((∑ i ∈ s, (a i) ^ ((1 : ℝ) / 4)) ^ 2) ^ 2 =
          (∑ i ∈ s, (a i) ^ ((1 : ℝ) / 4)) ^ 4 := by ring
      rw [h4eq, mul_pow] at h1sq
      exact h1sq
    have hmul2 : (s.card : ℝ) ^ 2 * (∑ i ∈ s, (a i) ^ ((1 : ℝ) / 2)) ^ 2 ≤
        (s.card : ℝ) ^ 3 * ∑ i ∈ s, a i := by
      have := mul_le_mul_of_nonneg_left h2 (sq_nonneg (s.card : ℝ))
      linarith
    rw [div_pow, div_le_div_iff₀ (by positivity) hm_pos]
    have htot := hsq1.trans hmul2
    nlinarith
  have hlhs_nn : 0 ≤ (∑ i ∈ s, (a i) ^ ((1 : ℝ) / 4)) / (s.card : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun i hi => Real.rpow_nonneg (ha i hi) _) hm_pos.le
  have hrpow := Real.rpow_le_rpow (pow_nonneg hlhs_nn 4) h4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hlhs_nn] at hrpow
  norm_num at hrpow
  exact hrpow

/-- Markov `≥ 50%` selection lemma: if `∑ x ∈ s, f x ≤ M * s.card` for nonneg `f`, then
at least `s.card / 2` elements of `s` satisfy `f x ≤ 2 * M`. -/
theorem markov_half_card_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ) (hf : ∀ x ∈ s, 0 ≤ f x) {M : ℝ} (hM : 0 ≤ M)
    (havg : ∑ x ∈ s, f x ≤ M * (s.card : ℝ)) :
    s.card / 2 ≤ (s.filter fun x => f x ≤ 2 * M).card := by
  classical
  set good := s.filter fun x => f x ≤ 2 * M
  set bad := s.filter fun x => ¬ f x ≤ 2 * M
  have hpart : good.card + bad.card = s.card := Finset.card_filter_add_card_filter_not _
  by_cases hM0 : M = 0
  · subst hM0
    have hbad0 : bad.card = 0 := by
      by_contra hne
      have hne' : bad.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
      rcases hne' with ⟨x₀, hx₀⟩
      have hx₀_s : x₀ ∈ s := (Finset.mem_filter.mp hx₀).1
      have hx₀_gt : 0 < f x₀ := by linarith [(Finset.mem_filter.mp hx₀).2]
      have hle : f x₀ ≤ ∑ x ∈ s, f x := Finset.single_le_sum hf hx₀_s
      linarith
    omega
  · have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
    by_contra hlt
    have hbad_gt : s.card < 2 * bad.card := by omega
    have hbad_pos : 0 < bad.card := by omega
    have hsum_bad : (2 * M) * (bad.card : ℝ) < ∑ x ∈ bad, f x := by
      have hlt_each : ∀ x ∈ bad, 2 * M < f x := fun x hx =>
        lt_of_not_ge (Finset.mem_filter.mp hx).2
      have hstrict := Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hbad_pos) hlt_each
      simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using hstrict
    have hbad_le : ∑ x ∈ bad, f x ≤ ∑ x ∈ s, f x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun x hx _ => hf x hx)
    have hcard_R : (s.card : ℝ) < 2 * (bad.card : ℝ) := by exact_mod_cast hbad_gt
    nlinarith

/-! ### 4C. General Short Weierstrass Valid-Set Definition & Bézout–Schatten-4 Master Theorem -/

/-- Predicate characterizing valid even-`y` bit-split coordinates `(u, v)`. -/
def swValidPred {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    (G : (swAffCurve p a b).Point) (a_bits b_bits hi : ℕ)
    (q : Fin (2 ^ a_bits) × Fin (2 ^ b_bits)) : Prop :=
  q.1.val + 2 ^ a_bits * q.2.val + 2 ^ (a_bits + b_bits) * hi < p ∧
  ∃ k ∈ Finset.Icc 1 (n - 1), (swPtY G k).val % 2 = 0 ∧
    swPtX G k = ((q.1.val + 2 ^ a_bits * q.2.val + 2 ^ (a_bits + b_bits) * hi : ℕ) : ZMod p)

open Classical in
/-- Valid even-`y` bit-split coordinate set `V ⊆ Fin (2^a_bits) × Fin (2^b_bits)` for a short
Weierstrass generator `G` (`addOrderOf G = n`). -/
noncomputable def swValidSet {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    (G : (swAffCurve p a b).Point) (a_bits b_bits hi : ℕ) :
    Finset (Fin (2 ^ a_bits) × Fin (2 ^ b_bits)) :=
  Finset.univ.filter (swValidPred (n := n) G a_bits b_bits hi)

open Classical in
@[simp] theorem mem_swValidSet {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    {G : (swAffCurve p a b).Point} {a_bits b_bits hi : ℕ}
    {q : Fin (2 ^ a_bits) × Fin (2 ^ b_bits)} :
    q ∈ swValidSet (n := n) G a_bits b_bits hi ↔
      q.1.val + 2 ^ a_bits * q.2.val + 2 ^ (a_bits + b_bits) * hi < p ∧
      ∃ k ∈ Finset.Icc 1 (n - 1), (swPtY G k).val % 2 = 0 ∧
        swPtX G k = ((q.1.val + 2 ^ a_bits * q.2.val + 2 ^ (a_bits + b_bits) * hi : ℕ) : ZMod p) := by
  unfold swValidSet
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

open Classical in
/-- Unique even-`y` discrete logarithm `k ∈ ZMod n` of an `x`-coordinate (returns `0` if invalid). -/
noncomputable def swEvenYDlog {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    (G : (swAffCurve p a b).Point) (xNat : ℕ) : ZMod n :=
  if h : xNat < p ∧ ∃ k ∈ Finset.Icc 1 (n - 1), (swPtY G k).val % 2 = 0 ∧
      swPtX G k = (xNat : ZMod p)
  then ((Classical.choose h.2 : ℕ) : ZMod n)
  else 0

theorem swEvenYDlog_spec {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} {G : (swAffCurve p a b).Point}
    (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    {xNat : ℕ} (hx_lt : xNat < p)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) (hev : (swPtY G k).val % 2 = 0)
    (hx : swPtX G k = (xNat : ZMod p)) :
    swEvenYDlog (n := n) G xNat = (k : ZMod n) := by
  have hex : xNat < p ∧ ∃ k' ∈ Finset.Icc 1 (n - 1), (swPtY G k').val % 2 = 0 ∧
      swPtX G k' = (xNat : ZMod p) :=
    ⟨hx_lt, k, Finset.mem_Icc.mpr ⟨hk1, by omega⟩, hev, hx⟩
  simp only [swEvenYDlog, dite_eq_left hex]
  have hch := Classical.choose_spec hex.2
  have hinj := (sw_evenY_card_and_inj hp5 hn_prime hn3 hord).1
  have hmem1 : Classical.choose hex.2 ∈
      (Finset.Icc 1 (n - 1)).filter fun m => (swPtY G m).val % 2 = 0 :=
    Finset.mem_filter.mpr ⟨hch.1, hch.2.1⟩
  have hmem2 : k ∈ (Finset.Icc 1 (n - 1)).filter fun m => (swPtY G m).val % 2 = 0 :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, by omega⟩, hev⟩
  have heq : Classical.choose hex.2 = k := hinj hmem1 hmem2 (hch.2.2.trans hx.symm)
  rw [heq]

/-- Target Boolean function `lsb_{G_α}(xNat)` at rotated generator `G_α = α⁻¹ • G`
(since `k • G = (α * k) • (α⁻¹ • G)`, the discrete log w.r.t. `G_α` is `α * k (mod n)`!). -/
noncomputable def swLsbAtGen {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    (G : (swAffCurve p a b).Point) (α : ZMod n) (xNat : ℕ) : Bool :=
  decide ((α * swEvenYDlog (n := n) G xNat).val % 2 = 1)

/-- Valid-only `±1/0` LSB sign matrix `M_V(α)` on `Fin (2^a_bits) × Fin (2^b_bits)` at rotated
generator `G_α = α⁻¹ • G`. -/
noncomputable def swValidLsbMatrix {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    (G : (swAffCurve p a b).Point) (a_bits b_bits hi : ℕ) (α : ZMod n) :
    Matrix (Fin (2 ^ a_bits)) (Fin (2 ^ b_bits)) ℝ :=
  partialSignMatrix (swValidSet (n := n) G a_bits b_bits hi)
    (fun u v => swLsbAtGen (n := n) G α (u.val + 2 ^ a_bits * v.val + 2 ^ (a_bits + b_bits) * hi))

/-- When `p ≤ 2^(a_bits + b_bits)` and `hi = 0`, ALL `(n - 1) / 2` even-`y` curve points lie in
`swValidSet G a_bits b_bits 0`, so `(swValidSet G a_bits b_bits 0).card = (n - 1) / 2`! -/
theorem swValidSet_full_card {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} {G : (swAffCurve p a b).Point}
    (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    {a_bits b_bits : ℕ} (hp_le : p ≤ 2 ^ (a_bits + b_bits)) :
    (swValidSet (n := n) G a_bits b_bits 0).card = (n - 1) / 2 := by
  classical
  set E := (Finset.Icc 1 (n - 1)).filter fun k => (swPtY G k).val % 2 = 0
  obtain ⟨hinj, hEcard⟩ := sw_evenY_card_and_inj hp5 hn_prime hn3 hord
  rw [← hEcard]
  have hpow : 2 ^ (a_bits + b_bits) = 2 ^ a_bits * 2 ^ b_bits := pow_add 2 a_bits b_bits
  have h2a_pos : 0 < 2 ^ a_bits := Nat.two_pow_pos a_bits
  refine Finset.card_bij
    (fun q hq => Classical.choose (mem_swValidSet.mp hq).2) ?_ ?_ ?_
  · intro q hq
    have hch := Classical.choose_spec (mem_swValidSet.mp hq).2
    exact Finset.mem_filter.mpr ⟨hch.1, hch.2.1⟩
  · intro q₁ hq₁ q₂ hq₂ hkeq
    have hf₁ := (mem_swValidSet.mp hq₁)
    have hf₂ := (mem_swValidSet.mp hq₂)
    have hc₁ := Classical.choose_spec hf₁.2
    have hc₂ := Classical.choose_spec hf₂.2
    rw [hkeq] at hc₁
    have hmod_eq : ((q₁.1.val + 2 ^ a_bits * q₁.2.val : ℕ) : ZMod p) =
        ((q₂.1.val + 2 ^ a_bits * q₂.2.val : ℕ) : ZMod p) := by
      have h1 := hc₁.2.2; have h2 := hc₂.2.2
      simp only [mul_zero, add_zero] at h1 h2
      exact h1.symm.trans h2
    have hlt₁ : q₁.1.val + 2 ^ a_bits * q₁.2.val < p := by simpa using hf₁.1
    have hlt₂ : q₂.1.val + 2 ^ a_bits * q₂.2.val < p := by simpa using hf₂.1
    have hnat_eq : q₁.1.val + 2 ^ a_bits * q₁.2.val = q₂.1.val + 2 ^ a_bits * q₂.2.val := by
      have hv := congrArg ZMod.val hmod_eq
      rwa [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hv
    have hu_eq : q₁.1.val = q₂.1.val := by
      have h1 := congrArg (· % 2 ^ a_bits) hnat_eq
      rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt q₁.1.isLt, Nat.mod_eq_of_lt q₂.1.isLt] at h1
    have hv_eq : q₁.2.val = q₂.2.val := by
      have : 2 ^ a_bits * q₁.2.val = 2 ^ a_bits * q₂.2.val := by omega
      exact Nat.eq_of_mul_eq_mul_left h2a_pos this
    exact Prod.ext (Fin.ext hu_eq) (Fin.ext hv_eq)
  · intro k hk
    have hkf := Finset.mem_filter.mp hk
    set x := (swPtX G k).val
    have hx_lt_p : x < p := ZMod.val_lt _
    have hx_lt_pow : x < 2 ^ a_bits * 2 ^ b_bits := lt_of_lt_of_le hx_lt_p (hpow ▸ hp_le)
    let u : Fin (2 ^ a_bits) := ⟨x % 2 ^ a_bits, Nat.mod_lt x h2a_pos⟩
    let v : Fin (2 ^ b_bits) := ⟨x / 2 ^ a_bits, Nat.div_lt_of_lt_mul (by linarith)⟩
    have huv : u.val + 2 ^ a_bits * v.val = x := Nat.mod_add_div x (2 ^ a_bits)
    have hq_mem : (u, v) ∈ swValidSet (n := n) G a_bits b_bits 0 := by
      rw [mem_swValidSet]
      refine ⟨by simpa [huv] using hx_lt_p, k, hkf.1, hkf.2, ?_⟩
      simp only [mul_zero, add_zero, huv, x, ZMod.natCast_zmod_val]
    refine ⟨(u, v), hq_mem, ?_⟩
    have hch := Classical.choose_spec (mem_swValidSet.mp hq_mem).2
    have hmem_ch : Classical.choose (mem_swValidSet.mp hq_mem).2 ∈ E :=
      Finset.mem_filter.mpr ⟨hch.1, hch.2.1⟩
    apply hinj hmem_ch hk
    simpa [huv, x, ZMod.natCast_zmod_val] using hch.2.2

open Classical in
/-- **Theorem 2A — General Short Weierstrass Bézout–Schatten-4 Generator-Averaged Operator Norm
(ZERO Stepanov–Weil Required!):**
For ANY nonsingular short Weierstrass curve `y² = x³ + a x + b` (`p ≥ 5` prime), ANY prime-order
generator `G` (`addOrderOf G = n > 3`), ANY bit-split `(a_bits, b_bits, hi)`, and ANY uniform
column-degree ceiling `D_col : ℝ` on `V := swValidSet G a_bits b_bits hi` (taking `D_col = 2^a_bits`
requires ZERO Weil!):
1. There exists `B_op : ZMod n → ℝ` with `HasOpNormLe (swValidLsbMatrix G a_bits b_bits hi α) (B_op α)`
   for EVERY `α ≠ 0`, whose average over ALL `n - 1` nonzero generators satisfies
   `(1 / (n - 1)) ∑_{α ≠ 0} B_op α ≤ B_avg`;
2. By Markov, for **at least `(n - 1) / 2` (`≥ 50%`) of ALL generators `α ∈ (ZMod n)*`**,
   `HasOpNormLe (swValidLsbMatrix G a_bits b_bits hi α) (2 * B_avg)`! -/
theorem generator_avg_lsb_opNorm_le {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} {G : (swAffCurve p a b).Point}
    [Fact n.Prime] (hn3 : 3 < n) (hord : addOrderOf G = n)
    (a_bits b_bits hi : ℕ) (D_col : ℝ) (hD_nn : 0 ≤ D_col)
    (hcol : ∀ v : Fin (2 ^ b_bits),
      (((swValidSet (n := n) G a_bits b_bits hi).filter fun q => q.2 = v).card : ℝ) ≤ D_col) :
    let V := swValidSet (n := n) G a_bits b_bits hi
    let B_avg : ℝ :=
      ((2 / Real.pi) * (Real.log (n : ℝ) + 2)) *
        (((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * (V.card : ℝ) *
          (D_col + 4 * ((2 ^ b_bits - 1 : ℕ) : ℝ))) ^ ((1 : ℝ) / 4)
    (∃ B_op : ZMod n → ℝ,
      (∀ α ∈ Finset.univ.erase (0 : ZMod n),
        HasOpNormLe (swValidLsbMatrix (n := n) G a_bits b_bits hi α) (B_op α)) ∧
      (∑ α ∈ Finset.univ.erase (0 : ZMod n), B_op α) / ((n - 1 : ℕ) : ℝ) ≤ B_avg) ∧
    (n - 1) / 2 ≤ ((Finset.univ.erase (0 : ZMod n)).filter fun α =>
      HasOpNormLe (swValidLsbMatrix (n := n) G a_bits b_bits hi α) (2 * B_avg)).card := by
  extract_lets V B_avg
  have hn_prime : Nat.Prime n := Fact.out
  have hn_odd : Odd n := by
    rcases hn_prime.eq_two_or_odd with h2 | ho
    · omega
    · exact Nat.odd_iff.mpr ho
  let X := 2 ^ a_bits
  let Y := 2 ^ b_bits
  let xNat : Fin X → Fin Y → ℕ := fun u v => u.val + X * v.val + 2 ^ (a_bits + b_bits) * hi
  let kMap : Fin X → Fin Y → ZMod n := fun u v => swEvenYDlog (n := n) G (xNat u v)
  let E : ZMod n → Matrix (Fin X) (Fin Y) ℂ := fun β =>
    Matrix.of fun u v => if (u, v) ∈ V then (ZMod.stdAddChar (β * kMap u v) : ℂ) else 0
  let B_op : ZMod n → ℝ := fun α =>
    ∑ γ ∈ Finset.univ.erase (0 : ZMod n),
      ‖lsbPhiHat n γ‖ * (schatten4Sum (E (α * γ))) ^ ((1 : ℝ) / 4)
  -- Step 1: For every `α ≠ 0`, `swValidLsbMatrix G α` expands as `∑_{γ ≠ 0} lsbPhiHat γ • E (α * γ)`.
  have hOp_each : ∀ α ∈ Finset.univ.erase (0 : ZMod n),
      HasOpNormLe (swValidLsbMatrix (n := n) G a_bits b_bits hi α) (B_op α) := by
    intro α hα
    have hα_ne : α ≠ 0 := (Finset.mem_erase.mp hα).1
    refine hasOpNormLe_of_complex_linear_comb (Finset.univ.erase (0 : ZMod n))
      (swValidLsbMatrix (n := n) G a_bits b_bits hi α)
      (lsbPhiHat n) (fun γ => E (α * γ)) (fun γ => (schatten4Sum (E (α * γ))) ^ ((1 : ℝ) / 4))
      ?_ (fun γ _ => hasComplexOpNormLe_of_schatten4 (E (α * γ)))
    intro u v
    unfold swValidLsbMatrix partialSignMatrix
    simp only [Matrix.of_apply]
    by_cases huv : (u, v) ∈ V
    · have huv' : (u, v) ∈ swValidSet (n := n) G a_bits b_bits hi := huv
      simp only [huv, huv', ↓reduceIte, E, Matrix.of_apply]
      -- Show `kMap u v ≠ 0`, so `α * kMap u v ≠ 0` and `lsbPhi n (α * kMap u v) = boolSign (swLsbAtGen ...)`.
      have hmem := (mem_swValidSet.mp huv)
      obtain ⟨k, hk_icc, hev, hxk⟩ := hmem.2
      have hki := Finset.mem_Icc.mp hk_icc
      have hk_eq : kMap u v = (k : ZMod n) :=
        swEvenYDlog_spec hp5 hn_prime hn3 hord hmem.1 hki.1 (by omega) hev hxk
      have hk_ne : kMap u v ≠ 0 := by
        rw [hk_eq]
        intro h0
        have hdvd : n ∣ k := (ZMod.natCast_eq_zero_iff k n).mp h0
        have := Nat.le_of_dvd (by omega) hdvd; omega
      have hαk_ne : α * kMap u v ≠ 0 := mul_ne_zero hα_ne hk_ne
      have hphi_eq : (boolSign (swLsbAtGen (n := n) G α (xNat u v)) : ℝ) =
          lsbPhi n (α * kMap u v) := by
        simp [lsbPhi, hαk_ne, swLsbAtGen, kMap]
      rw [hphi_eq, lsbPhi_fourier_inversion hn_odd (α * kMap u v)]
      refine Finset.sum_congr rfl fun γ _ => ?_
      congr 2; ring
    · simp only [huv, ↓reduceIte, E, Matrix.of_apply, mul_zero, Finset.sum_const_zero]
      dsimp only [V] at huv
      simp only [huv, ↓reduceIte, Complex.ofReal_zero]
  -- Step 2: Exact Bézout quadruple bound on `∑_{β : ZMod n} schatten4Sum (E β)`.
  set S_nz : Finset (ZMod n) := Finset.univ.erase (0 : ZMod n)
  have hSnz_card : S_nz.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hS4_sum_le : ∑ β ∈ S_nz, schatten4Sum (E β) ≤
      (n : ℝ) * ((V.card : ℝ) * (D_col + 4 * ((Y - 1 : ℕ) : ℝ))) := by
    have hle_all : ∑ β ∈ S_nz, schatten4Sum (E β) ≤ ∑ β : ZMod n, schatten4Sum (E β) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun β _ _ => schatten4Sum_nonneg (E β))
    refine hle_all.trans ?_
    -- Expand `∑_{β : ZMod n} schatten4Sum (E β)` via character orthogonality!
    have hexpand : (∑ β : ZMod n, schatten4Sum (E β) : ℝ) =
        (n : ℝ) * (((Finset.univ : Finset ((Fin X × Fin Y) × (Fin X × Fin Y))).filter fun q =>
          (q.1.1, q.1.2) ∈ V ∧ (q.1.1, q.2.2) ∈ V ∧ (q.2.1, q.1.2) ∈ V ∧ (q.2.1, q.2.2) ∈ V ∧
          kMap q.1.1 q.2.2 - kMap q.1.1 q.1.2 + kMap q.2.1 q.1.2 - kMap q.2.1 q.2.2 = 0).card : ℝ) := by
      have hC : (↑(∑ β : ZMod n, schatten4Sum (E β)) : ℂ) =
          (n : ℂ) * (((Finset.univ : Finset ((Fin X × Fin Y) × (Fin X × Fin Y))).filter fun q =>
            (q.1.1, q.1.2) ∈ V ∧ (q.1.1, q.2.2) ∈ V ∧ (q.2.1, q.1.2) ∈ V ∧ (q.2.1, q.2.2) ∈ V ∧
            kMap q.1.1 q.2.2 - kMap q.1.1 q.1.2 + kMap q.2.1 q.1.2 - kMap q.2.1 q.2.2 = 0).card : ℂ) := by
        rw [Complex.ofReal_sum]
        have hterm : ∀ β : ZMod n, (↑(schatten4Sum (E β)) : ℂ) =
            ∑ q : (Fin X × Fin Y) × (Fin X × Fin Y),
              if (q.1.1, q.1.2) ∈ V ∧ (q.1.1, q.2.2) ∈ V ∧ (q.2.1, q.1.2) ∈ V ∧ (q.2.1, q.2.2) ∈ V
              then (ZMod.stdAddChar (β * (kMap q.1.1 q.2.2 - kMap q.1.1 q.1.2 +
                kMap q.2.1 q.1.2 - kMap q.2.1 q.2.2)) : ℂ)
              else 0 := fun β => by
          unfold schatten4Sum
          rw [Complex.ofReal_sum]
          calc ∑ v₁ : Fin Y, (↑(∑ v₂ : Fin Y, ‖∑ u : Fin X, starRingEnd ℂ (E β u v₁) * E β u v₂‖ ^ 2) : ℂ)
              = ∑ v₁ : Fin Y, ∑ v₂ : Fin Y,
                  (∑ u₁ : Fin X, starRingEnd ℂ (E β u₁ v₁) * E β u₁ v₂) *
                  starRingEnd ℂ (∑ u₂ : Fin X, starRingEnd ℂ (E β u₂ v₁) * E β u₂ v₂) := by
                    refine Finset.sum_congr rfl fun v₁ _ => ?_
                    rw [Complex.ofReal_sum]
                    refine Finset.sum_congr rfl fun v₂ _ => by
                      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
            _ = ∑ v₁ : Fin Y, ∑ v₂ : Fin Y, ∑ u₁ : Fin X, ∑ u₂ : Fin X,
                  if (u₁, v₁) ∈ V ∧ (u₁, v₂) ∈ V ∧ (u₂, v₁) ∈ V ∧ (u₂, v₂) ∈ V
                  then (ZMod.stdAddChar (β * (kMap u₁ v₂ - kMap u₁ v₁ +
                    kMap u₂ v₁ - kMap u₂ v₂)) : ℂ)
                  else 0 := by
                    refine Finset.sum_congr rfl fun v₁ _ => Finset.sum_congr rfl fun v₂ _ => ?_
                    rw [map_sum, Finset.sum_mul]
                    refine Finset.sum_congr rfl fun u₁ _ => ?_
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun u₂ _ => ?_
                    simp only [E, Matrix.of_apply, map_mul, starRingEnd_self_apply]
                    by_cases h1 : (u₁, v₁) ∈ V <;> by_cases h2 : (u₁, v₂) ∈ V <;>
                      by_cases h3 : (u₂, v₁) ∈ V <;> by_cases h4 : (u₂, v₂) ∈ V
                    · simp only [h1, h2, h3, h4, ↓reduceIte, and_self]
                      have hconj : ∀ z : ZMod n, starRingEnd ℂ (ZMod.stdAddChar z : ℂ) =
                          (ZMod.stdAddChar (-z) : ℂ) := fun z => by
                        rw [← AddChar.inv_apply_eq_conj, AddChar.map_neg_eq_inv]
                      rw [hconj, hconj]
                      calc (ZMod.stdAddChar (-(β * kMap u₁ v₁)) : ℂ) * (ZMod.stdAddChar (β * kMap u₁ v₂) : ℂ) *
                            ((ZMod.stdAddChar (β * kMap u₂ v₁) : ℂ) * (ZMod.stdAddChar (-(β * kMap u₂ v₂)) : ℂ))
                          = (ZMod.stdAddChar (-(β * kMap u₁ v₁) + β * kMap u₁ v₂ +
                              (β * kMap u₂ v₁ + -(β * kMap u₂ v₂))) : ℂ) := by
                            simp only [AddChar.map_add_eq_mul]
                        _ = (ZMod.stdAddChar (β * (kMap u₁ v₂ - kMap u₁ v₁ +
                              kMap u₂ v₁ - kMap u₂ v₂)) : ℂ) := by congr 1; ring
                    all_goals simp [h1, h2, h3, h4]
            _ = _ := by
                  have hlhs : (∑ v₁ : Fin Y, ∑ v₂ : Fin Y, ∑ u₁ : Fin X, ∑ u₂ : Fin X,
                      if (u₁, v₁) ∈ V ∧ (u₁, v₂) ∈ V ∧ (u₂, v₁) ∈ V ∧ (u₂, v₂) ∈ V
                      then (ZMod.stdAddChar (β * (kMap u₁ v₂ - kMap u₁ v₁ +
                        kMap u₂ v₁ - kMap u₂ v₂)) : ℂ) else 0) =
                      ∑ p : (Fin Y × Fin Y) × (Fin X × Fin X),
                        if (p.2.1, p.1.1) ∈ V ∧ (p.2.1, p.1.2) ∈ V ∧ (p.2.2, p.1.1) ∈ V ∧ (p.2.2, p.1.2) ∈ V
                        then (ZMod.stdAddChar (β * (kMap p.2.1 p.1.2 - kMap p.2.1 p.1.1 +
                          kMap p.2.2 p.1.1 - kMap p.2.2 p.1.2)) : ℂ) else 0 := by
                    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
                  rw [hlhs]
                  let e4 : (Fin Y × Fin Y) × (Fin X × Fin X) ≃ (Fin X × Fin Y) × (Fin X × Fin Y) :=
                    { toFun := fun p => ((p.2.1, p.1.1), (p.2.2, p.1.2))
                      invFun := fun q => ((q.1.2, q.2.2), (q.1.1, q.2.1))
                      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
                      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
                  exact Fintype.sum_equiv e4 _ _ fun _ => rfl
        simp_rw [hterm]
        rw [Finset.sum_comm]
        have hinner : ∀ q : (Fin X × Fin Y) × (Fin X × Fin Y),
            (∑ β : ZMod n,
              if (q.1.1, q.1.2) ∈ V ∧ (q.1.1, q.2.2) ∈ V ∧ (q.2.1, q.1.2) ∈ V ∧ (q.2.1, q.2.2) ∈ V
              then (ZMod.stdAddChar (β * (kMap q.1.1 q.2.2 - kMap q.1.1 q.1.2 +
                kMap q.2.1 q.1.2 - kMap q.2.1 q.2.2)) : ℂ)
              else 0) =
            if (q.1.1, q.1.2) ∈ V ∧ (q.1.1, q.2.2) ∈ V ∧ (q.2.1, q.1.2) ∈ V ∧ (q.2.1, q.2.2) ∈ V ∧
              kMap q.1.1 q.2.2 - kMap q.1.1 q.1.2 + kMap q.2.1 q.1.2 - kMap q.2.1 q.2.2 = 0
            then (n : ℂ) else 0 := fun q => by
          by_cases hV : (q.1.1, q.1.2) ∈ V ∧ (q.1.1, q.2.2) ∈ V ∧ (q.2.1, q.1.2) ∈ V ∧ (q.2.1, q.2.2) ∈ V
          · simp only [hV, ↓reduceIte, true_and]
            exact sum_stdAddChar_mul_right _
          · have hV' : ¬ ((q.1.1, q.1.2) ∈ V ∧ (q.1.1, q.2.2) ∈ V ∧ (q.2.1, q.1.2) ∈ V ∧ (q.2.1, q.2.2) ∈ V ∧
              kMap q.1.1 q.2.2 - kMap q.1.1 q.1.2 + kMap q.2.1 q.1.2 - kMap q.2.1 q.2.2 = 0) := fun h => hV ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
            rw [ite_eq_right hV']; simp only [hV, ↓reduceIte, Finset.sum_const_zero]
        simp_rw [hinner]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hre := congrArg Complex.re hC
      simpa using hre
    rw [hexpand]
    -- Count quadruples `Q` by splitting `v₂ = v₁` (diagonal `≤ |V| * D_col`) vs `v₂ ≠ v₁` (Bézout `≤ 4 * |V| * (Y - 1)`!).
    set Q := (Finset.univ : Finset ((Fin X × Fin Y) × (Fin X × Fin Y))).filter fun q =>
      (q.1.1, q.1.2) ∈ V ∧ (q.1.1, q.2.2) ∈ V ∧ (q.2.1, q.1.2) ∈ V ∧ (q.2.1, q.2.2) ∈ V ∧
      kMap q.1.1 q.2.2 - kMap q.1.1 q.1.2 + kMap q.2.1 q.1.2 - kMap q.2.1 q.2.2 = 0
    have hQ_le : (Q.card : ℝ) ≤ (V.card : ℝ) * (D_col + 4 * ((Y - 1 : ℕ) : ℝ)) := by
      -- Fiber `Q` over `q.1 = (u₁, v₁) ∈ V` and `v₂ : Fin Y`!
      have hfiber : Q.card =
          ∑ p₁ ∈ V, ∑ v₂ : Fin Y,
            (Finset.univ.filter fun u₂ : Fin X =>
              (p₁.1, v₂) ∈ V ∧ (u₂, p₁.2) ∈ V ∧ (u₂, v₂) ∈ V ∧
              kMap p₁.1 v₂ - kMap p₁.1 p₁.2 + kMap u₂ p₁.2 - kMap u₂ v₂ = 0).card := by
        have hbi : Q = V.biUnion fun p₁ => Finset.univ.biUnion fun v₂ : Fin Y =>
            (Finset.univ.filter fun u₂ : Fin X =>
              (p₁.1, v₂) ∈ V ∧ (u₂, p₁.2) ∈ V ∧ (u₂, v₂) ∈ V ∧
              kMap p₁.1 v₂ - kMap p₁.1 p₁.2 + kMap u₂ p₁.2 - kMap u₂ v₂ = 0).map
              ⟨fun u₂ => (p₁, (u₂, v₂)), fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).1⟩ := by
          ext ⟨⟨u₁, v₁⟩, ⟨u₂, v₂⟩⟩
          simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            Finset.mem_map]
          constructor
          · rintro ⟨h1, h2, h3, h4, h5⟩
            exact ⟨(u₁, v₁), h1, v₂, u₂, ⟨h2, h3, h4, h5⟩, rfl⟩
          · rintro ⟨p₁, hp₁, v₂', u₂', ⟨h2, h3, h4, h5⟩, heq⟩
            rcases Prod.mk.inj heq with ⟨rfl, h2'⟩
            rcases Prod.mk.inj h2' with ⟨rfl, rfl⟩
            exact ⟨hp₁, h2, h3, h4, h5⟩
        rw [hbi, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun p₁ _ => ?_
          rw [Finset.card_biUnion]
          · refine Finset.sum_congr rfl fun v₂ _ => Finset.card_map _
          · intro v₂ _ v₂' _ hne
            simp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro q h1 h2
            simp only [Finset.mem_map] at h1 h2
            rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, heq⟩
            exact hne (Prod.mk.inj (Prod.mk.inj heq).2).2.symm
        · intro p₁ _ p₁' _ hne
          simp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro q h1 h2
          simp only [Finset.mem_biUnion, Finset.mem_map] at h1 h2
          rcases h1 with ⟨_, _, _, _, rfl⟩; rcases h2 with ⟨_, _, _, _, heq⟩
          exact hne (Prod.mk.inj heq).1.symm
      rw [hfiber, Nat.cast_sum]
      calc ∑ p₁ ∈ V, ((∑ v₂ : Fin Y,
              (Finset.univ.filter fun u₂ : Fin X =>
                (p₁.1, v₂) ∈ V ∧ (u₂, p₁.2) ∈ V ∧ (u₂, v₂) ∈ V ∧
                kMap p₁.1 v₂ - kMap p₁.1 p₁.2 + kMap u₂ p₁.2 - kMap u₂ v₂ = 0).card : ℕ) : ℝ)
          ≤ ∑ _p₁ ∈ V, (D_col + 4 * ((Y - 1 : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum fun p₁ hp₁ => ?_
            rw [Nat.cast_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p₁.2)]
            have hdiag : ((Finset.univ.filter fun u₂ : Fin X =>
                (p₁.1, p₁.2) ∈ V ∧ (u₂, p₁.2) ∈ V ∧ (u₂, p₁.2) ∈ V ∧
                kMap p₁.1 p₁.2 - kMap p₁.1 p₁.2 + kMap u₂ p₁.2 - kMap u₂ p₁.2 = 0).card : ℝ) ≤ D_col := by
              have hsub : (Finset.univ.filter fun u₂ : Fin X =>
                  (p₁.1, p₁.2) ∈ V ∧ (u₂, p₁.2) ∈ V ∧ (u₂, p₁.2) ∈ V ∧
                  kMap p₁.1 p₁.2 - kMap p₁.1 p₁.2 + kMap u₂ p₁.2 - kMap u₂ p₁.2 = 0).card ≤
                  (V.filter fun q => q.2 = p₁.2).card := by
                refine Finset.card_le_card_of_injOn (fun u₂ => (u₂, p₁.2)) ?_ ?_
                · intro u₂ hu₂
                  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu₂ ⊢
                  exact ⟨hu₂.2.1, trivial⟩
                · intro u₂ _ u₂' _ h; exact (Prod.mk.inj h).1
              exact (Nat.cast_le.mpr hsub).trans (hcol p₁.2)
            have hoff : ∑ v₂ ∈ Finset.univ.erase p₁.2,
                ((Finset.univ.filter fun u₂ : Fin X =>
                  (p₁.1, v₂) ∈ V ∧ (u₂, p₁.2) ∈ V ∧ (u₂, v₂) ∈ V ∧
                  kMap p₁.1 v₂ - kMap p₁.1 p₁.2 + kMap u₂ p₁.2 - kMap u₂ v₂ = 0).card : ℝ) ≤
                4 * ((Y - 1 : ℕ) : ℝ) := by
              have hcard_er : (Finset.univ.erase p₁.2).card = Y - 1 := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
              calc _ ≤ ∑ _v₂ ∈ Finset.univ.erase p₁.2, (4 : ℝ) := by
                    refine Finset.sum_le_sum fun v₂ hv₂ => ?_
                    have hv_ne : v₂ ≠ p₁.2 := (Finset.mem_erase.mp hv₂).1
                    by_cases hp1v2 : (p₁.1, v₂) ∈ V
                    · -- Apply `weierstrass_x_shift_collision_le_four`!
                      have hmem1 := (mem_swValidSet.mp hp₁)
                      have hmem2 := (mem_swValidSet.mp hp1v2)
                      obtain ⟨k1, hk1_icc, hev1, hxk1⟩ := hmem1.2
                      obtain ⟨k2, hk2_icc, hev2, hxk2⟩ := hmem2.2
                      have hk1i := Finset.mem_Icc.mp hk1_icc
                      have hk2i := Finset.mem_Icc.mp hk2_icc
                      have hkm1 : kMap p₁.1 p₁.2 = (k1 : ZMod n) :=
                        swEvenYDlog_spec hp5 hn_prime hn3 hord hmem1.1 hk1i.1 (by omega) hev1 hxk1
                      have hkm2 : kMap p₁.1 v₂ = (k2 : ZMod n) :=
                        swEvenYDlog_spec hp5 hn_prime hn3 hord hmem2.1 hk2i.1 (by omega) hev2 hxk2
                      set ΔZ : ZMod n := kMap p₁.1 v₂ - kMap p₁.1 p₁.2
                      have hΔZ_ne : ΔZ ≠ 0 := by
                        intro h0
                        have hkeq : (k2 : ZMod n) = (k1 : ZMod n) := by
                          dsimp only [ΔZ] at h0; rw [hkm1, hkm2] at h0; exact sub_eq_zero.mp h0
                        have hk21 : k2 = k1 := by
                          have hv := congrArg ZMod.val hkeq
                          rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
                        have hxeq : ((xNat p₁.1 v₂ : ℕ) : ZMod p) = ((xNat p₁.1 p₁.2 : ℕ) : ZMod p) := by
                          rw [← hxk2, ← hxk1, hk21]
                        have hnat : xNat p₁.1 v₂ = xNat p₁.1 p₁.2 := by
                          have hv := congrArg ZMod.val hxeq
                          rwa [ZMod.val_natCast_of_lt hmem2.1, ZMod.val_natCast_of_lt hmem1.1] at hv
                        have hv_val : v₂.val = p₁.2.val := by
                          dsimp only [xNat] at hnat
                          have : X * v₂.val = X * p₁.2.val := by omega
                          exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a_bits) this
                        exact hv_ne (Fin.ext hv_val)
                      set Δ : ℕ := ΔZ.val
                      have hΔ1 : 1 ≤ Δ := Nat.pos_of_ne_zero fun h0 =>
                        hΔZ_ne (by rw [← ZMod.natCast_zmod_val ΔZ, show ΔZ.val = 0 from h0]; simp)
                      have hΔn : Δ < n := ZMod.val_lt ΔZ
                      set c : ZMod p := ((xNat p₁.1 v₂ : ℕ) : ZMod p) - ((xNat p₁.1 p₁.2 : ℕ) : ZMod p)
                      have hc_ne : c ≠ 0 := by
                        intro h0
                        have hxeq : ((xNat p₁.1 v₂ : ℕ) : ZMod p) = ((xNat p₁.1 p₁.2 : ℕ) : ZMod p) :=
                          sub_eq_zero.mp h0
                        have hnat : xNat p₁.1 v₂ = xNat p₁.1 p₁.2 := by
                          have hv := congrArg ZMod.val hxeq
                          rwa [ZMod.val_natCast_of_lt hmem2.1, ZMod.val_natCast_of_lt hmem1.1] at hv
                        have hv_val : v₂.val = p₁.2.val := by
                          dsimp only [xNat] at hnat
                          have : X * v₂.val = X * p₁.2.val := by omega
                          exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a_bits) this
                        exact hv_ne (Fin.ext hv_val)
                      have hc_eq : ∀ u₂ : Fin X,
                          ((xNat u₂ v₂ : ℕ) : ZMod p) = ((xNat u₂ p₁.2 : ℕ) : ZMod p) + c := fun u₂ => by
                        dsimp only [c, xNat]; push_cast; ring
                      have hbez := weierstrass_x_shift_collision_le_four hp5 hn_prime hn3 hord hc_ne hΔ1 hΔn
                      have hcard_u : (Finset.univ.filter fun u₂ : Fin X =>
                          (p₁.1, v₂) ∈ V ∧ (u₂, p₁.2) ∈ V ∧ (u₂, v₂) ∈ V ∧
                          kMap p₁.1 v₂ - kMap p₁.1 p₁.2 + kMap u₂ p₁.2 - kMap u₂ v₂ = 0).card ≤
                          ((Finset.Icc 1 (n - 1)).filter fun k =>
                            (k + Δ) % n ≠ 0 ∧ swPtX G ((k + Δ) % n) = swPtX G k + c).card := by
                        refine Finset.card_le_card_of_injOn (fun u₂ => (kMap u₂ p₁.2).val) ?_ ?_
                        · intro u₂ hu₂
                          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu₂
                          rcases hu₂ with ⟨_, hu₂1, hu₂2, hkeq⟩
                          have hm1 := (mem_swValidSet.mp hu₂1)
                          have hm2 := (mem_swValidSet.mp hu₂2)
                          obtain ⟨j1, hj1_icc, hevj1, hxj1⟩ := hm1.2
                          obtain ⟨j2, hj2_icc, hevj2, hxj2⟩ := hm2.2
                          have hj1i := Finset.mem_Icc.mp hj1_icc
                          have hj2i := Finset.mem_Icc.mp hj2_icc
                          have hjm1 : kMap u₂ p₁.2 = (j1 : ZMod n) :=
                            swEvenYDlog_spec hp5 hn_prime hn3 hord hm1.1 hj1i.1 (by omega) hevj1 hxj1
                          have hjm2 : kMap u₂ v₂ = (j2 : ZMod n) :=
                            swEvenYDlog_spec hp5 hn_prime hn3 hord hm2.1 hj2i.1 (by omega) hevj2 hxj2
                          have hj1_val : (kMap u₂ p₁.2).val = j1 := by
                            rw [hjm1, ZMod.val_natCast_of_lt (by omega)]
                          have hsum_z : (j2 : ZMod n) = (j1 : ZMod n) + (Δ : ZMod n) := by
                            have hΔcast : (Δ : ZMod n) = ΔZ := ZMod.natCast_zmod_val ΔZ
                            rw [hΔcast, ← hjm1, ← hjm2]
                            dsimp only [ΔZ]; linear_combination -hkeq
                          have hj2_eq : (j1 + Δ) % n = j2 := by
                            have hv := congrArg ZMod.val hsum_z
                            rw [ZMod.val_natCast_of_lt (by omega : j2 < n), ← Nat.cast_add, ZMod.val_natCast] at hv
                            exact hv.symm
                          dsimp only
                          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, hj1_val, hj2_eq]
                          refine ⟨hj1i, by omega, ?_⟩
                          rw [hxj2, hxj1, hc_eq u₂]
                        · intro u₂ ha u₂' hb hval_eq
                          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
                          have hm1 := (mem_swValidSet.mp ha.2.1)
                          have hm2 := (mem_swValidSet.mp hb.2.1)
                          obtain ⟨j1, hj1_icc, hevj1, hxj1⟩ := hm1.2
                          obtain ⟨j2, hj2_icc, hevj2, hxj2⟩ := hm2.2
                          have hj1i := Finset.mem_Icc.mp hj1_icc
                          have hj2i := Finset.mem_Icc.mp hj2_icc
                          have hjm1 : kMap u₂ p₁.2 = (j1 : ZMod n) :=
                            swEvenYDlog_spec hp5 hn_prime hn3 hord hm1.1 hj1i.1 (by omega) hevj1 hxj1
                          have hjm2 : kMap u₂' p₁.2 = (j2 : ZMod n) :=
                            swEvenYDlog_spec hp5 hn_prime hn3 hord hm2.1 hj2i.1 (by omega) hevj2 hxj2
                          have hj_eq : j1 = j2 := by
                            dsimp only at hval_eq
                            rw [hjm1, hjm2, ZMod.val_natCast_of_lt (by omega : j1 < n),
                              ZMod.val_natCast_of_lt (by omega : j2 < n)] at hval_eq
                            exact hval_eq
                          have hxeq : ((xNat u₂ p₁.2 : ℕ) : ZMod p) = ((xNat u₂' p₁.2 : ℕ) : ZMod p) := by
                            rw [← hxj1, ← hxj2, hj_eq]
                          have hnat : xNat u₂ p₁.2 = xNat u₂' p₁.2 := by
                            have hv := congrArg ZMod.val hxeq
                            rwa [ZMod.val_natCast_of_lt hm1.1, ZMod.val_natCast_of_lt hm2.1] at hv
                          dsimp only [xNat] at hnat
                          exact Fin.ext (by omega)
                      exact_mod_cast hcard_u.trans hbez
                    · have hemp : (Finset.univ.filter fun u₂ : Fin X =>
                          (p₁.1, v₂) ∈ V ∧ (u₂, p₁.2) ∈ V ∧ (u₂, v₂) ∈ V ∧
                          kMap p₁.1 v₂ - kMap p₁.1 p₁.2 + kMap u₂ p₁.2 - kMap u₂ v₂ = 0) = ∅ := by
                        ext u₂; simp [hp1v2]
                      rw [hemp, Finset.card_empty]; norm_num
                _ = 4 * ((Y - 1 : ℕ) : ℝ) := by
                      rw [Finset.sum_const, hcard_er, nsmul_eq_mul, mul_comm]
            linarith
        _ = (V.card : ℝ) * (D_col + 4 * ((Y - 1 : ℕ) : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left hQ_le (Nat.cast_nonneg n)
  -- Step 3: Average `B_op α` over `α ∈ S_nz` using `avg_rpow_quarter_le` and `lsbPhi_L1_le`!
  have hSnz_ne : S_nz.Nonempty := Finset.card_pos.mp (by rw [hSnz_card]; omega)
  have hSnz_posR : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB_avg_le : (∑ α ∈ S_nz, B_op α) / ((n - 1 : ℕ) : ℝ) ≤ B_avg := by
    have hbij_nz : ∀ (f : ZMod n → ℝ), ∀ γ ∈ S_nz,
        (∑ α ∈ S_nz, f (α * γ)) = ∑ β ∈ S_nz, f β := fun f γ hγ => by
      have hγ_ne : γ ≠ 0 := (Finset.mem_erase.mp hγ).1
      refine Finset.sum_bij (fun α _ => α * γ) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro α hα
        exact Finset.mem_erase.mpr ⟨mul_ne_zero (Finset.mem_erase.mp hα).1 hγ_ne, Finset.mem_univ _⟩
      · intro α₁ _ α₂ _ h; exact mul_right_cancel₀ hγ_ne h
      · intro β hβ
        exact ⟨β * γ⁻¹, Finset.mem_erase.mpr
          ⟨mul_ne_zero (Finset.mem_erase.mp hβ).1 (inv_ne_zero hγ_ne), Finset.mem_univ _⟩,
          by rw [mul_assoc, inv_mul_cancel₀ hγ_ne, mul_one]⟩
    have hswap : ∑ α ∈ S_nz, B_op α =
        (∑ γ ∈ S_nz, ‖lsbPhiHat n γ‖) * ∑ β ∈ S_nz, (schatten4Sum (E β)) ^ ((1 : ℝ) / 4) := by
      have hBdef : ∀ α : ZMod n, B_op α = ∑ γ ∈ S_nz, ‖lsbPhiHat n γ‖ * (schatten4Sum (E (α * γ))) ^ ((1 : ℝ) / 4) :=
        fun _ => rfl
      simp_rw [hBdef]
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun γ hγ => ?_
      rw [← Finset.mul_sum]
      exact congrArg (‖lsbPhiHat n γ‖ * ·) (hbij_nz (fun β => (schatten4Sum (E β)) ^ ((1 : ℝ) / 4)) γ hγ)
    rw [hswap, mul_div_assoc]
    have hL1 := lsbPhi_L1_le hn_odd (by omega : 3 ≤ n)
    have hq := avg_rpow_quarter_le S_nz hSnz_ne (fun β => schatten4Sum (E β))
      (fun β _ => schatten4Sum_nonneg (E β))
    have hq' : (∑ β ∈ S_nz, (schatten4Sum (E β)) ^ ((1 : ℝ) / 4)) / ((n - 1 : ℕ) : ℝ) ≤
        ((∑ β ∈ S_nz, schatten4Sum (E β)) / ((n - 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 4) := by
      simpa [hSnz_card] using hq
    have hq2 : ((∑ β ∈ S_nz, schatten4Sum (E β)) / ((n - 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 4) ≤
        (((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * (V.card : ℝ) *
          (D_col + 4 * ((Y - 1 : ℕ) : ℝ))) ^ ((1 : ℝ) / 4) := by
      apply Real.rpow_le_rpow (div_nonneg (Finset.sum_nonneg fun β _ => schatten4Sum_nonneg (E β))
        hSnz_posR.le) _ (by norm_num)
      rw [div_le_iff₀ hSnz_posR]
      calc ∑ β ∈ S_nz, schatten4Sum (E β)
          ≤ (n : ℝ) * ((V.card : ℝ) * (D_col + 4 * ((Y - 1 : ℕ) : ℝ))) := hS4_sum_le
        _ = ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * (V.card : ℝ) *
              (D_col + 4 * ((Y - 1 : ℕ) : ℝ)) * ((n - 1 : ℕ) : ℝ) := by
              field_simp [hSnz_posR.ne']
    have hq_nn : 0 ≤ (∑ β ∈ S_nz, (schatten4Sum (E β)) ^ ((1 : ℝ) / 4)) / ((n - 1 : ℕ) : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun β _ => Real.rpow_nonneg (schatten4Sum_nonneg (E β)) _)
        hSnz_posR.le
    have hL1_nn : 0 ≤ (2 / Real.pi) * (Real.log (n : ℝ) + 2) := by
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      positivity
    have hq_tot : (∑ β ∈ S_nz, (schatten4Sum (E β)) ^ ((1 : ℝ) / 4)) / ((n - 1 : ℕ) : ℝ) ≤
        (((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * (V.card : ℝ) *
          (D_col + 4 * ((Y - 1 : ℕ) : ℝ))) ^ ((1 : ℝ) / 4) := hq'.trans hq2
    exact mul_le_mul hL1 hq_tot hq_nn hL1_nn
  -- Step 4: Markov `≥ 50%` selection!
  have hB_nn : 0 ≤ B_avg := by
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    positivity
  have hmarkov := markov_half_card_le S_nz B_op
    (fun α _ => Finset.sum_nonneg fun γ _ =>
      mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (schatten4Sum_nonneg _) _))
    hB_nn (by rw [hSnz_card]; exact (div_le_iff₀ hSnz_posR).mp hB_avg_le)
  rw [hSnz_card] at hmarkov
  have hsub : (S_nz.filter fun α => B_op α ≤ 2 * B_avg) ⊆
      (S_nz.filter fun α =>
        HasOpNormLe (swValidLsbMatrix (n := n) G a_bits b_bits hi α) (2 * B_avg)) := by
    intro α hα
    rw [Finset.mem_filter] at hα ⊢
    refine ⟨hα.1, ?_⟩
    have hop := hOp_each α hα.1
    refine ⟨by linarith, fun v => (hop.2 v).trans ?_⟩
    have hsq : B_op α ^ 2 ≤ (2 * B_avg) ^ 2 :=
      pow_le_pow_left₀ hop.1 hα.2 2
    exact mul_le_mul_of_nonneg_right hsq (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact ⟨⟨B_op, hOp_each, hB_avg_le⟩, hmarkov.trans (Finset.card_le_card hsub)⟩

/-- Helper: if `HasOpNormLe (partialSignMatrix V f) B` and `B * √(|X| · |Y|) < V.card`, then
`f` automatically takes BOTH `true` and `false` values on `V`! -/
theorem exists_true_false_of_hasOpNormLe {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (V : Finset (X × Y)) (f : X → Y → Bool) {B : ℝ}
    (hB : HasOpNormLe (partialSignMatrix V f) B)
    (hlt : B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) < (V.card : ℝ)) :
    (∃ q ∈ V, f q.1 q.2 = true) ∧ (∃ q ∈ V, f q.1 q.2 = false) := by
  have hrect := rect_sum_abs_le_of_hasOpNormLe hB Finset.univ Finset.univ
  rw [Finset.card_univ, Finset.card_univ] at hrect
  have hsum : (∑ x : X, ∑ y : Y, partialSignMatrix V f x y) =
      ∑ q ∈ V, (boolSign (f q.1 q.2) : ℝ) := by
    rw [← Fintype.sum_prod_type (f := fun q : X × Y => partialSignMatrix V f q.1 q.2)]
    simp only [partialSignMatrix, Matrix.of_apply, Finset.sum_ite_mem, Finset.univ_inter]
  rw [hsum] at hrect
  constructor
  · by_contra hno
    push Not at hno
    have hall : ∑ q ∈ V, (boolSign (f q.1 q.2) : ℝ) = (V.card : ℝ) := by
      have : ∀ q ∈ V, (boolSign (f q.1 q.2) : ℝ) = 1 := fun q hq => by
        cases h : f q.1 q.2
        · simp [boolSign]
        · exact absurd h (hno q hq)
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hall, abs_of_nonneg (Nat.cast_nonneg _)] at hrect
    linarith
  · by_contra hno
    push Not at hno
    have hall : ∑ q ∈ V, (boolSign (f q.1 q.2) : ℝ) = -(V.card : ℝ) := by
      have : ∀ q ∈ V, (boolSign (f q.1 q.2) : ℝ) = -1 := fun q hq => by
        cases h : f q.1 q.2
        · exact absurd h (hno q hq)
        · simp [boolSign]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
    rw [hall, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)] at hrect
    linarith

end Section4Schatten4GeneratorAverage

/-! ## Section 5: Theorem 2B — Partial-to-Total Forster `signRank` Transfer & `Blueprint2:818` Refutation -/

section Section5PartialToTotalForster

/-- **Theorem 2B — Partial-to-Total Kronecker-Square Forster `signRank` Transfer:**
For ANY total sign matrix `S_F : Matrix X Y ℝ` (`IsSignMatrix S_F`) agreeing with a valid-only
valid-only sign matrix `M_V` on `V ⊆ X × Y`, where `M_chi` is the `±1` indicator of `V`:
`√(|X| · |Y|) / (2 B_lsb + B_chi) ≤ signRank S_F`! -/
theorem partial_to_total_forster_signRank_lb {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    (V : Finset (X × Y)) (M_V M_chi S_F : Matrix X Y ℝ)
    (hSF : IsSignMatrix S_F)
    (hMV : ∀ x y, M_V x y = if (x, y) ∈ V then S_F x y else 0)
    (hchi : ∀ x y, M_chi x y = if (x, y) ∈ V then 1 else -1)
    {B_lsb B_chi : ℝ} (hOpV : HasOpNormLe M_V B_lsb) (hOpChi : HasOpNormLe M_chi B_chi)
    (hpos : 0 < 2 * B_lsb + B_chi) :
    Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / (2 * B_lsb + B_chi) ≤
      (signRank S_F : ℝ) := by
  classical
  set d := signRank S_F
  obtain ⟨u, v, huv⟩ := signRank_exists_realization hSF
  have hu_ne : ∀ x : X, u x ≠ 0 := fun x hx0 => by
    obtain ⟨y₀⟩ := ‹Nonempty Y›
    have h1 := huv x y₀
    simp [hx0] at h1
  have hd1 : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    obtain ⟨x₀⟩ := ‹Nonempty X›
    obtain ⟨y₀⟩ := ‹Nonempty Y›
    have h1 := huv x₀ y₀
    have hsum0 : ∑ i : Fin d, u x₀ i * v y₀ i = 0 := by
      have : IsEmpty (Fin d) := by rw [hd0]; exact Fin.isEmpty
      exact Finset.sum_eq_zero fun i _ => isEmptyElim i
    rw [hsum0, mul_zero] at h1; linarith
  obtain ⟨S, k, w, T, α, hSne, hk1, hkd, hkS, hαpos, hw_unit, hiso, hT_eq⟩ :=
    forster_isotropic_subset d hd1 u hu_ne
  have hTv_pos : ∀ y : Y, 0 < ∑ i : Fin k, T (v y) i ^ 2 := fun y => by
    rcases hSne with ⟨x₀, hx₀⟩
    have hdot_ne : ∑ i : Fin k, w ⟨x₀, hx₀⟩ i * T (v y) i ≠ 0 := by
      rw [hT_eq ⟨x₀, hx₀⟩ (v y)]
      have h1 := huv x₀ y
      have hdot_ne' : ∑ j : Fin d, u x₀ j * v y j ≠ 0 := fun h0 => by rw [h0, mul_zero] at h1; linarith
      exact mul_ne_zero (hαpos ⟨x₀, hx₀⟩).ne' hdot_ne'
    by_contra hle
    have h0 : ∑ i : Fin k, T (v y) i ^ 2 = 0 :=
      le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hall : ∀ i : Fin k, T (v y) i = 0 := fun i => by
      have hsq : T (v y) i ^ 2 = 0 := by
        have := Finset.single_le_sum (f := fun j : Fin k => T (v y) j ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        nlinarith [sq_nonneg (T (v y) i)]
      exact sq_eq_zero_iff.mp hsq
    exact hdot_ne (by simp [hall])
  -- Normalize `z y := T (v y) / ‖T (v y)‖₂` so `‖z y‖₂ = 1` and `S_F x y * ⟨w x, z y⟩ > 0`.
  let z : Y → Fin k → ℝ := fun y i => T (v y) i / Real.sqrt (∑ j : Fin k, T (v y) j ^ 2)
  have hz_unit : ∀ y : Y, ∑ i : Fin k, z y i ^ 2 = 1 := fun y => by
    have hpos_y := hTv_pos y
    have h1 : (∑ i : Fin k, z y i ^ 2) =
        (∑ i : Fin k, T (v y) i ^ 2) / (Real.sqrt (∑ j : Fin k, T (v y) j ^ 2)) ^ 2 := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by dsimp only [z]; rw [div_pow]
    rw [h1, Real.sq_sqrt hpos_y.le, div_self hpos_y.ne']
  have hsign : ∀ (x : S) (y : Y), 0 < S_F x.1 y * ∑ i : Fin k, w x i * z y i := fun x y => by
    have hsqrt_pos : 0 < Real.sqrt (∑ j : Fin k, T (v y) j ^ 2) := Real.sqrt_pos.mpr (hTv_pos y)
    have hsum : (∑ i : Fin k, w x i * z y i) =
        (∑ i : Fin k, w x i * T (v y) i) / Real.sqrt (∑ j : Fin k, T (v y) j ^ 2) := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by dsimp only [z]; ring
    rw [hsum, hT_eq x (v y)]
    have hrew : S_F x.1 y * (α x * (∑ j : Fin d, u x.1 j * v y j) /
        Real.sqrt (∑ j : Fin k, T (v y) j ^ 2)) =
        (α x * (S_F x.1 y * ∑ j : Fin d, u x.1 j * v y j)) /
        Real.sqrt (∑ j : Fin k, T (v y) j ^ 2) := by ring
    rw [hrew]
    exact div_pos (mul_pos (hαpos x) (huv x.1 y)) hsqrt_pos
  have hdot_le1 : ∀ (x : S) (y : Y), |∑ i : Fin k, w x i * z y i| ≤ 1 := fun x y => by
    apply abs_le_of_sq_le_sq _ zero_le_one
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (w x) (z y)
    rw [hw_unit x, hz_unit y, mul_one] at hcs
    linarith
  -- Compute `Σ := ∑ x : S, ∑ y : Y, (if (x.1, y) ∈ V then 1 else 0) * ⟨w x, z y⟩²`.
  set S_val : ℝ := ∑ x : S, ∑ y : Y, (if (x.1, y) ∈ V then (1 : ℝ) else 0) * (∑ i : Fin k, w x i * z y i) ^ 2
  -- Identity: `1_V = (1 + M_chi) / 2` gives `Σ = |S||Y|/(2k) + (1/2) ∑ M_chi ⟨w⊗w, z⊗z⟩`.
  have hSigma_eq : S_val = ((S.card : ℝ) * (Fintype.card Y : ℝ)) / (2 * (k : ℝ)) +
      (1 / 2 : ℝ) * ∑ x : S, ∑ y : Y, M_chi x.1 y * (∑ i : Fin k, w x i * z y i) ^ 2 := by
    have hsplit : ∀ (x : S) (y : Y),
        (if (x.1, y) ∈ V then (1 : ℝ) else 0) * (∑ i : Fin k, w x i * z y i) ^ 2 =
        (1 / 2 : ℝ) * (∑ i : Fin k, w x i * z y i) ^ 2 +
        (1 / 2 : ℝ) * (M_chi x.1 y * (∑ i : Fin k, w x i * z y i) ^ 2) := fun x y => by
      rw [hchi x.1 y]; split_ifs <;> ring
    dsimp only [S_val]
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    have hiso_sum : (∑ y : Y, ∑ x : S, (∑ i : Fin k, w x i * z y i) ^ 2) =
        (Fintype.card Y : ℝ) * ((S.card : ℝ) / (k : ℝ)) := by
      have hy_each : ∀ y : Y, ∑ x : S, (∑ i : Fin k, w x i * z y i) ^ 2 = (S.card : ℝ) / (k : ℝ) := fun y => by
        rw [hiso (z y), hz_unit y, mul_one]
      simp_rw [hy_each, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hiso_sum]; ring
  -- Bound the Kronecker-square `M_chi` term: `|∑ M_chi ⟨w, z⟩²| ≤ B_chi * √(|S| · |Y|)`.
  have hchi_bound : |∑ x : S, ∑ y : Y, M_chi x.1 y * (∑ i : Fin k, w x i * z y i) ^ 2| ≤
      B_chi * Real.sqrt ((S.card : ℝ) * (Fintype.card Y : ℝ)) := by
    let w2 : Fin k × Fin k → X → ℝ := fun q x =>
      if hx : x ∈ S then w ⟨x, hx⟩ q.1 * w ⟨x, hx⟩ q.2 else 0
    let z2 : Fin k × Fin k → Y → ℝ := fun q y => z y q.1 * z y q.2
    have hre : (∑ x : S, ∑ y : Y, M_chi x.1 y * (∑ i : Fin k, w x i * z y i) ^ 2) =
        ∑ q : Fin k × Fin k, ∑ x : X, ∑ y : Y, M_chi x y * w2 q x * z2 q y := by
      have h1 : ∀ (x : S) (y : Y), (∑ i : Fin k, w x i * z y i) ^ 2 =
          ∑ q : Fin k × Fin k, (w x q.1 * w x q.2) * (z y q.1 * z y q.2) := fun x y => by
        rw [sq, Finset.sum_mul, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      calc ∑ x : S, ∑ y : Y, M_chi x.1 y * (∑ i : Fin k, w x i * z y i) ^ 2
          = ∑ x : S, ∑ y : Y, ∑ q : Fin k × Fin k,
              M_chi x.1 y * (w x q.1 * w x q.2) * (z y q.1 * z y q.2) := by
                refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
                rw [h1 x y, Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
        _ = ∑ q : Fin k × Fin k, ∑ x : S, ∑ y : Y,
              M_chi x.1 y * (w x q.1 * w x q.2) * (z y q.1 * z y q.2) := by
                rw [Finset.sum_comm]
                conv_lhs => arg 2; ext y; rw [Finset.sum_comm]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun q _ => Finset.sum_comm
        _ = ∑ q : Fin k × Fin k, ∑ x : X, ∑ y : Y, M_chi x y * w2 q x * z2 q y := by
                refine Finset.sum_congr rfl fun q _ => ?_
                have hsub1 : (∑ x : S, ∑ y : Y, M_chi x.1 y * (w x q.1 * w x q.2) * (z y q.1 * z y q.2)) =
                    ∑ x ∈ S, ∑ y : Y, M_chi x y * w2 q x * z2 q y := by
                  rw [← Finset.sum_coe_sort S (fun x => ∑ y : Y, M_chi x y * w2 q x * z2 q y)]
                  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
                    simp [w2, z2, x.2]
                rw [hsub1]
                exact Finset.sum_subset (Finset.subset_univ S) fun x _ hx => by simp [w2, hx]
    rw [hre]
    calc |∑ q : Fin k × Fin k, ∑ x : X, ∑ y : Y, M_chi x y * w2 q x * z2 q y|
        ≤ ∑ q : Fin k × Fin k, |∑ x : X, ∑ y : Y, M_chi x y * w2 q x * z2 q y| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q : Fin k × Fin k,
            B_chi * Real.sqrt (∑ x : X, w2 q x ^ 2) * Real.sqrt (∑ y : Y, z2 q y ^ 2) :=
          Finset.sum_le_sum fun q _ => bilinear_abs_le_of_hasOpNormLe hOpChi (w2 q) (z2 q)
      _ = B_chi * ∑ q : Fin k × Fin k,
            Real.sqrt (∑ x : X, w2 q x ^ 2) * Real.sqrt (∑ y : Y, z2 q y ^ 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
      _ ≤ B_chi * Real.sqrt ((S.card : ℝ) * (Fintype.card Y : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ hOpChi.1
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k × Fin k))
            (fun q => Real.sqrt (∑ x : X, w2 q x ^ 2)) (fun q => Real.sqrt (∑ y : Y, z2 q y ^ 2))
          have hw2_sum : (∑ q : Fin k × Fin k, (Real.sqrt (∑ x : X, w2 q x ^ 2)) ^ 2) = (S.card : ℝ) := by
            have h1 : ∀ q : Fin k × Fin k, (Real.sqrt (∑ x : X, w2 q x ^ 2)) ^ 2 = ∑ x : X, w2 q x ^ 2 :=
              fun q => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            simp_rw [h1]
            rw [Finset.sum_comm]
            have h2 : ∀ x : X, (∑ q : Fin k × Fin k, w2 q x ^ 2) = if x ∈ S then 1 else 0 := fun x => by
              by_cases hx : x ∈ S
              · simp only [hx, ↓reduceIte, w2, dite_eq_left]
                rw [Fintype.sum_prod_type]
                calc ∑ i : Fin k, ∑ j : Fin k, (w ⟨x, hx⟩ i * w ⟨x, hx⟩ j) ^ 2
                    = (∑ i : Fin k, w ⟨x, hx⟩ i ^ 2) * (∑ j : Fin k, w ⟨x, hx⟩ j ^ 2) := by
                        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
                        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
                  _ = 1 := by rw [hw_unit ⟨x, hx⟩, mul_one]
              · simp [w2, hx]
            simp_rw [h2, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
          have hz2_sum : (∑ q : Fin k × Fin k, (Real.sqrt (∑ y : Y, z2 q y ^ 2)) ^ 2) = (Fintype.card Y : ℝ) := by
            have h1 : ∀ q : Fin k × Fin k, (Real.sqrt (∑ y : Y, z2 q y ^ 2)) ^ 2 = ∑ y : Y, z2 q y ^ 2 :=
              fun q => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            simp_rw [h1]
            rw [Finset.sum_comm]
            have h2 : ∀ y : Y, (∑ q : Fin k × Fin k, z2 q y ^ 2) = 1 := fun y => by
              rw [Fintype.sum_prod_type]
              calc ∑ i : Fin k, ∑ j : Fin k, (z y i * z y j) ^ 2
                  = (∑ i : Fin k, z y i ^ 2) * (∑ j : Fin k, z y j ^ 2) := by
                      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
                _ = 1 := by rw [hz_unit y, mul_one]
            simp_rw [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
          rw [hw2_sum, hz2_sum] at hcs
          apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
          rw [Real.sq_sqrt (by positivity)]; exact hcs
  -- Upper-bound `Σ ≤ ∑ M_V ⟨w, z⟩ ≤ B_lsb * √(|S| · |Y|)`.
  have hMV_bound : S_val ≤ B_lsb * Real.sqrt ((S.card : ℝ) * (Fintype.card Y : ℝ)) := by
    have hpt : S_val ≤ ∑ x : S, ∑ y : Y, M_V x.1 y * (∑ i : Fin k, w x i * z y i) := by
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      rw [hMV x.1 y]
      by_cases hmem : (x.1, y) ∈ V
      · simp only [hmem, ↓reduceIte, one_mul]
        set t : ℝ := ∑ i : Fin k, w x i * z y i
        have hpos_st : 0 < S_F x.1 y * t := hsign x y
        have habs_st : S_F x.1 y * t = |t| := by
          have hSF_sq : S_F x.1 y ^ 2 = 1 := hSF.sq_eq_one x.1 y
          have h1 : (S_F x.1 y * t) ^ 2 = |t| ^ 2 := by rw [mul_pow, hSF_sq, one_mul, sq_abs]
          have hfac : (S_F x.1 y * t - |t|) * (S_F x.1 y * t + |t|) = 0 := by linear_combination h1
          rcases mul_eq_zero.mp hfac with hm | hp
          · linarith
          · linarith [abs_nonneg t]
        rw [habs_st, ← sq_abs]
        nlinarith [abs_nonneg t, hdot_le1 x y]
      · simp [hmem]
    refine hpt.trans ?_
    let w1 : Fin k → X → ℝ := fun i x => if hx : x ∈ S then w ⟨x, hx⟩ i else 0
    have hre : (∑ x : S, ∑ y : Y, M_V x.1 y * (∑ i : Fin k, w x i * z y i)) =
        ∑ i : Fin k, ∑ x : X, ∑ y : Y, M_V x y * w1 i x * z y i := by
      calc ∑ x : S, ∑ y : Y, M_V x.1 y * (∑ i : Fin k, w x i * z y i)
          = ∑ x : S, ∑ y : Y, ∑ i : Fin k, M_V x.1 y * w x i * z y i := by
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i : Fin k, ∑ x : S, ∑ y : Y, M_V x.1 y * w x i * z y i := by
              rw [Finset.sum_comm]
              conv_lhs => arg 2; ext y; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ i : Fin k, ∑ x : X, ∑ y : Y, M_V x y * w1 i x * z y i := by
              refine Finset.sum_congr rfl fun i _ => ?_
              have hsub1 : (∑ x : S, ∑ y : Y, M_V x.1 y * w x i * z y i) =
                  ∑ x ∈ S, ∑ y : Y, M_V x y * w1 i x * z y i := by
                rw [← Finset.sum_coe_sort S (fun x => ∑ y : Y, M_V x y * w1 i x * z y i)]
                refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
                  simp [w1, x.2]
              rw [hsub1]
              exact Finset.sum_subset (Finset.subset_univ S) fun x _ hx => by simp [w1, hx]
    rw [hre]
    calc ∑ i : Fin k, ∑ x : X, ∑ y : Y, M_V x y * w1 i x * z y i
        ≤ ∑ i : Fin k, |∑ x : X, ∑ y : Y, M_V x y * w1 i x * z y i| :=
          Finset.sum_le_sum fun i _ => le_abs_self _
      _ ≤ ∑ i : Fin k, B_lsb * Real.sqrt (∑ x : X, w1 i x ^ 2) * Real.sqrt (∑ y : Y, z y i ^ 2) :=
          Finset.sum_le_sum fun i _ => bilinear_abs_le_of_hasOpNormLe hOpV (w1 i) (fun y => z y i)
      _ = B_lsb * ∑ i : Fin k, Real.sqrt (∑ x : X, w1 i x ^ 2) * Real.sqrt (∑ y : Y, z y i ^ 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ ≤ B_lsb * Real.sqrt ((S.card : ℝ) * (Fintype.card Y : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ hOpV.1
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
            (fun i => Real.sqrt (∑ x : X, w1 i x ^ 2)) (fun i => Real.sqrt (∑ y : Y, z y i ^ 2))
          have hw1_sum : (∑ i : Fin k, (Real.sqrt (∑ x : X, w1 i x ^ 2)) ^ 2) = (S.card : ℝ) := by
            have h1 : ∀ i : Fin k, (Real.sqrt (∑ x : X, w1 i x ^ 2)) ^ 2 = ∑ x : X, w1 i x ^ 2 :=
              fun i => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            simp_rw [h1]
            rw [Finset.sum_comm]
            have h2 : ∀ x : X, (∑ i : Fin k, w1 i x ^ 2) = if x ∈ S then 1 else 0 := fun x => by
              by_cases hx : x ∈ S
              · simp only [hx, ↓reduceIte, w1, dite_eq_left]; exact hw_unit ⟨x, hx⟩
              · simp [w1, hx]
            simp_rw [h2, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
          have hz1_sum : (∑ i : Fin k, (Real.sqrt (∑ y : Y, z y i ^ 2)) ^ 2) = (Fintype.card Y : ℝ) := by
            have h1 : ∀ i : Fin k, (Real.sqrt (∑ y : Y, z y i ^ 2)) ^ 2 = ∑ y : Y, z y i ^ 2 :=
              fun i => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            simp_rw [h1]
            rw [Finset.sum_comm]
            simp_rw [hz_unit, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
          rw [hw1_sum, hz1_sum] at hcs
          apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
          rw [Real.sq_sqrt (by positivity)]; exact hcs
  -- Combine: `|S||Y|/k ≤ (2 B_lsb + B_chi) √(|S||Y|)` ⇒ `√(|X||Y|)/d ≤ √(|S||Y|)/k ≤ 2 B_lsb + B_chi`!
  have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hSne.card_pos
  have hY_pos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hSY_pos : 0 < Real.sqrt ((S.card : ℝ) * (Fintype.card Y : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos hS_pos hY_pos)
  have hcomb : ((S.card : ℝ) * (Fintype.card Y : ℝ)) / (k : ℝ) ≤
      (2 * B_lsb + B_chi) * Real.sqrt ((S.card : ℝ) * (Fintype.card Y : ℝ)) := by
    have hlow : ((S.card : ℝ) * (Fintype.card Y : ℝ)) / (2 * (k : ℝ)) -
        (1 / 2 : ℝ) * (B_chi * Real.sqrt ((S.card : ℝ) * (Fintype.card Y : ℝ))) ≤ S_val := by
      rw [hSigma_eq]
      have hneg := (abs_le.mp hchi_bound).1
      linarith
    have hhalf : ((S.card : ℝ) * (Fintype.card Y : ℝ)) / (2 * (k : ℝ)) =
        (1 / 2 : ℝ) * (((S.card : ℝ) * (Fintype.card Y : ℝ)) / (k : ℝ)) := by ring
    linarith
  have hdiv : Real.sqrt ((S.card : ℝ) * (Fintype.card Y : ℝ)) / (k : ℝ) ≤ 2 * B_lsb + B_chi := by
    have hmul : (Real.sqrt ((S.card : ℝ) * (Fintype.card Y : ℝ)) / (k : ℝ)) *
        Real.sqrt ((S.card : ℝ) * (Fintype.card Y : ℝ)) ≤
        (2 * B_lsb + B_chi) * Real.sqrt ((S.card : ℝ) * (Fintype.card Y : ℝ)) := by
      calc (Real.sqrt ((S.card : ℝ) * (Fintype.card Y : ℝ)) / (k : ℝ)) *
            Real.sqrt ((S.card : ℝ) * (Fintype.card Y : ℝ))
          = (Real.sqrt ((S.card : ℝ) * (Fintype.card Y : ℝ)) *
              Real.sqrt ((S.card : ℝ) * (Fintype.card Y : ℝ))) / (k : ℝ) := by ring
        _ = ((S.card : ℝ) * (Fintype.card Y : ℝ)) / (k : ℝ) := by
              rw [Real.mul_self_sqrt (by positivity)]
        _ ≤ _ := hcomb
    exact le_of_mul_le_mul_right hmul hSY_pos
  have hratio : Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / (d : ℝ) ≤
      Real.sqrt ((S.card : ℝ) * (Fintype.card Y : ℝ)) / (k : ℝ) := by
    have hkS_R : (k : ℝ) * (Fintype.card X : ℝ) ≤ (d : ℝ) * (S.card : ℝ) := by exact_mod_cast hkS
    have hkd_R : (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast hkd
    have hsq_le : ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / (d : ℝ) ^ 2 ≤
        ((S.card : ℝ) * (Fintype.card Y : ℝ)) / (k : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hd_pos) (sq_pos_of_pos hk_pos)]
      have h1 : (k : ℝ) ^ 2 * (Fintype.card X : ℝ) ≤ (d : ℝ) ^ 2 * (S.card : ℝ) := by
        have hm := mul_le_mul hkd_R hkS_R (by positivity) hd_pos.le
        linarith
      exact mul_le_mul_of_nonneg_right h1 hY_pos.le |> fun h => by linarith
    apply le_of_sq_le_sq _ (div_nonneg hSY_pos.le hk_pos.le)
    rw [div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    exact hsq_le
  rw [div_le_iff₀ hpos]
  have h1 : Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / (d : ℝ) ≤ 2 * B_lsb + B_chi :=
    hratio.trans hdiv
  have h2 := (div_le_iff₀ hd_pos).mp h1
  linarith

/-- **Explicit Spec-Bug Refutation Witness for Literal `Blueprint2:818`
(`secp_totalPad1_opNorm_gt_2pow127` / `blueprint2_totalPad1_opNorm_gt_2pow127`):**
Padding invalid 257-bit compressed keys (`> 50%` of `Cube 257`) with `false` (`+1`) produces a
total extension `F₀ : Cube 257 → Bool` matching `lsb(k)` on 100% of valid compressed `secp256k1`
keys whose `(201, 56)` sign matrix satisfies **`‖M‖_op > 2^127`** (refuting the naive total
extension `≤ 2^101 = √(2^202)` bound and showing why Theorem 2B above is required!). -/
theorem secp_totalPad1_opNorm_gt_2pow127 :
    ∃ F₀ : Cube 257 → Bool,
      (∀ k, 1 ≤ k → k < Secp256k1.n → F₀ (encodeCompressedSecp k) = decide (k % 2 = 1)) ∧
      ¬ HasOpNormLe (boolSignMatrix fun (u : Cube 201) (v : Cube 56) => F₀ (Fin.append u v))
          ((2 : ℝ) ^ (127 : ℕ)) ∧
      ¬ HasOpNormLe (boolSignMatrix fun (u : Cube 201) (v : Cube 56) => F₀ (Fin.append u v))
          (Real.sqrt ((2 : ℝ) ^ (202 : ℕ))) := by
  classical
  let F₀ : Cube 257 → Bool := fun z =>
    if h : ∃ k ∈ Finset.Icc 1 (Secp256k1.n - 1), encodeCompressedSecp k = z
    then decide ((Classical.choose h) % 2 = 1)
    else false
  have hagree : ∀ k, 1 ≤ k → k < Secp256k1.n → F₀ (encodeCompressedSecp k) = decide (k % 2 = 1) := by
    intro k hk1 hkn
    have hex : ∃ k' ∈ Finset.Icc 1 (Secp256k1.n - 1), encodeCompressedSecp k' = encodeCompressedSecp k :=
      ⟨k, Finset.mem_Icc.mpr ⟨hk1, by omega⟩, rfl⟩
    dsimp only [F₀]; rw [dite_eq_left hex]
    have hch := Classical.choose_spec hex
    have heq : Classical.choose hex = k :=
      encodeCompressedSecp_injOn hch.1 (Finset.mem_Icc.mpr ⟨hk1, by omega⟩) hch.2
    rw [heq]
  -- Compute exact sum of `boolSign (F₀ z)` over all `z : Cube 257`:
  -- valid image has `∑_{k=1}^{n-1} (-1)^k = 0` (since `n` is odd!), invalid complement has all `+1`!
  set Vimg : Finset (Cube 257) := (Finset.Icc 1 (Secp256k1.n - 1)).image encodeCompressedSecp
  have hVcard : Vimg.card = Secp256k1.n - 1 := by
    rw [Finset.card_image_of_injOn encodeCompressedSecp_injOn, Nat.card_Icc]
    have : 1 < Secp256k1.n := by decide
    omega
  have hvalid_sum : ∑ z ∈ Vimg, (boolSign (F₀ z) : ℝ) = 0 := by
    rw [Finset.sum_image (fun k₁ hk₁ k₂ hk₂ h => encodeCompressedSecp_injOn hk₁ hk₂ h)]
    have hterm : ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
        (boolSign (F₀ (encodeCompressedSecp k)) : ℝ) = (-1 : ℝ) ^ k := fun k hk => by
      have hki := Finset.mem_Icc.mp hk
      have hn1 : 1 < Secp256k1.n := by decide
      rw [hagree k hki.1 (by omega)]
      rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
      · have hev : Even k := Nat.even_iff.mpr h0
        simp [boolSign, h0, hev.neg_one_pow]
      · have hodd : Odd k := Nat.odd_iff.mpr h1
        simp [boolSign, h1, hodd.neg_one_pow]
    rw [Finset.sum_congr rfl hterm]
    have hneven : Even (Secp256k1.n - 1) := by decide
    rcases hneven with ⟨m, hm⟩
    have hm2 : Secp256k1.n - 1 = 2 * m := by omega
    rw [hm2]
    clear hterm hm hm2
    induction m with
    | zero => simp
    | succ j ih =>
      have h1 : Finset.Icc 1 (2 * (j + 1)) =
          insert (2 * j + 2) (insert (2 * j + 1) (Finset.Icc 1 (2 * j))) := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih]
      have he : (-1 : ℝ) ^ (2 * j + 2) = 1 := Even.neg_one_pow ⟨j + 1, by omega⟩
      have ho : (-1 : ℝ) ^ (2 * j + 1) = -1 := Odd.neg_one_pow ⟨j, rfl⟩
      rw [he, ho]; ring
  have htotal_sum : (∑ z : Cube 257, (boolSign (F₀ z) : ℝ)) =
      ((2 ^ 257 - (Secp256k1.n - 1) : ℕ) : ℝ) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ Vimg), hvalid_sum, add_zero]
    have hcomp : ∀ z ∈ Finset.univ \ Vimg, (boolSign (F₀ z) : ℝ) = 1 := fun z hz => by
      have hnot : z ∉ Vimg := (Finset.mem_sdiff.mp hz).2
      have hno : ¬ ∃ k ∈ Finset.Icc 1 (Secp256k1.n - 1), encodeCompressedSecp k = z := by
        rintro ⟨k, hk, rfl⟩; exact hnot (Finset.mem_image_of_mem _ hk)
      dsimp only [F₀]; rw [dite_eq_right hno]; norm_num [boolSign]
    rw [Finset.sum_congr rfl hcomp, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, hVcard]
  -- Relate `∑ u : Cube 201, ∑ v : Cube 56, boolSignMatrix ... u v` to `∑ z : Cube 257, boolSign (F₀ z)`.
  have hmat_sum : (∑ u : Cube 201, ∑ v : Cube 56,
      boolSignMatrix (fun (u : Cube 201) (v : Cube 56) => F₀ (Fin.append u v)) u v) =
      ∑ z : Cube 257, (boolSign (F₀ z) : ℝ) := by
    have h1 : (∑ u : Cube 201, ∑ v : Cube 56,
        boolSignMatrix (fun (u : Cube 201) (v : Cube 56) => F₀ (Fin.append u v)) u v) =
        ∑ p : Cube 201 × Cube 56, (boolSign (F₀ (Fin.append p.1 p.2)) : ℝ) := by
      simp only [boolSignMatrix, Matrix.of_apply]
      exact (Fintype.sum_prod_type (fun p : Cube 201 × Cube 56 => (boolSign (F₀ (Fin.append p.1 p.2)) : ℝ))).symm
    rw [h1]
    let eApp : Cube 201 × Cube 56 ≃ Cube 257 :=
      { toFun := fun p => Fin.append p.1 p.2
        invFun := fun z => (fun i => z (Fin.castAdd 56 i), fun j => z (Fin.natAdd 201 j))
        left_inv := fun ⟨u, v⟩ => Prod.ext
          (funext fun i => Fin.append_left u v i)
          (funext fun j => Fin.append_right u v j)
        right_inv := fun z => funext fun k => by
          dsimp only
          by_cases hk : k.val < 201
          · have hcast : k = Fin.castAdd 56 ⟨k.val, hk⟩ := Fin.ext rfl
            rw [hcast, Fin.append_left]
          · have hnat : k = Fin.natAdd 201 ⟨k.val - 201, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hnat, Fin.append_right] }
    exact Fintype.sum_equiv eApp _ _ fun ⟨u, v⟩ => rfl
  have hno_127 : ¬ HasOpNormLe (boolSignMatrix fun (u : Cube 201) (v : Cube 56) => F₀ (Fin.append u v))
      ((2 : ℝ) ^ (127 : ℕ)) := by
    intro hOp
    have hrect := rect_sum_abs_le_of_hasOpNormLe hOp Finset.univ Finset.univ
    rw [Finset.card_univ, Finset.card_univ, hmat_sum, htotal_sum,
      abs_of_nonneg (Nat.cast_nonneg _)] at hrect
    have hcard : (Fintype.card (Cube 201) : ℝ) * (Fintype.card (Cube 56) : ℝ) = (2 : ℝ) ^ (257 : ℕ) := by
      simp only [Cube, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
      rw [← pow_add]
    rw [hcard] at hrect
    have hgt_nat : 2 ^ 256 < 2 ^ 257 - (Secp256k1.n - 1) := by
      have h1 : 2 ^ 256 < 2 * 2 ^ 256 - (Secp256k1.n - 1) := by decide
      have h2 : 2 * 2 ^ 256 = 2 ^ 257 := by rw [← pow_succ']
      rwa [h2] at h1
    have hgt_R : (2 : ℝ) ^ (256 : ℕ) < ((2 ^ 257 - (Secp256k1.n - 1) : ℕ) : ℝ) := by exact_mod_cast hgt_nat
    have hsq_lt : ((2 : ℝ) ^ (127 : ℕ) * Real.sqrt ((2 : ℝ) ^ (257 : ℕ))) ^ 2 < ((2 : ℝ) ^ (256 : ℕ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, ← pow_add, ← pow_mul]
      exact pow_lt_pow_right₀ (by norm_num) (by decide)
    have hlt_R : (2 : ℝ) ^ (127 : ℕ) * Real.sqrt ((2 : ℝ) ^ (257 : ℕ)) < (2 : ℝ) ^ (256 : ℕ) :=
      lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt
    linarith
  have hno_101 : ¬ HasOpNormLe (boolSignMatrix fun (u : Cube 201) (v : Cube 56) => F₀ (Fin.append u v))
      (Real.sqrt ((2 : ℝ) ^ (202 : ℕ))) := by
    intro hOp
    apply hno_127
    refine ⟨by positivity, fun v => (hOp.2 v).trans ?_⟩
    have hle : (Real.sqrt ((2 : ℝ) ^ (202 : ℕ))) ^ 2 ≤ ((2 : ℝ) ^ (127 : ℕ)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by decide)
    exact mul_le_mul_of_nonneg_right hle (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact ⟨F₀, hagree, hno_127, hno_101⟩

/-- Alias matching the Wave 30A blueprint name. -/
theorem blueprint2_totalPad1_opNorm_gt_2pow127 :
    ∃ F₀ : Cube 257 → Bool,
      (∀ k, 1 ≤ k → k < Secp256k1.n → F₀ (encodeCompressedSecp k) = decide (k % 2 = 1)) ∧
      ¬ HasOpNormLe (boolSignMatrix fun (u : Cube 201) (v : Cube 56) => F₀ (Fin.append u v))
          (Real.sqrt ((2 : ℝ) ^ (202 : ℕ))) :=
  let ⟨F₀, h1, _, h3⟩ := secp_totalPad1_opNorm_gt_2pow127
  ⟨F₀, h1, h3⟩

end Section5PartialToTotalForster

/-! ## Section 6: Concrete Unconditional Cryptographic Milestones (`secp256k1`, `secp384k1`, `P-521`) -/

section Section6ConcreteMilestones

/-- Helper: Gershgorin operator-norm bound on the valid-indicator sign matrix `M_chi` via
`weierstrass_pair_fin_quadChar_le` (for ANY nonsingular short Weierstrass curve with cofactor 1!). -/
theorem sw_validIndicator_opNorm_le {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    {G : (swAffCurve p a b).Point}
    [Fact n.Prime] (hn3 : 3 < n) (hord : addOrderOf G = n)
    (hwin : (1 : ℝ) + (p : ℝ) + (2 + 3 * Real.log p) * Real.sqrt p < 2 * (n : ℝ))
    {a_bits b_bits : ℕ} (hXY_le : 2 ^ (a_bits + b_bits) ≤ p) :
    let V := swValidSet (n := n) G a_bits b_bits 0
    let M_chi : Matrix (Fin (2 ^ a_bits)) (Fin (2 ^ b_bits)) ℝ :=
      Matrix.of fun u v => if (u, v) ∈ V then 1 else -1
    HasOpNormLe M_chi
      (Real.sqrt ((2 ^ a_bits : ℝ) + ((2 ^ b_bits - 1 : ℕ) : ℝ) *
        ((5 + 6 * Real.log (p : ℝ)) * Real.sqrt (p : ℝ)))) ∧
    (∀ v : Fin (2 ^ b_bits),
      ((V.filter fun q => q.2 = v).card : ℝ) ≤
        ((2 ^ a_bits : ℝ) + (2 + 3 * Real.log (p : ℝ)) * Real.sqrt (p : ℝ)) / 2) := by
  extract_lets V M_chi
  classical
  have hn_prime : Nat.Prime n := Fact.out
  obtain ⟨_, hcubic_ne, hiff⟩ := weierstrass_cofactor_one_of_weil hp5 hdisc hn_prime hn3 hord hwin
  let X := 2 ^ a_bits
  let Y := 2 ^ b_bits
  have hXY_prod : X * Y ≤ p := by rw [← pow_add]; exact hXY_le
  have hX_le_p : X ≤ p := le_trans (Nat.le_mul_of_pos_right X (Nat.two_pow_pos b_bits)) hXY_prod
  -- On every `(u, v)`, `u + X * v < X * Y ≤ p`, so `M_chi u v = quadraticChar(g(u + X * v))`!
  have huv_lt : ∀ (u : Fin X) (v : Fin Y), u.val + X * v.val < p := fun u v => by
    have h1 : u.val + X * v.val < X * Y := by
      calc u.val + X * v.val < X + X * v.val := Nat.add_lt_add_right u.isLt _
        _ = X * (v.val + 1) := by ring
        _ ≤ X * Y := Nat.mul_le_mul_left X v.isLt
    exact lt_of_lt_of_le h1 hXY_prod
  have hchi_eq : ∀ (u : Fin X) (v : Fin Y),
      M_chi u v = (quadraticChar (ZMod p)
        ((((u.val : ZMod p) + ((X * v.val : ℕ) : ZMod p)) ^ 3 +
          a * ((u.val : ZMod p) + ((X * v.val : ℕ) : ZMod p)) + b)) : ℝ) := fun u v => by
    have hlt := huv_lt u v
    have hcast : ((u.val + X * v.val : ℕ) : ZMod p) = (u.val : ZMod p) + ((X * v.val : ℕ) : ZMod p) := by
      push_cast; ring
    have hmem_iff : (u, v) ∈ V ↔
        quadraticChar (ZMod p) (((u.val + X * v.val : ℕ) : ZMod p) ^ 3 +
          a * ((u.val + X * v.val : ℕ) : ZMod p) + b) = 1 := by
      change ((u : Fin (2 ^ a_bits)), (v : Fin (2 ^ b_bits))) ∈ swValidSet (n := n) G a_bits b_bits 0 ↔ _
      rw [mem_swValidSet]
      simp only [mul_zero, add_zero]
      rw [and_iff_right hlt]
      exact hiff _
    dsimp only [M_chi]; simp only [Matrix.of_apply]
    rw [← hcast]
    by_cases hmem : (u, v) ∈ V
    · simp only [hmem, ↓reduceIte]
      rw [hmem_iff.mp hmem]; simp
    · simp only [hmem, ↓reduceIte]
      have hne1 : quadraticChar (ZMod p) (((u.val + X * v.val : ℕ) : ZMod p) ^ 3 +
          a * ((u.val + X * v.val : ℕ) : ZMod p) + b) ≠ 1 := fun h1 => hmem (hmem_iff.mpr h1)
      have hne0 : ((u.val + X * v.val : ℕ) : ZMod p) ^ 3 +
          a * ((u.val + X * v.val : ℕ) : ZMod p) + b ≠ 0 := hcubic_ne _
      have hnsq : ¬ IsSquare (((u.val + X * v.val : ℕ) : ZMod p) ^ 3 +
          a * ((u.val + X * v.val : ℕ) : ZMod p) + b) := fun hsq =>
        hne1 ((quadraticChar_one_iff_isSquare hne0).mpr hsq)
      rw [quadraticChar_neg_one_iff_not_isSquare.mpr hnsq]; norm_num
  constructor
  · -- Gershgorin bound on `M_chi`: diagonal = `X`, off-diagonal `≤ (Y - 1) * (5 + 6 log p) √p`!
    have hdiag : ∀ v : Fin Y, ∑ u : Fin X, M_chi u v * M_chi u v ≤ (X : ℝ) := fun v => by
      have h1 : ∀ u : Fin X, M_chi u v * M_chi u v = 1 := fun u => by
        dsimp only [M_chi]; simp only [Matrix.of_apply]; split_ifs <;> norm_num
      simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact le_rfl
    have hoff : ∀ v₁ : Fin Y, ∑ v₂ ∈ Finset.univ.erase v₁, |∑ u : Fin X, M_chi u v₁ * M_chi u v₂| ≤
        ((Y - 1 : ℕ) : ℝ) * ((5 + 6 * Real.log (p : ℝ)) * Real.sqrt (p : ℝ)) := fun v₁ => by
      have hcard_er : (Finset.univ.erase v₁).card = Y - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      calc _ ≤ ∑ _v₂ ∈ Finset.univ.erase v₁, ((5 + 6 * Real.log (p : ℝ)) * Real.sqrt (p : ℝ)) := by
            refine Finset.sum_le_sum fun v₂ hv₂ => ?_
            have hne : v₂ ≠ v₁ := (Finset.mem_erase.mp hv₂).1
            have hc_ne : ((X * v₁.val : ℕ) : ZMod p) ≠ ((X * v₂.val : ℕ) : ZMod p) := by
              intro heq
              have hlt1 : X * v₁.val < p := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left v₁.isLt (Nat.two_pow_pos a_bits)) hXY_prod
              have hlt2 : X * v₂.val < p := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left v₂.isLt (Nat.two_pow_pos a_bits)) hXY_prod
              have hnat : X * v₁.val = X * v₂.val := by
                have hv := congrArg ZMod.val heq
                rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
              exact hne (Fin.ext (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a_bits) hnat).symm)
            simp_rw [hchi_eq]
            exact weierstrass_pair_fin_quadChar_le hp5 hdisc hc_ne hX_le_p
        _ = ((Y - 1 : ℕ) : ℝ) * ((5 + 6 * Real.log (p : ℝ)) * Real.sqrt (p : ℝ)) := by
            rw [Finset.sum_const, hcard_er, nsmul_eq_mul]
    have hnn_off : 0 ≤ ((Y - 1 : ℕ) : ℝ) * ((5 + 6 * Real.log (p : ℝ)) * Real.sqrt (p : ℝ)) := by
      have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
      positivity
    have hXcast : (X : ℝ) = (2 : ℝ) ^ a_bits := by dsimp only [X]; push_cast; rfl
    rw [← hXcast]
    exact hasOpNormLe_of_gram_gershgorin M_chi (X : ℝ)
      (((Y - 1 : ℕ) : ℝ) * ((5 + 6 * Real.log (p : ℝ)) * Real.sqrt (p : ℝ)))
      (by positivity) hdiag hoff
  · -- Per-column degree bound: `deg(v) = (X + ∑_u M_chi u v) / 2 ≤ (X + (2 + 3 log p) √p) / 2`!
    intro v
    have hdeg_eq : 2 * ((V.filter fun q => q.2 = v).card : ℝ) - (X : ℝ) = ∑ u : Fin X, M_chi u v := by
      have hcard_eq : (V.filter fun q => q.2 = v).card =
          (Finset.univ.filter fun u : Fin X => (u, v) ∈ V).card := by
        refine Finset.card_bij (fun q _ => q.1) ?_ ?_ ?_
        · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; rw [← hq.2]; exact hq.1
        · intro q₁ h₁ q₂ h₂ h; exact Prod.ext h ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
        · intro u hu; exact ⟨(u, v), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).2, rfl⟩, rfl⟩
      rw [hcard_eq]
      have hsplit : ∀ u : Fin X, M_chi u v = 2 * (if (u, v) ∈ V then (1 : ℝ) else 0) - 1 := fun u => by
        dsimp only [M_chi]; simp only [Matrix.of_apply]; split_ifs <;> ring
      simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hweil := weierstrass_cubic_fin_quadChar_le hp5 (c := ((X * v.val : ℕ) : ZMod p)) hdisc hX_le_p
    have hsum_eq : (∑ u : Fin X, M_chi u v) =
        ∑ u : Fin X, (quadraticChar (ZMod p) (((u.val : ZMod p) + ((X * v.val : ℕ) : ZMod p)) ^ 3 +
          a * ((u.val : ZMod p) + ((X * v.val : ℕ) : ZMod p)) + b) : ℝ) :=
      Finset.sum_congr rfl fun u _ => hchi_eq u v
    rw [← hsum_eq] at hweil
    have hle := (abs_le.mp hweil).2
    have hXcast : (X : ℝ) = ((2 : ℝ) ^ a_bits) := by dsimp only [X]; push_cast; rfl
    linarith

/-- Reusable real-arithmetic helper: `Real.log (2 ^ k) ≤ k * 0.6932`. -/
private theorem log_two_pow_le (k : ℕ) : Real.log ((2 : ℝ) ^ k) ≤ (k : ℝ) * 0.6932 := by
  rw [Real.log_pow]
  have hlog2 : Real.log 2 < 0.6932 := by linarith [Real.log_two_lt_d9]
  nlinarith

/-- Reusable helper: turn `HasOpNormLe (swValidLsbMatrix G a_bits b_bits 0 α) B` into BOTH
`Depth2MajCircuit` (`MAJ_s ∘ RealLTF`) AND `Depth2ThrCircuit` (`THR_s ∘ THR`) floors! -/
private theorem sw_lowBits_maj_and_thr_of_opNorm {p n bitw a_bits b_bits : ℕ} [Fact p.Prime]
    {a b : ZMod p} {G : (swAffCurve p a b).Point}
    (hbw : a_bits + b_bits ≤ bitw)
    (α : ZMod n) {B : ℝ}
    (hOp : HasOpNormLe (swValidLsbMatrix (n := n) G a_bits b_bits 0 α) B)
    (hlt : B * Real.sqrt ((2 : ℝ) ^ (a_bits + b_bits)) < ((swValidSet (n := n) G a_bits b_bits 0).card : ℝ)) :
    (∀ {s : ℕ} (C : Depth2MajCircuit bitw s),
      (∀ q ∈ swValidSet (n := n) G a_bits b_bits 0,
        C.eval (splitLowBits a_bits b_bits bitw 0 q.1 q.2) =
          swLsbAtGen (n := n) G α (q.1.val + 2 ^ a_bits * q.2.val)) →
      ((swValidSet (n := n) G a_bits b_bits 0).card : ℝ) ≤
        (s : ℝ) * (stairConst (2 ^ b_bits) + 1) * B * Real.sqrt ((2 : ℝ) ^ (a_bits + b_bits))) ∧
    (∀ {s : ℕ} (C : Depth2ThrCircuit bitw s),
      (∀ q ∈ swValidSet (n := n) G a_bits b_bits 0,
        C.eval (splitLowBits a_bits b_bits bitw 0 q.1 q.2) =
          swLsbAtGen (n := n) G α (q.1.val + 2 ^ a_bits * q.2.val)) →
      1 ≤ s ∧ ((swValidSet (n := n) G a_bits b_bits 0).card : ℝ) ≤
        (murogaWeightBound s : ℝ) * (stairConst (2 ^ b_bits) + 1) * B *
          Real.sqrt ((2 : ℝ) ^ (a_bits + b_bits))) := by
  have _ := hbw
  set V := swValidSet (n := n) G a_bits b_bits 0
  let f : Fin (2 ^ a_bits) → Fin (2 ^ b_bits) → Bool :=
    fun u v => swLsbAtGen (n := n) G α (u.val + 2 ^ a_bits * v.val)
  have hOp' : HasOpNormLe (partialSignMatrix V f) B := by
    simpa [swValidLsbMatrix, f, V] using hOp
  have hcardXY : (Fintype.card (Fin (2 ^ a_bits)) : ℝ) * (Fintype.card (Fin (2 ^ b_bits)) : ℝ) =
      (2 : ℝ) ^ (a_bits + b_bits) := by simp [pow_add]
  obtain ⟨htrue, hfalse⟩ := exists_true_false_of_hasOpNormLe V f hOp' (by rw [hcardXY]; exact hlt)
  have : Nonempty (Fin (2 ^ b_bits)) := ⟨⟨0, Nat.two_pow_pos b_bits⟩⟩
  constructor
  · intro s C hC
    let M := (depth2MajToSeparableLowBits a_bits b_bits 0 C).toThrOfLTF
    have hM : ∀ q ∈ V, M.eval q.1 q.2 = f q.1 q.2 := fun q hq => by
      dsimp only [M]
      rw [MajOfLTF.eval_toThrOfLTF, depth2MajToSeparableLowBits_eval]
      exact hC q hq
    have hbound := partial_thrOfLTF_weightSum_lower_opNorm_right V M f B hOp' hM htrue hfalse
    rw [MajOfLTF.weightSum_toThrOfLTF, hcardXY, Fintype.card_fin] at hbound
    exact hbound
  · intro s C hC
    let R := RealThrOfLTF.ofDepth2ThrLowBits a_bits b_bits 0 C
    have hR : ∀ q ∈ V, R.eval q.1 q.2 = f q.1 q.2 := fun q hq => by
      rw [RealThrOfLTF.ofDepth2ThrLowBits_eval]
      exact hC q hq
    obtain ⟨hs1, _, hop⟩ := partial_valid_only_thrOfThr_floor V R f B hOp' hR htrue hfalse
    rw [hcardXY, Fintype.card_fin] at hop
    exact ⟨hs1, hop⟩

/-- Symbolic power-of-2 fourth-root helper (avoids evaluating huge powers in `norm_num`):
if `0 ≤ x ≤ c * 2^(4*k)` and `c ≤ r^4` (`0 ≤ r`), then `x^(1/4) ≤ r * 2^k`. -/
private theorem rpow_quarter_le_mul_two_pow {x c r : ℝ} {k : ℕ}
    (hx : 0 ≤ x) (hr : 0 ≤ r) (hxc : x ≤ c * (2 : ℝ) ^ (4 * k)) (hcr : c ≤ r ^ 4) :
    x ^ ((1 : ℝ) / 4) ≤ r * (2 : ℝ) ^ k := by
  have h1 : x ≤ (r * (2 : ℝ) ^ k) ^ (4 : ℕ) := by
    calc x ≤ c * (2 : ℝ) ^ (4 * k) := hxc
      _ ≤ r ^ 4 * (2 : ℝ) ^ (4 * k) := mul_le_mul_of_nonneg_right hcr (by positivity)
      _ = (r * (2 : ℝ) ^ k) ^ (4 : ℕ) := by rw [mul_pow, ← pow_mul, mul_comm k 4]
  have h2 := Real.rpow_le_rpow hx h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)] at h2
  norm_num at h2
  exact h2

/-- Symbolic power-of-2 square-root helper: if `x ≤ c * 2^(2*k)` and `c ≤ r^2` (`0 ≤ r`),
then `√x ≤ r * 2^k`. -/
private theorem sqrt_le_mul_two_pow {x c r : ℝ} {k : ℕ}
    (hr : 0 ≤ r) (hxc : x ≤ c * (2 : ℝ) ^ (2 * k)) (hcr : c ≤ r ^ 2) :
    Real.sqrt x ≤ r * (2 : ℝ) ^ k := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  calc x ≤ c * (2 : ℝ) ^ (2 * k) := hxc
    _ ≤ r ^ 2 * (2 : ℝ) ^ (2 * k) := mul_le_mul_of_nonneg_right hcr (by positivity)
    _ = (r * (2 : ℝ) ^ k) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm k 2]

/-- Symbolic power-of-2 lower bound on `√(2^(2*k + 1))`: `1.41 * 2^k ≤ √(2^(2*k + 1))`. -/
private theorem mul_two_pow_le_sqrt_two_pow_odd (k : ℕ) :
    (1.41 : ℝ) * (2 : ℝ) ^ k ≤ Real.sqrt ((2 : ℝ) ^ (2 * k + 1)) := by
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity), mul_pow, ← pow_mul, mul_comm k 2, pow_succ (2 : ℝ) (2 * k)]
  have h1 : ((1.41 : ℝ) ^ 2) ≤ 2 := by norm_num
  have h2 : (2 : ℝ) ^ (2 * k) * 2 = 2 * (2 : ℝ) ^ (2 * k) := by ring
  rw [h2]; exact mul_le_mul_of_nonneg_right h1 (by positivity)

open Classical in
/-- Polymorphic trivial column-card bound `≤ 2^a_bits` (avoids evaluating concrete `2^a_bits`!). -/
private theorem swValidSet_col_card_le_two_pow {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    (G : (swAffCurve p a b).Point) (a_bits b_bits hi : ℕ) (v : Fin (2 ^ b_bits)) :
    (((swValidSet (n := n) G a_bits b_bits hi).filter fun q => q.2 = v).card : ℝ) ≤
      ((2 ^ a_bits : ℕ) : ℝ) := by
  have hcard : ((swValidSet (n := n) G a_bits b_bits hi).filter fun q => q.2 = v).card ≤ 2 ^ a_bits :=
    (Finset.card_le_card_of_injOn (fun q : Fin (2 ^ a_bits) × Fin (2 ^ b_bits) => q.1)
      (fun _ _ => Finset.mem_univ _)
      (fun q₁ h₁ q₂ h₂ h => Prod.ext h
        ((Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2.trans
          (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2.symm))).trans
      (by rw [Finset.card_univ, Fintype.card_fin])
  exact_mod_cast hcard

open Classical in
/-- **Bitcoin `secp256k1` Concrete Zero-Weil `MAJ_s ∘ RealLTF` & Unrestricted `THR_s ∘ THR` Floor:**
For **at least `(Secp256k1.n - 1) / 2` (`≥ 50%`) of ALL generators `G' = α⁻¹ • G`** of Bitcoin
`secp256k1`, with **ZERO Stepanov–Weil character sums**:
1. `HasOpNormLe (swValidLsbMatrix Secp256k1.G 129 127 0 α) (2 ^ 105)`,
2. Every `Depth2MajCircuit 256 s` (`MAJ_s ∘ RealLTF`) computing `lsb_{G'}` on valid even-`y`
   `secp256k1` keys satisfies **`94000 < s`** (hence **`2 ^ 16 < s`**!),
3. Every completely unrestricted `Depth2ThrCircuit 256 s` (`THR_s ∘ THR`, arbitrary real weights on
   BOTH layers!) computing `lsb_{G'}` on valid even-`y` `secp256k1` keys satisfies **`13 ≤ s`**! -/
theorem secp256k1_generator_avg_lsb_maj_and_thr_floor :
    let G : (swAffCurve Secp256k1.p 0 7).Point := Secp256k1.G
    (Secp256k1.n - 1) / 2 ≤ ((Finset.univ.erase (0 : ZMod Secp256k1.n)).filter fun α =>
      HasOpNormLe (swValidLsbMatrix (n := Secp256k1.n) G 129 127 0 α) ((2 : ℝ) ^ (105 : ℕ)) ∧
      (∀ {s : ℕ} (C : Depth2MajCircuit 256 s),
        (∀ q ∈ swValidSet (n := Secp256k1.n) G 129 127 0,
          C.eval (splitLowBits 129 127 256 0 q.1 q.2) =
            swLsbAtGen (n := Secp256k1.n) G α (q.1.val + 2 ^ 129 * q.2.val)) →
        94000 < s ∧ 2 ^ 16 < s) ∧
      (∀ {s : ℕ} (C : Depth2ThrCircuit 256 s),
        (∀ q ∈ swValidSet (n := Secp256k1.n) G 129 127 0,
          C.eval (splitLowBits 129 127 256 0 q.1 q.2) =
            swLsbAtGen (n := Secp256k1.n) G α (q.1.val + 2 ^ 129 * q.2.val)) →
        13 ≤ s)).card := by
  extract_lets G
  have hp5 : 5 ≤ Secp256k1.p := by decide
  have hn3 : 3 < Secp256k1.n := by decide
  have hord : addOrderOf G = Secp256k1.n := secp256k1_addOrderOf_G
  have hp_le : Secp256k1.p ≤ 2 ^ (129 + 127) := by decide
  have hVcard : (swValidSet (n := Secp256k1.n) G 129 127 0).card = (Secp256k1.n - 1) / 2 :=
    swValidSet_full_card hp5 Secp256k1.n_prime hn3 hord hp_le
  have hcol : ∀ v : Fin (2 ^ 127),
      (((swValidSet (n := Secp256k1.n) G 129 127 0).filter fun q => q.2 = v).card : ℝ) ≤
        ((2 ^ 129 : ℕ) : ℝ) := swValidSet_col_card_le_two_pow G 129 127 0
  have hgen := (generator_avg_lsb_opNorm_le hp5 hn3 hord 129 127 0 ((2 ^ 129 : ℕ) : ℝ)
    (by positivity) hcol).2
  set B_avg : ℝ :=
    ((2 / Real.pi) * (Real.log (Secp256k1.n : ℝ) + 2)) *
      (((Secp256k1.n : ℝ) / ((Secp256k1.n - 1 : ℕ) : ℝ)) *
        ((swValidSet (n := Secp256k1.n) G 129 127 0).card : ℝ) *
        (((2 ^ 129 : ℕ) : ℝ) + 4 * ((2 ^ 127 - 1 : ℕ) : ℝ))) ^ ((1 : ℝ) / 4)
  -- Symbolic power-of-2 upper bound: `2 * B_avg ≤ 276 * 2^96` (and `≤ 2^105`).
  have hB_num : 2 * B_avg ≤ (276 : ℝ) * (2 : ℝ) ^ (96 : ℕ) := by
    have hL1 : (2 / Real.pi) * (Real.log (Secp256k1.n : ℝ) + 2) ≤ 115 := by
      have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
      have hn_lt : (Secp256k1.n : ℝ) ≤ (2 : ℝ) ^ (256 : ℕ) := by
        exact_mod_cast (by decide : Secp256k1.n ≤ 2 ^ 256)
      have hlogn : Real.log (Secp256k1.n : ℝ) ≤ 256 * 0.6932 :=
        (Real.log_le_log (by positivity) hn_lt).trans (log_two_pow_le 256)
      rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos]
      have h1 : (2 : ℝ) * (Real.log (Secp256k1.n : ℝ) + 2) ≤ 359 := by linarith only [hlogn]
      have h2 : (359 : ℝ) ≤ 115 * Real.pi := by linarith only [hpi]
      exact h1.trans h2
    have hrad : ((Secp256k1.n : ℝ) / ((Secp256k1.n - 1 : ℕ) : ℝ)) *
        ((swValidSet (n := Secp256k1.n) G 129 127 0).card : ℝ) *
        (((2 ^ 129 : ℕ) : ℝ) + 4 * ((2 ^ 127 - 1 : ℕ) : ℝ)) ≤ 2 * (2 : ℝ) ^ (4 * 96 : ℕ) := by
      rw [hVcard]
      have hV_le : (((Secp256k1.n - 1) / 2 : ℕ) : ℝ) ≤ ((Secp256k1.n - 1 : ℕ) : ℝ) / 2 := by
        rw [le_div_iff₀ two_pos]; exact_mod_cast Nat.div_mul_le_self (Secp256k1.n - 1) 2
      have hn_le : (Secp256k1.n : ℝ) ≤ (2 : ℝ) ^ (256 : ℕ) := by
        exact_mod_cast (by decide : Secp256k1.n ≤ 2 ^ 256)
      have hfac_le : ((2 ^ 129 : ℕ) : ℝ) + 4 * ((2 ^ 127 - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (130 : ℕ) := by
        have hnat : 2 ^ 129 + 4 * (2 ^ 127 - 1) ≤ 2 ^ 130 := by omega
        exact_mod_cast hnat
      have hn1_pos : (0 : ℝ) < ((Secp256k1.n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hprod1 : ((Secp256k1.n : ℝ) / ((Secp256k1.n - 1 : ℕ) : ℝ)) *
          (((Secp256k1.n - 1) / 2 : ℕ) : ℝ) ≤ (Secp256k1.n : ℝ) / 2 := by
        calc _ ≤ ((Secp256k1.n : ℝ) / ((Secp256k1.n - 1 : ℕ) : ℝ)) * (((Secp256k1.n - 1 : ℕ) : ℝ) / 2) :=
              mul_le_mul_of_nonneg_left hV_le (by positivity)
          _ = (Secp256k1.n : ℝ) / 2 := by field_simp [hn1_pos.ne']
      calc _ ≤ ((Secp256k1.n : ℝ) / 2) * (2 : ℝ) ^ (130 : ℕ) :=
            mul_le_mul hprod1 hfac_le (by positivity) (by positivity)
        _ ≤ ((2 : ℝ) ^ (256 : ℕ) / 2) * (2 : ℝ) ^ (130 : ℕ) := by gcongr
        _ = 2 * (2 : ℝ) ^ (4 * 96 : ℕ) := by
            rw [div_mul_eq_mul_div, ← pow_add, show 256 + 130 = (4 * 96) + 2 by decide, pow_add]
            generalize (2 : ℝ) ^ (4 * 96 : ℕ) = P; ring
    have hq_le : (((Secp256k1.n : ℝ) / ((Secp256k1.n - 1 : ℕ) : ℝ)) *
        ((swValidSet (n := Secp256k1.n) G 129 127 0).card : ℝ) *
        (((2 ^ 129 : ℕ) : ℝ) + 4 * ((2 ^ 127 - 1 : ℕ) : ℝ))) ^ ((1 : ℝ) / 4) ≤
        (1.20 : ℝ) * (2 : ℝ) ^ (96 : ℕ) :=
      rpow_quarter_le_mul_two_pow (by positivity) (by norm_num) hrad (by norm_num)
    have hB_le : B_avg ≤ 115 * ((1.20 : ℝ) * (2 : ℝ) ^ (96 : ℕ)) :=
      mul_le_mul hL1 hq_le (Real.rpow_nonneg (by positivity) _) (by norm_num)
    have h2B := mul_le_mul_of_nonneg_left hB_le zero_le_two
    have hrhs : 2 * (115 * ((1.20 : ℝ) * (2 : ℝ) ^ (96 : ℕ))) = (276 : ℝ) * (2 : ℝ) ^ (96 : ℕ) := by ring
    exact h2B.trans_eq hrhs
  have hB_le_2pow105 : 2 * B_avg ≤ (2 : ℝ) ^ (105 : ℕ) := by
    refine hB_num.trans ?_
    rw [show (105 : ℕ) = 9 + 96 by decide, pow_add]
    have h276 : (276 : ℝ) ≤ (2 : ℝ) ^ (9 : ℕ) := by norm_num
    exact mul_le_mul_of_nonneg_right h276 (by positivity)
  have hsc : stairConst (2 ^ 127) + 1 ≤ 59 := by
    have h1 := stairConst_two_pow_le 127 (by decide)
    have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have hpi_hi : Real.pi < 3.1416 := Real.pi_lt_d4
    have hlog2 : Real.log 2 < 0.6932 := by linarith [Real.log_two_lt_d9]
    have h4pi : 4 / Real.pi ≤ 1.2733 := by rw [div_le_iff₀ Real.pi_pos]; linarith only [hpi_lo]
    have hpi14 : Real.pi / 14 ≤ 0.2245 := by linarith only [hpi_hi]
    have hpar : 1 + (1 / 2 : ℝ) * ((127 - 1 : ℕ) : ℝ) * Real.log 2 ≤ 44.68 := by
      have : ((127 - 1 : ℕ) : ℝ) = 126 := by norm_num
      rw [this]; linarith only [hlog2]
    have hpar_nn : 0 ≤ 1 + (1 / 2 : ℝ) * ((127 - 1 : ℕ) : ℝ) * Real.log 2 := by
      have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num); positivity
    have hmul : (4 / Real.pi) * (1 + (1 / 2 : ℝ) * ((127 - 1 : ℕ) : ℝ) * Real.log 2) ≤ 57 :=
      (mul_le_mul h4pi hpar hpar_nn (by norm_num)).trans (by norm_num)
    calc stairConst (2 ^ 127) + 1
        ≤ ((4 / Real.pi) * (1 + (1 / 2 : ℝ) * ((127 - 1 : ℕ) : ℝ) * Real.log 2) + Real.pi / 14) + 1 :=
          add_le_add h1 le_rfl
      _ ≤ (57 + 0.2245) + 1 := add_le_add (add_le_add hmul hpi14) le_rfl
      _ ≤ 59 := by norm_num
  have hV_lo : (31 : ℝ) * (2 : ℝ) ^ (250 : ℕ) ≤
      ((swValidSet (n := Secp256k1.n) G 129 127 0).card : ℝ) := by
    rw [hVcard]
    have hnat : 31 * 2 ^ 250 ≤ (Secp256k1.n - 1) / 2 := by decide
    exact_mod_cast hnat
  have hsqrt256 : Real.sqrt ((2 : ℝ) ^ (129 + 127)) = (2 : ℝ) ^ (128 : ℕ) := by
    rw [show (129 + 127 : ℕ) = 128 * 2 by decide, pow_mul, Real.sqrt_sq (by positivity)]
  refine hgen.trans (Finset.card_le_card fun α hα => ?_)
  rw [Finset.mem_filter] at hα ⊢
  refine ⟨hα.1, ?_⟩
  have hOp_raw : HasOpNormLe (swValidLsbMatrix (n := Secp256k1.n) G 129 127 0 α) ((276 : ℝ) * (2 : ℝ) ^ (96 : ℕ)) :=
    ⟨by positivity, fun v => (hα.2.2 v).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hα.2.1 hB_num 2)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))⟩
  have hOp_105 : HasOpNormLe (swValidLsbMatrix (n := Secp256k1.n) G 129 127 0 α) ((2 : ℝ) ^ (105 : ℕ)) :=
    ⟨by positivity, fun v => (hα.2.2 v).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hα.2.1 hB_le_2pow105 2)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))⟩
  have hpow_fac : (2 : ℝ) ^ (250 : ℕ) = (2 : ℝ) ^ (26 : ℕ) * ((2 : ℝ) ^ (96 : ℕ) * (2 : ℝ) ^ (128 : ℕ)) := by
    rw [← pow_add, ← pow_add]
  have hlt_V : ((276 : ℝ) * (2 : ℝ) ^ (96 : ℕ)) * Real.sqrt ((2 : ℝ) ^ (129 + 127)) <
      ((swValidSet (n := Secp256k1.n) G 129 127 0).card : ℝ) := by
    rw [hsqrt256]
    have h1 : (276 : ℝ) < 31 * (2 : ℝ) ^ (26 : ℕ) := by norm_num
    have h2 : (276 : ℝ) * ((2 : ℝ) ^ (96 : ℕ) * (2 : ℝ) ^ (128 : ℕ)) <
        (31 * (2 : ℝ) ^ (26 : ℕ)) * ((2 : ℝ) ^ (96 : ℕ) * (2 : ℝ) ^ (128 : ℕ)) :=
      mul_lt_mul_of_pos_right h1 (by positivity)
    rw [mul_assoc, ← hpow_fac] at h2
    linarith
  obtain ⟨hMaj, hThr⟩ := sw_lowBits_maj_and_thr_of_opNorm (bitw := 256) (by decide) α hOp_raw hlt_V
  have hden_le : (stairConst (2 ^ 127) + 1) * ((276 : ℝ) * (2 : ℝ) ^ (96 : ℕ)) * (2 : ℝ) ^ (128 : ℕ) ≤
      (59 * 276 : ℝ) * ((2 : ℝ) ^ (96 : ℕ) * (2 : ℝ) ^ (128 : ℕ)) := by
    have h1 : (stairConst (2 ^ 127) + 1) * ((276 : ℝ) * (2 : ℝ) ^ (96 : ℕ)) * (2 : ℝ) ^ (128 : ℕ) =
        ((stairConst (2 ^ 127) + 1) * 276) * ((2 : ℝ) ^ (96 : ℕ) * (2 : ℝ) ^ (128 : ℕ)) := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hnum_gt : (120000 : ℝ) * (59 * 276 : ℝ) < 31 * (2 : ℝ) ^ (26 : ℕ) := by norm_num
  refine ⟨hOp_105, ?_, ?_⟩
  · intro s C hC
    have hs := hMaj C hC
    rw [hsqrt256] at hs
    have hs1 : (31 * (2 : ℝ) ^ (26 : ℕ)) * ((2 : ℝ) ^ (96 : ℕ) * (2 : ℝ) ^ (128 : ℕ)) ≤
        ((s : ℝ) * (59 * 276 : ℝ)) * ((2 : ℝ) ^ (96 : ℕ) * (2 : ℝ) ^ (128 : ℕ)) := by
      have hL : (31 * (2 : ℝ) ^ (26 : ℕ)) * ((2 : ℝ) ^ (96 : ℕ) * (2 : ℝ) ^ (128 : ℕ)) =
          31 * (2 : ℝ) ^ (250 : ℕ) := by rw [mul_assoc, ← hpow_fac]
      have hR : (s : ℝ) * (stairConst (2 ^ 127) + 1) * ((276 : ℝ) * (2 : ℝ) ^ (96 : ℕ)) * (2 : ℝ) ^ (128 : ℕ) ≤
          ((s : ℝ) * (59 * 276 : ℝ)) * ((2 : ℝ) ^ (96 : ℕ) * (2 : ℝ) ^ (128 : ℕ)) := by
        have := mul_le_mul_of_nonneg_left hden_le (Nat.cast_nonneg s); linarith
      linarith
    have hcancel := le_of_mul_le_mul_right hs1 (by positivity : (0 : ℝ) < (2 : ℝ) ^ (96 : ℕ) * (2 : ℝ) ^ (128 : ℕ))
    have hgt_nat : 120000 < s := by exact_mod_cast (lt_of_mul_lt_mul_right (lt_of_lt_of_le hnum_gt hcancel) (by norm_num : (0 : ℝ) ≤ (59 * 276 : ℝ)))
    exact ⟨by omega, by omega⟩
  · intro s C hC
    obtain ⟨_, hs⟩ := hThr C hC
    rw [hsqrt256] at hs
    have hs1 : (31 * (2 : ℝ) ^ (26 : ℕ)) * ((2 : ℝ) ^ (96 : ℕ) * (2 : ℝ) ^ (128 : ℕ)) ≤
        ((murogaWeightBound s : ℝ) * (59 * 276 : ℝ)) * ((2 : ℝ) ^ (96 : ℕ) * (2 : ℝ) ^ (128 : ℕ)) := by
      have hL : (31 * (2 : ℝ) ^ (26 : ℕ)) * ((2 : ℝ) ^ (96 : ℕ) * (2 : ℝ) ^ (128 : ℕ)) =
          31 * (2 : ℝ) ^ (250 : ℕ) := by rw [mul_assoc, ← hpow_fac]
      have hR : (murogaWeightBound s : ℝ) * (stairConst (2 ^ 127) + 1) *
            ((276 : ℝ) * (2 : ℝ) ^ (96 : ℕ)) * (2 : ℝ) ^ (128 : ℕ) ≤
          ((murogaWeightBound s : ℝ) * (59 * 276 : ℝ)) * ((2 : ℝ) ^ (96 : ℕ) * (2 : ℝ) ^ (128 : ℕ)) := by
        have := mul_le_mul_of_nonneg_left hden_le (Nat.cast_nonneg (murogaWeightBound s)); linarith
      linarith
    have hcancel := le_of_mul_le_mul_right hs1 (by positivity : (0 : ℝ) < (2 : ℝ) ^ (96 : ℕ) * (2 : ℝ) ^ (128 : ℕ))
    have hmw_gt : 120000 < murogaWeightBound s := by
      exact_mod_cast (lt_of_mul_lt_mul_right (lt_of_lt_of_le hnum_gt hcancel) (by norm_num : (0 : ℝ) ≤ (59 * 276 : ℝ)))
    by_contra hlt13
    have hmw_le : murogaWeightBound s ≤ murogaWeightBound 12 := murogaWeightBound_mono (by omega)
    have hmw12 : murogaWeightBound 12 ≤ 51000 := by
      by_contra hgt
      have hsq := murogaWeightBound_sq_mul_four_pow_le 12
      have hlt : 12 ^ 2 * (12 + 1) ^ (12 + 1) < 51000 ^ 2 * 4 ^ 12 := by decide
      have hge : 51000 ^ 2 * 4 ^ 12 ≤ (murogaWeightBound 12) ^ 2 * 4 ^ 12 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (le_of_not_ge hgt) 2)
      exact absurd (lt_of_le_of_lt (hge.trans hsq) hlt) (lt_irrefl _)
    omega

open Classical in
/-- **General Unbalanced Total-Extension `signRank` Engine (Shared Across `secp256k1`, `secp384k1`,
and `P-521`!):** Combines `generator_avg_lsb_opNorm_le` (with Weil degree halving `D_col`) +
`sw_validIndicator_opNorm_le` + `partial_to_total_forster_signRank_lb`! -/
theorem sw_generator_avg_total_signRank_lb {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} (hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    {G : (swAffCurve p a b).Point}
    [Fact n.Prime] (hn3 : 3 < n) (hord : addOrderOf G = n)
    (hwin : (1 : ℝ) + (p : ℝ) + (2 + 3 * Real.log p) * Real.sqrt p < 2 * (n : ℝ))
    (a_bits b_bits : ℕ) (hXY_le : 2 ^ (a_bits + b_bits) ≤ p) :
    let V := swValidSet (n := n) G a_bits b_bits 0
    let D_col : ℝ := ((2 ^ a_bits : ℝ) + (2 + 3 * Real.log (p : ℝ)) * Real.sqrt (p : ℝ)) / 2
    let B_lsb50 : ℝ := 2 * ((2 / Real.pi) * (Real.log (n : ℝ) + 2)) *
      (((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * ((2 ^ b_bits : ℝ) * D_col) *
        (D_col + 4 * ((2 ^ b_bits - 1 : ℕ) : ℝ))) ^ ((1 : ℝ) / 4)
    let B_chi : ℝ := Real.sqrt ((2 ^ a_bits : ℝ) + ((2 ^ b_bits - 1 : ℕ) : ℝ) *
      ((5 + 6 * Real.log (p : ℝ)) * Real.sqrt (p : ℝ)))
    (n - 1) / 2 ≤ ((Finset.univ.erase (0 : ZMod n)).filter fun α =>
      ∀ (F : Fin (2 ^ a_bits) → Fin (2 ^ b_bits) → Bool),
        (∀ q ∈ V, F q.1 q.2 = swLsbAtGen (n := n) G α (q.1.val + 2 ^ a_bits * q.2.val)) →
        Real.sqrt ((2 : ℝ) ^ (a_bits + b_bits)) / (2 * B_lsb50 + B_chi) ≤
          (signRank (boolSignMatrix F) : ℝ)).card := by
  extract_lets V D_col B_lsb50 B_chi
  obtain ⟨hOpChi, hcol⟩ := sw_validIndicator_opNorm_le hp5 hdisc hn3 hord hwin hXY_le
  have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  have hD_nn : 0 ≤ D_col := by dsimp only [D_col]; positivity
  have hV_ub : (V.card : ℝ) ≤ (2 ^ b_bits : ℝ) * D_col := by
    have hpart : V.card = ∑ v : Fin (2 ^ b_bits), (V.filter fun q => q.2 = v).card := by
      have hbi : V = Finset.univ.biUnion fun v : Fin (2 ^ b_bits) => V.filter fun q => q.2 = v := by
        ext q; simp
      conv_lhs => rw [hbi]
      rw [Finset.card_biUnion]
      intro v₁ _ v₂ _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]; intro q h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart, Nat.cast_sum]
    calc ∑ v : Fin (2 ^ b_bits), ((V.filter fun q => q.2 = v).card : ℝ)
        ≤ ∑ _v : Fin (2 ^ b_bits), D_col := Finset.sum_le_sum fun v _ => hcol v
      _ = (2 ^ b_bits : ℝ) * D_col := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; rfl
  have hgen := (generator_avg_lsb_opNorm_le hp5 hn3 hord a_bits b_bits 0 D_col hD_nn hcol).2
  set B_avg : ℝ := ((2 / Real.pi) * (Real.log (n : ℝ) + 2)) *
    (((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * (V.card : ℝ) *
      (D_col + 4 * ((2 ^ b_bits - 1 : ℕ) : ℝ))) ^ ((1 : ℝ) / 4)
  have h2B_le : 2 * B_avg ≤ B_lsb50 := by
    dsimp only [B_avg, B_lsb50]
    have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hpref : 0 ≤ 2 * ((2 / Real.pi) * (Real.log (n : ℝ) + 2)) := by positivity
    have hrpow : (((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * (V.card : ℝ) *
        (D_col + 4 * ((2 ^ b_bits - 1 : ℕ) : ℝ))) ^ ((1 : ℝ) / 4) ≤
        (((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * ((2 ^ b_bits : ℝ) * D_col) *
        (D_col + 4 * ((2 ^ b_bits - 1 : ℕ) : ℝ))) ^ ((1 : ℝ) / 4) := by
      apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
      have hn_nn : 0 ≤ (n : ℝ) / ((n - 1 : ℕ) : ℝ) := by positivity
      have hfac_nn : 0 ≤ D_col + 4 * ((2 ^ b_bits - 1 : ℕ) : ℝ) := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV_ub hn_nn) hfac_nn
    have h1 := mul_le_mul_of_nonneg_left hrpow hpref
    linarith
  have hBchi_pos : 0 < B_chi := by
    dsimp only [B_chi]
    apply Real.sqrt_pos.mpr
    have h1 : (0 : ℝ) < (2 ^ a_bits : ℝ) := by positivity
    have h2 : (0 : ℝ) ≤ ((2 ^ b_bits - 1 : ℕ) : ℝ) * ((5 + 6 * Real.log (p : ℝ)) * Real.sqrt (p : ℝ)) := by
      positivity
    linarith
  have hBl_nn : 0 ≤ B_lsb50 := by
    dsimp only [B_lsb50]
    have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    positivity
  have hpos_den : 0 < 2 * B_lsb50 + B_chi := by linarith
  have : Nonempty (Fin (2 ^ a_bits)) := ⟨⟨0, Nat.two_pow_pos a_bits⟩⟩
  have : Nonempty (Fin (2 ^ b_bits)) := ⟨⟨0, Nat.two_pow_pos b_bits⟩⟩
  refine hgen.trans (Finset.card_le_card fun α hα => ?_)
  rw [Finset.mem_filter] at hα ⊢
  refine ⟨hα.1, fun F hF => ?_⟩
  have hOpV : HasOpNormLe (swValidLsbMatrix (n := n) G a_bits b_bits 0 α) B_lsb50 :=
    ⟨hBl_nn, fun v => (hα.2.2 v).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hα.2.1 h2B_le 2)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))⟩
  have hMV_eq : ∀ u v, swValidLsbMatrix (n := n) G a_bits b_bits 0 α u v =
      if (u, v) ∈ V then boolSignMatrix F u v else 0 := fun u v => by
    simp only [swValidLsbMatrix, partialSignMatrix, boolSignMatrix, Matrix.of_apply, mul_zero, add_zero]
    by_cases huv : (u, v) ∈ V
    · have hFuv := hF (u, v) huv
      simp only [huv, ↓reduceIte]
      dsimp only [V] at huv
      simp only [huv, ↓reduceIte, hFuv]
    · simp only [huv, ↓reduceIte]
      dsimp only [V] at huv
      simp only [huv, ↓reduceIte]
  have hforst := partial_to_total_forster_signRank_lb V
    (swValidLsbMatrix (n := n) G a_bits b_bits 0 α)
    (Matrix.of fun u v => if (u, v) ∈ V then (1 : ℝ) else -1)
    (boolSignMatrix F)
    (isSignMatrix_boolSignMatrix F) hMV_eq (fun _ _ => rfl) hOpV hOpChi hpos_den
  have hcard : (Fintype.card (Fin (2 ^ a_bits)) : ℝ) * (Fintype.card (Fin (2 ^ b_bits)) : ℝ) =
      (2 : ℝ) ^ (a_bits + b_bits) := by simp [pow_add]
  rwa [hcard] at hforst

open Classical in
/-- **Bitcoin `secp256k1` Concrete Total-Extension `signRank ≥ 2^12` (`> 6,018`) Floor:**
For **≥ 50% of ALL generators `G' = α⁻¹ • G`** of Bitcoin `secp256k1`, EVERY total Boolean
extension `F : Fin (2^167) → Fin (2^88) → Bool` agreeing with `lsb_{G'}` on valid even-`y` keys
satisfies **`6018 < signRank (boolSignMatrix F)`** (and **`2 ^ 12 ≤ signRank (boolSignMatrix F)`**)! -/
theorem secp256k1_generator_avg_total_signRank_gt_6018 :
    let G : (swAffCurve Secp256k1.p 0 7).Point := Secp256k1.G
    (Secp256k1.n - 1) / 2 ≤ ((Finset.univ.erase (0 : ZMod Secp256k1.n)).filter fun α =>
      ∀ (F : Fin (2 ^ 167) → Fin (2 ^ 88) → Bool),
        (∀ q ∈ swValidSet (n := Secp256k1.n) G 167 88 0,
          F q.1 q.2 = swLsbAtGen (n := Secp256k1.n) G α (q.1.val + 2 ^ 167 * q.2.val)) →
        2 ^ 12 ≤ signRank (boolSignMatrix F) ∧ 6018 < signRank (boolSignMatrix F)).card := by
  extract_lets G
  have hp5 : 5 ≤ Secp256k1.p := by decide
  have hn3 : 3 < Secp256k1.n := by decide
  have hdisc : 4 * (0 : ZMod Secp256k1.p) ^ 3 + 27 * (7 : ZMod Secp256k1.p) ^ 2 ≠ 0 := by
    intro h0
    have hnat : ((27 * 49 : ℕ) : ZMod Secp256k1.p) = 0 := by
      push_cast; linear_combination h0
    have hdvd : Secp256k1.p ∣ 27 * 49 := (ZMod.natCast_eq_zero_iff _ _).mp hnat
    have hle := Nat.le_of_dvd (by decide) hdvd
    have hgt : 27 * 49 < Secp256k1.p := by decide
    omega
  have hord : addOrderOf G = Secp256k1.n := secp256k1_addOrderOf_G
  have hp_le : (Secp256k1.p : ℝ) ≤ (2 : ℝ) ^ (256 : ℕ) := by
    exact_mod_cast (by decide : Secp256k1.p ≤ 2 ^ 256)
  have hlogp : Real.log (Secp256k1.p : ℝ) ≤ 178 := by
    have h1 := (Real.log_le_log (by positivity) hp_le).trans (log_two_pow_le 256)
    linarith
  have hsqrtp : Real.sqrt (Secp256k1.p : ℝ) ≤ (2 : ℝ) ^ (128 : ℕ) := by
    exact sqrt_le_mul_two_pow (c := 1) (r := 1) (k := 128) zero_le_one
      (by simpa using hp_le) (by norm_num) |> fun h => by simpa using h
  have hwin : (1 : ℝ) + (Secp256k1.p : ℝ) + (2 + 3 * Real.log (Secp256k1.p : ℝ)) *
      Real.sqrt (Secp256k1.p : ℝ) < 2 * (Secp256k1.n : ℝ) := by
    have hn_lo : (3 : ℝ) * (2 : ℝ) ^ (254 : ℕ) < (Secp256k1.n : ℝ) := by
      have hnat : 3 * 2 ^ 254 < Secp256k1.n := by decide
      exact_mod_cast hnat
    have h2 : (2 + 3 * Real.log (Secp256k1.p : ℝ)) * Real.sqrt (Secp256k1.p : ℝ) ≤
        536 * (2 : ℝ) ^ (128 : ℕ) := by nlinarith [Real.sqrt_nonneg (Secp256k1.p : ℝ)]
    have hsmall : (1 : ℝ) + 536 * (2 : ℝ) ^ (128 : ℕ) < (2 : ℝ) ^ (255 : ℕ) := by
      have h1 : (537 : ℝ) * (2 : ℝ) ^ (128 : ℕ) < (2 : ℝ) ^ (255 : ℕ) := by
        rw [show (255 : ℕ) = 127 + 128 by decide, pow_add]
        have : (537 : ℝ) < (2 : ℝ) ^ (127 : ℕ) := by
          have : (537 : ℝ) < (2 : ℝ) ^ (10 : ℕ) := by norm_num
          exact this.trans_le (pow_le_pow_right₀ (by norm_num) (by decide))
        exact mul_lt_mul_of_pos_right this (by positivity)
      have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ (128 : ℕ) := one_le_pow₀ (by norm_num)
      linarith
    have h6 : 2 * ((3 : ℝ) * (2 : ℝ) ^ (254 : ℕ)) = (2 : ℝ) ^ (256 : ℕ) + (2 : ℝ) ^ (255 : ℕ) := by
      rw [show (256 : ℕ) = 2 + 254 by decide, show (255 : ℕ) = 1 + 254 by decide, pow_add, pow_add]; ring
    linarith
  have hXY : 2 ^ (167 + 88) ≤ Secp256k1.p := by decide
  have hbase := sw_generator_avg_total_signRank_lb hp5 hdisc hn3 hord hwin 167 88 hXY
  set D_col : ℝ := ((2 ^ 167 : ℝ) + (2 + 3 * Real.log (Secp256k1.p : ℝ)) * Real.sqrt (Secp256k1.p : ℝ)) / 2
  set B_lsb50 : ℝ := 2 * ((2 / Real.pi) * (Real.log (Secp256k1.n : ℝ) + 2)) *
    (((Secp256k1.n : ℝ) / ((Secp256k1.n - 1 : ℕ) : ℝ)) * ((2 ^ 88 : ℝ) * D_col) *
      (D_col + 4 * ((2 ^ 88 - 1 : ℕ) : ℝ))) ^ ((1 : ℝ) / 4)
  set B_chi : ℝ := Real.sqrt ((2 ^ 167 : ℝ) + ((2 ^ 88 - 1 : ℕ) : ℝ) *
    ((5 + 6 * Real.log (Secp256k1.p : ℝ)) * Real.sqrt (Secp256k1.p : ℝ)))
  have hlogp_nn : 0 ≤ Real.log (Secp256k1.p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Secp256k1.p))
  have hD_nn : 0 ≤ D_col := by dsimp only [D_col]; positivity
  have hD_le : D_col ≤ (0.5001 : ℝ) * (2 : ℝ) ^ (167 : ℕ) := by
    dsimp only [D_col]
    have h1 : (2 + 3 * Real.log (Secp256k1.p : ℝ)) * Real.sqrt (Secp256k1.p : ℝ) ≤
        536 * (2 : ℝ) ^ (128 : ℕ) :=
      mul_le_mul (by linarith only [hlogp]) hsqrtp (Real.sqrt_nonneg _) (by norm_num)
    have h2 : (536 : ℝ) * (2 : ℝ) ^ (128 : ℕ) ≤ (0.0002 : ℝ) * (2 : ℝ) ^ (167 : ℕ) := by
      rw [show (167 : ℕ) = 39 + 128 by decide, pow_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    linarith
  have hBchi_le : B_chi ≤ (33 : ℝ) * (2 : ℝ) ^ (108 : ℕ) := by
    dsimp only [B_chi]
    refine sqrt_le_mul_two_pow (c := 1074) (r := 33) (k := 108) (by norm_num) ?_ (by norm_num)
    have hW : (5 + 6 * Real.log (Secp256k1.p : ℝ)) * Real.sqrt (Secp256k1.p : ℝ) ≤
        1073 * (2 : ℝ) ^ (128 : ℕ) :=
      mul_le_mul (by linarith only [hlogp]) hsqrtp (Real.sqrt_nonneg _) (by norm_num)
    have hY : ((2 ^ 88 - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (88 : ℕ) := by exact_mod_cast Nat.sub_le (2 ^ 88) 1
    have hmul := mul_le_mul hY hW (by positivity) (by positivity)
    have hpow1 : (2 : ℝ) ^ (88 : ℕ) * (1073 * (2 : ℝ) ^ (128 : ℕ)) = 1073 * (2 : ℝ) ^ (2 * 108 : ℕ) := by
      rw [show 2 * 108 = 88 + 128 by decide, pow_add]; ring
    have hpow2 : (2 : ℝ) ^ (167 : ℕ) ≤ (2 : ℝ) ^ (2 * 108 : ℕ) := pow_le_pow_right₀ (by norm_num) (by decide)
    linarith
  have hBlsb_le : B_lsb50 ≤ (30 : ℝ) * (2 : ℝ) ^ (108 : ℕ) := by
    dsimp only [B_lsb50]
    have hL1 : (2 / Real.pi) * (Real.log (Secp256k1.n : ℝ) + 2) ≤ 115 := by
      have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
      have hn_lt : (Secp256k1.n : ℝ) ≤ (2 : ℝ) ^ (256 : ℕ) := by
        exact_mod_cast (by decide : Secp256k1.n ≤ 2 ^ 256)
      have hlogn : Real.log (Secp256k1.n : ℝ) ≤ 256 * 0.6932 :=
        (Real.log_le_log (by positivity) hn_lt).trans (log_two_pow_le 256)
      rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos]
      have h1 : (2 : ℝ) * (Real.log (Secp256k1.n : ℝ) + 2) ≤ 359 := by linarith only [hlogn]
      have h2 : (359 : ℝ) ≤ 115 * Real.pi := by linarith only [hpi]
      exact h1.trans h2
    have hratio_n : (Secp256k1.n : ℝ) / ((Secp256k1.n - 1 : ℕ) : ℝ) ≤ 1.0001 := by
      have hn1_pos : (0 : ℝ) < ((Secp256k1.n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [div_le_iff₀ hn1_pos]
      have h1 : (10001 : ℕ) ≤ Secp256k1.n := by decide
      have h2 : (Secp256k1.n : ℝ) = ((Secp256k1.n - 1 : ℕ) : ℝ) + 1 := by rw [Nat.cast_sub (by omega)]; simp
      have h3 : (10000 : ℝ) ≤ ((Secp256k1.n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 10000 ≤ Secp256k1.n - 1)
      linarith
    have hrad : ((Secp256k1.n : ℝ) / ((Secp256k1.n - 1 : ℕ) : ℝ)) * ((2 ^ 88 : ℝ) * D_col) *
        (D_col + 4 * ((2 ^ 88 - 1 : ℕ) : ℝ)) ≤ (1.01 : ℝ) * (2 : ℝ) ^ (4 * 105 : ℕ) := by
      have hsum_le : D_col + 4 * ((2 ^ 88 - 1 : ℕ) : ℝ) ≤ (0.5002 : ℝ) * (2 : ℝ) ^ (167 : ℕ) := by
        have hY : ((2 ^ 88 - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (88 : ℕ) := by exact_mod_cast Nat.sub_le (2 ^ 88) 1
        have hnum : (4 : ℝ) * (2 : ℝ) ^ (88 : ℕ) ≤ (0.0001 : ℝ) * (2 : ℝ) ^ (167 : ℕ) := by
          rw [show (167 : ℕ) = 79 + 88 by decide, pow_add, ← mul_assoc]
          have h79 : (4 : ℝ) ≤ (0.0001 : ℝ) * (2 : ℝ) ^ (79 : ℕ) := by
            have h0 : (4 : ℝ) ≤ (0.0001 : ℝ) * (2 : ℝ) ^ (20 : ℕ) := by norm_num
            have hle : (2 : ℝ) ^ (20 : ℕ) ≤ (2 : ℝ) ^ (79 : ℕ) := pow_le_pow_right₀ (by norm_num) (by decide)
            have hm := mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 0.0001)
            linarith only [h0, hm]
          exact mul_le_mul_of_nonneg_right h79 (by positivity)
        calc D_col + 4 * ((2 ^ 88 - 1 : ℕ) : ℝ)
            ≤ (0.5001 : ℝ) * (2 : ℝ) ^ (167 : ℕ) + 4 * (2 : ℝ) ^ (88 : ℕ) :=
              add_le_add hD_le (mul_le_mul_of_nonneg_left hY (by norm_num))
          _ ≤ (0.5001 : ℝ) * (2 : ℝ) ^ (167 : ℕ) + (0.0001 : ℝ) * (2 : ℝ) ^ (167 : ℕ) :=
              add_le_add le_rfl hnum
          _ = (0.5002 : ℝ) * (2 : ℝ) ^ (167 : ℕ) := by ring
      have h1 : ((Secp256k1.n : ℝ) / ((Secp256k1.n - 1 : ℕ) : ℝ)) * ((2 : ℝ) ^ (88 : ℕ) * D_col) ≤
          (1.0001 : ℝ) * ((2 : ℝ) ^ (88 : ℕ) * ((0.5001 : ℝ) * (2 : ℝ) ^ (167 : ℕ))) :=
        mul_le_mul hratio_n (mul_le_mul_of_nonneg_left hD_le (by positivity))
          (mul_nonneg (by positivity) hD_nn) (by norm_num)
      have h2 := mul_le_mul h1 hsum_le (by positivity) (by positivity)
      refine h2.trans ?_
      have hpow : (2 : ℝ) ^ (88 : ℕ) * (2 : ℝ) ^ (167 : ℕ) * (2 : ℝ) ^ (167 : ℕ) =
          4 * (2 : ℝ) ^ (4 * 105 : ℕ) := by
        rw [← pow_add, ← pow_add, show 88 + 167 + 167 = (4 * 105) + 2 by decide, pow_add]
        generalize (2 : ℝ) ^ (4 * 105 : ℕ) = P; ring
      have hlhs : (1.0001 : ℝ) * ((2 : ℝ) ^ (88 : ℕ) * ((0.5001 : ℝ) * (2 : ℝ) ^ (167 : ℕ))) *
          ((0.5002 : ℝ) * (2 : ℝ) ^ (167 : ℕ)) =
          (1.0001 * 0.5001 * 0.5002 * 4 : ℝ) * (2 : ℝ) ^ (4 * 105 : ℕ) := by
        calc _ = (1.0001 * 0.5001 * 0.5002 : ℝ) * ((2 : ℝ) ^ (88 : ℕ) * (2 : ℝ) ^ (167 : ℕ) * (2 : ℝ) ^ (167 : ℕ)) := by ring
          _ = _ := by rw [hpow]; generalize (2 : ℝ) ^ (4 * 105 : ℕ) = P; ring
      rw [hlhs]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have hq_le := rpow_quarter_le_mul_two_pow (by positivity) (by norm_num) hrad (by norm_num : (1.01 : ℝ) ≤ (1.01 : ℝ) ^ 4)
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hL1 zero_le_two) hq_le
      (Real.rpow_nonneg (by positivity) _) (by norm_num)
    have hpow3 : (2 : ℝ) ^ (108 : ℕ) = 8 * (2 : ℝ) ^ (105 : ℕ) := by
      rw [show (108 : ℕ) = 3 + 105 by decide, pow_add]; norm_num
    rw [hpow3]
    have hstep : 2 * 115 * (1.01 * (2 : ℝ) ^ (105 : ℕ)) ≤ 30 * (8 * (2 : ℝ) ^ (105 : ℕ)) := by
      have : (2 * 115 * 1.01 : ℝ) ≤ 30 * 8 := by norm_num
      have hm := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (105 : ℕ))
      calc 2 * 115 * (1.01 * (2 : ℝ) ^ (105 : ℕ)) = (2 * 115 * 1.01 : ℝ) * (2 : ℝ) ^ (105 : ℕ) := by ring
        _ ≤ (30 * 8 : ℝ) * (2 : ℝ) ^ (105 : ℕ) := hm
        _ = 30 * (8 * (2 : ℝ) ^ (105 : ℕ)) := by ring
    exact h1.trans hstep
  have hden_pos : 0 < 2 * B_lsb50 + B_chi := by
    have hBchi_pos : 0 < B_chi := Real.sqrt_pos.mpr (by positivity)
    have hBl_nn : 0 ≤ B_lsb50 := by
      dsimp only [B_lsb50]
      have : 0 ≤ Real.log (Secp256k1.n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Secp256k1.n))
      positivity
    linarith
  have hratio_gt : (6018 : ℝ) < Real.sqrt ((2 : ℝ) ^ (167 + 88)) / (2 * B_lsb50 + B_chi) := by
    rw [lt_div_iff₀ hden_pos]
    have hden_le : 2 * B_lsb50 + B_chi ≤ (93 : ℝ) * (2 : ℝ) ^ (108 : ℕ) := by
      calc 2 * B_lsb50 + B_chi ≤ 2 * ((30 : ℝ) * (2 : ℝ) ^ (108 : ℕ)) + (33 : ℝ) * (2 : ℝ) ^ (108 : ℕ) :=
            add_le_add (mul_le_mul_of_nonneg_left hBlsb_le zero_le_two) hBchi_le
        _ = (93 : ℝ) * (2 : ℝ) ^ (108 : ℕ) := by ring
    have hnum_lo := mul_two_pow_le_sqrt_two_pow_odd 127
    rw [show 2 * 127 + 1 = 167 + 88 by decide] at hnum_lo
    have hpow19 : (2 : ℝ) ^ (127 : ℕ) = (2 : ℝ) ^ (19 : ℕ) * (2 : ℝ) ^ (108 : ℕ) := by rw [← pow_add]
    have hgt1 : (6018 : ℝ) * (93 : ℝ) < (1.41 : ℝ) * (2 : ℝ) ^ (19 : ℕ) := by norm_num
    have hgt2 : (6018 : ℝ) * ((93 : ℝ) * (2 : ℝ) ^ (108 : ℕ)) <
        (1.41 : ℝ) * (2 : ℝ) ^ (127 : ℕ) := by
      rw [hpow19, show (1.41 : ℝ) * ((2 : ℝ) ^ (19 : ℕ) * (2 : ℝ) ^ (108 : ℕ)) =
          ((1.41 : ℝ) * (2 : ℝ) ^ (19 : ℕ)) * (2 : ℝ) ^ (108 : ℕ) by ring,
          show (6018 : ℝ) * ((93 : ℝ) * (2 : ℝ) ^ (108 : ℕ)) =
          ((6018 : ℝ) * (93 : ℝ)) * (2 : ℝ) ^ (108 : ℕ) by ring]
      exact mul_lt_mul_of_pos_right hgt1 (by positivity)
    have hmul_den := mul_le_mul_of_nonneg_left hden_le (by norm_num : (0 : ℝ) ≤ 6018)
    exact (hmul_den.trans_lt hgt2).trans_le hnum_lo
  refine hbase.trans (Finset.card_le_card fun α hα => ?_)
  rw [Finset.mem_filter] at hα ⊢
  refine ⟨hα.1, fun F hF => ?_⟩
  have hsr := hα.2 F hF
  have hgt_nat : 6018 < signRank (boolSignMatrix F) := by exact_mod_cast (lt_of_lt_of_le hratio_gt hsr)
  exact ⟨by omega, hgt_nat⟩

open Classical in
/-- **All Five 384-bit `secp384k1` Candidates — Zero-Weil `MAJ_s ∘ RealLTF` (`> 2^31`, `> 2.8B`),
Unrestricted `THR_s ∘ THR` (`≥ 21`), AND Total-Extension `signRank ≥ 2^22` (`> 4M`):**
Holds uniformly across ALL FIVE candidates in `allSecp384k1Candidates`! -/
theorem all_five_secp384k1_generator_avg_maj_thr_and_signRank
    (c : J0CurveParams) (hc : c ∈ allSecp384k1Candidates)
    [Fact c.p.Prime] [Fact c.n.Prime]
    (G : (swAffCurve c.p 0 (c.b : ZMod c.p)).Point) (hord : addOrderOf G = c.n) :
    ((c.n - 1) / 2 ≤ ((Finset.univ.erase (0 : ZMod c.n)).filter fun α =>
      (∀ {s : ℕ} (C : Depth2MajCircuit 384 s),
        (∀ q ∈ swValidSet (n := c.n) G 193 191 0,
          C.eval (splitLowBits 193 191 384 0 q.1 q.2) =
            swLsbAtGen (n := c.n) G α (q.1.val + 2 ^ 193 * q.2.val)) →
        2800000000 < s ∧ 2 ^ 31 < s) ∧
      (∀ {s : ℕ} (C : Depth2ThrCircuit 384 s),
        (∀ q ∈ swValidSet (n := c.n) G 193 191 0,
          C.eval (splitLowBits 193 191 384 0 q.1 q.2) =
            swLsbAtGen (n := c.n) G α (q.1.val + 2 ^ 193 * q.2.val)) →
        21 ≤ s)).card) ∧
    ((c.n - 1) / 2 ≤ ((Finset.univ.erase (0 : ZMod c.n)).filter fun α =>
      ∀ (F : Fin (2 ^ 252) → Fin (2 ^ 131) → Bool),
        (∀ q ∈ swValidSet (n := c.n) G 252 131 0,
          F q.1 q.2 = swLsbAtGen (n := c.n) G α (q.1.val + 2 ^ 252 * q.2.val)) →
        2 ^ 22 ≤ signRank (boolSignMatrix F) ∧ 4000000 < signRank (boolSignMatrix F)).card) := by
  have hparams_raw : 5 ≤ c.p ∧ 3 < c.n ∧
      c.p ≤ 2 ^ 192 * 2 ^ 192 ∧ c.n ≤ 2 ^ 192 * 2 ^ 192 ∧
      2 ^ 192 * 2 ^ 191 ≤ c.p ∧ 3 * (2 ^ 192 * 2 ^ 190) < c.n ∧
      31 * (2 ^ 190 * 2 ^ 188) ≤ (c.n - 1) / 2 ∧ (27 * c.b ^ 2) % c.p ≠ 0 := by
    unfold allSecp384k1Candidates at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide
  rcases hparams_raw with ⟨hp5, hn3, hp_le0, hn_le0, hp_ge0, hn_lo0, hV_lo0, hdisc_mod⟩
  have hp_le : c.p ≤ 2 ^ 384 := by rw [show (384 : ℕ) = 192 + 192 by decide, pow_add]; exact hp_le0
  have hn_le : c.n ≤ 2 ^ 384 := by rw [show (384 : ℕ) = 192 + 192 by decide, pow_add]; exact hn_le0
  have hp_ge383 : 2 ^ 383 ≤ c.p := by rw [show (383 : ℕ) = 192 + 191 by decide, pow_add]; exact hp_ge0
  have hn_lo : 3 * 2 ^ 382 < c.n := by rw [show (382 : ℕ) = 192 + 190 by decide, pow_add]; exact hn_lo0
  have hV_lo_nat : 31 * 2 ^ 378 ≤ (c.n - 1) / 2 := by rw [show (378 : ℕ) = 190 + 188 by decide, pow_add]; exact hV_lo0
  have hdisc : 4 * (0 : ZMod c.p) ^ 3 + 27 * (c.b : ZMod c.p) ^ 2 ≠ 0 := by
    intro h0
    have hnat : ((27 * c.b ^ 2 : ℕ) : ZMod c.p) = 0 := by push_cast; linear_combination h0
    exact hdisc_mod (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hnat))
  have hn_prime : Nat.Prime c.n := Fact.out
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hlog2 : Real.log 2 < 0.6932 := by linarith [Real.log_two_lt_d9]
  have hlogp : Real.log (c.p : ℝ) ≤ 267 := by
    have h1 := (Real.log_le_log (by positivity) (by exact_mod_cast hp_le : (c.p : ℝ) ≤ (2 : ℝ) ^ (384 : ℕ))).trans
      (log_two_pow_le 384)
    linarith
  have hL1 : (2 / Real.pi) * (Real.log (c.n : ℝ) + 2) ≤ 172 := by
    have hlogn : Real.log (c.n : ℝ) ≤ 384 * 0.6932 :=
      (Real.log_le_log (by positivity) (by exact_mod_cast hn_le : (c.n : ℝ) ≤ (2 : ℝ) ^ (384 : ℕ))).trans
        (log_two_pow_le 384)
    rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos]
    have h1 : (2 : ℝ) * (Real.log (c.n : ℝ) + 2) ≤ 537 := by linarith only [hlogn]
    have h2 : (537 : ℝ) ≤ 172 * Real.pi := by linarith only [hpi_lo]
    exact h1.trans h2
  constructor
  · -- Part 1: Zero-Weil `(193, 191)` `MAJ_s ∘ RealLTF` & `THR_s ∘ THR`!
    have hVcard : (swValidSet (n := c.n) G 193 191 0).card = (c.n - 1) / 2 :=
      swValidSet_full_card hp5 hn_prime hn3 hord (by rw [show (193 + 191 : ℕ) = 384 by decide]; exact hp_le)
    have hcol : ∀ v : Fin (2 ^ 191),
        (((swValidSet (n := c.n) G 193 191 0).filter fun q => q.2 = v).card : ℝ) ≤
          ((2 ^ 193 : ℕ) : ℝ) := swValidSet_col_card_le_two_pow G 193 191 0
    have hgen := (generator_avg_lsb_opNorm_le hp5 hn3 hord 193 191 0 ((2 ^ 193 : ℕ) : ℝ)
      (by positivity) hcol).2
    set B_avg : ℝ := ((2 / Real.pi) * (Real.log (c.n : ℝ) + 2)) *
      (((c.n : ℝ) / ((c.n - 1 : ℕ) : ℝ)) * ((swValidSet (n := c.n) G 193 191 0).card : ℝ) *
        (((2 ^ 193 : ℕ) : ℝ) + 4 * ((2 ^ 191 - 1 : ℕ) : ℝ))) ^ ((1 : ℝ) / 4)
    have hB_num : 2 * B_avg ≤ (413 : ℝ) * (2 : ℝ) ^ (144 : ℕ) := by
      have hrad : ((c.n : ℝ) / ((c.n - 1 : ℕ) : ℝ)) * ((swValidSet (n := c.n) G 193 191 0).card : ℝ) *
          (((2 ^ 193 : ℕ) : ℝ) + 4 * ((2 ^ 191 - 1 : ℕ) : ℝ)) ≤ 2 * (2 : ℝ) ^ (4 * 144 : ℕ) := by
        rw [hVcard]
        have hV_le : (((c.n - 1) / 2 : ℕ) : ℝ) ≤ ((c.n - 1 : ℕ) : ℝ) / 2 := by
          rw [le_div_iff₀ two_pos]; exact_mod_cast Nat.div_mul_le_self (c.n - 1) 2
        have hfac_le : ((2 ^ 193 : ℕ) : ℝ) + 4 * ((2 ^ 191 - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (194 : ℕ) := by
          have hsub : ((2 ^ 191 - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (191 : ℕ) := by exact_mod_cast Nat.sub_le (2 ^ 191) 1
          have h1 : (2 : ℝ) ^ (193 : ℕ) = 4 * (2 : ℝ) ^ (191 : ℕ) := by rw [show (193 : ℕ) = 2 + 191 by decide, pow_add]; norm_num
          have h2 : (2 : ℝ) ^ (194 : ℕ) = 8 * (2 : ℝ) ^ (191 : ℕ) := by rw [show (194 : ℕ) = 3 + 191 by decide, pow_add]; norm_num
          have hcast : ((2 ^ 193 : ℕ) : ℝ) = (2 : ℝ) ^ (193 : ℕ) := by exact_mod_cast rfl
          calc ((2 ^ 193 : ℕ) : ℝ) + 4 * ((2 ^ 191 - 1 : ℕ) : ℝ)
              = 4 * (2 : ℝ) ^ (191 : ℕ) + 4 * ((2 ^ 191 - 1 : ℕ) : ℝ) := by rw [hcast, h1]
            _ ≤ 4 * (2 : ℝ) ^ (191 : ℕ) + 4 * (2 : ℝ) ^ (191 : ℕ) :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_left hsub (by norm_num))
            _ = (2 : ℝ) ^ (194 : ℕ) := by rw [h2]; ring
        have hn1_pos : (0 : ℝ) < ((c.n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hprod1 : ((c.n : ℝ) / ((c.n - 1 : ℕ) : ℝ)) * (((c.n - 1) / 2 : ℕ) : ℝ) ≤ (c.n : ℝ) / 2 := by
          calc _ ≤ ((c.n : ℝ) / ((c.n - 1 : ℕ) : ℝ)) * (((c.n - 1 : ℕ) : ℝ) / 2) :=
                mul_le_mul_of_nonneg_left hV_le (by positivity)
            _ = (c.n : ℝ) / 2 := by field_simp [hn1_pos.ne']
        have hn_leR : (c.n : ℝ) ≤ (2 : ℝ) ^ (384 : ℕ) := by exact_mod_cast hn_le
        calc _ ≤ ((c.n : ℝ) / 2) * (2 : ℝ) ^ (194 : ℕ) :=
              mul_le_mul hprod1 hfac_le (by positivity) (by positivity)
          _ ≤ ((2 : ℝ) ^ (384 : ℕ) / 2) * (2 : ℝ) ^ (194 : ℕ) := by gcongr
          _ = 2 * (2 : ℝ) ^ (4 * 144 : ℕ) := by
              rw [div_mul_eq_mul_div, ← pow_add, show 384 + 194 = (4 * 144) + 2 by decide, pow_add]
              generalize (2 : ℝ) ^ (4 * 144 : ℕ) = P; ring
      have hq_le := rpow_quarter_le_mul_two_pow (by positivity) (by norm_num) hrad
        (by norm_num : (2 : ℝ) ≤ (1.20 : ℝ) ^ 4)
      have hB_le : B_avg ≤ 172 * ((1.20 : ℝ) * (2 : ℝ) ^ (144 : ℕ)) :=
        mul_le_mul hL1 hq_le (Real.rpow_nonneg (by positivity) _) (by norm_num)
      have h2B := mul_le_mul_of_nonneg_left hB_le zero_le_two
      have hrhs : 2 * (172 * ((1.20 : ℝ) * (2 : ℝ) ^ (144 : ℕ))) ≤ (413 : ℝ) * (2 : ℝ) ^ (144 : ℕ) := by
        have : (2 * 172 * 1.20 : ℝ) ≤ 413 := by norm_num
        have hm := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (144 : ℕ))
        calc 2 * (172 * ((1.20 : ℝ) * (2 : ℝ) ^ (144 : ℕ))) = (2 * 172 * 1.20 : ℝ) * (2 : ℝ) ^ (144 : ℕ) := by ring
          _ ≤ (413 : ℝ) * (2 : ℝ) ^ (144 : ℕ) := hm
      exact h2B.trans hrhs
    have hsc : stairConst (2 ^ 191) + 1 ≤ 87 := by
      have h1 := stairConst_two_pow_le 191 (by decide)
      have h4pi : 4 / Real.pi ≤ 1.2733 := by rw [div_le_iff₀ Real.pi_pos]; linarith only [hpi_lo]
      have hpi14 : Real.pi / 14 ≤ 0.2245 := by linarith only [hpi_hi]
      have hpar : 1 + (1 / 2 : ℝ) * ((191 - 1 : ℕ) : ℝ) * Real.log 2 ≤ 66.86 := by
        have : ((191 - 1 : ℕ) : ℝ) = 190 := by norm_num
        rw [this]; linarith only [hlog2]
      have hpar_nn : 0 ≤ 1 + (1 / 2 : ℝ) * ((191 - 1 : ℕ) : ℝ) * Real.log 2 := by
        have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num); positivity
      have hmul : (4 / Real.pi) * (1 + (1 / 2 : ℝ) * ((191 - 1 : ℕ) : ℝ) * Real.log 2) ≤ 85.2 :=
        (mul_le_mul h4pi hpar hpar_nn (by norm_num)).trans (by norm_num)
      calc stairConst (2 ^ 191) + 1
          ≤ ((4 / Real.pi) * (1 + (1 / 2 : ℝ) * ((191 - 1 : ℕ) : ℝ) * Real.log 2) + Real.pi / 14) + 1 :=
            add_le_add h1 le_rfl
        _ ≤ (85.2 + 0.2245) + 1 := add_le_add (add_le_add hmul hpi14) le_rfl
        _ ≤ 87 := by norm_num
    have hV_lo : (31 : ℝ) * (2 : ℝ) ^ (378 : ℕ) ≤ ((swValidSet (n := c.n) G 193 191 0).card : ℝ) := by
      rw [hVcard]; exact_mod_cast hV_lo_nat
    have hsqrt384 : Real.sqrt ((2 : ℝ) ^ (193 + 191)) = (2 : ℝ) ^ (192 : ℕ) := by
      rw [show (193 + 191 : ℕ) = 192 * 2 by decide, pow_mul, Real.sqrt_sq (by positivity)]
    have hpow_fac : (2 : ℝ) ^ (378 : ℕ) = (2 : ℝ) ^ (42 : ℕ) * ((2 : ℝ) ^ (144 : ℕ) * (2 : ℝ) ^ (192 : ℕ)) := by
      rw [← pow_add, ← pow_add]
    refine hgen.trans (Finset.card_le_card fun α hα => ?_)
    rw [Finset.mem_filter] at hα ⊢
    refine ⟨hα.1, ?_⟩
    have hOp_raw : HasOpNormLe (swValidLsbMatrix (n := c.n) G 193 191 0 α) ((413 : ℝ) * (2 : ℝ) ^ (144 : ℕ)) :=
      ⟨by positivity, fun v => (hα.2.2 v).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hα.2.1 hB_num 2)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _))⟩
    have hlt_V : ((413 : ℝ) * (2 : ℝ) ^ (144 : ℕ)) * Real.sqrt ((2 : ℝ) ^ (193 + 191)) <
        ((swValidSet (n := c.n) G 193 191 0).card : ℝ) := by
      rw [hsqrt384]
      have h1 : (413 : ℝ) < 31 * (2 : ℝ) ^ (42 : ℕ) := by norm_num
      have h2 := mul_lt_mul_of_pos_right h1 (by positivity : (0 : ℝ) < (2 : ℝ) ^ (144 : ℕ) * (2 : ℝ) ^ (192 : ℕ))
      have hR : (31 * (2 : ℝ) ^ (42 : ℕ)) * ((2 : ℝ) ^ (144 : ℕ) * (2 : ℝ) ^ (192 : ℕ)) =
          31 * (2 : ℝ) ^ (378 : ℕ) := by rw [mul_assoc, ← hpow_fac]
      have hL : ((413 : ℝ) * (2 : ℝ) ^ (144 : ℕ)) * (2 : ℝ) ^ (192 : ℕ) =
          413 * ((2 : ℝ) ^ (144 : ℕ) * (2 : ℝ) ^ (192 : ℕ)) := by ring
      exact ((hL.trans_lt h2).trans_eq hR).trans_le hV_lo
    obtain ⟨hMaj, hThr⟩ := sw_lowBits_maj_and_thr_of_opNorm (bitw := 384) (by decide) α hOp_raw hlt_V
    have hden_le : (stairConst (2 ^ 191) + 1) * ((413 : ℝ) * (2 : ℝ) ^ (144 : ℕ)) * (2 : ℝ) ^ (192 : ℕ) ≤
        (87 * 413 : ℝ) * ((2 : ℝ) ^ (144 : ℕ) * (2 : ℝ) ^ (192 : ℕ)) := by
      have h1 : (stairConst (2 ^ 191) + 1) * ((413 : ℝ) * (2 : ℝ) ^ (144 : ℕ)) * (2 : ℝ) ^ (192 : ℕ) =
          ((stairConst (2 ^ 191) + 1) * 413) * ((2 : ℝ) ^ (144 : ℕ) * (2 : ℝ) ^ (192 : ℕ)) := by ring
      rw [h1]; exact mul_le_mul_of_nonneg_right (by linarith only [hsc]) (by positivity)
    have hnum_gt : (3700000000 : ℝ) * (87 * 413 : ℝ) < 31 * (2 : ℝ) ^ (42 : ℕ) := by norm_num
    constructor
    · intro s C hC
      have hs := hMaj C hC
      rw [hsqrt384] at hs
      have hs1 : (31 * (2 : ℝ) ^ (42 : ℕ)) * ((2 : ℝ) ^ (144 : ℕ) * (2 : ℝ) ^ (192 : ℕ)) ≤
          ((s : ℝ) * (87 * 413 : ℝ)) * ((2 : ℝ) ^ (144 : ℕ) * (2 : ℝ) ^ (192 : ℕ)) := by
        have hL : (31 * (2 : ℝ) ^ (42 : ℕ)) * ((2 : ℝ) ^ (144 : ℕ) * (2 : ℝ) ^ (192 : ℕ)) =
            31 * (2 : ℝ) ^ (378 : ℕ) := by rw [mul_assoc, ← hpow_fac]
        have hR : (s : ℝ) * (stairConst (2 ^ 191) + 1) * ((413 : ℝ) * (2 : ℝ) ^ (144 : ℕ)) * (2 : ℝ) ^ (192 : ℕ) ≤
            ((s : ℝ) * (87 * 413 : ℝ)) * ((2 : ℝ) ^ (144 : ℕ) * (2 : ℝ) ^ (192 : ℕ)) := by
          have hmul := mul_le_mul_of_nonneg_left hden_le (Nat.cast_nonneg s)
          have heq1 : (s : ℝ) * (stairConst (2 ^ 191) + 1) * ((413 : ℝ) * (2 : ℝ) ^ (144 : ℕ)) * (2 : ℝ) ^ (192 : ℕ) =
              (s : ℝ) * ((stairConst (2 ^ 191) + 1) * ((413 : ℝ) * (2 : ℝ) ^ (144 : ℕ)) * (2 : ℝ) ^ (192 : ℕ)) := by ring
          have heq2 : (s : ℝ) * ((87 * 413 : ℝ) * ((2 : ℝ) ^ (144 : ℕ) * (2 : ℝ) ^ (192 : ℕ))) =
              ((s : ℝ) * (87 * 413 : ℝ)) * ((2 : ℝ) ^ (144 : ℕ) * (2 : ℝ) ^ (192 : ℕ)) := by ring
          exact (heq1.trans_le hmul).trans_eq heq2
        exact hL.le.trans (hV_lo.trans (hs.trans hR))
      have hcancel := le_of_mul_le_mul_right hs1 (by positivity : (0 : ℝ) < (2 : ℝ) ^ (144 : ℕ) * (2 : ℝ) ^ (192 : ℕ))
      have hgt_nat : 3700000000 < s := by exact_mod_cast (lt_of_mul_lt_mul_right (lt_of_lt_of_le hnum_gt hcancel) (by norm_num : (0 : ℝ) ≤ (87 * 413 : ℝ)))
      exact ⟨by omega, by omega⟩
    · intro s C hC
      obtain ⟨_, hs⟩ := hThr C hC
      rw [hsqrt384] at hs
      have hs1 : (31 * (2 : ℝ) ^ (42 : ℕ)) * ((2 : ℝ) ^ (144 : ℕ) * (2 : ℝ) ^ (192 : ℕ)) ≤
          ((murogaWeightBound s : ℝ) * (87 * 413 : ℝ)) * ((2 : ℝ) ^ (144 : ℕ) * (2 : ℝ) ^ (192 : ℕ)) := by
        have hL : (31 * (2 : ℝ) ^ (42 : ℕ)) * ((2 : ℝ) ^ (144 : ℕ) * (2 : ℝ) ^ (192 : ℕ)) =
            31 * (2 : ℝ) ^ (378 : ℕ) := by rw [mul_assoc, ← hpow_fac]
        have hR : (murogaWeightBound s : ℝ) * (stairConst (2 ^ 191) + 1) *
              ((413 : ℝ) * (2 : ℝ) ^ (144 : ℕ)) * (2 : ℝ) ^ (192 : ℕ) ≤
            ((murogaWeightBound s : ℝ) * (87 * 413 : ℝ)) * ((2 : ℝ) ^ (144 : ℕ) * (2 : ℝ) ^ (192 : ℕ)) := by
          have hmul := mul_le_mul_of_nonneg_left hden_le (Nat.cast_nonneg (murogaWeightBound s))
          have heq1 : (murogaWeightBound s : ℝ) * (stairConst (2 ^ 191) + 1) * ((413 : ℝ) * (2 : ℝ) ^ (144 : ℕ)) * (2 : ℝ) ^ (192 : ℕ) =
              (murogaWeightBound s : ℝ) * ((stairConst (2 ^ 191) + 1) * ((413 : ℝ) * (2 : ℝ) ^ (144 : ℕ)) * (2 : ℝ) ^ (192 : ℕ)) := by ring
          have heq2 : (murogaWeightBound s : ℝ) * ((87 * 413 : ℝ) * ((2 : ℝ) ^ (144 : ℕ) * (2 : ℝ) ^ (192 : ℕ))) =
              ((murogaWeightBound s : ℝ) * (87 * 413 : ℝ)) * ((2 : ℝ) ^ (144 : ℕ) * (2 : ℝ) ^ (192 : ℕ)) := by ring
          exact (heq1.trans_le hmul).trans_eq heq2
        exact hL.le.trans (hV_lo.trans (hs.trans hR))
      have hcancel := le_of_mul_le_mul_right hs1 (by positivity : (0 : ℝ) < (2 : ℝ) ^ (144 : ℕ) * (2 : ℝ) ^ (192 : ℕ))
      have hmw_gt : 3700000000 < murogaWeightBound s := by
        exact_mod_cast (lt_of_mul_lt_mul_right (lt_of_lt_of_le hnum_gt hcancel) (by norm_num : (0 : ℝ) ≤ (87 * 413 : ℝ)))
      by_contra hlt21
      have hmw_le : murogaWeightBound s ≤ murogaWeightBound 20 := murogaWeightBound_mono (by omega)
      have hmw20 : murogaWeightBound 20 ≤ 1500000000 := by
        by_contra hgt
        have hsq := murogaWeightBound_sq_mul_four_pow_le 20
        have hlt : 20 ^ 2 * (20 + 1) ^ (20 + 1) < 1500000000 ^ 2 * 4 ^ 20 := by decide
        have hge : 1500000000 ^ 2 * 4 ^ 20 ≤ (murogaWeightBound 20) ^ 2 * 4 ^ 20 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (le_of_not_ge hgt) 2)
        exact absurd (lt_of_le_of_lt (hge.trans hsq) hlt) (lt_irrefl _)
      omega
  · -- Part 2: Unbalanced `(252, 131)` Total-Extension `signRank ≥ 2^22` (`> 4M`)!
    have hp_leR : (c.p : ℝ) ≤ (2 : ℝ) ^ (384 : ℕ) := by exact_mod_cast hp_le
    have hsqrtp : Real.sqrt (c.p : ℝ) ≤ (2 : ℝ) ^ (192 : ℕ) :=
      sqrt_le_mul_two_pow (c := 1) (r := 1) (k := 192) zero_le_one
        (by simpa using hp_leR) (by norm_num) |> fun h => by simpa using h
    have hwin : (1 : ℝ) + (c.p : ℝ) + (2 + 3 * Real.log (c.p : ℝ)) * Real.sqrt (c.p : ℝ) < 2 * (c.n : ℝ) := by
      have hn_loR : (3 : ℝ) * (2 : ℝ) ^ (382 : ℕ) < (c.n : ℝ) := by exact_mod_cast hn_lo
      have h2 : (2 + 3 * Real.log (c.p : ℝ)) * Real.sqrt (c.p : ℝ) ≤ 803 * (2 : ℝ) ^ (192 : ℕ) :=
        mul_le_mul (by linarith only [hlogp]) hsqrtp (Real.sqrt_nonneg _) (by norm_num)
      have hsmall : (1 : ℝ) + 803 * (2 : ℝ) ^ (192 : ℕ) < (2 : ℝ) ^ (383 : ℕ) := by
        have h1 : (804 : ℝ) * (2 : ℝ) ^ (192 : ℕ) < (2 : ℝ) ^ (383 : ℕ) := by
          rw [show (383 : ℕ) = 191 + 192 by decide, pow_add]
          have : (804 : ℝ) < (2 : ℝ) ^ (191 : ℕ) :=
            (by norm_num : (804 : ℝ) < (2 : ℝ) ^ (10 : ℕ)).trans_le (pow_le_pow_right₀ (by norm_num) (by decide))
          exact mul_lt_mul_of_pos_right this (by positivity)
        have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ (192 : ℕ) := one_le_pow₀ (by norm_num)
        calc (1 : ℝ) + 803 * (2 : ℝ) ^ (192 : ℕ)
            ≤ (2 : ℝ) ^ (192 : ℕ) + 803 * (2 : ℝ) ^ (192 : ℕ) := add_le_add h1le le_rfl
          _ = 804 * (2 : ℝ) ^ (192 : ℕ) := by ring
          _ < (2 : ℝ) ^ (383 : ℕ) := h1
      have h6 : 2 * ((3 : ℝ) * (2 : ℝ) ^ (382 : ℕ)) = (2 : ℝ) ^ (384 : ℕ) + (2 : ℝ) ^ (383 : ℕ) := by
        rw [show (384 : ℕ) = 2 + 382 by decide, show (383 : ℕ) = 1 + 382 by decide, pow_add, pow_add]
        generalize (2 : ℝ) ^ (382 : ℕ) = P; ring
      calc (1 : ℝ) + (c.p : ℝ) + (2 + 3 * Real.log (c.p : ℝ)) * Real.sqrt (c.p : ℝ)
          = (c.p : ℝ) + ((1 : ℝ) + (2 + 3 * Real.log (c.p : ℝ)) * Real.sqrt (c.p : ℝ)) := by ring
        _ < (2 : ℝ) ^ (384 : ℕ) + (2 : ℝ) ^ (383 : ℕ) :=
            add_lt_add_of_le_of_lt hp_leR ((add_le_add le_rfl h2).trans_lt hsmall)
        _ = 2 * ((3 : ℝ) * (2 : ℝ) ^ (382 : ℕ)) := h6.symm
        _ < 2 * (c.n : ℝ) := mul_lt_mul_of_pos_left hn_loR two_pos
    have hbase := sw_generator_avg_total_signRank_lb hp5 hdisc hn3 hord hwin 252 131
      (by rw [show (252 + 131 : ℕ) = 383 by decide]; exact hp_ge383)
    set D_col : ℝ := ((2 ^ 252 : ℝ) + (2 + 3 * Real.log (c.p : ℝ)) * Real.sqrt (c.p : ℝ)) / 2
    set B_lsb50 : ℝ := 2 * ((2 / Real.pi) * (Real.log (c.n : ℝ) + 2)) *
      (((c.n : ℝ) / ((c.n - 1 : ℕ) : ℝ)) * ((2 ^ 131 : ℝ) * D_col) *
        (D_col + 4 * ((2 ^ 131 - 1 : ℕ) : ℝ))) ^ ((1 : ℝ) / 4)
    set B_chi : ℝ := Real.sqrt ((2 ^ 252 : ℝ) + ((2 ^ 131 - 1 : ℕ) : ℝ) *
      ((5 + 6 * Real.log (c.p : ℝ)) * Real.sqrt (c.p : ℝ)))
    have hlogp_nn : 0 ≤ Real.log (c.p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ c.p))
    have hD_nn : 0 ≤ D_col := by dsimp only [D_col]; positivity
    have hD_le : D_col ≤ (0.5001 : ℝ) * (2 : ℝ) ^ (252 : ℕ) := by
      dsimp only [D_col]
      have h1 : (2 + 3 * Real.log (c.p : ℝ)) * Real.sqrt (c.p : ℝ) ≤ 803 * (2 : ℝ) ^ (192 : ℕ) :=
        mul_le_mul (by linarith only [hlogp]) hsqrtp (Real.sqrt_nonneg _) (by norm_num)
      have h2 : (803 : ℝ) * (2 : ℝ) ^ (192 : ℕ) ≤ (0.0002 : ℝ) * (2 : ℝ) ^ (252 : ℕ) := by
        rw [show (252 : ℕ) = 60 + 192 by decide, pow_add, ← mul_assoc]
        have h60 : (803 : ℝ) ≤ (0.0002 : ℝ) * (2 : ℝ) ^ (60 : ℕ) := by
          have h0 : (803 : ℝ) ≤ (0.0002 : ℝ) * (2 : ℝ) ^ (24 : ℕ) := by norm_num
          have hle : (2 : ℝ) ^ (24 : ℕ) ≤ (2 : ℝ) ^ (60 : ℕ) := pow_le_pow_right₀ (by norm_num) (by decide)
          have hm := mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 0.0002)
          linarith only [h0, hm]
        exact mul_le_mul_of_nonneg_right h60 (by positivity)
      linarith
    have hBchi_le : B_chi ≤ (57 : ℝ) * (2 : ℝ) ^ (161 : ℕ) := by
      dsimp only [B_chi]
      refine sqrt_le_mul_two_pow (c := 3216) (r := 57) (k := 161) (by norm_num) ?_ (by norm_num)
      have hW : (5 + 6 * Real.log (c.p : ℝ)) * Real.sqrt (c.p : ℝ) ≤ 1607 * (2 : ℝ) ^ (192 : ℕ) :=
        mul_le_mul (by linarith only [hlogp]) hsqrtp (Real.sqrt_nonneg _) (by norm_num)
      have hY : ((2 ^ 131 - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (131 : ℕ) := by exact_mod_cast Nat.sub_le (2 ^ 131) 1
      have hmul := mul_le_mul hY hW (by positivity) (by positivity)
      have hpow1 : (2 : ℝ) ^ (131 : ℕ) * (1607 * (2 : ℝ) ^ (192 : ℕ)) = 3214 * (2 : ℝ) ^ (2 * 161 : ℕ) := by
        rw [show (131 : ℕ) = 1 + 130 by decide, pow_add, show 2 * 161 = 130 + 192 by decide, pow_add]; ring
      have hpow2 : (2 : ℝ) ^ (252 : ℕ) ≤ (2 : ℝ) ^ (2 * 161 : ℕ) := pow_le_pow_right₀ (by norm_num) (by decide)
      calc (2 : ℝ) ^ (252 : ℕ) + ((2 ^ 131 - 1 : ℕ) : ℝ) * ((5 + 6 * Real.log (c.p : ℝ)) * Real.sqrt (c.p : ℝ))
          ≤ (2 : ℝ) ^ (2 * 161 : ℕ) + 3214 * (2 : ℝ) ^ (2 * 161 : ℕ) :=
            add_le_add hpow2 (hmul.trans_eq hpow1)
        _ ≤ 3216 * (2 : ℝ) ^ (2 * 161 : ℕ) := by
            have h1 : (1 + 3214 : ℝ) ≤ 3216 := by norm_num
            have hm := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * 161 : ℕ))
            generalize (2 : ℝ) ^ (2 * 161 : ℕ) = P at hm ⊢; linarith only [hm]
    have hBlsb_le : B_lsb50 ≤ (52 : ℝ) * (2 : ℝ) ^ (161 : ℕ) := by
      dsimp only [B_lsb50]
      have hratio_n : (c.n : ℝ) / ((c.n - 1 : ℕ) : ℝ) ≤ 1.0001 := by
        have hn1_pos : (0 : ℝ) < ((c.n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [div_le_iff₀ hn1_pos]
        have h2 : (c.n : ℝ) = ((c.n - 1 : ℕ) : ℝ) + 1 := by rw [Nat.cast_sub (by omega)]; simp
        have h3 : (10000 : ℝ) ≤ ((c.n - 1 : ℕ) : ℝ) := by
          have h15 : 10001 ≤ 2 ^ 192 :=
            le_trans (by decide : 10001 ≤ 2 ^ 15) (Nat.pow_le_pow_right (by decide) (by decide))
          have hmul1 : 10001 ≤ 2 ^ 192 * 2 ^ 190 :=
            le_trans h15 (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow)
          have hmul2 : 10001 ≤ 3 * (2 ^ 192 * 2 ^ 190) :=
            le_trans hmul1 (Nat.le_mul_of_pos_left _ (by decide))
          have : 10000 ≤ c.n - 1 := by omega
          exact_mod_cast this
        linarith
      have hrad : ((c.n : ℝ) / ((c.n - 1 : ℕ) : ℝ)) * ((2 ^ 131 : ℝ) * D_col) *
          (D_col + 4 * ((2 ^ 131 - 1 : ℕ) : ℝ)) ≤ (2.01 : ℝ) * (2 : ℝ) ^ (4 * 158 : ℕ) := by
        have hsum_le : D_col + 4 * ((2 ^ 131 - 1 : ℕ) : ℝ) ≤ (0.5002 : ℝ) * (2 : ℝ) ^ (252 : ℕ) := by
          have hY : ((2 ^ 131 - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (131 : ℕ) := by exact_mod_cast Nat.sub_le (2 ^ 131) 1
          have hnum : (4 : ℝ) * (2 : ℝ) ^ (131 : ℕ) ≤ (0.0001 : ℝ) * (2 : ℝ) ^ (252 : ℕ) := by
            rw [show (252 : ℕ) = 121 + 131 by decide, pow_add, ← mul_assoc]
            have h121 : (4 : ℝ) ≤ (0.0001 : ℝ) * (2 : ℝ) ^ (121 : ℕ) := by
              have h0 : (4 : ℝ) ≤ (0.0001 : ℝ) * (2 : ℝ) ^ (20 : ℕ) := by norm_num
              have hle : (2 : ℝ) ^ (20 : ℕ) ≤ (2 : ℝ) ^ (121 : ℕ) := pow_le_pow_right₀ (by norm_num) (by decide)
              have hm := mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 0.0001)
              linarith only [h0, hm]
            exact mul_le_mul_of_nonneg_right h121 (by positivity)
          linarith
        have h1 : ((c.n : ℝ) / ((c.n - 1 : ℕ) : ℝ)) * ((2 ^ 131 : ℝ) * D_col) ≤
            (1.0001 : ℝ) * ((2 : ℝ) ^ (131 : ℕ) * ((0.5001 : ℝ) * (2 : ℝ) ^ (252 : ℕ))) :=
          mul_le_mul hratio_n (mul_le_mul_of_nonneg_left hD_le (by positivity)) (by positivity) (by norm_num)
        have h2 := mul_le_mul h1 hsum_le (by positivity) (by positivity)
        refine h2.trans ?_
        have hpow : (2 : ℝ) ^ (131 : ℕ) * (2 : ℝ) ^ (252 : ℕ) * (2 : ℝ) ^ (252 : ℕ) =
            8 * (2 : ℝ) ^ (4 * 158 : ℕ) := by
          rw [← pow_add, ← pow_add, show 131 + 252 + 252 = (4 * 158) + 3 by decide, pow_add]
          generalize (2 : ℝ) ^ (4 * 158 : ℕ) = P; ring
        have hlhs : (1.0001 : ℝ) * ((2 : ℝ) ^ (131 : ℕ) * ((0.5001 : ℝ) * (2 : ℝ) ^ (252 : ℕ))) *
            ((0.5002 : ℝ) * (2 : ℝ) ^ (252 : ℕ)) =
            (1.0001 * 0.5001 * 0.5002 * 8 : ℝ) * (2 : ℝ) ^ (4 * 158 : ℕ) := by
          calc _ = (1.0001 * 0.5001 * 0.5002 : ℝ) * ((2 : ℝ) ^ (131 : ℕ) * (2 : ℝ) ^ (252 : ℕ) * (2 : ℝ) ^ (252 : ℕ)) := by ring
            _ = _ := by rw [hpow]; generalize (2 : ℝ) ^ (4 * 158 : ℕ) = P; ring
        rw [hlhs]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      have hq_le := rpow_quarter_le_mul_two_pow (by positivity) (by norm_num) hrad
        (by norm_num : (2.01 : ℝ) ≤ (1.20 : ℝ) ^ 4)
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hL1 zero_le_two) hq_le
        (Real.rpow_nonneg (by positivity) _) (by norm_num)
      have hpow3 : (2 : ℝ) ^ (161 : ℕ) = 8 * (2 : ℝ) ^ (158 : ℕ) := by
        rw [show (161 : ℕ) = 3 + 158 by decide, pow_add]; norm_num
      rw [hpow3]; linarith
    have hden_pos : 0 < 2 * B_lsb50 + B_chi := by
      have hBchi_pos : 0 < B_chi := Real.sqrt_pos.mpr (by positivity)
      have hBl_nn : 0 ≤ B_lsb50 := by
        dsimp only [B_lsb50]
        have : 0 ≤ Real.log (c.n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ c.n))
        positivity
      linarith
    have hratio_gt : (8000000 : ℝ) < Real.sqrt ((2 : ℝ) ^ (252 + 131)) / (2 * B_lsb50 + B_chi) := by
      rw [lt_div_iff₀ hden_pos]
      have hden_le : 2 * B_lsb50 + B_chi ≤ (161 : ℝ) * (2 : ℝ) ^ (161 : ℕ) := by linarith
      have hnum_lo := mul_two_pow_le_sqrt_two_pow_odd 191
      rw [show 2 * 191 + 1 = 252 + 131 by decide] at hnum_lo
      have hpow30 : (2 : ℝ) ^ (191 : ℕ) = (2 : ℝ) ^ (30 : ℕ) * (2 : ℝ) ^ (161 : ℕ) := by rw [← pow_add]
      have hgt1 : (8000000 : ℝ) * (161 : ℝ) < (1.41 : ℝ) * (2 : ℝ) ^ (30 : ℕ) := by norm_num
      have hgt2 : (8000000 : ℝ) * ((161 : ℝ) * (2 : ℝ) ^ (161 : ℕ)) <
          (1.41 : ℝ) * (2 : ℝ) ^ (191 : ℕ) := by
        rw [hpow30, show (1.41 : ℝ) * ((2 : ℝ) ^ (30 : ℕ) * (2 : ℝ) ^ (161 : ℕ)) =
            ((1.41 : ℝ) * (2 : ℝ) ^ (30 : ℕ)) * (2 : ℝ) ^ (161 : ℕ) by ring,
            show (8000000 : ℝ) * ((161 : ℝ) * (2 : ℝ) ^ (161 : ℕ)) =
            ((8000000 : ℝ) * (161 : ℝ)) * (2 : ℝ) ^ (161 : ℕ) by ring]
        exact mul_lt_mul_of_pos_right hgt1 (by positivity)
      have hmul_den := mul_le_mul_of_nonneg_left hden_le (by norm_num : (0 : ℝ) ≤ 8000000)
      exact (hmul_den.trans_lt hgt2).trans_le hnum_lo
    refine hbase.trans (Finset.card_le_card fun α hα => ?_)
    rw [Finset.mem_filter] at hα ⊢
    refine ⟨hα.1, fun F hF => ?_⟩
    have hgt_nat : 8000000 < signRank (boolSignMatrix F) := by
      exact_mod_cast (lt_of_lt_of_le hratio_gt (hα.2 F hF))
    exact ⟨by omega, by omega⟩

open Classical in
/-- **NIST `P-521` (`secp521r1`, `y² = x³ - 3x + b`) Concrete Zero-Weil `MAJ_s ∘ RealLTF`
(`> 2^48`, `> 2.8 × 10^{14}` voters!), Unrestricted `THR_s ∘ THR` (`≥ 29`), AND Total-Extension
`signRank ≥ 2^34` (`> 1.7 × 10^{10}`!)!** -/
theorem p521_generator_avg_maj_thr_and_signRank
    [Fact P521.p.Prime] [Fact P521.n.Prime] (hord : addOrderOf P521.G = P521.n) :
    ((P521.n - 1) / 2 ≤ ((Finset.univ.erase (0 : ZMod P521.n)).filter fun α =>
      (∀ {s : ℕ} (C : Depth2MajCircuit 521 s),
        (∀ q ∈ swValidSet (n := P521.n) P521.G 262 259 0,
          C.eval (splitLowBits 262 259 521 0 q.1 q.2) =
            swLsbAtGen (n := P521.n) P521.G α (q.1.val + 2 ^ 262 * q.2.val)) →
        280000000000000 < s ∧ 2 ^ 48 < s) ∧
      (∀ {s : ℕ} (C : Depth2ThrCircuit 521 s),
        (∀ q ∈ swValidSet (n := P521.n) P521.G 262 259 0,
          C.eval (splitLowBits 262 259 521 0 q.1 q.2) =
            swLsbAtGen (n := P521.n) P521.G α (q.1.val + 2 ^ 262 * q.2.val)) →
        29 ≤ s)).card) ∧
    ((P521.n - 1) / 2 ≤ ((Finset.univ.erase (0 : ZMod P521.n)).filter fun α =>
      ∀ (F : Fin (2 ^ 343) → Fin (2 ^ 177) → Bool),
        (∀ q ∈ swValidSet (n := P521.n) P521.G 343 177 0,
          F q.1 q.2 = swLsbAtGen (n := P521.n) P521.G α (q.1.val + 2 ^ 343 * q.2.val)) →
        2 ^ 34 ≤ signRank (boolSignMatrix F)).card) := by
  have hp5 : 5 ≤ P521.p := P521.p_ge_five
  have hn3 : 3 < P521.n := P521.n_gt_three
  have hdisc := P521.disc_ne_zero
  have hn_prime : Nat.Prime P521.n := Fact.out
  have hp_le : P521.p ≤ 2 ^ 521 := le_of_lt P521.p_lt_2pow521
  have hn_le : P521.n ≤ 2 ^ 521 := le_of_lt (lt_trans P521.n_lt_p P521.p_lt_2pow521)
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hlog2 : Real.log 2 < 0.6932 := by linarith [Real.log_two_lt_d9]
  have hlogp : Real.log (P521.p : ℝ) ≤ 362 := by
    have h1 := (Real.log_le_log (by positivity) (by exact_mod_cast hp_le : (P521.p : ℝ) ≤ (2 : ℝ) ^ (521 : ℕ))).trans
      (log_two_pow_le 521)
    linarith
  have hL1 : (2 / Real.pi) * (Real.log (P521.n : ℝ) + 2) ≤ 232 := by
    have hlogn : Real.log (P521.n : ℝ) ≤ 521 * 0.6932 :=
      (Real.log_le_log (by positivity) (by exact_mod_cast hn_le : (P521.n : ℝ) ≤ (2 : ℝ) ^ (521 : ℕ))).trans
        (log_two_pow_le 521)
    rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos]
    have h1 : (2 : ℝ) * (Real.log (P521.n : ℝ) + 2) ≤ 727 := by linarith only [hlogn]
    have h2 : (727 : ℝ) ≤ 232 * Real.pi := by linarith only [hpi_lo]
    exact h1.trans h2
  have hsqrt521_le : Real.sqrt ((2 : ℝ) ^ (521 : ℕ)) ≤ (1.42 : ℝ) * (2 : ℝ) ^ (260 : ℕ) :=
    sqrt_le_mul_two_pow (c := 2) (r := 1.42) (k := 260) (by norm_num)
      (by rw [show (521 : ℕ) = 1 + 2 * 260 by decide, pow_add, pow_one]) (by norm_num)
  constructor
  · -- Part 1: Zero-Weil `(262, 259)` `MAJ_s ∘ RealLTF` (`> 2^48`) & `THR_s ∘ THR` (`≥ 29`)!
    have hVcard : (swValidSet (n := P521.n) P521.G 262 259 0).card = (P521.n - 1) / 2 :=
      swValidSet_full_card hp5 hn_prime hn3 hord (by rwa [show (262 + 259 : ℕ) = 521 by decide])
    have hcol : ∀ v : Fin (2 ^ 259),
        (((swValidSet (n := P521.n) P521.G 262 259 0).filter fun q => q.2 = v).card : ℝ) ≤
          ((2 ^ 262 : ℕ) : ℝ) := swValidSet_col_card_le_two_pow P521.G 262 259 0
    have hgen := (generator_avg_lsb_opNorm_le hp5 hn3 hord 262 259 0 ((2 ^ 262 : ℕ) : ℝ)
      (by positivity) hcol).2
    set B_avg : ℝ := ((2 / Real.pi) * (Real.log (P521.n : ℝ) + 2)) *
      (((P521.n : ℝ) / ((P521.n - 1 : ℕ) : ℝ)) * ((swValidSet (n := P521.n) P521.G 262 259 0).card : ℝ) *
        (((2 ^ 262 : ℕ) : ℝ) + 4 * ((2 ^ 259 - 1 : ℕ) : ℝ))) ^ ((1 : ℝ) / 4)
    have hB_num : 2 * B_avg ≤ (729 : ℝ) * (2 : ℝ) ^ (195 : ℕ) := by
      have hrad : ((P521.n : ℝ) / ((P521.n - 1 : ℕ) : ℝ)) *
          ((swValidSet (n := P521.n) P521.G 262 259 0).card : ℝ) *
          (((2 ^ 262 : ℕ) : ℝ) + 4 * ((2 ^ 259 - 1 : ℕ) : ℝ)) ≤ 6 * (2 : ℝ) ^ (4 * 195 : ℕ) := by
        rw [hVcard]
        have hV_le : (((P521.n - 1) / 2 : ℕ) : ℝ) ≤ ((P521.n - 1 : ℕ) : ℝ) / 2 := by
          rw [le_div_iff₀ two_pos]; exact_mod_cast Nat.div_mul_le_self (P521.n - 1) 2
        have hfac_le : ((2 ^ 262 : ℕ) : ℝ) + 4 * ((2 ^ 259 - 1 : ℕ) : ℝ) ≤
            (3 : ℝ) / 2 * (2 : ℝ) ^ (262 : ℕ) := by
          have hsub : ((2 ^ 259 - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (259 : ℕ) := by exact_mod_cast Nat.sub_le (2 ^ 259) 1
          have hpow : (2 : ℝ) ^ (262 : ℕ) = 8 * (2 : ℝ) ^ (259 : ℕ) := by
            rw [show (262 : ℕ) = 3 + 259 by decide, pow_add]; norm_num
          have hcast : ((2 ^ 262 : ℕ) : ℝ) = (2 : ℝ) ^ (262 : ℕ) := by rw [Nat.cast_pow, Nat.cast_ofNat]
          calc ((2 ^ 262 : ℕ) : ℝ) + 4 * ((2 ^ 259 - 1 : ℕ) : ℝ)
              = 8 * (2 : ℝ) ^ (259 : ℕ) + 4 * ((2 ^ 259 - 1 : ℕ) : ℝ) := by rw [hcast, hpow]
            _ ≤ 8 * (2 : ℝ) ^ (259 : ℕ) + 4 * (2 : ℝ) ^ (259 : ℕ) :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_left hsub (by norm_num))
            _ = (3 : ℝ) / 2 * (2 : ℝ) ^ (262 : ℕ) := by rw [hpow]; generalize (2 : ℝ) ^ (259 : ℕ) = P; ring
        have hn1_pos : (0 : ℝ) < ((P521.n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hprod1 : ((P521.n : ℝ) / ((P521.n - 1 : ℕ) : ℝ)) * (((P521.n - 1) / 2 : ℕ) : ℝ) ≤ (P521.n : ℝ) / 2 := by
          calc _ ≤ ((P521.n : ℝ) / ((P521.n - 1 : ℕ) : ℝ)) * (((P521.n - 1 : ℕ) : ℝ) / 2) :=
                mul_le_mul_of_nonneg_left hV_le (by positivity)
            _ = (P521.n : ℝ) / 2 := by field_simp [hn1_pos.ne']
        have hn_leR : (P521.n : ℝ) ≤ (2 : ℝ) ^ (521 : ℕ) := by exact_mod_cast hn_le
        calc _ ≤ ((P521.n : ℝ) / 2) * ((3 : ℝ) / 2 * (2 : ℝ) ^ (262 : ℕ)) :=
              mul_le_mul hprod1 hfac_le (by positivity) (by positivity)
          _ ≤ ((2 : ℝ) ^ (521 : ℕ) / 2) * ((3 : ℝ) / 2 * (2 : ℝ) ^ (262 : ℕ)) := by gcongr
          _ = 6 * (2 : ℝ) ^ (4 * 195 : ℕ) := by
              have hpow : (2 : ℝ) ^ (521 : ℕ) * (2 : ℝ) ^ (262 : ℕ) = 8 * (2 : ℝ) ^ (4 * 195 : ℕ) := by
                rw [← pow_add, show 521 + 262 = (4 * 195) + 3 by decide, pow_add]
                generalize (2 : ℝ) ^ (4 * 195 : ℕ) = P; ring
              calc ((2 : ℝ) ^ (521 : ℕ) / 2) * ((3 : ℝ) / 2 * (2 : ℝ) ^ (262 : ℕ))
                  = (3 / 4 : ℝ) * ((2 : ℝ) ^ (521 : ℕ) * (2 : ℝ) ^ (262 : ℕ)) := by
                      generalize (2 : ℝ) ^ (521 : ℕ) = P1; generalize (2 : ℝ) ^ (262 : ℕ) = P2; ring
                _ = 6 * (2 : ℝ) ^ (4 * 195 : ℕ) := by
                      rw [hpow]; generalize (2 : ℝ) ^ (4 * 195 : ℕ) = P; ring
      have hq_le := rpow_quarter_le_mul_two_pow (by positivity) (by norm_num) hrad
        (by norm_num : (6 : ℝ) ≤ (1.57 : ℝ) ^ 4)
      have hB_le : B_avg ≤ 232 * ((1.57 : ℝ) * (2 : ℝ) ^ (195 : ℕ)) :=
        mul_le_mul hL1 hq_le (Real.rpow_nonneg (by positivity) _) (by norm_num)
      have h2B := mul_le_mul_of_nonneg_left hB_le zero_le_two
      have hrhs : 2 * (232 * ((1.57 : ℝ) * (2 : ℝ) ^ (195 : ℕ))) ≤ (729 : ℝ) * (2 : ℝ) ^ (195 : ℕ) := by
        have : (2 * 232 * 1.57 : ℝ) ≤ 729 := by norm_num
        have hm := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (195 : ℕ))
        calc 2 * (232 * ((1.57 : ℝ) * (2 : ℝ) ^ (195 : ℕ))) = (2 * 232 * 1.57 : ℝ) * (2 : ℝ) ^ (195 : ℕ) := by ring
          _ ≤ (729 : ℝ) * (2 : ℝ) ^ (195 : ℕ) := hm
      exact h2B.trans hrhs
    have hsc : stairConst (2 ^ 259) + 1 ≤ 117 := by
      have h1 := stairConst_two_pow_le 259 (by decide)
      have h4pi : 4 / Real.pi ≤ 1.2733 := by rw [div_le_iff₀ Real.pi_pos]; linarith only [hpi_lo]
      have hpi14 : Real.pi / 14 ≤ 0.2245 := by linarith only [hpi_hi]
      have hpar : 1 + (1 / 2 : ℝ) * ((259 - 1 : ℕ) : ℝ) * Real.log 2 ≤ 90.43 := by
        have : ((259 - 1 : ℕ) : ℝ) = 258 := by norm_num
        rw [this]; linarith only [hlog2]
      have hpar_nn : 0 ≤ 1 + (1 / 2 : ℝ) * ((259 - 1 : ℕ) : ℝ) * Real.log 2 := by
        have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num); positivity
      have hmul : (4 / Real.pi) * (1 + (1 / 2 : ℝ) * ((259 - 1 : ℕ) : ℝ) * Real.log 2) ≤ 115.2 :=
        (mul_le_mul h4pi hpar hpar_nn (by norm_num)).trans (by norm_num)
      calc stairConst (2 ^ 259) + 1
          ≤ ((4 / Real.pi) * (1 + (1 / 2 : ℝ) * ((259 - 1 : ℕ) : ℝ) * Real.log 2) + Real.pi / 14) + 1 :=
            add_le_add h1 le_rfl
        _ ≤ (115.2 + 0.2245) + 1 := add_le_add (add_le_add hmul hpi14) le_rfl
        _ ≤ 117 := by norm_num
    have hV_lo : (31 : ℝ) * (2 : ℝ) ^ (515 : ℕ) ≤
        ((swValidSet (n := P521.n) P521.G 262 259 0).card : ℝ) := by
      rw [hVcard]
      have hnat0 : 31 * (2 ^ 256 * 2 ^ 256 * 2 ^ 3) ≤ (P521.n - 1) / 2 := by decide
      have hnat : 31 * 2 ^ 515 ≤ (P521.n - 1) / 2 := by
        rw [show (515 : ℕ) = 256 + 256 + 3 by decide, pow_add, pow_add]; exact hnat0
      exact_mod_cast hnat
    have hpow_fac : (2 : ℝ) ^ (515 : ℕ) = (2 : ℝ) ^ (60 : ℕ) * ((2 : ℝ) ^ (195 : ℕ) * (2 : ℝ) ^ (260 : ℕ)) := by
      rw [← pow_add, ← pow_add]
    refine hgen.trans (Finset.card_le_card fun α hα => ?_)
    rw [Finset.mem_filter] at hα ⊢
    refine ⟨hα.1, ?_⟩
    have hOp_raw : HasOpNormLe (swValidLsbMatrix (n := P521.n) P521.G 262 259 0 α)
        ((729 : ℝ) * (2 : ℝ) ^ (195 : ℕ)) :=
      ⟨by positivity, fun v => (hα.2.2 v).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hα.2.1 hB_num 2)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _))⟩
    have hlt_V : ((729 : ℝ) * (2 : ℝ) ^ (195 : ℕ)) * Real.sqrt ((2 : ℝ) ^ (262 + 259)) <
        ((swValidSet (n := P521.n) P521.G 262 259 0).card : ℝ) := by
      have h1 : ((729 : ℝ) * (2 : ℝ) ^ (195 : ℕ)) * Real.sqrt ((2 : ℝ) ^ (262 + 259)) ≤
          (729 * 1.42 : ℝ) * ((2 : ℝ) ^ (195 : ℕ) * (2 : ℝ) ^ (260 : ℕ)) := by
        have h2 := mul_le_mul_of_nonneg_left (show Real.sqrt ((2 : ℝ) ^ (262 + 259)) ≤ (1.42 : ℝ) * (2 : ℝ) ^ (260 : ℕ) from hsqrt521_le) (by positivity : (0 : ℝ) ≤ (729 : ℝ) * (2 : ℝ) ^ (195 : ℕ))
        exact h2.trans_eq (by generalize (2 : ℝ) ^ (195 : ℕ) = P1; generalize (2 : ℝ) ^ (260 : ℕ) = P2; ring)
      have hgt1 : (729 * 1.42 : ℝ) < 31 * (2 : ℝ) ^ (60 : ℕ) := by norm_num
      have hgt2 := mul_lt_mul_of_pos_right hgt1 (by positivity : (0 : ℝ) < (2 : ℝ) ^ (195 : ℕ) * (2 : ℝ) ^ (260 : ℕ))
      have hR : (31 * (2 : ℝ) ^ (60 : ℕ)) * ((2 : ℝ) ^ (195 : ℕ) * (2 : ℝ) ^ (260 : ℕ)) =
          31 * (2 : ℝ) ^ (515 : ℕ) := by rw [mul_assoc, ← hpow_fac]
      exact ((h1.trans_lt hgt2).trans_eq hR).trans_le hV_lo
    obtain ⟨hMaj, hThr⟩ := sw_lowBits_maj_and_thr_of_opNorm (bitw := 521) (by decide) α hOp_raw hlt_V
    have hden_le : (stairConst (2 ^ 259) + 1) * ((729 : ℝ) * (2 : ℝ) ^ (195 : ℕ)) *
        Real.sqrt ((2 : ℝ) ^ (262 + 259)) ≤
        (117 * 729 * 1.42 : ℝ) * ((2 : ℝ) ^ (195 : ℕ) * (2 : ℝ) ^ (260 : ℕ)) := by
      have h1 : (stairConst (2 ^ 259) + 1) * ((729 : ℝ) * (2 : ℝ) ^ (195 : ℕ)) ≤
          117 * ((729 : ℝ) * (2 : ℝ) ^ (195 : ℕ)) :=
        mul_le_mul_of_nonneg_right hsc (by positivity)
      have h2 := mul_le_mul h1 (show Real.sqrt ((2 : ℝ) ^ (262 + 259)) ≤ (1.42 : ℝ) * (2 : ℝ) ^ (260 : ℕ) from hsqrt521_le)
        (Real.sqrt_nonneg _) (by positivity)
      exact h2.trans_eq (by generalize (2 : ℝ) ^ (195 : ℕ) = P1; generalize (2 : ℝ) ^ (260 : ℕ) = P2; ring)
    have hnum_gt : (290000000000000 : ℝ) * (117 * 729 * 1.42 : ℝ) < 31 * (2 : ℝ) ^ (60 : ℕ) := by norm_num
    constructor
    · intro s C hC
      have hs := hMaj C hC
      have hs1 : (31 * (2 : ℝ) ^ (60 : ℕ)) * ((2 : ℝ) ^ (195 : ℕ) * (2 : ℝ) ^ (260 : ℕ)) ≤
          ((s : ℝ) * (117 * 729 * 1.42 : ℝ)) * ((2 : ℝ) ^ (195 : ℕ) * (2 : ℝ) ^ (260 : ℕ)) := by
        have hL : (31 * (2 : ℝ) ^ (60 : ℕ)) * ((2 : ℝ) ^ (195 : ℕ) * (2 : ℝ) ^ (260 : ℕ)) =
            31 * (2 : ℝ) ^ (515 : ℕ) := by rw [mul_assoc, ← hpow_fac]
        have hR : (s : ℝ) * (stairConst (2 ^ 259) + 1) * ((729 : ℝ) * (2 : ℝ) ^ (195 : ℕ)) *
              Real.sqrt ((2 : ℝ) ^ (262 + 259)) ≤
            ((s : ℝ) * (117 * 729 * 1.42 : ℝ)) * ((2 : ℝ) ^ (195 : ℕ) * (2 : ℝ) ^ (260 : ℕ)) := by
          have hmul := mul_le_mul_of_nonneg_left hden_le (Nat.cast_nonneg s)
          have heq1 : (s : ℝ) * (stairConst (2 ^ 259) + 1) * ((729 : ℝ) * (2 : ℝ) ^ (195 : ℕ)) * Real.sqrt ((2 : ℝ) ^ (262 + 259)) =
              (s : ℝ) * ((stairConst (2 ^ 259) + 1) * ((729 : ℝ) * (2 : ℝ) ^ (195 : ℕ)) * Real.sqrt ((2 : ℝ) ^ (262 + 259))) := by ring
          have heq2 : (s : ℝ) * ((117 * 729 * 1.42 : ℝ) * ((2 : ℝ) ^ (195 : ℕ) * (2 : ℝ) ^ (260 : ℕ))) =
              ((s : ℝ) * (117 * 729 * 1.42 : ℝ)) * ((2 : ℝ) ^ (195 : ℕ) * (2 : ℝ) ^ (260 : ℕ)) := by rw [← mul_assoc]
          exact (heq1.trans_le hmul).trans_eq heq2
        exact hL.le.trans (hV_lo.trans (hs.trans hR))
      have hcancel := le_of_mul_le_mul_right hs1 (by positivity : (0 : ℝ) < (2 : ℝ) ^ (195 : ℕ) * (2 : ℝ) ^ (260 : ℕ))
      have hgt_nat : 290000000000000 < s := by
        exact_mod_cast (lt_of_mul_lt_mul_right (lt_of_lt_of_le hnum_gt hcancel) (by norm_num : (0 : ℝ) ≤ (117 * 729 * 1.42 : ℝ)))
      exact ⟨by omega, by omega⟩
    · intro s C hC
      obtain ⟨_, hs⟩ := hThr C hC
      have hs1 : (31 * (2 : ℝ) ^ (60 : ℕ)) * ((2 : ℝ) ^ (195 : ℕ) * (2 : ℝ) ^ (260 : ℕ)) ≤
          ((murogaWeightBound s : ℝ) * (117 * 729 * 1.42 : ℝ)) * ((2 : ℝ) ^ (195 : ℕ) * (2 : ℝ) ^ (260 : ℕ)) := by
        have hL : (31 * (2 : ℝ) ^ (60 : ℕ)) * ((2 : ℝ) ^ (195 : ℕ) * (2 : ℝ) ^ (260 : ℕ)) =
            31 * (2 : ℝ) ^ (515 : ℕ) := by rw [mul_assoc, ← hpow_fac]
        have hR : (murogaWeightBound s : ℝ) * (stairConst (2 ^ 259) + 1) *
              ((729 : ℝ) * (2 : ℝ) ^ (195 : ℕ)) * Real.sqrt ((2 : ℝ) ^ (262 + 259)) ≤
            ((murogaWeightBound s : ℝ) * (117 * 729 * 1.42 : ℝ)) * ((2 : ℝ) ^ (195 : ℕ) * (2 : ℝ) ^ (260 : ℕ)) := by
          have hmul := mul_le_mul_of_nonneg_left hden_le (Nat.cast_nonneg (murogaWeightBound s))
          have heq1 : (murogaWeightBound s : ℝ) * (stairConst (2 ^ 259) + 1) * ((729 : ℝ) * (2 : ℝ) ^ (195 : ℕ)) * Real.sqrt ((2 : ℝ) ^ (262 + 259)) =
              (murogaWeightBound s : ℝ) * ((stairConst (2 ^ 259) + 1) * ((729 : ℝ) * (2 : ℝ) ^ (195 : ℕ)) * Real.sqrt ((2 : ℝ) ^ (262 + 259))) := by ring
          have heq2 : (murogaWeightBound s : ℝ) * ((117 * 729 * 1.42 : ℝ) * ((2 : ℝ) ^ (195 : ℕ) * (2 : ℝ) ^ (260 : ℕ))) =
              ((murogaWeightBound s : ℝ) * (117 * 729 * 1.42 : ℝ)) * ((2 : ℝ) ^ (195 : ℕ) * (2 : ℝ) ^ (260 : ℕ)) := by rw [← mul_assoc]
          exact (heq1.trans_le hmul).trans_eq heq2
        exact hL.le.trans (hV_lo.trans (hs.trans hR))
      have hcancel := le_of_mul_le_mul_right hs1 (by positivity : (0 : ℝ) < (2 : ℝ) ^ (195 : ℕ) * (2 : ℝ) ^ (260 : ℕ))
      have hmw_gt : 290000000000000 < murogaWeightBound s := by
        exact_mod_cast (lt_of_mul_lt_mul_right (lt_of_lt_of_le hnum_gt hcancel) (by norm_num : (0 : ℝ) ≤ (117 * 729 * 1.42 : ℝ)))
      by_contra hlt29
      have hmw_le : murogaWeightBound s ≤ murogaWeightBound 28 := murogaWeightBound_mono (by omega)
      have hmw28 : murogaWeightBound 28 ≤ 170000000000000 := by
        by_contra hgt
        have hsq := murogaWeightBound_sq_mul_four_pow_le 28
        have hlt : 28 ^ 2 * (28 + 1) ^ (28 + 1) < 170000000000000 ^ 2 * 4 ^ 28 := by decide
        have hge : 170000000000000 ^ 2 * 4 ^ 28 ≤ (murogaWeightBound 28) ^ 2 * 4 ^ 28 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (le_of_not_ge hgt) 2)
        exact absurd (lt_of_le_of_lt (hge.trans hsq) hlt) (lt_irrefl _)
      omega
  · -- Part 2: Unbalanced `(343, 177)` Total-Extension `signRank ≥ 2^34`!
    have hp_leR : (P521.p : ℝ) ≤ (2 : ℝ) ^ (521 : ℕ) := by exact_mod_cast hp_le
    have hsqrtp : Real.sqrt (P521.p : ℝ) ≤ (1.42 : ℝ) * (2 : ℝ) ^ (260 : ℕ) :=
      (Real.sqrt_le_sqrt hp_leR).trans hsqrt521_le
    have hwin : (1 : ℝ) + (P521.p : ℝ) + (2 + 3 * Real.log (P521.p : ℝ)) * Real.sqrt (P521.p : ℝ) <
        2 * (P521.n : ℝ) := by
      have hn_lo0 : 3 * (2 ^ 256 * 2 ^ 256 * 2 ^ 7) < P521.n := by decide
      have hn_lo : 3 * 2 ^ 519 < P521.n := by
        rw [show (519 : ℕ) = 256 + 256 + 7 by decide, pow_add, pow_add]; exact hn_lo0
      have hn_loR : (3 : ℝ) * (2 : ℝ) ^ (519 : ℕ) < (P521.n : ℝ) := by exact_mod_cast hn_lo
      have h2 : (2 + 3 * Real.log (P521.p : ℝ)) * Real.sqrt (P521.p : ℝ) ≤
          (1088 * 1.42 : ℝ) * (2 : ℝ) ^ (260 : ℕ) := by
        have hm := mul_le_mul (by linarith only [hlogp] : 2 + 3 * Real.log (P521.p : ℝ) ≤ 1088)
          hsqrtp (Real.sqrt_nonneg _) (by norm_num)
        exact hm.trans_eq (by rw [← mul_assoc])
      have hsmall : (1 : ℝ) + (1088 * 1.42 : ℝ) * (2 : ℝ) ^ (260 : ℕ) < (2 : ℝ) ^ (520 : ℕ) := by
        have h1 : (1546 : ℝ) * (2 : ℝ) ^ (260 : ℕ) < (2 : ℝ) ^ (520 : ℕ) := by
          rw [show (520 : ℕ) = 260 + 260 by decide, pow_add]
          have : (1546 : ℝ) < (2 : ℝ) ^ (260 : ℕ) :=
            (by norm_num : (1546 : ℝ) < (2 : ℝ) ^ (11 : ℕ)).trans_le (pow_le_pow_right₀ (by norm_num) (by decide))
          exact mul_lt_mul_of_pos_right this (by positivity)
        have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ (260 : ℕ) := one_le_pow₀ (by norm_num)
        have hcoef : (1 + 1088 * 1.42 : ℝ) ≤ 1546 := by norm_num
        calc (1 : ℝ) + (1088 * 1.42 : ℝ) * (2 : ℝ) ^ (260 : ℕ)
            ≤ (2 : ℝ) ^ (260 : ℕ) + (1088 * 1.42 : ℝ) * (2 : ℝ) ^ (260 : ℕ) := add_le_add h1le le_rfl
          _ = (1 + 1088 * 1.42 : ℝ) * (2 : ℝ) ^ (260 : ℕ) := by generalize (2 : ℝ) ^ (260 : ℕ) = P; ring
          _ ≤ (1546 : ℝ) * (2 : ℝ) ^ (260 : ℕ) := mul_le_mul_of_nonneg_right hcoef (by positivity)
          _ < (2 : ℝ) ^ (520 : ℕ) := h1
      have h6 : 2 * ((3 : ℝ) * (2 : ℝ) ^ (519 : ℕ)) = (2 : ℝ) ^ (521 : ℕ) + (2 : ℝ) ^ (520 : ℕ) := by
        rw [show (521 : ℕ) = 2 + 519 by decide, show (520 : ℕ) = 1 + 519 by decide, pow_add, pow_add]
        generalize (2 : ℝ) ^ (519 : ℕ) = P; ring
      calc (1 : ℝ) + (P521.p : ℝ) + (2 + 3 * Real.log (P521.p : ℝ)) * Real.sqrt (P521.p : ℝ)
          = (P521.p : ℝ) + ((1 : ℝ) + (2 + 3 * Real.log (P521.p : ℝ)) * Real.sqrt (P521.p : ℝ)) := by ring
        _ < (2 : ℝ) ^ (521 : ℕ) + (2 : ℝ) ^ (520 : ℕ) :=
            add_lt_add_of_le_of_lt hp_leR ((add_le_add le_rfl h2).trans_lt hsmall)
        _ = 2 * ((3 : ℝ) * (2 : ℝ) ^ (519 : ℕ)) := h6.symm
        _ < 2 * (P521.n : ℝ) := mul_lt_mul_of_pos_left hn_loR two_pos
    have hXY : 2 ^ (343 + 177) ≤ P521.p := by
      rw [show (343 + 177 : ℕ) = 520 by decide]; exact le_of_lt P521.pow520_lt_p
    have hbase := sw_generator_avg_total_signRank_lb hp5 hdisc hn3 hord hwin 343 177 hXY
    set D_col : ℝ := ((2 ^ 343 : ℝ) + (2 + 3 * Real.log (P521.p : ℝ)) * Real.sqrt (P521.p : ℝ)) / 2
    set B_lsb50 : ℝ := 2 * ((2 / Real.pi) * (Real.log (P521.n : ℝ) + 2)) *
      (((P521.n : ℝ) / ((P521.n - 1 : ℕ) : ℝ)) * ((2 ^ 177 : ℝ) * D_col) *
        (D_col + 4 * ((2 ^ 177 - 1 : ℕ) : ℝ))) ^ ((1 : ℝ) / 4)
    set B_chi : ℝ := Real.sqrt ((2 ^ 343 : ℝ) + ((2 ^ 177 - 1 : ℕ) : ℝ) *
      ((5 + 6 * Real.log (P521.p : ℝ)) * Real.sqrt (P521.p : ℝ)))
    have hlogp_nn : 0 ≤ Real.log (P521.p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ P521.p))
    have hD_nn : 0 ≤ D_col := by dsimp only [D_col]; positivity
    have hD_le : D_col ≤ (0.5001 : ℝ) * (2 : ℝ) ^ (343 : ℕ) := by
      dsimp only [D_col]
      have h1 : (2 + 3 * Real.log (P521.p : ℝ)) * Real.sqrt (P521.p : ℝ) ≤
          (1088 * 1.42 : ℝ) * (2 : ℝ) ^ (260 : ℕ) := by
        have hm := mul_le_mul (by linarith only [hlogp] : 2 + 3 * Real.log (P521.p : ℝ) ≤ 1088)
          hsqrtp (Real.sqrt_nonneg _) (by norm_num)
        exact hm.trans_eq (by rw [← mul_assoc])
      have h2 : (1088 * 1.42 : ℝ) * (2 : ℝ) ^ (260 : ℕ) ≤ (0.0002 : ℝ) * (2 : ℝ) ^ (343 : ℕ) := by
        rw [show (343 : ℕ) = 83 + 260 by decide, pow_add, ← mul_assoc]
        have h83 : (1088 * 1.42 : ℝ) ≤ (0.0002 : ℝ) * (2 : ℝ) ^ (83 : ℕ) := by
          have h0 : (1088 * 1.42 : ℝ) ≤ (0.0002 : ℝ) * (2 : ℝ) ^ (24 : ℕ) := by norm_num
          have hle : (2 : ℝ) ^ (24 : ℕ) ≤ (2 : ℝ) ^ (83 : ℕ) := pow_le_pow_right₀ (by norm_num) (by decide)
          have hm := mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 0.0002)
          exact h0.trans hm
        exact mul_le_mul_of_nonneg_right h83 (by positivity)
      calc ((2 : ℝ) ^ (343 : ℕ) + (2 + 3 * Real.log (P521.p : ℝ)) * Real.sqrt (P521.p : ℝ)) / 2
          ≤ ((2 : ℝ) ^ (343 : ℕ) + (0.0002 : ℝ) * (2 : ℝ) ^ (343 : ℕ)) / 2 :=
            div_le_div_of_nonneg_right (add_le_add le_rfl (h1.trans h2)) two_pos.le
        _ = (0.5001 : ℝ) * (2 : ℝ) ^ (343 : ℕ) := by generalize (2 : ℝ) ^ (343 : ℕ) = P; ring
    have hBchi_le : B_chi ≤ (79 : ℝ) * (2 : ℝ) ^ (218 : ℕ) := by
      dsimp only [B_chi]
      refine sqrt_le_mul_two_pow (c := 6186) (r := 79) (k := 218) (by norm_num) ?_ (by norm_num)
      have hW : (5 + 6 * Real.log (P521.p : ℝ)) * Real.sqrt (P521.p : ℝ) ≤
          (2177 * 1.42 : ℝ) * (2 : ℝ) ^ (260 : ℕ) := by
        have hm := mul_le_mul (by linarith only [hlogp] : 5 + 6 * Real.log (P521.p : ℝ) ≤ 2177)
          hsqrtp (Real.sqrt_nonneg _) (by norm_num)
        exact hm.trans_eq (by rw [← mul_assoc])
      have hY : ((2 ^ 177 - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (177 : ℕ) := by exact_mod_cast Nat.sub_le (2 ^ 177) 1
      have hmul := mul_le_mul hY hW (by positivity) (by positivity)
      have hpow1 : (2 : ℝ) ^ (177 : ℕ) * ((2177 * 1.42 : ℝ) * (2 : ℝ) ^ (260 : ℕ)) =
          (2177 * 1.42 * 2 : ℝ) * (2 : ℝ) ^ (2 * 218 : ℕ) := by
        rw [show (177 : ℕ) = 1 + 176 by decide, pow_add, show 2 * 218 = 176 + 260 by decide, pow_add]
        generalize (2 : ℝ) ^ (176 : ℕ) = P1; generalize (2 : ℝ) ^ (260 : ℕ) = P2; ring
      have hpow2 : (2 : ℝ) ^ (343 : ℕ) ≤ (2 : ℝ) ^ (2 * 218 : ℕ) := pow_le_pow_right₀ (by norm_num) (by decide)
      have h3 : (2177 * 1.42 * 2 : ℝ) ≤ 6185 := by norm_num
      have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * 218 : ℕ))
      calc (2 : ℝ) ^ (343 : ℕ) + ((2 ^ 177 - 1 : ℕ) : ℝ) * ((5 + 6 * Real.log (P521.p : ℝ)) * Real.sqrt (P521.p : ℝ))
          ≤ (2 : ℝ) ^ (2 * 218 : ℕ) + 6185 * (2 : ℝ) ^ (2 * 218 : ℕ) :=
            add_le_add hpow2 ((hmul.trans_eq hpow1).trans h4)
        _ = 6186 * (2 : ℝ) ^ (2 * 218 : ℕ) := by generalize (2 : ℝ) ^ (2 * 218 : ℕ) = P; ring
    have hBlsb_le : B_lsb50 ≤ (70 : ℝ) * (2 : ℝ) ^ (218 : ℕ) := by
      dsimp only [B_lsb50]
      have hratio_n : (P521.n : ℝ) / ((P521.n - 1 : ℕ) : ℝ) ≤ 1.0001 := by
        have hn1_pos : (0 : ℝ) < ((P521.n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [div_le_iff₀ hn1_pos]
        have h2 : (P521.n : ℝ) = ((P521.n - 1 : ℕ) : ℝ) + 1 := by rw [Nat.cast_sub (by omega)]; simp
        have h3 : (10000 : ℝ) ≤ ((P521.n - 1 : ℕ) : ℝ) := by
          have : 10000 ≤ P521.n - 1 := by decide
          exact_mod_cast this
        linarith
      have hrad : ((P521.n : ℝ) / ((P521.n - 1 : ℕ) : ℝ)) * ((2 ^ 177 : ℝ) * D_col) *
          (D_col + 4 * ((2 ^ 177 - 1 : ℕ) : ℝ)) ≤ (2.01 : ℝ) * (2 : ℝ) ^ (4 * 215 : ℕ) := by
        have hsum_le : D_col + 4 * ((2 ^ 177 - 1 : ℕ) : ℝ) ≤ (0.5002 : ℝ) * (2 : ℝ) ^ (343 : ℕ) := by
          have hY : ((2 ^ 177 - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (177 : ℕ) := by exact_mod_cast Nat.sub_le (2 ^ 177) 1
          have hnum : (4 : ℝ) * (2 : ℝ) ^ (177 : ℕ) ≤ (0.0001 : ℝ) * (2 : ℝ) ^ (343 : ℕ) := by
            rw [show (343 : ℕ) = 166 + 177 by decide, pow_add, ← mul_assoc]
            have h166 : (4 : ℝ) ≤ (0.0001 : ℝ) * (2 : ℝ) ^ (166 : ℕ) := by
              have h0 : (4 : ℝ) ≤ (0.0001 : ℝ) * (2 : ℝ) ^ (20 : ℕ) := by norm_num
              have hle : (2 : ℝ) ^ (20 : ℕ) ≤ (2 : ℝ) ^ (166 : ℕ) := pow_le_pow_right₀ (by norm_num) (by decide)
              have hm := mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 0.0001)
              exact h0.trans hm
            exact mul_le_mul_of_nonneg_right h166 (by positivity)
          calc D_col + 4 * ((2 ^ 177 - 1 : ℕ) : ℝ)
              ≤ (0.5001 : ℝ) * (2 : ℝ) ^ (343 : ℕ) + 4 * (2 : ℝ) ^ (177 : ℕ) :=
                add_le_add hD_le (mul_le_mul_of_nonneg_left hY (by norm_num))
            _ ≤ (0.5001 : ℝ) * (2 : ℝ) ^ (343 : ℕ) + (0.0001 : ℝ) * (2 : ℝ) ^ (343 : ℕ) :=
                add_le_add le_rfl hnum
            _ = (0.5002 : ℝ) * (2 : ℝ) ^ (343 : ℕ) := by generalize (2 : ℝ) ^ (343 : ℕ) = P; ring
        have h1 : ((P521.n : ℝ) / ((P521.n - 1 : ℕ) : ℝ)) * ((2 ^ 177 : ℝ) * D_col) ≤
            (1.0001 : ℝ) * ((2 : ℝ) ^ (177 : ℕ) * ((0.5001 : ℝ) * (2 : ℝ) ^ (343 : ℕ))) :=
          mul_le_mul hratio_n (mul_le_mul_of_nonneg_left hD_le (by positivity)) (by positivity) (by norm_num)
        have h2 := mul_le_mul h1 hsum_le (by positivity) (by positivity)
        refine h2.trans ?_
        have hpow : (2 : ℝ) ^ (177 : ℕ) * (2 : ℝ) ^ (343 : ℕ) * (2 : ℝ) ^ (343 : ℕ) =
            8 * (2 : ℝ) ^ (4 * 215 : ℕ) := by
          rw [← pow_add, ← pow_add, show 177 + 343 + 343 = (4 * 215) + 3 by decide, pow_add]
          generalize (2 : ℝ) ^ (4 * 215 : ℕ) = P; ring
        have hlhs : (1.0001 : ℝ) * ((2 : ℝ) ^ (177 : ℕ) * ((0.5001 : ℝ) * (2 : ℝ) ^ (343 : ℕ))) *
            ((0.5002 : ℝ) * (2 : ℝ) ^ (343 : ℕ)) =
            (1.0001 * 0.5001 * 0.5002 * 8 : ℝ) * (2 : ℝ) ^ (4 * 215 : ℕ) := by
          calc _ = (1.0001 * 0.5001 * 0.5002 : ℝ) * ((2 : ℝ) ^ (177 : ℕ) * (2 : ℝ) ^ (343 : ℕ) * (2 : ℝ) ^ (343 : ℕ)) := by
                generalize (2 : ℝ) ^ (343 : ℕ) = P; ring
            _ = _ := by rw [hpow]; generalize (2 : ℝ) ^ (4 * 215 : ℕ) = P; ring
        rw [hlhs]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      have hq_le := rpow_quarter_le_mul_two_pow (by positivity) (by norm_num) hrad
        (by norm_num : (2.01 : ℝ) ≤ (1.20 : ℝ) ^ 4)
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hL1 zero_le_two) hq_le
        (Real.rpow_nonneg (by positivity) _) (by norm_num)
      have hpow3 : (2 : ℝ) ^ (218 : ℕ) = 8 * (2 : ℝ) ^ (215 : ℕ) := by
        rw [show (218 : ℕ) = 3 + 215 by decide, pow_add]; norm_num
      rw [hpow3]
      have hstep : 2 * 232 * (1.20 * (2 : ℝ) ^ (215 : ℕ)) ≤ 70 * (8 * (2 : ℝ) ^ (215 : ℕ)) := by
        have : (2 * 232 * 1.20 : ℝ) ≤ 70 * 8 := by norm_num
        have hm := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (215 : ℕ))
        calc 2 * 232 * (1.20 * (2 : ℝ) ^ (215 : ℕ)) = (2 * 232 * 1.20 : ℝ) * (2 : ℝ) ^ (215 : ℕ) := by ring
          _ ≤ (70 * 8 : ℝ) * (2 : ℝ) ^ (215 : ℕ) := hm
          _ = 70 * (8 * (2 : ℝ) ^ (215 : ℕ)) := by ring
      exact h1.trans hstep
    have hden_pos : 0 < 2 * B_lsb50 + B_chi := by
      have hBchi_pos : 0 < B_chi := Real.sqrt_pos.mpr (by positivity)
      have hBl_nn : 0 ≤ B_lsb50 := by
        dsimp only [B_lsb50]
        have : 0 ≤ Real.log (P521.n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ P521.n))
        positivity
      linarith
    have hratio_gt : ((2 ^ 34 : ℕ) : ℝ) < Real.sqrt ((2 : ℝ) ^ (343 + 177)) / (2 * B_lsb50 + B_chi) := by
      rw [lt_div_iff₀ hden_pos]
      have hden_le : 2 * B_lsb50 + B_chi ≤ (219 : ℝ) * (2 : ℝ) ^ (218 : ℕ) := by
        calc 2 * B_lsb50 + B_chi ≤ 2 * ((70 : ℝ) * (2 : ℝ) ^ (218 : ℕ)) + (79 : ℝ) * (2 : ℝ) ^ (218 : ℕ) :=
              add_le_add (mul_le_mul_of_nonneg_left hBlsb_le zero_le_two) hBchi_le
          _ = (219 : ℝ) * (2 : ℝ) ^ (218 : ℕ) := by ring
      have hsqrt520 : Real.sqrt ((2 : ℝ) ^ (343 + 177)) = (2 : ℝ) ^ (260 : ℕ) := by
        rw [show (343 + 177 : ℕ) = 260 * 2 by decide, pow_mul, Real.sqrt_sq (by positivity)]
      rw [hsqrt520]
      have hpow42 : (2 : ℝ) ^ (260 : ℕ) = (2 : ℝ) ^ (42 : ℕ) * (2 : ℝ) ^ (218 : ℕ) := by rw [← pow_add]
      have hgt1 : ((2 ^ 34 : ℕ) : ℝ) * (219 : ℝ) < (2 : ℝ) ^ (42 : ℕ) := by norm_num
      have hgt2 : ((2 ^ 34 : ℕ) : ℝ) * ((219 : ℝ) * (2 : ℝ) ^ (218 : ℕ)) <
          (2 : ℝ) ^ (260 : ℕ) := by
        rw [hpow42, show ((2 ^ 34 : ℕ) : ℝ) * ((219 : ℝ) * (2 : ℝ) ^ (218 : ℕ)) =
            (((2 ^ 34 : ℕ) : ℝ) * (219 : ℝ)) * (2 : ℝ) ^ (218 : ℕ) by ring]
        exact mul_lt_mul_of_pos_right hgt1 (by positivity)
      have hmul_den := mul_le_mul_of_nonneg_left hden_le (by positivity : (0 : ℝ) ≤ ((2 ^ 34 : ℕ) : ℝ))
      exact hmul_den.trans_lt hgt2
    refine hbase.trans (Finset.card_le_card fun α hα => ?_)
    rw [Finset.mem_filter] at hα ⊢
    refine ⟨hα.1, fun F hF => ?_⟩
    have hgt_nat : 2 ^ 34 < signRank (boolSignMatrix F) := by
      exact_mod_cast (lt_of_lt_of_le hratio_gt (hα.2 F hF))
    omega

end Section6ConcreteMilestones

/-! ## Section 7: Paul's `n = p` Loophole Test — `+G`-vs-`+c` Transfer Operator & Smart Collapse -/

section Section7TransferOperatorLoopholeTest

/-- Scalar-space `x ↦ x + c` shift transfer matrix `S_c` on `ZMod n` for a short Weierstrass
curve generator `G`: entry `(k₁, k₂)` is `1` iff `k₁, k₂ ≠ 0` and `x(k₂ • G) = x(k₁ • G) + c`. -/
noncomputable def swShiftTransferMatrix {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    (G : (swAffCurve p a b).Point) (c : ZMod p) : Matrix (ZMod n) (ZMod n) ℝ :=
  Matrix.of fun k₁ k₂ =>
    if k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ swPtX G k₂.val = swPtX G k₁.val + c then 1 else 0

/-- Circulant time-average limit `M_{G,c}^∞ = (1 / n) ∑_{j : ZMod n} T_G^{-j} S_c T_G^j`. -/
noncomputable def swCirculantTransferLimit {p n : ℕ} [Fact p.Prime] [NeZero n] {a b : ZMod p}
    (G : (swAffCurve p a b).Point) (c : ZMod p) : Matrix (ZMod n) (ZMod n) ℝ :=
  Matrix.of fun k₁ k₂ =>
    (1 / (n : ℝ)) * ∑ j : ZMod n, swShiftTransferMatrix (n := n) G c (k₁ + j) (k₂ + j)

/-- **Prime-Order `+G`-vs-`+c` Circulant RMS Decay (`≤ √(8 / n) ≤ √(20 / n)`):**
On ANY prime-order short Weierstrass curve (`p ≥ 5` prime, `addOrderOf G = n > 3` prime, `c ≠ 0`),
the Bézout collision bound `N_c(Δ) ≤ 4` unconditionally crushes the circulant limit's RMS singular
value to `≤ √(8 / n) ≤ √(20 / n)` (in sharp contrast to `= 1` on Smart `n = p`!). -/
theorem sw_transfer_circulant_rms_le {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ZMod p} {G : (swAffCurve p a b).Point}
    [Fact n.Prime] (hn3 : 3 < n) (hord : addOrderOf G = n)
    {c : ZMod p} (hc : c ≠ 0) :
    let M := swCirculantTransferLimit (n := n) G c
    Real.sqrt ((1 / (n : ℝ)) * ∑ k₁ : ZMod n, ∑ k₂ : ZMod n, (M k₁ k₂) ^ 2) ≤
      Real.sqrt (8 / (n : ℝ)) ∧
    Real.sqrt ((1 / (n : ℝ)) * ∑ k₁ : ZMod n, ∑ k₂ : ZMod n, (M k₁ k₂) ^ 2) ≤
      Real.sqrt (20 / (n : ℝ)) := by
  classical
  extract_lets M
  have hn_prime : Nat.Prime n := Fact.out
  have hn_posR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let N_c : ZMod n → ℕ := fun Δ =>
    (Finset.univ.filter fun k : ZMod n =>
      k ≠ 0 ∧ k + Δ ≠ 0 ∧ swPtX G (k + Δ).val = swPtX G k.val + c).card
  -- Show `M k₁ k₂ = (N_c (k₂ - k₁) : ℝ) / n`!
  have hM_eq : ∀ k₁ k₂ : ZMod n, M k₁ k₂ = (N_c (k₂ - k₁) : ℝ) / (n : ℝ) := fun k₁ k₂ => by
    dsimp only [M, swCirculantTransferLimit, swShiftTransferMatrix, Matrix.of_apply]
    rw [one_div_mul_eq_div]
    congr 1
    have hre : (∑ j : ZMod n,
        if k₁ + j ≠ 0 ∧ k₂ + j ≠ 0 ∧ swPtX G (k₂ + j).val = swPtX G (k₁ + j).val + c
        then (1 : ℝ) else 0) =
        ∑ k : ZMod n,
        if k ≠ 0 ∧ k + (k₂ - k₁) ≠ 0 ∧ swPtX G (k + (k₂ - k₁)).val = swPtX G k.val + c
        then (1 : ℝ) else 0 := by
      refine Fintype.sum_equiv (Equiv.addLeft k₁) _ _ fun j => ?_
      have h1 : k₁ + j + (k₂ - k₁) = k₂ + j := by ring
      simp [Equiv.addLeft, h1]
    rw [hre, Finset.sum_boole]
  -- Bound `N_c Δ ≤ 4` for ALL `Δ : ZMod n` (0 at `Δ = 0`, ≤ 4 by Bézout at `Δ ≠ 0`)!
  have hN_le4 : ∀ Δ : ZMod n, N_c Δ ≤ 4 := fun Δ => by
    by_cases hΔ0 : Δ = 0
    · subst hΔ0
      have hemp : (Finset.univ.filter fun k : ZMod n =>
          k ≠ 0 ∧ k + 0 ≠ 0 ∧ swPtX G (k + 0).val = swPtX G k.val + c) = ∅ := by
        ext k; simp only [add_zero, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]
        intro _ _ h; exact hc (by linear_combination -h)
      dsimp only [N_c]; rw [hemp, Finset.card_empty]; exact Nat.zero_le 4
    · have hΔ1 : 1 ≤ Δ.val := Nat.pos_of_ne_zero fun h0 =>
        hΔ0 (by rw [← ZMod.natCast_zmod_val Δ, h0]; simp)
      have hΔn : Δ.val < n := ZMod.val_lt Δ
      have hbez := weierstrass_x_shift_collision_le_four hp5 hn_prime hn3 hord hc hΔ1 hΔn
      refine (Finset.card_le_card_of_injOn ZMod.val ?_ ?_).trans hbez
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc] at hk ⊢
        have hk1 : 1 ≤ k.val := Nat.pos_of_ne_zero fun h0 =>
          hk.1 (by rw [← ZMod.natCast_zmod_val k, h0]; simp)
        have hkn : k.val < n := ZMod.val_lt k
        have hadd_val : (k + Δ).val = (k.val + Δ.val) % n := ZMod.val_add k Δ
        have hsum_ne : (k.val + Δ.val) % n ≠ 0 := fun h0 =>
          hk.2.1 (by rw [← ZMod.natCast_zmod_val (k + Δ), hadd_val, h0]; simp)
        rw [hadd_val] at hk
        exact ⟨⟨hk1, by omega⟩, hsum_ne, hk.2.2⟩
      · intro k₁ _ k₂ _ h; exact ZMod.val_injective n h
  -- Sum `∑ Δ, N_c Δ ≤ 2 * n` (each `k` has at most 2 scalars `k₂` with `swPtX G k₂ = swPtX G k + c`!).
  have hN_sum : ∑ Δ : ZMod n, N_c Δ ≤ 2 * n := by
    have hswap : ∑ Δ : ZMod n, N_c Δ =
        ∑ k : ZMod n, (Finset.univ.filter fun k₂ : ZMod n =>
          k ≠ 0 ∧ k₂ ≠ 0 ∧ swPtX G k₂.val = swPtX G k.val + c).card := by
      have h1 : ∀ Δ : ZMod n, N_c Δ = ∑ k : ZMod n,
          if k ≠ 0 ∧ k + Δ ≠ 0 ∧ swPtX G (k + Δ).val = swPtX G k.val + c then 1 else 0 := fun Δ => by
        simp [N_c, Finset.sum_boole]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.card_filter]
      exact Fintype.sum_equiv (Equiv.addLeft k) _ _ fun Δ => by simp [Equiv.addLeft]
    rw [hswap]
    calc ∑ k : ZMod n, (Finset.univ.filter fun k₂ : ZMod n =>
            k ≠ 0 ∧ k₂ ≠ 0 ∧ swPtX G k₂.val = swPtX G k.val + c).card
        ≤ ∑ _k : ZMod n, 2 := by
          refine Finset.sum_le_sum fun k _ => ?_
          by_cases hne : (Finset.univ.filter fun k₂ : ZMod n =>
              k ≠ 0 ∧ k₂ ≠ 0 ∧ swPtX G k₂.val = swPtX G k.val + c).Nonempty
          · rcases hne with ⟨k₀, hk₀⟩
            have hk₀f := (Finset.mem_filter.mp hk₀).2
            have hsub : (Finset.univ.filter fun k₂ : ZMod n =>
                k ≠ 0 ∧ k₂ ≠ 0 ∧ swPtX G k₂.val = swPtX G k.val + c) ⊆ {k₀, -k₀} := by
              intro k₂ hk₂
              have hk₂f := (Finset.mem_filter.mp hk₂).2
              have hx_eq : swPtX G k₂.val = swPtX G k₀.val := hk₂f.2.2.trans hk₀f.2.2.symm
              have hk₂1 : 1 ≤ k₂.val := Nat.pos_of_ne_zero fun h0 =>
                hk₂f.2.1 (by rw [← ZMod.natCast_zmod_val k₂, h0]; simp)
              have hk₀1 : 1 ≤ k₀.val := Nat.pos_of_ne_zero fun h0 =>
                hk₀f.2.1 (by rw [← ZMod.natCast_zmod_val k₀, h0]; simp)
              rcases (swPtX_eq_iff hp5 hn_prime hn3 hord hk₂1 (ZMod.val_lt k₂) hk₀1 (ZMod.val_lt k₀)).mp hx_eq with
                heq | hsum
              · exact Finset.mem_insert.mpr (Or.inl (ZMod.val_injective n heq))
              · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr ?_))
                have hadd : (k₂ + k₀ : ZMod n) = 0 := by
                  rw [← ZMod.natCast_zmod_val k₂, ← ZMod.natCast_zmod_val k₀, ← Nat.cast_add, hsum,
                    ZMod.natCast_self]
                exact eq_neg_of_add_eq_zero_left hadd
            exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le 2
      _ = 2 * n := by simp [mul_comm]
  -- Compute `(1 / n) * ∑ k₁ k₂ (M k₁ k₂)² = (1 / n²) * ∑ Δ N_c(Δ)² ≤ 8 / n`!
  have hfrob : (1 / (n : ℝ)) * ∑ k₁ : ZMod n, ∑ k₂ : ZMod n, (M k₁ k₂) ^ 2 ≤ 8 / (n : ℝ) := by
    have hrew : ∑ k₁ : ZMod n, ∑ k₂ : ZMod n, (M k₁ k₂) ^ 2 =
        (n : ℝ) * ∑ Δ : ZMod n, ((N_c Δ : ℝ) / (n : ℝ)) ^ 2 := by
      have hinner : ∀ k₁ : ZMod n, ∑ k₂ : ZMod n, (M k₁ k₂) ^ 2 =
          ∑ Δ : ZMod n, ((N_c Δ : ℝ) / (n : ℝ)) ^ 2 := fun k₁ => by
        simp_rw [hM_eq]
        exact Fintype.sum_equiv (Equiv.subRight k₁) _ _ fun k₂ => rfl
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    rw [hrew]
    have hsq_sum : ∑ Δ : ZMod n, (N_c Δ : ℝ) ^ 2 ≤ 8 * (n : ℝ) := by
      calc ∑ Δ : ZMod n, (N_c Δ : ℝ) ^ 2
          ≤ ∑ Δ : ZMod n, 4 * (N_c Δ : ℝ) := Finset.sum_le_sum fun Δ _ => by
            have h4 : (N_c Δ : ℝ) ≤ 4 := by exact_mod_cast hN_le4 Δ
            nlinarith [Nat.cast_nonneg (α := ℝ) (N_c Δ)]
        _ = 4 * ∑ Δ : ZMod n, (N_c Δ : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ 4 * (2 * (n : ℝ)) := by
            have hR : (∑ Δ : ZMod n, (N_c Δ : ℝ)) ≤ 2 * (n : ℝ) := by
              rw [← Nat.cast_sum]; exact_mod_cast hN_sum
            linarith
        _ = 8 * (n : ℝ) := by ring
    have hsimp : (1 / (n : ℝ)) * ((n : ℝ) * ∑ Δ : ZMod n, ((N_c Δ : ℝ) / (n : ℝ)) ^ 2) =
        (∑ Δ : ZMod n, (N_c Δ : ℝ) ^ 2) / (n : ℝ) ^ 2 := by
      simp_rw [div_pow, ← Finset.sum_div]
      field_simp [hn_posR.ne']
    rw [hsimp, div_le_div_iff₀ (sq_pos_of_pos hn_posR) hn_posR]
    nlinarith
  exact ⟨Real.sqrt_le_sqrt hfrob, Real.sqrt_le_sqrt (hfrob.trans (by
    rw [div_le_div_iff₀ hn_posR hn_posR]; nlinarith))⟩

/-- Smart `n = p` commuting shift permutation matrix `S_{Δ₀}` on `ZMod p`. -/
def smartShiftMatrix (p : ℕ) (Δ₀ : ZMod p) : Matrix (ZMod p) (ZMod p) ℝ :=
  Matrix.of fun k₁ k₂ => if k₂ = k₁ + Δ₀ then 1 else 0

/-- Exact Smart `n = p` LSB sign matrix on `ZMod p × ZMod p`: `(-1)^{((a * u + b * v) : ZMod p).val}`. -/
def smartLsbFullMatrix (p : ℕ) (a b : ZMod p) : Matrix (ZMod p) (ZMod p) ℝ :=
  Matrix.of fun u v => (boolSign (decide (((a * u + b * v).val) % 2 = 1)) : ℝ)

/-- **Paul's `n = p` Loophole Test (`Smart_Phi` Commuting Transfer & Spectral Collapse):**
On an anomalous `n = p` curve in the Smart additive coordinate `φ(k) = a k + off (mod p)` (`a ≠ 0`,
odd prime `p ≥ 5`), for ANY shift `c ≠ 0` (`Δ₀ = a⁻¹ c ≠ 0`):
1. **Exact Commutation for ALL `L ≥ 1`:** `(1/L) ∑_{j=0}^{L-1} T_G^{-j} S_{Δ₀} T_G^j = S_{Δ₀}`
   identically!
2. **Exact Operator Norm `= 1` & RMS `= 1`:** `HasOpNormLe S_{Δ₀} 1`, NO `B < 1` bounds `S_{Δ₀}`,
   and `√((1/p) ‖S_{Δ₀}‖_F²) = 1` (vs. `≤ √(8/n)` on prime-order curves)!
3. **Maximal Shift Collision Count `= p - 2`:** `p - 2` nonzero scalars collide at `Δ₀` (vs. `≤ 4`!)
4. **Exact Spectral Ratio `R_FKLMS ≤ π / 2`:** For EVERY `a ≠ 0, b ≠ 0` in `ZMod p`, ANY
   `HasOpNormLe (smartLsbFullMatrix p a b) B` satisfies **`(2 / π) * p ≤ B`** (equivalently
   `p / B ≤ π / 2`), alongside `signRank ≤ 2` and `MAJ_3 ∘ RealLTF` from `SingleKeyForsterTC0Floor`! -/
theorem smart_anomalous_transfer_commutes_and_collapses {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a c : ZMod p} (ha : a ≠ 0) (hc : c ≠ 0) :
    let Δ₀ : ZMod p := a⁻¹ * c
    let S := smartShiftMatrix p Δ₀
    (∀ (L : ℕ), 1 ≤ L → ∀ k₁ k₂ : ZMod p,
      (1 / (L : ℝ)) * ∑ j ∈ Finset.range L, S (k₁ + (j : ZMod p)) (k₂ + (j : ZMod p)) = S k₁ k₂) ∧
    HasOpNormLe S 1 ∧
    (∀ B : ℝ, HasOpNormLe S B → 1 ≤ B) ∧
    Real.sqrt ((1 / (p : ℝ)) * ∑ k₁ : ZMod p, ∑ k₂ : ZMod p, (S k₁ k₂) ^ 2) = 1 ∧
    ((Finset.univ.filter fun k : ZMod p => k ≠ 0 ∧ k + Δ₀ ≠ 0 ∧ a * (k + Δ₀) = a * k + c).card = p - 2) ∧
    (∀ (b : ZMod p), b ≠ 0 → ∀ B : ℝ, HasOpNormLe (smartLsbFullMatrix p a b) B →
      (2 / Real.pi) * (p : ℝ) ≤ B) ∧
    (∀ (mul off a_bits b_bits : ℕ),
      signRank (boolSignMatrix (splitModAffineLSB p mul off a_bits b_bits)) ≤ 2 ∧
      ∃ C : MajOfLTF 3 (Fin (2 ^ a_bits)) (Fin (2 ^ b_bits)),
        C.threshold = 2 ∧ ∀ u v, C.eval u v = splitModAffineLSB p mul off a_bits b_bits u v) := by
  classical
  extract_lets Δ₀ S
  have : NeZero p := ⟨by omega⟩
  have hp_posR : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hp_odd : Odd p := by
    have hp_pr : Nat.Prime p := Fact.out
    rcases hp_pr.eq_two_or_odd with h2 | ho
    · omega
    · exact Nat.odd_iff.mpr ho
  have hΔ₀_ne : Δ₀ ≠ 0 := mul_ne_zero (inv_ne_zero ha) hc
  -- 1. Exact commutation for all `L ≥ 1`.
  have hcomm : ∀ (L : ℕ), 1 ≤ L → ∀ k₁ k₂ : ZMod p,
      (1 / (L : ℝ)) * ∑ j ∈ Finset.range L, S (k₁ + (j : ZMod p)) (k₂ + (j : ZMod p)) = S k₁ k₂ := by
    intro L hL k₁ k₂
    have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
    have heach : ∀ j ∈ Finset.range L, S (k₁ + (j : ZMod p)) (k₂ + (j : ZMod p)) = S k₁ k₂ := fun j _ => by
      dsimp only [S, smartShiftMatrix, Matrix.of_apply]
      have hiff : k₂ + (j : ZMod p) = k₁ + (j : ZMod p) + Δ₀ ↔ k₂ = k₁ + Δ₀ := by
        constructor <;> intro h <;> linear_combination h
      simp [hiff]
    rw [Finset.sum_congr rfl heach, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hL_pos.ne']
  -- 2. `HasOpNormLe S 1`.
  have hop1 : HasOpNormLe S 1 := by
    refine ⟨zero_le_one, fun v => ?_⟩
    rw [one_pow, one_mul]
    have hrow : ∀ k₁ : ZMod p, (∑ k₂ : ZMod p, S k₁ k₂ * v k₂) = v (k₁ + Δ₀) := fun k₁ => by
      dsimp only [S, smartShiftMatrix, Matrix.of_apply]
      simp
    simp_rw [hrow]
    exact le_of_eq (Fintype.sum_equiv (Equiv.addRight Δ₀) _ _ fun _ => rfl)
  -- 3. `HasOpNormLe S B → 1 ≤ B` (evaluate on all-ones vector).
  have hge1 : ∀ B : ℝ, HasOpNormLe S B → 1 ≤ B := fun B hB => by
    have h1 := hB.2 (fun _ => (1 : ℝ))
    have hrow : ∀ k₁ : ZMod p, (∑ k₂ : ZMod p, S k₁ k₂ * (1 : ℝ)) = 1 := fun k₁ => by
      dsimp only [S, smartShiftMatrix, Matrix.of_apply]; simp
    simp_rw [hrow, one_pow, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one] at h1
    have hBsq : 1 ≤ B ^ 2 := by nlinarith
    exact le_of_sq_le_sq (by simpa using hBsq) hB.1
  -- 4. Exact RMS = 1.
  have hrms1 : Real.sqrt ((1 / (p : ℝ)) * ∑ k₁ : ZMod p, ∑ k₂ : ZMod p, (S k₁ k₂) ^ 2) = 1 := by
    have hinner : ∀ k₁ : ZMod p, (∑ k₂ : ZMod p, (S k₁ k₂) ^ 2) = 1 := fun k₁ => by
      dsimp only [S, smartShiftMatrix, Matrix.of_apply]
      have h1 : ∀ k₂ : ZMod p, (if k₂ = k₁ + Δ₀ then (1 : ℝ) else 0) ^ 2 =
          if k₂ = k₁ + Δ₀ then 1 else 0 := fun k₂ => by split_ifs <;> norm_num
      simp [h1]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    rw [one_div_mul_cancel hp_posR.ne', Real.sqrt_one]
  -- 5. Exact collision count `= p - 2`!
  have hcoll : (Finset.univ.filter fun k : ZMod p =>
      k ≠ 0 ∧ k + Δ₀ ≠ 0 ∧ a * (k + Δ₀) = a * k + c).card = p - 2 := by
    have hfilt : (Finset.univ.filter fun k : ZMod p =>
        k ≠ 0 ∧ k + Δ₀ ≠ 0 ∧ a * (k + Δ₀) = a * k + c) =
        (Finset.univ.erase (0 : ZMod p)).erase (-Δ₀) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      have heq : a * (k + Δ₀) = a * k + c := by
        dsimp only [Δ₀]; rw [mul_add, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
      have hne_iff : k + Δ₀ ≠ 0 ↔ k ≠ -Δ₀ := by
        constructor
        · intro h h1; exact h (by rw [h1, neg_add_cancel])
        · intro h h1; exact h (eq_neg_of_add_eq_zero_left h1)
      simp [heq, hne_iff, and_comm]
    rw [hfilt, Finset.card_erase_of_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card]
    · omega
    · exact Finset.mem_erase.mpr ⟨neg_ne_zero.mpr hΔ₀_ne, Finset.mem_univ _⟩
  -- 6. Exact spectral floor `(2 / π) * p ≤ B` (`R_FKLMS ≤ π / 2`) via `cos(π (k + 1/2) / p)`!
  have hspec : ∀ (b : ZMod p), b ≠ 0 → ∀ B : ℝ, HasOpNormLe (smartLsbFullMatrix p a b) B →
      (2 / Real.pi) * (p : ℝ) ≤ B := by
    intro b hb B hB
    -- Define the signed cosine test vector `v y := (-1)^{(b * y).val} * cos(π * ((b * y).val + 1/2) / p)`!
    let sgn : ZMod p → ℝ := fun z => if z.val % 2 = 1 then -1 else 1
    let v : ZMod p → ℝ := fun y =>
      sgn (b * y) * Real.cos (Real.pi * (((b * y).val : ℝ) + 1 / 2) / (p : ℝ))
    have hOp := hB.2 v
    -- For every `x, y : ZMod p`, `smartLsbFullMatrix p a b x y = sgn(a*x) * sgn(b*y) * (if (a*x).val + (b*y).val < p then 1 else -1)`!
    have hentry : ∀ x y : ZMod p,
        smartLsbFullMatrix p a b x y =
          sgn (a * x) * sgn (b * y) * (if (a * x).val + (b * y).val < p then 1 else -1) := fun x y => by
      dsimp only [smartLsbFullMatrix, Matrix.of_apply, sgn, boolSign]
      have hadd : (a * x + b * y).val = ((a * x).val + (b * y).val) % p := ZMod.val_add (a * x) (b * y)
      have hlt1 : (a * x).val < p := ZMod.val_lt _
      have hlt2 : (b * y).val < p := ZMod.val_lt _
      have hp_mod : p % 2 = 1 := Nat.odd_iff.mp hp_odd
      rw [hadd]
      by_cases hlt : (a * x).val + (b * y).val < p
      · rw [ite_eq_left hlt, Nat.mod_eq_of_lt hlt]
        rcases Nat.mod_two_eq_zero_or_one (a * x).val with h1 | h1 <;>
          rcases Nat.mod_two_eq_zero_or_one (b * y).val with h2 | h2
        · have : ((a * x).val + (b * y).val) % 2 = 0 := by omega
          simp [h1, h2, this]
        · have : ((a * x).val + (b * y).val) % 2 = 1 := by omega
          simp [h1, h2, this]
        · have : ((a * x).val + (b * y).val) % 2 = 1 := by omega
          simp [h1, h2, this]
        · have : ((a * x).val + (b * y).val) % 2 = 0 := by omega
          simp [h1, h2, this]
      · rw [ite_eq_right hlt]
        have hmod_sub : ((a * x).val + (b * y).val) % p = (a * x).val + (b * y).val - p := by
          have hlt_sub : (a * x).val + (b * y).val - p < p := by omega
          have h1 : (a * x).val + (b * y).val = ((a * x).val + (b * y).val - p) + p := by omega
          conv_lhs => rw [h1]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt_sub]
        rw [hmod_sub]
        rcases Nat.mod_two_eq_zero_or_one (a * x).val with h1 | h1 <;>
          rcases Nat.mod_two_eq_zero_or_one (b * y).val with h2 | h2
        · have : ((a * x).val + (b * y).val - p) % 2 = 1 := by omega
          simp [h1, h2, this]
        · have : ((a * x).val + (b * y).val - p) % 2 = 0 := by omega
          simp [h1, h2, this]
        · have : ((a * x).val + (b * y).val - p) % 2 = 0 := by omega
          simp [h1, h2, this]
        · have : ((a * x).val + (b * y).val - p) % 2 = 1 := by omega
          simp [h1, h2, this]
    -- Telescoping sum identity: `2 * sin(π/(2p)) * ∑_{j=0}^{m-1} cos(π(j + 1/2)/p) = sin(π m / p)`!
    have htele_cos : ∀ m : ℕ,
        2 * Real.sin (Real.pi / (2 * (p : ℝ))) *
          ∑ j ∈ Finset.range m, Real.cos (Real.pi * ((j : ℝ) + 1 / 2) / (p : ℝ)) =
        Real.sin (Real.pi * (m : ℝ) / (p : ℝ)) := fun m => by
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        have htrig : 2 * Real.sin (Real.pi / (2 * (p : ℝ))) *
            Real.cos (Real.pi * ((k : ℝ) + 1 / 2) / (p : ℝ)) =
            Real.sin (Real.pi * (((k + 1 : ℕ) : ℝ)) / (p : ℝ)) -
            Real.sin (Real.pi * (k : ℝ) / (p : ℝ)) := by
          have h1 : Real.pi * (((k + 1 : ℕ) : ℝ)) / (p : ℝ) =
              Real.pi * ((k : ℝ) + 1 / 2) / (p : ℝ) + Real.pi / (2 * (p : ℝ)) := by
            push_cast; field_simp [hp_posR.ne']; ring
          have h2 : Real.pi * (k : ℝ) / (p : ℝ) =
              Real.pi * ((k : ℝ) + 1 / 2) / (p : ℝ) - Real.pi / (2 * (p : ℝ)) := by
            field_simp [hp_posR.ne']; ring
          rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
        linarith
    have hsin_half_pos : 0 < Real.sin (Real.pi / (2 * (p : ℝ))) := by
      apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
      rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos, (show (5 : ℝ) ≤ p by exact_mod_cast hp5)]
    have hsum_zero : ∑ j ∈ Finset.range p, Real.cos (Real.pi * ((j : ℝ) + 1 / 2) / (p : ℝ)) = 0 := by
      have h := htele_cos p
      rw [mul_div_cancel_right₀ _ hp_posR.ne', Real.sin_pi] at h
      exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero two_ne_zero hsin_half_pos.ne')
    -- Evaluate `∑ y, smartLsbFullMatrix p a b x y * v y`!
    have hmv : ∀ x : ZMod p,
        (∑ y : ZMod p, smartLsbFullMatrix p a b x y * v y) ^ 2 =
        (Real.sin (Real.pi * ((a * x).val : ℝ) / (p : ℝ)) / Real.sin (Real.pi / (2 * (p : ℝ)))) ^ 2 := fun x => by
      have hsgn2 : ∀ z : ZMod p, sgn z * sgn z = 1 := fun z => by dsimp only [sgn]; split_ifs <;> norm_num
      have h1 : (∑ y : ZMod p, smartLsbFullMatrix p a b x y * v y) =
          sgn (a * x) * ∑ j ∈ Finset.range p,
            (if (a * x).val + j < p then (1 : ℝ) else -1) * Real.cos (Real.pi * ((j : ℝ) + 1 / 2) / (p : ℝ)) := by
        have hre : (∑ y : ZMod p, smartLsbFullMatrix p a b x y * v y) =
            ∑ w : ZMod p, sgn (a * x) * (if (a * x).val + w.val < p then (1 : ℝ) else -1) *
              Real.cos (Real.pi * ((w.val : ℝ) + 1 / 2) / (p : ℝ)) := by
          refine Fintype.sum_equiv (Equiv.mulLeft₀ b hb) _ _ fun y => ?_
          change smartLsbFullMatrix p a b x y * v y =
            sgn (a * x) * (if (a * x).val + (b * y).val < p then (1 : ℝ) else -1) *
              Real.cos (Real.pi * (((b * y).val : ℝ) + 1 / 2) / (p : ℝ))
          dsimp only [v]
          rw [hentry x y]
          calc sgn (a * x) * sgn (b * y) * (if (a * x).val + (b * y).val < p then 1 else -1) *
                (sgn (b * y) * Real.cos (Real.pi * (((b * y).val : ℝ) + 1 / 2) / (p : ℝ)))
              = sgn (a * x) * (sgn (b * y) * sgn (b * y)) *
                  (if (a * x).val + (b * y).val < p then 1 else -1) *
                  Real.cos (Real.pi * (((b * y).val : ℝ) + 1 / 2) / (p : ℝ)) := by ring
            _ = _ := by rw [hsgn2 (b * y), mul_one]
        rw [hre]; simp_rw [mul_assoc]; rw [← Finset.mul_sum]
        congr 1
        refine Finset.sum_bij (fun w _ => w.val) ?_ ?_ ?_ ?_
        · intro w _; exact Finset.mem_range.mpr (ZMod.val_lt w)
        · intro w₁ _ w₂ _ h; exact ZMod.val_injective p h
        · intro j hj; exact ⟨(j : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)⟩
        · intro w _; ring
      rw [h1, mul_pow, show sgn (a * x) ^ 2 = 1 by rw [sq, hsgn2], one_mul]
      set r : ℕ := (a * x).val
      have hr_lt : r < p := ZMod.val_lt _
      have hsplit : (∑ j ∈ Finset.range p,
          (if r + j < p then (1 : ℝ) else -1) * Real.cos (Real.pi * ((j : ℝ) + 1 / 2) / (p : ℝ))) =
          2 * ∑ j ∈ Finset.range (p - r), Real.cos (Real.pi * ((j : ℝ) + 1 / 2) / (p : ℝ)) := by
        have hstep : ∀ j ∈ Finset.range p,
            (if r + j < p then (1 : ℝ) else -1) * Real.cos (Real.pi * ((j : ℝ) + 1 / 2) / (p : ℝ)) =
            2 * (if j < p - r then Real.cos (Real.pi * ((j : ℝ) + 1 / 2) / (p : ℝ)) else 0) -
            Real.cos (Real.pi * ((j : ℝ) + 1 / 2) / (p : ℝ)) := fun j _ => by
          by_cases h : r + j < p
          · have h' : j < p - r := by omega
            simp [h, h']; ring
          · have h' : ¬ j < p - r := by omega
            simp [h, h']
        rw [Finset.sum_congr rfl hstep, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_zero, sub_zero]
        congr 1
        rw [← Finset.sum_filter]
        have hf : (Finset.range p).filter (fun j => j < p - r) = Finset.range (p - r) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hf]
      rw [hsplit]
      have htele := htele_cos (p - r)
      have hsin_eq : Real.sin (Real.pi * ((p - r : ℕ) : ℝ) / (p : ℝ)) =
          Real.sin (Real.pi * (r : ℝ) / (p : ℝ)) := by
        have hang : Real.pi * ((p - r : ℕ) : ℝ) / (p : ℝ) = Real.pi - Real.pi * (r : ℝ) / (p : ℝ) := by
          rw [Nat.cast_sub (le_of_lt hr_lt)]; field_simp [hp_posR.ne']
        rw [hang, Real.sin_pi_sub]
      rw [hsin_eq] at htele
      have hdiv_eq : 2 * ∑ j ∈ Finset.range (p - r), Real.cos (Real.pi * ((j : ℝ) + 1 / 2) / (p : ℝ)) =
          Real.sin (Real.pi * (r : ℝ) / (p : ℝ)) / Real.sin (Real.pi / (2 * (p : ℝ))) := by
        rw [eq_div_iff hsin_half_pos.ne']; linarith
      rw [hdiv_eq]
    -- Compute BOTH `‖v‖₂² = p / 2` AND `∑_{r=0}^{p-1} sin²(π r / p) = p / 2`!
    -- Even simpler: prove `∑_{r=0}^{p-1} sin²(π r / p) = ∑_{j=0}^{p-1} cos²(π (j + 1/2) / p)` directly!
    have hnorm_v : (∑ y : ZMod p, v y ^ 2) =
        ∑ j ∈ Finset.range p, Real.cos (Real.pi * ((j : ℝ) + 1 / 2) / (p : ℝ)) ^ 2 := by
      have hsgn2 : ∀ z : ZMod p, sgn z ^ 2 = 1 := fun z => by dsimp only [sgn]; split_ifs <;> norm_num
      have h1 : (∑ y : ZMod p, v y ^ 2) =
          ∑ w : ZMod p, Real.cos (Real.pi * ((w.val : ℝ) + 1 / 2) / (p : ℝ)) ^ 2 := by
        refine Fintype.sum_equiv (Equiv.mulLeft₀ b hb) _ _ fun y => ?_
        change v y ^ 2 = Real.cos (Real.pi * (((b * y).val : ℝ) + 1 / 2) / (p : ℝ)) ^ 2
        dsimp only [v]
        rw [mul_pow, hsgn2, one_mul]
      rw [h1]
      refine Finset.sum_bij (fun w _ => w.val) (fun w _ => Finset.mem_range.mpr (ZMod.val_lt w))
        (fun _ _ _ _ h => ZMod.val_injective p h)
        (fun j hj => ⟨(j : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)⟩)
        (fun _ _ => rfl)
    have hnorm_mv : (∑ x : ZMod p, (∑ y : ZMod p, smartLsbFullMatrix p a b x y * v y) ^ 2) =
        (∑ r ∈ Finset.range p, Real.sin (Real.pi * (r : ℝ) / (p : ℝ)) ^ 2) /
          Real.sin (Real.pi / (2 * (p : ℝ))) ^ 2 := by
      simp_rw [hmv, div_pow, ← Finset.sum_div]
      congr 1
      have h1 : (∑ x : ZMod p, Real.sin (Real.pi * ((a * x).val : ℝ) / (p : ℝ)) ^ 2) =
          ∑ w : ZMod p, Real.sin (Real.pi * ((w.val : ℝ)) / (p : ℝ)) ^ 2 :=
        Fintype.sum_equiv (Equiv.mulLeft₀ a ha) _ _ fun _ => rfl
      rw [h1]
      refine Finset.sum_bij (fun w _ => w.val) (fun w _ => Finset.mem_range.mpr (ZMod.val_lt w))
        (fun _ _ _ _ h => ZMod.val_injective p h)
        (fun j hj => ⟨(j : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)⟩)
        (fun _ _ => rfl)
    -- Show BOTH `∑ cos² = p / 2` and `∑ sin² = p / 2` via `cos(2θ)` telescoping!
    have hsum_cos2 : ∑ j ∈ Finset.range p, Real.cos (Real.pi * ((j : ℝ) + 1 / 2) / (p : ℝ)) ^ 2 = (p : ℝ) / 2 := by
      have hstep : ∀ j : ℕ, Real.cos (Real.pi * ((j : ℝ) + 1 / 2) / (p : ℝ)) ^ 2 =
          (1 + Real.cos (2 * Real.pi * ((j : ℝ) + 1 / 2) / (p : ℝ))) / 2 := fun j => by
        rw [show 2 * Real.pi * ((j : ℝ) + 1 / 2) / (p : ℝ) =
          2 * (Real.pi * ((j : ℝ) + 1 / 2) / (p : ℝ)) by ring, Real.cos_two_mul]; ring
      simp_rw [hstep, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one]
      have hcos_sum0 : ∑ j ∈ Finset.range p, Real.cos (2 * Real.pi * ((j : ℝ) + 1 / 2) / (p : ℝ)) = 0 := by
        have hsin_p_pos : 0 < Real.sin (Real.pi / (p : ℝ)) := by
          apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
          rw [div_lt_iff₀ hp_posR]; nlinarith [Real.pi_pos, show (5 : ℝ) ≤ p by exact_mod_cast hp5]
        have ht : ∀ m : ℕ, 2 * Real.sin (Real.pi / (p : ℝ)) *
            ∑ j ∈ Finset.range m, Real.cos (2 * Real.pi * ((j : ℝ) + 1 / 2) / (p : ℝ)) =
            Real.sin (2 * Real.pi * (m : ℝ) / (p : ℝ)) := fun m => by
          induction m with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ, mul_add, ih]
            have h1 : 2 * Real.pi * (((k + 1 : ℕ) : ℝ)) / (p : ℝ) =
                2 * Real.pi * ((k : ℝ) + 1 / 2) / (p : ℝ) + Real.pi / (p : ℝ) := by
              push_cast; field_simp [hp_posR.ne']; ring
            have h2 : 2 * Real.pi * (k : ℝ) / (p : ℝ) =
                2 * Real.pi * ((k : ℝ) + 1 / 2) / (p : ℝ) - Real.pi / (p : ℝ) := by
              field_simp [hp_posR.ne']; ring
            have htr : 2 * Real.sin (Real.pi / (p : ℝ)) * Real.cos (2 * Real.pi * ((k : ℝ) + 1 / 2) / (p : ℝ)) =
                Real.sin (2 * Real.pi * (((k + 1 : ℕ) : ℝ)) / (p : ℝ)) -
                Real.sin (2 * Real.pi * (k : ℝ) / (p : ℝ)) := by
              rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
            linarith
        have h := ht p
        rw [mul_div_cancel_right₀ _ hp_posR.ne', Real.sin_two_pi] at h
        exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero two_ne_zero hsin_p_pos.ne')
      rw [hcos_sum0, add_zero]
    have hsum_sin2 : ∑ r ∈ Finset.range p, Real.sin (Real.pi * (r : ℝ) / (p : ℝ)) ^ 2 = (p : ℝ) / 2 := by
      have hstep : ∀ r : ℕ, Real.sin (Real.pi * (r : ℝ) / (p : ℝ)) ^ 2 =
          (1 - Real.cos (2 * Real.pi * (r : ℝ) / (p : ℝ))) / 2 := fun r => by
        rw [show 2 * Real.pi * (r : ℝ) / (p : ℝ) = 2 * (Real.pi * (r : ℝ) / (p : ℝ)) by ring,
          Real.cos_two_mul]
        have hsc := Real.sin_sq_add_cos_sq (Real.pi * (r : ℝ) / (p : ℝ))
        linarith only [hsc]
      simp_rw [hstep, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one]
      have hcos_sum0 : ∑ r ∈ Finset.range p, Real.cos (2 * Real.pi * (r : ℝ) / (p : ℝ)) = 0 := by
        have hC : (∑ r ∈ Finset.range p, (ZMod.stdAddChar ((r : ZMod p)) : ℂ)) = 0 := by
          have h1 : (∑ r ∈ Finset.range p, (ZMod.stdAddChar ((r : ZMod p)) : ℂ)) =
              ∑ z : ZMod p, (ZMod.stdAddChar (1 * z) : ℂ) := by
            symm
            refine Finset.sum_bij (fun z _ => z.val) (fun z _ => Finset.mem_range.mpr (ZMod.val_lt z))
              (fun _ _ _ _ h => ZMod.val_injective p h)
              (fun r hr => ⟨(r : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hr)⟩)
              (fun z _ => by rw [one_mul, ZMod.natCast_zmod_val])
          rw [h1, sum_stdAddChar_mul (1 : ZMod p)]
          have h1ne : (1 : ZMod p) ≠ 0 := one_ne_zero
          simp [h1ne]
        have hre := congrArg Complex.re hC
        rw [Complex.zero_re, Complex.re_sum] at hre
        rw [← hre]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hr_lt : r < p := Finset.mem_range.mp hr
        have hcast_r : ((r : ℕ) : ZMod p) = ((r : ℤ) : ZMod p) := (Int.cast_natCast r).symm
        rw [hcast_r, ZMod.stdAddChar_coe]
        have heq : (2 * ↑Real.pi * Complex.I * ((r : ℤ) : ℂ) / (p : ℂ)) =
            ((2 * Real.pi * (r : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [heq, Complex.exp_ofReal_mul_I_re]
      rw [hcos_sum0, sub_zero]
    rw [hnorm_v, hnorm_mv, hsum_cos2, hsum_sin2] at hOp
    have hinv_le : 1 / Real.sin (Real.pi / (2 * (p : ℝ))) ^ 2 ≤ B ^ 2 := by
      have hp2_pos : 0 < (p : ℝ) / 2 := by positivity
      have h1 : ((p : ℝ) / 2) * (1 / Real.sin (Real.pi / (2 * (p : ℝ))) ^ 2) ≤ ((p : ℝ) / 2) * B ^ 2 := by
        have hl : ((p : ℝ) / 2) * (1 / Real.sin (Real.pi / (2 * (p : ℝ))) ^ 2) =
            ((p : ℝ) / 2) / Real.sin (Real.pi / (2 * (p : ℝ))) ^ 2 := by ring
        have hr : ((p : ℝ) / 2) * B ^ 2 = B ^ 2 * ((p : ℝ) / 2) := by ring
        linarith only [hOp, hl, hr]
      exact le_of_mul_le_mul_left h1 hp2_pos
    have hsin_le : Real.sin (Real.pi / (2 * (p : ℝ))) ≤ Real.pi / (2 * (p : ℝ)) :=
      Real.sin_le (by positivity)
    have h2ppi : (2 / Real.pi) * (p : ℝ) ≤ 1 / Real.sin (Real.pi / (2 * (p : ℝ))) := by
      rw [show (2 / Real.pi) * (p : ℝ) = 1 / (Real.pi / (2 * (p : ℝ))) by field_simp [Real.pi_ne_zero]]
      exact one_div_le_one_div_of_le hsin_half_pos hsin_le
    have hsq_le : ((2 / Real.pi) * (p : ℝ)) ^ 2 ≤ B ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) h2ppi 2
      rw [div_pow, one_pow] at h1
      exact h1.trans hinv_le
    exact le_of_sq_le_sq hsq_le hB.1
  -- 7. `signRank ≤ 2` and `MAJ_3 ∘ RealLTF` directly from `SingleKeyForsterTC0Floor`.
  have hcol_sr : ∀ (mul off a_bits b_bits : ℕ),
      signRank (boolSignMatrix (splitModAffineLSB p mul off a_bits b_bits)) ≤ 2 ∧
      ∃ C : MajOfLTF 3 (Fin (2 ^ a_bits)) (Fin (2 ^ b_bits)),
        C.threshold = 2 ∧ ∀ u v, C.eval u v = splitModAffineLSB p mul off a_bits b_bits u v :=
    fun mul off a_bits b_bits =>
      ⟨modAffineLSB_split_signRank_le_2 hp_odd mul off a_bits b_bits,
       modAffineLSB_split_majOfLTF_3 hp_odd mul off a_bits b_bits⟩
  exact ⟨hcomm, hop1, hge1, hrms1, hcoll, hspec, hcol_sr⟩

end Section7TransferOperatorLoopholeTest

end RhoFloor.BezoutSchatten4LsbFloor
