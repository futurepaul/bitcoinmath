module

public import BlockSquaring.Defs
public import BlockSquaring.WeilCharSumEngine
import Mathlib.Tactic

/-!
# Section 2: Universal Shifted-Cubic Non-Squareness & `NIST P-521` / `secp256k1` Global Shift-Smoothness

1. Universal shift and discriminant Bézout polynomial identities over any commutative ring
   (`weierstrass_shift_bezout_universal`, `weierstrass_disc_bezout_universal`) and universal
   2-shift non-squareness for every prime `p ≥ 5` and all `(a, b)` (`weierstrass_cubic_shift_not_isSquare`).
2. Kernel-verified `16 × 32 + 8 + 1 = 521`-squaring Frobenius certificates proving nonvanishing
   of the `NIST P-521` shift-resultant `(c³ - 9 c)² - 27(4 - b₅₂₁²)` (via irreducibility of its
   two cubic factors `c³ - 9 c ± s₀`) and nonvanishing of `x³ - 3 x + b₅₂₁`
   (`p521_shift_resultant_no_roots`, `p521_cubic_ne_zero`, `p521_2shift_globally_smooth`,
   `p521_globallyShiftSmooth`).
3. Self-contained cubic non-residuosity witnesses for `-1323` and `-7` mod `secp256k1_p`
   (`secp256k1_shift_resultant_no_roots`, `secp256k1_cubic_ne_zero`,
   `secp256k1_2shift_globally_smooth`, `secp256k1_globallyShiftSmooth`).
4. Arbitrary-cardinality shifted-cubic product non-squareness via `AdjoinRoot` + formal
   derivative (`shifted_cubic_finset_prod_not_isSquare`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024

namespace BlockSquaring.Proofs

open scoped BigOperators Polynomial
open Finset Polynomial BlockSquaring BlockSquaring.WeilCharSumEngine

/-- **Universal Short-Weierstrass Shift Bézout Identity (All Commutative Rings):**
For every commutative ring `R` and `x, c, a, b : R`:
`c * ((c³ + 3 a c)² + 4 a³ + 27 b²)` lies in the ideal `(x³ + a x + b, (x + c)³ + a (x + c) + b)`. -/
theorem weierstrass_shift_bezout_universal {R : Type*} [CommRing R] (x c a b : R) :
    c * ((c ^ 3 + 3 * a * c) ^ 2 + 4 * a ^ 3 + 27 * b ^ 2) =
      (4 * (c ^ 2 + a) ^ 2 +
        (x - c) * (3 * (2 * (c ^ 2 + a) * x + c ^ 3 + a * c - 3 * b))) *
        (((x + c) ^ 3 + a * (x + c) + b) - (x ^ 3 + a * x + b)) -
      3 * c * (3 * (2 * (c ^ 2 + a) * x + c ^ 3 + a * c - 3 * b)) * (x ^ 3 + a * x + b) := by
  ring

/-- **Universal Short-Weierstrass Discriminant Bézout Identity (All Commutative Rings):**
`4 a³ + 27 b²` lies in the ideal `(x³ + a x + b, 3 x² + a)`. -/
theorem weierstrass_disc_bezout_universal {R : Type*} [CommRing R] (x a b : R) :
    4 * a ^ 3 + 27 * b ^ 2 =
      (4 * a ^ 2 + x * (6 * a * x - 9 * b)) * (3 * x ^ 2 + a) -
      3 * (6 * a * x - 9 * b) * (x ^ 3 + a * x + b) := by
  ring

lemma shiftedWeierstrassPoly_expand {p : ℕ} (a b s : ZMod p) :
    shiftedWeierstrassPoly a b s =
      Polynomial.X ^ 3 + Polynomial.C (3 * s) * Polynomial.X ^ 2 +
        Polynomial.C (3 * s ^ 2 + a) * Polynomial.X + Polynomial.C (s ^ 3 + a * s + b) := by
  unfold shiftedWeierstrassPoly
  simp only [map_add, map_mul, map_pow, map_ofNat]
  ring

lemma shiftedWeierstrassPoly_monic_deg {p : ℕ} [Fact p.Prime] (a b s : ZMod p) :
    (shiftedWeierstrassPoly a b s).Monic ∧ (shiftedWeierstrassPoly a b s).natDegree = 3 := by
  have hlow : (Polynomial.C (3 * s) * Polynomial.X ^ 2 +
      Polynomial.C (3 * s ^ 2 + a) * Polynomial.X +
      Polynomial.C (s ^ 3 + a * s + b) : (ZMod p)[X]).natDegree <
      (Polynomial.X ^ 3 : (ZMod p)[X]).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    have h1 : (Polynomial.C (3 * s) * Polynomial.X ^ 2 : (ZMod p)[X]).natDegree ≤ 2 :=
      Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow])
    have h2 : (Polynomial.C (3 * s ^ 2 + a) * Polynomial.X : (ZMod p)[X]).natDegree ≤ 1 :=
      Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X])
    have h3 : (Polynomial.C (s ^ 3 + a * s + b) : (ZMod p)[X]).natDegree ≤ 0 := by
      rw [Polynomial.natDegree_C]
    have h12 : (Polynomial.C (3 * s) * Polynomial.X ^ 2 +
        Polynomial.C (3 * s ^ 2 + a) * Polynomial.X : (ZMod p)[X]).natDegree ≤ 2 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le h1 (by omega))
    exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (by omega)
  have heq : shiftedWeierstrassPoly a b s =
      Polynomial.X ^ 3 + (Polynomial.C (3 * s) * Polynomial.X ^ 2 +
        Polynomial.C (3 * s ^ 2 + a) * Polynomial.X + Polynomial.C (s ^ 3 + a * s + b)) := by
    rw [shiftedWeierstrassPoly_expand]; ring
  constructor
  · rw [heq, Polynomial.Monic,
      Polynomial.leadingCoeff_add_of_degree_lt' (Polynomial.degree_lt_degree hlow),
      (Polynomial.monic_X_pow 3).leadingCoeff]
  · rw [heq, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlow, Polynomial.natDegree_X_pow]

/-- **[A3.1a] Universal Shifted-Cubic Pair Non-Squareness (`p ≥ 5`, ALL `a, b`, ALL `c ≠ 0`):**
For EVERY prime `p ≥ 5`, ALL `a, b : ZMod p`, and EVERY `c ≠ 0 : ZMod p`, the product
`(X³ + a X + b) * ((X + c)³ + a (X + c) + b)` is monic of degree `6` and NEVER a square! -/
theorem weierstrass_cubic_shift_not_isSquare {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (a b : ZMod p) {c : ZMod p} (hc : c ≠ 0) :
    let f₁ := shiftedWeierstrassPoly a b 0
    let f₂ := shiftedWeierstrassPoly a b c
    (f₁ * f₂).Monic ∧ (f₁ * f₂).natDegree = 6 ∧ ¬ IsSquare (f₁ * f₂) := by
  intro f₁ f₂
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hd; omega
  have h3_ne : (3 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hd; omega
  obtain ⟨hf₁_mon, hf₁_deg⟩ := shiftedWeierstrassPoly_monic_deg a b 0
  obtain ⟨hf₂_mon, hf₂_deg⟩ := shiftedWeierstrassPoly_monic_deg a b c
  have hprod_mon : (f₁ * f₂).Monic := hf₁_mon.mul hf₂_mon
  have hprod_deg : (f₁ * f₂).natDegree = 6 := by
    rw [hf₁_mon.natDegree_mul hf₂_mon, hf₁_deg, hf₂_deg]
  refine ⟨hprod_mon, hprod_deg, ?_⟩
  rintro ⟨g, hg⟩
  have hg_ne : g ≠ 0 := fun h0 => by rw [h0, mul_zero] at hg; exact hprod_mon.ne_zero hg
  have hg_deg : g.natDegree = 3 := by
    have hd := congrArg Polynomial.natDegree hg
    rw [hprod_deg, Polynomial.natDegree_mul hg_ne hg_ne] at hd
    omega
  have hlc_sq : g.leadingCoeff * g.leadingCoeff = 1 := by
    have hlc := congrArg Polynomial.leadingCoeff hg
    rw [hprod_mon.leadingCoeff, Polynomial.leadingCoeff_mul] at hlc
    exact hlc.symm
  have hg_lc : g.leadingCoeff = 1 ∨ g.leadingCoeff = -1 := by
    have hfac : (g.leadingCoeff - 1) * (g.leadingCoeff + 1) = 0 := by linear_combination hlc_sq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; linear_combination h1
    · right; linear_combination h2
  -- Replace `g` by a monic square root `h` (`h * h = f₁ * f₂`, `h.natDegree = 3`, `h.Monic`).
  obtain ⟨h, hh_mon, hh_deg, hh_sq⟩ :
      ∃ h : (ZMod p)[X], h.Monic ∧ h.natDegree = 3 ∧ f₁ * f₂ = h * h := by
    rcases hg_lc with h1 | hm1
    · exact ⟨g, h1, hg_deg, hg⟩
    · refine ⟨-g, ?_, ?_, ?_⟩
      · rw [Polynomial.Monic, Polynomial.leadingCoeff_neg, hm1, neg_neg]
      · rw [Polynomial.natDegree_neg, hg_deg]
      · rw [neg_mul_neg, hg]
  set g₀ := h.coeff 0
  set g₁ := h.coeff 1
  set g₂ := h.coeff 2
  have hh_eq : h = Polynomial.X ^ 3 + Polynomial.C g₂ * Polynomial.X ^ 2 +
      Polynomial.C g₁ * Polynomial.X + Polynomial.C g₀ := by
    ext n
    rcases lt_or_ge n 4 with hlt | hge
    · interval_cases n
      · simp [g₀, Polynomial.coeff_X_pow]
      · simp [g₁, Polynomial.coeff_X_pow]
      · simp [g₂, Polynomial.coeff_X_pow]
      · have hc3 : h.coeff 3 = 1 := by
          rw [← hh_deg]; exact hh_mon.leadingCoeff
        simp [hc3, Polynomial.coeff_X_pow]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : h.natDegree < n)]
      have hdeg_rhs : (Polynomial.X ^ 3 + Polynomial.C g₂ * Polynomial.X ^ 2 +
          Polynomial.C g₁ * Polynomial.X + Polynomial.C g₀ : (ZMod p)[X]).natDegree ≤ 3 := by
        have h3 : (Polynomial.X ^ 3 : (ZMod p)[X]).natDegree ≤ 3 := by rw [Polynomial.natDegree_X_pow]
        have h2 : (Polynomial.C g₂ * Polynomial.X ^ 2 : (ZMod p)[X]).natDegree ≤ 2 :=
          Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow])
        have h1 : (Polynomial.C g₁ * Polynomial.X : (ZMod p)[X]).natDegree ≤ 1 :=
          Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X])
        have h0 : (Polynomial.C g₀ : (ZMod p)[X]).natDegree ≤ 0 := by rw [Polynomial.natDegree_C]
        exact (Polynomial.natDegree_add_le _ _).trans (max_le
          ((Polynomial.natDegree_add_le _ _).trans (max_le
            ((Polynomial.natDegree_add_le _ _).trans (max_le h3 (by omega))) (by omega))) (by omega))
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  have hpoly_eq :
      (Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b) *
      (Polynomial.X ^ 3 + Polynomial.C (3 * c) * Polynomial.X ^ 2 +
        Polynomial.C (3 * c ^ 2 + a) * Polynomial.X + Polynomial.C (c ^ 3 + a * c + b)) =
      (Polynomial.X ^ 3 + Polynomial.C g₂ * Polynomial.X ^ 2 +
        Polynomial.C g₁ * Polynomial.X + Polynomial.C g₀) ^ 2 := by
    have hf1 : f₁ = Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b := by
      dsimp only [f₁]; rw [shiftedWeierstrassPoly_expand]; simp
    have hf2 : f₂ = Polynomial.X ^ 3 + Polynomial.C (3 * c) * Polynomial.X ^ 2 +
        Polynomial.C (3 * c ^ 2 + a) * Polynomial.X + Polynomial.C (c ^ 3 + a * c + b) :=
      shiftedWeierstrassPoly_expand a b c
    rw [← hf1, ← hf2, ← hh_eq, sq, hh_sq]
  have hcoeff : ∀ k : ℕ,
      ((Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b) *
        (Polynomial.X ^ 3 + Polynomial.C (3 * c) * Polynomial.X ^ 2 +
          Polynomial.C (3 * c ^ 2 + a) * Polynomial.X + Polynomial.C (c ^ 3 + a * c + b))).coeff k =
      ((Polynomial.X ^ 3 + Polynomial.C g₂ * Polynomial.X ^ 2 +
        Polynomial.C g₁ * Polynomial.X + Polynomial.C g₀) ^ 2).coeff k :=
    fun k => congrArg (fun P => P.coeff k) hpoly_eq
  -- Expand both sides in standard basis and read off coefficients 0..5!
  have hexp_lhs :
      (Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b) *
      (Polynomial.X ^ 3 + Polynomial.C (3 * c) * Polynomial.X ^ 2 +
        Polynomial.C (3 * c ^ 2 + a) * Polynomial.X + Polynomial.C (c ^ 3 + a * c + b)) =
      Polynomial.X ^ 6 +
      Polynomial.C (3 * c) * Polynomial.X ^ 5 +
      Polynomial.C (3 * c ^ 2 + 2 * a) * Polynomial.X ^ 4 +
      Polynomial.C (c ^ 3 + 4 * a * c + 2 * b) * Polynomial.X ^ 3 +
      Polynomial.C (3 * a * c ^ 2 + a ^ 2 + 3 * b * c) * Polynomial.X ^ 2 +
      Polynomial.C (a * c ^ 3 + a ^ 2 * c + 3 * b * c ^ 2 + 2 * a * b) * Polynomial.X +
      Polynomial.C (b * c ^ 3 + a * b * c + b ^ 2) := by
    simp only [map_add, map_mul, map_pow, map_ofNat]; ring
  have hexp_rhs :
      (Polynomial.X ^ 3 + Polynomial.C g₂ * Polynomial.X ^ 2 +
        Polynomial.C g₁ * Polynomial.X + Polynomial.C g₀) ^ 2 =
      Polynomial.X ^ 6 +
      Polynomial.C (2 * g₂) * Polynomial.X ^ 5 +
      Polynomial.C (2 * g₁ + g₂ ^ 2) * Polynomial.X ^ 4 +
      Polynomial.C (2 * g₀ + 2 * g₁ * g₂) * Polynomial.X ^ 3 +
      Polynomial.C (g₁ ^ 2 + 2 * g₂ * g₀) * Polynomial.X ^ 2 +
      Polynomial.C (2 * g₁ * g₀) * Polynomial.X +
      Polynomial.C (g₀ ^ 2) := by
    simp only [map_add, map_mul, map_pow, map_ofNat]; ring
  have hdeg_coeff : ∀ (c5 c4 c3 c2 c1 c0 : ZMod p) (k : ℕ),
      (Polynomial.X ^ 6 + Polynomial.C c5 * Polynomial.X ^ 5 + Polynomial.C c4 * Polynomial.X ^ 4 +
       Polynomial.C c3 * Polynomial.X ^ 3 + Polynomial.C c2 * Polynomial.X ^ 2 +
       Polynomial.C c1 * Polynomial.X + Polynomial.C c0).coeff k =
      (if k = 6 then 1 else 0) + (if k = 5 then c5 else 0) + (if k = 4 then c4 else 0) +
      (if k = 3 then c3 else 0) + (if k = 2 then c2 else 0) + (if k = 1 then c1 else 0) +
      (if k = 0 then c0 else 0) := fun c5 c4 c3 c2 c1 c0 k => by
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
  have hc5 : 3 * c = 2 * g₂ := by
    have h := hcoeff 5; rw [hexp_lhs, hexp_rhs, hdeg_coeff, hdeg_coeff] at h
    simpa using h
  have hc4 : 3 * c ^ 2 + 2 * a = 2 * g₁ + g₂ ^ 2 := by
    have h := hcoeff 4; rw [hexp_lhs, hexp_rhs, hdeg_coeff, hdeg_coeff] at h
    simpa using h
  have hc3 : c ^ 3 + 4 * a * c + 2 * b = 2 * g₀ + 2 * g₁ * g₂ := by
    have h := hcoeff 3; rw [hexp_lhs, hexp_rhs, hdeg_coeff, hdeg_coeff] at h
    simpa using h
  have hc2 : 3 * a * c ^ 2 + a ^ 2 + 3 * b * c = g₁ ^ 2 + 2 * g₂ * g₀ := by
    have h := hcoeff 2; rw [hexp_lhs, hexp_rhs, hdeg_coeff, hdeg_coeff] at h
    simpa using h
  have hc1 : a * c ^ 3 + a ^ 2 * c + 3 * b * c ^ 2 + 2 * a * b = 2 * g₁ * g₀ := by
    have h := hcoeff 1; rw [hexp_lhs, hexp_rhs, hdeg_coeff, hdeg_coeff] at h
    simpa using h
  have hc0 : b * c ^ 3 + a * b * c + b ^ 2 = g₀ ^ 2 := by
    have h := hcoeff 0; rw [hexp_lhs, hexp_rhs, hdeg_coeff, hdeg_coeff] at h
    simpa using h
  have hg1 : 8 * g₁ = 3 * c ^ 2 + 8 * a := by
    linear_combination -4 * hc4 + (2 * g₂ + 3 * c) * hc5
  have hg0 : 16 * g₀ = -c ^ 3 + 8 * a * c + 16 * b := by
    linear_combination -8 * hc3 + 8 * g₁ * hc5 - 3 * c * hg1
  have hrel2 : 3 * c ^ 2 * (c ^ 2 + 16 * a) = 0 := by
    linear_combination 64 * hc2 + (8 * g₁ + 3 * c ^ 2 + 8 * a) * hg1 - 64 * g₀ * hc5 + 12 * c * hg0
  have ha_eq : c ^ 2 + 16 * a = 0 := by
    have h3c2 : (3 : ZMod p) * c ^ 2 ≠ 0 := mul_ne_zero h3_ne (pow_ne_zero 2 hc)
    exact (mul_eq_zero.mp hrel2).resolve_left h3c2
  have hrel1 : 144 * b * c ^ 2 = 0 := by
    linear_combination 64 * hc1 + (16 * g₀) * hg1 + (3 * c ^ 2 + 8 * a) * hg0 - 3 * c ^ 3 * ha_eq
  have hb0 : b = 0 := by
    have h9_ne : (9 : ZMod p) ≠ 0 := by
      rw [show (9 : ZMod p) = 3 * 3 by norm_num]; exact mul_ne_zero h3_ne h3_ne
    have h144_ne : (144 : ZMod p) ≠ 0 := by
      rw [show (144 : ZMod p) = 9 * (2 ^ 4) by norm_num]
      exact mul_ne_zero h9_ne (pow_ne_zero 4 h2_ne)
    have hbc2 : b * c ^ 2 = 0 := by
      have h1 : (144 : ZMod p) * (b * c ^ 2) = 0 := by linear_combination hrel1
      exact (mul_eq_zero.mp h1).resolve_left h144_ne
    exact (mul_eq_zero.mp hbc2).resolve_right (pow_ne_zero 2 hc)
  have hg0_sq : g₀ ^ 2 = 0 := by
    rw [hb0] at hc0
    linear_combination -hc0
  have hg0_zero : g₀ = 0 := eq_zero_of_pow_eq_zero hg0_sq
  have hc3_zero : 3 * c ^ 3 = 0 := by
    linear_combination 2 * hg0 + c * ha_eq + 32 * hb0 - 32 * hg0_zero
  exact hc (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hc3_zero).resolve_left h3_ne))

/-! ### 2.1 Fast 521-Squaring Frobenius Cubic Irreducibility Engine for `NIST P-521` (`A3.2a`) -/

/-- Exact hex literal for `p521_p = 2 ^ 521 - 1` (avoids repeated `2 ^ 521` reduction in kernel). -/
def p521_p_lit : ℕ :=
  0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

lemma p521_p_eq_lit : p521_p = p521_p_lit := by decide

/-- Exact 521-bit square root `s₀` of `27 (4 - b₅₂₁²) mod p₅₂₁`. -/
def p521_s0 : ℕ :=
  0x1fc9e242970cc0c3bab22fe245289fefd83cfb331d983fbbb4af32493149b304f40a72533dc060fd72a838508f43ffb35de912baedc781780107781305564ebdab8

/-- Pure-`ℕ` multiplication of two triples `(a₀, a₁, a₂)` modulo `c³ = lin · c + const` and `p521_p_lit`. -/
def cubicMul521 (lin const : ℕ) (u v : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let (a0, a1, a2) := u
  let (b0, b1, b2) := v
  let d0 := a0 * b0
  let d1 := a0 * b1 + a1 * b0
  let d2 := a0 * b2 + a1 * b1 + a2 * b0
  let d3 := a1 * b2 + a2 * b1
  let d4 := a2 * b2
  ((d0 + const * d3) % p521_p_lit,
   (d1 + lin * d3 + const * d4) % p521_p_lit,
   (d2 + lin * d4) % p521_p_lit)

/-- Pure-`ℕ` squaring of a triple `(a₀, a₁, a₂)` modulo `c³ = lin · c + const` and `p521_p_lit`. -/
def cubicSq521 (lin const : ℕ) : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  | (a0, a1, a2) =>
    let d0 := a0 * a0
    let d1 := 2 * a0 * a1
    let d2 := 2 * a0 * a2 + a1 * a1
    let d3 := 2 * a1 * a2
    let d4 := a2 * a2
    ((d0 + const * d3) % p521_p_lit,
     (d1 + lin * d3 + const * d4) % p521_p_lit,
     (d2 + lin * d4) % p521_p_lit)

/-- Strict `match`-forced `2^k` repeated squarings in the cubic quotient (avoids call-by-name DAG blowup). -/
def sqPow2521 (lin const : ℕ) : ℕ → ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  | 0, u => cubicSq521 lin const u
  | k + 1, u =>
    match sqPow2521 lin const k u with
    | (a, b, c) => sqPow2521 lin const k (a, b, c)

/-- Evaluation of a triple `(a₀, a₁, a₂)` at `c : ZMod p521_p`. -/
def evalCubic521 (c : ZMod p521_p) (v : ℕ × ℕ × ℕ) : ZMod p521_p :=
  (v.1 : ZMod p521_p) + (v.2.1 : ZMod p521_p) * c + (v.2.2 : ZMod p521_p) * c ^ 2

lemma evalCubic521_mul {lin const : ℕ} {c : ZMod p521_p}
    (hc : c ^ 3 = (lin : ZMod p521_p) * c + (const : ZMod p521_p))
    (u v : ℕ × ℕ × ℕ) :
    evalCubic521 c (cubicMul521 lin const u v) = evalCubic521 c u * evalCubic521 c v := by
  rcases u with ⟨a0, a1, a2⟩
  rcases v with ⟨b0, b1, b2⟩
  unfold evalCubic521 cubicMul521
  rw [← p521_p_eq_lit]
  simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
  have hc4 : c ^ 4 = (lin : ZMod p521_p) * c ^ 2 + (const : ZMod p521_p) * c := by
    linear_combination c * hc
  linear_combination
    ((a1 : ZMod p521_p) * (b2 : ZMod p521_p) + (a2 : ZMod p521_p) * (b1 : ZMod p521_p)) * (-hc) +
    ((a2 : ZMod p521_p) * (b2 : ZMod p521_p)) * (-hc4)

lemma evalCubic521_sq {lin const : ℕ} {c : ZMod p521_p}
    (hc : c ^ 3 = (lin : ZMod p521_p) * c + (const : ZMod p521_p))
    (u : ℕ × ℕ × ℕ) :
    evalCubic521 c (cubicSq521 lin const u) = (evalCubic521 c u) ^ 2 := by
  rcases u with ⟨a0, a1, a2⟩
  unfold evalCubic521 cubicSq521
  rw [← p521_p_eq_lit]
  simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have hc4 : c ^ 4 = (lin : ZMod p521_p) * c ^ 2 + (const : ZMod p521_p) * c := by
    linear_combination c * hc
  linear_combination
    (2 * (a1 : ZMod p521_p) * (a2 : ZMod p521_p)) * (-hc) +
    ((a2 : ZMod p521_p) * (a2 : ZMod p521_p)) * (-hc4)

lemma evalCubic521_sqPow2521 {lin const : ℕ} {c : ZMod p521_p}
    (hc : c ^ 3 = (lin : ZMod p521_p) * c + (const : ZMod p521_p))
    (k : ℕ) (v : ℕ × ℕ × ℕ) :
    evalCubic521 c (sqPow2521 lin const k v) = (evalCubic521 c v) ^ (2 ^ (2 ^ k)) := by
  induction k generalizing v with
  | zero =>
    unfold sqPow2521
    rw [evalCubic521_sq hc, pow_zero, pow_one]
  | succ k ih =>
    unfold sqPow2521
    rcases h : sqPow2521 lin const k v with ⟨a, b, d⟩
    have h1 : evalCubic521 c (a, b, d) = (evalCubic521 c v) ^ (2 ^ (2 ^ k)) := by
      rw [← h]; exact ih v
    rw [ih (a, b, d), h1, ← pow_mul, ← pow_add, pow_succ, mul_two]

private lemma evalCubic521_chain_step {lin const k e : ℕ} {c : ZMod p521_p}
    (hc : c ^ 3 = (lin : ZMod p521_p) * c + (const : ZMod p521_p))
    {u v : ℕ × ℕ × ℕ} (hu : evalCubic521 c u = c ^ (2 ^ e))
    (hstep : sqPow2521 lin const k u = v) :
    evalCubic521 c v = c ^ (2 ^ (e + 2 ^ k)) := by
  rw [← hstep, evalCubic521_sqPow2521 hc k u, hu, ← pow_mul, ← pow_add]

/-- Modular subtraction `(a - b) mod p521_p` in `ℕ`. -/
def msub521 (a b : ℕ) : ℕ := (a % p521_p + p521_p - b % p521_p) % p521_p

private lemma msub521_one_cast (a : ℕ) :
    ((msub521 a 1 : ℕ) : ZMod p521_p) = (a : ZMod p521_p) - 1 := by
  unfold msub521
  have h1 : 1 % p521_p ≤ p521_p := le_of_lt (Nat.mod_lt 1 p521_p_prime.pos)
  have hle : 1 % p521_p ≤ a % p521_p + p521_p := le_trans h1 (Nat.le_add_left _ _)
  rw [ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_mod,
    ZMod.natCast_self, add_zero, Nat.cast_one]

/-- **Generic Kernel-Verified `NIST P-521` Cubic Irreducibility Criterion (Checkpointed):**
Given `v17` certified to satisfy `evalCubic521 c v17 = c ^ (2 ^ 521)` and an explicit Bézout
inverse `u` with `u * (v17 - c²) ≡ (1, 0, 0)`, `c³ = lin·c + const` has ZERO roots in `ZMod p521_p`! -/
theorem p521_cubic_no_root_of_eval_sq521 {lin const : ℕ} {v17 u : ℕ × ℕ × ℕ}
    (hv521 : ∀ c : ZMod p521_p, c ^ 3 = (lin : ZMod p521_p) * c + (const : ZMod p521_p) →
      evalCubic521 c v17 = c ^ (2 ^ 521))
    (hcheck : cubicMul521 lin const u (v17.1, v17.2.1, msub521 v17.2.2 1) = (1, 0, 0)) :
    ∀ c : ZMod p521_p, c ^ 3 ≠ (lin : ZMod p521_p) * c + (const : ZMod p521_p) := by
  rcases v17 with ⟨a0, a1, a2⟩
  intro c hc
  have hv_sq : evalCubic521 c (a0, a1, a2) = c ^ 2 := by
    rw [hv521 c hc]
    have hexp : 2 ^ 521 = p521_p + 1 := by
      dsimp only [p521_p]
      exact (Nat.sub_add_cancel (Nat.one_le_pow 521 2 (by decide))).symm
    rw [hexp, pow_succ, ZMod.pow_card, sq]
  have hq0 : evalCubic521 c (a0, a1, msub521 a2 1) = 0 := by
    have hsub : evalCubic521 c (a0, a1, msub521 a2 1) = evalCubic521 c (a0, a1, a2) - c ^ 2 := by
      unfold evalCubic521
      rw [msub521_one_cast a2, sub_mul, one_mul, add_sub_assoc]
    rw [hsub, hv_sq, sub_self]
  have h1 : evalCubic521 c (cubicMul521 lin const u (a0, a1, msub521 a2 1)) = 1 := by
    rw [hcheck]
    unfold evalCubic521
    simp only [Nat.cast_one, Nat.cast_zero, zero_mul, add_zero]
  rw [evalCubic521_mul hc, hq0, mul_zero] at h1
  exact zero_ne_one h1

-- 521-squaring checkpoint chain (16 x 32 + 8 + 1 = 521) for P-521 shift resultant `c³ = 9 c + p521_s0`
private def p521Res_v1 : ℕ × ℕ × ℕ := (0x196882bafe5019824ae7611c90c867889050cfbaa10e7b887bb0522ab88f5bd658ad192ca008b7a970884ea6c1dc5b7eb0a0e8340a85ab6a53802e0a286cc491d9d, 0xe3c74d062d54212317454bfffaaa35a2dee50cd840c256c208b07e762153d5990f8df5f8231dd999daebc4f48920309e826eb48005ae3ff52eb7cf93755ae30d76, 0x26f60621162f3731eddcd34f330638bc79d6c06c3790973c8fe3773763b24e3353a08cab59184a809a3f0b325a92e27ba04e688e15ab2b2f5925a7e775af2a58a5)
private def p521Res_v2 : ℕ × ℕ × ℕ := (0x17611750c2024a8f447bcb0c781dc50e15e39c25de95d4fd32ce3d6e0d75f07b41f6c3a1c1a6f709abf7a916acfac7067498c46693169d005ac620f30d962088115, 0x11c097a6e3ea5fe1f8d5e1c14986dce79e918f432858840627f302ffbfff130e2d25e47a5c4f11339979605f423943ccd3bf75404f9bf28267fadd84ebab0252fef, 0x5b84cbbba39827f704c9390b39a541d3de9231aef54cf8382f5550a233e04b46ef6e698dd575d929eb495811a9293529ce72893895e3ab25de6f675871203a46f1)
private def p521Res_v3 : ℕ × ℕ × ℕ := (0x1ecfea487ce68f57e9bb8af1e70aca2f73a4656a4460fb67d2259b2d6dffc2972782e64e0716388ddc21729ba46bd1e41acbb74d7609245c9943da2f3463bb546ca, 0x1da136fd54a1716ecccee0afe629ee3a590621dc4c8624762c1a95e64e941f004cae4ed929dac0dda0b697708c7f064e7f6b9c7d46500e53eb0a6941efd35409c05, 0x2b3563b92abbba1ca556cb237300ae1e584416f4ddff8c7ece71fc7bb4fcdf005dd834c12e6a7021a561766d1453735492f17b31db27a166ce17e76f6f5eb671d8)
private def p521Res_v4 : ℕ × ℕ × ℕ := (0x315472728349032521c99c39dad8d593dd7c667fb278d008eee9fd07d806f5284651fad762f1907fbcc04be007599564c21977f9a972a3c3561df24dc21c9733f1, 0x1778dcfd567543ed475bd4c30521d1493ff2eebdee520a6c5fdeb190127cb003619cd37fe8b6bb0172017cd2964063da3c2f370a37a60d6228a2250960665b32f44, 0x126a54db52ccc2f9f537399572e35fa6886fbc6cee02328d293ff48a4749ffd4f3d8c3179304c34e73ee905e7e98edad9e489365e937dd5c0954ad7c70eeb75cdaf)
private def p521Res_v5 : ℕ × ℕ × ℕ := (0x12c131ed3fdd451ab6739e97f5257be3aa9218f508ce1c3899b21e2725f2c0c126e3293b53fe35245d1a1591e3b3923fc6b2136d740917fc296cba2e020048c89ab, 0x11984b62a480e89687fad42c4551829f82fd59ee379a12e553ed74c3603a00a59a5837819a20dab740e21229497ebd385930a52c653c3cd70403ba28c4c74687df4, 0x2ca91adbbe339e98307751bf0538f956542eb93ac40346fa8f1f590697c0a68ef1ac46bcaf049f1d3cd4e964da3f31bcf113d5157bee3702befe76ce24e2a1bd5b)
private def p521Res_v6 : ℕ × ℕ × ℕ := (0x118cd6197dd3a4b5eafc5e0f8ce70699e6650ff28e62d53a07147f0907675338856f8a669774509ca96e468fef5c71658d48e2b43f06a12d80b2556e0a70c330f13, 0x113b49a65a0961eebbe23f45f69355def4a70af40eb6cf729b3540a5eded2124937aca51ea3417844c30df3ef3faebce0594e10e8cc8ff36b3acba8f0361e9313c0, 0x1f3f1ed54e33249781819a017138d87d1f1743937d944549c787a69bfcb01ccf3139a9b2fc3d70120e5fdc7cd4c9c7d8383a618b38cf157e229cbf0001858e134d5)
private def p521Res_v7 : ℕ × ℕ × ℕ := (0x18bfb2801739dbe2c0f38258a18cd48cdc47da81a411e9527bc4dd908455a8d4f0dea5c3d04cd264819be1b19882cf8f3888c6bba26a968e3fbba1cac42c8fab238, 0x6329e167b6de64755905b60c26b1379966cd059a790219fbeac0c838bc20257bd6657bec794f25d446d84c09225ea00a4989225af85e84c355f501dfdd3d5a4305, 0xf20ef4fe4d4fe0c4f70e768af462c04122b6b9b5237691de1197d9ab3d472ae321f45125838f49c421bc0cb5326fad830f3d9541751862a087b75f9aacf3572ea6)
private def p521Res_v8 : ℕ × ℕ × ℕ := (0x11c2ee13f20045a06faad9849646b2280bd8561b3ff69bbb3cb6b63e2d3069fcd1fe536bfc5b74e4835ab84b14fab671e462263552a7a6c477c05a498c3c95236b, 0x100494ff5e871556c38c81cc648c86618b5deb55e7cb9261fa30a37f58262c0a6d7f609bb2df5417ba64d399c80681c3b43c7fe02978a4b61f33973b2c3d2b15501, 0x497f0679dbbfea34e04640d839434bafe9c82ab4aca88794219a64facb1396d7b390ee49e1cc4b1fa916a6c015af7b89c0be6fbe32225c7fc0948a9215038291d6)
private def p521Res_v9 : ℕ × ℕ × ℕ := (0x58b72d19841e6c0cf6358f4b39ddc8f058b4d7e0e08ad5e52816536d111ab65546426a6235c42db5410672442894249e280aa15c6ea9db6ae8498802167b40a2c7, 0xd923e2b0a5c8815ccb72632c29f9d2d1ca00eee2430f497ecef0fe53ddc328ad2d5aadcbff1b31049fdd85a928a824dd3718264086f8a78d6c1f8af6eebe347b02, 0x14b49157942fc8316b5e04431868eb1db82dd1775c4dd3b08e063a718ab3c3385023f7d393e79acc9b559b5b1f559fddab543ccb408fe04d7f3547e8e5831d339ef)
private def p521Res_v10 : ℕ × ℕ × ℕ := (0xc5457dd9db344fecc6383056c57aaf0c3ea39b73bb899f0ee5df301cc7bb794c5ea1a8b0d06306d2d1f1e026ef8e88d1f60df19adfda3401c7036f881753e38088, 0x117a3994728d3979fd967d59688c30f90d1c21b7940905159a8ca1c903df336376528cd0c00a3ffacc7e9f63887e913c31188d43fa50e983b9695f47c13f5c59c7f, 0x18c54e253f4f7ca685ee256c802a990f1390ec70ffa4762a93f0205069d780f3f406f73ca7f0c2cfe5287e5fd7132a79b68b6f3ee20d16d535eefd839f2a67bb373)
private def p521Res_v11 : ℕ × ℕ × ℕ := (0x3e5f5f35d354128cf6c6aa7ed588e7e135f4cbafa0ee9d9cbac73eb1b48595d595f9c911083b75d9274c554fe8950482a4958545cfd8a0534db8f942f7d1a1916, 0x76f3218dcf170b29c6e19da83de88dd3cb444e42a91894495422316f7e3ca9069fcf91fed840aa82dca3d96b10d1ae3c713f49965d8802b154b29bb4b9cbd00ce0, 0x993ef7996e5f1b633c2c5f158d560699b0a944bcf1e4c9ad3ff2c7e51fa104bf9cfd0f163d84fefdb215303acd4c5701aa6deef2e1cd96e26d04bab211d261438e)
private def p521Res_v12 : ℕ × ℕ × ℕ := (0x18ebef834a1356502d1e0fc05fe613e3043915fb31d10c1587fdcc3ea7a829b9f91a8c0edd90c454a415af14cf4fc1097d911ad9daddd8ed0244a817aa3e66e8ceb, 0x8f6d149b5d9c87a23859404ba7c7211d8da98eab177946a368a37fa2303fa57c9a60711ff789925f2369bf180092c6009fc046dd93d3a413a99f34a1c903b40957, 0x2db9272d5ee1c8fc32f8664483a1f7650823b2486582364add3a63ba2fbbd31c837d2b0483f6a02ff0e4ef1d6faf714c606a4151cd86c4de828113cfb51131e94c)
private def p521Res_v13 : ℕ × ℕ × ℕ := (0xcadfa1a41638dbb35291f664693d7dd46792fb0eb0ca9495cf0c2059824a3670995fbc65d5bb7a8d6f175d531cc481dd8099806d4767a576b20a2c1eca76082572, 0x325905a2bb70cbe7df180a3c5e79c3886ee8ac235c8a77b5a0696f0147b079bfce379bcfa5edee74ec7c97809012d16def410de2df8fefc60aab8e5b3cc6ff9b6a, 0xabac8fad45a4ab0293cc4309e761f438992b5beb218d12cd6706f4ebce2fe3a7009e9ba9e77398b34929c4c601056826ddf83ef46c588362260e9192ad9abf68c7)
private def p521Res_v14 : ℕ × ℕ × ℕ := (0x9ffd99183d16945c301d538533988f9bb7df8e313df6505332321937dd2eb33122de50bb6a8dd0fb239299497989a08166df95100992828208ca4ac94948969279, 0x1891b891bdfec5385417b852ee23b6f099c41e7a6cb676271280c0b185b0f3ff39a6b2a631034993a7a0b5616d01d8e40e306b729ae112f9183bc884128ac750175, 0x13ef06db9cbdfe70b941a53cd744d15becc0c0c56d6fe20270ccd27ce05aefe9def441658bf57bf9c139cbef698d2c1190d8cfcc35d6af5301f7ffecac4b0dee873)
private def p521Res_v15 : ℕ × ℕ × ℕ := (0xc1d5a27c9784a3396bb52cc4095c5f47d616080ca1dc29672cf46f42456ef202f87f027e7057dcfe00d06fd11c2b9aaedbbb42bff25cbc20edf8bbe9e49d6f2d80, 0x114f3f91099ae3c694b29adc937ac6a2a5f4d7df31ca69dfb3aef55627223a6fecfa306030793b1d7b5eca81a2f0cfd6c4cc452e08e16682823ee0eb97b9edfc55e, 0xc056932ba0cf488490d037276c9fdd4b09a575fda3582a93cb0db3e10694651aeef9e3311e7bdab093c079246bf5e8e634c46bef93359930e149b4f94ecd6bcf27)
private def p521Res_v16 : ℕ × ℕ × ℕ := (0x1c1c0b15480ab2895e0a171b8546c891494395232a4100d5886e04a29ed1aaf3ce0284b292cf5ef1e99a4f01e9511b16a53f48a5869a47d9fdb173bdcd85ee9b2, 0xbe6268f476dd2ffe4890f44d87395a48f071fbc3a424f7054f6086b670f0258a787f2c009a2d4952a0beb8e4fee666d19f93d70b9d3e85761f63dd8871c6bc5468, 0x18528063b7cc7d5405e420f201288edc682d49fc743856e1bce1c5bbedb486d711cac4e0e2c016055cc4519525c74bebd8cec835de0af3ddc326a0ee1534a0636bf)
private def p521Res_v17 : ℕ × ℕ × ℕ := (0x18fc24a0a51a1870dba3f0e325f2897ecd86829261ccc3b19a8261ca97e2fb3e6652bfdead0987a1e8952ef5d5555ad0cf0225a65523a49e5a5962818821917fc78, 0x118ffed43f0aba27e16f9879550eb094f7c55ef3fb100e1e01bd6863282238e011a63c49956e839c3fd1ba1568b69b43ab7fe5a92563381c8612ad1f0f66098fead, 0x1680a48fe47ba697db64ad2f79ace915886994e79a5ddf62663f9a5e3c04d62044478ab0387e696503e722d7071c70dd32d4f9b99c7a0f3af0f11a3fbea5126ab40)

-- 521-squaring checkpoint chain (16 x 32 + 8 + 1 = 521) for P-521 curve cubic `x³ = 3 x + (p521_p - p521_b)`
private def p521Cur_v1 : ℕ × ℕ × ℕ := (0x1e2c9b9f78300de9f068de3e313816e44f2fad3944ea69b2392b0e534b9c9953e7c22ab6e19fcd5ec956671a83d008e53ba3931abfeffcbfadb35cf0d350072db6a, 0x92ef70666f14123915afbc47abf305b77aa232bfcb5aa10627cf79bed2ed6a2a141928b819f5a3c69dcf5edaedc26bc294abbde7b9ee9f29d6cea1890d8438e3d0, 0x16d7743a7fc49856d2a17363af634f02fe0e3ae208164227fee92803b4e08c9fd6afe17b73fc439fdbad870b49daabd60aa0962c8184322685e62fc4b0bd6976f57)
private def p521Cur_v2 : ℕ × ℕ × ℕ := (0x374aba5ae64d910b48dd53ec4aeb930f3130811a7ec010acc1b1d233fa9079c343784fc22c4b1c3809ddeb0c517575d9b91fe239ab8c9bff09932744502e91ebda, 0x1cd486d020e2be71b68f01c760049ec3340328afbf92f1227bb6a677333bf257a409ea6892db93c9ad01a1cb11d7424ea6a1facf0863f5e6991b2a9280d4c881907, 0x19eba10d1104f909646beefa9a2c61f9e51553451c7c831cce2980b22a6578cd41638b0eebeb1c19a6c7c8c49bdeaaee1557d410b4cb94506f2d14c24dc05b6f6d6)
private def p521Cur_v3 : ℕ × ℕ × ℕ := (0x163634e74509ecacc19c373dc9284a241f62fa199286cfd4f33248798a5b4d28a25b35cc291a7f100db8121a4f656d682d0ff90e9bf8b262a832a9a23f932c232a5, 0x15db20f518e8bbd17cffd9a419fe4a509419d05a2d61846016b38a25be6f177b9e5ce3214036cc220dd8c4af3e481fa9ced2b4e4a6ed53eaec61bd291e8e053639b, 0x1bec322bfe6897500cbe9ce19846ba36da2089ca3329aa5c48f5b6063eb8e5a1190fd0c69b162c99a01f02597076040da49ccfe7c7d2cee411bf0c225dea8583702)
private def p521Cur_v4 : ℕ × ℕ × ℕ := (0x78450e5b38b41a96766b46265ab4dae8dd93bae3b5319807d585a2459f54b45a5f0c368445e777b5abbd00c4313d945a6794e0e813cf9c28c8a844a361a54965ee, 0x1ac24600b99223aa042f33ce97385f289528691b54f0b1cf81b3153151f91ebe5805582373b24c543bac058c73ad13ce14f170b5661fb61e8ba10b7fa6cd966f426, 0x19c8effc6bd6e86c88f0ac4112a7439b02d91dc4e3ed80c07ed68ad3bd2fec90a69b34a1608c790c9bdba7a5d9a1c1c46717e02c76023bfcf01ceb8582f7611d44)
private def p521Cur_v5 : ℕ × ℕ × ℕ := (0x45fd6a1645da372daee61aa7f73331763ea366a5bf0079e89a21a082f8b781cf9aaf250346d9a0f686ea5bf97cbfb137aa7ecd9a257266eae0c0090b99dbdcb089, 0x1fa90861d03d8fecdc19b23666c2f6e1ec1f333d44fef27591e689b5e40ef4eb1b55423863c70a789669dc268e2d0f3f39770aa420fdeb1e10d6a40429aeccbefa1, 0xdcc816ab181175ff1b37ce13156b47f66c35b4313d5499a51592c00f04b1f5f6ee6c03ef2294e9a01a9d7d1282186049576f125d4ccef925057865ff974442a65a)
private def p521Cur_v6 : ℕ × ℕ × ℕ := (0xf641aeaa11fa7f5d9f81c33ce45f479fca31cfec4cafce9c7715b00d39e9dd0d6c375f635f338c9ae68f8afad1ce237d66254b3e4f591d109f41d09d1ed9808c36, 0x21acd38ca2d031fd98b6f66490864e95c300bfff5f03b10f1dba20826603986ec4ed52a408d5948deaa15b8390db49ef7cbf2b9aeae4a039a7c2d0d9a57c4533f1, 0x99b9673f98d9c13b1012a408fd0f554033852e0be2a5528b54005629dde3ec0e6311d896ce34629ba3d6fcb9c1157d87966273633c7c3d5c79d45bffeced85ee29)
private def p521Cur_v7 : ℕ × ℕ × ℕ := (0x57048fc2080c00f6171229702631b4a2107d40520eaea201c994932f257b01fcde40d84f5bb87a1dc0dc22435762abc03d0f743dc26c215826b62f8e2ef5dd27f2, 0x847907823b05cccb75ee6f9710eca211cc569024f33873544eedae0f4d0015ab3efc1be3fd5fb90c12b5411c96efc46596fc49ff905cabe392f5e59fa4cb7cdf66, 0x19409c419538367ce5f8d972e9cd21f26755ea921dd2aeabcb55473b5feea53efe15b584dcce440a0286321c3450cf6c9ee50980ba470ba24adc13afa163d3e611c)
private def p521Cur_v8 : ℕ × ℕ × ℕ := (0x1d1570e57142f336306e34551f765d4928ae67c7b4e3f078b0d7b4fc029a1e4ed5bd342baf53f5da585a91b243cfb0287941412ab73450b4aeea7eadda3656a1122, 0xaf811d9bd4c7b36f67a717bd7ad96c4946f5658d1fae3e55f900ec61dcdfb4398923ed0dc8d350eb54d355f502bf339e9f1cf00c22bc2e78f44fd0909357723de6, 0x3feb3daed94e1136b74e01c23d25e5cf4440eec6feda9301c310214dd05f78379d680088804f770f9b4f8ad06549c02e79c22f7830d1ea64d63defe1ae60c60547)
private def p521Cur_v9 : ℕ × ℕ × ℕ := (0x19979f85ef39ed557906f87f885c97012117dac7a4654dec23975d473db699aefa1ddd734eba60f4375506387eec11078eab5b220af8307a036944e70505158b6f4, 0xf06b33e025f7d55a11518582c2142f3ceecaa99de7ca837e82fae436a3855a40b85b143ba517f9180b08bf9839d6a581ee9ec5d30c9f1132653e04bcbb6e8a1c50, 0x68193d158654eec3d3360614345bb0d223c6593e26e288acdbd89719bcc54fd0b4fd56a3dfda53b9fcca54d86abc12124a8378902ce48e3de8f08eb89a288aac55)
private def p521Cur_v10 : ℕ × ℕ × ℕ := (0x46ec10a6c582d94e7d3d86a052e9c88dc5e167828683a4634c0b1a88e719ec7898c85d0e75aba3ada3c829fcf514197c0820fda80980d2d68c12df070f417072aa, 0x105243078be481bf5f79ed98748b62420c5f08efa6a1c34f0afd842d96d596a62acdb39a02ab6b2c0791b4e97ccb0d007dc699599287ee1b1a6478d512d8d6f53a8, 0x8a4d9afc6a44fbfade9b4871ea45aaa7b3f3fe9c8dc69d1bf9a1219161d23b7c1584c24729b3f3313917da2874d01af5ef3c2abd6a8f5318481185f02ef8e4c6d)
private def p521Cur_v11 : ℕ × ℕ × ℕ := (0x663ef2aa54289e47d6c6147a2b09b59840f7397d31df10855520ee07e1c57f273812d109bd0be39f7826d3a351805765685b29e42218908e2026394df95013838e, 0x66d0eeefee3269711a406ea3a43513e4231909d237c7132af28c175392c2a38392db5757b6930898fd25cf753d16c4b133b35c95b1efd05e308f163ecc3a033184, 0xed620b432de1fd6b46e1e4fba6a318a206aec1b8c01b61c2fba7c7c26d898ed243b6b8599c7f8ada06a5b52c48ca1d13f0a27cf2aacd81bd3fc0ad576bd575bc65)
private def p521Cur_v12 : ℕ × ℕ × ℕ := (0x1a4db67fbc2096c0cc050dc1f4bff6a8c4683fe307b363ebdb1d632deeed2d5ede8f19850cce3a438dd3f71c84786cee6dbee85cef9ad86bb08cf5d264714d221ee, 0x6ebc1ae7e338f387c577737ac6811fe3132ab8d1cf09eeba4ec36a213405ec0ffff2b2dd16ce25f24ff44589d71c84f0bd73eb2506020bea91873025b63e8bd5aa, 0x119382859796d4f42a46a3c4915f3ac051dbbd18a6cb374c439423fb49779688e862f154c09e1ede424404c4f7602336f919f1b4a5559774863b41cf03f5d5e36b8)
private def p521Cur_v13 : ℕ × ℕ × ℕ := (0xd17198b8511e0123a233d8e4d133efff22cd024741d16e1141226929620d84edde7bec8bb0fef4ba01b4cfb8c7e5287cf44c37dff4aaef084ae55928d33355c441, 0xccc0187919e06d2597bfe59dd65be595a22c93d28702646cf1af4746c4359946310455795979c2a843bd147217a88aea26c7bff1d5ce3a26a815975534bfacd04c, 0x1c0cdcc106335df16c1e1ac1497fbde75ff429eae9289b738906fea3bb764694d026fa25679f72d5098709e4a1ca3c02f8c8134a71c2993f1dad359ec2c91d4042a)
private def p521Cur_v14 : ℕ × ℕ × ℕ := (0x14b1e46441f5399a6e5ba5488005acec3ce5e9ccb3010691308d266094982fe05f49415dfb9709ae39a04c4e58ce39f07ebfe51b5d88210afe4ca52453306b264c, 0xb975c0d90905f0488c8259cf94e919770376a80b850a1c148ef02560a8c3fb7eaed6ea8f3af3b81bb0fca4e0138b628c3f47cdaee164807fb6bf540d9d68ec9cef, 0x1bf8c7712581c6dcc8deda9fdb9031b4702e6a11cc5747af3fd89ffa81e2de83f01b90735cad0a07e202c46c70f04b84a85d6b34f4e6a13f09fd916b9574b21545)
private def p521Cur_v15 : ℕ × ℕ × ℕ := (0x18cbe3a496b871c7e63ec40d911ef8cb59f29e4c720f98e40101cc2ce7b9156c605c636185be9fcd3febf3398016c46555fef391dce0723ac86cd06df9920b7b2cd, 0x17eafd7718936b5c8d54d7c89c9f1f53eb6627fa52ad40c2f8ac7495f2a9f619fbd4120e5a068ede47d27cee7d5f83077d2970460b31f35eabc5becd427d3268cc3, 0x67142ee89ab72ba1b313903c4168668d18a116193f008521d6e829d14a22313dba42b7cd6aae07ea390e4803a82f9f79167b52dd6fafb324bdd1aaa400f3ed12f1)
private def p521Cur_v16 : ℕ × ℕ × ℕ := (0x1c9c34fe8b79f7e21add3d116e534e5d69c46f338992d0cec5aecb53cef4d1bcd3969d42aa307b10796f8e5eea364ebb130ecd4589c1c1c4e20069bae3b8501daea, 0x20533d8f060858d70ce830915c95b7a3a9f89cfdaee5a58ab8a39b65cea61e9c8a8ea7a25e06c0e06def1b273aa62d1ff92bfa93531fe1e5b00cf924bb10e4c5d0, 0x1ccc4f18bf1bb7f67046fb7796eae87129c7d0537d46db160530aeebc76529e408d034bb4eb569d70172659d16af6344131c2a782d69067c18eb057750673853bc5)
private def p521Cur_v17 : ℕ × ℕ × ℕ := (0xb9194b6bf8e9a6bb9b3b0562148b7aba2be25ca8061d0e718033cef433f6bc39d2f315ba2d9835889e19af88618670146d5d1792918d3848ad608f61a8c9f1c81d, 0x4abaa5a6583cc6d7c571035d874c312719d3613faa98e3c88c53197035d45e3df63d2634d6efdc0446eaa41973ff17849034e3b9bdbf3224d1d1d6bc02856c329c, 0x1a3735a4a038b2ca232627d4ef5ba42a2ea0ed1abfcf178c73fe61885e604a1e316867522e933e53bb0f3283bcf3cc7f5c9517436b73963dba94fb84f2b9b071bf0)

/-- Exact hex literal for `p521_p - p521_b`. -/
def p521_neg_b_lit : ℕ :=
  0x1ae6ac1469e71e365e06d65de5f497abf115d258da4664cea0c474b766e710ef61ea9e6c6ae13816c84e9ad3f42c44e40f8ca8c2077c2d3cb0e10bae02b94afc0ff

lemma p521_neg_b_eq_lit : p521_p - p521_b = p521_neg_b_lit := by decide

/-- Exact Bézout inverse witness for `c³ - 9 c - p521_s0` over `𝔽_{p521}`. -/
def p521_res_inv_witness : ℕ × ℕ × ℕ :=
  (0x118d3b6e4531916a9ad94aed60e99785b969becc18c538bf6245886302e10f0623e6f10694458a1913489d07c48c8e22355eda273b5401e3178a34aadc858e11078,
   0x9afcc8c40a383c02892bdb79acc00cd9dead03e4b6381bd7e11dd59dff9743fd16ec7065190ff2fd444fc221b77ec6adeb7f16792ac2d01832168f77d03c1c3855,
   0x1608495fc88976364655e2d204fd7d2c77238c801dc00a8b8c5204a92ad2b3caca426a23168304a16d370290203d27a33a3f99d158c278b446ec00226f2c7e362e5)

/-- Exact Bézout inverse witness for `x³ - 3 x + p521_b` over `𝔽_{p521}`. -/
def p521_curve_inv_witness : ℕ × ℕ × ℕ :=
  (0x41da558fb650db4d18dc5d7412f86bd3bd6d91cf6a7cae118841242f4c982da3b78ee3aac9d445a26bcc7da1cb434b5506aeb08884db7244a32010381712268a87,
   0x124521c5a63d25338751ea837916053183423f151d92bf4710ef90df9f8ccdf063f99af3ab0f0bd1843a16afc69f16b49b9890c324999f97e8e4650532aea382f92,
   0xd52bfd00dadf71d35ee334e212072c89bb604be53c3e688717380577fe155e89013641d00ade50078c5997628acabb4fb7fdae4c404e342b94baf480beea9ca7f4)

private lemma p521Res_eval_v17 (c : ZMod p521_p) (hc : c ^ 3 = 9 * c + (p521_s0 : ZMod p521_p)) :
    evalCubic521 c p521Res_v17 = c ^ (2 ^ 521) := by
  have hc' : c ^ 3 = ((9 : ℕ) : ZMod p521_p) * c + (p521_s0 : ZMod p521_p) := by simpa using hc
  have h0 : evalCubic521 c (0, 1, 0) = c ^ (2 ^ 0) := by simp [evalCubic521]
  have h1 := evalCubic521_chain_step hc' h0 (k := 5) (v := p521Res_v1) (by decide)
  have h2 := evalCubic521_chain_step hc' h1 (k := 5) (v := p521Res_v2) (by decide)
  have h3 := evalCubic521_chain_step hc' h2 (k := 5) (v := p521Res_v3) (by decide)
  have h4 := evalCubic521_chain_step hc' h3 (k := 5) (v := p521Res_v4) (by decide)
  have h5 := evalCubic521_chain_step hc' h4 (k := 5) (v := p521Res_v5) (by decide)
  have h6 := evalCubic521_chain_step hc' h5 (k := 5) (v := p521Res_v6) (by decide)
  have h7 := evalCubic521_chain_step hc' h6 (k := 5) (v := p521Res_v7) (by decide)
  have h8 := evalCubic521_chain_step hc' h7 (k := 5) (v := p521Res_v8) (by decide)
  have h9 := evalCubic521_chain_step hc' h8 (k := 5) (v := p521Res_v9) (by decide)
  have h10 := evalCubic521_chain_step hc' h9 (k := 5) (v := p521Res_v10) (by decide)
  have h11 := evalCubic521_chain_step hc' h10 (k := 5) (v := p521Res_v11) (by decide)
  have h12 := evalCubic521_chain_step hc' h11 (k := 5) (v := p521Res_v12) (by decide)
  have h13 := evalCubic521_chain_step hc' h12 (k := 5) (v := p521Res_v13) (by decide)
  have h14 := evalCubic521_chain_step hc' h13 (k := 5) (v := p521Res_v14) (by decide)
  have h15 := evalCubic521_chain_step hc' h14 (k := 5) (v := p521Res_v15) (by decide)
  have h16 := evalCubic521_chain_step hc' h15 (k := 5) (v := p521Res_v16) (by decide)
  have h16a := evalCubic521_chain_step hc' h16 (k := 3) (v := sqPow2521 9 p521_s0 3 p521Res_v16) rfl
  have h17 := evalCubic521_chain_step hc' h16a (k := 0) (v := p521Res_v17) (by decide)
  have hexp : 0 + 2 ^ 5 + 2 ^ 5 + 2 ^ 5 + 2 ^ 5 + 2 ^ 5 + 2 ^ 5 + 2 ^ 5 + 2 ^ 5 +
      2 ^ 5 + 2 ^ 5 + 2 ^ 5 + 2 ^ 5 + 2 ^ 5 + 2 ^ 5 + 2 ^ 5 + 2 ^ 5 + 2 ^ 3 + 2 ^ 0 = 521 := by
    decide
  rwa [hexp] at h17

private lemma p521Cur_eval_v17 (c : ZMod p521_p)
    (hc : c ^ 3 = ((3 : ℕ) : ZMod p521_p) * c + (p521_neg_b_lit : ZMod p521_p)) :
    evalCubic521 c p521Cur_v17 = c ^ (2 ^ 521) := by
  have h0 : evalCubic521 c (0, 1, 0) = c ^ (2 ^ 0) := by simp [evalCubic521]
  have h1 := evalCubic521_chain_step hc h0 (k := 5) (v := p521Cur_v1) (by decide)
  have h2 := evalCubic521_chain_step hc h1 (k := 5) (v := p521Cur_v2) (by decide)
  have h3 := evalCubic521_chain_step hc h2 (k := 5) (v := p521Cur_v3) (by decide)
  have h4 := evalCubic521_chain_step hc h3 (k := 5) (v := p521Cur_v4) (by decide)
  have h5 := evalCubic521_chain_step hc h4 (k := 5) (v := p521Cur_v5) (by decide)
  have h6 := evalCubic521_chain_step hc h5 (k := 5) (v := p521Cur_v6) (by decide)
  have h7 := evalCubic521_chain_step hc h6 (k := 5) (v := p521Cur_v7) (by decide)
  have h8 := evalCubic521_chain_step hc h7 (k := 5) (v := p521Cur_v8) (by decide)
  have h9 := evalCubic521_chain_step hc h8 (k := 5) (v := p521Cur_v9) (by decide)
  have h10 := evalCubic521_chain_step hc h9 (k := 5) (v := p521Cur_v10) (by decide)
  have h11 := evalCubic521_chain_step hc h10 (k := 5) (v := p521Cur_v11) (by decide)
  have h12 := evalCubic521_chain_step hc h11 (k := 5) (v := p521Cur_v12) (by decide)
  have h13 := evalCubic521_chain_step hc h12 (k := 5) (v := p521Cur_v13) (by decide)
  have h14 := evalCubic521_chain_step hc h13 (k := 5) (v := p521Cur_v14) (by decide)
  have h15 := evalCubic521_chain_step hc h14 (k := 5) (v := p521Cur_v15) (by decide)
  have h16 := evalCubic521_chain_step hc h15 (k := 5) (v := p521Cur_v16) (by decide)
  have h16a := evalCubic521_chain_step hc h16 (k := 3)
    (v := sqPow2521 3 p521_neg_b_lit 3 p521Cur_v16) rfl
  have h17 := evalCubic521_chain_step hc h16a (k := 0) (v := p521Cur_v17) (by decide)
  have hexp : 0 + 2 ^ 5 + 2 ^ 5 + 2 ^ 5 + 2 ^ 5 + 2 ^ 5 + 2 ^ 5 + 2 ^ 5 + 2 ^ 5 +
      2 ^ 5 + 2 ^ 5 + 2 ^ 5 + 2 ^ 5 + 2 ^ 5 + 2 ^ 5 + 2 ^ 5 + 2 ^ 5 + 2 ^ 3 + 2 ^ 0 = 521 := by
    decide
  rwa [hexp] at h17

/-- **[A3.2a — KERNEL-VERIFIED!] `NIST P-521` Shift-Resultant Non-Vanishing:**
For EVERY `c : ZMod p521_p`, `(c³ - 9 c)² ≠ 27 (4 - b₅₂₁²)` (equivalently
`c³ - 9 c ± s₀` is irreducible over `𝔽_{p521}`)! -/
theorem p521_shift_resultant_no_roots (c : ZMod p521_p) :
    (c ^ 3 - 9 * c) ^ 2 ≠ 27 * (4 - (p521_b : ZMod p521_p) ^ 2) := by
  have hs0_sq : (p521_s0 : ZMod p521_p) ^ 2 = 27 * (4 - (p521_b : ZMod p521_p) ^ 2) := by
    have hmod : (p521_s0 * p521_s0 + 27 * (p521_b * p521_b)) % p521_p = 108 % p521_p := by decide
    have hcast : ((p521_s0 * p521_s0 + 27 * (p521_b * p521_b) : ℕ) : ZMod p521_p) =
        ((108 : ℕ) : ZMod p521_p) := by
      rw [← ZMod.natCast_mod _ p521_p, ← ZMod.natCast_mod 108 p521_p, hmod]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hcast
    linear_combination hcast
  have hno_root : ∀ d : ZMod p521_p, d ^ 3 ≠ 9 * d + (p521_s0 : ZMod p521_p) :=
    p521_cubic_no_root_of_eval_sq521 (lin := 9) (const := p521_s0)
      (v17 := p521Res_v17) (u := p521_res_inv_witness)
      (fun d hd => p521Res_eval_v17 d (by simpa using hd)) (by decide)
  intro heq
  rw [← hs0_sq] at heq
  have hfac : (c ^ 3 - 9 * c - (p521_s0 : ZMod p521_p)) *
      (c ^ 3 - 9 * c + (p521_s0 : ZMod p521_p)) = 0 := by linear_combination heq
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact hno_root c (by linear_combination h1)
  · exact hno_root (-c) (by linear_combination -h2)

/-- **Kernel-Verified Non-Vanishing of `NIST P-521` Curve Cubic (`0` 2-Torsion in `𝔽_{p521}`):**
For EVERY `x : ZMod p521_p`, `x³ - 3 x + b₅₂₁ ≠ 0`. -/
theorem p521_cubic_ne_zero (x : ZMod p521_p) :
    x ^ 3 + (-3 : ZMod p521_p) * x + (p521_b : ZMod p521_p) ≠ 0 := by
  have hno_root : ∀ d : ZMod p521_p, d ^ 3 ≠ 3 * d + (p521_neg_b_lit : ZMod p521_p) :=
    p521_cubic_no_root_of_eval_sq521 (lin := 3) (const := p521_neg_b_lit)
      (v17 := p521Cur_v17) (u := p521_curve_inv_witness)
      (fun d hd => p521Cur_eval_v17 d (by simpa using hd)) (by decide)
  have hneg_b : (p521_neg_b_lit : ZMod p521_p) = -(p521_b : ZMod p521_p) := by
    rw [← p521_neg_b_eq_lit]
    have hle : p521_b ≤ p521_p := by decide
    rw [Nat.cast_sub hle, ZMod.natCast_self, zero_sub]
  intro h0
  apply hno_root x
  rw [hneg_b]
  linear_combination h0

/-- **`NIST P-521` Global 2-Shift Smoothness Over Every Field `K` of Characteristic `p521_p`:**
Exact `P-521` peer to `secp256k1_2shift_globally_smooth`! For EVERY nonzero `c : ZMod p521_p` and
EVERY field `K` with `[CharP K p521_p]`, `H(x)` and `H(x + c)` share NO root in `K` and `H(x)` has
NO repeated root in `K`. -/
theorem p521_2shift_globally_smooth
    {K : Type*} [Field K] [CharP K p521_p]
    {c : ZMod p521_p} (hc : c ≠ 0) :
    let φ : ZMod p521_p →+* K := ZMod.castHom (dvd_refl p521_p) K
    let cK : K := φ c
    let bK : K := φ (p521_b : ZMod p521_p)
    (∀ x : K, ¬ (x ^ 3 + (-3 : K) * x + bK = 0 ∧ (x + cK) ^ 3 + (-3 : K) * (x + cK) + bK = 0)) ∧
    (∀ x : K, ¬ (x ^ 3 + (-3 : K) * x + bK = 0 ∧ 3 * x ^ 2 + (-3 : K) = 0)) := by
  intro φ cK bK
  have hφ_ne : ∀ z : ZMod p521_p, z ≠ 0 → φ z ≠ 0 := fun z hz h0 =>
    hz (φ.injective (h0.trans (map_zero φ).symm))
  constructor
  · intro x ⟨hx1, hx2⟩
    have hres_ne : c * ((c ^ 3 + 3 * (-3 : ZMod p521_p) * c) ^ 2 +
        4 * (-3 : ZMod p521_p) ^ 3 + 27 * (p521_b : ZMod p521_p) ^ 2) ≠ 0 := by
      refine mul_ne_zero hc fun h0 => p521_shift_resultant_no_roots c ?_
      linear_combination h0
    have hK_ne : cK * ((cK ^ 3 + 3 * (-3 : K) * cK) ^ 2 +
        4 * (-3 : K) ^ 3 + 27 * bK ^ 2) ≠ 0 := by
      have hmap : φ (c * ((c ^ 3 + 3 * (-3 : ZMod p521_p) * c) ^ 2 +
          4 * (-3 : ZMod p521_p) ^ 3 + 27 * (p521_b : ZMod p521_p) ^ 2)) =
          cK * ((cK ^ 3 + 3 * (-3 : K) * cK) ^ 2 + 4 * (-3 : K) ^ 3 + 27 * bK ^ 2) := by
        simp only [cK, bK, map_mul, map_add, map_pow, map_neg, map_ofNat]
      rw [← hmap]; exact hφ_ne _ hres_ne
    have hbez := weierstrass_shift_bezout_universal x cK (-3 : K) bK
    rw [hx1, hx2] at hbez
    simp only [sub_zero, mul_zero] at hbez
    exact hK_ne hbez
  · intro x ⟨hx1, hx2⟩
    have hdisc_ne : 4 * (-3 : ZMod p521_p) ^ 3 + 27 * (p521_b : ZMod p521_p) ^ 2 ≠ 0 := by
      intro h0
      have hmod : (27 * (p521_b * p521_b)) % p521_p ≠ 108 % p521_p := by decide
      have heq : ((27 * (p521_b * p521_b) : ℕ) : ZMod p521_p) = ((108 : ℕ) : ZMod p521_p) := by
        simp only [Nat.cast_mul, Nat.cast_ofNat]
        linear_combination h0
      have hval := congrArg ZMod.val heq
      rw [ZMod.val_natCast, ZMod.val_natCast] at hval
      exact hmod hval
    have hdiscK_ne : 4 * (-3 : K) ^ 3 + 27 * bK ^ 2 ≠ 0 := by
      have hmap : φ (4 * (-3 : ZMod p521_p) ^ 3 + 27 * (p521_b : ZMod p521_p) ^ 2) =
          4 * (-3 : K) ^ 3 + 27 * bK ^ 2 := by
        simp only [bK, map_add, map_mul, map_pow, map_neg, map_ofNat]
      rw [← hmap]; exact hφ_ne _ hdisc_ne
    have hbez := weierstrass_disc_bezout_universal x (-3 : K) bK
    rw [hx1, hx2] at hbez
    simp only [mul_zero, sub_zero] at hbez
    exact hdiscK_ne hbez

/-! ### 2.2 Self-Contained `secp256k1` Global Shift-Smoothness & Non-Vanishing (Self-Contained) -/

/-- One binary-exponentiation transition `(base, acc, e) ↦ (base² mod m, acc · base^(e%2) mod m, e/2)`. -/
def powMod1 (m : ℕ) : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  | (base, acc, e) =>
    if e = 0 then (base, acc, 0)
    else
      let acc' := if e % 2 = 0 then acc else (acc * base) % m
      ((base * base) % m, acc', e / 2)

/-- Strict `match`-forced `2^k`-step binary exponentiation (no call-by-name DAG blowup). -/
def powModPow2 (m : ℕ) : ℕ → ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  | 0, st => powMod1 m st
  | k + 1, st =>
    match powModPow2 m k st with
    | (b, a, e) => powModPow2 m k (b, a, e)

private lemma powMod1_inv (m : ℕ) (st : ℕ × ℕ × ℕ) :
    let st' := powMod1 m st
    ((st'.2.1 : ℕ) : ZMod m) * ((st'.1 : ℕ) : ZMod m) ^ st'.2.2 =
      ((st.2.1 : ℕ) : ZMod m) * ((st.1 : ℕ) : ZMod m) ^ st.2.2 := by
  rcases st with ⟨base, acc, e⟩
  dsimp only [powMod1]
  by_cases he : e = 0
  · subst he; simp
  · simp only [he, ↓reduceIte]
    by_cases hpar : e % 2 = 0
    · simp only [hpar, ↓reduceIte, ZMod.natCast_mod, Nat.cast_mul]
      rw [← sq, ← pow_mul]
      congr 2; omega
    · simp only [hpar, ↓reduceIte, ZMod.natCast_mod, Nat.cast_mul]
      rw [← sq, ← pow_mul, mul_assoc, ← pow_succ']
      congr 2; omega

private lemma powModPow2_inv (m k : ℕ) (st : ℕ × ℕ × ℕ) :
    let st' := powModPow2 m k st
    ((st'.2.1 : ℕ) : ZMod m) * ((st'.1 : ℕ) : ZMod m) ^ st'.2.2 =
      ((st.2.1 : ℕ) : ZMod m) * ((st.1 : ℕ) : ZMod m) ^ st.2.2 := by
  induction k generalizing st with
  | zero => exact powMod1_inv m st
  | succ k ih =>
    dsimp only [powModPow2]
    rcases h : powModPow2 m k st with ⟨b, a, e⟩
    have h1 : ((a : ℕ) : ZMod m) * ((b : ℕ) : ZMod m) ^ e =
        ((st.2.1 : ℕ) : ZMod m) * ((st.1 : ℕ) : ZMod m) ^ st.2.2 := by
      have h' := ih st
      rwa [h] at h'
    exact (ih (b, a, e)).trans h1

private lemma powMod_chain_step {m : ℕ} {a : ℕ} {s1 s2 : ℕ × ℕ × ℕ}
    (h1 : ((s1.2.1 : ℕ) : ZMod m) * ((s1.1 : ℕ) : ZMod m) ^ s1.2.2 =
      (a : ZMod m) ^ ((m - 1) / 3))
    (hstep : powModPow2 m 5 s1 = s2) :
    ((s2.2.1 : ℕ) : ZMod m) * ((s2.1 : ℕ) : ZMod m) ^ s2.2.2 =
      (a : ZMod m) ^ ((m - 1) / 3) := by
  rw [← hstep]
  exact (powModPow2_inv m 5 s1).trans h1

private def secpRes_s1 : ℕ × ℕ × ℕ := (0x9e60121489260c3b3b606adc9400da9b88ddf202391aabfc878559bb6bef9c6, 0x8d5ea2f6153752c85f53f373e7d776507ba6543ac65f7c51a3019f53d4ff64dd, 0x55555555555555555555555555555555555555555555555555555554)
private def secpRes_s2 : ℕ × ℕ × ℕ := (0x7cca91a5a8257fab11e4d8538672c8c1be251a7cf32b66a93274e0a6ecac8815, 0xf1559734dfd8c5fe9b679b47fde7d2239bb45f624fb2cced707f538892db31b6, 0x555555555555555555555555555555555555555555555555)
private def secpRes_s3 : ℕ × ℕ × ℕ := (0xdd42680fbea1b72568e06681cf37b429c171f7445fdb748d1a63409bc5013b49, 0x50cc40f347266ff58cbb1a74b703e046b10fbdc238756199f898aad014beb271, 0x5555555555555555555555555555555555555555)
private def secpRes_s4 : ℕ × ℕ × ℕ := (0x235d426a87d8f0a9befa9948ebdb5a6d7131e43104459edc689921633069a4ee, 0x445d73bfd9e07b863e2031356d6b26ba452cb41628b28717a3243ebb1be72f9e, 0x55555555555555555555555555555555)
private def secpRes_s5 : ℕ × ℕ × ℕ := (0x40f8eaa4f2cee946813035713711ab8ec33870b7448e6c38020ada7c68ca7c11, 0x42f677172b74fcccb7407b975f1089631ad133a98dfbc47046076f21793a7396, 0x555555555555555555555555)
private def secpRes_s6 : ℕ × ℕ × ℕ := (0x89ec9cc3fe0b3aefeab4a9a27150975bb9cffd2e2b1790780bf1d291395de709, 0x7096b6236db3ff018b3b9e0eeed81b9694cc38165ac9240d79ca7093d25554ea, 0x5555555555555555)
private def secpRes_s7 : ℕ × ℕ × ℕ := (0xaab281474a090ef96913e99412c31cc1975ac850a05d377a8205b44bd5e12563, 0xdd8a359d4a7c5ff330cfe1137d9876b196ce7f309cb8de4c8e8c909a32ec8618, 0x55555555)
private def secpRes_s8 : ℕ × ℕ × ℕ := (0xb984f52609fd3fd205c2b56d40336872df63144fdb18d81633ad65dc285c5618, 0x851695d49a83f8ef919bb86153cbcb16630fb68aed0a766a3ec693d68e6afa40, 0x0)

private def secpCur_s1 : ℕ × ℕ × ℕ := (0x9b219e5b668f0a4f7701a7781cf67038aa406b7920dcb5550c2f5f82569864e5, 0x4f656e6bf7b648634f0f5046d75517319373724b2b316049ead79e839afe7bde, 0x55555555555555555555555555555555555555555555555555555554)
private def secpCur_s2 : ℕ × ℕ × ℕ := (0xa9c20bcda94044b9bb289a2bd90ec16234337fd3086b94adf28c5b61fad3334b, 0x1a9dbcb799c404e3bc5f421a5593e4dd9f7deb19b090ebe9b9b3d3424dbc7b04, 0x555555555555555555555555555555555555555555555555)
private def secpCur_s3 : ℕ × ℕ × ℕ := (0x1104fa5573ad2aa9e093242afdf5d17363e4c0cd9ba0d04761535987c26c86ce, 0x8f71ab2b6c9c5e8cbfc5f32fdd7e7f87090e86aba33855707d7ee14649884101, 0x5555555555555555555555555555555555555555)
private def secpCur_s4 : ℕ × ℕ × ℕ := (0xc0e3c0f07321b62bb7149efa3675ba1f25211a73edc85876a778ac6ecc438b49, 0xbbd0ccfb25895f0d0a343dbecd1d3fa0dad4516810ad39af69af1dd553e3de9, 0x55555555555555555555555555555555)
private def secpCur_s5 : ℕ × ℕ × ℕ := (0xca44e7ecb8a2b44546703b0765476865fe73414742bc70d0be788656d99d8fd4, 0xc247455445af447929a55d0d0b19c56f94aaf38b7df5276e4dbb87b78c4a0799, 0x555555555555555555555555)
private def secpCur_s6 : ℕ × ℕ × ℕ := (0xbc10b3d956b14c69c8ca64636192af7d0e7104ff0a6ae03f848e1e6d75e04388, 0x855dc46c33490104d84b34e93c154f3d379b5f8fd798a6d1b688e8c09559541e, 0x5555555555555555)
private def secpCur_s7 : ℕ × ℕ × ℕ := (0xa7accb4f2c280886eac9d1165735303794cb717894ee592ff62d312008055b9a, 0x80d09ef5fd8db323501d8b812d26d138e113f39755897b3cd00ff77f0f0b7a78, 0x55555555)
private def secpCur_s8 : ℕ × ℕ × ℕ := (0x7af9284f3e7479be8837c920ed49c9c526ae518628a9764d75fb9346ed10620e, 0x7ae96a2b657c07106e64479eac3434e99cf0497512f58995c1396c28719501ee, 0x0)

/-- Helper: cubic non-residuosity over `ZMod secp256k1_p` from an evaluated `(p-1)/3` power. -/
private lemma secp256k1_not_cube_of_eval {a r : ℕ} (ha_pos : 0 < a) (ha_lt : a < secp256k1_p)
    (heval : (r : ZMod secp256k1_p) = (a : ZMod secp256k1_p) ^ ((secp256k1_p - 1) / 3))
    (hne1 : r ≠ 1) (hlt : r < secp256k1_p) :
    ∀ u : ZMod secp256k1_p, u ^ 3 ≠ (a : ZMod secp256k1_p) := by
  intro u hu
  have hu0 : u ≠ 0 := by
    intro h0; subst h0
    simp only [zero_pow (by decide : 3 ≠ 0)] at hu
    have hd := Nat.le_of_dvd ha_pos ((ZMod.natCast_eq_zero_iff a secp256k1_p).mp hu.symm)
    omega
  have h3div : 3 * ((secp256k1_p - 1) / 3) = secp256k1_p - 1 := by decide
  have h1 : (a : ZMod secp256k1_p) ^ ((secp256k1_p - 1) / 3) = 1 := by
    rw [← hu, ← pow_mul, h3div]
    exact ZMod.pow_card_sub_one_eq_one hu0
  rw [h1] at heval
  have hval := congrArg ZMod.val heval
  rw [ZMod.val_natCast_of_lt hlt, ZMod.val_one] at hval
  exact hne1 hval

/-- Kernel-verified cubic non-residuosity of `-1323` on Bitcoin `secp256k1`:
`c⁶ + 27 · 7² ≠ 0` for EVERY `c : ZMod secp256k1_p`. -/
theorem secp256k1_shift_resultant_no_roots (c : ZMod secp256k1_p) :
    c ^ 6 + 27 * (7 : ZMod secp256k1_p) ^ 2 ≠ 0 := by
  let s0 : ℕ × ℕ × ℕ := ((secp256k1_p - 1323) % secp256k1_p, 1, (secp256k1_p - 1) / 3)
  have h0 : ((s0.2.1 : ℕ) : ZMod secp256k1_p) *
      ((s0.1 : ℕ) : ZMod secp256k1_p) ^ s0.2.2 =
      ((secp256k1_p - 1323 : ℕ) : ZMod secp256k1_p) ^ ((secp256k1_p - 1) / 3) := by
    dsimp [s0]; simp
  have h1 := powMod_chain_step (m := secp256k1_p) (s1 := s0) (s2 := secpRes_s1) h0 (by decide)
  have h2 := powMod_chain_step (m := secp256k1_p) (s1 := secpRes_s1) (s2 := secpRes_s2) h1 (by decide)
  have h3 := powMod_chain_step (m := secp256k1_p) (s1 := secpRes_s2) (s2 := secpRes_s3) h2 (by decide)
  have h4 := powMod_chain_step (m := secp256k1_p) (s1 := secpRes_s3) (s2 := secpRes_s4) h3 (by decide)
  have h5 := powMod_chain_step (m := secp256k1_p) (s1 := secpRes_s4) (s2 := secpRes_s5) h4 (by decide)
  have h6 := powMod_chain_step (m := secp256k1_p) (s1 := secpRes_s5) (s2 := secpRes_s6) h5 (by decide)
  have h7 := powMod_chain_step (m := secp256k1_p) (s1 := secpRes_s6) (s2 := secpRes_s7) h6 (by decide)
  have h8 := powMod_chain_step (m := secp256k1_p) (s1 := secpRes_s7) (s2 := secpRes_s8) h7 (by decide)
  have heval : (secpRes_s8.2.1 : ZMod secp256k1_p) =
      ((secp256k1_p - 1323 : ℕ) : ZMod secp256k1_p) ^ ((secp256k1_p - 1) / 3) := by
    simpa [secpRes_s8] using h8
  have hnot := secp256k1_not_cube_of_eval (a := secp256k1_p - 1323) (r := secpRes_s8.2.1)
    (by decide) (by decide) heval (by decide) (by decide) (c ^ 2)
  have hcast : ((secp256k1_p - 1323 : ℕ) : ZMod secp256k1_p) = -(1323 : ZMod secp256k1_p) := by
    rw [Nat.cast_sub (by decide : 1323 ≤ secp256k1_p), ZMod.natCast_self, Nat.cast_ofNat, zero_sub]
  rw [hcast] at hnot
  intro hc
  apply hnot
  linear_combination hc

/-- Kernel-verified non-vanishing of `x³ + 7` on Bitcoin `secp256k1` (`0` 2-torsion in `𝔽_p`). -/
theorem secp256k1_cubic_ne_zero (x : ZMod secp256k1_p) :
    x ^ 3 + (7 : ZMod secp256k1_p) ≠ 0 := by
  let s0 : ℕ × ℕ × ℕ := ((secp256k1_p - 7) % secp256k1_p, 1, (secp256k1_p - 1) / 3)
  have h0 : ((s0.2.1 : ℕ) : ZMod secp256k1_p) *
      ((s0.1 : ℕ) : ZMod secp256k1_p) ^ s0.2.2 =
      ((secp256k1_p - 7 : ℕ) : ZMod secp256k1_p) ^ ((secp256k1_p - 1) / 3) := by
    dsimp [s0]; simp
  have h1 := powMod_chain_step (m := secp256k1_p) (s1 := s0) (s2 := secpCur_s1) h0 (by decide)
  have h2 := powMod_chain_step (m := secp256k1_p) (s1 := secpCur_s1) (s2 := secpCur_s2) h1 (by decide)
  have h3 := powMod_chain_step (m := secp256k1_p) (s1 := secpCur_s2) (s2 := secpCur_s3) h2 (by decide)
  have h4 := powMod_chain_step (m := secp256k1_p) (s1 := secpCur_s3) (s2 := secpCur_s4) h3 (by decide)
  have h5 := powMod_chain_step (m := secp256k1_p) (s1 := secpCur_s4) (s2 := secpCur_s5) h4 (by decide)
  have h6 := powMod_chain_step (m := secp256k1_p) (s1 := secpCur_s5) (s2 := secpCur_s6) h5 (by decide)
  have h7 := powMod_chain_step (m := secp256k1_p) (s1 := secpCur_s6) (s2 := secpCur_s7) h6 (by decide)
  have h8 := powMod_chain_step (m := secp256k1_p) (s1 := secpCur_s7) (s2 := secpCur_s8) h7 (by decide)
  have heval : (secpCur_s8.2.1 : ZMod secp256k1_p) =
      ((secp256k1_p - 7 : ℕ) : ZMod secp256k1_p) ^ ((secp256k1_p - 1) / 3) := by
    simpa [secpCur_s8] using h8
  have hnot := secp256k1_not_cube_of_eval (a := secp256k1_p - 7) (r := secpCur_s8.2.1)
    (by decide) (by decide) heval (by decide) (by decide) x
  have hcast : ((secp256k1_p - 7 : ℕ) : ZMod secp256k1_p) = -(7 : ZMod secp256k1_p) := by
    rw [Nat.cast_sub (by decide : 7 ≤ secp256k1_p), ZMod.natCast_self, Nat.cast_ofNat, zero_sub]
  rw [hcast] at hnot
  intro hx
  exact hnot (by linear_combination hx)

/-- **Bitcoin `secp256k1` Global 2-Shift Smoothness Over Every Field `K` of Characteristic `secp256k1_p`:**
Self-contained version matching `p521_2shift_globally_smooth`! -/
theorem secp256k1_2shift_globally_smooth
    {K : Type*} [Field K] [CharP K secp256k1_p]
    {c : ZMod secp256k1_p} (hc : c ≠ 0) :
    let φ : ZMod secp256k1_p →+* K := ZMod.castHom (dvd_refl secp256k1_p) K
    let cK : K := φ c
    (∀ x : K, ¬ (x ^ 3 + (0 : K) * x + (7 : K) = 0 ∧ (x + cK) ^ 3 + (0 : K) * (x + cK) + (7 : K) = 0)) ∧
    (∀ x : K, ¬ (x ^ 3 + (0 : K) * x + (7 : K) = 0 ∧ 3 * x ^ 2 + (0 : K) = 0)) := by
  intro φ cK
  have hφ_ne : ∀ z : ZMod secp256k1_p, z ≠ 0 → φ z ≠ 0 := fun z hz h0 =>
    hz (φ.injective (h0.trans (map_zero φ).symm))
  constructor
  · intro x ⟨hx1, hx2⟩
    have hres_ne : c * ((c ^ 3 + 3 * (0 : ZMod secp256k1_p) * c) ^ 2 +
        4 * (0 : ZMod secp256k1_p) ^ 3 + 27 * (7 : ZMod secp256k1_p) ^ 2) ≠ 0 := by
      refine mul_ne_zero hc fun h0 => secp256k1_shift_resultant_no_roots c ?_
      linear_combination h0
    have hK_ne : cK * ((cK ^ 3 + 3 * (0 : K) * cK) ^ 2 + 4 * (0 : K) ^ 3 + 27 * (7 : K) ^ 2) ≠ 0 := by
      have hmap : φ (c * ((c ^ 3 + 3 * (0 : ZMod secp256k1_p) * c) ^ 2 +
          4 * (0 : ZMod secp256k1_p) ^ 3 + 27 * (7 : ZMod secp256k1_p) ^ 2)) =
          cK * ((cK ^ 3 + 3 * (0 : K) * cK) ^ 2 + 4 * (0 : K) ^ 3 + 27 * (7 : K) ^ 2) := by
        simp only [cK, map_mul, map_add, map_pow, map_zero, map_ofNat]
      rw [← hmap]; exact hφ_ne _ hres_ne
    have hbez := weierstrass_shift_bezout_universal x cK (0 : K) (7 : K)
    rw [hx1, hx2] at hbez
    exact hK_ne (by linear_combination hbez)
  · intro x ⟨hx1, hx2⟩
    have hdisc_ne : (1323 : ZMod secp256k1_p) ≠ 0 := by
      intro h0
      have hd := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 1323 secp256k1_p).mp
        (by exact_mod_cast h0))
      have hlt : 1323 < secp256k1_p := by decide
      omega
    have hdiscK_ne : 4 * (0 : K) ^ 3 + 27 * (7 : K) ^ 2 ≠ 0 := by
      have hmap : φ (1323 : ZMod secp256k1_p) = 4 * (0 : K) ^ 3 + 27 * (7 : K) ^ 2 := by
        rw [map_ofNat]; norm_num
      rw [← hmap]; exact hφ_ne _ hdisc_ne
    have hbez := weierstrass_disc_bezout_universal x (0 : K) (7 : K)
    rw [hx1, hx2, mul_zero, mul_zero, sub_zero] at hbez
    exact hdiscK_ne hbez

/-! ### 2.3 Arbitrary-Cardinality Shifted-Product Non-Squareness via `AdjoinRoot` -/

theorem p521_globallyShiftSmooth :
    GloballyShiftSmooth (p := p521_p) (-3 : ZMod p521_p) (p521_b : ZMod p521_p) := by
  intro K _ _
  have hmap_a : ZMod.castHom (dvd_refl p521_p) K (-3 : ZMod p521_p) = (-3 : K) := by
    rw [map_neg, map_ofNat]
  refine ⟨fun c hc x => ?_, fun x => ?_⟩
  · rw [hmap_a]; exact (p521_2shift_globally_smooth (K := K) hc).1 x
  · rw [hmap_a]
    have h := (p521_2shift_globally_smooth (K := K) (c := 1) one_ne_zero).2 x
    exact h

theorem secp256k1_globallyShiftSmooth :
    GloballyShiftSmooth (p := secp256k1_p) (0 : ZMod secp256k1_p) (7 : ZMod secp256k1_p) := by
  intro K _ _
  have hmap_a : ZMod.castHom (dvd_refl secp256k1_p) K (0 : ZMod secp256k1_p) = (0 : K) :=
    map_zero _
  have hmap_b : ZMod.castHom (dvd_refl secp256k1_p) K (7 : ZMod secp256k1_p) = (7 : K) :=
    map_ofNat _ 7
  refine ⟨fun c hc x => ?_, fun x => ?_⟩
  · rw [hmap_a, hmap_b]; exact (secp256k1_2shift_globally_smooth (K := K) hc).1 x
  · rw [hmap_a, hmap_b]
    exact (secp256k1_2shift_globally_smooth (K := K) (c := 1) one_ne_zero).2 x

/-- **Arbitrary-Cardinality Shifted-Cubic Product Non-Squareness (0-`AlgebraicClosure`, Pure `AdjoinRoot`):**
For ANY prime `p`, ANY globally shift-smooth cubic `X³ + a X + b` over `ZMod p`, and ANY **nonempty**
finite set of shifts `S : Finset (ZMod p)`, `P_S(X) = ∏_{s ∈ S} H(X + s)` is monic of degree
`3 * S.card` and **NEVER a square** in `(ZMod p)[X]`! -/
theorem shifted_cubic_finset_prod_not_isSquare {p : ℕ} [Fact p.Prime]
    {a b : ZMod p} (hsmooth : GloballyShiftSmooth a b)
    {S : Finset (ZMod p)} (hS : S.Nonempty) :
    let P : (ZMod p)[X] := ∏ s ∈ S, shiftedWeierstrassPoly a b s
    P.Monic ∧ P.natDegree = 3 * S.card ∧ ¬ IsSquare P := by
  intro P
  have hmon : P.Monic :=
    Polynomial.monic_prod_of_monic S _ fun s _ => (shiftedWeierstrassPoly_monic_deg a b s).1
  have hdeg : P.natDegree = 3 * S.card := by
    dsimp only [P]
    rw [Polynomial.natDegree_prod_of_monic S _ fun s _ => (shiftedWeierstrassPoly_monic_deg a b s).1]
    simp only [fun s => (shiftedWeierstrassPoly_monic_deg a b s).2, Finset.sum_const, smul_eq_mul,
      mul_comm]
  refine ⟨hmon, hdeg, ?_⟩
  rintro ⟨g, hg⟩
  obtain ⟨s₀, hs₀⟩ := hS
  let Hs₀ := shiftedWeierstrassPoly a b s₀
  have hHs₀_deg : 0 < Hs₀.degree := by
    rw [Polynomial.degree_eq_natDegree (shiftedWeierstrassPoly_monic_deg a b s₀).1.ne_zero,
      (shiftedWeierstrassPoly_monic_deg a b s₀).2]
    exact by decide
  obtain ⟨q, hq_irr, hq_dvd⟩ := Polynomial.exists_irreducible_of_degree_pos hHs₀_deg
  have : Fact (Irreducible q) := ⟨hq_irr⟩
  let K := AdjoinRoot q
  let ψ : ZMod p →+* K := AdjoinRoot.of q
  have hchar : CharP K p := by
    have hinj : Function.Injective ψ := ψ.injective
    exact (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
      (by rw [← map_natCast ψ, ZMod.natCast_self, map_zero])
  have hφ_eq : ZMod.castHom (dvd_refl p) K = ψ := Subsingleton.elim _ _
  let r : K := AdjoinRoot.root q
  have hHs₀_dvd_P : Hs₀ ∣ P := Finset.dvd_prod_of_mem _ hs₀
  have hq_dvd_P : q ∣ P := dvd_trans hq_dvd hHs₀_dvd_P
  have hq_dvd_g : q ∣ g := by
    rw [hg] at hq_dvd_P
    rcases hq_irr.prime.dvd_or_dvd hq_dvd_P with h | h <;> exact h
  have hr_Hs₀ : Polynomial.eval₂ ψ r Hs₀ = 0 := by
    rcases hq_dvd with ⟨u, hu⟩
    rw [hu, Polynomial.eval₂_mul, AdjoinRoot.eval₂_root, zero_mul]
  have hr_g : Polynomial.eval₂ ψ r g = 0 := by
    rcases hq_dvd_g with ⟨u, hu⟩
    rw [hu, Polynomial.eval₂_mul, AdjoinRoot.eval₂_root, zero_mul]
  have hderiv_zero : Polynomial.eval₂ ψ r P.derivative = 0 := by
    rw [hg, Polynomial.derivative_mul, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_mul, hr_g, zero_mul, mul_zero, add_zero]
  let Q : (ZMod p)[X] := ∏ s ∈ S.erase s₀, shiftedWeierstrassPoly a b s
  have hP_split : P = Hs₀ * Q := (Finset.mul_prod_erase S _ hs₀).symm
  have hprod_deriv : Polynomial.eval₂ ψ r P.derivative =
      Polynomial.eval₂ ψ r Hs₀.derivative * Polynomial.eval₂ ψ r Q := by
    rw [hP_split, Polynomial.derivative_mul, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_mul, hr_Hs₀, zero_mul, add_zero]
  rw [hderiv_zero] at hprod_deriv
  have heval_shift : ∀ s : ZMod p,
      Polynomial.eval₂ ψ r (shiftedWeierstrassPoly a b s) =
        (r + ψ s) ^ 3 + ψ a * (r + ψ s) + ψ b := fun s => by
    unfold shiftedWeierstrassPoly
    simp [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C,
      Polynomial.eval₂_X]
  have hderiv_shift :
      Polynomial.eval₂ ψ r Hs₀.derivative = 3 * (r + ψ s₀) ^ 2 + ψ a := by
    have hd : Hs₀.derivative =
        3 * (Polynomial.X + Polynomial.C s₀) ^ 2 + Polynomial.C a := by
      dsimp only [Hs₀, shiftedWeierstrassPoly]
      rw [Polynomial.derivative_add, Polynomial.derivative_add, Polynomial.derivative_pow,
        Polynomial.derivative_C_mul, Polynomial.derivative_add, Polynomial.derivative_X,
        Polynomial.derivative_C, add_zero, mul_one, Polynomial.derivative_C, add_zero]
      simp only [Nat.cast_ofNat, map_ofNat, Nat.reduceSub, mul_one]
    rw [hd]
    simp [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C,
      Polynomial.eval₂_X]
  have hroot0 : (r + ψ s₀) ^ 3 + ψ a * (r + ψ s₀) + ψ b = 0 := by
    simpa [Hs₀, heval_shift s₀] using hr_Hs₀
  rcases mul_eq_zero.mp hprod_deriv.symm with hd0 | hQ0
  · rw [hderiv_shift] at hd0
    have hsm := (hsmooth K).2 (r + ψ s₀)
    rw [hφ_eq] at hsm
    exact hsm ⟨hroot0, hd0⟩
  · dsimp only [Q] at hQ0
    change Polynomial.eval₂RingHom ψ r (∏ s ∈ S.erase s₀, shiftedWeierstrassPoly a b s) = 0 at hQ0
    rw [map_prod] at hQ0
    obtain ⟨s₁, hs₁_mem, hs₁_zero⟩ := Finset.prod_eq_zero_iff.mp hQ0
    rcases Finset.mem_erase.mp hs₁_mem with ⟨hs₁_ne, _⟩
    change Polynomial.eval₂ ψ r (shiftedWeierstrassPoly a b s₁) = 0 at hs₁_zero
    rw [heval_shift s₁] at hs₁_zero
    have hc_ne : s₁ - s₀ ≠ 0 := sub_ne_zero.mpr hs₁_ne
    have hshift_eq : (r + ψ s₀) + ψ (s₁ - s₀) = r + ψ s₁ := by
      rw [map_sub]; ring
    have hsm := (hsmooth K).1 (s₁ - s₀) hc_ne (r + ψ s₀)
    rw [hφ_eq, hshift_eq] at hsm
    exact hsm ⟨hroot0, hs₁_zero⟩


end BlockSquaring.Proofs
