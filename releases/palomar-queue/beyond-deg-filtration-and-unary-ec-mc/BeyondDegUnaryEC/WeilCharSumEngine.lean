module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Analysis.Complex.Polynomial.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# Elementary Stepanov–Weil, Bombieri–Perel'muter & Pólya–Vinogradov Character-Sum Engine

This module provides a 100% self-contained, complete, pure-Mathlib4 (foundations strictly within `[propext,
Classical.choice, Quot.sound]`) formalization of:

1. **Section 1 — Prime-Modulus Discrete Fourier `L¹` Bounds & 1D/2D Progression Discrepancy:**
   * Orthogonality of `ZMod.stdAddChar`, arithmetic progressions `IsArithProgression`, and
     the prime-modulus indicator Fourier `L¹` bounds:
     - `sum_norm_indicatorFourierSum_erase_zero_le`: `∑_{ξ ≠ 0} ‖∑_{x ∈ I} e_p(ξ x)‖ ≤ p log p`,
     - `sum_norm_indicatorFourierSum_le`: `∑_{ξ} ‖∑_{x ∈ I} e_p(ξ x)‖ ≤ 3 p log p`.
   * Sharp 1D Pólya–Vinogradov completion (`norm_sum_arithProgression_le_of_fourier_bounds`)
     and 2D progression discrepancy (`abs_card_mem_prod_sub_le_nine_mul_sq_log`).
2. **Section 2 — Hasse Derivatives, Taylor Root Multiplicity, Radical Clearing, & Trace Jets:**
   * `(∀ k < M, (hasseDeriv k W).eval x = 0) → (X - C x) ^ M ∣ W`,
   * Frobenius Hasse-derivative vanishing `hasseDeriv_comp_X_pow_card`,
   * Radical-clearing factorization `f ^ k * hasseDeriv k (f ^ E * X ^ j) = f ^ E * B`,
   * Additive Frobenius-trace jet invariance (`hasseDeriv_tracePoly_pow_eq_sum`).
3. **Section 3 — Elementary Stepanov Auxiliary-Polynomial Bounds over Even Extensions `𝔽_{p^{2k}}`:**
   * Non-vanishing of mixed Artin–Schreier / Kummer auxiliary polynomials via the exact
     algebraic substitution `Y = X + b⁻¹ (Z ^ p - Z)` and `AdjoinRoot` multiplicity parity
     (requiring ZERO Riemann–Roch and ZERO algebraic function fields!),
   * Level-set upper bounds `|X_{ε, c}| ≤ q / (2 p) + C(p, d) · √q` (and `|X_ε| ≤ q / 2 + C(d) · √q`
     for `b = 0`), yielding `‖S_{2k}‖ ≤ A(p, d) · p ^ k` for all sufficiently large `k`.
4. **Section 4 — Monic Resultant `L`-Series, Polynomiality, Euler Product, & Frobenius Trace Sums:**
   * Completely multiplicative resultant weight `w(g) = χ(Res(g, f)) · e_p(-b · g.nextCoeff)`,
   * Elementary polynomiality (`deg L ≤ deg f`, and `deg L ≤ deg f - 1` when `b = 0`),
   * Truncated Euler product & `PowerSeries.derivative` logarithmic-derivative identity
     equating the Frobenius extension sums `S_m` over `GaloisField p m` to `- ∑_{ω ∈ R} ω ^ m`.
5. **Section 5 — Finite-Partial-Sum Power-Sum Bound (`|∑ ω^{2k}| ≤ A p^k → ‖ω‖ ≤ √p`):**
   * Purely elementary finite geometric-sum proof (zero infinite series) forcing every
     reciprocal root `ω` of `L(T)` to satisfy `‖ω‖ ≤ √p`.
6. **Section 6 — Sharp Weil–Perel'muter & Pólya–Vinogradov Character-Sum Theorems & `j = 0` Curves:**
   * `norm_sum_quadraticChar_eval_mul_stdAddChar_le`: `‖∑_{x} χ(f(x)) e_p(b x)‖ ≤ (deg f) · √p`
     (and `≤ (deg f - 1) · √p` at `b = 0`),
   * `abs_sum_arithProgression_quadraticChar_eval_le`:
     `|∑_{x ∈ I} χ(f(x))| ≤ (deg f - 1) √p + (deg f) √p log p`,
   * `shifted_cubic_prod_not_isSquare`: for every prime `p ≥ 5`, `b_c ≠ 0`, and `c₁ ≠ c₂`,
     `((X + C c₁)^3 + C b_c) * ((X + C c₂)^3 + C b_c)` is monic of degree `6` and not a square!
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536

namespace BeyondDegUnaryEC.WeilCharSumEngine

open Finset Polynomial
open scoped BigOperators PowerSeries

/-! ## Section 1: Prime-Modulus Discrete Fourier `L¹` Bounds & 1D/2D Progression Discrepancy -/

section ProgressionFourier

section CharacterOrthogonality

variable {N : ℕ} [NeZero N]

/-- Orthogonality of the standard additive character on `ZMod N`:
`∑ x : ZMod N, stdAddChar (a * x)` equals `N` when `a = 0` and `0` otherwise. -/
@[simp]
theorem sum_stdAddChar_mul (a : ZMod N) :
    (∑ x : ZMod N, (ZMod.stdAddChar (a * x) : ℂ)) = if a = 0 then (N : ℂ) else 0 := by
  simp_rw [mul_comm a]
  have h := AddChar.sum_mulShift a (ZMod.isPrimitive_stdAddChar N)
  rw [ZMod.card] at h
  exact h.trans (by split_ifs <;> simp)

/-- Right-multiplied orthogonality of `ZMod.stdAddChar` on `ZMod N`. -/
@[simp]
theorem sum_stdAddChar_mul_right (a : ZMod N) :
    (∑ x : ZMod N, (ZMod.stdAddChar (x * a) : ℂ)) = if a = 0 then (N : ℂ) else 0 := by
  simp_rw [mul_comm _ a]
  exact sum_stdAddChar_mul a

end CharacterOrthogonality

section ArithProgression

/-- A finite subset `I` of a commutative additive monoid `α` is a finite arithmetic progression if
there exist `a, d : α` and `L : ℕ` such that `I = {a + k • d : 0 ≤ k < L}`. -/
def IsArithProgression {α : Type*} [AddCommMonoid α] (I : Finset α) : Prop :=
  ∃ (a d : α) (L : ℕ), ∀ x : α, x ∈ I ↔ ∃ k < L, x = a + k • d

theorem isArithProgression_iff {α : Type*} [AddCommMonoid α] {I : Finset α} :
    IsArithProgression I ↔ ∃ (a d : α) (L : ℕ), ∀ x : α, x ∈ I ↔ ∃ k < L, x = a + k • d :=
  Iff.rfl

theorem isArithProgression_iff_exists_image_range {α : Type*} [AddCommMonoid α] [DecidableEq α]
    {I : Finset α} :
    IsArithProgression I ↔ ∃ (a d : α) (L : ℕ), I = (range L).image (fun k ↦ a + k • d) := by
  rw [isArithProgression_iff]
  refine ⟨fun ⟨a, d, L, h⟩ ↦ ⟨a, d, L, ext fun x ↦ ?_⟩,
    fun ⟨a, d, L, h⟩ ↦ ⟨a, d, L, fun x ↦ ?_⟩⟩ <;> rw [h, mem_image]
  · exact ⟨fun ⟨k, hk, hxk⟩ ↦ ⟨k, mem_range.mpr hk, hxk.symm⟩,
      fun ⟨k, hk, hxk⟩ ↦ ⟨k, mem_range.mp hk, hxk.symm⟩⟩
  · exact ⟨fun ⟨k, hk, hxk⟩ ↦ ⟨k, mem_range.mp hk, hxk.symm⟩,
      fun ⟨k, hk, hxk⟩ ↦ ⟨k, mem_range.mpr hk, hxk.symm⟩⟩

@[simp]
theorem isArithProgression_empty {α : Type*} [AddCommMonoid α] :
    IsArithProgression (∅ : Finset α) :=
  ⟨0, 0, 0, fun _ ↦ by simp⟩

@[simp]
theorem isArithProgression_singleton {α : Type*} [AddCommMonoid α] (a : α) :
    IsArithProgression ({a} : Finset α) :=
  ⟨a, 0, 1, fun _ ↦ ⟨fun hx ↦ ⟨0, Nat.zero_lt_one, by simp [mem_singleton.mp hx]⟩,
    fun ⟨_, _, hxk⟩ ↦ by simp [hxk]⟩⟩

theorem isArithProgression_image_range {α : Type*} [AddCommMonoid α] [DecidableEq α]
    (a d : α) (L : ℕ) :
    IsArithProgression ((range L).image (fun k ↦ a + k • d)) :=
  isArithProgression_iff_exists_image_range.mpr ⟨a, d, L, rfl⟩

@[simp]
theorem isArithProgression_univ_zmod (N : ℕ) [NeZero N] :
    IsArithProgression (Finset.univ : Finset (ZMod N)) :=
  ⟨0, 1, N, fun x ↦ ⟨fun _ ↦ ⟨x.val, x.val_lt, by simp⟩, fun _ ↦ mem_univ x⟩⟩

end ArithProgression

section IndicatorFourier

/-- The unnormalized discrete Fourier sum `∑ x ∈ I, e(ξ x / N)` of the indicator of
`I ⊆ ZMod N` at frequency `ξ`. -/
noncomputable def indicatorFourierSum {N : ℕ} [NeZero N] (I : Finset (ZMod N)) (ξ : ZMod N) : ℂ :=
  ∑ x ∈ I, ZMod.stdAddChar (ξ * x)

@[simp]
theorem indicatorFourierSum_zero {N : ℕ} [NeZero N] (I : Finset (ZMod N)) :
    indicatorFourierSum I 0 = (I.card : ℂ) := by
  simp [indicatorFourierSum]

@[simp]
theorem indicatorFourierSum_empty {N : ℕ} [NeZero N] (ξ : ZMod N) :
    indicatorFourierSum (∅ : Finset (ZMod N)) ξ = 0 := by
  simp [indicatorFourierSum]

@[simp]
theorem indicatorFourierSum_univ {N : ℕ} [NeZero N] (ξ : ZMod N) :
    indicatorFourierSum (Finset.univ : Finset (ZMod N)) ξ = if ξ = 0 then (N : ℂ) else 0 :=
  sum_stdAddChar_mul ξ

@[simp]
theorem indicatorFourierSum_singleton {N : ℕ} [NeZero N] (a ξ : ZMod N) :
    indicatorFourierSum ({a} : Finset (ZMod N)) ξ = ZMod.stdAddChar (ξ * a) := by
  simp [indicatorFourierSum]

private lemma inv_le_log_add_half_sub_log_sub_half {a : ℕ} (ha : 1 ≤ a) :
    (a : ℝ)⁻¹ ≤ Real.log (2 * (a : ℝ) + 1) - Real.log (2 * (a : ℝ) - 1) := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - Real.log (1 - t) - 2 * t
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt g (2 * t ^ 2 / (1 - t ^ 2)) t := fun t ⟨ht0, ht1⟩ ↦ by
    have h1p : 1 + t ≠ 0 := by linarith
    have h1m : 1 - t ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + t)) t := by
      simpa using (((hasDerivAt_id t).const_add 1).log h1p)
    have hd2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-1 / (1 - t)) t := by
      simpa [neg_div] using (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log h1m)
    have hd3 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    refine ((hd1.sub hd2).sub hd3).congr_deriv ?_
    have hprod : 1 - t ^ 2 ≠ 0 := by nlinarith
    field_simp [h1p, h1m, hprod]; ring
  have hg_mono : MonotoneOn g (Set.Icc 0 (1 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg_deriv t (Set.Ioo_subset_Icc_self
        (by rwa [interior_Icc] at ht))).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rcases Set.Ioo_subset_Icc_self (by rwa [interior_Icc] at ht) with ⟨ht0, ht1⟩
        rw [(hg_deriv t ⟨ht0, ht1⟩).deriv]
        exact div_nonneg (by positivity) (by nlinarith)
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have ha1 : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr ha
  set t : ℝ := (2 * (a : ℝ))⁻¹
  have ht_mem : t ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨by positivity, by dsimp [t]; rw [inv_eq_one_div]; gcongr; linarith⟩
  have hg0 : g 0 ≤ g t := hg_mono ⟨le_rfl, by norm_num⟩ ht_mem ht_mem.1
  have hg0_val : g 0 = 0 := by simp [g]
  have hgt_eq : g t = Real.log (2 * (a : ℝ) + 1) - Real.log (2 * (a : ℝ) - 1) - (a : ℝ)⁻¹ := by
    dsimp [g, t]
    have h2a_pos : (0 : ℝ) < 2 * a := by positivity
    rw [show 1 + (2 * (a : ℝ))⁻¹ = (2 * (a : ℝ) + 1) / (2 * (a : ℝ)) by field_simp,
      show 1 - (2 * (a : ℝ))⁻¹ = (2 * (a : ℝ) - 1) / (2 * (a : ℝ)) by field_simp,
      Real.log_div (by linarith) h2a_pos.ne', Real.log_div (by linarith) h2a_pos.ne']
    field_simp [ha_pos.ne']; ring
  linarith

private lemma sum_Icc_inv_sin_le_mul_log {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    ∑ a ∈ Icc 1 (p - 1), (Real.sin (Real.pi * a / p))⁻¹ ≤ p * Real.log p := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hodd : 2 * (p / 2) + 1 = p := by rcases hp.eq_two_or_odd with rfl | hmod <;> omega
  have htele : ∀ K : ℕ,
      ∑ a ∈ Icc 1 K, (Real.log (2 * (a : ℝ) + 1) - Real.log (2 * (a : ℝ) - 1)) =
        Real.log (2 * (K : ℝ) + 1) := fun K ↦ by
    induction K with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), ih, Nat.cast_add, Nat.cast_one]; ring_nf
  have hlog_sum : ∑ a ∈ Icc 1 (p / 2), (a : ℝ)⁻¹ ≤ Real.log p :=
    (Finset.sum_le_sum fun a ha ↦ inv_le_log_add_half_sub_log_sub_half (mem_Icc.mp ha).1).trans_eq
      ((htele (p / 2)).trans (by exact_mod_cast congr_arg Real.log (by exact_mod_cast hodd)))
  have hsp : Icc 1 (p - 1) = Icc 1 (p / 2) ∪ Icc (p / 2 + 1) (p - 1) := by
    ext a; simp only [mem_Icc, mem_union]; omega
  have hdisj : Disjoint (Icc 1 (p / 2)) (Icc (p / 2 + 1) (p - 1)) :=
    Finset.disjoint_left.mpr fun a h1 h2 ↦ by simp only [mem_Icc] at h1 h2; omega
  have hup : ∑ a ∈ Icc (p / 2 + 1) (p - 1), (Real.sin (Real.pi * a / p))⁻¹ ≤
      ∑ b ∈ Icc 1 (p / 2), (Real.sin (Real.pi * b / p))⁻¹ := by
    rw [show ∑ a ∈ Icc (p / 2 + 1) (p - 1), (Real.sin (Real.pi * a / p))⁻¹ =
        ∑ b ∈ Icc 1 (p - 1 - p / 2), (Real.sin (Real.pi * b / p))⁻¹ from
      Finset.sum_nbij (p - ·) (fun a ha ↦ by simp only [mem_Icc] at ha ⊢; omega)
        (fun a₁ h₁ a₂ h₂ h ↦ by simp only [mem_coe, mem_Icc] at h₁ h₂; dsimp at h; omega)
        (fun b hb ↦ ⟨p - b, by simp only [mem_coe, mem_Icc] at hb ⊢; omega, by
          simp only [mem_coe, mem_Icc] at hb; dsimp; omega⟩)
        fun a ha ↦ by
          simp only [mem_Icc] at ha
          rw [show Real.pi * ((p - a : ℕ) : ℝ) / p = Real.pi - Real.pi * a / p by
            rw [Nat.cast_sub (by omega)]; field_simp, Real.sin_pi_sub]]
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (fun b hb ↦ by simp only [mem_Icc] at hb ⊢; omega) fun b hb _ ↦ ?_
    simp only [mem_Icc] at hb
    have hbp : (b : ℝ) ≤ p := Nat.cast_le.mpr (by omega)
    exact inv_nonneg.mpr (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      ((div_le_iff₀ hp_pos).mpr (by nlinarith [Real.pi_pos])))
  have hjord : ∑ a ∈ Icc 1 (p / 2), (Real.sin (Real.pi * a / p))⁻¹ ≤
      ∑ a ∈ Icc 1 (p / 2), (p : ℝ) / (2 * a) := Finset.sum_le_sum fun a ha ↦ by
    simp only [mem_Icc] at ha
    have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha.1
    have h2ap : 2 * (a : ℝ) ≤ p := by exact_mod_cast (by omega : 2 * a ≤ p)
    have hx2 : Real.pi * a / p ≤ Real.pi / 2 :=
      (div_le_div_iff₀ hp_pos two_pos).mpr (by nlinarith [Real.pi_pos])
    have hs : 2 * (a : ℝ) / p ≤ Real.sin (Real.pi * a / p) := by
      linarith [Real.mul_le_sin (by positivity) hx2,
        show 2 / Real.pi * (Real.pi * a / p) = 2 * (a : ℝ) / p by field_simp [Real.pi_ne_zero]]
    simpa only [inv_div] using inv_anti₀ (by positivity) hs
  calc ∑ a ∈ Icc 1 (p - 1), (Real.sin (Real.pi * a / p))⁻¹
      = (∑ a ∈ Icc 1 (p / 2), _) + ∑ a ∈ Icc (p / 2 + 1) (p - 1), _ := by
        rw [hsp, Finset.sum_union hdisj]
    _ ≤ 2 * ∑ a ∈ Icc 1 (p / 2), (p : ℝ) / (2 * a) := by linarith
    _ = (p : ℝ) * ∑ a ∈ Icc 1 (p / 2), (a : ℝ)⁻¹ := by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ (p : ℝ) * Real.log p := mul_le_mul_of_nonneg_left hlog_sum hp_pos.le

private lemma norm_sum_range_stdAddChar_le_inv_sin {p a : ℕ} [NeZero p] (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 1) (L : ℕ) :
    ‖∑ k ∈ range L, ZMod.stdAddChar ((k : ZMod p) * (a : ZMod p))‖ ≤
      (Real.sin (Real.pi * a / p))⁻¹ := by
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha1
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hap : (a : ℝ) < p := by exact_mod_cast (by omega : a < p)
  have hsin_pos : 0 < Real.sin (Real.pi * a / p) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
    ((div_lt_iff₀ hp_pos).mpr (by nlinarith [Real.pi_pos]))
  have hpow : ∑ k ∈ range L, ZMod.stdAddChar ((k : ZMod p) * (a : ZMod p)) =
      ∑ k ∈ range L, (ZMod.stdAddChar (a : ZMod p)) ^ k :=
    Finset.sum_congr rfl fun k _ ↦ by rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
  have hea_ne : ZMod.stdAddChar (a : ZMod p) ≠ 1 := fun h1 ↦ by
    rw [← (ZMod.stdAddChar (N := p)).map_zero_eq_one] at h1
    have := Nat.le_of_dvd ha1 ((ZMod.natCast_eq_zero_iff a p).mp (ZMod.injective_stdAddChar h1))
    omega
  have hdenom : ‖ZMod.stdAddChar (a : ZMod p) - 1‖ = 2 * Real.sin (Real.pi * a / p) := by
    have hexp : ZMod.stdAddChar (a : ZMod p) =
        Complex.exp (Complex.I * ((2 * (Real.pi * a / p) : ℝ) : ℂ)) := by
      rw [← Int.cast_natCast a, ZMod.stdAddChar_coe]; congr 1; push_cast; ring
    rw [hexp, Complex.norm_exp_I_mul_ofReal_sub_one,
      show 2 * (Real.pi * ↑a / ↑p) / 2 = Real.pi * ↑a / ↑p by ring,
      Real.norm_of_nonneg (mul_pos zero_lt_two hsin_pos).le]
  have hnorm1 : ‖ZMod.stdAddChar (a : ZMod p)‖ = 1 := by rw [ZMod.stdAddChar_apply, Circle.norm_coe]
  rw [hpow, geom_sum_eq hea_ne, norm_div, hdenom]
  have hnum : ‖(ZMod.stdAddChar (a : ZMod p)) ^ L - 1‖ ≤ 2 :=
    (norm_sub_le _ _).trans_eq (by rw [norm_pow, hnorm1, one_pow, norm_one]; norm_num)
  exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by field_simp [hsin_pos.ne'])

private lemma injOn_arithProgression_zmod {p L : ℕ} [Fact p.Prime] (a : ZMod p) {d : ZMod p}
    (hd0 : d ≠ 0) (hLp : L < p) :
    Set.InjOn (fun k : ℕ ↦ a + (k : ZMod p) * d) (Finset.range L) := by
  intro k₁ hk₁ k₂ hk₂ heq
  simp only [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
  have hmul : ((k₁ : ZMod p) - (k₂ : ZMod p)) * d = 0 := by linear_combination heq
  have hk_eq : (k₁ : ZMod p) = (k₂ : ZMod p) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hd0)
  rw [← ZMod.val_natCast_of_lt (lt_trans hk₁ hLp), ← ZMod.val_natCast_of_lt (lt_trans hk₂ hLp),
    hk_eq]

private lemma isArithProgression_zmod_cases {p : ℕ} [Fact p.Prime] {I : Finset (ZMod p)}
    (hI : IsArithProgression I) :
    I = ∅ ∨ I = Finset.univ ∨ (∃ a : ZMod p, I = {a}) ∨
      ∃ a d : ZMod p, d ≠ 0 ∧ 2 ≤ I.card ∧ I.card < p ∧
        I = (Finset.range I.card).image (fun k : ℕ ↦ a + (k : ZMod p) * d) := by
  rcases hI with ⟨a, d, L, h⟩
  have hI_eq : I = (Finset.range L).image (fun k : ℕ ↦ a + (k : ZMod p) * d) := by
    ext x; rw [h, Finset.mem_image]; simp only [Finset.mem_range, nsmul_eq_mul]
    exact ⟨fun ⟨k, hk, hxk⟩ ↦ ⟨k, hk, hxk.symm⟩, fun ⟨k, hk, hxk⟩ ↦ ⟨k, hk, hxk.symm⟩⟩
  rcases eq_or_ne L 0 with rfl | hL0
  · left; simp [hI_eq]
  rcases eq_or_ne d 0 with rfl | hd0
  · right; right; left; refine ⟨a, ext fun x ↦ ?_⟩
    rw [hI_eq, Finset.mem_image, Finset.mem_singleton]
    simp only [Finset.mem_range, mul_zero, add_zero]
    exact ⟨fun ⟨_, _, hxk⟩ ↦ hxk.symm, fun hxa ↦ ⟨0, Nat.pos_of_ne_zero hL0, hxa.symm⟩⟩
  rcases le_or_gt p L with hpL | hLp
  · right; left; ext x
    simp only [Finset.mem_univ, iff_true, hI_eq, Finset.mem_image, Finset.mem_range]
    let m : ZMod p := (x - a) * d⁻¹
    refine ⟨m.val, lt_of_lt_of_le m.val_lt hpL, ?_⟩
    rw [ZMod.natCast_zmod_val m, mul_assoc, inv_mul_cancel₀ hd0, mul_one, add_sub_cancel]
  · have hcard : I.card = L := by
      rw [hI_eq, Finset.card_image_of_injOn (injOn_arithProgression_zmod a hd0 hLp),
        Finset.card_range]
    rcases eq_or_ne L 1 with rfl | hL1
    · right; right; left; exact ⟨a, by simp [hI_eq]⟩
    · right; right; right; exact ⟨a, d, hd0, by omega, hcard ▸ hLp, hcard ▸ hI_eq⟩

/-- **Sharp Nonzero-Frequency Discrete Fourier `L¹` Bound (`≤ p log p`):**
For every odd prime `p ≥ 3` and every finite arithmetic progression `I ⊆ ZMod p`,
`∑_{ξ ≠ 0} ‖∑_{x ∈ I} e(ξ x / p)‖ ≤ p * Real.log p`. -/
theorem sum_norm_indicatorFourierSum_erase_zero_le {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {I : Finset (ZMod p)} (hI : IsArithProgression I) :
    ∑ ξ ∈ Finset.univ.erase (0 : ZMod p), ‖indicatorFourierSum I ξ‖ ≤ (p : ℝ) * Real.log p := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hlog1 : 1 ≤ Real.log p := by
    have h3p : (3 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr hp3
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by linarith))
  have hnorm1 : ∀ x : ZMod p, ‖ZMod.stdAddChar x‖ = 1 := fun x ↦ by
    rw [ZMod.stdAddChar_apply, Circle.norm_coe]
  rcases isArithProgression_zmod_cases hI with rfl | rfl | ⟨a, rfl⟩ | ⟨a, d, hd0, _, hcp, hI_eq⟩
  · simp only [indicatorFourierSum_empty, norm_zero, Finset.sum_const_zero]; positivity
  · have h0 : ∑ ξ ∈ Finset.univ.erase (0 : ZMod p),
        ‖indicatorFourierSum (Finset.univ : Finset (ZMod p)) ξ‖ = 0 :=
      Finset.sum_eq_zero fun ξ hξ ↦ by
        simp [indicatorFourierSum_univ, Finset.ne_of_mem_erase hξ]
    rw [h0]; positivity
  · simp only [indicatorFourierSum_singleton, hnorm1, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card, nsmul_eq_mul,
      mul_one]
    have hle : ((p - 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast Nat.sub_le p 1
    nlinarith
  · have hinj := injOn_arithProgression_zmod a hd0 hcp
    have hne0_pt : ∀ ξ : ZMod p, ξ ≠ 0 →
        ‖indicatorFourierSum I ξ‖ ≤ (Real.sin (Real.pi * (ξ * d).val / p))⁻¹ := fun ξ hξ ↦ by
      nth_rw 1 [hI_eq]
      rw [indicatorFourierSum, Finset.sum_image hinj]
      have hfact : ∑ k ∈ range I.card, ZMod.stdAddChar (ξ * (a + (k : ZMod p) * d)) =
          ZMod.stdAddChar (ξ * a) *
            ∑ k ∈ range I.card, ZMod.stdAddChar ((k : ZMod p) * ((ξ * d).val : ZMod p)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [ZMod.natCast_zmod_val, ← AddChar.map_add_eq_mul]; congr 1; ring
      rw [hfact, norm_mul, hnorm1, one_mul]
      have hval_pos : 1 ≤ (ξ * d).val :=
        Nat.one_le_iff_ne_zero.mpr ((ZMod.val_ne_zero (ξ * d)).mpr (mul_ne_zero hξ hd0))
      exact norm_sum_range_stdAddChar_le_inv_sin hval_pos (by have := (ξ * d).val_lt; omega) I.card
    calc ∑ ξ ∈ Finset.univ.erase (0 : ZMod p), ‖indicatorFourierSum I ξ‖
        ≤ ∑ ξ ∈ Finset.univ.erase (0 : ZMod p), (Real.sin (Real.pi * (ξ * d).val / p))⁻¹ :=
          Finset.sum_le_sum fun ξ hξ ↦ hne0_pt ξ (Finset.ne_of_mem_erase hξ)
      _ = ∑ m ∈ Icc 1 (p - 1), (Real.sin (Real.pi * m / p))⁻¹ :=
          Finset.sum_nbij (fun ξ ↦ (ξ * d).val)
            (fun ξ hξ ↦ mem_Icc.mpr
              ⟨ZMod.val_pos.mpr (mul_ne_zero (Finset.ne_of_mem_erase hξ) hd0),
                by have := (ξ * d).val_lt; omega⟩)
            (fun _ _ _ _ heq ↦ mul_right_cancel₀ hd0 (ZMod.val_injective p heq))
            (fun m hm ↦ by
              simp only [mem_coe, mem_Icc] at hm
              refine ⟨(m : ZMod p) * d⁻¹,
                Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun h0 ↦ ?_, mem_univ _⟩), ?_⟩
              · have hm0 := (mul_eq_zero.mp h0).resolve_right (inv_ne_zero hd0)
                have := ZMod.val_natCast_of_lt (by omega : m < p)
                rw [hm0, ZMod.val_zero] at this; omega
              · dsimp; rw [mul_assoc, inv_mul_cancel₀ hd0, mul_one]
                exact ZMod.val_natCast_of_lt (by omega))
            (fun _ _ ↦ rfl)
      _ ≤ (p : ℝ) * Real.log p := sum_Icc_inv_sin_le_mul_log hp hp3

/-- **Discrete Fourier `L¹` Bound for Arithmetic Progressions on `ZMod p` (`≤ 3 p log p`):** -/
theorem sum_norm_indicatorFourierSum_le {p : ℕ} [Fact p.Prime] {I : Finset (ZMod p)}
    (hI : IsArithProgression I) :
    ∑ ξ : ZMod p, ‖indicatorFourierSum I ξ‖ ≤ 3 * (p : ℝ) * Real.log p := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hlog3 : 1 ≤ 3 * Real.log p := by
    have h1 : 1 ≤ Real.log ((2 : ℝ) ^ (3 : ℕ)) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by norm_num))
    rw [Real.log_pow, Nat.cast_ofNat] at h1
    linarith [Real.log_le_log two_pos (by exact_mod_cast hp.two_le : (2 : ℝ) ≤ p)]
  rcases hp.eq_two_or_odd with rfl | hodd
  · have hnorm1 : ∀ x : ZMod 2, ‖ZMod.stdAddChar x‖ = 1 := fun x ↦ by
      rw [ZMod.stdAddChar_apply, Circle.norm_coe]
    rcases isArithProgression_zmod_cases hI with rfl | rfl | ⟨a, rfl⟩ | ⟨_, _, _, h2, hlt, _⟩
    · simp only [indicatorFourierSum_empty, norm_zero, Finset.sum_const_zero]; nlinarith
    · simp only [indicatorFourierSum_univ]
      rw [Finset.sum_eq_single 0 (fun b _ hb ↦ by simp [hb]) (by simp)]
      norm_num at hlog3 ⊢; linarith
    · simp only [indicatorFourierSum_singleton, hnorm1, Finset.sum_const, Finset.card_univ,
        ZMod.card, nsmul_eq_mul, mul_one]
      norm_num at hlog3 ⊢; linarith
    · omega
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hlog1 : 1 ≤ Real.log p := by
      have h3p : (3 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr hp3
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by linarith))
    have h0 : ‖indicatorFourierSum I 0‖ ≤ (p : ℝ) * Real.log p := by
      rw [indicatorFourierSum_zero, Complex.norm_natCast]
      have hcard : I.card ≤ p := (Finset.card_le_univ I).trans_eq (ZMod.card p)
      have hc : (I.card : ℝ) ≤ p := Nat.cast_le.mpr hcard
      nlinarith
    have hne := sum_norm_indicatorFourierSum_erase_zero_le hp3 hI
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
    nlinarith

/-- Exact 1D discrete Fourier inversion on `I ⊆ ZMod p`. -/
theorem fourier_sum_subset_eq {p : ℕ} [Fact p.Prime] {f : ZMod p → ℂ} (I : Finset (ZMod p)) :
    (p : ℂ) * ∑ x ∈ I, f x =
      ∑ ξ : ZMod p, indicatorFourierSum I (-ξ) *
        ∑ x : ZMod p, f x * (ZMod.stdAddChar (ξ * x) : ℂ) := by
  have h1d : ∀ x : ZMod p,
      (∑ ξ : ZMod p, indicatorFourierSum I (-ξ) * (ZMod.stdAddChar (ξ * x) : ℂ)) =
        if x ∈ I then (p : ℂ) else 0 := fun x ↦ by
    simp_rw [indicatorFourierSum, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ u ∈ I,
        (∑ ξ : ZMod p, (ZMod.stdAddChar (-ξ * u) : ℂ) * (ZMod.stdAddChar (ξ * x) : ℂ)) =
          if u = x then (p : ℂ) else 0 := fun u _ ↦ by
      have hchar : ∀ ξ : ZMod p,
          (ZMod.stdAddChar (-ξ * u) : ℂ) * (ZMod.stdAddChar (ξ * x) : ℂ) =
            (ZMod.stdAddChar (ξ * (x - u)) : ℂ) := fun ξ ↦ by
        rw [← AddChar.map_add_eq_mul]; congr 1; ring
      simp_rw [hchar, sum_stdAddChar_mul_right, sub_eq_zero, eq_comm]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
  calc (p : ℂ) * ∑ x ∈ I, f x
      = ∑ x ∈ I, (p : ℂ) * f x := Finset.mul_sum _ _ _
    _ = ∑ x : ZMod p, (if x ∈ I then (p : ℂ) else 0) * f x := by
          simp only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    _ = ∑ x : ZMod p,
          (∑ ξ : ZMod p, indicatorFourierSum I (-ξ) * (ZMod.stdAddChar (ξ * x) : ℂ)) * f x :=
          Finset.sum_congr rfl fun x _ ↦ by rw [h1d x]
    _ = ∑ ξ : ZMod p, indicatorFourierSum I (-ξ) *
          ∑ x : ZMod p, f x * (ZMod.stdAddChar (ξ * x) : ℂ) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ξ _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ ↦ by ring

/-- **Sharp 1D Pólya–Vinogradov Deviation Bound:**
If all nonzero-frequency Fourier transforms satisfy `‖f̂(ξ)‖ ≤ A₁`, then for every arithmetic
progression `I ⊆ ZMod p` (`p ≥ 3` prime):
`‖∑_{x ∈ I} f(x) - (|I| / p) * ∑_{x} f(x)‖ ≤ A₁ * Real.log p`. -/
theorem norm_sum_arithProgression_sub_avg_le {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (f : ZMod p → ℂ) {I : Finset (ZMod p)} (hI : IsArithProgression I)
    {A₁ : ℝ} (hA₁ : 0 ≤ A₁)
    (hFour : ∀ ξ : ZMod p, ξ ≠ 0 →
      ‖∑ x : ZMod p, f x * (ZMod.stdAddChar (ξ * x) : ℂ)‖ ≤ A₁) :
    ‖(∑ x ∈ I, f x) - ((I.card : ℂ) / (p : ℂ)) * ∑ x : ZMod p, f x‖ ≤ A₁ * Real.log p := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hrew : (p : ℂ) * ((∑ x ∈ I, f x) - ((I.card : ℂ) / (p : ℂ)) * ∑ x : ZMod p, f x) =
      ∑ ξ ∈ Finset.univ.erase (0 : ZMod p),
        indicatorFourierSum I (-ξ) * ∑ x : ZMod p, f x * (ZMod.stdAddChar (ξ * x) : ℂ) := by
    rw [mul_sub, fourier_sum_subset_eq I,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
    simp only [neg_zero, indicatorFourierSum_zero, zero_mul, AddChar.map_zero_eq_one, mul_one]
    have hcancel : (p : ℂ) * ((I.card : ℂ) / (p : ℂ) * ∑ x : ZMod p, f x) =
        (I.card : ℂ) * ∑ x : ZMod p, f x := by field_simp [hp_ne]
    rw [hcancel, add_sub_cancel_left]
  have hmul : (p : ℝ) * ‖(∑ x ∈ I, f x) - ((I.card : ℂ) / (p : ℂ)) * ∑ x : ZMod p, f x‖ ≤
      (p : ℝ) * (A₁ * Real.log p) := by
    rw [show (p : ℝ) * ‖(∑ x ∈ I, f x) - ((I.card : ℂ) / (p : ℂ)) * ∑ x : ZMod p, f x‖ =
        ‖(p : ℂ) * ((∑ x ∈ I, f x) - ((I.card : ℂ) / (p : ℂ)) * ∑ x : ZMod p, f x)‖ by
        rw [norm_mul, Complex.norm_natCast], hrew]
    calc ‖∑ ξ ∈ Finset.univ.erase (0 : ZMod p),
            indicatorFourierSum I (-ξ) * ∑ x : ZMod p, f x * (ZMod.stdAddChar (ξ * x) : ℂ)‖
        ≤ ∑ ξ ∈ Finset.univ.erase (0 : ZMod p),
            ‖indicatorFourierSum I (-ξ)‖ * ‖∑ x : ZMod p, f x * (ZMod.stdAddChar (ξ * x) : ℂ)‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun ξ _ ↦ (norm_mul _ _).le)
      _ ≤ ∑ ξ ∈ Finset.univ.erase (0 : ZMod p), ‖indicatorFourierSum I (-ξ)‖ * A₁ :=
          Finset.sum_le_sum fun ξ hξ ↦
            mul_le_mul_of_nonneg_left (hFour ξ (Finset.ne_of_mem_erase hξ)) (norm_nonneg _)
      _ = (∑ ξ ∈ Finset.univ.erase (0 : ZMod p), ‖indicatorFourierSum I (-ξ)‖) * A₁ :=
          (Finset.sum_mul _ _ _).symm
      _ = (∑ ξ ∈ Finset.univ.erase (0 : ZMod p), ‖indicatorFourierSum I ξ‖) * A₁ := by
          congr 1
          refine Finset.sum_nbij (fun ξ ↦ -ξ)
            (fun ξ hξ ↦ Finset.mem_erase.mpr ⟨neg_ne_zero.mpr (Finset.ne_of_mem_erase hξ),
              Finset.mem_univ _⟩)
            (fun _ _ _ _ h ↦ neg_injective h)
            (fun η hη ↦ ⟨-η, Finset.mem_coe.mpr (Finset.mem_erase.mpr
              ⟨neg_ne_zero.mpr (Finset.ne_of_mem_erase (Finset.mem_coe.mp hη)),
                Finset.mem_univ _⟩), neg_neg η⟩)
            (fun _ _ ↦ rfl)
      _ ≤ ((p : ℝ) * Real.log p) * A₁ :=
          mul_le_mul_of_nonneg_right (sum_norm_indicatorFourierSum_erase_zero_le hp3 hI) hA₁
      _ = (p : ℝ) * (A₁ * Real.log p) := by ring
  exact le_of_mul_le_mul_left hmul hp_pos

/-- **Sharp 1D Pólya–Vinogradov Completion Bound (`≤ A₀ + A₁ * log p`):** -/
theorem norm_sum_arithProgression_le_of_fourier_bounds {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (f : ZMod p → ℂ) {I : Finset (ZMod p)} (hI : IsArithProgression I)
    {A₀ A₁ : ℝ} (hA₁ : 0 ≤ A₁)
    (hZero : ‖∑ x : ZMod p, f x‖ ≤ A₀)
    (hFour : ∀ ξ : ZMod p, ξ ≠ 0 →
      ‖∑ x : ZMod p, f x * (ZMod.stdAddChar (ξ * x) : ℂ)‖ ≤ A₁) :
    ‖∑ x ∈ I, f x‖ ≤ A₀ + A₁ * Real.log p := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hdev := norm_sum_arithProgression_sub_avg_le hp3 f hI hA₁ hFour
  have havg : ‖((I.card : ℂ) / (p : ℂ)) * ∑ x : ZMod p, f x‖ ≤ A₀ := by
    rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    have hcard : (I.card : ℝ) ≤ p := Nat.cast_le.mpr ((Finset.card_le_univ I).trans_eq (ZMod.card p))
    have hdiv : (I.card : ℝ) / (p : ℝ) ≤ 1 := (div_le_one hp_pos).mpr hcard
    calc (I.card : ℝ) / (p : ℝ) * ‖∑ x : ZMod p, f x‖
        ≤ 1 * ‖∑ x : ZMod p, f x‖ := mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)
      _ = ‖∑ x : ZMod p, f x‖ := one_mul _
      _ ≤ A₀ := hZero
  have htri : ‖∑ x ∈ I, f x‖ ≤
      ‖(∑ x ∈ I, f x) - ((I.card : ℂ) / (p : ℂ)) * ∑ x : ZMod p, f x‖ +
      ‖((I.card : ℂ) / (p : ℂ)) * ∑ x : ZMod p, f x‖ := by
    simpa [sub_add_cancel] using norm_add_le
      ((∑ x ∈ I, f x) - ((I.card : ℂ) / (p : ℂ)) * ∑ x : ZMod p, f x)
      (((I.card : ℂ) / (p : ℂ)) * ∑ x : ZMod p, f x)
  linarith

private lemma card_filter_mem_prod_eq_fourier {p : ℕ} [NeZero p]
    (S : Finset (ZMod p × ZMod p)) (I₁ I₂ : Finset (ZMod p)) :
    ((S.filter (fun z ↦ z.1 ∈ I₁ ∧ z.2 ∈ I₂)).card : ℂ) =
      ((p : ℂ) ^ 2)⁻¹ * ∑ r : ZMod p × ZMod p,
        indicatorFourierSum I₁ (-r.1) * indicatorFourierSum I₂ (-r.2) *
          ∑ z ∈ S, ZMod.stdAddChar (r.1 * z.1 + r.2 * z.2) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have h1d (I : Finset (ZMod p)) (x : ZMod p) :
      (∑ ξ : ZMod p, indicatorFourierSum I (-ξ) * ZMod.stdAddChar (ξ * x)) =
        if x ∈ I then (p : ℂ) else 0 := by
    simp_rw [indicatorFourierSum, Finset.sum_mul]; rw [Finset.sum_comm]
    have hinner : ∀ u ∈ I, (∑ ξ : ZMod p, ZMod.stdAddChar (-ξ * u) * ZMod.stdAddChar (ξ * x)) =
        if u = x then (p : ℂ) else 0 := fun u _ ↦ by
      have hchar : ∀ ξ : ZMod p, ZMod.stdAddChar (-ξ * u) * ZMod.stdAddChar (ξ * x) =
          ZMod.stdAddChar (ξ * (x - u)) := fun ξ ↦ by
        rw [← AddChar.map_add_eq_mul]; congr 1; ring
      simp_rw [hchar, sum_stdAddChar_mul_right, sub_eq_zero, eq_comm]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
  have hsum : (∑ r : ZMod p × ZMod p, indicatorFourierSum I₁ (-r.1) *
        indicatorFourierSum I₂ (-r.2) * ∑ z ∈ S, ZMod.stdAddChar (r.1 * z.1 + r.2 * z.2)) =
      (p : ℂ) ^ 2 * ((S.filter (fun z ↦ z.1 ∈ I₁ ∧ z.2 ∈ I₂)).card : ℂ) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    have hterm : ∀ z ∈ S, (∑ r : ZMod p × ZMod p, indicatorFourierSum I₁ (-r.1) *
          indicatorFourierSum I₂ (-r.2) * ZMod.stdAddChar (r.1 * z.1 + r.2 * z.2)) =
        if z.1 ∈ I₁ ∧ z.2 ∈ I₂ then (p : ℂ) ^ 2 else 0 := fun z _ ↦ by
      rw [Fintype.sum_prod_type]
      have hprod (r₁ r₂ : ZMod p) :
          indicatorFourierSum I₁ (-r₁) * indicatorFourierSum I₂ (-r₂) *
            ZMod.stdAddChar (r₁ * z.1 + r₂ * z.2) =
          (indicatorFourierSum I₁ (-r₁) * ZMod.stdAddChar (r₁ * z.1)) *
            (indicatorFourierSum I₂ (-r₂) * ZMod.stdAddChar (r₂ * z.2)) := by
        rw [AddChar.map_add_eq_mul]; ring
      simp_rw [hprod, ← Finset.mul_sum, ← Finset.sum_mul, h1d]
      by_cases h1 : z.1 ∈ I₁ <;> by_cases h2 : z.2 ∈ I₂ <;> simp [h1, h2, sq]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hsum, inv_mul_cancel_left₀ (pow_ne_zero 2 hp0)]

/-- **Two-Dimensional Arithmetic-Progression Fourier Discrepancy Bound:** -/
theorem abs_card_mem_prod_sub_le_nine_mul_sq_log {p : ℕ} [Fact p.Prime]
    (S : Finset (ZMod p × ZMod p)) {I₁ I₂ : Finset (ZMod p)}
    (hI₁ : IsArithProgression I₁) (hI₂ : IsArithProgression I₂) {B : ℝ}
    (hB : ∀ r : ZMod p × ZMod p, r ≠ (0, 0) →
      ‖∑ z ∈ S, ZMod.stdAddChar (r.1 * z.1 + r.2 * z.2)‖ ≤ B) :
    |((S.filter (fun z ↦ z.1 ∈ I₁ ∧ z.2 ∈ I₂)).card : ℝ) -
        ((I₁.card : ℝ) * (I₂.card : ℝ) / (p : ℝ) ^ 2) * (S.card : ℝ)| ≤
      9 * B * (Real.log p) ^ 2 := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hB_nn : 0 ≤ B :=
    (norm_nonneg _).trans (hB (1, 0) fun h ↦ one_ne_zero (Prod.mk.inj h).1)
  set Δ : ℝ := ((S.filter (fun z ↦ z.1 ∈ I₁ ∧ z.2 ∈ I₂)).card : ℝ) -
    ((I₁.card : ℝ) * (I₂.card : ℝ) / (p : ℝ) ^ 2) * (S.card : ℝ)
  have hdiff_c : (Δ : ℂ) = ((p : ℂ) ^ 2)⁻¹ * ∑ r ∈ Finset.univ.erase (0, 0),
      indicatorFourierSum I₁ (-r.1) * indicatorFourierSum I₂ (-r.2) *
        ∑ z ∈ S, ZMod.stdAddChar (r.1 * z.1 + r.2 * z.2) := by
    dsimp only [Δ]; push_cast
    rw [card_filter_mem_prod_eq_fourier S I₁ I₂,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ ((0, 0) : ZMod p × ZMod p))]
    simp only [neg_zero, indicatorFourierSum_zero, zero_mul, add_zero, AddChar.map_zero_eq_one,
      Finset.sum_const, nsmul_eq_mul, mul_one]; ring
  have hl1 (I : Finset (ZMod p)) (hI : IsArithProgression I) :
      ∑ ξ : ZMod p, ‖indicatorFourierSum I (-ξ)‖ ≤ 3 * (p : ℝ) * Real.log p :=
    (Equiv.sum_comp (Equiv.neg (ZMod p)) (fun ξ ↦ ‖indicatorFourierSum I ξ‖)).trans_le
      (sum_norm_indicatorFourierSum_le hI)
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff_c, norm_mul, norm_inv, norm_pow,
    Complex.norm_natCast]
  have hsum_le : ‖∑ r ∈ Finset.univ.erase (0, 0),
        indicatorFourierSum I₁ (-r.1) * indicatorFourierSum I₂ (-r.2) *
          ∑ z ∈ S, ZMod.stdAddChar (r.1 * z.1 + r.2 * z.2)‖ ≤
      B * (3 * (p : ℝ) * Real.log p) * (3 * (p : ℝ) * Real.log p) := by
    calc ‖∑ r ∈ Finset.univ.erase (0, 0),
          indicatorFourierSum I₁ (-r.1) * indicatorFourierSum I₂ (-r.2) *
            ∑ z ∈ S, ZMod.stdAddChar (r.1 * z.1 + r.2 * z.2)‖
        ≤ ∑ r ∈ Finset.univ.erase (0, 0),
            ‖indicatorFourierSum I₁ (-r.1)‖ * ‖indicatorFourierSum I₂ (-r.2)‖ * B :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr ↦ by
            rw [norm_mul, norm_mul]
            exact mul_le_mul_of_nonneg_left (hB r (Finset.ne_of_mem_erase hr)) (by positivity))
      _ ≤ ∑ r : ZMod p × ZMod p,
            ‖indicatorFourierSum I₁ (-r.1)‖ * ‖indicatorFourierSum I₂ (-r.2)‖ * B :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ by positivity
      _ = B * (∑ r₁ : ZMod p, ‖indicatorFourierSum I₁ (-r₁)‖) *
            (∑ r₂ : ZMod p, ‖indicatorFourierSum I₂ (-r₂)‖) := by
          rw [Fintype.sum_prod_type]; simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
          ring
      _ ≤ B * (3 * (p : ℝ) * Real.log p) * (3 * (p : ℝ) * Real.log p) := by
          have h1_nn : 0 ≤ ∑ r₁ : ZMod p, ‖indicatorFourierSum I₁ (-r₁)‖ :=
            Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
          have h2_nn : 0 ≤ ∑ r₂ : ZMod p, ‖indicatorFourierSum I₂ (-r₂)‖ :=
            Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hl1 I₁ hI₁) hB_nn) (hl1 I₂ hI₂) h2_nn
            (mul_nonneg hB_nn (h1_nn.trans (hl1 I₁ hI₁)))
  exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq
    (by field_simp [hp_pos.ne']; ring)

end IndicatorFourier

end ProgressionFourier

/-! ## Section 2: Hasse Derivatives, Taylor Multiplicity, Radical Clearing, & Trace Jets -/

section HasseStepanovCore

/-- Taylor root-multiplicity criterion: if all Hasse derivatives of order `< M` vanish at `a`,
then `(X - C a) ^ M ∣ W`. -/
theorem X_sub_C_pow_dvd_of_forall_hasseDeriv_eval_eq_zero {R : Type*} [CommRing R]
    {W : R[X]} {a : R} {M : ℕ}
    (h : ∀ k < M, (hasseDeriv k W).eval a = 0) :
    (X - C a) ^ M ∣ W := by
  have hXdvd : X ^ M ∣ taylor a W := by
    rw [X_pow_dvd_iff]
    intro k hk
    rw [taylor_coeff]
    exact h k hk
  rcases hXdvd with ⟨Q, hQ⟩
  refine ⟨Q.comp (X - C a), ?_⟩
  have hcomp := congrArg (fun P : R[X] ↦ P.comp (X - C a)) hQ
  rw [taylor_apply, comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X,
    mul_comp, X_pow_comp] at hcomp
  exact hcomp

/-- Over an integral domain `R`, if `W ≠ 0` and `(X - C x)^M ∣ W` for all `x ∈ S`,
then `M * S.card ≤ W.natDegree`. -/
theorem card_mul_le_natDegree_of_forall_X_sub_C_pow_dvd {R : Type*} [CommRing R] [IsDomain R]
    {W : R[X]} (hW : W ≠ 0) {M : ℕ} {S : Finset R}
    (hdvd : ∀ x ∈ S, (X - C x) ^ M ∣ W) : M * S.card ≤ W.natDegree := by
  classical
  rcases eq_or_ne M 0 with rfl | hM
  · simp
  · have hsub : S ⊆ W.roots.toFinset := fun x hx ↦ by
      rw [Multiset.mem_toFinset, mem_roots hW, ← dvd_iff_isRoot]
      exact (dvd_pow_self _ hM).trans (hdvd x hx)
    calc M * S.card = ∑ _ ∈ S, M := by simp [mul_comm]
      _ ≤ ∑ x ∈ S, W.roots.count x := Finset.sum_le_sum fun x hx ↦ by
          rw [count_roots, le_rootMultiplicity_iff hW]; exact hdvd x hx
      _ ≤ ∑ x ∈ W.roots.toFinset, W.roots.count x :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
      _ = W.roots.card := Multiset.toFinset_sum_count_eq _
      _ ≤ W.natDegree := card_roots' W

private lemma dvd_choose_mul_pow_of_lt {p : ℕ} (hp : p.Prime) :
    ∀ (s i k : ℕ), 1 ≤ k → k < p ^ s → p ∣ (i * p ^ s).choose k
  | 0, _, k, hk1, hk2 => by simp only [pow_zero] at hk2; omega
  | s + 1, i, k, hk1, hk2 => by
    have : Fact p.Prime := ⟨hp⟩
    have hmod := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (n := i * p ^ (s + 1)) (k := k) (p := p)
    have hmul : i * p ^ (s + 1) = i * p ^ s * p := by rw [pow_succ, ← mul_assoc]
    have hrem : i * p ^ (s + 1) % p = 0 := by rw [hmul, Nat.mul_mod_left]
    have hdiv : i * p ^ (s + 1) / p = i * p ^ s := by rw [hmul, Nat.mul_div_cancel _ hp.pos]
    rw [hrem, hdiv] at hmod
    rw [← Nat.modEq_zero_iff_dvd]
    refine hmod.trans ?_
    rw [Nat.modEq_zero_iff_dvd]
    by_cases hkp : k % p = 0
    · rw [hkp, Nat.choose_zero_right, one_mul]
      have hk_div_pos : 1 ≤ k / p := by
        obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero hkp
        rw [Nat.mul_div_cancel_left _ hp.pos]
        rcases eq_or_ne m 0 with rfl | hm <;> omega
      exact dvd_choose_mul_pow_of_lt hp s i (k / p) hk_div_pos
        (by rw [Nat.div_lt_iff_lt_mul hp.pos, ← pow_succ]; exact hk2)
    · rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hkp), zero_mul]; exact dvd_zero p

/-- Over a finite field `F` of cardinality `q = |F|`, `hasseDeriv k (g.comp (X ^ q)) = 0` for
`1 ≤ k < q`. -/
theorem hasseDeriv_comp_X_pow_card {F : Type*} [Field F] [Fintype F] (g : F[X]) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k < Fintype.card F) :
    hasseDeriv k (g.comp (X ^ Fintype.card F)) = 0 := by
  induction g using Polynomial.induction_on' with
  | add g₁ g₂ ih₁ ih₂ => rw [add_comp, map_add, ih₁, ih₂, add_zero]
  | monomial i a =>
    rw [monomial_comp, ← pow_mul, mul_comm (Fintype.card F) i, ← smul_eq_C_mul, map_smul]
    set p := ringChar F
    have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
    obtain ⟨s, _, hs⟩ := FiniteField.card F p
    rw [hs] at hk2 ⊢
    rw [← monomial_one_right_eq_X_pow, hasseDeriv_monomial]
    have hdvd : p ∣ (i * p ^ (s : ℕ)).choose k :=
      dvd_choose_mul_pow_of_lt Fact.out (s : ℕ) i k hk1 hk2
    have hcast : (((i * p ^ (s : ℕ)).choose k : ℕ) : F) = 0 :=
      (CharP.cast_eq_zero_iff F p _).mpr hdvd
    rw [hcast, zero_mul, monomial_zero_right, smul_zero]

/-- Frobenius Leibniz rule: for `k < |F|`, `∂^{(k)}(g(X^q) h) = g(X^q) ∂^{(k)}(h)`. -/
theorem hasseDeriv_comp_X_pow_card_mul {F : Type*} [Field F] [Fintype F] (g h : F[X]) {k : ℕ}
    (hk2 : k < Fintype.card F) :
    hasseDeriv k (g.comp (X ^ Fintype.card F) * h) =
      g.comp (X ^ Fintype.card F) * hasseDeriv k h := by
  rw [hasseDeriv_mul, Finset.sum_eq_single (0, k)]
  · simp
  · intro ij hij hne
    rw [Finset.mem_antidiagonal] at hij
    have hij1 : 1 ≤ ij.1 := by
      rcases eq_or_ne ij.1 0 with h0 | h0 <;> [exact (hne (Prod.ext h0 (by omega))).elim; omega]
    rw [hasseDeriv_comp_X_pow_card g hij1 (by omega), zero_mul]
  · exact fun hnot ↦ (hnot (Finset.mem_antidiagonal.mpr (zero_add k))).elim

/-- Radical-clearing Hasse derivative factorization: for `k ≤ E`, there exists `A` with
`deg A ≤ k * deg f` such that `∂^{(k)}(f ^ E) = f ^ (E - k) * A`. -/
theorem exists_hasseDeriv_pow_eq {S : Type*} [CommSemiring S] (f : S[X]) :
    ∀ (E k : ℕ), k ≤ E →
      ∃ A : S[X], A.natDegree ≤ k * f.natDegree ∧ hasseDeriv k (f ^ E) = f ^ (E - k) * A
  | 0, k, hk => by
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    exact ⟨1, by simp, by simp⟩
  | E + 1, k, hk => by
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact ⟨hasseDeriv (E + 1) (f ^ (E + 1)),
        (natDegree_hasseDeriv_le _ _).trans ((Nat.sub_le _ _).trans natDegree_pow_le), by simp⟩
    · have hterm : ∀ ij : ℕ × ℕ, ∃ C_ij : S[X], ij ∈ Finset.antidiagonal k →
          C_ij.natDegree ≤ k * f.natDegree ∧
            hasseDeriv ij.1 (f ^ E) * hasseDeriv ij.2 f = f ^ (E + 1 - k) * C_ij := fun ij ↦ by
        by_cases hij : ij ∈ Finset.antidiagonal k
        · rw [Finset.mem_antidiagonal] at hij
          obtain ⟨A₁, hA₁deg, hA₁eq⟩ := exists_hasseDeriv_pow_eq f E ij.1 (by omega)
          rcases eq_or_ne ij.2 0 with h2 | h2
          · obtain rfl : ij.1 = k := by omega
            refine ⟨A₁, fun _ ↦ ⟨hA₁deg, ?_⟩⟩
            rw [h2, hasseDeriv_zero', hA₁eq]
            have hexp : E + 1 - ij.1 = (E - ij.1) + 1 := by omega
            rw [hexp, pow_succ]; ring
          · refine ⟨f ^ (ij.2 - 1) * A₁ * hasseDeriv ij.2 f, fun _ ↦ ⟨?_, ?_⟩⟩
            · refine natDegree_mul_le.trans
                ((add_le_add natDegree_mul_le (natDegree_hasseDeriv_le f ij.2)).trans ?_)
              have hpow : (f ^ (ij.2 - 1)).natDegree ≤ (ij.2 - 1) * f.natDegree := natDegree_pow_le
              have hsub : f.natDegree - ij.2 ≤ f.natDegree := Nat.sub_le _ _
              have hsum : (ij.2 - 1) * f.natDegree + ij.1 * f.natDegree + f.natDegree =
                  k * f.natDegree := by
                calc (ij.2 - 1) * f.natDegree + ij.1 * f.natDegree + f.natDegree
                    = (ij.1 + (ij.2 - 1 + 1)) * f.natDegree := by ring
                  _ = k * f.natDegree := by congr 1; omega
              omega
            · rw [hA₁eq]
              have hexp : E - ij.1 = (E + 1 - k) + (ij.2 - 1) := by omega
              rw [hexp, pow_add]; ring
        · exact ⟨0, fun h ↦ (hij h).elim⟩
      choose C_fn hC using hterm
      refine ⟨∑ ij ∈ Finset.antidiagonal k, C_fn ij, (natDegree_sum_le _ _).trans ?_, ?_⟩
      · rw [Finset.fold_max_le]
        exact ⟨Nat.zero_le _, fun ij hij ↦ (hC ij hij).1⟩
      · rw [pow_succ, hasseDeriv_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun ij hij ↦ (hC ij hij).2

/-- `f ^ k * ∂^{(k)}(f ^ E) = f ^ E * B` with `deg B ≤ k * deg f` whenever `k ≤ E`. -/
theorem exists_mul_hasseDeriv_pow_eq {S : Type*} [CommSemiring S] (f : S[X]) {E k : ℕ}
    (hk : k ≤ E) :
    ∃ B : S[X], B.natDegree ≤ k * f.natDegree ∧ f ^ k * hasseDeriv k (f ^ E) = f ^ E * B := by
  obtain ⟨A, hAdeg, hAeq⟩ := exists_hasseDeriv_pow_eq f E k hk
  refine ⟨A, hAdeg, ?_⟩
  rw [hAeq, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hk]

/-- Over a finite field `F`, `f ^ |F| = f.comp (X ^ |F|)`. -/
theorem pow_card_eq_comp_X_pow_card {F : Type*} [Field F] [Fintype F] (f : F[X]) :
    f ^ Fintype.card F = f.comp (X ^ Fintype.card F) := by
  set p := ringChar F
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  obtain ⟨s, _, hs⟩ := FiniteField.card F p
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ => rw [hs, add_pow_char_pow, ← hs, ih₁, ih₂, add_comp]
  | monomial i a =>
    rw [monomial_comp, ← C_mul_X_pow_eq_monomial, mul_pow, ← C_pow, FiniteField.pow_card,
      ← pow_mul, mul_comm i (Fintype.card F), pow_mul]

/-- The Frobenius trace polynomial `Z(X) = ∑_{i < m} C b * X ^ (p ^ i)` in `E[X]`. -/
noncomputable def frobTracePoly {E : Type*} [CommRing E] (p m : ℕ) (b : E) : E[X] :=
  ∑ i ∈ range m, C b * X ^ (p ^ i)

/-- Every positive-order Hasse derivative of `frobTracePoly p m b` in characteristic `p` is a
constant polynomial! -/
theorem exists_hasseDeriv_frobTracePoly_eq_C {E : Type*} [Field E] {p : ℕ} [hp : Fact p.Prime]
    [CharP E p] (m : ℕ) (b : E) {k : ℕ} (hk : 1 ≤ k) :
    ∃ α : E, hasseDeriv k (frobTracePoly p m b) = C α := by
  unfold frobTracePoly
  rw [map_sum]
  have hterm : ∀ i : ℕ, ∃ α : E, i ∈ range m → hasseDeriv k (C b * X ^ (p ^ i)) = C α := fun i ↦ by
    rw [← smul_eq_C_mul, map_smul, ← monomial_one_right_eq_X_pow, hasseDeriv_monomial]
    rcases lt_trichotomy k (p ^ i) with hlt | rfl | hgt
    · have hdvd : p ∣ (1 * p ^ i).choose k := dvd_choose_mul_pow_of_lt hp.out i 1 k hk hlt
      rw [one_mul] at hdvd
      have h0 : (((p ^ i).choose k : ℕ) : E) = 0 := (CharP.cast_eq_zero_iff E p _).mpr hdvd
      exact ⟨0, fun _ ↦ by simp [h0]⟩
    · exact ⟨b, fun _ ↦ by simp [Nat.choose_self, smul_eq_C_mul]⟩
    · exact ⟨0, fun _ ↦ by simp [Nat.choose_eq_zero_of_lt hgt]⟩
  choose α hα using hterm
  refine ⟨∑ i ∈ range m, α i, ?_⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun i hi ↦ hα i hi

/-- Every Hasse derivative of `(frobTracePoly p m b) ^ r` in characteristic `p` is a constant-
coefficient polynomial in `frobTracePoly p m b` of degree `≤ r`! -/
theorem exists_hasseDeriv_frobTracePoly_pow_eq {E : Type*} [Field E] {p : ℕ} [Fact p.Prime]
    [CharP E p] (m : ℕ) (b : E) :
    ∀ (r k : ℕ), ∃ coeff : Fin (r + 1) → E,
      hasseDeriv k ((frobTracePoly p m b) ^ r) =
        ∑ s : Fin (r + 1), C (coeff s) * (frobTracePoly p m b) ^ (s : ℕ)
  | 0, k => by
    refine ⟨fun _ ↦ if k = 0 then 1 else 0, ?_⟩
    rw [pow_zero, Fin.sum_univ_one]
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · rw [show (1 : E[X]) = monomial 0 1 by simp, hasseDeriv_monomial]
      simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk), hk]
  | r + 1, k => by
    have hterm : ∀ ij : ℕ × ℕ, ∃ c : Fin (r + 2) → E,
        hasseDeriv ij.1 ((frobTracePoly p m b) ^ r) * hasseDeriv ij.2 (frobTracePoly p m b) =
          ∑ s : Fin (r + 2), C (c s) * (frobTracePoly p m b) ^ (s : ℕ) := fun ij ↦ by
      obtain ⟨c₁, hc₁⟩ := exists_hasseDeriv_frobTracePoly_pow_eq m b r ij.1
      rw [hc₁]
      rcases eq_or_ne ij.2 0 with h0 | hpos
      · rw [h0, hasseDeriv_zero', Finset.sum_mul]
        refine ⟨fun s ↦ if h : s.1 = 0 then 0 else c₁ ⟨s.1 - 1, by omega⟩, ?_⟩
        conv_rhs => rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, ↓reduceDIte, map_zero, zero_mul, zero_add, Fin.val_succ,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [pow_succ]; ring
      · obtain ⟨α, hα⟩ := exists_hasseDeriv_frobTracePoly_eq_C (p := p) m b (Nat.pos_of_ne_zero hpos)
        rw [hα, Finset.sum_mul]
        refine ⟨fun s ↦ if h : s.1 < r + 1 then c₁ ⟨s.1, h⟩ * α else 0, ?_⟩
        conv_rhs => rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.isLt, ↓reduceDIte, Fin.val_last, lt_irrefl, map_zero,
          zero_mul, add_zero, map_mul]
        exact Finset.sum_congr rfl fun s _ ↦ by ring
    choose c hc using hterm
    refine ⟨fun s ↦ ∑ ij ∈ Finset.antidiagonal k, c ij s, ?_⟩
    rw [pow_succ, hasseDeriv_mul]
    simp_rw [hc, map_sum, Finset.sum_mul]
    exact Finset.sum_comm

/-- Exact Artin–Schreier identity for `frobTracePoly p m b` when `b ^ p = b`:
`Z ^ p - Z = C b * (X ^ (p ^ m) - X)`. -/
theorem frobTracePoly_pow_sub_self {E : Type*} [Field E] {p : ℕ} [hp : Fact p.Prime] [CharP E p]
    {m : ℕ} (hm : 1 ≤ m) {b : E} (hb : b ^ p = b) :
    (frobTracePoly p m b) ^ p - frobTracePoly p m b = C b * (X ^ (p ^ m) - X) := by
  have hsum_pow : ∀ (S : Finset ℕ) (g : ℕ → E[X]),
      (∑ i ∈ S, g i) ^ p = ∑ i ∈ S, (g i) ^ p := fun S g ↦ by
    classical
    induction S using Finset.induction with
    | empty => simp [zero_pow hp.out.ne_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char, ih]
  have hpow : (frobTracePoly p m b) ^ p = ∑ i ∈ range m, C b * X ^ (p ^ (i + 1)) := by
    unfold frobTracePoly
    rw [hsum_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, ← C_pow, hb, ← pow_mul, ← pow_succ]
  rw [hpow, frobTracePoly]
  have h1 : ∑ i ∈ range m, C b * X ^ (p ^ (i + 1)) =
      (∑ i ∈ range (m - 1), C b * X ^ (p ^ (i + 1))) + C b * X ^ (p ^ m) := by
    have hm' : m = (m - 1) + 1 := by omega
    conv_lhs => rw [hm', Finset.sum_range_succ, ← hm']
  have h2 : ∑ i ∈ range m, C b * X ^ (p ^ i) =
      C b * X + ∑ i ∈ range (m - 1), C b * X ^ (p ^ (i + 1)) := by
    have hm' : m = (m - 1) + 1 := by omega
    conv_lhs => rw [hm', Finset.sum_range_succ']
    simp [add_comm]
  rw [h1, h2]
  ring

/-- Degree of `frobTracePoly p m b` when `b ≠ 0` and `1 ≤ m`: `natDegree = p ^ (m - 1)`. -/
theorem natDegree_frobTracePoly {E : Type*} [Field E] {p : ℕ} [hp : Fact p.Prime]
    {m : ℕ} (hm : 1 ≤ m) {b : E} (hb : b ≠ 0) :
    (frobTracePoly p m b).natDegree = p ^ (m - 1) := by
  have hm' : m = (m - 1) + 1 := by omega
  unfold frobTracePoly
  conv_lhs => rw [hm', Finset.sum_range_succ]
  have htop : (C b * X ^ (p ^ (m - 1)) : E[X]).natDegree = p ^ (m - 1) := by
    rw [natDegree_C_mul hb, natDegree_X_pow]
  have hlo : (∑ i ∈ range (m - 1), C b * X ^ (p ^ i) : E[X]).natDegree <
      (C b * X ^ (p ^ (m - 1)) : E[X]).natDegree := by
    rw [htop]
    refine (natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    refine ⟨pow_pos hp.out.pos _, fun i hi ↦ ?_⟩
    dsimp only [Function.comp_apply]
    rw [natDegree_C_mul hb, natDegree_X_pow]
    exact Nat.pow_lt_pow_right hp.out.one_lt (Finset.mem_range.mp hi)
  rw [natDegree_add_eq_right_of_natDegree_lt hlo, htop]

end HasseStepanovCore

/-! ## Section 3: Elementary Stepanov Bounds over Even Finite-Field Extensions `𝔽_{p^{2k}}` -/

section StepanovEvenExtension

private lemma eval_finset_sum {R ι : Type*} [CommSemiring R] (s : Finset ι) (g : ι → R[X])
    (a : R) : (∑ i ∈ s, g i).eval a = ∑ i ∈ s, (g i).eval a :=
  map_sum (evalRingHom a) g s

/-- Every non-square monic polynomial `f` over `ZMod p` lifts to a polynomial over any extension
field `E` having an irreducible factor of odd multiplicity! -/
theorem exists_irreducible_odd_multiplicity_map {p : ℕ} [Fact p.Prime]
    {E : Type*} [Field E] [Algebra (ZMod p) E]
    {f : (ZMod p)[X]} (hf : f.Monic) (hnsq : ¬ IsSquare f) :
    ∃ h : E[X], Irreducible h ∧ Odd (multiplicity h (f.map (algebraMap (ZMod p) E))) := by
  classical
  -- First find a monic irreducible factor `q` of `f` over `ZMod p` of odd multiplicity.
  have hex_base : ∃ q : (ZMod p)[X], Irreducible q ∧ Odd (multiplicity q f) := by
    by_contra hall
    push Not at hall
    have heven : ∀ q ∈ UniqueFactorizationMonoid.normalizedFactors f,
        Even (multiplicity q f) := fun q hq ↦
      hall q (UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq)
    set S := (UniqueFactorizationMonoid.normalizedFactors f).toFinset
    have hms_prod : ∀ s : Multiset (ZMod p)[X], s.prod = ∏ q ∈ s.toFinset, q ^ s.count q := by
      intro s
      induction s using Multiset.induction with
      | empty => simp
      | cons a s ih =>
        rw [Multiset.prod_cons, ih, Multiset.toFinset_cons]
        by_cases ha : a ∈ s.toFinset
        · rw [Finset.insert_eq_of_mem ha,
            ← Finset.mul_prod_erase s.toFinset (fun q : (ZMod p)[X] ↦ q ^ (a ::ₘ s).count q) ha,
            ← Finset.mul_prod_erase s.toFinset (fun q : (ZMod p)[X] ↦ q ^ s.count q) ha,
            Multiset.count_cons_self, pow_succ', mul_assoc]
          congr 2
          refine Finset.prod_congr rfl fun x hx ↦ ?_
          rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hx)]
        · rw [Finset.prod_insert ha, Multiset.count_cons_self,
            Multiset.count_eq_zero.mpr (by simpa [Multiset.mem_toFinset] using ha), pow_one]
          congr 1
          refine Finset.prod_congr rfl fun x hx ↦ ?_
          rw [Multiset.count_cons_of_ne (fun h : x = a ↦ ha (h ▸ hx))]
    have hprod_eq : f = ∏ q ∈ S, q ^ (multiplicity q f) := by
      have hassoc := UniqueFactorizationMonoid.prod_normalizedFactors hf.ne_zero
      have hmon_prod : (UniqueFactorizationMonoid.normalizedFactors f).prod.Monic := by
        rw [hms_prod]
        refine monic_prod_of_monic _ _ fun q hq ↦ ?_
        exact ((Polynomial.mem_normalizedFactors_iff hf.ne_zero).mp
          (Multiset.mem_toFinset.mp hq)).2.1.pow _
      have heq_f : f = (UniqueFactorizationMonoid.normalizedFactors f).prod :=
        eq_of_monic_of_associated hf hmon_prod hassoc.symm
      conv_lhs => rw [heq_f, hms_prod]
      refine Finset.prod_congr rfl fun q hq ↦ ?_
      have hqi := UniqueFactorizationMonoid.irreducible_of_normalized_factor q
        (Multiset.mem_toFinset.mp hq)
      have hfin := FiniteMultiplicity.of_not_isUnit hqi.not_isUnit hf.ne_zero
      have hcnt : (UniqueFactorizationMonoid.normalizedFactors f).count q = multiplicity q f := by
        have h1 := UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors hqi hf.ne_zero
        have h2 := hfin.emultiplicity_eq_multiplicity
        rw [h2] at h1
        have hnorm : normalize q = q :=
          ((Polynomial.mem_normalizedFactors_iff hf.ne_zero).mp
            (Multiset.mem_toFinset.mp hq)).2.1.normalize_eq_self
        rw [hnorm] at h1
        exact_mod_cast h1.symm
      rw [hcnt]
    apply hnsq
    refine ⟨∏ q ∈ S, q ^ (multiplicity q f / 2), ?_⟩
    rw [← Finset.prod_mul_distrib]
    conv_lhs => rw [hprod_eq]
    refine Finset.prod_congr rfl fun q hq ↦ ?_
    obtain ⟨m, hm⟩ := heven q (Multiset.mem_toFinset.mp hq)
    rw [← pow_add]
    congr 1; omega
  obtain ⟨q, hqi, hqodd⟩ := hex_base
  set e := multiplicity q f
  have hfin_q := FiniteMultiplicity.of_not_isUnit hqi.not_isUnit hf.ne_zero
  obtain ⟨g, hfg⟩ := pow_multiplicity_dvd q f
  have hndvd : ¬ q ∣ g := fun ⟨r, hr⟩ ↦ by
    have hle := hfin_q.le_multiplicity_of_pow_dvd ⟨r, by rw [hfg, hr, pow_succ]; ring⟩
    omega
  have hcop : IsCoprime q g := hqi.coprime_iff_not_dvd.mpr hndvd
  -- `q` is irreducible over the perfect field `ZMod p`, hence separable!
  have hsep : q.Separable := PerfectField.separable_of_irreducible hqi
  have hsepE : (q.map (algebraMap (ZMod p) E)).Separable := hsep.map
  have hqE_nu : ¬ IsUnit (q.map (algebraMap (ZMod p) E)) := by
    rw [Polynomial.isUnit_iff_degree_eq_zero,
      Polynomial.degree_map_eq_of_injective (algebraMap (ZMod p) E).injective]
    exact ne_of_gt (degree_pos_of_irreducible hqi)
  have hqE_ne : q.map (algebraMap (ZMod p) E) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap (ZMod p) E).injective).mpr hqi.ne_zero
  obtain ⟨h, hhi, hhd⟩ := WfDvdMonoid.exists_irreducible_factor hqE_nu hqE_ne
  refine ⟨h, hhi, ?_⟩
  have hcopE : IsCoprime (q.map (algebraMap (ZMod p) E)) (g.map (algebraMap (ZMod p) E)) :=
    hcop.map (Polynomial.mapRingHom (algebraMap (ZMod p) E))
  have hh_ndvd_g : ¬ h ∣ g.map (algebraMap (ZMod p) E) := fun hdg ↦ by
    rcases hcopE with ⟨a, b, hab⟩
    have h1 : h ∣ 1 := by
      rw [← hab]
      exact dvd_add (dvd_mul_of_dvd_right hhd a) (dvd_mul_of_dvd_right hdg b)
    exact hhi.not_isUnit (isUnit_of_dvd_one h1)
  have hh_sqfree : ¬ h ^ 2 ∣ q.map (algebraMap (ZMod p) E) := fun h2 ↦
    hhi.not_isUnit (hsepE.squarefree h (by simpa [sq] using h2))
  have hmap_f : f.map (algebraMap (ZMod p) E) =
      (q.map (algebraMap (ZMod p) E)) ^ e * g.map (algebraMap (ZMod p) E) := by
    rw [hfg, Polynomial.map_mul, Polynomial.map_pow]
  have hmult_q : multiplicity h (q.map (algebraMap (ZMod p) E)) = 1 := by
    have hfin := FiniteMultiplicity.of_not_isUnit hhi.not_isUnit hqE_ne
    exact le_antisymm
      (Nat.lt_succ_iff.mp (by
        by_contra hge
        exact hh_sqfree (dvd_trans (pow_dvd_pow h (by omega : 2 ≤ _))
          (pow_multiplicity_dvd h _))))
      (hfin.le_multiplicity_of_pow_dvd (by simpa using hhd))
  have hmult_g : multiplicity h (g.map (algebraMap (ZMod p) E)) = 0 := by
    by_contra hpos
    have h1le : 1 ≤ multiplicity h (g.map (algebraMap (ZMod p) E)) := Nat.pos_of_ne_zero hpos
    have hd1 : h ∣ h ^ multiplicity h (g.map (algebraMap (ZMod p) E)) := by
      simpa [pow_one] using pow_dvd_pow h h1le
    exact hh_ndvd_g (dvd_trans hd1 (pow_multiplicity_dvd h _))
  have hmult_eq : multiplicity h (f.map (algebraMap (ZMod p) E)) = e := by
    have hfE_ne : f.map (algebraMap (ZMod p) E) ≠ 0 := (hf.map _).ne_zero
    have hfin_f := FiniteMultiplicity.of_not_isUnit hhi.not_isUnit hfE_ne
    have hfin_qE := FiniteMultiplicity.of_not_isUnit hhi.not_isUnit hqE_ne
    have hgE_ne : g.map (algebraMap (ZMod p) E) ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hmap_f; exact hfE_ne hmap_f
    have hfin_gE := FiniteMultiplicity.of_not_isUnit hhi.not_isUnit hgE_ne
    have h1 : emultiplicity h (f.map (algebraMap (ZMod p) E)) =
        (e : ℕ∞) * emultiplicity h (q.map (algebraMap (ZMod p) E)) +
          emultiplicity h (g.map (algebraMap (ZMod p) E)) := by
      rw [hmap_f, emultiplicity_mul hhi.prime, emultiplicity_pow hhi.prime]
    rw [hfin_f.emultiplicity_eq_multiplicity, hfin_qE.emultiplicity_eq_multiplicity,
      hfin_gE.emultiplicity_eq_multiplicity, hmult_q, hmult_g] at h1
    norm_cast at h1
    simpa using h1
  rwa [hmult_eq]

/-- Auxiliary polynomial-degree separation lemma: if `c : Fin p → E[X][Y]` satisfies
`deg_X((c r).coeff m) < D` where `deg(Z) = D` and `p * D = q`, then
`∑ r : Fin p, (c r).eval (X ^ q) * Z ^ r = 0` forces `c r = 0` for every `r : Fin p`! -/
private lemma eq_zero_of_sum_eval_X_pow_mul_pow_eq_zero' {E : Type*} [Field E]
    {p D q : ℕ} (hp : 1 ≤ p) (hD : 1 ≤ D) (hq : p * D = q)
    {Z : E[X]} (hZdeg : Z.natDegree = D)
    (c : Fin p → (E[X])[X])
    (hXdeg : ∀ (r : Fin p) (m : ℕ), ((c r).coeff m).natDegree < D)
    (hsum : ∑ r : Fin p, (c r).eval (X ^ q) * Z ^ (r : ℕ) = 0) :
    ∀ r : Fin p, c r = 0 := by
  classical
  have hZne : Z ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hZdeg; omega
  set M_max := (Finset.univ.sup fun r : Fin p ↦ (c r).natDegree) + 1
  have hrew : ∑ r : Fin p, (c r).eval (X ^ q) * Z ^ (r : ℕ) =
      ∑ mr ∈ (range M_max) ×ˢ (Finset.univ : Finset (Fin p)),
        (c mr.2).coeff mr.1 * X ^ (mr.1 * q) * Z ^ (mr.2 : ℕ) := by
    rw [Finset.sum_product_right]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hlt : (c r).natDegree < M_max :=
      Nat.lt_succ_of_le (Finset.le_sup (f := fun r : Fin p ↦ (c r).natDegree) (Finset.mem_univ r))
    rw [eval_eq_sum_range' hlt, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← pow_mul, mul_comm q m]
  set S := ((range M_max) ×ˢ (Finset.univ : Finset (Fin p))).filter
    fun mr ↦ (c mr.2).coeff mr.1 ≠ 0
  by_contra hne_all
  push Not at hne_all
  obtain ⟨r₁, hr₁⟩ := hne_all
  have hS_ne : S.Nonempty := by
    have hlc : (c r₁).coeff (c r₁).natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hr₁
    refine ⟨((c r₁).natDegree, r₁), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Finset.le_sup (f := fun r : Fin p ↦ (c r).natDegree) (Finset.mem_univ r₁))),
       Finset.mem_univ _⟩, hlc⟩⟩
  obtain ⟨mr₀, hmr₀, hmax⟩ := Finset.exists_max_image S (fun mr ↦ mr.1 * p + mr.2.1) hS_ne
  let term : ℕ × Fin p → E[X] := fun mr ↦ (c mr.2).coeff mr.1 * X ^ (mr.1 * q) * Z ^ (mr.2 : ℕ)
  have hdeg_term : ∀ mr ∈ S,
      (term mr).natDegree = ((c mr.2).coeff mr.1).natDegree + (mr.1 * p + mr.2.1) * D := by
    intro mr hmr
    have hcne : (c mr.2).coeff mr.1 ≠ 0 := (Finset.mem_filter.mp hmr).2
    have hXne : (X ^ (mr.1 * q) : E[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
    have hZne' : Z ^ (mr.2 : ℕ) ≠ 0 := pow_ne_zero _ hZne
    dsimp only [term]
    rw [natDegree_mul (mul_ne_zero hcne hXne) hZne', natDegree_mul hcne hXne,
      natDegree_X_pow, natDegree_pow, hZdeg, ← hq]
    ring
  have hterm_ne : term mr₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Finset.mem_filter.mp hmr₀).2 (pow_ne_zero _ X_ne_zero))
      (pow_ne_zero _ hZne)
  have hsum_S : ∑ mr ∈ S, term mr = 0 := by
    rw [← hsum, hrew]
    exact Finset.sum_subset (Finset.filter_subset _ _) fun mr hmr hnot ↦ by
      have h0 : (c mr.2).coeff mr.1 = 0 := by
        by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hmr, hne⟩)
      simp [term, h0]
  rw [← Finset.add_sum_erase _ _ hmr₀] at hsum_S
  by_cases hempty : S.erase mr₀ = ∅
  · rw [hempty, Finset.sum_empty, add_zero] at hsum_S
    exact hterm_ne hsum_S
  · obtain ⟨mr₁, hmr₁⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    have hidx_pos : 0 < mr₀.1 * p + mr₀.2.1 := by
      have hmr₁S := Finset.mem_of_mem_erase hmr₁
      have hne := Finset.ne_of_mem_erase hmr₁
      have hle := hmax mr₁ hmr₁S
      have hidx_ne : mr₁.1 * p + mr₁.2.1 ≠ mr₀.1 * p + mr₀.2.1 := fun heq ↦ hne <| by
        have h1 : mr₁.1 = mr₀.1 := by
          have hdiv := congrArg (· / p) heq
          rw [mul_comm mr₁.1 p, mul_comm mr₀.1 p,
            Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
            Nat.div_eq_of_lt mr₁.2.isLt, Nat.div_eq_of_lt mr₀.2.isLt, add_zero, add_zero] at hdiv
          exact hdiv
        have h2 : mr₁.2.1 = mr₀.2.1 := by rw [h1] at heq; omega
        exact Prod.ext h1 (Fin.ext h2)
      omega
    have hlt_rest : (∑ mr ∈ S.erase mr₀, term mr).natDegree < (term mr₀).natDegree := by
      refine (natDegree_sum_le _ _).trans_lt ?_
      rw [Finset.fold_max_lt]
      refine ⟨by rw [hdeg_term mr₀ hmr₀]; have := Nat.mul_pos hidx_pos hD; omega, fun mr hmr ↦ ?_⟩
      dsimp only [Function.comp_apply]
      have hmrS : mr ∈ S := Finset.mem_of_mem_erase hmr
      have hne : mr ≠ mr₀ := Finset.ne_of_mem_erase hmr
      have hle := hmax mr hmrS
      have hidx_ne : mr.1 * p + mr.2.1 ≠ mr₀.1 * p + mr₀.2.1 := fun heq ↦ hne <| by
        have h1 : mr.1 = mr₀.1 := by
          have hdiv := congrArg (· / p) heq
          rw [mul_comm mr.1 p, mul_comm mr₀.1 p,
            Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
            Nat.div_eq_of_lt mr.2.isLt, Nat.div_eq_of_lt mr₀.2.isLt, add_zero, add_zero] at hdiv
          exact hdiv
        have h2 : mr.2.1 = mr₀.2.1 := by rw [h1] at heq; omega
        exact Prod.ext h1 (Fin.ext h2)
      have hidx_lt : mr.1 * p + mr.2.1 + 1 ≤ mr₀.1 * p + mr₀.2.1 := by omega
      rw [hdeg_term mr hmrS, hdeg_term mr₀ hmr₀]
      have hx := hXdeg mr.2 mr.1
      have hstep : (mr.1 * p + mr.2.1 + 1) * D ≤ (mr₀.1 * p + mr₀.2.1) * D :=
        Nat.mul_le_mul_right D hidx_lt
      rw [Nat.add_mul, one_mul] at hstep
      omega
    have heq : term mr₀ = -(∑ mr ∈ S.erase mr₀, term mr) := eq_neg_of_add_eq_zero_left hsum_S
    have hdeg2 : (term mr₀).natDegree = (∑ mr ∈ S.erase mr₀, term mr).natDegree := by
      rw [heq, natDegree_neg]
    omega

/-- In `(E[X])[Z]`, if `h : E[X]` is irreducible, then `C h` is prime in `(E[X])[Z]`! -/
private lemma prime_C_of_irreducible {E : Type*} [Field E] {h : E[X]} (hh : Irreducible h) :
    Prime (C h : (E[X])[X]) := by
  have : Fact (Irreducible h) := ⟨hh⟩
  have hker : ∀ P : (E[X])[X], C h ∣ P ↔ P.map (AdjoinRoot.mk h) = 0 := fun P ↦ by
    constructor
    · rintro ⟨Q, rfl⟩
      rw [Polynomial.map_mul, Polynomial.map_C, AdjoinRoot.mk_self, map_zero, zero_mul]
    · intro hmap
      have hdvd : ∀ k : ℕ, h ∣ P.coeff k := fun k ↦ by
        rw [← AdjoinRoot.mk_eq_zero, ← Polynomial.coeff_map, hmap, coeff_zero]
      choose q hq using hdvd
      refine ⟨∑ k ∈ range (P.natDegree + 1), monomial k (q k), ?_⟩
      refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
      change P.coeff k = (C h * ∑ k ∈ range (P.natDegree + 1), monomial k (q k)).coeff k
      rw [coeff_C_mul, finsetSum_coeff]
      by_cases hk : k < P.natDegree + 1
      · rw [Finset.sum_eq_single k (fun i _ hi ↦ by simp [hi.symm])
          (fun hnot ↦ absurd (Finset.mem_range.mpr hk) hnot)]
        simp [hq k]
      · rw [Finset.sum_eq_zero fun i hi ↦ by
            have hik : i ≠ k := by have := Finset.mem_range.mp hi; omega
            simp [hik],
          mul_zero, coeff_eq_zero_of_natDegree_lt (by omega)]
  refine ⟨C_ne_zero.mpr hh.ne_zero, ?_, fun A B hAB ↦ ?_⟩
  · intro hu
    exact hh.not_isUnit (isUnit_C.mp hu)
  · rw [hker, Polynomial.map_mul, mul_eq_zero] at hAB
    rcases hAB with hA | hB
    · exact Or.inl ((hker A).mpr hA)
    · exact Or.inr ((hker B).mpr hB)

/-- For irreducible `h : E[X]` and nonzero `f : E[X]`, `emultiplicity (C h) (C f) = emultiplicity h f`. -/
private lemma emultiplicity_C_C {E : Type*} [Field E] {h f : E[X]} :
    emultiplicity (C h : (E[X])[X]) (C f) = emultiplicity h f := by
  have hdvd : ∀ n : ℕ, (C h : (E[X])[X]) ^ n ∣ C f ↔ h ^ n ∣ f := fun n ↦ by
    rw [← map_pow]
    constructor
    · rintro ⟨Q, hQ⟩
      refine ⟨Q.coeff 0, ?_⟩
      have h0 := congrArg (fun P : (E[X])[X] ↦ P.coeff 0) hQ
      rw [coeff_C_zero, coeff_C_mul] at h0
      exact h0
    · rintro ⟨q, hq⟩
      exact ⟨C q, by rw [← map_mul, hq]⟩
  by_cases hfin : FiniteMultiplicity h f
  · have hfinC : FiniteMultiplicity (C h : (E[X])[X]) (C f) := by
      rcases hfin with ⟨n, hn⟩; exact ⟨n, fun h' ↦ hn ((hdvd _).mp h')⟩
    rw [hfinC.emultiplicity_eq_multiplicity, hfin.emultiplicity_eq_multiplicity]
    congr 1
    exact le_antisymm
      (hfin.le_multiplicity_of_pow_dvd ((hdvd _).mp (pow_multiplicity_dvd _ _)))
      (hfinC.le_multiplicity_of_pow_dvd ((hdvd _).mpr (pow_multiplicity_dvd _ _)))
  · have hfinC : ¬ FiniteMultiplicity (C h : (E[X])[X]) (C f) := fun ⟨n, hn⟩ ↦
      hfin ⟨n, fun h' ↦ hn ((hdvd _).mpr h')⟩
    rw [emultiplicity_eq_top.mpr hfinC, emultiplicity_eq_top.mpr hfin]

/-- Core Artin–Schreier + Kummer non-vanishing for the mixed Stepanov auxiliary polynomial! -/
private lemma stepanov_mixed_aux_ne_zero {p k L K : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (hk : 1 ≤ k) {E : Type*} [Field E] [Fintype E] [Algebra (ZMod p) E]
    (hcard : Fintype.card E = p ^ (2 * k))
    {f : (ZMod p)[X]} (hf : f.Monic) (hnsq : ¬ IsSquare f)
    {b : ZMod p} (hb : b ≠ 0)
    (hK : 2 * K + f.natDegree + 1 < p ^ (2 * k - 1))
    (u : Fin 2 → Fin p → Fin L → E[X])
    (hu_deg : ∀ j r l, (u j r l).natDegree < K)
    (hu_ne : ∃ j r l, u j r l ≠ 0) :
    let fE : E[X] := f.map (algebraMap (ZMod p) E)
    let bE : E := algebraMap (ZMod p) E b
    let Z : E[X] := frobTracePoly p (2 * k) bE
    let q : ℕ := Fintype.card E
    ∑ j : Fin 2, ∑ r : Fin p, ∑ l : Fin L,
      u j r l * fE ^ (j.1 * ((q - 1) / 2)) * Z ^ r.1 * X ^ (l.1 * q) ≠ 0 := by
  classical
  have : CharP E p := charP_of_injective_algebraMap (algebraMap (ZMod p) E).injective p
  intro fE bE Z q hW0
  have hq_card : q = p ^ (2 * k) := hcard
  have hp_pos : 1 ≤ p := by omega
  have hbE_ne : bE ≠ 0 := (map_ne_zero (algebraMap (ZMod p) E)).mpr hb
  have hbE_pow : bE ^ p = bE := by rw [← map_pow, ZMod.pow_card]
  have hD_eq : p * p ^ (2 * k - 1) = q := by
    rw [hq_card, mul_comm, ← pow_succ, show 2 * k - 1 + 1 = 2 * k by omega]
  have hZdeg : Z.natDegree = p ^ (2 * k - 1) :=
    natDegree_frobTracePoly (by omega) hbE_ne
  have hZ_as : Z ^ p - Z = C bE * (X ^ q - X) := by
    rw [hq_card]
    exact frobTracePoly_pow_sub_self (by omega) hbE_pow
  -- Separate `j = 0` and `j = 1` pieces: `P₀ + P₁ * fE^E_half = 0`.
  let A : Fin 2 → Fin p → (E[X])[X] := fun j r ↦
    ∑ l : Fin L, C (u j r l) * X ^ l.1
  let P : Fin 2 → E[X] := fun j ↦
    ∑ r : Fin p, (A j r).eval (X ^ q) * Z ^ r.1
  have hP0_add : P 0 + P 1 * fE ^ ((q - 1) / 2) = 0 := by
    rw [Fin.sum_univ_two] at hW0
    have heq0 : P 0 = ∑ r : Fin p, ∑ l : Fin L, u 0 r l * fE ^ (0 * ((q - 1) / 2)) * Z ^ r.1 * X ^ (l.1 * q) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp only [A]
      rw [eval_finset_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [eval_mul, eval_C, eval_pow, eval_X, ← pow_mul, mul_comm q l.1, zero_mul, pow_zero, mul_one]; ring
    have heq1 : P 1 * fE ^ ((q - 1) / 2) =
        ∑ r : Fin p, ∑ l : Fin L, u 1 r l * fE ^ (1 * ((q - 1) / 2)) * Z ^ r.1 * X ^ (l.1 * q) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp only [A]
      rw [eval_finset_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [eval_mul, eval_C, eval_pow, eval_X, ← pow_mul, mul_comm q l.1, one_mul]; ring
    rw [heq0, heq1]; exact hW0
  -- Square to eliminate `fE ^ ((q - 1) / 2)`: `fE * P₀² - fE(X^q) * P₁² = 0`!
  have hodd_q : 2 * ((q - 1) / 2) + 1 = q := by
    have hq_odd : q % 2 = 1 := by
      rw [hq_card]
      have hp_odd : p % 2 = 1 := by rcases hp.out.eq_two_or_odd with rfl | h <;> omega
      rw [Nat.pow_mod, hp_odd, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 2)]
    have hq_pos : 1 ≤ q := by rw [hq_card]; exact Nat.one_le_pow _ _ hp.out.pos
    omega
  have hsq_zero : fE * (P 0) ^ 2 - fE.comp (X ^ q) * (P 1) ^ 2 = 0 := by
    have hP0_eq : P 0 = -(P 1 * fE ^ ((q - 1) / 2)) := eq_neg_of_add_eq_zero_left hP0_add
    rw [hP0_eq, neg_sq, mul_pow, ← pow_mul, mul_comm ((q - 1) / 2) 2,
      ← pow_card_eq_comp_X_pow_card fE]
    have hpow : fE * (fE ^ (2 * ((q - 1) / 2))) = fE ^ q := by
      rw [← pow_succ', show 2 * ((q - 1) / 2) + 1 = q from hodd_q]
    calc fE * ((P 1) ^ 2 * fE ^ (2 * ((q - 1) / 2))) - fE ^ q * (P 1) ^ 2
        = (fE * fE ^ (2 * ((q - 1) / 2))) * (P 1) ^ 2 - fE ^ q * (P 1) ^ 2 := by ring
      _ = 0 := by rw [hpow, sub_self]
  -- Define coefficients `h_t : E[X][Y]` of `C fE * (∑ A_0 Z^r)² - fE(Y) * (∑ A_1 Z^r)²` in `Z^t` (`t < 2 p`).
  let fY : (E[X])[X] := fE.map C
  let hcoeff : ℕ → (E[X])[X] := fun t ↦
    ∑ r₁ : Fin p, ∑ r₂ : Fin p,
      if r₁.1 + r₂.1 = t then C fE * (A 0 r₁ * A 0 r₂) - fY * (A 1 r₁ * A 1 r₂) else 0
  have hA_Xdeg : ∀ j r m, ((A j r).coeff m).natDegree < K := fun j r m ↦ by
    dsimp only [A]
    rw [finsetSum_coeff]
    have hterm : ∀ l : Fin L, (C (u j r l) * X ^ l.1 : (E[X])[X]).coeff m =
        if m = l.1 then u j r l else 0 := fun l ↦ by
      rw [coeff_C_mul_X_pow]
    simp_rw [hterm]
    by_cases hm : m < L
    · rw [Finset.sum_eq_single ⟨m, hm⟩ (fun l _ hl ↦ ite_eq_right fun e ↦ hl (Fin.ext e.symm))
        (fun hnot ↦ absurd (Finset.mem_univ _) hnot), ite_eq_left rfl]
      exact hu_deg j r ⟨m, hm⟩
    · rw [Finset.sum_eq_zero fun l _ ↦ ite_eq_right (fun (e : m = l.1) ↦ hm (e ▸ l.isLt)),
        natDegree_zero]
      rcases hu_ne with ⟨j₀, r₀, l₀, _⟩
      have := hu_deg j₀ r₀ l₀
      omega
  have hh_Xdeg : ∀ t m, ((hcoeff t).coeff m).natDegree ≤ 2 * K + f.natDegree := by
    intro t m
    have hfE_deg : fE.natDegree = f.natDegree := hf.natDegree_map _
    have hmul_Xdeg : ∀ (P₁ P₂ : (E[X])[X]) (d₁ d₂ : ℕ),
        (∀ i, (P₁.coeff i).natDegree ≤ d₁) → (∀ i, (P₂.coeff i).natDegree ≤ d₂) →
        ∀ i, ((P₁ * P₂).coeff i).natDegree ≤ d₁ + d₂ := fun P₁ P₂ d₁ d₂ h₁ h₂ i ↦ by
      rw [coeff_mul]
      refine (natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      exact ⟨Nat.zero_le _, fun xy _ ↦
        natDegree_mul_le.trans (Nat.add_le_add (h₁ xy.1) (h₂ xy.2))⟩
    have hAA : ∀ j r₁ r₂ i, ((A j r₁ * A j r₂).coeff i).natDegree ≤ 2 * K := fun j r₁ r₂ i ↦ by
      have := hmul_Xdeg (A j r₁) (A j r₂) K K (fun n ↦ (hA_Xdeg j r₁ n).le)
        (fun n ↦ (hA_Xdeg j r₂ n).le) i
      omega
    have hfY_deg : ∀ i, (fY.coeff i).natDegree ≤ 0 := fun i ↦ by
      dsimp only [fY]; rw [coeff_map]; exact (natDegree_C _).le
    have hCfE_deg : ∀ i, ((C fE : (E[X])[X]).coeff i).natDegree ≤ f.natDegree := fun i ↦ by
      rw [coeff_C]; split_ifs <;> [exact hfE_deg.le; exact Nat.zero_le _]
    dsimp only [hcoeff]
    rw [finsetSum_coeff]
    refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun r₁ _ ↦ ?_⟩
    dsimp only [Function.comp_apply]
    rw [finsetSum_coeff]
    refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun r₂ _ ↦ ?_⟩
    dsimp only [Function.comp_apply]
    split_ifs
    · rw [coeff_sub]
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · have := hmul_Xdeg (C fE) (A 0 r₁ * A 0 r₂) f.natDegree (2 * K) hCfE_deg (hAA 0 r₁ r₂) m
        omega
      · have := hmul_Xdeg fY (A 1 r₁ * A 1 r₂) 0 (2 * K) hfY_deg (hAA 1 r₁ r₂) m
        omega
    · simp
  -- Explicit reduction modulo `Z^p = Z + α` where `α = C (C bE) * (Y - C X)`.
  let α : (E[X])[X] := C (C bE) * (X - C (Polynomial.X : E[X]))
  let c : Fin p → (E[X])[X] := fun r ↦
    hcoeff r.1 + α * hcoeff (p + r.1) + (if 0 < r.1 then hcoeff (p + (r.1 - 1)) else 0)
  -- Check `X`-degree bound on `c r`: `< p ^ (2 * k - 1)`!
  have hc_Xdeg : ∀ (r : Fin p) (m : ℕ), ((c r).coeff m).natDegree < p ^ (2 * k - 1) := by
    intro r m
    have hα_mul : ∀ (Q : (E[X])[X]) (d₀ : ℕ), (∀ i, (Q.coeff i).natDegree ≤ d₀) →
        ((α * Q).coeff m).natDegree ≤ d₀ + 1 := fun Q d₀ hQ ↦ by
      have hα_rew : α * Q = C (C bE) * (Q * X) - C (C bE * Polynomial.X) * Q := by
        dsimp only [α]; rw [map_mul]; ring
      rw [hα_rew, coeff_sub, coeff_C_mul, coeff_C_mul]
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · refine natDegree_mul_le.trans ?_
        have h1 : (C bE : E[X]).natDegree = 0 := natDegree_C _
        have h2 : ((Q * X).coeff m).natDegree ≤ d₀ := by
          cases m with
          | zero => simp
          | succ m' => rw [coeff_mul_X]; exact hQ m'
        omega
      · refine natDegree_mul_le.trans ?_
        have h1 : (C bE * Polynomial.X : E[X]).natDegree ≤ 1 :=
          natDegree_mul_le.trans (by rw [natDegree_C, natDegree_X])
        have h2 := hQ m
        omega
    dsimp only [c]
    rw [coeff_add, coeff_add]
    have h1 : ((hcoeff r.1).coeff m).natDegree ≤ 2 * K + f.natDegree + 1 :=
      (hh_Xdeg r.1 m).trans (Nat.le_succ _)
    have h2 : ((α * hcoeff (p + r.1)).coeff m).natDegree ≤ 2 * K + f.natDegree + 1 :=
      hα_mul (hcoeff (p + r.1)) (2 * K + f.natDegree) (hh_Xdeg (p + r.1))
    have h3 : ((if 0 < r.1 then hcoeff (p + (r.1 - 1)) else 0).coeff m).natDegree ≤
        2 * K + f.natDegree + 1 := by
      split_ifs
      · exact (hh_Xdeg _ m).trans (Nat.le_succ _)
      · simp
    have hmax := (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le h1 h2)) h3)
    omega
  -- Check that `c` evaluates to `0` under `(Y ↦ X^q, Z ↦ Z)`!
  have hsum_h : ∑ t ∈ range (2 * p - 1), (hcoeff t).eval (X ^ q) * Z ^ t = 0 := by
    have hrew_sq : fE * (P 0) ^ 2 - fE.comp (X ^ q) * (P 1) ^ 2 =
        ∑ t ∈ range (2 * p - 1), (hcoeff t).eval (X ^ q) * Z ^ t := by
      have hPsq : ∀ j : Fin 2, (P j) ^ 2 =
          ∑ r₁ : Fin p, ∑ r₂ : Fin p, (A j r₁ * A j r₂).eval (X ^ q) * Z ^ (r₁.1 + r₂.1) := fun j ↦ by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
        rw [eval_mul, pow_add]; ring
      have hfY_eval : fY.eval (X ^ q) = fE.comp (X ^ q) := by
        dsimp only [fY]; rw [eval_map, eval₂_eq_sum_range, comp_eq_sum_left]
        rw [Polynomial.sum_def]
        symm
        refine Finset.sum_subset (fun i hi ↦ Finset.mem_range.mpr
          (Nat.lt_succ_of_le (le_natDegree_of_mem_supp i hi))) fun i _ hnot ↦ ?_
        rw [Polynomial.notMem_support_iff.mp hnot, map_zero, zero_mul]
      rw [hPsq 0, hPsq 1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      trans ∑ r₁ : Fin p, ∑ r₂ : Fin p,
          (C fE * (A 0 r₁ * A 0 r₂) - fY * (A 1 r₁ * A 1 r₂)).eval (X ^ q) * Z ^ (r₁.1 + r₂.1)
      · refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
        simp only [eval_sub, eval_mul, eval_C, hfY_eval]; ring
      · simp_rw [hcoeff, eval_finset_sum, Finset.sum_mul]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
        rw [Finset.sum_eq_single (r₁.1 + r₂.1)]
        · simp
        · intro t _ ht; simp [ht.symm]
        · intro hnot
          exfalso
          exact hnot (Finset.mem_range.mpr (by have := r₁.isLt; have := r₂.isLt; omega))
    rw [← hrew_sq]; exact hsq_zero
  -- Check that `hcoeff (p + (p - 1)) = 0` (since `r₁ + r₂ ≤ 2 p - 2 < 2 p - 1`).
  have hh_top : hcoeff (p + (p - 1)) = 0 := by
    dsimp only [hcoeff]
    refine Finset.sum_eq_zero fun r₁ _ ↦ Finset.sum_eq_zero fun r₂ _ ↦ ?_
    rw [ite_eq_right (by have := r₁.isLt; have := r₂.isLt; omega)]
  -- General reduction identity for ANY ring hom `φ : E[X][Y] →+* R` (same universe!) and `z : R` with `z^p = z + φ α`!
  have hred_gen : ∀ {R : Type _} [CommRing R] (φ : (E[X])[X] →+* R) (z : R),
      z ^ p = z + φ α →
      ∑ r : Fin p, φ (c r) * z ^ r.1 = ∑ t ∈ range (2 * p - 1), φ (hcoeff t) * z ^ t := by
    intro R _ φ z hz
    have hsplit_range : ∑ t ∈ range (2 * p - 1), φ (hcoeff t) * z ^ t =
        (∑ r : Fin p, φ (hcoeff r.1) * z ^ r.1) +
        ∑ s ∈ range (p - 1), φ (hcoeff (p + s)) * z ^ (p + s) := by
      have h2p : 2 * p - 1 = p + (p - 1) := by omega
      rw [h2p, Finset.sum_range_add]
      congr 1
      exact (Fin.sum_univ_eq_sum_range (fun r ↦ φ (hcoeff r) * z ^ r) p).symm
    rw [hsplit_range]
    have hhigh : ∑ s ∈ range (p - 1), φ (hcoeff (p + s)) * z ^ (p + s) =
        (∑ r : Fin p, φ (α * hcoeff (p + r.1)) * z ^ r.1) +
        ∑ r : Fin p, φ (if 0 < r.1 then hcoeff (p + (r.1 - 1)) else 0) * z ^ r.1 := by
      have hterm : ∀ s ∈ range (p - 1),
          φ (hcoeff (p + s)) * z ^ (p + s) =
            φ (α * hcoeff (p + s)) * z ^ s + φ (hcoeff (p + s)) * z ^ (s + 1) := fun s _ ↦ by
        rw [pow_add, hz, map_mul φ α (hcoeff (p + s))]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      congr 1
      · rw [Fin.sum_univ_eq_sum_range (fun r ↦ φ (α * hcoeff (p + r)) * z ^ r)]
        have hp' : p = (p - 1) + 1 := by omega
        conv_rhs => rw [show range p = range ((p - 1) + 1) by rw [← hp'], Finset.sum_range_succ]
        rw [hh_top, mul_zero, map_zero, zero_mul, add_zero]
      · rw [Fin.sum_univ_eq_sum_range (fun r ↦ φ (if 0 < r then hcoeff (p + (r - 1)) else 0) * z ^ r)]
        have hp' : p = (p - 1) + 1 := by omega
        conv_rhs => rw [show range p = range ((p - 1) + 1) by rw [← hp'], Finset.sum_range_succ']
        simp only [lt_irrefl, ↓reduceIte, map_zero, zero_mul, add_zero, Nat.succ_pos,
          Nat.add_sub_cancel]
    rw [hhigh, ← add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only [c]; rw [map_add, map_add]; ring
  -- Apply `hred_gen` at `(evalRingHom (X ^ q), Z)` to get `∑ r, (c r).eval (X^q) * Z^r = 0`!
  have hc_eval_zero : ∑ r : Fin p, (c r).eval (X ^ q) * Z ^ r.1 = 0 := by
    have hz : Z ^ p = Z + (evalRingHom (X ^ q)) α := by
      change Z ^ p = Z + α.eval (X ^ q)
      dsimp only [α]
      rw [eval_mul, eval_C, eval_sub, eval_X, eval_C]
      linear_combination hZ_as
    have hstep := hred_gen (evalRingHom (X ^ q)) Z hz
    change ∑ r : Fin p, (evalRingHom (X ^ q)) (c r) * Z ^ r.1 = 0
    rw [hstep]
    exact hsum_h
  -- By degree separation, EVERY `c r = 0` identically in `E[X][Y]`!
  have hc_zero : ∀ r : Fin p, c r = 0 :=
    eq_zero_of_sum_eval_X_pow_mul_pow_eq_zero' hp_pos (Nat.one_le_pow _ _ hp.out.pos) hD_eq
      hZdeg c hc_Xdeg hc_eval_zero
  -- Now apply `hred_gen` at the Artin–Schreier substitution `Y ↦ C X + C (C bE⁻¹) * (Z^p - Z)` in `(E[X])[Z]`!
  let Y_as : (E[X])[X] := C (Polynomial.X : E[X]) + C (C bE⁻¹) * (X ^ p - X)
  let φ_as : (E[X])[X] →+* (E[X])[X] := eval₂RingHom C Y_as
  have hφ_as_z : (X : (E[X])[X]) ^ p = X + φ_as α := by
    have hα_as : φ_as α = X ^ p - X := by
      change eval₂ C Y_as α = X ^ p - X
      dsimp only [α, Y_as]
      rw [eval₂_mul, eval₂_C, eval₂_sub, eval₂_X, eval₂_C,
        add_sub_cancel_left, ← mul_assoc, ← C_mul, ← C_mul, mul_inv_cancel₀ hbE_ne,
        map_one, map_one, one_mul]
    rw [hα_as]; ring
  have hsum_as_zero : ∑ t ∈ range (2 * p - 1), φ_as (hcoeff t) * (X : (E[X])[X]) ^ t = 0 := by
    rw [← hred_gen φ_as X hφ_as_z]
    exact Finset.sum_eq_zero fun r _ ↦ by rw [hc_zero r, map_zero, zero_mul]
  -- Rewrite `hsum_as_zero` as `C fE * B₀² = (φ_as fY) * B₁²` in `(E[X])[Z]`!
  let B : Fin 2 → (E[X])[X] := fun j ↦ ∑ r : Fin p, φ_as (A j r) * (X : (E[X])[X]) ^ r.1
  have hB_eq : C fE * (B 0) ^ 2 = φ_as fY * (B 1) ^ 2 := by
    apply sub_eq_zero.mp
    rw [← hsum_as_zero]
    have hBsq : ∀ j : Fin 2, (B j) ^ 2 =
        ∑ r₁ : Fin p, ∑ r₂ : Fin p, φ_as (A j r₁ * A j r₂) * (X : (E[X])[X]) ^ (r₁.1 + r₂.1) := fun j ↦ by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
      rw [map_mul, pow_add]; ring
    rw [hBsq 0, hBsq 1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    trans ∑ r₁ : Fin p, ∑ r₂ : Fin p,
        φ_as (C fE * (A 0 r₁ * A 0 r₂) - fY * (A 1 r₁ * A 1 r₂)) * (X : (E[X])[X]) ^ (r₁.1 + r₂.1)
    · refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
      have hCfE : φ_as (C fE) = C fE := by change eval₂ C Y_as (C fE) = C fE; exact eval₂_C _ _
      simp only [map_sub, map_mul, hCfE]; ring
    · simp_rw [hcoeff, map_sum, Finset.sum_mul]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
      rw [Finset.sum_eq_single (r₁.1 + r₂.1)]
      · simp
      · intro t _ ht; simp [ht.symm]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_range.mpr (by have := r₁.isLt; have := r₂.isLt; omega))
  -- Now use our irreducible odd-multiplicity factor `h ∣ fE` in `E[X]`!
  obtain ⟨h, hhi, hh_odd⟩ := exists_irreducible_odd_multiplicity_map (E := E) hf hnsq
  have hCh_prime : Prime (C h : (E[X])[X]) := prime_C_of_irreducible hhi
  -- Leading `Z`-coefficient of `φ_as fY = fE(C X + C (C bE⁻¹) * (Z^p - Z))` is `C ((bE⁻¹)^d) ∈ E×`!
  have hCh_ndvd : ¬ (C h : (E[X])[X]) ∣ φ_as fY := by
    -- Compute `(φ_as fY).coeff (f.natDegree * p) = C ((bE⁻¹) ^ f.natDegree)`!
    have hY_deg : Y_as.natDegree = p := by
      dsimp only [Y_as]
      have hp1 : 1 < p := hp.out.one_lt
      have hXp : (X ^ p - X : (E[X])[X]).natDegree = p := natDegree_X_pow_sub_X hp1
      have hmul_deg : (C (C bE⁻¹) * (X ^ p - X) : (E[X])[X]).natDegree = p := by
        rw [natDegree_C_mul (C_ne_zero.mpr (inv_ne_zero hbE_ne)), hXp]
      have hC_lt : (C (Polynomial.X : E[X]) : (E[X])[X]).natDegree <
          (C (C bE⁻¹) * (X ^ p - X) : (E[X])[X]).natDegree := by
        rw [natDegree_C, hmul_deg]; omega
      rw [natDegree_add_eq_right_of_natDegree_lt hC_lt, hmul_deg]
    have hY_lc : Y_as.leadingCoeff = C bE⁻¹ := by
      dsimp only [Y_as]
      have hp1 : 1 < p := hp.out.one_lt
      have hXp_lc : (X ^ p - X : (E[X])[X]).leadingCoeff = 1 :=
        (monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hp1)).leadingCoeff
      have hXp : (X ^ p - X : (E[X])[X]).natDegree = p := natDegree_X_pow_sub_X hp1
      have hmul_deg : (C (C bE⁻¹) * (X ^ p - X) : (E[X])[X]).natDegree = p := by
        rw [natDegree_C_mul (C_ne_zero.mpr (inv_ne_zero hbE_ne)), hXp]
      have hC_lt : (C (Polynomial.X : E[X]) : (E[X])[X]).natDegree <
          (C (C bE⁻¹) * (X ^ p - X) : (E[X])[X]).natDegree := by
        rw [natDegree_C, hmul_deg]; omega
      rw [leadingCoeff_add_of_degree_lt (degree_lt_degree hC_lt), leadingCoeff_mul,
        leadingCoeff_C, hXp_lc, mul_one]
    have hcoeff_top : (φ_as fY).coeff (fE.natDegree * p) = C ((bE⁻¹) ^ fE.natDegree) := by
      have hfE_m : fE.Monic := hf.map _
      have hsum_f : φ_as fY =
          ∑ i ∈ range (fE.natDegree + 1), C (C (fE.coeff i)) * Y_as ^ i := by
        change eval₂ C Y_as (fE.map C) = _
        rw [eval₂_map, eval₂_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ ↦ rfl
      rw [hsum_f, finsetSum_coeff, Finset.sum_eq_single fE.natDegree]
      · rw [hfE_m.coeff_natDegree, map_one, map_one, one_mul]
        have hdeg_pow : (Y_as ^ fE.natDegree).natDegree = fE.natDegree * p := by
          rw [natDegree_pow' (by rw [hY_lc]; exact pow_ne_zero _ (C_ne_zero.mpr (inv_ne_zero hbE_ne))),
            hY_deg]
        rw [← hdeg_pow]
        change (Y_as ^ fE.natDegree).leadingCoeff = C (bE⁻¹ ^ fE.natDegree)
        rw [leadingCoeff_pow, hY_lc, ← map_pow]
      · intro i hi hne
        have hilt : i < fE.natDegree := by have := Finset.mem_range.mp hi; omega
        rw [coeff_C_mul]
        have hlt_deg : (Y_as ^ i).natDegree < fE.natDegree * p := by
          refine natDegree_pow_le.trans_lt ?_
          rw [hY_deg]
          exact Nat.mul_lt_mul_of_pos_right hilt hp.out.pos
        rw [coeff_eq_zero_of_natDegree_lt hlt_deg, mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
    rintro ⟨Q, hQ⟩
    have h0 := congrArg (fun P : (E[X])[X] ↦ P.coeff (fE.natDegree * p)) hQ
    rw [hcoeff_top, coeff_C_mul] at h0
    have hunit : IsUnit (C ((bE⁻¹) ^ fE.natDegree) : E[X]) :=
      isUnit_C.mpr (isUnit_iff_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero hbE_ne)))
    exact hhi.not_isUnit (isUnit_of_dvd_unit ⟨Q.coeff (fE.natDegree * p), h0⟩ hunit)
  -- Deduce `B 1 = 0` and `B 0 = 0` from `C h`-adic multiplicity parity!
  have hB1_zero : B 1 = 0 := by
    by_contra hB1_ne
    have hB0_ne : B 0 ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow (by decide : 2 ≠ 0), mul_zero] at hB_eq
      have hφ_ne : φ_as fY ≠ 0 := fun hφ0 ↦ hCh_ndvd (hφ0 ▸ dvd_zero _)
      exact mul_ne_zero hφ_ne (pow_ne_zero 2 hB1_ne) hB_eq.symm
    have hfin_f : FiniteMultiplicity (C h : (E[X])[X]) (C fE) :=
      FiniteMultiplicity.of_prime_left hCh_prime (C_ne_zero.mpr (hf.map _).ne_zero)
    have hfin_B0 : FiniteMultiplicity (C h : (E[X])[X]) (B 0) :=
      FiniteMultiplicity.of_prime_left hCh_prime hB0_ne
    have hfin_B1 : FiniteMultiplicity (C h : (E[X])[X]) (B 1) :=
      FiniteMultiplicity.of_prime_left hCh_prime hB1_ne
    have hfin_fE : FiniteMultiplicity h fE :=
      FiniteMultiplicity.of_not_isUnit hhi.not_isUnit (hf.map _).ne_zero
    have hmult_eq := congrArg (emultiplicity (C h : (E[X])[X])) hB_eq
    rw [emultiplicity_mul hCh_prime, emultiplicity_mul hCh_prime,
      emultiplicity_pow hCh_prime, emultiplicity_pow hCh_prime,
      emultiplicity_eq_zero.mpr hCh_ndvd, zero_add,
      emultiplicity_C_C, hfin_fE.emultiplicity_eq_multiplicity,
      hfin_B0.emultiplicity_eq_multiplicity, hfin_B1.emultiplicity_eq_multiplicity] at hmult_eq
    norm_cast at hmult_eq
    change Odd (multiplicity h fE) at hh_odd
    obtain ⟨m, hm⟩ := hh_odd
    omega
  have hB0_zero : B 0 = 0 := by
    rw [hB1_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] at hB_eq
    have hfE_ne : (C fE : (E[X])[X]) ≠ 0 := C_ne_zero.mpr (hf.map _).ne_zero
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hB_eq).resolve_left hfE_ne)
  -- Now show `B j = 0` forces `u j r l = 0` for all `j, r, l` via `Z`-degree `l * p + r` separation!
  have hB_all : ∀ j : Fin 2, B j = 0 := fun j ↦ by fin_cases j <;> [exact hB0_zero; exact hB1_zero]
  have hY_deg : Y_as.natDegree = p := by
    dsimp only [Y_as]
    have hXp : (X ^ p - X : (E[X])[X]).natDegree = p := natDegree_X_pow_sub_X hp.out.one_lt
    have hmul_deg : (C (C bE⁻¹) * (X ^ p - X) : (E[X])[X]).natDegree = p := by
      rw [natDegree_C_mul (C_ne_zero.mpr (inv_ne_zero hbE_ne)), hXp]
    have hC_lt : (C (Polynomial.X : E[X]) : (E[X])[X]).natDegree <
        (C (C bE⁻¹) * (X ^ p - X) : (E[X])[X]).natDegree := by
      rw [natDegree_C, hmul_deg]; omega
    rw [natDegree_add_eq_right_of_natDegree_lt hC_lt, hmul_deg]
  have hY_lc : Y_as.leadingCoeff = C bE⁻¹ := by
    dsimp only [Y_as]
    have hXp_lc : (X ^ p - X : (E[X])[X]).leadingCoeff = 1 :=
      (monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hp.out.one_lt)).leadingCoeff
    have hXp : (X ^ p - X : (E[X])[X]).natDegree = p := natDegree_X_pow_sub_X hp.out.one_lt
    have hmul_deg : (C (C bE⁻¹) * (X ^ p - X) : (E[X])[X]).natDegree = p := by
      rw [natDegree_C_mul (C_ne_zero.mpr (inv_ne_zero hbE_ne)), hXp]
    have hC_lt : (C (Polynomial.X : E[X]) : (E[X])[X]).natDegree <
        (C (C bE⁻¹) * (X ^ p - X) : (E[X])[X]).natDegree := by
      rw [natDegree_C, hmul_deg]; omega
    rw [leadingCoeff_add_of_degree_lt (degree_lt_degree hC_lt), leadingCoeff_mul,
      leadingCoeff_C, hXp_lc, mul_one]
  obtain ⟨j₀, r₀, l₀, hu₀⟩ := hu_ne
  set S_lr := ((Finset.univ : Finset (Fin L)) ×ˢ (Finset.univ : Finset (Fin p))).filter
    fun lr ↦ u j₀ lr.2 lr.1 ≠ 0
  have hSlr_ne : S_lr.Nonempty := ⟨(l₀, r₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀⟩⟩
  obtain ⟨lr_max, hlr_max, hmax_lr⟩ :=
    Finset.exists_max_image S_lr (fun lr ↦ lr.1.1 * p + lr.2.1) hSlr_ne
  have hB_exp : B j₀ = ∑ lr ∈ S_lr, C (u j₀ lr.2 lr.1) * Y_as ^ lr.1.1 * (X : (E[X])[X]) ^ lr.2.1 := by
    have hφC : ∀ g : E[X], φ_as (C g) = C g := fun g ↦ by
      change eval₂ C Y_as (C g) = C g; exact eval₂_C _ _
    have hφX : φ_as X = Y_as := by
      change eval₂ C Y_as X = Y_as; exact eval₂_X _ _
    dsimp only [B, A]
    simp_rw [map_sum, map_mul, hφC, map_pow, hφX, Finset.sum_mul]
    rw [Finset.sum_comm, ← Finset.sum_product']
    exact (Finset.sum_subset (Finset.filter_subset _ _) fun lr _ hnot ↦ by
      have h0 : u j₀ lr.2 lr.1 = 0 := by
        by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      simp [h0]).symm
  let tZ : Fin L × Fin p → (E[X])[X] := fun lr ↦
    C (u j₀ lr.2 lr.1) * Y_as ^ lr.1.1 * (X : (E[X])[X]) ^ lr.2.1
  have htZ_deg : ∀ lr ∈ S_lr, (tZ lr).natDegree = lr.1.1 * p + lr.2.1 := fun lr hlr ↦ by
    have hune : u j₀ lr.2 lr.1 ≠ 0 := (Finset.mem_filter.mp hlr).2
    have hYpow_deg : (Y_as ^ lr.1.1).natDegree = lr.1.1 * p := by
      rw [natDegree_pow' (by rw [hY_lc]; exact pow_ne_zero _ (C_ne_zero.mpr (inv_ne_zero hbE_ne))),
        hY_deg]
    have hYpow_ne : Y_as ^ lr.1.1 ≠ 0 := by
      intro h0
      have hlc : (Y_as ^ lr.1.1).leadingCoeff = (C bE⁻¹) ^ lr.1.1 := by rw [leadingCoeff_pow, hY_lc]
      rw [h0, leadingCoeff_zero] at hlc
      exact pow_ne_zero _ (C_ne_zero.mpr (inv_ne_zero hbE_ne)) hlc.symm
    have hCne : (C (u j₀ lr.2 lr.1) : (E[X])[X]) ≠ 0 := C_ne_zero.mpr hune
    dsimp only [tZ]
    rw [natDegree_mul (mul_ne_zero hCne hYpow_ne) (pow_ne_zero _ X_ne_zero),
      natDegree_C_mul hune, hYpow_deg, natDegree_X_pow]
  have htZ_ne : tZ lr_max ≠ 0 := by
    have hune : u j₀ lr_max.2 lr_max.1 ≠ 0 := (Finset.mem_filter.mp hlr_max).2
    have hYpow_ne : Y_as ^ lr_max.1.1 ≠ 0 := by
      intro h0
      have hlc : (Y_as ^ lr_max.1.1).leadingCoeff = (C bE⁻¹) ^ lr_max.1.1 := by
        rw [leadingCoeff_pow, hY_lc]
      rw [h0, leadingCoeff_zero] at hlc
      exact pow_ne_zero _ (C_ne_zero.mpr (inv_ne_zero hbE_ne)) hlc.symm
    exact mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hune) hYpow_ne) (pow_ne_zero _ X_ne_zero)
  have hsumZ : ∑ lr ∈ S_lr, tZ lr = 0 := hB_exp.symm.trans (hB_all j₀)
  rw [← Finset.add_sum_erase _ _ hlr_max] at hsumZ
  by_cases hempty : S_lr.erase lr_max = ∅
  · rw [hempty, Finset.sum_empty, add_zero] at hsumZ
    exact htZ_ne hsumZ
  · obtain ⟨lr₁, hlr₁⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    have hidx_pos : 0 < lr_max.1.1 * p + lr_max.2.1 := by
      have hlr₁S := Finset.mem_of_mem_erase hlr₁
      have hne := Finset.ne_of_mem_erase hlr₁
      have hle := hmax_lr lr₁ hlr₁S
      have hidx_ne : lr₁.1.1 * p + lr₁.2.1 ≠ lr_max.1.1 * p + lr_max.2.1 := fun heq ↦ hne <| by
        have h1 : lr₁.1.1 = lr_max.1.1 := by
          have hdiv := congrArg (· / p) heq
          rw [mul_comm lr₁.1.1 p, mul_comm lr_max.1.1 p,
            Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
            Nat.div_eq_of_lt lr₁.2.isLt, Nat.div_eq_of_lt lr_max.2.isLt, add_zero, add_zero] at hdiv
          exact hdiv
        have h2 : lr₁.2.1 = lr_max.2.1 := by rw [h1] at heq; omega
        exact Prod.ext (Fin.ext h1) (Fin.ext h2)
      omega
    have hlt_rest : (∑ lr ∈ S_lr.erase lr_max, tZ lr).natDegree < (tZ lr_max).natDegree := by
      refine (natDegree_sum_le _ _).trans_lt ?_
      rw [Finset.fold_max_lt]
      refine ⟨by rw [htZ_deg lr_max hlr_max]; exact hidx_pos, fun lr hlr ↦ ?_⟩
      dsimp only [Function.comp_apply]
      have hlrS := Finset.mem_of_mem_erase hlr
      have hne := Finset.ne_of_mem_erase hlr
      have hle := hmax_lr lr hlrS
      have hidx_ne : lr.1.1 * p + lr.2.1 ≠ lr_max.1.1 * p + lr_max.2.1 := fun heq ↦ hne <| by
        have h1 : lr.1.1 = lr_max.1.1 := by
          have hdiv := congrArg (· / p) heq
          rw [mul_comm lr.1.1 p, mul_comm lr_max.1.1 p,
            Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
            Nat.div_eq_of_lt lr.2.isLt, Nat.div_eq_of_lt lr_max.2.isLt, add_zero, add_zero] at hdiv
          exact hdiv
        have h2 : lr.2.1 = lr_max.2.1 := by rw [h1] at heq; omega
        exact Prod.ext (Fin.ext h1) (Fin.ext h2)
      rw [htZ_deg lr hlrS, htZ_deg lr_max hlr_max]; omega
    have heq := eq_neg_of_add_eq_zero_left hsumZ
    have hdeg2 : (tZ lr_max).natDegree = (∑ lr ∈ S_lr.erase lr_max, tZ lr).natDegree := by
      rw [heq, natDegree_neg]
    omega

/-- Non-vanishing of the pure (`b = 0`) Stepanov auxiliary polynomial over `E`! -/
private lemma stepanov_pure_aux_ne_zero {p k L K : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    {E : Type*} [Field E] [Fintype E] [Algebra (ZMod p) E]
    (hcard : Fintype.card E = p ^ (2 * k))
    {f : (ZMod p)[X]} (hf : f.Monic) (hnsq : ¬ IsSquare f)
    (hK : 2 * K + f.natDegree < Fintype.card E)
    (u : Fin 2 → Fin L → E[X])
    (hu_deg : ∀ j l, (u j l).natDegree < K)
    (hu_ne : ∃ j l, u j l ≠ 0) :
    let fE : E[X] := f.map (algebraMap (ZMod p) E)
    let q : ℕ := Fintype.card E
    ∑ j : Fin 2, ∑ l : Fin L,
      u j l * fE ^ (j.1 * ((q - 1) / 2)) * X ^ (l.1 * q) ≠ 0 := by
  classical
  intro fE q hW0
  have hq_card : q = p ^ (2 * k) := hcard
  have hodd_q : 2 * ((q - 1) / 2) + 1 = q := by
    have hq_odd : q % 2 = 1 := by
      rw [hq_card]
      have hp_odd : p % 2 = 1 := by rcases hp.out.eq_two_or_odd with rfl | h <;> omega
      rw [Nat.pow_mod, hp_odd, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 2)]
    have hq_pos : 1 ≤ q := by rw [hq_card]; exact Nat.one_le_pow _ _ hp.out.pos
    omega
  let A : Fin 2 → (E[X])[X] := fun j ↦ ∑ l : Fin L, C (u j l) * X ^ l.1
  have hP0_add : (A 0).eval (X ^ q) + (A 1).eval (X ^ q) * fE ^ ((q - 1) / 2) = 0 := by
    rw [Fin.sum_univ_two] at hW0
    have heq0 : (A 0).eval (X ^ q) = ∑ l : Fin L, u 0 l * fE ^ (0 * ((q - 1) / 2)) * X ^ (l.1 * q) := by
      dsimp only [A]
      rw [eval_finset_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [eval_mul, eval_C, eval_pow, eval_X, ← pow_mul, mul_comm q l.1, zero_mul, pow_zero, mul_one]
    have heq1 : (A 1).eval (X ^ q) * fE ^ ((q - 1) / 2) =
        ∑ l : Fin L, u 1 l * fE ^ (1 * ((q - 1) / 2)) * X ^ (l.1 * q) := by
      dsimp only [A]
      rw [eval_finset_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [eval_mul, eval_C, eval_pow, eval_X, ← pow_mul, mul_comm q l.1, one_mul]; ring
    rw [heq0, heq1]; exact hW0
  let fY : (E[X])[X] := fE.map C
  have hsq_eval : (C fE * (A 0) ^ 2 - fY * (A 1) ^ 2).eval (X ^ q) = 0 := by
    have hfY_eval : fY.eval (X ^ q) = fE.comp (X ^ q) := by
      dsimp only [fY]; rw [eval_map, eval₂_eq_sum_range, comp_eq_sum_left, Polynomial.sum_def]
      symm
      refine Finset.sum_subset (fun i hi ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (le_natDegree_of_mem_supp i hi))) fun i _ hnot ↦ ?_
      rw [Polynomial.notMem_support_iff.mp hnot, map_zero, zero_mul]
    rw [eval_sub, eval_mul, eval_mul, eval_C, hfY_eval, eval_pow, eval_pow]
    have hP0_eq := eq_neg_of_add_eq_zero_left hP0_add
    rw [hP0_eq, neg_sq, mul_pow, ← pow_mul, mul_comm ((q - 1) / 2) 2,
      ← pow_card_eq_comp_X_pow_card fE]
    have hpow : fE * fE ^ (2 * ((q - 1) / 2)) = fE ^ q := by
      rw [← pow_succ', hodd_q]
    calc fE * ((A 1).eval (X ^ q) ^ 2 * fE ^ (2 * ((q - 1) / 2))) - fE ^ q * (A 1).eval (X ^ q) ^ 2
        = (fE * fE ^ (2 * ((q - 1) / 2))) * (A 1).eval (X ^ q) ^ 2 - fE ^ q * (A 1).eval (X ^ q) ^ 2 := by ring
      _ = 0 := by rw [hpow, sub_self]
  -- `X`-degree of `C fE * (A 0)^2 - fY * (A 1)^2` is `< q`!
  have hXdeg : ∀ m, ((C fE * (A 0) ^ 2 - fY * (A 1) ^ 2).coeff m).natDegree < q := by
    have hA_deg : ∀ j m, ((A j).coeff m).natDegree < K := fun j m ↦ by
      dsimp only [A]; rw [finsetSum_coeff]
      simp_rw [coeff_C_mul_X_pow]
      by_cases hm : m < L
      · rw [Finset.sum_eq_single ⟨m, hm⟩ (fun l _ hl ↦ ite_eq_right fun e ↦ hl (Fin.ext e.symm))
          (fun hnot ↦ absurd (Finset.mem_univ _) hnot), ite_eq_left rfl]
        exact hu_deg j ⟨m, hm⟩
      · rw [Finset.sum_eq_zero fun l _ ↦ ite_eq_right (fun (e : m = l.1) ↦ hm (e ▸ l.isLt)),
          natDegree_zero]
        rcases hu_ne with ⟨j₀, l₀, _⟩; have := hu_deg j₀ l₀; omega
    have hmul_Xdeg : ∀ (P₁ P₂ : (E[X])[X]) (d₁ d₂ : ℕ),
        (∀ i, (P₁.coeff i).natDegree ≤ d₁) → (∀ i, (P₂.coeff i).natDegree ≤ d₂) →
        ∀ i, ((P₁ * P₂).coeff i).natDegree ≤ d₁ + d₂ := fun P₁ P₂ d₁ d₂ h₁ h₂ i ↦ by
      rw [coeff_mul]
      refine (natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      exact ⟨Nat.zero_le _, fun xy _ ↦
        natDegree_mul_le.trans (Nat.add_le_add (h₁ xy.1) (h₂ xy.2))⟩
    have hsq_deg : ∀ j i, (((A j) ^ 2).coeff i).natDegree ≤ 2 * K := fun j i ↦ by
      rw [sq]
      have := hmul_Xdeg (A j) (A j) K K (fun n ↦ (hA_deg j n).le) (fun n ↦ (hA_deg j n).le) i
      omega
    intro m
    rw [coeff_sub]
    refine (natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · have h1 := hmul_Xdeg (C fE) ((A 0) ^ 2) f.natDegree (2 * K)
        (fun i ↦ by rw [coeff_C]; split_ifs <;> [exact (hf.natDegree_map _).le; exact Nat.zero_le _])
        (hsq_deg 0) m
      omega
    · have h2 := hmul_Xdeg fY ((A 1) ^ 2) 0 (2 * K)
        (fun i ↦ by dsimp only [fY]; rw [coeff_map, natDegree_C]) (hsq_deg 1) m
      omega
  -- By `eq_zero_of_sum_eval_X_pow_mul_pow_eq_zero'` with `p := 1, D := q, Z := X^q`:
  have hpoly_zero : C fE * (A 0) ^ 2 = fY * (A 1) ^ 2 := by
    apply sub_eq_zero.mp
    have h1 := eq_zero_of_sum_eval_X_pow_mul_pow_eq_zero' (p := 1) (D := q) (q := q)
      le_rfl (by rw [hq_card]; exact Nat.one_le_pow _ _ hp.out.pos) (one_mul q)
      (by rw [natDegree_X_pow])
      (fun _ ↦ C fE * (A 0) ^ 2 - fY * (A 1) ^ 2)
      (fun _ m ↦ hXdeg m)
      (by simp [hsq_eval])
    exact h1 0
  -- Now use our irreducible odd-multiplicity factor `h ∣ fE` in `E[X]`!
  obtain ⟨h, hhi, hh_odd⟩ := exists_irreducible_odd_multiplicity_map (E := E) hf hnsq
  have hCh_prime : Prime (C h : (E[X])[X]) := prime_C_of_irreducible hhi
  have hCh_ndvd : ¬ (C h : (E[X])[X]) ∣ fY := by
    rintro ⟨Q, hQ⟩
    have htop := congrArg (fun P : (E[X])[X] ↦ P.coeff fE.natDegree) hQ
    have hlc : fY.coeff fE.natDegree = 1 := by
      dsimp only [fY]; rw [coeff_map, (hf.map _).coeff_natDegree, map_one]
    rw [hlc, coeff_C_mul] at htop
    exact hhi.not_isUnit (isUnit_of_dvd_one ⟨Q.coeff fE.natDegree, htop⟩)
  have hA1_zero : A 1 = 0 := by
    by_contra hA1_ne
    have hA0_ne : A 0 ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow (by decide : 2 ≠ 0), mul_zero] at hpoly_zero
      have hfY_ne : fY ≠ 0 := fun h0' ↦ hCh_ndvd (h0' ▸ dvd_zero _)
      exact mul_ne_zero hfY_ne (pow_ne_zero 2 hA1_ne) hpoly_zero.symm
    have hfin_A0 := FiniteMultiplicity.of_prime_left hCh_prime hA0_ne
    have hfin_A1 := FiniteMultiplicity.of_prime_left hCh_prime hA1_ne
    have hfin_fE : FiniteMultiplicity h fE :=
      FiniteMultiplicity.of_not_isUnit hhi.not_isUnit (hf.map _).ne_zero
    have hmult := congrArg (emultiplicity (C h : (E[X])[X])) hpoly_zero
    rw [emultiplicity_mul hCh_prime, emultiplicity_mul hCh_prime,
      emultiplicity_pow hCh_prime, emultiplicity_pow hCh_prime,
      emultiplicity_eq_zero.mpr hCh_ndvd, zero_add,
      emultiplicity_C_C, hfin_fE.emultiplicity_eq_multiplicity,
      hfin_A0.emultiplicity_eq_multiplicity, hfin_A1.emultiplicity_eq_multiplicity] at hmult
    norm_cast at hmult
    change Odd (multiplicity h fE) at hh_odd
    obtain ⟨m, hm⟩ := hh_odd
    omega
  have hA0_zero : A 0 = 0 := by
    rw [hA1_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] at hpoly_zero
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hpoly_zero).resolve_left (C_ne_zero.mpr (hf.map _).ne_zero))
  obtain ⟨j₀, l₀, hu₀⟩ := hu_ne
  have hAj₀ : A j₀ = 0 := by fin_cases j₀ <;> [exact hA0_zero; exact hA1_zero]
  have hcoeff := congrArg (fun P : (E[X])[X] ↦ P.coeff l₀.1) hAj₀
  dsimp only [A] at hcoeff
  rw [finsetSum_coeff, coeff_zero] at hcoeff
  simp_rw [coeff_C_mul_X_pow] at hcoeff
  rw [Finset.sum_eq_single l₀ (fun l _ hl ↦ ite_eq_right fun e ↦ hl (Fin.ext e.symm))
    (fun hnot ↦ absurd (Finset.mem_univ _) hnot), ite_eq_left rfl] at hcoeff
  exact hu₀ hcoeff

/-- Three-factor Leibniz rule for Hasse derivatives. -/
private lemma hasseDeriv_mul_mul {R : Type*} [CommSemiring R] (m : ℕ) (A B C : R[X]) :
    hasseDeriv m (A * B * C) =
      ∑ m₁ ∈ range (m + 1), ∑ m₂ ∈ range (m + 1 - m₁),
        hasseDeriv m₁ A * hasseDeriv m₂ B * hasseDeriv (m - m₁ - m₂) C := by
  rw [hasseDeriv_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a₁ b₁ ↦ hasseDeriv a₁ (A * B) * hasseDeriv b₁ C)]
  have h1 : ∀ ab ∈ range (m + 1),
      hasseDeriv ab (A * B) * hasseDeriv (m - ab) C =
      ∑ m₁ ∈ range (ab + 1),
        hasseDeriv m₁ A * hasseDeriv (ab - m₁) B * hasseDeriv (m - ab) C := fun ab _ ↦ by
    rw [hasseDeriv_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun x₁ x₂ ↦ hasseDeriv x₁ A * hasseDeriv x₂ B), Finset.sum_mul]
  rw [Finset.sum_congr rfl h1, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p ↦ ⟨p.2, p.1 - p.2⟩) (fun q ↦ ⟨q.1 + q.2, q.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨ab, m₁⟩ h; simp only [Finset.mem_sigma, Finset.mem_range] at h ⊢; omega
  · rintro ⟨m₁, m₂⟩ h; simp only [Finset.mem_sigma, Finset.mem_range] at h ⊢; omega
  · rintro ⟨ab, m₁⟩ h; simp only [Finset.mem_sigma, Finset.mem_range] at h
    exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
  · rintro ⟨m₁, m₂⟩ h; simp only [Finset.mem_sigma, Finset.mem_range] at h
    exact Sigma.ext rfl (heq_of_eq (by dsimp; omega))
  · rintro ⟨ab, m₁⟩ h; simp only [Finset.mem_sigma, Finset.mem_range] at h
    rw [show m - m₁ - (ab - m₁) = m - ab by omega]

/-- Pointwise term evaluation of the Hasse derivative in the mixed Stepanov construction. -/
private lemma stepanov_mixed_hasseDeriv_term_eval {p : ℕ} [Fact p.Prime]
    {E : Type*} [Field E] [Fintype E] [Algebra (ZMod p) E]
    {fE Z u : E[X]} {M l m : ℕ}
    (hm : m < M) (hM_lt_q : M < Fintype.card E)
    (B_rad : Fin M → E[X])
    (hB_rad_eq : ∀ m' : Fin M,
      fE ^ m'.1 * hasseDeriv m'.1 (fE ^ ((Fintype.card E - 1) / 2)) =
        fE ^ ((Fintype.card E - 1) / 2) * B_rad m')
    {r : Fin p} (zCoeff : Fin M → Fin (r.1 + 1) → E)
    (hzCoeff : ∀ m' : Fin M,
      hasseDeriv m'.1 (Z ^ r.1) = ∑ s : Fin (r.1 + 1), C (zCoeff m' s) * Z ^ s.1)
    {ε c x : E} (hfx_pow : (fE.eval x) ^ ((Fintype.card E - 1) / 2) = ε)
    (hZx : Z.eval x = c) (j : Fin 2) :
    let q := Fintype.card E
    let γ : Fin M → E := fun m' ↦ ∑ s : Fin (r.1 + 1), zCoeff m' s * c ^ s.1
    (fE.eval x) ^ m *
      (hasseDeriv m (u * fE ^ (j.1 * ((q - 1) / 2)) * Z ^ r.1 * X ^ (l * q))).eval x =
    ((∑ m₁ ∈ range (m + 1), ∑ m₂ ∈ range (m + 1 - m₁),
      hasseDeriv m₁ u *
        (if j.1 = 0 then (if m₂ = 0 then fE ^ m else 0)
         else if hm2 : m₂ < M then C ε * fE ^ (m - m₂) * B_rad ⟨m₂, hm2⟩ else 0) *
        (if hm3 : m - m₁ - m₂ < M then C (γ ⟨m - m₁ - m₂, hm3⟩) else 0)) * X ^ l).eval x := by
  intro q γ
  have hxq : x ^ q = x := FiniteField.pow_card x
  have hcomp : (X : E[X]) ^ (l * q) = (X ^ l).comp (X ^ q) := by
    rw [X_pow_comp, ← pow_mul, mul_comm]
  rw [mul_comm _ (X ^ (l * q)), hcomp,
    hasseDeriv_comp_X_pow_card_mul (X ^ l) _ (lt_trans hm hM_lt_q),
    ← hcomp, eval_mul, eval_pow, eval_X, pow_mul', hxq, hasseDeriv_mul_mul,
    eval_finset_sum, eval_mul, eval_finset_sum, eval_pow, eval_X,
    mul_comm (x ^ l), ← mul_assoc, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m₁ hm₁ ↦ ?_
  have hm₁' : m₁ ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm₁)
  rw [eval_finset_sum, eval_finset_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m₂ hm₂ ↦ ?_
  have hm₂' : m₂ ≤ m - m₁ := by have := Finset.mem_range.mp hm₂; omega
  have hm2_le_m : m₂ ≤ m := hm₂'.trans (Nat.sub_le m m₁)
  have hm2_lt : m₂ < M := lt_of_le_of_lt hm2_le_m hm
  have hm3_lt : m - m₁ - m₂ < M :=
    lt_of_le_of_lt ((Nat.sub_le _ m₂).trans (Nat.sub_le m m₁)) hm
  have hZev : (hasseDeriv (m - m₁ - m₂) (Z ^ r.1)).eval x = γ ⟨m - m₁ - m₂, hm3_lt⟩ := by
    rw [hzCoeff ⟨m - m₁ - m₂, hm3_lt⟩, eval_finset_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [eval_mul, eval_C, eval_pow, hZx]
  simp only [hm2_lt, hm3_lt, ↓reduceDIte]
  rw [eval_mul, eval_mul, eval_mul, eval_mul, eval_C, hZev]
  fin_cases j
  · simp only [zero_mul, pow_zero, ↓reduceIte]
    rcases eq_or_ne m₂ 0 with rfl | hm2ne
    · simp only [hasseDeriv_zero', eval_one, ↓reduceIte, eval_pow]; ring
    · rw [show (1 : E[X]) = monomial 0 1 by simp, hasseDeriv_monomial,
        Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hm2ne)]
      simp [hm2ne]
  · simp only [one_mul, one_ne_zero, ↓reduceIte]
    have hrad_ev := congrArg (eval x) (hB_rad_eq ⟨m₂, hm2_lt⟩)
    simp only [eval_mul, eval_pow] at hrad_ev
    rw [hfx_pow] at hrad_ev
    have hpow_split : (fE.eval x) ^ m = (fE.eval x) ^ (m - m₂) * (fE.eval x) ^ m₂ := by
      rw [← pow_add, Nat.sub_add_cancel hm2_le_m]
    rw [eval_mul, eval_mul, eval_C, eval_pow]
    calc (fE.eval x) ^ m *
          ((hasseDeriv m₁ u).eval x *
            (hasseDeriv m₂ (fE ^ ((q - 1) / 2))).eval x * γ ⟨m - m₁ - m₂, hm3_lt⟩) * x ^ l
        = (hasseDeriv m₁ u).eval x * (fE.eval x) ^ (m - m₂) *
          ((fE.eval x) ^ m₂ * (hasseDeriv m₂ (fE ^ ((q - 1) / 2))).eval x) *
          γ ⟨m - m₁ - m₂, hm3_lt⟩ * x ^ l := by rw [hpow_split]; ring
      _ = (hasseDeriv m₁ u).eval x *
          (ε * (fE.eval x) ^ (m - m₂) * (B_rad ⟨m₂, hm2_lt⟩).eval x) *
          γ ⟨m - m₁ - m₂, hm3_lt⟩ * x ^ l := by rw [hrad_ev]; ring

/-- Pure `ℕ` parameter inequalities for `stepanov_mixed_level_card_le`. -/
private lemma stepanov_mixed_params {p k d : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) (hk : 1 ≤ k)
    (hQ_big : 40 * p ^ 2 + 40 * d * p ^ 3 ≤ p ^ k) :
    let q := p ^ (2 * k)
    let Q := p ^ k
    let Δ := 20 * p ^ 2 + 20 * d * p ^ 3
    let L := Q
    let M := 2 * p * Q - Δ
    let K := q / (4 * p)
    p * Q ≤ M ∧ M ≤ 2 * p * Q ∧ M ≤ (q - 1) / 2 ∧ M < q ∧
    1 ≤ K ∧ 2 * K + d + 1 < p ^ (2 * k - 1) ∧
    (∑ m : Fin M, (K + L + m.1 * d)) < 2 * p * L * K ∧ Δ ≤ 2 * p * Q := by
  intro q Q Δ L M K
  have hq_eq : q = Q * Q := by
    dsimp only [q, Q]; rw [show 2 * k = k + k by omega, pow_add]
  have hQ_pos : 0 < Q := pow_pos hp.out.pos k
  have hQ_ge_Δ : 2 * Δ ≤ Q := by
    have h1 : 2 * Δ = 40 * p ^ 2 + 40 * d * p ^ 3 := by dsimp only [Δ]; ring
    rw [h1]; exact hQ_big
  have hΔ_le_pQ : Δ ≤ p * Q := by
    have h1 : Δ ≤ Q := by omega
    exact h1.trans (Nat.le_mul_of_pos_left Q hp.out.pos)
  have hΔ_le_2pQ : Δ ≤ 2 * p * Q := hΔ_le_pQ.trans (by nlinarith)
  have hM_add_Δ : M + Δ = 2 * p * Q := Nat.sub_add_cancel hΔ_le_2pQ
  have hM_ge : p * Q ≤ M := by
    have : 2 * p * Q = p * Q + p * Q := by ring
    omega
  have hM_le : M ≤ 2 * p * Q := Nat.sub_le _ _
  have hM_lt_half : M ≤ (q - 1) / 2 := by
    have h4p : 4 * p + 2 ≤ Q := by
      have hp2 : 4 * p + 2 ≤ 40 * p ^ 2 := by nlinarith
      have h40 : 40 * p ^ 2 ≤ Q := le_trans (Nat.le_add_right _ _) hQ_big
      omega
    have h1 : 4 * p * Q + 2 ≤ Q * Q := by
      calc 4 * p * Q + 2 ≤ (4 * p + 2) * Q := by nlinarith
        _ ≤ Q * Q := Nat.mul_le_mul_right Q h4p
    have h2 : 2 * M + 1 ≤ q := by
      have h2M : 2 * M ≤ 4 * p * Q := by
        calc 2 * M ≤ 2 * (2 * p * Q) := Nat.mul_le_mul_left 2 hM_le
          _ = 4 * p * Q := by ring
      omega
    omega
  have hM_lt_q : M < q := by
    have hq_pos : 1 ≤ q := by rw [hq_eq]; exact Nat.mul_pos hQ_pos hQ_pos
    omega
  have hq_big : 20 * p ^ 2 ≤ q := by
    have h20p : 20 * p ≤ Q := by
      have h1 : 20 * p ≤ 40 * p ^ 2 := by nlinarith
      have h2 : 40 * p ^ 2 ≤ Q := le_trans (Nat.le_add_right _ _) hQ_big
      omega
    calc 20 * p ^ 2 ≤ (20 * p) * Q := by nlinarith
      _ ≤ Q * Q := Nat.mul_le_mul_right Q h20p
      _ = q := hq_eq.symm
  have hK_ge : q ≤ 5 * p * K := by
    have h4p_pos : 0 < 4 * p := by omega
    have hdiv : 4 * p * K + q % (4 * p) = q := Nat.div_add_mod q (4 * p)
    have hmod : q % (4 * p) < 4 * p := Nat.mod_lt q h4p_pos
    have hK_big : 4 * p ≤ K := by
      rw [Nat.le_div_iff_mul_le h4p_pos]
      have : 4 * p * (4 * p) = 16 * p ^ 2 := by ring
      nlinarith
    have hpK : 4 * p ≤ p * K := by
      have h1 : 4 * p ≤ 4 * p * p := Nat.le_mul_of_pos_right _ hp.out.pos
      have h2 : 4 * p * p ≤ p * K := by
        calc 4 * p * p = p * (4 * p) := by ring
          _ ≤ p * K := Nat.mul_le_mul_left p hK_big
      exact h1.trans h2
    have h5p : 5 * p * K = 4 * p * K + p * K := by ring
    omega
  have hK_le : 4 * p * K ≤ q := Nat.mul_div_le q (4 * p)
  have hK_pos : 1 ≤ K := by
    have : 4 * p ≤ q := by nlinarith
    exact Nat.div_pos this (by omega)
  have hK_sep : 2 * K + d + 1 < p ^ (2 * k - 1) := by
    have h2K : 2 * p * (2 * K) ≤ q := by
      calc 2 * p * (2 * K) = 4 * p * K := by ring
        _ ≤ q := hK_le
    have hdp : 2 * p * (d + 1) < q := by
      have h4pd : 4 * p * (d + 1) ≤ Q := by
        have h1 : 4 * p * d ≤ 40 * d * p ^ 3 := by
          have hp2 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.out.pos
          calc 4 * p * d = 4 * d * p * 1 := by ring
            _ ≤ 4 * d * p * p ^ 2 := Nat.mul_le_mul_left _ hp2
            _ = 4 * d * p ^ 3 := by ring
            _ ≤ 40 * d * p ^ 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
        have h2 : 4 * p ≤ 40 * p ^ 2 := by nlinarith
        calc 4 * p * (d + 1) = 4 * p * d + 4 * p := by ring
          _ ≤ 40 * d * p ^ 3 + 40 * p ^ 2 := Nat.add_le_add h1 h2
          _ = 40 * p ^ 2 + 40 * d * p ^ 3 := add_comm _ _
          _ ≤ Q := hQ_big
      have hlt : 2 * p * (d + 1) < 4 * p * (d + 1) := by nlinarith
      calc 2 * p * (d + 1) < 4 * p * (d + 1) := hlt
        _ ≤ Q := h4pd
        _ ≤ Q * Q := Nat.le_mul_self Q
        _ = q := hq_eq.symm
    have h2 : 2 * p * (2 * K + d + 1) < 2 * q := by
      calc 2 * p * (2 * K + d + 1) = 2 * p * (2 * K) + 2 * p * (d + 1) := by ring
        _ < q + q := Nat.add_lt_add_of_le_of_lt h2K hdp
        _ = 2 * q := by ring
    have hq_p : q = p * p ^ (2 * k - 1) := by
      dsimp only [q]; rw [mul_comm p, ← pow_succ, show 2 * k - 1 + 1 = 2 * k by omega]
    have h3 : 2 * p * (2 * K + d + 1) < 2 * p * p ^ (2 * k - 1) := by
      calc 2 * p * (2 * K + d + 1) < 2 * q := h2
        _ = 2 * p * p ^ (2 * k - 1) := by rw [hq_p]; ring
    exact Nat.lt_of_mul_lt_mul_left h3
  have hdim_lt : ∑ m : Fin M, (K + L + m.1 * d) < 2 * p * L * K := by
    have hsum_le : ∑ m : Fin M, (K + L + m.1 * d) ≤ M * (K + L) + d * M * M := by
      calc ∑ m : Fin M, (K + L + m.1 * d)
          ≤ ∑ _m : Fin M, (K + L + M * d) :=
            Finset.sum_le_sum fun m _ ↦ by
              have := Nat.mul_le_mul_right d m.isLt.le; omega
        _ = M * (K + L + M * d) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ = M * (K + L) + d * M * M := by ring
    have hML : M * L + d * M * M ≤ (2 * p + 4 * d * p ^ 2) * q := by
      have h1 : M * L ≤ 2 * p * q := by
        calc M * L ≤ (2 * p * Q) * Q := Nat.mul_le_mul_right Q hM_le
          _ = 2 * p * q := by rw [hq_eq]; ring
      have h2 : d * M * M ≤ 4 * d * p ^ 2 * q := by
        calc d * M * M ≤ d * (2 * p * Q) * (2 * p * Q) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left d hM_le) hM_le
          _ = 4 * d * p ^ 2 * q := by rw [hq_eq]; ring
      calc M * L + d * M * M ≤ 2 * p * q + 4 * d * p ^ 2 * q := Nat.add_le_add h1 h2
        _ = (2 * p + 4 * d * p ^ 2) * q := by ring
    have hΔK : (2 * p + 4 * d * p ^ 2) * q < Δ * K := by
      have h5 : 5 * p * ((2 * p + 4 * d * p ^ 2) * q) < 5 * p * (Δ * K) := by
        have hstep1 : 5 * p * (2 * p + 4 * d * p ^ 2) = 10 * p ^ 2 + 20 * d * p ^ 3 := by ring
        have hstep2 : (10 * p ^ 2 + 20 * d * p ^ 3) * q < Δ * q := by
          have hq_pos : 0 < q := by rw [hq_eq]; exact Nat.mul_pos hQ_pos hQ_pos
          have hp2_pos : 0 < p ^ 2 := pow_pos hp.out.pos 2
          have hltΔ : 10 * p ^ 2 + 20 * d * p ^ 3 < Δ := by dsimp only [Δ]; omega
          exact Nat.mul_lt_mul_of_pos_right hltΔ hq_pos
        calc 5 * p * ((2 * p + 4 * d * p ^ 2) * q)
            = (10 * p ^ 2 + 20 * d * p ^ 3) * q := by rw [← mul_assoc, hstep1]
          _ < Δ * q := hstep2
          _ ≤ Δ * (5 * p * K) := Nat.mul_le_mul_left Δ hK_ge
          _ = 5 * p * (Δ * K) := by ring
      exact Nat.lt_of_mul_lt_mul_left h5
    calc ∑ m : Fin M, (K + L + m.1 * d)
        ≤ M * (K + L) + d * M * M := hsum_le
      _ = M * K + (M * L + d * M * M) := by ring
      _ ≤ M * K + (2 * p + 4 * d * p ^ 2) * q := Nat.add_le_add_left hML (M * K)
      _ < M * K + Δ * K := Nat.add_lt_add_left hΔK (M * K)
      _ = (M + Δ) * K := (Nat.add_mul M Δ K).symm
      _ = (2 * p * Q) * K := by rw [hM_add_Δ]
      _ = 2 * p * L * K := rfl
  exact ⟨hM_ge, hM_le, hM_lt_half, hM_lt_q, hK_pos, hK_sep, hdim_lt, hΔ_le_2pQ⟩

/-- **Elementary Stepanov Level-Set Upper Bound for Mixed Characters over `𝔽_{p^{2k}}`:**
For any odd prime `p ≥ 3`, monic non-square `f : (ZMod p)[X]`, `b ≠ 0`, `k ≥ 1` with
`Q = p ^ k ≥ 40 * p ^ 2 + 40 * f.natDegree * p ^ 3`, and every `(ε, c) ∈ {±1} × ZMod p`:
`# {x ∈ E : fE(x)^((q-1)/2) = ε ∧ frobTracePoly(x) = c} ≤ q / (2 p) + C(p, d) * Q`! -/
private lemma stepanov_mixed_level_card_le {p k : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (hk : 1 ≤ k) {E : Type*} [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod p) E]
    (hcard : Fintype.card E = p ^ (2 * k))
    {f : (ZMod p)[X]} (hf : f.Monic) (hnsq : ¬ IsSquare f)
    {b : ZMod p} (hb : b ≠ 0)
    (hQ_big : 40 * p ^ 2 + 40 * f.natDegree * p ^ 3 ≤ p ^ k)
    (ε : E) (hε : ε = 1 ∨ ε = -1) (c : E) :
    let fE : E[X] := f.map (algebraMap (ZMod p) E)
    let bE : E := algebraMap (ZMod p) E b
    let Z : E[X] := frobTracePoly p (2 * k) bE
    let q : ℕ := Fintype.card E
    let S : Finset E := Finset.univ.filter fun x ↦
      (fE.eval x) ^ ((q - 1) / 2) = ε ∧ Z.eval x = c
    (S.card : ℝ) ≤ (q : ℝ) / (2 * (p : ℝ)) +
      ((f.natDegree + 2 + 20 * p + 20 * f.natDegree * p ^ 2 : ℕ) : ℝ) * ((p ^ k : ℕ) : ℝ) := by
  have : CharP E p := charP_of_injective_algebraMap (algebraMap (ZMod p) E).injective p
  intro fE bE Z q S
  set d := f.natDegree
  set Q := p ^ k
  set Δ := 20 * p ^ 2 + 20 * d * p ^ 3
  set L := Q
  set M := 2 * p * Q - Δ
  set K := q / (4 * p)
  have hq_card : q = p ^ (2 * k) := hcard
  have hqp : p * p ^ (2 * k - 1) = q := by
    rw [hq_card, mul_comm p, ← pow_succ, show 2 * k - 1 + 1 = 2 * k by omega]
  have h2k_pos : 0 < 2 * k := by omega
  have hZdeg : Z.natDegree = p ^ (2 * k - 1) :=
    natDegree_frobTracePoly h2k_pos ((map_ne_zero (algebraMap (ZMod p) E)).mpr hb)
  have hq_eq : q = Q * Q := by
    rw [hq_card, show 2 * k = k + k by omega, pow_add]
  have hfE_deg : fE.natDegree = d := hf.natDegree_map _
  have hQ_pos : 0 < Q := pow_pos hp.out.pos k
  have ⟨hM_ge, hM_le, hM_lt_half, hM_lt_q, hK_pos, hK_sep, hdim_lt, hΔ_le_2pQ⟩ :
      p * Q ≤ M ∧ M ≤ 2 * p * Q ∧ M ≤ (q - 1) / 2 ∧ M < q ∧
      1 ≤ K ∧ 2 * K + d + 1 < p ^ (2 * k - 1) ∧
      (∑ m : Fin M, (K + L + m.1 * d)) < 2 * p * L * K ∧ Δ ≤ 2 * p * Q := by
    have h := stepanov_mixed_params hp3 hk hQ_big
    dsimp only [K]; rw [hq_card]; exact h
  -- Choose radical-clearing polynomials `B_rad m` (`m < M`) and trace-jet scalars `γ r m` (`r < p, m < M`)!
  have hrad : ∀ m : ℕ, m ≤ (q - 1) / 2 →
      ∃ B : E[X], B.natDegree ≤ m * d ∧
        fE ^ m * hasseDeriv m (fE ^ ((q - 1) / 2)) = fE ^ ((q - 1) / 2) * B := fun m hm ↦ by
    obtain ⟨B, hBd, hBeq⟩ := exists_mul_hasseDeriv_pow_eq fE hm
    exact ⟨B, hfE_deg ▸ hBd, hBeq⟩
  choose B_rad hB_rad_deg hB_rad_eq using fun m : Fin M ↦
    hrad m.1 (le_trans m.isLt.le hM_lt_half)
  choose zCoeff hzCoeff using fun (r : Fin p) (m : Fin M) ↦
    exists_hasseDeriv_frobTracePoly_pow_eq (p := p) (2 * k) bE r.1 m.1
  let γ : Fin p → Fin M → E := fun r m ↦
    ∑ s : Fin (r.1 + 1), zCoeff r m s * c ^ s.1
  let uOf : (Fin 2 × Fin p × Fin L × Fin K → E) → Fin 2 → Fin p → Fin L → E[X] :=
    fun a j r l ↦ ∑ t : Fin K, monomial t.1 (a (j, r, l, t))
  have huOf_deg : ∀ a j r l, (uOf a j r l).natDegree < K := fun a j r l ↦ by
    refine (natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    exact ⟨hK_pos, fun t _ ↦ (natDegree_monomial_le _).trans_lt t.isLt⟩
  -- For `m : Fin M`, define the low-degree polynomial `P_m(X)` linearly in `a`!
  let lowPoly : (Fin 2 × Fin p × Fin L × Fin K → E) → Fin M → E[X] := fun a m ↦
    ∑ j : Fin 2, ∑ r : Fin p, ∑ l : Fin L,
      (∑ m₁ ∈ range (m.1 + 1), ∑ m₂ ∈ range (m.1 + 1 - m₁),
        hasseDeriv m₁ (uOf a j r l) *
          (if j.1 = 0 then (if m₂ = 0 then fE ^ m.1 else 0)
           else if hm2 : m₂ < M then C ε * fE ^ (m.1 - m₂) * B_rad ⟨m₂, hm2⟩ else 0) *
          (if hm3 : m.1 - m₁ - m₂ < M then C (γ r ⟨m.1 - m₁ - m₂, hm3⟩) else 0)) * X ^ l.1
  have hlow_deg : ∀ a (m : Fin M), (lowPoly a m).natDegree < K + L + m.1 * d := by
    intro a m
    refine (natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    refine ⟨by omega, fun j _ ↦ (natDegree_sum_le _ _).trans_lt ?_⟩
    rw [Finset.fold_max_lt]
    refine ⟨by omega, fun r _ ↦ (natDegree_sum_le _ _).trans_lt ?_⟩
    rw [Finset.fold_max_lt]
    refine ⟨by omega, fun l _ ↦ natDegree_mul_le.trans_lt ?_⟩
    have hXl : (X ^ l.1 : E[X]).natDegree ≤ L - 1 :=
      (natDegree_X_pow_le _).trans (Nat.le_sub_one_of_lt l.isLt)
    have hinner : (∑ m₁ ∈ range (m.1 + 1), ∑ m₂ ∈ range (m.1 + 1 - m₁),
        hasseDeriv m₁ (uOf a j r l) *
          (if j.1 = 0 then (if m₂ = 0 then fE ^ m.1 else 0)
           else if hm2 : m₂ < M then C ε * fE ^ (m.1 - m₂) * B_rad ⟨m₂, hm2⟩ else 0) *
          (if hm3 : m.1 - m₁ - m₂ < M then C (γ r ⟨m.1 - m₁ - m₂, hm3⟩) else 0)).natDegree ≤
        (K - 1) + m.1 * d := by
      refine (natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun m₁ hm₁ ↦ (natDegree_sum_le _ _).trans ?_⟩
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun m₂ hm₂ ↦ ?_⟩
      dsimp only [Function.comp_apply]
      have hm₁' : m₁ ≤ m.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm₁)
      have hm₂' : m₂ ≤ m.1 - m₁ := by have := Finset.mem_range.mp hm₂; omega
      refine natDegree_mul_le.trans ?_
      have hCdeg : (if hm3 : m.1 - m₁ - m₂ < M then C (γ r ⟨m.1 - m₁ - m₂, hm3⟩) else (0 : E[X])).natDegree = 0 := by
        split_ifs <;> simp
      rw [hCdeg, add_zero]
      refine natDegree_mul_le.trans (Nat.add_le_add ?_ ?_)
      · exact (natDegree_hasseDeriv_le _ _).trans ((Nat.sub_le _ _).trans
          (Nat.le_sub_one_of_lt (huOf_deg a j r l)))
      · split_ifs with hj0 hm20 hm2lt
        · exact natDegree_pow_le.trans (by rw [hfE_deg])
        · simp
        · refine natDegree_mul_le.trans ?_
          have h1 : (C ε * fE ^ (m.1 - m₂)).natDegree ≤ (m.1 - m₂) * d :=
            (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans (by rw [hfE_deg]))
          have h2 : (B_rad ⟨m₂, hm2lt⟩).natDegree ≤ m₂ * d := hB_rad_deg ⟨m₂, hm2lt⟩
          calc (C ε * fE ^ (m.1 - m₂)).natDegree + (B_rad ⟨m₂, hm2lt⟩).natDegree
              ≤ (m.1 - m₂) * d + m₂ * d := Nat.add_le_add h1 h2
            _ = m.1 * d := by rw [← add_mul, Nat.sub_add_cancel (by omega)]
        · simp
    omega
  let Φ : (Fin 2 × Fin p × Fin L × Fin K → E) →ₗ[E]
      (∀ m : Fin M, Fin (K + L + m.1 * d) → E) :=
    { toFun := fun a m idx ↦ (lowPoly a m).coeff idx.1
      map_add' := fun a₁ a₂ ↦ by
        funext m idx
        have hu_add : ∀ j r l, uOf (a₁ + a₂) j r l = uOf a₁ j r l + uOf a₂ j r l := fun j r l ↦ by
          simp only [uOf, Pi.add_apply, map_add, Finset.sum_add_distrib]
        have hlow_add : lowPoly (a₁ + a₂) m = lowPoly a₁ m + lowPoly a₂ m := by
          simp only [lowPoly, hu_add, map_add, add_mul, Finset.sum_add_distrib]
        rw [hlow_add, coeff_add]; rfl
      map_smul' := fun s a ↦ by
        funext m idx
        have hu_smul : ∀ j r l, uOf (s • a) j r l = s • uOf a j r l := fun j r l ↦ by
          simp only [uOf, Pi.smul_apply, smul_monomial, Finset.smul_sum]
        have hlow_smul : lowPoly (s • a) m = s • lowPoly a m := by
          simp only [lowPoly, hu_smul, map_smul, smul_mul_assoc, ← Finset.smul_sum]
        rw [hlow_smul, smul_eq_C_mul, coeff_C_mul]; rfl }
  have hfin_lt : Module.finrank E (∀ m : Fin M, Fin (K + L + m.1 * d) → E) <
      Module.finrank E (Fin 2 × Fin p × Fin L × Fin K → E) := by
    rw [Module.finrank_pi_fintype, Module.finrank_pi_fintype]
    simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, Fintype.card_prod, smul_eq_mul, mul_one]
    calc ∑ m : Fin M, (K + L + m.1 * d)
        < 2 * p * L * K := hdim_lt
      _ = 2 * (p * (L * K)) := by ring
  have hker_ne : LinearMap.ker Φ ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hfin_lt
  obtain ⟨a, ha_ker, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hlow_zero : ∀ m : Fin M, lowPoly a m = 0 := fun m ↦ by
    ext idx
    rw [coeff_zero]
    by_cases hidx : idx < K + L + m.1 * d
    · exact congrFun (congrFun (LinearMap.mem_ker.mp ha_ker) m) ⟨idx, hidx⟩
    · exact coeff_eq_zero_of_natDegree_lt ((hlow_deg a m).trans_le (not_lt.mp hidx))
  let W : E[X] := ∑ j : Fin 2, ∑ r : Fin p, ∑ l : Fin L,
    uOf a j r l * fE ^ (j.1 * ((q - 1) / 2)) * Z ^ r.1 * X ^ (l.1 * q)
  have hu_ne : ∃ j r l, uOf a j r l ≠ 0 := by
    obtain ⟨⟨j, r, l, t⟩, ht⟩ : ∃ x, a x ≠ 0 := by
      by_contra hall; push Not at hall; exact ha_ne (funext hall)
    refine ⟨j, r, l, fun h0 ↦ ht ?_⟩
    have hc := congrArg (fun P : E[X] ↦ P.coeff t.1) h0
    dsimp only [uOf] at hc
    rw [finsetSum_coeff, coeff_zero, Finset.sum_eq_single t
      (fun t' _ hne ↦ by simp [show t'.1 ≠ t.1 from fun e ↦ hne (Fin.ext e)])
      (fun hnot ↦ absurd (Finset.mem_univ _) hnot)] at hc
    simpa using hc
  have hW_ne : W ≠ 0 :=
    stepanov_mixed_aux_ne_zero hp3 hk hcard hf hnsq hb hK_sep (uOf a) (huOf_deg a) hu_ne
  -- Show `(X - C x) ^ M ∣ W` for every `x ∈ S`!
  have hdvd_S : ∀ x ∈ S, (X - C x) ^ M ∣ W := by
    intro x hx
    obtain ⟨hfx_pow, hZx⟩ := (Finset.mem_filter.mp hx).2
    have hfx_ne : fE.eval x ≠ 0 := fun h0 ↦ by
      have hpos : 0 < (q - 1) / 2 :=
        lt_of_lt_of_le (Nat.mul_pos hp.out.pos hQ_pos) (hM_ge.trans hM_lt_half)
      rw [h0, zero_pow hpos.ne'] at hfx_pow
      rcases hε with hε1 | hεm1
      · exact zero_ne_one (hfx_pow.trans hε1)
      · exact one_ne_zero (neg_eq_zero.mp (hfx_pow.trans hεm1).symm)
    refine X_sub_C_pow_dvd_of_forall_hasseDeriv_eval_eq_zero fun m hm ↦ ?_
    have hev : (fE.eval x) ^ m * (hasseDeriv m W).eval x = (lowPoly a ⟨m, hm⟩).eval x := by
      dsimp only [W, lowPoly]
      rw [map_sum, eval_finset_sum, eval_finset_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_sum, eval_finset_sum, eval_finset_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_sum, eval_finset_sum, eval_finset_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦
        stepanov_mixed_hasseDeriv_term_eval hm hM_lt_q B_rad hB_rad_eq
          (zCoeff r) (hzCoeff r) hfx_pow hZx j
    rw [hlow_zero ⟨m, hm⟩, eval_zero] at hev
    exact (mul_eq_zero.mp hev).resolve_left (pow_ne_zero m hfx_ne)
  have hmul_le : M * S.card ≤ W.natDegree :=
    card_mul_le_natDegree_of_forall_X_sub_C_pow_dvd hW_ne hdvd_S
  clear lowPoly Φ ha_ker ha_ne hlow_zero hu_ne hW_ne hdvd_S B_rad hB_rad_deg hB_rad_eq
    zCoeff hzCoeff γ hlow_deg hfin_lt hker_ne
  have hW_deg : W.natDegree ≤ (Q + d + 1) * q := by
    refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun j _ ↦ (natDegree_sum_le _ _).trans ?_⟩
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun r _ ↦ (natDegree_sum_le _ _).trans ?_⟩
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun l _ ↦ ?_⟩
    dsimp only [Function.comp_apply]
    have h1 : (uOf a j r l).natDegree ≤ K := (huOf_deg a j r l).le
    have h2 : (fE ^ (j.1 * ((q - 1) / 2))).natDegree ≤ j.1 * ((q - 1) / 2) * d :=
      natDegree_pow_le.trans (by rw [hfE_deg])
    have h3 : (Z ^ r.1).natDegree ≤ r.1 * p ^ (2 * k - 1) :=
      natDegree_pow_le.trans (by rw [hZdeg])
    have h4 : ((X : E[X]) ^ (l.1 * q)).natDegree ≤ l.1 * q := natDegree_X_pow_le _
    have hdeg_term :
        (uOf a j r l * fE ^ (j.1 * ((q - 1) / 2)) * Z ^ r.1 * X ^ (l.1 * q)).natDegree ≤
        K + j.1 * ((q - 1) / 2) * d + r.1 * p ^ (2 * k - 1) + l.1 * q :=
      natDegree_mul_le.trans (Nat.add_le_add
        (natDegree_mul_le.trans (Nat.add_le_add
          (natDegree_mul_le.trans (Nat.add_le_add h1 h2)) h3)) h4)
    have hK_q : K ≤ q := Nat.div_le_self q (4 * p)
    have hj_le : j.1 * ((q - 1) / 2) * d ≤ d * q := by
      have hj1 : j.1 ≤ 1 := Nat.lt_succ_iff.mp j.isLt
      have hhalf : (q - 1) / 2 ≤ q := (Nat.div_le_self _ 2).trans (Nat.sub_le q 1)
      have hjq : j.1 * ((q - 1) / 2) ≤ q :=
        (Nat.mul_le_mul hj1 hhalf).trans (by rw [one_mul])
      calc j.1 * ((q - 1) / 2) * d ≤ q * d := Nat.mul_le_mul_right d hjq
        _ = d * q := mul_comm _ _
    have hr_le : r.1 * p ^ (2 * k - 1) ≤ q := by
      calc r.1 * p ^ (2 * k - 1) ≤ p * p ^ (2 * k - 1) := Nat.mul_le_mul_right _ r.isLt.le
        _ = q := hqp
    have hl_le : l.1 * q ≤ (Q - 1) * q := Nat.mul_le_mul_right q (Nat.le_sub_one_of_lt l.isLt)
    calc (uOf a j r l * fE ^ (j.1 * ((q - 1) / 2)) * Z ^ r.1 * X ^ (l.1 * q)).natDegree
        ≤ K + j.1 * ((q - 1) / 2) * d + r.1 * p ^ (2 * k - 1) + l.1 * q := hdeg_term
      _ ≤ q + d * q + q + (Q - 1) * q :=
          Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hK_q hj_le) hr_le) hl_le
      _ = ((Q - 1) + 1) * q + d * q + q := by ring
      _ = Q * q + d * q + q := by rw [Nat.sub_add_cancel hQ_pos]
      _ = (Q + d + 1) * q := by ring
  have hnat : M * S.card ≤ (Q + d + 1) * q := hmul_le.trans hW_deg
  clear a W uOf huOf_deg hW_deg hmul_le
  have hM_real : ((p : ℝ) * (Q : ℝ)) ≤ (M : ℝ) := by exact_mod_cast hM_ge
  have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (by positivity) hM_real
  have hM_eq_r : (M : ℝ) = 2 * (p : ℝ) * (Q : ℝ) - (Δ : ℝ) := by
    rw [Nat.cast_sub hΔ_le_2pQ]; push_cast; ring
  have hq_r : (q : ℝ) = (Q : ℝ) * (Q : ℝ) := by exact_mod_cast hq_eq
  have hmul_r : (M : ℝ) * (S.card : ℝ) ≤ ((Q : ℝ) + (d : ℝ) + 1) * (q : ℝ) := by
    exact_mod_cast hnat
  have hp_pos_r : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hdiff : (M : ℝ) * ((S.card : ℝ) - (q : ℝ) / (2 * (p : ℝ))) ≤
      ((d : ℝ) + 1 + (Δ : ℝ) / (2 * (p : ℝ))) * (q : ℝ) := by
    have h1 : (M : ℝ) * ((q : ℝ) / (2 * (p : ℝ))) =
        (Q : ℝ) * (q : ℝ) - ((Δ : ℝ) / (2 * (p : ℝ))) * (q : ℝ) := by
      rw [hM_eq_r]; field_simp [hp_pos_r.ne']
    linarith
  have hΔ_div : (Δ : ℝ) / (2 * (p : ℝ)) = 10 * (p : ℝ) + 10 * (d : ℝ) * (p : ℝ) ^ 2 := by
    dsimp only [Δ]; push_cast; field_simp [hp_pos_r.ne']; ring
  have hC_ge : ((d : ℝ) + 1 + (Δ : ℝ) / (2 * (p : ℝ))) ≤
      (p : ℝ) * ((d + 2 + 20 * p + 20 * d * p ^ 2 : ℕ) : ℝ) := by
    rw [hΔ_div]; push_cast
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hp2 : (0 : ℝ) ≤ (p : ℝ) ^ 2 := by positivity
    have hmul : (1 : ℝ) * ((d : ℝ) + 1 + 10 * p + 10 * d * p ^ 2) ≤
        (p : ℝ) * ((d : ℝ) + 2 + 20 * p + 20 * d * p ^ 2) :=
      mul_le_mul hp1 (by nlinarith) (by positivity) (by positivity)
    linarith
  have hfinal : (M : ℝ) * ((S.card : ℝ) - (q : ℝ) / (2 * (p : ℝ))) ≤
      (M : ℝ) * (((d + 2 + 20 * p + 20 * d * p ^ 2 : ℕ) : ℝ) * (Q : ℝ)) := by
    calc (M : ℝ) * ((S.card : ℝ) - (q : ℝ) / (2 * (p : ℝ)))
        ≤ ((d : ℝ) + 1 + (Δ : ℝ) / (2 * (p : ℝ))) * (q : ℝ) := hdiff
      _ ≤ ((p : ℝ) * ((d + 2 + 20 * p + 20 * d * p ^ 2 : ℕ) : ℝ)) * ((Q : ℝ) * (Q : ℝ)) := by
          rw [hq_r]; exact mul_le_mul_of_nonneg_right hC_ge (by positivity)
      _ = ((p : ℝ) * (Q : ℝ)) * (((d + 2 + 20 * p + 20 * d * p ^ 2 : ℕ) : ℝ) * (Q : ℝ)) := by ring
      _ ≤ (M : ℝ) * (((d + 2 + 20 * p + 20 * d * p ^ 2 : ℕ) : ℝ) * (Q : ℝ)) :=
          mul_le_mul_of_nonneg_right hM_real (by positivity)
  linarith [le_of_mul_le_mul_left hfinal hM_pos]

/-- **Elementary Stepanov Level-Set Upper Bound for Pure (`b = 0`) Quadratic Character over `𝔽_{p^{2k}}`:** -/
private lemma stepanov_pure_level_card_le {p k : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    {E : Type*} [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod p) E]
    (hcard : Fintype.card E = p ^ (2 * k))
    {f : (ZMod p)[X]} (hf : f.Monic) (hnsq : ¬ IsSquare f)
    (hQ_big : 40 + 40 * f.natDegree ≤ p ^ k)
    (ε : E) (hε : ε = 1 ∨ ε = -1) :
    let fE : E[X] := f.map (algebraMap (ZMod p) E)
    let q : ℕ := Fintype.card E
    let S : Finset E := Finset.univ.filter fun x ↦ (fE.eval x) ^ ((q - 1) / 2) = ε
    (S.card : ℝ) ≤ (q : ℝ) / 2 + ((f.natDegree + 2 + 20 + 20 * f.natDegree : ℕ) : ℝ) * ((p ^ k : ℕ) : ℝ) := by
  intro fE q S
  set d := f.natDegree
  set Q := p ^ k
  set Δ := 20 + 20 * d
  set L := Q
  set M := 2 * Q - Δ
  set K := q / 4
  have hq_card : q = p ^ (2 * k) := hcard
  have hq_eq : q = Q * Q := by
    rw [hq_card, show 2 * k = k + k by omega, pow_add]
  have hfE_deg : fE.natDegree = d := hf.natDegree_map _
  have hQ_pos : 0 < Q := pow_pos hp.out.pos k
  have hM_ge : Q ≤ M := by omega
  have hM_le : M ≤ 2 * Q := Nat.sub_le _ _
  have hM_lt_half : M ≤ (q - 1) / 2 := by
    have : 4 * Q + 2 ≤ Q * Q := by
      have : 4 + 2 ≤ Q := by omega
      calc 4 * Q + 2 ≤ (4 + 2) * Q := by nlinarith
        _ ≤ Q * Q := Nat.mul_le_mul_right Q this
    omega
  have hM_lt_q : M < q := by omega
  have hK_ge : q ≤ 5 * K := by
    have hdiv := Nat.div_add_mod q 4
    have hmod : q % 4 < 4 := Nat.mod_lt q (by decide)
    have hq_big : 20 ≤ q := by
      calc 20 ≤ 40 := by decide
        _ ≤ Q := by omega
        _ ≤ Q * Q := Nat.le_mul_self Q
        _ = q := hq_eq.symm
    omega
  have hK_le : 4 * K ≤ q := Nat.mul_div_le q 4
  have hK_pos : 1 ≤ K := by omega
  have hK_sep : 2 * K + d < q := by
    have : 2 * d < q := by
      have : 2 * d < Q := by omega
      calc 2 * d < Q := this
        _ ≤ Q * Q := Nat.le_mul_self Q
        _ = q := hq_eq.symm
    omega
  have hdim_lt : ∑ m : Fin M, (K + L + m.1 * d) < 2 * L * K := by
    have hsum_le : ∑ m : Fin M, (K + L + m.1 * d) ≤ M * (K + L) + d * M * M := by
      calc ∑ m : Fin M, (K + L + m.1 * d)
          ≤ ∑ _m : Fin M, (K + L + M * d) :=
            Finset.sum_le_sum fun m _ ↦ by
              have := Nat.mul_le_mul_right d m.isLt.le; omega
        _ = M * (K + L + M * d) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ = M * (K + L) + d * M * M := by ring
    have hML : M * L + d * M * M ≤ (2 + 4 * d) * q := by
      have h1 : M * L ≤ 2 * q := by
        calc M * L ≤ (2 * Q) * Q := Nat.mul_le_mul_right Q hM_le
          _ = 2 * q := by rw [hq_eq]; ring
      have h2 : d * M * M ≤ 4 * d * q := by
        calc d * M * M ≤ d * (2 * Q) * (2 * Q) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left d hM_le) hM_le
          _ = 4 * d * q := by rw [hq_eq]; ring
      linarith
    have hΔK : (2 + 4 * d) * q < Δ * K := by
      have h5 : 5 * ((2 + 4 * d) * q) < 5 * (Δ * K) := by
        have hq_pos : 0 < q := by rw [hq_eq]; exact Nat.mul_pos hQ_pos hQ_pos
        have : 10 + 20 * d < Δ := by omega
        calc 5 * ((2 + 4 * d) * q) = (10 + 20 * d) * q := by ring
          _ < Δ * q := Nat.mul_lt_mul_of_pos_right this hq_pos
          _ ≤ Δ * (5 * K) := Nat.mul_le_mul_left Δ hK_ge
          _ = 5 * (Δ * K) := by ring
      omega
    have hvars_sub : 2 * L * K = M * K + Δ * K := by
      have : M + Δ = 2 * Q := Nat.sub_add_cancel (by omega)
      calc 2 * L * K = (2 * Q) * K := rfl
        _ = (M + Δ) * K := by rw [this]
        _ = M * K + Δ * K := Nat.add_mul _ _ _
    linarith
  choose B_rad hB_rad_deg hB_rad_eq using fun m : Fin M ↦
    exists_mul_hasseDeriv_pow_eq fE (le_trans m.isLt.le hM_lt_half)
  let uOf : (Fin 2 × Fin L × Fin K → E) → Fin 2 → Fin L → E[X] :=
    fun a j l ↦ ∑ t : Fin K, monomial t.1 (a (j, l, t))
  have huOf_deg : ∀ a j l, (uOf a j l).natDegree < K := fun a j l ↦ by
    refine (natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    exact ⟨hK_pos, fun t _ ↦ (natDegree_monomial_le _).trans_lt t.isLt⟩
  let lowPoly : (Fin 2 × Fin L × Fin K → E) → Fin M → E[X] := fun a m ↦
    ∑ j : Fin 2, ∑ l : Fin L,
      (∑ m₁ ∈ range (m.1 + 1),
        hasseDeriv m₁ (uOf a j l) *
          (if j.1 = 0 then (if m.1 - m₁ = 0 then fE ^ m.1 else 0)
           else if hm2 : m.1 - m₁ < M then C ε * fE ^ m₁ * B_rad ⟨m.1 - m₁, hm2⟩ else 0)) * X ^ l.1
  have hlow_deg : ∀ a (m : Fin M), (lowPoly a m).natDegree < K + L + m.1 * d := by
    intro a m
    refine (natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    refine ⟨by omega, fun j _ ↦ (natDegree_sum_le _ _).trans_lt ?_⟩
    rw [Finset.fold_max_lt]
    refine ⟨by omega, fun l _ ↦ natDegree_mul_le.trans_lt ?_⟩
    have hXl : (X ^ l.1 : E[X]).natDegree ≤ L - 1 :=
      (natDegree_X_pow_le _).trans (Nat.le_sub_one_of_lt l.isLt)
    have hinner : (∑ m₁ ∈ range (m.1 + 1),
        hasseDeriv m₁ (uOf a j l) *
          (if j.1 = 0 then (if m.1 - m₁ = 0 then fE ^ m.1 else 0)
           else if hm2 : m.1 - m₁ < M then C ε * fE ^ m₁ * B_rad ⟨m.1 - m₁, hm2⟩ else 0)).natDegree ≤
        (K - 1) + m.1 * d := by
      refine (natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun m₁ hm₁ ↦ natDegree_mul_le.trans (Nat.add_le_add ?_ ?_)⟩
      · exact (natDegree_hasseDeriv_le _ _).trans ((Nat.sub_le _ _).trans
          (Nat.le_sub_one_of_lt (huOf_deg a j l)))
      · have hm₁' : m₁ ≤ m.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm₁)
        split_ifs with hj0 hm20 hm2lt
        · exact natDegree_pow_le.trans (by rw [hfE_deg])
        · simp
        · refine natDegree_mul_le.trans ?_
          have h1 : (C ε * fE ^ m₁).natDegree ≤ m₁ * d :=
            (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans (by rw [hfE_deg]))
          have h2 : (B_rad ⟨m.1 - m₁, hm2lt⟩).natDegree ≤ (m.1 - m₁) * d :=
            (hB_rad_deg ⟨m.1 - m₁, hm2lt⟩).trans (by rw [hfE_deg])
          calc (C ε * fE ^ m₁).natDegree + (B_rad ⟨m.1 - m₁, hm2lt⟩).natDegree
              ≤ m₁ * d + (m.1 - m₁) * d := Nat.add_le_add h1 h2
            _ = m.1 * d := by rw [← add_mul, Nat.add_sub_of_le hm₁']
        · simp
    omega
  let Φ : (Fin 2 × Fin L × Fin K → E) →ₗ[E] (∀ m : Fin M, Fin (K + L + m.1 * d) → E) :=
    { toFun := fun a m idx ↦ (lowPoly a m).coeff idx.1
      map_add' := fun a₁ a₂ ↦ by
        funext m idx
        have hu_add : ∀ j l, uOf (a₁ + a₂) j l = uOf a₁ j l + uOf a₂ j l := fun j l ↦ by
          simp only [uOf, Pi.add_apply, map_add, Finset.sum_add_distrib]
        have hlow_add : lowPoly (a₁ + a₂) m = lowPoly a₁ m + lowPoly a₂ m := by
          simp only [lowPoly, hu_add, map_add, add_mul, Finset.sum_add_distrib]
        rw [hlow_add, coeff_add]; rfl
      map_smul' := fun s a ↦ by
        funext m idx
        have hu_smul : ∀ j l, uOf (s • a) j l = s • uOf a j l := fun j l ↦ by
          simp only [uOf, Pi.smul_apply, smul_monomial, Finset.smul_sum]
        have hlow_smul : lowPoly (s • a) m = s • lowPoly a m := by
          simp only [lowPoly, hu_smul, map_smul, smul_mul_assoc, ← Finset.smul_sum]
        rw [hlow_smul, smul_eq_C_mul, coeff_C_mul]; rfl }
  have hfin_lt : Module.finrank E (∀ m : Fin M, Fin (K + L + m.1 * d) → E) <
      Module.finrank E (Fin 2 × Fin L × Fin K → E) := by
    rw [Module.finrank_pi_fintype, Module.finrank_pi_fintype]
    simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, Fintype.card_prod, smul_eq_mul, mul_one]
    calc ∑ m : Fin M, (K + L + m.1 * d) < 2 * L * K := hdim_lt
      _ = 2 * (L * K) := by ring
  have hker_ne : LinearMap.ker Φ ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hfin_lt
  obtain ⟨a, ha_ker, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hlow_zero : ∀ m : Fin M, lowPoly a m = 0 := fun m ↦ by
    ext idx; rw [coeff_zero]
    by_cases hidx : idx < K + L + m.1 * d
    · exact congrFun (congrFun (LinearMap.mem_ker.mp ha_ker) m) ⟨idx, hidx⟩
    · exact coeff_eq_zero_of_natDegree_lt ((hlow_deg a m).trans_le (not_lt.mp hidx))
  let W : E[X] := ∑ j : Fin 2, ∑ l : Fin L, uOf a j l * fE ^ (j.1 * ((q - 1) / 2)) * X ^ (l.1 * q)
  have hu_ne : ∃ j l, uOf a j l ≠ 0 := by
    obtain ⟨⟨j, l, t⟩, ht⟩ : ∃ x, a x ≠ 0 := by
      by_contra hall; push Not at hall; exact ha_ne (funext hall)
    refine ⟨j, l, fun h0 ↦ ht ?_⟩
    have hc := congrArg (fun P : E[X] ↦ P.coeff t.1) h0
    dsimp only [uOf] at hc
    rw [finsetSum_coeff, coeff_zero, Finset.sum_eq_single t
      (fun t' _ hne ↦ by simp [show t'.1 ≠ t.1 from fun e ↦ hne (Fin.ext e)])
      (fun hnot ↦ absurd (Finset.mem_univ _) hnot)] at hc
    simpa using hc
  have hW_ne : W ≠ 0 :=
    stepanov_pure_aux_ne_zero hp3 hcard hf hnsq hK_sep (uOf a) (huOf_deg a) hu_ne
  have hdvd_S : ∀ x ∈ S, (X - C x) ^ M ∣ W := by
    intro x hx
    have hfx_pow : (fE.eval x) ^ ((q - 1) / 2) = ε := (Finset.mem_filter.mp hx).2
    have hfx_ne : fE.eval x ≠ 0 := fun h0 ↦ by
      have hpos : 0 < (q - 1) / 2 := lt_of_lt_of_le hQ_pos (hM_ge.trans hM_lt_half)
      rw [h0, zero_pow hpos.ne'] at hfx_pow
      rcases hε with hε1 | hεm1
      · exact zero_ne_one (hfx_pow.trans hε1)
      · exact one_ne_zero (neg_eq_zero.mp (hfx_pow.trans hεm1).symm)
    refine X_sub_C_pow_dvd_of_forall_hasseDeriv_eval_eq_zero fun m hm ↦ ?_
    have hev : (fE.eval x) ^ m * (hasseDeriv m W).eval x = (lowPoly a ⟨m, hm⟩).eval x := by
      have hxq : x ^ q = x := FiniteField.pow_card x
      dsimp only [W, lowPoly]
      simp_rw [map_sum, eval_finset_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      have hcomp : (X : E[X]) ^ (l.1 * q) = (X ^ l.1).comp (X ^ q) := by
        rw [X_pow_comp, ← pow_mul, mul_comm]
      rw [mul_comm _ (X ^ (l.1 * q)), hcomp,
        hasseDeriv_comp_X_pow_card_mul (X ^ l.1) _ (lt_trans hm hM_lt_q),
        ← hcomp, eval_mul, eval_pow, eval_X, pow_mul', hxq, hasseDeriv_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a₁ b₁ ↦ hasseDeriv a₁ (uOf a j l) * hasseDeriv b₁ (fE ^ (j.1 * ((q - 1) / 2)))),
        eval_finset_sum, eval_mul, eval_finset_sum, eval_pow, eval_X,
        mul_comm (x ^ l.1), ← mul_assoc, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m₁ hm₁ ↦ ?_
      have hm₁' : m₁ ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm₁)
      have hm2_lt : m - m₁ < M := by omega
      simp only [hm2_lt, ↓reduceDIte]
      rw [eval_mul, eval_mul]
      fin_cases j
      · simp only [Fin.zero_eta, zero_mul, pow_zero, ↓reduceIte]
        rcases eq_or_ne (m - m₁) 0 with h0 | hne
        · simp only [h0, hasseDeriv_zero', eval_one, ↓reduceIte, eval_pow]; ring
        · rw [show (1 : E[X]) = monomial 0 1 by simp, hasseDeriv_monomial,
            Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hne)]
          simp [hne]
      · simp only [Fin.mk_one, one_mul, one_ne_zero, ↓reduceIte]
        have hrad_ev := congrArg (eval x) (hB_rad_eq ⟨m - m₁, hm2_lt⟩)
        simp only [eval_mul, eval_pow] at hrad_ev
        rw [hfx_pow] at hrad_ev
        have hpow_split : (fE.eval x) ^ m = (fE.eval x) ^ m₁ * (fE.eval x) ^ (m - m₁) := by
          rw [← pow_add, Nat.add_sub_of_le hm₁']
        rw [eval_mul, eval_mul, eval_C, eval_pow]
        calc (fE.eval x) ^ m *
              ((hasseDeriv m₁ (uOf a 1 l)).eval x *
                (hasseDeriv (m - m₁) (fE ^ ((q - 1) / 2))).eval x) * x ^ l.1
            = (hasseDeriv m₁ (uOf a 1 l)).eval x * (fE.eval x) ^ m₁ *
              ((fE.eval x) ^ (m - m₁) * (hasseDeriv (m - m₁) (fE ^ ((q - 1) / 2))).eval x) *
              x ^ l.1 := by rw [hpow_split]; ring
          _ = (hasseDeriv m₁ (uOf a 1 l)).eval x *
              (ε * (fE.eval x) ^ m₁ * (B_rad ⟨m - m₁, hm2_lt⟩).eval x) * x ^ l.1 := by
              rw [hrad_ev]; ring
    rw [hlow_zero ⟨m, hm⟩, eval_zero] at hev
    exact (mul_eq_zero.mp hev).resolve_left (pow_ne_zero m hfx_ne)
  have hmul_le := card_mul_le_natDegree_of_forall_X_sub_C_pow_dvd hW_ne hdvd_S
  have hW_deg : W.natDegree ≤ (Q + d + 1) * q := by
    refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun j _ ↦ (natDegree_sum_le _ _).trans ?_⟩
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun l _ ↦ natDegree_mul_le.trans ?_⟩
    refine (Nat.add_le_add (natDegree_mul_le.trans
      (Nat.add_le_add (huOf_deg a j l).le (natDegree_pow_le.trans (by rw [hfE_deg]))))
      (natDegree_X_pow_le _)).trans ?_
    have hj_le : j.1 * ((q - 1) / 2) * d ≤ d * q := by
      have hj1 : j.1 ≤ 1 := by omega
      have hhalf : (q - 1) / 2 ≤ q := by omega
      have hjq : j.1 * ((q - 1) / 2) ≤ q :=
        (Nat.mul_le_mul hj1 hhalf).trans (by rw [one_mul])
      calc j.1 * ((q - 1) / 2) * d ≤ q * d := Nat.mul_le_mul_right d hjq
        _ = d * q := mul_comm _ _
    have hl_le : l.1 * q ≤ (Q - 1) * q := Nat.mul_le_mul_right q (Nat.le_sub_one_of_lt l.isLt)
    have hQ1 : (Q - 1) * q + q = Q * q := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hQ_pos]
    linarith
  have hM_real : (Q : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge
  have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (by positivity) hM_real
  have hM_eq_r : (M : ℝ) = 2 * (Q : ℝ) - (Δ : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hq_r : (q : ℝ) = (Q : ℝ) * (Q : ℝ) := by exact_mod_cast hq_eq
  have hmul_r : (M : ℝ) * (S.card : ℝ) ≤ ((Q : ℝ) + (d : ℝ) + 1) * (q : ℝ) := by
    exact_mod_cast (hmul_le.trans hW_deg)
  have hdiff : (M : ℝ) * ((S.card : ℝ) - (q : ℝ) / 2) ≤ ((d : ℝ) + 1 + (Δ : ℝ) / 2) * (q : ℝ) := by
    have h1 : (M : ℝ) * ((q : ℝ) / 2) = (Q : ℝ) * (q : ℝ) - ((Δ : ℝ) / 2) * (q : ℝ) := by
      rw [hM_eq_r]; ring
    linarith
  have hC_ge : (d : ℝ) + 1 + (Δ : ℝ) / 2 ≤ ((d + 2 + 20 + 20 * d : ℕ) : ℝ) := by
    dsimp only [Δ]; push_cast; linarith
  have hfinal : (M : ℝ) * ((S.card : ℝ) - (q : ℝ) / 2) ≤
      (M : ℝ) * (((d + 2 + 20 + 20 * d : ℕ) : ℝ) * (Q : ℝ)) := by
    calc (M : ℝ) * ((S.card : ℝ) - (q : ℝ) / 2)
        ≤ ((d : ℝ) + 1 + (Δ : ℝ) / 2) * (q : ℝ) := hdiff
      _ ≤ ((d + 2 + 20 + 20 * d : ℕ) : ℝ) * ((Q : ℝ) * (Q : ℝ)) := by
          rw [hq_r]; exact mul_le_mul_of_nonneg_right hC_ge (by positivity)
      _ = (Q : ℝ) * (((d + 2 + 20 + 20 * d : ℕ) : ℝ) * (Q : ℝ)) := by ring
      _ ≤ (M : ℝ) * (((d + 2 + 20 + 20 * d : ℕ) : ℝ) * (Q : ℝ)) :=
          mul_le_mul_of_nonneg_right hM_real (by positivity)
  linarith [le_of_mul_le_mul_left hfinal hM_pos]

/-! ### Section 3B: Frobenius Trace and Extension Character-Sum Bound `‖S_{2k}‖ ≤ A(p, d) · p ^ k` -/

/-- For a finite extension `E / ZMod p` of cardinality `p ^ m` (`m ≥ 1`), the Frobenius trace
`∑ i ∈ range m, x ^ (p ^ i)` lies in the prime subfield `algebraMap (ZMod p) E`. -/
private lemma exists_algebraMap_eq_sum_pow_card {p m : ℕ} [hp : Fact p.Prime] (_hm : 1 ≤ m)
    {E : Type*} [Field E] [Fintype E] [Algebra (ZMod p) E]
    (hcard : Fintype.card E = p ^ m) (x : E) :
    ∃ t : ZMod p, algebraMap (ZMod p) E t = ∑ i ∈ range m, x ^ (p ^ i) := by
  classical
  have : CharP E p := charP_of_injective_algebraMap (algebraMap (ZMod p) E).injective p
  set y : E := ∑ i ∈ range m, x ^ (p ^ i)
  have hsum_pow : ∀ (s : Finset ℕ) (g : ℕ → E), (∑ i ∈ s, g i) ^ p = ∑ i ∈ s, (g i) ^ p := by
    intro s g
    induction s using Finset.induction with
    | empty => simp [zero_pow hp.out.ne_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, add_pow_char, ih, Finset.sum_insert ha]
  have hyp : y ^ p = y := by
    have h1 : y ^ p = ∑ i ∈ range m, x ^ (p ^ (i + 1)) := by
      dsimp only [y]
      rw [hsum_pow]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← pow_mul, ← pow_succ]
    have h2 : x ^ (p ^ 0) + ∑ i ∈ range m, x ^ (p ^ (i + 1)) =
        (∑ i ∈ range m, x ^ (p ^ i)) + x ^ (p ^ m) := by
      have hsucc := Finset.sum_range_succ' (fun i ↦ x ^ (p ^ i)) m
      have hsucc2 := Finset.sum_range_succ (fun i ↦ x ^ (p ^ i)) m
      calc x ^ (p ^ 0) + ∑ i ∈ range m, x ^ (p ^ (i + 1))
          = (∑ i ∈ range m, x ^ (p ^ (i + 1))) + x ^ (p ^ 0) := add_comm _ _
        _ = ∑ i ∈ range (m + 1), x ^ (p ^ i) := hsucc.symm
        _ = (∑ i ∈ range m, x ^ (p ^ i)) + x ^ (p ^ m) := hsucc2
    have hxm : x ^ (p ^ m) = x ^ (p ^ 0) := by
      rw [pow_zero, pow_one, ← hcard]; exact FiniteField.pow_card x
    rw [hxm] at h2
    have h3 : ∑ i ∈ range m, x ^ (p ^ (i + 1)) = ∑ i ∈ range m, x ^ (p ^ i) :=
      add_left_cancel (h2.trans (add_comm _ _))
    exact h1.trans h3
  set R : Finset E := Finset.univ.image (algebraMap (ZMod p) E)
  set P : E[X] := X ^ p - X
  have hP_deg : P.natDegree = p := natDegree_X_pow_sub_X hp.out.one_lt
  have hP_ne : P ≠ 0 := by
    intro h0; have := congrArg natDegree h0; rw [hP_deg, natDegree_zero] at this; exact hp.out.ne_zero this
  have hR_sub : R ⊆ P.roots.toFinset := by
    intro z hz
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hz
    rw [Multiset.mem_toFinset, mem_roots hP_ne, IsRoot.def, eval_sub, eval_pow, eval_X,
      ← map_pow, ZMod.pow_card, sub_self]
  have hR_card : R.card = p := by
    rw [Finset.card_image_of_injective _ (algebraMap (ZMod p) E).injective, Finset.card_univ,
      ZMod.card]
  have hroots_card : P.roots.toFinset.card ≤ p :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans_eq hP_deg)
  have hEq : R = P.roots.toFinset := Finset.eq_of_subset_of_card_le hR_sub (hroots_card.trans_eq hR_card.symm)
  have hy_mem : y ∈ P.roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hP_ne, IsRoot.def, eval_sub, eval_pow, eval_X, hyp, sub_self]
  rw [← hEq] at hy_mem
  obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hy_mem
  exact ⟨t, ht⟩

/-- Unique `ZMod p` element whose image in `E` equals `∑ i ∈ range m, x ^ (p ^ i)`. -/
private noncomputable def frobTraceZMod {p : ℕ} [Fact p.Prime] {E : Type*} [Field E] [Fintype E]
    [Algebra (ZMod p) E] (m : ℕ) (x : E) : ZMod p := by
  classical
  exact if h : ∃ t : ZMod p, algebraMap (ZMod p) E t = ∑ i ∈ range m, x ^ (p ^ i)
        then Classical.choose h else 0

private lemma algebraMap_frobTraceZMod {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m)
    {E : Type*} [Field E] [Fintype E] [Algebra (ZMod p) E]
    (hcard : Fintype.card E = p ^ m) (x : E) :
    algebraMap (ZMod p) E (frobTraceZMod m x) = ∑ i ∈ range m, x ^ (p ^ i) := by
  classical
  have h := exists_algebraMap_eq_sum_pow_card hm hcard x
  unfold frobTraceZMod
  rw [dite_eq_left h]
  exact Classical.choose_spec h

private lemma algebraMap_mul_frobTraceZMod {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m)
    {E : Type*} [Field E] [Fintype E] [Algebra (ZMod p) E]
    (hcard : Fintype.card E = p ^ m) (b : ZMod p) (x : E) :
    algebraMap (ZMod p) E (b * frobTraceZMod m x) =
      (frobTracePoly p m (algebraMap (ZMod p) E b)).eval x := by
  rw [map_mul, algebraMap_frobTraceZMod hm hcard x, Finset.mul_sum]
  dsimp only [frobTracePoly]
  rw [eval_finset_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [eval_mul, eval_C, eval_pow, eval_X]

private lemma frobTraceZMod_one {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    frobTraceZMod 1 x = x := by
  have h := algebraMap_frobTraceZMod (p := p) (m := 1) (E := ZMod p) le_rfl
    (by rw [ZMod.card, pow_one]) x
  simpa using h

/-- Mixed quadratic–additive character sum over a finite extension `E / ZMod p` of degree `m`. -/
private noncomputable def extCharSum {p : ℕ} [Fact p.Prime] {E : Type*} [Field E] [Fintype E]
    [DecidableEq E] [Algebra (ZMod p) E] (m : ℕ) (f : (ZMod p)[X]) (b : ZMod p) : ℂ :=
  ∑ x : E, (quadraticChar E ((f.map (algebraMap (ZMod p) E)).eval x) : ℂ) *
    (ZMod.stdAddChar (b * frobTraceZMod m x) : ℂ)

private lemma extCharSum_one {p : ℕ} [Fact p.Prime] (f : (ZMod p)[X]) (b : ZMod p) :
    extCharSum (E := ZMod p) 1 f b =
      ∑ x : ZMod p, (quadraticChar (ZMod p) (f.eval x) : ℂ) * (ZMod.stdAddChar (b * x) : ℂ) := by
  unfold extCharSum
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [frobTraceZMod_one, Algebra.algebraMap_self, Polynomial.map_id]

/-- Helper: in any finite field `E` of odd prime characteristic `p ≥ 3`, `Fintype.card E / 2 = (Fintype.card E - 1) / 2`,
and `quadraticChar E y` agrees with the Euler power `y ^ ((q - 1) / 2)`. -/
private lemma quadraticChar_eq_euler_of_odd_card {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    {E : Type*} [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod p) E] (y : E) :
    let q := Fintype.card E
    (y = 0 → quadraticChar E y = 0) ∧
    (y ≠ 0 →
      (y ^ ((q - 1) / 2) = 1 ∨ y ^ ((q - 1) / 2) = -1) ∧
      (y ^ ((q - 1) / 2) = 1 → quadraticChar E y = 1) ∧
      (y ^ ((q - 1) / 2) = -1 → quadraticChar E y = -1)) := by
  intro q
  have hchar : CharP E p := charP_of_injective_algebraMap (algebraMap (ZMod p) E).injective p
  have hrc : ringChar E ≠ 2 := by rw [ringChar.eq E p]; omega
  have hq_odd : q % 2 = 1 := by
    have hq_pow : q = p ^ Module.finrank (ZMod p) E := by
      dsimp only [q]
      rw [Module.card_eq_pow_finrank (K := ZMod p) (V := E), ZMod.card]
    have hp_odd : p % 2 = 1 := by rcases hp.out.eq_two_or_odd with rfl | h <;> omega
    rw [hq_pow, Nat.pow_mod, hp_odd, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 2)]
  have hdiv : q / 2 = (q - 1) / 2 := by omega
  have hneg_ne : (-1 : E) ≠ 1 := by
    intro h
    have h2 : (2 : E) = 0 := by linear_combination -h
    have h2p : p ∣ 2 := (CharP.cast_eq_zero_iff E p 2).mp (by simpa using h2)
    have := Nat.le_of_dvd (by decide) h2p; omega
  refine ⟨fun h0 ↦ h0 ▸ quadraticChar_zero, fun hne ↦ ?_⟩
  have hdich : y ^ ((q - 1) / 2) = 1 ∨ y ^ ((q - 1) / 2) = -1 := by
    rw [← hdiv]; exact FiniteField.pow_dichotomy hrc hne
  refine ⟨hdich, fun h1 ↦ ?_, fun hm1 ↦ ?_⟩
  · rw [quadraticChar_eq_pow_of_char_ne_two hrc hne, hdiv, ite_eq_left h1]
  · rw [quadraticChar_eq_pow_of_char_ne_two hrc hne, hdiv, ite_eq_right (hm1.symm ▸ hneg_ne)]

/-- **Stepanov Even-Extension Character-Sum Bound (`‖S_{2k}‖ ≤ A(p, d) · p ^ k`):**
For every odd prime `p ≥ 3`, monic non-square `f : (ZMod p)[X]`, ANY `b : ZMod p`, and every
`k ≥ 1` with `p ^ k ≥ 40 * p ^ 2 + 40 * f.natDegree * p ^ 3`, the mixed character sum over any
extension `E / ZMod p` of cardinality `p ^ (2 * k)` satisfies `‖extCharSum (2 * k) f b‖ ≤ A · p ^ k`
with `A` depending ONLY on `p` and `f.natDegree` (independent of `k`!). -/
private lemma norm_extCharSum_even_le {p k : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) (hk : 1 ≤ k)
    {E : Type*} [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod p) E]
    (hcard : Fintype.card E = p ^ (2 * k))
    {f : (ZMod p)[X]} (hf : f.Monic) (hnsq : ¬ IsSquare f) (b : ZMod p)
    (hQ_big : 40 * p ^ 2 + 40 * f.natDegree * p ^ 3 ≤ p ^ k) :
    ‖extCharSum (E := E) (2 * k) f b‖ ≤
      ((2 * p ^ 2 * (f.natDegree + 2 + 20 * p + 20 * f.natDegree * p ^ 2) +
        p * f.natDegree + 2 * (f.natDegree + 2 + 20 + 20 * f.natDegree) + f.natDegree : ℕ) : ℝ) *
        ((p ^ k : ℕ) : ℝ) := by
  classical
  set fE : E[X] := f.map (algebraMap (ZMod p) E)
  set q : ℕ := Fintype.card E
  set d : ℕ := f.natDegree
  set Q : ℕ := p ^ k
  have hQ_pos : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.one_le_pow k p hp.out.pos
  have hfE_ne : fE ≠ 0 := (hf.map _).ne_zero
  have hfE_deg : fE.natDegree = d := hf.natDegree_map _
  set S_zero : Finset E := Finset.univ.filter fun x ↦ fE.eval x = 0
  have hS_zero_le : S_zero.card ≤ d := by
    have hsub : S_zero ⊆ fE.roots.toFinset := fun x hx ↦ by
      rw [Multiset.mem_toFinset, mem_roots hfE_ne, IsRoot.def]
      exact (Finset.mem_filter.mp hx).2
    exact (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' fE).trans_eq hfE_deg))
  have hneg_ne : (-1 : E) ≠ 1 := by
    have : CharP E p := charP_of_injective_algebraMap (algebraMap (ZMod p) E).injective p
    intro h
    have h2 : (2 : E) = 0 := by linear_combination -h
    have h2p : p ∣ 2 := (CharP.cast_eq_zero_iff E p 2).mp (by simpa using h2)
    have := Nat.le_of_dvd (by decide) h2p; omega
  rcases eq_or_ne b 0 with rfl | hb
  · -- Pure multiplicative case `b = 0`.
    set S_pos : Finset E := Finset.univ.filter fun x ↦ (fE.eval x) ^ ((q - 1) / 2) = 1
    set S_neg : Finset E := Finset.univ.filter fun x ↦ (fE.eval x) ^ ((q - 1) / 2) = -1
    have hQ_pure : 40 + 40 * d ≤ Q := by
      have hp2 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.out.pos
      have hp3' : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p hp.out.pos
      calc 40 + 40 * d ≤ 40 * p ^ 2 + 40 * d * p ^ 3 := by nlinarith
        _ ≤ Q := hQ_big
    have hpos_le : (S_pos.card : ℝ) ≤ (q : ℝ) / 2 + ((d + 2 + 20 + 20 * d : ℕ) : ℝ) * (Q : ℝ) :=
      stepanov_pure_level_card_le hp3 hcard hf hnsq hQ_pure 1 (Or.inl rfl)
    have hneg_le : (S_neg.card : ℝ) ≤ (q : ℝ) / 2 + ((d + 2 + 20 + 20 * d : ℕ) : ℝ) * (Q : ℝ) :=
      stepanov_pure_level_card_le hp3 hcard hf hnsq hQ_pure (-1) (Or.inr rfl)
    have hpart_sum : S_pos.card + S_neg.card + S_zero.card = q := by
      have hdisj_pn : Disjoint S_pos S_neg := Finset.disjoint_filter.mpr fun x _ h1 h2 ↦
        hneg_ne (h2.symm.trans h1)
      have hpos_half : 0 < (q - 1) / 2 := by
        have hq_ge : 3 ≤ q := by
          rw [hcard]
          calc 3 ≤ p := hp3
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ (2 * k) := Nat.pow_le_pow_right hp.out.pos (by omega)
        omega
      have hdisj_z : Disjoint (S_pos ∪ S_neg) S_zero := Finset.disjoint_left.mpr fun x hx hxz ↦ by
        have hz : fE.eval x = 0 := (Finset.mem_filter.mp hxz).2
        rcases Finset.mem_union.mp hx with h1 | h2
        · have h := (Finset.mem_filter.mp h1).2
          rw [hz, zero_pow hpos_half.ne'] at h; exact zero_ne_one h
        · have h := (Finset.mem_filter.mp h2).2
          rw [hz, zero_pow hpos_half.ne'] at h; exact one_ne_zero (neg_eq_zero.mp h.symm)
      have hunion : (S_pos ∪ S_neg) ∪ S_zero = Finset.univ := by
        ext x
        dsimp only [S_pos, S_neg, S_zero]
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        by_cases hz : fE.eval x = 0
        · exact Or.inr hz
        · exact Or.inl ((quadraticChar_eq_euler_of_odd_card hp3 (fE.eval x)).2 hz).1
      rw [← Finset.card_union_of_disjoint hdisj_pn, ← Finset.card_union_of_disjoint hdisj_z,
        hunion, Finset.card_univ]
    have hsum_eq : extCharSum (E := E) (2 * k) f 0 = (((S_pos.card : ℝ) - (S_neg.card : ℝ) : ℝ) : ℂ) := by
      unfold extCharSum
      have hrewrite : ∀ x : E,
          (quadraticChar E (fE.eval x) : ℂ) *
            (ZMod.stdAddChar ((0 : ZMod p) * frobTraceZMod (2 * k) x) : ℂ) =
          (if x ∈ S_pos then (1 : ℂ) else 0) - (if x ∈ S_neg then (1 : ℂ) else 0) := fun x ↦ by
        rw [zero_mul, AddChar.map_zero_eq_one, mul_one]
        by_cases hz : fE.eval x = 0
        · have hq0 := (quadraticChar_eq_euler_of_odd_card hp3 (fE.eval x)).1 hz
          have hpos_half : 0 < (q - 1) / 2 := by
            have hq_ge : 3 ≤ q := by
              rw [hcard]
              calc 3 ≤ p := hp3
                _ = p ^ 1 := (pow_one p).symm
                _ ≤ p ^ (2 * k) := Nat.pow_le_pow_right hp.out.pos (by omega)
            omega
          have hnp : x ∉ S_pos := fun h ↦ by
            have he := (Finset.mem_filter.mp h).2
            rw [hz, zero_pow hpos_half.ne'] at he; exact zero_ne_one he
          have hnn : x ∉ S_neg := fun h ↦ by
            have he := (Finset.mem_filter.mp h).2
            rw [hz, zero_pow hpos_half.ne'] at he; exact one_ne_zero (neg_eq_zero.mp he.symm)
          simp [hq0, hnp, hnn]
        · obtain ⟨hdich, h1, hm1⟩ := (quadraticChar_eq_euler_of_odd_card hp3 (fE.eval x)).2 hz
          rcases hdich with h | h
          · have hmem : x ∈ S_pos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
            have hnot : x ∉ S_neg := fun h' ↦ hneg_ne ((Finset.mem_filter.mp h').2.symm.trans h)
            simp [h1 h, hmem, hnot]
          · have hmem : x ∈ S_neg := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
            have hnot : x ∉ S_pos := fun h' ↦ hneg_ne (h.symm.trans (Finset.mem_filter.mp h').2)
            simp [hm1 h, hmem, hnot]
      rw [Finset.sum_congr rfl fun x _ ↦ hrewrite x, Finset.sum_sub_distrib]
      simp
    rw [hsum_eq, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have hpart_r : (S_pos.card : ℝ) + (S_neg.card : ℝ) + (S_zero.card : ℝ) = (q : ℝ) := by
      exact_mod_cast hpart_sum
    have hzero_r : (S_zero.card : ℝ) ≤ (d : ℝ) := by exact_mod_cast hS_zero_le
    set C0 : ℝ := ((d + 2 + 20 + 20 * d : ℕ) : ℝ)
    have hC_bound : 2 * C0 * (Q : ℝ) + (d : ℝ) ≤
        ((2 * p ^ 2 * (d + 2 + 20 * p + 20 * d * p ^ 2) + p * d + 2 * (d + 2 + 20 + 20 * d) + d : ℕ) : ℝ) *
          (Q : ℝ) := by
      have hdQ : (d : ℝ) ≤ (d : ℝ) * (Q : ℝ) := le_mul_of_one_le_right (Nat.cast_nonneg d) hQ_pos
      have hle_coeff : 2 * C0 + (d : ℝ) ≤
          ((2 * p ^ 2 * (d + 2 + 20 * p + 20 * d * p ^ 2) + p * d + 2 * (d + 2 + 20 + 20 * d) + d : ℕ) : ℝ) := by
        dsimp only [C0]; push_cast; linarith [show (0 : ℝ) ≤ 2 * (p : ℝ) ^ 2 * ((d : ℝ) + 2 + 20 * p + 20 * d * p ^ 2) + p * d by positivity]
      calc 2 * C0 * (Q : ℝ) + (d : ℝ) ≤ 2 * C0 * (Q : ℝ) + (d : ℝ) * (Q : ℝ) := by linarith
        _ = (2 * C0 + (d : ℝ)) * (Q : ℝ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hle_coeff (by positivity)
    constructor <;> linarith
  · -- Mixed case `b ≠ 0`.
    set bE : E := algebraMap (ZMod p) E b
    set Z : E[X] := frobTracePoly p (2 * k) bE
    let S_pos : ZMod p → Finset E := fun c ↦ Finset.univ.filter fun x ↦
      (fE.eval x) ^ ((q - 1) / 2) = 1 ∧ Z.eval x = algebraMap (ZMod p) E c
    let S_neg : ZMod p → Finset E := fun c ↦ Finset.univ.filter fun x ↦
      (fE.eval x) ^ ((q - 1) / 2) = -1 ∧ Z.eval x = algebraMap (ZMod p) E c
    set C1 : ℝ := ((d + 2 + 20 * p + 20 * d * p ^ 2 : ℕ) : ℝ)
    have hpos_le : ∀ c : ZMod p, ((S_pos c).card : ℝ) ≤ (q : ℝ) / (2 * (p : ℝ)) + C1 * (Q : ℝ) :=
      fun c ↦ stepanov_mixed_level_card_le hp3 hk hcard hf hnsq hb hQ_big 1 (Or.inl rfl)
        (algebraMap (ZMod p) E c)
    have hneg_le : ∀ c : ZMod p, ((S_neg c).card : ℝ) ≤ (q : ℝ) / (2 * (p : ℝ)) + C1 * (Q : ℝ) :=
      fun c ↦ stepanov_mixed_level_card_le hp3 hk hcard hf hnsq hb hQ_big (-1) (Or.inr rfl)
        (algebraMap (ZMod p) E c)
    have hpos_half : 0 < (q - 1) / 2 := by
      have hq_ge : 3 ≤ q := by
        rw [hcard]
        calc 3 ≤ p := hp3
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ (2 * k) := Nat.pow_le_pow_right hp.out.pos (by omega)
      omega
    have hZ_eval : ∀ x : E, Z.eval x = algebraMap (ZMod p) E (b * frobTraceZMod (2 * k) x) :=
      fun x ↦ (algebraMap_mul_frobTraceZMod (by omega) hcard b x).symm
    have htot_sum : (∑ c : ZMod p, ((S_pos c).card + (S_neg c).card)) + S_zero.card = q := by
      have h1 : ∀ x : E,
          (∑ c : ZMod p, ((if x ∈ S_pos c then (1 : ℕ) else 0) + (if x ∈ S_neg c then 1 else 0))) +
            (if x ∈ S_zero then 1 else 0) = 1 := fun x ↦ by
        by_cases hz : fE.eval x = 0
        · have hmemz : x ∈ S_zero := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
          have h0 : ∀ c : ZMod p, x ∉ S_pos c ∧ x ∉ S_neg c := fun c ↦ by
            refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
            · have he := (Finset.mem_filter.mp h).2.1
              rw [hz, zero_pow hpos_half.ne'] at he; exact zero_ne_one he
            · have he := (Finset.mem_filter.mp h).2.1
              rw [hz, zero_pow hpos_half.ne'] at he; exact one_ne_zero (neg_eq_zero.mp he.symm)
          simp [hmemz, fun c ↦ (h0 c).1, fun c ↦ (h0 c).2]
        · have hnz : x ∉ S_zero := fun h ↦ hz (Finset.mem_filter.mp h).2
          set c₀ : ZMod p := b * frobTraceZMod (2 * k) x
          have hZc : Z.eval x = algebraMap (ZMod p) E c₀ := hZ_eval x
          have hother : ∀ c : ZMod p, c ≠ c₀ → x ∉ S_pos c ∧ x ∉ S_neg c := fun c hc ↦
            ⟨fun h ↦ hc ((algebraMap (ZMod p) E).injective ((Finset.mem_filter.mp h).2.2.symm.trans hZc)),
             fun h ↦ hc ((algebraMap (ZMod p) E).injective ((Finset.mem_filter.mp h).2.2.symm.trans hZc))⟩
          rw [ite_eq_right hnz, add_zero, Finset.sum_eq_single c₀
            (fun c _ hc ↦ by simp [(hother c hc).1, (hother c hc).2])
            (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
          rcases ((quadraticChar_eq_euler_of_odd_card hp3 (fE.eval x)).2 hz).1 with h | h
          · have hm : x ∈ S_pos c₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hZc⟩
            have hn : x ∉ S_neg c₀ := fun h' ↦ hneg_ne ((Finset.mem_filter.mp h').2.1.symm.trans h)
            simp [hm, hn]
          · have hm : x ∈ S_neg c₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hZc⟩
            have hn : x ∉ S_pos c₀ := fun h' ↦ hneg_ne (h.symm.trans (Finset.mem_filter.mp h').2.1)
            simp [hm, hn]
      have hcard_eq : ∀ s : Finset E, s.card = ∑ x : E, if x ∈ s then 1 else 0 := fun s ↦ by
        simp
      simp_rw [hcard_eq, ← Finset.sum_add_distrib]
      conv_lhs => arg 1; rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      have : ∑ x : E,
          ((∑ c : ZMod p, ((if x ∈ S_pos c then 1 else 0) + (if x ∈ S_neg c then 1 else 0))) +
            (if x ∈ S_zero then 1 else 0)) = ∑ _x : E, 1 :=
        Finset.sum_congr rfl fun x _ ↦ h1 x
      simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] using this
    -- Rewrite `extCharSum` grouped by `c : ZMod p`!
    have hsum_group : extCharSum (E := E) (2 * k) f b =
        ∑ c : ZMod p, (((S_pos c).card : ℂ) - ((S_neg c).card : ℂ)) * (ZMod.stdAddChar c : ℂ) := by
      unfold extCharSum
      have hpt : ∀ x : E,
          (quadraticChar E (fE.eval x) : ℂ) * (ZMod.stdAddChar (b * frobTraceZMod (2 * k) x) : ℂ) =
          ∑ c : ZMod p,
            ((if x ∈ S_pos c then (1 : ℂ) else 0) - (if x ∈ S_neg c then (1 : ℂ) else 0)) *
              (ZMod.stdAddChar c : ℂ) := fun x ↦ by
        by_cases hz : fE.eval x = 0
        · have hq0 := (quadraticChar_eq_euler_of_odd_card hp3 (fE.eval x)).1 hz
          rw [hq0, Int.cast_zero, zero_mul]
          symm
          refine Finset.sum_eq_zero fun c _ ↦ ?_
          have hnp : x ∉ S_pos c := fun h ↦ by
            have he := (Finset.mem_filter.mp h).2.1
            rw [hz, zero_pow hpos_half.ne'] at he; exact zero_ne_one he
          have hnn : x ∉ S_neg c := fun h ↦ by
            have he := (Finset.mem_filter.mp h).2.1
            rw [hz, zero_pow hpos_half.ne'] at he; exact one_ne_zero (neg_eq_zero.mp he.symm)
          simp [hnp, hnn]
        · set c₀ : ZMod p := b * frobTraceZMod (2 * k) x
          have hZc : Z.eval x = algebraMap (ZMod p) E c₀ := hZ_eval x
          symm
          rw [Finset.sum_eq_single c₀]
          · obtain ⟨hdich, h1, hm1⟩ := (quadraticChar_eq_euler_of_odd_card hp3 (fE.eval x)).2 hz
            rcases hdich with h | h
            · have hm : x ∈ S_pos c₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hZc⟩
              have hn : x ∉ S_neg c₀ := fun h' ↦ hneg_ne ((Finset.mem_filter.mp h').2.1.symm.trans h)
              simp [hm, hn, h1 h, c₀]
            · have hm : x ∈ S_neg c₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hZc⟩
              have hn : x ∉ S_pos c₀ := fun h' ↦ hneg_ne (h.symm.trans (Finset.mem_filter.mp h').2.1)
              simp [hm, hn, hm1 h, c₀]
          · intro c _ hc
            have hnp : x ∉ S_pos c := fun h ↦
              hc ((algebraMap (ZMod p) E).injective ((Finset.mem_filter.mp h).2.2.symm.trans hZc))
            have hnn : x ∉ S_neg c := fun h ↦
              hc ((algebraMap (ZMod p) E).injective ((Finset.mem_filter.mp h).2.2.symm.trans hZc))
            simp [hnp, hnn]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [Finset.sum_congr rfl fun x _ ↦ hpt x, Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [← Finset.sum_mul, Finset.sum_sub_distrib]
      simp
    -- Bound each `|(S_pos c).card - (S_neg c).card| ≤ 2 * p * C1 * Q + d`!
    have hdiff_c : ∀ c : ZMod p,
        |((S_pos c).card : ℝ) - ((S_neg c).card : ℝ)| ≤ 2 * (p : ℝ) * C1 * (Q : ℝ) + (d : ℝ) := by
      intro c
      have htot_r : (∑ c' : ZMod p, (((S_pos c').card : ℝ) + ((S_neg c').card : ℝ))) +
          (S_zero.card : ℝ) = (q : ℝ) := by exact_mod_cast htot_sum
      have hzero_r : (S_zero.card : ℝ) ≤ (d : ℝ) := by exact_mod_cast hS_zero_le
      have hp_pos_r : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
      have hp_pos_2 : (q : ℝ) / (p : ℝ) = 2 * ((q : ℝ) / (2 * (p : ℝ))) := by
        field_simp [hp_pos_r.ne']
      have hsum_other : (∑ c' ∈ Finset.univ.erase c, (((S_pos c').card : ℝ) + ((S_neg c').card : ℝ))) ≤
          ((p : ℝ) - 1) * ((q : ℝ) / (p : ℝ) + 2 * C1 * (Q : ℝ)) := by
        calc ∑ c' ∈ Finset.univ.erase c, (((S_pos c').card : ℝ) + ((S_neg c').card : ℝ))
            ≤ ∑ _c' ∈ Finset.univ.erase c, ((q : ℝ) / (p : ℝ) + 2 * C1 * (Q : ℝ)) :=
              Finset.sum_le_sum fun c' _ ↦ by linarith [hpos_le c', hneg_le c']
          _ = ((Finset.univ.erase c).card : ℝ) * ((q : ℝ) / (p : ℝ) + 2 * C1 * (Q : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = ((p : ℝ) - 1) * ((q : ℝ) / (p : ℝ) + 2 * C1 * (Q : ℝ)) := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, ZMod.card,
                Nat.cast_sub hp.out.one_le, Nat.cast_one]
      have hsplit : (∑ c' : ZMod p, (((S_pos c').card : ℝ) + ((S_neg c').card : ℝ))) =
          (((S_pos c).card : ℝ) + ((S_neg c).card : ℝ)) +
          ∑ c' ∈ Finset.univ.erase c, (((S_pos c').card : ℝ) + ((S_neg c').card : ℝ)) :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ c)).symm
      have hp_cancel : ((p : ℝ) - 1) * ((q : ℝ) / (p : ℝ)) = (q : ℝ) - (q : ℝ) / (p : ℝ) := by
        field_simp [hp_pos_r.ne']
      have hpair_ge : (q : ℝ) / (p : ℝ) - 2 * ((p : ℝ) - 1) * C1 * (Q : ℝ) - (d : ℝ) ≤
          ((S_pos c).card : ℝ) + ((S_neg c).card : ℝ) := by
        have : ((p : ℝ) - 1) * ((q : ℝ) / (p : ℝ) + 2 * C1 * (Q : ℝ)) =
            (q : ℝ) - (q : ℝ) / (p : ℝ) + 2 * ((p : ℝ) - 1) * C1 * (Q : ℝ) := by
          rw [mul_add, hp_cancel]; ring
        linarith
      rw [abs_le]
      constructor <;> linarith [hpos_le c, hneg_le c]
    rw [hsum_group]
    calc ‖∑ c : ZMod p, (((S_pos c).card : ℂ) - ((S_neg c).card : ℂ)) * (ZMod.stdAddChar c : ℂ)‖
        ≤ ∑ c : ZMod p, ‖(((S_pos c).card : ℂ) - ((S_neg c).card : ℂ)) * (ZMod.stdAddChar c : ℂ)‖ :=
          norm_sum_le _ _
      _ = ∑ c : ZMod p, |((S_pos c).card : ℝ) - ((S_neg c).card : ℝ)| := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one,
            show (((S_pos c).card : ℂ) - ((S_neg c).card : ℂ)) =
              ((((S_pos c).card : ℝ) - ((S_neg c).card : ℝ) : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ _c : ZMod p, (2 * (p : ℝ) * C1 * (Q : ℝ) + (d : ℝ)) :=
          Finset.sum_le_sum fun c _ ↦ hdiff_c c
      _ = (p : ℝ) * (2 * (p : ℝ) * C1 * (Q : ℝ) + (d : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      _ ≤ ((2 * p ^ 2 * (d + 2 + 20 * p + 20 * d * p ^ 2) + p * d +
            2 * (d + 2 + 20 + 20 * d) + d : ℕ) : ℝ) * (Q : ℝ) := by
          have hdQ : (p : ℝ) * (d : ℝ) ≤ (p : ℝ) * (d : ℝ) * (Q : ℝ) :=
            le_mul_of_one_le_right (by positivity) hQ_pos
          have hex : (p : ℝ) * (2 * (p : ℝ) * C1 * (Q : ℝ) + (d : ℝ)) =
              2 * (p : ℝ) ^ 2 * C1 * (Q : ℝ) + (p : ℝ) * (d : ℝ) := by ring
          rw [hex]
          have hle_c : 2 * (p : ℝ) ^ 2 * C1 + (p : ℝ) * (d : ℝ) ≤
              ((2 * p ^ 2 * (d + 2 + 20 * p + 20 * d * p ^ 2) + p * d +
                2 * (d + 2 + 20 + 20 * d) + d : ℕ) : ℝ) := by
            dsimp only [C1]; push_cast
            linarith [show (0 : ℝ) ≤ 2 * ((d : ℝ) + 2 + 20 + 20 * d) + d by positivity]
          calc 2 * (p : ℝ) ^ 2 * C1 * (Q : ℝ) + (p : ℝ) * (d : ℝ)
              ≤ 2 * (p : ℝ) ^ 2 * C1 * (Q : ℝ) + (p : ℝ) * (d : ℝ) * (Q : ℝ) := by linarith
            _ = (2 * (p : ℝ) ^ 2 * C1 + (p : ℝ) * (d : ℝ)) * (Q : ℝ) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hle_c (by positivity)

end StepanovEvenExtension

/-!
## Section 4: Monic Resultant `L`-Series, Elementary Polynomiality, & Frobenius Trace Sums
-/

section MonicResultantLSeries

variable {p : ℕ} [hp : Fact p.Prime]

private noncomputable def mkMonic (n : ℕ) (c : Fin n → ZMod p) : (ZMod p)[X] :=
  X ^ n + ∑ i : Fin n, C (c i) * X ^ i.1

private lemma coeff_mkMonic {n : ℕ} (c : Fin n → ZMod p) (k : ℕ) :
    (mkMonic n c).coeff k = if h : k < n then c ⟨k, h⟩ else if k = n then 1 else 0 := by
  simp only [mkMonic, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul_X_pow]
  rcases lt_trichotomy k n with hlt | rfl | hgt
  · simp only [hlt, ↓reduceDIte, hlt.ne, ↓reduceIte, zero_add]
    rw [Finset.sum_eq_single ⟨k, hlt⟩ (fun i _ hi ↦ by simp [show k ≠ i.1 from fun h ↦
      hi (Fin.ext h.symm)]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  · simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte]
    rw [Finset.sum_eq_zero fun i _ ↦ by simp [i.isLt.ne'], add_zero]
  · simp only [not_lt.mpr hgt.le, ↓reduceDIte, hgt.ne', ↓reduceIte, zero_add]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [show k ≠ i.1 by omega]

private lemma mkMonic_natDegree {n : ℕ} (c : Fin n → ZMod p) : (mkMonic n c).natDegree = n :=
  le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [coeff_mkMonic]; simp [not_lt.mpr hk.le, hk.ne'])
    (le_natDegree_of_ne_zero (by rw [coeff_mkMonic]; simp))

private lemma mkMonic_monic {n : ℕ} (c : Fin n → ZMod p) : (mkMonic n c).Monic := by
  rw [Polynomial.Monic, leadingCoeff, mkMonic_natDegree, coeff_mkMonic]; simp

private lemma mkMonic_injective (n : ℕ) : Function.Injective (mkMonic (p := p) n) :=
  fun _ _ h ↦ funext fun ⟨k, hk⟩ ↦ by
    simpa only [coeff_mkMonic, hk, ↓reduceDIte] using congrArg (fun g : (ZMod p)[X] ↦ g.coeff k) h

private lemma mkMonic_coeff_eq_self {g : (ZMod p)[X]} {n : ℕ} (hm : g.Monic)
    (hd : g.natDegree = n) : mkMonic n (fun i : Fin n ↦ g.coeff i.1) = g := by
  ext k; rw [coeff_mkMonic]; split_ifs with hlt heq
  · rfl
  · rw [heq, ← hd, hm.coeff_natDegree]
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

private noncomputable def monicPolys (n : ℕ) : Finset (ZMod p)[X] :=
  Finset.univ.image (mkMonic (p := p) n)

private lemma mem_monicPolys {n : ℕ} {g : (ZMod p)[X]} :
    g ∈ (monicPolys n : Finset (ZMod p)[X]) ↔ g.Monic ∧ g.natDegree = n := by
  simp only [monicPolys, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨c, hc⟩ ↦ hc ▸ ⟨mkMonic_monic c, mkMonic_natDegree c⟩,
    fun ⟨hm, hd⟩ ↦ ⟨fun i ↦ g.coeff i, mkMonic_coeff_eq_self hm hd⟩⟩

private lemma monicPolys_zero : (monicPolys 0 : Finset (ZMod p)[X]) = {1} := by
  ext g; rw [mem_monicPolys, Finset.mem_singleton]
  exact ⟨fun ⟨hm, hd⟩ ↦ eq_one_of_monic_natDegree_zero hm hd,
    fun h ↦ h ▸ ⟨monic_one, natDegree_one⟩⟩

private noncomputable def monicIrredsLe (n : ℕ) : Finset (ZMod p)[X] := by
  classical exact (Finset.Icc 1 n).biUnion fun k ↦ (monicPolys k).filter Irreducible

private lemma mem_monicIrredsLe {n : ℕ} {q : (ZMod p)[X]} :
    q ∈ (monicIrredsLe n : Finset (ZMod p)[X]) ↔ q.Monic ∧ Irreducible q ∧ q.natDegree ≤ n := by
  classical
  simp only [monicIrredsLe, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, mem_monicPolys]
  exact ⟨fun ⟨_, ⟨_, hkn⟩, ⟨hm, hdeg⟩, hirr⟩ ↦ ⟨hm, hirr, hdeg ▸ hkn⟩, fun ⟨hm, hirr, hle⟩ ↦
    ⟨q.natDegree, ⟨natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hirr), hle⟩,
      ⟨hm, rfl⟩, hirr⟩⟩

private noncomputable def monicOn (T : Finset (ZMod p)[X]) (n : ℕ) : Finset (ZMod p)[X] := by
  classical exact (monicPolys n).filter fun g ↦ ∀ q, q.Monic → Irreducible q → q ∣ g → q ∈ T

private lemma mem_monicOn {T : Finset (ZMod p)[X]} {n : ℕ} {g : (ZMod p)[X]} :
    g ∈ monicOn T n ↔ g.Monic ∧ g.natDegree = n ∧
      ∀ q : (ZMod p)[X], q.Monic → Irreducible q → q ∣ g → q ∈ T := by
  classical simp only [monicOn, Finset.mem_filter, mem_monicPolys, and_assoc]

private lemma mul_divByMonic_of_dvd {a b : (ZMod p)[X]} (hb : b.Monic) (hdvd : b ∣ a) :
    b * (a /ₘ b) = a := by
  have h := modByMonic_add_div a b; rwa [(modByMonic_eq_zero_iff_dvd hb).mpr hdvd, zero_add] at h

private noncomputable def twistedEulerFactor (d : ℕ) (ζ : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun k ↦ if d ∣ k then ζ ^ (k / d) else 0

private lemma coeff_twistedEulerFactor (d : ℕ) (ζ : ℂ) (k : ℕ) :
    PowerSeries.coeff k (twistedEulerFactor d ζ) = if d ∣ k then ζ ^ (k / d) else 0 :=
  PowerSeries.coeff_mk k _

private lemma coeff_prod_twistedEulerFactor_monic {w : (ZMod p)[X] → ℂ} (h1 : w 1 = 1)
    (hmul : ∀ g₁ g₂ : (ZMod p)[X], g₁.Monic → g₂.Monic → w (g₁ * g₂) = w g₁ * w g₂)
    (T : Finset (ZMod p)[X]) (hT : ∀ q ∈ T, q.Monic ∧ Irreducible q) :
    ∀ n : ℕ, PowerSeries.coeff n (∏ q ∈ T, twistedEulerFactor q.natDegree (w q)) =
      ∑ g ∈ monicOn T n, w g := by
  classical
  have hpow : ∀ {q : (ZMod p)[X]}, q.Monic → ∀ m : ℕ, w (q ^ m) = (w q) ^ m := fun hq m ↦ by
    induction m with
    | zero => rw [pow_zero, pow_zero, h1]
    | succ m ih => rw [pow_succ, pow_succ, hmul _ _ (hq.pow m) hq, ih]
  induction T using Finset.induction with
  | empty =>
    intro n; rw [Finset.prod_empty, PowerSeries.coeff_one]
    rcases eq_or_ne n 0 with rfl | hn0
    · have hs : monicOn (∅ : Finset (ZMod p)[X]) 0 = {1} := by
        ext g; rw [mem_monicOn, Finset.mem_singleton]
        exact ⟨fun ⟨hm, hd, _⟩ ↦ eq_one_of_monic_natDegree_zero hm hd, fun h ↦ h ▸
          ⟨monic_one, natDegree_one, fun _ _ hq hd ↦ absurd (isUnit_of_dvd_one hd) hq.not_isUnit⟩⟩
      simp [hs, h1]
    · have hs : monicOn (∅ : Finset (ZMod p)[X]) n = ∅ := by
        ext g; simp only [mem_monicOn, Finset.notMem_empty, iff_false, not_and]; intro hm hd hfa
        have hnu : ¬ IsUnit g := by
          rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree hm.ne_zero, hd]; exact_mod_cast hn0
        obtain ⟨q₀, hqi, hqd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hm.ne_zero
        have hlc : q₀.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hqi.ne_zero
        have hu : IsUnit (C q₀.leadingCoeff⁻¹ : (ZMod p)[X]) :=
          isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hlc))
        exact hfa (C q₀.leadingCoeff⁻¹ * q₀)
          (by rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc])
          ((associated_unit_mul_left q₀ _ hu).symm.irreducible hqi)
          ((associated_unit_mul_left q₀ _ hu).dvd_iff_dvd_left.mpr hqd)
      simp [hn0, hs]
  | insert q₀ T hq₀ ih =>
    intro n; have ⟨hq₀_m, hq₀_irr⟩ := hT q₀ (Finset.mem_insert_self _ _)
    have hq₀_pos : 0 < q₀.natDegree :=
      natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hq₀_irr)
    rw [Finset.prod_insert hq₀, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k l ↦
        PowerSeries.coeff k (twistedEulerFactor q₀.natDegree (w q₀)) *
        PowerSeries.coeff l (∏ q ∈ T, twistedEulerFactor q.natDegree (w q)))]
    simp_rw [coeff_twistedEulerFactor, ih fun q hq ↦ hT q (Finset.mem_insert_of_mem hq)]
    rw [show (∑ k ∈ range (n + 1),
        (if q₀.natDegree ∣ k then (w q₀) ^ (k / q₀.natDegree) else 0) *
          ∑ g ∈ monicOn T (n - k), w g) =
        ∑ k ∈ (range (n + 1)).filter (q₀.natDegree ∣ ·),
          ∑ g ∈ monicOn T (n - k), (w q₀) ^ (k / q₀.natDegree) * w g by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp [Finset.mul_sum],
      Finset.sum_sigma']
    refine Finset.sum_nbij' (fun ⟨k, g'⟩ ↦ q₀ ^ (k / q₀.natDegree) * g')
      (fun g ↦ ⟨multiplicity q₀ g * q₀.natDegree, g /ₘ q₀ ^ multiplicity q₀ g⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨k, g'⟩ h; simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, mem_monicOn] at h ⊢
      obtain ⟨⟨_, hk_dvd⟩, hg'm, hg'd, hg'f⟩ := h
      refine ⟨(hq₀_m.pow _).mul hg'm, by
        rw [(hq₀_m.pow _).natDegree_mul hg'm, natDegree_pow, hg'd, Nat.div_mul_cancel hk_dvd]
        omega, fun q hqm hqi hqd ↦ ?_⟩
      rcases hqi.prime.dvd_or_dvd hqd with h1 | h2
      · rw [eq_of_monic_of_associated hqm hq₀_m
          (hqi.associated_of_dvd hq₀_irr (hqi.prime.dvd_of_dvd_pow h1))]
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hg'f q hqm hqi h2)
    · intro g hg; simp only [mem_monicOn, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hg ⊢
      obtain ⟨hgm, hgd, hgf⟩ := hg; set e := multiplicity q₀ g
      have hfin := FiniteMultiplicity.of_not_isUnit hq₀_irr.not_isUnit hgm.ne_zero
      have hpm : (q₀ ^ e).Monic := hq₀_m.pow e
      have hmul_eq := mul_divByMonic_of_dvd hpm (pow_multiplicity_dvd q₀ g)
      have hg'm : (g /ₘ q₀ ^ e).Monic := by
        have hlc := congrArg leadingCoeff hmul_eq
        rwa [leadingCoeff_mul, hpm.leadingCoeff, one_mul, hgm.leadingCoeff] at hlc
      have hdeg_add : e * q₀.natDegree + (g /ₘ q₀ ^ e).natDegree = n := by
        have h := congrArg natDegree hmul_eq; rwa [hpm.natDegree_mul hg'm, natDegree_pow, hgd] at h
      have hndvd : ¬ q₀ ∣ g /ₘ q₀ ^ e := fun ⟨r, hr⟩ ↦ by
        have := hfin.le_multiplicity_of_pow_dvd ⟨r, by rw [← hmul_eq, hr, pow_succ]; ring⟩; omega
      exact ⟨⟨by omega, dvd_mul_left q₀.natDegree e⟩, hg'm, by omega, fun q hqm hqi hqd ↦
        (Finset.mem_insert.mp (hgf q hqm hqi
          (dvd_trans hqd ⟨q₀ ^ e, by rw [mul_comm, hmul_eq]⟩))).resolve_left fun h ↦
          hndvd (h ▸ hqd)⟩
    · rintro ⟨k, g'⟩ h; simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, mem_monicOn] at h
      obtain ⟨⟨_, hk_dvd⟩, hg'm, _, hg'f⟩ := h; set m := k / q₀.natDegree
      have hfin := FiniteMultiplicity.of_not_isUnit hq₀_irr.not_isUnit
        ((hq₀_m.pow m).mul hg'm).ne_zero
      have hmult : multiplicity q₀ (q₀ ^ m * g') = m := le_antisymm (by
        by_contra hgt
        have hd := dvd_trans (pow_dvd_pow q₀ (by omega : m + 1 ≤ _))
          (pow_multiplicity_dvd q₀ (q₀ ^ m * g'))
        rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero m hq₀_irr.ne_zero)] at hd
        exact hq₀ (hg'f q₀ hq₀_m hq₀_irr hd)) (hfin.le_multiplicity_of_pow_dvd ⟨g', rfl⟩)
      exact Sigma.ext (by dsimp only; rw [hmult, Nat.div_mul_cancel hk_dvd]) (heq_of_eq <| by
        dsimp only; rw [hmult]; exact mul_left_cancel₀ (hq₀_m.pow m).ne_zero
          (mul_divByMonic_of_dvd (hq₀_m.pow m) (dvd_mul_right (q₀ ^ m) g')))
    · intro g _; dsimp only; rw [Nat.mul_div_cancel _ hq₀_pos]
      exact mul_divByMonic_of_dvd (hq₀_m.pow _) (pow_multiplicity_dvd q₀ g)
    · rintro ⟨k, g'⟩ h; simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, mem_monicOn] at h
      dsimp only; rw [hmul _ _ (hq₀_m.pow _) h.2.1, hpow hq₀_m]

private noncomputable def monicLSeries (w : (ZMod p)[X] → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ ∑ g ∈ (monicPolys n : Finset (ZMod p)[X]), w g

private lemma coeff_monicLSeries (w : (ZMod p)[X] → ℂ) (n : ℕ) :
    PowerSeries.coeff n (monicLSeries w) = ∑ g ∈ (monicPolys n : Finset (ZMod p)[X]), w g :=
  PowerSeries.coeff_mk n _

private noncomputable def monicTraceSum (w : (ZMod p)[X] → ℂ) (n : ℕ) : ℂ :=
  ∑ q ∈ (monicIrredsLe n : Finset (ZMod p)[X]),
    if q.natDegree ∣ n then (q.natDegree : ℂ) * (w q) ^ (n / q.natDegree) else 0

/-- Every complex polynomial `L` with `L.coeff 0 = 1` factors as `∏_{ω ∈ R} (1 - C ω * X)` with
`R.card ≤ L.natDegree`. -/
private lemma exists_multiset_one_sub_C_mul_X_eq (L : Polynomial ℂ) (h0 : L.coeff 0 = 1) :
    ∃ R : Multiset ℂ, R.card ≤ L.natDegree ∧ L = (R.map fun ω ↦ 1 - C ω * X).prod := by
  suffices ∀ n : ℕ, ∀ L : Polynomial ℂ, L.natDegree ≤ n → L.coeff 0 = 1 →
      ∃ R : Multiset ℂ, R.card ≤ L.natDegree ∧ L = (R.map fun ω ↦ 1 - C ω * X).prod from
    this L.natDegree L le_rfl h0
  intro n
  induction n with
  | zero =>
    intro L hdeg h0'
    refine ⟨0, by simp, ?_⟩
    rw [Multiset.map_zero, Multiset.prod_zero]
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg), h0', map_one]
  | succ n ih =>
    intro L hdeg h0'
    rcases eq_or_ne L.natDegree 0 with hdeg0 | hdeg_ne
    · refine ⟨0, by simp, ?_⟩
      rw [Multiset.map_zero, Multiset.prod_zero, eq_C_of_natDegree_eq_zero hdeg0, h0', map_one]
    · have hL_ne : L ≠ 0 := fun h ↦ by rw [h, coeff_zero] at h0'; exact zero_ne_one h0'
      have hdeg_pos : 0 < L.degree := by
        rw [degree_eq_natDegree hL_ne]; exact_mod_cast Nat.pos_of_ne_zero hdeg_ne
      obtain ⟨α, hα⟩ := Complex.exists_root hdeg_pos
      have hα_ne : α ≠ 0 := fun h ↦ by
        rw [IsRoot.def, h, ← coeff_zero_eq_eval_zero, h0'] at hα; exact one_ne_zero hα
      set ω : ℂ := α⁻¹
      have hω_ne : ω ≠ 0 := inv_ne_zero hα_ne
      have hfac : 1 - C ω * X = -C ω * (X - C α) := by
        have h1 : ω * α = 1 := inv_mul_cancel₀ hα_ne
        calc 1 - C ω * X = C (ω * α) - C ω * X := by rw [h1, map_one]
          _ = C ω * C α - C ω * X := by rw [map_mul]
          _ = -C ω * (X - C α) := by ring
      obtain ⟨Q₀, hQ₀⟩ := dvd_iff_isRoot.mpr hα
      set Q : Polynomial ℂ := -C α * Q₀
      have hLQ : L = (1 - C ω * X) * Q := by
        rw [hfac, hQ₀]
        dsimp only [Q]
        have h1 : ω * α = 1 := inv_mul_cancel₀ hα_ne
        calc (X - C α) * Q₀ = C (ω * α) * ((X - C α) * Q₀) := by rw [h1, map_one, one_mul]
          _ = C ω * C α * ((X - C α) * Q₀) := by rw [map_mul]
          _ = -C ω * (X - C α) * (-C α * Q₀) := by ring
      have hQ0 : Q.coeff 0 = 1 := by
        have hv := congrArg (eval 0) hLQ
        simp only [eval_mul, eval_sub, eval_one, eval_C, eval_X, mul_zero, sub_zero, one_mul] at hv
        rw [← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, h0'] at hv
        exact hv.symm
      have hQ_ne : Q ≠ 0 := fun h ↦ by rw [h, coeff_zero] at hQ0; exact zero_ne_one hQ0
      have hlin_deg : (1 - C ω * X).natDegree = 1 := by
        rw [show (1 - C ω * X : Polynomial ℂ) = C (-ω) * X + C 1 by simp; ring]
        have h1 : (C (-ω) * X : Polynomial ℂ).natDegree = 1 :=
          natDegree_C_mul_X (-ω) (neg_ne_zero.mpr hω_ne)
        rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_C, h1]; decide), h1]
      have hlin_ne : (1 - C ω * X : Polynomial ℂ) ≠ 0 := fun h ↦ by
        have := congrArg natDegree h; rw [hlin_deg, natDegree_zero] at this; omega
      have hQ_deg : Q.natDegree + 1 = L.natDegree := by
        have := congrArg natDegree hLQ
        rw [natDegree_mul hlin_ne hQ_ne, hlin_deg] at this
        omega
      obtain ⟨R', hR'_card, hR'_eq⟩ := ih Q (by omega) hQ0
      refine ⟨ω ::ₘ R', by rw [Multiset.card_cons]; omega, ?_⟩
      rw [Multiset.map_cons, Multiset.prod_cons, ← hR'_eq, hLQ]

/-- `PowerSeries.derivative` Leibniz rule for `PowerSeries ℂ`. -/
private lemma psDeriv_mul (F G : PowerSeries ℂ) :
    PowerSeries.derivative (F * G) =
      F * PowerSeries.derivative G + G * PowerSeries.derivative F := by
  simp [smul_eq_mul, Derivation.leibniz]

private lemma twistedEulerFactor_mul_one_sub {d : ℕ} (hd : 0 < d) (ζ : ℂ) :
    (1 - PowerSeries.C ζ * PowerSeries.X ^ d) * twistedEulerFactor d ζ = 1 := by
  ext k
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one, coeff_twistedEulerFactor]
  have hmul_coeff : PowerSeries.coeff k (PowerSeries.C ζ * PowerSeries.X ^ d * twistedEulerFactor d ζ) =
      if d ≤ k then ζ * PowerSeries.coeff (k - d) (twistedEulerFactor d ζ) else 0 := by
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    split_ifs <;> ring
  rw [hmul_coeff, coeff_twistedEulerFactor]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [Nat.not_le_of_gt hd]
  · simp only [hk0, ↓reduceIte]
    by_cases hdk : d ∣ k
    · have hle : d ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hdk
      have hsub : d ∣ k - d := Nat.dvd_sub hdk (dvd_refl d)
      have hdiv : (k - d) / d + 1 = k / d := by
        obtain ⟨q, hq⟩ := hdk
        have hq_pos : 1 ≤ q := by
          rcases eq_or_ne q 0 with rfl | hne
          · simp at hq; exact absurd hq hk0
          · omega
        have hkd : k - d = d * (q - 1) := by rw [hq, Nat.mul_sub_one]
        rw [hkd, hq, Nat.mul_div_cancel_left _ hd, Nat.mul_div_cancel_left _ hd]; omega
      simp only [hdk, hle, hsub, ↓reduceIte, ← pow_succ', hdiv, sub_self]
    · have hnot : d ≤ k → ¬ d ∣ k - d := fun hle hsub ↦
        hdk (by rw [← Nat.sub_add_cancel hle]; exact dvd_add hsub (dvd_refl d))
      by_cases hle : d ≤ k
      · simp [hdk, hle, hnot hle]
      · simp [hdk, hle]

private lemma derivative_twistedEulerFactor {d : ℕ} (hd : 0 < d) (ζ : ℂ) :
    PowerSeries.derivative (twistedEulerFactor d ζ) =
      twistedEulerFactor d ζ *
        PowerSeries.mk fun k ↦ if d ∣ (k + 1) then (d : ℂ) * ζ ^ ((k + 1) / d) else 0 := by
  set F := twistedEulerFactor d ζ
  set U : PowerSeries ℂ := 1 - PowerSeries.C ζ * PowerSeries.X ^ d
  have hUF : U * F = 1 := twistedEulerFactor_mul_one_sub hd ζ
  have hdU : PowerSeries.derivative U = -(PowerSeries.C ((d : ℂ) * ζ) * PowerSeries.X ^ (d - 1)) := by
    dsimp only [U]
    rw [map_sub, PowerSeries.derivative_one, zero_sub, psDeriv_mul, PowerSeries.derivative_C,
      mul_zero, add_zero, PowerSeries.derivative_X_pow, ← mul_assoc, ← map_mul, mul_comm ζ]
  have hd1 := congrArg (PowerSeries.derivative (R := ℂ)) hUF
  rw [psDeriv_mul, PowerSeries.derivative_one, hdU] at hd1
  have hmulF := congrArg (F * ·) hd1
  rw [mul_zero, mul_add, ← mul_assoc, mul_comm F U, hUF, one_mul] at hmulF
  have hdF : PowerSeries.derivative F =
      F * (PowerSeries.C ((d : ℂ) * ζ) * PowerSeries.X ^ (d - 1) * F) := by
    linear_combination hmulF
  rw [hdF]
  congr 1
  ext k
  rw [PowerSeries.coeff_mk, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    coeff_twistedEulerFactor]
  by_cases hle : d - 1 ≤ k
  · have hk1 : k - (d - 1) = k + 1 - d := by omega
    have hdk_iff : d ∣ (k + 1) ↔ d ∣ (k + 1 - d) := by
      have hd_le : d ≤ k + 1 := by omega
      exact ⟨fun h ↦ Nat.dvd_sub h (dvd_refl d),
        fun h ↦ by rw [← Nat.sub_add_cancel hd_le]; exact dvd_add h (dvd_refl d)⟩
    simp only [hle, ↓reduceIte, hk1]
    by_cases hdk : d ∣ (k + 1)
    · have hsub : d ∣ (k + 1 - d) := hdk_iff.mp hdk
      have hdiv : (k + 1 - d) / d + 1 = (k + 1) / d := by
        obtain ⟨q, hq⟩ := hdk
        have hq_pos : 1 ≤ q := by
          rcases eq_or_ne q 0 with rfl | hne <;> [simp at hq; omega]
        have hkd : k + 1 - d = d * (q - 1) := by rw [hq, Nat.mul_sub_one]
        rw [hkd, hq, Nat.mul_div_cancel_left _ hd, Nat.mul_div_cancel_left _ hd]; omega
      simp only [hdk, hsub, ↓reduceIte]
      calc ((d : ℂ) * ζ) * ζ ^ ((k + 1 - d) / d)
          = (d : ℂ) * (ζ * ζ ^ ((k + 1 - d) / d)) := by ring
        _ = (d : ℂ) * ζ ^ ((k + 1) / d) := by rw [← pow_succ', hdiv]
    · have hnsub : ¬ d ∣ (k + 1 - d) := fun h ↦ hdk (hdk_iff.mpr h)
      simp [hdk, hnsub]
  · have hnd : ¬ d ∣ (k + 1) := fun h ↦ by
      have := Nat.le_of_dvd (Nat.succ_pos k) h; omega
    simp [hle, hnd]

private lemma derivative_prod_of_logDeriv {ι : Type*} [DecidableEq ι] (T : Finset ι)
    (F G : ι → PowerSeries ℂ) (hFG : ∀ q ∈ T, PowerSeries.derivative (F q) = F q * G q) :
    PowerSeries.derivative (∏ q ∈ T, F q) = (∏ q ∈ T, F q) * ∑ q ∈ T, G q := by
  induction T using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, psDeriv_mul, hFG a (Finset.mem_insert_self _ _),
      ih (fun q hq ↦ hFG q (Finset.mem_insert_of_mem hq)), Finset.sum_insert ha]
    ring

private lemma derivative_multiset_prod_one_sub (R : Multiset ℂ) :
    PowerSeries.derivative ((R.map fun ω ↦ (1 - PowerSeries.C ω * PowerSeries.X : PowerSeries ℂ)).prod) =
      (R.map fun ω ↦ (1 - PowerSeries.C ω * PowerSeries.X : PowerSeries ℂ)).prod *
        PowerSeries.mk fun k ↦ -(R.map fun ω ↦ ω ^ (k + 1)).sum := by
  induction R using Multiset.induction with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.sum_zero, neg_zero,
      PowerSeries.derivative_one, one_mul]
    ext k; simp
  | cons ω R ih =>
    have h1 : PowerSeries.derivative (1 - PowerSeries.C ω * PowerSeries.X : PowerSeries ℂ) =
        (1 - PowerSeries.C ω * PowerSeries.X) * PowerSeries.mk (fun k ↦ -(ω ^ (k + 1))) := by
      have hmul := twistedEulerFactor_mul_one_sub one_pos ω
      rw [pow_one] at hmul
      have hmk : PowerSeries.mk (fun k ↦ -(ω ^ (k + 1))) =
          -PowerSeries.C ω * twistedEulerFactor 1 ω := by
        ext k; simp [PowerSeries.coeff_mk, coeff_twistedEulerFactor, pow_succ']
      rw [hmk, show (1 - PowerSeries.C ω * PowerSeries.X) * (-PowerSeries.C ω * twistedEulerFactor 1 ω) =
          -PowerSeries.C ω * ((1 - PowerSeries.C ω * PowerSeries.X) * twistedEulerFactor 1 ω) by ring,
        hmul, mul_one, map_sub, PowerSeries.derivative_one, zero_sub, PowerSeries.derivative_C_mul_X]
    rw [Multiset.map_cons, Multiset.prod_cons, psDeriv_mul, h1, ih]
    have hadd : PowerSeries.mk (fun k ↦ -(ω ^ (k + 1))) +
        PowerSeries.mk (fun k ↦ -(R.map fun ω' ↦ ω' ^ (k + 1)).sum) =
        PowerSeries.mk (fun k ↦ -((ω ::ₘ R).map fun ω' ↦ ω' ^ (k + 1)).sum) := by
      ext k; simp [PowerSeries.coeff_mk]; ring
    rw [← hadd]; ring

/-- **Master `L`-Polynomial Trace-Sum Identity (Zero `seqZeta`!):**
If `w : (ZMod p)[X] → ℂ` satisfies `w 1 = 1` and is multiplicative on monic polynomials, and
`L : Polynomial ℂ` with `L.coeff 0 = 1` matches `monicLSeries w` at every coefficient, then there
is a multiset `R : Multiset ℂ` of cardinality `R.card ≤ L.natDegree` such that for EVERY `m ≥ 1`:
`monicTraceSum w m = -(R.map fun ω ↦ ω ^ m).sum`! -/
private lemma monicTraceSum_eq_neg_sum_pow {w : (ZMod p)[X] → ℂ} (h1 : w 1 = 1)
    (hmul : ∀ g₁ g₂ : (ZMod p)[X], g₁.Monic → g₂.Monic → w (g₁ * g₂) = w g₁ * w g₂)
    (L : Polynomial ℂ) (hL0 : L.coeff 0 = 1)
    (hL_eq : ∀ n : ℕ, L.coeff n = PowerSeries.coeff n (monicLSeries w)) :
    ∃ R : Multiset ℂ, R.card ≤ L.natDegree ∧
      ∀ m : ℕ, 1 ≤ m → monicTraceSum w m = -(R.map fun ω ↦ ω ^ m).sum := by
  classical
  obtain ⟨R, hR_card, hL_fac⟩ := exists_multiset_one_sub_C_mul_X_eq L hL0
  refine ⟨R, hR_card, fun m hm ↦ ?_⟩
  set T : Finset (ZMod p)[X] := monicIrredsLe m
  have hT : ∀ q ∈ T, q.Monic ∧ Irreducible q := fun q hq ↦
    ⟨(mem_monicIrredsLe.mp hq).1, (mem_monicIrredsLe.mp hq).2.1⟩
  set P_m : PowerSeries ℂ := ∏ q ∈ T, twistedEulerFactor q.natDegree (w q)
  set A_m : PowerSeries ℂ :=
    PowerSeries.mk fun k ↦ ∑ q ∈ T,
      if q.natDegree ∣ (k + 1) then (q.natDegree : ℂ) * (w q) ^ ((k + 1) / q.natDegree) else 0
  set B : PowerSeries ℂ := PowerSeries.mk fun k ↦ -(R.map fun ω ↦ ω ^ (k + 1)).sum
  -- Show `coeff n P_m = coeff n (L : PowerSeries ℂ)` for all `n ≤ m`.
  have hPm_eq_L : ∀ n ≤ m, PowerSeries.coeff n P_m = PowerSeries.coeff n (L : PowerSeries ℂ) := by
    intro n hn
    rw [coeff_prod_twistedEulerFactor_monic h1 hmul T hT n, Polynomial.coeff_coe, hL_eq n,
      coeff_monicLSeries]
    congr 1
    ext g; simp only [mem_monicOn, mem_monicPolys]
    exact ⟨fun ⟨hgm, hgd, _⟩ ↦ ⟨hgm, hgd⟩, fun ⟨hgm, hgd⟩ ↦ ⟨hgm, hgd, fun q hqm hqi hqd ↦
      mem_monicIrredsLe.mpr ⟨hqm, hqi, ((natDegree_le_of_dvd hqd hgm.ne_zero).trans_eq hgd).trans hn⟩⟩⟩
  -- Derivative ODE for `P_m`: `d⁄dX P_m = P_m * A_m`.
  have hdPm : PowerSeries.derivative P_m = P_m * A_m := by
    have hsum_mk : (∑ q ∈ T, PowerSeries.mk fun k ↦
        if q.natDegree ∣ (k + 1) then (q.natDegree : ℂ) * (w q) ^ ((k + 1) / q.natDegree) else 0) =
        A_m := by
      ext k; simp [A_m, PowerSeries.coeff_mk]
    rw [← hsum_mk]
    exact derivative_prod_of_logDeriv T _ _ fun q hq ↦
      derivative_twistedEulerFactor
        (natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible (hT q hq).2)) (w q)
  -- Derivative ODE for `(L : PowerSeries ℂ)`: `d⁄dX L = L * B`.
  have hL_ps : (L : PowerSeries ℂ) =
      (R.map fun ω ↦ (1 - PowerSeries.C ω * PowerSeries.X : PowerSeries ℂ)).prod := by
    have hcoe_prod : ∀ M : Multiset ℂ,
        (((M.map fun ω ↦ (1 - C ω * X : Polynomial ℂ)).prod : Polynomial ℂ) : PowerSeries ℂ) =
        (M.map fun ω ↦ (1 - PowerSeries.C ω * PowerSeries.X : PowerSeries ℂ)).prod := by
      intro M
      induction M using Multiset.induction with
      | empty => simp
      | cons ω M ih => simp [Polynomial.coe_mul, ih]
    rw [hL_fac, hcoe_prod]
  have hdL : PowerSeries.derivative (L : PowerSeries ℂ) = (L : PowerSeries ℂ) * B := by
    rw [hL_ps]; exact derivative_multiset_prod_one_sub R
  -- Strong induction on `k < m` gives `coeff k A_m = coeff k B`!
  have hAB : ∀ k < m, PowerSeries.coeff k A_m = PowerSeries.coeff k B := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hkm
      have hderiv_eq : PowerSeries.coeff k (PowerSeries.derivative P_m) =
          PowerSeries.coeff k (PowerSeries.derivative (L : PowerSeries ℂ)) := by
        rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative, hPm_eq_L (k + 1) hkm]
      rw [hdPm, hdL, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ PowerSeries.coeff i P_m * PowerSeries.coeff j A_m),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ PowerSeries.coeff i (L : PowerSeries ℂ) * PowerSeries.coeff j B)] at hderiv_eq
      rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hderiv_eq
      have htail :
          (∑ i ∈ range k, PowerSeries.coeff (i + 1) P_m * PowerSeries.coeff (k - (i + 1)) A_m) =
          ∑ i ∈ range k, PowerSeries.coeff (i + 1) (L : PowerSeries ℂ) * PowerSeries.coeff (k - (i + 1)) B := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hik : i < k := Finset.mem_range.mp hi
        rw [hPm_eq_L (i + 1) (by omega), ih (k - (i + 1)) (by omega) (by omega)]
      rw [htail, Nat.sub_zero, hPm_eq_L 0 (Nat.zero_le m), Polynomial.coeff_coe, hL0,
        one_mul, one_mul] at hderiv_eq
      exact add_left_cancel hderiv_eq
  have hres := hAB (m - 1) (by omega)
  dsimp only [A_m, B] at hres
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, Nat.sub_add_cancel hm] at hres
  exact hres

/-! ### Resultant Mixed Weight & Elementary Polynomiality -/

private noncomputable def resMixedWeight (f : (ZMod p)[X]) (b : ZMod p) (g : (ZMod p)[X]) : ℂ :=
  (quadraticChar (ZMod p) (Polynomial.resultant g f) : ℂ) *
    (ZMod.stdAddChar (b * (-g.nextCoeff)) : ℂ)

private lemma nextCoeff_mul_monic {R : Type*} [CommRing R] [Nontrivial R]
    {g₁ g₂ : R[X]} (h₁ : g₁.Monic) (h₂ : g₂.Monic) :
    (g₁ * g₂).nextCoeff = g₁.nextCoeff + g₂.nextCoeff := by
  rcases eq_or_ne g₁.natDegree 0 with hd1 | hd1
  · have hg1 : g₁ = 1 := eq_one_of_monic_natDegree_zero h₁ hd1
    rw [hg1, one_mul, show (1 : R[X]).nextCoeff = 0 by simp [nextCoeff], zero_add]
  · rcases eq_or_ne g₂.natDegree 0 with hd2 | hd2
    · have hg2 : g₂ = 1 := eq_one_of_monic_natDegree_zero h₂ hd2
      rw [hg2, mul_one, show (1 : R[X]).nextCoeff = 0 by simp [nextCoeff], add_zero]
    · have hd1_pos : 0 < g₁.natDegree := Nat.pos_of_ne_zero hd1
      have hd2_pos : 0 < g₂.natDegree := Nat.pos_of_ne_zero hd2
      have hdm : (g₁ * g₂).natDegree = g₁.natDegree + g₂.natDegree := h₁.natDegree_mul h₂
      rw [nextCoeff_of_natDegree_pos (by omega), nextCoeff_of_natDegree_pos hd1_pos,
        nextCoeff_of_natDegree_pos hd2_pos, hdm, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ g₁.coeff i * g₂.coeff j)]
      set d₁ := g₁.natDegree
      set d₂ := g₂.natDegree
      have h12 : d₁ - 1 ∈ range (d₁ + d₂ - 1 + 1) := Finset.mem_range.mpr (by omega)
      have h21 : d₁ ∈ range (d₁ + d₂ - 1 + 1) := Finset.mem_range.mpr (by omega)
      have hne : d₁ - 1 ≠ d₁ := by omega
      have hzero : ∀ i ∈ range (d₁ + d₂ - 1 + 1), i ≠ d₁ - 1 → i ≠ d₁ →
          g₁.coeff i * g₂.coeff (d₁ + d₂ - 1 - i) = 0 := fun i _ hne1 hne2 ↦ by
        rcases lt_or_gt_of_ne hne2 with hlt | hgt
        · have : d₂ < d₁ + d₂ - 1 - i := by omega
          rw [coeff_eq_zero_of_natDegree_lt this, mul_zero]
        · rw [coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
      rw [← Finset.add_sum_erase _ _ h21,
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, h12⟩),
        Finset.sum_eq_zero (fun i hi ↦
          hzero i (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
            (Finset.ne_of_mem_erase hi) (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi))),
        add_zero, show d₁ + d₂ - 1 - d₁ = d₂ - 1 by omega,
        show d₁ + d₂ - 1 - (d₁ - 1) = d₂ by omega, h₁.coeff_natDegree, h₂.coeff_natDegree,
        one_mul, mul_one, add_comm]

private lemma resMixedWeight_one (f : (ZMod p)[X]) (b : ZMod p) : resMixedWeight f b 1 = 1 := by
  unfold resMixedWeight
  have hres : Polynomial.resultant (1 : (ZMod p)[X]) f = 1 := by
    change Polynomial.resultant (C 1) f (1 : (ZMod p)[X]).natDegree f.natDegree = 1
    rw [natDegree_one, Polynomial.resultant_C_zero_left, one_pow]
  rw [hres, map_one, Int.cast_one, one_mul, show (1 : (ZMod p)[X]).nextCoeff = 0 by simp [nextCoeff],
    neg_zero, mul_zero, AddChar.map_zero_eq_one]

private lemma resMixedWeight_mul (f : (ZMod p)[X]) (b : ZMod p)
    (g₁ g₂ : (ZMod p)[X]) (h₁ : g₁.Monic) (h₂ : g₂.Monic) :
    resMixedWeight f b (g₁ * g₂) = resMixedWeight f b g₁ * resMixedWeight f b g₂ := by
  unfold resMixedWeight
  have hres : Polynomial.resultant (g₁ * g₂) f =
      Polynomial.resultant g₁ f * Polynomial.resultant g₂ f := by
    change Polynomial.resultant (g₁ * g₂) f (g₁ * g₂).natDegree f.natDegree =
      Polynomial.resultant g₁ f g₁.natDegree f.natDegree *
        Polynomial.resultant g₂ f g₂.natDegree f.natDegree
    rw [h₁.natDegree_mul h₂]
    exact Polynomial.resultant_mul_left g₁ g₂ f f.natDegree le_rfl
  rw [hres, map_mul, Int.cast_mul, nextCoeff_mul_monic h₁ h₂, neg_add, mul_add,
    AddChar.map_add_eq_mul]
  ring

private lemma resMixedWeight_X_sub_C (f : (ZMod p)[X]) (b x : ZMod p) :
    resMixedWeight f b (X - C x) =
      (quadraticChar (ZMod p) (f.eval x) : ℂ) * (ZMod.stdAddChar (b * x) : ℂ) := by
  unfold resMixedWeight
  have hres : Polynomial.resultant (X - C x) f = f.eval x := by
    change Polynomial.resultant (X - C x) f (X - C x).natDegree f.natDegree = f.eval x
    rw [natDegree_X_sub_C]
    have h := Polynomial.resultant_X_sub_C_pow_left x f 1 f.natDegree le_rfl
    rw [pow_one, pow_one] at h
    exact h
  have hnext : (X - C x).nextCoeff = -x := by
    rw [show (X - C x : (ZMod p)[X]) = C 1 * X + C (-x) by simp [sub_eq_add_neg]]
    exact nextCoeff_C_mul_X_add_C one_ne_zero (-x)
  rw [hres, hnext, neg_neg]

/-- Finite set of all polynomials over `ZMod p` of degree `< d` (exact cardinality `p ^ d`). -/
private noncomputable def polysLt (d : ℕ) : Finset (ZMod p)[X] :=
  Finset.univ.image fun c : Fin d → ZMod p ↦ ∑ i : Fin d, C (c i) * X ^ i.1

private lemma mem_polysLt {d : ℕ} (hd : 0 < d) {R : (ZMod p)[X]} :
    R ∈ (polysLt d : Finset (ZMod p)[X]) ↔ R.natDegree < d := by
  simp only [polysLt, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨c, rfl⟩
    refine (natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    refine ⟨hd, fun i _ ↦ ?_⟩
    exact (natDegree_C_mul_le _ _).trans_lt ((natDegree_X_pow_le _).trans_lt i.isLt)
  · intro hdeg
    refine ⟨fun i ↦ R.coeff i.1, ?_⟩
    ext k
    rw [finsetSum_coeff]
    simp_rw [coeff_C_mul_X_pow]
    by_cases hk : k < d
    · rw [Finset.sum_eq_single ⟨k, hk⟩
        (fun i _ hi ↦ by simp [show k ≠ i.1 from fun e ↦ hi (Fin.ext e.symm)])
        (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
      simp
    · rw [Finset.sum_eq_zero fun i _ ↦ by simp [show k ≠ i.1 by have := i.isLt; omega],
        coeff_eq_zero_of_natDegree_lt (by omega)]

/-- Bijection between `monicPolys n` and `monicPolys (n - d) × polysLt d` via Euclidean division
by a monic polynomial `f` of degree `d ≤ n` (`d ≥ 1`). -/
private lemma sum_monicPolys_divMod {f : (ZMod p)[X]} (hf : f.Monic) (hd : 0 < f.natDegree)
    {n : ℕ} (hn : f.natDegree ≤ n) (F : (ZMod p)[X] → ℂ) :
    ∑ g ∈ (monicPolys n : Finset (ZMod p)[X]), F g =
      ∑ Q ∈ (monicPolys (n - f.natDegree) : Finset (ZMod p)[X]),
        ∑ R ∈ (polysLt f.natDegree : Finset (ZMod p)[X]), F (Q * f + R) := by
  classical
  set d := f.natDegree
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun QR ↦ QR.1 * f + QR.2) (fun g ↦ (g /ₘ f, g %ₘ f)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨Q, R⟩ hQR
    simp only [Finset.mem_product, mem_monicPolys, mem_polysLt hd] at hQR ⊢
    obtain ⟨⟨hQm, hQd⟩, hRd⟩ := hQR
    have hQf_m : (Q * f).Monic := hQm.mul hf
    have hQf_d : (Q * f).natDegree = n := by rw [hQm.natDegree_mul hf, hQd]; omega
    have hR_lt : R.natDegree < (Q * f).natDegree := by omega
    refine ⟨?_, by rw [natDegree_add_eq_left_of_natDegree_lt hR_lt, hQf_d]⟩
    rw [Polynomial.Monic, leadingCoeff_add_of_degree_lt' (degree_lt_degree hR_lt), hQf_m.leadingCoeff]
  · intro g hg
    simp only [mem_monicPolys, Finset.mem_product, mem_polysLt hd] at hg ⊢
    obtain ⟨hgm, hgd⟩ := hg
    have hdiv_eq : g = (g /ₘ f) * f + g %ₘ f := by
      have h := modByMonic_add_div g f
      linear_combination -h
    have hrem_lt : (g %ₘ f).natDegree < d := by
      rcases eq_or_ne (g %ₘ f) 0 with h0 | hne
      · rw [h0, natDegree_zero]; exact hd
      · exact natDegree_lt_natDegree hne (degree_modByMonic_lt g hf)
    have hQ_ne : g /ₘ f ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul, zero_add] at hdiv_eq
      have := congrArg natDegree hdiv_eq; omega
    have hQ_deg : (g /ₘ f).natDegree = n - d := by
      have h1 : ((g /ₘ f) * f).natDegree = (g /ₘ f).natDegree + d :=
        natDegree_mul hQ_ne hf.ne_zero
      have h2 : g.natDegree = ((g /ₘ f) * f).natDegree := by
        conv_lhs => rw [hdiv_eq]
        exact natDegree_add_eq_left_of_natDegree_lt (by omega)
      omega
    have hQ_m : (g /ₘ f).Monic := by
      have hlt : (g %ₘ f).natDegree < ((g /ₘ f) * f).natDegree := by
        rw [natDegree_mul hQ_ne hf.ne_zero, hQ_deg]; omega
      have hlc := congrArg leadingCoeff hdiv_eq
      rw [hgm.leadingCoeff, leadingCoeff_add_of_degree_lt' (degree_lt_degree hlt),
        leadingCoeff_mul, hf.leadingCoeff, mul_one] at hlc
      exact hlc.symm
    exact ⟨⟨hQ_m, hQ_deg⟩, hrem_lt⟩
  · rintro ⟨Q, R⟩ hQR
    simp only [Finset.mem_product, mem_monicPolys, mem_polysLt hd] at hQR
    have hR_deg : R.degree < f.degree := by
      rw [degree_eq_natDegree hf.ne_zero]
      rcases eq_or_ne R 0 with rfl | hne
      · rw [degree_zero]; exact WithBot.bot_lt_coe _
      · rw [degree_eq_natDegree hne]; exact_mod_cast hQR.2
    have hmod : (Q * f + R) %ₘ f = R := by
      rw [add_comm, mul_comm Q f, add_modByMonic,
        (modByMonic_eq_zero_iff_dvd hf).mpr (dvd_mul_right f Q), add_zero,
        (modByMonic_eq_self_iff hf).mpr hR_deg]
    have hdiv : (Q * f + R) /ₘ f = Q := by
      have h := modByMonic_add_div (Q * f + R) f
      rw [hmod] at h
      have hmul : f * ((Q * f + R) /ₘ f) = f * Q := by linear_combination h
      exact mul_left_cancel₀ hf.ne_zero hmul
    exact Prod.ext hdiv hmod
  · intro g _
    have h := modByMonic_add_div g f
    linear_combination h
  · intro _ _; rfl

private lemma sum_monicPolys_stdAddChar_nextCoeff_eq_zero {k : ℕ} (hk : 1 ≤ k)
    {b : ZMod p} (hb : b ≠ 0) :
    ∑ Q ∈ (monicPolys k : Finset (ZMod p)[X]), (ZMod.stdAddChar (b * (-Q.nextCoeff)) : ℂ) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [monicPolys, Finset.sum_image (fun c₁ _ c₂ _ h ↦ mkMonic_injective (m + 1) h)]
  have hnext_mk : ∀ c : Fin (m + 1) → ZMod p, (mkMonic (m + 1) c).nextCoeff = c (Fin.last m) := fun c ↦ by
    rw [nextCoeff_of_natDegree_pos (by rw [mkMonic_natDegree]; omega), mkMonic_natDegree,
      coeff_mkMonic, dite_eq_left (by omega)]
    rfl
  simp_rw [hnext_mk]
  have hsum_eq : (∑ c : Fin (m + 1) → ZMod p, (ZMod.stdAddChar (b * (-c (Fin.last m))) : ℂ)) =
      ∑ g : Fin m → ZMod p, ∑ a : ZMod p, (ZMod.stdAddChar (b * (-a)) : ℂ) := by
    rw [← Finset.sum_product']
    refine Finset.sum_nbij'
      (fun c : Fin (m + 1) → ZMod p ↦ (fun i : Fin m ↦ c i.castSucc, c (Fin.last m)))
      (fun ga : (Fin m → ZMod p) × ZMod p ↦ Fin.snoc ga.1 ga.2)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun c _ ↦ funext fun j ↦ by
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simp
        · simp)
      (fun ⟨g, a⟩ _ ↦ Prod.ext (funext fun i ↦ by simp) (by simp))
      (fun _ _ ↦ rfl)
  rw [hsum_eq]
  refine Finset.sum_eq_zero fun _ _ ↦ ?_
  have hnegb : -b ≠ 0 := neg_ne_zero.mpr hb
  have hrew : ∀ a : ZMod p, b * (-a) = (-b) * a := fun a ↦ by ring
  simp_rw [hrew]
  rw [sum_stdAddChar_mul (-b), ite_eq_right hnegb]

/-- Elementary polynomiality of `monicLSeries (resMixedWeight f b)` for `b ≠ 0` and `n > f.natDegree`! -/
private lemma coeff_monicLSeries_resMixedWeight_eq_zero_of_ne_zero
    {f : (ZMod p)[X]} (hf : f.Monic) (hd : 0 < f.natDegree) {b : ZMod p} (hb : b ≠ 0)
    {n : ℕ} (hn : f.natDegree < n) :
    PowerSeries.coeff n (monicLSeries (resMixedWeight f b)) = 0 := by
  set d := f.natDegree
  rw [coeff_monicLSeries, sum_monicPolys_divMod hf hd hn.le]
  have hterm : ∀ Q ∈ (monicPolys (n - d) : Finset (ZMod p)[X]),
      ∀ R ∈ (polysLt d : Finset (ZMod p)[X]),
      resMixedWeight f b (Q * f + R) =
        (quadraticChar (ZMod p) (Polynomial.resultant R f n d) : ℂ) *
          (ZMod.stdAddChar (b * (-f.nextCoeff)) : ℂ) *
          (ZMod.stdAddChar (b * (-Q.nextCoeff)) : ℂ) := fun Q hQ R hR ↦ by
    obtain ⟨hQm, hQd⟩ := mem_monicPolys.mp hQ
    have hRd : R.natDegree < d := (mem_polysLt hd).mp hR
    have hQf_deg : (Q * f).natDegree = n := by rw [hQm.natDegree_mul hf, hQd]; omega
    have hg_deg : (Q * f + R).natDegree = n := by
      rw [natDegree_add_eq_left_of_natDegree_lt (by omega), hQf_deg]
    have hres : Polynomial.resultant (Q * f + R) f = Polynomial.resultant R f n d := by
      change Polynomial.resultant (Q * f + R) f (Q * f + R).natDegree d = _
      rw [hg_deg, add_comm, mul_comm Q f]
      exact Polynomial.resultant_add_mul_left R f Q n d (by omega) le_rfl
    have hnext : (Q * f + R).nextCoeff = Q.nextCoeff + f.nextCoeff := by
      rw [nextCoeff_of_natDegree_pos (by omega), hg_deg, coeff_add,
        coeff_eq_zero_of_natDegree_lt (by omega : R.natDegree < n - 1), add_zero,
        ← hQf_deg, ← nextCoeff_of_natDegree_pos (by omega), nextCoeff_mul_monic hQm hf]
    unfold resMixedWeight
    rw [hres, hnext, neg_add, mul_add, AddChar.map_add_eq_mul]; ring
  have hfact :
      (∑ Q ∈ (monicPolys (n - d) : Finset (ZMod p)[X]),
        ∑ R ∈ (polysLt d : Finset (ZMod p)[X]), resMixedWeight f b (Q * f + R)) =
      (∑ Q ∈ (monicPolys (n - d) : Finset (ZMod p)[X]),
        (ZMod.stdAddChar (b * (-Q.nextCoeff)) : ℂ)) *
      (∑ R ∈ (polysLt d : Finset (ZMod p)[X]),
        (quadraticChar (ZMod p) (Polynomial.resultant R f n d) : ℂ) *
          (ZMod.stdAddChar (b * (-f.nextCoeff)) : ℂ)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun Q hQ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun R hR ↦ ?_
    rw [hterm Q hQ R hR]; ring
  rw [hfact, sum_monicPolys_stdAddChar_nextCoeff_eq_zero (by omega) hb, zero_mul]

/-- **Frobenius-Orbit Splitting of Minimal Polynomials over `ZMod p`:**
For any finite field `E` with `[Algebra (ZMod p) E]` and any `x : E`, letting `q = minpoly (ZMod p) x`
and `e = q.natDegree`:
1. `e ≥ 1` and `x ^ (p ^ e) = x`,
2. The `e` Frobenius conjugates `x ^ (p ^ j)` (`j < e`) are pairwise distinct,
3. `q.map (algebraMap (ZMod p) E) = ∏ j ∈ range e, (X - C (x ^ (p ^ j)))`! -/
private lemma map_minpoly_eq_prod_X_sub_frob {E : Type*} [Field E] [Fintype E]
    [Algebra (ZMod p) E] (x : E) :
    let q := minpoly (ZMod p) x
    let e := q.natDegree
    0 < e ∧
    x ^ (p ^ e) = x ∧
    (∀ j₁ < e, ∀ j₂ < e, x ^ (p ^ j₁) = x ^ (p ^ j₂) → j₁ = j₂) ∧
    q.map (algebraMap (ZMod p) E) = ∏ j ∈ range e, (X - C (x ^ (p ^ j))) := by
  classical
  have : CharP E p := charP_of_injective_algebraMap (algebraMap (ZMod p) E).injective p
  intro q e
  have hint : IsIntegral (ZMod p) x := Algebra.IsIntegral.isIntegral x
  have hq_irr : Irreducible q := minpoly.irreducible hint
  have hq_mon : q.Monic := minpoly.monic hint
  have he_pos : 0 < e := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hq_irr)
  -- `K := (ZMod p)⟮x⟯` has cardinality `p ^ e`, so `x ^ (p ^ e) = x`!
  set K := IntermediateField.adjoin (ZMod p) ({x} : Set E)
  have hK_fin : Module.finrank (ZMod p) K = e := IntermediateField.adjoin.finrank hint
  have hK_card : Fintype.card K = p ^ e := by
    rw [Module.card_eq_pow_finrank (K := ZMod p) (V := K), ZMod.card, hK_fin]
  have hx_mem : x ∈ K := IntermediateField.mem_adjoin_simple_self (ZMod p) x
  have hx_pow_e : x ^ (p ^ e) = x := by
    have h := FiniteField.pow_card (⟨x, hx_mem⟩ : K)
    rw [hK_card] at h
    exact congrArg Subtype.val h
  -- Injectivity of `j ↦ x ^ (p ^ j)` on `range e`:
  have hinj : ∀ j₁ < e, ∀ j₂ < e, x ^ (p ^ j₁) = x ^ (p ^ j₂) → j₁ = j₂ := by
    intro j₁ hj₁ j₂ hj₂ heq
    by_contra hne
    wlog hlt : j₁ < j₂ generalizing j₁ j₂
    · exact this j₂ hj₂ j₁ hj₁ heq.symm (Ne.symm hne) (by omega)
    set r := j₂ - j₁
    have hr_pos : 0 < r := by omega
    have hr_lt : r < e := by omega
    -- Frobenius `z ↦ z ^ (p ^ j₁)` is injective in char `p`, so `x = x ^ (p ^ r)`!
    have hx_r : x ^ (p ^ r) = x := by
      have hpow_eq : (x ^ (p ^ r)) ^ (p ^ j₁) = x ^ (p ^ j₁) := by
        rw [← pow_mul, ← pow_add, show r + j₁ = j₂ by omega, heq]
      have hsub0 : (x ^ (p ^ r) - x) ^ (p ^ j₁) = 0 := by
        rw [sub_pow_char_pow, hpow_eq, sub_self]
      exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub0)
    -- Every `z ∈ K` satisfies `z ^ (p ^ r) = z`, contradicting `|K| = p ^ e > p ^ r`!
    have hK_sub : ∀ z ∈ K, z ^ (p ^ r) = z := by
      intro z hz
      have hfix : z ∈ ({y : E | y ^ (p ^ r) = y} : Set E) := by
        -- Show `{y : E | y ^ (p ^ r) = y}` is an `IntermediateField (ZMod p) E` containing `x`!
        let F_fix : IntermediateField (ZMod p) E :=
          { toSubalgebra :=
              { carrier := {y : E | y ^ (p ^ r) = y}
                add_mem' := fun ha hb ↦ by show (_ + _) ^ _ = _; rw [add_pow_char_pow, ha, hb]
                mul_mem' := fun ha hb ↦ by show (_ * _) ^ _ = _; rw [mul_pow, ha, hb]
                algebraMap_mem' := fun c ↦ by
                  show (algebraMap (ZMod p) E c) ^ (p ^ r) = algebraMap (ZMod p) E c
                  rw [← map_pow, ZMod.pow_card_pow] }
            inv_mem' := fun a ha ↦ by show a⁻¹ ^ (p ^ r) = a⁻¹; rw [inv_pow, ha] }
        have hle : K ≤ F_fix := IntermediateField.adjoin_le_iff.mpr (by
          intro y hy; rw [Set.mem_singleton_iff.mp hy]; exact hx_r)
        exact hle hz
      exact hfix
    set P_r : E[X] := X ^ (p ^ r) - X
    have hpr_gt : 1 < p ^ r := one_lt_pow₀ hp.out.one_lt hr_pos.ne'
    have hPr_deg : P_r.natDegree = p ^ r := natDegree_X_pow_sub_X hpr_gt
    have hPr_ne : P_r ≠ 0 := fun h0 ↦ by
      have := congrArg natDegree h0; rw [hPr_deg, natDegree_zero] at this; omega
    have hcard_le : Fintype.card K ≤ p ^ r := by
      have hsub : (Finset.univ : Finset K).image Subtype.val ⊆ P_r.roots.toFinset := by
        intro y hy
        obtain ⟨⟨z, hz⟩, _, rfl⟩ := Finset.mem_image.mp hy
        rw [Multiset.mem_toFinset, mem_roots hPr_ne, IsRoot.def, eval_sub, eval_pow, eval_X,
          hK_sub z hz, sub_self]
      calc Fintype.card K = ((Finset.univ : Finset K).image Subtype.val).card := by
            rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ]
        _ ≤ P_r.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ P_r.roots.card := Multiset.toFinset_card_le _
        _ ≤ P_r.natDegree := Polynomial.card_roots' P_r
        _ = p ^ r := hPr_deg
    rw [hK_card] at hcard_le
    exact absurd (Nat.pow_lt_pow_right hp.out.one_lt hr_lt) (not_lt.mpr hcard_le)
  -- Each `x ^ (p ^ j)` is a root of `q.map i`!
  have hroot_j : ∀ j : ℕ, (q.map (algebraMap (ZMod p) E)).eval (x ^ (p ^ j)) = 0 := fun j ↦ by
    have hpow_eval : ∀ (P : (ZMod p)[X]) (y : E),
        (P.map (algebraMap (ZMod p) E)).eval (y ^ (p ^ j)) =
          ((P.map (algebraMap (ZMod p) E)).eval y) ^ (p ^ j) := by
      intro P y
      induction P using Polynomial.induction_on' with
      | add P₁ P₂ ih₁ ih₂ =>
        rw [Polynomial.map_add, eval_add, eval_add, add_pow_char_pow, ih₁, ih₂]
      | monomial n a =>
        rw [Polynomial.map_monomial, eval_monomial, eval_monomial, mul_pow,
          ← map_pow, ZMod.pow_card_pow, ← pow_mul, mul_comm (p ^ j) n, pow_mul]
    rw [hpow_eval, eval_map, ← aeval_def, minpoly.aeval, zero_pow (pow_ne_zero j hp.out.ne_zero)]
  -- Since the `e` roots are pairwise distinct, `∏ j ∈ range e, (X - C (x^(p^j)))` divides `q.map i`,
  -- and both are monic of degree `e`, hence EQUAL!
  set G : E[X] := ∏ j ∈ range e, (X - C (x ^ (p ^ j)))
  have hG_mon : G.Monic := monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C _
  have hG_deg : G.natDegree = e := by
    dsimp only [G]
    rw [natDegree_prod_of_monic _ _ (fun j _ ↦ monic_X_sub_C _)]
    simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  have hdvd : G ∣ q.map (algebraMap (ZMod p) E) := by
    refine Finset.prod_dvd_of_coprime ?_ fun j _ ↦ dvd_iff_isRoot.mpr (hroot_j j)
    intro j₁ hj₁ j₂ hj₂ hne
    exact isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun h ↦
      hne (hinj j₁ (Finset.mem_range.mp hj₁) j₂ (Finset.mem_range.mp hj₂) h)))
  obtain ⟨Q, hQ⟩ := hdvd
  have hQ_mon : Q.Monic := by
    have hlc := congrArg leadingCoeff hQ
    rw [(hq_mon.map _).leadingCoeff, leadingCoeff_mul, hG_mon.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hQ_deg : Q.natDegree = 0 := by
    have hd := congrArg natDegree hQ
    rw [hq_mon.natDegree_map, hG_mon.natDegree_mul hQ_mon, hG_deg] at hd
    omega
  have hQ_one : Q = 1 := eq_one_of_monic_natDegree_zero hQ_mon hQ_deg
  rw [hQ_one, mul_one] at hQ
  exact ⟨he_pos, hx_pow_e, hinj, hQ⟩

/-- Right-resultant `resRight f R = Res(f, R, deg f, deg R)` — completely multiplicative in `R`
and invariant modulo `f` when `f` is monic of degree `≥ 1`! -/
private noncomputable def resRight (f R : (ZMod p)[X]) : ZMod p :=
  Polynomial.resultant f R f.natDegree R.natDegree

private lemma resRight_one (f : (ZMod p)[X]) : resRight f 1 = 1 := by
  unfold resRight
  change Polynomial.resultant f (C 1) f.natDegree (1 : (ZMod p)[X]).natDegree = 1
  rw [natDegree_one, Polynomial.resultant_C_zero_right, one_pow]

private lemma resRight_zero {f : (ZMod p)[X]} (hd : 0 < f.natDegree) : resRight f 0 = 0 := by
  unfold resRight
  rw [natDegree_zero, Polynomial.resultant_zero_right, zero_pow hd.ne', pow_zero, mul_one]

private lemma resRight_mul {f : (ZMod p)[X]} (hd : 0 < f.natDegree) (A B : (ZMod p)[X]) :
    resRight f (A * B) = resRight f A * resRight f B := by
  rcases eq_or_ne A 0 with rfl | hA
  · rw [zero_mul, resRight_zero hd, zero_mul]
  · rcases eq_or_ne B 0 with rfl | hB
    · rw [mul_zero, resRight_zero hd, mul_zero]
    · unfold resRight
      rw [natDegree_mul hA hB]
      exact Polynomial.resultant_mul_right f A B f.natDegree le_rfl

private lemma resRight_eq_resultant_of_le {f R : (ZMod p)[X]} (hf : f.Monic)
    {m : ℕ} (hm : R.natDegree ≤ m) :
    Polynomial.resultant f R f.natDegree m = resRight f R := by
  have h := Polynomial.resultant_add_right_deg f R f.natDegree R.natDegree (m - R.natDegree) le_rfl
  rw [Nat.add_sub_of_le hm, hf.coeff_natDegree, one_pow, one_mul] at h
  exact h

private lemma resRight_add_mul {f : (ZMod p)[X]} (hf : f.Monic) (R Q : (ZMod p)[X]) :
    resRight f (R + f * Q) = resRight f R := by
  set M := max (R + f * Q).natDegree (max R.natDegree (Q.natDegree + f.natDegree))
  have h1 : (R + f * Q).natDegree ≤ M := le_max_left _ _
  have h2 : R.natDegree ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have h3 : Q.natDegree + f.natDegree ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  rw [← resRight_eq_resultant_of_le hf h1, ← resRight_eq_resultant_of_le hf h2]
  exact Polynomial.resultant_add_mul_right f R Q f.natDegree M h3 le_rfl

private lemma resRight_modByMonic {f : (ZMod p)[X]} (hf : f.Monic) (R : (ZMod p)[X]) :
    resRight f (R %ₘ f) = resRight f R := by
  have h := modByMonic_add_div R f
  conv_rhs => rw [← h]
  exact (resRight_add_mul hf (R %ₘ f) (R /ₘ f)).symm

private lemma resRight_mul_left {f₁ f₂ : (ZMod p)[X]} (h₁ : f₁.Monic) (h₂ : f₂.Monic)
    (R : (ZMod p)[X]) :
    resRight (f₁ * f₂) R = resRight f₁ R * resRight f₂ R := by
  unfold resRight
  rw [h₁.natDegree_mul h₂]
  exact Polynomial.resultant_mul_left f₁ f₂ R R.natDegree le_rfl

/-- Helper: in an odd finite field `L = AdjoinRoot q` (`q` monic irreducible over `ZMod p`),
for any `U₀ : (ZMod p)[X]` with `y = AdjoinRoot.mk q U₀`:
`quadraticChar (ZMod p) (resRight q U₀) = quadraticChar L y`! -/
private lemma quadraticChar_resRight_irred_eq_adjoinRoot (hp3 : 3 ≤ p)
    {q : (ZMod p)[X]} (hqm : q.Monic) (hqi : Irreducible q) [Fact (Irreducible q)]
    [Fintype (AdjoinRoot q)] [DecidableEq (AdjoinRoot q)] (U₀ : (ZMod p)[X]) :
    quadraticChar (ZMod p) (resRight q U₀) = quadraticChar (AdjoinRoot q) (AdjoinRoot.mk q U₀) := by
  let L := AdjoinRoot q
  set α : L := AdjoinRoot.root q
  set y : L := AdjoinRoot.mk q U₀
  have hcharL : CharP L p := charP_of_injective_algebraMap (algebraMap (ZMod p) L).injective p
  have hrcL : ringChar L ≠ 2 := by rw [ringChar.eq L p]; omega
  have hrcp : ringChar (ZMod p) ≠ 2 := by rw [ringChar.eq (ZMod p) p]; omega
  have hmin : minpoly (ZMod p) α = q := by
    symm
    exact minpoly.eq_of_irreducible_of_monic hqi (by rw [aeval_def]; exact AdjoinRoot.eval₂_root q) hqm
  have hcardL : Fintype.card L = p ^ q.natDegree := by
    rw [Module.card_eq_pow_finrank (K := ZMod p) (V := L), ZMod.card,
      (AdjoinRoot.powerBasis hqm.ne_zero).finrank, AdjoinRoot.powerBasis_dim hqm.ne_zero]
  obtain ⟨he_pos, _, _, hq_split⟩ := map_minpoly_eq_prod_X_sub_frob (p := p) (E := L) α
  rw [hmin] at hq_split he_pos
  -- Compute `algebraMap (ZMod p) L (resRight q U₀) = y ^ (∑ j ∈ range q.natDegree, p ^ j)`!
  have hres_norm : algebraMap (ZMod p) L (resRight q U₀) =
      y ^ (∑ j ∈ range q.natDegree, p ^ j) := by
    unfold resRight
    rw [← Polynomial.resultant_map_map (φ := algebraMap (ZMod p) L), hq_split]
    have hprod_deg : (∏ j ∈ range q.natDegree, (X - C (α ^ (p ^ j)))).natDegree = q.natDegree := by
      rw [natDegree_prod_of_monic _ _ (fun j _ ↦ monic_X_sub_C _)]
      simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    have hU_deg : (U₀.map (algebraMap (ZMod p) L)).natDegree ≤ U₀.natDegree := natDegree_map_le
    have hprod_lc : ∏ j ∈ range q.natDegree, (X - C (α ^ (p ^ j))).leadingCoeff ≠ 0 := by
      rw [Finset.prod_eq_one (fun j _ ↦ (monic_X_sub_C _).leadingCoeff)]; exact one_ne_zero
    have hres_prod := Polynomial.resultant_prod_left (range q.natDegree)
      (fun j ↦ X - C (α ^ (p ^ j))) (U₀.map (algebraMap (ZMod p) L)) U₀.natDegree hprod_lc hU_deg
    rw [hprod_deg] at hres_prod
    rw [hres_prod]
    have hterm : ∀ j ∈ range q.natDegree,
        Polynomial.resultant (X - C (α ^ (p ^ j))) (U₀.map (algebraMap (ZMod p) L))
          (X - C (α ^ (p ^ j))).natDegree U₀.natDegree = y ^ (p ^ j) := fun j _ ↦ by
      rw [natDegree_X_sub_C]
      have h := Polynomial.resultant_X_sub_C_pow_left (α ^ (p ^ j))
        (U₀.map (algebraMap (ZMod p) L)) 1 U₀.natDegree hU_deg
      rw [pow_one, pow_one] at h
      rw [h]
      have heval_pow : ∀ (P : (ZMod p)[X]),
          (P.map (algebraMap (ZMod p) L)).eval (α ^ (p ^ j)) =
            ((P.map (algebraMap (ZMod p) L)).eval α) ^ (p ^ j) := fun P ↦ by
        induction P using Polynomial.induction_on' with
        | add P₁ P₂ ih₁ ih₂ =>
          rw [Polynomial.map_add, eval_add, eval_add, add_pow_char_pow, ih₁, ih₂]
        | monomial n a =>
          rw [Polynomial.map_monomial, eval_monomial, eval_monomial, mul_pow,
            ← map_pow, ZMod.pow_card_pow, ← pow_mul, mul_comm (p ^ j) n, pow_mul]
      rw [heval_pow, eval_map, ← aeval_def, AdjoinRoot.aeval_eq]
    rw [Finset.prod_congr rfl hterm, Finset.prod_pow_eq_pow_sum]
  -- Compare `(quadraticChar (ZMod p) (resRight q U₀) : L)` and `(quadraticChar L y : L)`!
  have hcast_eq : (quadraticChar (ZMod p) (resRight q U₀) : L) = (quadraticChar L y : L) := by
    rw [show ((quadraticChar (ZMod p) (resRight q U₀) : ℤ) : L) =
          algebraMap (ZMod p) L ((quadraticChar (ZMod p) (resRight q U₀) : ℤ) : ZMod p) by simp,
      quadraticChar_eq_pow_of_char_ne_two' hrcp, map_pow, hres_norm, ← pow_mul,
      quadraticChar_eq_pow_of_char_ne_two' hrcL]
    congr 1
    -- Show `(∑ j ∈ range e, p ^ j) * (Fintype.card (ZMod p) / 2) = Fintype.card L / 2`!
    rw [ZMod.card, hcardL]
    have hgeom : (∑ j ∈ range q.natDegree, p ^ j) * (p - 1) = p ^ q.natDegree - 1 := by
      have hz : ((∑ j ∈ range q.natDegree, (p : ℤ) ^ j) * ((p : ℤ) - 1)) =
          (p : ℤ) ^ q.natDegree - 1 := geom_sum_mul (p : ℤ) q.natDegree
      have h1 : 1 ≤ p := hp.out.one_le
      have h2 : 1 ≤ p ^ q.natDegree := Nat.one_le_pow _ _ hp.out.pos
      zify [h1, h2]
      simpa using hz
    have hp_odd : p % 2 = 1 := by rcases hp.out.eq_two_or_odd with rfl | h <;> omega
    have hpe_odd : p ^ q.natDegree % 2 = 1 := by
      rw [Nat.pow_mod, hp_odd, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 2)]
    have hmul2 : 2 * ((∑ j ∈ range q.natDegree, p ^ j) * (p / 2)) =
        2 * (p ^ q.natDegree / 2) := by
      have hp2 : 2 * (p / 2) = p - 1 := by omega
      have hpe2 : 2 * (p ^ q.natDegree / 2) = p ^ q.natDegree - 1 := by omega
      calc 2 * ((∑ j ∈ range q.natDegree, p ^ j) * (p / 2))
          = (∑ j ∈ range q.natDegree, p ^ j) * (2 * (p / 2)) := by ring
        _ = (∑ j ∈ range q.natDegree, p ^ j) * (p - 1) := by rw [hp2]
        _ = p ^ q.natDegree - 1 := hgeom
        _ = 2 * (p ^ q.natDegree / 2) := hpe2.symm
    omega
  -- Since `quadraticChar` takes values in `{-1, 0, 1}` and `char L = p ≥ 3`, equality in `L` forces equality in `ℤ`!
  have hval_inj : ∀ a b : ℤ, (a = 0 ∨ a = 1 ∨ a = -1) → (b = 0 ∨ b = 1 ∨ b = -1) →
      (a : L) = (b : L) → a = b := by
    intro a b ha hb hab
    have h2ne : (2 : L) ≠ 0 := by
      intro h0
      have h2p : p ∣ 2 := (CharP.cast_eq_zero_iff L p 2).mp (by simpa using h0)
      have := Nat.le_of_dvd (by decide) h2p; omega
    have h1ne : (1 : L) ≠ 0 := one_ne_zero
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      simp only [Int.cast_zero, Int.cast_one, Int.cast_neg] at hab ⊢
    · exact absurd hab.symm h1ne
    · exact absurd (neg_eq_zero.mp hab.symm) h1ne
    · exact absurd hab h1ne
    · exact absurd (show (2 : L) = 0 by linear_combination hab) h2ne
    · exact absurd (neg_eq_zero.mp hab) h1ne
    · exact absurd (show (2 : L) = 0 by linear_combination -hab) h2ne
  have hdich_z : ∀ {K : Type} [Field K] [Fintype K] [DecidableEq K] (z : K),
      quadraticChar K z = 0 ∨ quadraticChar K z = 1 ∨ quadraticChar K z = -1 := fun z ↦ by
    rcases eq_or_ne z 0 with rfl | hne
    · exact Or.inl quadraticChar_zero
    · exact Or.inr (quadraticChar_dichotomy hne)
  exact hval_inj _ _ (hdich_z (K := ZMod p) _) (hdich_z (K := L) _) hcast_eq

/-- Elementary polynomiality of `monicLSeries (resMixedWeight f 0)` for `n ≥ f.natDegree` when
`p ≥ 3`, `f.Monic`, and `¬ IsSquare f`! -/
private lemma coeff_monicLSeries_resMixedWeight_zero_eq_zero (hp3 : 3 ≤ p)
    {f : (ZMod p)[X]} (hf : f.Monic) (hnsq : ¬ IsSquare f)
    {n : ℕ} (hn : f.natDegree ≤ n) :
    PowerSeries.coeff n (monicLSeries (resMixedWeight f 0)) = 0 := by
  classical
  have hd_pos : 0 < f.natDegree := by
    by_contra h0
    have hd0 : f.natDegree = 0 := by omega
    exact hnsq ⟨1, by rw [eq_one_of_monic_natDegree_zero hf hd0, one_mul]⟩
  set d := f.natDegree
  -- Find a monic irreducible factor `q ∣ f` of ODD multiplicity `e`, with `f = q ^ e * h` (`IsCoprime q h`)!
  obtain ⟨q, hqi, hq_odd⟩ : ∃ q : (ZMod p)[X], Irreducible q ∧ Odd (multiplicity q f) := by
    by_contra hall
    push Not at hall
    have hms_prod : ∀ s : Multiset (ZMod p)[X], s.prod = ∏ q ∈ s.toFinset, q ^ s.count q := by
      intro s
      induction s using Multiset.induction with
      | empty => simp
      | cons a s ih =>
        rw [Multiset.prod_cons, ih, Multiset.toFinset_cons]
        by_cases ha : a ∈ s.toFinset
        · rw [Finset.insert_eq_of_mem ha,
            ← Finset.mul_prod_erase s.toFinset (fun q : (ZMod p)[X] ↦ q ^ (a ::ₘ s).count q) ha,
            ← Finset.mul_prod_erase s.toFinset (fun q : (ZMod p)[X] ↦ q ^ s.count q) ha,
            Multiset.count_cons_self, pow_succ', mul_assoc]
          congr 2
          refine Finset.prod_congr rfl fun x hx ↦ ?_
          rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hx)]
        · rw [Finset.prod_insert ha, Multiset.count_cons_self,
            Multiset.count_eq_zero.mpr (by simpa [Multiset.mem_toFinset] using ha), pow_one]
          congr 1
          refine Finset.prod_congr rfl fun x hx ↦ ?_
          rw [Multiset.count_cons_of_ne (fun h : x = a ↦ ha (h ▸ hx))]
    set S := (UniqueFactorizationMonoid.normalizedFactors f).toFinset
    have hprod_eq : f = ∏ q ∈ S, q ^ (multiplicity q f) := by
      have hassoc := UniqueFactorizationMonoid.prod_normalizedFactors hf.ne_zero
      have hmon_prod : (UniqueFactorizationMonoid.normalizedFactors f).prod.Monic := by
        rw [hms_prod]
        refine monic_prod_of_monic _ _ fun q hq ↦ ?_
        exact ((Polynomial.mem_normalizedFactors_iff hf.ne_zero).mp
          (Multiset.mem_toFinset.mp hq)).2.1.pow _
      have heq_f : f = (UniqueFactorizationMonoid.normalizedFactors f).prod :=
        eq_of_monic_of_associated hf hmon_prod hassoc.symm
      conv_lhs => rw [heq_f, hms_prod]
      refine Finset.prod_congr rfl fun q hq ↦ ?_
      have hqi := UniqueFactorizationMonoid.irreducible_of_normalized_factor q
        (Multiset.mem_toFinset.mp hq)
      have hfin := FiniteMultiplicity.of_not_isUnit hqi.not_isUnit hf.ne_zero
      have hcnt : (UniqueFactorizationMonoid.normalizedFactors f).count q = multiplicity q f := by
        have h1 := UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors hqi hf.ne_zero
        rw [hfin.emultiplicity_eq_multiplicity,
          ((Polynomial.mem_normalizedFactors_iff hf.ne_zero).mp
            (Multiset.mem_toFinset.mp hq)).2.1.normalize_eq_self] at h1
        exact_mod_cast h1.symm
      rw [hcnt]
    apply hnsq
    refine ⟨∏ q ∈ S, q ^ (multiplicity q f / 2), ?_⟩
    rw [← Finset.prod_mul_distrib]
    conv_lhs => rw [hprod_eq]
    refine Finset.prod_congr rfl fun q hq ↦ ?_
    obtain ⟨m, hm⟩ := hall q (UniqueFactorizationMonoid.irreducible_of_normalized_factor q
      (Multiset.mem_toFinset.mp hq))
    rw [← pow_add]; congr 1; omega
  -- Normalize `q` to be monic!
  set qm : (ZMod p)[X] := C q.leadingCoeff⁻¹ * q
  have hq_lc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hqi.ne_zero
  have hu_q : IsUnit (C q.leadingCoeff⁻¹ : (ZMod p)[X]) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hq_lc))
  have hqm_mon : qm.Monic := by
    rw [Polynomial.Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hq_lc]
  have hqm_assoc : Associated q qm := (associated_unit_mul_left q _ hu_q).symm
  have hqm_irr : Irreducible qm := hqm_assoc.irreducible hqi
  have hqm_odd : Odd (multiplicity qm f) := by
    have hfin1 := FiniteMultiplicity.of_not_isUnit hqi.not_isUnit hf.ne_zero
    have hfin2 := FiniteMultiplicity.of_not_isUnit hqm_irr.not_isUnit hf.ne_zero
    have hpow_assoc : ∀ k : ℕ, Associated (q ^ k) (qm ^ k) := fun k ↦ by
      rcases hqm_assoc with ⟨u, hu⟩
      exact ⟨u ^ k, by rw [← hu, mul_pow]; rfl⟩
    have heq : multiplicity qm f = multiplicity q f := le_antisymm
      (hfin1.le_multiplicity_of_pow_dvd
        ((hpow_assoc (multiplicity qm f)).dvd_iff_dvd_left.mpr (pow_multiplicity_dvd qm f)))
      (hfin2.le_multiplicity_of_pow_dvd
        ((hpow_assoc (multiplicity q f)).dvd_iff_dvd_left.mp (pow_multiplicity_dvd q f)))
    rwa [heq]
  set e := multiplicity qm f
  have hfin_qm := FiniteMultiplicity.of_not_isUnit hqm_irr.not_isUnit hf.ne_zero
  obtain ⟨h, hfh⟩ := pow_multiplicity_dvd qm f
  have hndvd : ¬ qm ∣ h := fun ⟨r, hr⟩ ↦ by
    have := hfin_qm.le_multiplicity_of_pow_dvd ⟨r, by rw [hfh, hr, pow_succ]; ring⟩; omega
  have hcop : IsCoprime qm h := hqm_irr.coprime_iff_not_dvd.mpr hndvd
  have hh_mon : h.Monic := by
    have hlc := congrArg leadingCoeff hfh
    rw [hf.leadingCoeff, leadingCoeff_mul, (hqm_mon.pow e).leadingCoeff, one_mul] at hlc
    exact hlc.symm
  -- Find `U : (ZMod p)[X]` coprime to `f` with `quadraticChar (ZMod p) (resRight f U) = -1`!
  have hex_U : ∃ U : (ZMod p)[X], IsCoprime U f ∧ quadraticChar (ZMod p) (resRight f U) = -1 := by
    have : Fact (Irreducible qm) := ⟨hqm_irr⟩
    have : FiniteDimensional (ZMod p) (AdjoinRoot qm) := (AdjoinRoot.powerBasis hqm_mon.ne_zero).finite
    have : Finite (AdjoinRoot qm) := Module.finite_of_finite (ZMod p)
    let _ : Fintype (AdjoinRoot qm) := Fintype.ofFinite (AdjoinRoot qm)
    have hcharL : CharP (AdjoinRoot qm) p :=
      charP_of_injective_algebraMap (algebraMap (ZMod p) (AdjoinRoot qm)).injective p
    have hrcL : ringChar (AdjoinRoot qm) ≠ 2 := by rw [ringChar.eq (AdjoinRoot qm) p]; omega
    obtain ⟨y, hy⟩ := quadraticChar_exists_neg_one (F := AdjoinRoot qm) hrcL
    obtain ⟨U₀, hU₀⟩ := AdjoinRoot.mk_surjective (g := qm) y
    have hU₀_ndvd : ¬ qm ∣ U₀ := fun hdvd ↦ by
      have hy0 : y = 0 := by rw [← hU₀, AdjoinRoot.mk_eq_zero]; exact hdvd
      rw [hy0, quadraticChar_zero] at hy; omega
    obtain ⟨a, c, hac⟩ := hcop
    set U : (ZMod p)[X] := U₀ * (c * h) + a * qm
    have hU_mod_q : U = U₀ + qm * (a - U₀ * a) := by
      have : c * h = 1 - a * qm := by linear_combination hac
      dsimp only [U]; rw [this]; ring
    have hU_mod_h : U = 1 + h * (U₀ * c - c) := by
      have : a * qm = 1 - c * h := by linear_combination hac
      dsimp only [U]; rw [this]; ring
    have hcop_Uq : IsCoprime U qm := by
      rw [hU_mod_q]
      have hcop0 : IsCoprime U₀ qm := (hqm_irr.coprime_iff_not_dvd.mpr hU₀_ndvd).symm
      rcases hcop0 with ⟨x₁, x₂, hx⟩
      exact ⟨x₁, x₂ - x₁ * (a - U₀ * a), by linear_combination hx⟩
    have hcop_Uh : IsCoprime U h := by
      rw [hU_mod_h]
      exact ⟨1, -(U₀ * c - c), by ring⟩
    have hcop_Uf : IsCoprime U f := by
      rw [hfh]
      exact (hcop_Uq.pow_right).mul_right hcop_Uh
    have hres_q : resRight qm U = resRight qm U₀ := by
      rw [hU_mod_q]; exact resRight_add_mul hqm_mon U₀ (a - U₀ * a)
    have hres_h : resRight h U = 1 := by
      rw [hU_mod_h, resRight_add_mul hh_mon 1 (U₀ * c - c), resRight_one]
    have hres_f : resRight f U = (resRight qm U₀) ^ e := by
      have hres_pow : ∀ k : ℕ, resRight (qm ^ k) U = (resRight qm U) ^ k := fun k ↦ by
        induction k with
        | zero =>
          rw [pow_zero, pow_zero]; unfold resRight
          change Polynomial.resultant (C 1) U (1 : (ZMod p)[X]).natDegree U.natDegree = 1
          rw [natDegree_one, Polynomial.resultant_C_zero_left, one_pow]
        | succ k ih =>
          rw [pow_succ, pow_succ, resRight_mul_left (hqm_mon.pow k) hqm_mon, ih]
      rw [hfh, resRight_mul_left (hqm_mon.pow e) hh_mon, hres_pow e, hres_q, hres_h, mul_one]
    have hchi_q : quadraticChar (ZMod p) (resRight qm U₀) = -1 := by
      have h := quadraticChar_resRight_irred_eq_adjoinRoot hp3 hqm_mon hqm_irr U₀
      rw [hU₀, hy] at h
      exact h
    refine ⟨U, hcop_Uf, ?_⟩
    rw [hres_f, map_pow, hchi_q, hqm_odd.neg_one_pow]
  obtain ⟨U, hcop_Uf, hchi_U⟩ := hex_U
  -- Now show `∑ R ∈ polysLt d, (quadraticChar (ZMod p) (resRight f R) : ℂ) = 0` via `R ↦ (U * R) %ₘ f`!
  have hsum_R_zero : ∑ R ∈ (polysLt d : Finset (ZMod p)[X]),
      (quadraticChar (ZMod p) (resRight f R) : ℂ) = 0 := by
    obtain ⟨V, W, hVW⟩ := hcop_Uf
    have hbij : ∑ R ∈ (polysLt d : Finset (ZMod p)[X]),
        (quadraticChar (ZMod p) (resRight f R) : ℂ) =
        ∑ R ∈ (polysLt d : Finset (ZMod p)[X]),
          (quadraticChar (ZMod p) (resRight f ((U * R) %ₘ f)) : ℂ) := by
      symm
      refine Finset.sum_nbij' (fun R ↦ (U * R) %ₘ f) (fun R ↦ (V * R) %ₘ f) ?_ ?_ ?_ ?_ ?_
      · intro R _; rw [mem_polysLt hd_pos]
        rcases eq_or_ne ((U * R) %ₘ f) 0 with h0 | hne
        · rw [h0, natDegree_zero]; exact hd_pos
        · exact natDegree_lt_natDegree hne (degree_modByMonic_lt _ hf)
      · intro R _; rw [mem_polysLt hd_pos]
        rcases eq_or_ne ((V * R) %ₘ f) 0 with h0 | hne
        · rw [h0, natDegree_zero]; exact hd_pos
        · exact natDegree_lt_natDegree hne (degree_modByMonic_lt _ hf)
      · intro R hR
        have hRd : R.degree < f.degree := by
          rw [degree_eq_natDegree hf.ne_zero]
          rcases eq_or_ne R 0 with rfl | hne
          · rw [degree_zero]; exact WithBot.bot_lt_coe _
          · rw [degree_eq_natDegree hne]; exact_mod_cast (mem_polysLt hd_pos).mp hR
        have hsub : V * ((U * R) %ₘ f) - R = f * (-V * ((U * R) /ₘ f) - W * R) := by
          have hdm := modByMonic_add_div (U * R) f
          linear_combination V * hdm + R * hVW
        have hmod_eq : (V * ((U * R) %ₘ f)) %ₘ f = R %ₘ f := by
          rw [show V * ((U * R) %ₘ f) = R + f * (-V * ((U * R) /ₘ f) - W * R) by
              linear_combination hsub, add_modByMonic,
            (modByMonic_eq_zero_iff_dvd hf).mpr (dvd_mul_right f _), add_zero]
        rw [hmod_eq, (modByMonic_eq_self_iff hf).mpr hRd]
      · intro R hR
        have hRd : R.degree < f.degree := by
          rw [degree_eq_natDegree hf.ne_zero]
          rcases eq_or_ne R 0 with rfl | hne
          · rw [degree_zero]; exact WithBot.bot_lt_coe _
          · rw [degree_eq_natDegree hne]; exact_mod_cast (mem_polysLt hd_pos).mp hR
        have hsub : U * ((V * R) %ₘ f) - R = f * (-U * ((V * R) /ₘ f) - W * R) := by
          have hdm := modByMonic_add_div (V * R) f
          linear_combination U * hdm + R * hVW
        have hmod_eq : (U * ((V * R) %ₘ f)) %ₘ f = R %ₘ f := by
          rw [show U * ((V * R) %ₘ f) = R + f * (-U * ((V * R) /ₘ f) - W * R) by
              linear_combination hsub, add_modByMonic,
            (modByMonic_eq_zero_iff_dvd hf).mpr (dvd_mul_right f _), add_zero]
        rw [hmod_eq, (modByMonic_eq_self_iff hf).mpr hRd]
      · intro _ _; rfl
    have hneg : ∑ R ∈ (polysLt d : Finset (ZMod p)[X]),
        (quadraticChar (ZMod p) (resRight f ((U * R) %ₘ f)) : ℂ) =
        -(∑ R ∈ (polysLt d : Finset (ZMod p)[X]),
          (quadraticChar (ZMod p) (resRight f R) : ℂ)) := by
      have hterm : ∀ R : (ZMod p)[X],
          (quadraticChar (ZMod p) (resRight f ((U * R) %ₘ f)) : ℂ) =
          -(quadraticChar (ZMod p) (resRight f R) : ℂ) := fun R ↦ by
        rw [resRight_modByMonic hf, resRight_mul hd_pos, map_mul, hchi_U, neg_one_mul, Int.cast_neg]
      simp_rw [hterm, Finset.sum_neg_distrib]
    rw [hneg] at hbij
    have h2 : (2 : ℂ) * (∑ R ∈ (polysLt d : Finset (ZMod p)[X]),
        (quadraticChar (ZMod p) (resRight f R) : ℂ)) = 0 := by linear_combination hbij
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  -- Finally connect `monicLSeries (resMixedWeight f 0)` coeff `n` to `hsum_R_zero`!
  rw [coeff_monicLSeries, sum_monicPolys_divMod hf hd_pos hn]
  refine Finset.sum_eq_zero fun Q hQ ↦ ?_
  obtain ⟨hQm, hQd⟩ := mem_monicPolys.mp hQ
  have hterm : ∀ R ∈ (polysLt d : Finset (ZMod p)[X]),
      resMixedWeight f 0 (Q * f + R) =
        (quadraticChar (ZMod p) ((-1 : ZMod p) ^ (n * d)) : ℂ) *
          (quadraticChar (ZMod p) (resRight f R) : ℂ) := fun R hR ↦ by
    have hRd : R.natDegree < d := (mem_polysLt hd_pos).mp hR
    have hQf_deg : (Q * f).natDegree = n := by rw [hQm.natDegree_mul hf, hQd]; omega
    have hg_deg : (Q * f + R).natDegree = n := by
      rw [natDegree_add_eq_left_of_natDegree_lt (by omega), hQf_deg]
    unfold resMixedWeight
    rw [zero_mul, AddChar.map_zero_eq_one, mul_one]
    have hres : Polynomial.resultant (Q * f + R) f =
        (-1 : ZMod p) ^ (n * d) * resRight f R := by
      change Polynomial.resultant (Q * f + R) f (Q * f + R).natDegree d = _
      rw [hg_deg, Polynomial.resultant_comm, add_comm, mul_comm Q f,
        Polynomial.resultant_add_mul_right f R Q d n (by omega) le_rfl,
        resRight_eq_resultant_of_le hf (by omega)]
    rw [hres, map_mul, Int.cast_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hsum_R_zero, mul_zero]

/-- **Frobenius-Orbit Trace-Sum Identity (`extCharSum = monicTraceSum`):**
For every odd prime `p ≥ 3`, monic `f : (ZMod p)[X]`, any `b : ZMod p`, and every `m ≥ 1`,
in `E = GaloisField p m`:
`extCharSum (E := GaloisField p m) m f b = monicTraceSum (resMixedWeight f b) m`! -/
private lemma extCharSum_eq_monicTraceSum (hp3 : 3 ≤ p)
    {f : (ZMod p)[X]} (_hf : f.Monic) (b : ZMod p) {m : ℕ} (hm : 1 ≤ m)
    [Fintype (GaloisField p m)] [DecidableEq (GaloisField p m)] :
    extCharSum (E := GaloisField p m) m f b = monicTraceSum (resMixedWeight f b) m := by
  let E := GaloisField p m
  have hm_ne : m ≠ 0 := by omega
  have hE_card : Fintype.card E = p ^ m := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p m hm_ne
  have hE_fin : Module.finrank (ZMod p) E = m := GaloisField.finrank p hm_ne
  have hcharE : CharP E p := charP_of_injective_algebraMap (algebraMap (ZMod p) E).injective p
  have hrcE : ringChar E ≠ 2 := by rw [ringChar.eq E p]; omega
  have hrcp : ringChar (ZMod p) ≠ 2 := by rw [ringChar.eq (ZMod p) p]; omega
  set fE : E[X] := f.map (algebraMap (ZMod p) E)
  -- Step 1: For EVERY `x : E`, `q = minpoly (ZMod p) x` satisfies:
  --   `q ∈ monicIrredsLe m`, `q.natDegree ∣ m`, AND the summand at `x` equals `(resMixedWeight f b q) ^ (m / q.natDegree)`!
  have hmin_mem : ∀ x : E, minpoly (ZMod p) x ∈ (monicIrredsLe m : Finset (ZMod p)[X]) ∧
      (minpoly (ZMod p) x).natDegree ∣ m := fun x ↦ by
    have hint : IsIntegral (ZMod p) x := Algebra.IsIntegral.isIntegral x
    have hq_mon : (minpoly (ZMod p) x).Monic := minpoly.monic hint
    have hq_irr : Irreducible (minpoly (ZMod p) x) := minpoly.irreducible hint
    have hfin_ad : Module.finrank (ZMod p) (IntermediateField.adjoin (ZMod p) ({x} : Set E)) =
        (minpoly (ZMod p) x).natDegree := IntermediateField.adjoin.finrank hint
    have hdvd : (minpoly (ZMod p) x).natDegree ∣ m :=
      ⟨Module.finrank (IntermediateField.adjoin (ZMod p) ({x} : Set E)) E, by
        calc m = Module.finrank (ZMod p) E := hE_fin.symm
          _ = Module.finrank (ZMod p) (IntermediateField.adjoin (ZMod p) ({x} : Set E)) *
              Module.finrank (IntermediateField.adjoin (ZMod p) ({x} : Set E)) E :=
              (Module.finrank_mul_finrank (ZMod p) _ E).symm
          _ = (minpoly (ZMod p) x).natDegree *
              Module.finrank (IntermediateField.adjoin (ZMod p) ({x} : Set E)) E := by rw [hfin_ad]⟩
    exact ⟨mem_monicIrredsLe.mpr ⟨hq_mon, hq_irr, Nat.le_of_dvd hm hdvd⟩, hdvd⟩
  -- Helper: nextCoeff of `∏ j ∈ range e, (X - C (α j))` equals `- ∑ j ∈ range e, α j`!
  have hnext_prod_X_sub : ∀ (s : Finset ℕ) (α : ℕ → E),
      (∏ j ∈ s, (X - C (α j))).nextCoeff = -∑ j ∈ s, α j := by
    intro s α
    induction s using Finset.induction with
    | empty => simp [nextCoeff]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, nextCoeff_mul_monic (monic_X_sub_C _)
        (monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C _), ih, Finset.sum_insert ha]
      have hlin : (X - C (α a) : E[X]).nextCoeff = -α a := by
        rw [show (X - C (α a) : E[X]) = C 1 * X + C (-α a) by simp [sub_eq_add_neg]]
        exact nextCoeff_C_mul_X_add_C one_ne_zero (-α a)
      rw [hlin]; ring
  -- Step 2: Pointwise evaluation of summand at `x : E` in terms of `q = minpoly (ZMod p) x`!
  have hpt : ∀ x : E,
      let q := minpoly (ZMod p) x
      (quadraticChar E (fE.eval x) : ℂ) * (ZMod.stdAddChar (b * frobTraceZMod m x) : ℂ) =
        (resMixedWeight f b q) ^ (m / q.natDegree) := by
    intro x q
    set e := q.natDegree
    have hdvd : e ∣ m := (hmin_mem x).2
    obtain ⟨he_pos, hx_pow_e, _, hq_split⟩ := map_minpoly_eq_prod_X_sub_frob (p := p) (E := E) x
    set r := m / e
    have hre : r * e = m := Nat.div_mul_cancel hdvd
    have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hre; omega
    -- Part A: `frobTraceZMod m x = (r : ZMod p) * (-q.nextCoeff)`!
    have htr : frobTraceZMod m x = (r : ZMod p) * (-q.nextCoeff) := by
      apply (algebraMap (ZMod p) E).injective
      rw [algebraMap_frobTraceZMod hm hE_card x, map_mul, map_natCast, map_neg]
      have hnext_q : algebraMap (ZMod p) E q.nextCoeff = -∑ j ∈ range e, x ^ (p ^ j) := by
        rw [← Polynomial.nextCoeff_map (algebraMap (ZMod p) E).injective, hq_split,
          hnext_prod_X_sub]
      rw [hnext_q, neg_neg]
      -- Periodic sum: `∑ i ∈ range (r * e), x ^ (p ^ i) = r * ∑ j ∈ range e, x ^ (p ^ j)`!
      have hx_per : ∀ k j : ℕ, x ^ (p ^ (k * e + j)) = x ^ (p ^ j) := by
        intro k
        induction k with
        | zero => intro j; simp
        | succ k ih =>
          intro j
          rw [Nat.succ_mul, add_assoc, add_comm e j, ← add_assoc, pow_add, pow_mul, ih,
            ← pow_mul, ← pow_add, add_comm j e, pow_add, pow_mul, hx_pow_e]
      have hsum_per : ∀ t : ℕ, ∑ i ∈ range (t * e), x ^ (p ^ i) =
          (t : E) * ∑ j ∈ range e, x ^ (p ^ j) := by
        intro t
        induction t with
        | zero => simp
        | succ t ih =>
          rw [Nat.succ_mul, Finset.sum_range_add, ih]
          have hshift : ∑ j ∈ range e, x ^ (p ^ (t * e + j)) = ∑ j ∈ range e, x ^ (p ^ j) :=
            Finset.sum_congr rfl fun j _ ↦ hx_per t j
          rw [hshift]; push_cast; ring
      rw [show range m = range (r * e) by rw [hre], hsum_per r]
    -- Part B: `quadraticChar E (fE.eval x) = (quadraticChar (ZMod p) (Polynomial.resultant q f)) ^ r`!
    have hmul_part : quadraticChar E (fE.eval x) =
        (quadraticChar (ZMod p) (Polynomial.resultant q f)) ^ r := by
      -- Compute `algebraMap (ZMod p) E (Polynomial.resultant q f) = (fE.eval x) ^ (∑ j ∈ range e, p ^ j)`!
      have hres_eq : algebraMap (ZMod p) E (Polynomial.resultant q f) =
          (fE.eval x) ^ (∑ j ∈ range e, p ^ j) := by
        change algebraMap (ZMod p) E (Polynomial.resultant q f e f.natDegree) = _
        rw [← Polynomial.resultant_map_map (φ := algebraMap (ZMod p) E), hq_split]
        have hprod_deg : (∏ j ∈ range e, (X - C (x ^ (p ^ j)))).natDegree = e := by
          rw [natDegree_prod_of_monic _ _ (fun j _ ↦ monic_X_sub_C _)]
          simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
        have hfE_le : fE.natDegree ≤ f.natDegree := natDegree_map_le
        have hprod_lc : ∏ j ∈ range e, (X - C (x ^ (p ^ j))).leadingCoeff ≠ 0 := by
          rw [Finset.prod_eq_one (fun j _ ↦ (monic_X_sub_C _).leadingCoeff)]; exact one_ne_zero
        have hres_prod := Polynomial.resultant_prod_left (range e)
          (fun j ↦ X - C (x ^ (p ^ j))) fE f.natDegree hprod_lc hfE_le
        rw [hprod_deg] at hres_prod
        rw [hres_prod]
        have hterm : ∀ j ∈ range e,
            Polynomial.resultant (X - C (x ^ (p ^ j))) fE
              (X - C (x ^ (p ^ j))).natDegree f.natDegree = (fE.eval x) ^ (p ^ j) := fun j _ ↦ by
          rw [natDegree_X_sub_C]
          have h := Polynomial.resultant_X_sub_C_pow_left (x ^ (p ^ j)) fE 1 f.natDegree hfE_le
          rw [pow_one, pow_one] at h
          rw [h]
          have heval_pow : ∀ (P : (ZMod p)[X]),
              (P.map (algebraMap (ZMod p) E)).eval (x ^ (p ^ j)) =
                ((P.map (algebraMap (ZMod p) E)).eval x) ^ (p ^ j) := fun P ↦ by
            induction P using Polynomial.induction_on' with
            | add P₁ P₂ ih₁ ih₂ =>
              rw [Polynomial.map_add, eval_add, eval_add, add_pow_char_pow, ih₁, ih₂]
            | monomial n a =>
              rw [Polynomial.map_monomial, eval_monomial, eval_monomial, mul_pow,
                ← map_pow, ZMod.pow_card_pow, ← pow_mul, mul_comm (p ^ j) n, pow_mul]
          exact heval_pow f
        rw [Finset.prod_congr rfl hterm, Finset.prod_pow_eq_pow_sum]
      -- Check equality in `E` via Euler's criterion!
      have hcast_eq : (quadraticChar E (fE.eval x) : E) =
          (((quadraticChar (ZMod p) (Polynomial.resultant q f)) ^ r : ℤ) : E) := by
        rw [quadraticChar_eq_pow_of_char_ne_two' hrcE, Int.cast_pow,
          show ((quadraticChar (ZMod p) (Polynomial.resultant q f) : ℤ) : E) =
            algebraMap (ZMod p) E ((quadraticChar (ZMod p) (Polynomial.resultant q f) : ℤ) : ZMod p) by simp,
          quadraticChar_eq_pow_of_char_ne_two' hrcp, map_pow, hres_eq, ← pow_mul]
        -- Let `y := (fE.eval x) ^ ((∑ j ∈ range e, p ^ j) * (p / 2))` (`= (fE.eval x) ^ ((p^e - 1)/2)`).
        -- Since `y ∈ {0, 1, -1}` and `p^e` is odd, `y ^ (∑ t ∈ range r, (p ^ e) ^ t) = y ^ r`!
        set A_exp := (∑ j ∈ range e, p ^ j) * (Fintype.card (ZMod p) / 2)
        set y : E := (fE.eval x) ^ A_exp
        have hy_cube : y ^ (p ^ e) = y := by
          have hy_img : y = algebraMap (ZMod p) E ((Polynomial.resultant q f) ^ (Fintype.card (ZMod p) / 2)) := by
            dsimp only [y, A_exp]; rw [map_pow, hres_eq, ← pow_mul]
          rw [hy_img, ← map_pow, ZMod.pow_card_pow]
        have hy_iter : ∀ t : ℕ, y ^ ((p ^ e) ^ t) = y := fun t ↦ by
          induction t with
          | zero => simp
          | succ t ih => rw [pow_succ, pow_mul, ih, hy_cube]
        have hgeom_e : (∑ j ∈ range e, p ^ j) * (p - 1) = p ^ e - 1 := by
          have hz := geom_sum_mul (p : ℤ) e
          have h1 : 1 ≤ p := hp.out.one_le
          have h2 : 1 ≤ p ^ e := Nat.one_le_pow _ _ hp.out.pos
          zify [h1, h2]; simpa using hz
        have hgeom_r : (∑ t ∈ range r, (p ^ e) ^ t) * (p ^ e - 1) = p ^ m - 1 := by
          have hz := geom_sum_mul ((p ^ e : ℕ) : ℤ) r
          have h1 : 1 ≤ p ^ e := Nat.one_le_pow _ _ hp.out.pos
          have h2 : 1 ≤ (p ^ e) ^ r := Nat.one_le_pow _ _ (pow_pos hp.out.pos e)
          have hpow_mr : (p ^ e) ^ r = p ^ m := by rw [← pow_mul, mul_comm, hre]
          rw [← hpow_mr]
          zify [h1, h2]; simpa using hz
        have hp_odd : p % 2 = 1 := by rcases hp.out.eq_two_or_odd with rfl | h <;> omega
        have hpe_odd : p ^ e % 2 = 1 := by
          rw [Nat.pow_mod, hp_odd, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 2)]
        have hpm_odd : p ^ m % 2 = 1 := by
          rw [Nat.pow_mod, hp_odd, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 2)]
        have hA_eq : 2 * A_exp = p ^ e - 1 := by
          dsimp only [A_exp]; rw [ZMod.card]
          have hp2 : 2 * (p / 2) = p - 1 := by omega
          calc 2 * ((∑ j ∈ range e, p ^ j) * (p / 2))
              = (∑ j ∈ range e, p ^ j) * (2 * (p / 2)) := by ring
            _ = (∑ j ∈ range e, p ^ j) * (p - 1) := by rw [hp2]
            _ = p ^ e - 1 := hgeom_e
        have hexp_eq : Fintype.card E / 2 = A_exp * (∑ t ∈ range r, (p ^ e) ^ t) := by
          rw [hE_card]
          have h2m : 2 * (p ^ m / 2) = p ^ m - 1 := by omega
          have h2rhs : 2 * (A_exp * ∑ t ∈ range r, (p ^ e) ^ t) = p ^ m - 1 := by
            calc 2 * (A_exp * ∑ t ∈ range r, (p ^ e) ^ t)
                = (∑ t ∈ range r, (p ^ e) ^ t) * (2 * A_exp) := by ring
              _ = (∑ t ∈ range r, (p ^ e) ^ t) * (p ^ e - 1) := by rw [hA_eq]
              _ = p ^ m - 1 := hgeom_r
          omega
        conv_lhs => rw [hexp_eq, pow_mul]
        conv_rhs => rw [← pow_mul, ← mul_assoc, pow_mul]
        change y ^ (∑ t ∈ range r, (p ^ e) ^ t) = y ^ r
        rw [← Finset.prod_pow_eq_pow_sum,
          Finset.prod_congr rfl fun t _ ↦ hy_iter t, Finset.prod_const, Finset.card_range]
      -- Both sides lie in `{-1, 0, 1} ⊂ ℤ`, and `char E = p ≥ 3`, so equal in `E` ⇒ equal in `ℤ`!
      have hval_inj : ∀ a c : ℤ, (a = 0 ∨ a = 1 ∨ a = -1) → (c = 0 ∨ c = 1 ∨ c = -1) →
          (a : E) = (c : E) → a = c := by
        intro a c ha hc hac
        have h2ne : (2 : E) ≠ 0 := by
          intro h0
          have h2p : p ∣ 2 := (CharP.cast_eq_zero_iff E p 2).mp (by simpa using h0)
          have := Nat.le_of_dvd (by decide) h2p; omega
        have h1ne : (1 : E) ≠ 0 := one_ne_zero
        rcases ha with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl <;>
          simp only [Int.cast_zero, Int.cast_one, Int.cast_neg] at hac ⊢
        · exact absurd hac.symm h1ne
        · exact absurd (neg_eq_zero.mp hac.symm) h1ne
        · exact absurd hac h1ne
        · exact absurd (show (2 : E) = 0 by linear_combination hac) h2ne
        · exact absurd (neg_eq_zero.mp hac) h1ne
        · exact absurd (show (2 : E) = 0 by linear_combination -hac) h2ne
      have hleft : quadraticChar E (fE.eval x) = 0 ∨ quadraticChar E (fE.eval x) = 1 ∨
          quadraticChar E (fE.eval x) = -1 := by
        rcases eq_or_ne (fE.eval x) 0 with h0 | hne
        · exact Or.inl (h0 ▸ quadraticChar_zero)
        · exact Or.inr (quadraticChar_dichotomy hne)
      have hright : (quadraticChar (ZMod p) (Polynomial.resultant q f)) ^ r = 0 ∨
          (quadraticChar (ZMod p) (Polynomial.resultant q f)) ^ r = 1 ∨
          (quadraticChar (ZMod p) (Polynomial.resultant q f)) ^ r = -1 := by
        rcases eq_or_ne (Polynomial.resultant q f) 0 with h0 | hne
        · exact Or.inl (by rw [h0, quadraticChar_zero, zero_pow (by omega)])
        · rcases quadraticChar_dichotomy hne with h1 | hm1
          · exact Or.inr (Or.inl (by rw [h1, one_pow]))
          · rw [hm1]
            rcases Nat.even_or_odd r with hev | hodd
            · exact Or.inr (Or.inl hev.neg_one_pow)
            · exact Or.inr (Or.inr hodd.neg_one_pow)
      exact hval_inj _ _ hleft hright hcast_eq
    -- Combine Part A and Part B!
    unfold resMixedWeight
    rw [mul_pow, ← Int.cast_pow, ← hmul_part, htr,
      show b * ((r : ZMod p) * (-q.nextCoeff)) = (r : ZMod p) * (b * (-q.nextCoeff)) by ring,
      ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
  -- Step 3: For every `q ∈ monicIrredsLe m`, count `{x : E | minpoly (ZMod p) x = q}`!
  have hfiber_card : ∀ q ∈ (monicIrredsLe m : Finset (ZMod p)[X]),
      (Finset.univ.filter fun x : E ↦ minpoly (ZMod p) x = q).card =
        if q.natDegree ∣ m then q.natDegree else 0 := by
    intro q hq
    obtain ⟨hqm, hqi, _⟩ := mem_monicIrredsLe.mp hq
    have hfilt_eq : (Finset.univ.filter fun x : E ↦ minpoly (ZMod p) x = q) =
        (q.map (algebraMap (ZMod p) E)).roots.toFinset := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Multiset.mem_toFinset,
        mem_roots (hqm.map _).ne_zero, IsRoot.def, eval_map, ← aeval_def]
      constructor
      · intro h; rw [← h]; exact minpoly.aeval (ZMod p) x
      · intro h; exact (minpoly.eq_of_irreducible_of_monic hqi h hqm).symm
    have hsepE : (q.map (algebraMap (ZMod p) E)).Separable :=
      (PerfectField.separable_of_irreducible hqi).map
    rw [hfilt_eq, Multiset.toFinset_card_of_nodup (nodup_roots hsepE)]
    split_ifs with hdvd
    · -- `q.natDegree ∣ m` ⇒ `q` divides `X ^ (p ^ m) - X` ⇒ splits over `E = GaloisField p m`!
      have : Fact (Irreducible q) := ⟨hqi⟩
      have : FiniteDimensional (ZMod p) (AdjoinRoot q) := (AdjoinRoot.powerBasis hqm.ne_zero).finite
      have : Finite (AdjoinRoot q) := Module.finite_of_finite (ZMod p)
      let _ : Fintype (AdjoinRoot q) := Fintype.ofFinite (AdjoinRoot q)
      have hcard_AR : Fintype.card (AdjoinRoot q) = p ^ q.natDegree := by
        rw [Module.card_eq_pow_finrank (K := ZMod p) (V := AdjoinRoot q), ZMod.card,
          (AdjoinRoot.powerBasis hqm.ne_zero).finrank, AdjoinRoot.powerBasis_dim hqm.ne_zero]
      have hpow_it : ∀ t : ℕ, (AdjoinRoot.root q) ^ (p ^ (q.natDegree * t)) = AdjoinRoot.root q := by
        intro t
        induction t with
        | zero => simp
        | succ t ih =>
          rw [Nat.mul_succ, pow_add, pow_mul, ih, ← hcard_AR]; exact FiniteField.pow_card _
      obtain ⟨t, ht⟩ := hdvd
      have hroot_q : aeval (AdjoinRoot.root q) q = 0 := by rw [aeval_def]; exact AdjoinRoot.eval₂_root q
      have hdvd_sp : q ∣ X ^ (p ^ m) - X := by
        rw [minpoly.eq_of_irreducible_of_monic hqi hroot_q hqm]
        exact minpoly.dvd (ZMod p) _ (by rw [map_sub, aeval_X_pow, aeval_X, ht, hpow_it t, sub_self])
      have hpm_gt : 1 < p ^ m := one_lt_pow₀ hp.out.one_lt hm_ne
      have hsp_ne : ((X ^ (p ^ m) - X : (ZMod p)[X]).map (algebraMap (ZMod p) E)) ≠ 0 := by
        intro h0
        have h := congrArg natDegree ((Polynomial.map_eq_zero_iff (algebraMap (ZMod p) E).injective).mp h0)
        rw [natDegree_X_pow_sub_X hpm_gt, natDegree_zero] at h; omega
      have hsp_full : Splits ((X ^ (p ^ m) - X : (ZMod p)[X]).map (algebraMap (ZMod p) E)) :=
        Polynomial.SplittingField.splits (X ^ (p ^ m) - X : (ZMod p)[X])
      have hsp := hsp_full.of_dvd hsp_ne (Polynomial.map_dvd _ hdvd_sp)
      rw [← hsp.natDegree_eq_card_roots, hqm.natDegree_map]
    · by_contra hne0
      obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp (Nat.pos_of_ne_zero hne0)
      rw [mem_roots (hqm.map _).ne_zero, IsRoot.def, eval_map, ← aeval_def] at hx
      have hmin_eq : minpoly (ZMod p) x = q := (minpoly.eq_of_irreducible_of_monic hqi hx hqm).symm
      exact hdvd (hmin_eq ▸ (hmin_mem x).2)
  -- Step 4: Group `extCharSum` by `minpoly (ZMod p) x ∈ monicIrredsLe m`!
  unfold extCharSum monicTraceSum
  change (∑ x : E, (quadraticChar E (fE.eval x) : ℂ) * (ZMod.stdAddChar (b * frobTraceZMod m x) : ℂ)) = _
  rw [Finset.sum_congr rfl fun x _ ↦ hpt x]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : E ↦ minpoly (ZMod p) x)
    (fun x _ ↦ (hmin_mem x).1)]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hconst : ∑ x ∈ Finset.univ.filter (fun x : E ↦ minpoly (ZMod p) x = q),
      (resMixedWeight f b (minpoly (ZMod p) x)) ^ (m / (minpoly (ZMod p) x).natDegree) =
      ∑ _x ∈ Finset.univ.filter (fun x : E ↦ minpoly (ZMod p) x = q),
        (resMixedWeight f b q) ^ (m / q.natDegree) :=
    Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
  rw [hconst, Finset.sum_const, hfiber_card q hq, nsmul_eq_mul]
  split_ifs <;> simp

end MonicResultantLSeries

/-!
## Section 5: Elementary Finite-Cesàro Power-Sum Root Bound
-/

section PowerSumRootBound

/-- **Elementary Finite-Partial-Sum Power-Sum Bound (ZERO Infinite Series!):**
If a finite multiset `R : Multiset ℂ` satisfies
`‖(R.map fun ω ↦ ω ^ (2 * k)).sum‖ ≤ A * (p : ℝ) ^ k` for all `k ≥ k₀`,
then EVERY element `ω ∈ R` satisfies `‖ω‖ ≤ Real.sqrt p`! -/
private lemma norm_le_sqrt_of_power_sum_even_bound (R : Multiset ℂ) {p : ℕ} (hp_pos : 0 < p)
    (A : ℝ) (k₀ : ℕ)
    (hbound : ∀ k ≥ k₀, ‖(R.map fun ω ↦ ω ^ (2 * k)).sum‖ ≤ A * (p : ℝ) ^ k) :
    ∀ ω ∈ R, ‖ω‖ ≤ Real.sqrt p := by
  classical
  by_contra hnot
  push Not at hnot
  obtain ⟨ω_bad, hω_bad, hgt_sqrt⟩ := hnot
  have hR_ne : R.toFinset.Nonempty := ⟨ω_bad, Multiset.mem_toFinset.mpr hω_bad⟩
  obtain ⟨ω₀, hω₀_fs, hω₀_max⟩ := Finset.exists_max_image R.toFinset (fun ω ↦ ‖ω‖) hR_ne
  have hω₀_mem : ω₀ ∈ R := Multiset.mem_toFinset.mp hω₀_fs
  set M : ℝ := ‖ω₀‖
  have hM_gt_sqrt : Real.sqrt p < M :=
    hgt_sqrt.trans_le (hω₀_max ω_bad (Multiset.mem_toFinset.mpr hω_bad))
  have hM_pos : 0 < M := lt_of_le_of_lt (Real.sqrt_nonneg _) hM_gt_sqrt
  have hp_lt_Msq : (p : ℝ) < M ^ 2 := by
    have hsq := pow_lt_pow_left₀ hM_gt_sqrt (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
    rwa [Real.sq_sqrt (Nat.cast_nonneg p)] at hsq
  set r : ℝ := (p : ℝ) / M ^ 2
  have hr_nn : 0 ≤ r := by positivity
  have hr_lt_one : r < 1 := (div_lt_one (by positivity)).mpr hp_lt_Msq
  have hA_nn : 0 ≤ A := by
    have h0 := hbound k₀ le_rfl
    have hnn : 0 ≤ ‖(R.map fun ω ↦ ω ^ (2 * k₀)).sum‖ := norm_nonneg _
    have hp_pow : (0 : ℝ) < (p : ℝ) ^ k₀ := pow_pos (Nat.cast_pos.mpr hp_pos) k₀
    nlinarith
  set θ : ℂ := ω₀ ^ 2
  have hθ_norm : ‖θ‖ = M ^ 2 := by dsimp only [θ]; rw [norm_pow]
  have hθ_ne : θ ≠ 0 := by
    intro h0; have := congrArg norm h0; rw [hθ_norm, norm_zero] at this; nlinarith
  let z : ℂ → ℂ := fun ω ↦ ω ^ 2 / θ
  have hz_norm : ∀ ω ∈ R, ‖z ω‖ ≤ 1 := fun ω hω ↦ by
    dsimp only [z]
    rw [norm_div, norm_pow, hθ_norm]
    exact (div_le_one (by positivity)).mpr
      (pow_le_pow_left₀ (norm_nonneg _) (hω₀_max ω (Multiset.mem_toFinset.mpr hω)) 2)
  have hz_ω₀ : z ω₀ = 1 := div_self hθ_ne
  set R₁ := R.filter (fun ω ↦ z ω = 1)
  set R₂ := R.filter (fun ω ↦ z ω ≠ 1)
  have hR_split : R = R₁ + R₂ := (Multiset.filter_add_not (fun ω ↦ z ω = 1) R).symm
  have hR₁_pos : 1 ≤ R₁.card := by
    have hmem : ω₀ ∈ R₁ := Multiset.mem_filter.mpr ⟨hω₀_mem, hz_ω₀⟩
    exact Multiset.card_pos_iff_exists_mem.mpr ⟨ω₀, hmem⟩
  -- Define finite Cesàro error constant `B := ∑_{ω ∈ R₂} 2 / ‖z ω - 1‖`!
  set B : ℝ := (R₂.map fun ω ↦ 2 / ‖z ω - 1‖).sum
  have hB_nn : 0 ≤ B := Multiset.sum_nonneg fun x hx ↦ by
    obtain ⟨ω, _, rfl⟩ := Multiset.mem_map.mp hx; positivity
  -- For EVERY `N : ℕ`, prove `(R₁.card : ℝ) * (N : ℝ) ≤ B + A * r ^ k₀ / (1 - r)`!
  have hN_bound : ∀ N : ℕ, (R₁.card : ℝ) * (N : ℝ) ≤ B + A * r ^ k₀ / (1 - r) := by
    intro N
    -- Upper bound on `‖∑ j ∈ range N, (R.map (fun ω ↦ (z ω) ^ (k₀ + j))).sum‖`:
    have hupper : ‖∑ j ∈ range N, (R.map fun ω ↦ (z ω) ^ (k₀ + j)).sum‖ ≤ A * r ^ k₀ / (1 - r) := by
      have hterm : ∀ j ∈ range N, ‖(R.map fun ω ↦ (z ω) ^ (k₀ + j)).sum‖ ≤ A * r ^ (k₀ + j) := fun j _ ↦ by
        have hrew : (R.map fun ω ↦ (z ω) ^ (k₀ + j)).sum =
            (R.map fun ω ↦ ω ^ (2 * (k₀ + j))).sum / θ ^ (k₀ + j) := by
          have h1 : ∀ S : Multiset ℂ, (S.map fun ω ↦ (z ω) ^ (k₀ + j)).sum =
              (S.map fun ω ↦ ω ^ (2 * (k₀ + j))).sum / θ ^ (k₀ + j) := fun S ↦ by
            induction S using Multiset.induction with
            | empty => simp
            | cons a s ih =>
              simp only [Multiset.map_cons, Multiset.sum_cons, ih, add_div]
              congr 1; dsimp only [z]; rw [div_pow, ← pow_mul]
          exact h1 R
        rw [hrew, norm_div, norm_pow, hθ_norm]
        have hbk := hbound (k₀ + j) (Nat.le_add_right k₀ j)
        calc ‖(R.map fun ω ↦ ω ^ (2 * (k₀ + j))).sum‖ / (M ^ 2) ^ (k₀ + j)
            ≤ (A * (p : ℝ) ^ (k₀ + j)) / (M ^ 2) ^ (k₀ + j) :=
              div_le_div_of_nonneg_right hbk (by positivity)
          _ = A * ((p : ℝ) / M ^ 2) ^ (k₀ + j) := by rw [div_pow, mul_div_assoc]
      calc ‖∑ j ∈ range N, (R.map fun ω ↦ (z ω) ^ (k₀ + j)).sum‖
          ≤ ∑ j ∈ range N, ‖(R.map fun ω ↦ (z ω) ^ (k₀ + j)).sum‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ range N, A * r ^ (k₀ + j) := Finset.sum_le_sum hterm
        _ = A * r ^ k₀ * ∑ j ∈ range N, r ^ j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by rw [pow_add]; ring
        _ = A * r ^ k₀ * ((r ^ N - 1) / (r - 1)) := by rw [geom_sum_eq hr_lt_one.ne]
        _ ≤ A * r ^ k₀ * (1 / (1 - r)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [show (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) by
              field_simp [sub_ne_zero.mpr hr_lt_one.ne, sub_ne_zero.mpr hr_lt_one.ne']; ring]
            exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_nn N]) (by linarith)
        _ = A * r ^ k₀ / (1 - r) := by ring
    -- Lower bound via splitting `R = R₁ + R₂`:
    have hswap : ∀ S : Multiset ℂ,
        ∑ j ∈ range N, (S.map fun ω ↦ (z ω) ^ (k₀ + j)).sum =
        (S.map fun ω ↦ ∑ j ∈ range N, (z ω) ^ (k₀ + j)).sum := fun S ↦ by
      induction S using Multiset.induction with
      | empty => simp
      | cons a s ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons, Finset.sum_add_distrib, ih]
    have hsplit_eq : ∑ j ∈ range N, (R.map fun ω ↦ (z ω) ^ (k₀ + j)).sum =
        (R₁.card : ℂ) * (N : ℂ) + (R₂.map fun ω ↦ ∑ j ∈ range N, (z ω) ^ (k₀ + j)).sum := by
      rw [hswap, hR_split, Multiset.map_add, Multiset.sum_add]
      congr 1
      have h1 : R₁.map (fun ω ↦ ∑ j ∈ range N, (z ω) ^ (k₀ + j)) =
          Multiset.replicate R₁.card (N : ℂ) := by
        refine Multiset.eq_replicate.mpr ⟨by simp, fun y hy ↦ ?_⟩
        obtain ⟨ω, hω, rfl⟩ := Multiset.mem_map.mp hy
        rw [(Multiset.mem_filter.mp hω).2]
        simp
      rw [h1, Multiset.sum_replicate, nsmul_eq_mul]
    have hR₂_le : ‖(R₂.map fun ω ↦ ∑ j ∈ range N, (z ω) ^ (k₀ + j)).sum‖ ≤ B := by
      have hnorm_ms : ∀ S : Multiset ℂ, (∀ ω ∈ S, ω ∈ R ∧ z ω ≠ 1) →
          ‖(S.map fun ω ↦ ∑ j ∈ range N, (z ω) ^ (k₀ + j)).sum‖ ≤
            (S.map fun ω ↦ 2 / ‖z ω - 1‖).sum := by
        intro S hS
        induction S using Multiset.induction with
        | empty => simp
        | cons ω s ih =>
          simp only [Multiset.map_cons, Multiset.sum_cons]
          have ⟨hωR, hωne⟩ := hS ω (Multiset.mem_cons_self _ _)
          have h1 : ‖∑ j ∈ range N, (z ω) ^ (k₀ + j)‖ ≤ 2 / ‖z ω - 1‖ := by
            have hpow_fac : ∑ j ∈ range N, (z ω) ^ (k₀ + j) =
                (z ω) ^ k₀ * ∑ j ∈ range N, (z ω) ^ j := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by rw [pow_add]
            rw [hpow_fac, geom_sum_eq hωne, norm_mul, norm_pow,
              norm_div ((z ω) ^ N - 1) (z ω - 1)]
            have hz1 : ‖z ω‖ ≤ 1 := hz_norm ω hωR
            have hzk : ‖z ω‖ ^ k₀ ≤ 1 := pow_le_one₀ (norm_nonneg _) hz1
            have hzN : ‖(z ω) ^ N - 1‖ ≤ 2 :=
              (norm_sub_le _ _).trans (by
                rw [norm_pow, norm_one]
                linarith [pow_le_one₀ (norm_nonneg _) hz1 (n := N)])
            calc ‖z ω‖ ^ k₀ * (‖(z ω) ^ N - 1‖ / ‖z ω - 1‖)
                ≤ 1 * (2 / ‖z ω - 1‖) :=
                  mul_le_mul hzk (div_le_div_of_nonneg_right hzN (norm_nonneg _)) (by positivity) zero_le_one
              _ = 2 / ‖z ω - 1‖ := one_mul _
          exact (norm_add_le _ _).trans
            (add_le_add h1 (ih fun u hu ↦ hS u (Multiset.mem_cons_of_mem hu)))
      exact hnorm_ms R₂ fun ω hω ↦ Multiset.mem_filter.mp hω
    have htri : (R₁.card : ℝ) * (N : ℝ) ≤
        ‖∑ j ∈ range N, (R.map fun ω ↦ (z ω) ^ (k₀ + j)).sum‖ +
          ‖(R₂.map fun ω ↦ ∑ j ∈ range N, (z ω) ^ (k₀ + j)).sum‖ := by
      have hrearr : (R₁.card : ℂ) * (N : ℂ) =
          (∑ j ∈ range N, (R.map fun ω ↦ (z ω) ^ (k₀ + j)).sum) -
            (R₂.map fun ω ↦ ∑ j ∈ range N, (z ω) ^ (k₀ + j)).sum := by
        linear_combination -hsplit_eq
      have hnorm : ‖(R₁.card : ℂ) * (N : ℂ)‖ = (R₁.card : ℝ) * (N : ℝ) := by
        rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast]
      rw [← hnorm, hrearr]
      exact norm_sub_le _ _
    linarith
  -- Pick `N = ⌊B + A * r ^ k₀ / (1 - r)⌋₊ + 1` for an instant contradiction!
  set N := Nat.floor (B + A * r ^ k₀ / (1 - r)) + 1
  have h1 := hN_bound N
  have h2 : B + A * r ^ k₀ / (1 - r) < (N : ℝ) := by
    dsimp only [N]; push_cast; exact Nat.lt_floor_add_one _
  have hR1_r : (1 : ℝ) ≤ (R₁.card : ℝ) := by exact_mod_cast hR₁_pos
  have h3 : (N : ℝ) ≤ (R₁.card : ℝ) * (N : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg N) hR1_r
  linarith

end PowerSumRootBound

/-!
## Section 6: Flagship Weil–Perel'muter & Pólya–Vinogradov Theorems + `j = 0` Curves
-/

section WeilPerelmuterMain

variable {p : ℕ} [hp : Fact p.Prime]

/-- **Unconditional Weil–Perel'muter Complete Mixed Character-Sum Bound:**
For every odd prime `p ≥ 3`, monic non-square `f : (ZMod p)[X]`, and ANY `b : ZMod p`:
`‖∑ x : ZMod p, (quadraticChar (ZMod p) (f.eval x) : ℂ) * (ZMod.stdAddChar (b * x) : ℂ)‖ ≤`
`  (if b = 0 then (f.natDegree - 1 : ℕ) else f.natDegree) * Real.sqrt p`! -/
theorem norm_sum_quadraticChar_eval_mul_stdAddChar_le (hp3 : 3 ≤ p)
    {f : (ZMod p)[X]} (hf : f.Monic) (hnsq : ¬ IsSquare f) (b : ZMod p) :
    ‖∑ x : ZMod p, (quadraticChar (ZMod p) (f.eval x) : ℂ) * (ZMod.stdAddChar (b * x) : ℂ)‖ ≤
      ((if b = 0 then f.natDegree - 1 else f.natDegree : ℕ) : ℝ) * Real.sqrt p := by
  classical
  have hd_pos : 0 < f.natDegree := by
    by_contra h0
    exact hnsq ⟨1, by rw [eq_one_of_monic_natDegree_zero hf (by omega), one_mul]⟩
  set D : ℕ := if b = 0 then f.natDegree - 1 else f.natDegree
  -- Construct the exact `L`-polynomial of degree `≤ D` matching `monicLSeries (resMixedWeight f b)`!
  set L : Polynomial ℂ :=
    ∑ n ∈ range (D + 1), C (PowerSeries.coeff n (monicLSeries (resMixedWeight f b))) * X ^ n
  have hL_coeff : ∀ n : ℕ, L.coeff n =
      if n ≤ D then PowerSeries.coeff n (monicLSeries (resMixedWeight f b)) else 0 := fun n ↦ by
    dsimp only [L]
    rw [finsetSum_coeff]
    simp_rw [coeff_C_mul_X_pow]
    by_cases hn : n ≤ D
    · rw [Finset.sum_eq_single n (fun i _ hi ↦ by simp [hi.symm])
        (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot)]
      simp [hn]
    · rw [Finset.sum_eq_zero fun i hi ↦ by simp [show n ≠ i by have := Finset.mem_range.mp hi; omega]]
      simp [hn]
  have hL_deg : L.natDegree ≤ D := natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by
    rw [hL_coeff, ite_eq_right (by omega)]
  have hL0 : L.coeff 0 = 1 := by
    rw [hL_coeff, ite_eq_left (Nat.zero_le D), coeff_monicLSeries, monicPolys_zero,
      Finset.sum_singleton, resMixedWeight_one]
  have hL_eq : ∀ n : ℕ, L.coeff n = PowerSeries.coeff n (monicLSeries (resMixedWeight f b)) := fun n ↦ by
    rw [hL_coeff]
    split_ifs with hn
    · rfl
    · symm
      rcases eq_or_ne b 0 with rfl | hb
      · simp only [D, ↓reduceIte] at hn
        exact coeff_monicLSeries_resMixedWeight_zero_eq_zero hp3 hf hnsq (by omega)
      · simp only [D, hb, ↓reduceIte] at hn
        exact coeff_monicLSeries_resMixedWeight_eq_zero_of_ne_zero hf hd_pos hb (by omega)
  -- Factor `L` and obtain the trace-sum identity `monicTraceSum (resMixedWeight f b) m = -∑ ω^m`!
  obtain ⟨R, hR_card, htrace⟩ := monicTraceSum_eq_neg_sum_pow
    (resMixedWeight_one f b) (resMixedWeight_mul f b) L hL0 hL_eq
  -- Choose `k₀ ≥ 1` so `p ^ k₀ ≥ 40 * p ^ 2 + 40 * f.natDegree * p ^ 3`, and bound `‖∑ ω^(2k)‖ ≤ A * p^k`!
  set B_thresh : ℕ := 40 * p ^ 2 + 40 * f.natDegree * p ^ 3
  set k₀ : ℕ := B_thresh + 1
  have hpow_ge : ∀ k ≥ k₀, B_thresh ≤ p ^ k := fun k hk ↦ by
    have hlt : k < p ^ k := Nat.lt_pow_self hp.out.one_lt
    omega
  set A : ℝ := ((2 * p ^ 2 * (f.natDegree + 2 + 20 * p + 20 * f.natDegree * p ^ 2) +
    p * f.natDegree + 2 * (f.natDegree + 2 + 20 + 20 * f.natDegree) + f.natDegree : ℕ) : ℝ)
  have hpower_bound : ∀ k ≥ k₀, ‖(R.map fun ω ↦ ω ^ (2 * k)).sum‖ ≤ A * (p : ℝ) ^ k := fun k hk ↦ by
    let _ : Fintype (GaloisField p (2 * k)) := Fintype.ofFinite (GaloisField p (2 * k))
    let _ : DecidableEq (GaloisField p (2 * k)) := Classical.decEq (GaloisField p (2 * k))
    have hk1 : 1 ≤ k := by omega
    have h2k1 : 1 ≤ 2 * k := by omega
    have hcard_E : Fintype.card (GaloisField p (2 * k)) = p ^ (2 * k) := by
      rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p (2 * k) (by omega)
    have h1 := htrace (2 * k) h2k1
    have h2 := extCharSum_eq_monicTraceSum hp3 hf b h2k1
    have h3 := norm_extCharSum_even_le hp3 hk1 hcard_E hf hnsq b (hpow_ge k hk)
    rw [← norm_neg, ← h1, ← h2]
    simpa only [Nat.cast_pow] using h3
  -- Deduce `∀ ω ∈ R, ‖ω‖ ≤ Real.sqrt p`!
  have hroots_le : ∀ ω ∈ R, ‖ω‖ ≤ Real.sqrt p :=
    norm_le_sqrt_of_power_sum_even_bound R hp.out.pos A k₀ hpower_bound
  -- Evaluate at `m = 1`!
  have hm1_sum : ∑ x : ZMod p, (quadraticChar (ZMod p) (f.eval x) : ℂ) * (ZMod.stdAddChar (b * x) : ℂ) =
      -(R.map fun ω ↦ ω ^ 1).sum := by
    have h1 := htrace 1 le_rfl
    have h2 : monicTraceSum (resMixedWeight f b) 1 =
        ∑ x : ZMod p, (quadraticChar (ZMod p) (f.eval x) : ℂ) * (ZMod.stdAddChar (b * x) : ℂ) := by
      unfold monicTraceSum
      have hirr1 : (monicIrredsLe 1 : Finset (ZMod p)[X]) = Finset.univ.image (fun x : ZMod p ↦ X - C x) := by
        ext q
        rw [mem_monicIrredsLe, Finset.mem_image]
        constructor
        · rintro ⟨hqm, hqi, hqd⟩
          have hpos : 0 < q.natDegree := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hqi)
          have hdeg1 : q.natDegree = 1 := by omega
          refine ⟨-q.coeff 0, Finset.mem_univ _, ?_⟩
          rw [← mkMonic_coeff_eq_self hqm hdeg1]
          ext (_ | _ | k) <;> simp [mkMonic]
        · rintro ⟨x, _, rfl⟩
          exact ⟨monic_X_sub_C x, irreducible_X_sub_C x, by rw [natDegree_X_sub_C]⟩
      rw [hirr1, Finset.sum_image (fun x₁ _ x₂ _ h ↦ by
        have := congrArg (fun P : (ZMod p)[X] ↦ P.coeff 0) h; simpa using this)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [natDegree_X_sub_C, ite_eq_left (dvd_refl 1), Nat.cast_one, one_mul, Nat.div_one,
        pow_one, resMixedWeight_X_sub_C]
    rw [← h2, h1]
  rw [hm1_sum, norm_neg]
  have hms_norm : ∀ S : Multiset ℂ, (∀ ω ∈ S, ‖ω‖ ≤ Real.sqrt p) →
      ‖(S.map fun ω ↦ ω ^ 1).sum‖ ≤ (S.card : ℝ) * Real.sqrt p := by
    intro S hS
    induction S using Multiset.induction with
    | empty => simp
    | cons ω s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
        Nat.cast_one]
      rw [pow_one ω]
      have h1 := hS ω (Multiset.mem_cons_self _ _)
      have h2 := ih fun u hu ↦ hS u (Multiset.mem_cons_of_mem hu)
      calc ‖ω + (s.map fun ω ↦ ω ^ 1).sum‖
          ≤ ‖ω‖ + ‖(s.map fun ω ↦ ω ^ 1).sum‖ := norm_add_le _ _
        _ ≤ Real.sqrt p + (s.card : ℝ) * Real.sqrt p := add_le_add h1 h2
        _ = ((s.card : ℝ) + 1) * Real.sqrt p := by ring
  exact (hms_norm R hroots_le).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (hR_card.trans hL_deg)) (Real.sqrt_nonneg _))

/-- **Unconditional Weil Complete Pure Multiplicative Character-Sum Bound (`b = 0`):**
`‖∑ x : ZMod p, (quadraticChar (ZMod p) (f.eval x) : ℂ)‖ ≤ (f.natDegree - 1) * Real.sqrt p`. -/
theorem norm_sum_quadraticChar_eval_le (hp3 : 3 ≤ p)
    {f : (ZMod p)[X]} (hf : f.Monic) (hnsq : ¬ IsSquare f) :
    ‖∑ x : ZMod p, (quadraticChar (ZMod p) (f.eval x) : ℂ)‖ ≤
      ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt p := by
  have h := norm_sum_quadraticChar_eval_mul_stdAddChar_le hp3 hf hnsq 0
  simpa only [zero_mul, AddChar.map_zero_eq_one, mul_one, ↓reduceIte] using h

/-- **Unconditional Weil–Perel'muter + Pólya–Vinogradov Arithmetic-Progression Bound:**
For EVERY odd prime `p ≥ 3`, EVERY monic non-square `f : (ZMod p)[X]`, and EVERY arithmetic
progression `I ⊆ ZMod p`:
`|∑ x ∈ I, (quadraticChar (ZMod p) (f.eval x) : ℝ)| ≤ (deg f - 1) √p + (deg f) √p log p`! -/
theorem abs_sum_arithProgression_quadraticChar_eval_le (hp3 : 3 ≤ p)
    {f : (ZMod p)[X]} (hf : f.Monic) (hnsq : ¬ IsSquare f)
    {I : Finset (ZMod p)} (hI : IsArithProgression I) :
    |∑ x ∈ I, (quadraticChar (ZMod p) (f.eval x) : ℝ)| ≤
      ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt p + (f.natDegree : ℝ) * Real.sqrt p * Real.log p := by
  have hcomplex := norm_sum_arithProgression_le_of_fourier_bounds hp3
    (fun x : ZMod p ↦ (quadraticChar (ZMod p) (f.eval x) : ℂ)) hI
    (A₀ := ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt p)
    (A₁ := (f.natDegree : ℝ) * Real.sqrt p)
    (by positivity)
    (norm_sum_quadraticChar_eval_le hp3 hf hnsq)
    (fun b hb ↦ by
      have h := norm_sum_quadraticChar_eval_mul_stdAddChar_le hp3 hf hnsq b
      simpa only [hb, ↓reduceIte] using h)
  have heq : ‖∑ x ∈ I, (quadraticChar (ZMod p) (f.eval x) : ℂ)‖ =
      |∑ x ∈ I, (quadraticChar (ZMod p) (f.eval x) : ℝ)| := by
    rw [show (∑ x ∈ I, (quadraticChar (ZMod p) (f.eval x) : ℂ)) =
        ((∑ x ∈ I, (quadraticChar (ZMod p) (f.eval x) : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs]
  rwa [heq] at hcomplex

/-- **Unconditional Weil–Pólya–Vinogradov Interval Bound for `Fin H` (`H ≤ p`):** -/
theorem abs_sum_fin_quadraticChar_eval_le (hp3 : 3 ≤ p)
    {f : (ZMod p)[X]} (hf : f.Monic) (hnsq : ¬ IsSquare f)
    {H : ℕ} (hH : H ≤ p) :
    |∑ u : Fin H, (quadraticChar (ZMod p) (f.eval (u.val : ZMod p)) : ℝ)| ≤
      ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt p + (f.natDegree : ℝ) * Real.sqrt p * Real.log p := by
  classical
  set I : Finset (ZMod p) := (range H).image (Nat.cast : ℕ → ZMod p)
  have hI : IsArithProgression I := by
    refine ⟨0, 1, H, fun x ↦ ?_⟩
    simp only [I, Finset.mem_image, Finset.mem_range, zero_add, nsmul_eq_mul, mul_one]
    exact ⟨fun ⟨k, hk, hx⟩ ↦ ⟨k, hk, hx.symm⟩, fun ⟨k, hk, hx⟩ ↦ ⟨k, hk, hx.symm⟩⟩
  have hinj : ∀ a ∈ range H, ∀ b ∈ range H, (a : ZMod p) = (b : ZMod p) → a = b := fun a ha b hb h ↦ by
    have ha' : a < p := lt_of_lt_of_le (Finset.mem_range.mp ha) hH
    have hb' : b < p := lt_of_lt_of_le (Finset.mem_range.mp hb) hH
    have hval := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at hval
  have hsum : (∑ u : Fin H, (quadraticChar (ZMod p) (f.eval (u.val : ZMod p)) : ℝ)) =
      ∑ x ∈ I, (quadraticChar (ZMod p) (f.eval x) : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun u ↦ (quadraticChar (ZMod p) (f.eval (u : ZMod p)) : ℝ)) H,
      Finset.sum_image hinj]
  rw [hsum]
  exact abs_sum_arithProgression_quadraticChar_eval_le hp3 hf hnsq hI

/-- **Non-Squareness of `X ^ 3 + C b_c` over every odd prime `p ≥ 3`:** -/
theorem cubic_add_const_not_isSquare (b_c : ZMod p) :
    (X ^ 3 + C b_c : (ZMod p)[X]).Monic ∧
    (X ^ 3 + C b_c : (ZMod p)[X]).natDegree = 3 ∧
    ¬ IsSquare (X ^ 3 + C b_c : (ZMod p)[X]) := by
  have hdeg : (X ^ 3 + C b_c : (ZMod p)[X]).natDegree = 3 := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_C, natDegree_X_pow]; decide),
      natDegree_X_pow]
  have hmon : (X ^ 3 + C b_c : (ZMod p)[X]).Monic := by
    rw [Polynomial.Monic, leadingCoeff_add_of_degree_lt' (degree_lt_degree
      (by rw [natDegree_C, natDegree_X_pow]; decide)), (monic_X_pow 3).leadingCoeff]
  refine ⟨hmon, hdeg, ?_⟩
  rintro ⟨h, hh⟩
  have hh_ne : h ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hh; exact hmon.ne_zero hh
  have hd := congrArg natDegree hh
  rw [hdeg, natDegree_mul hh_ne hh_ne] at hd
  omega

/-- **Non-Squareness of the Shifted-Cubic Product `((X + c₁)³ + b_c)((X + c₂)³ + b_c)`:**
For EVERY prime `p ≥ 5`, EVERY nonzero `b_c : ZMod p`, and EVERY pair `c₁ ≠ c₂ : ZMod p`,
`((X + C c₁) ^ 3 + C b_c) * ((X + C c₂) ^ 3 + C b_c)` is monic of degree `6` and NOT a square! -/
theorem shifted_cubic_prod_not_isSquare (hp5 : 5 ≤ p)
    {b_c c₁ c₂ : ZMod p} (hb : b_c ≠ 0) (hc : c₁ ≠ c₂) :
    let g₁ : (ZMod p)[X] := (X + C c₁) ^ 3 + C b_c
    let g₂ : (ZMod p)[X] := (X + C c₂) ^ 3 + C b_c
    (g₁ * g₂).Monic ∧ (g₁ * g₂).natDegree = 6 ∧ ¬ IsSquare (g₁ * g₂) := by
  intro g₁ g₂
  have h3_ne : (3 : ZMod p) ≠ 0 := by
    intro h0
    have h3p : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) h3p; omega
  have hcubic_props : ∀ c : ZMod p,
      let g : (ZMod p)[X] := (X + C c) ^ 3 + C b_c
      g.Monic ∧ g.natDegree = 3 ∧ Squarefree g := fun c ↦ by
    intro g
    have hlin_mon : (X + C c : (ZMod p)[X]).Monic := monic_X_add_C c
    have hlin_deg : (X + C c : (ZMod p)[X]).natDegree = 1 := natDegree_X_add_C c
    have hpow_mon : ((X + C c) ^ 3 : (ZMod p)[X]).Monic := hlin_mon.pow 3
    have hpow_deg : ((X + C c) ^ 3 : (ZMod p)[X]).natDegree = 3 := by
      rw [hlin_mon.natDegree_pow, hlin_deg, mul_one]
    have hC_lt : (C b_c : (ZMod p)[X]).natDegree < ((X + C c) ^ 3 : (ZMod p)[X]).natDegree := by
      rw [natDegree_C, hpow_deg]; decide
    have hg_deg : g.natDegree = 3 := by
      dsimp only [g]; rw [natDegree_add_eq_left_of_natDegree_lt hC_lt, hpow_deg]
    have hg_mon : g.Monic := by
      dsimp only [g]
      rw [Polynomial.Monic, leadingCoeff_add_of_degree_lt' (degree_lt_degree hC_lt),
        hpow_mon.leadingCoeff]
    have hsep : g.Separable := by
      rw [Polynomial.Separable]
      have hderiv : Polynomial.derivative g = C (3 : ZMod p) * (X + C c) ^ 2 := by
        dsimp only [g]
        rw [derivative_add, derivative_pow, derivative_add, derivative_X, derivative_C, add_zero,
          mul_one, derivative_C, add_zero]
        simp [C_ofNat]
      rw [hderiv]
      refine IsCoprime.mul_right ?_ ?_
      · exact ⟨0, C (3 : ZMod p)⁻¹, by rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ h3_ne, map_one]⟩
      · refine IsCoprime.pow_right ?_
        have hlin_irr : Irreducible (X + C c : (ZMod p)[X]) := by
          rw [show (X + C c : (ZMod p)[X]) = X - C (-c) by simp]
          exact irreducible_X_sub_C (-c)
        refine (hlin_irr.coprime_iff_not_dvd.mpr fun hdvd ↦ hb ?_).symm
        have hroot : g.eval (-c) = 0 := by
          rw [show (X + C c : (ZMod p)[X]) = X - C (-c) by simp] at hdvd
          exact dvd_iff_isRoot.mp hdvd
        simpa [g] using hroot
    exact ⟨hg_mon, hg_deg, hsep.squarefree⟩
  obtain ⟨hg₁_mon, hg₁_deg, hg₁_sqf⟩ := hcubic_props c₁
  obtain ⟨hg₂_mon, hg₂_deg, _⟩ := hcubic_props c₂
  refine ⟨hg₁_mon.mul hg₂_mon, by rw [hg₁_mon.natDegree_mul hg₂_mon, hg₁_deg, hg₂_deg], ?_⟩
  rintro ⟨h, hh⟩
  have hh_ne : h ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hh; exact (hg₁_mon.mul hg₂_mon).ne_zero hh
  -- Show `g₁ ∣ g₂` using unique factorization + squarefreeness of `g₁`!
  have hg₁_dvd_g₂ : g₁ ∣ g₂ := by
    have hfac_dvd : ∀ q ∈ UniqueFactorizationMonoid.normalizedFactors g₁, q ∣ g₂ := fun q hq ↦ by
      have hqi := UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq
      have hqd1 : q ∣ g₁ := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hq
      have hnq2 : ¬ q ^ 2 ∣ g₁ := fun h2 ↦ hqi.not_isUnit (hg₁_sqf q (by simpa [sq] using h2))
      have hfin1 := FiniteMultiplicity.of_not_isUnit hqi.not_isUnit hg₁_mon.ne_zero
      have hfin2 := FiniteMultiplicity.of_not_isUnit hqi.not_isUnit hg₂_mon.ne_zero
      have hfinh := FiniteMultiplicity.of_not_isUnit hqi.not_isUnit hh_ne
      have hm1 : multiplicity q g₁ = 1 := le_antisymm (by
        by_contra hge
        exact hnq2 (dvd_trans (pow_dvd_pow q (by omega : 2 ≤ _)) (pow_multiplicity_dvd q g₁)))
        (hfin1.le_multiplicity_of_pow_dvd (by simpa using hqd1))
      have hmeq := congrArg (emultiplicity q) hh
      rw [emultiplicity_mul hqi.prime, emultiplicity_mul hqi.prime,
        hfin1.emultiplicity_eq_multiplicity, hfin2.emultiplicity_eq_multiplicity,
        hfinh.emultiplicity_eq_multiplicity, hm1] at hmeq
      have hmeq_nat : 1 + multiplicity q g₂ = multiplicity q h + multiplicity q h := by
        exact_mod_cast hmeq
      have hm2_pos : 1 ≤ multiplicity q g₂ := by omega
      exact dvd_trans (by simpa [pow_one] using pow_dvd_pow q hm2_pos) (pow_multiplicity_dvd q g₂)
    have hnodup : (UniqueFactorizationMonoid.normalizedFactors g₁).Nodup :=
      (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hg₁_mon.ne_zero).mp hg₁_sqf
    have hprod_assoc := UniqueFactorizationMonoid.prod_normalizedFactors hg₁_mon.ne_zero
    have hprod_dvd : (UniqueFactorizationMonoid.normalizedFactors g₁).prod ∣ g₂ := by
      rw [show (UniqueFactorizationMonoid.normalizedFactors g₁).prod =
          ∏ q ∈ (UniqueFactorizationMonoid.normalizedFactors g₁).toFinset, q by
        rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup,
          Multiset.map_id']]
      refine Finset.prod_dvd_of_coprime ?_ fun q hq ↦ hfac_dvd q (Multiset.mem_toFinset.mp hq)
      intro q₁ hq₁ q₂ hq₂ hne
      have hq₁_i := UniqueFactorizationMonoid.irreducible_of_normalized_factor q₁ (Multiset.mem_toFinset.mp hq₁)
      have hq₂_i := UniqueFactorizationMonoid.irreducible_of_normalized_factor q₂ (Multiset.mem_toFinset.mp hq₂)
      have hq₁_m := ((Polynomial.mem_normalizedFactors_iff hg₁_mon.ne_zero).mp (Multiset.mem_toFinset.mp hq₁)).2.1
      have hq₂_m := ((Polynomial.mem_normalizedFactors_iff hg₁_mon.ne_zero).mp (Multiset.mem_toFinset.mp hq₂)).2.1
      exact hq₁_i.coprime_iff_not_dvd.mpr fun hd ↦
        hne (eq_of_monic_of_associated hq₁_m hq₂_m (hq₁_i.associated_of_dvd hq₂_i hd))
    exact hprod_assoc.dvd_iff_dvd_left.mp hprod_dvd
  -- Since `g₁ ∣ g₂` and both are monic of degree `3`, `g₁ = g₂`!
  obtain ⟨Q, hQ⟩ := hg₁_dvd_g₂
  have hQ_mon : Q.Monic := by
    have hlc := congrArg leadingCoeff hQ
    rw [hg₂_mon.leadingCoeff, leadingCoeff_mul, hg₁_mon.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hQ_deg : Q.natDegree = 0 := by
    have hd := congrArg natDegree hQ
    rw [hg₂_deg, hg₁_mon.natDegree_mul hQ_mon, hg₁_deg] at hd; omega
  have hg_eq : g₁ = g₂ := by
    rw [hQ, eq_one_of_monic_natDegree_zero hQ_mon hQ_deg, mul_one]
  -- Compare the `X ^ 2` coefficient: `3 * c₁ = 3 * c₂`, contradicting `c₁ ≠ c₂`!
  have hcoeff2 := congrArg (fun P : (ZMod p)[X] ↦ P.coeff 2) hg_eq
  have hcalc : ∀ c : ZMod p, (((X + C c) ^ 3 + C b_c : (ZMod p)[X]).coeff 2) = 3 * c := fun c ↦ by
    have hexp : ((X + C c) ^ 3 + C b_c : (ZMod p)[X]) =
        X ^ 3 + C (3 * c) * X ^ 2 + C (3 * c ^ 2) * X + C (c ^ 3 + b_c) := by
      simp only [map_mul, map_pow, map_add, map_ofNat]
      ring
    rw [hexp, coeff_add, coeff_add, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    simp
  rw [hcalc c₁, hcalc c₂] at hcoeff2
  exact hc (mul_left_cancel₀ h3_ne hcoeff2)

/-- **Master `j = 0` Elliptic Pair-Correlation Incomplete Legendre-Sum Bound:**
For EVERY prime `p ≥ 5`, EVERY nonzero `b_c : ℤ` modulo `p`, EVERY interval length `H ≤ p`,
and EVERY pair of shifts `s₁, s₂ : ℤ` distinct modulo `p`:
`|∑ u : Fin H, (legendreSym p ((((u.val : ℤ) + s₁) ^ 3 + b_c) * (((u.val : ℤ) + s₂) ^ 3 + b_c)) : ℝ)| ≤`
`  (5 + 6 * Real.log p) * Real.sqrt p`! -/
theorem j0_pair_fin_legendreSym_le (hp5 : 5 ≤ p)
    {b_c s₁ s₂ : ℤ} (hb : (b_c : ZMod p) ≠ 0) (hs : (s₁ : ZMod p) ≠ (s₂ : ZMod p))
    {H : ℕ} (hH : H ≤ p) :
    |∑ u : Fin H,
      (legendreSym p ((((u.val : ℤ) + s₁) ^ 3 + b_c) * (((u.val : ℤ) + s₂) ^ 3 + b_c)) : ℝ)| ≤
      (5 + 6 * Real.log p) * Real.sqrt p := by
  set f : (ZMod p)[X] := ((X + C (s₁ : ZMod p)) ^ 3 + C (b_c : ZMod p)) *
    ((X + C (s₂ : ZMod p)) ^ 3 + C (b_c : ZMod p))
  obtain ⟨hf_mon, hf_deg, hf_nsq⟩ := shifted_cubic_prod_not_isSquare hp5 hb hs
  have hbound := abs_sum_fin_quadraticChar_eval_le (by omega) hf_mon hf_nsq hH
  rw [hf_deg] at hbound
  have hsum_eq :
      (∑ u : Fin H,
        (legendreSym p ((((u.val : ℤ) + s₁) ^ 3 + b_c) * (((u.val : ℤ) + s₂) ^ 3 + b_c)) : ℝ)) =
      ∑ u : Fin H, (quadraticChar (ZMod p) (f.eval (u.val : ZMod p)) : ℝ) := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    change (quadraticChar (ZMod p) (((((u.val : ℤ) + s₁) ^ 3 + b_c) * (((u.val : ℤ) + s₂) ^ 3 + b_c) : ℤ) : ZMod p) : ℝ) = _
    congr 2
    dsimp only [f]
    simp only [eval_mul, eval_add, eval_pow, eval_X, eval_C]
    push_cast
    rfl
  rw [hsum_eq]
  have hrew : ((6 - 1 : ℕ) : ℝ) * Real.sqrt p + ((6 : ℕ) : ℝ) * Real.sqrt p * Real.log p =
      (5 + 6 * Real.log p) * Real.sqrt p := by norm_num; ring
  exact hbound.trans_eq hrew

end WeilPerelmuterMain

end BeyondDegUnaryEC.WeilCharSumEngine
