module

public import Mathlib
public import RhoFloor.FixedGenWeilTransferFloor

/-!
# Track 6 Frontier Formalization: "Dim the Ambiguous Pixels" — Anti-Aliased Paired-Mask
`secp256k1` Sign-Rank / Circuit Floors, Anti-Aliasing Conservation Walls, &
Bombieri–Stepanov `(U_z, B_z)` Lang-Isogeny Foundation

This module formalizes in Lean 4 (zero `sorry`, zero custom `axiom`, zero `native_decide`,
axioms strictly `[propext, Classical.choice, Quot.sound]`, importing ONLY `Mathlib` and
prebuilt `RhoFloor.FixedGenWeilTransferFloor`):

1. **Section 1 (Analytic Hypothesis Boundary & Sharp Elementary Tools):**
   Explicit theorem-input hypotheses `HasLangSheafGenus4Bound`, `HasLangSheafEllipticBound`,
   and `HasLangSheaf4ShiftBound` (identical signatures to `Track1.lean`, zero global axioms!),
   sharp frequency-split interval completion (`PoffStar`, `PStar`), sharp `stairConst (2^b)`,
   20-digit `Real.log 2` enclosure, and Muroga threshold certificates including
   `murogaWeightBound 15 < 1,966,081` and `murogaWeightBound 16 < 7,021,937` (`THR ∘ THR ≥ 17`!).

2. **Section 2 (Paired-Sine Witness `T_E = s_n ⊗ s_p`, Symbolic `|T|` Minorant `L_{M₀}`, & Variance Dominance):**
   Exact complex-exponential expansion `‖s_q‖_A = 1`, exact 2-lift invariance & sign agreement with
   BIP-340 `E.yEvenLsb`, symbolic truncated `|sin|` Fourier minorant
   `0 ≤ L_{M₀}(θ) = c(M₀) - A_{M₀}(θ) ≤ |sin θ|` (via `FixedGenWeilTransferFloor.abs_sin_fourier_trunc_le`),
   1-line pointwise variance dominance `D_{M₀}² ≤ (1/4 - c⁴) 1_V + D_sq - 2 c² D_{M₀}`, and
   analogous single-cosine `g_min` witness `T_min` via `abs_cos_fourier_trunc_le`.

3. **Section 3 (Certified `secp256k1` BIP-340, Compressed-Key, 4-Shift, & `g_min` Flagships):**
   - **Flagship 1 (`secp256k1_pairedSine_G4_only_floors`, `HasLangSheafGenus4Bound` ONLY, zero `E1`!):**
     `signRank ≥ 65,250,000` (`(197, 58)`), `THR_W ∘ RealLTF ≥ 5,200,000` (`(196, 59)`), `THR_s ∘ THR ≥ 16`.
   - **Flagship 2 (`secp256k1_pairedSine_G4E1_floors`, `HasLangSheafGenus4Bound` + `HasLangSheafEllipticBound`):**
     `signRank ≥ 85,800,000` (`(197, 58)`), `THR_W ∘ RealLTF ≥ 7,750,000` (`(197, 58)`), **`THR_s ∘ THR ≥ 17`**!
   - **Flagship 3 (`secp256k1_compressedKey_pairedSine_floors`):**
     Literal Bitcoin compressed public keys `(x, y_parity)` (`0x02`/`0x03`, `y_parity` on EITHER party!)
     inherit `85,800,000` / `7,750,000` / `17`.
   - **Flagship 4 (`secp256k1_pairedSine_4shift_floors`, `HasLangSheaf4ShiftBound` + `HasLangSheafGenus4Bound`, zero `E1`!):**
     `MAJ_s ∘ Poly_2(𝔽₂) ≥ 11`, `SYM_s ∘ AND_2 ≥ 113`, and 3-party NOF `≥ 4` bits on `(47, 47, 161)`.
   - **Flagship 5 (`secp256k1_cosine_gMin_floors`, bonus single-cosine witness for `g_min`):**
     `signRank ≥ 132,300,000`, `THR_W ∘ RealLTF ≥ 10,390,000`, `THR_s ∘ THR ≥ 17`.
   - **Flagship 6 (`secp256k1_raphLevien_G4_only_floors`, `c = 1/10` Raph-Levien plateau `T_{1/10}`, `G4` ONLY, zero `E1`!):**
     On `(197, 58)`: **`signRank ≥ 73,800,000`** (`+13.1%` over pure sine), **`THR_W ∘ RealLTF ≥ 5,650,000`** (`+8.7%` over pure sine), `THR_s ∘ THR ≥ 16`.
   - **Flagship 7 (`secp256k1_raphLevien_4shift_floors`, `T_{1/10}`, `HasLangSheaf4ShiftBound` + `HasLangSheafGenus4Bound`, zero `E1`!):**
     On `(46, 46, 163)`: **`MAJ_s ∘ Poly_2(𝔽₂) ≥ 13`**, **`SYM_s ∘ AND_2 ≥ 166`**, **`3-party NOF ≥ 4`** (`boxDNorm ≤ 67/4000`);
     on `(47, 47, 161)`: **`MAJ_s ∘ Poly_2(𝔽₂) ≥ 12`**, **`SYM_s ∘ AND_2 ≥ 129`**, **`3-party NOF ≥ 4`** (`boxDNorm ≤ 19/1000`).
   - **Flagship 8 (`secp256k1_compressedKey_4shift_floors`, literal Bitcoin compressed keys `(x, y_parity)` `0x02`/`0x03`):**
     For EVERY choice of party `j₀ : Fin 3` holding `y_parity`, inherits `MAJ_s ∘ Poly_2(𝔽₂) ≥ 13`, `SYM_s ∘ AND_2 ≥ 166`, and `3-party NOF ≥ 4` on `(46, 46, 163)`.

4. **Section 4 (`[WALL 6A]` & `[WALL 6B]` Anti-Aliasing Conservation Walls — 100% Unconditional):**
   Exact finite-`q` proof that `𝔼[|W|] / ‖W‖_A` among ALL 1D (zero at origin) and non-separable 2D
   (zero on both axes) parity-sign-agreeing kernels is maximized with exact equality by `sineMask`
   and its positive scalar multiples (`Wall 6A`), exact zero-crossing flattening wall
   `‖|w| - 𝔼[|w|]‖_A ≥ 𝔼[|w|]` for EVERY kernel vanishing at `0` (`Wall 6B`), and exact analysis of
   Raph Levien's 2-harmonic plateau `sin θ + c sin(3θ)` (showing why circuit certificates — which
   also depend on peak amplitude `B`, Gram diagonals, and collision terms — still improve at `c = 1/10`!).

5. **Section 5 (`[ADVANCE — BOMBIERI–STEPANOV STEP 1]` Exact `(U_z(Y), B_z(S))` Lang-Isogeny Algebra — 100% Unconditional):**
   For EVERY odd prime `p ≥ 3`, EVERY short Weierstrass curve `H(Y) = Y³ + a Y + b` over `𝔽_p`,
   and EVERY field extension `K / 𝔽_p`:
   - `U_z(Y)` is monic of exact degree `2p + 1`;
   - exact `𝔽_p`-fixed-factor stripping `(X - y)² ∣ U_z` at every non-square `H(y)`, leaving a monic
     primitive degree-`n` Lang-fiber polynomial on every `PrimeWeierstrassFixedGen p n`;
   - exact Lang-isogeny clearing `x(Frob(P) - P) = z ↔ U_z(Y) = 0` away from poles `Y^p ≠ Y`;
   - universal ordinate-square identity `H(Y) * R² = H(z)` proving (whenever `H(z) ≠ 0`) BOTH
     quadratic-twist leakage of `U_z` alone AND 100% quadratic-twist killing by
     `B_z(S) = (S^p - S)² - H(z) = 0`!
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024
set_option maxRecDepth 65536
set_option linter.concreteInstances false

namespace RhoFloor.Frontier.Track6

open scoped BigOperators Matrix Polynomial
open Finset Polynomial
open RhoFloor.FormulaHittingFloor
open RhoFloor.GoldreichLevin
open RhoFloor.PTFFloor
open RhoFloor.ForsterSignRankFloor
open RhoFloor.WeilCharSumEngine
open RhoFloor.FixedGenWeilTransferFloor
open RhoFloor.Secp256k1

/-! ## Section 1: Explicit Analytic Hypothesis Boundary & Sharp Elementary Tools -/

section Section1AnalyticBoundaryAndTools

/-- Explicit Phase 1 genus-4 Lang-sheaf + Artin–Schreier GOS hypothesis on `H = C̃_c`
(identical signature to `Track1.HasLangSheafGenus4Bound`; taken as an explicit theorem input,
ZERO custom axioms!). -/
def HasLangSheafGenus4Bound {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (E : PrimeWeierstrassFixedGen p n) : Prop :=
  ∀ (c : ZMod p), c ≠ 0 → ∀ (α β : ZMod n) (ξ η₁ η₂ : ZMod p),
    (α ≠ 0 ∨ β ≠ 0 ∨ ξ ≠ 0 ∨ η₁ ≠ 0 ∨ η₂ ≠ 0) →
    ‖∑ k₁ ∈ Finset.Icc 1 (n - 1), ∑ k₂ ∈ Finset.Icc 1 (n - 1),
        if E.ptX k₂ = E.ptX k₁ + c then
          (ZMod.stdAddChar (ξ * E.ptX k₁ + η₁ * E.ptY k₁ + η₂ * E.ptY k₂) : ℂ) *
          (ZMod.stdAddChar (α * (k₁ : ZMod n) + β * (k₂ : ZMod n)) : ℂ)
        else 0‖ ≤
      if η₁ ≠ 0 ∨ η₂ ≠ 0 then 14 * Real.sqrt (p : ℝ)
      else if ξ ≠ 0 then 12 * Real.sqrt (p : ℝ)
      else 6 * Real.sqrt (p : ℝ) + 2

/-- Explicit Phase 1 genus-1 Lang-sheaf + Artin–Schreier GOS hypothesis on `E \ {O}`
(identical signature to `Track1.HasLangSheafEllipticBound`; ZERO custom axioms!). -/
def HasLangSheafEllipticBound {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (E : PrimeWeierstrassFixedGen p n) : Prop :=
  ∀ (α : ZMod n) (ξ η : ZMod p), (ξ ≠ 0 ∨ η ≠ 0) →
    ‖∑ k ∈ Finset.Icc 1 (n - 1),
        (ZMod.stdAddChar (ξ * E.ptX k + η * E.ptY k) : ℂ) *
        (ZMod.stdAddChar (α * (k : ZMod n)) : ℂ)‖ ≤
      (if η ≠ 0 then 4 else 3) * Real.sqrt (p : ℝ)

/-- Explicit Phase 2 genus-37 4-shift Lang-sheaf + Artin–Schreier GOS hypothesis on `H_S`
(identical signature to `Track1.HasLangSheaf4ShiftBound`; ZERO custom axioms!). -/
def HasLangSheaf4ShiftBound {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (E : PrimeWeierstrassFixedGen p n) : Prop :=
  ∀ (s : Fin 4 → ZMod p), Function.Injective s →
    ∀ (α : Fin 4 → ZMod n) (ξ : ZMod p) (η : Fin 4 → ZMod p),
      (α ≠ 0 ∨ ξ ≠ 0 ∨ η ≠ 0) →
      ‖∑ k ∈ Fintype.piFinset (fun _ : Fin 4 => Finset.Icc 1 (n - 1)),
        if ∀ i, E.ptX (k i) - s i = E.ptX (k 0) - s 0 then
          (ZMod.stdAddChar (ξ * (E.ptX (k 0) - s 0) + ∑ i : Fin 4, η i * E.ptY (k i)) : ℂ) *
          (ZMod.stdAddChar (∑ i : Fin 4, α i * ((k i : ZMod n))) : ℂ)
        else 0‖ ≤
        if η ≠ 0 then 104 * Real.sqrt (p : ℝ)
        else if ξ ≠ 0 then 96 * Real.sqrt (p : ℝ)
        else 72 * Real.sqrt (p : ℝ) + 8

/-! ### 1A. Elementary Trigonometric, Logarithm, & Interval-Completion Helpers -/

private lemma local_stdAddChar_natCast_eq_exp {m : ℕ} [NeZero m] (a : ℕ) :
    (ZMod.stdAddChar (a : ZMod m) : ℂ) =
      Complex.exp (Complex.I * ((2 * Real.pi * (a : ℝ) / (m : ℝ) : ℝ) : ℂ)) := by
  rw [← Int.cast_natCast a, ZMod.stdAddChar_coe]
  congr 1; push_cast; ring

private lemma local_star_stdAddChar {m : ℕ} [NeZero m] (a : ZMod m) :
    starRingEnd ℂ (ZMod.stdAddChar a : ℂ) = (ZMod.stdAddChar (-a) : ℂ) := by
  have hunit : (ZMod.stdAddChar a : ℂ) * starRingEnd ℂ (ZMod.stdAddChar a : ℂ) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ZMod.stdAddChar_apply, Circle.norm_coe]
    norm_num
  have hneg : (ZMod.stdAddChar a : ℂ) * (ZMod.stdAddChar (-a) : ℂ) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have hne : (ZMod.stdAddChar a : ℂ) ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hneg; exact zero_ne_one hneg
  exact mul_left_cancel₀ hne (hunit.trans hneg.symm)

private lemma local_stdAddChar_sum {ι : Type*} {m : ℕ} [NeZero m] (s : Finset ι) (f : ι → ZMod m) :
    (ZMod.stdAddChar (∑ i ∈ s, f i) : ℂ) = ∏ i ∈ s, (ZMod.stdAddChar (f i) : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

private lemma sin_ge_sub_cube {t : ℝ} (ht : 0 ≤ t) : t - t ^ 3 / 6 ≤ Real.sin t := by
  have h := Real.abs_sub_sin_le t
  rw [abs_of_nonneg ht, abs_le] at h
  linarith

private lemma inv_sin_le_inv_add_two_sevenths {x : ℝ} (hx0 : 0 < x) (hxpi : x ≤ Real.pi / 2) :
    1 / Real.sin x ≤ 1 / x + (2 / 7 : ℝ) * x := by
  have hsin_pos : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi hx0 (lt_of_le_of_lt hxpi (by linarith [Real.pi_pos]))
  have hsin_ge : x - x ^ 3 / 6 ≤ Real.sin x := sin_ge_sub_cube hx0.le
  have hpi_lt : Real.pi < 3.15 := by linarith [Real.pi_lt_d4]
  have hx_le : x ≤ 1.575 := by linarith
  have h2x2 : 2 * x ^ 2 ≤ 5 := by nlinarith
  have hfac_ge : x ≤ (1 + (2 / 7 : ℝ) * x ^ 2) * (x - x ^ 3 / 6) := by
    have hdiff : (1 + (2 / 7 : ℝ) * x ^ 2) * (x - x ^ 3 / 6) - x =
        (1 / 42 : ℝ) * x ^ 3 * (5 - 2 * x ^ 2) := by ring
    have hnn : 0 ≤ (1 / 42 : ℝ) * x ^ 3 * (5 - 2 * x ^ 2) := by
      have : 0 ≤ x ^ 3 := by positivity
      nlinarith
    linarith
  have hprod : x ≤ (1 + (2 / 7 : ℝ) * x ^ 2) * Real.sin x :=
    hfac_ge.trans (mul_le_mul_of_nonneg_left hsin_ge (by positivity))
  rw [div_le_iff₀ hsin_pos]
  have hrew : (1 / x + (2 / 7 : ℝ) * x) * Real.sin x = ((1 + (2 / 7 : ℝ) * x ^ 2) * Real.sin x) / x := by
    field_simp [hx0.ne']
  rw [hrew, one_le_div hx0]
  exact hprod

private lemma two_div_odd_le_log_ratio (r : ℕ) (hr : 1 ≤ r) :
    2 / (2 * (r : ℝ) + 1) ≤ Real.log ((r : ℝ) + 1) - Real.log (r : ℝ) := by
  have hmono : MonotoneOn (fun t : ℝ => Real.log (1 + t) - Real.log (1 - t) - 2 * t) (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · intro t ht
      have h1 : ContinuousAt (fun s : ℝ => Real.log (1 + s)) t :=
        ContinuousAt.log (continuousAt_const.add continuousAt_id) (by linarith [ht.1])
      have h2 : ContinuousAt (fun s : ℝ => Real.log (1 - s)) t :=
        ContinuousAt.log (continuousAt_const.sub continuousAt_id) (by linarith [ht.2])
      exact ((h1.sub h2).sub (continuousAt_const.mul continuousAt_id)).continuousWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      have h1 : DifferentiableAt ℝ (fun s => Real.log (1 + s)) t :=
        ((differentiableAt_const (1 : ℝ)).add differentiableAt_id).log (by change 1 + t ≠ 0; linarith [ht.1])
      have h2 : DifferentiableAt ℝ (fun s => Real.log (1 - s)) t :=
        ((differentiableAt_const (1 : ℝ)).sub differentiableAt_id).log (by change 1 - t ≠ 0; linarith [ht.2])
      exact ((h1.sub h2).sub ((differentiableAt_const (2 : ℝ)).mul differentiableAt_id)).differentiableWithinAt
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
      have hval : 1 / (1 + t) - -1 / (1 - t) - 2 = 2 * t ^ 2 / ((1 + t) * (1 - t)) := by
        field_simp [ht1.ne', ht2.ne']; ring
      rw [hval]; positivity
  set t : ℝ := 1 / (2 * (r : ℝ) + 1)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have ht_mem : t ∈ Set.Ico (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    dsimp [t]; rw [div_lt_one (by linarith)]; linarith
  have hge := hmono ⟨le_rfl, zero_lt_one⟩ ht_mem ht_mem.1
  simp only [add_zero, sub_zero, Real.log_one, mul_zero] at hge
  have hrat : (1 + t) / (1 - t) = ((r : ℝ) + 1) / (r : ℝ) := by
    dsimp [t]; field_simp [show (2 * (r : ℝ) + 1) ≠ 0 by linarith, hr_pos.ne']; ring
  have h1pt : 0 < 1 + t := by linarith [ht_mem.1]
  have h1mt : 0 < 1 - t := by linarith [ht_mem.2]
  have hlog_eq : Real.log (1 + t) - Real.log (1 - t) = Real.log ((r : ℝ) + 1) - Real.log (r : ℝ) := by
    rw [← Real.log_div h1pt.ne' h1mt.ne', hrat, Real.log_div (by linarith) hr_pos.ne']
  rw [hlog_eq] at hge
  have h2t : 2 * t = 2 / (2 * (r : ℝ) + 1) := by dsimp [t]; ring
  linarith

private lemma sum_inv_odd_range_le (M : ℕ) (hM : 1 ≤ M) :
    ∑ r ∈ Finset.range M, 1 / (2 * (r : ℝ) + 1) ≤ 1 + (1 / 2 : ℝ) * Real.log (M : ℝ) := by
  have hsplit : Finset.range M = Finset.range 1 ∪ Finset.Ico 1 M := by
    ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range 1) (Finset.Ico 1 M) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have h0 : ∑ r ∈ Finset.range 1, 1 / (2 * (r : ℝ) + 1) = 1 := by simp
  have h1 : 2 * ∑ r ∈ Finset.Ico 1 M, 1 / (2 * (r : ℝ) + 1) ≤
      ∑ r ∈ Finset.Ico 1 M, (Real.log (((r + 1 : ℕ) : ℝ)) - Real.log (r : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr => ?_
    have h := two_div_odd_le_log_ratio r (Finset.mem_Ico.mp hr).1
    have hrew : 2 * (1 / (2 * (r : ℝ) + 1)) = 2 / (2 * (r : ℝ) + 1) := by ring
    push_cast; linarith
  have htel : ∑ r ∈ Finset.Ico 1 M, (Real.log (((r + 1 : ℕ) : ℝ)) - Real.log (r : ℝ)) =
      Real.log (M : ℝ) - Real.log ((1 : ℕ) : ℝ) := by
    simpa using Finset.sum_Ico_sub (fun r : ℕ => Real.log (r : ℝ)) hM
  rw [h0]; simp only [Nat.cast_one, Real.log_one, sub_zero] at htel; linarith

private lemma sum_odd_range_eq_sq (k : ℕ) :
    ∑ r ∈ Finset.range k, (2 * (r : ℝ) + 1) = (k : ℝ) ^ 2 := by
  induction k with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Sharp dyadic staircase bound `stairConst (2^b) ≤ (4 / π) * (1 + ((b - 1) / 2) * ln 2) + π / 14`. -/
theorem stairConst_two_pow_sharp {b : ℕ} (hb : 1 ≤ b) :
    stairConst (2 ^ b) ≤
      (4 / Real.pi) * (1 + (1 / 2 : ℝ) * ((b - 1 : ℕ) : ℝ) * Real.log 2) + Real.pi / 14 := by
  set k : ℕ := 2 ^ (b - 1)
  have hk1 : 1 ≤ k := Nat.one_le_two_pow
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have h2k : 2 ^ b = 2 * k := by
    dsimp only [k]; conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ']
  rw [h2k]
  have hsym : ∑ r ∈ Finset.range (2 * k),
        1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * ((2 * k : ℕ) : ℝ))) =
      2 * ∑ r ∈ Finset.range k,
        1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (4 * (k : ℝ))) := by
    have h2kR : 2 * ((2 * k : ℕ) : ℝ) = 4 * (k : ℝ) := by push_cast; ring
    simp_rw [h2kR]
    rw [show 2 * k = k + k by omega, Finset.sum_range_add,
        two_mul (∑ r ∈ Finset.range k, 1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (4 * (k : ℝ))))]
    congr 1
    rw [← Finset.sum_range_reflect (fun r : ℕ => 1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (4 * (k : ℝ)))) k]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrk : r < k := Finset.mem_range.mp hr
    congr 1
    have hsub : ((k - 1 - r : ℕ) : ℝ) = (k : ℝ) - 1 - (r : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    have hang : (2 * ((k + r : ℕ) : ℝ) + 1) * Real.pi / (4 * (k : ℝ)) =
        Real.pi - (2 * ((k - 1 - r : ℕ) : ℝ) + 1) * Real.pi / (4 * (k : ℝ)) := by
      rw [hsub]; push_cast; field_simp [hk_pos.ne']; ring
    rw [hang, Real.sin_pi_sub]
  unfold stairConst
  rw [hsym]
  have hpref : (1 / ((2 * k : ℕ) : ℝ)) * (2 * ∑ r ∈ Finset.range k,
      1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (4 * (k : ℝ)))) =
      (1 / (k : ℝ)) * ∑ r ∈ Finset.range k,
        1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (4 * (k : ℝ))) := by
    set S := ∑ r ∈ Finset.range k, 1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (4 * (k : ℝ)))
    push_cast; field_simp [hk_pos.ne']
  rw [hpref]
  have hpoint : ∑ r ∈ Finset.range k,
      1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (4 * (k : ℝ))) ≤
      ∑ r ∈ Finset.range k,
        (4 * (k : ℝ) / ((2 * (r : ℝ) + 1) * Real.pi) +
          (2 / 7 : ℝ) * ((2 * (r : ℝ) + 1) * Real.pi / (4 * (k : ℝ)))) := by
    refine Finset.sum_le_sum fun r hr => ?_
    have hrk : r < k := Finset.mem_range.mp hr
    have hx0 : 0 < (2 * (r : ℝ) + 1) * Real.pi / (4 * (k : ℝ)) := by positivity
    have hxpi : (2 * (r : ℝ) + 1) * Real.pi / (4 * (k : ℝ)) ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h2r : (2 * (r : ℝ) + 1) ≤ 2 * (k : ℝ) := by exact_mod_cast (show 2 * r + 1 ≤ 2 * k by omega)
      nlinarith [Real.pi_pos]
    have h := inv_sin_le_inv_add_two_sevenths hx0 hxpi
    have hinv : 1 / ((2 * (r : ℝ) + 1) * Real.pi / (4 * (k : ℝ))) =
        4 * (k : ℝ) / ((2 * (r : ℝ) + 1) * Real.pi) := by
      field_simp [hk_pos.ne', Real.pi_pos.ne']
    rwa [hinv] at h
  have hcalc : (1 / (k : ℝ)) * ∑ r ∈ Finset.range k,
        (4 * (k : ℝ) / ((2 * (r : ℝ) + 1) * Real.pi) +
          (2 / 7 : ℝ) * ((2 * (r : ℝ) + 1) * Real.pi / (4 * (k : ℝ)))) =
      (4 / Real.pi) * (∑ r ∈ Finset.range k, 1 / (2 * (r : ℝ) + 1)) + Real.pi / 14 := by
    rw [Finset.sum_add_distrib, mul_add]
    congr 1
    · rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by field_simp [hk_pos.ne', Real.pi_pos.ne']
    · have h2 : (∑ r ∈ Finset.range k,
          (2 / 7 : ℝ) * ((2 * (r : ℝ) + 1) * Real.pi / (4 * (k : ℝ)))) =
          ((2 / 7 : ℝ) * (Real.pi / (4 * (k : ℝ)))) * ∑ r ∈ Finset.range k, (2 * (r : ℝ) + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [h2, sum_odd_range_eq_sq k]; field_simp [hk_pos.ne']; ring
  have hlog : Real.log (k : ℝ) = ((b - 1 : ℕ) : ℝ) * Real.log 2 := by
    dsimp only [k]; push_cast; rw [Real.log_pow]
  have hodd := sum_inv_odd_range_le k hk1
  rw [hlog] at hodd
  have h4pi : 0 ≤ 4 / Real.pi := by positivity
  calc (1 / (k : ℝ)) * ∑ r ∈ Finset.range k,
          1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (4 * (k : ℝ)))
      ≤ (1 / (k : ℝ)) * ∑ r ∈ Finset.range k,
          (4 * (k : ℝ) / ((2 * (r : ℝ) + 1) * Real.pi) +
            (2 / 7 : ℝ) * ((2 * (r : ℝ) + 1) * Real.pi / (4 * (k : ℝ)))) :=
        mul_le_mul_of_nonneg_left hpoint (by positivity)
    _ = (4 / Real.pi) * (∑ r ∈ Finset.range k, 1 / (2 * (r : ℝ) + 1)) + Real.pi / 14 := hcalc
    _ ≤ (4 / Real.pi) * (1 + (1 / 2 : ℝ) * ((b - 1 : ℕ) : ℝ) * Real.log 2) + Real.pi / 14 := by
        nlinarith

/-- Explicit 20-digit upper bound `Real.log 2 < 0.69314718055994530942` (kernel-checked via `Real.exp_bound`). -/
theorem log_two_lt_d20 : Real.log 2 < (69314718055994530942 / 10 ^ 20 : ℝ) := by
  have hgt : (2 : ℝ) < Real.exp ((69314718055994530942 / 10 ^ 20 : ℝ) / 2) ^ 2 := by
    have hb := Real.exp_bound (x := (69314718055994530942 / (2 * 10 ^ 20) : ℝ)) (n := 20)
      (by rw [abs_of_pos (by norm_num)]; norm_num) (by decide)
    have hlo : (1414213562373095048802 / 10 ^ 21 : ℝ) <
        Real.exp (69314718055994530942 / (2 * 10 ^ 20) : ℝ) := by
      have h1 := (abs_le.mp hb).1
      have hsum : (1414213562373095048802 / 10 ^ 21 : ℝ) <
          (∑ m ∈ Finset.range 20, (69314718055994530942 / (2 * 10 ^ 20) : ℝ) ^ m / (m.factorial : ℝ)) -
          |69314718055994530942 / (2 * 10 ^ 20 : ℝ)| ^ 20 * (((20 : ℕ).succ : ℝ) / ((20 : ℕ).factorial * 20)) := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
        norm_num
      linarith
    have hrew : (69314718055994530942 / 10 ^ 20 : ℝ) / 2 = 69314718055994530942 / (2 * 10 ^ 20) := by ring
    rw [hrew]; nlinarith
  have hexp : (2 : ℝ) < Real.exp (69314718055994530942 / 10 ^ 20 : ℝ) := by
    have hsq : Real.exp ((69314718055994530942 / 10 ^ 20 : ℝ) / 2) ^ 2 =
        Real.exp (69314718055994530942 / 10 ^ 20 : ℝ) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    linarith
  have hlog := Real.log_lt_log (by norm_num) hexp
  rwa [Real.log_exp] at hlog

/-- General off-DC interval completion factor `P_off(p) := (2 / π) ln p + 7 / 10`. -/
noncomputable def PoffConst (p : ℕ) : ℝ :=
  (2 / Real.pi) * Real.log (p : ℝ) + 7 / 10

/-- Frequency-split off-DC completion factor `P_off^*(p, Y) := 1 + (2 / π) ln(2p / Y)`. -/
noncomputable def PoffStar (p Y : ℕ) : ℝ :=
  1 + (2 / Real.pi) * Real.log (2 * (p : ℝ) / (Y : ℝ))

/-- Frequency-split full Gram completion factor `P^*(p, Y) := P_off^*(p, Y) + 1 / 2`. -/
noncomputable def PStar (p Y : ℕ) : ℝ :=
  PoffStar p Y + 1 / 2

private lemma indicatorFourierSum_pointwise_bounds {p : ℕ} [Fact p.Prime]
    {I : Finset (ZMod p)} {a d : ZMod p} {L : ℕ}
    (hI_def : ∀ x : ZMod p, x ∈ I ↔ ∃ k < L, x = a + k • d) (hd0 : d ≠ 0) (hcard_lt : I.card < p) :
    (∀ ξ : ZMod p, ‖indicatorFourierSum I ξ‖ ≤ (I.card : ℝ)) ∧
    (∀ ξ : ZMod p, ξ ≠ 0 →
      ‖indicatorFourierSum I ξ‖ ≤ (Real.sin (Real.pi * ((ξ * d).val : ℝ) / (p : ℝ)))⁻¹) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hnorm1 : ∀ x : ZMod p, ‖(ZMod.stdAddChar x : ℂ)‖ = 1 := fun x => by
    rw [ZMod.stdAddChar_apply, Circle.norm_coe]
  constructor
  · intro ξ; unfold indicatorFourierSum
    calc ‖∑ x ∈ I, (ZMod.stdAddChar (ξ * x) : ℂ)‖
        ≤ ∑ x ∈ I, ‖(ZMod.stdAddChar (ξ * x) : ℂ)‖ := norm_sum_le _ _
      _ = (I.card : ℝ) := by simp [hnorm1]
  · intro ξ hξ
    have hI_r : I = (Finset.range L).image (fun k : ℕ => a + (k : ZMod p) * d) := by
      ext x; rw [hI_def, Finset.mem_image]; simp only [Finset.mem_range, nsmul_eq_mul]
      exact ⟨fun ⟨k, hk, h⟩ => ⟨k, hk, h.symm⟩, fun ⟨k, hk, h⟩ => ⟨k, hk, h.symm⟩⟩
    have hLp : L < p := by
      by_contra hge; push Not at hge
      have huniv : I = Finset.univ := by
        ext x; simp only [Finset.mem_univ, iff_true, hI_def, nsmul_eq_mul]
        let m : ZMod p := (x - a) * d⁻¹
        refine ⟨m.val, lt_of_lt_of_le m.val_lt hge, ?_⟩
        rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hd0, mul_one, add_sub_cancel]
      rw [huniv, Finset.card_univ, ZMod.card] at hcard_lt; omega
    have hinjL : Set.InjOn (fun k : ℕ => a + (k : ZMod p) * d) (Finset.range L : Set ℕ) := by
      intro k₁ hk₁ k₂ hk₂ heq; dsimp only at heq
      have h1 := Finset.mem_range.mp hk₁; have h2 := Finset.mem_range.mp hk₂
      have hmul : ((k₁ : ZMod p) - (k₂ : ZMod p)) * d = 0 := by linear_combination heq
      have hk_eq : (k₁ : ZMod p) = (k₂ : ZMod p) :=
        sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hd0)
      rw [← ZMod.val_natCast_of_lt (lt_trans h1 hLp), ← ZMod.val_natCast_of_lt (lt_trans h2 hLp), hk_eq]
    nth_rw 1 [hI_r]; rw [indicatorFourierSum, Finset.sum_image hinjL]
    have hfact : ∑ k ∈ Finset.range L, (ZMod.stdAddChar (ξ * (a + (k : ZMod p) * d)) : ℂ) =
        (ZMod.stdAddChar (ξ * a) : ℂ) *
          ∑ k ∈ Finset.range L, (ZMod.stdAddChar ((ξ * d).val : ZMod p) : ℂ) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ZMod.natCast_zmod_val, ← AddChar.map_nsmul_eq_pow, ← AddChar.map_add_eq_mul]
      congr 1; simp only [nsmul_eq_mul]; ring
    rw [hfact, norm_mul, hnorm1, one_mul]
    set m : ℕ := (ξ * d).val
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr ((ZMod.val_ne_zero (ξ * d)).mpr (mul_ne_zero hξ hd0))
    have hm_lt : m < p := (ξ * d).val_lt
    have hea_ne : (ZMod.stdAddChar (m : ZMod p) : ℂ) ≠ 1 := fun h1 => by
      rw [← (ZMod.stdAddChar (N := p)).map_zero_eq_one] at h1
      have := Nat.le_of_dvd hm1 ((ZMod.natCast_eq_zero_iff m p).mp (ZMod.injective_stdAddChar h1)); omega
    have hsin_pos : 0 < Real.sin (Real.pi * (m : ℝ) / (p : ℝ)) := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1; positivity
      · have : (m : ℝ) < (p : ℝ) := Nat.cast_lt.mpr hm_lt
        rw [div_lt_iff₀ hp_pos]; nlinarith [Real.pi_pos]
    have hdenom : ‖(ZMod.stdAddChar (m : ZMod p) : ℂ) - 1‖ = 2 * Real.sin (Real.pi * (m : ℝ) / (p : ℝ)) := by
      rw [local_stdAddChar_natCast_eq_exp m,
        show 2 * Real.pi * (m : ℝ) / (p : ℝ) = 2 * (Real.pi * (m : ℝ) / (p : ℝ)) by ring,
        Complex.norm_exp_I_mul_ofReal_sub_one,
        show 2 * (Real.pi * (m : ℝ) / (p : ℝ)) / 2 = Real.pi * (m : ℝ) / (p : ℝ) by ring,
        Real.norm_of_nonneg (mul_pos zero_lt_two hsin_pos).le]
    rw [geom_sum_eq hea_ne, norm_div, hdenom]
    have hnum : ‖(ZMod.stdAddChar (m : ZMod p) : ℂ) ^ L - 1‖ ≤ 2 :=
      (norm_sub_le _ _).trans_eq (by rw [norm_pow, hnorm1, one_pow, norm_one]; norm_num)
    exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by field_simp [hsin_pos.ne'])

private lemma harmonic_tail_le_log_div {R h : ℕ} (hR : 1 ≤ R) (hRh : R ≤ h) :
    ∑ m ∈ Finset.Icc (R + 1) h, ((m : ℝ))⁻¹ ≤ Real.log ((h : ℝ) / (R : ℝ)) := by
  have hrew : ∑ m ∈ Finset.Icc (R + 1) h, ((m : ℝ))⁻¹ =
      ∑ k ∈ Finset.Ico R h, (((k + 1 : ℕ) : ℝ))⁻¹ := by
    refine Finset.sum_nbij (fun m => m - 1)
      (fun m hm => Finset.mem_Ico.mpr (by have := Finset.mem_Icc.mp hm; omega))
      (fun m₁ hm₁ m₂ hm₂ he => by
        dsimp only at he; have := Finset.mem_Icc.mp hm₁; have := Finset.mem_Icc.mp hm₂; omega)
      (fun k hk => by
        simp only [Finset.mem_coe, Finset.mem_Ico] at hk
        exact ⟨k + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩)
      (fun m hm => by have := Finset.mem_Icc.mp hm; rw [Nat.sub_add_cancel (by omega)])
  have h1 : ∑ k ∈ Finset.Ico R h, (((k + 1 : ℕ) : ℝ))⁻¹ ≤
      ∑ k ∈ Finset.Ico R h, (Real.log (((k + 1 : ℕ) : ℝ)) - Real.log (k : ℝ)) := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hk1 : 1 ≤ k := hR.trans (Finset.mem_Ico.mp hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [← Real.log_div hk1_pos.ne' hk_pos.ne']
    have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hk1_pos hk_pos)
    have hrew2 : 1 - (((k + 1 : ℕ) : ℝ) / (k : ℝ))⁻¹ = (((k + 1 : ℕ) : ℝ))⁻¹ := by
      push_cast; field_simp [hk_pos.ne', hk1_pos.ne']; ring
    rwa [hrew2] at hlog
  have htel : ∑ k ∈ Finset.Ico R h, (Real.log (((k + 1 : ℕ) : ℝ)) - Real.log (k : ℝ)) =
      Real.log (h : ℝ) - Real.log (R : ℝ) := by
    simpa using Finset.sum_Ico_sub (fun r : ℕ => Real.log (r : ℝ)) hRh
  rw [hrew]; rw [htel, ← Real.log_div (Nat.cast_pos.mpr (by omega)).ne' (Nat.cast_pos.mpr hR).ne'] at h1
  exact h1

/-- Frequency-split interval completion (`1 + (2 / π) ln(2p / Y)` off-DC, `+ |I| / p` total). -/
theorem indicatorFourierSum_freqSplit_le {p Y : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hY4 : 4 ≤ Y) (h4Y : 4 ∣ Y) (h2Yp : 2 * Y < p)
    {I : Finset (ZMod p)} (hI : IsArithProgression I) (hXYp : I.card * Y < p) :
    ((p : ℝ))⁻¹ * ∑ ξ ∈ (Finset.univ : Finset (ZMod p)).erase 0, ‖indicatorFourierSum I ξ‖ ≤
      PoffStar p Y ∧
    ((p : ℝ))⁻¹ * ∑ ξ : ZMod p, ‖indicatorFourierSum I ξ‖ ≤
      PoffStar p Y + (I.card : ℝ) / (p : ℝ) ∧
    ((p : ℝ))⁻¹ * ∑ ξ : ZMod p, ‖indicatorFourierSum I ξ‖ ≤ PStar p Y := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hY_pos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2pY_gt1 : 1 < 2 * (p : ℝ) / (Y : ℝ) := by
    rw [one_lt_div hY_pos]; exact_mod_cast (by omega : Y < 2 * p)
  have hPoffS_ge1 : 1 ≤ PoffStar p Y := by
    unfold PoffStar
    have : 0 ≤ Real.log (2 * (p : ℝ) / (Y : ℝ)) := Real.log_nonneg h2pY_gt1.le
    have : 0 ≤ 2 / Real.pi := by positivity
    nlinarith
  have hcard_lt : I.card < p := by
    have : I.card * 1 ≤ I.card * Y := Nat.mul_le_mul_left I.card (by omega); omega
  have hoff : ((p : ℝ))⁻¹ * ∑ ξ ∈ (Finset.univ : Finset (ZMod p)).erase 0, ‖indicatorFourierSum I ξ‖ ≤
      PoffStar p Y := by
    rcases hI with ⟨a, d, L, hI_def⟩
    by_cases hL0 : L = 0
    · subst hL0; have hIe : I = ∅ := by ext x; rw [hI_def]; simp
      subst hIe; simp [indicatorFourierSum]; linarith
    by_cases hd0 : d = 0
    · subst hd0
      have hIs : I = {a} := by
        ext x; rw [hI_def, Finset.mem_singleton]; simp only [smul_zero, add_zero]
        exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨0, Nat.pos_of_ne_zero hL0, h⟩⟩
      subst hIs
      have h1 : ∀ ξ : ZMod p, ‖indicatorFourierSum ({a} : Finset (ZMod p)) ξ‖ = 1 := fun ξ => by
        simp only [indicatorFourierSum, Finset.sum_singleton, ZMod.stdAddChar_apply, Circle.norm_coe]
      simp only [h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
      have hsub : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sub_le p 1
      rw [inv_mul_le_iff₀ hp_pos]; nlinarith
    · obtain ⟨hpt_card, hpt_sin⟩ := indicatorFourierSum_pointwise_bounds hI_def hd0 hcard_lt
      set h : ℕ := (p - 1) / 2
      set R : ℕ := Y / 4
      have h4R : 4 * R = Y := Nat.mul_div_cancel' h4Y
      have hR1 : 1 ≤ R := by omega
      have hRh : R ≤ h := by rcases hp_odd with ⟨t, rfl⟩; omega
      have h2h : 2 * h = p - 1 := by rcases hp_odd with ⟨t, rfl⟩; omega
      let bound : ℕ → ℝ := fun m =>
        if m ≤ R ∨ p - R ≤ m then (I.card : ℝ) else (Real.sin (Real.pi * (m : ℝ) / (p : ℝ)))⁻¹
      have hbij : ∑ ξ ∈ (Finset.univ : Finset (ZMod p)).erase 0, ‖indicatorFourierSum I ξ‖ ≤
          ∑ m ∈ Finset.Icc 1 (p - 1), bound m := by
        calc ∑ ξ ∈ (Finset.univ : Finset (ZMod p)).erase 0, ‖indicatorFourierSum I ξ‖
            ≤ ∑ ξ ∈ (Finset.univ : Finset (ZMod p)).erase 0, bound ((ξ * d).val) := by
              refine Finset.sum_le_sum fun ξ hξ => ?_
              dsimp only [bound]; split_ifs
              · exact hpt_card ξ
              · exact hpt_sin ξ (Finset.ne_of_mem_erase hξ)
          _ = ∑ m ∈ Finset.Icc 1 (p - 1), bound m :=
              Finset.sum_nbij (fun ξ => (ξ * d).val)
                (fun ξ hξ => Finset.mem_Icc.mpr
                  ⟨ZMod.val_pos.mpr (mul_ne_zero (Finset.ne_of_mem_erase hξ) hd0),
                    by have := (ξ * d).val_lt; omega⟩)
                (fun _ _ _ _ heq => mul_right_cancel₀ hd0 (ZMod.val_injective p heq))
                (fun m hm => by
                  simp only [Finset.mem_coe, Finset.mem_Icc] at hm
                  refine ⟨(m : ZMod p) * d⁻¹,
                    Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun h0 => ?_, Finset.mem_univ _⟩), ?_⟩
                  · have hm0 := (mul_eq_zero.mp h0).resolve_right (inv_ne_zero hd0)
                    have hv := ZMod.val_natCast_of_lt (by omega : m < p)
                    rw [hm0, ZMod.val_zero] at hv; omega
                  · dsimp only; rw [mul_assoc, inv_mul_cancel₀ hd0, mul_one, ZMod.val_natCast_of_lt (by omega)])
                (fun _ _ => rfl)
      have hfold : ∑ m ∈ Finset.Icc 1 (p - 1), bound m =
          2 * (∑ m ∈ Finset.Icc 1 R, (I.card : ℝ) +
               ∑ m ∈ Finset.Icc (R + 1) h, (Real.sin (Real.pi * (m : ℝ) / (p : ℝ)))⁻¹) := by
        have hsplit : Finset.Icc 1 (p - 1) = Finset.Icc 1 h ∪ (Finset.Icc 1 h).image (fun m => p - m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
          constructor
          · intro ⟨h1, h2⟩; by_cases hx : x ≤ h
            · left; exact ⟨h1, hx⟩
            · right; exact ⟨p - x, ⟨by omega, by omega⟩, by omega⟩
          · rintro (⟨h1, h2⟩ | ⟨m, ⟨hm1, hm2⟩, rfl⟩) <;> omega
        have hdisj : Disjoint (Finset.Icc 1 h) ((Finset.Icc 1 h).image (fun m => p - m)) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          rcases Finset.mem_image.mp hx2 with ⟨m, hm, rfl⟩
          have := Finset.mem_Icc.mp hx1; have := Finset.mem_Icc.mp hm; omega
        have hinj : Set.InjOn (fun m : ℕ => p - m) (Finset.Icc 1 h : Set ℕ) := by
          intro a ha b hb hab; dsimp only at hab
          have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega
        rw [hsplit, Finset.sum_union hdisj, Finset.sum_image hinj]
        have hsym : ∑ m ∈ Finset.Icc 1 h, bound (p - m) = ∑ m ∈ Finset.Icc 1 h, bound m := by
          refine Finset.sum_congr rfl fun m hm => ?_
          have hm' := Finset.mem_Icc.mp hm; dsimp only [bound]
          have hiff : (p - m ≤ R ∨ p - R ≤ p - m) ↔ (m ≤ R ∨ p - R ≤ m) := by omega
          by_cases hc : m ≤ R ∨ p - R ≤ m
          · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
          · rw [ite_eq_right (fun h => hc (hiff.mp h)), ite_eq_right hc]
            have hang : Real.pi * ((p - m : ℕ) : ℝ) / (p : ℝ) = Real.pi - Real.pi * (m : ℝ) / (p : ℝ) := by
              rw [Nat.cast_sub (by omega : m ≤ p)]; field_simp [hp_pos.ne']
            rw [hang, Real.sin_pi_sub]
        rw [hsym, ← two_mul]; congr 1
        have hsp2 : Finset.Icc 1 h = Finset.Icc 1 R ∪ Finset.Icc (R + 1) h := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hdisj2 : Disjoint (Finset.Icc 1 R) (Finset.Icc (R + 1) h) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [Finset.mem_Icc] at hx1 hx2; omega
        rw [hsp2, Finset.sum_union hdisj2]; congr 1
        · refine Finset.sum_congr rfl fun m hm => by have hm' := Finset.mem_Icc.mp hm; simp [bound, hm'.2]
        · refine Finset.sum_congr rfl fun m hm => ?_
          have hm' := Finset.mem_Icc.mp hm
          have hnot : ¬ (m ≤ R ∨ p - R ≤ m) := by omega
          dsimp only [bound]; rw [ite_eq_right hnot]
      have hhead : (2 / (p : ℝ)) * ∑ m ∈ Finset.Icc 1 R, (I.card : ℝ) ≤ 1 / 2 := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        have h4RX : 4 * (R : ℝ) * (I.card : ℝ) ≤ (p : ℝ) := by
          have : 4 * R * I.card = I.card * Y := by rw [h4R, mul_comm]
          exact_mod_cast (show 4 * R * I.card ≤ p by omega)
        rw [show (2 / (p : ℝ)) * ((R : ℝ) * (I.card : ℝ)) = (4 * (R : ℝ) * (I.card : ℝ)) / (2 * (p : ℝ)) by ring]
        rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
      have htail : (2 / (p : ℝ)) * ∑ m ∈ Finset.Icc (R + 1) h, (Real.sin (Real.pi * (m : ℝ) / (p : ℝ)))⁻¹ ≤
          (2 / Real.pi) * Real.log (2 * (p : ℝ) / (Y : ℝ)) + 1 / 2 := by
        have hterm : ∀ m ∈ Finset.Icc (R + 1) h,
            (Real.sin (Real.pi * (m : ℝ) / (p : ℝ)))⁻¹ ≤
              ((p : ℝ) / Real.pi) * ((m : ℝ))⁻¹ + (2 / 7 : ℝ) * (Real.pi * (m : ℝ) / (p : ℝ)) := fun m hm => by
          have hm' := Finset.mem_Icc.mp hm
          have ht0 : 0 < Real.pi * (m : ℝ) / (p : ℝ) := by
            have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega); positivity
          have ht1 : Real.pi * (m : ℝ) / (p : ℝ) ≤ Real.pi / 2 := by
            have h2m : (2 : ℝ) * (m : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 2 * m ≤ p by omega)
            rw [div_le_div_iff₀ hp_pos two_pos]; nlinarith [Real.pi_pos]
          have hinv := inv_sin_le_inv_add_two_sevenths ht0 ht1
          have hrew : 1 / (Real.pi * (m : ℝ) / (p : ℝ)) = ((p : ℝ) / Real.pi) * ((m : ℝ))⁻¹ := by
            field_simp [hp_pos.ne', Real.pi_pos.ne', (Nat.cast_pos.mpr (by omega : 0 < m)).ne']
          rw [one_div, hrew] at hinv; exact hinv
        have hlin_sub : ∑ m ∈ Finset.Icc (R + 1) h, (m : ℝ) ≤ (h : ℝ) * ((h : ℝ) + 1) / 2 := by
          have hsub : Finset.Icc (R + 1) h ⊆ Finset.Icc 1 h := by
            intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
          have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun m : ℕ => (m : ℝ)) hsub (fun m _ _ => Nat.cast_nonneg m)
          have hnat : 2 * ∑ m ∈ Finset.Icc 1 h, m = h * (h + 1) := by
            induction h with
            | zero => simp
            | succ k ih =>
              have hI : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hI, Finset.sum_insert (by simp), mul_add, ih]; ring
          have hR : (2 : ℝ) * ∑ m ∈ Finset.Icc 1 h, (m : ℝ) = (h : ℝ) * ((h : ℝ) + 1) := by
            have := congrArg (fun z : ℕ => (z : ℝ)) hnat; push_cast at this; exact this
          linarith
        have hquad_le : (2 / (p : ℝ)) * ((2 / 7 : ℝ) * (Real.pi / (p : ℝ)) * ((h : ℝ) * ((h : ℝ) + 1) / 2)) ≤ 1 / 2 := by
          have hhh : 4 * (h : ℝ) * ((h : ℝ) + 1) ≤ (p : ℝ) ^ 2 := by
            have : 2 * (h : ℝ) + 1 = (p : ℝ) := by exact_mod_cast (show 2 * h + 1 = p by omega)
            nlinarith
          have hpi_lt : Real.pi < 7 / 2 := by linarith [Real.pi_lt_d4]
          have hrew : (2 / (p : ℝ)) * ((2 / 7 : ℝ) * (Real.pi / (p : ℝ)) * ((h : ℝ) * ((h : ℝ) + 1) / 2)) =
              (Real.pi / 14) * (4 * (h : ℝ) * ((h : ℝ) + 1) / (p : ℝ) ^ 2) := by
            field_simp [hp_pos.ne']; ring
          rw [hrew]
          have hrat : 4 * (h : ℝ) * ((h : ℝ) + 1) / (p : ℝ) ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr hhh
          have hrat_nn : 0 ≤ 4 * (h : ℝ) * ((h : ℝ) + 1) / (p : ℝ) ^ 2 := by positivity
          nlinarith
        have hlog_rat : Real.log ((h : ℝ) / (R : ℝ)) ≤ Real.log (2 * (p : ℝ) / (Y : ℝ)) := by
          apply Real.log_le_log (div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hR1))
          have h4R_R : (4 : ℝ) * (R : ℝ) = (Y : ℝ) := by exact_mod_cast h4R
          have h2h_R : (2 : ℝ) * (h : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 2 * h ≤ p by omega)
          rw [div_le_div_iff₀ (Nat.cast_pos.mpr hR1) hY_pos]; nlinarith
        have hht := harmonic_tail_le_log_div hR1 hRh
        have h2pi_nn : 0 ≤ 2 / Real.pi := by positivity
        calc (2 / (p : ℝ)) * ∑ m ∈ Finset.Icc (R + 1) h, (Real.sin (Real.pi * (m : ℝ) / (p : ℝ)))⁻¹
            ≤ (2 / (p : ℝ)) * ∑ m ∈ Finset.Icc (R + 1) h,
                (((p : ℝ) / Real.pi) * ((m : ℝ))⁻¹ + (2 / 7 : ℝ) * (Real.pi * (m : ℝ) / (p : ℝ))) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
          _ = (2 / Real.pi) * (∑ m ∈ Finset.Icc (R + 1) h, ((m : ℝ))⁻¹) +
              (2 / (p : ℝ)) * ((2 / 7 : ℝ) * (Real.pi / (p : ℝ)) * (∑ m ∈ Finset.Icc (R + 1) h, (m : ℝ))) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
              congr 1
              · field_simp [hp_pos.ne']
              · congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
          _ ≤ (2 / Real.pi) * Real.log (2 * (p : ℝ) / (Y : ℝ)) + 1 / 2 := by
              have h1 := mul_le_mul_of_nonneg_left (hht.trans hlog_rat) h2pi_nn
              have h2 : (2 / (p : ℝ)) * ((2 / 7 : ℝ) * (Real.pi / (p : ℝ)) * (∑ m ∈ Finset.Icc (R + 1) h, (m : ℝ))) ≤
                  (2 / (p : ℝ)) * ((2 / 7 : ℝ) * (Real.pi / (p : ℝ)) * ((h : ℝ) * ((h : ℝ) + 1) / 2)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlin_sub (by positivity)) (by positivity)
              linarith
      unfold PoffStar
      calc ((p : ℝ))⁻¹ * ∑ ξ ∈ (Finset.univ : Finset (ZMod p)).erase 0, ‖indicatorFourierSum I ξ‖
          ≤ ((p : ℝ))⁻¹ * (2 * (∑ m ∈ Finset.Icc 1 R, (I.card : ℝ) +
              ∑ m ∈ Finset.Icc (R + 1) h, (Real.sin (Real.pi * (m : ℝ) / (p : ℝ)))⁻¹)) :=
            mul_le_mul_of_nonneg_left (hbij.trans_eq hfold) (inv_nonneg.mpr hp_pos.le)
        _ = (2 / (p : ℝ)) * ∑ m ∈ Finset.Icc 1 R, (I.card : ℝ) +
            (2 / (p : ℝ)) * ∑ m ∈ Finset.Icc (R + 1) h, (Real.sin (Real.pi * (m : ℝ) / (p : ℝ)))⁻¹ := by ring
        _ ≤ 1 / 2 + ((2 / Real.pi) * Real.log (2 * (p : ℝ) / (Y : ℝ)) + 1 / 2) := add_le_add hhead htail
        _ = 1 + (2 / Real.pi) * Real.log (2 * (p : ℝ) / (Y : ℝ)) := by ring
  have hdc : ((p : ℝ))⁻¹ * ‖indicatorFourierSum I 0‖ = (I.card : ℝ) / (p : ℝ) := by
    unfold indicatorFourierSum
    simp only [zero_mul, AddChar.map_zero_eq_one, Finset.sum_const, nsmul_eq_mul, mul_one,
      Complex.norm_natCast, inv_mul_eq_div]
  have hfull_eq : ((p : ℝ))⁻¹ * ∑ ξ : ZMod p, ‖indicatorFourierSum I ξ‖ =
      (I.card : ℝ) / (p : ℝ) +
        ((p : ℝ))⁻¹ * ∑ ξ ∈ (Finset.univ : Finset (ZMod p)).erase 0, ‖indicatorFourierSum I ξ‖ := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p)), mul_add, hdc]
  have hcard_half : (I.card : ℝ) / (p : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hp_pos two_pos]
    have : 2 * I.card ≤ I.card * Y := by calc 2 * I.card = I.card * 2 := by ring
      _ ≤ I.card * Y := Nat.mul_le_mul_left I.card (by omega)
    have h2I : (2 : ℝ) * (I.card : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 2 * I.card ≤ p by omega)
    linarith
  refine ⟨hoff, by linarith, by unfold PStar; linarith⟩

/-- Fourier completion on `ZMod p` separating `ξ = 0` (`|I| / p`) and `ξ ≠ 0` (`B_off`). -/
private lemma interval_completion_split {p : ℕ} [Fact p.Prime] (F : ZMod p → ℂ) (I : Finset (ZMod p))
    {M₀ M_nz B_off : ℝ}
    (hF0 : ‖∑ x : ZMod p, F x‖ ≤ M₀)
    (hFnz : ∀ ξ : ZMod p, ξ ≠ 0 → ‖∑ x : ZMod p, (ZMod.stdAddChar (ξ * x) : ℂ) * F x‖ ≤ M_nz)
    (hOff : ((p : ℝ))⁻¹ * ∑ ξ ∈ (Finset.univ : Finset (ZMod p)).erase 0, ‖indicatorFourierSum I ξ‖ ≤ B_off)
    (hMnz : 0 ≤ M_nz) :
    ‖∑ x ∈ I, F x‖ ≤ ((I.card : ℝ) / (p : ℝ)) * M₀ + B_off * M_nz := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hcomp : ∑ x ∈ I, F x =
      ((p : ℂ))⁻¹ * ∑ ξ : ZMod p,
        (∑ x : ZMod p, (ZMod.stdAddChar (ξ * x) : ℂ) * F x) * indicatorFourierSum I (-ξ) := by
    have hinner : ∑ ξ : ZMod p,
        (∑ x : ZMod p, (ZMod.stdAddChar (ξ * x) : ℂ) * F x) * indicatorFourierSum I (-ξ) =
        ∑ x : ZMod p, ∑ y ∈ I, F x * ∑ ξ : ZMod p, (ZMod.stdAddChar (ξ * (x - y)) : ℂ) := by
      have hexp : ∀ ξ : ZMod p,
          (∑ x : ZMod p, (ZMod.stdAddChar (ξ * x) : ℂ) * F x) * indicatorFourierSum I (-ξ) =
          ∑ x : ZMod p, ∑ y ∈ I, F x * (ZMod.stdAddChar (ξ * (x - y)) : ℂ) := fun ξ => by
        unfold indicatorFourierSum; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
        have hch : (ZMod.stdAddChar (ξ * x) : ℂ) * (ZMod.stdAddChar (-ξ * y) : ℂ) =
            (ZMod.stdAddChar (ξ * (x - y)) : ℂ) := by
          rw [← AddChar.map_add_eq_mul]; congr 1; ring
        calc (ZMod.stdAddChar (ξ * x) : ℂ) * F x * (ZMod.stdAddChar (-ξ * y) : ℂ)
            = F x * ((ZMod.stdAddChar (ξ * x) : ℂ) * (ZMod.stdAddChar (-ξ * y) : ℂ)) := by ring
          _ = F x * (ZMod.stdAddChar (ξ * (x - y)) : ℂ) := by rw [hch]
      simp_rw [hexp]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    rw [hinner]
    have horth : ∀ (x y : ZMod p),
        (∑ ξ : ZMod p, (ZMod.stdAddChar (ξ * (x - y)) : ℂ)) = if x = y then (p : ℂ) else 0 := fun x y => by
      have h := sum_stdAddChar_mul (x - y)
      have hcomm : ∑ ξ : ZMod p, (ZMod.stdAddChar (ξ * (x - y)) : ℂ) =
          ∑ ξ : ZMod p, (ZMod.stdAddChar ((x - y) * ξ) : ℂ) :=
        Finset.sum_congr rfl fun ξ _ => by rw [mul_comm]
      rw [hcomm, h]; by_cases hxy : x = y
      · simp [hxy]
      · simp [hxy, sub_ne_zero.mpr hxy]
    simp_rw [horth]
    have hdiag : ∑ x : ZMod p, ∑ y ∈ I, F x * (if x = y then (p : ℂ) else 0) =
        (p : ℂ) * ∑ y ∈ I, F y := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single y (fun x _ hxy => by simp [hxy]) (fun h => absurd (Finset.mem_univ y) h)]
      simp [mul_comm]
    rw [hdiag, inv_mul_cancel_left₀ hp_ne]
  rw [hcomp, norm_mul, norm_inv, Complex.norm_natCast,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p))]
  have hdc_ind : ‖indicatorFourierSum I (-0)‖ = (I.card : ℝ) := by simp [indicatorFourierSum]
  have hneg_off : ∑ ξ ∈ (Finset.univ : Finset (ZMod p)).erase 0, ‖indicatorFourierSum I (-ξ)‖ =
      ∑ ξ ∈ (Finset.univ : Finset (ZMod p)).erase 0, ‖indicatorFourierSum I ξ‖ := by
    refine Finset.sum_nbij (fun ξ => -ξ)
      (fun ξ hξ => Finset.mem_erase.mpr ⟨neg_ne_zero.mpr (Finset.ne_of_mem_erase hξ), Finset.mem_univ _⟩)
      (fun _ _ _ _ h => neg_inj.mp h)
      (fun ξ hξ => ⟨-ξ, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨neg_ne_zero.mpr (Finset.ne_of_mem_erase hξ), Finset.mem_univ _⟩), neg_neg ξ⟩)
      (fun _ _ => rfl)
  calc (p : ℝ)⁻¹ * ‖(∑ x : ZMod p, (ZMod.stdAddChar (0 * x) : ℂ) * F x) * indicatorFourierSum I (-0) +
          ∑ ξ ∈ (Finset.univ : Finset (ZMod p)).erase 0,
            (∑ x : ZMod p, (ZMod.stdAddChar (ξ * x) : ℂ) * F x) * indicatorFourierSum I (-ξ)‖
      ≤ (p : ℝ)⁻¹ * (‖(∑ x : ZMod p, (ZMod.stdAddChar (0 * x) : ℂ) * F x) * indicatorFourierSum I (-0)‖ +
          ∑ ξ ∈ (Finset.univ : Finset (ZMod p)).erase 0,
            ‖(∑ x : ZMod p, (ZMod.stdAddChar (ξ * x) : ℂ) * F x) * indicatorFourierSum I (-ξ)‖) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))) (by positivity)
    _ ≤ (p : ℝ)⁻¹ * (M₀ * (I.card : ℝ) +
          ∑ ξ ∈ (Finset.univ : Finset (ZMod p)).erase 0, M_nz * ‖indicatorFourierSum I (-ξ)‖) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ (Finset.sum_le_sum fun ξ hξ => ?_)) (by positivity)
        · rw [norm_mul, hdc_ind]; simp only [zero_mul, AddChar.map_zero_eq_one, one_mul]
          exact mul_le_mul_of_nonneg_right hF0 (Nat.cast_nonneg _)
        · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hFnz ξ (Finset.ne_of_mem_erase hξ)) (norm_nonneg _)
    _ = ((I.card : ℝ) / (p : ℝ)) * M₀ +
        (((p : ℝ))⁻¹ * ∑ ξ ∈ (Finset.univ : Finset (ZMod p)).erase 0, ‖indicatorFourierSum I ξ‖) * M_nz := by
        rw [← Finset.mul_sum, hneg_off]; ring
    _ ≤ ((I.card : ℝ) / (p : ℝ)) * M₀ + B_off * M_nz :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hOff hMnz)

/-- General off-DC interval completion (ALL `0 ≤ |I| ≤ p`, no `|I| ≤ p / 2` restriction!):
`(1 / p) ∑_{ξ ≠ 0} ‖indicatorFourierSum I ξ‖ ≤ (2 / π) ln p + 7 / 10 = PoffConst p`. -/
theorem indicatorFourierSum_offDC_le {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {I : Finset (ZMod p)} (hI : IsArithProgression I) :
    ((p : ℝ))⁻¹ * ∑ ξ ∈ (Finset.univ : Finset (ZMod p)).erase 0, ‖indicatorFourierSum I ξ‖ ≤
      PoffConst p := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hPoff_nn : 0 ≤ PoffConst p := by
    unfold PoffConst
    have : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    positivity
  by_cases hfull : I = Finset.univ
  · subst hfull
    have h0 : ∀ ξ ∈ (Finset.univ : Finset (ZMod p)).erase 0, indicatorFourierSum Finset.univ ξ = 0 := fun ξ hξ => by
      unfold indicatorFourierSum
      have hne : ξ ≠ 0 := Finset.ne_of_mem_erase hξ
      have h := sum_stdAddChar_mul ξ
      rw [ite_eq_right hne] at h; exact h
    have hsum0 : ∑ ξ ∈ (Finset.univ : Finset (ZMod p)).erase 0, ‖indicatorFourierSum Finset.univ ξ‖ = 0 :=
      Finset.sum_eq_zero fun ξ hξ => by rw [h0 ξ hξ, norm_zero]
    rw [hsum0, mul_zero]; exact hPoff_nn
  · have hcard_lt : I.card < p := by
      have hss : I ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ I, hfull⟩
      have hlt := Finset.card_lt_card hss
      rwa [Finset.card_univ, ZMod.card] at hlt
    rcases hI with ⟨a, d, L, hI_def⟩
    by_cases hL0 : L = 0
    · subst hL0; have hIe : I = ∅ := by ext x; rw [hI_def]; simp
      subst hIe; simp [indicatorFourierSum, hPoff_nn]
    by_cases hd0 : d = 0
    · subst hd0
      have hIs : I = {a} := by
        ext x; rw [hI_def, Finset.mem_singleton]; simp only [smul_zero, add_zero]
        exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨0, Nat.pos_of_ne_zero hL0, h⟩⟩
      subst hIs
      have h1 : ∀ ξ : ZMod p, ‖indicatorFourierSum ({a} : Finset (ZMod p)) ξ‖ = 1 := fun ξ => by
        simp only [indicatorFourierSum, Finset.sum_singleton, ZMod.stdAddChar_apply, Circle.norm_coe]
      simp only [h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
      have hge1 : 1 ≤ PoffConst p := by
        unfold PoffConst
        have h4 : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 4 ≤ p by omega)
        have hlog4 : (2 : ℝ) * Real.log 2 ≤ Real.log (p : ℝ) := by
          calc (2 : ℝ) * Real.log 2 = Real.log (2 ^ 2 : ℝ) := by rw [Real.log_pow]; norm_num
            _ = Real.log 4 := by norm_num
            _ ≤ Real.log (p : ℝ) := Real.log_le_log (by norm_num) h4
        have hpi_lt : Real.pi < 3.15 := by linarith [Real.pi_lt_d4]
        have hlog2 : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hdiv : 2 / 3.15 ≤ 2 / Real.pi := div_le_div_of_nonneg_left (by norm_num) Real.pi_pos hpi_lt.le
        have hlog_ge : (1.38 : ℝ) ≤ Real.log (p : ℝ) := by linarith
        nlinarith
      have hsub : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sub_le p 1
      rw [inv_mul_le_iff₀ hp_pos]; nlinarith
    · have hpt := (indicatorFourierSum_pointwise_bounds hI_def hd0 hcard_lt).2
      set h := (p - 1) / 2
      have hh1 : 1 ≤ h := by omega
      have h2h : 2 * h = p - 1 := by rcases hp_odd with ⟨t, rfl⟩; omega
      have hbij : ∑ ξ ∈ (Finset.univ : Finset (ZMod p)).erase 0, ‖indicatorFourierSum I ξ‖ ≤
          ∑ m ∈ Finset.Icc 1 (p - 1), (Real.sin (Real.pi * (m : ℝ) / (p : ℝ)))⁻¹ := by
        calc ∑ ξ ∈ (Finset.univ : Finset (ZMod p)).erase 0, ‖indicatorFourierSum I ξ‖
            ≤ ∑ ξ ∈ (Finset.univ : Finset (ZMod p)).erase 0,
                (Real.sin (Real.pi * ((ξ * d).val : ℝ) / (p : ℝ)))⁻¹ :=
              Finset.sum_le_sum fun ξ hξ => hpt ξ (Finset.ne_of_mem_erase hξ)
          _ = ∑ m ∈ Finset.Icc 1 (p - 1), (Real.sin (Real.pi * (m : ℝ) / (p : ℝ)))⁻¹ :=
              Finset.sum_nbij (fun ξ => (ξ * d).val)
                (fun ξ hξ => Finset.mem_Icc.mpr
                  ⟨ZMod.val_pos.mpr (mul_ne_zero (Finset.ne_of_mem_erase hξ) hd0),
                    by have := (ξ * d).val_lt; omega⟩)
                (fun _ _ _ _ heq => mul_right_cancel₀ hd0 (ZMod.val_injective p heq))
                (fun m hm => by
                  simp only [Finset.mem_coe, Finset.mem_Icc] at hm
                  refine ⟨(m : ZMod p) * d⁻¹,
                    Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun h0 => ?_, Finset.mem_univ _⟩), ?_⟩
                  · have hm0 := (mul_eq_zero.mp h0).resolve_right (inv_ne_zero hd0)
                    have hv := ZMod.val_natCast_of_lt (by omega : m < p)
                    rw [hm0, ZMod.val_zero] at hv; omega
                  · dsimp only; rw [mul_assoc, inv_mul_cancel₀ hd0, mul_one, ZMod.val_natCast_of_lt (by omega)])
                (fun _ _ => rfl)
      have hfold : ∑ m ∈ Finset.Icc 1 (p - 1), (Real.sin (Real.pi * (m : ℝ) / (p : ℝ)))⁻¹ =
          2 * ∑ m ∈ Finset.Icc 1 h, (Real.sin (Real.pi * (m : ℝ) / (p : ℝ)))⁻¹ := by
        have hsplit : Finset.Icc 1 (p - 1) = Finset.Icc 1 h ∪ (Finset.Icc 1 h).image (fun m => p - m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
          constructor
          · intro ⟨h1, h2⟩; by_cases hx : x ≤ h
            · left; exact ⟨h1, hx⟩
            · right; exact ⟨p - x, ⟨by omega, by omega⟩, by omega⟩
          · rintro (⟨h1, h2⟩ | ⟨m, ⟨hm1, hm2⟩, rfl⟩) <;> omega
        have hdisj : Disjoint (Finset.Icc 1 h) ((Finset.Icc 1 h).image (fun m => p - m)) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          rcases Finset.mem_image.mp hx2 with ⟨m, hm, rfl⟩
          have := Finset.mem_Icc.mp hx1; have := Finset.mem_Icc.mp hm; omega
        have hinj : Set.InjOn (fun m : ℕ => p - m) (Finset.Icc 1 h : Set ℕ) := by
          intro a ha b hb hab; dsimp only at hab
          have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega
        rw [hsplit, Finset.sum_union hdisj, Finset.sum_image hinj]
        have hsym : ∑ m ∈ Finset.Icc 1 h, (Real.sin (Real.pi * ((p - m : ℕ) : ℝ) / (p : ℝ)))⁻¹ =
            ∑ m ∈ Finset.Icc 1 h, (Real.sin (Real.pi * (m : ℝ) / (p : ℝ)))⁻¹ := by
          refine Finset.sum_congr rfl fun m hm => ?_
          have hm' := Finset.mem_Icc.mp hm
          have hang : Real.pi * ((p - m : ℕ) : ℝ) / (p : ℝ) = Real.pi - Real.pi * (m : ℝ) / (p : ℝ) := by
            rw [Nat.cast_sub (by omega : m ≤ p)]; field_simp [hp_pos.ne']
          rw [hang, Real.sin_pi_sub]
        rw [hsym, two_mul]
      have hterm_le : ∀ m ∈ Finset.Icc 1 h,
          (Real.sin (Real.pi * (m : ℝ) / (p : ℝ)))⁻¹ ≤
            ((p : ℝ) / Real.pi) * ((m : ℝ))⁻¹ + (2 / 7 : ℝ) * (Real.pi * (m : ℝ) / (p : ℝ)) := fun m hm => by
        have hm' := Finset.mem_Icc.mp hm
        have ht0 : 0 < Real.pi * (m : ℝ) / (p : ℝ) := by
          have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm'.1; positivity
        have ht1 : Real.pi * (m : ℝ) / (p : ℝ) ≤ Real.pi / 2 := by
          have h2m : (2 : ℝ) * (m : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 2 * m ≤ p by omega)
          rw [div_le_div_iff₀ hp_pos two_pos]; nlinarith [Real.pi_pos]
        have hinv := inv_sin_le_inv_add_two_sevenths ht0 ht1
        have hrew : 1 / (Real.pi * (m : ℝ) / (p : ℝ)) = ((p : ℝ) / Real.pi) * ((m : ℝ))⁻¹ := by
          field_simp [hp_pos.ne', Real.pi_pos.ne', (Nat.cast_pos.mpr hm'.1).ne']
        rw [one_div, hrew] at hinv; exact hinv
      have hharm : ∑ m ∈ Finset.Icc 1 h, ((m : ℝ))⁻¹ ≤ 1 + Real.log (h : ℝ) := by
        have hsp : Finset.Icc 1 h = insert 1 (Finset.Icc 2 h) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsp, Finset.sum_insert (by simp)]
        have htail := harmonic_tail_le_log_div (R := 1) (h := h) le_rfl hh1
        simp only [Nat.cast_one, inv_one, div_one] at htail ⊢; linarith
      have hlin_sum : ∑ m ∈ Finset.Icc 1 h, (m : ℝ) = (h : ℝ) * ((h : ℝ) + 1) / 2 := by
        have hnat : 2 * ∑ m ∈ Finset.Icc 1 h, m = h * (h + 1) := by
          induction h with
          | zero => simp
          | succ k ih =>
            have hI : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hI, Finset.sum_insert (by simp), mul_add, ih]; ring
        have hR : (2 : ℝ) * ∑ m ∈ Finset.Icc 1 h, (m : ℝ) = (h : ℝ) * ((h : ℝ) + 1) := by
          have := congrArg (fun z : ℕ => (z : ℝ)) hnat; push_cast at this; exact this
        linarith
      have hquad_le : (2 / (p : ℝ)) * ((2 / 7 : ℝ) * (Real.pi / (p : ℝ)) * ((h : ℝ) * ((h : ℝ) + 1) / 2)) ≤ 1 / 4 := by
        have hhh : 4 * (h : ℝ) * ((h : ℝ) + 1) ≤ (p : ℝ) ^ 2 := by
          have : 2 * (h : ℝ) + 1 = (p : ℝ) := by exact_mod_cast (show 2 * h + 1 = p by omega)
          nlinarith
        have hpi_lt : Real.pi < 7 / 2 := by linarith [Real.pi_lt_d4]
        have hrew : (2 / (p : ℝ)) * ((2 / 7 : ℝ) * (Real.pi / (p : ℝ)) * ((h : ℝ) * ((h : ℝ) + 1) / 2)) =
            (Real.pi / 14) * (4 * (h : ℝ) * ((h : ℝ) + 1) / (p : ℝ) ^ 2) := by
          field_simp [hp_pos.ne']; ring
        rw [hrew]
        have hrat : 4 * (h : ℝ) * ((h : ℝ) + 1) / (p : ℝ) ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr hhh
        have hrat_nn : 0 ≤ 4 * (h : ℝ) * ((h : ℝ) + 1) / (p : ℝ) ^ 2 := by positivity
        nlinarith
      have hlog_h : Real.log (h : ℝ) ≤ Real.log (p : ℝ) - Real.log 2 := by
        rw [← Real.log_div hp_pos.ne' (by norm_num : (2 : ℝ) ≠ 0)]
        apply Real.log_le_log (Nat.cast_pos.mpr hh1)
        have : (2 : ℝ) * (h : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 2 * h ≤ p by omega)
        linarith
      have hconst : (2 / Real.pi) * (1 - Real.log 2) + 1 / 4 ≤ 7 / 10 := by
        have hlog2 : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hpi_gt : (3.14 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
        have hdiv : 2 / Real.pi ≤ 2 / 3.14 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi_gt.le
        have hnn : 0 ≤ 1 - Real.log 2 := by linarith [Real.log_two_lt_d9]
        nlinarith
      have hmain : ((p : ℝ))⁻¹ * (2 * ∑ m ∈ Finset.Icc 1 h, (Real.sin (Real.pi * (m : ℝ) / (p : ℝ)))⁻¹) ≤
          PoffConst p := by
        have hsum_le : ∑ m ∈ Finset.Icc 1 h, (Real.sin (Real.pi * (m : ℝ) / (p : ℝ)))⁻¹ ≤
            ((p : ℝ) / Real.pi) * (1 + Real.log (h : ℝ)) +
            (2 / 7 : ℝ) * (Real.pi / (p : ℝ)) * ((h : ℝ) * ((h : ℝ) + 1) / 2) := by
          calc _ ≤ ∑ m ∈ Finset.Icc 1 h,
                    (((p : ℝ) / Real.pi) * ((m : ℝ))⁻¹ + (2 / 7 : ℝ) * (Real.pi * (m : ℝ) / (p : ℝ))) :=
                  Finset.sum_le_sum hterm_le
            _ = ((p : ℝ) / Real.pi) * (∑ m ∈ Finset.Icc 1 h, ((m : ℝ))⁻¹) +
                  (2 / 7 : ℝ) * (Real.pi / (p : ℝ)) * (∑ m ∈ Finset.Icc 1 h, (m : ℝ)) := by
                  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
                  congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
            _ ≤ _ := by
                  rw [hlin_sum]
                  exact add_le_add (mul_le_mul_of_nonneg_left hharm (by positivity)) le_rfl
        have h2p : ((p : ℝ))⁻¹ * (2 * ∑ m ∈ Finset.Icc 1 h, (Real.sin (Real.pi * (m : ℝ) / (p : ℝ)))⁻¹) ≤
            (2 / Real.pi) * (1 + Real.log (h : ℝ)) +
            (2 / (p : ℝ)) * ((2 / 7 : ℝ) * (Real.pi / (p : ℝ)) * ((h : ℝ) * ((h : ℝ) + 1) / 2)) := by
          have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le (by norm_num : (0 : ℝ) ≤ 2))
            (inv_nonneg.mpr hp_pos.le)
          have hr : ((p : ℝ))⁻¹ * (2 * (((p : ℝ) / Real.pi) * (1 + Real.log (h : ℝ)) +
              (2 / 7 : ℝ) * (Real.pi / (p : ℝ)) * ((h : ℝ) * ((h : ℝ) + 1) / 2))) =
              (2 / Real.pi) * (1 + Real.log (h : ℝ)) +
              (2 / (p : ℝ)) * ((2 / 7 : ℝ) * (Real.pi / (p : ℝ)) * ((h : ℝ) * ((h : ℝ) + 1) / 2)) := by
            field_simp [hp_pos.ne']
          linarith
        unfold PoffConst
        have h2pi_nn : 0 ≤ 2 / Real.pi := by positivity
        have hlog_step : (2 / Real.pi) * (1 + Real.log (h : ℝ)) ≤
            (2 / Real.pi) * Real.log (p : ℝ) + (2 / Real.pi) * (1 - Real.log 2) := by
          have := mul_le_mul_of_nonneg_left hlog_h h2pi_nn; linarith
        linarith
      exact (mul_le_mul_of_nonneg_left (hbij.trans_eq hfold) (inv_nonneg.mpr hp_pos.le)).trans hmain

/-- Exact interval completion for EVERY arithmetic progression `I ⊆ ZMod p` (`0 ≤ |I| ≤ p`):
`‖∑_{x ∈ I} F x‖ ≤ M * ((2 / π) ln p + 17 / 10)` when `∀ ξ, ‖∑_x e_p(ξ x) F x‖ ≤ M`. -/
private lemma interval_completion_full_all {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (F : ZMod p → ℂ) {I : Finset (ZMod p)} (hI : IsArithProgression I)
    {M : ℝ} (hM : 0 ≤ M)
    (hAll : ∀ ξ : ZMod p, ‖∑ x : ZMod p, (ZMod.stdAddChar (ξ * x) : ℂ) * F x‖ ≤ M) :
    ‖∑ x ∈ I, F x‖ ≤ M * ((2 / Real.pi) * Real.log (p : ℝ) + 17 / 10) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have h0 : ‖∑ x : ZMod p, F x‖ ≤ M := by simpa using hAll 0
  have hcomp := interval_completion_split F I h0 (fun ξ _ => hAll ξ)
    (indicatorFourierSum_offDC_le hp5 hI) hM
  have hcard_le : (I.card : ℝ) / (p : ℝ) ≤ 1 := by
    rw [div_le_one hp_pos]
    have hle : I.card ≤ p := by
      calc I.card ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_le_univ I
        _ = p := by rw [Finset.card_univ, ZMod.card]
    exact_mod_cast hle
  have hterm0 : ((I.card : ℝ) / (p : ℝ)) * M ≤ 1 * M := mul_le_mul_of_nonneg_right hcard_le hM
  unfold PoffConst at hcomp; linarith

/-- Column & full-box geometry of `boxX p a b`. -/
private lemma boxX_col_and_full_props {p a b : ℕ} [Fact p.Prime] (hbound : 2 ^ (a + b) < p) :
    (∀ v : Fin (2 ^ b),
      let I : Finset (ZMod p) := Finset.univ.image (fun u : Fin (2 ^ a) => boxX p a b u v)
      IsArithProgression I ∧ I.card = 2 ^ a ∧
      Set.InjOn (fun u : Fin (2 ^ a) => boxX p a b u v) ↑(Finset.univ : Finset (Fin (2 ^ a)))) ∧
    (∀ u : Fin (2 ^ a), ∀ v₁ v₂ : Fin (2 ^ b),
      boxX p a b u v₂ = boxX p a b u v₁ + (((v₂.val : ZMod p) - (v₁.val : ZMod p)) * ((2 ^ a : ℕ) : ZMod p))) ∧
    (∀ {v₁ v₂ : Fin (2 ^ b)}, v₁ ≠ v₂ →
      ((v₂.val : ZMod p) - (v₁.val : ZMod p)) * ((2 ^ a : ℕ) : ZMod p) ≠ 0) ∧
    (let J : Finset (ZMod p) := Finset.univ.image (fun uv : Fin (2 ^ a) × Fin (2 ^ b) => boxX p a b uv.1 uv.2)
     Set.InjOn (fun uv : Fin (2 ^ a) × Fin (2 ^ b) => boxX p a b uv.1 uv.2) ↑(Finset.univ : Finset (Fin (2 ^ a) × Fin (2 ^ b))) ∧
     J.card = 2 ^ (a + b) ∧ IsArithProgression J) := by
  have hinj_all : Function.Injective (fun uv : Fin (2 ^ a) × Fin (2 ^ b) => boxX p a b uv.1 uv.2) := by
    intro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ heq
    have hlt1 : u₁.val + v₁.val * 2 ^ a < p := by
      have : u₁.val + v₁.val * 2 ^ a < (v₁.val + 1) * 2 ^ a := by nlinarith [u₁.isLt]
      have : (v₁.val + 1) * 2 ^ a ≤ 2 ^ b * 2 ^ a := Nat.mul_le_mul_right _ v₁.isLt
      have : 2 ^ b * 2 ^ a = 2 ^ (a + b) := by rw [mul_comm, pow_add]
      omega
    have hlt2 : u₂.val + v₂.val * 2 ^ a < p := by
      have : u₂.val + v₂.val * 2 ^ a < (v₂.val + 1) * 2 ^ a := by nlinarith [u₂.isLt]
      have : (v₂.val + 1) * 2 ^ a ≤ 2 ^ b * 2 ^ a := Nat.mul_le_mul_right _ v₂.isLt
      have : 2 ^ b * 2 ^ a = 2 ^ (a + b) := by rw [mul_comm, pow_add]
      omega
    have hval := congrArg ZMod.val heq
    unfold boxX at hval
    rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
    have h2a_pos : 0 < 2 ^ a := Nat.two_pow_pos a
    have hv_eq : v₁.val = v₂.val := by
      have h1 : (u₁.val + v₁.val * 2 ^ a) / 2 ^ a = v₁.val := by
        rw [Nat.add_mul_div_right _ _ h2a_pos, Nat.div_eq_of_lt u₁.isLt, zero_add]
      have h2 : (u₂.val + v₂.val * 2 ^ a) / 2 ^ a = v₂.val := by
        rw [Nat.add_mul_div_right _ _ h2a_pos, Nat.div_eq_of_lt u₂.isLt, zero_add]
      rw [← h1, ← h2, hval]
    have hu_eq : u₁.val = u₂.val := by rw [hv_eq] at hval; omega
    exact Prod.ext (Fin.ext hu_eq) (Fin.ext hv_eq)
  have hsh : ∀ u : Fin (2 ^ a), ∀ v₁ v₂ : Fin (2 ^ b),
      boxX p a b u v₂ = boxX p a b u v₁ + (((v₂.val : ZMod p) - (v₁.val : ZMod p)) * ((2 ^ a : ℕ) : ZMod p)) := by
    intro u v₁ v₂; unfold boxX; push_cast; ring
  have hinj_set : Set.InjOn (fun uv : Fin (2 ^ a) × Fin (2 ^ b) => boxX p a b uv.1 uv.2)
      ↑(Finset.univ : Finset (Fin (2 ^ a) × Fin (2 ^ b))) := fun _ _ _ _ h => hinj_all h
  refine ⟨fun v => ?_, hsh, fun {v₁ v₂} hne h0 => ?_, hinj_set, ?_, ?_⟩
  · have hinj : Set.InjOn (fun u : Fin (2 ^ a) => boxX p a b u v) ↑(Finset.univ : Finset (Fin (2 ^ a))) :=
      fun u₁ _ u₂ _ heq => congrArg Prod.fst (hinj_all (a₁ := (u₁, v)) (a₂ := (u₂, v)) heq)
    have hcard : (Finset.univ.image (fun u : Fin (2 ^ a) => boxX p a b u v)).card = 2 ^ a := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_univ, Fintype.card_fin]
    have hAP : IsArithProgression (Finset.univ.image (fun u : Fin (2 ^ a) => boxX p a b u v)) := by
      refine ⟨((v.val * 2 ^ a : ℕ) : ZMod p), 1, 2 ^ a, fun x => ?_⟩
      simp only [Finset.mem_image, Finset.mem_univ, true_and, nsmul_eq_mul, mul_one]
      constructor
      · rintro ⟨u, rfl⟩; refine ⟨u.val, u.isLt, ?_⟩; unfold boxX; push_cast; ring
      · rintro ⟨k, hk, rfl⟩; refine ⟨⟨k, hk⟩, ?_⟩; unfold boxX; push_cast; ring
    exact ⟨hAP, hcard, hinj⟩
  · have heq : boxX p a b ⟨0, Nat.two_pow_pos a⟩ v₂ = boxX p a b ⟨0, Nat.two_pow_pos a⟩ v₁ := by
      rw [hsh ⟨0, Nat.two_pow_pos a⟩ v₁ v₂, h0, add_zero]
    exact hne (congrArg Prod.snd (hinj_all (a₁ := (⟨0, Nat.two_pow_pos a⟩, v₂))
      (a₂ := (⟨0, Nat.two_pow_pos a⟩, v₁)) heq)).symm
  · rw [Finset.card_image_of_injOn hinj_set, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, ← pow_add]
  · refine ⟨0, 1, 2 ^ (a + b), fun x => ?_⟩
    simp only [Finset.mem_image, Finset.mem_univ, true_and, zero_add, nsmul_eq_mul, mul_one]
    constructor
    · rintro ⟨⟨u, v⟩, rfl⟩
      refine ⟨u.val + v.val * 2 ^ a, ?_, rfl⟩
      have : u.val + v.val * 2 ^ a < (v.val + 1) * 2 ^ a := by nlinarith [u.isLt]
      have : (v.val + 1) * 2 ^ a ≤ 2 ^ b * 2 ^ a := Nat.mul_le_mul_right _ v.isLt
      have : 2 ^ b * 2 ^ a = 2 ^ (a + b) := by rw [mul_comm, pow_add]
      omega
    · rintro ⟨m, hm, rfl⟩
      have h2a_pos : 0 < 2 ^ a := Nat.two_pow_pos a
      have hm_div : m / 2 ^ a < 2 ^ b := by
        rw [Nat.div_lt_iff_lt_mul h2a_pos, mul_comm, ← pow_add]; exact hm
      refine ⟨(⟨m % 2 ^ a, Nat.mod_lt m h2a_pos⟩, ⟨m / 2 ^ a, hm_div⟩), ?_⟩
      unfold boxX; congr 1
      have := Nat.mod_add_div m (2 ^ a); linarith [mul_comm (2 ^ a) (m / 2 ^ a)]

/-- Generic full-box sum reduction polymorphic in `(a, b)` (avoids unfolding concrete `2^197`!). -/
private lemma sum_boxX_abs_le_of_complete {p a b : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hbound : 2 ^ (a + b) < p) (f : ZMod p → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hAll : ∀ ξ : ZMod p, ‖∑ x : ZMod p, (ZMod.stdAddChar (ξ * x) : ℂ) * (f x : ℂ)‖ ≤ M) :
    |∑ u : Fin (2 ^ a), ∑ v : Fin (2 ^ b), f (boxX p a b u v)| ≤
      M * ((2 / Real.pi) * Real.log (p : ℝ) + 17 / 10) := by
  obtain ⟨_, _, _, hinjJ, _, hJ_AP⟩ := boxX_col_and_full_props (p := p) (a := a) (b := b) hbound
  let J : Finset (ZMod p) :=
    Finset.univ.image (fun uv : Fin (2 ^ a) × Fin (2 ^ b) => boxX p a b uv.1 uv.2)
  have hrew : ∑ u : Fin (2 ^ a), ∑ v : Fin (2 ^ b), f (boxX p a b u v) = ∑ x ∈ J, f x := by
    rw [← Fintype.sum_prod_type']; dsimp only [J]; exact (Finset.sum_image hinjJ).symm
  rw [hrew]
  have hcomp := interval_completion_full_all hp5 (fun x => (f x : ℂ)) hJ_AP hM hAll
  rwa [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs] at hcomp

/-- Unconditional Weil quadratic-character interval bounds with `P^*(p, Y)`. -/
private lemma weierstrass_chi_interval_freqSplit_le {p Y : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (a_c b_c : ZMod p) (hY4 : 4 ≤ Y) (h4Y : 4 ∣ Y) (h2Yp : 2 * Y < p)
    {I : Finset (ZMod p)} (hI : IsArithProgression I) (hXYp : I.card * Y < p) :
    |∑ x ∈ I, (quadraticChar (ZMod p) (x ^ 3 + a_c * x + b_c) : ℝ)| ≤
      3 * Real.sqrt (p : ℝ) * PStar p Y ∧
    (∀ {c : ZMod p}, c ≠ 0 →
      |∑ x ∈ I, (quadraticChar (ZMod p) (x ^ 3 + a_c * x + b_c) : ℝ) *
        (quadraticChar (ZMod p) ((x + c) ^ 3 + a_c * (x + c) + b_c) : ℝ)| ≤
      6 * Real.sqrt (p : ℝ) * PStar p Y) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfs := indicatorFourierSum_freqSplit_le hp5 hY4 h4Y h2Yp hI hXYp
  have hIhalf : (I.card : ℝ) / (p : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hp_pos two_pos]
    have : 2 * I.card ≤ I.card * Y := by calc 2 * I.card = I.card * 2 := by ring
      _ ≤ I.card * Y := Nat.mul_le_mul_left I.card (by omega)
    have h2I : (2 : ℝ) * (I.card : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 2 * I.card ≤ p by omega)
    linarith
  constructor
  · obtain ⟨hf_mon, hf_deg, hf_nsq⟩ := weierstrass_cubic_not_isSquare a_c b_c
    have hFour : ∀ ξ : ZMod p,
        ‖∑ x : ZMod p, (ZMod.stdAddChar (ξ * x) : ℂ) * ((quadraticChar (ZMod p) (x ^ 3 + a_c * x + b_c) : ℝ) : ℂ)‖ ≤
          3 * Real.sqrt (p : ℝ) := fun ξ => by
      have hw := norm_sum_quadraticChar_eval_mul_stdAddChar_le (by omega : 3 ≤ p) hf_mon hf_nsq ξ
      have hev : ∀ x : ZMod p,
          (Polynomial.X ^ 3 + Polynomial.C a_c * Polynomial.X + Polynomial.C b_c : (ZMod p)[X]).eval x =
          x ^ 3 + a_c * x + b_c := fun x => by simp
      simp_rw [hev] at hw
      have hcoeff : ((if ξ = 0 then (Polynomial.X ^ 3 + Polynomial.C a_c * Polynomial.X + Polynomial.C b_c : (ZMod p)[X]).natDegree - 1
          else (Polynomial.X ^ 3 + Polynomial.C a_c * Polynomial.X + Polynomial.C b_c : (ZMod p)[X]).natDegree : ℕ) : ℝ) ≤ 3 := by
        rw [hf_deg]; split_ifs <;> norm_num
      have hcomm : ∑ x : ZMod p, (ZMod.stdAddChar (ξ * x) : ℂ) * ((quadraticChar (ZMod p) (x ^ 3 + a_c * x + b_c) : ℝ) : ℂ) =
          ∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 + a_c * x + b_c) : ℂ) * (ZMod.stdAddChar (ξ * x) : ℂ) :=
        Finset.sum_congr rfl fun x _ => by push_cast; ring
      rw [hcomm]; exact hw.trans (mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg _))
    have hcomp := interval_completion_split
      (fun x => ((quadraticChar (ZMod p) (x ^ 3 + a_c * x + b_c) : ℝ) : ℂ)) I
      (by simpa using hFour 0) (fun ξ _ => hFour ξ) hfs.1 (by positivity)
    rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs] at hcomp
    have h3nn : 0 ≤ 3 * Real.sqrt (p : ℝ) := by positivity
    unfold PStar; nlinarith
  · intro c hc
    obtain ⟨hf_mon, hf_deg, hf_nsq⟩ := weierstrass_cubic_shift_not_isSquare hp5 a_c b_c hc
    let f₁ : (ZMod p)[X] := Polynomial.X ^ 3 + Polynomial.C a_c * Polynomial.X + Polynomial.C b_c
    let f₂ : (ZMod p)[X] :=
      (Polynomial.X + Polynomial.C c) ^ 3 + Polynomial.C a_c * (Polynomial.X + Polynomial.C c) + Polynomial.C b_c
    have hmul : ∀ x : ZMod p,
        (quadraticChar (ZMod p) (x ^ 3 + a_c * x + b_c) : ℝ) *
          (quadraticChar (ZMod p) ((x + c) ^ 3 + a_c * (x + c) + b_c) : ℝ) =
        (quadraticChar (ZMod p) ((f₁ * f₂).eval x) : ℝ) := fun x => by
      have hev : (f₁ * f₂).eval x = (x ^ 3 + a_c * x + b_c) * ((x + c) ^ 3 + a_c * (x + c) + b_c) := by simp [f₁, f₂]
      rw [hev, map_mul, Int.cast_mul]
    simp_rw [hmul]
    have hFour : ∀ ξ : ZMod p,
        ‖∑ x : ZMod p, (ZMod.stdAddChar (ξ * x) : ℂ) * ((quadraticChar (ZMod p) ((f₁ * f₂).eval x) : ℝ) : ℂ)‖ ≤
          6 * Real.sqrt (p : ℝ) := fun ξ => by
      have hw := norm_sum_quadraticChar_eval_mul_stdAddChar_le (by omega : 3 ≤ p) hf_mon hf_nsq ξ
      have hcoeff : ((if ξ = 0 then (f₁ * f₂).natDegree - 1 else (f₁ * f₂).natDegree : ℕ) : ℝ) ≤ 6 := by
        rw [hf_deg]; split_ifs <;> norm_num
      have hcomm : ∑ x : ZMod p, (ZMod.stdAddChar (ξ * x) : ℂ) * ((quadraticChar (ZMod p) ((f₁ * f₂).eval x) : ℝ) : ℂ) =
          ∑ x : ZMod p, (quadraticChar (ZMod p) ((f₁ * f₂).eval x) : ℂ) * (ZMod.stdAddChar (ξ * x) : ℂ) :=
        Finset.sum_congr rfl fun x _ => by push_cast; ring
      rw [hcomm]; exact hw.trans (mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg _))
    have hcomp := interval_completion_split
      (fun x => ((quadraticChar (ZMod p) ((f₁ * f₂).eval x) : ℝ) : ℂ)) I
      (by simpa using hFour 0) (fun ξ _ => hFour ξ) hfs.1 (by positivity)
    rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs] at hcomp
    have h6nn : 0 ≤ 6 * Real.sqrt (p : ℝ) := by positivity
    unfold PStar; nlinarith

/-- Unconditional frequency-split operator norm for `chiMat p a_c b_c a b`. -/
theorem chiMat_hasOpNormLe_freqSplit {p a b : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (a_c b_c : ZMod p)
    (hb2 : 2 ≤ b) (hbound : 2 ^ (a + b) < p) (h2Yp : 2 * 2 ^ b < p) :
    HasOpNormLe (chiMat p a_c b_c a b)
      (Real.sqrt ((2 ^ a : ℝ) + ((2 ^ b : ℝ) - 1) * (6 * Real.sqrt (p : ℝ) * PStar p (2 ^ b)))) := by
  have hY4 : 4 ≤ 2 ^ b := by calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb2
  have h4Y : 4 ∣ 2 ^ b := ⟨2 ^ (b - 2), by conv_lhs => rw [show b = 2 + (b - 2) by omega, pow_add]; norm_num⟩
  have hXYp : 2 ^ a * 2 ^ b < p := by rw [← pow_add]; exact hbound
  obtain ⟨hcol, hsh, hsh_ne, _⟩ := boxX_col_and_full_props hbound
  have hPstar_nn : 0 ≤ PStar p (2 ^ b) := by
    unfold PStar PoffStar
    have hgt : 1 < 2 * (p : ℝ) / ((2 ^ b : ℕ) : ℝ) := by
      rw [one_lt_div (by positivity)]; exact_mod_cast (show 2 ^ b < 2 * p by omega)
    have : 0 ≤ Real.log (2 * (p : ℝ) / ((2 ^ b : ℕ) : ℝ)) := Real.log_nonneg hgt.le
    positivity
  have h2b_sub : 0 ≤ (2 ^ b : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (2 ^ b : ℝ) := by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ b)
    linarith
  exact hasOpNormLe_of_gram_gershgorin (chiMat p a_c b_c a b)
    (D := (2 ^ a : ℝ))
    (R := ((2 ^ b : ℝ) - 1) * (6 * Real.sqrt (p : ℝ) * PStar p (2 ^ b)))
    (by positivity)
    (fun v => by
      have hterm : ∀ u : Fin (2 ^ a), (chiMat p a_c b_c a b u v) ^ 2 ≤ 1 := fun u => by
        simp only [chiMat, Matrix.of_apply]
        by_cases h0 : (boxX p a b u v) ^ 3 + a_c * (boxX p a b u v) + b_c = 0
        · rw [h0, MulChar.map_zero]; norm_num
        · rcases quadraticChar_dichotomy h0 with h | h <;> rw [h] <;> norm_num
      calc ∑ u : Fin (2 ^ a), chiMat p a_c b_c a b u v * chiMat p a_c b_c a b u v
          = ∑ u : Fin (2 ^ a), (chiMat p a_c b_c a b u v) ^ 2 := by simp_rw [sq]
        _ ≤ ∑ _u : Fin (2 ^ a), (1 : ℝ) := Finset.sum_le_sum fun u _ => hterm u
        _ = (2 ^ a : ℝ) := by simp)
    (fun v₁ => by
      have hpt : ∀ v₂ ∈ (Finset.univ : Finset (Fin (2 ^ b))).erase v₁,
          |∑ u : Fin (2 ^ a), chiMat p a_c b_c a b u v₁ * chiMat p a_c b_c a b u v₂| ≤
            6 * Real.sqrt (p : ℝ) * PStar p (2 ^ b) := fun v₂ hv₂ => by
        have hne : v₁ ≠ v₂ := (Finset.ne_of_mem_erase hv₂).symm
        let c : ZMod p := ((v₂.val : ZMod p) - (v₁.val : ZMod p)) * ((2 ^ a : ℕ) : ZMod p)
        have hc : c ≠ 0 := hsh_ne hne
        obtain ⟨hAP, hcard, hinj⟩ := hcol v₁
        let I : Finset (ZMod p) := Finset.univ.image (fun u : Fin (2 ^ a) => boxX p a b u v₁)
        have hsum : ∑ u : Fin (2 ^ a), chiMat p a_c b_c a b u v₁ * chiMat p a_c b_c a b u v₂ =
            ∑ x ∈ I, (quadraticChar (ZMod p) (x ^ 3 + a_c * x + b_c) : ℝ) *
              (quadraticChar (ZMod p) ((x + c) ^ 3 + a_c * (x + c) + b_c) : ℝ) := by
          dsimp only [I]; rw [Finset.sum_image hinj]
          refine Finset.sum_congr rfl fun u _ => by simp only [chiMat, Matrix.of_apply, hsh u v₁ v₂, c]
        rw [hsum]
        exact (weierstrass_chi_interval_freqSplit_le hp5 a_c b_c hY4 h4Y h2Yp hAP
          (by rw [hcard]; exact hXYp)).2 hc
      calc ∑ v₂ ∈ (Finset.univ : Finset (Fin (2 ^ b))).erase v₁,
              |∑ u : Fin (2 ^ a), chiMat p a_c b_c a b u v₁ * chiMat p a_c b_c a b u v₂|
          ≤ ∑ _v₂ ∈ (Finset.univ : Finset (Fin (2 ^ b))).erase v₁, (6 * Real.sqrt (p : ℝ) * PStar p (2 ^ b)) :=
            Finset.sum_le_sum hpt
        _ = ((2 ^ b : ℝ) - 1) * (6 * Real.sqrt (p : ℝ) * PStar p (2 ^ b)) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v₁), Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (Nat.one_le_two_pow : 1 ≤ 2 ^ b),
              Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one])

private lemma isSignMatrix_boolSignMatrix {X Y : Type*} (F : X → Y → Bool) :
    IsSignMatrix (boolSignMatrix F) := fun x y => by
  simp only [boolSignMatrix, Matrix.of_apply]; cases F x y <;> simp [boolSign]

/-- Operator-norm linearity & triangle inequality helpers for `HasOpNormLe`. -/
private lemma hasOpNormLe_smul {X Y : Type*} [Fintype X] [Fintype Y]
    {M : Matrix X Y ℝ} {B c : ℝ} (hc : 0 ≤ c) (hM : HasOpNormLe M B) :
    HasOpNormLe (c • M) (c * B) := by
  refine ⟨mul_nonneg hc hM.1, fun v => ?_⟩
  have hv := hM.2 v
  have hlhs : ∑ x : X, (∑ y : Y, (c • M) x y * v y) ^ 2 =
      c ^ 2 * ∑ x : X, (∑ y : Y, M x y * v y) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_pow]
  rw [hlhs, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left hv (sq_nonneg c)

private lemma hasOpNormLe_add {X Y : Type*} [Fintype X] [Fintype Y]
    {A B_m : Matrix X Y ℝ} {BA BB : ℝ}
    (hA : HasOpNormLe A BA) (hB : HasOpNormLe B_m BB) :
    HasOpNormLe (A + B_m) (BA + BB) := by
  refine ⟨add_nonneg hA.1 hB.1, fun v => ?_⟩
  let a : X → ℝ := fun x => ∑ y : Y, A x y * v y
  let b : X → ℝ := fun x => ∑ y : Y, B_m x y * v y
  have hsum_eq : ∑ x : X, (∑ y : Y, (A + B_m) x y * v y) ^ 2 = ∑ x : X, (a x + b x) ^ 2 :=
    Finset.sum_congr rfl fun x _ => by
      dsimp only [a, b]; rw [← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun y _ => by simp [Matrix.add_apply, add_mul]
  rw [hsum_eq]
  have hSa : ∑ x : X, a x ^ 2 ≤ BA ^ 2 * ∑ y : Y, v y ^ 2 := hA.2 v
  have hSb : ∑ x : X, b x ^ 2 ≤ BB ^ 2 * ∑ y : Y, v y ^ 2 := hB.2 v
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset X) a b
  have hcross_sq : (∑ x : X, a x * b x) ^ 2 ≤ (BA * BB * ∑ y : Y, v y ^ 2) ^ 2 := by
    calc (∑ x : X, a x * b x) ^ 2
        ≤ (∑ x : X, a x ^ 2) * (∑ x : X, b x ^ 2) := hcs
      _ ≤ (BA ^ 2 * ∑ y : Y, v y ^ 2) * (BB ^ 2 * ∑ y : Y, v y ^ 2) :=
          mul_le_mul hSa hSb (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = (BA * BB * ∑ y : Y, v y ^ 2) ^ 2 := by ring
  have hcross : ∑ x : X, a x * b x ≤ BA * BB * ∑ y : Y, v y ^ 2 := by
    have hnn : 0 ≤ BA * BB * ∑ y : Y, v y ^ 2 :=
      mul_nonneg (mul_nonneg hA.1 hB.1) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    nlinarith [sq_abs (∑ x : X, a x * b x), le_abs_self (∑ x : X, a x * b x)]
  have hexp : ∑ x : X, (a x + b x) ^ 2 =
      (∑ x : X, a x ^ 2) + 2 * (∑ x : X, a x * b x) + (∑ x : X, b x ^ 2) := by
    simp_rw [add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp]; nlinarith

/-- Testing a matrix `M` with `HasOpNormLe M B` on the all-ones vector gives
`|∑ x, ∑ y, M x y| ≤ B * √(|X| * |Y|)` (zero extra analytic hypotheses!). -/
private lemma abs_sum_matrix_le_of_hasOpNormLe {X Y : Type*} [Fintype X] [Fintype Y]
    {M : Matrix X Y ℝ} {B : ℝ} (hM : HasOpNormLe M B) :
    |∑ x : X, ∑ y : Y, M x y| ≤ B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
  have hv := hM.2 (fun _ : Y => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hv
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset X) (fun _ => (1 : ℝ)) (fun x => ∑ y : Y, M x y)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
  have hsq : (∑ x : X, ∑ y : Y, M x y) ^ 2 ≤
      (B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc (∑ x : X, ∑ y : Y, M x y) ^ 2
        ≤ (Fintype.card X : ℝ) * ∑ x : X, (∑ y : Y, M x y) ^ 2 := hcs
      _ ≤ (Fintype.card X : ℝ) * (B ^ 2 * (Fintype.card Y : ℝ)) :=
          mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _)
      _ = B ^ 2 * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by ring
  have hnn : 0 ≤ B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) :=
    mul_nonneg hM.1 (Real.sqrt_nonneg _)
  exact abs_le_of_sq_le_sq hsq hnn

/-- Bias-aware `THR_W ∘ RealLTF` spectral floor for ANY weighted real matrix `M`. -/
theorem partial_thrOfLTF_weightSum_biasAware {s : ℕ} {X Y : Type*}
    [Fintype X] [Fintype Y] [Nonempty Y]
    (C : ThrOfLTF s X Y) {M : Matrix X Y ℝ} {B : ℝ}
    (hB : HasOpNormLe M B)
    (hagree : ∀ x y, 0 ≤ M x y * (boolSign (C.eval x y) : ℝ))
    (hbias_lt : |∑ x : X, ∑ y : Y, M x y| < ∑ x : X, ∑ y : Y, |M x y|) :
    ∑ x : X, ∑ y : Y, |M x y| ≤
      (C.weightSum : ℝ) * (|∑ x : X, ∑ y : Y, M x y| +
        stairConst (Fintype.card Y) * B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) := by
  have hM_abs : ∀ x y, |M x y| = M x y * (boolSign (C.eval x y) : ℝ) := fun x y => by
    have h1 := abs_of_nonneg (hagree x y)
    have hsb : |(boolSign (C.eval x y) : ℝ)| = 1 := by cases C.eval x y <;> simp [boolSign]
    rw [abs_mul, hsb, mul_one] at h1; exact h1
  have htrue : ∃ x₁ y₁, C.eval x₁ y₁ = true := by
    by_contra hno; push Not at hno
    have hall : ∑ x : X, ∑ y : Y, |M x y| = ∑ x : X, ∑ y : Y, M x y :=
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
        rw [hM_abs x y, Bool.eq_false_iff.mpr (hno x y)]; simp [boolSign]
    linarith [le_abs_self (∑ x : X, ∑ y : Y, M x y)]
  have hfalse : ∃ x₀ y₀, C.eval x₀ y₀ = false := by
    by_contra hno; push Not at hno
    have hall : ∑ x : X, ∑ y : Y, |M x y| = -(∑ x : X, ∑ y : Y, M x y) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      cases h : C.eval x y
      · exact absurd h (hno x y)
      · rw [hM_abs x y, h]; simp [boolSign]
    linarith [neg_le_abs (∑ x : X, ∑ y : Y, M x y)]
  let c₀ : ℤ := (∑ i : Fin s, C.weights i) - 2 * C.threshold + 1
  have hlin : ∀ x y,
      (c₀ : ℝ) - ∑ i : Fin s, (C.weights i : ℝ) * (boolSign ((C.gates i).eval x y) : ℝ) =
      ((2 * (∑ i : Fin s, if (C.gates i).eval x y then C.weights i else 0) -
        (2 * C.threshold - 1) : ℤ) : ℝ) := fun x y => by
    have hint : c₀ - ∑ i : Fin s, C.weights i * boolSign ((C.gates i).eval x y) =
        2 * (∑ i : Fin s, if (C.gates i).eval x y then C.weights i else 0) - (2 * C.threshold - 1) := by
      have hterm : (∑ i : Fin s, C.weights i) -
          ∑ i : Fin s, C.weights i * boolSign ((C.gates i).eval x y) =
          2 * ∑ i : Fin s, if (C.gates i).eval x y then C.weights i else 0 := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        cases (C.gates i).eval x y
        · simp [boolSign]
        · simp [boolSign]; ring
      dsimp only [c₀]; omega
    exact_mod_cast hint
  have hsign_ge : ∀ x y,
      (1 : ℝ) ≤ -(boolSign (C.eval x y) : ℝ) *
        ((c₀ : ℝ) - ∑ i : Fin s, (C.weights i : ℝ) * (boolSign ((C.gates i).eval x y) : ℝ)) := fun x y => by
    rw [hlin x y]; unfold ThrOfLTF.eval
    by_cases hev : C.threshold ≤ ∑ i : Fin s, if (C.gates i).eval x y then C.weights i else 0
    · rw [decide_eq_true hev]
      have h1 : (1 : ℤ) ≤ 2 * (∑ i : Fin s, if (C.gates i).eval x y then C.weights i else 0) - (2 * C.threshold - 1) := by omega
      simp only [boolSign, ↓reduceIte, Int.cast_neg, Int.cast_one, neg_neg, one_mul]; exact_mod_cast h1
    · rw [decide_eq_false hev]
      have h1 : (1 : ℤ) ≤ -(2 * (∑ i : Fin s, if (C.gates i).eval x y then C.weights i else 0) - (2 * C.threshold - 1)) := by omega
      simp only [boolSign, Bool.false_eq_true, ↓reduceIte, Int.cast_one, neg_mul, one_mul]; exact_mod_cast h1
  have hW_abs : (∑ i : Fin s, |(C.weights i : ℝ)|) = (C.weightSum : ℝ) := by
    unfold ThrOfLTF.weightSum; push_cast
    refine Finset.sum_congr rfl fun i _ => by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hc0_le : |(c₀ : ℝ)| ≤ (C.weightSum : ℝ) := by
    have hsum_le : ∀ x y,
        |∑ i : Fin s, (C.weights i : ℝ) * (boolSign ((C.gates i).eval x y) : ℝ)| ≤ (C.weightSum : ℝ) := fun x y => by
      calc _ ≤ ∑ i : Fin s, |(C.weights i : ℝ) * (boolSign ((C.gates i).eval x y) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin s, |(C.weights i : ℝ)| := Finset.sum_congr rfl fun i _ => by
            rw [abs_mul]; cases (C.gates i).eval x y <;> simp [boolSign]
        _ = (C.weightSum : ℝ) := hW_abs
    rcases htrue with ⟨x₁, y₁, hf₁⟩; rcases hfalse with ⟨x₀, y₀, hf₀⟩
    have h1 := hsign_ge x₁ y₁; rw [hf₁] at h1
    have h0 := hsign_ge x₀ y₀; rw [hf₀] at h0
    have hbs1 : (boolSign true : ℝ) = -1 := by simp [boolSign]
    have hbs0 : (boolSign false : ℝ) = 1 := by simp [boolSign]
    rw [hbs1] at h1; rw [hbs0] at h0
    have hb1 := abs_le.mp (hsum_le x₁ y₁); have hb0 := abs_le.mp (hsum_le x₀ y₀)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hpt : ∀ x y, |M x y| ≤
      -(c₀ : ℝ) * M x y +
      ∑ i : Fin s, (C.weights i : ℝ) * (M x y * (boolSign ((C.gates i).eval x y) : ℝ)) := fun x y => by
    have hmul := mul_le_mul_of_nonneg_left (hsign_ge x y) (abs_nonneg (M x y))
    have hrew : |M x y| * -(boolSign (C.eval x y) : ℝ) = -M x y := by
      rw [hM_abs x y]
      have hsq : (boolSign (C.eval x y) : ℝ) * (boolSign (C.eval x y) : ℝ) = 1 := by
        cases C.eval x y <;> simp [boolSign]
      linear_combination -M x y * hsq
    calc |M x y| = |M x y| * 1 := (mul_one _).symm
      _ ≤ |M x y| * (-(boolSign (C.eval x y) : ℝ) *
            ((c₀ : ℝ) - ∑ i : Fin s, (C.weights i : ℝ) * (boolSign ((C.gates i).eval x y) : ℝ))) := hmul
      _ = (-M x y) * ((c₀ : ℝ) - ∑ i : Fin s, (C.weights i : ℝ) * (boolSign ((C.gates i).eval x y) : ℝ)) := by
          rw [← mul_assoc, hrew]
      _ = -(c₀ : ℝ) * M x y +
          ∑ i : Fin s, (C.weights i : ℝ) * (M x y * (boolSign ((C.gates i).eval x y) : ℝ)) := by
          rw [mul_sub, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
          refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun i _ => by ring)
  calc ∑ x : X, ∑ y : Y, |M x y|
      ≤ ∑ x : X, ∑ y : Y, (-(c₀ : ℝ) * M x y +
          ∑ i : Fin s, (C.weights i : ℝ) * (M x y * (boolSign ((C.gates i).eval x y) : ℝ))) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpt x y
    _ = -(c₀ : ℝ) * (∑ x : X, ∑ y : Y, M x y) +
        ∑ i : Fin s, (C.weights i : ℝ) *
          (∑ x : X, ∑ y : Y, M x y * (boolSign ((C.gates i).eval x y) : ℝ)) := by
        have hstep : ∀ x : X,
            (∑ y : Y, (-(c₀ : ℝ) * M x y +
              ∑ i : Fin s, (C.weights i : ℝ) * (M x y * (boolSign ((C.gates i).eval x y) : ℝ)))) =
            -(c₀ : ℝ) * (∑ y : Y, M x y) +
            ∑ i : Fin s, (C.weights i : ℝ) * (∑ y : Y, M x y * (boolSign ((C.gates i).eval x y) : ℝ)) := fun x => by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
          congr 1; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    _ ≤ |(c₀ : ℝ)| * |∑ x : X, ∑ y : Y, M x y| +
        ∑ i : Fin s, |(C.weights i : ℝ)| *
          |∑ x : X, ∑ y : Y, M x y * (boolSign ((C.gates i).eval x y) : ℝ)| := by
        have h1 : -(c₀ : ℝ) * (∑ x : X, ∑ y : Y, M x y) ≤ |(c₀ : ℝ)| * |∑ x : X, ∑ y : Y, M x y| := by
          calc _ ≤ |-(c₀ : ℝ) * (∑ x : X, ∑ y : Y, M x y)| := le_abs_self _
            _ = |(c₀ : ℝ)| * |∑ x : X, ∑ y : Y, M x y| := by rw [abs_mul, abs_neg]
        have h2 : ∑ i : Fin s, (C.weights i : ℝ) *
            (∑ x : X, ∑ y : Y, M x y * (boolSign ((C.gates i).eval x y) : ℝ)) ≤
            ∑ i : Fin s, |(C.weights i : ℝ)| *
              |∑ x : X, ∑ y : Y, M x y * (boolSign ((C.gates i).eval x y) : ℝ)| :=
          Finset.sum_le_sum fun i _ =>
            (le_abs_self _).trans_eq (abs_mul _ _)
        linarith
    _ ≤ (C.weightSum : ℝ) * |∑ x : X, ∑ y : Y, M x y| +
        ∑ i : Fin s, |(C.weights i : ℝ)| *
          (stairConst (Fintype.card Y) * B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) := by
        have h1 := mul_le_mul_of_nonneg_right hc0_le (abs_nonneg (∑ x : X, ∑ y : Y, M x y))
        have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
          mul_le_mul_of_nonneg_left (separableLTF_corr_le_trig_right hB (C.gates i)) (abs_nonneg (C.weights i : ℝ))
        exact add_le_add h1 h2
    _ = (C.weightSum : ℝ) * (|∑ x : X, ∑ y : Y, M x y| +
          stairConst (Fintype.card Y) * B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) := by
        rw [← Finset.sum_mul, hW_abs]; ring

/-- Kernel-certified Muroga weight-bound thresholds for Track 6:
`M(15) < 5,200,000` (certifying `THR_s ∘ THR ≥ 16` under `G4` ONLY!) and
`M(16) < 7,750,000` (certifying **`THR_s ∘ THR ≥ 17`** under `G4 + E1`!). -/
theorem murogaWeightBound_track6_certs :
    murogaWeightBound 15 < 5200000 ∧
    murogaWeightBound 16 < 7750000 := by
  refine ⟨?_, ?_⟩
  · exact lt_of_le_of_lt (murogaWeightBound_le_of_pow_lt (K := 131072) (B := 1966080) (by norm_num) (by norm_num)) (by norm_num)
  · exact lt_of_le_of_lt (murogaWeightBound_le_of_pow_lt (K := 438871) (B := 7021936) (by norm_num) (by norm_num)) (by norm_num)

end Section1AnalyticBoundaryAndTools

/-! ## Section 2: Paired-Sine Witness `T_E = s_n ⊗ s_p`, Symbolic `|T|` Minorant `L_{M₀}`, & Variance Dominance -/

section Section2PairedSineWitnessAndMinorant

/-- Single-modulus anti-aliased sine mask `s_q(t) = -sin(2π ((q - 1) / 2) t / q)` on `ZMod q`.
For odd `q ≥ 3` and `1 ≤ t < q`, equals `(-1)^t sin(π t / q)` with exact Fourier `L¹` norm `1`. -/
noncomputable def sineMask (q : ℕ) (t : ZMod q) : ℝ :=
  -Real.sin (2 * Real.pi * (((q - 1) / 2 : ℕ) : ℝ) * (t.val : ℝ) / (q : ℝ))

/-- Single-modulus cosine mask `c_q(t) = cos(2π ((q - 1) / 2) t / q)` on `ZMod q` (for `g_min`). -/
noncomputable def cosineMask (q : ℕ) (t : ZMod q) : ℝ :=
  Real.cos (2 * Real.pi * (((q - 1) / 2 : ℕ) : ℝ) * (t.val : ℝ) / (q : ℝ))

/-- Half-frequency `α_* = (q - 1) / 2` in `ZMod q`. -/
def halfFreq (q : ℕ) : ZMod q := (((q - 1) / 2 : ℕ) : ZMod q)

lemma halfFreq_ne_zero {q : ℕ} (hq3 : 3 ≤ q) : halfFreq q ≠ 0 := by
  unfold halfFreq
  intro h0
  have hdvd : q ∣ (q - 1) / 2 := (ZMod.natCast_eq_zero_iff ((q - 1) / 2) q).mp h0
  have hpos : 0 < (q - 1) / 2 := by omega
  have hle : q ≤ (q - 1) / 2 := Nat.le_of_dvd hpos hdvd
  omega

/-- Exact complex-exponential decomposition of `sineMask q t` (showing `‖s_q‖_A = 1` with zero DC mode!):
`s_q(t) = (I / 2) e_q(α_* t) + (-I / 2) e_q(-α_* t)`. -/
theorem sineMask_eq_exp {q : ℕ} [NeZero q] (t : ZMod q) :
    ((sineMask q t : ℝ) : ℂ) =
      (Complex.I / 2) * (ZMod.stdAddChar (halfFreq q * t) : ℂ) +
      (-(Complex.I / 2)) * (ZMod.stdAddChar (-(halfFreq q) * t) : ℂ) := by
  set θ : ℝ := 2 * Real.pi * (((q - 1) / 2 : ℕ) : ℝ) * (t.val : ℝ) / (q : ℝ)
  have hpos_ch : (ZMod.stdAddChar (halfFreq q * t) : ℂ) = Complex.exp ((θ : ℂ) * Complex.I) := by
    have hnat : halfFreq q * t = ((((q - 1) / 2) * t.val : ℕ) : ZMod q) := by
      unfold halfFreq; rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    rw [hnat, local_stdAddChar_natCast_eq_exp]
    congr 1; dsimp only [θ]; push_cast; ring
  have hneg_ch : (ZMod.stdAddChar (-(halfFreq q) * t) : ℂ) = Complex.exp ((-(θ : ℝ) : ℂ) * Complex.I) := by
    have hstar : (ZMod.stdAddChar (-(halfFreq q) * t) : ℂ) = starRingEnd ℂ (ZMod.stdAddChar (halfFreq q * t) : ℂ) := by
      rw [local_star_stdAddChar]; congr 1; ring
    rw [hstar, hpos_ch, ← Complex.exp_conj]
    congr 1; simp
  rw [hpos_ch, hneg_ch, Complex.exp_mul_I, Complex.exp_mul_I]
  simp only [Complex.cos_neg, Complex.sin_neg]
  unfold sineMask; dsimp only [θ]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hcos : Complex.cos (θ : ℂ) = ((Real.cos θ : ℝ) : ℂ) := (Complex.ofReal_cos θ).symm
  have hsin : Complex.sin (θ : ℂ) = ((Real.sin θ : ℝ) : ℂ) := (Complex.ofReal_sin θ).symm
  rw [Complex.ofReal_neg, hcos, hsin]
  linear_combination (-(Real.sin θ : ℂ)) * hI2

/-- Exact complex-exponential decomposition of `cosineMask q t` (`‖c_q‖_A = 1`, zero DC mode). -/
theorem cosineMask_eq_exp {q : ℕ} [NeZero q] (t : ZMod q) :
    ((cosineMask q t : ℝ) : ℂ) =
      (1 / 2 : ℂ) * (ZMod.stdAddChar (halfFreq q * t) : ℂ) +
      (1 / 2 : ℂ) * (ZMod.stdAddChar (-(halfFreq q) * t) : ℂ) := by
  set θ : ℝ := 2 * Real.pi * (((q - 1) / 2 : ℕ) : ℝ) * (t.val : ℝ) / (q : ℝ)
  have hpos_ch : (ZMod.stdAddChar (halfFreq q * t) : ℂ) = Complex.exp ((θ : ℂ) * Complex.I) := by
    have hnat : halfFreq q * t = ((((q - 1) / 2) * t.val : ℕ) : ZMod q) := by
      unfold halfFreq; rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    rw [hnat, local_stdAddChar_natCast_eq_exp]
    congr 1; dsimp only [θ]; push_cast; ring
  have hneg_ch : (ZMod.stdAddChar (-(halfFreq q) * t) : ℂ) = Complex.exp ((-(θ : ℝ) : ℂ) * Complex.I) := by
    have hstar : (ZMod.stdAddChar (-(halfFreq q) * t) : ℂ) = starRingEnd ℂ (ZMod.stdAddChar (halfFreq q * t) : ℂ) := by
      rw [local_star_stdAddChar]; congr 1; ring
    rw [hstar, hpos_ch, ← Complex.exp_conj]
    congr 1; simp
  rw [hpos_ch, hneg_ch, Complex.exp_mul_I, Complex.exp_mul_I]
  simp only [Complex.cos_neg, Complex.sin_neg]
  unfold cosineMask; dsimp only [θ]
  have hcos : Complex.cos (θ : ℂ) = ((Real.cos θ : ℝ) : ℂ) := (Complex.ofReal_cos θ).symm
  rw [hcos]; ring

/-- `sineMask q` is odd (`s_q(-t) = -s_q(t)`) and vanishes at `0`. -/
theorem sineMask_zero {q : ℕ} [NeZero q] : sineMask q 0 = 0 := by
  unfold sineMask; simp

theorem sineMask_neg {q : ℕ} [NeZero q] (t : ZMod q) : sineMask q (-t) = -sineMask q t := by
  have hC : ((sineMask q (-t) : ℝ) : ℂ) = ((-sineMask q t : ℝ) : ℂ) := by
    rw [Complex.ofReal_neg, sineMask_eq_exp (-t), sineMask_eq_exp t]
    have h1 : halfFreq q * -t = -(halfFreq q) * t := by ring
    have h2 : -(halfFreq q) * -t = halfFreq q * t := by ring
    rw [h1, h2]; ring
  exact Complex.ofReal_injective hC

/-- `cosineMask q` is even (`c_q(-t) = c_q(t)`). -/
theorem cosineMask_neg {q : ℕ} [NeZero q] (t : ZMod q) : cosineMask q (-t) = cosineMask q t := by
  have hC : ((cosineMask q (-t) : ℝ) : ℂ) = ((cosineMask q t : ℝ) : ℂ) := by
    rw [cosineMask_eq_exp (-t), cosineMask_eq_exp t]
    have h1 : halfFreq q * -t = -(halfFreq q) * t := by ring
    have h2 : -(halfFreq q) * -t = halfFreq q * t := by ring
    rw [h1, h2]; ring
  exact Complex.ofReal_injective hC

/-- Exact cosine-harmonic complex exponential expansion:
`cos(2π m t / q) = (1 / 2) e_q(m t) + (1 / 2) e_q(-m t)`. -/
theorem cos_two_pi_mul_eq_exp {q : ℕ} [NeZero q] (m : ℕ) (t : ZMod q) :
    ((Real.cos (2 * Real.pi * (m : ℝ) * (t.val : ℝ) / (q : ℝ)) : ℝ) : ℂ) =
      (1 / 2 : ℂ) * (ZMod.stdAddChar ((m : ZMod q) * t) : ℂ) +
      (1 / 2 : ℂ) * (ZMod.stdAddChar (-(m : ZMod q) * t) : ℂ) := by
  set θ : ℝ := 2 * Real.pi * (m : ℝ) * (t.val : ℝ) / (q : ℝ)
  have hpos_ch : (ZMod.stdAddChar ((m : ZMod q) * t) : ℂ) = Complex.exp ((θ : ℂ) * Complex.I) := by
    have hnat : (m : ZMod q) * t = ((m * t.val : ℕ) : ZMod q) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    rw [hnat, local_stdAddChar_natCast_eq_exp]
    congr 1; dsimp only [θ]; push_cast; ring
  have hneg_ch : (ZMod.stdAddChar (-(m : ZMod q) * t) : ℂ) = Complex.exp ((-(θ : ℝ) : ℂ) * Complex.I) := by
    have hstar : (ZMod.stdAddChar (-(m : ZMod q) * t) : ℂ) = starRingEnd ℂ (ZMod.stdAddChar ((m : ZMod q) * t) : ℂ) := by
      rw [local_star_stdAddChar]; congr 1; ring
    rw [hstar, hpos_ch, ← Complex.exp_conj]; congr 1; simp
  rw [hpos_ch, hneg_ch, Complex.exp_mul_I, Complex.exp_mul_I]
  simp only [Complex.cos_neg, Complex.sin_neg]
  have hcos : Complex.cos (θ : ℂ) = ((Real.cos θ : ℝ) : ℂ) := (Complex.ofReal_cos θ).symm
  rw [hcos]; ring

/-- Symbolic truncated `|sin θ|` Fourier mean `c(M₀) := (2 / π) * (1 - 1 / (2 M₀ + 1))`. -/
noncomputable def absSinMean (M₀ : ℕ) : ℝ :=
  (2 / Real.pi) * (1 - 1 / (2 * (M₀ : ℝ) + 1))

/-- Symbolic truncated `|sin θ|` cosine oscillation `A_{M₀}(θ) := (4 / π) ∑_{m=1}^{M₀} cos(2 m θ) / (4 m² - 1)`. -/
noncomputable def absSinOsc (M₀ : ℕ) (θ : ℝ) : ℝ :=
  (4 / Real.pi) * ∑ m ∈ Finset.Icc 1 M₀, Real.cos (2 * (m : ℝ) * θ) / (4 * (m : ℝ) ^ 2 - 1)

/-- Symbolic truncated `|sin θ|` minorant `L_{M₀}(θ) := c(M₀) - A_{M₀}(θ)`. -/
noncomputable def absSinMinorant (M₀ : ℕ) (θ : ℝ) : ℝ :=
  absSinMean M₀ - absSinOsc M₀ θ

/-- Symbolic truncated `|cos θ|` cosine oscillation `A_{M₀}^{cos}(θ) := (4 / π) ∑_{m=1}^{M₀} (-1)^m cos(2 m θ) / (4 m² - 1)`. -/
noncomputable def absCosOsc (M₀ : ℕ) (θ : ℝ) : ℝ :=
  (4 / Real.pi) * ∑ m ∈ Finset.Icc 1 M₀, ((-1 : ℝ) ^ m) * Real.cos (2 * (m : ℝ) * θ) / (4 * (m : ℝ) ^ 2 - 1)

/-- Symbolic truncated `|cos θ|` minorant `L_{M₀}^{cos}(θ) := c(M₀) - A_{M₀}^{cos}(θ)`. -/
noncomputable def absCosMinorant (M₀ : ℕ) (θ : ℝ) : ℝ :=
  absSinMean M₀ - absCosOsc M₀ θ

/-- Exact identity `c(M₀) = (4 / π) ∑_{m=1}^{M₀} 1 / (4 m² - 1)` for EVERY `M₀ : ℕ`. -/
theorem absSinMean_eq_sum (M₀ : ℕ) :
    absSinMean M₀ = (4 / Real.pi) * ∑ m ∈ Finset.Icc 1 M₀, (1 : ℝ) / (4 * (m : ℝ) ^ 2 - 1) := by
  have h := sum_four_div_four_sq_sub_one M₀
  have hrew : (4 / Real.pi) * ∑ m ∈ Finset.Icc 1 M₀, (1 : ℝ) / (4 * (m : ℝ) ^ 2 - 1) =
      (1 / Real.pi) * ∑ m ∈ Finset.Icc 1 M₀, (4 : ℝ) / (4 * (m : ℝ) ^ 2 - 1) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [hrew, h]; unfold absSinMean; ring

lemma absSinMean_nonneg (M₀ : ℕ) : 0 ≤ absSinMean M₀ := by
  rw [absSinMean_eq_sum]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun m hm => ?_)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hm).1
  have hden : 0 < 4 * (m : ℝ) ^ 2 - 1 := by nlinarith
  positivity

/-- `[ADVANCE]` Pointwise nonnegativity and `|sin θ|`-minorant theorem for EVERY `M₀ : ℕ` and EVERY `θ : ℝ`:
`0 ≤ L_{M₀}(θ) ≤ |sin θ| ≤ 1`! -/
theorem absSinMinorant_bounds (M₀ : ℕ) (θ : ℝ) :
    0 ≤ absSinMinorant M₀ θ ∧ absSinMinorant M₀ θ ≤ |Real.sin θ| ∧ absSinMinorant M₀ θ ≤ 1 := by
  have hnn : 0 ≤ absSinMinorant M₀ θ := by
    unfold absSinMinorant absSinOsc
    rw [absSinMean_eq_sum, ← mul_sub, ← Finset.sum_sub_distrib]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun m hm => ?_)
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hm).1
    have hden : 0 < 4 * (m : ℝ) ^ 2 - 1 := by nlinarith
    have hcos : Real.cos (2 * (m : ℝ) * θ) ≤ 1 := Real.cos_le_one _
    rw [← sub_div]; exact div_nonneg (by linarith) hden.le
  have hle : absSinMinorant M₀ θ ≤ |Real.sin θ| := by
    have h := (abs_le.mp (abs_sin_fourier_trunc_le θ M₀)).1
    unfold absSinMinorant absSinMean absSinOsc
    have hring : (2 / Real.pi) * (1 - 1 / (2 * (M₀ : ℝ) + 1)) =
        2 / Real.pi - (2 / Real.pi) / (2 * (M₀ : ℝ) + 1) := by ring
    linarith
  exact ⟨hnn, hle, hle.trans (Real.abs_sin_le_one θ)⟩

/-- `[ADVANCE]` Pointwise nonnegativity and `|cos θ|`-minorant theorem for EVERY `M₀ : ℕ` and EVERY `θ : ℝ`:
`0 ≤ L_{M₀}^{cos}(θ) ≤ |cos θ| ≤ 1`! -/
theorem absCosMinorant_bounds (M₀ : ℕ) (θ : ℝ) :
    0 ≤ absCosMinorant M₀ θ ∧ absCosMinorant M₀ θ ≤ |Real.cos θ| ∧ absCosMinorant M₀ θ ≤ 1 := by
  have hnn : 0 ≤ absCosMinorant M₀ θ := by
    unfold absCosMinorant absCosOsc
    rw [absSinMean_eq_sum, ← mul_sub, ← Finset.sum_sub_distrib]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun m hm => ?_)
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hm).1
    have hden : 0 < 4 * (m : ℝ) ^ 2 - 1 := by nlinarith
    have hprod : ((-1 : ℝ) ^ m) * Real.cos (2 * (m : ℝ) * θ) ≤ 1 := by
      have habs : |((-1 : ℝ) ^ m) * Real.cos (2 * (m : ℝ) * θ)| ≤ 1 := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact Real.abs_cos_le_one _
      exact (abs_le.mp habs).2
    rw [← sub_div]; exact div_nonneg (by linarith) hden.le
  have hle : absCosMinorant M₀ θ ≤ |Real.cos θ| := by
    have h := (abs_le.mp (abs_cos_fourier_trunc_le θ M₀)).1
    unfold absCosMinorant absSinMean absCosOsc
    have hring : (2 / Real.pi) * (1 - 1 / (2 * (M₀ : ℝ) + 1)) =
        2 / Real.pi - (2 / Real.pi) / (2 * (M₀ : ℝ) + 1) := by ring
    linarith
  exact ⟨hnn, hle, hle.trans (Real.abs_cos_le_one θ)⟩

/-- Evenness of `absSinOsc` and `absCosOsc` modulo `π` (`π * (-t).val / q` gives the exact same cosines!). -/
private lemma cos_two_pi_neg_zmod {q : ℕ} [NeZero q] (m : ℕ) (t : ZMod q) :
    Real.cos (2 * Real.pi * (m : ℝ) * ((-t).val : ℝ) / (q : ℝ)) =
      Real.cos (2 * Real.pi * (m : ℝ) * (t.val : ℝ) / (q : ℝ)) := by
  have hC : ((Real.cos (2 * Real.pi * (m : ℝ) * ((-t).val : ℝ) / (q : ℝ)) : ℝ) : ℂ) =
      ((Real.cos (2 * Real.pi * (m : ℝ) * (t.val : ℝ) / (q : ℝ)) : ℝ) : ℂ) := by
    rw [cos_two_pi_mul_eq_exp m (-t), cos_two_pi_mul_eq_exp m t]
    have h1 : (m : ZMod q) * -t = -(m : ZMod q) * t := by ring
    have h2 : -(m : ZMod q) * -t = (m : ZMod q) * t := by ring
    rw [h1, h2]; ring
  exact Complex.ofReal_injective hC

private lemma absSinOsc_neg_zmod {q : ℕ} [NeZero q] (M₀ : ℕ) (t : ZMod q) :
    absSinOsc M₀ (Real.pi * ((-t).val : ℝ) / (q : ℝ)) =
      absSinOsc M₀ (Real.pi * (t.val : ℝ) / (q : ℝ)) := by
  unfold absSinOsc; congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  have h1 : 2 * (m : ℝ) * (Real.pi * ((-t).val : ℝ) / (q : ℝ)) =
      2 * Real.pi * (m : ℝ) * ((-t).val : ℝ) / (q : ℝ) := by ring
  have h2 : 2 * (m : ℝ) * (Real.pi * (t.val : ℝ) / (q : ℝ)) =
      2 * Real.pi * (m : ℝ) * (t.val : ℝ) / (q : ℝ) := by ring
  rw [h1, h2, cos_two_pi_neg_zmod]

private lemma absCosOsc_neg_zmod {q : ℕ} [NeZero q] (M₀ : ℕ) (t : ZMod q) :
    absCosOsc M₀ (Real.pi * ((-t).val : ℝ) / (q : ℝ)) =
      absCosOsc M₀ (Real.pi * (t.val : ℝ) / (q : ℝ)) := by
  unfold absCosOsc; congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  have h1 : 2 * (m : ℝ) * (Real.pi * ((-t).val : ℝ) / (q : ℝ)) =
      2 * Real.pi * (m : ℝ) * ((-t).val : ℝ) / (q : ℝ) := by ring
  have h2 : 2 * (m : ℝ) * (Real.pi * (t.val : ℝ) / (q : ℝ)) =
      2 * Real.pi * (m : ℝ) * (t.val : ℝ) / (q : ℝ) := by ring
  rw [h1, h2, cos_two_pi_neg_zmod]

/-- **Paired-Sine BIP-340 Even-`y` Witness `T_E(x) = s_n(k) s_p(y)`** (zero off valid curve points). -/
noncomputable def pairedSineVal {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (E : PrimeWeierstrassFixedGen p n) (x : ZMod p) : ℝ :=
  if E.isValidX x then sineMask n (E.kEven x : ZMod n) * sineMask p (E.ptY (E.kEven x)) else 0

/-- Centered square deviation `D_sq(x) = (-C_k - C_y + C_k C_y) / 4` on valid `x` (`0` off `V`). -/
noncomputable def pairedSineSqDev {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (E : PrimeWeierstrassFixedGen p n) (x : ZMod p) : ℝ :=
  if E.isValidX x then
    let ck := Real.cos (2 * Real.pi * ((E.kEven x : ZMod n).val : ℝ) / (n : ℝ))
    let cy := Real.cos (2 * Real.pi * ((E.ptY (E.kEven x)).val : ℝ) / (p : ℝ))
    (-ck - cy + ck * cy) / 4
  else 0

/-- Centered `|T|` minorant residual `D_{M₀}(x) = -c A_k - c A_y + A_k A_y` on valid `x` (`0` off `V`). -/
noncomputable def pairedAbsDev {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (E : PrimeWeierstrassFixedGen p n) (M₀ : ℕ) (x : ZMod p) : ℝ :=
  if E.isValidX x then
    let ak := absSinOsc M₀ (Real.pi * ((E.kEven x : ZMod n).val : ℝ) / (n : ℝ))
    let ay := absSinOsc M₀ (Real.pi * ((E.ptY (E.kEven x)).val : ℝ) / (p : ℝ))
    (-(absSinMean M₀)) * ak - (absSinMean M₀) * ay + ak * ay
  else 0

/-- **Single-Cosine `g_min` (`xOnlyLsb`) Witness `T_min(x) = c_n(k)`** (zero off valid curve points). -/
noncomputable def singleCosineVal {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (E : PrimeWeierstrassFixedGen p n) (x : ZMod p) : ℝ :=
  if E.isValidX x then cosineMask n (E.kHalf x : ZMod n) else 0

/-- Centered square deviation for `T_min`: `D_min_sq(x) = (1 / 2) cos(2π k / n)` on `V` (`0` off `V`). -/
noncomputable def singleCosineSqDev {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (E : PrimeWeierstrassFixedGen p n) (x : ZMod p) : ℝ :=
  if E.isValidX x then
    (1 / 2 : ℝ) * Real.cos (2 * Real.pi * ((E.kHalf x : ZMod n).val : ℝ) / (n : ℝ))
  else 0

/-- Centered `|T_min|` minorant residual `D_{min, M₀}(x) = -A_{M₀}^{cos}(π k / n)` on `V` (`0` off `V`). -/
noncomputable def singleCosineAbsDev {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (E : PrimeWeierstrassFixedGen p n) (M₀ : ℕ) (x : ZMod p) : ℝ :=
  if E.isValidX x then
    -(absCosOsc M₀ (Real.pi * ((E.kHalf x : ZMod n).val : ℝ) / (n : ℝ)))
  else 0

/-- Helper: every `k ∈ Icc 1 (n - 1)` lies in the 2-element fiber `{kHalf x, n - kHalf x}`. -/
private lemma ptX_preimage_eq_pair {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (E : PrimeWeierstrassFixedGen p n) (x : ZMod p) :
    (Finset.Icc 1 (n - 1)).filter (fun k => E.ptX k = x) =
      if E.isValidX x then {E.kHalf x, n - E.kHalf x} else ∅ := by
  have h2half : 2 * ((n - 1) / 2) = n - 1 := by rcases E.hn_odd with ⟨m, rfl⟩; omega
  split_ifs with hv
  · obtain ⟨hmem, hpt⟩ := E.kHalf_mem_and_ptX hv
    have hmem' := Finset.mem_Icc.mp hmem
    have hfull : E.kHalf x ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨hmem'.1, by omega⟩
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hk1, hkn⟩, hx⟩
      by_cases hle : k ≤ (n - 1) / 2
      · left; exact E.x_inj_half (Finset.mem_Icc.mpr ⟨hk1, hle⟩) hmem (hx.trans hpt.symm)
      · right
        have hnk_half : n - k ∈ Finset.Icc 1 ((n - 1) / 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hnk_pt : E.ptX (n - k) = x := by rw [E.neg_sym_x k (Finset.mem_Icc.mpr ⟨hk1, hkn⟩), hx]
        have heq := E.x_inj_half hnk_half hmem (hnk_pt.trans hpt.symm); omega
    · rintro (rfl | rfl)
      · exact ⟨⟨hmem'.1, by omega⟩, hpt⟩
      · exact ⟨⟨by omega, by omega⟩, by rw [E.neg_sym_x _ hfull, hpt]⟩
  · ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and]
    intro ⟨hk1, hkn⟩ hx
    by_cases hle : k ≤ (n - 1) / 2
    · exact hv ((E.isValidX_iff_exists_kHalf x).mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hle⟩, hx⟩)
    · exact hv ((E.isValidX_iff_exists_kHalf x).mpr
        ⟨n - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by rw [E.neg_sym_x k (Finset.mem_Icc.mpr ⟨hk1, hkn⟩), hx]⟩)

/-- Helper: exact `kEven` membership in `{kHalf x, n - kHalf x}`. -/
private lemma kEven_pair_eq {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (E : PrimeWeierstrassFixedGen p n) {x : ZMod p} (hv : E.isValidX x) :
    ({E.kHalf x, n - E.kHalf x} : Finset ℕ) = {E.kEven x, n - E.kEven x} := by
  obtain ⟨hmem, _⟩ := E.kHalf_mem_and_ptX hv
  have hmem' := Finset.mem_Icc.mp hmem
  have hle : E.kHalf x ≤ n := by omega
  unfold PrimeWeierstrassFixedGen.kEven
  simp only [hv, ↓reduceIte]
  split_ifs
  · rfl
  · rw [Nat.sub_sub_self hle, Finset.pair_comm]

/-- Helper: opposite-lift negation `((n - k : ℕ) : ZMod n) = -(k : ZMod n)` for `k ≤ n`. -/
private lemma zmod_natCast_sub_eq_neg {n k : ℕ} (hk : k ≤ n) :
    ((n - k : ℕ) : ZMod n) = -((k : ℕ) : ZMod n) := by
  rw [Nat.cast_sub hk, ZMod.natCast_self, zero_sub]

/-- `[ADVANCE]` Exact 2-lift invariance & BIP-340 sign-agreement identities for `pairedSineVal`,
`pairedSineSqDev`, `pairedAbsDev`, and `singleCosineVal` on every valid `x : ZMod p`. -/
theorem pairedSine_two_lifts_exact {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (E : PrimeWeierstrassFixedGen p n) (M₀ : ℕ) {x : ZMod p} (hv : E.isValidX x) :
    E.kHalf x ≠ n - E.kHalf x ∧
    (∀ k ∈ ({E.kHalf x, n - E.kHalf x} : Finset ℕ),
      sineMask n (k : ZMod n) * sineMask p (E.ptY k) = pairedSineVal E x ∧
      ((-Real.cos (2 * Real.pi * ((k : ZMod n).val : ℝ) / (n : ℝ)) -
        Real.cos (2 * Real.pi * ((E.ptY k).val : ℝ) / (p : ℝ)) +
        Real.cos (2 * Real.pi * ((k : ZMod n).val : ℝ) / (n : ℝ)) *
        Real.cos (2 * Real.pi * ((E.ptY k).val : ℝ) / (p : ℝ))) / 4) = pairedSineSqDev E x ∧
      (-(absSinMean M₀) * absSinOsc M₀ (Real.pi * ((k : ZMod n).val : ℝ) / (n : ℝ)) -
       (absSinMean M₀) * absSinOsc M₀ (Real.pi * ((E.ptY k).val : ℝ) / (p : ℝ)) +
       absSinOsc M₀ (Real.pi * ((k : ZMod n).val : ℝ) / (n : ℝ)) *
       absSinOsc M₀ (Real.pi * ((E.ptY k).val : ℝ) / (p : ℝ))) = pairedAbsDev E M₀ x ∧
      cosineMask n (k : ZMod n) = singleCosineVal E x ∧
      (1 / 2 : ℝ) * Real.cos (2 * Real.pi * ((k : ZMod n).val : ℝ) / (n : ℝ)) = singleCosineSqDev E x ∧
      -(absCosOsc M₀ (Real.pi * ((k : ZMod n).val : ℝ) / (n : ℝ))) = singleCosineAbsDev E M₀ x) := by
  have h2half : 2 * ((n - 1) / 2) = n - 1 := by rcases E.hn_odd with ⟨m, rfl⟩; omega
  obtain ⟨hmem, _⟩ := E.kHalf_mem_and_ptX hv
  have hmem' := Finset.mem_Icc.mp hmem
  have hne : E.kHalf x ≠ n - E.kHalf x := by omega
  have hfull_h : E.kHalf x ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨hmem'.1, by omega⟩
  obtain ⟨hke_mem, _, _, _⟩ := E.kEven_props hv
  have hke_le : E.kEven x ≤ n := by have := (Finset.mem_Icc.mp hke_mem).2; omega
  have hkh_le : E.kHalf x ≤ n := by omega
  refine ⟨hne, fun k hk => ?_⟩
  have hk_ev : k = E.kEven x ∨ k = n - E.kEven x := by
    rw [kEven_pair_eq E hv] at hk; simpa using hk
  have hk_h : k = E.kHalf x ∨ k = n - E.kHalf x := by simpa using hk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold pairedSineVal; simp only [hv, ↓reduceIte]
    rcases hk_ev with rfl | rfl
    · rfl
    · rw [zmod_natCast_sub_eq_neg hke_le, E.neg_sym_y _ hke_mem, sineMask_neg, sineMask_neg]; ring
  · unfold pairedSineSqDev; simp only [hv, ↓reduceIte]
    rcases hk_ev with rfl | rfl
    · rfl
    · rw [zmod_natCast_sub_eq_neg hke_le, E.neg_sym_y _ hke_mem]
      have hc1 := cos_two_pi_neg_zmod (q := n) 1 (E.kEven x : ZMod n)
      have hc2 := cos_two_pi_neg_zmod (q := p) 1 (E.ptY (E.kEven x))
      simp only [Nat.cast_one, mul_one] at hc1 hc2
      rw [hc1, hc2]
  · unfold pairedAbsDev; simp only [hv, ↓reduceIte]
    rcases hk_ev with rfl | rfl
    · rfl
    · rw [zmod_natCast_sub_eq_neg hke_le, E.neg_sym_y _ hke_mem, absSinOsc_neg_zmod, absSinOsc_neg_zmod]
  · unfold singleCosineVal; simp only [hv, ↓reduceIte]
    rcases hk_h with rfl | rfl
    · rfl
    · rw [zmod_natCast_sub_eq_neg hkh_le, cosineMask_neg]
  · unfold singleCosineSqDev; simp only [hv, ↓reduceIte]
    rcases hk_h with rfl | rfl
    · rfl
    · rw [zmod_natCast_sub_eq_neg hkh_le]
      have hc1 := cos_two_pi_neg_zmod (q := n) 1 (E.kHalf x : ZMod n)
      simp only [Nat.cast_one, mul_one] at hc1
      rw [hc1]
  · unfold singleCosineAbsDev; simp only [hv, ↓reduceIte]
    rcases hk_h with rfl | rfl
    · rfl
    · rw [zmod_natCast_sub_eq_neg hkh_le, absCosOsc_neg_zmod]

/-- Exact sign-agreement, square identity, `|T|` minorant, and 1-line variance dominance for `pairedSineVal`! -/
theorem pairedSine_pointwise_identities {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (E : PrimeWeierstrassFixedGen p n) (M₀ : ℕ) (x : ZMod p) :
    (0 ≤ pairedSineVal E x * (boolSign (E.yEvenLsb x) : ℝ)) ∧
    (|pairedSineVal E x| ≤ if E.isValidX x then 1 else 0) ∧
    (pairedSineVal E x ^ 2 = (if E.isValidX x then (1 / 4 : ℝ) else 0) + pairedSineSqDev E x) ∧
    ((absSinMean M₀ ^ 2 / 2) + (absSinMean M₀ ^ 2 / 2) * (quadraticChar (ZMod p) (x ^ 3 + E.a_c * x + E.b_c) : ℝ) +
      pairedAbsDev E M₀ x ≤ |pairedSineVal E x|) ∧
    (pairedAbsDev E M₀ x ^ 2 ≤
      (1 / 4 - absSinMean M₀ ^ 4) * (if E.isValidX x then (1 : ℝ) else 0) +
      pairedSineSqDev E x - 2 * absSinMean M₀ ^ 2 * pairedAbsDev E M₀ x) ∧
    (pairedAbsDev E M₀ x ^ 2 ≤
      (1 - absSinMean M₀ ^ 2) ^ 2 * (if E.isValidX x then (1 : ℝ) else 0)) := by
  by_cases hv : E.isValidX x
  · obtain ⟨hke_mem, _, hye_ev, _⟩ := E.kEven_props hv
    have hke_icc := Finset.mem_Icc.mp hke_mem
    have hke_lt : E.kEven x < n := by omega
    have hke_val : ((E.kEven x : ZMod n)).val = E.kEven x := ZMod.val_natCast_of_lt hke_lt
    have hy_ne : E.ptY (E.kEven x) ≠ 0 := E.y_ne_zero _ hke_mem
    have hy_pos : 1 ≤ (E.ptY (E.kEven x)).val := ZMod.val_pos.mpr hy_ne
    have hy_lt : (E.ptY (E.kEven x)).val < p := (E.ptY (E.kEven x)).val_lt
    obtain ⟨hsk, hsk_pos⟩ := fixed_gen_sin_sign_eq_lsb E.hn_odd hke_icc.1 hke_lt
    obtain ⟨hsy, hsy_pos⟩ := fixed_gen_sin_sign_eq_lsb E.hp_odd hy_pos hy_lt
    have hT_eq : pairedSineVal E x =
        ((-1 : ℝ) ^ (E.kEven x)) * (Real.sin (Real.pi * (E.kEven x : ℝ) / (n : ℝ)) *
          Real.sin (Real.pi * ((E.ptY (E.kEven x)).val : ℝ) / (p : ℝ))) := by
      unfold pairedSineVal sineMask
      simp only [hv, ↓reduceIte, hke_val]
      rw [hsk, hsy, Even.neg_one_pow (Nat.even_iff.mpr hye_ev)]; ring
    have hsign_eq : (boolSign (E.yEvenLsb x) : ℝ) = (-1 : ℝ) ^ (E.kEven x) := by
      unfold PrimeWeierstrassFixedGen.yEvenLsb boolSign
      rcases Nat.mod_two_eq_zero_or_one (E.kEven x) with h0 | h1
      · simp only [h0, Nat.zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte, Int.cast_one]
        exact (Even.neg_one_pow (Nat.even_iff.mpr h0)).symm
      · simp only [h1, decide_true, ↓reduceIte, Int.cast_neg, Int.cast_one]
        exact (Odd.neg_one_pow (Nat.odd_iff.mpr h1)).symm
    have hneg1_sq : ((-1 : ℝ) ^ (E.kEven x)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hTabs : |pairedSineVal E x| =
        Real.sin (Real.pi * (E.kEven x : ℝ) / (n : ℝ)) *
        Real.sin (Real.pi * ((E.ptY (E.kEven x)).val : ℝ) / (p : ℝ)) := by
      rw [hT_eq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (mul_pos hsk_pos hsy_pos)]
    set θk : ℝ := Real.pi * ((E.kEven x : ZMod n).val : ℝ) / (n : ℝ)
    set θy : ℝ := Real.pi * ((E.ptY (E.kEven x)).val : ℝ) / (p : ℝ)
    have hTabs_θ : |pairedSineVal E x| = |Real.sin θk| * |Real.sin θy| := by
      dsimp only [θk, θy]; rw [hke_val, hTabs, abs_of_pos hsk_pos, abs_of_pos hsy_pos]
    have hTsq : pairedSineVal E x ^ 2 = (1 / 4 : ℝ) + pairedSineSqDev E x := by
      rw [← sq_abs, hTabs, mul_pow]
      have h1 : Real.sin (Real.pi * (E.kEven x : ℝ) / (n : ℝ)) ^ 2 =
          (1 - Real.cos (2 * Real.pi * (E.kEven x : ℝ) / (n : ℝ))) / 2 := by
        have := Real.cos_two_mul (Real.pi * (E.kEven x : ℝ) / (n : ℝ))
        have hsc := Real.sin_sq_add_cos_sq (Real.pi * (E.kEven x : ℝ) / (n : ℝ))
        have ha : 2 * (Real.pi * (E.kEven x : ℝ) / (n : ℝ)) = 2 * Real.pi * (E.kEven x : ℝ) / (n : ℝ) := by ring
        rw [ha] at this; linarith
      have h2 : Real.sin (Real.pi * ((E.ptY (E.kEven x)).val : ℝ) / (p : ℝ)) ^ 2 =
          (1 - Real.cos (2 * Real.pi * ((E.ptY (E.kEven x)).val : ℝ) / (p : ℝ))) / 2 := by
        have := Real.cos_two_mul (Real.pi * ((E.ptY (E.kEven x)).val : ℝ) / (p : ℝ))
        have hsc := Real.sin_sq_add_cos_sq (Real.pi * ((E.ptY (E.kEven x)).val : ℝ) / (p : ℝ))
        have ha : 2 * (Real.pi * ((E.ptY (E.kEven x)).val : ℝ) / (p : ℝ)) =
            2 * Real.pi * ((E.ptY (E.kEven x)).val : ℝ) / (p : ℝ) := by ring
        rw [ha] at this; linarith
      unfold pairedSineSqDev; simp only [hv, ↓reduceIte, hke_val]
      rw [h1, h2]; ring
    obtain ⟨hLk_nn, hLk_le, hLk_1⟩ := absSinMinorant_bounds M₀ θk
    obtain ⟨hLy_nn, hLy_le, hLy_1⟩ := absSinMinorant_bounds M₀ θy
    set L : ℝ := absSinMinorant M₀ θk * absSinMinorant M₀ θy
    have hL_nn : 0 ≤ L := mul_nonneg hLk_nn hLy_nn
    have hL_le_T : L ≤ |pairedSineVal E x| := by
      rw [hTabs_θ]; exact mul_le_mul hLk_le hLy_le hLy_nn (abs_nonneg _)
    have hL_le_1 : L ≤ 1 := (mul_le_mul hLk_1 hLy_1 hLy_nn zero_le_one).trans (by norm_num)
    have hD_eq : pairedAbsDev E M₀ x = L - absSinMean M₀ ^ 2 := by
      dsimp only [L]; unfold pairedAbsDev absSinMinorant; simp only [hv, ↓reduceIte]; dsimp only [θk, θy]; ring
    have hchi1 : (quadraticChar (ZMod p) (x ^ 3 + E.a_c * x + E.b_c) : ℝ) = 1 := by
      have : quadraticChar (ZMod p) (x ^ 3 + E.a_c * x + E.b_c) = 1 := hv
      exact_mod_cast this
    have hc_lt_half : absSinMean M₀ ^ 2 ≤ 1 / 2 := by
      have hpi : (3.14 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
      have hc_le : absSinMean M₀ ≤ 2 / Real.pi := by
        unfold absSinMean
        have hpos : 0 < 1 / (2 * (M₀ : ℝ) + 1) := by positivity
        have h2pi : 0 < 2 / Real.pi := by positivity
        nlinarith
      have h2pi_le : 2 / Real.pi ≤ 2 / 3.14 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi.le
      have hc_nn : 0 ≤ absSinMean M₀ := absSinMean_nonneg M₀
      nlinarith
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hT_eq, hsign_eq]
      have hrew : ((-1 : ℝ) ^ (E.kEven x)) * (Real.sin (Real.pi * (E.kEven x : ℝ) / (n : ℝ)) *
            Real.sin (Real.pi * ((E.ptY (E.kEven x)).val : ℝ) / (p : ℝ))) * ((-1 : ℝ) ^ (E.kEven x)) =
          ((-1 : ℝ) ^ (E.kEven x)) ^ 2 * (Real.sin (Real.pi * (E.kEven x : ℝ) / (n : ℝ)) *
            Real.sin (Real.pi * ((E.ptY (E.kEven x)).val : ℝ) / (p : ℝ))) := by ring
      rw [hrew, hneg1_sq, one_mul]; exact (mul_pos hsk_pos hsy_pos).le
    · simp only [hv, ↓reduceIte]; rw [hTabs_θ]
      exact (mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one).trans (by norm_num)
    · simp only [hv, ↓reduceIte]; exact hTsq
    · rw [hchi1, hD_eq]; linarith
    · simp only [hv, ↓reduceIte, mul_one]
      have hL2 : L ^ 2 ≤ pairedSineVal E x ^ 2 := by
        rw [← sq_abs (pairedSineVal E x)]; exact pow_le_pow_left₀ hL_nn hL_le_T 2
      rw [hD_eq]; linarith [hTsq]
    · simp only [hv, ↓reduceIte, mul_one]
      have hD_abs : |pairedAbsDev E M₀ x| ≤ 1 - absSinMean M₀ ^ 2 := by
        rw [hD_eq, abs_le]; constructor <;> linarith
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hD_abs 2
      simpa [sq_abs] using hsq
  · have hchim1 : (quadraticChar (ZMod p) (x ^ 3 + E.a_c * x + E.b_c) : ℝ) = -1 := by
      rcases quadraticChar_dichotomy (E.cubic_no_root x) with h | h
      · exact absurd h hv
      · exact_mod_cast h
    rw [hchim1]
    simp [pairedSineVal, pairedSineSqDev, pairedAbsDev, hv]

/-- Exact sign-agreement, square identity, `|T_min|` minorant, and variance dominance for `singleCosineVal` (`g_min`)! -/
theorem singleCosine_pointwise_identities {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (E : PrimeWeierstrassFixedGen p n) (M₀ : ℕ) (x : ZMod p) :
    (0 ≤ singleCosineVal E x * (boolSign (E.xOnlyLsb x) : ℝ)) ∧
    (|singleCosineVal E x| ≤ if E.isValidX x then 1 else 0) ∧
    (singleCosineVal E x ^ 2 = (if E.isValidX x then (1 / 2 : ℝ) else 0) + singleCosineSqDev E x) ∧
    ((absSinMean M₀ / 2) + (absSinMean M₀ / 2) * (quadraticChar (ZMod p) (x ^ 3 + E.a_c * x + E.b_c) : ℝ) +
      singleCosineAbsDev E M₀ x ≤ |singleCosineVal E x|) ∧
    (singleCosineAbsDev E M₀ x ^ 2 ≤
      (1 / 2 - absSinMean M₀ ^ 2) * (if E.isValidX x then (1 : ℝ) else 0) +
      singleCosineSqDev E x - 2 * absSinMean M₀ * singleCosineAbsDev E M₀ x) := by
  by_cases hv : E.isValidX x
  · obtain ⟨hkh_mem, _⟩ := E.kHalf_mem_and_ptX hv
    have hkh_icc := Finset.mem_Icc.mp hkh_mem
    have h2half : 2 * ((n - 1) / 2) = n - 1 := by rcases E.hn_odd with ⟨m, rfl⟩; omega
    have hkh_lt : E.kHalf x < n := by omega
    have hkh_val : ((E.kHalf x : ZMod n)).val = E.kHalf x := ZMod.val_natCast_of_lt hkh_lt
    have hmin_eq : min (E.kHalf x) (n - E.kHalf x) = E.kHalf x := min_eq_left (by omega)
    obtain ⟨hck, hck_pos⟩ := fixed_gen_cos_sign_eq_xonly_lsb E.hn_odd hkh_icc.1 hkh_lt
    rw [hmin_eq] at hck
    have hT_eq : singleCosineVal E x =
        ((-1 : ℝ) ^ (E.kHalf x)) * |Real.cos (Real.pi * (E.kHalf x : ℝ) / (n : ℝ))| := by
      unfold singleCosineVal cosineMask; simp only [hv, ↓reduceIte, hkh_val]; exact hck
    have hsign_eq : (boolSign (E.xOnlyLsb x) : ℝ) = (-1 : ℝ) ^ (E.kHalf x) := by
      unfold PrimeWeierstrassFixedGen.xOnlyLsb boolSign
      rcases Nat.mod_two_eq_zero_or_one (E.kHalf x) with h0 | h1
      · simp only [h0, Nat.zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte, Int.cast_one]
        exact (Even.neg_one_pow (Nat.even_iff.mpr h0)).symm
      · simp only [h1, decide_true, ↓reduceIte, Int.cast_neg, Int.cast_one]
        exact (Odd.neg_one_pow (Nat.odd_iff.mpr h1)).symm
    have hneg1_sq : ((-1 : ℝ) ^ (E.kHalf x)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    set θk : ℝ := Real.pi * ((E.kHalf x : ZMod n).val : ℝ) / (n : ℝ)
    have hTabs : |singleCosineVal E x| = |Real.cos θk| := by
      rw [hT_eq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_abs]
      dsimp only [θk]; rw [hkh_val]
    have hTsq : singleCosineVal E x ^ 2 = (1 / 2 : ℝ) + singleCosineSqDev E x := by
      rw [← sq_abs, hTabs, sq_abs]
      have hcos2 := Real.cos_two_mul θk
      have hsc := Real.sin_sq_add_cos_sq θk
      unfold singleCosineSqDev; simp only [hv, ↓reduceIte]
      have ha : 2 * θk = 2 * Real.pi * ((E.kHalf x : ZMod n).val : ℝ) / (n : ℝ) := by dsimp only [θk]; ring
      rw [ha] at hcos2; linarith
    obtain ⟨hL_nn, hL_le, _⟩ := absCosMinorant_bounds M₀ θk
    set L : ℝ := absCosMinorant M₀ θk
    have hD_eq : singleCosineAbsDev E M₀ x = L - absSinMean M₀ := by
      dsimp only [L]; unfold singleCosineAbsDev absCosMinorant; simp only [hv, ↓reduceIte]; dsimp only [θk]; ring
    have hchi1 : (quadraticChar (ZMod p) (x ^ 3 + E.a_c * x + E.b_c) : ℝ) = 1 := by
      have : quadraticChar (ZMod p) (x ^ 3 + E.a_c * x + E.b_c) = 1 := hv
      exact_mod_cast this
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hT_eq, hsign_eq]
      have hrew : ((-1 : ℝ) ^ (E.kHalf x)) * |Real.cos (Real.pi * (E.kHalf x : ℝ) / (n : ℝ))| *
          ((-1 : ℝ) ^ (E.kHalf x)) = ((-1 : ℝ) ^ (E.kHalf x)) ^ 2 * |Real.cos (Real.pi * (E.kHalf x : ℝ) / (n : ℝ))| := by ring
      rw [hrew, hneg1_sq, one_mul]; exact hck_pos.le
    · simp only [hv, ↓reduceIte]; rw [hTabs]; exact Real.abs_cos_le_one _
    · simp only [hv, ↓reduceIte]; exact hTsq
    · rw [hchi1, hD_eq, hTabs]; linarith
    · simp only [hv, ↓reduceIte, mul_one]
      have hL2 : L ^ 2 ≤ singleCosineVal E x ^ 2 := by
        rw [← sq_abs (singleCosineVal E x), hTabs]; exact pow_le_pow_left₀ hL_nn hL_le 2
      rw [hD_eq]; linarith [hTsq]
  · have hchim1 : (quadraticChar (ZMod p) (x ^ 3 + E.a_c * x + E.b_c) : ℝ) = -1 := by
      rcases quadraticChar_dichotomy (E.cubic_no_root x) with h | h
      · exact absurd h hv
      · exact_mod_cast h
    rw [hchim1]
    simp [singleCosineVal, singleCosineSqDev, singleCosineAbsDev, hv]

end Section2PairedSineWitnessAndMinorant

/-! ## Section 3: Complete/Incomplete Correlations, Operator Norms, & Certified `secp256k1` Floors -/

section Section3CorrelationsAndSecpFloors

/-! ### 3A. Generic 2-Lift & 4-Lift Reductions + Complete Correlation Bounds -/

/-- Generic 2-lift fiber identity: if `F_x = f(k)` on BOTH opposite lifts `k ∈ {kHalf x, n - kHalf x}`
for valid `x` and `F_x = 0` off `V`, then `2 * ∑_x e_p(ξ x) F_x = ∑_{k=1}^{n-1} e_p(ξ ptX k) f(k)`. -/
private lemma two_lift_sum_eq {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (E : PrimeWeierstrassFixedGen p n) (F : ZMod p → ℂ) (f : ℕ → ℂ)
    (hvalid : ∀ x, E.isValidX x → ∀ k ∈ ({E.kHalf x, n - E.kHalf x} : Finset ℕ), f k = F x)
    (hoff : ∀ x, ¬ E.isValidX x → F x = 0) (ξ : ZMod p) :
    2 * ∑ x : ZMod p, (ZMod.stdAddChar (ξ * x) : ℂ) * F x =
      ∑ k ∈ Finset.Icc 1 (n - 1), (ZMod.stdAddChar (ξ * E.ptX k) : ℂ) * f k := by
  have h2half : 2 * ((n - 1) / 2) = n - 1 := by rcases E.hn_odd with ⟨m, rfl⟩; omega
  have hfib : ∀ x : ZMod p,
      2 * ((ZMod.stdAddChar (ξ * x) : ℂ) * F x) =
      ∑ k ∈ (Finset.Icc 1 (n - 1)).filter (fun k => E.ptX k = x),
        (ZMod.stdAddChar (ξ * x) : ℂ) * f k := fun x => by
    rw [ptX_preimage_eq_pair E x]
    by_cases hv : E.isValidX x
    · simp only [hv, ↓reduceIte]
      have hmem' := Finset.mem_Icc.mp (E.kHalf_mem_and_ptX hv).1
      have hne : E.kHalf x ≠ n - E.kHalf x := by omega
      rw [Finset.sum_pair hne, hvalid x hv _ (by simp), hvalid x hv _ (by simp)]; ring
    · simp [hv, hoff x hv]
  rw [Finset.mul_sum]
  calc ∑ x : ZMod p, 2 * ((ZMod.stdAddChar (ξ * x) : ℂ) * F x)
      = ∑ x : ZMod p, ∑ k ∈ (Finset.Icc 1 (n - 1)).filter (fun k => E.ptX k = x),
          (ZMod.stdAddChar (ξ * x) : ℂ) * f k := Finset.sum_congr rfl fun x _ => hfib x
    _ = ∑ x : ZMod p, ∑ k ∈ Finset.Icc 1 (n - 1),
          if E.ptX k = x then (ZMod.stdAddChar (ξ * x) : ℂ) * f k else 0 :=
        Finset.sum_congr rfl fun x _ => Finset.sum_filter _ _
    _ = ∑ k ∈ Finset.Icc 1 (n - 1), ∑ x : ZMod p,
          if E.ptX k = x then (ZMod.stdAddChar (ξ * x) : ℂ) * f k else 0 := Finset.sum_comm
    _ = ∑ k ∈ Finset.Icc 1 (n - 1), (ZMod.stdAddChar (ξ * E.ptX k) : ℂ) * f k :=
        Finset.sum_congr rfl fun k _ => by
          rw [Finset.sum_eq_single (E.ptX k) (fun x _ hx => by simp [Ne.symm hx]) (fun h => absurd (Finset.mem_univ _) h)]
          simp

/-- Generic 4-lift fiber identity for shifted pair correlations `∑_x e_p(ξ x) F(x) F(x + c)`. -/
private lemma four_lift_sum_eq {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (E : PrimeWeierstrassFixedGen p n) (F : ZMod p → ℂ) (f : ℕ → ℂ)
    (hvalid : ∀ x, E.isValidX x → ∀ k ∈ ({E.kHalf x, n - E.kHalf x} : Finset ℕ), f k = F x)
    (hoff : ∀ x, ¬ E.isValidX x → F x = 0) (c ξ : ZMod p) :
    4 * ∑ x : ZMod p, (ZMod.stdAddChar (ξ * x) : ℂ) * F x * F (x + c) =
      ∑ k₁ ∈ Finset.Icc 1 (n - 1), ∑ k₂ ∈ Finset.Icc 1 (n - 1),
        if E.ptX k₂ = E.ptX k₁ + c then
          (ZMod.stdAddChar (ξ * E.ptX k₁) : ℂ) * f k₁ * f k₂
        else 0 := by
  have h2half : 2 * ((n - 1) / 2) = n - 1 := by rcases E.hn_odd with ⟨m, rfl⟩; omega
  have hfib1 : ∀ x : ZMod p,
      ∑ k ∈ (Finset.Icc 1 (n - 1)).filter (fun k => E.ptX k = x), f k = 2 * F x := fun x => by
    rw [ptX_preimage_eq_pair E x]
    by_cases hv : E.isValidX x
    · simp only [hv, ↓reduceIte]
      have hmem' := Finset.mem_Icc.mp (E.kHalf_mem_and_ptX hv).1
      have hne : E.kHalf x ≠ n - E.kHalf x := by omega
      rw [Finset.sum_pair hne, hvalid x hv _ (by simp), hvalid x hv _ (by simp)]; ring
    · simp [hv, hoff x hv]
  have hfib2 : ∀ x : ZMod p,
      4 * ((ZMod.stdAddChar (ξ * x) : ℂ) * F x * F (x + c)) =
      ∑ k₁ ∈ Finset.Icc 1 (n - 1), ∑ k₂ ∈ Finset.Icc 1 (n - 1),
        if E.ptX k₁ = x ∧ E.ptX k₂ = x + c then
          (ZMod.stdAddChar (ξ * x) : ℂ) * f k₁ * f k₂
        else 0 := fun x => by
    calc 4 * ((ZMod.stdAddChar (ξ * x) : ℂ) * F x * F (x + c))
        = (ZMod.stdAddChar (ξ * x) : ℂ) * ((2 * F x) * (2 * F (x + c))) := by ring
      _ = (ZMod.stdAddChar (ξ * x) : ℂ) *
            ((∑ k₁ ∈ (Finset.Icc 1 (n - 1)).filter (fun k => E.ptX k = x), f k₁) *
             (∑ k₂ ∈ (Finset.Icc 1 (n - 1)).filter (fun k => E.ptX k = x + c), f k₂)) := by
          rw [hfib1 x, hfib1 (x + c)]
      _ = ∑ k₁ ∈ Finset.Icc 1 (n - 1), ∑ k₂ ∈ Finset.Icc 1 (n - 1),
            if E.ptX k₁ = x ∧ E.ptX k₂ = x + c then
              (ZMod.stdAddChar (ξ * x) : ℂ) * f k₁ * f k₂
            else 0 := by
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k₁ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k₂ _ => ?_
          by_cases h1 : E.ptX k₁ = x <;> by_cases h2 : E.ptX k₂ = x + c <;>
            simp [h1, h2]
          ring
  rw [Finset.mul_sum]
  calc ∑ x : ZMod p, 4 * ((ZMod.stdAddChar (ξ * x) : ℂ) * F x * F (x + c))
      = ∑ x : ZMod p, ∑ k₁ ∈ Finset.Icc 1 (n - 1), ∑ k₂ ∈ Finset.Icc 1 (n - 1),
          if E.ptX k₁ = x ∧ E.ptX k₂ = x + c then (ZMod.stdAddChar (ξ * x) : ℂ) * f k₁ * f k₂ else 0 :=
        Finset.sum_congr rfl fun x _ => hfib2 x
    _ = ∑ k₁ ∈ Finset.Icc 1 (n - 1), ∑ x : ZMod p, ∑ k₂ ∈ Finset.Icc 1 (n - 1),
          if E.ptX k₁ = x ∧ E.ptX k₂ = x + c then (ZMod.stdAddChar (ξ * x) : ℂ) * f k₁ * f k₂ else 0 :=
        Finset.sum_comm
    _ = ∑ k₁ ∈ Finset.Icc 1 (n - 1), ∑ k₂ ∈ Finset.Icc 1 (n - 1), ∑ x : ZMod p,
          if E.ptX k₁ = x ∧ E.ptX k₂ = x + c then (ZMod.stdAddChar (ξ * x) : ℂ) * f k₁ * f k₂ else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => by
        rw [Finset.sum_eq_single (E.ptX k₁)
          (fun x _ hx => by simp [Ne.symm hx]) (fun h => absurd (Finset.mem_univ _) h)]
        by_cases h2 : E.ptX k₂ = E.ptX k₁ + c <;> simp [h2]

/-- Elementary complete sum bound for `η = 0, ξ = 0, α ≠ 0`: `‖∑_{k=1}^{n-1} e_n(α k)‖ = 1 ≤ 3 √p`. -/
private lemma norm_sum_Icc_stdAddChar_le_one {n : ℕ} [Fact n.Prime] {α : ZMod n} (hα : α ≠ 0) :
    ‖∑ k ∈ Finset.Icc 1 (n - 1), (ZMod.stdAddChar (α * (k : ZMod n)) : ℂ)‖ = 1 := by
  have hn : n.Prime := Fact.out
  have hbij : ∑ k ∈ Finset.Icc 1 (n - 1), (ZMod.stdAddChar (α * (k : ZMod n)) : ℂ) =
      ∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0, (ZMod.stdAddChar (α * k) : ℂ) := by
    refine Finset.sum_nbij (fun k : ℕ => (k : ZMod n))
      (fun k hk => Finset.mem_erase.mpr ⟨fun h0 => by
        have hk' := Finset.mem_Icc.mp hk
        have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff k n).mp h0); omega, Finset.mem_univ _⟩)
      (fun k₁ hk₁ k₂ hk₂ heq => by
        have h1 := Finset.mem_Icc.mp hk₁; have h2 := Finset.mem_Icc.mp hk₂
        have hv := congrArg ZMod.val heq
        rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv)
      (fun k hk => by
        simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hk
        exact ⟨k.val, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨ZMod.val_pos.mpr hk, by have := k.val_lt; omega⟩),
          ZMod.natCast_zmod_val k⟩)
      (fun _ _ => rfl)
  rw [hbij]
  have hfull := sum_stdAddChar_mul α
  rw [ite_eq_right hα, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod n)),
    mul_zero, AddChar.map_zero_eq_one] at hfull
  have hval : ∑ k ∈ (Finset.univ : Finset (ZMod n)).erase 0, (ZMod.stdAddChar (α * k) : ℂ) = -1 := by
    linear_combination hfull
  rw [hval, norm_neg, norm_one]

/-- Helper: general finite-frequency trigonometric sum bound on `E` (2-lift single curve under `hE1`). -/
private lemma two_lift_trigonometric_single_le {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (E : PrimeWeierstrassFixedGen p n) (hE1 : HasLangSheafEllipticBound E)
    {ι : Type*} (S : Finset ι) (w : ι → ℂ) (α : ι → ZMod n) (η : ι → ZMod p)
    (hnz : ∀ i ∈ S, α i ≠ 0 ∨ η i ≠ 0) (ξ : ZMod p) :
    ‖∑ k ∈ Finset.Icc 1 (n - 1), (ZMod.stdAddChar (ξ * E.ptX k) : ℂ) *
        ∑ i ∈ S, w i * (ZMod.stdAddChar (η i * E.ptY k) : ℂ) * (ZMod.stdAddChar (α i * (k : ZMod n)) : ℂ)‖ ≤
      (∑ i ∈ S, ‖w i‖ * (if η i ≠ 0 then (4 : ℝ) else 3)) * Real.sqrt (p : ℝ) := by
  have hp5 : 5 ≤ p := E.hp5
  have h1le3 : (1 : ℝ) ≤ 3 * Real.sqrt (p : ℝ) := by
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (p : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast (by omega : 1 ≤ p)
    linarith
  have hswap : (∑ k ∈ Finset.Icc 1 (n - 1), (ZMod.stdAddChar (ξ * E.ptX k) : ℂ) *
        ∑ i ∈ S, w i * (ZMod.stdAddChar (η i * E.ptY k) : ℂ) * (ZMod.stdAddChar (α i * (k : ZMod n)) : ℂ)) =
      ∑ i ∈ S, w i * ∑ k ∈ Finset.Icc 1 (n - 1),
        (ZMod.stdAddChar (ξ * E.ptX k + η i * E.ptY k) : ℂ) * (ZMod.stdAddChar (α i * (k : ZMod n)) : ℂ) := by
    have h1 : (∑ k ∈ Finset.Icc 1 (n - 1), (ZMod.stdAddChar (ξ * E.ptX k) : ℂ) *
          ∑ i ∈ S, w i * (ZMod.stdAddChar (η i * E.ptY k) : ℂ) * (ZMod.stdAddChar (α i * (k : ZMod n)) : ℂ)) =
        ∑ k ∈ Finset.Icc 1 (n - 1), ∑ i ∈ S,
          (ZMod.stdAddChar (ξ * E.ptX k) : ℂ) * (w i * (ZMod.stdAddChar (η i * E.ptY k) : ℂ) * (ZMod.stdAddChar (α i * (k : ZMod n)) : ℂ)) :=
      Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [AddChar.map_add_eq_mul]; ring
  rw [hswap]
  calc ‖∑ i ∈ S, w i * _‖
      ≤ ∑ i ∈ S, ‖w i * ∑ k ∈ Finset.Icc 1 (n - 1),
          (ZMod.stdAddChar (ξ * E.ptX k + η i * E.ptY k) : ℂ) * (ZMod.stdAddChar (α i * (k : ZMod n)) : ℂ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i ∈ S, ‖w i‖ * ((if η i ≠ 0 then (4 : ℝ) else 3) * Real.sqrt (p : ℝ)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        by_cases hxe : ξ ≠ 0 ∨ η i ≠ 0
        · exact hE1 (α i) ξ (η i) hxe
        · push Not at hxe
          have hα : α i ≠ 0 := (hnz i hi).resolve_right (not_not.mpr hxe.2)
          rw [hxe.1, hxe.2]; simp only [zero_mul, add_zero, AddChar.map_zero_eq_one, one_mul,
            ne_eq, not_true_eq_false, ↓reduceIte]
          rw [norm_sum_Icc_stdAddChar_le_one hα]; exact h1le3
    _ = (∑ i ∈ S, ‖w i‖ * (if η i ≠ 0 then (4 : ℝ) else 3)) * Real.sqrt (p : ℝ) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring

/-- Helper: general finite-frequency trigonometric 2-shift pair bound under `hG4`! -/
private lemma four_lift_trigonometric_pair_le {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (E : PrimeWeierstrassFixedGen p n) (hG4 : HasLangSheafGenus4Bound E)
    {ι : Type*} (S : Finset ι) (w : ι → ℂ) (α : ι → ZMod n) (η : ι → ZMod p)
    (hnz : ∀ i ∈ S, α i ≠ 0 ∨ η i ≠ 0) {c : ZMod p} (hc : c ≠ 0) (ξ : ZMod p) :
    ‖∑ k₁ ∈ Finset.Icc 1 (n - 1), ∑ k₂ ∈ Finset.Icc 1 (n - 1),
        if E.ptX k₂ = E.ptX k₁ + c then
          (ZMod.stdAddChar (ξ * E.ptX k₁) : ℂ) *
          (∑ i ∈ S, w i * (ZMod.stdAddChar (η i * E.ptY k₁) : ℂ) * (ZMod.stdAddChar (α i * (k₁ : ZMod n)) : ℂ)) *
          (∑ j ∈ S, w j * (ZMod.stdAddChar (η j * E.ptY k₂) : ℂ) * (ZMod.stdAddChar (α j * (k₂ : ZMod n)) : ℂ))
        else 0‖ ≤
      (∑ i ∈ S, ∑ j ∈ S, ‖w i‖ * ‖w j‖ * (if η i ≠ 0 ∨ η j ≠ 0 then (14 : ℝ) else 12)) * Real.sqrt (p : ℝ) := by
  have hp5 : 5 ≤ p := E.hp5
  have h6le12 : 6 * Real.sqrt (p : ℝ) + 2 ≤ 12 * Real.sqrt (p : ℝ) := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (p : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast (by omega : 1 ≤ p)
    linarith
  have hswap : (∑ k₁ ∈ Finset.Icc 1 (n - 1), ∑ k₂ ∈ Finset.Icc 1 (n - 1),
        if E.ptX k₂ = E.ptX k₁ + c then
          (ZMod.stdAddChar (ξ * E.ptX k₁) : ℂ) *
          (∑ i ∈ S, w i * (ZMod.stdAddChar (η i * E.ptY k₁) : ℂ) * (ZMod.stdAddChar (α i * (k₁ : ZMod n)) : ℂ)) *
          (∑ j ∈ S, w j * (ZMod.stdAddChar (η j * E.ptY k₂) : ℂ) * (ZMod.stdAddChar (α j * (k₂ : ZMod n)) : ℂ))
        else 0) =
      ∑ i ∈ S, ∑ j ∈ S, w i * w j *
        ∑ k₁ ∈ Finset.Icc 1 (n - 1), ∑ k₂ ∈ Finset.Icc 1 (n - 1),
          if E.ptX k₂ = E.ptX k₁ + c then
            (ZMod.stdAddChar (ξ * E.ptX k₁ + η i * E.ptY k₁ + η j * E.ptY k₂) : ℂ) *
            (ZMod.stdAddChar (α i * (k₁ : ZMod n) + α j * (k₂ : ZMod n)) : ℂ)
          else 0 := by
    have hpt : ∀ k₁ k₂,
        (if E.ptX k₂ = E.ptX k₁ + c then
          (ZMod.stdAddChar (ξ * E.ptX k₁) : ℂ) *
          (∑ i ∈ S, w i * (ZMod.stdAddChar (η i * E.ptY k₁) : ℂ) * (ZMod.stdAddChar (α i * (k₁ : ZMod n)) : ℂ)) *
          (∑ j ∈ S, w j * (ZMod.stdAddChar (η j * E.ptY k₂) : ℂ) * (ZMod.stdAddChar (α j * (k₂ : ZMod n)) : ℂ))
        else 0) =
        ∑ i ∈ S, ∑ j ∈ S, w i * w j *
          (if E.ptX k₂ = E.ptX k₁ + c then
            (ZMod.stdAddChar (ξ * E.ptX k₁ + η i * E.ptY k₁ + η j * E.ptY k₂) : ℂ) *
            (ZMod.stdAddChar (α i * (k₁ : ZMod n) + α j * (k₂ : ZMod n)) : ℂ)
          else 0) := fun k₁ k₂ => by
      split_ifs
      · conv_lhs => arg 1; rw [Finset.mul_sum]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        simp only [AddChar.map_add_eq_mul]; ring
      · simp
    simp_rw [hpt]
    calc ∑ k₁ ∈ Finset.Icc 1 (n - 1), ∑ k₂ ∈ Finset.Icc 1 (n - 1), ∑ i ∈ S, ∑ j ∈ S, _
        = ∑ k₁ ∈ Finset.Icc 1 (n - 1), ∑ i ∈ S, ∑ k₂ ∈ Finset.Icc 1 (n - 1), ∑ j ∈ S, _ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i ∈ S, ∑ k₁ ∈ Finset.Icc 1 (n - 1), ∑ k₂ ∈ Finset.Icc 1 (n - 1), ∑ j ∈ S, _ := Finset.sum_comm
      _ = ∑ i ∈ S, ∑ k₁ ∈ Finset.Icc 1 (n - 1), ∑ j ∈ S, ∑ k₂ ∈ Finset.Icc 1 (n - 1), _ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i ∈ S, ∑ j ∈ S, ∑ k₁ ∈ Finset.Icc 1 (n - 1), ∑ k₂ ∈ Finset.Icc 1 (n - 1), _ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
  rw [hswap]
  calc ‖∑ i ∈ S, ∑ j ∈ S, _‖
      ≤ ∑ i ∈ S, ∑ j ∈ S, ‖w i * w j * _‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, ‖w i‖ * ‖w j‖ * ((if η i ≠ 0 ∨ η j ≠ 0 then (14 : ℝ) else 12) * Real.sqrt (p : ℝ)) := by
        refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul, norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hcond : α i ≠ 0 ∨ α j ≠ 0 ∨ ξ ≠ 0 ∨ η i ≠ 0 ∨ η j ≠ 0 := by
          rcases hnz i hi with hα | hη
          · exact Or.inl hα
          · exact Or.inr (Or.inr (Or.inr (Or.inl hη)))
        have hb := hG4 c hc (α i) (α j) ξ (η i) (η j) hcond
        refine hb.trans ?_
        split_ifs <;> linarith
    _ = (∑ i ∈ S, ∑ j ∈ S, ‖w i‖ * ‖w j‖ * (if η i ≠ 0 ∨ η j ≠ 0 then (14 : ℝ) else 12)) * Real.sqrt (p : ℝ) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring

/-- `[ADVANCE]` Exact complete 2-shift correlation bound for paired-sine `T_E` (`≤ (7 / 2) √p`!): -/
theorem complete_pairedSine_corr_le {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (E : PrimeWeierstrassFixedGen p n) (hG4 : HasLangSheafGenus4Bound E)
    {c : ZMod p} (hc : c ≠ 0) (ξ : ZMod p) :
    ‖∑ x : ZMod p, (ZMod.stdAddChar (ξ * x) : ℂ) * (pairedSineVal E x : ℂ) * (pairedSineVal E (x + c) : ℂ)‖ ≤
      (7 / 2 : ℝ) * Real.sqrt (p : ℝ) := by
  have hp3 : 3 ≤ p := by have := E.hp5; omega
  let S : Finset (Bool × Bool) := Finset.univ
  let sgn : Bool → ℂ := fun b => if b then Complex.I / 2 else -(Complex.I / 2)
  let w : Bool × Bool → ℂ := fun b => sgn b.1 * sgn b.2
  let α : Bool × Bool → ZMod n := fun b => if b.1 then halfFreq n else -(halfFreq n)
  let η : Bool × Bool → ZMod p := fun b => if b.2 then halfFreq p else -(halfFreq p)
  have hfreq_exp : ∀ k : ℕ,
      ((sineMask n (k : ZMod n) * sineMask p (E.ptY k) : ℝ) : ℂ) =
      ∑ b ∈ S, w b * (ZMod.stdAddChar (η b * E.ptY k) : ℂ) * (ZMod.stdAddChar (α b * (k : ZMod n)) : ℂ) := fun k => by
    rw [Complex.ofReal_mul, sineMask_eq_exp (k : ZMod n), sineMask_eq_exp (E.ptY k)]
    dsimp only [S, w, sgn, α, η]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    ring
  have h4 := four_lift_sum_eq E (fun x => (pairedSineVal E x : ℂ))
    (fun k => ((sineMask n (k : ZMod n) * sineMask p (E.ptY k) : ℝ) : ℂ))
    (fun x hv k hk => by rw [(pairedSine_two_lifts_exact E 0 hv).2 k hk |>.1])
    (fun x hv => by simp [pairedSineVal, hv]) c ξ
  have hη_nz : ∀ b : Bool × Bool, η b ≠ 0 := fun b => by
    dsimp only [η]; split_ifs
    · exact halfFreq_ne_zero hp3
    · exact neg_ne_zero.mpr (halfFreq_ne_zero hp3)
  have hbound := four_lift_trigonometric_pair_le E hG4 S w α η (fun b _ => Or.inr (hη_nz b)) hc ξ
  simp_rw [← hfreq_exp] at hbound
  rw [← h4, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num] at hbound
  have hw_norm : ∀ b : Bool × Bool, ‖w b‖ = 1 / 4 := fun b => by
    dsimp only [w, sgn]
    have hs : ∀ u : Bool, ‖if u then Complex.I / 2 else -(Complex.I / 2)‖ = 1 / 2 := fun u => by
      cases u <;> simp [Complex.norm_I]
    rw [norm_mul, hs b.1, hs b.2]; norm_num
  have hS_val : ∑ i ∈ S, ∑ j ∈ S, ‖w i‖ * ‖w j‖ * (if η i ≠ 0 ∨ η j ≠ 0 then (14 : ℝ) else 12) = 14 := by
    have hpt : ∀ i ∈ S, ∀ j ∈ S,
        ‖w i‖ * ‖w j‖ * (if η i ≠ 0 ∨ η j ≠ 0 then (14 : ℝ) else 12) = (1 / 16 : ℝ) * 14 := fun i _ j _ => by
      rw [hw_norm i, hw_norm j, ite_eq_left (Or.inl (hη_nz i))]; ring
    calc ∑ i ∈ S, ∑ j ∈ S, ‖w i‖ * ‖w j‖ * (if η i ≠ 0 ∨ η j ≠ 0 then (14 : ℝ) else 12)
        = ∑ _i ∈ S, ∑ _j ∈ S, ((1 / 16 : ℝ) * 14) := Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hpt i hi j hj
      _ = 14 := by simp [S]; norm_num
  rw [hS_val] at hbound
  linarith

/-- `[ADVANCE]` Exact complete single-curve sum bound for `pairedSineVal` (`≤ 2 √p` under `hE1`). -/
theorem complete_pairedSine_single_le {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (E : PrimeWeierstrassFixedGen p n) (hE1 : HasLangSheafEllipticBound E) (ξ : ZMod p) :
    ‖∑ x : ZMod p, (ZMod.stdAddChar (ξ * x) : ℂ) * (pairedSineVal E x : ℂ)‖ ≤
      2 * Real.sqrt (p : ℝ) := by
  have hp3 : 3 ≤ p := by have := E.hp5; omega
  let S : Finset (Bool × Bool) := Finset.univ
  let sgn : Bool → ℂ := fun b => if b then Complex.I / 2 else -(Complex.I / 2)
  let w : Bool × Bool → ℂ := fun b => sgn b.1 * sgn b.2
  let α : Bool × Bool → ZMod n := fun b => if b.1 then halfFreq n else -(halfFreq n)
  let η : Bool × Bool → ZMod p := fun b => if b.2 then halfFreq p else -(halfFreq p)
  have hfreq_exp : ∀ k : ℕ,
      ((sineMask n (k : ZMod n) * sineMask p (E.ptY k) : ℝ) : ℂ) =
      ∑ b ∈ S, w b * (ZMod.stdAddChar (η b * E.ptY k) : ℂ) * (ZMod.stdAddChar (α b * (k : ZMod n)) : ℂ) := fun k => by
    rw [Complex.ofReal_mul, sineMask_eq_exp (k : ZMod n), sineMask_eq_exp (E.ptY k)]
    dsimp only [S, w, sgn, α, η]; rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]; ring
  have h2 := two_lift_sum_eq E (fun x => (pairedSineVal E x : ℂ))
    (fun k => ((sineMask n (k : ZMod n) * sineMask p (E.ptY k) : ℝ) : ℂ))
    (fun x hv k hk => by rw [(pairedSine_two_lifts_exact E 0 hv).2 k hk |>.1])
    (fun x hv => by simp [pairedSineVal, hv]) ξ
  have hη_nz : ∀ b : Bool × Bool, η b ≠ 0 := fun b => by
    dsimp only [η]; split_ifs
    · exact halfFreq_ne_zero hp3
    · exact neg_ne_zero.mpr (halfFreq_ne_zero hp3)
  have hbound := two_lift_trigonometric_single_le E hE1 S w α η (fun b _ => Or.inr (hη_nz b)) ξ
  simp_rw [← hfreq_exp] at hbound
  rw [← h2, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num] at hbound
  have hw_norm : ∀ b : Bool × Bool, ‖w b‖ = 1 / 4 := fun b => by
    dsimp only [w, sgn]
    have hs : ∀ u : Bool, ‖if u then Complex.I / 2 else -(Complex.I / 2)‖ = 1 / 2 := fun u => by
      cases u <;> simp [Complex.norm_I]
    rw [norm_mul, hs b.1, hs b.2]; norm_num
  have hS_val : ∑ i ∈ S, ‖w i‖ * (if η i ≠ 0 then (4 : ℝ) else 3) = 4 := by
    have hpt : ∀ i ∈ S, ‖w i‖ * (if η i ≠ 0 then (4 : ℝ) else 3) = (1 : ℝ) := fun i _ => by
      rw [hw_norm i, ite_eq_left (hη_nz i)]; norm_num
    calc ∑ i ∈ S, ‖w i‖ * (if η i ≠ 0 then (4 : ℝ) else 3) = ∑ _i ∈ S, (1 : ℝ) := Finset.sum_congr rfl hpt
      _ = 4 := by simp [S]
  rw [hS_val] at hbound; linarith

/-- Helper: exact exponential expansion of `absSinOsc M₀ (π t / q)` over `Icc 1 M₀ × Bool`. -/
private lemma absSinOsc_eq_exp_sum {q : ℕ} [NeZero q] (M₀ : ℕ) (t : ZMod q) :
    ((absSinOsc M₀ (Real.pi * (t.val : ℝ) / (q : ℝ)) : ℝ) : ℂ) =
      ∑ mb ∈ (Finset.Icc 1 M₀ ×ˢ (Finset.univ : Finset Bool)),
        (((2 / Real.pi) / (4 * (mb.1 : ℝ) ^ 2 - 1) : ℝ) : ℂ) *
        (ZMod.stdAddChar ((if mb.2 then (mb.1 : ZMod q) else -(mb.1 : ZMod q)) * t) : ℂ) := by
  unfold absSinOsc
  rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Fintype.sum_bool]
  have hang : 2 * (m : ℝ) * (Real.pi * (t.val : ℝ) / (q : ℝ)) = 2 * Real.pi * (m : ℝ) * (t.val : ℝ) / (q : ℝ) := by ring
  rw [hang]
  simp only [Complex.ofReal_div]
  rw [cos_two_pi_mul_eq_exp m t]
  simp only [↓reduceIte, Bool.false_eq_true, Complex.ofReal_ofNat,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_one]
  ring

private lemma absCosOsc_eq_exp_sum {q : ℕ} [NeZero q] (M₀ : ℕ) (t : ZMod q) :
    ((absCosOsc M₀ (Real.pi * (t.val : ℝ) / (q : ℝ)) : ℝ) : ℂ) =
      ∑ mb ∈ (Finset.Icc 1 M₀ ×ˢ (Finset.univ : Finset Bool)),
        ((((-1 : ℝ) ^ mb.1) * ((2 / Real.pi) / (4 * (mb.1 : ℝ) ^ 2 - 1)) : ℝ) : ℂ) *
        (ZMod.stdAddChar ((if mb.2 then (mb.1 : ZMod q) else -(mb.1 : ZMod q)) * t) : ℂ) := by
  unfold absCosOsc
  rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Fintype.sum_bool]
  have hang : 2 * (m : ℝ) * (Real.pi * (t.val : ℝ) / (q : ℝ)) = 2 * Real.pi * (m : ℝ) * (t.val : ℝ) / (q : ℝ) := by ring
  rw [hang]
  simp only [Complex.ofReal_div, Complex.ofReal_mul]
  rw [cos_two_pi_mul_eq_exp m t]
  simp only [↓reduceIte, Bool.false_eq_true, Complex.ofReal_ofNat,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast,
    Complex.ofReal_one, Complex.ofReal_neg]
  ring

/-- Exact `L¹` weight sum of the symbolic `absSinOsc` / `absCosOsc` expansion equals `absSinMean M₀`! -/
private lemma absOsc_coeff_L1_eq (M₀ : ℕ) :
    ∑ mb ∈ (Finset.Icc 1 M₀ ×ˢ (Finset.univ : Finset Bool)),
        ‖(((2 / Real.pi) / (4 * (mb.1 : ℝ) ^ 2 - 1) : ℝ) : ℂ)‖ = absSinMean M₀ := by
  rw [Finset.sum_product, absSinMean_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hm).1
  have hden : 0 < 4 * (m : ℝ) ^ 2 - 1 := by nlinarith
  have hpos : 0 < (2 / Real.pi) / (4 * (m : ℝ) ^ 2 - 1) := by positivity
  rw [Fintype.sum_bool, Complex.norm_real, Real.norm_of_nonneg hpos.le]; ring

/-- Helper: nonzero frequency `± m ≠ 0` in `ZMod q` when `1 ≤ m ≤ M₀ < q`. -/
private lemma natCast_signed_ne_zero {q m : ℕ} [Fact q.Prime] (hm1 : 1 ≤ m) (hmq : m < q) (b : Bool) :
    (if b then (m : ZMod q) else -(m : ZMod q)) ≠ 0 := by
  have hm0 : (m : ZMod q) ≠ 0 := by
    intro h0
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff m q).mp h0); omega
  cases b
  · simpa using neg_ne_zero.mpr hm0
  · simpa using hm0

/-- Exact complete 2-shift correlation bound for `pairedAbsDev E M₀` (`≤ 31 * c(M₀)⁴ * √p` under `hG4`!). -/
theorem complete_pairedAbsDev_corr_le {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (E : PrimeWeierstrassFixedGen p n) (hG4 : HasLangSheafGenus4Bound E)
    {M₀ : ℕ} (hM_n : M₀ < n) (hM_p : M₀ < p)
    {c : ZMod p} (hc : c ≠ 0) (ξ : ZMod p) :
    ‖∑ x : ZMod p, (ZMod.stdAddChar (ξ * x) : ℂ) *
        (pairedAbsDev E M₀ x : ℂ) * (pairedAbsDev E M₀ (x + c) : ℂ)‖ ≤
      31 * absSinMean M₀ ^ 4 * Real.sqrt (p : ℝ) := by
  let I : Finset (ℕ × Bool) := Finset.Icc 1 M₀ ×ˢ (Finset.univ : Finset Bool)
  -- Index set `ι = I ⊕ I ⊕ (I × I)` for the three parts `-c A_k`, `-c A_y`, and `A_k * A_y`:
  let S : Finset ((ℕ × Bool) ⊕ (ℕ × Bool) ⊕ ((ℕ × Bool) × (ℕ × Bool))) :=
    I.disjSum (I.disjSum (I ×ˢ I))
  let coeff1 : ℕ × Bool → ℝ := fun mb => (2 / Real.pi) / (4 * (mb.1 : ℝ) ^ 2 - 1)
  let w : ((ℕ × Bool) ⊕ (ℕ × Bool) ⊕ ((ℕ × Bool) × (ℕ × Bool))) → ℂ
    | Sum.inl mb => ((-(absSinMean M₀) * coeff1 mb : ℝ) : ℂ)
    | Sum.inr (Sum.inl mb) => ((-(absSinMean M₀) * coeff1 mb : ℝ) : ℂ)
    | Sum.inr (Sum.inr (mb₁, mb₂)) => ((coeff1 mb₁ * coeff1 mb₂ : ℝ) : ℂ)
  let α : ((ℕ × Bool) ⊕ (ℕ × Bool) ⊕ ((ℕ × Bool) × (ℕ × Bool))) → ZMod n
    | Sum.inl mb => if mb.2 then (mb.1 : ZMod n) else -(mb.1 : ZMod n)
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr (mb₁, _)) => if mb₁.2 then (mb₁.1 : ZMod n) else -(mb₁.1 : ZMod n)
  let η : ((ℕ × Bool) ⊕ (ℕ × Bool) ⊕ ((ℕ × Bool) × (ℕ × Bool))) → ZMod p
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl mb) => if mb.2 then (mb.1 : ZMod p) else -(mb.1 : ZMod p)
    | Sum.inr (Sum.inr (_, mb₂)) => if mb₂.2 then (mb₂.1 : ZMod p) else -(mb₂.1 : ZMod p)
  have hfreq_exp : ∀ k : ℕ,
      ((-(absSinMean M₀) * absSinOsc M₀ (Real.pi * ((k : ZMod n).val : ℝ) / (n : ℝ)) -
        (absSinMean M₀) * absSinOsc M₀ (Real.pi * ((E.ptY k).val : ℝ) / (p : ℝ)) +
        absSinOsc M₀ (Real.pi * ((k : ZMod n).val : ℝ) / (n : ℝ)) *
        absSinOsc M₀ (Real.pi * ((E.ptY k).val : ℝ) / (p : ℝ)) : ℝ) : ℂ) =
      ∑ i ∈ S, w i * (ZMod.stdAddChar (η i * E.ptY k) : ℂ) * (ZMod.stdAddChar (α i * (k : ZMod n)) : ℂ) := fun k => by
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg]
    rw [absSinOsc_eq_exp_sum (q := n) M₀ (k : ZMod n), absSinOsc_eq_exp_sum (q := p) M₀ (E.ptY k)]
    dsimp only [S]
    conv_rhs => rw [Finset.sum_disjSum, Finset.sum_disjSum]
    have h1 : -((absSinMean M₀ : ℝ) : ℂ) *
        ∑ mb ∈ I, ((coeff1 mb : ℝ) : ℂ) * (ZMod.stdAddChar ((if mb.2 then (mb.1 : ZMod n) else -(mb.1 : ZMod n)) * (k : ZMod n)) : ℂ) =
        ∑ mb ∈ I, w (Sum.inl mb) * (ZMod.stdAddChar (η (Sum.inl mb) * E.ptY k) : ℂ) *
          (ZMod.stdAddChar (α (Sum.inl mb) * (k : ZMod n)) : ℂ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun mb _ => ?_
      dsimp only [w, η, α]; simp only [zero_mul, AddChar.map_zero_eq_one, mul_one,
        Complex.ofReal_mul, Complex.ofReal_neg]; ring
    have h2 : -((absSinMean M₀ : ℝ) : ℂ) *
        ∑ mb ∈ I, ((coeff1 mb : ℝ) : ℂ) * (ZMod.stdAddChar ((if mb.2 then (mb.1 : ZMod p) else -(mb.1 : ZMod p)) * E.ptY k) : ℂ) =
        ∑ mb ∈ I, w (Sum.inr (Sum.inl mb)) * (ZMod.stdAddChar (η (Sum.inr (Sum.inl mb)) * E.ptY k) : ℂ) *
          (ZMod.stdAddChar (α (Sum.inr (Sum.inl mb)) * (k : ZMod n)) : ℂ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun mb _ => ?_
      dsimp only [w, η, α]; simp only [zero_mul, AddChar.map_zero_eq_one, mul_one,
        Complex.ofReal_mul, Complex.ofReal_neg]; ring
    have h3 : (∑ mb₁ ∈ I, ((coeff1 mb₁ : ℝ) : ℂ) * (ZMod.stdAddChar ((if mb₁.2 then (mb₁.1 : ZMod n) else -(mb₁.1 : ZMod n)) * (k : ZMod n)) : ℂ)) *
        (∑ mb₂ ∈ I, ((coeff1 mb₂ : ℝ) : ℂ) * (ZMod.stdAddChar ((if mb₂.2 then (mb₂.1 : ZMod p) else -(mb₂.1 : ZMod p)) * E.ptY k) : ℂ)) =
        ∑ p_mb ∈ I ×ˢ I, w (Sum.inr (Sum.inr p_mb)) *
          (ZMod.stdAddChar (η (Sum.inr (Sum.inr p_mb)) * E.ptY k) : ℂ) *
          (ZMod.stdAddChar (α (Sum.inr (Sum.inr p_mb)) * (k : ZMod n)) : ℂ) := by
      conv_rhs => rw [Finset.sum_product]
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun mb₁ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun mb₂ _ => ?_
      dsimp only [w, η, α]; simp only [Complex.ofReal_mul]; ring
    dsimp only [I, coeff1] at h1 h2 h3 ⊢
    linear_combination h1 + h2 + h3
  have hnz : ∀ i ∈ S, α i ≠ 0 ∨ η i ≠ 0 := by
    intro i hi
    rcases i with mb | (mb | ⟨mb₁, mb₂⟩)
    · left
      have hmb : mb ∈ I := by simpa [S] using hi
      have hm := Finset.mem_Icc.mp (Finset.mem_product.mp hmb).1
      exact natCast_signed_ne_zero hm.1 (lt_of_le_of_lt hm.2 hM_n) mb.2
    · right
      have hmb : mb ∈ I := by simpa [S] using hi
      have hm := Finset.mem_Icc.mp (Finset.mem_product.mp hmb).1
      exact natCast_signed_ne_zero hm.1 (lt_of_le_of_lt hm.2 hM_p) mb.2
    · right
      have hmb : (mb₁, mb₂) ∈ I ×ˢ I := by simpa [S] using hi
      have hm := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp hmb).2).1
      exact natCast_signed_ne_zero hm.1 (lt_of_le_of_lt hm.2 hM_p) mb₂.2
  have h4 := four_lift_sum_eq E (fun x => (pairedAbsDev E M₀ x : ℂ))
    (fun k => ((-(absSinMean M₀) * absSinOsc M₀ (Real.pi * ((k : ZMod n).val : ℝ) / (n : ℝ)) -
        (absSinMean M₀) * absSinOsc M₀ (Real.pi * ((E.ptY k).val : ℝ) / (p : ℝ)) +
        absSinOsc M₀ (Real.pi * ((k : ZMod n).val : ℝ) / (n : ℝ)) *
        absSinOsc M₀ (Real.pi * ((E.ptY k).val : ℝ) / (p : ℝ)) : ℝ) : ℂ))
    (fun x hv k hk => by rw [(pairedSine_two_lifts_exact E M₀ hv).2 k hk |>.2.2.1])
    (fun x hv => by simp [pairedAbsDev, hv]) c ξ
  have hbound := four_lift_trigonometric_pair_le E hG4 S w α η hnz hc ξ
  simp_rw [← hfreq_exp] at hbound
  rw [← h4, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num] at hbound
  -- Split `S` into `S_z` (`η = 0`, L¹ weight `c²`) and `S_nz` (`η ≠ 0`, L¹ weight `2 c²`):
  have hI_L1 : ∑ mb ∈ I, ‖((coeff1 mb : ℝ) : ℂ)‖ = absSinMean M₀ := absOsc_coeff_L1_eq M₀
  have hL1_z : ∑ mb ∈ I, ‖w (Sum.inl mb)‖ = absSinMean M₀ ^ 2 := by
    have hpt : ∀ mb ∈ I, ‖w (Sum.inl mb)‖ = absSinMean M₀ * ‖((coeff1 mb : ℝ) : ℂ)‖ := fun mb _ => by
      dsimp only [w]
      rw [Complex.ofReal_mul, Complex.ofReal_neg, norm_mul, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (absSinMean_nonneg M₀)]
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, hI_L1, sq]
  have hL1_nz1 : ∑ mb ∈ I, ‖w (Sum.inr (Sum.inl mb))‖ = absSinMean M₀ ^ 2 := by
    have hpt : ∀ mb ∈ I, ‖w (Sum.inr (Sum.inl mb))‖ = absSinMean M₀ * ‖((coeff1 mb : ℝ) : ℂ)‖ := fun mb _ => by
      dsimp only [w]
      rw [Complex.ofReal_mul, Complex.ofReal_neg, norm_mul, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (absSinMean_nonneg M₀)]
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, hI_L1, sq]
  have hL1_nz2 : ∑ p_mb ∈ I ×ˢ I, ‖w (Sum.inr (Sum.inr p_mb))‖ = absSinMean M₀ ^ 2 := by
    rw [Finset.sum_product]
    have hpt : ∀ mb₁ ∈ I, ∀ mb₂ ∈ I,
        ‖w (Sum.inr (Sum.inr (mb₁, mb₂)))‖ = ‖((coeff1 mb₁ : ℝ) : ℂ)‖ * ‖((coeff1 mb₂ : ℝ) : ℂ)‖ := fun _ _ _ _ => by
      dsimp only [w]; rw [Complex.ofReal_mul, norm_mul]
    calc ∑ mb₁ ∈ I, ∑ mb₂ ∈ I, ‖w (Sum.inr (Sum.inr (mb₁, mb₂)))‖
        = ∑ mb₁ ∈ I, ∑ mb₂ ∈ I, ‖((coeff1 mb₁ : ℝ) : ℂ)‖ * ‖((coeff1 mb₂ : ℝ) : ℂ)‖ :=
          Finset.sum_congr rfl fun mb₁ h₁ => Finset.sum_congr rfl fun mb₂ h₂ => hpt mb₁ h₁ mb₂ h₂
      _ = (∑ mb₁ ∈ I, ‖((coeff1 mb₁ : ℝ) : ℂ)‖) * (∑ mb₂ ∈ I, ‖((coeff1 mb₂ : ℝ) : ℂ)‖) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
      _ = absSinMean M₀ ^ 2 := by rw [hI_L1, sq]
  -- Evaluate double sum `∑ i ∈ S, ∑ j ∈ S, ‖w i‖ * ‖w j‖ * (if η i ≠ 0 ∨ η j ≠ 0 then 14 else 12) ≤ 124 * c⁴`!
  have hS_le : ∑ i ∈ S, ∑ j ∈ S, ‖w i‖ * ‖w j‖ * (if η i ≠ 0 ∨ η j ≠ 0 then (14 : ℝ) else 12) ≤
      124 * absSinMean M₀ ^ 4 := by
    have hpt_le : ∀ i ∈ S, ∀ j ∈ S,
        ‖w i‖ * ‖w j‖ * (if η i ≠ 0 ∨ η j ≠ 0 then (14 : ℝ) else 12) ≤
        ‖w i‖ * ‖w j‖ * (match i, j with | Sum.inl _, Sum.inl _ => (12 : ℝ) | _, _ => 14) := fun i _ j _ => by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      cases i <;> cases j
      · dsimp only [η]; simp
      · split_ifs <;> norm_num
      · split_ifs <;> norm_num
      · split_ifs <;> norm_num
    calc ∑ i ∈ S, ∑ j ∈ S, ‖w i‖ * ‖w j‖ * (if η i ≠ 0 ∨ η j ≠ 0 then (14 : ℝ) else 12)
        ≤ ∑ i ∈ S, ∑ j ∈ S, ‖w i‖ * ‖w j‖ * (match i, j with | Sum.inl _, Sum.inl _ => (12 : ℝ) | _, _ => 14) :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hpt_le i hi j hj
      _ = 12 * (∑ mb ∈ I, ‖w (Sum.inl mb)‖) * (∑ mb ∈ I, ‖w (Sum.inl mb)‖) +
          14 * (∑ mb ∈ I, ‖w (Sum.inl mb)‖) *
            ((∑ mb ∈ I, ‖w (Sum.inr (Sum.inl mb))‖) + (∑ p_mb ∈ I ×ˢ I, ‖w (Sum.inr (Sum.inr p_mb))‖)) +
          14 * ((∑ mb ∈ I, ‖w (Sum.inr (Sum.inl mb))‖) + (∑ p_mb ∈ I ×ˢ I, ‖w (Sum.inr (Sum.inr p_mb))‖)) *
            ((∑ mb ∈ I, ‖w (Sum.inl mb)‖) + (∑ mb ∈ I, ‖w (Sum.inr (Sum.inl mb))‖) +
             (∑ p_mb ∈ I ×ˢ I, ‖w (Sum.inr (Sum.inr p_mb))‖)) := by
          dsimp only [S]
          have hmul_const : ∀ {γ δ : Type} (A : Finset γ) (B : Finset δ) (f : γ → ℝ) (g : δ → ℝ) (c : ℝ),
              ∑ i ∈ A, ∑ j ∈ B, f i * g j * c = c * (∑ i ∈ A, f i) * (∑ j ∈ B, g j) := by
            intro _ _ A B f g c
            calc ∑ i ∈ A, ∑ j ∈ B, f i * g j * c
                = ∑ i ∈ A, (c * f i) * (∑ j ∈ B, g j) :=
                  Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
              _ = (∑ i ∈ A, c * f i) * (∑ j ∈ B, g j) := (Finset.sum_mul _ _ _).symm
              _ = c * (∑ i ∈ A, f i) * (∑ j ∈ B, g j) := by rw [← Finset.mul_sum]
          rw [Finset.sum_disjSum]
          simp only [Finset.sum_disjSum]
          have h11 := hmul_const I I (fun mb => ‖w (Sum.inl mb)‖) (fun mb => ‖w (Sum.inl mb)‖) 12
          have h12 := hmul_const I I (fun mb => ‖w (Sum.inl mb)‖) (fun mb => ‖w (Sum.inr (Sum.inl mb))‖) 14
          have h13 := hmul_const I (I ×ˢ I) (fun mb => ‖w (Sum.inl mb)‖) (fun p_mb => ‖w (Sum.inr (Sum.inr p_mb))‖) 14
          have h31 := hmul_const (I ×ˢ I) I (fun p_mb => ‖w (Sum.inr (Sum.inr p_mb))‖) (fun mb => ‖w (Sum.inl mb)‖) 14
          have h33 := hmul_const (I ×ˢ I) (I ×ˢ I) (fun p_mb => ‖w (Sum.inr (Sum.inr p_mb))‖) (fun p_mb => ‖w (Sum.inr (Sum.inr p_mb))‖) 14
          simp only [Finset.sum_add_distrib]
          rw [h11, h12, h13, h31, h33]; ring
      _ = 124 * absSinMean M₀ ^ 4 := by rw [hL1_z, hL1_nz2]; ring
  have hfin := hbound.trans (mul_le_mul_of_nonneg_right hS_le (Real.sqrt_nonneg _))
  linarith

/-- Exact complete single-curve sum bound for `pairedAbsDev E M₀` (`≤ (11 / 2) * c(M₀)² * √p` under `hE1`!). -/
theorem complete_pairedAbsDev_single_le {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (E : PrimeWeierstrassFixedGen p n) (hE1 : HasLangSheafEllipticBound E)
    {M₀ : ℕ} (hM_n : M₀ < n) (hM_p : M₀ < p) (ξ : ZMod p) :
    ‖∑ x : ZMod p, (ZMod.stdAddChar (ξ * x) : ℂ) * (pairedAbsDev E M₀ x : ℂ)‖ ≤
      (11 / 2 : ℝ) * absSinMean M₀ ^ 2 * Real.sqrt (p : ℝ) := by
  let I : Finset (ℕ × Bool) := Finset.Icc 1 M₀ ×ˢ (Finset.univ : Finset Bool)
  let S : Finset ((ℕ × Bool) ⊕ (ℕ × Bool) ⊕ ((ℕ × Bool) × (ℕ × Bool))) :=
    I.disjSum (I.disjSum (I ×ˢ I))
  let coeff1 : ℕ × Bool → ℝ := fun mb => (2 / Real.pi) / (4 * (mb.1 : ℝ) ^ 2 - 1)
  let w : ((ℕ × Bool) ⊕ (ℕ × Bool) ⊕ ((ℕ × Bool) × (ℕ × Bool))) → ℂ
    | Sum.inl mb => ((-(absSinMean M₀) * coeff1 mb : ℝ) : ℂ)
    | Sum.inr (Sum.inl mb) => ((-(absSinMean M₀) * coeff1 mb : ℝ) : ℂ)
    | Sum.inr (Sum.inr (mb₁, mb₂)) => ((coeff1 mb₁ * coeff1 mb₂ : ℝ) : ℂ)
  let α : ((ℕ × Bool) ⊕ (ℕ × Bool) ⊕ ((ℕ × Bool) × (ℕ × Bool))) → ZMod n
    | Sum.inl mb => if mb.2 then (mb.1 : ZMod n) else -(mb.1 : ZMod n)
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr (mb₁, _)) => if mb₁.2 then (mb₁.1 : ZMod n) else -(mb₁.1 : ZMod n)
  let η : ((ℕ × Bool) ⊕ (ℕ × Bool) ⊕ ((ℕ × Bool) × (ℕ × Bool))) → ZMod p
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl mb) => if mb.2 then (mb.1 : ZMod p) else -(mb.1 : ZMod p)
    | Sum.inr (Sum.inr (_, mb₂)) => if mb₂.2 then (mb₂.1 : ZMod p) else -(mb₂.1 : ZMod p)
  have hfreq_exp : ∀ k : ℕ,
      ((-(absSinMean M₀) * absSinOsc M₀ (Real.pi * ((k : ZMod n).val : ℝ) / (n : ℝ)) -
        (absSinMean M₀) * absSinOsc M₀ (Real.pi * ((E.ptY k).val : ℝ) / (p : ℝ)) +
        absSinOsc M₀ (Real.pi * ((k : ZMod n).val : ℝ) / (n : ℝ)) *
        absSinOsc M₀ (Real.pi * ((E.ptY k).val : ℝ) / (p : ℝ)) : ℝ) : ℂ) =
      ∑ i ∈ S, w i * (ZMod.stdAddChar (η i * E.ptY k) : ℂ) * (ZMod.stdAddChar (α i * (k : ZMod n)) : ℂ) := fun k => by
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg]
    rw [absSinOsc_eq_exp_sum (q := n) M₀ (k : ZMod n), absSinOsc_eq_exp_sum (q := p) M₀ (E.ptY k)]
    dsimp only [S]
    conv_rhs => rw [Finset.sum_disjSum, Finset.sum_disjSum]
    have h1 : -((absSinMean M₀ : ℝ) : ℂ) *
        ∑ mb ∈ I, ((coeff1 mb : ℝ) : ℂ) * (ZMod.stdAddChar ((if mb.2 then (mb.1 : ZMod n) else -(mb.1 : ZMod n)) * (k : ZMod n)) : ℂ) =
        ∑ mb ∈ I, w (Sum.inl mb) * (ZMod.stdAddChar (η (Sum.inl mb) * E.ptY k) : ℂ) *
          (ZMod.stdAddChar (α (Sum.inl mb) * (k : ZMod n)) : ℂ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun mb _ => ?_
      dsimp only [w, η, α]; simp only [zero_mul, AddChar.map_zero_eq_one, mul_one,
        Complex.ofReal_mul, Complex.ofReal_neg]; ring
    have h2 : -((absSinMean M₀ : ℝ) : ℂ) *
        ∑ mb ∈ I, ((coeff1 mb : ℝ) : ℂ) * (ZMod.stdAddChar ((if mb.2 then (mb.1 : ZMod p) else -(mb.1 : ZMod p)) * E.ptY k) : ℂ) =
        ∑ mb ∈ I, w (Sum.inr (Sum.inl mb)) * (ZMod.stdAddChar (η (Sum.inr (Sum.inl mb)) * E.ptY k) : ℂ) *
          (ZMod.stdAddChar (α (Sum.inr (Sum.inl mb)) * (k : ZMod n)) : ℂ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun mb _ => ?_
      dsimp only [w, η, α]; simp only [zero_mul, AddChar.map_zero_eq_one, mul_one,
        Complex.ofReal_mul, Complex.ofReal_neg]; ring
    have h3 : (∑ mb₁ ∈ I, ((coeff1 mb₁ : ℝ) : ℂ) * (ZMod.stdAddChar ((if mb₁.2 then (mb₁.1 : ZMod n) else -(mb₁.1 : ZMod n)) * (k : ZMod n)) : ℂ)) *
        (∑ mb₂ ∈ I, ((coeff1 mb₂ : ℝ) : ℂ) * (ZMod.stdAddChar ((if mb₂.2 then (mb₂.1 : ZMod p) else -(mb₂.1 : ZMod p)) * E.ptY k) : ℂ)) =
        ∑ p_mb ∈ I ×ˢ I, w (Sum.inr (Sum.inr p_mb)) *
          (ZMod.stdAddChar (η (Sum.inr (Sum.inr p_mb)) * E.ptY k) : ℂ) *
          (ZMod.stdAddChar (α (Sum.inr (Sum.inr p_mb)) * (k : ZMod n)) : ℂ) := by
      conv_rhs => rw [Finset.sum_product]
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun mb₁ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun mb₂ _ => ?_
      dsimp only [w, η, α]; simp only [Complex.ofReal_mul]; ring
    dsimp only [I, coeff1] at h1 h2 h3 ⊢
    linear_combination h1 + h2 + h3
  have hnz : ∀ i ∈ S, α i ≠ 0 ∨ η i ≠ 0 := by
    intro i hi
    rcases i with mb | (mb | ⟨mb₁, mb₂⟩)
    · left; have hmb : mb ∈ I := by simpa [S] using hi
      have hm := Finset.mem_Icc.mp (Finset.mem_product.mp hmb).1
      exact natCast_signed_ne_zero hm.1 (lt_of_le_of_lt hm.2 hM_n) mb.2
    · right; have hmb : mb ∈ I := by simpa [S] using hi
      have hm := Finset.mem_Icc.mp (Finset.mem_product.mp hmb).1
      exact natCast_signed_ne_zero hm.1 (lt_of_le_of_lt hm.2 hM_p) mb.2
    · right; have hmb : (mb₁, mb₂) ∈ I ×ˢ I := by simpa [S] using hi
      have hm := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp hmb).2).1
      exact natCast_signed_ne_zero hm.1 (lt_of_le_of_lt hm.2 hM_p) mb₂.2
  have h2 := two_lift_sum_eq E (fun x => (pairedAbsDev E M₀ x : ℂ))
    (fun k => ((-(absSinMean M₀) * absSinOsc M₀ (Real.pi * ((k : ZMod n).val : ℝ) / (n : ℝ)) -
        (absSinMean M₀) * absSinOsc M₀ (Real.pi * ((E.ptY k).val : ℝ) / (p : ℝ)) +
        absSinOsc M₀ (Real.pi * ((k : ZMod n).val : ℝ) / (n : ℝ)) *
        absSinOsc M₀ (Real.pi * ((E.ptY k).val : ℝ) / (p : ℝ)) : ℝ) : ℂ))
    (fun x hv k hk => by rw [(pairedSine_two_lifts_exact E M₀ hv).2 k hk |>.2.2.1])
    (fun x hv => by simp [pairedAbsDev, hv]) ξ
  have hbound := two_lift_trigonometric_single_le E hE1 S w α η hnz ξ
  simp_rw [← hfreq_exp] at hbound
  rw [← h2, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num] at hbound
  have hI_L1 : ∑ mb ∈ I, ‖((coeff1 mb : ℝ) : ℂ)‖ = absSinMean M₀ := absOsc_coeff_L1_eq M₀
  have hL1_z : ∑ mb ∈ I, ‖w (Sum.inl mb)‖ = absSinMean M₀ ^ 2 := by
    have hpt : ∀ mb ∈ I, ‖w (Sum.inl mb)‖ = absSinMean M₀ * ‖((coeff1 mb : ℝ) : ℂ)‖ := fun mb _ => by
      dsimp only [w]
      rw [Complex.ofReal_mul, Complex.ofReal_neg, norm_mul, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (absSinMean_nonneg M₀)]
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, hI_L1, sq]
  have hL1_nz1 : ∑ mb ∈ I, ‖w (Sum.inr (Sum.inl mb))‖ = absSinMean M₀ ^ 2 := by
    have hpt : ∀ mb ∈ I, ‖w (Sum.inr (Sum.inl mb))‖ = absSinMean M₀ * ‖((coeff1 mb : ℝ) : ℂ)‖ := fun mb _ => by
      dsimp only [w]
      rw [Complex.ofReal_mul, Complex.ofReal_neg, norm_mul, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (absSinMean_nonneg M₀)]
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, hI_L1, sq]
  have hL1_nz2 : ∑ p_mb ∈ I ×ˢ I, ‖w (Sum.inr (Sum.inr p_mb))‖ = absSinMean M₀ ^ 2 := by
    rw [Finset.sum_product]
    have hpt : ∀ mb₁ ∈ I, ∀ mb₂ ∈ I,
        ‖w (Sum.inr (Sum.inr (mb₁, mb₂)))‖ = ‖((coeff1 mb₁ : ℝ) : ℂ)‖ * ‖((coeff1 mb₂ : ℝ) : ℂ)‖ := fun _ _ _ _ => by
      dsimp only [w]; rw [Complex.ofReal_mul, norm_mul]
    calc ∑ mb₁ ∈ I, ∑ mb₂ ∈ I, ‖w (Sum.inr (Sum.inr (mb₁, mb₂)))‖
        = ∑ mb₁ ∈ I, ∑ mb₂ ∈ I, ‖((coeff1 mb₁ : ℝ) : ℂ)‖ * ‖((coeff1 mb₂ : ℝ) : ℂ)‖ :=
          Finset.sum_congr rfl fun mb₁ h₁ => Finset.sum_congr rfl fun mb₂ h₂ => hpt mb₁ h₁ mb₂ h₂
      _ = (∑ mb₁ ∈ I, ‖((coeff1 mb₁ : ℝ) : ℂ)‖) * (∑ mb₂ ∈ I, ‖((coeff1 mb₂ : ℝ) : ℂ)‖) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
      _ = absSinMean M₀ ^ 2 := by rw [hI_L1, sq]
  have hS_le : ∑ i ∈ S, ‖w i‖ * (if η i ≠ 0 then (4 : ℝ) else 3) ≤ 11 * absSinMean M₀ ^ 2 := by
    dsimp only [S]
    rw [Finset.sum_disjSum, Finset.sum_disjSum]
    have h1 : ∑ mb ∈ I, ‖w (Sum.inl mb)‖ * (if η (Sum.inl mb) ≠ 0 then (4 : ℝ) else 3) =
        3 * absSinMean M₀ ^ 2 := by
      simp only [η, ne_eq, not_true_eq_false, ↓reduceIte, ← Finset.sum_mul, hL1_z]; ring
    have h2 : ∑ mb ∈ I, ‖w (Sum.inr (Sum.inl mb))‖ * (if η (Sum.inr (Sum.inl mb)) ≠ 0 then (4 : ℝ) else 3) ≤
        4 * absSinMean M₀ ^ 2 := by
      calc _ ≤ ∑ mb ∈ I, ‖w (Sum.inr (Sum.inl mb))‖ * 4 :=
            Finset.sum_le_sum fun mb _ => mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (norm_nonneg _)
        _ = 4 * absSinMean M₀ ^ 2 := by rw [← Finset.sum_mul, hL1_nz1]; ring
    have h3 : ∑ p_mb ∈ I ×ˢ I, ‖w (Sum.inr (Sum.inr p_mb))‖ * (if η (Sum.inr (Sum.inr p_mb)) ≠ 0 then (4 : ℝ) else 3) ≤
        4 * absSinMean M₀ ^ 2 := by
      calc _ ≤ ∑ p_mb ∈ I ×ˢ I, ‖w (Sum.inr (Sum.inr p_mb))‖ * 4 :=
            Finset.sum_le_sum fun p_mb _ => mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (norm_nonneg _)
        _ = 4 * absSinMean M₀ ^ 2 := by rw [← Finset.sum_mul, hL1_nz2]; ring
    linarith
  have hfin := hbound.trans (mul_le_mul_of_nonneg_right hS_le (Real.sqrt_nonneg _))
  linarith

/-- Exact complete single-curve sum bound for `pairedSineSqDev` (`≤ (11 / 8) * √p` under `hE1`!). -/
theorem complete_pairedSineSqDev_single_le {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (E : PrimeWeierstrassFixedGen p n) (hE1 : HasLangSheafEllipticBound E) (ξ : ZMod p) :
    ‖∑ x : ZMod p, (ZMod.stdAddChar (ξ * x) : ℂ) * (pairedSineSqDev E x : ℂ)‖ ≤
      (11 / 8 : ℝ) * Real.sqrt (p : ℝ) := by
  let B : Finset Bool := Finset.univ
  let S : Finset (Bool ⊕ Bool ⊕ (Bool × Bool)) := B.disjSum (B.disjSum (B ×ˢ B))
  let w : (Bool ⊕ Bool ⊕ (Bool × Bool)) → ℂ
    | Sum.inl _ => (-1 / 8 : ℂ)
    | Sum.inr (Sum.inl _) => (-1 / 8 : ℂ)
    | Sum.inr (Sum.inr _) => (1 / 16 : ℂ)
  let α : (Bool ⊕ Bool ⊕ (Bool × Bool)) → ZMod n
    | Sum.inl b => if b then 1 else -1
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr (b₁, _)) => if b₁ then 1 else -1
  let η : (Bool ⊕ Bool ⊕ (Bool × Bool)) → ZMod p
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl b) => if b then 1 else -1
    | Sum.inr (Sum.inr (_, b₂)) => if b₂ then 1 else -1
  have hfreq_exp : ∀ k : ℕ,
      (((-Real.cos (2 * Real.pi * ((k : ZMod n).val : ℝ) / (n : ℝ)) -
         Real.cos (2 * Real.pi * ((E.ptY k).val : ℝ) / (p : ℝ)) +
         Real.cos (2 * Real.pi * ((k : ZMod n).val : ℝ) / (n : ℝ)) *
         Real.cos (2 * Real.pi * ((E.ptY k).val : ℝ) / (p : ℝ))) / 4 : ℝ) : ℂ) =
      ∑ i ∈ S, w i * (ZMod.stdAddChar (η i * E.ptY k) : ℂ) * (ZMod.stdAddChar (α i * (k : ZMod n)) : ℂ) := fun k => by
    have hc1 := cos_two_pi_mul_eq_exp (q := n) 1 (k : ZMod n)
    have hc2 := cos_two_pi_mul_eq_exp (q := p) 1 (E.ptY k)
    simp only [Nat.cast_one, mul_one] at hc1 hc2
    simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_neg, Complex.ofReal_ofNat]
    rw [hc1, hc2]
    dsimp only [S, B]
    rw [Finset.sum_disjSum, Finset.sum_disjSum, Finset.sum_product]
    simp only [Fintype.sum_bool, w, α, η, ↓reduceIte, Bool.false_eq_true, zero_mul,
      AddChar.map_zero_eq_one, mul_one]
    ring
  have h1n : (1 : ZMod n) ≠ 0 := one_ne_zero
  have h1p : (1 : ZMod p) ≠ 0 := one_ne_zero
  have hnz : ∀ i ∈ S, α i ≠ 0 ∨ η i ≠ 0 := fun i _ => by
    rcases i with b | (b | ⟨b₁, b₂⟩)
    · left; cases b <;> simp [α, h1n]
    · right; cases b <;> simp [η, h1p]
    · right; cases b₂ <;> simp [η, h1p]
  have h2 := two_lift_sum_eq E (fun x => (pairedSineSqDev E x : ℂ))
    (fun k => (((-Real.cos (2 * Real.pi * ((k : ZMod n).val : ℝ) / (n : ℝ)) -
         Real.cos (2 * Real.pi * ((E.ptY k).val : ℝ) / (p : ℝ)) +
         Real.cos (2 * Real.pi * ((k : ZMod n).val : ℝ) / (n : ℝ)) *
         Real.cos (2 * Real.pi * ((E.ptY k).val : ℝ) / (p : ℝ))) / 4 : ℝ) : ℂ))
    (fun x hv k hk => by rw [(pairedSine_two_lifts_exact E 0 hv).2 k hk |>.2.1])
    (fun x hv => by simp [pairedSineSqDev, hv]) ξ
  have hbound := two_lift_trigonometric_single_le E hE1 S w α η hnz ξ
  simp_rw [← hfreq_exp] at hbound
  rw [← h2, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num] at hbound
  have hS_le : ∑ i ∈ S, ‖w i‖ * (if η i ≠ 0 then (4 : ℝ) else 3) ≤ 11 / 4 := by
    dsimp only [S, B]
    rw [Finset.sum_disjSum, Finset.sum_disjSum, Finset.sum_product]
    simp only [Fintype.sum_bool, w, η]
    have h18 : ‖(-1 / 8 : ℂ)‖ = 1 / 8 := by norm_num
    have h16 : ‖(1 / 16 : ℂ)‖ = 1 / 16 := by norm_num
    rw [h18, h16]
    have hif1 : (if (0 : ZMod p) ≠ 0 then (4 : ℝ) else 3) = 3 := by simp
    have hif2 : (if (1 : ZMod p) ≠ 0 then (4 : ℝ) else 3) = 4 := by simp [h1p]
    have hif3 : (if (-1 : ZMod p) ≠ 0 then (4 : ℝ) else 3) = 4 := by simp [h1p]
    simp only [↓reduceIte, Bool.false_eq_true, hif1, hif2, hif3]
    norm_num
  have hfin := hbound.trans (mul_le_mul_of_nonneg_right hS_le (Real.sqrt_nonneg _))
  linarith

/-- Complete 2-shift & single-curve correlation bounds for bonus `singleCosineVal` (`g_min`, `η = 0`!). -/
theorem complete_singleCosine_bounds {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (E : PrimeWeierstrassFixedGen p n) (hG4 : HasLangSheafGenus4Bound E) (hE1 : HasLangSheafEllipticBound E)
    {M₀ : ℕ} (hM_n : M₀ < n) :
    (∀ {c : ZMod p}, c ≠ 0 → ∀ ξ : ZMod p,
      ‖∑ x : ZMod p, (ZMod.stdAddChar (ξ * x) : ℂ) * (singleCosineVal E x : ℂ) * (singleCosineVal E (x + c) : ℂ)‖ ≤
        3 * Real.sqrt (p : ℝ)) ∧
    (∀ {c : ZMod p}, c ≠ 0 → ∀ ξ : ZMod p,
      ‖∑ x : ZMod p, (ZMod.stdAddChar (ξ * x) : ℂ) * (singleCosineAbsDev E M₀ x : ℂ) * (singleCosineAbsDev E M₀ (x + c) : ℂ)‖ ≤
        3 * absSinMean M₀ ^ 2 * Real.sqrt (p : ℝ)) ∧
    (∀ ξ : ZMod p,
      ‖∑ x : ZMod p, (ZMod.stdAddChar (ξ * x) : ℂ) * (singleCosineVal E x : ℂ)‖ ≤
        (3 / 2 : ℝ) * Real.sqrt (p : ℝ)) ∧
    (∀ ξ : ZMod p,
      ‖∑ x : ZMod p, (ZMod.stdAddChar (ξ * x) : ℂ) * (singleCosineSqDev E x : ℂ)‖ ≤
        (3 / 4 : ℝ) * Real.sqrt (p : ℝ)) ∧
    (∀ ξ : ZMod p,
      ‖∑ x : ZMod p, (ZMod.stdAddChar (ξ * x) : ℂ) * (singleCosineAbsDev E M₀ x : ℂ)‖ ≤
        (3 / 2 : ℝ) * absSinMean M₀ * Real.sqrt (p : ℝ)) := by
  have hn3 : 3 ≤ n := E.hn3
  have h1n : (1 : ZMod n) ≠ 0 := one_ne_zero
  -- 1) & 3): `singleCosineVal`
  let Sb : Finset Bool := Finset.univ
  let wb : Bool → ℂ := fun _ => (1 / 2 : ℂ)
  let αb : Bool → ZMod n := fun b => if b then halfFreq n else -(halfFreq n)
  let ηb : Bool → ZMod p := fun _ => 0
  have hcb_exp : ∀ k : ℕ, ((cosineMask n (k : ZMod n) : ℝ) : ℂ) =
      ∑ b ∈ Sb, wb b * (ZMod.stdAddChar (ηb b * E.ptY k) : ℂ) * (ZMod.stdAddChar (αb b * (k : ZMod n)) : ℂ) := fun k => by
    rw [cosineMask_eq_exp (k : ZMod n)]; simp [Sb, wb, αb, ηb]
  have hαb_nz : ∀ b ∈ Sb, αb b ≠ 0 ∨ ηb b ≠ 0 := fun b _ => Or.inl (by
    cases b <;> simp [αb, halfFreq_ne_zero hn3])
  -- 2) & 5): `singleCosineAbsDev`
  let I : Finset (ℕ × Bool) := Finset.Icc 1 M₀ ×ˢ (Finset.univ : Finset Bool)
  let wD : ℕ × Bool → ℂ := fun mb => ((-((-1 : ℝ) ^ mb.1) * ((2 / Real.pi) / (4 * (mb.1 : ℝ) ^ 2 - 1)) : ℝ) : ℂ)
  let αD : ℕ × Bool → ZMod n := fun mb => if mb.2 then (mb.1 : ZMod n) else -(mb.1 : ZMod n)
  let ηD : ℕ × Bool → ZMod p := fun _ => 0
  have hD_exp : ∀ k : ℕ, ((-(absCosOsc M₀ (Real.pi * ((k : ZMod n).val : ℝ) / (n : ℝ))) : ℝ) : ℂ) =
      ∑ mb ∈ I, wD mb * (ZMod.stdAddChar (ηD mb * E.ptY k) : ℂ) * (ZMod.stdAddChar (αD mb * (k : ZMod n)) : ℂ) := fun k => by
    rw [Complex.ofReal_neg, absCosOsc_eq_exp_sum (q := n) M₀ (k : ZMod n), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun mb _ => ?_
    dsimp only [wD, αD, ηD]; simp only [zero_mul, AddChar.map_zero_eq_one, mul_one,
      Complex.ofReal_mul, Complex.ofReal_neg]; ring
  have hαD_nz : ∀ mb ∈ I, αD mb ≠ 0 ∨ ηD mb ≠ 0 := fun mb hmb => Or.inl (by
    have hm := Finset.mem_Icc.mp (Finset.mem_product.mp hmb).1
    exact natCast_signed_ne_zero hm.1 (lt_of_le_of_lt hm.2 hM_n) mb.2)
  have hD_L1 : ∑ mb ∈ I, ‖wD mb‖ = absSinMean M₀ := by
    rw [← absOsc_coeff_L1_eq M₀]
    refine Finset.sum_congr rfl fun mb _ => ?_
    dsimp only [wD]
    rw [Complex.ofReal_mul, Complex.ofReal_neg, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  -- 4): `singleCosineSqDev`
  let wS : Bool → ℂ := fun _ => (1 / 4 : ℂ)
  let αS : Bool → ZMod n := fun b => if b then 1 else -1
  have hS_exp : ∀ k : ℕ, (((1 / 2 : ℝ) * Real.cos (2 * Real.pi * ((k : ZMod n).val : ℝ) / (n : ℝ)) : ℝ) : ℂ) =
      ∑ b ∈ Sb, wS b * (ZMod.stdAddChar (ηb b * E.ptY k) : ℂ) * (ZMod.stdAddChar (αS b * (k : ZMod n)) : ℂ) := fun k => by
    have hc := cos_two_pi_mul_eq_exp (q := n) 1 (k : ZMod n)
    simp only [Nat.cast_one, mul_one] at hc
    rw [Complex.ofReal_mul, hc]; simp [Sb, wS, αS, ηb]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c hc ξ
    have h4 := four_lift_sum_eq E (fun x => (singleCosineVal E x : ℂ)) (fun k => ((cosineMask n (k : ZMod n) : ℝ) : ℂ))
      (fun x hv k hk => by rw [(pairedSine_two_lifts_exact E M₀ hv).2 k hk |>.2.2.2.1])
      (fun x hv => by simp [singleCosineVal, hv]) c ξ
    have hb := four_lift_trigonometric_pair_le E hG4 Sb wb αb ηb hαb_nz hc ξ
    simp_rw [← hcb_exp] at hb
    rw [← h4, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num] at hb
    have hsum : ∑ i ∈ Sb, ∑ j ∈ Sb, ‖wb i‖ * ‖wb j‖ * (if ηb i ≠ 0 ∨ ηb j ≠ 0 then (14 : ℝ) else 12) = 12 := by
      simp [Sb, wb, ηb]; norm_num
    rw [hsum] at hb; linarith
  · intro c hc ξ
    have h4 := four_lift_sum_eq E (fun x => (singleCosineAbsDev E M₀ x : ℂ))
      (fun k => ((-(absCosOsc M₀ (Real.pi * ((k : ZMod n).val : ℝ) / (n : ℝ))) : ℝ) : ℂ))
      (fun x hv k hk => by rw [(pairedSine_two_lifts_exact E M₀ hv).2 k hk |>.2.2.2.2.2])
      (fun x hv => by simp [singleCosineAbsDev, hv]) c ξ
    have hb := four_lift_trigonometric_pair_le E hG4 I wD αD ηD hαD_nz hc ξ
    simp_rw [← hD_exp] at hb
    rw [← h4, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num] at hb
    have hsum : ∑ i ∈ I, ∑ j ∈ I, ‖wD i‖ * ‖wD j‖ * (if ηD i ≠ 0 ∨ ηD j ≠ 0 then (14 : ℝ) else 12) =
        12 * absSinMean M₀ ^ 2 := by
      simp only [ηD, ne_eq, not_true_eq_false, or_self, ↓reduceIte, ← Finset.sum_mul, ← Finset.mul_sum, hD_L1]; ring
    rw [hsum] at hb; linarith
  · intro ξ
    have h2 := two_lift_sum_eq E (fun x => (singleCosineVal E x : ℂ)) (fun k => ((cosineMask n (k : ZMod n) : ℝ) : ℂ))
      (fun x hv k hk => by rw [(pairedSine_two_lifts_exact E M₀ hv).2 k hk |>.2.2.2.1])
      (fun x hv => by simp [singleCosineVal, hv]) ξ
    have hb := two_lift_trigonometric_single_le E hE1 Sb wb αb ηb hαb_nz ξ
    simp_rw [← hcb_exp] at hb
    rw [← h2, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num] at hb
    have hsum : ∑ i ∈ Sb, ‖wb i‖ * (if ηb i ≠ 0 then (4 : ℝ) else 3) = 3 := by simp [Sb, wb, ηb]
    rw [hsum] at hb; linarith
  · intro ξ
    have h2 := two_lift_sum_eq E (fun x => (singleCosineSqDev E x : ℂ))
      (fun k => (((1 / 2 : ℝ) * Real.cos (2 * Real.pi * ((k : ZMod n).val : ℝ) / (n : ℝ)) : ℝ) : ℂ))
      (fun x hv k hk => by rw [(pairedSine_two_lifts_exact E M₀ hv).2 k hk |>.2.2.2.2.1])
      (fun x hv => by simp [singleCosineSqDev, hv]) ξ
    have hb := two_lift_trigonometric_single_le E hE1 Sb wS αS ηb (fun b _ => Or.inl (by cases b <;> simp [αS, h1n])) ξ
    simp_rw [← hS_exp] at hb
    rw [← h2, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num] at hb
    have hsum : ∑ i ∈ Sb, ‖wS i‖ * (if ηb i ≠ 0 then (4 : ℝ) else 3) = 3 / 2 := by simp [Sb, wS, ηb]; norm_num
    rw [hsum] at hb; linarith
  · intro ξ
    have h2 := two_lift_sum_eq E (fun x => (singleCosineAbsDev E M₀ x : ℂ))
      (fun k => ((-(absCosOsc M₀ (Real.pi * ((k : ZMod n).val : ℝ) / (n : ℝ))) : ℝ) : ℂ))
      (fun x hv k hk => by rw [(pairedSine_two_lifts_exact E M₀ hv).2 k hk |>.2.2.2.2.2])
      (fun x hv => by simp [singleCosineAbsDev, hv]) ξ
    have hb := two_lift_trigonometric_single_le E hE1 I wD αD ηD hαD_nz ξ
    simp_rw [← hD_exp] at hb
    rw [← h2, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num] at hb
    have hsum : ∑ i ∈ I, ‖wD i‖ * (if ηD i ≠ 0 then (4 : ℝ) else 3) = 3 * absSinMean M₀ := by
      simp only [ηD, ne_eq, not_true_eq_false, ↓reduceIte, ← Finset.sum_mul, hD_L1]; ring
    rw [hsum] at hb; linarith

/-! ### 3B. Generic Frequency-Split Gershgorin Operator-Norm Driver -/

/-- Generic Gershgorin operator-norm driver for ANY real function `g : ZMod p → ℝ` evaluated on `boxX p a b`:
if every column AP `I` of length `2^a` satisfies `∑_{x ∈ I} g(x)² ≤ D_col` and every nonzero shift `c ≠ 0`
satisfies `‖∑_x e_p(ξ x) g(x) g(x + c)‖ ≤ C_off`, then
`HasOpNormLe (Matrix.of fun u v => g (boxX p a b u v)) (√(D_col + 2^b * C_off * (P_off^*(p, 2^b) + 2^a / p)))`! -/
private lemma boxX_mat_hasOpNormLe_of_complete_corr {p a b : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hb2 : 2 ≤ b) (hbound : 2 ^ (a + b) < p) (h2Yp : 2 * 2 ^ b < p)
    (g : ZMod p → ℝ) {D_col C_off : ℝ} (hD_nn : 0 ≤ D_col) (hC_nn : 0 ≤ C_off)
    (hDiag : ∀ I : Finset (ZMod p), IsArithProgression I → I.card = 2 ^ a → ∑ x ∈ I, g x ^ 2 ≤ D_col)
    (hOff : ∀ (c : ZMod p), c ≠ 0 → ∀ ξ : ZMod p,
      ‖∑ x : ZMod p, (ZMod.stdAddChar (ξ * x) : ℂ) * (g x : ℂ) * (g (x + c) : ℂ)‖ ≤ C_off) :
    HasOpNormLe (Matrix.of fun (u : Fin (2 ^ a)) (v : Fin (2 ^ b)) => g (boxX p a b u v))
      (Real.sqrt (D_col + (2 ^ b : ℝ) * (C_off * (PoffStar p (2 ^ b) + (2 ^ a : ℝ) / (p : ℝ))))) := by
  have hY4 : 4 ≤ 2 ^ b := by calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb2
  have h4Y : 4 ∣ 2 ^ b := ⟨2 ^ (b - 2), by conv_lhs => rw [show b = 2 + (b - 2) by omega, pow_add]; norm_num⟩
  have hXYp : 2 ^ a * 2 ^ b < p := by rw [← pow_add]; exact hbound
  obtain ⟨hcol, hsh, hsh_ne, _⟩ := boxX_col_and_full_props hbound
  have hPoff_nn : 0 ≤ PoffStar p (2 ^ b) := by
    unfold PoffStar
    have hgt : 1 < 2 * (p : ℝ) / ((2 ^ b : ℕ) : ℝ) := by
      rw [one_lt_div (by positivity)]; exact_mod_cast (show 2 ^ b < 2 * p by omega)
    have : 0 ≤ Real.log (2 * (p : ℝ) / ((2 ^ b : ℕ) : ℝ)) := Real.log_nonneg hgt.le
    positivity
  have hPF_nn : 0 ≤ C_off * (PoffStar p (2 ^ b) + (2 ^ a : ℝ) / (p : ℝ)) := by positivity
  exact hasOpNormLe_of_gram_gershgorin (Matrix.of fun (u : Fin (2 ^ a)) (v : Fin (2 ^ b)) => g (boxX p a b u v))
    (D := D_col) (R := (2 ^ b : ℝ) * (C_off * (PoffStar p (2 ^ b) + (2 ^ a : ℝ) / (p : ℝ))))
    (by positivity)
    (fun v => by
      obtain ⟨hAP, hcard, hinj⟩ := hcol v
      let I : Finset (ZMod p) := Finset.univ.image (fun u : Fin (2 ^ a) => boxX p a b u v)
      have hsum : ∑ u : Fin (2 ^ a), g (boxX p a b u v) * g (boxX p a b u v) = ∑ x ∈ I, g x ^ 2 := by
        dsimp only [I]; rw [Finset.sum_image hinj]; simp_rw [sq]
      simpa [Matrix.of_apply, hsum] using hDiag I hAP hcard)
    (fun v₁ => by
      have hpt : ∀ v₂ ∈ (Finset.univ : Finset (Fin (2 ^ b))).erase v₁,
          |∑ u : Fin (2 ^ a), g (boxX p a b u v₁) * g (boxX p a b u v₂)| ≤
            C_off * (PoffStar p (2 ^ b) + (2 ^ a : ℝ) / (p : ℝ)) := fun v₂ hv₂ => by
        have hne : v₁ ≠ v₂ := (Finset.ne_of_mem_erase hv₂).symm
        let c : ZMod p := ((v₂.val : ZMod p) - (v₁.val : ZMod p)) * ((2 ^ a : ℕ) : ZMod p)
        have hc : c ≠ 0 := hsh_ne hne
        obtain ⟨hAP, hcard, hinj⟩ := hcol v₁
        let I : Finset (ZMod p) := Finset.univ.image (fun u : Fin (2 ^ a) => boxX p a b u v₁)
        have hsum : ∑ u : Fin (2 ^ a), g (boxX p a b u v₁) * g (boxX p a b u v₂) = ∑ x ∈ I, g x * g (x + c) := by
          dsimp only [I]; rw [Finset.sum_image hinj]
          refine Finset.sum_congr rfl fun u _ => by simp only [hsh u v₁ v₂, c]
        rw [hsum]
        have hfs := (indicatorFourierSum_freqSplit_le hp5 hY4 h4Y h2Yp hAP (by rw [hcard]; exact hXYp)).1
        have hcomp := interval_completion_split (fun x => (g x : ℂ) * (g (x + c) : ℂ)) I
          (by simpa [mul_assoc] using hOff c hc 0)
          (fun ξ _ => by simpa [mul_assoc] using hOff c hc ξ) hfs hC_nn
        have hnorm : ‖∑ x ∈ I, (g x : ℂ) * (g (x + c) : ℂ)‖ = |∑ x ∈ I, g x * g (x + c)| := by
          have hcast : ∑ x ∈ I, (g x : ℂ) * (g (x + c) : ℂ) = ((∑ x ∈ I, g x * g (x + c) : ℝ) : ℂ) := by
            rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun x _ => by rw [Complex.ofReal_mul]
          rw [hcast, Complex.norm_real, Real.norm_eq_abs]
        rw [hnorm, hcard] at hcomp; push_cast at hcomp; linarith
      calc ∑ v₂ ∈ (Finset.univ : Finset (Fin (2 ^ b))).erase v₁,
              |∑ u : Fin (2 ^ a), (Matrix.of fun (u : Fin (2 ^ a)) (v : Fin (2 ^ b)) => g (boxX p a b u v)) u v₁ *
                (Matrix.of fun (u : Fin (2 ^ a)) (v : Fin (2 ^ b)) => g (boxX p a b u v)) u v₂|
          ≤ ∑ _v₂ ∈ (Finset.univ : Finset (Fin (2 ^ b))).erase v₁,
              (C_off * (PoffStar p (2 ^ b) + (2 ^ a : ℝ) / (p : ℝ))) := Finset.sum_le_sum hpt
        _ = ((2 ^ b - 1 : ℕ) : ℝ) * (C_off * (PoffStar p (2 ^ b) + (2 ^ a : ℝ) / (p : ℝ))) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v₁), Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (2 ^ b : ℝ) * (C_off * (PoffStar p (2 ^ b) + (2 ^ a : ℝ) / (p : ℝ))) := by
            have hle : ((2 ^ b - 1 : ℕ) : ℝ) ≤ (2 ^ b : ℝ) := by exact_mod_cast Nat.sub_le (2 ^ b) 1
            exact mul_le_mul_of_nonneg_right hle hPF_nn)

/-- Helper: converting `HasOpNormLe M (√(D + 2^b * R))` into normalized bound `HasOpNormLe M (u * √(2^a * 2^b))`
when `D / 2^a / 2^b + R / 2^a ≤ u²`! -/
private lemma hasOpNormLe_of_sq_norm_bound {a b : ℕ}
    {M : Matrix (Fin (2 ^ a)) (Fin (2 ^ b)) ℝ} {S u : ℝ}
    (hu_nn : 0 ≤ u) (hM : HasOpNormLe M (Real.sqrt S))
    (hS_le : S ≤ u ^ 2 * ((2 ^ a : ℝ) * (2 ^ b : ℝ))) :
    HasOpNormLe M (u * Real.sqrt ((2 ^ a : ℝ) * (2 ^ b : ℝ))) := by
  have hB : Real.sqrt S ≤ u * Real.sqrt ((2 ^ a : ℝ) * (2 ^ b : ℝ)) := by
    calc Real.sqrt S ≤ Real.sqrt (u ^ 2 * ((2 ^ a : ℝ) * (2 ^ b : ℝ))) := Real.sqrt_le_sqrt hS_le
      _ = u * Real.sqrt ((2 ^ a : ℝ) * (2 ^ b : ℝ)) := by
          rw [Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq hu_nn]
  refine ⟨by positivity, fun v => (hM.2 v).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) hB 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Helper: unconditional Weil valid-count upper bound on any column AP `I` of length `2^a`:
`∑_{x ∈ I} 1_V(x) ≤ 2^a / 2 + (3 / 2) √p * P^*(p, 2^b)`. -/
private lemma col_valid_sum_le {p n a b : ℕ} [Fact p.Prime] [Fact n.Prime]
    (E : PrimeWeierstrassFixedGen p n) (hb2 : 2 ≤ b) (hbound : 2 ^ (a + b) < p) (h2Yp : 2 * 2 ^ b < p)
    {I : Finset (ZMod p)} (hI : IsArithProgression I) (hcard : I.card = 2 ^ a) :
    ∑ x ∈ I, (if E.isValidX x then (1 : ℝ) else 0) ≤
      (2 ^ a : ℝ) / 2 + (3 / 2 : ℝ) * Real.sqrt (p : ℝ) * PStar p (2 ^ b) := by
  have hY4 : 4 ≤ 2 ^ b := by calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb2
  have h4Y : 4 ∣ 2 ^ b := ⟨2 ^ (b - 2), by conv_lhs => rw [show b = 2 + (b - 2) by omega, pow_add]; norm_num⟩
  have hXYp : I.card * 2 ^ b < p := by rw [hcard, ← pow_add]; exact hbound
  simp_rw [E.validIndicator_eq_half_one_add_chi, add_div, Finset.sum_add_distrib, Finset.sum_const,
    hcard, nsmul_eq_mul, ← Finset.sum_div]
  have hchi := (weierstrass_chi_interval_freqSplit_le E.hp5 E.a_c E.b_c hY4 h4Y h2Yp hI hXYp).1
  have hhi := (abs_le.mp hchi).2
  push_cast; linarith

/-- Helper: single-curve interval bound from complete sum bound `≤ M` on a column AP `I` of length `2^a`:
`|∑_{x ∈ I} f x| ≤ M * P^*(p, 2^b)`. -/
private lemma col_single_sum_le {p a b : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hb2 : 2 ≤ b) (hbound : 2 ^ (a + b) < p) (h2Yp : 2 * 2 ^ b < p)
    (f : ZMod p → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hAll : ∀ ξ : ZMod p, ‖∑ x : ZMod p, (ZMod.stdAddChar (ξ * x) : ℂ) * (f x : ℂ)‖ ≤ M)
    {I : Finset (ZMod p)} (hI : IsArithProgression I) (hcard : I.card = 2 ^ a) :
    |∑ x ∈ I, f x| ≤ M * PStar p (2 ^ b) := by
  have hY4 : 4 ≤ 2 ^ b := by calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb2
  have h4Y : 4 ∣ 2 ^ b := ⟨2 ^ (b - 2), by conv_lhs => rw [show b = 2 + (b - 2) by omega, pow_add]; norm_num⟩
  have hXYp : I.card * 2 ^ b < p := by rw [hcard, ← pow_add]; exact hbound
  have hfs := indicatorFourierSum_freqSplit_le hp5 hY4 h4Y h2Yp hI hXYp
  have hcomp := interval_completion_split (fun x => (f x : ℂ)) I
    (by simpa using hAll 0) (fun ξ _ => hAll ξ) hfs.1 hM
  rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs] at hcomp
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hhalf : (I.card : ℝ) / (p : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hp_pos two_pos]
    have : 2 * I.card ≤ I.card * 2 ^ b := by calc 2 * I.card = I.card * 2 := by ring
      _ ≤ I.card * 2 ^ b := Nat.mul_le_mul_left I.card (by omega)
    have h2I : (2 : ℝ) * (I.card : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 2 * I.card ≤ p by omega)
    linarith
  unfold PStar; nlinarith

/-! ### 3C. Common `secp256k1` Concrete Enclosures (`M₀ = 10000`) & Flagships 1, 2, 3, and 5! -/

/-- Exact rational enclosures for `secp256k1` (`p, n`, `M₀ = 10000`, `absSinMean 10000`, `PoffStar`, `PStar`, `stairConst`). -/
private lemma secp256k1_common_enclosures :
    (2 ^ 255 < Secp256k1.p) ∧ (Secp256k1.p < 2 ^ 256) ∧
    (10000 < Secp256k1.n) ∧ (10000 < Secp256k1.p) ∧
    (Real.sqrt (Secp256k1.p : ℝ) ≤ (2 ^ 128 : ℝ)) ∧
    ((63658 / 100000 : ℝ) ≤ absSinMean 10000) ∧ (absSinMean 10000 ≤ (63659 / 100000 : ℝ)) ∧
    (PoffStar Secp256k1.p (2 ^ 58) ≤ 889 / 10) ∧ (PStar Secp256k1.p (2 ^ 58) ≤ 894 / 10) ∧
    (PoffStar Secp256k1.p (2 ^ 59) ≤ 885 / 10) ∧ (PStar Secp256k1.p (2 ^ 59) ≤ 890 / 10) ∧
    (PoffStar Secp256k1.p (2 ^ 94) + (2 ^ 161 : ℝ) / (Secp256k1.p : ℝ) ≤ 73) ∧
    ((2 / Real.pi) * Real.log (Secp256k1.p : ℝ) + 17 / 10 ≤ 115) ∧
    (stairConst (2 ^ 58) ≤ 2666 / 100) ∧ (stairConst (2 ^ 59) ≤ 2710 / 100) := by
  have hp_lo : 2 ^ 255 < Secp256k1.p := by decide
  have hp_hi : Secp256k1.p < 2 ^ 256 := by decide
  have hn_M : 10000 < Secp256k1.n := by decide
  have hp_M : 10000 < Secp256k1.p := by decide
  have hsqP : Real.sqrt (Secp256k1.p : ℝ) ≤ (2 ^ 128 : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    have : Secp256k1.p ≤ (2 ^ 128) ^ 2 := by decide
    exact_mod_cast this
  have hpi_lo : (314159265358979323846 / 10 ^ 20 : ℝ) < Real.pi := by linarith [Real.pi_gt_d20]
  have hpi_hi : Real.pi < (314159265358979323847 / 10 ^ 20 : ℝ) := by linarith [Real.pi_lt_d20]
  have hln2_hi : Real.log 2 < (69314718055994530942 / 10 ^ 20 : ℝ) := log_two_lt_d20
  have h2pi_hi : 2 / Real.pi ≤ 2 / (314159265358979323846 / 10 ^ 20 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi_lo.le
  have h2pi_lo : 2 / (314159265358979323847 / 10 ^ 20 : ℝ) ≤ 2 / Real.pi :=
    div_le_div_of_nonneg_left (by norm_num) Real.pi_pos hpi_hi.le
  have h4pi_hi : 4 / Real.pi ≤ 4 / (314159265358979323846 / 10 ^ 20 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi_lo.le
  have hlogP_le : Real.log (Secp256k1.p : ℝ) ≤ 256 * (69314718055994530942 / 10 ^ 20 : ℝ) := by
    have h1 : Real.log (Secp256k1.p : ℝ) ≤ Real.log ((2 ^ 256 : ℕ) : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast le_of_lt hp_hi)
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1; push_cast at h1; linarith
  have hlog_div : ∀ b : ℕ, b ≤ 256 →
      Real.log (2 * (Secp256k1.p : ℝ) / ((2 ^ b : ℕ) : ℝ)) ≤ ((257 - b : ℕ) : ℝ) * (69314718055994530942 / 10 ^ 20 : ℝ) := fun b hb => by
    have hlt : 2 * (Secp256k1.p : ℝ) / ((2 ^ b : ℕ) : ℝ) ≤ (2 : ℝ) ^ (257 - b) := by
      rw [div_le_iff₀ (by positivity)]
      have hpow : (2 : ℝ) ^ (257 - b) * ((2 ^ b : ℕ) : ℝ) = (2 : ℝ) ^ 257 := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hpow]
      have h2p : 2 * Secp256k1.p ≤ 2 ^ 257 := by
        calc 2 * Secp256k1.p ≤ 2 * 2 ^ 256 := Nat.mul_le_mul_left 2 (le_of_lt hp_hi)
          _ = 2 ^ 257 := by ring
      exact_mod_cast h2p
    have h1 := Real.log_le_log (by positivity) hlt
    rw [Real.log_pow] at h1
    have hnn : (0 : ℝ) ≤ ((257 - b : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hc_lo : (63658 / 100000 : ℝ) ≤ absSinMean 10000 := by
    unfold absSinMean
    have hfac : (0 : ℝ) ≤ 1 - 1 / (2 * ((10000 : ℕ) : ℝ) + 1) := by norm_num
    have := mul_le_mul_of_nonneg_right h2pi_lo hfac
    linarith [show (63658 / 100000 : ℝ) ≤
      (2 / (314159265358979323847 / 10 ^ 20 : ℝ)) * (1 - 1 / (2 * ((10000 : ℕ) : ℝ) + 1)) by norm_num]
  have hc_hi : absSinMean 10000 ≤ (63659 / 100000 : ℝ) := by
    unfold absSinMean
    have hfac : (0 : ℝ) ≤ 1 - 1 / (2 * ((10000 : ℕ) : ℝ) + 1) := by norm_num
    have := mul_le_mul_of_nonneg_right h2pi_hi hfac
    linarith [show (2 / (314159265358979323846 / 10 ^ 20 : ℝ)) * (1 - 1 / (2 * ((10000 : ℕ) : ℝ) + 1)) ≤
      (63659 / 100000 : ℝ) by norm_num]
  have hPoff58 : PoffStar Secp256k1.p (2 ^ 58) ≤ 889 / 10 := by
    unfold PoffStar
    have h1 := hlog_div 58 (by decide)
    have h2 : 0 ≤ Real.log (2 * (Secp256k1.p : ℝ) / ((2 ^ 58 : ℕ) : ℝ)) := by
      apply Real.log_nonneg; rw [one_le_div (by positivity)]
      have : 2 ^ 58 ≤ 2 * Secp256k1.p := by omega
      exact_mod_cast this
    have hmul := mul_le_mul h2pi_hi h1 h2 (by norm_num)
    linarith [show (1 : ℝ) + (2 / (314159265358979323846 / 10 ^ 20 : ℝ)) *
      (((257 - 58 : ℕ) : ℝ) * (69314718055994530942 / 10 ^ 20 : ℝ)) ≤ 889 / 10 by norm_num]
  have hPoff59 : PoffStar Secp256k1.p (2 ^ 59) ≤ 885 / 10 := by
    unfold PoffStar
    have h1 := hlog_div 59 (by decide)
    have h2 : 0 ≤ Real.log (2 * (Secp256k1.p : ℝ) / ((2 ^ 59 : ℕ) : ℝ)) := by
      apply Real.log_nonneg; rw [one_le_div (by positivity)]
      have : 2 ^ 59 ≤ 2 * Secp256k1.p := by omega
      exact_mod_cast this
    have hmul := mul_le_mul h2pi_hi h1 h2 (by norm_num)
    linarith [show (1 : ℝ) + (2 / (314159265358979323846 / 10 ^ 20 : ℝ)) *
      (((257 - 59 : ℕ) : ℝ) * (69314718055994530942 / 10 ^ 20 : ℝ)) ≤ 885 / 10 by norm_num]
  have hPoff94 : PoffStar Secp256k1.p (2 ^ 94) + (2 ^ 161 : ℝ) / (Secp256k1.p : ℝ) ≤ 73 := by
    unfold PoffStar
    have h1 := hlog_div 94 (by decide)
    have h2 : 0 ≤ Real.log (2 * (Secp256k1.p : ℝ) / ((2 ^ 94 : ℕ) : ℝ)) := by
      apply Real.log_nonneg; rw [one_le_div (by positivity)]
      have : 2 ^ 94 ≤ 2 * Secp256k1.p := by omega
      exact_mod_cast this
    have hmul := mul_le_mul h2pi_hi h1 h2 (by norm_num)
    have hdiv : (2 ^ 161 : ℝ) / (Secp256k1.p : ℝ) ≤ 1 / 2 ^ 94 := by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (by positivity)]
      have : 2 ^ 161 * 2 ^ 94 ≤ Secp256k1.p := by rw [← pow_add]; omega
      exact_mod_cast this
    linarith [show (1 : ℝ) + (2 / (314159265358979323846 / 10 ^ 20 : ℝ)) *
      (((257 - 94 : ℕ) : ℝ) * (69314718055994530942 / 10 ^ 20 : ℝ)) + 1 / 2 ^ 94 ≤ 73 by norm_num]
  have hPfull : (2 / Real.pi) * Real.log (Secp256k1.p : ℝ) + 17 / 10 ≤ 115 := by
    have hnn : 0 ≤ Real.log (Secp256k1.p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Secp256k1.p))
    have hmul := mul_le_mul h2pi_hi hlogP_le hnn (by norm_num)
    linarith [show (2 / (314159265358979323846 / 10 ^ 20 : ℝ)) *
      (256 * (69314718055994530942 / 10 ^ 20 : ℝ)) + 17 / 10 ≤ 115 by norm_num]
  have hsc58 : stairConst (2 ^ 58) ≤ 2666 / 100 := by
    have hs := stairConst_two_pow_sharp (b := 58) (by decide)
    have hnn : 0 ≤ 1 + (1 / 2 : ℝ) * ((58 - 1 : ℕ) : ℝ) * Real.log 2 := by
      have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num); positivity
    have hin : 1 + (1 / 2 : ℝ) * ((58 - 1 : ℕ) : ℝ) * Real.log 2 ≤
        1 + (1 / 2 : ℝ) * ((58 - 1 : ℕ) : ℝ) * (69314718055994530942 / 10 ^ 20 : ℝ) := by
      have : (0 : ℝ) ≤ (1 / 2 : ℝ) * ((58 - 1 : ℕ) : ℝ) := by norm_num
      nlinarith
    have hmul := mul_le_mul h4pi_hi hin hnn (by norm_num)
    linarith [show (4 / (314159265358979323846 / 10 ^ 20 : ℝ)) *
      (1 + (1 / 2 : ℝ) * ((58 - 1 : ℕ) : ℝ) * (69314718055994530942 / 10 ^ 20 : ℝ)) +
      (314159265358979323847 / 10 ^ 20 : ℝ) / 14 ≤ 2666 / 100 by norm_num]
  have hsc59 : stairConst (2 ^ 59) ≤ 2710 / 100 := by
    have hs := stairConst_two_pow_sharp (b := 59) (by decide)
    have hnn : 0 ≤ 1 + (1 / 2 : ℝ) * ((59 - 1 : ℕ) : ℝ) * Real.log 2 := by
      have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num); positivity
    have hin : 1 + (1 / 2 : ℝ) * ((59 - 1 : ℕ) : ℝ) * Real.log 2 ≤
        1 + (1 / 2 : ℝ) * ((59 - 1 : ℕ) : ℝ) * (69314718055994530942 / 10 ^ 20 : ℝ) := by
      have : (0 : ℝ) ≤ (1 / 2 : ℝ) * ((59 - 1 : ℕ) : ℝ) := by norm_num
      nlinarith
    have hmul := mul_le_mul h4pi_hi hin hnn (by norm_num)
    linarith [show (4 / (314159265358979323846 / 10 ^ 20 : ℝ)) *
      (1 + (1 / 2 : ℝ) * ((59 - 1 : ℕ) : ℝ) * (69314718055994530942 / 10 ^ 20 : ℝ)) +
      (314159265358979323847 / 10 ^ 20 : ℝ) / 14 ≤ 2710 / 100 by norm_num]
  refine ⟨hp_lo, hp_hi, hn_M, hp_M, hsqP, hc_lo, hc_hi, hPoff58, by unfold PStar; linarith,
    hPoff59, by unfold PStar; linarith, hPoff94, hPfull, hsc58, hsc59⟩

/-- Helper: certified operator norms on `secp256k1` `(197, 58)` under `hG4` ONLY (ZERO `E1`!):
`HasOpNormLe T_mat ((1505/10^12) √L)`, `HasOpNormLe D_mat ((1176/10^12) √L)`, `HasOpNormLe chi_mat ((2093/10^12) √L)`. -/
private lemma secp256k1_pairedSine_ops_G4_only_197_58
    (E : PrimeWeierstrassFixedGen Secp256k1.p Secp256k1.n)
    (hG4 : HasLangSheafGenus4Bound E) :
    HasOpNormLe (Matrix.of fun (u : Fin (2 ^ 197)) (v : Fin (2 ^ 58)) => pairedSineVal E (boxX Secp256k1.p 197 58 u v))
      ((1505 / 10 ^ 12 : ℝ) * Real.sqrt ((2 ^ 197 : ℝ) * (2 ^ 58 : ℝ))) ∧
    HasOpNormLe (Matrix.of fun (u : Fin (2 ^ 197)) (v : Fin (2 ^ 58)) => pairedAbsDev E 10000 (boxX Secp256k1.p 197 58 u v))
      ((1176 / 10 ^ 12 : ℝ) * Real.sqrt ((2 ^ 197 : ℝ) * (2 ^ 58 : ℝ))) ∧
    HasOpNormLe (chiMat Secp256k1.p E.a_c E.b_c 197 58)
      ((2093 / 10 ^ 12 : ℝ) * Real.sqrt ((2 ^ 197 : ℝ) * (2 ^ 58 : ℝ))) := by
  obtain ⟨hp_lo, _, hn_M, hp_M, hsqP, hc_lo, hc_hi, hPoff58, hPstar58, _, _, _, _, _, _⟩ :=
    secp256k1_common_enclosures
  have hbd : 2 ^ (197 + 58) < Secp256k1.p := hp_lo
  have h2Yp : 2 * 2 ^ 58 < Secp256k1.p := by omega
  have hdivP : (2 ^ 197 : ℝ) / (Secp256k1.p : ℝ) ≤ 1 / (2 ^ 58 : ℝ) := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (by positivity)]
    have : 2 ^ 197 * 2 ^ 58 ≤ Secp256k1.p := by rw [← pow_add]; omega
    exact_mod_cast this
  have hPfull : PoffStar Secp256k1.p (2 ^ 58) + (2 ^ 197 : ℝ) / (Secp256k1.p : ℝ) ≤ 889 / 10 + 1 / (2 ^ 58 : ℝ) := by linarith
  have hc_nn : 0 ≤ absSinMean 10000 := absSinMean_nonneg 10000
  have hc2_lo : (63658 / 100000 : ℝ) ^ 2 ≤ absSinMean 10000 ^ 2 := by nlinarith
  have hc4_hi : absSinMean 10000 ^ 4 ≤ (63659 / 100000 : ℝ) ^ 4 := by
    have h2 : absSinMean 10000 ^ 2 ≤ (63659 / 100000 : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hdiagV : ∀ I : Finset (ZMod Secp256k1.p), IsArithProgression I → I.card = 2 ^ 197 →
      ∑ x ∈ I, (if E.isValidX x then (1 : ℝ) else 0) ≤
        (2 ^ 197 : ℝ) / 2 + (3 / 2 : ℝ) * (2 ^ 128 : ℝ) * (894 / 10 : ℝ) := fun I hI hcard => by
    have h1 := col_valid_sum_le E (by decide : 2 ≤ 58) hbd h2Yp hI hcard
    have hPnn : 0 ≤ PStar Secp256k1.p (2 ^ 58) := by
      unfold PStar PoffStar
      have hgt : 1 ≤ 2 * (Secp256k1.p : ℝ) / ((2 ^ 58 : ℕ) : ℝ) := by
        rw [one_le_div (by positivity)]; exact_mod_cast (by omega : 2 ^ 58 ≤ 2 * Secp256k1.p)
      have := Real.log_nonneg hgt; positivity
    have hmul := mul_le_mul hsqP hPstar58 hPnn (by positivity)
    linarith
  refine ⟨?_, ?_, ?_⟩
  · have hOp := boxX_mat_hasOpNormLe_of_complete_corr (p := Secp256k1.p) (a := 197) (b := 58)
      E.hp5 (by decide) hbd h2Yp (pairedSineVal E)
      (D_col := (2 ^ 197 : ℝ) / 2 + (3 / 2 : ℝ) * (2 ^ 128 : ℝ) * (894 / 10 : ℝ))
      (C_off := (7 / 2 : ℝ) * (2 ^ 128 : ℝ)) (by positivity) (by positivity)
      (fun I hI hcard => (Finset.sum_le_sum fun x _ => by
        have h1 := (pairedSine_pointwise_identities E 10000 x).2.1
        have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [sq_abs] at hsq; split_ifs at hsq ⊢ <;> norm_num at hsq ⊢ <;> linarith).trans (hdiagV I hI hcard))
      (fun c hc ξ => (complete_pairedSine_corr_le E hG4 hc ξ).trans (mul_le_mul_of_nonneg_left hsqP (by positivity)))
    refine hasOpNormLe_of_sq_norm_bound (by norm_num) hOp ?_
    have hstep := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPfull (by positivity : (0 : ℝ) ≤ (7 / 2 : ℝ) * (2 ^ 128 : ℝ)))
      (by positivity : (0 : ℝ) ≤ (2 ^ 58 : ℝ))
    linarith [show ((2 ^ 197 : ℝ) / 2 + (3 / 2 : ℝ) * (2 ^ 128 : ℝ) * (894 / 10 : ℝ)) +
        (2 ^ 58 : ℝ) * (((7 / 2 : ℝ) * (2 ^ 128 : ℝ)) * (889 / 10 + 1 / (2 ^ 58 : ℝ))) ≤
        (1505 / 10 ^ 12 : ℝ) ^ 2 * ((2 ^ 197 : ℝ) * (2 ^ 58 : ℝ)) by norm_num]
  · have h1mc_le : (1 - absSinMean 10000 ^ 2) ^ 2 ≤ (1 - (63658 / 100000 : ℝ) ^ 2) ^ 2 := by
      have hpos : 0 ≤ 1 - absSinMean 10000 ^ 2 := by nlinarith
      nlinarith
    have hOp := boxX_mat_hasOpNormLe_of_complete_corr (p := Secp256k1.p) (a := 197) (b := 58)
      E.hp5 (by decide) hbd h2Yp (pairedAbsDev E 10000)
      (D_col := (1 - (63658 / 100000 : ℝ) ^ 2) ^ 2 * ((2 ^ 197 : ℝ) / 2 + (3 / 2 : ℝ) * (2 ^ 128 : ℝ) * (894 / 10 : ℝ)))
      (C_off := 31 * (63659 / 100000 : ℝ) ^ 4 * (2 ^ 128 : ℝ)) (by positivity) (by positivity)
      (fun I hI hcard => by
        calc ∑ x ∈ I, pairedAbsDev E 10000 x ^ 2
            ≤ ∑ x ∈ I, (1 - (63658 / 100000 : ℝ) ^ 2) ^ 2 * (if E.isValidX x then (1 : ℝ) else 0) :=
              Finset.sum_le_sum fun x _ => ((pairedSine_pointwise_identities E 10000 x).2.2.2.2.2).trans
                (mul_le_mul_of_nonneg_right h1mc_le (by split_ifs <;> norm_num))
          _ = (1 - (63658 / 100000 : ℝ) ^ 2) ^ 2 * ∑ x ∈ I, (if E.isValidX x then (1 : ℝ) else 0) :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left (hdiagV I hI hcard) (by positivity))
      (fun c hc ξ => (complete_pairedAbsDev_corr_le E hG4 hn_M hp_M hc ξ).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hc4_hi (by norm_num)) hsqP (Real.sqrt_nonneg _) (by positivity)))
    refine hasOpNormLe_of_sq_norm_bound (by norm_num) hOp ?_
    have hstep := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPfull (by positivity : (0 : ℝ) ≤ 31 * (63659 / 100000 : ℝ) ^ 4 * (2 ^ 128 : ℝ)))
      (by positivity : (0 : ℝ) ≤ (2 ^ 58 : ℝ))
    linarith [show (1 - (63658 / 100000 : ℝ) ^ 2) ^ 2 * ((2 ^ 197 : ℝ) / 2 + (3 / 2 : ℝ) * (2 ^ 128 : ℝ) * (894 / 10 : ℝ)) +
        (2 ^ 58 : ℝ) * ((31 * (63659 / 100000 : ℝ) ^ 4 * (2 ^ 128 : ℝ)) * (889 / 10 + 1 / (2 ^ 58 : ℝ))) ≤
        (1176 / 10 ^ 12 : ℝ) ^ 2 * ((2 ^ 197 : ℝ) * (2 ^ 58 : ℝ)) by norm_num]
  · have hOp := chiMat_hasOpNormLe_freqSplit E.hp5 E.a_c E.b_c (by decide : 2 ≤ 58) hbd h2Yp
    refine hasOpNormLe_of_sq_norm_bound (by norm_num) hOp ?_
    have hPnn : 0 ≤ PStar Secp256k1.p (2 ^ 58) := by
      unfold PStar PoffStar
      have hgt : 1 ≤ 2 * (Secp256k1.p : ℝ) / ((2 ^ 58 : ℕ) : ℝ) := by
        rw [one_le_div (by positivity)]; exact_mod_cast (by omega : 2 ^ 58 ≤ 2 * Secp256k1.p)
      have := Real.log_nonneg hgt; positivity
    have hmul := mul_le_mul hsqP hPstar58 hPnn (by positivity)
    have h2b_le : (2 ^ 58 : ℝ) - 1 ≤ (2 ^ 58 : ℝ) := by norm_num
    have h6 : ((2 ^ 58 : ℝ) - 1) * (6 * Real.sqrt (Secp256k1.p : ℝ) * PStar Secp256k1.p (2 ^ 58)) ≤
        (2 ^ 58 : ℝ) * (6 * (2 ^ 128 : ℝ) * (894 / 10 : ℝ)) := by
      have h6_1 : 6 * Real.sqrt (Secp256k1.p : ℝ) * PStar Secp256k1.p (2 ^ 58) ≤ 6 * (2 ^ 128 : ℝ) * (894 / 10 : ℝ) := by
        nlinarith
      have h6_nn : 0 ≤ 6 * Real.sqrt (Secp256k1.p : ℝ) * PStar Secp256k1.p (2 ^ 58) := by positivity
      nlinarith
    linarith [show (2 ^ 197 : ℝ) + (2 ^ 58 : ℝ) * (6 * (2 ^ 128 : ℝ) * (894 / 10 : ℝ)) ≤
        (2093 / 10 ^ 12 : ℝ) ^ 2 * ((2 ^ 197 : ℝ) * (2 ^ 58 : ℝ)) by norm_num]

/-- `[ADVANCE]` **FLAGSHIP 1 — Bitcoin `secp256k1` BIP-340 Even-`y` Floors under `HasLangSheafGenus4Bound` ONLY (ZERO `E1`!):**
Beats Astra's `37M / 2.4M / 16` projection across the board using the exact `|T|` minorant `L_{10000}` + frequency-split completion:
- **`65,250,000 ≤ signRank`** on `(197, 58)` (`+76%` over Astra's `37M`, `30.4×` over Track 1's `2.14M`!)
- **`5,200,000 ≤ C.weightSum`** (`THR_W ∘ RealLTF`) on `(196, 59)` (`2.17×` over Astra's `2.4M`, `34.9×` over Track 1!)
- **`16 ≤ s`** (`THR_s ∘ THR`) on `(196, 59)`! -/
theorem secp256k1_pairedSine_G4_only_floors
    (E : PrimeWeierstrassFixedGen Secp256k1.p Secp256k1.n)
    (hG4 : HasLangSheafGenus4Bound E) :
    (∀ F : Fin (2 ^ 197) → Fin (2 ^ 58) → Bool,
      (∀ u v, E.isValidX (boxX Secp256k1.p 197 58 u v) → F u v = E.yEvenLsb (boxX Secp256k1.p 197 58 u v)) →
      65250000 ≤ signRank (boolSignMatrix F)) ∧
    (∀ {s : ℕ} (C : ThrOfLTF s (Fin (2 ^ 196)) (Fin (2 ^ 59))),
      (∀ u v, E.isValidX (boxX Secp256k1.p 196 59 u v) → C.eval u v = E.yEvenLsb (boxX Secp256k1.p 196 59 u v)) →
      5200000 ≤ C.weightSum) ∧
    (∀ {s : ℕ} (C : RealThrOfLTF s (Fin (2 ^ 196)) (Fin (2 ^ 59))),
      (∀ u v, E.isValidX (boxX Secp256k1.p 196 59 u v) → C.eval u v = E.yEvenLsb (boxX Secp256k1.p 196 59 u v)) →
      16 ≤ s) := by
  obtain ⟨hp_lo, _, hn_M, hp_M, hsqP, hc_lo, hc_hi, _, _, hPoff59, hPstar59, _, _, _, hsc59⟩ :=
    secp256k1_common_enclosures
  have hc_nn : 0 ≤ absSinMean 10000 := absSinMean_nonneg 10000
  have hmu_pos : 0 < absSinMean 10000 ^ 2 / 2 := by nlinarith
  have hmu_lo : (63658 / 100000 : ℝ) ^ 2 / 2 ≤ absSinMean 10000 ^ 2 / 2 := by nlinarith
  have hmu_hi : absSinMean 10000 ^ 2 / 2 ≤ (63659 / 100000 : ℝ) ^ 2 / 2 := by nlinarith
  -- Part 1: Sign-rank ≥ 65,250,000 on `(197, 58)`!
  have hPart1 : ∀ F : Fin (2 ^ 197) → Fin (2 ^ 58) → Bool,
      (∀ u v, E.isValidX (boxX Secp256k1.p 197 58 u v) → F u v = E.yEvenLsb (boxX Secp256k1.p 197 58 u v)) →
      65250000 ≤ signRank (boolSignMatrix F) := by
    intro F hF
    obtain ⟨hOpT, hOpD, hOpChi⟩ := secp256k1_pairedSine_ops_G4_only_197_58 E hG4
    let M : Matrix (Fin (2 ^ 197)) (Fin (2 ^ 58)) ℝ :=
      Matrix.of fun u v => pairedSineVal E (boxX Secp256k1.p 197 58 u v)
    let Dmat : Matrix (Fin (2 ^ 197)) (Fin (2 ^ 58)) ℝ :=
      Matrix.of fun u v => pairedAbsDev E 10000 (boxX Secp256k1.p 197 58 u v)
    let Emat : Matrix (Fin (2 ^ 197)) (Fin (2 ^ 58)) ℝ :=
      (absSinMean 10000 ^ 2 / 2) • chiMat Secp256k1.p E.a_c E.b_c 197 58 + Dmat
    have hOpE : HasOpNormLe Emat
        (((absSinMean 10000 ^ 2 / 2) * (2093 / 10 ^ 12 : ℝ) + (1176 / 10 ^ 12 : ℝ)) *
          Real.sqrt ((2 ^ 197 : ℝ) * (2 ^ 58 : ℝ))) := by
      have h1 := hasOpNormLe_add (hasOpNormLe_smul hmu_pos.le hOpChi) hOpD
      have heq : (absSinMean 10000 ^ 2 / 2) * ((2093 / 10 ^ 12 : ℝ) * Real.sqrt ((2 ^ 197 : ℝ) * (2 ^ 58 : ℝ))) +
          (1176 / 10 ^ 12 : ℝ) * Real.sqrt ((2 ^ 197 : ℝ) * (2 ^ 58 : ℝ)) =
          ((absSinMean 10000 ^ 2 / 2) * (2093 / 10 ^ 12 : ℝ) + (1176 / 10 ^ 12 : ℝ)) *
            Real.sqrt ((2 ^ 197 : ℝ) * (2 ^ 58 : ℝ)) := by ring
      rwa [heq] at h1
    have hnn : ∀ u v, 0 ≤ M u v * boolSignMatrix F u v := fun u v => by
      simp only [M, Matrix.of_apply, boolSignMatrix]
      by_cases hv : E.isValidX (boxX Secp256k1.p 197 58 u v)
      · rw [hF u v hv]; exact (pairedSine_pointwise_identities E 10000 _).1
      · simp [pairedSineVal, hv]
    have hdec : ∀ u v, (absSinMean 10000 ^ 2 / 2) + Emat u v ≤ M u v * boolSignMatrix F u v := fun u v => by
      have hMS : M u v * boolSignMatrix F u v = |M u v| := by
        have h1 := abs_of_nonneg (hnn u v)
        have hsb : |boolSignMatrix F u v| = 1 := by simp only [boolSignMatrix, Matrix.of_apply]; cases F u v <;> simp [boolSign]
        rw [abs_mul, hsb, mul_one] at h1; exact h1.symm
      rw [hMS]
      have h := (pairedSine_pointwise_identities E 10000 (boxX Secp256k1.p 197 58 u v)).2.2.2.1
      simp only [M, Emat, Dmat, chiMat, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      linarith only [h]
    have hSR := weighted_partial_to_total_signRank_lower (isSignMatrix_boolSignMatrix F) hmu_pos hOpT hOpE hnn hdec
    simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at hSR
    have hsq_pos : 0 < Real.sqrt ((2 ^ 197 : ℝ) * (2 ^ 58 : ℝ)) := by positivity
    have hsum_le : (1505 / 10 ^ 12 : ℝ) + ((absSinMean 10000 ^ 2 / 2) * (2093 / 10 ^ 12 : ℝ) + (1176 / 10 ^ 12 : ℝ)) ≤
        (1505 / 10 ^ 12 : ℝ) + (((63659 / 100000 : ℝ) ^ 2 / 2) * (2093 / 10 ^ 12 : ℝ) + (1176 / 10 ^ 12 : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_right hmu_hi (by norm_num : (0 : ℝ) ≤ 2093 / 10 ^ 12)
      linarith only [hm]
    have hfactor : (absSinMean 10000 ^ 2 / 2) ≤ (signRank (boolSignMatrix F) : ℝ) *
        ((1505 / 10 ^ 12 : ℝ) + (((63659 / 100000 : ℝ) ^ 2 / 2) * (2093 / 10 ^ 12 : ℝ) + (1176 / 10 ^ 12 : ℝ))) := by
      have h1 : (absSinMean 10000 ^ 2 / 2) * Real.sqrt ((2 ^ 197 : ℝ) * (2 ^ 58 : ℝ)) ≤
          ((signRank (boolSignMatrix F) : ℝ) *
            ((1505 / 10 ^ 12 : ℝ) + ((absSinMean 10000 ^ 2 / 2) * (2093 / 10 ^ 12 : ℝ) + (1176 / 10 ^ 12 : ℝ)))) *
            Real.sqrt ((2 ^ 197 : ℝ) * (2 ^ 58 : ℝ)) := by linarith
      have h2 := le_of_mul_le_mul_right h1 hsq_pos
      exact h2.trans (mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _))
    have hnum : (65250000 : ℝ) *
        ((1505 / 10 ^ 12 : ℝ) + (((63659 / 100000 : ℝ) ^ 2 / 2) * (2093 / 10 ^ 12 : ℝ) + (1176 / 10 ^ 12 : ℝ))) ≤
        (63658 / 100000 : ℝ) ^ 2 / 2 := by norm_num
    have hden_pos : (0 : ℝ) < (1505 / 10 ^ 12 : ℝ) + (((63659 / 100000 : ℝ) ^ 2 / 2) * (2093 / 10 ^ 12 : ℝ) + (1176 / 10 ^ 12 : ℝ)) := by
      norm_num
    exact_mod_cast le_of_mul_le_mul_right (hnum.trans (hmu_lo.trans hfactor)) hden_pos
  -- Part 2: `MAJ ∘ RealLTF ≥ 5,200,000` on `(196, 59)` (ZERO `E1`, testing `T` & `E` on all-ones vector)!
  have hPart2 : ∀ {s : ℕ} (C : ThrOfLTF s (Fin (2 ^ 196)) (Fin (2 ^ 59))),
      (∀ u v, E.isValidX (boxX Secp256k1.p 196 59 u v) → C.eval u v = E.yEvenLsb (boxX Secp256k1.p 196 59 u v)) →
      5200000 ≤ C.weightSum := by
    intro s C hC
    have hbd59 : 2 ^ (196 + 59) < Secp256k1.p := hp_lo
    have h2Yp59 : 2 * 2 ^ 59 < Secp256k1.p := by omega
    have hdivP59 : (2 ^ 196 : ℝ) / (Secp256k1.p : ℝ) ≤ 1 / (2 ^ 59 : ℝ) := by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (by positivity)]
      have : 2 ^ 196 * 2 ^ 59 ≤ Secp256k1.p := by rw [← pow_add]; omega
      exact_mod_cast this
    have hPfull59 : PoffStar Secp256k1.p (2 ^ 59) + (2 ^ 196 : ℝ) / (Secp256k1.p : ℝ) ≤ 885 / 10 + 1 / (2 ^ 59 : ℝ) := by linarith
    have hPnn59 : 0 ≤ PStar Secp256k1.p (2 ^ 59) := by
      unfold PStar PoffStar
      have hgt : 1 ≤ 2 * (Secp256k1.p : ℝ) / ((2 ^ 59 : ℕ) : ℝ) := by
        rw [one_le_div (by positivity)]; exact_mod_cast (by omega : 2 ^ 59 ≤ 2 * Secp256k1.p)
      have := Real.log_nonneg hgt; positivity
    have hdiagV59 : ∀ I : Finset (ZMod Secp256k1.p), IsArithProgression I → I.card = 2 ^ 196 →
        ∑ x ∈ I, (if E.isValidX x then (1 : ℝ) else 0) ≤
          (2 ^ 196 : ℝ) / 2 + (3 / 2 : ℝ) * (2 ^ 128 : ℝ) * (890 / 10 : ℝ) := fun I hI hcard => by
      have h1 := col_valid_sum_le E (by decide : 2 ≤ 59) hbd59 h2Yp59 hI hcard
      have hmul := mul_le_mul hsqP hPstar59 hPnn59 (by positivity); linarith
    let M : Matrix (Fin (2 ^ 196)) (Fin (2 ^ 59)) ℝ :=
      Matrix.of fun u v => pairedSineVal E (boxX Secp256k1.p 196 59 u v)
    let Dmat : Matrix (Fin (2 ^ 196)) (Fin (2 ^ 59)) ℝ :=
      Matrix.of fun u v => pairedAbsDev E 10000 (boxX Secp256k1.p 196 59 u v)
    have hOpT : HasOpNormLe M ((1386 / 10 ^ 12 : ℝ) * Real.sqrt ((2 ^ 196 : ℝ) * (2 ^ 59 : ℝ))) := by
      have hOp := boxX_mat_hasOpNormLe_of_complete_corr (p := Secp256k1.p) (a := 196) (b := 59)
        E.hp5 (by decide) hbd59 h2Yp59 (pairedSineVal E)
        (D_col := (2 ^ 196 : ℝ) / 2 + (3 / 2 : ℝ) * (2 ^ 128 : ℝ) * (890 / 10 : ℝ))
        (C_off := (7 / 2 : ℝ) * (2 ^ 128 : ℝ)) (by positivity) (by positivity)
        (fun I hI hcard => (Finset.sum_le_sum fun x _ => by
          have h1 := (pairedSine_pointwise_identities E 10000 x).2.1
          have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
          rw [sq_abs] at hsq; split_ifs at hsq ⊢ <;> norm_num at hsq ⊢ <;> linarith).trans (hdiagV59 I hI hcard))
        (fun c hc ξ => (complete_pairedSine_corr_le E hG4 hc ξ).trans (mul_le_mul_of_nonneg_left hsqP (by positivity)))
      refine hasOpNormLe_of_sq_norm_bound (by norm_num) hOp ?_
      have hstep := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPfull59 (by positivity : (0 : ℝ) ≤ (7 / 2 : ℝ) * (2 ^ 128 : ℝ)))
        (by positivity : (0 : ℝ) ≤ (2 ^ 59 : ℝ))
      linarith [show ((2 ^ 196 : ℝ) / 2 + (3 / 2 : ℝ) * (2 ^ 128 : ℝ) * (890 / 10 : ℝ)) +
          (2 ^ 59 : ℝ) * (((7 / 2 : ℝ) * (2 ^ 128 : ℝ)) * (885 / 10 + 1 / (2 ^ 59 : ℝ))) ≤
          (1386 / 10 ^ 12 : ℝ) ^ 2 * ((2 ^ 196 : ℝ) * (2 ^ 59 : ℝ)) by norm_num]
    have hOpD : HasOpNormLe Dmat ((1355 / 10 ^ 12 : ℝ) * Real.sqrt ((2 ^ 196 : ℝ) * (2 ^ 59 : ℝ))) := by
      have hc4_hi : absSinMean 10000 ^ 4 ≤ (63659 / 100000 : ℝ) ^ 4 := by
        have h2 : absSinMean 10000 ^ 2 ≤ (63659 / 100000 : ℝ) ^ 2 := by nlinarith
        nlinarith
      have h1mc_le : (1 - absSinMean 10000 ^ 2) ^ 2 ≤ (1 - (63658 / 100000 : ℝ) ^ 2) ^ 2 := by
        have hpos : 0 ≤ 1 - absSinMean 10000 ^ 2 := by nlinarith
        nlinarith
      have hOp := boxX_mat_hasOpNormLe_of_complete_corr (p := Secp256k1.p) (a := 196) (b := 59)
        E.hp5 (by decide) hbd59 h2Yp59 (pairedAbsDev E 10000)
        (D_col := (1 - (63658 / 100000 : ℝ) ^ 2) ^ 2 * ((2 ^ 196 : ℝ) / 2 + (3 / 2 : ℝ) * (2 ^ 128 : ℝ) * (890 / 10 : ℝ)))
        (C_off := 31 * (63659 / 100000 : ℝ) ^ 4 * (2 ^ 128 : ℝ)) (by positivity) (by positivity)
        (fun I hI hcard => by
          calc ∑ x ∈ I, pairedAbsDev E 10000 x ^ 2
              ≤ ∑ x ∈ I, (1 - (63658 / 100000 : ℝ) ^ 2) ^ 2 * (if E.isValidX x then (1 : ℝ) else 0) :=
                Finset.sum_le_sum fun x _ => ((pairedSine_pointwise_identities E 10000 x).2.2.2.2.2).trans
                  (mul_le_mul_of_nonneg_right h1mc_le (by split_ifs <;> norm_num))
            _ = (1 - (63658 / 100000 : ℝ) ^ 2) ^ 2 * ∑ x ∈ I, (if E.isValidX x then (1 : ℝ) else 0) :=
                (Finset.mul_sum _ _ _).symm
            _ ≤ _ := mul_le_mul_of_nonneg_left (hdiagV59 I hI hcard) (by positivity))
        (fun c hc ξ => (complete_pairedAbsDev_corr_le E hG4 hn_M hp_M hc ξ).trans
          (mul_le_mul (mul_le_mul_of_nonneg_left hc4_hi (by norm_num)) hsqP (Real.sqrt_nonneg _) (by positivity)))
      refine hasOpNormLe_of_sq_norm_bound (by norm_num) hOp ?_
      have hstep := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPfull59 (by positivity : (0 : ℝ) ≤ 31 * (63659 / 100000 : ℝ) ^ 4 * (2 ^ 128 : ℝ)))
        (by positivity : (0 : ℝ) ≤ (2 ^ 59 : ℝ))
      linarith [show (1 - (63658 / 100000 : ℝ) ^ 2) ^ 2 * ((2 ^ 196 : ℝ) / 2 + (3 / 2 : ℝ) * (2 ^ 128 : ℝ) * (890 / 10 : ℝ)) +
          (2 ^ 59 : ℝ) * ((31 * (63659 / 100000 : ℝ) ^ 4 * (2 ^ 128 : ℝ)) * (885 / 10 + 1 / (2 ^ 59 : ℝ))) ≤
          (1355 / 10 ^ 12 : ℝ) ^ 2 * ((2 ^ 196 : ℝ) * (2 ^ 59 : ℝ)) by norm_num]
    have hOpChi : HasOpNormLe (chiMat Secp256k1.p E.a_c E.b_c 196 59)
        ((1885 / 10 ^ 12 : ℝ) * Real.sqrt ((2 ^ 196 : ℝ) * (2 ^ 59 : ℝ))) := by
      have hOp := chiMat_hasOpNormLe_freqSplit E.hp5 E.a_c E.b_c (by decide : 2 ≤ 59) hbd59 h2Yp59
      refine hasOpNormLe_of_sq_norm_bound (by norm_num) hOp ?_
      have hmul := mul_le_mul hsqP hPstar59 hPnn59 (by positivity)
      have h6 : ((2 ^ 59 : ℝ) - 1) * (6 * Real.sqrt (Secp256k1.p : ℝ) * PStar Secp256k1.p (2 ^ 59)) ≤
          (2 ^ 59 : ℝ) * (6 * (2 ^ 128 : ℝ) * (890 / 10 : ℝ)) := by
        have h6_1 : 6 * Real.sqrt (Secp256k1.p : ℝ) * PStar Secp256k1.p (2 ^ 59) ≤ 6 * (2 ^ 128 : ℝ) * (890 / 10 : ℝ) := by nlinarith
        have h6_nn : 0 ≤ 6 * Real.sqrt (Secp256k1.p : ℝ) * PStar Secp256k1.p (2 ^ 59) := by positivity
        nlinarith
      linarith [show (2 ^ 196 : ℝ) + (2 ^ 59 : ℝ) * (6 * (2 ^ 128 : ℝ) * (890 / 10 : ℝ)) ≤
          (1885 / 10 ^ 12 : ℝ) ^ 2 * ((2 ^ 196 : ℝ) * (2 ^ 59 : ℝ)) by norm_num]
    -- Test `M` and `Emat` on all-ones vector to bound `|∑ M|` and `∑ |M|` without `E1`!
    set L : ℝ := (2 ^ 196 : ℝ) * (2 ^ 59 : ℝ)
    have hL_pos : 0 < L := by dsimp only [L]; positivity
    have hsqL : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
    have hbias : |∑ u : Fin (2 ^ 196), ∑ v : Fin (2 ^ 59), M u v| ≤ (1386 / 10 ^ 12 : ℝ) * L := by
      have h1 := abs_sum_matrix_le_of_hasOpNormLe hOpT
      simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at h1
      calc _ ≤ (1386 / 10 ^ 12 : ℝ) * Real.sqrt L * Real.sqrt L := h1
        _ = (1386 / 10 ^ 12 : ℝ) * L := by rw [mul_assoc, hsqL]
    have hsumD : |∑ u : Fin (2 ^ 196), ∑ v : Fin (2 ^ 59), Dmat u v| ≤ (1355 / 10 ^ 12 : ℝ) * L := by
      have h1 := abs_sum_matrix_le_of_hasOpNormLe hOpD
      simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at h1
      calc _ ≤ (1355 / 10 ^ 12 : ℝ) * Real.sqrt L * Real.sqrt L := h1
        _ = (1355 / 10 ^ 12 : ℝ) * L := by rw [mul_assoc, hsqL]
    have hsumChi : |∑ u : Fin (2 ^ 196), ∑ v : Fin (2 ^ 59), chiMat Secp256k1.p E.a_c E.b_c 196 59 u v| ≤
        (1885 / 10 ^ 12 : ℝ) * L := by
      have h1 := abs_sum_matrix_le_of_hasOpNormLe hOpChi
      simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at h1
      calc _ ≤ (1885 / 10 ^ 12 : ℝ) * Real.sqrt L * Real.sqrt L := h1
        _ = (1885 / 10 ^ 12 : ℝ) * L := by rw [mul_assoc, hsqL]
    have hmass_ge : ((63658 / 100000 : ℝ) ^ 2 / 2 -
        ((1355 / 10 ^ 12 : ℝ) + ((63659 / 100000 : ℝ) ^ 2 / 2) * (1885 / 10 ^ 12 : ℝ))) * L ≤
        ∑ u : Fin (2 ^ 196), ∑ v : Fin (2 ^ 59), |M u v| := by
      have hpt : ∑ u : Fin (2 ^ 196), ∑ v : Fin (2 ^ 59),
            ((absSinMean 10000 ^ 2 / 2) +
              (absSinMean 10000 ^ 2 / 2) * chiMat Secp256k1.p E.a_c E.b_c 196 59 u v + Dmat u v) ≤
          ∑ u : Fin (2 ^ 196), ∑ v : Fin (2 ^ 59), |M u v| :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
          (pairedSine_pointwise_identities E 10000 (boxX Secp256k1.p 196 59 u v)).2.2.2.1
      have hsplit : ∑ u : Fin (2 ^ 196), ∑ v : Fin (2 ^ 59),
            ((absSinMean 10000 ^ 2 / 2) +
              (absSinMean 10000 ^ 2 / 2) * chiMat Secp256k1.p E.a_c E.b_c 196 59 u v + Dmat u v) =
          (absSinMean 10000 ^ 2 / 2) * L +
          (absSinMean 10000 ^ 2 / 2) * (∑ u, ∑ v, chiMat Secp256k1.p E.a_c E.b_c 196 59 u v) +
          (∑ u, ∑ v, Dmat u v) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        dsimp only [L]; push_cast; ring
      rw [hsplit] at hpt
      have hchi_lo := (abs_le.mp hsumChi).1
      have hD_lo := (abs_le.mp hsumD).1
      have h1 : -(((63659 / 100000 : ℝ) ^ 2 / 2) * ((1885 / 10 ^ 12 : ℝ) * L)) ≤
          (absSinMean 10000 ^ 2 / 2) * (∑ u, ∑ v, chiMat Secp256k1.p E.a_c E.b_c 196 59 u v) := by
        have hstep1 := mul_le_mul_of_nonneg_left hchi_lo hmu_pos.le
        have hstep2 := mul_le_mul_of_nonneg_right hmu_hi (show 0 ≤ (1885 / 10 ^ 12 : ℝ) * L by positivity)
        linarith only [hstep1, hstep2]
      have h2 : ((63658 / 100000 : ℝ) ^ 2 / 2) * L ≤ (absSinMean 10000 ^ 2 / 2) * L :=
        mul_le_mul_of_nonneg_right hmu_lo hL_pos.le
      linarith only [hpt, h1, h2, hD_lo]
    have hbias_lt : |∑ u : Fin (2 ^ 196), ∑ v : Fin (2 ^ 59), M u v| <
        ∑ u : Fin (2 ^ 196), ∑ v : Fin (2 ^ 59), |M u v| := by
      have hgap : (1386 / 10 ^ 12 : ℝ) < (63658 / 100000 : ℝ) ^ 2 / 2 -
          ((1355 / 10 ^ 12 : ℝ) + ((63659 / 100000 : ℝ) ^ 2 / 2) * (1885 / 10 ^ 12 : ℝ)) := by norm_num
      have hgapL := mul_lt_mul_of_pos_right hgap hL_pos
      linarith only [hbias, hmass_ge, hgapL]
    have hagree : ∀ u v, 0 ≤ M u v * (boolSign (C.eval u v) : ℝ) := fun u v => by
      simp only [M, Matrix.of_apply]
      by_cases hv : E.isValidX (boxX Secp256k1.p 196 59 u v)
      · rw [hC u v hv]; exact (pairedSine_pointwise_identities E 10000 _).1
      · simp [pairedSineVal, hv]
    have : Nonempty (Fin (2 ^ 59)) := ⟨⟨0, Nat.two_pow_pos 59⟩⟩
    have hfl := partial_thrOfLTF_weightSum_biasAware C hOpT hagree hbias_lt
    simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at hfl
    have hden_le : |∑ u : Fin (2 ^ 196), ∑ v : Fin (2 ^ 59), M u v| +
        stairConst (2 ^ 59) * ((1386 / 10 ^ 12 : ℝ) * Real.sqrt L) * Real.sqrt L ≤
        ((1386 / 10 ^ 12 : ℝ) * (1 + 2710 / 100)) * L := by
      have hst_nn : 0 ≤ stairConst (2 ^ 59) := by
        have := stairConst_two_pow_sharp (b := 59) (by decide)
        unfold stairConst
        refine mul_nonneg (by positivity) (Finset.sum_nonneg fun r hr => ?_)
        have hr' := Finset.mem_range.mp hr
        have hpos : 0 < Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * ((2 ^ 59 : ℕ) : ℝ))) := by
          apply Real.sin_pos_of_pos_of_lt_pi
          · positivity
          · rw [div_lt_iff₀ (by positivity)]
            have hlt : (2 * (r : ℝ) + 1) < 2 * ((2 ^ 59 : ℕ) : ℝ) := by exact_mod_cast (show 2 * r + 1 < 2 * 2 ^ 59 by omega)
            nlinarith [Real.pi_pos]
        positivity
      have hrew : stairConst (2 ^ 59) * ((1386 / 10 ^ 12 : ℝ) * Real.sqrt L) * Real.sqrt L =
          stairConst (2 ^ 59) * ((1386 / 10 ^ 12 : ℝ) * L) := by
        rw [mul_assoc, mul_assoc, hsqL]
      rw [hrew]
      have hst_mul := mul_le_mul_of_nonneg_right hsc59 (show 0 ≤ (1386 / 10 ^ 12 : ℝ) * L by positivity)
      linarith only [hbias, hst_mul]
    have hchain : ((63658 / 100000 : ℝ) ^ 2 / 2 -
        ((1355 / 10 ^ 12 : ℝ) + ((63659 / 100000 : ℝ) ^ 2 / 2) * (1885 / 10 ^ 12 : ℝ))) * L ≤
        (C.weightSum : ℝ) * (((1386 / 10 ^ 12 : ℝ) * (1 + 2710 / 100)) * L) :=
      hmass_ge.trans (hfl.trans (mul_le_mul_of_nonneg_left hden_le (Nat.cast_nonneg _)))
    have hnum : (5200000 : ℝ) * ((1386 / 10 ^ 12 : ℝ) * (1 + 2710 / 100)) ≤
        (63658 / 100000 : ℝ) ^ 2 / 2 - ((1355 / 10 ^ 12 : ℝ) + ((63659 / 100000 : ℝ) ^ 2 / 2) * (1885 / 10 ^ 12 : ℝ)) := by
      norm_num
    have hden_pos : 0 < ((1386 / 10 ^ 12 : ℝ) * (1 + 2710 / 100)) * L := by positivity
    have hfin : (5200000 : ℝ) * (((1386 / 10 ^ 12 : ℝ) * (1 + 2710 / 100)) * L) ≤
        (C.weightSum : ℝ) * (((1386 / 10 ^ 12 : ℝ) * (1 + 2710 / 100)) * L) := by
      have hnumL := mul_le_mul_of_nonneg_right hnum hL_pos.le
      linarith only [hnumL, hchain]
    exact_mod_cast le_of_mul_le_mul_right hfin hden_pos
  -- Part 3: `THR_s ∘ THR ≥ 16` via Hadamard–Muroga!
  have hPart3 : ∀ {s : ℕ} (C : RealThrOfLTF s (Fin (2 ^ 196)) (Fin (2 ^ 59))),
      (∀ u v, E.isValidX (boxX Secp256k1.p 196 59 u v) → C.eval u v = E.yEvenLsb (boxX Secp256k1.p 196 59 u v)) →
      16 ≤ s := by
    intro s C hC
    have hlt := realThrOfLTF_gates_lower_of_weightSum_lower (W_min := 5199999)
      (P := fun u v => E.isValidX (boxX Secp256k1.p 196 59 u v))
      (f := fun u v => E.yEvenLsb (boxX Secp256k1.p 196 59 u v))
      (fun T hT => by have := hPart2 T hT; omega) C hC
    exact succ_le_of_murogaWeightBound_gt (s₀ := 15) (B := 5199999) hlt (by have := murogaWeightBound_track6_certs.1; omega)
  exact ⟨hPart1, hPart2, hPart3⟩

/-- Helper: `E1`-sharpened operator norms on `secp256k1` `(197, 58)` for `T_mat` (`9803/10^13`) and
`D_{10000}` (`9569/10^13`) via 1-line variance dominance! -/
private lemma secp256k1_pairedSine_ops_G4E1_197_58
    (E : PrimeWeierstrassFixedGen Secp256k1.p Secp256k1.n)
    (hG4 : HasLangSheafGenus4Bound E) (hE1 : HasLangSheafEllipticBound E) :
    HasOpNormLe (Matrix.of fun (u : Fin (2 ^ 197)) (v : Fin (2 ^ 58)) => pairedSineVal E (boxX Secp256k1.p 197 58 u v))
      ((9803 / 10 ^ 13 : ℝ) * Real.sqrt ((2 ^ 197 : ℝ) * (2 ^ 58 : ℝ))) ∧
    HasOpNormLe (Matrix.of fun (u : Fin (2 ^ 197)) (v : Fin (2 ^ 58)) => pairedAbsDev E 10000 (boxX Secp256k1.p 197 58 u v))
      ((9569 / 10 ^ 13 : ℝ) * Real.sqrt ((2 ^ 197 : ℝ) * (2 ^ 58 : ℝ))) := by
  obtain ⟨hp_lo, _, hn_M, hp_M, hsqP, hc_lo, hc_hi, hPoff58, hPstar58, _, _, _, _, _, _⟩ :=
    secp256k1_common_enclosures
  have hbd : 2 ^ (197 + 58) < Secp256k1.p := hp_lo
  have h2Yp : 2 * 2 ^ 58 < Secp256k1.p := by omega
  have hdivP : (2 ^ 197 : ℝ) / (Secp256k1.p : ℝ) ≤ 1 / (2 ^ 58 : ℝ) := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (by positivity)]
    have : 2 ^ 197 * 2 ^ 58 ≤ Secp256k1.p := by rw [← pow_add]; omega
    exact_mod_cast this
  have hPfull58 : PoffStar Secp256k1.p (2 ^ 58) + (2 ^ 197 : ℝ) / (Secp256k1.p : ℝ) ≤ 889 / 10 + 1 / (2 ^ 58 : ℝ) := by linarith
  have hPnn58 : 0 ≤ PStar Secp256k1.p (2 ^ 58) := by
    unfold PStar PoffStar
    have hgt : 1 ≤ 2 * (Secp256k1.p : ℝ) / ((2 ^ 58 : ℕ) : ℝ) := by
      rw [one_le_div (by positivity)]; exact_mod_cast (by omega : 2 ^ 58 ≤ 2 * Secp256k1.p)
    have := Real.log_nonneg hgt; positivity
  have hsqP_Pstar : Real.sqrt (Secp256k1.p : ℝ) * PStar Secp256k1.p (2 ^ 58) ≤ (2 ^ 128 : ℝ) * (894 / 10 : ℝ) :=
    mul_le_mul hsqP hPstar58 hPnn58 (by positivity)
  have hc_nn : 0 ≤ absSinMean 10000 := absSinMean_nonneg 10000
  have hc4_lo : (63658 / 100000 : ℝ) ^ 4 ≤ absSinMean 10000 ^ 4 :=
    pow_le_pow_left₀ (by norm_num) hc_lo 4
  have hc4_hi : absSinMean 10000 ^ 4 ≤ (63659 / 100000 : ℝ) ^ 4 :=
    pow_le_pow_left₀ hc_nn hc_hi 4
  have hdiagV : ∀ I : Finset (ZMod Secp256k1.p), IsArithProgression I → I.card = 2 ^ 197 →
      ∑ x ∈ I, (if E.isValidX x then (1 : ℝ) else 0) ≤
        (2 ^ 197 : ℝ) / 2 + (3 / 2 : ℝ) * (2 ^ 128 : ℝ) * (894 / 10 : ℝ) := fun I hI hcard => by
    have h1 := col_valid_sum_le E (by decide : 2 ≤ 58) hbd h2Yp hI hcard; linarith
  refine ⟨?_, ?_⟩
  · have hOp := boxX_mat_hasOpNormLe_of_complete_corr (p := Secp256k1.p) (a := 197) (b := 58)
      E.hp5 (by decide) hbd h2Yp (pairedSineVal E)
      (D_col := (1 / 8 : ℝ) * (2 ^ 197 : ℝ) + (7 / 4 : ℝ) * (2 ^ 128 : ℝ) * (894 / 10 : ℝ))
      (C_off := (7 / 2 : ℝ) * (2 ^ 128 : ℝ)) (by positivity) (by positivity)
      (fun I hI hcard => by
        have hT2 : ∑ x ∈ I, pairedSineVal E x ^ 2 =
            (1 / 4 : ℝ) * (∑ x ∈ I, (if E.isValidX x then (1 : ℝ) else 0)) + ∑ x ∈ I, pairedSineSqDev E x := by
          simp_rw [(pairedSine_pointwise_identities E 10000 _).2.2.1, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
        have hDsq := (abs_le.mp (col_single_sum_le E.hp5 (by decide : 2 ≤ 58) hbd h2Yp (pairedSineSqDev E)
          (by positivity) (complete_pairedSineSqDev_single_le E hE1) hI hcard)).2
        have hDsq' : ∑ x ∈ I, pairedSineSqDev E x ≤ (11 / 8 : ℝ) * (2 ^ 128 : ℝ) * (894 / 10 : ℝ) := by
          have : (11 / 8 : ℝ) * Real.sqrt (Secp256k1.p : ℝ) * PStar Secp256k1.p (2 ^ 58) ≤
              (11 / 8 : ℝ) * (2 ^ 128 : ℝ) * (894 / 10 : ℝ) := by
            rw [mul_assoc (11 / 8 : ℝ), mul_assoc (11 / 8 : ℝ)]
            exact mul_le_mul_of_nonneg_left hsqP_Pstar (by norm_num)
          linarith only [hDsq, this]
        have hV := hdiagV I hI hcard
        rw [hT2]; linarith only [hV, hDsq'])
      (fun c hc ξ => (complete_pairedSine_corr_le E hG4 hc ξ).trans (mul_le_mul_of_nonneg_left hsqP (by positivity)))
    refine hasOpNormLe_of_sq_norm_bound (by norm_num) hOp ?_
    have hstep := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPfull58 (by positivity : (0 : ℝ) ≤ (7 / 2 : ℝ) * (2 ^ 128 : ℝ)))
      (by positivity : (0 : ℝ) ≤ (2 ^ 58 : ℝ))
    linarith [show ((1 / 8 : ℝ) * (2 ^ 197 : ℝ) + (7 / 4 : ℝ) * (2 ^ 128 : ℝ) * (894 / 10 : ℝ)) +
        (2 ^ 58 : ℝ) * (((7 / 2 : ℝ) * (2 ^ 128 : ℝ)) * (889 / 10 + 1 / (2 ^ 58 : ℝ))) ≤
        (9803 / 10 ^ 13 : ℝ) ^ 2 * ((2 ^ 197 : ℝ) * (2 ^ 58 : ℝ)) by norm_num]
  · have hOp := boxX_mat_hasOpNormLe_of_complete_corr (p := Secp256k1.p) (a := 197) (b := 58)
      E.hp5 (by decide) hbd h2Yp (pairedAbsDev E 10000)
      (D_col := (1 / 2 : ℝ) * (1 / 4 - (63658 / 100000 : ℝ) ^ 4) * (2 ^ 197 : ℝ) +
        (7 / 4 + 11 * (63659 / 100000 : ℝ) ^ 4) * (2 ^ 128 : ℝ) * (894 / 10 : ℝ))
      (C_off := 31 * (63659 / 100000 : ℝ) ^ 4 * (2 ^ 128 : ℝ)) (by positivity) (by positivity)
      (fun I hI hcard => by
        have hpt := Finset.sum_le_sum fun x (_ : x ∈ I) =>
          (pairedSine_pointwise_identities E 10000 x).2.2.2.2.1
        have hsplit : ∑ x ∈ I, ((1 / 4 - absSinMean 10000 ^ 4) * (if E.isValidX x then (1 : ℝ) else 0) +
              pairedSineSqDev E x - 2 * absSinMean 10000 ^ 2 * pairedAbsDev E 10000 x) =
            (1 / 4 - absSinMean 10000 ^ 4) * (∑ x ∈ I, if E.isValidX x then (1 : ℝ) else 0) +
            (∑ x ∈ I, pairedSineSqDev E x) -
            2 * absSinMean 10000 ^ 2 * (∑ x ∈ I, pairedAbsDev E 10000 x) := by
          simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
        rw [hsplit] at hpt
        have hDsq := (abs_le.mp (col_single_sum_le E.hp5 (by decide : 2 ≤ 58) hbd h2Yp (pairedSineSqDev E)
          (by positivity) (complete_pairedSineSqDev_single_le E hE1) hI hcard)).2
        have hDabs := (abs_le.mp (col_single_sum_le E.hp5 (by decide : 2 ≤ 58) hbd h2Yp (pairedAbsDev E 10000)
          (by positivity) (complete_pairedAbsDev_single_le E hE1 hn_M hp_M) hI hcard)).1
        have hV := hdiagV I hI hcard
        have hV_nn : 0 ≤ ∑ x ∈ I, (if E.isValidX x then (1 : ℝ) else 0) :=
          Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
        have hterm1 : (1 / 4 - absSinMean 10000 ^ 4) * (∑ x ∈ I, if E.isValidX x then (1 : ℝ) else 0) ≤
            (1 / 4 - (63658 / 100000 : ℝ) ^ 4) * ((2 ^ 197 : ℝ) / 2 + (3 / 2 : ℝ) * (2 ^ 128 : ℝ) * (894 / 10 : ℝ)) :=
          mul_le_mul (by linarith only [hc4_lo]) hV hV_nn (by norm_num)
        have hterm1' : (1 / 4 - (63658 / 100000 : ℝ) ^ 4) * ((2 ^ 197 : ℝ) / 2 + (3 / 2 : ℝ) * (2 ^ 128 : ℝ) * (894 / 10 : ℝ)) ≤
            (1 / 2 : ℝ) * (1 / 4 - (63658 / 100000 : ℝ) ^ 4) * (2 ^ 197 : ℝ) +
              (3 / 8 : ℝ) * (2 ^ 128 : ℝ) * (894 / 10 : ℝ) := by
          have : (0 : ℝ) ≤ (63658 / 100000 : ℝ) ^ 4 * ((3 / 2 : ℝ) * (2 ^ 128 : ℝ) * (894 / 10 : ℝ)) := by positivity
          linarith only [this]
        have hterm3 : -(2 * absSinMean 10000 ^ 2 * (∑ x ∈ I, pairedAbsDev E 10000 x)) ≤
            11 * (63659 / 100000 : ℝ) ^ 4 * (2 ^ 128 : ℝ) * (894 / 10 : ℝ) := by
          have h1 : -(∑ x ∈ I, pairedAbsDev E 10000 x) ≤ (11 / 2 : ℝ) * absSinMean 10000 ^ 2 * ((2 ^ 128 : ℝ) * (894 / 10 : ℝ)) := by
            have : (11 / 2 : ℝ) * absSinMean 10000 ^ 2 * Real.sqrt (Secp256k1.p : ℝ) * PStar Secp256k1.p (2 ^ 58) ≤
                (11 / 2 : ℝ) * absSinMean 10000 ^ 2 * ((2 ^ 128 : ℝ) * (894 / 10 : ℝ)) := by
              rw [mul_assoc ((11 / 2 : ℝ) * absSinMean 10000 ^ 2)]
              exact mul_le_mul_of_nonneg_left hsqP_Pstar (by positivity)
            linarith only [hDabs, this]
          have h2 : -(2 * absSinMean 10000 ^ 2 * (∑ x ∈ I, pairedAbsDev E 10000 x)) =
              (2 * absSinMean 10000 ^ 2) * (-(∑ x ∈ I, pairedAbsDev E 10000 x)) := by ring
          rw [h2]
          calc (2 * absSinMean 10000 ^ 2) * (-(∑ x ∈ I, pairedAbsDev E 10000 x))
              ≤ (2 * absSinMean 10000 ^ 2) * ((11 / 2 : ℝ) * absSinMean 10000 ^ 2 * ((2 ^ 128 : ℝ) * (894 / 10 : ℝ))) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = 11 * absSinMean 10000 ^ 4 * ((2 ^ 128 : ℝ) * (894 / 10 : ℝ)) := by ring
            _ ≤ 11 * (63659 / 100000 : ℝ) ^ 4 * (2 ^ 128 : ℝ) * (894 / 10 : ℝ) := by
                have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc4_hi (by norm_num : (0 : ℝ) ≤ 11))
                  (by positivity : (0 : ℝ) ≤ (2 ^ 128 : ℝ) * (894 / 10 : ℝ))
                linarith only [this]
        have hDsq' : ∑ x ∈ I, pairedSineSqDev E x ≤ (11 / 8 : ℝ) * (2 ^ 128 : ℝ) * (894 / 10 : ℝ) := by
          have : (11 / 8 : ℝ) * Real.sqrt (Secp256k1.p : ℝ) * PStar Secp256k1.p (2 ^ 58) ≤
              (11 / 8 : ℝ) * (2 ^ 128 : ℝ) * (894 / 10 : ℝ) := by
            rw [mul_assoc (11 / 8 : ℝ), mul_assoc (11 / 8 : ℝ)]
            exact mul_le_mul_of_nonneg_left hsqP_Pstar (by norm_num)
          linarith only [hDsq, this]
        linarith only [hpt, hterm1, hterm1', hterm3, hDsq'])
      (fun c hc ξ => (complete_pairedAbsDev_corr_le E hG4 hn_M hp_M hc ξ).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hc4_hi (by norm_num)) hsqP (Real.sqrt_nonneg _) (by positivity)))
    refine hasOpNormLe_of_sq_norm_bound (by norm_num) hOp ?_
    have hstep := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPfull58 (by positivity : (0 : ℝ) ≤ 31 * (63659 / 100000 : ℝ) ^ 4 * (2 ^ 128 : ℝ)))
      (by positivity : (0 : ℝ) ≤ (2 ^ 58 : ℝ))
    linarith [show ((1 / 2 : ℝ) * (1 / 4 - (63658 / 100000 : ℝ) ^ 4) * (2 ^ 197 : ℝ) +
          (7 / 4 + 11 * (63659 / 100000 : ℝ) ^ 4) * (2 ^ 128 : ℝ) * (894 / 10 : ℝ)) +
        (2 ^ 58 : ℝ) * ((31 * (63659 / 100000 : ℝ) ^ 4 * (2 ^ 128 : ℝ)) * (889 / 10 + 1 / (2 ^ 58 : ℝ))) ≤
        (9569 / 10 ^ 13 : ℝ) ^ 2 * ((2 ^ 197 : ℝ) * (2 ^ 58 : ℝ)) by norm_num]

/-- `[ADVANCE]` **FLAGSHIP 2 — Bitcoin `secp256k1` BIP-340 Even-`y` Record Floors under `(HasLangSheafGenus4Bound, HasLangSheafEllipticBound)` (exact same hypotheses as `Track1.secp256k1_langSheaf_floors`!):**
- **`85,800,000 ≤ signRank`** on `(197, 58)` (**40.0× over Track 1's `2,145,761`**, **2.32× over Astra's `37M`!**)
- **`7,750,000 ≤ C.weightSum`** (`THR_W ∘ RealLTF`) on `(197, 58)` (**52.0× over Track 1's `148,995`**, **3.23× over Astra's `2.4M`!**)
- **`17 ≤ s`** (`THR_s ∘ THR`) on `(197, 58)` (**NEW RECORD `≥ 17`**, strictly beating `M(16) = 7,021,920`!) -/
theorem secp256k1_pairedSine_G4E1_floors
    (E : PrimeWeierstrassFixedGen Secp256k1.p Secp256k1.n)
    (hG4 : HasLangSheafGenus4Bound E) (hE1 : HasLangSheafEllipticBound E) :
    (∀ F : Fin (2 ^ 197) → Fin (2 ^ 58) → Bool,
      (∀ u v, E.isValidX (boxX Secp256k1.p 197 58 u v) → F u v = E.yEvenLsb (boxX Secp256k1.p 197 58 u v)) →
      85800000 ≤ signRank (boolSignMatrix F)) ∧
    (∀ {s : ℕ} (C : ThrOfLTF s (Fin (2 ^ 197)) (Fin (2 ^ 58))),
      (∀ u v, E.isValidX (boxX Secp256k1.p 197 58 u v) → C.eval u v = E.yEvenLsb (boxX Secp256k1.p 197 58 u v)) →
      7750000 ≤ C.weightSum) ∧
    (∀ {s : ℕ} (C : RealThrOfLTF s (Fin (2 ^ 197)) (Fin (2 ^ 58))),
      (∀ u v, E.isValidX (boxX Secp256k1.p 197 58 u v) → C.eval u v = E.yEvenLsb (boxX Secp256k1.p 197 58 u v)) →
      17 ≤ s) := by
  obtain ⟨hp_lo, _, hn_M, hp_M, hsqP, hc_lo, hc_hi, _, _, _, _, _, hPfull, hsc58, _⟩ :=
    secp256k1_common_enclosures
  have hbd : 2 ^ (197 + 58) < Secp256k1.p := hp_lo
  have hc_nn : 0 ≤ absSinMean 10000 := absSinMean_nonneg 10000
  have hmu_lo : (63658 / 100000 : ℝ) ^ 2 / 2 ≤ absSinMean 10000 ^ 2 / 2 :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hc_lo 2) (by norm_num)
  have hmu_hi : absSinMean 10000 ^ 2 / 2 ≤ (63659 / 100000 : ℝ) ^ 2 / 2 :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ hc_nn hc_hi 2) (by norm_num)
  have hmu_pos : 0 < absSinMean 10000 ^ 2 / 2 := lt_of_lt_of_le (by norm_num) hmu_lo
  let M : Matrix (Fin (2 ^ 197)) (Fin (2 ^ 58)) ℝ :=
    Matrix.of fun u v => pairedSineVal E (boxX Secp256k1.p 197 58 u v)
  let Dmat : Matrix (Fin (2 ^ 197)) (Fin (2 ^ 58)) ℝ :=
    Matrix.of fun u v => pairedAbsDev E 10000 (boxX Secp256k1.p 197 58 u v)
  obtain ⟨hOpT, hOpD⟩ := secp256k1_pairedSine_ops_G4E1_197_58 E hG4 hE1
  have hOpChi := (secp256k1_pairedSine_ops_G4_only_197_58 E hG4).2.2
  -- Part 1: Sign-rank ≥ 85,800,000!
  have hPart1 : ∀ F : Fin (2 ^ 197) → Fin (2 ^ 58) → Bool,
      (∀ u v, E.isValidX (boxX Secp256k1.p 197 58 u v) → F u v = E.yEvenLsb (boxX Secp256k1.p 197 58 u v)) →
      85800000 ≤ signRank (boolSignMatrix F) := by
    intro F hF
    let Emat : Matrix (Fin (2 ^ 197)) (Fin (2 ^ 58)) ℝ :=
      (absSinMean 10000 ^ 2 / 2) • chiMat Secp256k1.p E.a_c E.b_c 197 58 + Dmat
    have hOpE : HasOpNormLe Emat
        (((absSinMean 10000 ^ 2 / 2) * (2093 / 10 ^ 12 : ℝ) + (9569 / 10 ^ 13 : ℝ)) *
          Real.sqrt ((2 ^ 197 : ℝ) * (2 ^ 58 : ℝ))) := by
      have h1 := hasOpNormLe_add (hasOpNormLe_smul hmu_pos.le hOpChi) hOpD
      have heq : (absSinMean 10000 ^ 2 / 2) * ((2093 / 10 ^ 12 : ℝ) * Real.sqrt ((2 ^ 197 : ℝ) * (2 ^ 58 : ℝ))) +
          (9569 / 10 ^ 13 : ℝ) * Real.sqrt ((2 ^ 197 : ℝ) * (2 ^ 58 : ℝ)) =
          ((absSinMean 10000 ^ 2 / 2) * (2093 / 10 ^ 12 : ℝ) + (9569 / 10 ^ 13 : ℝ)) *
            Real.sqrt ((2 ^ 197 : ℝ) * (2 ^ 58 : ℝ)) := by ring
      rwa [heq] at h1
    have hnn : ∀ u v, 0 ≤ M u v * boolSignMatrix F u v := fun u v => by
      simp only [M, Matrix.of_apply, boolSignMatrix]
      by_cases hv : E.isValidX (boxX Secp256k1.p 197 58 u v)
      · rw [hF u v hv]; exact (pairedSine_pointwise_identities E 10000 _).1
      · simp [pairedSineVal, hv]
    have hdec : ∀ u v, (absSinMean 10000 ^ 2 / 2) + Emat u v ≤ M u v * boolSignMatrix F u v := fun u v => by
      have hMS : M u v * boolSignMatrix F u v = |M u v| := by
        have h1 := abs_of_nonneg (hnn u v)
        have hsb : |boolSignMatrix F u v| = 1 := by simp only [boolSignMatrix, Matrix.of_apply]; cases F u v <;> simp [boolSign]
        rw [abs_mul, hsb, mul_one] at h1; exact h1.symm
      rw [hMS]
      have h := (pairedSine_pointwise_identities E 10000 (boxX Secp256k1.p 197 58 u v)).2.2.2.1
      simp only [M, Emat, Dmat, chiMat, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      linarith only [h]
    have hSR := weighted_partial_to_total_signRank_lower (isSignMatrix_boolSignMatrix F) hmu_pos hOpT hOpE hnn hdec
    simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at hSR
    have hsq_pos : 0 < Real.sqrt ((2 ^ 197 : ℝ) * (2 ^ 58 : ℝ)) := by positivity
    have hsum_le : (9803 / 10 ^ 13 : ℝ) + ((absSinMean 10000 ^ 2 / 2) * (2093 / 10 ^ 12 : ℝ) + (9569 / 10 ^ 13 : ℝ)) ≤
        (9803 / 10 ^ 13 : ℝ) + (((63659 / 100000 : ℝ) ^ 2 / 2) * (2093 / 10 ^ 12 : ℝ) + (9569 / 10 ^ 13 : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_right hmu_hi (by norm_num : (0 : ℝ) ≤ 2093 / 10 ^ 12)
      linarith only [hm]
    have hfactor : (absSinMean 10000 ^ 2 / 2) ≤ (signRank (boolSignMatrix F) : ℝ) *
        ((9803 / 10 ^ 13 : ℝ) + (((63659 / 100000 : ℝ) ^ 2 / 2) * (2093 / 10 ^ 12 : ℝ) + (9569 / 10 ^ 13 : ℝ))) := by
      have h1 : (absSinMean 10000 ^ 2 / 2) * Real.sqrt ((2 ^ 197 : ℝ) * (2 ^ 58 : ℝ)) ≤
          ((signRank (boolSignMatrix F) : ℝ) *
            ((9803 / 10 ^ 13 : ℝ) + ((absSinMean 10000 ^ 2 / 2) * (2093 / 10 ^ 12 : ℝ) + (9569 / 10 ^ 13 : ℝ)))) *
            Real.sqrt ((2 ^ 197 : ℝ) * (2 ^ 58 : ℝ)) := by linarith
      exact (le_of_mul_le_mul_right h1 hsq_pos).trans (mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _))
    have hnum : (85800000 : ℝ) *
        ((9803 / 10 ^ 13 : ℝ) + (((63659 / 100000 : ℝ) ^ 2 / 2) * (2093 / 10 ^ 12 : ℝ) + (9569 / 10 ^ 13 : ℝ))) ≤
        (63658 / 100000 : ℝ) ^ 2 / 2 := by norm_num
    have hden_pos : (0 : ℝ) < (9803 / 10 ^ 13 : ℝ) + (((63659 / 100000 : ℝ) ^ 2 / 2) * (2093 / 10 ^ 12 : ℝ) + (9569 / 10 ^ 13 : ℝ)) := by
      norm_num
    exact_mod_cast le_of_mul_le_mul_right (hnum.trans (hmu_lo.trans hfactor)) hden_pos
  -- Part 2: `MAJ ∘ RealLTF ≥ 7,750,000` on `(197, 58)`!
  have hPart2 : ∀ {s : ℕ} (C : ThrOfLTF s (Fin (2 ^ 197)) (Fin (2 ^ 58))),
      (∀ u v, E.isValidX (boxX Secp256k1.p 197 58 u v) → C.eval u v = E.yEvenLsb (boxX Secp256k1.p 197 58 u v)) →
      7750000 ≤ C.weightSum := by
    intro s C hC
    have hlog_nn : 0 ≤ (2 / Real.pi) * Real.log (Secp256k1.p : ℝ) + 17 / 10 := by
      have : 0 ≤ Real.log (Secp256k1.p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Secp256k1.p))
      positivity
    have hbias : |∑ u : Fin (2 ^ 197), ∑ v : Fin (2 ^ 58), M u v| ≤ 2 * (2 ^ 128 : ℝ) * 115 := by
      have hcomp := sum_boxX_abs_le_of_complete (p := Secp256k1.p) (a := 197) (b := 58) E.hp5 hbd
        (pairedSineVal E) (by positivity) (complete_pairedSine_single_le E hE1)
      exact hcomp.trans (mul_le_mul (mul_le_mul_of_nonneg_left hsqP (by norm_num)) hPfull hlog_nn (by positivity))
    have hsumD_abs : |∑ u : Fin (2 ^ 197), ∑ v : Fin (2 ^ 58), Dmat u v| ≤
        (11 / 2 : ℝ) * (63659 / 100000 : ℝ) ^ 2 * (2 ^ 128 : ℝ) * 115 := by
      have hcomp := sum_boxX_abs_le_of_complete (p := Secp256k1.p) (a := 197) (b := 58) E.hp5 hbd
        (pairedAbsDev E 10000) (by positivity) (complete_pairedAbsDev_single_le E hE1 hn_M hp_M)
      have hM_le : (11 / 2 : ℝ) * absSinMean 10000 ^ 2 * Real.sqrt (Secp256k1.p : ℝ) ≤
          (11 / 2 : ℝ) * (63659 / 100000 : ℝ) ^ 2 * (2 ^ 128 : ℝ) := by
        have h1 : absSinMean 10000 ^ 2 ≤ (63659 / 100000 : ℝ) ^ 2 := pow_le_pow_left₀ hc_nn hc_hi 2
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) hsqP (Real.sqrt_nonneg _) (by positivity)
      exact hcomp.trans (mul_le_mul hM_le hPfull hlog_nn (by positivity))
    have hsumChi_abs : |∑ u : Fin (2 ^ 197), ∑ v : Fin (2 ^ 58), chiMat Secp256k1.p E.a_c E.b_c 197 58 u v| ≤
        3 * (2 ^ 128 : ℝ) * 115 := by
      obtain ⟨hf_mon, hf_deg, hf_nsq⟩ := weierstrass_cubic_not_isSquare E.a_c E.b_c
      have hFour : ∀ ξ : ZMod Secp256k1.p,
          ‖∑ x : ZMod Secp256k1.p, (ZMod.stdAddChar (ξ * x) : ℂ) *
            ((quadraticChar (ZMod Secp256k1.p) (x ^ 3 + E.a_c * x + E.b_c) : ℝ) : ℂ)‖ ≤
          3 * Real.sqrt (Secp256k1.p : ℝ) := fun ξ => by
        have hw := norm_sum_quadraticChar_eval_mul_stdAddChar_le (by have := E.hp5; omega : 3 ≤ Secp256k1.p) hf_mon hf_nsq ξ
        have hev : ∀ x : ZMod Secp256k1.p,
            (Polynomial.X ^ 3 + Polynomial.C E.a_c * Polynomial.X + Polynomial.C E.b_c : (ZMod Secp256k1.p)[X]).eval x =
            x ^ 3 + E.a_c * x + E.b_c := fun x => by simp
        simp_rw [hev] at hw
        have hcoeff : ((if ξ = 0 then (Polynomial.X ^ 3 + Polynomial.C E.a_c * Polynomial.X + Polynomial.C E.b_c : (ZMod Secp256k1.p)[X]).natDegree - 1
            else (Polynomial.X ^ 3 + Polynomial.C E.a_c * Polynomial.X + Polynomial.C E.b_c : (ZMod Secp256k1.p)[X]).natDegree : ℕ) : ℝ) ≤ 3 := by
          rw [hf_deg]; split_ifs <;> norm_num
        have hcomm : ∑ x : ZMod Secp256k1.p, (ZMod.stdAddChar (ξ * x) : ℂ) * ((quadraticChar (ZMod Secp256k1.p) (x ^ 3 + E.a_c * x + E.b_c) : ℝ) : ℂ) =
            ∑ x : ZMod Secp256k1.p, (quadraticChar (ZMod Secp256k1.p) (x ^ 3 + E.a_c * x + E.b_c) : ℂ) * (ZMod.stdAddChar (ξ * x) : ℂ) :=
          Finset.sum_congr rfl fun x _ => by push_cast; ring
        rw [hcomm]; exact hw.trans (mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg _))
      have hcomp := sum_boxX_abs_le_of_complete (p := Secp256k1.p) (a := 197) (b := 58) E.hp5 hbd
        (fun x => (quadraticChar (ZMod Secp256k1.p) (x ^ 3 + E.a_c * x + E.b_c) : ℝ)) (by positivity) hFour
      exact hcomp.trans (mul_le_mul (mul_le_mul_of_nonneg_left hsqP (by norm_num)) hPfull hlog_nn (by positivity))
    set L : ℝ := (2 ^ 197 : ℝ) * (2 ^ 58 : ℝ)
    have hL_pos : 0 < L := by dsimp only [L]; positivity
    have hsqL : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
    have hmass_ge : ((63658 / 100000 : ℝ) ^ 2 / 2) * L - 7 * (63659 / 100000 : ℝ) ^ 2 * (2 ^ 128 : ℝ) * 115 ≤
        ∑ u : Fin (2 ^ 197), ∑ v : Fin (2 ^ 58), |M u v| := by
      have hpt : ∑ u : Fin (2 ^ 197), ∑ v : Fin (2 ^ 58),
            ((absSinMean 10000 ^ 2 / 2) +
              (absSinMean 10000 ^ 2 / 2) * chiMat Secp256k1.p E.a_c E.b_c 197 58 u v + Dmat u v) ≤
          ∑ u : Fin (2 ^ 197), ∑ v : Fin (2 ^ 58), |M u v| :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
          (pairedSine_pointwise_identities E 10000 (boxX Secp256k1.p 197 58 u v)).2.2.2.1
      have hsplit : ∑ u : Fin (2 ^ 197), ∑ v : Fin (2 ^ 58),
            ((absSinMean 10000 ^ 2 / 2) +
              (absSinMean 10000 ^ 2 / 2) * chiMat Secp256k1.p E.a_c E.b_c 197 58 u v + Dmat u v) =
          (absSinMean 10000 ^ 2 / 2) * L +
          (absSinMean 10000 ^ 2 / 2) * (∑ u, ∑ v, chiMat Secp256k1.p E.a_c E.b_c 197 58 u v) +
          (∑ u, ∑ v, Dmat u v) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        dsimp only [L]; push_cast; ring
      rw [hsplit] at hpt
      have hchi_lo := (abs_le.mp hsumChi_abs).1
      have hD_lo := (abs_le.mp hsumD_abs).1
      have h1 : -(((63659 / 100000 : ℝ) ^ 2 / 2) * (3 * (2 ^ 128 : ℝ) * 115)) ≤
          (absSinMean 10000 ^ 2 / 2) * (∑ u, ∑ v, chiMat Secp256k1.p E.a_c E.b_c 197 58 u v) := by
        have hs1 := mul_le_mul_of_nonneg_left hchi_lo hmu_pos.le
        have hs2 := mul_le_mul_of_nonneg_right hmu_hi (show 0 ≤ 3 * (2 ^ 128 : ℝ) * 115 by positivity)
        linarith only [hs1, hs2]
      have h2 : ((63658 / 100000 : ℝ) ^ 2 / 2) * L ≤ (absSinMean 10000 ^ 2 / 2) * L :=
        mul_le_mul_of_nonneg_right hmu_lo hL_pos.le
      linarith only [hpt, h1, h2, hD_lo]
    have hbias_lt : |∑ u : Fin (2 ^ 197), ∑ v : Fin (2 ^ 58), M u v| <
        ∑ u : Fin (2 ^ 197), ∑ v : Fin (2 ^ 58), |M u v| := by
      have hgap : 2 * (2 ^ 128 : ℝ) * 115 <
          ((63658 / 100000 : ℝ) ^ 2 / 2) * L - 7 * (63659 / 100000 : ℝ) ^ 2 * (2 ^ 128 : ℝ) * 115 := by
        dsimp only [L]; norm_num
      linarith
    have hagree : ∀ u v, 0 ≤ M u v * (boolSign (C.eval u v) : ℝ) := fun u v => by
      simp only [M, Matrix.of_apply]
      by_cases hv : E.isValidX (boxX Secp256k1.p 197 58 u v)
      · rw [hC u v hv]; exact (pairedSine_pointwise_identities E 10000 _).1
      · simp [pairedSineVal, hv]
    have : Nonempty (Fin (2 ^ 58)) := ⟨⟨0, Nat.two_pow_pos 58⟩⟩
    have hfl := partial_thrOfLTF_weightSum_biasAware C hOpT hagree hbias_lt
    simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at hfl
    have hden_le : |∑ u : Fin (2 ^ 197), ∑ v : Fin (2 ^ 58), M u v| +
        stairConst (2 ^ 58) * ((9803 / 10 ^ 13 : ℝ) * Real.sqrt L) * Real.sqrt L ≤
        2 * (2 ^ 128 : ℝ) * 115 + (2666 / 100 : ℝ) * (9803 / 10 ^ 13 : ℝ) * L := by
      have hrew : stairConst (2 ^ 58) * ((9803 / 10 ^ 13 : ℝ) * Real.sqrt L) * Real.sqrt L =
          stairConst (2 ^ 58) * ((9803 / 10 ^ 13 : ℝ) * L) := by
        rw [mul_assoc, mul_assoc, hsqL]
      rw [hrew]
      have hst_mul := mul_le_mul_of_nonneg_right hsc58 (show 0 ≤ (9803 / 10 ^ 13 : ℝ) * L by positivity)
      linarith only [hbias, hst_mul]
    have hchain := hmass_ge.trans (hfl.trans (mul_le_mul_of_nonneg_left hden_le (Nat.cast_nonneg _)))
    have hnum : (7750000 : ℝ) * (2 * (2 ^ 128 : ℝ) * 115 + (2666 / 100 : ℝ) * (9803 / 10 ^ 13 : ℝ) * L) ≤
        ((63658 / 100000 : ℝ) ^ 2 / 2) * L - 7 * (63659 / 100000 : ℝ) ^ 2 * (2 ^ 128 : ℝ) * 115 := by
      dsimp only [L]; norm_num
    have hden_pos : 0 < 2 * (2 ^ 128 : ℝ) * 115 + (2666 / 100 : ℝ) * (9803 / 10 ^ 13 : ℝ) * L := by positivity
    exact_mod_cast le_of_mul_le_mul_right (hnum.trans hchain) hden_pos
  -- Part 3: **`THR_s ∘ THR ≥ 17`** via Hadamard–Muroga (`M(16) ≤ 7,021,936 < 7,750,000`!)
  have hPart3 : ∀ {s : ℕ} (C : RealThrOfLTF s (Fin (2 ^ 197)) (Fin (2 ^ 58))),
      (∀ u v, E.isValidX (boxX Secp256k1.p 197 58 u v) → C.eval u v = E.yEvenLsb (boxX Secp256k1.p 197 58 u v)) →
      17 ≤ s := by
    intro s C hC
    have hlt := realThrOfLTF_gates_lower_of_weightSum_lower (W_min := 7749999)
      (P := fun u v => E.isValidX (boxX Secp256k1.p 197 58 u v))
      (f := fun u v => E.yEvenLsb (boxX Secp256k1.p 197 58 u v))
      (fun T hT => by have := hPart2 T hT; omega) C hC
    exact succ_le_of_murogaWeightBound_gt (s₀ := 16) (B := 7749999) hlt (by have := murogaWeightBound_track6_certs.2; omega)
  exact ⟨hPart1, hPart2, hPart3⟩

/-! ### 3D. Flagship 3: Literal Compressed Bitcoin Public Key `(x, yOdd)` (`0x02`/`0x03`) Inheritance -/

/-- Canonical scalar `k ∈ {1, ..., n - 1}` encoded by a Bitcoin compressed public key `(x, yOdd)`. -/
noncomputable def compressedKeyScalar {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (E : PrimeWeierstrassFixedGen p n) (x : ZMod p) (yOdd : Bool) : ℕ :=
  if E.isValidX x then (if yOdd then n - E.kEven x else E.kEven x) else 0

/-- Literal secret-scalar parity bit `lsb(k)` of the compressed public key `(x, yOdd)`. -/
noncomputable def compressedKeyLsb {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (E : PrimeWeierstrassFixedGen p n) (x : ZMod p) (yOdd : Bool) : Bool :=
  decide (compressedKeyScalar E x yOdd % 2 = 1)

private lemma compressedKeyLsb_false_eq {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (E : PrimeWeierstrassFixedGen p n) {x : ZMod p} (hv : E.isValidX x) :
    compressedKeyLsb E x false = E.yEvenLsb x := by
  unfold compressedKeyLsb compressedKeyScalar PrimeWeierstrassFixedGen.yEvenLsb
  simp [hv]

private lemma signRank_submatrix_le {X Y X' Y' : Type*} [Fintype X']
    {M : Matrix X' Y' ℝ} (hM : IsSignMatrix M) (f : X → X') (g : Y → Y') :
    signRank (M.submatrix f g) ≤ signRank M := by
  obtain ⟨u, v, huv⟩ := signRank_exists_realization hM
  exact signRank_le_of_signRealizes (u := u ∘ f) (v := v ∘ g) (fun x y => huv (f x) (g y))

private def realThrOfLTFComap {s : ℕ} {X Y X' Y' : Type*} (C : RealThrOfLTF s X Y)
    (fX : X' → X) (fY : Y' → Y) : RealThrOfLTF s X' Y' where
  gates i := (C.gates i).comap fX fY
  top := C.top

/-- `[ADVANCE]` **FLAGSHIP 3 — Bitcoin `secp256k1` Literal Compressed Public Key `(x, y_parity)` (`0x02`/`0x03`):**
Regardless of whether the 1-bit `y`-parity prefix sits on the row party OR the column party,
`compressedKeyLsb` inherits the full Flagship 2 floors:
`85,800,000 ≤ signRank`, `7,750,000 ≤ THR_W ∘ RealLTF`, and **`17 ≤ THR_s ∘ THR`**! -/
theorem secp256k1_compressedKey_pairedSine_floors
    (E : PrimeWeierstrassFixedGen Secp256k1.p Secp256k1.n)
    (hG4 : HasLangSheafGenus4Bound E) (hE1 : HasLangSheafEllipticBound E) :
    ((∀ F : (Fin (2 ^ 197) × Bool) → Fin (2 ^ 58) → Bool,
        (∀ u v yOdd, E.isValidX (boxX Secp256k1.p 197 58 u v) →
          F (u, yOdd) v = compressedKeyLsb E (boxX Secp256k1.p 197 58 u v) yOdd) →
        85800000 ≤ signRank (boolSignMatrix F)) ∧
     (∀ {s : ℕ} (C : ThrOfLTF s (Fin (2 ^ 197) × Bool) (Fin (2 ^ 58))),
        (∀ u v yOdd, E.isValidX (boxX Secp256k1.p 197 58 u v) →
          C.eval (u, yOdd) v = compressedKeyLsb E (boxX Secp256k1.p 197 58 u v) yOdd) →
        7750000 ≤ C.weightSum) ∧
     (∀ {s : ℕ} (C : RealThrOfLTF s (Fin (2 ^ 197) × Bool) (Fin (2 ^ 58))),
        (∀ u v yOdd, E.isValidX (boxX Secp256k1.p 197 58 u v) →
          C.eval (u, yOdd) v = compressedKeyLsb E (boxX Secp256k1.p 197 58 u v) yOdd) →
        17 ≤ s)) ∧
    ((∀ F : Fin (2 ^ 197) → (Fin (2 ^ 58) × Bool) → Bool,
        (∀ u v yOdd, E.isValidX (boxX Secp256k1.p 197 58 u v) →
          F u (v, yOdd) = compressedKeyLsb E (boxX Secp256k1.p 197 58 u v) yOdd) →
        85800000 ≤ signRank (boolSignMatrix F)) ∧
     (∀ {s : ℕ} (C : ThrOfLTF s (Fin (2 ^ 197)) (Fin (2 ^ 58) × Bool)),
        (∀ u v yOdd, E.isValidX (boxX Secp256k1.p 197 58 u v) →
          C.eval u (v, yOdd) = compressedKeyLsb E (boxX Secp256k1.p 197 58 u v) yOdd) →
        7750000 ≤ C.weightSum) ∧
     (∀ {s : ℕ} (C : RealThrOfLTF s (Fin (2 ^ 197)) (Fin (2 ^ 58) × Bool)),
        (∀ u v yOdd, E.isValidX (boxX Secp256k1.p 197 58 u v) →
          C.eval u (v, yOdd) = compressedKeyLsb E (boxX Secp256k1.p 197 58 u v) yOdd) →
        17 ≤ s)) := by
  obtain ⟨hSR, hW, hS⟩ := secp256k1_pairedSine_G4E1_floors E hG4 hE1
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro F hF
    let F0 : Fin (2 ^ 197) → Fin (2 ^ 58) → Bool := fun u v => F (u, false) v
    have hsub : boolSignMatrix F0 = (boolSignMatrix F).submatrix (fun u => (u, false)) id := by
      ext u v; rfl
    exact (hSR F0 fun u v hv => (hF u v false hv).trans (compressedKeyLsb_false_eq E hv)).trans
      (by rw [hsub]; exact signRank_submatrix_le (isSignMatrix_boolSignMatrix F) _ _)
  · intro s C hC
    let C0 : ThrOfLTF s (Fin (2 ^ 197)) (Fin (2 ^ 58)) :=
      { gates := fun i => (C.gates i).comap (fun u => (u, false)) id
        weights := C.weights, threshold := C.threshold }
    exact hW C0 fun u v hv => (hC u v false hv).trans (compressedKeyLsb_false_eq E hv)
  · intro s C hC
    exact hS (realThrOfLTFComap C (fun u => (u, false)) id)
      fun u v hv => (hC u v false hv).trans (compressedKeyLsb_false_eq E hv)
  · intro F hF
    let F0 : Fin (2 ^ 197) → Fin (2 ^ 58) → Bool := fun u v => F u (v, false)
    have hsub : boolSignMatrix F0 = (boolSignMatrix F).submatrix id (fun v => (v, false)) := by
      ext u v; rfl
    exact (hSR F0 fun u v hv => (hF u v false hv).trans (compressedKeyLsb_false_eq E hv)).trans
      (by rw [hsub]; exact signRank_submatrix_le (isSignMatrix_boolSignMatrix F) _ _)
  · intro s C hC
    let C0 : ThrOfLTF s (Fin (2 ^ 197)) (Fin (2 ^ 58)) :=
      { gates := fun i => (C.gates i).comap id (fun v => (v, false))
        weights := C.weights, threshold := C.threshold }
    exact hW C0 fun u v hv => (hC u v false hv).trans (compressedKeyLsb_false_eq E hv)
  · intro s C hC
    exact hS (realThrOfLTFComap C id (fun v => (v, false)))
      fun u v hv => (hC u v false hv).trans (compressedKeyLsb_false_eq E hv)

/-- `[ADVANCE]` **FLAGSHIP 5 (BONUS) — Bitcoin `secp256k1` `g_min` (`xOnlyLsb`) Single-Cosine Witness Floors:**
Using `T_min(x) = cos(2π ((n-1)/2) k / n)` and `abs_cos_fourier_trunc_le` under `(hG4, hE1)`:
- **`132,300,000 ≤ signRank`** on `(197, 58)` (**5.54× over Track 1's `23,903,366`!**)
- **`10,390,000 ≤ C.weightSum`** (`THR_W ∘ RealLTF`) on `(197, 58)` (**7.16× over Track 1's `1,450,805`!**)
- **`17 ≤ s`** (`THR_s ∘ THR`) on `(197, 58)` (**+2 gates over Track 1's `15`!**) -/
theorem secp256k1_cosine_gMin_floors
    (E : PrimeWeierstrassFixedGen Secp256k1.p Secp256k1.n)
    (hG4 : HasLangSheafGenus4Bound E) (hE1 : HasLangSheafEllipticBound E) :
    (∀ F : Fin (2 ^ 197) → Fin (2 ^ 58) → Bool,
      (∀ u v, E.isValidX (boxX Secp256k1.p 197 58 u v) → F u v = E.xOnlyLsb (boxX Secp256k1.p 197 58 u v)) →
      132300000 ≤ signRank (boolSignMatrix F)) ∧
    (∀ {s : ℕ} (C : ThrOfLTF s (Fin (2 ^ 197)) (Fin (2 ^ 58))),
      (∀ u v, E.isValidX (boxX Secp256k1.p 197 58 u v) → C.eval u v = E.xOnlyLsb (boxX Secp256k1.p 197 58 u v)) →
      10390000 ≤ C.weightSum) ∧
    (∀ {s : ℕ} (C : RealThrOfLTF s (Fin (2 ^ 197)) (Fin (2 ^ 58))),
      (∀ u v, E.isValidX (boxX Secp256k1.p 197 58 u v) → C.eval u v = E.xOnlyLsb (boxX Secp256k1.p 197 58 u v)) →
      17 ≤ s) := by
  obtain ⟨hp_lo, _, hn_M, _, hsqP, hc_lo, hc_hi, hPoff58, hPstar58, _, _, _, hPfull, hsc58, _⟩ :=
    secp256k1_common_enclosures
  obtain ⟨hC_pairT, hC_pairD, hC_sinT, hC_sinSq, hC_sinD⟩ := complete_singleCosine_bounds E hG4 hE1 hn_M
  have hbd : 2 ^ (197 + 58) < Secp256k1.p := hp_lo
  have h2Yp : 2 * 2 ^ 58 < Secp256k1.p := by omega
  have hdivP : (2 ^ 197 : ℝ) / (Secp256k1.p : ℝ) ≤ 1 / (2 ^ 58 : ℝ) := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (by positivity)]
    have : 2 ^ 197 * 2 ^ 58 ≤ Secp256k1.p := by rw [← pow_add]; omega
    exact_mod_cast this
  have hPfull58 : PoffStar Secp256k1.p (2 ^ 58) + (2 ^ 197 : ℝ) / (Secp256k1.p : ℝ) ≤ 889 / 10 + 1 / (2 ^ 58 : ℝ) := by linarith
  have hPnn58 : 0 ≤ PStar Secp256k1.p (2 ^ 58) := by
    unfold PStar PoffStar
    have hgt : 1 ≤ 2 * (Secp256k1.p : ℝ) / ((2 ^ 58 : ℕ) : ℝ) := by
      rw [one_le_div (by positivity)]; exact_mod_cast (by omega : 2 ^ 58 ≤ 2 * Secp256k1.p)
    have := Real.log_nonneg hgt; positivity
  have hsqP_Pstar : Real.sqrt (Secp256k1.p : ℝ) * PStar Secp256k1.p (2 ^ 58) ≤ (2 ^ 128 : ℝ) * (894 / 10 : ℝ) :=
    mul_le_mul hsqP hPstar58 hPnn58 (by positivity)
  have hc_nn : 0 ≤ absSinMean 10000 := absSinMean_nonneg 10000
  have hmu_pos : 0 < absSinMean 10000 / 2 := by linarith
  have hc2_lo : (63658 / 100000 : ℝ) ^ 2 ≤ absSinMean 10000 ^ 2 := by nlinarith
  have hc2_hi : absSinMean 10000 ^ 2 ≤ (63659 / 100000 : ℝ) ^ 2 := by nlinarith
  have hdiagV : ∀ I : Finset (ZMod Secp256k1.p), IsArithProgression I → I.card = 2 ^ 197 →
      ∑ x ∈ I, (if E.isValidX x then (1 : ℝ) else 0) ≤
        (2 ^ 197 : ℝ) / 2 + (3 / 2 : ℝ) * (2 ^ 128 : ℝ) * (894 / 10 : ℝ) := fun I hI hcard => by
    have h1 := col_valid_sum_le E (by decide : 2 ≤ 58) hbd h2Yp hI hcard; linarith
  let M : Matrix (Fin (2 ^ 197)) (Fin (2 ^ 58)) ℝ :=
    Matrix.of fun u v => singleCosineVal E (boxX Secp256k1.p 197 58 u v)
  let Dmat : Matrix (Fin (2 ^ 197)) (Fin (2 ^ 58)) ℝ :=
    Matrix.of fun u v => singleCosineAbsDev E 10000 (boxX Secp256k1.p 197 58 u v)
  have hOpT : HasOpNormLe M ((11486 / 10 ^ 13 : ℝ) * Real.sqrt ((2 ^ 197 : ℝ) * (2 ^ 58 : ℝ))) := by
    have hOp := boxX_mat_hasOpNormLe_of_complete_corr (p := Secp256k1.p) (a := 197) (b := 58)
      E.hp5 (by decide) hbd h2Yp (singleCosineVal E)
      (D_col := (1 / 4 : ℝ) * (2 ^ 197 : ℝ) + (3 / 2 : ℝ) * (2 ^ 128 : ℝ) * (894 / 10 : ℝ))
      (C_off := 3 * (2 ^ 128 : ℝ)) (by positivity) (by positivity)
      (fun I hI hcard => by
        have hT2 : ∑ x ∈ I, singleCosineVal E x ^ 2 =
            (1 / 2 : ℝ) * (∑ x ∈ I, (if E.isValidX x then (1 : ℝ) else 0)) + ∑ x ∈ I, singleCosineSqDev E x := by
          simp_rw [(singleCosine_pointwise_identities E 10000 _).2.2.1, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
        have hDsq := (abs_le.mp (col_single_sum_le E.hp5 (by decide : 2 ≤ 58) hbd h2Yp (singleCosineSqDev E)
          (by positivity) hC_sinSq hI hcard)).2
        have hV := hdiagV I hI hcard
        rw [hT2]; nlinarith)
      (fun c hc ξ => (hC_pairT hc ξ).trans (mul_le_mul_of_nonneg_left hsqP (by positivity)))
    refine hasOpNormLe_of_sq_norm_bound (by norm_num) hOp ?_
    have hstep := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPfull58 (by positivity : (0 : ℝ) ≤ 3 * (2 ^ 128 : ℝ)))
      (by positivity : (0 : ℝ) ≤ (2 ^ 58 : ℝ))
    linarith [show ((1 / 4 : ℝ) * (2 ^ 197 : ℝ) + (3 / 2 : ℝ) * (2 ^ 128 : ℝ) * (894 / 10 : ℝ)) +
        (2 ^ 58 : ℝ) * ((3 * (2 ^ 128 : ℝ)) * (889 / 10 + 1 / (2 ^ 58 : ℝ))) ≤
        (11486 / 10 ^ 13 : ℝ) ^ 2 * ((2 ^ 197 : ℝ) * (2 ^ 58 : ℝ)) by norm_num]
  have hOpD : HasOpNormLe Dmat ((5895 / 10 ^ 13 : ℝ) * Real.sqrt ((2 ^ 197 : ℝ) * (2 ^ 58 : ℝ))) := by
    have hOp := boxX_mat_hasOpNormLe_of_complete_corr (p := Secp256k1.p) (a := 197) (b := 58)
      E.hp5 (by decide) hbd h2Yp (singleCosineAbsDev E 10000)
      (D_col := (1 / 2 : ℝ) * (1 / 2 - (63658 / 100000 : ℝ) ^ 2) * (2 ^ 197 : ℝ) +
        (3 / 2 + 3 * (63659 / 100000 : ℝ) ^ 2) * (2 ^ 128 : ℝ) * (894 / 10 : ℝ))
      (C_off := 3 * (63659 / 100000 : ℝ) ^ 2 * (2 ^ 128 : ℝ)) (by positivity) (by positivity)
      (fun I hI hcard => by
        have hpt := Finset.sum_le_sum fun x (_ : x ∈ I) =>
          (singleCosine_pointwise_identities E 10000 x).2.2.2.2
        have hsplit : ∑ x ∈ I, ((1 / 2 - absSinMean 10000 ^ 2) * (if E.isValidX x then (1 : ℝ) else 0) +
              singleCosineSqDev E x - 2 * absSinMean 10000 * singleCosineAbsDev E 10000 x) =
            (1 / 2 - absSinMean 10000 ^ 2) * (∑ x ∈ I, if E.isValidX x then (1 : ℝ) else 0) +
            (∑ x ∈ I, singleCosineSqDev E x) -
            2 * absSinMean 10000 * (∑ x ∈ I, singleCosineAbsDev E 10000 x) := by
          simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
        rw [hsplit] at hpt
        have hDsq := (abs_le.mp (col_single_sum_le E.hp5 (by decide : 2 ≤ 58) hbd h2Yp (singleCosineSqDev E)
          (by positivity) hC_sinSq hI hcard)).2
        have hDabs := (abs_le.mp (col_single_sum_le E.hp5 (by decide : 2 ≤ 58) hbd h2Yp (singleCosineAbsDev E 10000)
          (by positivity) hC_sinD hI hcard)).1
        have hV := hdiagV I hI hcard
        have hV_nn : 0 ≤ ∑ x ∈ I, (if E.isValidX x then (1 : ℝ) else 0) :=
          Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
        have hterm1 : (1 / 2 - absSinMean 10000 ^ 2) * (∑ x ∈ I, if E.isValidX x then (1 : ℝ) else 0) ≤
            (1 / 2 - (63658 / 100000 : ℝ) ^ 2) * ((2 ^ 197 : ℝ) / 2 + (3 / 2 : ℝ) * (2 ^ 128 : ℝ) * (894 / 10 : ℝ)) :=
          mul_le_mul (by linarith) hV hV_nn (by norm_num)
        have hterm1' : (1 / 2 - (63658 / 100000 : ℝ) ^ 2) * ((2 ^ 197 : ℝ) / 2 + (3 / 2 : ℝ) * (2 ^ 128 : ℝ) * (894 / 10 : ℝ)) ≤
            (1 / 2 : ℝ) * (1 / 2 - (63658 / 100000 : ℝ) ^ 2) * (2 ^ 197 : ℝ) +
              (3 / 4 : ℝ) * (2 ^ 128 : ℝ) * (894 / 10 : ℝ) := by
          have : (0 : ℝ) ≤ (63658 / 100000 : ℝ) ^ 2 * ((3 / 2 : ℝ) * (2 ^ 128 : ℝ) * (894 / 10 : ℝ)) := by positivity
          linarith
        have hterm3 : -(2 * absSinMean 10000 * (∑ x ∈ I, singleCosineAbsDev E 10000 x)) ≤
            3 * (63659 / 100000 : ℝ) ^ 2 * (2 ^ 128 : ℝ) * (894 / 10 : ℝ) := by
          have h1 : -(∑ x ∈ I, singleCosineAbsDev E 10000 x) ≤ (3 / 2 : ℝ) * absSinMean 10000 * ((2 ^ 128 : ℝ) * (894 / 10 : ℝ)) := by
            have : (3 / 2 : ℝ) * absSinMean 10000 * Real.sqrt (Secp256k1.p : ℝ) * PStar Secp256k1.p (2 ^ 58) ≤
                (3 / 2 : ℝ) * absSinMean 10000 * ((2 ^ 128 : ℝ) * (894 / 10 : ℝ)) := by
              rw [mul_assoc ((3 / 2 : ℝ) * absSinMean 10000)]
              exact mul_le_mul_of_nonneg_left hsqP_Pstar (by positivity)
            linarith
          have h2 : -(2 * absSinMean 10000 * (∑ x ∈ I, singleCosineAbsDev E 10000 x)) =
              (2 * absSinMean 10000) * (-(∑ x ∈ I, singleCosineAbsDev E 10000 x)) := by ring
          rw [h2]
          calc (2 * absSinMean 10000) * (-(∑ x ∈ I, singleCosineAbsDev E 10000 x))
              ≤ (2 * absSinMean 10000) * ((3 / 2 : ℝ) * absSinMean 10000 * ((2 ^ 128 : ℝ) * (894 / 10 : ℝ))) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = 3 * absSinMean 10000 ^ 2 * ((2 ^ 128 : ℝ) * (894 / 10 : ℝ)) := by ring
            _ ≤ 3 * (63659 / 100000 : ℝ) ^ 2 * (2 ^ 128 : ℝ) * (894 / 10 : ℝ) := by
                have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc2_hi (by norm_num : (0 : ℝ) ≤ 3))
                  (by positivity : (0 : ℝ) ≤ (2 ^ 128 : ℝ) * (894 / 10 : ℝ))
                linarith
        have hDsq' : ∑ x ∈ I, singleCosineSqDev E x ≤ (3 / 4 : ℝ) * (2 ^ 128 : ℝ) * (894 / 10 : ℝ) := by
          have : (3 / 4 : ℝ) * Real.sqrt (Secp256k1.p : ℝ) * PStar Secp256k1.p (2 ^ 58) ≤
              (3 / 4 : ℝ) * (2 ^ 128 : ℝ) * (894 / 10 : ℝ) := by
            rw [mul_assoc (3 / 4 : ℝ), mul_assoc (3 / 4 : ℝ)]
            exact mul_le_mul_of_nonneg_left hsqP_Pstar (by norm_num)
          linarith
        linarith)
      (fun c hc ξ => (hC_pairD hc ξ).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hc2_hi (by norm_num)) hsqP (Real.sqrt_nonneg _) (by positivity)))
    refine hasOpNormLe_of_sq_norm_bound (by norm_num) hOp ?_
    have hstep := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPfull58 (by positivity : (0 : ℝ) ≤ 3 * (63659 / 100000 : ℝ) ^ 2 * (2 ^ 128 : ℝ)))
      (by positivity : (0 : ℝ) ≤ (2 ^ 58 : ℝ))
    linarith [show ((1 / 2 : ℝ) * (1 / 2 - (63658 / 100000 : ℝ) ^ 2) * (2 ^ 197 : ℝ) +
          (3 / 2 + 3 * (63659 / 100000 : ℝ) ^ 2) * (2 ^ 128 : ℝ) * (894 / 10 : ℝ)) +
        (2 ^ 58 : ℝ) * ((3 * (63659 / 100000 : ℝ) ^ 2 * (2 ^ 128 : ℝ)) * (889 / 10 + 1 / (2 ^ 58 : ℝ))) ≤
        (5895 / 10 ^ 13 : ℝ) ^ 2 * ((2 ^ 197 : ℝ) * (2 ^ 58 : ℝ)) by norm_num]
  have hOpChi := (secp256k1_pairedSine_ops_G4_only_197_58 E hG4).2.2
  have hPart1 : ∀ F : Fin (2 ^ 197) → Fin (2 ^ 58) → Bool,
      (∀ u v, E.isValidX (boxX Secp256k1.p 197 58 u v) → F u v = E.xOnlyLsb (boxX Secp256k1.p 197 58 u v)) →
      132300000 ≤ signRank (boolSignMatrix F) := by
    intro F hF
    let Emat : Matrix (Fin (2 ^ 197)) (Fin (2 ^ 58)) ℝ :=
      (absSinMean 10000 / 2) • chiMat Secp256k1.p E.a_c E.b_c 197 58 + Dmat
    have hOpE : HasOpNormLe Emat
        (((absSinMean 10000 / 2) * (2093 / 10 ^ 12 : ℝ) + (5895 / 10 ^ 13 : ℝ)) *
          Real.sqrt ((2 ^ 197 : ℝ) * (2 ^ 58 : ℝ))) := by
      have h1 := hasOpNormLe_add (hasOpNormLe_smul hmu_pos.le hOpChi) hOpD
      have heq : (absSinMean 10000 / 2) * ((2093 / 10 ^ 12 : ℝ) * Real.sqrt ((2 ^ 197 : ℝ) * (2 ^ 58 : ℝ))) +
          (5895 / 10 ^ 13 : ℝ) * Real.sqrt ((2 ^ 197 : ℝ) * (2 ^ 58 : ℝ)) =
          ((absSinMean 10000 / 2) * (2093 / 10 ^ 12 : ℝ) + (5895 / 10 ^ 13 : ℝ)) *
            Real.sqrt ((2 ^ 197 : ℝ) * (2 ^ 58 : ℝ)) := by ring
      rwa [heq] at h1
    have hnn : ∀ u v, 0 ≤ M u v * boolSignMatrix F u v := fun u v => by
      simp only [M, Matrix.of_apply, boolSignMatrix]
      by_cases hv : E.isValidX (boxX Secp256k1.p 197 58 u v)
      · rw [hF u v hv]; exact (singleCosine_pointwise_identities E 10000 _).1
      · simp [singleCosineVal, hv]
    have hdec : ∀ u v, (absSinMean 10000 / 2) + Emat u v ≤ M u v * boolSignMatrix F u v := fun u v => by
      have hMS : M u v * boolSignMatrix F u v = |M u v| := by
        have h1 := abs_of_nonneg (hnn u v)
        have hsb : |boolSignMatrix F u v| = 1 := by simp only [boolSignMatrix, Matrix.of_apply]; cases F u v <;> simp [boolSign]
        rw [abs_mul, hsb, mul_one] at h1; exact h1.symm
      rw [hMS]
      have h := (singleCosine_pointwise_identities E 10000 (boxX Secp256k1.p 197 58 u v)).2.2.2.1
      simp only [M, Emat, Dmat, chiMat, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      linarith only [h]
    have hSR := weighted_partial_to_total_signRank_lower (isSignMatrix_boolSignMatrix F) hmu_pos hOpT hOpE hnn hdec
    simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at hSR
    have hsq_pos : 0 < Real.sqrt ((2 ^ 197 : ℝ) * (2 ^ 58 : ℝ)) := by positivity
    have hsum_le : (11486 / 10 ^ 13 : ℝ) + ((absSinMean 10000 / 2) * (2093 / 10 ^ 12 : ℝ) + (5895 / 10 ^ 13 : ℝ)) ≤
        (11486 / 10 ^ 13 : ℝ) + (((63659 / 100000 : ℝ) / 2) * (2093 / 10 ^ 12 : ℝ) + (5895 / 10 ^ 13 : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_right (show absSinMean 10000 / 2 ≤ (63659 / 100000 : ℝ) / 2 by linarith only [hc_hi])
        (by norm_num : (0 : ℝ) ≤ 2093 / 10 ^ 12)
      linarith only [hm]
    have hfactor : (absSinMean 10000 / 2) ≤ (signRank (boolSignMatrix F) : ℝ) *
        ((11486 / 10 ^ 13 : ℝ) + (((63659 / 100000 : ℝ) / 2) * (2093 / 10 ^ 12 : ℝ) + (5895 / 10 ^ 13 : ℝ))) := by
      have h1 : (absSinMean 10000 / 2) * Real.sqrt ((2 ^ 197 : ℝ) * (2 ^ 58 : ℝ)) ≤
          ((signRank (boolSignMatrix F) : ℝ) *
            ((11486 / 10 ^ 13 : ℝ) + ((absSinMean 10000 / 2) * (2093 / 10 ^ 12 : ℝ) + (5895 / 10 ^ 13 : ℝ)))) *
            Real.sqrt ((2 ^ 197 : ℝ) * (2 ^ 58 : ℝ)) := by linarith
      exact (le_of_mul_le_mul_right h1 hsq_pos).trans (mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _))
    have hnum : (132300000 : ℝ) *
        ((11486 / 10 ^ 13 : ℝ) + (((63659 / 100000 : ℝ) / 2) * (2093 / 10 ^ 12 : ℝ) + (5895 / 10 ^ 13 : ℝ))) ≤
        (63658 / 100000 : ℝ) / 2 := by norm_num
    have hden_pos : (0 : ℝ) < (11486 / 10 ^ 13 : ℝ) + (((63659 / 100000 : ℝ) / 2) * (2093 / 10 ^ 12 : ℝ) + (5895 / 10 ^ 13 : ℝ)) := by
      norm_num
    exact_mod_cast le_of_mul_le_mul_right (hnum.trans ((by linarith : (63658 / 100000 : ℝ) / 2 ≤ absSinMean 10000 / 2).trans hfactor)) hden_pos
  have hPart2 : ∀ {s : ℕ} (C : ThrOfLTF s (Fin (2 ^ 197)) (Fin (2 ^ 58))),
      (∀ u v, E.isValidX (boxX Secp256k1.p 197 58 u v) → C.eval u v = E.xOnlyLsb (boxX Secp256k1.p 197 58 u v)) →
      10390000 ≤ C.weightSum := by
    intro s C hC
    have hlog_nn : 0 ≤ (2 / Real.pi) * Real.log (Secp256k1.p : ℝ) + 17 / 10 := by
      have : 0 ≤ Real.log (Secp256k1.p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Secp256k1.p))
      positivity
    have hbias : |∑ u : Fin (2 ^ 197), ∑ v : Fin (2 ^ 58), M u v| ≤ (3 / 2 : ℝ) * (2 ^ 128 : ℝ) * 115 := by
      have hcomp := sum_boxX_abs_le_of_complete (p := Secp256k1.p) (a := 197) (b := 58) E.hp5 hbd
        (singleCosineVal E) (by positivity) hC_sinT
      exact hcomp.trans (mul_le_mul (mul_le_mul_of_nonneg_left hsqP (by norm_num)) hPfull hlog_nn (by positivity))
    have hsumD_abs : |∑ u : Fin (2 ^ 197), ∑ v : Fin (2 ^ 58), Dmat u v| ≤
        (3 / 2 : ℝ) * (63659 / 100000 : ℝ) * (2 ^ 128 : ℝ) * 115 := by
      have hcomp := sum_boxX_abs_le_of_complete (p := Secp256k1.p) (a := 197) (b := 58) E.hp5 hbd
        (singleCosineAbsDev E 10000) (by positivity) hC_sinD
      have hM_le : (3 / 2 : ℝ) * absSinMean 10000 * Real.sqrt (Secp256k1.p : ℝ) ≤
          (3 / 2 : ℝ) * (63659 / 100000 : ℝ) * (2 ^ 128 : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hc_hi (by norm_num)) hsqP (Real.sqrt_nonneg _) (by positivity)
      exact hcomp.trans (mul_le_mul hM_le hPfull hlog_nn (by positivity))
    have hsumChi_abs : |∑ u : Fin (2 ^ 197), ∑ v : Fin (2 ^ 58), chiMat Secp256k1.p E.a_c E.b_c 197 58 u v| ≤
        3 * (2 ^ 128 : ℝ) * 115 := by
      obtain ⟨hf_mon, hf_deg, hf_nsq⟩ := weierstrass_cubic_not_isSquare E.a_c E.b_c
      have hFour : ∀ ξ : ZMod Secp256k1.p,
          ‖∑ x : ZMod Secp256k1.p, (ZMod.stdAddChar (ξ * x) : ℂ) *
            ((quadraticChar (ZMod Secp256k1.p) (x ^ 3 + E.a_c * x + E.b_c) : ℝ) : ℂ)‖ ≤
          3 * Real.sqrt (Secp256k1.p : ℝ) := fun ξ => by
        have hw := norm_sum_quadraticChar_eval_mul_stdAddChar_le (by have := E.hp5; omega : 3 ≤ Secp256k1.p) hf_mon hf_nsq ξ
        have hev : ∀ x : ZMod Secp256k1.p,
            (Polynomial.X ^ 3 + Polynomial.C E.a_c * Polynomial.X + Polynomial.C E.b_c : (ZMod Secp256k1.p)[X]).eval x =
            x ^ 3 + E.a_c * x + E.b_c := fun x => by simp
        simp_rw [hev] at hw
        have hcoeff : ((if ξ = 0 then (Polynomial.X ^ 3 + Polynomial.C E.a_c * Polynomial.X + Polynomial.C E.b_c : (ZMod Secp256k1.p)[X]).natDegree - 1
            else (Polynomial.X ^ 3 + Polynomial.C E.a_c * Polynomial.X + Polynomial.C E.b_c : (ZMod Secp256k1.p)[X]).natDegree : ℕ) : ℝ) ≤ 3 := by
          rw [hf_deg]; split_ifs <;> norm_num
        have hcomm : ∑ x : ZMod Secp256k1.p, (ZMod.stdAddChar (ξ * x) : ℂ) * ((quadraticChar (ZMod Secp256k1.p) (x ^ 3 + E.a_c * x + E.b_c) : ℝ) : ℂ) =
            ∑ x : ZMod Secp256k1.p, (quadraticChar (ZMod Secp256k1.p) (x ^ 3 + E.a_c * x + E.b_c) : ℂ) * (ZMod.stdAddChar (ξ * x) : ℂ) :=
          Finset.sum_congr rfl fun x _ => by push_cast; ring
        rw [hcomm]; exact hw.trans (mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg _))
      have hcomp := sum_boxX_abs_le_of_complete (p := Secp256k1.p) (a := 197) (b := 58) E.hp5 hbd
        (fun x => (quadraticChar (ZMod Secp256k1.p) (x ^ 3 + E.a_c * x + E.b_c) : ℝ)) (by positivity) hFour
      exact hcomp.trans (mul_le_mul (mul_le_mul_of_nonneg_left hsqP (by norm_num)) hPfull hlog_nn (by positivity))
    set L : ℝ := (2 ^ 197 : ℝ) * (2 ^ 58 : ℝ)
    have hL_pos : 0 < L := by dsimp only [L]; positivity
    have hsqL : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
    have hmass_ge : ((63658 / 100000 : ℝ) / 2) * L - 3 * (63659 / 100000 : ℝ) * (2 ^ 128 : ℝ) * 115 ≤
        ∑ u : Fin (2 ^ 197), ∑ v : Fin (2 ^ 58), |M u v| := by
      have hpt : ∑ u : Fin (2 ^ 197), ∑ v : Fin (2 ^ 58),
            ((absSinMean 10000 / 2) +
              (absSinMean 10000 / 2) * chiMat Secp256k1.p E.a_c E.b_c 197 58 u v + Dmat u v) ≤
          ∑ u : Fin (2 ^ 197), ∑ v : Fin (2 ^ 58), |M u v| :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
          (singleCosine_pointwise_identities E 10000 (boxX Secp256k1.p 197 58 u v)).2.2.2.1
      have hsplit : ∑ u : Fin (2 ^ 197), ∑ v : Fin (2 ^ 58),
            ((absSinMean 10000 / 2) +
              (absSinMean 10000 / 2) * chiMat Secp256k1.p E.a_c E.b_c 197 58 u v + Dmat u v) =
          (absSinMean 10000 / 2) * L +
          (absSinMean 10000 / 2) * (∑ u, ∑ v, chiMat Secp256k1.p E.a_c E.b_c 197 58 u v) +
          (∑ u, ∑ v, Dmat u v) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        dsimp only [L]; push_cast; ring
      rw [hsplit] at hpt
      have hchi_lo := (abs_le.mp hsumChi_abs).1
      have hD_lo := (abs_le.mp hsumD_abs).1
      have h1 : -(((63659 / 100000 : ℝ) / 2) * (3 * (2 ^ 128 : ℝ) * 115)) ≤
          (absSinMean 10000 / 2) * (∑ u, ∑ v, chiMat Secp256k1.p E.a_c E.b_c 197 58 u v) := by
        have hs1 := mul_le_mul_of_nonneg_left hchi_lo hmu_pos.le
        have hs2 := mul_le_mul_of_nonneg_right (show absSinMean 10000 / 2 ≤ (63659 / 100000 : ℝ) / 2 by linarith only [hc_hi])
          (show 0 ≤ 3 * (2 ^ 128 : ℝ) * 115 by positivity)
        linarith only [hs1, hs2]
      have h2 : ((63658 / 100000 : ℝ) / 2) * L ≤ (absSinMean 10000 / 2) * L :=
        mul_le_mul_of_nonneg_right (show (63658 / 100000 : ℝ) / 2 ≤ absSinMean 10000 / 2 by linarith only [hc_lo]) hL_pos.le
      linarith only [hpt, h1, h2, hD_lo]
    have hbias_lt : |∑ u : Fin (2 ^ 197), ∑ v : Fin (2 ^ 58), M u v| <
        ∑ u : Fin (2 ^ 197), ∑ v : Fin (2 ^ 58), |M u v| := by
      have hgap : (3 / 2 : ℝ) * (2 ^ 128 : ℝ) * 115 <
          ((63658 / 100000 : ℝ) / 2) * L - 3 * (63659 / 100000 : ℝ) * (2 ^ 128 : ℝ) * 115 := by
        dsimp only [L]; norm_num
      linarith
    have hagree : ∀ u v, 0 ≤ M u v * (boolSign (C.eval u v) : ℝ) := fun u v => by
      simp only [M, Matrix.of_apply]
      by_cases hv : E.isValidX (boxX Secp256k1.p 197 58 u v)
      · rw [hC u v hv]; exact (singleCosine_pointwise_identities E 10000 _).1
      · simp [singleCosineVal, hv]
    have : Nonempty (Fin (2 ^ 58)) := ⟨⟨0, Nat.two_pow_pos 58⟩⟩
    have hfl := partial_thrOfLTF_weightSum_biasAware C hOpT hagree hbias_lt
    simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at hfl
    have hden_le : |∑ u : Fin (2 ^ 197), ∑ v : Fin (2 ^ 58), M u v| +
        stairConst (2 ^ 58) * ((11486 / 10 ^ 13 : ℝ) * Real.sqrt L) * Real.sqrt L ≤
        (3 / 2 : ℝ) * (2 ^ 128 : ℝ) * 115 + (2666 / 100 : ℝ) * (11486 / 10 ^ 13 : ℝ) * L := by
      have hrew : stairConst (2 ^ 58) * ((11486 / 10 ^ 13 : ℝ) * Real.sqrt L) * Real.sqrt L =
          stairConst (2 ^ 58) * ((11486 / 10 ^ 13 : ℝ) * L) := by
        rw [mul_assoc, mul_assoc, hsqL]
      rw [hrew]
      have hst_mul := mul_le_mul_of_nonneg_right hsc58 (show 0 ≤ (11486 / 10 ^ 13 : ℝ) * L by positivity)
      linarith only [hbias, hst_mul]
    have hchain := hmass_ge.trans (hfl.trans (mul_le_mul_of_nonneg_left hden_le (Nat.cast_nonneg _)))
    have hnum : (10390000 : ℝ) * ((3 / 2 : ℝ) * (2 ^ 128 : ℝ) * 115 + (2666 / 100 : ℝ) * (11486 / 10 ^ 13 : ℝ) * L) ≤
        ((63658 / 100000 : ℝ) / 2) * L - 3 * (63659 / 100000 : ℝ) * (2 ^ 128 : ℝ) * 115 := by
      dsimp only [L]; norm_num
    have hden_pos : 0 < (3 / 2 : ℝ) * (2 ^ 128 : ℝ) * 115 + (2666 / 100 : ℝ) * (11486 / 10 ^ 13 : ℝ) * L := by positivity
    exact_mod_cast le_of_mul_le_mul_right (hnum.trans hchain) hden_pos
  have hPart3 : ∀ {s : ℕ} (C : RealThrOfLTF s (Fin (2 ^ 197)) (Fin (2 ^ 58))),
      (∀ u v, E.isValidX (boxX Secp256k1.p 197 58 u v) → C.eval u v = E.xOnlyLsb (boxX Secp256k1.p 197 58 u v)) →
      17 ≤ s := by
    intro s C hC
    have hlt := realThrOfLTF_gates_lower_of_weightSum_lower (W_min := 10389999)
      (P := fun u v => E.isValidX (boxX Secp256k1.p 197 58 u v))
      (f := fun u v => E.xOnlyLsb (boxX Secp256k1.p 197 58 u v))
      (fun T hT => by have := hPart2 T hT; omega) C hC
    exact succ_le_of_murogaWeightBound_gt (s₀ := 16) (B := 10389999) hlt (by have := murogaWeightBound_track6_certs.2; omega)
  exact ⟨hPart1, hPart2, hPart3⟩

/-! ### 3E. Flagship 4: 4-Shift Multi-Party Box-Norm & `MAJ ∘ Poly₂ ≥ 11`, `SYM ∘ AND₂ ≥ 113`, `3-NOF ≥ 4` (ZERO `E1`!) -/

private lemma avg_sq_le_avg_sq {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, f i) ^ 2 ≤
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (f i) ^ 2 := by
  have hc_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcs : (∑ i : ι, (1 : ℝ) * f i) ^ 2 ≤ (∑ _i : ι, (1 : ℝ) ^ 2) * ∑ i : ι, (f i) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) f
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
  rw [mul_pow, inv_pow, sq, mul_inv]
  calc ((Fintype.card ι : ℝ)⁻¹ * (Fintype.card ι : ℝ)⁻¹) * (∑ i : ι, f i) ^ 2
      ≤ ((Fintype.card ι : ℝ)⁻¹ * (Fintype.card ι : ℝ)⁻¹) * ((Fintype.card ι : ℝ) * ∑ i : ι, (f i) ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (f i) ^ 2 := by field_simp [hc_pos.ne']

private lemma avg_pow_two_pow_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (k : ℕ) :
    ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, f i) ^ (2 ^ k) ≤
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (f i) ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hnn : 0 ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, f i :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hf i)
    rw [pow_succ, pow_mul]
    calc (((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, f i) ^ (2 ^ m)) ^ 2
        ≤ ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (f i) ^ (2 ^ m)) ^ 2 :=
          pow_le_pow_left₀ (pow_nonneg hnn _) ih 2
      _ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ((f i) ^ (2 ^ m)) ^ 2 := avg_sq_le_avg_sq _
      _ = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (f i) ^ (2 ^ m * 2) := by simp_rw [← pow_mul]

private lemma local_boolSign_decide_mod2_eq_neg_one_pow (m : ℕ) :
    (boolSign (decide (m % 2 = 1)) : ℂ) = (-1 : ℂ) ^ m := by
  rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
  · simp only [h0, Nat.zero_ne_one, decide_false, boolSign, Bool.false_eq_true, ↓reduceIte, Int.cast_one]
    exact (Even.neg_one_pow (Nat.even_iff.mpr h0)).symm
  · simp only [h1, decide_true, boolSign, ↓reduceIte, Int.cast_neg, Int.cast_one]
    exact (Odd.neg_one_pow (Nat.odd_iff.mpr h1)).symm

private lemma local_prod_le_one_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a t)
    have ha1 := h1 a (Finset.mem_insert_self a t)
    have ht0 : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have ht1 : ∏ i ∈ t, f i ≤ 1 := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    calc f a * ∏ i ∈ t, f i ≤ 1 * 1 := mul_le_mul ha1 ht1 ht0 zero_le_one
      _ = 1 := one_mul 1

private lemma local_norm_stdAddChar_eq_one {m : ℕ} [NeZero m] (a : ZMod m) :
    ‖(ZMod.stdAddChar a : ℂ)‖ = 1 := by
  simp only [ZMod.stdAddChar_apply, Circle.norm_coe]

/-- The `2^(d + 1)`-th power of the `(d + 1)`-party box norm `‖T‖_{□^{d+1}}^{2^{d+1}}`. -/
noncomputable def boxDNormPow : ∀ {d : ℕ} {X : Fin (d + 1) → Type*} [∀ j, Fintype (X j)],
    ((∀ j : Fin (d + 1), X j) → ℂ) → ℝ
  | 0, X, _, T =>
      ‖((Fintype.card (X 0) : ℝ)⁻¹ : ℂ) * ∑ x₀ : X 0, T (fun j => Fin.cases x₀ (fun k => k.elim0) j)‖ ^ 2
  | d + 1, X, _, T =>
      ((Fintype.card (X 0) : ℝ) ^ 2)⁻¹ *
        ∑ x₀ : X 0, ∑ y₀ : X 0,
          boxDNormPow (d := d) (X := fun j => X j.succ)
            (fun x' => T (Fin.cons x₀ x') * star (T (Fin.cons y₀ x')))

/-- The `(d + 1)`-party box norm `‖T‖_{□^{d+1}} = (boxDNormPow T)^{1 / 2^{d+1}}`. -/
noncomputable def boxDNorm {d : ℕ} {X : Fin (d + 1) → Type*} [∀ j, Fintype (X j)]
    (T : (∀ j : Fin (d + 1), X j) → ℂ) : ℝ :=
  (boxDNormPow T) ^ ((2 ^ (d + 1) : ℝ)⁻¹)

theorem boxDNormPow_nonneg : ∀ {d : ℕ} {X : Fin (d + 1) → Type*} [∀ j, Fintype (X j)]
    (T : (∀ j : Fin (d + 1), X j) → ℂ), 0 ≤ boxDNormPow T
  | 0, _, _, _ => sq_nonneg _
  | _ + 1, _, _, _ =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => boxDNormPow_nonneg _)

theorem boxDNorm_nonneg {d : ℕ} {X : Fin (d + 1) → Type*} [∀ j, Fintype (X j)]
    (T : (∀ j : Fin (d + 1), X j) → ℂ) : 0 ≤ boxDNorm T :=
  Real.rpow_nonneg (boxDNormPow_nonneg T) _

/-- A function `u : (∀ i : Fin d, X i) → α` is a cylinder missing coordinate `j`. -/
def IsCylinder {d : ℕ} {X : Fin d → Type*} {α : Type*} (j : Fin d)
    (u : (∀ i : Fin d, X i) → α) : Prop :=
  ∀ x y : ∀ i : Fin d, X i, (∀ i, i ≠ j → x i = y i) → u x = u y

theorem boxD_cylinder_corr_pow_le : ∀ {d : ℕ} {X : Fin (d + 1) → Type*}
    [∀ j, Fintype (X j)] [∀ j, Nonempty (X j)]
    (T : (∀ j : Fin (d + 1), X j) → ℂ)
    (u : Fin (d + 1) → (∀ i : Fin (d + 1), X i) → ℂ)
    (_hcyl : ∀ j, IsCylinder j (u j))
    (_hbdd : ∀ j x, ‖u j x‖ ≤ 1),
    ‖((Fintype.card (∀ j : Fin (d + 1), X j) : ℝ)⁻¹ : ℂ) *
      ∑ x : ∀ j : Fin (d + 1), X j, T x * ∏ j : Fin (d + 1), u j x‖ ^ (2 ^ (d + 1)) ≤
      boxDNormPow T
  | 0, X, _, _, T, u, hcyl, hbdd => by
      let e0 : X 0 ≃ (∀ j : Fin 1, X j) :=
        { toFun := fun x₀ j => Fin.cases x₀ (fun k => k.elim0) j
          invFun := fun x => x 0
          left_inv := fun _ => rfl
          right_inv := fun x => by ext j; refine Fin.cases rfl (fun k => k.elim0) j }
      obtain ⟨x_ref⟩ := ‹∀ j, Nonempty (X j)› 0
      let c : ℂ := u 0 (e0 x_ref)
      have hc_eq : ∀ x : ∀ j : Fin 1, X j, u 0 x = c := fun x =>
        hcyl 0 x (e0 x_ref) (fun i hi => absurd (Fin.eq_zero i) hi)
      have hcard : Fintype.card (∀ j : Fin 1, X j) = Fintype.card (X 0) :=
        (Fintype.card_congr e0).symm
      rw [hcard, ← Equiv.sum_comp e0]
      have hsum : (∑ x₀ : X 0, T (e0 x₀) * ∏ j : Fin 1, u j (e0 x₀)) =
          c * ∑ x₀ : X 0, T (e0 x₀) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x₀ _ => ?_
        rw [Fin.prod_univ_one, hc_eq (e0 x₀)]; ring
      rw [hsum, show ((Fintype.card (X 0) : ℝ)⁻¹ : ℂ) * (c * ∑ x₀ : X 0, T (e0 x₀)) =
          c * (((Fintype.card (X 0) : ℝ)⁻¹ : ℂ) * ∑ x₀ : X 0, T (e0 x₀)) by ring,
        norm_mul, pow_one, mul_pow]
      have hcn : ‖c‖ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg c) (hbdd 0 (e0 x_ref)) 2
      calc ‖c‖ ^ 2 * ‖((Fintype.card (X 0) : ℝ)⁻¹ : ℂ) * ∑ x₀ : X 0, T (e0 x₀)‖ ^ 2
          ≤ 1 * ‖((Fintype.card (X 0) : ℝ)⁻¹ : ℂ) * ∑ x₀ : X 0, T (e0 x₀)‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hcn (sq_nonneg _)
        _ = boxDNormPow T := by rw [one_mul]; rfl
  | d + 1, X, _, _, T, u, hcyl, hbdd => by
      let X' : Fin (d + 1) → Type _ := fun j => X j.succ
      let eProd : (X 0 × (∀ j : Fin (d + 1), X' j)) ≃ (∀ j : Fin (d + 2), X j) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun x => (x 0, fun j => x j.succ)
          left_inv := fun ⟨x₀, x'⟩ => by ext <;> simp
          right_inv := fun x => by ext j; refine Fin.cases ?_ ?_ j <;> simp }
      have hcard_prod : (Fintype.card (∀ j : Fin (d + 2), X j) : ℝ) =
          (Fintype.card (X 0) : ℝ) * (Fintype.card (∀ j : Fin (d + 1), X' j) : ℝ) := by
        rw [← Fintype.card_congr eProd, Fintype.card_prod, Nat.cast_mul]
      have hc0_pos : (0 : ℝ) < (Fintype.card (X 0) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hc'_pos : (0 : ℝ) < (Fintype.card (∀ j : Fin (d + 1), X' j) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      obtain ⟨x0_ref⟩ := ‹∀ j, Nonempty (X j)› 0
      let v₀ : (∀ j : Fin (d + 1), X' j) → ℂ := fun x' => u 0 (Fin.cons x0_ref x')
      have hv₀_eq : ∀ x₀ x', u 0 (Fin.cons x₀ x') = v₀ x' := fun x₀ x' =>
        hcyl 0 (Fin.cons x₀ x') (Fin.cons x0_ref x') (fun i hi => by
          refine Fin.cases (fun h => absurd rfl h) (fun j _ => by simp) i hi)
      let A : (∀ j : Fin (d + 1), X' j) → X 0 → ℂ := fun x' x₀ =>
        T (Fin.cons x₀ x') * ∏ j : Fin (d + 1), u j.succ (Fin.cons x₀ x')
      have hstep1 :
          ‖((Fintype.card (∀ j : Fin (d + 2), X j) : ℝ)⁻¹ : ℂ) *
              ∑ x : ∀ j : Fin (d + 2), X j, T x * ∏ j : Fin (d + 2), u j x‖ ≤
          (Fintype.card (∀ j : Fin (d + 1), X' j) : ℝ)⁻¹ *
            ∑ x' : ∀ j : Fin (d + 1), X' j, ‖((Fintype.card (X 0) : ℝ)⁻¹ : ℂ) * ∑ x₀ : X 0, A x' x₀‖ := by
        have hrew : ((Fintype.card (∀ j : Fin (d + 2), X j) : ℝ)⁻¹ : ℂ) *
              ∑ x : ∀ j : Fin (d + 2), X j, T x * ∏ j : Fin (d + 2), u j x =
            ((Fintype.card (∀ j : Fin (d + 1), X' j) : ℝ)⁻¹ : ℂ) *
              ∑ x' : ∀ j : Fin (d + 1), X' j,
                v₀ x' * (((Fintype.card (X 0) : ℝ)⁻¹ : ℂ) * ∑ x₀ : X 0, A x' x₀) := by
          rw [hcard_prod, ← Equiv.sum_comp eProd, Fintype.sum_prod_type, Finset.sum_comm]
          have hfact : ∀ x' : ∀ j : Fin (d + 1), X' j,
              (∑ x₀ : X 0, T (eProd (x₀, x')) * ∏ j : Fin (d + 2), u j (eProd (x₀, x'))) =
              v₀ x' * ∑ x₀ : X 0, A x' x₀ := fun x' => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x₀ _ => ?_
            dsimp only [eProd, Equiv.coe_fn_mk, A]; rw [Fin.prod_univ_succ, hv₀_eq x₀ x']; ring
          simp_rw [hfact]; rw [Complex.ofReal_mul, mul_inv]
          have : ∑ x' : ∀ j : Fin (d + 1), X' j,
              v₀ x' * (((Fintype.card (X 0) : ℝ)⁻¹ : ℂ) * ∑ x₀ : X 0, A x' x₀) =
              ((Fintype.card (X 0) : ℝ)⁻¹ : ℂ) * ∑ x' : ∀ j : Fin (d + 1), X' j, v₀ x' * ∑ x₀ : X 0, A x' x₀ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          rw [this]; push_cast; ring
        rw [hrew, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc'_pos]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun x' _ => ?_)) (by positivity)
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right (hbdd 0 (Fin.cons x0_ref x')) (norm_nonneg _)).trans (by rw [one_mul])
      have hstep2 :
          ‖((Fintype.card (∀ j : Fin (d + 2), X j) : ℝ)⁻¹ : ℂ) *
              ∑ x : ∀ j : Fin (d + 2), X j, T x * ∏ j : Fin (d + 2), u j x‖ ^ 2 ≤
          ((Fintype.card (X 0) : ℝ) ^ 2)⁻¹ *
            ∑ x₀ : X 0, ∑ y₀ : X 0,
              ‖((Fintype.card (∀ j : Fin (d + 1), X' j) : ℝ)⁻¹ : ℂ) *
                ∑ x' : ∀ j : Fin (d + 1), X' j, A x' x₀ * star (A x' y₀)‖ := by
        have hsq1 := (pow_le_pow_left₀ (norm_nonneg _) hstep1 2).trans (avg_sq_le_avg_sq _)
        have hexp : ∀ x' : ∀ j : Fin (d + 1), X' j,
            ((‖((Fintype.card (X 0) : ℝ)⁻¹ : ℂ) * ∑ x₀ : X 0, A x' x₀‖ ^ 2 : ℝ) : ℂ) =
            (((Fintype.card (X 0) : ℝ) ^ 2)⁻¹ : ℂ) * ∑ x₀ : X 0, ∑ y₀ : X 0, A x' x₀ * star (A x' y₀) := fun x' => by
          rw [Complex.ofReal_pow, ← Complex.mul_conj', map_mul, map_inv₀, Complex.conj_ofReal, map_sum]
          have h2 : (∑ x₀ : X 0, A x' x₀) * (∑ y₀ : X 0, (starRingEnd ℂ) (A x' y₀)) =
              ∑ x₀ : X 0, ∑ y₀ : X 0, A x' x₀ * star (A x' y₀) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x₀ _ => by rw [Finset.mul_sum]; rfl
          calc (((Fintype.card (X 0) : ℝ) : ℂ)⁻¹ * ∑ x₀ : X 0, A x' x₀) *
                (((Fintype.card (X 0) : ℝ) : ℂ)⁻¹ * ∑ y₀ : X 0, (starRingEnd ℂ) (A x' y₀))
              = (((Fintype.card (X 0) : ℝ) ^ 2)⁻¹ : ℂ) *
                  ((∑ x₀ : X 0, A x' x₀) * ∑ y₀ : X 0, (starRingEnd ℂ) (A x' y₀)) := by push_cast; ring
            _ = _ := by rw [h2]
        have havg_eq :
            (((Fintype.card (∀ j : Fin (d + 1), X' j) : ℝ)⁻¹ *
              ∑ x' : ∀ j : Fin (d + 1), X' j,
                ‖((Fintype.card (X 0) : ℝ)⁻¹ : ℂ) * ∑ x₀ : X 0, A x' x₀‖ ^ 2 : ℝ) : ℂ) =
            (((Fintype.card (X 0) : ℝ) ^ 2)⁻¹ : ℂ) *
              ∑ x₀ : X 0, ∑ y₀ : X 0,
                ((Fintype.card (∀ j : Fin (d + 1), X' j) : ℝ)⁻¹ : ℂ) *
                  ∑ x' : ∀ j : Fin (d + 1), X' j, A x' x₀ * star (A x' y₀) := by
          rw [Complex.ofReal_mul, Complex.ofReal_sum]; simp_rw [hexp]; rw [← Finset.mul_sum]
          have hsw : (∑ x' : ∀ j : Fin (d + 1), X' j, ∑ x₀ : X 0, ∑ y₀ : X 0, A x' x₀ * star (A x' y₀)) =
              ∑ x₀ : X 0, ∑ y₀ : X 0, ∑ x' : ∀ j : Fin (d + 1), X' j, A x' x₀ * star (A x' y₀) := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          rw [hsw]
          have hpull : ∑ x₀ : X 0, ∑ y₀ : X 0,
              ((Fintype.card (∀ j : Fin (d + 1), X' j) : ℝ)⁻¹ : ℂ) *
                ∑ x' : ∀ j : Fin (d + 1), X' j, A x' x₀ * star (A x' y₀) =
              ((Fintype.card (∀ j : Fin (d + 1), X' j) : ℝ)⁻¹ : ℂ) *
                ∑ x₀ : X 0, ∑ y₀ : X 0, ∑ x' : ∀ j : Fin (d + 1), X' j, A x' x₀ * star (A x' y₀) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
          rw [hpull]; push_cast; ring
        have hreal_norm : (Fintype.card (∀ j : Fin (d + 1), X' j) : ℝ)⁻¹ *
              ∑ x' : ∀ j : Fin (d + 1), X' j,
                ‖((Fintype.card (X 0) : ℝ)⁻¹ : ℂ) * ∑ x₀ : X 0, A x' x₀‖ ^ 2 ≤
            ((Fintype.card (X 0) : ℝ) ^ 2)⁻¹ *
              ∑ x₀ : X 0, ∑ y₀ : X 0,
                ‖((Fintype.card (∀ j : Fin (d + 1), X' j) : ℝ)⁻¹ : ℂ) *
                  ∑ x' : ∀ j : Fin (d + 1), X' j, A x' x₀ * star (A x' y₀)‖ := by
          have hnn : 0 ≤ (Fintype.card (∀ j : Fin (d + 1), X' j) : ℝ)⁻¹ *
              ∑ x' : ∀ j : Fin (d + 1), X' j,
                ‖((Fintype.card (X 0) : ℝ)⁻¹ : ℂ) * ∑ x₀ : X 0, A x' x₀‖ ^ 2 :=
            mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          have hna := congrArg norm havg_eq
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn, norm_mul,
            norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0_pos] at hna
          rw [hna]
          exact mul_le_mul_of_nonneg_left
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)) (by positivity)
        exact hsq1.trans hreal_norm
      have hpow_split : 2 ^ (d + 2) = 2 * 2 ^ (d + 1) := by rw [pow_succ']
      rw [hpow_split, pow_mul]
      have hpair_card : (Fintype.card (X 0 × X 0) : ℝ) = (Fintype.card (X 0) : ℝ) ^ 2 := by
        rw [Fintype.card_prod, Nat.cast_mul, sq]
      let f_pair : X 0 × X 0 → ℝ := fun p =>
        ‖((Fintype.card (∀ j : Fin (d + 1), X' j) : ℝ)⁻¹ : ℂ) *
          ∑ x' : ∀ j : Fin (d + 1), X' j, A x' p.1 * star (A x' p.2)‖
      have hjensen := avg_pow_two_pow_le f_pair (fun _ => norm_nonneg _) (d + 1)
      rw [hpair_card, Fintype.sum_prod_type, Fintype.sum_prod_type] at hjensen
      calc (‖((Fintype.card (∀ j : Fin (d + 2), X j) : ℝ)⁻¹ : ℂ) *
              ∑ x : ∀ j : Fin (d + 2), X j, T x * ∏ j : Fin (d + 2), u j x‖ ^ 2) ^ (2 ^ (d + 1))
          ≤ (((Fintype.card (X 0) : ℝ) ^ 2)⁻¹ * ∑ x₀ : X 0, ∑ y₀ : X 0, f_pair (x₀, y₀)) ^ (2 ^ (d + 1)) :=
            pow_le_pow_left₀ (sq_nonneg _) hstep2 _
        _ ≤ ((Fintype.card (X 0) : ℝ) ^ 2)⁻¹ * ∑ x₀ : X 0, ∑ y₀ : X 0, (f_pair (x₀, y₀)) ^ (2 ^ (d + 1)) :=
            hjensen
        _ ≤ ((Fintype.card (X 0) : ℝ) ^ 2)⁻¹ * ∑ x₀ : X 0, ∑ y₀ : X 0,
              boxDNormPow (d := d) (X := X')
                (fun x' => T (Fin.cons x₀ x') * star (T (Fin.cons y₀ x'))) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x₀ _ => Finset.sum_le_sum fun y₀ _ => ?_) (by positivity)
            let w : ∀ j : Fin (d + 1), (∀ i : Fin (d + 1), X' i) → ℂ :=
              fun j x' => u j.succ (Fin.cons x₀ x') * star (u j.succ (Fin.cons y₀ x'))
            have hw_cyl : ∀ j, IsCylinder j (w j) := fun j x₁ x₂ hsame => by
              dsimp only [w]
              have h1 : u j.succ (Fin.cons x₀ x₁) = u j.succ (Fin.cons x₀ x₂) :=
                hcyl j.succ _ _ (fun i hi => Fin.cases (fun _ => rfl) (fun k hk => hsame k (fun h => hk (congrArg Fin.succ h))) i hi)
              have h2 : u j.succ (Fin.cons y₀ x₁) = u j.succ (Fin.cons y₀ x₂) :=
                hcyl j.succ _ _ (fun i hi => Fin.cases (fun _ => rfl) (fun k hk => hsame k (fun h => hk (congrArg Fin.succ h))) i hi)
              rw [h1, h2]
            have hw_bdd : ∀ j x', ‖w j x'‖ ≤ 1 := fun j x' => by
              dsimp only [w]; rw [norm_mul, norm_star]
              exact (mul_le_mul (hbdd j.succ _) (hbdd j.succ _) (norm_nonneg _) zero_le_one).trans (by norm_num)
            have hA_eq : ∀ x', A x' x₀ * star (A x' y₀) =
                (T (Fin.cons x₀ x') * star (T (Fin.cons y₀ x'))) * ∏ j : Fin (d + 1), w j x' := fun x' => by
              dsimp only [A, w]; rw [star_mul', star_prod]
              calc (T (Fin.cons x₀ x') * ∏ j : Fin (d + 1), u j.succ (Fin.cons x₀ x')) *
                    (star (T (Fin.cons y₀ x')) * ∏ j : Fin (d + 1), star (u j.succ (Fin.cons y₀ x')))
                  = (T (Fin.cons x₀ x') * star (T (Fin.cons y₀ x'))) *
                      ((∏ j : Fin (d + 1), u j.succ (Fin.cons x₀ x')) * ∏ j : Fin (d + 1), star (u j.succ (Fin.cons y₀ x'))) := by ring
                _ = _ := by rw [← Finset.prod_mul_distrib]
            dsimp only [f_pair]; simp_rw [hA_eq]
            exact boxD_cylinder_corr_pow_le (d := d) (X := X')
              (fun x' => T (Fin.cons x₀ x') * star (T (Fin.cons y₀ x'))) w hw_cyl hw_bdd
        _ = boxDNormPow T := rfl

theorem boxD_cylinder_corr_le {d : ℕ} {X : Fin (d + 1) → Type*}
    [∀ j, Fintype (X j)] [∀ j, Nonempty (X j)]
    (T : (∀ j : Fin (d + 1), X j) → ℂ)
    (u : Fin (d + 1) → (∀ i : Fin (d + 1), X i) → ℂ)
    (hcyl : ∀ j, IsCylinder j (u j)) (hbdd : ∀ j x, ‖u j x‖ ≤ 1) :
    ‖((Fintype.card (∀ j : Fin (d + 1), X j) : ℝ)⁻¹ : ℂ) *
      ∑ x : ∀ j : Fin (d + 1), X j, T x * ∏ j : Fin (d + 1), u j x‖ ≤
      boxDNorm T := by
  have hpow := boxD_cylinder_corr_pow_le T u hcyl hbdd
  have h2pos : (0 : ℝ) < (2 ^ (d + 1) : ℝ) := by positivity
  have hle := Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) _) hpow (inv_nonneg.mpr h2pos.le)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), Nat.cast_pow, Nat.cast_ofNat,
    mul_inv_cancel₀ h2pos.ne', Real.rpow_one] at hle
  exact hle

/-- Deterministic `c`-bit `(d + 1)`-party NOF communication protocol. -/
structure NOFDProtocol (d : ℕ) (X : Fin (d + 1) → Type*) (c : ℕ) where
  ind : Fin (2 ^ c) → Fin (d + 1) → (∀ i : Fin (d + 1), X i) → Bool
  hcyl : ∀ ℓ j, IsCylinder j (ind ℓ j)
  out : Fin (2 ^ c) → Bool
  partition : ∀ x : ∀ i : Fin (d + 1), X i, ∃! ℓ : Fin (2 ^ c), ∀ j, ind ℓ j x = true

noncomputable def NOFDProtocol.eval {d c : ℕ} {X : Fin (d + 1) → Type*}
    (P : NOFDProtocol d X c) (x : ∀ i : Fin (d + 1), X i) : Bool :=
  P.out (Classical.choose (P.partition x))

theorem nofD_lower_of_boxDNorm {d c : ℕ} {X : Fin (d + 1) → Type*}
    [∀ j, Fintype (X j)] [∀ j, Nonempty (X j)]
    (T : (∀ j : Fin (d + 1), X j) → ℝ)
    (P : NOFDProtocol d X c)
    (hagree : ∀ x, 0 ≤ T x * (boolSign (P.eval x) : ℝ)) :
    (Fintype.card (∀ j : Fin (d + 1), X j) : ℝ)⁻¹ * ∑ x, |T x| ≤
      (2 ^ c : ℝ) * boxDNorm (fun x => (T x : ℂ)) := by
  have hM_abs : ∀ x, |T x| = T x * (boolSign (P.eval x) : ℝ) := fun x => by
    have h1 := abs_of_nonneg (hagree x)
    have hsb : |(boolSign (P.eval x) : ℝ)| = 1 := by cases P.eval x <;> simp [boolSign]
    rw [abs_mul, hsb, mul_one] at h1; exact h1
  have hleaf : ∀ x, (boolSign (P.eval x) : ℂ) =
      ∑ ℓ : Fin (2 ^ c), (boolSign (P.out ℓ) : ℂ) *
        ∏ j : Fin (d + 1), (if P.ind ℓ j x then (1 : ℂ) else 0) := fun x => by
    let ℓ₀ := Classical.choose (P.partition x)
    have hspec := Classical.choose_spec (P.partition x)
    rw [Finset.sum_eq_single ℓ₀]
    · have hprod1 : (∏ j : Fin (d + 1), if P.ind ℓ₀ j x then (1 : ℂ) else 0) = 1 :=
        Finset.prod_eq_one fun j _ => by rw [hspec.1 j]; simp
      rw [hprod1, mul_one]; rfl
    · intro ℓ _ hne
      have hnotall : ¬ ∀ j, P.ind ℓ j x = true := fun hall => hne (hspec.2 ℓ hall)
      push Not at hnotall; obtain ⟨j₀, hj₀⟩ := hnotall
      have hprod0 : (∏ j : Fin (d + 1), if P.ind ℓ j x then (1 : ℂ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
      rw [hprod0, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hsum_eq : (((Fintype.card (∀ j : Fin (d + 1), X j) : ℝ)⁻¹ * ∑ x, |T x| : ℝ) : ℂ) =
      ∑ ℓ : Fin (2 ^ c), (boolSign (P.out ℓ) : ℂ) *
        (((Fintype.card (∀ j : Fin (d + 1), X j) : ℝ)⁻¹ : ℂ) *
          ∑ x, (T x : ℂ) * ∏ j : Fin (d + 1), (if P.ind ℓ j x then (1 : ℂ) else 0)) := by
    rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum]
    simp_rw [hM_abs, Complex.ofReal_mul, Complex.ofReal_intCast, hleaf, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    refine Finset.sum_congr rfl fun x _ => by ring
  have hnn : 0 ≤ (Fintype.card (∀ j : Fin (d + 1), X j) : ℝ)⁻¹ * ∑ x, |T x| :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hnorm := congrArg norm hsum_eq
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn] at hnorm; rw [hnorm]
  calc ‖∑ ℓ : Fin (2 ^ c), _‖
      ≤ ∑ ℓ : Fin (2 ^ c), ‖(boolSign (P.out ℓ) : ℂ) *
          (((Fintype.card (∀ j : Fin (d + 1), X j) : ℝ)⁻¹ : ℂ) *
            ∑ x, (T x : ℂ) * ∏ j : Fin (d + 1), (if P.ind ℓ j x then (1 : ℂ) else 0))‖ := norm_sum_le _ _
    _ ≤ ∑ _ℓ : Fin (2 ^ c), boxDNorm (fun x => (T x : ℂ)) := Finset.sum_le_sum fun ℓ _ => by
        rw [norm_mul]
        have hbs : ‖(boolSign (P.out ℓ) : ℂ)‖ = 1 := by cases P.out ℓ <;> simp [boolSign]
        rw [hbs, one_mul]
        exact boxD_cylinder_corr_le (fun x => (T x : ℂ))
          (fun j x => if P.ind ℓ j x then (1 : ℂ) else 0)
          (fun j x y hxy => by dsimp only; rw [P.hcyl ℓ j x y hxy])
          (fun j x => by split_ifs <;> norm_num)
    _ = (2 ^ c : ℝ) * boxDNorm (fun x => (T x : ℂ)) := by simp

/-- A `(d + 1)`-cylinder `𝔽₂`-polynomial (capturing every degree-`d` `𝔽₂`-polynomial on `d + 1` blocks). -/
structure PolyDCylinder (d : ℕ) (X : Fin (d + 1) → Type*) where
  Q : Fin (d + 1) → (∀ i : Fin (d + 1), X i) → Bool
  hcyl : ∀ j, IsCylinder j (Q j)

def PolyDCylinder.eval {d : ℕ} {X : Fin (d + 1) → Type*} (P : PolyDCylinder d X)
    (x : ∀ i : Fin (d + 1), X i) : Bool :=
  decide ((∑ j : Fin (d + 1), if P.Q j x then (1 : ℕ) else 0) % 2 = 1)

theorem polyDCylinder_corr_le {d : ℕ} {X : Fin (d + 1) → Type*}
    [∀ j, Fintype (X j)] [∀ j, Nonempty (X j)]
    (T : (∀ j : Fin (d + 1), X j) → ℝ) (P : PolyDCylinder d X) :
    |(Fintype.card (∀ j : Fin (d + 1), X j) : ℝ)⁻¹ * ∑ x, T x * (boolSign (P.eval x) : ℝ)| ≤
      boxDNorm (fun x => (T x : ℂ)) := by
  have hprod : ∀ x, (boolSign (P.eval x) : ℂ) = ∏ j : Fin (d + 1), (boolSign (P.Q j x) : ℂ) := fun x => by
    unfold PolyDCylinder.eval
    rw [local_boolSign_decide_mod2_eq_neg_one_pow, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun j _ => by cases P.Q j x <;> simp [boolSign]
  have hnorm : |(Fintype.card (∀ j : Fin (d + 1), X j) : ℝ)⁻¹ * ∑ x, T x * (boolSign (P.eval x) : ℝ)| =
      ‖((Fintype.card (∀ j : Fin (d + 1), X j) : ℝ)⁻¹ : ℂ) *
        ∑ x, (T x : ℂ) * ∏ j : Fin (d + 1), (boolSign (P.Q j x) : ℂ)‖ := by
    have hcast : (((Fintype.card (∀ j : Fin (d + 1), X j) : ℝ)⁻¹ * ∑ x, T x * (boolSign (P.eval x) : ℝ) : ℝ) : ℂ) =
        ((Fintype.card (∀ j : Fin (d + 1), X j) : ℝ)⁻¹ : ℂ) *
          ∑ x, (T x : ℂ) * ∏ j : Fin (d + 1), (boolSign (P.Q j x) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum]
      congr 1; refine Finset.sum_congr rfl fun x _ => by rw [Complex.ofReal_mul, Complex.ofReal_intCast, hprod x]
    rw [← hcast, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm]
  exact boxD_cylinder_corr_le (fun x => (T x : ℂ)) (fun j x => (boolSign (P.Q j x) : ℂ))
    (fun j x y hxy => by dsimp only; rw [P.hcyl j x y hxy])
    (fun j x => by cases P.Q j x <;> simp [boolSign])

theorem majOfPolyD_lower_of_boxDNorm {d s : ℕ} {X : Fin (d + 1) → Type*}
    [∀ j, Fintype (X j)] [∀ j, Nonempty (X j)]
    (T : (∀ j : Fin (d + 1), X j) → ℝ)
    (gates : Fin s → PolyDCylinder d X) (θ : ℤ)
    (hagree : ∀ x, 0 ≤ T x * (boolSign (decide (θ ≤ ∑ i : Fin s, if (gates i).eval x then (1 : ℤ) else 0)) : ℝ))
    (hbias_lt : |(Fintype.card (∀ j : Fin (d + 1), X j) : ℝ)⁻¹ * ∑ x, T x| <
      (Fintype.card (∀ j : Fin (d + 1), X j) : ℝ)⁻¹ * ∑ x, |T x|) :
    (Fintype.card (∀ j : Fin (d + 1), X j) : ℝ)⁻¹ * ∑ x, |T x| ≤
      (s : ℝ) * boxDNorm (fun x => (T x : ℂ)) +
      ((s : ℝ) + 1) * |(Fintype.card (∀ j : Fin (d + 1), X j) : ℝ)⁻¹ * ∑ x, T x| := by
  let ι := ∀ j : Fin (d + 1), X j
  let C : ι → Bool := fun x => decide (θ ≤ ∑ i : Fin s, if (gates i).eval x then (1 : ℤ) else 0)
  have hM_abs : ∀ x, |T x| = T x * (boolSign (C x) : ℝ) := fun x => by
    have h1 := abs_of_nonneg (hagree x)
    have hsb : |(boolSign (C x) : ℝ)| = 1 := by cases C x <;> simp [boolSign]
    rw [abs_mul, hsb, mul_one] at h1; exact h1
  have hsum_range : ∀ x, (0 : ℤ) ≤ (∑ i : Fin s, if (gates i).eval x then (1 : ℤ) else 0) ∧
      (∑ i : Fin s, if (gates i).eval x then (1 : ℤ) else 0) ≤ (s : ℤ) := fun x =>
    ⟨Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num,
      (Finset.sum_le_sum (g := fun _ => (1 : ℤ)) fun i _ => by split_ifs <;> norm_num).trans (by simp)⟩
  have hθ_ge : 1 ≤ θ := by
    by_contra hle; push Not at hle
    have hall : ∀ x, C x = true := fun x => decide_eq_true (by linarith [(hsum_range x).1])
    have heq : ∑ x : ι, |T x| = -(∑ x : ι, T x) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x _ => by rw [hM_abs x, hall x]; simp [boolSign]
    have havg : (Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, |T x| = -((Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, T x) := by
      rw [heq, mul_neg]
    linarith [neg_le_abs ((Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, T x)]
  have hθ_le : θ ≤ (s : ℤ) := by
    by_contra hgt; push Not at hgt
    have hall : ∀ x, C x = false := fun x => decide_eq_false (by linarith [(hsum_range x).2])
    have heq : ∑ x : ι, |T x| = ∑ x : ι, T x :=
      Finset.sum_congr rfl fun x _ => by rw [hM_abs x, hall x]; simp [boolSign]
    have havg : (Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, |T x| = (Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, T x := by rw [heq]
    linarith [le_abs_self ((Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, T x)]
  have hc0_le : |((2 * θ - 1 - (s : ℤ) : ℤ) : ℝ)| ≤ (s : ℝ) + 1 := by
    have h1 : -((s : ℤ) + 1) ≤ 2 * θ - 1 - (s : ℤ) ∧ 2 * θ - 1 - (s : ℤ) ≤ (s : ℤ) + 1 := by omega
    exact abs_le.mpr ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
  have hmargin : ∀ x : ι,
      (1 : ℝ) ≤ (boolSign (C x) : ℝ) *
        (((2 * θ - 1 - (s : ℤ) : ℤ) : ℝ) + ∑ i : Fin s, (boolSign ((gates i).eval x) : ℝ)) := fun x => by
    have hlin : (2 * θ - 1 - (s : ℤ)) + ∑ i : Fin s, boolSign ((gates i).eval x) =
        (2 * θ - 1) - 2 * ∑ i : Fin s, if (gates i).eval x then (1 : ℤ) else 0 := by
      have hterm : ∑ i : Fin s, boolSign ((gates i).eval x) =
          (s : ℤ) - 2 * ∑ i : Fin s, if (gates i).eval x then (1 : ℤ) else 0 := by
        have : (s : ℤ) = ∑ _i : Fin s, (1 : ℤ) := by simp
        rw [this, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by cases (gates i).eval x <;> simp [boolSign]
      omega
    have hlinR : (((2 * θ - 1 - (s : ℤ) : ℤ) : ℝ) + ∑ i : Fin s, (boolSign ((gates i).eval x) : ℝ)) =
        (((2 * θ - 1) - 2 * ∑ i : Fin s, if (gates i).eval x then (1 : ℤ) else 0 : ℤ) : ℝ) := by
      exact_mod_cast hlin
    rw [hlinR]; dsimp only [C]
    by_cases hev : θ ≤ ∑ i : Fin s, if (gates i).eval x then (1 : ℤ) else 0
    · rw [decide_eq_true hev]; simp only [boolSign, ↓reduceIte, Int.cast_neg, Int.cast_one, neg_one_mul]
      exact_mod_cast (show (1 : ℤ) ≤ -((2 * θ - 1) - 2 * ∑ i : Fin s, if (gates i).eval x then (1 : ℤ) else 0) by omega)
    · rw [decide_eq_false hev]; simp only [boolSign, Bool.false_eq_true, ↓reduceIte, Int.cast_one, one_mul]
      exact_mod_cast (show (1 : ℤ) ≤ (2 * θ - 1) - 2 * ∑ i : Fin s, if (gates i).eval x then (1 : ℤ) else 0 by omega)
  have hpt : ∀ x : ι, |T x| ≤
      ((2 * θ - 1 - (s : ℤ) : ℤ) : ℝ) * T x + ∑ i : Fin s, T x * (boolSign ((gates i).eval x) : ℝ) := fun x => by
    have hmul := mul_le_mul_of_nonneg_left (hmargin x) (abs_nonneg (T x))
    have hrew : |T x| * (boolSign (C x) : ℝ) = T x := by
      rw [hM_abs x]
      have hsq : (boolSign (C x) : ℝ) * (boolSign (C x) : ℝ) = 1 := by cases C x <;> simp [boolSign]
      linear_combination T x * hsq
    calc |T x| = |T x| * 1 := (mul_one _).symm
      _ ≤ |T x| * ((boolSign (C x) : ℝ) *
            (((2 * θ - 1 - (s : ℤ) : ℤ) : ℝ) + ∑ i : Fin s, (boolSign ((gates i).eval x) : ℝ))) := hmul
      _ = T x * (((2 * θ - 1 - (s : ℤ) : ℤ) : ℝ) + ∑ i : Fin s, (boolSign ((gates i).eval x) : ℝ)) := by
            rw [← mul_assoc, hrew]
      _ = ((2 * θ - 1 - (s : ℤ) : ℤ) : ℝ) * T x + ∑ i : Fin s, T x * (boolSign ((gates i).eval x) : ℝ) := by
            rw [mul_add, Finset.mul_sum, mul_comm (T x)]
  calc (Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, |T x|
      ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ x : ι,
          (((2 * θ - 1 - (s : ℤ) : ℤ) : ℝ) * T x + ∑ i : Fin s, T x * (boolSign ((gates i).eval x) : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hpt x) (by positivity)
    _ = ((2 * θ - 1 - (s : ℤ) : ℤ) : ℝ) * ((Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, T x) +
        ∑ i : Fin s, ((Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, T x * (boolSign ((gates i).eval x) : ℝ)) := by
        rw [Finset.sum_add_distrib, mul_add]
        congr 1
        · rw [← Finset.mul_sum]; ring
        · rw [Finset.sum_comm, Finset.mul_sum]
    _ ≤ |((2 * θ - 1 - (s : ℤ) : ℤ) : ℝ)| * |(Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, T x| +
        ∑ i : Fin s, |(Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, T x * (boolSign ((gates i).eval x) : ℝ)| :=
        add_le_add ((le_abs_self _).trans (by rw [abs_mul])) (Finset.sum_le_sum fun i _ => le_abs_self _)
    _ ≤ ((s : ℝ) + 1) * |(Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, T x| + ∑ _i : Fin s, boxDNorm (fun x => (T x : ℂ)) :=
        add_le_add (mul_le_mul_of_nonneg_right hc0_le (abs_nonneg _)) (Finset.sum_le_sum fun i _ => polyDCylinder_corr_le T (gates i))
    _ = (s : ℝ) * boxDNorm (fun x => (T x : ℂ)) + ((s : ℝ) + 1) * |(Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, T x| := by
        simp; ring

/-- Cylinder basis for `SYM_s ∘ AND_d` (every degree-`≤ d` conjunction misses at least one of `d + 1` parties). -/
structure CylinderBasis (d s : ℕ) (X : Fin (d + 1) → Type*) where
  φ : Fin s → (∀ i : Fin (d + 1), X i) → Bool
  miss : Fin s → Fin (d + 1)
  hcyl : ∀ k, IsCylinder (miss k) (φ k)

theorem symOfAndD_lower_of_boxDNorm {d s : ℕ} {X : Fin (d + 1) → Type*}
    [∀ j, Fintype (X j)] [∀ j, Nonempty (X j)]
    (T : (∀ j : Fin (d + 1), X j) → ℝ)
    (B : CylinderBasis d s X) (fSym : Fin (s + 1) → Bool)
    (hagree : ∀ x, 0 ≤ T x * (boolSign (fSym ⟨(∑ k : Fin s, if B.φ k x then 1 else 0),
      Nat.lt_succ_of_le (by
        calc ∑ k : Fin s, (if B.φ k x then 1 else 0) ≤ ∑ _k : Fin s, 1 := Finset.sum_le_sum fun k _ => by split_ifs <;> omega
          _ = s := by simp)⟩) : ℝ)) :
    (Fintype.card (∀ j : Fin (d + 1), X j) : ℝ)⁻¹ * ∑ x, |T x| ≤
      Real.sqrt ((s : ℝ) + 1) * boxDNorm (fun x => (T x : ℂ)) := by
  have : NeZero (s + 1) := ⟨Nat.succ_ne_zero s⟩
  let cnt : (∀ j : Fin (d + 1), X j) → Fin (s + 1) := fun x =>
    ⟨∑ k : Fin s, if B.φ k x then 1 else 0,
      Nat.lt_succ_of_le (by
        calc ∑ k : Fin s, (if B.φ k x then 1 else 0) ≤ ∑ _k : Fin s, 1 := Finset.sum_le_sum fun k _ => by split_ifs <;> omega
          _ = s := by simp)⟩
  let f : ZMod (s + 1) → ℂ := fun u => (boolSign (fSym ⟨u.val, u.val_lt⟩) : ℂ)
  let c : ZMod (s + 1) → ℂ := fun r =>
    ((s + 1 : ℕ) : ℂ)⁻¹ * ∑ u : ZMod (s + 1), f u * (ZMod.stdAddChar (-r * u) : ℂ)
  have hfinv : ∀ u : ZMod (s + 1), f u = ∑ r : ZMod (s + 1), c r * (ZMod.stdAddChar (r * u) : ℂ) := fun u => by
    rw [zmod_fourier_inversion f u]
    refine Finset.sum_nbij (fun ξ : ZMod (s + 1) => -ξ)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ heq => neg_inj.mp heq)
      (fun r _ => ⟨-r, Finset.mem_coe.mpr (Finset.mem_univ _), neg_neg r⟩)
      (fun ξ _ => by dsimp only [zmodNormFourier, zmodFourier, c]; simp only [neg_neg, neg_mul])
  have hparseval : ∑ r : ZMod (s + 1), ‖c r‖ ^ 2 = 1 := by
    have hsumC : ((∑ r : ZMod (s + 1), ‖c r‖ ^ 2 : ℝ) : ℂ) = 1 := by
      have hs1_ne : ((s + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero s)
      have hterm : ∀ r : ZMod (s + 1), ((‖c r‖ ^ 2 : ℝ) : ℂ) =
          (((s + 1 : ℕ) : ℂ) ^ 2)⁻¹ * ∑ u : ZMod (s + 1), ∑ v : ZMod (s + 1),
            f u * star (f v) * (ZMod.stdAddChar (r * (v - u)) : ℂ) := fun r => by
        rw [Complex.ofReal_pow, ← Complex.mul_conj']; dsimp only [c]
        rw [map_mul, map_inv₀, map_natCast, map_sum]
        have hstar : ∀ v : ZMod (s + 1),
            (starRingEnd ℂ) (f v * (ZMod.stdAddChar (-r * v) : ℂ)) =
            star (f v) * (ZMod.stdAddChar (r * v) : ℂ) := fun v => by
          rw [map_mul, local_star_stdAddChar (-r * v), neg_mul, neg_neg]; rfl
        simp_rw [hstar]
        rw [show (((s + 1 : ℕ) : ℂ)⁻¹ * ∑ u, f u * (ZMod.stdAddChar (-r * u) : ℂ)) *
              (((s + 1 : ℕ) : ℂ)⁻¹ * ∑ v, star (f v) * (ZMod.stdAddChar (r * v) : ℂ)) =
            (((s + 1 : ℕ) : ℂ) ^ 2)⁻¹ * ((∑ u, f u * (ZMod.stdAddChar (-r * u) : ℂ)) *
              ∑ v, star (f v) * (ZMod.stdAddChar (r * v) : ℂ)) by ring]
        congr 1; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
        have hch : (ZMod.stdAddChar (-r * u) : ℂ) * (ZMod.stdAddChar (r * v) : ℂ) =
            (ZMod.stdAddChar (r * (v - u)) : ℂ) := by rw [← AddChar.map_add_eq_mul]; congr 1; ring
        calc f u * (ZMod.stdAddChar (-r * u) : ℂ) * (star (f v) * (ZMod.stdAddChar (r * v) : ℂ))
            = f u * star (f v) * ((ZMod.stdAddChar (-r * u) : ℂ) * (ZMod.stdAddChar (r * v) : ℂ)) := by ring
          _ = f u * star (f v) * (ZMod.stdAddChar (r * (v - u)) : ℂ) := by rw [hch]
      rw [Complex.ofReal_sum]; simp_rw [hterm, ← Finset.mul_sum]
      have hswap : (∑ r : ZMod (s + 1), ∑ u : ZMod (s + 1), ∑ v : ZMod (s + 1),
            f u * star (f v) * (ZMod.stdAddChar (r * (v - u)) : ℂ)) =
          ∑ u : ZMod (s + 1), ∑ v : ZMod (s + 1),
            f u * star (f v) * ∑ r : ZMod (s + 1), (ZMod.stdAddChar (r * (v - u)) : ℂ) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
      rw [hswap]
      have horth : ∀ u v : ZMod (s + 1),
          (∑ r : ZMod (s + 1), (ZMod.stdAddChar (r * (v - u)) : ℂ)) = if u = v then ((s + 1 : ℕ) : ℂ) else 0 := fun u v => by
        have h1 := sum_stdAddChar_mul (v - u)
        have hc : ∑ r : ZMod (s + 1), (ZMod.stdAddChar (r * (v - u)) : ℂ) =
            ∑ r : ZMod (s + 1), (ZMod.stdAddChar ((v - u) * r) : ℂ) := Finset.sum_congr rfl fun r _ => by rw [mul_comm]
        rw [hc, h1]
        by_cases huv : u = v
        · simp [huv]
        · simp [huv, sub_ne_zero.mpr (Ne.symm huv)]
      simp_rw [horth]
      have hdiag : (∑ u : ZMod (s + 1), ∑ v : ZMod (s + 1),
            f u * star (f v) * (if u = v then ((s + 1 : ℕ) : ℂ) else 0)) = ((s + 1 : ℕ) : ℂ) ^ 2 := by
        have hrow : ∀ u : ZMod (s + 1),
            (∑ v : ZMod (s + 1), f u * star (f v) * (if u = v then ((s + 1 : ℕ) : ℂ) else 0)) =
            ((s + 1 : ℕ) : ℂ) := fun u => by
          rw [Finset.sum_eq_single u (fun v _ hv => by simp [Ne.symm hv]) (fun h => absurd (Finset.mem_univ u) h)]
          have hf1 : f u * star (f u) = 1 := by dsimp only [f]; cases fSym ⟨u.val, u.val_lt⟩ <;> simp [boolSign]
          rw [ite_eq_left rfl, hf1, one_mul]
        simp_rw [hrow, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, sq]
      rw [hdiag, inv_mul_cancel₀ (pow_ne_zero 2 hs1_ne)]
    exact_mod_cast hsumC
  have hL1_le : ∑ r : ZMod (s + 1), ‖c r‖ ≤ Real.sqrt ((s : ℝ) + 1) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod (s + 1))) (fun _ => (1 : ℝ)) (fun r => ‖c r‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one,
      hparseval, Nat.cast_add, Nat.cast_one] at hcs
    exact Real.le_sqrt_of_sq_le hcs
  have hM_abs : ∀ x, |T x| = T x * (boolSign (fSym (cnt x)) : ℝ) := fun x => by
    have h1 := abs_of_nonneg (hagree x)
    have hsb : |(boolSign (fSym (cnt x)) : ℝ)| = 1 := by cases fSym (cnt x) <;> simp [boolSign]
    rw [abs_mul, hsb, mul_one] at h1; exact h1
  have hsum_eq : (((Fintype.card (∀ j : Fin (d + 1), X j) : ℝ)⁻¹ * ∑ x, |T x| : ℝ) : ℂ) =
      ∑ r : ZMod (s + 1), c r *
        (((Fintype.card (∀ j : Fin (d + 1), X j) : ℝ)⁻¹ : ℂ) *
          ∑ x, (T x : ℂ) * ∏ j : Fin (d + 1),
            ∏ k ∈ Finset.univ.filter (fun k : Fin s => B.miss k = j),
              (ZMod.stdAddChar (r * ((if B.φ k x then (1 : ℕ) else 0 : ℕ) : ZMod (s + 1))) : ℂ)) := by
    rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum]
    have hpt : ∀ x, (T x : ℂ) * (boolSign (fSym (cnt x)) : ℂ) =
        ∑ r : ZMod (s + 1), c r *
          ((T x : ℂ) * ∏ j : Fin (d + 1),
            ∏ k ∈ Finset.univ.filter (fun k : Fin s => B.miss k = j),
              (ZMod.stdAddChar (r * ((if B.φ k x then (1 : ℕ) else 0 : ℕ) : ZMod (s + 1))) : ℂ)) := fun x => by
      have hf_at : (boolSign (fSym (cnt x)) : ℂ) = f (((cnt x).val : ZMod (s + 1))) := by
        dsimp only [f]; congr 3; ext; exact (ZMod.val_natCast_of_lt (cnt x).isLt).symm
      rw [hf_at, hfinv, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
      have hch : (ZMod.stdAddChar (r * (((cnt x).val : ZMod (s + 1)))) : ℂ) =
          ∏ j : Fin (d + 1), ∏ k ∈ Finset.univ.filter (fun k : Fin s => B.miss k = j),
            (ZMod.stdAddChar (r * ((if B.φ k x then (1 : ℕ) else 0 : ℕ) : ZMod (s + 1))) : ℂ) := by
        dsimp only [cnt]
        rw [Nat.cast_sum, Finset.mul_sum, local_stdAddChar_sum, ← Finset.prod_fiberwise Finset.univ B.miss]
      rw [hch]; ring
    simp_rw [hM_abs, Complex.ofReal_mul, Complex.ofReal_intCast, hpt]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by rw [← Finset.mul_sum]; ring
  have hnn : 0 ≤ (Fintype.card (∀ j : Fin (d + 1), X j) : ℝ)⁻¹ * ∑ x, |T x| :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hnorm := congrArg norm hsum_eq
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn] at hnorm; rw [hnorm]
  calc ‖∑ r : ZMod (s + 1), _‖
      ≤ ∑ r : ZMod (s + 1), ‖c r‖ * boxDNorm (fun x => (T x : ℂ)) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => by
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact boxD_cylinder_corr_le (fun x => (T x : ℂ))
            (fun j x => ∏ k ∈ Finset.univ.filter (fun k : Fin s => B.miss k = j),
              (ZMod.stdAddChar (r * ((if B.φ k x then (1 : ℕ) else 0 : ℕ) : ZMod (s + 1))) : ℂ))
            (fun j x y hxy => Finset.prod_congr rfl fun k hk => by
              have hmiss : B.miss k = j := (Finset.mem_filter.mp hk).2
              rw [B.hcyl k x y (fun m hm => hxy m (hmiss ▸ hm))])
            (fun j x => by
              rw [norm_prod]
              exact local_prod_le_one_of_nonneg _ _ (fun _ _ => norm_nonneg _)
                (fun k _ => le_of_eq (local_norm_stdAddChar_eq_one _))))
    _ = (∑ r : ZMod (s + 1), ‖c r‖) * boxDNorm (fun x => (T x : ℂ)) := (Finset.sum_mul _ _ _).symm
    _ ≤ Real.sqrt ((s : ℝ) + 1) * boxDNorm (fun x => (T x : ℂ)) :=
        mul_le_mul_of_nonneg_right hL1_le (boxDNorm_nonneg _)

theorem boxDNormPow_real_eq_cube_avg : ∀ {d : ℕ} {X : Fin (d + 1) → Type*}
    [∀ j, Fintype (X j)] (T : (∀ j : Fin (d + 1), X j) → ℝ),
    boxDNormPow (fun x => (T x : ℂ)) =
      (∏ j : Fin d, ((Fintype.card (X j.castSucc) : ℝ) ^ 2)⁻¹) *
        ∑ u0 : ∀ j : Fin d, X j.castSucc,
        ∑ u1 : ∀ j : Fin d, X j.castSucc,
          ((Fintype.card (X (Fin.last d)) : ℝ)⁻¹ *
            ∑ z : X (Fin.last d),
              ∏ ε : Fin d → Bool,
                T (Fin.snoc (fun j : Fin d => if ε j then u1 j else u0 j) z)) ^ 2
  | 0, X, _, T => by
      simp only [boxDNormPow, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
        Fintype.sum_unique, Fintype.prod_unique]
      have hcast : (((Fintype.card (X 0) : ℝ)⁻¹ : ℂ) *
            ∑ x₀ : X 0, (T (fun j => Fin.cases x₀ (fun k => k.elim0) j) : ℂ)) =
          (((Fintype.card (X 0) : ℝ)⁻¹ * ∑ x₀ : X 0, T (Fin.snoc (α := X) (fun i : Fin 0 => i.elim0) x₀) : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum]
        congr 1; refine Finset.sum_congr rfl fun x₀ _ => ?_
        congr 2; funext j; refine Fin.cases ?_ (fun k => k.elim0) j
        change x₀ = Fin.snoc (α := X) (fun i : Fin 0 => i.elim0) x₀ (Fin.last 0); rw [Fin.snoc_last]
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, sq_abs]; rfl
  | d + 1, X, _, T => by
      let X' : Fin (d + 1) → Type _ := fun j => X j.succ
      have hrec : boxDNormPow (d := d + 1) (X := X) (fun x => (T x : ℂ)) =
          ((Fintype.card (X 0) : ℝ) ^ 2)⁻¹ *
            ∑ x₀ : X 0, ∑ y₀ : X 0,
              boxDNormPow (d := d) (X := X')
                (fun x' => ((T (Fin.cons x₀ x') * T (Fin.cons y₀ x') : ℝ) : ℂ)) := by
        conv_lhs => unfold boxDNormPow
        congr 1; refine Finset.sum_congr rfl fun x₀ _ => Finset.sum_congr rfl fun y₀ _ => ?_
        congr 1; funext x'; simp [Complex.ofReal_mul]
      rw [hrec]; simp_rw [boxDNormPow_real_eq_cube_avg (d := d) (X := X')]
      let castF : ∀ j : Fin d, X' j.castSucc ≃ X j.succ.castSucc := fun j =>
        Equiv.cast (congrArg X (Fin.succ_castSucc j).symm)
      let eU : (X 0 × (∀ j : Fin d, X' j.castSucc)) ≃ (∀ j : Fin (d + 1), X j.castSucc) :=
        { toFun := fun p j => Fin.cases (motive := fun j : Fin (d + 1) => X j.castSucc) p.1 (fun k => castF k (p.2 k)) j
          invFun := fun u => (u 0, fun j => (castF j).symm (u j.succ))
          left_inv := fun ⟨a, b⟩ => Prod.ext rfl (funext fun j => (castF j).symm_apply_apply (b j))
          right_inv := fun u => funext fun j =>
            Fin.cases rfl (fun k => (castF k).apply_symm_apply (u k.succ)) j }
      rw [Fin.prod_univ_succ]
      have hprod_eq : (∏ j : Fin d, ((Fintype.card (X' j.castSucc) : ℝ) ^ 2)⁻¹) =
          ∏ j : Fin d, ((Fintype.card (X j.succ.castSucc) : ℝ) ^ 2)⁻¹ :=
        Finset.prod_congr rfl fun j _ => by rw [Fintype.card_congr (castF j)]
      have hsums :
          (∑ x₀ : X 0, ∑ y₀ : X 0,
            (∏ j : Fin d, ((Fintype.card (X' j.castSucc) : ℝ) ^ 2)⁻¹) *
              ∑ u0' : ∀ j : Fin d, X' j.castSucc,
              ∑ u1' : ∀ j : Fin d, X' j.castSucc,
                ((Fintype.card (X' (Fin.last d)) : ℝ)⁻¹ *
                  ∑ z : X' (Fin.last d),
                    ∏ ε' : Fin d → Bool,
                      (T (Fin.cons x₀ (Fin.snoc (fun j => if ε' j then u1' j else u0' j) z)) *
                       T (Fin.cons y₀ (Fin.snoc (fun j => if ε' j then u1' j else u0' j) z)))) ^ 2) =
          (∏ j : Fin d, ((Fintype.card (X' j.castSucc) : ℝ) ^ 2)⁻¹) *
            ∑ u0 : ∀ j : Fin (d + 1), X j.castSucc,
            ∑ u1 : ∀ j : Fin (d + 1), X j.castSucc,
              ((Fintype.card (X (Fin.last (d + 1))) : ℝ)⁻¹ *
                ∑ z : X (Fin.last (d + 1)),
                  ∏ ε : Fin (d + 1) → Bool,
                    T (Fin.snoc (fun j : Fin (d + 1) => if ε j then u1 j else u0 j) z)) ^ 2 := by
        simp_rw [← Finset.mul_sum]; congr 1
        rw [← Equiv.sum_comp eU, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x₀ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u0' _ => ?_
        rw [← Equiv.sum_comp eU, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun y₀ _ => Finset.sum_congr rfl fun u1' _ => ?_
        congr 2; refine Finset.sum_congr rfl fun z _ => ?_
        let eB : (Bool × (Fin d → Bool)) ≃ (Fin (d + 1) → Bool) :=
          { toFun := fun p => Fin.cons p.1 p.2
            invFun := fun ε => (ε 0, fun j => ε j.succ)
            left_inv := fun ⟨b, ε'⟩ => by ext <;> simp
            right_inv := fun ε => by ext j; refine Fin.cases ?_ ?_ j <;> simp }
        rw [← Equiv.prod_comp eB, Fintype.prod_prod_type, Fintype.prod_bool, mul_comm, Finset.prod_mul_distrib]
        have hpt_eq : ∀ (b0 : Bool) (ε' : Fin d → Bool),
            Fin.cons (α := X) (if b0 then y₀ else x₀)
              (Fin.snoc (α := X') (fun j => if ε' j then u1' j else u0' j) z) =
            Fin.snoc (α := X)
              (fun j : Fin (d + 1) =>
                if eB (b0, ε') j then eU (y₀, u1') j else eU (x₀, u0') j) z := fun b0 ε' => by
          funext j
          refine Fin.cases ?_ (fun k => ?_) j
          · rw [Fin.cons_zero]
            change (if b0 = true then y₀ else x₀) =
              Fin.snoc (α := X) (fun j : Fin (d + 1) => if eB (b0, ε') j then eU (y₀, u1') j else eU (x₀, u0') j) z (0 : Fin (d + 1)).castSucc
            rw [Fin.snoc_castSucc]; dsimp only [eB, eU, Equiv.coe_fn_mk]; cases b0 <;> rfl
          · rw [Fin.cons_succ]; refine Fin.lastCases ?_ (fun i => ?_) k
            · rw [Fin.snoc_last]
              change z = Fin.snoc (α := X) (fun j : Fin (d + 1) => if eB (b0, ε') j then eU (y₀, u1') j else eU (x₀, u0') j) z (Fin.last (d + 1))
              rw [Fin.snoc_last]
            · rw [Fin.snoc_castSucc]
              have hsc : i.castSucc.succ = i.succ.castSucc := Fin.succ_castSucc i
              have hcast_eq : ∀ (a : X' i.castSucc) (b : X i.succ.castSucc),
                  castF i a = b →
                  Fin.snoc (α := X) (fun j : Fin (d + 1) =>
                    if eB (b0, ε') j then eU (y₀, u1') j else eU (x₀, u0') j) z i.succ.castSucc = b →
                  a = Fin.snoc (α := X) (fun j : Fin (d + 1) =>
                    if eB (b0, ε') j then eU (y₀, u1') j else eU (x₀, u0') j) z i.castSucc.succ := by
                intro a b hab hsn; cases hsc; simpa [castF] using hab.trans hsn.symm
              refine hcast_eq (if ε' i then u1' i else u0' i) (castF i (if ε' i then u1' i else u0' i)) rfl ?_
              rw [Fin.snoc_castSucc]; dsimp only [eB, eU, Equiv.coe_fn_mk]
              cases hε : ε' i <;> simp [hε] <;> rfl
        congr 1
        · refine Finset.prod_congr rfl fun ε' _ => ?_
          have := hpt_eq false ε'; simp only [Bool.false_eq_true, ↓reduceIte] at this; rw [this]
        · refine Finset.prod_congr rfl fun ε' _ => ?_
          have := hpt_eq true ε'; simp only [↓reduceIte] at this; rw [this]
      rw [hsums, hprod_eq, ← mul_assoc]; rfl

/-- Mixed-radix encoding `∀ j : Fin (d + 1), Fin (2 ^ (b j)) → ZMod p`. -/
def mixedRadixStride {d : ℕ} (b : Fin (d + 1) → ℕ) (j : Fin (d + 1)) : ℕ :=
  2 ^ (∑ i : Fin (d + 1), if j < i then b i else 0)

def mixedRadixNat {d : ℕ} (b : Fin (d + 1) → ℕ) (x : ∀ j : Fin (d + 1), Fin (2 ^ (b j))) : ℕ :=
  ∑ j : Fin (d + 1), (x j).val * mixedRadixStride b j

def mixedRadixX (p : ℕ) {d : ℕ} (b : Fin (d + 1) → ℕ) (x : ∀ j : Fin (d + 1), Fin (2 ^ (b j))) : ZMod p :=
  (mixedRadixNat b x : ZMod p)

theorem mixedRadixNat_lt_and_inj : ∀ {d : ℕ} (b : Fin (d + 1) → ℕ),
    (∀ x, mixedRadixNat b x < 2 ^ (∑ j : Fin (d + 1), b j)) ∧
    Function.Injective (mixedRadixNat b)
  | 0, b => by
      have h0 : ∀ x : ∀ j : Fin 1, Fin (2 ^ (b j)), mixedRadixNat b x = (x 0).val := fun x => by
        unfold mixedRadixNat mixedRadixStride; rw [Fin.sum_univ_one, Fin.sum_univ_one]
        simp only [lt_self_iff_false, ↓reduceIte, pow_zero, mul_one]
      exact ⟨fun x => by rw [h0 x, Fin.sum_univ_one]; exact (x 0).isLt,
        fun x y hxy => by rw [h0 x, h0 y] at hxy; funext j; refine Fin.cases (Fin.ext hxy) (fun k => k.elim0) j⟩
  | d + 1, b => by
      let b' : Fin (d + 1) → ℕ := fun j => b j.succ
      obtain ⟨hlt', hinj'⟩ := mixedRadixNat_lt_and_inj b'
      have hdecomp : ∀ x : ∀ j : Fin (d + 2), Fin (2 ^ (b j)),
          mixedRadixNat b x = (x 0).val * 2 ^ (∑ j : Fin (d + 1), b' j) + mixedRadixNat b' (fun j => x j.succ) := fun x => by
        unfold mixedRadixNat mixedRadixStride; rw [Fin.sum_univ_succ]; congr 1
        · congr 2; rw [Fin.sum_univ_succ]; simp [b', Fin.succ_pos]
        · refine Finset.sum_congr rfl fun j _ => ?_; congr 2; rw [Fin.sum_univ_succ]; simp [b', Fin.succ_lt_succ_iff]
      refine ⟨fun x => ?_, fun x y hxy => ?_⟩
      · have hsum_b : ∑ j : Fin (d + 2), b j = b 0 + ∑ j : Fin (d + 1), b' j := Fin.sum_univ_succ b
        rw [hdecomp x, hsum_b, pow_add]
        have h1 := hlt' (fun j => x j.succ)
        have h3 : ((x 0).val + 1) * 2 ^ (∑ j : Fin (d + 1), b' j) ≤ 2 ^ (b 0) * 2 ^ (∑ j : Fin (d + 1), b' j) :=
          Nat.mul_le_mul_right _ (x 0).isLt
        rw [add_mul, one_mul] at h3; omega
      · rw [hdecomp x, hdecomp y] at hxy
        set S : ℕ := 2 ^ (∑ j : Fin (d + 1), b' j)
        have hS_pos : 0 < S := Nat.two_pow_pos _
        have hx' := hlt' (fun j => x j.succ); have hy' := hlt' (fun j => y j.succ)
        have h0 : (x 0).val = (y 0).val := by
          have h1 : ((x 0).val * S + mixedRadixNat b' (fun j => x j.succ)) / S = (x 0).val := by
            rw [mul_comm (x 0).val S, Nat.mul_add_div hS_pos, Nat.div_eq_of_lt hx', add_zero]
          have h2 : ((y 0).val * S + mixedRadixNat b' (fun j => y j.succ)) / S = (y 0).val := by
            rw [mul_comm (y 0).val S, Nat.mul_add_div hS_pos, Nat.div_eq_of_lt hy', add_zero]
          rw [← h1, ← h2, hxy]
        have hrest : mixedRadixNat b' (fun j => x j.succ) = mixedRadixNat b' (fun j => y j.succ) := by
          rw [h0] at hxy; omega
        have hs := hinj' hrest
        funext j; refine Fin.cases (Fin.ext h0) (fun k => congrFun hs k) j

/-- Polymorphic bijection identity: `mixedRadixX p b` and `boxX p a₁ a₂` sum any function `f : ZMod p → ℝ`
over the EXACT same interval `{0, ..., 2^(a₁ + a₂) - 1}` when `∑ j, b j = a₁ + a₂`! -/
private lemma mixedRadix_sum_eq_boxX_sum {p d a₁ a₂ : ℕ}
    (b : Fin (d + 1) → ℕ) (hsum : ∑ j : Fin (d + 1), b j = a₁ + a₂) (f : ZMod p → ℝ) :
    (∑ x : ∀ j : Fin (d + 1), Fin (2 ^ (b j)), f (mixedRadixX p b x)) =
      ∑ u : Fin (2 ^ a₁), ∑ v : Fin (2 ^ a₂), f (boxX p a₁ a₂ u v) := by
  obtain ⟨hlt, hinj⟩ := mixedRadixNat_lt_and_inj b
  have hcard_mr : Fintype.card (∀ j : Fin (d + 1), Fin (2 ^ (b j))) = 2 ^ (a₁ + a₂) := by
    rw [Fintype.card_pi]; simp only [Fintype.card_fin, Finset.prod_pow_eq_pow_sum, hsum]
  have himg_mr : Finset.univ.image (mixedRadixNat b) = Finset.range (2 ^ (a₁ + a₂)) := by
    refine Finset.eq_of_subset_of_card_le (fun m hm => ?_) ?_
    · rcases Finset.mem_image.mp hm with ⟨x, _, rfl⟩
      exact Finset.mem_range.mpr (hsum ▸ hlt x)
    · rw [Finset.card_range, Finset.card_image_of_injective _ hinj, Finset.card_univ, hcard_mr]
  have hmr_eq : (∑ x : ∀ j : Fin (d + 1), Fin (2 ^ (b j)), f (mixedRadixX p b x)) =
      ∑ m ∈ Finset.range (2 ^ (a₁ + a₂)), f (m : ZMod p) := by
    rw [← himg_mr, Finset.sum_image (fun x _ y _ h => hinj h)]; rfl
  let enc : Fin (2 ^ a₁) × Fin (2 ^ a₂) → ℕ := fun uv => uv.1.val + uv.2.val * 2 ^ a₁
  have henc_lt : ∀ uv, enc uv < 2 ^ (a₁ + a₂) := fun ⟨u, v⟩ => by
    dsimp only [enc]
    have h1 : u.val + v.val * 2 ^ a₁ < (v.val + 1) * 2 ^ a₁ := by nlinarith [u.isLt]
    have h2 : (v.val + 1) * 2 ^ a₁ ≤ 2 ^ a₂ * 2 ^ a₁ := Nat.mul_le_mul_right _ v.isLt
    have h3 : 2 ^ a₂ * 2 ^ a₁ = 2 ^ (a₁ + a₂) := by rw [mul_comm, pow_add]
    omega
  have henc_inj : Function.Injective enc := fun ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ heq => by
    dsimp only [enc] at heq
    have h2a : 0 < 2 ^ a₁ := Nat.two_pow_pos a₁
    have hv : v₁.val = v₂.val := by
      have h1 : (u₁.val + v₁.val * 2 ^ a₁) / 2 ^ a₁ = v₁.val := by
        rw [Nat.add_mul_div_right _ _ h2a, Nat.div_eq_of_lt u₁.isLt, zero_add]
      have h2 : (u₂.val + v₂.val * 2 ^ a₁) / 2 ^ a₁ = v₂.val := by
        rw [Nat.add_mul_div_right _ _ h2a, Nat.div_eq_of_lt u₂.isLt, zero_add]
      rw [← h1, ← h2, heq]
    have hu : u₁.val = u₂.val := by rw [hv] at heq; omega
    exact Prod.ext (Fin.ext hu) (Fin.ext hv)
  have himg_box : Finset.univ.image enc = Finset.range (2 ^ (a₁ + a₂)) := by
    refine Finset.eq_of_subset_of_card_le (fun m hm => ?_) ?_
    · rcases Finset.mem_image.mp hm with ⟨uv, _, rfl⟩; exact Finset.mem_range.mpr (henc_lt uv)
    · rw [Finset.card_range, Finset.card_image_of_injective _ henc_inj, Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, pow_add]
  have hbox_eq : (∑ u : Fin (2 ^ a₁), ∑ v : Fin (2 ^ a₂), f (boxX p a₁ a₂ u v)) =
      ∑ m ∈ Finset.range (2 ^ (a₁ + a₂)), f (m : ZMod p) := by
    rw [← himg_box, Finset.sum_image (fun x _ y _ h => henc_inj h), Fintype.sum_prod_type]; rfl
  exact hmr_eq.trans hbox_eq.symm

theorem mixedRadixD_shifts_distinct {p d : ℕ} [Fact p.Prime]
    (b : Fin (d + 1) → ℕ) (hbound : 2 ^ (∑ j : Fin (d + 1), b j) < p)
    (u0 u1 : ∀ j : Fin d, Fin (2 ^ (b j.castSucc))) (hne : ∀ j : Fin d, u0 j ≠ u1 j) :
    Function.Injective (fun ε : Fin d → Bool =>
      mixedRadixX p b (Fin.snoc (fun j : Fin d => if ε j then u1 j else u0 j) ⟨0, Nat.two_pow_pos _⟩)) := by
  obtain ⟨hlt, hinj⟩ := mixedRadixNat_lt_and_inj b
  intro ε₁ ε₂ heq
  have hval := congrArg ZMod.val heq
  unfold mixedRadixX at hval
  rw [ZMod.val_natCast_of_lt ((hlt _).trans hbound), ZMod.val_natCast_of_lt ((hlt _).trans hbound)] at hval
  have hsnoc := hinj hval
  ext j; have hj := congrFun hsnoc j.castSucc; simp only [Fin.snoc_castSucc] at hj
  cases h1 : ε₁ j <;> cases h2 : ε₂ j <;> simp [h1, h2] at hj ⊢
  · exact absurd hj (hne j)
  · exact absurd hj.symm (hne j)

theorem mixedRadixD_boxDNormPow_le {p d : ℕ} [Fact p.Prime]
    (b : Fin (d + 1) → ℕ) (hbound : 2 ^ (∑ j : Fin (d + 1), b j) < p)
    (g : ZMod p → ℝ) (hg1 : ∀ x, |g x| ≤ 1)
    {C_corr : ℝ}
    (hcorr : ∀ s : (Fin d → Bool) → ZMod p, Function.Injective s →
      |∑ z : Fin (2 ^ (b (Fin.last d))), ∏ ε : Fin d → Bool, g ((z.val : ZMod p) + s ε)| ≤ C_corr) :
    boxDNormPow (d := d) (X := fun j => Fin (2 ^ (b j))) (fun x => (g (mixedRadixX p b x) : ℂ)) ≤
      (∑ j : Fin d, ((2 ^ (b j.castSucc) : ℕ) : ℝ)⁻¹) +
      (C_corr / ((2 ^ (b (Fin.last d)) : ℕ) : ℝ)) ^ 2 := by
  let X : Fin (d + 1) → Type := fun j => Fin (2 ^ (b j))
  have hsnoc_add : ∀ (u : ∀ j : Fin d, X j.castSucc) (z : X (Fin.last d)),
      mixedRadixX p b (Fin.snoc u z) =
        (z.val : ZMod p) + mixedRadixX p b (Fin.snoc u ⟨0, Nat.two_pow_pos _⟩) := fun u z => by
    have hstr : mixedRadixStride b (Fin.last d) = 1 := by
      unfold mixedRadixStride
      rw [Finset.sum_eq_zero fun i _ => ite_eq_right (not_lt_of_ge (Fin.le_last i)), pow_zero]
    unfold mixedRadixX mixedRadixNat
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, hstr]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_one, add_zero]; push_cast; ring
  rw [boxDNormPow_real_eq_cube_avg (d := d) (X := X) (fun x => g (mixedRadixX p b x))]
  simp only [X, Fintype.card_fin]
  set avg : (∀ j : Fin d, Fin (2 ^ (b j.castSucc))) → (∀ j : Fin d, Fin (2 ^ (b j.castSucc))) → ℝ :=
    fun u0 u1 => ((2 ^ (b (Fin.last d)) : ℕ) : ℝ)⁻¹ *
      ∑ z : Fin (2 ^ (b (Fin.last d))),
        ∏ ε : Fin d → Bool, g (mixedRadixX p b (Fin.snoc (fun j => if ε j then u1 j else u0 j) z))
  have havg_le1 : ∀ u0 u1, (avg u0 u1) ^ 2 ≤ 1 := fun u0 u1 => by
    have hZ_pos : (0 : ℝ) < ((2 ^ (b (Fin.last d)) : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.two_pow_pos _)
    have habs : |avg u0 u1| ≤ 1 := by
      dsimp only [avg]; rw [abs_mul, abs_inv, abs_of_pos hZ_pos]
      have hs : |∑ z : Fin (2 ^ (b (Fin.last d))),
          ∏ ε : Fin d → Bool, g (mixedRadixX p b (Fin.snoc (fun j => if ε j then u1 j else u0 j) z))| ≤
          ((2 ^ (b (Fin.last d)) : ℕ) : ℝ) := by
        calc _ ≤ ∑ z : Fin (2 ^ (b (Fin.last d))),
                |∏ ε : Fin d → Bool, g (mixedRadixX p b (Fin.snoc (fun j => if ε j then u1 j else u0 j) z))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _z : Fin (2 ^ (b (Fin.last d))), (1 : ℝ) := Finset.sum_le_sum fun z _ => by
                rw [Finset.abs_prod]
                exact local_prod_le_one_of_nonneg _ _ (fun _ _ => abs_nonneg _) (fun _ _ => hg1 _)
          _ = ((2 ^ (b (Fin.last d)) : ℕ) : ℝ) := by simp
      exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans (by rw [inv_mul_cancel₀ hZ_pos.ne'])
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg (avg u0 u1)) habs 2
  have havg_nd : ∀ u0 u1, (∀ j, u0 j ≠ u1 j) →
      (avg u0 u1) ^ 2 ≤ (C_corr / ((2 ^ (b (Fin.last d)) : ℕ) : ℝ)) ^ 2 := fun u0 u1 hne => by
    have hZ_pos : (0 : ℝ) < ((2 ^ (b (Fin.last d)) : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.two_pow_pos _)
    let s : (Fin d → Bool) → ZMod p := fun ε =>
      mixedRadixX p b (Fin.snoc (fun j => if ε j then u1 j else u0 j) ⟨0, Nat.two_pow_pos _⟩)
    have hs_inj := mixedRadixD_shifts_distinct b hbound u0 u1 hne
    have habs : |avg u0 u1| ≤ C_corr / ((2 ^ (b (Fin.last d)) : ℕ) : ℝ) := by
      dsimp only [avg]; rw [abs_mul, abs_inv, abs_of_pos hZ_pos, div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hsum_eq : (∑ z : Fin (2 ^ (b (Fin.last d))),
            ∏ ε : Fin d → Bool, g (mixedRadixX p b (Fin.snoc (fun j => if ε j then u1 j else u0 j) z))) =
          ∑ z : Fin (2 ^ (b (Fin.last d))), ∏ ε : Fin d → Bool, g ((z.val : ZMod p) + s ε) :=
        Finset.sum_congr rfl fun z _ => Finset.prod_congr rfl fun ε _ => by dsimp only [s]; rw [hsnoc_add]
      rw [hsum_eq]; exact hcorr s hs_inj
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (avg u0 u1)) habs 2
  have hpt : ∀ u0 u1, (avg u0 u1) ^ 2 ≤
      (∑ j : Fin d, if u0 j = u1 j then (1 : ℝ) else 0) + (C_corr / ((2 ^ (b (Fin.last d)) : ℕ) : ℝ)) ^ 2 := fun u0 u1 => by
    by_cases hne : ∀ j : Fin d, u0 j ≠ u1 j
    · have hnn : 0 ≤ ∑ j : Fin d, if u0 j = u1 j then (1 : ℝ) else 0 :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      linarith [havg_nd u0 u1 hne]
    · push Not at hne; obtain ⟨j₀, hj₀⟩ := hne
      have hge1 : (1 : ℝ) ≤ ∑ j : Fin d, if u0 j = u1 j then (1 : ℝ) else 0 := by
        calc (1 : ℝ) = if u0 j₀ = u1 j₀ then (1 : ℝ) else 0 := by simp [hj₀]
          _ ≤ ∑ j : Fin d, if u0 j = u1 j then (1 : ℝ) else 0 :=
              Finset.single_le_sum (f := fun j : Fin d => if u0 j = u1 j then (1 : ℝ) else 0)
                (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ j₀)
      linarith [havg_le1 u0 u1, sq_nonneg (C_corr / ((2 ^ (b (Fin.last d)) : ℕ) : ℝ))]
  let P_inv : ℝ := ∏ j : Fin d, ((2 ^ (b j.castSucc) : ℕ) : ℝ) ^ 2
  have hP_pos : 0 < P_inv := Finset.prod_pos fun j _ => by positivity
  have hprod_inv : (∏ j : Fin d, (((2 ^ (b j.castSucc) : ℕ) : ℝ) ^ 2)⁻¹) = P_inv⁻¹ := by
    dsimp only [P_inv]; rw [Finset.prod_inv_distrib]
  have hcard_u : ((Fintype.card (∀ j : Fin d, Fin (2 ^ (b j.castSucc))) : ℕ) : ℝ) ^ 2 = P_inv := by
    rw [Fintype.card_pi]; dsimp only [P_inv]; simp only [Fintype.card_fin, Nat.cast_prod, Finset.prod_pow]
  have hdiag_avg : ∀ j₀ : Fin d,
      P_inv⁻¹ * ∑ u0 : ∀ j : Fin d, Fin (2 ^ (b j.castSucc)),
        ∑ u1 : ∀ j : Fin d, Fin (2 ^ (b j.castSucc)),
          (if u0 j₀ = u1 j₀ then (1 : ℝ) else 0) =
      ((2 ^ (b j₀.castSucc) : ℕ) : ℝ)⁻¹ := fun j₀ => by
    have hcount : (∑ u0 : ∀ j : Fin d, Fin (2 ^ (b j.castSucc)),
        ∑ u1 : ∀ j : Fin d, Fin (2 ^ (b j.castSucc)),
          (if u0 j₀ = u1 j₀ then (1 : ℝ) else 0)) =
        (((Fintype.card (∀ j : Fin d, Fin (2 ^ (b j.castSucc))) : ℕ) : ℝ) ^ 2) /
          ((2 ^ (b j₀.castSucc) : ℕ) : ℝ) := by
      have hrow : ∀ u0 : ∀ j : Fin d, Fin (2 ^ (b j.castSucc)),
          (∑ u1 : ∀ j : Fin d, Fin (2 ^ (b j.castSucc)), if u0 j₀ = u1 j₀ then (1 : ℝ) else 0) =
          ((Fintype.card (∀ j : Fin d, Fin (2 ^ (b j.castSucc))) : ℕ) : ℝ) /
            ((2 ^ (b j₀.castSucc) : ℕ) : ℝ) := fun u0 => by
        rw [Finset.sum_boole]
        let S := Finset.univ.filter fun u1 : ∀ j : Fin d, Fin (2 ^ (b j.castSucc)) => u0 j₀ = u1 j₀
        have hScard : S.card * 2 ^ (b j₀.castSucc) = Fintype.card (∀ j : Fin d, Fin (2 ^ (b j.castSucc))) := by
          let e : (S × Fin (2 ^ (b j₀.castSucc))) ≃ (∀ j : Fin d, Fin (2 ^ (b j.castSucc))) :=
            { toFun := fun p => Function.update p.1.1 j₀ p.2
              invFun := fun u => (⟨Function.update u j₀ (u0 j₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩, u j₀)
              left_inv := fun ⟨⟨u, hu⟩, v⟩ => by
                have hu0 : u0 j₀ = u j₀ := (Finset.mem_filter.mp hu).2
                refine Prod.ext (Subtype.ext (funext fun j => ?_)) (by simp)
                by_cases hj : j = j₀
                · subst hj; simp [hu0]
                · simp [hj]
              right_inv := fun u => funext fun j => by by_cases hj : j = j₀ <;> simp [hj] }
          have h := Fintype.card_congr e; rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at h; exact h
        have hpos : (0 : ℝ) < ((2 ^ (b j₀.castSucc) : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.two_pow_pos _)
        rw [eq_div_iff hpos.ne']; exact_mod_cast hScard
      simp_rw [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    rw [hcount, hcard_u, div_eq_mul_inv, inv_mul_cancel_left₀ hP_pos.ne']
  rw [hprod_inv]
  calc P_inv⁻¹ * ∑ u0, ∑ u1, (avg u0 u1) ^ 2
      ≤ P_inv⁻¹ * ∑ u0, ∑ u1,
          ((∑ j : Fin d, if u0 j = u1 j then (1 : ℝ) else 0) + (C_corr / ((2 ^ (b (Fin.last d)) : ℕ) : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u0 _ => Finset.sum_le_sum fun u1 _ => hpt u0 u1) (by positivity)
    _ = (∑ j : Fin d, P_inv⁻¹ * ∑ u0 : ∀ j : Fin d, Fin (2 ^ (b j.castSucc)),
            ∑ u1 : ∀ j : Fin d, Fin (2 ^ (b j.castSucc)), if u0 j = u1 j then (1 : ℝ) else 0) +
        (C_corr / ((2 ^ (b (Fin.last d)) : ℕ) : ℝ)) ^ 2 := by
        let U := ∀ j : Fin d, Fin (2 ^ (b j.castSucc))
        let c : ℝ := (C_corr / ((2 ^ (b (Fin.last d)) : ℕ) : ℝ)) ^ 2
        have hsplit : (∑ u0 : U, ∑ u1 : U, ((∑ j : Fin d, if u0 j = u1 j then (1 : ℝ) else 0) + c)) =
            (∑ j : Fin d, ∑ u0 : U, ∑ u1 : U, if u0 j = u1 j then (1 : ℝ) else 0) +
              ((Fintype.card U : ℕ) : ℝ) ^ 2 * c := by
          have h1 : ∀ u0 : U, (∑ u1 : U, ((∑ j : Fin d, if u0 j = u1 j then (1 : ℝ) else 0) + c)) =
              (∑ u1 : U, ∑ j : Fin d, if u0 j = u1 j then (1 : ℝ) else 0) + ((Fintype.card U : ℕ) : ℝ) * c := fun u0 => by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp_rw [h1]; rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          congr 1
          · calc (∑ u0 : U, ∑ u1 : U, ∑ j : Fin d, if u0 j = u1 j then (1 : ℝ) else 0)
                = ∑ u0 : U, ∑ j : Fin d, ∑ u1 : U, if u0 j = u1 j then (1 : ℝ) else 0 := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ j : Fin d, ∑ u0 : U, ∑ u1 : U, if u0 j = u1 j then (1 : ℝ) else 0 := Finset.sum_comm
          · ring
        change P_inv⁻¹ * (∑ u0 : U, ∑ u1 : U, ((∑ j : Fin d, if u0 j = u1 j then (1 : ℝ) else 0) + c)) = _
        rw [hsplit, mul_add, Finset.mul_sum, hcard_u, inv_mul_cancel_left₀ hP_pos.ne']
    _ = (∑ j : Fin d, ((2 ^ (b j.castSucc) : ℕ) : ℝ)⁻¹) +
        (C_corr / ((2 ^ (b (Fin.last d)) : ℕ) : ℝ)) ^ 2 := by simp_rw [hdiag_avg]

/-- `[ADVANCE]` Exact 16-lift 4-shift correlation bound for paired-sine `T_E` (`‖T_E‖_A = 1`, zero log factors!):
`‖∑ x, e_p(ξ x) ∏_{i : Fin 4} pairedSineVal E (x + s i)‖ ≤ (13 / 2) * √p`! -/
theorem complete_4shift_pairedSine_corr_le {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (E : PrimeWeierstrassFixedGen p n) (h4 : HasLangSheaf4ShiftBound E)
    (s : Fin 4 → ZMod p) (hs : Function.Injective s) (ξ : ZMod p) :
    ‖∑ x : ZMod p, (ZMod.stdAddChar (ξ * x) : ℂ) * ∏ i : Fin 4, (pairedSineVal E (x + s i) : ℂ)‖ ≤
      (13 / 2 : ℝ) * Real.sqrt (p : ℝ) := by
  have hp3 : 3 ≤ p := by have := E.hp5; omega
  let boxK : Finset (Fin 4 → ℕ) := Fintype.piFinset fun _ => Finset.Icc 1 (n - 1)
  have h16lift : 16 * ∑ x : ZMod p, (ZMod.stdAddChar (ξ * x) : ℂ) * ∏ i : Fin 4, (pairedSineVal E (x + s i) : ℂ) =
      ∑ k ∈ boxK,
        if ∀ i, E.ptX (k i) - s i = E.ptX (k 0) - s 0 then
          (ZMod.stdAddChar (ξ * (E.ptX (k 0) - s 0)) : ℂ) *
          ∏ i : Fin 4, ((sineMask n (k i : ZMod n) * sineMask p (E.ptY (k i)) : ℝ) : ℂ)
        else 0 := by
    have hfib : ∀ x : ZMod p,
        16 * ((ZMod.stdAddChar (ξ * x) : ℂ) * ∏ i : Fin 4, (pairedSineVal E (x + s i) : ℂ)) =
        ∑ k ∈ boxK.filter (fun k => ∀ i, E.ptX (k i) = x + s i),
          (ZMod.stdAddChar (ξ * x) : ℂ) *
          ∏ i : Fin 4, ((sineMask n (k i : ZMod n) * sineMask p (E.ptY (k i)) : ℝ) : ℂ) := fun x => by
      have hset : boxK.filter (fun k => ∀ i, E.ptX (k i) = x + s i) =
          Fintype.piFinset fun i => (Finset.Icc 1 (n - 1)).filter (fun t => E.ptX t = x + s i) := by
        ext k; simp [boxK, Fintype.mem_piFinset, Finset.mem_filter, forall_and]
      rw [hset, ← Finset.mul_sum]
      have hps : (∑ k ∈ Fintype.piFinset (fun i : Fin 4 => (Finset.Icc 1 (n - 1)).filter (fun t => E.ptX t = x + s i)),
            ∏ i : Fin 4, ((sineMask n (k i : ZMod n) * sineMask p (E.ptY (k i)) : ℝ) : ℂ)) =
          ∏ i : Fin 4, ∑ t ∈ (Finset.Icc 1 (n - 1)).filter (fun t => E.ptX t = x + s i),
            ((sineMask n (t : ZMod n) * sineMask p (E.ptY t) : ℝ) : ℂ) :=
        (Finset.prod_univ_sum (t := fun i : Fin 4 => (Finset.Icc 1 (n - 1)).filter (fun t => E.ptX t = x + s i))
          (f := fun _ t => ((sineMask n (t : ZMod n) * sineMask p (E.ptY t) : ℝ) : ℂ))).symm
      rw [hps]
      have hfac : ∀ i : Fin 4,
          (∑ t ∈ (Finset.Icc 1 (n - 1)).filter (fun t => E.ptX t = x + s i),
            ((sineMask n (t : ZMod n) * sineMask p (E.ptY t) : ℝ) : ℂ)) =
          2 * (pairedSineVal E (x + s i) : ℂ) := fun i => by
        rw [ptX_preimage_eq_pair E (x + s i)]
        by_cases hv : E.isValidX (x + s i)
        · simp only [hv, ↓reduceIte]
          obtain ⟨hne, hval⟩ := pairedSine_two_lifts_exact E 0 hv
          rw [Finset.sum_pair hne, (hval _ (by simp)).1, (hval _ (by simp)).1]; ring
        · simp [pairedSineVal, hv]
      simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring
    rw [Finset.mul_sum]
    calc ∑ x : ZMod p, 16 * ((ZMod.stdAddChar (ξ * x) : ℂ) * ∏ i : Fin 4, (pairedSineVal E (x + s i) : ℂ))
        = ∑ x : ZMod p, ∑ k ∈ boxK.filter (fun k => ∀ i, E.ptX (k i) = x + s i),
            (ZMod.stdAddChar (ξ * x) : ℂ) *
            ∏ i : Fin 4, ((sineMask n (k i : ZMod n) * sineMask p (E.ptY (k i)) : ℝ) : ℂ) :=
          Finset.sum_congr rfl fun x _ => hfib x
      _ = ∑ x : ZMod p, ∑ k ∈ boxK,
            if ∀ i, E.ptX (k i) = x + s i then
              (ZMod.stdAddChar (ξ * x) : ℂ) *
              ∏ i : Fin 4, ((sineMask n (k i : ZMod n) * sineMask p (E.ptY (k i)) : ℝ) : ℂ)
            else 0 := Finset.sum_congr rfl fun x _ => Finset.sum_filter _ _
      _ = ∑ k ∈ boxK, ∑ x : ZMod p,
            if ∀ i, E.ptX (k i) = x + s i then
              (ZMod.stdAddChar (ξ * x) : ℂ) *
              ∏ i : Fin 4, ((sineMask n (k i : ZMod n) * sineMask p (E.ptY (k i)) : ℝ) : ℂ)
            else 0 := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun k _ => by
          by_cases hcond : ∀ i, E.ptX (k i) - s i = E.ptX (k 0) - s 0
          · rw [ite_eq_left hcond, Finset.sum_eq_single (E.ptX (k 0) - s 0)]
            · exact ite_eq_left fun i => by rw [← hcond i, sub_add_cancel]
            · intro x _ hne
              exact ite_eq_right fun hall => hne (eq_sub_of_add_eq (hall 0).symm)
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [ite_eq_right hcond]
            refine Finset.sum_eq_zero fun x _ => ite_eq_right fun hall => hcond fun i => ?_
            rw [hall i, hall 0]; ring
  let sgn : Bool → ℂ := fun b => if b then Complex.I / 2 else -(Complex.I / 2)
  let w : Bool × Bool → ℂ := fun b => sgn b.1 * sgn b.2
  let α : Bool × Bool → ZMod n := fun b => if b.1 then halfFreq n else -(halfFreq n)
  let η : Bool × Bool → ZMod p := fun b => if b.2 then halfFreq p else -(halfFreq p)
  have hfreq1 : ∀ t : ℕ,
      ((sineMask n (t : ZMod n) * sineMask p (E.ptY t) : ℝ) : ℂ) =
      ∑ b : Bool × Bool, w b * (ZMod.stdAddChar (η b * E.ptY t) : ℂ) * (ZMod.stdAddChar (α b * (t : ZMod n)) : ℂ) := fun t => by
    rw [Complex.ofReal_mul, sineMask_eq_exp (t : ZMod n), sineMask_eq_exp (E.ptY t)]
    dsimp only [w, sgn, α, η]; rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]; ring
  have hprod4 : ∀ k : Fin 4 → ℕ,
      (∏ i : Fin 4, ((sineMask n (k i : ZMod n) * sineMask p (E.ptY (k i)) : ℝ) : ℂ)) =
      ∑ b : Fin 4 → Bool × Bool, (∏ i : Fin 4, w (b i)) *
        (ZMod.stdAddChar (∑ i : Fin 4, η (b i) * E.ptY (k i)) : ℂ) *
        (ZMod.stdAddChar (∑ i : Fin 4, α (b i) * (k i : ZMod n)) : ℂ) := fun k => by
    simp_rw [hfreq1]; rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [local_stdAddChar_sum, local_stdAddChar_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  have hswap : (∑ k ∈ boxK,
        if ∀ i, E.ptX (k i) - s i = E.ptX (k 0) - s 0 then
          (ZMod.stdAddChar (ξ * (E.ptX (k 0) - s 0)) : ℂ) *
          ∏ i : Fin 4, ((sineMask n (k i : ZMod n) * sineMask p (E.ptY (k i)) : ℝ) : ℂ)
        else 0) =
      ∑ b : Fin 4 → Bool × Bool, (∏ i : Fin 4, w (b i)) *
        ∑ k ∈ boxK,
          if ∀ i, E.ptX (k i) - s i = E.ptX (k 0) - s 0 then
            (ZMod.stdAddChar (ξ * (E.ptX (k 0) - s 0) + ∑ i : Fin 4, η (b i) * E.ptY (k i)) : ℂ) *
            (ZMod.stdAddChar (∑ i : Fin 4, α (b i) * (k i : ZMod n)) : ℂ)
          else 0 := by
    have hpt : ∀ k : Fin 4 → ℕ,
        (if ∀ i, E.ptX (k i) - s i = E.ptX (k 0) - s 0 then
          (ZMod.stdAddChar (ξ * (E.ptX (k 0) - s 0)) : ℂ) *
          ∏ i : Fin 4, ((sineMask n (k i : ZMod n) * sineMask p (E.ptY (k i)) : ℝ) : ℂ)
        else 0) =
        ∑ b : Fin 4 → Bool × Bool, (∏ i : Fin 4, w (b i)) *
          (if ∀ i, E.ptX (k i) - s i = E.ptX (k 0) - s 0 then
            (ZMod.stdAddChar (ξ * (E.ptX (k 0) - s 0) + ∑ i : Fin 4, η (b i) * E.ptY (k i)) : ℂ) *
            (ZMod.stdAddChar (∑ i : Fin 4, α (b i) * (k i : ZMod n)) : ℂ)
          else 0) := fun k => by
      split_ifs
      · rw [hprod4 k, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
        rw [AddChar.map_add_eq_mul]; ring
      · simp
    simp_rw [hpt]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
  have hη_nz : ∀ b : Bool × Bool, η b ≠ 0 := fun b => by
    dsimp only [η]; split_ifs
    · exact halfFreq_ne_zero hp3
    · exact neg_ne_zero.mpr (halfFreq_ne_zero hp3)
  have hw_norm : ∀ b : Bool × Bool, ‖w b‖ = 1 / 4 := fun b => by
    dsimp only [w, sgn]
    have hs1 : ∀ u : Bool, ‖if u then Complex.I / 2 else -(Complex.I / 2)‖ = 1 / 2 := fun u => by
      cases u <;> simp [Complex.norm_I]
    rw [norm_mul, hs1 b.1, hs1 b.2]; norm_num
  have hbound : 16 * ‖∑ x : ZMod p, (ZMod.stdAddChar (ξ * x) : ℂ) * ∏ i : Fin 4, (pairedSineVal E (x + s i) : ℂ)‖ ≤
      104 * Real.sqrt (p : ℝ) := by
    rw [show (16 : ℝ) * ‖∑ x : ZMod p, (ZMod.stdAddChar (ξ * x) : ℂ) * ∏ i : Fin 4, (pairedSineVal E (x + s i) : ℂ)‖ =
        ‖16 * ∑ x : ZMod p, (ZMod.stdAddChar (ξ * x) : ℂ) * ∏ i : Fin 4, (pairedSineVal E (x + s i) : ℂ)‖ by
      rw [norm_mul, show ‖(16 : ℂ)‖ = 16 by norm_num]]
    rw [h16lift, hswap]
    calc ‖∑ b : Fin 4 → Bool × Bool, _‖
        ≤ ∑ b : Fin 4 → Bool × Bool, ‖(∏ i : Fin 4, w (b i)) *
            ∑ k ∈ boxK,
              if ∀ i, E.ptX (k i) - s i = E.ptX (k 0) - s 0 then
                (ZMod.stdAddChar (ξ * (E.ptX (k 0) - s 0) + ∑ i : Fin 4, η (b i) * E.ptY (k i)) : ℂ) *
                (ZMod.stdAddChar (∑ i : Fin 4, α (b i) * (k i : ZMod n)) : ℂ)
              else 0‖ := norm_sum_le _ _
      _ ≤ ∑ b : Fin 4 → Bool × Bool, ((1 / 4 : ℝ) ^ 4) * (104 * Real.sqrt (p : ℝ)) := by
          refine Finset.sum_le_sum fun b _ => ?_
          rw [norm_mul, norm_prod]
          have hpn : ∏ i : Fin 4, ‖w (b i)‖ = (1 / 4 : ℝ) ^ 4 := by simp [hw_norm]
          rw [hpn]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hηvec : (fun i : Fin 4 => η (b i)) ≠ 0 := fun h0 => hη_nz (b 0) (congrFun h0 0)
          have hb := h4 s hs (fun i => α (b i)) ξ (fun i => η (b i)) (Or.inr (Or.inr hηvec))
          simpa only [hηvec, ne_eq, not_false_eq_true, ↓reduceIte] using hb
      _ = 104 * Real.sqrt (p : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prod,
            Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
          norm_num; ring
  linarith

/-- Polymorphic interval-completion helper on `Fin (2 ^ k)` (avoids unfolding concrete `2 ^ 161`!). -/
private lemma interval_fin_pow_sum_abs_le {p k Y : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hY4 : 4 ≤ Y) (h4Y : 4 ∣ Y) (h2Yp : 2 * Y < p) (hXYp : 2 ^ k * Y < p)
    (f : ZMod p → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hAll : ∀ ξ : ZMod p, ‖∑ x : ZMod p, (ZMod.stdAddChar (ξ * x) : ℂ) * (f x : ℂ)‖ ≤ M) :
    |∑ z : Fin (2 ^ k), f (z.val : ZMod p)| ≤ (PoffStar p Y + (2 ^ k : ℝ) / (p : ℝ)) * M := by
  have hlt_p : 2 ^ k < p := by
    have : 2 ^ k * 1 ≤ 2 ^ k * Y := Nat.mul_le_mul_left _ (by omega); omega
  let I : Finset (ZMod p) := Finset.univ.image (fun z : Fin (2 ^ k) => (z.val : ZMod p))
  have hinjI : Set.InjOn (fun z : Fin (2 ^ k) => (z.val : ZMod p)) ↑(Finset.univ : Finset (Fin (2 ^ k))) :=
    fun z₁ _ z₂ _ heq => by
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt (lt_trans z₁.isLt hlt_p), ZMod.val_natCast_of_lt (lt_trans z₂.isLt hlt_p)] at hv
      exact Fin.ext hv
  have hcardI : I.card = 2 ^ k := by
    dsimp only [I]; rw [Finset.card_image_of_injOn hinjI, Finset.card_univ, Fintype.card_fin]
  have hAP : IsArithProgression I := by
    refine ⟨0, 1, 2 ^ k, fun x => ?_⟩
    dsimp only [I]; simp only [Finset.mem_image, Finset.mem_univ, true_and, zero_add, nsmul_eq_mul, mul_one]
    exact ⟨fun ⟨z, hz⟩ => ⟨z.val, z.isLt, hz.symm⟩, fun ⟨m, hm, hx⟩ => ⟨⟨m, hm⟩, hx.symm⟩⟩
  have hfs := (indicatorFourierSum_freqSplit_le hp5 hY4 h4Y h2Yp hAP (by rw [hcardI]; exact hXYp)).1
  have hcomp := interval_completion_split (fun x => (f x : ℂ)) I
    (by simpa using hAll 0) (fun ξ _ => hAll ξ) hfs hM
  have hsum_rew : ((∑ z : Fin (2 ^ k), f (z.val : ZMod p) : ℝ) : ℂ) = ∑ x ∈ I, (f x : ℂ) := by
    rw [Complex.ofReal_sum]
    exact (Finset.sum_image (f := fun x : ZMod p => (f x : ℂ)) hinjI).symm
  rw [← hsum_rew, Complex.norm_real, Real.norm_eq_abs, hcardI, Nat.cast_pow, Nat.cast_ofNat] at hcomp
  linarith

/-- `[ADVANCE]` **FLAGSHIP 4 — Bitcoin `secp256k1` 4-Shift Higher-Order Circuit Floors under `(HasLangSheaf4ShiftBound, HasLangSheafGenus4Bound)` (ZERO `E1`!):**
On the 3-party mixed-radix partition `(47, 47, 161)` (`47 + 47 + 161 = 255` bits), paired-sine `T_E` achieves
`‖T_E‖_{□³} ≤ 2 / 105`, strictly beating Astra's `MAJ ∘ Poly₂ ≥ 7` projection AND adding `SYM ∘ AND₂` and `3-NOF`:
- **`11 ≤ s`** for EVERY `MAJ_s ∘ Poly_2(𝔽₂)` circuit computing BIP-340 `E.yEvenLsb`;
- **`113 ≤ s`** for EVERY `SYM_s ∘ AND_2` circuit computing BIP-340 `E.yEvenLsb`;
- **`4 ≤ c`** bits for EVERY deterministic 3-party NOF protocol computing BIP-340 `E.yEvenLsb`! -/
theorem secp256k1_pairedSine_4shift_floors
    (E : PrimeWeierstrassFixedGen Secp256k1.p Secp256k1.n)
    (h4 : HasLangSheaf4ShiftBound E) (hG4 : HasLangSheafGenus4Bound E) :
    let b : Fin 3 → ℕ := ![47, 47, 161]
    let X : Fin 3 → Type := fun j => Fin (2 ^ (b j))
    (∀ {s : ℕ} (gates : Fin s → PolyDCylinder 2 X) (θ : ℤ),
      (∀ x : ∀ j : Fin 3, X j, E.isValidX (mixedRadixX Secp256k1.p b x) →
        decide (θ ≤ ∑ i : Fin s, if (gates i).eval x then (1 : ℤ) else 0) =
          E.yEvenLsb (mixedRadixX Secp256k1.p b x)) →
      11 ≤ s) ∧
    (∀ {s : ℕ} (B : CylinderBasis 2 s X) (fSym : Fin (s + 1) → Bool),
      (∀ x : ∀ j : Fin 3, X j, E.isValidX (mixedRadixX Secp256k1.p b x) →
        fSym ⟨(∑ k : Fin s, if B.φ k x then 1 else 0),
          Nat.lt_succ_of_le ((Finset.sum_le_sum (g := fun _ => (1 : ℕ)) fun k _ => by split_ifs <;> omega).trans (by simp))⟩ =
          E.yEvenLsb (mixedRadixX Secp256k1.p b x)) →
      113 ≤ s) ∧
    (∀ {c : ℕ} (P : NOFDProtocol 2 X c),
      (∀ x : ∀ j : Fin 3, X j, E.isValidX (mixedRadixX Secp256k1.p b x) →
        P.eval x = E.yEvenLsb (mixedRadixX Secp256k1.p b x)) →
      4 ≤ c) := by
  intro b X
  obtain ⟨hp_lo, _, _, _, hsqP, hc_lo, hc_hi, _, _, _, _, hPoff94, _, _, _⟩ := secp256k1_common_enclosures
  have hb_sum : ∑ j : Fin 3, b j = 197 + 58 := by decide
  have hb_bound : 2 ^ (∑ j : Fin 3, b j) < Secp256k1.p := by rw [hb_sum]; exact hp_lo
  have : ∀ j : Fin 3, Nonempty (X j) := fun j => ⟨⟨0, Nat.two_pow_pos (b j)⟩⟩
  let T : (∀ j : Fin 3, X j) → ℝ := fun x => pairedSineVal E (mixedRadixX Secp256k1.p b x)
  have hcardX : (Fintype.card (∀ j : Fin 3, X j) : ℝ) = (2 ^ 197 : ℝ) * (2 ^ 58 : ℝ) := by
    have hnat : Fintype.card (∀ j : Fin 3, X j) = 2 ^ 197 * 2 ^ 58 := by
      rw [Fintype.card_pi]; simp only [X, Fintype.card_fin, Finset.prod_pow_eq_pow_sum, hb_sum, pow_add]
    rw [hnat]; norm_num
  -- Step 1: Bound `boxDNorm T ≤ 2 / 105` via `mixedRadixD_boxDNormPow_le` + `complete_4shift_pairedSine_corr_le`!
  have hboxPow : boxDNormPow (d := 2) (X := X) (fun x => (T x : ℂ)) ≤ (2 / 105 : ℝ) ^ 8 := by
    let e4 : (Fin 2 → Bool) ≃ Fin 4 :=
      { toFun := fun ε => ⟨(if ε 0 then 2 else 0) + (if ε 1 then 1 else 0), by split_ifs <;> omega⟩
        invFun := fun i j => if j = 0 then decide (2 ≤ i.val) else decide (i.val % 2 = 1)
        left_inv := fun ε => by
          funext j; fin_cases j <;> (cases h0 : ε 0 <;> cases h1 : ε 1 <;> simp [h0, h1])
        right_inv := fun i => by fin_cases i <;> decide }
    have hcorr : ∀ s : (Fin 2 → Bool) → ZMod Secp256k1.p, Function.Injective s →
        |∑ z : Fin (2 ^ (b (Fin.last 2))), ∏ ε : Fin 2 → Bool, pairedSineVal E ((z.val : ZMod Secp256k1.p) + s ε)| ≤
          (949 / 2 : ℝ) * (2 ^ 128 : ℝ) := fun s hs => by
      let s4 : Fin 4 → ZMod Secp256k1.p := s ∘ e4.symm
      have hs4 : Function.Injective s4 := hs.comp e4.symm.injective
      have hprod_eq : ∀ x : ZMod Secp256k1.p,
          (((∏ ε : Fin 2 → Bool, pairedSineVal E (x + s ε) : ℝ) : ℂ)) =
          ∏ i : Fin 4, (pairedSineVal E (x + s4 i) : ℂ) := fun x => by
        rw [Complex.ofReal_prod]; exact Fintype.prod_equiv e4 _ _ fun ε => by simp [s4]
      have hAll : ∀ ξ : ZMod Secp256k1.p,
          ‖∑ x : ZMod Secp256k1.p, (ZMod.stdAddChar (ξ * x) : ℂ) *
              ((∏ ε : Fin 2 → Bool, pairedSineVal E (x + s ε) : ℝ) : ℂ)‖ ≤
            (13 / 2 : ℝ) * (2 ^ 128 : ℝ) := fun ξ => by
        simp_rw [hprod_eq]
        exact (complete_4shift_pairedSine_corr_le E h4 s4 hs4 ξ).trans
          (mul_le_mul_of_nonneg_left hsqP (by norm_num))
      have hcomp := interval_fin_pow_sum_abs_le (p := Secp256k1.p) (k := 161) (Y := 2 ^ 94)
        E.hp5 (by decide) ⟨2 ^ 92, by norm_num⟩ (by omega) (by rw [← pow_add]; exact hp_lo)
        (fun x => ∏ ε : Fin 2 → Bool, pairedSineVal E (x + s ε)) (by positivity) hAll
      have hstep := mul_le_mul_of_nonneg_right hPoff94 (by positivity : (0 : ℝ) ≤ (13 / 2 : ℝ) * (2 ^ 128 : ℝ))
      have hgoal : |∑ z : Fin (2 ^ 161), ∏ ε : Fin 2 → Bool, pairedSineVal E ((z.val : ZMod Secp256k1.p) + s ε)| ≤
          (949 / 2 : ℝ) * (2 ^ 128 : ℝ) := by linarith only [hcomp, hstep]
      exact hgoal
    have hbox := mixedRadixD_boxDNormPow_le (p := Secp256k1.p) (d := 2) b hb_bound (pairedSineVal E)
      (fun x => (pairedSine_pointwise_identities E 10000 x).2.1.trans (by split_ifs <;> norm_num)) hcorr
    have hsum_diag : (∑ j : Fin 2, ((2 ^ (b j.castSucc) : ℕ) : ℝ)⁻¹) = 2 * ((2 ^ 47 : ℝ))⁻¹ := by
      rw [Fin.sum_univ_two]; simp [b]; ring
    have hlast : ((2 ^ (b (Fin.last 2)) : ℕ) : ℝ) = (2 ^ 161 : ℝ) := by dsimp only [b]; norm_num
    rw [hsum_diag, hlast] at hbox
    exact hbox.trans (by norm_num)
  have hbox_le : boxDNorm (fun x => (T x : ℂ)) ≤ (2 / 105 : ℝ) := by
    unfold boxDNorm
    have h8 : ((2 ^ (2 + 1) : ℝ)) = 8 := by norm_num
    rw [h8]
    have hle := Real.rpow_le_rpow (boxDNormPow_nonneg _) hboxPow (by norm_num : (0 : ℝ) ≤ (8 : ℝ)⁻¹)
    have hrhs : ((2 / 105 : ℝ) ^ (8 : ℕ)) ^ ((8 : ℝ)⁻¹) = 2 / 105 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rwa [hrhs] at hle
  -- Step 2: Transfer `|𝔼[T]|` and `𝔼[|T|]` from `(197, 58)` G4-only operator norms (ZERO `E1`!)
  obtain ⟨hOpT, hOpD, hOpChi⟩ := secp256k1_pairedSine_ops_G4_only_197_58 E hG4
  set L : ℝ := (2 ^ 197 : ℝ) * (2 ^ 58 : ℝ)
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  have hsqL : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
  have hbias_avg : |(Fintype.card (∀ j : Fin 3, X j) : ℝ)⁻¹ * ∑ x, T x| ≤ 1505 / 10 ^ 12 := by
    rw [hcardX, abs_mul, abs_inv, abs_of_pos hL_pos]
    have hsum_eq : ∑ x, T x = ∑ u : Fin (2 ^ 197), ∑ v : Fin (2 ^ 58), pairedSineVal E (boxX Secp256k1.p 197 58 u v) :=
      mixedRadix_sum_eq_boxX_sum b hb_sum (pairedSineVal E)
    rw [hsum_eq]
    have h1 := abs_sum_matrix_le_of_hasOpNormLe hOpT
    simp only [Matrix.of_apply, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at h1
    have h2 : |∑ u : Fin (2 ^ 197), ∑ v : Fin (2 ^ 58), pairedSineVal E (boxX Secp256k1.p 197 58 u v)| ≤
        (1505 / 10 ^ 12 : ℝ) * L := by
      calc _ ≤ (1505 / 10 ^ 12 : ℝ) * Real.sqrt L * Real.sqrt L := h1
        _ = (1505 / 10 ^ 12 : ℝ) * L := by rw [mul_assoc, hsqL]
    calc L⁻¹ * |∑ u, ∑ v, pairedSineVal E (boxX Secp256k1.p 197 58 u v)|
        ≤ L⁻¹ * ((1505 / 10 ^ 12 : ℝ) * L) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 1505 / 10 ^ 12 := by field_simp [hL_pos.ne']
  have hmass_avg : (63658 / 100000 : ℝ) ^ 2 / 2 -
      ((1176 / 10 ^ 12 : ℝ) + ((63659 / 100000 : ℝ) ^ 2 / 2) * (2093 / 10 ^ 12 : ℝ)) ≤
      (Fintype.card (∀ j : Fin 3, X j) : ℝ)⁻¹ * ∑ x, |T x| := by
    have hsum_eq : ∑ x, |T x| = ∑ u : Fin (2 ^ 197), ∑ v : Fin (2 ^ 58), |pairedSineVal E (boxX Secp256k1.p 197 58 u v)| :=
      mixedRadix_sum_eq_boxX_sum b hb_sum (fun z => |pairedSineVal E z|)
    rw [hcardX, hsum_eq]
    have hsumD : |∑ u : Fin (2 ^ 197), ∑ v : Fin (2 ^ 58), pairedAbsDev E 10000 (boxX Secp256k1.p 197 58 u v)| ≤
        (1176 / 10 ^ 12 : ℝ) * L := by
      have h1 := abs_sum_matrix_le_of_hasOpNormLe hOpD
      simp only [Matrix.of_apply, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at h1
      calc _ ≤ (1176 / 10 ^ 12 : ℝ) * Real.sqrt L * Real.sqrt L := h1
        _ = (1176 / 10 ^ 12 : ℝ) * L := by rw [mul_assoc, hsqL]
    have hsumChi : |∑ u : Fin (2 ^ 197), ∑ v : Fin (2 ^ 58), chiMat Secp256k1.p E.a_c E.b_c 197 58 u v| ≤
        (2093 / 10 ^ 12 : ℝ) * L := by
      have h1 := abs_sum_matrix_le_of_hasOpNormLe hOpChi
      simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at h1
      calc _ ≤ (2093 / 10 ^ 12 : ℝ) * Real.sqrt L * Real.sqrt L := h1
        _ = (2093 / 10 ^ 12 : ℝ) * L := by rw [mul_assoc, hsqL]
    have hc_nn : 0 ≤ absSinMean 10000 := absSinMean_nonneg 10000
    have hmu_lo : (63658 / 100000 : ℝ) ^ 2 / 2 ≤ absSinMean 10000 ^ 2 / 2 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hc_lo 2) (by norm_num)
    have hmu_hi : absSinMean 10000 ^ 2 / 2 ≤ (63659 / 100000 : ℝ) ^ 2 / 2 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hc_nn hc_hi 2) (by norm_num)
    have hmu_pos : 0 < absSinMean 10000 ^ 2 / 2 := lt_of_lt_of_le (by norm_num) hmu_lo
    have hpt : ∑ u : Fin (2 ^ 197), ∑ v : Fin (2 ^ 58),
          ((absSinMean 10000 ^ 2 / 2) +
            (absSinMean 10000 ^ 2 / 2) * chiMat Secp256k1.p E.a_c E.b_c 197 58 u v +
            pairedAbsDev E 10000 (boxX Secp256k1.p 197 58 u v)) ≤
        ∑ u : Fin (2 ^ 197), ∑ v : Fin (2 ^ 58), |pairedSineVal E (boxX Secp256k1.p 197 58 u v)| :=
      Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
        (pairedSine_pointwise_identities E 10000 (boxX Secp256k1.p 197 58 u v)).2.2.2.1
    have hsplit : ∑ u : Fin (2 ^ 197), ∑ v : Fin (2 ^ 58),
          ((absSinMean 10000 ^ 2 / 2) +
            (absSinMean 10000 ^ 2 / 2) * chiMat Secp256k1.p E.a_c E.b_c 197 58 u v +
            pairedAbsDev E 10000 (boxX Secp256k1.p 197 58 u v)) =
        (absSinMean 10000 ^ 2 / 2) * L +
        (absSinMean 10000 ^ 2 / 2) * (∑ u, ∑ v, chiMat Secp256k1.p E.a_c E.b_c 197 58 u v) +
        (∑ u, ∑ v, pairedAbsDev E 10000 (boxX Secp256k1.p 197 58 u v)) := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      dsimp only [L]; push_cast; ring
    rw [hsplit] at hpt
    have hchi_lo := (abs_le.mp hsumChi).1
    have hD_lo := (abs_le.mp hsumD).1
    have h1 : -(((63659 / 100000 : ℝ) ^ 2 / 2) * ((2093 / 10 ^ 12 : ℝ) * L)) ≤
        (absSinMean 10000 ^ 2 / 2) * (∑ u, ∑ v, chiMat Secp256k1.p E.a_c E.b_c 197 58 u v) := by
      have hs1 := mul_le_mul_of_nonneg_left hchi_lo hmu_pos.le
      have hs2 := mul_le_mul_of_nonneg_right hmu_hi (show 0 ≤ (2093 / 10 ^ 12 : ℝ) * L by positivity)
      linarith only [hs1, hs2]
    have h2 : ((63658 / 100000 : ℝ) ^ 2 / 2) * L ≤ (absSinMean 10000 ^ 2 / 2) * L :=
      mul_le_mul_of_nonneg_right hmu_lo hL_pos.le
    have htot : ((63658 / 100000 : ℝ) ^ 2 / 2 -
        ((1176 / 10 ^ 12 : ℝ) + ((63659 / 100000 : ℝ) ^ 2 / 2) * (2093 / 10 ^ 12 : ℝ))) * L ≤
        ∑ u : Fin (2 ^ 197), ∑ v : Fin (2 ^ 58), |pairedSineVal E (boxX Secp256k1.p 197 58 u v)| := by
      linarith only [hpt, h1, h2, hD_lo]
    have hmul := mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hL_pos.le)
    rwa [inv_mul_eq_div, mul_div_cancel_right₀ _ hL_pos.ne'] at hmul
  -- Step 3: Conclude all three higher-order circuit floors!
  refine ⟨?_, ?_, ?_⟩
  · intro s gates θ hC
    have hagree : ∀ x, 0 ≤ T x * (boolSign (decide (θ ≤ ∑ i : Fin s, if (gates i).eval x then (1 : ℤ) else 0)) : ℝ) := fun x => by
      dsimp only [T]
      by_cases hv : E.isValidX (mixedRadixX Secp256k1.p b x)
      · rw [hC x hv]; exact (pairedSine_pointwise_identities E 10000 _).1
      · simp [pairedSineVal, hv]
    have hbias_lt : |(Fintype.card (∀ j : Fin 3, X j) : ℝ)⁻¹ * ∑ x, T x| <
        (Fintype.card (∀ j : Fin 3, X j) : ℝ)⁻¹ * ∑ x, |T x| := by
      linarith [hmass_avg, hbias_avg, show (1505 / 10 ^ 12 : ℝ) < (63658 / 100000 : ℝ) ^ 2 / 2 -
        ((1176 / 10 ^ 12 : ℝ) + ((63659 / 100000 : ℝ) ^ 2 / 2) * (2093 / 10 ^ 12 : ℝ)) by norm_num]
    have hfl := majOfPolyD_lower_of_boxDNorm T gates θ hagree hbias_lt
    have hup : (s : ℝ) * boxDNorm (fun x => (T x : ℂ)) +
        ((s : ℝ) + 1) * |(Fintype.card (∀ j : Fin 3, X j) : ℝ)⁻¹ * ∑ x, T x| ≤
        (s : ℝ) * (2 / 105 : ℝ) + ((s : ℝ) + 1) * (1505 / 10 ^ 12 : ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_left hbox_le (Nat.cast_nonneg s))
        (mul_le_mul_of_nonneg_left hbias_avg (by positivity))
    have hgt10 : (10 : ℝ) < (s : ℝ) := by
      by_contra hle; push Not at hle
      have : (s : ℝ) * (2 / 105 : ℝ) + ((s : ℝ) + 1) * (1505 / 10 ^ 12 : ℝ) ≤
          (10 : ℝ) * (2 / 105 : ℝ) + (11 : ℝ) * (1505 / 10 ^ 12 : ℝ) := by linarith
      linarith [hmass_avg, hfl, hup, show (10 : ℝ) * (2 / 105 : ℝ) + (11 : ℝ) * (1505 / 10 ^ 12 : ℝ) <
        (63658 / 100000 : ℝ) ^ 2 / 2 - ((1176 / 10 ^ 12 : ℝ) + ((63659 / 100000 : ℝ) ^ 2 / 2) * (2093 / 10 ^ 12 : ℝ)) by norm_num]
    have : 10 < s := by exact_mod_cast hgt10
    omega
  · intro s B fSym hC
    have hagree : ∀ x, 0 ≤ T x * (boolSign (fSym ⟨(∑ k : Fin s, if B.φ k x then 1 else 0),
        Nat.lt_succ_of_le ((Finset.sum_le_sum (g := fun _ => (1 : ℕ)) fun k _ => by split_ifs <;> omega).trans (by simp))⟩) : ℝ) := fun x => by
      dsimp only [T]
      by_cases hv : E.isValidX (mixedRadixX Secp256k1.p b x)
      · rw [hC x hv]; exact (pairedSine_pointwise_identities E 10000 _).1
      · simp [pairedSineVal, hv]
    have hfl := symOfAndD_lower_of_boxDNorm T B fSym hagree
    have hchain : (63658 / 100000 : ℝ) ^ 2 / 2 -
        ((1176 / 10 ^ 12 : ℝ) + ((63659 / 100000 : ℝ) ^ 2 / 2) * (2093 / 10 ^ 12 : ℝ)) ≤
        Real.sqrt ((s : ℝ) + 1) * (2 / 105 : ℝ) :=
      hmass_avg.trans (hfl.trans (mul_le_mul_of_nonneg_left hbox_le (Real.sqrt_nonneg _)))
    have hsq := pow_le_pow_left₀ (by norm_num) hchain 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    have hgt113 : (113 : ℝ) < (s : ℝ) + 1 := by
      linarith [hsq, show (113 : ℝ) * (2 / 105 : ℝ) ^ 2 <
        ((63658 / 100000 : ℝ) ^ 2 / 2 - ((1176 / 10 ^ 12 : ℝ) + ((63659 / 100000 : ℝ) ^ 2 / 2) * (2093 / 10 ^ 12 : ℝ))) ^ 2 by norm_num]
    have : 113 < s + 1 := by exact_mod_cast hgt113
    omega
  · intro c P hP
    have hagree : ∀ x, 0 ≤ T x * (boolSign (P.eval x) : ℝ) := fun x => by
      dsimp only [T]
      by_cases hv : E.isValidX (mixedRadixX Secp256k1.p b x)
      · rw [hP x hv]; exact (pairedSine_pointwise_identities E 10000 _).1
      · simp [pairedSineVal, hv]
    have hfl := nofD_lower_of_boxDNorm T P hagree
    have hchain : (63658 / 100000 : ℝ) ^ 2 / 2 -
        ((1176 / 10 ^ 12 : ℝ) + ((63659 / 100000 : ℝ) ^ 2 / 2) * (2093 / 10 ^ 12 : ℝ)) ≤
        (2 ^ c : ℝ) * (2 / 105 : ℝ) :=
      hmass_avg.trans (hfl.trans (mul_le_mul_of_nonneg_left hbox_le (by positivity)))
    have hgt8 : (8 : ℝ) < (2 ^ c : ℝ) := by
      linarith [hchain, show (8 : ℝ) * (2 / 105 : ℝ) <
        (63658 / 100000 : ℝ) ^ 2 / 2 - ((1176 / 10 ^ 12 : ℝ) + ((63659 / 100000 : ℝ) ^ 2 / 2) * (2093 / 10 ^ 12 : ℝ)) by norm_num]
    have hpow8 : 2 ^ 3 < 2 ^ c := by exact_mod_cast (show ((2 ^ 3 : ℕ) : ℝ) < ((2 ^ c : ℕ) : ℝ) by push_cast; linarith)
    have h3lt : 3 < c := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow8
    omega

/-! ### 3F. Raph-Levien `c = 1/10` Plateau Witness `T_{1/10}`: Sharper `G4`-Only (`73.8M / 5.65M`), 4-Shift (`MAJ ∘ Poly₂ ≥ 13`), & Compressed-Key 4-Shift Inheritance -/

/-- Raph-Levien 2-harmonic `c = 1/10` plateau mask on `ZMod q`:
`r_q(t) = s_q(t) * (11/10 + (1/5) cos(2π t/q)) = (-1)^t (sin(π t/q) + (1/10) sin(3π t/q))`. -/
noncomputable def plateauMask (q : ℕ) (t : ZMod q) : ℝ :=
  sineMask q t * (11 / 10 + (1 / 5) * Real.cos (2 * Real.pi * (t.val : ℝ) / (q : ℝ)))

theorem plateauMask_zero {q : ℕ} [NeZero q] : plateauMask q 0 = 0 := by
  simp [plateauMask, sineMask_zero]

theorem plateauMask_neg {q : ℕ} [NeZero q] (t : ZMod q) :
    plateauMask q (-t) = -plateauMask q t := by
  unfold plateauMask
  rw [sineMask_neg]
  have hcos := cos_two_pi_neg_zmod (q := q) 1 t
  simp only [Nat.cast_one, mul_one] at hcos
  rw [hcos]; ring

/-- Exact peak bound `|sin θ * (11/10 + (1/5) cos(2θ))| ≤ 9/10` (attained at `θ = π/2`, proved algebraically!). -/
theorem raphLevien_c01_abs_le (θ : ℝ) :
    |Real.sin θ * (11 / 10 + (1 / 5) * Real.cos (2 * θ))| ≤ 9 / 10 := by
  set u : ℝ := Real.sin θ
  have hu2_le : u ^ 2 ≤ 1 := by
    have := Real.sin_sq_add_cos_sq θ
    nlinarith [sq_nonneg (Real.cos θ)]
  have hcos : Real.cos (2 * θ) = 1 - 2 * u ^ 2 := by
    linarith [Real.cos_two_mul' θ, Real.sin_sq_add_cos_sq θ]
  have hfac : (11 / 10 + (1 / 5) * Real.cos (2 * θ)) = 13 / 10 - (2 / 5) * u ^ 2 := by
    rw [hcos]; ring
  have hsq_le : (u * (13 / 10 - (2 / 5) * u ^ 2)) ^ 2 ≤ (9 / 10 : ℝ) ^ 2 := by
    have hdiff : (9 / 10 : ℝ) ^ 2 - (u * (13 / 10 - (2 / 5) * u ^ 2)) ^ 2 =
        (1 / 100 : ℝ) * (1 - u ^ 2) * (9 + 56 * (1 - u ^ 2) + 16 * (1 - u ^ 2) ^ 2) := by ring
    have hnonneg : 0 ≤ (1 / 100 : ℝ) * (1 - u ^ 2) * (9 + 56 * (1 - u ^ 2) + 16 * (1 - u ^ 2) ^ 2) := by
      nlinarith [sq_nonneg (1 - u ^ 2)]
    linarith
  rw [hfac]; rw [← sq_abs] at hsq_le
  nlinarith [abs_nonneg (u * (13 / 10 - (2 / 5) * u ^ 2))]

theorem plateauMask_abs_le {q : ℕ} [NeZero q] (hq_odd : Odd q) (t : ZMod q) :
    |plateauMask q t| ≤ 9 / 10 := by
  by_cases ht0 : t = 0
  · subst ht0; rw [plateauMask_zero]; norm_num
  · have hpos : 1 ≤ t.val := ZMod.val_pos.mpr ht0
    obtain ⟨hs, _⟩ := fixed_gen_sin_sign_eq_lsb hq_odd hpos t.val_lt
    unfold plateauMask sineMask
    rw [hs, show 2 * Real.pi * (t.val : ℝ) / (q : ℝ) = 2 * (Real.pi * (t.val : ℝ) / (q : ℝ)) by ring,
      mul_assoc, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact raphLevien_c01_abs_le (Real.pi * (t.val : ℝ) / (q : ℝ))

/-- Exact 4-exponential representation of `plateauMask q t` with frequencies `±halfFreq q, ±(halfFreq q - 1)`
and exact Fourier `L¹` norm `1/2 + 1/2 + 1/20 + 1/20 = 11/10`. -/
private noncomputable def plateauCoeff1D : Fin 4 → ℂ
  | 0 => Complex.I / 2
  | 1 => -(Complex.I / 2)
  | 2 => Complex.I / 20
  | 3 => -(Complex.I / 20)

private def plateauFreq1D (q : ℕ) : Fin 4 → ZMod q
  | 0 => halfFreq q
  | 1 => -(halfFreq q)
  | 2 => halfFreq q - 1
  | 3 => -(halfFreq q - 1)

private lemma plateauCoeff1D_L1 : ∑ j : Fin 4, ‖plateauCoeff1D j‖ = 11 / 10 := by
  rw [Fin.sum_univ_four]
  simp [plateauCoeff1D, Complex.norm_I]; norm_num

private lemma plateauFreq1D_ne_zero {q : ℕ} (hq_odd : Odd q) (hq5 : 5 ≤ q) (j : Fin 4) :
    plateauFreq1D q j ≠ 0 := by
  have hq3 : 3 ≤ q := by omega
  have h1 : halfFreq q ≠ 0 := halfFreq_ne_zero hq3
  have h3 : halfFreq q - 1 ≠ 0 := by
    intro h0
    have heq : halfFreq q = 1 := sub_eq_zero.mp h0
    unfold halfFreq at heq
    have : Fact (1 < q) := ⟨by omega⟩
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_one] at hv
    rcases hq_odd with ⟨m, rfl⟩; omega
  fin_cases j
  · exact h1
  · exact neg_ne_zero.mpr h1
  · exact h3
  · exact neg_ne_zero.mpr h3

private lemma plateauMask_eq_exp {q : ℕ} [NeZero q] (hq_odd : Odd q) (t : ZMod q) :
    (plateauMask q t : ℂ) =
      ∑ j : Fin 4, plateauCoeff1D j * (ZMod.stdAddChar (plateauFreq1D q j * t) : ℂ) := by
  have h2h : (2 : ZMod q) * halfFreq q + 1 = 0 := by
    unfold halfFreq
    have hnat : 2 * ((q - 1) / 2) + 1 = q := by rcases hq_odd with ⟨m, rfl⟩; omega
    have hcast : ((2 * ((q - 1) / 2) + 1 : ℕ) : ZMod q) = 0 := by rw [hnat, ZMod.natCast_self]
    push_cast at hcast; exact hcast
  have hh_add1 : halfFreq q + 1 = -(halfFreq q) := by linear_combination h2h
  have hh_sub1 : -(halfFreq q) - 1 = halfFreq q := by linear_combination -h2h
  have hcos : ((Real.cos (2 * Real.pi * (t.val : ℝ) / (q : ℝ)) : ℝ) : ℂ) =
      (1 / 2 : ℂ) * (ZMod.stdAddChar ((1 : ZMod q) * t) : ℂ) +
      (1 / 2 : ℂ) * (ZMod.stdAddChar (-(1 : ZMod q) * t) : ℂ) := by
    simpa [Nat.cast_one] using cos_two_pi_mul_eq_exp (q := q) 1 t
  unfold plateauMask
  rw [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_mul, sineMask_eq_exp, hcos]
  rw [Fin.sum_univ_four]
  simp only [plateauCoeff1D, plateauFreq1D]
  have hm1 : (ZMod.stdAddChar (halfFreq q * t) : ℂ) * (ZMod.stdAddChar ((1 : ZMod q) * t) : ℂ) =
      (ZMod.stdAddChar (-(halfFreq q) * t) : ℂ) := by
    rw [← AddChar.map_add_eq_mul, ← add_mul, hh_add1]
  have hm2 : (ZMod.stdAddChar (halfFreq q * t) : ℂ) * (ZMod.stdAddChar (-(1 : ZMod q) * t) : ℂ) =
      (ZMod.stdAddChar ((halfFreq q - 1) * t) : ℂ) := by
    rw [← AddChar.map_add_eq_mul]; congr 1; ring
  have hm3 : (ZMod.stdAddChar (-(halfFreq q) * t) : ℂ) * (ZMod.stdAddChar ((1 : ZMod q) * t) : ℂ) =
      (ZMod.stdAddChar (-(halfFreq q - 1) * t) : ℂ) := by
    rw [← AddChar.map_add_eq_mul]; congr 1; ring
  have hm4 : (ZMod.stdAddChar (-(halfFreq q) * t) : ℂ) * (ZMod.stdAddChar (-(1 : ZMod q) * t) : ℂ) =
      (ZMod.stdAddChar (halfFreq q * t) : ℂ) := by
    rw [← AddChar.map_add_eq_mul, show -(halfFreq q) * t + -(1 : ZMod q) * t = (-(halfFreq q) - 1) * t by ring, hh_sub1]
  push_cast
  linear_combination
    (Complex.I / 20) * hm1 + (Complex.I / 20) * hm2 - (Complex.I / 20) * hm3 - (Complex.I / 20) * hm4

/-- Exact positive trigonometric minorant `Q_{M₀}(θ) = (11/10 + (1/5) cos(2θ)) L_{M₀}(θ)` for `|r_q|`! -/
noncomputable def sinTerm (M₀ m : ℕ) : ℝ :=
  if 1 ≤ m ∧ m ≤ M₀ then (4 / Real.pi) / (4 * (m : ℝ) ^ 2 - 1) else 0

noncomputable def plateauAbsMean (M₀ : ℕ) : ℝ :=
  (11 / 10 : ℝ) * absSinMean M₀ - (1 / 10 : ℝ) * (4 / (3 * Real.pi))

noncomputable def plateauAbsCoeff (M₀ k : ℕ) : ℝ :=
  if k = 1 then
    (11 / 10 : ℝ) * sinTerm M₀ 1 + (1 / 10 : ℝ) * sinTerm M₀ 2 - (1 / 5 : ℝ) * absSinMean M₀
  else
    (11 / 10 : ℝ) * sinTerm M₀ k + (1 / 10 : ℝ) * sinTerm M₀ (k - 1) + (1 / 10 : ℝ) * sinTerm M₀ (k + 1)

noncomputable def plateauAbsOsc (M₀ : ℕ) (θ : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 (M₀ + 1), plateauAbsCoeff M₀ k * Real.cos (2 * (k : ℝ) * θ)

noncomputable def plateauAbsMinorant (M₀ : ℕ) (θ : ℝ) : ℝ :=
  plateauAbsMean M₀ - plateauAbsOsc M₀ θ

private lemma plateauAbsMinorant_eq_prod {M₀ : ℕ} (hM : 1 ≤ M₀) (θ : ℝ) :
    plateauAbsMinorant M₀ θ =
      (11 / 10 + (1 / 5) * Real.cos (2 * θ)) * absSinMinorant M₀ θ := by
  have hcos_prod : ∀ m : ℕ, 1 ≤ m →
      2 * Real.cos (2 * θ) * Real.cos (2 * (m : ℝ) * θ) =
        Real.cos (2 * ((m + 1 : ℕ) : ℝ) * θ) + Real.cos (2 * ((m - 1 : ℕ) : ℝ) * θ) := fun m hm => by
    have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
    rw [Nat.cast_add, Nat.cast_one, hm1]
    have h1 : 2 * ((m : ℝ) + 1) * θ = 2 * (m : ℝ) * θ + 2 * θ := by ring
    have h2 : 2 * ((m : ℝ) - 1) * θ = 2 * (m : ℝ) * θ - 2 * θ := by ring
    rw [h1, h2, Real.cos_add, Real.cos_sub]; ring
  have hosc_eq : absSinOsc M₀ θ = ∑ m ∈ Finset.Icc 1 M₀, sinTerm M₀ m * Real.cos (2 * (m : ℝ) * θ) := by
    unfold absSinOsc; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_Icc.mp hm
    unfold sinTerm; rw [ite_eq_left hm']; ring
  have hS0 : ∑ m ∈ Finset.Icc 1 M₀, sinTerm M₀ m * Real.cos (2 * (m : ℝ) * θ) =
      ∑ k ∈ Finset.Icc 1 (M₀ + 1), sinTerm M₀ k * Real.cos (2 * (k : ℝ) * θ) := by
    have hsub : Finset.Icc 1 M₀ ⊆ Finset.Icc 1 (M₀ + 1) := Finset.Icc_subset_Icc_right (Nat.le_succ M₀)
    refine Finset.sum_subset hsub fun k hk hnot => ?_
    have hk1 : ¬ (1 ≤ k ∧ k ≤ M₀) := fun h => hnot (Finset.mem_Icc.mpr h)
    simp [sinTerm, hk1]
  have hSp : ∑ m ∈ Finset.Icc 1 M₀, sinTerm M₀ m * Real.cos (2 * ((m + 1 : ℕ) : ℝ) * θ) =
      ∑ k ∈ Finset.Icc 1 (M₀ + 1), sinTerm M₀ (k - 1) * Real.cos (2 * (k : ℝ) * θ) := by
    have hshift : ∑ m ∈ Finset.Icc 1 M₀, sinTerm M₀ m * Real.cos (2 * ((m + 1 : ℕ) : ℝ) * θ) =
        ∑ k ∈ Finset.Icc 2 (M₀ + 1), sinTerm M₀ (k - 1) * Real.cos (2 * (k : ℝ) * θ) :=
      Finset.sum_nbij (fun m => m + 1)
        (fun m hm => Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hm; omega))
        (fun _ _ _ _ h => by dsimp only at h; omega)
        (fun k hk => ⟨k - 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hk; omega)),
          by dsimp only; have := Finset.mem_Icc.mp hk; omega⟩)
        (fun m _ => by simp)
    rw [hshift]
    have hsub : Finset.Icc 2 (M₀ + 1) ⊆ Finset.Icc 1 (M₀ + 1) := Finset.Icc_subset_Icc_left (by decide)
    refine Finset.sum_subset hsub fun k hk hnot => ?_
    have hk' := Finset.mem_Icc.mp hk
    have hk1 : k = 1 := by by_contra hne; exact hnot (Finset.mem_Icc.mpr ⟨by omega, hk'.2⟩)
    subst hk1; simp [sinTerm]
  have hSm : ∑ m ∈ Finset.Icc 1 M₀, sinTerm M₀ m * Real.cos (2 * ((m - 1 : ℕ) : ℝ) * θ) =
      (4 / (3 * Real.pi)) +
      ∑ k ∈ Finset.Icc 1 (M₀ + 1), sinTerm M₀ (k + 1) * Real.cos (2 * (k : ℝ) * θ) := by
    have hmem1 : (1 : ℕ) ∈ Finset.Icc 1 M₀ := Finset.mem_Icc.mpr ⟨le_rfl, hM⟩
    rw [← Finset.add_sum_erase _ _ hmem1]
    have h1val : sinTerm M₀ 1 * Real.cos (2 * ((1 - 1 : ℕ) : ℝ) * θ) = 4 / (3 * Real.pi) := by
      simp [sinTerm, hM]; ring
    rw [h1val]; congr 1
    have herase : (Finset.Icc 1 M₀).erase 1 = Finset.Icc 2 M₀ := by
      ext m; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
    rw [herase]
    have hshift : ∑ m ∈ Finset.Icc 2 M₀, sinTerm M₀ m * Real.cos (2 * ((m - 1 : ℕ) : ℝ) * θ) =
        ∑ k ∈ Finset.Icc 1 (M₀ - 1), sinTerm M₀ (k + 1) * Real.cos (2 * (k : ℝ) * θ) :=
      Finset.sum_nbij (fun m => m - 1)
        (fun m hm => Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hm; omega))
        (fun m₁ hm₁ m₂ hm₂ h => by dsimp only at h; have := Finset.mem_Icc.mp hm₁; have := Finset.mem_Icc.mp hm₂; omega)
        (fun k hk => ⟨k + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hk; omega)),
          by dsimp only; omega⟩)
        (fun m hm => by rw [Nat.sub_add_cancel (by have := Finset.mem_Icc.mp hm; omega)])
    rw [hshift]
    have hsub : Finset.Icc 1 (M₀ - 1) ⊆ Finset.Icc 1 (M₀ + 1) := Finset.Icc_subset_Icc_right (by omega)
    refine Finset.sum_subset hsub fun k hk hnot => ?_
    have hk' := Finset.mem_Icc.mp hk
    have hkbig : ¬ (1 ≤ k + 1 ∧ k + 1 ≤ M₀) := fun h => hnot (Finset.mem_Icc.mpr ⟨hk'.1, by omega⟩)
    simp only [sinTerm, hkbig, ↓reduceIte, zero_mul]
  have hcos_sum : (1 / 5 : ℝ) * Real.cos (2 * θ) * absSinOsc M₀ θ =
      (1 / 10 : ℝ) * (4 / (3 * Real.pi)) +
      ∑ k ∈ Finset.Icc 1 (M₀ + 1),
        ((1 / 10 : ℝ) * sinTerm M₀ (k - 1) + (1 / 10 : ℝ) * sinTerm M₀ (k + 1)) * Real.cos (2 * (k : ℝ) * θ) := by
    rw [hosc_eq, Finset.mul_sum]
    have hpt : ∀ m ∈ Finset.Icc 1 M₀,
        (1 / 5 : ℝ) * Real.cos (2 * θ) * (sinTerm M₀ m * Real.cos (2 * (m : ℝ) * θ)) =
        (1 / 10 : ℝ) * (sinTerm M₀ m * Real.cos (2 * ((m + 1 : ℕ) : ℝ) * θ)) +
        (1 / 10 : ℝ) * (sinTerm M₀ m * Real.cos (2 * ((m - 1 : ℕ) : ℝ) * θ)) := fun m hm => by
      have hc := hcos_prod m (Finset.mem_Icc.mp hm).1
      linear_combination (1 / 10 : ℝ) * sinTerm M₀ m * hc
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hSp, hSm]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, add_left_comm, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun k _ => by ring
  have h1term : (1 / 5 : ℝ) * absSinMean M₀ * Real.cos (2 * θ) =
      ∑ k ∈ Finset.Icc 1 (M₀ + 1),
        (if k = 1 then (1 / 5 : ℝ) * absSinMean M₀ else 0) * Real.cos (2 * (k : ℝ) * θ) := by
    rw [Finset.sum_eq_single 1]
    · simp
    · intro k _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) h
  have hosc_full : plateauAbsOsc M₀ θ =
      (11 / 10 : ℝ) * absSinOsc M₀ θ + (1 / 5 : ℝ) * Real.cos (2 * θ) * absSinOsc M₀ θ -
      (1 / 5 : ℝ) * absSinMean M₀ * Real.cos (2 * θ) - (1 / 10 : ℝ) * (4 / (3 * Real.pi)) := by
    rw [hcos_sum, hosc_eq, hS0, h1term, Finset.mul_sum]
    have hcomb : ∑ k ∈ Finset.Icc 1 (M₀ + 1), plateauAbsCoeff M₀ k * Real.cos (2 * (k : ℝ) * θ) =
        ∑ k ∈ Finset.Icc 1 (M₀ + 1),
          ((11 / 10 : ℝ) * (sinTerm M₀ k * Real.cos (2 * (k : ℝ) * θ)) +
            ((1 / 10 : ℝ) * sinTerm M₀ (k - 1) + (1 / 10 : ℝ) * sinTerm M₀ (k + 1)) * Real.cos (2 * (k : ℝ) * θ) -
            (if k = 1 then (1 / 5 : ℝ) * absSinMean M₀ else 0) * Real.cos (2 * (k : ℝ) * θ)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold plateauAbsCoeff
      split_ifs with hk
      · subst hk; rw [show sinTerm M₀ (1 - 1) = 0 by simp [sinTerm]]; ring
      · ring
    unfold plateauAbsOsc; rw [hcomb, Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring
  unfold plateauAbsMinorant plateauAbsMean absSinMinorant
  linarith [hosc_full]

private lemma plateauAbsCoeff_nonneg_and_sum {M₀ : ℕ} (hM : 1 ≤ M₀) :
    (∀ k ∈ Finset.Icc 1 (M₀ + 1), 0 ≤ plateauAbsCoeff M₀ k) ∧
    (∑ k ∈ Finset.Icc 1 (M₀ + 1), plateauAbsCoeff M₀ k = plateauAbsMean M₀) := by
  have hst_nn : ∀ m, 0 ≤ sinTerm M₀ m := fun m => by
    unfold sinTerm; split_ifs with h
    · have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr h.1
      have hden : 0 < 4 * (m : ℝ) ^ 2 - 1 := by nlinarith
      have hpi := Real.pi_pos; positivity
    · exact le_rfl
  refine ⟨fun k _ => ?_, ?_⟩
  · unfold plateauAbsCoeff
    split_ifs with hk
    · have h1 : sinTerm M₀ 1 = 4 / (3 * Real.pi) := by simp [sinTerm, hM]; ring
      have h2_nn : 0 ≤ sinTerm M₀ 2 := hst_nn 2
      have hmean_le : absSinMean M₀ ≤ 2 / Real.pi := by
        unfold absSinMean
        have hpos : (0 : ℝ) ≤ 1 / (2 * (M₀ : ℝ) + 1) := by positivity
        have hpi := Real.pi_pos
        nlinarith [div_pos zero_lt_two hpi]
      rw [h1]
      have hpi := Real.pi_pos
      have hgap : (1 / 5 : ℝ) * (2 / Real.pi) ≤ (11 / 10 : ℝ) * (4 / (3 * Real.pi)) := by
        have hpos : 0 < 1 / Real.pi := one_div_pos.mpr hpi
        rw [show (1 / 5 : ℝ) * (2 / Real.pi) = (2 / 5 : ℝ) * (1 / Real.pi) by ring,
          show (11 / 10 : ℝ) * (4 / (3 * Real.pi)) = (22 / 15 : ℝ) * (1 / Real.pi) by ring]
        nlinarith
      linarith
    · have := hst_nn k; have := hst_nn (k - 1); have := hst_nn (k + 1); linarith
  · have h0 := plateauAbsMinorant_eq_prod hM 0
    have hL0 : absSinMinorant M₀ 0 = 0 := by
      have ⟨hl, hu⟩ := absSinMinorant_bounds M₀ 0
      rw [Real.sin_zero, abs_zero] at hu; linarith
    rw [hL0, mul_zero] at h0
    unfold plateauAbsMinorant plateauAbsOsc at h0
    simp only [mul_zero, Real.cos_zero, mul_one] at h0
    linarith

private lemma plateauAbsMinorant_bounds {M₀ : ℕ} (hM : 1 ≤ M₀) (θ : ℝ) :
    0 ≤ plateauAbsMinorant M₀ θ ∧
    plateauAbsMinorant M₀ θ ≤ |Real.sin θ * (11 / 10 + (1 / 5) * Real.cos (2 * θ))| := by
  have hfac_pos : 0 < 11 / 10 + (1 / 5) * Real.cos (2 * θ) := by
    linarith [Real.neg_one_le_cos (2 * θ)]
  obtain ⟨h0, hle, _⟩ := absSinMinorant_bounds M₀ θ
  rw [plateauAbsMinorant_eq_prod hM θ]
  refine ⟨mul_nonneg hfac_pos.le h0, ?_⟩
  rw [abs_mul, abs_of_pos hfac_pos, mul_comm]
  exact mul_le_mul_of_nonneg_right hle hfac_pos.le

private lemma plateauAbsMean_bounds_10000 :
    (65780 / 100000 : ℝ) ≤ plateauAbsMean 10000 ∧ plateauAbsMean 10000 ≤ (65781 / 100000 : ℝ) := by
  unfold plateauAbsMean absSinMean
  have hpi_lo : (314159265358979323846 / 10 ^ 20 : ℝ) < Real.pi := by linarith [Real.pi_gt_d20]
  have hpi_hi : Real.pi < (314159265358979323847 / 10 ^ 20 : ℝ) := by linarith [Real.pi_lt_d20]
  have h1pi_lo : 1 / (314159265358979323847 / 10 ^ 20 : ℝ) ≤ 1 / Real.pi :=
    one_div_le_one_div_of_le Real.pi_pos hpi_hi.le
  have h1pi_hi : 1 / Real.pi ≤ 1 / (314159265358979323846 / 10 ^ 20 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) hpi_lo.le
  have hrew : (11 / 10 : ℝ) * (2 / Real.pi * (1 - 1 / (2 * ((10000 : ℕ) : ℝ) + 1))) -
      (1 / 10 : ℝ) * (4 / (3 * Real.pi)) =
      (1 / Real.pi) * ((11 / 5 : ℝ) * (1 - 1 / (2 * ((10000 : ℕ) : ℝ) + 1)) - 2 / 15) := by ring
  rw [hrew]
  have hfac_pos : (0 : ℝ) < (11 / 5 : ℝ) * (1 - 1 / (2 * ((10000 : ℕ) : ℝ) + 1)) - 2 / 15 := by norm_num
  constructor
  · have h1 := mul_le_mul_of_nonneg_right h1pi_lo hfac_pos.le
    linarith [show (65780 / 100000 : ℝ) ≤
      (1 / (314159265358979323847 / 10 ^ 20 : ℝ)) *
        ((11 / 5 : ℝ) * (1 - 1 / (2 * ((10000 : ℕ) : ℝ) + 1)) - 2 / 15) by norm_num]
  · have h1 := mul_le_mul_of_nonneg_right h1pi_hi hfac_pos.le
    linarith [show (1 / (314159265358979323846 / 10 ^ 20 : ℝ)) *
        ((11 / 5 : ℝ) * (1 - 1 / (2 * ((10000 : ℕ) : ℝ) + 1)) - 2 / 15) ≤
      (65781 / 100000 : ℝ) by norm_num]

/-- Paired Raph-Levien `c = 1/10` BIP-340 witness `T_{1/10}(x) = r_n(k) r_p(y)` on valid `x` (`0` off curve). -/
noncomputable def plateauVal {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (E : PrimeWeierstrassFixedGen p n) (x : ZMod p) : ℝ :=
  if E.isValidX x then
    plateauMask n (E.kEven x : ZMod n) * plateauMask p (E.ptY (E.kEven x))
  else 0

/-- Centered minorant residual `D_Q(x) = Q(k) Q(y) - dc_Q²` on valid `x` (`0` off curve). -/
noncomputable def plateauAbsDev {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (E : PrimeWeierstrassFixedGen p n) (M₀ : ℕ) (x : ZMod p) : ℝ :=
  if E.isValidX x then
    -(plateauAbsMean M₀) * plateauAbsOsc M₀ (Real.pi * ((E.kEven x : ZMod n).val : ℝ) / (n : ℝ)) -
    (plateauAbsMean M₀) * plateauAbsOsc M₀ (Real.pi * ((E.ptY (E.kEven x)).val : ℝ) / (p : ℝ)) +
    plateauAbsOsc M₀ (Real.pi * ((E.kEven x : ZMod n).val : ℝ) / (n : ℝ)) *
      plateauAbsOsc M₀ (Real.pi * ((E.ptY (E.kEven x)).val : ℝ) / (p : ℝ))
  else 0

private lemma plateau_two_lifts_exact {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (E : PrimeWeierstrassFixedGen p n) (M₀ : ℕ) {x : ZMod p} (hv : E.isValidX x) :
    E.kHalf x ≠ n - E.kHalf x ∧
    ∀ k ∈ ({E.kHalf x, n - E.kHalf x} : Finset ℕ),
      (plateauMask n (k : ZMod n) * plateauMask p (E.ptY k) = plateauVal E x) ∧
      (-(plateauAbsMean M₀) * plateauAbsOsc M₀ (Real.pi * ((k : ZMod n).val : ℝ) / (n : ℝ)) -
       (plateauAbsMean M₀) * plateauAbsOsc M₀ (Real.pi * ((E.ptY k).val : ℝ) / (p : ℝ)) +
       plateauAbsOsc M₀ (Real.pi * ((k : ZMod n).val : ℝ) / (n : ℝ)) *
       plateauAbsOsc M₀ (Real.pi * ((E.ptY k).val : ℝ) / (p : ℝ)) = plateauAbsDev E M₀ x) := by
  have hne := (pairedSine_two_lifts_exact E M₀ hv).1
  obtain ⟨hke_mem, _, _, _⟩ := E.kEven_props hv
  have hke_le : E.kEven x ≤ n := by have := (Finset.mem_Icc.mp hke_mem).2; omega
  have hosc_neg : ∀ {q : ℕ} [NeZero q] (u : ZMod q),
      plateauAbsOsc M₀ (Real.pi * ((-u).val : ℝ) / (q : ℝ)) =
        plateauAbsOsc M₀ (Real.pi * (u.val : ℝ) / (q : ℝ)) := fun {q} _ u => by
    unfold plateauAbsOsc
    refine Finset.sum_congr rfl fun m _ => ?_
    have hc := cos_two_pi_neg_zmod (q := q) m u
    have h1 : 2 * (m : ℝ) * (Real.pi * ((-u).val : ℝ) / (q : ℝ)) = 2 * Real.pi * (m : ℝ) * ((-u).val : ℝ) / (q : ℝ) := by ring
    have h2 : 2 * (m : ℝ) * (Real.pi * (u.val : ℝ) / (q : ℝ)) = 2 * Real.pi * (m : ℝ) * (u.val : ℝ) / (q : ℝ) := by ring
    rw [h1, h2, hc]
  refine ⟨hne, fun k hk => ?_⟩
  have hk_ev : k = E.kEven x ∨ k = n - E.kEven x := by
    rw [kEven_pair_eq E hv] at hk; simpa using hk
  rcases hk_ev with rfl | rfl
  · simp [plateauVal, plateauAbsDev, hv]
  · simp only [plateauVal, plateauAbsDev, hv, ↓reduceIte]
    rw [zmod_natCast_sub_eq_neg hke_le, E.neg_sym_y _ hke_mem,
      plateauMask_neg, plateauMask_neg, hosc_neg, hosc_neg]
    exact ⟨by ring, rfl⟩

private lemma plateau_pointwise_identities {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (E : PrimeWeierstrassFixedGen p n) {M₀ : ℕ} (hM : 1 ≤ M₀)
    (_hmean_sq : plateauAbsMean M₀ ^ 2 ≤ 81 / 100) (hmean_ge : (81 / 100 : ℝ) - plateauAbsMean M₀ ^ 2 ≤ plateauAbsMean M₀ ^ 2)
    (x : ZMod p) :
    (0 ≤ plateauVal E x * (boolSign (E.yEvenLsb x) : ℝ)) ∧
    (|plateauVal E x| ≤ if E.isValidX x then (81 / 100 : ℝ) else 0) ∧
    ((plateauAbsMean M₀ ^ 2 / 2) + (plateauAbsMean M₀ ^ 2 / 2) * (quadraticChar (ZMod p) (x ^ 3 + E.a_c * x + E.b_c) : ℝ) +
      plateauAbsDev E M₀ x ≤ |plateauVal E x|) ∧
    (plateauAbsDev E M₀ x ^ 2 ≤
      plateauAbsMean M₀ ^ 4 * (if E.isValidX x then (1 : ℝ) else 0)) := by
  by_cases hv : E.isValidX x
  · obtain ⟨hke_mem, _, _, _⟩ := E.kEven_props hv
    have hke_icc := Finset.mem_Icc.mp hke_mem
    have hk_pos : 1 ≤ E.kEven x := hke_icc.1
    have hk_lt : E.kEven x < n := by omega
    have hy_ne : E.ptY (E.kEven x) ≠ 0 := E.y_ne_zero _ hke_mem
    have hy_pos : 1 ≤ (E.ptY (E.kEven x)).val := ZMod.val_pos.mpr hy_ne
    have hy_lt : (E.ptY (E.kEven x)).val < p := (E.ptY (E.kEven x)).val_lt
    have hfk_pos : 0 < 11 / 10 + (1 / 5) * Real.cos (2 * Real.pi * ((E.kEven x : ZMod n).val : ℝ) / (n : ℝ)) := by
      linarith [Real.neg_one_le_cos (2 * Real.pi * ((E.kEven x : ZMod n).val : ℝ) / (n : ℝ))]
    have hfy_pos : 0 < 11 / 10 + (1 / 5) * Real.cos (2 * Real.pi * ((E.ptY (E.kEven x)).val : ℝ) / (p : ℝ)) := by
      linarith [Real.neg_one_le_cos (2 * Real.pi * ((E.ptY (E.kEven x)).val : ℝ) / (p : ℝ))]
    have hval_eq : plateauVal E x =
        pairedSineVal E x *
          (11 / 10 + (1 / 5) * Real.cos (2 * Real.pi * ((E.kEven x : ZMod n).val : ℝ) / (n : ℝ))) *
          (11 / 10 + (1 / 5) * Real.cos (2 * Real.pi * ((E.ptY (E.kEven x)).val : ℝ) / (p : ℝ))) := by
      simp only [plateauVal, pairedSineVal, plateauMask, hv, ↓reduceIte]; ring
    have hagree : 0 ≤ plateauVal E x * (boolSign (E.yEvenLsb x) : ℝ) := by
      rw [hval_eq]
      have hps := (pairedSine_pointwise_identities E M₀ x).1
      have hrew : pairedSineVal E x *
          (11 / 10 + (1 / 5) * Real.cos (2 * Real.pi * ((E.kEven x : ZMod n).val : ℝ) / (n : ℝ))) *
          (11 / 10 + (1 / 5) * Real.cos (2 * Real.pi * ((E.ptY (E.kEven x)).val : ℝ) / (p : ℝ))) *
          (boolSign (E.yEvenLsb x) : ℝ) =
          (pairedSineVal E x * (boolSign (E.yEvenLsb x) : ℝ)) *
          ((11 / 10 + (1 / 5) * Real.cos (2 * Real.pi * ((E.kEven x : ZMod n).val : ℝ) / (n : ℝ))) *
           (11 / 10 + (1 / 5) * Real.cos (2 * Real.pi * ((E.ptY (E.kEven x)).val : ℝ) / (p : ℝ)))) := by ring
      rw [hrew]; exact mul_nonneg hps (mul_pos hfk_pos hfy_pos).le
    have habs_le : |plateauVal E x| ≤ 81 / 100 := by
      simp only [plateauVal, hv, ↓reduceIte, abs_mul]
      have h1 := plateauMask_abs_le E.hn_odd (E.kEven x : ZMod n)
      have h2 := plateauMask_abs_le E.hp_odd (E.ptY (E.kEven x))
      have hmul := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
      linarith
    set θk : ℝ := Real.pi * ((E.kEven x : ZMod n).val : ℝ) / (n : ℝ)
    set θy : ℝ := Real.pi * ((E.ptY (E.kEven x)).val : ℝ) / (p : ℝ)
    have hL_eq : plateauAbsMinorant M₀ θk * plateauAbsMinorant M₀ θy =
        plateauAbsMean M₀ ^ 2 + plateauAbsDev E M₀ x := by
      simp only [plateauAbsMinorant, plateauAbsDev, hv, ↓reduceIte]; ring
    have hLk := plateauAbsMinorant_bounds hM θk
    have hLy := plateauAbsMinorant_bounds hM θy
    have habs_factor : |plateauVal E x| =
        |Real.sin θk * (11 / 10 + (1 / 5) * Real.cos (2 * θk))| *
        |Real.sin θy * (11 / 10 + (1 / 5) * Real.cos (2 * θy))| := by
      have hkv : (E.kEven x : ZMod n).val = E.kEven x := ZMod.val_natCast_of_lt hk_lt
      obtain ⟨hsk, _⟩ := fixed_gen_sin_sign_eq_lsb E.hn_odd hk_pos hk_lt
      obtain ⟨hsy, _⟩ := fixed_gen_sin_sign_eq_lsb E.hp_odd hy_pos hy_lt
      simp only [plateauVal, plateauMask, sineMask, hv, ↓reduceIte, abs_mul]
      rw [hkv, hsk, hsy]
      have h2k : 2 * Real.pi * (E.kEven x : ℝ) / (n : ℝ) = 2 * θk := by dsimp only [θk]; rw [hkv]; ring
      have h2y : 2 * Real.pi * ((E.ptY (E.kEven x)).val : ℝ) / (p : ℝ) = 2 * θy := by dsimp only [θy]; ring
      rw [h2k, h2y]
      simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      dsimp only [θk, θy]; rw [hkv]
    have hL_le : plateauAbsMinorant M₀ θk * plateauAbsMinorant M₀ θy ≤ |plateauVal E x| := by
      rw [habs_factor]
      exact mul_le_mul hLk.2 hLy.2 hLy.1 (abs_nonneg _)
    have hL_nn : 0 ≤ plateauAbsMinorant M₀ θk * plateauAbsMinorant M₀ θy := mul_nonneg hLk.1 hLy.1
    have hchi1 : (quadraticChar (ZMod p) (x ^ 3 + E.a_c * x + E.b_c) : ℝ) = 1 := by
      have : quadraticChar (ZMod p) (x ^ 3 + E.a_c * x + E.b_c) = 1 := hv
      exact_mod_cast this
    have hmin_ge : (plateauAbsMean M₀ ^ 2 / 2) + (plateauAbsMean M₀ ^ 2 / 2) * (quadraticChar (ZMod p) (x ^ 3 + E.a_c * x + E.b_c) : ℝ) +
        plateauAbsDev E M₀ x ≤ |plateauVal E x| := by
      rw [hchi1]; linarith [hL_eq, hL_le]
    have hdev_sq : plateauAbsDev E M₀ x ^ 2 ≤ plateauAbsMean M₀ ^ 4 := by
      have hD_lo : -(plateauAbsMean M₀ ^ 2) ≤ plateauAbsDev E M₀ x := by linarith
      have hD_hi : plateauAbsDev E M₀ x ≤ plateauAbsMean M₀ ^ 2 := by linarith
      have hD_abs : |plateauAbsDev E M₀ x| ≤ plateauAbsMean M₀ ^ 2 := abs_le.mpr ⟨hD_lo, hD_hi⟩
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hD_abs 2
      rw [sq_abs] at hsq
      linarith [show (plateauAbsMean M₀ ^ 2) ^ 2 = plateauAbsMean M₀ ^ 4 by ring]
    refine ⟨hagree, by simp [hv, habs_le], hmin_ge, by simp [hv, hdev_sq]⟩
  · have hchim1 : (quadraticChar (ZMod p) (x ^ 3 + E.a_c * x + E.b_c) : ℝ) = -1 := by
      rcases quadraticChar_dichotomy (E.cubic_no_root x) with h | h
      · exact absurd h hv
      · exact_mod_cast h
    refine ⟨by simp [plateauVal, hv], by simp [plateauVal, hv], ?_, by simp [plateauAbsDev, hv]⟩
    rw [hchim1]; simp [plateauVal, plateauAbsDev, hv]

/-- Exact complete 2-shift correlation bound for `plateauVal E` (`≤ (7 / 2) * (121 / 100)^2 * √p` under `hG4`). -/
theorem complete_plateau_corr_le {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (E : PrimeWeierstrassFixedGen p n) (hG4 : HasLangSheafGenus4Bound E) (hn5 : 5 ≤ n)
    {c : ZMod p} (hc : c ≠ 0) (ξ : ZMod p) :
    ‖∑ x : ZMod p, (ZMod.stdAddChar (ξ * x) : ℂ) * (plateauVal E x : ℂ) * (plateauVal E (x + c) : ℂ)‖ ≤
      (7 / 2 : ℝ) * (121 / 100 : ℝ) ^ 2 * Real.sqrt (p : ℝ) := by
  let S : Finset (Fin 4 × Fin 4) := Finset.univ
  let w : Fin 4 × Fin 4 → ℂ := fun b => plateauCoeff1D b.1 * plateauCoeff1D b.2
  let α : Fin 4 × Fin 4 → ZMod n := fun b => plateauFreq1D n b.1
  let η : Fin 4 × Fin 4 → ZMod p := fun b => plateauFreq1D p b.2
  have hfreq_exp : ∀ k : ℕ,
      ((plateauMask n (k : ZMod n) * plateauMask p (E.ptY k) : ℝ) : ℂ) =
      ∑ b ∈ S, w b * (ZMod.stdAddChar (η b * E.ptY k) : ℂ) * (ZMod.stdAddChar (α b * (k : ZMod n)) : ℂ) := fun k => by
    rw [Complex.ofReal_mul, plateauMask_eq_exp E.hn_odd (k : ZMod n), plateauMask_eq_exp E.hp_odd (E.ptY k)]
    dsimp only [S, w, α, η]; rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j₂ _ => by ring
  have h4 := four_lift_sum_eq E (fun x => (plateauVal E x : ℂ))
    (fun k => ((plateauMask n (k : ZMod n) * plateauMask p (E.ptY k) : ℝ) : ℂ))
    (fun x hv k hk => by rw [(plateau_two_lifts_exact E 0 hv).2 k hk |>.1])
    (fun x hv => by simp [plateauVal, hv]) c ξ
  have hη_nz : ∀ b : Fin 4 × Fin 4, η b ≠ 0 := fun b => plateauFreq1D_ne_zero E.hp_odd E.hp5 b.2
  have hbound := four_lift_trigonometric_pair_le E hG4 S w α η (fun b _ => Or.inr (hη_nz b)) hc ξ
  simp_rw [← hfreq_exp] at hbound
  rw [← h4, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num] at hbound
  have hL1 : ∑ b ∈ S, ‖w b‖ = 121 / 100 := by
    dsimp only [S, w]; rw [Fintype.sum_prod_type]
    have hmul : ∀ j₁ : Fin 4, ∑ j₂ : Fin 4, ‖plateauCoeff1D j₁ * plateauCoeff1D j₂‖ =
        ‖plateauCoeff1D j₁‖ * (11 / 10 : ℝ) := fun j₁ => by
      simp_rw [norm_mul, ← Finset.mul_sum, plateauCoeff1D_L1]
    simp_rw [hmul, ← Finset.sum_mul, plateauCoeff1D_L1]; norm_num
  have hS_val : ∑ i ∈ S, ∑ j ∈ S, ‖w i‖ * ‖w j‖ * (if η i ≠ 0 ∨ η j ≠ 0 then (14 : ℝ) else 12) =
      14 * (121 / 100 : ℝ) ^ 2 := by
    have hpt : ∀ i ∈ S, ∀ j ∈ S,
        ‖w i‖ * ‖w j‖ * (if η i ≠ 0 ∨ η j ≠ 0 then (14 : ℝ) else 12) = 14 * (‖w i‖ * ‖w j‖) := fun i _ j _ => by
      rw [ite_eq_left (Or.inl (hη_nz i))]; ring
    calc ∑ i ∈ S, ∑ j ∈ S, ‖w i‖ * ‖w j‖ * (if η i ≠ 0 ∨ η j ≠ 0 then (14 : ℝ) else 12)
        = ∑ i ∈ S, ∑ j ∈ S, 14 * (‖w i‖ * ‖w j‖) := Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hpt i hi j hj
      _ = 14 * ((∑ i ∈ S, ‖w i‖) * (∑ j ∈ S, ‖w j‖)) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = 14 * (121 / 100 : ℝ) ^ 2 := by rw [hL1]; ring
  have _ := hn5
  rw [hS_val] at hbound
  linarith

private lemma plateauAbsOsc_eq_exp_sum {q : ℕ} [NeZero q] (M₀ : ℕ) (t : ZMod q) :
    ((plateauAbsOsc M₀ (Real.pi * (t.val : ℝ) / (q : ℝ)) : ℝ) : ℂ) =
      ∑ mb ∈ (Finset.Icc 1 (M₀ + 1) ×ˢ (Finset.univ : Finset Bool)),
        (((plateauAbsCoeff M₀ mb.1 / 2 : ℝ) : ℂ)) *
        (ZMod.stdAddChar ((if mb.2 then (mb.1 : ZMod q) else -(mb.1 : ZMod q)) * t) : ℂ) := by
  unfold plateauAbsOsc
  rw [Complex.ofReal_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Fintype.sum_bool]
  have hang : 2 * (m : ℝ) * (Real.pi * (t.val : ℝ) / (q : ℝ)) = 2 * Real.pi * (m : ℝ) * (t.val : ℝ) / (q : ℝ) := by ring
  rw [hang, Complex.ofReal_mul, cos_two_pi_mul_eq_exp m t]
  simp only [↓reduceIte, Bool.false_eq_true, Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

private lemma plateauAbsOsc_coeff_L1_eq {M₀ : ℕ} (hM : 1 ≤ M₀) :
    ∑ mb ∈ (Finset.Icc 1 (M₀ + 1) ×ˢ (Finset.univ : Finset Bool)),
      ‖((plateauAbsCoeff M₀ mb.1 / 2 : ℝ) : ℂ)‖ = plateauAbsMean M₀ := by
  obtain ⟨hnn, hsum⟩ := plateauAbsCoeff_nonneg_and_sum hM
  rw [Finset.sum_product, ← hsum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm_nn : 0 ≤ plateauAbsCoeff M₀ m / 2 := div_nonneg (hnn m hm) (by norm_num)
  rw [Fintype.sum_bool, Complex.norm_real, Real.norm_of_nonneg hm_nn]; ring

/-- Exact complete 2-shift correlation bound for `plateauAbsDev E M₀` (`≤ 31 * (plateauAbsMean M₀)⁴ * √p` under `hG4`). -/
theorem complete_plateauAbsDev_corr_le {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (E : PrimeWeierstrassFixedGen p n) (hG4 : HasLangSheafGenus4Bound E)
    {M₀ : ℕ} (hM : 1 ≤ M₀) (hM_n : M₀ + 1 < n) (hM_p : M₀ + 1 < p)
    {c : ZMod p} (hc : c ≠ 0) (ξ : ZMod p) :
    ‖∑ x : ZMod p, (ZMod.stdAddChar (ξ * x) : ℂ) *
        (plateauAbsDev E M₀ x : ℂ) * (plateauAbsDev E M₀ (x + c) : ℂ)‖ ≤
      31 * plateauAbsMean M₀ ^ 4 * Real.sqrt (p : ℝ) := by
  let I : Finset (ℕ × Bool) := Finset.Icc 1 (M₀ + 1) ×ˢ (Finset.univ : Finset Bool)
  let S : Finset ((ℕ × Bool) ⊕ (ℕ × Bool) ⊕ ((ℕ × Bool) × (ℕ × Bool))) :=
    I.disjSum (I.disjSum (I ×ˢ I))
  let coeff1 : ℕ × Bool → ℝ := fun mb => plateauAbsCoeff M₀ mb.1 / 2
  let w : ((ℕ × Bool) ⊕ (ℕ × Bool) ⊕ ((ℕ × Bool) × (ℕ × Bool))) → ℂ
    | Sum.inl mb => ((-(plateauAbsMean M₀) * coeff1 mb : ℝ) : ℂ)
    | Sum.inr (Sum.inl mb) => ((-(plateauAbsMean M₀) * coeff1 mb : ℝ) : ℂ)
    | Sum.inr (Sum.inr (mb₁, mb₂)) => ((coeff1 mb₁ * coeff1 mb₂ : ℝ) : ℂ)
  let α : ((ℕ × Bool) ⊕ (ℕ × Bool) ⊕ ((ℕ × Bool) × (ℕ × Bool))) → ZMod n
    | Sum.inl mb => if mb.2 then (mb.1 : ZMod n) else -(mb.1 : ZMod n)
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr (mb₁, _)) => if mb₁.2 then (mb₁.1 : ZMod n) else -(mb₁.1 : ZMod n)
  let η : ((ℕ × Bool) ⊕ (ℕ × Bool) ⊕ ((ℕ × Bool) × (ℕ × Bool))) → ZMod p
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl mb) => if mb.2 then (mb.1 : ZMod p) else -(mb.1 : ZMod p)
    | Sum.inr (Sum.inr (_, mb₂)) => if mb₂.2 then (mb₂.1 : ZMod p) else -(mb₂.1 : ZMod p)
  have hfreq_exp : ∀ k : ℕ,
      ((-(plateauAbsMean M₀) * plateauAbsOsc M₀ (Real.pi * ((k : ZMod n).val : ℝ) / (n : ℝ)) -
        (plateauAbsMean M₀) * plateauAbsOsc M₀ (Real.pi * ((E.ptY k).val : ℝ) / (p : ℝ)) +
        plateauAbsOsc M₀ (Real.pi * ((k : ZMod n).val : ℝ) / (n : ℝ)) *
        plateauAbsOsc M₀ (Real.pi * ((E.ptY k).val : ℝ) / (p : ℝ)) : ℝ) : ℂ) =
      ∑ i ∈ S, w i * (ZMod.stdAddChar (η i * E.ptY k) : ℂ) * (ZMod.stdAddChar (α i * (k : ZMod n)) : ℂ) := fun k => by
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg]
    rw [plateauAbsOsc_eq_exp_sum (q := n) M₀ (k : ZMod n), plateauAbsOsc_eq_exp_sum (q := p) M₀ (E.ptY k)]
    dsimp only [S]
    conv_rhs => rw [Finset.sum_disjSum, Finset.sum_disjSum]
    have h1 : -((plateauAbsMean M₀ : ℝ) : ℂ) *
        ∑ mb ∈ I, ((coeff1 mb : ℝ) : ℂ) * (ZMod.stdAddChar ((if mb.2 then (mb.1 : ZMod n) else -(mb.1 : ZMod n)) * (k : ZMod n)) : ℂ) =
        ∑ mb ∈ I, w (Sum.inl mb) * (ZMod.stdAddChar (η (Sum.inl mb) * E.ptY k) : ℂ) *
          (ZMod.stdAddChar (α (Sum.inl mb) * (k : ZMod n)) : ℂ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun mb _ => ?_
      dsimp only [w, η, α]; simp only [zero_mul, AddChar.map_zero_eq_one, mul_one,
        Complex.ofReal_mul, Complex.ofReal_neg]; ring
    have h2 : -((plateauAbsMean M₀ : ℝ) : ℂ) *
        ∑ mb ∈ I, ((coeff1 mb : ℝ) : ℂ) * (ZMod.stdAddChar ((if mb.2 then (mb.1 : ZMod p) else -(mb.1 : ZMod p)) * E.ptY k) : ℂ) =
        ∑ mb ∈ I, w (Sum.inr (Sum.inl mb)) * (ZMod.stdAddChar (η (Sum.inr (Sum.inl mb)) * E.ptY k) : ℂ) *
          (ZMod.stdAddChar (α (Sum.inr (Sum.inl mb)) * (k : ZMod n)) : ℂ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun mb _ => ?_
      dsimp only [w, η, α]; simp only [zero_mul, AddChar.map_zero_eq_one, mul_one,
        Complex.ofReal_mul, Complex.ofReal_neg]; ring
    have h3 : (∑ mb₁ ∈ I, ((coeff1 mb₁ : ℝ) : ℂ) * (ZMod.stdAddChar ((if mb₁.2 then (mb₁.1 : ZMod n) else -(mb₁.1 : ZMod n)) * (k : ZMod n)) : ℂ)) *
        (∑ mb₂ ∈ I, ((coeff1 mb₂ : ℝ) : ℂ) * (ZMod.stdAddChar ((if mb₂.2 then (mb₂.1 : ZMod p) else -(mb₂.1 : ZMod p)) * E.ptY k) : ℂ)) =
        ∑ p_mb ∈ I ×ˢ I, w (Sum.inr (Sum.inr p_mb)) *
          (ZMod.stdAddChar (η (Sum.inr (Sum.inr p_mb)) * E.ptY k) : ℂ) *
          (ZMod.stdAddChar (α (Sum.inr (Sum.inr p_mb)) * (k : ZMod n)) : ℂ) := by
      conv_rhs => rw [Finset.sum_product]
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun mb₁ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun mb₂ _ => ?_
      dsimp only [w, η, α]; simp only [Complex.ofReal_mul]; ring
    dsimp only [I, coeff1] at h1 h2 h3 ⊢
    linear_combination h1 + h2 + h3
  have hnz : ∀ i ∈ S, α i ≠ 0 ∨ η i ≠ 0 := by
    intro i hi
    rcases i with mb | (mb | ⟨mb₁, mb₂⟩)
    · left
      have hmb : mb ∈ I := by simpa [S] using hi
      have hm := Finset.mem_Icc.mp (Finset.mem_product.mp hmb).1
      exact natCast_signed_ne_zero hm.1 (lt_of_le_of_lt hm.2 hM_n) mb.2
    · right
      have hmb : mb ∈ I := by simpa [S] using hi
      have hm := Finset.mem_Icc.mp (Finset.mem_product.mp hmb).1
      exact natCast_signed_ne_zero hm.1 (lt_of_le_of_lt hm.2 hM_p) mb.2
    · right
      have hmb : (mb₁, mb₂) ∈ I ×ˢ I := by simpa [S] using hi
      have hm := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp hmb).2).1
      exact natCast_signed_ne_zero hm.1 (lt_of_le_of_lt hm.2 hM_p) mb₂.2
  have h4 := four_lift_sum_eq E (fun x => (plateauAbsDev E M₀ x : ℂ))
    (fun k => ((-(plateauAbsMean M₀) * plateauAbsOsc M₀ (Real.pi * ((k : ZMod n).val : ℝ) / (n : ℝ)) -
        (plateauAbsMean M₀) * plateauAbsOsc M₀ (Real.pi * ((E.ptY k).val : ℝ) / (p : ℝ)) +
        plateauAbsOsc M₀ (Real.pi * ((k : ZMod n).val : ℝ) / (n : ℝ)) *
        plateauAbsOsc M₀ (Real.pi * ((E.ptY k).val : ℝ) / (p : ℝ)) : ℝ) : ℂ))
    (fun x hv k hk => by rw [(plateau_two_lifts_exact E M₀ hv).2 k hk |>.2])
    (fun x hv => by simp [plateauAbsDev, hv]) c ξ
  have hbound := four_lift_trigonometric_pair_le E hG4 S w α η hnz hc ξ
  simp_rw [← hfreq_exp] at hbound
  rw [← h4, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num] at hbound
  have hI_L1 : ∑ mb ∈ I, ‖((coeff1 mb : ℝ) : ℂ)‖ = plateauAbsMean M₀ := plateauAbsOsc_coeff_L1_eq hM
  have hmean_nn : 0 ≤ plateauAbsMean M₀ := by
    rw [← hI_L1]; exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hL1_z : ∑ mb ∈ I, ‖w (Sum.inl mb)‖ = plateauAbsMean M₀ ^ 2 := by
    have hpt : ∀ mb ∈ I, ‖w (Sum.inl mb)‖ = plateauAbsMean M₀ * ‖((coeff1 mb : ℝ) : ℂ)‖ := fun mb _ => by
      dsimp only [w]
      rw [Complex.ofReal_mul, Complex.ofReal_neg, norm_mul, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg hmean_nn]
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, hI_L1]; ring
  have hL1_nz : ∑ r ∈ I.disjSum (I ×ˢ I), ‖w (Sum.inr r)‖ = 2 * plateauAbsMean M₀ ^ 2 := by
    rw [Finset.sum_disjSum]
    have h1 : ∑ mb ∈ I, ‖w (Sum.inr (Sum.inl mb))‖ = plateauAbsMean M₀ ^ 2 := by
      have hpt : ∀ mb ∈ I, ‖w (Sum.inr (Sum.inl mb))‖ = ‖w (Sum.inl mb)‖ := fun mb _ => rfl
      rw [Finset.sum_congr rfl hpt, hL1_z]
    have h2 : ∑ p_mb ∈ I ×ˢ I, ‖w (Sum.inr (Sum.inr p_mb))‖ = plateauAbsMean M₀ ^ 2 := by
      rw [Finset.sum_product]
      have hpt : ∀ mb₁ ∈ I, ∑ mb₂ ∈ I, ‖w (Sum.inr (Sum.inr (mb₁, mb₂)))‖ =
          ‖((coeff1 mb₁ : ℝ) : ℂ)‖ * plateauAbsMean M₀ := fun mb₁ _ => by
        have hmul : ∀ mb₂ ∈ I, ‖w (Sum.inr (Sum.inr (mb₁, mb₂)))‖ =
            ‖((coeff1 mb₁ : ℝ) : ℂ)‖ * ‖((coeff1 mb₂ : ℝ) : ℂ)‖ := fun mb₂ _ => by
          dsimp only [w]; rw [Complex.ofReal_mul, norm_mul]
        rw [Finset.sum_congr rfl hmul, ← Finset.mul_sum, hI_L1]
      rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul, hI_L1]; ring
    linarith
  have hη_z : ∀ mb : ℕ × Bool, η (Sum.inl mb) = 0 := fun _ => rfl
  have hη_nz_r : ∀ r ∈ I.disjSum (I ×ˢ I), η (Sum.inr r) ≠ 0 := fun r hr => by
    rcases r with mb | ⟨mb₁, mb₂⟩
    · have hmb : mb ∈ I := by simpa using hr
      have hm := Finset.mem_Icc.mp (Finset.mem_product.mp hmb).1
      exact natCast_signed_ne_zero hm.1 (lt_of_le_of_lt hm.2 hM_p) mb.2
    · have hmb : (mb₁, mb₂) ∈ I ×ˢ I := by simpa using hr
      have hm := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp hmb).2).1
      exact natCast_signed_ne_zero hm.1 (lt_of_le_of_lt hm.2 hM_p) mb₂.2
  have hS_val : ∑ i ∈ S, ∑ j ∈ S, ‖w i‖ * ‖w j‖ * (if η i ≠ 0 ∨ η j ≠ 0 then (14 : ℝ) else 12) =
      124 * plateauAbsMean M₀ ^ 4 := by
    let R := I.disjSum (I ×ˢ I)
    have hS_eq : S = I.disjSum R := rfl
    rw [hS_eq, Finset.sum_disjSum]
    simp_rw [Finset.sum_disjSum]
    have hzz : ∑ i ∈ I, ∑ j ∈ I, ‖w (Sum.inl i)‖ * ‖w (Sum.inl j)‖ *
        (if η (Sum.inl i) ≠ 0 ∨ η (Sum.inl j) ≠ 0 then (14 : ℝ) else 12) =
        12 * plateauAbsMean M₀ ^ 4 := by
      have hpt : ∀ i ∈ I, ∀ j ∈ I,
          ‖w (Sum.inl i)‖ * ‖w (Sum.inl j)‖ * (if η (Sum.inl i) ≠ 0 ∨ η (Sum.inl j) ≠ 0 then (14 : ℝ) else 12) =
          12 * (‖w (Sum.inl i)‖ * ‖w (Sum.inl j)‖) := fun i _ j _ => by simp [hη_z]; ring
      rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hpt i hi j hj]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hL1_z]; ring
    have hzn : ∑ i ∈ I, ∑ j ∈ R, ‖w (Sum.inl i)‖ * ‖w (Sum.inr j)‖ *
        (if η (Sum.inl i) ≠ 0 ∨ η (Sum.inr j) ≠ 0 then (14 : ℝ) else 12) =
        28 * plateauAbsMean M₀ ^ 4 := by
      have hpt : ∀ i ∈ I, ∀ j ∈ R,
          ‖w (Sum.inl i)‖ * ‖w (Sum.inr j)‖ * (if η (Sum.inl i) ≠ 0 ∨ η (Sum.inr j) ≠ 0 then (14 : ℝ) else 12) =
          14 * (‖w (Sum.inl i)‖ * ‖w (Sum.inr j)‖) := fun i _ j hj => by
        rw [ite_eq_left (Or.inr (hη_nz_r j hj))]; ring
      rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hpt i hi j hj]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hL1_z]; dsimp only [R]; rw [hL1_nz]; ring
    have hnz_s : ∑ i ∈ R, ∑ j ∈ I, ‖w (Sum.inr i)‖ * ‖w (Sum.inl j)‖ *
        (if η (Sum.inr i) ≠ 0 ∨ η (Sum.inl j) ≠ 0 then (14 : ℝ) else 12) =
        28 * plateauAbsMean M₀ ^ 4 := by
      have hpt : ∀ i ∈ R, ∀ j ∈ I,
          ‖w (Sum.inr i)‖ * ‖w (Sum.inl j)‖ * (if η (Sum.inr i) ≠ 0 ∨ η (Sum.inl j) ≠ 0 then (14 : ℝ) else 12) =
          14 * (‖w (Sum.inr i)‖ * ‖w (Sum.inl j)‖) := fun i hi j _ => by
        rw [ite_eq_left (Or.inl (hη_nz_r i hi))]; ring
      rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hpt i hi j hj]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hL1_z]; dsimp only [R]; rw [hL1_nz]; ring
    have hnn_s : ∑ i ∈ R, ∑ j ∈ R, ‖w (Sum.inr i)‖ * ‖w (Sum.inr j)‖ *
        (if η (Sum.inr i) ≠ 0 ∨ η (Sum.inr j) ≠ 0 then (14 : ℝ) else 12) =
        56 * plateauAbsMean M₀ ^ 4 := by
      have hpt : ∀ i ∈ R, ∀ j ∈ R,
          ‖w (Sum.inr i)‖ * ‖w (Sum.inr j)‖ * (if η (Sum.inr i) ≠ 0 ∨ η (Sum.inr j) ≠ 0 then (14 : ℝ) else 12) =
          14 * (‖w (Sum.inr i)‖ * ‖w (Sum.inr j)‖) := fun i hi j _ => by
        rw [ite_eq_left (Or.inl (hη_nz_r i hi))]; ring
      rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hpt i hi j hj]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; dsimp only [R]; rw [hL1_nz]; ring
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hzz, hzn, hnz_s, hnn_s]; ring
  rw [hS_val] at hbound
  linarith

/-- Exact 16-lift 4-shift correlation bound for Raph-Levien `plateauVal E`:
`‖∑ x, e_p(ξ x) ∏_{i : Fin 4} plateauVal E (x + s i)‖ ≤ (13 / 2) * (121 / 100)^4 * √p`! -/
theorem complete_4shift_plateau_corr_le {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (E : PrimeWeierstrassFixedGen p n) (h4 : HasLangSheaf4ShiftBound E)
    (s : Fin 4 → ZMod p) (hs : Function.Injective s) (ξ : ZMod p) :
    ‖∑ x : ZMod p, (ZMod.stdAddChar (ξ * x) : ℂ) * ∏ i : Fin 4, (plateauVal E (x + s i) : ℂ)‖ ≤
      (13 / 2 : ℝ) * (121 / 100 : ℝ) ^ 4 * Real.sqrt (p : ℝ) := by
  let boxK : Finset (Fin 4 → ℕ) := Fintype.piFinset fun _ => Finset.Icc 1 (n - 1)
  have h16lift : 16 * ∑ x : ZMod p, (ZMod.stdAddChar (ξ * x) : ℂ) * ∏ i : Fin 4, (plateauVal E (x + s i) : ℂ) =
      ∑ k ∈ boxK,
        if ∀ i, E.ptX (k i) - s i = E.ptX (k 0) - s 0 then
          (ZMod.stdAddChar (ξ * (E.ptX (k 0) - s 0)) : ℂ) *
          ∏ i : Fin 4, ((plateauMask n (k i : ZMod n) * plateauMask p (E.ptY (k i)) : ℝ) : ℂ)
        else 0 := by
    have hfib : ∀ x : ZMod p,
        16 * ((ZMod.stdAddChar (ξ * x) : ℂ) * ∏ i : Fin 4, (plateauVal E (x + s i) : ℂ)) =
        ∑ k ∈ boxK.filter (fun k => ∀ i, E.ptX (k i) = x + s i),
          (ZMod.stdAddChar (ξ * x) : ℂ) *
          ∏ i : Fin 4, ((plateauMask n (k i : ZMod n) * plateauMask p (E.ptY (k i)) : ℝ) : ℂ) := fun x => by
      have hset : boxK.filter (fun k => ∀ i, E.ptX (k i) = x + s i) =
          Fintype.piFinset fun i => (Finset.Icc 1 (n - 1)).filter (fun t => E.ptX t = x + s i) := by
        ext k; simp [boxK, Fintype.mem_piFinset, Finset.mem_filter, forall_and]
      rw [hset, ← Finset.mul_sum]
      have hps : (∑ k ∈ Fintype.piFinset (fun i : Fin 4 => (Finset.Icc 1 (n - 1)).filter (fun t => E.ptX t = x + s i)),
            ∏ i : Fin 4, ((plateauMask n (k i : ZMod n) * plateauMask p (E.ptY (k i)) : ℝ) : ℂ)) =
          ∏ i : Fin 4, ∑ t ∈ (Finset.Icc 1 (n - 1)).filter (fun t => E.ptX t = x + s i),
            ((plateauMask n (t : ZMod n) * plateauMask p (E.ptY t) : ℝ) : ℂ) :=
        (Finset.prod_univ_sum (t := fun i : Fin 4 => (Finset.Icc 1 (n - 1)).filter (fun t => E.ptX t = x + s i))
          (f := fun _ t => ((plateauMask n (t : ZMod n) * plateauMask p (E.ptY t) : ℝ) : ℂ))).symm
      rw [hps]
      have hfac : ∀ i : Fin 4,
          (∑ t ∈ (Finset.Icc 1 (n - 1)).filter (fun t => E.ptX t = x + s i),
            ((plateauMask n (t : ZMod n) * plateauMask p (E.ptY t) : ℝ) : ℂ)) =
          2 * (plateauVal E (x + s i) : ℂ) := fun i => by
        rw [ptX_preimage_eq_pair E (x + s i)]
        by_cases hv : E.isValidX (x + s i)
        · simp only [hv, ↓reduceIte]
          obtain ⟨hne, hval⟩ := plateau_two_lifts_exact E 0 hv
          rw [Finset.sum_pair hne, (hval _ (by simp)).1, (hval _ (by simp)).1]; ring
        · simp [plateauVal, hv]
      simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring
    rw [Finset.mul_sum]
    calc ∑ x : ZMod p, 16 * ((ZMod.stdAddChar (ξ * x) : ℂ) * ∏ i : Fin 4, (plateauVal E (x + s i) : ℂ))
        = ∑ x : ZMod p, ∑ k ∈ boxK.filter (fun k => ∀ i, E.ptX (k i) = x + s i),
            (ZMod.stdAddChar (ξ * x) : ℂ) *
            ∏ i : Fin 4, ((plateauMask n (k i : ZMod n) * plateauMask p (E.ptY (k i)) : ℝ) : ℂ) :=
          Finset.sum_congr rfl fun x _ => hfib x
      _ = ∑ x : ZMod p, ∑ k ∈ boxK,
            if ∀ i, E.ptX (k i) = x + s i then
              (ZMod.stdAddChar (ξ * x) : ℂ) *
              ∏ i : Fin 4, ((plateauMask n (k i : ZMod n) * plateauMask p (E.ptY (k i)) : ℝ) : ℂ)
            else 0 := Finset.sum_congr rfl fun x _ => Finset.sum_filter _ _
      _ = ∑ k ∈ boxK, ∑ x : ZMod p,
            if ∀ i, E.ptX (k i) = x + s i then
              (ZMod.stdAddChar (ξ * x) : ℂ) *
              ∏ i : Fin 4, ((plateauMask n (k i : ZMod n) * plateauMask p (E.ptY (k i)) : ℝ) : ℂ)
            else 0 := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun k _ => by
          by_cases hcond : ∀ i, E.ptX (k i) - s i = E.ptX (k 0) - s 0
          · rw [ite_eq_left hcond, Finset.sum_eq_single (E.ptX (k 0) - s 0)]
            · exact ite_eq_left fun i => by rw [← hcond i, sub_add_cancel]
            · intro x _ hne
              exact ite_eq_right fun hall => hne (eq_sub_of_add_eq (hall 0).symm)
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [ite_eq_right hcond]
            refine Finset.sum_eq_zero fun x _ => ite_eq_right fun hall => hcond fun i => ?_
            rw [hall i, hall 0]; ring
  let w : Fin 4 × Fin 4 → ℂ := fun b => plateauCoeff1D b.1 * plateauCoeff1D b.2
  let α : Fin 4 × Fin 4 → ZMod n := fun b => plateauFreq1D n b.1
  let η : Fin 4 × Fin 4 → ZMod p := fun b => plateauFreq1D p b.2
  have hfreq1 : ∀ t : ℕ,
      ((plateauMask n (t : ZMod n) * plateauMask p (E.ptY t) : ℝ) : ℂ) =
      ∑ b : Fin 4 × Fin 4, w b * (ZMod.stdAddChar (η b * E.ptY t) : ℂ) * (ZMod.stdAddChar (α b * (t : ZMod n)) : ℂ) := fun t => by
    rw [Complex.ofReal_mul, plateauMask_eq_exp E.hn_odd (t : ZMod n), plateauMask_eq_exp E.hp_odd (E.ptY t)]
    dsimp only [w, α, η]; rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j₂ _ => by ring
  have hprod4 : ∀ k : Fin 4 → ℕ,
      (∏ i : Fin 4, ((plateauMask n (k i : ZMod n) * plateauMask p (E.ptY (k i)) : ℝ) : ℂ)) =
      ∑ b : Fin 4 → Fin 4 × Fin 4, (∏ i : Fin 4, w (b i)) *
        (ZMod.stdAddChar (∑ i : Fin 4, η (b i) * E.ptY (k i)) : ℂ) *
        (ZMod.stdAddChar (∑ i : Fin 4, α (b i) * (k i : ZMod n)) : ℂ) := fun k => by
    simp_rw [hfreq1]; rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [local_stdAddChar_sum, local_stdAddChar_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  have hswap : (∑ k ∈ boxK,
        if ∀ i, E.ptX (k i) - s i = E.ptX (k 0) - s 0 then
          (ZMod.stdAddChar (ξ * (E.ptX (k 0) - s 0)) : ℂ) *
          ∏ i : Fin 4, ((plateauMask n (k i : ZMod n) * plateauMask p (E.ptY (k i)) : ℝ) : ℂ)
        else 0) =
      ∑ b : Fin 4 → Fin 4 × Fin 4, (∏ i : Fin 4, w (b i)) *
        ∑ k ∈ boxK,
          if ∀ i, E.ptX (k i) - s i = E.ptX (k 0) - s 0 then
            (ZMod.stdAddChar (ξ * (E.ptX (k 0) - s 0) + ∑ i : Fin 4, η (b i) * E.ptY (k i)) : ℂ) *
            (ZMod.stdAddChar (∑ i : Fin 4, α (b i) * (k i : ZMod n)) : ℂ)
          else 0 := by
    have hpt : ∀ k : Fin 4 → ℕ,
        (if ∀ i, E.ptX (k i) - s i = E.ptX (k 0) - s 0 then
          (ZMod.stdAddChar (ξ * (E.ptX (k 0) - s 0)) : ℂ) *
          ∏ i : Fin 4, ((plateauMask n (k i : ZMod n) * plateauMask p (E.ptY (k i)) : ℝ) : ℂ)
        else 0) =
        ∑ b : Fin 4 → Fin 4 × Fin 4, (∏ i : Fin 4, w (b i)) *
          (if ∀ i, E.ptX (k i) - s i = E.ptX (k 0) - s 0 then
            (ZMod.stdAddChar (ξ * (E.ptX (k 0) - s 0) + ∑ i : Fin 4, η (b i) * E.ptY (k i)) : ℂ) *
            (ZMod.stdAddChar (∑ i : Fin 4, α (b i) * (k i : ZMod n)) : ℂ)
          else 0) := fun k => by
      split_ifs
      · rw [hprod4 k, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
        rw [AddChar.map_add_eq_mul]; ring
      · simp
    simp_rw [hpt]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
  have hη_nz : ∀ b : Fin 4 × Fin 4, η b ≠ 0 := fun b => plateauFreq1D_ne_zero E.hp_odd E.hp5 b.2
  have hL1_w : ∑ b : Fin 4 × Fin 4, ‖w b‖ = 121 / 100 := by
    dsimp only [w]; rw [Fintype.sum_prod_type]
    have hmul : ∀ j₁ : Fin 4, ∑ j₂ : Fin 4, ‖plateauCoeff1D j₁ * plateauCoeff1D j₂‖ =
        ‖plateauCoeff1D j₁‖ * (11 / 10 : ℝ) := fun j₁ => by
      simp_rw [norm_mul, ← Finset.mul_sum, plateauCoeff1D_L1]
    simp_rw [hmul, ← Finset.sum_mul, plateauCoeff1D_L1]; norm_num
  have hL1_4 : ∑ b : Fin 4 → Fin 4 × Fin 4, ∏ i : Fin 4, ‖w (b i)‖ = (121 / 100 : ℝ) ^ 4 := by
    rw [← Fintype.prod_sum (fun (_ : Fin 4) (b : Fin 4 × Fin 4) => ‖w b‖)]
    simp [hL1_w]; norm_num
  have hbound : 16 * ‖∑ x : ZMod p, (ZMod.stdAddChar (ξ * x) : ℂ) * ∏ i : Fin 4, (plateauVal E (x + s i) : ℂ)‖ ≤
      (121 / 100 : ℝ) ^ 4 * (104 * Real.sqrt (p : ℝ)) := by
    rw [show (16 : ℝ) * ‖∑ x : ZMod p, (ZMod.stdAddChar (ξ * x) : ℂ) * ∏ i : Fin 4, (plateauVal E (x + s i) : ℂ)‖ =
        ‖16 * ∑ x : ZMod p, (ZMod.stdAddChar (ξ * x) : ℂ) * ∏ i : Fin 4, (plateauVal E (x + s i) : ℂ)‖ by
      rw [norm_mul, show ‖(16 : ℂ)‖ = 16 by norm_num]]
    rw [h16lift, hswap]
    calc ‖∑ b : Fin 4 → Fin 4 × Fin 4, _‖
        ≤ ∑ b : Fin 4 → Fin 4 × Fin 4, ‖(∏ i : Fin 4, w (b i)) *
            ∑ k ∈ boxK,
              if ∀ i, E.ptX (k i) - s i = E.ptX (k 0) - s 0 then
                (ZMod.stdAddChar (ξ * (E.ptX (k 0) - s 0) + ∑ i : Fin 4, η (b i) * E.ptY (k i)) : ℂ) *
                (ZMod.stdAddChar (∑ i : Fin 4, α (b i) * (k i : ZMod n)) : ℂ)
              else 0‖ := norm_sum_le _ _
      _ ≤ ∑ b : Fin 4 → Fin 4 × Fin 4, (∏ i : Fin 4, ‖w (b i)‖) * (104 * Real.sqrt (p : ℝ)) := by
          refine Finset.sum_le_sum fun b _ => ?_
          rw [norm_mul, norm_prod]
          refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
          have hηvec : (fun i : Fin 4 => η (b i)) ≠ 0 := fun h0 => hη_nz (b 0) (congrFun h0 0)
          have hb := h4 s hs (fun i => α (b i)) ξ (fun i => η (b i)) (Or.inr (Or.inr hηvec))
          simpa only [hηvec, ne_eq, not_false_eq_true, ↓reduceIte] using hb
      _ = (121 / 100 : ℝ) ^ 4 * (104 * Real.sqrt (p : ℝ)) := by
          rw [← Finset.sum_mul, hL1_4]
  linarith

/-- Peak-scaled mixed-radix box-norm bound (`|g x| ≤ B` cuts collision terms by `B^(2^(d+1))`!). -/
theorem mixedRadixD_boxDNormPow_le_bound {p d : ℕ} [Fact p.Prime]
    (b : Fin (d + 1) → ℕ) (hbound : 2 ^ (∑ j : Fin (d + 1), b j) < p)
    (g : ZMod p → ℝ) {B : ℝ} (hB_pos : 0 < B) (hgB : ∀ x, |g x| ≤ B)
    {C_corr : ℝ}
    (hcorr : ∀ s : (Fin d → Bool) → ZMod p, Function.Injective s →
      |∑ z : Fin (2 ^ (b (Fin.last d))), ∏ ε : Fin d → Bool, g ((z.val : ZMod p) + s ε)| ≤ C_corr) :
    boxDNormPow (d := d) (X := fun j => Fin (2 ^ (b j))) (fun x => (g (mixedRadixX p b x) : ℂ)) ≤
      B ^ (2 ^ (d + 1)) * (∑ j : Fin d, ((2 ^ (b j.castSucc) : ℕ) : ℝ)⁻¹) +
      (C_corr / ((2 ^ (b (Fin.last d)) : ℕ) : ℝ)) ^ 2 := by
  let g1 : ZMod p → ℝ := fun x => B⁻¹ * g x
  have hg1 : ∀ x, |g1 x| ≤ 1 := fun x => by
    dsimp only [g1]; rw [abs_mul, abs_inv, abs_of_pos hB_pos]
    exact (mul_le_mul_of_nonneg_left (hgB x) (inv_nonneg.mpr hB_pos.le)).trans (by rw [inv_mul_cancel₀ hB_pos.ne'])
  have hcorr1 : ∀ s : (Fin d → Bool) → ZMod p, Function.Injective s →
      |∑ z : Fin (2 ^ (b (Fin.last d))), ∏ ε : Fin d → Bool, g1 ((z.val : ZMod p) + s ε)| ≤
        (B⁻¹) ^ (2 ^ d) * C_corr := fun s hs => by
    have hpull : ∀ z : Fin (2 ^ (b (Fin.last d))),
        ∏ ε : Fin d → Bool, g1 ((z.val : ZMod p) + s ε) =
        (B⁻¹) ^ (2 ^ d) * ∏ ε : Fin d → Bool, g ((z.val : ZMod p) + s ε) := fun z => by
      dsimp only [g1]; rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    simp_rw [hpull]; rw [← Finset.mul_sum, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hB_pos.le) _)]
    exact mul_le_mul_of_nonneg_left (hcorr s hs) (pow_nonneg (inv_nonneg.mpr hB_pos.le) _)
  have hscaled := mixedRadixD_boxDNormPow_le b hbound g1 hg1 hcorr1
  have hrel : boxDNormPow (d := d) (X := fun j => Fin (2 ^ (b j))) (fun x => (g1 (mixedRadixX p b x) : ℂ)) =
      (B⁻¹) ^ (2 ^ (d + 1)) * boxDNormPow (d := d) (X := fun j => Fin (2 ^ (b j))) (fun x => (g (mixedRadixX p b x) : ℂ)) := by
    rw [boxDNormPow_real_eq_cube_avg (d := d) (X := fun j => Fin (2 ^ (b j))) (fun x => g1 (mixedRadixX p b x)),
      boxDNormPow_real_eq_cube_avg (d := d) (X := fun j => Fin (2 ^ (b j))) (fun x => g (mixedRadixX p b x))]
    have hinner : ∀ u0 u1 : (∀ j : Fin d, Fin (2 ^ (b j.castSucc))),
        (((Fintype.card (Fin (2 ^ (b (Fin.last d)))) : ℝ)⁻¹ *
          ∑ z : Fin (2 ^ (b (Fin.last d))),
            ∏ ε : Fin d → Bool, g1 (mixedRadixX p b (Fin.snoc (fun j => if ε j then u1 j else u0 j) z))) ^ 2) =
        (B⁻¹) ^ (2 ^ (d + 1)) *
        (((Fintype.card (Fin (2 ^ (b (Fin.last d)))) : ℝ)⁻¹ *
          ∑ z : Fin (2 ^ (b (Fin.last d))),
            ∏ ε : Fin d → Bool, g (mixedRadixX p b (Fin.snoc (fun j => if ε j then u1 j else u0 j) z))) ^ 2) := fun u0 u1 => by
      have hp : ∀ z : Fin (2 ^ (b (Fin.last d))),
          ∏ ε : Fin d → Bool, g1 (mixedRadixX p b (Fin.snoc (fun j => if ε j then u1 j else u0 j) z)) =
          (B⁻¹) ^ (2 ^ d) * ∏ ε : Fin d → Bool, g (mixedRadixX p b (Fin.snoc (fun j => if ε j then u1 j else u0 j) z)) := fun z => by
        dsimp only [g1]; rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      simp_rw [hp, ← Finset.mul_sum]
      rw [show (Fintype.card (Fin (2 ^ (b (Fin.last d)))) : ℝ)⁻¹ *
          ((B⁻¹) ^ (2 ^ d) * ∑ z, ∏ ε : Fin d → Bool, g (mixedRadixX p b (Fin.snoc (fun j => if ε j then u1 j else u0 j) z))) =
          (B⁻¹) ^ (2 ^ d) * ((Fintype.card (Fin (2 ^ (b (Fin.last d)))) : ℝ)⁻¹ *
          ∑ z, ∏ ε : Fin d → Bool, g (mixedRadixX p b (Fin.snoc (fun j => if ε j then u1 j else u0 j) z))) by ring]
      rw [mul_pow, ← pow_mul, show 2 ^ d * 2 = 2 ^ (d + 1) by ring]
    simp_rw [hinner, ← Finset.mul_sum]; ring
  rw [hrel] at hscaled
  have hmul := mul_le_mul_of_nonneg_left hscaled (pow_nonneg hB_pos.le (2 ^ (d + 1)))
  have hinv_cancel : B ^ (2 ^ (d + 1)) * (B⁻¹) ^ (2 ^ (d + 1)) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hB_pos.ne', one_pow]
  have hterm2 : B ^ (2 ^ (d + 1)) * ((B⁻¹) ^ (2 ^ d) * C_corr / ((2 ^ (b (Fin.last d)) : ℕ) : ℝ)) ^ 2 =
      (C_corr / ((2 ^ (b (Fin.last d)) : ℕ) : ℝ)) ^ 2 := by
    rw [mul_div_assoc, mul_pow, ← pow_mul, show 2 ^ d * 2 = 2 ^ (d + 1) by ring, ← mul_assoc, hinv_cancel, one_mul]
  rw [← mul_assoc, hinv_cancel, one_mul, mul_add, hterm2] at hmul
  exact hmul

/-- Helper: certified operator norms for Raph-Levien `plateauVal E` on `secp256k1` `(197, 58)` under `hG4` ONLY (ZERO `E1`!):
`HasOpNormLe T_mat ((1382/10^12) √L)`, `HasOpNormLe D_mat ((1095/10^12) √L)`, `HasOpNormLe chi_mat ((2093/10^12) √L)`. -/
private lemma secp256k1_raphLevien_ops_G4_only_197_58
    (E : PrimeWeierstrassFixedGen Secp256k1.p Secp256k1.n)
    (hG4 : HasLangSheafGenus4Bound E) :
    HasOpNormLe (Matrix.of fun (u : Fin (2 ^ 197)) (v : Fin (2 ^ 58)) => plateauVal E (boxX Secp256k1.p 197 58 u v))
      ((1382 / 10 ^ 12 : ℝ) * Real.sqrt ((2 ^ 197 : ℝ) * (2 ^ 58 : ℝ))) ∧
    HasOpNormLe (Matrix.of fun (u : Fin (2 ^ 197)) (v : Fin (2 ^ 58)) => plateauAbsDev E 10000 (boxX Secp256k1.p 197 58 u v))
      ((1095 / 10 ^ 12 : ℝ) * Real.sqrt ((2 ^ 197 : ℝ) * (2 ^ 58 : ℝ))) ∧
    HasOpNormLe (chiMat Secp256k1.p E.a_c E.b_c 197 58)
      ((2093 / 10 ^ 12 : ℝ) * Real.sqrt ((2 ^ 197 : ℝ) * (2 ^ 58 : ℝ))) := by
  obtain ⟨hp_lo, _, _, _, hsqP, _, _, hPoff58, hPstar58, _, _, _, _, _, _⟩ := secp256k1_common_enclosures
  obtain ⟨hQ_lo, hQ_hi⟩ := plateauAbsMean_bounds_10000
  have hQ_nn : 0 ≤ plateauAbsMean 10000 := le_trans (by norm_num) hQ_lo
  have hQ_sq : plateauAbsMean 10000 ^ 2 ≤ 81 / 100 := by nlinarith
  have hQ_ge : (81 / 100 : ℝ) - plateauAbsMean 10000 ^ 2 ≤ plateauAbsMean 10000 ^ 2 := by nlinarith
  have hQ4_hi : plateauAbsMean 10000 ^ 4 ≤ (65781 / 100000 : ℝ) ^ 4 := by
    have h2 : plateauAbsMean 10000 ^ 2 ≤ (65781 / 100000 : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hbd : 2 ^ (197 + 58) < Secp256k1.p := hp_lo
  have h2Yp : 2 * 2 ^ 58 < Secp256k1.p := by omega
  have hdivP : (2 ^ 197 : ℝ) / (Secp256k1.p : ℝ) ≤ 1 / (2 ^ 58 : ℝ) := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (by positivity)]
    have : 2 ^ 197 * 2 ^ 58 ≤ Secp256k1.p := by rw [← pow_add]; omega
    exact_mod_cast this
  have hPfull : PoffStar Secp256k1.p (2 ^ 58) + (2 ^ 197 : ℝ) / (Secp256k1.p : ℝ) ≤ 889 / 10 + 1 / (2 ^ 58 : ℝ) := by linarith
  have hdiagV : ∀ I : Finset (ZMod Secp256k1.p), IsArithProgression I → I.card = 2 ^ 197 →
      ∑ x ∈ I, (if E.isValidX x then (1 : ℝ) else 0) ≤
        (2 ^ 197 : ℝ) / 2 + (3 / 2 : ℝ) * (2 ^ 128 : ℝ) * (894 / 10 : ℝ) := fun I hI hcard => by
    have h1 := col_valid_sum_le E (by decide : 2 ≤ 58) hbd h2Yp hI hcard
    have hPnn : 0 ≤ PStar Secp256k1.p (2 ^ 58) := by
      unfold PStar PoffStar
      have hgt : 1 ≤ 2 * (Secp256k1.p : ℝ) / ((2 ^ 58 : ℕ) : ℝ) := by
        rw [one_le_div (by positivity)]; exact_mod_cast (by omega : 2 ^ 58 ≤ 2 * Secp256k1.p)
      have := Real.log_nonneg hgt; positivity
    have hmul := mul_le_mul hsqP hPstar58 hPnn (by positivity)
    linarith
  refine ⟨?_, ?_, (secp256k1_pairedSine_ops_G4_only_197_58 E hG4).2.2⟩
  · have hOp := boxX_mat_hasOpNormLe_of_complete_corr (p := Secp256k1.p) (a := 197) (b := 58)
      E.hp5 (by decide) hbd h2Yp (plateauVal E)
      (D_col := (81 / 100 : ℝ) ^ 2 * ((2 ^ 197 : ℝ) / 2 + (3 / 2 : ℝ) * (2 ^ 128 : ℝ) * (894 / 10 : ℝ)))
      (C_off := (7 / 2 : ℝ) * (121 / 100 : ℝ) ^ 2 * (2 ^ 128 : ℝ)) (by positivity) (by positivity)
      (fun I hI hcard => by
        calc ∑ x ∈ I, plateauVal E x ^ 2
            ≤ ∑ x ∈ I, (81 / 100 : ℝ) ^ 2 * (if E.isValidX x then (1 : ℝ) else 0) :=
              Finset.sum_le_sum fun x _ => by
                have h1 := (plateau_pointwise_identities E (by decide : 1 ≤ 10000) hQ_sq hQ_ge x).2.1
                have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
                rw [sq_abs] at hsq; split_ifs at hsq ⊢ <;> norm_num at hsq ⊢ <;> linarith
          _ = (81 / 100 : ℝ) ^ 2 * ∑ x ∈ I, (if E.isValidX x then (1 : ℝ) else 0) :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left (hdiagV I hI hcard) (by positivity))
      (fun c hc ξ => (complete_plateau_corr_le E hG4 (by decide : 5 ≤ Secp256k1.n) hc ξ).trans
        (mul_le_mul_of_nonneg_left hsqP (by positivity)))
    refine hasOpNormLe_of_sq_norm_bound (by norm_num) hOp ?_
    have hstep := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hPfull (by positivity : (0 : ℝ) ≤ (7 / 2 : ℝ) * (121 / 100 : ℝ) ^ 2 * (2 ^ 128 : ℝ)))
      (by positivity : (0 : ℝ) ≤ (2 ^ 58 : ℝ))
    linarith [show (81 / 100 : ℝ) ^ 2 * ((2 ^ 197 : ℝ) / 2 + (3 / 2 : ℝ) * (2 ^ 128 : ℝ) * (894 / 10 : ℝ)) +
        (2 ^ 58 : ℝ) * (((7 / 2 : ℝ) * (121 / 100 : ℝ) ^ 2 * (2 ^ 128 : ℝ)) * (889 / 10 + 1 / (2 ^ 58 : ℝ))) ≤
        (1382 / 10 ^ 12 : ℝ) ^ 2 * ((2 ^ 197 : ℝ) * (2 ^ 58 : ℝ)) by norm_num]
  · have hOp := boxX_mat_hasOpNormLe_of_complete_corr (p := Secp256k1.p) (a := 197) (b := 58)
      E.hp5 (by decide) hbd h2Yp (plateauAbsDev E 10000)
      (D_col := (65781 / 100000 : ℝ) ^ 4 * ((2 ^ 197 : ℝ) / 2 + (3 / 2 : ℝ) * (2 ^ 128 : ℝ) * (894 / 10 : ℝ)))
      (C_off := 31 * (65781 / 100000 : ℝ) ^ 4 * (2 ^ 128 : ℝ)) (by positivity) (by positivity)
      (fun I hI hcard => by
        calc ∑ x ∈ I, plateauAbsDev E 10000 x ^ 2
            ≤ ∑ x ∈ I, (65781 / 100000 : ℝ) ^ 4 * (if E.isValidX x then (1 : ℝ) else 0) :=
              Finset.sum_le_sum fun x _ =>
                ((plateau_pointwise_identities E (by decide : 1 ≤ 10000) hQ_sq hQ_ge x).2.2.2).trans
                  (mul_le_mul_of_nonneg_right hQ4_hi (by split_ifs <;> norm_num))
          _ = (65781 / 100000 : ℝ) ^ 4 * ∑ x ∈ I, (if E.isValidX x then (1 : ℝ) else 0) :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left (hdiagV I hI hcard) (by positivity))
      (fun c hc ξ => (complete_plateauAbsDev_corr_le E hG4 (by decide : 1 ≤ 10000)
        (by decide : 10000 + 1 < Secp256k1.n) (by decide : 10000 + 1 < Secp256k1.p) hc ξ).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hQ4_hi (by norm_num)) hsqP (Real.sqrt_nonneg _) (by positivity)))
    refine hasOpNormLe_of_sq_norm_bound (by norm_num) hOp ?_
    have hstep := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hPfull (by positivity : (0 : ℝ) ≤ 31 * (65781 / 100000 : ℝ) ^ 4 * (2 ^ 128 : ℝ)))
      (by positivity : (0 : ℝ) ≤ (2 ^ 58 : ℝ))
    linarith [show (65781 / 100000 : ℝ) ^ 4 * ((2 ^ 197 : ℝ) / 2 + (3 / 2 : ℝ) * (2 ^ 128 : ℝ) * (894 / 10 : ℝ)) +
        (2 ^ 58 : ℝ) * ((31 * (65781 / 100000 : ℝ) ^ 4 * (2 ^ 128 : ℝ)) * (889 / 10 + 1 / (2 ^ 58 : ℝ))) ≤
        (1095 / 10 ^ 12 : ℝ) ^ 2 * ((2 ^ 197 : ℝ) * (2 ^ 58 : ℝ)) by norm_num]

/-- `[ADVANCE]` **FLAGSHIP 6 — Bitcoin `secp256k1` Raph-Levien `c = 1/10` Plateau Floors under `HasLangSheafGenus4Bound` ONLY (ZERO `E1`!):**
Flattening the witness peak from `1.0` to `0.9` per factor (`B = 0.81` paired) strictly beats the pure paired sine on BOTH
`G4`-only `signRank` (`65.25M → 73.8M`, `+13.1%`) AND `G4`-only `THR_W ∘ RealLTF` (`5.20M → 5.65M`, `+8.7%`) on `(197, 58)`:
- **`73,800,000 ≤ signRank`** on `(197, 58)` (nearly `2×` Astra's `37M` projection, `34.4×` over Track 1!)
- **`5,650,000 ≤ C.weightSum`** (`THR_W ∘ RealLTF`) on `(197, 58)`!
- **`16 ≤ s`** (`THR_s ∘ THR`) on `(197, 58)`! -/
theorem secp256k1_raphLevien_G4_only_floors
    (E : PrimeWeierstrassFixedGen Secp256k1.p Secp256k1.n)
    (hG4 : HasLangSheafGenus4Bound E) :
    (∀ F : Fin (2 ^ 197) → Fin (2 ^ 58) → Bool,
      (∀ u v, E.isValidX (boxX Secp256k1.p 197 58 u v) → F u v = E.yEvenLsb (boxX Secp256k1.p 197 58 u v)) →
      73800000 ≤ signRank (boolSignMatrix F)) ∧
    (∀ {s : ℕ} (C : ThrOfLTF s (Fin (2 ^ 197)) (Fin (2 ^ 58))),
      (∀ u v, E.isValidX (boxX Secp256k1.p 197 58 u v) → C.eval u v = E.yEvenLsb (boxX Secp256k1.p 197 58 u v)) →
      5650000 ≤ C.weightSum) ∧
    (∀ {s : ℕ} (C : RealThrOfLTF s (Fin (2 ^ 197)) (Fin (2 ^ 58))),
      (∀ u v, E.isValidX (boxX Secp256k1.p 197 58 u v) → C.eval u v = E.yEvenLsb (boxX Secp256k1.p 197 58 u v)) →
      16 ≤ s) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hsc58, _⟩ := secp256k1_common_enclosures
  obtain ⟨hQ_lo, hQ_hi⟩ := plateauAbsMean_bounds_10000
  have hQ_nn : 0 ≤ plateauAbsMean 10000 := le_trans (by norm_num) hQ_lo
  have hQ_sq : plateauAbsMean 10000 ^ 2 ≤ 81 / 100 := by nlinarith
  have hQ_ge : (81 / 100 : ℝ) - plateauAbsMean 10000 ^ 2 ≤ plateauAbsMean 10000 ^ 2 := by nlinarith
  have hmu_lo : (65780 / 100000 : ℝ) ^ 2 / 2 ≤ plateauAbsMean 10000 ^ 2 / 2 := by nlinarith
  have hmu_hi : plateauAbsMean 10000 ^ 2 / 2 ≤ (65781 / 100000 : ℝ) ^ 2 / 2 := by nlinarith
  have hmu_pos : 0 < plateauAbsMean 10000 ^ 2 / 2 := lt_of_lt_of_le (by norm_num) hmu_lo
  obtain ⟨hOpT, hOpD, hOpChi⟩ := secp256k1_raphLevien_ops_G4_only_197_58 E hG4
  let M : Matrix (Fin (2 ^ 197)) (Fin (2 ^ 58)) ℝ :=
    Matrix.of fun u v => plateauVal E (boxX Secp256k1.p 197 58 u v)
  let Dmat : Matrix (Fin (2 ^ 197)) (Fin (2 ^ 58)) ℝ :=
    Matrix.of fun u v => plateauAbsDev E 10000 (boxX Secp256k1.p 197 58 u v)
  let Emat : Matrix (Fin (2 ^ 197)) (Fin (2 ^ 58)) ℝ :=
    (plateauAbsMean 10000 ^ 2 / 2) • chiMat Secp256k1.p E.a_c E.b_c 197 58 + Dmat
  set L : ℝ := (2 ^ 197 : ℝ) * (2 ^ 58 : ℝ)
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  have hsqL : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
  have hPart1 : ∀ F : Fin (2 ^ 197) → Fin (2 ^ 58) → Bool,
      (∀ u v, E.isValidX (boxX Secp256k1.p 197 58 u v) → F u v = E.yEvenLsb (boxX Secp256k1.p 197 58 u v)) →
      73800000 ≤ signRank (boolSignMatrix F) := by
    intro F hF
    have hOpE : HasOpNormLe Emat
        (((plateauAbsMean 10000 ^ 2 / 2) * (2093 / 10 ^ 12 : ℝ) + (1095 / 10 ^ 12 : ℝ)) * Real.sqrt L) := by
      have h1 := hasOpNormLe_add (hasOpNormLe_smul hmu_pos.le hOpChi) hOpD
      have heq : (plateauAbsMean 10000 ^ 2 / 2) * ((2093 / 10 ^ 12 : ℝ) * Real.sqrt L) +
          (1095 / 10 ^ 12 : ℝ) * Real.sqrt L =
          ((plateauAbsMean 10000 ^ 2 / 2) * (2093 / 10 ^ 12 : ℝ) + (1095 / 10 ^ 12 : ℝ)) * Real.sqrt L := by ring
      rwa [heq] at h1
    have hnn : ∀ u v, 0 ≤ M u v * boolSignMatrix F u v := fun u v => by
      simp only [M, Matrix.of_apply, boolSignMatrix]
      by_cases hv : E.isValidX (boxX Secp256k1.p 197 58 u v)
      · rw [hF u v hv]; exact (plateau_pointwise_identities E (by decide : 1 ≤ 10000) hQ_sq hQ_ge _).1
      · simp [plateauVal, hv]
    have hdec : ∀ u v, (plateauAbsMean 10000 ^ 2 / 2) + Emat u v ≤ M u v * boolSignMatrix F u v := fun u v => by
      have hMS : M u v * boolSignMatrix F u v = |M u v| := by
        have h1 := abs_of_nonneg (hnn u v)
        have hsb : |boolSignMatrix F u v| = 1 := by simp only [boolSignMatrix, Matrix.of_apply]; cases F u v <;> simp [boolSign]
        rw [abs_mul, hsb, mul_one] at h1; exact h1.symm
      rw [hMS]
      have h := (plateau_pointwise_identities E (by decide : 1 ≤ 10000) hQ_sq hQ_ge (boxX Secp256k1.p 197 58 u v)).2.2.1
      simp only [M, Emat, Dmat, chiMat, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      linarith only [h]
    have hSR := weighted_partial_to_total_signRank_lower (isSignMatrix_boolSignMatrix F) hmu_pos hOpT hOpE hnn hdec
    simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at hSR
    have hsq_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
    have hsum_le : (1382 / 10 ^ 12 : ℝ) + ((plateauAbsMean 10000 ^ 2 / 2) * (2093 / 10 ^ 12 : ℝ) + (1095 / 10 ^ 12 : ℝ)) ≤
        (1382 / 10 ^ 12 : ℝ) + (((65781 / 100000 : ℝ) ^ 2 / 2) * (2093 / 10 ^ 12 : ℝ) + (1095 / 10 ^ 12 : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_right hmu_hi (by norm_num : (0 : ℝ) ≤ 2093 / 10 ^ 12)
      linarith only [hm]
    have hfactor : (plateauAbsMean 10000 ^ 2 / 2) ≤ (signRank (boolSignMatrix F) : ℝ) *
        ((1382 / 10 ^ 12 : ℝ) + (((65781 / 100000 : ℝ) ^ 2 / 2) * (2093 / 10 ^ 12 : ℝ) + (1095 / 10 ^ 12 : ℝ))) := by
      have h1 : (plateauAbsMean 10000 ^ 2 / 2) * Real.sqrt L ≤
          ((signRank (boolSignMatrix F) : ℝ) *
            ((1382 / 10 ^ 12 : ℝ) + ((plateauAbsMean 10000 ^ 2 / 2) * (2093 / 10 ^ 12 : ℝ) + (1095 / 10 ^ 12 : ℝ)))) *
            Real.sqrt L := by dsimp only [L] at hSR ⊢; linarith
      exact (le_of_mul_le_mul_right h1 hsq_pos).trans (mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _))
    have hnum : (73800000 : ℝ) *
        ((1382 / 10 ^ 12 : ℝ) + (((65781 / 100000 : ℝ) ^ 2 / 2) * (2093 / 10 ^ 12 : ℝ) + (1095 / 10 ^ 12 : ℝ))) ≤
        (65780 / 100000 : ℝ) ^ 2 / 2 := by norm_num
    have hden_pos : (0 : ℝ) < (1382 / 10 ^ 12 : ℝ) +
        (((65781 / 100000 : ℝ) ^ 2 / 2) * (2093 / 10 ^ 12 : ℝ) + (1095 / 10 ^ 12 : ℝ)) := by norm_num
    exact_mod_cast le_of_mul_le_mul_right (hnum.trans (hmu_lo.trans hfactor)) hden_pos
  have hPart2 : ∀ {s : ℕ} (C : ThrOfLTF s (Fin (2 ^ 197)) (Fin (2 ^ 58))),
      (∀ u v, E.isValidX (boxX Secp256k1.p 197 58 u v) → C.eval u v = E.yEvenLsb (boxX Secp256k1.p 197 58 u v)) →
      5650000 ≤ C.weightSum := by
    intro s C hC
    have hbias : |∑ u : Fin (2 ^ 197), ∑ v : Fin (2 ^ 58), M u v| ≤ (1382 / 10 ^ 12 : ℝ) * L := by
      have h1 := abs_sum_matrix_le_of_hasOpNormLe hOpT
      simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at h1
      calc _ ≤ (1382 / 10 ^ 12 : ℝ) * Real.sqrt L * Real.sqrt L := h1
        _ = (1382 / 10 ^ 12 : ℝ) * L := by rw [mul_assoc, hsqL]
    have hsumD : |∑ u : Fin (2 ^ 197), ∑ v : Fin (2 ^ 58), Dmat u v| ≤ (1095 / 10 ^ 12 : ℝ) * L := by
      have h1 := abs_sum_matrix_le_of_hasOpNormLe hOpD
      simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at h1
      calc _ ≤ (1095 / 10 ^ 12 : ℝ) * Real.sqrt L * Real.sqrt L := h1
        _ = (1095 / 10 ^ 12 : ℝ) * L := by rw [mul_assoc, hsqL]
    have hsumChi : |∑ u : Fin (2 ^ 197), ∑ v : Fin (2 ^ 58), chiMat Secp256k1.p E.a_c E.b_c 197 58 u v| ≤
        (2093 / 10 ^ 12 : ℝ) * L := by
      have h1 := abs_sum_matrix_le_of_hasOpNormLe hOpChi
      simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at h1
      calc _ ≤ (2093 / 10 ^ 12 : ℝ) * Real.sqrt L * Real.sqrt L := h1
        _ = (2093 / 10 ^ 12 : ℝ) * L := by rw [mul_assoc, hsqL]
    have hmass_ge : ((65780 / 100000 : ℝ) ^ 2 / 2 -
        ((1095 / 10 ^ 12 : ℝ) + ((65781 / 100000 : ℝ) ^ 2 / 2) * (2093 / 10 ^ 12 : ℝ))) * L ≤
        ∑ u : Fin (2 ^ 197), ∑ v : Fin (2 ^ 58), |M u v| := by
      have hpt : ∑ u : Fin (2 ^ 197), ∑ v : Fin (2 ^ 58),
            ((plateauAbsMean 10000 ^ 2 / 2) +
              (plateauAbsMean 10000 ^ 2 / 2) * chiMat Secp256k1.p E.a_c E.b_c 197 58 u v + Dmat u v) ≤
          ∑ u : Fin (2 ^ 197), ∑ v : Fin (2 ^ 58), |M u v| :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
          (plateau_pointwise_identities E (by decide : 1 ≤ 10000) hQ_sq hQ_ge (boxX Secp256k1.p 197 58 u v)).2.2.1
      have hsplit : ∑ u : Fin (2 ^ 197), ∑ v : Fin (2 ^ 58),
            ((plateauAbsMean 10000 ^ 2 / 2) +
              (plateauAbsMean 10000 ^ 2 / 2) * chiMat Secp256k1.p E.a_c E.b_c 197 58 u v + Dmat u v) =
          (plateauAbsMean 10000 ^ 2 / 2) * L +
          (plateauAbsMean 10000 ^ 2 / 2) * (∑ u, ∑ v, chiMat Secp256k1.p E.a_c E.b_c 197 58 u v) +
          (∑ u, ∑ v, Dmat u v) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        dsimp only [L]; push_cast; ring
      rw [hsplit] at hpt
      have hchi_lo := (abs_le.mp hsumChi).1
      have hD_lo := (abs_le.mp hsumD).1
      have h1 : -(((65781 / 100000 : ℝ) ^ 2 / 2) * ((2093 / 10 ^ 12 : ℝ) * L)) ≤
          (plateauAbsMean 10000 ^ 2 / 2) * (∑ u, ∑ v, chiMat Secp256k1.p E.a_c E.b_c 197 58 u v) := by
        have hs1 := mul_le_mul_of_nonneg_left hchi_lo hmu_pos.le
        have hs2 := mul_le_mul_of_nonneg_right hmu_hi (show 0 ≤ (2093 / 10 ^ 12 : ℝ) * L by positivity)
        linarith only [hs1, hs2]
      have h2 : ((65780 / 100000 : ℝ) ^ 2 / 2) * L ≤ (plateauAbsMean 10000 ^ 2 / 2) * L :=
        mul_le_mul_of_nonneg_right hmu_lo hL_pos.le
      linarith only [hpt, h1, h2, hD_lo]
    have hbias_lt : |∑ u : Fin (2 ^ 197), ∑ v : Fin (2 ^ 58), M u v| <
        ∑ u : Fin (2 ^ 197), ∑ v : Fin (2 ^ 58), |M u v| := by
      have hgap : (1382 / 10 ^ 12 : ℝ) < (65780 / 100000 : ℝ) ^ 2 / 2 -
          ((1095 / 10 ^ 12 : ℝ) + ((65781 / 100000 : ℝ) ^ 2 / 2) * (2093 / 10 ^ 12 : ℝ)) := by norm_num
      linarith only [hbias, hmass_ge, mul_lt_mul_of_pos_right hgap hL_pos]
    have hagree : ∀ u v, 0 ≤ M u v * (boolSign (C.eval u v) : ℝ) := fun u v => by
      simp only [M, Matrix.of_apply]
      by_cases hv : E.isValidX (boxX Secp256k1.p 197 58 u v)
      · rw [hC u v hv]; exact (plateau_pointwise_identities E (by decide : 1 ≤ 10000) hQ_sq hQ_ge _).1
      · simp [plateauVal, hv]
    have : Nonempty (Fin (2 ^ 58)) := ⟨⟨0, Nat.two_pow_pos 58⟩⟩
    have hfl := partial_thrOfLTF_weightSum_biasAware C hOpT hagree hbias_lt
    simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at hfl
    have hden_le : |∑ u : Fin (2 ^ 197), ∑ v : Fin (2 ^ 58), M u v| +
        stairConst (2 ^ 58) * ((1382 / 10 ^ 12 : ℝ) * Real.sqrt L) * Real.sqrt L ≤
        ((1382 / 10 ^ 12 : ℝ) * (1 + 2666 / 100)) * L := by
      have hrew : stairConst (2 ^ 58) * ((1382 / 10 ^ 12 : ℝ) * Real.sqrt L) * Real.sqrt L =
          stairConst (2 ^ 58) * ((1382 / 10 ^ 12 : ℝ) * L) := by
        rw [mul_assoc, mul_assoc, hsqL]
      rw [hrew]
      have hst_mul := mul_le_mul_of_nonneg_right hsc58 (show 0 ≤ (1382 / 10 ^ 12 : ℝ) * L by positivity)
      linarith only [hbias, hst_mul]
    have hchain : ((65780 / 100000 : ℝ) ^ 2 / 2 -
        ((1095 / 10 ^ 12 : ℝ) + ((65781 / 100000 : ℝ) ^ 2 / 2) * (2093 / 10 ^ 12 : ℝ))) * L ≤
        (C.weightSum : ℝ) * (((1382 / 10 ^ 12 : ℝ) * (1 + 2666 / 100)) * L) :=
      hmass_ge.trans (hfl.trans (mul_le_mul_of_nonneg_left hden_le (Nat.cast_nonneg _)))
    have hnum : (5650000 : ℝ) * ((1382 / 10 ^ 12 : ℝ) * (1 + 2666 / 100)) ≤
        (65780 / 100000 : ℝ) ^ 2 / 2 -
          ((1095 / 10 ^ 12 : ℝ) + ((65781 / 100000 : ℝ) ^ 2 / 2) * (2093 / 10 ^ 12 : ℝ)) := by norm_num
    have hden_pos : 0 < ((1382 / 10 ^ 12 : ℝ) * (1 + 2666 / 100)) * L := by positivity
    have hfin : (5650000 : ℝ) * (((1382 / 10 ^ 12 : ℝ) * (1 + 2666 / 100)) * L) ≤
        (C.weightSum : ℝ) * (((1382 / 10 ^ 12 : ℝ) * (1 + 2666 / 100)) * L) := by
      linarith only [mul_le_mul_of_nonneg_right hnum hL_pos.le, hchain]
    exact_mod_cast le_of_mul_le_mul_right hfin hden_pos
  have hPart3 : ∀ {s : ℕ} (C : RealThrOfLTF s (Fin (2 ^ 197)) (Fin (2 ^ 58))),
      (∀ u v, E.isValidX (boxX Secp256k1.p 197 58 u v) → C.eval u v = E.yEvenLsb (boxX Secp256k1.p 197 58 u v)) →
      16 ≤ s := by
    intro s C hC
    have hlt := realThrOfLTF_gates_lower_of_weightSum_lower (W_min := 5649999)
      (P := fun u v => E.isValidX (boxX Secp256k1.p 197 58 u v))
      (f := fun u v => E.yEvenLsb (boxX Secp256k1.p 197 58 u v))
      (fun T hT => by have := hPart2 T hT; omega) C hC
    exact succ_le_of_murogaWeightBound_gt (s₀ := 15) (B := 5649999) hlt (by have := murogaWeightBound_track6_certs.1; omega)
  exact ⟨hPart1, hPart2, hPart3⟩

/-- Helper: `PoffStar Secp256k1.p (2 ^ 92) + 2 ^ 163 / p ≤ 739 / 10`. -/
private lemma secp256k1_Poff92_le :
    PoffStar Secp256k1.p (2 ^ 92) + (2 ^ 163 : ℝ) / (Secp256k1.p : ℝ) ≤ 739 / 10 := by
  have hp_lo : 2 ^ 255 < Secp256k1.p := by decide
  have hp_hi : Secp256k1.p < 2 ^ 256 := by decide
  have hpi_lo : (314159265358979323846 / 10 ^ 20 : ℝ) < Real.pi := by linarith [Real.pi_gt_d20]
  have h2pi_hi : 2 / Real.pi ≤ 2 / (314159265358979323846 / 10 ^ 20 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi_lo.le
  have hlt : 2 * (Secp256k1.p : ℝ) / ((2 ^ 92 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (257 - 92) := by
    rw [div_le_iff₀ (by positivity)]
    have hpow : (2 : ℝ) ^ (257 - 92) * ((2 ^ 92 : ℕ) : ℝ) = (2 : ℝ) ^ 257 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
    rw [hpow]
    have h2p : 2 * Secp256k1.p ≤ 2 ^ 257 := by
      calc 2 * Secp256k1.p ≤ 2 * 2 ^ 256 := Nat.mul_le_mul_left 2 (le_of_lt hp_hi)
        _ = 2 ^ 257 := by ring
    exact_mod_cast h2p
  have hlog : Real.log (2 * (Secp256k1.p : ℝ) / ((2 ^ 92 : ℕ) : ℝ)) ≤
      ((257 - 92 : ℕ) : ℝ) * (69314718055994530942 / 10 ^ 20 : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hlt
    rw [Real.log_pow] at h1
    have hnn : (0 : ℝ) ≤ ((257 - 92 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith [log_two_lt_d20]
  have hlog_nn : 0 ≤ Real.log (2 * (Secp256k1.p : ℝ) / ((2 ^ 92 : ℕ) : ℝ)) := by
    apply Real.log_nonneg; rw [one_le_div (by positivity)]
    have : 2 ^ 92 ≤ 2 * Secp256k1.p := by omega
    exact_mod_cast this
  have hmul := mul_le_mul h2pi_hi hlog hlog_nn (by norm_num)
  have hdiv : (2 ^ 163 : ℝ) / (Secp256k1.p : ℝ) ≤ 1 / 2 ^ 92 := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (by positivity)]
    have : 2 ^ 163 * 2 ^ 92 ≤ Secp256k1.p := by rw [← pow_add]; omega
    exact_mod_cast this
  unfold PoffStar
  linarith [show (1 : ℝ) + (2 / (314159265358979323846 / 10 ^ 20 : ℝ)) *
    (((257 - 92 : ℕ) : ℝ) * (69314718055994530942 / 10 ^ 20 : ℝ)) + 1 / 2 ^ 92 ≤ 739 / 10 by norm_num]

/-- Helper: whole-box mass and bias of `plateauVal E` transferred to ANY 3-way 255-bit split `b` under `hG4` ONLY. -/
private lemma secp256k1_raphLevien_box_mass_and_bias
    (E : PrimeWeierstrassFixedGen Secp256k1.p Secp256k1.n)
    (hG4 : HasLangSheafGenus4Bound E)
    (b : Fin 3 → ℕ) (hb_sum : ∑ j : Fin 3, b j = 197 + 58) :
    let X : Fin 3 → Type := fun j => Fin (2 ^ (b j))
    let T : (∀ j : Fin 3, X j) → ℝ := fun x => plateauVal E (mixedRadixX Secp256k1.p b x)
    (|(Fintype.card (∀ j : Fin 3, X j) : ℝ)⁻¹ * ∑ x, T x| ≤ 1382 / 10 ^ 12) ∧
    ((65780 / 100000 : ℝ) ^ 2 / 2 -
        ((1095 / 10 ^ 12 : ℝ) + ((65781 / 100000 : ℝ) ^ 2 / 2) * (2093 / 10 ^ 12 : ℝ)) ≤
      (Fintype.card (∀ j : Fin 3, X j) : ℝ)⁻¹ * ∑ x, |T x|) := by
  intro X T
  obtain ⟨hQ_lo, hQ_hi⟩ := plateauAbsMean_bounds_10000
  have hQ_nn : 0 ≤ plateauAbsMean 10000 := le_trans (by norm_num) hQ_lo
  have hQ_sq : plateauAbsMean 10000 ^ 2 ≤ 81 / 100 := by nlinarith
  have hQ_ge : (81 / 100 : ℝ) - plateauAbsMean 10000 ^ 2 ≤ plateauAbsMean 10000 ^ 2 := by nlinarith
  have hmu_lo : (65780 / 100000 : ℝ) ^ 2 / 2 ≤ plateauAbsMean 10000 ^ 2 / 2 := by nlinarith
  have hmu_hi : plateauAbsMean 10000 ^ 2 / 2 ≤ (65781 / 100000 : ℝ) ^ 2 / 2 := by nlinarith
  have hmu_pos : 0 < plateauAbsMean 10000 ^ 2 / 2 := lt_of_lt_of_le (by norm_num) hmu_lo
  have hcardX : (Fintype.card (∀ j : Fin 3, X j) : ℝ) = (2 ^ 197 : ℝ) * (2 ^ 58 : ℝ) := by
    have hnat : Fintype.card (∀ j : Fin 3, X j) = 2 ^ 197 * 2 ^ 58 := by
      rw [Fintype.card_pi]; simp only [X, Fintype.card_fin, Finset.prod_pow_eq_pow_sum, hb_sum, pow_add]
    rw [hnat]; norm_num
  obtain ⟨hOpT, hOpD, hOpChi⟩ := secp256k1_raphLevien_ops_G4_only_197_58 E hG4
  set L : ℝ := (2 ^ 197 : ℝ) * (2 ^ 58 : ℝ)
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  have hsqL : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
  refine ⟨?_, ?_⟩
  · rw [hcardX, abs_mul, abs_inv, abs_of_pos hL_pos]
    have hsum_eq : ∑ x, T x = ∑ u : Fin (2 ^ 197), ∑ v : Fin (2 ^ 58), plateauVal E (boxX Secp256k1.p 197 58 u v) :=
      mixedRadix_sum_eq_boxX_sum b hb_sum (plateauVal E)
    rw [hsum_eq]
    have h1 := abs_sum_matrix_le_of_hasOpNormLe hOpT
    simp only [Matrix.of_apply, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at h1
    have h2 : |∑ u : Fin (2 ^ 197), ∑ v : Fin (2 ^ 58), plateauVal E (boxX Secp256k1.p 197 58 u v)| ≤
        (1382 / 10 ^ 12 : ℝ) * L := by
      calc _ ≤ (1382 / 10 ^ 12 : ℝ) * Real.sqrt L * Real.sqrt L := h1
        _ = (1382 / 10 ^ 12 : ℝ) * L := by rw [mul_assoc, hsqL]
    calc L⁻¹ * |∑ u, ∑ v, plateauVal E (boxX Secp256k1.p 197 58 u v)|
        ≤ L⁻¹ * ((1382 / 10 ^ 12 : ℝ) * L) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 1382 / 10 ^ 12 := by field_simp [hL_pos.ne']
  · have hsum_eq : ∑ x, |T x| = ∑ u : Fin (2 ^ 197), ∑ v : Fin (2 ^ 58), |plateauVal E (boxX Secp256k1.p 197 58 u v)| :=
      mixedRadix_sum_eq_boxX_sum b hb_sum (fun z => |plateauVal E z|)
    rw [hcardX, hsum_eq]
    have hsumD : |∑ u : Fin (2 ^ 197), ∑ v : Fin (2 ^ 58), plateauAbsDev E 10000 (boxX Secp256k1.p 197 58 u v)| ≤
        (1095 / 10 ^ 12 : ℝ) * L := by
      have h1 := abs_sum_matrix_le_of_hasOpNormLe hOpD
      simp only [Matrix.of_apply, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at h1
      calc _ ≤ (1095 / 10 ^ 12 : ℝ) * Real.sqrt L * Real.sqrt L := h1
        _ = (1095 / 10 ^ 12 : ℝ) * L := by rw [mul_assoc, hsqL]
    have hsumChi : |∑ u : Fin (2 ^ 197), ∑ v : Fin (2 ^ 58), chiMat Secp256k1.p E.a_c E.b_c 197 58 u v| ≤
        (2093 / 10 ^ 12 : ℝ) * L := by
      have h1 := abs_sum_matrix_le_of_hasOpNormLe hOpChi
      simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at h1
      calc _ ≤ (2093 / 10 ^ 12 : ℝ) * Real.sqrt L * Real.sqrt L := h1
        _ = (2093 / 10 ^ 12 : ℝ) * L := by rw [mul_assoc, hsqL]
    have hpt : ∑ u : Fin (2 ^ 197), ∑ v : Fin (2 ^ 58),
          ((plateauAbsMean 10000 ^ 2 / 2) +
            (plateauAbsMean 10000 ^ 2 / 2) * chiMat Secp256k1.p E.a_c E.b_c 197 58 u v +
            plateauAbsDev E 10000 (boxX Secp256k1.p 197 58 u v)) ≤
        ∑ u : Fin (2 ^ 197), ∑ v : Fin (2 ^ 58), |plateauVal E (boxX Secp256k1.p 197 58 u v)| :=
      Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
        (plateau_pointwise_identities E (by decide : 1 ≤ 10000) hQ_sq hQ_ge (boxX Secp256k1.p 197 58 u v)).2.2.1
    have hsplit : ∑ u : Fin (2 ^ 197), ∑ v : Fin (2 ^ 58),
          ((plateauAbsMean 10000 ^ 2 / 2) +
            (plateauAbsMean 10000 ^ 2 / 2) * chiMat Secp256k1.p E.a_c E.b_c 197 58 u v +
            plateauAbsDev E 10000 (boxX Secp256k1.p 197 58 u v)) =
        (plateauAbsMean 10000 ^ 2 / 2) * L +
        (plateauAbsMean 10000 ^ 2 / 2) * (∑ u, ∑ v, chiMat Secp256k1.p E.a_c E.b_c 197 58 u v) +
        (∑ u, ∑ v, plateauAbsDev E 10000 (boxX Secp256k1.p 197 58 u v)) := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      dsimp only [L]; push_cast; ring
    rw [hsplit] at hpt
    have hchi_lo := (abs_le.mp hsumChi).1
    have hD_lo := (abs_le.mp hsumD).1
    have h1 : -(((65781 / 100000 : ℝ) ^ 2 / 2) * ((2093 / 10 ^ 12 : ℝ) * L)) ≤
        (plateauAbsMean 10000 ^ 2 / 2) * (∑ u, ∑ v, chiMat Secp256k1.p E.a_c E.b_c 197 58 u v) := by
      have hs1 := mul_le_mul_of_nonneg_left hchi_lo hmu_pos.le
      have hs2 := mul_le_mul_of_nonneg_right hmu_hi (show 0 ≤ (2093 / 10 ^ 12 : ℝ) * L by positivity)
      linarith only [hs1, hs2]
    have h2 : ((65780 / 100000 : ℝ) ^ 2 / 2) * L ≤ (plateauAbsMean 10000 ^ 2 / 2) * L :=
      mul_le_mul_of_nonneg_right hmu_lo hL_pos.le
    have htot : ((65780 / 100000 : ℝ) ^ 2 / 2 -
        ((1095 / 10 ^ 12 : ℝ) + ((65781 / 100000 : ℝ) ^ 2 / 2) * (2093 / 10 ^ 12 : ℝ))) * L ≤
        ∑ u : Fin (2 ^ 197), ∑ v : Fin (2 ^ 58), |plateauVal E (boxX Secp256k1.p 197 58 u v)| := by
      linarith only [hpt, h1, h2, hD_lo]
    have hmul := mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hL_pos.le)
    rwa [inv_mul_eq_div, mul_div_cancel_right₀ _ hL_pos.ne'] at hmul

/-- `[ADVANCE]` **FLAGSHIP 7 — Bitcoin `secp256k1` Raph-Levien `c = 1/10` 4-Shift Higher-Order Circuit Floors under `(HasLangSheaf4ShiftBound, HasLangSheafGenus4Bound)` (ZERO `E1`!):**
Flattening the witness peak to `B = 0.81` cuts 3-party collision terms by `0.81⁸ ≈ 0.1853` (`5.4×` reduction!) while increasing
whole-box mass `𝔼[|T_{1/10}|] > 0.21635`, breaking past pure paired sine (`MAJ ∘ Poly₂ ≥ 11`, `SYM ∘ AND₂ ≥ 113`):
- **On `(46, 46, 163)` (`boxDNorm ≤ 67 / 4000`):** **`13 ≤ MAJ ∘ Poly₂`**, **`166 ≤ SYM ∘ AND₂`**, **`4 ≤ 3-party NOF`**!
- **On `(47, 47, 161)` (`boxDNorm ≤ 19 / 1000`):** **`12 ≤ MAJ ∘ Poly₂`**, **`129 ≤ SYM ∘ AND₂`**, **`4 ≤ 3-party NOF`**! -/
theorem secp256k1_raphLevien_4shift_floors
    (E : PrimeWeierstrassFixedGen Secp256k1.p Secp256k1.n)
    (h4 : HasLangSheaf4ShiftBound E) (hG4 : HasLangSheafGenus4Bound E) :
    (let b : Fin 3 → ℕ := ![46, 46, 163]
     let X : Fin 3 → Type := fun j => Fin (2 ^ (b j))
     (∀ {s : ℕ} (gates : Fin s → PolyDCylinder 2 X) (θ : ℤ),
       (∀ x : ∀ j : Fin 3, X j, E.isValidX (mixedRadixX Secp256k1.p b x) →
         decide (θ ≤ ∑ i : Fin s, if (gates i).eval x then (1 : ℤ) else 0) =
           E.yEvenLsb (mixedRadixX Secp256k1.p b x)) →
       13 ≤ s) ∧
     (∀ {s : ℕ} (B : CylinderBasis 2 s X) (fSym : Fin (s + 1) → Bool),
       (∀ x : ∀ j : Fin 3, X j, E.isValidX (mixedRadixX Secp256k1.p b x) →
         fSym ⟨(∑ k : Fin s, if B.φ k x then 1 else 0),
           Nat.lt_succ_of_le ((Finset.sum_le_sum (g := fun _ => (1 : ℕ)) fun k _ => by split_ifs <;> omega).trans (by simp))⟩ =
           E.yEvenLsb (mixedRadixX Secp256k1.p b x)) →
       166 ≤ s) ∧
     (∀ {c : ℕ} (P : NOFDProtocol 2 X c),
       (∀ x : ∀ j : Fin 3, X j, E.isValidX (mixedRadixX Secp256k1.p b x) →
         P.eval x = E.yEvenLsb (mixedRadixX Secp256k1.p b x)) →
       4 ≤ c)) ∧
    (let b : Fin 3 → ℕ := ![47, 47, 161]
     let X : Fin 3 → Type := fun j => Fin (2 ^ (b j))
     (∀ {s : ℕ} (gates : Fin s → PolyDCylinder 2 X) (θ : ℤ),
       (∀ x : ∀ j : Fin 3, X j, E.isValidX (mixedRadixX Secp256k1.p b x) →
         decide (θ ≤ ∑ i : Fin s, if (gates i).eval x then (1 : ℤ) else 0) =
           E.yEvenLsb (mixedRadixX Secp256k1.p b x)) →
       12 ≤ s) ∧
     (∀ {s : ℕ} (B : CylinderBasis 2 s X) (fSym : Fin (s + 1) → Bool),
       (∀ x : ∀ j : Fin 3, X j, E.isValidX (mixedRadixX Secp256k1.p b x) →
         fSym ⟨(∑ k : Fin s, if B.φ k x then 1 else 0),
           Nat.lt_succ_of_le ((Finset.sum_le_sum (g := fun _ => (1 : ℕ)) fun k _ => by split_ifs <;> omega).trans (by simp))⟩ =
           E.yEvenLsb (mixedRadixX Secp256k1.p b x)) →
       129 ≤ s) ∧
     (∀ {c : ℕ} (P : NOFDProtocol 2 X c),
       (∀ x : ∀ j : Fin 3, X j, E.isValidX (mixedRadixX Secp256k1.p b x) →
         P.eval x = E.yEvenLsb (mixedRadixX Secp256k1.p b x)) →
       4 ≤ c)) := by
  obtain ⟨hp_lo, _, _, _, hsqP, _, _, _, _, _, _, hPoff94, _, _, _⟩ := secp256k1_common_enclosures
  obtain ⟨hQ_lo, hQ_hi⟩ := plateauAbsMean_bounds_10000
  have hQ_sq : plateauAbsMean 10000 ^ 2 ≤ 81 / 100 := by nlinarith
  have hQ_ge : (81 / 100 : ℝ) - plateauAbsMean 10000 ^ 2 ≤ plateauAbsMean 10000 ^ 2 := by nlinarith
  let e4 : (Fin 2 → Bool) ≃ Fin 4 :=
    { toFun := fun ε => ⟨(if ε 0 then 2 else 0) + (if ε 1 then 1 else 0), by split_ifs <;> omega⟩
      invFun := fun i j => if j = 0 then decide (2 ≤ i.val) else decide (i.val % 2 = 1)
      left_inv := fun ε => by
        funext j; fin_cases j <;> (cases h0 : ε 0 <;> cases h1 : ε 1 <;> simp [h0, h1])
      right_inv := fun i => by fin_cases i <;> decide }
  have hAll_4shift : ∀ (s : (Fin 2 → Bool) → ZMod Secp256k1.p), Function.Injective s → ∀ ξ : ZMod Secp256k1.p,
      ‖∑ x : ZMod Secp256k1.p, (ZMod.stdAddChar (ξ * x) : ℂ) *
          ((∏ ε : Fin 2 → Bool, plateauVal E (x + s ε) : ℝ) : ℂ)‖ ≤
        (13 / 2 : ℝ) * (121 / 100 : ℝ) ^ 4 * (2 ^ 128 : ℝ) := fun s hs ξ => by
    let s4 : Fin 4 → ZMod Secp256k1.p := s ∘ e4.symm
    have hs4 : Function.Injective s4 := hs.comp e4.symm.injective
    have hprod_eq : ∀ x : ZMod Secp256k1.p,
        (((∏ ε : Fin 2 → Bool, plateauVal E (x + s ε) : ℝ) : ℂ)) =
        ∏ i : Fin 4, (plateauVal E (x + s4 i) : ℂ) := fun x => by
      rw [Complex.ofReal_prod]; exact Fintype.prod_equiv e4 _ _ fun ε => by simp [s4]
    simp_rw [hprod_eq]
    exact (complete_4shift_plateau_corr_le E h4 s4 hs4 ξ).trans
      (mul_le_mul_of_nonneg_left hsqP (by positivity))
  have hgB : ∀ x : ZMod Secp256k1.p, |plateauVal E x| ≤ 81 / 100 := fun x =>
    (plateau_pointwise_identities E (by decide : 1 ≤ 10000) hQ_sq hQ_ge x).2.1.trans (by split_ifs <;> norm_num)
  refine ⟨?_, ?_⟩
  · -- Split 1: `(46, 46, 163)` with `boxDNorm ≤ 67 / 4000`
    let b : Fin 3 → ℕ := ![46, 46, 163]
    let X : Fin 3 → Type := fun j => Fin (2 ^ (b j))
    let T : (∀ j : Fin 3, X j) → ℝ := fun x => plateauVal E (mixedRadixX Secp256k1.p b x)
    have hb_sum : ∑ j : Fin 3, b j = 197 + 58 := by decide
    have hb_bound : 2 ^ (∑ j : Fin 3, b j) < Secp256k1.p := by rw [hb_sum]; exact hp_lo
    have : ∀ j : Fin 3, Nonempty (X j) := fun j => ⟨⟨0, Nat.two_pow_pos (b j)⟩⟩
    have hcorr : ∀ s : (Fin 2 → Bool) → ZMod Secp256k1.p, Function.Injective s →
        |∑ z : Fin (2 ^ (b (Fin.last 2))), ∏ ε : Fin 2 → Bool, plateauVal E ((z.val : ZMod Secp256k1.p) + s ε)| ≤
          (739 / 10 : ℝ) * ((13 / 2 : ℝ) * (121 / 100 : ℝ) ^ 4 * (2 ^ 128 : ℝ)) := fun s hs => by
      have hcomp := interval_fin_pow_sum_abs_le (p := Secp256k1.p) (k := 163) (Y := 2 ^ 92)
        E.hp5 (by decide) ⟨2 ^ 90, by norm_num⟩ (by omega) (by rw [← pow_add]; exact hp_lo)
        (fun x => ∏ ε : Fin 2 → Bool, plateauVal E (x + s ε)) (by positivity) (hAll_4shift s hs)
      have hstep := mul_le_mul_of_nonneg_right secp256k1_Poff92_le
        (by positivity : (0 : ℝ) ≤ (13 / 2 : ℝ) * (121 / 100 : ℝ) ^ 4 * (2 ^ 128 : ℝ))
      exact hcomp.trans hstep
    have hboxPow : boxDNormPow (d := 2) (X := X) (fun x => (T x : ℂ)) ≤ (67 / 4000 : ℝ) ^ 8 := by
      have hbox := mixedRadixD_boxDNormPow_le_bound (p := Secp256k1.p) (d := 2) b hb_bound (plateauVal E)
        (by norm_num : (0 : ℝ) < 81 / 100) hgB hcorr
      have hsum_diag : (∑ j : Fin 2, ((2 ^ (b j.castSucc) : ℕ) : ℝ)⁻¹) = 2 * ((2 ^ 46 : ℝ))⁻¹ := by
        rw [Fin.sum_univ_two]; simp [b]; ring
      have hlast : ((2 ^ (b (Fin.last 2)) : ℕ) : ℝ) = (2 ^ 163 : ℝ) := by dsimp only [b]; norm_num
      rw [hsum_diag, hlast] at hbox
      exact hbox.trans (by norm_num)
    have hbox_le : boxDNorm (fun x => (T x : ℂ)) ≤ (67 / 4000 : ℝ) := by
      unfold boxDNorm; rw [show ((2 ^ (2 + 1) : ℝ)) = 8 by norm_num]
      have hle := Real.rpow_le_rpow (boxDNormPow_nonneg _) hboxPow (by norm_num : (0 : ℝ) ≤ (8 : ℝ)⁻¹)
      have hrhs : ((67 / 4000 : ℝ) ^ (8 : ℕ)) ^ ((8 : ℝ)⁻¹) = 67 / 4000 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      rwa [hrhs] at hle
    obtain ⟨hbias_avg, hmass_avg⟩ := secp256k1_raphLevien_box_mass_and_bias E hG4 b hb_sum
    refine ⟨?_, ?_, ?_⟩
    · intro s gates θ hC
      have hagree : ∀ x, 0 ≤ T x * (boolSign (decide (θ ≤ ∑ i : Fin s, if (gates i).eval x then (1 : ℤ) else 0)) : ℝ) := fun x => by
        dsimp only [T]
        by_cases hv : E.isValidX (mixedRadixX Secp256k1.p b x)
        · rw [hC x hv]; exact (plateau_pointwise_identities E (by decide : 1 ≤ 10000) hQ_sq hQ_ge _).1
        · simp [plateauVal, hv]
      have hbias_lt : |(Fintype.card (∀ j : Fin 3, X j) : ℝ)⁻¹ * ∑ x, T x| <
          (Fintype.card (∀ j : Fin 3, X j) : ℝ)⁻¹ * ∑ x, |T x| := by
        linarith [hmass_avg, hbias_avg, show (1382 / 10 ^ 12 : ℝ) < (65780 / 100000 : ℝ) ^ 2 / 2 -
          ((1095 / 10 ^ 12 : ℝ) + ((65781 / 100000 : ℝ) ^ 2 / 2) * (2093 / 10 ^ 12 : ℝ)) by norm_num]
      have hfl := majOfPolyD_lower_of_boxDNorm T gates θ hagree hbias_lt
      have hup : (s : ℝ) * boxDNorm (fun x => (T x : ℂ)) +
          ((s : ℝ) + 1) * |(Fintype.card (∀ j : Fin 3, X j) : ℝ)⁻¹ * ∑ x, T x| ≤
          (s : ℝ) * (67 / 4000 : ℝ) + ((s : ℝ) + 1) * (1382 / 10 ^ 12 : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left hbox_le (Nat.cast_nonneg s))
          (mul_le_mul_of_nonneg_left hbias_avg (by positivity))
      have hgt12 : (12 : ℝ) < (s : ℝ) := by
        by_contra hle; push Not at hle
        have : (s : ℝ) * (67 / 4000 : ℝ) + ((s : ℝ) + 1) * (1382 / 10 ^ 12 : ℝ) ≤
            (12 : ℝ) * (67 / 4000 : ℝ) + (13 : ℝ) * (1382 / 10 ^ 12 : ℝ) := by linarith
        linarith [hmass_avg, hfl, hup, show (12 : ℝ) * (67 / 4000 : ℝ) + (13 : ℝ) * (1382 / 10 ^ 12 : ℝ) <
          (65780 / 100000 : ℝ) ^ 2 / 2 - ((1095 / 10 ^ 12 : ℝ) + ((65781 / 100000 : ℝ) ^ 2 / 2) * (2093 / 10 ^ 12 : ℝ)) by norm_num]
      have : 12 < s := by exact_mod_cast hgt12
      omega
    · intro s B fSym hC
      have hagree : ∀ x, 0 ≤ T x * (boolSign (fSym ⟨(∑ k : Fin s, if B.φ k x then 1 else 0),
          Nat.lt_succ_of_le ((Finset.sum_le_sum (g := fun _ => (1 : ℕ)) fun k _ => by split_ifs <;> omega).trans (by simp))⟩) : ℝ) := fun x => by
        dsimp only [T]
        by_cases hv : E.isValidX (mixedRadixX Secp256k1.p b x)
        · rw [hC x hv]; exact (plateau_pointwise_identities E (by decide : 1 ≤ 10000) hQ_sq hQ_ge _).1
        · simp [plateauVal, hv]
      have hfl := symOfAndD_lower_of_boxDNorm T B fSym hagree
      have hchain : (65780 / 100000 : ℝ) ^ 2 / 2 -
          ((1095 / 10 ^ 12 : ℝ) + ((65781 / 100000 : ℝ) ^ 2 / 2) * (2093 / 10 ^ 12 : ℝ)) ≤
          Real.sqrt ((s : ℝ) + 1) * (67 / 4000 : ℝ) :=
        hmass_avg.trans (hfl.trans (mul_le_mul_of_nonneg_left hbox_le (Real.sqrt_nonneg _)))
      have hsq := pow_le_pow_left₀ (by norm_num) hchain 2
      rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
      have hgt166 : (166 : ℝ) < (s : ℝ) + 1 := by
        linarith [hsq, show (166 : ℝ) * (67 / 4000 : ℝ) ^ 2 <
          ((65780 / 100000 : ℝ) ^ 2 / 2 - ((1095 / 10 ^ 12 : ℝ) + ((65781 / 100000 : ℝ) ^ 2 / 2) * (2093 / 10 ^ 12 : ℝ))) ^ 2 by norm_num]
      have : 166 < s + 1 := by exact_mod_cast hgt166
      omega
    · intro c P hP
      have hagree : ∀ x, 0 ≤ T x * (boolSign (P.eval x) : ℝ) := fun x => by
        dsimp only [T]
        by_cases hv : E.isValidX (mixedRadixX Secp256k1.p b x)
        · rw [hP x hv]; exact (plateau_pointwise_identities E (by decide : 1 ≤ 10000) hQ_sq hQ_ge _).1
        · simp [plateauVal, hv]
      have hfl := nofD_lower_of_boxDNorm T P hagree
      have hchain : (65780 / 100000 : ℝ) ^ 2 / 2 -
          ((1095 / 10 ^ 12 : ℝ) + ((65781 / 100000 : ℝ) ^ 2 / 2) * (2093 / 10 ^ 12 : ℝ)) ≤
          (2 ^ c : ℝ) * (67 / 4000 : ℝ) :=
        hmass_avg.trans (hfl.trans (mul_le_mul_of_nonneg_left hbox_le (by positivity)))
      have hgt8 : (8 : ℝ) < (2 ^ c : ℝ) := by
        linarith [hchain, show (8 : ℝ) * (67 / 4000 : ℝ) <
          (65780 / 100000 : ℝ) ^ 2 / 2 - ((1095 / 10 ^ 12 : ℝ) + ((65781 / 100000 : ℝ) ^ 2 / 2) * (2093 / 10 ^ 12 : ℝ)) by norm_num]
      have hpow8 : 2 ^ 3 < 2 ^ c := by exact_mod_cast (show ((2 ^ 3 : ℕ) : ℝ) < ((2 ^ c : ℕ) : ℝ) by push_cast; linarith)
      have h3lt : 3 < c := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow8
      omega
  · -- Split 2: `(47, 47, 161)` with `boxDNorm ≤ 19 / 1000`
    let b : Fin 3 → ℕ := ![47, 47, 161]
    let X : Fin 3 → Type := fun j => Fin (2 ^ (b j))
    let T : (∀ j : Fin 3, X j) → ℝ := fun x => plateauVal E (mixedRadixX Secp256k1.p b x)
    have hb_sum : ∑ j : Fin 3, b j = 197 + 58 := by decide
    have hb_bound : 2 ^ (∑ j : Fin 3, b j) < Secp256k1.p := by rw [hb_sum]; exact hp_lo
    have : ∀ j : Fin 3, Nonempty (X j) := fun j => ⟨⟨0, Nat.two_pow_pos (b j)⟩⟩
    have hcorr : ∀ s : (Fin 2 → Bool) → ZMod Secp256k1.p, Function.Injective s →
        |∑ z : Fin (2 ^ (b (Fin.last 2))), ∏ ε : Fin 2 → Bool, plateauVal E ((z.val : ZMod Secp256k1.p) + s ε)| ≤
          (73 : ℝ) * ((13 / 2 : ℝ) * (121 / 100 : ℝ) ^ 4 * (2 ^ 128 : ℝ)) := fun s hs => by
      have hcomp := interval_fin_pow_sum_abs_le (p := Secp256k1.p) (k := 161) (Y := 2 ^ 94)
        E.hp5 (by decide) ⟨2 ^ 92, by norm_num⟩ (by omega) (by rw [← pow_add]; exact hp_lo)
        (fun x => ∏ ε : Fin 2 → Bool, plateauVal E (x + s ε)) (by positivity) (hAll_4shift s hs)
      have hstep := mul_le_mul_of_nonneg_right hPoff94
        (by positivity : (0 : ℝ) ≤ (13 / 2 : ℝ) * (121 / 100 : ℝ) ^ 4 * (2 ^ 128 : ℝ))
      exact hcomp.trans hstep
    have hboxPow : boxDNormPow (d := 2) (X := X) (fun x => (T x : ℂ)) ≤ (19 / 1000 : ℝ) ^ 8 := by
      have hbox := mixedRadixD_boxDNormPow_le_bound (p := Secp256k1.p) (d := 2) b hb_bound (plateauVal E)
        (by norm_num : (0 : ℝ) < 81 / 100) hgB hcorr
      have hsum_diag : (∑ j : Fin 2, ((2 ^ (b j.castSucc) : ℕ) : ℝ)⁻¹) = 2 * ((2 ^ 47 : ℝ))⁻¹ := by
        rw [Fin.sum_univ_two]; simp [b]; ring
      have hlast : ((2 ^ (b (Fin.last 2)) : ℕ) : ℝ) = (2 ^ 161 : ℝ) := by dsimp only [b]; norm_num
      rw [hsum_diag, hlast] at hbox
      exact hbox.trans (by norm_num)
    have hbox_le : boxDNorm (fun x => (T x : ℂ)) ≤ (19 / 1000 : ℝ) := by
      unfold boxDNorm; rw [show ((2 ^ (2 + 1) : ℝ)) = 8 by norm_num]
      have hle := Real.rpow_le_rpow (boxDNormPow_nonneg _) hboxPow (by norm_num : (0 : ℝ) ≤ (8 : ℝ)⁻¹)
      have hrhs : ((19 / 1000 : ℝ) ^ (8 : ℕ)) ^ ((8 : ℝ)⁻¹) = 19 / 1000 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      rwa [hrhs] at hle
    obtain ⟨hbias_avg, hmass_avg⟩ := secp256k1_raphLevien_box_mass_and_bias E hG4 b hb_sum
    refine ⟨?_, ?_, ?_⟩
    · intro s gates θ hC
      have hagree : ∀ x, 0 ≤ T x * (boolSign (decide (θ ≤ ∑ i : Fin s, if (gates i).eval x then (1 : ℤ) else 0)) : ℝ) := fun x => by
        dsimp only [T]
        by_cases hv : E.isValidX (mixedRadixX Secp256k1.p b x)
        · rw [hC x hv]; exact (plateau_pointwise_identities E (by decide : 1 ≤ 10000) hQ_sq hQ_ge _).1
        · simp [plateauVal, hv]
      have hbias_lt : |(Fintype.card (∀ j : Fin 3, X j) : ℝ)⁻¹ * ∑ x, T x| <
          (Fintype.card (∀ j : Fin 3, X j) : ℝ)⁻¹ * ∑ x, |T x| := by
        linarith [hmass_avg, hbias_avg, show (1382 / 10 ^ 12 : ℝ) < (65780 / 100000 : ℝ) ^ 2 / 2 -
          ((1095 / 10 ^ 12 : ℝ) + ((65781 / 100000 : ℝ) ^ 2 / 2) * (2093 / 10 ^ 12 : ℝ)) by norm_num]
      have hfl := majOfPolyD_lower_of_boxDNorm T gates θ hagree hbias_lt
      have hup : (s : ℝ) * boxDNorm (fun x => (T x : ℂ)) +
          ((s : ℝ) + 1) * |(Fintype.card (∀ j : Fin 3, X j) : ℝ)⁻¹ * ∑ x, T x| ≤
          (s : ℝ) * (19 / 1000 : ℝ) + ((s : ℝ) + 1) * (1382 / 10 ^ 12 : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left hbox_le (Nat.cast_nonneg s))
          (mul_le_mul_of_nonneg_left hbias_avg (by positivity))
      have hgt11 : (11 : ℝ) < (s : ℝ) := by
        by_contra hle; push Not at hle
        have : (s : ℝ) * (19 / 1000 : ℝ) + ((s : ℝ) + 1) * (1382 / 10 ^ 12 : ℝ) ≤
            (11 : ℝ) * (19 / 1000 : ℝ) + (12 : ℝ) * (1382 / 10 ^ 12 : ℝ) := by linarith
        linarith [hmass_avg, hfl, hup, show (11 : ℝ) * (19 / 1000 : ℝ) + (12 : ℝ) * (1382 / 10 ^ 12 : ℝ) <
          (65780 / 100000 : ℝ) ^ 2 / 2 - ((1095 / 10 ^ 12 : ℝ) + ((65781 / 100000 : ℝ) ^ 2 / 2) * (2093 / 10 ^ 12 : ℝ)) by norm_num]
      have : 11 < s := by exact_mod_cast hgt11
      omega
    · intro s B fSym hC
      have hagree : ∀ x, 0 ≤ T x * (boolSign (fSym ⟨(∑ k : Fin s, if B.φ k x then 1 else 0),
          Nat.lt_succ_of_le ((Finset.sum_le_sum (g := fun _ => (1 : ℕ)) fun k _ => by split_ifs <;> omega).trans (by simp))⟩) : ℝ) := fun x => by
        dsimp only [T]
        by_cases hv : E.isValidX (mixedRadixX Secp256k1.p b x)
        · rw [hC x hv]; exact (plateau_pointwise_identities E (by decide : 1 ≤ 10000) hQ_sq hQ_ge _).1
        · simp [plateauVal, hv]
      have hfl := symOfAndD_lower_of_boxDNorm T B fSym hagree
      have hchain : (65780 / 100000 : ℝ) ^ 2 / 2 -
          ((1095 / 10 ^ 12 : ℝ) + ((65781 / 100000 : ℝ) ^ 2 / 2) * (2093 / 10 ^ 12 : ℝ)) ≤
          Real.sqrt ((s : ℝ) + 1) * (19 / 1000 : ℝ) :=
        hmass_avg.trans (hfl.trans (mul_le_mul_of_nonneg_left hbox_le (Real.sqrt_nonneg _)))
      have hsq := pow_le_pow_left₀ (by norm_num) hchain 2
      rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
      have hgt129 : (129 : ℝ) < (s : ℝ) + 1 := by
        linarith [hsq, show (129 : ℝ) * (19 / 1000 : ℝ) ^ 2 <
          ((65780 / 100000 : ℝ) ^ 2 / 2 - ((1095 / 10 ^ 12 : ℝ) + ((65781 / 100000 : ℝ) ^ 2 / 2) * (2093 / 10 ^ 12 : ℝ))) ^ 2 by norm_num]
      have : 129 < s + 1 := by exact_mod_cast hgt129
      omega
    · intro c P hP
      have hagree : ∀ x, 0 ≤ T x * (boolSign (P.eval x) : ℝ) := fun x => by
        dsimp only [T]
        by_cases hv : E.isValidX (mixedRadixX Secp256k1.p b x)
        · rw [hP x hv]; exact (plateau_pointwise_identities E (by decide : 1 ≤ 10000) hQ_sq hQ_ge _).1
        · simp [plateauVal, hv]
      have hfl := nofD_lower_of_boxDNorm T P hagree
      have hchain : (65780 / 100000 : ℝ) ^ 2 / 2 -
          ((1095 / 10 ^ 12 : ℝ) + ((65781 / 100000 : ℝ) ^ 2 / 2) * (2093 / 10 ^ 12 : ℝ)) ≤
          (2 ^ c : ℝ) * (19 / 1000 : ℝ) :=
        hmass_avg.trans (hfl.trans (mul_le_mul_of_nonneg_left hbox_le (by positivity)))
      have hgt8 : (8 : ℝ) < (2 ^ c : ℝ) := by
        linarith [hchain, show (8 : ℝ) * (19 / 1000 : ℝ) <
          (65780 / 100000 : ℝ) ^ 2 / 2 - ((1095 / 10 ^ 12 : ℝ) + ((65781 / 100000 : ℝ) ^ 2 / 2) * (2093 / 10 ^ 12 : ℝ)) by norm_num]
      have hpow8 : 2 ^ 3 < 2 ^ c := by exact_mod_cast (show ((2 ^ 3 : ℕ) : ℝ) < ((2 ^ c : ℕ) : ℝ) by push_cast; linarith)
      have h3lt : 3 < c := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow8
      omega

/-- Attach the 1-bit `y_parity` prefix (`0x02`/`0x03`) to party `j₀` of a 3-party partition `X`. -/
def withParityAt (X : Fin 3 → Type) (j₀ : Fin 3) (j : Fin 3) : Type :=
  if j = j₀ then X j × Bool else X j

/-- Coordinatewise embedding fixing `yOdd` on party `j₀` and identity on the other two parties. -/
def embedParityAt (X : Fin 3 → Type) (j₀ : Fin 3) (yOdd : Bool) (j : Fin 3) (v : X j) :
    withParityAt X j₀ j := by
  unfold withParityAt; split_ifs; exact (v, yOdd); exact v

private lemma isCylinder_comp_coordwise {d : ℕ} {X X' : Fin (d + 1) → Type*} {α : Type*}
    (f : ∀ j : Fin (d + 1), X j → X' j) {j : Fin (d + 1)} {g : (∀ i, X' i) → α}
    (hg : IsCylinder j g) : IsCylinder j (fun x => g (fun i => f i (x i))) :=
  fun x y hxy => hg _ _ fun i hi => by rw [hxy i hi]

/-- `[ADVANCE]` **FLAGSHIP 8 — Compressed Bitcoin Key `(x, y_parity)` 4-Shift Inheritance (`0x02`/`0x03`):**
For EVERY choice of party `j₀ : Fin 3` holding the 1-bit `y_parity` prefix on `(46, 46, 163)`,
literal compressed-key parity `compressedKeyLsb` inherits the full Flagship 7 floors under `(h4, hG4)` (ZERO `E1`!):
**`13 ≤ MAJ ∘ Poly₂`**, **`166 ≤ SYM ∘ AND₂`**, and **`4 ≤ 3-party NOF`**! -/
theorem secp256k1_compressedKey_4shift_floors
    (E : PrimeWeierstrassFixedGen Secp256k1.p Secp256k1.n)
    (h4 : HasLangSheaf4ShiftBound E) (hG4 : HasLangSheafGenus4Bound E) (j₀ : Fin 3) :
    let b : Fin 3 → ℕ := ![46, 46, 163]
    let X : Fin 3 → Type := fun j => Fin (2 ^ (b j))
    let X' : Fin 3 → Type := withParityAt X j₀
    (∀ {s : ℕ} (gates : Fin s → PolyDCylinder 2 X') (θ : ℤ),
      (∀ (x : ∀ j : Fin 3, X j) (yOdd : Bool), E.isValidX (mixedRadixX Secp256k1.p b x) →
        decide (θ ≤ ∑ i : Fin s, if (gates i).eval (fun j => embedParityAt X j₀ yOdd j (x j)) then (1 : ℤ) else 0) =
          compressedKeyLsb E (mixedRadixX Secp256k1.p b x) yOdd) →
      13 ≤ s) ∧
    (∀ {s : ℕ} (B : CylinderBasis 2 s X') (fSym : Fin (s + 1) → Bool),
      (∀ (x : ∀ j : Fin 3, X j) (yOdd : Bool), E.isValidX (mixedRadixX Secp256k1.p b x) →
        fSym ⟨(∑ k : Fin s, if B.φ k (fun j => embedParityAt X j₀ yOdd j (x j)) then 1 else 0),
          Nat.lt_succ_of_le ((Finset.sum_le_sum (g := fun _ => (1 : ℕ)) fun k _ => by split_ifs <;> omega).trans (by simp))⟩ =
          compressedKeyLsb E (mixedRadixX Secp256k1.p b x) yOdd) →
      166 ≤ s) ∧
    (∀ {c : ℕ} (P : NOFDProtocol 2 X' c),
      (∀ (x : ∀ j : Fin 3, X j) (yOdd : Bool), E.isValidX (mixedRadixX Secp256k1.p b x) →
        P.eval (fun j => embedParityAt X j₀ yOdd j (x j)) =
          compressedKeyLsb E (mixedRadixX Secp256k1.p b x) yOdd) →
      4 ≤ c) := by
  intro b X X'
  obtain ⟨⟨hPoly, hSym, hNOF⟩, _⟩ := secp256k1_raphLevien_4shift_floors E h4 hG4
  let emb : ∀ j : Fin 3, X j → X' j := embedParityAt X j₀ false
  refine ⟨?_, ?_, ?_⟩
  · intro s gates θ hC
    let gates0 : Fin s → PolyDCylinder 2 X := fun i =>
      { Q := fun j x => (gates i).Q j (fun k => emb k (x k))
        hcyl := fun j => isCylinder_comp_coordwise emb ((gates i).hcyl j) }
    exact hPoly gates0 θ fun x hv => (hC x false hv).trans (compressedKeyLsb_false_eq E hv)
  · intro s B fSym hC
    let B0 : CylinderBasis 2 s X :=
      { φ := fun k x => B.φ k (fun j => emb j (x j))
        miss := B.miss
        hcyl := fun k => isCylinder_comp_coordwise emb (B.hcyl k) }
    exact hSym B0 fSym fun x hv => (hC x false hv).trans (compressedKeyLsb_false_eq E hv)
  · intro c P hP
    let P0 : NOFDProtocol 2 X c :=
      { ind := fun ℓ j x => P.ind ℓ j (fun k => emb k (x k))
        hcyl := fun ℓ j => isCylinder_comp_coordwise emb (P.hcyl ℓ j)
        out := P.out
        partition := fun x => P.partition (fun k => emb k (x k)) }
    exact hNOF P0 fun x hv => (hP x false hv).trans (compressedKeyLsb_false_eq E hv)

end Section3CorrelationsAndSecpFloors

/-! ## Section 4: Anti-Aliasing Conservation Walls (`[WALL 6A]` & `[WALL 6B]`) & Raph Levien Plateau -/

section Section4AntiAliasingWalls

/-- Odd parity sign function on `ZMod q`: `0` at `t = 0`, `(-1)^(t.val)` on `1 ≤ t < q`. -/
def oddParitySign (q : ℕ) (t : ZMod q) : ℝ :=
  if t = 0 then 0 else (-1 : ℝ) ^ t.val

/-- Exact complex DFT of `oddParitySign q` for ANY odd `q ≥ 3`:
`∑ t : ZMod q, oddParitySign q t * e_q(α t) = (-I) * tan(π * α.val / q)` — specifically,
1. `‖∑ t, oddParitySign q t * e_q(α t)‖ = |Real.sin (Real.pi * α.val / q) / Real.cos (Real.pi * α.val / q)|`,
2. `‖∑ t, oddParitySign q t * e_q(α t)‖ ≤ Real.cos (Real.pi / (2 * q)) / Real.sin (Real.pi / (2 * q))`,
3. at `α = halfFreq q`, `∑ t, oddParitySign q t * e_q(halfFreq q * t) = (-I) * (cos(π / (2q)) / sin(π / (2q)))`! -/
theorem oddParitySign_exp_sum_exact {q : ℕ} [NeZero q] (hq_odd : Odd q) (hq3 : 3 ≤ q) :
    (∀ α : ZMod q,
      ‖∑ t : ZMod q, (oddParitySign q t : ℂ) * (ZMod.stdAddChar (α * t) : ℂ)‖ ≤
        Real.cos (Real.pi / (2 * (q : ℝ))) / Real.sin (Real.pi / (2 * (q : ℝ)))) ∧
    (∑ t : ZMod q, (oddParitySign q t : ℂ) * (ZMod.stdAddChar (halfFreq q * t) : ℂ) =
      (-Complex.I) * ((Real.cos (Real.pi / (2 * (q : ℝ))) / Real.sin (Real.pi / (2 * (q : ℝ))) : ℝ) : ℂ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_neC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  -- Exact closed form for EVERY `α : ZMod q`: `∑ t, oddParitySign q t * e_q(α t) = (-I) * (sin(π α.val / q) / cos(π α.val / q))`!
  have hclosed : ∀ α : ZMod q,
      ∑ t : ZMod q, (oddParitySign q t : ℂ) * (ZMod.stdAddChar (α * t) : ℂ) =
        (-Complex.I) * ((Real.sin (Real.pi * (α.val : ℝ) / (q : ℝ)) /
          Real.cos (Real.pi * (α.val : ℝ) / (q : ℝ)) : ℝ) : ℂ) := fun α => by
    set θ : ℝ := Real.pi * (α.val : ℝ) / (q : ℝ)
    set z : ℂ := (-1 : ℂ) * (ZMod.stdAddChar α : ℂ)
    have hsum_range : ∑ t : ZMod q, (oddParitySign q t : ℂ) * (ZMod.stdAddChar (α * t) : ℂ) =
        (∑ m ∈ Finset.range q, z ^ m) - 1 := by
      have hbij : ∑ t : ZMod q, (oddParitySign q t : ℂ) * (ZMod.stdAddChar (α * t) : ℂ) =
          ∑ m ∈ Finset.range q, (oddParitySign q (m : ZMod q) : ℂ) * (ZMod.stdAddChar (α * (m : ZMod q)) : ℂ) :=
        Finset.sum_nbij (fun t : ZMod q => t.val)
          (fun t _ => Finset.mem_range.mpr t.val_lt)
          (fun _ _ _ _ h => ZMod.val_injective q h)
          (fun m hm => ⟨(m : ZMod q), Finset.mem_coe.mpr (Finset.mem_univ _), ZMod.val_natCast_of_lt (Finset.mem_range.mp hm)⟩)
          (fun t _ => by simp)
      rw [hbij]
      have hsp : Finset.range q = insert 0 (Finset.Ico 1 q) := by
        ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsp, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      have h0 : (oddParitySign q (0 : ZMod q) : ℂ) = 0 := by simp [oddParitySign]
      rw [Nat.cast_zero, h0, zero_mul, zero_add, pow_zero]
      have hmatch : ∑ m ∈ Finset.Ico 1 q, (oddParitySign q (m : ZMod q) : ℂ) * (ZMod.stdAddChar (α * (m : ZMod q)) : ℂ) =
          ∑ m ∈ Finset.Ico 1 q, z ^ m := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm' := Finset.mem_Ico.mp hm
        have hne0 : (m : ZMod q) ≠ 0 := fun h0 => by
          have hv := ZMod.val_natCast_of_lt hm'.2; rw [h0, ZMod.val_zero] at hv; omega
        have hv : ((m : ZMod q)).val = m := ZMod.val_natCast_of_lt hm'.2
        have hch : (ZMod.stdAddChar (α * (m : ZMod q)) : ℂ) = (ZMod.stdAddChar α : ℂ) ^ m := by
          rw [mul_comm, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
        dsimp only [oddParitySign, z]
        rw [ite_eq_right hne0, hv, hch, mul_pow]; push_cast; rfl
      rw [hmatch]; ring
    have hz_pow : z ^ q = -1 := by
      dsimp only [z]; rw [mul_pow, Odd.neg_one_pow hq_odd]
      have hchq : (ZMod.stdAddChar α : ℂ) ^ q = 1 := by
        rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul, AddChar.map_zero_eq_one]
      rw [hchq, mul_one]
    have hz_exp : z = -Complex.exp ((2 * (θ : ℂ)) * Complex.I) := by
      dsimp only [z]
      have hα : α = ((α.val : ℕ) : ZMod q) := (ZMod.natCast_zmod_val α).symm
      rw [hα, local_stdAddChar_natCast_eq_exp, neg_one_mul]
      congr 2; dsimp only [θ]; push_cast; ring
    have hcos_ne : Real.cos θ ≠ 0 := by
      intro h0
      rw [Real.cos_eq_zero_iff] at h0
      rcases h0 with ⟨k, hk⟩
      have hmul : (α.val : ℝ) = (k : ℝ) * (q : ℝ) + (q : ℝ) / 2 := by
        dsimp only [θ] at hk
        have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
        have h1 : (α.val : ℝ) / (q : ℝ) = (k : ℝ) + 1 / 2 := by
          exact mul_left_cancel₀ hpi_ne (show Real.pi * ((α.val : ℝ) / (q : ℝ)) = Real.pi * ((k : ℝ) + 1 / 2) by
            calc Real.pi * ((α.val : ℝ) / (q : ℝ)) = Real.pi * (α.val : ℝ) / (q : ℝ) := by ring
              _ = (2 * (k : ℝ) + 1) * Real.pi / 2 := hk
              _ = Real.pi * ((k : ℝ) + 1 / 2) := by ring)
        field_simp [hq_pos.ne'] at h1 ⊢; linarith
      have hint : (2 * (α.val : ℤ)) = (2 * k + 1) * (q : ℤ) := by
        have hR : ((2 * (α.val : ℤ) : ℤ) : ℝ) = (((2 * k + 1) * (q : ℤ) : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast hR
      have hodd_q : Odd (q : ℤ) := by rcases hq_odd with ⟨m, rfl⟩; exact ⟨m, by push_cast; ring⟩
      rcases (odd_two_mul_add_one k).mul hodd_q with ⟨r, hr⟩
      omega
    have h1mz_eq : (1 : ℂ) - z = Complex.exp ((θ : ℂ) * Complex.I) * ((2 * Real.cos θ : ℝ) : ℂ) := by
      rw [hz_exp]
      have hexp2 : Complex.exp ((2 * (θ : ℂ)) * Complex.I) =
          Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; ring
      have hexp0 : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I) = 1 := by
        rw [← Complex.exp_add]; simp
      have hcosC : ((2 * Real.cos θ : ℝ) : ℂ) =
          Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-(θ : ℂ) * Complex.I) := by
        rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]; ring
      rw [hcosC, mul_add, hexp0, hexp2]; ring
    have h1pz_eq : (1 : ℂ) + z = Complex.exp ((θ : ℂ) * Complex.I) * ((-2 * Real.sin θ : ℝ) : ℂ) * Complex.I := by
      rw [hz_exp]
      have hexp2 : Complex.exp ((2 * (θ : ℂ)) * Complex.I) =
          Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; ring
      have hexp0 : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I) = 1 := by
        rw [← Complex.exp_add]; simp
      have hsinC : ((-2 * Real.sin θ : ℝ) : ℂ) * Complex.I =
          Complex.exp (-(θ : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I) := by
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        rw [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_sin, Complex.sin]
        linear_combination -(Complex.exp (-(θ : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I)) * hI2
      rw [mul_assoc (Complex.exp ((θ : ℂ) * Complex.I)), hsinC, mul_sub, hexp0, hexp2]; ring
    have h1mz_ne : (1 : ℂ) - z ≠ 0 := by
      rw [h1mz_eq]; apply mul_ne_zero (Complex.exp_ne_zero _)
      exact_mod_cast (mul_ne_zero two_ne_zero hcos_ne)
    have hgeom : (∑ m ∈ Finset.range q, z ^ m) - 1 = ((1 : ℂ) + z) / ((1 : ℂ) - z) := by
      have hg := geom_sum_mul_neg z q
      rw [hz_pow] at hg
      have hsum_val : ∑ m ∈ Finset.range q, z ^ m = 2 / ((1 : ℂ) - z) := by
        rw [eq_div_iff h1mz_ne]; linear_combination hg
      rw [hsum_val]; field_simp [h1mz_ne]; ring
    rw [hsum_range, hgeom, h1pz_eq, h1mz_eq]
    have hexp_ne : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    have hcos_neC : (Real.cos θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos_ne
    push_cast; field_simp [hexp_ne, hcos_neC]
  set h : ℕ := (q - 1) / 2
  have h2h : 2 * h + 1 = q := by rcases hq_odd with ⟨m, rfl⟩; omega
  have hpi2q_pos : 0 < Real.pi / (2 * (q : ℝ)) := by positivity
  have hpi2q_lt : Real.pi / (2 * (q : ℝ)) < Real.pi / 2 := by
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
    nlinarith [Real.pi_pos]
  have hsin_pi2q : 0 < Real.sin (Real.pi / (2 * (q : ℝ))) :=
    Real.sin_pos_of_pos_of_lt_pi hpi2q_pos (lt_trans hpi2q_lt (by linarith [Real.pi_pos]))
  have hcos_pi2q : 0 < Real.cos (Real.pi / (2 * (q : ℝ))) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, hpi2q_lt⟩
  have hθh : Real.pi * (h : ℝ) / (q : ℝ) = Real.pi / 2 - Real.pi / (2 * (q : ℝ)) := by
    have h2hR : 2 * (h : ℝ) + 1 = (q : ℝ) := by exact_mod_cast h2h
    field_simp [hq_pos.ne']; linarith
  have hsin_h : Real.sin (Real.pi * (h : ℝ) / (q : ℝ)) = Real.cos (Real.pi / (2 * (q : ℝ))) := by
    rw [hθh, Real.sin_pi_div_two_sub]
  have hcos_h : Real.cos (Real.pi * (h : ℝ) / (q : ℝ)) = Real.sin (Real.pi / (2 * (q : ℝ))) := by
    rw [hθh, Real.cos_pi_div_two_sub]
  have htan_le : ∀ m : ℕ, m ≤ h →
      |Real.sin (Real.pi * (m : ℝ) / (q : ℝ)) / Real.cos (Real.pi * (m : ℝ) / (q : ℝ))| ≤
        Real.cos (Real.pi / (2 * (q : ℝ))) / Real.sin (Real.pi / (2 * (q : ℝ))) := fun m hm => by
    have hm_le : Real.pi * (m : ℝ) / (q : ℝ) ≤ Real.pi * (h : ℝ) / (q : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) Real.pi_pos.le) hq_pos.le
    have hlt_pi2 : Real.pi * (h : ℝ) / (q : ℝ) < Real.pi / 2 := by linarith
    have hm_nn : 0 ≤ Real.pi * (m : ℝ) / (q : ℝ) := by positivity
    have hsin_nn : 0 ≤ Real.sin (Real.pi * (m : ℝ) / (q : ℝ)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hm_nn (by linarith)
    have hsin_le : Real.sin (Real.pi * (m : ℝ) / (q : ℝ)) ≤ Real.cos (Real.pi / (2 * (q : ℝ))) := by
      rw [← hsin_h]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hlt_pi2.le hm_le
    have hcos_ge : Real.sin (Real.pi / (2 * (q : ℝ))) ≤ Real.cos (Real.pi * (m : ℝ) / (q : ℝ)) := by
      rw [← hcos_h]
      exact Real.cos_le_cos_of_nonneg_of_le_pi hm_nn (by linarith) hm_le
    have hcos_pos : 0 < Real.cos (Real.pi * (m : ℝ) / (q : ℝ)) := lt_of_lt_of_le hsin_pi2q hcos_ge
    rw [abs_of_nonneg (div_nonneg hsin_nn hcos_pos.le)]
    exact div_le_div₀ hcos_pi2q.le hsin_le hsin_pi2q hcos_ge
  refine ⟨fun α => ?_, ?_⟩
  · rw [hclosed α, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    by_cases hle : α.val ≤ h
    · exact htan_le α.val hle
    · have hm_le : q - α.val ≤ h := by have := α.val_lt; omega
      have hang : Real.pi * (α.val : ℝ) / (q : ℝ) = Real.pi - Real.pi * ((q - α.val : ℕ) : ℝ) / (q : ℝ) := by
        rw [Nat.cast_sub (le_of_lt α.val_lt)]; field_simp [hq_pos.ne']; ring
      rw [hang, Real.sin_pi_sub, Real.cos_pi_sub, div_neg, abs_neg]
      exact htan_le (q - α.val) hm_le
  · rw [hclosed (halfFreq q)]
    have hval : (halfFreq q).val = h := ZMod.val_natCast_of_lt (by omega)
    rw [hval, hsin_h, hcos_h]

/-- Exact 1D Fourier `L¹` norm and exact mean `|s_q|` of `sineMask q` (`‖s_q‖_A = 1`, `𝔼[|s_q|] = cot(π/(2q)) / q`). -/
theorem sineMask_fourierL1_and_mean_abs {q : ℕ} [NeZero q] (hq_odd : Odd q) (hq3 : 3 ≤ q) :
    (∑ α : ZMod q, ‖zmodNormFourier (fun t : ZMod q => (sineMask q t : ℂ)) α‖ = 1) ∧
    ((q : ℝ)⁻¹ * ∑ t : ZMod q, |sineMask q t| =
      (Real.cos (Real.pi / (2 * (q : ℝ))) / Real.sin (Real.pi / (2 * (q : ℝ)))) / (q : ℝ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_neC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hne_neg : halfFreq q ≠ -(halfFreq q) := by
    intro heq
    have h2 : (2 : ZMod q) * halfFreq q = 0 := by linear_combination heq
    have h2val : (2 : ZMod q) * halfFreq q = -1 := by
      unfold halfFreq
      have h2h : 2 * ((q - 1) / 2) + 1 = q := by rcases hq_odd with ⟨m, rfl⟩; omega
      have hcast : ((2 * ((q - 1) / 2) + 1 : ℕ) : ZMod q) = 0 := by rw [h2h, ZMod.natCast_self]
      push_cast at hcast; linear_combination hcast
    rw [h2val] at h2
    have h10 : (1 : ZMod q) = 0 := by linear_combination -h2
    have hv := congrArg ZMod.val h10
    have : Fact (1 < q) := ⟨by omega⟩
    rw [ZMod.val_one, ZMod.val_zero] at hv; exact one_ne_zero hv
  have hfour : ∀ α : ZMod q, zmodNormFourier (fun t : ZMod q => (sineMask q t : ℂ)) α =
      if α = -(halfFreq q) then Complex.I / 2 else if α = halfFreq q then -(Complex.I / 2) else 0 := fun α => by
    unfold zmodNormFourier zmodFourier
    have hsum : ∑ t : ZMod q, (sineMask q t : ℂ) * (ZMod.stdAddChar (α * t) : ℂ) =
        (Complex.I / 2) * ∑ t : ZMod q, (ZMod.stdAddChar ((α + halfFreq q) * t) : ℂ) +
        (-(Complex.I / 2)) * ∑ t : ZMod q, (ZMod.stdAddChar ((α - halfFreq q) * t) : ℂ) := by
      simp_rw [sineMask_eq_exp, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      congr 1
      · congr 1; refine Finset.sum_congr rfl fun t _ => ?_; rw [← AddChar.map_add_eq_mul]; congr 1; ring
      · congr 1; refine Finset.sum_congr rfl fun t _ => ?_; rw [← AddChar.map_add_eq_mul]; congr 1; ring
    rw [hsum, sum_stdAddChar_mul, sum_stdAddChar_mul]
    have h1 : α + halfFreq q = 0 ↔ α = -(halfFreq q) := ⟨fun h => eq_neg_of_add_eq_zero_left h, fun h => by rw [h, neg_add_cancel]⟩
    have h2 : α - halfFreq q = 0 ↔ α = halfFreq q := sub_eq_zero
    by_cases ha1 : α = -(halfFreq q)
    · have ha2 : α ≠ halfFreq q := fun h => hne_neg (h.symm.trans ha1)
      rw [ite_eq_left (h1.mpr ha1), ite_eq_right (mt h2.mp ha2), ite_eq_left ha1]; field_simp [hq_neC]; ring
    · by_cases ha2 : α = halfFreq q
      · rw [ite_eq_right (mt h1.mp ha1), ite_eq_left (h2.mpr ha2), ite_eq_right ha1, ite_eq_left ha2]; field_simp [hq_neC]; ring
      · rw [ite_eq_right (mt h1.mp ha1), ite_eq_right (mt h2.mp ha2), ite_eq_right ha1, ite_eq_right ha2]; simp
  refine ⟨?_, ?_⟩
  · simp_rw [hfour]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (-(halfFreq q))),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_neg, Finset.mem_univ (halfFreq q)⟩)]
    have hrest : ∑ α ∈ (Finset.univ.erase (-(halfFreq q))).erase (halfFreq q),
        ‖if α = -(halfFreq q) then Complex.I / 2 else if α = halfFreq q then -(Complex.I / 2) else 0‖ = 0 :=
      Finset.sum_eq_zero fun α hα => by
        have h1 : α ≠ halfFreq q := (Finset.mem_erase.mp hα).1
        have h2 : α ≠ -(halfFreq q) := (Finset.mem_erase.mp (Finset.mem_erase.mp hα).2).1
        simp [h1, h2]
    rw [hrest, add_zero, ite_eq_left rfl, ite_eq_right hne_neg, ite_eq_left rfl]
    simp [Complex.norm_I]; norm_num
  · have hpt_abs : ∀ t : ZMod q, |sineMask q t| = sineMask q t * oddParitySign q t := fun t => by
      by_cases ht0 : t = 0
      · subst ht0; simp [sineMask_zero, oddParitySign]
      · have hpos : 1 ≤ t.val := ZMod.val_pos.mpr ht0
        have hlt : t.val < q := t.val_lt
        obtain ⟨hs, hsin_pos⟩ := fixed_gen_sin_sign_eq_lsb hq_odd hpos hlt
        unfold sineMask oddParitySign
        rw [ite_eq_right ht0, hs]
        have hsq : ((-1 : ℝ) ^ t.val) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hsin_pos]
        linear_combination -Real.sin (Real.pi * (t.val : ℝ) / (q : ℝ)) * hsq
    have hC : ((∑ t : ZMod q, |sineMask q t| : ℝ) : ℂ) =
        ((Real.cos (Real.pi / (2 * (q : ℝ))) / Real.sin (Real.pi / (2 * (q : ℝ))) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]; simp_rw [hpt_abs, Complex.ofReal_mul, sineMask_eq_exp, add_mul, Finset.sum_add_distrib]
      have hpos_sum : ∑ t : ZMod q, (Complex.I / 2) * (ZMod.stdAddChar (halfFreq q * t) : ℂ) * (oddParitySign q t : ℂ) =
          (Complex.I / 2) * ∑ t : ZMod q, (oddParitySign q t : ℂ) * (ZMod.stdAddChar (halfFreq q * t) : ℂ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
      have hneg_sum : ∑ t : ZMod q, (-(Complex.I / 2)) * (ZMod.stdAddChar (-(halfFreq q) * t) : ℂ) * (oddParitySign q t : ℂ) =
          (-(Complex.I / 2)) * starRingEnd ℂ (∑ t : ZMod q, (oddParitySign q t : ℂ) * (ZMod.stdAddChar (halfFreq q * t) : ℂ)) := by
        rw [map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_
        conv_rhs => rw [map_mul, Complex.conj_ofReal, local_star_stdAddChar]
        have harg : -(halfFreq q * t) = -(halfFreq q) * t := by ring
        rw [harg]; ring
      rw [hpos_sum, hneg_sum, (oddParitySign_exp_sum_exact hq_odd hq3).2]
      rw [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination -((Real.cos (Real.pi / (2 * (q : ℝ))) / Real.sin (Real.pi / (2 * (q : ℝ))) : ℝ) : ℂ) * hI2
    have hR : ∑ t : ZMod q, |sineMask q t| =
        Real.cos (Real.pi / (2 * (q : ℝ))) / Real.sin (Real.pi / (2 * (q : ℝ))) :=
      Complex.ofReal_injective hC
    rw [hR, inv_mul_eq_div]

/-- `[WALL 6A — 1D]` **Exact Finite-`q` Odd-Sine Light-to-Fourier-Mass Optimality (100% Unconditional):**
For EVERY odd `q ≥ 3` and EVERY parity-sign-agreeing mask `w : ZMod q → ℝ` vanishing at the origin
(`w 0 = 0`, `w t * oddParitySign q t ≥ 0`):
`𝔼[|w|] ≤ ‖w‖_A * (cot(π / (2 q)) / q)`,
with **EXACT EQUALITY** attained by `sineMask q` (`‖s_q‖_A = 1`) and its positive scalar multiples!
(Note: this optimizes the uniform-grid `𝔼[|w|] / ‖w‖_A` ratio; circuit certificates also depend on
peak amplitude `B`, Gram diagonals, and collision terms — see `secp256k1_raphLevien_4shift_floors`.) -/
theorem wall6A_1d_oddSine_light_to_L1_optimal {q : ℕ} [NeZero q] (hq_odd : Odd q) (hq3 : 3 ≤ q) :
    (∀ w : ZMod q → ℝ, w 0 = 0 → (∀ t : ZMod q, 0 ≤ w t * oddParitySign q t) →
      (q : ℝ)⁻¹ * ∑ t : ZMod q, |w t| ≤
        (∑ α : ZMod q, ‖zmodNormFourier (fun t => (w t : ℂ)) α‖) *
          ((Real.cos (Real.pi / (2 * (q : ℝ))) / Real.sin (Real.pi / (2 * (q : ℝ)))) / (q : ℝ))) ∧
    ((q : ℝ)⁻¹ * ∑ t : ZMod q, |sineMask q t| =
      (∑ α : ZMod q, ‖zmodNormFourier (fun t => (sineMask q t : ℂ)) α‖) *
        ((Real.cos (Real.pi / (2 * (q : ℝ))) / Real.sin (Real.pi / (2 * (q : ℝ)))) / (q : ℝ))) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨fun w hw0 hagree => ?_, ?_⟩
  · have hpt_abs : ∀ t : ZMod q, |w t| = w t * oddParitySign q t := fun t => by
      by_cases ht0 : t = 0
      · subst ht0; simp [hw0, oddParitySign]
      · have h1 := abs_of_nonneg (hagree t)
        have hsb : |oddParitySign q t| = 1 := by simp [oddParitySign, ht0]
        rw [abs_mul, hsb, mul_one] at h1; exact h1
    have hsumC : (((q : ℝ)⁻¹ * ∑ t : ZMod q, |w t| : ℝ) : ℂ) =
        ∑ α : ZMod q, zmodNormFourier (fun t => (w t : ℂ)) α *
          (((q : ℂ))⁻¹ * ∑ t : ZMod q, (oddParitySign q t : ℂ) * (ZMod.stdAddChar ((-α) * t) : ℂ)) := by
      rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum]
      have hstep : ∀ t : ZMod q, ((|w t| : ℝ) : ℂ) =
          ∑ α : ZMod q, zmodNormFourier (fun u => (w u : ℂ)) α *
            ((oddParitySign q t : ℂ) * (ZMod.stdAddChar ((-α) * t) : ℂ)) := fun t => by
        rw [hpt_abs t, Complex.ofReal_mul, zmod_fourier_inversion (fun u => (w u : ℂ)) t, Finset.sum_mul]
        exact Finset.sum_congr rfl fun α _ => by ring
      simp_rw [hstep]; rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => by rw [← Finset.mul_sum]; ring
    have hnn : 0 ≤ (q : ℝ)⁻¹ * ∑ t : ZMod q, |w t| :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have hnorm := congrArg norm hsumC
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn] at hnorm; rw [hnorm]
    calc ‖∑ α : ZMod q, _‖
        ≤ ∑ α : ZMod q, ‖zmodNormFourier (fun t => (w t : ℂ)) α‖ *
            ((Real.cos (Real.pi / (2 * (q : ℝ))) / Real.sin (Real.pi / (2 * (q : ℝ)))) / (q : ℝ)) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
          rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          rw [inv_mul_eq_div]
          exact div_le_div_of_nonneg_right ((oddParitySign_exp_sum_exact hq_odd hq3).1 (-α)) hq_pos.le
      _ = _ := (Finset.sum_mul _ _ _).symm
  · obtain ⟨hL1, hmean⟩ := sineMask_fourierL1_and_mean_abs hq_odd hq3
    rw [hL1, hmean, one_mul]

/-- 2D normalized Fourier transform on `ZMod n × ZMod p`. -/
noncomputable def zmod2DNormFourier {n p : ℕ} [NeZero n] [NeZero p]
    (W : ZMod n × ZMod p → ℂ) (α : ZMod n) (η : ZMod p) : ℂ :=
  ((n : ℂ) * (p : ℂ))⁻¹ *
    ∑ k : ZMod n, ∑ y : ZMod p, W (k, y) * (ZMod.stdAddChar (α * k) : ℂ) * (ZMod.stdAddChar (η * y) : ℂ)

private lemma zmod2D_fourier_inversion {n p : ℕ} [NeZero n] [NeZero p]
    (W : ZMod n × ZMod p → ℂ) (k : ZMod n) (y : ZMod p) :
    W (k, y) = ∑ α : ZMod n, ∑ η : ZMod p,
      zmod2DNormFourier W α η * (ZMod.stdAddChar ((-α) * k) : ℂ) * (ZMod.stdAddChar ((-η) * y) : ℂ) := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have h1 : ∀ u : ZMod n, W (u, y) =
      ∑ η : ZMod p, zmodNormFourier (fun v => W (u, v)) η * (ZMod.stdAddChar ((-η) * y) : ℂ) := fun u =>
    zmod_fourier_inversion (fun v => W (u, v)) y
  have h2 := zmod_fourier_inversion (fun u => W (u, y)) k
  rw [h2]
  have hcoeff : ∀ α : ZMod n, zmodNormFourier (fun u => W (u, y)) α =
      ∑ η : ZMod p, zmod2DNormFourier W α η * (ZMod.stdAddChar ((-η) * y) : ℂ) := fun α => by
    unfold zmodNormFourier zmodFourier zmod2DNormFourier
    simp_rw [h1]
    have hinner : ∑ u : ZMod n, (∑ η : ZMod p, zmodNormFourier (fun v => W (u, v)) η * (ZMod.stdAddChar ((-η) * y) : ℂ)) *
          (ZMod.stdAddChar (α * u) : ℂ) =
        ∑ η : ZMod p, ((p : ℂ)⁻¹ * ∑ u : ZMod n, ∑ v : ZMod p, W (u, v) * (ZMod.stdAddChar (α * u) : ℂ) *
          (ZMod.stdAddChar (η * v) : ℂ)) * (ZMod.stdAddChar ((-η) * y) : ℂ) := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun η _ => ?_
      unfold zmodNormFourier zmodFourier
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [hinner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun η _ => by rw [mul_inv]; ring
  simp_rw [hcoeff, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun η _ => by ring

/-- `[WALL 6A — 2D]` **Exact Non-Separable 2D Paired-Sine Light-to-Fourier-Mass Optimality (100% Unconditional):**
For EVERY odd `n, p ≥ 3` and EVERY (possibly NON-SEPARABLE!) 2D parity-sign-agreeing kernel
`W : ZMod n × ZMod p → ℝ` vanishing on both axes (`k = 0 ∨ y = 0 → W (k, y) = 0`,
`W (k, y) * oddParitySign n k * oddParitySign p y ≥ 0`):
`𝔼[|W|] ≤ ‖W‖_A * (cot(π / (2 n)) / n) * (cot(π / (2 p)) / p)`,
with **EXACT EQUALITY** attained by `W (k, y) = sineMask n k * sineMask p y` and its positive scalar multiples! -/
theorem wall6A_2d_pairedSine_light_to_L1_optimal {n p : ℕ} [NeZero n] [NeZero p]
    (hn_odd : Odd n) (hn3 : 3 ≤ n) (hp_odd : Odd p) (hp3 : 3 ≤ p) :
    (∀ W : ZMod n × ZMod p → ℝ,
      (∀ k y, (k = 0 ∨ y = 0) → W (k, y) = 0) →
      (∀ k y, 0 ≤ W (k, y) * (oddParitySign n k * oddParitySign p y)) →
      ((n : ℝ) * (p : ℝ))⁻¹ * ∑ k : ZMod n, ∑ y : ZMod p, |W (k, y)| ≤
        (∑ α : ZMod n, ∑ η : ZMod p, ‖zmod2DNormFourier (fun ky => (W ky : ℂ)) α η‖) *
          ((Real.cos (Real.pi / (2 * (n : ℝ))) / Real.sin (Real.pi / (2 * (n : ℝ)))) / (n : ℝ)) *
          ((Real.cos (Real.pi / (2 * (p : ℝ))) / Real.sin (Real.pi / (2 * (p : ℝ)))) / (p : ℝ))) ∧
    (((n : ℝ) * (p : ℝ))⁻¹ * ∑ k : ZMod n, ∑ y : ZMod p, |sineMask n k * sineMask p y| =
      (∑ α : ZMod n, ∑ η : ZMod p, ‖zmod2DNormFourier (fun ky => ((sineMask n ky.1 * sineMask p ky.2 : ℝ) : ℂ)) α η‖) *
        ((Real.cos (Real.pi / (2 * (n : ℝ))) / Real.sin (Real.pi / (2 * (n : ℝ)))) / (n : ℝ)) *
        ((Real.cos (Real.pi / (2 * (p : ℝ))) / Real.sin (Real.pi / (2 * (p : ℝ)))) / (p : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcot_n_nn : 0 ≤ (Real.cos (Real.pi / (2 * (n : ℝ))) / Real.sin (Real.pi / (2 * (n : ℝ)))) / (n : ℝ) := by
    have := (sineMask_fourierL1_and_mean_abs hn_odd hn3).2
    rw [← this]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hcot_p_nn : 0 ≤ (Real.cos (Real.pi / (2 * (p : ℝ))) / Real.sin (Real.pi / (2 * (p : ℝ)))) / (p : ℝ) := by
    have := (sineMask_fourierL1_and_mean_abs hp_odd hp3).2
    rw [← this]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨fun W haxes hagree => ?_, ?_⟩
  · have hpt_abs : ∀ k y, |W (k, y)| = W (k, y) * (oddParitySign n k * oddParitySign p y) := fun k y => by
      by_cases hk0 : k = 0
      · rw [haxes k y (Or.inl hk0)]; simp [hk0, oddParitySign]
      · by_cases hy0 : y = 0
        · rw [haxes k y (Or.inr hy0)]; simp [hy0, oddParitySign]
        · have h1 := abs_of_nonneg (hagree k y)
          have hsb : |oddParitySign n k * oddParitySign p y| = 1 := by
            rw [abs_mul]; simp [oddParitySign, hk0, hy0]
          rw [abs_mul, hsb, mul_one] at h1; exact h1
    have hsumC : ((((n : ℝ) * (p : ℝ))⁻¹ * ∑ k : ZMod n, ∑ y : ZMod p, |W (k, y)| : ℝ) : ℂ) =
        ∑ α : ZMod n, ∑ η : ZMod p, zmod2DNormFourier (fun ky => (W ky : ℂ)) α η *
          (((n : ℂ))⁻¹ * ∑ k : ZMod n, (oddParitySign n k : ℂ) * (ZMod.stdAddChar ((-α) * k) : ℂ)) *
          (((p : ℂ))⁻¹ * ∑ y : ZMod p, (oddParitySign p y : ℂ) * (ZMod.stdAddChar ((-η) * y) : ℂ)) := by
      rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_natCast,
        Complex.ofReal_natCast, Complex.ofReal_sum]
      simp_rw [Complex.ofReal_sum]
      have hstep : ∀ k y, ((|W (k, y)| : ℝ) : ℂ) =
          ∑ α : ZMod n, ∑ η : ZMod p, zmod2DNormFourier (fun ky => (W ky : ℂ)) α η *
            ((oddParitySign n k : ℂ) * (ZMod.stdAddChar ((-α) * k) : ℂ)) *
            ((oddParitySign p y : ℂ) * (ZMod.stdAddChar ((-η) * y) : ℂ)) := fun k y => by
        rw [hpt_abs k y, Complex.ofReal_mul, Complex.ofReal_mul,
          zmod2D_fourier_inversion (fun ky => (W ky : ℂ)) k y, Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun η _ => by ring
      simp_rw [hstep]
      have hswap : (∑ k : ZMod n, ∑ y : ZMod p, ∑ α : ZMod n, ∑ η : ZMod p,
            zmod2DNormFourier (fun ky => (W ky : ℂ)) α η *
              ((oddParitySign n k : ℂ) * (ZMod.stdAddChar ((-α) * k) : ℂ)) *
              ((oddParitySign p y : ℂ) * (ZMod.stdAddChar ((-η) * y) : ℂ))) =
          ∑ α : ZMod n, ∑ η : ZMod p, zmod2DNormFourier (fun ky => (W ky : ℂ)) α η *
            (∑ k : ZMod n, (oddParitySign n k : ℂ) * (ZMod.stdAddChar ((-α) * k) : ℂ)) *
            (∑ y : ZMod p, (oddParitySign p y : ℂ) * (ZMod.stdAddChar ((-η) * y) : ℂ)) := by
        calc ∑ k : ZMod n, ∑ y : ZMod p, ∑ α : ZMod n, ∑ η : ZMod p, _
            = ∑ k : ZMod n, ∑ α : ZMod n, ∑ y : ZMod p, ∑ η : ZMod p, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ α : ZMod n, ∑ k : ZMod n, ∑ y : ZMod p, ∑ η : ZMod p, _ := Finset.sum_comm
          _ = ∑ α : ZMod n, ∑ k : ZMod n, ∑ η : ZMod p, ∑ y : ZMod p, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ α : ZMod n, ∑ η : ZMod p, ∑ k : ZMod n, ∑ y : ZMod p, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun η _ => by
              rw [Finset.mul_sum, Finset.sum_comm]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
      rw [hswap, Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun η _ => by rw [mul_inv]; ring
    have hnn : 0 ≤ ((n : ℝ) * (p : ℝ))⁻¹ * ∑ k : ZMod n, ∑ y : ZMod p, |W (k, y)| :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have hnorm := congrArg norm hsumC
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn] at hnorm; rw [hnorm]
    calc ‖∑ α : ZMod n, ∑ η : ZMod p, _‖
        ≤ ∑ α : ZMod n, ∑ η : ZMod p, ‖zmod2DNormFourier (fun ky => (W ky : ℂ)) α η‖ *
            ((Real.cos (Real.pi / (2 * (n : ℝ))) / Real.sin (Real.pi / (2 * (n : ℝ)))) / (n : ℝ)) *
            ((Real.cos (Real.pi / (2 * (p : ℝ))) / Real.sin (Real.pi / (2 * (p : ℝ)))) / (p : ℝ)) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun η _ => ?_))
          rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_inv, norm_inv, Complex.norm_natCast, Complex.norm_natCast]
          have hbn : (n : ℝ)⁻¹ * ‖∑ k : ZMod n, (oddParitySign n k : ℂ) * (ZMod.stdAddChar ((-α) * k) : ℂ)‖ ≤
              (Real.cos (Real.pi / (2 * (n : ℝ))) / Real.sin (Real.pi / (2 * (n : ℝ)))) / (n : ℝ) := by
            rw [inv_mul_eq_div]
            exact div_le_div_of_nonneg_right ((oddParitySign_exp_sum_exact hn_odd hn3).1 (-α)) hn_pos.le
          have hbp : (p : ℝ)⁻¹ * ‖∑ y : ZMod p, (oddParitySign p y : ℂ) * (ZMod.stdAddChar ((-η) * y) : ℂ)‖ ≤
              (Real.cos (Real.pi / (2 * (p : ℝ))) / Real.sin (Real.pi / (2 * (p : ℝ)))) / (p : ℝ) := by
            rw [inv_mul_eq_div]
            exact div_le_div_of_nonneg_right ((oddParitySign_exp_sum_exact hp_odd hp3).1 (-η)) hp_pos.le
          exact mul_le_mul (mul_le_mul_of_nonneg_left hbn (norm_nonneg _)) hbp (by positivity) (by positivity)
      _ = _ := by
          simp_rw [← Finset.sum_mul]
  · -- Exact attainment by `W(k, y) = sineMask n k * sineMask p y`: factorizes into 1D `L¹` and 1D mean!
    have hfact2D : ∀ α η,
        zmod2DNormFourier (fun ky => ((sineMask n ky.1 * sineMask p ky.2 : ℝ) : ℂ)) α η =
        zmodNormFourier (fun k => (sineMask n k : ℂ)) α * zmodNormFourier (fun y => (sineMask p y : ℂ)) η := fun α η => by
      unfold zmod2DNormFourier zmodNormFourier zmodFourier
      rw [mul_inv]
      calc (n : ℂ)⁻¹ * (p : ℂ)⁻¹ * ∑ k : ZMod n, ∑ y : ZMod p,
            ((sineMask n k * sineMask p y : ℝ) : ℂ) * (ZMod.stdAddChar (α * k) : ℂ) * (ZMod.stdAddChar (η * y) : ℂ)
          = (n : ℂ)⁻¹ * (p : ℂ)⁻¹ * ∑ k : ZMod n, ((sineMask n k : ℂ) * (ZMod.stdAddChar (α * k) : ℂ)) *
              ∑ y : ZMod p, (sineMask p y : ℂ) * (ZMod.stdAddChar (η * y) : ℂ) := by
            congr 1; refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by rw [Complex.ofReal_mul]; ring
        _ = (n : ℂ)⁻¹ * (∑ k : ZMod n, (sineMask n k : ℂ) * (ZMod.stdAddChar (α * k) : ℂ)) *
            ((p : ℂ)⁻¹ * ∑ y : ZMod p, (sineMask p y : ℂ) * (ZMod.stdAddChar (η * y) : ℂ)) := by
            rw [← Finset.sum_mul]; ring
    have hL1_2D : ∑ α : ZMod n, ∑ η : ZMod p,
        ‖zmod2DNormFourier (fun ky => ((sineMask n ky.1 * sineMask p ky.2 : ℝ) : ℂ)) α η‖ = 1 := by
      simp_rw [hfact2D, norm_mul, ← Finset.mul_sum, ← Finset.sum_mul,
        (sineMask_fourierL1_and_mean_abs hn_odd hn3).1, (sineMask_fourierL1_and_mean_abs hp_odd hp3).1, mul_one]
    have hmean_2D : ((n : ℝ) * (p : ℝ))⁻¹ * ∑ k : ZMod n, ∑ y : ZMod p, |sineMask n k * sineMask p y| =
        ((n : ℝ)⁻¹ * ∑ k : ZMod n, |sineMask n k|) * ((p : ℝ)⁻¹ * ∑ y : ZMod p, |sineMask p y|) := by
      simp_rw [abs_mul, ← Finset.mul_sum, ← Finset.sum_mul, mul_inv]; ring
    rw [hL1_2D, hmean_2D, (sineMask_fourierL1_and_mean_abs hn_odd hn3).2,
      (sineMask_fourierL1_and_mean_abs hp_odd hp3).2, one_mul]

/-- `[WALL 6B]` **Zero-Crossing Flattening Conservation Wall (100% Unconditional):**
For EVERY modulus `m ≥ 1` and EVERY mask `w : ZMod m → ℝ` vanishing at `0` (in particular, EVERY odd mask
`w(-t) = -w(t)`):
`𝔼[|w|] ≤ ∑_{α ≠ 0} ‖(|w|)ˆ(α)‖`!
The off-DC Fourier `L¹` norm of `|w|` can NEVER be compressed below its mean `𝔼[|w|]` — and pure `sineMask`
already saturates this conservation law (`‖|sin| - 2/π‖_A = 2/π`)! -/
theorem wall6B_zeroCrossing_flattening_wall {m : ℕ} [NeZero m] (w : ZMod m → ℝ) (hw0 : w 0 = 0) :
    (m : ℝ)⁻¹ * ∑ t : ZMod m, |w t| ≤
      ∑ α ∈ (Finset.univ : Finset (ZMod m)).erase 0, ‖zmodNormFourier (fun t => ((|w t| : ℝ) : ℂ)) α‖ := by
  have hinv := zmod_fourier_inversion (fun t => ((|w t| : ℝ) : ℂ)) 0
  simp only [hw0, abs_zero, Complex.ofReal_zero, mul_zero, AddChar.map_zero_eq_one, mul_one] at hinv
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod m))] at hinv
  have hdc : zmodNormFourier (fun t => ((|w t| : ℝ) : ℂ)) 0 = (((m : ℝ)⁻¹ * ∑ t : ZMod m, |w t| : ℝ) : ℂ) := by
    unfold zmodNormFourier zmodFourier
    simp only [zero_mul, AddChar.map_zero_eq_one, mul_one, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_natCast, Complex.ofReal_sum]
  have heq : (((m : ℝ)⁻¹ * ∑ t : ZMod m, |w t| : ℝ) : ℂ) =
      -(∑ α ∈ (Finset.univ : Finset (ZMod m)).erase 0, zmodNormFourier (fun t => ((|w t| : ℝ) : ℂ)) α) := by
    rw [← hdc]; linear_combination -hinv
  have hnn : 0 ≤ (m : ℝ)⁻¹ * ∑ t : ZMod m, |w t| :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hnorm := congrArg norm heq
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn, norm_neg] at hnorm
  rw [hnorm]
  exact norm_sum_le _ _

/-- Corollary of `[WALL 6B]`: EVERY odd mask `w(-t) = -w(t)` on `ZMod m` automatically vanishes at `0`
and obeys the flattening conservation wall! -/
theorem wall6B_odd_mask_flattening_wall {m : ℕ} [NeZero m] (w : ZMod m → ℝ)
    (hodd : ∀ t : ZMod m, w (-t) = -w t) :
    (m : ℝ)⁻¹ * ∑ t : ZMod m, |w t| ≤
      ∑ α ∈ (Finset.univ : Finset (ZMod m)).erase 0, ‖zmodNormFourier (fun t => ((|w t| : ℝ) : ℂ)) α‖ :=
  wall6B_zeroCrossing_flattening_wall w (by have h := hodd 0; simp only [neg_zero] at h; linarith)

/-- Raph Levien 2-harmonic anti-aliased plateau kernel `p_c(θ) = sin θ + c sin(3 θ)`. -/
noncomputable def raphPlateau (c θ : ℝ) : ℝ :=
  Real.sin θ + c * Real.sin (3 * θ)

/-- `[ADVANCE]` Exact properties of Raph Levien's 2-harmonic plateau `sin θ + c sin(3 θ)` (100% unconditional):
1. Factorization: `raphPlateau c θ = sin θ * (1 + 3 c - 4 c sin² θ)`;
2. Exact sign-agreement region: for `-1 / 3 ≤ c ≤ 1` and `θ ∈ [0, π]`, `0 ≤ raphPlateau c θ`;
3. Peak flattening at `c = 1 / 5` (sweet spot yielding `+15%` under `G4`-only via lower `L²` variance):
   for ALL `θ : ℝ`, `|raphPlateau (1 / 5) θ| ≤ 9 / 10 < 1` (exact squared ceiling `512 / 675 < 81 / 100`)! -/
theorem raphLevien_2harm_plateau_properties :
    (∀ c θ : ℝ, raphPlateau c θ = Real.sin θ * (1 + 3 * c - 4 * c * Real.sin θ ^ 2)) ∧
    (∀ c θ : ℝ, -1 / 3 ≤ c → c ≤ 1 → 0 ≤ θ → θ ≤ Real.pi → 0 ≤ raphPlateau c θ) ∧
    (∀ θ : ℝ, |raphPlateau (1 / 5) θ| ≤ 9 / 10) := by
  have hfact : ∀ c θ : ℝ, raphPlateau c θ = Real.sin θ * (1 + 3 * c - 4 * c * Real.sin θ ^ 2) := fun c θ => by
    unfold raphPlateau
    have h3 : Real.sin (3 * θ) = 3 * Real.sin θ - 4 * Real.sin θ ^ 3 := by
      have h2 := Real.sin_two_mul θ
      have hc2 := Real.cos_two_mul θ
      have hsc := Real.sin_sq_add_cos_sq θ
      have hadd : Real.sin (3 * θ) = Real.sin (2 * θ + θ) := by congr 1; ring
      rw [hadd, Real.sin_add, h2, hc2]
      have hcs : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith
      linear_combination (4 * Real.sin θ) * hcs
    rw [h3]; ring
  refine ⟨hfact, fun c θ hcl hch hθ0 hθpi => ?_, fun θ => ?_⟩
  · rw [hfact]
    have hs_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθpi
    have hs2_le1 : Real.sin θ ^ 2 ≤ 1 := by
      have := Real.abs_sin_le_one θ; have := pow_le_pow_left₀ (abs_nonneg _) this 2; simpa [sq_abs] using this
    have hs2_nn : 0 ≤ Real.sin θ ^ 2 := sq_nonneg _
    have hfac_nn : 0 ≤ 1 + 3 * c - 4 * c * Real.sin θ ^ 2 := by
      by_cases hc0 : 0 ≤ c
      · nlinarith
      · nlinarith
    exact mul_nonneg hs_nn hfac_nn
  · rw [hfact]
    set u : ℝ := Real.sin θ
    have hu2_le1 : u ^ 2 ≤ 1 := by
      have := Real.abs_sin_le_one θ; have := pow_le_pow_left₀ (abs_nonneg _) this 2; simpa [sq_abs] using this
    have hsq_id : (512 / 675 : ℝ) - (u * (1 + 3 * (1 / 5 : ℝ) - 4 * (1 / 5 : ℝ) * u ^ 2)) ^ 2 =
        (16 / 675 : ℝ) * (3 * u ^ 2 - 2) ^ 2 * (8 - 3 * u ^ 2) := by ring
    have hnn : 0 ≤ (16 / 675 : ℝ) * (3 * u ^ 2 - 2) ^ 2 * (8 - 3 * u ^ 2) := by
      have h8 : 0 ≤ 8 - 3 * u ^ 2 := by linarith
      have hsq : 0 ≤ (3 * u ^ 2 - 2) ^ 2 := sq_nonneg _
      positivity
    have hsq_le : (u * (1 + 3 * (1 / 5 : ℝ) - 4 * (1 / 5 : ℝ) * u ^ 2)) ^ 2 ≤ (9 / 10 : ℝ) ^ 2 := by
      linarith [show (512 / 675 : ℝ) ≤ (9 / 10 : ℝ) ^ 2 by norm_num]
    exact abs_le_of_sq_le_sq hsq_le (by norm_num)

end Section4AntiAliasingWalls

/-! ## Section 5: Bombieri–Stepanov Step 1 — Exact `(U_z(Y), B_z(S))` Lang-Isogeny Algebra & Twist Killing -/

section Section5BombieriStepanovLangAlgebra

/-- Short Weierstrass cubic `H(X) = X³ + a X + b` over any commutative ring `K`. -/
noncomputable def langWeierstrassH {K : Type*} [CommRing K] (a b : K) : K[X] :=
  Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b

/-- Artin–Schreier polynomial `D(X) = X^p - X` over `K`. -/
noncomputable def langArtinD {K : Type*} [CommRing K] (p : ℕ) : K[X] :=
  Polynomial.X ^ p - Polynomial.X

/-- **Lang-isogeny `x`-fiber polynomial `U_z(Y)`** (Bombieri–Stepanov / `evtrapper` Step 1):
`U_z(X) = H(X) * (H(X)^((p - 1)/2) + 1)^2 - (z + X^p + X) * (X^p - X)^2`. -/
noncomputable def langPolyU {K : Type*} [CommRing K] (p : ℕ) (a b z : K) : K[X] :=
  langWeierstrassH a b * (langWeierstrassH a b ^ ((p - 1) / 2) + 1) ^ 2 -
    (Polynomial.C z + Polynomial.X ^ p + Polynomial.X) * (Polynomial.X ^ p - Polynomial.X) ^ 2

/-- **Artin–Schreier quadratic-twist killing polynomial `B_z(S)`**:
`B_z(S) = (S^p - S)^2 - H(z)`. -/
noncomputable def langPolyB {K : Type*} [CommRing K] (p : ℕ) (a b z : K) : K[X] :=
  (Polynomial.X ^ p - Polynomial.X) ^ 2 - Polynomial.C ((langWeierstrassH a b).eval z)

@[simp] lemma langWeierstrassH_eval {K : Type*} [CommRing K] (a b x : K) :
    (langWeierstrassH a b).eval x = x ^ 3 + a * x + b := by
  simp [langWeierstrassH]

/-- Helper: Frobenius action on `H(X) = X³ + a X + b` over `CharP K p` with `a^p = a, b^p = b`. -/
private lemma langWeierstrassH_pow_char {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {a b : K} (ha : a ^ p = a) (hb : b ^ p = b) :
    langWeierstrassH a b ^ p = Polynomial.X ^ (3 * p) + Polynomial.C a * Polynomial.X ^ p + Polynomial.C b := by
  unfold langWeierstrassH
  rw [add_pow_char, add_pow_char, mul_pow, ← pow_mul, ← Polynomial.C_pow, ← Polynomial.C_pow, ha, hb]

/-- `[ADVANCE]` **Monicity & Exact Degree `2p + 1` of `U_z(Y)` (100% Unconditional):**
For EVERY odd prime `p ≥ 3`, EVERY field `K` of characteristic `p`, and EVERY `a, b, z ∈ K` with
`a^p = a, b^p = b`, the leading `X^(3p)` terms cancel identically and `U_z(X)` is **monic** of
exact degree **`2 * p + 1`**! -/
theorem langPolyU_monic_and_natDegree {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (hp_odd : Odd p) (hp3 : 3 ≤ p) {a b : K} (ha : a ^ p = a) (hb : b ^ p = b) (z : K) :
    (langPolyU p a b z).Monic ∧ (langPolyU p a b z).natDegree = 2 * p + 1 := by
  set H : K[X] := langWeierstrassH a b
  have h2half : 2 * ((p - 1) / 2) + 1 = p := by rcases hp_odd with ⟨m, rfl⟩; omega
  have hsucc : (p - 1) / 2 + 1 = (p + 1) / 2 := by rcases hp_odd with ⟨m, rfl⟩; omega
  have hH_pow_exp : H * (H ^ ((p - 1) / 2) + 1) ^ 2 = H ^ p + 2 * H ^ ((p + 1) / 2) + H := by
    have h1 : H * (H ^ ((p - 1) / 2)) ^ 2 = H ^ p := by
      rw [← pow_mul, mul_comm ((p - 1) / 2) 2, ← pow_succ', h2half]
    have h2 : H * H ^ ((p - 1) / 2) = H ^ ((p + 1) / 2) := by
      rw [← pow_succ', hsucc]
    linear_combination h1 + 2 * h2
  have hHp : H ^ p = Polynomial.X ^ (3 * p) + Polynomial.C a * Polynomial.X ^ p + Polynomial.C b :=
    langWeierstrassH_pow_char ha hb
  have h3p_exp : (Polynomial.X ^ p + Polynomial.X : K[X]) * (Polynomial.X ^ p - Polynomial.X) ^ 2 =
      Polynomial.X ^ (3 * p) - Polynomial.X ^ (2 * p + 1) - Polynomial.X ^ (p + 2) + Polynomial.X ^ 3 := by
    have h1 : (Polynomial.X : K[X]) ^ p * Polynomial.X ^ (2 * p) = Polynomial.X ^ (3 * p) := by
      rw [← pow_add]; congr 1; omega
    have h2 : (Polynomial.X : K[X]) ^ p * Polynomial.X ^ p = Polynomial.X ^ (2 * p) := by
      rw [← pow_add]; congr 1; omega
    have h3 : (Polynomial.X : K[X]) ^ (2 * p) * Polynomial.X = Polynomial.X ^ (2 * p + 1) := by
      rw [← pow_succ]
    have h4 : (Polynomial.X : K[X]) ^ p * (Polynomial.X ^ p * Polynomial.X) = Polynomial.X ^ (2 * p + 1) := by
      rw [← mul_assoc, h2, h3]
    have h5 : (Polynomial.X : K[X]) ^ p * Polynomial.X ^ 2 = Polynomial.X ^ (p + 2) := by
      rw [← pow_add]
    have h6 : (Polynomial.X : K[X]) * (Polynomial.X ^ p * Polynomial.X) = Polynomial.X ^ (p + 2) := by
      have : (Polynomial.X : K[X]) * (Polynomial.X ^ p * Polynomial.X) = Polynomial.X ^ p * Polynomial.X ^ 2 := by ring
      rw [this, h5]
    linear_combination h1 - 2 * h4 + h3 + h5 - 2 * h6 + (Polynomial.X ^ p + Polynomial.X) * (h2 - h2)
  let R : K[X] :=
    Polynomial.C a * Polynomial.X ^ p + Polynomial.C b + 2 * H ^ ((p + 1) / 2) + H -
      Polynomial.C z * (Polynomial.X ^ p - Polynomial.X) ^ 2 + Polynomial.X ^ (p + 2) - Polynomial.X ^ 3
  have hdecomp : langPolyU p a b z = Polynomial.X ^ (2 * p + 1) + R := by
    unfold langPolyU; change H * (H ^ ((p - 1) / 2) + 1) ^ 2 - _ = _
    rw [hH_pow_exp, hHp]
    have hsplit : (Polynomial.C z + Polynomial.X ^ p + Polynomial.X) * (Polynomial.X ^ p - Polynomial.X) ^ 2 =
        Polynomial.C z * (Polynomial.X ^ p - Polynomial.X) ^ 2 +
          (Polynomial.X ^ p + Polynomial.X) * (Polynomial.X ^ p - Polynomial.X) ^ 2 := by ring
    rw [hsplit, h3p_exp]; dsimp only [R]; ring
  have hdeg_C_mul : ∀ (c : K) (P : K[X]), (Polynomial.C c * P).degree ≤ P.degree := fun c P => by
    calc (Polynomial.C c * P).degree ≤ (Polynomial.C c).degree + P.degree := Polynomial.degree_mul_le _ _
      _ ≤ (0 : WithBot ℕ) + P.degree := add_le_add Polynomial.degree_C_le le_rfl
      _ = P.degree := zero_add _
  have hdeg_pow_coe : ∀ (P : K[X]) (d k : ℕ), P.degree ≤ (d : ℕ) →
      (P ^ k).degree ≤ ((k * d : ℕ) : WithBot ℕ) := fun P d k hP => by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [pow_succ]
      calc (P ^ m * P).degree ≤ (P ^ m).degree + P.degree := Polynomial.degree_mul_le _ _
        _ ≤ ((m * d : ℕ) : WithBot ℕ) + (d : ℕ) := add_le_add ih hP
        _ = (((m + 1) * d : ℕ) : WithBot ℕ) := by norm_cast; ring
  have hdegH : H.degree ≤ (3 : ℕ) := by
    dsimp only [H, langWeierstrassH]
    refine (Polynomial.degree_add_le _ _).trans (max_le ((Polynomial.degree_add_le _ _).trans (max_le ?_ ?_)) ?_)
    · rw [Polynomial.degree_X_pow]
    · exact (hdeg_C_mul a Polynomial.X).trans (by rw [Polynomial.degree_X]; exact_mod_cast (by omega : 1 ≤ 3))
    · exact Polynomial.degree_C_le.trans (by exact_mod_cast (by omega : 0 ≤ 3))
  have hdeg_lt_2p1 : ∀ {k : ℕ}, k < 2 * p + 1 → ∀ P : K[X], P.degree ≤ (k : ℕ) →
      P.degree < ((2 * p + 1 : ℕ) : WithBot ℕ) := fun hk _ hP =>
    lt_of_le_of_lt hP (WithBot.coe_lt_coe.mpr hk)
  have h1 : (Polynomial.C a * Polynomial.X ^ p : K[X]).degree < ((2 * p + 1 : ℕ) : WithBot ℕ) :=
    hdeg_lt_2p1 (by omega : p < 2 * p + 1) _ ((hdeg_C_mul a _).trans (by rw [Polynomial.degree_X_pow]))
  have h2 : (Polynomial.C b : K[X]).degree < ((2 * p + 1 : ℕ) : WithBot ℕ) :=
    hdeg_lt_2p1 (by omega : 0 < 2 * p + 1) _ Polynomial.degree_C_le
  have h3 : ((2 : K[X]) * H ^ ((p + 1) / 2)).degree < ((2 * p + 1 : ℕ) : WithBot ℕ) := by
    have hk_lt : ((p + 1) / 2) * 3 < 2 * p + 1 := by rcases hp_odd with ⟨m, rfl⟩; omega
    have hpow := hdeg_pow_coe H 3 ((p + 1) / 2) hdegH
    have h2eq : (2 : K[X]) = Polynomial.C (2 : K) := (map_ofNat Polynomial.C 2).symm
    rw [h2eq]
    exact hdeg_lt_2p1 hk_lt _ ((hdeg_C_mul _ _).trans hpow)
  have h4 : H.degree < ((2 * p + 1 : ℕ) : WithBot ℕ) := hdeg_lt_2p1 (by omega : 3 < 2 * p + 1) _ hdegH
  have h5 : (Polynomial.C z * (Polynomial.X ^ p - Polynomial.X) ^ 2 : K[X]).degree < ((2 * p + 1 : ℕ) : WithBot ℕ) := by
    have hD : (Polynomial.X ^ p - Polynomial.X : K[X]).degree ≤ (p : ℕ) := by
      refine (Polynomial.degree_sub_le _ _).trans (max_le (by rw [Polynomial.degree_X_pow]) ?_)
      rw [Polynomial.degree_X]; exact_mod_cast (by omega : 1 ≤ p)
    have hD2 := hdeg_pow_coe (Polynomial.X ^ p - Polynomial.X : K[X]) p 2 hD
    exact hdeg_lt_2p1 (by omega : 2 * p < 2 * p + 1) _ ((hdeg_C_mul z _).trans hD2)
  have h6 : (Polynomial.X ^ (p + 2) : K[X]).degree < ((2 * p + 1 : ℕ) : WithBot ℕ) :=
    hdeg_lt_2p1 (by omega : p + 2 < 2 * p + 1) _ (by rw [Polynomial.degree_X_pow])
  have h7 : (Polynomial.X ^ 3 : K[X]).degree < ((2 * p + 1 : ℕ) : WithBot ℕ) :=
    hdeg_lt_2p1 (by omega : 3 < 2 * p + 1) _ (by rw [Polynomial.degree_X_pow])
  have hadd_lt : ∀ {P Q : K[X]} {B : WithBot ℕ}, P.degree < B → Q.degree < B → (P + Q).degree < B :=
    fun hP hQ => (Polynomial.degree_add_le _ _).trans_lt (max_lt hP hQ)
  have hsub_lt : ∀ {P Q : K[X]} {B : WithBot ℕ}, P.degree < B → Q.degree < B → (P - Q).degree < B :=
    fun hP hQ => (Polynomial.degree_sub_le _ _).trans_lt (max_lt hP hQ)
  have hR_lt : R.degree < ((Polynomial.X ^ (2 * p + 1) : K[X])).degree := by
    rw [Polynomial.degree_X_pow]; dsimp only [R]
    exact hsub_lt (hadd_lt (hsub_lt (hadd_lt (hadd_lt (hadd_lt h1 h2) h3) h4) h5) h6) h7
  rw [hdecomp]
  refine ⟨(Polynomial.monic_X_pow (2 * p + 1)).add_of_left hR_lt, ?_⟩
  have hdeg_eq : (Polynomial.X ^ (2 * p + 1) + R : K[X]).degree = ((2 * p + 1 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt hR_lt, Polynomial.degree_X_pow]
  exact Polynomial.natDegree_eq_of_degree_eq_some hdeg_eq

/-- Prime-field evaluation of `U_z(Y)` is completely independent of `z`:
for every `y ∈ K` with `y^p = y`, `U_z(y) = H(y) * (H(y)^((p-1)/2) + 1)^2`. -/
theorem langPolyU_eval_primeField_indep {K : Type*} [CommRing K] (p : ℕ) (a b z y : K)
    (hy : y ^ p = y) :
    (langPolyU p a b z).eval y = (langWeierstrassH a b).eval y * ((langWeierstrassH a b).eval y ^ ((p - 1) / 2) + 1) ^ 2 := by
  unfold langPolyU; simp [hy]

/-- `[ADVANCE]` Exact double-root divisibility at every `𝔽_p`-non-square point `y`:
if `y^p = y` and `H(y)^((p - 1)/2) = -1`, then `(X - C y)^2 ∣ langPolyU p a b z` (independent of `z`!). -/
theorem langPolyU_double_root_of_nonsquare {K : Type*} [CommRing K] (p : ℕ) (a b z y : K)
    (hy : y ^ p = y) (hns : (langWeierstrassH a b).eval y ^ ((p - 1) / 2) = -1) :
    (Polynomial.X - Polynomial.C y) ^ 2 ∣ langPolyU p a b z := by
  have hdvd1 : Polynomial.X - Polynomial.C y ∣ langWeierstrassH a b ^ ((p - 1) / 2) + 1 := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_one, hns, neg_add_cancel]
  have hdvd2 : Polynomial.X - Polynomial.C y ∣ Polynomial.X ^ p - Polynomial.X := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, hy, sub_self]
  unfold langPolyU
  exact dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hdvd1 2) _)
    (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hdvd2 2) _)

/-- `[ADVANCE]` **Exact `𝔽_p`-Fixed-Factor Stripping down to Degree `n` (`evtrapper` Step 1):**
For EVERY prime-order fixed-generator curve `E : PrimeWeierstrassFixedGen p n` and EVERY `z : ZMod p`:
1. The non-square fixed factor `F_ns = ∏_{y ∈ 𝔽_p, ¬ E.isValidX y} (X - C y)^2` is monic of exact
   degree `2 * p - n + 1` and divides `langPolyU p E.a_c E.b_c z`;
2. Stripping `F_ns` leaves a **monic primitive Lang-fiber polynomial `U_prim : (ZMod p)[X]`** with
   `langPolyU p E.a_c E.b_c z = F_ns * U_prim` and exact degree **`U_prim.natDegree = n`**! -/
theorem langPolyU_fixed_factor_strip_deg_n {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (E : PrimeWeierstrassFixedGen p n) (z : ZMod p) :
    let S_ns : Finset (ZMod p) := Finset.univ.filter (fun y => ¬ E.isValidX y)
    let F_ns : (ZMod p)[X] := ∏ y ∈ S_ns, (Polynomial.X - Polynomial.C y) ^ 2
    F_ns.Monic ∧ F_ns.natDegree = 2 * p + 1 - n ∧
    ∃ U_prim : (ZMod p)[X],
      U_prim.Monic ∧ U_prim.natDegree = n ∧ langPolyU p E.a_c E.b_c z = F_ns * U_prim := by
  intro S_ns F_ns
  have hp3 : 3 ≤ p := by have := E.hp5; omega
  have h2half_n : 2 * ((n - 1) / 2) = n - 1 := by rcases E.hn_odd with ⟨m, rfl⟩; omega
  have h2half_p : 2 * ((p - 1) / 2) = p - 1 := by rcases E.hp_odd with ⟨m, rfl⟩; omega
  -- Compute exact cardinality `S_ns.card = p - (n - 1) / 2`:
  have hval_img : Finset.univ.filter (fun y : ZMod p => E.isValidX y) =
      (Finset.Icc 1 ((n - 1) / 2)).image E.ptX := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact E.isValidX_iff_exists_kHalf y
  have hval_card : (Finset.univ.filter (fun y : ZMod p => E.isValidX y)).card = (n - 1) / 2 := by
    rw [hval_img, Finset.card_image_of_injOn E.x_inj_half, Nat.card_Icc]; omega
  have hval_le_p : (n - 1) / 2 ≤ p := by
    have hle : (Finset.univ.filter (fun y : ZMod p => E.isValidX y)).card ≤ (Finset.univ : Finset (ZMod p)).card :=
      Finset.card_le_univ _
    rwa [hval_card, Finset.card_univ, ZMod.card] at hle
  have hSns_card : S_ns.card = p - (n - 1) / 2 := by
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod p))) (p := E.isValidX)
    rw [hval_card, Finset.card_univ, ZMod.card] at hadd
    change (Finset.univ.filter (fun y => ¬ E.isValidX y)).card = _
    omega
  have hF_mon : F_ns.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun y _ => (Polynomial.monic_X_sub_C y).pow 2
  have hF_deg : F_ns.natDegree = 2 * p + 1 - n := by
    have h1 : F_ns.natDegree = ∑ y ∈ S_ns, ((Polynomial.X - Polynomial.C y : (ZMod p)[X]) ^ 2).natDegree :=
      Polynomial.natDegree_prod_of_monic _ _ fun y _ => (Polynomial.monic_X_sub_C y).pow 2
    have h2 : ∀ y ∈ S_ns, ((Polynomial.X - Polynomial.C y : (ZMod p)[X]) ^ 2).natDegree = 2 := fun y _ => by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    rw [h1, Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, hSns_card, mul_comm,
      Nat.mul_sub_left_distrib, h2half_n]
    have hn3 : 3 ≤ n := E.hn3
    omega
  have hF_dvd : F_ns ∣ langPolyU p E.a_c E.b_c z := by
    refine Finset.prod_dvd_of_coprime ?_ fun y hy => ?_
    · intro y₁ _ y₂ _ hne
      have hcop : IsCoprime (Polynomial.X - Polynomial.C y₁) (Polynomial.X - Polynomial.C y₂) :=
        Polynomial.isCoprime_X_sub_C_of_isUnit_sub (Ne.isUnit (sub_ne_zero.mpr hne))
      exact (hcop.pow_left (m := 2)).pow_right (n := 2)
    · have hnv : ¬ E.isValidX y := (Finset.mem_filter.mp hy).2
      have hne0 : (langWeierstrassH E.a_c E.b_c).eval y ≠ 0 := by
        rw [langWeierstrassH_eval]; exact E.cubic_no_root y
      have hchi : quadraticChar (ZMod p) ((langWeierstrassH E.a_c E.b_c).eval y) = -1 := by
        rw [langWeierstrassH_eval]
        rcases quadraticChar_dichotomy (E.cubic_no_root y) with h | h
        · exact absurd h hnv
        · exact h
      have hnot_sq : ¬ IsSquare ((langWeierstrassH E.a_c E.b_c).eval y) := by
        intro hsq
        have h1 : quadraticChar (ZMod p) ((langWeierstrassH E.a_c E.b_c).eval y) = 1 :=
          (quadraticChar_one_iff_isSquare hne0).mpr hsq
        rw [h1] at hchi; norm_num at hchi
      have hdiv_eq : p / 2 = (p - 1) / 2 := by rcases E.hp_odd with ⟨m, rfl⟩; omega
      have hne1 : (langWeierstrassH E.a_c E.b_c).eval y ^ ((p - 1) / 2) ≠ 1 := by
        rw [← hdiv_eq]; exact mt (ZMod.euler_criterion p hne0).mpr hnot_sq
      have hsq1 : ((langWeierstrassH E.a_c E.b_c).eval y ^ ((p - 1) / 2)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm ((p - 1) / 2) 2, h2half_p]
        exact ZMod.pow_card_sub_one_eq_one hne0
      have hns : (langWeierstrassH E.a_c E.b_c).eval y ^ ((p - 1) / 2) = -1 := by
        rcases sq_eq_one_iff.mp hsq1 with h1 | hm1
        · exact absurd h1 hne1
        · exact hm1
      exact langPolyU_double_root_of_nonsquare p E.a_c E.b_c z y (ZMod.pow_card y) hns
  rcases hF_dvd with ⟨U_prim, hfac⟩
  obtain ⟨hU_mon, hU_deg⟩ := langPolyU_monic_and_natDegree E.hp_odd hp3 (ZMod.pow_card E.a_c) (ZMod.pow_card E.b_c) z
  have hU_ne0 : langPolyU p E.a_c E.b_c z ≠ 0 := hU_mon.ne_zero
  have hF_ne0 : F_ns ≠ 0 := hF_mon.ne_zero
  have hUp_ne0 : U_prim ≠ 0 := fun h0 => hU_ne0 (by rw [hfac, h0, mul_zero])
  have hUp_mon : U_prim.Monic := by
    have hlc := congrArg Polynomial.leadingCoeff hfac
    rw [hU_mon.leadingCoeff, Polynomial.leadingCoeff_mul, hF_mon.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hUp_deg : U_prim.natDegree = n := by
    have hd := congrArg Polynomial.natDegree hfac
    rw [hU_deg, Polynomial.natDegree_mul hF_ne0 hUp_ne0, hF_deg] at hd
    have hn3 : 3 ≤ n := E.hn3
    have hn_le_2p1 : n ≤ 2 * p + 1 := by omega
    omega
  exact ⟨hF_mon, hF_deg, U_prim, hUp_mon, hUp_deg, hfac⟩

/-- `[ADVANCE]` **Exact Lang-Isogeny Clearing Away from Poles (`x(Frob P - P) = z ↔ U_z(Y) = 0`):**
For ANY field `K` of odd prime characteristic `p ≥ 3`, ANY `(Y, W) ∈ E(K)` (`W^2 = H(Y)`), and
ANY non-prime-field `Y` (`Y^p ≠ Y`):
`((W^p + W) / (Y^p - Y))^2 - Y^p - Y = z ↔ (langPolyU p a b z).eval Y = 0`! -/
theorem langPolyU_iff_lang_x_eq {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (hp_odd : Odd p) {a b z Y W : K} (hW : W ^ 2 = (langWeierstrassH a b).eval Y) (hYp : Y ^ p ≠ Y) :
    ((W ^ p + W) / (Y ^ p - Y)) ^ 2 - Y ^ p - Y = z ↔ (langPolyU p a b z).eval Y = 0 := by
  have h2half : 2 * ((p - 1) / 2) + 1 = p := by rcases hp_odd with ⟨m, rfl⟩; omega
  have hWp : W ^ p = W * (langWeierstrassH a b).eval Y ^ ((p - 1) / 2) := by
    rw [← hW, ← pow_mul, ← pow_succ', h2half]
  have hnum : (W ^ p + W) ^ 2 = (langWeierstrassH a b).eval Y * ((langWeierstrassH a b).eval Y ^ ((p - 1) / 2) + 1) ^ 2 := by
    rw [hWp, ← mul_add_one, mul_pow, hW]
  have hden : Y ^ p - Y ≠ 0 := sub_ne_zero.mpr hYp
  have hden2 : (Y ^ p - Y) ^ 2 ≠ 0 := pow_ne_zero 2 hden
  have hev : (langPolyU p a b z).eval Y =
      (W ^ p + W) ^ 2 - (z + Y ^ p + Y) * (Y ^ p - Y) ^ 2 := by
    unfold langPolyU; simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X, hnum]
  rw [hev, div_pow]
  constructor
  · intro h
    have h1 : (W ^ p + W) ^ 2 / (Y ^ p - Y) ^ 2 = z + Y ^ p + Y := by linear_combination h
    have h2 : (W ^ p + W) ^ 2 = (z + Y ^ p + Y) * (Y ^ p - Y) ^ 2 := (div_eq_iff hden2).mp h1
    linear_combination h2
  · intro h
    have h2 : (W ^ p + W) ^ 2 = (z + Y ^ p + Y) * (Y ^ p - Y) ^ 2 := by linear_combination h
    have h1 : (W ^ p + W) ^ 2 / (Y ^ p - Y) ^ 2 = z + Y ^ p + Y := (div_eq_iff hden2).mpr h2
    linear_combination h1

/-- `[ADVANCE]` **Universal Ordinate-Square Identity `H(Y) * R² = H(z)` (100% Unconditional):**
For EVERY odd prime `p`, EVERY field `K` of characteristic `p`, `a^p = a, b^p = b`, and EVERY root
`Y ∈ K` of `U_z` with `Y^p ≠ Y`:
with `h := H(Y)`, `s := h^((p-1)/2)`, `λ₀ := (s + 1) / (Y^p - Y)`, `R := λ₀ * (Y^p - z) - s`,
we have the EXACT algebraic identity **`H(Y) * R² = H(z)`**! -/
theorem langPolyU_ordinate_square_identity {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (hp_odd : Odd p) {a b z Y : K} (ha : a ^ p = a) (hb : b ^ p = b)
    (hYp : Y ^ p ≠ Y) (hUz : (langPolyU p a b z).eval Y = 0) :
    let h := (langWeierstrassH a b).eval Y
    let s := h ^ ((p - 1) / 2)
    let lam0 := (s + 1) / (Y ^ p - Y)
    let R := lam0 * (Y ^ p - z) - s
    h * R ^ 2 = (langWeierstrassH a b).eval z := by
  intro h s lam0 R
  have h2half : 2 * ((p - 1) / 2) + 1 = p := by rcases hp_odd with ⟨m, rfl⟩; omega
  have hden : Y ^ p - Y ≠ 0 := sub_ne_zero.mpr hYp
  have hden2 : (Y ^ p - Y) ^ 2 ≠ 0 := pow_ne_zero 2 hden
  -- 1. Frobenius on `h = Y^3 + a Y + b`: `h * s^2 = h^p = (Y^p)^3 + a Y^p + b`.
  have hhs2 : h * s ^ 2 = (Y ^ p) ^ 3 + a * Y ^ p + b := by
    have h1 : h * s ^ 2 = h ^ p := by dsimp only [s]; rw [← pow_mul, mul_comm ((p - 1) / 2) 2, ← pow_succ', h2half]
    have h2 : h ^ p = (Y ^ p) ^ 3 + a * Y ^ p + b := by
      dsimp only [h]; rw [langWeierstrassH_eval, add_pow_char, add_pow_char, mul_pow, ha, hb, ← pow_mul, mul_comm 3 p, pow_mul]
    exact h1.trans h2
  -- 2. Cancel `Y^p - Y ≠ 0` from `h * (s^2 - 1) = (Y^p - Y) * ((Y^p)^2 + Y^p * Y + Y^2 + a)`:
  have hs_def : s + 1 = lam0 * (Y ^ p - Y) := by dsimp only [lam0]; exact (div_mul_cancel₀ (s + 1) hden).symm
  have ha_id : h * (s - 1) * lam0 = (Y ^ p) ^ 2 + Y ^ p * Y + Y ^ 2 + a := by
    have hdiff : h * (s - 1) * (s + 1) = (Y ^ p - Y) * ((Y ^ p) ^ 2 + Y ^ p * Y + Y ^ 2 + a) := by
      have hh : h = Y ^ 3 + a * Y + b := langWeierstrassH_eval a b Y
      linear_combination hhs2 - hh
    rw [hs_def] at hdiff
    have hdiff' : (Y ^ p - Y) * (h * (s - 1) * lam0) = (Y ^ p - Y) * ((Y ^ p) ^ 2 + Y ^ p * Y + Y ^ 2 + a) := by
      linear_combination hdiff
    exact mul_left_cancel₀ hden hdiff'
  -- 3. Solve for `z` from `U_z(Y) = 0`: `z = h * lam0^2 - Y^p - Y`.
  have hz_id : z = h * lam0 ^ 2 - Y ^ p - Y := by
    unfold langPolyU at hUz
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X] at hUz
    have h1 : h * (lam0 * (Y ^ p - Y)) ^ 2 = (z + Y ^ p + Y) * (Y ^ p - Y) ^ 2 := by
      rw [← hs_def]; exact sub_eq_zero.mp hUz
    have h2 : (Y ^ p - Y) ^ 2 * (h * lam0 ^ 2) = (Y ^ p - Y) ^ 2 * (z + Y ^ p + Y) := by linear_combination h1
    have h3 : h * lam0 ^ 2 = z + Y ^ p + Y := mul_left_cancel₀ hden2 h2
    linear_combination -h3
  -- 4. Solve for `b = h - Y^3 - a * Y`, `a = h * (s - 1) * lam0 - (Y^p)^2 - Y^p * Y - Y^2`,
  --    and `s = lam0 * (Y^p - Y) - 1`; then `h * R^2 = z^3 + a * z + b` is a 1-line universal `ring` identity!
  have hs_sub : s = lam0 * (Y ^ p - Y) - 1 := by linear_combination hs_def
  have ha_sub : a = h * (s - 1) * lam0 - (Y ^ p) ^ 2 - Y ^ p * Y - Y ^ 2 := by linear_combination -ha_id
  have hb_sub : b = h - Y ^ 3 - a * Y := by
    have hh : h = Y ^ 3 + a * Y + b := langWeierstrassH_eval a b Y
    linear_combination -hh
  rw [langWeierstrassH_eval]
  dsimp only [R]
  rw [hb_sub, hz_id, ha_sub, hs_sub]
  ring

/-- `[ADVANCE]` **Quadratic-Twist Leakage of `U_z(Y)` Alone (100% Unconditional):**
For EVERY root `Y ∈ K` of `U_z` with `Y^p ≠ Y` and `H(z) ≠ 0`:
`IsSquare (H.eval Y) ↔ IsSquare (H.eval z)`!
In particular, whenever `H(z)` is a non-square in `K`, `U_z(Y) = 0` produces ONLY quadratic-twist
roots (`¬ IsSquare (H.eval Y)`), NEVER points on `E(K)`! -/
theorem langPolyU_admits_twist_roots {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (hp_odd : Odd p) {a b z Y : K} (ha : a ^ p = a) (hb : b ^ p = b)
    (hYp : Y ^ p ≠ Y) (hUz : (langPolyU p a b z).eval Y = 0) (hHz : (langWeierstrassH a b).eval z ≠ 0) :
    IsSquare ((langWeierstrassH a b).eval Y) ↔ IsSquare ((langWeierstrassH a b).eval z) := by
  have hid := langPolyU_ordinate_square_identity hp_odd ha hb hYp hUz
  set R : K := (((langWeierstrassH a b).eval Y ^ ((p - 1) / 2) + 1) / (Y ^ p - Y)) * (Y ^ p - z) -
      (langWeierstrassH a b).eval Y ^ ((p - 1) / 2)
  change (langWeierstrassH a b).eval Y * R ^ 2 = (langWeierstrassH a b).eval z at hid
  have hR_ne : R ≠ 0 := fun h0 => hHz (by rw [← hid, h0, zero_pow two_ne_zero, mul_zero])
  constructor
  · rintro ⟨W, hW⟩
    refine ⟨W * R, ?_⟩
    rw [← hid, hW]; ring
  · rintro ⟨T, hT⟩
    refine ⟨T / R, ?_⟩
    have hmul : (langWeierstrassH a b).eval Y * R ^ 2 = T ^ 2 := hid.trans (by rw [hT, sq])
    field_simp [hR_ne]; rw [← hmul]

/-- `[ADVANCE]` **100% Quadratic-Twist Killing by `B_z(S) = (S^p - S)² - H(z)` (100% Unconditional):**
Whenever `Y^p ≠ Y`, `U_z(Y) = 0`, `B_z(S) = 0`, and `H(z) ≠ 0`, there EXISTS a unique-sign ordinate
`W ∈ K` (`W = (S^p - S) / R`) such that:
1. **`W^2 = H(Y)`** (genuine point `P = (Y, W) ∈ E(K)` — **0% twist leakage!**),
2. **`((W^p + W) / (Y^p - Y))^2 - Y^p - Y = z`** (exact `x(Frob(P) - P) = z`), AND
3. **`((W^p + W) / (Y^p - Y)) * (Y^p - z) - W^p = S^p - S`** (exact `y(Frob(P) - P) = S^p - S`)! -/
theorem langPolyB_kills_all_twist_leakage {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (hp_odd : Odd p) {a b z Y S : K} (ha : a ^ p = a) (hb : b ^ p = b)
    (hYp : Y ^ p ≠ Y) (hUz : (langPolyU p a b z).eval Y = 0) (hBz : (langPolyB p a b z).eval S = 0)
    (hHz : (langWeierstrassH a b).eval z ≠ 0) :
    ∃ W : K,
      W ^ 2 = (langWeierstrassH a b).eval Y ∧
      ((W ^ p + W) / (Y ^ p - Y)) ^ 2 - Y ^ p - Y = z ∧
      ((W ^ p + W) / (Y ^ p - Y)) * (Y ^ p - z) - W ^ p = S ^ p - S := by
  have hid := langPolyU_ordinate_square_identity hp_odd ha hb hYp hUz
  set h : K := (langWeierstrassH a b).eval Y
  set s : K := h ^ ((p - 1) / 2)
  set lam0 : K := (s + 1) / (Y ^ p - Y)
  set R : K := lam0 * (Y ^ p - z) - s
  change h * R ^ 2 = (langWeierstrassH a b).eval z at hid
  have hR_ne : R ≠ 0 := fun h0 => hHz (by rw [← hid, h0, zero_pow two_ne_zero, mul_zero])
  have hS_sq : (S ^ p - S) ^ 2 = (langWeierstrassH a b).eval z := by
    unfold langPolyB at hBz
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hBz
    exact sub_eq_zero.mp hBz
  let W : K := (S ^ p - S) / R
  have hW2 : W ^ 2 = h := by
    dsimp only [W]; rw [div_pow, hS_sq, ← hid, mul_div_cancel_right₀ _ (pow_ne_zero 2 hR_ne)]
  have h2half : 2 * ((p - 1) / 2) + 1 = p := by rcases hp_odd with ⟨m, rfl⟩; omega
  have hWp : W ^ p = W * s := by
    dsimp only [s]; rw [← hW2, ← pow_mul, ← pow_succ', h2half]
  have hlam : (W ^ p + W) / (Y ^ p - Y) = W * lam0 := by
    dsimp only [lam0]; rw [hWp, ← mul_add_one, mul_div_assoc]
  refine ⟨W, hW2, (langPolyU_iff_lang_x_eq hp_odd hW2 hYp).mpr hUz, ?_⟩
  rw [hlam, hWp]
  calc W * lam0 * (Y ^ p - z) - W * s
      = W * (lam0 * (Y ^ p - z) - s) := by ring
    _ = W * R := rfl
    _ = S ^ p - S := div_mul_cancel₀ (S ^ p - S) hR_ne

/-- `[ADVANCE]` **Bitcoin `secp256k1` (`H(X) = X³ + 7`, `a = 0, b = 7`) Bombieri–Stepanov `(U_z, B_z)` Foundation:**
Specializes all Step 1 Lang-isogeny theorems to `secp256k1` over `ZMod Secp256k1.p` AND over EVERY
field extension `K` of characteristic `Secp256k1.p`! -/
theorem secp256k1_langPolyU_B_foundation
    (E : PrimeWeierstrassFixedGen Secp256k1.p Secp256k1.n)
    (ha0 : E.a_c = 0) (hb7 : E.b_c = 7) :
    (∀ z : ZMod Secp256k1.p,
      (langPolyU Secp256k1.p (0 : ZMod Secp256k1.p) 7 z).Monic ∧
      (langPolyU Secp256k1.p (0 : ZMod Secp256k1.p) 7 z).natDegree = 2 * Secp256k1.p + 1 ∧
      ∃ U_prim : (ZMod Secp256k1.p)[X],
        U_prim.Monic ∧ U_prim.natDegree = Secp256k1.n ∧
        langPolyU Secp256k1.p (0 : ZMod Secp256k1.p) 7 z =
          (∏ y ∈ Finset.univ.filter (fun y => ¬ E.isValidX y), (Polynomial.X - Polynomial.C y) ^ 2) * U_prim) ∧
    (∀ (K : Type*) [Field K] [CharP K Secp256k1.p] (z Y S : K),
      Y ^ Secp256k1.p ≠ Y →
      (langPolyU Secp256k1.p (0 : K) 7 z).eval Y = 0 →
      (langPolyB Secp256k1.p (0 : K) 7 z).eval S = 0 →
      z ^ 3 + 7 ≠ 0 →
      ∃ W : K,
        W ^ 2 = Y ^ 3 + 7 ∧
        ((W ^ Secp256k1.p + W) / (Y ^ Secp256k1.p - Y)) ^ 2 - Y ^ Secp256k1.p - Y = z ∧
        ((W ^ Secp256k1.p + W) / (Y ^ Secp256k1.p - Y)) * (Y ^ Secp256k1.p - z) - W ^ Secp256k1.p =
          S ^ Secp256k1.p - S) := by
  have hp3 : 3 ≤ Secp256k1.p := by have := E.hp5; omega
  refine ⟨fun z => ?_, fun K _ _ z Y S hYp hUz hBz hHz => ?_⟩
  · obtain ⟨hmon, hdeg⟩ := langPolyU_monic_and_natDegree E.hp_odd hp3 (ZMod.pow_card 0) (ZMod.pow_card 7) z
    obtain ⟨_, _, U_prim, hUp_mon, hUp_deg, hfac⟩ := langPolyU_fixed_factor_strip_deg_n E z
    rw [ha0, hb7] at hfac
    exact ⟨hmon, hdeg, U_prim, hUp_mon, hUp_deg, hfac⟩
  · have h0p : (0 : K) ^ Secp256k1.p = 0 := zero_pow (by omega)
    have h7p : (7 : K) ^ Secp256k1.p = 7 := by
      have h := congrArg (ZMod.castHom (dvd_refl Secp256k1.p) K) (ZMod.pow_card (7 : ZMod Secp256k1.p))
      simpa only [map_pow, map_ofNat] using h
    have hHz' : (langWeierstrassH (0 : K) 7).eval z ≠ 0 := by simpa using hHz
    obtain ⟨W, hW2, hx, hy⟩ := langPolyB_kills_all_twist_leakage E.hp_odd h0p h7p hYp hUz hBz hHz'
    rw [langWeierstrassH_eval] at hW2
    exact ⟨W, by simpa using hW2, hx, hy⟩

end Section5BombieriStepanovLangAlgebra

/-! ## Section 6: `#print axioms` Audit -/

section AxiomAudit

#print axioms secp256k1_pairedSine_G4_only_floors
#print axioms secp256k1_pairedSine_G4E1_floors
#print axioms secp256k1_compressedKey_pairedSine_floors
#print axioms secp256k1_pairedSine_4shift_floors
#print axioms secp256k1_cosine_gMin_floors
#print axioms secp256k1_raphLevien_G4_only_floors
#print axioms secp256k1_raphLevien_4shift_floors
#print axioms secp256k1_compressedKey_4shift_floors
#print axioms wall6A_1d_oddSine_light_to_L1_optimal
#print axioms wall6A_2d_pairedSine_light_to_L1_optimal
#print axioms wall6B_zeroCrossing_flattening_wall
#print axioms raphLevien_2harm_plateau_properties
#print axioms langPolyU_monic_and_natDegree
#print axioms langPolyU_fixed_factor_strip_deg_n
#print axioms langPolyU_iff_lang_x_eq
#print axioms langPolyU_ordinate_square_identity
#print axioms langPolyU_admits_twist_roots
#print axioms langPolyB_kills_all_twist_leakage
#print axioms secp256k1_langPolyU_B_foundation

end AxiomAudit

end RhoFloor.Frontier.Track6
