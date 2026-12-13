module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic

/-!
# Track 4 Frontier Formalization: Geometric Camera Barriers, `SVD ↔ MVEE` Cantelli–Parseval Duality,
  `THR ∘ THR` Rounding Fragility, and the Frobenius Sign-Rank Real Wall

This module formalizes the verified mathematical **Walls** (guarding the rim) and **Advances**
from Track 4 (`PROOF_DRAFT.md`, `PHASE3_SKETCH.md`, and `BRIDGE_REPORT.md` Parts C–D), strictly
within `[propext, Classical.choice, Quot.sound]` with zero `sorry` and zero warnings:

1. **Section 1 — [WALL 1] Centered-Simplex MUB Adaptive Overhead-Camera Barrier
   (Lemmas 1, 1B & Theorem 1):**
   * Real Maiorana–McFarland MUBs over any characteristic-2 finite field `F` with `|F| = q`
     and nonzero `𝔽₂`-linear functional `ℓ : F →+ ZMod 2` (plus existence via `GaloisField 2 m`).
   * Centered-simplex row-deleted zero-mean matrices `A, B` with exact diagonal horizontal Gram
     `d/(d-1)(I - eeᵀ)` and asymmetric cross-Gram `{-1/(q+1), +1/(q-1)}` with fraction `(q+1)/(2q)`.
   * Full Theorem 1 lifted clouds in `ℝ^{d+3}` (`q ≥ 8`, `M ≥ 9q`): unit norm, strict safety,
     exact `> 50%` negative pair mass (`> 54.67%` at `q=8, M=72`, limiting to `9/16 = 56.25%`),
     exact diagonal Gram with strictly simple positive spectrum, strict safety of every maximizer
     on all `2R` SVD axes and all nonzero coordinate–height tilts, and `MeanCam` + `MWU` trapping
     for all `T ≥ 1`.

2. **Section 2 — [WALL 2] Oblivious Camera-Bank Exponential Lower Bound (`2^{Θ(√R)}`)
   (Lemma 2 & Theorem 2):**
   * Analytical spherical-cap tail bound `(1 - t²)^{(d-2)/2} ≤ exp(-(d-2) t²/2)` and exact
     sub-Gaussian inequality `cosh x ≤ exp(x²/2)`.
   * Exact finite Rademacher MGF product identity and two-sided Hoeffding tail cardinality bound.
   * Exact discrete signed-MUB double-counting union bound proving existence of an orthogonal
     diagonal sign-flip `D_σ ∈ O(d)` whenever `K < exp(9q/32) / (8q²) = 2^{Θ(√R)}`, yielding
     strict safety, `> 50%` negative mass, strict safety on all nonzero oblivious tilt probes,
     and the contrapositive exponential bank-size lower bound `B(R) ≤ K`.

3. **Section 3 — [WALL 3] Fixed-Step Rounding Fragility on Full-Rank Regular `THR ∘ THR`
   (Proposition 3 — `G5` Family):**
   * Exact binary linear-form bijection `(Fin n → Bool) ≃ Fin (2^n)` and `3r` strictly increasing
     cuts partitioning `{0, …, 2^n - 1}` with exact `50.0000%` slab mass (`2^{n-1}`).
   * Exact `100%` YES vs. `50%` NO separation, `1/√(2r)` top-gate regularity, constructive full-rank
     `3r` affine independence (unit lower-triangular elimination), and strictly positive-definite
     bottom-gate covariance `Σ ≻ 0`.
   * Exact necessary-and-sufficient weight-only fixed-step rounding collapse criterion
     `{r M̃, (r+1) M̃} ∩ [Θ_YES, Θ_NO) = ∅`, plus concrete `r=4, n=14, M=10⁶, u=[1,1,1,1]` witnesses
     for `η = 350,000` (collapses), `η = 800,000` (Astra non-collapse), and `η = 250,000` (divisor).

4. **Section 4 — [WALL 4 & ADVANCE 1] Acute Safe-Shell MVEE Counterexamples & Combined
   `SVD ↔ MVEE` Cantelli–Parseval Duality:**
   * **[WALL 4]** Exact John / MVEE determinant-optimality theorem for any basis `S` (via AM-GM on
     positive-definite eigenvalues), exact closed-form Origin-MVEE and Affine-MVEE Mahalanobis norms
     for the balanced acute safe shell, and certified `d = 64` barriers breaking BOTH Origin-MVEE
     and Affine-MVEE simultaneously at `> 59.6%` (Hadamard triangle) and `> 81.1%` (Rank-1 Hadamard).
   * **[ADVANCE 1]** Finite-dimensional one-sided Cantelli inequality, exact `1/k` isotropic
     cross-inner-product second moment, exact `1/√k` Parseval peak lemma, and the unified
     `SVD ↔ MVEE` Parseval–Cantelli Duality theorem proving no zero-mean `k`-isotropic guilty block
     with `> 50%` negative mass can simultaneously evade `SVD` (`k + √k ≤ d`) and `MVEE` (`r_s < r_g`).

5. **Section 5 — [WALL 5] Frobenius Sign-Rank Real Wall (OpenAI Act II `ε < 1/3` Obstruction):**
   * Upper-triangular `4 × 4` `±1` matrix `Y₄` (`‖Y₄‖_F = 4`, `det Y₄ = 8`, exact sign-rank `≤ 2`
     via `Z_{ij} = j - i + 1/2`), explicit `4`-square rational `LDLᵀ` Cholesky bound `‖Y₄ w‖₂² ≥ ‖w‖₂²`,
     Bessel inequality + 2D orthogonal kernel complement, proving that **EVERY** rank-`≤ 2` real
     matrix `Z` has relative Frobenius error `ε = ‖Y₄ - Z‖_F / ‖Y₄‖_F > 1/3` and makes OpenAI Act II's
     real-Frobenius spectral weight `θ(ε) = 1 - log₂(1 + 3ε) < 0` (vacuous).
-/

@[expose] public section

namespace RhoFloor.Frontier.Track4

open scoped BigOperators Matrix

/-! ## Section 1. [WALL 1] Real Maiorana–McFarland MUBs, Centered-Simplex Row Deletion,
  and the Adaptive Overhead-Camera Barrier (Lemmas 1, 1B & Theorem 1) -/

/-- Real `±1` character on `ZMod 2`: `0 ↦ +1`, `1 ↦ -1`. -/
def signZ2 (b : ZMod 2) : ℝ := if b = 0 then 1 else -1

@[simp] theorem signZ2_zero : signZ2 0 = 1 := rfl

@[simp] theorem signZ2_one : signZ2 1 = -1 := by
  simp [signZ2]

theorem signZ2_add (a b : ZMod 2) : signZ2 (a + b) = signZ2 a * signZ2 b := by
  have hZ2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases hZ2 a with rfl | rfl <;> rcases hZ2 b with rfl | rfl <;>
    simp [signZ2, h1, h11]

theorem signZ2_sq (a : ZMod 2) : signZ2 a ^ 2 = 1 := by
  have hZ2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  rcases hZ2 a with rfl | rfl <;> simp [signZ2, h1]

theorem abs_signZ2 (a : ZMod 2) : |signZ2 a| = 1 := by
  have hZ2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  rcases hZ2 a with rfl | rfl <;> simp [signZ2, h1]

theorem signZ2_eq_neg_one_iff (a : ZMod 2) : signZ2 a = -1 ↔ a ≠ 0 := by
  have hZ2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  rcases hZ2 a with rfl | rfl
  · simp [signZ2]; norm_num
  · simp [signZ2, h1]

theorem signZ2_eq_one_iff (a : ZMod 2) : signZ2 a = 1 ↔ a = 0 := by
  have hZ2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  rcases hZ2 a with rfl | rfl
  · simp [signZ2]
  · simp [signZ2, h1]; norm_num

/-- In a field of characteristic `2` (`∀ x, x + x = 0`), `a + b = 0 ↔ a = b`. -/
theorem char2_add_eq_zero_iff {F : Type*} [Field F] (hchar : ∀ x : F, x + x = 0) (a b : F) :
    a + b = 0 ↔ a = b := by
  constructor
  · intro h
    calc
      a = a + (b + b) := by rw [hchar b, add_zero]
      _ = (a + b) + b := by rw [add_assoc]
      _ = b := by rw [h, zero_add]
  · intro h
    subst h
    exact hchar a

theorem char2_neg_eq_self {F : Type*} [Field F] (hchar : ∀ x : F, x + x = 0) (a : F) :
    -a = a := by
  have h : a + a = 0 := hchar a
  exact neg_eq_of_add_eq_zero_right h

/-- Existence of a characteristic-2 finite field `F` of cardinality `2^m` together with a nonzero
`𝔽₂`-linear functional `ℓ : F →+ ZMod 2` for every `m ≥ 1`. -/
theorem exists_char2_field_and_functional (m : ℕ) (hm : 1 ≤ m) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F),
      Fintype.card F = 2 ^ m ∧
      (∀ x : F, x + x = 0) ∧
      ∃ (ℓ : F →+ ZMod 2), ∃ z : F, ℓ z ≠ 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype (GaloisField 2 m) := Fintype.ofFinite (GaloisField 2 m)
  refine ⟨GaloisField 2 m, inferInstance, inferInstance, Classical.decEq _, ?_, ?_, ?_⟩
  · rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 m (by omega)
  · intro x
    have h2 : (2 : GaloisField 2 m) = 0 := CharP.cast_eq_zero (GaloisField 2 m) 2
    calc
      x + x = (2 : GaloisField 2 m) * x := by ring
      _ = 0 := by rw [h2, zero_mul]
  · let b := Module.Basis.ofVectorSpace (ZMod 2) (GaloisField 2 m)
    have hne : Nonempty (Module.Basis.ofVectorSpaceIndex (ZMod 2) (GaloisField 2 m)) := by
      by_contra h
      rw [not_nonempty_iff] at h
      have h1 : (1 : GaloisField 2 m) = 0 := by
        have hr := b.sum_repr (1 : GaloisField 2 m)
        simp at hr
      exact one_ne_zero h1
    obtain ⟨i⟩ := hne
    refine ⟨(b.coord i).toAddMonoidHom, b i, ?_⟩
    simp

/-- Character orthogonality for a nonzero `𝔽₂`-linear functional `ℓ : F →+ ZMod 2` on a finite
field `F`: `∑ z : F, (-1)^{ℓ(c z)} = q` if `c = 0`, else `0`. -/
theorem char2_sum_signZ2 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (ℓ : F →+ ZMod 2) (hℓ : ∃ z : F, ℓ z ≠ 0) (c : F) :
    ∑ z : F, signZ2 (ℓ (c * z)) = if c = 0 then (Fintype.card F : ℝ) else 0 := by
  by_cases hc : c = 0
  · subst hc
    simp [signZ2]
  · simp only [hc, ite_false]
    obtain ⟨z₀, hz₀⟩ := hℓ
    let u : F := c⁻¹ * z₀
    have hcu : ℓ (c * u) ≠ 0 := by
      have : c * u = z₀ := by
        dsimp [u]
        rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
      rw [this]
      exact hz₀
    have hsign_u : signZ2 (ℓ (c * u)) = -1 := (signZ2_eq_neg_one_iff _).2 hcu
    let S : ℝ := ∑ z : F, signZ2 (ℓ (c * z))
    have hS : S = -S := by
      calc
        S = ∑ z : F, signZ2 (ℓ (c * (z + u))) := by
          symm
          exact Fintype.sum_equiv (Equiv.addRight u) _ _ (fun _ => rfl)
        _ = ∑ z : F, signZ2 (ℓ (c * z)) * signZ2 (ℓ (c * u)) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [mul_add, map_add, signZ2_add]
        _ = (∑ z : F, signZ2 (ℓ (c * z))) * (-1) := by
          rw [← Finset.sum_mul, hsign_u]
        _ = -S := by ring
    linarith

/-- For a nonzero `𝔽₂`-linear functional `ℓ : F →+ ZMod 2`, exactly half of `F` lies in `ker ℓ`. -/
theorem char2_card_ker_mul_two {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (ℓ : F →+ ZMod 2) (hℓ : ∃ z : F, ℓ z ≠ 0) :
    2 * (Finset.univ.filter (fun z : F => ℓ z = 0)).card = Fintype.card F := by
  have hsum := char2_sum_signZ2 ℓ hℓ 1
  simp only [one_mul, one_ne_zero, ite_false] at hsum
  have hsplit : ∑ z : F, signZ2 (ℓ z) =
      2 * ((Finset.univ.filter (fun z : F => ℓ z = 0)).card : ℝ) - (Fintype.card F : ℝ) := by
    have hpt : ∀ z : F, signZ2 (ℓ z) = (if ℓ z = 0 then (2 : ℝ) else 0) - 1 := by
      intro z
      by_cases hz : ℓ z = 0
      · rw [signZ2, ite_eq_left hz, ite_eq_left hz]; norm_num
      · rw [signZ2, ite_eq_right hz, ite_eq_right hz]; norm_num
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const,
      add_zero, nsmul_eq_mul, mul_one, Finset.card_univ]
    ring
  have hreal : (2 * (Finset.univ.filter (fun z : F => ℓ z = 0)).card : ℝ) = (Fintype.card F : ℝ) := by
    linarith
  exact_mod_cast hreal

/-- Real Maiorana–McFarland MUB matrix `B_α ∈ ℝ^{d × d}` (`d = |F|²`) from Track 4 Lemma 1:
`(B_α)_{(x,y),(a,b)} = (1/q) (-1)^{ℓ(α x y + a x + b y)}`. -/
noncomputable def mubMat {F : Type*} [Field F] [Fintype F]
    (ℓ : F →+ ZMod 2) (α : F) : Matrix (F × F) (F × F) ℝ :=
  fun xy ab =>
    (1 / (Fintype.card F : ℝ)) * signZ2 (ℓ (α * xy.1 * xy.2 + ab.1 * xy.1 + ab.2 * xy.2))

/-- **Lemma 1(1a) [WALL 1]:** Orthonormality `B_αᵀ B_α = I_d` for every `α ∈ F`. -/
theorem lemma1_orthonormal_left {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ∀ x : F, x + x = 0) (ℓ : F →+ ZMod 2) (hℓ : ∃ z : F, ℓ z ≠ 0) (α : F) :
    (mubMat ℓ α)ᵀ * mubMat ℓ α = 1 := by
  ext ab ab'
  have hq0 : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, mubMat]
  have hterm : ∀ xy : F × F,
      (1 / (Fintype.card F : ℝ)) * signZ2 (ℓ (α * xy.1 * xy.2 + ab.1 * xy.1 + ab.2 * xy.2)) *
      ((1 / (Fintype.card F : ℝ)) * signZ2 (ℓ (α * xy.1 * xy.2 + ab'.1 * xy.1 + ab'.2 * xy.2))) =
      (1 / (Fintype.card F : ℝ) ^ 2) *
        (signZ2 (ℓ ((ab.1 + ab'.1) * xy.1)) * signZ2 (ℓ ((ab.2 + ab'.2) * xy.2))) := by
    intro ⟨x, y⟩
    have hadd : (α * x * y + ab.1 * x + ab.2 * y) + (α * x * y + ab'.1 * x + ab'.2 * y) =
        (ab.1 + ab'.1) * x + (ab.2 + ab'.2) * y := by
      have h0 : α * x * y + α * x * y = 0 := hchar (α * x * y)
      linear_combination h0
    calc
      (1 / (Fintype.card F : ℝ)) * signZ2 (ℓ (α * x * y + ab.1 * x + ab.2 * y)) *
        ((1 / (Fintype.card F : ℝ)) * signZ2 (ℓ (α * x * y + ab'.1 * x + ab'.2 * y)))
        = (1 / (Fintype.card F : ℝ) ^ 2) *
          (signZ2 (ℓ (α * x * y + ab.1 * x + ab.2 * y)) *
           signZ2 (ℓ (α * x * y + ab'.1 * x + ab'.2 * y))) := by ring
      _ = (1 / (Fintype.card F : ℝ) ^ 2) *
          signZ2 (ℓ ((α * x * y + ab.1 * x + ab.2 * y) +
                     (α * x * y + ab'.1 * x + ab'.2 * y))) := by
          rw [← signZ2_add, ← map_add]
      _ = (1 / (Fintype.card F : ℝ) ^ 2) *
          (signZ2 (ℓ ((ab.1 + ab'.1) * x)) * signZ2 (ℓ ((ab.2 + ab'.2) * y))) := by
          rw [hadd, map_add, signZ2_add]
  simp_rw [hterm, ← Finset.mul_sum, Fintype.sum_prod_type, ← Finset.sum_mul_sum,
    char2_sum_signZ2 ℓ hℓ, char2_add_eq_zero_iff hchar]
  by_cases h1 : ab.1 = ab'.1 <;> by_cases h2 : ab.2 = ab'.2
  · have heq : ab = ab' := Prod.ext h1 h2
    simp only [heq, ite_true]
    field_simp [hq0]
  · have hne : ab ≠ ab' := fun h => h2 (congrArg Prod.snd h)
    simp [h1, h2, hne]
  · have hne : ab ≠ ab' := fun h => h1 (congrArg Prod.fst h)
    simp [h1, h2, hne]
  · have hne : ab ≠ ab' := fun h => h1 (congrArg Prod.fst h)
    simp [h1, h2, hne]

/-- **Lemma 1(1b) [WALL 1]:** Orthonormality `B_α B_αᵀ = I_d` for every `α ∈ F`. -/
theorem lemma1_orthonormal_right {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ∀ x : F, x + x = 0) (ℓ : F →+ ZMod 2) (hℓ : ∃ z : F, ℓ z ≠ 0) (α : F) :
    mubMat ℓ α * (mubMat ℓ α)ᵀ = 1 :=
  mul_eq_one_comm.mp (lemma1_orthonormal_left hchar ℓ hℓ α)

/-- **Lemma 1(2a) [WALL 1]:** Row `(0, 0)` of `B_α` is identically `+1/q`. -/
theorem lemma1_row_zero {F : Type*} [Field F] [Fintype F]
    (ℓ : F →+ ZMod 2) (α : F) (ab : F × F) :
    mubMat ℓ α (0, 0) ab = 1 / (Fintype.card F : ℝ) := by
  simp [mubMat]

/-- **Lemma 1(2b) [WALL 1]:** Row sums of `B_α` satisfy `B_α 1_d = q e_{(0,0)}`. -/
theorem lemma1_mul_ones {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ∀ x : F, x + x = 0) (ℓ : F →+ ZMod 2) (hℓ : ∃ z : F, ℓ z ≠ 0) (α : F)
    (xy : F × F) :
    ∑ ab : F × F, mubMat ℓ α xy ab = if xy = (0, 0) then (Fintype.card F : ℝ) else 0 := by
  have hq0 : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have horth := congrFun (congrFun (lemma1_orthonormal_right hchar ℓ hℓ α) xy) (0, 0)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, lemma1_row_zero] at horth
  rw [← Finset.sum_mul] at horth
  have hmul : (∑ ab : F × F, mubMat ℓ α xy ab) =
      (Fintype.card F : ℝ) * (if xy = (0, 0) then (1 : ℝ) else 0) := by
    calc
      ∑ ab : F × F, mubMat ℓ α xy ab
        = (Fintype.card F : ℝ) * ((∑ ab : F × F, mubMat ℓ α xy ab) * (1 / (Fintype.card F : ℝ))) := by
          field_simp [hq0]
      _ = (Fintype.card F : ℝ) * (if xy = (0, 0) then (1 : ℝ) else 0) := by rw [horth]
  rw [hmul]
  split_ifs <;> ring

/-- **Lemma 1(3a) [WALL 1]:** Exact closed-form entry of the cross-Gram `B_αᵀ (-B_β)` for `α ≠ β`. -/
theorem lemma1_cross_gram_entry {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ∀ x : F, x + x = 0) (ℓ : F →+ ZMod 2) (hℓ : ∃ z : F, ℓ z ≠ 0)
    {α β : F} (hαβ : α ≠ β) (ab ab' : F × F) :
    ((mubMat ℓ α)ᵀ * (-mubMat ℓ β)) ab ab' =
      -(1 / (Fintype.card F : ℝ)) *
        signZ2 (ℓ ((ab.1 + ab'.1) * ((α + β)⁻¹ * (ab.2 + ab'.2)))) := by
  have hq0 : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hΔ : α + β ≠ 0 := by
    intro h
    exact hαβ ((char2_add_eq_zero_iff hchar α β).1 h)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.neg_apply, mubMat]
  have hterm : ∀ xy : F × F,
      (1 / (Fintype.card F : ℝ)) * signZ2 (ℓ (α * xy.1 * xy.2 + ab.1 * xy.1 + ab.2 * xy.2)) *
      -((1 / (Fintype.card F : ℝ)) * signZ2 (ℓ (β * xy.1 * xy.2 + ab'.1 * xy.1 + ab'.2 * xy.2))) =
      -(1 / (Fintype.card F : ℝ) ^ 2) *
        (signZ2 (ℓ ((ab.1 + ab'.1) * xy.1)) *
         signZ2 (ℓ (((α + β) * xy.1 + (ab.2 + ab'.2)) * xy.2))) := by
    intro ⟨x, y⟩
    have hadd : (α * x * y + ab.1 * x + ab.2 * y) + (β * x * y + ab'.1 * x + ab'.2 * y) =
        (ab.1 + ab'.1) * x + ((α + β) * x + (ab.2 + ab'.2)) * y := by ring
    calc
      (1 / (Fintype.card F : ℝ)) * signZ2 (ℓ (α * x * y + ab.1 * x + ab.2 * y)) *
        -((1 / (Fintype.card F : ℝ)) * signZ2 (ℓ (β * x * y + ab'.1 * x + ab'.2 * y)))
        = -(1 / (Fintype.card F : ℝ) ^ 2) *
          (signZ2 (ℓ (α * x * y + ab.1 * x + ab.2 * y)) *
           signZ2 (ℓ (β * x * y + ab'.1 * x + ab'.2 * y))) := by ring
      _ = -(1 / (Fintype.card F : ℝ) ^ 2) *
          signZ2 (ℓ ((α * x * y + ab.1 * x + ab.2 * y) +
                     (β * x * y + ab'.1 * x + ab'.2 * y))) := by
          rw [← signZ2_add, ← map_add]
      _ = -(1 / (Fintype.card F : ℝ) ^ 2) *
          (signZ2 (ℓ ((ab.1 + ab'.1) * x)) *
           signZ2 (ℓ (((α + β) * x + (ab.2 + ab'.2)) * y))) := by
          rw [hadd, map_add, signZ2_add]
  simp_rw [hterm, ← Finset.mul_sum, Fintype.sum_prod_type, ← Finset.mul_sum,
    char2_sum_signZ2 ℓ hℓ]
  have hcond : ∀ x : F, ((α + β) * x + (ab.2 + ab'.2) = 0) ↔ x = (α + β)⁻¹ * (ab.2 + ab'.2) := by
    intro x
    rw [char2_add_eq_zero_iff hchar]
    constructor
    · intro h
      calc
        x = (α + β)⁻¹ * ((α + β) * x) := by rw [← mul_assoc, inv_mul_cancel₀ hΔ, one_mul]
        _ = (α + β)⁻¹ * (ab.2 + ab'.2) := by rw [h]
    · intro h
      rw [h, ← mul_assoc, mul_inv_cancel₀ hΔ, one_mul]
  have hsumx :
      (∑ x : F, signZ2 (ℓ ((ab.1 + ab'.1) * x)) *
        if (α + β) * x + (ab.2 + ab'.2) = 0 then (Fintype.card F : ℝ) else 0) =
      signZ2 (ℓ ((ab.1 + ab'.1) * ((α + β)⁻¹ * (ab.2 + ab'.2)))) * (Fintype.card F : ℝ) := by
    have hrew : ∀ x : F,
        signZ2 (ℓ ((ab.1 + ab'.1) * x)) *
          (if (α + β) * x + (ab.2 + ab'.2) = 0 then (Fintype.card F : ℝ) else 0) =
        if x = (α + β)⁻¹ * (ab.2 + ab'.2) then
          signZ2 (ℓ ((ab.1 + ab'.1) * x)) * (Fintype.card F : ℝ) else 0 := by
      intro x
      by_cases hx : (α + β) * x + (ab.2 + ab'.2) = 0
      · have hx' := (hcond x).1 hx
        rw [ite_eq_left hx, ite_eq_left hx']
      · have hx' : x ≠ (α + β)⁻¹ * (ab.2 + ab'.2) := fun h => hx ((hcond x).2 h)
        rw [ite_eq_right hx, ite_eq_right hx', mul_zero]
    simp_rw [hrew, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hsumx]
  field_simp [hq0]

/-- **Lemma 1(3b) [WALL 1]:** Mutual unbiasedness: every entry of `B_αᵀ (-B_β)` lies in `{-1/q, +1/q}`. -/
theorem lemma1_cross_gram_values {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ∀ x : F, x + x = 0) (ℓ : F →+ ZMod 2) (hℓ : ∃ z : F, ℓ z ≠ 0)
    {α β : F} (hαβ : α ≠ β) (ab ab' : F × F) :
    ((mubMat ℓ α)ᵀ * (-mubMat ℓ β)) ab ab' = -(1 / (Fintype.card F : ℝ)) ∨
    ((mubMat ℓ α)ᵀ * (-mubMat ℓ β)) ab ab' = 1 / (Fintype.card F : ℝ) := by
  rw [lemma1_cross_gram_entry hchar ℓ hℓ hαβ ab ab']
  by_cases h : ℓ ((ab.1 + ab'.1) * ((α + β)⁻¹ * (ab.2 + ab'.2))) = 0
  · left; simp [signZ2, h]
  · right; simp [signZ2, h]

/-- **Lemma 1(3c) [WALL 1]:** Exact negative count `(d + q)/2` in every row of `B_αᵀ (-B_β)`. -/
theorem lemma1_cross_gram_neg_count_row {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ∀ x : F, x + x = 0) (ℓ : F →+ ZMod 2) (hℓ : ∃ z : F, ℓ z ≠ 0)
    {α β : F} (hαβ : α ≠ β) (ab : F × F) :
    2 * (Finset.univ.filter (fun ab' : F × F =>
        ((mubMat ℓ α)ᵀ * (-mubMat ℓ β)) ab ab' = -(1 / (Fintype.card F : ℝ)))).card =
      Fintype.card F * Fintype.card F + Fintype.card F := by
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hΔ : α + β ≠ 0 := fun h => hαβ ((char2_add_eq_zero_iff hchar α β).1 h)
  -- Bijection `(a', b') ↦ (a + a', Δ⁻¹ * (b + b'))`
  let e : F × F ≃ F × F :=
    { toFun := fun ab' => (ab.1 + ab'.1, (α + β)⁻¹ * (ab.2 + ab'.2))
      invFun := fun uv => (ab.1 + uv.1, ab.2 + (α + β) * uv.2)
      left_inv := fun ⟨a', b'⟩ => by
        ext
        · calc ab.1 + (ab.1 + a') = (ab.1 + ab.1) + a' := by rw [add_assoc]
            _ = a' := by rw [hchar ab.1, zero_add]
        · calc ab.2 + (α + β) * ((α + β)⁻¹ * (ab.2 + b'))
              = ab.2 + ((α + β) * (α + β)⁻¹) * (ab.2 + b') := by rw [mul_assoc]
            _ = (ab.2 + ab.2) + b' := by rw [mul_inv_cancel₀ hΔ, one_mul, add_assoc]
            _ = b' := by rw [hchar ab.2, zero_add]
      right_inv := fun ⟨u, v⟩ => by
        ext
        · calc ab.1 + (ab.1 + u) = (ab.1 + ab.1) + u := by rw [add_assoc]
            _ = u := by rw [hchar ab.1, zero_add]
        · calc (α + β)⁻¹ * (ab.2 + (ab.2 + (α + β) * v))
              = (α + β)⁻¹ * ((ab.2 + ab.2) + (α + β) * v) := by rw [add_assoc]
            _ = ((α + β)⁻¹ * (α + β)) * v := by rw [hchar ab.2, zero_add, mul_assoc]
            _ = v := by rw [inv_mul_cancel₀ hΔ, one_mul] }
  have hpred : ∀ ab' : F × F,
      (((mubMat ℓ α)ᵀ * (-mubMat ℓ β)) ab ab' = -(1 / (Fintype.card F : ℝ))) ↔
      ℓ ((e ab').1 * (e ab').2) = 0 := by
    intro ab'
    rw [lemma1_cross_gram_entry hchar ℓ hℓ hαβ ab ab']
    have hinv : (1 / (Fintype.card F : ℝ)) ≠ 0 := ne_of_gt (one_div_pos.2 hqpos)
    constructor
    · intro h
      have h1 : signZ2 (ℓ ((e ab').1 * (e ab').2)) = 1 := by
        have : -(1 / (Fintype.card F : ℝ)) * signZ2 (ℓ ((e ab').1 * (e ab').2)) =
            -(1 / (Fintype.card F : ℝ)) * 1 := by simpa [e] using h
        exact mul_left_cancel₀ (neg_ne_zero.2 hinv) this
      exact (signZ2_eq_one_iff _).1 h1
    · intro h
      dsimp [e] at h
      simp [signZ2, h]
  have hcard :
      (Finset.univ.filter (fun ab' : F × F =>
        ((mubMat ℓ α)ᵀ * (-mubMat ℓ β)) ab ab' = -(1 / (Fintype.card F : ℝ)))).card =
      (Finset.univ.filter (fun uv : F × F => ℓ (uv.1 * uv.2) = 0)).card := by
    refine Finset.card_bij (fun ab' _ => e ab') ?_ ?_ ?_
    · intro ab' hab'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab' ⊢
      exact (hpred ab').1 hab'
    · intro x _ y _ hxy
      exact e.injective hxy
    · intro uv huv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huv
      refine ⟨e.symm uv, ?_, e.apply_symm_apply uv⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hpred, e.apply_symm_apply]
      exact huv
  rw [hcard]
  -- Evaluate `∑_{(u,v)} signZ2 (ℓ (u * v)) = q`
  have hsum : ∑ uv : F × F, signZ2 (ℓ (uv.1 * uv.2)) = (Fintype.card F : ℝ) := by
    rw [Fintype.sum_prod_type]
    simp_rw [char2_sum_signZ2 ℓ hℓ]
    simp
  have hsplit : ∑ uv : F × F, signZ2 (ℓ (uv.1 * uv.2)) =
      2 * ((Finset.univ.filter (fun uv : F × F => ℓ (uv.1 * uv.2) = 0)).card : ℝ) -
      ((Fintype.card F : ℝ) * (Fintype.card F : ℝ)) := by
    have hpt : ∀ uv : F × F, signZ2 (ℓ (uv.1 * uv.2)) =
        (if ℓ (uv.1 * uv.2) = 0 then (2 : ℝ) else 0) - 1 := by
      intro uv
      by_cases hz : ℓ (uv.1 * uv.2) = 0
      · rw [signZ2, ite_eq_left hz, ite_eq_left hz]; norm_num
      · rw [signZ2, ite_eq_right hz, ite_eq_right hz]; norm_num
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const,
      add_zero, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_prod, Nat.cast_mul]
    ring
  have hreal : (2 * (Finset.univ.filter (fun uv : F × F => ℓ (uv.1 * uv.2) = 0)).card : ℝ) =
      ((Fintype.card F * Fintype.card F + Fintype.card F : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hreal

/-- **Lemma 1(3d) [WALL 1]:** Every row sum of `B_αᵀ (-B_β)` equals `-1`. -/
theorem lemma1_cross_gram_row_sum {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ∀ x : F, x + x = 0) (ℓ : F →+ ZMod 2) (hℓ : ∃ z : F, ℓ z ≠ 0)
    (α β : F) (ab : F × F) :
    ∑ ab' : F × F, ((mubMat ℓ α)ᵀ * (-mubMat ℓ β)) ab ab' = -1 := by
  have hq0 : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  calc
    ∑ ab' : F × F, ((mubMat ℓ α)ᵀ * (-mubMat ℓ β)) ab ab'
      = ∑ xy : F × F, mubMat ℓ α xy ab * (∑ ab' : F × F, -mubMat ℓ β xy ab') := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.neg_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun xy _ => ?_
        rw [← Finset.mul_sum]
    _ = ∑ xy : F × F, mubMat ℓ α xy ab *
          -(if xy = (0, 0) then (Fintype.card F : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun xy _ => ?_
        rw [Finset.sum_neg_distrib, lemma1_mul_ones hchar ℓ hℓ β xy]
    _ = mubMat ℓ α (0, 0) ab * -(Fintype.card F : ℝ) := by
        have hrew : ∀ xy : F × F,
            mubMat ℓ α xy ab * -(if xy = (0, 0) then (Fintype.card F : ℝ) else 0) =
            if xy = (0, 0) then mubMat ℓ α (0, 0) ab * -(Fintype.card F : ℝ) else 0 := by
          intro xy
          by_cases h : xy = (0, 0) <;> simp [h]
        simp_rw [hrew, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    _ = -1 := by
        rw [lemma1_row_zero]
        field_simp [hq0]

/-! ### Lemma 1B — Centered-Simplex Zero-Mean MUB Matrices (`A, B`) -/

/-- Centered-simplex MUB matrix `A = √(d/(d-1)) (I_d - e eᵀ) B_α` obtained by deleting row `(0,0)`
and renormalizing columns to unit `ℓ₂`-norm. -/
noncomputable def centeredMubA {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (ℓ : F →+ ZMod 2) (α : F) : Matrix (F × F) (F × F) ℝ :=
  fun xy ab =>
    if xy = (0, 0) then 0
    else Real.sqrt ((Fintype.card F : ℝ) ^ 2 / ((Fintype.card F : ℝ) ^ 2 - 1)) * mubMat ℓ α xy ab

/-- Centered-simplex MUB matrix `B = √(d/(d-1)) (I_d - e eᵀ) (-B_β)`. -/
noncomputable def centeredMubB {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (ℓ : F →+ ZMod 2) (β : F) : Matrix (F × F) (F × F) ℝ :=
  fun xy ab =>
    if xy = (0, 0) then 0
    else Real.sqrt ((Fintype.card F : ℝ) ^ 2 / ((Fintype.card F : ℝ) ^ 2 - 1)) * (-mubMat ℓ β xy ab)

/-- **Lemma 1B(1a) [WALL 1]:** Row `(0, 0)` of `A` and `B` is identically zero. -/
@[simp] theorem lemma1B_row_zero_A {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (ℓ : F →+ ZMod 2) (α : F) (ab : F × F) :
    centeredMubA ℓ α (0, 0) ab = 0 := by simp [centeredMubA]

@[simp] theorem lemma1B_row_zero_B {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (ℓ : F →+ ZMod 2) (β : F) (ab : F × F) :
    centeredMubB ℓ β (0, 0) ab = 0 := by simp [centeredMubB]

/-- **Lemma 1B(1b) [WALL 1]:** Uniform off-`(0,0)` entry magnitude `1 / √(d - 1)`. -/
theorem lemma1B_entry_abs_A {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : 2 ≤ Fintype.card F) (ℓ : F →+ ZMod 2) (α : F)
    {xy : F × F} (hxy : xy ≠ (0, 0)) (ab : F × F) :
    |centeredMubA ℓ α xy ab| = 1 / Real.sqrt ((Fintype.card F : ℝ) ^ 2 - 1) := by
  have hqR : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq
  have hd1 : (0 : ℝ) < (Fintype.card F : ℝ) ^ 2 - 1 := by nlinarith
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  simp only [centeredMubA, hxy, ite_false, mubMat, abs_mul, abs_signZ2, mul_one]
  rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (one_div_pos.2 hqpos)]
  rw [Real.sqrt_div (by positivity), Real.sqrt_sq hqpos.le]
  field_simp [hqpos.ne', (Real.sqrt_pos.2 hd1).ne']

theorem lemma1B_entry_abs_B {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : 2 ≤ Fintype.card F) (ℓ : F →+ ZMod 2) (β : F)
    {xy : F × F} (hxy : xy ≠ (0, 0)) (ab : F × F) :
    |centeredMubB ℓ β xy ab| = 1 / Real.sqrt ((Fintype.card F : ℝ) ^ 2 - 1) := by
  have h : |centeredMubB ℓ β xy ab| = |centeredMubA ℓ β xy ab| := by
    simp [centeredMubA, centeredMubB, hxy]
  rw [h]
  exact lemma1B_entry_abs_A hq ℓ β hxy ab

/-- **Lemma 1B(1c) [WALL 1]:** Every column of `A` and `B` is a unit vector in `S^{d-1}`. -/
theorem lemma1B_col_unit_norm_A {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : 2 ≤ Fintype.card F) (ℓ : F →+ ZMod 2) (α : F) (ab : F × F) :
    ∑ xy : F × F, (centeredMubA ℓ α xy ab) ^ 2 = 1 := by
  have hqR : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq
  have hd1 : (0 : ℝ) < (Fintype.card F : ℝ) ^ 2 - 1 := by nlinarith
  have hsq : ∀ xy : F × F, (centeredMubA ℓ α xy ab) ^ 2 =
      if xy = (0, 0) then 0 else 1 / ((Fintype.card F : ℝ) ^ 2 - 1) := by
    intro xy
    by_cases hxy : xy = (0, 0)
    · simp [hxy]
    · simp only [hxy, ite_false]
      rw [← sq_abs, lemma1B_entry_abs_A hq ℓ α hxy ab, div_pow, one_pow, Real.sq_sqrt hd1.le]
  simp_rw [hsq]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun xy : F × F => ¬xy = (0, 0))).card =
      Fintype.card F * Fintype.card F - 1 := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (F × F)))
      (p := fun xy => xy = (0, 0))
    have h2 : (Finset.univ.filter (fun xy : F × F => xy = (0, 0))).card = 1 := by
      have : Finset.univ.filter (fun xy : F × F => xy = (0, 0)) = {(0, 0)} := by
        ext xy; simp
      rw [this, Finset.card_singleton]
    rw [h2, Finset.card_univ, Fintype.card_prod] at h1
    omega
  rw [hcard]
  have hge1 : 1 ≤ Fintype.card F * Fintype.card F := by nlinarith
  rw [Nat.cast_sub hge1, Nat.cast_mul, Nat.cast_one]
  have hne : (Fintype.card F : ℝ) * (Fintype.card F : ℝ) - 1 ≠ 0 := by nlinarith
  have hsq_eq : (Fintype.card F : ℝ) ^ 2 - 1 = (Fintype.card F : ℝ) * (Fintype.card F : ℝ) - 1 := by
    ring
  rw [hsq_eq]
  field_simp [hne]

theorem lemma1B_col_unit_norm_B {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : 2 ≤ Fintype.card F) (ℓ : F →+ ZMod 2) (β : F) (ab : F × F) :
    ∑ xy : F × F, (centeredMubB ℓ β xy ab) ^ 2 = 1 := by
  have heq : ∀ xy : F × F, (centeredMubB ℓ β xy ab) ^ 2 = (centeredMubA ℓ β xy ab) ^ 2 := by
    intro xy; by_cases h : xy = (0, 0) <;> simp [centeredMubA, centeredMubB, h]
  simp_rw [heq]
  exact lemma1B_col_unit_norm_A hq ℓ β ab

/-- **Lemma 1B(2) [WALL 1]:** Exact zero horizontal mean: `A 1_d = B 1_d = 0_d`. -/
theorem lemma1B_zero_mean_A {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ∀ x : F, x + x = 0) (ℓ : F →+ ZMod 2) (hℓ : ∃ z : F, ℓ z ≠ 0)
    (α : F) (xy : F × F) :
    ∑ ab : F × F, centeredMubA ℓ α xy ab = 0 := by
  by_cases hxy : xy = (0, 0)
  · simp [hxy]
  · simp only [centeredMubA, hxy, ite_false, ← Finset.mul_sum]
    rw [lemma1_mul_ones hchar ℓ hℓ α xy, ite_eq_right hxy, mul_zero]

theorem lemma1B_zero_mean_B {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ∀ x : F, x + x = 0) (ℓ : F →+ ZMod 2) (hℓ : ∃ z : F, ℓ z ≠ 0)
    (β : F) (xy : F × F) :
    ∑ ab : F × F, centeredMubB ℓ β xy ab = 0 := by
  by_cases hxy : xy = (0, 0)
  · simp [hxy]
  · simp only [centeredMubB, hxy, ite_false, mul_neg, Finset.sum_neg_distrib, ← Finset.mul_sum]
    rw [lemma1_mul_ones hchar ℓ hℓ β xy, ite_eq_right hxy, mul_zero, neg_zero]

/-- **Lemma 1B(3) [WALL 1]:** Exact diagonal horizontal Gram matrices
`A Aᵀ = B Bᵀ = (d / (d - 1)) (I_d - e eᵀ)`. -/
theorem lemma1B_gram_diag_A {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ∀ x : F, x + x = 0) (hq : 2 ≤ Fintype.card F)
    (ℓ : F →+ ZMod 2) (hℓ : ∃ z : F, ℓ z ≠ 0) (α : F) (xy xy' : F × F) :
    (centeredMubA ℓ α * (centeredMubA ℓ α)ᵀ) xy xy' =
      if xy = xy' ∧ xy ≠ (0, 0) then
        (Fintype.card F : ℝ) ^ 2 / ((Fintype.card F : ℝ) ^ 2 - 1)
      else 0 := by
  have hqR : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq
  have hd1 : (0 : ℝ) < (Fintype.card F : ℝ) ^ 2 - 1 := by nlinarith
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  by_cases hxy : xy = (0, 0)
  · simp [hxy]
  · by_cases hxy' : xy' = (0, 0)
    · simp [hxy']
    · simp only [centeredMubA, hxy, hxy', ite_false]
      have hfactor : ∀ ab : F × F,
          (Real.sqrt ((Fintype.card F : ℝ) ^ 2 / ((Fintype.card F : ℝ) ^ 2 - 1)) * mubMat ℓ α xy ab) *
          (Real.sqrt ((Fintype.card F : ℝ) ^ 2 / ((Fintype.card F : ℝ) ^ 2 - 1)) * mubMat ℓ α xy' ab) =
          ((Fintype.card F : ℝ) ^ 2 / ((Fintype.card F : ℝ) ^ 2 - 1)) *
            (mubMat ℓ α xy ab * mubMat ℓ α xy' ab) := by
        intro ab
        have hs : Real.sqrt ((Fintype.card F : ℝ) ^ 2 / ((Fintype.card F : ℝ) ^ 2 - 1)) *
            Real.sqrt ((Fintype.card F : ℝ) ^ 2 / ((Fintype.card F : ℝ) ^ 2 - 1)) =
            (Fintype.card F : ℝ) ^ 2 / ((Fintype.card F : ℝ) ^ 2 - 1) :=
          Real.mul_self_sqrt (by positivity)
        calc
          _ = (Real.sqrt ((Fintype.card F : ℝ) ^ 2 / ((Fintype.card F : ℝ) ^ 2 - 1)) *
               Real.sqrt ((Fintype.card F : ℝ) ^ 2 / ((Fintype.card F : ℝ) ^ 2 - 1))) *
              (mubMat ℓ α xy ab * mubMat ℓ α xy' ab) := by ring
          _ = _ := by rw [hs]
      simp_rw [hfactor, ← Finset.mul_sum]
      have horth := congrFun (congrFun (lemma1_orthonormal_right hchar ℓ hℓ α) xy) xy'
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at horth
      rw [horth]
      by_cases heq : xy = xy'
      · simp [heq, hxy']
      · simp [heq]

theorem lemma1B_gram_diag_B {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ∀ x : F, x + x = 0) (hq : 2 ≤ Fintype.card F)
    (ℓ : F →+ ZMod 2) (hℓ : ∃ z : F, ℓ z ≠ 0) (β : F) (xy xy' : F × F) :
    (centeredMubB ℓ β * (centeredMubB ℓ β)ᵀ) xy xy' =
      if xy = xy' ∧ xy ≠ (0, 0) then
        (Fintype.card F : ℝ) ^ 2 / ((Fintype.card F : ℝ) ^ 2 - 1)
      else 0 := by
  have heq : (centeredMubB ℓ β * (centeredMubB ℓ β)ᵀ) xy xy' =
      (centeredMubA ℓ β * (centeredMubA ℓ β)ᵀ) xy xy' := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun ab _ => ?_
    by_cases h1 : xy = (0, 0) <;> by_cases h2 : xy' = (0, 0) <;>
      simp [centeredMubA, centeredMubB, h1, h2]
  rw [heq]
  exact lemma1B_gram_diag_A hchar hq ℓ hℓ β xy xy'

/-- **Lemma 1B(4a) [WALL 1]:** Exact rank-1 shift formula
`(Aᵀ B)_{ij} = (d/(d-1)) ((B_αᵀ (-B_β))_{ij} + 1/d)`. -/
theorem lemma1B_cross_gram_shift {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : 2 ≤ Fintype.card F) (ℓ : F →+ ZMod 2) (α β : F) (ab ab' : F × F) :
    ((centeredMubA ℓ α)ᵀ * centeredMubB ℓ β) ab ab' =
      ((Fintype.card F : ℝ) ^ 2 / ((Fintype.card F : ℝ) ^ 2 - 1)) *
        (((mubMat ℓ α)ᵀ * (-mubMat ℓ β)) ab ab' + 1 / (Fintype.card F : ℝ) ^ 2) := by
  have hqR : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq
  have hd1 : (0 : ℝ) < (Fintype.card F : ℝ) ^ 2 - 1 := by nlinarith
  have hs : Real.sqrt ((Fintype.card F : ℝ) ^ 2 / ((Fintype.card F : ℝ) ^ 2 - 1)) *
      Real.sqrt ((Fintype.card F : ℝ) ^ 2 / ((Fintype.card F : ℝ) ^ 2 - 1)) =
      (Fintype.card F : ℝ) ^ 2 / ((Fintype.card F : ℝ) ^ 2 - 1) :=
    Real.mul_self_sqrt (by positivity)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.neg_apply]
  have hsplit : ∑ xy : F × F, centeredMubA ℓ α xy ab * centeredMubB ℓ β xy ab' =
      ((Fintype.card F : ℝ) ^ 2 / ((Fintype.card F : ℝ) ^ 2 - 1)) *
        ∑ xy : F × F,
          if xy = (0, 0) then 0 else mubMat ℓ α xy ab * (-mubMat ℓ β xy ab') := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun xy _ => ?_
    by_cases hxy : xy = (0, 0)
    · simp [centeredMubA, centeredMubB, hxy]
    · simp only [centeredMubA, centeredMubB, hxy, ite_false]
      calc
        _ = (Real.sqrt ((Fintype.card F : ℝ) ^ 2 / ((Fintype.card F : ℝ) ^ 2 - 1)) *
             Real.sqrt ((Fintype.card F : ℝ) ^ 2 / ((Fintype.card F : ℝ) ^ 2 - 1))) *
            (mubMat ℓ α xy ab * (-mubMat ℓ β xy ab')) := by ring
        _ = _ := by rw [hs]
  rw [hsplit]
  congr 1
  have hzero : mubMat ℓ α (0, 0) ab * (-mubMat ℓ β (0, 0) ab') =
      -(1 / (Fintype.card F : ℝ) ^ 2) := by
    rw [lemma1_row_zero, lemma1_row_zero]
    ring
  have hsum_eq : (∑ xy : F × F, if xy = (0, 0) then (0 : ℝ) else mubMat ℓ α xy ab * (-mubMat ℓ β xy ab')) +
      mubMat ℓ α (0, 0) ab * (-mubMat ℓ β (0, 0) ab') =
      ∑ xy : F × F, mubMat ℓ α xy ab * (-mubMat ℓ β xy ab') := by
    have h1 := Finset.add_sum_erase (s := (Finset.univ : Finset (F × F)))
      (f := fun xy => mubMat ℓ α xy ab * (-mubMat ℓ β xy ab')) (a := (0, 0)) (Finset.mem_univ _)
    have h2 : ∑ xy : F × F, (if xy = (0, 0) then (0 : ℝ) else mubMat ℓ α xy ab * (-mubMat ℓ β xy ab')) =
        ∑ xy ∈ Finset.univ.erase (0, 0), mubMat ℓ α xy ab * (-mubMat ℓ β xy ab') := by
      have h2' : ∑ xy : F × F, (if xy = (0, 0) then (0 : ℝ) else mubMat ℓ α xy ab * (-mubMat ℓ β xy ab')) =
          ∑ xy : F × F, (if xy ≠ (0, 0) then mubMat ℓ α xy ab * (-mubMat ℓ β xy ab') else (0 : ℝ)) := by
        refine Finset.sum_congr rfl fun xy _ => by by_cases h : xy = (0, 0) <;> simp [h]
      rw [h2', ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext xy; simp [and_comm]
    rw [h2]; linarith
  linarith

/-- **Lemma 1B(4b) [WALL 1]:** Exact asymmetric two-point cross-Gram `{-1/(q+1), +1/(q-1)}`. -/
theorem lemma1B_cross_gram_values {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ∀ x : F, x + x = 0) (hq : 2 ≤ Fintype.card F)
    (ℓ : F →+ ZMod 2) (hℓ : ∃ z : F, ℓ z ≠ 0)
    {α β : F} (hαβ : α ≠ β) (ab ab' : F × F) :
    ((centeredMubA ℓ α)ᵀ * centeredMubB ℓ β) ab ab' =
      if ((mubMat ℓ α)ᵀ * (-mubMat ℓ β)) ab ab' = -(1 / (Fintype.card F : ℝ))
      then -(1 / ((Fintype.card F : ℝ) + 1))
      else 1 / ((Fintype.card F : ℝ) - 1) := by
  have hqR : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq
  have hqm1 : (Fintype.card F : ℝ) - 1 ≠ 0 := by linarith
  have hqp1 : (Fintype.card F : ℝ) + 1 ≠ 0 := by linarith
  have hq0 : (Fintype.card F : ℝ) ≠ 0 := by linarith
  have hd1 : (Fintype.card F : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  rw [lemma1B_cross_gram_shift hq ℓ α β ab ab']
  rcases lemma1_cross_gram_values hchar ℓ hℓ hαβ ab ab' with hneg | hpos
  · rw [hneg, ite_eq_left rfl]
    field_simp [hq0, hqm1, hqp1, hd1]
    ring
  · have hne : (1 / (Fintype.card F : ℝ)) ≠ -(1 / (Fintype.card F : ℝ)) := by
      have : (0 : ℝ) < 1 / (Fintype.card F : ℝ) := by positivity
      linarith
    rw [hpos, ite_eq_right hne]
    field_simp [hq0, hqm1, hqp1, hd1]
    ring

/-- **Lemma 1B(4c) [WALL 1]:** Exact zero row sums of `Aᵀ B`. -/
theorem lemma1B_cross_gram_row_sum {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ∀ x : F, x + x = 0) (ℓ : F →+ ZMod 2) (hℓ : ∃ z : F, ℓ z ≠ 0)
    (α β : F) (ab : F × F) :
    ∑ ab' : F × F, ((centeredMubA ℓ α)ᵀ * centeredMubB ℓ β) ab ab' = 0 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun xy _ => ?_
  rw [← Finset.mul_sum, lemma1B_zero_mean_B hchar ℓ hℓ β xy, mul_zero]

/-! ### Theorem 1 — Centered-Simplex Adaptive Overhead-Camera Barrier (`> 50%` Negative) -/

/-- Coordinates of `ℝ^R` (`R = d + 3`) for Theorem 1: vertical axis `vert`, `d` MUB rows
(`mub (0,0)` is the deleted row `e₁`), and two auxiliary axes `aux1`, `aux2`. -/
inductive Thm1Coord (F : Type*) where
  | vert
  | mub (xy : F × F)
  | aux1
  | aux2
  deriving DecidableEq

instance {F : Type*} [Fintype F] : Fintype (Thm1Coord F) :=
  Fintype.ofEquiv (Unit ⊕ (F × F) ⊕ Bool)
    { toFun := fun
        | Sum.inl () => Thm1Coord.vert
        | Sum.inr (Sum.inl xy) => Thm1Coord.mub xy
        | Sum.inr (Sum.inr false) => Thm1Coord.aux1
        | Sum.inr (Sum.inr true) => Thm1Coord.aux2
      invFun := fun
        | Thm1Coord.vert => Sum.inl ()
        | Thm1Coord.mub xy => Sum.inr (Sum.inl xy)
        | Thm1Coord.aux1 => Sum.inr (Sum.inr false)
        | Thm1Coord.aux2 => Sum.inr (Sum.inr true)
      left_inv := by rintro (⟨⟩ | xy | ⟨⟩ | ⟨⟩) <;> rfl
      right_inv := by rintro (_ | _ | _ | _) <;> rfl }

theorem card_thm1Coord (F : Type*) [Fintype F] :
    Fintype.card (Thm1Coord F) = Fintype.card F ^ 2 + 3 := by
  let e : Thm1Coord F ≃ Unit ⊕ (F × F) ⊕ Bool :=
    { toFun := fun
        | Thm1Coord.vert => Sum.inl ()
        | Thm1Coord.mub xy => Sum.inr (Sum.inl xy)
        | Thm1Coord.aux1 => Sum.inr (Sum.inr false)
        | Thm1Coord.aux2 => Sum.inr (Sum.inr true)
      invFun := fun
        | Sum.inl () => Thm1Coord.vert
        | Sum.inr (Sum.inl xy) => Thm1Coord.mub xy
        | Sum.inr (Sum.inr false) => Thm1Coord.aux1
        | Sum.inr (Sum.inr true) => Thm1Coord.aux2
      left_inv := by rintro (_ | _ | _ | _) <;> rfl
      right_inv := by rintro (⟨⟩ | xy | ⟨⟩ | ⟨⟩) <;> rfl }
  rw [Fintype.card_congr e]
  simp [sq]
  ring

/-- Index set of the `2d + 4` safe vectors in `U_safe` and `V_safe`. -/
inductive Thm1SafeIdx (F : Type*) where
  | np (sgn : Bool)
  | low (sgn : Bool)
  | ring (xy : F × F) (sgn : Bool)
  deriving DecidableEq

instance {F : Type*} [Fintype F] : Fintype (Thm1SafeIdx F) :=
  Fintype.ofEquiv (Bool ⊕ Bool ⊕ ((F × F) × Bool))
    { toFun := fun
        | Sum.inl s => Thm1SafeIdx.np s
        | Sum.inr (Sum.inl s) => Thm1SafeIdx.low s
        | Sum.inr (Sum.inr (xy, s)) => Thm1SafeIdx.ring xy s
      invFun := fun
        | Thm1SafeIdx.np s => Sum.inl s
        | Thm1SafeIdx.low s => Sum.inr (Sum.inl s)
        | Thm1SafeIdx.ring xy s => Sum.inr (Sum.inr (xy, s))
      left_inv := by rintro (s | s | ⟨xy, s⟩) <;> rfl
      right_inv := by rintro (s | s | ⟨xy, s⟩) <;> rfl }

theorem card_thm1SafeIdx (F : Type*) [Fintype F] :
    Fintype.card (Thm1SafeIdx F) = 2 * Fintype.card F ^ 2 + 4 := by
  let e : Thm1SafeIdx F ≃ Bool ⊕ Bool ⊕ ((F × F) × Bool) :=
    { toFun := fun
        | Thm1SafeIdx.np s => Sum.inl s
        | Thm1SafeIdx.low s => Sum.inr (Sum.inl s)
        | Thm1SafeIdx.ring xy s => Sum.inr (Sum.inr (xy, s))
      invFun := fun
        | Sum.inl s => Thm1SafeIdx.np s
        | Sum.inr (Sum.inl s) => Thm1SafeIdx.low s
        | Sum.inr (Sum.inr (xy, s)) => Thm1SafeIdx.ring xy s
      left_inv := by rintro (s | s | ⟨xy, s⟩) <;> rfl
      right_inv := by rintro (s | s | ⟨xy, s⟩) <;> rfl }
  rw [Fintype.card_congr e]
  simp [sq]
  ring

/-- Guilty vector index `(ab, copy)` (`2dM` vectors total). -/
abbrev Thm1GuiltyIdx (F : Type*) (M : ℕ) := (F × F) × Fin (2 * M)

/-- Full cloud index `U = U_safe ⊔ U_guilty` (cardinality `N = 2d + 4 + 2dM`). -/
abbrev Thm1CloudIdx (F : Type*) (M : ℕ) := Thm1SafeIdx F ⊕ Thm1GuiltyIdx F M

/-- Real sign `true ↦ +1`, `false ↦ -1`. -/
def bsign (s : Bool) : ℝ := if s then 1 else -1

@[simp] theorem bsign_sq (s : Bool) : bsign s ^ 2 = 1 := by cases s <;> norm_num [bsign]
@[simp] theorem abs_bsign (s : Bool) : |bsign s| = 1 := by cases s <;> norm_num [bsign]

/-- Euclidean dot product on `ι → ℝ`. -/
def dotR {ι : Type*} [Fintype ι] (u v : ι → ℝ) : ℝ := ∑ i : ι, u i * v i

theorem dotR_comm {ι : Type*} [Fintype ι] (u v : ι → ℝ) : dotR u v = dotR v u :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Existence of a bijection `ord : F × F ≃ Fin (|F|²)` mapping `(0, 0)` to `0`. -/
theorem exists_ord_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    ∃ ord : F × F ≃ Fin (Fintype.card F ^ 2), (ord (0, 0) : ℕ) = 0 := by
  have hcard : Fintype.card (F × F) = Fintype.card F ^ 2 := by
    rw [Fintype.card_prod, sq]
  let e0 : F × F ≃ Fin (Fintype.card F ^ 2) := (Fintype.equivFin (F × F)).trans (finCongr hcard)
  have hpos : 0 < Fintype.card F ^ 2 := by
    have := Fintype.card_pos (α := F)
    positivity
  let z0 : Fin (Fintype.card F ^ 2) := ⟨0, hpos⟩
  let ord : F × F ≃ Fin (Fintype.card F ^ 2) := e0.trans (Equiv.swap (e0 (0, 0)) z0)
  refine ⟨ord, ?_⟩
  simp [ord, z0]

/-- Exact Theorem 1 scalar parameters from `PROOF_DRAFT.md` (lines 100–101). -/
noncomputable def thm1_cg (q : ℕ) : ℝ := Real.sqrt ((4 / 5 : ℝ) / ((q : ℝ) + 4 / 5))
noncomputable def thm1_rg (q : ℕ) : ℝ := Real.sqrt ((q : ℝ) / ((q : ℝ) + 4 / 5))
noncomputable def thm1_clow (q : ℕ) : ℝ := thm1_cg q / 4
noncomputable def thm1_rlow (q : ℕ) : ℝ := Real.sqrt (1 - thm1_clow q ^ 2)
noncomputable def thm1_epsnp (q : ℕ) : ℝ := thm1_cg q / 8
noncomputable def thm1_cnp (q : ℕ) : ℝ := Real.sqrt (1 - thm1_epsnp q ^ 2)
noncomputable def thm1_csk (d : ℕ) (k : ℕ) : ℝ := (3 / 4 : ℝ) + (1 / 20 : ℝ) * (k : ℝ) / (d : ℝ)
noncomputable def thm1_rsk (d : ℕ) (k : ℕ) : ℝ := Real.sqrt (1 - thm1_csk d k ^ 2)

/-- Helper parameter bounds for Theorem 1 (`q ≥ 8`, `d = q² ≥ 64`). -/
theorem thm1_params_sq {q : ℕ} (hq : 8 ≤ q) :
    thm1_cg q ^ 2 = (4 / 5 : ℝ) / ((q : ℝ) + 4 / 5) ∧
    thm1_rg q ^ 2 = (q : ℝ) / ((q : ℝ) + 4 / 5) ∧
    thm1_cg q ^ 2 + thm1_rg q ^ 2 = 1 ∧
    0 < thm1_cg q ∧ thm1_cg q ^ 2 ≤ 1 / 11 ∧
    thm1_clow q ^ 2 + thm1_rlow q ^ 2 = 1 ∧
    thm1_epsnp q ^ 2 + thm1_cnp q ^ 2 = 1 := by
  have hqR : (8 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hden : (0 : ℝ) < (q : ℝ) + 4 / 5 := by linarith
  have hcg2 : thm1_cg q ^ 2 = (4 / 5 : ℝ) / ((q : ℝ) + 4 / 5) :=
    Real.sq_sqrt (by positivity)
  have hrg2 : thm1_rg q ^ 2 = (q : ℝ) / ((q : ℝ) + 4 / 5) :=
    Real.sq_sqrt (by positivity)
  have hsum : thm1_cg q ^ 2 + thm1_rg q ^ 2 = 1 := by
    rw [hcg2, hrg2]; field_simp [hden.ne']; ring
  have hcgpos : 0 < thm1_cg q := Real.sqrt_pos.2 (by positivity)
  have hcg_le : thm1_cg q ^ 2 ≤ 1 / 11 := by
    rw [hcg2, div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 11)]
    linarith
  have hclow_le : thm1_clow q ^ 2 ≤ 1 := by
    dsimp [thm1_clow]; nlinarith
  have heps_le : thm1_epsnp q ^ 2 ≤ 1 := by
    dsimp [thm1_epsnp]; nlinarith
  have hlow_sum : thm1_clow q ^ 2 + thm1_rlow q ^ 2 = 1 := by
    dsimp [thm1_rlow]; rw [Real.sq_sqrt (by linarith)]; ring
  have hnp_sum : thm1_epsnp q ^ 2 + thm1_cnp q ^ 2 = 1 := by
    dsimp [thm1_cnp]; rw [Real.sq_sqrt (by linarith)]; ring
  exact ⟨hcg2, hrg2, hsum, hcgpos, hcg_le, hlow_sum, hnp_sum⟩

theorem thm1_csk_bounds {d k : ℕ} (hd : 1 ≤ d) (hk : k < d) :
    (3 / 4 : ℝ) ≤ thm1_csk d k ∧ thm1_csk d k < 4 / 5 ∧
    (3 / 5 : ℝ) < thm1_rsk d k ∧ thm1_rsk d k ≤ Real.sqrt 7 / 4 ∧
    thm1_csk d k ^ 2 + thm1_rsk d k ^ 2 = 1 := by
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hkR : (k : ℝ) < (d : ℝ) := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hlo : (3 / 4 : ℝ) ≤ thm1_csk d k := by
    dsimp [thm1_csk]
    have : 0 ≤ (1 / 20 : ℝ) * (k : ℝ) / (d : ℝ) := by positivity
    linarith
  have hhi : thm1_csk d k < 4 / 5 := by
    dsimp [thm1_csk]
    have hdiv : (k : ℝ) / (d : ℝ) < 1 := (div_lt_one (by linarith)).2 hkR
    have hmul : (1 / 20 : ℝ) * (k : ℝ) / (d : ℝ) = (1 / 20 : ℝ) * ((k : ℝ) / (d : ℝ)) := by ring
    linarith
  have hr2_lo : (9 / 25 : ℝ) < 1 - thm1_csk d k ^ 2 := by nlinarith
  have hr2_hi : 1 - thm1_csk d k ^ 2 ≤ 7 / 16 := by nlinarith
  have hr_lo : (3 / 5 : ℝ) < thm1_rsk d k := by
    dsimp [thm1_rsk]
    have h1 : Real.sqrt (9 / 25) < Real.sqrt (1 - thm1_csk d k ^ 2) :=
      Real.sqrt_lt_sqrt (by norm_num) hr2_lo
    have h2 : Real.sqrt (9 / 25) = 3 / 5 := by
      rw [show (9 / 25 : ℝ) = (3 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hr_hi : thm1_rsk d k ≤ Real.sqrt 7 / 4 := by
    dsimp [thm1_rsk]
    calc
      Real.sqrt (1 - thm1_csk d k ^ 2) ≤ Real.sqrt (7 / 16) := Real.sqrt_le_sqrt hr2_hi
      _ = Real.sqrt 7 / 4 := by
        rw [Real.sqrt_div (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsum : thm1_csk d k ^ 2 + thm1_rsk d k ^ 2 = 1 := by
    dsimp [thm1_rsk]; rw [Real.sq_sqrt (by linarith)]; ring
  exact ⟨hlo, hhi, hr_lo, hr_hi, hsum⟩

/-- Theorem 1 safe vector for `U` (when `isU = true`) or `V` (when `isU = false`, swapping
`aux1 ↔ aux2`). -/
noncomputable def thm1SafeVec {F : Type*} [Fintype F] [DecidableEq F]
    (ord : F × F ≃ Fin (Fintype.card F ^ 2)) (isU : Bool) (idx : Thm1SafeIdx F) :
    Thm1Coord F → ℝ :=
  let q := Fintype.card F
  let d := q ^ 2
  let lowAxis := if isU then Thm1Coord.aux1 else Thm1Coord.aux2
  let npAxis  := if isU then Thm1Coord.aux2 else Thm1Coord.aux1
  match idx with
  | Thm1SafeIdx.np s => fun c =>
      if c = Thm1Coord.vert then thm1_cnp q
      else if c = npAxis then bsign s * thm1_epsnp q
      else 0
  | Thm1SafeIdx.low s => fun c =>
      if c = Thm1Coord.vert then thm1_clow q
      else if c = lowAxis then bsign s * thm1_rlow q
      else 0
  | Thm1SafeIdx.ring xy s => fun c =>
      if c = Thm1Coord.vert then thm1_csk d (ord xy : ℕ)
      else if c = Thm1Coord.mub xy then bsign s * thm1_rsk d (ord xy : ℕ)
      else 0

/-- Theorem 1 guilty vector in `U` (from column `ab` of `centeredMubA`) or `V` (from `centeredMubB`). -/
noncomputable def thm1GuiltyVec {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (mat : Matrix (F × F) (F × F) ℝ) (ab : F × F) : Thm1Coord F → ℝ :=
  let q := Fintype.card F
  fun c =>
    match c with
    | Thm1Coord.vert => thm1_cg q
    | Thm1Coord.mub xy => thm1_rg q * mat xy ab
    | Thm1Coord.aux1 => 0
    | Thm1Coord.aux2 => 0

/-- Full Theorem 1 cloud `U` (`2d + 4 + 2dM` vectors in `ℝ^{d+3}`). -/
noncomputable def thm1U {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (ℓ : F →+ ZMod 2) (α : F) (ord : F × F ≃ Fin (Fintype.card F ^ 2)) (M : ℕ) :
    Thm1CloudIdx F M → (Thm1Coord F → ℝ)
  | Sum.inl s => thm1SafeVec ord true s
  | Sum.inr ⟨ab, _⟩ => thm1GuiltyVec (centeredMubA ℓ α) ab

/-- Full Theorem 1 cloud `V` (`2d + 4 + 2dM` vectors in `ℝ^{d+3}`). -/
noncomputable def thm1V {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (ℓ : F →+ ZMod 2) (β : F) (ord : F × F ≃ Fin (Fintype.card F ^ 2)) (M : ℕ) :
    Thm1CloudIdx F M → (Thm1Coord F → ℝ)
  | Sum.inl s => thm1SafeVec ord false s
  | Sum.inr ⟨ab, _⟩ => thm1GuiltyVec (centeredMubB ℓ β) ab

/-- Splitting a sum over `Thm1Coord F` into `vert`, `aux1`, `aux2`, and `mub xy`. -/
theorem sum_thm1Coord {F : Type*} [Fintype F] [DecidableEq F] (f : Thm1Coord F → ℝ) :
    ∑ c : Thm1Coord F, f c =
      f Thm1Coord.vert + f Thm1Coord.aux1 + f Thm1Coord.aux2 +
        ∑ xy : F × F, f (Thm1Coord.mub xy) := by
  let e : Unit ⊕ (F × F) ⊕ Bool ≃ Thm1Coord F :=
    { toFun := fun
        | Sum.inl () => Thm1Coord.vert
        | Sum.inr (Sum.inl xy) => Thm1Coord.mub xy
        | Sum.inr (Sum.inr false) => Thm1Coord.aux1
        | Sum.inr (Sum.inr true) => Thm1Coord.aux2
      invFun := fun
        | Thm1Coord.vert => Sum.inl ()
        | Thm1Coord.mub xy => Sum.inr (Sum.inl xy)
        | Thm1Coord.aux1 => Sum.inr (Sum.inr false)
        | Thm1Coord.aux2 => Sum.inr (Sum.inr true)
      left_inv := by rintro (⟨⟩ | xy | ⟨⟩ | ⟨⟩) <;> rfl
      right_inv := by rintro (_ | _ | _ | _) <;> rfl }
  rw [← Fintype.sum_equiv e (fun x => f (e x)) f (fun _ => rfl)]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_bool, e, Equiv.coe_fn_mk]
  ring

/-- **Theorem 1(0) [WALL 1]:** Every vector in `U` and `V` lies on the unit sphere `S^{R-1}`. -/
theorem thm1_unit_norm_U {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : 8 ≤ Fintype.card F) (ℓ : F →+ ZMod 2) (α : F)
    (ord : F × F ≃ Fin (Fintype.card F ^ 2)) (M : ℕ) (i : Thm1CloudIdx F M) :
    dotR (thm1U ℓ α ord M i) (thm1U ℓ α ord M i) = 1 := by
  have hp := thm1_params_sq hq
  have hq2 : 2 ≤ Fintype.card F := by omega
  have hd1 : 1 ≤ Fintype.card F ^ 2 := by nlinarith
  cases i with
  | inl s =>
    cases s with
    | np b =>
      simp only [dotR, sum_thm1Coord, thm1U, thm1SafeVec, ite_true]
      simp only [reduceCtorEq, ite_false, mul_zero, add_zero, Finset.sum_const_zero]
      have hsq : (bsign b * thm1_epsnp (Fintype.card F)) * (bsign b * thm1_epsnp (Fintype.card F)) =
          thm1_epsnp (Fintype.card F) ^ 2 := by
        calc _ = bsign b ^ 2 * thm1_epsnp (Fintype.card F) ^ 2 := by ring
          _ = _ := by rw [bsign_sq, one_mul]
      rw [hsq]
      linarith [hp.2.2.2.2.2.2]
    | low b =>
      simp only [dotR, sum_thm1Coord, thm1U, thm1SafeVec, ite_true]
      simp only [reduceCtorEq, ite_false, mul_zero, add_zero, Finset.sum_const_zero]
      have hsq : (bsign b * thm1_rlow (Fintype.card F)) * (bsign b * thm1_rlow (Fintype.card F)) =
          thm1_rlow (Fintype.card F) ^ 2 := by
        calc _ = bsign b ^ 2 * thm1_rlow (Fintype.card F) ^ 2 := by ring
          _ = _ := by rw [bsign_sq, one_mul]
      rw [hsq]
      linarith [hp.2.2.2.2.2.1]
    | ring xy b =>
      simp only [dotR, sum_thm1Coord, thm1U, thm1SafeVec, ite_true]
      simp only [reduceCtorEq, ite_false, mul_zero, add_zero]
      have hsum : (∑ xy' : F × F,
          (if Thm1Coord.mub xy' = Thm1Coord.mub xy then
            bsign b * thm1_rsk (Fintype.card F ^ 2) (ord xy : ℕ) else 0) *
          (if Thm1Coord.mub xy' = Thm1Coord.mub xy then
            bsign b * thm1_rsk (Fintype.card F ^ 2) (ord xy : ℕ) else 0)) =
          thm1_rsk (Fintype.card F ^ 2) (ord xy : ℕ) ^ 2 := by
        have hrew : ∀ xy' : F × F,
            (if Thm1Coord.mub xy' = Thm1Coord.mub xy then
              bsign b * thm1_rsk (Fintype.card F ^ 2) (ord xy : ℕ) else 0) *
            (if Thm1Coord.mub xy' = Thm1Coord.mub xy then
              bsign b * thm1_rsk (Fintype.card F ^ 2) (ord xy : ℕ) else 0) =
            if xy' = xy then thm1_rsk (Fintype.card F ^ 2) (ord xy : ℕ) ^ 2 else 0 := by
          intro xy'
          by_cases h : xy' = xy
          · subst h; simp only [ite_true]
            calc _ = bsign b ^ 2 * thm1_rsk (Fintype.card F ^ 2) (ord xy' : ℕ) ^ 2 := by ring
              _ = _ := by rw [bsign_sq, one_mul]
          · have hne : Thm1Coord.mub xy' ≠ Thm1Coord.mub xy := fun he => h (Thm1Coord.mub.inj he)
            simp [h, hne]
        simp_rw [hrew, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hsum]
      have hsk := thm1_csk_bounds hd1 (ord xy).isLt
      linarith [hsk.2.2.2.2]
  | inr g =>
    simp only [dotR, sum_thm1Coord, thm1U, thm1GuiltyVec, mul_zero, add_zero]
    have hsum : (∑ xy : F × F,
        (thm1_rg (Fintype.card F) * centeredMubA ℓ α xy g.1) *
        (thm1_rg (Fintype.card F) * centeredMubA ℓ α xy g.1)) =
        thm1_rg (Fintype.card F) ^ 2 := by
      have hrew : ∀ xy : F × F,
          (thm1_rg (Fintype.card F) * centeredMubA ℓ α xy g.1) *
          (thm1_rg (Fintype.card F) * centeredMubA ℓ α xy g.1) =
          thm1_rg (Fintype.card F) ^ 2 * (centeredMubA ℓ α xy g.1) ^ 2 := fun _ => by ring
      simp_rw [hrew, ← Finset.mul_sum, lemma1B_col_unit_norm_A hq2 ℓ α g.1, mul_one]
    rw [hsum]
    linarith [hp.2.2.1]

theorem thm1_unit_norm_V {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : 8 ≤ Fintype.card F) (ℓ : F →+ ZMod 2) (β : F)
    (ord : F × F ≃ Fin (Fintype.card F ^ 2)) (M : ℕ) (i : Thm1CloudIdx F M) :
    dotR (thm1V ℓ β ord M i) (thm1V ℓ β ord M i) = 1 := by
  have hp := thm1_params_sq hq
  have hq2 : 2 ≤ Fintype.card F := by omega
  have hd1 : 1 ≤ Fintype.card F ^ 2 := by nlinarith
  cases i with
  | inl s =>
    cases s with
    | np b =>
      simp only [dotR, sum_thm1Coord, thm1V, thm1SafeVec, ite_true]
      simp only [reduceCtorEq, ite_false, ite_true, mul_zero, add_zero, Finset.sum_const_zero]
      have hsq : (bsign b * thm1_epsnp (Fintype.card F)) * (bsign b * thm1_epsnp (Fintype.card F)) =
          thm1_epsnp (Fintype.card F) ^ 2 := by
        calc _ = bsign b ^ 2 * thm1_epsnp (Fintype.card F) ^ 2 := by ring
          _ = _ := by rw [bsign_sq, one_mul]
      rw [hsq]
      linarith [hp.2.2.2.2.2.2]
    | low b =>
      simp only [dotR, sum_thm1Coord, thm1V, thm1SafeVec, ite_true]
      simp only [reduceCtorEq, ite_false, ite_true, mul_zero, add_zero, Finset.sum_const_zero]
      have hsq : (bsign b * thm1_rlow (Fintype.card F)) * (bsign b * thm1_rlow (Fintype.card F)) =
          thm1_rlow (Fintype.card F) ^ 2 := by
        calc _ = bsign b ^ 2 * thm1_rlow (Fintype.card F) ^ 2 := by ring
          _ = _ := by rw [bsign_sq, one_mul]
      rw [hsq]
      linarith [hp.2.2.2.2.2.1]
    | ring xy b =>
      simp only [dotR, sum_thm1Coord, thm1V, thm1SafeVec, ite_true]
      simp only [reduceCtorEq, ite_false, mul_zero, add_zero]
      have hsum : (∑ xy' : F × F,
          (if Thm1Coord.mub xy' = Thm1Coord.mub xy then
            bsign b * thm1_rsk (Fintype.card F ^ 2) (ord xy : ℕ) else 0) *
          (if Thm1Coord.mub xy' = Thm1Coord.mub xy then
            bsign b * thm1_rsk (Fintype.card F ^ 2) (ord xy : ℕ) else 0)) =
          thm1_rsk (Fintype.card F ^ 2) (ord xy : ℕ) ^ 2 := by
        have hrew : ∀ xy' : F × F,
            (if Thm1Coord.mub xy' = Thm1Coord.mub xy then
              bsign b * thm1_rsk (Fintype.card F ^ 2) (ord xy : ℕ) else 0) *
            (if Thm1Coord.mub xy' = Thm1Coord.mub xy then
              bsign b * thm1_rsk (Fintype.card F ^ 2) (ord xy : ℕ) else 0) =
            if xy' = xy then thm1_rsk (Fintype.card F ^ 2) (ord xy : ℕ) ^ 2 else 0 := by
          intro xy'
          by_cases h : xy' = xy
          · subst h; simp only [ite_true]
            calc _ = bsign b ^ 2 * thm1_rsk (Fintype.card F ^ 2) (ord xy' : ℕ) ^ 2 := by ring
              _ = _ := by rw [bsign_sq, one_mul]
          · have hne : Thm1Coord.mub xy' ≠ Thm1Coord.mub xy := fun he => h (Thm1Coord.mub.inj he)
            simp [h, hne]
        simp_rw [hrew, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hsum]
      have hsk := thm1_csk_bounds hd1 (ord xy).isLt
      linarith [hsk.2.2.2.2]
  | inr g =>
    simp only [dotR, sum_thm1Coord, thm1V, thm1GuiltyVec, mul_zero, add_zero]
    have hsum : (∑ xy : F × F,
        (thm1_rg (Fintype.card F) * centeredMubB ℓ β xy g.1) *
        (thm1_rg (Fintype.card F) * centeredMubB ℓ β xy g.1)) =
        thm1_rg (Fintype.card F) ^ 2 := by
      have hrew : ∀ xy : F × F,
          (thm1_rg (Fintype.card F) * centeredMubB ℓ β xy g.1) *
          (thm1_rg (Fintype.card F) * centeredMubB ℓ β xy g.1) =
          thm1_rg (Fintype.card F) ^ 2 * (centeredMubB ℓ β xy g.1) ^ 2 := fun _ => by ring
      simp_rw [hrew, ← Finset.mul_sum, lemma1B_col_unit_norm_B hq2 ℓ β g.1, mul_one]
    rw [hsum]
    linarith [hp.2.2.1]

/-- Key arithmetic inequality for safe-ring vs. guilty inner products (`q ≥ 8`):
`(3/4) c_g > (√7 / 4) r_g / √(q² - 1)`. -/
private theorem thm1_ring_guilty_margin {q : ℕ} (hq : 8 ≤ q) :
    (Real.sqrt 7 / 4) * (thm1_rg q / Real.sqrt ((q : ℝ) ^ 2 - 1)) < (3 / 4 : ℝ) * thm1_cg q := by
  have hp := thm1_params_sq hq
  have hqR : (8 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hd1 : (0 : ℝ) < (q : ℝ) ^ 2 - 1 := by nlinarith
  have hden : (0 : ℝ) < (q : ℝ) + 4 / 5 := by linarith
  have hrg_nn : 0 ≤ thm1_rg q := Real.sqrt_nonneg _
  have hlhs_nn : 0 ≤ (Real.sqrt 7 / 4) * (thm1_rg q / Real.sqrt ((q : ℝ) ^ 2 - 1)) := by
    positivity
  have hrhs_pos : 0 < (3 / 4 : ℝ) * thm1_cg q := by linarith [hp.2.2.2.1]
  rw [← sq_lt_sq₀ hlhs_nn hrhs_pos.le]
  rw [mul_pow, div_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hd1.le,
    mul_pow, hp.1, hp.2.1]
  have hineq : (7 / 16 : ℝ) * ((q : ℝ) / ((q : ℝ) + 4 / 5) / ((q : ℝ) ^ 2 - 1)) <
      (9 / 16 : ℝ) * ((4 / 5 : ℝ) / ((q : ℝ) + 4 / 5)) := by
    have hmul : (7 : ℝ) * (q : ℝ) < (36 / 5 : ℝ) * ((q : ℝ) ^ 2 - 1) := by nlinarith
    have h1 : (7 : ℝ) * (q : ℝ) / (16 * ((q : ℝ) + 4 / 5) * ((q : ℝ) ^ 2 - 1)) <
        ((36 / 5 : ℝ) * ((q : ℝ) ^ 2 - 1)) / (16 * ((q : ℝ) + 4 / 5) * ((q : ℝ) ^ 2 - 1)) :=
      div_lt_div_of_pos_right hmul (by positivity)
    have hL : (7 / 16 : ℝ) * ((q : ℝ) / ((q : ℝ) + 4 / 5) / ((q : ℝ) ^ 2 - 1)) =
        (7 : ℝ) * (q : ℝ) / (16 * ((q : ℝ) + 4 / 5) * ((q : ℝ) ^ 2 - 1)) := by
      field_simp [hden.ne', hd1.ne']
    have hR : (9 / 16 : ℝ) * ((4 / 5 : ℝ) / ((q : ℝ) + 4 / 5)) =
        ((36 / 5 : ℝ) * ((q : ℝ) ^ 2 - 1)) / (16 * ((q : ℝ) + 4 / 5) * ((q : ℝ) ^ 2 - 1)) := by
      field_simp [hden.ne', hd1.ne']; ring
    linarith
  linarith

/-- Key inequality for `u_np^±` vs. `v_low^±`: `c_np c_low > eps_np r_low`. -/
private theorem thm1_np_low_margin {q : ℕ} (hq : 8 ≤ q) :
    thm1_epsnp q * thm1_rlow q < thm1_cnp q * thm1_clow q := by
  have hp := thm1_params_sq hq
  have hcgpos : 0 < thm1_cg q := hp.2.2.2.1
  have hcg2 : thm1_cg q ^ 2 ≤ 1 / 11 := hp.2.2.2.2.1
  have hcnp_gt : (9 / 10 : ℝ) < thm1_cnp q := by
    dsimp [thm1_cnp, thm1_epsnp]
    have h1 : (81 / 100 : ℝ) < 1 - (thm1_cg q / 8) ^ 2 := by nlinarith
    calc (9 / 10 : ℝ) = Real.sqrt (81 / 100) := by
          rw [show (81 / 100 : ℝ) = (9 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ < Real.sqrt (1 - (thm1_cg q / 8) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) h1
  have hrlow_le : thm1_rlow q ≤ 1 := by
    dsimp [thm1_rlow]
    calc Real.sqrt (1 - thm1_clow q ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith)
      _ = 1 := Real.sqrt_one
  dsimp [thm1_epsnp, thm1_clow]
  nlinarith

/-- **Theorem 1(1) [WALL 1]:** Strict safety: `⟪u, v⟫ > 0` whenever `u ∈ U_safe` or `v ∈ V_safe`. -/
theorem thm1_strict_safety_U {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : 8 ≤ Fintype.card F) (ℓ : F →+ ZMod 2) (α β : F)
    (ord : F × F ≃ Fin (Fintype.card F ^ 2)) (M : ℕ)
    (s : Thm1SafeIdx F) (v : Thm1CloudIdx F M) :
    0 < dotR (thm1U ℓ α ord M (Sum.inl s)) (thm1V ℓ β ord M v) := by
  have hp := thm1_params_sq hq
  have hq2 : 2 ≤ Fintype.card F := by omega
  have hd1 : 1 ≤ Fintype.card F ^ 2 := by nlinarith
  have hcgpos : 0 < thm1_cg (Fintype.card F) := hp.2.2.2.1
  have hclowpos : 0 < thm1_clow (Fintype.card F) := by dsimp [thm1_clow]; linarith
  have hnn_np_low : 0 ≤ thm1_epsnp (Fintype.card F) * thm1_rlow (Fintype.card F) := by
    dsimp [thm1_epsnp, thm1_rlow]; positivity
  have hcnppos : 0 < thm1_cnp (Fintype.card F) := by
    have h1 := thm1_np_low_margin hq
    nlinarith only [h1, hnn_np_low, hclowpos]
  have hnplow := thm1_np_low_margin hq
  have hrgmargin := thm1_ring_guilty_margin hq
  cases s with
  | np b1 =>
    cases v with
    | inl sv =>
      cases sv with
      | np b2 =>
        simp only [dotR, sum_thm1Coord, thm1U, thm1V, thm1SafeVec, ite_true, reduceCtorEq,
          ite_false, mul_zero, add_zero, Finset.sum_const_zero]
        nlinarith
      | low b2 =>
        simp only [dotR, sum_thm1Coord, thm1U, thm1V, thm1SafeVec, ite_true, reduceCtorEq,
          ite_false, mul_zero, add_zero, Finset.sum_const_zero]
        cases b1 <;> cases b2 <;> simp [bsign] <;> nlinarith only [hnplow, hnn_np_low]
      | ring xy b2 =>
        simp only [dotR, sum_thm1Coord, thm1U, thm1V, thm1SafeVec, ite_true, reduceCtorEq,
          ite_false, mul_zero, zero_mul, add_zero, Finset.sum_const_zero]
        have hsk := (thm1_csk_bounds hd1 (ord xy).isLt).1
        nlinarith
    | inr gv =>
      simp only [dotR, sum_thm1Coord, thm1U, thm1V, thm1SafeVec, thm1GuiltyVec, ite_true,
        reduceCtorEq, ite_false, mul_zero, zero_mul, add_zero, Finset.sum_const_zero]
      nlinarith
  | low b1 =>
    cases v with
    | inl sv =>
      cases sv with
      | np b2 =>
        simp only [dotR, sum_thm1Coord, thm1U, thm1V, thm1SafeVec, ite_true, reduceCtorEq,
          ite_false, mul_zero, add_zero, Finset.sum_const_zero]
        cases b1 <;> cases b2 <;> simp [bsign] <;> nlinarith only [hnplow, hnn_np_low]
      | low b2 =>
        simp only [dotR, sum_thm1Coord, thm1U, thm1V, thm1SafeVec, ite_true, reduceCtorEq,
          ite_false, mul_zero, zero_mul, add_zero, Finset.sum_const_zero]
        nlinarith
      | ring xy b2 =>
        simp only [dotR, sum_thm1Coord, thm1U, thm1V, thm1SafeVec, ite_true, reduceCtorEq,
          ite_false, mul_zero, zero_mul, add_zero, Finset.sum_const_zero]
        have hsk := (thm1_csk_bounds hd1 (ord xy).isLt).1
        nlinarith
    | inr gv =>
      simp only [dotR, sum_thm1Coord, thm1U, thm1V, thm1SafeVec, thm1GuiltyVec, ite_true,
        reduceCtorEq, ite_false, mul_zero, zero_mul, add_zero, Finset.sum_const_zero]
      nlinarith
  | ring xy b1 =>
    have hsk1 := thm1_csk_bounds hd1 (ord xy).isLt
    cases v with
    | inl sv =>
      cases sv with
      | np b2 =>
        simp only [dotR, sum_thm1Coord, thm1U, thm1V, thm1SafeVec, ite_true, reduceCtorEq,
          ite_false, mul_zero, zero_mul, add_zero, Finset.sum_const_zero]
        nlinarith
      | low b2 =>
        simp only [dotR, sum_thm1Coord, thm1U, thm1V, thm1SafeVec, ite_true, reduceCtorEq,
          ite_false, mul_zero, zero_mul, add_zero, Finset.sum_const_zero]
        nlinarith
      | ring xy2 b2 =>
        have hsk2 := thm1_csk_bounds hd1 (ord xy2).isLt
        simp only [dotR, sum_thm1Coord, thm1U, thm1V, thm1SafeVec, ite_true, reduceCtorEq,
          ite_false, mul_zero, add_zero]
        by_cases heq : xy = xy2
        · subst heq
          have hsum : (∑ xy' : F × F,
              (if Thm1Coord.mub xy' = Thm1Coord.mub xy then
                bsign b1 * thm1_rsk (Fintype.card F ^ 2) (ord xy : ℕ) else 0) *
              (if Thm1Coord.mub xy' = Thm1Coord.mub xy then
                bsign b2 * thm1_rsk (Fintype.card F ^ 2) (ord xy : ℕ) else 0)) =
              bsign b1 * bsign b2 * thm1_rsk (Fintype.card F ^ 2) (ord xy : ℕ) ^ 2 := by
            have hrew : ∀ xy' : F × F,
                (if Thm1Coord.mub xy' = Thm1Coord.mub xy then
                  bsign b1 * thm1_rsk (Fintype.card F ^ 2) (ord xy : ℕ) else 0) *
                (if Thm1Coord.mub xy' = Thm1Coord.mub xy then
                  bsign b2 * thm1_rsk (Fintype.card F ^ 2) (ord xy : ℕ) else 0) =
                if xy' = xy then bsign b1 * bsign b2 * thm1_rsk (Fintype.card F ^ 2) (ord xy : ℕ) ^ 2
                else 0 := by
              intro xy'
              by_cases h : xy' = xy
              · subst h; simp only [ite_true]; ring
              · have hne : Thm1Coord.mub xy' ≠ Thm1Coord.mub xy := fun he => h (Thm1Coord.mub.inj he)
                simp [h, hne]
            simp_rw [hrew, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          rw [hsum]
          cases b1 <;> cases b2 <;> simp [bsign] <;> nlinarith only [hsk1.1, hsk1.2.2.2.2]
        · have hsum : (∑ xy' : F × F,
              (if Thm1Coord.mub xy' = Thm1Coord.mub xy then
                bsign b1 * thm1_rsk (Fintype.card F ^ 2) (ord xy : ℕ) else 0) *
              (if Thm1Coord.mub xy' = Thm1Coord.mub xy2 then
                bsign b2 * thm1_rsk (Fintype.card F ^ 2) (ord xy2 : ℕ) else 0)) = 0 := by
            refine Finset.sum_eq_zero fun xy' _ => ?_
            by_cases h1 : xy' = xy
            · subst h1
              have hne : Thm1Coord.mub xy' ≠ Thm1Coord.mub xy2 :=
                fun he => heq (Thm1Coord.mub.inj he)
              simp [hne]
            · have hne : Thm1Coord.mub xy' ≠ Thm1Coord.mub xy :=
                fun he => h1 (Thm1Coord.mub.inj he)
              simp [hne]
          rw [hsum, add_zero]
          nlinarith [hsk1.1, hsk2.1]
    | inr gv =>
      simp only [dotR, sum_thm1Coord, thm1U, thm1V, thm1SafeVec, thm1GuiltyVec, ite_true,
        reduceCtorEq, ite_false, mul_zero, add_zero]
      have hsum : (∑ xy' : F × F,
          (if Thm1Coord.mub xy' = Thm1Coord.mub xy then
            bsign b1 * thm1_rsk (Fintype.card F ^ 2) (ord xy : ℕ) else 0) *
          (thm1_rg (Fintype.card F) * centeredMubB ℓ β xy' gv.1)) =
          bsign b1 * thm1_rsk (Fintype.card F ^ 2) (ord xy : ℕ) *
            (thm1_rg (Fintype.card F) * centeredMubB ℓ β xy gv.1) := by
        have hrew : ∀ xy' : F × F,
            (if Thm1Coord.mub xy' = Thm1Coord.mub xy then
              bsign b1 * thm1_rsk (Fintype.card F ^ 2) (ord xy : ℕ) else 0) *
            (thm1_rg (Fintype.card F) * centeredMubB ℓ β xy' gv.1) =
            if xy' = xy then bsign b1 * thm1_rsk (Fintype.card F ^ 2) (ord xy : ℕ) *
              (thm1_rg (Fintype.card F) * centeredMubB ℓ β xy gv.1) else 0 := by
          intro xy'
          by_cases h : xy' = xy
          · subst h; simp only [ite_true]
          · have hne : Thm1Coord.mub xy' ≠ Thm1Coord.mub xy := fun he => h (Thm1Coord.mub.inj he)
            simp [h, hne]
        simp_rw [hrew, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hsum]
      by_cases hxy0 : xy = (0, 0)
      · subst hxy0
        rw [lemma1B_row_zero_B, mul_zero, mul_zero, add_zero]
        nlinarith [hsk1.1, hcgpos]
      · have habsB := lemma1B_entry_abs_B hq2 ℓ β hxy0 gv.1
        have hrg_nn : 0 ≤ thm1_rg (Fintype.card F) := Real.sqrt_nonneg _
        have hrsk_nn : 0 ≤ thm1_rsk (Fintype.card F ^ 2) (ord xy : ℕ) := Real.sqrt_nonneg _
        have hbound : |bsign b1 * thm1_rsk (Fintype.card F ^ 2) (ord xy : ℕ) *
            (thm1_rg (Fintype.card F) * centeredMubB ℓ β xy gv.1)| ≤
            (Real.sqrt 7 / 4) * (thm1_rg (Fintype.card F) / Real.sqrt ((Fintype.card F : ℝ) ^ 2 - 1)) := by
          rw [abs_mul, abs_mul, abs_mul, abs_bsign, one_mul, abs_of_nonneg hrsk_nn,
            abs_of_nonneg hrg_nn, habsB]
          have : thm1_rg (Fintype.card F) * (1 / Real.sqrt ((Fintype.card F : ℝ) ^ 2 - 1)) =
              thm1_rg (Fintype.card F) / Real.sqrt ((Fintype.card F : ℝ) ^ 2 - 1) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right hsk1.2.2.2.1 (by positivity)
        have hge := neg_abs_le (bsign b1 * thm1_rsk (Fintype.card F ^ 2) (ord xy : ℕ) *
            (thm1_rg (Fintype.card F) * centeredMubB ℓ β xy gv.1))
        nlinarith only [hsk1.1, hcgpos, hrgmargin, hbound, hge]

theorem thm1_strict_safety_V {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : 8 ≤ Fintype.card F) (ℓ : F →+ ZMod 2) (α β : F)
    (ord : F × F ≃ Fin (Fintype.card F ^ 2)) (M : ℕ)
    (u : Thm1CloudIdx F M) (s : Thm1SafeIdx F) :
    0 < dotR (thm1U ℓ α ord M u) (thm1V ℓ β ord M (Sum.inl s)) := by
  cases u with
  | inl su => exact thm1_strict_safety_U hq ℓ α β ord M su (Sum.inl s)
  | inr gu =>
    have hp := thm1_params_sq hq
    have hq2 : 2 ≤ Fintype.card F := by omega
    have hd1 : 1 ≤ Fintype.card F ^ 2 := by nlinarith
    have hcgpos : 0 < thm1_cg (Fintype.card F) := hp.2.2.2.1
    have hclowpos : 0 < thm1_clow (Fintype.card F) := by dsimp [thm1_clow]; linarith
    have hcnppos : 0 < thm1_cnp (Fintype.card F) := by
      have h1 := thm1_np_low_margin hq
      have hnn : 0 ≤ thm1_epsnp (Fintype.card F) * thm1_rlow (Fintype.card F) := by
        dsimp [thm1_epsnp, thm1_rlow]; positivity
      nlinarith
    have hrgmargin := thm1_ring_guilty_margin hq
    cases s with
    | np b =>
      simp only [dotR, sum_thm1Coord, thm1U, thm1V, thm1SafeVec, thm1GuiltyVec, ite_true,
        reduceCtorEq, ite_false, mul_zero, zero_mul, add_zero, Finset.sum_const_zero]
      nlinarith
    | low b =>
      simp only [dotR, sum_thm1Coord, thm1U, thm1V, thm1SafeVec, thm1GuiltyVec, ite_true,
        reduceCtorEq, ite_false, mul_zero, zero_mul, add_zero, Finset.sum_const_zero]
      nlinarith
    | ring xy b =>
      have hsk := thm1_csk_bounds hd1 (ord xy).isLt
      simp only [dotR, sum_thm1Coord, thm1U, thm1V, thm1SafeVec, thm1GuiltyVec, ite_true,
        reduceCtorEq, ite_false, mul_zero, add_zero]
      have hsum : (∑ xy' : F × F,
          (thm1_rg (Fintype.card F) * centeredMubA ℓ α xy' gu.1) *
          (if Thm1Coord.mub xy' = Thm1Coord.mub xy then
            bsign b * thm1_rsk (Fintype.card F ^ 2) (ord xy : ℕ) else 0)) =
          (thm1_rg (Fintype.card F) * centeredMubA ℓ α xy gu.1) *
            (bsign b * thm1_rsk (Fintype.card F ^ 2) (ord xy : ℕ)) := by
        have hrew : ∀ xy' : F × F,
            (thm1_rg (Fintype.card F) * centeredMubA ℓ α xy' gu.1) *
            (if Thm1Coord.mub xy' = Thm1Coord.mub xy then
              bsign b * thm1_rsk (Fintype.card F ^ 2) (ord xy : ℕ) else 0) =
            if xy' = xy then (thm1_rg (Fintype.card F) * centeredMubA ℓ α xy gu.1) *
              (bsign b * thm1_rsk (Fintype.card F ^ 2) (ord xy : ℕ)) else 0 := by
          intro xy'
          by_cases h : xy' = xy
          · subst h; simp only [ite_true]
          · have hne : Thm1Coord.mub xy' ≠ Thm1Coord.mub xy := fun he => h (Thm1Coord.mub.inj he)
            simp [h, hne]
        simp_rw [hrew, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hsum]
      by_cases hxy0 : xy = (0, 0)
      · subst hxy0
        rw [lemma1B_row_zero_A, mul_zero, zero_mul, add_zero]
        nlinarith [hsk.1, hcgpos]
      · have habsA := lemma1B_entry_abs_A hq2 ℓ α hxy0 gu.1
        have hrg_nn : 0 ≤ thm1_rg (Fintype.card F) := Real.sqrt_nonneg _
        have hrsk_nn : 0 ≤ thm1_rsk (Fintype.card F ^ 2) (ord xy : ℕ) := Real.sqrt_nonneg _
        have hbound : |(thm1_rg (Fintype.card F) * centeredMubA ℓ α xy gu.1) *
            (bsign b * thm1_rsk (Fintype.card F ^ 2) (ord xy : ℕ))| ≤
            (Real.sqrt 7 / 4) * (thm1_rg (Fintype.card F) / Real.sqrt ((Fintype.card F : ℝ) ^ 2 - 1)) := by
          rw [abs_mul, abs_mul, abs_mul, abs_bsign, one_mul, abs_of_nonneg hrsk_nn,
            abs_of_nonneg hrg_nn, habsA]
          have : (thm1_rg (Fintype.card F) * (1 / Real.sqrt ((Fintype.card F : ℝ) ^ 2 - 1))) *
              thm1_rsk (Fintype.card F ^ 2) (ord xy : ℕ) =
              thm1_rsk (Fintype.card F ^ 2) (ord xy : ℕ) *
              (thm1_rg (Fintype.card F) / Real.sqrt ((Fintype.card F : ℝ) ^ 2 - 1)) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right hsk.2.2.2.1 (by positivity)
        have hge := neg_abs_le ((thm1_rg (Fintype.card F) * centeredMubA ℓ α xy gu.1) *
            (bsign b * thm1_rsk (Fintype.card F ^ 2) (ord xy : ℕ)))
        nlinarith [hsk.1, hcgpos]

/-- Exact guilty–guilty inner product identity in Theorem 1. -/
theorem thm1_guilty_dot {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : 8 ≤ Fintype.card F) (ℓ : F →+ ZMod 2) (α β : F)
    (ord : F × F ≃ Fin (Fintype.card F ^ 2)) (M : ℕ)
    (gu gv : Thm1GuiltyIdx F M) :
    dotR (thm1U ℓ α ord M (Sum.inr gu)) (thm1V ℓ β ord M (Sum.inr gv)) =
      thm1_cg (Fintype.card F) ^ 2 +
        thm1_rg (Fintype.card F) ^ 2 * ((centeredMubA ℓ α)ᵀ * centeredMubB ℓ β) gu.1 gv.1 := by
  have _ := hq
  simp only [dotR, sum_thm1Coord, thm1U, thm1V, thm1GuiltyVec, mul_zero, add_zero,
    Matrix.mul_apply, Matrix.transpose_apply]
  have hrew : ∀ xy : F × F,
      (thm1_rg (Fintype.card F) * centeredMubA ℓ α xy gu.1) *
      (thm1_rg (Fintype.card F) * centeredMubB ℓ β xy gv.1) =
      thm1_rg (Fintype.card F) ^ 2 * (centeredMubA ℓ α xy gu.1 * centeredMubB ℓ β xy gv.1) :=
    fun _ => by ring
  simp_rw [hrew, ← Finset.mul_sum]
  ring

/-- **Theorem 1(2a) [WALL 1]:** Exact parametric formula for the negative-pair fraction `p_-`
in Theorem 1. -/
theorem thm1_neg_fraction_exact {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ∀ x : F, x + x = 0) (hq : 8 ≤ Fintype.card F)
    (ℓ : F →+ ZMod 2) (hℓ : ∃ z : F, ℓ z ≠ 0) {α β : F} (hαβ : α ≠ β)
    (ord : F × F ≃ Fin (Fintype.card F ^ 2)) (M : ℕ) :
    ((Finset.univ.filter (fun uv : Thm1CloudIdx F M × Thm1CloudIdx F M =>
        dotR (thm1U ℓ α ord M uv.1) (thm1V ℓ β ord M uv.2) < 0)).card : ℝ) /
      ((Fintype.card (Thm1CloudIdx F M) : ℝ) ^ 2) =
      ((2 * (Fintype.card F : ℝ) ^ 2 * (M : ℝ)) /
        (2 * (Fintype.card F : ℝ) ^ 2 + 4 + 2 * (Fintype.card F : ℝ) ^ 2 * (M : ℝ))) ^ 2 *
        (((Fintype.card F : ℝ) + 1) / (2 * (Fintype.card F : ℝ))) := by
  have hp := thm1_params_sq hq
  have hq2 : 2 ≤ Fintype.card F := by omega
  have hqR : (8 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq
  -- Classify exactly which pairs have negative inner product: only guilty-guilty pairs with
  -- `(B_αᵀ (-B_β))_{ab, ab'} = -1/q`.
  have hneg_guilty : ∀ (gu gv : Thm1GuiltyIdx F M),
      (dotR (thm1U ℓ α ord M (Sum.inr gu)) (thm1V ℓ β ord M (Sum.inr gv)) < 0) ↔
      ((mubMat ℓ α)ᵀ * (-mubMat ℓ β)) gu.1 gv.1 = -(1 / (Fintype.card F : ℝ)) := by
    intro gu gv
    rw [thm1_guilty_dot hq ℓ α β ord M gu gv,
      lemma1B_cross_gram_values hchar hq2 ℓ hℓ hαβ gu.1 gv.1, hp.1, hp.2.1]
    split_ifs with h
    · constructor
      · intro _; exact h
      · intro _
        have hden1 : (0 : ℝ) < (Fintype.card F : ℝ) + 4 / 5 := by linarith
        have hden2 : (0 : ℝ) < (Fintype.card F : ℝ) + 1 := by linarith
        have hval : (4 / 5 : ℝ) / ((Fintype.card F : ℝ) + 4 / 5) +
            (Fintype.card F : ℝ) / ((Fintype.card F : ℝ) + 4 / 5) *
              -(1 / ((Fintype.card F : ℝ) + 1)) =
            (4 / 5 - (1 / 5) * (Fintype.card F : ℝ)) /
              (((Fintype.card F : ℝ) + 4 / 5) * ((Fintype.card F : ℝ) + 1)) := by
          field_simp [hden1.ne', hden2.ne']; ring
        rw [hval]
        exact div_neg_of_neg_of_pos (by linarith) (by positivity)
    · constructor
      · intro hlt
        exfalso
        have hpos : (0 : ℝ) < (4 / 5 : ℝ) / ((Fintype.card F : ℝ) + 4 / 5) +
            (Fintype.card F : ℝ) / ((Fintype.card F : ℝ) + 4 / 5) *
              (1 / ((Fintype.card F : ℝ) - 1)) := by
          have : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := by linarith
          positivity
        linarith
      · intro h'; exact (h h').elim
  -- Count negative pairs bijectively with `((ab, c1), (ab', c2))` where cross-gram = -1/q
  let S_all := Finset.univ.filter (fun uv : Thm1CloudIdx F M × Thm1CloudIdx F M =>
      dotR (thm1U ℓ α ord M uv.1) (thm1V ℓ β ord M uv.2) < 0)
  let S_g := Finset.univ.filter (fun p : (F × F) × (F × F) =>
      ((mubMat ℓ α)ᵀ * (-mubMat ℓ β)) p.1 p.2 = -(1 / (Fintype.card F : ℝ)))
  have hcard_eq : S_all.card = (2 * M) * (2 * M) * S_g.card := by
    let S_prod := (Finset.univ : Finset (Fin (2 * M) × Fin (2 * M))) ×ˢ S_g
    have h1 : S_all.card = S_prod.card := by
      refine Finset.card_bij
        (fun uv huv =>
          match uv with
          | (Sum.inr ⟨ab, c1⟩, Sum.inr ⟨ab', c2⟩) => ((c1, c2), (ab, ab'))
          | (Sum.inl su, v) =>
              False.elim (by
                have hgt := thm1_strict_safety_U hq ℓ α β ord M su v
                simp only [S_all, Finset.mem_filter, Finset.mem_univ, true_and] at huv
                linarith)
          | (Sum.inr gu, Sum.inl sv) =>
              False.elim (by
                have hgt := thm1_strict_safety_V hq ℓ α β ord M (Sum.inr gu) sv
                simp only [S_all, Finset.mem_filter, Finset.mem_univ, true_and] at huv
                linarith)) ?_ ?_ ?_
      · intro uv huv
        rcases uv with ⟨u, v⟩
        rcases u with su | ⟨ab, c1⟩
        · exfalso
          have hgt := thm1_strict_safety_U hq ℓ α β ord M su v
          simp only [S_all, Finset.mem_filter, Finset.mem_univ, true_and] at huv
          linarith
        · rcases v with sv | ⟨ab', c2⟩
          · exfalso
            have hgt := thm1_strict_safety_V hq ℓ α β ord M (Sum.inr ⟨ab, c1⟩) sv
            simp only [S_all, Finset.mem_filter, Finset.mem_univ, true_and] at huv
            linarith
          · simp only [S_all, S_prod, S_g, Finset.mem_product, Finset.mem_filter,
              Finset.mem_univ, true_and] at huv ⊢
            exact (hneg_guilty ⟨ab, c1⟩ ⟨ab', c2⟩).1 huv
      · intro uv1 huv1 uv2 huv2 heq
        rcases uv1 with ⟨u1, v1⟩
        rcases uv2 with ⟨u2, v2⟩
        rcases u1 with su1 | ⟨ab1, c1⟩
        · exfalso
          have := thm1_strict_safety_U hq ℓ α β ord M su1 v1
          simp only [S_all, Finset.mem_filter, Finset.mem_univ, true_and] at huv1; linarith
        · rcases v1 with sv1 | ⟨ab1', c1'⟩
          · exfalso
            have := thm1_strict_safety_V hq ℓ α β ord M (Sum.inr ⟨ab1, c1⟩) sv1
            simp only [S_all, Finset.mem_filter, Finset.mem_univ, true_and] at huv1; linarith
          · rcases u2 with su2 | ⟨ab2, c2⟩
            · exfalso
              have := thm1_strict_safety_U hq ℓ α β ord M su2 v2
              simp only [S_all, Finset.mem_filter, Finset.mem_univ, true_and] at huv2; linarith
            · rcases v2 with sv2 | ⟨ab2', c2'⟩
              · exfalso
                have := thm1_strict_safety_V hq ℓ α β ord M (Sum.inr ⟨ab2, c2⟩) sv2
                simp only [S_all, Finset.mem_filter, Finset.mem_univ, true_and] at huv2; linarith
              · simp only [Prod.mk.injEq] at heq
                rcases heq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
                rfl
      · intro ⟨⟨c1, c2⟩, ⟨ab, ab'⟩⟩ hmem
        simp only [S_prod, S_g, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
          true_and] at hmem
        refine ⟨(Sum.inr ⟨ab, c1⟩, Sum.inr ⟨ab', c2⟩), ?_, rfl⟩
        simp only [S_all, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hneg_guilty ⟨ab, c1⟩ ⟨ab', c2⟩).2 hmem
    rw [h1]
    simp [S_prod, Finset.card_product]
  -- Evaluate `2 * S_g.card = d * (d + q)` by summing `lemma1_cross_gram_neg_count_row`
  have hSg : 2 * S_g.card = (Fintype.card F ^ 2) * (Fintype.card F ^ 2 + Fintype.card F) := by
    have hsum : S_g.card = ∑ ab : F × F,
        (Finset.univ.filter (fun ab' : F × F =>
          ((mubMat ℓ α)ᵀ * (-mubMat ℓ β)) ab ab' = -(1 / (Fintype.card F : ℝ)))).card := by
      have h1 : S_g.card = ∑ ab : F × F, ∑ ab' : F × F,
          if ((mubMat ℓ α)ᵀ * (-mubMat ℓ β)) ab ab' = -(1 / (Fintype.card F : ℝ)) then 1 else 0 := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
      rw [h1]
      refine Finset.sum_congr rfl fun ab _ => ?_
      rw [Finset.card_filter]
    rw [hsum, Finset.mul_sum]
    have hrow : ∀ ab : F × F,
        2 * (Finset.univ.filter (fun ab' : F × F =>
          ((mubMat ℓ α)ᵀ * (-mubMat ℓ β)) ab ab' = -(1 / (Fintype.card F : ℝ)))).card =
        Fintype.card F ^ 2 + Fintype.card F := fun ab => by
      simpa [sq] using lemma1_cross_gram_neg_count_row hchar ℓ hℓ hαβ ab
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_prod, smul_eq_mul, sq]
  have hSgR : (S_g.card : ℝ) =
      (Fintype.card F : ℝ) ^ 2 * ((Fintype.card F : ℝ) ^ 2 + (Fintype.card F : ℝ)) / 2 := by
    have h2 : (2 : ℝ) * (S_g.card : ℝ) =
        (Fintype.card F : ℝ) ^ 2 * ((Fintype.card F : ℝ) ^ 2 + (Fintype.card F : ℝ)) := by
      exact_mod_cast hSg
    linarith
  have hN : (Fintype.card (Thm1CloudIdx F M) : ℝ) =
      2 * (Fintype.card F : ℝ) ^ 2 + 4 + 2 * (Fintype.card F : ℝ) ^ 2 * (M : ℝ) := by
    rw [Fintype.card_sum, card_thm1SafeIdx, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  change (S_all.card : ℝ) / ((Fintype.card (Thm1CloudIdx F M) : ℝ) ^ 2) = _
  rw [hcard_eq, Nat.cast_mul, Nat.cast_mul, hSgR, hN]
  have hNpos : (0 : ℝ) <
      2 * (Fintype.card F : ℝ) ^ 2 + 4 + 2 * (Fintype.card F : ℝ) ^ 2 * (M : ℝ) := by positivity
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  push_cast
  field_simp [hNpos.ne', hqpos.ne']

/-- **Theorem 1(2b) [WALL 1]:** For ALL `q ≥ 8` and `M ≥ 9q`, the negative-pair fraction strictly
exceeds `1/2` (`> 50%`). -/
theorem thm1_neg_fraction_gt_half_formula {q M : ℕ} (hq : 8 ≤ q) (hM : 9 * q ≤ M) :
    (1 / 2 : ℝ) <
      ((2 * (q : ℝ) ^ 2 * (M : ℝ)) /
        (2 * (q : ℝ) ^ 2 + 4 + 2 * (q : ℝ) ^ 2 * (M : ℝ))) ^ 2 *
        (((q : ℝ) + 1) / (2 * (q : ℝ))) := by
  have hqR : (8 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hMR : (9 : ℝ) * (q : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  set qR : ℝ := (q : ℝ)
  set MR : ℝ := (M : ℝ)
  set A : ℝ := 2 * qR ^ 2 * MR
  set B : ℝ := 2 * qR ^ 2 + 4
  have hqpos : 0 < qR := by linarith
  have hMpos : 0 < MR := by linarith
  have hA : 0 < A := by positivity
  have hB : 0 < B := by positivity
  have hAB : 0 < A + B := by linarith
  -- Show `(A / (A + B))^2 * ((qR + 1) / (2 * qR)) > 1 / 2`, i.e., `A^2 * (qR + 1) > qR * (A + B)^2`
  have hkey : qR * (A + B) ^ 2 < A ^ 2 * (qR + 1) := by
    have h8 : 8 * qR * B ≤ A := by
      dsimp [A, B]
      nlinarith only [hqR, hMR]
    have hB_lt : B < A := by nlinarith only [hqR, h8, hB]
    have h3 : qR * (2 * A * B + B ^ 2) < A ^ 2 := by nlinarith only [hqR, hA, hB, h8, hB_lt]
    linarith
  rw [div_pow]
  have h1 : (1 / 2 : ℝ) * ((A + B) ^ 2 * (2 * qR)) < A ^ 2 * (qR + 1) := by linarith
  have hden : 0 < (A + B) ^ 2 * (2 * qR) := by positivity
  have h2 : (1 / 2 : ℝ) < (A ^ 2 * (qR + 1)) / ((A + B) ^ 2 * (2 * qR)) :=
    (lt_div_iff₀ hden).2 h1
  have h3 : A ^ 2 / (A + B) ^ 2 * ((qR + 1) / (2 * qR)) =
      (A ^ 2 * (qR + 1)) / ((A + B) ^ 2 * (2 * qR)) := by
    field_simp [hAB.ne', hqpos.ne']
  have h4 : 2 * qR ^ 2 + 4 + 2 * qR ^ 2 * MR = A + B := by dsimp [A, B]; ring
  rw [h4]
  linarith

/-- **Theorem 1(2c) [WALL 1]:** Concrete `q = 8, M = 72` negative-pair fraction exceeds `54.67%`
(`5467 / 10000`) and approaches `9 / 16 = 56.25%` as `M → ∞`. -/
theorem thm1_q8_M72_gt_5467 :
    (5467 / 10000 : ℝ) <
      ((2 * (8 : ℝ) ^ 2 * (72 : ℝ)) /
        (2 * (8 : ℝ) ^ 2 + 4 + 2 * (8 : ℝ) ^ 2 * (72 : ℝ))) ^ 2 *
        (((8 : ℝ) + 1) / (2 * (8 : ℝ))) := by
  norm_num

theorem thm1_q8_limit_nine_sixteenths :
    Filter.Tendsto
      (fun M : ℕ =>
        ((2 * (8 : ℝ) ^ 2 * (M : ℝ)) /
          (2 * (8 : ℝ) ^ 2 + 4 + 2 * (8 : ℝ) ^ 2 * (M : ℝ))) ^ 2 *
          (((8 : ℝ) + 1) / (2 * (8 : ℝ))))
      Filter.atTop (nhds (9 / 16 : ℝ)) := by
  have hfrac : Filter.Tendsto
      (fun M : ℕ =>
        (2 * (8 : ℝ) ^ 2 * (M : ℝ)) /
          (2 * (8 : ℝ) ^ 2 + 4 + 2 * (8 : ℝ) ^ 2 * (M : ℝ)))
      Filter.atTop (nhds 1) := by
    have hinv : Filter.Tendsto (fun M : ℕ => (132 : ℝ) / (128 * (M : ℝ))) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun M : ℕ => ((132 / 128 : ℝ) * ((M : ℝ))⁻¹)) Filter.atTop (nhds ((132 / 128 : ℝ) * 0)) :=
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      simp only [mul_zero] at h1
      refine h1.congr fun M => by ring
    have hden : Filter.Tendsto (fun M : ℕ => (1 : ℝ) + (132 : ℝ) / (128 * (M : ℝ))) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add hinv
    have hquot : Filter.Tendsto (fun M : ℕ => (1 : ℝ) / (1 + (132 : ℝ) / (128 * (M : ℝ)))) Filter.atTop (nhds (1 / 1)) :=
      tendsto_const_nhds.div hden one_ne_zero
    simp only [div_one] at hquot
    refine hquot.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 (by omega)
    field_simp [hMR.ne']
    ring
  have hsq := (hfrac.pow 2).mul_const (((8 : ℝ) + 1) / (2 * (8 : ℝ)))
  have hlim : (1 : ℝ) ^ 2 * (((8 : ℝ) + 1) / (2 * (8 : ℝ))) = 9 / 16 := by norm_num
  rwa [hlim] at hsq

/-- Gram matrix `G_U = ∑_{i ∈ U} u_i u_iᵀ` of Theorem 1's cloud `U`. -/
noncomputable def thm1GramU {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (ℓ : F →+ ZMod 2) (α : F) (ord : F × F ≃ Fin (Fintype.card F ^ 2)) (M : ℕ) :
    Matrix (Thm1Coord F) (Thm1Coord F) ℝ :=
  fun a b => ∑ i : Thm1CloudIdx F M, thm1U ℓ α ord M i a * thm1U ℓ α ord M i b

/-- Exact closed-form diagonal eigenvalue function of `G_U` (`PROOF_DRAFT.md` lines 130–131). -/
noncomputable def thm1EigU {F : Type*} [Zero F] [Fintype F] [DecidableEq F]
    (ord : F × F ≃ Fin (Fintype.card F ^ 2)) (M : ℕ) : Thm1Coord F → ℝ
  | Thm1Coord.vert =>
      let q := Fintype.card F; let d := q ^ 2
      2 * thm1_cnp q ^ 2 + 2 * thm1_clow q ^ 2 +
        2 * (∑ xy : F × F, thm1_csk d (ord xy : ℕ) ^ 2) +
        2 * (d : ℝ) * (M : ℝ) * thm1_cg q ^ 2
  | Thm1Coord.mub xy =>
      let q := Fintype.card F; let d := q ^ 2
      2 * thm1_rsk d (ord xy : ℕ) ^ 2 +
        if xy = (0, 0) then 0
        else 2 * (M : ℝ) * thm1_rg q ^ 2 * ((d : ℝ) / ((d : ℝ) - 1))
  | Thm1Coord.aux1 => 2 * thm1_rlow (Fintype.card F) ^ 2
  | Thm1Coord.aux2 => 2 * thm1_epsnp (Fintype.card F) ^ 2

/-- Splitting a sum over `Thm1SafeIdx F` into `np`, `low`, and `ring`. -/
private theorem sum_thm1SafeIdx {F : Type*} [Fintype F] [DecidableEq F] (f : Thm1SafeIdx F → ℝ) :
    ∑ s : Thm1SafeIdx F, f s =
      (f (Thm1SafeIdx.np true) + f (Thm1SafeIdx.np false)) +
      (f (Thm1SafeIdx.low true) + f (Thm1SafeIdx.low false)) +
      ∑ xy : F × F, (f (Thm1SafeIdx.ring xy true) + f (Thm1SafeIdx.ring xy false)) := by
  let e : Bool ⊕ Bool ⊕ ((F × F) × Bool) ≃ Thm1SafeIdx F :=
    { toFun := fun
        | Sum.inl s => Thm1SafeIdx.np s
        | Sum.inr (Sum.inl s) => Thm1SafeIdx.low s
        | Sum.inr (Sum.inr (xy, s)) => Thm1SafeIdx.ring xy s
      invFun := fun
        | Thm1SafeIdx.np s => Sum.inl s
        | Thm1SafeIdx.low s => Sum.inr (Sum.inl s)
        | Thm1SafeIdx.ring xy s => Sum.inr (Sum.inr (xy, s))
      left_inv := by rintro (s | s | ⟨xy, s⟩) <;> rfl
      right_inv := by rintro (s | s | ⟨xy, s⟩) <;> rfl }
  rw [← Fintype.sum_equiv e (fun x => f (e x)) f (fun _ => rfl)]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, e, Equiv.coe_fn_mk]
  ring

/-- **Theorem 1(3a) [WALL 1]:** `G_U` is **EXACTLY DIAGONAL** with diagonal entries `thm1EigU`. -/
theorem thm1_gramU_eq_diagonal {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ∀ x : F, x + x = 0) (hq : 8 ≤ Fintype.card F)
    (ℓ : F →+ ZMod 2) (hℓ : ∃ z : F, ℓ z ≠ 0) (α : F)
    (ord : F × F ≃ Fin (Fintype.card F ^ 2)) (M : ℕ) :
    thm1GramU ℓ α ord M = Matrix.diagonal (thm1EigU ord M) := by
  have hq2 : 2 ≤ Fintype.card F := by omega
  ext a b
  simp only [thm1GramU, Matrix.diagonal_apply]
  rw [Fintype.sum_sum_type, sum_thm1SafeIdx]
  -- Collapse the `Fin (2 * M)` copy sum on the guilty block
  have hguilty : (∑ g : Thm1GuiltyIdx F M,
      thm1U ℓ α ord M (Sum.inr g) a * thm1U ℓ α ord M (Sum.inr g) b) =
      (2 * (M : ℝ)) * ∑ ab : F × F,
        thm1GuiltyVec (centeredMubA ℓ α) ab a * thm1GuiltyVec (centeredMubA ℓ α) ab b := by
    rw [Fintype.sum_prod_type]
    simp only [thm1U, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_mul, Nat.cast_ofNat]
    rw [Finset.mul_sum]
  rw [hguilty]
  -- Case split on coordinates `a` and `b`
  cases a with
  | vert =>
    cases b with
    | vert =>
      simp only [ite_true, thm1EigU, thm1U, thm1SafeVec, thm1GuiltyVec, bsign]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
      have hring : ∑ xy : F × F,
          (thm1_csk (Fintype.card F ^ 2) (ord xy : ℕ) * thm1_csk (Fintype.card F ^ 2) (ord xy : ℕ) +
           thm1_csk (Fintype.card F ^ 2) (ord xy : ℕ) * thm1_csk (Fintype.card F ^ 2) (ord xy : ℕ)) =
          2 * ∑ xy : F × F, thm1_csk (Fintype.card F ^ 2) (ord xy : ℕ) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hring]; push_cast; ring
    | aux1 =>
      simp [thm1U, thm1SafeVec, thm1GuiltyVec, bsign]
    | aux2 =>
      simp [thm1U, thm1SafeVec, thm1GuiltyVec, bsign]
    | mub xy =>
      simp only [reduceCtorEq, ite_false, thm1U, thm1SafeVec, thm1GuiltyVec, bsign]
      have hring : ∑ xy' : F × F,
          (thm1_csk (Fintype.card F ^ 2) (ord xy' : ℕ) *
            (if Thm1Coord.mub xy = Thm1Coord.mub xy' then
              1 * thm1_rsk (Fintype.card F ^ 2) (ord xy' : ℕ) else 0) +
           thm1_csk (Fintype.card F ^ 2) (ord xy' : ℕ) *
            (if Thm1Coord.mub xy = Thm1Coord.mub xy' then
              -1 * thm1_rsk (Fintype.card F ^ 2) (ord xy' : ℕ) else 0)) = 0 := by
        refine Finset.sum_eq_zero fun xy' _ => by split_ifs <;> ring
      have hgu : ∑ ab : F × F,
          thm1_cg (Fintype.card F) * (thm1_rg (Fintype.card F) * centeredMubA ℓ α xy ab) = 0 := by
        have hrew : ∀ ab : F × F,
            thm1_cg (Fintype.card F) * (thm1_rg (Fintype.card F) * centeredMubA ℓ α xy ab) =
            (thm1_cg (Fintype.card F) * thm1_rg (Fintype.card F)) * centeredMubA ℓ α xy ab :=
          fun _ => by ring
        simp_rw [hrew, ← Finset.mul_sum, lemma1B_zero_mean_A hchar ℓ hℓ α xy, mul_zero]
      simp only [ite_true, reduceCtorEq, ite_false, mul_zero, add_zero, zero_add]
      rw [hring, hgu]; ring
  | aux1 =>
    cases b with
    | vert => simp [thm1U, thm1SafeVec, thm1GuiltyVec, bsign]
    | aux1 =>
      simp only [ite_true, thm1EigU, thm1U, thm1SafeVec, thm1GuiltyVec, bsign, reduceCtorEq,
        ite_false, mul_zero, add_zero, zero_add, Finset.sum_const_zero]
      ring
    | aux2 => simp [thm1U, thm1SafeVec, thm1GuiltyVec, bsign]
    | mub xy => simp [thm1U, thm1SafeVec, thm1GuiltyVec, bsign]
  | aux2 =>
    cases b with
    | vert => simp [thm1U, thm1SafeVec, thm1GuiltyVec, bsign]
    | aux1 => simp [thm1U, thm1SafeVec, thm1GuiltyVec, bsign]
    | aux2 =>
      simp only [ite_true, thm1EigU, thm1U, thm1SafeVec, thm1GuiltyVec, bsign, reduceCtorEq,
        ite_false, mul_zero, add_zero, Finset.sum_const_zero]
      ring
    | mub xy => simp [thm1U, thm1SafeVec, thm1GuiltyVec, bsign]
  | mub xy =>
    cases b with
    | vert =>
      simp only [reduceCtorEq, ite_false, thm1U, thm1SafeVec, thm1GuiltyVec, bsign]
      have hring : ∑ xy' : F × F,
          ((if Thm1Coord.mub xy = Thm1Coord.mub xy' then
              1 * thm1_rsk (Fintype.card F ^ 2) (ord xy' : ℕ) else 0) *
            thm1_csk (Fintype.card F ^ 2) (ord xy' : ℕ) +
           (if Thm1Coord.mub xy = Thm1Coord.mub xy' then
              -1 * thm1_rsk (Fintype.card F ^ 2) (ord xy' : ℕ) else 0) *
            thm1_csk (Fintype.card F ^ 2) (ord xy' : ℕ)) = 0 := by
        refine Finset.sum_eq_zero fun xy' _ => by split_ifs <;> ring
      have hgu : ∑ ab : F × F,
          (thm1_rg (Fintype.card F) * centeredMubA ℓ α xy ab) * thm1_cg (Fintype.card F) = 0 := by
        have hrew : ∀ ab : F × F,
            (thm1_rg (Fintype.card F) * centeredMubA ℓ α xy ab) * thm1_cg (Fintype.card F) =
            (thm1_rg (Fintype.card F) * thm1_cg (Fintype.card F)) * centeredMubA ℓ α xy ab :=
          fun _ => by ring
        simp_rw [hrew, ← Finset.mul_sum, lemma1B_zero_mean_A hchar ℓ hℓ α xy, mul_zero]
      simp only [ite_true, reduceCtorEq, ite_false, zero_mul, add_zero, zero_add]
      rw [hring, hgu]; ring
    | aux1 => simp [thm1U, thm1SafeVec, thm1GuiltyVec, bsign]
    | aux2 => simp [thm1U, thm1SafeVec, thm1GuiltyVec, bsign]
    | mub xy' =>
      simp only [thm1U, thm1SafeVec, thm1GuiltyVec, bsign, reduceCtorEq, ite_false]
      have hgu : ∑ ab : F × F,
          (thm1_rg (Fintype.card F) * centeredMubA ℓ α xy ab) *
          (thm1_rg (Fintype.card F) * centeredMubA ℓ α xy' ab) =
          thm1_rg (Fintype.card F) ^ 2 *
            (if xy = xy' ∧ xy ≠ (0, 0) then
              (Fintype.card F : ℝ) ^ 2 / ((Fintype.card F : ℝ) ^ 2 - 1) else 0) := by
        have hrew : ∀ ab : F × F,
            (thm1_rg (Fintype.card F) * centeredMubA ℓ α xy ab) *
            (thm1_rg (Fintype.card F) * centeredMubA ℓ α xy' ab) =
            thm1_rg (Fintype.card F) ^ 2 * (centeredMubA ℓ α xy ab * centeredMubA ℓ α xy' ab) :=
          fun _ => by ring
        simp_rw [hrew, ← Finset.mul_sum]
        congr 1
        simpa [Matrix.mul_apply, Matrix.transpose_apply] using
          lemma1B_gram_diag_A hchar hq2 ℓ hℓ α xy xy'
      rw [hgu]
      by_cases heq : xy = xy'
      · subst heq
        simp only [ite_true, true_and, thm1EigU]
        have hring : ∑ xy0 : F × F,
            ((if Thm1Coord.mub xy = Thm1Coord.mub xy0 then
                1 * thm1_rsk (Fintype.card F ^ 2) (ord xy0 : ℕ) else 0) *
             (if Thm1Coord.mub xy = Thm1Coord.mub xy0 then
                1 * thm1_rsk (Fintype.card F ^ 2) (ord xy0 : ℕ) else 0) +
             (if Thm1Coord.mub xy = Thm1Coord.mub xy0 then
                -1 * thm1_rsk (Fintype.card F ^ 2) (ord xy0 : ℕ) else 0) *
             (if Thm1Coord.mub xy = Thm1Coord.mub xy0 then
                -1 * thm1_rsk (Fintype.card F ^ 2) (ord xy0 : ℕ) else 0)) =
            2 * thm1_rsk (Fintype.card F ^ 2) (ord xy : ℕ) ^ 2 := by
          have hrew : ∀ xy0 : F × F,
              ((if Thm1Coord.mub xy = Thm1Coord.mub xy0 then
                  1 * thm1_rsk (Fintype.card F ^ 2) (ord xy0 : ℕ) else 0) *
               (if Thm1Coord.mub xy = Thm1Coord.mub xy0 then
                  1 * thm1_rsk (Fintype.card F ^ 2) (ord xy0 : ℕ) else 0) +
               (if Thm1Coord.mub xy = Thm1Coord.mub xy0 then
                  -1 * thm1_rsk (Fintype.card F ^ 2) (ord xy0 : ℕ) else 0) *
               (if Thm1Coord.mub xy = Thm1Coord.mub xy0 then
                  -1 * thm1_rsk (Fintype.card F ^ 2) (ord xy0 : ℕ) else 0)) =
              if xy0 = xy then 2 * thm1_rsk (Fintype.card F ^ 2) (ord xy : ℕ) ^ 2 else 0 := by
            intro xy0
            by_cases h : xy0 = xy
            · subst h; simp only [ite_true]; ring
            · have hne : Thm1Coord.mub xy ≠ Thm1Coord.mub xy0 :=
                fun hh => h (Thm1Coord.mub.inj hh).symm
              simp [h, hne]
          simp_rw [hrew, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [hring]
        by_cases h0 : xy = (0, 0)
        · simp [h0]
        · simp [h0]; ring
      · have hne : Thm1Coord.mub xy ≠ Thm1Coord.mub xy' := fun h => heq (Thm1Coord.mub.inj h)
        simp only [hne, heq, false_and, ite_true, ite_false, reduceCtorEq, mul_zero, add_zero, zero_add]
        refine Finset.sum_eq_zero fun xy0 _ => ?_
        by_cases h1 : xy = xy0
        · subst h1
          have h2 : Thm1Coord.mub xy' ≠ Thm1Coord.mub xy := fun h => heq (Thm1Coord.mub.inj h).symm
          simp [h2]
        · have h2 : Thm1Coord.mub xy ≠ Thm1Coord.mub xy0 := fun h => h1 (Thm1Coord.mub.inj h)
          simp [h2]

/-- **Theorem 1(3b) [WALL 1]:** Strictly simple positive spectrum of `G_U`:
`0 < λ_{aux2} < λ_{mub(0,0)} < λ_{aux1} < λ_{mub(xy)} (strictly decreasing in ord xy) < λ_{vert}`. -/
theorem thm1_eigU_pos_and_injective {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : 8 ≤ Fintype.card F) (M : ℕ) (hM : 9 * Fintype.card F ≤ M)
    (ord : F × F ≃ Fin (Fintype.card F ^ 2)) (hord0 : (ord (0, 0) : ℕ) = 0) :
    (∀ c : Thm1Coord F, 0 < thm1EigU ord M c) ∧
    Function.Injective (thm1EigU ord M) := by
  have hp := thm1_params_sq hq
  have hqR : (8 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq
  have hd1 : 1 ≤ Fintype.card F ^ 2 := by nlinarith
  have hdR : (64 : ℝ) ≤ (Fintype.card F : ℝ) ^ 2 := by nlinarith
  have hMR : (9 : ℝ) * (Fintype.card F : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hden : (0 : ℝ) < (Fintype.card F : ℝ) + 4 / 5 := by linarith
  have hdd1 : (0 : ℝ) < (Fintype.card F : ℝ) ^ 2 - 1 := by nlinarith
  -- Tier 1: `0 < λ_{aux2} < 1/100`
  have hMpos : (0 : ℝ) < (M : ℝ) := by linarith
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have h_aux2_pos : 0 < thm1EigU ord M Thm1Coord.aux2 := by
    dsimp [thm1EigU, thm1_epsnp]
    have hcg := hp.2.2.2.1; positivity
  have h_aux2_lt : thm1EigU ord M Thm1Coord.aux2 < 1 / 2 := by
    dsimp [thm1EigU, thm1_epsnp]
    nlinarith only [hp.2.2.2.2.1]
  -- Tier 2: `λ_{mub(0,0)} = 7/8 = 0.875`
  have h_mub0 : thm1EigU ord M (Thm1Coord.mub (0, 0)) = 7 / 8 := by
    simp only [thm1EigU, ite_true, add_zero, hord0, thm1_rsk, thm1_csk, Nat.cast_zero, mul_zero,
      zero_div]
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  -- Tier 3: `1 < λ_{aux1} < 2`
  have h_aux1_gt : (1 : ℝ) < thm1EigU ord M Thm1Coord.aux1 := by
    dsimp [thm1EigU]
    have hcl2 : thm1_clow (Fintype.card F) ^ 2 ≤ 1 / 176 := by
      dsimp [thm1_clow]; nlinarith only [hp.2.2.2.2.1]
    linarith [hp.2.2.2.2.2.1]
  have h_aux1_lt : thm1EigU ord M Thm1Coord.aux1 < 2 := by
    dsimp [thm1EigU]
    have hclpos : 0 < thm1_clow (Fintype.card F) ^ 2 := by
      dsimp [thm1_clow]; have hcg := hp.2.2.2.1; positivity
    linarith [hp.2.2.2.2.2.1]
  -- Tier 4: `2 < λ_{mub xy} < λ_{vert}` for `xy ≠ (0, 0)`, and strictly decreasing in `ord xy`
  have h_mub_gt2 : ∀ xy : F × F, xy ≠ (0, 0) → (2 : ℝ) < thm1EigU ord M (Thm1Coord.mub xy) := by
    intro xy hxy
    simp only [thm1EigU, hxy, ite_false]
    push_cast
    have hsk := thm1_csk_bounds hd1 (ord xy).isLt
    have hr2 : (9 / 25 : ℝ) < thm1_rsk (Fintype.card F ^ 2) (ord xy : ℕ) ^ 2 := by
      nlinarith only [hsk.2.2.1]
    have hfrac1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ 2 / ((Fintype.card F : ℝ) ^ 2 - 1) := by
      rw [le_div_iff₀ hdd1]; linarith
    have hrg_lo : (10 / 11 : ℝ) ≤ thm1_rg (Fintype.card F) ^ 2 := by
      rw [hp.2.1, le_div_iff₀ hden]; linarith
    have hM_lo : (72 : ℝ) ≤ (M : ℝ) := by linarith
    have hprod1 : (10 / 11 : ℝ) * 72 ≤ (M : ℝ) * thm1_rg (Fintype.card F) ^ 2 := by
      nlinarith only [hrg_lo, hM_lo]
    have hprod2 : (10 / 11 : ℝ) * 72 ≤ (M : ℝ) * thm1_rg (Fintype.card F) ^ 2 *
        ((Fintype.card F : ℝ) ^ 2 / ((Fintype.card F : ℝ) ^ 2 - 1)) := by
      nlinarith only [hprod1, hfrac1]
    linarith [hr2, hprod2]
  have h_mub_lt_vert : ∀ xy : F × F, xy ≠ (0, 0) →
      thm1EigU ord M (Thm1Coord.mub xy) < thm1EigU ord M Thm1Coord.vert := by
    intro xy hxy
    simp only [thm1EigU, hxy, ite_false]
    push_cast
    have hsk_xy := thm1_csk_bounds hd1 (ord xy).isLt
    have hrsk_le : thm1_rsk (Fintype.card F ^ 2) (ord xy : ℕ) ^ 2 ≤ 7 / 16 := by
      have h1 : thm1_rsk (Fintype.card F ^ 2) (ord xy : ℕ) ^ 2 ≤ (Real.sqrt 7 / 4) ^ 2 :=
        sq_le_sq' (by linarith [Real.sqrt_nonneg 7, hsk_xy.2.2.1]) hsk_xy.2.2.2.1
      rw [div_pow, Real.sq_sqrt (by norm_num)] at h1; linarith
    have hsum_csk : (9 / 16 : ℝ) * (Fintype.card F : ℝ) ^ 2 ≤
        ∑ xy' : F × F, thm1_csk (Fintype.card F ^ 2) (ord xy' : ℕ) ^ 2 := by
      have hterm : ∀ xy' : F × F, (9 / 16 : ℝ) ≤ thm1_csk (Fintype.card F ^ 2) (ord xy' : ℕ) ^ 2 := by
        intro xy'; nlinarith only [(thm1_csk_bounds hd1 (ord xy').isLt).1]
      calc (9 / 16 : ℝ) * (Fintype.card F : ℝ) ^ 2
          = ∑ _xy' : F × F, (9 / 16 : ℝ) := by
            simp [Finset.sum_const, Fintype.card_prod, sq]; ring
        _ ≤ _ := Finset.sum_le_sum fun xy' _ => hterm xy'
    have hgu_diff : 2 * (M : ℝ) * thm1_rg (Fintype.card F) ^ 2 *
          ((Fintype.card F : ℝ) ^ 2 / ((Fintype.card F : ℝ) ^ 2 - 1)) <
        2 * (Fintype.card F : ℝ) ^ 2 * (M : ℝ) * thm1_cg (Fintype.card F) ^ 2 := by
      rw [hp.1, hp.2.1]
      have hfactor : (Fintype.card F : ℝ) ^ 2 / ((Fintype.card F : ℝ) ^ 2 - 1) <
          (4 / 5 : ℝ) * (Fintype.card F : ℝ) := by
        rw [div_lt_iff₀ hdd1]; nlinarith only [hqR, hdR]
      have hposM : (0 : ℝ) < 2 * (M : ℝ) * ((Fintype.card F : ℝ) / ((Fintype.card F : ℝ) + 4 / 5)) := by
        positivity
      calc
        2 * (M : ℝ) * ((Fintype.card F : ℝ) / ((Fintype.card F : ℝ) + 4 / 5)) *
            ((Fintype.card F : ℝ) ^ 2 / ((Fintype.card F : ℝ) ^ 2 - 1))
          < 2 * (M : ℝ) * ((Fintype.card F : ℝ) / ((Fintype.card F : ℝ) + 4 / 5)) *
              ((4 / 5 : ℝ) * (Fintype.card F : ℝ)) := mul_lt_mul_of_pos_left hfactor hposM
        _ = 2 * (Fintype.card F : ℝ) ^ 2 * (M : ℝ) *
              ((4 / 5 : ℝ) / ((Fintype.card F : ℝ) + 4 / 5)) := by ring
    have hnn1 : 0 ≤ 2 * thm1_cnp (Fintype.card F) ^ 2 := by positivity
    have hnn2 : 0 ≤ 2 * thm1_clow (Fintype.card F) ^ 2 := by positivity
    linarith [hrsk_le, hsum_csk, hgu_diff, hnn1, hnn2, hdR]
  have h_mub_strict : ∀ xy1 xy2 : F × F, xy1 ≠ (0, 0) → xy2 ≠ (0, 0) →
      thm1EigU ord M (Thm1Coord.mub xy1) = thm1EigU ord M (Thm1Coord.mub xy2) → xy1 = xy2 := by
    intro xy1 xy2 h1 h2 heq
    simp only [thm1EigU, h1, h2, ite_false] at heq
    have hr_eq : thm1_rsk (Fintype.card F ^ 2) (ord xy1 : ℕ) ^ 2 =
        thm1_rsk (Fintype.card F ^ 2) (ord xy2 : ℕ) ^ 2 := by linarith
    have hsk1 := thm1_csk_bounds hd1 (ord xy1).isLt
    have hsk2 := thm1_csk_bounds hd1 (ord xy2).isLt
    have hc_sq : thm1_csk (Fintype.card F ^ 2) (ord xy1 : ℕ) ^ 2 =
        thm1_csk (Fintype.card F ^ 2) (ord xy2 : ℕ) ^ 2 := by linarith [hsk1.2.2.2.2, hsk2.2.2.2.2]
    have hc_eq : thm1_csk (Fintype.card F ^ 2) (ord xy1 : ℕ) =
        thm1_csk (Fintype.card F ^ 2) (ord xy2 : ℕ) := by
      nlinarith only [hc_sq, hsk1.1, hsk2.1]
    dsimp [thm1_csk] at hc_eq
    rw [mul_div_assoc, mul_div_assoc] at hc_eq
    have hdiv_eq : ((ord xy1 : ℕ) : ℝ) / ((Fintype.card F ^ 2 : ℕ) : ℝ) =
        ((ord xy2 : ℕ) : ℝ) / ((Fintype.card F ^ 2 : ℕ) : ℝ) := by linarith
    have hdpos : (0 : ℝ) < ((Fintype.card F ^ 2 : ℕ) : ℝ) := by positivity
    have hnat_eq : (ord xy1 : ℕ) = (ord xy2 : ℕ) := by
      have : ((ord xy1 : ℕ) : ℝ) = ((ord xy2 : ℕ) : ℝ) := by
        exact (div_left_inj₀ hdpos.ne').1 hdiv_eq
      exact_mod_cast this
    exact ord.injective (Fin.ext hnat_eq)
  -- Pick some nonzero `xy_ne` to deduce `2 < λ_vert`
  have h_vert_gt2 : (2 : ℝ) < thm1EigU ord M Thm1Coord.vert := by
    have h10 : ((1 : F), (0 : F)) ≠ (0, 0) := by simp
    exact lt_trans (h_mub_gt2 (1, 0) h10) (h_mub_lt_vert (1, 0) h10)
  constructor
  · intro c
    cases c with
    | aux2 => exact h_aux2_pos
    | aux1 => linarith
    | vert => linarith
    | mub xy =>
      by_cases h0 : xy = (0, 0)
      · rw [h0, h_mub0]; norm_num
      · linarith [h_mub_gt2 xy h0]
  · intro a b hab
    cases a with
    | aux2 =>
      cases b with
      | aux2 => rfl
      | aux1 => linarith
      | vert => linarith
      | mub xy =>
        by_cases h0 : xy = (0, 0)
        · rw [h0, h_mub0] at hab; linarith
        · linarith [h_mub_gt2 xy h0]
    | aux1 =>
      cases b with
      | aux2 => linarith
      | aux1 => rfl
      | vert => linarith
      | mub xy =>
        by_cases h0 : xy = (0, 0)
        · rw [h0, h_mub0] at hab; linarith
        · linarith [h_mub_gt2 xy h0]
    | vert =>
      cases b with
      | aux2 => linarith
      | aux1 => linarith
      | vert => rfl
      | mub xy =>
        by_cases h0 : xy = (0, 0)
        · rw [h0, h_mub0] at hab; linarith
        · linarith [h_mub_lt_vert xy h0]
    | mub xy1 =>
      cases b with
      | aux2 =>
        by_cases h0 : xy1 = (0, 0)
        · rw [h0, h_mub0] at hab; linarith
        · linarith [h_mub_gt2 xy1 h0]
      | aux1 =>
        by_cases h0 : xy1 = (0, 0)
        · rw [h0, h_mub0] at hab; linarith
        · linarith [h_mub_gt2 xy1 h0]
      | vert =>
        by_cases h0 : xy1 = (0, 0)
        · rw [h0, h_mub0] at hab; linarith
        · linarith [h_mub_lt_vert xy1 h0]
      | mub xy2 =>
        by_cases h1 : xy1 = (0, 0) <;> by_cases h2 : xy2 = (0, 0)
        · rw [h1, h2]
        · rw [h1, h_mub0] at hab; linarith [h_mub_gt2 xy2 h2]
        · rw [h2, h_mub0] at hab; linarith [h_mub_gt2 xy1 h1]
        · exact congrArg Thm1Coord.mub (h_mub_strict xy1 xy2 h1 h2 hab)

/-- **Theorem 1(3c) [WALL 1]:** Because `G_U` is diagonal with strictly distinct eigenvalues,
every nonzero eigenvector of `G_U` is a scalar multiple of a standard coordinate axis `e_c`. -/
theorem thm1_svd_eigenvectors_are_axes {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ∀ x : F, x + x = 0) (hq : 8 ≤ Fintype.card F)
    (ℓ : F →+ ZMod 2) (hℓ : ∃ z : F, ℓ z ≠ 0) (α : F)
    (ord : F × F ≃ Fin (Fintype.card F ^ 2)) (hord0 : (ord (0, 0) : ℕ) = 0)
    (M : ℕ) (hM : 9 * Fintype.card F ≤ M)
    (w : Thm1Coord F → ℝ) (μ : ℝ) (hw : w ≠ 0)
    (heig : thm1GramU ℓ α ord M *ᵥ w = μ • w) :
    ∃ (c : Thm1Coord F) (t : ℝ), t ≠ 0 ∧ w = t • Pi.single c (1 : ℝ) := by
  have hdiag := thm1_gramU_eq_diagonal hchar hq ℓ hℓ α ord M
  have hinj := (thm1_eigU_pos_and_injective hq M hM ord hord0).2
  have hex : ∃ c : Thm1Coord F, w c ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (funext h)
  obtain ⟨c, hwc⟩ := hex
  have hcoord : ∀ x : Thm1Coord F, thm1EigU ord M x * w x = μ * w x := by
    intro x
    have hx := congrFun heig x
    rw [hdiag] at hx
    simpa [Matrix.mulVec_diagonal] using hx
  have hμ : thm1EigU ord M c = μ := mul_right_cancel₀ hwc (hcoord c)
  refine ⟨c, w c, hwc, ?_⟩
  ext x
  by_cases hx : x = c
  · subst hx; simp
  · have hne : thm1EigU ord M x ≠ μ := by
      rw [← hμ]; exact fun h => hx (hinj h)
    have hwx : w x = 0 := by
      have h0 : (thm1EigU ord M x - μ) * w x = 0 := by linarith [hcoord x]
      exact (mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hne)
    simp [hx, hwx]

/-- **Theorem 1(4) [WALL 1]:** For EVERY coordinate `i : Thm1Coord F` and EVERY nonzero direction
`w = a • e_vert + b • e_i ≠ 0` (covering all `2R` SVD axes and all continuous coordinate–height
tilts), there exists a safe vector in `U_safe` that STRICTLY beats every guilty vector in `U_guilty`. -/
theorem thm1_all_svd_and_tilts_strictly_safe_U {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : 8 ≤ Fintype.card F) (ℓ : F →+ ZMod 2) (α : F)
    (ord : F × F ≃ Fin (Fintype.card F ^ 2)) (M : ℕ)
    (i : Thm1Coord F) (a b : ℝ)
    (hw : (a • Pi.single Thm1Coord.vert (1 : ℝ) + b • Pi.single i (1 : ℝ)) ≠ 0) :
    let w : Thm1Coord F → ℝ := a • Pi.single Thm1Coord.vert (1 : ℝ) + b • Pi.single i (1 : ℝ)
    ∃ s : Thm1SafeIdx F, ∀ g : Thm1GuiltyIdx F M,
      dotR w (thm1U ℓ α ord M (Sum.inr g)) < dotR w (thm1U ℓ α ord M (Sum.inl s)) := by
  intro w
  have hp := thm1_params_sq hq
  have hq2 : 2 ≤ Fintype.card F := by omega
  have hqR : (8 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq
  have hd1 : 1 ≤ Fintype.card F ^ 2 := by nlinarith
  have hdd1 : (0 : ℝ) < (Fintype.card F : ℝ) ^ 2 - 1 := by nlinarith
  have hcgpos : 0 < thm1_cg (Fintype.card F) := hp.2.2.2.1
  have hrgpos : 0 < thm1_rg (Fintype.card F) := Real.sqrt_pos.2 (by positivity)
  have hcg_lt : thm1_cg (Fintype.card F) < 1 / 3 := by
    have : thm1_cg (Fintype.card F) ^ 2 < (1 / 3 : ℝ) ^ 2 := by nlinarith [hp.2.2.2.2.1]
    nlinarith [hp.2.2.2.1]
  have hcnp_gt : (9 / 10 : ℝ) < thm1_cnp (Fintype.card F) := by
    dsimp [thm1_cnp, thm1_epsnp]
    have h1 : (81 / 100 : ℝ) < 1 - (thm1_cg (Fintype.card F) / 8) ^ 2 := by nlinarith [hp.2.2.2.2.1]
    calc (9 / 10 : ℝ) = Real.sqrt (81 / 100) := by
          rw [show (81 / 100 : ℝ) = (9 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ < Real.sqrt (1 - (thm1_cg (Fintype.card F) / 8) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) h1
  have heps_pos : 0 < thm1_epsnp (Fintype.card F) := by dsimp [thm1_epsnp]; linarith
  have hrlow_pos : 0 < thm1_rlow (Fintype.card F) := by
    dsimp [thm1_rlow, thm1_clow]
    exact Real.sqrt_pos.2 (by nlinarith [hp.2.2.2.2.1])
  have hdot : ∀ u : Thm1Coord F → ℝ, dotR w u = a * u Thm1Coord.vert + b * u i := by
    intro u
    simp only [dotR, w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
    simp only [mul_assoc, ← Finset.mul_sum, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [hdot]
  cases i with
  | vert =>
    have hab : a + b ≠ 0 := by
      intro h
      apply hw; ext c; cases c <;> simp; linarith
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · refine ⟨Thm1SafeIdx.low true, fun g => ?_⟩
      simp only [thm1U, thm1SafeVec, thm1GuiltyVec, ite_true, thm1_clow]
      nlinarith only [hlt, hcgpos]
    · refine ⟨Thm1SafeIdx.np true, fun g => ?_⟩
      simp only [thm1U, thm1SafeVec, thm1GuiltyVec, ite_true]
      nlinarith only [hgt, hcg_lt, hcnp_gt]
  | aux1 =>
    have hab : a ≠ 0 ∨ b ≠ 0 := by
      by_contra h; push Not at h; apply hw; ext c; cases c <;> simp [h.1, h.2]
    rcases lt_or_ge a 0 with ha_neg | ha_nn
    · refine ⟨Thm1SafeIdx.low (decide (0 ≤ b)), fun g => ?_⟩
      simp only [thm1U, thm1SafeVec, thm1GuiltyVec, ite_true, reduceCtorEq, ite_false,
        mul_zero, add_zero, thm1_clow]
      have hb_nn : 0 ≤ b * (bsign (decide (0 ≤ b)) * thm1_rlow (Fintype.card F)) := by
        by_cases hb : 0 ≤ b
        · simp only [hb, decide_true, bsign, ite_true, one_mul]
          exact mul_nonneg hb hrlow_pos.le
        · rw [decide_eq_false hb]; simp only [bsign, Bool.false_eq_true, ite_false]
          nlinarith only [lt_of_not_ge hb, hrlow_pos]
      nlinarith only [ha_neg, hcgpos, hb_nn]
    · by_cases ha0 : a = 0
      · subst ha0
        have hbne : b ≠ 0 := hab.resolve_left (not_not.2 rfl)
        refine ⟨Thm1SafeIdx.low (decide (0 ≤ b)), fun g => ?_⟩
        simp only [thm1U, thm1SafeVec, thm1GuiltyVec, ite_true, reduceCtorEq, ite_false,
          zero_mul, mul_zero, zero_add]
        by_cases hb : 0 ≤ b
        · simp only [hb, decide_true, bsign, ite_true, one_mul]
          exact mul_pos (lt_of_le_of_ne hb hbne.symm) hrlow_pos
        · rw [decide_eq_false hb]; simp only [bsign, Bool.false_eq_true, ite_false]
          nlinarith only [lt_of_not_ge hb, hrlow_pos]
      · have ha_pos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha0)
        refine ⟨Thm1SafeIdx.np true, fun g => ?_⟩
        simp only [thm1U, thm1SafeVec, thm1GuiltyVec, ite_true, reduceCtorEq, ite_false,
          mul_zero, add_zero]
        nlinarith only [ha_pos, hcg_lt, hcnp_gt]
  | aux2 =>
    have hab : a ≠ 0 ∨ b ≠ 0 := by
      by_contra h; push Not at h; apply hw; ext c; cases c <;> simp [h.1, h.2]
    rcases lt_or_ge a 0 with ha_neg | ha_nn
    · refine ⟨Thm1SafeIdx.low true, fun g => ?_⟩
      simp only [thm1U, thm1SafeVec, thm1GuiltyVec, ite_true, reduceCtorEq, ite_false,
        mul_zero, add_zero, thm1_clow]
      nlinarith only [ha_neg, hcgpos]
    · by_cases ha0 : a = 0
      · subst ha0
        have hbne : b ≠ 0 := hab.resolve_left (not_not.2 rfl)
        refine ⟨Thm1SafeIdx.np (decide (0 ≤ b)), fun g => ?_⟩
        simp only [thm1U, thm1SafeVec, thm1GuiltyVec, ite_true, reduceCtorEq, ite_false,
          zero_mul, mul_zero, zero_add]
        by_cases hb : 0 ≤ b
        · simp only [hb, decide_true, bsign, ite_true, one_mul]
          exact mul_pos (lt_of_le_of_ne hb hbne.symm) heps_pos
        · rw [decide_eq_false hb]; simp only [bsign, Bool.false_eq_true, ite_false]
          nlinarith only [lt_of_not_ge hb, heps_pos]
      · have ha_pos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha0)
        refine ⟨Thm1SafeIdx.np (decide (0 ≤ b)), fun g => ?_⟩
        simp only [thm1U, thm1SafeVec, thm1GuiltyVec, ite_true, reduceCtorEq, ite_false,
          mul_zero, add_zero]
        have hb_nn : 0 ≤ b * (bsign (decide (0 ≤ b)) * thm1_epsnp (Fintype.card F)) := by
          by_cases hb : 0 ≤ b
          · simp only [hb, decide_true, bsign, ite_true, one_mul]
            exact mul_nonneg hb heps_pos.le
          · rw [decide_eq_false hb]; simp only [bsign, Bool.false_eq_true, ite_false]
            nlinarith only [lt_of_not_ge hb, heps_pos]
        nlinarith only [ha_pos, hcg_lt, hcnp_gt, hb_nn]
  | mub xy =>
    have hab : a ≠ 0 ∨ b ≠ 0 := by
      by_contra h; push Not at h; apply hw; ext c; cases c <;> simp [h.1, h.2]
    have hsk := thm1_csk_bounds hd1 (ord xy).isLt
    have hrg_div_lt : thm1_rg (Fintype.card F) / Real.sqrt ((Fintype.card F : ℝ) ^ 2 - 1) < 1 / 7 := by
      have h1 : (thm1_rg (Fintype.card F) / Real.sqrt ((Fintype.card F : ℝ) ^ 2 - 1)) ^ 2 < (1 / 7 : ℝ) ^ 2 := by
        rw [div_pow, Real.sq_sqrt hdd1.le, hp.2.1]
        have hrg_lt1 : (Fintype.card F : ℝ) / ((Fintype.card F : ℝ) + 4 / 5) < 1 :=
          (div_lt_one (by linarith)).2 (by linarith)
        have hd63 : (63 : ℝ) ≤ (Fintype.card F : ℝ) ^ 2 - 1 := by nlinarith
        calc ((Fintype.card F : ℝ) / ((Fintype.card F : ℝ) + 4 / 5)) / ((Fintype.card F : ℝ) ^ 2 - 1)
            < 1 / ((Fintype.card F : ℝ) ^ 2 - 1) := div_lt_div_of_pos_right hrg_lt1 hdd1
          _ ≤ 1 / 63 := one_div_le_one_div_of_le (by norm_num) hd63
          _ < (1 / 7 : ℝ) ^ 2 := by norm_num
      nlinarith [div_nonneg hrgpos.le (Real.sqrt_nonneg ((Fintype.card F : ℝ) ^ 2 - 1))]
    have hgu_le : ∀ g : Thm1GuiltyIdx F M,
        b * (thm1_rg (Fintype.card F) * centeredMubA ℓ α xy g.1) ≤
          |b| * (thm1_rg (Fintype.card F) / Real.sqrt ((Fintype.card F : ℝ) ^ 2 - 1)) := by
      intro g
      by_cases h0 : xy = (0, 0)
      · rw [h0, lemma1B_row_zero_A, mul_zero, mul_zero]
        positivity
      · have h1 := le_abs_self (b * (thm1_rg (Fintype.card F) * centeredMubA ℓ α xy g.1))
        rw [abs_mul, abs_mul, abs_of_pos hrgpos, lemma1B_entry_abs_A hq2 ℓ α h0 g.1] at h1
        have h2 : |b| * (thm1_rg (Fintype.card F) * (1 / Real.sqrt ((Fintype.card F : ℝ) ^ 2 - 1))) =
            |b| * (thm1_rg (Fintype.card F) / Real.sqrt ((Fintype.card F : ℝ) ^ 2 - 1)) := by ring
        linarith
    have hbs : b * bsign (decide (0 ≤ b)) = |b| := by
      by_cases hb : 0 ≤ b
      · simp [hb, bsign, abs_of_nonneg hb]
      · simp [hb, bsign, abs_of_neg (lt_of_not_ge hb)]
    rcases lt_or_ge a 0 with ha_neg | ha_nn
    · -- Case `a < 0`: set `s = -a > 0`; split at `|b| / s < 17/10` (`low`) vs `≥ 17/10` (`ring`)!
      set s : ℝ := -a
      have hs : 0 < s := by linarith
      by_cases h0 : xy = (0, 0)
      · refine ⟨Thm1SafeIdx.low true, fun g => ?_⟩
        simp only [thm1U, thm1SafeVec, thm1GuiltyVec, ite_true, reduceCtorEq, ite_false,
          mul_zero, add_zero, h0, lemma1B_row_zero_A, thm1_clow]
        nlinarith
      · by_cases hrat : |b| < (17 / 10 : ℝ) * s
        · refine ⟨Thm1SafeIdx.low true, fun g => ?_⟩
          simp only [thm1U, thm1SafeVec, thm1GuiltyVec, ite_true, reduceCtorEq, ite_false,
            mul_zero, add_zero, thm1_clow]
          -- Need `a c_g + |b| r_g / √(d-1) < a c_g / 4`, i.e., `|b| r_g / √(d-1) < (3/4) s c_g`
          -- Since `|b| < (17/10) s`, sufficient that `(17/10) r_g / √(d-1) ≤ (3/4) c_g`!
          -- Check squares: `(17/10)^2 / (q^2 - 1) = 2.89 / (q^2-1)` vs `(9/16) (0.8 / q) = 0.45 / q`:
          -- `2.89 q ≤ 0.45 (q^2 - 1)` holds for `q ≥ 8`: `23.12 ≤ 28.35`!
          have hslope : (17 / 10 : ℝ) * (thm1_rg (Fintype.card F) /
              Real.sqrt ((Fintype.card F : ℝ) ^ 2 - 1)) < (3 / 4 : ℝ) * thm1_cg (Fintype.card F) := by
            have hsq_lt : ((17 / 10 : ℝ) * (thm1_rg (Fintype.card F) /
                Real.sqrt ((Fintype.card F : ℝ) ^ 2 - 1))) ^ 2 <
                ((3 / 4 : ℝ) * thm1_cg (Fintype.card F)) ^ 2 := by
              rw [mul_pow, mul_pow, div_pow (thm1_rg (Fintype.card F)), Real.sq_sqrt hdd1.le, hp.1, hp.2.1]
              have hden : (0 : ℝ) < (Fintype.card F : ℝ) + 4 / 5 := by linarith
              have hpoly : (289 / 100 : ℝ) * (Fintype.card F : ℝ) <
                  (9 / 20 : ℝ) * ((Fintype.card F : ℝ) ^ 2 - 1) := by nlinarith only [hqR]
              have h1 := div_lt_div_of_pos_right hpoly (by positivity : (0 : ℝ) < ((Fintype.card F : ℝ) + 4 / 5) * ((Fintype.card F : ℝ) ^ 2 - 1))
              have hL : (17 / 10 : ℝ) ^ 2 * ((Fintype.card F : ℝ) / ((Fintype.card F : ℝ) + 4 / 5) /
                  ((Fintype.card F : ℝ) ^ 2 - 1)) =
                  (289 / 100 : ℝ) * (Fintype.card F : ℝ) /
                  (((Fintype.card F : ℝ) + 4 / 5) * ((Fintype.card F : ℝ) ^ 2 - 1)) := by
                field_simp [hden.ne', hdd1.ne']; ring
              have hR : (3 / 4 : ℝ) ^ 2 * ((4 / 5 : ℝ) / ((Fintype.card F : ℝ) + 4 / 5)) =
                  ((9 / 20 : ℝ) * ((Fintype.card F : ℝ) ^ 2 - 1)) /
                  (((Fintype.card F : ℝ) + 4 / 5) * ((Fintype.card F : ℝ) ^ 2 - 1)) := by
                field_simp [hden.ne', hdd1.ne']; ring
              linarith
            have hnn_lhs : 0 ≤ (17 / 10 : ℝ) * (thm1_rg (Fintype.card F) /
                Real.sqrt ((Fintype.card F : ℝ) ^ 2 - 1)) :=
              mul_nonneg (by norm_num) (div_nonneg hrgpos.le (Real.sqrt_nonneg _))
            nlinarith only [hsq_lt, hcgpos, hnn_lhs]
          have hbg := hgu_le g
          have hterm : |b| * (thm1_rg (Fintype.card F) / Real.sqrt ((Fintype.card F : ℝ) ^ 2 - 1)) <
              (3 / 4 : ℝ) * s * thm1_cg (Fintype.card F) := by
            calc |b| * (thm1_rg (Fintype.card F) / Real.sqrt ((Fintype.card F : ℝ) ^ 2 - 1))
                < ((17 / 10 : ℝ) * s) * (thm1_rg (Fintype.card F) / Real.sqrt ((Fintype.card F : ℝ) ^ 2 - 1)) :=
                  mul_lt_mul_of_pos_right hrat (by positivity)
              _ = s * ((17 / 10 : ℝ) * (thm1_rg (Fintype.card F) / Real.sqrt ((Fintype.card F : ℝ) ^ 2 - 1))) := by ring
              _ < s * ((3 / 4 : ℝ) * thm1_cg (Fintype.card F)) := mul_lt_mul_of_pos_left hslope hs
              _ = (3 / 4 : ℝ) * s * thm1_cg (Fintype.card F) := by ring
          linarith
        · -- `|b| ≥ (17/10) s`: `ring xy` strictly beats every guilty vector!
          push Not at hrat
          refine ⟨Thm1SafeIdx.ring xy (decide (0 ≤ b)), fun g => ?_⟩
          simp only [thm1U, thm1SafeVec, thm1GuiltyVec, ite_true, reduceCtorEq, ite_false]
          have hring_val : b * (bsign (decide (0 ≤ b)) * thm1_rsk (Fintype.card F ^ 2) (ord xy : ℕ)) =
              |b| * thm1_rsk (Fintype.card F ^ 2) (ord xy : ℕ) := by
            rw [← mul_assoc, hbs]
          rw [hring_val]
          have hbg := hgu_le g
          -- Need `a c_g + |b| * (1/7) < a c_sk + |b| * (3/5)`, i.e., `s (c_sk - c_g) < |b| (3/5 - 1/7)`
          -- Since `c_sk < 4/5`, `c_g > 0`, `s (c_sk - c_g) < (4/5) s`, while `|b| (16/35) ≥ (17/10)*(16/35) s = (136/175) s`...
          -- Wait: `136/175 = 0.777`, whereas `4/5 - c_g`? Even tighter: `r_g / √(d-1) ≤ 1/√63 < 1/7.9 = 10/79`!
          -- Check `(3/5 - 10/79) * (17/10) = (187/395) * 1.7 = 0.8048 > 0.8 = 4/5`!!
          have hrg_tight : thm1_rg (Fintype.card F) / Real.sqrt ((Fintype.card F : ℝ) ^ 2 - 1) < 10 / 79 := by
            have hsq_lt : (thm1_rg (Fintype.card F) / Real.sqrt ((Fintype.card F : ℝ) ^ 2 - 1)) ^ 2 <
                (10 / 79 : ℝ) ^ 2 := by
              rw [div_pow, Real.sq_sqrt hdd1.le, hp.2.1]
              have hrg_lt1 : (Fintype.card F : ℝ) / ((Fintype.card F : ℝ) + 4 / 5) < 1 :=
                (div_lt_one (by linarith)).2 (by linarith)
              have hd63 : (63 : ℝ) ≤ (Fintype.card F : ℝ) ^ 2 - 1 := by nlinarith only [hqR]
              calc ((Fintype.card F : ℝ) / ((Fintype.card F : ℝ) + 4 / 5)) / ((Fintype.card F : ℝ) ^ 2 - 1)
                  < 1 / ((Fintype.card F : ℝ) ^ 2 - 1) := div_lt_div_of_pos_right hrg_lt1 hdd1
                _ ≤ 1 / 63 := one_div_le_one_div_of_le (by norm_num) hd63
                _ < (10 / 79 : ℝ) ^ 2 := by norm_num
            have hnn_t : 0 ≤ thm1_rg (Fintype.card F) / Real.sqrt ((Fintype.card F : ℝ) ^ 2 - 1) :=
              div_nonneg hrgpos.le (Real.sqrt_nonneg _)
            nlinarith only [hsq_lt, hnn_t]
          have hbpos : 0 < |b| := by linarith
          nlinarith only [hbg, hrg_tight, hbpos, hrat, hs, hcgpos, hsk.2.1, hsk.2.2.1]
    · -- Case `a ≥ 0`: `ring xy` strictly beats every guilty vector!
      refine ⟨Thm1SafeIdx.ring xy (decide (0 ≤ b)), fun g => ?_⟩
      simp only [thm1U, thm1SafeVec, thm1GuiltyVec, ite_true, reduceCtorEq, ite_false]
      have hring_val : b * (bsign (decide (0 ≤ b)) * thm1_rsk (Fintype.card F ^ 2) (ord xy : ℕ)) =
          |b| * thm1_rsk (Fintype.card F ^ 2) (ord xy : ℕ) := by
        rw [← mul_assoc, hbs]
      rw [hring_val]
      have hbg := hgu_le g
      rcases hab with hane | hbne
      · have hapos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm hane)
        nlinarith only [hbg, hrg_div_lt, hcg_lt, hapos, hsk.1, hsk.2.2.1, abs_nonneg b]
      · have hbpos : 0 < |b| := abs_pos.2 hbne
        nlinarith only [hbg, hrg_div_lt, hcg_lt, ha_nn, hbpos, hsk.1, hsk.2.2.1]

/-- Class-symmetry predicate on a probability distribution `p` over `Thm1CloudIdx F M`:
equal mass on opposite safe pairs and equal mass on all `2dM` guilty vectors. -/
structure IsClassSymmetric {F : Type*} [Fintype F] {M : ℕ} (p : Thm1CloudIdx F M → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ p i
  sum_one : ∑ i : Thm1CloudIdx F M, p i = 1
  np_sym : p (Sum.inl (Thm1SafeIdx.np true)) = p (Sum.inl (Thm1SafeIdx.np false))
  low_sym : p (Sum.inl (Thm1SafeIdx.low true)) = p (Sum.inl (Thm1SafeIdx.low false))
  ring_sym : ∀ xy, p (Sum.inl (Thm1SafeIdx.ring xy true)) = p (Sum.inl (Thm1SafeIdx.ring xy false))
  guilty_const : ∀ g1 g2 : Thm1GuiltyIdx F M, p (Sum.inr g1) = p (Sum.inr g2)

/-- Weighted mean vector `𝔼_p[u]` of a cloud `U` under distribution `p`. -/
def cloudMean {ι κ : Type*} [Fintype ι] (p : ι → ℝ) (U : ι → (κ → ℝ)) : κ → ℝ :=
  fun c => ∑ i : ι, p i * U i c

/-- Under any class-symmetric distribution on `U` (resp. `V`), the mean vector is a strictly
positive scalar multiple of `e_vert` (`≥ c_low > 0`). -/
theorem thm1_classSym_mean_vertical_U {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ∀ x : F, x + x = 0) (hq : 8 ≤ Fintype.card F)
    (ℓ : F →+ ZMod 2) (hℓ : ∃ z : F, ℓ z ≠ 0) (α : F)
    (ord : F × F ≃ Fin (Fintype.card F ^ 2)) (M : ℕ) (hM : 1 ≤ M)
    (p : Thm1CloudIdx F M → ℝ) (hp : IsClassSymmetric p) :
    (∀ c : Thm1Coord F, c ≠ Thm1Coord.vert → cloudMean p (thm1U ℓ α ord M) c = 0) ∧
    thm1_clow (Fintype.card F) ≤ cloudMean p (thm1U ℓ α ord M) Thm1Coord.vert := by
  have hparams := thm1_params_sq hq
  have hd1 : 1 ≤ Fintype.card F ^ 2 := by nlinarith
  have hcgpos : 0 < thm1_cg (Fintype.card F) := hparams.2.2.2.1
  have hcnp_gt : thm1_clow (Fintype.card F) ≤ thm1_cnp (Fintype.card F) := by
    have h1 := thm1_np_low_margin hq
    have hcg2 := hparams.2.2.2.2.1
    have hcnp9 : (9 / 10 : ℝ) < thm1_cnp (Fintype.card F) := by
      dsimp [thm1_cnp, thm1_epsnp]
      calc (9 / 10 : ℝ) = Real.sqrt (81 / 100) := by
            rw [show (81 / 100 : ℝ) = (9 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        _ < Real.sqrt (1 - (thm1_cg (Fintype.card F) / 8) ^ 2) :=
            Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
    dsimp [thm1_clow]; nlinarith
  let g0 : Thm1GuiltyIdx F M := ((0, 0), ⟨0, by omega⟩)
  constructor
  · intro c hc
    dsimp [cloudMean]
    rw [Fintype.sum_sum_type, sum_thm1SafeIdx]
    have hgu : ∀ g : Thm1GuiltyIdx F M, p (Sum.inr g) = p (Sum.inr g0) :=
      fun g => hp.guilty_const g g0
    cases c with
    | vert => exact (hc rfl).elim
    | aux1 =>
      simp only [thm1U, thm1SafeVec, thm1GuiltyVec, ite_true, reduceCtorEq, ite_false,
        mul_zero, add_zero, Finset.sum_const_zero, bsign]
      rw [hp.low_sym]; ring
    | aux2 =>
      simp only [thm1U, thm1SafeVec, thm1GuiltyVec, ite_true, reduceCtorEq, ite_false,
        mul_zero, add_zero, Finset.sum_const_zero, bsign]
      rw [hp.np_sym]; ring
    | mub xy =>
      simp only [thm1U, thm1SafeVec, thm1GuiltyVec, ite_true, reduceCtorEq, ite_false,
        mul_zero, add_zero, bsign]
      have hring : ∑ xy' : F × F,
          (p (Sum.inl (Thm1SafeIdx.ring xy' true)) *
            (if Thm1Coord.mub xy = Thm1Coord.mub xy' then
              1 * thm1_rsk (Fintype.card F ^ 2) (ord xy' : ℕ) else 0) +
           p (Sum.inl (Thm1SafeIdx.ring xy' false)) *
            (if Thm1Coord.mub xy = Thm1Coord.mub xy' then
              -1 * thm1_rsk (Fintype.card F ^ 2) (ord xy' : ℕ) else 0)) = 0 := by
        refine Finset.sum_eq_zero fun xy' _ => ?_
        rw [hp.ring_sym xy']
        split_ifs <;> ring
      have hgu_sum : ∑ g : Thm1GuiltyIdx F M,
          p (Sum.inr g) * (thm1_rg (Fintype.card F) * centeredMubA ℓ α xy g.1) = 0 := by
        rw [Fintype.sum_prod_type]
        simp_rw [fun ab m => hgu (ab, m)]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hrew : ∀ ab : F × F,
            (2 * M : ℝ) * (p (Sum.inr g0) * (thm1_rg (Fintype.card F) * centeredMubA ℓ α xy ab)) =
            ((2 * M : ℝ) * p (Sum.inr g0) * thm1_rg (Fintype.card F)) * centeredMubA ℓ α xy ab :=
          fun _ => by ring
        simp_rw [Nat.cast_mul, Nat.cast_ofNat, hrew, ← Finset.mul_sum,
          lemma1B_zero_mean_A hchar ℓ hℓ α xy, mul_zero]
      rw [hring, hgu_sum]; ring
  · -- Lower bound on vertical coordinate: every vector has `u_vert ≥ c_low`
    have hge : ∀ i : Thm1CloudIdx F M, thm1_clow (Fintype.card F) ≤ thm1U ℓ α ord M i Thm1Coord.vert := by
      intro i
      cases i with
      | inl s =>
        cases s with
        | np b => simp [thm1U, thm1SafeVec]; exact hcnp_gt
        | low b => simp [thm1U, thm1SafeVec]
        | ring xy b =>
          simp only [thm1U, thm1SafeVec, ite_true]
          have hsk := (thm1_csk_bounds hd1 (ord xy).isLt).1
          dsimp [thm1_clow]; nlinarith [hparams.2.2.2.2.1]
      | inr g =>
        simp only [thm1U, thm1GuiltyVec]
        dsimp [thm1_clow]; linarith
    calc thm1_clow (Fintype.card F)
        = (∑ i : Thm1CloudIdx F M, p i) * thm1_clow (Fintype.card F) := by rw [hp.sum_one, one_mul]
      _ = ∑ i : Thm1CloudIdx F M, p i * thm1_clow (Fintype.card F) := Finset.sum_mul ..
      _ ≤ ∑ i : Thm1CloudIdx F M, p i * thm1U ℓ α ord M i Thm1Coord.vert :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hge i) (hp.nonneg i)

theorem thm1_classSym_mean_vertical_V {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ∀ x : F, x + x = 0) (hq : 8 ≤ Fintype.card F)
    (ℓ : F →+ ZMod 2) (hℓ : ∃ z : F, ℓ z ≠ 0) (β : F)
    (ord : F × F ≃ Fin (Fintype.card F ^ 2)) (M : ℕ) (hM : 1 ≤ M)
    (qdist : Thm1CloudIdx F M → ℝ) (hqd : IsClassSymmetric qdist) :
    (∀ c : Thm1Coord F, c ≠ Thm1Coord.vert → cloudMean qdist (thm1V ℓ β ord M) c = 0) ∧
    thm1_clow (Fintype.card F) ≤ cloudMean qdist (thm1V ℓ β ord M) Thm1Coord.vert := by
  have hparams := thm1_params_sq hq
  have hd1 : 1 ≤ Fintype.card F ^ 2 := by nlinarith
  have hcgpos : 0 < thm1_cg (Fintype.card F) := hparams.2.2.2.1
  have hcnp_gt : thm1_clow (Fintype.card F) ≤ thm1_cnp (Fintype.card F) := by
    have hcnp9 : (9 / 10 : ℝ) < thm1_cnp (Fintype.card F) := by
      dsimp [thm1_cnp, thm1_epsnp]
      calc (9 / 10 : ℝ) = Real.sqrt (81 / 100) := by
            rw [show (81 / 100 : ℝ) = (9 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        _ < Real.sqrt (1 - (thm1_cg (Fintype.card F) / 8) ^ 2) :=
            Real.sqrt_lt_sqrt (by norm_num) (by nlinarith [hparams.2.2.2.2.1])
    dsimp [thm1_clow]; nlinarith [hparams.2.2.2.2.1]
  let g0 : Thm1GuiltyIdx F M := ((0, 0), ⟨0, by omega⟩)
  constructor
  · intro c hc
    dsimp [cloudMean]
    rw [Fintype.sum_sum_type, sum_thm1SafeIdx]
    have hgu : ∀ g : Thm1GuiltyIdx F M, qdist (Sum.inr g) = qdist (Sum.inr g0) :=
      fun g => hqd.guilty_const g g0
    cases c with
    | vert => exact (hc rfl).elim
    | aux1 =>
      simp only [thm1V, thm1SafeVec, thm1GuiltyVec, ite_true, reduceCtorEq, ite_false,
        mul_zero, add_zero, Finset.sum_const_zero, bsign]
      rw [hqd.np_sym]; ring
    | aux2 =>
      simp only [thm1V, thm1SafeVec, thm1GuiltyVec, ite_true, reduceCtorEq, ite_false,
        mul_zero, add_zero, Finset.sum_const_zero, bsign]
      rw [hqd.low_sym]; ring
    | mub xy =>
      simp only [thm1V, thm1SafeVec, thm1GuiltyVec, ite_true, reduceCtorEq, ite_false,
        mul_zero, add_zero, bsign]
      have hring : ∑ xy' : F × F,
          (qdist (Sum.inl (Thm1SafeIdx.ring xy' true)) *
            (if Thm1Coord.mub xy = Thm1Coord.mub xy' then
              1 * thm1_rsk (Fintype.card F ^ 2) (ord xy' : ℕ) else 0) +
           qdist (Sum.inl (Thm1SafeIdx.ring xy' false)) *
            (if Thm1Coord.mub xy = Thm1Coord.mub xy' then
              -1 * thm1_rsk (Fintype.card F ^ 2) (ord xy' : ℕ) else 0)) = 0 := by
        refine Finset.sum_eq_zero fun xy' _ => ?_
        rw [hqd.ring_sym xy']
        split_ifs <;> ring
      have hgu_sum : ∑ g : Thm1GuiltyIdx F M,
          qdist (Sum.inr g) * (thm1_rg (Fintype.card F) * centeredMubB ℓ β xy g.1) = 0 := by
        rw [Fintype.sum_prod_type]
        simp_rw [fun ab m => hgu (ab, m)]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hrew : ∀ ab : F × F,
            (2 * M : ℝ) * (qdist (Sum.inr g0) * (thm1_rg (Fintype.card F) * centeredMubB ℓ β xy ab)) =
            ((2 * M : ℝ) * qdist (Sum.inr g0) * thm1_rg (Fintype.card F)) * centeredMubB ℓ β xy ab :=
          fun _ => by ring
        simp_rw [Nat.cast_mul, Nat.cast_ofNat, hrew, ← Finset.mul_sum,
          lemma1B_zero_mean_B hchar ℓ hℓ β xy, mul_zero]
      rw [hring, hgu_sum]; ring
  · have hge : ∀ i : Thm1CloudIdx F M, thm1_clow (Fintype.card F) ≤ thm1V ℓ β ord M i Thm1Coord.vert := by
      intro i
      cases i with
      | inl s =>
        cases s with
        | np b => simp [thm1V, thm1SafeVec]; exact hcnp_gt
        | low b => simp [thm1V, thm1SafeVec]
        | ring xy b =>
          simp only [thm1V, thm1SafeVec, ite_true]
          have hsk := (thm1_csk_bounds hd1 (ord xy).isLt).1
          dsimp [thm1_clow]; nlinarith [hparams.2.2.2.2.1]
      | inr g =>
        simp only [thm1V, thm1GuiltyVec]
        dsimp [thm1_clow]; linarith
    calc thm1_clow (Fintype.card F)
        = (∑ i : Thm1CloudIdx F M, qdist i) * thm1_clow (Fintype.card F) := by
          rw [hqd.sum_one, one_mul]
      _ = ∑ i : Thm1CloudIdx F M, qdist i * thm1_clow (Fintype.card F) := Finset.sum_mul ..
      _ ≤ ∑ i : Thm1CloudIdx F M, qdist i * thm1V ℓ β ord M i Thm1Coord.vert :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hge i) (hqd.nonneg i)

/-- Single MWU reweighting step `p'(i) = p(i) f(⟪u_i, v̄⟫) / Z` for any positive scalar function `f`. -/
noncomputable def mwuStep {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → ℝ) (U : ι → (κ → ℝ)) (vbar : κ → ℝ) (f : ℝ → ℝ) : ι → ℝ :=
  let Z := ∑ i : ι, p i * f (dotR (U i) vbar)
  fun i => (p i * f (dotR (U i) vbar)) / Z

/-- Uniform distribution on `Thm1CloudIdx F M` is class-symmetric. -/
theorem thm1_uniform_classSym {F : Type*} [Fintype F] (M : ℕ) :
    IsClassSymmetric (fun _ : Thm1CloudIdx F M => (1 : ℝ) / (Fintype.card (Thm1CloudIdx F M) : ℝ)) := by
  have hpos : (0 : ℝ) < (Fintype.card (Thm1CloudIdx F M) : ℝ) := by
    rw [Fintype.card_sum, card_thm1SafeIdx]; positivity
  refine ⟨fun _ => by positivity, ?_, rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div, div_self hpos.ne']

/-- Class symmetry is preserved by any positive MWU reweighting step against a vertical mean. -/
theorem thm1_mwuStep_preserves_classSym_U {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (ℓ : F →+ ZMod 2) (α : F) (ord : F × F ≃ Fin (Fintype.card F ^ 2)) (M : ℕ)
    (p : Thm1CloudIdx F M → ℝ) (hp : IsClassSymmetric p)
    (vbar : Thm1Coord F → ℝ) (hv : ∀ c, c ≠ Thm1Coord.vert → vbar c = 0)
    (f : ℝ → ℝ) (hf : ∀ x, 0 < f x) :
    IsClassSymmetric (mwuStep p (thm1U ℓ α ord M) vbar f) := by
  have hdot : ∀ i : Thm1CloudIdx F M,
      dotR (thm1U ℓ α ord M i) vbar = thm1U ℓ α ord M i Thm1Coord.vert * vbar Thm1Coord.vert := by
    intro i
    simp only [dotR, sum_thm1Coord]
    rw [hv Thm1Coord.aux1 (by intro h; cases h), hv Thm1Coord.aux2 (by intro h; cases h),
      mul_zero, mul_zero, add_zero, add_zero]
    have hsum : ∑ xy : F × F, thm1U ℓ α ord M i (Thm1Coord.mub xy) * vbar (Thm1Coord.mub xy) = 0 :=
      Finset.sum_eq_zero fun xy _ => by rw [hv (Thm1Coord.mub xy) (by intro h; cases h), mul_zero]
    rw [hsum, add_zero]
  have hZpos : 0 < ∑ i : Thm1CloudIdx F M, p i * f (dotR (thm1U ℓ α ord M i) vbar) := by
    have hex : ∃ i : Thm1CloudIdx F M, 0 < p i := by
      by_contra h
      push Not at h
      have h0 : ∑ i : Thm1CloudIdx F M, p i ≤ 0 :=
        Finset.sum_nonpos fun i _ => h i
      linarith [hp.sum_one]
    obtain ⟨i0, hi0⟩ := hex
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hp.nonneg i) (hf _).le)
      ⟨i0, Finset.mem_univ _, mul_pos hi0 (hf _)⟩
  refine ⟨fun i => div_nonneg (mul_nonneg (hp.nonneg i) (hf _).le) hZpos.le, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [mwuStep]
    rw [← Finset.sum_div, div_self hZpos.ne']
  · dsimp [mwuStep]; rw [hdot, hdot, hp.np_sym]; simp [thm1U, thm1SafeVec]
  · dsimp [mwuStep]; rw [hdot, hdot, hp.low_sym]; simp [thm1U, thm1SafeVec]
  · intro xy; dsimp [mwuStep]; rw [hdot, hdot, hp.ring_sym xy]; simp [thm1U, thm1SafeVec]
  · intro g1 g2; dsimp [mwuStep]; rw [hdot, hdot, hp.guilty_const g1 g2]; simp [thm1U, thm1GuiltyVec]

theorem thm1_mwuStep_preserves_classSym_V {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (ℓ : F →+ ZMod 2) (β : F) (ord : F × F ≃ Fin (Fintype.card F ^ 2)) (M : ℕ)
    (qdist : Thm1CloudIdx F M → ℝ) (hqd : IsClassSymmetric qdist)
    (ubar : Thm1Coord F → ℝ) (hu : ∀ c, c ≠ Thm1Coord.vert → ubar c = 0)
    (f : ℝ → ℝ) (hf : ∀ x, 0 < f x) :
    IsClassSymmetric (mwuStep qdist (thm1V ℓ β ord M) ubar f) := by
  have hdot : ∀ i : Thm1CloudIdx F M,
      dotR (thm1V ℓ β ord M i) ubar = thm1V ℓ β ord M i Thm1Coord.vert * ubar Thm1Coord.vert := by
    intro i
    simp only [dotR, sum_thm1Coord]
    rw [hu Thm1Coord.aux1 (by intro h; cases h), hu Thm1Coord.aux2 (by intro h; cases h),
      mul_zero, mul_zero, add_zero, add_zero]
    have hsum : ∑ xy : F × F, thm1V ℓ β ord M i (Thm1Coord.mub xy) * ubar (Thm1Coord.mub xy) = 0 :=
      Finset.sum_eq_zero fun xy _ => by rw [hu (Thm1Coord.mub xy) (by intro h; cases h), mul_zero]
    rw [hsum, add_zero]
  have hZpos : 0 < ∑ i : Thm1CloudIdx F M, qdist i * f (dotR (thm1V ℓ β ord M i) ubar) := by
    have hex : ∃ i : Thm1CloudIdx F M, 0 < qdist i := by
      by_contra h
      push Not at h
      have h0 : ∑ i : Thm1CloudIdx F M, qdist i ≤ 0 := Finset.sum_nonpos fun i _ => h i
      linarith [hqd.sum_one]
    obtain ⟨i0, hi0⟩ := hex
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hqd.nonneg i) (hf _).le)
      ⟨i0, Finset.mem_univ _, mul_pos hi0 (hf _)⟩
  refine ⟨fun i => div_nonneg (mul_nonneg (hqd.nonneg i) (hf _).le) hZpos.le, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [mwuStep]
    rw [← Finset.sum_div, div_self hZpos.ne']
  · dsimp [mwuStep]; rw [hdot, hdot, hqd.np_sym]; simp [thm1V, thm1SafeVec]
  · dsimp [mwuStep]; rw [hdot, hdot, hqd.low_sym]; simp [thm1V, thm1SafeVec]
  · intro xy; dsimp [mwuStep]; rw [hdot, hdot, hqd.ring_sym xy]; simp [thm1V, thm1SafeVec]
  · intro g1 g2; dsimp [mwuStep]; rw [hdot, hdot, hqd.guilty_const g1 g2]; simp [thm1V, thm1GuiltyVec]

/-- Simultaneous (when `alt = false`) or alternating (when `alt = true`) MWU trajectory starting
from the uniform distributions on `(U, V)` with arbitrary positive reweighting schedules `fU, fV`. -/
noncomputable def thm1MWU {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (ℓ : F →+ ZMod 2) (α β : F) (ord : F × F ≃ Fin (Fintype.card F ^ 2)) (M : ℕ)
    (alt : Bool) (fU fV : ℕ → ℝ → ℝ) :
    ℕ → (Thm1CloudIdx F M → ℝ) × (Thm1CloudIdx F M → ℝ)
  | 0 =>
      let unif : Thm1CloudIdx F M → ℝ := fun _ => (1 : ℝ) / (Fintype.card (Thm1CloudIdx F M) : ℝ)
      (unif, unif)
  | t + 1 =>
      let (p, q) := thm1MWU ℓ α β ord M alt fU fV t
      let vbar := cloudMean q (thm1V ℓ β ord M)
      let p' := mwuStep p (thm1U ℓ α ord M) vbar (fU t)
      let ubar := cloudMean (if alt then p' else p) (thm1U ℓ α ord M)
      let q' := mwuStep q (thm1V ℓ β ord M) ubar (fV t)
      (p', q')

/-- **Theorem 1(5) [WALL 1]:** `MeanCam` (`t = 0`) and `MWU` (both simultaneous and alternating,
with ANY positive reweighting functions `fU, fV`) stay trapped on the vertical axis for ALL
`t : ℕ`: the safe pair `low` strictly beats every guilty vector in minimizing `⟪·, v̄^(t)⟫` and
`⟪·, ū^(t)⟫`. -/
theorem thm1_meancam_and_mwu_trapped {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ∀ x : F, x + x = 0) (hq : 8 ≤ Fintype.card F)
    (ℓ : F →+ ZMod 2) (hℓ : ∃ z : F, ℓ z ≠ 0) (α β : F)
    (ord : F × F ≃ Fin (Fintype.card F ^ 2)) (M : ℕ) (hM : 1 ≤ M)
    (alt : Bool) (fU fV : ℕ → ℝ → ℝ)
    (hfU : ∀ t x, 0 < fU t x) (hfV : ∀ t x, 0 < fV t x) :
    ∀ t : ℕ,
      let (p, q) := thm1MWU ℓ α β ord M alt fU fV t
      let ubar := cloudMean p (thm1U ℓ α ord M)
      let vbar := cloudMean q (thm1V ℓ β ord M)
      (∀ c, c ≠ Thm1Coord.vert → ubar c = 0 ∧ vbar c = 0) ∧
      (∀ g : Thm1GuiltyIdx F M,
        dotR (thm1U ℓ α ord M (Sum.inl (Thm1SafeIdx.low true))) vbar <
          dotR (thm1U ℓ α ord M (Sum.inr g)) vbar) ∧
      (∀ g : Thm1GuiltyIdx F M,
        dotR (thm1V ℓ β ord M (Sum.inl (Thm1SafeIdx.low true))) ubar <
          dotR (thm1V ℓ β ord M (Sum.inr g)) ubar) := by
  have hsym : ∀ t : ℕ,
      IsClassSymmetric (thm1MWU ℓ α β ord M alt fU fV t).1 ∧
      IsClassSymmetric (thm1MWU ℓ α β ord M alt fU fV t).2 := by
    intro t
    induction t with
    | zero => exact ⟨thm1_uniform_classSym M, thm1_uniform_classSym M⟩
    | succ t ih =>
      rcases ih with ⟨hp, hq_sym⟩
      have hv := (thm1_classSym_mean_vertical_V hchar hq ℓ hℓ β ord M hM _ hq_sym).1
      have hp' := thm1_mwuStep_preserves_classSym_U ℓ α ord M _ hp _ hv (fU t) (hfU t)
      have hsrc : IsClassSymmetric (if alt then mwuStep (thm1MWU ℓ α β ord M alt fU fV t).1
          (thm1U ℓ α ord M) (cloudMean (thm1MWU ℓ α β ord M alt fU fV t).2 (thm1V ℓ β ord M)) (fU t)
          else (thm1MWU ℓ α β ord M alt fU fV t).1) := by
        cases alt <;> simpa using (by first | exact hp' | exact hp)
      have hu := (thm1_classSym_mean_vertical_U hchar hq ℓ hℓ α ord M hM _ hsrc).1
      have hq' := thm1_mwuStep_preserves_classSym_V ℓ β ord M _ hq_sym _ hu (fV t) (hfV t)
      exact ⟨hp', hq'⟩
  intro t
  rcases hsym t with ⟨hp, hq_sym⟩
  have hu := thm1_classSym_mean_vertical_U hchar hq ℓ hℓ α ord M hM _ hp
  have hv := thm1_classSym_mean_vertical_V hchar hq ℓ hℓ β ord M hM _ hq_sym
  have hcgpos : 0 < thm1_cg (Fintype.card F) := (thm1_params_sq hq).2.2.2.1
  have hclowpos : 0 < thm1_clow (Fintype.card F) := by dsimp [thm1_clow]; linarith
  have hdot_vert : ∀ (u v : Thm1Coord F → ℝ), (∀ c, c ≠ Thm1Coord.vert → v c = 0) →
      dotR u v = u Thm1Coord.vert * v Thm1Coord.vert := by
    intro u v hv0
    simp only [dotR, sum_thm1Coord]
    rw [hv0 Thm1Coord.aux1 (by intro h; cases h), hv0 Thm1Coord.aux2 (by intro h; cases h),
      mul_zero, mul_zero, add_zero, add_zero]
    have hsum : ∑ xy : F × F, u (Thm1Coord.mub xy) * v (Thm1Coord.mub xy) = 0 :=
      Finset.sum_eq_zero fun xy _ => by rw [hv0 (Thm1Coord.mub xy) (by intro h; cases h), mul_zero]
    rw [hsum, add_zero]
  refine ⟨fun c hc => ⟨hu.1 c hc, hv.1 c hc⟩, fun g => ?_, fun g => ?_⟩
  · rw [hdot_vert _ _ hv.1, hdot_vert _ _ hv.1]
    simp only [thm1U, thm1SafeVec, thm1GuiltyVec, ite_true, thm1_clow]
    nlinarith [hv.2]
  · rw [hdot_vert _ _ hu.1, hdot_vert _ _ hu.1]
    simp only [thm1V, thm1SafeVec, thm1GuiltyVec, ite_true, thm1_clow]
    nlinarith [hu.2]

/-! ## Section 2. [WALL 2] Oblivious Camera-Bank Exponential Lower Bound (`2^{Θ(√R)}`)
  (Lemma 2 & Theorem 2 via Exact Discrete Signed-MUB Double-Counting Union Bound) -/

/-- **Lemma 2 (Analytical Exponential Tail Bound) [WALL 2]:**
For every `d ≥ 2` and `t ∈ [0, 1)`, `(1 - t²)^{(d-2)/2} ≤ exp(-(d - 2) t² / 2)`. -/
theorem lemma2_spherical_cap_exp_bound (d : ℕ) (hd : 2 ≤ d) (t : ℝ) (ht1 : t ^ 2 < 1) :
    (1 - t ^ 2) ^ (((d : ℝ) - 2) / 2) ≤ Real.exp (-(((d : ℝ) - 2) * t ^ 2 / 2)) := by
  have hd2 : (0 : ℝ) ≤ ((d : ℝ) - 2) / 2 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hbase : 0 ≤ 1 - t ^ 2 := by linarith
  have hle : 1 - t ^ 2 ≤ Real.exp (-t ^ 2) := by
    linarith [Real.add_one_le_exp (-t ^ 2)]
  calc
    (1 - t ^ 2) ^ (((d : ℝ) - 2) / 2)
      ≤ (Real.exp (-t ^ 2)) ^ (((d : ℝ) - 2) / 2) :=
        Real.rpow_le_rpow hbase hle hd2
    _ = Real.exp ((-t ^ 2) * (((d : ℝ) - 2) / 2)) := (Real.exp_mul _ _).symm
    _ = Real.exp (-(((d : ℝ) - 2) * t ^ 2 / 2)) := by ring_nf

/-- Elementary hyperbolic sub-Gaussian inequality: `cosh x ≤ exp (x² / 2)` for all `x ∈ ℝ`. -/
theorem cosh_le_exp_half_sq (x : ℝ) : Real.cosh x ≤ Real.exp (x ^ 2 / 2) := by
  suffices hnonneg : ∀ y : ℝ, 0 ≤ y → Real.cosh y ≤ Real.exp (y ^ 2 / 2) by
    rcases le_or_gt 0 x with hx | hx
    · exact hnonneg x hx
    · have := hnonneg (-x) (by linarith)
      simpa [Real.cosh_neg] using this
  intro y hy
  -- Step 1: `sinh z ≤ z * cosh z` for all `z ≥ 0`
  have hsinh : ∀ z : ℝ, 0 ≤ z → Real.sinh z ≤ z * Real.cosh z := by
    intro z hz
    let g : ℝ → ℝ := fun t => t * Real.cosh t - Real.sinh t
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (t * Real.sinh t) t := by
      intro t
      have h1 : HasDerivAt (fun s => s * Real.cosh s) (1 * Real.cosh t + t * Real.sinh t) t :=
        (hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)
      have h2 := h1.sub (Real.hasDerivAt_sinh t)
      convert h2 using 1
      ring
    have hg_mono : MonotoneOn g (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (Differentiable.continuous fun t => (hg_deriv t).differentiableAt).continuousOn
      · exact fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        rw [(hg_deriv t).deriv]
        have hs_nn : 0 ≤ Real.sinh t := by
          rw [Real.sinh_eq]
          have : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.2 (by linarith [ht.out])
          linarith
        exact mul_nonneg ht.out.le hs_nn
    have h0 : g 0 ≤ g z := hg_mono (by simp : (0 : ℝ) ∈ Set.Ici 0) hz hz
    simp only [g, zero_mul, Real.sinh_zero, sub_zero] at h0
    linarith
  -- Step 2: `h(t) = exp(-t²/2) * cosh t` is antitone on `[0, ∞)`
  let h : ℝ → ℝ := fun t => Real.exp (-(t ^ 2 / 2)) * Real.cosh t
  have hh_deriv : ∀ t : ℝ,
      HasDerivAt h (Real.exp (-(t ^ 2 / 2)) * (Real.sinh t - t * Real.cosh t)) t := by
    intro t
    have hp : HasDerivAt (fun s : ℝ => -(s ^ 2 / 2)) (-t) t := by
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        have hmul := (hasDerivAt_id t).mul (hasDerivAt_id t)
        convert hmul using 1
        · funext s; simp [sq]
        · simp; ring
      convert (hsq.div_const 2).neg using 1
      ring
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (-(s ^ 2 / 2)))
        (Real.exp (-(t ^ 2 / 2)) * (-t)) t := hp.exp
    have hprod := hexp.mul (Real.hasDerivAt_cosh t)
    convert hprod using 1
    ring
  have hh_anti : AntitoneOn h (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact (Differentiable.continuous fun t => (hh_deriv t).differentiableAt).continuousOn
    · exact fun t _ => (hh_deriv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hh_deriv t).deriv]
      have hsub : Real.sinh t - t * Real.cosh t ≤ 0 := by linarith [hsinh t ht.out.le]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hsub
  have hy_le : h y ≤ h 0 := hh_anti (by simp : (0 : ℝ) ∈ Set.Ici 0) hy hy
  simp only [h, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
    Real.exp_zero, Real.cosh_zero, mul_one] at hy_le
  have hmul := mul_le_mul_of_nonneg_left hy_le (Real.exp_pos (y ^ 2 / 2)).le
  rw [mul_one, ← mul_assoc, ← Real.exp_add] at hmul
  simpa using hmul

/-- **Exact Finite Rademacher MGF Product Identity:**
Summing `exp(λ ∑_i σ_i a_i)` over all `2^|ι|` sign vectors `σ : ι → Bool` yields
`2^|ι| ∏_i cosh(λ a_i)`. -/
theorem rademacher_mgf_eq_prod {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (lam : ℝ) :
    ∑ σ : ι → Bool, Real.exp (lam * ∑ i : ι, bsign (σ i) * a i) =
      (2 : ℝ) ^ Fintype.card ι * ∏ i : ι, Real.cosh (lam * a i) := by
  have hexp : ∀ σ : ι → Bool,
      Real.exp (lam * ∑ i : ι, bsign (σ i) * a i) =
        ∏ i : ι, Real.exp (lam * (bsign (σ i) * a i)) := by
    intro σ
    rw [Finset.mul_sum, Real.exp_sum]
  simp_rw [hexp]
  have hswap : (∑ σ : ι → Bool, ∏ i : ι, Real.exp (lam * (bsign (σ i) * a i))) =
      ∏ i : ι, ∑ b : Bool, Real.exp (lam * (bsign b * a i)) :=
    (Fintype.prod_sum (fun i b => Real.exp (lam * (bsign b * a i)))).symm
  rw [hswap]
  have hterm : ∀ i : ι,
      ∑ b : Bool, Real.exp (lam * (bsign b * a i)) = 2 * Real.cosh (lam * a i) := by
    intro i
    rw [Fintype.sum_bool, Real.cosh_eq]
    simp only [bsign, ite_true, Bool.false_eq_true, ite_false, one_mul, neg_mul, mul_neg]
    ring
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

/-- **Exact Finite Rademacher Sub-Gaussian MGF Bound:**
`∑_{σ ∈ {±1}^ι} exp(λ ∑_i σ_i a_i) ≤ 2^|ι| exp(λ² (∑_i a_i²) / 2)`. -/
theorem rademacher_mgf_le {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (lam : ℝ) :
    ∑ σ : ι → Bool, Real.exp (lam * ∑ i : ι, bsign (σ i) * a i) ≤
      (2 : ℝ) ^ Fintype.card ι * Real.exp (lam ^ 2 * (∑ i : ι, a i ^ 2) / 2) := by
  rw [rademacher_mgf_eq_prod]
  have hprod : ∏ i : ι, Real.cosh (lam * a i) ≤
      ∏ i : ι, Real.exp ((lam * a i) ^ 2 / 2) := by
    have haux : ∀ (s : Finset ι), ∏ i ∈ s, Real.cosh (lam * a i) ≤
        ∏ i ∈ s, Real.exp ((lam * a i) ^ 2 / 2) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.prod_insert hi]
        exact mul_le_mul (cosh_le_exp_half_sq _) ih
          (Finset.prod_nonneg fun j _ => (Real.cosh_pos _).le) (Real.exp_pos _).le
    exact haux Finset.univ
  have hexp_prod : ∏ i : ι, Real.exp ((lam * a i) ^ 2 / 2) =
      Real.exp (lam ^ 2 * (∑ i : ι, a i ^ 2) / 2) := by
    rw [← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [← hexp_prod]
  exact mul_le_mul_of_nonneg_left hprod (by positivity)

/-- **Exact Finite Rademacher Two-Sided Tail Counting Bound (Hoeffding Double-Counting):**
For any nonzero `a : ι → ℝ` (`v = ∑ a_i² > 0`) and any `t > 0`, the number of sign vectors
`σ : ι → Bool` with `|∑_i σ_i a_i| ≥ t` is at most `2 * 2^|ι| * exp(-t² / (2 v))`. -/
theorem rademacher_tail_card_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (hv : 0 < ∑ i : ι, a i ^ 2) (t : ℝ) (ht : 0 < t) :
    ((Finset.univ.filter (fun σ : ι → Bool =>
        t ≤ |∑ i : ι, bsign (σ i) * a i|)).card : ℝ) ≤
      2 * (2 : ℝ) ^ Fintype.card ι * Real.exp (-(t ^ 2 / (2 * ∑ i : ι, a i ^ 2))) := by
  set v : ℝ := ∑ i : ι, a i ^ 2
  have hone : ∀ (b : ι → ℝ), (∑ i : ι, b i ^ 2 = v) →
      ((Finset.univ.filter (fun σ : ι → Bool =>
          t ≤ ∑ i : ι, bsign (σ i) * b i)).card : ℝ) ≤
        (2 : ℝ) ^ Fintype.card ι * Real.exp (-(t ^ 2 / (2 * v))) := by
    intro b hbv
    set lam : ℝ := t / v
    have hlam : 0 < lam := div_pos ht hv
    set S := Finset.univ.filter (fun σ : ι → Bool => t ≤ ∑ i : ι, bsign (σ i) * b i)
    have hmarkov : (S.card : ℝ) * Real.exp (lam * t) ≤
        ∑ σ : ι → Bool, Real.exp (lam * ∑ i : ι, bsign (σ i) * b i) := by
      calc (S.card : ℝ) * Real.exp (lam * t)
          = ∑ _σ ∈ S, Real.exp (lam * t) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ σ ∈ S, Real.exp (lam * ∑ i : ι, bsign (σ i) * b i) := by
            refine Finset.sum_le_sum fun σ hσ => Real.exp_le_exp.2 ?_
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
            exact mul_le_mul_of_nonneg_left hσ hlam.le
        _ ≤ ∑ σ : ι → Bool, Real.exp (lam * ∑ i : ι, bsign (σ i) * b i) :=
            Finset.sum_le_univ_sum_of_nonneg fun σ => (Real.exp_pos _).le
    have hmgf := rademacher_mgf_le b lam
    rw [hbv] at hmgf
    have hcomb : (S.card : ℝ) * Real.exp (lam * t) ≤
        (2 : ℝ) ^ Fintype.card ι * Real.exp (lam ^ 2 * v / 2) := le_trans hmarkov hmgf
    have hdiv := mul_le_mul_of_nonneg_right hcomb (Real.exp_pos (-(lam * t))).le
    have hL : (S.card : ℝ) * Real.exp (lam * t) * Real.exp (-(lam * t)) = (S.card : ℝ) := by
      rw [mul_assoc, ← Real.exp_add]; simp
    have hR : (2 : ℝ) ^ Fintype.card ι * Real.exp (lam ^ 2 * v / 2) * Real.exp (-(lam * t)) =
        (2 : ℝ) ^ Fintype.card ι * Real.exp (-(t ^ 2 / (2 * v))) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      dsimp [lam]
      field_simp [hv.ne']
      ring
    linarith
  set Sabs := Finset.univ.filter (fun σ : ι → Bool => t ≤ |∑ i : ι, bsign (σ i) * a i|)
  set Spos := Finset.univ.filter (fun σ : ι → Bool => t ≤ ∑ i : ι, bsign (σ i) * a i)
  set Sneg := Finset.univ.filter (fun σ : ι → Bool => t ≤ ∑ i : ι, bsign (σ i) * (-a i))
  have hsub : Sabs ⊆ Spos ∪ Sneg := by
    intro σ hσ
    simp only [Sabs, Spos, Sneg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at hσ ⊢
    rcases le_abs.1 hσ with h1 | h2
    · left; exact h1
    · right
      have : ∑ i : ι, bsign (σ i) * (-a i) = -(∑ i : ι, bsign (σ i) * a i) := by
        simp_rw [mul_neg, Finset.sum_neg_distrib]
      linarith
  have hcard_le : Sabs.card ≤ Spos.card + Sneg.card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le Spos Sneg)
  have hcardR : (Sabs.card : ℝ) ≤ (Spos.card : ℝ) + (Sneg.card : ℝ) := by exact_mod_cast hcard_le
  have h1 := hone a rfl
  have h2 := hone (fun i => -a i) (by simp [v])
  linarith

/-- Diagonal orthogonal sign-flip operator `D_σ ∈ O(d)` acting on `F × F → ℝ`. -/
def signFlip {ι : Type*} (σ : ι → Bool) (v : ι → ℝ) : ι → ℝ :=
  fun i => bsign (σ i) * v i

theorem signFlip_dot {ι : Type*} [Fintype ι] (σ : ι → Bool) (u v : ι → ℝ) :
    dotR (signFlip σ u) (signFlip σ v) = dotR u v := by
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp [signFlip]
  calc (bsign (σ i) * u i) * (bsign (σ i) * v i)
      = bsign (σ i) ^ 2 * (u i * v i) := by ring
    _ = u i * v i := by rw [bsign_sq, one_mul]

/-- Exact column-sum-of-squares identity for `w_i * (B_α)_{i, ab}`: equals `1 / d` for any unit `w`. -/
theorem mub_hadamard_sq_sum {F : Type*} [Field F] [Fintype F]
    (ℓ : F →+ ZMod 2) (α : F) (ab : F × F)
    (w : F × F → ℝ) (hw : dotR w w = 1) :
    ∑ xy : F × F, (w xy * mubMat ℓ α xy ab) ^ 2 = 1 / (Fintype.card F : ℝ) ^ 2 := by
  have hterm : ∀ xy : F × F,
      (w xy * mubMat ℓ α xy ab) ^ 2 = (1 / (Fintype.card F : ℝ) ^ 2) * (w xy * w xy) := by
    intro xy
    dsimp [mubMat]
    calc (w xy * (1 / (Fintype.card F : ℝ) * signZ2 (ℓ (α * xy.1 * xy.2 + ab.1 * xy.1 + ab.2 * xy.2)))) ^ 2
        = (1 / (Fintype.card F : ℝ) ^ 2) *
          (signZ2 (ℓ (α * xy.1 * xy.2 + ab.1 * xy.1 + ab.2 * xy.2)) ^ 2) * (w xy * w xy) := by ring
      _ = (1 / (Fintype.card F : ℝ) ^ 2) * (w xy * w xy) := by rw [signZ2_sq, mul_one]
  simp_rw [hterm, ← Finset.mul_sum]
  change (1 / (Fintype.card F : ℝ) ^ 2) * dotR w w = _
  rw [hw, mul_one]

/-- **Theorem 2 Step 1 (Discrete Double-Counting Union Bound) [WALL 2]:**
For any finite field `F` with `q = |F| ≥ 32`, `d = q²`, any two (possibly distinct) horizontal
unit camera banks `W_U, W_V` of size `K` satisfying the discrete exponential bound
`4 K d (exp(-9q/32) + exp(-q/2)) < 1` (in particular, whenever `K < exp(9q/32) / (8 d) = 2^{Θ(√R)}`),
there exists an explicit diagonal sign-flip `σ : F × F → Bool` (`D_σ ∈ O(d)`) simultaneously
satisfying BOTH the same-side overlap bound `< 3 / (4 √q)` AND the opposite-side overlap bound
`< 1 / √q` across all `4 K d` bank–column pairs! -/
theorem thm2_exists_good_sign_flip {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : 32 ≤ Fintype.card F) (ℓ : F →+ ZMod 2) (α β : F)
    {K : ℕ} (W_U W_V : Fin K → (F × F → ℝ))
    (hWU : ∀ k, dotR (W_U k) (W_U k) = 1) (hWV : ∀ k, dotR (W_V k) (W_V k) = 1)
    (hK : (K : ℝ) < (1 / (8 * (Fintype.card F : ℝ) ^ 2)) * Real.exp (9 * (Fintype.card F : ℝ) / 32)) :
    ∃ σ : F × F → Bool,
      (∀ (k : Fin K) (ab : F × F),
        |dotR (W_U k) (signFlip σ (fun xy => mubMat ℓ α xy ab))| < 3 / (4 * Real.sqrt (Fintype.card F : ℝ))) ∧
      (∀ (k : Fin K) (ab : F × F),
        |dotR (W_V k) (signFlip σ (fun xy => -mubMat ℓ β xy ab))| < 3 / (4 * Real.sqrt (Fintype.card F : ℝ))) ∧
      (∀ (k : Fin K) (ab : F × F),
        |dotR (W_U k) (signFlip σ (fun xy => -mubMat ℓ β xy ab))| < 1 / Real.sqrt (Fintype.card F : ℝ)) ∧
      (∀ (k : Fin K) (ab : F × F),
        |dotR (W_V k) (signFlip σ (fun xy => mubMat ℓ α xy ab))| < 1 / Real.sqrt (Fintype.card F : ℝ)) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hqR : (32 : ℝ) ≤ q := by dsimp [q]; exact_mod_cast hq
  have hqpos : 0 < q := by linarith
  have hsqq : 0 < Real.sqrt q := Real.sqrt_pos.2 hqpos
  set t0 : ℝ := 3 / (4 * Real.sqrt q)
  set t1 : ℝ := 1 / Real.sqrt q
  have ht0 : 0 < t0 := by positivity
  have ht1 : 0 < t1 := by positivity
  -- Helper tail bound for any unit `w`, MUB column `± mubMat`, and threshold `t > 0`
  have htail : ∀ (w : F × F → ℝ), dotR w w = 1 → ∀ (γ : F) (sgn : ℝ), sgn ^ 2 = 1 →
      ∀ (ab : F × F) (t : ℝ), 0 < t →
      ((Finset.univ.filter (fun σ : F × F → Bool =>
          t ≤ |dotR w (signFlip σ (fun xy => sgn * mubMat ℓ γ xy ab))|)).card : ℝ) ≤
        2 * (2 : ℝ) ^ Fintype.card (F × F) * Real.exp (-(q ^ 2 * t ^ 2 / 2)) := by
    intro w hw γ sgn hsgn ab t ht
    let a : F × F → ℝ := fun xy => w xy * (sgn * mubMat ℓ γ xy ab)
    have ha_sq : ∑ xy : F × F, a xy ^ 2 = 1 / q ^ 2 := by
      have hrew : ∀ xy : F × F, a xy ^ 2 = (w xy * mubMat ℓ γ xy ab) ^ 2 := by
        intro xy; dsimp [a]
        calc (w xy * (sgn * mubMat ℓ γ xy ab)) ^ 2 = sgn ^ 2 * (w xy * mubMat ℓ γ xy ab) ^ 2 := by ring
          _ = (w xy * mubMat ℓ γ xy ab) ^ 2 := by rw [hsgn, one_mul]
      simp_rw [hrew]
      exact mub_hadamard_sq_sum ℓ γ ab w hw
    have hv : 0 < ∑ xy : F × F, a xy ^ 2 := by rw [ha_sq]; positivity
    have hdot_eq : ∀ σ : F × F → Bool,
        dotR w (signFlip σ (fun xy => sgn * mubMat ℓ γ xy ab)) =
          ∑ xy : F × F, bsign (σ xy) * a xy := by
      intro σ
      refine Finset.sum_congr rfl fun xy _ => ?_
      dsimp [signFlip, a]; ring
    simp_rw [hdot_eq]
    have hrad := rademacher_tail_card_le a hv t ht
    rw [ha_sq] at hrad
    have hexp_eq : -(t ^ 2 / (2 * (1 / q ^ 2))) = -(q ^ 2 * t ^ 2 / 2) := by
      field_simp [hqpos.ne']
    rwa [hexp_eq] at hrad
  -- Evaluate the two exponents
  have hexp0 : -(q ^ 2 * t0 ^ 2 / 2) = -(9 * q / 32) := by
    dsimp [t0]
    rw [div_pow, mul_pow, Real.sq_sqrt hqpos.le]
    field_simp [hqpos.ne']
    ring
  have hexp1 : -(q ^ 2 * t1 ^ 2 / 2) = -(q / 2) := by
    dsimp [t1]
    rw [div_pow, one_pow, Real.sq_sqrt hqpos.le]
    field_simp [hqpos.ne']
  have hexp_le : Real.exp (-(q / 2)) ≤ Real.exp (-(9 * q / 32)) :=
    Real.exp_le_exp.2 (by linarith)
  -- Build the four bad sets and bound their union cardinality
  let B1 : Finset (F × F → Bool) :=
    (Finset.univ : Finset (Fin K × F × F)).biUnion fun p =>
      Finset.univ.filter fun σ => t0 ≤ |dotR (W_U p.1) (signFlip σ (fun xy => mubMat ℓ α xy p.2))|
  let B2 : Finset (F × F → Bool) :=
    (Finset.univ : Finset (Fin K × F × F)).biUnion fun p =>
      Finset.univ.filter fun σ => t0 ≤ |dotR (W_V p.1) (signFlip σ (fun xy => -mubMat ℓ β xy p.2))|
  let B3 : Finset (F × F → Bool) :=
    (Finset.univ : Finset (Fin K × F × F)).biUnion fun p =>
      Finset.univ.filter fun σ => t1 ≤ |dotR (W_U p.1) (signFlip σ (fun xy => -mubMat ℓ β xy p.2))|
  let B4 : Finset (F × F → Bool) :=
    (Finset.univ : Finset (Fin K × F × F)).biUnion fun p =>
      Finset.univ.filter fun σ => t1 ≤ |dotR (W_V p.1) (signFlip σ (fun xy => mubMat ℓ α xy p.2))|
  set D2 : ℝ := (2 : ℝ) ^ Fintype.card (F × F)
  have hD2pos : 0 < D2 := by positivity
  have hcard_idx : ((Finset.univ : Finset (Fin K × F × F)).card : ℝ) = (K : ℝ) * q ^ 2 := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_prod]
    push_cast; ring
  have hB1 : (B1.card : ℝ) ≤ (K : ℝ) * q ^ 2 * (2 * D2 * Real.exp (-(9 * q / 32))) := by
    have h1 : (B1.card : ℝ) ≤ ∑ p : Fin K × F × F,
        ((Finset.univ.filter fun σ : F × F → Bool =>
          t0 ≤ |dotR (W_U p.1) (signFlip σ (fun xy => mubMat ℓ α xy p.2))|).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    calc (B1.card : ℝ) ≤ _ := h1
      _ ≤ ∑ _p : Fin K × F × F, (2 * D2 * Real.exp (-(9 * q / 32))) := by
          refine Finset.sum_le_sum fun p _ => ?_
          have h := htail (W_U p.1) (hWU p.1) α 1 (by norm_num) p.2 t0 ht0
          simpa [one_mul, hexp0] using h
      _ = (K : ℝ) * q ^ 2 * (2 * D2 * Real.exp (-(9 * q / 32))) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_idx]
  have hB2 : (B2.card : ℝ) ≤ (K : ℝ) * q ^ 2 * (2 * D2 * Real.exp (-(9 * q / 32))) := by
    have h1 : (B2.card : ℝ) ≤ ∑ p : Fin K × F × F,
        ((Finset.univ.filter fun σ : F × F → Bool =>
          t0 ≤ |dotR (W_V p.1) (signFlip σ (fun xy => -mubMat ℓ β xy p.2))|).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    calc (B2.card : ℝ) ≤ _ := h1
      _ ≤ ∑ _p : Fin K × F × F, (2 * D2 * Real.exp (-(9 * q / 32))) := by
          refine Finset.sum_le_sum fun p _ => ?_
          have h := htail (W_V p.1) (hWV p.1) β (-1) (by norm_num) p.2 t0 ht0
          simpa [neg_one_mul, hexp0] using h
      _ = (K : ℝ) * q ^ 2 * (2 * D2 * Real.exp (-(9 * q / 32))) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_idx]
  have hB3 : (B3.card : ℝ) ≤ (K : ℝ) * q ^ 2 * (2 * D2 * Real.exp (-(9 * q / 32))) := by
    have h1 : (B3.card : ℝ) ≤ ∑ p : Fin K × F × F,
        ((Finset.univ.filter fun σ : F × F → Bool =>
          t1 ≤ |dotR (W_U p.1) (signFlip σ (fun xy => -mubMat ℓ β xy p.2))|).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    calc (B3.card : ℝ) ≤ _ := h1
      _ ≤ ∑ _p : Fin K × F × F, (2 * D2 * Real.exp (-(9 * q / 32))) := by
          refine Finset.sum_le_sum fun p _ => ?_
          have h := htail (W_U p.1) (hWU p.1) β (-1) (by norm_num) p.2 t1 ht1
          rw [hexp1] at h
          have h' : 2 * D2 * Real.exp (-(q / 2)) ≤ 2 * D2 * Real.exp (-(9 * q / 32)) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
          simpa [neg_one_mul] using le_trans h h'
      _ = (K : ℝ) * q ^ 2 * (2 * D2 * Real.exp (-(9 * q / 32))) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_idx]
  have hB4 : (B4.card : ℝ) ≤ (K : ℝ) * q ^ 2 * (2 * D2 * Real.exp (-(9 * q / 32))) := by
    have h1 : (B4.card : ℝ) ≤ ∑ p : Fin K × F × F,
        ((Finset.univ.filter fun σ : F × F → Bool =>
          t1 ≤ |dotR (W_V p.1) (signFlip σ (fun xy => mubMat ℓ α xy p.2))|).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    calc (B4.card : ℝ) ≤ _ := h1
      _ ≤ ∑ _p : Fin K × F × F, (2 * D2 * Real.exp (-(9 * q / 32))) := by
          refine Finset.sum_le_sum fun p _ => ?_
          have h := htail (W_V p.1) (hWV p.1) α 1 (by norm_num) p.2 t1 ht1
          rw [hexp1] at h
          have h' : 2 * D2 * Real.exp (-(q / 2)) ≤ 2 * D2 * Real.exp (-(9 * q / 32)) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
          simpa [one_mul] using le_trans h h'
      _ = (K : ℝ) * q ^ 2 * (2 * D2 * Real.exp (-(9 * q / 32))) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_idx]
  let Ball : Finset (F × F → Bool) := (B1 ∪ B2) ∪ (B3 ∪ B4)
  have hBall_le : (Ball.card : ℝ) ≤ 8 * (K : ℝ) * q ^ 2 * Real.exp (-(9 * q / 32)) * D2 := by
    have hu : Ball.card ≤ B1.card + B2.card + B3.card + B4.card := by
      calc Ball.card ≤ (B1 ∪ B2).card + (B3 ∪ B4).card := Finset.card_union_le _ _
        _ ≤ (B1.card + B2.card) + (B3.card + B4.card) :=
            Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)
        _ = B1.card + B2.card + B3.card + B4.card := by omega
    have huR : (Ball.card : ℝ) ≤ (B1.card : ℝ) + (B2.card : ℝ) + (B3.card : ℝ) + (B4.card : ℝ) := by
      exact_mod_cast hu
    linarith
  have hcoef_lt : 8 * (K : ℝ) * q ^ 2 * Real.exp (-(9 * q / 32)) < 1 := by
    have hmul := mul_lt_mul_of_pos_right hK (Real.exp_pos (-(9 * q / 32)))
    have hmul2 := mul_lt_mul_of_pos_left hmul (by positivity : (0 : ℝ) < 8 * q ^ 2)
    have hR : 8 * q ^ 2 * (1 / (8 * q ^ 2) * Real.exp (9 * q / 32) * Real.exp (-(9 * q / 32))) = 1 := by
      rw [mul_assoc (1 / (8 * q ^ 2)), ← Real.exp_add]
      simp only [add_neg_cancel, Real.exp_zero, mul_one]
      field_simp [hqpos.ne']
    linarith
  have hBall_ltR : (Ball.card : ℝ) < ((Finset.univ : Finset (F × F → Bool)).card : ℝ) := by
    have huniv : ((Finset.univ : Finset (F × F → Bool)).card : ℝ) = D2 := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
      push_cast; rfl
    rw [huniv]
    nlinarith only [hBall_le, hcoef_lt, hD2pos]
  have hBall_lt : Ball.card < (Finset.univ : Finset (F × F → Bool)).card := by exact_mod_cast hBall_ltR
  obtain ⟨σ, _, hσ_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hBall_lt
  refine ⟨σ, ?_, ?_, ?_, ?_⟩
  · intro k ab
    by_contra h
    push Not at h
    apply hσ_not
    refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
    exact Finset.mem_biUnion.2 ⟨(k, ab), Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩
  · intro k ab
    by_contra h
    push Not at h
    apply hσ_not
    refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
    exact Finset.mem_biUnion.2 ⟨(k, ab), Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩
  · intro k ab
    by_contra h
    push Not at h
    apply hσ_not
    refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
    exact Finset.mem_biUnion.2 ⟨(k, ab), Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩
  · intro k ab
    by_contra h
    push Not at h
    apply hσ_not
    refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
    exact Finset.mem_biUnion.2 ⟨(k, ab), Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩

/-- Exact Theorem 2 scalar parameters (`PROOF_DRAFT.md` line 185). -/
noncomputable def thm2_cg (q : ℕ) : ℝ := Real.sqrt ((9 / 10 : ℝ) / ((q : ℝ) + 9 / 10))
noncomputable def thm2_rg (q : ℕ) : ℝ := Real.sqrt ((q : ℝ) / ((q : ℝ) + 9 / 10))
noncomputable def thm2_cs : ℝ := 3 / 4
noncomputable def thm2_rs : ℝ := Real.sqrt 7 / 4
noncomputable def thm2_clow (q : ℕ) : ℝ := thm2_cg q / 10
noncomputable def thm2_rlow (q : ℕ) : ℝ := Real.sqrt (1 - thm2_clow q ^ 2)

theorem thm2_params_sq {q : ℕ} (hq : 32 ≤ q) :
    thm2_cg q ^ 2 = (9 / 10 : ℝ) / ((q : ℝ) + 9 / 10) ∧
    thm2_rg q ^ 2 = (q : ℝ) / ((q : ℝ) + 9 / 10) ∧
    thm2_cg q ^ 2 + thm2_rg q ^ 2 = 1 ∧
    0 < thm2_cg q ∧ 0 < thm2_rg q ∧
    thm2_cg q ^ 2 ≤ 9 / 329 ∧
    thm2_clow q ^ 2 + thm2_rlow q ^ 2 = 1 ∧
    thm2_cs ^ 2 + thm2_rs ^ 2 = 1 := by
  have hqR : (32 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hden : (0 : ℝ) < (q : ℝ) + 9 / 10 := by linarith
  have hcg2 : thm2_cg q ^ 2 = (9 / 10 : ℝ) / ((q : ℝ) + 9 / 10) := Real.sq_sqrt (by positivity)
  have hrg2 : thm2_rg q ^ 2 = (q : ℝ) / ((q : ℝ) + 9 / 10) := Real.sq_sqrt (by positivity)
  have hsum : thm2_cg q ^ 2 + thm2_rg q ^ 2 = 1 := by
    rw [hcg2, hrg2]; field_simp [hden.ne']; ring
  have hcgpos : 0 < thm2_cg q := Real.sqrt_pos.2 (by positivity)
  have hrgpos : 0 < thm2_rg q := Real.sqrt_pos.2 (by positivity)
  have hcg_le : thm2_cg q ^ 2 ≤ 9 / 329 := by
    rw [hcg2, div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 329)]
    linarith
  have hlow_sum : thm2_clow q ^ 2 + thm2_rlow q ^ 2 = 1 := by
    dsimp [thm2_rlow, thm2_clow]
    rw [Real.sq_sqrt (by nlinarith only [hcg_le])]; ring
  have hs_sum : thm2_cs ^ 2 + thm2_rs ^ 2 = 1 := by
    dsimp [thm2_cs, thm2_rs]
    simp only [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)]
    norm_num
  exact ⟨hcg2, hrg2, hsum, hcgpos, hrgpos, hcg_le, hlow_sum, hs_sum⟩

/-- Index set of Theorem 2's `2K + 3` safe vectors (`e₀`, `u_low^±`, `u_{s,w}^±` for `w ∈ W`). -/
inductive Thm2SafeIdx (K : ℕ) where
  | pole
  | low (sgn : Bool)
  | bank (k : Fin K) (sgn : Bool)
  deriving DecidableEq

instance (K : ℕ) : Fintype (Thm2SafeIdx K) :=
  Fintype.ofEquiv (Unit ⊕ Bool ⊕ (Fin K × Bool))
    { toFun := fun
        | Sum.inl () => Thm2SafeIdx.pole
        | Sum.inr (Sum.inl s) => Thm2SafeIdx.low s
        | Sum.inr (Sum.inr (k, s)) => Thm2SafeIdx.bank k s
      invFun := fun
        | Thm2SafeIdx.pole => Sum.inl ()
        | Thm2SafeIdx.low s => Sum.inr (Sum.inl s)
        | Thm2SafeIdx.bank k s => Sum.inr (Sum.inr (k, s))
      left_inv := by rintro (⟨⟩ | s | ⟨k, s⟩) <;> rfl
      right_inv := by rintro (_ | _ | _) <;> rfl }

theorem card_thm2SafeIdx (K : ℕ) : Fintype.card (Thm2SafeIdx K) = 2 * K + 3 := by
  let e : Thm2SafeIdx K ≃ Unit ⊕ Bool ⊕ (Fin K × Bool) :=
    { toFun := fun
        | Thm2SafeIdx.pole => Sum.inl ()
        | Thm2SafeIdx.low s => Sum.inr (Sum.inl s)
        | Thm2SafeIdx.bank k s => Sum.inr (Sum.inr (k, s))
      invFun := fun
        | Sum.inl () => Thm2SafeIdx.pole
        | Sum.inr (Sum.inl s) => Thm2SafeIdx.low s
        | Sum.inr (Sum.inr (k, s)) => Thm2SafeIdx.bank k s
      left_inv := by rintro (_ | _ | _) <;> rfl
      right_inv := by rintro (⟨⟩ | s | ⟨k, s⟩) <;> rfl }
  rw [Fintype.card_congr e]
  simp
  omega

/-- Guilty vector index for Theorem 2 (`d * M` vectors). -/
abbrev Thm2GuiltyIdx (F : Type*) (M : ℕ) := (F × F) × Fin M

/-- Full cloud index for Theorem 2 (`(2K + 3) + d * M` vectors). -/
abbrev Thm2CloudIdx (F : Type*) (K M : ℕ) := Thm2SafeIdx K ⊕ Thm2GuiltyIdx F M

/-- Lift a horizontal vector `w : F × F → ℝ` to `ℝ^{d+3}` (`(0, w, 0, 0)`). -/
def liftHoriz {F : Type*} (w : F × F → ℝ) : Thm1Coord F → ℝ
  | Thm1Coord.vert => 0
  | Thm1Coord.mub xy => w xy
  | Thm1Coord.aux1 => 0
  | Thm1Coord.aux2 => 0

/-- Theorem 2 safe vectors for `U` (`isU = true`) or `V` (`isU = false`). -/
noncomputable def thm2SafeVec {F : Type*} [Fintype F] [DecidableEq F] {K : ℕ}
    (W : Fin K → (F × F → ℝ)) (isU : Bool) : Thm2SafeIdx K → (Thm1Coord F → ℝ)
  | Thm2SafeIdx.pole => fun c => if c = Thm1Coord.vert then 1 else 0
  | Thm2SafeIdx.low s => fun c =>
      if c = Thm1Coord.vert then thm2_clow (Fintype.card F)
      else if c = (if isU then Thm1Coord.aux1 else Thm1Coord.aux2) then
        bsign s * thm2_rlow (Fintype.card F)
      else 0
  | Thm2SafeIdx.bank k s => fun c =>
      match c with
      | Thm1Coord.vert => thm2_cs
      | Thm1Coord.mub xy => bsign s * thm2_rs * W k xy
      | Thm1Coord.aux1 => 0
      | Thm1Coord.aux2 => 0

/-- Theorem 2 guilty vectors under orthogonal sign flip `σ`. -/
noncomputable def thm2GuiltyVec {F : Type*} [Field F] [Fintype F]
    (mat : Matrix (F × F) (F × F) ℝ) (σ : F × F → Bool) (ab : F × F) : Thm1Coord F → ℝ
  | Thm1Coord.vert => thm2_cg (Fintype.card F)
  | Thm1Coord.mub xy => thm2_rg (Fintype.card F) * signFlip σ (fun xy' => mat xy' ab) xy
  | Thm1Coord.aux1 => 0
  | Thm1Coord.aux2 => 0

/-- Full Theorem 2 cloud `U(σ)` and `V(σ)` in `ℝ^{d+3}`. -/
noncomputable def thm2U {F : Type*} [Field F] [Fintype F] [DecidableEq F] {K : ℕ}
    (ℓ : F →+ ZMod 2) (α : F) (W_U : Fin K → (F × F → ℝ)) (σ : F × F → Bool) (M : ℕ) :
    Thm2CloudIdx F K M → (Thm1Coord F → ℝ)
  | Sum.inl s => thm2SafeVec W_U true s
  | Sum.inr ⟨ab, _⟩ => thm2GuiltyVec (mubMat ℓ α) σ ab

noncomputable def thm2V {F : Type*} [Field F] [Fintype F] [DecidableEq F] {K : ℕ}
    (ℓ : F →+ ZMod 2) (β : F) (W_V : Fin K → (F × F → ℝ)) (σ : F × F → Bool) (M : ℕ) :
    Thm2CloudIdx F K M → (Thm1Coord F → ℝ)
  | Sum.inl s => thm2SafeVec W_V false s
  | Sum.inr ⟨ab, _⟩ => thm2GuiltyVec (-mubMat ℓ β) σ ab

/-- **Theorem 2(1) [WALL 2]:** Strict safety (`⟪u, v⟫ > 0` for all safe–safe and safe–guilty pairs)
under the opposite-side overlap bound `< 1 / √q`. -/
theorem thm2_strict_safety {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : 32 ≤ Fintype.card F) (ℓ : F →+ ZMod 2) (α β : F)
    {K : ℕ} (W_U W_V : Fin K → (F × F → ℝ))
    (hWU : ∀ k, dotR (W_U k) (W_U k) = 1) (hWV : ∀ k, dotR (W_V k) (W_V k) = 1)
    (σ : F × F → Bool) (M : ℕ)
    (hOppU : ∀ (k : Fin K) (ab : F × F),
      |dotR (W_U k) (signFlip σ (fun xy => -mubMat ℓ β xy ab))| < 1 / Real.sqrt (Fintype.card F : ℝ))
    (hOppV : ∀ (k : Fin K) (ab : F × F),
      |dotR (W_V k) (signFlip σ (fun xy => mubMat ℓ α xy ab))| < 1 / Real.sqrt (Fintype.card F : ℝ)) :
    (∀ (s : Thm2SafeIdx K) (v : Thm2CloudIdx F K M),
      0 < dotR (thm2U ℓ α W_U σ M (Sum.inl s)) (thm2V ℓ β W_V σ M v)) ∧
    (∀ (u : Thm2CloudIdx F K M) (s : Thm2SafeIdx K),
      0 < dotR (thm2U ℓ α W_U σ M u) (thm2V ℓ β W_V σ M (Sum.inl s))) := by
  have hp := thm2_params_sq hq
  have hqR : (32 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have hcgpos : 0 < thm2_cg (Fintype.card F) := hp.2.2.2.1
  have hrgpos : 0 < thm2_rg (Fintype.card F) := hp.2.2.2.2.1
  have hclowpos : 0 < thm2_clow (Fintype.card F) := by dsimp [thm2_clow]; linarith
  have hrs_pos : 0 < thm2_rs := by dsimp [thm2_rs]; positivity
  -- Key opposite-side margin: `r_s r_g / √q < c_s c_g` (`7 / 16 < (9 / 16) * (9 / 10) = 81 / 160`!)
  have hopp_margin : thm2_rs * thm2_rg (Fintype.card F) * (1 / Real.sqrt (Fintype.card F : ℝ)) <
      thm2_cs * thm2_cg (Fintype.card F) := by
    have hsq_lt : (thm2_rs * thm2_rg (Fintype.card F) * (1 / Real.sqrt (Fintype.card F : ℝ))) ^ 2 <
        (thm2_cs * thm2_cg (Fintype.card F)) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, div_pow, one_pow, Real.sq_sqrt hqpos.le, hp.1, hp.2.1]
      dsimp [thm2_rs, thm2_cs]
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      have hden : (0 : ℝ) < (Fintype.card F : ℝ) + 9 / 10 := by linarith
      have hL : (7 / 4 ^ 2 : ℝ) * ((Fintype.card F : ℝ) / ((Fintype.card F : ℝ) + 9 / 10)) *
          (1 / (Fintype.card F : ℝ)) = (7 / 16 : ℝ) / ((Fintype.card F : ℝ) + 9 / 10) := by
        field_simp [hqpos.ne', hden.ne']; ring
      have hR : (3 / 4 : ℝ) ^ 2 * ((9 / 10 : ℝ) / ((Fintype.card F : ℝ) + 9 / 10)) =
          (81 / 160 : ℝ) / ((Fintype.card F : ℝ) + 9 / 10) := by
        field_simp [hden.ne']; ring
      rw [hL, hR]
      exact div_lt_div_of_pos_right (by norm_num) hden
    have hnnL : 0 ≤ thm2_rs * thm2_rg (Fintype.card F) * (1 / Real.sqrt (Fintype.card F : ℝ)) := by
      positivity
    have hnnR : 0 ≤ thm2_cs * thm2_cg (Fintype.card F) := by dsimp [thm2_cs]; positivity
    nlinarith only [hsq_lt, hnnL, hnnR]
  -- Cauchy–Schwarz bound for two unit vectors `|dotR u v| ≤ 1`
  have hcs_unit : ∀ (u v : F × F → ℝ), dotR u u = 1 → dotR v v = 1 → |dotR u v| ≤ 1 := by
    intro u v hu hv
    have h1 : 0 ≤ ∑ xy : F × F, (u xy - v xy) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : 0 ≤ ∑ xy : F × F, (u xy + v xy) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp1 : ∑ xy : F × F, (u xy - v xy) ^ 2 = dotR u u - 2 * dotR u v + dotR v v := by
      dsimp [dotR]
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have h1' : ∑ xy : F × F, u xy ^ 2 = ∑ xy : F × F, u xy * u xy :=
        Finset.sum_congr rfl fun _ _ => sq _
      have h2' : ∑ xy : F × F, v xy ^ 2 = ∑ xy : F × F, v xy * v xy :=
        Finset.sum_congr rfl fun _ _ => sq _
      have h3' : ∑ xy : F × F, 2 * u xy * v xy = 2 * ∑ xy : F × F, u xy * v xy := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [h1', h2', h3']
    have hexp2 : ∑ xy : F × F, (u xy + v xy) ^ 2 = dotR u u + 2 * dotR u v + dotR v v := by
      dsimp [dotR]
      simp_rw [add_sq, Finset.sum_add_distrib]
      have h1' : ∑ xy : F × F, u xy ^ 2 = ∑ xy : F × F, u xy * u xy :=
        Finset.sum_congr rfl fun _ _ => sq _
      have h2' : ∑ xy : F × F, v xy ^ 2 = ∑ xy : F × F, v xy * v xy :=
        Finset.sum_congr rfl fun _ _ => sq _
      have h3' : ∑ xy : F × F, 2 * u xy * v xy = 2 * ∑ xy : F × F, u xy * v xy := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [h1', h2', h3']
    rw [abs_le]
    constructor <;> linarith
  have hU_safe : ∀ (s : Thm2SafeIdx K) (v : Thm2CloudIdx F K M),
      0 < dotR (thm2U ℓ α W_U σ M (Sum.inl s)) (thm2V ℓ β W_V σ M v) := by
    intro s v
    cases s with
    | pole =>
      cases v with
      | inl sv =>
        cases sv with
        | pole => simp [dotR, thm2U, thm2V, thm2SafeVec]
        | low b =>
          simp only [dotR, sum_thm1Coord, thm2U, thm2V, thm2SafeVec, ite_true, reduceCtorEq,
            ite_false, zero_mul, add_zero, Finset.sum_const_zero, one_mul]
          exact hclowpos
        | bank k b =>
          simp only [dotR, sum_thm1Coord, thm2U, thm2V, thm2SafeVec, ite_true, reduceCtorEq,
            ite_false, zero_mul, add_zero, Finset.sum_const_zero, one_mul, thm2_cs]
          norm_num
      | inr gv =>
        simp only [dotR, sum_thm1Coord, thm2U, thm2V, thm2SafeVec, thm2GuiltyVec, ite_true,
          reduceCtorEq, ite_false, zero_mul, add_zero, Finset.sum_const_zero, one_mul]
        exact hcgpos
    | low b1 =>
      cases v with
      | inl sv =>
        cases sv with
        | pole =>
          simp only [dotR, sum_thm1Coord, thm2U, thm2V, thm2SafeVec, ite_true, reduceCtorEq,
            ite_false, mul_zero, add_zero, Finset.sum_const_zero, mul_one]
          exact hclowpos
        | low b2 =>
          simp only [dotR, sum_thm1Coord, thm2U, thm2V, thm2SafeVec, ite_true, reduceCtorEq,
            ite_false, mul_zero, zero_mul, add_zero, Finset.sum_const_zero]
          exact mul_pos hclowpos hclowpos
        | bank k b2 =>
          simp only [dotR, sum_thm1Coord, thm2U, thm2V, thm2SafeVec, ite_true, reduceCtorEq,
            ite_false, mul_zero, zero_mul, add_zero, Finset.sum_const_zero, thm2_cs]
          linarith
      | inr gv =>
        simp only [dotR, sum_thm1Coord, thm2U, thm2V, thm2SafeVec, thm2GuiltyVec, ite_true,
          reduceCtorEq, ite_false, mul_zero, zero_mul, add_zero, Finset.sum_const_zero]
        exact mul_pos hclowpos hcgpos
    | bank k1 b1 =>
      cases v with
      | inl sv =>
        cases sv with
        | pole =>
          simp only [dotR, sum_thm1Coord, thm2U, thm2V, thm2SafeVec, ite_true, reduceCtorEq,
            ite_false, mul_zero, add_zero, Finset.sum_const_zero, mul_one, thm2_cs]
          norm_num
        | low b2 =>
          simp only [dotR, sum_thm1Coord, thm2U, thm2V, thm2SafeVec, ite_true, reduceCtorEq,
            ite_false, mul_zero, zero_mul, add_zero, Finset.sum_const_zero, thm2_cs]
          linarith
        | bank k2 b2 =>
          simp only [dotR, sum_thm1Coord, thm2U, thm2V, thm2SafeVec, mul_zero, add_zero]
          have hsum : ∑ xy : F × F,
              (bsign b1 * thm2_rs * W_U k1 xy) * (bsign b2 * thm2_rs * W_V k2 xy) =
              bsign b1 * bsign b2 * thm2_rs ^ 2 * dotR (W_U k1) (W_V k2) := by
            dsimp [dotR]; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun xy _ => by ring
          rw [hsum]
          have hcs := hcs_unit (W_U k1) (W_V k2) (hWU k1) (hWV k2)
          have hbd : |bsign b1 * bsign b2 * thm2_rs ^ 2 * dotR (W_U k1) (W_V k2)| ≤ thm2_rs ^ 2 := by
            rw [abs_mul, abs_mul, abs_mul, abs_bsign, abs_bsign, one_mul, one_mul,
              abs_of_nonneg (sq_nonneg _)]
            nlinarith only [hcs, sq_nonneg thm2_rs]
          have hge := neg_abs_le (bsign b1 * bsign b2 * thm2_rs ^ 2 * dotR (W_U k1) (W_V k2))
          have hrs2 : thm2_rs ^ 2 = 7 / 16 := by
            dsimp [thm2_rs]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
          have hcs2 : thm2_cs * thm2_cs = 9 / 16 := by dsimp [thm2_cs]; norm_num
          linarith
      | inr gv =>
        simp only [dotR, sum_thm1Coord, thm2U, thm2V, thm2SafeVec, thm2GuiltyVec, mul_zero, add_zero]
        have hsum : ∑ xy : F × F,
            (bsign b1 * thm2_rs * W_U k1 xy) *
              (thm2_rg (Fintype.card F) * signFlip σ (fun xy' => (-mubMat ℓ β) xy' gv.1) xy) =
            bsign b1 * thm2_rs * thm2_rg (Fintype.card F) *
              dotR (W_U k1) (signFlip σ (fun xy' => -mubMat ℓ β xy' gv.1)) := by
          dsimp [dotR, signFlip]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun xy _ => ?_
          change (bsign b1 * thm2_rs * W_U k1 xy) *
            (thm2_rg (Fintype.card F) * (bsign (σ xy) * -mubMat ℓ β xy gv.1)) =
            bsign b1 * thm2_rs * thm2_rg (Fintype.card F) *
              (W_U k1 xy * (bsign (σ xy) * -mubMat ℓ β xy gv.1))
          ring
        rw [hsum]
        have hopp := hOppU k1 gv.1
        have hbd : |bsign b1 * thm2_rs * thm2_rg (Fintype.card F) *
            dotR (W_U k1) (signFlip σ (fun xy' => -mubMat ℓ β xy' gv.1))| <
            thm2_rs * thm2_rg (Fintype.card F) * (1 / Real.sqrt (Fintype.card F : ℝ)) := by
          rw [abs_mul, abs_mul, abs_mul, abs_bsign, one_mul, abs_of_pos hrs_pos, abs_of_pos hrgpos]
          exact mul_lt_mul_of_pos_left hopp (mul_pos hrs_pos hrgpos)
        have hge := neg_abs_le (bsign b1 * thm2_rs * thm2_rg (Fintype.card F) *
            dotR (W_U k1) (signFlip σ (fun xy' => -mubMat ℓ β xy' gv.1)))
        linarith
  refine ⟨hU_safe, ?_⟩
  intro u sv
  cases u with
  | inl su => exact hU_safe su (Sum.inl sv)
  | inr gu =>
    cases sv with
    | pole =>
      simp only [dotR, sum_thm1Coord, thm2U, thm2V, thm2SafeVec, thm2GuiltyVec, ite_true,
        reduceCtorEq, ite_false, mul_zero, add_zero, Finset.sum_const_zero, mul_one]
      exact hcgpos
    | low b =>
      simp only [dotR, sum_thm1Coord, thm2U, thm2V, thm2SafeVec, thm2GuiltyVec, ite_true,
        reduceCtorEq, ite_false, mul_zero, zero_mul, add_zero, Finset.sum_const_zero]
      exact mul_pos hcgpos hclowpos
    | bank k b =>
      simp only [dotR, sum_thm1Coord, thm2U, thm2V, thm2SafeVec, thm2GuiltyVec, mul_zero, add_zero]
      have hsum : ∑ xy : F × F,
          (thm2_rg (Fintype.card F) * signFlip σ (fun xy' => mubMat ℓ α xy' gu.1) xy) *
            (bsign b * thm2_rs * W_V k xy) =
          bsign b * thm2_rs * thm2_rg (Fintype.card F) *
            dotR (W_V k) (signFlip σ (fun xy' => mubMat ℓ α xy' gu.1)) := by
        dsimp [dotR]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun xy _ => by ring
      rw [hsum]
      have hopp := hOppV k gu.1
      have hbd : |bsign b * thm2_rs * thm2_rg (Fintype.card F) *
          dotR (W_V k) (signFlip σ (fun xy' => mubMat ℓ α xy' gu.1))| <
          thm2_rs * thm2_rg (Fintype.card F) * (1 / Real.sqrt (Fintype.card F : ℝ)) := by
        rw [abs_mul, abs_mul, abs_mul, abs_bsign, one_mul, abs_of_pos hrs_pos, abs_of_pos hrgpos]
        exact mul_lt_mul_of_pos_left hopp (mul_pos hrs_pos hrgpos)
      have hge := neg_abs_le (bsign b * thm2_rs * thm2_rg (Fintype.card F) *
          dotR (W_V k) (signFlip σ (fun xy' => mubMat ℓ α xy' gu.1)))
      linarith

/-- **Theorem 2(2) [WALL 2]:** Negative-pair fraction strictly exceeds `1/2` whenever
`N = (2K + 3) + d * M ≥ 8 (2K + 3) q`. -/
theorem thm2_neg_fraction_gt_half {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ∀ x : F, x + x = 0) (hq : 32 ≤ Fintype.card F)
    (ℓ : F →+ ZMod 2) (hℓ : ∃ z : F, ℓ z ≠ 0) {α β : F} (hαβ : α ≠ β)
    {K : ℕ} (W_U W_V : Fin K → (F × F → ℝ))
    (hWU : ∀ k, dotR (W_U k) (W_U k) = 1) (hWV : ∀ k, dotR (W_V k) (W_V k) = 1)
    (σ : F × F → Bool) (M : ℕ)
    (hOppU : ∀ (k : Fin K) (ab : F × F),
      |dotR (W_U k) (signFlip σ (fun xy => -mubMat ℓ β xy ab))| < 1 / Real.sqrt (Fintype.card F : ℝ))
    (hOppV : ∀ (k : Fin K) (ab : F × F),
      |dotR (W_V k) (signFlip σ (fun xy => mubMat ℓ α xy ab))| < 1 / Real.sqrt (Fintype.card F : ℝ))
    (hN : 8 * (2 * K + 3) * Fintype.card F ≤ (2 * K + 3) + Fintype.card F ^ 2 * M) :
    (1 / 2 : ℝ) <
      ((Finset.univ.filter (fun uv : Thm2CloudIdx F K M × Thm2CloudIdx F K M =>
          dotR (thm2U ℓ α W_U σ M uv.1) (thm2V ℓ β W_V σ M uv.2) < 0)).card : ℝ) /
        ((Fintype.card (Thm2CloudIdx F K M) : ℝ) ^ 2) := by
  have hp := thm2_params_sq hq
  have hsafe := thm2_strict_safety hq ℓ α β W_U W_V hWU hWV σ M hOppU hOppV
  have hqR : (32 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq
  have hden : (0 : ℝ) < (Fintype.card F : ℝ) + 9 / 10 := by linarith
  -- Guilty inner product equals `c_g² + r_g² (B_αᵀ (-B_β))_{ab, ab'}` since `signFlip σ` is orthogonal
  have hguilty_dot : ∀ (gu gv : Thm2GuiltyIdx F M),
      dotR (thm2U ℓ α W_U σ M (Sum.inr gu)) (thm2V ℓ β W_V σ M (Sum.inr gv)) =
        thm2_cg (Fintype.card F) ^ 2 +
          thm2_rg (Fintype.card F) ^ 2 * ((mubMat ℓ α)ᵀ * (-mubMat ℓ β)) gu.1 gv.1 := by
    intro gu gv
    simp only [dotR, sum_thm1Coord, thm2U, thm2V, thm2GuiltyVec, mul_zero, add_zero]
    have hsum : ∑ xy : F × F,
        (thm2_rg (Fintype.card F) * signFlip σ (fun xy' => mubMat ℓ α xy' gu.1) xy) *
        (thm2_rg (Fintype.card F) * signFlip σ (fun xy' => (-mubMat ℓ β) xy' gv.1) xy) =
        thm2_rg (Fintype.card F) ^ 2 * ((mubMat ℓ α)ᵀ * (-mubMat ℓ β)) gu.1 gv.1 := by
      have hrew : ∀ xy : F × F,
          (thm2_rg (Fintype.card F) * signFlip σ (fun xy' => mubMat ℓ α xy' gu.1) xy) *
          (thm2_rg (Fintype.card F) * signFlip σ (fun xy' => (-mubMat ℓ β) xy' gv.1) xy) =
          thm2_rg (Fintype.card F) ^ 2 *
            (signFlip σ (fun xy' => mubMat ℓ α xy' gu.1) xy *
             signFlip σ (fun xy' => (-mubMat ℓ β) xy' gv.1) xy) := fun _ => by ring
      simp_rw [hrew, ← Finset.mul_sum]
      congr 1
      change dotR (signFlip σ (fun xy' => mubMat ℓ α xy' gu.1))
        (signFlip σ (fun xy' => (-mubMat ℓ β) xy' gv.1)) = _
      rw [signFlip_dot]
      rfl
    rw [hsum]; ring
  have hneg_iff : ∀ (gu gv : Thm2GuiltyIdx F M),
      (dotR (thm2U ℓ α W_U σ M (Sum.inr gu)) (thm2V ℓ β W_V σ M (Sum.inr gv)) < 0) ↔
      ((mubMat ℓ α)ᵀ * (-mubMat ℓ β)) gu.1 gv.1 = -(1 / (Fintype.card F : ℝ)) := by
    intro gu gv
    rw [hguilty_dot gu gv, hp.1, hp.2.1]
    rcases lemma1_cross_gram_values hchar ℓ hℓ hαβ gu.1 gv.1 with hneg | hpos
    · rw [hneg]
      constructor
      · intro _; rfl
      · intro _
        have hval : (9 / 10 : ℝ) / ((Fintype.card F : ℝ) + 9 / 10) +
            (Fintype.card F : ℝ) / ((Fintype.card F : ℝ) + 9 / 10) *
              -(1 / (Fintype.card F : ℝ)) =
            -(1 / 10 : ℝ) / ((Fintype.card F : ℝ) + 9 / 10) := by
          field_simp [hden.ne', (by linarith : (Fintype.card F : ℝ) ≠ 0)]; ring
        rw [hval]; exact div_neg_of_neg_of_pos (by norm_num) hden
    · rw [hpos]
      have hpos_val : (0 : ℝ) < (9 / 10 : ℝ) / ((Fintype.card F : ℝ) + 9 / 10) +
          (Fintype.card F : ℝ) / ((Fintype.card F : ℝ) + 9 / 10) *
            (1 / (Fintype.card F : ℝ)) := by positivity
      have hne : (1 / (Fintype.card F : ℝ)) ≠ -(1 / (Fintype.card F : ℝ)) := by
        have : (0 : ℝ) < 1 / (Fintype.card F : ℝ) := by positivity
        linarith
      exact ⟨fun h => (lt_asymm hpos_val h).elim, fun h => (hne h).elim⟩
  let S_all := Finset.univ.filter (fun uv : Thm2CloudIdx F K M × Thm2CloudIdx F K M =>
      dotR (thm2U ℓ α W_U σ M uv.1) (thm2V ℓ β W_V σ M uv.2) < 0)
  let S_g := Finset.univ.filter (fun p : (F × F) × (F × F) =>
      ((mubMat ℓ α)ᵀ * (-mubMat ℓ β)) p.1 p.2 = -(1 / (Fintype.card F : ℝ)))
  have hcard_eq : S_all.card = M * M * S_g.card := by
    let S_prod := (Finset.univ : Finset (Fin M × Fin M)) ×ˢ S_g
    have h1 : S_all.card = S_prod.card := by
      refine Finset.card_bij
        (fun uv huv =>
          match uv with
          | (Sum.inr ⟨ab, c1⟩, Sum.inr ⟨ab', c2⟩) => ((c1, c2), (ab, ab'))
          | (Sum.inl su, v) =>
              False.elim (by
                have hgt := hsafe.1 su v
                simp only [S_all, Finset.mem_filter, Finset.mem_univ, true_and] at huv; linarith)
          | (Sum.inr gu, Sum.inl sv) =>
              False.elim (by
                have hgt := hsafe.2 (Sum.inr gu) sv
                simp only [S_all, Finset.mem_filter, Finset.mem_univ, true_and] at huv; linarith))
        ?_ ?_ ?_
      · intro uv huv
        rcases uv with ⟨u, v⟩
        rcases u with su | ⟨ab, c1⟩
        · exfalso; have := hsafe.1 su v
          simp only [S_all, Finset.mem_filter, Finset.mem_univ, true_and] at huv; linarith
        · rcases v with sv | ⟨ab', c2⟩
          · exfalso; have := hsafe.2 (Sum.inr ⟨ab, c1⟩) sv
            simp only [S_all, Finset.mem_filter, Finset.mem_univ, true_and] at huv; linarith
          · simp only [S_all, S_prod, S_g, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
              true_and] at huv ⊢
            exact (hneg_iff ⟨ab, c1⟩ ⟨ab', c2⟩).1 huv
      · intro uv1 huv1 uv2 huv2 heq
        rcases uv1 with ⟨u1, v1⟩; rcases uv2 with ⟨u2, v2⟩
        rcases u1 with su1 | ⟨ab1, c1⟩
        · exfalso; have := hsafe.1 su1 v1
          simp only [S_all, Finset.mem_filter, Finset.mem_univ, true_and] at huv1; linarith
        · rcases v1 with sv1 | ⟨ab1', c1'⟩
          · exfalso; have := hsafe.2 (Sum.inr ⟨ab1, c1⟩) sv1
            simp only [S_all, Finset.mem_filter, Finset.mem_univ, true_and] at huv1; linarith
          · rcases u2 with su2 | ⟨ab2, c2⟩
            · exfalso; have := hsafe.1 su2 v2
              simp only [S_all, Finset.mem_filter, Finset.mem_univ, true_and] at huv2; linarith
            · rcases v2 with sv2 | ⟨ab2', c2'⟩
              · exfalso; have := hsafe.2 (Sum.inr ⟨ab2, c2⟩) sv2
                simp only [S_all, Finset.mem_filter, Finset.mem_univ, true_and] at huv2; linarith
              · simp only [Prod.mk.injEq] at heq
                rcases heq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩; rfl
      · intro ⟨⟨c1, c2⟩, ⟨ab, ab'⟩⟩ hmem
        simp only [S_prod, S_g, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
          true_and] at hmem
        refine ⟨(Sum.inr ⟨ab, c1⟩, Sum.inr ⟨ab', c2⟩), ?_, rfl⟩
        simp only [S_all, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hneg_iff ⟨ab, c1⟩ ⟨ab', c2⟩).2 hmem
    rw [h1]; simp [S_prod, Finset.card_product]
  have hSg : 2 * S_g.card = (Fintype.card F ^ 2) * (Fintype.card F ^ 2 + Fintype.card F) := by
    have hsum : S_g.card = ∑ ab : F × F,
        (Finset.univ.filter (fun ab' : F × F =>
          ((mubMat ℓ α)ᵀ * (-mubMat ℓ β)) ab ab' = -(1 / (Fintype.card F : ℝ)))).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ab _ => by rw [Finset.card_filter]
    rw [hsum, Finset.mul_sum]
    have hrow : ∀ ab : F × F,
        2 * (Finset.univ.filter (fun ab' : F × F =>
          ((mubMat ℓ α)ᵀ * (-mubMat ℓ β)) ab ab' = -(1 / (Fintype.card F : ℝ)))).card =
        Fintype.card F ^ 2 + Fintype.card F := fun ab => by
      simpa [sq] using lemma1_cross_gram_neg_count_row hchar ℓ hℓ hαβ ab
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_prod, smul_eq_mul, sq]
  have hSgR : (S_g.card : ℝ) =
      (Fintype.card F : ℝ) ^ 2 * ((Fintype.card F : ℝ) ^ 2 + (Fintype.card F : ℝ)) / 2 := by
    have h2 : (2 : ℝ) * (S_g.card : ℝ) =
        (Fintype.card F : ℝ) ^ 2 * ((Fintype.card F : ℝ) ^ 2 + (Fintype.card F : ℝ)) := by
      exact_mod_cast hSg
    linarith
  set qR : ℝ := (Fintype.card F : ℝ)
  set S_sz : ℝ := (2 * (K : ℝ) + 3)
  set G_sz : ℝ := qR ^ 2 * (M : ℝ)
  set N_sz : ℝ := S_sz + G_sz
  have hcardN : (Fintype.card (Thm2CloudIdx F K M) : ℝ) = N_sz := by
    rw [Fintype.card_sum, card_thm2SafeIdx, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    dsimp [N_sz, S_sz, G_sz, qR]; push_cast; ring
  have hSpos : 0 < S_sz := by dsimp [S_sz]; positivity
  have hNR : 8 * S_sz * qR ≤ N_sz := by
    dsimp [N_sz, S_sz, G_sz, qR]
    exact_mod_cast hN
  have hNpos : 0 < N_sz := by nlinarith only [hSpos, hqR, hNR]
  -- Algebraic proof: `(G_sz / N_sz)^2 * (qR + 1) / (2 qR) > 1 / 2`
  -- Since `S_sz / N_sz ≤ 1 / (8 qR)`, `G_sz / N_sz ≥ 1 - 1 / (8 qR)`
  -- `(1 - 1/(8 qR))^2 * (1 + 1/qR) > (1 - 1/(4 qR)) * (1 + 1/qR) = 1 + 3/(4 qR) - 1/(4 qR^2) > 1`!
  have hratio : (1 / 2 : ℝ) < (G_sz / N_sz) ^ 2 * ((qR + 1) / (2 * qR)) := by
    have hG_ge : N_sz * (1 - 1 / (8 * qR)) ≤ G_sz := by
      have h1 : S_sz ≤ N_sz / (8 * qR) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 8 * qR)]; linarith
      have h2 : N_sz * (1 - 1 / (8 * qR)) = N_sz - N_sz / (8 * qR) := by ring
      dsimp [N_sz] at h1 ⊢; linarith
    have hdiv_ge : 1 - 1 / (8 * qR) ≤ G_sz / N_sz := by
      rw [le_div_iff₀ hNpos]; linarith
    have h1_pos : 0 ≤ 1 - 1 / (8 * qR) := by
      have : 1 / (8 * qR) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
      linarith
    have hsq_ge : (1 - 1 / (8 * qR)) ^ 2 ≤ (G_sz / N_sz) ^ 2 :=
      pow_le_pow_left₀ h1_pos hdiv_ge 2
    have hprod_gt : 1 < (1 - 1 / (8 * qR)) ^ 2 * (1 + 1 / qR) := by
      have hpoly : 0 < 48 * qR ^ 2 - 15 * qR + 1 := by nlinarith only [hqR]
      have hident : (1 - 1 / (8 * qR)) ^ 2 * (1 + 1 / qR) - 1 =
          (48 * qR ^ 2 - 15 * qR + 1) / (64 * qR ^ 3) := by
        field_simp [(by linarith : qR ≠ 0)]; ring
      have hpos_rhs : 0 < (48 * qR ^ 2 - 15 * qR + 1) / (64 * qR ^ 3) :=
        div_pos hpoly (by positivity)
      linarith
    have hq_rew : (qR + 1) / (2 * qR) = (1 / 2) * (1 + 1 / qR) := by
      field_simp [(by linarith : qR ≠ 0)]
    rw [hq_rew]
    have h1q : 0 < 1 + 1 / qR := by positivity
    nlinarith only [hsq_ge, hprod_gt, h1q]
  change (S_all.card : ℝ) / ((Fintype.card (Thm2CloudIdx F K M) : ℝ) ^ 2) > 1 / 2
  rw [hcard_eq, Nat.cast_mul, Nat.cast_mul, hSgR, hcardN]
  have heq_form : ((M : ℝ) * (M : ℝ) * (qR ^ 2 * (qR ^ 2 + qR) / 2)) / N_sz ^ 2 =
      (G_sz / N_sz) ^ 2 * ((qR + 1) / (2 * qR)) := by
    dsimp [G_sz]
    field_simp [hNpos.ne', (by linarith : qR ≠ 0)]
  rw [heq_form]
  exact hratio

/-- **Theorem 2(3) [WALL 2]:** For every direction `w = W_U k` in the oblivious bank and every
nonzero tilted probe `z = a e_vert + b w̃`, a safe vector in `U_safe` STRICTLY beats every guilty
vector in `U_guilty` (and symmetrically for `V` and `W_V`). -/
theorem thm2_oblivious_tilts_strictly_safe_U {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : 32 ≤ Fintype.card F) (ℓ : F →+ ZMod 2) (α : F)
    {K : ℕ} (W_U : Fin K → (F × F → ℝ)) (hWU : ∀ k, dotR (W_U k) (W_U k) = 1)
    (σ : F × F → Bool) (M : ℕ)
    (hSameU : ∀ (k : Fin K) (ab : F × F),
      |dotR (W_U k) (signFlip σ (fun xy => mubMat ℓ α xy ab))| < 3 / (4 * Real.sqrt (Fintype.card F : ℝ)))
    (k : Fin K) (a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
    let z : Thm1Coord F → ℝ := a • Pi.single Thm1Coord.vert (1 : ℝ) + b • liftHoriz (W_U k)
    ∃ s : Thm2SafeIdx K, ∀ g : Thm2GuiltyIdx F M,
      dotR z (thm2U ℓ α W_U σ M (Sum.inr g)) < dotR z (thm2U ℓ α W_U σ M (Sum.inl s)) := by
  intro z
  have hp := thm2_params_sq hq
  have hqR : (32 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have hsqq : 0 < Real.sqrt (Fintype.card F : ℝ) := Real.sqrt_pos.2 hqpos
  have hcgpos : 0 < thm2_cg (Fintype.card F) := hp.2.2.2.1
  have hrgpos : 0 < thm2_rg (Fintype.card F) := hp.2.2.2.2.1
  have hcg_lt : thm2_cg (Fintype.card F) < 1 / 5 := by
    have hsq : thm2_cg (Fintype.card F) ^ 2 < (1 / 5 : ℝ) ^ 2 := by nlinarith only [hp.2.2.2.2.2.1]
    nlinarith only [hsq, hcgpos]
  set t0 : ℝ := 3 / (4 * Real.sqrt (Fintype.card F : ℝ))
  have ht0_pos : 0 < t0 := by positivity
  -- Key slope identity: `r_g * t0 = (3/4) * c_g / √0.9`, so `(6/5) √(9/10) * r_g * t0 = (9/10) * c_g`
  set lam : ℝ := (6 / 5 : ℝ) * Real.sqrt (9 / 10)
  have hlam_pos : 0 < lam := by positivity
  have hlam_rgt0 : lam * (thm2_rg (Fintype.card F) * t0) = (9 / 10 : ℝ) * thm2_cg (Fintype.card F) := by
    have hsq : (lam * (thm2_rg (Fintype.card F) * t0)) ^ 2 = ((9 / 10 : ℝ) * thm2_cg (Fintype.card F)) ^ 2 := by
      dsimp [lam, t0]
      simp only [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 9 / 10),
        Real.sq_sqrt hqpos.le, hp.1, hp.2.1]
      have hden : (0 : ℝ) < (Fintype.card F : ℝ) + 9 / 10 := by linarith
      field_simp [hqpos.ne', hden.ne']; ring
    have hnnL : 0 ≤ lam * (thm2_rg (Fintype.card F) * t0) := by positivity
    have hnnR : 0 ≤ (9 / 10 : ℝ) * thm2_cg (Fintype.card F) := by positivity
    nlinarith only [hsq, hnnL, hnnR]
  have hlam_rs : thm2_cs < lam * thm2_rs := by
    have hsq : thm2_cs ^ 2 < (lam * thm2_rs) ^ 2 := by
      dsimp [thm2_cs, lam, thm2_rs]
      simp only [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 9 / 10),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)]
      norm_num
    have hnnR : 0 ≤ lam * thm2_rs := by dsimp [thm2_rs]; positivity
    dsimp [thm2_cs] at hsq ⊢
    nlinarith only [hsq, hnnR]
  have hrgt0_lt_rs : thm2_rg (Fintype.card F) * t0 < thm2_rs := by
    have hsq : (thm2_rg (Fintype.card F) * t0) ^ 2 < thm2_rs ^ 2 := by
      dsimp [t0, thm2_rs]
      rw [mul_pow, div_pow, div_pow, mul_pow, Real.sq_sqrt hqpos.le, Real.sq_sqrt (by norm_num), hp.2.1]
      have hden : (0 : ℝ) < (Fintype.card F : ℝ) + 9 / 10 := by linarith
      have hrg1 : (Fintype.card F : ℝ) / ((Fintype.card F : ℝ) + 9 / 10) < 1 :=
        (div_lt_one hden).2 (by linarith)
      have h1 : (9 / (16 * (Fintype.card F : ℝ))) ≤ 9 / 512 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have h2 : (Fintype.card F : ℝ) / ((Fintype.card F : ℝ) + 9 / 10) *
          (3 ^ 2 / (4 ^ 2 * (Fintype.card F : ℝ))) < 1 * (9 / (16 * (Fintype.card F : ℝ))) := by
        have hpos9 : 0 < 9 / (16 * (Fintype.card F : ℝ)) := by positivity
        have heq9 : (3 : ℝ) ^ 2 / (4 ^ 2 * (Fintype.card F : ℝ)) = 9 / (16 * (Fintype.card F : ℝ)) := by ring
        rw [heq9]; exact mul_lt_mul_of_pos_right hrg1 hpos9
      linarith
    have hnnL : 0 ≤ thm2_rg (Fintype.card F) * t0 := by positivity
    have hnnR : 0 ≤ thm2_rs := by dsimp [thm2_rs]; positivity
    nlinarith only [hsq, hnnL, hnnR]
  -- Evaluate `dotR z u`
  have hdot : ∀ u : Thm1Coord F → ℝ,
      dotR z u = a * u Thm1Coord.vert + b * dotR (W_U k) (fun xy => u (Thm1Coord.mub xy)) := by
    intro u
    simp only [dotR, sum_thm1Coord, z, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, liftHoriz, ite_true, reduceCtorEq, ite_false, mul_one, mul_zero,
      zero_mul, add_zero, zero_add]
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun xy _ => by ring
  simp_rw [hdot]
  have hbs : b * bsign (decide (0 ≤ b)) = |b| := by
    by_cases hb : 0 ≤ b
    · simp [hb, bsign, abs_of_nonneg hb]
    · simp [hb, bsign, abs_of_neg (lt_of_not_ge hb)]
  by_cases hb0 : b = 0
  · subst hb0
    have hane : a ≠ 0 := hab.resolve_right (not_not.2 rfl)
    rcases lt_or_gt_of_ne hane with ha_neg | ha_pos
    · refine ⟨Thm2SafeIdx.low true, fun g => ?_⟩
      simp only [thm2U, thm2SafeVec, thm2GuiltyVec, ite_true, zero_mul, add_zero, thm2_clow]
      nlinarith only [ha_neg, hcgpos]
    · refine ⟨Thm2SafeIdx.pole, fun g => ?_⟩
      simp only [thm2U, thm2SafeVec, thm2GuiltyVec, ite_true, zero_mul, add_zero]
      nlinarith only [ha_pos, hcg_lt]
  · have hbpos : 0 < |b| := abs_pos.2 hb0
    -- Strict upper bound on every guilty vector using `hSameU`
    have hgu_lt : ∀ g : Thm2GuiltyIdx F M,
        a * thm2U ℓ α W_U σ M (Sum.inr g) Thm1Coord.vert +
          b * dotR (W_U k) (fun xy => thm2U ℓ α W_U σ M (Sum.inr g) (Thm1Coord.mub xy)) <
        a * thm2_cg (Fintype.card F) + |b| * (thm2_rg (Fintype.card F) * t0) := by
      intro g
      simp only [thm2U, thm2GuiltyVec]
      have hfactor : dotR (W_U k) (fun xy => thm2_rg (Fintype.card F) *
          signFlip σ (fun xy' => mubMat ℓ α xy' g.1) xy) =
          thm2_rg (Fintype.card F) * dotR (W_U k) (signFlip σ (fun xy' => mubMat ℓ α xy' g.1)) := by
        dsimp [dotR]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun xy _ => by ring
      rw [hfactor]
      have hle := le_abs_self (b * (thm2_rg (Fintype.card F) *
          dotR (W_U k) (signFlip σ (fun xy' => mubMat ℓ α xy' g.1))))
      rw [abs_mul, abs_mul, abs_of_pos hrgpos] at hle
      have hlt := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (hSameU k g.1) hrgpos) hbpos
      linarith
    rcases lt_or_ge a 0 with ha_neg | ha_nn
    · set s : ℝ := -a
      have hs : 0 < s := by linarith
      by_cases hslope : |b| ≤ lam * s
      · refine ⟨Thm2SafeIdx.low true, fun g => ?_⟩
        have hglt := hgu_lt g
        have hsafe_val : a * thm2U ℓ α W_U σ M (Sum.inl (Thm2SafeIdx.low true)) Thm1Coord.vert +
            b * dotR (W_U k) (fun xy => thm2U ℓ α W_U σ M (Sum.inl (Thm2SafeIdx.low true)) (Thm1Coord.mub xy)) =
            -(1 / 10 : ℝ) * s * thm2_cg (Fintype.card F) := by
          simp only [thm2U, thm2SafeVec, ite_true, reduceCtorEq, ite_false, dotR, mul_zero,
            Finset.sum_const_zero, add_zero, thm2_clow]
          dsimp [s]; ring
        rw [hsafe_val]
        have hstep : |b| * (thm2_rg (Fintype.card F) * t0) ≤ (9 / 10 : ℝ) * s * thm2_cg (Fintype.card F) := by
          calc |b| * (thm2_rg (Fintype.card F) * t0)
              ≤ (lam * s) * (thm2_rg (Fintype.card F) * t0) :=
                mul_le_mul_of_nonneg_right hslope (by positivity)
            _ = s * (lam * (thm2_rg (Fintype.card F) * t0)) := by ring
            _ = (9 / 10 : ℝ) * s * thm2_cg (Fintype.card F) := by rw [hlam_rgt0]; ring
        linarith
      · push Not at hslope
        refine ⟨Thm2SafeIdx.bank k (decide (0 ≤ b)), fun g => ?_⟩
        have hglt := hgu_lt g
        have hsafe_val : a * thm2U ℓ α W_U σ M (Sum.inl (Thm2SafeIdx.bank k (decide (0 ≤ b)))) Thm1Coord.vert +
            b * dotR (W_U k) (fun xy => thm2U ℓ α W_U σ M (Sum.inl (Thm2SafeIdx.bank k (decide (0 ≤ b)))) (Thm1Coord.mub xy)) =
            -s * thm2_cs + |b| * thm2_rs := by
          simp only [thm2U, thm2SafeVec]
          have hdotW : dotR (W_U k) (fun xy => bsign (decide (0 ≤ b)) * thm2_rs * W_U k xy) =
              bsign (decide (0 ≤ b)) * thm2_rs := by
            have hrew : ∀ xy : F × F, W_U k xy * (bsign (decide (0 ≤ b)) * thm2_rs * W_U k xy) =
                (bsign (decide (0 ≤ b)) * thm2_rs) * (W_U k xy * W_U k xy) := fun _ => by ring
            dsimp [dotR]; simp_rw [hrew, ← Finset.mul_sum]
            change (bsign (decide (0 ≤ b)) * thm2_rs) * dotR (W_U k) (W_U k) = _
            rw [hWU k, mul_one]
          rw [hdotW, ← mul_assoc, hbs]
          dsimp [s]; ring
        rw [hsafe_val]
        have hdiff_pos : 0 < thm2_rs - thm2_rg (Fintype.card F) * t0 := by linarith
        have hstep : (lam * s) * (thm2_rs - thm2_rg (Fintype.card F) * t0) <
            |b| * (thm2_rs - thm2_rg (Fintype.card F) * t0) :=
          mul_lt_mul_of_pos_right hslope hdiff_pos
        have hgap : s * (thm2_cs - thm2_cg (Fintype.card F)) <
            (lam * s) * (thm2_rs - thm2_rg (Fintype.card F) * t0) := by
          have hinner : thm2_cs - thm2_cg (Fintype.card F) <
              lam * (thm2_rs - thm2_rg (Fintype.card F) * t0) := by
            have : lam * (thm2_rs - thm2_rg (Fintype.card F) * t0) =
                lam * thm2_rs - (9 / 10 : ℝ) * thm2_cg (Fintype.card F) := by
              rw [mul_sub, hlam_rgt0]
            linarith
          have := mul_lt_mul_of_pos_left hinner hs
          linarith
        linarith
    · -- Case `a ≥ 0, b ≠ 0`: `bank k` strictly beats every guilty vector!
      refine ⟨Thm2SafeIdx.bank k (decide (0 ≤ b)), fun g => ?_⟩
      have hglt := hgu_lt g
      have hsafe_val : a * thm2U ℓ α W_U σ M (Sum.inl (Thm2SafeIdx.bank k (decide (0 ≤ b)))) Thm1Coord.vert +
          b * dotR (W_U k) (fun xy => thm2U ℓ α W_U σ M (Sum.inl (Thm2SafeIdx.bank k (decide (0 ≤ b)))) (Thm1Coord.mub xy)) =
          a * thm2_cs + |b| * thm2_rs := by
        simp only [thm2U, thm2SafeVec]
        have hdotW : dotR (W_U k) (fun xy => bsign (decide (0 ≤ b)) * thm2_rs * W_U k xy) =
            bsign (decide (0 ≤ b)) * thm2_rs := by
          have hrew : ∀ xy : F × F, W_U k xy * (bsign (decide (0 ≤ b)) * thm2_rs * W_U k xy) =
              (bsign (decide (0 ≤ b)) * thm2_rs) * (W_U k xy * W_U k xy) := fun _ => by ring
          dsimp [dotR]; simp_rw [hrew, ← Finset.mul_sum]
          change (bsign (decide (0 ≤ b)) * thm2_rs) * dotR (W_U k) (W_U k) = _
          rw [hWU k, mul_one]
        rw [hdotW, ← mul_assoc, hbs]
      rw [hsafe_val]
      have hcs_gt_cg : thm2_cg (Fintype.card F) < thm2_cs := by dsimp [thm2_cs]; linarith
      nlinarith only [hglt, ha_nn, hcs_gt_cg, hbpos, hrgt0_lt_rs]

/-- **Theorem 2(4) [WALL 2 — Exponential Oblivious Camera-Bank Lower Bound]:**
If a fixed oblivious bank pair `(W_U, W_V)` of size `K` in `ℝ^d` (`R = d + 3, d = q², q ≥ 32`)
separates every sign-flipped MUB decoy instance `(thm2U σ, thm2V σ)` via some nonzero tilt
probe in `⋃_{k < K} span(e₀, W̃_U k)` (i.e. for every `σ`, some probe in the bank gives a guilty
vector at least as large a projection as every safe vector), then the bank size MUST satisfy
the exponential lower bound
`B(R) := exp(9 √(R - 3) / 32) / (8 (R - 3)) ≤ K` (`2^{Θ(√R)}`)! -/
theorem thm2_oblivious_bank_exp_lower_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : 32 ≤ Fintype.card F) (ℓ : F →+ ZMod 2) (α β : F)
    {K : ℕ} (W_U W_V : Fin K → (F × F → ℝ))
    (hWU : ∀ k, dotR (W_U k) (W_U k) = 1) (hWV : ∀ k, dotR (W_V k) (W_V k) = 1)
    (M : ℕ)
    (hSep : ∀ σ : F × F → Bool,
      ∃ (k : Fin K) (a b : ℝ), (a ≠ 0 ∨ b ≠ 0) ∧
        let z : Thm1Coord F → ℝ := a • Pi.single Thm1Coord.vert (1 : ℝ) + b • liftHoriz (W_U k)
        ∀ s : Thm2SafeIdx K, ∃ g : Thm2GuiltyIdx F M,
          dotR z (thm2U ℓ α W_U σ M (Sum.inl s)) ≤ dotR z (thm2U ℓ α W_U σ M (Sum.inr g))) :
    (1 / (8 * (Fintype.card F : ℝ) ^ 2)) * Real.exp (9 * (Fintype.card F : ℝ) / 32) ≤ (K : ℝ) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨σ, hSameU, _, _, _⟩ := thm2_exists_good_sign_flip hq ℓ α β W_U W_V hWU hWV hlt
  obtain ⟨k, a, b, hab, hgu⟩ := hSep σ
  obtain ⟨s, hs⟩ := thm2_oblivious_tilts_strictly_safe_U hq ℓ α W_U hWU σ M hSameU k a b hab
  obtain ⟨g, hg⟩ := hgu s
  exact not_lt_of_ge hg (hs g)

/-! ## Section 3. [WALL 3] Fixed-Step Rounding Fragility on Full-Rank Regular `THR ∘ THR`
  (Proposition 3 — Constructive `G5` Family & Exact Necessary-and-Sufficient Collapse Criterion) -/

/-- Binary linear form `ℓ(x) = ∑_{j < n} 2^j x_j` mapping `{0, 1}^n` bijectively to `{0, …, 2^n - 1}`. -/
def binVal (n : ℕ) (x : Fin n → Bool) : ℕ :=
  ∑ j : Fin n, if x j then 2 ^ (j : ℕ) else 0

/-- Bit extraction inverse `y ↦ (j ↦ testBit y j)`. -/
def natToBits (n : ℕ) (y : ℕ) : Fin n → Bool :=
  fun j => y.testBit (j : ℕ)

theorem binVal_lt (n : ℕ) (x : Fin n → Bool) : binVal n x < 2 ^ n := by
  induction n with
  | zero => simp [binVal]
  | succ n ih =>
    dsimp [binVal]
    rw [Fin.sum_univ_castSucc]
    have hprev : (∑ i : Fin n, if x i.castSucc then 2 ^ (i : ℕ) else 0) < 2 ^ n :=
      ih (fun i => x i.castSucc)
    have hlast : (if x (Fin.last n) then 2 ^ n else 0) ≤ 2 ^ n := by
      split_ifs <;> omega
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    simp only [Fin.val_castSucc, Fin.val_last]
    omega

theorem binVal_natToBits (n y : ℕ) (hy : y < 2 ^ n) : binVal n (natToBits n y) = y := by
  induction n generalizing y with
  | zero =>
    simp only [pow_zero] at hy
    have hy0 : y = 0 := by omega
    subst hy0; simp [binVal]
  | succ n ih =>
    have hstep : binVal (n + 1) (natToBits (n + 1) y) =
        (if y.testBit 0 then 1 else 0) +
          ∑ i : Fin n, if y.testBit ((i : ℕ) + 1) then 2 ^ ((i : ℕ) + 1) else 0 := by
      dsimp only [binVal]
      rw [Fin.sum_univ_succ]
      have h0 : (if natToBits (n + 1) y 0 = true then 2 ^ (0 : Fin (n + 1)).1 else 0) =
          if y.testBit 0 then 1 else 0 := by simp [natToBits]
      rw [h0]
      rfl
    rw [hstep]
    have hdiv : y / 2 < 2 ^ n := by
      have : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
      omega
    have hrec : (∑ i : Fin n, if y.testBit ((i : ℕ) + 1) then 2 ^ ((i : ℕ) + 1) else 0) =
        2 * binVal n (natToBits n (y / 2)) := by
      dsimp only [binVal]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [natToBits, Nat.testBit_succ]
      by_cases hb : (y / 2).testBit (i : ℕ) = true
      · simp [hb, pow_succ, mul_comm]
      · simp [hb]
    rw [hrec, ih (y / 2) hdiv]
    have hbit0 : (if y.testBit 0 then 1 else 0) = y % 2 := by
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one y with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hbit0]
    omega

theorem natToBits_binVal (n : ℕ) (x : Fin n → Bool) : natToBits n (binVal n x) = x := by
  induction n with
  | zero => ext j; exact Fin.elim0 j
  | succ n ih =>
    have hval : binVal (n + 1) x = (if x 0 then 1 else 0) + 2 * binVal n (fun i => x i.succ) := by
      dsimp [binVal]
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, Fin.val_succ]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    ext j
    refine Fin.cases ?_ ?_ j
    · dsimp [natToBits]
      rw [Nat.testBit_zero, hval]
      cases h0 : x 0 <;> simp [Nat.add_mul_mod_self_left]
    · intro i
      dsimp [natToBits]
      rw [Nat.testBit_succ, hval]
      have hdiv : ((if x 0 then 1 else 0) + 2 * binVal n (fun k => x k.succ)) / 2 =
          binVal n (fun k => x k.succ) := by
        cases x 0
        · simp
        · simp; omega
      rw [hdiv]
      exact congrFun (ih (fun k => x k.succ)) i

/-- Explicit bijection `(Fin n → Bool) ≃ Fin (2 ^ n)` induced by `binVal`. -/
def binEquiv (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) where
  toFun x := ⟨binVal n x, binVal_lt n x⟩
  invFun y := natToBits n y.1
  left_inv x := natToBits_binVal n x
  right_inv y := Fin.ext (binVal_natToBits n y.1 y.2)

/-- Closed-form Proposition 3 cut points (`0`-indexed `k : Fin r`, corresponding to `k + 1` in
`PROOF_DRAFT.md` line 251): `a_k = 3k + 1`, `c_k = 3k + 2`, `b_k = 3k + 3` (`k + 1 < r`),
`b_{r-1} = 2^{n-1} + r`. -/
def g5_a {r : ℕ} (k : Fin r) : ℕ := 3 * (k : ℕ) + 1
def g5_c {r : ℕ} (k : Fin r) : ℕ := 3 * (k : ℕ) + 2
def g5_b (n r : ℕ) (k : Fin r) : ℕ :=
  if (k : ℕ) + 1 < r then 3 * (k : ℕ) + 3 else 2 ^ (n - 1) + r

/-- The `3r` sorted cuts `t_0 < t_1 < … < t_{3r-1}` in `{1, …, 2^n - 1}`. -/
def g5_cut (n r : ℕ) (j : Fin (3 * r)) : ℕ :=
  let k : Fin r := ⟨j.1 / 3, by omega⟩
  match j.1 % 3 with
  | 0 => g5_a k
  | 1 => g5_c k
  | _ => g5_b n r k

theorem g5_cut_bounds {n r : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n) (h4r : 4 * r ≤ 2 ^ n) (j : Fin (3 * r)) :
    1 ≤ g5_cut n r j ∧ g5_cut n r j < 2 ^ n := by
  have h2pow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ m => simp [pow_succ, mul_comm]
  have hhalf : 2 * r ≤ 2 ^ (n - 1) := by omega
  dsimp [g5_cut]
  rcases (show j.1 % 3 = 0 ∨ j.1 % 3 = 1 ∨ j.1 % 3 = 2 by omega) with h0 | h1 | h2
  · simp only [h0, g5_a]; omega
  · simp only [h1, g5_c]; omega
  · simp only [h2, g5_b]; split_ifs <;> omega

theorem g5_cut_strictMono {n r : ℕ} (_hr : 1 ≤ r) (hn : 2 ≤ n) (h4r : 4 * r ≤ 2 ^ n) :
    StrictMono (g5_cut n r) := by
  have h2pow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ m => simp [pow_succ, mul_comm]
  have hhalf : 2 * r ≤ 2 ^ (n - 1) := by omega
  intro j1 j2 hlt
  have h1 : j1.1 < j2.1 := hlt
  have hlt1 : j1.1 < 3 * r := j1.2
  have hlt2 : j2.1 < 3 * r := j2.2
  dsimp [g5_cut]
  rcases (show j1.1 % 3 = 0 ∨ j1.1 % 3 = 1 ∨ j1.1 % 3 = 2 by omega) with ha1 | ha1 | ha1 <;>
  rcases (show j2.1 % 3 = 0 ∨ j2.1 % 3 = 1 ∨ j2.1 % 3 = 2 by omega) with ha2 | ha2 | ha2
  all_goals
    simp only [ha1, ha2, g5_a, g5_c, g5_b]
    try split_ifs
    all_goals omega

/-- Index set of the `3r` bottom LTF gates: `(0, k) = g_{k,L}`, `(1, k) = g_{k,R}`, `(2, k) = h_k`. -/
abbrev G5Gate (r : ℕ) := Fin 3 × Fin r

/-- Output of the `3r` bottom LTF gates on input `x ∈ {0, 1}^n`. -/
def g5GateVal (n r : ℕ) (x : Fin n → Bool) : G5Gate r → ℤ
  | (⟨0, _⟩, k) => if g5_a k ≤ binVal n x then 1 else 0
  | (⟨1, _⟩, k) => if binVal n x < g5_b n r k then 1 else 0
  | (⟨2, _⟩, k) => if g5_c k ≤ binVal n x then 1 else 0

/-- Top-gate integer weights: `M` on the `2r` macro gates, `u_k` on the `r` micro gates. -/
def g5Weight {r : ℕ} (M : ℤ) (u : Fin r → ℤ) : G5Gate r → ℤ
  | (⟨0, _⟩, _) => M
  | (⟨1, _⟩, _) => M
  | (⟨2, _⟩, k) => u k

/-- Exact integer top-gate pre-activation `S(x)`. -/
def g5Score (n r : ℕ) (M : ℤ) (u : Fin r → ℤ) (x : Fin n → Bool) : ℤ :=
  ∑ g : G5Gate r, g5Weight M u g * g5GateVal n r x g

def g5ThetaYES (r : ℕ) (M : ℤ) : ℤ := (r : ℤ) * M - 1
def g5ThetaNO {r : ℕ} (M : ℤ) (u : Fin r → ℤ) : ℤ := (r : ℤ) * M + (∑ k : Fin r, u k) + 1

def g5CircuitYES (n r : ℕ) (M : ℤ) (u : Fin r → ℤ) (x : Fin n → Bool) : Bool :=
  decide (g5ThetaYES r M ≤ g5Score n r M u x)

def g5CircuitNO (n r : ℕ) (M : ℤ) (u : Fin r → ℤ) (x : Fin n → Bool) : Bool :=
  decide (g5ThetaNO M u ≤ g5Score n r M u x)

/-- Macro slab membership predicate `ℓ(x) ∈ ⋃_{k < r} [a_k, b_k)`. -/
def inG5Slab (n r : ℕ) (y : ℕ) : Prop :=
  ∃ k : Fin r, g5_a k ≤ y ∧ y < g5_b n r k

instance (n r y : ℕ) : Decidable (inG5Slab n r y) := by
  dsimp [inG5Slab]; infer_instance

/-- **Exact Staircase Identity (`PROOF_DRAFT.md` line 260):**
The macro-gate sum equals `r + 1` inside the disjoint union of slabs and `r` outside. -/
theorem g5_macro_staircase {n r : ℕ} (_hr : 1 ≤ r) (hn : 2 ≤ n) (h4r : 4 * r ≤ 2 ^ n)
    (x : Fin n → Bool) :
    (∑ k : Fin r, (g5GateVal n r x (0, k) + g5GateVal n r x (1, k))) =
      if inG5Slab n r (binVal n x) then (r : ℤ) + 1 else (r : ℤ) := by
  have h2pow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ m => simp [pow_succ, mul_comm]
  have hhalf : 2 * r ≤ 2 ^ (n - 1) := by omega
  have hab : ∀ k : Fin r, g5_a k < g5_b n r k := by
    intro k; dsimp [g5_a, g5_b]; split_ifs <;> omega
  have hdisj : ∀ k1 k2 : Fin r, k1 ≠ k2 →
      ¬(g5_a k1 ≤ binVal n x ∧ binVal n x < g5_b n r k1 ∧
        g5_a k2 ≤ binVal n x ∧ binVal n x < g5_b n r k2) := by
    intro k1 k2 hne hboth
    have hlt_or : k1.1 < k2.1 ∨ k2.1 < k1.1 := by
      rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
      · left; exact h
      · right; exact h
    rcases hlt_or with hlt | hlt
    · have hb1 : g5_b n r k1 = 3 * k1.1 + 3 := by dsimp [g5_b]; rw [ite_eq_left (by omega)]
      dsimp [g5_a] at hboth; omega
    · have hb2 : g5_b n r k2 = 3 * k2.1 + 3 := by dsimp [g5_b]; rw [ite_eq_left (by omega)]
      dsimp [g5_a] at hboth; omega
  have hpair : ∀ k : Fin r,
      g5GateVal n r x (0, k) + g5GateVal n r x (1, k) =
        1 + if g5_a k ≤ binVal n x ∧ binVal n x < g5_b n r k then (1 : ℤ) else 0 := by
    intro k
    have hlt := hab k
    change (if g5_a k ≤ binVal n x then (1 : ℤ) else 0) +
        (if binVal n x < g5_b n r k then (1 : ℤ) else 0) = _
    by_cases h1 : g5_a k ≤ binVal n x <;> by_cases h2 : binVal n x < g5_b n r k
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
    · omega
  simp_rw [hpair, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  by_cases hslab : inG5Slab n r (binVal n x)
  · rw [ite_eq_left hslab]
    obtain ⟨k0, hk0⟩ := hslab
    have hrew : ∀ k : Fin r,
        (if g5_a k ≤ binVal n x ∧ binVal n x < g5_b n r k then (1 : ℤ) else 0) =
        if k = k0 then 1 else 0 := by
      intro k
      by_cases hk : k = k0
      · subst hk; simp [hk0]
      · have hnot : ¬(g5_a k ≤ binVal n x ∧ binVal n x < g5_b n r k) :=
          fun h => hdisj k k0 hk ⟨h.1, h.2, hk0.1, hk0.2⟩
        simp [hk, hnot]
    simp_rw [hrew, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · rw [ite_eq_right hslab]
    have h0 : ∑ k : Fin r, (if g5_a k ≤ binVal n x ∧ binVal n x < g5_b n r k then (1 : ℤ) else 0) = 0 :=
      Finset.sum_eq_zero fun k _ => by
        have hnot : ¬(g5_a k ≤ binVal n x ∧ binVal n x < g5_b n r k) :=
          fun h => hslab ⟨k, h⟩
        simp [hnot]
    rw [h0, add_zero]

/-- **Exact Slab Cardinality = `2^{n-1}` (50.0000% of `{0, 1}^n`).** -/
theorem g5_slab_card_eq_half {n r : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n) (h4r : 4 * r ≤ 2 ^ n) :
    (Finset.univ.filter (fun y : Fin (2 ^ n) => inG5Slab n r y.1)).card = 2 ^ (n - 1) := by
  have h2pow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ m => simp [pow_succ, mul_comm]
  have hhalf : 2 * r ≤ 2 ^ (n - 1) := by omega
  let slab : Fin r → Finset (Fin (2 ^ n)) := fun k =>
    Finset.univ.filter fun y : Fin (2 ^ n) => g5_a k ≤ y.1 ∧ y.1 < g5_b n r k
  have hunion : Finset.univ.filter (fun y : Fin (2 ^ n) => inG5Slab n r y.1) =
      Finset.univ.biUnion slab := by
    ext y
    constructor
    · intro hy
      obtain ⟨k, hk⟩ := (Finset.mem_filter.1 hy).2
      exact Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩⟩
    · intro hy
      obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.1 hy
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨k, (Finset.mem_filter.1 hk).2⟩⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin r)) slab := by
    intro k1 _ k2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    simp only [slab, Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
    rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hlt
    · have hb1 : g5_b n r k1 = 3 * k1.1 + 3 := by dsimp [g5_b]; rw [ite_eq_left (by omega)]
      dsimp [g5_a] at hy1 hy2; omega
    · have hb2 : g5_b n r k2 = 3 * k2.1 + 3 := by dsimp [g5_b]; rw [ite_eq_left (by omega)]
      dsimp [g5_a] at hy1 hy2; omega
  have hcard_each : ∀ k : Fin r, (slab k).card = g5_b n r k - g5_a k := by
    intro k
    have hb_le : g5_b n r k ≤ 2 ^ n := by dsimp [g5_b]; split_ifs <;> omega
    have hbij : (slab k).card = (Finset.Ico (g5_a k) (g5_b n r k)).card := by
      refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
      · intro y hy
        simp only [slab, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hy ⊢
        exact hy
      · intro y1 _ y2 _ heq; exact Fin.ext heq
      · intro m hm
        simp only [Finset.mem_Ico] at hm
        refine ⟨⟨m, by omega⟩, ?_, rfl⟩
        simp only [slab, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hm
    rw [hbij, Nat.card_Ico]
  rw [hunion, Finset.card_biUnion hdisj]
  simp_rw [hcard_each]
  have hlast_idx : r - 1 < r := by omega
  let klast : Fin r := ⟨r - 1, hlast_idx⟩
  have hrew : ∀ k : Fin r, g5_b n r k - g5_a k =
      if k = klast then 2 ^ (n - 1) + r - (3 * (r - 1) + 1) else 2 := by
    intro k
    by_cases hk : k = klast
    · subst hk
      rw [ite_eq_left rfl]
      dsimp [g5_b, g5_a, klast]
      rw [ite_eq_right (by omega)]
    · rw [ite_eq_right hk]
      have hne : k.1 ≠ r - 1 := fun h => hk (Fin.ext h)
      dsimp [g5_b, g5_a]
      rw [ite_eq_left (by omega)]
      omega
  simp_rw [hrew]
  have hsplit := Finset.add_sum_erase (s := (Finset.univ : Finset (Fin r)))
    (f := fun k : Fin r => if k = klast then 2 ^ (n - 1) + r - (3 * (r - 1) + 1) else 2)
    (a := klast) (Finset.mem_univ _)
  have hrest : ∑ k ∈ Finset.univ.erase klast,
      (if k = klast then 2 ^ (n - 1) + r - (3 * (r - 1) + 1) else 2) = 2 * (r - 1) := by
    have hconst : ∀ k ∈ Finset.univ.erase klast,
        (if k = klast then 2 ^ (n - 1) + r - (3 * (r - 1) + 1) else 2) = 2 := by
      intro k hk
      exact ite_eq_right (Finset.ne_of_mem_erase hk)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  rw [← hsplit, ite_eq_left rfl, hrest]
  omega

/-- **Proposition 3(1) [WALL 3]:** Exact `Gap-UNSAT` separation (`100%` YES vs. exact `50.0000%` NO). -/
theorem prop3_exact_gap_separation {n r : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n) (h4r : 4 * r ≤ 2 ^ n)
    (u : Fin r → ℤ) (hu : ∀ k, 1 ≤ u k) (M : ℤ) (hM : (∑ k : Fin r, u k) + 1 < M) :
    (∀ x : Fin n → Bool, g5CircuitYES n r M u x = true) ∧
    (Finset.univ.filter (fun x : Fin n → Bool => g5CircuitNO n r M u x = true)).card = 2 ^ (n - 1) := by
  have hscore_split : ∀ x : Fin n → Bool,
      g5Score n r M u x =
        M * (if inG5Slab n r (binVal n x) then (r : ℤ) + 1 else (r : ℤ)) +
          ∑ k : Fin r, u k * g5GateVal n r x (2, k) := by
    intro x
    dsimp [g5Score]
    rw [Fintype.sum_prod_type, Fin.sum_univ_three]
    have h01 : (∑ k : Fin r, g5Weight M u (0, k) * g5GateVal n r x (0, k)) +
        (∑ k : Fin r, g5Weight M u (1, k) * g5GateVal n r x (1, k)) =
        M * ∑ k : Fin r, (g5GateVal n r x (0, k) + g5GateVal n r x (1, k)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by dsimp [g5Weight]; ring
    rw [h01, g5_macro_staircase hr hn h4r x]
    rfl
  have hmicro_bounds : ∀ x : Fin n → Bool,
      0 ≤ (∑ k : Fin r, u k * g5GateVal n r x (2, k)) ∧
      (∑ k : Fin r, u k * g5GateVal n r x (2, k)) ≤ ∑ k : Fin r, u k := by
    intro x
    constructor
    · refine Finset.sum_nonneg fun k _ => ?_
      have hk := hu k
      change 0 ≤ u k * (if g5_c k ≤ binVal n x then 1 else 0)
      split_ifs <;> omega
    · refine Finset.sum_le_sum fun k _ => ?_
      have hk := hu k
      change u k * (if g5_c k ≤ binVal n x then 1 else 0) ≤ u k
      split_ifs <;> omega
  have hMpos : 0 < M := by
    have hU : 0 ≤ ∑ k : Fin r, u k := Finset.sum_nonneg fun k _ => by linarith [hu k]
    linarith
  constructor
  · intro x
    dsimp only [g5CircuitYES]
    rw [decide_eq_true_iff, hscore_split x]
    dsimp only [g5ThetaYES]
    have hm := (hmicro_bounds x).1
    split_ifs <;> nlinarith
  · have hno_iff : ∀ x : Fin n → Bool, g5CircuitNO n r M u x = true ↔ inG5Slab n r (binVal n x) := by
      intro x
      dsimp only [g5CircuitNO]
      rw [decide_eq_true_iff, hscore_split x]
      dsimp only [g5ThetaNO]
      have hm := hmicro_bounds x
      by_cases hs : inG5Slab n r (binVal n x)
      · rw [ite_eq_left hs]
        exact ⟨fun _ => hs, fun _ => by nlinarith⟩
      · rw [ite_eq_right hs]
        exact ⟨fun h => by exfalso; linarith, fun h => (hs h).elim⟩
    have hcard_bij :
        (Finset.univ.filter (fun x : Fin n → Bool => g5CircuitNO n r M u x = true)).card =
        (Finset.univ.filter (fun y : Fin (2 ^ n) => inG5Slab n r y.1)).card := by
      refine Finset.card_bij (fun x _ => binEquiv n x) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact (hno_iff x).1 hx
      · intro x1 _ x2 _ heq; exact (binEquiv n).injective heq
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨(binEquiv n).symm y, ?_, (binEquiv n).apply_symm_apply y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hno_iff]
        have hval : binVal n ((binEquiv n).symm y) = y.1 := binVal_natToBits n y.1 y.2
        rwa [hval]
    rw [hcard_bij]
    exact g5_slab_card_eq_half hr hn h4r

/-- **Proposition 3(2a) [WALL 3]:** Top-gate regularity `‖w‖_∞ / ‖w‖_2 < 1 / √(2r)`. -/
theorem prop3_top_gate_regular {r : ℕ} (hr : 1 ≤ r) (u : Fin r → ℤ) (hu : ∀ k, 1 ≤ u k)
    (M : ℤ) (hM : 0 < M) :
    (M : ℝ) / Real.sqrt (∑ g : G5Gate r, (g5Weight M u g : ℝ) ^ 2) <
      1 / Real.sqrt (2 * (r : ℝ)) := by
  have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hsum_w : ∑ g : G5Gate r, (g5Weight M u g : ℝ) ^ 2 =
      2 * (r : ℝ) * (M : ℝ) ^ 2 + ∑ k : Fin r, (u k : ℝ) ^ 2 := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_three]
    simp only [g5Weight, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hu_pos : (0 : ℝ) < ∑ k : Fin r, (u k : ℝ) ^ 2 := by
    have hk0 : Fin r := ⟨0, by omega⟩
    exact Finset.sum_pos' (fun k _ => sq_nonneg _)
      ⟨hk0, Finset.mem_univ _, by
        have h1 : (1 : ℝ) ≤ (u hk0 : ℝ) := by exact_mod_cast hu hk0
        nlinarith only [h1]⟩
  rw [hsum_w]
  have hsq_lt : ((M : ℝ) / Real.sqrt (2 * (r : ℝ) * (M : ℝ) ^ 2 + ∑ k : Fin r, (u k : ℝ) ^ 2)) ^ 2 <
      (1 / Real.sqrt (2 * (r : ℝ))) ^ 2 := by
    rw [div_pow, div_pow, one_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hu_pos, hMR]
  have hnnL : 0 ≤ (M : ℝ) / Real.sqrt (2 * (r : ℝ) * (M : ℝ) ^ 2 + ∑ k : Fin r, (u k : ℝ) ^ 2) := by
    positivity
  have hnnR : 0 ≤ 1 / Real.sqrt (2 * (r : ℝ)) := by positivity
  nlinarith only [hsq_lt, hnnL, hnnR]

/-- **Proposition 3(2b) [WALL 3]:** Constructive affine independence of `{1, g_1, …, g_{3r}}`
via the `(3r + 1) × (3r + 1)` unit lower-triangular evaluation system at `ℓ = 0, t_1, …, t_{3r}`! -/
theorem prop3_gates_affine_independent {n r : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n) (h4r : 4 * r ≤ 2 ^ n)
    (α0 : ℝ) (α : G5Gate r → ℝ)
    (hrel : ∀ x : Fin n → Bool, α0 + ∑ g : G5Gate r, α g * (g5GateVal n r x g : ℝ) = 0) :
    α0 = 0 ∧ ∀ g : G5Gate r, α g = 0 := by
  -- Map `Fin (3 * r)` bijectively to `G5Gate r` matching `g5_cut`:
  -- `j = 3k + 0 ↦ (0, k)` (`g_{k,L}` = `1[ℓ ≥ a_k]`)
  -- `j = 3k + 1 ↦ (2, k)` (`h_k`     = `1[ℓ ≥ c_k]`)
  -- `j = 3k + 2 ↦ (1, k)` (`g_{k,R}` = `1 - 1[ℓ ≥ b_k]`)
  let β : Fin (3 * r) → ℝ := fun j =>
    let k : Fin r := ⟨j.1 / 3, by omega⟩
    match j.1 % 3 with
    | 0 => α (0, k)
    | 1 => α (2, k)
    | _ => -α (1, k)
  let β0 : ℝ := α0 + ∑ k : Fin r, α (1, k)
  -- Express `α0 + ∑ α_g g_g(x) = β0 + ∑_{j < 3r} β_j 1[ℓ(x) ≥ t_j]`
  have hrew : ∀ x : Fin n → Bool,
      β0 + ∑ j : Fin (3 * r), β j * (if g5_cut n r j ≤ binVal n x then (1 : ℝ) else 0) = 0 := by
    intro x
    have hsplit : ∑ j : Fin (3 * r), β j * (if g5_cut n r j ≤ binVal n x then (1 : ℝ) else 0) =
        (∑ k : Fin r, α (0, k) * (if g5_a k ≤ binVal n x then (1 : ℝ) else 0)) +
        (∑ k : Fin r, α (2, k) * (if g5_c k ≤ binVal n x then (1 : ℝ) else 0)) +
        (∑ k : Fin r, (-α (1, k)) * (if g5_b n r k ≤ binVal n x then (1 : ℝ) else 0)) := by
      let e : Fin 3 × Fin r ≃ Fin (3 * r) :=
        { toFun := fun ⟨i, k⟩ => ⟨3 * k.1 + i.1, by omega⟩
          invFun := fun j => (⟨j.1 % 3, by omega⟩, ⟨j.1 / 3, by omega⟩)
          left_inv := fun ⟨i, k⟩ => by
            ext
            · change (3 * k.1 + i.1) % 3 = i.1; omega
            · change (3 * k.1 + i.1) / 3 = k.1; omega
          right_inv := fun j => by
            ext; change 3 * (j.1 / 3) + j.1 % 3 = j.1; omega }
      rw [← Fintype.sum_equiv e (fun p => β (e p) * (if g5_cut n r (e p) ≤ binVal n x then (1 : ℝ) else 0))
        (fun j => β j * (if g5_cut n r j ≤ binVal n x then (1 : ℝ) else 0)) (fun _ => rfl)]
      rw [Fintype.sum_prod_type, Fin.sum_univ_three]
      have h0 : ∀ k : Fin r, β (e (0, k)) = α (0, k) ∧ g5_cut n r (e (0, k)) = g5_a k := by
        intro k
        simp [β, g5_cut, e]
      have h1 : ∀ k : Fin r, β (e (1, k)) = α (2, k) ∧ g5_cut n r (e (1, k)) = g5_c k := by
        intro k
        have hm : (3 * k.1 + 1) % 3 = 1 := by omega
        have hd : (3 * k.1 + 1) / 3 = k.1 := by omega
        simp [β, g5_cut, e, hm, hd]
      have h2 : ∀ k : Fin r, β (e (2, k)) = -α (1, k) ∧ g5_cut n r (e (2, k)) = g5_b n r k := by
        intro k
        have hm : (3 * k.1 + 2) % 3 = 2 := by omega
        have hd : (3 * k.1 + 2) / 3 = k.1 := by omega
        simp [β, g5_cut, e, hm, hd]
      have hs0 : (∑ k : Fin r, β (e (0, k)) * (if g5_cut n r (e (0, k)) ≤ binVal n x then (1 : ℝ) else 0)) =
          ∑ k : Fin r, α (0, k) * (if g5_a k ≤ binVal n x then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun k _ => by rw [(h0 k).1, (h0 k).2]
      have hs1 : (∑ k : Fin r, β (e (1, k)) * (if g5_cut n r (e (1, k)) ≤ binVal n x then (1 : ℝ) else 0)) =
          ∑ k : Fin r, α (2, k) * (if g5_c k ≤ binVal n x then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun k _ => by rw [(h1 k).1, (h1 k).2]
      have hs2 : (∑ k : Fin r, β (e (2, k)) * (if g5_cut n r (e (2, k)) ≤ binVal n x then (1 : ℝ) else 0)) =
          ∑ k : Fin r, (-α (1, k)) * (if g5_b n r k ≤ binVal n x then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun k _ => by rw [(h2 k).1, (h2 k).2]
      rw [hs0, hs1, hs2]
    have hcomp : ∀ k : Fin r,
        α (1, k) + (-α (1, k)) * (if g5_b n r k ≤ binVal n x then (1 : ℝ) else 0) =
        α (1, k) * (g5GateVal n r x (1, k) : ℝ) := by
      intro k
      dsimp only [g5GateVal]
      by_cases h : binVal n x < g5_b n r k
      · rw [ite_eq_left h, ite_eq_right (by omega)]; norm_num
      · rw [ite_eq_right h, ite_eq_left (by omega)]; norm_num
    have hrel_x := hrel x
    rw [Fintype.sum_prod_type, Fin.sum_univ_three] at hrel_x
    have hsum1 : (∑ k : Fin r, α (1, k)) +
        (∑ k : Fin r, (-α (1, k)) * (if g5_b n r k ≤ binVal n x then (1 : ℝ) else 0)) =
        ∑ k : Fin r, α (1, k) * (g5GateVal n r x (1, k) : ℝ) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => hcomp k
    have hg0 : (∑ k : Fin r, α (0, k) * (g5GateVal n r x (0, k) : ℝ)) =
        ∑ k : Fin r, α (0, k) * (if g5_a k ≤ binVal n x then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun k _ => by
        dsimp only [g5GateVal]
        split_ifs <;> simp
    have hg2 : (∑ k : Fin r, α (2, k) * (g5GateVal n r x (2, k) : ℝ)) =
        ∑ k : Fin r, α (2, k) * (if g5_c k ≤ binVal n x then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun k _ => by
        dsimp only [g5GateVal]
        split_ifs <;> simp
    rw [hsplit]
    dsimp [β0]
    linarith
  -- Unit lower-triangular elimination:
  -- (a) Evaluate at `y = 0`: every `g5_cut n r j ≥ 1 > 0`, so `β0 = 0`!
  have hβ0 : β0 = 0 := by
    have h0 := hrew (natToBits n 0)
    have hbv0 : binVal n (natToBits n 0) = 0 := binVal_natToBits n 0 (by positivity)
    rw [hbv0] at h0
    have hsum0 : ∑ j : Fin (3 * r), β j * (if g5_cut n r j ≤ 0 then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        have hge1 := (g5_cut_bounds hr hn h4r j).1
        rw [ite_eq_right (by omega), mul_zero]
    linarith
  -- (b) Strong induction on `m < 3 * r` evaluating at `y = g5_cut n r ⟨m, _⟩`:
  have hβ : ∀ (m : ℕ) (hm : m < 3 * r), β ⟨m, hm⟩ = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      let jm : Fin (3 * r) := ⟨m, hm⟩
      have hlt := (g5_cut_bounds hr hn h4r jm).2
      have hev := hrew (natToBits n (g5_cut n r jm))
      rw [hβ0, zero_add, binVal_natToBits n _ hlt] at hev
      have hmono := g5_cut_strictMono hr hn h4r
      have hrew_j : ∀ j : Fin (3 * r),
          β j * (if g5_cut n r j ≤ g5_cut n r jm then (1 : ℝ) else 0) =
          if j = jm then β jm else 0 := by
        intro j
        rcases lt_trichotomy j.1 m with hlt' | heq' | hgt'
        · have hne : j ≠ jm := fun h => by have := congrArg Fin.val h; dsimp [jm] at this; omega
          have hzero : β j = 0 := ih j.1 hlt' j.2
          simp [hne, hzero]
        · have heq : j = jm := Fin.ext heq'
          subst heq; simp
        · have hne : j ≠ jm := fun h => by have := congrArg Fin.val h; dsimp [jm] at this; omega
          have hgt_fin : jm < j := hgt'
          have hgt_cut : g5_cut n r jm < g5_cut n r j := hmono hgt_fin
          rw [ite_eq_right (by omega), ite_eq_right hne, mul_zero]
      simp_rw [hrew_j, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hev
      exact hev
  -- Recover `α g = 0` for all `g : G5Gate r` and `α0 = 0`
  have hα : ∀ g : G5Gate r, α g = 0 := by
    rintro ⟨i, k⟩
    fin_cases i
    · have h := hβ (3 * k.1) (by omega)
      have hm : (3 * k.1) % 3 = 0 := by omega
      have hd : (3 * k.1) / 3 = k.1 := by omega
      simpa [β, hm, hd] using h
    · have h := hβ (3 * k.1 + 2) (by omega)
      have hm : (3 * k.1 + 2) % 3 = 2 := by omega
      have hd : (3 * k.1 + 2) / 3 = k.1 := by omega
      have hneg : -α (1, k) = 0 := by simpa [β, hm, hd] using h
      change α (1, k) = 0
      linarith
    · have h := hβ (3 * k.1 + 1) (by omega)
      have hm : (3 * k.1 + 1) % 3 = 1 := by omega
      have hd : (3 * k.1 + 1) / 3 = k.1 := by omega
      simpa [β, hm, hd] using h
  refine ⟨?_, hα⟩
  have hsum_zero : ∑ k : Fin r, α (1, k) = 0 := Finset.sum_eq_zero fun k _ => hα (1, k)
  dsimp [β0] at hβ0
  linarith

/-- **Proposition 3(2c) [WALL 3]:** Strictly positive-definite bottom-gate covariance
`vᵀ Σ v = Var(vᵀ g(x)) > 0` for EVERY nonzero `v : G5Gate r → ℝ`. -/
theorem prop3_cov_pos_def {n r : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n) (h4r : 4 * r ≤ 2 ^ n)
    (v : G5Gate r → ℝ) (hv : v ≠ 0) :
    let f : (Fin n → Bool) → ℝ := fun x => ∑ g : G5Gate r, v g * (g5GateVal n r x g : ℝ)
    let μ : ℝ := (∑ x : Fin n → Bool, f x) / (2 ^ n : ℝ)
    0 < ∑ x : Fin n → Bool, (f x - μ) ^ 2 := by
  intro f μ
  by_contra hle
  push Not at hle
  have hnn : ∀ x : Fin n → Bool, 0 ≤ (f x - μ) ^ 2 := fun _ => sq_nonneg _
  have hsum_nn : 0 ≤ ∑ x : Fin n → Bool, (f x - μ) ^ 2 := Finset.sum_nonneg fun x _ => hnn x
  have hzero : ∑ x : Fin n → Bool, (f x - μ) ^ 2 = 0 := le_antisymm hle hsum_nn
  have hall : ∀ x : Fin n → Bool, (f x - μ) ^ 2 = 0 := fun x =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hnn y)).1 hzero x (Finset.mem_univ x)
  have hrel : ∀ x : Fin n → Bool, (-μ) + ∑ g : G5Gate r, v g * (g5GateVal n r x g : ℝ) = 0 := by
    intro x
    have hfx : f x - μ = 0 := sq_eq_zero_iff.1 (hall x)
    dsimp [f] at hfx
    linarith
  have hv0 := (prop3_gates_affine_independent hr hn h4r (-μ) v hrel).2
  exact hv (funext hv0)

/-- Nearest-multiple fixed-step rounding `w̃ = η ⌊w / η + 1/2⌋`. -/
noncomputable def roundStep (η w : ℝ) : ℝ := η * ((⌊w / η + 1 / 2⌋ : ℤ) : ℝ)

theorem roundStep_micro_eq_zero {η : ℝ} {u : ℤ} (hu : 1 ≤ u) (hη : 2 * (u : ℝ) < η) :
    roundStep η (u : ℝ) = 0 := by
  have huR : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  have hηpos : 0 < η := by linarith
  have hdiv_pos : 0 < (u : ℝ) / η := div_pos (by linarith) hηpos
  have hdiv_lt : (u : ℝ) / η < 1 / 2 := by
    rw [div_lt_div_iff₀ hηpos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hfl : ⌊(u : ℝ) / η + 1 / 2⌋ = 0 := Int.floor_eq_iff.2 ⟨by linarith, by norm_num; linarith⟩
  rw [roundStep, hfl]
  simp

/-- **Proposition 3(3) [WALL 3]:** Exact necessary-and-sufficient weight-only rounding collapse
criterion: for any step `η > 2 max_k u_k`, the rounded circuits `C̃_YES` and `C̃_NO` (with exact
thresholds `Θ_YES, Θ_NO`) are pointwise equal on `{0, 1}^n` IF AND ONLY IF neither plateau
`r M̃` nor `(r + 1) M̃` falls in `[Θ_YES, Θ_NO)`. -/
theorem prop3_weight_rounding_collapse_iff {n r : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n) (h4r : 4 * r ≤ 2 ^ n)
    (u : Fin r → ℤ) (hu : ∀ k, 1 ≤ u k) (M : ℤ)
    (η : ℝ) (hη : ∀ k : Fin r, 2 * (u k : ℝ) < η) :
    (∀ x : Fin n → Bool,
        ((g5ThetaYES r M : ℝ) ≤
          ∑ g : G5Gate r, roundStep η (g5Weight M u g : ℝ) * (g5GateVal n r x g : ℝ) ↔
         (g5ThetaNO M u : ℝ) ≤
          ∑ g : G5Gate r, roundStep η (g5Weight M u g : ℝ) * (g5GateVal n r x g : ℝ))) ↔
      (¬((g5ThetaYES r M : ℝ) ≤ (r : ℝ) * roundStep η (M : ℝ) ∧
          (r : ℝ) * roundStep η (M : ℝ) < (g5ThetaNO M u : ℝ)) ∧
       ¬((g5ThetaYES r M : ℝ) ≤ ((r : ℝ) + 1) * roundStep η (M : ℝ) ∧
          ((r : ℝ) + 1) * roundStep η (M : ℝ) < (g5ThetaNO M u : ℝ))) := by
  set Mtilde := roundStep η (M : ℝ)
  set S_rnd : (Fin n → Bool) → ℝ := fun x =>
    ∑ g : G5Gate r, roundStep η (g5Weight M u g : ℝ) * (g5GateVal n r x g : ℝ)
  have hθ_lt : (g5ThetaYES r M : ℝ) < (g5ThetaNO M u : ℝ) := by
    dsimp [g5ThetaYES, g5ThetaNO]
    have hU : (0 : ℤ) ≤ ∑ k : Fin r, u k := Finset.sum_nonneg fun k _ => by linarith [hu k]
    have hltZ : (r : ℤ) * M - 1 < (r : ℤ) * M + (∑ k : Fin r, u k) + 1 := by linarith
    exact_mod_cast hltZ
  have hSrnd_eq : ∀ x : Fin n → Bool,
      S_rnd x = if inG5Slab n r (binVal n x) then ((r : ℝ) + 1) * Mtilde else (r : ℝ) * Mtilde := by
    intro x
    dsimp [S_rnd]
    rw [Fintype.sum_prod_type, Fin.sum_univ_three]
    have hmicro : ∑ k : Fin r, roundStep η (g5Weight M u (2, k) : ℝ) * (g5GateVal n r x (2, k) : ℝ) = 0 :=
      Finset.sum_eq_zero fun k _ => by
        dsimp [g5Weight]
        rw [roundStep_micro_eq_zero (hu k) (hη k), zero_mul]
    rw [hmicro, add_zero]
    have h01 : (∑ k : Fin r, roundStep η (g5Weight M u (0, k) : ℝ) * (g5GateVal n r x (0, k) : ℝ)) +
        (∑ k : Fin r, roundStep η (g5Weight M u (1, k) : ℝ) * (g5GateVal n r x (1, k) : ℝ)) =
        Mtilde * ((∑ k : Fin r, (g5GateVal n r x (0, k) + g5GateVal n r x (1, k)) : ℤ) : ℝ) := by
      rw [← Finset.sum_add_distrib, Int.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by dsimp [g5Weight, Mtilde]; push_cast; ring
    rw [h01, g5_macro_staircase hr hn h4r x]
    split_ifs <;> push_cast <;> ring
  -- Witness one input outside all slabs (`ℓ = 0`) and one inside the first slab (`ℓ = 1`)
  let x_out : Fin n → Bool := natToBits n 0
  let x_in : Fin n → Bool := natToBits n 1
  have hout : ¬inG5Slab n r (binVal n x_out) := by
    rw [binVal_natToBits n 0 (by positivity)]
    rintro ⟨k, h1, _⟩; dsimp [g5_a] at h1; omega
  have hin : inG5Slab n r (binVal n x_in) := by
    have h1lt : 1 < 2 ^ n := by
      have : 4 ≤ 2 ^ n := by omega
      omega
    rw [binVal_natToBits n 1 h1lt]
    refine ⟨⟨0, by omega⟩, by dsimp [g5_a]; omega, ?_⟩
    dsimp [g5_b]
    have h2pow : 2 ^ n = 2 * 2 ^ (n - 1) := by
      cases n with
      | zero => omega
      | succ m => simp [pow_succ, mul_comm]
    split_ifs <;> omega
  dsimp only [S_rnd] at hSrnd_eq
  constructor
  · intro hall
    constructor
    · rintro ⟨hlo, hhi⟩
      have h := hall x_out
      rw [hSrnd_eq x_out, ite_eq_right hout] at h
      exact not_lt_of_ge (h.1 hlo) hhi
    · rintro ⟨hlo, hhi⟩
      have h := hall x_in
      rw [hSrnd_eq x_in, ite_eq_left hin] at h
      exact not_lt_of_ge (h.1 hlo) hhi
  · rintro ⟨hnot_lo, hnot_hi⟩ x
    rw [hSrnd_eq x]
    by_cases hs : inG5Slab n r (binVal n x)
    · rw [ite_eq_left hs]
      constructor
      · intro hge
        by_contra hlt; push Not at hlt
        exact hnot_hi ⟨hge, hlt⟩
      · intro hge; linarith
    · rw [ite_eq_right hs]
      constructor
      · intro hge
        by_contra hlt; push Not at hlt
        exact hnot_lo ⟨hge, hlt⟩
      · intro hge; linarith

/-- **Proposition 3(4) [WALL 3 — Explicit Concrete `G5` Witnesses (`r=4, n=14, M=10^6, u=[1,1,1,1]`):**
Certifies simultaneously:
1. `η = 350,000` collapses `C̃_YES ≡ C̃_NO` pointwise under BOTH weight-only AND joint rounding!
2. `η = 800,000` (`gpt-6.3-astra`'s upper-plateau witness: `5 M̃ = 4,000,000 ∈ [3,999,999, 4,000,005)`)
   preserves distinguishability under weight-only rounding!
3. `η = 250,000 = M / 4` (exact divisor) preserves distinguishability under weight-only rounding! -/
theorem prop3_concrete_g5_witnesses :
    let u : Fin 4 → ℤ := fun _ => 1
    let M : ℤ := 1000000
    (∀ x : Fin 14 → Bool,
      ((g5ThetaYES 4 M : ℝ) ≤
        ∑ g : G5Gate 4, roundStep 350000 (g5Weight M u g : ℝ) * (g5GateVal 14 4 x g : ℝ) ↔
       (g5ThetaNO M u : ℝ) ≤
        ∑ g : G5Gate 4, roundStep 350000 (g5Weight M u g : ℝ) * (g5GateVal 14 4 x g : ℝ))) ∧
    (roundStep 350000 (g5ThetaYES 4 M : ℝ) = roundStep 350000 (g5ThetaNO M u : ℝ)) ∧
    (¬∀ x : Fin 14 → Bool,
      ((g5ThetaYES 4 M : ℝ) ≤
        ∑ g : G5Gate 4, roundStep 800000 (g5Weight M u g : ℝ) * (g5GateVal 14 4 x g : ℝ) ↔
       (g5ThetaNO M u : ℝ) ≤
        ∑ g : G5Gate 4, roundStep 800000 (g5Weight M u g : ℝ) * (g5GateVal 14 4 x g : ℝ))) ∧
    (¬∀ x : Fin 14 → Bool,
      ((g5ThetaYES 4 M : ℝ) ≤
        ∑ g : G5Gate 4, roundStep 250000 (g5Weight M u g : ℝ) * (g5GateVal 14 4 x g : ℝ) ↔
       (g5ThetaNO M u : ℝ) ≤
        ∑ g : G5Gate 4, roundStep 250000 (g5Weight M u g : ℝ) * (g5GateVal 14 4 x g : ℝ))) := by
  intro u M
  have hθY : (g5ThetaYES 4 M : ℝ) = 3999999 := by dsimp [g5ThetaYES, M]; norm_num
  have hθN : (g5ThetaNO M u : ℝ) = 4000005 := by
    dsimp [g5ThetaNO, M, u]; norm_num
  have hM_350 : roundStep 350000 (M : ℝ) = 1050000 := by
    dsimp [roundStep, M]; push_cast
    have hfl : ⌊(1000000 : ℝ) / 350000 + 1 / 2⌋ = 3 := Int.floor_eq_iff.2 (by norm_num)
    rw [hfl]; norm_num
  have hM_800 : roundStep 800000 (M : ℝ) = 800000 := by
    dsimp [roundStep, M]; push_cast
    have hfl : ⌊(1000000 : ℝ) / 800000 + 1 / 2⌋ = 1 := Int.floor_eq_iff.2 (by norm_num)
    rw [hfl]; norm_num
  have hM_250 : roundStep 250000 (M : ℝ) = 1000000 := by
    dsimp [roundStep, M]; push_cast
    have hfl : ⌊(1000000 : ℝ) / 250000 + 1 / 2⌋ = 4 := Int.floor_eq_iff.2 (by norm_num)
    rw [hfl]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [prop3_weight_rounding_collapse_iff (n := 14) (r := 4) (by omega) (by omega) (by norm_num)
      u (fun _ => le_rfl) M 350000 (fun _ => by dsimp [u]; norm_num)]
    rw [hθY, hθN, hM_350]; norm_num
  · rw [hθY, hθN]; dsimp [roundStep]
    have hf1 : ⌊(3999999 : ℝ) / 350000 + 1 / 2⌋ = 11 := Int.floor_eq_iff.2 (by norm_num)
    have hf2 : ⌊(4000005 : ℝ) / 350000 + 1 / 2⌋ = 11 := Int.floor_eq_iff.2 (by norm_num)
    rw [hf1, hf2]
  · rw [prop3_weight_rounding_collapse_iff (n := 14) (r := 4) (by omega) (by omega) (by norm_num)
      u (fun _ => le_rfl) M 800000 (fun _ => by dsimp [u]; norm_num)]
    rw [hθY, hθN, hM_800]; norm_num
  · rw [prop3_weight_rounding_collapse_iff (n := 14) (r := 4) (by omega) (by omega) (by norm_num)
      u (fun _ => le_rfl) M 250000 (fun _ => by dsimp [u]; norm_num)]
    rw [hθY, hθN, hM_250]; norm_num

/-! ## Section 4. [WALL 4 & ADVANCE 1] Breaking John's Ellipsoid (MVEE) Alone via Acute Safe Shells
  and the Exact `SVD ↔ MVEE` Cantelli–Parseval Duality Law -/

/-! ### Part 4A. [WALL 4] Exact John / MVEE Optimality for Bases & Acute Safe-Shell Counterexamples -/

/-- **Exact John / MVEE Optimality Theorem for a Basis [WALL 4]:**
Let `S : Matrix ι ι ℝ` be an invertible matrix whose columns `s_j := fun i => S i j` form a basis
of `ℝ^ι` (`|ι| ≥ 1`), and set `H₀ := (S⁻¹)ᵀ * S⁻¹`. Then:
1. Every basis point lies on the boundary of `ℰ(H₀)`: `s_j ⬝ᵥ (H₀ *ᵥ s_j) = 1`.
2. For every `α : ι → ℝ`, `(S *ᵥ α) ⬝ᵥ (H₀ *ᵥ (S *ᵥ α)) = ∑ j, (α j)²` (so `y = S *ᵥ α` is
   strictly interior to `ℰ(H₀)` iff `∑ j, (α j)² < 1`).
3. **Minimum-Volume Optimality:** For EVERY symmetric positive-definite matrix `A` enclosing the
   basis (`∀ j, s_j ⬝ᵥ (A *ᵥ s_j) ≤ 1`), `A.det ≤ H₀.det` (i.e., `vol(ℰ(A)) ≥ vol(ℰ(H₀))`)!
   Hence adding any interior guilty points (`∑ α_j² < 1`) leaves `MVEE` **100% unchanged** with
   zero guilty contact points! -/
theorem mvee_basis_exact_optimality {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (S : Matrix ι ι ℝ) (hS : IsUnit S.det) :
    let H0 : Matrix ι ι ℝ := (S⁻¹)ᵀ * S⁻¹
    let col : ι → (ι → ℝ) := fun j i => S i j
    (∀ j : ι, col j ⬝ᵥ (H0 *ᵥ col j) = 1) ∧
    (∀ α : ι → ℝ, (S *ᵥ α) ⬝ᵥ (H0 *ᵥ (S *ᵥ α)) = ∑ j : ι, (α j) ^ 2) ∧
    (∀ A : Matrix ι ι ℝ, A.PosDef → (∀ j : ι, col j ⬝ᵥ (A *ᵥ col j) ≤ 1) → A.det ≤ H0.det) := by
  intro H0 col
  have hSdet0 : S.det ≠ 0 := isUnit_iff_ne_zero.1 hS
  have hSinvL : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS
  have hSinvR : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS
  have hquad : ∀ α : ι → ℝ, (S *ᵥ α) ⬝ᵥ (H0 *ᵥ (S *ᵥ α)) = ∑ j : ι, (α j) ^ 2 := by
    intro α
    have h1 : H0 *ᵥ (S *ᵥ α) = (S⁻¹)ᵀ *ᵥ α := by
      dsimp [H0]
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hSinvL, Matrix.mul_one]
    rw [h1, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hSinvL,
      Matrix.one_mulVec]
    dsimp [dotProduct]
    refine Finset.sum_congr rfl fun j _ => (sq (α j)).symm
  refine ⟨?_, hquad, ?_⟩
  · intro j
    have hcol : col j = S *ᵥ Pi.single (M := fun _ => ℝ) j 1 := by
      ext i; simp [col, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hcol, hquad]
    have hsq : ∀ k : ι, (Pi.single (M := fun _ => ℝ) j 1 k) ^ 2 = if k = j then 1 else 0 := by
      intro k
      by_cases hk : k = j
      · subst hk; simp
      · simp [hk]
    simp_rw [hsq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · intro A hA hEnc
    -- `B := Sᵀ * A * S` is symmetric positive-definite with diagonal entries `B j j ≤ 1`
    let B : Matrix ι ι ℝ := Sᵀ * A * S
    have hB_herm : B.IsHermitian := by
      dsimp [B, Matrix.IsHermitian]
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.mul_assoc]
      have hAh : Aᵀ = A := by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian
      rw [hAh]
    have hB_pos : B.PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨hB_herm, fun x hx => ?_⟩
      have hSx : S *ᵥ x ≠ 0 := by
        intro h0
        apply hx
        have h := congrArg (fun v => S⁻¹ *ᵥ v) h0
        rw [Matrix.mulVec_mulVec, hSinvL, Matrix.one_mulVec, Matrix.mulVec_zero] at h
        exact h
      have hquadB : star x ⬝ᵥ (B *ᵥ x) = star (S *ᵥ x) ⬝ᵥ (A *ᵥ (S *ᵥ x)) := by
        dsimp [B]
        rw [star_trivial, star_trivial, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rw [hquadB]
      exact (Matrix.posDef_iff_dotProduct_mulVec.1 hA).2 hSx
    -- Trace bound `B.trace ≤ |ι|`
    have hB_diag : ∀ j : ι, B j j = col j ⬝ᵥ (A *ᵥ col j) := by
      intro j
      simp only [B, col, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    have htr_le : B.trace ≤ (Fintype.card ι : ℝ) := by
      rw [Matrix.trace]
      calc ∑ j : ι, B j j
          = ∑ j : ι, col j ⬝ᵥ (A *ᵥ col j) := Finset.sum_congr rfl fun j _ => hB_diag j
        _ ≤ ∑ _j : ι, (1 : ℝ) := Finset.sum_le_sum fun j _ => hEnc j
        _ = (Fintype.card ι : ℝ) := by simp
    -- AM-GM on positive eigenvalues of `B`: `B.det ≤ (B.trace / |ι|)^|ι| ≤ 1`
    let μ : ι → ℝ := hB_herm.eigenvalues
    have hμ_pos : ∀ i : ι, 0 < μ i := hB_pos.eigenvalues_pos
    have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.2 Fintype.card_pos
    have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
      (fun _ : ι => (1 : ℝ) / (Fintype.card ι : ℝ)) μ
      (fun _ _ => by positivity)
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div, div_self hcard_pos.ne'])
      (fun i _ => (hμ_pos i).le)
    have hrhs_le : ∑ i : ι, ((1 : ℝ) / (Fintype.card ι : ℝ)) * μ i ≤ 1 := by
      rw [← Finset.mul_sum]
      have htr : ∑ i : ι, μ i = B.trace := by
        simpa [μ] using hB_herm.trace_eq_sum_eigenvalues.symm
      rw [htr, one_div_mul_eq_div]
      exact (div_le_one hcard_pos).2 htr_le
    have hgm_le1 : ∏ i : ι, μ i ^ ((1 : ℝ) / (Fintype.card ι : ℝ)) ≤ 1 := le_trans hamgm hrhs_le
    have hgm_nn : 0 ≤ ∏ i : ι, μ i ^ ((1 : ℝ) / (Fintype.card ι : ℝ)) :=
      Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hμ_pos i).le _
    have hpow_le : (∏ i : ι, μ i ^ ((1 : ℝ) / (Fintype.card ι : ℝ))) ^ Fintype.card ι ≤ 1 := by
      simpa using pow_le_pow_left₀ hgm_nn hgm_le1 (Fintype.card ι)
    have hprod_eq : (∏ i : ι, μ i ^ ((1 : ℝ) / (Fintype.card ι : ℝ))) ^ Fintype.card ι = ∏ i : ι, μ i := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hμ_pos i).le, one_div_mul_cancel hcard_pos.ne',
        Real.rpow_one]
    have hBdet_le : B.det ≤ 1 := by
      have hdet_eig : B.det = ∏ i : ι, μ i := by simpa [μ] using hB_herm.det_eq_prod_eigenvalues
      rw [hdet_eig, ← hprod_eq]
      exact hpow_le
    -- Convert `B.det = S.det² * A.det ≤ 1` to `A.det ≤ (S.det²)⁻¹ = H0.det`
    have hBdet_eq : B.det = S.det ^ 2 * A.det := by
      dsimp [B]
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      ring
    have hH0det_eq : H0.det = (S.det ^ 2)⁻¹ := by
      dsimp [H0]
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      field_simp [hSdet0]
    have hS2pos : 0 < S.det ^ 2 := sq_pos_of_ne_zero hSdet0
    rw [hH0det_eq]
    have h1 := mul_le_mul_of_nonneg_left (hBdet_eq ▸ hBdet_le) (inv_pos.2 hS2pos).le
    rw [← mul_assoc, inv_mul_cancel₀ hS2pos.ne', one_mul, mul_one] at h1
    exact h1

/-- Coordinates `Unit ⊕ Fin (m^2)` for the Phase 3 balanced acute safe shell in `ℝ^{1 + m²}`. -/
abbrev AcuteCoord (m : ℕ) := Unit ⊕ Fin (m ^ 2)

/-- Balanced acute safe-shell basis vectors in `ℝ^{1 + m²}` (`d + 1` vectors: `u_bal` and `u_k`
for `k : Fin (m²)` — ONLY positive `+e_k`, no `-e_k`!). -/
noncomputable def acuteBasisVec (m : ℕ) (c_s r_s : ℝ) : AcuteCoord m → (AcuteCoord m → ℝ)
  | Sum.inl () => fun
      | Sum.inl () => c_s
      | Sum.inr _  => -r_s / (m : ℝ)
  | Sum.inr k => fun
      | Sum.inl () => c_s
      | Sum.inr j  => if j = k then r_s else 0

/-- North-pole vector `e₀` in `ℝ^{1 + m²}` (the `(d + 2)`-nd vertex completing the affine simplex). -/
def acutePole (m : ℕ) : AcuteCoord m → ℝ
  | Sum.inl () => 1
  | Sum.inr _  => 0

/-- Matrix `S` whose columns are the `d + 1` balanced acute safe vectors `{u_bal, u_0, …, u_{d-1}}`. -/
noncomputable def acuteBasisMat (m : ℕ) (c_s r_s : ℝ) : Matrix (AcuteCoord m) (AcuteCoord m) ℝ :=
  fun i j => acuteBasisVec m c_s r_s j i

/-- Lifted `(d + 2) × (d + 2)` matrix `S_aff` whose columns are `{(u_pole, 1), (u_bal, 1), (u_k, 1)}`,
governing the exact **Affine-MVEE** of the balanced acute safe shell! -/
noncomputable def acuteAffineMat (m : ℕ) (c_s r_s : ℝ) :
    Matrix (Unit ⊕ AcuteCoord m) (Unit ⊕ AcuteCoord m) ℝ :=
  fun i j =>
    match i, j with
    | Sum.inl (), _          => 1
    | Sum.inr c, Sum.inl ()  => acutePole m c
    | Sum.inr c, Sum.inr a   => acuteBasisVec m c_s r_s a c

/-- **Wall 4A (Invertibility & Exact Origin-MVEE Coordinate Formula) [WALL 4]:**
For every `m ≥ 1`, `c_s > 0`, `r_s > 0`, the balanced acute safe shell `S` is invertible
(`IsUnit S.det`), and EVERY guilty vector `g = (c_g, r_g z)` with zero-mean unit `z` (`∑ z_k = 0`,
`∑ z_k² = 1`) has exact Origin-MVEE squared Mahalanobis norm
`g ⬝ᵥ (H₀ *ᵥ g) = (r_g / r_s)² + 2 c_g² / (c_s² (m + 1)²)`. -/
theorem wall4_origin_mvee_exact {m : ℕ} (hm : 1 ≤ m) {c_s r_s : ℝ} (hcs : 0 < c_s) (hrs : 0 < r_s) :
    IsUnit (acuteBasisMat m c_s r_s).det ∧
    ∀ (c_g r_g : ℝ) (z : Fin (m ^ 2) → ℝ),
      (∑ k : Fin (m ^ 2), z k = 0) → (∑ k : Fin (m ^ 2), z k ^ 2 = 1) →
      let g : AcuteCoord m → ℝ := fun
        | Sum.inl () => c_g
        | Sum.inr k  => r_g * z k
      let H0 := ((acuteBasisMat m c_s r_s)⁻¹)ᵀ * (acuteBasisMat m c_s r_s)⁻¹
      g ⬝ᵥ (H0 *ᵥ g) = (r_g / r_s) ^ 2 + 2 * c_g ^ 2 / (c_s ^ 2 * ((m : ℝ) + 1) ^ 2) := by
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hS_inj : Function.Injective (acuteBasisMat m c_s r_s).mulVec := by
    intro α β h
    have hdiff : acuteBasisMat m c_s r_s *ᵥ (α - β) = 0 := by
      rw [Matrix.mulVec_sub, h, sub_self]
    suffices h0 : α - β = 0 by exact sub_eq_zero.1 h0
    set v := α - β
    have hv_vert : c_s * (v (Sum.inl ()) + ∑ k : Fin (m ^ 2), v (Sum.inr k)) = 0 := by
      have h0 := congrFun hdiff (Sum.inl ())
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
        acuteBasisMat, acuteBasisVec, Pi.zero_apply] at h0
      rw [← Finset.mul_sum] at h0
      linarith
    have hv_horiz : ∀ j : Fin (m ^ 2),
        (-r_s / (m : ℝ)) * v (Sum.inl ()) + r_s * v (Sum.inr j) = 0 := by
      intro j
      have hj := congrFun hdiff (Sum.inr j)
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
        acuteBasisMat, acuteBasisVec, Pi.zero_apply] at hj
      have hsum : ∑ k : Fin (m ^ 2), (if j = k then r_s else 0) * v (Sum.inr k) =
          r_s * v (Sum.inr j) := by
        have hrew : ∀ k : Fin (m ^ 2),
            (if j = k then r_s else 0) * v (Sum.inr k) =
            if k = j then r_s * v (Sum.inr k) else 0 := by
          intro k; by_cases hk : k = j
          · subst hk; simp
          · have hjk : j ≠ k := Ne.symm hk; simp [hk, hjk]
        simp_rw [hrew, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hsum] at hj; linarith
    have hv_eq : ∀ j : Fin (m ^ 2), v (Sum.inr j) = v (Sum.inl ()) / (m : ℝ) := by
      intro j
      have hj := hv_horiz j
      have hfact : r_s * (v (Sum.inr j) - v (Sum.inl ()) / (m : ℝ)) = 0 := by
        calc r_s * (v (Sum.inr j) - v (Sum.inl ()) / (m : ℝ))
            = (-r_s / (m : ℝ)) * v (Sum.inl ()) + r_s * v (Sum.inr j) := by ring
          _ = 0 := hj
      have hsub := (mul_eq_zero.1 hfact).resolve_left hrs.ne'
      linarith
    have hsum_zero : v (Sum.inl ()) + ∑ k : Fin (m ^ 2), v (Sum.inr k) = 0 :=
      (mul_eq_zero.1 hv_vert).resolve_left hcs.ne'
    simp_rw [hv_eq] at hsum_zero
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_zero
    have hcoeff : ((m : ℝ) + 1) * v (Sum.inl ()) = 0 := by
      have hcast : ((m ^ 2 : ℕ) : ℝ) * (v (Sum.inl ()) / (m : ℝ)) = (m : ℝ) * v (Sum.inl ()) := by
        push_cast; field_simp [hmpos.ne']
      linarith
    have hv0 : v (Sum.inl ()) = 0 := (mul_eq_zero.1 hcoeff).resolve_left (by linarith)
    ext x
    cases x with
    | inl u => cases u; exact hv0
    | inr j => rw [hv_eq j, hv0, zero_div]; rfl
  have hS_unit : IsUnit (acuteBasisMat m c_s r_s).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 hS_inj)
  refine ⟨hS_unit, ?_⟩
  intro c_g r_g z hz0 hz1 g H0
  set μ : ℝ := c_g / (((m : ℝ) ^ 2 + (m : ℝ)) * c_s)
  let α : AcuteCoord m → ℝ := fun
    | Sum.inl () => (m : ℝ) * μ
    | Sum.inr k  => (r_g / r_s) * z k + μ
  have hg_eq : g = acuteBasisMat m c_s r_s *ᵥ α := by
    ext x
    cases x with
    | inl u =>
      cases u
      simp only [g, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
        acuteBasisMat, acuteBasisVec, α]
      have hsum : ∑ k : Fin (m ^ 2), c_s * ((r_g / r_s) * z k + μ) =
          c_s * ((m : ℝ) ^ 2 * μ) := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.mul_sum, hz0, mul_zero,
          zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
      rw [hsum]
      dsimp [μ]
      have hden : ((m : ℝ) ^ 2 + (m : ℝ)) * c_s ≠ 0 := by positivity
      field_simp [hden, hcs.ne']
      ring
    | inr j =>
      simp only [g, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
        acuteBasisMat, acuteBasisVec, α]
      have hsum : ∑ k : Fin (m ^ 2), (if j = k then r_s else 0) * ((r_g / r_s) * z k + μ) =
          r_s * ((r_g / r_s) * z j + μ) := by
        have hrew : ∀ k : Fin (m ^ 2),
            (if j = k then r_s else 0) * ((r_g / r_s) * z k + μ) =
            if k = j then r_s * ((r_g / r_s) * z k + μ) else 0 := by
          intro k; by_cases hk : k = j
          · subst hk; simp
          · have hjk : j ≠ k := Ne.symm hk; simp [hk, hjk]
        simp_rw [hrew, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hsum]
      field_simp [hmpos.ne', hrs.ne']
      ring
  have hopt := (mvee_basis_exact_optimality (acuteBasisMat m c_s r_s) hS_unit).2.1 α
  rw [hg_eq]
  change (acuteBasisMat m c_s r_s *ᵥ α) ⬝ᵥ (H0 *ᵥ (acuteBasisMat m c_s r_s *ᵥ α)) = _
  rw [hopt, Fintype.sum_sum_type, Fintype.sum_unique]
  simp only [α]
  have hsq_sum : ∑ k : Fin (m ^ 2), ((r_g / r_s) * z k + μ) ^ 2 =
      (r_g / r_s) ^ 2 + (m : ℝ) ^ 2 * μ ^ 2 := by
    have hexp : ∀ k : Fin (m ^ 2), ((r_g / r_s) * z k + μ) ^ 2 =
        (r_g / r_s) ^ 2 * z k ^ 2 + (2 * (r_g / r_s) * μ) * z k + μ ^ 2 := fun _ => by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hz0, hz1, mul_one, mul_zero,
      add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  rw [hsq_sum]
  dsimp [μ]
  have hden1 : (m : ℝ) + 1 ≠ 0 := by linarith
  have hden2 : ((m : ℝ) ^ 2 + (m : ℝ)) * c_s ≠ 0 := by positivity
  field_simp [hden1, hden2, hcs.ne', hmpos.ne']
  ring

/-- **Wall 4B (Invertibility & Exact Affine-MVEE Coordinate Formula) [WALL 4]:**
Adding the north pole `u_pole = e_vert`, the lifted matrix `acuteAffineMat` is invertible for
every `m ≥ 1`, `c_s ∈ (0, 1)`, `r_s > 0`, and EVERY zero-mean unit guilty vector `g = (c_g, r_g z)`
has exact Affine-MVEE squared Mahalanobis norm
`(1, g) ⬝ᵥ (H_aff *ᵥ (1, g)) = ((c_g - c_s)/(1 - c_s))² + (r_g / r_s)² + 2 ((1 - c_g)/(1 - c_s))² / (m + 1)²`! -/
theorem wall4_affine_mvee_exact {m : ℕ} (hm : 1 ≤ m) {c_s r_s : ℝ}
    (hcs1 : c_s < 1) (hrs : 0 < r_s) :
    IsUnit (acuteAffineMat m c_s r_s).det ∧
    ∀ (c_g r_g : ℝ) (z : Fin (m ^ 2) → ℝ),
      (∑ k : Fin (m ^ 2), z k = 0) → (∑ k : Fin (m ^ 2), z k ^ 2 = 1) →
      let g_lift : Unit ⊕ AcuteCoord m → ℝ := fun
        | Sum.inl ()           => 1
        | Sum.inr (Sum.inl ()) => c_g
        | Sum.inr (Sum.inr k)  => r_g * z k
      let Haff := ((acuteAffineMat m c_s r_s)⁻¹)ᵀ * (acuteAffineMat m c_s r_s)⁻¹
      g_lift ⬝ᵥ (Haff *ᵥ g_lift) =
        ((c_g - c_s) / (1 - c_s)) ^ 2 + (r_g / r_s) ^ 2 +
          2 * ((1 - c_g) / (1 - c_s)) ^ 2 / ((m : ℝ) + 1) ^ 2 := by
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have h1mcs : 0 < 1 - c_s := by linarith
  have hS_inj : Function.Injective (acuteAffineMat m c_s r_s).mulVec := by
    intro α β h
    have hdiff : acuteAffineMat m c_s r_s *ᵥ (α - β) = 0 := by
      rw [Matrix.mulVec_sub, h, sub_self]
    suffices h0 : α - β = 0 by exact sub_eq_zero.1 h0
    set v := α - β
    have hv_sum : v (Sum.inl ()) + (v (Sum.inr (Sum.inl ())) +
        ∑ k : Fin (m ^ 2), v (Sum.inr (Sum.inr k))) = 0 := by
      have h0 := congrFun hdiff (Sum.inl ())
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
        acuteAffineMat, one_mul, Pi.zero_apply] at h0
      linarith
    have hv_vert : v (Sum.inl ()) + c_s * (v (Sum.inr (Sum.inl ())) +
        ∑ k : Fin (m ^ 2), v (Sum.inr (Sum.inr k))) = 0 := by
      have h0 := congrFun hdiff (Sum.inr (Sum.inl ()))
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
        acuteAffineMat, acutePole, acuteBasisVec, one_mul, Pi.zero_apply] at h0
      rw [← Finset.mul_sum] at h0
      linarith
    have hv_tail0 : v (Sum.inr (Sum.inl ())) + ∑ k : Fin (m ^ 2), v (Sum.inr (Sum.inr k)) = 0 := by
      have : (1 - c_s) * (v (Sum.inr (Sum.inl ())) + ∑ k : Fin (m ^ 2), v (Sum.inr (Sum.inr k))) = 0 := by
        linarith
      exact (mul_eq_zero.1 this).resolve_left h1mcs.ne'
    have hv_pole0 : v (Sum.inl ()) = 0 := by linarith
    have hv_horiz : ∀ j : Fin (m ^ 2),
        (-r_s / (m : ℝ)) * v (Sum.inr (Sum.inl ())) + r_s * v (Sum.inr (Sum.inr j)) = 0 := by
      intro j
      have hj := congrFun hdiff (Sum.inr (Sum.inr j))
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
        acuteAffineMat, acutePole, acuteBasisVec, zero_mul, zero_add, Pi.zero_apply] at hj
      have hsum : ∑ k : Fin (m ^ 2), (if j = k then r_s else 0) * v (Sum.inr (Sum.inr k)) =
          r_s * v (Sum.inr (Sum.inr j)) := by
        have hrew : ∀ k : Fin (m ^ 2),
            (if j = k then r_s else 0) * v (Sum.inr (Sum.inr k)) =
            if k = j then r_s * v (Sum.inr (Sum.inr k)) else 0 := by
          intro k; by_cases hk : k = j
          · subst hk; simp
          · have hjk : j ≠ k := Ne.symm hk; simp [hk, hjk]
        simp_rw [hrew, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hsum] at hj; linarith
    have hv_eq : ∀ j : Fin (m ^ 2), v (Sum.inr (Sum.inr j)) = v (Sum.inr (Sum.inl ())) / (m : ℝ) := by
      intro j
      have hj := hv_horiz j
      have hfact : r_s * (v (Sum.inr (Sum.inr j)) - v (Sum.inr (Sum.inl ())) / (m : ℝ)) = 0 := by
        calc r_s * (v (Sum.inr (Sum.inr j)) - v (Sum.inr (Sum.inl ())) / (m : ℝ))
            = (-r_s / (m : ℝ)) * v (Sum.inr (Sum.inl ())) + r_s * v (Sum.inr (Sum.inr j)) := by ring
          _ = 0 := hj
      linarith [(mul_eq_zero.1 hfact).resolve_left hrs.ne']
    simp_rw [hv_eq] at hv_tail0
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hv_tail0
    have hcoeff : ((m : ℝ) + 1) * v (Sum.inr (Sum.inl ())) = 0 := by
      have hcast : ((m ^ 2 : ℕ) : ℝ) * (v (Sum.inr (Sum.inl ())) / (m : ℝ)) =
          (m : ℝ) * v (Sum.inr (Sum.inl ())) := by
        push_cast; field_simp [hmpos.ne']
      linarith
    have hv_bal0 : v (Sum.inr (Sum.inl ())) = 0 := (mul_eq_zero.1 hcoeff).resolve_left (by linarith)
    ext x
    rcases x with ⟨⟩ | (⟨⟩ | j)
    · exact hv_pole0
    · exact hv_bal0
    · rw [hv_eq j, hv_bal0, zero_div]; rfl
  have hS_unit : IsUnit (acuteAffineMat m c_s r_s).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 hS_inj)
  refine ⟨hS_unit, ?_⟩
  intro c_g r_g z hz0 hz1 g_lift Haff
  set β0 : ℝ := (c_g - c_s) / (1 - c_s)
  set μ : ℝ := (1 - c_g) / ((1 - c_s) * ((m : ℝ) ^ 2 + (m : ℝ)))
  let β : Unit ⊕ AcuteCoord m → ℝ := fun
    | Sum.inl ()           => β0
    | Sum.inr (Sum.inl ()) => (m : ℝ) * μ
    | Sum.inr (Sum.inr k)  => (r_g / r_s) * z k + μ
  have htail_sum : (m : ℝ) * μ + ∑ k : Fin (m ^ 2), ((r_g / r_s) * z k + μ) =
      (1 - c_g) / (1 - c_s) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hz0, mul_zero, zero_add,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [μ]
    have hden : (1 - c_s) * ((m : ℝ) ^ 2 + (m : ℝ)) ≠ 0 := by positivity
    push_cast; field_simp [hden, h1mcs.ne']; ring
  have hg_eq : g_lift = acuteAffineMat m c_s r_s *ᵥ β := by
    ext x
    rcases x with ⟨⟩ | (⟨⟩ | j)
    · simp only [g_lift, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
        acuteAffineMat, one_mul, β]
      rw [htail_sum]; dsimp [β0]; field_simp [h1mcs.ne']; ring
    · simp only [g_lift, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
        acuteAffineMat, acutePole, acuteBasisVec, one_mul, β]
      rw [← Finset.mul_sum, ← mul_add, htail_sum]; dsimp [β0]; field_simp [h1mcs.ne']; ring
    · simp only [g_lift, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
        acuteAffineMat, acutePole, acuteBasisVec, zero_mul, zero_add, β]
      have hsum : ∑ k : Fin (m ^ 2), (if j = k then r_s else 0) * ((r_g / r_s) * z k + μ) =
          r_s * ((r_g / r_s) * z j + μ) := by
        have hrew : ∀ k : Fin (m ^ 2),
            (if j = k then r_s else 0) * ((r_g / r_s) * z k + μ) =
            if k = j then r_s * ((r_g / r_s) * z k + μ) else 0 := by
          intro k; by_cases hk : k = j
          · subst hk; simp
          · have hjk : j ≠ k := Ne.symm hk; simp [hk, hjk]
        simp_rw [hrew, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hsum]
      field_simp [hmpos.ne', hrs.ne']; ring
  have hopt := (mvee_basis_exact_optimality (acuteAffineMat m c_s r_s) hS_unit).2.1 β
  rw [hg_eq]
  change (acuteAffineMat m c_s r_s *ᵥ β) ⬝ᵥ (Haff *ᵥ (acuteAffineMat m c_s r_s *ᵥ β)) = _
  rw [hopt, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sum_type, Fintype.sum_unique]
  simp only [β]
  have hsq_sum : ∑ k : Fin (m ^ 2), ((r_g / r_s) * z k + μ) ^ 2 =
      (r_g / r_s) ^ 2 + (m : ℝ) ^ 2 * μ ^ 2 := by
    have hexp : ∀ k : Fin (m ^ 2), ((r_g / r_s) * z k + μ) ^ 2 =
        (r_g / r_s) ^ 2 * z k ^ 2 + (2 * (r_g / r_s) * μ) * z k + μ ^ 2 := fun _ => by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hz0, hz1, mul_one, mul_zero,
      add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  rw [hsq_sum]
  dsimp [β0, μ]
  have hden1 : (m : ℝ) + 1 ≠ 0 := by linarith
  have hden2 : (1 - c_s) * ((m : ℝ) ^ 2 + (m : ℝ)) ≠ 0 := by positivity
  field_simp [hden1, hden2, h1mcs.ne', hmpos.ne']
  ring

/-- **Wall 4C (Concrete `d = 64` Certificates Breaking BOTH Origin-MVEE AND Affine-MVEE at `59.6%`
and `81.1%` Negative) [WALL 4]:**
At `m = 8` (`d = 64`), `c_s = 36/100`, `r_s = √(8704/10000)`:
1. Safe–safe acute positivity: `c_s² - r_s² / 8 = 0.0208 > 0`.
2. **Equilateral Triangle (`c_g = 54/100`, `59.6%` negative):** `c_g² - r_g²/2 < 0`,
   `(1200 / 1266)² * (2 / 3) > 596 / 1000`, AND BOTH Origin-MVEE (`< 87/100 < 1`) and
   Affine-MVEE (`< 91/100 < 1`) Mahalanobis norms are strictly `< 1`!
3. **Rank-1 Hadamard (`c_g = 68/100`, `81.1%` negative):** `c_g² - r_g² < 0`,
   `(600 / 666)² > 811 / 1000`, AND BOTH Origin-MVEE (`< 71/100 < 1`) and
   Affine-MVEE (`< 88/100 < 1`) Mahalanobis norms are strictly `< 1`! -/
theorem wall4_concrete_d64_mvee_barriers :
    let c_s : ℝ := 36 / 100
    let r_s : ℝ := Real.sqrt (1 - c_s ^ 2)
    let c_g_tri : ℝ := 54 / 100
    let r_g_tri : ℝ := Real.sqrt (1 - c_g_tri ^ 2)
    let c_g_rk1 : ℝ := 68 / 100
    let r_g_rk1 : ℝ := Real.sqrt (1 - c_g_rk1 ^ 2)
    (0 < c_s ^ 2 - r_s ^ 2 / 8) ∧
    (c_g_tri ^ 2 - r_g_tri ^ 2 / 2 < 0) ∧
    ((596 / 1000 : ℝ) < (1200 / 1266 : ℝ) ^ 2 * (2 / 3)) ∧
    ((r_g_tri / r_s) ^ 2 + 2 * c_g_tri ^ 2 / (c_s ^ 2 * (8 + 1 : ℝ) ^ 2) < 1) ∧
    (((c_g_tri - c_s) / (1 - c_s)) ^ 2 + (r_g_tri / r_s) ^ 2 +
      2 * ((1 - c_g_tri) / (1 - c_s)) ^ 2 / (8 + 1 : ℝ) ^ 2 < 1) ∧
    (c_g_rk1 ^ 2 - r_g_rk1 ^ 2 < 0) ∧
    ((811 / 1000 : ℝ) < (600 / 666 : ℝ) ^ 2) ∧
    ((r_g_rk1 / r_s) ^ 2 + 2 * c_g_rk1 ^ 2 / (c_s ^ 2 * (8 + 1 : ℝ) ^ 2) < 1) ∧
    (((c_g_rk1 - c_s) / (1 - c_s)) ^ 2 + (r_g_rk1 / r_s) ^ 2 +
      2 * ((1 - c_g_rk1) / (1 - c_s)) ^ 2 / (8 + 1 : ℝ) ^ 2 < 1) := by
  intro c_s r_s c_g_tri r_g_tri c_g_rk1 r_g_rk1
  have hrs2 : r_s ^ 2 = 8704 / 10000 := by
    dsimp [r_s, c_s]; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hrt2 : r_g_tri ^ 2 = 7084 / 10000 := by
    dsimp [r_g_tri, c_g_tri]; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hrr2 : r_g_rk1 ^ 2 = 5376 / 10000 := by
    dsimp [r_g_rk1, c_g_rk1]; rw [Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrs2]; dsimp [c_s]; norm_num
  · rw [hrt2]; dsimp [c_g_tri]; norm_num
  · norm_num
  · rw [div_pow, hrt2, hrs2]; dsimp [c_g_tri, c_s]; norm_num
  · rw [div_pow r_g_tri, hrt2, hrs2]; dsimp [c_g_tri, c_s]; norm_num
  · rw [hrr2]; dsimp [c_g_rk1]; norm_num
  · norm_num
  · rw [div_pow, hrr2, hrs2]; dsimp [c_g_rk1, c_s]; norm_num
  · rw [div_pow r_g_rk1, hrr2, hrs2]; dsimp [c_g_rk1, c_s]; norm_num

/-! ### Part 4B. [ADVANCE 1] Combined `SVD ↔ MVEE` Cantelli–Parseval Duality Law -/

/-- **Finite-Dimensional One-Sided Cantelli Inequality [ADVANCE 1]:**
For any finite nonempty index type `ι`, any zero-mean function `Z : ι → ℝ` (`∑ i, Z i = 0`),
and any `t > 0`, letting `σ² := (∑ i, Z i²) / |ι|`,
`#{i | Z i ≤ -t} / |ι| ≤ σ² / (σ² + t²)`. -/
theorem finite_cantelli_ineq {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (Z : ι → ℝ) (hmean : ∑ i : ι, Z i = 0) (t : ℝ) (ht : 0 < t) :
    let σ2 : ℝ := (∑ i : ι, Z i ^ 2) / (Fintype.card ι : ℝ)
    ((Finset.univ.filter (fun i : ι => Z i ≤ -t)).card : ℝ) / (Fintype.card ι : ℝ) ≤
      σ2 / (σ2 + t ^ 2) := by
  intro σ2
  have hNpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hσ2_nn : 0 ≤ σ2 := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hNpos.le
  have hden_pos : 0 < σ2 + t ^ 2 := by positivity
  set S := Finset.univ.filter (fun i : ι => Z i ≤ -t)
  set Sc := Finset.univ.filter (fun i : ι => ¬Z i ≤ -t)
  have hcard_sum : (S.card : ℝ) + (Sc.card : ℝ) = (Fintype.card ι : ℝ) := by
    have hnat : S.card + Sc.card = Fintype.card ι := by
      simpa [S, Sc] using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
        (p := fun i => Z i ≤ -t)
    exact_mod_cast hnat
  have hsum_split : ∑ i ∈ S, Z i + ∑ i ∈ Sc, Z i = 0 := by
    rw [← hmean]
    exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => Z i ≤ -t) Z
  have hsq_split : ∑ i ∈ S, Z i ^ 2 + ∑ i ∈ Sc, Z i ^ 2 = ∑ i : ι, Z i ^ 2 :=
    Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => Z i ≤ -t) (fun i => Z i ^ 2)
  have hS_sum_le : ∑ i ∈ S, Z i ≤ -(t * (S.card : ℝ)) := by
    calc ∑ i ∈ S, Z i
        ≤ ∑ _i ∈ S, (-t) := Finset.sum_le_sum fun i hi => (Finset.mem_filter.1 hi).2
      _ = -(t * (S.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hSc_sum_ge : t * (S.card : ℝ) ≤ ∑ i ∈ Sc, Z i := by linarith
  have hS_sq_ge : (S.card : ℝ) * t ^ 2 ≤ ∑ i ∈ S, Z i ^ 2 := by
    calc (S.card : ℝ) * t ^ 2
        = ∑ _i ∈ S, t ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ S, Z i ^ 2 := Finset.sum_le_sum fun i hi => by
          have hle : Z i ≤ -t := (Finset.mem_filter.1 hi).2
          nlinarith only [hle, ht]
  -- Cauchy–Schwarz on `Sc`: `(∑_{i ∈ Sc} Z i)² ≤ |Sc| * ∑_{i ∈ Sc} Z i²`
  have hCS : (∑ i ∈ Sc, Z i) ^ 2 ≤ (Sc.card : ℝ) * ∑ i ∈ Sc, Z i ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Sc (fun _ => (1 : ℝ)) Z
    simpa [Finset.sum_const, nsmul_eq_mul] using h1
  -- Show `|S| * (σ² + t²) ≤ |ι| * σ²` (avoiding division by `|Sc|` completely!)
  have hSc_sq_ge : (t * (S.card : ℝ)) ^ 2 ≤ (Sc.card : ℝ) * ∑ i ∈ Sc, Z i ^ 2 := by
    have hnn : 0 ≤ t * (S.card : ℝ) := by positivity
    exact le_trans (pow_le_pow_left₀ hnn hSc_sum_ge 2) hCS
  have hkey : (S.card : ℝ) * (σ2 + t ^ 2) ≤ (Fintype.card ι : ℝ) * σ2 := by
    have hNσ2 : (Fintype.card ι : ℝ) * σ2 = ∑ i : ι, Z i ^ 2 := by
      dsimp [σ2]; field_simp [hNpos.ne']
    rw [hNσ2]
    have hSc_nn : 0 ≤ (Sc.card : ℝ) := Nat.cast_nonneg _
    have hS_nn : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
    have hSc_eq : (Sc.card : ℝ) = (Fintype.card ι : ℝ) - (S.card : ℝ) := by linarith
    -- Multiply `∑_all Z^2 = ∑_S Z^2 + ∑_Sc Z^2` by `|Sc|`:
    have hmul_Sc : (Sc.card : ℝ) * (∑ i : ι, Z i ^ 2) ≥
        (Sc.card : ℝ) * ((S.card : ℝ) * t ^ 2) + (t * (S.card : ℝ)) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hS_sq_ge hSc_nn
      have h2 : (Sc.card : ℝ) * (∑ i : ι, Z i ^ 2) =
          (Sc.card : ℝ) * (∑ i ∈ S, Z i ^ 2) + (Sc.card : ℝ) * (∑ i ∈ Sc, Z i ^ 2) := by
        rw [← hsq_split, mul_add]
      linarith
    have hfactor : (Sc.card : ℝ) * ((S.card : ℝ) * t ^ 2) + (t * (S.card : ℝ)) ^ 2 =
        (Fintype.card ι : ℝ) * (S.card : ℝ) * t ^ 2 := by
      rw [hSc_eq]; ring
    have hfinal : (Fintype.card ι : ℝ) * (S.card : ℝ) * t ^ 2 ≤
        ((Fintype.card ι : ℝ) - (S.card : ℝ)) * (∑ i : ι, Z i ^ 2) := by
      rw [← hSc_eq]; linarith
    have hmul_N : (Fintype.card ι : ℝ) * ((S.card : ℝ) * (σ2 + t ^ 2)) ≤
        (Fintype.card ι : ℝ) * (∑ i : ι, Z i ^ 2) := by
      have hL : (Fintype.card ι : ℝ) * ((S.card : ℝ) * (σ2 + t ^ 2)) =
          (S.card : ℝ) * ((Fintype.card ι : ℝ) * σ2) +
            (Fintype.card ι : ℝ) * (S.card : ℝ) * t ^ 2 := by ring
      have hexp : ((Fintype.card ι : ℝ) - (S.card : ℝ)) * (∑ i : ι, Z i ^ 2) =
          (Fintype.card ι : ℝ) * (∑ i : ι, Z i ^ 2) - (S.card : ℝ) * (∑ i : ι, Z i ^ 2) := by ring
      rw [hL, hNσ2]
      linarith
    nlinarith only [hmul_N, hNpos]
  rw [div_le_div_iff₀ hNpos hden_pos]
  linarith

/-- **Cantelli `> 50%` Variance Ceiling [ADVANCE 1]:**
If a zero-mean finite random variable `Z` satisfies `Pr[Z < -t] > 1/2` (`t > 0`), then `t² < σ²`. -/
theorem finite_cantelli_gt_half_lt_var {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (Z : ι → ℝ) (hmean : ∑ i : ι, Z i = 0) (t : ℝ) (ht : 0 < t)
    (hgt : (1 / 2 : ℝ) <
      ((Finset.univ.filter (fun i : ι => Z i < -t)).card : ℝ) / (Fintype.card ι : ℝ)) :
    t ^ 2 < (∑ i : ι, Z i ^ 2) / (Fintype.card ι : ℝ) := by
  have hNpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hsub : (Finset.univ.filter (fun i : ι => Z i < -t)).card ≤
      (Finset.univ.filter (fun i : ι => Z i ≤ -t)).card :=
    Finset.card_le_card fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi.le
  have hsubR : ((Finset.univ.filter (fun i : ι => Z i < -t)).card : ℝ) / (Fintype.card ι : ℝ) ≤
      ((Finset.univ.filter (fun i : ι => Z i ≤ -t)).card : ℝ) / (Fintype.card ι : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hsub) hNpos.le
  have hc := finite_cantelli_ineq Z hmean t ht
  set σ2 : ℝ := (∑ i : ι, Z i ^ 2) / (Fintype.card ι : ℝ)
  have hσ2_nn : 0 ≤ σ2 := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hNpos.le
  have hlt : (1 / 2 : ℝ) < σ2 / (σ2 + t ^ 2) := lt_of_lt_of_le hgt (le_trans hsubR hc)
  have hden : 0 < σ2 + t ^ 2 := by positivity
  rw [lt_div_iff₀ hden] at hlt
  linarith

/-- **Exact Isotropic Cross-Inner-Product Second Moment [ADVANCE 1]:**
If two finite clouds `A, B : Fin m → (Fin d → ℝ)` (`m ≥ 1`) have zero mean and isotropic covariance
`(1 / k) P` on a rank-`k` orthogonal projector `P` (`Pᵀ = P`, `P * P = P`, `P.trace = k`), then the
cross-inner-product `Z(i, j) := ⟪A i, B j⟫` has exact zero mean and exact second moment `1 / k`! -/
theorem isotropic_cross_second_moment {m d : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 1 ≤ k)
    (P : Matrix (Fin d) (Fin d) ℝ) (hPsym : Pᵀ = P) (hPidem : P * P = P) (hPtr : P.trace = (k : ℝ))
    (A B : Fin m → (Fin d → ℝ))
    (hAmean : ∀ r : Fin d, ∑ i : Fin m, A i r = 0)
    (hAcov : ∀ r s : Fin d, (∑ i : Fin m, A i r * A i s) / (m : ℝ) = P r s / (k : ℝ))
    (hBcov : ∀ r s : Fin d, (∑ j : Fin m, B j r * B j s) / (m : ℝ) = P r s / (k : ℝ)) :
    (∑ p : Fin m × Fin m, dotR (A p.1) (B p.2) = 0) ∧
    (∑ p : Fin m × Fin m, (dotR (A p.1) (B p.2)) ^ 2) / ((Fintype.card (Fin m × Fin m) : ℝ)) =
      1 / (k : ℝ) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
  constructor
  · rw [Fintype.sum_prod_type]
    have hinner : ∀ j : Fin m, ∑ i : Fin m, dotR (A i) (B j) = 0 := by
      intro j
      dsimp [dotR]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [← Finset.sum_mul, hAmean r, zero_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ => hinner j
  · have hsum_sq : ∑ p : Fin m × Fin m, (dotR (A p.1) (B p.2)) ^ 2 =
        ((m : ℝ) ^ 2 / (k : ℝ) ^ 2) * (P * P).trace := by
      rw [Fintype.sum_prod_type]
      have hexp : ∀ i j : Fin m, (dotR (A i) (B j)) ^ 2 =
          ∑ r : Fin d, ∑ s : Fin d, (A i r * A i s) * (B j r * B j s) := by
        intro i j
        dsimp [dotR]
        rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
      simp_rw [hexp]
      -- Swap `∑ i, ∑ j` inside `∑ r, ∑ s`
      calc ∑ i : Fin m, ∑ j : Fin m, ∑ r : Fin d, ∑ s : Fin d, (A i r * A i s) * (B j r * B j s)
          = ∑ i : Fin m, ∑ r : Fin d, ∑ s : Fin d, (A i r * A i s) * (∑ j : Fin m, B j r * B j s) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun s _ => (Finset.mul_sum ..).symm
        _ = ∑ r : Fin d, ∑ s : Fin d, (∑ i : Fin m, A i r * A i s) * (∑ j : Fin m, B j r * B j s) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun s _ => (Finset.sum_mul ..).symm
        _ = ∑ r : Fin d, ∑ s : Fin d, ((m : ℝ) * (P r s / (k : ℝ))) * ((m : ℝ) * (P s r / (k : ℝ))) := by
              refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
              have hA := (div_eq_iff hmpos.ne').1 (hAcov r s)
              have hB := (div_eq_iff hmpos.ne').1 (hBcov r s)
              have hsym : P r s = P s r := by
                have := congrFun (congrFun hPsym s) r
                simpa [Matrix.transpose_apply] using this
              rw [hA, hB, hsym]; ring
        _ = ((m : ℝ) ^ 2 / (k : ℝ) ^ 2) * (P * P).trace := by
              rw [Matrix.trace, Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => ?_
              simp only [Matrix.diag, Matrix.mul_apply, Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ => by ring
    rw [hsum_sq, hPidem, hPtr, Fintype.card_prod, Fintype.card_fin]
    push_cast
    field_simp [hmpos.ne', hkpos.ne']

/-- **Exact Finite-Dimensional Parseval Peak Lemma [ADVANCE 1]:**
If `A : Fin m → (Fin d → ℝ)` (`m ≥ 1`) has isotropic covariance `(1 / k) P` and `w : Fin d → ℝ`
is any unit eigenvector in the image of `P` (`P *ᵥ w = w`, `dotR w w = 1`), then there exists
`i : Fin m` with `|dotR w (A i)| ≥ 1 / √k` (`(dotR w (A i))² ≥ 1 / k`)! -/
theorem isotropic_parseval_peak {m d : ℕ} (hm : 1 ≤ m) {k : ℕ} (_hk : 1 ≤ k)
    (P : Matrix (Fin d) (Fin d) ℝ)
    (A : Fin m → (Fin d → ℝ))
    (hAcov : ∀ r s : Fin d, (∑ i : Fin m, A i r * A i s) / (m : ℝ) = P r s / (k : ℝ))
    (w : Fin d → ℝ) (hPw : P *ᵥ w = w) (hw : dotR w w = 1) :
    ∃ i : Fin m, 1 / (k : ℝ) ≤ (dotR w (A i)) ^ 2 := by
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
  have havg : ∑ i : Fin m, (dotR w (A i)) ^ 2 = (m : ℝ) / (k : ℝ) := by
    have hexp : ∀ i : Fin m, (dotR w (A i)) ^ 2 =
        ∑ r : Fin d, ∑ s : Fin d, w r * (A i r * A i s) * w s := by
      intro i; dsimp [dotR]; rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
    simp_rw [hexp]
    calc ∑ i : Fin m, ∑ r : Fin d, ∑ s : Fin d, w r * (A i r * A i s) * w s
        = ∑ r : Fin d, ∑ s : Fin d, w r * (∑ i : Fin m, A i r * A i s) * w s := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => by
              rw [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ r : Fin d, ∑ s : Fin d, w r * ((m : ℝ) * (P r s / (k : ℝ))) * w s := by
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
            have hA := (div_eq_iff hmpos.ne').1 (hAcov r s)
            rw [hA]; ring
      _ = ((m : ℝ) / (k : ℝ)) * ∑ r : Fin d, w r * (P *ᵥ w) r := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => by ring
      _ = (m : ℝ) / (k : ℝ) := by
            rw [hPw]
            change ((m : ℝ) / (k : ℝ)) * dotR w w = _
            rw [hw, mul_one]
  by_contra hall
  push Not at hall
  have hlt : ∑ i : Fin m, (dotR w (A i)) ^ 2 < ∑ _i : Fin m, (1 / (k : ℝ)) :=
    Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.2 ⟨⟨0, by omega⟩⟩) (fun i _ => hall i)
  rw [havg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div] at hlt
  exact lt_irrefl _ hlt

/-- **Combined `SVD ↔ MVEE` Parseval–Cantelli Duality Theorem [ADVANCE 1] (`PHASE3_SKETCH.md` §§2, 4.2):**
For any ambient dimension `d ≥ 1`, guilty subspace dimension `1 ≤ k ≤ d`, zero-mean `k`-isotropic
guilty clouds `A, B : Fin m → (Fin d → ℝ)` (`m ≥ 1`) with `> 50%` negative pairs at unit-sphere
parameters `(c_g, r_g)` (`c_g, r_g > 0`, `c_g² + r_g² = 1`):
1. **Cantelli Ceiling:** `(c_g² / r_g²)² < 1 / k` (`c_g² / r_g² < 1 / √k`).
2. **SVD Stealth Impossibility for ALL `k + √k ≤ d`:** For EVERY safe horizontal radius `r_s ≤ 1`
   and EVERY unit eigenvector `w ∈ range(P)`, if `SVD` stealth holds (`∀ i, |⟪w, r_g A i⟫| < r_s / √d`),
   then `(d : ℝ) < (k : ℝ) + √k`! Contrapositively, whenever `(k : ℝ) + √k ≤ (d : ℝ)`, there ALWAYS
   exists a guilty vector with `|⟪w, r_g A i⟫| ≥ r_s / √d` (exposed by `SVD`)!
3. **MVEE Radius Impossibility for Flat Safe Shells (`k ≈ d - 1`):** For ANY safe shell `(c_s, r_s)`
   (`c_s, r_s > 0`, `c_s² + r_s² = 1`) where safe–guilty positivity requires
   `(c_s / r_s) * (c_g / r_g) ≥ 1 / √k`, we UNCONDITIONALLY have **`r_s < r_g`** (pushing the guilty
   cloud strictly outside the safe shell's horizontal `ℓ₂`-radius and exposing it to `MVEE`)! -/
theorem svd_mvee_parseval_cantelli_duality {m d k : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (P : Matrix (Fin d) (Fin d) ℝ) (hPsym : Pᵀ = P) (hPidem : P * P = P) (hPtr : P.trace = (k : ℝ))
    (A B : Fin m → (Fin d → ℝ))
    (hAmean : ∀ r : Fin d, ∑ i : Fin m, A i r = 0)
    (hAcov : ∀ r s : Fin d, (∑ i : Fin m, A i r * A i s) / (m : ℝ) = P r s / (k : ℝ))
    (hBcov : ∀ r s : Fin d, (∑ j : Fin m, B j r * B j s) / (m : ℝ) = P r s / (k : ℝ))
    {c_g r_g : ℝ} (hcg : 0 < c_g) (hrg : 0 < r_g) (hunit_g : c_g ^ 2 + r_g ^ 2 = 1)
    (hneg : (1 / 2 : ℝ) <
      ((Finset.univ.filter (fun p : Fin m × Fin m =>
          c_g ^ 2 + r_g ^ 2 * dotR (A p.1) (B p.2) < 0)).card : ℝ) /
        (Fintype.card (Fin m × Fin m) : ℝ)) :
    (c_g ^ 2 / r_g ^ 2 < 1 / Real.sqrt (k : ℝ)) ∧
    (∀ (r_s : ℝ), r_s ≤ 1 →
      ∀ (w : Fin d → ℝ), P *ᵥ w = w → dotR w w = 1 →
      (∀ i : Fin m, |r_g * dotR w (A i)| < r_s / Real.sqrt (d : ℝ)) →
      (d : ℝ) < (k : ℝ) + Real.sqrt (k : ℝ)) ∧
    (∀ (c_s r_s : ℝ), 0 < c_s → 0 < r_s → c_s ^ 2 + r_s ^ 2 = 1 →
      1 / Real.sqrt (k : ℝ) ≤ (c_s / r_s) * (c_g / r_g) →
      r_s < r_g) := by
  have : Nonempty (Fin m × Fin m) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (by omega)
  have hsqk : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.2 hkpos
  have hsqd : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.2 hdpos
  -- Part 1: Cantelli ceiling `c_g² / r_g² < 1 / √k`
  have hiso := isotropic_cross_second_moment hm hk P hPsym hPidem hPtr A B hAmean hAcov hBcov
  have hpred : ∀ p : Fin m × Fin m,
      (c_g ^ 2 + r_g ^ 2 * dotR (A p.1) (B p.2) < 0) ↔
      dotR (A p.1) (B p.2) < -(c_g ^ 2 / r_g ^ 2) := by
    intro p
    have hrg2 : 0 < r_g ^ 2 := sq_pos_of_pos hrg
    constructor
    · intro h
      rw [lt_neg, div_lt_iff₀ hrg2]; linarith
    · intro h
      rw [lt_neg, div_lt_iff₀ hrg2] at h; linarith
  have hcard_eq : (Finset.univ.filter (fun p : Fin m × Fin m =>
      c_g ^ 2 + r_g ^ 2 * dotR (A p.1) (B p.2) < 0)).card =
      (Finset.univ.filter (fun p : Fin m × Fin m =>
      dotR (A p.1) (B p.2) < -(c_g ^ 2 / r_g ^ 2))).card :=
    congrArg Finset.card (by ext p; simp [hpred])
  have hneg' : (1 / 2 : ℝ) <
      ((Finset.univ.filter (fun p : Fin m × Fin m =>
          dotR (A p.1) (B p.2) < -(c_g ^ 2 / r_g ^ 2))).card : ℝ) /
        (Fintype.card (Fin m × Fin m) : ℝ) := by
    rwa [← hcard_eq]
  have hcant_sq : (c_g ^ 2 / r_g ^ 2) ^ 2 < 1 / (k : ℝ) := by
    have hc := finite_cantelli_gt_half_lt_var (fun p : Fin m × Fin m => dotR (A p.1) (B p.2))
      hiso.1 (c_g ^ 2 / r_g ^ 2) (by positivity) hneg'
    rwa [hiso.2] at hc
  have hcant : c_g ^ 2 / r_g ^ 2 < 1 / Real.sqrt (k : ℝ) := by
    have hsq_eq : (1 / Real.sqrt (k : ℝ)) ^ 2 = 1 / (k : ℝ) := by
      rw [div_pow, one_pow, Real.sq_sqrt hkpos.le]
    have hnnL : 0 ≤ c_g ^ 2 / r_g ^ 2 := by positivity
    have hnnR : 0 ≤ 1 / Real.sqrt (k : ℝ) := by positivity
    nlinarith only [hcant_sq, hsq_eq, hnnL, hnnR]
  refine ⟨hcant, ?_, ?_⟩
  · -- Part 2: SVD Stealth vs. Cantelli ⇒ `d < k + √k`
    intro r_s hrs1 w hPw hw hStealth
    obtain ⟨i, hi⟩ := isotropic_parseval_peak hm hk P A hAcov w hPw hw
    have hst := hStealth i
    have hst_sq : (r_g * dotR w (A i)) ^ 2 < (r_s / Real.sqrt (d : ℝ)) ^ 2 := by
      have hnn : 0 ≤ |r_g * dotR w (A i)| := abs_nonneg _
      have hposR : 0 ≤ r_s / Real.sqrt (d : ℝ) := le_trans hnn hst.le
      have hsq := (sq_lt_sq₀ hnn hposR).2 hst
      rwa [sq_abs] at hsq
    rw [mul_pow, div_pow, Real.sq_sqrt hdpos.le] at hst_sq
    have hrg_peak : r_g ^ 2 / (k : ℝ) ≤ r_g ^ 2 * (dotR w (A i)) ^ 2 := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hi (sq_nonneg _)
    have hrs_pos : 0 < r_s := by
      have : 0 < r_s / Real.sqrt (d : ℝ) := lt_of_le_of_lt (abs_nonneg _) hst
      exact (div_pos_iff_of_pos_right hsqd).1 this
    have hrs2_le1 : r_s ^ 2 ≤ 1 := by nlinarith only [hrs1, hrs_pos]
    have hrg2_lt : r_g ^ 2 < (k : ℝ) / (d : ℝ) := by
      have h1 : r_g ^ 2 / (k : ℝ) < 1 / (d : ℝ) := by
        calc r_g ^ 2 / (k : ℝ) ≤ r_g ^ 2 * (dotR w (A i)) ^ 2 := hrg_peak
          _ < r_s ^ 2 / (d : ℝ) := hst_sq
          _ ≤ 1 / (d : ℝ) := div_le_div_of_nonneg_right hrs2_le1 hdpos.le
      rw [div_lt_div_iff₀ hkpos hdpos] at h1
      rw [lt_div_iff₀ hdpos]
      linarith
    -- From `r_g² < k / d` and `c_g² = 1 - r_g²`, obtain `d / k - 1 < c_g² / r_g² < 1 / √k`
    have hratio_gt : (d : ℝ) / (k : ℝ) - 1 < c_g ^ 2 / r_g ^ 2 := by
      have h1 : r_g ^ 2 * (d : ℝ) < (k : ℝ) := (lt_div_iff₀ hdpos).1 hrg2_lt
      have h2 : (d : ℝ) / (k : ℝ) - 1 = ((d : ℝ) - (k : ℝ)) / (k : ℝ) := by
        field_simp [hkpos.ne']
      have h3 : c_g ^ 2 / r_g ^ 2 = (1 - r_g ^ 2) / r_g ^ 2 := by rw [show c_g ^ 2 = 1 - r_g ^ 2 by linarith]
      rw [h2, h3, div_lt_div_iff₀ hkpos (sq_pos_of_pos hrg)]
      linarith
    have hcomb : (d : ℝ) / (k : ℝ) - 1 < 1 / Real.sqrt (k : ℝ) := lt_trans hratio_gt hcant
    have hmul := mul_lt_mul_of_pos_right hcomb hkpos
    have hL : ((d : ℝ) / (k : ℝ) - 1) * (k : ℝ) = (d : ℝ) - (k : ℝ) := by field_simp [hkpos.ne']
    have hR : (1 / Real.sqrt (k : ℝ)) * (k : ℝ) = Real.sqrt (k : ℝ) := by
      rw [one_div_mul_eq_div, div_eq_iff hsqk.ne', Real.mul_self_sqrt hkpos.le]
    rw [hL, hR] at hmul
    linarith
  · -- Part 3: MVEE Radius vs. Cantelli ⇒ `r_s < r_g` unconditionally
    intro c_s r_s hcs hrs hunit_s hsg
    -- `(c_g / r_g)² < 1 / √k ≤ (c_s / r_s) * (c_g / r_g)` ⇒ `c_g / r_g < c_s / r_s` ⇒ `r_s < r_g`!
    have hcg_rg_lt : c_g / r_g < c_s / r_s := by
      have hsq : (c_g / r_g) ^ 2 < (c_s / r_s) * (c_g / r_g) := by
        rw [div_pow]; exact lt_of_lt_of_le hcant hsg
      have hpos : 0 < c_g / r_g := div_pos hcg hrg
      nlinarith only [hsq, hpos]
    have hsq_lt : (c_g / r_g) ^ 2 < (c_s / r_s) ^ 2 := by
      have hnn : 0 ≤ c_g / r_g := (div_pos hcg hrg).le
      have hnn2 : 0 ≤ c_s / r_s := (div_pos hcs hrs).le
      nlinarith only [hcg_rg_lt, hnn, hnn2]
    rw [div_pow, div_pow, div_lt_div_iff₀ (sq_pos_of_pos hrg) (sq_pos_of_pos hrs)] at hsq_lt
    -- `c_g² r_s² < c_s² r_g²` with `c_g² = 1 - r_g²` and `c_s² = 1 - r_s²` ⇒ `r_s² < r_g²`!
    have hr2_lt : r_s ^ 2 < r_g ^ 2 := by
      have h1 : (1 - r_g ^ 2) * r_s ^ 2 < (1 - r_s ^ 2) * r_g ^ 2 := by
        have hcg2 : c_g ^ 2 = 1 - r_g ^ 2 := by linarith
        have hcs2 : c_s ^ 2 = 1 - r_s ^ 2 := by linarith
        rwa [hcg2, hcs2] at hsq_lt
      linarith
    nlinarith only [hr2_lt, hrs, hrg]

/-! ## Section 5. [WALL 5] Frobenius Sign-Rank Real Wall — OpenAI Act II `ε < 1/3` Obstruction
  (`BRIDGE_REPORT.md` Part C) -/

/-- Squared Frobenius norm `‖A‖_F² = ∑_{i, j} A_{ij}²`. -/
def frobSq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, A i j ^ 2

/-- Frobenius norm `‖A‖_F = √(∑_{i, j} A_{ij}²)`. -/
noncomputable def frobNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  Real.sqrt (frobSq A)

/-- Upper-triangular `4 × 4` `±1` matrix `Y₄`: `+1` on and above diagonal (`i ≤ j`), `-1` below. -/
def triSignMat4 : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => if i ≤ j then 1 else -1

/-- Exact rank-2 real sign-matching matrix `Z_{ij} = j - i + 1/2` (`eraser2` Part C). -/
noncomputable def triSignRank2Witness : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => (j : ℝ) - (i : ℝ) + 1 / 2

/-- Real matrix rank `≤ 2` witnessed by an explicit sum of two outer products. -/
def HasRankLeTwo {m n : ℕ} (Z : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∃ (u1 u2 : Fin m → ℝ) (v1 v2 : Fin n → ℝ), ∀ i j, Z i j = u1 i * v1 j + u2 i * v2 j

/-- Strict entrywise sign agreement `∀ i j, Y_{ij} * Z_{ij} > 0`. -/
def MatchesSigns {m n : ℕ} (Y Z : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ i j, 0 < Y i j * Z i j

/-- OpenAI Act II real-Frobenius spectral weight `θ(ε) = 1 - log_2(1 + 3ε)` (`BRIDGE_REPORT.md` §1). -/
noncomputable def atgTheta (ε : ℝ) : ℝ := 1 - Real.logb 2 (1 + 3 * ε)

/-- **Wall 5A [WALL 5]:** `Y₄` has exact squared Frobenius norm `16` and full real rank `4`
(`det Y₄ = 8 ≠ 0`). -/
theorem wall5_tri4_frob_and_det :
    frobSq triSignMat4 = 16 ∧ frobNorm triSignMat4 = 4 ∧ triSignMat4.det = 8 := by
  have hf : frobSq triSignMat4 = 16 := by
    simp [frobSq, triSignMat4]
    norm_num
  have hfn : frobNorm triSignMat4 = 4 := by
    dsimp [frobNorm]; rw [hf, show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hdet : triSignMat4.det = 8 := by
    rw [Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_four, Matrix.det_fin_three, triSignMat4, Matrix.submatrix, Fin.succAbove]
    norm_num
  exact ⟨hf, hfn, hdet⟩

/-- **Wall 5B [WALL 5]:** `Y₄` has exact sign-rank `≤ 2` via `Z_{ij} = j - i + 1/2`, yet EVERY
scalar multiple `α • Z` incurs relative squared Frobenius error `≥ 5 / 16` (`ε ≥ √5 / 4 > 1/3`). -/
theorem wall5_tri4_sign_rank_le_two_and_witness_error :
    HasRankLeTwo triSignRank2Witness ∧
    MatchesSigns triSignMat4 triSignRank2Witness ∧
    ∀ α : ℝ, (5 / 16 : ℝ) ≤ frobSq (triSignMat4 - α • triSignRank2Witness) / frobSq triSignMat4 := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun _ => 1, fun i => -(i : ℝ), fun j => (j : ℝ) + 1 / 2, fun _ => 1, fun i j => ?_⟩
    dsimp [triSignRank2Witness]; ring
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [triSignMat4, triSignRank2Witness] <;> norm_num
  · intro α
    rw [wall5_tri4_frob_and_det.1]
    have hexp : frobSq (triSignMat4 - α • triSignRank2Witness) = 44 * (α - 1 / 2) ^ 2 + 5 := by
      simp [frobSq, triSignMat4, triSignRank2Witness, Fin.sum_univ_four]
      ring
    rw [hexp]
    have hge5 : (5 : ℝ) ≤ 44 * (α - 1 / 2) ^ 2 + 5 := by nlinarith [sq_nonneg (α - 1 / 2)]
    linarith

/-- **Wall 5C (Exact Rational `LDLᵀ` Sum-of-Squares Lower Bound) [WALL 5]:**
For EVERY `w : Fin 4 → ℝ`, `‖Y₄ w‖₂² ≥ ‖w‖₂²` (proved by an explicit 4-square rational Cholesky
decomposition of `Y₄ᵀ Y₄ - I₄`). -/
theorem wall5_tri4_gram_ge_identity (w : Fin 4 → ℝ) :
    ∑ j : Fin 4, w j ^ 2 ≤ ∑ i : Fin 4, (triSignMat4 *ᵥ w) i ^ 2 := by
  have hdiff :
      (∑ i : Fin 4, (triSignMat4 *ᵥ w) i ^ 2) - (∑ j : Fin 4, w j ^ 2) =
        3 * (w 0 + 2 / 3 * w 1 - 2 / 3 * w 3) ^ 2 +
        (5 / 3) * (w 1 + 6 / 5 * w 2 + 4 / 5 * w 3) ^ 2 +
        (3 / 5) * (w 2 + 2 / 3 * w 3) ^ 2 +
        (1 / 3) * w 3 ^ 2 := by
    simp [Matrix.mulVec, dotProduct, triSignMat4, Fin.sum_univ_four]
    ring
  have hnn : 0 ≤ 3 * (w 0 + 2 / 3 * w 1 - 2 / 3 * w 3) ^ 2 +
      (5 / 3) * (w 1 + 6 / 5 * w 2 + 4 / 5 * w 3) ^ 2 +
      (3 / 5) * (w 2 + 2 / 3 * w 3) ^ 2 +
      (1 / 3) * w 3 ^ 2 := by positivity
  linarith

/-- Elementary Bessel inequality for any `4 × 4` matrix `A` and any two orthonormal vectors `w₁, w₂`:
`‖A w₁‖₂² + ‖A w₂‖₂² ≤ ‖A‖_F²`. -/
theorem wall5_bessel_frob_lower_bound (A : Matrix (Fin 4) (Fin 4) ℝ)
    (w1 w2 : Fin 4 → ℝ) (h1 : dotR w1 w1 = 1) (h2 : dotR w2 w2 = 1) (h12 : dotR w1 w2 = 0) :
    (∑ i : Fin 4, (A *ᵥ w1) i ^ 2) + (∑ i : Fin 4, (A *ᵥ w2) i ^ 2) ≤ frobSq A := by
  have hrow : ∀ i : Fin 4,
      (A *ᵥ w1) i ^ 2 + (A *ᵥ w2) i ^ 2 ≤ ∑ j : Fin 4, A i j ^ 2 := by
    intro i
    let a : Fin 4 → ℝ := fun j => A i j
    have ha1 : (A *ᵥ w1) i = dotR a w1 := rfl
    have ha2 : (A *ᵥ w2) i = dotR a w2 := rfl
    rw [ha1, ha2]
    have hnn : 0 ≤ ∑ j : Fin 4, (a j - dotR a w1 * w1 j - dotR a w2 * w2 j) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ j : Fin 4, (a j - dotR a w1 * w1 j - dotR a w2 * w2 j) ^ 2 =
        (∑ j : Fin 4, a j ^ 2) - 2 * dotR a w1 * dotR a w1 - 2 * dotR a w2 * dotR a w2 +
        dotR a w1 ^ 2 * dotR w1 w1 + dotR a w2 ^ 2 * dotR w2 w2 +
        2 * dotR a w1 * dotR a w2 * dotR w1 w2 := by
      have hpt : ∀ j : Fin 4, (a j - dotR a w1 * w1 j - dotR a w2 * w2 j) ^ 2 =
          a j ^ 2 - (2 * dotR a w1) * (a j * w1 j) - (2 * dotR a w2) * (a j * w2 j) +
          dotR a w1 ^ 2 * (w1 j * w1 j) + dotR a w2 ^ 2 * (w2 j * w2 j) +
          (2 * dotR a w1 * dotR a w2) * (w1 j * w2 j) := fun _ => by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change _ = (∑ j : Fin 4, a j ^ 2) - 2 * dotR a w1 * dotR a w1 - 2 * dotR a w2 * dotR a w2 +
        dotR a w1 ^ 2 * dotR w1 w1 + dotR a w2 ^ 2 * dotR w2 w2 +
        2 * dotR a w1 * dotR a w2 * dotR w1 w2
      dsimp [dotR]
    rw [hexp, h1, h2, h12] at hnn
    linarith
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => hrow i

/-- Every pair of vectors `v₁, v₂ ∈ ℝ⁴` admits two orthonormal vectors `w₁, w₂ ∈ ℝ⁴` orthogonal to
both `v₁` and `v₂`. -/
theorem wall5_exists_two_orthonormal_perp (v1 v2 : Fin 4 → ℝ) :
    ∃ w1 w2 : Fin 4 → ℝ,
      dotR w1 w1 = 1 ∧ dotR w2 w2 = 1 ∧ dotR w1 w2 = 0 ∧
      dotR v1 w1 = 0 ∧ dotR v2 w1 = 0 ∧ dotR v1 w2 = 0 ∧ dotR v2 w2 = 0 := by
  let L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun w => ![dotR v1 w, dotR v2 w]
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp [dotR, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        ext i; fin_cases i <;> simp [dotR, Finset.mul_sum, mul_left_comm] }
  have hker_dim : 2 ≤ Module.finrank ℝ (LinearMap.ker L) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker L
    have hdom : Module.finrank ℝ (Fin 4 → ℝ) = 4 := by simp
    have hrg : Module.finrank ℝ (LinearMap.range L) ≤ 2 := by
      have h1 := Submodule.finrank_le (LinearMap.range L)
      simpa using h1
    omega
  -- Extract two linearly independent vectors `x1, x2 ∈ ker L` via a basis of `ker L`
  let b := Module.finBasis ℝ (LinearMap.ker L)
  let e0 : Fin (Module.finrank ℝ (LinearMap.ker L)) := ⟨0, by omega⟩
  let e1 : Fin (Module.finrank ℝ (LinearMap.ker L)) := ⟨1, by omega⟩
  have he01 : e0 ≠ e1 := by intro h; have := congrArg Fin.val h; dsimp [e0, e1] at this; omega
  let x1 : Fin 4 → ℝ := (b e0).1
  let x2 : Fin 4 → ℝ := (b e1).1
  have hx1_ker : dotR v1 x1 = 0 ∧ dotR v2 x1 = 0 := by
    have h : L x1 = 0 := LinearMap.mem_ker.1 (b e0).2
    constructor
    · have h0 := congrFun h 0; simpa [L] using h0
    · have h1 := congrFun h 1; simpa [L] using h1
  have hx2_ker : dotR v1 x2 = 0 ∧ dotR v2 x2 = 0 := by
    have h : L x2 = 0 := LinearMap.mem_ker.1 (b e1).2
    constructor
    · have h0 := congrFun h 0; simpa [L] using h0
    · have h1 := congrFun h 1; simpa [L] using h1
  have hdot_pos : ∀ z : Fin 4 → ℝ, z ≠ 0 → 0 < dotR z z := by
    intro z hz
    have hex : ∃ j : Fin 4, z j ≠ 0 := by
      by_contra h; push Not at h; exact hz (funext h)
    obtain ⟨j, hj⟩ := hex
    exact Finset.sum_pos' (fun k _ => mul_self_nonneg (z k)) ⟨j, Finset.mem_univ _, mul_self_pos.2 hj⟩
  have hx1_ne : x1 ≠ 0 := by
    intro h0
    have hb0 : b e0 = 0 := Subtype.ext h0
    exact b.ne_zero e0 hb0
  have hn1_pos : 0 < Real.sqrt (dotR x1 x1) := Real.sqrt_pos.2 (hdot_pos x1 hx1_ne)
  let w1 : Fin 4 → ℝ := (1 / Real.sqrt (dotR x1 x1)) • x1
  have hw1_unit : dotR w1 w1 = 1 := by
    have hrew : dotR w1 w1 = (1 / Real.sqrt (dotR x1 x1)) ^ 2 * dotR x1 x1 := by
      dsimp [dotR, w1]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hrew, div_pow, one_pow, Real.sq_sqrt (hdot_pos x1 hx1_ne).le]
    field_simp [(hdot_pos x1 hx1_ne).ne']
  let y2 : Fin 4 → ℝ := x2 - (dotR x2 w1) • w1
  have hy2_ne : y2 ≠ 0 := by
    intro hy0
    have hx2_eq : x2 = (dotR x2 w1 * (1 / Real.sqrt (dotR x1 x1))) • x1 := by
      calc x2 = (dotR x2 w1) • w1 := sub_eq_zero.1 hy0
        _ = (dotR x2 w1 * (1 / Real.sqrt (dotR x1 x1))) • x1 := by dsimp [w1]; rw [smul_smul]
    -- Contradicts linear independence of `b e0` and `b e1`
    set c : ℝ := dotR x2 w1 * (1 / Real.sqrt (dotR x1 x1))
    have hsub_ker : b e1 - c • b e0 = 0 := by
      apply Subtype.ext
      change x2 - c • x1 = 0
      rw [hx2_eq, sub_self]
    have hrepr := congrArg (fun z => (b.repr z) e1) hsub_ker
    simp only [map_sub, map_smul, map_zero, Finsupp.coe_sub, Finsupp.coe_smul, Finsupp.coe_zero,
      Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, b.repr_self,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne he01.symm, mul_zero, sub_zero] at hrepr
    exact one_ne_zero hrepr
  have hn2_pos : 0 < Real.sqrt (dotR y2 y2) := Real.sqrt_pos.2 (hdot_pos y2 hy2_ne)
  let w2 : Fin 4 → ℝ := (1 / Real.sqrt (dotR y2 y2)) • y2
  have hw2_unit : dotR w2 w2 = 1 := by
    have hrew : dotR w2 w2 = (1 / Real.sqrt (dotR y2 y2)) ^ 2 * dotR y2 y2 := by
      dsimp [dotR, w2]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hrew, div_pow, one_pow, Real.sq_sqrt (hdot_pos y2 hy2_ne).le]
    field_simp [(hdot_pos y2 hy2_ne).ne']
  have hy2_orth : dotR w1 y2 = 0 := by
    have hrew : dotR w1 y2 = dotR x2 w1 - dotR x2 w1 * dotR w1 w1 := by
      change ∑ j : Fin 4, w1 j * (x2 j - dotR x2 w1 * w1 j) =
        (∑ j : Fin 4, x2 j * w1 j) - dotR x2 w1 * ∑ j : Fin 4, w1 j * w1 j
      have hpt : ∀ j : Fin 4, w1 j * (x2 j - dotR x2 w1 * w1 j) =
          x2 j * w1 j - dotR x2 w1 * (w1 j * w1 j) := fun _ => by ring
      simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hrew, hw1_unit]; ring
  have hw12_orth : dotR w1 w2 = 0 := by
    have hrew : dotR w1 w2 = (1 / Real.sqrt (dotR y2 y2)) * dotR w1 y2 := by
      dsimp [dotR, w2]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hrew, hy2_orth, mul_zero]
  have hscale_orth : ∀ (v u : Fin 4 → ℝ) (c : ℝ), dotR v u = 0 → dotR v (c • u) = 0 := by
    intro v u c h0
    have hrew : dotR v (c • u) = c * dotR v u := by
      dsimp [dotR]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hrew, h0, mul_zero]
  have hsub_orth : ∀ (v u1 u2 : Fin 4 → ℝ), dotR v u1 = 0 → dotR v u2 = 0 → dotR v (u1 - u2) = 0 := by
    intro v u1 u2 h1 h2
    have hrew : dotR v (u1 - u2) = dotR v u1 - dotR v u2 := by
      simp only [dotR, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [hrew, h1, h2, sub_self]
  have hv1w1 : dotR v1 w1 = 0 := hscale_orth v1 x1 _ hx1_ker.1
  have hv2w1 : dotR v2 w1 = 0 := hscale_orth v2 x1 _ hx1_ker.2
  have hv1w2 : dotR v1 w2 = 0 := hscale_orth v1 y2 _ (hsub_orth v1 x2 _ hx2_ker.1 (hscale_orth v1 w1 _ hv1w1))
  have hv2w2 : dotR v2 w2 = 0 := hscale_orth v2 y2 _ (hsub_orth v2 x2 _ hx2_ker.2 (hscale_orth v2 w1 _ hv2w1))
  exact ⟨w1, w2, hw1_unit, hw2_unit, hw12_orth, hv1w1, hv2w1, hv1w2, hv2w2⟩

/-- **Wall 5D (UNIVERSAL Frobenius Sign-Rank Real Wall — OpenAI Act II `ε < 1/3` Obstruction) [WALL 5]:**
Even though `Y₄` has **exact sign-rank `≤ 2`** (`wall5_tri4_sign_rank_le_two_and_witness_error`),
for **EVERY** real `4 × 4` matrix `Z` of rank `≤ 2` (`HasRankLeTwo Z`):
1. `‖Y₄ - Z‖_F² ≥ 2` and `‖Y₄ - Z‖_F / ‖Y₄‖_F ≥ √(1/8) > 1/3`, AND
2. OpenAI Act II's real-Frobenius spectral weight is **strictly negative (completely vacuous)**:
   `atgTheta (‖Y₄ - Z‖_F / ‖Y₄‖_F) = 1 - log_2(1 + 3ε) < 0`!
This guards the rim against applying OpenAI Act II's real-Frobenius rigidity directly to
`signRank` / `THR` circuits. -/
theorem wall5_frobenius_sign_rank_real_wall (Z : Matrix (Fin 4) (Fin 4) ℝ) (hZ : HasRankLeTwo Z) :
    let ε := frobNorm (triSignMat4 - Z) / frobNorm triSignMat4
    (2 : ℝ) ≤ frobSq (triSignMat4 - Z) ∧ (1 / 3 : ℝ) < ε ∧ atgTheta ε < 0 := by
  intro ε
  obtain ⟨u1, u2, v1, v2, hZeq⟩ := hZ
  obtain ⟨w1, w2, hw1, hw2, hw12, hv1w1, hv2w1, hv1w2, hv2w2⟩ :=
    wall5_exists_two_orthonormal_perp v1 v2
  have hZw1 : Z *ᵥ w1 = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, hZeq]
    have hpt : ∀ j : Fin 4, (u1 i * v1 j + u2 i * v2 j) * w1 j =
        u1 i * (v1 j * w1 j) + u2 i * (v2 j * w1 j) := fun _ => by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    change u1 i * dotR v1 w1 + u2 i * dotR v2 w1 = 0
    rw [hv1w1, hv2w1]; ring
  have hZw2 : Z *ᵥ w2 = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, hZeq]
    have hpt : ∀ j : Fin 4, (u1 i * v1 j + u2 i * v2 j) * w2 j =
        u1 i * (v1 j * w2 j) + u2 i * (v2 j * w2 j) := fun _ => by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    change u1 i * dotR v1 w2 + u2 i * dotR v2 w2 = 0
    rw [hv1w2, hv2w2]; ring
  have hsub1 : (triSignMat4 - Z) *ᵥ w1 = triSignMat4 *ᵥ w1 := by
    rw [Matrix.sub_mulVec, hZw1, sub_zero]
  have hsub2 : (triSignMat4 - Z) *ᵥ w2 = triSignMat4 *ᵥ w2 := by
    rw [Matrix.sub_mulVec, hZw2, sub_zero]
  have hbes := wall5_bessel_frob_lower_bound (triSignMat4 - Z) w1 w2 hw1 hw2 hw12
  rw [hsub1, hsub2] at hbes
  have hg1 := wall5_tri4_gram_ge_identity w1
  have hg2 := wall5_tri4_gram_ge_identity w2
  have hsum_w1 : ∑ j : Fin 4, w1 j ^ 2 = 1 := by
    simpa [dotR, sq] using hw1
  have hsum_w2 : ∑ j : Fin 4, w2 j ^ 2 = 1 := by
    simpa [dotR, sq] using hw2
  have hfrob_ge2 : (2 : ℝ) ≤ frobSq (triSignMat4 - Z) := by linarith
  have hε_gt : (1 / 3 : ℝ) < ε := by
    dsimp [ε, frobNorm]
    rw [wall5_tri4_frob_and_det.1, show Real.sqrt 16 = 4 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hsq : (4 / 3 : ℝ) ^ 2 < frobSq (triSignMat4 - Z) := by linarith
    have hsqrt : (4 / 3 : ℝ) < Real.sqrt (frobSq (triSignMat4 - Z)) := by
      calc (4 / 3 : ℝ) = Real.sqrt ((4 / 3) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt (frobSq (triSignMat4 - Z)) := Real.sqrt_lt_sqrt (by norm_num) hsq
    linarith
  have hθ_neg : atgTheta ε < 0 := by
    dsimp [atgTheta]
    have hgt2 : (2 : ℝ) < 1 + 3 * ε := by linarith
    have hlog_gt1 : (1 : ℝ) < Real.logb 2 (1 + 3 * ε) := by
      calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
        _ < Real.logb 2 (1 + 3 * ε) := Real.logb_lt_logb (by norm_num) (by norm_num) hgt2
    linarith
  exact ⟨hfrob_ge2, hε_gt, hθ_neg⟩

end RhoFloor.Frontier.Track4
