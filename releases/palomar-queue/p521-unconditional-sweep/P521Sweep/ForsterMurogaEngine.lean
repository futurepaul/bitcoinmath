module

public import Mathlib
public import P521Sweep.Defs
public import P521Sweep.WeilCharSumEngine

/-!
# Forster (2002) Sign-Rank, Paturi–Simon (1986) `UPP`, Odd-Harmonic Nuclear-Norm Staircase,
  and Hadamard–Muroga–Toda–Takasu Integer-Weight Rounding Engine

Pure-Mathlib4 standalone engine providing:
1. Forster's exact sign-rank theorem and weighted partial-to-total sign-rank floor
   (`weighted_partial_to_total_signRank_lower`).
2. Paturi–Simon unbounded-error communication floor (`upp_ge_log_signRank`).
3. Discrete `ZMod` Fourier transform (`zmodFourier`, `zmod_parseval_L2`, `zmodNormFourier`,
   `zmod_fourier_inversion`) and exact `|sin θ|` Fourier series (`abs_sin_fourier_trunc_le`).
4. Sharp odd-harmonic trigonometric nuclear-norm staircase (`stairConst`,
   `weighted_partial_thrOfLTF_weightSum_floor`).
5. Hadamard determinant inequality, LP vertex extraction, and Muroga–Toda–Takasu integer-weight
   rounding for completely unrestricted depth-2 `THR_s ∘ THR` (`RealThrOfLTF`,
   `murogaWeightBound`, `succ_le_of_murogaWeightBound_gt`,
   `realThrOfLTF_gates_lower_of_weightSum_lower`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

namespace P521Sweep

open scoped BigOperators Matrix Polynomial
open Finset Polynomial
open P521Sweep.WeilCharSumEngine

/-! ### Internal Spectral & Bipartite Threshold Structures (used by Forster–Muroga Engine) -/

/-- Elementary spectral operator-norm upper bound `‖M‖_{2 → 2} ≤ B` with `0 ≤ B`. -/
def HasOpNormLe {X Y : Type*} [Fintype X] [Fintype Y] (M : Matrix X Y ℝ) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ v : Y → ℝ, ∑ x : X, (∑ y : Y, M x y * v y) ^ 2 ≤ B ^ 2 * ∑ y : Y, v y ^ 2

/-- Unnormalized discrete Fourier transform on `ZMod p`. -/
noncomputable def zmodFourier {p : ℕ} [NeZero p] (g : ZMod p → ℂ) (ξ : ZMod p) : ℂ :=
  ∑ x : ZMod p, g x * (ZMod.stdAddChar (ξ * x) : ℂ)

/-- An arbitrary unbounded-weight separable linear threshold gate on `X × Y`. -/
structure SeparableLTF (X Y : Type*) where
  a : X → ℝ
  b : Y → ℝ
  θ : ℝ

namespace SeparableLTF

noncomputable def eval {X Y : Type*} (g : SeparableLTF X Y) (x : X) (y : Y) : Bool :=
  letI := Classical.propDecidable
  decide (g.θ ≤ g.a x + g.b y)

end SeparableLTF

/-- A depth-2 `THR_W ∘ RealLTF` circuit: integer-weighted threshold of `s` separable `LTF` gates. -/
structure ThrOfLTF (s : ℕ) (X Y : Type*) where
  gates : Fin s → SeparableLTF X Y
  weights : Fin s → ℤ
  threshold : ℤ

namespace ThrOfLTF

noncomputable def eval {s : ℕ} {X Y : Type*} (C : ThrOfLTF s X Y) (x : X) (y : Y) : Bool :=
  decide (C.threshold ≤ ∑ i : Fin s, if (C.gates i).eval x y then C.weights i else 0)

def weightSum {s : ℕ} {X Y : Type*} (C : ThrOfLTF s X Y) : ℕ :=
  ∑ i : Fin s, (C.weights i).natAbs

end ThrOfLTF

/-- A depth-2 `MAJ_s ∘ RealLTF` circuit: unit-weight threshold (`weightSum = s`) of `s` separable `LTF` gates. -/
structure MajOfLTF (s : ℕ) (X Y : Type*) where
  gates : Fin s → SeparableLTF X Y
  threshold : ℤ

namespace MajOfLTF

noncomputable def eval {s : ℕ} {X Y : Type*} (C : MajOfLTF s X Y) (x : X) (y : Y) : Bool :=
  decide (C.threshold ≤ ∑ i : Fin s, if (C.gates i).eval x y then (1 : ℤ) else 0)

end MajOfLTF

/-- Completely unrestricted bipartite depth-2 `THR_s ∘ THR` (`RealThrOfLTF`). -/
structure RealThrOfLTF (s : ℕ) (X Y : Type*) where
  gates : Fin s → SeparableLTF X Y
  top : RealLTF s

noncomputable def RealThrOfLTF.eval {s : ℕ} {X Y : Type*} (C : RealThrOfLTF s X Y) (x : X) (y : Y) : Bool :=
  C.top.eval (fun j => (C.gates j).eval x y)


/-- A real matrix whose every entry lies in `{-1, +1}`. -/
def IsSignMatrix {X Y : Type*} (M : Matrix X Y ℝ) : Prop :=
  ∀ x y, M x y = 1 ∨ M x y = -1

theorem IsSignMatrix.sq_eq_one {X Y : Type*} {M : Matrix X Y ℝ} (hM : IsSignMatrix M)
    (x : X) (y : Y) : M x y ^ 2 = 1 := by
  rcases hM x y with h | h <;> simp [h]

theorem IsSignMatrix.abs_eq_one {X Y : Type*} {M : Matrix X Y ℝ} (hM : IsSignMatrix M)
    (x : X) (y : Y) : |M x y| = 1 := by
  rcases hM x y with h | h <;> simp [h]

theorem isSignMatrix_boolSignMatrix {X Y : Type*} (f : X → Y → Bool) :
    IsSignMatrix (boolSignMatrix f) := by
  intro x y
  unfold boolSignMatrix boolSign
  cases h : f x y <;> simp [h]

/-- Orthogonal-column criterion: if `Mᵀ * M = c • I` with `0 ≤ c`, then `HasOpNormLe M √c`. -/
theorem hasOpNormLe_of_transpose_mul {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (M : Matrix X Y ℝ) (c : ℝ) (hc : 0 ≤ c)
    (horth : ∀ y₁ y₂ : Y, ∑ x : X, M x y₁ * M x y₂ = if y₁ = y₂ then c else 0) :
    HasOpNormLe M (Real.sqrt c) := by
  refine ⟨Real.sqrt_nonneg c, fun v => ?_⟩
  rw [Real.sq_sqrt hc]
  have hcalc : (∑ x : X, (∑ y : Y, M x y * v y) ^ 2) = c * ∑ y : Y, v y ^ 2 := by
    calc (∑ x : X, (∑ y : Y, M x y * v y) ^ 2)
        = ∑ x : X, (∑ y₁ : Y, M x y₁ * v y₁) * (∑ y₂ : Y, M x y₂ * v y₂) := by
            simp_rw [sq]
      _ = ∑ x : X, ∑ y₁ : Y, ∑ y₂ : Y, v y₁ * v y₂ * (M x y₁ * M x y₂) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun y₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y₂ _ => by ring
      _ = ∑ y₁ : Y, ∑ y₂ : Y, v y₁ * v y₂ * ∑ x : X, M x y₁ * M x y₂ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y₂ _ => ?_
            rw [← Finset.mul_sum]
      _ = ∑ y₁ : Y, ∑ y₂ : Y, if y₁ = y₂ then c * v y₁ ^ 2 else 0 := by
            refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
            rw [horth y₁ y₂]
            split_ifs with h
            · subst h; ring
            · simp
      _ = ∑ y₁ : Y, c * v y₁ ^ 2 := by
            refine Finset.sum_congr rfl fun y₁ _ => ?_
            simp
      _ = c * ∑ y : Y, v y ^ 2 := by rw [← Finset.mul_sum]
  exact hcalc.le

/-- Operator norm is preserved under reindexing rows and columns by bijections. -/
theorem hasOpNormLe_submatrix_equiv {X Y X' Y' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
    {M : Matrix X Y ℝ} {B : ℝ} (hB : HasOpNormLe M B) (eX : X' ≃ X) (eY : Y' ≃ Y) :
    HasOpNormLe (M.submatrix eX eY) B := by
  refine ⟨hB.1, fun v => ?_⟩
  have h1 : (∑ x' : X', (∑ y' : Y', M (eX x') (eY y') * v y') ^ 2) =
      ∑ x : X, (∑ y : Y, M x y * v (eY.symm y)) ^ 2 := by
    rw [← eX.sum_comp]
    refine Finset.sum_congr rfl fun x' _ => ?_
    congr 1
    rw [← eY.sum_comp]
    refine Finset.sum_congr rfl fun y' _ => by simp
  have h2 : (∑ y' : Y', v y' ^ 2) = ∑ y : Y, v (eY.symm y) ^ 2 := by
    rw [← eY.sum_comp]
    refine Finset.sum_congr rfl fun y' _ => by simp
  change (∑ x' : X', (∑ y' : Y', M (eX x') (eY y') * v y') ^ 2) ≤ _
  rw [h1, h2]
  exact hB.2 (fun y => v (eY.symm y))

/-- Bilinear Cauchy–Schwarz consequence of `HasOpNormLe M B`. -/
theorem bilinear_abs_le_of_hasOpNormLe {X Y : Type*} [Fintype X] [Fintype Y]
    {M : Matrix X Y ℝ} {B : ℝ} (hB : HasOpNormLe M B) (u : X → ℝ) (v : Y → ℝ) :
    |∑ x : X, ∑ y : Y, M x y * u x * v y| ≤
      B * Real.sqrt (∑ x : X, u x ^ 2) * Real.sqrt (∑ y : Y, v y ^ 2) := by
  have hsum_eq : (∑ x : X, ∑ y : Y, M x y * u x * v y) =
      ∑ x : X, u x * (∑ y : Y, M x y * v y) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hsum_eq]
  have hu : 0 ≤ ∑ x : X, u x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv : 0 ≤ ∑ y : Y, v y ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hrhs_nn : 0 ≤ B * Real.sqrt (∑ x : X, u x ^ 2) * Real.sqrt (∑ y : Y, v y ^ 2) :=
    mul_nonneg (mul_nonneg hB.1 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  apply abs_le_of_sq_le_sq _ hrhs_nn
  calc (∑ x : X, u x * ∑ y : Y, M x y * v y) ^ 2
      ≤ (∑ x : X, u x ^ 2) * ∑ x : X, (∑ y : Y, M x y * v y) ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (fun x => ∑ y : Y, M x y * v y)
    _ ≤ (∑ x : X, u x ^ 2) * (B ^ 2 * ∑ y : Y, v y ^ 2) :=
        mul_le_mul_of_nonneg_left (hB.2 v) hu
    _ = (B * Real.sqrt (∑ x : X, u x ^ 2) * Real.sqrt (∑ y : Y, v y ^ 2)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hu, Real.sq_sqrt hv]
        ring

/-- Combinatorial rectangle discrepancy bound (Lindsey's lemma from `HasOpNormLe`). -/
theorem rect_sum_abs_le_of_hasOpNormLe {X Y : Type*} [Fintype X] [Fintype Y]
    {M : Matrix X Y ℝ} {B : ℝ} (hB : HasOpNormLe M B) (A : Finset X) (C : Finset Y) :
    |∑ x ∈ A, ∑ y ∈ C, M x y| ≤ B * Real.sqrt ((A.card : ℝ) * (C.card : ℝ)) := by
  classical
  let u : X → ℝ := fun x => if x ∈ A then 1 else 0
  let v : Y → ℝ := fun y => if y ∈ C then 1 else 0
  have hsum : (∑ x : X, ∑ y : Y, M x y * u x * v y) = ∑ x ∈ A, ∑ y ∈ C, M x y := by
    calc (∑ x : X, ∑ y : Y, M x y * u x * v y)
        = ∑ x : X, if x ∈ A then ∑ y : Y, if y ∈ C then M x y else 0 else 0 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases hx : x ∈ A
            · simp only [hx, ↓reduceIte, u, mul_one]
              refine Finset.sum_congr rfl fun y _ => ?_
              by_cases hy : y ∈ C <;> simp [v, hy]
            · simp [u, hx]
      _ = ∑ x ∈ A, ∑ y ∈ C, M x y := by
            simp
  have hu : (∑ x : X, u x ^ 2) = (A.card : ℝ) := by
    simp [u, apply_ite (fun z : ℝ => z ^ 2)]
  have hv : (∑ y : Y, v y ^ 2) = (C.card : ℝ) := by
    simp [v, apply_ite (fun z : ℝ => z ^ 2)]
  have h := bilinear_abs_le_of_hasOpNormLe hB u v
  rw [hsum, hu, hv, mul_assoc, ← Real.sqrt_mul (Nat.cast_nonneg _)] at h
  exact h

/-- A `d`-dimensional unit-bounded margin-`γ` realization for `M`. -/
def MarginRealizes {X Y : Type*} (d : ℕ) (M : Matrix X Y ℝ)
    (u : X → Fin d → ℝ) (v : Y → Fin d → ℝ) (γ : ℝ) : Prop :=
  (∀ x, ∑ i : Fin d, u x i ^ 2 ≤ 1) ∧
  (∀ y, ∑ i : Fin d, v y i ^ 2 ≤ 1) ∧
  ∀ x y, γ ≤ M x y * (∑ i : Fin d, u x i * v y i)

theorem exists_signRealizes_of_isSignMatrix {X Y : Type*} [Fintype X]
    {M : Matrix X Y ℝ} (hM : IsSignMatrix M) :
    ∃ (u : X → Fin (Fintype.card X) → ℝ) (v : Y → Fin (Fintype.card X) → ℝ),
      SignRealizes (Fintype.card X) M u v := by
  classical
  let e : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  refine ⟨fun x i => if i = e x then 1 else 0, fun y i => M (e.symm i) y, fun x y => ?_⟩
  have hsum : (∑ i : Fin (Fintype.card X), (if i = e x then (1 : ℝ) else 0) * M (e.symm i) y) =
      M x y := by
    simp [Finset.sum_ite_eq']
  rw [hsum, ← sq, hM.sq_eq_one]
  norm_num

theorem signRank_le_of_signRealizes {X Y : Type*} {d : ℕ} {M : Matrix X Y ℝ}
    {u : X → Fin d → ℝ} {v : Y → Fin d → ℝ} (h : SignRealizes d M u v) :
    signRank M ≤ d :=
  Nat.sInf_le ⟨u, v, h⟩

theorem signRank_exists_realization {X Y : Type*} [Fintype X]
    {M : Matrix X Y ℝ} (hM : IsSignMatrix M) :
    ∃ (u : X → Fin (signRank M) → ℝ) (v : Y → Fin (signRank M) → ℝ),
      SignRealizes (signRank M) M u v :=
  Nat.sInf_mem (s := {d : ℕ | ∃ u v, SignRealizes d M u v})
    ⟨Fintype.card X, exists_signRealizes_of_isSignMatrix hM⟩

theorem signRealizes_submatrix_equiv {X Y X' Y' : Type*} {d : ℕ} {M : Matrix X Y ℝ}
    {u : X → Fin d → ℝ} {v : Y → Fin d → ℝ} (eX : X' ≃ X) (eY : Y' ≃ Y) :
    SignRealizes d (M.submatrix eX eY) (u ∘ eX) (v ∘ eY) ↔ SignRealizes d M u v := by
  constructor
  · intro h x y
    simpa [Matrix.submatrix_apply] using h (eX.symm x) (eY.symm y)
  · intro h x' y'
    exact h (eX x') (eY y')

theorem signRank_submatrix_equiv {X Y X' Y' : Type*} (M : Matrix X Y ℝ)
    (eX : X' ≃ X) (eY : Y' ≃ Y) :
    signRank (M.submatrix eX eY) = signRank M := by
  unfold signRank
  congr 1
  ext d
  constructor
  · rintro ⟨u, v, h⟩
    refine ⟨u ∘ eX.symm, v ∘ eY.symm, fun x y => ?_⟩
    simpa [Matrix.submatrix_apply] using h (eX.symm x) (eY.symm y)
  · rintro ⟨u, v, h⟩
    exact ⟨u ∘ eX, v ∘ eY, fun x' y' => h (eX x') (eY y')⟩

/-- Helper: Cauchy–Schwarz on sums of products of square roots. -/
private theorem sum_sqrt_mul_sqrt_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    ∑ i ∈ s, Real.sqrt (a i) * Real.sqrt (b i) ≤
      Real.sqrt (∑ i ∈ s, a i) * Real.sqrt (∑ i ∈ s, b i) := by
  have hnn : 0 ≤ Real.sqrt (∑ i ∈ s, a i) * Real.sqrt (∑ i ∈ s, b i) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsq : (∑ i ∈ s, Real.sqrt (a i) * Real.sqrt (b i)) ^ 2 ≤
      (Real.sqrt (∑ i ∈ s, a i) * Real.sqrt (∑ i ∈ s, b i)) ^ 2 := by
    calc (∑ i ∈ s, Real.sqrt (a i) * Real.sqrt (b i)) ^ 2
        ≤ (∑ i ∈ s, (Real.sqrt (a i)) ^ 2) * (∑ i ∈ s, (Real.sqrt (b i)) ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (a i)) (fun i => Real.sqrt (b i))
      _ = (∑ i ∈ s, a i) * (∑ i ∈ s, b i) := by
          congr 1
          · exact Finset.sum_congr rfl fun i hi => Real.sq_sqrt (ha i hi)
          · exact Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hb i hi)
      _ = (Real.sqrt (∑ i ∈ s, a i) * Real.sqrt (∑ i ∈ s, b i)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg ha), Real.sq_sqrt (Finset.sum_nonneg hb)]
  exact le_of_sq_le_sq hsq hnn

/-- **Forster–Linial–Shraibman Margin Theorem:**
For any matrix `M` with spectral operator norm `≤ B`, any `d`-dimensional unit-bounded arrangement
achieving margin `γ` satisfies `γ · √(|X| · |Y|) ≤ B`. -/
theorem margin_le_opNorm_div_sqrt {X Y : Type*} [Fintype X] [Fintype Y] {d : ℕ}
    {M : Matrix X Y ℝ} {B γ : ℝ} {u : X → Fin d → ℝ} {v : Y → Fin d → ℝ}
    (hB : HasOpNormLe M B) (hM : MarginRealizes d M u v γ) :
    γ * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤ B := by
  by_cases hxy : Fintype.card X = 0 ∨ Fintype.card Y = 0
  · rcases hxy with h | h <;> simp [h, hB.1]
  · push Not at hxy
    have hXpos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hxy.1)
    have hYpos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hxy.2)
    have hXYpos : (0 : ℝ) < (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) := mul_pos hXpos hYpos
    have hsqrt_pos : 0 < Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) :=
      Real.sqrt_pos.mpr hXYpos
    have hlow : γ * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤
        ∑ x : X, ∑ y : Y, M x y * (∑ i : Fin d, u x i * v y i) := by
      calc γ * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))
          = ∑ _x : X, ∑ _y : Y, γ := by simp [Finset.sum_const]; ring
        _ ≤ ∑ x : X, ∑ y : Y, M x y * (∑ i : Fin d, u x i * v y i) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hM.2.2 x y
    have hswap : (∑ x : X, ∑ y : Y, M x y * (∑ i : Fin d, u x i * v y i)) =
        ∑ i : Fin d, ∑ x : X, ∑ y : Y, M x y * u x i * v y i := by
      have h1 : ∀ x : X, (∑ y : Y, M x y * ∑ i : Fin d, u x i * v y i) =
          ∑ i : Fin d, ∑ y : Y, M x y * u x i * v y i := fun x => by
        calc (∑ y : Y, M x y * ∑ i : Fin d, u x i * v y i)
            = ∑ y : Y, ∑ i : Fin d, M x y * u x i * v y i := by
                refine Finset.sum_congr rfl fun y _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => by ring
          _ = ∑ i : Fin d, ∑ y : Y, M x y * u x i * v y i := Finset.sum_comm
      simp_rw [h1]
      exact Finset.sum_comm
    have hup : (∑ i : Fin d, ∑ x : X, ∑ y : Y, M x y * u x i * v y i) ≤
        B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
      calc (∑ i : Fin d, ∑ x : X, ∑ y : Y, M x y * u x i * v y i)
          ≤ ∑ i : Fin d, B * Real.sqrt (∑ x : X, u x i ^ 2) * Real.sqrt (∑ y : Y, v y i ^ 2) := by
            refine Finset.sum_le_sum fun i _ => ?_
            exact (le_abs_self _).trans (bilinear_abs_le_of_hasOpNormLe hB (fun x => u x i) (fun y => v y i))
        _ = B * ∑ i : Fin d, Real.sqrt (∑ x : X, u x i ^ 2) * Real.sqrt (∑ y : Y, v y i ^ 2) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
        _ ≤ B * (Real.sqrt (∑ i : Fin d, ∑ x : X, u x i ^ 2) *
              Real.sqrt (∑ i : Fin d, ∑ y : Y, v y i ^ 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ hB.1
            exact sum_sqrt_mul_sqrt_le Finset.univ _ _
              (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
              (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        _ ≤ B * (Real.sqrt (Fintype.card X : ℝ) * Real.sqrt (Fintype.card Y : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ hB.1
            have hu : (∑ i : Fin d, ∑ x : X, u x i ^ 2) ≤ Fintype.card X := by
              rw [Finset.sum_comm]
              calc (∑ x : X, ∑ i : Fin d, u x i ^ 2) ≤ ∑ _x : X, (1 : ℝ) :=
                    Finset.sum_le_sum fun x _ => hM.1 x
                _ = Fintype.card X := by simp
            have hv : (∑ i : Fin d, ∑ y : Y, v y i ^ 2) ≤ Fintype.card Y := by
              rw [Finset.sum_comm]
              calc (∑ y : Y, ∑ i : Fin d, v y i ^ 2) ≤ ∑ _y : Y, (1 : ℝ) :=
                    Finset.sum_le_sum fun y _ => hM.2.1 y
                _ = Fintype.card Y := by simp
            exact mul_le_mul (Real.sqrt_le_sqrt hu) (Real.sqrt_le_sqrt hv)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
            rw [Real.sqrt_mul (Nat.cast_nonneg _)]
    have hcomb : γ * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤
        B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) :=
      hlow.trans (hswap ▸ hup)
    have hmul : (γ * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) *
          Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤
        B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
      rwa [mul_assoc, Real.mul_self_sqrt hXYpos.le]
    exact le_of_mul_le_mul_right hmul hsqrt_pos

/-! ### Dyadic Staircase Discrepancy & Exponential `THR_W ∘ LTF` / `MAJ_s ∘ LTF` Lower Bounds -/

namespace SeparableLTF

def comap {X Y X' Y' : Type*} (g : SeparableLTF X Y) (fX : X' → X) (fY : Y' → Y) :
    SeparableLTF X' Y' where
  a := g.a ∘ fX
  b := g.b ∘ fY
  θ := g.θ

@[simp] theorem eval_comap {X Y X' Y' : Type*} (g : SeparableLTF X Y)
    (fX : X' → X) (fY : Y' → Y) (x' : X') (y' : Y') :
    (g.comap fX fY).eval x' y' = g.eval (fX x') (fY y') := rfl

/-- Embed any concrete Boolean `evalLTF w θ` on `Fin (n + m) → Bool` as a
`SeparableLTF (Cube n) (Cube m)`. -/
def ofEvalLTF {n m : ℕ} (w : Fin (n + m) → ℤ) (θ : ℤ) : SeparableLTF (Cube n) (Cube m) where
  a x := ∑ i : Fin n, if x i then (w (Fin.castAdd m i) : ℝ) else 0
  b y := ∑ j : Fin m, if y j then (w (Fin.natAdd n j) : ℝ) else 0
  θ := (θ : ℝ)

theorem eval_ofEvalLTF {n m : ℕ} (w : Fin (n + m) → ℤ) (θ : ℤ) (x : Cube n) (y : Cube m) :
    (ofEvalLTF w θ).eval x y = evalLTF w θ (Fin.append x y) := by
  classical
  unfold eval ofEvalLTF evalLTF
  have hsum :
      (∑ i : Fin n, if x i then (w (Fin.castAdd m i) : ℝ) else 0) +
        (∑ j : Fin m, if y j then (w (Fin.natAdd n j) : ℝ) else 0) =
      ((∑ k : Fin (n + m), if Fin.append x y k then w k else 0 : ℤ) : ℝ) := by
    rw [Fin.sum_univ_add]
    push_cast
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [Fin.append_left]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp [Fin.append_right]
  rw [hsum]
  exact decide_eq_decide.mpr Int.cast_le

end SeparableLTF

namespace ThrOfLTF

def comap {s : ℕ} {X Y X' Y' : Type*} (C : ThrOfLTF s X Y) (fX : X' → X) (fY : Y' → Y) :
    ThrOfLTF s X' Y' where
  gates i := (C.gates i).comap fX fY
  weights := C.weights
  threshold := C.threshold

@[simp] theorem eval_comap {s : ℕ} {X Y X' Y' : Type*} (C : ThrOfLTF s X Y)
    (fX : X' → X) (fY : Y' → Y) (x' : X') (y' : Y') :
    (C.comap fX fY).eval x' y' = C.eval (fX x') (fY y') := rfl

@[simp] theorem weightSum_comap {s : ℕ} {X Y X' Y' : Type*} (C : ThrOfLTF s X Y)
    (fX : X' → X) (fY : Y' → Y) :
    (C.comap fX fY).weightSum = C.weightSum := rfl

end ThrOfLTF

namespace MajOfLTF

def toThrOfLTF {s : ℕ} {X Y : Type*} (C : MajOfLTF s X Y) : ThrOfLTF s X Y where
  gates := C.gates
  weights := fun _ => 1
  threshold := C.threshold

@[simp] theorem eval_toThrOfLTF {s : ℕ} {X Y : Type*} (C : MajOfLTF s X Y) (x : X) (y : Y) :
    C.toThrOfLTF.eval x y = C.eval x y := rfl

@[simp] theorem weightSum_toThrOfLTF {s : ℕ} {X Y : Type*} (C : MajOfLTF s X Y) :
    C.toThrOfLTF.weightSum = s := by
  simp [toThrOfLTF, ThrOfLTF.weightSum]

def comap {s : ℕ} {X Y X' Y' : Type*} (C : MajOfLTF s X Y) (fX : X' → X) (fY : Y' → Y) :
    MajOfLTF s X' Y' where
  gates i := (C.gates i).comap fX fY
  threshold := C.threshold

@[simp] theorem eval_comap {s : ℕ} {X Y X' Y' : Type*} (C : MajOfLTF s X Y)
    (fX : X' → X) (fY : Y' → Y) (x' : X') (y' : Y') :
    (C.comap fX fY).eval x' y' = C.eval (fX x') (fY y') := rfl

end MajOfLTF

/-- Two-term Cauchy–Schwarz inequality for square roots:
`√(a₁ b₁) + √(a₂ b₂) ≤ √((a₁ + a₂)(b₁ + b₂))`. -/
private theorem sqrt_mul_add_sqrt_mul_le {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) :
    Real.sqrt (a₁ * b₁) + Real.sqrt (a₂ * b₂) ≤ Real.sqrt ((a₁ + a₂) * (b₁ + b₂)) := by
  have h1 : 0 ≤ a₁ * b₁ := mul_nonneg ha₁ hb₁
  have h2 : 0 ≤ a₂ * b₂ := mul_nonneg ha₂ hb₂
  have h3 : 0 ≤ (a₁ + a₂) * (b₁ + b₂) := mul_nonneg (add_nonneg ha₁ ha₂) (add_nonneg hb₁ hb₂)
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt h3, add_sq, Real.sq_sqrt h1, Real.sq_sqrt h2]
  have hcross : 2 * Real.sqrt (a₁ * b₁) * Real.sqrt (a₂ * b₂) ≤ a₁ * b₂ + a₂ * b₁ := by
    have hsq : 0 ≤ (Real.sqrt (a₁ * b₂) - Real.sqrt (a₂ * b₁)) ^ 2 := sq_nonneg _
    have hmul_eq : Real.sqrt (a₁ * b₁) * Real.sqrt (a₂ * b₂) =
        Real.sqrt (a₁ * b₂) * Real.sqrt (a₂ * b₁) := by
      rw [← Real.sqrt_mul h1, ← Real.sqrt_mul (mul_nonneg ha₁ hb₂)]
      congr 1; ring
    rw [sub_sq, Real.sq_sqrt (mul_nonneg ha₁ hb₂), Real.sq_sqrt (mul_nonneg ha₂ hb₁)] at hsq
    linarith
  linarith

/-- Signed staircase sum on an integer box `[lo, hi) × [cLo, cHi)` inside `Fin N × Fin M`. -/
private def stairSignSum {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) (t : ℕ → ℕ)
    (lo hi cLo cHi : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin N => lo ≤ i.val ∧ i.val < hi),
    ∑ j ∈ Finset.univ.filter (fun j : Fin M => cLo ≤ j.val ∧ j.val < cHi),
      (if j.val < t i.val then (1 : ℝ) else -1) * A i j

private theorem card_fin_interval {N : ℕ} {lo hi : ℕ} (hhi : hi ≤ N) :
    (Finset.univ.filter (fun i : Fin N => lo ≤ i.val ∧ i.val < hi)).card = hi - lo := by
  have himg : (Finset.univ.filter (fun i : Fin N => lo ≤ i.val ∧ i.val < hi)).image Fin.val =
      Finset.Ico lo hi := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    constructor
    · rintro ⟨i, hi', rfl⟩; exact hi'
    · rintro ⟨h1, h2⟩; exact ⟨⟨k, lt_of_lt_of_le h2 hhi⟩, ⟨h1, h2⟩, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]

/-- **4-Quadrant Dyadic Staircase Discrepancy Bound:**
For any matrix `A : Matrix (Fin N) (Fin M) ℝ` with `HasOpNormLe A B`, any monotone boundary `t`,
and any subbox `[lo, hi) × [cLo, cHi)` with `hi - lo ≤ 2 ^ k`:
`|stairSignSum A t lo hi cLo cHi| ≤ (k + 1) · B · √((hi - lo) · (cHi - cLo))`. -/
private theorem stairSignSum_abs_le {N M : ℕ} {A : Matrix (Fin N) (Fin M) ℝ} {B : ℝ}
    (hB : HasOpNormLe A B) {t : ℕ → ℕ} (ht : Monotone t) :
    ∀ k lo hi cLo cHi : ℕ, lo ≤ hi → hi ≤ N → cLo ≤ cHi → cHi ≤ M → hi - lo ≤ 2 ^ k →
      |stairSignSum A t lo hi cLo cHi| ≤
        ((k : ℝ) + 1) * B * Real.sqrt (((hi - lo : ℕ) : ℝ) * ((cHi - cLo : ℕ) : ℝ)) := by
  intro k
  induction k with
  | zero =>
    intro lo hi cLo cHi hlo hhi hcLo hcHi hlen
    simp only [Nat.cast_zero, zero_add, one_mul, pow_zero] at hlen ⊢
    by_cases heq : lo = hi
    · subst heq
      have hempty : Finset.univ.filter (fun i : Fin N => lo ≤ i.val ∧ i.val < lo) = ∅ := by
        ext i; simp
      simp [stairSignSum, hempty]
    · have hhi_eq : hi = lo + 1 := by omega
      have hlo_lt : lo < N := by omega
      let i₀ : Fin N := ⟨lo, hlo_lt⟩
      let u : Fin N → ℝ := fun i => if i = i₀ then 1 else 0
      let v : Fin M → ℝ := fun j =>
        if cLo ≤ j.val ∧ j.val < cHi then (if j.val < t lo then 1 else -1) else 0
      have hfilt : Finset.univ.filter (fun i : Fin N => lo ≤ i.val ∧ i.val < hi) = {i₀} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff, i₀]
        omega
      have hsum_eq : stairSignSum A t lo hi cLo cHi =
          ∑ i : Fin N, ∑ j : Fin M, A i j * u i * v j := by
        unfold stairSignSum
        rw [hfilt, Finset.sum_singleton]
        have h1 : (∑ i : Fin N, ∑ j : Fin M, A i j * u i * v j) =
            ∑ j : Fin M, A i₀ j * v j := by
          have : ∀ i : Fin N, (∑ j : Fin M, A i j * u i * v j) =
              if i = i₀ then ∑ j : Fin M, A i₀ j * v j else 0 := fun i => by
            by_cases h : i = i₀
            · subst h; simp [u]
            · simp [u, h]
          simp_rw [this]
          simp
        rw [h1, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : cLo ≤ j.val ∧ j.val < cHi
        · simp [v, hj, i₀, mul_comm]
        · simp [v, hj]
      have hu : (∑ i : Fin N, u i ^ 2) = ((hi - lo : ℕ) : ℝ) := by
        have hsub : hi - lo = 1 := by omega
        rw [hsub]
        simp [u, apply_ite (fun z : ℝ => z ^ 2)]
      have hv : (∑ j : Fin M, v j ^ 2) = ((cHi - cLo : ℕ) : ℝ) := by
        have hsq : ∀ j : Fin M, v j ^ 2 = if cLo ≤ j.val ∧ j.val < cHi then 1 else 0 := fun j => by
          by_cases hj : cLo ≤ j.val ∧ j.val < cHi
          · simp only [v, hj]
            split_ifs <;> norm_num
          · simp [v, hj]
        simp_rw [hsq]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
          card_fin_interval hcHi]
      have h := bilinear_abs_le_of_hasOpNormLe hB u v
      rw [← hsum_eq, hu, hv, mul_assoc, ← Real.sqrt_mul (Nat.cast_nonneg _)] at h
      exact h
  | succ k ih =>
    intro lo hi cLo cHi hlo hhi hcLo hcHi hlen
    by_cases hsmall : hi - lo ≤ 2 ^ k
    · have h0 := ih lo hi cLo cHi hlo hhi hcLo hcHi hsmall
      have hstep : ((k : ℝ) + 1) ≤ ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
      exact h0.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hstep hB.1) (Real.sqrt_nonneg _))
    · let mid : ℕ := (lo + hi) / 2
      have hlo_mid : lo < mid := by
        have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        omega
      have hmid_hi : mid < hi := by
        have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        omega
      have hlen1 : mid - lo ≤ 2 ^ k := by
        rw [pow_succ] at hlen; omega
      have hlen2 : hi - mid ≤ 2 ^ k := by
        rw [pow_succ] at hlen; omega
      let cMid : ℕ := max cLo (min cHi (t (mid - 1)))
      have hcLo_mid : cLo ≤ cMid := le_max_left _ _
      have hcMid_hi : cMid ≤ cHi := max_le hcLo (min_le_left _ _)
      -- Split rows at `mid` and columns at `cMid` into 4 quadrants:
      let R₁ := Finset.univ.filter (fun i : Fin N => lo ≤ i.val ∧ i.val < mid)
      let R₂ := Finset.univ.filter (fun i : Fin N => mid ≤ i.val ∧ i.val < hi)
      let C₁ := Finset.univ.filter (fun j : Fin M => cLo ≤ j.val ∧ j.val < cMid)
      let C₂ := Finset.univ.filter (fun j : Fin M => cMid ≤ j.val ∧ j.val < cHi)
      have hR_disj : Disjoint R₁ R₂ := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        simp only [R₁, R₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
        omega
      have hR_union : Finset.univ.filter (fun i : Fin N => lo ≤ i.val ∧ i.val < hi) = R₁ ∪ R₂ := by
        ext i
        simp only [R₁, R₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      have hC_disj : Disjoint C₁ C₂ := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [C₁, C₂, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
        omega
      have hC_union : Finset.univ.filter (fun j : Fin M => cLo ≤ j.val ∧ j.val < cHi) = C₁ ∪ C₂ := by
        ext j
        simp only [C₁, C₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      have hsplit : stairSignSum A t lo hi cLo cHi =
          stairSignSum A t lo mid cLo cMid +
          stairSignSum A t mid hi cMid cHi +
          (∑ i ∈ R₂, ∑ j ∈ C₁, A i j) -
          (∑ i ∈ R₁, ∑ j ∈ C₂, A i j) := by
        unfold stairSignSum
        rw [hR_union, Finset.sum_union hR_disj]
        have hsplitC : ∀ i : Fin N,
            (∑ j ∈ Finset.univ.filter (fun j : Fin M => cLo ≤ j.val ∧ j.val < cHi),
              (if j.val < t i.val then (1 : ℝ) else -1) * A i j) =
            (∑ j ∈ C₁, (if j.val < t i.val then (1 : ℝ) else -1) * A i j) +
            (∑ j ∈ C₂, (if j.val < t i.val then (1 : ℝ) else -1) * A i j) := fun i => by
          rw [hC_union, Finset.sum_union hC_disj]
        simp_rw [hsplitC, Finset.sum_add_distrib]
        have hQ3 : (∑ i ∈ R₂, ∑ j ∈ C₁, (if j.val < t i.val then (1 : ℝ) else -1) * A i j) =
            ∑ i ∈ R₂, ∑ j ∈ C₁, A i j := by
          refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
          simp only [R₂, C₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
          have hjt : j.val < t i.val := by
            have hlt_cMid : j.val < cMid := hj.2
            have hle_t : t (mid - 1) ≤ t i.val := ht (by omega)
            have hmin : j.val < min cHi (t (mid - 1)) := by
              dsimp [cMid] at hlt_cMid
              omega
            omega
          simp [hjt]
        have hQ4 : (∑ i ∈ R₁, ∑ j ∈ C₂, (if j.val < t i.val then (1 : ℝ) else -1) * A i j) =
            -(∑ i ∈ R₁, ∑ j ∈ C₂, A i j) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j hj => ?_
          simp only [R₁, C₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
          have hnot : ¬ j.val < t i.val := by
            have hge_cMid : cMid ≤ j.val := hj.1
            have hle_t : t i.val ≤ t (mid - 1) := ht (by omega)
            have hmin : min cHi (t (mid - 1)) ≤ j.val := le_trans (le_max_right _ _) hge_cMid
            omega
          simp [hnot]
        rw [hQ3, hQ4]
        ring
      have hQ1 := ih lo mid cLo cMid hlo_mid.le (by omega) hcLo_mid (by omega) hlen1
      have hQ2 := ih mid hi cMid cHi hmid_hi.le hhi hcMid_hi hcHi hlen2
      have hQ3_le : |∑ i ∈ R₂, ∑ j ∈ C₁, A i j| ≤
          B * Real.sqrt (((hi - mid : ℕ) : ℝ) * ((cMid - cLo : ℕ) : ℝ)) := by
        have h := rect_sum_abs_le_of_hasOpNormLe hB R₂ C₁
        have hR2 : R₂.card = hi - mid := card_fin_interval hhi
        have hC1 : C₁.card = cMid - cLo := card_fin_interval (hcMid_hi.trans hcHi)
        rwa [hR2, hC1] at h
      have hQ4_le : |∑ i ∈ R₁, ∑ j ∈ C₂, A i j| ≤
          B * Real.sqrt (((mid - lo : ℕ) : ℝ) * ((cHi - cMid : ℕ) : ℝ)) := by
        have h := rect_sum_abs_le_of_hasOpNormLe hB R₁ C₂
        have hR1 : R₁.card = mid - lo := card_fin_interval (hmid_hi.le.trans hhi)
        have hC2 : C₂.card = cHi - cMid := card_fin_interval hcHi
        rwa [hR1, hC2] at h
      have hA_add : ((mid - lo : ℕ) : ℝ) + ((hi - mid : ℕ) : ℝ) = ((hi - lo : ℕ) : ℝ) := by
        exact_mod_cast (show (mid - lo) + (hi - mid) = hi - lo by omega)
      have hC_add : ((cMid - cLo : ℕ) : ℝ) + ((cHi - cMid : ℕ) : ℝ) = ((cHi - cLo : ℕ) : ℝ) := by
        exact_mod_cast (show (cMid - cLo) + (cHi - cMid) = cHi - cLo by omega)
      have hcs12 :
          Real.sqrt (((mid - lo : ℕ) : ℝ) * ((cMid - cLo : ℕ) : ℝ)) +
            Real.sqrt (((hi - mid : ℕ) : ℝ) * ((cHi - cMid : ℕ) : ℝ)) ≤
          Real.sqrt (((hi - lo : ℕ) : ℝ) * ((cHi - cLo : ℕ) : ℝ)) := by
        rw [← hA_add, ← hC_add]
        exact sqrt_mul_add_sqrt_mul_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hcs34 :
          Real.sqrt (((hi - mid : ℕ) : ℝ) * ((cMid - cLo : ℕ) : ℝ)) +
            Real.sqrt (((mid - lo : ℕ) : ℝ) * ((cHi - cMid : ℕ) : ℝ)) ≤
          Real.sqrt (((hi - lo : ℕ) : ℝ) * ((cHi - cLo : ℕ) : ℝ)) := by
        have hA_add' : ((hi - mid : ℕ) : ℝ) + ((mid - lo : ℕ) : ℝ) = ((hi - lo : ℕ) : ℝ) := by
          linarith
        rw [← hA_add', ← hC_add]
        exact sqrt_mul_add_sqrt_mul_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have htri : |stairSignSum A t lo hi cLo cHi| ≤
          |stairSignSum A t lo mid cLo cMid| + |stairSignSum A t mid hi cMid cHi| +
          |∑ i ∈ R₂, ∑ j ∈ C₁, A i j| + |∑ i ∈ R₁, ∑ j ∈ C₂, A i j| := by
        rw [hsplit]
        calc |stairSignSum A t lo mid cLo cMid + stairSignSum A t mid hi cMid cHi +
                (∑ i ∈ R₂, ∑ j ∈ C₁, A i j) - (∑ i ∈ R₁, ∑ j ∈ C₂, A i j)|
            ≤ |stairSignSum A t lo mid cLo cMid + stairSignSum A t mid hi cMid cHi +
                (∑ i ∈ R₂, ∑ j ∈ C₁, A i j)| + |∑ i ∈ R₁, ∑ j ∈ C₂, A i j| := abs_sub _ _
          _ ≤ (|stairSignSum A t lo mid cLo cMid + stairSignSum A t mid hi cMid cHi| +
                |∑ i ∈ R₂, ∑ j ∈ C₁, A i j|) + |∑ i ∈ R₁, ∑ j ∈ C₂, A i j| := by
              gcongr; exact abs_add_le _ _
          _ ≤ (|stairSignSum A t lo mid cLo cMid| + |stairSignSum A t mid hi cMid cHi| +
                |∑ i ∈ R₂, ∑ j ∈ C₁, A i j|) + |∑ i ∈ R₁, ∑ j ∈ C₂, A i j| := by
              gcongr; exact abs_add_le _ _
          _ = _ := by ring
      have h12 : |stairSignSum A t lo mid cLo cMid| + |stairSignSum A t mid hi cMid cHi| ≤
          ((k : ℝ) + 1) * B * Real.sqrt (((hi - lo : ℕ) : ℝ) * ((cHi - cLo : ℕ) : ℝ)) := by
        calc |stairSignSum A t lo mid cLo cMid| + |stairSignSum A t mid hi cMid cHi|
            ≤ ((k : ℝ) + 1) * B * (Real.sqrt (((mid - lo : ℕ) : ℝ) * ((cMid - cLo : ℕ) : ℝ)) +
                Real.sqrt (((hi - mid : ℕ) : ℝ) * ((cHi - cMid : ℕ) : ℝ))) := by linarith
          _ ≤ ((k : ℝ) + 1) * B * Real.sqrt (((hi - lo : ℕ) : ℝ) * ((cHi - cLo : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hcs12 (mul_nonneg (by positivity) hB.1)
      have h34 : |∑ i ∈ R₂, ∑ j ∈ C₁, A i j| + |∑ i ∈ R₁, ∑ j ∈ C₂, A i j| ≤
          B * Real.sqrt (((hi - lo : ℕ) : ℝ) * ((cHi - cLo : ℕ) : ℝ)) := by
        calc |∑ i ∈ R₂, ∑ j ∈ C₁, A i j| + |∑ i ∈ R₁, ∑ j ∈ C₂, A i j|
            ≤ B * (Real.sqrt (((hi - mid : ℕ) : ℝ) * ((cMid - cLo : ℕ) : ℝ)) +
                Real.sqrt (((mid - lo : ℕ) : ℝ) * ((cHi - cMid : ℕ) : ℝ))) := by linarith
          _ ≤ B * Real.sqrt (((hi - lo : ℕ) : ℝ) * ((cHi - cLo : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hcs34 hB.1
      push_cast
      linarith

/-- Downward-closed predicates on `Fin M` are initial segments `j.val < card`. -/
private theorem downward_closed_fin_iff {M : ℕ} (P : Fin M → Prop) [DecidablePred P]
    (hdown : ∀ j₁ j₂ : Fin M, j₁ ≤ j₂ → P j₂ → P j₁) (j : Fin M) :
    P j ↔ j.val < (Finset.univ.filter P).card := by
  constructor
  · intro hj
    have hsub : Finset.Iic j ⊆ Finset.univ.filter P := by
      intro j' hj'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdown j' j (Finset.mem_Iic.mp hj') hj⟩
    have hcard : (Finset.Iic j).card ≤ (Finset.univ.filter P).card := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hcard
    omega
  · intro hlt
    by_contra hnot
    have hsub : Finset.univ.filter P ⊆ Finset.Iio j := by
      intro j' hj'
      rw [Finset.mem_Iio]
      by_contra hge
      have hle : j ≤ j' := not_lt.mp hge
      exact hnot (hdown j j' hle (Finset.mem_filter.mp hj').2)
    have hcard : (Finset.univ.filter P).card ≤ (Finset.Iio j).card := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hcard
    omega

/-- **Unbounded-Weight `LTF` Discrepancy Bound:**
Every arbitrary unbounded-weight separable `LTF` `decide (θ ≤ a x + b y)` on `X × Y`
(`Fintype.card X ≤ 2 ^ k`) has correlation at most `(k + 1) · B · √(|X| · |Y|)` with ANY matrix
`M` of spectral operator norm `≤ B`. -/
theorem separableLTF_corr_le {X Y : Type*} [Fintype X] [Fintype Y]
    {M : Matrix X Y ℝ} {B : ℝ} (hB : HasOpNormLe M B)
    {k : ℕ} (hk : Fintype.card X ≤ 2 ^ k) (g : SeparableLTF X Y) :
    |∑ x : X, ∑ y : Y, M x y * (boolSign (g.eval x y) : ℝ)| ≤
      ((k : ℝ) + 1) * B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
  classical
  let N := Fintype.card X
  let P := Fintype.card Y
  let eX₀ : Fin N ≃ X := (Fintype.equivFin X).symm
  let eY₀ : Fin P ≃ Y := (Fintype.equivFin Y).symm
  let σX : Equiv.Perm (Fin N) := Tuple.sort (g.a ∘ eX₀)
  let σY : Equiv.Perm (Fin P) := Tuple.sort (fun j => -g.b (eY₀ j))
  let eX : Fin N ≃ X := σX.trans eX₀
  let eY : Fin P ≃ Y := σY.trans eY₀
  have ha_mono : Monotone (g.a ∘ eX) := Tuple.monotone_sort (g.a ∘ eX₀)
  have hb_anti : Antitone (g.b ∘ eY) := by
    intro j₁ j₂ hle
    have h := Tuple.monotone_sort (fun j => -g.b (eY₀ j)) hle
    dsimp [eY] at h ⊢
    linarith
  let A : Matrix (Fin N) (Fin P) ℝ := M.submatrix eX eY
  have hAB : HasOpNormLe A B := hasOpNormLe_submatrix_equiv hB eX eY
  let t : ℕ → ℕ := fun i =>
    if h : i < N then
      (Finset.univ.filter (fun j : Fin P => g.θ ≤ g.a (eX ⟨i, h⟩) + g.b (eY j))).card
    else P
  have ht_mono : Monotone t := by
    intro i₁ i₂ hle
    dsimp only [t]
    split_ifs with h1 h2 h2
    · refine Finset.card_le_card fun j hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have ha : g.a (eX ⟨i₁, h1⟩) ≤ g.a (eX ⟨i₂, h2⟩) := ha_mono (Fin.mk_le_mk.mpr hle)
      linarith
    · exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin P)
    · omega
    · exact le_rfl
  have hsum_eq : (∑ x : X, ∑ y : Y, M x y * (boolSign (g.eval x y) : ℝ)) =
      -(stairSignSum A t 0 N 0 P) := by
    rw [← eX.sum_comp]
    have hinner : ∀ i : Fin N,
        (∑ y : Y, M (eX i) y * (boolSign (g.eval (eX i) y) : ℝ)) =
        -(∑ j : Fin P, (if j.val < t i.val then (1 : ℝ) else -1) * A i j) := fun i => by
      rw [← eY.sum_comp, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hiff : (g.θ ≤ g.a (eX i) + g.b (eY j)) ↔ j.val < t i.val := by
        have hti : t i.val = (Finset.univ.filter
            (fun j' : Fin P => g.θ ≤ g.a (eX i) + g.b (eY j'))).card := by
          simp [t, i.isLt]
        rw [hti]
        refine downward_closed_fin_iff
          (fun j' : Fin P => g.θ ≤ g.a (eX i) + g.b (eY j')) (fun j₁ j₂ h12 h2 => ?_) j
        have hb : g.b (eY j₂) ≤ g.b (eY j₁) := hb_anti h12
        linarith
      unfold SeparableLTF.eval boolSign
      by_cases hcond : g.θ ≤ g.a (eX i) + g.b (eY j)
      · have hlt : j.val < t i.val := hiff.mp hcond
        simp [hcond, hlt, A, Matrix.submatrix_apply]
      · have hnot : ¬ j.val < t i.val := fun h => hcond (hiff.mpr h)
        simp [hcond, hnot, A, Matrix.submatrix_apply]
    simp_rw [hinner, Finset.sum_neg_distrib]
    congr 1
    unfold stairSignSum
    have hN : Finset.univ.filter (fun i : Fin N => 0 ≤ i.val ∧ i.val < N) = Finset.univ := by
      ext i; simp
    have hP : Finset.univ.filter (fun j : Fin P => 0 ≤ j.val ∧ j.val < P) = Finset.univ := by
      ext j; simp
    rw [hN, hP]
  rw [hsum_eq, abs_neg]
  have h := stairSignSum_abs_le hAB ht_mono k 0 N 0 P (Nat.zero_le _) le_rfl (Nat.zero_le _) le_rfl
    (by simpa [N] using hk)
  simpa [N, P] using h

theorem separableLTF_corr_le_clog {X Y : Type*} [Fintype X] [Fintype Y]
    {M : Matrix X Y ℝ} {B : ℝ} (hB : HasOpNormLe M B) (g : SeparableLTF X Y) :
    |∑ x : X, ∑ y : Y, M x y * (boolSign (g.eval x y) : ℝ)| ≤
      ((Nat.clog 2 (Fintype.card X) : ℝ) + 1) * B *
        Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) :=
  separableLTF_corr_le hB (Nat.le_pow_clog (by decide : 1 < 2) _) g

/-- **Unconditional `THR_W ∘ LTF` Lower Bound (exact bias-aware form):**
If a `ThrOfLTF s X Y` circuit computes a non-constant `f : X → Y → Bool` with
`HasOpNormLe (boolSignMatrix f) B` and `|X| ≤ 2 ^ k`, then its total top-gate integer weight
`W = C.weightSum` obeys
`|X| · |Y| ≤ (W - 1) · |∑_{x,y} boolSign(f x y)| + W · (k + 1) · B · √(|X| · |Y|)`. -/
theorem thrOfLTF_weightSum_lower {s k : ℕ} {X Y : Type*} [Fintype X] [Fintype Y]
    (C : ThrOfLTF s X Y) (f : X → Y → Bool) (B : ℝ)
    (hB : HasOpNormLe (boolSignMatrix f) B)
    (hk : Fintype.card X ≤ 2 ^ k)
    (hC : ∀ x y, C.eval x y = f x y)
    (htrue : ∃ x₁ y₁, f x₁ y₁ = true)
    (hfalse : ∃ x₀ y₀, f x₀ y₀ = false) :
    (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) ≤
      ((C.weightSum : ℝ) - 1) * |∑ x : X, ∑ y : Y, (boolSign (f x y) : ℝ)| +
      (C.weightSum : ℝ) * ((k : ℝ) + 1) * B *
        Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
  let c₀ : ℤ := (∑ i : Fin s, C.weights i) - 2 * C.threshold + 1
  -- Key identity: `2 * ∑(if g_i then w_i else 0) - (2θ - 1) = c₀ - ∑ w_i * boolSign(g_i)`.
  have hlin : ∀ x y,
      (c₀ : ℝ) - ∑ i : Fin s, (C.weights i : ℝ) * (boolSign ((C.gates i).eval x y) : ℝ) =
      ((2 * (∑ i : Fin s, if (C.gates i).eval x y then C.weights i else 0) -
        (2 * C.threshold - 1) : ℤ) : ℝ) := by
    intro x y
    have hint : c₀ - ∑ i : Fin s, C.weights i * boolSign ((C.gates i).eval x y) =
        2 * (∑ i : Fin s, if (C.gates i).eval x y then C.weights i else 0) -
          (2 * C.threshold - 1) := by
      have hterm : (∑ i : Fin s, C.weights i) -
          ∑ i : Fin s, C.weights i * boolSign ((C.gates i).eval x y) =
          2 * ∑ i : Fin s, if (C.gates i).eval x y then C.weights i else 0 := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        cases (C.gates i).eval x y
        · simp [boolSign]
        · simp [boolSign]; ring
      dsimp only [c₀]
      omega
    exact_mod_cast hint
  have hsign_ge : ∀ x y,
      (1 : ℝ) ≤ -(boolSign (f x y) : ℝ) *
        ((c₀ : ℝ) - ∑ i : Fin s, (C.weights i : ℝ) * (boolSign ((C.gates i).eval x y) : ℝ)) := by
    intro x y
    rw [hlin x y]
    have hev := hC x y
    unfold ThrOfLTF.eval at hev
    cases hf : f x y with
    | true =>
      rw [hf] at hev
      have hge : C.threshold ≤ ∑ i : Fin s, if (C.gates i).eval x y then C.weights i else 0 :=
        of_decide_eq_true hev
      have h1 : (1 : ℤ) ≤ 2 * (∑ i : Fin s, if (C.gates i).eval x y then C.weights i else 0) -
          (2 * C.threshold - 1) := by omega
      simp only [boolSign, ↓reduceIte, Int.cast_neg, Int.cast_one, neg_neg, one_mul]
      exact_mod_cast h1
    | false =>
      rw [hf] at hev
      have hlt : ¬ C.threshold ≤ ∑ i : Fin s, if (C.gates i).eval x y then C.weights i else 0 :=
        of_decide_eq_false hev
      have h1 : 2 * (∑ i : Fin s, if (C.gates i).eval x y then C.weights i else 0) -
          (2 * C.threshold - 1) ≤ -1 := by omega
      simp only [boolSign, Bool.false_eq_true, ↓reduceIte, Int.cast_one, neg_mul, one_mul]
      have h2 : (1 : ℝ) ≤ -((2 * (∑ i : Fin s, if (C.gates i).eval x y then C.weights i else 0) -
          (2 * C.threshold - 1) : ℤ) : ℝ) := by
        have : (1 : ℤ) ≤ -(2 * (∑ i : Fin s, if (C.gates i).eval x y then C.weights i else 0) -
            (2 * C.threshold - 1)) := by omega
        exact_mod_cast this
      exact h2
  -- Bound `|c₀| ≤ W - 1` using non-constancy of `f`.
  have hW_abs : (∑ i : Fin s, |(C.weights i : ℝ)|) = (C.weightSum : ℝ) := by
    unfold ThrOfLTF.weightSum
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hc0_le : |(c₀ : ℝ)| ≤ (C.weightSum : ℝ) - 1 := by
    have hsum_le : ∀ x y,
        |∑ i : Fin s, (C.weights i : ℝ) * (boolSign ((C.gates i).eval x y) : ℝ)| ≤
          (C.weightSum : ℝ) := fun x y => by
      calc |∑ i : Fin s, (C.weights i : ℝ) * (boolSign ((C.gates i).eval x y) : ℝ)|
          ≤ ∑ i : Fin s, |(C.weights i : ℝ) * (boolSign ((C.gates i).eval x y) : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin s, |(C.weights i : ℝ)| := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [abs_mul]
            cases (C.gates i).eval x y <;> simp [boolSign]
        _ = (C.weightSum : ℝ) := hW_abs
    rcases htrue with ⟨x₁, y₁, hf₁⟩
    rcases hfalse with ⟨x₀, y₀, hf₀⟩
    have h1 := hsign_ge x₁ y₁
    rw [hf₁] at h1
    have h1' : (1 : ℝ) ≤ (c₀ : ℝ) -
        ∑ i : Fin s, (C.weights i : ℝ) * (boolSign ((C.gates i).eval x₁ y₁) : ℝ) := by
      have hbs : (boolSign true : ℝ) = -1 := by simp [boolSign]
      rw [hbs] at h1; linarith
    have h0 := hsign_ge x₀ y₀
    rw [hf₀] at h0
    have h0' : (1 : ℝ) ≤ -((c₀ : ℝ) -
        ∑ i : Fin s, (C.weights i : ℝ) * (boolSign ((C.gates i).eval x₀ y₀) : ℝ)) := by
      have hbs : (boolSign false : ℝ) = 1 := by simp [boolSign]
      rw [hbs] at h0; linarith
    have hb1 := abs_le.mp (hsum_le x₁ y₁)
    have hb0 := abs_le.mp (hsum_le x₀ y₀)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  -- Sum `1 ≤ -boolSign(f x y) * (c₀ - ∑ w_i * boolSign(g_i x y))` over all `(x, y)`.
  calc (Fintype.card X : ℝ) * (Fintype.card Y : ℝ)
      = ∑ _x : X, ∑ _y : Y, (1 : ℝ) := by simp [Finset.sum_const]
    _ ≤ ∑ x : X, ∑ y : Y, -(boolSign (f x y) : ℝ) *
          ((c₀ : ℝ) - ∑ i : Fin s, (C.weights i : ℝ) * (boolSign ((C.gates i).eval x y) : ℝ)) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hsign_ge x y
    _ = -(c₀ : ℝ) * (∑ x : X, ∑ y : Y, (boolSign (f x y) : ℝ)) +
        ∑ i : Fin s, (C.weights i : ℝ) *
          (∑ x : X, ∑ y : Y, boolSignMatrix f x y * (boolSign ((C.gates i).eval x y) : ℝ)) := by
        have hstep : ∀ x : X,
            (∑ y : Y, -(boolSign (f x y) : ℝ) *
              ((c₀ : ℝ) - ∑ i : Fin s, (C.weights i : ℝ) * (boolSign ((C.gates i).eval x y) : ℝ))) =
            (-(c₀ : ℝ) * ∑ y : Y, (boolSign (f x y) : ℝ)) +
              ∑ i : Fin s, (C.weights i : ℝ) *
                ∑ y : Y, boolSignMatrix f x y * (boolSign ((C.gates i).eval x y) : ℝ) := fun x => by
          have hexp : ∀ y : Y,
              -(boolSign (f x y) : ℝ) *
                ((c₀ : ℝ) - ∑ i : Fin s, (C.weights i : ℝ) * (boolSign ((C.gates i).eval x y) : ℝ)) =
              (-(c₀ : ℝ) * (boolSign (f x y) : ℝ)) +
                ∑ i : Fin s, (C.weights i : ℝ) *
                  (boolSignMatrix f x y * (boolSign ((C.gates i).eval x y) : ℝ)) := fun y => by
            rw [mul_sub, Finset.mul_sum]
            have : -(boolSign (f x y) : ℝ) * (c₀ : ℝ) -
                ∑ i : Fin s, -(boolSign (f x y) : ℝ) *
                  ((C.weights i : ℝ) * (boolSign ((C.gates i).eval x y) : ℝ)) =
                -(c₀ : ℝ) * (boolSign (f x y) : ℝ) +
                ∑ i : Fin s, (C.weights i : ℝ) *
                  (boolSignMatrix f x y * (boolSign ((C.gates i).eval x y) : ℝ)) := by
              rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
              congr 1
              · ring
              · refine Finset.sum_congr rfl fun i _ => ?_
                simp [boolSignMatrix]; ring
            exact this
          simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]
        simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]
    _ ≤ |(c₀ : ℝ)| * |∑ x : X, ∑ y : Y, (boolSign (f x y) : ℝ)| +
        ∑ i : Fin s, |(C.weights i : ℝ)| *
          |∑ x : X, ∑ y : Y, boolSignMatrix f x y * (boolSign ((C.gates i).eval x y) : ℝ)| := by
        refine add_le_add ?_ (Finset.sum_le_sum fun i _ => ?_)
        · calc -(c₀ : ℝ) * (∑ x : X, ∑ y : Y, (boolSign (f x y) : ℝ))
              ≤ |-(c₀ : ℝ) * (∑ x : X, ∑ y : Y, (boolSign (f x y) : ℝ))| := le_abs_self _
            _ = |(c₀ : ℝ)| * |∑ x : X, ∑ y : Y, (boolSign (f x y) : ℝ)| := by rw [abs_mul, abs_neg]
        · calc (C.weights i : ℝ) *
                (∑ x : X, ∑ y : Y, boolSignMatrix f x y * (boolSign ((C.gates i).eval x y) : ℝ))
              ≤ |(C.weights i : ℝ) *
                (∑ x : X, ∑ y : Y, boolSignMatrix f x y * (boolSign ((C.gates i).eval x y) : ℝ))| :=
                le_abs_self _
            _ = |(C.weights i : ℝ)| *
                |∑ x : X, ∑ y : Y, boolSignMatrix f x y * (boolSign ((C.gates i).eval x y) : ℝ)| :=
                abs_mul _ _
    _ ≤ ((C.weightSum : ℝ) - 1) * |∑ x : X, ∑ y : Y, (boolSign (f x y) : ℝ)| +
        (C.weightSum : ℝ) * ((k : ℝ) + 1) * B *
          Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
        refine add_le_add (mul_le_mul_of_nonneg_right hc0_le (abs_nonneg _)) ?_
        calc (∑ i : Fin s, |(C.weights i : ℝ)| *
                |∑ x : X, ∑ y : Y, boolSignMatrix f x y * (boolSign ((C.gates i).eval x y) : ℝ)|)
            ≤ ∑ i : Fin s, |(C.weights i : ℝ)| *
                (((k : ℝ) + 1) * B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) :=
              Finset.sum_le_sum fun i _ =>
                mul_le_mul_of_nonneg_left (separableLTF_corr_le hB hk (C.gates i)) (abs_nonneg _)
          _ = (∑ i : Fin s, |(C.weights i : ℝ)|) *
                (((k : ℝ) + 1) * B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) := by
              rw [← Finset.sum_mul]
          _ = (C.weightSum : ℝ) * ((k : ℝ) + 1) * B *
                Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
              rw [hW_abs]; ring

/-- **Spectral-Norm `THR_W ∘ LTF` Lower Bound:**
For ANY non-constant `f : X → Y → Bool` with `HasOpNormLe (boolSignMatrix f) B` and `|X| ≤ 2 ^ k`,
every `C : ThrOfLTF s X Y` computing `f` satisfies
`√(|X| · |Y|) ≤ C.weightSum · (k + 2) · B`. -/
theorem thrOfLTF_weightSum_lower_opNorm {s k : ℕ} {X Y : Type*} [Fintype X] [Fintype Y]
    (C : ThrOfLTF s X Y) (f : X → Y → Bool) (B : ℝ)
    (hB : HasOpNormLe (boolSignMatrix f) B)
    (hk : Fintype.card X ≤ 2 ^ k)
    (hC : ∀ x y, C.eval x y = f x y)
    (htrue : ∃ x₁ y₁, f x₁ y₁ = true)
    (hfalse : ∃ x₀ y₀, f x₀ y₀ = false) :
    Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤
      (C.weightSum : ℝ) * ((k : ℝ) + 2) * B := by
  have h1 := thrOfLTF_weightSum_lower C f B hB hk hC htrue hfalse
  have hfull : |∑ x : X, ∑ y : Y, (boolSign (f x y) : ℝ)| ≤
      B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
    simpa [boolSignMatrix] using rect_sum_abs_le_of_hasOpNormLe hB Finset.univ Finset.univ
  have hW_ge : (1 : ℝ) ≤ (C.weightSum : ℝ) := by
    by_contra hlt
    have hW0 : C.weightSum = 0 := by
      have : (C.weightSum : ℝ) < 1 := not_le.mp hlt
      have : C.weightSum < 1 := by exact_mod_cast this
      omega
    have hzero : ∀ i : Fin s, C.weights i = 0 := fun i => by
      have hle : (C.weights i).natAbs ≤ C.weightSum :=
        Finset.single_le_sum (f := fun j => (C.weights j).natAbs) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
      omega
    rcases htrue with ⟨x₁, y₁, hf₁⟩
    rcases hfalse with ⟨x₀, y₀, hf₀⟩
    have e1 := hC x₁ y₁
    have e0 := hC x₀ y₀
    simp only [ThrOfLTF.eval, hzero, ite_self, Finset.sum_const_zero] at e1 e0
    rw [hf₁] at e1
    rw [hf₀] at e0
    exact absurd (e1.symm.trans e0) (by decide)
  have hsum_le : (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) ≤
      (C.weightSum : ℝ) * ((k : ℝ) + 2) * B *
        Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
    have hterm1 : ((C.weightSum : ℝ) - 1) * |∑ x : X, ∑ y : Y, (boolSign (f x y) : ℝ)| ≤
        (C.weightSum : ℝ) * (B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) := by
      calc ((C.weightSum : ℝ) - 1) * |∑ x : X, ∑ y : Y, (boolSign (f x y) : ℝ)|
          ≤ ((C.weightSum : ℝ) - 1) * (B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) :=
            mul_le_mul_of_nonneg_left hfull (by linarith)
        _ ≤ (C.weightSum : ℝ) * (B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) :=
            mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hB.1 (Real.sqrt_nonneg _))
    linarith
  rcases htrue with ⟨x₁, y₁, _⟩
  have hXpos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x₁⟩)
  have hYpos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨y₁⟩)
  have hXYpos : 0 < (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) := mul_pos hXpos hYpos
  have hsqrt_pos : 0 < Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) :=
    Real.sqrt_pos.mpr hXYpos
  have hmul : Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) *
        Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤
      ((C.weightSum : ℝ) * ((k : ℝ) + 2) * B) *
        Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
    rwa [Real.mul_self_sqrt hXYpos.le]
  exact le_of_mul_le_mul_right hmul hsqrt_pos

/-- **Spectral-Norm `MAJ_s ∘ LTF` Lower Bound:**
For ANY non-constant `f : X → Y → Bool` with `HasOpNormLe (boolSignMatrix f) B`, every depth-2
`MajOfLTF s X Y` circuit computing `f` requires
`√(|X| · |Y|) ≤ s · (Nat.clog 2 |X| + 2) · B`. -/
theorem majOfLTF_size_lower_opNorm {s : ℕ} {X Y : Type*} [Fintype X] [Fintype Y]
    (C : MajOfLTF s X Y) (f : X → Y → Bool) (B : ℝ)
    (hB : HasOpNormLe (boolSignMatrix f) B)
    (hC : ∀ x y, C.eval x y = f x y)
    (htrue : ∃ x₁ y₁, f x₁ y₁ = true)
    (hfalse : ∃ x₀ y₀, f x₀ y₀ = false) :
    Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤
      (s : ℝ) * ((Nat.clog 2 (Fintype.card X) : ℝ) + 2) * B := by
  simpa using thrOfLTF_weightSum_lower_opNorm C.toThrOfLTF f B hB
    (Nat.le_pow_clog (by decide : 1 < 2) _) hC htrue hfalse

/-! ## Part 2: Forster's (2002) Exact Sign-Rank Theorem (`√(|X| · |Y|) ≤ d · B`) -/

/-- Sylvester's rank-one determinant lemma: `det (1 + t · z zᵀ) = 1 + t · ‖z‖²`. -/
theorem det_one_add_smul_vecMulVec {d : ℕ} (t : ℝ) (z : Fin d → ℝ) :
    (1 + t • Matrix.vecMulVec z z).det = 1 + t * (z ⬝ᵥ z) := by
  let U : Matrix (Fin d) Unit ℝ := Matrix.of fun i _ => t * z i
  let V : Matrix Unit (Fin d) ℝ := Matrix.of fun _ j => z j
  let L : Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ := Matrix.fromBlocks 1 U 0 1
  let R : Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ := Matrix.fromBlocks 1 (-U) V 1
  have hUV : U * V = t • Matrix.vecMulVec z z := by
    ext i j
    simp [U, V, Matrix.mul_apply, Matrix.vecMulVec_apply, mul_assoc]
  have hLR : L * R = Matrix.fromBlocks (1 + t • Matrix.vecMulVec z z) 0 V 1 := by
    dsimp [L, R]
    rw [Matrix.fromBlocks_multiply]
    simp [hUV]
  have hRL : R * L = Matrix.fromBlocks 1 0 V (1 + V * U) := by
    dsimp [L, R]
    rw [Matrix.fromBlocks_multiply]
    simp [add_comm]
  have hdet : (1 + t • Matrix.vecMulVec z z).det = (1 + V * U).det := by
    have h1 := congrArg Matrix.det hLR
    have h2 := congrArg Matrix.det hRL
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one] at h1
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul] at h2
    rw [← h1, Matrix.det_mul_comm, h2]
  rw [hdet, Matrix.det_unique]
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, V, U, Matrix.of_apply,
    dotProduct, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Derivative at `t = 0` of `∏ x ∈ s, (1 + t * c x)` is `∑ x ∈ s, c x`. -/
private theorem hasDerivAt_finset_prod_one_add {α : Type*} (s : Finset α) (c : α → ℝ) :
    HasDerivAt (fun t : ℝ => ∏ x ∈ s, (1 + t * c x)) (∑ x ∈ s, c x) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasDerivAt_const (0 : ℝ) (1 : ℝ)
  | insert a s ha ih =>
    have hfun : (fun t : ℝ => ∏ x ∈ insert a s, (1 + t * c x)) =
        (fun t : ℝ => (1 + t * c a) * ∏ x ∈ s, (1 + t * c x)) := by
      ext t; exact Finset.prod_insert ha
    rw [hfun, Finset.sum_insert ha]
    have h1 : HasDerivAt (fun t : ℝ => 1 + t * c a) (c a) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (c a)).const_add (1 : ℝ)
    have hprod : HasDerivAt (fun t : ℝ => (1 + t * c a) * ∏ x ∈ s, (1 + t * c x))
        (c a * (∏ x ∈ s, (1 + (0 : ℝ) * c x)) + (1 + (0 : ℝ) * c a) * ∑ x ∈ s, c x) 0 :=
      h1.fun_mul ih
    have hval : (∏ x ∈ s, (1 + (0 : ℝ) * c x)) = 1 := by simp
    rw [hval] at hprod
    simpa using hprod

/-- Pure-`ℕ`-exponent eigenvalue-ratio inequality for Barthe/Forster flag degeneration:
if `a : Fin d → ℝ` is antitone and strictly positive (`2 ≤ d`), and `m : Fin d → ℕ` satisfies
`∑ i, m i = N` and strict balance `r * N < d * ∑_{i < r} m i` for all `1 ≤ r < d`, then
`(∏ i, a i ^ N) * a 0 ≤ (∏ i, a i ^ (d * m i)) * a ⟨d - 1, _⟩`. -/
private theorem prod_pow_le_ratio_of_antitone {d N : ℕ} (hd : 2 ≤ d)
    (a : Fin d → ℝ) (ha_pos : ∀ i, 0 < a i) (ha_anti : Antitone a)
    (m : Fin d → ℕ) (hm_sum : ∑ i : Fin d, m i = N)
    (hbal : ∀ r : ℕ, 1 ≤ r → r < d →
      r * N < d * ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < r), m i) :
    (∏ i : Fin d, a i ^ N) * a ⟨0, by omega⟩ ≤
      (∏ i : Fin d, a i ^ (d * m i)) * a ⟨d - 1, by omega⟩ := by
  -- Define prefix count `M(k) = ∑_{i < k} m i` and excess `E(k) = d * M(k) - k * N`.
  let pref (k : ℕ) : Finset (Fin d) := Finset.univ.filter (fun i : Fin d => i.val < k)
  let Msum (k : ℕ) : ℕ := ∑ i ∈ pref k, m i
  have hpref_succ : ∀ k : ℕ, (hk : k < d) →
      pref (k + 1) = insert ⟨k, hk⟩ (pref k) := fun k hk => by
    ext i
    simp only [pref, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnot_mem : ∀ k : ℕ, (hk : k < d) → ⟨k, hk⟩ ∉ pref k := fun k hk => by
    simp [pref]
  have hMsum_succ : ∀ k : ℕ, (hk : k < d) → Msum (k + 1) = Msum k + m ⟨k, hk⟩ := fun k hk => by
    simp only [Msum, hpref_succ k hk, Finset.sum_insert (hnot_mem k hk), add_comm]
  have hstep_inv : ∀ k : ℕ, 1 ≤ k → (hk : k < d) →
      (∏ i ∈ pref k, a i ^ N) * a ⟨0, by omega⟩ *
        a ⟨k - 1, by omega⟩ ^ (d * Msum k - k * N - 1) ≤
      ∏ i ∈ pref k, a i ^ (d * m i) := by
    intro k
    induction k with
    | zero => intro h0; omega
    | succ k ih =>
      intro _ hk
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · have hpref1 : pref 1 = {⟨0, by omega⟩} := by
          ext i
          simp only [pref, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]
          omega
        have hM1 : Msum 1 = m ⟨0, by omega⟩ := by simp [Msum, hpref1]
        have hlt1 : N < d * m ⟨0, by omega⟩ := by
          have hb := hbal 1 le_rfl (by omega)
          have hf : Finset.univ.filter (fun i : Fin d => i.val < 1) = {⟨0, by omega⟩} := hpref1
          rw [hf, Finset.sum_singleton, one_mul] at hb
          exact hb
        have hexp : N + 1 + (d * Msum 1 - 1 * N - 1) = d * m ⟨0, by omega⟩ := by
          rw [hM1]; omega
        simp only [hpref1, Finset.prod_singleton, Nat.sub_self]
        rw [← pow_succ, ← pow_add, hexp]
      · have hkd : k < d := by omega
        have hih := ih hkpos hkd
        have hlt_k : k * N < d * Msum k := hbal k hkpos hkd
        have hlt_k1 : (k + 1) * N < d * Msum (k + 1) := hbal (k + 1) (by omega) hk
        have hanti : a ⟨k, hkd⟩ ≤ a ⟨k - 1, by omega⟩ :=
          ha_anti (Fin.mk_le_mk.mpr (by omega))
        have hpow_le : a ⟨k, hkd⟩ ^ (d * Msum k - k * N - 1) ≤
            a ⟨k - 1, by omega⟩ ^ (d * Msum k - k * N - 1) :=
          pow_le_pow_left₀ (ha_pos _).le hanti _
        have hmid : (∏ i ∈ pref k, a i ^ N) * a ⟨0, by omega⟩ *
              a ⟨k, hkd⟩ ^ (d * Msum k - k * N - 1) ≤
            ∏ i ∈ pref k, a i ^ (d * m i) := by
          have hnn : 0 ≤ (∏ i ∈ pref k, a i ^ N) * a ⟨0, by omega⟩ :=
            mul_nonneg (Finset.prod_nonneg fun i _ => pow_nonneg (ha_pos i).le _) (ha_pos _).le
          exact (mul_le_mul_of_nonneg_left hpow_le hnn).trans hih
        have hmul := mul_le_mul_of_nonneg_right hmid
          (pow_nonneg (ha_pos ⟨k, hkd⟩).le (d * m ⟨k, hkd⟩))
        have hexp : (d * Msum k - k * N - 1) + d * m ⟨k, hkd⟩ =
            N + (d * Msum (k + 1) - (k + 1) * N - 1) := by
          rw [hMsum_succ k hkd] at hlt_k1 ⊢
          have h1 : d * (Msum k + m ⟨k, hkd⟩) = d * Msum k + d * m ⟨k, hkd⟩ := mul_add _ _ _
          have h2 : (k + 1) * N = k * N + N := by ring
          omega
        simp only [Nat.add_sub_cancel]
        rw [hpref_succ k hkd, Finset.prod_insert (hnot_mem k hkd),
          Finset.prod_insert (hnot_mem k hkd)]
        calc a ⟨k, hkd⟩ ^ N * (∏ i ∈ pref k, a i ^ N) * a ⟨0, by omega⟩ *
                a ⟨k, hkd⟩ ^ (d * Msum (k + 1) - (k + 1) * N - 1)
            = (∏ i ∈ pref k, a i ^ N) * a ⟨0, by omega⟩ *
                (a ⟨k, hkd⟩ ^ N * a ⟨k, hkd⟩ ^ (d * Msum (k + 1) - (k + 1) * N - 1)) := by ring
          _ = (∏ i ∈ pref k, a i ^ N) * a ⟨0, by omega⟩ *
                a ⟨k, hkd⟩ ^ ((d * Msum k - k * N - 1) + d * m ⟨k, hkd⟩) := by
              rw [← pow_add, ← hexp]
          _ = ((∏ i ∈ pref k, a i ^ N) * a ⟨0, by omega⟩ *
                a ⟨k, hkd⟩ ^ (d * Msum k - k * N - 1)) * a ⟨k, hkd⟩ ^ (d * m ⟨k, hkd⟩) := by
              rw [pow_add]; ring
          _ ≤ (∏ i ∈ pref k, a i ^ (d * m i)) * a ⟨k, hkd⟩ ^ (d * m ⟨k, hkd⟩) := hmul
          _ = a ⟨k, hkd⟩ ^ (d * m ⟨k, hkd⟩) * ∏ i ∈ pref k, a i ^ (d * m i) := mul_comm _ _
  -- Final step: `k = d - 1 → d`.
  have hlast := hstep_inv (d - 1) (by omega) (by omega)
  have hanti : a ⟨d - 1, by omega⟩ ≤ a ⟨d - 1 - 1, by omega⟩ :=
    ha_anti (Fin.mk_le_mk.mpr (by omega))
  have hpow_le : a ⟨d - 1, by omega⟩ ^ (d * Msum (d - 1) - (d - 1) * N - 1) ≤
      a ⟨d - 1 - 1, by omega⟩ ^ (d * Msum (d - 1) - (d - 1) * N - 1) :=
    pow_le_pow_left₀ (ha_pos _).le hanti _
  have hnn : 0 ≤ (∏ i ∈ pref (d - 1), a i ^ N) * a ⟨0, by omega⟩ :=
    mul_nonneg (Finset.prod_nonneg fun i _ => pow_nonneg (ha_pos i).le _) (ha_pos _).le
  have hmid := (mul_le_mul_of_nonneg_left hpow_le hnn).trans hlast
  have hmul := mul_le_mul_of_nonneg_right hmid
    (pow_nonneg (ha_pos ⟨d - 1, by omega⟩).le (d * m ⟨d - 1, by omega⟩ + 1))
  have hpref_d : pref d = Finset.univ := by ext i; simp [pref]
  have hMd : Msum d = N := by simp [Msum, hpref_d, hm_sum]
  have hd_eq : d - 1 + 1 = d := by omega
  have hMsum_d : Msum (d - 1) + m ⟨d - 1, by omega⟩ = N := by
    have h := hMsum_succ (d - 1) (by omega)
    rw [hd_eq, hMd] at h
    omega
  have hlt_d1 : (d - 1) * N < d * Msum (d - 1) := hbal (d - 1) (by omega) (by omega)
  have hexp : (d * Msum (d - 1) - (d - 1) * N - 1) + (d * m ⟨d - 1, by omega⟩ + 1) = N := by
    have h1 : d * Msum (d - 1) + d * m ⟨d - 1, by omega⟩ = d * N := by
      rw [← mul_add, hMsum_d]
    have h2 : (d - 1) * N + N = d * N := by
      cases d with
      | zero => omega
      | succ d' => simp; ring
    omega
  have hpref_split : Finset.univ = insert (⟨d - 1, by omega⟩ : Fin d) (pref (d - 1)) := by
    ext i
    simp only [pref, Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, Fin.ext_iff,
      true_iff]
    omega
  have hnm := hnot_mem (d - 1) (by omega)
  rw [hpref_split, Finset.prod_insert hnm, Finset.prod_insert hnm]
  calc a ⟨d - 1, by omega⟩ ^ N * (∏ i ∈ pref (d - 1), a i ^ N) * a ⟨0, by omega⟩
      = ((∏ i ∈ pref (d - 1), a i ^ N) * a ⟨0, by omega⟩) *
          a ⟨d - 1, by omega⟩ ^ ((d * Msum (d - 1) - (d - 1) * N - 1) +
            (d * m ⟨d - 1, by omega⟩ + 1)) := by rw [hexp]; ring
    _ = ((∏ i ∈ pref (d - 1), a i ^ N) * a ⟨0, by omega⟩ *
          a ⟨d - 1, by omega⟩ ^ (d * Msum (d - 1) - (d - 1) * N - 1)) *
          a ⟨d - 1, by omega⟩ ^ (d * m ⟨d - 1, by omega⟩ + 1) := by rw [pow_add]; ring
    _ ≤ (∏ i ∈ pref (d - 1), a i ^ (d * m i)) *
          a ⟨d - 1, by omega⟩ ^ (d * m ⟨d - 1, by omega⟩ + 1) := hmul
    _ = a ⟨d - 1, by omega⟩ ^ (d * m ⟨d - 1, by omega⟩) *
          (∏ i ∈ pref (d - 1), a i ^ (d * m i)) * a ⟨d - 1, by omega⟩ := by
        rw [pow_succ]; ring

open Classical in
/-- Strict Barthe/Forster balance: every proper nontrivial subspace `W` contains strictly fewer
than `(dim W / d) · |X|` vectors from `u`. -/
def StrictlyBalanced {X : Type*} [Fintype X] (d : ℕ) (u : X → Fin d → ℝ) : Prop :=
  ∀ W : Submodule ℝ (Fin d → ℝ),
    0 < Module.finrank ℝ W → Module.finrank ℝ W < d →
    d * (Finset.univ.filter (fun x : X => u x ∈ W)).card <
      Module.finrank ℝ W * Fintype.card X

/-- The Barthe/Forster scale-invariant objective
`Φ(B) = (det B)^|X| / (∏_x ⟨u_x, B u_x⟩)^d`. -/
private noncomputable def bartheObj {X : Type*} [Fintype X] {d : ℕ}
    (u : X → Fin d → ℝ) (B : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  B.det ^ Fintype.card X / (∏ x : X, u x ⬝ᵥ (B *ᵥ u x)) ^ d

/-- Compact trace-1 PSD cone `K_d`. -/
private def psdTraceOne (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  {B | B.PosSemidef ∧ B.trace = 1}

/-- Compact orthogonal group `O(d) = {Q | Qᵀ * Q = 1}`. -/
private def orthSet (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  {Q | Qᵀ * Q = 1}

private theorem continuous_matrix_entry {d : ℕ} (i j : Fin d) :
    Continuous (fun A : Matrix (Fin d) (Fin d) ℝ => A i j) :=
  (continuous_apply j).comp (continuous_apply i : Continuous (fun A : Fin d → Fin d → ℝ => A i))

private theorem isCompact_matrixBox (d : ℕ) :
    IsCompact {A : Matrix (Fin d) (Fin d) ℝ | ∀ i j, A i j ∈ Set.Icc (-1 : ℝ) 1} := by
  have h : {A : Matrix (Fin d) (Fin d) ℝ | ∀ i j, A i j ∈ Set.Icc (-1 : ℝ) 1} =
      Set.univ.pi (fun _ : Fin d => Set.univ.pi (fun _ : Fin d => Set.Icc (-1 : ℝ) 1)) := by
    ext A
    exact ⟨fun hA i _ j _ => hA i j, fun hA i j => hA i trivial j trivial⟩
  rw [h]
  exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc

private theorem isCompact_orthSet (d : ℕ) : IsCompact (orthSet d) := by
  have hsub : orthSet d ⊆ {A : Matrix (Fin d) (Fin d) ℝ | ∀ i j, A i j ∈ Set.Icc (-1 : ℝ) 1} := by
    intro Q hQ i j
    have hdiag : (Qᵀ * Q) j j = 1 := by rw [hQ, Matrix.one_apply_eq]
    rw [Matrix.mul_apply] at hdiag
    have hsq : Q i j ^ 2 ≤ 1 := by
      have h1 : Q i j ^ 2 ≤ ∑ k : Fin d, Q k j ^ 2 :=
        Finset.single_le_sum (fun k _ => sq_nonneg (Q k j)) (Finset.mem_univ i)
      have h2 : (∑ k : Fin d, Q k j ^ 2) = 1 := by
        simpa [Matrix.transpose_apply, sq] using hdiag
      linarith
    exact ⟨by nlinarith, by nlinarith⟩
  have hclosed : IsClosed (orthSet d) := by
    have h : orthSet d = ⋂ i : Fin d, ⋂ j : Fin d,
        {Q : Matrix (Fin d) (Fin d) ℝ |
          (∑ k : Fin d, Q k i * Q k j) = (1 : Matrix (Fin d) (Fin d) ℝ) i j} := by
      ext Q
      simp only [orthSet, Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro hQ i j
        have := congrFun (congrFun hQ i) j
        simpa [Matrix.mul_apply, Matrix.transpose_apply] using this
      · intro hQ
        ext i j
        simpa [Matrix.mul_apply, Matrix.transpose_apply] using hQ i j
    rw [h]
    refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
    refine isClosed_eq ?_ continuous_const
    refine continuous_finsetSum _ fun k _ => ?_
    exact (continuous_matrix_entry k i).mul (continuous_matrix_entry k j)
  exact (isCompact_matrixBox d).of_isClosed_subset hclosed hsub

private theorem isCompact_psdTraceOne (d : ℕ) : IsCompact (psdTraceOne d) := by
  have hsub : psdTraceOne d ⊆
      {A : Matrix (Fin d) (Fin d) ℝ | ∀ i j, A i j ∈ Set.Icc (-1 : ℝ) 1} := by
    intro B ⟨hpsd, htr⟩ i j
    have hdiag_nn : ∀ k : Fin d, 0 ≤ B k k := fun k => by
      have h := hpsd.dotProduct_mulVec_nonneg (Pi.single k 1)
      simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h
    have hdiag_le : ∀ k : Fin d, B k k ≤ 1 := fun k => by
      have h1 : B k k ≤ ∑ r : Fin d, B r r :=
        Finset.single_le_sum (fun r _ => hdiag_nn r) (Finset.mem_univ k)
      have h2 : (∑ r : Fin d, B r r) = 1 := by simpa [Matrix.trace, Matrix.diag] using htr
      linarith
    by_cases hij : i = j
    · subst hij
      exact ⟨by linarith [hdiag_nn i], hdiag_le i⟩
    · have hsym : B j i = B i j := by
        have h := congrFun (congrFun hpsd.1 i) j
        simpa [Matrix.conjTranspose_apply] using h
      have hplus := hpsd.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
      have hminus := hpsd.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
      have heval_p : (Pi.single i (1 : ℝ) + Pi.single j 1) ⬝ᵥ
          (B *ᵥ (Pi.single i 1 + Pi.single j 1)) = B i i + B j j + 2 * B i j := by
        simp only [dotProduct, Matrix.mulVec, Pi.add_apply, Pi.single_apply, Finset.sum_add_distrib,
          add_mul, mul_add, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        linarith [hsym]
      have heval_m : (Pi.single i (1 : ℝ) - Pi.single j 1) ⬝ᵥ
          (B *ᵥ (Pi.single i 1 - Pi.single j 1)) = B i i + B j j - 2 * B i j := by
        simp only [dotProduct, Matrix.mulVec, Pi.sub_apply, Pi.single_apply, Finset.sum_sub_distrib,
          sub_mul, mul_sub, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        linarith [hsym]
      have h1 : 0 ≤ B i i + B j j + 2 * B i j := by simpa [heval_p] using hplus
      have h2 : 0 ≤ B i i + B j j - 2 * B i j := by simpa [heval_m] using hminus
      have hsum_le : B i i + B j j ≤ 1 := by
        have hpair : B i i + B j j ≤ ∑ r : Fin d, B r r := by
          have : ∑ r ∈ ({i, j} : Finset (Fin d)), B r r ≤ ∑ r : Fin d, B r r :=
            Finset.sum_le_univ_sum_of_nonneg hdiag_nn
          rwa [Finset.sum_pair hij] at this
        have htr' : (∑ r : Fin d, B r r) = 1 := by simpa [Matrix.trace, Matrix.diag] using htr
        linarith
      exact ⟨by linarith, by linarith⟩
  have hclosed : IsClosed (psdTraceOne d) := by
    have h1 : IsClosed {B : Matrix (Fin d) (Fin d) ℝ | B.IsHermitian} := by
      have heq : {B : Matrix (Fin d) (Fin d) ℝ | B.IsHermitian} =
          ⋂ i : Fin d, ⋂ j : Fin d, {B | B j i = B i j} := by
        ext B
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, Matrix.IsHermitian]
        constructor
        · intro hB i j
          have := congrFun (congrFun hB i) j
          simpa [Matrix.conjTranspose_apply] using this
        · intro hB
          ext i j
          simpa [Matrix.conjTranspose_apply] using hB i j
      rw [heq]
      refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
      exact isClosed_eq (continuous_matrix_entry j i) (continuous_matrix_entry i j)
    have h2 : IsClosed {B : Matrix (Fin d) (Fin d) ℝ | ∀ x : Fin d → ℝ, 0 ≤ x ⬝ᵥ (B *ᵥ x)} := by
      have heq : {B : Matrix (Fin d) (Fin d) ℝ | ∀ x : Fin d → ℝ, 0 ≤ x ⬝ᵥ (B *ᵥ x)} =
          ⋂ x : Fin d → ℝ, {B | 0 ≤ x ⬝ᵥ (B *ᵥ x)} := by ext B; simp
      rw [heq]
      refine isClosed_iInter fun x => ?_
      refine isClosed_le continuous_const ?_
      show Continuous (fun B : Matrix (Fin d) (Fin d) ℝ =>
        ∑ i : Fin d, x i * ∑ j : Fin d, B i j * x j)
      refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
      refine continuous_finsetSum _ fun j _ => (continuous_matrix_entry i j).mul continuous_const
    have h3 : IsClosed {B : Matrix (Fin d) (Fin d) ℝ | B.trace = 1} := by
      refine isClosed_eq ?_ continuous_const
      show Continuous (fun B : Matrix (Fin d) (Fin d) ℝ => ∑ i : Fin d, B i i)
      refine continuous_finsetSum _ fun i _ => continuous_matrix_entry i i
    have hset : psdTraceOne d =
        ({B | B.IsHermitian} ∩ {B | ∀ x : Fin d → ℝ, 0 ≤ x ⬝ᵥ (B *ᵥ x)}) ∩
          {B | B.trace = 1} := by
      ext B
      simp only [psdTraceOne, Set.mem_ofPred_eq, Set.mem_inter_iff,
        Matrix.posSemidef_iff_dotProduct_mulVec, star_trivial]
    rw [hset]
    exact (h1.inter h2).inter h3
  exact (isCompact_matrixBox d).of_isClosed_subset hclosed hsub

/-- Sorted spectral decomposition of a real positive definite trace-1 matrix. -/
private theorem posDef_sorted_spectral {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (htr : A.trace = 1) :
    ∃ (Q : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → ℝ),
      Q ∈ orthSet d ∧
      Antitone lam ∧
      (∀ i, 0 < lam i) ∧
      (∀ i, lam i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∑ i : Fin d, lam i = 1) ∧
      (∏ i : Fin d, lam i = A.det) ∧
      (∀ x : Fin d → ℝ, x ⬝ᵥ (A *ᵥ x) = ∑ i : Fin d, lam i * ((Qᵀ *ᵥ x) i) ^ 2) := by
  have hH : A.IsHermitian := hA.1
  let σ : Equiv.Perm (Fin d) := Tuple.sortDesc hH.eigenvalues
  let lam : Fin d → ℝ := hH.eigenvalues ∘ σ
  let U : Matrix (Fin d) (Fin d) ℝ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  let Q : Matrix (Fin d) (Fin d) ℝ := U.submatrix id σ
  have hU_orth : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hQ_orth : Q ∈ orthSet d := by
    show Qᵀ * Q = 1
    ext i j
    have hmul : (Qᵀ * Q) i j = (Uᵀ * U) (σ i) (σ j) := by
      simp [Q, Matrix.mul_apply, Matrix.transpose_apply]
    rw [hmul, hU_orth, Matrix.one_apply, Matrix.one_apply]
    simp [σ.injective.eq_iff]
  have hlam_pos : ∀ i, 0 < lam i := fun i => hA.eigenvalues_pos (σ i)
  have hlam_sum : ∑ i : Fin d, lam i = 1 := by
    have h1 : (∑ i : Fin d, lam i) = ∑ i : Fin d, hH.eigenvalues i := Equiv.sum_comp σ hH.eigenvalues
    have h2 : A.trace = ∑ i : Fin d, hH.eigenvalues i := by
      simpa using hH.trace_eq_sum_eigenvalues
    rw [h1, ← h2, htr]
  have hlam_Icc : ∀ i, lam i ∈ Set.Icc (0 : ℝ) 1 := fun i =>
    ⟨(hlam_pos i).le, by
      have hle : lam i ≤ ∑ j : Fin d, lam j :=
        Finset.single_le_sum (fun j _ => (hlam_pos j).le) (Finset.mem_univ i)
      linarith⟩
  have hlam_prod : ∏ i : Fin d, lam i = A.det := by
    have h1 : (∏ i : Fin d, lam i) = ∏ i : Fin d, hH.eigenvalues i :=
      Equiv.prod_comp σ hH.eigenvalues
    have h2 : A.det = ∏ i : Fin d, hH.eigenvalues i := by
      simpa using hH.det_eq_prod_eigenvalues
    rw [h1, ← h2]
  have hA_eq : A = Q * Matrix.diagonal lam * Qᵀ := by
    have hspec := hH.spectral_theorem
    have hA_U : A = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hspec
    rw [hA_U]
    ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Q, Matrix.submatrix_apply,
      id_eq]
    exact (Equiv.sum_comp σ (fun k => U i k * hH.eigenvalues k * U j k)).symm
  have hquad : ∀ x : Fin d → ℝ, x ⬝ᵥ (A *ᵥ x) = ∑ i : Fin d, lam i * ((Qᵀ *ᵥ x) i) ^ 2 := by
    intro x
    rw [hA_eq]
    calc x ⬝ᵥ ((Q * Matrix.diagonal lam * Qᵀ) *ᵥ x)
        = x ⬝ᵥ (Q *ᵥ (Matrix.diagonal lam *ᵥ (Qᵀ *ᵥ x))) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = (Qᵀ *ᵥ x) ⬝ᵥ (Matrix.diagonal lam *ᵥ (Qᵀ *ᵥ x)) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = ∑ i : Fin d, lam i * ((Qᵀ *ᵥ x) i) ^ 2 := by
            simp only [dotProduct, Matrix.mulVec_diagonal]
            refine Finset.sum_congr rfl fun i _ => by ring
  exact ⟨Q, lam, hQ_orth, Tuple.antitone_sortDesc hH.eigenvalues, hlam_pos, hlam_Icc,
    hlam_sum, hlam_prod, hquad⟩

/-- Rank of the subspace `{v | ∀ i < r, (Qᵀ *ᵥ v) i = 0}` for an orthogonal matrix `Q` is `d - r`. -/
private theorem finrank_orthFlag {d r : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ orthSet d) :
    Module.finrank ℝ
      ({carrier := {v : Fin d → ℝ | ∀ i : Fin d, i.val < r → (Qᵀ *ᵥ v) i = 0},
        add_mem' := fun {a b} ha hb i hi => by
          rw [Matrix.mulVec_add, Pi.add_apply, ha i hi, hb i hi, add_zero],
        zero_mem' := fun i _ => by simp,
        smul_mem' := fun c {a} ha i hi => by
          rw [Matrix.mulVec_smul, Pi.smul_apply, ha i hi, smul_zero]} :
        Submodule ℝ (Fin d → ℝ)) = d - r := by
  let W : Submodule ℝ (Fin d → ℝ) :=
    { carrier := {v : Fin d → ℝ | ∀ i : Fin d, i.val < r → (Qᵀ *ᵥ v) i = 0}
      add_mem' := fun {a b} ha hb i hi => by
        rw [Matrix.mulVec_add, Pi.add_apply, ha i hi, hb i hi, add_zero]
      zero_mem' := fun i _ => by simp
      smul_mem' := fun c {a} ha i hi => by
        rw [Matrix.mulVec_smul, Pi.smul_apply, ha i hi, smul_zero] }
  have hQQ : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  let ι := {i : Fin d // r ≤ i.val}
  let toW : (ι → ℝ) →ₗ[ℝ] W :=
    { toFun := fun f => ⟨Q *ᵥ (fun i : Fin d => if h : r ≤ i.val then f ⟨i, h⟩ else 0), by
        intro i hi
        rw [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
        have hnot : ¬ r ≤ i.val := by omega
        simp [hnot]⟩
      map_add' := fun f g => by
        apply Subtype.ext
        change Q *ᵥ _ = Q *ᵥ _ + Q *ᵥ _
        rw [← Matrix.mulVec_add]
        congr 1; ext i; by_cases h : r ≤ i.val <;> simp [h]
      map_smul' := fun c f => by
        apply Subtype.ext
        change Q *ᵥ _ = c • (Q *ᵥ _)
        rw [← Matrix.mulVec_smul]
        congr 1; ext i; by_cases h : r ≤ i.val <;> simp [h] }
  let fromW : W →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun v j => (Qᵀ *ᵥ v.1) j.1
      map_add' := fun u v => by ext j; simp [Matrix.mulVec_add]
      map_smul' := fun c u => by ext j; simp [Matrix.mulVec_smul] }
  let e : (ι → ℝ) ≃ₗ[ℝ] W := LinearEquiv.ofLinearMap toW fromW
    (LinearMap.ext fun v => Subtype.ext <| funext fun i => by
      change (Q *ᵥ (fun k : Fin d => if r ≤ k.val then (Qᵀ *ᵥ v.1) k else 0)) i = v.1 i
      have heq : (fun k : Fin d => if r ≤ k.val then (Qᵀ *ᵥ v.1) k else 0) = Qᵀ *ᵥ v.1 := by
        ext k
        by_cases hk : r ≤ k.val
        · simp [hk]
        · simp [hk, v.2 k (by omega)]
      rw [heq, Matrix.mulVec_mulVec, hQQ, Matrix.one_mulVec])
    (LinearMap.ext fun f => funext fun j => by
      change (Qᵀ *ᵥ (Q *ᵥ (fun k : Fin d => if h : r ≤ k.val then f ⟨k, h⟩ else 0))) j.1 = f j
      rw [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
      simp [j.2])
  rw [← e.finrank_eq, Module.finrank_pi_fintype]
  simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  change Fintype.card {i : Fin d // r ≤ i.val} = d - r
  rw [Fintype.card_subtype]
  have himg : (Finset.univ.filter (fun i : Fin d => r ≤ i.val)).image Fin.val =
      Finset.Ico r d := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨hi, i.isLt⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨k, h2⟩, h1, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]

/-- **Barthe–Forster Boundary Vanishing Lemma:**
Under `StrictlyBalanced d u` (`2 ≤ d`), if a sequence of positive definite trace-1 matrices
`A m` converges to a singular limit `B₀` (`B₀.det = 0`), then `bartheObj u (A m)` has a
subsequence tending to `0`. -/
private theorem bartheObj_subseq_tendsto_zero {X : Type*} [Fintype X] [Nonempty X] {d : ℕ}
    (hd : 2 ≤ d) (u : X → Fin d → ℝ) (hu : ∀ x, u x ≠ 0) (hbal : StrictlyBalanced d u)
    (A : ℕ → Matrix (Fin d) (Fin d) ℝ) (hA_pd : ∀ m, (A m).PosDef)
    (hA_tr : ∀ m, (A m).trace = 1)
    {B₀ : Matrix (Fin d) (Fin d) ℝ}
    (hlim : Filter.Tendsto A Filter.atTop (nhds B₀)) (hdet0 : B₀.det = 0) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (fun m => bartheObj u (A (φ m))) Filter.atTop (nhds 0) := by
  classical
  let _ : FirstCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (FirstCountableTopology (Fin d → Fin d → ℝ))
  choose Q lam hQ_orth hlam_anti hlam_pos hlam_Icc hlam_sum hlam_prod hquad using
    fun m => posDef_sorted_spectral (hA_pd m) (hA_tr m)
  let Kpair : Set (Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ)) :=
    orthSet d ×ˢ Set.univ.pi (fun _ : Fin d => Set.Icc (0 : ℝ) 1)
  have hKpair : IsCompact Kpair :=
    (isCompact_orthSet d).prod (isCompact_univ_pi fun _ => isCompact_Icc)
  have hmem : ∀ m, (Q m, lam m) ∈ Kpair := fun m =>
    ⟨hQ_orth m, fun i _ => hlam_Icc m i⟩
  obtain ⟨⟨Q₀, lam₀⟩, ⟨hQ₀, hlam₀_Icc⟩, φ, hφ_mono, hφ_lim⟩ := hKpair.tendsto_subseq hmem
  have hQ_lim : Filter.Tendsto (fun m => Q (φ m)) Filter.atTop (nhds Q₀) :=
    (continuous_fst.tendsto _).comp hφ_lim
  have hlam_lim : Filter.Tendsto (fun m => lam (φ m)) Filter.atTop (nhds lam₀) :=
    (continuous_snd.tendsto _).comp hφ_lim
  have hlam₀_anti : Antitone lam₀ := by
    intro i j hij
    exact le_of_tendsto_of_tendsto' ((continuous_apply j).tendsto _ |>.comp hlam_lim)
      ((continuous_apply i).tendsto _ |>.comp hlam_lim) (fun m => hlam_anti (φ m) hij)
  have hlam₀_nn : ∀ i, 0 ≤ lam₀ i := fun i => (hlam₀_Icc i (Set.mem_univ i)).1
  have hdet_lim : Filter.Tendsto (fun m => (A (φ m)).det) Filter.atTop (nhds 0) := by
    have hcont : Continuous (Matrix.det : Matrix (Fin d) (Fin d) ℝ → ℝ) :=
      continuous_id.matrix_det
    have h := (hcont.tendsto B₀).comp (hlim.comp hφ_mono.tendsto_atTop)
    simpa only [Function.comp_def, hdet0] using h
  have hprod_lim : Filter.Tendsto (fun m => ∏ i : Fin d, lam (φ m) i) Filter.atTop
      (nhds (∏ i : Fin d, lam₀ i)) :=
    tendsto_finsetProd _ fun i _ => ((continuous_apply i).tendsto _).comp hlam_lim
  have hprod0 : ∏ i : Fin d, lam₀ i = 0 := by
    have heq : (fun m => ∏ i : Fin d, lam (φ m) i) = fun m => (A (φ m)).det := by
      ext m; exact hlam_prod (φ m)
    rw [heq] at hprod_lim
    exact tendsto_nhds_unique hprod_lim hdet_lim
  have hlam₀_last : lam₀ ⟨d - 1, by omega⟩ = 0 := by
    rcases Finset.prod_eq_zero_iff.mp hprod0 with ⟨i, _, hi⟩
    have h1 : 0 ≤ lam₀ ⟨d - 1, by omega⟩ := hlam₀_nn _
    have h2 : lam₀ ⟨d - 1, by omega⟩ ≤ lam₀ i := hlam₀_anti (Fin.mk_le_mk.mpr (by omega))
    linarith
  -- For each `x`, pick the smallest index `k x` with `(Q₀ᵀ *ᵥ u x) (k x) ≠ 0`.
  have hQ₀Q₀ : Q₀ * Q₀ᵀ = 1 := mul_eq_one_comm.mp hQ₀
  have hne_set : ∀ x : X,
      (Finset.univ.filter (fun i : Fin d => (Q₀ᵀ *ᵥ u x) i ≠ 0)).Nonempty := by
    intro x
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hz : Q₀ᵀ *ᵥ u x = 0 := by
      ext i
      by_contra hne
      have hi : i ∈ Finset.univ.filter (fun i : Fin d => (Q₀ᵀ *ᵥ u x) i ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      rw [hempty] at hi
      exact Finset.notMem_empty i hi
    have hux : u x = 0 := by
      calc u x = (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ u x := (Matrix.one_mulVec _).symm
        _ = (Q₀ * Q₀ᵀ) *ᵥ u x := by rw [hQ₀Q₀]
        _ = Q₀ *ᵥ (Q₀ᵀ *ᵥ u x) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hz, Matrix.mulVec_zero]
    exact hu x hux
  let k : X → Fin d := fun x =>
    (Finset.univ.filter (fun i : Fin d => (Q₀ᵀ *ᵥ u x) i ≠ 0)).min' (hne_set x)
  have hk_ne : ∀ x : X, (Q₀ᵀ *ᵥ u x) (k x) ≠ 0 := fun x =>
    (Finset.mem_filter.mp (Finset.min'_mem _ (hne_set x))).2
  have hk_min : ∀ (x : X) (i : Fin d), i < k x → (Q₀ᵀ *ᵥ u x) i = 0 := by
    intro x i hi
    by_contra hne
    have hle : k x ≤ i := Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
    exact not_lt_of_ge hle hi
  -- Strict balance of `m i := |{x | k x = i}|`.
  let cnt : Fin d → ℕ := fun i => (Finset.univ.filter (fun x : X => k x = i)).card
  have hcnt_sum : ∑ i : Fin d, cnt i = Fintype.card X := by
    simpa [cnt] using (Finset.card_eq_sum_card_fiberwise
      (f := k) (s := Finset.univ) (t := Finset.univ) (fun x _ => Finset.mem_univ (k x))).symm
  have hcnt_bal : ∀ r : ℕ, 1 ≤ r → r < d →
      r * Fintype.card X < d * ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < r), cnt i := by
    intro r hr1 hrd
    let W : Submodule ℝ (Fin d → ℝ) :=
      { carrier := {v : Fin d → ℝ | ∀ i : Fin d, i.val < r → (Q₀ᵀ *ᵥ v) i = 0}
        add_mem' := fun {a b} ha hb i hi => by
          rw [Matrix.mulVec_add, Pi.add_apply, ha i hi, hb i hi, add_zero]
        zero_mem' := fun i _ => by simp
        smul_mem' := fun c {a} ha i hi => by
          rw [Matrix.mulVec_smul, Pi.smul_apply, ha i hi, smul_zero] }
    have hW_rank : Module.finrank ℝ W = d - r := finrank_orthFlag hQ₀
    have hW_bal := hbal W (by omega) (by omega)
    rw [hW_rank] at hW_bal
    have hmem_W : ∀ x : X, u x ∈ W ↔ r ≤ (k x).val := fun x => by
      constructor
      · intro hW
        by_contra hlt
        exact hk_ne x (hW (k x) (by omega))
      · intro hge i hi
        exact hk_min x i (Fin.lt_def.mpr (lt_of_lt_of_le hi hge))
    have hW_card : (Finset.univ.filter (fun x : X => u x ∈ W)).card =
        (Finset.univ.filter (fun x : X => r ≤ (k x).val)).card := by
      congr 1; ext x; simp [hmem_W]
    have hlt_card : (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < r), cnt i) =
        (Finset.univ.filter (fun x : X => (k x).val < r)).card := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (f := k)
        (s := Finset.univ.filter (fun x : X => (k x).val < r))
        (t := Finset.univ.filter (fun i : Fin d => i.val < r))
        (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
      rw [hfib]
      refine Finset.sum_congr rfl fun i hi => ?_
      dsimp only [cnt]
      congr 1; ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hir : i.val < r := (Finset.mem_filter.mp hi).2
      constructor
      · intro h; exact ⟨h ▸ hir, h⟩
      · rintro ⟨_, h⟩; exact h
    have hpart : (Finset.univ.filter (fun x : X => (k x).val < r)).card +
        (Finset.univ.filter (fun x : X => r ≤ (k x).val)).card = Fintype.card X := by
      have hdisj : Disjoint (Finset.univ.filter (fun x : X => (k x).val < r))
          (Finset.univ.filter (fun x : X => r ≤ (k x).val)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
        omega
      have hunion : Finset.univ.filter (fun x : X => (k x).val < r) ∪
          Finset.univ.filter (fun x : X => r ≤ (k x).val) = Finset.univ := by
        ext x
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        omega
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    rw [hW_card] at hW_bal
    rw [hlt_card]
    have h1 : (d - r) * Fintype.card X + r * Fintype.card X = d * Fintype.card X := by
      rw [← add_mul, Nat.sub_add_cancel hrd.le]
    have h2 : d * (Finset.univ.filter (fun x : X => (k x).val < r)).card +
        d * (Finset.univ.filter (fun x : X => r ≤ (k x).val)).card = d * Fintype.card X := by
      rw [← mul_add, hpart]
    omega
  -- Uniform positive lower bound `δ` on `((Q (φ m))ᵀ *ᵥ u x) (k x) ^ 2` for large `m`.
  let δ : ℝ := (1 / 2) * Finset.univ.inf' Finset.univ_nonempty
    (fun x : X => ((Q₀ᵀ *ᵥ u x) (k x)) ^ 2)
  have hδ_pos : 0 < δ := by
    have hinf : 0 < Finset.univ.inf' Finset.univ_nonempty
        (fun x : X => ((Q₀ᵀ *ᵥ u x) (k x)) ^ 2) :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun x _ => sq_pos_of_ne_zero (hk_ne x)
    dsimp only [δ]
    linarith
  have hev_all : ∀ᶠ m in Filter.atTop, ∀ x : X, δ ≤ ((Q (φ m))ᵀ *ᵥ u x) (k x) ^ 2 := by
    rw [Filter.eventually_all]
    intro x
    have hlt : δ < ((Q₀ᵀ *ᵥ u x) (k x)) ^ 2 := by
      have hle : Finset.univ.inf' Finset.univ_nonempty
          (fun x' : X => ((Q₀ᵀ *ᵥ u x') (k x')) ^ 2) ≤ ((Q₀ᵀ *ᵥ u x) (k x)) ^ 2 :=
        Finset.inf'_le _ (Finset.mem_univ x)
      have hpos : 0 < ((Q₀ᵀ *ᵥ u x) (k x)) ^ 2 := sq_pos_of_ne_zero (hk_ne x)
      dsimp only [δ]
      linarith
    have htend : Filter.Tendsto (fun m => ((Q (φ m))ᵀ *ᵥ u x) (k x) ^ 2) Filter.atTop
        (nhds (((Q₀ᵀ *ᵥ u x) (k x)) ^ 2)) := by
      have hcont : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ => ((Mᵀ *ᵥ u x) (k x)) ^ 2) := by
        refine Continuous.pow ?_ 2
        show Continuous (fun M : Matrix (Fin d) (Fin d) ℝ => ∑ j : Fin d, M j (k x) * u x j)
        refine continuous_finsetSum _ fun j _ => ?_
        exact (continuous_matrix_entry j (k x)).mul continuous_const
      exact (hcont.tendsto Q₀).comp hQ_lim
    exact (htend.eventually (lt_mem_nhds hlt)).mono fun m hm => hm.le
  -- Bound `0 ≤ bartheObj u (A (φ m)) ≤ (d / δ^(d * |X|)) * lam (φ m) (d - 1)` eventually.
  let Cconst : ℝ := (d : ℝ) / δ ^ (d * Fintype.card X)
  have hev_bound : ∀ᶠ m in Filter.atTop,
      bartheObj u (A (φ m)) ≤ Cconst * lam (φ m) ⟨d - 1, by omega⟩ := by
    refine hev_all.mono fun m hm => ?_
    have hdenom_ge : δ ^ Fintype.card X * ∏ i : Fin d, lam (φ m) i ^ cnt i ≤
        ∏ x : X, u x ⬝ᵥ (A (φ m) *ᵥ u x) := by
      have hterm : ∀ x : X, δ * lam (φ m) (k x) ≤ u x ⬝ᵥ (A (φ m) *ᵥ u x) := fun x => by
        rw [hquad (φ m) (u x)]
        have h1 : lam (φ m) (k x) * ((Q (φ m))ᵀ *ᵥ u x) (k x) ^ 2 ≤
            ∑ i : Fin d, lam (φ m) i * ((Q (φ m))ᵀ *ᵥ u x) i ^ 2 :=
          Finset.single_le_sum
            (fun i _ => mul_nonneg (hlam_pos (φ m) i).le (sq_nonneg _)) (Finset.mem_univ (k x))
        have h2 : δ * lam (φ m) (k x) ≤ lam (φ m) (k x) * ((Q (φ m))ᵀ *ᵥ u x) (k x) ^ 2 := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (hm x) (hlam_pos (φ m) (k x)).le
        exact h2.trans h1
      calc δ ^ Fintype.card X * ∏ i : Fin d, lam (φ m) i ^ cnt i
          = (∏ _x : X, δ) * ∏ x : X, lam (φ m) (k x) := by
              congr 1
              · simp
              · symm
                rw [← Finset.prod_fiberwise_of_maps_to
                  (g := k) (s := Finset.univ) (t := Finset.univ) (fun x _ => Finset.mem_univ _)]
                refine Finset.prod_congr rfl fun i _ => ?_
                have hconst : (∏ x ∈ Finset.univ.filter (fun x : X => k x = i), lam (φ m) (k x)) =
                    ∏ _x ∈ Finset.univ.filter (fun x : X => k x = i), lam (φ m) i :=
                  Finset.prod_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
                rw [hconst, Finset.prod_const]
        _ = ∏ x : X, (δ * lam (φ m) (k x)) := by rw [← Finset.prod_mul_distrib]
        _ ≤ ∏ x : X, u x ⬝ᵥ (A (φ m) *ᵥ u x) :=
            Finset.prod_le_prod₀ (fun x _ => mul_nonneg hδ_pos.le (hlam_pos (φ m) (k x)).le)
              (fun x _ => hterm x)
    have hdenom_pow : δ ^ (d * Fintype.card X) * ∏ i : Fin d, lam (φ m) i ^ (d * cnt i) ≤
        (∏ x : X, u x ⬝ᵥ (A (φ m) *ᵥ u x)) ^ d := by
      have hpow := pow_le_pow_left₀
        (mul_nonneg (pow_nonneg hδ_pos.le _)
          (Finset.prod_nonneg fun i _ => pow_nonneg (hlam_pos (φ m) i).le _))
        hdenom_ge d
      have hrew : (δ ^ Fintype.card X * ∏ i : Fin d, lam (φ m) i ^ cnt i) ^ d =
          δ ^ (d * Fintype.card X) * ∏ i : Fin d, lam (φ m) i ^ (d * cnt i) := by
        rw [mul_pow, ← pow_mul, mul_comm (Fintype.card X) d, ← Finset.prod_pow]
        congr 1
        refine Finset.prod_congr rfl fun i _ => by rw [← pow_mul, mul_comm]
      linarith
    have hlam0_ge : (1 : ℝ) / d ≤ lam (φ m) ⟨0, by omega⟩ := by
      have h1 : (1 : ℝ) = ∑ i : Fin d, lam (φ m) i := (hlam_sum (φ m)).symm
      have h2 : (∑ i : Fin d, lam (φ m) i) ≤ ∑ _i : Fin d, lam (φ m) ⟨0, by omega⟩ :=
        Finset.sum_le_sum fun i _ => hlam_anti (φ m) (Fin.mk_le_mk.mpr (Nat.zero_le i.val))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
      have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
      rw [div_le_iff₀ hdpos]
      linarith
    have hratio := prod_pow_le_ratio_of_antitone hd (lam (φ m)) (hlam_pos (φ m)) (hlam_anti (φ m))
      cnt hcnt_sum hcnt_bal
    have hnum_eq : (A (φ m)).det ^ Fintype.card X = ∏ i : Fin d, lam (φ m) i ^ Fintype.card X := by
      rw [← hlam_prod (φ m), Finset.prod_pow]
    have hdenom_pos : 0 < (∏ x : X, u x ⬝ᵥ (A (φ m) *ᵥ u x)) ^ d :=
      pow_pos (Finset.prod_pos fun x _ => (hA_pd (φ m)).dotProduct_mulVec_pos (hu x)) d
    have hδd_pos : 0 < δ ^ (d * Fintype.card X) := pow_pos hδ_pos _
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    unfold bartheObj
    rw [div_le_iff₀ hdenom_pos, hnum_eq]
    have hstep1 : (∏ i : Fin d, lam (φ m) i ^ Fintype.card X) * ((1 : ℝ) / d) ≤
        (∏ i : Fin d, lam (φ m) i ^ (d * cnt i)) * lam (φ m) ⟨d - 1, by omega⟩ := by
      have hnn : 0 ≤ ∏ i : Fin d, lam (φ m) i ^ Fintype.card X :=
        Finset.prod_nonneg fun i _ => pow_nonneg (hlam_pos (φ m) i).le _
      exact (mul_le_mul_of_nonneg_left hlam0_ge hnn).trans hratio
    have hstep2 : (∏ i : Fin d, lam (φ m) i ^ Fintype.card X) ≤
        (d : ℝ) * (∏ i : Fin d, lam (φ m) i ^ (d * cnt i)) * lam (φ m) ⟨d - 1, by omega⟩ := by
      have := mul_le_mul_of_nonneg_left hstep1 hd_pos.le
      have hcancel : (d : ℝ) * ((∏ i : Fin d, lam (φ m) i ^ Fintype.card X) * ((1 : ℝ) / d)) =
          ∏ i : Fin d, lam (φ m) i ^ Fintype.card X := by field_simp
      linarith
    have hstep3 : δ ^ (d * Fintype.card X) * (∏ i : Fin d, lam (φ m) i ^ Fintype.card X) ≤
        (d : ℝ) * (∏ x : X, u x ⬝ᵥ (A (φ m) *ᵥ u x)) ^ d * lam (φ m) ⟨d - 1, by omega⟩ := by
      calc δ ^ (d * Fintype.card X) * (∏ i : Fin d, lam (φ m) i ^ Fintype.card X)
          ≤ δ ^ (d * Fintype.card X) *
              ((d : ℝ) * (∏ i : Fin d, lam (φ m) i ^ (d * cnt i)) * lam (φ m) ⟨d - 1, by omega⟩) :=
            mul_le_mul_of_nonneg_left hstep2 hδd_pos.le
        _ = (d : ℝ) * (δ ^ (d * Fintype.card X) * ∏ i : Fin d, lam (φ m) i ^ (d * cnt i)) *
              lam (φ m) ⟨d - 1, by omega⟩ := by ring
        _ ≤ (d : ℝ) * (∏ x : X, u x ⬝ᵥ (A (φ m) *ᵥ u x)) ^ d * lam (φ m) ⟨d - 1, by omega⟩ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hdenom_pow hd_pos.le) (hlam_pos (φ m) _).le
    have hdiv := div_le_div_of_nonneg_right hstep3 hδd_pos.le
    have hL : δ ^ (d * Fintype.card X) * (∏ i : Fin d, lam (φ m) i ^ Fintype.card X) /
        δ ^ (d * Fintype.card X) = ∏ i : Fin d, lam (φ m) i ^ Fintype.card X := by
      field_simp
    have hR : (d : ℝ) * (∏ x : X, u x ⬝ᵥ (A (φ m) *ᵥ u x)) ^ d * lam (φ m) ⟨d - 1, by omega⟩ /
        δ ^ (d * Fintype.card X) =
        Cconst * lam (φ m) ⟨d - 1, by omega⟩ * (∏ x : X, u x ⬝ᵥ (A (φ m) *ᵥ u x)) ^ d := by
      dsimp only [Cconst]; ring
    linarith
  have hnonneg : ∀ᶠ m in Filter.atTop, (0 : ℝ) ≤ bartheObj u (A (φ m)) :=
    Filter.Eventually.of_forall fun m => by
      unfold bartheObj
      exact div_nonneg (pow_nonneg (hA_pd (φ m)).det_pos.le _)
        (pow_nonneg (Finset.prod_nonneg fun x _ => ((hA_pd (φ m)).dotProduct_mulVec_pos (hu x)).le) _)
  have hupper_lim : Filter.Tendsto (fun m => Cconst * lam (φ m) ⟨d - 1, by omega⟩)
      Filter.atTop (nhds 0) := by
    have h1 := ((continuous_apply (⟨d - 1, by omega⟩ : Fin d)).tendsto lam₀).comp hlam_lim
    simpa [hlam₀_last] using tendsto_const_nhds.mul h1
  exact ⟨φ, hφ_mono, squeeze_zero' hnonneg hev_bound hupper_lim⟩

/-- **Existence of a Positive-Definite Barthe–Forster Maximizer:**
Under `StrictlyBalanced d u` (`2 ≤ d`), `bartheObj u` attains a global maximum over all positive
definite matrices at some `B_max` with `B_max.PosDef` and `B_max.trace = 1`. -/
private theorem exists_barthe_maximizer {X : Type*} [Fintype X] [Nonempty X] {d : ℕ}
    (hd : 2 ≤ d) (u : X → Fin d → ℝ) (hu : ∀ x, u x ≠ 0) (hbal : StrictlyBalanced d u) :
    ∃ B : Matrix (Fin d) (Fin d) ℝ,
      B.PosDef ∧ B.trace = 1 ∧ ∀ A : Matrix (Fin d) (Fin d) ℝ, A.PosDef → bartheObj u A ≤ bartheObj u B := by
  classical
  let ψ : Matrix (Fin d) (Fin d) ℝ → ℝ := fun B => if B.PosDef then bartheObj u B else 0
  have hψ_nn : ∀ B, 0 ≤ ψ B := fun B => by
    dsimp only [ψ]
    split_ifs with h
    · unfold bartheObj
      exact div_nonneg (pow_nonneg h.det_pos.le _)
        (pow_nonneg (Finset.prod_nonneg fun x _ => (h.dotProduct_mulVec_pos (hu x)).le) _)
    · exact le_rfl
  -- Prove `ContinuousOn ψ (psdTraceOne d)` via sequential continuity on the subtype.
  have hcont : ContinuousOn ψ (psdTraceOne d) := by
    let _ : FirstCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
      inferInstanceAs (FirstCountableTopology (Fin d → Fin d → ℝ))
    rw [continuousOn_iff_continuous_domRestrict]
    rw [continuous_iff_seqContinuous]
    intro seq B₀ hseq
    have hseq_val : Filter.Tendsto (fun m => (seq m).1) Filter.atTop (nhds B₀.1) :=
      (continuous_subtype_val.tendsto B₀).comp hseq
    by_cases hpd₀ : B₀.1.PosDef
    · have hdet_pos : 0 < B₀.1.det := hpd₀.det_pos
      have hdet_lim : Filter.Tendsto (fun m => (seq m).1.det) Filter.atTop (nhds B₀.1.det) :=
        ((continuous_id.matrix_det).tendsto B₀.1).comp hseq_val
      have hev_pd : ∀ᶠ m in Filter.atTop, (seq m).1.PosDef :=
        (hdet_lim.eventually (lt_mem_nhds hdet_pos)).mono fun m hm =>
          (seq m).2.1.posDef_iff_det_ne_zero.mpr hm.ne'
      have hdenom_pos : 0 < (∏ x : X, u x ⬝ᵥ (B₀.1 *ᵥ u x)) ^ d :=
        pow_pos (Finset.prod_pos fun x _ => hpd₀.dotProduct_mulVec_pos (hu x)) d
      have hnum_lim : Filter.Tendsto (fun m => (seq m).1.det ^ Fintype.card X)
          Filter.atTop (nhds (B₀.1.det ^ Fintype.card X)) :=
        hdet_lim.pow _
      have hdenom_lim : Filter.Tendsto (fun m => (∏ x : X, u x ⬝ᵥ ((seq m).1 *ᵥ u x)) ^ d)
          Filter.atTop (nhds ((∏ x : X, u x ⬝ᵥ (B₀.1 *ᵥ u x)) ^ d)) := by
        refine (tendsto_finsetProd _ fun x _ => ?_).pow d
        have hcont_q : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ => u x ⬝ᵥ (M *ᵥ u x)) := by
          show Continuous (fun M : Matrix (Fin d) (Fin d) ℝ =>
            ∑ i : Fin d, u x i * ∑ j : Fin d, M i j * u x j)
          refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
          refine continuous_finsetSum _ fun j _ =>
            (continuous_matrix_entry i j).mul continuous_const
        exact (hcont_q.tendsto B₀.1).comp hseq_val
      have hobj_lim : Filter.Tendsto (fun m => bartheObj u (seq m).1) Filter.atTop
          (nhds (bartheObj u B₀.1)) :=
        hnum_lim.div hdenom_lim hdenom_pos.ne'
      have hev_eq : ((psdTraceOne d).domRestrict ψ ∘ seq) =ᶠ[Filter.atTop]
          (fun m => bartheObj u (seq m).1) :=
        hev_pd.mono fun m hm => by simp [Set.domRestrict, ψ, hm]
      simpa [Set.domRestrict, ψ, hpd₀] using hobj_lim.congr' hev_eq.symm
    · have hdet0 : B₀.1.det = 0 := by
        by_contra hne
        exact hpd₀ (B₀.2.1.posDef_iff_det_ne_zero.mpr hne)
      have hval0 : (psdTraceOne d).domRestrict ψ B₀ = 0 := by simp [Set.domRestrict, ψ, hpd₀]
      rw [hval0]
      by_contra hnot
      rw [Metric.tendsto_atTop] at hnot
      push Not at hnot
      rcases hnot with ⟨ε, hε, hfreq⟩
      have hfreq' : ∃ᶠ m in Filter.atTop, ε ≤ ψ (seq m).1 := by
        rw [Filter.frequently_atTop]
        intro N
        rcases hfreq N with ⟨m, hm, hdist⟩
        refine ⟨m, hm, ?_⟩
        rw [Real.dist_eq, sub_zero] at hdist
        change ε ≤ |ψ (seq m).1| at hdist
        rwa [abs_of_nonneg (hψ_nn (seq m).1)] at hdist
      obtain ⟨τ, hτ_mono, hτ_ge⟩ := Filter.extraction_of_frequently_atTop hfreq'
      have hτ_pd : ∀ m, (seq (τ m)).1.PosDef := by
        intro m
        by_contra hnp
        have h0 : ψ (seq (τ m)).1 = 0 := by simp [ψ, hnp]
        have := hτ_ge m
        linarith
      have hτ_lim : Filter.Tendsto (fun m => (seq (τ m)).1) Filter.atTop (nhds B₀.1) :=
        hseq_val.comp hτ_mono.tendsto_atTop
      obtain ⟨φ, _, hφ_zero⟩ := bartheObj_subseq_tendsto_zero hd u hu hbal
        (fun m => (seq (τ m)).1) hτ_pd (fun m => (seq (τ m)).2.2) hτ_lim hdet0
      have hge_sub : ∀ m, ε ≤ bartheObj u (seq (τ (φ m))).1 := fun m => by
        have h1 := hτ_ge (φ m)
        simpa [ψ, hτ_pd (φ m)] using h1
      have hle0 : ε ≤ 0 := ge_of_tendsto' hφ_zero hge_sub
      linarith
  -- Apply extreme value theorem on compact nonempty `psdTraceOne d`.
  let Binit : Matrix (Fin d) (Fin d) ℝ := ((d : ℝ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hBinit_pd : Binit.PosDef := Matrix.PosDef.one.smul (inv_pos.mpr hd_pos)
  have hBinit_tr : Binit.trace = 1 := by
    simp [Binit, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, inv_mul_cancel₀ hd_pos.ne']
  have hBinit_mem : Binit ∈ psdTraceOne d := ⟨hBinit_pd.posSemidef, hBinit_tr⟩
  obtain ⟨B, hB_mem, hB_max⟩ := (isCompact_psdTraceOne d).exists_isMaxOn ⟨Binit, hBinit_mem⟩ hcont
  have hBinit_pos : 0 < bartheObj u Binit := by
    unfold bartheObj
    exact div_pos (pow_pos hBinit_pd.det_pos _)
      (pow_pos (Finset.prod_pos fun x _ => hBinit_pd.dotProduct_mulVec_pos (hu x)) _)
  have hB_pd : B.PosDef := by
    by_contra hnp
    have h1 : ψ Binit ≤ ψ B := hB_max hBinit_mem
    simp only [ψ, hBinit_pd, ↓reduceIte, hnp] at h1
    linarith
  refine ⟨B, hB_pd, hB_mem.2, fun A hA => ?_⟩
  -- Scale invariance: `bartheObj u A = bartheObj u ((A.trace)⁻¹ • A) ≤ bartheObj u B`.
  have hAtr_pos : 0 < A.trace := by
    rw [hA.1.trace_eq_sum_eigenvalues]
    exact Finset.sum_pos (fun i _ => hA.eigenvalues_pos i)
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let c : ℝ := A.trace⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hAtr_pos
  have hcA_pd : (c • A).PosDef := hA.smul hc_pos
  have hcA_tr : (c • A).trace = 1 := by
    simp [c, Matrix.trace_smul, inv_mul_cancel₀ hAtr_pos.ne']
  have hscale : bartheObj u (c • A) = bartheObj u A := by
    unfold bartheObj
    rw [Matrix.det_smul, Fintype.card_fin, mul_pow, ← pow_mul]
    have hprod : (∏ x : X, u x ⬝ᵥ ((c • A) *ᵥ u x)) =
        c ^ Fintype.card X * ∏ x : X, u x ⬝ᵥ (A *ᵥ u x) := by
      have hterm : ∀ x : X, u x ⬝ᵥ ((c • A) *ᵥ u x) = c * (u x ⬝ᵥ (A *ᵥ u x)) := fun x => by
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    rw [hprod, mul_pow, ← pow_mul, mul_comm (Fintype.card X) d]
    have hc_ne : c ^ (d * Fintype.card X) ≠ 0 := pow_ne_zero _ hc_pos.ne'
    exact mul_div_mul_left _ _ hc_ne
  have hle := hB_max ⟨hcA_pd.posSemidef, hcA_tr⟩
  simpa [ψ, hcA_pd, hB_pd, hscale] using hle

/-- **First-Order Optimality → Exact Isotropy:**
At any positive-definite maximizer `B` of `bartheObj u`, factoring `B = C * Cᵀ` puts the
normalized vectors `w x = (Cᵀ u x) / ‖Cᵀ u x‖` in exact isotropic position. -/
private theorem isotropic_of_barthe_maximizer {X : Type*} [Fintype X] [Nonempty X] {d : ℕ}
    (hd : 1 ≤ d) (u : X → Fin d → ℝ) (hu : ∀ x, u x ≠ 0)
    (B : Matrix (Fin d) (Fin d) ℝ) (hB : B.PosDef)
    (hmax : ∀ A : Matrix (Fin d) (Fin d) ℝ, A.PosDef → bartheObj u A ≤ bartheObj u B) :
    ∃ (w : X → Fin d → ℝ) (T : (Fin d → ℝ) → (Fin d → ℝ)) (α : X → ℝ),
      (∀ x, 0 < α x) ∧
      (∀ x, ∑ i : Fin d, w x i ^ 2 = 1) ∧
      (∀ z : Fin d → ℝ,
        ∑ x : X, (∑ i : Fin d, w x i * z i) ^ 2 =
          ((Fintype.card X : ℝ) / d) * ∑ i : Fin d, z i ^ 2) ∧
      (∀ (x : X) (v : Fin d → ℝ),
        ∑ i : Fin d, w x i * T v i = α x * ∑ j : Fin d, u x j * v j) := by
  have hH : B.IsHermitian := hB.1
  let U : Matrix (Fin d) (Fin d) ℝ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  let lam : Fin d → ℝ := hH.eigenvalues
  have hlam_pos : ∀ i, 0 < lam i := hB.eigenvalues_pos
  have hU_orth : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hUU : U * Uᵀ = 1 := mul_eq_one_comm.mp hU_orth
  let C : Matrix (Fin d) (Fin d) ℝ := U * Matrix.diagonal (fun i => Real.sqrt (lam i))
  let Cinv : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (fun i => (Real.sqrt (lam i))⁻¹) * Uᵀ
  have hCCinv : C * Cinv = 1 := by
    dsimp only [C, Cinv]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
    have hdiag : Matrix.diagonal (fun i => Real.sqrt (lam i) * (Real.sqrt (lam i))⁻¹) = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [mul_inv_cancel₀ (Real.sqrt_pos.mpr (hlam_pos i)).ne']
      · simp [hij]
    rw [hdiag, Matrix.one_mul, hUU]
  have hCinvC : Cinv * C = 1 := mul_eq_one_comm.mp hCCinv
  have hB_eq : B = C * Cᵀ := by
    have hspec := hH.spectral_theorem
    have hB_U : B = U * Matrix.diagonal lam * Uᵀ := by
      simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hspec
    rw [hB_U]
    calc U * Matrix.diagonal lam * Uᵀ
        = U * (Matrix.diagonal (fun i => Real.sqrt (lam i)) *
            Matrix.diagonal (fun i => Real.sqrt (lam i))) * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            have hsq : (fun i => Real.sqrt (lam i) * Real.sqrt (lam i)) = lam := by
              ext i; exact Real.mul_self_sqrt (hlam_pos i).le
            rw [hsq]
      _ = C * Cᵀ := by
            simp only [C, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
  -- Define `p x = Cᵀ *ᵥ u x`, `α x = 1 / ‖p x‖`, `w x = α x • p x`, `T v = Cinv *ᵥ v`.
  let p : X → Fin d → ℝ := fun x => Cᵀ *ᵥ u x
  have hp_sq : ∀ x, ∑ i : Fin d, p x i ^ 2 = u x ⬝ᵥ (B *ᵥ u x) := fun x => by
    rw [hB_eq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simp only [dotProduct, p, sq]
  have hp_pos : ∀ x, 0 < ∑ i : Fin d, p x i ^ 2 := fun x => by
    rw [hp_sq x]
    exact hB.dotProduct_mulVec_pos (hu x)
  let α : X → ℝ := fun x => (Real.sqrt (∑ i : Fin d, p x i ^ 2))⁻¹
  let w : X → Fin d → ℝ := fun x i => α x * p x i
  let T : (Fin d → ℝ) → (Fin d → ℝ) := fun v => Cinv *ᵥ v
  have hα_pos : ∀ x, 0 < α x := fun x => inv_pos.mpr (Real.sqrt_pos.mpr (hp_pos x))
  have hw_unit : ∀ x, ∑ i : Fin d, w x i ^ 2 = 1 := fun x => by
    have h1 : (∑ i : Fin d, w x i ^ 2) = α x ^ 2 * ∑ i : Fin d, p x i ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by dsimp [w]; ring
    rw [h1]
    dsimp only [α]
    rw [inv_pow, Real.sq_sqrt (hp_pos x).le, inv_mul_cancel₀ (hp_pos x).ne']
  have hinner : ∀ (x : X) (v : Fin d → ℝ),
      ∑ i : Fin d, w x i * T v i = α x * ∑ j : Fin d, u x j * v j := by
    intro x v
    calc (∑ i : Fin d, w x i * T v i)
        = α x * (p x ⬝ᵥ T v) := by
            unfold dotProduct
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by dsimp [w]; ring
      _ = α x * ((Cᵀ *ᵥ u x) ⬝ᵥ (Cinv *ᵥ v)) := rfl
      _ = α x * (u x ⬝ᵥ (C *ᵥ (Cinv *ᵥ v))) := by
            congr 1
            rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
      _ = α x * (u x ⬝ᵥ v) := by
            rw [Matrix.mulVec_mulVec, hCCinv, Matrix.one_mulVec]
      _ = α x * ∑ j : Fin d, u x j * v j := rfl
  -- Prove isotropy via rank-one perturbation `B_t = C * (1 + t • z zᵀ) * Cᵀ`.
  have hiso : ∀ z : Fin d → ℝ,
      ∑ x : X, (∑ i : Fin d, w x i * z i) ^ 2 =
        ((Fintype.card X : ℝ) / d) * ∑ i : Fin d, z i ^ 2 := by
    intro z
    let nz : ℝ := ∑ i : Fin d, z i ^ 2
    let c : X → ℝ := fun x => (∑ i : Fin d, w x i * z i) ^ 2
    let f : ℝ → ℝ := fun t => (1 + t * nz) ^ Fintype.card X - (∏ x : X, (1 + t * c x)) ^ d
    have hf0 : f 0 = 0 := by simp [f]
    -- Show `f t ≤ 0` for all `|t| < 1 / (nz + 1)`.
    let δ : ℝ := (nz + 1)⁻¹
    have hδ_pos : 0 < δ := inv_pos.mpr (by positivity)
    have hlocal : IsLocalMax f 0 := by
      rw [IsLocalMax, IsMaxFilter, Filter.eventually_iff_exists_mem]
      refine ⟨Metric.ball (0 : ℝ) δ, Metric.ball_mem_nhds 0 hδ_pos, fun t ht => ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      have htnz : |t| * nz < 1 := by
        have hnz_nn : 0 ≤ nz := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have h1 : |t| * (nz + 1) < 1 := by
          have := mul_lt_mul_of_pos_right ht (show 0 < nz + 1 by linarith)
          rwa [inv_mul_cancel₀ (by linarith : nz + 1 ≠ 0)] at this
        nlinarith [abs_nonneg t]
      let Bt : Matrix (Fin d) (Fin d) ℝ := C * (1 + t • Matrix.vecMulVec z z) * Cᵀ
      have hBt_herm : Bt.IsHermitian := by
        show Btᴴ = Bt
        rw [Matrix.conjTranspose_eq_transpose_of_trivial]
        calc Btᵀ = (C * (1 + t • Matrix.vecMulVec z z) * Cᵀ)ᵀ := rfl
          _ = Cᵀᵀ * (C * (1 + t • Matrix.vecMulVec z z))ᵀ := Matrix.transpose_mul _ _
          _ = C * ((1 + t • Matrix.vecMulVec z z)ᵀ * Cᵀ) := by
              rw [Matrix.transpose_transpose, Matrix.transpose_mul]
          _ = C * (1 + t • Matrix.vecMulVec z z) * Cᵀ := by
              simp only [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
                Matrix.transpose_vecMulVec]
              simp only [C, Matrix.mul_assoc]
      have hBt_quad : ∀ y : Fin d → ℝ,
          y ⬝ᵥ (Bt *ᵥ y) = (Cᵀ *ᵥ y) ⬝ᵥ (Cᵀ *ᵥ y) + t * ((Cᵀ *ᵥ y) ⬝ᵥ z) ^ 2 := fun y => by
        dsimp only [Bt]
        calc y ⬝ᵥ ((C * (1 + t • Matrix.vecMulVec z z) * Cᵀ) *ᵥ y)
            = y ⬝ᵥ (C *ᵥ ((1 + t • Matrix.vecMulVec z z) *ᵥ (Cᵀ *ᵥ y))) := by
                rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
          _ = (Cᵀ *ᵥ y) ⬝ᵥ ((1 + t • Matrix.vecMulVec z z) *ᵥ (Cᵀ *ᵥ y)) := by
                rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
          _ = (Cᵀ *ᵥ y) ⬝ᵥ (Cᵀ *ᵥ y) + t * ((Cᵀ *ᵥ y) ⬝ᵥ z) ^ 2 := by
                rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_add,
                  dotProduct_smul, smul_eq_mul]
                congr 2
                let q := Cᵀ *ᵥ y
                change q ⬝ᵥ (Matrix.vecMulVec z z *ᵥ q) = (q ⬝ᵥ z) ^ 2
                simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply]
                have h1 : ∀ i : Fin d, (∑ j : Fin d, z i * z j * q j) =
                    z i * ∑ j : Fin d, q j * z j := fun i => by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ => by ring
                have h2 : (∑ i : Fin d, q i * ∑ j : Fin d, z i * z j * q j) =
                    ∑ i : Fin d, q i * (z i * ∑ j : Fin d, q j * z j) :=
                  Finset.sum_congr rfl fun i _ => by rw [h1 i]
                rw [h2]
                calc (∑ i : Fin d, q i * (z i * ∑ j : Fin d, q j * z j))
                    = ∑ i : Fin d, (q i * z i) * (∑ j : Fin d, q j * z j) :=
                        Finset.sum_congr rfl fun i _ => by ring
                  _ = (∑ i : Fin d, q i * z i) * (∑ j : Fin d, q j * z j) := by
                        rw [← Finset.sum_mul]
                  _ = (∑ i : Fin d, q i * z i) ^ 2 := (sq _).symm
      have hBt_pd : Bt.PosDef := by
        rw [Matrix.posDef_iff_dotProduct_mulVec]
        refine ⟨hBt_herm, fun y hy => ?_⟩
        simp only [star_trivial]
        rw [hBt_quad y]
        let q := Cᵀ *ᵥ y
        have hq_ne : q ≠ 0 := by
          intro hq0
          have hy0 : y = 0 := by
            have hT : Cinvᵀ * Cᵀ = 1 := by rw [← Matrix.transpose_mul, hCCinv, Matrix.transpose_one]
            calc y = (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ y := (Matrix.one_mulVec _).symm
              _ = (Cinvᵀ * Cᵀ) *ᵥ y := by rw [hT]
              _ = Cinvᵀ *ᵥ q := by rw [Matrix.mulVec_mulVec]
              _ = 0 := by rw [hq0, Matrix.mulVec_zero]
          exact hy hy0
        have hqq_pos : 0 < q ⬝ᵥ q := by
          have : ∃ i, q i ≠ 0 := Function.ne_iff.mp hq_ne
          rcases this with ⟨i, hi⟩
          exact Finset.sum_pos' (fun j _ => mul_self_nonneg (q j))
            ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
        have hcs : (q ⬝ᵥ z) ^ 2 ≤ (q ⬝ᵥ q) * nz := by
          simpa [dotProduct, nz, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ q z
        have hneg : -(|t| * ((q ⬝ᵥ q) * nz)) ≤ t * (q ⬝ᵥ z) ^ 2 := by
          have h1 : -|t| ≤ t := neg_abs_le t
          have h2 : -|t| * (q ⬝ᵥ z) ^ 2 ≤ t * (q ⬝ᵥ z) ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
          have h3 : |t| * (q ⬝ᵥ z) ^ 2 ≤ |t| * ((q ⬝ᵥ q) * nz) :=
            mul_le_mul_of_nonneg_left hcs (abs_nonneg t)
          linarith
        nlinarith
      have hBt_det : Bt.det = B.det * (1 + t * nz) := by
        dsimp only [Bt]
        rw [Matrix.det_mul, Matrix.det_mul, det_one_add_smul_vecMulVec]
        have hdetB : B.det = C.det * Cᵀ.det := by rw [hB_eq, Matrix.det_mul]
        have hzz : z ⬝ᵥ z = nz := by simp [dotProduct, nz, sq]
        rw [hdetB, hzz]
        ring
      have hBt_u : ∀ x : X, u x ⬝ᵥ (Bt *ᵥ u x) = (u x ⬝ᵥ (B *ᵥ u x)) * (1 + t * c x) := fun x => by
        rw [hBt_quad (u x)]
        have hp_dot : p x ⬝ᵥ p x = u x ⬝ᵥ (B *ᵥ u x) := by
          simpa [dotProduct, sq] using hp_sq x
        have hcz : (p x ⬝ᵥ z) ^ 2 = (u x ⬝ᵥ (B *ᵥ u x)) * c x := by
          have h1 : (∑ i : Fin d, w x i * z i) = α x * (p x ⬝ᵥ z) := by
            unfold dotProduct
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by dsimp [w]; ring
          dsimp only [c]
          rw [h1, mul_pow]
          have hα2 : (u x ⬝ᵥ (B *ᵥ u x)) * α x ^ 2 = 1 := by
            rw [← hp_sq x]
            dsimp only [α]
            rw [inv_pow, Real.sq_sqrt (hp_pos x).le, mul_inv_cancel₀ (hp_pos x).ne']
          calc (p x ⬝ᵥ z) ^ 2 = 1 * (p x ⬝ᵥ z) ^ 2 := (one_mul _).symm
            _ = (u x ⬝ᵥ (B *ᵥ u x)) * α x ^ 2 * (p x ⬝ᵥ z) ^ 2 := by rw [hα2]
            _ = (u x ⬝ᵥ (B *ᵥ u x)) * (α x ^ 2 * (p x ⬝ᵥ z) ^ 2) := by ring
        change p x ⬝ᵥ p x + t * (p x ⬝ᵥ z) ^ 2 = _
        rw [hp_dot, hcz]
        ring
      have hle := hmax Bt hBt_pd
      unfold bartheObj at hle
      rw [hBt_det, mul_pow] at hle
      have hprod_eq : (∏ x : X, u x ⬝ᵥ (Bt *ᵥ u x)) =
          (∏ x : X, u x ⬝ᵥ (B *ᵥ u x)) * ∏ x : X, (1 + t * c x) := by
        simp_rw [hBt_u, Finset.prod_mul_distrib]
      rw [hprod_eq, mul_pow] at hle
      have hdetB_pos : 0 < B.det ^ Fintype.card X := pow_pos hB.det_pos _
      have hprodB_pos : 0 < (∏ x : X, u x ⬝ᵥ (B *ᵥ u x)) ^ d :=
        pow_pos (Finset.prod_pos fun x _ => hB.dotProduct_mulVec_pos (hu x)) _
      have hprodt_pos : 0 < (∏ x : X, (1 + t * c x)) ^ d := by
        have hpos_all : ∀ x : X, 0 < 1 + t * c x := fun x => by
          have hpos_u := hBt_pd.dotProduct_mulVec_pos (hu x)
          simp only [star_trivial] at hpos_u
          rw [hBt_u x] at hpos_u
          exact pos_of_mul_pos_right hpos_u (hB.dotProduct_mulVec_pos (hu x)).le
        exact pow_pos (Finset.prod_pos fun x _ => hpos_all x) d
      rw [div_le_div_iff₀ (mul_pos hprodB_pos hprodt_pos) hprodB_pos] at hle
      have hstep : (1 + t * nz) ^ Fintype.card X ≤ (∏ x : X, (1 + t * c x)) ^ d := by
        have hcancel : (B.det ^ Fintype.card X * (∏ x : X, u x ⬝ᵥ (B *ᵥ u x)) ^ d) *
              (1 + t * nz) ^ Fintype.card X ≤
            (B.det ^ Fintype.card X * (∏ x : X, u x ⬝ᵥ (B *ᵥ u x)) ^ d) *
              (∏ x : X, (1 + t * c x)) ^ d := by linarith
        exact le_of_mul_le_mul_left hcancel (mul_pos hdetB_pos hprodB_pos)
      rw [hf0]
      dsimp only [f]
      linarith
    -- Compute `f'(0) = |X| * nz - d * ∑ c x = 0`.
    have hderiv1 : HasDerivAt (fun t : ℝ => (1 + t * nz) ^ Fintype.card X)
        ((Fintype.card X : ℝ) * nz) 0 := by
      have hlin : HasDerivAt (fun t : ℝ => 1 + t * nz) nz 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const nz).const_add (1 : ℝ)
      simpa using hlin.fun_pow (Fintype.card X)
    have hderiv2 : HasDerivAt (fun t : ℝ => (∏ x : X, (1 + t * c x)) ^ d)
        ((d : ℝ) * ∑ x : X, c x) 0 := by
      have hprod := hasDerivAt_finset_prod_one_add Finset.univ c
      have hpow := hprod.fun_pow d
      have hval : (∏ x : X, (1 + (0 : ℝ) * c x)) = 1 := by simp
      rw [hval] at hpow
      simpa using hpow
    have hderiv : HasDerivAt f ((Fintype.card X : ℝ) * nz - (d : ℝ) * ∑ x : X, c x) 0 :=
      hderiv1.fun_sub hderiv2
    have hzero := hlocal.hasDerivAt_eq_zero hderiv
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [c, nz] at hzero
    rw [div_mul_eq_mul_div, eq_div_iff hd_ne]
    linarith
  exact ⟨w, T, α, hα_pos, hw_unit, hiso, hinner⟩

/-- **Forster's Radial Balancing Theorem (Zero General-Position Hypotheses):**
For EVERY finite nonempty family of nonzero vectors `u : X → Fin d → ℝ` (`1 ≤ d`), there exists
a nonempty subset `S ⊆ X`, a dimension `1 ≤ k ≤ d` with `k · |X| ≤ d · |S|`, unit vectors
`w : S → Fin k → ℝ` in exact isotropic position, a linear map `T : (Fin d → ℝ) → (Fin k → ℝ)`,
and positive scalars `α : S → ℝ` preserving all inner products: `⟨w x, T v⟩ = α x · ⟨u x, v⟩`. -/
theorem forster_isotropic_subset :
    ∀ d : ℕ, 1 ≤ d → ∀ {X : Type*} [Fintype X] [Nonempty X]
      (u : X → Fin d → ℝ), (∀ x, u x ≠ 0) →
      ∃ (S : Finset X) (k : ℕ) (w : S → Fin k → ℝ) (T : (Fin d → ℝ) → (Fin k → ℝ)) (α : S → ℝ),
        S.Nonempty ∧
        1 ≤ k ∧ k ≤ d ∧
        k * Fintype.card X ≤ d * S.card ∧
        (∀ x : S, 0 < α x) ∧
        (∀ x : S, ∑ i : Fin k, w x i ^ 2 = 1) ∧
        (∀ z : Fin k → ℝ,
          ∑ x : S, (∑ i : Fin k, w x i * z i) ^ 2 =
            ((S.card : ℝ) / k) * ∑ i : Fin k, z i ^ 2) ∧
        (∀ (x : S) (v : Fin d → ℝ),
          ∑ i : Fin k, w x i * T v i = α x * ∑ j : Fin d, u x.1 j * v j) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd X _ _ u hu
    classical
    by_cases hsub : ∃ W : Submodule ℝ (Fin d → ℝ),
        0 < Module.finrank ℝ W ∧ Module.finrank ℝ W < d ∧
        Module.finrank ℝ W * Fintype.card X ≤
          d * (Finset.univ.filter (fun x : X => u x ∈ W)).card
    · -- Case 1: Heavy proper subspace `W` of dimension `r < d` → apply IH inside `W`.
      rcases hsub with ⟨W, hr_pos, hr_lt, hcard_ge⟩
      let r := Module.finrank ℝ W
      let S₀ : Finset X := Finset.univ.filter (fun x : X => u x ∈ W)
      have hS₀_pos : 0 < S₀.card := by
        have hXpos : 0 < Fintype.card X := Fintype.card_pos
        have hmul_pos : 0 < r * Fintype.card X := Nat.mul_pos hr_pos hXpos
        have : 0 < d * S₀.card := lt_of_lt_of_le hmul_pos hcard_ge
        exact Nat.pos_of_mul_pos_left this
      have : Nonempty S₀ := (Finset.card_pos.mp hS₀_pos).to_subtype
      let b : Module.Basis (Fin r) ℝ W := Module.finBasis ℝ W
      let u' : S₀ → Fin r → ℝ := fun x => b.repr ⟨u x.1, (Finset.mem_filter.mp x.2).2⟩
      have hu' : ∀ x : S₀, u' x ≠ 0 := by
        intro x h0
        have hw0 : (⟨u x.1, (Finset.mem_filter.mp x.2).2⟩ : W) = 0 := by
          rw [← b.sum_repr ⟨u x.1, (Finset.mem_filter.mp x.2).2⟩]
          change ∑ i : Fin r, u' x i • b i = 0
          simp [h0]
        exact hu x.1 (congrArg Subtype.val hw0)
      let P : Matrix (Fin d) (Fin r) ℝ := Matrix.of fun i j => (b j : Fin d → ℝ) i
      have hPu : ∀ x : S₀, P *ᵥ u' x = u x.1 := by
        intro x
        have hrepr := b.sum_repr ⟨u x.1, (Finset.mem_filter.mp x.2).2⟩
        have hval := congrArg Subtype.val hrepr
        rw [Submodule.coe_sum] at hval
        ext i
        have hi := congrFun hval i
        simp only [Finset.sum_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul] at hi
        rw [← hi]
        simp only [Matrix.mulVec, dotProduct, P, Matrix.of_apply, u']
        refine Finset.sum_congr rfl fun j _ => mul_comm _ _
      obtain ⟨S', k, w', T', α', hS'_ne, hk1, hkr, hk_card, hα'_pos, hw'_unit, hw'_iso, hinner'⟩ :=
        ih r hr_lt hr_pos u' hu'
      let S : Finset X := S'.map (Function.Embedding.subtype _)
      have hS_card : S.card = S'.card := Finset.card_map _
      have hS_ne : S.Nonempty := hS'_ne.map
      have hmem_S₀ : ∀ x : S, x.1 ∈ S₀ := fun x => by
        rcases Finset.mem_map.mp x.2 with ⟨y, _, hyx⟩
        change y.1 = x.1 at hyx
        exact hyx ▸ y.2
      let eS : S ≃ S' :=
        { toFun := fun x =>
            ⟨⟨x.1, hmem_S₀ x⟩, by
              rcases Finset.mem_map.mp x.2 with ⟨y, hy, hyx⟩
              change y.1 = x.1 at hyx
              have heq : (⟨x.1, hmem_S₀ x⟩ : S₀) = y := Subtype.ext hyx.symm
              exact heq ▸ hy⟩
          invFun := fun y => ⟨y.1.1, Finset.mem_map.mpr ⟨y.1, y.2, rfl⟩⟩
          left_inv := fun x => Subtype.ext rfl
          right_inv := fun y => Subtype.ext (Subtype.ext rfl) }
      refine ⟨S, k, fun x => w' (eS x), fun v => T' (Pᵀ *ᵥ v), fun x => α' (eS x),
        hS_ne, hk1, hkr.trans hr_lt.le, ?_, fun x => hα'_pos (eS x), fun x => hw'_unit (eS x), ?_, ?_⟩
      · have hS₀_card : Fintype.card S₀ = S₀.card := Fintype.card_coe S₀
        rw [hS₀_card] at hk_card
        rw [hS_card]
        have hmul : k * Fintype.card X * r ≤ d * S'.card * r := by
          calc k * Fintype.card X * r
              = k * (r * Fintype.card X) := by ring
            _ ≤ k * (d * S₀.card) := Nat.mul_le_mul_left k hcard_ge
            _ = d * (k * S₀.card) := by ring
            _ ≤ d * (r * S'.card) := Nat.mul_le_mul_left d hk_card
            _ = d * S'.card * r := by ring
        exact Nat.le_of_mul_le_mul_right hmul hr_pos
      · intro z
        rw [hS_card]
        calc (∑ x : S, (∑ i : Fin k, w' (eS x) i * z i) ^ 2)
            = ∑ y : S', (∑ i : Fin k, w' y i * z i) ^ 2 :=
              Equiv.sum_comp eS (fun y : S' => (∑ i : Fin k, w' y i * z i) ^ 2)
          _ = ((S'.card : ℝ) / k) * ∑ i : Fin k, z i ^ 2 := hw'_iso z
      · intro x v
        rw [hinner' (eS x) (Pᵀ *ᵥ v)]
        congr 1
        have hdot : (∑ j : Fin r, u' (eS x).1 j * (Pᵀ *ᵥ v) j) =
            (P *ᵥ u' (eS x).1) ⬝ᵥ v := by
          change u' (eS x).1 ⬝ᵥ (Pᵀ *ᵥ v) = (P *ᵥ u' (eS x).1) ⬝ᵥ v
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
        rw [hdot, hPu (eS x).1]
        rfl
    · -- Case 2: `StrictlyBalanced d u`.
      push Not at hsub
      rcases Nat.eq_or_lt_of_le hd with rfl | hd2
      · -- Subcase `d = 1`: direct normalization with `S = univ`, `k = 1`.
        let α : Finset.univ → ℝ := fun x => |u x.1 0|⁻¹
        let w : Finset.univ → Fin 1 → ℝ := fun x i => α x * u x.1 i
        have hu0 : ∀ x : X, u x 0 ≠ 0 := fun x h0 =>
          hu x (funext fun i => by fin_cases i; exact h0)
        refine ⟨Finset.univ, 1, w, id, α, Finset.univ_nonempty, le_rfl, le_rfl, by simp,
          fun x => inv_pos.mpr (abs_pos.mpr (hu0 x.1)), ?_, ?_, ?_⟩
        · intro x
          simp only [Fin.sum_univ_one, w, α, mul_pow, inv_pow, sq_abs]
          exact inv_mul_cancel₀ (pow_ne_zero 2 (hu0 x.1))
        · intro z
          simp only [Fin.sum_univ_one, Finset.card_univ, Nat.cast_one, div_one]
          have hterm : ∀ x : (Finset.univ : Finset X), (w x 0 * z 0) ^ 2 = z 0 ^ 2 := fun x => by
            rw [mul_pow]
            have hw0 : w x 0 ^ 2 = 1 := by
              simp only [w, α, mul_pow, inv_pow, sq_abs]
              exact inv_mul_cancel₀ (pow_ne_zero 2 (hu0 x.1))
            rw [hw0, one_mul]
          simp_rw [hterm]
          simp
        · intro x v
          simp only [Fin.sum_univ_one, w, id_eq]
          ring
      · -- Subcase `2 ≤ d`: Barthe–Forster maximizer + rank-one first-order optimality!
        obtain ⟨B, hB_pd, _, hB_max⟩ := exists_barthe_maximizer hd2 u hu hsub
        obtain ⟨w, T, α, hα_pos, hw_unit, hw_iso, hinner⟩ :=
          isotropic_of_barthe_maximizer hd u hu B hB_pd hB_max
        refine ⟨Finset.univ, d, fun x => w x.1, T, fun x => α x.1,
          Finset.univ_nonempty, hd, le_rfl, by simp,
          fun x => hα_pos x.1, fun x => hw_unit x.1, ?_, fun x v => hinner x.1 v⟩
        intro z
        rw [Finset.card_univ]
        simpa [Finset.univ_eq_attach] using hw_iso z

/-- **Forster's (2002) Exact Sign-Rank Theorem:**
For ANY finite sign matrix `M : Matrix X Y ℝ` with spectral operator norm `≤ B` and ANY
`d`-dimensional sign realization `SignRealizes d M u v`,
`√(|X| · |Y|) ≤ d · B`. -/
theorem forster_signRank_lower_bound {X Y : Type*} [Fintype X] [Fintype Y] {d : ℕ}
    {M : Matrix X Y ℝ} {B : ℝ} {u : X → Fin d → ℝ} {v : Y → Fin d → ℝ}
    (hM : IsSignMatrix M) (hB : HasOpNormLe M B) (hR : SignRealizes d M u v) :
    Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤ (d : ℝ) * B := by
  classical
  by_cases hxy : Fintype.card X = 0 ∨ Fintype.card Y = 0
  · rcases hxy with h | h <;> simp [h, mul_nonneg (Nat.cast_nonneg d) hB.1]
  · push Not at hxy
    have : Nonempty X := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hxy.1)
    have : Nonempty Y := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hxy.2)
    have hd : 1 ≤ d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      subst hd0
      obtain ⟨x₀⟩ := ‹Nonempty X›
      obtain ⟨y₀⟩ := ‹Nonempty Y›
      have hpos := hR x₀ y₀
      simp at hpos
    have hu : ∀ x : X, u x ≠ 0 := by
      intro x hx
      obtain ⟨y₀⟩ := ‹Nonempty Y›
      have hpos := hR x y₀
      simp [hx] at hpos
    obtain ⟨S, k, w, T, α, hS_ne, hk1, hkd, hk_card, hα_pos, hw_unit, hw_iso, hinner⟩ :=
      forster_isotropic_subset d hd u hu
    -- Normalize `t y = T (v y)` to unit vectors `z y ∈ ℝ^k`.
    let t : Y → Fin k → ℝ := fun y => T (v y)
    have ht_pos : ∀ y : Y, 0 < ∑ i : Fin k, t y i ^ 2 := by
      intro y
      rcases hS_ne with ⟨x₀, hx₀⟩
      have hpos_ip : 0 < M x₀ y * (∑ i : Fin k, w ⟨x₀, hx₀⟩ i * t y i) := by
        rw [hinner ⟨x₀, hx₀⟩ (v y)]
        have h1 := hR x₀ y
        have h2 := hα_pos ⟨x₀, hx₀⟩
        nlinarith
      have hne : t y ≠ 0 := by
        intro h0
        simp [h0] at hpos_ip
      rcases Function.ne_iff.mp hne with ⟨i, hi⟩
      exact Finset.sum_pos' (fun j _ => sq_nonneg (t y j))
        ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
    let z : Y → Fin k → ℝ := fun y i => (Real.sqrt (∑ j : Fin k, t y j ^ 2))⁻¹ * t y i
    have hz_unit : ∀ y : Y, ∑ i : Fin k, z y i ^ 2 = 1 := fun y => by
      have h1 : (∑ i : Fin k, z y i ^ 2) =
          (Real.sqrt (∑ j : Fin k, t y j ^ 2))⁻¹ ^ 2 * ∑ i : Fin k, t y i ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by dsimp [z]; ring
      rw [h1, inv_pow, Real.sq_sqrt (ht_pos y).le, inv_mul_cancel₀ (ht_pos y).ne']
    -- For every `x ∈ S`, `y ∈ Y`: `(w x ⬝ᵥ z y)^2 ≤ M x y * (w x ⬝ᵥ z y)`.
    have hterm_ge : ∀ (x : S) (y : Y),
        (∑ i : Fin k, w x i * z y i) ^ 2 ≤ M x.1 y * (∑ i : Fin k, w x i * z y i) := by
      intro x y
      set s := M x.1 y * (∑ i : Fin k, w x i * z y i)
      have hs_pos : 0 < s := by
        have h1 : (∑ i : Fin k, w x i * z y i) =
            (Real.sqrt (∑ j : Fin k, t y j ^ 2))⁻¹ * (∑ i : Fin k, w x i * t y i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by dsimp [z]; ring
        have h2 : s = (Real.sqrt (∑ j : Fin k, t y j ^ 2))⁻¹ * α x *
            (M x.1 y * (∑ j : Fin d, u x.1 j * v y j)) := by
          dsimp only [s]
          rw [h1, hinner x (v y)]
          ring
        rw [h2]
        exact mul_pos (mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (ht_pos y))) (hα_pos x)) (hR x.1 y)
      have hs_le_one : s ≤ 1 := by
        have hcs : (∑ i : Fin k, w x i * z y i) ^ 2 ≤ 1 := by
          calc (∑ i : Fin k, w x i * z y i) ^ 2
              ≤ (∑ i : Fin k, w x i ^ 2) * (∑ i : Fin k, z y i ^ 2) :=
                Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (w x) (z y)
            _ = 1 := by rw [hw_unit x, hz_unit y, mul_one]
        have hs_sq : s ^ 2 ≤ 1 := by
          dsimp only [s]
          rw [mul_pow, hM.sq_eq_one, one_mul]
          exact hcs
        nlinarith
      have hsq_eq : (∑ i : Fin k, w x i * z y i) ^ 2 = s ^ 2 := by
        dsimp only [s]
        rw [mul_pow, hM.sq_eq_one, one_mul]
      rw [hsq_eq]
      nlinarith
    -- Lower bound: `∑_{x ∈ S, y ∈ Y} M x y ⟨w x, z y⟩ ≥ |Y| · |S| / k`.
    have hlow : (Fintype.card Y : ℝ) * ((S.card : ℝ) / k) ≤
        ∑ x : S, ∑ y : Y, M x.1 y * (∑ i : Fin k, w x i * z y i) := by
      rw [Finset.sum_comm]
      calc (Fintype.card Y : ℝ) * ((S.card : ℝ) / k)
          = ∑ y : Y, ((S.card : ℝ) / k) * ∑ i : Fin k, z y i ^ 2 := by
              simp [hz_unit, Finset.sum_const]
        _ = ∑ y : Y, ∑ x : S, (∑ i : Fin k, w x i * z y i) ^ 2 := by
              refine Finset.sum_congr rfl fun y _ => (hw_iso (z y)).symm
        _ ≤ ∑ y : Y, ∑ x : S, M x.1 y * (∑ i : Fin k, w x i * z y i) :=
              Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun x _ => hterm_ge x y
    -- Upper bound: `∑_{x ∈ S, y ∈ Y} M x y ⟨w x, z y⟩ ≤ B · √(|S| · |Y|)`.
    let wExt : X → Fin k → ℝ := fun x i => if h : x ∈ S then w ⟨x, h⟩ i else 0
    have hup_eq : (∑ x : S, ∑ y : Y, M x.1 y * (∑ i : Fin k, w x i * z y i)) =
        ∑ i : Fin k, ∑ x : X, ∑ y : Y, M x y * wExt x i * z y i := by
      have h1 : (∑ x : S, ∑ y : Y, M x.1 y * (∑ i : Fin k, w x i * z y i)) =
          ∑ x : X, ∑ y : Y, M x y * (∑ i : Fin k, wExt x i * z y i) := by
        have hsum_sub : (∑ x : S, ∑ y : Y, M x.1 y * (∑ i : Fin k, w x i * z y i)) =
            ∑ x ∈ S, ∑ y : Y, M x y * (∑ i : Fin k, wExt x i * z y i) := by
          rw [← Finset.sum_attach S]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          congr 1
          refine Finset.sum_congr rfl fun i _ => by simp [wExt, x.2]
        rw [hsum_sub]
        refine Finset.sum_subset (Finset.subset_univ S) fun x _ hx => ?_
        simp [wExt, hx]
      rw [h1]
      have h2 : ∀ x : X, (∑ y : Y, M x y * ∑ i : Fin k, wExt x i * z y i) =
          ∑ i : Fin k, ∑ y : Y, M x y * wExt x i * z y i := fun x => by
        calc (∑ y : Y, M x y * ∑ i : Fin k, wExt x i * z y i)
            = ∑ y : Y, ∑ i : Fin k, M x y * wExt x i * z y i := by
                refine Finset.sum_congr rfl fun y _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => by ring
          _ = ∑ i : Fin k, ∑ y : Y, M x y * wExt x i * z y i := Finset.sum_comm
      simp_rw [h2]
      exact Finset.sum_comm
    have hup : (∑ x : S, ∑ y : Y, M x.1 y * (∑ i : Fin k, w x i * z y i)) ≤
        B * Real.sqrt ((S.card : ℝ) * (Fintype.card Y : ℝ)) := by
      rw [hup_eq]
      calc (∑ i : Fin k, ∑ x : X, ∑ y : Y, M x y * wExt x i * z y i)
          ≤ ∑ i : Fin k, B * Real.sqrt (∑ x : X, wExt x i ^ 2) * Real.sqrt (∑ y : Y, z y i ^ 2) :=
            Finset.sum_le_sum fun i _ =>
              (le_abs_self _).trans (bilinear_abs_le_of_hasOpNormLe hB (fun x => wExt x i) (fun y => z y i))
        _ = B * ∑ i : Fin k, Real.sqrt (∑ x : X, wExt x i ^ 2) * Real.sqrt (∑ y : Y, z y i ^ 2) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
        _ ≤ B * (Real.sqrt (∑ i : Fin k, ∑ x : X, wExt x i ^ 2) *
              Real.sqrt (∑ i : Fin k, ∑ y : Y, z y i ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (sum_sqrt_mul_sqrt_le Finset.univ _ _
                (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
                (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)) hB.1
        _ = B * (Real.sqrt (S.card : ℝ) * Real.sqrt (Fintype.card Y : ℝ)) := by
            congr 1
            have hwE : (∑ i : Fin k, ∑ x : X, wExt x i ^ 2) = (S.card : ℝ) := by
              rw [Finset.sum_comm]
              have hterm : ∀ x : X, (∑ i : Fin k, wExt x i ^ 2) = if x ∈ S then 1 else 0 := fun x => by
                by_cases hx : x ∈ S
                · simp [wExt, hx, hw_unit ⟨x, hx⟩]
                · simp [wExt, hx]
              simp_rw [hterm]
              simp
            have hzE : (∑ i : Fin k, ∑ y : Y, z y i ^ 2) = (Fintype.card Y : ℝ) := by
              rw [Finset.sum_comm]
              simp [hz_unit]
            rw [hwE, hzE]
        _ = B * Real.sqrt ((S.card : ℝ) * (Fintype.card Y : ℝ)) := by
            rw [Real.sqrt_mul (Nat.cast_nonneg _)]
    -- Combine: `|Y| · |S| / k ≤ B · √(|S| · |Y|)` and `k · |X| ≤ d · |S|` with `k ≤ d`.
    have hcomb : (Fintype.card Y : ℝ) * ((S.card : ℝ) / k) ≤
        B * Real.sqrt ((S.card : ℝ) * (Fintype.card Y : ℝ)) := hlow.trans hup
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hS_ne)
    have hY_pos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hxy.2)
    have hSY_pos : 0 < (S.card : ℝ) * (Fintype.card Y : ℝ) := mul_pos hS_pos hY_pos
    have hmul_k : (S.card : ℝ) * (Fintype.card Y : ℝ) ≤
        (k : ℝ) * B * Real.sqrt ((S.card : ℝ) * (Fintype.card Y : ℝ)) := by
      have h := mul_le_mul_of_nonneg_left hcomb hk_pos.le
      have hL : (k : ℝ) * ((Fintype.card Y : ℝ) * ((S.card : ℝ) / k)) =
          (S.card : ℝ) * (Fintype.card Y : ℝ) := by field_simp
      linarith
    have hsq_SY : (S.card : ℝ) * (Fintype.card Y : ℝ) ≤ ((k : ℝ) * B) ^ 2 := by
      have h1 : ((S.card : ℝ) * (Fintype.card Y : ℝ)) ^ 2 ≤
          ((k : ℝ) * B * Real.sqrt ((S.card : ℝ) * (Fintype.card Y : ℝ))) ^ 2 :=
        pow_le_pow_left₀ hSY_pos.le hmul_k 2
      have h2 : ((S.card : ℝ) * (Fintype.card Y : ℝ)) * ((S.card : ℝ) * (Fintype.card Y : ℝ)) ≤
          ((k : ℝ) * B) ^ 2 * ((S.card : ℝ) * (Fintype.card Y : ℝ)) := by
        calc ((S.card : ℝ) * (Fintype.card Y : ℝ)) * ((S.card : ℝ) * (Fintype.card Y : ℝ))
            = ((S.card : ℝ) * (Fintype.card Y : ℝ)) ^ 2 := (sq _).symm
          _ ≤ ((k : ℝ) * B * Real.sqrt ((S.card : ℝ) * (Fintype.card Y : ℝ))) ^ 2 := h1
          _ = ((k : ℝ) * B) ^ 2 * (Real.sqrt ((S.card : ℝ) * (Fintype.card Y : ℝ))) ^ 2 :=
              mul_pow ((k : ℝ) * B) _ 2
          _ = ((k : ℝ) * B) ^ 2 * ((S.card : ℝ) * (Fintype.card Y : ℝ)) := by
              rw [Real.sq_sqrt hSY_pos.le]
      exact le_of_mul_le_mul_right h2 hSY_pos
    have hk_card_R : (k : ℝ) * (Fintype.card X : ℝ) ≤ (d : ℝ) * (S.card : ℝ) := by
      exact_mod_cast hk_card
    have hkd_R : (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast hkd
    have hXY_le : (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) ≤ ((d : ℝ) * B) ^ 2 := by
      have h1 : (k : ℝ) ^ 2 * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤
          (k : ℝ) ^ 2 * ((d : ℝ) * B) ^ 2 := by
        calc (k : ℝ) ^ 2 * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))
            = (k : ℝ) * ((k : ℝ) * (Fintype.card X : ℝ)) * (Fintype.card Y : ℝ) := by ring
          _ ≤ (k : ℝ) * ((d : ℝ) * (S.card : ℝ)) * (Fintype.card Y : ℝ) := by
              gcongr
          _ ≤ (d : ℝ) * ((d : ℝ) * (S.card : ℝ)) * (Fintype.card Y : ℝ) := by
              gcongr
          _ = (d : ℝ) ^ 2 * ((S.card : ℝ) * (Fintype.card Y : ℝ)) := by ring
          _ ≤ (d : ℝ) ^ 2 * ((k : ℝ) * B) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq_SY (sq_nonneg _)
          _ = (k : ℝ) ^ 2 * ((d : ℝ) * B) ^ 2 := by ring
      exact le_of_mul_le_mul_left h1 (sq_pos_of_pos hk_pos)
    exact Real.sqrt_le_iff.mpr ⟨mul_nonneg (Nat.cast_nonneg d) hB.1, hXY_le⟩

theorem forster_signRank_lower_bound_signRank {X Y : Type*} [Fintype X] [Fintype Y]
    {M : Matrix X Y ℝ} {B : ℝ} (hM : IsSignMatrix M) (hB : HasOpNormLe M B) :
    Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤ (signRank M : ℝ) * B := by
  obtain ⟨u, v, hR⟩ := signRank_exists_realization hM
  exact forster_signRank_lower_bound hM hB hR

/-! ## Part 3: Paturi–Simon Unbounded-Error `UPP` Communication & Hadamard / `IP_n` Floors -/

namespace UPPProtocol

variable {X Y X' Y' : Type*}

theorem leafCount_le_two_pow_depth (P : UPPProtocol X Y) : P.leafCount ≤ 2 ^ P.depth := by
  induction P with
  | leaf _ _ => simp [leafCount, depth]
  | alice _ _ L R hL hR | bob _ _ L R hL hR =>
    have h1 := hL.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left L.depth R.depth))
    have h2 := hR.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right L.depth R.depth))
    simp only [depth, leafCount, pow_succ]
    omega

def comap (a : X' → X) (b : Y' → Y) : UPPProtocol X Y → UPPProtocol X' Y'
  | .leaf r hr => .leaf r hr
  | .alice p hp L R => .alice (p ∘ a) (fun x' => hp (a x')) (L.comap a b) (R.comap a b)
  | .bob q hq L R => .bob (q ∘ b) (fun y' => hq (b y')) (L.comap a b) (R.comap a b)

@[simp] theorem acceptProb_comap (P : UPPProtocol X Y) (a : X' → X) (b : Y' → Y)
    (x' : X') (y' : Y') :
    (P.comap a b).acceptProb x' y' = P.acceptProb (a x') (b y') := by
  induction P <;> simp [comap, acceptProb, *]

@[simp] theorem depth_comap (P : UPPProtocol X Y) (a : X' → X) (b : Y' → Y) :
    (P.comap a b).depth = P.depth := by
  induction P <;> simp [comap, depth, *]

@[simp] theorem leafCount_comap (P : UPPProtocol X Y) (a : X' → X) (b : Y' → Y) :
    (P.comap a b).leafCount = P.leafCount := by
  induction P <;> simp [comap, leafCount, *]

theorem computes_comap {P : UPPProtocol X Y} {f : X → Y → Bool}
    (hP : P.Computes f) (a : X' → X) (b : Y' → Y) :
    (P.comap a b).Computes (fun x' y' => f (a x') (b y')) := by
  intro x' y'
  simpa [Computes, successProb, acceptProb_comap] using hP (a x') (b y')

/-- Type of transcript leaves in a `UPPProtocol`. -/
def Leaf : UPPProtocol X Y → Type
  | .leaf _ _ => Unit
  | .alice _ _ L R | .bob _ _ L R => L.Leaf ⊕ R.Leaf

instance (P : UPPProtocol X Y) : Fintype P.Leaf :=
  match P with
  | .leaf _ _ => inferInstanceAs (Fintype Unit)
  | .alice _ _ L R | .bob _ _ L R =>
    letI := instFintypeLeaf L
    letI := instFintypeLeaf R
    inferInstanceAs (Fintype (L.Leaf ⊕ R.Leaf))

theorem card_leaf (P : UPPProtocol X Y) : Fintype.card P.Leaf = P.leafCount := by
  induction P with
  | leaf _ _ => rfl
  | alice _ _ L R hL hR | bob _ _ L R hL hR =>
    exact Fintype.card_sum.trans (congrArg₂ (· + ·) hL hR)

def aliceProb : (P : UPPProtocol X Y) → P.Leaf → X → ℝ
  | .leaf _ _, _, _ => 1
  | .alice p _ L _, .inl j, x => p x * L.aliceProb j x
  | .alice p _ _ R, .inr j, x => (1 - p x) * R.aliceProb j x
  | .bob _ _ L _, .inl j, x => L.aliceProb j x
  | .bob _ _ _ R, .inr j, x => R.aliceProb j x

def bobProb : (P : UPPProtocol X Y) → P.Leaf → Y → ℝ
  | .leaf _ _, _, _ => 1
  | .alice _ _ L _, .inl j, y => L.bobProb j y
  | .alice _ _ _ R, .inr j, y => R.bobProb j y
  | .bob q _ L _, .inl j, y => q y * L.bobProb j y
  | .bob q _ _ R, .inr j, y => (1 - q y) * R.bobProb j y

def leafBias : (P : UPPProtocol X Y) → P.Leaf → ℝ
  | .leaf r _, _ => 1 - 2 * r
  | .alice _ _ L _, .inl j | .bob _ _ L _, .inl j => L.leafBias j
  | .alice _ _ _ R, .inr j | .bob _ _ _ R, .inr j => R.leafBias j

/-- Exact bilinear transcript-probability factorization:
`∑_π p_A(π | x) · p_B(π | y) · (1 - 2 · r_π) = 1 - 2 · acceptProb(x, y)`. -/
theorem sum_leaf_prob_bias (P : UPPProtocol X Y) (x : X) (y : Y) :
    ∑ j : P.Leaf, P.aliceProb j x * P.bobProb j y * P.leafBias j =
      1 - 2 * P.acceptProb x y := by
  induction P with
  | leaf r _ =>
    change ∑ _ : Unit, 1 * 1 * (1 - 2 * r) = 1 - 2 * r
    simp
  | alice p _ L R hL hR =>
    change (∑ j : L.Leaf ⊕ R.Leaf, _) = 1 - 2 * (p x * L.acceptProb x y + (1 - p x) * R.acceptProb x y)
    rw [Fintype.sum_sum_type]
    have h1 : (∑ j : L.Leaf, (p x * L.aliceProb j x) * L.bobProb j y * L.leafBias j) =
        p x * (1 - 2 * L.acceptProb x y) := by
      rw [← hL, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have h2 : (∑ j : R.Leaf, ((1 - p x) * R.aliceProb j x) * R.bobProb j y * R.leafBias j) =
        (1 - p x) * (1 - 2 * R.acceptProb x y) := by
      rw [← hR, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    change (∑ j : L.Leaf, (p x * L.aliceProb j x) * L.bobProb j y * L.leafBias j) +
      (∑ j : R.Leaf, ((1 - p x) * R.aliceProb j x) * R.bobProb j y * R.leafBias j) = _
    rw [h1, h2]
    ring
  | bob q _ L R hL hR =>
    change (∑ j : L.Leaf ⊕ R.Leaf, _) = 1 - 2 * (q y * L.acceptProb x y + (1 - q y) * R.acceptProb x y)
    rw [Fintype.sum_sum_type]
    have h1 : (∑ j : L.Leaf, L.aliceProb j x * (q y * L.bobProb j y) * L.leafBias j) =
        q y * (1 - 2 * L.acceptProb x y) := by
      rw [← hL, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have h2 : (∑ j : R.Leaf, R.aliceProb j x * ((1 - q y) * R.bobProb j y) * R.leafBias j) =
        (1 - q y) * (1 - 2 * R.acceptProb x y) := by
      rw [← hR, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    change (∑ j : L.Leaf, L.aliceProb j x * (q y * L.bobProb j y) * L.leafBias j) +
      (∑ j : R.Leaf, R.aliceProb j x * ((1 - q y) * R.bobProb j y) * R.leafBias j) = _
    rw [h1, h2]
    ring

end UPPProtocol

/-- **Paturi–Simon (1986) Sign-Realization from Unbounded-Error Protocol:**
Every `UPPProtocol` computing `f` yields a `P.leafCount`-dimensional sign realization of
`boolSignMatrix f`. -/
theorem upp_signRealizes {X Y : Type*} (P : UPPProtocol X Y) (f : X → Y → Bool)
    (hP : P.Computes f) :
    ∃ (u : X → Fin P.leafCount → ℝ) (v : Y → Fin P.leafCount → ℝ),
      SignRealizes P.leafCount (boolSignMatrix f) u v := by
  let e : Fin P.leafCount ≃ P.Leaf := (Fintype.equivFinOfCardEq P.card_leaf).symm
  refine ⟨fun x i => P.aliceProb (e i) x * P.leafBias (e i),
    fun y i => P.bobProb (e i) y, fun x y => ?_⟩
  have hsum : (∑ i : Fin P.leafCount,
      (P.aliceProb (e i) x * P.leafBias (e i)) * P.bobProb (e i) y) =
      1 - 2 * P.acceptProb x y := by
    rw [← P.sum_leaf_prob_bias x y, ← e.sum_comp]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]
  have hsucc := hP x y
  unfold UPPProtocol.successProb at hsucc
  unfold boolSignMatrix boolSign
  cases hf : f x y <;> simp only [hf, Bool.false_eq_true, ↓reduceIte, Matrix.of_apply,
    Int.cast_one, Int.cast_neg] at hsucc ⊢ <;> linarith

/-- **Paturi–Simon (1986) `2^depth`-Dimensional Sign Realization:**
Zero-padding `upp_signRealizes` yields a `SignRealizes (2 ^ P.depth)` arrangement directly. -/
theorem upp_signRealizes_two_pow_depth {X Y : Type*} (P : UPPProtocol X Y) (f : X → Y → Bool)
    (hP : P.Computes f) :
    ∃ (u : X → Fin (2 ^ P.depth) → ℝ) (v : Y → Fin (2 ^ P.depth) → ℝ),
      SignRealizes (2 ^ P.depth) (boolSignMatrix f) u v := by
  obtain ⟨u, v, hR⟩ := upp_signRealizes P f hP
  have hle : P.leafCount ≤ 2 ^ P.depth := P.leafCount_le_two_pow_depth
  refine ⟨fun x i => if h : i.val < P.leafCount then u x ⟨i.val, h⟩ else 0,
    fun y i => if h : i.val < P.leafCount then v y ⟨i.val, h⟩ else 0, fun x y => ?_⟩
  have hsum : (∑ i : Fin (2 ^ P.depth),
      (if h : i.val < P.leafCount then u x ⟨i.val, h⟩ else 0) *
      (if h : i.val < P.leafCount then v y ⟨i.val, h⟩ else 0)) =
      ∑ j : Fin P.leafCount, u x j * v y j := by
    have hsplit : (∑ i : Fin (2 ^ P.depth),
        (if h : i.val < P.leafCount then u x ⟨i.val, h⟩ else 0) *
        (if h : i.val < P.leafCount then v y ⟨i.val, h⟩ else 0)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ P.depth) => i.val < P.leafCount),
          (if h : i.val < P.leafCount then u x ⟨i.val, h⟩ * v y ⟨i.val, h⟩ else 0) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : i.val < P.leafCount <;> simp [h]
    rw [hsplit]
    refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := P.leafCount)) h))
      (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hle⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
      (fun i hi => by simp [(Finset.mem_filter.mp hi).2])
  rw [hsum]
  exact hR x y

/-- **Paturi–Simon Sign-Rank Upper Bound:** `signRank (boolSignMatrix f) ≤ P.leafCount ≤ 2 ^ P.depth`. -/
theorem upp_signRank_le {X Y : Type*} (P : UPPProtocol X Y) (f : X → Y → Bool)
    (hP : P.Computes f) :
    signRank (boolSignMatrix f) ≤ P.leafCount ∧ P.leafCount ≤ 2 ^ P.depth := by
  obtain ⟨u, v, hR⟩ := upp_signRealizes P f hP
  exact ⟨signRank_le_of_signRealizes hR, P.leafCount_le_two_pow_depth⟩

/-- **Paturi–Simon Logarithmic `UPP` Communication Floor (`upp_ge_log_signRank`):**
Every unbounded-error protocol computing `f` has depth at least `⌈log₂(signRank f)⌉`. -/
theorem upp_ge_log_signRank {X Y : Type*} (P : UPPProtocol X Y) (f : X → Y → Bool)
    (hP : P.Computes f) :
    Nat.clog 2 (signRank (boolSignMatrix f)) ≤ P.depth := by
  have h := upp_signRank_le P f hP
  exact Nat.clog_le_of_le_pow (h.1.trans h.2)

/-- **Paturi–Simon (1986) `UPP` vs. Log-Sign-Rank Theorem (`upp_ge_log_signRank_sub_one`):**
Every unbounded-error protocol computing `f` satisfies both `Nat.clog 2 (signRank f) - 1 ≤ P.depth`
and `Nat.log 2 (signRank f) ≤ P.depth` (and `signRank f ≤ 2 ^ P.depth`). -/
theorem upp_ge_log_signRank_sub_one {X Y : Type*} (P : UPPProtocol X Y) (f : X → Y → Bool)
    (hP : P.Computes f) :
    Nat.clog 2 (signRank (boolSignMatrix f)) - 1 ≤ P.depth ∧
    Nat.log 2 (signRank (boolSignMatrix f)) ≤ P.depth ∧
    signRank (boolSignMatrix f) ≤ 2 ^ P.depth := by
  have hclog := upp_ge_log_signRank P f hP
  have hle := upp_signRank_le P f hP
  exact ⟨Nat.le_trans (Nat.sub_le _ _) hclog, (Nat.log_le_clog 2 _).trans hclog, hle.1.trans hle.2⟩


private theorem star_stdAddChar {p : ℕ} [NeZero p] (a : ZMod p) :
    starRingEnd ℂ (ZMod.stdAddChar a : ℂ) = (ZMod.stdAddChar (-a) : ℂ) := by
  have hunit : (ZMod.stdAddChar a : ℂ) * starRingEnd ℂ (ZMod.stdAddChar a : ℂ) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ZMod.stdAddChar_apply, Circle.norm_coe]
    norm_num
  have hneg : (ZMod.stdAddChar a : ℂ) * (ZMod.stdAddChar (-a) : ℂ) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have hne : (ZMod.stdAddChar a : ℂ) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hneg; exact zero_ne_one hneg
  exact mul_left_cancel₀ hne (hunit.trans hneg.symm)

/-- **Discrete Parseval `L²` Identity on `ZMod p`:** -/
theorem zmod_parseval_L2 {p : ℕ} [NeZero p] (g : ZMod p → ℂ) :
    ∑ ξ : ZMod p, ‖zmodFourier g ξ‖ ^ 2 = (p : ℝ) * ∑ x : ZMod p, ‖g x‖ ^ 2 := by
  have hC : ((∑ ξ : ZMod p, ‖zmodFourier g ξ‖ ^ 2 : ℝ) : ℂ) =
      ((p : ℝ) * ∑ x : ZMod p, ‖g x‖ ^ 2 : ℝ) := by
    rw [Complex.ofReal_sum]
    have hterm : ∀ ξ : ZMod p, ((‖zmodFourier g ξ‖ ^ 2 : ℝ) : ℂ) =
        ∑ x : ZMod p, ∑ y : ZMod p,
          g x * starRingEnd ℂ (g y) * (ZMod.stdAddChar (ξ * (x - y)) : ℂ) := fun ξ => by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      unfold zmodFourier
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [map_mul (starRingEnd ℂ), star_stdAddChar]
      have hch : (ZMod.stdAddChar (ξ * x) : ℂ) * (ZMod.stdAddChar (-(ξ * y)) : ℂ) =
          (ZMod.stdAddChar (ξ * (x - y)) : ℂ) := by
        rw [← AddChar.map_add_eq_mul]; congr 1; ring
      calc g x * (ZMod.stdAddChar (ξ * x) : ℂ) *
            (starRingEnd ℂ (g y) * (ZMod.stdAddChar (-(ξ * y)) : ℂ))
          = g x * starRingEnd ℂ (g y) *
              ((ZMod.stdAddChar (ξ * x) : ℂ) * (ZMod.stdAddChar (-(ξ * y)) : ℂ)) := by ring
        _ = g x * starRingEnd ℂ (g y) * (ZMod.stdAddChar (ξ * (x - y)) : ℂ) := by rw [hch]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hswap : (∑ x : ZMod p, ∑ ξ : ZMod p, ∑ y : ZMod p,
        g x * starRingEnd ℂ (g y) * (ZMod.stdAddChar (ξ * (x - y)) : ℂ)) =
        ∑ x : ZMod p, ∑ y : ZMod p,
          g x * starRingEnd ℂ (g y) * (if x - y = 0 then (p : ℂ) else 0) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.mul_sum, sum_stdAddChar_mul_right]
    rw [hswap]
    have hdiag : (∑ x : ZMod p, ∑ y : ZMod p,
        g x * starRingEnd ℂ (g y) * (if x - y = 0 then (p : ℂ) else 0)) =
        (p : ℂ) * ∑ x : ZMod p, ((‖g x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hinner : (∑ y : ZMod p, g x * starRingEnd ℂ (g y) * (if x - y = 0 then (p : ℂ) else 0)) =
          g x * starRingEnd ℂ (g x) * (p : ℂ) := by
        rw [Finset.sum_eq_single x]
        · simp
        · intro y _ hyx; simp [sub_eq_zero, hyx.symm]
        · intro hm; exact absurd (Finset.mem_univ x) hm
      rw [hinner, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm]
    rw [hdiag, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_natCast]
  exact Complex.ofReal_injective hC

/-- **Exact Fixed-Generator `lsb(k)` Sign-Matching Identity:**
For ANY odd `n` and ANY `1 ≤ k < n`, at `α_* = (n - 1) / 2`:
`-sin(2π α_* k / n) = (-1)^k · sin(π k / n)` with strictly positive envelope `sin(π k / n) > 0`! -/
theorem fixed_gen_sin_sign_eq_lsb {n k : ℕ} (hn_odd : Odd n) (hk1 : 1 ≤ k) (hkn : k < n) :
    -Real.sin (2 * Real.pi * (((n - 1) / 2 : ℕ) : ℝ) * (k : ℝ) / (n : ℝ)) =
      ((-1 : ℝ) ^ k) * Real.sin (Real.pi * (k : ℝ) / (n : ℝ)) ∧
    0 < Real.sin (Real.pi * (k : ℝ) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2half : 2 * ((n - 1) / 2) = n - 1 := by rcases hn_odd with ⟨h, rfl⟩; omega
  have hang : 2 * Real.pi * (((n - 1) / 2 : ℕ) : ℝ) * (k : ℝ) / (n : ℝ) =
      (k : ℝ) * Real.pi - Real.pi * (k : ℝ) / (n : ℝ) := by
    have hc : (2 : ℝ) * (((n - 1) / 2 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      have hle : 1 ≤ n := by omega
      have hcast : ((2 * ((n - 1) / 2) : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h2half
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hle, Nat.cast_one] at hcast
      exact hcast
    field_simp [hn_pos.ne']
    nlinarith [hc]
  refine ⟨?_, ?_⟩
  · rw [hang, Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
    ring
  · apply Real.sin_pos_of_pos_of_lt_pi
    · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
      positivity
    · have hk_lt : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hkn
      rw [div_lt_iff₀ hn_pos]
      nlinarith [Real.pi_pos]


/-- Normalized Fourier coefficient `(1 / p) * ∑_y g(y) e_p(ξ y)` on `ZMod p`. -/
noncomputable def zmodNormFourier {p : ℕ} [NeZero p] (g : ZMod p → ℂ) (ξ : ZMod p) : ℂ :=
  ((p : ℂ))⁻¹ * zmodFourier g ξ


/-- Exact Fourier inversion on `ZMod p`: `g(y) = ∑ ξ, zmodNormFourier g ξ * e_p(-ξ y)`. -/
theorem zmod_fourier_inversion {p : ℕ} [NeZero p] (g : ZMod p → ℂ) (y : ZMod p) :
    g y = ∑ ξ : ZMod p, zmodNormFourier g ξ * (ZMod.stdAddChar (-ξ * y) : ℂ) := by
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  unfold zmodNormFourier zmodFourier
  simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ x : ZMod p,
      (∑ ξ : ZMod p, g x * (ZMod.stdAddChar (ξ * x) : ℂ) * (ZMod.stdAddChar (-ξ * y) : ℂ)) =
      g x * (if x - y = 0 then (p : ℂ) else 0) := fun x => by
    have hstep : ∀ ξ : ZMod p,
        g x * (ZMod.stdAddChar (ξ * x) : ℂ) * (ZMod.stdAddChar (-ξ * y) : ℂ) =
        g x * (ZMod.stdAddChar (ξ * (x - y)) : ℂ) := fun ξ => by
      rw [mul_assoc, ← AddChar.map_add_eq_mul]; congr 2; ring
    simp_rw [hstep, ← Finset.mul_sum, sum_stdAddChar_mul_right]
  simp_rw [hinner]
  rw [Finset.sum_eq_single y]
  · simp only [sub_self, ↓reduceIte]; field_simp [hp_ne]
  · intro x _ hxy; simp [sub_eq_zero, hxy]
  · intro hm; exact absurd (Finset.mem_univ y) hm


private lemma sin_ge_sub_cube_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 3 / 6 ≤ Real.sin t := by
  have h := Real.abs_sub_sin_le t
  rw [abs_of_nonneg ht, abs_le] at h
  linarith

private lemma inv_sin_le_inv_add_nine_twentieths {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ Real.pi / 2) :
    (Real.sin t)⁻¹ ≤ t⁻¹ + 9 / 20 := by
  have hsin_pos : 0 < Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi ht0 (lt_of_le_of_lt ht1 (by linarith [Real.pi_pos]))
  have hsin_ge : t - t ^ 3 / 6 ≤ Real.sin t := sin_ge_sub_cube_of_nonneg ht0.le
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have ht_hi : t ≤ 1.5708 := by linarith
  have hquad : 0 ≤ 9 / 20 - t / 6 - 3 / 40 * t ^ 2 := by nlinarith
  have hprod : t ≤ (1 + 9 / 20 * t) * Real.sin t := by
    have hstep : t ≤ (1 + 9 / 20 * t) * (t - t ^ 3 / 6) := by nlinarith
    have hmul : (1 + 9 / 20 * t) * (t - t ^ 3 / 6) ≤ (1 + 9 / 20 * t) * Real.sin t :=
      mul_le_mul_of_nonneg_left hsin_ge (by positivity)
    exact hstep.trans hmul
  rw [inv_le_iff_one_le_mul₀ hsin_pos]
  have heq : (t⁻¹ + 9 / 20) * Real.sin t = ((1 + 9 / 20 * t) * Real.sin t) / t := by
    field_simp [ht0.ne']
  rw [heq, one_le_div ht0]
  exact hprod

private lemma harmonic_sum_le_one_add_log (M : ℕ) (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Icc 1 M, ((m : ℝ))⁻¹ ≤ 1 + Real.log (M : ℝ) := by
  induction M with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hih := ih hk1
      have hstep : (((k + 1 : ℕ) : ℝ))⁻¹ ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
        have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        rw [← Real.log_div hk1_pos.ne' hk_pos.ne']
        -- `1 - 1 / x ≤ log x` at `x = (k + 1) / k` gives `1 / (k + 1) ≤ log ((k + 1) / k)`!
        have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hk1_pos hk_pos)
        have hrew : 1 - (((k + 1 : ℕ) : ℝ) / (k : ℝ))⁻¹ = (((k + 1 : ℕ) : ℝ))⁻¹ := by
          push_cast; field_simp [hk_pos.ne', hk1_pos.ne']; ring
        rwa [hrew] at hlog
      linarith


/-! ### 3D. Exact Fourier Series of `|sin θ|` and `|cos θ|` via `Mathlib.Analysis.Fourier.AddCircle` -/

/-- Exact telescoping identity `∑_{m=1}^{M₀} 4 / (4 m² - 1) = 2 - 2 / (2 M₀ + 1)`. -/
theorem sum_four_div_four_sq_sub_one (M₀ : ℕ) :
    ∑ m ∈ Finset.Icc 1 M₀, (4 : ℝ) / (4 * (m : ℝ) ^ 2 - 1) =
      2 - 2 / (2 * (M₀ : ℝ) + 1) := by
  induction M₀ with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih]
    push_cast
    have h1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have h2 : (2 * ((k : ℝ) + 1) + 1) ≠ 0 := by positivity
    have h3 : (4 * ((k : ℝ) + 1) ^ 2 - 1) ≠ 0 := by
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    field_simp [h1, h2, h3]
    ring

private lemma abs_sin_periodic_pi : Function.Periodic (fun x : ℝ => ((|Real.sin x| : ℝ) : ℂ)) Real.pi := by
  intro x
  simp [Real.sin_add_pi]

private noncomputable def absSinCircleMap : C(AddCircle Real.pi, ℂ) where
  toFun := abs_sin_periodic_pi.lift
  continuous_toFun :=
    continuous_coinduced_dom.mpr (Complex.continuous_ofReal.comp (continuous_abs.comp Real.continuous_sin))

private instance : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩

private lemma fourierCoeff_absSinCircle (n : ℤ) :
    fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n =
      ((-2 / (Real.pi * (4 * (n : ℝ) ^ 2 - 1)) : ℝ) : ℂ) := by
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  -- Express `fourierCoeff absSinCircleMap n` as `fourierCoeffOn Real.pi_pos (fun x => (Real.sin x : ℂ)) n`!
  have hfc_on : fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n =
      fourierCoeffOn Real.pi_pos (fun x : ℝ => ((Real.sin x : ℝ) : ℂ)) n := by
    rw [fourierCoeff_eq_intervalIntegral absSinCircleMap n 0, zero_add,
      fourierCoeffOn_eq_integral, sub_zero]
    congr 1
    refine intervalIntegral.integral_congr_ae (MeasureTheory.ae_of_all _ fun x hx => ?_)
    rw [Set.uIoc_of_le Real.pi_pos.le] at hx
    have hsin_nn : 0 ≤ Real.sin x := Real.sin_nonneg_of_mem_Icc ⟨hx.1.le, hx.2⟩
    change fourier (-n) (x : AddCircle Real.pi) • abs_sin_periodic_pi.lift (x : AddCircle Real.pi) = _
    rw [Function.Periodic.lift_coe, abs_of_nonneg hsin_nn]
  rw [hfc_on]
  by_cases hn : n = 0
  · subst hn
    rw [fourierCoeffOn_eq_integral]
    simp only [sub_zero, neg_zero, fourier_zero, one_smul, Int.cast_zero, sq, mul_zero, zero_sub]
    have hint : ∫ x in (0 : ℝ)..Real.pi, ((Real.sin x : ℝ) : ℂ) = (2 : ℂ) := by
      have hr : ∫ x in (0 : ℝ)..Real.pi, Real.sin x = 2 := by
        have hd : ∀ x ∈ Set.uIcc (0 : ℝ) Real.pi,
            HasDerivAt (-Real.cos) (Real.sin x) x := fun x _ => by
          simpa only [neg_neg] using (Real.hasDerivAt_cos x).neg
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Real.continuous_sin.intervalIntegrable 0 Real.pi)]
        simp [Pi.neg_apply]
        norm_num
      have hc := intervalIntegral.integral_ofReal (μ := MeasureTheory.volume)
        (f := Real.sin) (a := (0 : ℝ)) (b := Real.pi)
      rw [hc, hr]; norm_num
    rw [hint, Complex.real_smul]
    simp only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat,
      Complex.ofReal_mul, Complex.ofReal_one]
    field_simp [hpi_ne]
  · -- Apply `fourierCoeffOn_of_hasDerivAt` twice to `sin` and `cos` on `[0, π]`!
    have hsin_d : ∀ x ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun t : ℝ => ((Real.sin t : ℝ) : ℂ)) ((Real.cos x : ℝ) : ℂ) x := fun x _ =>
      (Real.hasDerivAt_sin x).ofReal_comp
    have hcos_d : ∀ x ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun t : ℝ => ((Real.cos t : ℝ) : ℂ)) ((-Real.sin x : ℝ) : ℂ) x := fun x _ =>
      (Real.hasDerivAt_cos x).ofReal_comp
    have hcos_int : IntervalIntegrable (fun t : ℝ => ((Real.cos t : ℝ) : ℂ))
        MeasureTheory.volume 0 Real.pi :=
      (Complex.continuous_ofReal.comp Real.continuous_cos).intervalIntegrable 0 Real.pi
    have hnsin_int : IntervalIntegrable (fun t : ℝ => ((-Real.sin t : ℝ) : ℂ))
        MeasureTheory.volume 0 Real.pi :=
      (Complex.continuous_ofReal.comp Real.continuous_sin.neg).intervalIntegrable 0 Real.pi
    have hstep1 := fourierCoeffOn_of_hasDerivAt Real.pi_pos hn hsin_d hcos_int
    have hstep2 := fourierCoeffOn_of_hasDerivAt Real.pi_pos hn hcos_d hnsin_int
    have hneg_fc : fourierCoeffOn Real.pi_pos (fun t : ℝ => ((-Real.sin t : ℝ) : ℂ)) n =
        -fourierCoeffOn Real.pi_pos (fun t : ℝ => ((Real.sin t : ℝ) : ℂ)) n := by
      rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral]
      simp_rw [Complex.ofReal_neg, smul_neg, intervalIntegral.integral_neg, smul_neg]
    rw [hneg_fc] at hstep2
    have hf0 : fourier (T := Real.pi - 0) (-n) ((0 : ℝ) : AddCircle (Real.pi - 0)) = 1 := by
      have : Fact (0 < Real.pi - 0) := ⟨by linarith [Real.pi_pos]⟩
      change fourier (-n) (0 : AddCircle (Real.pi - 0)) = 1
      exact fourier_eval_zero (-n)
    simp only [Real.sin_pi, Real.sin_zero, Real.cos_pi, Real.cos_zero, sub_zero,
      Complex.ofReal_zero, Complex.ofReal_neg, Complex.ofReal_one, hf0, one_mul] at hstep1 hstep2
    set c := fourierCoeffOn Real.pi_pos (fun x : ℝ => ((Real.sin x : ℝ) : ℂ)) n
    set d := fourierCoeffOn Real.pi_pos (fun x : ℝ => ((Real.cos x : ℝ) : ℂ)) n
    have hnC : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
    have h4n2 : (4 * (n : ℝ) ^ 2 - 1 : ℝ) ≠ 0 := by
      have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
      have hsq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith [sq_abs (n : ℝ)]
      linarith
    have h4n2C : (4 * (n : ℂ) ^ 2 - 1 : ℂ) ≠ 0 := by exact_mod_cast h4n2
    have hI_ne : Complex.I ≠ 0 := Complex.I_ne_zero
    have hden_ne : (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpi_ne) hI_ne) hnC
    have h1' : (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) * c = -(Real.pi : ℂ) * d := by
      have := congrArg ((-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) * ·) hstep1
      rw [← mul_assoc, mul_one_div_cancel hden_ne, one_mul] at this
      linear_combination this
    have h2' : (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) * d = -2 + (Real.pi : ℂ) * c := by
      have := congrArg ((-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) * ·) hstep2
      rw [← mul_assoc, mul_one_div_cancel hden_ne, one_mul] at this
      linear_combination this
    have hcomb : (4 * (n : ℂ) ^ 2 - 1) * (Real.pi : ℂ) * c = -2 := by
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      have heq : (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) *
            ((-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) * c) =
          -(Real.pi : ℂ) * ((-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) * d) := by
        rw [h1']; ring
      rw [h2'] at heq
      have hpi2 : (Real.pi : ℂ) * ((4 * (n : ℂ) ^ 2 - 1) * (Real.pi : ℂ) * c + 2) = 0 := by
        linear_combination -heq + 4 * (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2 * c * hI2
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hpi2).resolve_left hpi_ne)
    simp only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_mul,
      Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_intCast, Complex.ofReal_one]
    rw [eq_div_iff (mul_ne_zero hpi_ne h4n2C)]
    linear_combination hcomb

private lemma summable_norm_fourierCoeff_absSinCircle :
    Summable (fun n : ℤ => ‖fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n‖) := by
  have hnorm_sum_pos : Summable (fun m : ℕ => (2 : ℝ) / (Real.pi * (4 * ((m + 1 : ℕ) : ℝ) ^ 2 - 1))) := by
    have hbd : ∀ N : ℕ, ∑ m ∈ Finset.range N,
        (2 : ℝ) / (Real.pi * (4 * ((m + 1 : ℕ) : ℝ) ^ 2 - 1)) ≤ 1 / Real.pi := by
      intro N
      have hre : ∑ m ∈ Finset.range N, (2 : ℝ) / (Real.pi * (4 * ((m + 1 : ℕ) : ℝ) ^ 2 - 1)) =
          (1 / (2 * Real.pi)) * ∑ m ∈ Finset.Icc 1 N, (4 : ℝ) / (4 * (m : ℝ) ^ 2 - 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij (fun m => m + 1)
          (fun m hm => Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hm; omega⟩)
          (fun _ _ _ _ h => by dsimp only at h; omega)
          (fun m hm => ⟨m - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega)),
            by dsimp only; have := Finset.mem_Icc.mp hm; omega⟩)
          (fun m _ => by
            have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
            have hden : 4 * ((m + 1 : ℕ) : ℝ) ^ 2 - 1 ≠ 0 := by push_cast; nlinarith
            field_simp [Real.pi_pos.ne', hden]; norm_num)
      rw [hre, sum_four_div_four_sq_sub_one N]
      have hpos : 0 < 2 / (2 * (N : ℝ) + 1) := by positivity
      have h12 : 0 < 1 / (2 * Real.pi) := by positivity
      have heq1 : (1 / (2 * Real.pi)) * 2 = 1 / Real.pi := by field_simp [Real.pi_pos.ne']
      nlinarith
    exact summable_of_sum_range_le (fun m => by
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hden : 0 ≤ 4 * ((m + 1 : ℕ) : ℝ) ^ 2 - 1 := by push_cast; nlinarith
      exact div_nonneg (by norm_num) (mul_nonneg Real.pi_pos.le hden)) hbd
  rw [summable_int_iff_summable_nat_and_neg]
  have hcoeff_norm : ∀ n : ℤ, ‖fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n‖ =
      2 / (Real.pi * |4 * (n : ℝ) ^ 2 - 1|) := fun n => by
    rw [fourierCoeff_absSinCircle n, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg,
      abs_of_pos two_pos, abs_mul, abs_of_pos Real.pi_pos]
  simp_rw [hcoeff_norm]
  constructor
  · rw [← summable_nat_add_iff 1]
    refine hnorm_sum_pos.congr fun m => ?_
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hpos : 0 < 4 * ((m + 1 : ℕ) : ℝ) ^ 2 - 1 := by push_cast; nlinarith
    simp only [Int.cast_natCast, abs_of_pos hpos]
  · rw [← summable_nat_add_iff 1]
    refine hnorm_sum_pos.congr fun m => ?_
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hpos : 0 < 4 * ((m + 1 : ℕ) : ℝ) ^ 2 - 1 := by push_cast; nlinarith
    simp only [Int.cast_neg, Int.cast_natCast, neg_sq, abs_of_pos hpos]

private lemma absSinCircle_partial_sum_re (θ : ℝ) (M₀ : ℕ) :
    (∑ n ∈ Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ),
        fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n •
          fourier (T := Real.pi) n (θ : AddCircle Real.pi)).re =
      2 / Real.pi - (4 / Real.pi) *
        ∑ m ∈ Finset.Icc 1 M₀, Real.cos (2 * (m : ℝ) * θ) / (4 * (m : ℝ) ^ 2 - 1) := by
  have hsplit : Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ) = insert (0 : ℤ)
      ((Finset.Icc 1 M₀).image (fun m : ℕ => (m : ℤ)) ∪
       (Finset.Icc 1 M₀).image (fun m : ℕ => -(m : ℤ))) := by
    ext z; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    constructor
    · intro ⟨h1, h2⟩
      rcases lt_trichotomy z 0 with hlt | rfl | hgt
      · right; right; exact ⟨(-z).toNat, ⟨by omega, by omega⟩, by omega⟩
      · left; rfl
      · right; left; exact ⟨z.toNat, ⟨by omega, by omega⟩, by omega⟩
    · rintro (rfl | ⟨m, ⟨hm1, hm2⟩, rfl⟩ | ⟨m, ⟨hm1, hm2⟩, rfl⟩) <;> omega
  have h0_nmem : (0 : ℤ) ∉ (Finset.Icc 1 M₀).image (fun m : ℕ => (m : ℤ)) ∪
      (Finset.Icc 1 M₀).image (fun m : ℕ => -(m : ℤ)) := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc]; omega
  have hdisj : Disjoint ((Finset.Icc 1 M₀).image (fun m : ℕ => (m : ℤ)))
      ((Finset.Icc 1 M₀).image (fun m : ℕ => -(m : ℤ))) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rcases Finset.mem_image.mp hz1 with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hz2 with ⟨b, hb, hba⟩
    have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega
  rw [hsplit, Finset.sum_insert h0_nmem, Finset.sum_union hdisj,
    Finset.sum_image (f := fun n : ℤ => fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n •
      fourier (T := Real.pi) n (θ : AddCircle Real.pi)) (g := fun m : ℕ => (m : ℤ))
      (fun _ _ _ _ h => Int.ofNat.inj h),
    Finset.sum_image (f := fun n : ℤ => fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n •
      fourier (T := Real.pi) n (θ : AddCircle Real.pi)) (g := fun m : ℕ => -(m : ℤ))
      (fun _ _ _ _ h => Int.ofNat.inj (neg_inj.mp h))]
  rw [Complex.add_re, Complex.add_re, Complex.re_sum, Complex.re_sum, ← Finset.sum_add_distrib]
  have h0_term : (fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) 0 •
      fourier (T := Real.pi) 0 (θ : AddCircle Real.pi)).re = 2 / Real.pi := by
    rw [fourierCoeff_absSinCircle 0, fourier_zero, smul_eq_mul, mul_one, Complex.ofReal_re]
    simp [neg_div, div_neg]
  rw [h0_term]
  have hpair : ∀ m ∈ Finset.Icc 1 M₀,
      (fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) (m : ℤ) •
        fourier (T := Real.pi) (m : ℤ) (θ : AddCircle Real.pi)).re +
      (fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) (-(m : ℤ)) •
        fourier (T := Real.pi) (-(m : ℤ)) (θ : AddCircle Real.pi)).re =
      -((4 / Real.pi) * (Real.cos (2 * (m : ℝ) * θ) / (4 * (m : ℝ) ^ 2 - 1))) := by
    intro m hm
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hm).1
    have hden : (4 * (m : ℝ) ^ 2 - 1) ≠ 0 := by nlinarith
    rw [fourierCoeff_absSinCircle (m : ℤ), fourierCoeff_absSinCircle (-(m : ℤ)),
      smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    have hf_re : ∀ z : ℤ, (fourier (T := Real.pi) z (θ : AddCircle Real.pi) : ℂ).re =
        Real.cos (2 * (z : ℝ) * θ) := fun z => by
      rw [fourier_coe_apply]
      have hang : 2 * Real.pi * Complex.I * (z : ℂ) * (θ : ℂ) / (Real.pi : ℂ) =
          ((2 * (z : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
        have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
        field_simp [hpi_ne]; push_cast; ring
      rw [hang, Complex.exp_ofReal_mul_I_re]
    rw [hf_re (m : ℤ), hf_re (-(m : ℤ))]
    simp only [Int.cast_neg, Int.cast_natCast, neg_sq, mul_neg, neg_mul, Real.cos_neg]
    field_simp [Real.pi_pos.ne', hden]
    ring
  rw [Finset.sum_congr rfl hpair, Finset.sum_neg_distrib, ← Finset.mul_sum, sub_eq_add_neg]

private lemma absSinCircle_tail_norm_le (M₀ : ℕ) :
    ∑' n : {n : ℤ // n ∉ Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ)},
        ‖fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n.1‖ ≤
      (2 / Real.pi) / (2 * (M₀ : ℝ) + 1) := by
  let S : Finset ℤ := Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ)
  have hnorm_summable := summable_norm_fourierCoeff_absSinCircle
  have hhs_rw : HasSum (fun n : ℤ => ‖fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n‖)
      (((∑' n : ℤ, ‖fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n‖) -
        ∑ n ∈ S, ‖fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n‖) +
       ∑ n ∈ S, ‖fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n‖) := by
    rw [sub_add_cancel]
    exact hnorm_summable.hasSum
  have hhs := (S.hasSum_compl_iff).mpr hhs_rw
  have hle_eq : ∑' n : {n : ℤ // n ∉ S},
        ‖fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n.1‖ =
      (∑' n : ℤ, ‖fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n‖) -
      ∑ n ∈ S, ‖fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n‖ := hhs.tsum_eq
  rw [hle_eq]
  have hpart_norm : ∀ N : ℕ,
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ‖fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n‖ =
      4 / Real.pi - (2 / Real.pi) / (2 * (N : ℝ) + 1) := fun N => by
    have hsplit : Finset.Icc (-(N : ℤ)) (N : ℤ) = insert (0 : ℤ)
        ((Finset.Icc 1 N).image (fun m : ℕ => (m : ℤ)) ∪
         (Finset.Icc 1 N).image (fun m : ℕ => -(m : ℤ))) := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
      constructor
      · intro ⟨h1, h2⟩
        rcases lt_trichotomy z 0 with hlt | rfl | hgt
        · right; right; exact ⟨(-z).toNat, ⟨by omega, by omega⟩, by omega⟩
        · left; rfl
        · right; left; exact ⟨z.toNat, ⟨by omega, by omega⟩, by omega⟩
      · rintro (rfl | ⟨m, ⟨hm1, hm2⟩, rfl⟩ | ⟨m, ⟨hm1, hm2⟩, rfl⟩) <;> omega
    have h0_nm : (0 : ℤ) ∉ (Finset.Icc 1 N).image (fun m : ℕ => (m : ℤ)) ∪
        (Finset.Icc 1 N).image (fun m : ℕ => -(m : ℤ)) := by
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc]; omega
    have hdisj : Disjoint ((Finset.Icc 1 N).image (fun m : ℕ => (m : ℤ)))
        ((Finset.Icc 1 N).image (fun m : ℕ => -(m : ℤ))) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      rcases Finset.mem_image.mp hz1 with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hz2 with ⟨b, hb, hba⟩
      have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega
    rw [hsplit, Finset.sum_insert h0_nm, Finset.sum_union hdisj,
      Finset.sum_image (f := fun n : ℤ => ‖fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n‖)
        (g := fun m : ℕ => (m : ℤ)) (fun _ _ _ _ h => Int.ofNat.inj h),
      Finset.sum_image (f := fun n : ℤ => ‖fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n‖)
        (g := fun m : ℕ => -(m : ℤ)) (fun _ _ _ _ h => Int.ofNat.inj (neg_inj.mp h)),
      ← Finset.sum_add_distrib]
    have h0n : ‖fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) 0‖ = 2 / Real.pi := by
      rw [fourierCoeff_absSinCircle 0, Complex.norm_real, Real.norm_eq_abs]
      simp; positivity
    rw [h0n]
    have hmn : ∀ m ∈ Finset.Icc 1 N,
        ‖fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) (m : ℤ)‖ +
        ‖fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) (-(m : ℤ))‖ =
        (1 / Real.pi) * ((4 : ℝ) / (4 * (m : ℝ) ^ 2 - 1)) := by
      intro m hm
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hm).1
      have hpos : 0 < 4 * (m : ℝ) ^ 2 - 1 := by nlinarith
      rw [fourierCoeff_absSinCircle (m : ℤ), fourierCoeff_absSinCircle (-(m : ℤ)),
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      simp only [Int.cast_neg, Int.cast_natCast, neg_sq, abs_div, abs_neg,
        abs_of_pos (two_pos : (0 : ℝ) < 2), abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hpos]
      field_simp [Real.pi_pos.ne', hpos.ne']
      ring
    rw [Finset.sum_congr rfl hmn, ← Finset.mul_sum, sum_four_div_four_sq_sub_one N]
    ring
  have htotal_le : ∑' n : ℤ, ‖fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n‖ ≤
      4 / Real.pi := by
    refine hnorm_summable.tsum_le_of_sum_le (fun F => ?_)
    let N : ℕ := F.sup fun z => z.natAbs
    have hsub : F ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ) := fun z hz => by
      have hle : z.natAbs ≤ N := Finset.le_sup (f := fun w : ℤ => w.natAbs) hz
      rw [Finset.mem_Icc]; omega
    calc ∑ n ∈ F, ‖fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n‖
        ≤ ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            ‖fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _
      _ = 4 / Real.pi - (2 / Real.pi) / (2 * (N : ℝ) + 1) := hpart_norm N
      _ ≤ 4 / Real.pi := by
          have : 0 ≤ (2 / Real.pi) / (2 * (N : ℝ) + 1) := by positivity
          linarith
  have hS_norm := hpart_norm M₀
  linarith

/-- **Exact Truncated Fourier Series Bound for `|sin θ|` (via `AddCircle`):**
For EVERY `θ : ℝ` and EVERY `M₀ : ℕ`:
`||sin θ| - (2/π - (4/π) ∑_{m=1}^{M₀} cos(2 m θ) / (4 m² - 1))| ≤ (2/π) / (2 M₀ + 1)`! -/
theorem abs_sin_fourier_trunc_le (θ : ℝ) (M₀ : ℕ) :
    abs (|Real.sin θ| -
      (2 / Real.pi - (4 / Real.pi) *
        ∑ m ∈ Finset.Icc 1 M₀, Real.cos (2 * (m : ℝ) * θ) / (4 * (m : ℝ) ^ 2 - 1))) ≤
      (2 / Real.pi) / (2 * (M₀ : ℝ) + 1) := by
  have hnorm_summable := summable_norm_fourierCoeff_absSinCircle
  have hs_fc : Summable (fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ)) :=
    Summable.of_norm hnorm_summable
  have hpt := has_pointwise_sum_fourier_series_of_summable (T := Real.pi) (f := absSinCircleMap) hs_fc
    (θ : AddCircle Real.pi)
  have heval : absSinCircleMap (θ : AddCircle Real.pi) = ((|Real.sin θ| : ℝ) : ℂ) :=
    Function.Periodic.lift_coe abs_sin_periodic_pi θ
  rw [heval] at hpt
  let S : Finset ℤ := Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ)
  have hf_norm : ∀ n : ℤ, ‖(fourier (T := Real.pi) n (θ : AddCircle Real.pi) : ℂ)‖ = 1 := fun n => by
    rw [fourier_apply, Circle.norm_coe]
  have hterm_summable : Summable (fun n : ℤ =>
      ‖fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n •
        fourier (T := Real.pi) n (θ : AddCircle Real.pi)‖) := by
    refine hnorm_summable.congr fun n => ?_
    rw [norm_smul, hf_norm, mul_one]
  have htail_hasSum : HasSum (fun n : {n : ℤ // n ∉ S} =>
      fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n.1 •
        fourier (T := Real.pi) n.1 (θ : AddCircle Real.pi))
      (((|Real.sin θ| : ℝ) : ℂ) -
        ∑ n ∈ S, fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n •
          fourier (T := Real.pi) n (θ : AddCircle Real.pi)) := by
    have hpt_rw : HasSum (fun n : ℤ =>
        fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n •
          fourier (T := Real.pi) n (θ : AddCircle Real.pi))
        ((((|Real.sin θ| : ℝ) : ℂ) -
          ∑ n ∈ S, fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n •
            fourier (T := Real.pi) n (θ : AddCircle Real.pi)) +
         ∑ n ∈ S, fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n •
            fourier (T := Real.pi) n (θ : AddCircle Real.pi)) := by
      rw [sub_add_cancel]; exact hpt
    exact (S.hasSum_compl_iff).mpr hpt_rw
  have htail_norm : ‖((|Real.sin θ| : ℝ) : ℂ) -
      ∑ n ∈ S, fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n •
        fourier (T := Real.pi) n (θ : AddCircle Real.pi)‖ ≤
      ∑' n : {n : ℤ // n ∉ S},
        ‖fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n.1‖ := by
    have hle := norm_tsum_le_tsum_norm (hterm_summable.subtype (fun n : ℤ => n ∉ S))
    rw [htail_hasSum.tsum_eq] at hle
    refine hle.trans_eq (tsum_congr fun n => ?_)
    rw [norm_smul, hf_norm, mul_one]
  have hre_le : abs (|Real.sin θ| -
      (2 / Real.pi - (4 / Real.pi) *
        ∑ m ∈ Finset.Icc 1 M₀, Real.cos (2 * (m : ℝ) * θ) / (4 * (m : ℝ) ^ 2 - 1))) ≤
      ‖((|Real.sin θ| : ℝ) : ℂ) -
        ∑ n ∈ S, fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n •
          fourier (T := Real.pi) n (θ : AddCircle Real.pi)‖ := by
    rw [← absSinCircle_partial_sum_re θ M₀, ← Complex.ofReal_re (|Real.sin θ|), ← Complex.sub_re]
    exact Complex.abs_re_le_norm _
  exact hre_le.trans (htail_norm.trans (absSinCircle_tail_norm_le M₀))


/-! ### 4A. Operator-Norm Algebra, Gram Gershgorin, & Sharp Odd-Harmonic Staircase -/

theorem hasOpNormLe_transpose {X Y : Type*} [Fintype X] [Fintype Y]
    {M : Matrix X Y ℝ} {B : ℝ} (hB : HasOpNormLe M B) :
    HasOpNormLe Mᵀ B := by
  refine ⟨hB.1, fun u => ?_⟩
  set w : Y → ℝ := fun y => ∑ x : X, M x y * u x
  have hw_eq : (∑ y : Y, (∑ x : X, Mᵀ y x * u x) ^ 2) = ∑ y : Y, w y ^ 2 := by
    refine Finset.sum_congr rfl fun y _ => ?_
    simp [w, Matrix.transpose_apply]
  rw [hw_eq]
  have hbil : ∑ y : Y, w y ^ 2 = ∑ x : X, ∑ y : Y, M x y * u x * w y := by
    calc (∑ y : Y, w y ^ 2)
        = ∑ y : Y, (∑ x : X, M x y * u x) * w y := Finset.sum_congr rfl fun y _ => by simp [w, sq]
      _ = ∑ y : Y, ∑ x : X, M x y * u x * w y :=
          Finset.sum_congr rfl fun y _ => Finset.sum_mul _ _ _
      _ = ∑ x : X, ∑ y : Y, M x y * u x * w y := Finset.sum_comm
  have hle := bilinear_abs_le_of_hasOpNormLe hB u w
  have hw_nn : 0 ≤ ∑ y : Y, w y ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hu_nn : 0 ≤ ∑ x : X, u x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← hbil, abs_of_nonneg hw_nn] at hle
  by_cases hw0 : ∑ y : Y, w y ^ 2 = 0
  · rw [hw0]; positivity
  · have hw_pos : 0 < ∑ y : Y, w y ^ 2 := lt_of_le_of_ne hw_nn (Ne.symm hw0)
    have hsq_pos : 0 < Real.sqrt (∑ y : Y, w y ^ 2) := Real.sqrt_pos.mpr hw_pos
    have hdiv : Real.sqrt (∑ y : Y, w y ^ 2) ≤ B * Real.sqrt (∑ x : X, u x ^ 2) := by
      have hmul : Real.sqrt (∑ y : Y, w y ^ 2) * Real.sqrt (∑ y : Y, w y ^ 2) ≤
          B * Real.sqrt (∑ x : X, u x ^ 2) * Real.sqrt (∑ y : Y, w y ^ 2) := by
        rwa [Real.mul_self_sqrt hw_nn]
      exact le_of_mul_le_mul_right hmul hsq_pos
    have hsq := pow_le_pow_left₀ hsq_pos.le hdiv 2
    rw [Real.sq_sqrt hw_nn, mul_pow, Real.sq_sqrt hu_nn] at hsq
    exact hsq

theorem hasOpNormLe_smul {X Y : Type*} [Fintype X] [Fintype Y]
    {M : Matrix X Y ℝ} {B : ℝ} (hB : HasOpNormLe M B) (c : ℝ) :
    HasOpNormLe (c • M) (|c| * B) := by
  refine ⟨mul_nonneg (abs_nonneg c) hB.1, fun v => ?_⟩
  have h1 : ∑ x : X, (∑ y : Y, (c • M) x y * v y) ^ 2 =
      c ^ 2 * ∑ x : X, (∑ y : Y, M x y * v y) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hi : ∑ y : Y, (c • M) x y * v y = c * ∑ y : Y, M x y * v y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by simp [Matrix.smul_apply, mul_assoc]
    rw [hi, mul_pow]
  rw [h1, mul_pow, sq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hB.2 v) (sq_nonneg c)

theorem hasOpNormLe_add {X Y : Type*} [Fintype X] [Fintype Y]
    {M₁ M₂ : Matrix X Y ℝ} {B₁ B₂ : ℝ} (h₁ : HasOpNormLe M₁ B₁) (h₂ : HasOpNormLe M₂ B₂) :
    HasOpNormLe (M₁ + M₂) (B₁ + B₂) := by
  refine ⟨add_nonneg h₁.1 h₂.1, fun v => ?_⟩
  let a : X → ℝ := fun x => ∑ y : Y, M₁ x y * v y
  let b : X → ℝ := fun x => ∑ y : Y, M₂ x y * v y
  have hexp : ∑ x : X, (∑ y : Y, (M₁ + M₂) x y * v y) ^ 2 = ∑ x : X, (a x + b x) ^ 2 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1; simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib, a, b]
  rw [hexp]
  have ha_nn : 0 ≤ ∑ x : X, a x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb_nn : 0 ≤ ∑ x : X, b x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv_nn : 0 ≤ ∑ y : Y, v y ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs : ∑ x : X, a x * b x ≤ Real.sqrt (∑ x : X, a x ^ 2) * Real.sqrt (∑ x : X, b x ^ 2) := by
    have hsq : (∑ x : X, a x * b x) ^ 2 ≤ (∑ x : X, a x ^ 2) * (∑ x : X, b x ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
    have hsq2 : (∑ x : X, a x ^ 2) * (∑ x : X, b x ^ 2) =
        (Real.sqrt (∑ x : X, a x ^ 2) * Real.sqrt (∑ x : X, b x ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn]
    exact le_of_sq_le_sq (hsq.trans_eq hsq2) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have ha_le : Real.sqrt (∑ x : X, a x ^ 2) ≤ B₁ * Real.sqrt (∑ y : Y, v y ^ 2) := by
    rw [← Real.sqrt_sq h₁.1, ← Real.sqrt_mul (sq_nonneg B₁)]
    exact Real.sqrt_le_sqrt (h₁.2 v)
  have hb_le : Real.sqrt (∑ x : X, b x ^ 2) ≤ B₂ * Real.sqrt (∑ y : Y, v y ^ 2) := by
    rw [← Real.sqrt_sq h₂.1, ← Real.sqrt_mul (sq_nonneg B₂)]
    exact Real.sqrt_le_sqrt (h₂.2 v)
  have hsum_sq : ∑ x : X, (a x + b x) ^ 2 =
      (∑ x : X, a x ^ 2) + 2 * (∑ x : X, a x * b x) + (∑ x : X, b x ^ 2) := by
    have : ∀ x : X, (a x + b x) ^ 2 = a x ^ 2 + 2 * (a x * b x) + b x ^ 2 := fun _ => by ring
    simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum_sq]
  have hcross : Real.sqrt (∑ x : X, a x ^ 2) * Real.sqrt (∑ x : X, b x ^ 2) ≤
      (B₁ * Real.sqrt (∑ y : Y, v y ^ 2)) * (B₂ * Real.sqrt (∑ y : Y, v y ^ 2)) :=
    mul_le_mul ha_le hb_le (Real.sqrt_nonneg _) (mul_nonneg h₁.1 (Real.sqrt_nonneg _))
  have hprod : (B₁ * Real.sqrt (∑ y : Y, v y ^ 2)) * (B₂ * Real.sqrt (∑ y : Y, v y ^ 2)) =
      B₁ * B₂ * ∑ y : Y, v y ^ 2 := by
    have : Real.sqrt (∑ y : Y, v y ^ 2) * Real.sqrt (∑ y : Y, v y ^ 2) = ∑ y : Y, v y ^ 2 :=
      Real.mul_self_sqrt hv_nn
    linear_combination B₁ * B₂ * this
  have h1v := h₁.2 v
  have h2v := h₂.2 v
  nlinarith

theorem hasOpNormLe_sum {ι X Y : Type*} [Fintype X] [Fintype Y]
    (s : Finset ι) (M : ι → Matrix X Y ℝ) (B : ι → ℝ)
    (hB : ∀ i ∈ s, HasOpNormLe (M i) (B i)) :
    HasOpNormLe (∑ i ∈ s, M i) (∑ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨le_rfl, fun v => by simp⟩
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact hasOpNormLe_add (hB a (Finset.mem_insert_self a t))
      (ih fun i hi => hB i (Finset.mem_insert_of_mem hi))

theorem hasOpNormLe_mono {X Y : Type*} [Fintype X] [Fintype Y]
    {M : Matrix X Y ℝ} {B₁ B₂ : ℝ} (h : HasOpNormLe M B₁) (hle : B₁ ≤ B₂) :
    HasOpNormLe M B₂ :=
  ⟨h.1.trans hle, fun v => (h.2 v).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ h.1 hle 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _))⟩

/-- **Gram Gershgorin Operator-Norm Theorem:** -/
theorem hasOpNormLe_of_gram_gershgorin {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (M : Matrix X Y ℝ) (D R : ℝ) (hDR : 0 ≤ D + R)
    (hdiag : ∀ v : Y, ∑ u : X, M u v * M u v ≤ D)
    (hoff : ∀ v₁ : Y, ∑ v₂ ∈ Finset.univ.erase v₁, |∑ u : X, M u v₁ * M u v₂| ≤ R) :
    HasOpNormLe M (Real.sqrt (D + R)) := by
  refine ⟨Real.sqrt_nonneg _, fun w => ?_⟩
  rw [Real.sq_sqrt hDR]
  let G : Y → Y → ℝ := fun v₁ v₂ => ∑ u : X, M u v₁ * M u v₂
  have hsym : ∀ v₁ v₂, G v₁ v₂ = G v₂ v₁ := fun v₁ v₂ =>
    Finset.sum_congr rfl fun u _ => mul_comm _ _
  have hexpand : (∑ u : X, (∑ v : Y, M u v * w v) ^ 2) =
      ∑ v₁ : Y, ∑ v₂ : Y, G v₁ v₂ * (w v₁ * w v₂) := by
    calc (∑ u : X, (∑ v : Y, M u v * w v) ^ 2)
        = ∑ u : X, (∑ v₁ : Y, M u v₁ * w v₁) * (∑ v₂ : Y, M u v₂ * w v₂) := by simp_rw [sq]
      _ = ∑ u : X, ∑ v₁ : Y, ∑ v₂ : Y, (M u v₁ * M u v₂) * (w v₁ * w v₂) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun v₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v₂ _ => by ring
      _ = ∑ v₁ : Y, ∑ v₂ : Y, G v₁ v₂ * (w v₁ * w v₂) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v₂ _ => by rw [← Finset.sum_mul]
  rw [hexpand]
  have hsplit : ∀ v₁ : Y,
      (∑ v₂ : Y, G v₁ v₂ * (w v₁ * w v₂)) =
        G v₁ v₁ * w v₁ ^ 2 + ∑ v₂ ∈ Finset.univ.erase v₁, G v₁ v₂ * (w v₁ * w v₂) := fun v₁ => by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₁), sq]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have h1 : (∑ v₁ : Y, G v₁ v₁ * w v₁ ^ 2) ≤ D * ∑ v₁ : Y, w v₁ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v₁ _ => mul_le_mul_of_nonneg_right (hdiag v₁) (sq_nonneg _)
  have h2 : (∑ v₁ : Y, ∑ v₂ ∈ Finset.univ.erase v₁, G v₁ v₂ * (w v₁ * w v₂)) ≤
      R * ∑ v₁ : Y, w v₁ ^ 2 := by
    have hpt : ∀ v₁ v₂ : Y, G v₁ v₂ * (w v₁ * w v₂) ≤
        |G v₁ v₂| * (w v₁ ^ 2 + w v₂ ^ 2) / 2 := fun v₁ v₂ => by
      have hab : |w v₁ * w v₂| ≤ (w v₁ ^ 2 + w v₂ ^ 2) / 2 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (w v₁ - w v₂), sq_nonneg (w v₁ + w v₂)]
      calc G v₁ v₂ * (w v₁ * w v₂)
          ≤ |G v₁ v₂ * (w v₁ * w v₂)| := le_abs_self _
        _ = |G v₁ v₂| * |w v₁ * w v₂| := abs_mul _ _
        _ ≤ |G v₁ v₂| * ((w v₁ ^ 2 + w v₂ ^ 2) / 2) := mul_le_mul_of_nonneg_left hab (abs_nonneg _)
        _ = |G v₁ v₂| * (w v₁ ^ 2 + w v₂ ^ 2) / 2 := by ring
    have hsym_sum :
        (∑ v₁ : Y, ∑ v₂ ∈ Finset.univ.erase v₁, |G v₁ v₂| * (w v₁ ^ 2 + w v₂ ^ 2) / 2) =
        ∑ v₁ : Y, (∑ v₂ ∈ Finset.univ.erase v₁, |G v₁ v₂|) * w v₁ ^ 2 := by
      have hhalf : ∀ v₁ v₂ : Y, |G v₁ v₂| * (w v₁ ^ 2 + w v₂ ^ 2) / 2 =
          |G v₁ v₂| * w v₁ ^ 2 / 2 + |G v₁ v₂| * w v₂ ^ 2 / 2 := fun _ _ => by ring
      simp_rw [hhalf, Finset.sum_add_distrib]
      have hsecond : (∑ v₁ : Y, ∑ v₂ ∈ Finset.univ.erase v₁, |G v₁ v₂| * w v₂ ^ 2 / 2) =
          ∑ v₁ : Y, ∑ v₂ ∈ Finset.univ.erase v₁, |G v₁ v₂| * w v₁ ^ 2 / 2 := by
        have hfilt : ∀ (f : Y → Y → ℝ),
            (∑ v₁ : Y, ∑ v₂ ∈ Finset.univ.erase v₁, f v₁ v₂) =
            ∑ v₁ : Y, ∑ v₂ : Y, if v₂ ≠ v₁ then f v₁ v₂ else 0 := fun f => by
          refine Finset.sum_congr rfl fun v₁ _ => ?_
          rw [← Finset.sum_filter]
          congr 1; ext v₂; simp [Finset.mem_erase]
        rw [hfilt, hfilt, Finset.sum_comm]
        refine Finset.sum_congr rfl fun v₁ _ => Finset.sum_congr rfl fun v₂ _ => ?_
        by_cases h : v₁ = v₂
        · subst h; simp
        · simp [h, Ne.symm h, hsym v₂ v₁]
      rw [hsecond, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v₁ _ => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v₂ _ => by ring
    calc (∑ v₁ : Y, ∑ v₂ ∈ Finset.univ.erase v₁, G v₁ v₂ * (w v₁ * w v₂))
        ≤ ∑ v₁ : Y, ∑ v₂ ∈ Finset.univ.erase v₁, |G v₁ v₂| * (w v₁ ^ 2 + w v₂ ^ 2) / 2 :=
          Finset.sum_le_sum fun v₁ _ => Finset.sum_le_sum fun v₂ _ => hpt v₁ v₂
      _ = ∑ v₁ : Y, (∑ v₂ ∈ Finset.univ.erase v₁, |G v₁ v₂|) * w v₁ ^ 2 := hsym_sum
      _ ≤ ∑ v₁ : Y, R * w v₁ ^ 2 :=
          Finset.sum_le_sum fun v₁ _ => mul_le_mul_of_nonneg_right (hoff v₁) (sq_nonneg _)
      _ = R * ∑ v₁ : Y, w v₁ ^ 2 := (Finset.mul_sum _ _ _).symm
  linarith

/-! #### Sharp Odd-Harmonic Trigonometric Nuclear-Norm Staircase (`stairConst`) -/

noncomputable def stairConst (m : ℕ) : ℝ :=
  (1 / (m : ℝ)) * ∑ r ∈ Finset.range m, 1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (m : ℝ)))

private theorem sin_odd_angle_pos {m r : ℕ} (hr : r < m) :
    0 < Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (m : ℝ))) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega); positivity
  · have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hr' : (2 * (r : ℝ) + 1) < 2 * (m : ℝ) := by exact_mod_cast (show 2 * r + 1 < 2 * m by omega)
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * m)]
    nlinarith [Real.pi_pos]

private theorem sum_sin_odd_harmonic {m r : ℕ} (hm : 1 ≤ m) (hr : r < m) :
    (∑ k ∈ Finset.range m,
      Real.sin ((2 * (r : ℝ) + 1) * Real.pi * ((k : ℝ) + 1 / 2) / (m : ℝ))) =
    1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (m : ℝ))) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hsin_pos := sin_odd_angle_pos hr
  set α : ℝ := (2 * (r : ℝ) + 1) * Real.pi / (m : ℝ)
  have hα2 : α / 2 = (2 * (r : ℝ) + 1) * Real.pi / (2 * (m : ℝ)) := by dsimp [α]; ring
  have htel : (∑ k ∈ Finset.range m,
      Real.sin (α * ((k : ℝ) + 1 / 2))) * (2 * Real.sin (α / 2)) = 2 := by
    rw [Finset.sum_mul]
    have hterm : ∀ k : ℕ,
        Real.sin (α * ((k : ℝ) + 1 / 2)) * (2 * Real.sin (α / 2)) =
        Real.cos (α * (k : ℝ)) - Real.cos (α * ((k + 1 : ℕ) : ℝ)) := fun k => by
      have h := Real.two_mul_sin_mul_sin (α * ((k : ℝ) + 1 / 2)) (α / 2)
      have h1 : α * ((k : ℝ) + 1 / 2) - α / 2 = α * (k : ℝ) := by ring
      have h2 : α * ((k : ℝ) + 1 / 2) + α / 2 = α * ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [h1, h2] at h; linarith
    simp_rw [hterm]
    rw [Finset.sum_range_sub' (fun k : ℕ => Real.cos (α * (k : ℝ))) m]
    have hαm : α * (m : ℝ) = ((2 * r + 1 : ℕ) : ℝ) * Real.pi := by
      dsimp [α]; push_cast; field_simp [hm_pos.ne']
    rw [Nat.cast_zero, mul_zero, Real.cos_zero, hαm, Real.cos_nat_mul_pi]
    have hpow : (-1 : ℝ) ^ (2 * r + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [hpow]; norm_num
  have hsum_eq : (∑ k ∈ Finset.range m,
      Real.sin ((2 * (r : ℝ) + 1) * Real.pi * ((k : ℝ) + 1 / 2) / (m : ℝ))) =
      ∑ k ∈ Finset.range m, Real.sin (α * ((k : ℝ) + 1 / 2)) :=
    Finset.sum_congr rfl fun k _ => by dsimp [α]; ring_nf
  rw [hsum_eq, ← hα2]
  have hne : Real.sin (α / 2) ≠ 0 := by rw [hα2]; exact hsin_pos.ne'
  rw [eq_div_iff hne]
  linarith

private theorem sum_cos_odd_harmonic {m : ℕ} (hm : 1 ≤ m) (q : ℤ) :
    (∑ r ∈ Finset.range m, Real.cos ((2 * (r : ℝ) + 1) * Real.pi * (q : ℝ) / (m : ℝ))) =
      if (2 * (m : ℤ)) ∣ q then (m : ℝ)
      else if (2 * (m : ℤ)) ∣ (q - (m : ℤ)) then -(m : ℝ)
      else 0 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  split_ifs with h2m hm_odd
  · rcases h2m with ⟨t, rfl⟩
    have hterm : ∀ r : ℕ,
        Real.cos ((2 * (r : ℝ) + 1) * Real.pi * (2 * (m : ℝ) * (t : ℝ)) / (m : ℝ)) = 1 := fun r => by
      have hang : (2 * (r : ℝ) + 1) * Real.pi * (2 * (m : ℝ) * (t : ℝ)) / (m : ℝ) =
          (((2 * (r : ℤ) + 1) * t : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; field_simp [hm_pos.ne']
      rw [hang]
      simpa using Real.cos_int_mul_two_pi ((2 * (r : ℤ) + 1) * t)
    push_cast; simp [hterm]
  · rcases hm_odd with ⟨t, ht⟩
    have hq : q = (m : ℤ) + 2 * (m : ℤ) * t := by omega
    rw [hq]
    have hterm : ∀ r : ℕ,
        Real.cos ((2 * (r : ℝ) + 1) * Real.pi * ((m : ℝ) + 2 * (m : ℝ) * (t : ℝ)) / (m : ℝ)) = -1 := fun r => by
      have hang : (2 * (r : ℝ) + 1) * Real.pi * ((m : ℝ) + 2 * (m : ℝ) * (t : ℝ)) / (m : ℝ) =
          Real.pi + (((r : ℤ) + (2 * (r : ℤ) + 1) * t : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; field_simp [hm_pos.ne']; ring
      rw [hang, Real.cos_add_int_mul_two_pi, Real.cos_pi]
    push_cast; simp [hterm]
  · have hndvd : ¬ ((m : ℤ) ∣ q) := by
      rintro ⟨k, rfl⟩
      rcases Int.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact h2m ⟨t, by ring⟩
      · exact hm_odd ⟨t, by ring⟩
    set θ : ℝ := Real.pi * (q : ℝ) / (m : ℝ)
    have hsin_ne : Real.sin θ ≠ 0 := by
      intro h0; rw [Real.sin_eq_zero_iff] at h0; rcases h0 with ⟨k, hk⟩
      have hq_eq : (q : ℝ) = ((m : ℤ) * k : ℤ) := by
        push_cast
        have h1 : (q : ℝ) * Real.pi = (k : ℝ) * (m : ℝ) * Real.pi := by
          dsimp [θ] at hk; have := (div_eq_iff hm_pos.ne').mp hk.symm; linarith
        linarith [mul_right_cancel₀ Real.pi_pos.ne' h1]
      exact hndvd ⟨k, by exact_mod_cast hq_eq⟩
    have h2sin_ne : 2 * Real.sin θ ≠ 0 := mul_ne_zero (by norm_num) hsin_ne
    have hmul : (∑ r ∈ Finset.range m, Real.cos ((2 * (r : ℝ) + 1) * θ)) * (2 * Real.sin θ) = 0 := by
      rw [Finset.sum_mul]
      have hterm : ∀ r : ℕ,
          Real.cos ((2 * (r : ℝ) + 1) * θ) * (2 * Real.sin θ) =
          Real.sin (2 * ((r + 1 : ℕ) : ℝ) * θ) - Real.sin (2 * (r : ℝ) * θ) := fun r => by
        have h1 : Real.sin (2 * ((r + 1 : ℕ) : ℝ) * θ) =
            Real.sin ((2 * (r : ℝ) + 1) * θ + θ) := by congr 1; push_cast; ring
        have h2 : Real.sin (2 * (r : ℝ) * θ) =
            Real.sin ((2 * (r : ℝ) + 1) * θ - θ) := by congr 1; ring
        rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
      simp_rw [hterm]
      rw [Finset.sum_range_sub (fun r : ℕ => Real.sin (2 * (r : ℝ) * θ)) m]
      have h2mθ : 2 * (m : ℝ) * θ = ((2 * q : ℤ) : ℝ) * Real.pi := by
        dsimp [θ]; push_cast; field_simp [hm_pos.ne']
      rw [h2mθ, Real.sin_int_mul_pi]; simp
    have hsum_eq : (∑ r ∈ Finset.range m,
        Real.cos ((2 * (r : ℝ) + 1) * Real.pi * (q : ℝ) / (m : ℝ))) =
        ∑ r ∈ Finset.range m, Real.cos ((2 * (r : ℝ) + 1) * θ) :=
      Finset.sum_congr rfl fun r _ => by dsimp [θ]; ring_nf
    rw [hsum_eq]
    exact (mul_eq_zero.mp hmul).resolve_right h2sin_ne

private theorem oddHarmonic_step_eq {m : ℕ} (hm : 1 ≤ m) {d : ℤ}
    (hd_lo : -(m : ℤ) ≤ d) (hd_hi : d < (m : ℤ)) :
    (1 / (m : ℝ)) * ∑ r ∈ Finset.range m,
      Real.sin ((2 * (r : ℝ) + 1) * Real.pi * ((d : ℝ) + 1 / 2) / (m : ℝ)) /
      Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (m : ℝ))) =
    if 0 ≤ d then 1 else -1 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have h2m_pos : (0 : ℤ) < 2 * (m : ℤ) := by omega
  have hint0 : ∀ a t : ℤ, -(2 * (m : ℤ)) < a → a < 2 * (m : ℤ) → a = (2 * (m : ℤ)) * t → t = 0 := by
    intro a t h1 h2 h3; by_contra ht; rcases lt_or_gt_of_ne ht with hneg | hpos <;> nlinarith
  have hnonneg : ∀ d₀ : ℕ, d₀ < m →
      (1 / (m : ℝ)) * ∑ r ∈ Finset.range m,
        Real.sin ((2 * (r : ℝ) + 1) * Real.pi * ((d₀ : ℝ) + 1 / 2) / (m : ℝ)) /
        Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (m : ℝ))) = 1 := by
    intro d₀ hd₀
    have hrew : (∑ r ∈ Finset.range m,
        Real.sin ((2 * (r : ℝ) + 1) * Real.pi * ((d₀ : ℝ) + 1 / 2) / (m : ℝ)) /
        Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (m : ℝ)))) =
        ∑ k ∈ Finset.range m, ∑ r ∈ Finset.range m,
          Real.sin ((2 * (r : ℝ) + 1) * Real.pi * ((k : ℝ) + 1 / 2) / (m : ℝ)) *
          Real.sin ((2 * (r : ℝ) + 1) * Real.pi * ((d₀ : ℝ) + 1 / 2) / (m : ℝ)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [← Finset.sum_mul, sum_sin_odd_harmonic hm (Finset.mem_range.mp hr)]; ring
    rw [hrew]
    have hdouble : 2 * (∑ k ∈ Finset.range m, ∑ r ∈ Finset.range m,
        Real.sin ((2 * (r : ℝ) + 1) * Real.pi * ((k : ℝ) + 1 / 2) / (m : ℝ)) *
        Real.sin ((2 * (r : ℝ) + 1) * Real.pi * ((d₀ : ℝ) + 1 / 2) / (m : ℝ))) =
        2 * (m : ℝ) := by
      rw [Finset.mul_sum]
      have hinner : ∀ k ∈ Finset.range m,
          2 * (∑ r ∈ Finset.range m,
            Real.sin ((2 * (r : ℝ) + 1) * Real.pi * ((k : ℝ) + 1 / 2) / (m : ℝ)) *
            Real.sin ((2 * (r : ℝ) + 1) * Real.pi * ((d₀ : ℝ) + 1 / 2) / (m : ℝ))) =
          (if k = d₀ then (m : ℝ) else 0) + (if k = m - 1 - d₀ then (m : ℝ) else 0) := by
        intro k hk
        have hkm : k < m := Finset.mem_range.mp hk
        rw [Finset.mul_sum]
        have hp : ∀ r : ℕ,
            2 * (Real.sin ((2 * (r : ℝ) + 1) * Real.pi * ((k : ℝ) + 1 / 2) / (m : ℝ)) *
              Real.sin ((2 * (r : ℝ) + 1) * Real.pi * ((d₀ : ℝ) + 1 / 2) / (m : ℝ))) =
            Real.cos ((2 * (r : ℝ) + 1) * Real.pi * (((k : ℤ) - (d₀ : ℤ) : ℤ) : ℝ) / (m : ℝ)) -
            Real.cos ((2 * (r : ℝ) + 1) * Real.pi * (((k : ℤ) + (d₀ : ℤ) + 1 : ℤ) : ℝ) / (m : ℝ)) := by
          intro r
          have h := Real.two_mul_sin_mul_sin
            ((2 * (r : ℝ) + 1) * Real.pi * ((k : ℝ) + 1 / 2) / (m : ℝ))
            ((2 * (r : ℝ) + 1) * Real.pi * ((d₀ : ℝ) + 1 / 2) / (m : ℝ))
          have hsub : (2 * (r : ℝ) + 1) * Real.pi * ((k : ℝ) + 1 / 2) / (m : ℝ) -
              (2 * (r : ℝ) + 1) * Real.pi * ((d₀ : ℝ) + 1 / 2) / (m : ℝ) =
              (2 * (r : ℝ) + 1) * Real.pi * (((k : ℤ) - (d₀ : ℤ) : ℤ) : ℝ) / (m : ℝ) := by
            push_cast; ring
          have hadd : (2 * (r : ℝ) + 1) * Real.pi * ((k : ℝ) + 1 / 2) / (m : ℝ) +
              (2 * (r : ℝ) + 1) * Real.pi * ((d₀ : ℝ) + 1 / 2) / (m : ℝ) =
              (2 * (r : ℝ) + 1) * Real.pi * (((k : ℤ) + (d₀ : ℤ) + 1 : ℤ) : ℝ) / (m : ℝ) := by
            push_cast; ring
          rw [hsub, hadd] at h; linarith
        simp_rw [hp]
        rw [Finset.sum_sub_distrib, sum_cos_odd_harmonic hm, sum_cos_odd_harmonic hm]
        have h1_iff : (2 * (m : ℤ)) ∣ ((k : ℤ) - (d₀ : ℤ)) ↔ k = d₀ :=
          ⟨fun ⟨t, ht⟩ => by have ht0 := hint0 _ t (by omega) (by omega) ht; rw [ht0, mul_zero] at ht; omega,
           fun h => by subst h; simp⟩
        have h1_no : ¬ ((2 * (m : ℤ)) ∣ ((k : ℤ) - (d₀ : ℤ) - (m : ℤ))) :=
          fun ⟨t, ht⟩ => by have ht0 := hint0 _ t (by omega) (by omega) ht; rw [ht0, mul_zero] at ht; omega
        have h2_no : ¬ ((2 * (m : ℤ)) ∣ ((k : ℤ) + (d₀ : ℤ) + 1)) :=
          fun ⟨t, ht⟩ => by have ht0 := hint0 _ t (by omega) (by omega) ht; rw [ht0, mul_zero] at ht; omega
        have h2_iff : (2 * (m : ℤ)) ∣ ((k : ℤ) + (d₀ : ℤ) + 1 - (m : ℤ)) ↔ k = m - 1 - d₀ :=
          ⟨fun ⟨t, ht⟩ => by have ht0 := hint0 _ t (by omega) (by omega) ht; rw [ht0, mul_zero] at ht; omega,
           fun hkeq => by
             have h0 : (k : ℤ) + (d₀ : ℤ) + 1 - (m : ℤ) = 0 := by omega
             rw [h0]; exact dvd_zero _⟩
        simp only [h1_iff, h1_no, h2_no, h2_iff, ↓reduceIte]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
      have hs1 : (∑ k ∈ Finset.range m, if k = d₀ then (m : ℝ) else 0) = (m : ℝ) := by
        simp [Finset.mem_range.mpr hd₀]
      have hs2 : (∑ k ∈ Finset.range m, if k = m - 1 - d₀ then (m : ℝ) else 0) = (m : ℝ) := by
        simp [Finset.mem_range.mpr (by omega : m - 1 - d₀ < m)]
      rw [hs1, hs2]; ring
    rw [one_div, inv_mul_eq_iff_eq_mul₀ hm_pos.ne', mul_one]; linarith
  by_cases hd0 : 0 ≤ d
  · rw [ite_eq_left hd0]
    lift d to ℕ using hd0
    exact hnonneg d (by exact_mod_cast hd_hi)
  · rw [ite_eq_right hd0]
    have hshift_nn : 0 ≤ d + (m : ℤ) := by omega
    lift (d + (m : ℤ)) to ℕ using hshift_nn with d' hd'
    have hd'_lt : d' < m := by omega
    have hd_eq : (d : ℝ) = (d' : ℝ) - (m : ℝ) := by
      have : d = (d' : ℤ) - (m : ℤ) := by omega
      exact_mod_cast this
    have hneg : (∑ r ∈ Finset.range m,
        Real.sin ((2 * (r : ℝ) + 1) * Real.pi * ((d : ℝ) + 1 / 2) / (m : ℝ)) /
        Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (m : ℝ)))) =
        -(∑ r ∈ Finset.range m,
          Real.sin ((2 * (r : ℝ) + 1) * Real.pi * ((d' : ℝ) + 1 / 2) / (m : ℝ)) /
          Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (m : ℝ)))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hd_eq, ← neg_div]; congr 1
      have hang : (2 * (r : ℝ) + 1) * Real.pi * ((d' : ℝ) - (m : ℝ) + 1 / 2) / (m : ℝ) =
          (2 * (r : ℝ) + 1) * Real.pi * ((d' : ℝ) + 1 / 2) / (m : ℝ) -
          ((2 * r + 1 : ℕ) : ℝ) * Real.pi := by
        push_cast; field_simp [hm_pos.ne']; ring
      rw [hang, Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
      have hpow : (-1 : ℝ) ^ (2 * r + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      rw [hpow]; ring
    rw [hneg, mul_neg, hnonneg d' hd'_lt]

private theorem downward_closed_fin_iff' {N : ℕ} (P : Fin N → Prop) [DecidablePred P]
    (hdown : ∀ i₁ i₂ : Fin N, i₁ ≤ i₂ → P i₂ → P i₁) (i : Fin N) :
    P i ↔ i.val < (Finset.univ.filter P).card := by
  constructor
  · intro hi
    have hsub : Finset.Iic i ⊆ Finset.univ.filter P := fun j hj =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdown j i (Finset.mem_Iic.mp hj) hi⟩
    have hcard := Finset.card_le_card hsub; rw [Fin.card_Iic] at hcard; omega
  · intro hlt; by_contra hnot
    have hsub : Finset.univ.filter P ⊆ Finset.Iio i := fun j hj => by
      rw [Finset.mem_Iio]; by_contra hge
      exact hnot (hdown i j (not_lt.mp hge) (Finset.mem_filter.mp hj).2)
    have hcard := Finset.card_le_card hsub; rw [Fin.card_Iio] at hcard; omega

private theorem sqrt_mul_add_sqrt_mul_le' {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) :
    Real.sqrt (a₁ * b₁) + Real.sqrt (a₂ * b₂) ≤ Real.sqrt ((a₁ + a₂) * (b₁ + b₂)) := by
  have h1 : 0 ≤ a₁ * b₁ := mul_nonneg ha₁ hb₁
  have h2 : 0 ≤ a₂ * b₂ := mul_nonneg ha₂ hb₂
  have h3 : 0 ≤ (a₁ + a₂) * (b₁ + b₂) := mul_nonneg (add_nonneg ha₁ ha₂) (add_nonneg hb₁ hb₂)
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt h3, add_sq, Real.sq_sqrt h1, Real.sq_sqrt h2]
  have hcross : 2 * Real.sqrt (a₁ * b₁) * Real.sqrt (a₂ * b₂) ≤ a₁ * b₂ + a₂ * b₁ := by
    have hsq : 0 ≤ (Real.sqrt (a₁ * b₂) - Real.sqrt (a₂ * b₁)) ^ 2 := sq_nonneg _
    have hmul_eq : Real.sqrt (a₁ * b₁) * Real.sqrt (a₂ * b₂) =
        Real.sqrt (a₁ * b₂) * Real.sqrt (a₂ * b₁) := by
      rw [← Real.sqrt_mul h1, ← Real.sqrt_mul (mul_nonneg ha₁ hb₂)]; congr 1; ring
    rw [sub_sq, Real.sq_sqrt (mul_nonneg ha₁ hb₂), Real.sq_sqrt (mul_nonneg ha₂ hb₁)] at hsq
    linarith
  linarith

/-- Sharp odd-harmonic trigonometric correlation bound for ANY unbounded-weight `SeparableLTF`! -/
theorem separableLTF_corr_le_trig {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]
    {M : Matrix X Y ℝ} {B : ℝ} (hB : HasOpNormLe M B) (g : SeparableLTF X Y) :
    |∑ x : X, ∑ y : Y, M x y * (boolSign (g.eval x y) : ℝ)| ≤
      stairConst (Fintype.card X) * B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
  classical
  let N := Fintype.card X
  have hN_pos : 1 ≤ N := Fintype.card_pos
  let eX₀ : Fin N ≃ X := (Fintype.equivFin X).symm
  let eX : Fin N ≃ X := (Tuple.sort (g.a ∘ eX₀)).trans eX₀
  have ha_mono : Monotone (g.a ∘ eX) := Tuple.monotone_sort (g.a ∘ eX₀)
  let s : Y → ℕ := fun y =>
    (Finset.univ.filter fun i : Fin N => ¬ (g.θ ≤ g.a (eX i) + g.b y)).card
  have hs_le : ∀ y : Y, s y ≤ N := fun y => (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
  have hbool_eq : ∀ (i : Fin N) (y : Y),
      (boolSign (g.eval (eX i) y) : ℝ) =
        -(if 0 ≤ (i.val : ℤ) - (s y : ℤ) then (1 : ℝ) else -1) := by
    intro i y
    have hdown : ∀ i₁ i₂ : Fin N, i₁ ≤ i₂ →
        ¬ (g.θ ≤ g.a (eX i₂) + g.b y) → ¬ (g.θ ≤ g.a (eX i₁) + g.b y) := by
      intro i₁ i₂ h12 h2 h1
      have ha : g.a (eX i₁) ≤ g.a (eX i₂) := ha_mono h12
      exact h2 (by linarith)
    have hiff := downward_closed_fin_iff' (fun j : Fin N => ¬ (g.θ ≤ g.a (eX j) + g.b y)) hdown i
    unfold SeparableLTF.eval boolSign
    by_cases hcond : g.θ ≤ g.a (eX i) + g.b y
    · have hge : ¬ i.val < s y := fun hlt => hiff.mpr hlt hcond
      have hnn : 0 ≤ (i.val : ℤ) - (s y : ℤ) := by omega
      simp only [decide_eq_true hcond, hnn, ↓reduceIte]; norm_num
    · have hlt : i.val < s y := hiff.mp hcond
      have hneg : ¬ (0 ≤ (i.val : ℤ) - (s y : ℤ)) := by omega
      simp only [decide_eq_false hcond, hneg, Bool.false_eq_true, ↓reduceIte]; norm_num
  let A : Matrix (Fin N) Y ℝ := M.submatrix eX (Equiv.refl Y)
  have hAB : HasOpNormLe A B := hasOpNormLe_submatrix_equiv hB eX (Equiv.refl Y)
  have hsum_trig :
      (∑ x : X, ∑ y : Y, M x y * (boolSign (g.eval x y) : ℝ)) =
      -(1 / (N : ℝ)) * ∑ r ∈ Finset.range N,
        (1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (N : ℝ)))) *
        (∑ i : Fin N, ∑ y : Y,
          A i y * Real.sin ((2 * (r : ℝ) + 1) * Real.pi *
            ((((i.val : ℤ) - (s y : ℤ) : ℤ) : ℝ) + 1 / 2) / (N : ℝ))) := by
    rw [← eX.sum_comp]
    have hstep : ∀ i : Fin N, ∀ y : Y,
        M (eX i) y * (boolSign (g.eval (eX i) y) : ℝ) =
        -(1 / (N : ℝ)) * ∑ r ∈ Finset.range N,
          (1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (N : ℝ)))) *
          (A i y * Real.sin ((2 * (r : ℝ) + 1) * Real.pi *
            ((((i.val : ℤ) - (s y : ℤ) : ℤ) : ℝ) + 1 / 2) / (N : ℝ))) := by
      intro i y; rw [hbool_eq i y]
      have hd_lo : -(N : ℤ) ≤ (i.val : ℤ) - (s y : ℤ) := by have := hs_le y; omega
      have hd_hi : (i.val : ℤ) - (s y : ℤ) < (N : ℤ) := by have := i.isLt; omega
      rw [← oddHarmonic_step_eq hN_pos hd_lo hd_hi]
      simp only [A, Matrix.submatrix_apply, Equiv.refl_apply]
      rw [mul_neg, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    simp_rw [hstep, ← Finset.mul_sum]
    congr 1
    have hswap : ∀ i : Fin N,
        (∑ y : Y, ∑ r ∈ Finset.range N,
          1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (N : ℝ))) *
          (A i y * Real.sin ((2 * (r : ℝ) + 1) * Real.pi *
            ((((i.val : ℤ) - (s y : ℤ) : ℤ) : ℝ) + 1 / 2) / (N : ℝ)))) =
        ∑ r ∈ Finset.range N,
          1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (N : ℝ))) *
          (∑ y : Y, A i y * Real.sin ((2 * (r : ℝ) + 1) * Real.pi *
            ((((i.val : ℤ) - (s y : ℤ) : ℤ) : ℝ) + 1 / 2) / (N : ℝ))) := fun i => by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => by rw [← Finset.mul_sum]
    calc _ = ∑ i : Fin N, ∑ r ∈ Finset.range N,
            1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (N : ℝ))) *
            (∑ y : Y, A i y * Real.sin ((2 * (r : ℝ) + 1) * Real.pi *
              ((((i.val : ℤ) - (s y : ℤ) : ℤ) : ℝ) + 1 / 2) / (N : ℝ))) :=
            Finset.sum_congr rfl fun i _ => hswap i
      _ = ∑ r ∈ Finset.range N, ∑ i : Fin N,
            1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (N : ℝ))) *
            (∑ y : Y, A i y * Real.sin ((2 * (r : ℝ) + 1) * Real.pi *
              ((((i.val : ℤ) - (s y : ℤ) : ℤ) : ℝ) + 1 / 2) / (N : ℝ))) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun r _ => by rw [← Finset.mul_sum]
  have hharm_le : ∀ r ∈ Finset.range N,
      |∑ i : Fin N, ∑ y : Y,
        A i y * Real.sin ((2 * (r : ℝ) + 1) * Real.pi *
          ((((i.val : ℤ) - (s y : ℤ) : ℤ) : ℝ) + 1 / 2) / (N : ℝ))| ≤
      B * Real.sqrt ((N : ℝ) * (Fintype.card Y : ℝ)) := by
    intro r _
    set θ : ℝ := (2 * (r : ℝ) + 1) * Real.pi / (N : ℝ)
    let u₁ : Fin N → ℝ := fun i => Real.sin (θ * ((i.val : ℝ) + 1 / 2))
    let u₂ : Fin N → ℝ := fun i => Real.cos (θ * ((i.val : ℝ) + 1 / 2))
    let v₁ : Y → ℝ := fun y => Real.cos (θ * (s y : ℝ))
    let v₂ : Y → ℝ := fun y => Real.sin (θ * (s y : ℝ))
    have hsplit : (∑ i : Fin N, ∑ y : Y,
        A i y * Real.sin ((2 * (r : ℝ) + 1) * Real.pi *
          ((((i.val : ℤ) - (s y : ℤ) : ℤ) : ℝ) + 1 / 2) / (N : ℝ))) =
        (∑ i : Fin N, ∑ y : Y, A i y * u₁ i * v₁ y) -
        (∑ i : Fin N, ∑ y : Y, A i y * u₂ i * v₂ y) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hang : (2 * (r : ℝ) + 1) * Real.pi *
          ((((i.val : ℤ) - (s y : ℤ) : ℤ) : ℝ) + 1 / 2) / (N : ℝ) =
          θ * ((i.val : ℝ) + 1 / 2) - θ * (s y : ℝ) := by dsimp [θ]; push_cast; ring
      rw [hang, Real.sin_sub]; dsimp [u₁, u₂, v₁, v₂]; ring
    rw [hsplit]
    have hb1 := bilinear_abs_le_of_hasOpNormLe hAB u₁ v₁
    have hb2 := bilinear_abs_le_of_hasOpNormLe hAB u₂ v₂
    have hu_sum : (∑ i : Fin N, u₁ i ^ 2) + (∑ i : Fin N, u₂ i ^ 2) = (N : ℝ) := by
      rw [← Finset.sum_add_distrib]
      have : ∀ i : Fin N, u₁ i ^ 2 + u₂ i ^ 2 = 1 := fun i => Real.sin_sq_add_cos_sq _
      simp [this]
    have hv_sum : (∑ y : Y, v₁ y ^ 2) + (∑ y : Y, v₂ y ^ 2) = (Fintype.card Y : ℝ) := by
      rw [← Finset.sum_add_distrib]
      have : ∀ y : Y, v₁ y ^ 2 + v₂ y ^ 2 = 1 := fun y => Real.cos_sq_add_sin_sq _
      simp [this]
    have hcs := @sqrt_mul_add_sqrt_mul_le'
      (∑ i : Fin N, u₁ i ^ 2) (∑ i : Fin N, u₂ i ^ 2)
      (∑ y : Y, v₁ y ^ 2) (∑ y : Y, v₂ y ^ 2)
      (Finset.sum_nonneg fun i _ => sq_nonneg (u₁ i))
      (Finset.sum_nonneg fun i _ => sq_nonneg (u₂ i))
      (Finset.sum_nonneg fun y _ => sq_nonneg (v₁ y))
      (Finset.sum_nonneg fun y _ => sq_nonneg (v₂ y))
    rw [hu_sum, hv_sum] at hcs
    have hsq1 : Real.sqrt (∑ i : Fin N, u₁ i ^ 2) * Real.sqrt (∑ y : Y, v₁ y ^ 2) =
        Real.sqrt ((∑ i : Fin N, u₁ i ^ 2) * (∑ y : Y, v₁ y ^ 2)) :=
      (Real.sqrt_mul (Finset.sum_nonneg fun (i : Fin N) _ => sq_nonneg (u₁ i)) _).symm
    have hsq2 : Real.sqrt (∑ i : Fin N, u₂ i ^ 2) * Real.sqrt (∑ y : Y, v₂ y ^ 2) =
        Real.sqrt ((∑ i : Fin N, u₂ i ^ 2) * (∑ y : Y, v₂ y ^ 2)) :=
      (Real.sqrt_mul (Finset.sum_nonneg fun (i : Fin N) _ => sq_nonneg (u₂ i)) _).symm
    calc |(∑ i : Fin N, ∑ y : Y, A i y * u₁ i * v₁ y) - (∑ i : Fin N, ∑ y : Y, A i y * u₂ i * v₂ y)|
        ≤ |∑ i : Fin N, ∑ y : Y, A i y * u₁ i * v₁ y| + |∑ i : Fin N, ∑ y : Y, A i y * u₂ i * v₂ y| :=
          abs_sub _ _
      _ ≤ B * (Real.sqrt (∑ i : Fin N, u₁ i ^ 2) * Real.sqrt (∑ y : Y, v₁ y ^ 2) +
              Real.sqrt (∑ i : Fin N, u₂ i ^ 2) * Real.sqrt (∑ y : Y, v₂ y ^ 2)) := by linarith
      _ = B * (Real.sqrt ((∑ i : Fin N, u₁ i ^ 2) * (∑ y : Y, v₁ y ^ 2)) +
              Real.sqrt ((∑ i : Fin N, u₂ i ^ 2) * (∑ y : Y, v₂ y ^ 2))) := by rw [hsq1, hsq2]
      _ ≤ B * Real.sqrt ((N : ℝ) * (Fintype.card Y : ℝ)) := mul_le_mul_of_nonneg_left hcs hB.1
  rw [hsum_trig, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / (N : ℝ))]
  calc _ ≤ (1 / (N : ℝ)) * ∑ r ∈ Finset.range N,
          |1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (N : ℝ))) *
          (∑ i : Fin N, ∑ y : Y, A i y * Real.sin ((2 * (r : ℝ) + 1) * Real.pi *
            ((((i.val : ℤ) - (s y : ℤ) : ℤ) : ℝ) + 1 / 2) / (N : ℝ)))| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / (N : ℝ)) * ∑ r ∈ Finset.range N,
          (1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (N : ℝ)))) *
          (B * Real.sqrt ((N : ℝ) * (Fintype.card Y : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr => ?_) (by positivity)
        have hsp : 0 < 1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (N : ℝ))) :=
          one_div_pos.mpr (sin_odd_angle_pos (Finset.mem_range.mp hr))
        rw [abs_mul, abs_of_pos hsp]
        exact mul_le_mul_of_nonneg_left (hharm_le r hr) hsp.le
    _ = stairConst N * B * Real.sqrt ((N : ℝ) * (Fintype.card Y : ℝ)) := by
        rw [← Finset.sum_mul]; unfold stairConst; ring

theorem separableLTF_corr_le_trig_right {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    {M : Matrix X Y ℝ} {B : ℝ} (hB : HasOpNormLe M B) (g : SeparableLTF X Y) :
    |∑ x : X, ∑ y : Y, M x y * (boolSign (g.eval x y) : ℝ)| ≤
      stairConst (Fintype.card Y) * B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
  let gT : SeparableLTF Y X := ⟨g.b, g.a, g.θ⟩
  have hge : ∀ x y, gT.eval y x = g.eval x y := fun x y => by
    classical
    unfold SeparableLTF.eval gT; simp [add_comm]
  have hswap : (∑ x : X, ∑ y : Y, M x y * (boolSign (g.eval x y) : ℝ)) =
      ∑ y : Y, ∑ x : X, Mᵀ y x * (boolSign (gT.eval y x) : ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by
      simp [Matrix.transpose_apply, hge]
  rw [hswap]
  simpa [mul_comm (Fintype.card Y : ℝ) (Fintype.card X : ℝ)] using
    separableLTF_corr_le_trig (hasOpNormLe_transpose hB) gT

/-- Sharp logarithmic ceiling on `stairConst (2 * h) + 1 ≤ (2 / π) * ln (2 * h) + 59 / 20` (`h ≥ 1`):
absorbs BOTH the staircase nuclear norm AND the `|∑ M| ≤ B √(XY)` bias term into `(2/π) ln m + 2.95`! -/
theorem stairConst_even_add_one_le {h : ℕ} (hh : 1 ≤ h) :
    stairConst (2 * h) + 1 ≤ (2 / Real.pi) * Real.log ((2 * h : ℕ) : ℝ) + 59 / 20 := by
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  -- Fold `r ∈ range (2 * h)` by symmetry `r ↔ 2 * h - 1 - r`.
  have hfold : ∑ r ∈ Finset.range (2 * h),
        1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * ((2 * h : ℕ) : ℝ))) =
      2 * ∑ r ∈ Finset.range h,
        1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (4 * (h : ℝ))) := by
    have hsplit : Finset.range (2 * h) =
        Finset.range h ∪ (Finset.range h).image (fun r => 2 * h - 1 - r) := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hx; by_cases hlt : x < h
        · left; exact hlt
        · right; exact ⟨2 * h - 1 - x, by omega, by omega⟩
      · rintro (hx | ⟨r, hr, rfl⟩) <;> omega
    have hdisj : Disjoint (Finset.range h) ((Finset.range h).image (fun r => 2 * h - 1 - r)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx2 with ⟨r, hr, rfl⟩
      have := Finset.mem_range.mp hx1; have := Finset.mem_range.mp hr; omega
    have hinj : Set.InjOn (fun r : ℕ => 2 * h - 1 - r) (Finset.range h : Set ℕ) := by
      intro a ha b hb hab; dsimp only at hab
      have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_image hinj]
    have hrew1 : ∀ r ∈ Finset.range h,
        1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * ((2 * h : ℕ) : ℝ))) =
        1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (4 * (h : ℝ))) := fun r _ => by
      congr 2; push_cast; ring
    have hrew2 : ∀ r ∈ Finset.range h,
        1 / Real.sin ((2 * ((2 * h - 1 - r : ℕ) : ℝ) + 1) * Real.pi / (2 * ((2 * h : ℕ) : ℝ))) =
        1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (4 * (h : ℝ))) := fun r hr => by
      have hr' := Finset.mem_range.mp hr
      have hang : (2 * ((2 * h - 1 - r : ℕ) : ℝ) + 1) * Real.pi / (2 * ((2 * h : ℕ) : ℝ)) =
          Real.pi - (2 * (r : ℝ) + 1) * Real.pi / (4 * (h : ℝ)) := by
        rw [Nat.cast_sub (by omega : r ≤ 2 * h - 1), Nat.cast_sub (by omega : 1 ≤ 2 * h)]
        push_cast; field_simp [hh_pos.ne']; ring
      rw [hang, Real.sin_pi_sub]
    rw [Finset.sum_congr rfl hrew1, Finset.sum_congr rfl hrew2]; ring
  have hpt : ∀ r ∈ Finset.range h,
      1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (4 * (h : ℝ))) ≤
        (4 * (h : ℝ) / Real.pi) * (1 / (2 * (r : ℝ) + 1)) + 9 / 20 := by
    intro r hr
    have hr' := Finset.mem_range.mp hr
    have ht0 : 0 < (2 * (r : ℝ) + 1) * Real.pi / (4 * (h : ℝ)) := by positivity
    have ht1 : (2 * (r : ℝ) + 1) * Real.pi / (4 * (h : ℝ)) ≤ Real.pi / 2 := by
      have h2r : (2 : ℝ) * (r : ℝ) + 1 ≤ 2 * (h : ℝ) := by exact_mod_cast (show 2 * r + 1 ≤ 2 * h by omega)
      rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (h : ℝ)) two_pos]; nlinarith [Real.pi_pos]
    have hinv := inv_sin_le_inv_add_nine_twentieths ht0 ht1
    rw [one_div]
    have hrew : ((2 * (r : ℝ) + 1) * Real.pi / (4 * (h : ℝ)))⁻¹ =
        (4 * (h : ℝ) / Real.pi) * (1 / (2 * (r : ℝ) + 1)) := by
      have h2r_ne : (2 * (r : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hh_pos.ne', Real.pi_pos.ne', h2r_ne]
    rwa [hrew] at hinv
  have hodd_harm : ∑ r ∈ Finset.range h, (1 : ℝ) / (2 * (r : ℝ) + 1) ≤
      1 + (1 / 2) * (1 + Real.log (h : ℝ)) := by
    rcases eq_or_ne h 1 with rfl | hh2
    · simp
    · have hh1 : 1 ≤ h - 1 := by omega
      have hsplit : Finset.range h = insert 0 ((Finset.Icc 1 (h - 1))) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hsub : ∑ r ∈ Finset.Icc 1 (h - 1), (1 : ℝ) / (2 * (r : ℝ) + 1) ≤
          (1 / 2) * ∑ r ∈ Finset.Icc 1 (h - 1), ((r : ℝ))⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun r hr => ?_
        have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hr).1
        rw [one_div, one_div, ← mul_inv, inv_le_inv₀ (by positivity) (by positivity)]
        linarith
      have hlog_le : Real.log ((h - 1 : ℕ) : ℝ) ≤ Real.log (h : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hh1) (Nat.cast_le.mpr (Nat.sub_le h 1))
      have hh_harm := harmonic_sum_le_one_add_log (h - 1) hh1
      simp only [Nat.cast_zero, mul_zero, zero_add, div_one]
      linarith
  have hstair : stairConst (2 * h) ≤
      (4 / Real.pi) * (1 + (1 / 2) * (1 + Real.log (h : ℝ))) + 9 / 20 := by
    unfold stairConst
    rw [hfold]
    have hfac : (1 / ((2 * h : ℕ) : ℝ)) * (2 * ∑ r ∈ Finset.range h,
          1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (4 * (h : ℝ)))) =
        (1 / (h : ℝ)) * ∑ r ∈ Finset.range h,
          1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (4 * (h : ℝ))) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      ring
    rw [hfac]
    calc (1 / (h : ℝ)) * ∑ r ∈ Finset.range h,
            1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (4 * (h : ℝ)))
        ≤ (1 / (h : ℝ)) * ∑ r ∈ Finset.range h,
            ((4 * (h : ℝ) / Real.pi) * (1 / (2 * (r : ℝ) + 1)) + 9 / 20) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
      _ = (4 / Real.pi) * (∑ r ∈ Finset.range h, (1 : ℝ) / (2 * (r : ℝ) + 1)) + 9 / 20 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
          field_simp [hh_pos.ne', Real.pi_pos.ne']
      _ ≤ (4 / Real.pi) * (1 + (1 / 2) * (1 + Real.log (h : ℝ))) + 9 / 20 := by
          have : 0 ≤ 4 / Real.pi := by positivity
          nlinarith
  have hlog_mul : Real.log ((2 * h : ℕ) : ℝ) = Real.log 2 + Real.log (h : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hh_pos.ne']
  have hlog2 : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hpi_gt : (3.14 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hconst : (2 / Real.pi) * (3 - Real.log 2) + 9 / 20 + 1 ≤ 59 / 20 := by
    have h1 : 3 - Real.log 2 < 2.307 := by linarith
    have hnn : 0 ≤ 3 - Real.log 2 := by linarith [Real.log_two_lt_d9]
    have hdiv : 2 / Real.pi ≤ 2 / 3.14 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi_gt.le
    nlinarith
  rw [hlog_mul]
  have heq : (4 / Real.pi) * (1 + (1 / 2) * (1 + Real.log (h : ℝ))) + 9 / 20 + 1 =
      (2 / Real.pi) * (Real.log 2 + Real.log (h : ℝ)) + ((2 / Real.pi) * (3 - Real.log 2) + 9 / 20 + 1) := by
    ring
  linarith

/-! ### 4B. Weighted Partial-to-Total Forster `signRank` & Weighted `THR_W ∘ RealLTF` Floor -/

/-- **Weighted Partial-to-Total Forster Sign-Rank Theorem:**
For ANY total sign matrix `S : Matrix X Y ℝ` (`IsSignMatrix S`), ANY weighted partial matrix
`M : Matrix X Y ℝ` (`HasOpNormLe M B_M`), ANY zero-mean/error matrix `E : Matrix X Y ℝ`
(`HasOpNormLe E B_E`), and ANY constant `μ > 0` satisfying pointwise:
1. `0 ≤ M x y * S x y` (exact sign agreement on the weighted support, zero constraint outside!),
2. `μ + E x y ≤ M x y * S x y` (Fourier/ramp pointwise lower bound on `|M|`),
EVERY `d`-dimensional sign realization `SignRealizes d S u v` (hence `d = signRank S`!) obeys:
`μ * √(|X| · |Y|) ≤ d · (B_M + B_E)`! -/
theorem weighted_partial_to_total_forster_signRank {X Y : Type*} [Fintype X] [Fintype Y]
    {d : ℕ} {S M E : Matrix X Y ℝ} {μ B_M B_E : ℝ} {u : X → Fin d → ℝ} {v : Y → Fin d → ℝ}
    (hS : IsSignMatrix S) (hμ : 0 < μ)
    (hM : HasOpNormLe M B_M) (hE : HasOpNormLe E B_E)
    (hnn : ∀ x y, 0 ≤ M x y * S x y)
    (hdecomp : ∀ x y, μ + E x y ≤ M x y * S x y)
    (hR : SignRealizes d S u v) :
    μ * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤ (d : ℝ) * (B_M + B_E) := by
  classical
  by_cases hxy : Fintype.card X = 0 ∨ Fintype.card Y = 0
  · rcases hxy with h | h <;> simp [h, mul_nonneg (Nat.cast_nonneg d) (add_nonneg hM.1 hE.1)]
  · push Not at hxy
    have : Nonempty X := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hxy.1)
    have : Nonempty Y := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hxy.2)
    have hd : 1 ≤ d := by
      by_contra h0; push Not at h0
      have hd0 : d = 0 := by omega
      subst hd0
      obtain ⟨x0⟩ := ‹Nonempty X›; obtain ⟨y0⟩ := ‹Nonempty Y›
      have hpos := hR x0 y0; simp at hpos
    have hu_ne : ∀ x : X, u x ≠ 0 := by
      intro x hx; obtain ⟨y0⟩ := ‹Nonempty Y›
      have hpos := hR x y0; simp [hx] at hpos
    -- Apply `ForsterSignRankFloor.forster_isotropic_subset` directly!
    obtain ⟨S₀, k, w, T, α, hS₀_ne, hk1, hkd, hk_card, hα_pos, hw_unit, hw_iso, hinner⟩ :=
      forster_isotropic_subset d hd u hu_ne
    have hS₀_pos : (0 : ℝ) < (S₀.card : ℝ) := Nat.cast_pos.mpr hS₀_ne.card_pos
    have hY_pos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hxy.2)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    -- Normalize `T (v y)` to unit vectors `z y` in `Fin k → ℝ`!
    have hTv_ne : ∀ y : Y, ∑ i : Fin k, T (v y) i ^ 2 > 0 := by
      intro y
      obtain ⟨x0, hx0⟩ := hS₀_ne
      have hdot_ne : ∑ i : Fin k, w ⟨x0, hx0⟩ i * T (v y) i ≠ 0 := by
        rw [hinner ⟨x0, hx0⟩ (v y)]
        have hpos := hR x0 y
        have hdot0 : ∑ j : Fin d, u x0 j * v y j ≠ 0 := fun h0 => by rw [h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
        exact mul_ne_zero (hα_pos ⟨x0, hx0⟩).ne' hdot0
      by_contra hle; push Not at hle
      have hall0 : ∀ i : Fin k, T (v y) i = 0 := fun i => by
        have hsq : T (v y) i ^ 2 ≤ 0 :=
          (Finset.single_le_sum (f := fun j : Fin k => T (v y) j ^ 2) (fun _ _ => sq_nonneg _)
            (Finset.mem_univ i)).trans hle
        exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
      exact hdot_ne (by simp [hall0])
    let z : Y → Fin k → ℝ := fun y i => T (v y) i / Real.sqrt (∑ j : Fin k, T (v y) j ^ 2)
    have hz_unit : ∀ y : Y, ∑ i : Fin k, z y i ^ 2 = 1 := fun y => by
      have hpos := hTv_ne y
      simp only [z, div_pow, ← Finset.sum_div, Real.sq_sqrt hpos.le, div_self hpos.ne']
    -- For EVERY `x : S₀, y : Y`: `0 < S x y * ⟨w x, z y⟩` and `|⟨w x, z y⟩| ≤ 1`!
    have hS_pos : ∀ (x : S₀) (y : Y), 0 < S x.1 y * ∑ i : Fin k, w x i * z y i := by
      intro x y
      have hnorm_pos : 0 < Real.sqrt (∑ j : Fin k, T (v y) j ^ 2) := Real.sqrt_pos.mpr (hTv_ne y)
      have hdot : ∑ i : Fin k, w x i * z y i =
          (α x / Real.sqrt (∑ j : Fin k, T (v y) j ^ 2)) * ∑ j : Fin d, u x.1 j * v y j := by
        simp only [z, mul_div_assoc', ← Finset.sum_div, hinner x (v y)]
        ring
      rw [hdot]
      have hfac : 0 < α x / Real.sqrt (∑ j : Fin k, T (v y) j ^ 2) := div_pos (hα_pos x) hnorm_pos
      have hRxy := hR x.1 y
      have : S x.1 y * ((α x / Real.sqrt (∑ j : Fin k, T (v y) j ^ 2)) * ∑ j : Fin d, u x.1 j * v y j) =
          (α x / Real.sqrt (∑ j : Fin k, T (v y) j ^ 2)) * (S x.1 y * ∑ j : Fin d, u x.1 j * v y j) := by ring
      rw [this]
      exact mul_pos hfac hRxy
    have hdot_abs_le_one : ∀ (x : S₀) (y : Y), |∑ i : Fin k, w x i * z y i| ≤ 1 := by
      intro x y
      apply abs_le_of_sq_le_sq _ (by norm_num)
      calc (∑ i : Fin k, w x i * z y i) ^ 2
          ≤ (∑ i : Fin k, w x i ^ 2) * (∑ i : Fin k, z y i ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (w x) (z y)
        _ = 1 ^ 2 := by rw [hw_unit x, hz_unit y]; norm_num
    -- STEP 1: Upper bound `∑_{x : S₀} ∑_{y : Y} M x y * ⟨w x, z y⟩ ≤ B_M * √(|S₀| |Y|)`.
    have hup_M : ∑ x : S₀, ∑ y : Y, M x.1 y * (∑ i : Fin k, w x i * z y i) ≤
        B_M * Real.sqrt ((S₀.card : ℝ) * (Fintype.card Y : ℝ)) := by
      let wExt : Fin k → X → ℝ := fun i x => if hx : x ∈ S₀ then w ⟨x, hx⟩ i else 0
      have hswap : (∑ x : S₀, ∑ y : Y, M x.1 y * (∑ i : Fin k, w x i * z y i)) =
          ∑ i : Fin k, ∑ x : X, ∑ y : Y, M x y * wExt i x * z y i := by
        have h1 : ∀ x : S₀, (∑ y : Y, M x.1 y * ∑ i : Fin k, w x i * z y i) =
            ∑ i : Fin k, ∑ y : Y, M x.1 y * w x i * z y i := fun x => by
          calc _ = ∑ y : Y, ∑ i : Fin k, M x.1 y * w x i * z y i :=
                Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
            _ = _ := Finset.sum_comm
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsub : ∑ x : X, ∑ y : Y, M x y * wExt i x * z y i =
            ∑ x ∈ S₀, ∑ y : Y, M x y * wExt i x * z y i := by
          rw [← Finset.sum_subset (Finset.subset_univ S₀)]
          intro x _ hx; simp [wExt, hx]
        rw [hsub, ← Finset.sum_coe_sort S₀]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by simp [wExt, x.2]
      rw [hswap]
      have hterm : ∀ i : Fin k,
          ∑ x : X, ∑ y : Y, M x y * wExt i x * z y i ≤
            B_M * (Real.sqrt (∑ x : X, wExt i x ^ 2) * Real.sqrt (∑ y : Y, z y i ^ 2)) := fun i => by
        have hb := bilinear_abs_le_of_hasOpNormLe hM (wExt i) (fun y => z y i)
        linarith [le_abs_self (∑ x : X, ∑ y : Y, M x y * wExt i x * z y i)]
      have hcs : ∑ i : Fin k, Real.sqrt (∑ x : X, wExt i x ^ 2) * Real.sqrt (∑ y : Y, z y i ^ 2) ≤
          Real.sqrt (∑ i : Fin k, ∑ x : X, wExt i x ^ 2) * Real.sqrt (∑ i : Fin k, ∑ y : Y, z y i ^ 2) := by
        apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        calc (∑ i : Fin k, Real.sqrt (∑ x : X, wExt i x ^ 2) * Real.sqrt (∑ y : Y, z y i ^ 2)) ^ 2
            ≤ (∑ i : Fin k, (Real.sqrt (∑ x : X, wExt i x ^ 2)) ^ 2) *
              (∑ i : Fin k, (Real.sqrt (∑ y : Y, z y i ^ 2)) ^ 2) :=
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
          _ = (∑ i : Fin k, ∑ x : X, wExt i x ^ 2) * (∑ i : Fin k, ∑ y : Y, z y i ^ 2) := by
              congr 1 <;> refine Finset.sum_congr rfl fun i _ => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          _ = (Real.sqrt (∑ i : Fin k, ∑ x : X, wExt i x ^ 2) *
               Real.sqrt (∑ i : Fin k, ∑ y : Y, z y i ^ 2)) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
                Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      have hW_norm : ∑ i : Fin k, ∑ x : X, wExt i x ^ 2 = (S₀.card : ℝ) := by
        rw [Finset.sum_comm]
        have hsub : ∑ x : X, ∑ i : Fin k, wExt i x ^ 2 = ∑ x ∈ S₀, ∑ i : Fin k, wExt i x ^ 2 := by
          rw [← Finset.sum_subset (Finset.subset_univ S₀)]
          intro x _ hx; simp [wExt, hx]
        rw [hsub, ← Finset.sum_coe_sort S₀]
        have h1 : ∀ x : S₀, ∑ i : Fin k, wExt i x.1 ^ 2 = 1 := fun x => by
          simpa [wExt, x.2] using hw_unit x
        simp [h1]
      have hZ_norm : ∑ i : Fin k, ∑ y : Y, z y i ^ 2 = (Fintype.card Y : ℝ) := by
        rw [Finset.sum_comm]; simp [hz_unit]
      calc ∑ i : Fin k, ∑ x : X, ∑ y : Y, M x y * wExt i x * z y i
          ≤ ∑ i : Fin k, B_M * (Real.sqrt (∑ x : X, wExt i x ^ 2) * Real.sqrt (∑ y : Y, z y i ^ 2)) :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = B_M * ∑ i : Fin k, Real.sqrt (∑ x : X, wExt i x ^ 2) * Real.sqrt (∑ y : Y, z y i ^ 2) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ B_M * (Real.sqrt (∑ i : Fin k, ∑ x : X, wExt i x ^ 2) *
              Real.sqrt (∑ i : Fin k, ∑ y : Y, z y i ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs hM.1
        _ = B_M * Real.sqrt ((S₀.card : ℝ) * (Fintype.card Y : ℝ)) := by
            rw [hW_norm, hZ_norm, ← Real.sqrt_mul hS₀_pos.le]
    -- STEP 2: Tensor-square bound `|∑_{x : S₀} ∑_{y : Y} E x y * ⟨w x, z y⟩²| ≤ B_E * √(|S₀| |Y|)`!
    have hup_E : |∑ x : S₀, ∑ y : Y, E x.1 y * (∑ i : Fin k, w x i * z y i) ^ 2| ≤
        B_E * Real.sqrt ((S₀.card : ℝ) * (Fintype.card Y : ℝ)) := by
      let w2 : Fin k × Fin k → X → ℝ := fun p x => if hx : x ∈ S₀ then w ⟨x, hx⟩ p.1 * w ⟨x, hx⟩ p.2 else 0
      let z2 : Fin k × Fin k → Y → ℝ := fun p y => z y p.1 * z y p.2
      have hswap : (∑ x : S₀, ∑ y : Y, E x.1 y * (∑ i : Fin k, w x i * z y i) ^ 2) =
          ∑ p : Fin k × Fin k, ∑ x : X, ∑ y : Y, E x y * w2 p x * z2 p y := by
        have hsq : ∀ (x : S₀) (y : Y),
            E x.1 y * (∑ i : Fin k, w x i * z y i) ^ 2 =
            ∑ p : Fin k × Fin k, E x.1 y * (w x p.1 * w x p.2) * (z y p.1 * z y p.2) := fun x y => by
          rw [sq, Finset.sum_mul, Finset.mul_sum, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        simp_rw [hsq]
        have h1 : ∀ x : S₀, (∑ y : Y, ∑ p : Fin k × Fin k,
            E x.1 y * (w x p.1 * w x p.2) * (z y p.1 * z y p.2)) =
            ∑ p : Fin k × Fin k, ∑ y : Y, E x.1 y * (w x p.1 * w x p.2) * (z y p.1 * z y p.2) :=
          fun _ => Finset.sum_comm
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        have hsub : ∑ x : X, ∑ y : Y, E x y * w2 p x * z2 p y =
            ∑ x ∈ S₀, ∑ y : Y, E x y * w2 p x * z2 p y := by
          rw [← Finset.sum_subset (Finset.subset_univ S₀)]
          intro x _ hx; simp [w2, hx]
        rw [hsub, ← Finset.sum_coe_sort S₀]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by simp [w2, z2, x.2]
      rw [hswap]
      have hcs : ∑ p : Fin k × Fin k,
            Real.sqrt (∑ x : X, w2 p x ^ 2) * Real.sqrt (∑ y : Y, z2 p y ^ 2) ≤
          Real.sqrt (∑ p : Fin k × Fin k, ∑ x : X, w2 p x ^ 2) *
          Real.sqrt (∑ p : Fin k × Fin k, ∑ y : Y, z2 p y ^ 2) := by
        apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        calc _ ≤ (∑ p : Fin k × Fin k, (Real.sqrt (∑ x : X, w2 p x ^ 2)) ^ 2) *
                 (∑ p : Fin k × Fin k, (Real.sqrt (∑ y : Y, z2 p y ^ 2)) ^ 2) :=
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
          _ = (∑ p : Fin k × Fin k, ∑ x : X, w2 p x ^ 2) *
              (∑ p : Fin k × Fin k, ∑ y : Y, z2 p y ^ 2) := by
              congr 1 <;> refine Finset.sum_congr rfl fun p _ => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          _ = _ := by
              rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
                Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      have hW2 : ∑ p : Fin k × Fin k, ∑ x : X, w2 p x ^ 2 = (S₀.card : ℝ) := by
        rw [Finset.sum_comm]
        have hsub : ∑ x : X, ∑ p : Fin k × Fin k, w2 p x ^ 2 =
            ∑ x ∈ S₀, ∑ p : Fin k × Fin k, w2 p x ^ 2 := by
          rw [← Finset.sum_subset (Finset.subset_univ S₀)]
          intro x _ hx; simp [w2, hx]
        rw [hsub, ← Finset.sum_coe_sort S₀]
        have h1 : ∀ x : S₀, ∑ p : Fin k × Fin k, w2 p x.1 ^ 2 = 1 := fun x => by
          rw [Fintype.sum_prod_type]
          have hfact : ∑ i : Fin k, ∑ j : Fin k, w2 (i, j) x.1 ^ 2 =
              (∑ i : Fin k, w x i ^ 2) * (∑ j : Fin k, w x j ^ 2) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by simp [w2, x.2, mul_pow]
          rw [hfact, hw_unit x, mul_one]
        simp [h1]
      have hZ2 : ∑ p : Fin k × Fin k, ∑ y : Y, z2 p y ^ 2 = (Fintype.card Y : ℝ) := by
        rw [Finset.sum_comm]
        have h1 : ∀ y : Y, ∑ p : Fin k × Fin k, z2 p y ^ 2 = 1 := fun y => by
          rw [Fintype.sum_prod_type]
          have hfact : ∑ i : Fin k, ∑ j : Fin k, z2 (i, j) y ^ 2 =
              (∑ i : Fin k, z y i ^ 2) * (∑ j : Fin k, z y j ^ 2) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by simp [z2, mul_pow]
          rw [hfact, hz_unit y, mul_one]
        simp [h1]
      calc |∑ p : Fin k × Fin k, ∑ x : X, ∑ y : Y, E x y * w2 p x * z2 p y|
          ≤ ∑ p : Fin k × Fin k, |∑ x : X, ∑ y : Y, E x y * w2 p x * z2 p y| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p : Fin k × Fin k, B_E * (Real.sqrt (∑ x : X, w2 p x ^ 2) * Real.sqrt (∑ y : Y, z2 p y ^ 2)) :=
            Finset.sum_le_sum fun p _ => by
              simpa [mul_assoc] using bilinear_abs_le_of_hasOpNormLe hE (w2 p) (z2 p)
        _ = B_E * ∑ p : Fin k × Fin k, Real.sqrt (∑ x : X, w2 p x ^ 2) * Real.sqrt (∑ y : Y, z2 p y ^ 2) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ B_E * (Real.sqrt (∑ p : Fin k × Fin k, ∑ x : X, w2 p x ^ 2) *
              Real.sqrt (∑ p : Fin k × Fin k, ∑ y : Y, z2 p y ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs hE.1
        _ = B_E * Real.sqrt ((S₀.card : ℝ) * (Fintype.card Y : ℝ)) := by
            rw [hW2, hZ2, ← Real.sqrt_mul hS₀_pos.le]
    -- STEP 3: Exact isotropic lower bound on `μ * ∑_{x : S₀} ∑_{y : Y} ⟨w x, z y⟩² = μ * |S₀| |Y| / k`!
    have hiso_sum : ∑ x : S₀, ∑ y : Y, (∑ i : Fin k, w x i * z y i) ^ 2 =
        ((S₀.card : ℝ) * (Fintype.card Y : ℝ)) / (k : ℝ) := by
      rw [Finset.sum_comm]
      have hterm : ∀ y : Y, ∑ x : S₀, (∑ i : Fin k, w x i * z y i) ^ 2 = (S₀.card : ℝ) / (k : ℝ) := fun y => by
        rw [hw_iso (z y), hz_unit y, mul_one]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    -- STEP 4: Chain pointwise `μ + E x y ≤ M x y * S x y`, `⟨w, z⟩² ≤ |⟨w, z⟩| = S * ⟨w, z⟩`!
    have hpt_chain : ∀ (x : S₀) (y : Y),
        (μ + E x.1 y) * (∑ i : Fin k, w x i * z y i) ^ 2 ≤
          M x.1 y * (∑ i : Fin k, w x i * z y i) := by
      intro x y
      have hpos := hS_pos x y
      have habs_le := hdot_abs_le_one x y
      have hsq_le_abs : (∑ i : Fin k, w x i * z y i) ^ 2 ≤ S x.1 y * (∑ i : Fin k, w x i * z y i) := by
        have hSabs : S x.1 y * (∑ i : Fin k, w x i * z y i) = |∑ i : Fin k, w x i * z y i| := by
          have := abs_of_pos hpos
          rw [abs_mul, hS.abs_eq_one, one_mul] at this
          exact this.symm
        rw [hSabs, ← sq_abs]
        nlinarith [abs_nonneg (∑ i : Fin k, w x i * z y i)]
      have hMS_eq : (M x.1 y * S x.1 y) * (S x.1 y * ∑ i : Fin k, w x i * z y i) =
          M x.1 y * ∑ i : Fin k, w x i * z y i := by
        have hS2 : S x.1 y * S x.1 y = 1 := by simpa [sq] using hS.sq_eq_one x.1 y
        calc _ = M x.1 y * (S x.1 y * S x.1 y) * ∑ i : Fin k, w x i * z y i := by ring
          _ = M x.1 y * ∑ i : Fin k, w x i * z y i := by rw [hS2, mul_one]
      calc (μ + E x.1 y) * (∑ i : Fin k, w x i * z y i) ^ 2
          ≤ (M x.1 y * S x.1 y) * (∑ i : Fin k, w x i * z y i) ^ 2 :=
            mul_le_mul_of_nonneg_right (hdecomp x.1 y) (sq_nonneg _)
        _ ≤ (M x.1 y * S x.1 y) * (S x.1 y * ∑ i : Fin k, w x i * z y i) :=
            mul_le_mul_of_nonneg_left hsq_le_abs (hnn x.1 y)
        _ = M x.1 y * ∑ i : Fin k, w x i * z y i := hMS_eq
    have hsum_chain :
        μ * (((S₀.card : ℝ) * (Fintype.card Y : ℝ)) / (k : ℝ)) +
          ∑ x : S₀, ∑ y : Y, E x.1 y * (∑ i : Fin k, w x i * z y i) ^ 2 ≤
        B_M * Real.sqrt ((S₀.card : ℝ) * (Fintype.card Y : ℝ)) := by
      have h1 : μ * (((S₀.card : ℝ) * (Fintype.card Y : ℝ)) / (k : ℝ)) +
          ∑ x : S₀, ∑ y : Y, E x.1 y * (∑ i : Fin k, w x i * z y i) ^ 2 =
          ∑ x : S₀, ∑ y : Y, (μ + E x.1 y) * (∑ i : Fin k, w x i * z y i) ^ 2 := by
        rw [← hiso_sum, Finset.mul_sum]
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← add_mul]
      rw [h1]
      exact (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpt_chain x y).trans hup_M
    have hE_lo : -(B_E * Real.sqrt ((S₀.card : ℝ) * (Fintype.card Y : ℝ))) ≤
        ∑ x : S₀, ∑ y : Y, E x.1 y * (∑ i : Fin k, w x i * z y i) ^ 2 :=
      (abs_le.mp hup_E).1
    have hcore : μ * (((S₀.card : ℝ) * (Fintype.card Y : ℝ)) / (k : ℝ)) ≤
        (B_M + B_E) * Real.sqrt ((S₀.card : ℝ) * (Fintype.card Y : ℝ)) := by linarith
    have hsqrt_S₀Y_pos : 0 < Real.sqrt ((S₀.card : ℝ) * (Fintype.card Y : ℝ)) :=
      Real.sqrt_pos.mpr (mul_pos hS₀_pos hY_pos)
    have hdiv_core : μ * (Real.sqrt ((S₀.card : ℝ) * (Fintype.card Y : ℝ)) / (k : ℝ)) ≤ B_M + B_E := by
      have hrew : μ * (((S₀.card : ℝ) * (Fintype.card Y : ℝ)) / (k : ℝ)) =
          (μ * (Real.sqrt ((S₀.card : ℝ) * (Fintype.card Y : ℝ)) / (k : ℝ))) *
            Real.sqrt ((S₀.card : ℝ) * (Fintype.card Y : ℝ)) := by
        have hsq := Real.mul_self_sqrt (mul_pos hS₀_pos hY_pos).le
        field_simp [hk_pos.ne']; linarith [hsq]
      rw [hrew] at hcore
      exact le_of_mul_le_mul_right hcore hsqrt_S₀Y_pos
    -- Finally, `k * |X| ≤ d * |S₀|` and `k ≤ d` imply `√(|X| |Y|) / d ≤ √(|S₀| |Y|) / k`!
    have hratio : Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / (d : ℝ) ≤
        Real.sqrt ((S₀.card : ℝ) * (Fintype.card Y : ℝ)) / (k : ℝ) := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
      rw [div_le_div_iff₀ hd_pos hk_pos]
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      have hnat : k ^ 2 * Fintype.card X ≤ d ^ 2 * S₀.card := by
        calc k ^ 2 * Fintype.card X = k * (k * Fintype.card X) := by ring
          _ ≤ k * (d * S₀.card) := Nat.mul_le_mul_left k hk_card
          _ ≤ d * (d * S₀.card) := Nat.mul_le_mul_right (d * S₀.card) hkd
          _ = d ^ 2 * S₀.card := by ring
      have hreal : ((k : ℝ) ^ 2) * (Fintype.card X : ℝ) ≤ ((d : ℝ) ^ 2) * (S₀.card : ℝ) := by
        exact_mod_cast hnat
      nlinarith
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hfin : μ * (Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / (d : ℝ)) ≤ B_M + B_E :=
      (mul_le_mul_of_nonneg_left hratio hμ.le).trans hdiv_core
    have hmul := mul_le_mul_of_nonneg_right hfin hd_pos.le
    have hlhs : μ * (Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / (d : ℝ)) * (d : ℝ) =
        μ * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by field_simp [hd_pos.ne']
    linarith

/-- Sign-rank version of `weighted_partial_to_total_forster_signRank` directly on `ForsterSignRankFloor.signRank S`! -/
theorem weighted_partial_to_total_signRank_lower {X Y : Type*} [Fintype X] [Fintype Y]
    {S M E : Matrix X Y ℝ} {μ B_M B_E : ℝ}
    (hS : IsSignMatrix S) (hμ : 0 < μ)
    (hM : HasOpNormLe M B_M) (hE : HasOpNormLe E B_E)
    (hnn : ∀ x y, 0 ≤ M x y * S x y)
    (hdecomp : ∀ x y, μ + E x y ≤ M x y * S x y) :
    μ * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤
      (signRank S : ℝ) * (B_M + B_E) := by
  obtain ⟨u, v, hR⟩ := signRank_exists_realization hS
  exact weighted_partial_to_total_forster_signRank hS hμ hM hE hnn hdecomp hR

/-- **Weighted Partial-to-Total `THR_W ∘ RealLTF` / `MAJ_s ∘ RealLTF` Spectral Floor:**
For ANY weighted matrix `M : Matrix X Y ℝ` (`HasOpNormLe M B`), ANY `ThrOfLTF s X Y` `C` whose
output sign agrees with `M` on `supp(M)` (i.e. `∀ x y, 0 ≤ M x y * (boolSign (C.eval x y) : ℝ)`):
`∑ x, ∑ y, |M x y| ≤ (C.weightSum : ℝ) * (stairConst |Y| + 1) * B * √(|X| · |Y|)`
(whenever `C` is non-constant, or `1 ≤ C.weightSum`)! -/
theorem weighted_partial_thrOfLTF_weightSum_floor {s : ℕ} {X Y : Type*}
    [Fintype X] [Fintype Y] [Nonempty Y]
    (C : ThrOfLTF s X Y) {M : Matrix X Y ℝ} {B : ℝ}
    (hB : HasOpNormLe M B)
    (hagree : ∀ x y, 0 ≤ M x y * (boolSign (C.eval x y) : ℝ))
    (htrue : ∃ x₁ y₁, C.eval x₁ y₁ = true)
    (hfalse : ∃ x₀ y₀, C.eval x₀ y₀ = false) :
    ∑ x : X, ∑ y : Y, |M x y| ≤
      (C.weightSum : ℝ) * (stairConst (Fintype.card Y) + 1) * B *
        Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
  let c₀ : ℤ := (∑ i : Fin s, C.weights i) - 2 * C.threshold + 1
  have hlin : ∀ x y,
      (c₀ : ℝ) - ∑ i : Fin s, (C.weights i : ℝ) * (boolSign ((C.gates i).eval x y) : ℝ) =
      ((2 * (∑ i : Fin s, if (C.gates i).eval x y then C.weights i else 0) -
        (2 * C.threshold - 1) : ℤ) : ℝ) := by
    intro x y
    have hint : c₀ - ∑ i : Fin s, C.weights i * boolSign ((C.gates i).eval x y) =
        2 * (∑ i : Fin s, if (C.gates i).eval x y then C.weights i else 0) -
          (2 * C.threshold - 1) := by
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
        ((c₀ : ℝ) - ∑ i : Fin s, (C.weights i : ℝ) * (boolSign ((C.gates i).eval x y) : ℝ)) := by
    intro x y; rw [hlin x y]
    unfold ThrOfLTF.eval
    by_cases hev : C.threshold ≤ ∑ i : Fin s, if (C.gates i).eval x y then C.weights i else 0
    · rw [decide_eq_true hev]
      have h1 : (1 : ℤ) ≤ 2 * (∑ i : Fin s, if (C.gates i).eval x y then C.weights i else 0) -
          (2 * C.threshold - 1) := by omega
      simp only [boolSign, ↓reduceIte, Int.cast_neg, Int.cast_one, neg_neg, one_mul]
      exact_mod_cast h1
    · rw [decide_eq_false hev]
      have h1 : (1 : ℤ) ≤ -(2 * (∑ i : Fin s, if (C.gates i).eval x y then C.weights i else 0) -
          (2 * C.threshold - 1)) := by omega
      simp only [boolSign, Bool.false_eq_true, ↓reduceIte, Int.cast_one, neg_mul, one_mul]
      exact_mod_cast h1
  have hW_abs : (∑ i : Fin s, |(C.weights i : ℝ)|) = (C.weightSum : ℝ) := by
    unfold ThrOfLTF.weightSum; push_cast
    refine Finset.sum_congr rfl fun i _ => by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hc0_le : |(c₀ : ℝ)| ≤ (C.weightSum : ℝ) := by
    have hsum_le : ∀ x y,
        |∑ i : Fin s, (C.weights i : ℝ) * (boolSign ((C.gates i).eval x y) : ℝ)| ≤
          (C.weightSum : ℝ) := fun x y => by
      calc _ ≤ ∑ i : Fin s, |(C.weights i : ℝ) * (boolSign ((C.gates i).eval x y) : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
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
  have hM_abs : ∀ x y, |M x y| = M x y * (boolSign (C.eval x y) : ℝ) := fun x y => by
    have h1 := abs_of_nonneg (hagree x y)
    have hsb : |(boolSign (C.eval x y) : ℝ)| = 1 := by cases C.eval x y <;> simp [boolSign]
    rw [abs_mul, hsb, mul_one] at h1
    exact h1
  have hpt : ∀ x y, |M x y| ≤
      -(c₀ : ℝ) * M x y +
      ∑ i : Fin s, (C.weights i : ℝ) * (M x y * (boolSign ((C.gates i).eval x y) : ℝ)) := by
    intro x y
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
          congr 1; ring
          refine Finset.sum_congr rfl fun i _ => by ring
  have hbias : |∑ x : X, ∑ y : Y, M x y| ≤
      B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
    have hb := bilinear_abs_le_of_hasOpNormLe hB (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hb
    rwa [mul_assoc, ← Real.sqrt_mul (Nat.cast_nonneg _)] at hb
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
            ∑ i : Fin s, (C.weights i : ℝ) * (∑ y : Y, M x y * (boolSign ((C.gates i).eval x y) : ℝ)) := by
          intro x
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
          Finset.sum_le_sum fun i _ => by
            calc _ ≤ |(C.weights i : ℝ) * (∑ x : X, ∑ y : Y, M x y * (boolSign ((C.gates i).eval x y) : ℝ))| :=
                  le_abs_self _
              _ = _ := abs_mul _ _
        linarith
    _ ≤ (C.weightSum : ℝ) * (B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) +
        ∑ i : Fin s, |(C.weights i : ℝ)| *
          (stairConst (Fintype.card Y) * B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) := by
        have h1 : |(c₀ : ℝ)| * |∑ x : X, ∑ y : Y, M x y| ≤
            (C.weightSum : ℝ) * (B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) :=
          mul_le_mul hc0_le hbias (abs_nonneg _) (Nat.cast_nonneg _)
        have h2 : ∑ i : Fin s, |(C.weights i : ℝ)| *
            |∑ x : X, ∑ y : Y, M x y * (boolSign ((C.gates i).eval x y) : ℝ)| ≤
            ∑ i : Fin s, |(C.weights i : ℝ)| *
              (stairConst (Fintype.card Y) * B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (separableLTF_corr_le_trig_right hB (C.gates i)) (abs_nonneg _)
        linarith
    _ = (C.weightSum : ℝ) * (stairConst (Fintype.card Y) + 1) * B *
          Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
        rw [← Finset.sum_mul, hW_abs]; ring


/-! ### 4C. Self-Contained Hadamard–Muroga–Toda–Takasu Integer-Weight Rounding for Unrestricted `THR_s ∘ THR` -/


/-- Helper: product monotonicity on `Finset` for nonnegative real functions. -/
private theorem prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
      have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a t)
      have hft_nn : 0 ≤ ∏ i ∈ t, f i :=
        Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hgt_le : ∏ i ∈ t, f i ≤ ∏ i ∈ t, g i :=
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
           (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
      exact mul_le_mul hga hgt_le hft_nn (hfa.trans hga)

/-- **Hadamard's Determinant Inequality (Row Form):**
For every real `m × m` matrix `A`, `|A.det| ≤ ∏ i, √(∑ j, (A i j)^2)`. -/
theorem hadamard_det_le_prod_rowNorm {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    |A.det| ≤ ∏ i : Fin m, Real.sqrt (∑ j : Fin m, A i j ^ 2) := by
  by_cases hdet0 : A.det = 0
  · rw [hdet0, abs_zero]
    exact Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
  · let r : Fin m → ℝ := fun i => Real.sqrt (∑ j : Fin m, A i j ^ 2)
    have hr_pos : ∀ i : Fin m, 0 < r i := by
      intro i
      refine Real.sqrt_pos.mpr ?_
      have hnn : 0 ≤ ∑ j : Fin m, A i j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      refine lt_of_le_of_ne hnn fun hzero => hdet0 ?_
      have hall : ∀ j : Fin m, A i j = 0 := fun j => by
        have hsq0 : A i j ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (A i k))).mp hzero.symm j
            (Finset.mem_univ j)
        exact sq_eq_zero_iff.mp hsq0
      exact Matrix.det_eq_zero_of_row_eq_zero i hall
    let B : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => A i j / r i
    have hAB : A = Matrix.diagonal r * B := by
      ext i j
      simp only [Matrix.diagonal_mul, B, Matrix.of_apply]
      have hne : r i ≠ 0 := (hr_pos i).ne'
      field_simp [hne]
    have hdetA : A.det = (∏ i : Fin m, r i) * B.det := by
      rw [hAB, Matrix.det_mul, Matrix.det_diagonal]
    have hBdet_ne : B.det ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hdetA
      exact hdet0 hdetA
    let G : Matrix (Fin m) (Fin m) ℝ := B * Bᵀ
    have hG_herm : G.IsHermitian := by
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      simp [G, Matrix.transpose_mul]
    have hG_psd : G.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hG_herm, fun x => ?_⟩
      have hquad : star x ⬝ᵥ (G *ᵥ x) = ∑ j : Fin m, ((Bᵀ *ᵥ x) j) ^ 2 := by
        calc star x ⬝ᵥ ((B * Bᵀ) *ᵥ x)
            = x ⬝ᵥ (B *ᵥ (Bᵀ *ᵥ x)) := by simp [Matrix.mulVec_mulVec]
          _ = (Bᵀ *ᵥ x) ⬝ᵥ (Bᵀ *ᵥ x) := by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
          _ = ∑ j : Fin m, ((Bᵀ *ᵥ x) j) ^ 2 := by
              simp only [dotProduct]
              refine Finset.sum_congr rfl fun j _ => by ring
      rw [hquad]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hG_det : G.det = B.det ^ 2 := by
      rw [Matrix.det_mul, Matrix.det_transpose, sq]
    have hG_pd : G.PosDef :=
      hG_psd.posDef_iff_det_ne_zero.mpr (by rw [hG_det]; exact pow_ne_zero 2 hBdet_ne)
    have hG_diag : ∀ i : Fin m, G i i = 1 := by
      intro i
      have hsum_nn : 0 ≤ ∑ j : Fin m, A i j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hr_sq : r i ^ 2 = ∑ j : Fin m, A i j ^ 2 := Real.sq_sqrt hsum_nn
      have hne : r i ^ 2 ≠ 0 := pow_ne_zero 2 (hr_pos i).ne'
      calc G i i = ∑ j : Fin m, (A i j / r i) * (A i j / r i) := by
              simp [G, B, Matrix.mul_apply]
        _ = (∑ j : Fin m, A i j ^ 2) / r i ^ 2 := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ = r i ^ 2 / r i ^ 2 := by rw [hr_sq]
        _ = 1 := div_self hne
    have hG_trace : G.trace = (m : ℝ) := by
      simp [Matrix.trace, Matrix.diag, hG_diag]
    have heig_pos : ∀ i : Fin m, 0 < hG_herm.eigenvalues i := fun i => hG_pd.eigenvalues_pos i
    have heig_sum : ∑ i : Fin m, hG_herm.eigenvalues i = (m : ℝ) := by
      have h := hG_herm.trace_eq_sum_eigenvalues
      simpa [hG_trace] using h.symm
    have heig_prod : ∏ i : Fin m, hG_herm.eigenvalues i = B.det ^ 2 := by
      have h := hG_herm.det_eq_prod_eigenvalues
      simpa [hG_det] using h.symm
    have hBsq_le : B.det ^ 2 ≤ 1 := by
      calc B.det ^ 2
          = ∏ i : Fin m, hG_herm.eigenvalues i := heig_prod.symm
        _ ≤ ∏ i : Fin m, Real.exp (hG_herm.eigenvalues i - 1) := by
            refine prod_le_prod_of_nonneg Finset.univ _ _ (fun i _ => (heig_pos i).le) fun i _ => ?_
            have h := Real.add_one_le_exp (hG_herm.eigenvalues i - 1)
            linarith
        _ = Real.exp (∑ i : Fin m, (hG_herm.eigenvalues i - 1)) := (Real.exp_sum _ _).symm
        _ = Real.exp 0 := by
            congr 1
            rw [Finset.sum_sub_distrib, heig_sum]
            simp
        _ = 1 := Real.exp_zero
    have hBabs_le : |B.det| ≤ 1 := by
      have hsq : |B.det| ^ 2 ≤ (1 : ℝ) ^ 2 := by simpa [sq_abs] using hBsq_le
      exact le_of_sq_le_sq hsq (by norm_num)
    have hprod_nn : 0 ≤ ∏ i : Fin m, r i := Finset.prod_nonneg fun i _ => (hr_pos i).le
    rw [hdetA, abs_mul, abs_of_nonneg hprod_nn]
    calc (∏ i : Fin m, r i) * |B.det|
        ≤ (∏ i : Fin m, r i) * 1 := mul_le_mul_of_nonneg_left hBabs_le hprod_nn
      _ = ∏ i : Fin m, r i := mul_one _

/-- **Hadamard's Determinant Inequality (Column Form):**
For every real `m × m` matrix `A`, `|A.det| ≤ ∏ j, √(∑ i, (A i j)^2)`. -/
theorem hadamard_det_le_prod_colNorm {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    |A.det| ≤ ∏ j : Fin m, Real.sqrt (∑ i : Fin m, A i j ^ 2) := by
  rw [← Matrix.det_transpose]
  simpa [Matrix.transpose_apply] using hadamard_det_le_prod_rowNorm Aᵀ

/-- **Sharp `{0, 1}`-with-All-Ones-Last-Column Hadamard Bound:**
If an `(s + 1) × (s + 1)` real matrix `A` has entries in `{0, 1}` in its first `s` columns and
`1` everywhere in its last column `Fin.last s`, then multiplying each of the first `s` columns
by `2` and subtracting the last column maps `A` to a `±1` matrix `B` with `det B = 2^s · det A`,
yielding `2^s · |det A| ≤ (√(s + 1))^(s + 1)` and `(2^s · |det A|)^2 ≤ (s + 1)^(s + 1)`. -/
theorem hadamard_det_zeroOne_lastColOne_le {s : ℕ}
    (A : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ)
    (h01 : ∀ (i : Fin (s + 1)) (k : Fin (s + 1)), k.val < s → A i k = 0 ∨ A i k = 1)
    (hlast : ∀ i : Fin (s + 1), A i (Fin.last s) = 1) :
    (2 : ℝ) ^ s * |A.det| ≤ (Real.sqrt ((s : ℝ) + 1)) ^ (s + 1) ∧
    ((2 : ℝ) ^ s * |A.det|) ^ 2 ≤ ((s : ℝ) + 1) ^ (s + 1) := by
  let U : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ :=
    Matrix.of fun r k =>
      if k.val < s then
        if r = k then 2 else if r = Fin.last s then -1 else 0
      else
        if r = Fin.last s then 1 else 0
  have hU_tri : Uᵀ.BlockTriangular id := by
    intro k r hkr
    simp only [Matrix.transpose_apply, U, Matrix.of_apply]
    have hlt : r.val < k.val := hkr
    have hr_ne_k : r ≠ k := fun h => by subst h; exact lt_irrefl _ hlt
    have hr_ne_last : r ≠ Fin.last s := fun h => by
      have hk_le : k.val ≤ s := Nat.lt_succ_iff.mp k.isLt
      have hr_eq : r.val = s := by simp [h]
      omega
    simp only [hr_ne_k, hr_ne_last, ↓reduceIte, ite_self]
  have hU_det : U.det = (2 : ℝ) ^ s := by
    rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular hU_tri]
    have hdiag : ∀ k : Fin (s + 1), Uᵀ k k = if k.val < s then 2 else 1 := fun k => by
      simp only [Matrix.transpose_apply, U, Matrix.of_apply]
      by_cases hk : k.val < s
      · simp [hk]
      · have hkl : k = Fin.last s := Fin.ext (by have := k.isLt; simp [Fin.last]; omega)
        rw [ite_eq_right hk, ite_eq_right hk]
        simp [hkl]
    simp_rw [hdiag]
    rw [Fin.prod_univ_castSucc]
    have hlast_not : ¬ (Fin.last s).val < s := by simp [Fin.last]
    rw [ite_eq_right hlast_not, mul_one]
    have hcast : ∀ i : Fin s, (if (Fin.castSucc i).val < s then (2 : ℝ) else 1) = 2 := fun i => by
      simp [i.isLt]
    simp_rw [hcast]
    simp
  let B : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ := A * U
  have hB_sq : ∀ i k : Fin (s + 1), B i k ^ 2 = 1 := by
    intro i k
    by_cases hk : k.val < s
    · have hk_ne_last : k ≠ Fin.last s := fun h => by simp [h] at hk
      have hsum : B i k = 2 * A i k - 1 := by
        change ∑ r : Fin (s + 1), A i r * U r k = 2 * A i k - 1
        have hterm : ∀ r : Fin (s + 1),
            A i r * U r k =
              (if r = k then 2 * A i k else 0) + (if r = Fin.last s then -A i (Fin.last s) else 0) := by
          intro r
          simp only [U, Matrix.of_apply, hk, ↓reduceIte]
          by_cases hrk : r = k
          · subst hrk; simp [hk_ne_last]; ring
          · by_cases hrl : r = Fin.last s
            · subst hrl; simp [hrk]
            · simp [hrk, hrl]
        simp_rw [hterm, Finset.sum_add_distrib]
        simp [hlast i]
        ring
      rw [hsum]
      rcases h01 i k hk with h | h <;> rw [h] <;> norm_num
    · have hsum : B i k = 1 := by
        change ∑ r : Fin (s + 1), A i r * U r k = 1
        have hterm : ∀ r : Fin (s + 1),
            A i r * U r k = if r = Fin.last s then A i (Fin.last s) else 0 := by
          intro r
          simp only [U, Matrix.of_apply, hk, ↓reduceIte]
          split_ifs with hrl
          · rw [hrl, mul_one]
          · rw [mul_zero]
        simp_rw [hterm]
        simp [hlast i]
      rw [hsum]; norm_num
  have hB_had := hadamard_det_le_prod_rowNorm B
  have hB_det : |B.det| = (2 : ℝ) ^ s * |A.det| := by
    rw [show B = A * U from rfl, Matrix.det_mul, hU_det, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ s), mul_comm]
  have hprod : (∏ i : Fin (s + 1), Real.sqrt (∑ j : Fin (s + 1), B i j ^ 2)) =
      (Real.sqrt ((s : ℝ) + 1)) ^ (s + 1) := by
    have hrow : ∀ i : Fin (s + 1), (∑ j : Fin (s + 1), B i j ^ 2) = (s : ℝ) + 1 := fun i => by
      simp_rw [hB_sq i]
      simp
    simp_rw [hrow]
    simp
  rw [hB_det, hprod] at hB_had
  refine ⟨hB_had, ?_⟩
  have hsq := pow_le_pow_left₀ (by positivity) hB_had 2
  calc ((2 : ℝ) ^ s * |A.det|) ^ 2
      ≤ ((Real.sqrt ((s : ℝ) + 1)) ^ (s + 1)) ^ 2 := hsq
    _ = ((Real.sqrt ((s : ℝ) + 1)) ^ 2) ^ (s + 1) := by rw [← pow_mul, mul_comm, pow_mul]
    _ = ((s : ℝ) + 1) ^ (s + 1) := by rw [Real.sq_sqrt (by positivity)]

/-! ### 1.2 Exact Muroga–Toda–Takasu Integer-Weight Bounds & Monotonicity -/

/- `murogaCoordBound` and `murogaWeightBound` are imported from `P521Sweep.Defs`. -/

theorem murogaCoordBound_one : murogaCoordBound 1 = 1 := by
  unfold murogaCoordBound
  have h4 : Nat.sqrt ((1 + 1) ^ (1 + 1)) = 2 :=
    Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by decide))) (Nat.le_sqrt.mpr (by decide))
  rw [h4]
  rfl

theorem murogaCoordBound_two : murogaCoordBound 2 = 1 := by
  unfold murogaCoordBound
  have h27 : Nat.sqrt ((2 + 1) ^ (2 + 1)) = 5 :=
    Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by decide))) (Nat.le_sqrt.mpr (by decide))
  rw [h27]
  rfl

theorem murogaWeightBound_zero : murogaWeightBound 0 = 0 := by decide

theorem murogaWeightBound_one : murogaWeightBound 1 = 1 := by
  unfold murogaWeightBound; rw [murogaCoordBound_one]

theorem murogaWeightBound_two : murogaWeightBound 2 = 2 := by
  unfold murogaWeightBound; rw [murogaCoordBound_two]

/-- Helper: `4 * (s + 1)^(s + 1) ≤ (s + 2)^(s + 2)` for every `s : ℕ`. -/
private theorem four_mul_pow_le_succ_pow (s : ℕ) :
    4 * (s + 1) ^ (s + 1) ≤ (s + 2) ^ (s + 2) := by
  cases s with
  | zero => decide
  | succ k =>
      have hdouble : ∀ m : ℕ, 1 ≤ m → 2 * m ^ m ≤ (m + 1) ^ m := fun m hm => by
        have hstep : ∀ n : ℕ, m ^ n + n * m ^ (n - 1) ≤ (m + 1) ^ n := fun n => by
          induction n with
          | zero => simp
          | succ n ih =>
              cases n with
              | zero => simp
              | succ n =>
                  have h1 : m ^ (n + 1) + (n + 1) * m ^ n ≤ (m + 1) ^ (n + 1) := by simpa using ih
                  calc m ^ (n + 2) + (n + 2) * m ^ (n + 1)
                      = m * (m ^ (n + 1) + (n + 1) * m ^ n) + m ^ (n + 1) := by
                          rw [pow_succ', pow_succ']; ring
                    _ ≤ m * (m + 1) ^ (n + 1) + (m + 1) ^ (n + 1) := by
                          have hle : m ^ (n + 1) ≤ (m + 1) ^ (n + 1) := Nat.pow_le_pow_left (by omega) _
                          exact Nat.add_le_add (Nat.mul_le_mul_left m h1) hle
                    _ = (m + 1) ^ (n + 2) := by rw [pow_succ']; ring
        have h := hstep m
        have heq : m ^ m + m * m ^ (m - 1) = 2 * m ^ m := by
          have hp : m * m ^ (m - 1) = m ^ m := by
            cases m with
            | zero => omega
            | succ r => simp [pow_succ']
          rw [hp]; ring
        linarith
      have h2 := hdouble (k + 2) (by omega)
      have hge2 : 2 ≤ k + 3 := by omega
      calc 4 * (k + 2) ^ (k + 2)
          = 2 * (2 * (k + 2) ^ (k + 2)) := by ring
        _ ≤ (k + 3) * (k + 3) ^ (k + 2) := Nat.mul_le_mul hge2 h2
        _ = (k + 3) ^ (k + 3) := (pow_succ' (k + 3) (k + 2)).symm

/-- `murogaCoordBound` is monotone across all `ℕ`. -/
theorem murogaCoordBound_mono : Monotone murogaCoordBound := by
  refine monotone_nat_of_le_succ fun s => ?_
  unfold murogaCoordBound
  have h4 := four_mul_pow_le_succ_pow s
  have hsqrt : 2 * Nat.sqrt ((s + 1) ^ (s + 1)) ≤ Nat.sqrt ((s + 2) ^ (s + 2)) := by
    refine Nat.le_sqrt.mpr ?_
    have hsq : Nat.sqrt ((s + 1) ^ (s + 1)) * Nat.sqrt ((s + 1) ^ (s + 1)) ≤ (s + 1) ^ (s + 1) :=
      Nat.sqrt_le _
    calc (2 * Nat.sqrt ((s + 1) ^ (s + 1))) * (2 * Nat.sqrt ((s + 1) ^ (s + 1)))
        = 4 * (Nat.sqrt ((s + 1) ^ (s + 1)) * Nat.sqrt ((s + 1) ^ (s + 1))) := by ring
      _ ≤ 4 * (s + 1) ^ (s + 1) := Nat.mul_le_mul_left 4 hsq
      _ ≤ (s + 2) ^ (s + 2) := h4
  have hdiv : Nat.sqrt ((s + 1) ^ (s + 1)) / 2 ^ s =
      (2 * Nat.sqrt ((s + 1) ^ (s + 1))) / (2 * 2 ^ s) :=
    (Nat.mul_div_mul_left _ _ (by decide : 0 < 2)).symm
  rw [hdiv, show 2 ^ (s + 1) = 2 * 2 ^ s from pow_succ' 2 s]
  exact Nat.div_le_div_right hsqrt

/-- `murogaWeightBound` is monotone across all `ℕ`. -/
theorem murogaWeightBound_mono : Monotone murogaWeightBound := fun _ _ hab =>
  Nat.mul_le_mul hab (murogaCoordBound_mono hab)

/-- Squared closed-form ceiling on `murogaWeightBound s` (zero `Nat.sqrt` loss!). -/
theorem murogaWeightBound_sq_mul_four_pow_le (s : ℕ) :
    (murogaWeightBound s) ^ 2 * 4 ^ s ≤ s ^ 2 * (s + 1) ^ (s + 1) := by
  have h1 : murogaCoordBound s * 2 ^ s ≤ Nat.sqrt ((s + 1) ^ (s + 1)) := by
    unfold murogaCoordBound
    rw [mul_comm]
    exact Nat.mul_div_le _ _
  have h2 : (murogaCoordBound s * 2 ^ s) ^ 2 ≤ (s + 1) ^ (s + 1) := by
    calc (murogaCoordBound s * 2 ^ s) ^ 2
        = (murogaCoordBound s * 2 ^ s) * (murogaCoordBound s * 2 ^ s) := sq _
      _ ≤ Nat.sqrt ((s + 1) ^ (s + 1)) * Nat.sqrt ((s + 1) ^ (s + 1)) := Nat.mul_le_mul h1 h1
      _ ≤ (s + 1) ^ (s + 1) := Nat.sqrt_le _
  have h4 : (2 ^ s) ^ 2 = 4 ^ s := by
    rw [← pow_mul, mul_comm s 2, pow_mul]; norm_num
  calc (murogaWeightBound s) ^ 2 * 4 ^ s
      = s ^ 2 * (murogaCoordBound s * 2 ^ s) ^ 2 := by
          unfold murogaWeightBound; rw [mul_pow, mul_pow, h4]; ring
    _ ≤ s ^ 2 * (s + 1) ^ (s + 1) := Nat.mul_le_mul_left _ h2

/-- Zero-`Nat.sqrt`-reduction certificate lemma for upper-bounding `murogaWeightBound s`. -/
theorem murogaWeightBound_le_of_pow_lt {s K B : ℕ}
    (hpow : (s + 1) ^ (s + 1) < ((K + 1) * 2 ^ s) ^ 2)
    (hKB : s * K ≤ B) :
    murogaWeightBound s ≤ B := by
  have hsqrt : Nat.sqrt ((s + 1) ^ (s + 1)) < (K + 1) * 2 ^ s :=
    Nat.sqrt_lt'.mpr (by simpa [sq] using hpow)
  have hdiv : murogaCoordBound s < K + 1 :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s)).mpr hsqrt
  exact (Nat.mul_le_mul_left s (Nat.lt_succ_iff.mp hdiv)).trans hKB

/-- Monotonicity transfer: `B < murogaWeightBound s` and `murogaWeightBound s₀ ≤ B` force `s₀ + 1 ≤ s`. -/
theorem succ_le_of_murogaWeightBound_gt {s s₀ B : ℕ}
    (hgt : B < murogaWeightBound s) (hle : murogaWeightBound s₀ ≤ B) :
    s₀ + 1 ≤ s := by
  by_contra hlt
  have hs : s ≤ s₀ := by omega
  have hmono := murogaWeightBound_mono hs
  omega

/-! ### 1.3 Finite-Dimensional LP Vertex Extraction & Muroga–Toda–Takasu–Hadamard Theorem -/

/-- Extended `{0, 1}`-plus-constant-`1` feature vector `R_int x = (x_0, ..., x_{s-1}, 1)` in `ℤ^(s+1)`. -/
private def ltfRowInt {s : ℕ} (x : Cube s) : Fin (s + 1) → ℤ :=
  fun k => if h : k.val < s then (if x ⟨k.val, h⟩ then 1 else 0) else 1

/-- Real cast of `ltfRowInt x`. -/
private def ltfRowReal {s : ℕ} (x : Cube s) : Fin (s + 1) → ℝ :=
  fun k => (ltfRowInt x k : ℝ)

private theorem ltfRowReal_dotProduct {s : ℕ} (x : Cube s) (v : Fin (s + 1) → ℝ) :
    ltfRowReal x ⬝ᵥ v = (∑ j : Fin s, if x j then v (Fin.castSucc j) else 0) + v (Fin.last s) := by
  unfold dotProduct ltfRowReal ltfRowInt
  rw [Fin.sum_univ_castSucc]
  have hlast : ¬ (Fin.last s).val < s := by simp [Fin.last]
  simp only [hlast, ↓reduceDIte, Int.cast_one, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : (Fin.castSucc j).val < s := j.isLt
  simp only [hj, ↓reduceDIte]
  have hfin : (⟨(Fin.castSucc j).val, hj⟩ : Fin s) = j := Fin.ext rfl
  rw [hfin]
  cases x j <;> simp

private theorem ltfRowInt_dotProduct {s : ℕ} (x : Cube s) (u : Fin (s + 1) → ℤ) :
    ltfRowInt x ⬝ᵥ u = (∑ j : Fin s, if x j then u (Fin.castSucc j) else 0) + u (Fin.last s) := by
  unfold dotProduct ltfRowInt
  rw [Fin.sum_univ_castSucc]
  have hlast : ¬ (Fin.last s).val < s := by simp [Fin.last]
  simp only [hlast, ↓reduceDIte, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : (Fin.castSucc j).val < s := j.isLt
  simp only [hj, ↓reduceDIte]
  have hfin : (⟨(Fin.castSucc j).val, hj⟩ : Fin s) = j := Fin.ext rfl
  rw [hfin]
  cases x j <;> simp

private def basisVec {n : ℕ} (i : Fin n) : Cube n :=
  fun j => decide (j = i)

/-- `{ltfRowReal x | x ∈ Cube s}` spans all of `ℝ^(s+1)`: the only vector orthogonal to every row
is `0`. -/
private theorem eq_zero_of_forall_ltfRowReal_dotProduct_eq_zero {s : ℕ} {d : Fin (s + 1) → ℝ}
    (h : ∀ x : Cube s, ltfRowReal x ⬝ᵥ d = 0) : d = 0 := by
  have hlast : d (Fin.last s) = 0 := by
    have h0 := h (fun _ => false)
    rw [ltfRowReal_dotProduct] at h0
    simpa using h0
  funext k
  by_cases hk : k.val < s
  · let j : Fin s := ⟨k.val, hk⟩
    have hj_eq : Fin.castSucc j = k := Fin.ext rfl
    have he := h (basisVec j)
    rw [ltfRowReal_dotProduct, hlast, add_zero] at he
    have hsum : (∑ i : Fin s, if basisVec j i then d (Fin.castSucc i) else 0) =
        d (Fin.castSucc j) := by
      rw [Finset.sum_eq_single j]
      · simp [basisVec]
      · intro i _ hij; simp [basisVec, hij]
      · intro hm; exact absurd (Finset.mem_univ j) hm
    rw [hsum, hj_eq] at he
    exact he
  · have hkl : k = Fin.last s := Fin.ext (by have := k.isLt; simp [Fin.last]; omega)
    rw [hkl]; exact hlast

/-- Feasible separating polyhedron for a Boolean function `f : Cube s → Bool`:
`⟨R(x), v⟩ ≥ 0` when `f x = true`, and `⟨R(x), v⟩ ≤ -1` when `f x = false`. -/
private def InSepPoly {s : ℕ} (f : Cube s → Bool) (v : Fin (s + 1) → ℝ) : Prop :=
  ∀ x : Cube s, if f x then 0 ≤ ltfRowReal x ⬝ᵥ v else ltfRowReal x ⬝ᵥ v ≤ -1

private def sepRhsInt {s : ℕ} (f : Cube s → Bool) (x : Cube s) : ℤ :=
  if f x then 0 else -1

private def sepRhsReal {s : ℕ} (f : Cube s → Bool) (x : Cube s) : ℝ :=
  (sepRhsInt f x : ℝ)

private def sepSign {s : ℕ} (f : Cube s → Bool) (x : Cube s) : ℝ :=
  if f x then 1 else -1

private theorem inSepPoly_iff {s : ℕ} {f : Cube s → Bool} {v : Fin (s + 1) → ℝ} :
    InSepPoly f v ↔ ∀ x : Cube s, 0 ≤ sepSign f x * (ltfRowReal x ⬝ᵥ v - sepRhsReal f x) := by
  unfold InSepPoly sepSign sepRhsReal sepRhsInt
  refine forall_congr' fun x => ?_
  cases f x <;> simp

/-- Tight constraint set `T(v) = {x ∈ Cube s | ⟨R(x), v⟩ = sepRhsReal f x}`. -/
private noncomputable def tightSet {s : ℕ} (f : Cube s → Bool) (v : Fin (s + 1) → ℝ) :
    Finset (Cube s) :=
  open Classical in Finset.univ.filter fun x => ltfRowReal x ⬝ᵥ v = sepRhsReal f x

/-- Subspace spanned by tight constraint rows `R(T(v))`. -/
private noncomputable def tightSpan {s : ℕ} (f : Cube s → Bool) (v : Fin (s + 1) → ℝ) :
    Submodule ℝ (Fin (s + 1) → ℝ) :=
  Submodule.span ℝ (ltfRowReal '' ((tightSet f v : Finset (Cube s)) : Set (Cube s)))

/-- One rank-increasing simplex/boundary walk step inside `InSepPoly f`. -/
private theorem sepPoly_rank_step {s : ℕ} {f : Cube s → Bool} {v : Fin (s + 1) → ℝ}
    (hv : InSepPoly f v) (hlt : Module.finrank ℝ (tightSpan f v) < s + 1) :
    ∃ v' : Fin (s + 1) → ℝ, InSepPoly f v' ∧
      Module.finrank ℝ (tightSpan f v) < Module.finrank ℝ (tightSpan f v') := by
  classical
  -- Step 1: Extract nonzero `d₀` orthogonal to `tightSpan f v` via rank-nullity on a finite basis.
  let bV := Module.finBasis ℝ (tightSpan f v)
  let L : (Fin (s + 1) → ℝ) →ₗ[ℝ] (Fin (Module.finrank ℝ (tightSpan f v)) → ℝ) :=
    { toFun := fun d i => (bV i : Fin (s + 1) → ℝ) ⬝ᵥ d
      map_add' := fun d₁ d₂ => by funext i; exact dotProduct_add _ _ _
      map_smul' := fun c d => by funext i; exact dotProduct_smul _ _ _ }
  have hnot_inj : ¬ Function.Injective L := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at hle
    omega
  unfold Function.Injective at hnot_inj
  push Not at hnot_inj
  rcases hnot_inj with ⟨d₁, d₂, hLd, hne⟩
  let d₀ : Fin (s + 1) → ℝ := d₁ - d₂
  have hd₀_ne : d₀ ≠ 0 := sub_ne_zero.mpr hne
  have hd₀_orth_basis : ∀ i, (bV i : Fin (s + 1) → ℝ) ⬝ᵥ d₀ = 0 := fun i => by
    have hsub : L d₀ = 0 := by rw [map_sub, hLd, sub_self]
    exact congrFun hsub i
  have hd₀_orth_span : ∀ y ∈ tightSpan f v, y ⬝ᵥ d₀ = 0 := by
    intro y hy
    let y' : tightSpan f v := ⟨y, hy⟩
    have hy_eq : y = ∑ i, bV.repr y' i • (bV i : Fin (s + 1) → ℝ) := by
      have hval := congrArg (Submodule.subtype (tightSpan f v)) (bV.sum_repr y')
      rw [map_sum] at hval
      simp_rw [map_smul] at hval
      exact hval.symm
    rw [hy_eq, sum_dotProduct]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [smul_dotProduct, hd₀_orth_basis i, smul_zero]
  -- Step 2: Find some `x₁` with `R(x₁) ⬝ᵥ d₀ ≠ 0`, and orient `d = ±d₀` so `sepSign x₁ * (R(x₁) ⬝ᵥ d) < 0`.
  have hex_nz : ∃ x₁ : Cube s, ltfRowReal x₁ ⬝ᵥ d₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hd₀_ne (eq_zero_of_forall_ltfRowReal_dotProduct_eq_zero hall)
  rcases hex_nz with ⟨x₁, hx₁⟩
  let d : Fin (s + 1) → ℝ := if sepSign f x₁ * (ltfRowReal x₁ ⬝ᵥ d₀) < 0 then d₀ else -d₀
  have hd_orth_span : ∀ y ∈ tightSpan f v, y ⬝ᵥ d = 0 := by
    intro y hy
    dsimp only [d]
    split_ifs
    · exact hd₀_orth_span y hy
    · rw [dotProduct_neg, hd₀_orth_span y hy, neg_zero]
  have hd_neg_x₁ : sepSign f x₁ * (ltfRowReal x₁ ⬝ᵥ d) < 0 := by
    dsimp only [d]
    have hsn_ne : sepSign f x₁ ≠ 0 := by unfold sepSign; cases f x₁ <;> norm_num
    have hprod_ne : sepSign f x₁ * (ltfRowReal x₁ ⬝ᵥ d₀) ≠ 0 := mul_ne_zero hsn_ne hx₁
    split_ifs with hlt0
    · exact hlt0
    · rw [dotProduct_neg, mul_neg]
      have hpos : 0 < sepSign f x₁ * (ltfRowReal x₁ ⬝ᵥ d₀) :=
        lt_of_le_of_ne (not_lt.mp hlt0) hprod_ne.symm
      linarith
  -- Step 3: Walk along `d` until the first blocking constraint hits equality.
  let U : Finset (Cube s) := Finset.univ.filter fun x => sepSign f x * (ltfRowReal x ⬝ᵥ d) < 0
  have hU_ne : U.Nonempty := ⟨x₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd_neg_x₁⟩⟩
  let ratio : Cube s → ℝ := fun x =>
    (sepSign f x * (ltfRowReal x ⬝ᵥ v - sepRhsReal f x)) / (-(sepSign f x * (ltfRowReal x ⬝ᵥ d)))
  obtain ⟨xStar, hxStar_mem, hxStar_min⟩ := Finset.exists_min_image U ratio hU_ne
  have hden_pos : ∀ x ∈ U, 0 < -(sepSign f x * (ltfRowReal x ⬝ᵥ d)) := fun x hx => by
    have hlt0 := (Finset.mem_filter.mp hx).2; linarith
  have hU_not_tight : ∀ x ∈ U, x ∉ tightSet f v := fun x hx hmem => by
    have hspan_mem : ltfRowReal x ∈ tightSpan f v :=
      Submodule.subset_span ⟨x, hmem, rfl⟩
    have h0 := hd_orth_span (ltfRowReal x) hspan_mem
    have hlt0 := (Finset.mem_filter.mp hx).2
    rw [h0, mul_zero] at hlt0
    exact lt_irrefl _ hlt0
  have hratio_pos : 0 < ratio xStar := by
    have hslack_nn := inSepPoly_iff.mp hv xStar
    have hnotT := hU_not_tight xStar hxStar_mem
    have hdiff_ne : ltfRowReal xStar ⬝ᵥ v - sepRhsReal f xStar ≠ 0 := by
      intro h0
      apply hnotT
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, sub_eq_zero.mp h0⟩
    have hsn_ne : sepSign f xStar ≠ 0 := by unfold sepSign; cases f xStar <;> norm_num
    have hnum_pos : 0 < sepSign f xStar * (ltfRowReal xStar ⬝ᵥ v - sepRhsReal f xStar) :=
      lt_of_le_of_ne hslack_nn (mul_ne_zero hsn_ne hdiff_ne).symm
    exact div_pos hnum_pos (hden_pos xStar hxStar_mem)
  let tStar : ℝ := ratio xStar
  let v' : Fin (s + 1) → ℝ := v + tStar • d
  have hv'_in : InSepPoly f v' := by
    rw [inSepPoly_iff]
    intro x
    have hdot : ltfRowReal x ⬝ᵥ v' - sepRhsReal f x =
        (ltfRowReal x ⬝ᵥ v - sepRhsReal f x) + tStar * (ltfRowReal x ⬝ᵥ d) := by
      simp only [v', dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
    rw [hdot, mul_add]
    have hrew : sepSign f x * (tStar * (ltfRowReal x ⬝ᵥ d)) =
        tStar * (sepSign f x * (ltfRowReal x ⬝ᵥ d)) := by ring
    rw [hrew]
    by_cases hxU : x ∈ U
    · have hmin := hxStar_min x hxU
      have hdpos := hden_pos x hxU
      have hmul : tStar * (-(sepSign f x * (ltfRowReal x ⬝ᵥ d))) ≤
          sepSign f x * (ltfRowReal x ⬝ᵥ v - sepRhsReal f x) :=
        (le_div_iff₀ hdpos).mp hmin
      linarith
    · have hge : 0 ≤ sepSign f x * (ltfRowReal x ⬝ᵥ d) := by
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hxU
        exact hxU
      have hslack := inSepPoly_iff.mp hv x
      nlinarith
  have htight_sub : tightSet f v ⊆ tightSet f v' := by
    intro x hx
    have hspan_mem : ltfRowReal x ∈ tightSpan f v := Submodule.subset_span ⟨x, hx, rfl⟩
    have h0 := hd_orth_span (ltfRowReal x) hspan_mem
    have hvx : ltfRowReal x ⬝ᵥ v = sepRhsReal f x := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [v', dotProduct_add, dotProduct_smul, smul_eq_mul, h0, mul_zero, add_zero, hvx]
  have hxStar_tight : xStar ∈ tightSet f v' := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hden_ne : -(sepSign f xStar * (ltfRowReal xStar ⬝ᵥ d)) ≠ 0 :=
      (hden_pos xStar hxStar_mem).ne'
    have hsn_ne : sepSign f xStar ≠ 0 := by unfold sepSign; cases f xStar <;> norm_num
    have hprod0 : sepSign f xStar * (ltfRowReal xStar ⬝ᵥ v' - sepRhsReal f xStar) = 0 := by
      have hdot : ltfRowReal xStar ⬝ᵥ v' - sepRhsReal f xStar =
          (ltfRowReal xStar ⬝ᵥ v - sepRhsReal f xStar) + tStar * (ltfRowReal xStar ⬝ᵥ d) := by
        simp only [v', dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
      rw [hdot, mul_add]
      have hcancel : sepSign f xStar * (tStar * (ltfRowReal xStar ⬝ᵥ d)) =
          -(sepSign f xStar * (ltfRowReal xStar ⬝ᵥ v - sepRhsReal f xStar)) := by
        have hdot_ne : ltfRowReal xStar ⬝ᵥ d ≠ 0 := fun h0 => hden_ne (by simp [h0])
        dsimp only [tStar, ratio]
        field_simp [hden_ne, hsn_ne, hdot_ne]
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod0).resolve_left hsn_ne)
  have hspan_le : tightSpan f v ≤ tightSpan f v' := by
    unfold tightSpan
    exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr htight_sub))
  have hxStar_not_span : ltfRowReal xStar ∉ tightSpan f v := by
    intro hmem
    have h0 := hd_orth_span (ltfRowReal xStar) hmem
    have hlt0 := (Finset.mem_filter.mp hxStar_mem).2
    rw [h0, mul_zero] at hlt0
    exact lt_irrefl _ hlt0
  have hspan_lt : tightSpan f v < tightSpan f v' := by
    refine lt_of_le_of_ne hspan_le fun heq => hxStar_not_span ?_
    rw [heq]
    exact Submodule.subset_span ⟨xStar, hxStar_tight, rfl⟩
  exact ⟨v', hv'_in, Submodule.finrank_lt_finrank_of_lt hspan_lt⟩

/-- Every nonempty separating polyhedron `InSepPoly f` has a full-rank vertex (`rank = s + 1`). -/
private theorem exists_fullRank_vertex {s : ℕ} {f : Cube s → Bool}
    (hne : ∃ v₀ : Fin (s + 1) → ℝ, InSepPoly f v₀) :
    ∃ v : Fin (s + 1) → ℝ, InSepPoly f v ∧ Module.finrank ℝ (tightSpan f v) = s + 1 := by
  have haux : ∀ k : ℕ, ∀ v : Fin (s + 1) → ℝ,
      InSepPoly f v → (s + 1) - Module.finrank ℝ (tightSpan f v) ≤ k →
      ∃ v' : Fin (s + 1) → ℝ, InSepPoly f v' ∧ Module.finrank ℝ (tightSpan f v') = s + 1 := by
    intro k
    induction k with
    | zero =>
        intro v hv hk
        have hle : Module.finrank ℝ (tightSpan f v) ≤ s + 1 := by
          simpa [Module.finrank_fin_fun] using Submodule.finrank_le (tightSpan f v)
        exact ⟨v, hv, by omega⟩
    | succ k ih =>
        intro v hv hk
        have hle : Module.finrank ℝ (tightSpan f v) ≤ s + 1 := by
          simpa [Module.finrank_fin_fun] using Submodule.finrank_le (tightSpan f v)
        by_cases heq : Module.finrank ℝ (tightSpan f v) = s + 1
        · exact ⟨v, hv, heq⟩
        · obtain ⟨v₁, hv₁, hlt⟩ := sepPoly_rank_step hv (by omega)
          exact ih v₁ hv₁ (by omega)
  rcases hne with ⟨v₀, hv₀⟩
  exact haux (s + 1) v₀ hv₀ (Nat.sub_le _ _)

/-- **Muroga–Toda–Takasu–Hadamard Exact Integer-Weight Representation Theorem:**
For EVERY arbitrary real-weight `RealLTF s` (`w : Fin s → ℝ, θ : ℝ`) on `s` Boolean inputs
`Cube s`, there exist exact **integer** weights `w' : Fin s → ℤ` and integer threshold `θ' : ℤ`
computing the **EXACT SAME** Boolean function on all of `Cube s` with:
1. `∀ j : Fin s, (w' j).natAbs ≤ murogaCoordBound s` (`⌊√((s + 1)^(s + 1)) / 2^s⌋`),
2. `∀ j : Fin s, 4 ^ s * (w' j).natAbs ^ 2 ≤ (s + 1) ^ (s + 1)`,
3. `∀ j : Fin s, |(w' j : ℝ)| ≤ (Real.sqrt ((s : ℝ) + 1)) ^ (s + 1) / (2 : ℝ) ^ s`,
4. `∑ j : Fin s, (w' j).natAbs ≤ murogaWeightBound s`. -/
theorem realLTF_exists_intLTF_hadamard {s : ℕ} (g : RealLTF s) :
    ∃ (w' : Fin s → ℤ) (θ' : ℤ),
      (∀ x : Cube s, evalLTF w' θ' x = g.eval x) ∧
      (∀ j : Fin s, (w' j).natAbs ≤ murogaCoordBound s) ∧
      (∀ j : Fin s, 4 ^ s * (w' j).natAbs ^ 2 ≤ (s + 1) ^ (s + 1)) ∧
      (∀ j : Fin s, |(w' j : ℝ)| ≤ (Real.sqrt ((s : ℝ) + 1)) ^ (s + 1) / (2 : ℝ) ^ s) ∧
      (∑ j : Fin s, (w' j).natAbs ≤ murogaWeightBound s) := by
  classical
  -- Handle constant functions trivially with `w' = 0`.
  by_cases hconstF : ∀ x : Cube s, g.eval x = true
  · refine ⟨0, 0, fun x => ?_, fun _ => Nat.zero_le _, fun _ => by simp,
      fun _ => by simp; positivity, by simp⟩
    simp [evalLTF, hconstF x]
  · by_cases hconstT : ∀ x : Cube s, g.eval x = false
    · refine ⟨0, 1, fun x => ?_, fun _ => Nat.zero_le _, fun _ => by simp,
        fun _ => by simp; positivity, by simp⟩
      simp [evalLTF, hconstT x]
    · -- Non-constant `g.eval`: build an initial point in `InSepPoly g.eval` by scaling by `1 / ε`.
      let F : Finset (Cube s) := Finset.univ.filter fun x => g.eval x = false
      have hF_ne : F.Nonempty := by
        push Not at hconstF
        rcases hconstF with ⟨x₀, hx₀⟩
        exact ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr hx₀⟩⟩
      let gap : Cube s → ℝ := fun x => g.θ - linSum g.w x
      obtain ⟨xMin, hxMin_mem, hxMin_le⟩ := Finset.exists_min_image F gap hF_ne
      have hgap_pos : 0 < gap xMin := by
        have hfalse : g.eval xMin = false := (Finset.mem_filter.mp hxMin_mem).2
        unfold RealLTF.eval at hfalse
        have hlt : ¬ g.θ ≤ linSum g.w xMin := of_decide_eq_false hfalse
        dsimp only [gap]; linarith
      let v₀ : Fin (s + 1) → ℝ := fun k =>
        if h : k.val < s then g.w ⟨k.val, h⟩ / gap xMin else (-g.θ) / gap xMin
      have hv₀_in : InSepPoly g.eval v₀ := by
        intro x
        have hdot : ltfRowReal x ⬝ᵥ v₀ = (linSum g.w x - g.θ) / gap xMin := by
          rw [ltfRowReal_dotProduct]
          have hlast : ¬ (Fin.last s).val < s := by simp [Fin.last]
          have hsum : (∑ j : Fin s, if x j then v₀ (Fin.castSucc j) else 0) =
              linSum g.w x / gap xMin := by
            unfold linSum
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hj : (Fin.castSucc j).val < s := j.isLt
            simp only [v₀, hj, ↓reduceDIte]
            have hfin : (⟨(Fin.castSucc j).val, hj⟩ : Fin s) = j := Fin.ext rfl
            rw [hfin]
            cases x j <;> simp
          rw [hsum]
          simp only [v₀, hlast, ↓reduceDIte]
          ring
        rw [hdot]
        cases hx : g.eval x
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hmem : x ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
          have hge : gap xMin ≤ gap x := hxMin_le x hmem
          rw [div_le_iff₀ hgap_pos]
          dsimp only [gap] at hge; linarith
        · simp only [↓reduceIte]
          unfold RealLTF.eval at hx
          have hge : g.θ ≤ linSum g.w x := of_decide_eq_true hx
          exact div_nonneg (by linarith) hgap_pos.le
      -- Extract a full-rank vertex `vStar ∈ InSepPoly g.eval`.
      obtain ⟨vStar, hvStar_in, hvStar_rank⟩ := exists_fullRank_vertex ⟨v₀, hv₀_in⟩
      -- Extract `s + 1` linearly independent tight rows `ξ : Fin (s + 1) → Cube s`.
      have htop : tightSpan g.eval vStar = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [hvStar_rank, Module.finrank_fin_fun])
      let S : Set (Fin (s + 1) → ℝ) :=
        ltfRowReal '' ((tightSet g.eval vStar : Finset (Cube s)) : Set (Cube s))
      obtain ⟨I, hI_sub, hI_span, hI_li⟩ := exists_linearIndependent ℝ S
      have hS_fin : S.Finite := (Finset.finite_toSet _).image ltfRowReal
      have : Fintype I := (hS_fin.subset hI_sub).fintype
      let bI : Module.Basis I ℝ (Fin (s + 1) → ℝ) :=
        Module.Basis.mk hI_li (by
          rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hI_span]
          change ⊤ ≤ tightSpan g.eval vStar
          rw [htop])
      have hcardI : Fintype.card I = s + 1 := by
        have h := Module.finrank_eq_card_basis bI
        rw [Module.finrank_fin_fun] at h
        exact h.symm
      let eI : Fin (s + 1) ≃ I := (Fintype.equivFinOfCardEq hcardI).symm
      have hex_xi : ∀ i : Fin (s + 1), ∃ x ∈ tightSet g.eval vStar, ltfRowReal x = (eI i).1 := by
        intro i
        have hmemS : (eI i).1 ∈ S := hI_sub (eI i).2
        rcases hmemS with ⟨x, hx, hEq⟩
        exact ⟨x, hx, hEq⟩
      let ξ : Fin (s + 1) → Cube s := fun i => Classical.choose (hex_xi i)
      have hξ_mem : ∀ i, ξ i ∈ tightSet g.eval vStar := fun i => (Classical.choose_spec (hex_xi i)).1
      have hξ_eq : ∀ i, ltfRowReal (ξ i) = (eI i).1 := fun i => (Classical.choose_spec (hex_xi i)).2
      have hξ_li : LinearIndependent ℝ (fun i : Fin (s + 1) => ltfRowReal (ξ i)) := by
        have hcomp := hI_li.comp eI eI.injective
        convert hcomp using 1
        funext i; exact hξ_eq i
      -- Form the integer `(s + 1) × (s + 1)` tight constraint matrix `M_int` and RHS `b_int`.
      let M_int : Matrix (Fin (s + 1)) (Fin (s + 1)) ℤ := Matrix.of fun i k => ltfRowInt (ξ i) k
      let M_real : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ := M_int.map Int.cast
      let b_int : Fin (s + 1) → ℤ := fun i => sepRhsInt g.eval (ξ i)
      let b_real : Fin (s + 1) → ℝ := fun i => (b_int i : ℝ)
      have hM_det_ne : M_real.det ≠ 0 := by
        intro h0
        have hT0 : M_realᵀ.det = 0 := by rwa [Matrix.det_transpose]
        obtain ⟨c, hc_ne, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hT0
        have hsum : ∑ i : Fin (s + 1), c i • ltfRowReal (ξ i) = 0 := by
          funext k
          have hk := congrFun hMc k
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
          convert hk using 1
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [M_real, M_int, Matrix.map_apply, Matrix.of_apply, ltfRowReal]
          ring
        have hall0 := Fintype.linearIndependent_iff.mp hξ_li c hsum
        exact hc_ne (funext hall0)
      have hM_mul : M_real *ᵥ vStar = b_real := by
        funext i
        have htight : ltfRowReal (ξ i) ⬝ᵥ vStar = sepRhsReal g.eval (ξ i) :=
          (Finset.mem_filter.mp (hξ_mem i)).2
        change (fun k => (ltfRowInt (ξ i) k : ℝ)) ⬝ᵥ vStar = (sepRhsInt g.eval (ξ i) : ℝ)
        exact htight
      -- Apply Cramer's rule: `M_real.det • vStar = M_real.cramer b_real`.
      have hcramer_real : M_real.det • vStar = M_real.cramer b_real := by
        have h1 : M_real.adjugate *ᵥ (M_real *ᵥ vStar) = M_real.det • vStar := by
          rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
        rw [hM_mul] at h1
        rw [← h1, Matrix.cramer_eq_adjugate_mulVec]
      have hdet_cast : (M_int.det : ℝ) = M_real.det := by
        simpa [M_real] using RingHom.map_det (Int.castRingHom ℝ) M_int
      have hcramer_cast : ∀ k : Fin (s + 1), (M_int.cramer b_int k : ℝ) = M_real.cramer b_real k := by
        intro k
        rw [Matrix.cramer_apply, Matrix.cramer_apply]
        have hdet := RingHom.map_det (Int.castRingHom ℝ) (M_int.updateCol k b_int)
        have hupd : (M_int.updateCol k b_int).map (fun z : ℤ => (z : ℝ)) = M_real.updateCol k b_real := by
          ext i j
          by_cases hjk : j = k <;> simp [hjk, M_real, b_real]
        simpa [hupd] using hdet
      have hD_ne : M_int.det ≠ 0 := by
        intro h0; apply hM_det_ne; rw [← hdet_cast, h0, Int.cast_zero]
      let εD : ℤ := if 0 < M_int.det then 1 else -1
      have hεD_mul : εD * M_int.det = |M_int.det| := by
        dsimp only [εD]
        split_ifs with hpos
        · rw [one_mul, abs_of_pos hpos]
        · rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne (not_lt.mp hpos) hD_ne)]
      have hD_abs_ge : (1 : ℝ) ≤ (|M_int.det| : ℝ) := by
        have : (1 : ℤ) ≤ |M_int.det| := Int.one_le_abs hD_ne
        exact_mod_cast this
      let u_int : Fin (s + 1) → ℤ := fun k => εD * M_int.cramer b_int k
      have hu_eq : ∀ k : Fin (s + 1), (u_int k : ℝ) = (|M_int.det| : ℝ) * vStar k := by
        intro k
        have hk := congrFun hcramer_real k
        simp only [Pi.smul_apply, smul_eq_mul] at hk
        calc (u_int k : ℝ)
            = (εD : ℝ) * (M_int.cramer b_int k : ℝ) := by simp [u_int]
          _ = (εD : ℝ) * M_real.cramer b_real k := by rw [hcramer_cast k]
          _ = (εD : ℝ) * (M_real.det * vStar k) := by rw [← hk]
          _ = ((εD * M_int.det : ℤ) : ℝ) * vStar k := by rw [← hdet_cast]; push_cast; ring
          _ = (|M_int.det| : ℝ) * vStar k := by rw [hεD_mul, Int.cast_abs]
      let w' : Fin s → ℤ := fun j => u_int (Fin.castSucc j)
      let θ' : ℤ := -u_int (Fin.last s)
      -- Verify exact functional agreement on ALL of `Cube s`.
      have heval : ∀ x : Cube s, evalLTF w' θ' x = g.eval x := by
        intro x
        have hdot_cast : ((ltfRowInt x ⬝ᵥ u_int : ℤ) : ℝ) = (|M_int.det| : ℝ) * (ltfRowReal x ⬝ᵥ vStar) := by
          unfold dotProduct
          rw [Int.cast_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Int.cast_mul, hu_eq k]
          simp only [ltfRowReal]
          ring
        have hlin_int : (∑ j : Fin s, if x j then w' j else 0) - θ' = ltfRowInt x ⬝ᵥ u_int := by
          rw [ltfRowInt_dotProduct]
          dsimp only [w', θ']; ring
        have hvx := hvStar_in x
        unfold evalLTF
        cases hg : g.eval x
        · simp only [hg, Bool.false_eq_true, ↓reduceIte] at hvx
          have hle_R : ((ltfRowInt x ⬝ᵥ u_int : ℤ) : ℝ) ≤ -1 := by
            rw [hdot_cast]; nlinarith
          have hle_Z : ltfRowInt x ⬝ᵥ u_int ≤ -1 := by exact_mod_cast hle_R
          have hnot : ¬ θ' ≤ ∑ j : Fin s, if x j then w' j else 0 := by omega
          exact decide_eq_false hnot
        · simp only [hg, ↓reduceIte] at hvx
          have hge_R : (0 : ℝ) ≤ ((ltfRowInt x ⬝ᵥ u_int : ℤ) : ℝ) := by
            rw [hdot_cast]; nlinarith
          have hge_Z : (0 : ℤ) ≤ ltfRowInt x ⬝ᵥ u_int := by exact_mod_cast hge_R
          have hge : θ' ≤ ∑ j : Fin s, if x j then w' j else 0 := by omega
          exact decide_eq_true hge
      -- Bound every coordinate `|w' j|` via Hadamard on `M_real.updateCol (Fin.castSucc j) (-b_real)`.
      have hcoord_real_and_sq : ∀ j : Fin s,
          (2 : ℝ) ^ s * |(w' j : ℝ)| ≤ (Real.sqrt ((s : ℝ) + 1)) ^ (s + 1) ∧
          4 ^ s * (w' j).natAbs ^ 2 ≤ (s + 1) ^ (s + 1) := by
        intro j
        let k₀ : Fin (s + 1) := Fin.castSucc j
        let A : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ := M_real.updateCol k₀ (-b_real)
        have hA_det : |A.det| = |(w' j : ℝ)| := by
          have hneg : A.det = -(M_real.updateCol k₀ b_real).det := by
            have hsmul := Matrix.det_updateCol_smul M_real k₀ (-1 : ℝ) b_real
            simpa [A, neg_one_smul] using hsmul
          have hε_abs : |(εD : ℝ)| = 1 := by dsimp only [εD]; split_ifs <;> norm_num
          rw [hneg, abs_neg, ← Matrix.cramer_apply, ← hcramer_cast k₀]
          change |(M_int.cramer b_int k₀ : ℝ)| = |(u_int k₀ : ℝ)|
          simp only [u_int, Int.cast_mul, abs_mul, hε_abs, one_mul]
        have hA_01 : ∀ (i : Fin (s + 1)) (k : Fin (s + 1)), k.val < s → A i k = 0 ∨ A i k = 1 := by
          intro i k hk
          by_cases hkk : k = k₀
          · subst hkk
            simp only [A, Matrix.updateCol_self, Pi.neg_apply, b_real, b_int, sepRhsInt]
            cases g.eval (ξ i) <;> simp
          · simp only [A, Matrix.updateCol_ne hkk, M_real, M_int, Matrix.map_apply,
              Matrix.of_apply, ltfRowInt, hk, ↓reduceDIte]
            cases ξ i ⟨k.val, hk⟩ <;> simp
        have hA_last : ∀ i : Fin (s + 1), A i (Fin.last s) = 1 := by
          intro i
          have hne : Fin.last s ≠ k₀ := fun h => by
            have := congrArg Fin.val h
            simp only [Fin.val_last, k₀, Fin.val_castSucc] at this
            have := j.isLt; omega
          simp [A, Matrix.updateCol_ne hne, M_real, M_int, ltfRowInt]
        obtain ⟨h1, h2⟩ := hadamard_det_zeroOne_lastColOne_le A hA_01 hA_last
        rw [hA_det] at h1 h2
        refine ⟨h1, ?_⟩
        have hnat_R : ((4 ^ s * (w' j).natAbs ^ 2 : ℕ) : ℝ) ≤ (((s + 1) ^ (s + 1) : ℕ) : ℝ) := by
          have habs_cast : |(w' j : ℝ)| = ((w' j).natAbs : ℝ) := by
            rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          push_cast at h2 ⊢
          rw [mul_pow, habs_cast] at h2
          calc ((4 : ℝ) ^ s) * ((w' j).natAbs : ℝ) ^ 2
              = ((2 : ℝ) ^ s) ^ 2 * ((w' j).natAbs : ℝ) ^ 2 := by
                  rw [← pow_mul, mul_comm s 2, pow_mul]; norm_num
            _ ≤ ((s : ℝ) + 1) ^ (s + 1) := h2
        exact_mod_cast hnat_R
      have hcoord_nat : ∀ j : Fin s, (w' j).natAbs ≤ murogaCoordBound s := fun j => by
        have hsq := (hcoord_real_and_sq j).2
        have hmul_sq : ((w' j).natAbs * 2 ^ s) * ((w' j).natAbs * 2 ^ s) ≤ (s + 1) ^ (s + 1) := by
          have h4 : (2 ^ s) * (2 ^ s) = 4 ^ s := by
            rw [← sq, ← pow_mul, mul_comm s 2, pow_mul]; norm_num
          calc ((w' j).natAbs * 2 ^ s) * ((w' j).natAbs * 2 ^ s)
              = (2 ^ s * 2 ^ s) * (w' j).natAbs ^ 2 := by ring
            _ = 4 ^ s * (w' j).natAbs ^ 2 := by rw [h4]
            _ ≤ (s + 1) ^ (s + 1) := hsq
        have hle_sqrt : (w' j).natAbs * 2 ^ s ≤ Nat.sqrt ((s + 1) ^ (s + 1)) :=
          Nat.le_sqrt.mpr hmul_sq
        unfold murogaCoordBound
        exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos s)).mpr hle_sqrt
      have hcoord_real : ∀ j : Fin s,
          |(w' j : ℝ)| ≤ (Real.sqrt ((s : ℝ) + 1)) ^ (s + 1) / (2 : ℝ) ^ s := fun j => by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ s), mul_comm]
        exact (hcoord_real_and_sq j).1
      have hsum_le : ∑ j : Fin s, (w' j).natAbs ≤ murogaWeightBound s := by
        calc ∑ j : Fin s, (w' j).natAbs
            ≤ ∑ _j : Fin s, murogaCoordBound s := Finset.sum_le_sum fun j _ => hcoord_nat j
          _ = murogaWeightBound s := by simp [murogaWeightBound]
      exact ⟨w', θ', heval, hcoord_nat, fun j => (hcoord_real_and_sq j).2, hcoord_real, hsum_le⟩

/-- Alias matching the specification name `realLTF_exists_intLTF_muroga`. -/
theorem realLTF_exists_intLTF_muroga {s : ℕ} (g : RealLTF s) :
    ∃ (w' : Fin s → ℤ) (θ' : ℤ),
      (∀ x : Cube s, evalLTF w' θ' x = g.eval x) ∧
      (∀ j : Fin s, (w' j).natAbs ≤ murogaCoordBound s) ∧
      (∑ j : Fin s, (w' j).natAbs ≤ murogaWeightBound s) := by
  obtain ⟨w', θ', hev, hcoord, _, _, hsum⟩ := realLTF_exists_intLTF_hadamard g
  exact ⟨w', θ', hev, hcoord, hsum⟩


/-- Master Bipartite Muroga Upgrade: EVERY completely unrestricted `RealThrOfLTF s X Y` is
functionally identical on ALL of `X × Y` to an integer-top `ThrOfLTF s X Y` with
`T.weightSum ≤ murogaWeightBound s`. -/
theorem realThrOfLTF_to_intTop_muroga {s : ℕ} {X Y : Type*} (C : RealThrOfLTF s X Y) :
    ∃ T : ThrOfLTF s X Y,
      T.gates = C.gates ∧
      T.weightSum ≤ murogaWeightBound s ∧
      ∀ x y, T.eval x y = C.eval x y := by
  obtain ⟨w', θ', hev, _, hsum⟩ := realLTF_exists_intLTF_muroga C.top
  let T : ThrOfLTF s X Y := { gates := C.gates, weights := w', threshold := θ' }
  refine ⟨T, rfl, hsum, fun x y => ?_⟩
  simpa [T, ThrOfLTF.eval, evalLTF, RealThrOfLTF.eval] using hev (fun j => (C.gates j).eval x y)

/-- Universal Bipartite Weight-Sum → Unrestricted `THR_s ∘ THR` Gate Transfer: -/
theorem realThrOfLTF_gates_lower_of_weightSum_lower {s W_min : ℕ} {X Y : Type*}
    (P : X → Y → Prop) (f : X → Y → Bool)
    (hFloor : ∀ T : ThrOfLTF s X Y,
      (∀ x y, P x y → T.eval x y = f x y) → W_min < T.weightSum)
    (C : RealThrOfLTF s X Y)
    (hC : ∀ x y, P x y → C.eval x y = f x y) :
    W_min < murogaWeightBound s := by
  obtain ⟨T, _, hsum, hev⟩ := realThrOfLTF_to_intTop_muroga C
  have hlt : W_min < T.weightSum := hFloor T fun x y hxy => (hev x y).trans (hC x y hxy)
  exact lt_of_lt_of_le hlt hsum


theorem weierstrass_cubic_not_isSquare {p : ℕ} [Fact p.Prime] (a_c b_c : ZMod p) :
    let f : (ZMod p)[X] := Polynomial.X ^ 3 + Polynomial.C a_c * Polynomial.X + Polynomial.C b_c
    f.Monic ∧ f.natDegree = 3 ∧ ¬ IsSquare f := by
  intro f
  have hlow_lt : (Polynomial.C a_c * Polynomial.X + Polynomial.C b_c : (ZMod p)[X]).natDegree <
      (Polynomial.X ^ 3 : (ZMod p)[X]).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    have h1 : (Polynomial.C a_c * Polynomial.X : (ZMod p)[X]).natDegree ≤ 1 := by
      exact (Polynomial.natDegree_mul_le).trans (by simp [Polynomial.natDegree_C, Polynomial.natDegree_X])
    have h2 : (Polynomial.C b_c : (ZMod p)[X]).natDegree ≤ 0 := by simp [Polynomial.natDegree_C]
    exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (by omega)
  have hf_eq : f = Polynomial.X ^ 3 + (Polynomial.C a_c * Polynomial.X + Polynomial.C b_c) := by
    dsimp only [f]; ring
  have hdeg : f.natDegree = 3 := by
    rw [hf_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlow_lt, Polynomial.natDegree_X_pow]
  have hmon : f.Monic := by
    rw [hf_eq, Polynomial.Monic,
      Polynomial.leadingCoeff_add_of_degree_lt' (Polynomial.degree_lt_degree hlow_lt),
      (Polynomial.monic_X_pow 3).leadingCoeff]
  refine ⟨hmon, hdeg, ?_⟩
  rintro ⟨g, hg⟩
  have hg_ne : g ≠ 0 := fun h0 => by rw [h0, mul_zero] at hg; exact hmon.ne_zero hg
  have hd := congrArg Polynomial.natDegree hg
  rw [hdeg, Polynomial.natDegree_mul hg_ne hg_ne] at hd
  omega


theorem weighted_partial_thrOfLTF_weightSum_floor_uncond {s : ℕ} {X Y : Type*}
    [Fintype X] [Fintype Y] [Nonempty Y]
    (C : ThrOfLTF s X Y) {M : Matrix X Y ℝ} {B : ℝ}
    (hB : HasOpNormLe M B)
    (hagree : ∀ x y, 0 ≤ M x y * (boolSign (C.eval x y) : ℝ))
    (hmass_gt : B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) <
      ∑ x : X, ∑ y : Y, |M x y|) :
    ∑ x : X, ∑ y : Y, |M x y| ≤
      (C.weightSum : ℝ) * (stairConst (Fintype.card Y) + 1) * B *
        Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
  have hrect := rect_sum_abs_le_of_hasOpNormLe hB Finset.univ Finset.univ
  simp only [Finset.card_univ] at hrect
  have htrue : ∃ x₁ y₁, C.eval x₁ y₁ = true := by
    by_contra h
    push Not at h
    have hall : ∀ x y, C.eval x y = false := fun x y => Bool.eq_false_iff.mpr (h x y)
    have hnn : ∀ x y, 0 ≤ M x y := fun x y => by
      have := hagree x y; rw [hall x y] at this; simpa [boolSign] using this
    have heq : ∑ x : X, ∑ y : Y, |M x y| = ∑ x : X, ∑ y : Y, M x y :=
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => abs_of_nonneg (hnn x y)
    linarith [le_abs_self (∑ x : X, ∑ y : Y, M x y)]
  have hfalse : ∃ x₀ y₀, C.eval x₀ y₀ = false := by
    by_contra h
    push Not at h
    have hall : ∀ x y, C.eval x y = true := fun x y => by
      cases hc : C.eval x y with
      | true => rfl
      | false => exact absurd hc (h x y)
    have hnp : ∀ x y, M x y ≤ 0 := fun x y => by
      have := hagree x y; rw [hall x y] at this; simp only [boolSign, ↓reduceIte, Int.cast_neg,
        Int.cast_one] at this; linarith
    have heq : ∑ x : X, ∑ y : Y, |M x y| = -(∑ x : X, ∑ y : Y, M x y) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun y _ => abs_of_nonpos (hnp x y)
    linarith [neg_le_abs (∑ x : X, ∑ y : Y, M x y)]
  exact weighted_partial_thrOfLTF_weightSum_floor C hB hagree htrue hfalse


end P521Sweep
