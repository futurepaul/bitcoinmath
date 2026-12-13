module

public import RhoFloor.CommunicationFloor
public import RhoFloor.PTFFloor
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Sequences
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Topology.Algebra.Monoid

/-!
# Forster's Sign-Rank Theorem, Margin Complexity, Unbounded-Error `UPP` Communication & Exponential `MAJ ∘ LTF` Lower Bounds on Bitcoin `secp256k1`

1. **Part 1 — Spectral Operator Norm, Margin Complexity & Direct Exponential `MAJ ∘ LTF` Lower Bounds:**
   * Defines elementary spectral operator norm bounds `HasOpNormLe M B`, sign realizations
     `SignRealizes`, margin realizations `MarginRealizes`, and `signRank`.
   * Proves the Forster–Linial–Shraibman Margin Theorem (`margin_le_opNorm_div_sqrt`):
     `γ * √(|X| · |Y|) ≤ B`.
   * Proves the exact 4-quadrant dyadic staircase discrepancy inequality (`separableLTF_corr_le`):
     every arbitrary unbounded-weight separable threshold gate `decide (θ ≤ a x + b y)` correlates
     with any `B`-spectral-norm matrix `M` by at most `(k + 1) · B · √(|X| · |Y|)` (`|X| ≤ 2 ^ k`),
     yielding unconditional exponential `THR_W ∘ LTF` and `MAJ_s ∘ LTF` lower bounds.
2. **Part 2 — Forster's (2002) Exact Sign-Rank Theorem (`forster_signRank_lower_bound`):**
   * Proves Barthe/Forster radial balancing on strictly balanced vector configurations via compactness
     on PSD trace-1 matrices, an elementary flag eigenvalue-ratio bound, and rank-one perturbations
     with Sylvester's determinant lemma (`det_one_add_smul_vecMulVec`).
   * Removes ALL general-position hypotheses by strong induction on dimension (`forster_isotropic_subset`),
     obtaining an isotropic subset `S ⊆ X` of dimension `1 ≤ k ≤ d` with `k · |X| ≤ d · |S|`.
   * Deduces Forster's exact sign-rank bound: `√(|X| · |Y|) ≤ d · B` for every `SignRealizes d M u v`.
3. **Part 3 — Paturi–Simon Unbounded-Error `UPP` Communication & Hadamard / `IP_n` Floors:**
   * Formalizes private-coin unbounded-error protocols (`UPPProtocol X Y`) requiring ONLY
     `1 / 2 < Pr[output = f x y]` strictly for every input pair `(x, y)` (zero advantage gap).
   * Proves Paturi–Simon (`upp_signRealizes_two_pow_depth`, `upp_signRank_le`,
     `upp_ge_log_signRank`, `upp_ge_log_signRank_sub_one`): `signRank ≤ leafCount ≤ 2 ^ depth`.
   * Instantiates on Walsh–Hadamard `InnerProduct n`: `2 ^ (n / 2) ≤ signRank`, `n ≤ 2 * depth`,
     and `(2 : ℝ) ^ (n / 2) / (n + 1) ≤ W` for every `THR_W ∘ LTF` (`MAJ_s ∘ LTF`).
4. **Part 4 — Concrete Bitcoin `secp256k1` Sign-Rank, `UPP` & Exponential `MAJ ∘ LTF` Floors:**
   * Bridges onto Bitcoin's concrete `secp256k1` split-key inner product on `CommunicationFloor.ShortKeys`
     (both `(x • G, y • G)` and `(x • G, r)`, plus concrete `PTFFloor.evalLTF` gates on compressed
     public-key encodings):
     - `secp256k1_split_innerProd_signRank_ge_2pow127` (`2 ^ 127 < signRank`)
     - `secp256k1_split_innerProd_upp_ge_128` (`128 ≤ P.depth`)
     - `secp256k1_split_innerProd_maj_ltf_gt_2pow119` (`2 ^ 119 < s`)
-/

@[expose] public section

namespace RhoFloor.ForsterSignRankFloor

open RhoFloor.CommunicationFloor
open RhoFloor.FormulaHittingFloor
open RhoFloor.PTFFloor
open RhoFloor.GoldreichLevin
open RhoFloor.CircuitDefs
open RhoFloor.AC0Floor
open RhoFloor.AC0ECBridge
open RhoFloor.Secp256k1
open scoped Matrix BigOperators

/-! ## Part 1: Spectral Operator Norm, Margin Complexity & Exponential `MAJ ∘ LTF` Lower Bounds -/

/-- A real matrix whose every entry lies in `{-1, +1}`. -/
def IsSignMatrix {X Y : Type*} (M : Matrix X Y ℝ) : Prop :=
  ∀ x y, M x y = 1 ∨ M x y = -1

theorem IsSignMatrix.sq_eq_one {X Y : Type*} {M : Matrix X Y ℝ} (hM : IsSignMatrix M)
    (x : X) (y : Y) : M x y ^ 2 = 1 := by
  rcases hM x y with h | h <;> simp [h]

theorem IsSignMatrix.abs_eq_one {X Y : Type*} {M : Matrix X Y ℝ} (hM : IsSignMatrix M)
    (x : X) (y : Y) : |M x y| = 1 := by
  rcases hM x y with h | h <;> simp [h]

/-- The real `±1` matrix associated with a Boolean function `f : X → Y → Bool`. -/
def boolSignMatrix {X Y : Type*} (f : X → Y → Bool) : Matrix X Y ℝ :=
  Matrix.of fun x y => (boolSign (f x y) : ℝ)

theorem isSignMatrix_boolSignMatrix {X Y : Type*} (f : X → Y → Bool) :
    IsSignMatrix (boolSignMatrix f) := by
  intro x y
  unfold boolSignMatrix boolSign
  cases h : f x y <;> simp [h]

/-- Elementary spectral operator-norm upper bound `‖M‖_{2 → 2} ≤ B` with `0 ≤ B`. -/
def HasOpNormLe {X Y : Type*} [Fintype X] [Fintype Y] (M : Matrix X Y ℝ) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ v : Y → ℝ, ∑ x : X, (∑ y : Y, M x y * v y) ^ 2 ≤ B ^ 2 * ∑ y : Y, v y ^ 2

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

/-- A `d`-dimensional real sign-realizing arrangement for `M`. -/
def SignRealizes {X Y : Type*} (d : ℕ) (M : Matrix X Y ℝ)
    (u : X → Fin d → ℝ) (v : Y → Fin d → ℝ) : Prop :=
  ∀ x y, 0 < M x y * (∑ i : Fin d, u x i * v y i)

/-- A `d`-dimensional unit-bounded margin-`γ` realization for `M`. -/
def MarginRealizes {X Y : Type*} (d : ℕ) (M : Matrix X Y ℝ)
    (u : X → Fin d → ℝ) (v : Y → Fin d → ℝ) (γ : ℝ) : Prop :=
  (∀ x, ∑ i : Fin d, u x i ^ 2 ≤ 1) ∧
  (∀ y, ∑ i : Fin d, v y i ^ 2 ≤ 1) ∧
  ∀ x y, γ ≤ M x y * (∑ i : Fin d, u x i * v y i)

/-- The sign-rank of a real matrix `M`: minimal dimension `d` admitting a `SignRealizes` embedding. -/
noncomputable def signRank {X Y : Type*} (M : Matrix X Y ℝ) : ℕ :=
  sInf {d : ℕ | ∃ (u : X → Fin d → ℝ) (v : Y → Fin d → ℝ), SignRealizes d M u v}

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

/-- An arbitrary unbounded-weight separable linear threshold gate on `X × Y`:
outputs `true` iff `θ ≤ a x + b y` for completely arbitrary real functions `a : X → ℝ`, `b : Y → ℝ`. -/
structure SeparableLTF (X Y : Type*) where
  a : X → ℝ
  b : Y → ℝ
  θ : ℝ

namespace SeparableLTF

noncomputable def eval {X Y : Type*} (g : SeparableLTF X Y) (x : X) (y : Y) : Bool :=
  letI := Classical.propDecidable
  decide (g.θ ≤ g.a x + g.b y)

def comap {X Y X' Y' : Type*} (g : SeparableLTF X Y) (fX : X' → X) (fY : Y' → Y) :
    SeparableLTF X' Y' where
  a := g.a ∘ fX
  b := g.b ∘ fY
  θ := g.θ

@[simp] theorem eval_comap {X Y X' Y' : Type*} (g : SeparableLTF X Y)
    (fX : X' → X) (fY : Y' → Y) (x' : X') (y' : Y') :
    (g.comap fX fY).eval x' y' = g.eval (fX x') (fY y') := rfl

/-- Embed any concrete Boolean `PTFFloor.evalLTF w θ` on `Fin (n + m) → Bool` as a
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

/-- A depth-2 `THR_W ∘ LTF` circuit: an integer-weighted threshold of `s` arbitrary unbounded-weight
separable `LTF` gates. -/
structure ThrOfLTF (s : ℕ) (X Y : Type*) where
  gates : Fin s → SeparableLTF X Y
  weights : Fin s → ℤ
  threshold : ℤ

namespace ThrOfLTF

noncomputable def eval {s : ℕ} {X Y : Type*} (C : ThrOfLTF s X Y) (x : X) (y : Y) : Bool :=
  decide (C.threshold ≤ ∑ i : Fin s, if (C.gates i).eval x y then C.weights i else 0)

def weightSum {s : ℕ} {X Y : Type*} (C : ThrOfLTF s X Y) : ℕ :=
  ∑ i : Fin s, (C.weights i).natAbs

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

/-- A depth-2 `MAJ_s ∘ LTF` circuit: unit-weight threshold (`weightSum = s`) of `s` arbitrary
unbounded-weight separable `LTF` gates. -/
structure MajOfLTF (s : ℕ) (X Y : Type*) where
  gates : Fin s → SeparableLTF X Y
  threshold : ℤ

namespace MajOfLTF

noncomputable def eval {s : ℕ} {X Y : Type*} (C : MajOfLTF s X Y) (x : X) (y : Y) : Bool :=
  decide (C.threshold ≤ ∑ i : Fin s, if (C.gates i).eval x y then (1 : ℤ) else 0)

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

/-- Private-coin unbounded-error two-party communication protocol tree.
At each internal node, Alice or Bob transmits a single bit drawn from an input-dependent Bernoulli
distribution; each leaf outputs `true` with probability `r ∈ [0, 1]` (subsuming deterministic
`Bool` leaves at `r = 0` or `r = 1`). -/
inductive UPPProtocol (X Y : Type*) where
  | leaf (r : ℝ) (hr : 0 ≤ r ∧ r ≤ 1) : UPPProtocol X Y
  | alice (p : X → ℝ) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1)
      (L R : UPPProtocol X Y) : UPPProtocol X Y
  | bob (q : Y → ℝ) (hq : ∀ y, 0 ≤ q y ∧ q y ≤ 1)
      (L R : UPPProtocol X Y) : UPPProtocol X Y

namespace UPPProtocol

variable {X Y X' Y' : Type*}

/-- Probability that the protocol outputs `true` on input pair `(x, y)`. -/
def acceptProb : UPPProtocol X Y → X → Y → ℝ
  | .leaf r _, _, _ => r
  | .alice p _ L R, x, y => p x * L.acceptProb x y + (1 - p x) * R.acceptProb x y
  | .bob q _ L R, x, y => q y * L.acceptProb x y + (1 - q y) * R.acceptProb x y

/-- Probability that the protocol agrees with `f x y`. -/
def successProb (P : UPPProtocol X Y) (f : X → Y → Bool) (x : X) (y : Y) : ℝ :=
  if f x y then P.acceptProb x y else 1 - P.acceptProb x y

/-- Unbounded-error computation (`UPP`): strictly better than `1 / 2` on EVERY input pair `(x, y)`
with NO uniform gap `ε` required. -/
def Computes (P : UPPProtocol X Y) (f : X → Y → Bool) : Prop :=
  ∀ x y, (1 / 2 : ℝ) < P.successProb f x y

def depth : UPPProtocol X Y → ℕ
  | .leaf _ _ => 0
  | .alice _ _ L R | .bob _ _ L R => max L.depth R.depth + 1

def leafCount : UPPProtocol X Y → ℕ
  | .leaf _ _ => 1
  | .alice _ _ L R | .bob _ _ L R => L.leafCount + R.leafCount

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

/-- Embed any deterministic `CommunicationFloor.CommProtocol X Y Bool` into `UPPProtocol X Y`. -/
def ofCommProtocol : CommProtocol X Y Bool → UPPProtocol X Y
  | .leaf b => .leaf (if b then 1 else 0) (by cases b <;> norm_num)
  | .alice t L R => .alice (fun x => if t x then 1 else 0)
      (fun x => by cases t x <;> norm_num) (ofCommProtocol L) (ofCommProtocol R)
  | .bob t L R => .bob (fun y => if t y then 1 else 0)
      (fun y => by cases t y <;> norm_num) (ofCommProtocol L) (ofCommProtocol R)

@[simp] theorem depth_ofCommProtocol (P : CommProtocol X Y Bool) :
    (ofCommProtocol P).depth = P.depth := by
  induction P <;> simp [ofCommProtocol, depth, CommProtocol.depth, *]

@[simp] theorem acceptProb_ofCommProtocol (P : CommProtocol X Y Bool) (x : X) (y : Y) :
    (ofCommProtocol P).acceptProb x y = if P.eval x y then 1 else 0 := by
  induction P with
  | leaf b => rfl
  | alice t L R hL hR => cases ht : t x <;> simp [ofCommProtocol, acceptProb, CommProtocol.eval, ht, hL, hR]
  | bob t L R hL hR => cases ht : t y <;> simp [ofCommProtocol, acceptProb, CommProtocol.eval, ht, hL, hR]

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

/-! ### Walsh–Hadamard / Binary Inner Product `IP_n` Exact Floors -/

/-- The `2^n × 2^n` Walsh–Hadamard sign matrix `(-1)^{⟨x, y⟩ mod 2}`. -/
def ipMatrix (n : ℕ) : Matrix (Cube n) (Cube n) ℝ :=
  boolSignMatrix (innerProdMod2 (m := n))

theorem ipMatrix_isSignMatrix (n : ℕ) : IsSignMatrix (ipMatrix n) :=
  isSignMatrix_boolSignMatrix _

/-- Exact spectral operator norm of the `2^n × 2^n` Walsh–Hadamard matrix: `‖H_n‖ ≤ √(2^n)`. -/
theorem ipMatrix_hasOpNormLe (n : ℕ) : HasOpNormLe (ipMatrix n) (Real.sqrt ((2 : ℝ) ^ n)) := by
  classical
  refine hasOpNormLe_of_transpose_mul (ipMatrix n) ((2 : ℝ) ^ n) (by positivity) fun y₁ y₂ => ?_
  have hterm : ∀ x : Cube n, ipMatrix n x y₁ * ipMatrix n x y₂ =
      ((walshChar y₁ x * walshChar y₂ x : ℤ) : ℝ) := fun x => by
    simp only [ipMatrix, boolSignMatrix, Matrix.of_apply, ← walshChar_eq_boolSign,
      walshChar_comm, Int.cast_mul]
  simp_rw [hterm]
  rw [← Int.cast_sum, walshChar_orthogonality y₁ y₂]
  split_ifs <;> simp

/-- **Margin Complexity of `IP_n`:** every unit-bounded margin-`γ` arrangement of `IP_n` satisfies
`γ · √(2^n) ≤ 1`. -/
theorem ip_margin_le {n d : ℕ} {u v : Cube n → Fin d → ℝ} {γ : ℝ}
    (hM : MarginRealizes d (ipMatrix n) u v γ) :
    γ * Real.sqrt ((2 : ℝ) ^ n) ≤ 1 := by
  have h := margin_le_opNorm_div_sqrt (ipMatrix_hasOpNormLe n) hM
  have hcard : (Fintype.card (Cube n) : ℝ) = (2 : ℝ) ^ n := by simp [Cube]
  rw [hcard, Real.sqrt_mul_self (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)] at h
  have hpos : (0 : ℝ) < Real.sqrt ((2 : ℝ) ^ n) := Real.sqrt_pos.mpr (by positivity)
  have hrewrite : (γ * Real.sqrt ((2 : ℝ) ^ n)) * Real.sqrt ((2 : ℝ) ^ n) ≤
      1 * Real.sqrt ((2 : ℝ) ^ n) := by
    rw [mul_assoc, Real.mul_self_sqrt (by positivity), one_mul]
    exact h
  exact le_of_mul_le_mul_right hrewrite hpos

/-- **Forster's Sign-Rank Floor on `IP_n` (squared form):** `2 ^ n ≤ d ^ 2`. -/
theorem ip_signRank_sq_ge {n d : ℕ} {u v : Cube n → Fin d → ℝ}
    (hR : SignRealizes d (ipMatrix n) u v) :
    2 ^ n ≤ d ^ 2 := by
  have h := forster_signRank_lower_bound (ipMatrix_isSignMatrix n) (ipMatrix_hasOpNormLe n) hR
  have hcard : (Fintype.card (Cube n) : ℝ) = (2 : ℝ) ^ n := by simp [Cube]
  rw [hcard, Real.sqrt_mul_self (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)] at h
  have hsq : ((2 : ℝ) ^ n) ^ 2 ≤ ((d : ℝ) * Real.sqrt ((2 : ℝ) ^ n)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, Real.sq_sqrt (by positivity), sq ((2 : ℝ) ^ n)] at hsq
  have hreal : (2 : ℝ) ^ n ≤ (d : ℝ) ^ 2 := le_of_mul_le_mul_right hsq (by positivity)
  exact_mod_cast hreal

/-- **Forster's Sign-Rank Floor on `IP_n`:** `2 ^ (n / 2) ≤ signRank (ipMatrix n)` and
`√(2^n) ≤ signRank (ipMatrix n)`. -/
theorem ip_signRank_ge (n : ℕ) :
    2 ^ (n / 2) ≤ signRank (ipMatrix n) ∧
    Real.sqrt ((2 : ℝ) ^ n) ≤ (signRank (ipMatrix n) : ℝ) := by
  obtain ⟨u, v, hR⟩ := signRank_exists_realization (ipMatrix_isSignMatrix n)
  have hsq : 2 ^ n ≤ (signRank (ipMatrix n)) ^ 2 := ip_signRank_sq_ge hR
  have hnat : 2 ^ (n / 2) ≤ signRank (ipMatrix n) := by
    have hpow : (2 ^ (n / 2)) ^ 2 ≤ (signRank (ipMatrix n)) ^ 2 := by
      rw [← pow_mul, mul_comm (n / 2) 2]
      exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)).trans hsq
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hpow
  have hreal : Real.sqrt ((2 : ℝ) ^ n) ≤ (signRank (ipMatrix n) : ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, ?_⟩
    exact_mod_cast hsq
  exact ⟨hnat, hreal⟩

/-- **Forster + Paturi–Simon Unbounded-Error `UPP` Floor on `IP_n`:**
Every unbounded-error protocol computing `IP_n` requires `n ≤ 2 * P.depth` (`depth ≥ ⌈n / 2⌉`). -/
theorem ip_upp_comm_ge {n : ℕ} (P : UPPProtocol (Cube n) (Cube n))
    (hP : P.Computes (innerProdMod2 (m := n))) :
    n ≤ 2 * P.depth := by
  obtain ⟨u, v, hR⟩ := upp_signRealizes P _ hP
  have hsq : 2 ^ n ≤ P.leafCount ^ 2 := ip_signRank_sq_ge hR
  have hpow : 2 ^ n ≤ 2 ^ (2 * P.depth) := by
    calc 2 ^ n ≤ P.leafCount ^ 2 := hsq
      _ ≤ (2 ^ P.depth) ^ 2 := Nat.pow_le_pow_left P.leafCount_le_two_pow_depth 2
      _ = 2 ^ (2 * P.depth) := by rw [← pow_mul, mul_comm]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow

/-- Sum of all entries of the Walsh–Hadamard matrix `H_n` is `2^n`. -/
private theorem sum_ipMatrix_eq (n : ℕ) :
    (∑ x : Cube n, ∑ y : Cube n, (boolSign (innerProdMod2 x y) : ℝ)) = (2 : ℝ) ^ n := by
  have h1 : ∀ x : Cube n, (∑ y : Cube n, (boolSign (innerProdMod2 x y) : ℝ)) =
      if x = fun _ => false then (2 : ℝ) ^ n else 0 := fun x => by
    have hterm : ∀ y : Cube n, (boolSign (innerProdMod2 x y) : ℝ) = (walshChar x y : ℝ) := fun y => by
      rw [walshChar_eq_boolSign]
    simp_rw [hterm]
    rw [← Int.cast_sum, sum_walshChar]
    split_ifs <;> simp
  simp_rw [h1]
  simp

/-- **Exact `THR_W ∘ LTF` Inequality on `IP_n`:**
For `n ≥ 1`, every `C : ThrOfLTF s (Cube n) (Cube n)` computing `innerProdMod2` satisfies
`2 ^ n + 1 ≤ C.weightSum * ((n + 1) * √(2^n) + 1)`. -/
theorem ip_thr_ltf_exact_ineq {s n : ℕ} (hn : 1 ≤ n)
    (C : ThrOfLTF s (Cube n) (Cube n))
    (hC : ∀ x y, C.eval x y = innerProdMod2 x y) :
    (2 : ℝ) ^ n + 1 ≤ (C.weightSum : ℝ) * (((n : ℝ) + 1) * Real.sqrt ((2 : ℝ) ^ n) + 1) := by
  have htrue : ∃ x₁ y₁ : Cube n, innerProdMod2 x₁ y₁ = true := by
    let e₀ : Cube n := basisVec ⟨0, by omega⟩
    refine ⟨e₀, e₀, ?_⟩
    have hfilt : (Finset.univ.filter fun i : Fin n => (e₀ i && e₀ i) = true) = {⟨0, by omega⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        e₀, basisVec, Bool.and_self, decide_eq_true_eq]
    unfold innerProdMod2
    rw [hfilt, Finset.card_singleton]
    rfl
  have hfalse : ∃ x₀ y₀ : Cube n, innerProdMod2 x₀ y₀ = false :=
    ⟨fun _ => false, fun _ => false, by simp [innerProdMod2]⟩
  have hcard : Fintype.card (Cube n) = 2 ^ n := by simp [Cube]
  have h := thrOfLTF_weightSum_lower C (innerProdMod2 (m := n)) (Real.sqrt ((2 : ℝ) ^ n))
    (ipMatrix_hasOpNormLe n) (by rw [hcard]) hC htrue hfalse
  rw [hcard, sum_ipMatrix_eq n, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)] at h
  push_cast at h
  rw [Real.sqrt_mul_self (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)] at h
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hdiv : ((2 : ℝ) ^ n + 1) * (2 : ℝ) ^ n ≤
      ((C.weightSum : ℝ) * (((n : ℝ) + 1) * Real.sqrt ((2 : ℝ) ^ n) + 1)) * (2 : ℝ) ^ n := by
    linarith
  exact le_of_mul_le_mul_right hdiv hpos

/-- **Unconditional Exponential `THR_W ∘ LTF` Lower Bound on `IP_n`:**
For every `n ≥ 1`, every `C : ThrOfLTF s (Cube n) (Cube n)` computing `IP_n` has
`2 ^ (n / 2) / (n + 1) ≤ C.weightSum` (equivalently `2 ^ (n / 2) ≤ C.weightSum * (n + 1)` in `ℕ`). -/
theorem ip_thr_ltf_exp_lower {s n : ℕ} (hn : 1 ≤ n)
    (C : ThrOfLTF s (Cube n) (Cube n))
    (hC : ∀ x y, C.eval x y = innerProdMod2 x y) :
    2 ^ (n / 2) ≤ C.weightSum * (n + 1) ∧
    (2 : ℝ) ^ (n / 2) / ((n : ℝ) + 1) ≤ (C.weightSum : ℝ) := by
  have hineq := ip_thr_ltf_exact_ineq hn C hC
  have hnat : 2 ^ (n / 2) ≤ C.weightSum * (n + 1) := by
    by_contra hlt
    have hle : C.weightSum * (n + 1) + 1 ≤ 2 ^ (n / 2) := by omega
    have hW_le : C.weightSum + 1 ≤ 2 ^ (n / 2) := by
      have : C.weightSum ≤ C.weightSum * (n + 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hle_R : (C.weightSum : ℝ) * ((n : ℝ) + 1) ≤ (2 : ℝ) ^ (n / 2) - 1 := by
      have : ((C.weightSum * (n + 1) + 1 : ℕ) : ℝ) ≤ ((2 ^ (n / 2) : ℕ) : ℝ) := by
        exact_mod_cast hle
      push_cast at this
      linarith
    have hW_R : (C.weightSum : ℝ) ≤ (2 : ℝ) ^ (n / 2) - 1 := by
      have : ((C.weightSum + 1 : ℕ) : ℝ) ≤ ((2 ^ (n / 2) : ℕ) : ℝ) := by
        exact_mod_cast hW_le
      push_cast at this
      linarith
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have hm_half : 2 * m / 2 = m := by omega
      rw [hm_half] at hle_R hW_R
      have hsqrt : Real.sqrt ((2 : ℝ) ^ (2 * m)) = (2 : ℝ) ^ m := by
        rw [pow_mul', Real.sqrt_sq (by positivity)]
      rw [hsqrt] at hineq
      have hpow2 : (2 : ℝ) ^ (2 * m) = ((2 : ℝ) ^ m) ^ 2 := by rw [pow_mul']
      have hbound : (C.weightSum : ℝ) * (((2 * m : ℕ) : ℝ) + 1) * (2 : ℝ) ^ m + (C.weightSum : ℝ) ≤
          ((2 : ℝ) ^ m - 1) * (2 : ℝ) ^ m + ((2 : ℝ) ^ m - 1) :=
        add_le_add (mul_le_mul_of_nonneg_right hle_R (by positivity)) hW_R
      nlinarith
    · have hm_half : (2 * m + 1) / 2 = m := by omega
      rw [hm_half] at hle_R hW_R
      have hsqrt_le : Real.sqrt ((2 : ℝ) ^ (2 * m + 1)) ≤ 2 * (2 : ℝ) ^ m := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        rw [pow_succ, pow_mul']
        nlinarith [show (0 : ℝ) ≤ ((2 : ℝ) ^ m) ^ 2 by positivity]
      have hpow2 : (2 : ℝ) ^ (2 * m + 1) = 2 * ((2 : ℝ) ^ m) ^ 2 := by rw [pow_succ, pow_mul']; ring
      have h1 : (C.weightSum : ℝ) * (((2 * m + 1 : ℕ) : ℝ) + 1) * Real.sqrt ((2 : ℝ) ^ (2 * m + 1)) ≤
          ((2 : ℝ) ^ m - 1) * (2 * (2 : ℝ) ^ m) := by
        have hnn : 0 ≤ (C.weightSum : ℝ) * (((2 * m + 1 : ℕ) : ℝ) + 1) := by positivity
        calc (C.weightSum : ℝ) * (((2 * m + 1 : ℕ) : ℝ) + 1) * Real.sqrt ((2 : ℝ) ^ (2 * m + 1))
            ≤ (C.weightSum : ℝ) * (((2 * m + 1 : ℕ) : ℝ) + 1) * (2 * (2 : ℝ) ^ m) :=
              mul_le_mul_of_nonneg_left hsqrt_le hnn
          _ ≤ ((2 : ℝ) ^ m - 1) * (2 * (2 : ℝ) ^ m) :=
              mul_le_mul_of_nonneg_right hle_R (by positivity)
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      nlinarith
  refine ⟨hnat, ?_⟩
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  exact_mod_cast hnat

/-- **Unconditional Exponential `MAJ_s ∘ LTF` Lower Bound on `IP_n`:**
Every depth-2 `MAJ_s ∘ LTF` circuit (arbitrary unbounded-weight bottom `LTF` gates!) computing
`IP_n` (`n ≥ 1`) requires `2 ^ (n / 2) / (n + 1) ≤ s`. -/
theorem ip_maj_ltf_exp_lower {s n : ℕ} (hn : 1 ≤ n)
    (C : MajOfLTF s (Cube n) (Cube n))
    (hC : ∀ x y, C.eval x y = innerProdMod2 x y) :
    2 ^ (n / 2) ≤ s * (n + 1) ∧ (2 : ℝ) ^ (n / 2) / ((n : ℝ) + 1) ≤ (s : ℝ) := by
  simpa using ip_thr_ltf_exp_lower hn C.toThrOfLTF hC

/-! ## Part 4: Concrete Bitcoin `secp256k1` Sign-Rank, `UPP` & Exponential `MAJ ∘ LTF` Floors -/

/-- Split-key `secp256k1` inner product on pairs of 255-bit public keys `(x • G, y • G)`:
computes `⟨x, y⟩ mod 2` directly from the elliptic-curve points `P, Q : ShortKeys`. -/
noncomputable def secpSplitInnerProd (P Q : ShortKeys) : Bool :=
  innerProdMod2 (encodeNat 255 (secpDlog P.val)) (encodeNat 255 (secpDlog Q.val))

@[simp] theorem secpSplitInnerProd_shortKeyEquiv (x y : Cube 255) :
    secpSplitInnerProd (shortKeyEquiv x) (shortKeyEquiv y) = innerProdMod2 x y := by
  unfold secpSplitInnerProd
  exact congrArg₂ innerProdMod2 (shortKeyEquiv.symm_apply_apply x) (shortKeyEquiv.symm_apply_apply y)

/-- The `2^255 × 2^255` sign matrix of Bitcoin's split-key `secp256k1` inner product `(x • G, y • G)`. -/
noncomputable def secpSplitInnerProdMatrix : Matrix ShortKeys ShortKeys ℝ :=
  boolSignMatrix secpSplitInnerProd

/-- The `2^255 × 2^255` sign matrix of `CommunicationFloor.splitKeyInnerProd` `(x • G, r)`. -/
noncomputable def secpSplitKeyInnerProdMatrix : Matrix ShortKeys (Cube 255) ℝ :=
  boolSignMatrix splitKeyInnerProd

private theorem secpSplitInnerProdMatrix_submatrix :
    secpSplitInnerProdMatrix.submatrix shortKeyEquiv shortKeyEquiv = ipMatrix 255 := by
  ext x y
  simp [secpSplitInnerProdMatrix, ipMatrix, boolSignMatrix, secpSplitInnerProd_shortKeyEquiv]

private theorem secpSplitKeyInnerProdMatrix_submatrix :
    secpSplitKeyInnerProdMatrix.submatrix shortKeyEquiv (Equiv.refl _) = ipMatrix 255 := by
  ext x y
  simp [secpSplitKeyInnerProdMatrix, ipMatrix, boolSignMatrix, splitKeyInnerProd_shortKeyEquiv]

/-- **Bitcoin `secp256k1` Sign-Rank Floor (`2^127 < signRank`):**
Every real sign-realizing embedding of Bitcoin's split-key `secp256k1` inner product on
`ShortKeys × ShortKeys` requires dimension strictly greater than `2^127` (hence `≥ 2^127`). -/
theorem secp256k1_split_innerProd_signRank_ge_2pow127 :
    2 ^ 127 < signRank secpSplitInnerProdMatrix ∧
    ∀ (d : ℕ) (u v : ShortKeys → Fin d → ℝ),
      SignRealizes d secpSplitInnerProdMatrix u v → 2 ^ 127 < d := by
  have hreal : ∀ (d : ℕ) (u v : ShortKeys → Fin d → ℝ),
      SignRealizes d secpSplitInnerProdMatrix u v → 2 ^ 127 < d := by
    intro d u v hR
    have hR' : SignRealizes d (ipMatrix 255) (u ∘ shortKeyEquiv) (v ∘ shortKeyEquiv) := by
      rw [← secpSplitInnerProdMatrix_submatrix]
      exact (signRealizes_submatrix_equiv shortKeyEquiv shortKeyEquiv).mpr hR
    have hsq : 2 ^ 255 ≤ d ^ 2 := ip_signRank_sq_ge hR'
    have hlt : (2 ^ 127) ^ 2 < d ^ 2 := by
      have h254 : (2 ^ 127) ^ 2 < 2 ^ 255 := by
        rw [← pow_mul]
        exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 127 * 2 < 255)
      exact lt_of_lt_of_le h254 hsq
    exact (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp hlt
  obtain ⟨u, v, hR⟩ := signRank_exists_realization (isSignMatrix_boolSignMatrix secpSplitInnerProd)
  exact ⟨hreal _ u v hR, hreal⟩

/-- Matching Bitcoin `secp256k1` sign-rank floor on `CommunicationFloor.splitKeyInnerProd` `(x • G, r)`. -/
theorem secp256k1_splitKeyInnerProd_signRank_ge_2pow127 :
    2 ^ 127 < signRank secpSplitKeyInnerProdMatrix := by
  have heq : signRank secpSplitKeyInnerProdMatrix = signRank (ipMatrix 255) := by
    rw [← secpSplitKeyInnerProdMatrix_submatrix, signRank_submatrix_equiv]
  have heq2 : signRank secpSplitInnerProdMatrix = signRank (ipMatrix 255) := by
    rw [← secpSplitInnerProdMatrix_submatrix, signRank_submatrix_equiv]
  rw [heq, ← heq2]
  exact secp256k1_split_innerProd_signRank_ge_2pow127.1

/-- **Bitcoin `secp256k1` Unbounded-Error `UPP` Communication Floor (`128 ≤ depth`):**
Every unbounded-error two-party protocol computing Bitcoin's split-key `secp256k1` inner product
on `(x • G, y • G)` (even with accuracy `1/2 + 2⁻^{10^9}`!) requires at least `128` bits of
communication. -/
theorem secp256k1_split_innerProd_upp_ge_128 (P : UPPProtocol ShortKeys ShortKeys)
    (hP : P.Computes secpSplitInnerProd) :
    128 ≤ P.depth := by
  let Q : UPPProtocol (Cube 255) (Cube 255) := P.comap shortKeyEquiv shortKeyEquiv
  have hQ : Q.Computes (innerProdMod2 (m := 255)) := by
    intro x y
    have h := UPPProtocol.computes_comap hP shortKeyEquiv shortKeyEquiv x y
    simpa [Q, UPPProtocol.Computes, UPPProtocol.successProb, secpSplitInnerProd_shortKeyEquiv] using h
  have h255 : 255 ≤ 2 * Q.depth := ip_upp_comm_ge Q hQ
  simp only [Q, UPPProtocol.depth_comap] at h255
  omega

/-- Matching `128`-bit `UPP` communication floor on `CommunicationFloor.splitKeyInnerProd` `(x • G, r)`. -/
theorem secp256k1_splitKeyInnerProd_upp_ge_128 (P : UPPProtocol ShortKeys (Cube 255))
    (hP : P.Computes splitKeyInnerProd) :
    128 ≤ P.depth := by
  let Q : UPPProtocol (Cube 255) (Cube 255) := P.comap shortKeyEquiv id
  have hQ : Q.Computes (innerProdMod2 (m := 255)) := by
    intro x y
    have h := UPPProtocol.computes_comap hP shortKeyEquiv id x y
    simpa [Q, UPPProtocol.Computes, UPPProtocol.successProb, splitKeyInnerProd_shortKeyEquiv] using h
  have h255 : 255 ≤ 2 * Q.depth := ip_upp_comm_ge Q hQ
  simp only [Q, UPPProtocol.depth_comap] at h255
  omega

/-- Helper arithmetic for `n = 255`: any `W : ℕ` satisfying the `IP_255` `THR_W ∘ LTF` inequality
obeys `2 ^ 119 < W`. -/
private theorem weightSum_gt_2pow119_of_ip255 {W : ℕ}
    (h : (2 : ℝ) ^ 255 + 1 ≤ (W : ℝ) * (((255 : ℕ) : ℝ) + 1) * Real.sqrt ((2 : ℝ) ^ 255) + (W : ℝ)) :
    2 ^ 119 < W := by
  have h256 : (((255 : ℕ) : ℝ) + 1) = 256 := by norm_num
  rw [h256] at h
  by_contra hle
  have hW_le : (W : ℝ) ≤ (2 : ℝ) ^ 119 := by
    exact_mod_cast (not_lt.mp hle)
  have hsqrt_lt : Real.sqrt ((2 : ℝ) ^ 255) < (3 / 2 : ℝ) * (2 : ℝ) ^ 127 := by
    rw [Real.sqrt_lt' (by positivity)]
    have hpow : (2 : ℝ) ^ 255 = 2 * ((2 : ℝ) ^ 127) ^ 2 := by
      rw [← pow_mul]
      norm_num
    have hpos : (0 : ℝ) < ((2 : ℝ) ^ 127) ^ 2 := by positivity
    rw [hpow, mul_pow]
    nlinarith
  have hprod_le : (W : ℝ) * 256 * Real.sqrt ((2 : ℝ) ^ 255) ≤
      (2 : ℝ) ^ 119 * 256 * ((3 / 2 : ℝ) * (2 : ℝ) ^ 127) := by
    have h1 : (W : ℝ) * 256 ≤ (2 : ℝ) ^ 119 * 256 := by linarith
    have h2 : (W : ℝ) * 256 * Real.sqrt ((2 : ℝ) ^ 255) ≤
        (2 : ℝ) ^ 119 * 256 * Real.sqrt ((2 : ℝ) ^ 255) :=
      mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
    exact h2.trans (mul_le_mul_of_nonneg_left hsqrt_lt.le (by positivity))
  have hnum : (2 : ℝ) ^ 119 * 256 * ((3 / 2 : ℝ) * (2 : ℝ) ^ 127) + (2 : ℝ) ^ 119 <
      (2 : ℝ) ^ 255 + 1 := by
    norm_num
  exact not_lt_of_ge (h.trans (add_le_add hprod_le hW_le)) hnum

/-- **Bitcoin `secp256k1` Exponential `THR_W ∘ LTF` Floor (`2^119 < W`):**
Every depth-2 `ThrOfLTF` circuit (arbitrary unbounded-weight bottom `LTF` gates!) computing
Bitcoin's split-key `secp256k1` inner product on `(x • G, y • G)` requires total top-gate weight
`2^119 < C.weightSum`. -/
theorem secp256k1_split_innerProd_thr_ltf_gt_2pow119 {s : ℕ}
    (C : ThrOfLTF s ShortKeys ShortKeys)
    (hC : ∀ P Q, C.eval P Q = secpSplitInnerProd P Q) :
    2 ^ 119 < C.weightSum := by
  let C' : ThrOfLTF s (Cube 255) (Cube 255) := C.comap shortKeyEquiv shortKeyEquiv
  have hC' : ∀ x y, C'.eval x y = innerProdMod2 x y := fun x y => by
    simp [C', hC, secpSplitInnerProd_shortKeyEquiv]
  have hineq := ip_thr_ltf_exact_ineq (by decide : 1 ≤ 255) C' hC'
  rw [ThrOfLTF.weightSum_comap] at hineq
  exact weightSum_gt_2pow119_of_ip255 (by linarith)

/-- **Bitcoin `secp256k1` Exponential `MAJ_s ∘ LTF` Floor (`2^119 < s`):**
Every depth-2 `MAJ_s ∘ LTF` circuit (arbitrary unbounded-weight bottom `LTF` gates!) computing
Bitcoin's split-key `secp256k1` inner product on `(x • G, y • G)` requires `2^119 < s` bottom
threshold gates. -/
theorem secp256k1_split_innerProd_maj_ltf_gt_2pow119 {s : ℕ}
    (C : MajOfLTF s ShortKeys ShortKeys)
    (hC : ∀ P Q, C.eval P Q = secpSplitInnerProd P Q) :
    2 ^ 119 < s := by
  simpa using secp256k1_split_innerProd_thr_ltf_gt_2pow119 C.toThrOfLTF hC

/-- Matching `2^119 < s` floor for `MAJ_s ∘ LTF` on `CommunicationFloor.splitKeyInnerProd` `(x • G, r)`. -/
theorem secp256k1_splitKeyInnerProd_maj_ltf_gt_2pow119 {s : ℕ}
    (C : MajOfLTF s ShortKeys (Cube 255))
    (hC : ∀ P r, C.eval P r = splitKeyInnerProd P r) :
    2 ^ 119 < s := by
  let C' : ThrOfLTF s (Cube 255) (Cube 255) := C.toThrOfLTF.comap shortKeyEquiv id
  have hC' : ∀ x y, C'.eval x y = innerProdMod2 x y := fun x y => by
    simp [C', hC, splitKeyInnerProd_shortKeyEquiv]
  have hineq := ip_thr_ltf_exact_ineq (by decide : 1 ≤ 255) C' hC'
  simp only [C', ThrOfLTF.weightSum_comap, MajOfLTF.weightSum_toThrOfLTF] at hineq
  exact weightSum_gt_2pow119_of_ip255 (by linarith)

/-- **Concrete Boolean `PTFFloor.evalLTF` Bridge on Compressed Bitcoin `secp256k1` Public Keys:**
Every depth-2 `MAJ_s ∘ LTF` circuit whose `s` bottom gates are concrete 514-bit arbitrary
unbounded-weight `PTFFloor.evalLTF (w i) (θ i)` gates acting on the compressed public-key pair
`(encodeCompressedSecpPoint P.val, encodeCompressedSecpPoint Q.val)` computing
`secpSplitInnerProd P Q` requires `2^119 < s` threshold gates. -/
theorem secp256k1_compressed_evalLTF_maj_gt_2pow119 {s : ℕ}
    (w : Fin s → Fin (257 + 257) → ℤ) (θ : Fin s → ℤ) (topThr : ℤ)
    (hC : ∀ P Q : ShortKeys,
      decide (topThr ≤ ∑ i : Fin s,
        if evalLTF (w i) (θ i)
          (Fin.append (encodeCompressedSecpPoint P.val) (encodeCompressedSecpPoint Q.val))
        then (1 : ℤ) else 0) = secpSplitInnerProd P Q) :
    2 ^ 119 < s := by
  let C : MajOfLTF s ShortKeys ShortKeys :=
    { gates := fun i =>
        (SeparableLTF.ofEvalLTF (w i) (θ i)).comap
          (fun P : ShortKeys => encodeCompressedSecpPoint P.val)
          (fun Q : ShortKeys => encodeCompressedSecpPoint Q.val)
      threshold := topThr }
  refine secp256k1_split_innerProd_maj_ltf_gt_2pow119 C fun P Q => ?_
  unfold MajOfLTF.eval
  simp only [C, SeparableLTF.eval_comap, SeparableLTF.eval_ofEvalLTF]
  exact hC P Q

/-- Concrete Boolean `PTFFloor.evalLTF` bridge on `(encodeCompressedSecpPoint P.val, r)` for
`CommunicationFloor.splitKeyInnerProd`: requires `2^119 < s` bottom gates. -/
theorem secp256k1_compressed_splitKey_evalLTF_maj_gt_2pow119 {s : ℕ}
    (w : Fin s → Fin (257 + 255) → ℤ) (θ : Fin s → ℤ) (topThr : ℤ)
    (hC : ∀ (P : ShortKeys) (r : Cube 255),
      decide (topThr ≤ ∑ i : Fin s,
        if evalLTF (w i) (θ i) (Fin.append (encodeCompressedSecpPoint P.val) r)
        then (1 : ℤ) else 0) = splitKeyInnerProd P r) :
    2 ^ 119 < s := by
  let C : MajOfLTF s ShortKeys (Cube 255) :=
    { gates := fun i =>
        (SeparableLTF.ofEvalLTF (w i) (θ i)).comap
          (fun P : ShortKeys => encodeCompressedSecpPoint P.val) id
      threshold := topThr }
  refine secp256k1_splitKeyInnerProd_maj_ltf_gt_2pow119 C fun P r => ?_
  unfold MajOfLTF.eval
  simp only [C, SeparableLTF.eval_comap, id_eq, SeparableLTF.eval_ofEvalLTF]
  exact hC P r

end RhoFloor.ForsterSignRankFloor
