module

public import RhoFloor.PTFFloor
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Exact Gotsman–Linial Average Sensitivity, Boolean Noise Sensitivity, and Unrestricted-Degree `PTF` Floors

This module proves the exact Gotsman–Linial average-sensitivity theorem (`I(f) ≤ 8 d √n`) and
the Boolean noise-sensitivity theorem (`NS_η(f) ≤ 8√2 d √η`) for arbitrary real and integer
Polynomial Threshold Functions (`PTF`), then connects them directly to `RhoFloor.PTFFloor.evalPTF`,
`Parity`, multi-point `secp256k1` summation, and elliptic-curve sensitivity lower bounds:

1. **Exact Gotsman–Linial Theorem (`ptf_averageSensitivity_le_eight_mul_deg_sqrt`,
   `evalPTF_averageSensitivity_le_eight_mul_deg_sqrt`, `ptf_degree_ge_of_averageSensitivity`):**
   * Adapts the finite-dimensional weighted orthogonal Fourier grading, tridiagonal coordinate
     commutator bound, Hilbert–Schmidt edge recovery, and one-sided binomial block coupling to
     arbitrary (not necessarily multilinear) real polynomials `p : MvPolynomial (Fin n) ℝ` of
     `totalDegree ≤ d`: `I(sgn(p)) ≤ 8 d √n`.
   * Bridges directly onto `RhoFloor.PTFFloor.evalPTF P θ` over `{0, 1}^n` via the exact
     degree-preserving affine substitution `X_i ↦ (1 + X_i) / 2` and threshold convention
     `thresholdSign(t) = 1 ↔ 0 ≤ t`.
   * Inverts to the unrestricted-degree lower bound
     `averageSensitivity f / (8 * Real.sqrt n) ≤ (P.totalDegree : ℝ)` for every `evalPTF P θ`
     computing `f`.

2. **Boolean Noise Sensitivity (`noiseSensitivity`, `noiseSensitivity_eq_fourier`,
   `noiseSensitivity_mono`, `ptf_noiseSensitivity_inv_nat_le`, `ptf_noiseSensitivity_le`,
   `evalPTF_noiseSensitivity_le`):**
   * Defines exact finite-cube Boolean noise sensitivity `NS_η(f)` via the Hamming-distance
     product weights `η^{dist(x,y)} (1 - η)^{n - dist(x,y)}`.
   * Proves the Diakonikolas–Raghavendra–Servedio–Tan random-bucketing reduction
     `NS_{1/q}(f) ≤ 8 d / √q` for all `q ≥ 2`, the elementary Walsh–Fourier representation and
     monotonicity on `0 ≤ η ≤ 1/2`, and the resulting noise-sensitivity theorem
     `NS_η(f) ≤ 8√2 d √η` for all `0 < η ≤ 1/2` (for both real PTFs and `PTFFloor.evalPTF`).

3. **Unconditional Elliptic-Curve & `secp256k1` Unrestricted-Degree `PTF` Lower Bounds
   (`parity_averageSensitivity_eq`, `parity_ptf_degree_ge_sqrt_div_eight`,
   `secp256k1_iterAdd_dlog_lsb_ptf_degree_ge_sqrt_div_eight`,
   `secp256k1_compressed_iterAdd_dlog_lsb_ptf_degree_ge_sqrt_div_eight`,
   `valid_edge_sensitive_ptf_degree_floor`, `secp256k1_sign_bit_influence_lower`,
   `secp256k1_sign_bit_influence_gt`):**
   * Proves `I(Parity n) = n`, forcing `√n / 8 ≤ deg(P)` for every integer PTF computing
     `Parity n`, and `√m / 8 ≤ deg(P)` for both `{0, G}` and compressed `m * 257`-bit `m`-point
     `secp256k1` summation + discrete-log LSB readout (`secpIterAdd` / `secpDlog`).
   * Proves the general elliptic-curve bridge: any total Boolean function `f : Cube (ℓ + 1) → Bool`
     with `c * (ℓ + 1) ≤ averageSensitivity (boolSign ∘ f)` forces
     `(c / 8) * √(ℓ + 1) ≤ deg(P)` unconditionally across ALL degrees `d`.
   * Proves directly from `encodeCompressedSecp_neg` and `secp256k1_lsb_negation_flip` that every
     total extension `f : Cube 257 → Bool` of `secp256k1` private-key `lsb(k)` on `Icc 1 (n - 1)`
     has `y`-parity coordinate influence `≥ (Secp256k1.n - 1) / 2^257 > 0.499999` (matching the
     full valid-key density on `{0, 1}^257`).

## Honest Scope Boundary

On a single concrete 257-bit `secp256k1` public key, the Gotsman–Linial constant `8` yields
`8 √257 ≈ 128.2`, so concrete fixed-bit-length single-key lower bounds (`deg(P) ≥ 3`) come from
the kernel-verified Farkas LP certificates in `RhoFloor.PTFFloor` and `RhoFloor.PTFDepth2AndDeg3`.
By contrast, `RhoFloor.PTFSensitivityFloor` breaks past fixed small degrees and opens
**unrestricted degree-`d` (`d = Ω(√n)`)** lower bounds across ALL degrees `d`!
-/

@[expose] public section

namespace RhoFloor.PTFSensitivityFloor

open scoped BigOperators ComplexConjugate Matrix symmDiff
open RhoFloor.Secp256k1
open RhoFloor.AC0Floor
open RhoFloor.AC0ECBridge
open RhoFloor.PTFFloor

noncomputable section

/-! ## 1. Boolean Cube Model, Coordinate Influence, and Average Sensitivity -/

/-- The `n`-dimensional Boolean cube `{0, 1}^n`, encoding the sign cube `{-1, 1}^n`. -/
abbrev Cube (n : ℕ) := Fin n → Bool

/-- Interpret a Boolean cube coordinate as the corresponding real sign (`true ↦ 1`, `false ↦ -1`). -/
def cubeCoord {n : ℕ} (x : Cube n) (i : Fin n) : ℝ :=
  if x i then 1 else -1

/-- Convert a Boolean value to `{-1, 1} ⊆ ℝ` (`true ↦ 1`, `false ↦ -1`). -/
def boolSign (b : Bool) : ℝ :=
  if b then 1 else -1

/-- Reverse coordinate `i` of a cube vertex. -/
def flip {n : ℕ} (i : Fin n) (x : Cube n) : Cube n :=
  Function.update x i (!(x i))

/-- Threshold sign convention assigning `+1` at zero (`0 ≤ t ↦ 1`, `t < 0 ↦ -1`). -/
def thresholdSign (t : ℝ) : ℝ :=
  if 0 ≤ t then 1 else -1

/-- Vertices at which reversing coordinate `i` changes `f`. -/
def sensitiveVertices {n : ℕ} (f : Cube n → ℝ) (i : Fin n) : Finset (Cube n) := by
  classical
  exact Finset.univ.filter fun x => f x ≠ f (flip i x)

/-- Total number of ordered sensitive edges across all `n` directions. -/
def sensitiveEdgeCount {n : ℕ} (f : Cube n → ℝ) : ℕ :=
  ∑ i : Fin n, (sensitiveVertices f i).card

/-- Coordinate influence `Inf_i(f) = Pr_x[f(x) ≠ f(x^{⊕i})]`. -/
def influence {n : ℕ} (f : Cube n → ℝ) (i : Fin n) : ℝ :=
  ((sensitiveVertices f i).card : ℝ) / (2 : ℝ) ^ n

/-- Total influence / average sensitivity `I(f) = ∑_i Inf_i(f)`. -/
def averageSensitivity {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  ∑ i : Fin n, ((sensitiveVertices f i).card : ℝ) / (2 : ℝ) ^ n

/-- Every exponent in every supported monomial is at most one. -/
def IsMultilinear {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ m ∈ p.support, ∀ i : Fin n, m i ≤ 1

/-- Evaluate a real polynomial at the sign vector `cubeCoord x ∈ {-1, 1}^n`. -/
def polynomialValue {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : Cube n) : ℝ :=
  MvPolynomial.eval (cubeCoord x) p

/-- The real polynomial threshold function `x ↦ thresholdSign (p(cubeCoord x))`. -/
def polynomialThreshold {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : Cube n → ℝ :=
  fun x => thresholdSign (polynomialValue p x)

@[simp] theorem flip_apply_same {n : ℕ} (i : Fin n) (x : Cube n) :
    flip i x i = !(x i) := by
  simp [flip]

theorem flip_apply_ne {n : ℕ} (i : Fin n) (x : Cube n) (j : Fin n) (h : j ≠ i) :
    flip i x j = x j := by
  simp [flip, h]

@[simp] theorem flip_flip {n : ℕ} (i : Fin n) (x : Cube n) :
    flip i (flip i x) = x := by
  funext j
  by_cases h : j = i
  · subst j; simp [flip]
  · simp [flip, h]

theorem flip_injective_direction {n : ℕ} (x : Cube n) :
    Function.Injective (fun i : Fin n => flip i x) := by
  intro i j h
  by_contra hij
  have hi := congrFun h i
  cases hxi : x i <;> simp [flip, hij, hxi] at hi

@[simp] theorem cubeCoord_flip_same {n : ℕ} (x : Cube n) (i : Fin n) :
    cubeCoord (flip i x) i = -cubeCoord x i := by
  cases hxi : x i <;> simp [cubeCoord, flip, hxi]

theorem cubeCoord_flip_ne {n : ℕ} (x : Cube n) (i j : Fin n) (h : j ≠ i) :
    cubeCoord (flip i x) j = cubeCoord x j := by
  simp [cubeCoord, flip, h]

theorem cubeCoord_cases {n : ℕ} (x : Cube n) (i : Fin n) :
    cubeCoord x i = 1 ∨ cubeCoord x i = -1 := by
  cases hxi : x i <;> simp [cubeCoord, hxi]

@[simp] theorem cubeCoord_sq {n : ℕ} (x : Cube n) (i : Fin n) :
    (cubeCoord x i) ^ 2 = 1 := by
  cases hxi : x i <;> simp [cubeCoord, hxi]

theorem boolSign_cases (b : Bool) : boolSign b = 1 ∨ boolSign b = -1 := by
  cases b <;> simp [boolSign]

theorem boolSign_injective : Function.Injective boolSign := by
  intro a b h
  cases a <;> cases b <;> simp [boolSign] at h <;> first | rfl | norm_num at h

theorem boolSign_ne_iff (a b : Bool) : boolSign a ≠ boolSign b ↔ a ≠ b :=
  boolSign_injective.ne_iff

theorem thresholdSign_cases (t : ℝ) : thresholdSign t = 1 ∨ thresholdSign t = -1 := by
  unfold thresholdSign
  split <;> simp

@[simp] theorem card_cube (n : ℕ) : Fintype.card (Cube n) = 2 ^ n := by
  simp [Cube]

theorem averageSensitivity_eq_sum_influence {n : ℕ} (f : Cube n → ℝ) :
    averageSensitivity f = ∑ i : Fin n, influence f i :=
  rfl

theorem averageSensitivity_eq_count {n : ℕ} (f : Cube n → ℝ) :
    averageSensitivity f = (sensitiveEdgeCount f : ℝ) / (2 : ℝ) ^ n := by
  simp [averageSensitivity, sensitiveEdgeCount, Finset.sum_div]

theorem averageSensitivity_congr {n : ℕ} {f g : Cube n → ℝ} (h : ∀ x, f x = g x) :
    averageSensitivity f = averageSensitivity g := by
  have hfg : f = g := funext h
  rw [hfg]

theorem mem_sensitiveVertices {n : ℕ} {f : Cube n → ℝ} {i : Fin n} {x : Cube n} :
    x ∈ sensitiveVertices f i ↔ f x ≠ f (flip i x) := by
  classical
  simp [sensitiveVertices]

/-! ## 2. Hilbert–Schmidt Energy & Orthogonal Projection Blocks -/

private def hsNormSq {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) : ℝ :=
  ∑ i, ∑ j, ‖A i j‖ ^ 2

private theorem hsNormSq_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) :
    0 ≤ hsNormSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

@[simp] private theorem hsNormSq_zero {ι κ : Type*} [Fintype ι] [Fintype κ] :
    hsNormSq (0 : Matrix ι κ ℂ) = 0 := by
  simp [hsNormSq]

private theorem hsNormSq_smul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c : ℂ) (A : Matrix ι κ ℂ) :
    hsNormSq (c • A) = ‖c‖ ^ 2 * hsNormSq A := by
  simp [hsNormSq, mul_pow, Finset.mul_sum]

private theorem hsNormSq_real_smul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c : ℝ) (A : Matrix ι κ ℂ) :
    hsNormSq ((c : ℂ) • A) = c ^ 2 * hsNormSq A := by
  rw [hsNormSq_smul]; simp

@[simp] private theorem hsNormSq_conjTranspose {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) :
    hsNormSq A.conjTranspose = hsNormSq A := by
  simp only [hsNormSq, Matrix.conjTranspose_apply, norm_star]
  exact Finset.sum_comm

private theorem ofReal_sq_norm (z : ℂ) : (↑(‖z‖ ^ 2) : ℂ) = star z * z := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, Complex.star_def]

private theorem ofReal_fintype_sum {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    (↑(∑ i, f i) : ℂ) = ∑ i, (f i : ℂ) :=
  map_sum Complex.ofRealHom f Finset.univ

private theorem ofReal_sum_sq_norm_column {ι κ : Type*} [Fintype ι]
    (A : Matrix ι κ ℂ) (j : κ) :
    (↑(∑ i, ‖A i j‖ ^ 2) : ℂ) = (A.conjTranspose * A) j j := by
  rw [ofReal_fintype_sum]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact Finset.sum_congr rfl fun _ _ => ofReal_sq_norm _

private theorem ofReal_hsNormSq {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) :
    (hsNormSq A : ℂ) = Matrix.trace (A.conjTranspose * A) := by
  rw [hsNormSq, Finset.sum_comm, ofReal_fintype_sum]
  simp only [Matrix.trace, Matrix.diag_apply]
  exact Finset.sum_congr rfl fun j _ => ofReal_sum_sq_norm_column A j

private theorem hsNormSq_eq_re_trace {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) :
    hsNormSq A = (Matrix.trace (A.conjTranspose * A)).re :=
  congrArg Complex.re (ofReal_hsNormSq A)

private theorem sum_sq_norm_column_eq_re {ι κ : Type*} [Fintype ι]
    (A : Matrix ι κ ℂ) (j : κ) :
    ∑ i, ‖A i j‖ ^ 2 = ((A.conjTranspose * A) j j).re :=
  congrArg Complex.re (ofReal_sum_sq_norm_column A j)

private theorem hsNormSq_mul_left_of_unitary {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (U : Matrix ι ι ℂ) (A : Matrix ι κ ℂ) (hU : U.conjTranspose * U = 1) :
    hsNormSq (U * A) = hsNormSq A := by
  rw [hsNormSq_eq_re_trace, hsNormSq_eq_re_trace]
  congr 2
  calc
    (U * A).conjTranspose * (U * A) = A.conjTranspose * (U.conjTranspose * U) * A := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = A.conjTranspose * A := by rw [hU, Matrix.mul_one]

private theorem hsNormSq_mul_right_of_unitary {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (A : Matrix ι κ ℂ) (U : Matrix κ κ ℂ) (hU : U * U.conjTranspose = 1) :
    hsNormSq (A * U) = hsNormSq A := by
  rw [← hsNormSq_conjTranspose (A * U), Matrix.conjTranspose_mul]
  rw [hsNormSq_mul_left_of_unitary U.conjTranspose A.conjTranspose]
  · exact hsNormSq_conjTranspose A
  · simpa using hU

private theorem hsNormSq_of_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : U.conjTranspose * U = 1) :
    hsNormSq U = Fintype.card ι := by
  rw [hsNormSq_eq_re_trace, hU]; simp

private theorem hsNormSq_projection {ι : Type*} [Fintype ι]
    (P : Matrix ι ι ℂ) (hself : P.conjTranspose = P) (hidem : P * P = P) :
    hsNormSq P = (Matrix.trace P).re := by
  rw [hsNormSq_eq_re_trace, hself, hidem]

private theorem sq_norm_entry_le_one_of_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : U.conjTranspose * U = 1) (i j : ι) :
    ‖U i j‖ ^ 2 ≤ 1 := by
  have hcol : ∑ k, ‖U k j‖ ^ 2 = 1 := by
    rw [sum_sq_norm_column_eq_re, hU]; simp
  rw [← hcol]
  exact Finset.single_le_sum (fun k _ => sq_nonneg ‖U k j‖) (Finset.mem_univ i)

private theorem starProjection_isProj {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] (K : Submodule 𝕜 E) :
    LinearMap.IsProj K K.starProjection.toLinearMap where
  map_mem := K.starProjection_apply_mem
  map_id := fun _ hx => Submodule.starProjection_eq_self_iff.mpr hx

private theorem trace_toMatrixOrthonormal_starProjection {𝕜 E ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι 𝕜 E) (K : Submodule 𝕜 E) :
    Matrix.trace (LinearMap.toMatrixOrthonormal b K.starProjection.toLinearMap) =
      (Module.finrank 𝕜 K : 𝕜) := by
  change Matrix.trace (LinearMap.toMatrix b.toBasis b.toBasis K.starProjection.toLinearMap) = _
  rw [← LinearMap.trace_eq_matrix_trace 𝕜 b.toBasis, (starProjection_isProj K).trace]

private structure OrthogonalProjectionFamily {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (P : κ → Matrix ι ι ℂ) : Prop where
  selfAdjoint : ∀ k, IsSelfAdjoint (P k)
  idempotent : ∀ k, P k * P k = P k
  orthogonal : ∀ r s, r ≠ s → P r * P s = 0
  sum_eq_one : ∑ k, P k = 1

private theorem OrthogonalProjectionFamily.conjTranspose_eq {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] {P : κ → Matrix ι ι ℂ}
    (hP : OrthogonalProjectionFamily P) (k : κ) : (P k).conjTranspose = P k := by
  simpa only [IsSelfAdjoint, Matrix.star_eq_conjTranspose] using hP.selfAdjoint k

private theorem OrthogonalProjectionFamily.mul_eq_ite {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {P : κ → Matrix ι ι ℂ}
    (hP : OrthogonalProjectionFamily P) (r s : κ) :
    P r * P s = if r = s then P r else 0 := by
  by_cases hrs : r = s
  · subst s; simp [hP.idempotent]
  · simp [hrs, hP.orthogonal r s hrs]

private theorem sum_projection_blocks {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {P : κ → Matrix ι ι ℂ} (hP : OrthogonalProjectionFamily P) (B : Matrix ι ι ℂ) :
    (∑ r, ∑ s, P s * B * P r) = B := by
  simp_rw [← Matrix.sum_mul, hP.sum_eq_one, Matrix.one_mul]
  rw [← Matrix.mul_sum, hP.sum_eq_one, Matrix.mul_one]

private theorem projection_block_ext {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {P : κ → Matrix ι ι ℂ} (hP : OrthogonalProjectionFamily P)
    {A B : Matrix ι ι ℂ} (h : ∀ r s, P s * A * P r = P s * B * P r) : A = B := by
  rw [← sum_projection_blocks hP A, ← sum_projection_blocks hP B]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => h r s

private def matrixGrading {ι κ : Type*} [Fintype κ]
    (P : κ → Matrix ι ι ℂ) (weight : κ → ℝ) : Matrix ι ι ℂ :=
  ∑ k, (weight k : ℂ) • P k

private theorem projection_mul_matrixGrading {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {P : κ → Matrix ι ι ℂ} (hP : OrthogonalProjectionFamily P) (weight : κ → ℝ) (s : κ) :
    P s * matrixGrading P weight = (weight s : ℂ) • P s := by
  classical
  simp only [matrixGrading, Matrix.mul_sum, Matrix.mul_smul, hP.mul_eq_ite]
  simp

private theorem matrixGrading_mul_projection {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {P : κ → Matrix ι ι ℂ} (hP : OrthogonalProjectionFamily P) (weight : κ → ℝ) (r : κ) :
    matrixGrading P weight * P r = (weight r : ℂ) • P r := by
  classical
  simp only [matrixGrading, Matrix.sum_mul, Matrix.smul_mul, hP.mul_eq_ite]
  simp

private theorem projection_commutator {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {P : κ → Matrix ι ι ℂ} (hP : OrthogonalProjectionFamily P)
    (weight : κ → ℝ) (B : Matrix ι ι ℂ) (r s : κ) :
    P s * (matrixGrading P weight * B - B * matrixGrading P weight) * P r =
      ((weight s - weight r : ℝ) : ℂ) • (P s * B * P r) := by
  rw [Matrix.mul_sub, Matrix.sub_mul]
  calc
    P s * (matrixGrading P weight * B) * P r - P s * (B * matrixGrading P weight) * P r =
      (P s * matrixGrading P weight) * B * P r - P s * B * (matrixGrading P weight * P r) := by
        simp only [Matrix.mul_assoc]
    _ = ((weight s : ℂ) • P s) * B * P r - P s * B * ((weight r : ℂ) • P r) := by
        rw [projection_mul_matrixGrading hP, matrixGrading_mul_projection hP]
    _ = ((weight s - weight r : ℝ) : ℂ) • (P s * B * P r) := by
        simp only [Matrix.smul_mul, Matrix.mul_smul, Complex.ofReal_sub, sub_smul]

private theorem projection_anticommutator {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {P : κ → Matrix ι ι ℂ} (hP : OrthogonalProjectionFamily P)
    (weight : κ → ℝ) (B : Matrix ι ι ℂ) (r s : κ) :
    P s * (matrixGrading P weight * B + B * matrixGrading P weight) * P r =
      ((weight s + weight r : ℝ) : ℂ) • (P s * B * P r) := by
  rw [Matrix.mul_add, Matrix.add_mul]
  calc
    P s * (matrixGrading P weight * B) * P r + P s * (B * matrixGrading P weight) * P r =
      (P s * matrixGrading P weight) * B * P r + P s * B * (matrixGrading P weight * P r) := by
        simp only [Matrix.mul_assoc]
    _ = ((weight s : ℂ) • P s) * B * P r + P s * B * ((weight r : ℂ) • P r) := by
        rw [projection_mul_matrixGrading hP, matrixGrading_mul_projection hP]
    _ = ((weight s + weight r : ℝ) : ℂ) • (P s * B * P r) := by
        simp only [Matrix.smul_mul, Matrix.mul_smul, Complex.ofReal_add, add_smul]

private theorem hsNormSq_projection_mul {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {P : κ → Matrix ι ι ℂ} (hP : OrthogonalProjectionFamily P) (s : κ) (B : Matrix ι ι ℂ) :
    hsNormSq (P s * B) = (Matrix.trace (B.conjTranspose * P s * B)).re := by
  rw [hsNormSq_eq_re_trace, Matrix.conjTranspose_mul, hP.conjTranspose_eq]
  congr 2
  calc
    (B.conjTranspose * P s) * (P s * B) = B.conjTranspose * (P s * P s) * B := by
      simp only [Matrix.mul_assoc]
    _ = B.conjTranspose * P s * B := by rw [hP.idempotent]

private theorem hsNormSq_mul_projection {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {P : κ → Matrix ι ι ℂ} (hP : OrthogonalProjectionFamily P) (r : κ) (B : Matrix ι ι ℂ) :
    hsNormSq (B * P r) = (Matrix.trace (P r * (B.conjTranspose * B))).re := by
  rw [hsNormSq_eq_re_trace, Matrix.conjTranspose_mul, hP.conjTranspose_eq]
  have heq : (P r * B.conjTranspose) * (B * P r) = P r * (B.conjTranspose * B) * P r := by
    simp only [Matrix.mul_assoc]
  rw [heq, Matrix.trace_mul_cycle, hP.idempotent]

private theorem hsNormSq_left_projection_decomposition {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] {P : κ → Matrix ι ι ℂ}
    (hP : OrthogonalProjectionFamily P) (B : Matrix ι ι ℂ) :
    hsNormSq B = ∑ s, hsNormSq (P s * B) := by
  simp_rw [hsNormSq_projection_mul hP]
  rw [← Complex.re_sum, ← Matrix.trace_sum]
  simp_rw [← Matrix.sum_mul]
  rw [← Matrix.mul_sum, hP.sum_eq_one, Matrix.mul_one, hsNormSq_eq_re_trace]

private theorem hsNormSq_right_projection_decomposition {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] {P : κ → Matrix ι ι ℂ}
    (hP : OrthogonalProjectionFamily P) (B : Matrix ι ι ℂ) :
    hsNormSq B = ∑ r, hsNormSq (B * P r) := by
  simp_rw [hsNormSq_mul_projection hP]
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul,
    hP.sum_eq_one, Matrix.one_mul, hsNormSq_eq_re_trace]

private theorem hsNormSq_block_parseval {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {P : κ → Matrix ι ι ℂ} (hP : OrthogonalProjectionFamily P) (B : Matrix ι ι ℂ) :
    hsNormSq B = ∑ r, ∑ s, hsNormSq (P s * B * P r) := by
  rw [hsNormSq_right_projection_decomposition hP B]
  apply Finset.sum_congr rfl
  intro r _
  simpa only [Matrix.mul_assoc] using hsNormSq_left_projection_decomposition hP (B * P r)

private theorem hsNormSq_matrixGrading_trace {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {P : κ → Matrix ι ι ℂ} (hP : OrthogonalProjectionFamily P) (weight : κ → ℝ) :
    hsNormSq (matrixGrading P weight) = ∑ r, weight r ^ 2 * (Matrix.trace (P r)).re := by
  classical
  rw [hsNormSq_block_parseval hP]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_eq_single r]
  · rw [projection_mul_matrixGrading hP, Matrix.smul_mul, hP.idempotent, hsNormSq_real_smul,
      hsNormSq_projection (P r) (hP.conjTranspose_eq r) (hP.idempotent r)]
  · intro s _ hsr
    rw [projection_mul_matrixGrading hP, Matrix.smul_mul,
      hP.orthogonal s r hsr, smul_zero, hsNormSq_zero]
  · simp

private theorem sum_hsNormSq_blocks_column {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {P : κ → Matrix ι ι ℂ} (hP : OrthogonalProjectionFamily P)
    (B : Matrix ι ι ℂ) (r : κ) (hB : B.conjTranspose * B = 1) :
    (∑ s, hsNormSq (P s * B * P r)) = hsNormSq (P r) := by
  calc
    (∑ s, hsNormSq (P s * B * P r)) = hsNormSq (B * P r) := by
      simpa only [Matrix.mul_assoc] using
        (hsNormSq_left_projection_decomposition hP (B * P r)).symm
    _ = hsNormSq (P r) := hsNormSq_mul_left_of_unitary B (P r) hB

private theorem sum_hsNormSq_blocks_row {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {P : κ → Matrix ι ι ℂ} (hP : OrthogonalProjectionFamily P)
    (B : Matrix ι ι ℂ) (s : κ) (hB : B * B.conjTranspose = 1) :
    (∑ r, hsNormSq (P s * B * P r)) = hsNormSq (P s) := by
  rw [← hsNormSq_right_projection_decomposition hP (P s * B)]
  exact hsNormSq_mul_right_of_unitary (P s) B hB

private theorem hsNormSq_commutator {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {P : κ → Matrix ι ι ℂ} (hP : OrthogonalProjectionFamily P)
    (weight : κ → ℝ) (B : Matrix ι ι ℂ) :
    hsNormSq (matrixGrading P weight * B - B * matrixGrading P weight) =
      ∑ r, ∑ s, (weight s - weight r) ^ 2 * hsNormSq (P s * B * P r) := by
  rw [hsNormSq_block_parseval hP]
  simp_rw [projection_commutator hP, hsNormSq_real_smul]

private def degreeGrading {n : ℕ} {ι : Type*} (P : Fin (n + 1) → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  matrixGrading P fun k => (k.val : ℝ)

private def centeredGrading {n : ℕ} {ι : Type*} (P : Fin (n + 1) → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  matrixGrading P fun k => (k.val : ℝ) - (n : ℝ) / 2

private theorem hsNormSq_centeredGrading_trace {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Fin (n + 1) → Matrix ι ι ℂ} (hP : OrthogonalProjectionFamily P) :
    hsNormSq (centeredGrading P) =
      ∑ k, ((k.val : ℝ) - (n : ℝ) / 2) ^ 2 * (Matrix.trace (P k)).re :=
  hsNormSq_matrixGrading_trace hP _

private theorem centeredGrading_eq {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Fin (n + 1) → Matrix ι ι ℂ} (hP : OrthogonalProjectionFamily P) :
    centeredGrading P = degreeGrading P - (((n : ℝ) / 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
  simp only [centeredGrading, degreeGrading, matrixGrading, Complex.ofReal_sub, sub_smul,
    Finset.sum_sub_distrib]
  rw [← Finset.smul_sum, hP.sum_eq_one]

private theorem projection_centered_anticommutator {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Fin (n + 1) → Matrix ι ι ℂ} (hP : OrthogonalProjectionFamily P)
    (B : Matrix ι ι ℂ) (r s : Fin (n + 1)) :
    P s * (centeredGrading P * B + B * centeredGrading P) * P r =
      (((s.val : ℝ) + (r.val : ℝ) - n : ℝ) : ℂ) • (P s * B * P r) := by
  rw [centeredGrading, projection_anticommutator hP]
  congr 2; ring

private theorem hsNormSq_centered_anticommutator {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Fin (n + 1) → Matrix ι ι ℂ} (hP : OrthogonalProjectionFamily P)
    (B : Matrix ι ι ℂ) :
    hsNormSq (centeredGrading P * B + B * centeredGrading P) =
      ∑ r, ∑ s, ((s.val : ℝ) + (r.val : ℝ) - n) ^ 2 * hsNormSq (P s * B * P r) := by
  rw [hsNormSq_block_parseval hP]
  simp_rw [projection_centered_anticommutator hP, hsNormSq_real_smul]

private def operatorMatrixEquiv {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℂ E) :
    (E →L[ℂ] E) ≃ₐ[ℂ] Matrix ι ι ℂ :=
  (Module.End.toContinuousLinearMap (𝕜 := ℂ) E).symm.trans
    (LinearMap.toMatrixOrthonormal b).toAlgEquiv

private def operatorMatrix {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ E) (T : E →L[ℂ] E) : Matrix ι ι ℂ :=
  operatorMatrixEquiv b T

private theorem operatorMatrix_zero {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℂ E) :
    operatorMatrix b (0 : E →L[ℂ] E) = 0 := map_zero (operatorMatrixEquiv b)

private theorem operatorMatrix_one {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℂ E) :
    operatorMatrix b (1 : E →L[ℂ] E) = 1 := map_one (operatorMatrixEquiv b)

private theorem operatorMatrix_mul {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ E) (A B : E →L[ℂ] E) :
    operatorMatrix b (A * B) = operatorMatrix b A * operatorMatrix b B :=
  map_mul (operatorMatrixEquiv b) A B

private theorem operatorMatrix_sum {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Fintype ι] [DecidableEq ι] [Fintype κ]
    (b : OrthonormalBasis ι ℂ E) (T : κ → E →L[ℂ] E) :
    operatorMatrix b (∑ k, T k) = ∑ k, operatorMatrix b (T k) :=
  map_sum (operatorMatrixEquiv b) T Finset.univ

private theorem operatorMatrix_isSelfAdjoint {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E] [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ E) (T : E →L[ℂ] E) (hT : IsSelfAdjoint T) :
    IsSelfAdjoint (operatorMatrix b T) := by
  have hlin : IsSelfAdjoint T.toLinearMap :=
    (ContinuousLinearMap.isSelfAdjoint_toLinearMap_iff T).mpr hT
  exact hlin.map (LinearMap.toMatrixOrthonormal b)

private theorem orthogonalProjectionFamily_operatorMatrix {E ι κ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E] [Fintype ι] [DecidableEq ι]
    [Fintype κ] (b : OrthonormalBasis ι ℂ E) (T : κ → E →L[ℂ] E)
    (hself : ∀ k, IsSelfAdjoint (T k)) (hidem : ∀ k, T k * T k = T k)
    (horth : ∀ r s, r ≠ s → T r * T s = 0) (hsum : ∑ k, T k = 1) :
    OrthogonalProjectionFamily (fun k => operatorMatrix b (T k)) where
  selfAdjoint k := operatorMatrix_isSelfAdjoint b (T k) (hself k)
  idempotent k := by rw [← operatorMatrix_mul, hidem k]
  orthogonal r s hrs := by rw [← operatorMatrix_mul, horth r s hrs, operatorMatrix_zero]
  sum_eq_one := by rw [← operatorMatrix_sum, hsum, operatorMatrix_one]

private theorem operatorMatrix_toEuclideanCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    operatorMatrix (EuclideanSpace.basisFun ι ℂ)
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A) = A :=
  (LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun ι ℂ)).apply_symm_apply A

/-! ## 3. One-Sided Finite Coupling & Binomial Block Coupling -/

private def couplingPotential (m t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (t - m) * |t - m|

private theorem couplingPotential_increment_bounds (m : ℝ) {u v : ℝ} (huv : u ≤ v) :
    (v - u) ^ 2 / 4 ≤ couplingPotential m v - couplingPotential m u ∧
      couplingPotential m v - couplingPotential m u ≤
        (v - u) / 2 * (|u - m| + |v - m|) := by
  by_cases hum : u ≤ m
  · by_cases hvm : v ≤ m
    · simp only [couplingPotential, abs_of_nonpos (sub_nonpos.mpr hum),
        abs_of_nonpos (sub_nonpos.mpr hvm)]
      constructor
      · nlinarith [sq_nonneg (v - u),
          mul_nonneg (sub_nonneg.mpr huv) (sub_nonneg.mpr hvm)]
      · nlinarith
    · have hmv : m ≤ v := (not_le.mp hvm).le
      simp only [couplingPotential, abs_of_nonpos (sub_nonpos.mpr hum),
        abs_of_nonneg (sub_nonneg.mpr hmv)]
      constructor
      · nlinarith [sq_nonneg (u + v - 2 * m)]
      · nlinarith [mul_nonneg (sub_nonneg.mpr hum) (sub_nonneg.mpr hmv)]
  · have hmu : m ≤ u := (not_le.mp hum).le
    have hmv : m ≤ v := hmu.trans huv
    simp only [couplingPotential, abs_of_nonneg (sub_nonneg.mpr hmu),
      abs_of_nonneg (sub_nonneg.mpr hmv)]
    constructor
    · nlinarith [sq_nonneg (v - u),
        mul_nonneg (sub_nonneg.mpr huv) (sub_nonneg.mpr hmu)]
    · nlinarith

private theorem monotone_couplingPotential (m : ℝ) : Monotone (couplingPotential m) := by
  intro u v huv
  have h := (couplingPotential_increment_bounds m huv).1
  nlinarith [sq_nonneg (v - u)]

private theorem sq_sub_le_four_mul_abs_potential_sub (m u v : ℝ) :
    (u - v) ^ 2 ≤ 4 * |couplingPotential m u - couplingPotential m v| := by
  rcases le_total u v with huv | hvu
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (monotone_couplingPotential m huv))]
    have h := (couplingPotential_increment_bounds m huv).1
    nlinarith
  · rw [abs_of_nonneg (sub_nonneg.mpr (monotone_couplingPotential m hvu))]
    have h := (couplingPotential_increment_bounds m hvu).1
    nlinarith

private theorem max_couplingPotential_increment_le (m a u v : ℝ)
    (ha : 0 ≤ a) (hstep : v - u ≤ a) :
    max (couplingPotential m v - couplingPotential m u) 0 ≤
      a / 2 * (|u - m| + |v - m|) := by
  have hs : 0 ≤ |u - m| + |v - m| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  by_cases huv : u ≤ v
  · rw [max_eq_left (sub_nonneg.mpr (monotone_couplingPotential m huv))]
    have h := (couplingPotential_increment_bounds m huv).2
    have hp := mul_nonneg (sub_nonneg.mpr hstep) hs
    nlinarith
  · have hvu : v ≤ u := (not_le.mp huv).le
    rw [max_eq_right (sub_nonpos.mpr (monotone_couplingPotential m hvu))]
    nlinarith [mul_nonneg ha hs]

private theorem weighted_abs_le_of_second_moment {Ω : Type*} [Fintype Ω]
    (w f : Ω → ℝ) (σ : ℝ) (hw : ∀ i, 0 ≤ w i) (hprob : ∑ i, w i = 1) (hσ : 0 ≤ σ)
    (hsecond : ∑ i, w i * (f i) ^ 2 ≤ σ ^ 2) :
    ∑ i, w i * |f i| ≤ σ := by
  have hcs : (∑ i, w i * |f i|) ^ 2 ≤ (∑ i, w i) * ∑ i, w i * (f i) ^ 2 := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    · intro i _; exact hw i
    · intro i _; exact mul_nonneg (hw i) (sq_nonneg (f i))
    · intro i _; apply le_of_eq; rw [mul_pow, sq_abs]; ring
  rw [hprob, one_mul] at hcs
  have hnonneg : 0 ≤ ∑ i, w i * |f i| :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (abs_nonneg (f i))
  nlinarith

private theorem weighted_abs_eq_twice_positive_part {Ω : Type*} [Fintype Ω]
    (w z : Ω → ℝ) (hzero : ∑ i, w i * z i = 0) :
    ∑ i, w i * |z i| = 2 * ∑ i, w i * max (z i) 0 := by
  calc
    ∑ i, w i * |z i| = (∑ i, w i * |z i|) + ∑ i, w i * z i := by rw [hzero, add_zero]
    _ = ∑ i, (w i * |z i| + w i * z i) := by rw [Finset.sum_add_distrib]
    _ = ∑ i, 2 * (w i * max (z i) 0) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : 0 ≤ z i
        · rw [abs_of_nonneg hi, max_eq_left hi]; ring
        · have hi' : z i ≤ 0 := (lt_of_not_ge hi).le
          rw [abs_of_nonpos hi', max_eq_right hi']; ring
    _ = 2 * ∑ i, w i * max (z i) 0 := by rw [Finset.mul_sum]

private theorem finite_one_sided_coupling_bound {Ω : Type*} [Fintype Ω]
    (w U V : Ω → ℝ) (m σ a : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hprob : ∑ i, w i = 1)
    (hsame : ∀ φ : ℝ → ℝ, ∑ i, w i * φ (U i) = ∑ i, w i * φ (V i))
    (hσ : 0 ≤ σ) (ha : 0 ≤ a)
    (hvariance : ∑ i, w i * (U i - m) ^ 2 = σ ^ 2)
    (hstep : ∀ i, w i ≠ 0 → V i - U i ≤ a) :
    ∑ i, w i * (U i - V i) ^ 2 ≤ 8 * a * σ := by
  let z : Ω → ℝ := fun i => couplingPotential m (V i) - couplingPotential m (U i)
  have hz : ∑ i, w i * z i = 0 := by
    simp only [z, mul_sub, Finset.sum_sub_distrib]
    rw [hsame (couplingPotential m), sub_self]
  have habs := weighted_abs_eq_twice_positive_part w z hz
  have hU : ∑ i, w i * |U i - m| ≤ σ :=
    weighted_abs_le_of_second_moment w (fun i => U i - m) σ hw hprob hσ hvariance.le
  have hV : ∑ i, w i * |V i - m| ≤ σ := by
    rw [← hsame (fun t => |t - m|)]
    exact hU
  have hpositive : ∑ i, w i * max (z i) 0 ≤ a * σ := by
    calc
      ∑ i, w i * max (z i) 0 ≤ ∑ i, w i * (a / 2 * (|U i - m| + |V i - m|)) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : w i = 0
        · simp only [hi, zero_mul, le_refl]
        · exact mul_le_mul_of_nonneg_left
            (max_couplingPotential_increment_le m a (U i) (V i) ha (hstep i hi)) (hw i)
      _ = a / 2 * ((∑ i, w i * |U i - m|) + ∑ i, w i * |V i - m|) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _; ring
      _ ≤ a / 2 * (σ + σ) :=
        mul_le_mul_of_nonneg_left (add_le_add hU hV) (div_nonneg ha (by norm_num))
      _ = a * σ := by ring
  have hsquare : ∑ i, w i * (U i - V i) ^ 2 ≤ 4 * ∑ i, w i * |z i| := by
    calc
      ∑ i, w i * (U i - V i) ^ 2 ≤ ∑ i, w i * (4 * |z i|) := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (hw i)
        dsimp only [z]
        rw [abs_sub_comm]
        exact sq_sub_le_four_mul_abs_potential_sub m (U i) (V i)
      _ = 4 * ∑ i, w i * |z i| := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  calc
    ∑ i, w i * (U i - V i) ^ 2 ≤ 4 * ∑ i, w i * |z i| := hsquare
    _ = 8 * ∑ i, w i * max (z i) 0 := by rw [habs]; ring
    _ ≤ 8 * (a * σ) := mul_le_mul_of_nonneg_left hpositive (by norm_num)
    _ = 8 * a * σ := by ring

private theorem binomialDenominator_pos (n : ℕ) : 0 < (2 : ℝ) ^ n :=
  pow_pos (by norm_num) n

private theorem binomialDenominator_ne_zero (n : ℕ) : (2 : ℝ) ^ n ≠ 0 :=
  ne_of_gt (binomialDenominator_pos n)

private theorem sum_choose_range (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ)) = (2 : ℝ) ^ n := by
  exact_mod_cast Nat.sum_range_choose n

private theorem sum_choose_succ (n : ℕ) (f : ℕ → ℝ) :
    (∑ k ∈ Finset.range (n + 2), ((n + 1).choose k : ℝ) * f k) =
      (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * f k) +
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * f (k + 1) :=
  Finset.sum_choose_succ_mul (fun k _ => f k) n

private theorem sum_choose_mul_index_range (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (k : ℝ)) =
      (n : ℝ) * (2 : ℝ) ^ n / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [sum_choose_succ]
      simp_rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      rw [Finset.sum_add_distrib, ih, sum_choose_range]
      simp only [pow_succ]; ring

private theorem sum_choose_mul_index_sq_range (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (k : ℝ) ^ 2) =
      (n : ℝ) * ((n : ℝ) + 1) * (2 : ℝ) ^ n / 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [sum_choose_succ]
      have hshift :
          (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2) =
            (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (k : ℝ) ^ 2) +
              2 * (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (k : ℝ)) +
              ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro k _; push_cast; ring
      rw [hshift, ih, sum_choose_mul_index_range, sum_choose_range]
      simp only [pow_succ, Nat.cast_add, Nat.cast_one]; ring

private theorem sum_choose_centered_sq_range (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * ((k : ℝ) - (n : ℝ) / 2) ^ 2) =
      (n : ℝ) * (2 : ℝ) ^ n / 4 := by
  calc
    _ = (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (k : ℝ) ^ 2) -
          (n : ℝ) * (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (k : ℝ)) +
          ((n : ℝ) ^ 2 / 4) * (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro k _; ring
    _ = _ := by
        rw [sum_choose_mul_index_sq_range, sum_choose_mul_index_range, sum_choose_range]; ring

private theorem sum_choose (n : ℕ) :
    (∑ k : Fin (n + 1), (n.choose k.val : ℝ)) = (2 : ℝ) ^ n := by
  rw [Fin.sum_univ_eq_sum_range (fun k => (n.choose k : ℝ))]
  exact sum_choose_range n

private theorem sum_choose_centered_sq (n : ℕ) :
    (∑ k : Fin (n + 1), (n.choose k.val : ℝ) * ((k.val : ℝ) - (n : ℝ) / 2) ^ 2) =
      (n : ℝ) * (2 : ℝ) ^ n / 4 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => (n.choose k : ℝ) * ((k : ℝ) - (n : ℝ) / 2) ^ 2)]
  exact sum_choose_centered_sq_range n

private def binomialWeight (n : ℕ) (k : Fin (n + 1)) : ℝ :=
  (n.choose k.val : ℝ) / (2 : ℝ) ^ n

private theorem sum_binomialWeight (n : ℕ) : (∑ k : Fin (n + 1), binomialWeight n k) = 1 := by
  unfold binomialWeight
  rw [← Finset.sum_div, sum_choose, div_self (binomialDenominator_ne_zero n)]

private theorem binomialWeight_variance (n : ℕ) :
    (∑ k : Fin (n + 1), binomialWeight n k * ((k.val : ℝ) - (n : ℝ) / 2) ^ 2) = (n : ℝ) / 4 := by
  unfold binomialWeight
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div, sum_choose_centered_sq]
  field_simp [binomialDenominator_ne_zero n]

private theorem binomialWeight_reflect (n : ℕ) (φ : ℝ → ℝ) :
    (∑ k : Fin (n + 1), binomialWeight n k * φ ((n : ℝ) - (k.val : ℝ))) =
      ∑ k : Fin (n + 1), binomialWeight n k * φ (k.val : ℝ) := by
  have h := Equiv.sum_comp (Fin.revPerm (n := n + 1))
    (fun k : Fin (n + 1) => binomialWeight n k * φ (k.val : ℝ))
  change (∑ k : Fin (n + 1), binomialWeight n k.rev * φ (k.rev.val : ℝ)) = _ at h
  have hrev : ∀ k : Fin (n + 1), binomialWeight n k.rev = binomialWeight n k := fun k => by
    unfold binomialWeight
    rw [Fin.val_rev, Nat.add_sub_add_right, Nat.choose_symm (Nat.le_of_lt_succ k.isLt)]
  have hidx : ∀ k : Fin (n + 1), (k.rev.val : ℝ) = (n : ℝ) - (k.val : ℝ) := fun k => by
    rw [Fin.val_rev, Nat.add_sub_add_right, Nat.cast_sub (Nat.le_of_lt_succ k.isLt)]
  simpa only [hrev, hidx] using h

private def normalizedPairWeight {α β : Type*} (B : α → β → ℝ) (Z : ℝ) (t : α × β) : ℝ :=
  B t.1 t.2 / Z

private theorem normalizedPairWeight_expect_fst {α β : Type*} [Fintype α] [Fintype β]
    (B : α → β → ℝ) (Z : ℝ) (φ : α → ℝ) :
    (∑ t : α × β, normalizedPairWeight B Z t * φ t.1) =
      ∑ r : α, ((∑ s : β, B r s) / Z) * φ r := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  simp only [normalizedPairWeight]
  rw [← Finset.sum_mul, ← Finset.sum_div]

private theorem normalizedPairWeight_expect_snd {α β : Type*} [Fintype α] [Fintype β]
    (B : α → β → ℝ) (Z : ℝ) (φ : β → ℝ) :
    (∑ t : α × β, normalizedPairWeight B Z t * φ t.2) =
      ∑ s : β, ((∑ r : α, B r s) / Z) * φ s := by
  rw [Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro s _
  simp only [normalizedPairWeight]
  rw [← Finset.sum_mul, ← Finset.sum_div]

private theorem binomial_block_coupling_bound
    (n d : ℕ) (B : Fin (n + 1) → Fin (n + 1) → ℝ)
    (hB : ∀ r s, 0 ≤ B r s)
    (hrow : ∀ r, (∑ s : Fin (n + 1), B r s) = (n.choose r.val : ℝ))
    (hcol : ∀ s, (∑ r : Fin (n + 1), B r s) = (n.choose s.val : ℝ))
    (hvanish : ∀ r s, r.val + s.val < n - d → B r s = 0) :
    (∑ r : Fin (n + 1), ∑ s : Fin (n + 1),
      ((s.val : ℝ) + (r.val : ℝ) - (n : ℝ)) ^ 2 * B r s) ≤
        4 * (d : ℝ) * Real.sqrt (n : ℝ) * (2 : ℝ) ^ n := by
  let w : Fin (n + 1) × Fin (n + 1) → ℝ := normalizedPairWeight B ((2 : ℝ) ^ n)
  let U : Fin (n + 1) × Fin (n + 1) → ℝ := fun t => (t.2.val : ℝ)
  let V : Fin (n + 1) × Fin (n + 1) → ℝ := fun t => (n : ℝ) - (t.1.val : ℝ)
  have hU (φ : ℝ → ℝ) :
      (∑ t : Fin (n + 1) × Fin (n + 1), w t * φ (U t)) =
        ∑ s : Fin (n + 1), binomialWeight n s * φ (s.val : ℝ) := by
    simpa only [w, U, hcol, binomialWeight] using
      normalizedPairWeight_expect_snd B ((2 : ℝ) ^ n) (fun s => φ (s.val : ℝ))
  have hV (φ : ℝ → ℝ) :
      (∑ t : Fin (n + 1) × Fin (n + 1), w t * φ (V t)) =
        ∑ r : Fin (n + 1), binomialWeight n r * φ ((n : ℝ) - (r.val : ℝ)) := by
    simpa only [w, V, hrow, binomialWeight] using
      normalizedPairWeight_expect_fst B ((2 : ℝ) ^ n) (fun r => φ ((n : ℝ) - (r.val : ℝ)))
  have hw : ∀ t, 0 ≤ w t := fun t => div_nonneg (hB t.1 t.2) (binomialDenominator_pos n).le
  have hprob : (∑ t, w t) = 1 := by
    simpa only [mul_one, sum_binomialWeight] using hU (fun _ => 1)
  have hsame : ∀ φ : ℝ → ℝ, (∑ t, w t * φ (U t)) = ∑ t, w t * φ (V t) := fun φ => by
    rw [hU, hV, binomialWeight_reflect]
  have hsigma_sq : (Real.sqrt (n : ℝ) / 2) ^ 2 = (n : ℝ) / 4 := by
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; norm_num
  have hvariance : (∑ t, w t * (U t - (n : ℝ) / 2) ^ 2) = (Real.sqrt (n : ℝ) / 2) ^ 2 := by
    rw [hU (fun z => (z - (n : ℝ) / 2) ^ 2), binomialWeight_variance, hsigma_sq]
  have hstep : ∀ t, w t ≠ 0 → V t - U t ≤ (d : ℝ) := by
    rintro ⟨r, s⟩ ht
    have hnonzero : B r s ≠ 0 := by
      intro hz
      exact ht (by simp only [w, normalizedPairWeight, hz, zero_div])
    have hnat : n - d ≤ r.val + s.val :=
      Nat.le_of_not_gt fun hlt => hnonzero (hvanish r s hlt)
    have hnat' : n ≤ r.val + s.val + d := by omega
    have hreal : (n : ℝ) ≤ (r.val : ℝ) + (s.val : ℝ) + (d : ℝ) := by exact_mod_cast hnat'
    dsimp only [U, V]; linarith
  have hbound := finite_one_sided_coupling_bound w U V
    ((n : ℝ) / 2) (Real.sqrt (n : ℝ) / 2) (d : ℝ)
    hw hprob hsame (div_nonneg (Real.sqrt_nonneg _) (by norm_num))
    (Nat.cast_nonneg d) hvariance hstep
  calc
    _ = (2 : ℝ) ^ n * (∑ t, w t * (U t - V t) ^ 2) := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro r _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro s _
      dsimp only [w, U, V, normalizedPairWeight]
      field_simp [binomialDenominator_ne_zero n]; ring
    _ ≤ (2 : ℝ) ^ n * (8 * (d : ℝ) * (Real.sqrt (n : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_left hbound (binomialDenominator_pos n).le
    _ = 4 * (d : ℝ) * Real.sqrt (n : ℝ) * (2 : ℝ) ^ n := by ring

private theorem hsNormSq_centeredGrading_anticommutator_le_of_trace {ι : Type*}
    [Fintype ι] [DecidableEq ι] (n d : ℕ) (P : Fin (n + 1) → Matrix ι ι ℂ)
    (hP : OrthogonalProjectionFamily P) (H : Matrix ι ι ℂ)
    (hleft : H.conjTranspose * H = 1) (hright : H * H.conjTranspose = 1)
    (htrace : ∀ k, (Matrix.trace (P k)).re = (n.choose k.val : ℝ))
    (hvanish : ∀ r s, r.val + s.val < n - d → P s * H * P r = 0) :
    hsNormSq (centeredGrading P * H + H * centeredGrading P) ≤
      4 * (d : ℝ) * Real.sqrt (n : ℝ) * (2 : ℝ) ^ n := by
  have hmult : ∀ k, hsNormSq (P k) = (n.choose k.val : ℝ) := fun k => by
    rw [hsNormSq_projection (P k) (hP.conjTranspose_eq k) (hP.idempotent k), htrace]
  rw [hsNormSq_centered_anticommutator hP H]
  apply binomial_block_coupling_bound n d (fun r s => hsNormSq (P s * H * P r))
  · intro _ _; exact hsNormSq_nonneg _
  · intro r; rw [sum_hsNormSq_blocks_column hP H r hleft, hmult]
  · intro s; rw [sum_hsNormSq_blocks_row hP H s hright, hmult]
  · intro r s hrs; rw [hvanish r s hrs, hsNormSq_zero]

/-! ## 4. Walsh Characters, General Polynomial Degree, and Diagonal Multipliers -/

private def walshChar {n : ℕ} (S : Finset (Fin n)) (x : Cube n) : ℂ :=
  ∏ i ∈ S, (cubeCoord x i : ℂ)

private theorem walshChar_eq_prod_univ {n : ℕ} (S : Finset (Fin n)) (x : Cube n) :
    walshChar S x = ∏ i : Fin n, if i ∈ S then (cubeCoord x i : ℂ) else 1 :=
  (Fintype.prod_ite_mem S (fun i => (cubeCoord x i : ℂ))).symm

@[simp] private theorem star_walshChar {n : ℕ} (S : Finset (Fin n)) (x : Cube n) :
    star (walshChar S x) = walshChar S x := by
  simp [walshChar]

private theorem walshChar_mul {n : ℕ} (S T : Finset (Fin n)) (x : Cube n) :
    walshChar S x * walshChar T x = walshChar (S ∆ T) x := by
  classical
  simp only [walshChar_eq_prod_univ, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;>
    cases hx : x i <;> simp [Finset.mem_symmDiff, hS, hT, cubeCoord, hx]

private theorem walshChar_univ_mul {n : ℕ} (S : Finset (Fin n)) (x : Cube n) :
    walshChar Finset.univ x * walshChar S x = walshChar (Finset.univ \ S) x := by
  rw [walshChar_mul]
  congr 1; ext i; simp [Finset.mem_symmDiff]

private theorem sum_walshChar {n : ℕ} (S : Finset (Fin n)) :
    (∑ x : Cube n, walshChar S x) = if S = ∅ then (2 : ℂ) ^ n else 0 := by
  classical
  have hc (b : Bool) : ((if b then (1 : ℝ) else -1 : ℝ) : ℂ) =
      (if b then (1 : ℂ) else -1) := by cases b <;> simp
  simp_rw [walshChar_eq_prod_univ, cubeCoord, hc]
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) =>
    if i ∈ S then (if b then (1 : ℂ) else -1) else 1)]
  by_cases hS : S = ∅
  · subst S; simp
  · rw [ite_eq_right hS]
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]

private theorem walshChar_orthogonality {n : ℕ} (S T : Finset (Fin n)) :
    (∑ x : Cube n, star (walshChar S x) * walshChar T x) =
      if S = T then (2 : ℂ) ^ n else 0 := by
  simp_rw [star_walshChar, walshChar_mul]
  rw [sum_walshChar]; simp

private def walshCoefficientLinear {n : ℕ} (S : Finset (Fin n)) : (Cube n → ℂ) →ₗ[ℂ] ℂ where
  toFun f := ∑ x, star (walshChar S x) * f x
  map_add' f g := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by simp [Finset.mul_sum, mul_left_comm]

private theorem walshChar_linearIndependent (n : ℕ) :
    LinearIndependent ℂ (walshChar (n := n)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc S
  have h := congrArg (walshCoefficientLinear S) hc
  have hchar : ∀ T : Finset (Fin n),
      walshCoefficientLinear S (walshChar T) = if S = T then (2 : ℂ) ^ n else 0 :=
    walshChar_orthogonality S
  have h' : c S * (2 : ℂ) ^ n = 0 := by
    simpa only [map_sum, map_smul, hchar, map_zero, smul_eq_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true] using h
  exact (mul_eq_zero.mp h').resolve_right (pow_ne_zero _ (by norm_num))

private theorem walsh_index_card (n : ℕ) :
    Fintype.card (Finset (Fin n)) = Module.finrank ℂ (Cube n → ℂ) := by
  simp [Module.finrank_fintype_fun_eq_card, Fintype.card_finset, Cube]

private def fourierSpace (n k : ℕ) : Submodule ℂ (Cube n → ℂ) :=
  Submodule.span ℂ (walshChar '' {S : Finset (Fin n) | S.card ≤ k})

private theorem fourierSpace_mono (n : ℕ) : Monotone (fourierSpace n) := by
  intro k l hkl
  apply Submodule.span_mono
  rintro f ⟨S, hS, rfl⟩
  exact ⟨S, hS.trans hkl, rfl⟩

private theorem fourierSpace_eq_top {n k : ℕ} (hk : n ≤ k) : fourierSpace n k = ⊤ := by
  apply top_unique
  rw [← (walshChar_linearIndependent n).span_eq_top_of_card_eq_finrank (walsh_index_card n)]
  apply Submodule.span_mono
  rintro f ⟨S, rfl⟩
  have hS : S.card ≤ n := by simpa using S.card_le_univ
  exact ⟨S, hS.trans hk, rfl⟩

private def fourierEuclideanSpace (n k : ℕ) : Submodule ℂ (EuclideanSpace ℂ (Cube n)) :=
  (fourierSpace n k).map (WithLp.linearEquiv 2 ℂ (Cube n → ℂ)).symm.toLinearMap

private theorem mem_fourierEuclideanSpace {n k : ℕ} (f : EuclideanSpace ℂ (Cube n)) :
    f ∈ fourierEuclideanSpace n k ↔ (fun x => f x) ∈ fourierSpace n k := by
  change f ∈ (fourierSpace n k).map (WithLp.linearEquiv 2 ℂ (Cube n → ℂ)).symm.toLinearMap ↔ _
  rw [Submodule.mem_map_equiv]
  rfl

private def fourierFlag (n : ℕ) : ℕ → Submodule ℂ (EuclideanSpace ℂ (Cube n))
  | 0 => ⊥
  | k + 1 => fourierEuclideanSpace n k

private theorem fourierFlag_mono (n : ℕ) : Monotone (fourierFlag n) := by
  intro k l hkl
  cases k with
  | zero => exact bot_le
  | succ k =>
      cases l with
      | zero => omega
      | succ l => exact Submodule.map_mono (fourierSpace_mono n (Nat.le_of_succ_le_succ hkl))

private theorem fourierFlag_top (n : ℕ) : fourierFlag n (n + 1) = ⊤ := by
  change (fourierSpace n n).map (WithLp.linearEquiv 2 ℂ (Cube n → ℂ)).symm.toLinearMap = ⊤
  rw [fourierSpace_eq_top le_rfl, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr (WithLp.linearEquiv 2 ℂ (Cube n → ℂ)).symm.surjective

private theorem card_finset_card_le (n k : ℕ) :
    Fintype.card {S : Finset (Fin n) // S.card ≤ k} =
      ∑ j ∈ Finset.range (k + 1), n.choose j := by
  classical
  let e : {S : Finset (Fin n) // S.card ≤ k} ≃
      (Σ j : Fin (k + 1), {S : Finset (Fin n) // S.card = j.val}) :=
    { toFun := fun S => ⟨⟨S.val.card, Nat.lt_succ_of_le S.property⟩, ⟨S.val, rfl⟩⟩
      invFun := fun a => ⟨a.2.val, by rw [a.2.property]; exact Nat.le_of_lt_succ a.1.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨j, _⟩, ⟨_, hS⟩⟩ => by dsimp at hS; subst j; rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_finset_len, Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range _ _

private theorem fourierSpace_finrank (n k : ℕ) :
    Module.finrank ℂ (fourierSpace n k) = ∑ j ∈ Finset.range (k + 1), n.choose j := by
  classical
  rw [fourierSpace, Set.image_eq_range]
  calc
    _ = Fintype.card {S : Finset (Fin n) // S.card ≤ k} :=
      finrank_span_eq_card ((walshChar_linearIndependent n).comp
        (Subtype.val : {S : Finset (Fin n) // S.card ≤ k} → Finset (Fin n)) Subtype.val_injective)
    _ = _ := card_finset_card_le n k

private theorem fourierFlag_finrank (n k : ℕ) :
    Module.finrank ℂ (fourierFlag n k) = ∑ j ∈ Finset.range k, n.choose j := by
  cases k with
  | zero =>
      rw [fourierFlag, finrank_bot]
      simp
  | succ k =>
      change Module.finrank ℂ
        ((fourierSpace n k).map (WithLp.linearEquiv 2 ℂ (Cube n → ℂ)).symm.toLinearMap) = _
      rw [(WithLp.linearEquiv 2 ℂ (Cube n → ℂ)).symm.finrank_map_eq, fourierSpace_finrank]

private theorem fourierFlag_finrank_add (n k : ℕ) :
    Module.finrank ℂ (fourierFlag n k) + n.choose k = Module.finrank ℂ (fourierFlag n (k + 1)) := by
  simp only [fourierFlag_finrank]
  exact (Finset.sum_range_succ (fun j => n.choose j) k).symm

/-- On `{-1, 1}`, any power reduces modulo 2 to either the coordinate itself or `1`. -/
private theorem cubeCoord_pow_mod_two {n : ℕ} (x : Cube n) (i : Fin n) (k : ℕ) :
    (cubeCoord x i) ^ k = if k % 2 = 1 then cubeCoord x i else 1 := by
  rcases cubeCoord_cases x i with h | h <;> rw [h]
  · simp
  · rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hmod : (m + m) % 2 ≠ 1 := by omega
      rw [ite_eq_right hmod, ← two_mul, pow_mul]; norm_num
    · have hmod : (2 * m + 1) % 2 = 1 := by omega
      rw [ite_eq_left hmod, pow_add, pow_mul]; norm_num

private theorem monomial_support_card_le_totalDegree {n : ℕ} {p : MvPolynomial (Fin n) ℝ}
    {m : Fin n →₀ ℕ} (hm : m ∈ p.support) : m.support.card ≤ p.totalDegree := by
  calc
    m.support.card = ∑ _i ∈ m.support, 1 := Finset.card_eq_sum_ones _
    _ ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum fun i hi =>
        Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
    _ ≤ p.totalDegree := MvPolynomial.le_totalDegree hm

private theorem walshChar_mem_fourierSpace {n d : ℕ} {S : Finset (Fin n)} (hS : S.card ≤ d) :
    walshChar S ∈ fourierSpace n d :=
  Submodule.subset_span ⟨S, hS, rfl⟩

/-- **General (non-multilinear) polynomial bridge:** EVERY real polynomial `p` of `totalDegree ≤ d`
restricts on `{-1, 1}^n` to a function in `fourierSpace n d`, via `x_i^k = x_i^{k mod 2}`. -/
private theorem polynomialValue_mem_fourierSpace {n d : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hd : p.totalDegree ≤ d) :
    (fun x => (polynomialValue p x : ℂ)) ∈ fourierSpace n d := by
  classical
  have hval : ∀ x : Cube n,
      (polynomialValue p x : ℂ) =
        ∑ m ∈ p.support,
          ((p.coeff m : ℝ) : ℂ) * walshChar (m.support.filter fun i => m i % 2 = 1) x := by
    intro x
    unfold polynomialValue
    rw [MvPolynomial.eval_eq, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [Complex.ofReal_mul, Complex.ofReal_prod]
    congr 1
    rw [walshChar, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i _
    rw [cubeCoord_pow_mod_two]
    by_cases h : m i % 2 = 1 <;> simp [h]
  have hsum :
      (∑ m ∈ p.support,
        ((p.coeff m : ℝ) : ℂ) • walshChar (m.support.filter fun i => m i % 2 = 1)) ∈
        fourierSpace n d := by
    apply Submodule.sum_mem
    intro m hm
    have hcard : (m.support.filter fun i => m i % 2 = 1).card ≤ d :=
      (Finset.card_filter_le _ _).trans ((monomial_support_card_le_totalDegree hm).trans hd)
    exact Submodule.smul_mem _ _ (walshChar_mem_fourierSpace hcard)
  convert hsum using 1
  ext x
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hval x

private theorem fourierSpace_star {n d : ℕ} {a : Cube n → ℂ} (ha : a ∈ fourierSpace n d) :
    star a ∈ fourierSpace n d := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
      obtain ⟨S, hS, rfl⟩ := ha
      have hstar : star (walshChar S) = walshChar S := funext fun x => star_walshChar S x
      rw [hstar]
      exact walshChar_mem_fourierSpace hS
  | zero => simpa only [star_zero] using (fourierSpace n d).zero_mem
  | add _ _ _ _ ha hb => simpa only [star_add] using (fourierSpace n d).add_mem ha hb
  | smul c _ _ ha => simpa only [star_smul] using (fourierSpace n d).smul_mem (star c) ha

private theorem fourierSpace_mul {n r s : ℕ} {a b : Cube n → ℂ}
    (ha : a ∈ fourierSpace n r) (hb : b ∈ fourierSpace n s) :
    a * b ∈ fourierSpace n (r + s) := by
  classical
  induction ha, hb using Submodule.span_induction₂ with
  | mem_mem _ _ ha hb =>
      obtain ⟨S, hS, rfl⟩ := ha
      obtain ⟨T, hT, rfl⟩ := hb
      have hST : (S ∆ T).card ≤ r + s :=
        (Finset.card_le_card Finset.symmDiff_subset_union).trans
          ((Finset.card_union_le S T).trans (Nat.add_le_add hS hT))
      convert walshChar_mem_fourierSpace hST using 1
      ext x; exact walshChar_mul S T x
  | zero_left _ _ => simp
  | zero_right _ _ => simp
  | add_left _ _ _ _ _ _ ha hb =>
      simpa only [add_mul] using (fourierSpace n (r + s)).add_mem ha hb
  | add_right _ _ _ _ _ _ ha hb =>
      simpa only [mul_add] using (fourierSpace n (r + s)).add_mem ha hb
  | smul_left c _ _ _ _ hab =>
      simpa only [smul_mul_assoc] using (fourierSpace n (r + s)).smul_mem c hab
  | smul_right c _ _ _ _ hab =>
      simpa only [mul_smul_comm] using (fourierSpace n (r + s)).smul_mem c hab

private theorem fourierSpace_conj_mul {n r s : ℕ} {a b : Cube n → ℂ}
    (ha : a ∈ fourierSpace n r) (hb : b ∈ fourierSpace n s) :
    (fun x => star (b x) * a x) ∈ fourierSpace n (r + s) := by
  simpa only [Nat.add_comm, Pi.mul_def, Pi.star_def] using
    fourierSpace_mul (fourierSpace_star hb) ha

private theorem cubeCoord_mul_mem_fourierSpace {n r : ℕ} {a : Cube n → ℂ}
    (ha : a ∈ fourierSpace n r) (i : Fin n) :
    (fun x => (cubeCoord x i : ℂ) * a x) ∈ fourierSpace n (r + 1) := by
  have hi : walshChar {i} ∈ fourierSpace n 1 := walshChar_mem_fourierSpace (by simp)
  have h := fourierSpace_mul hi ha
  rw [Nat.add_comm] at h
  convert h using 1
  ext x; simp only [Pi.mul_apply, walshChar, Finset.prod_singleton]

private def fourierSpaceFrom (n k : ℕ) : Submodule ℂ (Cube n → ℂ) :=
  Submodule.span ℂ (walshChar '' {S : Finset (Fin n) | k ≤ S.card})

private theorem walshChar_mem_fourierSpaceFrom {n d : ℕ} {S : Finset (Fin n)} (hS : d ≤ S.card) :
    walshChar S ∈ fourierSpaceFrom n d :=
  Submodule.subset_span ⟨S, hS, rfl⟩

private theorem parity_mul_mem_fourierSpaceFrom {n d : ℕ} {a : Cube n → ℂ}
    (ha : a ∈ fourierSpace n d) :
    (fun x => walshChar Finset.univ x * a x) ∈ fourierSpaceFrom n (n - d) := by
  classical
  change walshChar Finset.univ * a ∈ fourierSpaceFrom n (n - d)
  induction ha using Submodule.span_induction with
  | mem _ ha =>
      obtain ⟨S, hS, rfl⟩ := ha
      have hSc : n - d ≤ (Finset.univ \ S).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S)]
        simpa using Nat.sub_le_sub_left hS n
      convert walshChar_mem_fourierSpaceFrom hSc using 1
      ext x; exact walshChar_univ_mul S x
  | zero => simp
  | add _ _ _ _ ha hb =>
      simpa only [mul_add] using (fourierSpaceFrom n (n - d)).add_mem ha hb
  | smul c _ _ ha =>
      simpa only [mul_smul_comm] using (fourierSpaceFrom n (n - d)).smul_mem c ha

private theorem sum_mul_eq_zero_of_fourier_separated {n r s : ℕ} {a b : Cube n → ℂ}
    (ha : a ∈ fourierSpace n r) (hb : b ∈ fourierSpaceFrom n s) (hrs : r < s) :
    (∑ x : Cube n, a x * b x) = 0 := by
  classical
  induction ha, hb using Submodule.span_induction₂ with
  | mem_mem _ _ ha hb =>
      obtain ⟨S, hS, rfl⟩ := ha
      obtain ⟨T, hT, rfl⟩ := hb
      have hne : S ≠ T := fun h => by subst T; exact (not_lt_of_ge (hT.trans hS)) hrs
      simpa only [star_walshChar, ite_eq_right hne] using walshChar_orthogonality S T
  | zero_left _ _ => simp
  | zero_right _ _ => simp
  | add_left _ _ _ _ _ _ ha hb =>
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ha, hb, add_zero]
  | add_right _ _ _ _ _ _ ha hb =>
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ha, hb, add_zero]
  | smul_left c _ _ _ _ hab =>
      simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_zero] using
        congrArg (fun z : ℂ => c * z) hab
  | smul_right c _ _ _ _ hab =>
      simpa only [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum, mul_zero] using
        congrArg (fun z : ℂ => c * z) hab

private def signMatrix {n : ℕ} (h : Cube n → ℝ) : Matrix (Cube n) (Cube n) ℂ :=
  Matrix.diagonal fun x => (h x : ℂ)

private def coordinateSignMatrix {n : ℕ} (i : Fin n) : Matrix (Cube n) (Cube n) ℂ :=
  signMatrix fun x => cubeCoord x i

private theorem signMatrix_conjTranspose {n : ℕ} (h : Cube n → ℝ) :
    (signMatrix h).conjTranspose = signMatrix h := by
  simp [signMatrix, Matrix.diagonal_conjTranspose]

private theorem signMatrix_mul_self {n : ℕ} (h : Cube n → ℝ) (hh : ∀ x, h x = 1 ∨ h x = -1) :
    signMatrix h * signMatrix h = 1 := by
  classical
  rw [signMatrix, Matrix.diagonal_mul_diagonal]
  have hs : (fun x => (h x : ℂ) * (h x : ℂ)) = fun _ : Cube n => (1 : ℂ) := by
    funext x; rcases hh x with hx | hx <;> simp [hx]
  rw [hs, Matrix.diagonal_one]

private theorem signMatrix_conjTranspose_mul {n : ℕ} (h : Cube n → ℝ)
    (hh : ∀ x, h x = 1 ∨ h x = -1) :
    (signMatrix h).conjTranspose * signMatrix h = 1 := by
  rw [signMatrix_conjTranspose, signMatrix_mul_self h hh]

private theorem signMatrix_mul_conjTranspose {n : ℕ} (h : Cube n → ℝ)
    (hh : ∀ x, h x = 1 ∨ h x = -1) :
    signMatrix h * (signMatrix h).conjTranspose = 1 := by
  rw [signMatrix_conjTranspose, signMatrix_mul_self h hh]

private theorem coordinateSignMatrix_unitary {n : ℕ} (i : Fin n) :
    coordinateSignMatrix i ∈ Matrix.unitaryGroup (Cube n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change coordinateSignMatrix i * (coordinateSignMatrix i).conjTranspose = 1
  exact signMatrix_mul_conjTranspose _ fun x => cubeCoord_cases x i

private def signMultiplier {n : ℕ} (h : Cube n → ℝ) :
    EuclideanSpace ℂ (Cube n) →L[ℂ] EuclideanSpace ℂ (Cube n) :=
  Matrix.toEuclideanCLM (n := Cube n) (𝕜 := ℂ) (signMatrix h)

private def coordinateMultiplier {n : ℕ} (i : Fin n) :
    EuclideanSpace ℂ (Cube n) →L[ℂ] EuclideanSpace ℂ (Cube n) :=
  signMultiplier fun x => cubeCoord x i

private theorem signMultiplier_apply {n : ℕ} (h : Cube n → ℝ)
    (v : EuclideanSpace ℂ (Cube n)) (x : Cube n) :
    signMultiplier h v x = (h x : ℂ) * v x := by
  change (signMatrix h *ᵥ fun y => v y) x = _
  simp [signMatrix, Matrix.mulVec_diagonal]

private theorem coordinateMultiplier_isSelfAdjoint {n : ℕ} (i : Fin n) :
    IsSelfAdjoint (coordinateMultiplier i) := by
  change star (Matrix.toEuclideanCLM (n := Cube n) (𝕜 := ℂ) (coordinateSignMatrix i)) =
    Matrix.toEuclideanCLM (n := Cube n) (𝕜 := ℂ) (coordinateSignMatrix i)
  rw [← map_star]
  congr 1
  exact signMatrix_conjTranspose _

private theorem coordinateMultiplier_fourierFlag_shift {n : ℕ} (i : Fin n) :
    ∀ k (a : EuclideanSpace ℂ (Cube n)), a ∈ fourierFlag n k →
      coordinateMultiplier i a ∈ fourierFlag n (k + 1) := by
  intro k a ha
  cases k with
  | zero =>
      have ha0 : a = 0 := by simpa [fourierFlag] using ha
      simp [ha0]
  | succ k =>
      apply (mem_fourierEuclideanSpace _).2
      simpa only [coordinateMultiplier, signMultiplier_apply] using
        cubeCoord_mul_mem_fourierSpace ((mem_fourierEuclideanSpace _).1 ha) i

/-! ## 5. Weighted Orthogonal Grading, Tridiagonal Commutator, and Edge Recovery -/

section WeightedGradingSection

private def flagLayer {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (K : ℕ → Submodule 𝕜 E) (k : ℕ) : Submodule 𝕜 E :=
  K (k + 1) ⊓ (K k)ᗮ

private def flagProjection {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] (K : ℕ → Submodule 𝕜 E) (k : ℕ) :
    E →L[𝕜] E :=
  (flagLayer K k).starProjection

private theorem flagLayer_sup_prev {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    (K : ℕ → Submodule 𝕜 E) (hK : Monotone K) (k : ℕ) :
    K k ⊔ flagLayer K k = K (k + 1) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  simpa only [flagLayer, inf_comm] using
    Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection (hK (Nat.le_succ k))

private theorem flagLayer_finrank_add {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    (K : ℕ → Submodule 𝕜 E) (hK : Monotone K) (k : ℕ) :
    Module.finrank 𝕜 (K k) + Module.finrank 𝕜 (flagLayer K k) = Module.finrank 𝕜 (K (k + 1)) := by
  change Module.finrank 𝕜 (K k) + Module.finrank 𝕜 (K (k + 1) ⊓ (K k)ᗮ : Submodule 𝕜 E) = _
  rw [inf_comm]
  exact Submodule.finrank_add_inf_finrank_orthogonal (hK (Nat.le_succ k))

private theorem flagLayer_isOrtho {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (K : ℕ → Submodule 𝕜 E) (hK : Monotone K)
    {r s : ℕ} (hrs : r ≠ s) : flagLayer K r ⟂ flagLayer K s := by
  have hlt : ∀ {a b : ℕ}, a < b → flagLayer K a ⟂ flagLayer K b := fun hab =>
    Submodule.IsOrtho.symm (inf_le_right.trans (Submodule.orthogonal_le (inf_le_left.trans (hK hab))))
  rcases lt_or_gt_of_ne hrs with h | h
  · exact hlt h
  · exact (hlt h).symm

private theorem sum_flagProjection {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    (K : ℕ → Submodule 𝕜 E) (hK : Monotone K) (hzero : K 0 = ⊥) (n : ℕ) (htop : K (n + 1) = ⊤) :
    (∑ k : Fin (n + 1), flagProjection K k.val) = 1 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  have hiSup : (⨆ k : Fin (n + 1), flagLayer K k.val) = ⊤ := by
    let S := ⨆ k : Fin (n + 1), flagLayer K k.val
    have hle : ∀ m, m ≤ n + 1 → K m ≤ S := by
      intro m
      induction m with
      | zero => intro _; simp [hzero]
      | succ m ih =>
          intro hm
          rw [← flagLayer_sup_prev K hK m]
          exact sup_le (ih (by omega))
            (le_iSup (fun k : Fin (n + 1) => flagLayer K k.val) ⟨m, by omega⟩)
    exact top_unique (htop ▸ hle (n + 1) le_rfl)
  have horth : OrthogonalFamily 𝕜 (fun k : Fin (n + 1) => flagLayer K k.val)
      (fun k => (flagLayer K k.val).subtypeₗᵢ) :=
    OrthogonalFamily.of_pairwise fun _ _ hrs => flagLayer_isOrtho K hK fun h => hrs (Fin.ext h)
  ext x
  change (∑ k : Fin (n + 1), (flagLayer K k.val).starProjection) x = x
  rw [sum_apply]
  apply horth.sum_projection_of_mem_iSup
  rw [hiSup]; trivial

private theorem flagProjection_apply_eq_zero_of_mem_prev {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    (K : ℕ → Submodule 𝕜 E) (k : ℕ) {x : E} (hx : x ∈ K k) :
    flagProjection K k x = 0 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  have ho : x ∈ (flagLayer K k)ᗮ :=
    Submodule.orthogonal_le inf_le_right ((K k).le_orthogonal_orthogonal hx)
  exact congrArg Subtype.val (Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr ho)

private def coordinateMulEquiv {Ω : Type*} (a : Ω → ℂ) (ha : ∀ x, a x ≠ 0) :
    (Ω → ℂ) ≃ₗ[ℂ] (Ω → ℂ) where
  toFun f x := a x * f x
  invFun f x := (a x)⁻¹ * f x
  left_inv f := funext fun x => by simp only [← mul_assoc, inv_mul_cancel₀ (ha x), one_mul]
  right_inv f := funext fun x => by simp only [← mul_assoc, mul_inv_cancel₀ (ha x), one_mul]
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

private def sqrtWeightEquiv {Ω : Type*} (w : Ω → ℝ) (hw : ∀ x, 0 < w x) :
    EuclideanSpace ℂ Ω ≃ₗ[ℂ] EuclideanSpace ℂ Ω :=
  ((WithLp.linearEquiv 2 ℂ (Ω → ℂ)).trans
    (coordinateMulEquiv (fun x => (Real.sqrt (w x) : ℂ))
      (fun x => Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.2 (hw x)))))).trans
    (WithLp.linearEquiv 2 ℂ (Ω → ℂ)).symm

private def weightedFourierSpace {n : ℕ} (w : Cube n → ℝ) (hw : ∀ x, 0 < w x) (k : ℕ) :
    Submodule ℂ (EuclideanSpace ℂ (Cube n)) :=
  (fourierEuclideanSpace n k).map (sqrtWeightEquiv w hw).toLinearMap

private def weightedFourierFlag {n : ℕ} (w : Cube n → ℝ) (hw : ∀ x, 0 < w x) (k : ℕ) :
    Submodule ℂ (EuclideanSpace ℂ (Cube n)) :=
  (fourierFlag n k).map (sqrtWeightEquiv w hw).toLinearMap

private theorem weightedFourierFlag_mono {n : ℕ} (w : Cube n → ℝ) (hw : ∀ x, 0 < w x) :
    Monotone (weightedFourierFlag w hw) := fun _ _ hij =>
  Submodule.map_mono (fourierFlag_mono n hij)

private theorem weightedFourierFlag_zero {n : ℕ} (w : Cube n → ℝ) (hw : ∀ x, 0 < w x) :
    weightedFourierFlag w hw 0 = ⊥ := by
  simp [weightedFourierFlag, fourierFlag]

private theorem weightedFourierFlag_top {n : ℕ} (w : Cube n → ℝ) (hw : ∀ x, 0 < w x) :
    weightedFourierFlag w hw (n + 1) = ⊤ := by
  simp [weightedFourierFlag, fourierFlag_top]

private theorem weightedFourierFlag_layer_finrank {n : ℕ} (w : Cube n → ℝ) (hw : ∀ x, 0 < w x)
    (k : ℕ) :
    Module.finrank ℂ (flagLayer (weightedFourierFlag w hw) k) = n.choose k := by
  have h := flagLayer_finrank_add (weightedFourierFlag w hw) (weightedFourierFlag_mono w hw) k
  have h1 : Module.finrank ℂ (weightedFourierFlag w hw k) = Module.finrank ℂ (fourierFlag n k) :=
    (sqrtWeightEquiv w hw).finrank_map_eq (fourierFlag n k)
  have h2 : Module.finrank ℂ (weightedFourierFlag w hw (k + 1)) =
      Module.finrank ℂ (fourierFlag n (k + 1)) :=
    (sqrtWeightEquiv w hw).finrank_map_eq (fourierFlag n (k + 1))
  rw [h1, h2] at h
  have hadd := fourierFlag_finrank_add n k
  omega

private def weightedProjectionMatrix {n : ℕ} (w : Cube n → ℝ) (hw : ∀ x, 0 < w x)
    (k : Fin (n + 1)) : Matrix (Cube n) (Cube n) ℂ :=
  operatorMatrix (EuclideanSpace.basisFun (Cube n) ℂ)
    (flagProjection (weightedFourierFlag w hw) k.val)

private theorem weightedProjectionMatrix_family {n : ℕ} (w : Cube n → ℝ) (hw : ∀ x, 0 < w x) :
    OrthogonalProjectionFamily (weightedProjectionMatrix w hw) := by
  have : CompleteSpace (EuclideanSpace ℂ (Cube n)) := FiniteDimensional.completeSpace ℂ _
  exact orthogonalProjectionFamily_operatorMatrix (EuclideanSpace.basisFun (Cube n) ℂ)
    (fun k : Fin (n + 1) => flagProjection (weightedFourierFlag w hw) k.val)
    (fun k => isSelfAdjoint_starProjection (flagLayer (weightedFourierFlag w hw) k.val))
    (fun k => (flagLayer (weightedFourierFlag w hw) k.val).isIdempotentElem_starProjection.eq)
    (fun _ _ hrs =>
      (flagLayer_isOrtho _ (weightedFourierFlag_mono w hw)
        (fun h => hrs (Fin.ext h))).starProjection_comp_starProjection)
    (sum_flagProjection _ (weightedFourierFlag_mono w hw)
      (weightedFourierFlag_zero w hw) n (weightedFourierFlag_top w hw))

private theorem weightedProjectionMatrix_trace_re {n : ℕ} (w : Cube n → ℝ) (hw : ∀ x, 0 < w x)
    (k : Fin (n + 1)) :
    (Matrix.trace (weightedProjectionMatrix w hw k)).re = (n.choose k.val : ℝ) := by
  change (Matrix.trace (LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun (Cube n) ℂ)
    (flagLayer (weightedFourierFlag w hw) k.val).starProjection.toLinearMap)).re = _
  rw [trace_toMatrixOrthonormal_starProjection, weightedFourierFlag_layer_finrank]
  simp

private def BlockTridiagonal {n : ℕ} {ι : Type*} [Fintype ι]
    (P : Fin (n + 1) → Matrix ι ι ℂ) (Z : Matrix ι ι ℂ) : Prop :=
  ∀ r s : Fin (n + 1), (r.val + 1 < s.val ∨ s.val + 1 < r.val) → P s * Z * P r = 0

private theorem weightedProjectionMatrix_tridiagonal {n : ℕ} (w : Cube n → ℝ) (hw : ∀ x, 0 < w x)
    (i : Fin n) :
    BlockTridiagonal (weightedProjectionMatrix w hw) (coordinateSignMatrix i) := by
  intro r s hrs
  have : CompleteSpace (EuclideanSpace ℂ (Cube n)) := FiniteDimensional.completeSpace ℂ _
  let K := weightedFourierFlag w hw
  have hK : Monotone K := weightedFourierFlag_mono w hw
  let Z := coordinateMultiplier i
  have hZ : IsSelfAdjoint Z := coordinateMultiplier_isSelfAdjoint i
  have hshift : ∀ k x, x ∈ K k → Z x ∈ K (k + 1) := by
    rintro k _ ⟨y, hy, rfl⟩
    refine ⟨Z y, coordinateMultiplier_fourierFlag_shift i k y hy, ?_⟩
    ext x
    change (Real.sqrt (w x) : ℂ) * (Z y x) = Z ((sqrtWeightEquiv w hw) y) x
    simp only [Z, coordinateMultiplier, signMultiplier_apply]
    change (Real.sqrt (w x) : ℂ) * ((cubeCoord x i : ℂ) * y x) =
      (cubeCoord x i : ℂ) * ((Real.sqrt (w x) : ℂ) * y x)
    exact mul_left_comm _ _ _
  have hupper : ∀ {a b : ℕ}, a + 1 < b → flagProjection K b * Z * flagProjection K a = 0 := by
    intro a b hab
    apply ContinuousLinearMap.ext
    intro x
    change flagProjection K b (Z (flagProjection K a x)) = 0
    apply flagProjection_apply_eq_zero_of_mem_prev
    exact hK (by omega : a + 1 + 1 ≤ b)
      (hshift (a + 1) _ ((flagLayer K a).starProjection_apply_mem x).1)
  have hop : flagProjection K s.val * Z * flagProjection K r.val = 0 := by
    rcases hrs with hrs | hsr
    · exact hupper hrs
    · have h := congrArg star (hupper hsr)
      have hsr_star : star (flagProjection K r.val) = flagProjection K r.val :=
        (isSelfAdjoint_starProjection (flagLayer K r.val)).star_eq
      have hss_star : star (flagProjection K s.val) = flagProjection K s.val :=
        (isSelfAdjoint_starProjection (flagLayer K s.val)).star_eq
      simpa only [star_mul, star_zero, hsr_star, hss_star, hZ.star_eq, mul_assoc] using h
  have hmat := congrArg (operatorMatrix (EuclideanSpace.basisFun (Cube n) ℂ)) hop
  simpa only [operatorMatrix_mul, operatorMatrix_zero, Z, coordinateMultiplier, signMultiplier,
    operatorMatrix_toEuclideanCLM, weightedProjectionMatrix, K, coordinateSignMatrix] using hmat

/-! ### Tridiagonal Commutator Entry & Hilbert–Schmidt Bounds -/

private def spectralMultiplier {κ ι : Type*} [Fintype κ]
    (P : κ → Matrix ι ι ℂ) (a : κ → ℂ) : Matrix ι ι ℂ :=
  ∑ k, a k • P k

private theorem spectralMultiplier_mul_projection {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] {P : κ → Matrix ι ι ℂ} (hP : OrthogonalProjectionFamily P)
    (a : κ → ℂ) (r : κ) :
    spectralMultiplier P a * P r = a r • P r := by
  simp [spectralMultiplier, Finset.sum_mul, hP.mul_eq_ite]

private theorem projection_mul_spectralMultiplier {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] {P : κ → Matrix ι ι ℂ} (hP : OrthogonalProjectionFamily P)
    (a : κ → ℂ) (r : κ) :
    P r * spectralMultiplier P a = a r • P r := by
  simp [spectralMultiplier, Finset.mul_sum, hP.mul_eq_ite]

private theorem star_spectralMultiplier {κ ι : Type*} [Fintype κ]
    {P : κ → Matrix ι ι ℂ} (hstar : ∀ k, star (P k) = P k) (a : κ → ℂ) :
    star (spectralMultiplier P a) = spectralMultiplier P fun k => star (a k) := by
  simp only [spectralMultiplier, star_sum, star_smul, hstar]

private theorem spectralMultiplier_unitary {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] {P : κ → Matrix ι ι ℂ} (hP : OrthogonalProjectionFamily P)
    (a : κ → ℂ) (ha : ∀ k, a k * star (a k) = 1) :
    spectralMultiplier P a ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_spectralMultiplier (fun k => (hP.selfAdjoint k).star_eq)]
  have hmul : spectralMultiplier P a * spectralMultiplier P (fun k => star (a k)) =
      spectralMultiplier P fun k => a k * star (a k) := by
    change spectralMultiplier P a * (∑ k, star (a k) • P k) = _
    rw [Finset.mul_sum]
    simp_rw [mul_smul_comm, spectralMultiplier_mul_projection hP, smul_smul, mul_comm]
    rfl
  rw [hmul]
  simpa only [spectralMultiplier, ha, one_smul] using hP.sum_eq_one

private theorem spectralMultiplier_sandwich_block {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] {P : κ → Matrix ι ι ℂ} (hP : OrthogonalProjectionFamily P)
    (a b : κ → ℂ) (Z : Matrix ι ι ℂ) (r s : κ) :
    P s * (spectralMultiplier P a * Z * spectralMultiplier P b) * P r =
      (a s * b r) • (P s * Z * P r) := by
  calc
    _ = ((P s * spectralMultiplier P a) * Z) * (spectralMultiplier P b * P r) := by
        simp only [mul_assoc]
    _ = ((a s • P s) * Z) * (b r • P r) := by
        rw [projection_mul_spectralMultiplier hP, spectralMultiplier_mul_projection hP]
    _ = _ := by simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm]

private theorem I_pow_mul_star (k : ℕ) : Complex.I ^ k * star (Complex.I ^ k) = 1 := by
  rw [Complex.star_def, Complex.mul_conj']; simp

private theorem phase_coeff_adjacent (r s : ℕ) (h₁ : s ≤ r + 1) (h₂ : r ≤ s + 1) :
    Complex.I ^ s * star (Complex.I ^ r) - star (Complex.I ^ s) * Complex.I ^ r =
      (2 * Complex.I) * ((s : ℂ) - (r : ℂ)) := by
  have hcases : s = r ∨ s = r + 1 ∨ r = s + 1 := by omega
  rcases hcases with h | h | h
  · subst s; simp [mul_comm]
  · subst s
    simp only [pow_succ, star_mul, Complex.star_def, Complex.conj_I, Nat.cast_add, Nat.cast_one]
    calc
      _ = (2 * Complex.I) * (Complex.I ^ r * star (Complex.I ^ r)) := by
          simp only [Complex.star_def]; ring
      _ = _ := by rw [I_pow_mul_star]; ring
  · subst r
    simp only [pow_succ, star_mul, Complex.star_def, Complex.conj_I, Nat.cast_add, Nat.cast_one]
    calc
      _ = -(2 * Complex.I) * (Complex.I ^ s * star (Complex.I ^ s)) := by
          simp only [Complex.star_def]; ring
      _ = _ := by rw [I_pow_mul_star]; ring

private theorem centeredGrading_commutator_eq {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Fin (n + 1) → Matrix ι ι ℂ} (hP : OrthogonalProjectionFamily P) (Z : Matrix ι ι ℂ) :
    centeredGrading P * Z - Z * centeredGrading P = degreeGrading P * Z - Z * degreeGrading P := by
  rw [centeredGrading_eq hP]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  abel

private theorem sq_norm_centeredGrading_commutator_entry_le_one {n : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] {P : Fin (n + 1) → Matrix ι ι ℂ}
    (hP : OrthogonalProjectionFamily P) (Z : Matrix ι ι ℂ)
    (htri : BlockTridiagonal P Z) (hZ : Z ∈ Matrix.unitaryGroup ι ℂ) (x y : ι) :
    ‖(centeredGrading P * Z - Z * centeredGrading P) x y‖ ^ 2 ≤ 1 := by
  rw [centeredGrading_commutator_eq hP, sq_le_one_iff₀ (norm_nonneg _)]
  let W : Matrix ι ι ℂ := spectralMultiplier P fun k => Complex.I ^ k.val
  have hW : W ∈ Matrix.unitaryGroup ι ℂ :=
    spectralMultiplier_unitary hP _ fun k => I_pow_mul_star k.val
  have hWstar : star W ∈ Matrix.unitaryGroup ι ℂ := Unitary.star_mem hW
  have hU : W * Z * star W ∈ Matrix.unitaryGroup ι ℂ :=
    (Matrix.unitaryGroup ι ℂ).mul_mem ((Matrix.unitaryGroup ι ℂ).mul_mem hW hZ) hWstar
  have hV : star W * Z * W ∈ Matrix.unitaryGroup ι ℂ :=
    (Matrix.unitaryGroup ι ℂ).mul_mem ((Matrix.unitaryGroup ι ℂ).mul_mem hWstar hZ) hW
  have hid : (2 * Complex.I) • (degreeGrading P * Z - Z * degreeGrading P) =
      W * Z * star W - star W * Z * W := by
    apply projection_block_ext hP
    intro r s
    rw [Matrix.mul_smul, Matrix.smul_mul, degreeGrading, projection_commutator hP,
      Matrix.mul_sub, Matrix.sub_mul]
    simp only [W, star_spectralMultiplier (fun k => (hP.selfAdjoint k).star_eq)]
    rw [spectralMultiplier_sandwich_block hP, spectralMultiplier_sandwich_block hP]
    by_cases hfar : r.val + 1 < s.val ∨ s.val + 1 < r.val
    · simp only [htri r s hfar, smul_zero, sub_self]
    · have hsr : s.val ≤ r.val + 1 := by omega
      have hrs : r.val ≤ s.val + 1 := by omega
      rw [← sub_smul, smul_smul, phase_coeff_adjacent r.val s.val hsr hrs]; simp
  have heq := congrArg (fun A : Matrix ι ι ℂ => A x y) hid
  have hn : (2 : ℝ) * ‖(degreeGrading P * Z - Z * degreeGrading P) x y‖ =
      ‖(W * Z * star W) x y - (star W * Z * W) x y‖ := by
    simpa [norm_mul] using congrArg norm heq
  have htri_norm := norm_sub_le ((W * Z * star W) x y) ((star W * Z * W) x y)
  have hu₂ := sq_norm_entry_le_one_of_unitary _ hU.1 x y
  have hv₂ := sq_norm_entry_le_one_of_unitary _ hV.1 x y
  have hu : ‖(W * Z * star W) x y‖ ≤ 1 := by nlinarith [norm_nonneg ((W * Z * star W) x y)]
  have hv : ‖(star W * Z * W) x y‖ ≤ 1 := by nlinarith [norm_nonneg ((star W * Z * W) x y)]
  linarith

private theorem hsNormSq_centeredGrading_commutator_le_card {n : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] {P : Fin (n + 1) → Matrix ι ι ℂ}
    (hP : OrthogonalProjectionFamily P) (Z : Matrix ι ι ℂ)
    (htri : BlockTridiagonal P Z) (hZ : Z ∈ Matrix.unitaryGroup ι ℂ) :
    hsNormSq (centeredGrading P * Z - Z * centeredGrading P) ≤ Fintype.card ι := by
  rw [centeredGrading_commutator_eq hP]
  calc
    hsNormSq (degreeGrading P * Z - Z * degreeGrading P) ≤ hsNormSq Z := by
      rw [degreeGrading, hsNormSq_commutator hP, hsNormSq_block_parseval hP Z]
      apply Finset.sum_le_sum; intro r _
      apply Finset.sum_le_sum; intro s _
      by_cases hfar : r.val + 1 < s.val ∨ s.val + 1 < r.val
      · simp only [htri r s hfar, hsNormSq_zero, mul_zero, le_refl]
      · have hsr : (s.val : ℝ) ≤ (r.val : ℝ) + 1 := by exact_mod_cast (show s.val ≤ r.val + 1 by omega)
        have hrs : (r.val : ℝ) ≤ (s.val : ℝ) + 1 := by exact_mod_cast (show r.val ≤ s.val + 1 by omega)
        have hsq : ((s.val : ℝ) - (r.val : ℝ)) ^ 2 ≤ 1 := by
          rw [sq_le_one_iff_abs_le_one, abs_le]; constructor <;> linarith
        exact (mul_le_mul_of_nonneg_right hsq (hsNormSq_nonneg _)).trans_eq (one_mul _)
    _ = Fintype.card ι := hsNormSq_of_unitary Z hZ.1

private theorem coordinate_commutator_sq_norm {n : ℕ}
    (M : Matrix (Cube n) (Cube n) ℂ) (i : Fin n) (x y : Cube n) :
    ‖(M * coordinateSignMatrix i - coordinateSignMatrix i * M) x y‖ ^ 2 =
      (if x i ≠ y i then (4 : ℝ) else 0) * ‖M x y‖ ^ 2 := by
  have happ : (M * coordinateSignMatrix i - coordinateSignMatrix i * M) x y =
      ((cubeCoord y i - cubeCoord x i : ℝ) : ℂ) * M x y := by
    simp only [coordinateSignMatrix, signMatrix, Matrix.sub_apply, Matrix.mul_diagonal,
      Matrix.diagonal_mul, Complex.ofReal_sub]; ring
  rw [happ, norm_mul, mul_pow]
  congr 1
  cases hx : x i <;> cases hy : y i <;> norm_num [cubeCoord, hx, hy]

private theorem distance_energy_le_of_coordinate_commutator_bound {n : ℕ}
    (M : Matrix (Cube n) (Cube n) ℂ)
    (hbound : ∀ i : Fin n,
      hsNormSq (M * coordinateSignMatrix i - coordinateSignMatrix i * M) ≤ (2 : ℝ) ^ n) :
    (∑ x : Cube n, ∑ y : Cube n, (hammingDist x y : ℝ) * ‖M x y‖ ^ 2) ≤
      (n : ℝ) * (2 : ℝ) ^ n / 4 := by
  classical
  have hsum_eq :
      (∑ i : Fin n, hsNormSq (M * coordinateSignMatrix i - coordinateSignMatrix i * M)) =
        4 * ∑ x : Cube n, ∑ y : Cube n, (hammingDist x y : ℝ) * ‖M x y‖ ^ 2 := by
    simp only [hsNormSq]
    calc
      (∑ i : Fin n, ∑ x : Cube n, ∑ y : Cube n,
          ‖(M * coordinateSignMatrix i - coordinateSignMatrix i * M) x y‖ ^ 2)
          = ∑ x : Cube n, ∑ y : Cube n, ∑ i : Fin n,
              ‖(M * coordinateSignMatrix i - coordinateSignMatrix i * M) x y‖ ^ 2 := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ x : Cube n, ∑ y : Cube n, 4 * (hammingDist x y : ℝ) * ‖M x y‖ ^ 2 := by
            apply Finset.sum_congr rfl; intro x _
            apply Finset.sum_congr rfl; intro y _
            simp_rw [coordinate_commutator_sq_norm, ite_mul, zero_mul]
            rw [← Finset.sum_filter]
            simp only [Finset.sum_const, nsmul_eq_mul, hammingDist]
            ring
      _ = 4 * ∑ x : Cube n, ∑ y : Cube n, (hammingDist x y : ℝ) * ‖M x y‖ ^ 2 := by
            simp only [Finset.mul_sum, mul_assoc]
  have h := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hbound i
  rw [hsum_eq] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  linarith

private theorem off_diagonal_sq_norm_le_quarter_of_commutator_bound {n : ℕ}
    (M : Matrix (Cube n) (Cube n) ℂ)
    (hbound : ∀ (i : Fin n) (x y : Cube n),
      ‖(M * coordinateSignMatrix i - coordinateSignMatrix i * M) x y‖ ^ 2 ≤ 1)
    (x y : Cube n) (hxy : x ≠ y) : ‖M x y‖ ^ 2 ≤ (1 : ℝ) / 4 := by
  obtain ⟨i, hi⟩ : ∃ i : Fin n, x i ≠ y i := by
    by_contra h
    exact hxy (funext fun i => not_not.mp (not_exists.mp h i))
  have h := hbound i x y
  rw [coordinate_commutator_sq_norm, ite_eq_left hi] at h
  linarith

/-! ### Full Parity Twist, Zero Removal, and Edge Recovery -/

private def fullParity {n : ℕ} (x : Cube n) : ℝ :=
  ∏ i : Fin n, cubeCoord x i

private theorem fullParity_cases {n : ℕ} (x : Cube n) : fullParity x = 1 ∨ fullParity x = -1 := by
  have hsq : fullParity x ^ 2 = 1 := by
    rw [fullParity, ← Finset.prod_pow]; simp
  exact sq_eq_one_iff.mp hsq

private theorem fullParity_flip {n : ℕ} (i : Fin n) (x : Cube n) :
    fullParity (flip i x) = -fullParity x := by
  classical
  have hc : cubeCoord (flip i x) = Function.update (cubeCoord x) i (-cubeCoord x i) := by
    funext j
    by_cases hj : j = i
    · subst j; simp
    · simp [cubeCoord_flip_ne x i j hj, Function.update_of_ne hj]
  unfold fullParity
  rw [hc, Finset.prod_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase, neg_mul,
    Finset.mul_prod_erase Finset.univ (cubeCoord x) (Finset.mem_univ i)]

private theorem hammingDist_flip {n : ℕ} (i : Fin n) (x : Cube n) :
    hammingDist x (flip i x) = 1 := by
  classical
  have hset : (Finset.univ.filter fun j => x j ≠ flip i x j) = {i} := by
    ext j
    by_cases hj : j = i
    · subst j; cases hx : x i <;> simp [flip, hx]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      simp [flip, hj]
  simp only [hammingDist, hset, Finset.card_singleton]

private def orderedNeighborPairs (n : ℕ) : Finset (Cube n × Cube n) := by
  classical
  exact Finset.univ.filter fun e => hammingDist e.1 e.2 = 1

private def orderedConstantEdges {n : ℕ} (h : Cube n → ℝ) : Finset (Cube n × Cube n) := by
  classical
  exact (orderedNeighborPairs n).filter fun e => h e.1 = h e.2

private def directedEdgeEmbedding (n : ℕ) : (Fin n × Cube n) ↪ (Cube n × Cube n) where
  toFun e := (e.2, flip e.1 e.2)
  inj' := by
    rintro ⟨i, x⟩ ⟨j, y⟩ heq
    have hxy : x = y := congrArg Prod.fst heq
    subst y
    have hij : i = j := flip_injective_direction x (congrArg Prod.snd heq)
    subst j; rfl

private theorem orderedNeighborPairs_eq_map {n : ℕ} :
    orderedNeighborPairs n = Finset.univ.map (directedEdgeEmbedding n) := by
  classical
  ext ⟨x, y⟩
  constructor
  · intro he
    have hd : hammingDist x y = 1 := (Finset.mem_filter.mp he).2
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hd
    have hflip : flip i x = y := by
      funext j
      by_cases hj : j = i
      · subst j
        have hmem : i ∈ Finset.univ.filter (fun k => x k ≠ y k) := by rw [hi]; simp
        have hneq : x i ≠ y i := (Finset.mem_filter.mp hmem).2
        rw [flip_apply_same]
        cases hx : x i <;> cases hy : y i <;> simp_all
      · have heq : x j = y j := by
          by_contra hneq
          have hmem : j ∈ Finset.univ.filter (fun k => x k ≠ y k) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, hneq⟩
          rw [hi] at hmem
          exact hj (Finset.mem_singleton.mp hmem)
        rw [flip_apply_ne i x j hj, heq]
    exact Finset.mem_map.mpr ⟨(i, x), Finset.mem_univ _, Prod.ext rfl hflip⟩
  · intro he
    obtain ⟨⟨i, x'⟩, _, hpair⟩ := Finset.mem_map.mp he
    cases hpair
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hammingDist_flip i x'⟩

private theorem card_orderedNeighborPairs (n : ℕ) :
    (orderedNeighborPairs n).card = n * 2 ^ n := by
  rw [orderedNeighborPairs_eq_map]; simp

private theorem averageSensitivity_eq_parity_edges {n : ℕ} {f : Cube n → ℝ}
    (hf : ∀ x, f x = 1 ∨ f x = -1) :
    averageSensitivity f =
      ((orderedConstantEdges fun x => fullParity x * f x).card : ℝ) / (2 : ℝ) ^ n := by
  classical
  rw [averageSensitivity_eq_count]
  congr 2
  symm
  unfold orderedConstantEdges
  rw [orderedNeighborPairs_eq_map, Finset.filter_map, Finset.card_map]
  change (Finset.univ.filter fun e : Fin n × Cube n =>
    fullParity e.2 * f e.2 = fullParity (flip e.1 e.2) * f (flip e.1 e.2)).card =
      ∑ i : Fin n, (sensitiveVertices f i).card
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro i _
  unfold sensitiveVertices
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl; intro x _
  have hiff : fullParity x * f x = fullParity (flip i x) * f (flip i x) ↔ f x ≠ f (flip i x) := by
    rw [fullParity_flip]
    rcases fullParity_cases x with hp | hp <;> rcases hf x with hx | hx <;>
      rcases hf (flip i x) with hy | hy <;> norm_num [hp, hx, hy]
  simp [hiff]

private theorem exists_pos_shift_nonzero_preserves_sign {α : Type*} [Fintype α] (v : α → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ (∀ x, v x + ε ≠ 0) ∧
      (∀ x, thresholdSign (v x + ε) = thresholdSign (v x)) := by
  classical
  have hfin : ∀ (s : Finset α) (a : α → ℝ), (∀ x ∈ s, 0 < a x) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ s, ε < a x := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _ _; exact ⟨1, by norm_num, by simp⟩
    | @insert x s _ ih =>
        intro a ha
        obtain ⟨ε, hε, hεa⟩ := ih a fun y hy => ha y (Finset.mem_insert_of_mem hy)
        have hax : 0 < a x := ha x (Finset.mem_insert_self x s)
        refine ⟨min ε (a x / 2), lt_min hε (by linarith), fun y hy => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
        · exact lt_of_le_of_lt (min_le_left _ _) (hεa y hy)
  let a : α → ℝ := fun x => if v x < 0 then -v x else 1
  have ha : ∀ x ∈ (Finset.univ : Finset α), 0 < a x := fun x _ => by
    by_cases hx : v x < 0
    · simp [a, hx, neg_pos.mpr hx]
    · simp [a, hx]
  obtain ⟨ε, hε, hεa⟩ := hfin Finset.univ a ha
  have hneg : ∀ x, v x < 0 → v x + ε < 0 := fun x hx => by
    have he : ε < -v x := by simpa [a, hx] using hεa x (Finset.mem_univ x)
    linarith
  refine ⟨ε, hε, fun x => ?_, fun x => ?_⟩
  · by_cases hx : v x < 0
    · exact ne_of_lt (hneg x hx)
    · exact ne_of_gt (add_pos_of_nonneg_of_pos (le_of_not_gt hx) hε)
  · by_cases hx : v x < 0
    · simp [thresholdSign, not_le.mpr hx, not_le.mpr (hneg x hx)]
    · have hv : 0 ≤ v x := le_of_not_gt hx
      simp [thresholdSign, hv, add_nonneg hv hε.le]

private theorem edge_recovery {n : ℕ} (M : Matrix (Cube n) (Cube n) ℂ)
    (h : Cube n → ℝ) (hh : ∀ x, h x = 1 ∨ h x = -1)
    (htotal : hsNormSq M = (n : ℝ) * (2 : ℝ) ^ n / 4)
    (hdistance : (∑ x, ∑ y, (hammingDist x y : ℝ) * ‖M x y‖ ^ 2) ≤ hsNormSq M)
    (hcap : ∀ x y, x ≠ y → ‖M x y‖ ^ 2 ≤ (1 / 4 : ℝ)) :
    ((orderedConstantEdges h).card : ℝ) ≤
      2 * hsNormSq (M * signMatrix h + signMatrix h * M) := by
  classical
  let d : Cube n × Cube n → ℕ := fun e => hammingDist e.1 e.2
  let w : Cube n × Cube n → ℝ := fun e => ‖M e.1 e.2‖ ^ 2
  let D₀ : Finset (Cube n × Cube n) := Finset.univ.filter fun e => d e = 0
  let D₁ : Finset (Cube n × Cube n) := orderedNeighborPairs n
  let s : Finset (Cube n × Cube n) := orderedConstantEdges h
  have hw : ∀ e, 0 ≤ w e := fun _ => sq_nonneg _
  have hs_sub : s ⊆ D₁ := Finset.filter_subset _ _
  have hpoint : ∀ e, 2 * w e - (if d e = 1 then w e else 0) ≤
      2 * (if d e = 0 then w e else 0) + (d e : ℝ) * w e := by
    intro e
    by_cases h0 : d e = 0
    · simp [h0]
    by_cases h1 : d e = 1
    · rw [ite_eq_left h1, ite_eq_right h0, h1]; norm_num; linarith
    have h2 : (2 : ℝ) ≤ (d e : ℝ) := by exact_mod_cast (show 2 ≤ d e by omega)
    simpa only [ite_eq_right h0, ite_eq_right h1, sub_zero, mul_zero, zero_add] using
      mul_le_mul_of_nonneg_right h2 (hw e)
  have hsum_pt := Finset.sum_le_sum (s := Finset.univ) fun e _ => hpoint e
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_filter] at hsum_pt
  have hD₁_eq : (Finset.univ.filter fun e : Cube n × Cube n => d e = 1) = D₁ := by
    ext e; simp [d, D₁, orderedNeighborPairs]
  have hD₀_eq : (Finset.univ.filter fun e : Cube n × Cube n => d e = 0) = D₀ := rfl
  rw [hD₁_eq, hD₀_eq] at hsum_pt
  have htotal' : (∑ e : Cube n × Cube n, w e) = (D₁.card : ℝ) / 4 := by
    rw [card_orderedNeighborPairs]
    simpa only [w, hsNormSq, Fintype.sum_prod_type, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat] using htotal
  have hdist' : (∑ e : Cube n × Cube n, (d e : ℝ) * w e) ≤ ∑ e, w e := by
    simpa only [d, w, hsNormSq, Fintype.sum_prod_type] using hdistance
  have hdeficit : (∑ e ∈ D₁, ((1 / 4 : ℝ) - w e)) ≤ 2 * ∑ e ∈ D₀, w e := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    change (D₁.card : ℝ) * (1 / 4 : ℝ) - ∑ e ∈ D₁, w e ≤ 2 * ∑ e ∈ D₀, w e
    linarith
  have hrestrict : (∑ e ∈ s, ((1 / 4 : ℝ) - w e)) ≤ ∑ e ∈ D₁, ((1 / 4 : ℝ) - w e) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hs_sub
    intro e he _
    have hne : e.1 ≠ e.2 := by
      intro heq
      have hd1 : hammingDist e.1 e.2 = 1 := (Finset.mem_filter.mp he).2
      rw [heq, hammingDist_self] at hd1; omega
    exact sub_nonneg.mpr (hcap e.1 e.2 hne)
  have hselected : (∑ e ∈ s, ((1 / 4 : ℝ) - w e)) = (s.card : ℝ) / 4 - ∑ e ∈ s, w e := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
  have hmass : 0 ≤ ∑ e ∈ s, w e := Finset.sum_nonneg fun e _ => hw e
  have hcount : (s.card : ℝ) ≤ 8 * ((∑ e ∈ D₀, w e) + ∑ e ∈ s, w e) := by linarith
  -- Now lower-bound the anticommutator energy on `D₀ ∪ s`.
  let T : Matrix (Cube n) (Cube n) ℂ := M * signMatrix h + signMatrix h * M
  have hdisj : Disjoint D₀ s := Finset.disjoint_left.mpr fun e he0 hes => by
    have h0 : d e = 0 := (Finset.mem_filter.mp he0).2
    have h1 : d e = 1 := (Finset.mem_filter.mp (hs_sub hes)).2
    omega
  have hentry : ∀ e ∈ D₀ ∪ s, 4 * w e = ‖T e.1 e.2‖ ^ 2 := by
    intro e he
    have hsame : h e.1 = h e.2 := by
      rcases Finset.mem_union.mp he with he0 | hes
      · rw [hammingDist_eq_zero.mp (Finset.mem_filter.mp he0).2]
      · exact (Finset.mem_filter.mp hes).2
    have hT : T e.1 e.2 = (2 : ℂ) * (h e.1 : ℂ) * M e.1 e.2 := by
      simp only [T, signMatrix, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
        ← hsame]; ring
    have hnorm : ‖(h e.1 : ℂ)‖ = 1 := by rcases hh e.1 with h1 | h1 <;> simp [h1]
    rw [hT, norm_mul, norm_mul, hnorm]
    norm_num [mul_pow, w]
  have hanti : 4 * ((∑ e ∈ D₀, w e) + ∑ e ∈ s, w e) ≤ hsNormSq T := by
    calc
      4 * ((∑ e ∈ D₀, w e) + ∑ e ∈ s, w e) = ∑ e ∈ D₀ ∪ s, 4 * w e := by
        rw [Finset.sum_union hdisj, ← Finset.mul_sum, ← Finset.mul_sum, mul_add]
      _ = ∑ e ∈ D₀ ∪ s, ‖T e.1 e.2‖ ^ 2 := Finset.sum_congr rfl hentry
      _ ≤ ∑ e : Cube n × Cube n, ‖T e.1 e.2‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
      _ = hsNormSq T := by simp only [hsNormSq, Fintype.sum_prod_type]
  linarith

private theorem weightedProjectionMatrix_block_eq_zero_of_polynomial_degree {n d : ℕ}
    (p : MvPolynomial (Fin n) ℝ) (hd : p.totalDegree ≤ d)
    (hnz : ∀ x : Cube n, polynomialValue p x ≠ 0)
    (r s : Fin (n + 1)) (hrs : r.val + s.val < n - d) :
    let w := fun x => |polynomialValue p x|
    let hw : ∀ x, 0 < w x := fun x => abs_pos.mpr (hnz x)
    weightedProjectionMatrix w hw s *
      signMatrix (fun x => fullParity x * polynomialThreshold p x) *
        weightedProjectionMatrix w hw r = 0 := by
  dsimp only
  have : CompleteSpace (EuclideanSpace ℂ (Cube n)) := FiniteDimensional.completeSpace ℂ _
  let w : Cube n → ℝ := fun x => |polynomialValue p x|
  have hw : ∀ x, 0 < w x := fun x => abs_pos.mpr (hnz x)
  let h : Cube n → ℝ := fun x => fullParity x * polynomialThreshold p x
  let K := weightedFourierFlag w hw
  have hop : flagProjection K s.val * signMultiplier h * flagProjection K r.val = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    change (flagLayer K s.val).starProjection
      (signMultiplier h ((flagLayer K r.val).starProjection x)) = 0
    apply (Submodule.starProjection_apply_eq_zero_iff (flagLayer K s.val)).mpr
    intro v hv
    have hu : (flagLayer K r.val).starProjection x ∈ weightedFourierSpace w hw r.val :=
      ((flagLayer K r.val).starProjection_apply_mem x).1
    have hv' : v ∈ weightedFourierSpace w hw s.val := hv.1
    obtain ⟨a, ha, hau⟩ := hu
    obtain ⟨b, hb, hbv⟩ := hv'
    rw [← hau, ← hbv]
    have hinner :
        inner ℂ (sqrtWeightEquiv w hw b) (signMultiplier h (sqrtWeightEquiv w hw a)) =
          ∑ y : Cube n, star (b y) * a y *
            (walshChar Finset.univ y * (polynomialValue p y : ℂ)) := by
      rw [PiLp.inner_apply]
      apply Finset.sum_congr rfl; intro y _
      rw [RCLike.inner_apply', signMultiplier_apply]
      change star ((Real.sqrt (w y) : ℂ) * b y) *
          ((h y : ℂ) * ((Real.sqrt (w y) : ℂ) * a y)) = _
      have habs : |polynomialValue p y| * thresholdSign (polynomialValue p y) =
          polynomialValue p y := by
        by_cases ht : 0 ≤ polynomialValue p y
        · simp [thresholdSign, ht, abs_of_nonneg ht]
        · simp [thresholdSign, ht, abs_of_neg (lt_of_not_ge ht)]
      have hsq : (Real.sqrt (w y) : ℂ) * (Real.sqrt (w y) : ℂ) = (w y : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hw y).le]
      have hwh : (w y : ℂ) * (h y : ℂ) = walshChar Finset.univ y * (polynomialValue p y : ℂ) := by
        simp only [w, h, polynomialThreshold, Complex.ofReal_mul]
        calc
          ((|polynomialValue p y| : ℝ) : ℂ) *
              ((fullParity y : ℂ) * (thresholdSign (polynomialValue p y) : ℂ))
              = (fullParity y : ℂ) *
                  (((|polynomialValue p y| : ℝ) : ℂ) * (thresholdSign (polynomialValue p y) : ℂ)) := by
                ring
          _ = walshChar Finset.univ y * (polynomialValue p y : ℂ) := by
                rw [← Complex.ofReal_mul, habs]
                simp only [fullParity, walshChar, Complex.ofReal_prod]
      calc
        star ((Real.sqrt (w y) : ℂ) * b y) * ((h y : ℂ) * ((Real.sqrt (w y) : ℂ) * a y))
            = star (b y) * a y *
                (((Real.sqrt (w y) : ℂ) * (Real.sqrt (w y) : ℂ)) * (h y : ℂ)) := by
              simp only [star_mul, Complex.star_def, Complex.conj_ofReal]; ring
        _ = star (b y) * a y * ((w y : ℂ) * (h y : ℂ)) := by rw [hsq]
        _ = star (b y) * a y * (walshChar Finset.univ y * (polynomialValue p y : ℂ)) := by rw [hwh]
    change inner ℂ ((sqrtWeightEquiv w hw) b) ((signMultiplier h) ((sqrtWeightEquiv w hw) a)) = 0
    rw [hinner]
    exact sum_mul_eq_zero_of_fourier_separated
      (fourierSpace_conj_mul ((mem_fourierEuclideanSpace a).1 ha)
        ((mem_fourierEuclideanSpace b).1 hb))
      (parity_mul_mem_fourierSpaceFrom (polynomialValue_mem_fourierSpace hd))
      hrs
  have hmat := congrArg (operatorMatrix (EuclideanSpace.basisFun (Cube n) ℂ)) hop
  simpa only [operatorMatrix_mul, operatorMatrix_zero, signMultiplier,
    operatorMatrix_toEuclideanCLM, weightedProjectionMatrix, K, h] using hmat

end WeightedGradingSection

/-! ## 6. Exact Gotsman–Linial Theorem & `PTFFloor.evalPTF` Bridge -/

private theorem sensitivity_bound_of_cube_grading {n d : ℕ}
    (f : Cube n → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1)
    (P : Fin (n + 1) → Matrix (Cube n) (Cube n) ℂ)
    (hP : OrthogonalProjectionFamily P)
    (htrace : ∀ k, (Matrix.trace (P k)).re = (n.choose k.val : ℝ))
    (htri : ∀ i : Fin n, BlockTridiagonal P (coordinateSignMatrix i))
    (hvanish : ∀ r s : Fin (n + 1), r.val + s.val < n - d →
      P s * signMatrix (fun x => fullParity x * f x) * P r = 0) :
    averageSensitivity f ≤ 8 * (d : ℝ) * Real.sqrt (n : ℝ) := by
  let h : Cube n → ℝ := fun x => fullParity x * f x
  let H : Matrix (Cube n) (Cube n) ℂ := signMatrix h
  let M : Matrix (Cube n) (Cube n) ℂ := centeredGrading P
  have hh (x : Cube n) : h x = 1 ∨ h x = -1 := by
    rcases fullParity_cases x with hp | hp <;> rcases hf x with hx | hx <;> simp [h, hp, hx]
  have htotal : hsNormSq M = (n : ℝ) * (2 : ℝ) ^ n / 4 := by
    change hsNormSq (centeredGrading P) = _
    rw [hsNormSq_centeredGrading_trace hP]
    simp_rw [htrace]
    simpa only [mul_comm] using sum_choose_centered_sq n
  have hcoordinate (i : Fin n) :
      hsNormSq (M * coordinateSignMatrix i - coordinateSignMatrix i * M) ≤ (2 : ℝ) ^ n := by
    simpa only [M, card_cube, Nat.cast_pow, Nat.cast_ofNat] using
      hsNormSq_centeredGrading_commutator_le_card hP (coordinateSignMatrix i)
        (htri i) (coordinateSignMatrix_unitary i)
  have hdistance :
      (∑ x : Cube n, ∑ y : Cube n, (hammingDist x y : ℝ) * ‖M x y‖ ^ 2) ≤ hsNormSq M := by
    rw [htotal]
    exact distance_energy_le_of_coordinate_commutator_bound M hcoordinate
  have hcap (x y : Cube n) (hxy : x ≠ y) : ‖M x y‖ ^ 2 ≤ (1 : ℝ) / 4 := by
    apply off_diagonal_sq_norm_le_quarter_of_commutator_bound M _ x y hxy
    intro i a b
    exact sq_norm_centeredGrading_commutator_entry_le_one hP (coordinateSignMatrix i)
      (htri i) (coordinateSignMatrix_unitary i) a b
  have hedge : ((orderedConstantEdges h).card : ℝ) ≤ 2 * hsNormSq (M * H + H * M) :=
    edge_recovery M h hh htotal hdistance hcap
  have henergy : hsNormSq (M * H + H * M) ≤ 4 * (d : ℝ) * Real.sqrt (n : ℝ) * (2 : ℝ) ^ n :=
    hsNormSq_centeredGrading_anticommutator_le_of_trace n d P hP H
      (signMatrix_conjTranspose_mul h hh) (signMatrix_mul_conjTranspose h hh) htrace hvanish
  rw [averageSensitivity_eq_parity_edges hf]
  apply (div_le_iff₀ (binomialDenominator_pos n)).mpr
  calc
    ((orderedConstantEdges h).card : ℝ) ≤ 2 * hsNormSq (M * H + H * M) := hedge
    _ ≤ 2 * (4 * (d : ℝ) * Real.sqrt (n : ℝ) * (2 : ℝ) ^ n) :=
      mul_le_mul_of_nonneg_left henergy (by norm_num)
    _ = 8 * (d : ℝ) * Real.sqrt (n : ℝ) * (2 : ℝ) ^ n := by ring

/-- **Exact Gotsman–Linial Average-Sensitivity Theorem (`I(f) ≤ 8 d √n`):**
For EVERY `n, d : ℕ` and EVERY real polynomial `p : MvPolynomial (Fin n) ℝ` of total degree at
most `d` (not necessarily multilinear), its Boolean threshold function `x ↦ sgn(p(cubeCoord x))`
(with `sgn(0) = +1`) has average sensitivity at most `8 * d * √n`. -/
theorem ptf_averageSensitivity_le_eight_mul_deg_sqrt {n d : ℕ}
    (p : MvPolynomial (Fin n) ℝ) (hd : p.totalDegree ≤ d) :
    averageSensitivity (fun x => thresholdSign (p.eval (cubeCoord x))) ≤
      8 * (d : ℝ) * Real.sqrt (n : ℝ) := by
  obtain ⟨ε, _hε, hnz, hsign⟩ := exists_pos_shift_nonzero_preserves_sign (polynomialValue p)
  let q : MvPolynomial (Fin n) ℝ := p + MvPolynomial.C ε
  have hqd : q.totalDegree ≤ d :=
    (MvPolynomial.totalDegree_add _ _).trans (max_le hd (by simp))
  have hqnz : ∀ x : Cube n, polynomialValue q x ≠ 0 := fun x => by
    simpa [q, polynomialValue] using hnz x
  have hqeq : polynomialThreshold q = fun x => thresholdSign (p.eval (cubeCoord x)) :=
    funext fun x => by simpa [q, polynomialThreshold, polynomialValue] using hsign x
  rw [← hqeq]
  let w : Cube n → ℝ := fun x => |polynomialValue q x|
  have hw (x : Cube n) : 0 < w x := abs_pos.mpr (hqnz x)
  exact sensitivity_bound_of_cube_grading (polynomialThreshold q)
    (fun x => thresholdSign_cases (polynomialValue q x))
    (weightedProjectionMatrix w hw)
    (weightedProjectionMatrix_family w hw)
    (weightedProjectionMatrix_trace_re w hw)
    (fun i => weightedProjectionMatrix_tridiagonal w hw i)
    (fun r s hrs => weightedProjectionMatrix_block_eq_zero_of_polynomial_degree q hqd hqnz r s hrs)

/-- Substituting degree-`≤ 1` polynomials into `MvPolynomial.eval₂` never increases `totalDegree`. -/
theorem totalDegree_eval₂_le_of_deg_le_one {σ τ R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (g : σ → MvPolynomial τ S) (hg : ∀ i, (g i).totalDegree ≤ 1)
    (P : MvPolynomial σ R) :
    (MvPolynomial.eval₂ (MvPolynomial.C.comp f) g P).totalDegree ≤ P.totalDegree := by
  classical
  rw [MvPolynomial.eval₂_eq]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro m hm
  have h1 : (MvPolynomial.C (f (P.coeff m)) * ∏ i ∈ m.support, (g i) ^ (m i)).totalDegree ≤
      (∏ i ∈ m.support, (g i) ^ (m i)).totalDegree := by
    have hmul := MvPolynomial.totalDegree_mul (MvPolynomial.C (f (P.coeff m)))
      (∏ i ∈ m.support, (g i) ^ (m i))
    simpa only [MvPolynomial.totalDegree_C, zero_add] using hmul
  have h2 : (∏ i ∈ m.support, (g i) ^ (m i)).totalDegree ≤ ∑ i ∈ m.support, m i := by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    apply Finset.sum_le_sum
    intro i _
    calc
      ((g i) ^ (m i)).totalDegree ≤ m i * (g i).totalDegree := MvPolynomial.totalDegree_pow _ _
      _ ≤ m i * 1 := Nat.mul_le_mul_left _ (hg i)
      _ = m i := Nat.mul_one _
  exact h1.trans (h2.trans (MvPolynomial.le_totalDegree hm))

/-- Lift an integer `{0, 1}`-PTF `(P, θ)` to a real `{-1, 1}`-polynomial of degree `≤ P.totalDegree`
via the exact affine change of coordinates `X_i ↦ (1 + X_i) / 2`. -/
def realPolyOfIntPTF {n : ℕ} (P : MvPolynomial (Fin n) ℤ) (θ : ℤ) : MvPolynomial (Fin n) ℝ :=
  MvPolynomial.eval₂ (MvPolynomial.C.comp (Int.castRingHom ℝ))
    (fun i => MvPolynomial.C (1 / 2 : ℝ) + MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X i) P -
    MvPolynomial.C (θ : ℝ)

theorem realPolyOfIntPTF_totalDegree_le {n : ℕ} (P : MvPolynomial (Fin n) ℤ) (θ : ℤ) :
    (realPolyOfIntPTF P θ).totalDegree ≤ P.totalDegree := by
  unfold realPolyOfIntPTF
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
  · apply totalDegree_eval₂_le_of_deg_le_one
    intro i
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    have hmul := MvPolynomial.totalDegree_mul (MvPolynomial.C (1 / 2 : ℝ)) (MvPolynomial.X i)
    simpa only [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X] using hmul
  · rw [MvPolynomial.totalDegree_C]
    exact Nat.zero_le _

theorem realPolyOfIntPTF_threshold_eq {n : ℕ} (P : MvPolynomial (Fin n) ℤ) (θ : ℤ) (x : Cube n) :
    thresholdSign ((realPolyOfIntPTF P θ).eval (cubeCoord x)) = boolSign (evalPTF P θ x) := by
  have heval : (realPolyOfIntPTF P θ).eval (cubeCoord x) =
      ((P.eval fun i => boolToInt (x i) : ℤ) : ℝ) - (θ : ℝ) := by
    unfold realPolyOfIntPTF
    rw [map_sub, MvPolynomial.eval_C, MvPolynomial.eval_eval₂]
    congr 1
    have hcomp : ((MvPolynomial.eval (cubeCoord x)).comp
        (MvPolynomial.C.comp (Int.castRingHom ℝ))) = Int.castRingHom ℝ := by
      ext; simp
    have hcoord : (fun i : Fin n =>
        MvPolynomial.eval (cubeCoord x)
          (MvPolynomial.C (1 / 2 : ℝ) + MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X i)) =
        fun i => ((boolToInt (x i) : ℤ) : ℝ) := by
      funext i
      cases hx : x i
      · simp [cubeCoord, boolToInt, hx]
      · simp [cubeCoord, boolToInt, hx]; norm_num
    rw [hcomp, hcoord]
    have hhom := MvPolynomial.hom_eval₂ P (RingHom.id ℤ) (Int.castRingHom ℝ)
      (fun i => boolToInt (x i))
    rw [RingHom.comp_id] at hhom
    exact hhom.symm
  rw [heval]
  unfold thresholdSign boolSign evalPTF
  have hiff : (0 : ℝ) ≤ ((P.eval fun i => boolToInt (x i) : ℤ) : ℝ) - (θ : ℝ) ↔
      θ ≤ P.eval fun i => boolToInt (x i) := by
    rw [sub_nonneg, Int.cast_le]
  by_cases h : θ ≤ P.eval fun i => boolToInt (x i)
  · simp [h, hiff.mpr h]
  · simp [h, mt hiff.mp h]

/-- **Gotsman–Linial Theorem for `RhoFloor.PTFFloor.evalPTF`:**
For EVERY integer polynomial `P : MvPolynomial (Fin n) ℤ` and EVERY threshold `θ : ℤ`,
`averageSensitivity (fun x => boolSign (evalPTF P θ x)) ≤ 8 * P.totalDegree * √n`. -/
theorem evalPTF_averageSensitivity_le_eight_mul_deg_sqrt {n : ℕ}
    (P : MvPolynomial (Fin n) ℤ) (θ : ℤ) :
    averageSensitivity (fun x => boolSign (evalPTF P θ x)) ≤
      8 * (P.totalDegree : ℝ) * Real.sqrt (n : ℝ) := by
  rw [averageSensitivity_congr fun x => (realPolyOfIntPTF_threshold_eq P θ x).symm]
  exact ptf_averageSensitivity_le_eight_mul_deg_sqrt
    (realPolyOfIntPTF P θ) (realPolyOfIntPTF_totalDegree_le P θ)

/-- **Unrestricted-Degree PTF Lower Bound from Average Sensitivity (`ptf_degree_ge_of_averageSensitivity`):**
Whenever `0 < n` and `f` agrees with `if evalPTF P θ x then 1 else -1`, the total degree of `P`
must satisfy `averageSensitivity f / (8 * √n) ≤ P.totalDegree`. -/
theorem ptf_degree_ge_of_averageSensitivity {n : ℕ} (hn : 0 < n)
    (P : MvPolynomial (Fin n) ℤ) (θ : ℤ) (f : Cube n → ℝ)
    (hf : ∀ x, f x = if evalPTF P θ x then 1 else -1) :
    averageSensitivity f / (8 * Real.sqrt (n : ℝ)) ≤ (P.totalDegree : ℝ) := by
  have hpos : 0 < 8 * Real.sqrt (n : ℝ) :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
  rw [div_le_iff₀ hpos]
  have hbound := evalPTF_averageSensitivity_le_eight_mul_deg_sqrt P θ
  rw [averageSensitivity_congr hf]
  simpa only [boolSign, mul_assoc, mul_left_comm, mul_comm] using hbound

/-! ## 7. Boolean Noise Sensitivity (`NS_η(f) ≤ 8√2 d √η`) -/

/-- Exact Hamming-distance noise kernel `η^{dist(x, y)} * (1 - η)^{n - dist(x, y)}`. -/
def noiseKernel (n : ℕ) (η : ℝ) (x y : Cube n) : ℝ :=
  η ^ hammingDist x y * (1 - η) ^ (n - hammingDist x y)

/-- Exact finite-cube Boolean noise sensitivity
`NS_η(f) = 2^{-n} ∑_{x, y} 1_{f(x) ≠ f(y)} η^{dist(x,y)} (1 - η)^{n - dist(x,y)}`. -/
def noiseSensitivity (n : ℕ) (η : ℝ) (f : Cube n → ℝ) : ℝ := by
  classical
  exact (1 / (2 : ℝ) ^ n) *
    ∑ x : Cube n, ∑ y : Cube n, if f x ≠ f y then noiseKernel n η x y else 0

/-- Real-valued Walsh character `χ_S(x) = ∏_{i ∈ S} cubeCoord x i`. -/
def realWalsh {n : ℕ} (S : Finset (Fin n)) (x : Cube n) : ℝ :=
  ∏ i ∈ S, cubeCoord x i

/-- Uniformly normalized Fourier coefficient `f̂(S) = 2^{-n} ∑_x f(x) χ_S(x)`. -/
def fourierCoeff {n : ℕ} (f : Cube n → ℝ) (S : Finset (Fin n)) : ℝ :=
  (1 / (2 : ℝ) ^ n) * ∑ x : Cube n, f x * realWalsh S x

theorem noiseKernel_eq_prod (n : ℕ) (η : ℝ) (x y : Cube n) :
    noiseKernel n η x y = ∏ i : Fin n, if x i ≠ y i then η else 1 - η := by
  classical
  unfold noiseKernel
  rw [Finset.prod_ite]
  simp only [Finset.prod_const]
  congr 1
  have hcard :
      (Finset.univ.filter fun i : Fin n => x i ≠ y i).card +
        (Finset.univ.filter fun i : Fin n => ¬ x i ≠ y i).card = n := by
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin n => x i ≠ y i)
        (Finset.univ.filter fun i : Fin n => ¬ x i ≠ y i) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion : (Finset.univ.filter fun i : Fin n => x i ≠ y i) ∪
        (Finset.univ.filter fun i : Fin n => ¬ x i ≠ y i) = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact em (x i ≠ y i)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hsub : (Finset.univ.filter fun i : Fin n => ¬ x i ≠ y i).card = n - hammingDist x y := by
    unfold hammingDist; omega
  rw [hsub]

theorem sum_noiseKernel (n : ℕ) (η : ℝ) (x : Cube n) :
    (∑ y : Cube n, noiseKernel n η x y) = 1 := by
  simp_rw [noiseKernel_eq_prod]
  rw [← Fintype.prod_sum fun (i : Fin n) (b : Bool) => if x i ≠ b then η else 1 - η]
  apply Finset.prod_eq_one
  intro i _
  cases hxi : x i <;> simp

theorem noiseKernel_eq_fourier (n : ℕ) (η : ℝ) (x y : Cube n) :
    noiseKernel n η x y =
      (1 / (2 : ℝ) ^ n) *
        ∑ S : Finset (Fin n), (1 - 2 * η) ^ S.card * realWalsh S x * realWalsh S y := by
  rw [noiseKernel_eq_prod]
  have hcoord : ∀ i : Fin n,
      (if x i ≠ y i then η else 1 - η) =
        (1 / 2 : ℝ) * (1 + (1 - 2 * η) * cubeCoord x i * cubeCoord y i) := fun i => by
    cases hx : x i <;> cases hy : y i <;> simp [cubeCoord, hx, hy] <;> ring
  simp_rw [hcoord, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    one_div_pow]
  congr 1
  rw [Finset.prod_one_add, Finset.powerset_univ]
  apply Finset.sum_congr rfl
  intro S _
  simp only [Finset.prod_mul_distrib, Finset.prod_const, realWalsh]

private theorem noiseKernel_zero (n : ℕ) (x y : Cube n) :
    noiseKernel n 0 x y = if x = y then 1 else 0 := by
  by_cases hxy : x = y
  · subst y; simp [noiseKernel]
  · have hne : hammingDist x y ≠ 0 := hammingDist_ne_zero.mpr hxy
    simp [noiseKernel, hxy, zero_pow hne]

private theorem noiseCorrelation_eq_fourier {n : ℕ} (η : ℝ) (f : Cube n → ℝ) :
    (1 / (2 : ℝ) ^ n) * ∑ x : Cube n, ∑ y : Cube n, noiseKernel n η x y * (f x * f y) =
      ∑ S : Finset (Fin n), (1 - 2 * η) ^ S.card * (fourierCoeff f S) ^ 2 := by
  calc
    (1 / (2 : ℝ) ^ n) * ∑ x : Cube n, ∑ y : Cube n, noiseKernel n η x y * (f x * f y)
        = (1 / (2 : ℝ) ^ n) * (1 / (2 : ℝ) ^ n) *
            ∑ x : Cube n, ∑ y : Cube n, ∑ S : Finset (Fin n),
              (1 - 2 * η) ^ S.card * (f x * realWalsh S x) * (f y * realWalsh S y) := by
          rw [mul_assoc]
          congr 1
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro x _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro y _
          rw [noiseKernel_eq_fourier]
          rw [mul_assoc, Finset.sum_mul]
          congr 1
          apply Finset.sum_congr rfl; intro S _; ring
    _ = ∑ S : Finset (Fin n),
          (1 - 2 * η) ^ S.card *
            ((1 / (2 : ℝ) ^ n) * ∑ x : Cube n, f x * realWalsh S x) *
            ((1 / (2 : ℝ) ^ n) * ∑ y : Cube n, f y * realWalsh S y) := by
          have hswap :
              (∑ x : Cube n, ∑ y : Cube n, ∑ S : Finset (Fin n),
                  (1 - 2 * η) ^ S.card * (f x * realWalsh S x) * (f y * realWalsh S y)) =
                ∑ S : Finset (Fin n), ∑ x : Cube n, ∑ y : Cube n,
                  (1 - 2 * η) ^ S.card * (f x * realWalsh S x) * (f y * realWalsh S y) := by
            calc
              _ = ∑ x : Cube n, ∑ S : Finset (Fin n), ∑ y : Cube n,
                    (1 - 2 * η) ^ S.card * (f x * realWalsh S x) * (f y * realWalsh S y) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = _ := Finset.sum_comm
          rw [hswap, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro S _
          have hinner :
              (∑ x : Cube n, ∑ y : Cube n,
                  (1 - 2 * η) ^ S.card * (f x * realWalsh S x) * (f y * realWalsh S y)) =
                (1 - 2 * η) ^ S.card *
                  (∑ x : Cube n, f x * realWalsh S x) * (∑ y : Cube n, f y * realWalsh S y) := by
            calc
              (∑ x : Cube n, ∑ y : Cube n,
                  (1 - 2 * η) ^ S.card * (f x * realWalsh S x) * (f y * realWalsh S y))
                  = ∑ x : Cube n, ((1 - 2 * η) ^ S.card * (f x * realWalsh S x)) *
                      ∑ y : Cube n, f y * realWalsh S y :=
                    Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
              _ = (∑ x : Cube n, (1 - 2 * η) ^ S.card * (f x * realWalsh S x)) *
                    ∑ y : Cube n, f y * realWalsh S y := (Finset.sum_mul _ _ _).symm
              _ = (1 - 2 * η) ^ S.card * (∑ x : Cube n, f x * realWalsh S x) *
                    ∑ y : Cube n, f y * realWalsh S y := by rw [← Finset.mul_sum]
          rw [hinner]; ring
    _ = ∑ S : Finset (Fin n), (1 - 2 * η) ^ S.card * (fourierCoeff f S) ^ 2 := by
          apply Finset.sum_congr rfl; intro S _
          unfold fourierCoeff; ring

/-- Parseval's identity for `±1`-valued functions on the Boolean cube. -/
theorem parseval_sign_valued {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, f x = 1 ∨ f x = -1) :
    (∑ S : Finset (Fin n), (fourierCoeff f S) ^ 2) = 1 := by
  have h0 := noiseCorrelation_eq_fourier (n := n) 0 f
  simp only [mul_zero, sub_zero, one_pow, one_mul] at h0
  rw [← h0]
  have hinner : ∀ x : Cube n, (∑ y : Cube n, noiseKernel n 0 x y * (f x * f y)) = 1 := by
    intro x
    simp_rw [noiseKernel_zero, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq Finset.univ x]
    simp only [Finset.mem_univ, ↓reduceIte]
    rcases hf x with hx | hx <;> norm_num [hx]
  simp_rw [hinner]
  simp [binomialDenominator_ne_zero n]

/-- **Exact Walsh–Fourier Formula for Boolean Noise Sensitivity:**
For every `±1`-valued `f : Cube n → ℝ`,
`NS_η(f) = (1 / 2) * ∑_S (1 - (1 - 2η)^|S|) * f̂(S)^2`. -/
theorem noiseSensitivity_eq_fourier {n : ℕ} (η : ℝ) {f : Cube n → ℝ}
    (hf : ∀ x, f x = 1 ∨ f x = -1) :
    noiseSensitivity n η f =
      (1 / 2 : ℝ) * ∑ S : Finset (Fin n), (1 - (1 - 2 * η) ^ S.card) * (fourierCoeff f S) ^ 2 := by
  classical
  have hind : ∀ x y : Cube n,
      (if f x ≠ f y then noiseKernel n η x y else 0) =
        (1 / 2 : ℝ) * (noiseKernel n η x y - noiseKernel n η x y * (f x * f y)) := by
    intro x y
    rcases hf x with hx | hx <;> rcases hf y with hy | hy <;>
      simp [hx, hy] <;> norm_num <;> ring
  unfold noiseSensitivity
  simp_rw [hind, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hsum1 : (1 / (2 : ℝ) ^ n) * ∑ x : Cube n, ∑ y : Cube n, noiseKernel n η x y = 1 := by
    simp_rw [sum_noiseKernel]
    simp [binomialDenominator_ne_zero n]
  calc
    (1 / (2 : ℝ) ^ n) *
        ((1 / 2 : ℝ) *
          ((∑ x : Cube n, ∑ y : Cube n, noiseKernel n η x y) -
            ∑ x : Cube n, ∑ y : Cube n, noiseKernel n η x y * (f x * f y)))
        = (1 / 2 : ℝ) *
            ((1 / (2 : ℝ) ^ n) * (∑ x : Cube n, ∑ y : Cube n, noiseKernel n η x y) -
              (1 / (2 : ℝ) ^ n) *
                (∑ x : Cube n, ∑ y : Cube n, noiseKernel n η x y * (f x * f y))) := by ring
    _ = (1 / 2 : ℝ) * (1 - ∑ S : Finset (Fin n), (1 - 2 * η) ^ S.card * (fourierCoeff f S) ^ 2) := by
          rw [hsum1, noiseCorrelation_eq_fourier]
    _ = (1 / 2 : ℝ) *
          ∑ S : Finset (Fin n), (1 - (1 - 2 * η) ^ S.card) * (fourierCoeff f S) ^ 2 := by
          congr 1
          have h1 : (1 : ℝ) - ∑ S : Finset (Fin n), (1 - 2 * η) ^ S.card * (fourierCoeff f S) ^ 2 =
              (∑ S : Finset (Fin n), (fourierCoeff f S) ^ 2) -
                ∑ S : Finset (Fin n), (1 - 2 * η) ^ S.card * (fourierCoeff f S) ^ 2 := by
            rw [parseval_sign_valued hf]
          rw [h1, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro S _; ring

/-- Monotonicity of Boolean noise sensitivity in `η ≤ 1/2` for `±1`-valued functions. -/
theorem noiseSensitivity_mono {n : ℕ} {η₁ η₂ : ℝ} (h12 : η₁ ≤ η₂)
    (h2 : η₂ ≤ 1 / 2) {f : Cube n → ℝ} (hf : ∀ x, f x = 1 ∨ f x = -1) :
    noiseSensitivity n η₁ f ≤ noiseSensitivity n η₂ f := by
  rw [noiseSensitivity_eq_fourier η₁ hf, noiseSensitivity_eq_fourier η₂ hf]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro S _
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hpow : (1 - 2 * η₂) ^ S.card ≤ (1 - 2 * η₁) ^ S.card :=
    pow_le_pow_left₀ (by linarith) (by linarith) S.card
  linarith

/-- DRST random-bucketing restriction of `f : Cube n → ℝ` along signs `a : Cube n` and bucket map
`b : Fin n → Fin q`: `z ↦ f (fun i => a i == z (b i))`. -/
def bucketRestrict {n q : ℕ} (a : Cube n) (b : Fin n → Fin q) (f : Cube n → ℝ) : Cube q → ℝ :=
  fun z => f fun i => (a i == z (b i))

/-- Polynomial substitution corresponding to `bucketRestrict a b`:
substitutes `X_i ↦ (cubeCoord a i) * X_{b(i)}`. -/
def bucketPoly {n q : ℕ} (a : Cube n) (b : Fin n → Fin q) (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin q) ℝ :=
  MvPolynomial.eval₂ MvPolynomial.C
    (fun i => MvPolynomial.C (cubeCoord a i) * MvPolynomial.X (b i)) p

private theorem bucketPoly_totalDegree_le {n q : ℕ} (a : Cube n) (b : Fin n → Fin q)
    (p : MvPolynomial (Fin n) ℝ) :
    (bucketPoly a b p).totalDegree ≤ p.totalDegree := by
  unfold bucketPoly
  have h := totalDegree_eval₂_le_of_deg_le_one (RingHom.id ℝ)
    (fun i => MvPolynomial.C (cubeCoord a i) * MvPolynomial.X (b i)) (fun i => by
      have hmul := MvPolynomial.totalDegree_mul (MvPolynomial.C (cubeCoord a i))
        (MvPolynomial.X (b i))
      simpa only [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X] using hmul) p
  simpa using h

private theorem bucketPoly_eval {n q : ℕ} (a : Cube n) (b : Fin n → Fin q)
    (p : MvPolynomial (Fin n) ℝ) (z : Cube q) :
    (bucketPoly a b p).eval (cubeCoord z) =
      p.eval (cubeCoord fun i => (a i == z (b i))) := by
  unfold bucketPoly
  rw [MvPolynomial.eval_eval₂]
  have hcomp : (MvPolynomial.eval (cubeCoord z)).comp MvPolynomial.C = RingHom.id ℝ := by
    ext; simp
  rw [hcomp]
  change MvPolynomial.eval _ p = MvPolynomial.eval _ p
  refine congrArg (fun v => MvPolynomial.eval v p) (funext fun i => ?_)
  simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  cases ha : a i <;> cases hz : z (b i) <;> simp [cubeCoord, ha, hz]

private theorem cube_beq_flip_mask {n q : ℕ} (a : Cube n) (b : Fin n → Fin q)
    (z : Cube q) (j : Fin q) :
    (fun i : Fin n => (a i == flip j z (b i))) =
      fun i : Fin n => if b i = j then !(a i == z (b i)) else (a i == z (b i)) := by
  funext i
  by_cases hbi : b i = j
  · subst hbi
    rw [ite_eq_left rfl, flip_apply_same]
    cases a i <;> cases z (b i) <;> rfl
  · rw [ite_eq_right hbi, flip_apply_ne j z (b i) hbi]

/-- **Exact DRST Random-Bucketing Identity:**
For every `q ≥ 1` and every `f : Cube n → ℝ`,
`NS_{1/q}(f)` equals `(1 / q)` times the uniform average of `I(bucketRestrict a b f)` over all
`(a, b) ∈ Cube n × (Fin n → Fin q)`. -/
theorem noiseSensitivity_inv_nat_eq_avg_bucket_sensitivity {n q : ℕ} (hq : 1 ≤ q)
    (f : Cube n → ℝ) :
    noiseSensitivity n (1 / (q : ℝ)) f =
      (1 / ((2 : ℝ) ^ n * (q : ℝ) ^ n * (q : ℝ))) *
        ∑ a : Cube n, ∑ b : Fin n → Fin q, averageSensitivity (bucketRestrict a b f) := by
  classical
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  have h2q_ne : (2 : ℝ) ^ q ≠ 0 := binomialDenominator_ne_zero q
  let maskFlip : Fin q → (Fin n → Fin q) → Cube n → Cube n :=
    fun j b x i => if b i = j then !(x i) else x i
  -- Step 1: Expand `averageSensitivity (bucketRestrict a b f)` and shift `a` to `x = (a == z ∘ b)`.
  have hstep1 :
      (∑ a : Cube n, ∑ b : Fin n → Fin q, averageSensitivity (bucketRestrict a b f)) =
        (1 / (2 : ℝ) ^ q) *
          ∑ b : Fin n → Fin q, ∑ j : Fin q, ∑ _z : Cube q, ∑ x : Cube n,
            if f x ≠ f (maskFlip j b x) then (1 : ℝ) else 0 := by
    calc
      (∑ a : Cube n, ∑ b : Fin n → Fin q, averageSensitivity (bucketRestrict a b f))
          = ∑ b : Fin n → Fin q, ∑ a : Cube n,
              (1 / (2 : ℝ) ^ q) *
                ∑ j : Fin q, ∑ z : Cube q,
                  if bucketRestrict a b f z ≠ bucketRestrict a b f (flip j z) then (1 : ℝ) else 0 := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro b _
            apply Finset.sum_congr rfl; intro a _
            unfold averageSensitivity sensitiveVertices
            rw [← Finset.sum_div, div_eq_mul_inv, mul_comm, one_div]
            congr 1
            simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Nat.cast_ite,
              Nat.cast_one, Nat.cast_zero]
      _ = (1 / (2 : ℝ) ^ q) *
            ∑ b : Fin n → Fin q, ∑ j : Fin q, ∑ z : Cube q, ∑ a : Cube n,
              if bucketRestrict a b f z ≠ bucketRestrict a b f (flip j z) then (1 : ℝ) else 0 := by
            simp_rw [← Finset.mul_sum]
            congr 1
            apply Finset.sum_congr rfl; intro b _
            calc
              (∑ a : Cube n, ∑ j : Fin q, ∑ z : Cube q,
                  if bucketRestrict a b f z ≠ bucketRestrict a b f (flip j z) then (1 : ℝ) else 0)
                  = ∑ j : Fin q, ∑ a : Cube n, ∑ z : Cube q,
                      if bucketRestrict a b f z ≠ bucketRestrict a b f (flip j z) then (1 : ℝ) else 0 :=
                    Finset.sum_comm
              _ = ∑ j : Fin q, ∑ z : Cube q, ∑ a : Cube n,
                    if bucketRestrict a b f z ≠ bucketRestrict a b f (flip j z) then (1 : ℝ) else 0 :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = (1 / (2 : ℝ) ^ q) *
            ∑ b : Fin n → Fin q, ∑ j : Fin q, ∑ _z : Cube q, ∑ x : Cube n,
              if f x ≠ f (maskFlip j b x) then (1 : ℝ) else 0 := by
            congr 1
            apply Finset.sum_congr rfl; intro b _
            apply Finset.sum_congr rfl; intro j _
            apply Finset.sum_congr rfl; intro z _
            let e : Cube n ≃ Cube n :=
              { toFun := fun a i => (a i == z (b i))
                invFun := fun x i => (x i == z (b i))
                left_inv := fun a => funext fun i => by dsimp only; cases a i <;> cases z (b i) <;> rfl
                right_inv := fun x => funext fun i => by dsimp only; cases x i <;> cases z (b i) <;> rfl }
            rw [← Equiv.sum_comp e (fun x : Cube n => if f x ≠ f (maskFlip j b x) then (1 : ℝ) else 0)]
            apply Finset.sum_congr rfl; intro a _
            simp only [e, Equiv.coe_fn_mk, bucketRestrict, maskFlip, cube_beq_flip_mask]
  -- Step 2: Count bucket maps `b : Fin n → Fin q` hitting `maskFlip j b x = y`.
  have hbucket_count : ∀ (j : Fin q) (x y : Cube n),
      (∑ b : Fin n → Fin q, if maskFlip j b x = y then (1 : ℝ) else 0) =
        (q : ℝ) ^ n * noiseKernel n (1 / (q : ℝ)) x y := by
    intro j x y
    have hprod : ∀ b : Fin n → Fin q,
        (if maskFlip j b x = y then (1 : ℝ) else 0) =
          ∏ i : Fin n, if maskFlip j b x i = y i then (1 : ℝ) else 0 := by
      intro b
      by_cases h : maskFlip j b x = y
      · rw [ite_eq_left h]
        exact (Finset.prod_eq_one fun i _ => ite_eq_left (congrFun h i)).symm
      · rw [ite_eq_right h]
        have hex : ∃ i : Fin n, maskFlip j b x i ≠ y i := by
          by_contra hall
          exact h (funext fun i => not_not.mp (not_exists.mp hall i))
        obtain ⟨i, hi⟩ := hex
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm
    simp_rw [hprod]
    rw [← Fintype.prod_sum fun (i : Fin n) (c : Fin q) =>
      if (if c = j then !(x i) else x i) = y i then (1 : ℝ) else 0]
    have hqpow : (q : ℝ) ^ n = ∏ _i : Fin n, (q : ℝ) := by
      simp [Finset.prod_const]
    rw [noiseKernel_eq_prod, hqpow, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hxy : x i ≠ y i
    · rw [ite_eq_left hxy]
      have hcond : ∀ c : Fin q, ((if c = j then !(x i) else x i) = y i) ↔ c = j := by
        intro c
        by_cases hcj : c = j
        · subst hcj; cases hx : x i <;> cases hy : y i <;> simp_all
        · simp [hcj, hxy]
      simp_rw [hcond]
      rw [Finset.sum_ite_eq' Finset.univ j]
      simp [hq_ne]
    · rw [ite_eq_right hxy]
      have heq : x i = y i := not_ne_iff.mp hxy
      have hcond : ∀ c : Fin q, ((if c = j then !(x i) else x i) = y i) ↔ c ≠ j := by
        intro c
        by_cases hcj : c = j
        · subst hcj; rw [← heq]; cases x i <;> simp
        · simp [hcj, heq]
      simp_rw [hcond, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : (Finset.univ.filter fun c : Fin q => c ≠ j).card = q - 1 := by
        have h1 : (Finset.univ.filter fun c : Fin q => c ≠ j) = Finset.univ.erase j := by
          ext c; simp
        rw [h1, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      rw [hcard, Nat.cast_sub hq, Nat.cast_one]
      field_simp [hq_ne]
  -- Step 3: Cancel `2^q`, `q^n`, and `q`.
  rw [hstep1]
  have hsum_z :
      (∑ b : Fin n → Fin q, ∑ j : Fin q, ∑ _z : Cube q, ∑ x : Cube n,
          if f x ≠ f (maskFlip j b x) then (1 : ℝ) else 0) =
        (2 : ℝ) ^ q *
          ∑ j : Fin q, ∑ x : Cube n, ∑ y : Cube n,
            (if f x ≠ f y then (1 : ℝ) else 0) *
              (∑ b : Fin n → Fin q, if maskFlip j b x = y then (1 : ℝ) else 0) := by
    have hz_const : ∀ (b : Fin n → Fin q) (j : Fin q),
        (∑ _z : Cube q, ∑ x : Cube n, if f x ≠ f (maskFlip j b x) then (1 : ℝ) else 0) =
          (2 : ℝ) ^ q * ∑ x : Cube n, if f x ≠ f (maskFlip j b x) then (1 : ℝ) else 0 := by
      intro b j
      rw [Finset.sum_const, Finset.card_univ, card_cube, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    simp_rw [hz_const, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    calc
      (∑ b : Fin n → Fin q, ∑ x : Cube n, if f x ≠ f (maskFlip j b x) then (1 : ℝ) else 0)
          = ∑ x : Cube n, ∑ b : Fin n → Fin q,
              ∑ y : Cube n,
                if maskFlip j b x = y then (if f x ≠ f y then (1 : ℝ) else 0) else 0 := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro x _
            apply Finset.sum_congr rfl; intro b _
            rw [Finset.sum_ite_eq Finset.univ (maskFlip j b x)]
            simp
      _ = ∑ x : Cube n, ∑ y : Cube n,
            (if f x ≠ f y then (1 : ℝ) else 0) *
              (∑ b : Fin n → Fin q, if maskFlip j b x = y then (1 : ℝ) else 0) := by
            apply Finset.sum_congr rfl; intro x _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro y _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro b _
            by_cases hm : maskFlip j b x = y <;> simp [hm]
  rw [hsum_z]
  simp_rw [hbucket_count]
  have hj_const :
      (∑ _j : Fin q, ∑ x : Cube n, ∑ y : Cube n,
          (if f x ≠ f y then (1 : ℝ) else 0) * ((q : ℝ) ^ n * noiseKernel n (1 / (q : ℝ)) x y)) =
        (q : ℝ) * (q : ℝ) ^ n *
          ∑ x : Cube n, ∑ y : Cube n, if f x ≠ f y then noiseKernel n (1 / (q : ℝ)) x y else 0 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro y _
    by_cases hne : f x ≠ f y <;> simp [hne]
  rw [hj_const]
  unfold noiseSensitivity
  have hqn_ne : (q : ℝ) ^ n ≠ 0 := pow_ne_zero n hq_ne
  have h2n_ne : (2 : ℝ) ^ n ≠ 0 := binomialDenominator_ne_zero n
  field_simp [h2q_ne, hq_ne, hqn_ne, h2n_ne]

/-- **Random-Bucketing Noise Sensitivity Bound at Rate `1/q` (`ptf_noiseSensitivity_inv_nat_le`):**
For every integer `q ≥ 2` and every degree-`≤ d` real polynomial `p : MvPolynomial (Fin n) ℝ`,
`NS_{1/q}(sgn(p)) ≤ 8 d / √q`. -/
theorem ptf_noiseSensitivity_inv_nat_le {n d q : ℕ} (hq : 2 ≤ q)
    (p : MvPolynomial (Fin n) ℝ) (hd : p.totalDegree ≤ d) :
    noiseSensitivity n (1 / (q : ℝ)) (fun x => thresholdSign (p.eval (cubeCoord x))) ≤
      8 * (d : ℝ) / Real.sqrt (q : ℝ) := by
  have hq1 : 1 ≤ q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdenom_pos : 0 < (2 : ℝ) ^ n * (q : ℝ) ^ n * (q : ℝ) :=
    mul_pos (mul_pos (binomialDenominator_pos n) (pow_pos hq_pos n)) hq_pos
  rw [noiseSensitivity_inv_nat_eq_avg_bucket_sensitivity hq1]
  have havg : ∀ (a : Cube n) (b : Fin n → Fin q),
      averageSensitivity (bucketRestrict a b fun x => thresholdSign (p.eval (cubeCoord x))) ≤
        8 * (d : ℝ) * Real.sqrt (q : ℝ) := by
    intro a b
    have hcongr :
        averageSensitivity (bucketRestrict a b fun x => thresholdSign (p.eval (cubeCoord x))) =
          averageSensitivity (fun z => thresholdSign ((bucketPoly a b p).eval (cubeCoord z))) := by
      apply averageSensitivity_congr
      intro z
      simp only [bucketRestrict, bucketPoly_eval]
    rw [hcongr]
    exact ptf_averageSensitivity_le_eight_mul_deg_sqrt (bucketPoly a b p)
      ((bucketPoly_totalDegree_le a b p).trans hd)
  calc
    (1 / ((2 : ℝ) ^ n * (q : ℝ) ^ n * (q : ℝ))) *
        ∑ a : Cube n, ∑ b : Fin n → Fin q,
          averageSensitivity (bucketRestrict a b fun x => thresholdSign (p.eval (cubeCoord x)))
        ≤ (1 / ((2 : ℝ) ^ n * (q : ℝ) ^ n * (q : ℝ))) *
            ∑ _a : Cube n, ∑ _b : Fin n → Fin q, (8 * (d : ℝ) * Real.sqrt (q : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (div_nonneg zero_le_one hdenom_pos.le)
          exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => havg a b
    _ = 8 * (d : ℝ) * Real.sqrt (q : ℝ) / (q : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          have hqn_ne : (q : ℝ) ^ n ≠ 0 := pow_ne_zero n (ne_of_gt hq_pos)
          have h2n_ne : (2 : ℝ) ^ n ≠ 0 := binomialDenominator_ne_zero n
          have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
          field_simp [h2n_ne, hqn_ne, hq_ne]
    _ = 8 * (d : ℝ) / Real.sqrt (q : ℝ) := by
          have hsq : Real.sqrt (q : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hq_pos)
          rw [eq_div_iff hsq, div_mul_eq_mul_div, mul_assoc, Real.mul_self_sqrt hq_pos.le,
            mul_div_cancel_right₀ _ (ne_of_gt hq_pos)]

/-- **Boolean Noise Sensitivity Theorem for Real PTFs (`ptf_noiseSensitivity_le`):**
For every `0 < η ≤ 1/2` and every degree-`≤ d` real polynomial `p : MvPolynomial (Fin n) ℝ`,
`NS_η(sgn(p)) ≤ 8√2 * d * √η`. -/
theorem ptf_noiseSensitivity_le {n d : ℕ} {η : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    (p : MvPolynomial (Fin n) ℝ) (hd : p.totalDegree ≤ d) :
    noiseSensitivity n η (fun x => thresholdSign (p.eval (cubeCoord x))) ≤
      8 * Real.sqrt 2 * (d : ℝ) * Real.sqrt η := by
  let q : ℕ := Nat.floor (1 / η)
  have hinv_ge : (2 : ℝ) ≤ 1 / η := by
    rw [le_div_iff₀ hη0]; linarith
  have hq2 : 2 ≤ q := Nat.le_floor hinv_ge
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_le : (q : ℝ) ≤ 1 / η := Nat.floor_le (div_nonneg zero_le_one hη0.le)
  have hη_le_invq : η ≤ 1 / (q : ℝ) := by
    rw [le_div_iff₀ hq_pos]
    have hmul : η * (q : ℝ) ≤ η * (1 / η) := mul_le_mul_of_nonneg_left hq_le hη0.le
    rw [mul_one_div_cancel (ne_of_gt hη0)] at hmul
    linarith
  have hinvq_le : 1 / (q : ℝ) ≤ 1 / 2 := by
    rw [one_div_le_one_div hq_pos (by norm_num)]
    exact_mod_cast hq2
  have hmono := noiseSensitivity_mono hη_le_invq hinvq_le
    (fun x => thresholdSign_cases (p.eval (cubeCoord x)))
  have hbuck := ptf_noiseSensitivity_inv_nat_le hq2 p hd
  have hlt : 1 / η < (q : ℝ) + 1 := Nat.lt_floor_add_one (1 / η)
  have h1q_le : 1 / (q : ℝ) ≤ 2 * η := by
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
    have h2q : 1 / η ≤ 2 * (q : ℝ) := by linarith
    have hmul : η * (1 / η) ≤ η * (2 * (q : ℝ)) := mul_le_mul_of_nonneg_left h2q hη0.le
    rw [mul_one_div_cancel (ne_of_gt hη0)] at hmul
    rw [div_le_iff₀ hq_pos]
    linarith
  have hsqrt : 1 / Real.sqrt (q : ℝ) ≤ Real.sqrt 2 * Real.sqrt η := by
    calc
      1 / Real.sqrt (q : ℝ) = Real.sqrt (1 / (q : ℝ)) := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
      _ ≤ Real.sqrt (2 * η) := Real.sqrt_le_sqrt h1q_le
      _ = Real.sqrt 2 * Real.sqrt η := Real.sqrt_mul (by norm_num) η
  calc
    noiseSensitivity n η (fun x => thresholdSign (p.eval (cubeCoord x)))
        ≤ noiseSensitivity n (1 / (q : ℝ)) (fun x => thresholdSign (p.eval (cubeCoord x))) := hmono
    _ ≤ 8 * (d : ℝ) / Real.sqrt (q : ℝ) := hbuck
    _ = (8 * (d : ℝ)) * (1 / Real.sqrt (q : ℝ)) := by ring
    _ ≤ (8 * (d : ℝ)) * (Real.sqrt 2 * Real.sqrt η) :=
      mul_le_mul_of_nonneg_left hsqrt (by positivity)
    _ = 8 * Real.sqrt 2 * (d : ℝ) * Real.sqrt η := by ring

/-- **Boolean Noise Sensitivity Theorem for `RhoFloor.PTFFloor.evalPTF` (`evalPTF_noiseSensitivity_le`):**
For every `0 < η ≤ 1/2`, every integer polynomial `P : MvPolynomial (Fin n) ℤ`, and every
threshold `θ : ℤ`, `NS_η(boolSign ∘ evalPTF P θ) ≤ 8√2 * P.totalDegree * √η`. -/
theorem evalPTF_noiseSensitivity_le {n : ℕ} {η : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    (P : MvPolynomial (Fin n) ℤ) (θ : ℤ) :
    noiseSensitivity n η (fun x => boolSign (evalPTF P θ x)) ≤
      8 * Real.sqrt 2 * (P.totalDegree : ℝ) * Real.sqrt η := by
  have hcongr :
      (fun x => boolSign (evalPTF P θ x)) =
        fun x => thresholdSign ((realPolyOfIntPTF P θ).eval (cubeCoord x)) :=
    funext fun x => (realPolyOfIntPTF_threshold_eq P θ x).symm
  rw [hcongr]
  exact ptf_noiseSensitivity_le hη0 hη1 (realPolyOfIntPTF P θ)
    (realPolyOfIntPTF_totalDegree_le P θ)

/-! ## 8. Unconditional Elliptic-Curve & `secp256k1` Unrestricted-Degree `PTF` Floors (`d = Ω(√n)`) -/

private theorem parityFn_flip_bit {n : ℕ} (x : Cube n) (v : Fin n) :
    parityFn n (flip v x) = !(parityFn n x) := by
  unfold parityFn
  have hflip_acc : ∀ (l : List (Fin n)) (u : Bool),
      l.foldl (fun b i => xor b (x i)) (!u) = !(l.foldl (fun b i => xor b (x i)) u) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons z zs ihz =>
        intro u
        simp only [List.foldl_cons]
        have hx : xor (!u) (x z) = !(xor u (x z)) := by cases u <;> cases x z <;> rfl
        rw [hx, ihz]
  have hgo : ∀ (l : List (Fin n)) (acc : Bool), l.Nodup →
      l.foldl (fun a i => xor a (flip v x i)) acc =
        if v ∈ l then !(l.foldl (fun a i => xor a (x i)) acc)
        else l.foldl (fun a i => xor a (x i)) acc := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons a rest ih =>
        intro acc hnod
        have hnc := List.nodup_cons.mp hnod
        simp only [List.foldl_cons, List.mem_cons]
        by_cases hav : a = v
        · subst hav
          rw [flip_apply_same, ite_eq_left (Or.inl rfl), ih _ hnc.2, ite_eq_right hnc.1]
          have hx0 : xor acc (!(x a)) = !(xor acc (x a)) := by cases acc <;> cases x a <;> rfl
          rw [hx0, hflip_acc]
        · have hva : v ≠ a := Ne.symm hav
          rw [flip_apply_ne v x a hav]
          simp only [hva, false_or]
          exact ih _ hnc.2
  rw [hgo (List.finRange n) false (List.nodup_finRange n)]
  simp only [List.mem_finRange, ↓reduceIte]

/-- **Exact Average Sensitivity of `Parity n` (`parity_averageSensitivity_eq`):**
Every coordinate flip toggles `parityFn n`, so `I(Parity n) = n`. -/
theorem parity_averageSensitivity_eq (n : ℕ) :
    averageSensitivity (fun x => boolSign (parityFn n x)) = (n : ℝ) := by
  classical
  unfold averageSensitivity
  have hcard : ∀ i : Fin n, (sensitiveVertices (fun x => boolSign (parityFn n x)) i).card = 2 ^ n := by
    intro i
    have huniv : sensitiveVertices (fun x => boolSign (parityFn n x)) i = Finset.univ := by
      ext x
      simp only [sensitiveVertices, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        boolSign_ne_iff, parityFn_flip_bit]
      cases parityFn n x <;> decide
    rw [huniv, Finset.card_univ, card_cube]
  simp_rw [hcard, Nat.cast_pow, Nat.cast_ofNat, div_self (binomialDenominator_ne_zero n)]
  simp

/-- **Unconditional Unrestricted-Degree `PTF` Floor for `Parity n`
(`parity_ptf_degree_ge_sqrt_div_eight`):**
Every integer polynomial `P : MvPolynomial (Fin n) ℤ` and threshold `θ : ℤ` computing `parityFn n`
satisfies `√n / 8 ≤ P.totalDegree`. -/
theorem parity_ptf_degree_ge_sqrt_div_eight {n : ℕ}
    (P : MvPolynomial (Fin n) ℤ) (θ : ℤ)
    (hcomp : ∀ x : Cube n, evalPTF P θ x = parityFn n x) :
    Real.sqrt (n : ℝ) / 8 ≤ (P.totalDegree : ℝ) := by
  cases n with
  | zero =>
      simp only [Nat.cast_zero, Real.sqrt_zero, zero_div]
      exact Nat.cast_nonneg _
  | succ m =>
      have hn : 0 < m + 1 := Nat.succ_pos m
      have hdeg := ptf_degree_ge_of_averageSensitivity hn P θ
        (fun x => boolSign (parityFn (m + 1) x))
        (fun x => by simp [boolSign, hcomp x])
      rw [parity_averageSensitivity_eq] at hdeg
      have hsqrt_pos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
      have hsqrt_ne : Real.sqrt ((m + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hsqrt_pos
      have heq : ((m + 1 : ℕ) : ℝ) / (8 * Real.sqrt ((m + 1 : ℕ) : ℝ)) =
          Real.sqrt ((m + 1 : ℕ) : ℝ) / 8 := by
        rw [div_eq_div_iff (mul_ne_zero (by norm_num) hsqrt_ne) (by norm_num)]
        have hsq : Real.sqrt ((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) :=
          Real.mul_self_sqrt (Nat.cast_nonneg _)
        linarith
      rwa [heq] at hdeg

private theorem parityFn_eq_countP_mod_two' {m : ℕ} (x : Cube m) :
    parityFn m x = decide (((List.finRange m).countP fun i => x i) % 2 = 1) := by
  unfold parityFn
  have hgo : ∀ (l : List (Fin m)) (acc : Bool),
      l.foldl (fun a i => xor a (x i)) acc =
        decide (((l.countP fun i => x i) + if acc then 1 else 0) % 2 = 1) := by
    intro l
    induction l with
    | nil => intro acc; cases acc <;> simp
    | cons a rest ih =>
        intro acc
        simp only [List.foldl_cons, ih, List.countP_cons]
        have hmod := Nat.mod_two_eq_zero_or_one (rest.countP fun i => x i)
        cases acc <;> cases hx : x a <;> rcases hmod with hm | hm <;>
          simp [hm, Nat.add_mod]
  simpa using hgo (List.finRange m) false

/-- **Unconditional Unrestricted-Degree `PTF` Floor for `m`-Point `secp256k1` Summation
(`secp256k1_iterAdd_dlog_lsb_ptf_degree_ge_sqrt_div_eight`):**
*(Multi-point summation + discrete-log parity readout, NOT single-point `ECDLP`.)*
For every `m < Secp256k1.n`, every integer PTF `(P, θ)` computing
`dlog_G (∑ i : Fin m, bitToSecp (x i)) % 2` must have degree `√m / 8 ≤ P.totalDegree`. -/
theorem secp256k1_iterAdd_dlog_lsb_ptf_degree_ge_sqrt_div_eight {m : ℕ}
    (hm : m < Secp256k1.n)
    (P : MvPolynomial (Fin m) ℤ) (θ : ℤ)
    (hcomp : ∀ x : Cube m,
      evalPTF P θ x = decide (secpDlog (secpIterAdd m (fun i => bitToSecp (x i))) % 2 = 1)) :
    Real.sqrt (m : ℝ) / 8 ≤ (P.totalDegree : ℝ) := by
  apply parity_ptf_degree_ge_sqrt_div_eight P θ
  intro x
  rw [hcomp x, secpIterAdd_bitToSecp]
  have hcnt_lt : ((List.finRange m).countP fun i => x i) < Secp256k1.n :=
    lt_of_le_of_lt (le_trans List.countP_le_length (by simp)) hm
  rw [secpDlog_nsmul_gen hcnt_lt, parityFn_eq_countP_mod_two']

/-- **Unconditional Unrestricted-Degree `PTF` Floor for Compressed `m`-Point `secp256k1` Summation
(`secp256k1_compressed_iterAdd_dlog_lsb_ptf_degree_ge_sqrt_div_eight`):**
*(Multi-point summation on `m * 257`-bit compressed public keys + discrete-log parity readout.)*
For every `m < Secp256k1.n`, every integer PTF `(P, θ)` on `m * 257` bits computing
`dlog_G (P₁ + ... + P_m) % 2` on `encodeCompressedSecpTuple Ps` satisfies `√m / 8 ≤ P.totalDegree`. -/
theorem secp256k1_compressed_iterAdd_dlog_lsb_ptf_degree_ge_sqrt_div_eight {m : ℕ}
    (hm : m < Secp256k1.n)
    (P : MvPolynomial (Fin (m * 257)) ℤ) (θ : ℤ)
    (hcomp : ∀ Ps : Fin m → Secp256k1.Subgroup,
      evalPTF P θ (encodeCompressedSecpTuple Ps) =
        decide (secpDlog (secpIterAdd m Ps) % 2 = 1)) :
    Real.sqrt (m : ℝ) / 8 ≤ (P.totalDegree : ℝ) := by
  let sub : Fin (m * 257) → MvPolynomial (Fin m) ℤ := fun j =>
    if encodeCompressedSecp 1 ⟨j.val % 257, Nat.mod_lt _ (by decide)⟩ then
      MvPolynomial.X ⟨j.val / 257, Nat.div_lt_of_lt_mul (by omega)⟩
    else 0
  let P' : MvPolynomial (Fin m) ℤ := MvPolynomial.eval₂ MvPolynomial.C sub P
  have hdeg : P'.totalDegree ≤ P.totalDegree := by
    have h := totalDegree_eval₂_le_of_deg_le_one (RingHom.id ℤ) sub (fun j => by
      dsimp only [sub]
      split_ifs <;> simp) P
    simpa [P'] using h
  have hcomp' : ∀ x : Cube m,
      evalPTF P' θ x = decide (secpDlog (secpIterAdd m (fun i => bitToSecp (x i))) % 2 = 1) := by
    intro x
    have hev : P'.eval (fun i => boolToInt (x i)) =
        P.eval (fun j => boolToInt (encodeCompressedSecpTuple (fun i => bitToSecp (x i)) j)) := by
      unfold P'
      rw [MvPolynomial.eval_eval₂]
      have hcomp_id : (MvPolynomial.eval fun i => boolToInt (x i)).comp MvPolynomial.C =
          RingHom.id ℤ := by ext; simp
      rw [hcomp_id]
      change MvPolynomial.eval _ P = MvPolynomial.eval _ P
      refine congrArg (fun v => MvPolynomial.eval v P) (funext fun j => ?_)
      unfold encodeCompressedSecpTuple bitToSecp encodeCompressedSecpPoint
      dsimp only [sub]
      by_cases hx : x ⟨j.val / 257, Nat.div_lt_of_lt_mul (by omega)⟩ = true
      · simp only [hx, ↓reduceIte, Secp256k1.gen_ne_zero, secpDlog_gen]
        by_cases hbit : encodeCompressedSecp 1 ⟨j.val % 257, Nat.mod_lt _ (by decide)⟩ = true
        · simp [hbit, hx, boolToInt]
        · have hbitf : encodeCompressedSecp 1 ⟨j.val % 257, Nat.mod_lt _ (by decide)⟩ = false :=
            Bool.eq_false_iff.mpr hbit
          simp [hbitf, boolToInt]
      · have hxf : x ⟨j.val / 257, Nat.div_lt_of_lt_mul (by omega)⟩ = false :=
          Bool.eq_false_iff.mpr hx
        simp only [hxf, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> simp [boolToInt, hxf]
    unfold evalPTF
    rw [hev]
    exact hcomp (fun i => bitToSecp (x i))
  have hlb := secp256k1_iterAdd_dlog_lsb_ptf_degree_ge_sqrt_div_eight hm P' θ hcomp'
  exact hlb.trans (Nat.cast_le.mpr hdeg)

/-- **General Elliptic-Curve Total-Sensitivity PTF Degree Floor
(`valid_edge_sensitive_ptf_degree_floor`):**
For ANY total Boolean function `f : Cube (ℓ + 1) → Bool` (such as an extension of `ECDLPBit` or
curve membership `x³ + 7 ∈ QR(𝔽_p)` on an `ℓ`-bit curve) whose total average sensitivity satisfies
`c * (ℓ + 1) ≤ averageSensitivity (boolSign ∘ f)`, EVERY integer PTF `evalPTF P θ` computing `f`
must satisfy **`(c / 8) * √(ℓ + 1) ≤ P.totalDegree`** — unconditionally scaling as `Ω(√ℓ)` across
ALL degrees `d`. -/
theorem valid_edge_sensitive_ptf_degree_floor {ℓ : ℕ} (c : ℝ)
    (f : Cube (ℓ + 1) → Bool)
    (hsens : c * ((ℓ + 1 : ℕ) : ℝ) ≤ averageSensitivity (boolSign ∘ f))
    (P : MvPolynomial (Fin (ℓ + 1)) ℤ) (θ : ℤ)
    (hcomp : ∀ x : Cube (ℓ + 1), evalPTF P θ x = f x) :
    (c / 8) * Real.sqrt ((ℓ + 1 : ℕ) : ℝ) ≤ (P.totalDegree : ℝ) := by
  have hn : 0 < ℓ + 1 := Nat.succ_pos ℓ
  have hdeg := ptf_degree_ge_of_averageSensitivity hn P θ (boolSign ∘ f)
    (fun x => by simp [Function.comp_apply, boolSign, hcomp x])
  have hsqrt_pos : 0 < Real.sqrt ((ℓ + 1 : ℕ) : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have h8sqrt_pos : 0 < 8 * Real.sqrt ((ℓ + 1 : ℕ) : ℝ) := mul_pos (by norm_num) hsqrt_pos
  calc
    (c / 8) * Real.sqrt ((ℓ + 1 : ℕ) : ℝ)
        = (c * ((ℓ + 1 : ℕ) : ℝ)) / (8 * Real.sqrt ((ℓ + 1 : ℕ) : ℝ)) := by
          rw [eq_div_iff (ne_of_gt h8sqrt_pos)]
          have hsq : Real.sqrt ((ℓ + 1 : ℕ) : ℝ) * Real.sqrt ((ℓ + 1 : ℕ) : ℝ) =
              ((ℓ + 1 : ℕ) : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
          calc
            (c / 8) * Real.sqrt ((ℓ + 1 : ℕ) : ℝ) * (8 * Real.sqrt ((ℓ + 1 : ℕ) : ℝ))
                = c * (Real.sqrt ((ℓ + 1 : ℕ) : ℝ) * Real.sqrt ((ℓ + 1 : ℕ) : ℝ)) := by ring
            _ = c * ((ℓ + 1 : ℕ) : ℝ) := by rw [hsq]
    _ ≤ averageSensitivity (boolSign ∘ f) / (8 * Real.sqrt ((ℓ + 1 : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right hsens h8sqrt_pos.le
    _ ≤ (P.totalDegree : ℝ) := hdeg

/-- General coordinate-influence lower bound from an injective family of sensitive inputs. -/
theorem influence_ge_of_injOn {α : Type*} {n : ℕ} (S : Finset α) (enc : α → Cube n)
    (f : Cube n → ℝ) (i : Fin n)
    (hmaps : ∀ a ∈ S, f (enc a) ≠ f (flip i (enc a)))
    (hinj : Set.InjOn enc S) :
    (S.card : ℝ) / (2 : ℝ) ^ n ≤ influence f i := by
  have hcard : S.card ≤ (sensitiveVertices f i).card :=
    Finset.card_le_card_of_injOn enc (fun a ha => mem_sensitiveVertices.mpr (hmaps a ha)) hinj
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) (binomialDenominator_pos n).le

/-- **Concrete `secp256k1` `y`-Parity Coordinate Influence Floor
(`secp256k1_sign_bit_influence_lower`):**
Directly from `encodeCompressedSecp_neg` and `secp256k1_lsb_negation_flip`, EVERY total Boolean
function `f : Cube 257 → Bool` agreeing with Bitcoin's `secp256k1` private-key `lsb(k)` on
`Icc 1 (n - 1)` has `y`-parity coordinate influence at least `(Secp256k1.n - 1) / 2^257`
(matching the full valid-key density on `{0, 1}^257`). -/
theorem secp256k1_sign_bit_influence_lower
    (f : Cube 257 → Bool)
    (hcomp : ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      f (encodeCompressedSecp k) = decide (k % 2 = 1)) :
    ((Secp256k1.n : ℝ) - 1) / (2 : ℝ) ^ 257 ≤
      influence (boolSign ∘ f) ⟨256, by decide⟩ := by
  have hn1 : 1 ≤ Secp256k1.n := by decide
  have hlb := influence_ge_of_injOn (Finset.Icc 1 (Secp256k1.n - 1)) encodeCompressedSecp
    (boolSign ∘ f) ⟨256, by decide⟩ (fun k hk => by
      have hk_bounds := Finset.mem_Icc.mp hk
      have hkn : k < Secp256k1.n := by omega
      have hnk_mem : Secp256k1.n - k ∈ Finset.Icc 1 (Secp256k1.n - 1) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hflip_eq : flip ⟨256, by decide⟩ (encodeCompressedSecp k) =
          encodeCompressedSecp (Secp256k1.n - k) := by
        rw [encodeCompressedSecp_neg hk_bounds.1 hkn]
        funext i
        by_cases hi : i = ⟨256, by decide⟩
        · subst hi
          rw [flip_apply_same, ite_eq_left rfl]
        · rw [flip_apply_ne ⟨256, by decide⟩ _ i hi, ite_eq_right hi]
      simp only [Function.comp_apply, boolSign_ne_iff, hflip_eq, hcomp k hk, hcomp _ hnk_mem,
        secp256k1_lsb_negation_flip hk_bounds.1 hkn]
      cases decide (k % 2 = 1) <;> decide)
    encodeCompressedSecp_injOn
  have hScard : (Finset.Icc 1 (Secp256k1.n - 1)).card = Secp256k1.n - 1 := by
    rw [Nat.card_Icc]; omega
  rw [hScard, Nat.cast_sub hn1, Nat.cast_one] at hlb
  exact hlb

set_option exponentiation.threshold 600 in
/-- Numerical corollary: the `y`-parity coordinate influence of EVERY total extension of
`secp256k1` private-key `lsb(k)` strictly exceeds `0.499999`. -/
theorem secp256k1_sign_bit_influence_gt
    (f : Cube 257 → Bool)
    (hcomp : ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      f (encodeCompressedSecp k) = decide (k % 2 = 1)) :
    (499999 : ℝ) / 1000000 < influence (boolSign ∘ f) ⟨256, by decide⟩ := by
  have hlb := secp256k1_sign_bit_influence_lower f hcomp
  have hnat : 499999 * 2 ^ 257 < 1000000 * (Secp256k1.n - 1) := by decide
  have hn1 : 1 ≤ Secp256k1.n := by decide
  have hreal : (499999 : ℝ) * (2 : ℝ) ^ 257 < 1000000 * ((Secp256k1.n : ℝ) - 1) := by
    have hcast : ((Secp256k1.n - 1 : ℕ) : ℝ) = (Secp256k1.n : ℝ) - 1 := by
      rw [Nat.cast_sub hn1, Nat.cast_one]
    rw [← hcast]
    exact_mod_cast hnat
  have hfrac : (499999 : ℝ) / 1000000 < ((Secp256k1.n : ℝ) - 1) / (2 : ℝ) ^ 257 := by
    rw [div_lt_div_iff₀ (by norm_num) (binomialDenominator_pos 257)]
    linarith
  exact lt_of_lt_of_le hfrac hlb

end

end RhoFloor.PTFSensitivityFloor
