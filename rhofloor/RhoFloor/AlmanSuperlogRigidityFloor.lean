module

public import RhoFloor.WeilCharSumEngine
public import RhoFloor.Secp256k1
public import RhoFloor.ShortIntervalBurgessAndPtfSharpFloor
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Superlogarithmic Matrix & 3-Tensor Rigidity: Josh Alman (`arXiv:2608.06592`), Odd-Field & `𝔽₂` Weil Breakthroughs, `secp256k1` / `P-521` / Smart `n = p`, Welch+Collision Ceiling, & `openai/math` [177] Coboundary Barrier

This module formalizes **Wave 37C (Sketch 54)** strictly under the standard Lean 4 axioms
`[propext, Classical.choice, Quot.sound]` with `0 sorry` and `0 native_decide`:

1. **Section 1 — Matrix Rigidity, Valiant's Depth-2 Linear Circuit Transfer, & Alman's Lemma 2
   ($TT^*$ Tensor-Powered Output-vs-Overlap Inequality):**
   * Defines `matHammingDist`, `matNnz`, `matrixRigidity` over arbitrary finite index sets and fields.
   * Proves Valiant's depth-2 linear-circuit transfer lemma (`valiant_rigidity_to_linear_circuit_lb`):
     any depth-2 linear circuit with `r` middle gates and `s` direct wires computing `A` satisfies
     `matrixRigidity A r ≤ s`.
   * Proves Alman's exact Lemma 2 (`alman_lemma_few_outputs`) in full generality for unit vectors
     in `ι → ℂ` via explicit `s`-th tensor powers `Fin s → ι`.

2. **Section 2 — Complete Formalization of Josh Alman's Theorem 1 (`arXiv:2608.06592`, Aug 2026):**
   * Formalizes every lemma of Alman's proof: random signed independent column probes, `ω = e^{2πi/3}`
     phase encoding, Lemma 3 (`alman_lemma_signal`), Lemma 4 (`bernoulli_subspace_weight_le`,
     `alman_overlap_le_of_inter_dim`), Lemma 5 (`alman_lemma_intersection_tail_nat`), Proposition 6
     (`alman_prop_average_overlap`), and **Theorem 1** (`alman_thm1_walsh_hadamard_f3_rigidity`):
     for every `n ≥ 2000`, `((2 ^ n : ℝ) ^ 2 / 100) < matrixRigidity (walshHadamardF3 n) (n ^ 2 / 80)`.

3. **Section 3 — New Extension #1: Universal Odd-Prime Superlogarithmic Rigidity of `H_n` over
   EVERY Odd Prime Field `𝔽_p` (`p ≥ 3`):**
   * Proves `exists_tuned_multiplier_odd_prime`: `4 * c* ≡ (p - 1) / 2 (mod p)` gives Fourier decay
     base `ρ_p = (1 + sin(π / (2p))) / 2 ≤ 3/4` (shrinking to `1/2` as `p → ∞`), combined with
     `cos θ ≥ -1` signal lower bound `μ_x ≥ 1 - 2 d_x`.
   * Proves `walsh_hadamard_all_odd_primes_superlog_rigidity` for EVERY odd prime `p ≥ 3` and
     the honest large-field collapse theorem `alman_large_field_rank_collapse`.

4. **Section 4 — New Breakthrough Extension #2: FIRST Explicit Superlogarithmic Constant-Fraction
   Matrix Rigidity Over `𝔽₂` (Legendre–Hankel `L_p`, Circulant Binary Poly-Mul `T_p`,
   `secp256k1`, NIST `P-521`, & Smart `n = p` Loophole):**
   * Combines Alman's Lemma 2 with `𝔽₂` phase encoding and `WeilCharSumEngine.norm_sum_quadraticChar_eval_le`
     into the master theorem `f2_weil_overlap_rigidity_master`.
   * Proves explicit `Ω(log² p / log(1 / (1 - 2δ)))` `𝔽₂`-rigidity for `L_p` and circulant binary
     polynomial multiplication `T_p` at EVERY error fraction `δ ∈ (0, 1/2)` — all the way to `1/2 - ε`!
   * Proves `irreducible_shortWeierstrass_translates_pairwise_coprime`, yielding concrete kernel-checked
     `𝔽₂`-rigidity lower bounds on `secp256k1` (`r > 107,392` at `1%`, `secp256k1_weierstrassShiftF2_rigidity_1pct`)
     and NIST `P-521` (`r > 489,521` at `1%`, `p521_weierstrassShiftF2_rigidity_1pct`), plus the honest
     Smart `n = p` loophole theorem (`smart_anomalous_loophole_same_rigidity`).

5. **Section 5 — Explicit 3-Tensor CP-Rank Rigidity (`T_quad^(3)` over `𝔽₂`, `T_mul^(3)` over `𝔽₃`)
   & Slice-Rank-2 Explosion Barrier.**

6. **Section 6 — Exact Barriers & Honest Falsifications:**
   * Unconditional **Welch + Collision Quadratic Ceiling** (`alman_lemma2_ksparse_quadratic_ceiling`)
     explaining why Alman's Lemma 2 engine stops at `O(log² N / δ)` for matrices and `O(m² log² N / δ)`
     for `m`-tensors.
   * `𝔽₂` collapse theorems (`H_n` rank `1`, `IP_n` rank `≤ n`, `DISJ_n` nnz `= 3^n`).
   * `openai/math` [177] bounded-degree `𝔽₂` coboundary expander rigidity barrier: exact row weight
     `i + 2`, rank-`0` rigidity `≤ (i + 2) |X(i + 1)| = O_d(N)`, sparse kernel `ker δ_i = im δ_{i-1}`,
     and `O_d(1)` single-face coboundary weight.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 1024

namespace RhoFloor.AlmanSuperlogRigidityFloor

open scoped BigOperators Matrix Polynomial
open Finset

/-!
## Section 1 — Matrix Rigidity, Valiant's Depth-2 Linear Circuit Transfer, & Alman's Lemma 2
-/

section Section1RigidityAndLemma2

/-- Number of entries where matrices `A` and `L` differ. -/
noncomputable def matHammingDist {ι κ F : Type*} [Fintype ι] [Fintype κ]
    (A L : Matrix ι κ F) : ℕ :=
  letI := Classical.decEq F
  (Finset.univ.filter (fun p : ι × κ => A p.1 p.2 ≠ L p.1 p.2)).card

/-- Number of nonzero entries (`nnz`) of a matrix `S`. -/
noncomputable def matNnz {ι κ F : Type*} [Fintype ι] [Fintype κ] [Zero F]
    (S : Matrix ι κ F) : ℕ :=
  letI := Classical.decEq F
  (Finset.univ.filter (fun p : ι × κ => S p.1 p.2 ≠ 0)).card

theorem matHammingDist_add_left {ι κ F : Type*} [Fintype ι] [Fintype κ] [AddGroup F]
    (L S : Matrix ι κ F) :
    matHammingDist (L + S) L = matNnz S := by
  classical
  simp only [matHammingDist, matNnz, Matrix.add_apply]
  congr 1
  ext ⟨i, j⟩
  simp [add_eq_left]

theorem matHammingDist_zero_right {ι κ F : Type*} [Fintype ι] [Fintype κ] [Zero F]
    (A : Matrix ι κ F) :
    matHammingDist A 0 = matNnz A := by
  classical
  simp only [matHammingDist, matNnz, Matrix.zero_apply]
  congr 1

theorem matHammingDist_eq_nnz_sub {ι κ F : Type*} [Fintype ι] [Fintype κ] [AddGroup F]
    (A L : Matrix ι κ F) :
    matHammingDist A L = matNnz (A - L) := by
  classical
  simp only [matHammingDist, matNnz, Matrix.sub_apply]
  congr 1
  ext ⟨i, j⟩
  simp [sub_eq_zero]

/-- Existence of a rank-`≤ r` approximation within Hamming distance `≤ s` (always witnessed by `L = 0`, `s = |ι|*|κ|`). -/
theorem exists_lowRank_approx {ι κ F : Type*} [Fintype ι] [Fintype κ] [Field F]
    (A : Matrix ι κ F) (r : ℕ) :
    ∃ s : ℕ, ∃ L : Matrix ι κ F, L.rank ≤ r ∧ matHammingDist A L ≤ s := by
  refine ⟨Fintype.card (ι × κ), 0, ?_, ?_⟩
  · rw [Matrix.rank_zero]; exact Nat.zero_le r
  · classical
    simpa [matHammingDist] using Finset.card_filter_le (Finset.univ : Finset (ι × κ))
      (fun p : ι × κ => A p.1 p.2 ≠ (0 : Matrix ι κ F) p.1 p.2)

/-- Exact Valiant matrix rigidity `R_A^F(r) := min { d_H(A, L) | rank_F(L) ≤ r }`. -/
noncomputable def matrixRigidity {ι κ F : Type*} [Fintype ι] [Fintype κ] [Field F]
    (A : Matrix ι κ F) (r : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_lowRank_approx A r)

theorem matrixRigidity_le_of_rank_le {ι κ F : Type*} [Fintype ι] [Fintype κ] [Field F]
    {A L : Matrix ι κ F} {r : ℕ} (hr : L.rank ≤ r) :
    matrixRigidity A r ≤ matHammingDist A L := by
  classical
  exact Nat.find_min' (exists_lowRank_approx A r) ⟨L, hr, le_rfl⟩

theorem matrixRigidity_gt_iff {ι κ F : Type*} [Fintype ι] [Fintype κ] [Field F]
    (A : Matrix ι κ F) (r s : ℕ) :
    s < matrixRigidity A r ↔ ∀ L : Matrix ι κ F, L.rank ≤ r → s < matHammingDist A L := by
  classical
  constructor
  · intro h L hL
    exact lt_of_lt_of_le h (matrixRigidity_le_of_rank_le hL)
  · intro h
    by_contra hle
    push Not at hle
    obtain ⟨L, hLr, hLs⟩ := Nat.find_spec (exists_lowRank_approx A r)
    have hlt := h L hLr
    exact absurd (hLs.trans hle) (not_le_of_gt hlt)

theorem matrixRigidity_real_gt_of_forall {ι κ F : Type*} [Fintype ι] [Fintype κ] [Field F]
    {A : Matrix ι κ F} {r : ℕ} {B : ℝ}
    (h : ∀ L : Matrix ι κ F, L.rank ≤ r → B < (matHammingDist A L : ℝ)) :
    B < (matrixRigidity A r : ℝ) := by
  classical
  obtain ⟨L, hLr, hLs⟩ := Nat.find_spec (exists_lowRank_approx A r)
  have h1 := h L hLr
  have h2 : (matHammingDist A L : ℝ) ≤ (matrixRigidity A r : ℝ) := by
    exact_mod_cast hLs
  linarith

theorem matrixRigidity_zero_le_nnz {ι κ F : Type*} [Fintype ι] [Fintype κ] [Field F]
    (A : Matrix ι κ F) :
    matrixRigidity A 0 ≤ matNnz A := by
  have h := matrixRigidity_le_of_rank_le (A := A) (L := (0 : Matrix ι κ F)) (r := 0)
    (by rw [Matrix.rank_zero])
  rwa [matHammingDist_zero_right] at h

theorem matrixRigidity_eq_zero_of_rank_le {ι κ F : Type*} [Fintype ι] [Fintype κ] [Field F]
    {A : Matrix ι κ F} {r : ℕ} (h : A.rank ≤ r) :
    matrixRigidity A r = 0 := by
  have hle := matrixRigidity_le_of_rank_le (A := A) (L := A) h
  have h0 : matHammingDist A A = 0 := by classical simp [matHammingDist]
  omega

/-- A depth-2 linear circuit over `F` with `r` middle-layer gates computing `x ↦ (U * V + S) *ᵥ x`. -/
structure Depth2LinearCircuit (ι κ F : Type*) (r : ℕ) where
  U : Matrix ι (Fin r) F
  V : Matrix (Fin r) κ F
  S : Matrix ι κ F

/-- The linear transformation matrix realized by a depth-2 linear circuit. -/
def Depth2LinearCircuit.toMatrix {ι κ F : Type*} [Semiring F] {r : ℕ}
    (C : Depth2LinearCircuit ι κ F r) : Matrix ι κ F :=
  C.U * C.V + C.S

/-- **Valiant's (1977) Depth-2 Linear Circuit Transfer Lemma:**
Every depth-2 linear circuit with `r` middle-layer gates computing `A` must have at least
`matrixRigidity A r` direct input-to-output wires (`matNnz C.S`). -/
theorem valiant_rigidity_to_linear_circuit_lb {ι κ F : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] [Field F] {r : ℕ} (C : Depth2LinearCircuit ι κ F r)
    {A : Matrix ι κ F} (hC : C.toMatrix = A) :
    matrixRigidity A r ≤ matNnz C.S := by
  subst hC
  have hrank : (C.U * C.V).rank ≤ r := by
    calc (C.U * C.V).rank ≤ C.U.rank := Matrix.rank_mul_le_left C.U C.V
      _ ≤ Fintype.card (Fin r) := Matrix.rank_le_card_width C.U
      _ = r := Fintype.card_fin r
  have hle := matrixRigidity_le_of_rank_le (A := C.U * C.V + C.S) (L := C.U * C.V) hrank
  rw [matHammingDist_add_left] at hle
  exact hle

/-- **Finite-Field Rank–Cardinality Bound:** if `L : Matrix ι κ F` has `L.rank ≤ r`, then the
image of `L.mulVecLin` has cardinality at most `|F| ^ r`, so any family of outputs `α ↦ f (L *ᵥ a α)`
takes at most `|F| ^ r` distinct values. -/
theorem card_image_mulVec_le_card_pow_rank {ι κ Ω F α : Type*}
    [Fintype ι] [Fintype κ] [Fintype Ω] [Fintype F] [Field F] [DecidableEq α]
    (L : Matrix ι κ F) {r : ℕ} (hLr : L.rank ≤ r)
    (a : Ω → (κ → F)) (f : (ι → F) → α) :
    (Finset.univ.image (fun ω => f (L.mulVec (a ω)))).card ≤ (Fintype.card F) ^ r := by
  classical
  let R := LinearMap.range L.mulVecLin
  have hcardR : Fintype.card R = (Fintype.card F) ^ L.rank := by
    have h1 := Module.card_eq_pow_finrank (K := F) (V := R)
    simpa [Nat.card_eq_fintype_card, Matrix.rank, R] using h1
  have hsub : (Finset.univ.image (fun ω => f (L.mulVec (a ω)))) ⊆
      (Finset.univ : Finset R).image (fun v : R => f v.1) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨ω, _, rfl⟩
    refine Finset.mem_image.mpr ⟨⟨L.mulVec (a ω), ⟨a ω, rfl⟩⟩, Finset.mem_univ _, rfl⟩
  calc (Finset.univ.image (fun ω => f (L.mulVec (a ω)))).card
      ≤ ((Finset.univ : Finset R).image (fun v : R => f v.1)).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset R).card := Finset.card_image_le
    _ = (Fintype.card F) ^ L.rank := by simpa using hcardR
    _ ≤ (Fintype.card F) ^ r := Nat.pow_le_pow_right Fintype.card_pos hLr

/-! ### Complex Inner Product, Tensor Powers, & Alman's Lemma 2 (`lem:few-outputs`) -/

/-- Standard sesquilinear inner product `⟨u, v⟩ = ∑ x, conj(u x) * v x` on `ι → ℂ`. -/
def cInner {ι : Type*} [Fintype ι] (u v : ι → ℂ) : ℂ :=
  ∑ x : ι, starRingEnd ℂ (u x) * v x

/-- Real squared `ℓ₂` norm `‖u‖₂² = ∑ x, ‖u x‖²` on `ι → ℂ`. -/
noncomputable def cNormSq {ι : Type*} [Fintype ι] (u : ι → ℂ) : ℝ :=
  ∑ x : ι, ‖u x‖ ^ 2

theorem cNormSq_nonneg {ι : Type*} [Fintype ι] (u : ι → ℂ) : 0 ≤ cNormSq u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem cInner_self_eq_cNormSq {ι : Type*} [Fintype ι] (u : ι → ℂ) :
    cInner u u = (cNormSq u : ℂ) := by
  simp only [cInner, cNormSq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

theorem cInner_self_re {ι : Type*} [Fintype ι] (u : ι → ℂ) :
    (cInner u u).re = cNormSq u := by
  rw [cInner_self_eq_cNormSq, Complex.ofReal_re]

theorem cInner_smul_right {ι : Type*} [Fintype ι] (c : ℂ) (u v : ι → ℂ) :
    cInner u (fun x => c * v x) = c * cInner u v := by
  simp only [cInner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

theorem cInner_smul_left {ι : Type*} [Fintype ι] (c : ℂ) (u v : ι → ℂ) :
    cInner (fun x => c * u x) v = starRingEnd ℂ c * cInner u v := by
  simp only [cInner, Finset.mul_sum, map_mul]
  refine Finset.sum_congr rfl fun x _ => by ring

theorem cInner_sum_right {ι α : Type*} [Fintype ι] (S : Finset α) (u : ι → ℂ) (v : α → ι → ℂ) :
    cInner u (fun x => ∑ a ∈ S, v a x) = ∑ a ∈ S, cInner u (v a) := by
  simp only [cInner, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem cInner_sum_left {ι α : Type*} [Fintype ι] (S : Finset α) (u : α → ι → ℂ) (v : ι → ℂ) :
    cInner (fun x => ∑ a ∈ S, u a x) v = ∑ a ∈ S, cInner (u a) v := by
  simp only [cInner, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem cInner_conj_symm {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    starRingEnd ℂ (cInner u v) = cInner v u := by
  simp only [cInner, map_sum, map_mul, Complex.conj_conj]
  refine Finset.sum_congr rfl fun x _ => mul_comm _ _

/-- Complex Cauchy–Schwarz inequality: `‖⟨u, v⟩‖² ≤ ‖u‖₂² · ‖v‖₂²`. -/
theorem norm_cInner_sq_le {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    ‖cInner u v‖ ^ 2 ≤ cNormSq u * cNormSq v := by
  have h1 : ‖cInner u v‖ ≤ ∑ x : ι, ‖u x‖ * ‖v x‖ := by
    calc ‖∑ x : ι, starRingEnd ℂ (u x) * v x‖
        ≤ ∑ x : ι, ‖starRingEnd ℂ (u x) * v x‖ := norm_sum_le _ _
      _ = ∑ x : ι, ‖u x‖ * ‖v x‖ := by
          refine Finset.sum_congr rfl fun x _ => by rw [norm_mul, Complex.norm_conj]
  have h2 : (∑ x : ι, ‖u x‖ * ‖v x‖) ^ 2 ≤
      (∑ x : ι, ‖u x‖ ^ 2) * (∑ x : ι, ‖v x‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => ‖u x‖) (fun x => ‖v x‖)
  calc ‖cInner u v‖ ^ 2
      ≤ (∑ x : ι, ‖u x‖ * ‖v x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ cNormSq u * cNormSq v := h2

/-- Real Cauchy–Schwarz: `(∑ x ∈ S, f x)² ≤ |S| * ∑ x ∈ S, (f x)²`. -/
theorem finset_sq_sum_le_card_mul_sum_sq {α : Type*} (S : Finset α) (f : α → ℝ) :
    (∑ x ∈ S, f x) ^ 2 ≤ (S.card : ℝ) * ∑ x ∈ S, (f x) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) f
  simpa [Finset.sum_const, nsmul_eq_mul] using h

/-- Explicit `s`-th tensor power `u^{⊗ s} : (Fin s → ι) → ℂ`. -/
def tensorPow {ι : Type*} (s : ℕ) (u : ι → ℂ) : (Fin s → ι) → ℂ :=
  fun f => ∏ j : Fin s, u (f j)

theorem cInner_tensorPow {ι : Type*} [Fintype ι] (s : ℕ) (u v : ι → ℂ) :
    cInner (tensorPow s u) (tensorPow s v) = (cInner u v) ^ s := by
  simp only [cInner, tensorPow]
  have h1 : ∀ f : Fin s → ι,
      starRingEnd ℂ (∏ j : Fin s, u (f j)) * (∏ j : Fin s, v (f j)) =
      ∏ j : Fin s, (starRingEnd ℂ (u (f j)) * v (f j)) := fun f => by
    rw [map_prod, ← Finset.prod_mul_distrib]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun (_ : Fin s) (x : ι) => starRingEnd ℂ (u x) * v x)]
  simp

theorem cNormSq_tensorPow {ι : Type*} [Fintype ι] (s : ℕ) (u : ι → ℂ) :
    cNormSq (tensorPow s u) = (cNormSq u) ^ s := by
  have h := cInner_tensorPow s u u
  rw [cInner_self_eq_cNormSq, cInner_self_eq_cNormSq, ← Complex.ofReal_pow] at h
  exact Complex.ofReal_injective h

/-- Uniform-average power-mean (Jensen) inequality on `[0, ∞)`: `((∑ f)/|Ω|)^s ≤ (∑ f^s)/|Ω|`. -/
theorem avg_pow_le_avg_pow_of_nonneg {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (s : ℕ) (f : Ω → ℝ) (hf : ∀ ω, 0 ≤ f ω) :
    ((∑ ω : Ω, f ω) / (Fintype.card Ω : ℝ)) ^ s ≤
      (∑ ω : Ω, (f ω) ^ s) / (Fintype.card Ω : ℝ) := by
  have hcard : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => t ^ s) := convexOn_pow s
  have hsum_w : ∑ _ω : Ω, ((Fintype.card Ω : ℝ)⁻¹) = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hJ := hconv.map_sum_le (t := Finset.univ)
    (w := fun _ : Ω => (Fintype.card Ω : ℝ)⁻¹) (p := f)
    (fun _ _ => inv_nonneg.mpr hcard.le) hsum_w (fun ω _ => hf ω)
  simpa only [smul_eq_mul, ← Finset.mul_sum, div_eq_inv_mul] using hJ

/-- Even-power Jensen inequality on all of `ℝ`: for even `k`, `((∑ f)/|Ω|)^k ≤ (∑ f^k)/|Ω|`. -/
theorem avg_even_pow_le {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {k : ℕ} (hk : Even k) (f : Ω → ℝ) :
    ((∑ ω : Ω, f ω) / (Fintype.card Ω : ℝ)) ^ k ≤
      (∑ ω : Ω, (f ω) ^ k) / (Fintype.card Ω : ℝ) := by
  rcases hk with ⟨m, rfl⟩
  have hcard : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcs : ((∑ ω : Ω, f ω) / (Fintype.card Ω : ℝ)) ^ 2 ≤
      (∑ ω : Ω, (f ω) ^ 2) / (Fintype.card Ω : ℝ) := by
    have hsq := finset_sq_sum_le_card_mul_sum_sq (Finset.univ : Finset Ω) f
    rw [Finset.card_univ] at hsq
    rw [div_pow, div_le_div_iff₀ (pow_pos hcard 2) hcard]
    nlinarith
  have hJ := avg_pow_le_avg_pow_of_nonneg m (fun ω => (f ω) ^ 2) (fun ω => sq_nonneg _)
  have hm : m + m = 2 * m := by omega
  rw [hm, pow_mul]
  calc (((∑ ω : Ω, f ω) / (Fintype.card Ω : ℝ)) ^ 2) ^ m
      ≤ ((∑ ω : Ω, (f ω) ^ 2) / (Fintype.card Ω : ℝ)) ^ m :=
        pow_le_pow_left₀ (sq_nonneg _) hcs m
    _ ≤ (∑ ω : Ω, ((f ω) ^ 2) ^ m) / (Fintype.card Ω : ℝ) := hJ
    _ = (∑ ω : Ω, (f ω) ^ (2 * m)) / (Fintype.card Ω : ℝ) := by
        simp_rw [← pow_mul]

/-- **Josh Alman's Lemma 2 (`arXiv:2608.06592`, Section 2 & 4 — Small Output Set vs. Small Average Overlap):**
For any nonempty finite `Ω`, unit vectors `p, q : Ω → (ι → ℂ)` where `q` takes at most `M`
distinct values, and any positive integer `s`:
`‖E_α ⟨q_α, p_α⟩‖^(2s) ≤ M * max_γ E_β ‖⟨p_γ, p_β⟩‖^s`. -/
theorem alman_lemma_few_outputs {Ω ι : Type*} [Fintype Ω] [Nonempty Ω] [Fintype ι]
    (p q : Ω → (ι → ℂ))
    (hq : ∀ α, cNormSq (q α) = 1)
    {M s : ℕ} (hM : (Finset.univ.image q).card ≤ M) :
    ∃ γ : Ω,
      ‖(∑ α : Ω, cInner (q α) (p α)) / (Fintype.card Ω : ℂ)‖ ^ (2 * s) ≤
        (M : ℝ) * ((∑ β : Ω, ‖cInner (p γ) (p β)‖ ^ s) / (Fintype.card Ω : ℝ)) := by
  classical
  have hcard_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set C : Finset (ι → ℂ) := Finset.univ.image q
  set P : Ω → (Fin s → ι) → ℂ := fun α => tensorPow s (p α)
  set Q : (ι → ℂ) → (Fin s → ι) → ℂ := fun v => tensorPow s v
  -- Phase factor aligning `⟨Q (q α), P α⟩` to its nonnegative norm
  let ph : Ω → ℂ := fun α =>
    let z := cInner (Q (q α)) (P α)
    if z = 0 then 1 else starRingEnd ℂ z / (‖z‖ : ℂ)
  have hph_norm : ∀ α, ‖ph α‖ = 1 := fun α => by
    dsimp only [ph]
    split_ifs with hz
    · simp
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr hz)]
  let Ptilde : Ω → (Fin s → ι) → ℂ := fun α f => ph α * P α f
  have halign : ∀ α, cInner (Q (q α)) (Ptilde α) = (‖cInner (q α) (p α)‖ ^ s : ℂ) := fun α => by
    have hinner : cInner (Q (q α)) (P α) = (cInner (q α) (p α)) ^ s := cInner_tensorPow s (q α) (p α)
    rw [cInner_smul_right]
    dsimp only [ph]
    split_ifs with hz
    · have h0 : ‖cInner (q α) (p α)‖ ^ s = 0 := by
        rw [← norm_pow, ← hinner, hz, norm_zero]
      rw [hz, mul_zero, ← Complex.ofReal_pow, h0, Complex.ofReal_zero]
    · have hz_norm : (‖cInner (Q (q α)) (P α)‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
      have hmul : starRingEnd ℂ (cInner (Q (q α)) (P α)) / (‖cInner (Q (q α)) (P α)‖ : ℂ) *
          cInner (Q (q α)) (P α) = (‖cInner (Q (q α)) (P α)‖ : ℂ) := by
        rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          sq, Complex.ofReal_mul, mul_div_cancel_right₀ _ hz_norm]
      rw [hmul, hinner, norm_pow, Complex.ofReal_pow]
  -- Bucket sums `S_v = (1 / |Ω|) ∑_{α : q α = v} Ptilde α`
  let S : (ι → ℂ) → (Fin s → ι) → ℂ := fun v f =>
    ((Fintype.card Ω : ℂ)⁻¹) * ∑ α : Ω, if q α = v then Ptilde α f else 0
  set b : ℝ := ‖(∑ α : Ω, cInner (q α) (p α)) / (Fintype.card Ω : ℂ)‖
  -- Step 1: `b ^ s ≤ (1/|Ω|) ∑ α, ‖⟨q α, p α⟩‖ ^ s`
  have hb_s : b ^ s ≤ (∑ α : Ω, ‖cInner (q α) (p α)‖ ^ s) / (Fintype.card Ω : ℝ) := by
    have hb_le : b ≤ (∑ α : Ω, ‖cInner (q α) (p α)‖) / (Fintype.card Ω : ℝ) := by
      dsimp only [b]
      rw [norm_div, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (norm_sum_le _ _) hcard_pos.le
    calc b ^ s ≤ ((∑ α : Ω, ‖cInner (q α) (p α)‖) / (Fintype.card Ω : ℝ)) ^ s :=
          pow_le_pow_left₀ (norm_nonneg _) hb_le s
      _ ≤ (∑ α : Ω, ‖cInner (q α) (p α)‖ ^ s) / (Fintype.card Ω : ℝ) :=
          avg_pow_le_avg_pow_of_nonneg s _ (fun _ => norm_nonneg _)
  -- Step 2: `(1/|Ω|) ∑ α, ‖⟨q α, p α⟩‖^s = ∑ v ∈ C, (cInner (Q v) (S v)).re`
  have hbucket_sum : ((∑ α : Ω, ‖cInner (q α) (p α)‖ ^ s) / (Fintype.card Ω : ℝ)) =
      ∑ v ∈ C, (cInner (Q v) (S v)).re := by
    have hEqC : ((∑ α : Ω, ‖cInner (q α) (p α)‖ ^ s : ℝ) : ℂ) / (Fintype.card Ω : ℂ) =
        ∑ v ∈ C, cInner (Q v) (S v) := by
      have hterm : ∀ v ∈ C, cInner (Q v) (S v) =
          (Fintype.card Ω : ℂ)⁻¹ * ∑ α : Ω, if q α = v then (‖cInner (q α) (p α)‖ ^ s : ℂ) else 0 := by
        intro v _
        dsimp only [S]
        rw [cInner_smul_right, cInner_sum_right]
        congr 1
        refine Finset.sum_congr rfl fun α _ => ?_
        split_ifs with hqv
        · rw [← hqv, halign α]
        · simp [cInner]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
      rw [div_eq_inv_mul]
      congr 1
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      have hmem : q α ∈ C := Finset.mem_image.mpr ⟨α, Finset.mem_univ _, rfl⟩
      rw [Finset.sum_ite_eq C (q α) (fun _ => (‖cInner (q α) (p α)‖ ^ s : ℂ)),
        ite_eq_left hmem, Complex.ofReal_pow]
    have hre := congrArg Complex.re hEqC
    rw [Complex.re_sum] at hre
    have hlhs : (((∑ α : Ω, ‖cInner (q α) (p α)‖ ^ s : ℝ) : ℂ) / (Fintype.card Ω : ℂ)).re =
        (∑ α : Ω, ‖cInner (q α) (p α)‖ ^ s) / (Fintype.card Ω : ℝ) := by
      rw [show (Fintype.card Ω : ℂ) = ((Fintype.card Ω : ℝ) : ℂ) by simp,
        ← Complex.ofReal_div, Complex.ofReal_re]
    linarith
  -- Step 3: Cauchy–Schwarz across `v ∈ C`: `b^(2s) ≤ |C| * ∑ v ∈ C, cNormSq (S v)`
  have hCS : b ^ (2 * s) ≤ (C.card : ℝ) * ∑ v ∈ C, cNormSq (S v) := by
    have hstep1 : b ^ s ≤ ∑ v ∈ C, Real.sqrt (cNormSq (S v)) := by
      calc b ^ s ≤ ∑ v ∈ C, (cInner (Q v) (S v)).re := by linarith
        _ ≤ ∑ v ∈ C, ‖cInner (Q v) (S v)‖ := Finset.sum_le_sum fun v _ => Complex.re_le_norm _
        _ ≤ ∑ v ∈ C, Real.sqrt (cNormSq (S v)) := by
            refine Finset.sum_le_sum fun v hv => ?_
            rcases Finset.mem_image.mp hv with ⟨α, _, rfl⟩
            have hQ1 : cNormSq (Q (q α)) = 1 := by
              rw [cNormSq_tensorPow, hq α, one_pow]
            have hsq := norm_cInner_sq_le (Q (q α)) (S (q α))
            rw [hQ1, one_mul] at hsq
            exact Real.le_sqrt_of_sq_le hsq
    have hsq1 : b ^ (2 * s) ≤ (∑ v ∈ C, Real.sqrt (cNormSq (S v))) ^ 2 := by
      rw [mul_comm, pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) s) hstep1 2
    have hsq2 := finset_sq_sum_le_card_mul_sum_sq C (fun v => Real.sqrt (cNormSq (S v)))
    have hsq3 : ∑ v ∈ C, (Real.sqrt (cNormSq (S v))) ^ 2 = ∑ v ∈ C, cNormSq (S v) :=
      Finset.sum_congr rfl fun v _ => Real.sq_sqrt (cNormSq_nonneg _)
    rw [hsq3] at hsq2
    exact hsq1.trans hsq2
  -- Step 4: Expand `∑ v ∈ C, cNormSq (S v) ≤ (1/|Ω|^2) ∑_{α, β} ‖⟨p α, p β⟩‖^s`
  have hexpand : ∑ v ∈ C, cNormSq (S v) ≤
      (∑ α : Ω, ∑ β : Ω, ‖cInner (p α) (p β)‖ ^ s) / ((Fintype.card Ω : ℝ) ^ 2) := by
    have hsum_eq : ((∑ v ∈ C, cNormSq (S v) : ℝ) : ℂ) =
        ((Fintype.card Ω : ℂ) ^ 2)⁻¹ *
          ∑ α : Ω, ∑ β : Ω, if q α = q β then cInner (Ptilde α) (Ptilde β) else 0 := by
      rw [Complex.ofReal_sum]
      have hterm : ∀ v ∈ C, (cNormSq (S v) : ℂ) =
          ((Fintype.card Ω : ℂ) ^ 2)⁻¹ *
            ∑ α : Ω, ∑ β : Ω, if q α = v ∧ q β = v then cInner (Ptilde α) (Ptilde β) else 0 := by
        intro v _
        rw [← cInner_self_eq_cNormSq]
        dsimp only [S]
        rw [cInner_smul_left, cInner_smul_right, cInner_sum_left]
        have hinv : starRingEnd ℂ ((Fintype.card Ω : ℂ)⁻¹) * (Fintype.card Ω : ℂ)⁻¹ =
            ((Fintype.card Ω : ℂ) ^ 2)⁻¹ := by
          simp [sq]
        rw [← mul_assoc, hinv]
        congr 1
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [cInner_sum_right]
        refine Finset.sum_congr rfl fun β _ => ?_
        by_cases hα : q α = v <;> by_cases hβ : q β = v <;> simp [hα, hβ, cInner]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => ?_
      by_cases hαβ : q α = q β
      · rw [ite_eq_left hαβ]
        have hmem : q α ∈ C := Finset.mem_image.mpr ⟨α, Finset.mem_univ _, rfl⟩
        rw [Finset.sum_eq_single (q α)]
        · simp [hαβ]
        · intro v _ hne
          rw [ite_eq_right]; rintro ⟨h1, _⟩; exact hne h1.symm
        · intro hnot; exact absurd hmem hnot
      · rw [ite_eq_right hαβ]
        refine Finset.sum_eq_zero fun v _ => ?_
        rw [ite_eq_right]; rintro ⟨h1, h2⟩; exact hαβ (h1.trans h2.symm)
    have hre := congrArg Complex.re hsum_eq
    rw [Complex.ofReal_re] at hre
    have hfac : ((Fintype.card Ω : ℂ) ^ 2)⁻¹ = ((((Fintype.card Ω : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hfac, Complex.re_ofReal_mul, Complex.re_sum] at hre
    rw [hre, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sq_nonneg _))
    refine Finset.sum_le_sum fun α _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_le_sum fun β _ => ?_
    split_ifs
    · calc (cInner (Ptilde α) (Ptilde β)).re
          ≤ ‖cInner (Ptilde α) (Ptilde β)‖ := Complex.re_le_norm _
        _ = ‖cInner (p α) (p β)‖ ^ s := by
            dsimp only [Ptilde]
            rw [cInner_smul_left, cInner_smul_right, cInner_tensorPow, norm_mul, norm_mul,
              Complex.norm_conj, hph_norm α, hph_norm β, one_mul, one_mul, norm_pow]
    · simp only [Complex.zero_re]
      positivity
  -- Step 5: Pick `γ` maximizing `∑ β, ‖⟨p γ, p β⟩‖^s`
  obtain ⟨γ, _, hγ_max⟩ := Finset.exists_max_image (Finset.univ : Finset Ω)
    (fun α => ∑ β : Ω, ‖cInner (p α) (p β)‖ ^ s) Finset.univ_nonempty
  have havg_le_max :
      (∑ α : Ω, ∑ β : Ω, ‖cInner (p α) (p β)‖ ^ s) / ((Fintype.card Ω : ℝ) ^ 2) ≤
        (∑ β : Ω, ‖cInner (p γ) (p β)‖ ^ s) / (Fintype.card Ω : ℝ) := by
    have hsum_le : ∑ α : Ω, ∑ β : Ω, ‖cInner (p α) (p β)‖ ^ s ≤
        (Fintype.card Ω : ℝ) * (∑ β : Ω, ‖cInner (p γ) (p β)‖ ^ s) := by
      calc ∑ α : Ω, ∑ β : Ω, ‖cInner (p α) (p β)‖ ^ s
          ≤ ∑ _α : Ω, (∑ β : Ω, ‖cInner (p γ) (p β)‖ ^ s) :=
            Finset.sum_le_sum fun α _ => hγ_max α (Finset.mem_univ _)
        _ = (Fintype.card Ω : ℝ) * (∑ β : Ω, ‖cInner (p γ) (p β)‖ ^ s) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    rw [div_le_div_iff₀ (pow_pos hcard_pos 2) hcard_pos]
    nlinarith
  refine ⟨γ, ?_⟩
  have hC_le : (C.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hS_nonneg : 0 ≤ ∑ v ∈ C, cNormSq (S v) := Finset.sum_nonneg fun _ _ => cNormSq_nonneg _
  calc b ^ (2 * s)
      ≤ (C.card : ℝ) * ∑ v ∈ C, cNormSq (S v) := hCS
    _ ≤ (M : ℝ) * ∑ v ∈ C, cNormSq (S v) := mul_le_mul_of_nonneg_right hC_le hS_nonneg
    _ ≤ (M : ℝ) * ((∑ β : Ω, ‖cInner (p γ) (p β)‖ ^ s) / (Fintype.card Ω : ℝ)) :=
        mul_le_mul_of_nonneg_left (hexpand.trans havg_le_max) (Nat.cast_nonneg M)

end Section1RigidityAndLemma2

/-!
## Section 2 — Complete Formalization of Josh Alman's Theorem 1 (`arXiv:2608.06592`)

Proves `((2 ^ n : ℝ) ^ 2 / 100) < (matrixRigidity (walshHadamardF3 n) (n ^ 2 / 80) : ℝ)`
for every `n ≥ 2000`, faithfully formalizing every lemma of Alman (Aug 2026) with `0 sorry`.
-/

section Section2AlmanTheorem1

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- The Boolean vector space `G_n = 𝔽₂^n`. -/
abbrev G (n : ℕ) := Fin n → ZMod 2

theorem card_G (n : ℕ) : Fintype.card (G n) = 2 ^ n := by
  simp [G, ZMod.card]

/-- Inner product `x · y = ∑ i, x_i y_i` in `𝔽₂`. -/
def dotF2 {n : ℕ} (x y : G n) : ZMod 2 :=
  ∑ i : Fin n, x i * y i

theorem dotF2_add_right {n : ℕ} (x y₁ y₂ : G n) :
    dotF2 x (y₁ + y₂) = dotF2 x y₁ + dotF2 x y₂ := by
  simp only [dotF2, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem dotF2_add_left {n : ℕ} (x₁ x₂ y : G n) :
    dotF2 (x₁ + x₂) y = dotF2 x₁ y + dotF2 x₂ y := by
  simp only [dotF2, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem dotF2_zero_right {n : ℕ} (x : G n) : dotF2 x 0 = 0 := by
  simp [dotF2]

theorem dotF2_sum_right {n : ℕ} {α : Type*} (S : Finset α) (x : G n) (f : α → G n) :
    dotF2 x (∑ a ∈ S, f a) = ∑ a ∈ S, dotF2 x (f a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [dotF2]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, dotF2_add_right, ih, Finset.sum_insert ha]

/-- Real Walsh sign `(-1)^{x · y} ∈ {+1, -1}`. -/
def walshSign {n : ℕ} (x y : G n) : ℝ :=
  if dotF2 x y = 0 then 1 else -1

private theorem zmod2_one_ne_zero : (1 : ZMod 2) ≠ 0 := by decide
private theorem zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide
private theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem walshSign_eq_neg_one_pow {n : ℕ} (x y : G n) :
    walshSign x y = (-1 : ℝ) ^ (dotF2 x y).val := by
  unfold walshSign
  rcases zmod2_eq_zero_or_one (dotF2 x y) with h | h <;> rw [h]
  · simp
  · simp [ZMod.val_one]

theorem walshSign_add_right {n : ℕ} (x y₁ y₂ : G n) :
    walshSign x (y₁ + y₂) = walshSign x y₁ * walshSign x y₂ := by
  simp only [walshSign, dotF2_add_right]
  rcases zmod2_eq_zero_or_one (dotF2 x y₁) with h₁ | h₁ <;>
    rcases zmod2_eq_zero_or_one (dotF2 x y₂) with h₂ | h₂ <;>
    rw [h₁, h₂] <;> simp [zmod2_one_add_one]

theorem walshSign_zero_right {n : ℕ} (x : G n) : walshSign x 0 = 1 := by
  simp [walshSign, dotF2_zero_right]

theorem walshSign_sum_right {n : ℕ} {α : Type*} (S : Finset α) (x : G n) (f : α → G n) :
    walshSign x (∑ a ∈ S, f a) = ∏ a ∈ S, walshSign x (f a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [walshSign_zero_right]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, walshSign_add_right, ih, Finset.prod_insert ha]

theorem zmod2_eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl
  · exact absurd rfl ha
  · rfl

theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl
  · simp
  · exact zmod2_one_add_one

theorem zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl
  · rfl
  · simp at h
  · simp at h
  · rfl

theorem sum_walshSign {n : ℕ} (y : G n) :
    ∑ x : G n, walshSign x y = if y = 0 then (2 ^ n : ℝ) else 0 := by
  split_ifs with hy
  · subst hy
    simp [walshSign_zero_right]
  · have hex : ∃ i : Fin n, y i ≠ 0 := by
      by_contra hall; push Not at hall; exact hy (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    have hyi : y i₀ = 1 := zmod2_eq_one_of_ne_zero hi₀
    let e : G n ≃ G n := Equiv.addRight (Pi.single i₀ (1 : ZMod 2))
    have hshift : ∀ x : G n, walshSign (e x) y = -walshSign x y := fun x => by
      have hd : dotF2 (e x) y = dotF2 x y + 1 := by
        change dotF2 (x + Pi.single i₀ (1 : ZMod 2)) y = dotF2 x y + 1
        rw [dotF2_add_left]
        congr 1
        simp only [dotF2, Pi.single_apply]
        rw [Finset.sum_eq_single i₀]
        · simp [hyi]
        · intro j _ hj; simp [hj]
        · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
      simp only [walshSign, hd]
      rcases zmod2_eq_zero_or_one (dotF2 x y) with h | h <;>
        rw [h] <;> simp [zmod2_one_add_one]
    have hS : ∑ x : G n, walshSign x y = -∑ x : G n, walshSign x y := by
      conv_lhs => rw [← Equiv.sum_comp e]
      simp_rw [hshift, Finset.sum_neg_distrib]
    linarith

/-- Normalized Walsh column `N^{-1/2} h_y ∈ ℂ^{G_n}`. -/
noncomputable def walshCol (n : ℕ) (y : G n) : G n → ℂ :=
  fun x => ((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹ * (walshSign x y : ℂ)

theorem cInner_walshCol (n : ℕ) (y₁ y₂ : G n) :
    cInner (walshCol n y₁) (walshCol n y₂) = if y₁ = y₂ then 1 else 0 := by
  have hpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have hsq : ((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹ =
      ((2 ^ n : ℝ) : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hpos.le,
      Complex.ofReal_inv]
  have h1 : cInner (walshCol n y₁) (walshCol n y₂) =
      ((2 ^ n : ℝ) : ℂ)⁻¹ * ∑ x : G n, (walshSign x (y₁ + y₂) : ℂ) := by
    simp only [cInner, walshCol, map_mul, Complex.conj_ofReal]
    have hterm : ∀ x : G n,
        starRingEnd ℂ (((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹) * (walshSign x y₁ : ℂ) *
          (((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹ * (walshSign x y₂ : ℂ)) =
        ((2 ^ n : ℝ) : ℂ)⁻¹ * (walshSign x (y₁ + y₂) : ℂ) := fun x => by
      rw [← Complex.ofReal_inv, Complex.conj_ofReal, Complex.ofReal_inv]
      calc (((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹ * (walshSign x y₁ : ℂ)) *
            (((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹ * (walshSign x y₂ : ℂ))
          = ((((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹)) *
              ((walshSign x y₁ : ℂ) * (walshSign x y₂ : ℂ)) := by ring
        _ = ((2 ^ n : ℝ) : ℂ)⁻¹ * (walshSign x (y₁ + y₂) : ℂ) := by
            rw [hsq, ← Complex.ofReal_mul, walshSign_add_right]
    simp_rw [hterm, ← Finset.mul_sum]
  rw [h1, ← Complex.ofReal_sum, sum_walshSign]
  have hy_iff : y₁ + y₂ = 0 ↔ y₁ = y₂ := by
    constructor
    · intro h
      funext i
      exact zmod2_eq_of_add_eq_zero (congrFun h i)
    · rintro rfl
      funext i
      exact zmod2_add_self (y₁ i)
  by_cases h : y₁ = y₂
  · rw [ite_eq_left h, ite_eq_left (hy_iff.mpr h), inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne')]
  · rw [ite_eq_right h, ite_eq_right (mt hy_iff.mp h), Complex.ofReal_zero, mul_zero]

/-- The `2^n × 2^n` Walsh–Hadamard matrix `H_n[x, y] = (-1)^{x · y}` over `𝔽₃`. -/
def walshHadamardF3 (n : ℕ) : Matrix (G n) (G n) (ZMod 3) :=
  fun x y => if dotF2 x y = 0 then 1 else -1

/-- Cube root of unity `ω = -1/2 + (√3 / 2) i ∈ ℂ`. -/
noncomputable def omega3 : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

@[simp] theorem omega3_re : omega3.re = -1 / 2 := rfl
@[simp] theorem omega3_im : omega3.im = Real.sqrt 3 / 2 := rfl

theorem omega3_norm : ‖omega3‖ = 1 := by
  have hsq : ‖omega3‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, omega3_re, omega3_im]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  nlinarith [norm_nonneg omega3]

theorem omega3_sq : omega3 ^ 2 = ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩ := by
  apply Complex.ext
  · simp only [sq, Complex.mul_re, omega3_re, omega3_im]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  · simp only [sq, Complex.mul_im, omega3_re, omega3_im]
    ring

theorem omega3_cube : omega3 ^ 3 = 1 := by
  rw [pow_succ, omega3_sq]
  apply Complex.ext
  · simp only [Complex.mul_re, omega3_re, omega3_im, Complex.one_re]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  · simp only [Complex.mul_im, omega3_re, omega3_im, Complex.one_im]
    ring

theorem omega3_conj : starRingEnd ℂ omega3 = omega3 ^ 2 := by
  rw [omega3_sq]
  apply Complex.ext <;> simp [omega3]

theorem omega3_add_sq : omega3 + omega3 ^ 2 = -1 := by
  rw [omega3_sq]
  apply Complex.ext <;> norm_num

/-- Additive character `a ↦ ω^{a.val}` on `𝔽₃`. -/
noncomputable def zmod3Char (a : ZMod 3) : ℂ := omega3 ^ a.val

theorem zmod3Char_zero : zmod3Char 0 = 1 := by simp [zmod3Char]

theorem zmod3Char_add (a b : ZMod 3) : zmod3Char (a + b) = zmod3Char a * zmod3Char b := by
  fin_cases a <;> fin_cases b
  · change omega3 ^ 0 = omega3 ^ 0 * omega3 ^ 0; ring
  · change omega3 ^ 1 = omega3 ^ 0 * omega3 ^ 1; ring
  · change omega3 ^ 2 = omega3 ^ 0 * omega3 ^ 2; ring
  · change omega3 ^ 1 = omega3 ^ 1 * omega3 ^ 0; ring
  · change omega3 ^ 2 = omega3 ^ 1 * omega3 ^ 1; ring
  · change omega3 ^ 0 = omega3 ^ 1 * omega3 ^ 2; rw [pow_zero, ← pow_add, omega3_cube]
  · change omega3 ^ 2 = omega3 ^ 2 * omega3 ^ 0; ring
  · change omega3 ^ 0 = omega3 ^ 2 * omega3 ^ 1; rw [pow_zero, ← pow_add, omega3_cube]
  · change omega3 ^ 1 = omega3 ^ 2 * omega3 ^ 2
    calc omega3 ^ 1 = omega3 * 1 := by ring
      _ = omega3 * omega3 ^ 3 := by rw [omega3_cube]
      _ = omega3 ^ 2 * omega3 ^ 2 := by ring

theorem zmod3Char_sum {α : Type*} (S : Finset α) (f : α → ZMod 3) :
    zmod3Char (∑ a ∈ S, f a) = ∏ a ∈ S, zmod3Char (f a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [zmod3Char_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, zmod3Char_add, ih, Finset.prod_insert ha]

theorem zmod3Char_neg (a : ZMod 3) : zmod3Char (-a) = starRingEnd ℂ (zmod3Char a) := by
  fin_cases a
  · change omega3 ^ 0 = starRingEnd ℂ (omega3 ^ 0); simp
  · change omega3 ^ 2 = starRingEnd ℂ (omega3 ^ 1)
    rw [pow_one, omega3_conj]
  · change omega3 ^ 1 = starRingEnd ℂ (omega3 ^ 2)
    rw [pow_one, ← omega3_conj, Complex.conj_conj]

theorem zmod3Char_sub (a b : ZMod 3) :
    zmod3Char (a - b) = starRingEnd ℂ (zmod3Char b) * zmod3Char a := by
  rw [sub_eq_add_neg, zmod3Char_add, zmod3Char_neg, mul_comm]

theorem zmod3Char_norm (a : ZMod 3) : ‖zmod3Char a‖ = 1 := by
  rw [zmod3Char, norm_pow, omega3_norm, one_pow]

theorem zmod3Char_add_neg_of_ne_zero {a : ZMod 3} (ha : a ≠ 0) :
    zmod3Char a + zmod3Char (-a) = -1 := by
  fin_cases a
  · exact absurd rfl ha
  · change omega3 ^ 1 + omega3 ^ 2 = -1; rw [pow_one]; exact omega3_add_sq
  · change omega3 ^ 2 + omega3 ^ 1 = -1; rw [pow_one, add_comm]; exact omega3_add_sq

/-- Signed element `±1 ∈ 𝔽₃` from a Boolean `b`. -/
def boolSignF3 (b : Bool) : ZMod 3 := if b then 1 else -1

/-- Signed element `±1 ∈ ℝ` from a Boolean `b`. -/
def boolSignR (b : Bool) : ℝ := if b then 1 else -1

theorem zmod3Char_boolSign_mul_walsh (ε : Bool) {n : ℕ} (x y : G n) :
    zmod3Char (boolSignF3 ε * walshHadamardF3 n x y) =
      (-1 / 2 : ℂ) + (((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) * (boolSignR ε : ℂ) * (walshSign x y : ℂ) := by
  unfold boolSignF3 boolSignR walshHadamardF3 walshSign
  rcases zmod2_eq_zero_or_one (dotF2 x y) with h | h <;> rw [h] <;> cases ε
  · change omega3 ^ 2 = _; rw [omega3_sq]; apply Complex.ext <;> simp
  · change omega3 ^ 1 = _; rw [pow_one]; apply Complex.ext <;> simp
  · simp only [zmod2_one_ne_zero, ↓reduceIte, Bool.false_eq_true, mul_neg, neg_mul, neg_neg, one_mul]
    change omega3 ^ 1 = _; rw [pow_one]; apply Complex.ext <;> simp
  · simp only [zmod2_one_ne_zero, ↓reduceIte, mul_neg, one_mul]
    change omega3 ^ 2 = _; rw [omega3_sq]; apply Complex.ext <;> simp

/-- Phase encoding `enc : 𝔽₃^{G_n} → ℂ^{G_n}`, `enc(v)_x = 2^{-n/2} ω^{v_x}`. -/
noncomputable def encF3 (n : ℕ) (v : G n → ZMod 3) : G n → ℂ :=
  fun x => ((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹ * zmod3Char (v x)

theorem cNormSq_encF3 (n : ℕ) (v : G n → ZMod 3) : cNormSq (encF3 n v) = 1 := by
  have hpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  simp only [cNormSq, encF3, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), zmod3Char_norm, mul_one, inv_pow,
    Real.sq_sqrt hpos.le, Finset.sum_const, Finset.card_univ, card_G, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  exact mul_inv_cancel₀ hpos.ne'

theorem cInner_encF3 (n : ℕ) (u v : G n → ZMod 3) :
    cInner (encF3 n u) (encF3 n v) =
      (∑ x : G n, zmod3Char (v x - u x)) / (2 ^ n : ℂ) := by
  have hpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have hsq : ((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹ =
      ((2 ^ n : ℝ) : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hpos.le,
      Complex.ofReal_inv]
  simp only [cInner, encF3, map_mul]
  have hterm : ∀ x : G n,
      starRingEnd ℂ (((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹) * starRingEnd ℂ (zmod3Char (u x)) *
        (((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹ * zmod3Char (v x)) =
      ((2 ^ n : ℝ) : ℂ)⁻¹ * zmod3Char (v x - u x) := fun x => by
    rw [← Complex.ofReal_inv, Complex.conj_ofReal, Complex.ofReal_inv]
    calc (((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹ * starRingEnd ℂ (zmod3Char (u x))) *
          (((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹ * zmod3Char (v x))
        = ((((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹)) *
            (starRingEnd ℂ (zmod3Char (u x)) * zmod3Char (v x)) := by ring
      _ = ((2 ^ n : ℝ) : ℂ)⁻¹ * zmod3Char (v x - u x) := by rw [hsq, ← zmod3Char_sub]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [div_eq_inv_mul]
  simp [Complex.ofReal_pow]

/-! ### Ordered Linearly Independent `k`-Tuples in `𝔽₂^n` & Counting -/

/-- Ordered linearly independent `k`-tuples in `𝔽₂^n`. -/
abbrev IndTuple (n k : ℕ) := { y : Fin k → G n // LinearIndependent (ZMod 2) y }

noncomputable instance instFintypeIndTuple (n k : ℕ) : Fintype (IndTuple n k) := by
  classical exact Subtype.fintype _

theorem card_filter_add_card_filter_not_eq {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card + (Finset.univ.filter (fun x => ¬ p x)).card = Fintype.card α := by
  have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset α) p (fun _ => (1 : ℕ))
  simpa [Finset.sum_const, smul_eq_mul] using h

/-- Cardinality of `IndTuple n k`: exact product `∏ j < k, (2^n - 2^j)`. -/
theorem card_indTuple (n k : ℕ) :
    Fintype.card (IndTuple n k) = ∏ j : Fin k, (2 ^ n - 2 ^ j.val) := by
  classical
  induction k with
  | zero =>
      have hu : Unique (IndTuple n 0) :=
        { default := ⟨Fin.elim0, linearIndependent_empty_type⟩
          uniq := fun ⟨y, _⟩ => Subtype.ext (funext fun i => i.elim0) }
      simp
  | succ k ih =>
      -- Bijection between `IndTuple n (k+1)` and `Σ y : IndTuple n k, {v : G n // v ∉ span(range y.1)}`
      let e : IndTuple n (k + 1) ≃
          Σ y : IndTuple n k, { v : G n // v ∉ Submodule.span (ZMod 2) (Set.range y.1) } :=
        { toFun := fun ⟨y, hy⟩ =>
            ⟨⟨Fin.init y, hy.comp Fin.castSucc (Fin.castSucc_injective k)⟩,
             ⟨y (Fin.last k), fun hmem => by
                have hEq : Set.range (Fin.init y) = y '' (Set.range (Fin.castSucc : Fin k → Fin (k + 1))) := by
                  ext z
                  simp only [Set.mem_range, Set.mem_image, Fin.init]
                  exact ⟨fun ⟨i, hi⟩ => ⟨i.castSucc, ⟨i, rfl⟩, hi⟩,
                         fun ⟨j, ⟨i, hij⟩, hj⟩ => ⟨i, hij ▸ hj⟩⟩
                rw [hEq] at hmem
                have hnot := hy.notMem_span_image (s := Set.range (Fin.castSucc : Fin k → Fin (k + 1)))
                  (x := Fin.last k) (by rintro ⟨i, hi⟩; exact Fin.castSucc_ne_last i hi)
                exact hnot hmem⟩⟩
          invFun := fun ⟨⟨y, hy⟩, ⟨v, hv⟩⟩ =>
            ⟨Fin.snoc (α := fun _ => G n) y v, by
              rw [linearIndependent_iff']
              intro s c hc i hi
              by_cases hlast : Fin.last k ∈ s
              · have hc_last : c (Fin.last k) = 0 := by
                  by_contra hne
                  have h1 : c (Fin.last k) = 1 := zmod2_eq_one_of_ne_zero hne
                  have hv_mem : v ∈ Submodule.span (ZMod 2) (Set.range y) := by
                    have hsum := Finset.add_sum_erase s
                      (fun j => c j • Fin.snoc (α := fun _ => G n) y v j) hlast
                    rw [hc, Fin.snoc_last, h1, one_smul] at hsum
                    have hv_eq : v = ∑ j ∈ s.erase (Fin.last k), c j • Fin.snoc (α := fun _ => G n) y v j := by
                      funext idx
                      exact zmod2_eq_of_add_eq_zero (congrFun hsum idx)
                    rw [hv_eq]
                    refine Submodule.sum_mem _ fun j hj => ?_
                    have hne_last : j ≠ Fin.last k := (Finset.mem_erase.mp hj).1
                    obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hne_last
                    rw [Fin.snoc_castSucc]
                    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j', rfl⟩)
                  exact hv hv_mem
                by_cases hil : i = Fin.last k
                · exact hil ▸ hc_last
                · obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hil
                  let s' : Finset (Fin k) := Finset.univ.filter (fun j : Fin k => j.castSucc ∈ s)
                  have hs' : ∑ j ∈ s', c (Fin.castSucc j) • y j = 0 := by
                    have hsum := Finset.add_sum_erase s
                      (fun j => c j • Fin.snoc (α := fun _ => G n) y v j) hlast
                    rw [hc, hc_last, zero_smul, zero_add] at hsum
                    rw [← hsum]
                    refine Finset.sum_bij (fun (j : Fin k) _ => j.castSucc) ?_ ?_ ?_ ?_
                    · intro j hj
                      exact Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last j, (Finset.mem_filter.mp hj).2⟩
                    · intro a _ b _ h; exact Fin.castSucc_injective k h
                    · intro j hj
                      have hne_l : j ≠ Fin.last k := (Finset.mem_erase.mp hj).1
                      obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hne_l
                      exact ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_erase.mp hj).2⟩, rfl⟩
                    · intro j _; rw [Fin.snoc_castSucc]
                  exact (linearIndependent_iff'.mp hy) s' (fun j => c j.castSucc) hs' i'
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
              · have hil : i ≠ Fin.last k := fun h => hlast (h ▸ hi)
                obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hil
                let s' : Finset (Fin k) := Finset.univ.filter (fun j : Fin k => j.castSucc ∈ s)
                have hs' : ∑ j ∈ s', c (Fin.castSucc j) • y j = 0 := by
                  rw [← hc]
                  refine Finset.sum_bij (fun (j : Fin k) _ => j.castSucc) ?_ ?_ ?_ ?_
                  · intro j hj; exact (Finset.mem_filter.mp hj).2
                  · intro a _ b _ h; exact Fin.castSucc_injective k h
                  · intro j hj
                    have hne_l : j ≠ Fin.last k := fun h => hlast (h ▸ hj)
                    obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hne_l
                    exact ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
                  · intro j _; rw [Fin.snoc_castSucc]
                exact (linearIndependent_iff'.mp hy) s' (fun j => c j.castSucc) hs' i'
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)⟩
          left_inv := fun ⟨y, _⟩ => Subtype.ext (Fin.snoc_init_self y)
          right_inv := fun ⟨⟨y, _⟩, ⟨v, _⟩⟩ => by
            ext1
            · exact Subtype.ext (Fin.init_snoc (α := fun _ => G n) v y)
            · simp [Fin.snoc_last] }
      rw [Fintype.card_congr e, Fintype.card_sigma, Fin.prod_univ_castSucc]
      have hfiber : ∀ y : IndTuple n k,
          Fintype.card { v : G n // v ∉ Submodule.span (ZMod 2) (Set.range y.1) } = 2 ^ n - 2 ^ k := by
        intro y
        have hfr : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range y.1)) = k := by
          rw [finrank_span_eq_card y.2, Fintype.card_fin]
        have hspan_card : Fintype.card (Submodule.span (ZMod 2) (Set.range y.1)) = 2 ^ k := by
          have h1 := Module.card_eq_pow_finrank (K := ZMod 2)
            (V := Submodule.span (ZMod 2) (Set.range y.1))
          simpa [Nat.card_eq_fintype_card, ZMod.card, hfr] using h1
        have hcomp := Fintype.card_subtype_compl (p := fun v : G n => v ∈ Submodule.span (ZMod 2) (Set.range y.1))
        rw [card_G, hspan_card] at hcomp
        exact hcomp
      simp_rw [hfiber, Finset.sum_const, Finset.card_univ, ih, smul_eq_mul, Fin.val_castSucc, Fin.val_last]

theorem card_indTuple_pos {n k : ℕ} (hk : k ≤ n) : 0 < Fintype.card (IndTuple n k) := by
  rw [card_indTuple]
  refine Finset.prod_pos fun j _ => Nat.sub_pos_of_lt ?_
  exact Nat.pow_lt_pow_right (by norm_num) (lt_of_lt_of_le j.isLt hk)

theorem nonempty_indTuple {n k : ℕ} (hk : k ≤ n) : Nonempty (IndTuple n k) :=
  Fintype.card_pos_iff.mp (card_indTuple_pos hk)

/-- Elementary product bound: if `0 ≤ f i ≤ c` on `S`, then `∏ i ∈ S, f i ≤ c ^ S.card`. -/
theorem finset_prod_le_pow {α : Type*} (S : Finset α) (f : α → ℝ) {c : ℝ}
    (hf0 : ∀ i ∈ S, 0 ≤ f i) (hfc : ∀ i ∈ S, f i ≤ c) :
    ∏ i ∈ S, f i ≤ c ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
      have hih := ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfc i (Finset.mem_insert_of_mem hi))
      have ha0 := hf0 a (Finset.mem_insert_self a s)
      have hac := hfc a (Finset.mem_insert_self a s)
      have hs0 : 0 ≤ ∏ i ∈ s, f i :=
        Finset.prod_nonneg fun i hi => hf0 i (Finset.mem_insert_of_mem hi)
      exact mul_le_mul hac hih hs0 (ha0.trans hac)

/-- Elementary union bound: `1 - ∏ (1 - a_j) ≤ ∑ a_j` for `a_j ∈ [0, 1]`. -/
theorem one_sub_prod_one_sub_le_sum {k : ℕ} (a : Fin k → ℝ)
    (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∀ j, a j ≤ 1) :
    1 - ∏ j : Fin k, (1 - a j) ≤ ∑ j : Fin k, a j := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
      have hih := ih (fun j => a j.castSucc) (fun j => ha0 _) (fun j => ha1 _)
      have hprod_le : ∏ j : Fin k, (1 - a j.castSucc) ≤ 1 := by
        simpa using finset_prod_le_pow (Finset.univ : Finset (Fin k))
          (fun j => 1 - a j.castSucc) (c := 1)
          (fun j _ => by linarith [ha1 j.castSucc])
          (fun j _ => by linarith [ha0 j.castSucc])
      have ha_last0 := ha0 (Fin.last k)
      nlinarith

/-- Geometric sum `∑ j : Fin k, (2 : ℝ) ^ j.val = 2 ^ k - 1`. -/
theorem sum_two_pow_fin (k : ℕ) :
    ∑ j : Fin k, (2 : ℝ) ^ j.val = (2 : ℝ) ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih, pow_succ]
      ring

/-- Probe vector `a(y, ε) = ∑ j, ε_j e_{y_j} ∈ 𝔽₃^{G_n}` (works for both independent and arbitrary tuples). -/
def probeVecF3 {n k : ℕ} (y : Fin k → G n) (ε : Fin k → Bool) : G n → ZMod 3 :=
  fun w => ∑ j : Fin k, if y j = w then boolSignF3 (ε j) else 0

theorem mulVec_probeVecF3 {n k : ℕ} (A : Matrix (G n) (G n) (ZMod 3))
    (y : Fin k → G n) (ε : Fin k → Bool) (x : G n) :
    A.mulVec (probeVecF3 y ε) x = ∑ j : Fin k, boolSignF3 (ε j) * A x (y j) := by
  simp only [Matrix.mulVec, dotProduct, probeVecF3, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (y j)]
  · simp [mul_comm]
  · intro w _ hne; simp [hne.symm]
  · intro hnot; exact absurd (Finset.mem_univ (y j)) hnot

/-- The probe set `Ω = IndTuple n k × (Fin k → Bool)` in Alman's proof. -/
abbrev AlmanProbe (n k : ℕ) := IndTuple n k × (Fin k → Bool)

/-- **Josh Alman's Lemma 3 (`arXiv:2608.06592`, Correlation Lower Bound):**
If `Δ = H_n - L` has at most `N^2 / 100` nonzero entries, `k` is even, and `2 * k + 1 < n`, then
`Re(E_{α ∈ Ω} ⟨enc(L a_α), enc(H_n a_α)⟩) > (1/2) * (19/20)^k`. -/
theorem alman_lemma_signal {n k : ℕ} (hk_even : Even k) (hkn : 2 * k + 1 < n)
    (L : Matrix (G n) (G n) (ZMod 3))
    (hdist : (matHammingDist (walshHadamardF3 n) L : ℝ) ≤ (2 ^ n : ℝ) ^ 2 / 100) :
    letI : Nonempty (AlmanProbe n k) :=
      ⟨⟨Classical.choice (nonempty_indTuple (by omega)), fun _ => true⟩⟩
    ((1 : ℝ) / 2) * (19 / 20 : ℝ) ^ k <
      ((∑ α : AlmanProbe n k,
          cInner (encF3 n (L.mulVec (probeVecF3 α.1.1 α.2)))
                 (encF3 n ((walshHadamardF3 n).mulVec (probeVecF3 α.1.1 α.2)))) /
        (Fintype.card (AlmanProbe n k) : ℂ)).re := by
  classical
  have hkn_le : k ≤ n := by omega
  let Δ : Matrix (G n) (G n) (ZMod 3) := walshHadamardF3 n - L
  have hN_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  -- Define `z(y, ε) = (1 / N) ∑_x ω^{(Δ a)_x}` for any `(y, ε) ∈ (Fin k → G n) × (Fin k → Bool)`
  let z : (Fin k → G n) × (Fin k → Bool) → ℂ := fun p =>
    (∑ x : G n, zmod3Char (Δ.mulVec (probeVecF3 p.1 p.2) x)) / (2 ^ n : ℂ)
  have hz_eq : ∀ α : AlmanProbe n k,
      cInner (encF3 n (L.mulVec (probeVecF3 α.1.1 α.2)))
             (encF3 n ((walshHadamardF3 n).mulVec (probeVecF3 α.1.1 α.2))) = z (α.1.1, α.2) := by
    intro α
    rw [cInner_encF3]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    simp only [Δ, Matrix.sub_mulVec, Pi.sub_apply]
  have hz_re_le_one : ∀ p, (z p).re ≤ 1 := fun p => by
    have hnorm : ‖z p‖ ≤ 1 := by
      dsimp only [z]
      rw [norm_div, Complex.norm_pow, Complex.norm_ofNat]
      have h1 : ‖∑ x : G n, zmod3Char (Δ.mulVec (probeVecF3 p.1 p.2) x)‖ ≤ (2 ^ n : ℝ) := by
        calc ‖∑ x : G n, zmod3Char (Δ.mulVec (probeVecF3 p.1 p.2) x)‖
            ≤ ∑ x : G n, ‖zmod3Char (Δ.mulVec (probeVecF3 p.1 p.2) x)‖ := norm_sum_le _ _
          _ = (2 ^ n : ℝ) := by simp [zmod3Char_norm]
      exact (div_le_one hN_pos).mpr h1
    exact (Complex.re_le_norm _).trans hnorm
  -- Step 1: Full (with-replacement) expectation equals `(1/N) ∑_x (1 - 3/2 d_x)^k`
  let rowNnz : G n → ℕ := fun x => (Finset.univ.filter (fun y : G n => Δ x y ≠ 0)).card
  let dx : G n → ℝ := fun x => (rowNnz x : ℝ) / (2 ^ n : ℝ)
  have hsum_rowNnz : ∑ x : G n, rowNnz x = matHammingDist (walshHadamardF3 n) L := by
    rw [matHammingDist_eq_nnz_sub]
    dsimp only [rowNnz, matNnz, Δ]
    simp_rw [Finset.card_filter]
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : (walshHadamardF3 n - L) p.1 p.2 ≠ 0
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]
  have hsingle_factor : ∀ x : G n,
      (∑ y : G n, ∑ ε : Bool, zmod3Char (boolSignF3 ε * Δ x y)) =
        (((2 : ℝ) * (2 ^ n : ℝ) * (1 - (3 / 2 : ℝ) * dx x) : ℝ) : ℂ) := fun x => by
    have hinner : ∀ y : G n,
        (∑ ε : Bool, zmod3Char (boolSignF3 ε * Δ x y)) = if Δ x y = 0 then (2 : ℂ) else (-1 : ℂ) := by
      intro y
      rw [Fintype.sum_bool]
      simp only [boolSignF3, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul]
      split_ifs with h0
      · simp [h0, zmod3Char_zero]; ring
      · exact zmod3Char_add_neg_of_ne_zero h0
    simp_rw [hinner]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hzero_card : (Finset.univ.filter (fun y : G n => Δ x y = 0)).card = 2 ^ n - rowNnz x := by
      have h1 := card_filter_add_card_filter_not_eq (fun y : G n => Δ x y = 0)
      rw [card_G] at h1
      have heq : (Finset.univ.filter (fun y : G n => ¬ Δ x y = 0)).card = rowNnz x := rfl
      omega
    have hrow_le : rowNnz x ≤ 2 ^ n := by
      calc rowNnz x ≤ (Finset.univ : Finset (G n)).card := Finset.card_filter_le _ _
        _ = 2 ^ n := card_G n
    rw [hzero_card]
    change ((2 ^ n - rowNnz x : ℕ) : ℂ) * 2 + ((rowNnz x : ℕ) : ℂ) * (-1) = _
    rw [Nat.cast_sub hrow_le]
    dsimp only [dx]
    push_cast
    field_simp [hN_pos.ne']
    ring
  have hfull_sum :
      (∑ p : (Fin k → G n) × (Fin k → Bool), z p) =
        (((((2 : ℝ) * (2 ^ n : ℝ)) ^ k / (2 ^ n : ℝ)) *
          ∑ x : G n, (1 - (3 / 2 : ℝ) * dx x) ^ k : ℝ) : ℂ) := by
    dsimp only [z]
    rw [← Finset.sum_div, Finset.sum_comm]
    have hrow : ∀ x : G n,
        ∑ p : (Fin k → G n) × (Fin k → Bool), zmod3Char (Δ.mulVec (probeVecF3 p.1 p.2) x) =
          (((2 : ℝ) * (2 ^ n : ℝ) * (1 - (3 / 2 : ℝ) * dx x) : ℝ) : ℂ) ^ k := fun x => by
      have hterm : ∀ p : (Fin k → G n) × (Fin k → Bool),
          zmod3Char (Δ.mulVec (probeVecF3 p.1 p.2) x) =
            ∏ j : Fin k, zmod3Char (boolSignF3 (p.2 j) * Δ x (p.1 j)) := fun p => by
        rw [mulVec_probeVecF3, zmod3Char_sum]
      simp_rw [hterm]
      let eProd : (Fin k → G n × Bool) ≃ ((Fin k → G n) × (Fin k → Bool)) :=
        { toFun := fun f => (fun j => (f j).1, fun j => (f j).2)
          invFun := fun p j => (p.1 j, p.2 j)
          left_inv := fun _ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      rw [← Equiv.sum_comp eProd]
      change (∑ f : Fin k → G n × Bool, ∏ j : Fin k, zmod3Char (boolSignF3 (f j).2 * Δ x (f j).1)) = _
      rw [← Fintype.prod_sum (fun (_ : Fin k) (gb : G n × Bool) => zmod3Char (boolSignF3 gb.2 * Δ x gb.1))]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      rw [Fintype.sum_prod_type]
      exact hsingle_factor x
    simp_rw [hrow]
    rw [show (2 ^ n : ℂ) = ((2 ^ n : ℝ) : ℂ) by norm_cast]
    push_cast
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_pow]
    ring
  -- Step 2: Apply even-power Jensen to get `E_full[z] ≥ (197/200)^k`
  have hfull_card : (Fintype.card ((Fin k → G n) × (Fin k → Bool)) : ℝ) = ((2 : ℝ) * (2 ^ n : ℝ)) ^ k := by
    simp [Fintype.card_prod, Fintype.card_pi, mul_pow, mul_comm]
  have hfull_avg_ge : (197 / 200 : ℝ) ^ k ≤
      ((∑ p : (Fin k → G n) × (Fin k → Bool), z p) /
        (Fintype.card ((Fin k → G n) × (Fin k → Bool)) : ℂ)).re := by
    have hre : ((∑ p : (Fin k → G n) × (Fin k → Bool), z p) /
        (Fintype.card ((Fin k → G n) × (Fin k → Bool)) : ℂ)).re =
        (∑ x : G n, (1 - (3 / 2 : ℝ) * dx x) ^ k) / (2 ^ n : ℝ) := by
      rw [hfull_sum, show (Fintype.card ((Fin k → G n) × (Fin k → Bool)) : ℂ) =
        (((Fintype.card ((Fin k → G n) × (Fin k → Bool)) : ℝ) : ℂ)) by simp,
        ← Complex.ofReal_div, Complex.ofReal_re, hfull_card]
      have hne : ((2 : ℝ) * (2 ^ n : ℝ)) ^ k ≠ 0 := by positivity
      field_simp [hne, hN_pos.ne']
    rw [hre]
    have hJ := avg_even_pow_le hk_even (fun x : G n => 1 - (3 / 2 : ℝ) * dx x)
    rw [card_G, Nat.cast_pow, Nat.cast_ofNat] at hJ
    have havg_dx : (∑ x : G n, (1 - (3 / 2 : ℝ) * dx x)) / (2 ^ n : ℝ) ≥ 197 / 200 := by
      have hsum_dx : ∑ x : G n, dx x = (matHammingDist (walshHadamardF3 n) L : ℝ) / (2 ^ n : ℝ) := by
        dsimp only [dx]
        rw [← Finset.sum_div, ← Nat.cast_sum, hsum_rowNnz]
      have hsum_1 : ∑ x : G n, (1 - (3 / 2 : ℝ) * dx x) =
          (2 ^ n : ℝ) - (3 / 2 : ℝ) * ((matHammingDist (walshHadamardF3 n) L : ℝ) / (2 ^ n : ℝ)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_G, nsmul_eq_mul, mul_one,
          ← Finset.mul_sum, hsum_dx]
        norm_cast
      rw [hsum_1]
      have hdelta : (matHammingDist (walshHadamardF3 n) L : ℝ) / ((2 ^ n : ℝ) ^ 2) ≤ 1 / 100 := by
        rw [div_le_iff₀ (pow_pos hN_pos 2)]
        linarith
      have hdiv : ((2 ^ n : ℝ) - (3 / 2 : ℝ) * ((matHammingDist (walshHadamardF3 n) L : ℝ) / (2 ^ n : ℝ))) /
          (2 ^ n : ℝ) = 1 - (3 / 2 : ℝ) * ((matHammingDist (walshHadamardF3 n) L : ℝ) / ((2 ^ n : ℝ) ^ 2)) := by
        field_simp [hN_pos.ne']
      rw [hdiv]
      linarith
    calc (197 / 200 : ℝ) ^ k
        ≤ ((∑ x : G n, (1 - (3 / 2 : ℝ) * dx x)) / (2 ^ n : ℝ)) ^ k :=
          pow_le_pow_left₀ (by norm_num) havg_dx k
      _ ≤ (∑ x : G n, (1 - (3 / 2 : ℝ) * dx x) ^ k) / (2 ^ n : ℝ) := hJ
  -- Step 3: Split full sum into independent (`AlmanProbe n k`) vs dependent tuples
  set tot : ℝ := (Fintype.card ((Fin k → G n) × (Fin k → Bool)) : ℝ)
  set indC : ℝ := (Fintype.card (AlmanProbe n k) : ℝ)
  have htot_pos : 0 < tot := Nat.cast_pos.mpr Fintype.card_pos
  have hind_pos : 0 < indC := by
    dsimp only [indC]
    rw [Fintype.card_prod]
    have h1 := card_indTuple_pos hkn_le
    have h2 : 0 < Fintype.card (Fin k → Bool) := Fintype.card_pos
    exact_mod_cast Nat.mul_pos h1 h2
  have hind_le_tot : indC ≤ tot := by
    dsimp only [indC, tot]
    rw [Fintype.card_prod, Fintype.card_prod]
    have hsub : Fintype.card (IndTuple n k) ≤ Fintype.card (Fin k → G n) :=
      Fintype.card_subtype_le _
    exact_mod_cast Nat.mul_le_mul_right _ hsub
  set η : ℝ := 1 - indC / tot
  -- Bound `η < 2^(k - n) ≤ (1/2) * (19/20)^k`
  have hη_lt : η < ((1 : ℝ) / 2) * (19 / 20 : ℝ) ^ k := by
    have hind_div : indC / tot = ∏ j : Fin k, (1 - (2 : ℝ) ^ j.val / (2 ^ n : ℝ)) := by
      dsimp only [indC, tot]
      rw [Fintype.card_prod, Fintype.card_prod, card_indTuple]
      have hcard_fn : (Fintype.card (Fin k → G n) : ℝ) = (2 ^ n : ℝ) ^ k := by
        simp [Fintype.card_pi]
      have hbool_pos : (0 : ℝ) < (Fintype.card (Fin k → Bool) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ hbool_pos.ne', hcard_fn, Nat.cast_prod]
      rw [show (2 ^ n : ℝ) ^ k = ∏ _j : Fin k, (2 ^ n : ℝ) by simp]
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hjle : 2 ^ j.val ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (le_of_lt (lt_of_lt_of_le j.isLt hkn_le))
      rw [Nat.cast_sub hjle, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, sub_div, div_self hN_pos.ne']
    have hη_le_sum : η ≤ ∑ j : Fin k, (2 : ℝ) ^ j.val / (2 ^ n : ℝ) := by
      dsimp only [η]
      rw [hind_div]
      refine one_sub_prod_one_sub_le_sum _ (fun j => by positivity) (fun j => ?_)
      rw [div_le_one hN_pos]
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) (le_of_lt (lt_of_lt_of_le j.isLt hkn_le))
    have hsum_lt : ∑ j : Fin k, (2 : ℝ) ^ j.val / (2 ^ n : ℝ) < (2 : ℝ) ^ k / (2 ^ n : ℝ) := by
      rw [← Finset.sum_div, sum_two_pow_fin]
      exact div_lt_div_of_pos_right (by linarith) hN_pos
    have hpow_le : (2 : ℝ) ^ k / (2 ^ n : ℝ) ≤ ((1 : ℝ) / 2) * (1 / 2 : ℝ) ^ k := by
      have h1 : (2 : ℝ) ^ (2 * k + 1) ≤ (2 : ℝ) ^ n := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) (le_of_lt hkn)
      rw [div_le_iff₀ hN_pos]
      calc (2 : ℝ) ^ k = ((1 : ℝ) / 2) * (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ (2 * k + 1) := by
              rw [pow_succ, pow_mul]
              have h4 : (1 / 2 : ℝ) ^ k * ((2 : ℝ) ^ 2) ^ k = (2 : ℝ) ^ k := by
                rw [← mul_pow]; norm_num
              linarith
        _ ≤ ((1 : ℝ) / 2) * (1 / 2 : ℝ) ^ k * (2 ^ n : ℝ) := by
              exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have hhalf_le : ((1 : ℝ) / 2) * (1 / 2 : ℝ) ^ k ≤ ((1 : ℝ) / 2) * (19 / 20 : ℝ) ^ k := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) k) (by norm_num)
    linarith
  -- Step 4: Conditioning inequality `(1 - η) * Re(E_Ω[z]) ≥ E_full[z] - η`
  let fullInd : Finset ((Fin k → G n) × (Fin k → Bool)) :=
    Finset.univ.filter (fun p => LinearIndependent (ZMod 2) p.1)
  have hsum_ind_eq :
      (∑ α : AlmanProbe n k, z (α.1.1, α.2)) = ∑ p ∈ fullInd, z p := by
    refine Finset.sum_bij (fun α _ => (α.1.1, α.2)) ?_ ?_ ?_ ?_
    · intro α _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, α.1.2⟩
    · intro ⟨⟨y₁, _⟩, ε₁⟩ _ ⟨⟨y₂, _⟩, ε₂⟩ _ h
      cases h; rfl
    · intro ⟨y, ε⟩ hp
      exact ⟨⟨⟨y, (Finset.mem_filter.mp hp).2⟩, ε⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  have hcard_fullInd : (fullInd.card : ℝ) = indC := by
    dsimp only [indC]
    exact_mod_cast (Finset.card_bij (s := (Finset.univ : Finset (AlmanProbe n k))) (t := fullInd)
      (fun α _ => (α.1.1, α.2))
      (fun α _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, α.1.2⟩)
      (fun ⟨⟨_, _⟩, _⟩ _ ⟨⟨_, _⟩, _⟩ _ h => by cases h; rfl)
      (fun ⟨y, ε⟩ hp => ⟨⟨⟨y, (Finset.mem_filter.mp hp).2⟩, ε⟩, Finset.mem_univ _, rfl⟩)).symm
  have hsplit_re :
      ((∑ p : (Fin k → G n) × (Fin k → Bool), z p) / (tot : ℂ)).re ≤
        (indC / tot) * ((∑ α : AlmanProbe n k, z (α.1.1, α.2)) / (indC : ℂ)).re + η := by
    have hsplit : ∑ p : (Fin k → G n) × (Fin k → Bool), z p =
        (∑ p ∈ fullInd, z p) + ∑ p ∈ Finset.univ.filter (fun p => ¬ LinearIndependent (ZMod 2) p.1), z p := by
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ _ z).symm
    have hcompl_card : ((Finset.univ.filter (fun p : (Fin k → G n) × (Fin k → Bool) =>
        ¬ LinearIndependent (ZMod 2) p.1)).card : ℝ) = tot - indC := by
      have h1 := card_filter_add_card_filter_not_eq
        (fun p : (Fin k → G n) × (Fin k → Bool) => LinearIndependent (ZMod 2) p.1)
      have h1r : (fullInd.card : ℝ) + ((Finset.univ.filter (fun p : (Fin k → G n) × (Fin k → Bool) =>
          ¬ LinearIndependent (ZMod 2) p.1)).card : ℝ) = tot := by
        rw [← Nat.cast_add]
        dsimp only [fullInd, tot]
        exact_mod_cast h1
      linarith
    have hcompl_le : (∑ p ∈ Finset.univ.filter (fun p : (Fin k → G n) × (Fin k → Bool) =>
        ¬ LinearIndependent (ZMod 2) p.1), z p).re ≤ tot - indC := by
      rw [Complex.re_sum]
      calc ∑ p ∈ Finset.univ.filter _, (z p).re
          ≤ ∑ _p ∈ Finset.univ.filter _, (1 : ℝ) := Finset.sum_le_sum fun p _ => hz_re_le_one p
        _ = tot - indC := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcompl_card]
    have hre_div : ∀ (w : ℂ) (c : ℝ), (w / (c : ℂ)).re = w.re / c := fun w c => by
      rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul, div_eq_inv_mul]
    rw [hre_div, hre_div, hsplit, Complex.add_re, ← hsum_ind_eq, add_div]
    have h1 : (∑ α : AlmanProbe n k, z (α.1.1, α.2)).re / tot =
        (indC / tot) * ((∑ α : AlmanProbe n k, z (α.1.1, α.2)).re / indC) := by
      field_simp [hind_pos.ne', htot_pos.ne']
    have h2 : (∑ p ∈ Finset.univ.filter (fun p : (Fin k → G n) × (Fin k → Bool) =>
        ¬ LinearIndependent (ZMod 2) p.1), z p).re / tot ≤ η := by
      dsimp only [η]
      rw [show 1 - indC / tot = (tot - indC) / tot by field_simp [htot_pos.ne']]
      exact div_le_div_of_nonneg_right hcompl_le htot_pos.le
    linarith
  -- Conclude `Re(E_Ω[z]) > (1/2) * (19/20)^k`
  have h197_ge_19 : (19 / 20 : ℝ) ^ k ≤ (197 / 200 : ℝ) ^ k :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) k
  simp_rw [hz_eq]
  have havg_eq : (Fintype.card (AlmanProbe n k) : ℂ) = (indC : ℂ) := by simp [indC]
  rw [havg_eq]
  set E_ind : ℝ := ((∑ α : AlmanProbe n k, z (α.1.1, α.2)) / (indC : ℂ)).re
  have htot_cast : (Fintype.card ((Fin k → G n) × (Fin k → Bool)) : ℂ) = (tot : ℂ) := by simp [tot]
  rw [htot_cast] at hfull_avg_ge
  have hprod_gt : ((1 : ℝ) / 2) * (19 / 20 : ℝ) ^ k < (indC / tot) * E_ind := by
    linarith
  have hfrac_le_one : indC / tot ≤ 1 := (div_le_one htot_pos).mpr hind_le_tot
  have hfrac_pos : 0 < indC / tot := div_pos hind_pos htot_pos
  have hE_pos : 0 < E_ind := by
    by_contra hle; push Not at hle
    have : (indC / tot) * E_ind ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hfrac_pos.le hle
    have : (0 : ℝ) < ((1 : ℝ) / 2) * (19 / 20 : ℝ) ^ k := by positivity
    linarith
  nlinarith

/-! ### Gaussian Elimination Pivot Projection & Alman's Lemma 4 (`lem:column-weight`) -/

/-- For any subspace `D ≤ 𝔽₂^k` of dimension `t`, there is a pivot coordinate set `J ⊆ Fin k`
of size `t` on which the coordinate restriction `D → (J → 𝔽₂)` is injective. -/
theorem exists_injective_coord_proj {k : ℕ} (D : Submodule (ZMod 2) (Fin k → ZMod 2)) :
    ∃ J : Finset (Fin k), J.card = Module.finrank (ZMod 2) D ∧
      ∀ u ∈ D, (∀ j ∈ J, u j = 0) → u = 0 := by
  classical
  have hex : ∃ m : ℕ, ∃ J : Finset (Fin k), J.card = m ∧ ∀ u ∈ D, (∀ j ∈ J, u j = 0) → u = 0 :=
    ⟨k, Finset.univ, Finset.card_fin k, fun u _ hu => funext fun j => hu j (Finset.mem_univ j)⟩
  set m := Nat.find hex
  obtain ⟨J, hJ_card, hJ_inj⟩ := Nat.find_spec hex
  let res : D →ₗ[ZMod 2] (J → ZMod 2) :=
    { toFun := fun u j => u.1 j.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hres_inj : Function.Injective res := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    ext1
    exact hJ_inj u.1 u.2 (fun j hj => congrFun hu ⟨j, hj⟩)
  have hres_surj : Function.Surjective res := by
    by_contra hnsurj
    have hlt : LinearMap.range res < ⊤ := lt_top_iff_ne_top.mpr fun htop =>
      hnsurj (LinearMap.range_eq_top.mp htop)
    obtain ⟨K, hK_compl⟩ := Submodule.exists_isCompl (LinearMap.range res)
    have hK_ne : K ≠ ⊥ := by
      intro hbot
      have htop : LinearMap.range res = ⊤ := by
        simpa [hbot] using hK_compl.codisjoint.eq_top
      exact hlt.ne htop
    obtain ⟨v₀, hv₀K, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK_ne
    let projK : (J → ZMod 2) →ₗ[ZMod 2] K :=
      Submodule.projectionOnto K (LinearMap.range res) hK_compl.symm
    have hex_coord : ∃ j₀ : J, (projK (Pi.single j₀ (1 : ZMod 2))) ≠ 0 := by
      by_contra hall
      push Not at hall
      have hproj_zero : projK v₀ = 0 := by
        have hv_eq : v₀ = ∑ j : J, v₀ j • Pi.single j (1 : ZMod 2) := by
          funext i; simp [Pi.single_apply]
        rw [hv_eq, map_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [map_smul, hall j, smul_zero]
      have hproj_self : projK v₀ = ⟨v₀, hv₀K⟩ :=
        Submodule.projectionOnto_apply_left hK_compl.symm ⟨v₀, hv₀K⟩
      rw [hproj_self] at hproj_zero
      exact hv₀_ne (congrArg Subtype.val hproj_zero)
    obtain ⟨j₀, hj₀⟩ := hex_coord
    have herase_inj : ∀ u ∈ D, (∀ j ∈ J.erase j₀.1, u j = 0) → u = 0 := by
      intro u hu hzero
      apply hJ_inj u hu
      intro j hj
      by_cases hjj : j = j₀.1
      · subst hjj
        have hmem_range : res ⟨u, hu⟩ ∈ LinearMap.range res := ⟨⟨u, hu⟩, rfl⟩
        have hproj_res : projK (res ⟨u, hu⟩) = 0 :=
          Submodule.projectionOnto_apply_right hK_compl.symm ⟨res ⟨u, hu⟩, hmem_range⟩
        have hres_eq : res ⟨u, hu⟩ = u j₀.1 • Pi.single j₀ (1 : ZMod 2) := by
          funext i
          simp only [res, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
          by_cases hi : i = j₀
          · subst hi; simp
          · rw [ite_eq_right hi, mul_zero]
            exact hzero i.1 (Finset.mem_erase.mpr ⟨fun h => hi (Subtype.ext h), i.2⟩)
        rw [hres_eq, map_smul] at hproj_res
        by_contra hne
        have h1 : u j₀.1 = 1 := zmod2_eq_one_of_ne_zero hne
        rw [h1, one_smul] at hproj_res
        exact hj₀ hproj_res
      · exact hzero j (Finset.mem_erase.mpr ⟨hjj, hj⟩)
    have herase_card : (J.erase j₀.1).card < m := by
      rw [Finset.card_erase_of_mem j₀.2, hJ_card]
      have hpos : 0 < J.card := Finset.card_pos.mpr ⟨j₀.1, j₀.2⟩
      omega
    exact Nat.find_min hex herase_card ⟨J.erase j₀.1, rfl, herase_inj⟩
  let e : D ≃ₗ[ZMod 2] (J → ZMod 2) := LinearEquiv.ofBijective res ⟨hres_inj, hres_surj⟩
  have hfr : Module.finrank (ZMod 2) D = J.card := by
    rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  exact ⟨J, hfr.symm, hJ_inj⟩

/-- Coefficient weight sum over a `t`-dimensional subspace `D ≤ 𝔽₂^k`:
for any `a, b ≥ 0` with `a + b = 1` and `ρ = max a b`, `∑_{u : D} a^{k - |u|} b^{|u|} ≤ ρ^{k - t}`. -/
theorem bernoulli_subspace_weight_le {k : ℕ} (D : Submodule (ZMod 2) (Fin k → ZMod 2))
    {a b ρ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (haρ : a ≤ ρ) (hbρ : b ≤ ρ) :
    letI : Fintype D := by classical exact Subtype.fintype _
    ∑ u : D, (∏ j : Fin k, if u.1 j = 0 then a else b) ≤
      ρ ^ (k - Module.finrank (ZMod 2) D) := by
  classical
  obtain ⟨J, hJ_card, hJ_inj⟩ := exists_injective_coord_proj D
  have hρ0 : 0 ≤ ρ := ha.trans haρ
  have hsplit : ∀ u : Fin k → ZMod 2,
      (∏ j : Fin k, if u j = 0 then a else b) =
        (∏ j ∈ J, if u j = 0 then a else b) * (∏ j ∈ Jᶜ, if u j = 0 then a else b) := fun u => by
    rw [← Finset.prod_union disjoint_compl_right, Finset.union_compl]
  have hcompl_le : ∀ u : Fin k → ZMod 2,
      (∏ j ∈ Jᶜ, if u j = 0 then a else b) ≤ ρ ^ (k - Module.finrank (ZMod 2) D) := fun u => by
    calc (∏ j ∈ Jᶜ, if u j = 0 then a else b)
        ≤ ρ ^ Jᶜ.card := finset_prod_le_pow Jᶜ (fun j => if u j = 0 then a else b)
            (fun j _ => by split_ifs <;> assumption)
            (fun j _ => by split_ifs <;> assumption)
      _ = ρ ^ (k - Module.finrank (ZMod 2) D) := by
          rw [Finset.card_compl, Fintype.card_fin, hJ_card]
  let restr : D → (J → ZMod 2) := fun u j => u.1 j.1
  have hrestr_inj : Function.Injective restr := by
    intro u₁ u₂ heq
    have hdiff : u₁.1 - u₂.1 ∈ D := D.sub_mem u₁.2 u₂.2
    have hz : ∀ j ∈ J, (u₁.1 - u₂.1) j = 0 := fun j hj => by
      have h1 : u₁.1 j = u₂.1 j := congrFun heq ⟨j, hj⟩
      simp [h1]
    exact Subtype.ext (sub_eq_zero.mp (hJ_inj (u₁.1 - u₂.1) hdiff hz))
  have hbound_step :
      ∑ u : D, (∏ j : Fin k, if u.1 j = 0 then a else b) ≤
      (∑ u : D, (∏ j : J, if restr u j = 0 then a else b)) * ρ ^ (k - Module.finrank (ZMod 2) D) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [hsplit u.1]
    have hJprod : (∏ j ∈ J, if u.1 j = 0 then a else b) = ∏ j : J, if restr u j = 0 then a else b :=
      (Finset.prod_attach J (fun j => if u.1 j = 0 then a else b)).symm
    rw [hJprod]
    exact mul_le_mul_of_nonneg_left (hcompl_le u.1)
      (Finset.prod_nonneg fun j _ => by split_ifs <;> assumption)
  have himage_le :
      ∑ u : D, (∏ j : J, if restr u j = 0 then a else b) ≤
      ∑ x : J → ZMod 2, (∏ j : J, if x j = 0 then a else b) := by
    have hinjOn : Set.InjOn restr (Finset.univ : Finset D) := fun _ _ _ _ h => hrestr_inj h
    rw [← Finset.sum_image (f := fun x : J → ZMod 2 => ∏ j : J, if x j = 0 then a else b) hinjOn]
    exact Finset.sum_le_univ_sum_of_nonneg fun x =>
      Finset.prod_nonneg fun j _ => by split_ifs <;> assumption
  have hsum_one : ∑ x : J → ZMod 2, (∏ j : J, if x j = 0 then a else b) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : J) (c : ZMod 2) => if c = 0 then a else b)]
    have hpair : (∑ c : ZMod 2, if c = 0 then a else b) = 1 := by
      rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
      simp [hab]
    simp_rw [hpair]
    simp
  calc ∑ u : D, (∏ j : Fin k, if u.1 j = 0 then a else b)
      ≤ (∑ u : D, (∏ j : J, if restr u j = 0 then a else b)) * ρ ^ (k - Module.finrank (ZMod 2) D) := hbound_step
    _ ≤ (∑ x : J → ZMod 2, (∏ j : J, if x j = 0 then a else b)) * ρ ^ (k - Module.finrank (ZMod 2) D) :=
        mul_le_mul_of_nonneg_right himage_le (pow_nonneg hρ0 _)
    _ = ρ ^ (k - Module.finrank (ZMod 2) D) := by rw [hsum_one, one_mul]

/-- Linear bijection `φ_α(u) = ∑ j, u_j y_j` from `𝔽₂^k` to `span(y_α)`. -/
def phiMap {n k : ℕ} (y : Fin k → G n) : (Fin k → ZMod 2) →ₗ[ZMod 2] G n :=
  { toFun := fun u => ∑ j : Fin k, u j • y j
    map_add' := fun u v => by simp [add_smul, Finset.sum_add_distrib]
    map_smul' := fun c u => by simp [Finset.smul_sum, mul_smul] }

theorem phiMap_injective {n k : ℕ} (y : IndTuple n k) : Function.Injective (phiMap y.1) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  funext j
  exact (linearIndependent_iff'.mp y.2) Finset.univ u hu j (Finset.mem_univ j)

theorem phiMap_mem_span {n k : ℕ} (y : Fin k → G n) (u : Fin k → ZMod 2) :
    phiMap y u ∈ Submodule.span (ZMod 2) (Set.range y) := by
  change ∑ j : Fin k, u j • y j ∈ Submodule.span (ZMod 2) (Set.range y)
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range.mpr ⟨j, rfl⟩))

/-- **Alman's Column Expansion Eq. (3.5) + Overlap Bound Eq. (3.7):**
For any two probes `α, β ∈ AlmanProbe n k`, letting `t = dim(span(y_α) ∩ span(y_β))`,
`‖⟨p_α, p_β⟩‖ ≤ (3 / 4) ^ (k - t)`. -/
theorem alman_overlap_le_of_inter_dim {n k : ℕ} (α β : AlmanProbe n k) :
    let p := fun γ : AlmanProbe n k => encF3 n ((walshHadamardF3 n).mulVec (probeVecF3 γ.1.1 γ.2))
    let t := Module.finrank (ZMod 2)
      ↥(Submodule.span (ZMod 2) (Set.range α.1.1) ⊓ Submodule.span (ZMod 2) (Set.range β.1.1))
    ‖cInner (p α) (p β)‖ ≤ (3 / 4 : ℝ) ^ (k - t) := by
  classical
  intro p t
  let coeff : AlmanProbe n k → (Fin k → ZMod 2) → ℂ := fun γ u =>
    ∏ j : Fin k, if u j = 0 then (-1 / 2 : ℂ)
      else (((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) * (boolSignR (γ.2 j) : ℂ)
  have hexpand : ∀ γ : AlmanProbe n k, ∀ x : G n,
      p γ x = ∑ u : Fin k → ZMod 2, coeff γ u * walshCol n (phiMap γ.1.1 u) x := fun γ x => by
    dsimp only [p, encF3, walshCol]
    rw [mulVec_probeVecF3, zmod3Char_sum]
    simp_rw [zmod3Char_boolSign_mul_walsh]
    have hprod_sum :
        (∏ j : Fin k, ((-1 / 2 : ℂ) +
          (((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) * (boolSignR (γ.2 j) : ℂ) * (walshSign x (γ.1.1 j) : ℂ))) =
        ∑ u : Fin k → ZMod 2,
          ∏ j : Fin k, if u j = 0 then (-1 / 2 : ℂ)
            else (((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) * (boolSignR (γ.2 j) : ℂ) * (walshSign x (γ.1.1 j) : ℂ) := by
      rw [← Fintype.prod_sum (fun (j : Fin k) (c : ZMod 2) =>
        if c = 0 then (-1 / 2 : ℂ)
        else (((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) * (boolSignR (γ.2 j) : ℂ) * (walshSign x (γ.1.1 j) : ℂ))]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
      simp
    rw [hprod_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hsplit : (∏ j : Fin k, if u j = 0 then (-1 / 2 : ℂ)
          else (((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) * (boolSignR (γ.2 j) : ℂ) * (walshSign x (γ.1.1 j) : ℂ)) =
        coeff γ u * (walshSign x (phiMap γ.1.1 u) : ℂ) := by
      dsimp only [coeff, phiMap, LinearMap.coe_mk, AddHom.coe_mk]
      rw [walshSign_sum_right, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rcases zmod2_eq_zero_or_one (u j) with hu | hu <;> rw [hu]
      · simp [walshSign_zero_right]
      · simp [mul_assoc]
    rw [hsplit]; ring
  have hinner_eq : cInner (p α) (p β) =
      ∑ u : Fin k → ZMod 2, ∑ v : Fin k → ZMod 2,
        if phiMap α.1.1 u = phiMap β.1.1 v then starRingEnd ℂ (coeff α u) * coeff β v else 0 := by
    have hpα : p α = fun x => ∑ u : Fin k → ZMod 2, coeff α u * walshCol n (phiMap α.1.1 u) x :=
      funext (hexpand α)
    have hpβ : p β = fun x => ∑ v : Fin k → ZMod 2, coeff β v * walshCol n (phiMap β.1.1 v) x :=
      funext (hexpand β)
    rw [hpα, hpβ, cInner_sum_left]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [cInner_sum_right]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [cInner_smul_left, cInner_smul_right, cInner_walshCol]
    split_ifs <;> ring
  let W := Submodule.span (ZMod 2) (Set.range α.1.1) ⊓ Submodule.span (ZMod 2) (Set.range β.1.1)
  have hfr_comap : ∀ γ : AlmanProbe n k,
      W ≤ Submodule.span (ZMod 2) (Set.range γ.1.1) →
      Module.finrank (ZMod 2) (W.comap (phiMap γ.1.1)) = t := fun γ hWle => by
    let f : (W.comap (phiMap γ.1.1)) →ₗ[ZMod 2] W :=
      { toFun := fun u => ⟨phiMap γ.1.1 u.1, u.2⟩
        map_add' := fun u v => Subtype.ext (map_add (phiMap γ.1.1) u.1 v.1)
        map_smul' := fun c u => Subtype.ext (map_smul (phiMap γ.1.1) c u.1) }
    let e : (W.comap (phiMap γ.1.1)) ≃ₗ[ZMod 2] W :=
      LinearEquiv.ofBijective f
        ⟨fun u v h => Subtype.ext (phiMap_injective γ.1 (congrArg Subtype.val h)),
         fun ⟨w, hw⟩ => by
           have hmem := hWle hw
           rw [Submodule.mem_span_range_iff_exists_fun] at hmem
           obtain ⟨u, hu⟩ := hmem
           exact ⟨⟨u, by simpa [phiMap, hu] using hw⟩, Subtype.ext hu⟩⟩
    exact e.finrank_eq
  let bα : W → ℂ := fun w => ∑ u : Fin k → ZMod 2, if phiMap α.1.1 u = w.1 then coeff α u else 0
  let bβ : W → ℂ := fun w => ∑ v : Fin k → ZMod 2, if phiMap β.1.1 v = w.1 then coeff β v else 0
  have hinner_W : cInner (p α) (p β) = cInner bα bβ := by
    rw [hinner_eq]
    dsimp only [cInner, bα, bβ]
    have htermW : ∀ w : W,
        starRingEnd ℂ (∑ u : Fin k → ZMod 2, if phiMap α.1.1 u = w.1 then coeff α u else 0) *
          (∑ v : Fin k → ZMod 2, if phiMap β.1.1 v = w.1 then coeff β v else 0) =
        ∑ u : Fin k → ZMod 2, ∑ v : Fin k → ZMod 2,
          if phiMap α.1.1 u = w.1 ∧ phiMap β.1.1 v = w.1 then starRingEnd ℂ (coeff α u) * coeff β v else 0 := by
      intro w
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hu : phiMap α.1.1 u = w.1 <;> by_cases hv : phiMap β.1.1 v = w.1 <;> simp [hu, hv]
    simp_rw [htermW]
    have hswap1 :
        (∑ w : W, ∑ u : Fin k → ZMod 2, ∑ v : Fin k → ZMod 2,
          if phiMap α.1.1 u = w.1 ∧ phiMap β.1.1 v = w.1 then starRingEnd ℂ (coeff α u) * coeff β v else 0) =
        ∑ u : Fin k → ZMod 2, ∑ v : Fin k → ZMod 2, ∑ w : W,
          if phiMap α.1.1 u = w.1 ∧ phiMap β.1.1 v = w.1 then starRingEnd ℂ (coeff α u) * coeff β v else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
    rw [hswap1]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases heq : phiMap α.1.1 u = phiMap β.1.1 v
    · rw [ite_eq_left heq]
      have hw : phiMap α.1.1 u ∈ W :=
        ⟨phiMap_mem_span α.1.1 u, heq ▸ phiMap_mem_span β.1.1 v⟩
      rw [Finset.sum_eq_single ⟨phiMap α.1.1 u, hw⟩]
      · simp [heq]
      · intro w _ hne
        rw [ite_eq_right]; rintro ⟨h1, _⟩; exact hne (Subtype.ext h1.symm)
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [ite_eq_right heq]
      refine (Finset.sum_eq_zero fun w _ => ?_).symm
      rw [ite_eq_right]; rintro ⟨h1, h2⟩; exact heq (h1.trans h2.symm)
  have hnorm_coeff : ∀ γ : AlmanProbe n k, ∀ u : Fin k → ZMod 2,
      ‖coeff γ u‖ ^ 2 = ∏ j : Fin k, if u j = 0 then (1 / 4 : ℝ) else (3 / 4 : ℝ) := fun γ u => by
    dsimp only [coeff]
    rw [norm_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs
    · norm_num
    · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Complex.norm_real, mul_pow]
      have hsign : |boolSignR (γ.2 j)| ^ 2 = 1 := by
        cases γ.2 j <;> simp [boolSignR]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, hsign, mul_one,
        abs_of_nonneg (by positivity), div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
  have hnormSq_le : ∀ γ : AlmanProbe n k,
      (hW : W ≤ Submodule.span (ZMod 2) (Set.range γ.1.1)) →
      cNormSq (fun w : W => ∑ u : Fin k → ZMod 2, if phiMap γ.1.1 u = w.1 then coeff γ u else 0) ≤
        (3 / 4 : ℝ) ^ (k - t) := fun γ hW => by
    let eW : (W.comap (phiMap γ.1.1)) ≃ W :=
      Equiv.ofBijective (fun u => ⟨phiMap γ.1.1 u.1, u.2⟩)
        ⟨fun u v h => Subtype.ext (phiMap_injective γ.1 (congrArg Subtype.val h)),
         fun ⟨w, hw⟩ => by
           have hmem := hW hw
           rw [Submodule.mem_span_range_iff_exists_fun] at hmem
           obtain ⟨u, hu⟩ := hmem
           exact ⟨⟨u, by simpa [phiMap, hu] using hw⟩, Subtype.ext hu⟩⟩
    have hval_eq : ∀ u : W.comap (phiMap γ.1.1),
        (∑ v : Fin k → ZMod 2, if phiMap γ.1.1 v = (eW u).1 then coeff γ v else 0) = coeff γ u.1 := fun u => by
      rw [Finset.sum_eq_single u.1]
      · have he : phiMap γ.1.1 u.1 = (eW u).1 := rfl
        rw [ite_eq_left he]
      · intro v _ hne
        rw [ite_eq_right]; intro h; exact hne (phiMap_injective γ.1 h)
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    dsimp only [cNormSq]
    rw [← Equiv.sum_comp eW]
    simp_rw [hval_eq, hnorm_coeff γ]
    have hle := bernoulli_subspace_weight_le (W.comap (phiMap γ.1.1))
      (a := 1 / 4) (b := 3 / 4) (ρ := 3 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
    rwa [hfr_comap γ hW] at hle
  have hcs := norm_cInner_sq_le bα bβ
  rw [← hinner_W] at hcs
  have hα := hnormSq_le α inf_le_left
  have hβ := hnormSq_le β inf_le_right
  have hsq : ‖cInner (p α) (p β)‖ ^ 2 ≤ ((3 / 4 : ℝ) ^ (k - t)) ^ 2 := by
    calc ‖cInner (p α) (p β)‖ ^ 2
        ≤ cNormSq bα * cNormSq bβ := hcs
      _ ≤ (3 / 4 : ℝ) ^ (k - t) * (3 / 4 : ℝ) ^ (k - t) :=
          mul_le_mul hα hβ (cNormSq_nonneg _) (by positivity)
      _ = ((3 / 4 : ℝ) ^ (k - t)) ^ 2 := (sq _).symm
  nlinarith [norm_nonneg (cInner (p α) (p β)), show (0 : ℝ) ≤ (3 / 4 : ℝ) ^ (k - t) by positivity]

/-! ### Alman's Lemma 5 (Subspace Intersection Tail), Proposition 6, & Theorem 1 -/

/-- `GL(n, 𝔽₂)` transitivity on ordered linearly independent `t`-tuples in `𝔽₂^n`. -/
theorem exists_linearEquiv_map_indTuple {n t : ℕ} (w₁ w₂ : IndTuple n t) :
    ∃ e : G n ≃ₗ[ZMod 2] G n, ∀ i : Fin t, e (w₁.1 i) = w₂.1 i := by
  classical
  let S₁ := Submodule.span (ZMod 2) (Set.range w₁.1)
  let S₂ := Submodule.span (ZMod 2) (Set.range w₂.1)
  obtain ⟨K₁, hK₁⟩ := Submodule.exists_isCompl S₁
  obtain ⟨K₂, hK₂⟩ := Submodule.exists_isCompl S₂
  have hfrS₁ : Module.finrank (ZMod 2) S₁ = t := by
    rw [finrank_span_eq_card w₁.2, Fintype.card_fin]
  have hfrS₂ : Module.finrank (ZMod 2) S₂ = t := by
    rw [finrank_span_eq_card w₂.2, Fintype.card_fin]
  have hfrK : Module.finrank (ZMod 2) K₁ = Module.finrank (ZMod 2) K₂ := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hK₁
    have h2 := Submodule.finrank_add_eq_of_isCompl hK₂
    omega
  let eK : K₁ ≃ₗ[ZMod 2] K₂ := LinearEquiv.ofFinrankEq K₁ K₂ hfrK
  let b₁ : Module.Basis (Fin t) (ZMod 2) S₁ := Module.Basis.span w₁.2
  let b₂ : Module.Basis (Fin t) (ZMod 2) S₂ := Module.Basis.span w₂.2
  let eS : S₁ ≃ₗ[ZMod 2] S₂ := b₁.equiv b₂ (Equiv.refl (Fin t))
  let e₁ : (S₁ × K₁) ≃ₗ[ZMod 2] G n := Submodule.prodEquivOfIsCompl S₁ K₁ hK₁
  let e₂ : (S₂ × K₂) ≃ₗ[ZMod 2] G n := Submodule.prodEquivOfIsCompl S₂ K₂ hK₂
  let e : G n ≃ₗ[ZMod 2] G n := e₁.symm.trans ((eS.prodCongr eK).trans e₂)
  refine ⟨e, fun i => ?_⟩
  have h1 : e₁ (b₁ i, 0) = w₁.1 i := by
    change (b₁ i : G n) + (0 : G n) = w₁.1 i
    rw [add_zero]
    exact congrArg Subtype.val (Module.Basis.span_apply w₁.2 i)
  have h2 : e₂ (b₂ i, 0) = w₂.1 i := by
    change (b₂ i : G n) + (0 : G n) = w₂.1 i
    rw [add_zero]
    exact congrArg Subtype.val (Module.Basis.span_apply w₂.2 i)
  calc e (w₁.1 i)
      = e₂ ((eS.prodCongr eK) (e₁.symm (e₁ (b₁ i, 0)))) := by rw [← h1]; rfl
    _ = e₂ (eS (b₁ i), eK 0) := by simp
    _ = e₂ (b₂ i, 0) := by simp [eS]
    _ = w₂.1 i := h2

/-- **Alman's Lemma 5 (`arXiv:2608.06592`, Tail Bound for Random Subspace Intersections — pure `ℕ` form):**
For any `k`-dimensional subspace `U ≤ 𝔽₂^n` (`2k ≤ n`) and any `t ≤ k`,
`#{y ∈ IndTuple n k : t ≤ finrank(U ∩ span(y))} * 2 ^ ((n - 2 * k) * t) ≤ |IndTuple n k|`. -/
theorem alman_lemma_intersection_tail_nat {n k t : ℕ} (hk : 2 * k ≤ n) (ht : t ≤ k)
    (U : Submodule (ZMod 2) (G n)) (hU : Module.finrank (ZMod 2) U = k) :
    (Finset.univ.filter (fun y : IndTuple n k =>
      t ≤ Module.finrank (ZMod 2) ↥(U ⊓ Submodule.span (ZMod 2) (Set.range y.1)))).card *
      2 ^ ((n - 2 * k) * t) ≤ Fintype.card (IndTuple n k) := by
  classical
  set Sbad := Finset.univ.filter (fun y : IndTuple n k =>
    t ≤ Module.finrank (ZMod 2) ↥(U ⊓ Submodule.span (ZMod 2) (Set.range y.1)))
  by_cases ht0 : t = 0
  · subst ht0
    simp only [mul_zero, pow_zero, mul_one]
    exact Finset.card_filter_le _ _
  let IndInU : Finset (IndTuple n t) :=
    Finset.univ.filter (fun w : IndTuple n t => ∀ i : Fin t, w.1 i ∈ U)
  let contCount : IndTuple n t → ℕ := fun w =>
    (Finset.univ.filter (fun y : IndTuple n k =>
      ∀ i : Fin t, w.1 i ∈ Submodule.span (ZMod 2) (Set.range y.1))).card
  -- Step 1: Union bound `Sbad.card ≤ ∑ w ∈ IndInU, contCount w`
  have hunion : Sbad.card ≤ ∑ w ∈ IndInU, contCount w := by
    have hcov : Sbad ⊆ IndInU.biUnion (fun w =>
        Finset.univ.filter (fun y : IndTuple n k =>
          ∀ i : Fin t, w.1 i ∈ Submodule.span (ZMod 2) (Set.range y.1))) := by
      intro y hy
      have hdim : t ≤ Module.finrank (ZMod 2) ↥(U ⊓ Submodule.span (ZMod 2) (Set.range y.1)) :=
        (Finset.mem_filter.mp hy).2
      let W := U ⊓ Submodule.span (ZMod 2) (Set.range y.1)
      let bW := Module.finBasis (ZMod 2) W
      let w : Fin t → G n := fun i => (bW ⟨i.val, lt_of_lt_of_le i.isLt hdim⟩).1
      have hw_ind : LinearIndependent (ZMod 2) w := by
        have h1 : LinearIndependent (ZMod 2) (fun i : Fin t => bW ⟨i.val, lt_of_lt_of_le i.isLt hdim⟩) :=
          bW.linearIndependent.comp (fun i : Fin t => ⟨i.val, lt_of_lt_of_le i.isLt hdim⟩)
            (fun i j h => Fin.ext (by simpa using congrArg Fin.val h))
        exact h1.map' W.subtype (Submodule.ker_subtype W)
      refine Finset.mem_biUnion.mpr ⟨⟨w, hw_ind⟩, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i =>
          ((bW ⟨i.val, lt_of_lt_of_le i.isLt hdim⟩).2).1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i =>
          ((bW ⟨i.val, lt_of_lt_of_le i.isLt hdim⟩).2).2⟩
    exact (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  -- Step 2: `contCount w` is constant over all `w : IndTuple n t`
  have hconst : ∀ w₁ w₂ : IndTuple n t, contCount w₁ = contCount w₂ := fun w₁ w₂ => by
    obtain ⟨e, he⟩ := exists_linearEquiv_map_indTuple w₁ w₂
    dsimp only [contCount]
    refine Finset.card_bij
      (fun y _ => ⟨fun j => e (y.1 j), y.2.map' e.toLinearMap e.ker⟩) ?_ ?_ ?_
    · intro y hy
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
      have hmem := (Finset.mem_filter.mp hy).2 i
      rw [← he i]
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem ⊢
      obtain ⟨c, hc⟩ := hmem
      exact ⟨c, by rw [← hc, map_sum]; simp [map_smul]⟩
    · intro y₁ _ y₂ _ h
      apply Subtype.ext; funext j
      exact e.injective (congrFun (congrArg Subtype.val h) j)
    · intro y hy
      let y' : IndTuple n k := ⟨fun j => e.symm (y.1 j), y.2.map' e.symm.toLinearMap e.symm.ker⟩
      refine ⟨y', Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩, ?_⟩
      · have hmem := (Finset.mem_filter.mp hy).2 i
        rw [Submodule.mem_span_range_iff_exists_fun] at hmem ⊢
        obtain ⟨c, hc⟩ := hmem
        refine ⟨c, ?_⟩
        have h3 := congrArg e.symm hc
        rw [map_sum, ← he i, e.symm_apply_apply] at h3
        simpa [y', map_smul] using h3
      · apply Subtype.ext; funext j; simp [y']
  -- Step 3: Pick any `w₀ : IndTuple n t` and double-count `(y, w)` with `∀ i, w i ∈ span(y)`
  have ht_le_n : t ≤ n := by omega
  obtain ⟨w₀⟩ := nonempty_indTuple ht_le_n
  have hdouble :
      Fintype.card (IndTuple n t) * contCount w₀ =
        Fintype.card (IndTuple n k) * Fintype.card (IndTuple k t) := by
    have hL : Fintype.card (IndTuple n t) * contCount w₀ =
        ∑ w : IndTuple n t, contCount w := by
      simp_rw [fun w => hconst w w₀, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [hL]
    dsimp only [contCount]
    have hswap : (∑ w : IndTuple n t, (Finset.univ.filter (fun y : IndTuple n k =>
          ∀ i : Fin t, w.1 i ∈ Submodule.span (ZMod 2) (Set.range y.1))).card) =
        ∑ y : IndTuple n k, (Finset.univ.filter (fun w : IndTuple n t =>
          ∀ i : Fin t, w.1 i ∈ Submodule.span (ZMod 2) (Set.range y.1))).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    have hinner : ∀ y : IndTuple n k,
        (Finset.univ.filter (fun w : IndTuple n t =>
          ∀ i : Fin t, w.1 i ∈ Submodule.span (ZMod 2) (Set.range y.1))).card =
        Fintype.card (IndTuple k t) := fun y => by
      have hex_phi : ∀ v ∈ Submodule.span (ZMod 2) (Set.range y.1), ∃ c : Fin k → ZMod 2, phiMap y.1 c = v := by
        intro v hv
        rw [Submodule.mem_span_range_iff_exists_fun] at hv
        exact hv
      refine Finset.card_bij
        (fun w hw => ⟨fun i => Classical.choose (hex_phi (w.1 i) ((Finset.mem_filter.mp hw).2 i)), by
          have hspec : ∀ i : Fin t,
              phiMap y.1 (Classical.choose (hex_phi (w.1 i) ((Finset.mem_filter.mp hw).2 i))) = w.1 i :=
            fun i => Classical.choose_spec (hex_phi (w.1 i) ((Finset.mem_filter.mp hw).2 i))
          rw [linearIndependent_iff']
          intro s c hc i hi
          have hmap := congrArg (phiMap y.1) hc
          rw [map_sum, map_zero] at hmap
          simp_rw [map_smul, hspec] at hmap
          exact (linearIndependent_iff'.mp w.2) s c hmap i hi⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro w₁ h1 w₂ h2 heq
        apply Subtype.ext; funext i
        have h1s := Classical.choose_spec (hex_phi (w₁.1 i) ((Finset.mem_filter.mp h1).2 i))
        have h2s := Classical.choose_spec (hex_phi (w₂.1 i) ((Finset.mem_filter.mp h2).2 i))
        have hci := congrFun (congrArg Subtype.val heq) i
        exact h1s.symm.trans ((congrArg (phiMap y.1) hci).trans h2s)
      · intro u _
        let w : IndTuple n t := ⟨fun i => phiMap y.1 (u.1 i),
          u.2.map' (phiMap y.1) (LinearMap.ker_eq_bot.mpr (phiMap_injective y))⟩
        refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => phiMap_mem_span y.1 (u.1 i)⟩, ?_⟩
        apply Subtype.ext; funext i
        have hs := Classical.choose_spec (hex_phi (phiMap y.1 (u.1 i)) (phiMap_mem_span y.1 (u.1 i)))
        exact phiMap_injective y hs
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  -- Step 4: Ratio bound `|IndTuple k t| * 2^((n - k) * t) ≤ |IndTuple n t|`
  have hratio : Fintype.card (IndTuple k t) * 2 ^ ((n - k) * t) ≤ Fintype.card (IndTuple n t) := by
    rw [card_indTuple, card_indTuple,
      show 2 ^ ((n - k) * t) = ∏ _i : Fin t, 2 ^ (n - k) by simp [← pow_mul]]
    rw [← Finset.prod_mul_distrib]
    have hpt : ∀ i ∈ (Finset.univ : Finset (Fin t)),
        (2 ^ k - 2 ^ i.val) * 2 ^ (n - k) ≤ 2 ^ n - 2 ^ i.val := fun i _ => by
      have hi_le_k : i.val ≤ k := le_of_lt (lt_of_lt_of_le i.isLt ht)
      have hsub_mul : (2 ^ k - 2 ^ i.val) * 2 ^ (n - k) = 2 ^ n - 2 ^ (i.val + (n - k)) := by
        rw [Nat.sub_mul, ← pow_add, ← pow_add, Nat.add_sub_of_le (by omega)]
      rw [hsub_mul]
      exact Nat.sub_le_sub_left (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)) (2 ^ n)
    clear * - hpt
    induction (Finset.univ : Finset (Fin t)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact Nat.mul_le_mul (hpt a (Finset.mem_univ a)) ih
  -- Step 5: Cancel `|IndTuple k t| > 0` to get `contCount w₀ * 2^((n - k) * t) ≤ |IndTuple n k|`
  have hcont_bound : contCount w₀ * 2 ^ ((n - k) * t) ≤ Fintype.card (IndTuple n k) := by
    have hpos_kt : 0 < Fintype.card (IndTuple k t) := card_indTuple_pos ht
    have h1 : Fintype.card (IndTuple k t) * (contCount w₀ * 2 ^ ((n - k) * t)) ≤
        Fintype.card (IndTuple k t) * Fintype.card (IndTuple n k) := by
      calc Fintype.card (IndTuple k t) * (contCount w₀ * 2 ^ ((n - k) * t))
          = (Fintype.card (IndTuple k t) * 2 ^ ((n - k) * t)) * contCount w₀ := by ring
        _ ≤ Fintype.card (IndTuple n t) * contCount w₀ := Nat.mul_le_mul_right _ hratio
        _ = Fintype.card (IndTuple k t) * Fintype.card (IndTuple n k) := by rw [hdouble, mul_comm]
    exact Nat.le_of_mul_le_mul_left h1 hpos_kt
  -- Step 6: `IndInU.card ≤ 2 ^ (k * t)`
  have hIndU_le : IndInU.card ≤ 2 ^ (k * t) := by
    have hUcard : Fintype.card U = 2 ^ k := by
      have h1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := U)
      simpa [Nat.card_eq_fintype_card, ZMod.card, hU] using h1
    have hinj : IndInU.card ≤ Fintype.card (Fin t → U) := by
      refine Finset.card_le_card_of_injOn
        (fun w => fun i : Fin t => if h : ∀ j : Fin t, w.1 j ∈ U then ⟨w.1 i, h i⟩ else (0 : U)) ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro w₁ h1 w₂ h2 heq
        have hw1 := (Finset.mem_filter.mp h1).2
        have hw2 := (Finset.mem_filter.mp h2).2
        apply Subtype.ext; funext i
        have hi := congrFun heq i
        dsimp only at hi
        rw [dite_eq_left hw1, dite_eq_left hw2] at hi
        exact congrArg Subtype.val hi
    calc IndInU.card ≤ Fintype.card (Fin t → U) := hinj
      _ = (2 ^ k) ^ t := by simp [Fintype.card_pi, hUcard]
      _ = 2 ^ (k * t) := (pow_mul 2 k t).symm
  -- Step 7: Combine!
  calc Sbad.card * 2 ^ ((n - 2 * k) * t)
      ≤ (∑ w ∈ IndInU, contCount w) * 2 ^ ((n - 2 * k) * t) := Nat.mul_le_mul_right _ hunion
    _ = (IndInU.card * contCount w₀) * 2 ^ ((n - 2 * k) * t) := by
        simp_rw [fun w => hconst w w₀, Finset.sum_const, smul_eq_mul]
    _ ≤ (2 ^ (k * t) * contCount w₀) * 2 ^ ((n - 2 * k) * t) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hIndU_le)
    _ = contCount w₀ * (2 ^ (k * t) * 2 ^ ((n - 2 * k) * t)) := by ring
    _ = contCount w₀ * 2 ^ ((n - k) * t) := by
        rw [← pow_add, ← add_mul, show k + (n - 2 * k) = n - k by omega]
    _ ≤ Fintype.card (IndTuple n k) := hcont_bound

/-- Finite geometric sum bound: `∑ ℓ ∈ range (k + 1), (27 / 32 : ℝ) ^ ℓ < 8`. -/
theorem sum_27_div_32_lt_eight (k : ℕ) :
    ∑ ℓ ∈ Finset.range (k + 1), (27 / 32 : ℝ) ^ ℓ < 8 := by
  have hgeom : ∑ ℓ ∈ Finset.range (k + 1), (27 / 32 : ℝ) ^ ℓ =
      ((1 : ℝ) - (27 / 32 : ℝ) ^ (k + 1)) / (5 / 32) := by
    rw [geom_sum_eq (by norm_num)]
    ring
  rw [hgeom]
  have hpos : (0 : ℝ) < (27 / 32 : ℝ) ^ (k + 1) := by positivity
  linarith

/-- **Alman's Proposition 6 (`arXiv:2608.06592`, High-Moment Overlap Bound):**
For `2 * k < n`, `g = n - 2 * k`, `s = 3 * g`, and ANY `α ∈ AlmanProbe n k`:
`E_{β ∈ Ω} ‖⟨p_α, p_β⟩‖^s < 8 * 2^{-(g * k)}`. -/
theorem alman_prop_average_overlap {n k : ℕ} (hk : 2 * k < n) (α : AlmanProbe n k) :
    let g := n - 2 * k
    let s := 3 * g
    let p := fun γ : AlmanProbe n k => encF3 n ((walshHadamardF3 n).mulVec (probeVecF3 γ.1.1 γ.2))
    (∑ β : AlmanProbe n k, ‖cInner (p α) (p β)‖ ^ s) / (Fintype.card (AlmanProbe n k) : ℝ) <
      8 * ((1 / 2 : ℝ) ^ (g * k)) := by
  classical
  intro g s p
  have hg_pos : 1 ≤ g := by dsimp only [g]; omega
  let U := Submodule.span (ZMod 2) (Set.range α.1.1)
  have hU_dim : Module.finrank (ZMod 2) U = k := by
    rw [finrank_span_eq_card α.1.2, Fintype.card_fin]
  let interDim : IndTuple n k → ℕ := fun y =>
    Module.finrank (ZMod 2) ↥(U ⊓ Submodule.span (ZMod 2) (Set.range y.1))
  have hinter_le : ∀ y : IndTuple n k, interDim y ≤ k := fun y => by
    calc interDim y ≤ Module.finrank (ZMod 2) U := Submodule.finrank_mono inf_le_left
      _ = k := hU_dim
  have hcard_pos : (0 : ℝ) < (Fintype.card (IndTuple n k) : ℝ) :=
    Nat.cast_pos.mpr (card_indTuple_pos (by omega))
  have hbool_pos : (0 : ℝ) < (Fintype.card (Fin k → Bool) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hstep1 :
      (∑ β : AlmanProbe n k, ‖cInner (p α) (p β)‖ ^ s) / (Fintype.card (AlmanProbe n k) : ℝ) ≤
      (∑ y : IndTuple n k, (3 / 4 : ℝ) ^ (s * (k - interDim y))) / (Fintype.card (IndTuple n k) : ℝ) := by
    rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
    have hinner : ∀ y : IndTuple n k,
        ∑ ε : Fin k → Bool, ‖cInner (p α) (p (y, ε))‖ ^ s ≤
          (Fintype.card (Fin k → Bool) : ℝ) * (3 / 4 : ℝ) ^ (s * (k - interDim y)) := fun y => by
      calc ∑ ε : Fin k → Bool, ‖cInner (p α) (p (y, ε))‖ ^ s
          ≤ ∑ _ε : Fin k → Bool, ((3 / 4 : ℝ) ^ (k - interDim y)) ^ s :=
            Finset.sum_le_sum fun ε _ =>
              pow_le_pow_left₀ (norm_nonneg _) (alman_overlap_le_of_inter_dim α (y, ε)) s
        _ = (Fintype.card (Fin k → Bool) : ℝ) * (3 / 4 : ℝ) ^ (s * (k - interDim y)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← pow_mul, mul_comm (k - interDim y) s]
    have hsum : ∑ y : IndTuple n k, ∑ ε : Fin k → Bool, ‖cInner (p α) (p (y, ε))‖ ^ s ≤
        (Fintype.card (Fin k → Bool) : ℝ) * ∑ y : IndTuple n k, (3 / 4 : ℝ) ^ (s * (k - interDim y)) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun y _ => hinner y
    calc (∑ y : IndTuple n k, ∑ ε : Fin k → Bool, ‖cInner (p α) (p (y, ε))‖ ^ s) /
            ((Fintype.card (IndTuple n k) : ℝ) * (Fintype.card (Fin k → Bool) : ℝ))
        ≤ ((Fintype.card (Fin k → Bool) : ℝ) * ∑ y : IndTuple n k, (3 / 4 : ℝ) ^ (s * (k - interDim y))) /
            ((Fintype.card (IndTuple n k) : ℝ) * (Fintype.card (Fin k → Bool) : ℝ)) :=
          div_le_div_of_nonneg_right hsum (mul_pos hcard_pos hbool_pos).le
      _ = (∑ y : IndTuple n k, (3 / 4 : ℝ) ^ (s * (k - interDim y))) / (Fintype.card (IndTuple n k) : ℝ) := by
          field_simp [hcard_pos.ne', hbool_pos.ne']
  have hgroup :
      (∑ y : IndTuple n k, (3 / 4 : ℝ) ^ (s * (k - interDim y))) / (Fintype.card (IndTuple n k) : ℝ) ≤
      ∑ t ∈ Finset.range (k + 1), ((1 / 2 : ℝ) ^ (g * t)) * ((3 / 4 : ℝ) ^ (s * (k - t))) := by
    have hpart : ∑ y : IndTuple n k, (3 / 4 : ℝ) ^ (s * (k - interDim y)) =
        ∑ t ∈ Finset.range (k + 1),
          ((Finset.univ.filter (fun y : IndTuple n k => interDim y = t)).card : ℝ) *
            (3 / 4 : ℝ) ^ (s * (k - t)) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := interDim) (t := Finset.range (k + 1))
        (fun y _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hinter_le y)))]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hconst : ∑ y ∈ Finset.univ.filter (fun y : IndTuple n k => interDim y = t),
          (3 / 4 : ℝ) ^ (s * (k - interDim y)) =
          ∑ _y ∈ Finset.univ.filter (fun y : IndTuple n k => interDim y = t),
          (3 / 4 : ℝ) ^ (s * (k - t)) :=
        Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2]
      rw [hconst, Finset.sum_const, nsmul_eq_mul]
    rw [hpart, Finset.sum_div]
    refine Finset.sum_le_sum fun t ht => ?_
    have ht_le : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hle_ge : (Finset.univ.filter (fun y : IndTuple n k => interDim y = t)).card ≤
        (Finset.univ.filter (fun y : IndTuple n k => t ≤ interDim y)).card :=
      Finset.card_le_card fun y hy =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_eq (Finset.mem_filter.mp hy).2.symm⟩
    have htail_nat := alman_lemma_intersection_tail_nat (by omega) ht_le U hU_dim
    have htail_real : ((Finset.univ.filter (fun y : IndTuple n k => interDim y = t)).card : ℝ) /
        (Fintype.card (IndTuple n k) : ℝ) ≤ (1 / 2 : ℝ) ^ (g * t) := by
      have h1 : ((Finset.univ.filter (fun y : IndTuple n k => interDim y = t)).card : ℝ) *
          (2 : ℝ) ^ (g * t) ≤ (Fintype.card (IndTuple n k) : ℝ) := by
        exact_mod_cast (Nat.mul_le_mul_right _ hle_ge).trans htail_nat
      rw [div_le_iff₀ hcard_pos, one_div, inv_pow, mul_comm, ← div_eq_mul_inv,
        le_div_iff₀ (by positivity)]
      exact h1
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right htail_real (by positivity)
  have hterm_eq : ∀ t ∈ Finset.range (k + 1),
      ((1 / 2 : ℝ) ^ (g * t)) * ((3 / 4 : ℝ) ^ (s * (k - t))) ≤
        ((1 / 2 : ℝ) ^ (g * k)) * ((27 / 32 : ℝ) ^ (k - t)) := fun t ht => by
    have ht_le : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hident : ((1 / 2 : ℝ) ^ (g * t)) * ((3 / 4 : ℝ) ^ (s * (k - t))) =
        ((1 / 2 : ℝ) ^ (g * k)) * ((27 / 32 : ℝ) ^ (g * (k - t))) := by
      dsimp only [s]
      have hsplit : g * k = g * t + g * (k - t) := by
        rw [← mul_add, Nat.add_sub_of_le ht_le]
      rw [hsplit, pow_add, mul_assoc,
        show (3 / 4 : ℝ) ^ (3 * (g * (k - t))) = (27 / 64 : ℝ) ^ (g * (k - t)) by
          rw [pow_mul]; norm_num,
        mul_assoc, ← mul_pow]
      congr 1
      norm_num
    rw [hident]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_mul_of_pos_left (k - t) hg_pos)
  have hsum_rev :
      ∑ t ∈ Finset.range (k + 1), ((1 / 2 : ℝ) ^ (g * k)) * ((27 / 32 : ℝ) ^ (k - t)) =
      ((1 / 2 : ℝ) ^ (g * k)) * ∑ ℓ ∈ Finset.range (k + 1), (27 / 32 : ℝ) ^ ℓ := by
    rw [← Finset.mul_sum]
    congr 1
    refine Finset.sum_bij (fun t _ => k - t) ?_ ?_ ?_ ?_
    · intro t ht; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega)
    · intro t₁ h1 t₂ h2 heq
      have := Finset.mem_range.mp h1; have := Finset.mem_range.mp h2; omega
    · intro ℓ hℓ
      have := Finset.mem_range.mp hℓ
      exact ⟨k - ℓ, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _; rfl
  have hsum_le :
      ∑ t ∈ Finset.range (k + 1), ((1 / 2 : ℝ) ^ (g * t)) * ((3 / 4 : ℝ) ^ (s * (k - t))) ≤
      ((1 / 2 : ℝ) ^ (g * k)) * ∑ ℓ ∈ Finset.range (k + 1), (27 / 32 : ℝ) ^ ℓ := by
    rw [← hsum_rev]
    exact Finset.sum_le_sum hterm_eq
  have hlt : ((1 / 2 : ℝ) ^ (g * k)) * ∑ ℓ ∈ Finset.range (k + 1), (27 / 32 : ℝ) ^ ℓ <
      8 * ((1 / 2 : ℝ) ^ (g * k)) := by
    rw [mul_comm]
    exact mul_lt_mul_of_pos_right (sum_27_div_32_lt_eight k) (by positivity)
  exact lt_of_le_of_lt ((hstep1.trans hgroup).trans hsum_le) hlt

/-- **Josh Alman's Theorem 1 (`arXiv:2608.06592`, Aug 2026 — First-Ever Explicit Superlogarithmic
Constant-Fraction Matrix Rigidity, Full `0 sorry` Lean 4 Formalization):**
For every integer `n ≥ 2000`, letting `N = 2^n`,
`R_{H_n}^{𝔽₃}(⌊n² / 80⌋) > N² / 100`. -/
theorem alman_thm1_walsh_hadamard_f3_rigidity (n : ℕ) (hn : 2000 ≤ n) :
    ((2 ^ n : ℝ) ^ 2 / 100) < (matrixRigidity (walshHadamardF3 n) (n ^ 2 / 80) : ℝ) := by
  classical
  refine matrixRigidity_real_gt_of_forall fun L hLr => ?_
  by_contra hle
  push Not at hle
  set k : ℕ := 2 * (n / 8)
  have hk_even : Even k := ⟨n / 8, by dsimp only [k]; omega⟩
  have hk_le : 4 * k ≤ n := by dsimp only [k]; omega
  have hkn : 2 * k + 1 < n := by omega
  have hk_lo : n ≤ 5 * k := by dsimp only [k]; omega
  set g : ℕ := n - 2 * k
  set s : ℕ := 3 * g
  have hg_lo : n ≤ 2 * g := by dsimp only [g]; omega
  have hg_hi : g ≤ n := Nat.sub_le n (2 * k)
  have hgk_lo : n ^ 2 ≤ 10 * (g * k) := by nlinarith
  have _ : Nonempty (AlmanProbe n k) :=
    ⟨⟨Classical.choice (nonempty_indTuple (by omega)), fun _ => true⟩⟩
  let p : AlmanProbe n k → G n → ℂ := fun α =>
    encF3 n ((walshHadamardF3 n).mulVec (probeVecF3 α.1.1 α.2))
  let q : AlmanProbe n k → G n → ℂ := fun α =>
    encF3 n (L.mulVec (probeVecF3 α.1.1 α.2))
  have hM : (Finset.univ.image q).card ≤ 3 ^ (n ^ 2 / 80) := by
    have h1 := card_image_mulVec_le_card_pow_rank L hLr
      (fun α : AlmanProbe n k => probeVecF3 α.1.1 α.2) (encF3 n)
    simpa [ZMod.card, q] using h1
  obtain ⟨γ, hlem2⟩ := alman_lemma_few_outputs p q (fun α => cNormSq_encF3 n _) (s := s) hM
  have hsig := alman_lemma_signal hk_even hkn L hle
  have hsig_norm : ((1 : ℝ) / 2) * (19 / 20 : ℝ) ^ k <
      ‖(∑ α : AlmanProbe n k, cInner (q α) (p α)) / (Fintype.card (AlmanProbe n k) : ℂ)‖ :=
    lt_of_lt_of_le hsig (Complex.re_le_norm _)
  have hlhs_lt : (((1 : ℝ) / 2) * (19 / 20 : ℝ) ^ k) ^ (2 * s) <
      ‖(∑ α : AlmanProbe n k, cInner (q α) (p α)) / (Fintype.card (AlmanProbe n k) : ℂ)‖ ^ (2 * s) :=
    pow_lt_pow_left₀ hsig_norm (by positivity) (by dsimp only [s, g]; omega)
  have hov := alman_prop_average_overlap (by omega : 2 * k < n) γ
  have hrhs_lt : (3 ^ (n ^ 2 / 80) : ℝ) *
      ((∑ β : AlmanProbe n k, ‖cInner (p γ) (p β)‖ ^ s) / (Fintype.card (AlmanProbe n k) : ℝ)) <
      (3 ^ (n ^ 2 / 80) : ℝ) * (8 * (1 / 2 : ℝ) ^ (g * k)) :=
    mul_lt_mul_of_pos_left hov (by positivity)
  have hdecisive : (((1 : ℝ) / 2) * (19 / 20 : ℝ) ^ k) ^ (2 * s) <
      (3 ^ (n ^ 2 / 80) : ℝ) * (8 * (1 / 2 : ℝ) ^ (g * k)) := by
    have hMcast : ((3 ^ (n ^ 2 / 80) : ℕ) : ℝ) = (3 : ℝ) ^ (n ^ 2 / 80) := by norm_cast
    rw [hMcast] at hlem2
    linarith
  set r : ℕ := n ^ 2 / 80
  have hdec2 : (2 : ℝ) ^ (g * k) <
      (2 : ℝ) ^ 3 * (3 : ℝ) ^ r * (2 : ℝ) ^ (2 * s) * (20 / 19 : ℝ) ^ (2 * s * k) := by
    have h1 := hdecisive
    rw [mul_pow, ← pow_mul, one_div, inv_pow, inv_pow] at h1
    have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (g * k) := by positivity
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (2 * s) := by positivity
    have hpos3 : (0 : ℝ) < (20 / 19 : ℝ) ^ (2 * s * k) := by positivity
    have hinv : ((19 / 20 : ℝ) ^ (k * (2 * s))) = ((20 / 19 : ℝ) ^ (2 * s * k))⁻¹ := by
      rw [mul_comm k (2 * s), ← inv_pow, inv_div]
    rw [hinv] at h1
    have hmul := mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h1 hpos1) hpos2) hpos3
    have hlhs : ((2 : ℝ) ^ (2 * s))⁻¹ * ((20 / 19 : ℝ) ^ (2 * s * k))⁻¹ *
        (2 : ℝ) ^ (g * k) * (2 : ℝ) ^ (2 * s) * (20 / 19 : ℝ) ^ (2 * s * k) =
        (2 : ℝ) ^ (g * k) := by
      field_simp [hpos2.ne', hpos3.ne']
    have hrhs : (3 : ℝ) ^ r * (8 * ((2 : ℝ) ^ (g * k))⁻¹) *
        (2 : ℝ) ^ (g * k) * (2 : ℝ) ^ (2 * s) * (20 / 19 : ℝ) ^ (2 * s * k) =
        (2 : ℝ) ^ 3 * (3 : ℝ) ^ r * (2 : ℝ) ^ (2 * s) * (20 / 19 : ℝ) ^ (2 * s * k) := by
      field_simp [hpos1.ne']; ring
    linarith
  have hpow40 : ((2 : ℝ) ^ (g * k)) ^ 40 <
      ((2 : ℝ) ^ 3 * (3 : ℝ) ^ r * (2 : ℝ) ^ (2 * s) * (20 / 19 : ℝ) ^ (2 * s * k)) ^ 40 :=
    pow_lt_pow_left₀ hdec2 (by positivity) (by norm_num)
  have h3_pow : ((3 : ℝ) ^ r) ^ 40 ≤ (2 : ℝ) ^ (64 * r) := by
    have h35 : (3 : ℝ) ^ 5 ≤ (2 : ℝ) ^ 8 := by norm_num
    calc ((3 : ℝ) ^ r) ^ 40 = ((3 : ℝ) ^ 5) ^ (8 * r) := by rw [← pow_mul, ← pow_mul]; ring_nf
      _ ≤ ((2 : ℝ) ^ 8) ^ (8 * r) := pow_le_pow_left₀ (by positivity) h35 _
      _ = (2 : ℝ) ^ (64 * r) := by rw [← pow_mul]; ring_nf
  have h20_pow : ((20 / 19 : ℝ) ^ (2 * s * k)) ^ 40 ≤ (2 : ℝ) ^ (10 * s * k) := by
    have h208 : (20 / 19 : ℝ) ^ 8 ≤ 2 := by norm_num
    calc ((20 / 19 : ℝ) ^ (2 * s * k)) ^ 40
        = ((20 / 19 : ℝ) ^ 8) ^ (10 * s * k) := by rw [← pow_mul, ← pow_mul]; ring_nf
      _ ≤ (2 : ℝ) ^ (10 * s * k) := pow_le_pow_left₀ (by positivity) h208 _
  have hrhs_pow :
      ((2 : ℝ) ^ 3 * (3 : ℝ) ^ r * (2 : ℝ) ^ (2 * s) * (20 / 19 : ℝ) ^ (2 * s * k)) ^ 40 ≤
      (2 : ℝ) ^ (120 + 64 * r + 80 * s + 10 * s * k) := by
    rw [mul_pow, mul_pow, mul_pow]
    have hA : ((2 : ℝ) ^ 3) ^ 40 = (2 : ℝ) ^ 120 := by rw [← pow_mul]
    have hB : ((2 : ℝ) ^ (2 * s)) ^ 40 = (2 : ℝ) ^ (80 * s) := by rw [← pow_mul]; ring_nf
    rw [hA, hB]
    calc (2 : ℝ) ^ 120 * ((3 : ℝ) ^ r) ^ 40 * (2 : ℝ) ^ (80 * s) * ((20 / 19 : ℝ) ^ (2 * s * k)) ^ 40
        ≤ (2 : ℝ) ^ 120 * (2 : ℝ) ^ (64 * r) * (2 : ℝ) ^ (80 * s) * (2 : ℝ) ^ (10 * s * k) := by
          gcongr
      _ = (2 : ℝ) ^ (120 + 64 * r + 80 * s + 10 * s * k) := by
          simp only [pow_add]
  have hlt_pow : (2 : ℝ) ^ (40 * (g * k)) < (2 : ℝ) ^ (120 + 64 * r + 80 * s + 10 * s * k) := by
    calc (2 : ℝ) ^ (40 * (g * k)) = ((2 : ℝ) ^ (g * k)) ^ 40 := by rw [← pow_mul, mul_comm]
      _ < ((2 : ℝ) ^ 3 * (3 : ℝ) ^ r * (2 : ℝ) ^ (2 * s) * (20 / 19 : ℝ) ^ (2 * s * k)) ^ 40 := hpow40
      _ ≤ (2 : ℝ) ^ (120 + 64 * r + 80 * s + 10 * s * k) := hrhs_pow
  have hexp_ge : 120 + 64 * r + 80 * s + 10 * s * k ≤ 40 * (g * k) := by
    have hr_le : 80 * r ≤ n ^ 2 := Nat.mul_div_le (n ^ 2) 80
    have h64r : 5 * (64 * r) ≤ 4 * n ^ 2 := by omega
    have h10gk : 10 * (g * k) ≥ n ^ 2 := hgk_lo
    dsimp only [s]
    have hn2 : 1200 * n + 600 ≤ n ^ 2 := by nlinarith
    nlinarith
  have hle_pow : (2 : ℝ) ^ (120 + 64 * r + 80 * s + 10 * s * k) ≤ (2 : ℝ) ^ (40 * (g * k)) :=
    pow_le_pow_right₀ (by norm_num) hexp_ge
  linarith

end Section2AlmanTheorem1

/-!
## Section 3 — New Extension #1: Universal Odd-Prime Superlogarithmic Rigidity of `H_n` over EVERY Odd Prime Field `𝔽_p` (`p ≥ 3`)

Proves that Josh Alman's superlogarithmic rigidity extends to EVERY odd prime field `𝔽_p` (`p ≥ 3`)
without requiring `|𝔽_p×| = 2`, by combining:
1. A tuned multiplier `c* ∈ 𝔽_p×` solving `4 * c* ≡ (p - 1) / 2 (mod p)`, which pushes the Fourier
   decay base `ρ_p = max(cos² θ, sin² θ) = (1 + sin(π / (2p))) / 2 ≤ 3/4` (shrinking to `1/2` as
   `p → ∞`), and
2. The universal phase lower bound `cos φ ≥ -1`, yielding `μ_x ≥ 1 - 2 d_x` and `E_full[z] ≥ (49/50)^k`
   at `δ ≤ 1/100` for EVERY odd prime `p ≥ 3`.
-/

section Section3AllOddPrimes

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The `2^n × 2^n` Walsh–Hadamard matrix `H_n[x, y] = (-1)^{x · y}` over `𝔽_p`. -/
def walshHadamardFp (p n : ℕ) : Matrix (G n) (G n) (ZMod p) :=
  fun x y => if dotF2 x y = 0 then 1 else -1

/-- Signed element `±1 ∈ 𝔽_p` from a Boolean `b`. -/
def boolSignFp (p : ℕ) (b : Bool) : ZMod p := if b then 1 else -1

/-- Standard complex additive character `a ↦ exp(2πi a.val / p)` on `ZMod p`. -/
noncomputable def zmodPChar (p : ℕ) (a : ZMod p) : ℂ :=
  Complex.exp ((2 * Real.pi * (a.val : ℝ) / (p : ℝ) : ℝ) * Complex.I)

theorem zmodPChar_zero (p : ℕ) : zmodPChar p 0 = 1 := by
  simp [zmodPChar]

theorem zmodPChar_norm (p : ℕ) (a : ZMod p) : ‖zmodPChar p a‖ = 1 := by
  unfold zmodPChar
  exact Complex.norm_exp_ofReal_mul_I _

theorem zmodPChar_add {p : ℕ} [NeZero p] (a b : ZMod p) :
    zmodPChar p (a + b) = zmodPChar p a * zmodPChar p b := by
  unfold zmodPChar
  rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hval : ((a + b).val : ℕ) = (a.val + b.val) % p := ZMod.val_add a b
  set q : ℕ := (a.val + b.val) / p
  have hdiv : a.val + b.val = p * q + (a + b).val := by
    rw [hval]; exact (Nat.div_add_mod (a.val + b.val) p).symm
  refine ⟨-(q : ℤ), ?_⟩
  have hdivR : (a.val : ℝ) + (b.val : ℝ) = (p : ℝ) * (q : ℝ) + ((a + b).val : ℝ) := by
    exact_mod_cast hdiv
  have hreal : (2 * Real.pi * ((a + b).val : ℝ) / (p : ℝ)) =
      (2 * Real.pi * (a.val : ℝ) / (p : ℝ)) + (2 * Real.pi * (b.val : ℝ) / (p : ℝ)) +
        (-(q : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    field_simp [hp]
    nlinarith
  have hC := congrArg (fun r : ℝ => (r : ℂ) * Complex.I) hreal
  simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_neg,
    Complex.ofReal_natCast, Complex.ofReal_ofNat, Int.cast_neg, Int.cast_natCast, add_mul,
    mul_assoc] using hC

theorem zmodPChar_sum {p : ℕ} [NeZero p] {α : Type*} (S : Finset α) (f : α → ZMod p) :
    zmodPChar p (∑ a ∈ S, f a) = ∏ a ∈ S, zmodPChar p (f a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [zmodPChar_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, zmodPChar_add, ih, Finset.prod_insert ha]

theorem zmodPChar_neg {p : ℕ} [NeZero p] (a : ZMod p) :
    zmodPChar p (-a) = starRingEnd ℂ (zmodPChar p a) := by
  have h1 : zmodPChar p a * zmodPChar p (-a) = 1 := by
    rw [← zmodPChar_add, add_neg_cancel, zmodPChar_zero]
  have h2 : zmodPChar p a * starRingEnd ℂ (zmodPChar p a) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, zmodPChar_norm, one_pow, Complex.ofReal_one]
  have hne : zmodPChar p a ≠ 0 := by
    intro hz; rw [hz, zero_mul] at h1; exact zero_ne_one h1
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

theorem zmodPChar_sub {p : ℕ} [NeZero p] (a b : ZMod p) :
    zmodPChar p (a - b) = starRingEnd ℂ (zmodPChar p b) * zmodPChar p a := by
  rw [sub_eq_add_neg, zmodPChar_add, zmodPChar_neg, mul_comm]

theorem zmodPChar_add_neg_eq_two_cos {p : ℕ} [NeZero p] (a : ZMod p) :
    zmodPChar p a + zmodPChar p (-a) =
      ((2 * Real.cos (2 * Real.pi * (a.val : ℝ) / (p : ℝ)) : ℝ) : ℂ) := by
  rw [zmodPChar_neg, Complex.add_conj]
  unfold zmodPChar
  rw [Complex.exp_ofReal_mul_I_re]

theorem zmodPChar_boolSign_mul_walsh {p : ℕ} [NeZero p] (c : ZMod p) (ε : Bool) {n : ℕ} (x y : G n) :
    let θ : ℝ := 2 * Real.pi * (c.val : ℝ) / (p : ℝ)
    zmodPChar p (boolSignFp p ε * c * walshHadamardFp p n x y) =
      (Real.cos θ : ℂ) + ((Real.sin θ : ℂ) * Complex.I) * (boolSignR ε : ℂ) * (walshSign x y : ℂ) := by
  intro θ
  have hpos : zmodPChar p c = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    unfold zmodPChar
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hneg : zmodPChar p (-c) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    rw [zmodPChar_neg, hpos, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    ring
  unfold boolSignFp boolSignR walshHadamardFp walshSign
  rcases zmod2_eq_zero_or_one (dotF2 x y) with h | h <;> rw [h] <;> cases ε
  · simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, mul_one, Complex.ofReal_neg,
      Complex.ofReal_one]
    rw [hneg]; ring
  · simp only [↓reduceIte, one_mul, mul_one, Complex.ofReal_one]
    rw [hpos]
  · simp only [zmod2_one_ne_zero, ↓reduceIte, Bool.false_eq_true, mul_neg, neg_mul, neg_neg,
      one_mul, mul_one, Complex.ofReal_neg, Complex.ofReal_one]
    rw [hpos]
  · simp only [zmod2_one_ne_zero, ↓reduceIte, mul_neg, one_mul, mul_one, Complex.ofReal_neg,
      Complex.ofReal_one]
    rw [hneg]; ring

/-- **Tuned Multiplier Lemma for Every Odd Prime `p ≥ 3`:**
There exists `c : ZMod p` solving `4 * c ≡ (p - 1) / 2 (mod p)` whose Fourier weights satisfy
`cos²(2π c.val / p) ≤ 3/4` and `sin²(2π c.val / p) ≤ 3/4` (tightly `≤ (1 + sin(π / (2p))) / 2`). -/
theorem exists_tuned_multiplier_odd_prime (p : ℕ) [hp : Fact p.Prime] (hp3 : 3 ≤ p) :
    ∃ c : ZMod p,
      let θ : ℝ := 2 * Real.pi * (c.val : ℝ) / (p : ℝ)
      (Real.cos θ) ^ 2 ≤ (1 + Real.sin (Real.pi / (2 * (p : ℝ)))) / 2 ∧
      (Real.sin θ) ^ 2 ≤ (1 + Real.sin (Real.pi / (2 * (p : ℝ)))) / 2 ∧
      (Real.cos θ) ^ 2 ≤ 3 / 4 ∧
      (Real.sin θ) ^ 2 ≤ 3 / 4 := by
  have hodd : p % 2 = 1 := by
    rcases hp.out.eq_two_or_odd with h2 | hodd
    · omega
    · exact hodd
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have h4_ne : (4 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp (by simpa using h0)
    have hle : p ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
    have hp_eq3 : p = 3 := by omega
    rw [hp_eq3] at hdvd
    norm_num at hdvd
  set m : ℕ := (p - 1) / 2
  have h2m : 2 * m + 1 = p := by omega
  let c : ZMod p := (m : ZMod p) * (4 : ZMod p)⁻¹
  refine ⟨c, ?_⟩
  intro θ
  have h4c : (4 : ZMod p) * c = (m : ZMod p) := by
    dsimp only [c]; rw [← mul_assoc, mul_comm (4 : ZMod p), mul_assoc, mul_inv_cancel₀ h4_ne, mul_one]
  have h4c_val : (4 * c.val) % p = m := by
    have h1 := congrArg ZMod.val h4c
    have hL : ((4 : ZMod p) * c).val = (4 * c.val) % p := by
      rw [show (4 : ZMod p) * c = ((4 * c.val : ℕ) : ZMod p) by simp]
      exact ZMod.val_natCast (n := p) (4 * c.val)
    have hR : (m : ZMod p).val = m := ZMod.val_natCast_of_lt (by omega)
    omega
  set q : ℕ := (4 * c.val) / p
  have hdiv : 4 * c.val = p * q + m := by
    have := Nat.div_add_mod (4 * c.val) p
    rw [h4c_val] at this
    exact this.symm
  -- Express `2 * θ = q * π + (π / 2 - π / (2 * p))`
  have h2θ : 2 * θ = (q : ℝ) * Real.pi + (Real.pi / 2 - Real.pi / (2 * (p : ℝ))) := by
    dsimp only [θ]
    have hdivR : (4 : ℝ) * (c.val : ℝ) = (p : ℝ) * (q : ℝ) + (m : ℝ) := by exact_mod_cast hdiv
    have h2mR : (2 : ℝ) * (m : ℝ) + 1 = (p : ℝ) := by exact_mod_cast h2m
    field_simp [hp_pos.ne']
    nlinarith
  have habs_cos : |Real.cos (2 * θ)| = Real.sin (Real.pi / (2 * (p : ℝ))) := by
    rw [h2θ, add_comm, Real.cos_add_nat_mul_pi]
    have h1 : |(-1 : ℝ) ^ q * Real.cos (Real.pi / 2 - Real.pi / (2 * (p : ℝ)))| =
        |Real.sin (Real.pi / (2 * (p : ℝ)))| := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Real.cos_pi_div_two_sub]
    rw [h1]
    have harg0 : 0 ≤ Real.pi / (2 * (p : ℝ)) := by positivity
    have harg_le : Real.pi / (2 * (p : ℝ)) ≤ Real.pi := by
      have : (1 : ℝ) ≤ 2 * (p : ℝ) := by linarith [show (3 : ℝ) ≤ (p : ℝ) by exact_mod_cast hp3]
      exact div_le_self Real.pi_pos.le this
    exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi harg0 harg_le)
  have hsin_le_half : Real.sin (Real.pi / (2 * (p : ℝ))) ≤ 1 / 2 := by
    have hle6 : Real.pi / (2 * (p : ℝ)) ≤ Real.pi / 6 := by
      have hp3R : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
    have hmono := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos, show (0 : ℝ) < Real.pi / (2 * (p : ℝ)) by positivity])
      (by linarith [Real.pi_pos]) hle6
    rwa [Real.sin_pi_div_six] at hmono
  have hcos_sq : (Real.cos θ) ^ 2 = (1 + Real.cos (2 * θ)) / 2 := by
    have := Real.cos_two_mul θ; linarith
  have hsin_sq : (Real.sin θ) ^ 2 = (1 - Real.cos (2 * θ)) / 2 := by
    have := Real.cos_two_mul θ
    have := Real.sin_sq_add_cos_sq θ
    linarith
  have hcos_abs_le : Real.cos (2 * θ) ≤ Real.sin (Real.pi / (2 * (p : ℝ))) := by
    rw [← habs_cos]; exact le_abs_self _
  have hneg_cos_le : -Real.cos (2 * θ) ≤ Real.sin (Real.pi / (2 * (p : ℝ))) := by
    rw [← habs_cos]; exact neg_le_abs _
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Phase encoding `encFp : 𝔽_p^{G_n} → ℂ^{G_n}`. -/
noncomputable def encFp (p n : ℕ) (v : G n → ZMod p) : G n → ℂ :=
  fun x => ((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹ * zmodPChar p (v x)

theorem cNormSq_encFp (p n : ℕ) (v : G n → ZMod p) : cNormSq (encFp p n v) = 1 := by
  have hpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  simp only [cNormSq, encFp, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), zmodPChar_norm, mul_one, inv_pow,
    Real.sq_sqrt hpos.le, Finset.sum_const, Finset.card_univ, card_G, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  exact mul_inv_cancel₀ hpos.ne'

theorem cInner_encFp {p : ℕ} [NeZero p] (n : ℕ) (u v : G n → ZMod p) :
    cInner (encFp p n u) (encFp p n v) =
      (∑ x : G n, zmodPChar p (v x - u x)) / (2 ^ n : ℂ) := by
  have hpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have hsq : ((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹ =
      ((2 ^ n : ℝ) : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hpos.le,
      Complex.ofReal_inv]
  simp only [cInner, encFp, map_mul]
  have hterm : ∀ x : G n,
      starRingEnd ℂ (((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹) * starRingEnd ℂ (zmodPChar p (u x)) *
        (((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹ * zmodPChar p (v x)) =
      ((2 ^ n : ℝ) : ℂ)⁻¹ * zmodPChar p (v x - u x) := fun x => by
    rw [← Complex.ofReal_inv, Complex.conj_ofReal, Complex.ofReal_inv]
    calc (((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹ * starRingEnd ℂ (zmodPChar p (u x))) *
          (((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹ * zmodPChar p (v x))
        = ((((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹)) *
            (starRingEnd ℂ (zmodPChar p (u x)) * zmodPChar p (v x)) := by ring
      _ = ((2 ^ n : ℝ) : ℂ)⁻¹ * zmodPChar p (v x - u x) := by rw [hsq, ← zmodPChar_sub]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [div_eq_inv_mul]
  simp [Complex.ofReal_pow]

/-- Scaled probe vector `a(c, y, ε) = ∑ j, (ε_j * c) e_{y_j} ∈ 𝔽_p^{G_n}`. -/
def probeVecFp {p n k : ℕ} (c : ZMod p) (y : Fin k → G n) (ε : Fin k → Bool) : G n → ZMod p :=
  fun w => ∑ j : Fin k, if y j = w then boolSignFp p (ε j) * c else 0

theorem mulVec_probeVecFp {p n k : ℕ} (c : ZMod p) (A : Matrix (G n) (G n) (ZMod p))
    (y : Fin k → G n) (ε : Fin k → Bool) (x : G n) :
    A.mulVec (probeVecFp c y ε) x = ∑ j : Fin k, boolSignFp p (ε j) * c * A x (y j) := by
  simp only [Matrix.mulVec, dotProduct, probeVecFp, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (y j)]
  · simp [mul_comm]
  · intro w _ hne; simp [hne.symm]
  · intro hnot; exact absurd (Finset.mem_univ (y j)) hnot

/-- **Universal Odd-Prime Superlogarithmic Rigidity of Walsh–Hadamard (`H_n` over EVERY `𝔽_p`, `p ≥ 3`):**
For EVERY odd prime `p ≥ 3`, every `n ≥ 2000`, and every rank `r` satisfying `p ^ r ≤ 2 ^ (n ^ 2 / 50)`
(equivalently `r = Ω(log² N / log p)`),
`R_{H_n}^{𝔽_p}(r) > N² / 100`. -/
theorem walsh_hadamard_all_odd_primes_superlog_rigidity (p : ℕ) [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (n r : ℕ) (hn : 2000 ≤ n) (hr : p ^ r ≤ 2 ^ (n ^ 2 / 50)) :
    ((2 ^ n : ℝ) ^ 2 / 100) < (matrixRigidity (walshHadamardFp p n) r : ℝ) := by
  classical
  have _ : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨c, _, _, hcos34, hsin34⟩ := exists_tuned_multiplier_odd_prime p hp3
  set θ : ℝ := 2 * Real.pi * (c.val : ℝ) / (p : ℝ)
  refine matrixRigidity_real_gt_of_forall fun L hLr => ?_
  by_contra hle
  push Not at hle
  set k : ℕ := 2 * (n / 8)
  have hk_even : Even k := ⟨n / 8, by dsimp only [k]; omega⟩
  have hkn : 2 * k + 1 < n := by dsimp only [k]; omega
  have hkn_le : k ≤ n := by omega
  have hk_lo : n ≤ 5 * k := by dsimp only [k]; omega
  set g : ℕ := n - 2 * k
  set s : ℕ := 3 * g
  have hg_pos : 1 ≤ g := by dsimp only [g]; omega
  have hg_lo : n ≤ 2 * g := by dsimp only [g]; omega
  have hg_hi : g ≤ n := Nat.sub_le n (2 * k)
  have hgk_lo : n ^ 2 ≤ 10 * (g * k) := by nlinarith
  have _ : Nonempty (AlmanProbe n k) :=
    ⟨⟨Classical.choice (nonempty_indTuple hkn_le), fun _ => true⟩⟩
  let pvec : AlmanProbe n k → G n → ℂ := fun α =>
    encFp p n ((walshHadamardFp p n).mulVec (probeVecFp c α.1.1 α.2))
  let qvec : AlmanProbe n k → G n → ℂ := fun α =>
    encFp p n (L.mulVec (probeVecFp c α.1.1 α.2))
  -- 1. Output cardinality `|image qvec| ≤ p ^ r`
  have hM : (Finset.univ.image qvec).card ≤ p ^ r := by
    have h1 := card_image_mulVec_le_card_pow_rank L hLr
      (fun α : AlmanProbe n k => probeVecFp c α.1.1 α.2) (encFp p n)
    simpa [ZMod.card, qvec] using h1
  -- 2. Apply Alman Lemma 2
  obtain ⟨γ, hlem2⟩ := alman_lemma_few_outputs pvec qvec (fun α => cNormSq_encFp p n _) (s := s) hM
  -- 3. Universal Signal Lower Bound via `cos φ ≥ -1`: `Re(E_Ω[z]) > (1/2) * (19/20)^k`
  have hsig : ((1 : ℝ) / 2) * (19 / 20 : ℝ) ^ k <
      ((∑ α : AlmanProbe n k, cInner (qvec α) (pvec α)) /
        (Fintype.card (AlmanProbe n k) : ℂ)).re := by
    let Δ : Matrix (G n) (G n) (ZMod p) := walshHadamardFp p n - L
    have hN_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    let z : (Fin k → G n) × (Fin k → Bool) → ℂ := fun tup =>
      (∑ x : G n, zmodPChar p (Δ.mulVec (probeVecFp c tup.1 tup.2) x)) / (2 ^ n : ℂ)
    have hz_eq : ∀ α : AlmanProbe n k, cInner (qvec α) (pvec α) = z (α.1.1, α.2) := fun α => by
      dsimp only [qvec, pvec, z]
      rw [cInner_encFp]
      congr 1; refine Finset.sum_congr rfl fun x _ => ?_
      congr 1; simp only [Δ, Matrix.sub_mulVec, Pi.sub_apply]
    have hz_re_le_one : ∀ tup, (z tup).re ≤ 1 := fun tup => by
      have hnorm : ‖z tup‖ ≤ 1 := by
        dsimp only [z]
        rw [norm_div, Complex.norm_pow, Complex.norm_ofNat]
        refine (div_le_one hN_pos).mpr ?_
        calc ‖∑ x : G n, zmodPChar p (Δ.mulVec (probeVecFp c tup.1 tup.2) x)‖
            ≤ ∑ x : G n, ‖zmodPChar p (Δ.mulVec (probeVecFp c tup.1 tup.2) x)‖ := norm_sum_le _ _
          _ = (2 ^ n : ℝ) := by simp [zmodPChar_norm]
      exact (Complex.re_le_norm _).trans hnorm
    let rowNnz : G n → ℕ := fun x => (Finset.univ.filter (fun y : G n => Δ x y ≠ 0)).card
    let dx : G n → ℝ := fun x => (rowNnz x : ℝ) / (2 ^ n : ℝ)
    let μ : G n → ℝ := fun x =>
      (∑ y : G n, Real.cos (2 * Real.pi * ((c * Δ x y).val : ℝ) / (p : ℝ))) / (2 ^ n : ℝ)
    have hsum_rowNnz : ∑ x : G n, rowNnz x = matHammingDist (walshHadamardFp p n) L := by
      rw [matHammingDist_eq_nnz_sub]
      dsimp only [rowNnz, matNnz, Δ]
      simp_rw [Finset.card_filter]
      rw [← Fintype.sum_prod_type']
      refine Finset.sum_congr rfl fun idx _ => ?_
      by_cases h : (walshHadamardFp p n - L) idx.1 idx.2 ≠ 0
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h]
    have hμ_ge : ∀ x : G n, 1 - 2 * dx x ≤ μ x := fun x => by
      have hterm : ∀ y : G n,
          (if Δ x y = 0 then (1 : ℝ) else -1) ≤
            Real.cos (2 * Real.pi * ((c * Δ x y).val : ℝ) / (p : ℝ)) := fun y => by
        split_ifs with h0
        · simp [h0]
        · exact Real.neg_one_le_cos _
      have hsum_ge : ∑ y : G n, (if Δ x y = 0 then (1 : ℝ) else -1) ≤
          ∑ y : G n, Real.cos (2 * Real.pi * ((c * Δ x y).val : ℝ) / (p : ℝ)) :=
        Finset.sum_le_sum fun y _ => hterm y
      have hsum_val : ∑ y : G n, (if Δ x y = 0 then (1 : ℝ) else -1) =
          (2 ^ n : ℝ) - 2 * (rowNnz x : ℝ) := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
        have h1 := card_filter_add_card_filter_not_eq (fun y : G n => Δ x y = 0)
        rw [card_G] at h1
        have hzero : (Finset.univ.filter (fun y : G n => Δ x y = 0)).card = 2 ^ n - rowNnz x := by
          have : (Finset.univ.filter (fun y : G n => ¬ Δ x y = 0)).card = rowNnz x := rfl
          omega
        have hrow_le : rowNnz x ≤ 2 ^ n := by
          calc rowNnz x ≤ (Finset.univ : Finset (G n)).card := Finset.card_filter_le _ _
            _ = 2 ^ n := card_G n
        rw [hzero]
        change ((2 ^ n - rowNnz x : ℕ) : ℝ) * 1 + ((rowNnz x : ℕ) : ℝ) * (-1) = _
        rw [Nat.cast_sub hrow_le, Nat.cast_pow, Nat.cast_ofNat]
        ring
      dsimp only [μ, dx]
      rw [show 1 - 2 * ((rowNnz x : ℝ) / (2 ^ n : ℝ)) = ((2 ^ n : ℝ) - 2 * (rowNnz x : ℝ)) / (2 ^ n : ℝ) by
        field_simp [hN_pos.ne']]
      exact div_le_div_of_nonneg_right (hsum_val ▸ hsum_ge) hN_pos.le
    have hsingle_factor : ∀ x : G n,
        (∑ y : G n, ∑ ε : Bool, zmodPChar p (boolSignFp p ε * c * Δ x y)) =
          (((2 : ℝ) * (2 ^ n : ℝ) * μ x : ℝ) : ℂ) := fun x => by
      have hinner : ∀ y : G n,
          (∑ ε : Bool, zmodPChar p (boolSignFp p ε * c * Δ x y)) =
            ((2 * Real.cos (2 * Real.pi * ((c * Δ x y).val : ℝ) / (p : ℝ)) : ℝ) : ℂ) := fun y => by
        rw [Fintype.sum_bool]
        simp only [boolSignFp, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul]
        exact zmodPChar_add_neg_eq_two_cos (c * Δ x y)
      simp_rw [hinner, ← Complex.ofReal_sum]
      congr 1
      dsimp only [μ]
      rw [← Finset.mul_sum]
      field_simp [hN_pos.ne']
    have hfull_sum :
        (∑ tup : (Fin k → G n) × (Fin k → Bool), z tup) =
          (((((2 : ℝ) * (2 ^ n : ℝ)) ^ k / (2 ^ n : ℝ)) * ∑ x : G n, (μ x) ^ k : ℝ) : ℂ) := by
      dsimp only [z]
      rw [← Finset.sum_div, Finset.sum_comm]
      have hrow : ∀ x : G n,
          ∑ tup : (Fin k → G n) × (Fin k → Bool), zmodPChar p (Δ.mulVec (probeVecFp c tup.1 tup.2) x) =
            (((2 : ℝ) * (2 ^ n : ℝ) * μ x : ℝ) : ℂ) ^ k := fun x => by
        have hterm : ∀ tup : (Fin k → G n) × (Fin k → Bool),
            zmodPChar p (Δ.mulVec (probeVecFp c tup.1 tup.2) x) =
              ∏ j : Fin k, zmodPChar p (boolSignFp p (tup.2 j) * c * Δ x (tup.1 j)) := fun tup => by
          rw [mulVec_probeVecFp, zmodPChar_sum]
        simp_rw [hterm]
        let eProd : (Fin k → G n × Bool) ≃ ((Fin k → G n) × (Fin k → Bool)) :=
          { toFun := fun f => (fun j => (f j).1, fun j => (f j).2)
            invFun := fun tup j => (tup.1 j, tup.2 j)
            left_inv := fun _ => rfl
            right_inv := fun ⟨_, _⟩ => rfl }
        rw [← Equiv.sum_comp eProd]
        change (∑ f : Fin k → G n × Bool, ∏ j : Fin k, zmodPChar p (boolSignFp p (f j).2 * c * Δ x (f j).1)) = _
        rw [← Fintype.prod_sum (fun (_ : Fin k) (gb : G n × Bool) => zmodPChar p (boolSignFp p gb.2 * c * Δ x gb.1))]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        congr 1
        rw [Fintype.sum_prod_type]
        exact hsingle_factor x
      simp_rw [hrow]
      rw [show (2 ^ n : ℂ) = ((2 ^ n : ℝ) : ℂ) by norm_cast]
      push_cast
      rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_pow]; ring
    have hfull_card : (Fintype.card ((Fin k → G n) × (Fin k → Bool)) : ℝ) = ((2 : ℝ) * (2 ^ n : ℝ)) ^ k := by
      simp [Fintype.card_prod, Fintype.card_pi, mul_pow, mul_comm]
    have hfull_avg_ge : (49 / 50 : ℝ) ^ k ≤
        ((∑ tup : (Fin k → G n) × (Fin k → Bool), z tup) /
          (Fintype.card ((Fin k → G n) × (Fin k → Bool)) : ℂ)).re := by
      have hre : ((∑ tup : (Fin k → G n) × (Fin k → Bool), z tup) /
          (Fintype.card ((Fin k → G n) × (Fin k → Bool)) : ℂ)).re =
          (∑ x : G n, (μ x) ^ k) / (2 ^ n : ℝ) := by
        rw [hfull_sum, show (Fintype.card ((Fin k → G n) × (Fin k → Bool)) : ℂ) =
          (((Fintype.card ((Fin k → G n) × (Fin k → Bool)) : ℝ) : ℂ)) by simp,
          ← Complex.ofReal_div, Complex.ofReal_re, hfull_card]
        have hne : ((2 : ℝ) * (2 ^ n : ℝ)) ^ k ≠ 0 := by positivity
        field_simp [hne, hN_pos.ne']
      rw [hre]
      have hJ := avg_even_pow_le hk_even μ
      rw [card_G, Nat.cast_pow, Nat.cast_ofNat] at hJ
      have havg_μ : 49 / 50 ≤ (∑ x : G n, μ x) / (2 ^ n : ℝ) := by
        have hsum_dx : ∑ x : G n, dx x = (matHammingDist (walshHadamardFp p n) L : ℝ) / (2 ^ n : ℝ) := by
          dsimp only [dx]; rw [← Finset.sum_div, ← Nat.cast_sum, hsum_rowNnz]
        have hsum_lb : (2 ^ n : ℝ) - 2 * ((matHammingDist (walshHadamardFp p n) L : ℝ) / (2 ^ n : ℝ)) ≤
            ∑ x : G n, μ x := by
          have h1 : ∑ x : G n, (1 - 2 * dx x) ≤ ∑ x : G n, μ x :=
            Finset.sum_le_sum fun x _ => hμ_ge x
          have h2 : ∑ x : G n, (1 - 2 * dx x) =
              (2 ^ n : ℝ) - 2 * ((matHammingDist (walshHadamardFp p n) L : ℝ) / (2 ^ n : ℝ)) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_G, nsmul_eq_mul,
              mul_one, ← Finset.mul_sum, hsum_dx]; norm_cast
          linarith
        have hdelta : (matHammingDist (walshHadamardFp p n) L : ℝ) / ((2 ^ n : ℝ) ^ 2) ≤ 1 / 100 := by
          rw [div_le_iff₀ (pow_pos hN_pos 2)]; linarith
        have hdiv : ((2 ^ n : ℝ) - 2 * ((matHammingDist (walshHadamardFp p n) L : ℝ) / (2 ^ n : ℝ))) /
            (2 ^ n : ℝ) = 1 - 2 * ((matHammingDist (walshHadamardFp p n) L : ℝ) / ((2 ^ n : ℝ) ^ 2)) := by
          field_simp [hN_pos.ne']
        have h3 := div_le_div_of_nonneg_right hsum_lb hN_pos.le
        linarith
      calc (49 / 50 : ℝ) ^ k
          ≤ ((∑ x : G n, μ x) / (2 ^ n : ℝ)) ^ k := pow_le_pow_left₀ (by norm_num) havg_μ k
        _ ≤ (∑ x : G n, (μ x) ^ k) / (2 ^ n : ℝ) := hJ
    -- Conditioning step (identical to Alman Lemma 3)
    set tot : ℝ := (Fintype.card ((Fin k → G n) × (Fin k → Bool)) : ℝ)
    set indC : ℝ := (Fintype.card (AlmanProbe n k) : ℝ)
    have htot_pos : 0 < tot := Nat.cast_pos.mpr Fintype.card_pos
    have hind_pos : 0 < indC := by
      dsimp only [indC]; rw [Fintype.card_prod]
      exact_mod_cast Nat.mul_pos (card_indTuple_pos hkn_le) Fintype.card_pos
    have hind_le_tot : indC ≤ tot := by
      dsimp only [indC, tot]; rw [Fintype.card_prod, Fintype.card_prod]
      exact_mod_cast Nat.mul_le_mul_right _ (Fintype.card_subtype_le _)
    set η : ℝ := 1 - indC / tot
    have hη_lt : η < ((1 : ℝ) / 2) * (19 / 20 : ℝ) ^ k := by
      have hind_div : indC / tot = ∏ j : Fin k, (1 - (2 : ℝ) ^ j.val / (2 ^ n : ℝ)) := by
        dsimp only [indC, tot]
        rw [Fintype.card_prod, Fintype.card_prod, card_indTuple]
        have hcard_fn : (Fintype.card (Fin k → G n) : ℝ) = (2 ^ n : ℝ) ^ k := by simp [Fintype.card_pi]
        have hbool_pos : (0 : ℝ) < (Fintype.card (Fin k → Bool) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
        rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ hbool_pos.ne', hcard_fn, Nat.cast_prod]
        rw [show (2 ^ n : ℝ) ^ k = ∏ _j : Fin k, (2 ^ n : ℝ) by simp, ← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        have hjle : 2 ^ j.val ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (le_of_lt (lt_of_lt_of_le j.isLt hkn_le))
        rw [Nat.cast_sub hjle, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, sub_div, div_self hN_pos.ne']
      have hη_le_sum : η ≤ ∑ j : Fin k, (2 : ℝ) ^ j.val / (2 ^ n : ℝ) := by
        dsimp only [η]; rw [hind_div]
        refine one_sub_prod_one_sub_le_sum _ (fun j => by positivity) (fun j => ?_)
        rw [div_le_one hN_pos]
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) (le_of_lt (lt_of_lt_of_le j.isLt hkn_le))
      have hsum_lt : ∑ j : Fin k, (2 : ℝ) ^ j.val / (2 ^ n : ℝ) < (2 : ℝ) ^ k / (2 ^ n : ℝ) := by
        rw [← Finset.sum_div, sum_two_pow_fin]; exact div_lt_div_of_pos_right (by linarith) hN_pos
      have hpow_le : (2 : ℝ) ^ k / (2 ^ n : ℝ) ≤ ((1 : ℝ) / 2) * (1 / 2 : ℝ) ^ k := by
        have h1 : (2 : ℝ) ^ (2 * k + 1) ≤ (2 : ℝ) ^ n := by
          exact_mod_cast Nat.pow_le_pow_right (by norm_num) (le_of_lt hkn)
        rw [div_le_iff₀ hN_pos]
        calc (2 : ℝ) ^ k = ((1 : ℝ) / 2) * (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ (2 * k + 1) := by
                rw [pow_succ (2 : ℝ) (2 * k), pow_mul (2 : ℝ) 2 k]
                have h4 : (1 / 2 : ℝ) ^ k * ((2 : ℝ) ^ 2) ^ k = (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
                linarith
          _ ≤ ((1 : ℝ) / 2) * (1 / 2 : ℝ) ^ k * (2 ^ n : ℝ) := mul_le_mul_of_nonneg_left h1 (by positivity)
      have hhalf_le : ((1 : ℝ) / 2) * (1 / 2 : ℝ) ^ k ≤ ((1 : ℝ) / 2) * (19 / 20 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) k) (by norm_num)
      linarith
    let fullInd : Finset ((Fin k → G n) × (Fin k → Bool)) :=
      Finset.univ.filter (fun tup => LinearIndependent (ZMod 2) tup.1)
    have hsum_ind_eq : (∑ α : AlmanProbe n k, z (α.1.1, α.2)) = ∑ tup ∈ fullInd, z tup := by
      refine Finset.sum_bij (fun α _ => (α.1.1, α.2)) ?_ ?_ ?_ ?_
      · intro α _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, α.1.2⟩
      · intro ⟨⟨_, _⟩, _⟩ _ ⟨⟨_, _⟩, _⟩ _ h; cases h; rfl
      · intro ⟨y, ε⟩ hp; exact ⟨⟨⟨y, (Finset.mem_filter.mp hp).2⟩, ε⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    have hcard_fullInd : (fullInd.card : ℝ) = indC := by
      dsimp only [indC]
      exact_mod_cast (Finset.card_bij (s := (Finset.univ : Finset (AlmanProbe n k))) (t := fullInd)
        (fun α _ => (α.1.1, α.2))
        (fun α _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, α.1.2⟩)
        (fun ⟨⟨_, _⟩, _⟩ _ ⟨⟨_, _⟩, _⟩ _ h => by cases h; rfl)
        (fun ⟨y, ε⟩ hp => ⟨⟨⟨y, (Finset.mem_filter.mp hp).2⟩, ε⟩, Finset.mem_univ _, rfl⟩)).symm
    have hsplit_re :
        ((∑ tup : (Fin k → G n) × (Fin k → Bool), z tup) / (tot : ℂ)).re ≤
          (indC / tot) * ((∑ α : AlmanProbe n k, z (α.1.1, α.2)) / (indC : ℂ)).re + η := by
      have hsplit := (Finset.sum_filter_add_sum_filter_not
        (Finset.univ : Finset ((Fin k → G n) × (Fin k → Bool)))
        (fun tup => LinearIndependent (ZMod 2) tup.1) z).symm
      have hcompl_card : ((Finset.univ.filter (fun tup : (Fin k → G n) × (Fin k → Bool) =>
          ¬ LinearIndependent (ZMod 2) tup.1)).card : ℝ) = tot - indC := by
        have h1 := card_filter_add_card_filter_not_eq
          (fun tup : (Fin k → G n) × (Fin k → Bool) => LinearIndependent (ZMod 2) tup.1)
        have h1r : (fullInd.card : ℝ) + ((Finset.univ.filter (fun tup : (Fin k → G n) × (Fin k → Bool) =>
            ¬ LinearIndependent (ZMod 2) tup.1)).card : ℝ) = tot := by
          rw [← Nat.cast_add]; dsimp only [fullInd, tot]; exact_mod_cast h1
        linarith
      have hcompl_le : (∑ tup ∈ Finset.univ.filter (fun tup : (Fin k → G n) × (Fin k → Bool) =>
          ¬ LinearIndependent (ZMod 2) tup.1), z tup).re ≤ tot - indC := by
        rw [Complex.re_sum]
        calc ∑ tup ∈ Finset.univ.filter _, (z tup).re
            ≤ ∑ _tup ∈ Finset.univ.filter _, (1 : ℝ) := Finset.sum_le_sum fun tup _ => hz_re_le_one tup
          _ = tot - indC := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcompl_card]
      have hre_div : ∀ (w : ℂ) (d : ℝ), (w / (d : ℂ)).re = w.re / d := fun w d => by
        rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul, div_eq_inv_mul]
      rw [hre_div, hre_div, hsplit, Complex.add_re, ← hsum_ind_eq, add_div]
      have h1 : (∑ α : AlmanProbe n k, z (α.1.1, α.2)).re / tot =
          (indC / tot) * ((∑ α : AlmanProbe n k, z (α.1.1, α.2)).re / indC) := by
        field_simp [hind_pos.ne', htot_pos.ne']
      have h2 : (∑ tup ∈ Finset.univ.filter (fun tup : (Fin k → G n) × (Fin k → Bool) =>
          ¬ LinearIndependent (ZMod 2) tup.1), z tup).re / tot ≤ η := by
        dsimp only [η]
        rw [show 1 - indC / tot = (tot - indC) / tot by field_simp [htot_pos.ne']]
        exact div_le_div_of_nonneg_right hcompl_le htot_pos.le
      linarith
    have h49_ge_19 : (19 / 20 : ℝ) ^ k ≤ (49 / 50 : ℝ) ^ k :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) k
    simp_rw [hz_eq]
    have havg_eq : (Fintype.card (AlmanProbe n k) : ℂ) = (indC : ℂ) := by simp [indC]
    rw [havg_eq]
    set E_ind : ℝ := ((∑ α : AlmanProbe n k, z (α.1.1, α.2)) / (indC : ℂ)).re
    have htot_cast : (Fintype.card ((Fin k → G n) × (Fin k → Bool)) : ℂ) = (tot : ℂ) := by simp [tot]
    rw [htot_cast] at hfull_avg_ge
    have hprod_gt : ((1 : ℝ) / 2) * (19 / 20 : ℝ) ^ k < (indC / tot) * E_ind := by linarith
    have hfrac_le_one : indC / tot ≤ 1 := (div_le_one htot_pos).mpr hind_le_tot
    have hfrac_pos : 0 < indC / tot := div_pos hind_pos htot_pos
    have hE_pos : 0 < E_ind := by
      by_contra hE; push Not at hE
      have : (indC / tot) * E_ind ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hfrac_pos.le hE
      have : (0 : ℝ) < ((1 : ℝ) / 2) * (19 / 20 : ℝ) ^ k := by positivity
      linarith
    nlinarith
  -- 4. Universal Pairwise Overlap Bound `‖⟨pvec α, pvec β⟩‖ ≤ (3/4)^(k - t)`
  have hoverlap_pair : ∀ α β : AlmanProbe n k,
      ‖cInner (pvec α) (pvec β)‖ ≤
        (3 / 4 : ℝ) ^ (k - Module.finrank (ZMod 2)
          ↥(Submodule.span (ZMod 2) (Set.range α.1.1) ⊓ Submodule.span (ZMod 2) (Set.range β.1.1))) := by
    intro α β
    set t := Module.finrank (ZMod 2)
      ↥(Submodule.span (ZMod 2) (Set.range α.1.1) ⊓ Submodule.span (ZMod 2) (Set.range β.1.1))
    let coeff : AlmanProbe n k → (Fin k → ZMod 2) → ℂ := fun δ u =>
      ∏ j : Fin k, if u j = 0 then (Real.cos θ : ℂ)
        else ((Real.sin θ : ℂ) * Complex.I) * (boolSignR (δ.2 j) : ℂ)
    have hexpand : ∀ δ : AlmanProbe n k, ∀ x : G n,
        pvec δ x = ∑ u : Fin k → ZMod 2, coeff δ u * walshCol n (phiMap δ.1.1 u) x := fun δ x => by
      dsimp only [pvec, encFp, walshCol]
      rw [mulVec_probeVecFp, zmodPChar_sum]
      simp_rw [zmodPChar_boolSign_mul_walsh]
      have hprod_sum :
          (∏ j : Fin k, ((Real.cos θ : ℂ) +
            ((Real.sin θ : ℂ) * Complex.I) * (boolSignR (δ.2 j) : ℂ) * (walshSign x (δ.1.1 j) : ℂ))) =
          ∑ u : Fin k → ZMod 2,
            ∏ j : Fin k, if u j = 0 then (Real.cos θ : ℂ)
              else ((Real.sin θ : ℂ) * Complex.I) * (boolSignR (δ.2 j) : ℂ) * (walshSign x (δ.1.1 j) : ℂ) := by
        rw [← Fintype.prod_sum (fun (j : Fin k) (d : ZMod 2) =>
          if d = 0 then (Real.cos θ : ℂ)
          else ((Real.sin θ : ℂ) * Complex.I) * (boolSignR (δ.2 j) : ℂ) * (walshSign x (δ.1.1 j) : ℂ))]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
        simp
      rw [hprod_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hsplit : (∏ j : Fin k, if u j = 0 then (Real.cos θ : ℂ)
            else ((Real.sin θ : ℂ) * Complex.I) * (boolSignR (δ.2 j) : ℂ) * (walshSign x (δ.1.1 j) : ℂ)) =
          coeff δ u * (walshSign x (phiMap δ.1.1 u) : ℂ) := by
        dsimp only [coeff, phiMap, LinearMap.coe_mk, AddHom.coe_mk]
        rw [walshSign_sum_right, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        rcases zmod2_eq_zero_or_one (u j) with hu | hu <;> rw [hu]
        · simp [walshSign_zero_right]
        · simp [mul_assoc]
      rw [hsplit]; ring
    have hinner_eq : cInner (pvec α) (pvec β) =
        ∑ u : Fin k → ZMod 2, ∑ v : Fin k → ZMod 2,
          if phiMap α.1.1 u = phiMap β.1.1 v then starRingEnd ℂ (coeff α u) * coeff β v else 0 := by
      rw [show pvec α = fun x => ∑ u, coeff α u * walshCol n (phiMap α.1.1 u) x from funext (hexpand α),
        show pvec β = fun x => ∑ v, coeff β v * walshCol n (phiMap β.1.1 v) x from funext (hexpand β),
        cInner_sum_left]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [cInner_sum_right]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [cInner_smul_left, cInner_smul_right, cInner_walshCol]
      split_ifs <;> ring
    let W := Submodule.span (ZMod 2) (Set.range α.1.1) ⊓ Submodule.span (ZMod 2) (Set.range β.1.1)
    let bα : W → ℂ := fun w => ∑ u : Fin k → ZMod 2, if phiMap α.1.1 u = w.1 then coeff α u else 0
    let bβ : W → ℂ := fun w => ∑ v : Fin k → ZMod 2, if phiMap β.1.1 v = w.1 then coeff β v else 0
    have hinner_W : cInner (pvec α) (pvec β) = cInner bα bβ := by
      rw [hinner_eq]
      dsimp only [cInner, bα, bβ]
      have htermW : ∀ w : W,
          starRingEnd ℂ (∑ u : Fin k → ZMod 2, if phiMap α.1.1 u = w.1 then coeff α u else 0) *
            (∑ v : Fin k → ZMod 2, if phiMap β.1.1 v = w.1 then coeff β v else 0) =
          ∑ u : Fin k → ZMod 2, ∑ v : Fin k → ZMod 2,
            if phiMap α.1.1 u = w.1 ∧ phiMap β.1.1 v = w.1 then starRingEnd ℂ (coeff α u) * coeff β v else 0 := by
        intro w
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hu : phiMap α.1.1 u = w.1 <;> by_cases hv : phiMap β.1.1 v = w.1 <;> simp [hu, hv]
      simp_rw [htermW]
      have hswap1 :
          (∑ w : W, ∑ u : Fin k → ZMod 2, ∑ v : Fin k → ZMod 2,
            if phiMap α.1.1 u = w.1 ∧ phiMap β.1.1 v = w.1 then starRingEnd ℂ (coeff α u) * coeff β v else 0) =
          ∑ u : Fin k → ZMod 2, ∑ v : Fin k → ZMod 2, ∑ w : W,
            if phiMap α.1.1 u = w.1 ∧ phiMap β.1.1 v = w.1 then starRingEnd ℂ (coeff α u) * coeff β v else 0 := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
      rw [hswap1]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      by_cases heq : phiMap α.1.1 u = phiMap β.1.1 v
      · rw [ite_eq_left heq]
        have hw : phiMap α.1.1 u ∈ W := ⟨phiMap_mem_span α.1.1 u, heq ▸ phiMap_mem_span β.1.1 v⟩
        rw [Finset.sum_eq_single ⟨phiMap α.1.1 u, hw⟩]
        · simp [heq]
        · intro w _ hne; rw [ite_eq_right]; rintro ⟨h1, _⟩; exact hne (Subtype.ext h1.symm)
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · rw [ite_eq_right heq]
        refine (Finset.sum_eq_zero fun w _ => ?_).symm
        rw [ite_eq_right]; rintro ⟨h1, h2⟩; exact heq (h1.trans h2.symm)
    have hnorm_coeff : ∀ δ : AlmanProbe n k, ∀ u : Fin k → ZMod 2,
        ‖coeff δ u‖ ^ 2 = ∏ j : Fin k, if u j = 0 then (Real.cos θ) ^ 2 else (Real.sin θ) ^ 2 := fun δ u => by
      dsimp only [coeff]
      rw [norm_prod, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun j _ => ?_
      split_ifs
      · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
          Complex.norm_real, mul_pow]
        have hsign : |boolSignR (δ.2 j)| ^ 2 = 1 := by cases δ.2 j <;> simp [boolSignR]
        rw [Real.norm_eq_abs, Real.norm_eq_abs, hsign, mul_one, sq_abs]
    have hnormSq_le : ∀ δ : AlmanProbe n k,
        (hW : W ≤ Submodule.span (ZMod 2) (Set.range δ.1.1)) →
        cNormSq (fun w : W => ∑ u : Fin k → ZMod 2, if phiMap δ.1.1 u = w.1 then coeff δ u else 0) ≤
          (3 / 4 : ℝ) ^ (k - t) := fun δ hW => by
      let f : (W.comap (phiMap δ.1.1)) →ₗ[ZMod 2] W :=
        { toFun := fun u => ⟨phiMap δ.1.1 u.1, u.2⟩
          map_add' := fun u v => Subtype.ext (map_add (phiMap δ.1.1) u.1 v.1)
          map_smul' := fun d u => Subtype.ext (map_smul (phiMap δ.1.1) d u.1) }
      have hbij : Function.Bijective f :=
        ⟨fun u v h => Subtype.ext (phiMap_injective δ.1 (congrArg Subtype.val h)),
         fun ⟨w, hw⟩ => by
           have hmem := hW hw
           rw [Submodule.mem_span_range_iff_exists_fun] at hmem
           obtain ⟨u, hu⟩ := hmem
           exact ⟨⟨u, by simpa [phiMap, hu] using hw⟩, Subtype.ext hu⟩⟩
      let eW : (W.comap (phiMap δ.1.1)) ≃ₗ[ZMod 2] W := LinearEquiv.ofBijective f hbij
      have hval_eq : ∀ u : W.comap (phiMap δ.1.1),
          (∑ v : Fin k → ZMod 2, if phiMap δ.1.1 v = (eW u).1 then coeff δ v else 0) = coeff δ u.1 := fun u => by
        rw [Finset.sum_eq_single u.1]
        · have he : phiMap δ.1.1 u.1 = (eW u).1 := rfl
          rw [ite_eq_left he]
        · intro v _ hne; rw [ite_eq_right]; intro h; exact hne (phiMap_injective δ.1 h)
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      dsimp only [cNormSq]
      rw [← Equiv.sum_comp eW.toEquiv]
      simp_rw [show ∀ u, (eW.toEquiv u).1 = (eW u).1 from fun _ => rfl, hval_eq, hnorm_coeff δ]
      have hle_wt := bernoulli_subspace_weight_le (W.comap (phiMap δ.1.1))
        (a := (Real.cos θ) ^ 2) (b := (Real.sin θ) ^ 2) (ρ := 3 / 4)
        (sq_nonneg _) (sq_nonneg _) (Real.cos_sq_add_sin_sq θ) hcos34 hsin34
      rwa [eW.finrank_eq] at hle_wt
    have hcs := norm_cInner_sq_le bα bβ
    rw [← hinner_W] at hcs
    have hα := hnormSq_le α inf_le_left
    have hβ := hnormSq_le β inf_le_right
    have hsq : ‖cInner (pvec α) (pvec β)‖ ^ 2 ≤ ((3 / 4 : ℝ) ^ (k - t)) ^ 2 := by
      calc ‖cInner (pvec α) (pvec β)‖ ^ 2 ≤ cNormSq bα * cNormSq bβ := hcs
        _ ≤ (3 / 4 : ℝ) ^ (k - t) * (3 / 4 : ℝ) ^ (k - t) :=
            mul_le_mul hα hβ (cNormSq_nonneg _) (by positivity)
        _ = ((3 / 4 : ℝ) ^ (k - t)) ^ 2 := (sq _).symm
    nlinarith [norm_nonneg (cInner (pvec α) (pvec β)), show (0 : ℝ) ≤ (3 / 4 : ℝ) ^ (k - t) by positivity]
  -- 5. High-Moment Overlap Bound `< 8 * 2^{-(g * k)}` (same Proposition 6 assembly)
  have hov : (∑ β : AlmanProbe n k, ‖cInner (pvec γ) (pvec β)‖ ^ s) /
      (Fintype.card (AlmanProbe n k) : ℝ) < 8 * ((1 / 2 : ℝ) ^ (g * k)) := by
    let U := Submodule.span (ZMod 2) (Set.range γ.1.1)
    have hU_dim : Module.finrank (ZMod 2) U = k := by
      rw [finrank_span_eq_card γ.1.2, Fintype.card_fin]
    let interDim : IndTuple n k → ℕ := fun y =>
      Module.finrank (ZMod 2) ↥(U ⊓ Submodule.span (ZMod 2) (Set.range y.1))
    have hinter_le : ∀ y : IndTuple n k, interDim y ≤ k := fun y =>
      (Submodule.finrank_mono inf_le_left).trans_eq hU_dim
    have hcard_pos : (0 : ℝ) < (Fintype.card (IndTuple n k) : ℝ) :=
      Nat.cast_pos.mpr (card_indTuple_pos hkn_le)
    have hbool_pos : (0 : ℝ) < (Fintype.card (Fin k → Bool) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hstep1 :
        (∑ β : AlmanProbe n k, ‖cInner (pvec γ) (pvec β)‖ ^ s) / (Fintype.card (AlmanProbe n k) : ℝ) ≤
        (∑ y : IndTuple n k, (3 / 4 : ℝ) ^ (s * (k - interDim y))) / (Fintype.card (IndTuple n k) : ℝ) := by
      rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
      have hinner : ∀ y : IndTuple n k,
          ∑ ε : Fin k → Bool, ‖cInner (pvec γ) (pvec (y, ε))‖ ^ s ≤
            (Fintype.card (Fin k → Bool) : ℝ) * (3 / 4 : ℝ) ^ (s * (k - interDim y)) := fun y => by
        calc ∑ ε : Fin k → Bool, ‖cInner (pvec γ) (pvec (y, ε))‖ ^ s
            ≤ ∑ _ε : Fin k → Bool, ((3 / 4 : ℝ) ^ (k - interDim y)) ^ s :=
              Finset.sum_le_sum fun ε _ =>
                pow_le_pow_left₀ (norm_nonneg _) (hoverlap_pair γ (y, ε)) s
          _ = (Fintype.card (Fin k → Bool) : ℝ) * (3 / 4 : ℝ) ^ (s * (k - interDim y)) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← pow_mul, mul_comm (k - interDim y) s]
      have hsum : ∑ y : IndTuple n k, ∑ ε : Fin k → Bool, ‖cInner (pvec γ) (pvec (y, ε))‖ ^ s ≤
          (Fintype.card (Fin k → Bool) : ℝ) * ∑ y : IndTuple n k, (3 / 4 : ℝ) ^ (s * (k - interDim y)) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun y _ => hinner y
      calc (∑ y : IndTuple n k, ∑ ε : Fin k → Bool, ‖cInner (pvec γ) (pvec (y, ε))‖ ^ s) /
              ((Fintype.card (IndTuple n k) : ℝ) * (Fintype.card (Fin k → Bool) : ℝ))
          ≤ ((Fintype.card (Fin k → Bool) : ℝ) * ∑ y : IndTuple n k, (3 / 4 : ℝ) ^ (s * (k - interDim y))) /
              ((Fintype.card (IndTuple n k) : ℝ) * (Fintype.card (Fin k → Bool) : ℝ)) :=
            div_le_div_of_nonneg_right hsum (mul_pos hcard_pos hbool_pos).le
        _ = (∑ y : IndTuple n k, (3 / 4 : ℝ) ^ (s * (k - interDim y))) / (Fintype.card (IndTuple n k) : ℝ) := by
            field_simp [hcard_pos.ne', hbool_pos.ne']
    have hgroup :
        (∑ y : IndTuple n k, (3 / 4 : ℝ) ^ (s * (k - interDim y))) / (Fintype.card (IndTuple n k) : ℝ) ≤
        ∑ t ∈ Finset.range (k + 1), ((1 / 2 : ℝ) ^ (g * t)) * ((3 / 4 : ℝ) ^ (s * (k - t))) := by
      have hpart : ∑ y : IndTuple n k, (3 / 4 : ℝ) ^ (s * (k - interDim y)) =
          ∑ t ∈ Finset.range (k + 1),
            ((Finset.univ.filter (fun y : IndTuple n k => interDim y = t)).card : ℝ) *
              (3 / 4 : ℝ) ^ (s * (k - t)) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := interDim) (t := Finset.range (k + 1))
          (fun y _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hinter_le y)))]
        refine Finset.sum_congr rfl fun t _ => ?_
        have hconst : ∑ y ∈ Finset.univ.filter (fun y : IndTuple n k => interDim y = t),
            (3 / 4 : ℝ) ^ (s * (k - interDim y)) =
            ∑ _y ∈ Finset.univ.filter (fun y : IndTuple n k => interDim y = t),
            (3 / 4 : ℝ) ^ (s * (k - t)) :=
          Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2]
        rw [hconst, Finset.sum_const, nsmul_eq_mul]
      rw [hpart, Finset.sum_div]
      refine Finset.sum_le_sum fun t ht => ?_
      have ht_le : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have hle_ge : (Finset.univ.filter (fun y : IndTuple n k => interDim y = t)).card ≤
          (Finset.univ.filter (fun y : IndTuple n k => t ≤ interDim y)).card :=
        Finset.card_le_card fun y hy =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_eq (Finset.mem_filter.mp hy).2.symm⟩
      have htail_nat := alman_lemma_intersection_tail_nat (by omega) ht_le U hU_dim
      have htail_real : ((Finset.univ.filter (fun y : IndTuple n k => interDim y = t)).card : ℝ) /
          (Fintype.card (IndTuple n k) : ℝ) ≤ (1 / 2 : ℝ) ^ (g * t) := by
        have h1 : ((Finset.univ.filter (fun y : IndTuple n k => interDim y = t)).card : ℝ) *
            (2 : ℝ) ^ (g * t) ≤ (Fintype.card (IndTuple n k) : ℝ) := by
          exact_mod_cast (Nat.mul_le_mul_right _ hle_ge).trans htail_nat
        rw [div_le_iff₀ hcard_pos, one_div, inv_pow, mul_comm, ← div_eq_mul_inv,
          le_div_iff₀ (by positivity)]
        exact h1
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right htail_real (by positivity)
    have hterm_eq : ∀ t ∈ Finset.range (k + 1),
        ((1 / 2 : ℝ) ^ (g * t)) * ((3 / 4 : ℝ) ^ (s * (k - t))) ≤
          ((1 / 2 : ℝ) ^ (g * k)) * ((27 / 32 : ℝ) ^ (k - t)) := fun t ht => by
      have ht_le : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have hident : ((1 / 2 : ℝ) ^ (g * t)) * ((3 / 4 : ℝ) ^ (s * (k - t))) =
          ((1 / 2 : ℝ) ^ (g * k)) * ((27 / 32 : ℝ) ^ (g * (k - t))) := by
        dsimp only [s]
        have hsplit : g * k = g * t + g * (k - t) := by rw [← mul_add, Nat.add_sub_of_le ht_le]
        rw [hsplit, pow_add, mul_assoc,
          show (3 / 4 : ℝ) ^ (3 * (g * (k - t))) = (27 / 64 : ℝ) ^ (g * (k - t)) by
            rw [pow_mul]; norm_num,
          mul_assoc, ← mul_pow]
        congr 1; norm_num
      rw [hident]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_mul_of_pos_left (k - t) hg_pos)
    have hsum_rev :
        ∑ t ∈ Finset.range (k + 1), ((1 / 2 : ℝ) ^ (g * k)) * ((27 / 32 : ℝ) ^ (k - t)) =
        ((1 / 2 : ℝ) ^ (g * k)) * ∑ ℓ ∈ Finset.range (k + 1), (27 / 32 : ℝ) ^ ℓ := by
      rw [← Finset.mul_sum]; congr 1
      refine Finset.sum_bij (fun t _ => k - t) ?_ ?_ ?_ ?_
      · intro t ht; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega)
      · intro t₁ h1 t₂ h2 heq; have := Finset.mem_range.mp h1; have := Finset.mem_range.mp h2; omega
      · intro ℓ hℓ; have := Finset.mem_range.mp hℓ; exact ⟨k - ℓ, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    have hsum_le :
        ∑ t ∈ Finset.range (k + 1), ((1 / 2 : ℝ) ^ (g * t)) * ((3 / 4 : ℝ) ^ (s * (k - t))) ≤
        ((1 / 2 : ℝ) ^ (g * k)) * ∑ ℓ ∈ Finset.range (k + 1), (27 / 32 : ℝ) ^ ℓ := by
      rw [← hsum_rev]; exact Finset.sum_le_sum hterm_eq
    have hlt : ((1 / 2 : ℝ) ^ (g * k)) * ∑ ℓ ∈ Finset.range (k + 1), (27 / 32 : ℝ) ^ ℓ <
        8 * ((1 / 2 : ℝ) ^ (g * k)) := by
      rw [mul_comm]; exact mul_lt_mul_of_pos_right (sum_27_div_32_lt_eight k) (by positivity)
    exact lt_of_le_of_lt ((hstep1.trans hgroup).trans hsum_le) hlt
  -- 6. Combine and derive exact 8th-power contradiction (using `p^r ≤ 2^(n^2 / 50)` and `(20/19)^8 ≤ 2`)!
  have hsig_norm : ((1 : ℝ) / 2) * (19 / 20 : ℝ) ^ k <
      ‖(∑ α : AlmanProbe n k, cInner (qvec α) (pvec α)) / (Fintype.card (AlmanProbe n k) : ℂ)‖ :=
    lt_of_lt_of_le hsig (Complex.re_le_norm _)
  have hlhs_lt : (((1 : ℝ) / 2) * (19 / 20 : ℝ) ^ k) ^ (2 * s) <
      ‖(∑ α : AlmanProbe n k, cInner (qvec α) (pvec α)) / (Fintype.card (AlmanProbe n k) : ℂ)‖ ^ (2 * s) :=
    pow_lt_pow_left₀ hsig_norm (by positivity) (by dsimp only [s, g]; omega)
  have hpr_real : (p ^ r : ℝ) ≤ (2 : ℝ) ^ (n ^ 2 / 50) := by exact_mod_cast hr
  have hrhs_lt : ((p ^ r : ℕ) : ℝ) *
      ((∑ β : AlmanProbe n k, ‖cInner (pvec γ) (pvec β)‖ ^ s) / (Fintype.card (AlmanProbe n k) : ℝ)) <
      (2 : ℝ) ^ (n ^ 2 / 50) * (8 * (1 / 2 : ℝ) ^ (g * k)) := by
    have h1 : ((p ^ r : ℕ) : ℝ) *
        ((∑ β : AlmanProbe n k, ‖cInner (pvec γ) (pvec β)‖ ^ s) / (Fintype.card (AlmanProbe n k) : ℝ)) <
        ((p ^ r : ℕ) : ℝ) * (8 * (1 / 2 : ℝ) ^ (g * k)) :=
      mul_lt_mul_of_pos_left hov (by positivity)
    have h2 : ((p ^ r : ℕ) : ℝ) * (8 * (1 / 2 : ℝ) ^ (g * k)) ≤
        (2 : ℝ) ^ (n ^ 2 / 50) * (8 * (1 / 2 : ℝ) ^ (g * k)) := by
      have hcast : ((p ^ r : ℕ) : ℝ) = (p : ℝ) ^ r := by norm_cast
      rw [hcast]
      exact mul_le_mul_of_nonneg_right hpr_real (by positivity)
    linarith
  have hdecisive : (((1 : ℝ) / 2) * (19 / 20 : ℝ) ^ k) ^ (2 * s) <
      (2 : ℝ) ^ (n ^ 2 / 50) * (8 * (1 / 2 : ℝ) ^ (g * k)) := by linarith
  have hdec2 : (2 : ℝ) ^ (g * k) <
      (2 : ℝ) ^ 3 * (2 : ℝ) ^ (n ^ 2 / 50) * (2 : ℝ) ^ (2 * s) * (20 / 19 : ℝ) ^ (2 * s * k) := by
    have h1 := hdecisive
    rw [mul_pow, ← pow_mul, one_div, inv_pow, inv_pow] at h1
    have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (g * k) := by positivity
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (2 * s) := by positivity
    have hpos3 : (0 : ℝ) < (20 / 19 : ℝ) ^ (2 * s * k) := by positivity
    have hinv : ((19 / 20 : ℝ) ^ (k * (2 * s))) = ((20 / 19 : ℝ) ^ (2 * s * k))⁻¹ := by
      rw [mul_comm k (2 * s), ← inv_pow, inv_div]
    rw [hinv] at h1
    have hmul := mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h1 hpos1) hpos2) hpos3
    have hlhs : ((2 : ℝ) ^ (2 * s))⁻¹ * ((20 / 19 : ℝ) ^ (2 * s * k))⁻¹ *
        (2 : ℝ) ^ (g * k) * (2 : ℝ) ^ (2 * s) * (20 / 19 : ℝ) ^ (2 * s * k) =
        (2 : ℝ) ^ (g * k) := by field_simp [hpos2.ne', hpos3.ne']
    have hrhs : (2 : ℝ) ^ (n ^ 2 / 50) * (8 * ((2 : ℝ) ^ (g * k))⁻¹) *
        (2 : ℝ) ^ (g * k) * (2 : ℝ) ^ (2 * s) * (20 / 19 : ℝ) ^ (2 * s * k) =
        (2 : ℝ) ^ 3 * (2 : ℝ) ^ (n ^ 2 / 50) * (2 : ℝ) ^ (2 * s) * (20 / 19 : ℝ) ^ (2 * s * k) := by
      field_simp [hpos1.ne']; ring
    linarith
  -- Raise to the 8th power using `(20 / 19) ^ 8 ≤ 2`!
  have hpow8 : ((2 : ℝ) ^ (g * k)) ^ 8 <
      ((2 : ℝ) ^ 3 * (2 : ℝ) ^ (n ^ 2 / 50) * (2 : ℝ) ^ (2 * s) * (20 / 19 : ℝ) ^ (2 * s * k)) ^ 8 :=
    pow_lt_pow_left₀ hdec2 (by positivity) (by norm_num)
  have h20_pow : ((20 / 19 : ℝ) ^ (2 * s * k)) ^ 8 ≤ (2 : ℝ) ^ (2 * s * k) := by
    have h208 : (20 / 19 : ℝ) ^ 8 ≤ 2 := by norm_num
    calc ((20 / 19 : ℝ) ^ (2 * s * k)) ^ 8
        = ((20 / 19 : ℝ) ^ 8) ^ (2 * s * k) := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (2 : ℝ) ^ (2 * s * k) := pow_le_pow_left₀ (by positivity) h208 _
  have hrhs_pow :
      ((2 : ℝ) ^ 3 * (2 : ℝ) ^ (n ^ 2 / 50) * (2 : ℝ) ^ (2 * s) * (20 / 19 : ℝ) ^ (2 * s * k)) ^ 8 ≤
      (2 : ℝ) ^ (24 + 8 * (n ^ 2 / 50) + 16 * s + 2 * s * k) := by
    rw [mul_pow, mul_pow, mul_pow]
    have hA : ((2 : ℝ) ^ 3) ^ 8 = (2 : ℝ) ^ 24 := by rw [← pow_mul]
    have hB : ((2 : ℝ) ^ (n ^ 2 / 50)) ^ 8 = (2 : ℝ) ^ (8 * (n ^ 2 / 50)) := by rw [← pow_mul, mul_comm]
    have hC : ((2 : ℝ) ^ (2 * s)) ^ 8 = (2 : ℝ) ^ (16 * s) := by rw [← pow_mul]; ring_nf
    rw [hA, hB, hC]
    calc (2 : ℝ) ^ 24 * (2 : ℝ) ^ (8 * (n ^ 2 / 50)) * (2 : ℝ) ^ (16 * s) * ((20 / 19 : ℝ) ^ (2 * s * k)) ^ 8
        ≤ (2 : ℝ) ^ 24 * (2 : ℝ) ^ (8 * (n ^ 2 / 50)) * (2 : ℝ) ^ (16 * s) * (2 : ℝ) ^ (2 * s * k) := by gcongr
      _ = (2 : ℝ) ^ (24 + 8 * (n ^ 2 / 50) + 16 * s + 2 * s * k) := by simp only [pow_add]
  have hlt_pow : (2 : ℝ) ^ (8 * (g * k)) < (2 : ℝ) ^ (24 + 8 * (n ^ 2 / 50) + 16 * s + 2 * s * k) := by
    calc (2 : ℝ) ^ (8 * (g * k)) = ((2 : ℝ) ^ (g * k)) ^ 8 := by rw [← pow_mul, mul_comm]
      _ < _ := hpow8
      _ ≤ _ := hrhs_pow
  have hexp_ge : 24 + 8 * (n ^ 2 / 50) + 16 * s + 2 * s * k ≤ 8 * (g * k) := by
    have hdiv50 : 50 * (n ^ 2 / 50) ≤ n ^ 2 := Nat.mul_div_le (n ^ 2) 50
    dsimp only [s]
    -- `8*g*k - 6*g*k = 2*g*k`, `25 * (2*g*k) ≥ 5 * n^2`, while `25 * (8*(n^2/50)) ≤ 4 * n^2`,
    -- leaving `n^2 ≥ 25 * (24 + 48*n) = 1200*n + 600` for `n ≥ 2000`!
    have hn2 : 1200 * n + 600 ≤ n ^ 2 := by nlinarith
    nlinarith
  have hle_pow : (2 : ℝ) ^ (24 + 8 * (n ^ 2 / 50) + 16 * s + 2 * s * k) ≤ (2 : ℝ) ^ (8 * (g * k)) :=
    pow_le_pow_right₀ (by norm_num) hexp_ge
  linarith

/-- **Honest Field-Size Ceiling on Alman's `M = |F|^r` Output-Cardinality Gear:**
When the field size `p ≥ 2 ^ n = N` (e.g., cryptographic primes `p ~ N` or `ℝ/ℂ`), the condition
`p ^ r ≤ 2 ^ (n ^ 2 / 50)` forces `r ≤ n / 50 = O(log₂ N)` — collapsing back to logarithmic rank. -/
theorem alman_large_field_rank_collapse {p n r : ℕ} (hpN : 2 ^ n ≤ p)
    (hr : p ^ r ≤ 2 ^ (n ^ 2 / 50)) (hn : 0 < n) :
    r ≤ n / 50 := by
  have h1 : 2 ^ (n * r) ≤ 2 ^ (n ^ 2 / 50) := by
    calc 2 ^ (n * r) = (2 ^ n) ^ r := pow_mul 2 n r
      _ ≤ p ^ r := Nat.pow_le_pow_left hpN r
      _ ≤ 2 ^ (n ^ 2 / 50) := hr
  have h2 : n * r ≤ n ^ 2 / 50 := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h1
  have h3 : 50 * (n * r) ≤ n ^ 2 := by
    have := Nat.mul_div_le (n ^ 2) 50; omega
  have h4 : 50 * r ≤ n := by nlinarith
  omega

end Section3AllOddPrimes

/-! ## Section 4: First Explicit Superlogarithmic Constant-Fraction Rigidity Over `𝔽₂`
(Legendre–Hankel `L_p`, Circulant Binary Poly-Mul `T_p`, `secp256k1`, NIST `P-521`, & Smart `n = p`) -/

section Section4F2WeilBreakthrough

open scoped Polynomial

/-- Phase sign `(-1)^a ∈ {1, -1} ⊂ ℝ` for `a : ZMod 2`. -/
def zmod2SignR (a : ZMod 2) : ℝ :=
  if a = 0 then 1 else -1

lemma zmod2SignR_zero : zmod2SignR 0 = 1 := rfl
lemma zmod2SignR_one : zmod2SignR 1 = -1 := by simp [zmod2SignR]

lemma zmod2SignR_add (a b : ZMod 2) : zmod2SignR (a + b) = zmod2SignR a * zmod2SignR b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    norm_num [zmod2SignR, zmod2_one_ne_zero]
  decide

lemma zmod2SignR_sub (a b : ZMod 2) : zmod2SignR (a - b) = zmod2SignR a * zmod2SignR b := by
  have hsub : a - b = a + b := by
    rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide
  rw [hsub, zmod2SignR_add]

lemma zmod2SignR_sum {α : Type*} (S : Finset α) (f : α → ZMod 2) :
    zmod2SignR (∑ a ∈ S, f a) = ∏ a ∈ S, zmod2SignR (f a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [zmod2SignR_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, zmod2SignR_add, ih, Finset.prod_insert ha]

lemma zmod2SignR_sq (a : ZMod 2) : (zmod2SignR a) ^ 2 = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> norm_num [zmod2SignR, zmod2_one_ne_zero]

lemma zmod2SignR_le_one (a : ZMod 2) : zmod2SignR a ≤ 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> norm_num [zmod2SignR, zmod2_one_ne_zero]

lemma abs_zmod2SignR (a : ZMod 2) : |zmod2SignR a| = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> norm_num [zmod2SignR, zmod2_one_ne_zero]

/-- Unit-norm `𝔽₂` phase encoding `encF2(v)_x = |ι|^{-1/2} (-1)^{v_x} ∈ ℂ^ι`. -/
noncomputable def encF2 {ι : Type*} [Fintype ι] (v : ι → ZMod 2) : ι → ℂ :=
  fun x => (((Real.sqrt (Fintype.card ι : ℝ))⁻¹ : ℝ) : ℂ) * (zmod2SignR (v x) : ℂ)

lemma cNormSq_encF2 {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → ZMod 2) :
    cNormSq (encF2 v) = 1 := by
  unfold cNormSq encF2
  have hM : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hterm : ∀ x : ι, ‖(((Real.sqrt (Fintype.card ι : ℝ))⁻¹ : ℝ) : ℂ) * (zmod2SignR (v x) : ℂ)‖ ^ 2 =
      ((Fintype.card ι : ℝ))⁻¹ := fun x => by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_zmod2SignR, mul_one, sq_abs, inv_pow, Real.sq_sqrt hM.le]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hM.ne']

lemma cInner_encF2 {ι : Type*} [Fintype ι] [Nonempty ι] (u v : ι → ZMod 2) :
    cInner (encF2 u) (encF2 v) =
      (((∑ x : ι, zmod2SignR (u x + v x)) / (Fintype.card ι : ℝ) : ℝ) : ℂ) := by
  unfold cInner encF2
  have hM : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hterm : ∀ x : ι,
      starRingEnd ℂ ((((Real.sqrt (Fintype.card ι : ℝ))⁻¹ : ℝ) : ℂ) * (zmod2SignR (u x) : ℂ)) *
        ((((Real.sqrt (Fintype.card ι : ℝ))⁻¹ : ℝ) : ℂ) * (zmod2SignR (v x) : ℂ)) =
      (((Fintype.card ι : ℝ))⁻¹ * zmod2SignR (u x + v x) : ℝ) := fun x => by
    rw [map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
    have hsq : ((Real.sqrt (Fintype.card ι : ℝ))⁻¹ : ℝ) * (Real.sqrt (Fintype.card ι : ℝ))⁻¹ =
        ((Fintype.card ι : ℝ))⁻¹ := by
      rw [← sq, inv_pow, Real.sq_sqrt hM.le]
    have hsqC : (((Real.sqrt (Fintype.card ι : ℝ))⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt (Fintype.card ι : ℝ))⁻¹ : ℝ) : ℂ) = (((Fintype.card ι : ℝ))⁻¹ : ℂ) := by
      exact_mod_cast hsq
    calc (((Real.sqrt (Fintype.card ι : ℝ))⁻¹ : ℝ) : ℂ) * (zmod2SignR (u x) : ℂ) *
            ((((Real.sqrt (Fintype.card ι : ℝ))⁻¹ : ℝ) : ℂ) * (zmod2SignR (v x) : ℂ))
        = ((((Real.sqrt (Fintype.card ι : ℝ))⁻¹ : ℝ) : ℂ) *
            (((Real.sqrt (Fintype.card ι : ℝ))⁻¹ : ℝ) : ℂ)) *
            ((zmod2SignR (u x) : ℂ) * (zmod2SignR (v x) : ℂ)) := by ring
      _ = (((Fintype.card ι : ℝ))⁻¹ : ℂ) * ((zmod2SignR (u x) : ℂ) * (zmod2SignR (v x) : ℂ)) := by
          rw [hsqC]
      _ = (((Fintype.card ι : ℝ))⁻¹ * zmod2SignR (u x + v x) : ℝ) := by
          rw [zmod2SignR_add, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_inv,
            Complex.ofReal_natCast]
  simp_rw [hterm]
  rw [← Complex.ofReal_sum, ← Finset.mul_sum, div_eq_inv_mul]

/-- Binary indicator vector of a finite subset `S ⊆ κ`. -/
def subsetVec {κ : Type*} [DecidableEq κ] (S : Finset κ) : κ → ZMod 2 :=
  fun y => if y ∈ S then 1 else 0

lemma mulVec_subsetVec {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ (ZMod 2)) (S : Finset κ) (x : ι) :
    (M *ᵥ subsetVec S) x = ∑ y ∈ S, M x y := by
  simp only [Matrix.mulVec, dotProduct, subsetVec]
  have hfilt : Finset.univ.filter (fun y : κ => y ∈ S) = S := by ext y; simp
  have h1 : ∑ y : κ, M x y * (if y ∈ S then (1 : ZMod 2) else 0) =
      ∑ y : κ, if y ∈ S then M x y else 0 :=
    Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
  rw [h1, ← Finset.sum_filter, hfilt]

/-- Column-sum probe vector associated with a `k`-tuple `y : Fin k → κ`. -/
noncomputable def tupleVec {κ : Type*} [DecidableEq κ] {k : ℕ} (y : Fin k → κ) : κ → ZMod 2 :=
  ∑ j : Fin k, Pi.single (y j) (1 : ZMod 2)

lemma mulVec_tupleVec {ι κ : Type*} [Fintype κ] [DecidableEq κ] {k : ℕ}
    (M : Matrix ι κ (ZMod 2)) (y : Fin k → κ) (x : ι) :
    (M *ᵥ tupleVec y) x = ∑ j : Fin k, M x (y j) := by
  simp only [Matrix.mulVec, dotProduct, tupleVec, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (y j)]
  · simp [Pi.single_eq_same]
  · intro c _ hc; simp [Pi.single_eq_of_ne hc]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma tupleVec_eq_subsetVec_of_injective {κ : Type*} [DecidableEq κ] {k : ℕ}
    (y : Fin k ↪ κ) :
    tupleVec (fun j => y j) = subsetVec (Finset.univ.image y) := by
  funext c
  simp only [tupleVec, subsetVec, Finset.sum_apply]
  by_cases hc : c ∈ Finset.univ.image y
  · rw [ite_eq_left hc]
    obtain ⟨j₀, _, hj₀⟩ := Finset.mem_image.mp hc
    rw [Finset.sum_eq_single j₀]
    · subst hj₀; simp [Pi.single_eq_same]
    · intro j _ hne
      have : c ≠ y j := fun h => hne (y.injective (hj₀.trans h).symm)
      simp [Pi.single_eq_of_ne this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hc]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : c ≠ y j := fun h => hc (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h.symm⟩)
    simp [Pi.single_eq_of_ne this]

/-! ### 4.1 Elementary Binomial Bounds (Zero-Factorial Dyadic Arithmetic) -/

lemma choose_ge_pow_div {m k : ℕ} (hk : 0 < k) (hkm : k ≤ m) :
    ((m : ℝ) / (k : ℝ)) ^ k ≤ (m.choose k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hprod : ∏ j ∈ Finset.range k, ((m : ℝ) * ((k - j : ℕ) : ℝ)) ≤
      ∏ j ∈ Finset.range k, (((m - j : ℕ) : ℝ) * (k : ℝ)) := by
    have hpt : ∀ j ∈ Finset.range k, ((m : ℝ) * ((k - j : ℕ) : ℝ)) ≤ (((m - j : ℕ) : ℝ) * (k : ℝ)) := by
      intro j hj
      have hjlt : j < k := Finset.mem_range.mp hj
      have hnat : m * (k - j) ≤ (m - j) * k := by
        have h1 : (m - j) * k + j * k = m * k := by
          rw [← add_mul, Nat.sub_add_cancel (le_trans (le_of_lt hjlt) hkm)]
        have h2 : m * (k - j) + m * j = m * k := by
          rw [← mul_add, Nat.sub_add_cancel (le_of_lt hjlt)]
        have h3 : j * k ≤ m * j := by rw [mul_comm m j]; exact Nat.mul_le_mul_left j hkm
        omega
      simpa only [Nat.cast_mul] using (Nat.cast_le (α := ℝ).mpr hnat)
    have hnat_prod : ∏ j ∈ Finset.range k, (m * (k - j)) ≤ ∏ j ∈ Finset.range k, ((m - j) * k) :=
      Finset.prod_le_prod fun j hj => by
        have h := hpt j hj
        exact_mod_cast h
    have hcast := Nat.cast_le (α := ℝ).mpr hnat_prod
    simpa only [Nat.cast_prod, Nat.cast_mul] using hcast
  have hL : ∏ j ∈ Finset.range k, ((m : ℝ) * ((k - j : ℕ) : ℝ)) =
      (m : ℝ) ^ k * (k.factorial : ℝ) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    congr 1
    have hkk : (k.descFactorial k : ℝ) = (k.factorial : ℝ) := by
      rw [Nat.descFactorial_self]
    rw [← hkk, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  have hR : ∏ j ∈ Finset.range k, (((m - j : ℕ) : ℝ) * (k : ℝ)) =
      (k.factorial : ℝ) * (m.choose k : ℝ) * (k : ℝ) ^ k := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    congr 1
    have hd := Nat.descFactorial_eq_factorial_mul_choose m k
    rw [← Nat.cast_prod, ← Nat.descFactorial_eq_prod_range, hd, Nat.cast_mul]
  rw [hL, hR] at hprod
  rw [div_pow, div_le_iff₀ (pow_pos hk_pos k)]
  nlinarith

lemma pow_self_le_three_pow_mul_factorial (k : ℕ) :
    (k : ℝ) ^ k ≤ (3 : ℝ) ^ k * (k.factorial : ℝ) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; norm_num
      · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
        have hstep : ((k + 1 : ℕ) : ℝ) ^ k ≤ 3 * (k : ℝ) ^ k := by
          have h1 : (1 + (1 : ℝ) / (k : ℝ)) ^ k ≤ Real.exp 1 := by
            have hle : (1 : ℝ) + (1 : ℝ) / (k : ℝ) ≤ Real.exp ((1 : ℝ) / (k : ℝ)) := by
              linarith [Real.add_one_le_exp ((1 : ℝ) / (k : ℝ))]
            calc (1 + (1 : ℝ) / (k : ℝ)) ^ k
                ≤ (Real.exp ((1 : ℝ) / (k : ℝ))) ^ k := pow_le_pow_left₀ (by positivity) hle k
              _ = Real.exp ((k : ℝ) * ((1 : ℝ) / (k : ℝ))) := (Real.exp_nat_mul _ k).symm
              _ = Real.exp 1 := by field_simp [hk_pos.ne']
          have h2 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
          have hdiv : ((k + 1 : ℕ) : ℝ) / (k : ℝ) = 1 + (1 : ℝ) / (k : ℝ) := by
            push_cast; field_simp [hk_pos.ne']
          have h3 : (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ k ≤ 3 := by rw [hdiv]; linarith
          rw [div_pow, div_le_iff₀ (pow_pos hk_pos k)] at h3
          exact h3
        rw [pow_succ ((k + 1 : ℕ) : ℝ) k, Nat.factorial_succ, Nat.cast_mul, pow_succ (3 : ℝ) k]
        calc ((k + 1 : ℕ) : ℝ) ^ k * ((k + 1 : ℕ) : ℝ)
            ≤ (3 * (k : ℝ) ^ k) * ((k + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hstep (by positivity)
          _ ≤ (3 * ((3 : ℝ) ^ k * (k.factorial : ℝ))) * ((k + 1 : ℕ) : ℝ) := by
              gcongr
          _ = (3 : ℝ) ^ k * 3 * (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ)) := by ring

lemma choose_le_three_pow_div {m k : ℕ} (hk : 0 < k) :
    (m.choose k : ℝ) ≤ ((3 * (m : ℝ)) / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hdesc : (m.descFactorial k : ℝ) ≤ (m : ℝ) ^ k := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    calc ∏ j ∈ Finset.range k, ((m - j : ℕ) : ℝ)
        ≤ ∏ _j ∈ Finset.range k, (m : ℝ) := by
          gcongr with j _
          exact_mod_cast Nat.sub_le m j
      _ = (m : ℝ) ^ k := by rw [Finset.prod_const, Finset.card_range]
  have hd : (k.factorial : ℝ) * (m.choose k : ℝ) = (m.descFactorial k : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose m k).symm
  have h3 := pow_self_le_three_pow_mul_factorial k
  rw [div_pow, mul_pow, le_div_iff₀ (pow_pos hk_pos k)]
  have h1 : (k.factorial : ℝ) * ((m.choose k : ℝ) * (k : ℝ) ^ k) ≤
      (k.factorial : ℝ) * ((3 : ℝ) ^ k * (m : ℝ) ^ k) := by
    calc (k.factorial : ℝ) * ((m.choose k : ℝ) * (k : ℝ) ^ k)
        = ((k.factorial : ℝ) * (m.choose k : ℝ)) * (k : ℝ) ^ k := by ring
      _ = (m.descFactorial k : ℝ) * (k : ℝ) ^ k := by rw [hd]
      _ ≤ (m : ℝ) ^ k * ((3 : ℝ) ^ k * (k.factorial : ℝ)) :=
          mul_le_mul hdesc h3 (by positivity) (by positivity)
      _ = (k.factorial : ℝ) * ((3 : ℝ) ^ k * (m : ℝ) ^ k) := by ring
  exact le_of_mul_le_mul_left h1 hfact_pos

/-! ### 4.2 Master `𝔽₂` Weil-Overlap Rigidity Theorem & Zero-Factorial Dyadic Certificate Wrapper -/

/-- **Master `𝔽₂` Small-Overlap Matrix Rigidity Theorem (`f2_weil_overlap_rigidity_master`):**
If `A : Matrix ι κ (ZMod 2)` has uniform off-subset overlap `≤ ε` across all distinct `k`-subsets
of columns (`k` even), and the pair-collision and `s`-th moment inequalities hold, then
`matrixRigidity A r > δ * |ι| * |κ|`! -/
theorem f2_weil_overlap_rigidity_master {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] [DecidableEq κ]
    (A : Matrix ι κ (ZMod 2)) (δ ε : ℝ) (r k s : ℕ)
    (hδ0 : 0 ≤ δ) (hδhalf : δ < 1 / 2) (hε : 0 ≤ ε)
    (hk_even : Even k) (hk_pos : 0 < k) (hk_le : k ≤ Fintype.card κ) (hs_pos : 0 < s)
    (hoverlap : ∀ (S₁ S₂ : Finset κ), S₁.card = k → S₂.card = k → S₁ ≠ S₂ →
      ‖cInner (encF2 (A *ᵥ subsetVec S₁)) (encF2 (A *ᵥ subsetVec S₂))‖ ≤ ε)
    (hcond : ((k * (k - 1) : ℕ) : ℝ) < (Fintype.card κ : ℝ) * (1 - 2 * δ) ^ k)
    (hfinal : (2 : ℝ) ^ r * (1 / ((Fintype.card κ).choose k : ℝ) + ε ^ s) ≤
      ((1 / 2 : ℝ) * (1 - 2 * δ) ^ k) ^ (2 * s)) :
    δ * ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)) < (matrixRigidity A r : ℝ) := by
  classical
  have _ := hδ0
  have _ := hk_pos
  have hM_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hK_pos : (0 : ℝ) < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h1m2d_pos : 0 < 1 - 2 * δ := by linarith
  apply matrixRigidity_real_gt_of_forall
  intro L hLrank
  by_contra hdist_le
  push Not at hdist_le
  -- Probe space: `Ω := Fin k ↪ κ` (all injective `k`-tuples of column indices)
  have hdesc_pos : 0 < (Fintype.card κ).descFactorial k := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.mul_pos (Nat.factorial_pos k) (Nat.choose_pos hk_le)
  have hΩ_card : Fintype.card (Fin k ↪ κ) = (Fintype.card κ).descFactorial k := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin]
  have : Nonempty (Fin k ↪ κ) := Fintype.card_pos_iff.mp (by omega)
  let pvec : (Fin k ↪ κ) → (ι → ℂ) := fun α => encF2 (A *ᵥ tupleVec (fun j => α j))
  let qvec : (Fin k ↪ κ) → (ι → ℂ) := fun α => encF2 (L *ᵥ tupleVec (fun j => α j))
  have hqnorm : ∀ α : Fin k ↪ κ, cNormSq (qvec α) = 1 := fun α => cNormSq_encF2 _
  -- 1. Output cardinality of `qvec` is `≤ 2 ^ r`
  have hcard_range : (Finset.univ.image qvec).card ≤ 2 ^ r := by
    simpa [qvec, ZMod.card] using
      card_image_mulVec_le_card_pow_rank L hLrank (fun α : Fin k ↪ κ => tupleVec (fun j => α j)) encF2
  -- 2. Apply Alman's Lemma 2 (`alman_lemma_few_outputs`)
  obtain ⟨γ, hlem2⟩ := alman_lemma_few_outputs pvec qvec hqnorm (s := s) hcard_range
  -- 3. Signal Lower Bound via Even-Power Jensen + Conditioning on Injectivity
  have hsig : ((1 : ℝ) / 2) * (1 - 2 * δ) ^ k <
      ((∑ α : Fin k ↪ κ, cInner (qvec α) (pvec α)) / (Fintype.card (Fin k ↪ κ) : ℂ)).re := by
    let zR : (Fin k → κ) → ℝ := fun y =>
      (∑ x : ι, zmod2SignR (((A - L) *ᵥ tupleVec y) x)) / (Fintype.card ι : ℝ)
    have hz_eq : ∀ α : Fin k ↪ κ,
        (cInner (qvec α) (pvec α)).re = zR (fun j => α j) := fun α => by
      dsimp only [qvec, pvec, zR]
      rw [cInner_encF2, Complex.ofReal_re]
      congr 1; refine Finset.sum_congr rfl fun x _ => ?_
      have hdiff : (L *ᵥ tupleVec (fun j => α j)) x + (A *ᵥ tupleVec (fun j => α j)) x =
          ((A - L) *ᵥ tupleVec (fun j => α j)) x := by
        rw [Matrix.sub_mulVec, Pi.sub_apply]
        rcases zmod2_eq_zero_or_one ((L *ᵥ tupleVec (fun j => α j)) x) with h1 | h1 <;>
          rcases zmod2_eq_zero_or_one ((A *ᵥ tupleVec (fun j => α j)) x) with h2 | h2 <;>
          rw [h1, h2] <;> decide
      rw [hdiff]
    have hzR_le_one : ∀ y : Fin k → κ, zR y ≤ 1 := fun y => by
      dsimp only [zR]
      rw [div_le_one hM_pos]
      calc ∑ x : ι, zmod2SignR (((A - L) *ᵥ tupleVec y) x)
          ≤ ∑ _x : ι, (1 : ℝ) := Finset.sum_le_sum fun x _ => zmod2SignR_le_one _
        _ = (Fintype.card ι : ℝ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    -- Full average over ALL `k`-tuples `Fin k → κ` is `≥ (1 - 2δ)^k`
    let μ : ι → ℝ := fun x =>
      (∑ c : κ, zmod2SignR ((A - L) x c)) / (Fintype.card κ : ℝ)
    have hfull_eq : (∑ y : Fin k → κ, zR y) / (Fintype.card (Fin k → κ) : ℝ) =
        (∑ x : ι, (μ x) ^ k) / (Fintype.card ι : ℝ) := by
      have hcard_tup : (Fintype.card (Fin k → κ) : ℝ) = (Fintype.card κ : ℝ) ^ k := by
        simp [Fintype.card_pi]
      rw [hcard_tup]
      dsimp only [zR, μ]
      rw [← Finset.sum_div, Finset.sum_comm, div_div, mul_comm (Fintype.card ι : ℝ), ← div_div,
        Finset.sum_div]
      congr 1; refine Finset.sum_congr rfl fun x _ => ?_
      rw [div_pow]
      congr 1
      have hterm : ∀ y : Fin k → κ,
          zmod2SignR (((A - L) *ᵥ tupleVec y) x) = ∏ j : Fin k, zmod2SignR ((A - L) x (y j)) :=
        fun y => by rw [mulVec_tupleVec, zmod2SignR_sum]
      simp_rw [hterm]
      rw [← Fintype.prod_sum (fun (_j : Fin k) (c : κ) => zmod2SignR ((A - L) x c)),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have havg_μ : 1 - 2 * δ ≤ (∑ x : ι, μ x) / (Fintype.card ι : ℝ) := by
      have hrow : ∀ x : ι,
          ∑ c : κ, zmod2SignR ((A - L) x c) =
            (Fintype.card κ : ℝ) - 2 * ((Finset.univ.filter (fun c : κ => A x c ≠ L x c)).card : ℝ) := fun x => by
        have h1 : ∀ c : κ, zmod2SignR ((A - L) x c) = 1 - 2 * (if A x c ≠ L x c then (1 : ℝ) else 0) := fun c => by
          by_cases heq : A x c = L x c
          · have h0 : (A - L) x c = 0 := by simp [Matrix.sub_apply, heq]
            rw [h0, zmod2SignR_zero, ite_eq_right (not_not.mpr heq)]; ring
          · have h1' : (A - L) x c ≠ 0 := by
              intro hz; apply heq; exact sub_eq_zero.mp (by simpa [Matrix.sub_apply] using hz)
            have hval1 : (A - L) x c = 1 := by
              rcases zmod2_eq_zero_or_one ((A - L) x c) with h | h
              · exact absurd h h1'
              · exact h
            rw [hval1, zmod2SignR_one, ite_eq_left heq]; ring
        simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, mul_one, Finset.sum_boole]
      have hsum_dist : ∑ x : ι, ((Finset.univ.filter (fun c : κ => A x c ≠ L x c)).card : ℝ) =
          (matHammingDist A L : ℝ) := by
        rw [← Nat.cast_sum]
        congr 1
        unfold matHammingDist
        rw [Finset.card_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases h : A x c ≠ L x c
        · rw [ite_eq_left h, ite_eq_left h]
        · rw [ite_eq_right h, ite_eq_right h]
      dsimp only [μ]
      rw [← Finset.sum_div]
      simp_rw [hrow, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, hsum_dist]
      have hdiv : ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) - 2 * (matHammingDist A L : ℝ)) /
            (Fintype.card κ : ℝ) / (Fintype.card ι : ℝ) =
          1 - 2 * ((matHammingDist A L : ℝ) / ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ))) := by
        field_simp [hM_pos.ne', hK_pos.ne']
      rw [hdiv]
      have hfrac : (matHammingDist A L : ℝ) / ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)) ≤ δ :=
        (div_le_iff₀ (mul_pos hM_pos hK_pos)).mpr hdist_le
      linarith
    have hfull_ge : (1 - 2 * δ) ^ k ≤ (∑ y : Fin k → κ, zR y) / (Fintype.card (Fin k → κ) : ℝ) := by
      rw [hfull_eq]
      calc (1 - 2 * δ) ^ k
          ≤ ((∑ x : ι, μ x) / (Fintype.card ι : ℝ)) ^ k := pow_le_pow_left₀ h1m2d_pos.le havg_μ k
        _ ≤ (∑ x : ι, (μ x) ^ k) / (Fintype.card ι : ℝ) := avg_even_pow_le hk_even μ
    -- Condition on injectivity (`Fin k ↪ κ` vs `Fin k → κ`)
    set tot : ℝ := (Fintype.card (Fin k → κ) : ℝ)
    set injC : ℝ := (Fintype.card (Fin k ↪ κ) : ℝ)
    have htot_pos : 0 < tot := Nat.cast_pos.mpr Fintype.card_pos
    have hinj_pos : 0 < injC := by dsimp only [injC]; exact_mod_cast (by omega : 0 < Fintype.card (Fin k ↪ κ))
    have hinj_le_tot : injC ≤ tot := by
      dsimp only [injC, tot]; rw [hΩ_card]
      have hcard_fn : Fintype.card (Fin k → κ) = (Fintype.card κ) ^ k := by simp [Fintype.card_pi]
      rw [hcard_fn, Nat.descFactorial_eq_prod_range]
      exact_mod_cast (Finset.prod_le_prod fun j _ => Nat.sub_le (Fintype.card κ) j).trans_eq
        (by rw [Finset.prod_const, Finset.card_range])
    set η : ℝ := 1 - injC / tot
    have hη_lt : η < ((1 : ℝ) / 2) * (1 - 2 * δ) ^ k := by
      have hdiv : injC / tot = ∏ j : Fin k, (1 - (j.val : ℝ) / (Fintype.card κ : ℝ)) := by
        dsimp only [injC, tot]
        rw [hΩ_card, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
        have hcard_fn : (Fintype.card (Fin k → κ) : ℝ) = (Fintype.card κ : ℝ) ^ k := by
          simp [Fintype.card_pi]
        rw [hcard_fn, show (Fintype.card κ : ℝ) ^ k = ∏ _j ∈ Finset.range k, (Fintype.card κ : ℝ) by
            rw [Finset.prod_const, Finset.card_range],
          ← Finset.prod_div_distrib, ← Fin.prod_univ_eq_prod_range]
        refine Finset.prod_congr rfl fun j _ => ?_
        have hjle : j.val ≤ Fintype.card κ := le_trans (le_of_lt j.isLt) hk_le
        rw [Nat.cast_sub hjle, sub_div, div_self hK_pos.ne']
      have hη_le : η ≤ ∑ j : Fin k, (j.val : ℝ) / (Fintype.card κ : ℝ) := by
        dsimp only [η]; rw [hdiv]
        refine one_sub_prod_one_sub_le_sum _ (fun j => by positivity) (fun j => ?_)
        rw [div_le_one hK_pos]
        exact_mod_cast le_trans (le_of_lt j.isLt) hk_le
      have hsum_j : ∑ j : Fin k, (j.val : ℝ) = ((k * (k - 1) : ℕ) : ℝ) / 2 := by
        have hnat : 2 * ∑ j ∈ Finset.range k, j = k * (k - 1) := by
          rw [mul_comm, Finset.sum_range_id_mul_two]
        have hr : ∑ j : Fin k, (j.val : ℝ) = ((∑ j ∈ Finset.range k, j : ℕ) : ℝ) := by
          rw [Nat.cast_sum, Fin.sum_univ_eq_sum_range]
        rw [hr]
        have h2 : (2 : ℝ) * ((∑ j ∈ Finset.range k, j : ℕ) : ℝ) = ((k * (k - 1) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        linarith
      rw [← Finset.sum_div, hsum_j] at hη_le
      have hlt' : (((k * (k - 1) : ℕ) : ℝ) / 2) / (Fintype.card κ : ℝ) <
          ((1 : ℝ) / 2) * (1 - 2 * δ) ^ k := by
        rw [div_div, div_lt_iff₀ (by positivity)]
        linarith
      linarith
    let fullInj : Finset (Fin k → κ) := Finset.univ.filter Function.Injective
    have hsum_inj : (∑ α : Fin k ↪ κ, zR (fun j => α j)) = ∑ y ∈ fullInj, zR y := by
      refine Finset.sum_bij (fun α _ => fun j => α j) ?_ ?_ ?_ ?_
      · intro α _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, α.injective⟩
      · intro α₁ _ α₂ _ h; ext j; exact congrFun h j
      · intro y hy; exact ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    have hcard_fullInj : (fullInj.card : ℝ) = injC := by
      dsimp only [injC]
      exact_mod_cast (Finset.card_bij (s := (Finset.univ : Finset (Fin k ↪ κ))) (t := fullInj)
        (fun α _ => fun j => α j)
        (fun α _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, α.injective⟩)
        (fun α₁ _ α₂ _ h => by ext j; exact congrFun h j)
        (fun y hy => ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩)).symm
    have hcompl_card : ((Finset.univ.filter (fun y : Fin k → κ => ¬ Function.Injective y)).card : ℝ) =
        tot - injC := by
      have h1 := card_filter_add_card_filter_not_eq (fun y : Fin k → κ => Function.Injective y)
      have h1r : (fullInj.card : ℝ) +
          ((Finset.univ.filter (fun y : Fin k → κ => ¬ Function.Injective y)).card : ℝ) = tot := by
        rw [← Nat.cast_add]; dsimp only [fullInj, tot]; exact_mod_cast h1
      linarith
    have hcompl_le : ∑ y ∈ Finset.univ.filter (fun y : Fin k → κ => ¬ Function.Injective y), zR y ≤
        tot - injC := by
      calc ∑ y ∈ Finset.univ.filter _, zR y
          ≤ ∑ _y ∈ Finset.univ.filter _, (1 : ℝ) := Finset.sum_le_sum fun y _ => hzR_le_one y
        _ = tot - injC := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcompl_card]
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k → κ))
      Function.Injective zR).symm
    have havg_re :
        ((∑ α : Fin k ↪ κ, cInner (qvec α) (pvec α)) / (Fintype.card (Fin k ↪ κ) : ℂ)).re =
        (∑ α : Fin k ↪ κ, zR (fun j => α j)) / injC := by
      have hre_div : ∀ (w : ℂ) (d : ℝ), (w / (d : ℂ)).re = w.re / d := fun w d => by
        rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul, div_eq_inv_mul]
      rw [show (Fintype.card (Fin k ↪ κ) : ℂ) = (injC : ℂ) by simp [injC], hre_div, Complex.re_sum]
      congr 1; exact Finset.sum_congr rfl fun α _ => hz_eq α
    rw [havg_re]
    set E_inj : ℝ := (∑ α : Fin k ↪ κ, zR (fun j => α j)) / injC
    have hsplit_ineq : (∑ y : Fin k → κ, zR y) / tot ≤ (injC / tot) * E_inj + η := by
      rw [hsplit, add_div]
      have h1 : (∑ y ∈ fullInj, zR y) / tot = (injC / tot) * E_inj := by
        rw [← hsum_inj]; dsimp only [E_inj]; field_simp [hinj_pos.ne', htot_pos.ne']
      have h2 : (∑ y ∈ Finset.univ.filter (fun y : Fin k → κ => ¬ Function.Injective y), zR y) / tot ≤ η := by
        dsimp only [η]
        rw [show 1 - injC / tot = (tot - injC) / tot by field_simp [htot_pos.ne']]
        exact div_le_div_of_nonneg_right hcompl_le htot_pos.le
      linarith
    have hprod_gt : ((1 : ℝ) / 2) * (1 - 2 * δ) ^ k < (injC / tot) * E_inj := by linarith
    have hfrac_le_one : injC / tot ≤ 1 := (div_le_one htot_pos).mpr hinj_le_tot
    have hfrac_pos : 0 < injC / tot := div_pos hinj_pos htot_pos
    have hE_pos : 0 < E_inj := by
      by_contra hE; push Not at hE
      have : (injC / tot) * E_inj ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hfrac_pos.le hE
      have : (0 : ℝ) < ((1 : ℝ) / 2) * (1 - 2 * δ) ^ k := by positivity
      linarith
    nlinarith
  -- 4. Overlap Moment Bound: `(∑ β, ‖⟨pvec γ, pvec β⟩‖^s) / |Ω| ≤ 1 / C(K, k) + ε^s`
  have hov : (∑ β : Fin k ↪ κ, ‖cInner (pvec γ) (pvec β)‖ ^ s) / (Fintype.card (Fin k ↪ κ) : ℝ) ≤
      1 / ((Fintype.card κ).choose k : ℝ) + ε ^ s := by
    let sameSet : Finset (Fin k ↪ κ) :=
      Finset.univ.filter (fun β : Fin k ↪ κ => Finset.univ.image β = Finset.univ.image γ)
    let diffSet : Finset (Fin k ↪ κ) :=
      Finset.univ.filter (fun β : Fin k ↪ κ => Finset.univ.image β ≠ Finset.univ.image γ)
    -- `sameSet.card = k!` via bijection with `Equiv.Perm (Fin k)`
    have hsame_card : sameSet.card = k.factorial := by
      have hbij : (Finset.univ : Finset (Equiv.Perm (Fin k))).card = sameSet.card := by
        refine Finset.card_bij (fun σ _ => σ.toEmbedding.trans γ) ?_ ?_ ?_
        · intro σ _
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          ext c
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
            Equiv.coe_toEmbedding]
          exact ⟨fun ⟨j, hj⟩ => ⟨σ j, hj⟩, fun ⟨j, hj⟩ => ⟨σ.symm j, by simpa using hj⟩⟩
        · intro σ₁ _ σ₂ _ h
          exact Equiv.ext fun j => γ.injective (congrFun (congrArg DFunLike.coe h) j)
        · intro β hβ
          have himg : Finset.univ.image β = Finset.univ.image γ := (Finset.mem_filter.mp hβ).2
          have hex : ∀ j : Fin k, ∃ i : Fin k, γ i = β j := fun j => by
            have hm : β j ∈ Finset.univ.image γ := by
              rw [← himg]; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
            obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
            exact ⟨i, hi⟩
          choose f hf using hex
          have hfinj : Function.Injective f := fun j₁ j₂ h =>
            β.injective ((hf j₁).symm.trans ((congrArg γ h).trans (hf j₂)))
          let σ : Equiv.Perm (Fin k) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
          refine ⟨σ, Finset.mem_univ _, ?_⟩
          ext j; exact hf j
      rw [← hbij, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    have hnorm_le_one : ∀ β : Fin k ↪ κ, ‖cInner (pvec γ) (pvec β)‖ ≤ 1 := fun β => by
      have hcs := norm_cInner_sq_le (pvec γ) (pvec β)
      rw [cNormSq_encF2, cNormSq_encF2, mul_one] at hcs
      nlinarith [norm_nonneg (cInner (pvec γ) (pvec β))]
    have hsplit_sum := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k ↪ κ))
      (fun β : Fin k ↪ κ => Finset.univ.image β = Finset.univ.image γ)
      (fun β => ‖cInner (pvec γ) (pvec β)‖ ^ s)).symm
    have hsum_same : ∑ β ∈ sameSet, ‖cInner (pvec γ) (pvec β)‖ ^ s ≤ (k.factorial : ℝ) := by
      calc ∑ β ∈ sameSet, ‖cInner (pvec γ) (pvec β)‖ ^ s
          ≤ ∑ _β ∈ sameSet, (1 : ℝ) := Finset.sum_le_sum fun β _ => by
            have h1 := pow_le_pow_left₀ (norm_nonneg _) (hnorm_le_one β) s
            simpa using h1
        _ = (sameSet.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ = (k.factorial : ℝ) := by exact_mod_cast hsame_card
    have hsum_diff : ∑ β ∈ diffSet, ‖cInner (pvec γ) (pvec β)‖ ^ s ≤
        (Fintype.card (Fin k ↪ κ) : ℝ) * ε ^ s := by
      have hterm : ∀ β ∈ diffSet, ‖cInner (pvec γ) (pvec β)‖ ^ s ≤ ε ^ s := fun β hβ => by
        have hne : Finset.univ.image γ ≠ Finset.univ.image β := (Finset.mem_filter.mp hβ).2.symm
        have hcardγ : (Finset.univ.image γ).card = k := by
          rw [Finset.card_image_of_injective _ γ.injective, Finset.card_univ, Fintype.card_fin]
        have hcardβ : (Finset.univ.image β).card = k := by
          rw [Finset.card_image_of_injective _ β.injective, Finset.card_univ, Fintype.card_fin]
        have hle := hoverlap (Finset.univ.image γ) (Finset.univ.image β) hcardγ hcardβ hne
        have hpγ : pvec γ = encF2 (A *ᵥ subsetVec (Finset.univ.image γ)) := by
          dsimp only [pvec]; rw [tupleVec_eq_subsetVec_of_injective γ]
        have hpβ : pvec β = encF2 (A *ᵥ subsetVec (Finset.univ.image β)) := by
          dsimp only [pvec]; rw [tupleVec_eq_subsetVec_of_injective β]
        rw [hpγ, hpβ]
        exact pow_le_pow_left₀ (norm_nonneg _) hle s
      calc ∑ β ∈ diffSet, ‖cInner (pvec γ) (pvec β)‖ ^ s
          ≤ ∑ _β ∈ diffSet, ε ^ s := Finset.sum_le_sum hterm
        _ = (diffSet.card : ℝ) * ε ^ s := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Fintype.card (Fin k ↪ κ) : ℝ) * ε ^ s := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hε s)
            exact_mod_cast Finset.card_le_univ diffSet
    have hΩ_pos : (0 : ℝ) < (Fintype.card (Fin k ↪ κ) : ℝ) := by
      rw [hΩ_card]; exact Nat.cast_pos.mpr hdesc_pos
    have hratio : (k.factorial : ℝ) / (Fintype.card (Fin k ↪ κ) : ℝ) =
        1 / ((Fintype.card κ).choose k : ℝ) := by
      rw [hΩ_card, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
      have hfp : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have hcp : (0 : ℝ) < ((Fintype.card κ).choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk_le)
      field_simp [hfp.ne', hcp.ne']
    rw [hsplit_sum, add_div]
    have h1 : (∑ β ∈ sameSet, ‖cInner (pvec γ) (pvec β)‖ ^ s) / (Fintype.card (Fin k ↪ κ) : ℝ) ≤
        1 / ((Fintype.card κ).choose k : ℝ) := by
      rw [← hratio]; exact div_le_div_of_nonneg_right hsum_same hΩ_pos.le
    have h2 : (∑ β ∈ diffSet, ‖cInner (pvec γ) (pvec β)‖ ^ s) / (Fintype.card (Fin k ↪ κ) : ℝ) ≤ ε ^ s := by
      rw [div_le_iff₀ hΩ_pos, mul_comm]; exact hsum_diff
    linarith
  -- 5. Combine Lemma 2 + Signal + Overlap to contradict `hfinal`!
  have hsig_norm : ((1 : ℝ) / 2) * (1 - 2 * δ) ^ k <
      ‖(∑ α : Fin k ↪ κ, cInner (qvec α) (pvec α)) / (Fintype.card (Fin k ↪ κ) : ℂ)‖ :=
    lt_of_lt_of_le hsig (Complex.re_le_norm _)
  have hlhs_lt : (((1 : ℝ) / 2) * (1 - 2 * δ) ^ k) ^ (2 * s) <
      ‖(∑ α : Fin k ↪ κ, cInner (qvec α) (pvec α)) / (Fintype.card (Fin k ↪ κ) : ℂ)‖ ^ (2 * s) :=
    pow_lt_pow_left₀ hsig_norm (by positivity) (by omega)
  have hrhs_le : ((2 ^ r : ℕ) : ℝ) *
      ((∑ β : Fin k ↪ κ, ‖cInner (pvec γ) (pvec β)‖ ^ s) / (Fintype.card (Fin k ↪ κ) : ℝ)) ≤
      (2 : ℝ) ^ r * (1 / ((Fintype.card κ).choose k : ℝ) + ε ^ s) := by
    have hcast : ((2 ^ r : ℕ) : ℝ) = (2 : ℝ) ^ r := by norm_cast
    rw [hcast]
    exact mul_le_mul_of_nonneg_left hov (by positivity)
  linarith

/-- **Zero-Factorial Dyadic Certificate Wrapper (`f2_weil_overlap_rigidity_of_dyadic_cert`):**
Turns `f2_weil_overlap_rigidity_master` into pure `ℕ` exponent inequalities (zero factorials,
zero transcendental logs) handling both matrices (`e = 1, B_K = B`) and 3-tensors (`e = 2, B_K = 2*B - 2`). -/
theorem f2_weil_overlap_rigidity_of_dyadic_cert {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] [DecidableEq κ]
    (A : Matrix ι κ (ZMod 2)) (p : ℕ) (δ : ℝ) (D_deg e B B_K k m u v c_k_lo c_k_hi c_dk r : ℕ)
    (hp_B : 2 ^ B ≤ p) (hK_lo : 2 ^ B_K ≤ Fintype.card κ) (hK_hi : Fintype.card κ ≤ p ^ e)
    (hδ0 : 0 ≤ δ) (hδhalf : δ < 1 / 2)
    (hu_pos : 0 < u) (hdyadic : (1 : ℝ) ≤ (2 : ℝ) ^ v * (1 - 2 * δ) ^ u)
    (hk_even : Even k) (hk_pos : 0 < k) (hk_le : k ≤ Fintype.card κ)
    (hm_gt : e * k < m)
    (hc_k_lo : 2 ^ c_k_lo ≤ k) (hc_k_hi : k ≤ 2 ^ c_k_hi) (hc_k_hi_le : c_k_hi ≤ B_K)
    (hc_dk : D_deg * k ≤ 2 ^ c_dk)
    (hcond_nat : k * (k - 1) * 2 ^ ((k * v + u - 1) / u) < 2 ^ B_K)
    (htail_nat : 2 * k + 2 * m * c_dk ≤ k * c_k_lo + B * (m - e * k))
    (hrank_nat : r + 1 + 4 * m + (4 * m * k * v + u - 1) / u ≤ k * (B_K - c_k_hi))
    (hoverlap : ∀ (S₁ S₂ : Finset κ), S₁.card = k → S₂.card = k → S₁ ≠ S₂ →
      ‖cInner (encF2 (A *ᵥ subsetVec S₁)) (encF2 (A *ᵥ subsetVec S₂))‖ ≤
        ((D_deg * k : ℕ) : ℝ) / Real.sqrt p) :
    δ * ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)) < (matrixRigidity A r : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    have : 0 < p := lt_of_lt_of_le (Nat.pos_of_ne_zero (by positivity)) hp_B
    exact Nat.cast_pos.mpr this
  have h1m2d_pos : 0 < 1 - 2 * δ := by linarith
  -- General dyadic lower bound: `(1 - 2δ) ^ t ≥ (1 / 2) ^ ((t * v + u - 1) / u)` for any `t : ℕ`
  have hpow_lb : ∀ t : ℕ, ((2 : ℝ) ^ ((t * v + u - 1) / u))⁻¹ ≤ (1 - 2 * δ) ^ t := fun t => by
    set q := (t * v + u - 1) / u
    have htv_le : t * v ≤ q * u := by
      have hdiv : q * u + (t * v + u - 1) % u = t * v + u - 1 := by
        rw [mul_comm]; exact Nat.div_add_mod (t * v + u - 1) u
      have hmod : (t * v + u - 1) % u < u := Nat.mod_lt _ hu_pos
      omega
    have h1 : (1 : ℝ) ≤ ((2 : ℝ) ^ v * (1 - 2 * δ) ^ u) ^ t :=
      one_le_pow₀ hdyadic
    rw [mul_pow, ← pow_mul, ← pow_mul] at h1
    have h2 : (2 : ℝ) ^ (v * t) ≤ (2 : ℝ) ^ (q * u) :=
      pow_le_pow_right₀ (by norm_num) (by rw [mul_comm]; exact htv_le)
    have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ (q * u) * (1 - 2 * δ) ^ (u * t) := by
      calc (1 : ℝ) ≤ (2 : ℝ) ^ (v * t) * (1 - 2 * δ) ^ (u * t) := h1
        _ ≤ (2 : ℝ) ^ (q * u) * (1 - 2 * δ) ^ (u * t) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
    have h4 : (1 : ℝ) ≤ ((2 : ℝ) ^ q * (1 - 2 * δ) ^ t) ^ u := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm t u]; exact h3
    have hbase_ge : 1 ≤ (2 : ℝ) ^ q * (1 - 2 * δ) ^ t := by
      by_contra hlt; push Not at hlt
      have hlt_pow : ((2 : ℝ) ^ q * (1 - 2 * δ) ^ t) ^ u < 1 := by
        simpa using pow_lt_pow_left₀ hlt (by positivity) (Nat.ne_of_gt hu_pos)
      linarith
    rw [inv_le_iff_one_le_mul₀ (by positivity), mul_comm]
    exact hbase_ge
  -- 1. Check conditioning inequality `k*(k-1) < K * (1 - 2δ)^k`
  have hcond : ((k * (k - 1) : ℕ) : ℝ) < (Fintype.card κ : ℝ) * (1 - 2 * δ) ^ k := by
    have h1 : ((k * (k - 1) : ℕ) : ℝ) * (2 : ℝ) ^ ((k * v + u - 1) / u) < (2 : ℝ) ^ B_K := by
      exact_mod_cast hcond_nat
    have h2 : (2 : ℝ) ^ B_K ≤ (Fintype.card κ : ℝ) := by exact_mod_cast hK_lo
    have h3 : ((k * (k - 1) : ℕ) : ℝ) < (Fintype.card κ : ℝ) * ((2 : ℝ) ^ ((k * v + u - 1) / u))⁻¹ := by
      rw [← div_eq_mul_inv, lt_div_iff₀ (by positivity)]; linarith
    have h4 := mul_le_mul_of_nonneg_left (hpow_lb k) (show (0 : ℝ) ≤ (Fintype.card κ : ℝ) by positivity)
    linarith
  -- 2. Check tail inequality `ε^(2*m) ≤ 1 / C(K, k)`
  set ε : ℝ := ((D_deg * k : ℕ) : ℝ) / Real.sqrt p
  have hchoose_pos : (0 : ℝ) < ((Fintype.card κ).choose k : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hk_le)
  have htail : ε ^ (2 * m) ≤ 1 / ((Fintype.card κ).choose k : ℝ) := by
    rw [le_div_iff₀ hchoose_pos, mul_comm]
    have hch := choose_le_three_pow_div (m := Fintype.card κ) hk_pos
    have hε_pow : ε ^ (2 * m) = (((D_deg * k : ℕ) : ℝ) ^ (2 * m)) / (p : ℝ) ^ m := by
      dsimp only [ε]
      rw [div_pow, pow_mul (Real.sqrt p) 2 m, Real.sq_sqrt hp_pos.le]
    have hK_real : (Fintype.card κ : ℝ) ≤ (p : ℝ) ^ e := by exact_mod_cast hK_hi
    have h3_le : (3 : ℝ) ^ k ≤ (2 : ℝ) ^ (2 * k) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
    have hdk_le : ((D_deg * k : ℕ) : ℝ) ^ (2 * m) ≤ (2 : ℝ) ^ (2 * m * c_dk) := by
      have h1 : ((D_deg * k : ℕ) : ℝ) ≤ (2 : ℝ) ^ c_dk := by exact_mod_cast hc_dk
      calc ((D_deg * k : ℕ) : ℝ) ^ (2 * m) ≤ ((2 : ℝ) ^ c_dk) ^ (2 * m) :=
            pow_le_pow_left₀ (by positivity) h1 _
        _ = (2 : ℝ) ^ (2 * m * c_dk) := by rw [← pow_mul, mul_comm]
    have hk_lo_pow : (2 : ℝ) ^ (k * c_k_lo) ≤ (k : ℝ) ^ k := by
      have h1 : (2 : ℝ) ^ c_k_lo ≤ (k : ℝ) := by exact_mod_cast hc_k_lo
      calc (2 : ℝ) ^ (k * c_k_lo) = ((2 : ℝ) ^ c_k_lo) ^ k := by rw [← pow_mul, mul_comm]
        _ ≤ (k : ℝ) ^ k := pow_le_pow_left₀ (by positivity) h1 k
    have hp_diff : (2 : ℝ) ^ (B * (m - e * k)) ≤ (p : ℝ) ^ (m - e * k) := by
      have h1 : (2 : ℝ) ^ B ≤ (p : ℝ) := by exact_mod_cast hp_B
      calc (2 : ℝ) ^ (B * (m - e * k)) = ((2 : ℝ) ^ B) ^ (m - e * k) := by rw [← pow_mul]
        _ ≤ (p : ℝ) ^ (m - e * k) := pow_le_pow_left₀ (by positivity) h1 _
    have hp_split : (p : ℝ) ^ m = (p : ℝ) ^ (e * k) * (p : ℝ) ^ (m - e * k) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hm_gt)]
    have hnum_le : ((Fintype.card κ).choose k : ℝ) * ε ^ (2 * m) ≤
        ((3 : ℝ) ^ k * ((D_deg * k : ℕ) : ℝ) ^ (2 * m)) / ((k : ℝ) ^ k * (p : ℝ) ^ (m - e * k)) := by
      rw [hε_pow]
      calc ((Fintype.card κ).choose k : ℝ) * (((D_deg * k : ℕ) : ℝ) ^ (2 * m) / (p : ℝ) ^ m)
          ≤ ((3 * (Fintype.card κ : ℝ)) / (k : ℝ)) ^ k *
              (((D_deg * k : ℕ) : ℝ) ^ (2 * m) / (p : ℝ) ^ m) :=
            mul_le_mul_of_nonneg_right hch (by positivity)
        _ ≤ ((3 * (p : ℝ) ^ e) / (k : ℝ)) ^ k *
              (((D_deg * k : ℕ) : ℝ) ^ (2 * m) / (p : ℝ) ^ m) := by
            gcongr
        _ = ((3 : ℝ) ^ k * ((D_deg * k : ℕ) : ℝ) ^ (2 * m)) / ((k : ℝ) ^ k * (p : ℝ) ^ (m - e * k)) := by
            rw [div_pow, mul_pow, ← pow_mul, hp_split]
            have hpe_ne : (p : ℝ) ^ (e * k) ≠ 0 := by positivity
            have hk_ne : (k : ℝ) ^ k ≠ 0 := by positivity
            have hpm_ne : (p : ℝ) ^ (m - e * k) ≠ 0 := by positivity
            field_simp [hpe_ne, hk_ne, hpm_ne]
    have hquot_le : ((3 : ℝ) ^ k * ((D_deg * k : ℕ) : ℝ) ^ (2 * m)) /
        ((k : ℝ) ^ k * (p : ℝ) ^ (m - e * k)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      calc (3 : ℝ) ^ k * ((D_deg * k : ℕ) : ℝ) ^ (2 * m)
          ≤ (2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ (2 * m * c_dk) :=
            mul_le_mul h3_le hdk_le (by positivity) (by positivity)
        _ = (2 : ℝ) ^ (2 * k + 2 * m * c_dk) := (pow_add _ _ _).symm
        _ ≤ (2 : ℝ) ^ (k * c_k_lo + B * (m - e * k)) :=
            pow_le_pow_right₀ (by norm_num) htail_nat
        _ = (2 : ℝ) ^ (k * c_k_lo) * (2 : ℝ) ^ (B * (m - e * k)) := pow_add _ _ _
        _ ≤ (k : ℝ) ^ k * (p : ℝ) ^ (m - e * k) :=
            mul_le_mul hk_lo_pow hp_diff (by positivity) (by positivity)
    exact hnum_le.trans hquot_le
  -- 3. Check final inequality `2^r * (1 / C(K,k) + ε^(2*m)) ≤ ((1/2) * (1 - 2δ)^k)^(4*m)`
  have hfinal : (2 : ℝ) ^ r * (1 / ((Fintype.card κ).choose k : ℝ) + ε ^ (2 * m)) ≤
      ((1 / 2 : ℝ) * (1 - 2 * δ) ^ k) ^ (2 * (2 * m)) := by
    have hch_lb : (2 : ℝ) ^ (k * (B_K - c_k_hi)) ≤ ((Fintype.card κ).choose k : ℝ) := by
      have h1 := choose_ge_pow_div hk_pos hk_le
      have hK_div : (2 : ℝ) ^ (B_K - c_k_hi) ≤ (Fintype.card κ : ℝ) / (k : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr hk_pos)]
        calc (2 : ℝ) ^ (B_K - c_k_hi) * (k : ℝ)
            ≤ (2 : ℝ) ^ (B_K - c_k_hi) * (2 : ℝ) ^ c_k_hi :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast hc_k_hi) (by positivity)
          _ = (2 : ℝ) ^ B_K := by rw [← pow_add, Nat.sub_add_cancel hc_k_hi_le]
          _ ≤ (Fintype.card κ : ℝ) := by exact_mod_cast hK_lo
      calc (2 : ℝ) ^ (k * (B_K - c_k_hi))
          = ((2 : ℝ) ^ (B_K - c_k_hi)) ^ k := by rw [← pow_mul, mul_comm]
        _ ≤ ((Fintype.card κ : ℝ) / (k : ℝ)) ^ k := pow_le_pow_left₀ (by positivity) hK_div k
        _ ≤ ((Fintype.card κ).choose k : ℝ) := h1
    have hL : (2 : ℝ) ^ r * (1 / ((Fintype.card κ).choose k : ℝ) + ε ^ (2 * m)) ≤
        (2 : ℝ) ^ (r + 1) / (2 : ℝ) ^ (k * (B_K - c_k_hi)) := by
      have hsum : 1 / ((Fintype.card κ).choose k : ℝ) + ε ^ (2 * m) ≤
          2 / ((Fintype.card κ).choose k : ℝ) := by
        rw [show (2 : ℝ) / ((Fintype.card κ).choose k : ℝ) =
          1 / ((Fintype.card κ).choose k : ℝ) + 1 / ((Fintype.card κ).choose k : ℝ) by ring]
        linarith
      have hinv : 2 / ((Fintype.card κ).choose k : ℝ) ≤ 2 / (2 : ℝ) ^ (k * (B_K - c_k_hi)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hch_lb
      calc (2 : ℝ) ^ r * (1 / ((Fintype.card κ).choose k : ℝ) + ε ^ (2 * m))
          ≤ (2 : ℝ) ^ r * (2 / (2 : ℝ) ^ (k * (B_K - c_k_hi))) :=
            mul_le_mul_of_nonneg_left (hsum.trans hinv) (by positivity)
        _ = (2 : ℝ) ^ (r + 1) / (2 : ℝ) ^ (k * (B_K - c_k_hi)) := by rw [pow_succ, mul_div_assoc]
    have hR : ((2 : ℝ) ^ (4 * m + (4 * m * k * v + u - 1) / u))⁻¹ ≤
        ((1 / 2 : ℝ) * (1 - 2 * δ) ^ k) ^ (2 * (2 * m)) := by
      rw [mul_pow, ← pow_mul, one_div, inv_pow, pow_add, mul_inv]
      have h4mk : k * (2 * (2 * m)) = 4 * m * k := by ring
      have h4m : 2 * (2 * m) = 4 * m := by ring
      rw [h4mk, h4m]
      exact mul_le_mul_of_nonneg_left (hpow_lb (4 * m * k)) (by positivity)
    have hmid : (2 : ℝ) ^ (r + 1) / (2 : ℝ) ^ (k * (B_K - c_k_hi)) ≤
        ((2 : ℝ) ^ (4 * m + (4 * m * k * v + u - 1) / u))⁻¹ := by
      rw [div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity), ← pow_add]
      have hcomb : r + 1 + (4 * m + (4 * m * k * v + u - 1) / u) ≤ k * (B_K - c_k_hi) := by omega
      exact pow_le_pow_right₀ (by norm_num) hcomb
    exact (hL.trans hmid).trans hR
  exact f2_weil_overlap_rigidity_master A δ ε r k (2 * m) hδ0 hδhalf (by positivity)
    hk_even hk_pos hk_le (by omega) hoverlap hcond hfinal

/-- **Universal Asymptotic Superlogarithmic `𝔽₂`-Rigidity Theorem (`f2_weil_overlap_superlog_asymptotic`):**
For EVERY error fraction `δ ∈ [0, 1/2)` with dyadic certificate `(u, v)` (`2^v (1 - 2δ)^u ≥ 1`),
EVERY matrix `A : Matrix ι κ (ZMod 2)` with `|κ| = p ≥ 2^B` and off-subset overlap `≤ (D_deg * k)/√p`:
whenever `B ≥ 64`, `32 * v ≤ B * u`, and `D_deg * (2 * (B * u / (32 * v))) ≤ 2 ^ (B / 8)`,
`matrixRigidity A ((B * u / (32 * v)) * (B / 2) - 1) > δ * |ι| * |κ|`!
This establishes `r = Ω(log² p / log(1 / (1 - 2δ)))` for ALL `δ ∈ (0, 1/2)`. -/
theorem f2_weil_overlap_superlog_asymptotic {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] [DecidableEq κ]
    (A : Matrix ι κ (ZMod 2)) (p : ℕ) (δ : ℝ) (D_deg B u v : ℕ)
    (hp_B : 2 ^ B ≤ p) (hK_eq : Fintype.card κ = p)
    (hD_pos : 1 ≤ D_deg)
    (hδ0 : 0 ≤ δ) (hδhalf : δ < 1 / 2)
    (hu_pos : 0 < u) (hv_pos : 0 < v) (hdyadic : (1 : ℝ) ≤ (2 : ℝ) ^ v * (1 - 2 * δ) ^ u)
    (hB64 : 64 ≤ B) (hBu : 32 * v ≤ B * u)
    (hDk_le : D_deg * (2 * (B * u / (32 * v))) ≤ 2 ^ (B / 8))
    (hoverlap : ∀ (S₁ S₂ : Finset κ), S₁.card = 2 * (B * u / (32 * v)) →
      S₂.card = 2 * (B * u / (32 * v)) → S₁ ≠ S₂ →
      ‖cInner (encF2 (A *ᵥ subsetVec S₁)) (encF2 (A *ᵥ subsetVec S₂))‖ ≤
        ((D_deg * (2 * (B * u / (32 * v))) : ℕ) : ℝ) / Real.sqrt p) :
    δ * ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)) <
      (matrixRigidity A ((B * u / (32 * v)) * (B / 2) - 1) : ℝ) := by
  set q : ℕ := B * u / (32 * v)
  have hq_pos : 1 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  set k : ℕ := 2 * q
  set m : ℕ := 2 * k
  have hk_even : Even k := ⟨q, by omega⟩
  have hk_pos : 0 < k := by omega
  have h32vq : 32 * v * q ≤ B * u := by
    simpa only [mul_comm, q] using Nat.div_mul_le_self (B * u) (32 * v)
  have h16vk : 16 * (k * v) ≤ B * u := by
    calc 16 * (k * v) = 32 * v * q := by dsimp only [k]; ring
      _ ≤ B * u := h32vq
  have hk_le_2B8 : k ≤ 2 ^ (B / 8) :=
    (Nat.le_mul_of_pos_left k hD_pos).trans hDk_le
  have hk_le_K : k ≤ Fintype.card κ := by
    rw [hK_eq]
    calc k ≤ 2 ^ (B / 8) := hk_le_2B8
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ p := hp_B
  have hcond_nat : k * (k - 1) * 2 ^ ((k * v + u - 1) / u) < 2 ^ B := by
    have hek_le : (k * v + u - 1) / u ≤ B / 16 + 1 := by
      have hle : k * v + u - 1 < (B / 16 + 2) * u := by
        have h1 : 16 * (k * v) ≤ B * u := h16vk
        have h2 : B < 16 * (B / 16 + 1) := by omega
        have h3 : B * u < 16 * ((B / 16 + 1) * u) := by
          calc B * u < 16 * (B / 16 + 1) * u := Nat.mul_lt_mul_of_pos_right h2 hu_pos
            _ = 16 * ((B / 16 + 1) * u) := by ring
        have hkv : k * v < (B / 16 + 1) * u := by omega
        have hexp : (B / 16 + 2) * u = (B / 16 + 1) * u + u := by ring
        omega
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hu_pos).mpr hle)
    have hkk : k * (k - 1) < 2 ^ (2 * (B / 8)) := by
      have h1 : k * (k - 1) < k * k := Nat.mul_lt_mul_of_pos_left (by omega) hk_pos
      have h2 : k * k ≤ 2 ^ (B / 8) * 2 ^ (B / 8) := Nat.mul_le_mul hk_le_2B8 hk_le_2B8
      rw [← pow_add, show B / 8 + B / 8 = 2 * (B / 8) by omega] at h2
      exact lt_of_lt_of_le h1 h2
    calc k * (k - 1) * 2 ^ ((k * v + u - 1) / u)
        < 2 ^ (2 * (B / 8)) * 2 ^ ((k * v + u - 1) / u) :=
          Nat.mul_lt_mul_of_pos_right hkk (by positivity)
      _ ≤ 2 ^ (2 * (B / 8)) * 2 ^ (B / 16 + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hek_le)
      _ = 2 ^ (2 * (B / 8) + (B / 16 + 1)) := (pow_add _ _ _).symm
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) (by omega)
  have htail_nat : 2 * k + 2 * m * (B / 8) ≤ k * 0 + B * (m - 1 * k) := by
    have hmk : m - 1 * k = k := by dsimp only [m]; omega
    rw [hmk, mul_zero, zero_add]
    have h4 : 2 * m * (B / 8) = 4 * k * (B / 8) := by dsimp only [m]; ring
    rw [h4]
    have hB8 : 4 * (B / 8) + 2 ≤ B := by omega
    calc 2 * k + 4 * k * (B / 8) = (4 * (B / 8) + 2) * k := by ring
      _ ≤ B * k := Nat.mul_le_mul_right k hB8
  have hrank_nat : (q * (B / 2) - 1) + 1 + 4 * m + (4 * m * k * v + u - 1) / u ≤
      k * (B - B / 8) := by
    have hsig_le : (4 * m * k * v + u - 1) / u ≤ q * B := by
      have hnum : 4 * m * k * v ≤ q * B * u := by
        calc 4 * m * k * v = q * (16 * (k * v)) := by dsimp only [m, k]; ring
          _ ≤ q * (B * u) := Nat.mul_le_mul_left q h16vk
          _ = q * B * u := by ring
      have hlt : 4 * m * k * v + u - 1 < (q * B + 1) * u := by
        have hexp : (q * B + 1) * u = q * B * u + u := by ring
        omega
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hu_pos).mpr hlt)
    have hqB_pos : 1 ≤ q * (B / 2) := Nat.mul_pos hq_pos (by omega)
    have hsub : q * (B / 2) - 1 + 1 = q * (B / 2) := Nat.sub_add_cancel hqB_pos
    have h4m : 4 * m = 16 * q := by dsimp only [m, k]; omega
    have hB_gap : B / 2 + 16 + B ≤ 2 * (B - B / 8) := by omega
    calc (q * (B / 2) - 1) + 1 + 4 * m + (4 * m * k * v + u - 1) / u
        ≤ q * (B / 2) + 16 * q + q * B := by omega
      _ = q * (B / 2 + 16 + B) := by ring
      _ ≤ q * (2 * (B - B / 8)) := Nat.mul_le_mul_left q hB_gap
      _ = k * (B - B / 8) := by dsimp only [k]; ring
  exact f2_weil_overlap_rigidity_of_dyadic_cert A p δ D_deg 1 B B k m u v 0 (B / 8) (B / 8)
    (q * (B / 2) - 1) hp_B (by rw [hK_eq]; exact hp_B) (by rw [hK_eq, pow_one])
    hδ0 hδhalf hu_pos hdyadic hk_even hk_pos hk_le_K (by dsimp only [m]; omega)
    (by simp; omega) hk_le_2B8 (by omega) hDk_le hcond_nat htail_nat hrank_nat hoverlap

/-! ### 4.3 Universal Weil Overlap Bridge for Families of Monic Irreducible Polynomials -/

lemma prime_dvd_finset_prod_iff {R : Type*} [CommSemiring R] [IsDomain R] {α : Type*}
    {p : R} (hp : Prime p) (S : Finset α) (f : α → R) :
    p ∣ ∏ a ∈ S, f a ↔ ∃ a ∈ S, p ∣ f a := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, hp.dvd_mul, ih]
      constructor
      · rintro (h | ⟨b, hb, h⟩)
        · exact ⟨a, Finset.mem_insert_self a s, h⟩
        · exact ⟨b, Finset.mem_insert_of_mem hb, h⟩
      · rintro ⟨b, hb, h⟩
        rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact Or.inl h
        · exact Or.inr ⟨b, hb', h⟩

/-- **Universal Non-Square Lemma (`prod_monic_irreducible_not_isSquare`):**
Over ANY field `K`, the product of ANY nonempty finite set of distinct monic irreducible
polynomials is NEVER a square in `K[X]`. -/
theorem prod_monic_irreducible_not_isSquare {K : Type*} [Field K] {α : Type*} [DecidableEq α]
    (P : α → Polynomial K) (hmonic : ∀ y, (P y).Monic) (hirred : ∀ y, Irreducible (P y))
    (hinj : Function.Injective P) {S : Finset α} (hS : S.Nonempty) :
    ¬ IsSquare (∏ y ∈ S, P y) := by
  rintro ⟨g, hg⟩
  obtain ⟨y₀, hy₀⟩ := hS
  have hsplit : ∏ y ∈ S, P y = P y₀ * ∏ y ∈ S.erase y₀, P y :=
    (Finset.mul_prod_erase S P hy₀).symm
  have hprime : Prime (P y₀) := (hirred y₀).prime
  have hdvd_gg : P y₀ ∣ g * g := ⟨∏ y ∈ S.erase y₀, P y, hg.symm.trans hsplit⟩
  have hdvd_g : P y₀ ∣ g := (hprime.dvd_mul.mp hdvd_gg).elim id id
  obtain ⟨h, rfl⟩ := hdvd_g
  have hcancel : ∏ y ∈ S.erase y₀, P y = P y₀ * (h * h) := by
    have hmul : P y₀ * ∏ y ∈ S.erase y₀, P y = P y₀ * (P y₀ * (h * h)) := by
      calc P y₀ * ∏ y ∈ S.erase y₀, P y = ∏ y ∈ S, P y := hsplit.symm
        _ = (P y₀ * h) * (P y₀ * h) := hg
        _ = P y₀ * (P y₀ * (h * h)) := by ring
    exact mul_left_cancel₀ (hirred y₀).ne_zero hmul
  have hdvd_rest : P y₀ ∣ ∏ y ∈ S.erase y₀, P y := ⟨h * h, hcancel⟩
  obtain ⟨y₁, hy₁, hdvd₁⟩ := (prime_dvd_finset_prod_iff hprime (S.erase y₀) P).mp hdvd_rest
  have hassoc : Associated (P y₀) (P y₁) := by
    obtain ⟨c, hc⟩ := hdvd₁
    rcases (hirred y₁).isUnit_or_isUnit hc with h | h
    · exact absurd h (hirred y₀).not_isUnit
    · exact ⟨h.unit, hc.symm⟩
  have heq : P y₀ = P y₁ := Polynomial.eq_of_monic_of_associated (hmonic y₀) (hmonic y₁) hassoc
  exact (Finset.mem_erase.mp hy₁).1 (hinj heq).symm

/-- Binary quadratic-nonresidue matrix `M[x, y] = 1[χ₂(P_y(x)) = -1]` over `𝔽₂`. -/
noncomputable def polyLegendreMatrix (p : ℕ) [Fact p.Prime] {κ : Type*}
    (P : κ → Polynomial (ZMod p)) : Matrix (ZMod p) κ (ZMod 2) :=
  fun x y => if quadraticChar (ZMod p) ((P y).eval x) = -1 then 1 else 0

lemma zmod2SignR_polyLegendreMatrix_eq_char {p : ℕ} [Fact p.Prime] {κ : Type*}
    (P : κ → Polynomial (ZMod p)) (x : ZMod p) (y : κ) (hne : (P y).eval x ≠ 0) :
    zmod2SignR (polyLegendreMatrix p P x y) = (quadraticChar (ZMod p) ((P y).eval x) : ℝ) := by
  unfold polyLegendreMatrix
  have hsq := quadraticChar_sq_one hne
  have hcases : quadraticChar (ZMod p) ((P y).eval x) = 1 ∨
      quadraticChar (ZMod p) ((P y).eval x) = -1 := sq_eq_one_iff.mp hsq
  rcases hcases with h1 | hm1
  · rw [h1]; norm_num [zmod2SignR]
  · rw [hm1]; norm_num [zmod2SignR, zmod2_one_ne_zero]

lemma sum_subset_add_zmod2 {κ : Type*} [DecidableEq κ] (S₁ S₂ : Finset κ) (f : κ → ZMod 2) :
    (∑ y ∈ S₁, f y) + (∑ y ∈ S₂, f y) = ∑ y ∈ symmDiff S₁ S₂, f y := by
  have hd1 : Disjoint (S₁ \ S₂) (S₁ ∩ S₂) :=
    Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  have hd2 : Disjoint (S₂ \ S₁) (S₂ ∩ S₁) :=
    Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  have h1 : ∑ y ∈ S₁, f y = (∑ y ∈ S₁ \ S₂, f y) + ∑ y ∈ S₁ ∩ S₂, f y := by
    rw [← Finset.sum_union hd1, Finset.sdiff_union_inter]
  have h2 : ∑ y ∈ S₂, f y = (∑ y ∈ S₂ \ S₁, f y) + ∑ y ∈ S₂ ∩ S₁, f y := by
    rw [← Finset.sum_union hd2, Finset.sdiff_union_inter]
  have hself : ∀ a : ZMod 2, a + a = 0 := fun a => by
    rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide
  have hdisj : Disjoint (S₁ \ S₂) (S₂ \ S₁) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
  rw [h1, h2, Finset.inter_comm S₂ S₁, Finset.symmDiff_def, Finset.sum_union hdisj]
  have hrearr : (∑ y ∈ S₁ \ S₂, f y) + (∑ y ∈ S₁ ∩ S₂, f y) +
      ((∑ y ∈ S₂ \ S₁, f y) + ∑ y ∈ S₁ ∩ S₂, f y) =
      (∑ y ∈ S₁ \ S₂, f y) + (∑ y ∈ S₂ \ S₁, f y) +
        ((∑ y ∈ S₁ ∩ S₂, f y) + ∑ y ∈ S₁ ∩ S₂, f y) := by ring
  rw [hrearr, hself, add_zero]

/-- **Weil Overlap Bound for Root-Free Monic Irreducible Families (`polyLegendreMatrix_overlap_le_of_no_roots`):**
For ANY odd prime `p ≥ 3` and ANY injective family `P : κ → 𝔽_p[X]` of degree-`d` monic irreducible
polynomials with NO roots in `𝔽_p`, every two distinct `k`-subsets `S₁ ≠ S₂` satisfy
`‖⟨encF2(A *ᵥ 1_{S₁}), encF2(A *ᵥ 1_{S₂})⟩‖ ≤ (2 * d * k) / √p`. -/
theorem polyLegendreMatrix_overlap_le_of_no_roots {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (P : κ → Polynomial (ZMod p)) (d : ℕ)
    (hmonic : ∀ y, (P y).Monic) (hdeg : ∀ y, (P y).natDegree = d)
    (hirred : ∀ y, Irreducible (P y)) (hinj : Function.Injective P)
    (hno_roots : ∀ y x, (P y).eval x ≠ 0)
    {k : ℕ} {S₁ S₂ : Finset κ} (hS₁ : S₁.card = k) (hS₂ : S₂.card = k) (hne : S₁ ≠ S₂) :
    ‖cInner (encF2 (polyLegendreMatrix p P *ᵥ subsetVec S₁))
            (encF2 (polyLegendreMatrix p P *ᵥ subsetVec S₂))‖ ≤
      ((2 * d * k : ℕ) : ℝ) / Real.sqrt p := by
  set T : Finset κ := symmDiff S₁ S₂
  have hT_ne : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    exact hne (symmDiff_eq_bot.mp h)
  have hT_card : T.card ≤ 2 * k := by
    dsimp only [T]
    rw [Finset.symmDiff_def]
    calc ((S₁ \ S₂) ∪ (S₂ \ S₁)).card
        ≤ (S₁ \ S₂).card + (S₂ \ S₁).card := Finset.card_union_le _ _
      _ ≤ S₁.card + S₂.card :=
          Nat.add_le_add (Finset.card_le_card Finset.sdiff_subset)
            (Finset.card_le_card Finset.sdiff_subset)
      _ = 2 * k := by omega
  set f : Polynomial (ZMod p) := ∏ y ∈ T, P y
  have hf_monic : f.Monic := Polynomial.monic_prod_of_monic T P (fun y _ => hmonic y)
  have hf_nsq : ¬ IsSquare f := prod_monic_irreducible_not_isSquare P hmonic hirred hinj hT_ne
  have hf_deg : f.natDegree = T.card * d := by
    rw [Polynomial.natDegree_prod_of_monic T P (fun y _ => hmonic y)]
    simp_rw [hdeg, Finset.sum_const, smul_eq_mul]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hinner : cInner (encF2 (polyLegendreMatrix p P *ᵥ subsetVec S₁))
      (encF2 (polyLegendreMatrix p P *ᵥ subsetVec S₂)) =
      (∑ x : ZMod p, (quadraticChar (ZMod p) (f.eval x) : ℂ)) / (p : ℂ) := by
    rw [cInner_encF2, ZMod.card, Complex.ofReal_div, Complex.ofReal_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mulVec_subsetVec, mulVec_subsetVec, sum_subset_add_zmod2, zmod2SignR_sum]
    have hprod : ∏ y ∈ T, zmod2SignR (polyLegendreMatrix p P x y) =
        (quadraticChar (ZMod p) (f.eval x) : ℝ) := by
      have h1 : ∏ y ∈ T, zmod2SignR (polyLegendreMatrix p P x y) =
          ∏ y ∈ T, (quadraticChar (ZMod p) ((P y).eval x) : ℝ) :=
        Finset.prod_congr rfl fun y _ => zmod2SignR_polyLegendreMatrix_eq_char P x y (hno_roots y x)
      rw [h1, Polynomial.eval_prod, map_prod, Int.cast_prod]
    rw [hprod]
    norm_cast
  rw [hinner, norm_div, Complex.norm_natCast]
  have hweil := RhoFloor.WeilCharSumEngine.norm_sum_quadraticChar_eval_le hp3 hf_monic hf_nsq
  have hdeg_le : ((f.natDegree - 1 : ℕ) : ℝ) ≤ ((2 * d * k : ℕ) : ℝ) := by
    have : f.natDegree - 1 ≤ 2 * d * k := by
      rw [hf_deg]
      calc T.card * d - 1 ≤ T.card * d := Nat.sub_le _ _
        _ ≤ 2 * k * d := Nat.mul_le_mul_right d hT_card
        _ = 2 * d * k := by ring
    exact_mod_cast this
  calc ‖∑ x : ZMod p, (quadraticChar (ZMod p) (f.eval x) : ℂ)‖ / (p : ℝ)
      ≤ (((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt p) / (p : ℝ) :=
        div_le_div_of_nonneg_right hweil hp_pos.le
    _ ≤ (((2 * d * k : ℕ) : ℝ) * Real.sqrt p) / (p : ℝ) := by gcongr
    _ = ((2 * d * k : ℕ) : ℝ) / Real.sqrt p := by
        field_simp [(Real.sqrt_pos.mpr hp_pos).ne']
        rw [Real.sq_sqrt hp_pos.le]

/-- **General Weil Overlap Bound (Allowing `𝔽_p`-Roots, e.g. `L_p` with `P_y(X) = X + y`):**
If `(2 * d * k)^2 ≤ p`, then even with roots of `P_y` in `𝔽_p`, the zero-root discrepancy
`≤ 2 * d * k` is absorbed by `√p`, yielding the clean bound `≤ (2 * d * k) / √p`! -/
theorem polyLegendreMatrix_overlap_le {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (P : κ → Polynomial (ZMod p)) (d : ℕ) (hd : 1 ≤ d)
    (hmonic : ∀ y, (P y).Monic) (hdeg : ∀ y, (P y).natDegree = d)
    (hirred : ∀ y, Irreducible (P y)) (hinj : Function.Injective P)
    {k : ℕ} (hsmall : (2 * d * k) ^ 2 ≤ p)
    {S₁ S₂ : Finset κ} (hS₁ : S₁.card = k) (hS₂ : S₂.card = k) (hne : S₁ ≠ S₂) :
    ‖cInner (encF2 (polyLegendreMatrix p P *ᵥ subsetVec S₁))
            (encF2 (polyLegendreMatrix p P *ᵥ subsetVec S₂))‖ ≤
      ((2 * d * k : ℕ) : ℝ) / Real.sqrt p := by
  set T : Finset κ := symmDiff S₁ S₂
  have hT_ne : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    exact hne (symmDiff_eq_bot.mp h)
  have hT_card : T.card ≤ 2 * k := by
    dsimp only [T]
    rw [Finset.symmDiff_def]
    calc ((S₁ \ S₂) ∪ (S₂ \ S₁)).card
        ≤ (S₁ \ S₂).card + (S₂ \ S₁).card := Finset.card_union_le _ _
      _ ≤ S₁.card + S₂.card :=
          Nat.add_le_add (Finset.card_le_card Finset.sdiff_subset)
            (Finset.card_le_card Finset.sdiff_subset)
      _ = 2 * k := by omega
  set f : Polynomial (ZMod p) := ∏ y ∈ T, P y
  have hf_monic : f.Monic := Polynomial.monic_prod_of_monic T P (fun y _ => hmonic y)
  have hf_ne : f ≠ 0 := hf_monic.ne_zero
  have hf_nsq : ¬ IsSquare f := prod_monic_irreducible_not_isSquare P hmonic hirred hinj hT_ne
  have hf_deg : f.natDegree = T.card * d := by
    rw [Polynomial.natDegree_prod_of_monic T P (fun y _ => hmonic y)]
    simp_rw [hdeg, Finset.sum_const, smul_eq_mul]
  have hf_deg_pos : 1 ≤ f.natDegree := by
    rw [hf_deg]; exact Nat.mul_pos hT_ne.card_pos hd
  have hf_deg_le : f.natDegree ≤ 2 * d * k := by
    rw [hf_deg]
    calc T.card * d ≤ 2 * k * d := Nat.mul_le_mul_right d hT_card
      _ = 2 * d * k := by ring
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  -- Rewrite inner product and compare term-by-term with `quadraticChar (f.eval x)`
  rw [cInner_encF2, ZMod.card, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hp_pos]
  let g : ZMod p → ℝ := fun x =>
    ∏ y ∈ T, zmod2SignR (polyLegendreMatrix p P x y)
  have hsum_eq : ∑ x : ZMod p, zmod2SignR ((polyLegendreMatrix p P *ᵥ subsetVec S₁) x +
      (polyLegendreMatrix p P *ᵥ subsetVec S₂) x) = ∑ x : ZMod p, g x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mulVec_subsetVec, mulVec_subsetVec, sum_subset_add_zmod2, zmod2SignR_sum]
  rw [hsum_eq]
  let h : ZMod p → ℝ := fun x => (quadraticChar (ZMod p) (f.eval x) : ℝ)
  have hdiff_le : |∑ x : ZMod p, (g x - h x)| ≤ (f.natDegree : ℝ) := by
    have hzero : ∀ x : ZMod p, f.eval x ≠ 0 → g x - h x = 0 := fun x hx => by
      dsimp only [g, h]
      rw [Polynomial.eval_prod] at hx
      have hne_all : ∀ y ∈ T, (P y).eval x ≠ 0 := fun y hy h0 =>
        hx (Finset.prod_eq_zero hy h0)
      have h1 : ∏ y ∈ T, zmod2SignR (polyLegendreMatrix p P x y) =
          ∏ y ∈ T, (quadraticChar (ZMod p) ((P y).eval x) : ℝ) :=
        Finset.prod_congr rfl fun y hy => zmod2SignR_polyLegendreMatrix_eq_char P x y (hne_all y hy)
      rw [h1, Polynomial.eval_prod, map_prod, Int.cast_prod, sub_self]
    have hroot : ∀ x : ZMod p, f.eval x = 0 → |g x - h x| ≤ 1 := fun x hx => by
      dsimp only [g, h]
      rw [hx, MulChar.map_zero, Int.cast_zero, sub_zero, Finset.abs_prod]
      simp_rw [abs_zmod2SignR, Finset.prod_const_one]; exact le_refl 1
    let R := Finset.univ.filter (fun x : ZMod p => f.eval x = 0)
    have hR_card : R.card ≤ f.natDegree := by
      have hsub : R ⊆ f.roots.toFinset := fun x hx => by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hf_ne, Polynomial.IsRoot.def]
        exact (Finset.mem_filter.mp hx).2
      calc R.card ≤ f.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ f.roots.card := Multiset.toFinset_card_le _
        _ ≤ f.natDegree := Polynomial.card_roots' _
    have hsum_R : ∑ x : ZMod p, (g x - h x) = ∑ x ∈ R, (g x - h x) := by
      rw [← Finset.sum_subset (Finset.subset_univ R)]
      intro x _ hxR
      have : f.eval x ≠ 0 := fun h0 => hxR (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
      exact hzero x this
    rw [hsum_R]
    calc |∑ x ∈ R, (g x - h x)|
        ≤ ∑ x ∈ R, |g x - h x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ R, (1 : ℝ) := Finset.sum_le_sum fun x hx => hroot x (Finset.mem_filter.mp hx).2
      _ = (R.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (f.natDegree : ℝ) := by exact_mod_cast hR_card
  have hweil_real : |∑ x : ZMod p, h x| ≤ ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt p := by
    have h1 := RhoFloor.WeilCharSumEngine.norm_sum_quadraticChar_eval_le hp3 hf_monic hf_nsq
    have heq : ‖∑ x : ZMod p, (quadraticChar (ZMod p) (f.eval x) : ℂ)‖ = |∑ x : ZMod p, h x| := by
      dsimp only [h]
      rw [show (∑ x : ZMod p, (quadraticChar (ZMod p) (f.eval x) : ℂ)) =
          ((∑ x : ZMod p, (quadraticChar (ZMod p) (f.eval x) : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs]
    rwa [heq] at h1
  have htri : |∑ x : ZMod p, g x| ≤ |∑ x : ZMod p, (g x - h x)| + |∑ x : ZMod p, h x| := by
    have hadd : ∑ x : ZMod p, g x = (∑ x : ZMod p, (g x - h x)) + ∑ x : ZMod p, h x := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x _ => by ring
    rw [hadd]; exact abs_add_le _ _
  have hdeg_le_sqrt : (f.natDegree : ℝ) ≤ Real.sqrt p := by
    have hsq : ((f.natDegree : ℝ)) ^ 2 ≤ (p : ℝ) := by
      have h1 : f.natDegree ^ 2 ≤ (2 * d * k) ^ 2 := Nat.pow_le_pow_left hf_deg_le 2
      exact_mod_cast h1.trans hsmall
    calc (f.natDegree : ℝ) = Real.sqrt ((f.natDegree : ℝ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt p := Real.sqrt_le_sqrt hsq
  have hcomb : |∑ x : ZMod p, g x| ≤ ((2 * d * k : ℕ) : ℝ) * Real.sqrt p := by
    have hsub1 : ((f.natDegree - 1 : ℕ) : ℝ) + 1 = (f.natDegree : ℝ) := by
      rw [Nat.cast_sub hf_deg_pos, Nat.cast_one, sub_add_cancel]
    have hle1 : ((f.natDegree : ℝ)) ≤ ((2 * d * k : ℕ) : ℝ) := by exact_mod_cast hf_deg_le
    calc |∑ x : ZMod p, g x|
        ≤ (f.natDegree : ℝ) + ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt p := by linarith
      _ ≤ Real.sqrt p + ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt p := by linarith
      _ = (((f.natDegree - 1 : ℕ) : ℝ) + 1) * Real.sqrt p := by ring
      _ = (f.natDegree : ℝ) * Real.sqrt p := by rw [hsub1]
      _ ≤ ((2 * d * k : ℕ) : ℝ) * Real.sqrt p :=
          mul_le_mul_of_nonneg_right hle1 (Real.sqrt_nonneg _)
  calc |∑ x : ZMod p, g x| / (p : ℝ)
      ≤ (((2 * d * k : ℕ) : ℝ) * Real.sqrt p) / (p : ℝ) :=
        div_le_div_of_nonneg_right hcomb hp_pos.le
    _ = ((2 * d * k : ℕ) : ℝ) / Real.sqrt p := by
        field_simp [(Real.sqrt_pos.mpr hp_pos).ne']
        rw [Real.sq_sqrt hp_pos.le]

/-! ### 4.4 Permutation Invariance, Legendre–Hankel `L_p`, & Circulant Binary Poly-Mul `T_p` -/

lemma rank_submatrix_equiv {ι ι' κ κ' : Type*} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
    {K : Type*} [Field K] (A : Matrix ι κ K) (e₁ : ι' ≃ ι) (e₂ : κ' ≃ κ) :
    (A.submatrix e₁ e₂).rank = A.rank := by
  let f₁ : (ι → K) ≃ₗ[K] (ι' → K) := LinearEquiv.funCongrLeft K K e₁
  let f₂ : (κ' → K) ≃ₗ[K] (κ → K) := LinearEquiv.funCongrLeft K K e₂.symm
  have hcomp : (A.submatrix e₁ e₂).mulVecLin =
      f₁.toLinearMap.comp (A.mulVecLin.comp f₂.toLinearMap) := by
    ext v i'
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe, f₁, f₂, LinearEquiv.funCongrLeft_apply,
      LinearMap.funLeft_apply]
    calc ∑ j : κ', A (e₁ i') (e₂ j) * v j
        = ∑ j : κ', A (e₁ i') (e₂ j) * v (e₂.symm (e₂ j)) :=
          Finset.sum_congr rfl fun j _ => by simp
      _ = ∑ c : κ, A (e₁ i') c * v (e₂.symm c) :=
          Equiv.sum_comp e₂ (fun c => A (e₁ i') c * v (e₂.symm c))
  unfold Matrix.rank
  rw [hcomp, LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
    LinearEquiv.finrank_map_eq]

lemma matHammingDist_submatrix_equiv {ι ι' κ κ' : Type*} [Fintype ι] [Fintype ι']
    [Fintype κ] [Fintype κ'] {R : Type*} (A B : Matrix ι κ R) (e₁ : ι' ≃ ι) (e₂ : κ' ≃ κ) :
    matHammingDist (A.submatrix e₁ e₂) (B.submatrix e₁ e₂) = matHammingDist A B := by
  classical
  unfold matHammingDist
  refine Finset.card_bij (fun (p : ι' × κ') _ => (e₁ p.1, e₂ p.2)) ?_ ?_ ?_
  · intro p hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simpa [Matrix.submatrix_apply] using (Finset.mem_filter.mp hp).2
  · intro p₁ _ p₂ _ h
    ext
    · exact e₁.injective (congrArg Prod.fst h)
    · exact e₂.injective (congrArg Prod.snd h)
  · intro p hp
    refine ⟨(e₁.symm p.1, e₂.symm p.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · simpa [Matrix.submatrix_apply] using (Finset.mem_filter.mp hp).2
    · ext <;> simp

/-- Matrix rigidity is invariant under arbitrary row and column permutations. -/
theorem matrixRigidity_submatrix_equiv {ι ι' κ κ' : Type*} [Fintype ι] [Fintype ι']
    [Fintype κ] [Fintype κ'] {K : Type*} [Field K]
    (A : Matrix ι κ K) (e₁ : ι' ≃ ι) (e₂ : κ' ≃ κ) (r : ℕ) :
    matrixRigidity (A.submatrix e₁ e₂) r = matrixRigidity A r := by
  classical
  apply le_antisymm
  · obtain ⟨L, hLrank, hLdist⟩ := Nat.find_spec (exists_lowRank_approx A r)
    have hL' : (L.submatrix e₁ e₂).rank ≤ r := by rwa [rank_submatrix_equiv]
    calc matrixRigidity (A.submatrix e₁ e₂) r
        ≤ matHammingDist (A.submatrix e₁ e₂) (L.submatrix e₁ e₂) :=
          matrixRigidity_le_of_rank_le hL'
      _ = matHammingDist A L := matHammingDist_submatrix_equiv A L e₁ e₂
      _ ≤ matrixRigidity A r := hLdist
  · obtain ⟨L', hL'rank, hL'dist⟩ := Nat.find_spec (exists_lowRank_approx (A.submatrix e₁ e₂) r)
    let L := L'.submatrix e₁.symm e₂.symm
    have hL : L.rank ≤ r := by rwa [rank_submatrix_equiv]
    have hback : L.submatrix e₁ e₂ = L' := by ext i j; simp [L]
    calc matrixRigidity A r
        ≤ matHammingDist A L := matrixRigidity_le_of_rank_le hL
      _ = matHammingDist (A.submatrix e₁ e₂) L' := by
          rw [← matHammingDist_submatrix_equiv A L e₁ e₂, hback]
      _ ≤ matrixRigidity (A.submatrix e₁ e₂) r := hL'dist

/-- The `p × p` binary Legendre–Hankel matrix `L_p[x, y] = 1[χ₂(x + y) = -1]` over `𝔽₂`. -/
noncomputable def legendreHankelF2 (p : ℕ) [Fact p.Prime] : Matrix (ZMod p) (ZMod p) (ZMod 2) :=
  polyLegendreMatrix p (fun y : ZMod p => Polynomial.X + Polynomial.C y)

/-- The `p × p` circulant binary polynomial-multiplication matrix `T_p[x, y] = 1[χ₂(x - y) = -1]` over `𝔽₂`. -/
noncomputable def circulantLegendreToeplitzF2 (p : ℕ) [Fact p.Prime] : Matrix (ZMod p) (ZMod p) (ZMod 2) :=
  fun x y => if quadraticChar (ZMod p) (x - y) = -1 then 1 else 0

theorem circulantLegendreToeplitzF2_rigidity_eq (p : ℕ) [Fact p.Prime] (r : ℕ) :
    matrixRigidity (circulantLegendreToeplitzF2 p) r = matrixRigidity (legendreHankelF2 p) r := by
  have hsub : circulantLegendreToeplitzF2 p =
      (legendreHankelF2 p).submatrix (Equiv.refl (ZMod p)) (Equiv.neg (ZMod p)) := by
    ext x y
    simp [circulantLegendreToeplitzF2, legendreHankelF2, polyLegendreMatrix, sub_eq_add_neg]
  rw [hsub]
  exact matrixRigidity_submatrix_equiv _ _ _ _

/-- **FIRST Explicit Superlogarithmic Constant-Fraction Rigidity Over `𝔽₂` (`legendreHankelF2_superlog_rigidity_any_delta`):**
For EVERY odd prime `p ≥ 2 ^ B` (`B ≥ 64`) and EVERY error fraction `δ ∈ [0, 1/2)` with dyadic
certificate `(u, v)` (`2^v (1 - 2δ)^u ≥ 1`, `32 * v ≤ B * u`, `4 * (B * u / (32 * v)) ≤ 2 ^ (B / 8)`):
`matrixRigidity (legendreHankelF2 p) ((B * u / (32 * v)) * (B / 2) - 1) > δ * p²`! -/
theorem legendreHankelF2_superlog_rigidity_any_delta {p B u v : ℕ} [Fact p.Prime]
    (hp_B : 2 ^ B ≤ p) (hB64 : 64 ≤ B)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδhalf : δ < 1 / 2)
    (hu_pos : 0 < u) (hv_pos : 0 < v) (hdyadic : (1 : ℝ) ≤ (2 : ℝ) ^ v * (1 - 2 * δ) ^ u)
    (hBu : 32 * v ≤ B * u)
    (hDk_le : 2 * (2 * (B * u / (32 * v))) ≤ 2 ^ (B / 8)) :
    δ * ((p : ℝ) ^ 2) <
      (matrixRigidity (legendreHankelF2 p) ((B * u / (32 * v)) * (B / 2) - 1) : ℝ) := by
  have hp3 : 3 ≤ p := by
    have : 2 ^ 64 ≤ p := (Nat.pow_le_pow_right (by norm_num) hB64).trans hp_B
    omega
  let P : ZMod p → Polynomial (ZMod p) := fun y => Polynomial.X + Polynomial.C y
  have hmonic : ∀ y, (P y).Monic := fun y => Polynomial.monic_X_add_C y
  have hdeg : ∀ y, (P y).natDegree = 1 := fun y => Polynomial.natDegree_X_add_C y
  have hirred : ∀ y, Irreducible (P y) := fun y => Polynomial.irreducible_of_degree_eq_one (by
    rw [Polynomial.degree_eq_natDegree (hmonic y).ne_zero, hdeg y]; rfl)
  have hinj : Function.Injective P := fun y₁ y₂ h => by
    have h0 := congrArg (fun f : Polynomial (ZMod p) => f.coeff 0) h
    simpa [P] using h0
  set k := 2 * (B * u / (32 * v))
  have hsmall : (2 * 1 * k) ^ 2 ≤ p := by
    have h1 : 2 * 1 * k ≤ 2 ^ (B / 8) := by simpa [k] using hDk_le
    calc (2 * 1 * k) ^ 2 ≤ (2 ^ (B / 8)) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = 2 ^ (2 * (B / 8)) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ p := hp_B
  have hres := f2_weil_overlap_superlog_asymptotic (legendreHankelF2 p) p δ 2 B u v
    hp_B (ZMod.card p) (by norm_num) hδ0 hδhalf hu_pos hv_pos hdyadic hB64 hBu hDk_le
    (fun S₁ S₂ h1 h2 hne => by
      simpa [legendreHankelF2, P, k] using
        polyLegendreMatrix_overlap_le hp3 P 1 (by norm_num) hmonic hdeg hirred hinj hsmall h1 h2 hne)
  simpa [ZMod.card, sq] using hres

/-- Identical explicit `Ω(log² p / log(1 / (1 - 2δ)))` `𝔽₂`-rigidity for the **circulant binary
polynomial multiplication matrix** `T_p[x, y] = 1[χ₂(x - y) = -1]`! -/
theorem circulantLegendreToeplitzF2_superlog_rigidity_any_delta {p B u v : ℕ} [Fact p.Prime]
    (hp_B : 2 ^ B ≤ p) (hB64 : 64 ≤ B)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδhalf : δ < 1 / 2)
    (hu_pos : 0 < u) (hv_pos : 0 < v) (hdyadic : (1 : ℝ) ≤ (2 : ℝ) ^ v * (1 - 2 * δ) ^ u)
    (hBu : 32 * v ≤ B * u)
    (hDk_le : 2 * (2 * (B * u / (32 * v))) ≤ 2 ^ (B / 8)) :
    δ * ((p : ℝ) ^ 2) <
      (matrixRigidity (circulantLegendreToeplitzF2 p) ((B * u / (32 * v)) * (B / 2) - 1) : ℝ) := by
  rw [circulantLegendreToeplitzF2_rigidity_eq]
  exact legendreHankelF2_superlog_rigidity_any_delta hp_B hB64 hδ0 hδhalf hu_pos hv_pos hdyadic hBu hDk_le

/-! ### 4.5 Irreducible Short Weierstrass Shift Matrices: `secp256k1`, NIST `P-521`, & Smart `n = p` Loophole -/

/-- Shifted cubic polynomial `f_E(X + y) = (X + y)³ + A(X + y) + B ∈ 𝔽_p[X]`. -/
noncomputable def shiftedWeierstrassCubic {p : ℕ} [Fact p.Prime] (A B y : ZMod p) :
    Polynomial (ZMod p) :=
  (RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.weierstrassCubic A B).comp
    (Polynomial.X + Polynomial.C y)

/-- The `p × p` binary Weierstrass shift matrix `M_E[x, y] = 1[χ₂((x+y)³ + A(x+y) + B) = -1]`. -/
noncomputable def weierstrassShiftF2 (p : ℕ) [Fact p.Prime] (A B : ZMod p) :
    Matrix (ZMod p) (ZMod p) (ZMod 2) :=
  polyLegendreMatrix p (shiftedWeierstrassCubic A B)

lemma shiftedWeierstrassCubic_monic {p : ℕ} [Fact p.Prime] (A B y : ZMod p) :
    (shiftedWeierstrassCubic A B y).Monic := by
  unfold shiftedWeierstrassCubic
  have hmon : (RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.weierstrassCubic A B).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff,
      RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.weierstrassCubic_natDegree]
    unfold RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.weierstrassCubic
    simp [Polynomial.coeff_X_pow]
  exact hmon.comp (Polynomial.monic_X_add_C y) (by rw [Polynomial.natDegree_X_add_C]; norm_num)

lemma shiftedWeierstrassCubic_natDegree {p : ℕ} [Fact p.Prime] (A B y : ZMod p) :
    (shiftedWeierstrassCubic A B y).natDegree = 3 := by
  unfold shiftedWeierstrassCubic
  rw [Polynomial.natDegree_comp,
    RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.weierstrassCubic_natDegree,
    Polynomial.natDegree_X_add_C, mul_one]

/-- **Pairwise Coprimality & Root-Freeness of All `p` Weierstrass Translates (`p ≥ 5`):**
Whenever `f_E(X) = X³ + AX + B` is irreducible over `𝔽_p` (`p ≥ 5`), ALL `p` translates
`f_E(X + y)` are monic, degree `3`, root-free in `𝔽_p`, irreducible, and **pairwise distinct**
(comparing `X²`-coefficients `3 y₁ = 3 y₂ → y₁ = y₂`)! -/
theorem irreducible_shortWeierstrass_translates_pairwise_coprime {p : ℕ} [hp : Fact p.Prime]
    (hp5 : 5 ≤ p) (A B : ZMod p)
    (hirred : Irreducible (RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.weierstrassCubic A B)) :
    (∀ y x, (shiftedWeierstrassCubic A B y).eval x ≠ 0) ∧
    (∀ y, Irreducible (shiftedWeierstrassCubic A B y)) ∧
    Function.Injective (shiftedWeierstrassCubic A B) := by
  have hno_base : ∀ t : ZMod p,
      (RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.weierstrassCubic A B).eval t ≠ 0 := by
    intro t ht
    have hdvd : Polynomial.X - Polynomial.C t ∣
        RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.weierstrassCubic A B :=
      Polynomial.dvd_iff_isRoot.mpr ht
    obtain ⟨q, hq⟩ := hdvd
    have hcases := hirred.isUnit_or_isUnit hq
    rcases hcases with hu | hu
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [Polynomial.natDegree_X_sub_C] at h0; omega
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hdeg := RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.weierstrassCubic_natDegree A B
      have hq_ne : q ≠ 0 := hu.ne_zero
      have hlin_ne : (Polynomial.X - Polynomial.C t : Polynomial (ZMod p)) ≠ 0 :=
        (Polynomial.monic_X_sub_C t).ne_zero
      rw [hq, Polynomial.natDegree_mul hlin_ne hq_ne, Polynomial.natDegree_X_sub_C, h0] at hdeg
      omega
  have hno : ∀ y x, (shiftedWeierstrassCubic A B y).eval x ≠ 0 := fun y x => by
    unfold shiftedWeierstrassCubic
    rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    exact hno_base (x + y)
  have hirr_all : ∀ y, Irreducible (shiftedWeierstrassCubic A B y) := fun y =>
    RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.irreducible_of_natDegree_three_no_roots
      (shiftedWeierstrassCubic A B y) (shiftedWeierstrassCubic_natDegree A B y) (hno y)
  have h3_ne : (3 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h0)
    have hle : p ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hcoeff2 : ∀ y : ZMod p, (shiftedWeierstrassCubic A B y).coeff 2 = 3 * y := fun y => by
    have hexpand : shiftedWeierstrassCubic A B y =
        Polynomial.X ^ 3 + Polynomial.C (3 * y) * Polynomial.X ^ 2 +
        Polynomial.C (3 * y ^ 2 + A) * Polynomial.X +
        Polynomial.C (y ^ 3 + A * y + B) := by
      unfold shiftedWeierstrassCubic RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.weierstrassCubic
      simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp,
        Polynomial.X_comp, Polynomial.C_comp, map_add, map_mul, map_pow, map_ofNat]
      ring
    rw [hexpand]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hinj : Function.Injective (shiftedWeierstrassCubic A B) := fun y₁ y₂ h => by
    have hc := congrArg (fun f : Polynomial (ZMod p) => f.coeff 2) h
    rw [hcoeff2 y₁, hcoeff2 y₂] at hc
    exact mul_left_cancel₀ h3_ne hc
  exact ⟨hno, hirr_all, hinj⟩

/-- **General Superlogarithmic `𝔽₂`-Rigidity for ANY Irreducible Short Weierstrass Curve (`p ≥ 5`):** -/
theorem weierstrassShiftF2_superlog_rigidity_of_irreducible {p B u v : ℕ} [Fact p.Prime]
    (hp_B : 2 ^ B ≤ p) (hB64 : 64 ≤ B) (A C_b : ZMod p)
    (hirred : Irreducible (RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.weierstrassCubic A C_b))
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδhalf : δ < 1 / 2)
    (hu_pos : 0 < u) (hv_pos : 0 < v) (hdyadic : (1 : ℝ) ≤ (2 : ℝ) ^ v * (1 - 2 * δ) ^ u)
    (hBu : 32 * v ≤ B * u)
    (hDk_le : 6 * (2 * (B * u / (32 * v))) ≤ 2 ^ (B / 8)) :
    δ * ((p : ℝ) ^ 2) <
      (matrixRigidity (weierstrassShiftF2 p A C_b) ((B * u / (32 * v)) * (B / 2) - 1) : ℝ) := by
  have hp5 : 5 ≤ p := by
    have : 2 ^ 64 ≤ p := (Nat.pow_le_pow_right (by norm_num) hB64).trans hp_B
    omega
  obtain ⟨hno, hirr_all, hinj⟩ :=
    irreducible_shortWeierstrass_translates_pairwise_coprime hp5 A C_b hirred
  have hres := f2_weil_overlap_superlog_asymptotic (weierstrassShiftF2 p A C_b) p δ 6 B u v
    hp_B (ZMod.card p) (by norm_num) hδ0 hδhalf hu_pos hv_pos hdyadic hB64 hBu hDk_le
    (fun S₁ S₂ h1 h2 hne => by
      simpa [weierstrassShiftF2] using polyLegendreMatrix_overlap_le_of_no_roots (by omega)
        (shiftedWeierstrassCubic A C_b) 3
        (shiftedWeierstrassCubic_monic A C_b)
        (shiftedWeierstrassCubic_natDegree A C_b)
        hirr_all hinj hno h1 h2 hne)
  simpa [ZMod.card, sq] using hres

/-- **Concrete Kernel-Verified `secp256k1` `𝔽₂`-Rigidity Bound (`r > 107,392` at `1%` Corruptions!):**
For Bitcoin's exact curve `y² = x³ + 7` over `𝔽_{p_secp256k1}` (`256`-bit prime):
`matrixRigidity (weierstrassShiftF2 Secp256k1.p 0 7) 107392 > p² / 100`
(`421.15 × log₂ p`, `1.6515 × log₂² p`), strictly verified from `Secp256k1.p_prime` and
`secp256k1_cubic_irreducible` with zero `sorry` and zero `native_decide`. -/
theorem secp256k1_weierstrassShiftF2_rigidity_1pct :
    have : Fact Secp256k1.p.Prime := ⟨Secp256k1.p_prime⟩
    ((Secp256k1.p : ℝ) ^ 2) / 100 <
      (matrixRigidity (weierstrassShiftF2 Secp256k1.p 0 7) 107392 : ℝ) := by
  have : Fact Secp256k1.p.Prime := ⟨Secp256k1.p_prime⟩
  have hp_B : 2 ^ 255 ≤ Secp256k1.p := Secp256k1.p_bit_bounds.1
  have hp5 : 5 ≤ Secp256k1.p := by
    have : 5 ≤ 2 ^ 255 := by norm_num
    exact this.trans hp_B
  obtain ⟨hno, hirr_all, hinj⟩ :=
    irreducible_shortWeierstrass_translates_pairwise_coprime hp5 0 7
      RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.secp256k1_cubic_irreducible
  have hdyadic : (1 : ℝ) ≤ (2 : ℝ) ^ 1 * (1 - 2 * (1 / 100 : ℝ)) ^ 34 := by norm_num
  have hres := f2_weil_overlap_rigidity_of_dyadic_cert
    (weierstrassShiftF2 Secp256k1.p 0 7) Secp256k1.p (1 / 100 : ℝ)
    6 1 255 255 768 856 34 1 9 10 13 107392
    hp_B (by rw [ZMod.card]; exact hp_B) (by rw [ZMod.card, pow_one])
    (by norm_num) (by norm_num) (by norm_num) hdyadic
    ⟨384, by norm_num⟩ (by norm_num)
    (by rw [ZMod.card]; exact (by norm_num : 768 ≤ 2 ^ 255).trans hp_B)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun S₁ S₂ h1 h2 hne => by
      simpa [weierstrassShiftF2] using polyLegendreMatrix_overlap_le_of_no_roots (by omega)
        (shiftedWeierstrassCubic (0 : ZMod Secp256k1.p) 7) 3
        (shiftedWeierstrassCubic_monic 0 7)
        (shiftedWeierstrassCubic_natDegree 0 7)
        hirr_all hinj hno h1 h2 hne)
  have hcast : (1 / 100 : ℝ) * ((Fintype.card (ZMod Secp256k1.p) : ℝ) *
      (Fintype.card (ZMod Secp256k1.p) : ℝ)) = ((Secp256k1.p : ℝ) ^ 2) / 100 := by
    rw [ZMod.card]; ring
  rwa [hcast] at hres

/-- **Concrete Kernel-Verified NIST `P-521` `𝔽₂`-Rigidity Bound (`r > 489,521` at `1%` Corruptions!):**
For NIST `P-521` (`y² = x³ - 3x + b₅₂₁` over `𝔽_{2^521 - 1}`):
given `P521.p.Prime`, `matrixRigidity (weierstrassShiftF2 P521.p (-3) b₅₂₁) 489521 > p² / 100`
(`941.39 × log₂ p`, `1.8104 × log₂² p`). -/
theorem p521_weierstrassShiftF2_rigidity_1pct
    (hp : RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.P521.p.Prime) :
    have : Fact RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.P521.p.Prime := ⟨hp⟩
    ((RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.P521.p : ℝ) ^ 2) / 100 <
      (matrixRigidity (weierstrassShiftF2
        RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.P521.p
        (-(3 : ZMod RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.P521.p))
        (RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.P521.b :
          ZMod RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.P521.p)) 489521 : ℝ) := by
  have : Fact RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.P521.p.Prime := ⟨hp⟩
  have hp_B : 2 ^ 520 ≤ RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.P521.p := by
    rw [RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.P521.p_eq_mersenne]
    have h2 : 1 ≤ 2 ^ 520 := Nat.one_le_pow 520 2 (by norm_num)
    have h1 : 2 ^ 520 + 1 ≤ 2 ^ 521 := by
      rw [pow_succ', two_mul]; exact Nat.add_le_add_left h2 _
    exact Nat.le_sub_of_add_le h1
  have h5_520 : 5 ≤ 2 ^ 520 :=
    (by norm_num : 5 ≤ 2 ^ 10).trans (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  have hp5 : 5 ≤ RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.P521.p := h5_520.trans hp_B
  obtain ⟨hno, hirr_all, hinj⟩ :=
    irreducible_shortWeierstrass_translates_pairwise_coprime hp5
      (-(3 : ZMod RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.P521.p))
      (RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.P521.b :
        ZMod RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.P521.p)
      (RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.P521.cubic_irreducible hp)
  have hdyadic : (1 : ℝ) ≤ (2 : ℝ) ^ 1 * (1 - 2 * (1 / 100 : ℝ)) ^ 34 := by norm_num
  have h1600_le : 1600 ≤ 2 ^ 520 :=
    (by norm_num : 1600 ≤ 2 ^ 11).trans (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  have hcond_p521 : 1600 * (1600 - 1) * 2 ^ ((1600 * 1 + 34 - 1) / 34) < 2 ^ 520 := by
    calc 1600 * (1600 - 1) * 2 ^ ((1600 * 1 + 34 - 1) / 34)
        < 2 ^ 100 := by norm_num
      _ ≤ 2 ^ 520 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have hres := f2_weil_overlap_rigidity_of_dyadic_cert
    (weierstrassShiftF2 RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.P521.p
      (-(3 : ZMod RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.P521.p))
      (RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.P521.b :
        ZMod RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.P521.p))
    RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.P521.p (1 / 100 : ℝ)
    6 1 520 520 1600 1690 34 1 10 11 14 489521
    hp_B (by rw [ZMod.card]; exact hp_B) (by rw [ZMod.card, pow_one])
    (by norm_num) (by norm_num) (by norm_num) hdyadic
    ⟨800, by norm_num⟩ (by norm_num)
    (by rw [ZMod.card]; exact h1600_le.trans hp_B)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hcond_p521 (by norm_num) (by norm_num)
    (fun S₁ S₂ h1 h2 hne => by
      simpa [weierstrassShiftF2] using polyLegendreMatrix_overlap_le_of_no_roots (by omega)
        (shiftedWeierstrassCubic
          (-(3 : ZMod RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.P521.p))
          (RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.P521.b :
            ZMod RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.P521.p)) 3
        (shiftedWeierstrassCubic_monic _ _)
        (shiftedWeierstrassCubic_natDegree _ _)
        hirr_all hinj hno h1 h2 hne)
  have hcast : (1 / 100 : ℝ) *
      ((Fintype.card (ZMod RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.P521.p) : ℝ) *
       (Fintype.card (ZMod RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.P521.p) : ℝ)) =
      ((RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.P521.p : ℝ) ^ 2) / 100 := by
    rw [ZMod.card]; ring
  rwa [hcast] at hres

/-- **Honest Smart `n = p` Anomalous Loophole (`smart_anomalous_loophole_same_rigidity`):**
EVERY odd-order nonsingular short Weierstrass curve over `𝔽_p` (`p ≥ 2^B`, `B ≥ 64`) — in
particular **EVERY Smart anomalous curve with `#E(𝔽_p) = p`**, where ECDLP is broken in
polynomial time via `p`-adic lifting! — has an irreducible defining cubic and satisfies the
**EXACT SAME** `Ω(log² p / log(1 / (1 - 2δ)))` `𝔽₂`-rigidity floor as `secp256k1` and NIST `P-521`!
Thus matrix rigidity of `M_E` is blind to the Smart `n = p` weakness. -/
theorem smart_anomalous_loophole_same_rigidity {p B u v : ℕ} [hp : Fact p.Prime]
    (hp_B : 2 ^ B ≤ p) (hB64 : 64 ≤ B) (A C_b : ZMod p)
    (hΔ : 4 * A ^ 3 + 27 * C_b ^ 2 ≠ 0)
    (hanom : RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.shortWeierstrassCard p A C_b = p)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδhalf : δ < 1 / 2)
    (hu_pos : 0 < u) (hv_pos : 0 < v) (hdyadic : (1 : ℝ) ≤ (2 : ℝ) ^ v * (1 - 2 * δ) ^ u)
    (hBu : 32 * v ≤ B * u)
    (hDk_le : 6 * (2 * (B * u / (32 * v))) ≤ 2 ^ (B / 8)) :
    δ * ((p : ℝ) ^ 2) <
      (matrixRigidity (weierstrassShiftF2 p A C_b) ((B * u / (32 * v)) * (B / 2) - 1) : ℝ) := by
  have hp2 : p ≠ 2 := by
    have : 2 ^ 64 ≤ p := (Nat.pow_le_pow_right (by norm_num) hB64).trans hp_B
    omega
  have hp_odd : Odd p := by
    rcases hp.out.eq_two_or_odd with h2 | hodd
    · exact absurd h2 hp2
    · exact Nat.odd_iff.mpr hodd
  have hodd_card : Odd (RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.shortWeierstrassCard p A C_b) := by
    rw [hanom]; exact hp_odd
  have hirred :=
    RhoFloor.ShortIntervalBurgessAndPtfSharpFloor.shortWeierstrass_cubic_irreducible_of_odd_card
      hp2 A C_b hΔ hodd_card
  exact weierstrassShiftF2_superlog_rigidity_of_irreducible hp_B hB64 A C_b hirred
    hδ0 hδhalf hu_pos hv_pos hdyadic hBu hDk_le

end Section4F2WeilBreakthrough

/-! ## Section 5: Explicit 3-Tensor CP-Rank Rigidity (`T_quad^(3)` over `𝔽₂`, `T_mul^(3)` over `𝔽₃`)
& Slice-Rank-2 Output-Explosion Barrier -/

section Section5ThreeTensors

open scoped Polynomial

/-- A 3-way tensor over `F`. -/
abbrev Tensor3 (α β γ F : Type*) := α → β → γ → F

/-- CP-rank `≤ r`: `T(x, y, z) = ∑_{i < r} u_i(x) v_i(y) w_i(z)`. -/
def HasCPRankLe3 {α β γ F : Type*} [Semiring F] (T : Tensor3 α β γ F) (r : ℕ) : Prop :=
  ∃ (u : Fin r → α → F) (v : Fin r → β → F) (w : Fin r → γ → F),
    ∀ x y z, T x y z = ∑ i : Fin r, u i x * v i y * w i z

/-- Hamming distance between two 3-way tensors. -/
noncomputable def tensor3HammingDist {α β γ F : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (T L : Tensor3 α β γ F) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : α × β × γ => T p.1 p.2.1 p.2.2 ≠ L p.1 p.2.1 p.2.2)).card

theorem exists_lowCPRank3_approx {α β γ F : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Semiring F] (T : Tensor3 α β γ F) (r : ℕ) :
    ∃ s : ℕ, ∃ L : Tensor3 α β γ F, HasCPRankLe3 L r ∧ tensor3HammingDist T L ≤ s := by
  refine ⟨Fintype.card (α × β × γ), fun _ _ _ => 0, ?_, ?_⟩
  · exact ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ _ => by simp⟩
  · classical
    simpa [tensor3HammingDist] using Finset.card_filter_le (Finset.univ : Finset (α × β × γ))
      (fun p : α × β × γ => T p.1 p.2.1 p.2.2 ≠ (0 : F))

/-- Exact 3-tensor CP-rank rigidity `R_T^F(r) := min { d_H(T, L) | CP-rank_F(L) ≤ r }`. -/
noncomputable def tensor3CPRigidity {α β γ F : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Semiring F] (T : Tensor3 α β γ F) (r : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_lowCPRank3_approx T r)

/-- Mode-1 matrix flattening `α × (β × γ)` of a 3-tensor `T`. -/
def flattening1 {α β γ F : Type*} (T : Tensor3 α β γ F) : Matrix α (β × γ) F :=
  fun x p => T x p.1 p.2

/-- CP-rank `≤ r` implies mode-1 flattening has matrix rank `≤ r`. -/
theorem cpRankLe3_flattening1_rank_le {α β γ F : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Field F] {T : Tensor3 α β γ F} {r : ℕ} (h : HasCPRankLe3 T r) :
    (flattening1 T).rank ≤ r := by
  obtain ⟨u, v, w, hT⟩ := h
  have hsub : LinearMap.range (flattening1 T).mulVecLin ≤ Submodule.span F (Set.range u) := by
    rintro _ ⟨vec, rfl⟩
    have heq : (flattening1 T).mulVecLin vec =
        ∑ i : Fin r, (∑ p : β × γ, v i p.1 * w i p.2 * vec p) • u i := by
      ext x
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, flattening1, hT,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [heq]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  unfold Matrix.rank
  classical
  have hfin : (Set.range u).toFinset.card ≤ r := by
    have heq : (Set.range u).toFinset = Finset.univ.image u := by ext w; simp
    rw [heq]
    calc (Finset.univ.image u).card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
      _ = r := Fintype.card_fin r
  calc Module.finrank F (LinearMap.range (flattening1 T).mulVecLin)
      ≤ Module.finrank F (Submodule.span F (Set.range u)) := Submodule.finrank_mono hsub
    _ ≤ (Set.range u).toFinset.card := finrank_span_le_card (Set.range u)
    _ ≤ r := hfin

/-- Mode-1 flattening rigidity lower-bounds 3-tensor CP-rank rigidity. -/
theorem matrixRigidity_flattening1_le_cpRigidity {α β γ F : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Field F] (T : Tensor3 α β γ F) (r : ℕ) :
    matrixRigidity (flattening1 T) r ≤ tensor3CPRigidity T r := by
  classical
  obtain ⟨L, hLcp, hLdist⟩ := Nat.find_spec (exists_lowCPRank3_approx T r)
  have hrank : (flattening1 L).rank ≤ r := cpRankLe3_flattening1_rank_le hLcp
  have hdist_eq : matHammingDist (flattening1 T) (flattening1 L) = tensor3HammingDist T L := by
    unfold matHammingDist tensor3HammingDist
    refine Finset.card_bij (fun (p : α × (β × γ)) _ => (p.1, p.2.1, p.2.2)) ?_ ?_ ?_
    · intro p hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
    · intro p₁ _ p₂ _ h
      rcases p₁ with ⟨a₁, b₁, c₁⟩; rcases p₂ with ⟨a₂, b₂, c₂⟩
      cases h; rfl
    · intro p hp
      exact ⟨(p.1, (p.2.1, p.2.2)),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩
  calc matrixRigidity (flattening1 T) r
      ≤ matHammingDist (flattening1 T) (flattening1 L) := matrixRigidity_le_of_rank_le hrank
    _ = tensor3HammingDist T L := hdist_eq
    _ ≤ tensor3CPRigidity T r := hLdist

/-- Monotonicity of matrix rigidity under restricting columns along an injection `f : κ' → κ`. -/
theorem matrixRigidity_submatrix_inj_le {ι κ κ' F : Type*} [Fintype ι] [Fintype κ] [Fintype κ']
    [Field F] (A : Matrix ι κ F) (f : κ' → κ) (hf : Function.Injective f) (r : ℕ) :
    matrixRigidity (A.submatrix id f) r ≤ matrixRigidity A r := by
  classical
  obtain ⟨L, hLrank, hLdist⟩ := Nat.find_spec (exists_lowRank_approx A r)
  have hrank_sub : (L.submatrix id f).rank ≤ L.rank := by
    have hsub : LinearMap.range (L.submatrix id f).mulVecLin ≤ LinearMap.range L.mulVecLin := by
      rintro _ ⟨v', rfl⟩
      refine ⟨fun c => ∑ c' : κ', if f c' = c then v' c' else 0, ?_⟩
      ext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
        id_eq, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c' _ => ?_
      rw [Finset.sum_eq_single (f c')]
      · simp
      · intro c _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact Submodule.finrank_mono hsub
  have hdist_le : matHammingDist (A.submatrix id f) (L.submatrix id f) ≤ matHammingDist A L := by
    unfold matHammingDist
    refine Finset.card_le_card_of_injOn (fun p : ι × κ' => (p.1, f p.2)) ?_ ?_
    · intro p hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa [Matrix.submatrix_apply] using (Finset.mem_filter.mp hp).2
    · intro p₁ _ p₂ _ h
      rcases p₁ with ⟨i₁, c₁⟩
      rcases p₂ with ⟨i₂, c₂⟩
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (hf h.2)
  calc matrixRigidity (A.submatrix id f) r
      ≤ matHammingDist (A.submatrix id f) (L.submatrix id f) :=
        matrixRigidity_le_of_rank_le (hrank_sub.trans hLrank)
    _ ≤ matHammingDist A L := hdist_le
    _ ≤ matrixRigidity A r := hLdist

/-! ### 5.1 Explicit `𝔽₂` 3-Tensor `T_quad^(3)[x, y, z] = 1[χ₂(x² + yx + z) = -1]` -/

/-- Explicit `p × p × p` binary 3-tensor `T_quad^(3)[x, y, z] = 1[χ₂(x² + yx + z) = -1]`. -/
noncomputable def tensor3QuadF2 (p : ℕ) [Fact p.Prime] :
    Tensor3 (ZMod p) (ZMod p) (ZMod p) (ZMod 2) :=
  fun x y z => if quadraticChar (ZMod p) (x ^ 2 + y * x + z) = -1 then 1 else 0

/-- The set `I_2(𝔽_p)` of pairs `(y, z) ∈ 𝔽_p²` whose monic quadratic `X² + yX + z` has
non-square discriminant `χ₂(y² - 4z) = -1` (hence irreducible with zero roots in `𝔽_p`). -/
abbrev IrredQuad (p : ℕ) [Fact p.Prime] :=
  { q : ZMod p × ZMod p // quadraticChar (ZMod p) (q.1 ^ 2 - 4 * q.2) = -1 }

noncomputable instance instFintypeIrredQuad (p : ℕ) [Fact p.Prime] : Fintype (IrredQuad p) := by
  classical exact Subtype.fintype _

/-- The monic quadratic polynomial `X² + yX + z ∈ 𝔽_p[X]` associated with `q = (y, z)`. -/
noncomputable def quadPoly {p : ℕ} [Fact p.Prime] (q : IrredQuad p) : Polynomial (ZMod p) :=
  Polynomial.X ^ 2 + Polynomial.C q.1.1 * Polynomial.X + Polynomial.C q.1.2

lemma quadPoly_natDegree {p : ℕ} [Fact p.Prime] (q : IrredQuad p) : (quadPoly q).natDegree = 2 := by
  unfold quadPoly
  have hCX : (Polynomial.C q.1.1 * Polynomial.X).natDegree ≤ 1 := by
    simpa [Polynomial.natDegree_C, Polynomial.natDegree_X] using
      (Polynomial.natDegree_mul_le (p := Polynomial.C q.1.1) (q := Polynomial.X))
  have hlt : (Polynomial.C q.1.1 * Polynomial.X + Polynomial.C q.1.2).natDegree <
      (Polynomial.X ^ 2 : Polynomial (ZMod p)).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt hCX (by decide)
    · rw [Polynomial.natDegree_C]; decide
  rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]

lemma quadPoly_monic {p : ℕ} [Fact p.Prime] (q : IrredQuad p) : (quadPoly q).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, quadPoly_natDegree]
  unfold quadPoly
  simp [Polynomial.coeff_X_pow]

lemma quadPoly_no_roots {p : ℕ} [Fact p.Prime] (q : IrredQuad p) (x : ZMod p) :
    (quadPoly q).eval x ≠ 0 := by
  intro hx
  unfold quadPoly at hx
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C] at hx
  have hsq : q.1.1 ^ 2 - 4 * q.1.2 = (2 * x + q.1.1) ^ 2 := by linear_combination -4 * hx
  have hchar := q.2
  rw [hsq] at hchar
  by_cases hz : 2 * x + q.1.1 = 0
  · rw [hz, zero_pow (by norm_num), MulChar.map_zero] at hchar
    omega
  · rw [sq, map_mul, ← sq, quadraticChar_sq_one hz] at hchar
    omega

lemma quadPoly_irreducible {p : ℕ} [Fact p.Prime] (q : IrredQuad p) : Irreducible (quadPoly q) := by
  have hdeg := quadPoly_natDegree q
  have hnotunit : ¬ IsUnit (quadPoly q) := fun hu => by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  refine ⟨hnotunit, fun g h hgh => ?_⟩
  by_contra hneither; push Not at hneither
  rcases hneither with ⟨hg_nu, hh_nu⟩
  have hf_ne : quadPoly q ≠ 0 := (quadPoly_monic q).ne_zero
  have hg_ne : g ≠ 0 := fun h0 => hf_ne (by rw [hgh, h0, zero_mul])
  have hh_ne : h ≠ 0 := fun h0 => hf_ne (by rw [hgh, h0, mul_zero])
  have hg_pos : 0 < g.natDegree := by
    by_contra h0
    have hd0 : g.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at hg_nu hg_ne
    have hc : g.coeff 0 ≠ 0 := fun h => hg_ne (by rw [h, map_zero])
    exact hg_nu (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc))
  have hh_pos : 0 < h.natDegree := by
    by_contra h0
    have hd0 : h.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at hh_nu hh_ne
    have hc : h.coeff 0 ≠ 0 := fun h => hh_ne (by rw [h, map_zero])
    exact hh_nu (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc))
  have hsum : g.natDegree + h.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul hg_ne hh_ne, ← hgh, hdeg]
  have hg1 : g.natDegree = 1 := by omega
  obtain ⟨r, hr⟩ := Polynomial.exists_root_of_degree_eq_one
    (by rw [Polynomial.degree_eq_natDegree hg_ne, hg1]; rfl)
  exact quadPoly_no_roots q r (by rw [hgh, Polynomial.eval_mul, Polynomial.IsRoot.def.mp hr, zero_mul])

lemma quadPoly_injective {p : ℕ} [Fact p.Prime] : Function.Injective (quadPoly (p := p)) := by
  intro q₁ q₂ h
  have h1 := congrArg (fun f : Polynomial (ZMod p) => f.coeff 1) h
  have h0 := congrArg (fun f : Polynomial (ZMod p) => f.coeff 0) h
  simp only [quadPoly, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C] at h1 h0
  apply Subtype.ext
  ext
  · simpa using h1
  · simpa using h0

/-- Exact count `|I_2(𝔽_p)| = p * (p - 1) / 2` for every odd prime `p ≥ 3`. -/
theorem card_irredQuad_eq {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) :
    Fintype.card (IrredQuad p) = p * (p - 1) / 2 := by
  classical
  have hodd : p % 2 = 1 := by
    rcases hp.out.eq_two_or_odd with h2 | hodd
    · omega
    · exact hodd
  have h4_ne : (4 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp (by simpa using h0)
    have hle : p ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
    have hp_eq3 : p = 3 := by omega
    rw [hp_eq3] at hdvd; norm_num at hdvd
  -- Count QNRs in `ZMod p` via Weil bound on `f = X` (`∑ d, χ(d) = 0`)
  let QNR := Finset.univ.filter (fun d : ZMod p => quadraticChar (ZMod p) d = -1)
  let QR := Finset.univ.filter (fun d : ZMod p => quadraticChar (ZMod p) d = 1)
  have hX_nsq : ¬ IsSquare (Polynomial.X : Polynomial (ZMod p)) := by
    rintro ⟨g, hg⟩
    have hg_ne : g ≠ 0 := fun h0 => Polynomial.X_ne_zero (by rw [hg, h0, zero_mul])
    have h1 := congrArg Polynomial.natDegree hg
    rw [Polynomial.natDegree_X, Polynomial.natDegree_mul hg_ne hg_ne] at h1
    omega
  have hsum0_C : ∑ d : ZMod p, (quadraticChar (ZMod p) d : ℂ) = 0 := by
    have hweil := RhoFloor.WeilCharSumEngine.norm_sum_quadraticChar_eval_le hp3
      (Polynomial.monic_X (R := ZMod p)) hX_nsq
    simp only [Polynomial.eval_X, Polynomial.natDegree_X, Nat.sub_self, Nat.cast_zero, zero_mul] at hweil
    exact norm_le_zero_iff.mp hweil
  have hsum0_Z : ∑ d : ZMod p, quadraticChar (ZMod p) d = 0 := by
    have hre := congrArg Complex.re hsum0_C
    rw [Complex.re_sum, Complex.zero_re] at hre
    have hcast : (∑ d : ZMod p, (quadraticChar (ZMod p) d : ℝ)) = 0 := by
      simpa using hre
    exact_mod_cast hcast
  have hpart_sum : ∑ d : ZMod p, quadraticChar (ZMod p) d = (QR.card : ℤ) - (QNR.card : ℤ) := by
    have hterm : ∀ d : ZMod p, quadraticChar (ZMod p) d =
        (if quadraticChar (ZMod p) d = 1 then (1 : ℤ) else 0) -
        (if quadraticChar (ZMod p) d = -1 then (1 : ℤ) else 0) := fun d => by
      by_cases hd0 : d = 0
      · subst hd0; rw [MulChar.map_zero]; decide
      · rcases sq_eq_one_iff.mp (quadraticChar_sq_one hd0) with h | h <;> simp [h]
    calc ∑ d : ZMod p, quadraticChar (ZMod p) d
        = ∑ d : ZMod p, ((if quadraticChar (ZMod p) d = 1 then (1 : ℤ) else 0) -
            (if quadraticChar (ZMod p) d = -1 then (1 : ℤ) else 0)) :=
          Finset.sum_congr rfl fun d _ => hterm d
      _ = (QR.card : ℤ) - (QNR.card : ℤ) := by
          rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
  have hpart_card : QR.card + QNR.card + 1 = p := by
    have hsum1 : ∑ _d : ZMod p, (1 : ℕ) = p := by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, mul_one]
    have hterm : ∀ d : ZMod p, (1 : ℕ) =
        (if quadraticChar (ZMod p) d = 1 then 1 else 0) +
        (if quadraticChar (ZMod p) d = -1 then 1 else 0) +
        (if d = 0 then 1 else 0) := fun d => by
      by_cases hd0 : d = 0
      · subst hd0; rw [MulChar.map_zero]; norm_num
      · rcases sq_eq_one_iff.mp (quadraticChar_sq_one hd0) with h | h <;> simp [h, hd0]
    have hzero_card : (Finset.univ.filter (fun d : ZMod p => d = 0)).card = 1 := by
      have : Finset.univ.filter (fun d : ZMod p => d = 0) = {0} := by ext d; simp
      rw [this, Finset.card_singleton]
    have hcalc : p = QR.card + QNR.card + 1 := by
      calc p = ∑ _d : ZMod p, (1 : ℕ) := hsum1.symm
        _ = ∑ d : ZMod p, ((if quadraticChar (ZMod p) d = 1 then 1 else 0) +
              (if quadraticChar (ZMod p) d = -1 then 1 else 0) +
              (if d = 0 then 1 else 0)) := Finset.sum_congr rfl fun d _ => hterm d
        _ = QR.card + QNR.card + 1 := by
            simp only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
            rw [hzero_card]
    omega
  have hQNR_card : QNR.card = (p - 1) / 2 := by omega
  -- Bijection `IrredQuad p ≃ ZMod p × {d // d ∈ QNR}`
  have heq_card : Fintype.card (IrredQuad p) = Fintype.card (ZMod p × { d : ZMod p // d ∈ QNR }) := by
    refine Fintype.card_congr
      { toFun := fun q => (q.1.1, ⟨q.1.1 ^ 2 - 4 * q.1.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩⟩)
        invFun := fun r => ⟨(r.1, (r.1 ^ 2 - r.2.1) * (4 : ZMod p)⁻¹), by
          have h4 : r.1 ^ 2 - 4 * ((r.1 ^ 2 - r.2.1) * (4 : ZMod p)⁻¹) = r.2.1 := by
            have : (4 : ZMod p) * ((r.1 ^ 2 - r.2.1) * (4 : ZMod p)⁻¹) = r.1 ^ 2 - r.2.1 := by
              rw [mul_comm (r.1 ^ 2 - r.2.1), ← mul_assoc, mul_inv_cancel₀ h4_ne, one_mul]
            rw [this]; ring
          rw [h4]; exact (Finset.mem_filter.mp r.2.2).2⟩
        left_inv := fun ⟨⟨y, z⟩, h⟩ => by
          apply Subtype.ext; ext
          · rfl
          · dsimp only
            have : y ^ 2 - (y ^ 2 - 4 * z) = 4 * z := by ring
            rw [this, mul_comm (4 : ZMod p), mul_assoc, mul_inv_cancel₀ h4_ne, mul_one]
        right_inv := fun ⟨y, ⟨d, hd⟩⟩ => by
          ext
          · rfl
          · dsimp only
            have : (4 : ZMod p) * ((y ^ 2 - d) * (4 : ZMod p)⁻¹) = y ^ 2 - d := by
              rw [mul_comm (y ^ 2 - d), ← mul_assoc, mul_inv_cancel₀ h4_ne, one_mul]
            rw [this]; ring }
  rw [heq_card, Fintype.card_prod, ZMod.card, Fintype.card_coe, hQNR_card]
  have heven : 2 ∣ p - 1 := by omega
  exact (Nat.mul_div_assoc p heven).symm

/-- **Explicit Superlogarithmic `𝔽₂` 3-Tensor CP-Rank Rigidity (`tensor3_quad_f2_cp_superlog_rigidity`):**
For EVERY prime `p ≥ 2 ^ B` (`B ≥ 64`) and EVERY `δ ∈ [0, 1/2)` with dyadic certificate `(u, v)`:
the explicit binary 3-tensor `T_quad^(3)[x, y, z] = 1[χ₂(x² + yx + z) = -1]` over `𝔽₂` has
CP-rank rigidity `> δ * p * (p*(p-1)/2) = Ω(δ * p³)` at CP-rank `Ω(log² p / log(1 / (1 - 2δ)))`! -/
theorem tensor3_quad_f2_cp_superlog_rigidity {p B u v : ℕ} [Fact p.Prime]
    (hp_B : 2 ^ B ≤ p) (hB64 : 64 ≤ B)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδhalf : δ < 1 / 2)
    (hu_pos : 0 < u) (hv_pos : 0 < v) (hdyadic : (1 : ℝ) ≤ (2 : ℝ) ^ v * (1 - 2 * δ) ^ u)
    (hBu : 48 * v ≤ B * u)
    (hDk_le : 4 * (2 * (B * u / (48 * v))) ≤ 2 ^ (B / 8)) :
    δ * ((p : ℝ) * ((p * (p - 1) / 2 : ℕ) : ℝ)) <
      (tensor3CPRigidity (tensor3QuadF2 p) ((B * u / (48 * v)) * (2 * B) - 1) : ℝ) := by
  have hp3 : 3 ≤ p := by
    have : 2 ^ 64 ≤ p := (Nat.pow_le_pow_right (by norm_num) hB64).trans hp_B
    omega
  have hK_eq : Fintype.card (IrredQuad p) = p * (p - 1) / 2 := card_irredQuad_eq hp3
  have hK_lo : 2 ^ (2 * B - 2) ≤ Fintype.card (IrredQuad p) := by
    rw [hK_eq]
    have hpm1 : 2 ^ (B - 1) ≤ p - 1 := by
      have h1 : 2 ^ (B - 1) + 1 ≤ 2 ^ B := by
        have hB1 : B = (B - 1) + 1 := by omega
        have hpos : 1 ≤ 2 ^ (B - 1) := Nat.one_le_pow (B - 1) 2 (by norm_num)
        conv_rhs => rw [hB1, pow_succ', two_mul]
        omega
      omega
    have hmul : 2 ^ (2 * B - 1) ≤ p * (p - 1) := by
      calc 2 ^ (2 * B - 1) = 2 ^ B * 2 ^ (B - 1) := by rw [← pow_add]; congr 1; omega
        _ ≤ p * (p - 1) := Nat.mul_le_mul hp_B hpm1
    have h2 : 2 ^ (2 * B - 2) * 2 = 2 ^ (2 * B - 1) := by
      rw [← pow_succ]; congr 1; omega
    exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by rw [h2]; exact hmul)
  have hK_hi : Fintype.card (IrredQuad p) ≤ p ^ 2 := by
    rw [hK_eq, sq]
    exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left p (Nat.sub_le p 1))
  have : Nonempty (IrredQuad p) := Fintype.card_pos_iff.mp (by
    have : 0 < 2 ^ (2 * B - 2) := by positivity
    omega)
  set q : ℕ := B * u / (48 * v)
  have hq_pos : 1 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  set k : ℕ := 2 * q
  set m : ℕ := 3 * k
  have hk_even : Even k := ⟨q, by omega⟩
  have hk_pos : 0 < k := by omega
  have h48vq : 48 * v * q ≤ B * u := by
    simpa only [mul_comm, q] using Nat.div_mul_le_self (B * u) (48 * v)
  have h24vk : 24 * (k * v) ≤ B * u := by
    calc 24 * (k * v) = 48 * v * q := by dsimp only [k]; ring
      _ ≤ B * u := h48vq
  have hk_le_2B8 : k ≤ 2 ^ (B / 8) := (Nat.le_mul_of_pos_left k (by norm_num : 1 ≤ 4)).trans hDk_le
  have hk_le_K : k ≤ Fintype.card (IrredQuad p) := by
    calc k ≤ 2 ^ (B / 8) := hk_le_2B8
      _ ≤ 2 ^ (2 * B - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ Fintype.card (IrredQuad p) := hK_lo
  have hcond_nat : k * (k - 1) * 2 ^ ((k * v + u - 1) / u) < 2 ^ (2 * B - 2) := by
    have hek_le : (k * v + u - 1) / u ≤ B / 24 + 1 := by
      have hle : k * v + u - 1 < (B / 24 + 2) * u := by
        have h2 : B < 24 * (B / 24 + 1) := by omega
        have h3 : B * u < 24 * ((B / 24 + 1) * u) := by
          calc B * u < 24 * (B / 24 + 1) * u := Nat.mul_lt_mul_of_pos_right h2 hu_pos
            _ = 24 * ((B / 24 + 1) * u) := by ring
        have hkv : k * v < (B / 24 + 1) * u := by omega
        have hexp : (B / 24 + 2) * u = (B / 24 + 1) * u + u := by ring
        omega
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hu_pos).mpr hle)
    have hkk : k * (k - 1) < 2 ^ (2 * (B / 8)) := by
      have h1 : k * (k - 1) < k * k := Nat.mul_lt_mul_of_pos_left (by omega) hk_pos
      have h2 : k * k ≤ 2 ^ (B / 8) * 2 ^ (B / 8) := Nat.mul_le_mul hk_le_2B8 hk_le_2B8
      rw [← pow_add, show B / 8 + B / 8 = 2 * (B / 8) by omega] at h2
      exact lt_of_lt_of_le h1 h2
    calc k * (k - 1) * 2 ^ ((k * v + u - 1) / u)
        < 2 ^ (2 * (B / 8)) * 2 ^ ((k * v + u - 1) / u) :=
          Nat.mul_lt_mul_of_pos_right hkk (by positivity)
      _ ≤ 2 ^ (2 * (B / 8)) * 2 ^ (B / 24 + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hek_le)
      _ = 2 ^ (2 * (B / 8) + (B / 24 + 1)) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (2 * B - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have htail_nat : 2 * k + 2 * m * (B / 8) ≤ k * 0 + B * (m - 2 * k) := by
    have hmk : m - 2 * k = k := by dsimp only [m]; omega
    rw [hmk, mul_zero, zero_add]
    have h6 : 2 * m * (B / 8) = 6 * k * (B / 8) := by dsimp only [m]; ring
    rw [h6]
    have hB8 : 6 * (B / 8) + 2 ≤ B := by omega
    calc 2 * k + 6 * k * (B / 8) = (6 * (B / 8) + 2) * k := by ring
      _ ≤ B * k := Nat.mul_le_mul_right k hB8
  have hrank_nat : (q * (2 * B) - 1) + 1 + 4 * m + (4 * m * k * v + u - 1) / u ≤
      k * ((2 * B - 2) - B / 8) := by
    have hsig_le : (4 * m * k * v + u - 1) / u ≤ q * B := by
      have hnum : 4 * m * k * v ≤ q * B * u := by
        calc 4 * m * k * v = q * (24 * (k * v)) := by dsimp only [m, k]; ring
          _ ≤ q * (B * u) := Nat.mul_le_mul_left q h24vk
          _ = q * B * u := by ring
      have hlt : 4 * m * k * v + u - 1 < (q * B + 1) * u := by
        have hexp : (q * B + 1) * u = q * B * u + u := by ring
        omega
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hu_pos).mpr hlt)
    have hqB_pos : 1 ≤ q * (2 * B) := Nat.mul_pos hq_pos (by omega)
    have hsub : q * (2 * B) - 1 + 1 = q * (2 * B) := Nat.sub_add_cancel hqB_pos
    have h4m : 4 * m = 24 * q := by dsimp only [m, k]; omega
    have hB_gap : 2 * B + 24 + B ≤ 2 * ((2 * B - 2) - B / 8) := by omega
    calc (q * (2 * B) - 1) + 1 + 4 * m + (4 * m * k * v + u - 1) / u
        ≤ q * (2 * B) + 24 * q + q * B := by omega
      _ = q * (2 * B + 24 + B) := by ring
      _ ≤ q * (2 * ((2 * B - 2) - B / 8)) := Nat.mul_le_mul_left q hB_gap
      _ = k * ((2 * B - 2) - B / 8) := by dsimp only [k]; ring
  have hmat := f2_weil_overlap_rigidity_of_dyadic_cert
    (polyLegendreMatrix p (quadPoly (p := p))) p δ 4 2 B (2 * B - 2) k m u v 0 (B / 8) (B / 8)
    (q * (2 * B) - 1) hp_B hK_lo hK_hi hδ0 hδhalf hu_pos hdyadic hk_even hk_pos hk_le_K
    (by dsimp only [m]; omega) (by simp; omega) hk_le_2B8 (by omega) hDk_le hcond_nat htail_nat hrank_nat
    (fun S₁ S₂ h1 h2 hne => by
      simpa using polyLegendreMatrix_overlap_le_of_no_roots hp3 (quadPoly (p := p)) 2
        quadPoly_monic quadPoly_natDegree quadPoly_irreducible quadPoly_injective quadPoly_no_roots
        h1 h2 hne)
  have hsub_eq : polyLegendreMatrix p (quadPoly (p := p)) =
      (flattening1 (tensor3QuadF2 p)).submatrix id Subtype.val := by
    ext x q
    simp [polyLegendreMatrix, quadPoly, flattening1, tensor3QuadF2]
  have hrig_le : matrixRigidity (polyLegendreMatrix p (quadPoly (p := p))) (q * (2 * B) - 1) ≤
      tensor3CPRigidity (tensor3QuadF2 p) (q * (2 * B) - 1) := by
    rw [hsub_eq]
    exact (matrixRigidity_submatrix_inj_le _ Subtype.val Subtype.val_injective _).trans
      (matrixRigidity_flattening1_le_cpRigidity _ _)
  have hrig_R : (matrixRigidity (polyLegendreMatrix p (quadPoly (p := p))) (q * (2 * B) - 1) : ℝ) ≤
      (tensor3CPRigidity (tensor3QuadF2 p) (q * (2 * B) - 1) : ℝ) := by exact_mod_cast hrig_le
  rw [ZMod.card, hK_eq] at hmat
  exact lt_of_lt_of_le hmat hrig_R

/-! ### 5.2 Exact Slice Orthonormality & Multiplicative Closure of `T_mul^(3)[x,y,z] = (-1)^Tr(xyz)` -/

/-- The 3-way trace-multiplication sign tensor `(-1)^{Tr_{F/𝔽₂}(x y z)}` over any finite field
`F` of characteristic `2`. -/
noncomputable def tensor3MulSign {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (x y z : F) : ℝ :=
  zmod2SignR (Algebra.trace (ZMod 2) F (x * y * z))

/-- Coordinatewise multiplicative closure of slices: `M_{z₁} ⊙ M_{z₂} = M_{z₁ + z₂}`. -/
theorem tensor3MulSign_coordwise_mul_closure {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (x y z₁ z₂ : F) :
    tensor3MulSign x y z₁ * tensor3MulSign x y z₂ = tensor3MulSign x y (z₁ + z₂) := by
  unfold tensor3MulSign
  rw [← zmod2SignR_add, ← map_add, mul_add]

/-- **Exact Slice Orthonormality of `T_mul^(3)` on `Fˣ × F`:**
For EVERY finite field `F` of characteristic `2`, the `|F|` slices `M_z` restricted to
`Fˣ × F` (dimension `(|F| - 1)|F|`) are **100% pairwise orthogonal**! -/
theorem tensor3MulSign_slices_exact_orthonormal {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod 2) F] (z₁ z₂ : F) :
    ∑ p : Fˣ × F, tensor3MulSign p.1.1 p.2 z₁ * tensor3MulSign p.1.1 p.2 z₂ =
      if z₁ = z₂ then (Fintype.card (Fˣ × F) : ℝ) else 0 := by
  have h2F : (2 : F) = 0 := by
    have h1 : (2 : F) = algebraMap (ZMod 2) F (2 : ZMod 2) :=
      (map_ofNat (algebraMap (ZMod 2) F) 2).symm
    rw [h1, show (2 : ZMod 2) = 0 by decide, map_zero]
  have hadd_self : ∀ a : F, a + a = 0 := fun a => by rw [← two_mul, h2F, zero_mul]
  simp_rw [tensor3MulSign_coordwise_mul_closure]
  by_cases heq : z₁ = z₂
  · subst heq
    rw [ite_eq_left rfl]
    simp_rw [tensor3MulSign, hadd_self, mul_zero, map_zero, zmod2SignR_zero]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  · rw [ite_eq_right heq]
    have hΔ_ne : z₁ + z₂ ≠ 0 := by
      intro h0; apply heq
      have : z₁ + (z₁ + z₂) = z₁ + 0 := congrArg (z₁ + ·) h0
      rw [← add_assoc, hadd_self, zero_add, add_zero] at this
      exact this.symm
    -- Obtain `u₀ : F` with `Tr(u₀) = 1` via `Algebra.trace_surjective`
    obtain ⟨u₀, hu₀⟩ := Algebra.trace_surjective (ZMod 2) F (1 : ZMod 2)
    have htr_sum_zero : ∑ u : F, zmod2SignR (Algebra.trace (ZMod 2) F u) = 0 := by
      have hshift : ∑ u : F, zmod2SignR (Algebra.trace (ZMod 2) F (u + u₀)) =
          ∑ u : F, zmod2SignR (Algebra.trace (ZMod 2) F u) :=
        Equiv.sum_comp (Equiv.addRight u₀) (fun u => zmod2SignR (Algebra.trace (ZMod 2) F u))
      have hneg : ∑ u : F, zmod2SignR (Algebra.trace (ZMod 2) F (u + u₀)) =
          -(∑ u : F, zmod2SignR (Algebra.trace (ZMod 2) F u)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [map_add, hu₀, zmod2SignR_add, zmod2SignR_one, mul_neg, mul_one]
      linarith
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun x _ => ?_
    have hc_ne : x.1 * (z₁ + z₂) ≠ 0 := mul_ne_zero x.ne_zero hΔ_ne
    have hbij : ∑ y : F, tensor3MulSign x.1 y (z₁ + z₂) =
        ∑ u : F, zmod2SignR (Algebra.trace (ZMod 2) F u) := by
      let e : F ≃ F := Equiv.mulLeft₀ (x.1 * (z₁ + z₂)) hc_ne
      calc ∑ y : F, tensor3MulSign x.1 y (z₁ + z₂)
          = ∑ y : F, zmod2SignR (Algebra.trace (ZMod 2) F (e y)) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            unfold tensor3MulSign; dsimp only [e]
            rw [Equiv.mulLeft₀_apply]
            congr 2; ring
        _ = ∑ u : F, zmod2SignR (Algebra.trace (ZMod 2) F u) :=
            Equiv.sum_comp e (fun u => zmod2SignR (Algebra.trace (ZMod 2) F u))
    rw [hbij, htr_sum_zero]

/-! ### 5.3 Slice-Rank-2 Output-Explosion Barrier (`C(N, 2) > 2²` for `N ≥ 4`) -/

/-- Explicit slice-rank-`2` binary 3-tensor `L[x, y, z] = δ_{x, 0} δ_{y, z} + δ_{y, 0} δ_{x, z}`. -/
def sliceRank2Tensor (N : ℕ) : Tensor3 (Fin N) (Fin N) (Fin N) (ZMod 2) :=
  fun x y z => (if x.val = 0 ∧ y = z then 1 else 0) + (if y.val = 0 ∧ x = z then 1 else 0)

/-- Mode-3 contraction of a 3-tensor by a vector `v : Fin N → ZMod 2`. -/
def contract3 {N : ℕ} (T : Tensor3 (Fin N) (Fin N) (Fin N) (ZMod 2)) (v : Fin N → ZMod 2) :
    Matrix (Fin N) (Fin N) (ZMod 2) :=
  fun x y => ∑ z : Fin N, T x y z * v z

/-- **Slice-Rank-2 Output-Explosion Barrier (`sliceRank2_mode3_image_card_ge_choose`):**
Even though `sliceRank2Tensor N` has slice rank `2`, contracting mode `3` against weight-`2`
binary probes `1_S` (`|S| = 2`) yields `C(N, 2)` **pairwise distinct** output matrices
(`> 2² = 4` for all `N ≥ 4`), breaking Alman's `M ≤ 2^r` output-cardinality gear! -/
theorem sliceRank2_mode3_image_card_ge_choose {N : ℕ} (hN : 4 ≤ N) :
    ((Finset.powersetCard 2 (Finset.univ : Finset (Fin N))).image
      (fun S => contract3 (sliceRank2Tensor N) (subsetVec S))).card = N.choose 2 ∧
    2 ^ 2 < N.choose 2 := by
  have hNpos : 0 < N := by omega
  let z0 : Fin N := ⟨0, hNpos⟩
  have hinj : Set.InjOn (fun S : Finset (Fin N) => contract3 (sliceRank2Tensor N) (subsetVec S))
      (Finset.powersetCard 2 (Finset.univ : Finset (Fin N)) : Set (Finset (Fin N))) := by
    intro S₁ hS₁ S₂ hS₂ hEq
    have hcard₁ : S₁.card = 2 := (Finset.mem_powersetCard.mp hS₁).2
    have hcard₂ : S₂.card = 2 := (Finset.mem_powersetCard.mp hS₂).2
    have hrow0 : ∀ (S : Finset (Fin N)) (y : Fin N), y ≠ z0 →
        contract3 (sliceRank2Tensor N) (subsetVec S) z0 y = if y ∈ S then 1 else 0 := fun S y hy => by
      have hy0 : y.val ≠ 0 := fun h => hy (Fin.ext h)
      unfold contract3 sliceRank2Tensor subsetVec
      rw [Finset.sum_eq_single y]
      · simp [z0, hy0]
      · intro z _ hzy
        have hne : y ≠ z := hzy.symm
        simp [z0, hy0, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hmem_ne0 : ∀ y : Fin N, y ≠ z0 → (y ∈ S₁ ↔ y ∈ S₂) := fun y hy => by
      have h1 := congrFun (congrFun hEq z0) y
      dsimp only at h1
      rw [hrow0 S₁ y hy, hrow0 S₂ y hy] at h1
      by_cases h1m : y ∈ S₁ <;> by_cases h2m : y ∈ S₂ <;> simp [h1m, h2m] at h1 ⊢
    have herase : S₁.erase z0 = S₂.erase z0 := by
      ext y
      simp only [Finset.mem_erase]
      exact ⟨fun ⟨hy, hm⟩ => ⟨hy, (hmem_ne0 y hy).mp hm⟩,
             fun ⟨hy, hm⟩ => ⟨hy, (hmem_ne0 y hy).mpr hm⟩⟩
    have h0_iff : z0 ∈ S₁ ↔ z0 ∈ S₂ := by
      constructor <;> intro h0
      · by_contra hnot
        have hc1 : (S₁.erase z0).card = 1 := by rw [Finset.card_erase_of_mem h0, hcard₁]
        have hc2 : (S₂.erase z0).card = 2 := by rw [Finset.erase_eq_of_notMem hnot, hcard₂]
        rw [herase] at hc1; omega
      · by_contra hnot
        have hc1 : (S₁.erase z0).card = 2 := by rw [Finset.erase_eq_of_notMem hnot, hcard₁]
        have hc2 : (S₂.erase z0).card = 1 := by rw [Finset.card_erase_of_mem h0, hcard₂]
        rw [herase] at hc1; omega
    ext y
    by_cases hy : y = z0
    · subst hy; exact h0_iff
    · exact hmem_ne0 y hy
  refine ⟨?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · rw [Nat.choose_two_right]
    have h12 : 12 ≤ N * (N - 1) := by
      have h3 : 3 ≤ N - 1 := by omega
      exact (by norm_num : 12 = 4 * 3).le.trans (Nat.mul_le_mul hN h3)
    omega

end Section5ThreeTensors

/-! ## Section 6: Unconditional Welch + Collision Quadratic Ceiling, `𝔽₂` Falsifications,
& `openai/math` [177] Bounded-Degree `𝔽₂` Coboundary Expander Rigidity Barrier -/

section Section6BarriersAndFalsifications

/-! ### 6.1 Unconditional Welch + Support-Collision Quadratic Ceiling (`O(log² N / δ)`) -/

/-- **Welch Second-Moment Lower Bound (`welch_second_moment_lower_bound`):**
For ANY finite nonempty index set `Ω`, ambient dimension `D = |ι|`, and unit-norm vectors
`p : Ω → ι → ℂ`, the average squared pairwise overlap is unconditionally at least `1 / D`. -/
theorem welch_second_moment_lower_bound {Ω ι : Type*} [Fintype Ω] [Nonempty Ω]
    [Fintype ι] [Nonempty ι] (p : Ω → ι → ℂ) (hp : ∀ α, cNormSq (p α) = 1) :
    (1 : ℝ) / (Fintype.card ι : ℝ) ≤
      (∑ α : Ω, ∑ β : Ω, ‖cInner (p α) (p β)‖ ^ 2) / ((Fintype.card Ω : ℝ) ^ 2) := by
  have hD_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  -- Gram matrix `G x y = ∑ α, conj(p α x) * p α y`
  let G : ι → ι → ℂ := fun x y => ∑ α : Ω, starRingEnd ℂ (p α x) * p α y
  -- Identity: `∑ α, ∑ β, ‖⟨p α, p β⟩‖² = ∑ x, ∑ y, ‖G x y‖²`
  have hgram_eq : ((∑ α : Ω, ∑ β : Ω, ‖cInner (p α) (p β)‖ ^ 2 : ℝ) : ℂ) =
      ((∑ x : ι, ∑ y : ι, ‖G x y‖ ^ 2 : ℝ) : ℂ) := by
    have hnormC : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := fun z => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [Complex.ofReal_sum, hnormC]
    have hL : ∑ α : Ω, ∑ β : Ω, cInner (p α) (p β) * starRingEnd ℂ (cInner (p α) (p β)) =
        ∑ α : Ω, ∑ β : Ω, ∑ x : ι, ∑ y : ι,
          (starRingEnd ℂ (p α x) * p α y) * (p β x * starRingEnd ℂ (p β y)) := by
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      unfold cInner
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      ring
    have hR : ∑ x : ι, ∑ y : ι, G x y * starRingEnd ℂ (G x y) =
        ∑ x : ι, ∑ y : ι, ∑ α : Ω, ∑ β : Ω,
          (starRingEnd ℂ (p α x) * p α y) * (p β x * starRingEnd ℂ (p β y)) := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      dsimp only [G]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    rw [hL, hR]
    -- Swap `(α, β)` with `(x, y)` via product sums
    have hprodL :
        (∑ α : Ω, ∑ β : Ω, ∑ x : ι, ∑ y : ι,
          (starRingEnd ℂ (p α x) * p α y) * (p β x * starRingEnd ℂ (p β y))) =
        ∑ q : Ω × Ω, ∑ r : ι × ι,
          (starRingEnd ℂ (p q.1 r.1) * p q.1 r.2) * (p q.2 r.1 * starRingEnd ℂ (p q.2 r.2)) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      exact (Fintype.sum_prod_type (fun r : ι × ι =>
        (starRingEnd ℂ (p α r.1) * p α r.2) * (p β r.1 * starRingEnd ℂ (p β r.2)))).symm
    have hprodR :
        (∑ x : ι, ∑ y : ι, ∑ α : Ω, ∑ β : Ω,
          (starRingEnd ℂ (p α x) * p α y) * (p β x * starRingEnd ℂ (p β y))) =
        ∑ r : ι × ι, ∑ q : Ω × Ω,
          (starRingEnd ℂ (p q.1 r.1) * p q.1 r.2) * (p q.2 r.1 * starRingEnd ℂ (p q.2 r.2)) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      exact (Fintype.sum_prod_type (fun q : Ω × Ω =>
        (starRingEnd ℂ (p q.1 x) * p q.1 y) * (p q.2 x * starRingEnd ℂ (p q.2 y)))).symm
    rw [hprodL, hprodR, Finset.sum_comm]
  have hgram_real : ∑ α : Ω, ∑ β : Ω, ‖cInner (p α) (p β)‖ ^ 2 =
      ∑ x : ι, ∑ y : ι, ‖G x y‖ ^ 2 := Complex.ofReal_injective hgram_eq
  -- Drop off-diagonal terms `x ≠ y`
  have hdiag_le : ∑ x : ι, ‖G x x‖ ^ 2 ≤ ∑ x : ι, ∑ y : ι, ‖G x y‖ ^ 2 := by
    refine Finset.sum_le_sum fun x _ => ?_
    exact Finset.single_le_sum (fun y _ => sq_nonneg ‖G x y‖) (Finset.mem_univ x)
  -- Diagonal `‖G x x‖ = ∑ α, ‖p α x‖²`
  have hdiag_val : ∀ x : ι, ‖G x x‖ = ∑ α : Ω, ‖p α x‖ ^ 2 := fun x => by
    have hGxx : G x x = ((∑ α : Ω, ‖p α x‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [G]
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hGxx, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun α _ => sq_nonneg _)]
  have htrace : ∑ x : ι, (∑ α : Ω, ‖p α x‖ ^ 2) = (Fintype.card Ω : ℝ) := by
    rw [Finset.sum_comm]
    calc ∑ α : Ω, ∑ x : ι, ‖p α x‖ ^ 2
        = ∑ α : Ω, cNormSq (p α) := rfl
      _ = ∑ _α : Ω, (1 : ℝ) := Finset.sum_congr rfl fun α _ => hp α
      _ = (Fintype.card Ω : ℝ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hcs := finset_sq_sum_le_card_mul_sum_sq (Finset.univ : Finset ι) (fun x => ∑ α : Ω, ‖p α x‖ ^ 2)
  rw [Finset.card_univ, htrace] at hcs
  simp_rw [← hdiag_val] at hcs
  rw [div_le_div_iff₀ hD_pos (sq_pos_of_pos hΩ_pos), one_mul, hgram_real]
  calc (Fintype.card Ω : ℝ) ^ 2
      ≤ (Fintype.card ι : ℝ) * ∑ x : ι, ‖G x x‖ ^ 2 := hcs
    _ ≤ (Fintype.card ι : ℝ) * ∑ x : ι, ∑ y : ι, ‖G x y‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hdiag_le hD_pos.le
    _ = (∑ x : ι, ∑ y : ι, ‖G x y‖ ^ 2) * (Fintype.card ι : ℝ) := mul_comm _ _

/-- **Welch `2t`-th Moment Lower Bound (`welch_even_moment_lower_bound`):**
For every even moment `s = 2 * t` (`t ≥ 1`), any upper bound `max_ov` on
`max_γ E_β [‖⟨p_γ, p_β⟩‖^(2t)]` must satisfy `max_ov ≥ (1 / D)^t`. -/
theorem welch_even_moment_lower_bound {Ω ι : Type*} [Fintype Ω] [Nonempty Ω]
    [Fintype ι] [Nonempty ι] (p : Ω → ι → ℂ) (hp : ∀ α, cNormSq (p α) = 1)
    {t : ℕ} {max_ov : ℝ}
    (hmax : ∀ γ : Ω, (∑ β : Ω, ‖cInner (p γ) (p β)‖ ^ (2 * t)) / (Fintype.card Ω : ℝ) ≤ max_ov) :
    ((1 : ℝ) / (Fintype.card ι : ℝ)) ^ t ≤ max_ov := by
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hwelch := welch_second_moment_lower_bound p hp
  have hjensen := avg_pow_le_avg_pow_of_nonneg (Ω := Ω × Ω) t
    (fun q : Ω × Ω => ‖cInner (p q.1) (p q.2)‖ ^ 2) (fun _ => sq_nonneg _)
  have hcard_prod : (Fintype.card (Ω × Ω) : ℝ) = (Fintype.card Ω : ℝ) ^ 2 := by
    rw [Fintype.card_prod, Nat.cast_mul, sq]
  rw [hcard_prod, Fintype.sum_prod_type, Fintype.sum_prod_type] at hjensen
  have havg_le : (∑ α : Ω, ∑ β : Ω, (‖cInner (p α) (p β)‖ ^ 2) ^ t) / ((Fintype.card Ω : ℝ) ^ 2) ≤ max_ov := by
    have hsum : ∑ α : Ω, ∑ β : Ω, (‖cInner (p α) (p β)‖ ^ 2) ^ t ≤
        (Fintype.card Ω : ℝ) ^ 2 * max_ov := by
      have hrow : ∀ α : Ω, ∑ β : Ω, (‖cInner (p α) (p β)‖ ^ 2) ^ t ≤ (Fintype.card Ω : ℝ) * max_ov := fun α => by
        have h1 := (div_le_iff₀ hΩ_pos).mp (hmax α)
        simp_rw [← pow_mul]
        linarith
      calc ∑ α : Ω, ∑ β : Ω, (‖cInner (p α) (p β)‖ ^ 2) ^ t
          ≤ ∑ _α : Ω, ((Fintype.card Ω : ℝ) * max_ov) := Finset.sum_le_sum fun α _ => hrow α
        _ = (Fintype.card Ω : ℝ) ^ 2 * max_ov := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    rw [div_le_iff₀ (sq_pos_of_pos hΩ_pos), mul_comm]; exact hsum
  calc ((1 : ℝ) / (Fintype.card ι : ℝ)) ^ t
      ≤ ((∑ α : Ω, ∑ β : Ω, ‖cInner (p α) (p β)‖ ^ 2) / ((Fintype.card Ω : ℝ) ^ 2)) ^ t :=
        pow_le_pow_left₀ (by positivity) hwelch t
    _ ≤ (∑ α : Ω, ∑ β : Ω, (‖cInner (p α) (p β)‖ ^ 2) ^ t) / ((Fintype.card Ω : ℝ) ^ 2) := hjensen
    _ ≤ max_ov := havg_le

/-- **Support-Collision Lower Bound (`support_collision_lower_bound`):**
The diagonal term `β = γ` alone forces `E_β [‖⟨p_γ, p_β⟩‖^s] ≥ 1 / |Ω|` for every unit vector `p_γ`. -/
theorem support_collision_lower_bound {Ω ι : Type*} [Fintype Ω] [Nonempty Ω]
    [Fintype ι] (p : Ω → ι → ℂ) (hp : ∀ α, cNormSq (p α) = 1) (γ : Ω) (s : ℕ) :
    (1 : ℝ) / (Fintype.card Ω : ℝ) ≤
      (∑ β : Ω, ‖cInner (p γ) (p β)‖ ^ s) / (Fintype.card Ω : ℝ) := by
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hself : ‖cInner (p γ) (p γ)‖ ^ s = 1 := by
    rw [cInner_self_eq_cNormSq, hp γ, Complex.ofReal_one, norm_one, one_pow]
  have hle : (1 : ℝ) ≤ ∑ β : Ω, ‖cInner (p γ) (p β)‖ ^ s := by
    rw [← hself]
    exact Finset.single_le_sum (f := fun β : Ω => ‖cInner (p γ) (p β)‖ ^ s)
      (fun β _ => pow_nonneg (norm_nonneg _) s) (Finset.mem_univ γ)
  exact div_le_div_of_nonneg_right hle hΩ_pos.le

/-- **Unconditional Welch + Support-Collision Quadratic Ceiling (`alman_lemma2_ksparse_quadratic_ceiling`):**
For ANY `k`-sparse probe space `Ω` (`|Ω| ≤ S^k`) in ambient dimension `D`, ANY signal bound
`0 < b ≤ exp(-γ k)` (`γ > 0`), and ANY even moment `s = 2t`, the maximum output-cardinality
lower bound `M_cert := b^(4t) / max_ov` certifiable by Alman's Lemma 2 is trapped by TWO jaws:
1. **Welch Jaw**: `M_cert > 1` forces **`k < (log D) / (4 γ)`** (`O(log N / δ)` for matrices),
2. **Collision Jaw**: `log M_cert ≤ k * log S < (log D * log S) / (4 γ)` — unconditionally capping
   Alman's Lemma 2 engine at **`O(log² N / δ)` for matrices** (`D = N, S = |A|·N`) and
   **`O(a (m - a) log² N / δ)` for `m`-way tensors** (`D = N^{m-a}, S = |A|·N^a`), NEVER `N^ε`
   and NEVER `(log N)^m`! -/
theorem alman_lemma2_ksparse_quadratic_ceiling {Ω ι : Type*} [Fintype Ω] [Nonempty Ω]
    [Fintype ι] [Nonempty ι] (p : Ω → ι → ℂ) (hp : ∀ α, cNormSq (p α) = 1)
    {k t : ℕ} {S γ b max_ov : ℝ}
    (hΩ_le : (Fintype.card Ω : ℝ) ≤ S ^ k)
    (hγ : 0 < γ) (hb_pos : 0 < b) (hb_le : b ≤ Real.exp (-γ * (k : ℝ)))
    (hmax : ∀ γ_p : Ω, (∑ β : Ω, ‖cInner (p γ_p) (p β)‖ ^ (2 * t)) / (Fintype.card Ω : ℝ) ≤ max_ov)
    (hnontriv : 1 < b ^ (2 * (2 * t)) / max_ov) :
    (k : ℝ) < Real.log (Fintype.card ι : ℝ) / (4 * γ) ∧
    Real.log (b ^ (2 * (2 * t)) / max_ov) <
      (Real.log (Fintype.card ι : ℝ) * Real.log S) / (4 * γ) := by
  have hD_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hwelch : ((1 : ℝ) / (Fintype.card ι : ℝ)) ^ t ≤ max_ov :=
    welch_even_moment_lower_bound p hp hmax
  obtain ⟨γ₀⟩ := ‹Nonempty Ω›
  have hcoll : (1 : ℝ) / (Fintype.card Ω : ℝ) ≤ max_ov :=
    (support_collision_lower_bound p hp γ₀ (2 * t)).trans (hmax γ₀)
  have hmax_pos : 0 < max_ov := lt_of_lt_of_le (by positivity) hcoll
  -- Jaw 1: `b^(4t) > max_ov ≥ (1/D)^t` → `b^4 > 1/D` → `exp(-4γk) > 1/D` → `k < log(D) / (4γ)`
  have hb4t_gt : ((1 : ℝ) / (Fintype.card ι : ℝ)) ^ t < b ^ (2 * (2 * t)) := by
    have h1 : max_ov < b ^ (2 * (2 * t)) := (one_lt_div hmax_pos).mp hnontriv
    linarith
  have hb4_gt : (1 : ℝ) / (Fintype.card ι : ℝ) < b ^ 4 := by
    by_contra hle; push Not at hle
    have hpow : (b ^ 4) ^ t ≤ ((1 : ℝ) / (Fintype.card ι : ℝ)) ^ t :=
      pow_le_pow_left₀ (by positivity) hle t
    rw [← pow_mul, show 4 * t = 2 * (2 * t) by ring] at hpow
    linarith
  have hexp_gt : (1 : ℝ) / (Fintype.card ι : ℝ) < Real.exp (-4 * γ * (k : ℝ)) := by
    have h1 : b ^ 4 ≤ (Real.exp (-γ * (k : ℝ))) ^ 4 := pow_le_pow_left₀ hb_pos.le hb_le 4
    have h2 : (Real.exp (-γ * (k : ℝ))) ^ 4 = Real.exp (-4 * γ * (k : ℝ)) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    linarith
  have hk_lt : (k : ℝ) < Real.log (Fintype.card ι : ℝ) / (4 * γ) := by
    have hlog := Real.log_lt_log (by positivity) hexp_gt
    rw [Real.log_div (by norm_num) hD_pos.ne', Real.log_one, zero_sub, Real.log_exp] at hlog
    rw [lt_div_iff₀ (by positivity)]
    linarith
  -- Jaw 2: `b ≤ 1` (`-γ k ≤ 0`), so `b^(4t) / max_ov ≤ 1 / max_ov ≤ |Ω| ≤ S^k`
  have hb_le_one : b ≤ 1 := by
    have hnonpos : -γ * (k : ℝ) ≤ 0 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
    exact hb_le.trans (Real.exp_le_one_iff.mpr hnonpos)
  have hM_le_Sk : b ^ (2 * (2 * t)) / max_ov ≤ S ^ k := by
    have hbpow_le : b ^ (2 * (2 * t)) ≤ 1 := pow_le_one₀ hb_pos.le hb_le_one
    have hinv_le : (1 : ℝ) / max_ov ≤ (Fintype.card Ω : ℝ) := by
      rw [div_le_iff₀ hmax_pos]
      have h1 := (div_le_iff₀ hΩ_pos).mp hcoll
      linarith
    calc b ^ (2 * (2 * t)) / max_ov ≤ 1 / max_ov := div_le_div_of_nonneg_right hbpow_le hmax_pos.le
      _ ≤ (Fintype.card Ω : ℝ) := hinv_le
      _ ≤ S ^ k := hΩ_le
  have hM_pos : 0 < b ^ (2 * (2 * t)) / max_ov := by positivity
  have hlogM_le : Real.log (b ^ (2 * (2 * t)) / max_ov) ≤ (k : ℝ) * Real.log S := by
    calc Real.log (b ^ (2 * (2 * t)) / max_ov)
        ≤ Real.log (S ^ k) := Real.log_le_log hM_pos hM_le_Sk
      _ = (k : ℝ) * Real.log S := Real.log_pow S k
  have hlogM_lt : Real.log (b ^ (2 * (2 * t)) / max_ov) <
      (Real.log (Fintype.card ι : ℝ) * Real.log S) / (4 * γ) := by
    have hlogS_pos : 0 < Real.log S := by
      have h1 : 0 < Real.log (b ^ (2 * (2 * t)) / max_ov) := Real.log_pos hnontriv
      by_contra hle; push Not at hle
      have : (k : ℝ) * Real.log S ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) hle
      linarith
    have hmul := mul_lt_mul_of_pos_right hk_lt hlogS_pos
    rw [div_mul_eq_mul_div] at hmul
    linarith
  exact ⟨hk_lt, hlogM_lt⟩

/-! ### 6.2 Exact `𝔽₂` Falsification Theorems (`H_n mod 2`, `IP_n`, `DISJ_n`) -/

/-- `H_n mod 2` is the all-`1` matrix over `𝔽₂` (`(-1)^⟨x,y⟩ ≡ 1 mod 2`). -/
def walshHadamardF2 (n : ℕ) : Matrix (G n) (G n) (ZMod 2) := fun _ _ => 1

/-- `walshHadamardF2` collapses completely to `𝔽₂`-rank `≤ 1` (in fact `= 1`). -/
theorem walshHadamardF2_rank_le_one (n : ℕ) : (walshHadamardF2 n).rank ≤ 1 := by
  have hsub : LinearMap.range (walshHadamardF2 n).mulVecLin ≤
      Submodule.span (ZMod 2) {(fun _ : G n => (1 : ZMod 2))} := by
    rintro _ ⟨v, rfl⟩
    have heq : (walshHadamardF2 n).mulVecLin v = (∑ y : G n, v y) • (fun _ : G n => (1 : ZMod 2)) := by
      ext x; simp [Matrix.mulVec, dotProduct, walshHadamardF2]
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  unfold Matrix.rank
  classical
  calc Module.finrank (ZMod 2) (LinearMap.range (walshHadamardF2 n).mulVecLin)
      ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {(fun _ : G n => (1 : ZMod 2))}) :=
        Submodule.finrank_mono hsub
    _ ≤ ({(fun _ : G n => (1 : ZMod 2))} : Set (G n → ZMod 2)).toFinset.card :=
        finrank_span_le_card _
    _ = 1 := by simp

/-- Binary inner-product matrix `IP_n[x, y] = ⟨x, y⟩ mod 2`. -/
def innerProductF2 (n : ℕ) : Matrix (G n) (G n) (ZMod 2) := fun x y => dotF2 x y

/-- `IP_n` has `𝔽₂`-rank `≤ n = log₂ N` (NOT `2^n`!), hence trivial zero rigidity at `r = log₂ N`. -/
theorem innerProductF2_rank_le_n (n : ℕ) : (innerProductF2 n).rank ≤ n := by
  let basisCols : Fin n → (G n → ZMod 2) := fun i x => x i
  have hsub : LinearMap.range (innerProductF2 n).mulVecLin ≤ Submodule.span (ZMod 2) (Set.range basisCols) := by
    rintro _ ⟨v, rfl⟩
    have heq : (innerProductF2 n).mulVecLin v = ∑ i : Fin n, (∑ y : G n, y i * v y) • basisCols i := by
      ext x
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, innerProductF2, dotF2,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisCols, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [heq]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  unfold Matrix.rank
  classical
  have hfin : (Set.range basisCols).toFinset.card ≤ n := by
    have heq : (Set.range basisCols).toFinset = Finset.univ.image basisCols := by ext w; simp
    rw [heq]
    calc (Finset.univ.image basisCols).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := Fintype.card_fin n
  calc Module.finrank (ZMod 2) (LinearMap.range (innerProductF2 n).mulVecLin)
      ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range basisCols)) :=
        Submodule.finrank_mono hsub
    _ ≤ (Set.range basisCols).toFinset.card := finrank_span_le_card (Set.range basisCols)
    _ ≤ n := hfin

/-- Set-disjointness matrix `DISJ_n[x, y] = 1` iff `x` and `y` have disjoint supports. -/
def disjointnessF2 (n : ℕ) : Matrix (G n) (G n) (ZMod 2) :=
  fun x y => if ∀ i : Fin n, ¬ (x i = 1 ∧ y i = 1) then 1 else 0

/-- `DISJ_n` has exact support size `3^n = N^{log₂ 3} = o(N²)`, hence trivial rank-`0` rigidity `≤ 3^n`! -/
theorem disjointnessF2_nnz_eq_three_pow (n : ℕ) : matNnz (disjointnessF2 n) = 3 ^ n := by
  classical
  unfold matNnz disjointnessF2
  trans (Finset.univ.filter (fun p : G n × G n => ∀ i : Fin n, ¬ (p.1 i = 1 ∧ p.2 i = 1))).card
  · rw [Finset.card_filter, Finset.card_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : ∀ i : Fin n, ¬ (p.1 i = 1 ∧ p.2 i = 1)
    · have hne : (if ∀ i : Fin n, ¬ (p.1 i = 1 ∧ p.2 i = 1) then (1 : ZMod 2) else 0) ≠ 0 := by
        rw [ite_eq_left h]; decide
      rw [ite_eq_left hne, ite_eq_left h]
    · have heq : ¬ ((if ∀ i : Fin n, ¬ (p.1 i = 1 ∧ p.2 i = 1) then (1 : ZMod 2) else 0) ≠ 0) := by
        rw [ite_eq_right h]; simp
      rw [ite_eq_right heq, ite_eq_right h]
  · -- Bijection onto `Fin n → Fin 3`: `(0,0) ↔ 0, (0,1) ↔ 1, (1,0) ↔ 2`
    have hcard : (Finset.univ.filter (fun p : G n × G n =>
        ∀ i : Fin n, ¬ (p.1 i = 1 ∧ p.2 i = 1))).card = Fintype.card (Fin n → Fin 3) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij
        (fun (p : G n × G n) _ (i : Fin n) =>
          if p.1 i = 0 then (if p.2 i = 0 then (0 : Fin 3) else 1) else 2) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ hp₁ p₂ hp₂ hEq
        have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        ext i
        · have hi := congrFun hEq i
          rcases zmod2_eq_zero_or_one (p₁.1 i) with ha₁ | ha₁ <;>
            rcases zmod2_eq_zero_or_one (p₁.2 i) with hb₁ | hb₁ <;>
            rcases zmod2_eq_zero_or_one (p₂.1 i) with ha₂ | ha₂ <;>
            rcases zmod2_eq_zero_or_one (p₂.2 i) with hb₂ | hb₂ <;>
            simp [ha₁, hb₁, ha₂, hb₂] at hi ⊢
        · have hi := congrFun hEq i
          have hn1 := h1 i
          have hn2 := h2 i
          rcases zmod2_eq_zero_or_one (p₁.1 i) with ha₁ | ha₁ <;>
            rcases zmod2_eq_zero_or_one (p₁.2 i) with hb₁ | hb₁ <;>
            rcases zmod2_eq_zero_or_one (p₂.1 i) with ha₂ | ha₂ <;>
            rcases zmod2_eq_zero_or_one (p₂.2 i) with hb₂ | hb₂ <;>
            simp [ha₁, hb₁, ha₂, hb₂] at hi hn1 hn2 ⊢
      · intro f _
        have hfin3 : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2 := fun c => by
          rcases c with ⟨v, hv⟩
          have : v = 0 ∨ v = 1 ∨ v = 2 := by omega
          rcases this with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        refine ⟨(fun i => if f i = 2 then 1 else 0, fun i => if f i = 1 then 1 else 0),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩, ?_⟩
        · dsimp only; rcases hfin3 (f i) with h | h | h <;> simp [h]
        · funext i; dsimp only; rcases hfin3 (f i) with h | h | h <;> simp [h]
    rw [hcard, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

theorem disjointnessF2_rigidity_zero_le (n : ℕ) : matrixRigidity (disjointnessF2 n) 0 ≤ 3 ^ n := by
  rw [← disjointnessF2_nnz_eq_three_pow]
  exact matrixRigidity_zero_le_nnz (disjointnessF2 n)

/-! ### 6.3 `openai/math` Manuscript 177 Bounded-Degree `𝔽₂` Coboundary Expander Rigidity Barrier -/

/-- Finite abstract simplicial complex, matching `OAI.CoboundaryExpanders.Complex` (Manuscript 177)
verbatim. -/
structure SimplicialComplex where
  vertexCount : ℕ
  faces : Finset (Finset (Fin vertexCount))
  empty_mem : ∅ ∈ faces
  downward : ∀ {σ τ}, σ ∈ faces → τ ⊆ σ → τ ∈ faces
  vertex_mem : ∀ v, {v} ∈ faces

namespace SimplicialComplex

/-- Faces of dimension `i` (cardinality `i + 1`). -/
def facesOf (X : SimplicialComplex) (i : ℕ) : Finset (Finset (Fin X.vertexCount)) :=
  X.faces.filter (fun σ => σ.card = i + 1)

/-- Type of `i`-dimensional faces of `X`. -/
abbrev Face (X : SimplicialComplex) (i : ℕ) := { σ // σ ∈ X.facesOf i }

noncomputable instance (X : SimplicialComplex) (i : ℕ) : Fintype (X.Face i) := Subtype.fintype _
noncomputable instance (X : SimplicialComplex) (i : ℕ) : DecidableEq (X.Face i) := Classical.decEq _

/-- Exact purity in dimension `s` (matching `OAI.CoboundaryExpanders.Complex.Pure`). -/
def Pure (X : SimplicialComplex) (s : ℕ) : Prop :=
  (X.facesOf s).Nonempty ∧ ∀ σ ∈ X.faces, ∃ τ ∈ X.facesOf s, σ ⊆ τ

/-- `𝔽₂`-valued `i`-cochains on `X`. -/
abbrev Cochain (X : SimplicialComplex) (i : ℕ) := X.Face i → ZMod 2

/-- Normalized top-face incidence weight (matching `OAI.CoboundaryExpanders.Complex.weight`). -/
noncomputable def weight (X : SimplicialComplex) (s i : ℕ) (σ : X.Face i) : ℝ :=
  (((X.facesOf s).filter (fun τ => σ.val ⊆ τ)).card : ℝ) /
    ((Nat.choose (s + 1) (i + 1) : ℝ) * (X.facesOf s).card)

/-- Weighted support norm on `i`-cochains (matching `OAI.CoboundaryExpanders.Complex.norm`). -/
noncomputable def norm (X : SimplicialComplex) (s i : ℕ) (f : X.Cochain i) : ℝ :=
  ∑ σ : X.Face i, if f σ ≠ 0 then X.weight s i σ else 0

/-- Simplicial coboundary operator `δ_i : C^i(X; 𝔽₂) → C^{i+1}(X; 𝔽₂)`. -/
noncomputable def coboundary (X : SimplicialComplex) (i : ℕ) (f : X.Cochain i) : X.Cochain (i + 1) :=
  fun τ => ∑ σ : X.Face i, if σ.val ⊆ τ.val then f σ else 0

/-- Subspace of `i`-coboundaries (`B^0` = constant cochains, `B^{i+1} = im δ_i`). -/
noncomputable def coboundaries (X : SimplicialComplex) : (i : ℕ) → Set (X.Cochain i)
  | 0 => { f | ∃ c : ZMod 2, f = fun _ => c }
  | i + 1 => Set.range (X.coboundary i)

/-- Distance to a set of cochains in the weighted support norm. -/
noncomputable def distance (X : SimplicialComplex) (s i : ℕ) (f : X.Cochain i)
    (A : Set (X.Cochain i)) : ℝ :=
  sInf ((fun a => X.norm s i (f - a)) '' A)

/-- Number of top-dimensional faces incident to vertex `v`. -/
def topDegree (X : SimplicialComplex) (s : ℕ) (v : Fin X.vertexCount) : ℕ :=
  ((X.facesOf s).filter (fun τ => v ∈ τ)).card

/-- Explicit `𝔽₂` coboundary incidence matrix `δ_i ∈ 𝔽₂^{X(i+1) × X(i)}`. -/
noncomputable def coboundaryMatrix (X : SimplicialComplex) (i : ℕ) :
    Matrix (X.Face (i + 1)) (X.Face i) (ZMod 2) := by
  classical
  exact fun τ σ => if σ.val ⊆ τ.val then 1 else 0

theorem coboundaryMatrix_mulVec (X : SimplicialComplex) (i : ℕ) (f : X.Cochain i) :
    X.coboundaryMatrix i *ᵥ f = X.coboundary i f := by
  classical
  ext τ
  simp only [Matrix.mulVec, dotProduct, coboundaryMatrix, coboundary]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases h : σ.val ⊆ τ.val <;> simp [h]

/-- **Exact Row Sparsity (`i + 2`) of EVERY Simplicial Coboundary Matrix (`coboundaryMatrix_row_nnz_eq`):**
Every row `τ ∈ X(i + 1)` of `δ_i` has EXACT Hamming weight `i + 2`! -/
theorem coboundaryMatrix_row_nnz_eq (X : SimplicialComplex) (i : ℕ) (τ : X.Face (i + 1)) :
    (Finset.univ.filter (fun σ : X.Face i => X.coboundaryMatrix i τ σ ≠ 0)).card = i + 2 := by
  classical
  have hτ_mem : τ.val ∈ X.faces := (Finset.mem_filter.mp τ.2).1
  have hτ_card : τ.val.card = i + 2 := (Finset.mem_filter.mp τ.2).2
  have hfilt : (Finset.univ.filter (fun σ : X.Face i => X.coboundaryMatrix i τ σ ≠ 0)) =
      Finset.univ.filter (fun σ : X.Face i => σ.val ⊆ τ.val) := by
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, coboundaryMatrix]
    by_cases h : σ.val ⊆ τ.val <;> simp [h]
  rw [hfilt, ← hτ_card]
  refine (Finset.card_bij
    (fun (v : Fin X.vertexCount) (hv : v ∈ τ.val) =>
      (⟨τ.val.erase v, Finset.mem_filter.mpr
        ⟨X.downward hτ_mem (Finset.erase_subset v τ.val),
          by rw [Finset.card_erase_of_mem hv, hτ_card]; omega⟩⟩ : X.Face i))
    ?_ ?_ ?_).symm
  · intro v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.erase_subset v τ.val⟩
  · intro v₁ hv₁ v₂ hv₂ hEq
    have hset : τ.val.erase v₁ = τ.val.erase v₂ := congrArg Subtype.val hEq
    by_contra hne
    have hm : v₁ ∈ τ.val.erase v₂ := Finset.mem_erase.mpr ⟨hne, hv₁⟩
    rw [← hset] at hm
    exact (Finset.mem_erase.mp hm).1 rfl
  · intro σ hσ
    have hsub : σ.val ⊆ τ.val := (Finset.mem_filter.mp hσ).2
    have hσ_card : σ.val.card = i + 1 := (Finset.mem_filter.mp σ.2).2
    have hsdiff_card : (τ.val \ σ.val).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hτ_card, hσ_card]; omega
    obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hsdiff_card
    have hv_sdiff : v ∈ τ.val \ σ.val := by rw [hv_eq]; exact Finset.mem_singleton_self v
    have hv_τ : v ∈ τ.val := (Finset.mem_sdiff.mp hv_sdiff).1
    have hv_nσ : v ∉ σ.val := (Finset.mem_sdiff.mp hv_sdiff).2
    refine ⟨v, hv_τ, Subtype.ext ?_⟩
    ext u
    simp only [Finset.mem_erase]
    constructor
    · rintro ⟨huv, huτ⟩
      by_contra hunσ
      have : u ∈ τ.val \ σ.val := Finset.mem_sdiff.mpr ⟨huτ, hunσ⟩
      rw [hv_eq, Finset.mem_singleton] at this
      exact huv this
    · intro huσ
      exact ⟨fun h => hv_nσ (h ▸ huσ), hsub huσ⟩

/-- Exact total nonzero count `nnz(δ_i) = (i + 2) * |X(i + 1)|`. -/
theorem coboundaryMatrix_nnz_eq (X : SimplicialComplex) (i : ℕ) :
    matNnz (X.coboundaryMatrix i) = (i + 2) * (X.facesOf (i + 1)).card := by
  classical
  unfold matNnz
  rw [Finset.card_filter, Fintype.sum_prod_type]
  trans (∑ _τ : X.Face (i + 1), (i + 2))
  · refine Finset.sum_congr rfl fun τ _ => ?_
    have h1 := coboundaryMatrix_row_nnz_eq X i τ
    rw [Finset.card_filter] at h1
    refine (Finset.sum_congr rfl fun σ _ => ?_).trans h1
    by_cases h : X.coboundaryMatrix i τ σ ≠ 0
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_comm]

/-- **Rank-0 Rigidity Barrier for `openai/math` [177] Coboundary Matrices:**
EVERY coboundary matrix `δ_i` of ANY simplicial complex (whether coboundary-expanding or not!)
has trivial rank-`0` rigidity `≤ (i + 2) * |X(i + 1)| = O_d(N)`! -/
theorem coboundaryMatrix_rigidity_zero_le (X : SimplicialComplex) (i : ℕ) :
    matrixRigidity (X.coboundaryMatrix i) 0 ≤ (i + 2) * (X.facesOf (i + 1)).card := by
  rw [← coboundaryMatrix_nnz_eq]
  exact matrixRigidity_zero_le_nnz (X.coboundaryMatrix i)

/-- **Vanishing Cohomology (`H^i = 0`) Under Positive Coboundary Expansion:**
In ANY pure `d`-complex with positive coboundary expansion `ε > 0` in degree `i`, every cocycle
(`δ_i f = 0`) is a coboundary (`f ∈ B^i`), so `ker(δ_i) = im(δ_{i-1})` is ALSO spanned by an
`O_d(1)`-row-sparse coboundary matrix! -/
theorem coboundary_expander_vanishing_cohomology (X : SimplicialComplex) {d i : ℕ}
    (hpure : X.Pure d) (hi : i ≤ d) {ε : ℝ} (hε : 0 < ε)
    (hexp : ∀ f : X.Cochain i, ε * X.distance d i f (X.coboundaries i) ≤
      X.norm d (i + 1) (X.coboundary i f))
    (f : X.Cochain i) (hcocycle : X.coboundary i f = 0) :
    f ∈ X.coboundaries i := by
  classical
  have hnorm0 : X.norm d (i + 1) (X.coboundary i f) = 0 := by
    rw [hcocycle]; unfold norm; simp
  have hdist_le0 : X.distance d i f (X.coboundaries i) ≤ 0 := by
    have h1 := hexp f; rw [hnorm0] at h1; nlinarith
  have h0_mem : (0 : X.Cochain i) ∈ X.coboundaries i := by
    cases i with
    | zero => exact ⟨0, rfl⟩
    | succ j => exact ⟨0, by ext τ; simp [coboundary]⟩
  let S : Set ℝ := (fun a => X.norm d i (f - a)) '' X.coboundaries i
  have hS_ne : S.Nonempty := ⟨X.norm d i (f - 0), 0, h0_mem, rfl⟩
  have hS_fin : S.Finite := (Set.toFinite (X.coboundaries i)).image _
  have hmin_mem : sInf S ∈ S := IsClosed.csInf_mem hS_fin.isClosed hS_ne hS_fin.bddBelow
  obtain ⟨a, ha_mem, ha_eq⟩ := hmin_mem
  have hwt_pos : ∀ σ : X.Face i, 0 < X.weight d i σ := fun σ => by
    unfold weight
    obtain ⟨τ, hτ_mem, hστ⟩ := hpure.2 σ.val (Finset.mem_filter.mp σ.2).1
    have hnum_pos : (0 : ℝ) < (((X.facesOf d).filter (fun τ => σ.val ⊆ τ)).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨τ, Finset.mem_filter.mpr ⟨hτ_mem, hστ⟩⟩
    have hden_pos : (0 : ℝ) < (Nat.choose (d + 1) (i + 1) : ℝ) * ((X.facesOf d).card : ℝ) := by
      have hc : 0 < Nat.choose (d + 1) (i + 1) := Nat.choose_pos (by omega)
      have hf : 0 < (X.facesOf d).card := Finset.card_pos.mpr hpure.1
      positivity
    exact div_pos hnum_pos hden_pos
  have hnorm_nonneg : ∀ g : X.Cochain i, 0 ≤ X.norm d i g := fun g =>
    Finset.sum_nonneg fun σ _ => by split_ifs; exact (hwt_pos σ).le; exact le_refl 0
  have hnorm_fa_eq0 : X.norm d i (f - a) = 0 := by
    have hge := hnorm_nonneg (f - a)
    change sInf S ≤ 0 at hdist_le0
    linarith
  have hfa0 : f - a = 0 := by
    ext σ
    by_contra hne
    have hne' : f σ - a σ ≠ 0 := hne
    have hle : X.weight d i σ ≤ X.norm d i (f - a) := by
      unfold norm
      have h1 := Finset.single_le_sum
        (f := fun σ' : X.Face i => if (f - a) σ' ≠ 0 then X.weight d i σ' else 0)
        (fun σ' _ => by split_ifs; exact (hwt_pos σ').le; exact le_refl 0) (Finset.mem_univ σ)
      have h2 : (if (f - a) σ ≠ 0 then X.weight d i σ else 0) = X.weight d i σ := ite_eq_left hne'
      linarith
    linarith [hwt_pos σ]
  have hfeq : f = a := sub_eq_zero.mp hfa0
  rwa [hfeq]

/-- **Constant-Weight Single-Face Coboundary Barrier (`coboundary_single_face_weight_le`):**
In ANY pure `d`-complex with top-face vertex degree `≤ D`, EVERY single-face coboundary
`δ_i(1_σ)` has Hamming weight `≤ D * C(d + 1, i + 2) = O_d(1)` (constant minimum distance,
NOT linear distance!). -/
theorem coboundary_single_face_weight_le (X : SimplicialComplex) {d i D : ℕ}
    (hpure : X.Pure d) (hdeg : ∀ v : Fin X.vertexCount, X.topDegree d v ≤ D)
    (σ : X.Face i) :
    (Finset.univ.filter (fun τ : X.Face (i + 1) =>
      X.coboundary i (Pi.single σ (1 : ZMod 2)) τ ≠ 0)).card ≤ D * (d + 1).choose (i + 2) := by
  classical
  have hσ_card : σ.val.card = i + 1 := (Finset.mem_filter.mp σ.2).2
  obtain ⟨v, hvσ⟩ := Finset.card_pos.mp (by omega : 0 < σ.val.card)
  let TopV := (X.facesOf d).filter (fun ω => v ∈ ω)
  -- Every `τ` in the support of `δ_i(1_σ)` has `σ ⊆ τ` and lies in `powersetCard (i+2) ω` for some `ω ∈ TopV`
  have hsub : (Finset.univ.filter (fun τ : X.Face (i + 1) =>
      X.coboundary i (Pi.single σ (1 : ZMod 2)) τ ≠ 0)).image Subtype.val ⊆
      TopV.biUnion (fun ω => ω.powersetCard (i + 2)) := by
    intro s hs
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hs
    have hne : X.coboundary i (Pi.single σ (1 : ZMod 2)) τ ≠ 0 := (Finset.mem_filter.mp hτ).2
    have hval : X.coboundary i (Pi.single σ (1 : ZMod 2)) τ = if σ.val ⊆ τ.val then 1 else 0 := by
      unfold coboundary
      rw [Finset.sum_eq_single σ]
      · simp [Pi.single_eq_same]
      · intro σ' _ hne'; simp [Pi.single_eq_of_ne hne']
      · intro h; exact absurd (Finset.mem_univ _) h
    have hστ : σ.val ⊆ τ.val := by
      by_contra hnot; rw [hval, ite_eq_right hnot] at hne; exact hne rfl
    obtain ⟨ω, hω_mem, hτω⟩ := hpure.2 τ.val (Finset.mem_filter.mp τ.2).1
    have hvω : v ∈ ω := hτω (hστ hvσ)
    have hτ_card : τ.val.card = i + 2 := (Finset.mem_filter.mp τ.2).2
    exact Finset.mem_biUnion.mpr ⟨ω, Finset.mem_filter.mpr ⟨hω_mem, hvω⟩,
      Finset.mem_powersetCard.mpr ⟨hτω, hτ_card⟩⟩
  have hcard_img : ((Finset.univ.filter (fun τ : X.Face (i + 1) =>
      X.coboundary i (Pi.single σ (1 : ZMod 2)) τ ≠ 0)).image Subtype.val).card =
      (Finset.univ.filter (fun τ : X.Face (i + 1) =>
      X.coboundary i (Pi.single σ (1 : ZMod 2)) τ ≠ 0)).card :=
    Finset.card_image_of_injective _ Subtype.val_injective
  calc (Finset.univ.filter (fun τ : X.Face (i + 1) =>
          X.coboundary i (Pi.single σ (1 : ZMod 2)) τ ≠ 0)).card
      = ((Finset.univ.filter (fun τ : X.Face (i + 1) =>
          X.coboundary i (Pi.single σ (1 : ZMod 2)) τ ≠ 0)).image Subtype.val).card := hcard_img.symm
    _ ≤ (TopV.biUnion (fun ω => ω.powersetCard (i + 2))).card := Finset.card_le_card hsub
    _ ≤ ∑ ω ∈ TopV, (ω.powersetCard (i + 2)).card := Finset.card_biUnion_le
    _ = ∑ _ω ∈ TopV, (d + 1).choose (i + 2) := by
        refine Finset.sum_congr rfl fun ω hω => ?_
        have hω_d : ω.card = d + 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hω).1).2
        rw [Finset.card_powersetCard, hω_d]
    _ = TopV.card * (d + 1).choose (i + 2) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ D * (d + 1).choose (i + 2) := Nat.mul_le_mul_right _ (hdeg v)

end SimplicialComplex

end Section6BarriersAndFalsifications

end RhoFloor.AlmanSuperlogRigidityFloor
