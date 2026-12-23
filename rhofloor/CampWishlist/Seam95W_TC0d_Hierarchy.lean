module

public import CampWishlist.Seam94W_TC03_TC04_IP
import Mathlib.Tactic

/-!
# Seam 95W Core Formalization (`CampWishlist.Seam95W_TC0d_Hierarchy`)

**ZERO incomplete proofs, ZERO custom postulates, ZERO compiler-trusted evaluation.**

Formally certifies the four Camp 3/4 mathematical engines spanning all six sections of
**Seam 95W** (`sketches/blueprints/seam_95w_iph_h14_tc03_log10_tc04_n54_tc05_and_depth_d_rec/SEAM_REPORT.md`),
reusing certified primitives from `CampWishlist.Seam94W_TC03_TC04_IP`:

1. **Part I (`95W §1`) — Triangular Row-Budget Filtration (`2^{Ω(h^{1/4})}` `IP_h`) & Exact Scalar Reset Obstruction:**
   - Exact triangular degree inequality `2 D_j (i - i' - 1) ≤ 2 (i - i') + 2 b (D_j - 1)` (and the
     sharpened `+ 2` variant).
   - Hadamard-product matrix rank bound `(A ∘ B).rank ≤ A.rank * B.rank`, entrywise power rank
     `(A^{∘ m}).rank ≤ R^m`, and degree-`d` entrywise polynomial rank `≤ (R + 1)^d`.
   - Row-indexed scalar rank budget `S_i(rem) = U^{A_ceil + 2 i + rem}` (`U = R + 2 t + 4`) and
     telescoping under left multiplication by a strict-lower-triangular polynomial matrix WITHOUT
     paying `b_j` for degree rounding.
   - Rounding-free geometric-budget series bound `∑_{j < q} b_j (D_j - 1) ≤ 7 (C_1 / w)(10 g / c_1 + g + 5)`
     (using `⌈x⌉ - 1 < x`), error/rank budgets (`∑ δ_j < 1/4`, `∑ 1/b_j ≤ ε/8 + l/t`), root
     log-rank bound, the `h^{1/4}` exponent threshold, and the leaf unit-circle contradiction.
   - Exact scalar-inverse reset obstruction (`d ≥ b - 2`): explicit Lagrange annihilator weights
     `c_k = (∏_{j ≠ k} (f_k - f_j))⁻¹` killing all degree-`≤ d` polynomials while
     `∑ c_k f_k⁻¹ = -(∏ (-f_j))⁻¹ ≠ 0`, topological determinant-limit rank contradiction showing
     any approximation of `I_b / f` on `b - 1` distinct nonzero values requires `d ≥ b - 2`
     (attained by `strictLowerPoly`), and the Cauchy–Schwarz reset lower bound `∑ (b_i - 2) ≥ l²/ρ - 2l`.

2. **Part II (`95W §§2–3`) — Arbitrary-Fixed-Depth `TC⁰_d` Collapse Recurrence (`Ω_{r,s}(n^{1 + 1/e_r} / log^{(8 + f_r)/e_r} n)`):**
   - Depth-3 margin-budget improvements (`W ≤ 2^{-30} b² / L²`, `E[D] < b / 100`, margin
     restoration `40(T + Z)/u < 1`, explicit `Ω(n² / log^{10} n)` and `Ω(n² / log^4 n)` wire rates).
   - One-step pre-sampling margin freezing + small-gate ordered-pair collision step:
     `d_0 = 2^{30} A L²`, `p = 2^{-12} / (A d_0)`, large-gate degree sum
     `D ≤ 1001 L A N (L / d_0 + p) < N / 10⁴`, ordered-pair small-gate deletion bound
     `≤ p² d_0 A N = p N / 4096`, Markov + Chebyshev + block-trimming coexistence (`p b ≥ 128 k`),
     and exact surviving wire capacity updates `A' = 2^{38} A B L²`, `B' = 2^{46} A² B L²`,
     `N' ≥ p N / 16`, preserving `N' B' ≥ N B` and `B' ≥ A'`.
   - Exact four-component recurrence `tc0Rec : ℕ → ℕ × ℕ × ℕ × ℕ` starting from `(1, 1, 0, 0)`,
     strict positivity & monotonicity (`1 ≤ a_r ≤ b'_r`, `e_r ≥ 1`), exact closed values for
     depths 3, 4, 5, 6 (`e_0 = 1, 8 + f_0 = 10`; `e_1 = 4, 8 + f_1 = 14`; `e_2 = 11, 8 + f_2 = 24`;
     `e_3 = 28, 8 + f_3 = 48`), full inductive invariant theorem for ALL `r ∈ ℕ` and ALL `0 ≤ i ≤ r`,
     and the exact superlinear exponent `1 + 1 / e_r > 1`.

3. **Part III (`95W §4`) — Dense-Normal Pigeonhole Cancellation & Linear-Scale Projection Obstruction:**
   - Pigeonhole cancellation lemma: when `2^t > (2 t H + 1)^r`, any `r` integer rows bounded by `H`
     on a `t`-tuple admit two distinct Boolean strings with identical common-row sums, encoding a
     1-bit literal/constant restriction making all `r` common rows constant and preserving masked
     block parity (plus the `t = r + 1` binary-row kernel version and fixed-`k` alternating count-cut
     parity identity).
   - Exact linear-scale parity-projection obstruction over `𝔽₂`: exact local-gate fraction
     `2^{1 - k} - 2^{-2k}` on any fixed pair of `k`-spaces, union bound `2^{2kn} (2^{1-k} - 2^{-2k})^{5n} < 1`
     for all `k ≥ 2, n ≥ 1`, existential family of `5n` parity gates forbidding localization on ANY
     pair of `k`-spaces, and the matching positive upper bound for `2(n - k)` gates.

4. **Part IV (`95W §§5–6`) — Realizable Hidden-Cycle Adaptive Collisions, Known-Support Recovery & High-Rank Multiscale DP:**
   - Hidden-cycle vertex/edge sign construction, exact single-edge threshold law
     `Pr[1 + 2 z_i + U_i + V_{i+1} > 0 | h] = 5/8 + (1/8) h_i h_{i+1}`, exact cycle tensor expectation
     `E_h[⊗_i (μ_i + h_i h_{i+1} ν_i)] = ⊗_i μ_i + ⊗_i ν_i`, and proper-subset marginal independence.
   - Exact flexible-pair halfspace weight tables `K = (1, 1, 2, 8, 10, 11)` (counts `11, 3, 5`) and
     `J = (1, 1, 3, 4, 4, 6)` (counts `9, 5, 3`), common baseline mean `50/64`, exact `S_i`-invariant
     joint `(1, 1)` probability `(50/64)²`, and exact conditional law
     `μ_base + (1/128) h_i h_{i+1} (1_{10} - 1_{01})`.
   - Known-support recovery: elementary telescoping Farey root-count lower bound `|fareyPairs n| ≥ n² / 8`
     for all `n ≥ 1`, uniqueness of shifted weight polynomials of span `< n² / 10` from residues
     modulo `j ≤ n`, and the `⌈100 M / n⌉`-sample separation probability bound `≤ exp(-10 n)`.
   - Multiscale lexicographic normals `W_{i,j} = (3(i + 1))^{n - 1 - j}`: strict lexicographic
     weight dominance, Vandermonde invertibility of EVERY half-side square minor by factoring row
     powers and univariate root counting, and the forced common-rank lower bound `≥ n / 2` across
     any balanced split.
-/

@[expose] public section

namespace CampWishlist.Seam95W

open scoped BigOperators Matrix
open CampWishlist.Seam94W

/-! ============================================================================================
## Part I (`95W §1`): Triangular Row-Budget Filtration & Exact Scalar Reset Obstruction
============================================================================================ -/

section Part1_TriangularFiltrationAndResetObstruction

/-! ### 1A. Triangular Degree Inequality & Entrywise Polynomial Matrix Rank -/

/-- **Triangular Degree Inequality (`95W §1`):**
For `0 ≤ i' < i < b` (so distance `r = i - i' ∈ [1, b - 1]`) and `D_j ≥ 1`,
`2 D_j (r - 1) ≤ 2 (i - i') + 2 b (D_j - 1)`. -/
theorem triangular_degree_ineq {i' i b D_j : ℕ} (hi : i' < i) (hb : i < b) (hD : 1 ≤ D_j) :
    2 * D_j * (i - i' - 1) ≤ 2 * (i - i') + 2 * b * (D_j - 1) := by
  have h1 : i - i' - 1 ≤ b := by omega
  have hmul : (i - i' - 1) * (D_j - 1) ≤ b * (D_j - 1) := Nat.mul_le_mul_right (D_j - 1) h1
  have hexpand : D_j * (i - i' - 1) = (i - i' - 1) + (i - i' - 1) * (D_j - 1) := by
    have hD' : D_j = 1 + (D_j - 1) := by omega
    conv_lhs => rw [hD']
    ring
  rw [mul_assoc, hexpand, mul_assoc]
  omega

/-- Sharpened triangular degree inequality: even with `+ 2` on the left,
`2 D_j (i - i' - 1) + 2 ≤ 2 (i - i') + 2 b (D_j - 1)` holds for `0 ≤ i' < i < b`, `D_j ≥ 1`. -/
theorem triangular_degree_ineq_add_two {i' i b D_j : ℕ} (hi : i' < i) (hb : i < b) (hD : 1 ≤ D_j) :
    2 * D_j * (i - i' - 1) + 2 ≤ 2 * (i - i') + 2 * b * (D_j - 1) := by
  have h1 : i - i' - 1 ≤ b := by omega
  have hmul : (i - i' - 1) * (D_j - 1) ≤ b * (D_j - 1) := Nat.mul_le_mul_right (D_j - 1) h1
  have hexpand : D_j * (i - i' - 1) = (i - i' - 1) + (i - i' - 1) * (D_j - 1) := by
    have hD' : D_j = 1 + (D_j - 1) := by omega
    conv_lhs => rw [hD']
    ring
  rw [mul_assoc, hexpand, mul_assoc]
  omega

/-- Subadditivity of matrix rank: `(A + B).rank ≤ A.rank + B.rank`. -/
theorem matrix_rank_add_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    (A + B).rank ≤ A.rank + B.rank := by
  have hle : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    have hadd : (A + B).mulVecLin v = A.mulVecLin v + B.mulVecLin v := by simp
    rw [hadd]
    exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
  have h1 : Module.finrank ℝ ↥(LinearMap.range (A + B).mulVecLin) ≤
      Module.finrank ℝ ↥(LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin) :=
    Submodule.finrank_mono hle
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  change Module.finrank ℝ ↥(LinearMap.range (A + B).mulVecLin) ≤
    Module.finrank ℝ ↥(LinearMap.range A.mulVecLin) + Module.finrank ℝ ↥(LinearMap.range B.mulVecLin)
  omega

/-- Scalar-multiple matrix rank bound: `(c • A).rank ≤ A.rank`. -/
theorem matrix_rank_smul_le {m n : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    (c • A).rank ≤ A.rank := by
  have hle : LinearMap.range (c • A).mulVecLin ≤ LinearMap.range A.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    refine ⟨c • v, ?_⟩
    ext i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply, Pi.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  exact Submodule.finrank_mono hle

/-- Entrywise (Hadamard) product of two matrices over a ring. -/
def hadamardMul {α β R : Type*} [Mul R] (A B : Matrix α β R) : Matrix α β R :=
  Matrix.of fun i j => A i j * B i j

/-- Entrywise (Hadamard) `k`-th power of a matrix over a monoid. -/
def hadamardPow {α β R : Type*} [Monoid R] (A : Matrix α β R) (k : ℕ) : Matrix α β R :=
  Matrix.of fun i j => A i j ^ k

/-- Entrywise evaluation of a univariate polynomial `q` on a matrix `A`. -/
def entrywisePoly {α β R : Type*} [Semiring R] (q : Polynomial R) (A : Matrix α β R) :
    Matrix α β R :=
  Matrix.of fun i j => q.eval (A i j)

/-- Sum of `k` rank-one outer products has matrix rank at most `k`. -/
theorem rank_sum_vecMulVec_le {m n : ℕ} {ι : Type*} (s : Finset ι)
    (u : ι → Fin m → ℝ) (v : ι → Fin n → ℝ) :
    (∑ k ∈ s, Matrix.vecMulVec (u k) (v k)).rank ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    calc
      (Matrix.vecMulVec (u a) (v a) + ∑ k ∈ s, Matrix.vecMulVec (u k) (v k)).rank
        ≤ (Matrix.vecMulVec (u a) (v a)).rank +
            (∑ k ∈ s, Matrix.vecMulVec (u k) (v k)).rank := matrix_rank_add_le _ _
      _ ≤ 1 + s.card := Nat.add_le_add (Matrix.rank_vecMulVec_le (u a) (v a)) ih
      _ = s.card + 1 := by omega

/-- Every matrix `A : Matrix (Fin m) (Fin n) ℝ` decomposes as a sum of `A.rank` rank-one
outer products. -/
theorem exists_sum_vecMulVec_of_rank {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (u : Fin A.rank → Fin m → ℝ) (v : Fin A.rank → Fin n → ℝ),
      A = ∑ k : Fin A.rank, Matrix.vecMulVec (u k) (v k) := by
  classical
  set R := LinearMap.range A.mulVecLin
  have hfin : Module.finrank ℝ R = A.rank := rfl
  let B : Module.Basis (Fin A.rank) ℝ R := (Module.finBasis ℝ R).reindex (finCongr hfin)
  let colInR : Fin n → R := fun j =>
    ⟨A.mulVecLin (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩
  let u : Fin A.rank → Fin m → ℝ := fun k => (B k).1
  let v : Fin A.rank → Fin n → ℝ := fun k j => B.repr (colInR j) k
  refine ⟨u, v, ?_⟩
  ext i j
  have hcol_eq : (colInR j).1 i = A i j := by
    simp only [colInR, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hl; simp [Pi.single_eq_of_ne hl]
    · simp
  have hexp : ∑ k : Fin A.rank, (B.repr (colInR j) k) • B k = colInR j :=
    B.sum_repr (colInR j)
  have hval := congrArg (fun x : R => R.subtype x i) hexp
  simp only [map_sum, map_smul, Submodule.coe_subtype, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at hval
  rw [hcol_eq] at hval
  rw [← hval]
  simp only [Matrix.sum_apply, Matrix.vecMulVec, Matrix.of_apply, u, v]
  refine Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- **Hadamard-Product Matrix Rank Bound (`95W §1`):**
Entrywise multiplication multiplies rank bounds: `(A ∘ B).rank ≤ A.rank * B.rank`. -/
theorem rank_hadamardMul_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    (hadamardMul A B).rank ≤ A.rank * B.rank := by
  obtain ⟨uA, vA, hA⟩ := exists_sum_vecMulVec_of_rank A
  obtain ⟨uB, vB, hB⟩ := exists_sum_vecMulVec_of_rank B
  have hdecomp : hadamardMul A B =
      ∑ p : Fin A.rank × Fin B.rank,
        Matrix.vecMulVec (fun i => uA p.1 i * uB p.2 i) (fun j => vA p.1 j * vB p.2 j) := by
    ext i j
    simp only [hadamardMul, Matrix.of_apply, Matrix.sum_apply, Matrix.vecMulVec]
    conv_lhs => rw [hA, hB]
    simp only [Matrix.sum_apply, Matrix.vecMulVec, Matrix.of_apply]
    rw [Finset.sum_mul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => by ring
  rw [hdecomp]
  calc
    (∑ p ∈ (Finset.univ : Finset (Fin A.rank × Fin B.rank)),
        Matrix.vecMulVec (fun i => uA p.1 i * uB p.2 i) (fun j => vA p.1 j * vB p.2 j)).rank
      ≤ (Finset.univ : Finset (Fin A.rank × Fin B.rank)).card := rank_sum_vecMulVec_le _ _ _
    _ = A.rank * B.rank := by simp

/-- Entrywise `k`-th power rank bound: `(A^{∘ k}).rank ≤ A.rank ^ k`. -/
theorem rank_hadamardPow_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    (hadamardPow A k).rank ≤ A.rank ^ k := by
  induction k with
  | zero =>
    have hone : hadamardPow A 0 = Matrix.vecMulVec (fun _ : Fin m => (1 : ℝ)) (fun _ : Fin n => 1) := by
      ext i j; simp [hadamardPow, Matrix.vecMulVec]
    rw [hone, pow_zero]
    exact Matrix.rank_vecMulVec_le _ _
  | succ k ih =>
    have hmul : hadamardPow A (k + 1) = hadamardMul (hadamardPow A k) A := by
      ext i j; simp [hadamardPow, hadamardMul, pow_succ]
    rw [hmul, pow_succ]
    exact (rank_hadamardMul_le (hadamardPow A k) A).trans (Nat.mul_le_mul_right A.rank ih)

/-- Elementary geometric sum bound `∑_{k = 0}^d R^k ≤ (R + 1)^d` for all `R, d : ℕ`. -/
theorem sum_pow_le_succ_pow (R d : ℕ) :
    ∑ k ∈ Finset.range (d + 1), R ^ k ≤ (R + 1) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hsplit : ∑ k ∈ Finset.range (d + 2), R ^ k =
        1 + R * ∑ k ∈ Finset.range (d + 1), R ^ k := by
      rw [Finset.sum_range_succ', pow_zero, add_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => by rw [pow_succ']
    rw [hsplit]
    have h1 : 1 ≤ (R + 1) ^ d := Nat.one_le_pow d (R + 1) (Nat.succ_pos R)
    have h2 : R * ∑ k ∈ Finset.range (d + 1), R ^ k ≤ R * (R + 1) ^ d :=
      Nat.mul_le_mul_left R ih
    have h3 : (R + 1) ^ (d + 1) = (R + 1) ^ d + R * (R + 1) ^ d := by ring
    omega

/-- **Entrywise Polynomial Matrix Rank Bound (`95W §1`):**
Any polynomial `q : Polynomial ℝ` of degree `≤ d` evaluated entrywise on a matrix `P` of rank
`≤ R` has matrix rank at most `(R + 1)^d`. -/
theorem rank_entrywisePoly_le {m n R d : ℕ} (P : Matrix (Fin m) (Fin n) ℝ)
    (hP : P.rank ≤ R) (q : Polynomial ℝ) (hq : q.natDegree ≤ d) :
    (entrywisePoly q P).rank ≤ (R + 1) ^ d := by
  have hexp : entrywisePoly q P =
      ∑ k ∈ Finset.range (d + 1), q.coeff k • hadamardPow P k := by
    ext i j
    simp only [entrywisePoly, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      hadamardPow]
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hq)]
  have hsum_rank : ∀ s : Finset ℕ,
      (∑ k ∈ s, q.coeff k • hadamardPow P k).rank ≤ ∑ k ∈ s, (q.coeff k • hadamardPow P k).rank := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (matrix_rank_add_le _ _).trans (Nat.add_le_add_left ih _)
  rw [hexp]
  calc
    (∑ k ∈ Finset.range (d + 1), q.coeff k • hadamardPow P k).rank
      ≤ ∑ k ∈ Finset.range (d + 1), (q.coeff k • hadamardPow P k).rank := hsum_rank _
    _ ≤ ∑ k ∈ Finset.range (d + 1), (hadamardPow P k).rank :=
        Finset.sum_le_sum fun k _ => matrix_rank_smul_le _ _
    _ ≤ ∑ k ∈ Finset.range (d + 1), P.rank ^ k :=
        Finset.sum_le_sum fun k _ => rank_hadamardPow_le P k
    _ ≤ ∑ k ∈ Finset.range (d + 1), R ^ k :=
        Finset.sum_le_sum fun k _ => Nat.pow_le_pow_left hP k
    _ ≤ (R + 1) ^ d := sum_pow_le_succ_pow R d

/-! ### 1B. Row-Indexed Scalar Rank Budget & Telescoping Without Rounding Penalty -/

/-- Row-indexed scalar entry rank budget (`95W §1`):
`S_i(rem) = U^{A_ceil + 2 i + rem}` where `U = R + 2 t + 4`. -/
def rowRankBudget (U A_ceil i rem : ℕ) : ℕ :=
  U ^ (A_ceil + 2 * i + rem)

/-- **Row-Indexed Rank Telescoping (Arithmetic Level, `95W §1`):**
Under left multiplication by a strict-lower-triangular block matrix of block size `b ≤ t` whose
entry `(i, i')` (`i' < i`, `i - i' < b`) has polynomial degree `≤ 2 D_j (i - i' - 1)` in a
rank-`R` matrix, summing the high child entry at row `i` plus at most `b - 1 ≤ t` strict-lower
terms from rows `i' < i` obeys the parent budget `rowRankBudget U A_ceil i (rem + 2 b (D_j - 1) + 2)`
for `U = R + 2 t + 4` WITHOUT paying a `+ b` rounding surcharge! -/
theorem rowRankBudget_telescope_numeric {R t b D_j A_ceil rem i : ℕ}
    (hb_le : b ≤ t) (hD : 1 ≤ D_j) (T_idx : Finset ℕ)
    (hT_sub : ∀ i' ∈ T_idx, i' < i ∧ i - i' < b) :
    let U := R + 2 * t + 4
    rowRankBudget U A_ceil i rem +
      ∑ i' ∈ T_idx, (R + 1) ^ (2 * D_j * (i - i' - 1)) * (2 * rowRankBudget U A_ceil i' rem) ≤
      rowRankBudget U A_ceil i (rem + 2 * b * (D_j - 1) + 2) := by
  intro U
  have hU_ge_R1 : R + 1 ≤ U := by omega
  have hU_ge_1 : 1 ≤ U := by omega
  have hcard_le : T_idx.card ≤ t := by
    have hsub : T_idx ⊆ Finset.Ico (i - (b - 1)) i := by
      intro i' hi'
      obtain ⟨h1, h2⟩ := hT_sub i' hi'
      rw [Finset.mem_Ico]
      omega
    calc
      T_idx.card ≤ (Finset.Ico (i - (b - 1)) i).card := Finset.card_le_card hsub
      _ = i - (i - (b - 1)) := Nat.card_Ico _ _
      _ ≤ b := by omega
      _ ≤ t := hb_le
  set E : ℕ := A_ceil + 2 * i + rem + 2 * b * (D_j - 1)
  have hterm : ∀ i' ∈ T_idx,
      (R + 1) ^ (2 * D_j * (i - i' - 1)) * (2 * rowRankBudget U A_ceil i' rem) ≤ 2 * U ^ E := by
    intro i' hi'
    obtain ⟨h1, h2⟩ := hT_sub i' hi'
    have hdeg : 2 * D_j * (i - i' - 1) ≤ 2 * (i - i') + 2 * b * (D_j - 1) := by
      have htri : 2 * D_j * ((i - i') - 1) ≤ 2 * (i - i') + 2 * b * (D_j - 1) := by
        have hlt : i - i' < b := h2
        have hsub1 : (i - i' - 1) * (D_j - 1) ≤ b * (D_j - 1) :=
          Nat.mul_le_mul_right (D_j - 1) (by omega)
        have hexp : D_j * (i - i' - 1) = (i - i' - 1) + (i - i' - 1) * (D_j - 1) := by
          have hD' : D_j = 1 + (D_j - 1) := by omega
          conv_lhs => rw [hD']
          ring
        rw [mul_assoc, hexp, mul_assoc]
        omega
      exact htri
    have hexp_le : 2 * D_j * (i - i' - 1) + (A_ceil + 2 * i' + rem) ≤ E := by
      dsimp only [E]; omega
    calc
      (R + 1) ^ (2 * D_j * (i - i' - 1)) * (2 * rowRankBudget U A_ceil i' rem)
        = 2 * ((R + 1) ^ (2 * D_j * (i - i' - 1)) * U ^ (A_ceil + 2 * i' + rem)) := by
            unfold rowRankBudget; ring
      _ ≤ 2 * (U ^ (2 * D_j * (i - i' - 1)) * U ^ (A_ceil + 2 * i' + rem)) := by
            gcongr
      _ = 2 * U ^ (2 * D_j * (i - i' - 1) + (A_ceil + 2 * i' + rem)) := by rw [← pow_add]
      _ ≤ 2 * U ^ E := by gcongr
  have hbase_le : rowRankBudget U A_ceil i rem ≤ U ^ E := by
    unfold rowRankBudget
    exact Nat.pow_le_pow_right hU_ge_1 (by dsimp only [E]; omega)
  have hsum_le :
      ∑ i' ∈ T_idx, (R + 1) ^ (2 * D_j * (i - i' - 1)) * (2 * rowRankBudget U A_ceil i' rem) ≤
        2 * t * U ^ E := by
    calc
      ∑ i' ∈ T_idx, (R + 1) ^ (2 * D_j * (i - i' - 1)) * (2 * rowRankBudget U A_ceil i' rem)
        ≤ ∑ _i' ∈ T_idx, 2 * U ^ E := Finset.sum_le_sum hterm
      _ = T_idx.card * (2 * U ^ E) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ t * (2 * U ^ E) := Nat.mul_le_mul_right _ hcard_le
      _ = 2 * t * U ^ E := by ring
  have hcoeff_le : 1 + 2 * t ≤ U ^ 2 := by
    have : 1 + 2 * t ≤ U := by omega
    calc
      1 + 2 * t ≤ U := this
      _ = U * 1 := (mul_one U).symm
      _ ≤ U * U := Nat.mul_le_mul_left U hU_ge_1
      _ = U ^ 2 := (sq U).symm
  have hE2 : E + 2 = A_ceil + 2 * i + (rem + 2 * b * (D_j - 1) + 2) := by
    dsimp only [E]; omega
  calc
    rowRankBudget U A_ceil i rem +
        ∑ i' ∈ T_idx, (R + 1) ^ (2 * D_j * (i - i' - 1)) * (2 * rowRankBudget U A_ceil i' rem)
      ≤ U ^ E + 2 * t * U ^ E := Nat.add_le_add hbase_le hsum_le
    _ = (1 + 2 * t) * U ^ E := by ring
    _ ≤ U ^ 2 * U ^ E := Nat.mul_le_mul_right _ hcoeff_le
    _ = U ^ (E + 2) := by rw [← pow_add, add_comm]
    _ = rowRankBudget U A_ceil i (rem + 2 * b * (D_j - 1) + 2) := by
        unfold rowRankBudget; rw [hE2]

/-- **Row-Indexed Matrix Rank Telescoping Theorem (`95W §1`):**
For actual `X × Y` scalar matrices `L i', H i'` obeying the child row rank budget
`S_{i'}(rem)` and strict-lower-triangular polynomial weights `T i' = entrywisePoly (q i') P`
of degree `≤ 2 D_j (i - i' - 1)` in a rank-`≤ R` matrix `P`, the parent entry
`H i + ∑_{i' ∈ T_idx} hadamardMul (entrywisePoly (q i') P) (L i' - H i')`
obeys the exact parent row rank budget `rowRankBudget U A_ceil i (rem + 2 b (D_j - 1) + 2)`. -/
theorem rowRankBudget_matrix_telescope {X Y R t b D_j A_ceil rem i : ℕ}
    (hb_le : b ≤ t) (hD : 1 ≤ D_j)
    (P : Matrix (Fin X) (Fin Y) ℝ) (hP : P.rank ≤ R)
    (L H : ℕ → Matrix (Fin X) (Fin Y) ℝ)
    (hL : ∀ i', (L i').rank ≤ rowRankBudget (R + 2 * t + 4) A_ceil i' rem)
    (hH : ∀ i', (H i').rank ≤ rowRankBudget (R + 2 * t + 4) A_ceil i' rem)
    (T_idx : Finset ℕ) (hT_sub : ∀ i' ∈ T_idx, i' < i ∧ i - i' < b)
    (q : ℕ → Polynomial ℝ)
    (hq : ∀ i' ∈ T_idx, (q i').natDegree ≤ 2 * D_j * (i - i' - 1)) :
    (H i + ∑ i' ∈ T_idx, hadamardMul (entrywisePoly (q i') P) (L i' - H i')).rank ≤
      rowRankBudget (R + 2 * t + 4) A_ceil i (rem + 2 * b * (D_j - 1) + 2) := by
  have hsum_rank : ∀ s : Finset ℕ,
      (∑ i' ∈ s, hadamardMul (entrywisePoly (q i') P) (L i' - H i')).rank ≤
        ∑ i' ∈ s, (hadamardMul (entrywisePoly (q i') P) (L i' - H i')).rank := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (matrix_rank_add_le _ _).trans (Nat.add_le_add_left ih _)
  have hterm : ∀ i' ∈ T_idx,
      (hadamardMul (entrywisePoly (q i') P) (L i' - H i')).rank ≤
        (R + 1) ^ (2 * D_j * (i - i' - 1)) *
          (2 * rowRankBudget (R + 2 * t + 4) A_ceil i' rem) := by
    intro i' hi'
    have hq_rank : (entrywisePoly (q i') P).rank ≤ (R + 1) ^ (2 * D_j * (i - i' - 1)) :=
      rank_entrywisePoly_le P hP (q i') (hq i' hi')
    have hdiff_rank : (L i' - H i').rank ≤ 2 * rowRankBudget (R + 2 * t + 4) A_ceil i' rem := by
      have hsub : L i' - H i' = L i' + (-1 : ℝ) • H i' := by simp [sub_eq_add_neg]
      rw [hsub]
      calc
        (L i' + (-1 : ℝ) • H i').rank
          ≤ (L i').rank + ((-1 : ℝ) • H i').rank := matrix_rank_add_le _ _
        _ ≤ (L i').rank + (H i').rank := Nat.add_le_add_left (matrix_rank_smul_le _ _) _
        _ ≤ rowRankBudget (R + 2 * t + 4) A_ceil i' rem +
              rowRankBudget (R + 2 * t + 4) A_ceil i' rem := Nat.add_le_add (hL i') (hH i')
        _ = 2 * rowRankBudget (R + 2 * t + 4) A_ceil i' rem := by ring
    exact (rank_hadamardMul_le _ _).trans (Nat.mul_le_mul hq_rank hdiff_rank)
  calc
    (H i + ∑ i' ∈ T_idx, hadamardMul (entrywisePoly (q i') P) (L i' - H i')).rank
      ≤ (H i).rank + (∑ i' ∈ T_idx, hadamardMul (entrywisePoly (q i') P) (L i' - H i')).rank :=
        matrix_rank_add_le _ _
    _ ≤ rowRankBudget (R + 2 * t + 4) A_ceil i rem +
          ∑ i' ∈ T_idx, (hadamardMul (entrywisePoly (q i') P) (L i' - H i')).rank :=
        Nat.add_le_add (hH i) (hsum_rank T_idx)
    _ ≤ rowRankBudget (R + 2 * t + 4) A_ceil i rem +
          ∑ i' ∈ T_idx, (R + 1) ^ (2 * D_j * (i - i' - 1)) *
            (2 * rowRankBudget (R + 2 * t + 4) A_ceil i' rem) :=
        Nat.add_le_add_left (Finset.sum_le_sum hterm) _
    _ ≤ rowRankBudget (R + 2 * t + 4) A_ceil i (rem + 2 * b * (D_j - 1) + 2) :=
        rowRankBudget_telescope_numeric hb_le hD T_idx hT_sub

/-! ### 1C. Rounding-Free Geometric Series Budget, Root Log-Rank & `h^{1/4}` Threshold -/

/-- Ceiling decrement inequality: for every nonnegative real `x ≥ 0`,
`((Nat.ceil x - 1 : ℕ) : ℝ) ≤ x` (eliminating the `+ 1` rounding penalty!). -/
theorem nat_ceil_sub_one_le (x : ℝ) (hx : 0 ≤ x) :
    ((Nat.ceil x - 1 : ℕ) : ℝ) ≤ x := by
  by_cases h0 : Nat.ceil x = 0
  · simp [h0, hx]
  · have hpos : 1 ≤ Nat.ceil x := Nat.pos_of_ne_zero h0
    have hlt : (Nat.ceil x : ℝ) < x + 1 := Nat.ceil_lt_add_one hx
    have hcast : ((Nat.ceil x - 1 : ℕ) : ℝ) = (Nat.ceil x : ℝ) - 1 := by
      rw [Nat.cast_sub hpos, Nat.cast_one]
    linarith

/-- **Rounding-Free Geometric Search Budget (`95W §1`):**
Because the triangular filtration charges `b_j (D_j - 1)` instead of `b_j D_j`, the `+ 1` from
`D_j = ⌈(p_j + g + 4) / (2 w_j)⌉` cancels completely via `⌈x⌉ - 1 < x`, giving
`∑_{j < q} b_j (D_j - 1) ≤ 7 * (C_1 / w) * (10 g / c_1 + g + 5)` with NO `q * t` term! -/
theorem geometric_search_budget_no_rounding (q : ℕ) (C₁ g c₁ w : ℝ)
    (b_j : ℕ → ℝ) (D_j : ℕ → ℕ)
    (hC₁ : 0 ≤ C₁) (hg : 0 ≤ g) (hc₁ : 0 < c₁) (hw : 0 < w)
    (hb_nn : ∀ j, 0 ≤ b_j j)
    (hb_scale : ∀ j, b_j j ≤ 2 * C₁ * (2 : ℝ) ^ ((j : ℝ) / 8))
    (hD_def : ∀ j,
      D_j j ≤ Nat.ceil ((10 * g / (c₁ * (2 : ℝ) ^ (-(j : ℝ) / 8)) + g + 5) /
        (2 * w * (2 : ℝ) ^ ((j : ℝ) / 2)))) :
    ∑ j ∈ Finset.range q, b_j j * ((D_j j - 1 : ℕ) : ℝ) ≤
      7 * (C₁ / w) * (10 * g / c₁ + g + 5) := by
  have hterm : ∀ j : ℕ, b_j j * ((D_j j - 1 : ℕ) : ℝ) ≤
      (C₁ / w) * (10 * g / c₁ + g + 5) * (2 : ℝ) ^ (-(j : ℝ) / 4) := by
    intro j
    have h2pos8 : (0 : ℝ) < (2 : ℝ) ^ ((j : ℝ) / 8) := Real.rpow_pos_of_pos (by norm_num) _
    have h2posn8 : (0 : ℝ) < (2 : ℝ) ^ (-(j : ℝ) / 8) := Real.rpow_pos_of_pos (by norm_num) _
    have h2pos2 : (0 : ℝ) < (2 : ℝ) ^ ((j : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
    set Xj : ℝ := (10 * g / (c₁ * (2 : ℝ) ^ (-(j : ℝ) / 8)) + g + 5) /
      (2 * w * (2 : ℝ) ^ ((j : ℝ) / 2))
    have hXj_nn : 0 ≤ Xj := by dsimp only [Xj]; positivity
    have hD_sub : ((D_j j - 1 : ℕ) : ℝ) ≤ Xj := by
      have h1 : D_j j - 1 ≤ Nat.ceil Xj - 1 := Nat.sub_le_sub_right (hD_def j) 1
      have h2 : ((D_j j - 1 : ℕ) : ℝ) ≤ ((Nat.ceil Xj - 1 : ℕ) : ℝ) := by exact_mod_cast h1
      exact h2.trans (nat_ceil_sub_one_le Xj hXj_nn)
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((j : ℝ) / 8) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    have hinv8 : ((2 : ℝ) ^ (-(j : ℝ) / 8))⁻¹ = (2 : ℝ) ^ ((j : ℝ) / 8) := by
      rw [← Real.rpow_neg (by norm_num)]; congr 1; ring
    have hnum_le : 10 * g / (c₁ * (2 : ℝ) ^ (-(j : ℝ) / 8)) + g + 5 ≤
        (10 * g / c₁ + g + 5) * (2 : ℝ) ^ ((j : ℝ) / 8) := by
      have hrew : 10 * g / (c₁ * (2 : ℝ) ^ (-(j : ℝ) / 8)) =
          (10 * g / c₁) * (2 : ℝ) ^ ((j : ℝ) / 8) := by
        rw [div_mul_eq_div_div, div_eq_mul_inv, hinv8]
      rw [hrew]; nlinarith
    have hcomb : (2 : ℝ) ^ ((j : ℝ) / 8) * (2 : ℝ) ^ ((j : ℝ) / 8) / (2 : ℝ) ^ ((j : ℝ) / 2) =
        (2 : ℝ) ^ (-(j : ℝ) / 4) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    calc
      b_j j * ((D_j j - 1 : ℕ) : ℝ)
        ≤ b_j j * Xj := mul_le_mul_of_nonneg_left hD_sub (hb_nn j)
      _ ≤ (2 * C₁ * (2 : ℝ) ^ ((j : ℝ) / 8)) * Xj :=
          mul_le_mul_of_nonneg_right (hb_scale j) hXj_nn
      _ ≤ (2 * C₁ * (2 : ℝ) ^ ((j : ℝ) / 8)) *
            (((10 * g / c₁ + g + 5) * (2 : ℝ) ^ ((j : ℝ) / 8)) /
              (2 * w * (2 : ℝ) ^ ((j : ℝ) / 2))) := by
          dsimp only [Xj]
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hnum_le (by positivity)) (by positivity)
      _ = (C₁ / w) * (10 * g / c₁ + g + 5) *
            ((2 : ℝ) ^ ((j : ℝ) / 8) * (2 : ℝ) ^ ((j : ℝ) / 8) / (2 : ℝ) ^ ((j : ℝ) / 2)) := by
          field_simp [hw.ne', h2pos2.ne']
      _ = (C₁ / w) * (10 * g / c₁ + g + 5) * (2 : ℝ) ^ (-(j : ℝ) / 4) := by rw [hcomb]
  calc
    ∑ j ∈ Finset.range q, b_j j * ((D_j j - 1 : ℕ) : ℝ)
      ≤ ∑ j ∈ Finset.range q, (C₁ / w) * (10 * g / c₁ + g + 5) * (2 : ℝ) ^ (-(j : ℝ) / 4) :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = (C₁ / w) * (10 * g / c₁ + g + 5) *
          ∑ j ∈ Finset.range q, (2 : ℝ) ^ (-(j : ℝ) / 4) := by
        rw [← Finset.mul_sum]
    _ ≤ (C₁ / w) * (10 * g / c₁ + g + 5) * 7 := by
        gcongr
        exact sum_two_rpow_neg_quarter_le q
    _ = 7 * (C₁ / w) * (10 * g / c₁ + g + 5) := by ring

/-- Total order-loss budget across `m` copies of `q` scales (`95W §1`):
`m * ∑_{j < q} 2^{-j/8} / (64 m) < 1 / 4`. -/
theorem search_delta_sum_lt_quarter (q : ℕ) {m : ℝ} (hm : 0 < m) :
    m * ∑ j ∈ Finset.range q, (2 : ℝ) ^ (-(j : ℝ) / 8) / (64 * m) < 1 / 4 := by
  have h1 : m * ∑ j ∈ Finset.range q, (2 : ℝ) ^ (-(j : ℝ) / 8) / (64 * m) =
      (1 / 64 : ℝ) * ∑ j ∈ Finset.range q, (2 : ℝ) ^ (-(j : ℝ) / 8) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by field_simp [hm.ne']
  rw [h1]
  have hsum := sum_two_rpow_neg_eighth_le q
  linarith

/-- Total inverse-block-size rank budget across `l = m * q` levels (`95W §1`):
when `1 / b_j ≤ 1 / t + ε * 2^{-j/8} / (128 m)`, we have
`m * ∑_{j < q} (1 / b_j) ≤ ε / 8 + (m * q) / t`. -/
theorem search_inv_block_sum_le (q : ℕ) {m t ε : ℝ} (hm : 0 < m) (hε : 0 < ε)
    (b_j : ℕ → ℝ) (hb : ∀ j, (b_j j)⁻¹ ≤ t⁻¹ + ε * (2 : ℝ) ^ (-(j : ℝ) / 8) / (128 * m)) :
    m * ∑ j ∈ Finset.range q, (b_j j)⁻¹ ≤ ε / 8 + (m * (q : ℝ)) / t := by
  have hle : ∑ j ∈ Finset.range q, (b_j j)⁻¹ ≤
      (q : ℝ) * t⁻¹ + (ε / (128 * m)) * ∑ j ∈ Finset.range q, (2 : ℝ) ^ (-(j : ℝ) / 8) := by
    calc
      ∑ j ∈ Finset.range q, (b_j j)⁻¹
        ≤ ∑ j ∈ Finset.range q, (t⁻¹ + ε * (2 : ℝ) ^ (-(j : ℝ) / 8) / (128 * m)) :=
          Finset.sum_le_sum fun j _ => hb j
      _ = (q : ℝ) * t⁻¹ + (ε / (128 * m)) * ∑ j ∈ Finset.range q, (2 : ℝ) ^ (-(j : ℝ) / 8) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ => by ring
  have hsum := sum_two_rpow_neg_eighth_le q
  have hmul := mul_le_mul_of_nonneg_left hle hm.le
  have hsimp : m * ((q : ℝ) * t⁻¹ +
      (ε / (128 * m)) * ∑ j ∈ Finset.range q, (2 : ℝ) ^ (-(j : ℝ) / 8)) =
      (m * (q : ℝ)) / t + (ε / 128) * ∑ j ∈ Finset.range q, (2 : ℝ) ^ (-(j : ℝ) / 8) := by
    field_simp [hm.ne']
  rw [hsimp] at hmul
  have h13 : (ε / 128) * ∑ j ∈ Finset.range q, (2 : ℝ) ^ (-(j : ℝ) / 8) ≤ ε / 8 := by
    nlinarith
  linarith

/-- **Root Log-Rank Bound & `h^{1/4}` Exponent Threshold (`95W §1`):**
At the root, the local-product count is at most `t² * U^{A_ceil + 2(t-1) + 2l + 2 B_sum}`.
When `w = O(h^{1/4})`, `g = O(h^{1/2})`, `B_sum = O(g / w) = O(h^{1/4})`, `t, l, log_2 U = O(L)`,
and `0 ≤ L ≤ c * h^{1/4}` for small `c` (`6 * K_log * (K_exp + 1) * c ≤ 1`), the total log-rank
satisfies `2 log_2 t + expTotal * log_2 U ≤ √h / 3`! -/
theorem root_log_rank_h14_threshold {h L c K_exp K_log : ℝ}
    (hh : 1 ≤ h) (hL0 : 0 ≤ L) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hK_exp : 0 ≤ K_exp) (hK_log : 0 ≤ K_log)
    (hL : L ≤ c * h ^ ((1 : ℝ) / 4))
    (hc_small : 6 * K_log * (K_exp + 1) * c ≤ 1)
    {logt logU expTotal : ℝ}
    (hlogt : logt ≤ K_log * L)
    (hlogU : logU ≤ K_log * L)
    (hlogU_nn : 0 ≤ logU)
    (hexp : expTotal ≤ K_exp * (h ^ ((1 : ℝ) / 4) + L)) :
    2 * logt + expTotal * logU ≤ h ^ ((1 : ℝ) / 2) / 3 := by
  have hh_pos : 0 < h := by linarith
  have h14_ge1 : (1 : ℝ) ≤ h ^ ((1 : ℝ) / 4) := Real.one_le_rpow hh (by norm_num)
  have h14_sq : h ^ ((1 : ℝ) / 4) * h ^ ((1 : ℝ) / 4) = h ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_add hh_pos]; congr 1; norm_num
  have h12_nn : 0 ≤ h ^ ((1 : ℝ) / 2) := Real.rpow_nonneg hh_pos.le _
  have hL_le_14 : L ≤ h ^ ((1 : ℝ) / 4) := by nlinarith
  have hterm1 : 2 * logt ≤ 2 * K_log * c * h ^ ((1 : ℝ) / 2) := by
    calc
      2 * logt ≤ 2 * (K_log * L) := by linarith
      _ ≤ 2 * K_log * (c * h ^ ((1 : ℝ) / 4)) := by nlinarith
      _ ≤ 2 * K_log * c * (h ^ ((1 : ℝ) / 4) * h ^ ((1 : ℝ) / 4)) := by
          have h14_le : h ^ ((1 : ℝ) / 4) ≤ h ^ ((1 : ℝ) / 4) * h ^ ((1 : ℝ) / 4) := by nlinarith
          have hnn : 0 ≤ 2 * K_log * c := by positivity
          nlinarith
      _ = 2 * K_log * c * h ^ ((1 : ℝ) / 2) := by rw [h14_sq]
  have hterm2 : expTotal * logU ≤ 2 * K_exp * K_log * c * h ^ ((1 : ℝ) / 2) := by
    have hsum_le : h ^ ((1 : ℝ) / 4) + L ≤ 2 * h ^ ((1 : ℝ) / 4) := by linarith
    have hK_sum_nn : 0 ≤ K_exp * (h ^ ((1 : ℝ) / 4) + L) := by positivity
    calc
      expTotal * logU
        ≤ (K_exp * (h ^ ((1 : ℝ) / 4) + L)) * logU := mul_le_mul_of_nonneg_right hexp hlogU_nn
      _ ≤ (K_exp * (h ^ ((1 : ℝ) / 4) + L)) * (K_log * L) :=
          mul_le_mul_of_nonneg_left hlogU hK_sum_nn
      _ ≤ (K_exp * (2 * h ^ ((1 : ℝ) / 4))) * (K_log * (c * h ^ ((1 : ℝ) / 4))) := by gcongr
      _ = 2 * K_exp * K_log * c * (h ^ ((1 : ℝ) / 4) * h ^ ((1 : ℝ) / 4)) := by ring
      _ = 2 * K_exp * K_log * c * h ^ ((1 : ℝ) / 2) := by rw [h14_sq]
  have hcomb : (2 * K_log * c + 2 * K_exp * K_log * c) ≤ 1 / 3 := by linarith
  calc
    2 * logt + expTotal * logU
      ≤ (2 * K_log * c + 2 * K_exp * K_log * c) * h ^ ((1 : ℝ) / 2) := by linarith
    _ ≤ (1 / 3 : ℝ) * h ^ ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_right hcomb h12_nn
    _ = h ^ ((1 : ℝ) / 2) / 3 := by ring

/-- Concrete root log-rank assembly (`95W §1`):
for `t ≥ 1`, `U ≥ 2`, `log_2(t² * U^{A_ceil + 2(t-1) + 2 l + 2 B_sum})` equals
`2 log_2 t + (A_ceil + 2(t-1) + 2 l + 2 B_sum) log_2 U`. -/
theorem root_local_product_log2_eq {t U A_ceil l B_sum : ℕ} (ht : 1 ≤ t) (hU : 1 ≤ U) :
    Real.logb 2 (((t : ℝ) ^ 2) * (U : ℝ) ^ (A_ceil + 2 * (t - 1) + 2 * l + 2 * B_sum)) =
      2 * Real.logb 2 (t : ℝ) +
        ((A_ceil + 2 * (t - 1) + 2 * l + 2 * B_sum : ℕ) : ℝ) * Real.logb 2 (U : ℝ) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hU_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU
  rw [Real.logb_mul (pow_pos ht_pos 2).ne' (pow_pos hU_pos _).ne',
      Real.logb_pow, Real.logb_pow]
  norm_num

/-- Leaf unit-circle contradiction (`95W §1`, Leaves):
for `e = 2^{-60}` and any `N ≥ 1`, `(3 N + 1) * (64 * 27)^N * e^{N / 4} < 1`. -/
theorem leaf_unit_circle_contradiction {N : ℕ} (hN : 1 ≤ N) :
    ((3 * N + 1 : ℕ) : ℝ) * ((64 * 27 : ℝ) ^ N) * ((2 : ℝ) ^ (-(60 : ℝ))) ^ ((N : ℝ) / 4) < 1 := by
  have hpow : ((2 : ℝ) ^ (-(60 : ℝ))) ^ ((N : ℝ) / 4) = ((2 : ℝ) ^ (-(15 : ℝ))) ^ N := by
    rw [← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ (-(15 : ℝ))) N,
      ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  rw [hpow, mul_assoc, ← mul_pow]
  have hbase : (64 * 27 : ℝ) * (2 : ℝ) ^ (-(15 : ℝ)) < 1 / 16 := by
    have h2 : (2 : ℝ) ^ (-(15 : ℝ)) = 1 / 32768 := by
      rw [show (-(15 : ℝ)) = -((15 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_natCast]
      norm_num
    rw [h2]; norm_num
  have hbase_nn : 0 ≤ (64 * 27 : ℝ) * (2 : ℝ) ^ (-(15 : ℝ)) := by positivity
  have hpow_lt : ((64 * 27 : ℝ) * (2 : ℝ) ^ (-(15 : ℝ))) ^ N < (1 / 16 : ℝ) ^ N :=
    pow_lt_pow_left₀ hbase hbase_nn (by omega)
  have hlin_le : ((3 * N + 1 : ℕ) : ℝ) ≤ (16 : ℝ) ^ N := by
    have hnat : ∀ n : ℕ, 1 ≤ n → 3 * n + 1 ≤ 16 ^ n := by
      intro n hn
      induction n with
      | zero => omega
      | succ k ih =>
        by_cases hk : k = 0
        · subst hk; norm_num
        · have ih' : 3 * k + 1 ≤ 16 ^ k := ih (by omega)
          have h16 : 16 ^ (k + 1) = 16 * 16 ^ k := by ring
          omega
    exact_mod_cast hnat N hN
  have hpos : (0 : ℝ) < ((3 * N + 1 : ℕ) : ℝ) := by positivity
  calc
    ((3 * N + 1 : ℕ) : ℝ) * ((64 * 27 : ℝ) * (2 : ℝ) ^ (-(15 : ℝ))) ^ N
      < ((3 * N + 1 : ℕ) : ℝ) * (1 / 16 : ℝ) ^ N := mul_lt_mul_of_pos_left hpow_lt hpos
    _ ≤ (16 : ℝ) ^ N * (1 / 16 : ℝ) ^ N :=
        mul_le_mul_of_nonneg_right hlin_le (by positivity)
    _ = ((16 : ℝ) * (1 / 16 : ℝ)) ^ N := (mul_pow _ _ N).symm
    _ = 1 := by norm_num

/-! ### 1D. Exact Scalar-Inverse Reset Obstruction (`d ≥ b - 2`) & Cauchy–Schwarz Bound -/

/-- Explicit Lagrange annihilator weights on `n` distinct field elements `f : Fin n → K`:
`c_k = (∏_{j ≠ k} (f_k - f_j))⁻¹`. -/
noncomputable def lagrangeAnnihilatorWeight {K : Type*} [Field K] {n : ℕ}
    (f : Fin n → K) (k : Fin n) : K :=
  (∏ j ∈ Finset.univ.erase k, (f k - f j))⁻¹

/-- Leading-coefficient identity via Lagrange interpolation and univariate root counting:
for `n ≥ 1` distinct points `f : Fin n → K` and ANY polynomial `Q : Polynomial K` with
`Q.natDegree < n`, `∑ k, lagrangeAnnihilatorWeight f k * Q.eval (f k) = Q.coeff (n - 1)`. -/
theorem lagrange_sum_eq_coeff {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    (f : Fin n → K) (hinj : Function.Injective f) (Q : Polynomial K) (hdeg : Q.natDegree < n) :
    ∑ k : Fin n, lagrangeAnnihilatorWeight f k * Q.eval (f k) = Q.coeff (n - 1) := by
  classical
  -- Construct Lagrange basis polynomials L_k(X) = c_k * ∏_{j ≠ k} (X - f_j)
  let L : Fin n → Polynomial K := fun k =>
    Polynomial.C (lagrangeAnnihilatorWeight f k) *
      ∏ j ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (f j))
  have hden_ne : ∀ k : Fin n, (∏ j ∈ Finset.univ.erase k, (f k - f j)) ≠ 0 := by
    intro k
    refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    exact sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hj) (hinj h.symm)
  have hL_eval : ∀ k i : Fin n, (L k).eval (f i) = if i = k then 1 else 0 := by
    intro k i
    dsimp only [L]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    simp_rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    by_cases hik : i = k
    · subst hik
      simp only [↓reduceIte, lagrangeAnnihilatorWeight]
      exact inv_mul_cancel₀ (hden_ne i)
    · simp only [hik, ↓reduceIte]
      have hi_mem : i ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩
      rw [Finset.prod_eq_zero hi_mem (sub_self (f i)), mul_zero]
  -- Define interpolant R = ∑ k, Q(f k) * L_k; show Q = R by univariate root counting
  let R : Polynomial K := ∑ k : Fin n, Polynomial.C (Q.eval (f k)) * L k
  have hL_monic_prod : ∀ k : Fin n,
      (∏ j ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (f j))).Monic :=
    fun k => Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (f j)
  have hL_deg_prod : ∀ k : Fin n,
      (∏ j ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (f j))).natDegree = n - 1 := by
    intro k
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C (f j))]
    simp [Finset.card_erase_of_mem (Finset.mem_univ k)]
  have hL_deg_le : ∀ k : Fin n, (L k).natDegree ≤ n - 1 := by
    intro k
    dsimp only [L]
    calc
      (Polynomial.C (lagrangeAnnihilatorWeight f k) *
          ∏ j ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (f j))).natDegree
        ≤ (Polynomial.C (lagrangeAnnihilatorWeight f k)).natDegree +
            (∏ j ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (f j))).natDegree :=
          Polynomial.natDegree_mul_le
      _ = n - 1 := by rw [Polynomial.natDegree_C, zero_add, hL_deg_prod k]
  have hR_deg_le : R.natDegree ≤ n - 1 := by
    dsimp only [R]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun k _ => ?_⟩
    calc
      (Polynomial.C (Q.eval (f k)) * L k).natDegree
        ≤ (Polynomial.C (Q.eval (f k))).natDegree + (L k).natDegree := Polynomial.natDegree_mul_le
      _ ≤ n - 1 := by rw [Polynomial.natDegree_C, zero_add]; exact hL_deg_le k
  have hQR_eq : Q = R := by
    by_contra hne
    have hsub_ne : Q - R ≠ 0 := sub_ne_zero.mpr hne
    have hsub_deg : (Q - R).natDegree ≤ n - 1 :=
      (Polynomial.natDegree_sub_le Q R).trans (max_le (by omega) hR_deg_le)
    have hroot : ∀ i : Fin n, (Q - R).eval (f i) = 0 := by
      intro i
      rw [Polynomial.eval_sub]
      have hRi : R.eval (f i) = Q.eval (f i) := by
        dsimp only [R]
        change Polynomial.evalRingHom (f i) (∑ k : Fin n, Polynomial.C (Q.eval (f k)) * L k) = Q.eval (f i)
        rw [map_sum]
        simp_rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, hL_eval]
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki; simp [hki.symm]
        · simp
      rw [hRi, sub_self]
    have hsub_roots : Finset.univ.image f ⊆ (Q - R).roots.toFinset := by
      intro x hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨i, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne]
      exact hroot i
    have hcard_img : (Finset.univ.image f).card = n := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hle_roots : n ≤ (Q - R).natDegree := by
      calc
        n = (Finset.univ.image f).card := hcard_img.symm
        _ ≤ (Q - R).roots.toFinset.card := Finset.card_le_card hsub_roots
        _ ≤ (Q - R).roots.card := Multiset.toFinset_card_le _
        _ ≤ (Q - R).natDegree := Polynomial.card_roots' (Q - R)
    omega
  -- Extract the (n - 1)-th coefficient of Q = R
  have hL_coeff : ∀ k : Fin n, (L k).coeff (n - 1) = lagrangeAnnihilatorWeight f k := by
    intro k
    dsimp only [L]
    rw [Polynomial.coeff_C_mul]
    have hlead : (∏ j ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (f j))).coeff (n - 1) = 1 := by
      rw [← hL_deg_prod k]
      exact (hL_monic_prod k).leadingCoeff
    rw [hlead, mul_one]
  conv_rhs => rw [hQR_eq]
  dsimp only [R]
  have hsum_coeff :
      (∑ k : Fin n, Polynomial.C (Q.eval (f k)) * L k).coeff (n - 1) =
        ∑ k : Fin n, (Polynomial.C (Q.eval (f k)) * L k).coeff (n - 1) :=
    map_sum (Polynomial.lcoeff K (n - 1)) _ _
  rw [hsum_coeff]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.coeff_C_mul, hL_coeff k, mul_comm]

/-- **Exact Scalar-Inverse Annihilator Theorem (`95W §1`):**
On `d + 2` distinct nonzero field elements `f : Fin (d + 2) → K`, the Lagrange weights
`c_k = lagrangeAnnihilatorWeight f k` annihilate EVERY polynomial of degree `≤ d` (in particular
every monomial `f_k^m` for `0 ≤ m ≤ d`), while
`∑ k, c_k * (f k)⁻¹ = -(∏ j, (-f j))⁻¹ ≠ 0`! -/
theorem lagrange_annihilator_kills_deg_le_not_inv {K : Type*} [Field K] {d : ℕ}
    (f : Fin (d + 2) → K) (hinj : Function.Injective f) (hnz : ∀ k, f k ≠ 0) :
    (∀ (p : Polynomial K), p.natDegree ≤ d →
      ∑ k : Fin (d + 2), lagrangeAnnihilatorWeight f k * p.eval (f k) = 0) ∧
    (∀ m : ℕ, m ≤ d →
      ∑ k : Fin (d + 2), lagrangeAnnihilatorWeight f k * (f k) ^ m = 0) ∧
    (∑ k : Fin (d + 2), lagrangeAnnihilatorWeight f k * (f k)⁻¹ =
      -(∏ j : Fin (d + 2), (-f j))⁻¹) ∧
    (∑ k : Fin (d + 2), lagrangeAnnihilatorWeight f k * (f k)⁻¹ ≠ 0) := by
  have hn : 1 ≤ d + 2 := by omega
  have hkill_poly : ∀ (p : Polynomial K), p.natDegree ≤ d →
      ∑ k : Fin (d + 2), lagrangeAnnihilatorWeight f k * p.eval (f k) = 0 := by
    intro p hp
    rw [lagrange_sum_eq_coeff hn f hinj p (by omega)]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hkill_monom : ∀ m : ℕ, m ≤ d →
      ∑ k : Fin (d + 2), lagrangeAnnihilatorWeight f k * (f k) ^ m = 0 := by
    intro m hm
    have hdeg : ((Polynomial.X : Polynomial K) ^ m).natDegree ≤ d := by
      simpa using hm
    simpa [Polynomial.eval_pow, Polynomial.eval_X] using hkill_poly (Polynomial.X ^ m) hdeg
  -- Compute ∑ c_k f_k⁻¹ via F(X) = ∏ (X - f_j): F(X) - F(0) = X * R(X), R monic of deg d + 1
  let F : Polynomial K := ∏ j : Fin (d + 2), (Polynomial.X - Polynomial.C (f j))
  have hF_monic : F.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (f j)
  have hF_deg : F.natDegree = d + 2 := by
    dsimp only [F]
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C (f j))]
    simp
  have hF_zero : F.eval 0 = ∏ j : Fin (d + 2), (-f j) := by
    dsimp only [F]
    rw [Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun j _ => by simp
  have hF_zero_ne : F.eval 0 ≠ 0 := by
    rw [hF_zero]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => neg_ne_zero.mpr (hnz j)
  have hF_sub_zero : (F - Polynomial.C (F.eval 0)).eval 0 = 0 := by simp
  obtain ⟨R, hR_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hF_sub_zero
  simp only [map_zero, sub_zero] at hR_eq
  have hR_coeff : ∀ m : ℕ, R.coeff m = (F - Polynomial.C (F.eval 0)).coeff (m + 1) := by
    intro m
    rw [hR_eq, Polynomial.coeff_X_mul]
  have hR_deg : R.natDegree = d + 1 := by
    have hsub_deg : (F - Polynomial.C (F.eval 0)).natDegree = d + 2 := by
      rw [Polynomial.natDegree_sub_C, hF_deg]
    have hR_ne : R ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hR_eq
      have h1 := congrArg Polynomial.natDegree hR_eq
      rw [hsub_deg, Polynomial.natDegree_zero] at h1
      omega
    have hXR := Polynomial.natDegree_X_mul hR_ne
    rw [← hR_eq, hsub_deg] at hXR
    omega
  have hR_lead : R.coeff (d + 1) = 1 := by
    rw [hR_coeff (d + 1), Polynomial.coeff_sub, Polynomial.coeff_C,
      ite_eq_right_iff.mpr (by omega), sub_zero]
    have : d + 1 + 1 = F.natDegree := by omega
    rw [this]
    exact hF_monic.leadingCoeff
  have hR_eval : ∀ k : Fin (d + 2), R.eval (f k) = -(F.eval 0) * (f k)⁻¹ := by
    intro k
    have hFk : F.eval (f k) = 0 := by
      dsimp only [F]
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
    have hev := congrArg (Polynomial.eval (f k)) hR_eq
    simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
      hFk, zero_sub] at hev
    apply mul_left_cancel₀ (hnz k)
    calc
      f k * R.eval (f k) = -F.eval 0 := hev.symm
      _ = f k * (-F.eval 0 * (f k)⁻¹) := by field_simp [hnz k]
  have hsum_R : ∑ k : Fin (d + 2), lagrangeAnnihilatorWeight f k * R.eval (f k) = 1 := by
    have h := lagrange_sum_eq_coeff hn f hinj R (by omega)
    simpa [hR_lead] using h
  have hsum_inv :
      ∑ k : Fin (d + 2), lagrangeAnnihilatorWeight f k * (f k)⁻¹ = -(F.eval 0)⁻¹ := by
    have h1 : (-F.eval 0) * ∑ k : Fin (d + 2), lagrangeAnnihilatorWeight f k * (f k)⁻¹ = 1 := by
      rw [Finset.mul_sum]
      calc
        ∑ k : Fin (d + 2), (-F.eval 0) * (lagrangeAnnihilatorWeight f k * (f k)⁻¹)
          = ∑ k : Fin (d + 2), lagrangeAnnihilatorWeight f k * R.eval (f k) := by
              refine Finset.sum_congr rfl fun k _ => by rw [hR_eval k]; ring
        _ = 1 := hsum_R
    apply mul_left_cancel₀ (neg_ne_zero.mpr hF_zero_ne)
    rw [h1, mul_neg, neg_mul, neg_neg, mul_inv_cancel₀ hF_zero_ne]
  have hsum_inv' :
      ∑ k : Fin (d + 2), lagrangeAnnihilatorWeight f k * (f k)⁻¹ =
        -(∏ j : Fin (d + 2), (-f j))⁻¹ := by
    rwa [hF_zero] at hsum_inv
  have hsum_ne : ∑ k : Fin (d + 2), lagrangeAnnihilatorWeight f k * (f k)⁻¹ ≠ 0 := by
    rw [hsum_inv]
    exact neg_ne_zero.mpr (inv_ne_zero hF_zero_ne)
  exact ⟨hkill_poly, hkill_monom, hsum_inv', hsum_ne⟩

/-- A `b × b` real matrix of rank strictly less than `b` has determinant `0`. -/
theorem det_eq_zero_of_rank_lt {b : ℕ} (M : Matrix (Fin b) (Fin b) ℝ) (hrank : M.rank < b) :
    M.det = 0 := by
  by_contra hdet
  have hmul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet)
  have hsurj : Function.Surjective M.mulVecLin := by
    intro v
    refine ⟨M⁻¹.mulVec v, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  have hrange : LinearMap.range M.mulVecLin = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hfull : M.rank = b := by
    change Module.finrank ℝ (LinearMap.range M.mulVecLin) = b
    rw [hrange, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  omega

/-- **Exact Scalar-Inverse Reset Obstruction (`95W §1`):**
Let `b ≥ 3` and let `f : Fin (b - 1) → ℝ` be `b - 1` distinct nonzero real values.
If `I_b / f` on these `b - 1` values is a limit (as `n → ∞`) of degree-`≤ d` matrix polynomials
`P_n(x) = ∑_{m ≤ d} x^m A_{n,m}` plus arbitrary pointwise rank-`≤ 1` matrices `E_n(k)`,
then NECESSARILY `b - 2 ≤ d`!
(And `d = b - 2` IS attained by `Seam94W.strictLowerPoly`!) -/
theorem scalar_inverse_reset_obstruction {b d : ℕ} (hb : 3 ≤ b)
    (f : Fin (b - 1) → ℝ) (hinj : Function.Injective f) (hnz : ∀ k, f k ≠ 0)
    (A : ℕ → Fin (d + 1) → Matrix (Fin b) (Fin b) ℝ)
    (E : ℕ → Fin (b - 1) → Matrix (Fin b) (Fin b) ℝ)
    (hE_rank : ∀ n k, (E n k).rank ≤ 1)
    (htend : ∀ k : Fin (b - 1),
      Filter.Tendsto
        (fun n => (∑ m : Fin (d + 1), (f k) ^ m.1 • A n m) + E n k)
        Filter.atTop
        (nhds ((f k)⁻¹ • (1 : Matrix (Fin b) (Fin b) ℝ)))) :
    b - 2 ≤ d := by
  by_contra hlt
  have hd2_le : d + 2 ≤ b - 1 := by omega
  have hd2_lt_b : d + 2 < b := by omega
  -- Restrict to the first d + 2 distinct nonzero values
  let emb : Fin (d + 2) → Fin (b - 1) := fun k => ⟨k.1, lt_of_lt_of_le k.2 hd2_le⟩
  let g : Fin (d + 2) → ℝ := fun k => f (emb k)
  have hginj : Function.Injective g := by
    intro k₁ k₂ h
    have h1 := hinj h
    exact Fin.ext (by simpa [emb] using congrArg Fin.val h1)
  have hgnz : ∀ k, g k ≠ 0 := fun k => hnz (emb k)
  let c : Fin (d + 2) → ℝ := lagrangeAnnihilatorWeight g
  obtain ⟨_, hkill_monom, _, hinv_ne⟩ := lagrange_annihilator_kills_deg_le_not_inv g hginj hgnz
  -- Linear combination S n = ∑ k, c k • M n (emb k) kills all degree-≤ d matrix polynomials
  let S : ℕ → Matrix (Fin b) (Fin b) ℝ := fun n =>
    ∑ k : Fin (d + 2), c k • ((∑ m : Fin (d + 1), (g k) ^ m.1 • A n m) + E n (emb k))
  have hS_eq_E : ∀ n, S n = ∑ k : Fin (d + 2), c k • E n (emb k) := by
    intro n
    dsimp only [S]
    simp_rw [smul_add, Finset.sum_add_distrib]
    have hpoly_zero :
        ∑ k : Fin (d + 2), c k • (∑ m : Fin (d + 1), (g k) ^ m.1 • A n m) = 0 := by
      simp_rw [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [← Finset.sum_smul, hkill_monom m.1 (Nat.le_of_lt_succ m.2), zero_smul]
    rw [hpoly_zero, zero_add]
  -- Hence rank(S n) ≤ d + 2 < b, so det(S n) = 0 for every n
  have hS_det_zero : ∀ n, (S n).det = 0 := by
    intro n
    have hrank : (S n).rank ≤ d + 2 := by
      rw [hS_eq_E n]
      have hsum_r : ∀ s : Finset (Fin (d + 2)),
          (∑ k ∈ s, c k • E n (emb k)).rank ≤ s.card := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
          calc
            (c a • E n (emb a) + ∑ k ∈ s, c k • E n (emb k)).rank
              ≤ (c a • E n (emb a)).rank + (∑ k ∈ s, c k • E n (emb k)).rank :=
                matrix_rank_add_le _ _
            _ ≤ (E n (emb a)).rank + s.card :=
                Nat.add_le_add (matrix_rank_smul_le _ _) ih
            _ ≤ 1 + s.card := Nat.add_le_add_right (hE_rank n (emb a)) _
            _ = s.card + 1 := by omega
      simpa using hsum_r Finset.univ
    exact det_eq_zero_of_rank_lt (S n) (lt_of_le_of_lt hrank hd2_lt_b)
  -- Yet S n → (∑ k, c k * (g k)⁻¹) • I_b, whose determinant is nonzero!
  have hS_tend : Filter.Tendsto S Filter.atTop
      (nhds ((∑ k : Fin (d + 2), c k * (g k)⁻¹) • (1 : Matrix (Fin b) (Fin b) ℝ))) := by
    have hsum_tend_gen : ∀ s : Finset (Fin (d + 2)),
        Filter.Tendsto
          (fun n => ∑ k ∈ s, c k • ((∑ m : Fin (d + 1), (g k) ^ m.1 • A n m) + E n (emb k)))
          Filter.atTop
          (nhds (∑ k ∈ s, c k • ((g k)⁻¹ • (1 : Matrix (Fin b) (Fin b) ℝ)))) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact tendsto_const_nhds
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ((htend (emb a)).const_smul (c a)).add ih
    have hsum_tend := hsum_tend_gen Finset.univ
    have hlim_eq :
        ∑ k : Fin (d + 2), c k • ((g k)⁻¹ • (1 : Matrix (Fin b) (Fin b) ℝ)) =
          (∑ k : Fin (d + 2), c k * (g k)⁻¹) • (1 : Matrix (Fin b) (Fin b) ℝ) := by
      simp_rw [smul_smul, ← Finset.sum_smul]
    rwa [hlim_eq] at hsum_tend
  have hdet_tend : Filter.Tendsto (fun n => (S n).det) Filter.atTop
      (nhds (((∑ k : Fin (d + 2), c k * (g k)⁻¹) • (1 : Matrix (Fin b) (Fin b) ℝ)).det)) :=
    (continuous_id.matrix_det.continuousAt.tendsto).comp hS_tend
  have hdet_zero_tend : Filter.Tendsto (fun n => (S n).det) Filter.atTop (nhds 0) := by
    simp_rw [hS_det_zero]
    exact tendsto_const_nhds
  have hdet_eq_zero :
      ((∑ k : Fin (d + 2), c k * (g k)⁻¹) • (1 : Matrix (Fin b) (Fin b) ℝ)).det = 0 :=
    tendsto_nhds_unique hdet_tend hdet_zero_tend
  rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hdet_eq_zero
  exact pow_ne_zero b hinv_ne hdet_eq_zero

/-- Sharpness witness (`95W §1`): `Seam94W.strictLowerPoly` attains degree `≤ b - 2`
for every `b ≥ 2` and all entries `(i, j)`. -/
theorem strictLowerPoly_attains_b_sub_two {b : ℕ} (hb : 2 ≤ b) (z : ℝ) (i j : Fin b) :
    (strictLowerPoly b z i j).natDegree ≤ b - 2 := by
  unfold strictLowerPoly
  split_ifs with hlt
  · calc
      (Polynomial.C (z⁻¹ ^ (i.1 - j.1)) * Polynomial.X ^ (i.1 - j.1 - 1)).natDegree
        ≤ (Polynomial.C (z⁻¹ ^ (i.1 - j.1))).natDegree +
            (Polynomial.X ^ (i.1 - j.1 - 1) : Polynomial ℝ).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 0 + (i.1 - j.1 - 1) := by
          gcongr
          · simp
          · exact Polynomial.natDegree_X_pow_le _
      _ ≤ b - 2 := by omega
  · simp

/-- **Cauchy–Schwarz Reset Cost Obstruction (`95W §1`):**
Whenever `l` resets have positive block sizes `b_1, ..., b_l > 0` with `∑ 1 / b_i ≤ ρ` (`ρ > 0`),
the sum of optimal single-step reset degrees `b_i - 2` satisfies
`∑_{i = 1}^l (b_i - 2) ≥ l² / ρ - 2 l`. -/
theorem cauchy_reset_degree_obstruction {l : ℕ} (b : Fin l → ℝ) (ρ : ℝ)
    (hb : ∀ i, 0 < b i) (hρ : 0 < ρ) (hbudget : ∑ i : Fin l, (b i)⁻¹ ≤ ρ) :
    (l : ℝ) ^ 2 / ρ - 2 * (l : ℝ) ≤ ∑ i : Fin l, (b i - 2) := by
  have hcs := cauchy_rank_accounting_obstruction b ρ hb hρ hbudget
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

end Part1_TriangularFiltrationAndResetObstruction

/-! ============================================================================================
## Part II (`95W §§2–3`): Arbitrary-Fixed-Depth `TC⁰_d` Collapse Recurrence
============================================================================================ -/

section Part2_TC0dCollapseRecurrence

/-! ### 2A. Depth-3 Margin Budget & `Ω(n² / log^{10} n)` Wire Accounting (`95W §2`) -/

/-- Depth-3 expected degree-budget bound (`95W §2`):
whenever `W ≤ 2^{-30} b² / L²` (`b > 0`, `L > 0`) and `ED ≤ 20000 L² W / b`,
we have `ED < b / 100`. -/
theorem depth3_expected_deg_lt {W b L ED : ℝ} (hb : 0 < b) (hL : 0 < L)
    (hW : W ≤ (2 : ℝ) ^ (-(30 : ℤ)) * b ^ 2 / L ^ 2)
    (hED : ED ≤ 20000 * L ^ 2 * W / b) :
    ED < b / 100 := by
  have h1 : 20000 * L ^ 2 * W / b ≤ 20000 * (2 : ℝ) ^ (-(30 : ℤ)) * b := by
    have hmul : 20000 * L ^ 2 * W ≤ 20000 * L ^ 2 * ((2 : ℝ) ^ (-(30 : ℤ)) * b ^ 2 / L ^ 2) :=
      mul_le_mul_of_nonneg_left hW (by positivity)
    have hsimp : 20000 * L ^ 2 * ((2 : ℝ) ^ (-(30 : ℤ)) * b ^ 2 / L ^ 2) / b =
        20000 * (2 : ℝ) ^ (-(30 : ℤ)) * b := by
      field_simp [hb.ne', hL.ne']
    rw [← hsimp]
    exact div_le_div_of_nonneg_right hmul hb.le
  have hc : (20000 : ℝ) * (2 : ℝ) ^ (-(30 : ℤ)) < 1 / 100 := by norm_num
  have h2 : 20000 * (2 : ℝ) ^ (-(30 : ℤ)) * b < (1 / 100 : ℝ) * b :=
    mul_lt_mul_of_pos_right hc hb
  linarith

/-- Depth-3 margin restoration check (`95W §2`):
when `u ≥ 1000 (L + T + d / b)` (`L ≥ 1`, `T ≥ 0`, `d / b ≥ 0`) and `Z ≤ 10 (L + d / b)`,
the total restored margin cost satisfies `40 (T + Z) / u < 1`. -/
theorem depth3_margin_restoration_lt_one {u L T Z d b : ℝ}
    (hL : 1 ≤ L) (hT : 0 ≤ T) (hdb : 0 ≤ d / b)
    (hu : 1000 * (L + T + d / b) ≤ u) (hZ : Z ≤ 10 * (L + d / b)) :
    40 * (T + Z) / u < 1 := by
  have hu_pos : 0 < u := by linarith
  rw [div_lt_one hu_pos]
  linarith

/-- Depth-3 asymptotic wire rate (`95W §2`):
with `k ≤ C_k * logn^4`, `b ≥ n / (2 k)`, `L ≤ 2 * logn` (`n > 0`, `logn > 0`, `C_k > 0`),
the threshold `2^{-30} b² / L²` is at least `2^{-34} C_k^{-2} * n² / logn^{10}`. -/
theorem depth3_wire_rate_log10 {n logn C_k k b L : ℝ}
    (hn : 0 < n) (hlog : 0 < logn) (hCk : 0 < C_k) (hk_pos : 0 < k) (hL_pos : 0 < L)
    (hk : k ≤ C_k * logn ^ 4) (hb : n / (2 * k) ≤ b) (hL : L ≤ 2 * logn) :
    (2 : ℝ) ^ (-(34 : ℤ)) / C_k ^ 2 * (n ^ 2 / logn ^ 10) ≤
      (2 : ℝ) ^ (-(30 : ℤ)) * b ^ 2 / L ^ 2 := by
  have hb_lb : n / (2 * C_k * logn ^ 4) ≤ b := by
    have h1 : n / (2 * C_k * logn ^ 4) ≤ n / (2 * k) := by
      apply div_le_div_of_nonneg_left hn.le (by positivity)
      linarith
    exact h1.trans hb
  have hb_sq : (n / (2 * C_k * logn ^ 4)) ^ 2 ≤ b ^ 2 :=
    pow_le_pow_left₀ (by positivity) hb_lb 2
  have hL_sq : L ^ 2 ≤ (2 * logn) ^ 2 := pow_le_pow_left₀ hL_pos.le hL 2
  have hdiv : (n / (2 * C_k * logn ^ 4)) ^ 2 / (2 * logn) ^ 2 ≤ b ^ 2 / L ^ 2 :=
    div_le_div₀ (by positivity) hb_sq (pow_pos hL_pos 2) hL_sq
  have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(30 : ℤ)))
  have hsimp : (2 : ℝ) ^ (-(30 : ℤ)) * ((n / (2 * C_k * logn ^ 4)) ^ 2 / (2 * logn) ^ 2) =
      (2 : ℝ) ^ (-(34 : ℤ)) / C_k ^ 2 * (n ^ 2 / logn ^ 10) := by
    field_simp [hCk.ne', hlog.ne']
  have hrhs : (2 : ℝ) ^ (-(30 : ℤ)) * (b ^ 2 / L ^ 2) = (2 : ℝ) ^ (-(30 : ℤ)) * b ^ 2 / L ^ 2 := by
    ring
  linarith

/-! ### 2B. One-Step Pre-Sampling Margin Freezing & Small-Gate Pair Collision (`95W §3`) -/

/-- Large-gate support cutoff `d_0 = 2^{30} A L²` (`95W §3`). -/
def stepD0 (A L : ℝ) : ℝ := (2 : ℝ) ^ (30 : ℕ) * A * L ^ 2

/-- Independent coordinate sampling probability `p = 2^{-12} / (A d_0)` (`95W §3`). -/
noncomputable def stepP (A L : ℝ) : ℝ := (2 : ℝ) ^ (-(12 : ℤ)) / (A * stepD0 A L)

/-- Updated first-layer wire-density factor `A' = 2^{38} A B L²` (`95W §3`). -/
def stepNextA (A B L : ℝ) : ℝ := (2 : ℝ) ^ (38 : ℕ) * A * B * L ^ 2

/-- Updated total counted wire-density factor `B' = 2^{46} A² B L²` (`95W §3`). -/
def stepNextB (A B L : ℝ) : ℝ := (2 : ℝ) ^ (46 : ℕ) * A ^ 2 * B * L ^ 2

theorem stepP_eq (A L : ℝ) :
    stepP A L = 1 / ((2 : ℝ) ^ (42 : ℕ) * A ^ 2 * L ^ 2) := by
  unfold stepP stepD0
  have h2 : (2 : ℝ) ^ (-(12 : ℤ)) = 1 / (2 : ℝ) ^ (12 : ℕ) := by norm_num
  rw [h2, div_div]
  congr 1
  ring

theorem stepP_pos {A L : ℝ} (hA : 0 < A) (hL : 0 < L) : 0 < stepP A L := by
  rw [stepP_eq]; positivity

/-- **Pre-Sampling Large-Gate Degree Sum Bound (`95W §3`):**
For any family of large first-layer gates (`d_i > d_0 = 2^{30} A L²`) with total support
`∑_i d_i ≤ A N` (`A ≥ 1`, `L ≥ 1`, `N > 0`) and powers `u_i = ⌈1000 (L + p d_i)⌉`, the
margin degree sum `D = L * ∑_i u_i` satisfies
`D ≤ 1001 L A N (L / d_0 + p) < N / 10⁴`. -/
theorem presampling_large_gate_degree_bound {ι : Type*} (S : Finset ι) (d : ι → ℝ)
    {A L N : ℝ} (hA : 1 ≤ A) (hL : 1 ≤ L) (hN : 0 < N)
    (hlarge : ∀ i ∈ S, stepD0 A L < d i)
    (hsum_d : ∑ i ∈ S, d i ≤ A * N) :
    let d0 := stepD0 A L
    let p := stepP A L
    let D : ℝ := L * ∑ i ∈ S, (Nat.ceil (1000 * (L + p * d i)) : ℝ)
    D ≤ 1001 * L * A * N * (L / d0 + p) ∧
      1001 * L * A * N * (L / d0 + p) < N / 10000 := by
  intro d0 p D
  have hA_pos : 0 < A := by linarith
  have hL_pos : 0 < L := by linarith
  have hd0_pos : 0 < d0 := by dsimp only [d0, stepD0]; positivity
  have hp_pos : 0 < p := stepP_pos hA_pos hL_pos
  have hcard_le : (S.card : ℝ) ≤ A * N / d0 := by
    rw [le_div_iff₀ hd0_pos]
    calc
      (S.card : ℝ) * d0 = ∑ _i ∈ S, d0 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ S, d i := Finset.sum_le_sum fun i hi => (hlarge i hi).le
      _ ≤ A * N := hsum_d
  have hceil_le : ∀ i ∈ S, (Nat.ceil (1000 * (L + p * d i)) : ℝ) ≤ 1001 * (L + p * d i) := by
    intro i hi
    have hdi_pos : 0 < d i := lt_trans hd0_pos (hlarge i hi)
    have hnn : 0 ≤ 1000 * (L + p * d i) := by positivity
    have hlt := Nat.ceil_lt_add_one hnn
    have h1 : 1 ≤ L + p * d i := by nlinarith [mul_pos hp_pos hdi_pos]
    linarith
  have hD_le : D ≤ 1001 * L * A * N * (L / d0 + p) := by
    dsimp only [D]
    calc
      L * ∑ i ∈ S, (Nat.ceil (1000 * (L + p * d i)) : ℝ)
        ≤ L * ∑ i ∈ S, 1001 * (L + p * d i) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hceil_le) hL_pos.le
      _ = 1001 * L * ((S.card : ℝ) * L + p * ∑ i ∈ S, d i) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            ← Finset.mul_sum]
          ring
      _ ≤ 1001 * L * ((A * N / d0) * L + p * (A * N)) := by gcongr
      _ = 1001 * L * A * N * (L / d0 + p) := by ring
  have hstrict : 1001 * L * A * N * (L / d0 + p) < N / 10000 := by
    have hfac : L * A * (L / d0 + p) =
        (2 : ℝ) ^ (-(30 : ℤ)) + (2 : ℝ) ^ (-(42 : ℤ)) / (A * L) := by
      dsimp only [d0, p]
      rw [stepP_eq]
      unfold stepD0
      have h30 : (2 : ℝ) ^ (-(30 : ℤ)) = 1 / (2 : ℝ) ^ (30 : ℕ) := by norm_num
      have h42 : (2 : ℝ) ^ (-(42 : ℤ)) = 1 / (2 : ℝ) ^ (42 : ℕ) := by norm_num
      rw [h30, h42]
      field_simp [hA_pos.ne', hL_pos.ne']
    have hAL_ge1 : (1 : ℝ) ≤ A * L := by nlinarith
    have hinv_le : (2 : ℝ) ^ (-(42 : ℤ)) / (A * L) ≤ (2 : ℝ) ^ (-(42 : ℤ)) :=
      div_le_self (by positivity) hAL_ge1
    have hconst : 1001 * ((2 : ℝ) ^ (-(30 : ℤ)) + (2 : ℝ) ^ (-(42 : ℤ))) < 1 / 10000 := by
      norm_num
    have hcoeff_lt : 1001 * (L * A * (L / d0 + p)) < 1 / 10000 := by
      rw [hfac]; linarith
    have heq : 1001 * L * A * N * (L / d0 + p) = (1001 * (L * A * (L / d0 + p))) * N := by ring
    rw [heq]
    nlinarith
  exact ⟨hD_le, hstrict⟩

/-- **Ordered-Pair Small-Gate Deletion Expectation Bound (`95W §3`):**
For small gates (`d_i ≤ d_0`) with total support `∑ d_i ≤ A N`, the ordered-pair collision
deletion bound `∑ p² d_i (d_i - 1) ≤ ∑ p² d_0 d_i` is at most `p² d_0 A N = p N / 4096`. -/
theorem small_gate_pair_deletion_bound {ι : Type*} (S : Finset ι) (d : ι → ℝ)
    {A L N : ℝ} (hA : 0 < A) (hL : 0 < L) (_hN : 0 ≤ N)
    (hd_nn : ∀ i ∈ S, 0 ≤ d i)
    (hsmall : ∀ i ∈ S, d i ≤ stepD0 A L)
    (hsum_d : ∑ i ∈ S, d i ≤ A * N) :
    let d0 := stepD0 A L
    let p := stepP A L
    ∑ i ∈ S, p ^ 2 * d i * (d i - 1) ≤ p ^ 2 * d0 * A * N ∧
      p ^ 2 * d0 * A * N = p * N / 4096 := by
  intro d0 p
  have hd0_pos : 0 < d0 := by dsimp only [d0, stepD0]; positivity
  have hp_pos : 0 < p := stepP_pos hA hL
  have hterm : ∀ i ∈ S, p ^ 2 * d i * (d i - 1) ≤ p ^ 2 * d0 * d i := by
    intro i hi
    have h1 : d i - 1 ≤ d0 := by linarith [hsmall i hi]
    have hnn : 0 ≤ p ^ 2 * d i := by have := hd_nn i hi; positivity
    calc
      p ^ 2 * d i * (d i - 1) ≤ p ^ 2 * d i * d0 := mul_le_mul_of_nonneg_left h1 hnn
      _ = p ^ 2 * d0 * d i := by ring
  have hle : ∑ i ∈ S, p ^ 2 * d i * (d i - 1) ≤ p ^ 2 * d0 * A * N := by
    calc
      ∑ i ∈ S, p ^ 2 * d i * (d i - 1)
        ≤ ∑ i ∈ S, p ^ 2 * d0 * d i := Finset.sum_le_sum hterm
      _ = p ^ 2 * d0 * ∑ i ∈ S, d i := (Finset.mul_sum _ _ _).symm
      _ ≤ p ^ 2 * d0 * (A * N) := mul_le_mul_of_nonneg_left hsum_d (by positivity)
      _ = p ^ 2 * d0 * A * N := by ring
  have heq : p ^ 2 * d0 * A * N = p * N / 4096 := by
    have hpd0A : p * d0 * A = 1 / 4096 := by
      dsimp only [p, d0]
      unfold stepP
      have h12 : (2 : ℝ) ^ (-(12 : ℤ)) = 1 / 4096 := by norm_num
      have hd0_ne : stepD0 A L ≠ 0 := hd0_pos.ne'
      rw [h12]
      field_simp [hA.ne', hd0_ne]
    calc
      p ^ 2 * d0 * A * N = p * (p * d0 * A) * N := by ring
      _ = p * (1 / 4096) * N := by rw [hpd0A]
      _ = p * N / 4096 := by ring
  exact ⟨hle, heq⟩

/-- **One-Step Coexistence & Block-Trimming Survival (`95W §3`):**
When `p b ≥ 128 k` (`k ≥ 1`, `N = k b`):
1. The union of Markov deletion (`1/128`), Markov hit-charge (`1/16`), Markov sampled-exception
   (`32 / 500`), and Chebyshev block-size (`8 k / (p b) ≤ 1/16`) failure probabilities is
   strictly below `1 / 4` (leaving `> 3/4` margin for large-gate union!).
2. Trimming to `⌈k / 2⌉` unspoiled block pairs of size `⌊p b / 4⌋` preserves `N' ≥ p N / 16`. -/
theorem step_coexistence_and_trimming {k b p : ℝ} (hk : 1 ≤ k) (hp : 0 < p) (hb : 0 < b)
    (hpb : 128 * k ≤ p * b) :
    (1 / 128 : ℝ) + 1 / 16 + 32 / 500 + 8 * k / (p * b) < 1 / 4 ∧
      p * (k * b) / 16 ≤ ((Nat.ceil (k / 2) : ℝ)) * ((Nat.floor (p * b / 4) : ℝ)) := by
  have hpb_pos : 0 < p * b := mul_pos hp hb
  have hcheb : 8 * k / (p * b) ≤ 1 / 16 := by
    rw [div_le_iff₀ hpb_pos]; linarith
  refine ⟨by linarith, ?_⟩
  have hceil : k / 2 ≤ (Nat.ceil (k / 2) : ℝ) := Nat.le_ceil (k / 2)
  have hpb_ge8 : 8 ≤ p * b := by linarith
  have hfloor : p * b / 8 ≤ (Nat.floor (p * b / 4) : ℝ) := by
    have hlt := Nat.lt_floor_add_one (p * b / 4)
    linarith
  calc
    p * (k * b) / 16 = (k / 2) * (p * b / 8) := by ring
    _ ≤ (Nat.ceil (k / 2) : ℝ) * (Nat.floor (p * b / 4) : ℝ) :=
        mul_le_mul hceil hfloor (by positivity) (by positivity)

/-- **One-Step Surviving Wire Capacity & Invariant Update (`95W §3`):**
For `1 ≤ A ≤ B`, `L ≥ 1`, `N > 0`, and `N' ≥ p N / 16`:
1. `16 p d_0 B N ≤ A' N'` (surviving first-layer hit charges fit in `A' N'`),
2. `B N ≤ B' N'` (surviving total counted wires fit in `B' N'`),
3. `N B ≤ N' B'` (capacity invariant!),
4. `A' ≤ B'` and `1 ≤ A'`. -/
theorem step_capacity_update {A B L N N' : ℝ}
    (hA : 1 ≤ A) (hAB : A ≤ B) (hL : 1 ≤ L) (_hN : 0 < N)
    (hN' : stepP A L * N / 16 ≤ N') :
    16 * stepP A L * stepD0 A L * B * N ≤ stepNextA A B L * N' ∧
    B * N ≤ stepNextB A B L * N' ∧
    N * B ≤ N' * stepNextB A B L ∧
    stepNextA A B L ≤ stepNextB A B L ∧
    1 ≤ stepNextA A B L := by
  have hA_pos : 0 < A := by linarith
  have hB_pos : 0 < B := by linarith
  have hL_pos : 0 < L := by linarith
  have hp_pos : 0 < stepP A L := stepP_pos hA_pos hL_pos
  have hd0_pos : 0 < stepD0 A L := by unfold stepD0; positivity
  have hA'_pos : 0 < stepNextA A B L := by unfold stepNextA; positivity
  have hB'_pos : 0 < stepNextB A B L := by unfold stepNextB; positivity
  have hpN_le : stepP A L * N ≤ 16 * N' := by linarith
  have h1 : 16 * stepP A L * stepD0 A L * B * N ≤ stepNextA A B L * N' := by
    calc
      16 * stepP A L * stepD0 A L * B * N
        = (16 * stepD0 A L * B) * (stepP A L * N) := by ring
      _ ≤ (16 * stepD0 A L * B) * (16 * N') :=
          mul_le_mul_of_nonneg_left hpN_le (by positivity)
      _ = stepNextA A B L * N' := by
          unfold stepNextA stepD0; ring
  have hinv_id : (stepP A L / 16) * stepNextB A B L = B := by
    rw [stepP_eq]
    unfold stepNextB
    field_simp [hA_pos.ne', hL_pos.ne']
    ring
  have hcap : N * B ≤ N' * stepNextB A B L := by
    calc
      N * B = (stepP A L * N / 16) * stepNextB A B L := by
          calc
            N * B = N * ((stepP A L / 16) * stepNextB A B L) := by rw [hinv_id]
            _ = (stepP A L * N / 16) * stepNextB A B L := by ring
      _ ≤ N' * stepNextB A B L := mul_le_mul_of_nonneg_right hN' hB'_pos.le
  have h2 : B * N ≤ stepNextB A B L * N' := by linarith
  have hAB' : stepNextA A B L ≤ stepNextB A B L := by
    unfold stepNextA stepNextB
    have h1 : (2 : ℝ) ^ (38 : ℕ) * A * B * L ^ 2 ≤ (2 : ℝ) ^ (46 : ℕ) * A * B * L ^ 2 := by
      have : (2 : ℝ) ^ (38 : ℕ) ≤ (2 : ℝ) ^ (46 : ℕ) := by norm_num
      have hpos : 0 ≤ A * B * L ^ 2 := by positivity
      nlinarith
    have h2 : (2 : ℝ) ^ (46 : ℕ) * A * B * L ^ 2 ≤ (2 : ℝ) ^ (46 : ℕ) * A ^ 2 * B * L ^ 2 := by
      have hAA : A ≤ A ^ 2 := by nlinarith
      have hpos : 0 ≤ (2 : ℝ) ^ (46 : ℕ) * B * L ^ 2 := by positivity
      nlinarith
    linarith
  have hA'1 : 1 ≤ stepNextA A B L := by
    unfold stepNextA
    have hABL : 1 ≤ A * B * L ^ 2 := by
      have hB1 : 1 ≤ B := by linarith
      have hAB1 : 1 ≤ A * B := by nlinarith
      have hL2 : 1 ≤ L ^ 2 := by nlinarith
      nlinarith
    have h238 : (1 : ℝ) ≤ (2 : ℝ) ^ (38 : ℕ) := by norm_num
    nlinarith
  exact ⟨h1, h2, hcap, hAB', hA'1⟩

/-! ### 2C. Exact Four-Component Arbitrary-Fixed-Depth `TC⁰_d` Recurrence (`95W §3`) -/

/-- Four-component exponent recurrence `(a_r, b'_r, c_r, d_r)` for depth `3 + r` (`95W §3`),
starting from `(1, 1, 0, 0)` with step `(a, b, c, d) ↦ (a + b, 2 a + b, c + d + 2, 2 c + d + 2)`. -/
def tc0Rec : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (1, 1, 0, 0)
  | r + 1 =>
    let (a, b, c, d) := tc0Rec r
    (a + b, 2 * a + b, c + d + 2, 2 * c + d + 2)

/-- First-layer `X`-exponent `a_r`. -/
def tc0A (r : ℕ) : ℕ := (tc0Rec r).1

/-- Total-wire `X`-exponent `b'_r`. -/
def tc0B (r : ℕ) : ℕ := (tc0Rec r).2.1

/-- First-layer `L`-exponent `c_r`. -/
def tc0C (r : ℕ) : ℕ := (tc0Rec r).2.2.1

/-- Total-wire `L`-exponent `d_r`. -/
def tc0D (r : ℕ) : ℕ := (tc0Rec r).2.2.2

/-- Denominator exponent `e_r = a_r + b'_r - 1` yielding `n^{1 + 1 / e_r}` at depth `3 + r`. -/
def tc0E (r : ℕ) : ℕ := tc0A r + tc0B r - 1

/-- Log exponent `f_r = c_r + d_r + 2` yielding `log^{(8 + f_r) / e_r} n` at depth `3 + r`. -/
def tc0F (r : ℕ) : ℕ := tc0C r + tc0D r + 2

/-- Exact constant sequences `(C_i, F_i)` (`95W §3`):
`C_0 = F_0 = 1`, `C_{i+1} = 2^{38} C_i F_i`, `F_{i+1} = 2^{46} C_i² F_i`. -/
def tc0ConstPair : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | i + 1 =>
    let (C, F) := tc0ConstPair i
    (2 ^ 38 * C * F, 2 ^ 46 * C ^ 2 * F)

def tc0ConstC (i : ℕ) : ℕ := (tc0ConstPair i).1
def tc0ConstF (i : ℕ) : ℕ := (tc0ConstPair i).2

@[simp] theorem tc0A_zero : tc0A 0 = 1 := rfl
@[simp] theorem tc0B_zero : tc0B 0 = 1 := rfl
@[simp] theorem tc0C_zero : tc0C 0 = 0 := rfl
@[simp] theorem tc0D_zero : tc0D 0 = 0 := rfl

theorem tc0A_succ (r : ℕ) : tc0A (r + 1) = tc0A r + tc0B r := rfl
theorem tc0B_succ (r : ℕ) : tc0B (r + 1) = 2 * tc0A r + tc0B r := rfl
theorem tc0C_succ (r : ℕ) : tc0C (r + 1) = tc0C r + tc0D r + 2 := rfl
theorem tc0D_succ (r : ℕ) : tc0D (r + 1) = 2 * tc0C r + tc0D r + 2 := rfl

@[simp] theorem tc0ConstC_zero : tc0ConstC 0 = 1 := rfl
@[simp] theorem tc0ConstF_zero : tc0ConstF 0 = 1 := rfl
theorem tc0ConstC_succ (i : ℕ) : tc0ConstC (i + 1) = 2 ^ 38 * tc0ConstC i * tc0ConstF i := rfl
theorem tc0ConstF_succ (i : ℕ) : tc0ConstF (i + 1) = 2 ^ 46 * tc0ConstC i ^ 2 * tc0ConstF i := rfl

/-- Exact closed values of `tc0Rec`, `e_r`, `8 + f_r` for depths 3, 4, 5, 6 (`r = 0, 1, 2, 3`). -/
theorem tc0Rec_closed_values :
    (tc0Rec 0 = (1, 1, 0, 0) ∧ tc0E 0 = 1 ∧ 8 + tc0F 0 = 10) ∧
    (tc0Rec 1 = (2, 3, 2, 2) ∧ tc0E 1 = 4 ∧ 8 + tc0F 1 = 14) ∧
    (tc0Rec 2 = (5, 7, 6, 8) ∧ tc0E 2 = 11 ∧ 8 + tc0F 2 = 24) ∧
    (tc0Rec 3 = (12, 17, 16, 22) ∧ tc0E 3 = 28 ∧ 8 + tc0F 3 = 48) := by
  decide

/-- Positivity and ordering of `(a_r, b'_r)` and `e_r ≥ 1` for EVERY fixed depth `3 + r`. -/
theorem tc0Rec_pos_and_le (r : ℕ) :
    1 ≤ tc0A r ∧ tc0A r ≤ tc0B r ∧ 1 ≤ tc0E r ∧ tc0E r + 1 = tc0A r + tc0B r := by
  have hAB : 1 ≤ tc0A r ∧ tc0A r ≤ tc0B r := by
    induction r with
    | zero => decide
    | succ r ih =>
      rw [tc0A_succ, tc0B_succ]
      omega
  refine ⟨hAB.1, hAB.2, ?_, ?_⟩
  · unfold tc0E; omega
  · unfold tc0E; omega

/-- Strict superlinear wire exponent `1 + 1 / e_r > 1` for EVERY fixed depth `3 + r` (`r ∈ ℕ`)! -/
theorem tc0_superlinear_exponent_gt_one (r : ℕ) :
    (1 : ℝ) < 1 + 1 / (tc0E r : ℝ) := by
  have he : (0 : ℝ) < (tc0E r : ℝ) := by exact_mod_cast (tc0Rec_pos_and_le r).2.2.1
  have hpos : (0 : ℝ) < 1 / (tc0E r : ℝ) := div_pos one_pos he
  linarith

/-- Monotonicity of all four recurrence components and `(e_r, f_r)` in `r`. -/
theorem tc0Rec_mono {i r : ℕ} (hir : i ≤ r) :
    tc0A i ≤ tc0A r ∧ tc0B i ≤ tc0B r ∧ tc0C i ≤ tc0C r ∧ tc0D i ≤ tc0D r ∧
    tc0E i ≤ tc0E r ∧ tc0F i ≤ tc0F r := by
  have hstep : ∀ k,
      tc0A k ≤ tc0A (k + 1) ∧ tc0B k ≤ tc0B (k + 1) ∧
      tc0C k ≤ tc0C (k + 1) ∧ tc0D k ≤ tc0D (k + 1) := by
    intro k
    rw [tc0A_succ, tc0B_succ, tc0C_succ, tc0D_succ]
    omega
  have hbase : ∀ k, tc0A i ≤ tc0A (i + k) ∧ tc0B i ≤ tc0B (i + k) ∧
      tc0C i ≤ tc0C (i + k) ∧ tc0D i ≤ tc0D (i + k) := by
    intro k
    induction k with
    | zero => exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
    | succ k ih =>
      obtain ⟨h1, h2, h3, h4⟩ := hstep (i + k)
      exact ⟨ih.1.trans h1, ih.2.1.trans h2, ih.2.2.1.trans h3, ih.2.2.2.trans h4⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hir
  obtain ⟨hA, hB, hC, hD⟩ := hbase k
  refine ⟨hA, hB, hC, hD, ?_, ?_⟩
  · unfold tc0E; omega
  · unfold tc0F; omega

/-- Positivity and monotonicity of the exact constant sequences `C_i, F_i`. -/
theorem tc0Const_pos_and_le (i : ℕ) :
    1 ≤ tc0ConstC i ∧ tc0ConstC i ≤ tc0ConstF i := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [tc0ConstC_succ, tc0ConstF_succ]
    have h1 : 1 ≤ tc0ConstF i := le_trans ih.1 ih.2
    have hC_pos : 1 ≤ tc0ConstC i := ih.1
    refine ⟨?_, ?_⟩
    · have : 1 ≤ 2 ^ 38 := by norm_num
      nlinarith
    · have h2 : 2 ^ 38 ≤ 2 ^ 46 := by norm_num
      have hsq : tc0ConstC i ≤ tc0ConstC i ^ 2 := by nlinarith
      nlinarith

theorem tc0Const_mono {i r : ℕ} (hir : i ≤ r) :
    tc0ConstC i ≤ tc0ConstC r ∧ tc0ConstF i ≤ tc0ConstF r := by
  have hstep : ∀ k, tc0ConstC k ≤ tc0ConstC (k + 1) ∧ tc0ConstF k ≤ tc0ConstF (k + 1) := by
    intro k
    obtain ⟨hC, hCF⟩ := tc0Const_pos_and_le k
    have hF : 1 ≤ tc0ConstF k := le_trans hC hCF
    rw [tc0ConstC_succ, tc0ConstF_succ]
    constructor
    · have hmul : 1 ≤ 2 ^ 38 * tc0ConstF k := by nlinarith
      nlinarith
    · have hmul : 1 ≤ 2 ^ 46 * tc0ConstC k ^ 2 := by nlinarith
      nlinarith
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hir
  clear hir
  induction k with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := hstep (i + k)
    exact ⟨ih.1.trans h1, ih.2.trans h2⟩

/-- Stage-`i` wire-density bounds `A_i = C_i X^{a_i} L^{c_i}` and `B_i = F_i X^{b'_i} L^{d_i}`. -/
def stageA (X L : ℝ) (i : ℕ) : ℝ :=
  (tc0ConstC i : ℝ) * X ^ tc0A i * L ^ tc0C i

def stageB (X L : ℝ) (i : ℕ) : ℝ :=
  (tc0ConstF i : ℝ) * X ^ tc0B i * L ^ tc0D i

theorem stageA_zero (X L : ℝ) : stageA X L 0 = X := by
  simp [stageA]

theorem stageB_zero (X L : ℝ) : stageB X L 0 = X := by
  simp [stageB]

/-- Exact recurrence identity: `A_{i+1} = 2^{38} A_i B_i L²` and `B_{i+1} = 2^{46} A_i² B_i L²`. -/
theorem stageAB_step (X L : ℝ) (i : ℕ) :
    stageA X L (i + 1) = stepNextA (stageA X L i) (stageB X L i) L ∧
    stageB X L (i + 1) = stepNextB (stageA X L i) (stageB X L i) L := by
  constructor
  · unfold stageA stageB stepNextA
    rw [tc0ConstC_succ, tc0A_succ, tc0C_succ]
    push_cast
    rw [pow_add, pow_add, pow_add]
    ring
  · unfold stageA stageB stepNextB
    rw [tc0ConstF_succ, tc0B_succ, tc0D_succ]
    push_cast
    rw [pow_add, pow_add, pow_add, show 2 * tc0A i = tc0A i + tc0A i by omega,
      show 2 * tc0C i = tc0C i + tc0C i by omega, pow_add, pow_add]
    ring

theorem stageAB_pos_and_le {X L : ℝ} (hX : 1 ≤ X) (hL : 1 ≤ L) (i : ℕ) :
    1 ≤ stageA X L i ∧ stageA X L i ≤ stageB X L i := by
  obtain ⟨hC1, hCF⟩ := tc0Const_pos_and_le i
  obtain ⟨hA1, hAB, _, _⟩ := tc0Rec_pos_and_le i
  have hCR : (1 : ℝ) ≤ (tc0ConstC i : ℝ) := by exact_mod_cast hC1
  have hCFR : (tc0ConstC i : ℝ) ≤ (tc0ConstF i : ℝ) := by exact_mod_cast hCF
  have hX_pow_ge1 : (1 : ℝ) ≤ X ^ tc0A i := one_le_pow₀ hX
  have hL_pow_ge1 : (1 : ℝ) ≤ L ^ tc0C i := one_le_pow₀ hL
  have hX_mono : X ^ tc0A i ≤ X ^ tc0B i := pow_le_pow_right₀ hX hAB
  have hCD : tc0C i ≤ tc0D i := by
    induction i with
    | zero => decide
    | succ k ih => rw [tc0C_succ, tc0D_succ]; omega
  have hL_mono : L ^ tc0C i ≤ L ^ tc0D i := pow_le_pow_right₀ hL hCD
  unfold stageA stageB
  constructor
  · have h1 : (1 : ℝ) ≤ (tc0ConstC i : ℝ) * X ^ tc0A i := by nlinarith
    nlinarith
  · have h1 : (tc0ConstC i : ℝ) * X ^ tc0A i ≤ (tc0ConstF i : ℝ) * X ^ tc0B i :=
      mul_le_mul hCFR hX_mono (by positivity) (by positivity)
    exact mul_le_mul h1 hL_mono (by positivity) (by positivity)

/-- Exact relation `p_i / 16 = B_i / B_{i+1}` (`95W §3` line 87). -/
theorem stageP_div_16_eq_ratio {X L : ℝ} (hX : 1 ≤ X) (hL : 1 ≤ L) (i : ℕ) :
    stepP (stageA X L i) L / 16 = stageB X L i / stageB X L (i + 1) := by
  have hA_pos : 0 < stageA X L i := by linarith [(stageAB_pos_and_le hX hL i).1]
  have hB_pos : 0 < stageB X L i := by linarith [(stageAB_pos_and_le hX hL i).1, (stageAB_pos_and_le hX hL i).2]
  have hL_pos : 0 < L := by linarith
  rw [(stageAB_step X L i).2, stepP_eq]
  unfold stepNextB
  field_simp [hA_pos.ne', hB_pos.ne', hL_pos.ne']
  ring

/-- **Full Arbitrary-Fixed-Depth Inductive Invariant Theorem (`95W §3`):**
For EVERY fixed `r : ℕ`, any `X ≥ 1`, `L ≥ 1`, `k_0 ≥ 1`, and any sequence of active instance
sizes `N : ℕ → ℝ` obeying the one-step survival update `N (i + 1) ≥ p_i * N i / 16` for all
`i < r` and the initial threshold
`N 0 ≥ 2^{30} * C_r * F_r * X^{e_r} * L^{f_r} * k_0²`:
1. For EVERY stage `0 ≤ i ≤ r`,
   `N i ≥ N 0 * X / B_i ≥ 2^{30} * A_i * L² * k_0²`
   (so in particular at the final depth-3 stage `i = r`, `A_r N_r ≤ 2^{-30} (N_r / k_0)² / L²`,
   firing the §2 depth-3 margin theorem!).
2. For EVERY collapse step `0 ≤ i < r`,
   `p_i * N i ≥ 16 * N 0 * X / B_{i+1} ≥ 128 * k_0²`
   (so `p_i b_i ≥ 128 k_i` holds at every single step!). -/
theorem tc0d_full_inductive_invariant (r : ℕ) {X L k0 : ℝ}
    (hX : 1 ≤ X) (hL : 1 ≤ L) (hk0 : 1 ≤ k0)
    (N : ℕ → ℝ)
    (hN0 : (2 : ℝ) ^ (30 : ℕ) * (tc0ConstC r : ℝ) * (tc0ConstF r : ℝ) *
      X ^ tc0E r * L ^ tc0F r * k0 ^ 2 ≤ N 0)
    (hstep : ∀ i < r, stepP (stageA X L i) L * N i / 16 ≤ N (i + 1)) :
    (∀ i ≤ r,
      N 0 * X / stageB X L i ≤ N i ∧
      (2 : ℝ) ^ (30 : ℕ) * stageA X L i * L ^ 2 * k0 ^ 2 ≤ N 0 * X / stageB X L i) ∧
    (∀ i < r,
      16 * N 0 * X / stageB X L (i + 1) ≤ stepP (stageA X L i) L * N i ∧
      128 * k0 ^ 2 ≤ 16 * N 0 * X / stageB X L (i + 1)) := by
  have hX_pos : 0 < X := by linarith
  have hL_pos : 0 < L := by linarith
  have hB_pos : ∀ i, 0 < stageB X L i := fun i => by
    have h := stageAB_pos_and_le hX hL i; linarith
  have hA_pos : ∀ i, 0 < stageA X L i := fun i => by
    have h := stageAB_pos_and_le hX hL i; linarith
  -- Step 1: Inductive capacity invariant N i * B_i ≥ N 0 * X for all i ≤ r
  have hcap : ∀ i ≤ r, N 0 * X ≤ N i * stageB X L i := by
    intro i hi
    induction i with
    | zero => rw [stageB_zero]
    | succ i ih =>
      have hi_lt : i < r := Nat.lt_of_succ_le hi
      have hprev := ih (Nat.le_of_lt hi_lt)
      have hrat := stageP_div_16_eq_ratio hX hL i
      have hstep_i := hstep i hi_lt
      have hBi_pos := hB_pos i
      have hBi1_pos := hB_pos (i + 1)
      have hmul : N i * stageB X L i ≤ N (i + 1) * stageB X L (i + 1) := by
        have h1 : (stepP (stageA X L i) L * N i / 16) * stageB X L (i + 1) ≤
            N (i + 1) * stageB X L (i + 1) :=
          mul_le_mul_of_nonneg_right hstep_i hBi1_pos.le
        have h2 : (stepP (stageA X L i) L * N i / 16) * stageB X L (i + 1) =
            N i * stageB X L i := by
          calc
            (stepP (stageA X L i) L * N i / 16) * stageB X L (i + 1)
              = N i * ((stepP (stageA X L i) L / 16) * stageB X L (i + 1)) := by ring
            _ = N i * ((stageB X L i / stageB X L (i + 1)) * stageB X L (i + 1)) := by rw [hrat]
            _ = N i * stageB X L i := by field_simp [hBi1_pos.ne']
        linarith
      exact hprev.trans hmul
  -- Step 2: Check both assertions
  constructor
  · intro i hi
    have hBi_pos := hB_pos i
    have hNi_lb : N 0 * X / stageB X L i ≤ N i := (div_le_iff₀ hBi_pos).mpr (hcap i hi)
    refine ⟨hNi_lb, ?_⟩
    rw [le_div_iff₀ hBi_pos]
    -- Show 2^30 * A_i * L^2 * k0^2 * B_i ≤ N 0 * X
    have hAB_prod :
        (2 : ℝ) ^ (30 : ℕ) * stageA X L i * L ^ 2 * k0 ^ 2 * stageB X L i =
          ((2 : ℝ) ^ (30 : ℕ) * (tc0ConstC i : ℝ) * (tc0ConstF i : ℝ) *
            X ^ tc0E i * L ^ tc0F i * k0 ^ 2) * X := by
      unfold stageA stageB tc0F
      have he : tc0E i + 1 = tc0A i + tc0B i := (tc0Rec_pos_and_le i).2.2.2
      have hXpow : X ^ tc0E i * X = X ^ (tc0A i + tc0B i) := by
        rw [← pow_succ, he]
      have hLpow : L ^ tc0C i * L ^ tc0D i * L ^ 2 = L ^ (tc0C i + tc0D i + 2) := by
        rw [← pow_add, ← pow_add]
      calc
        (2 : ℝ) ^ (30 : ℕ) * ((tc0ConstC i : ℝ) * X ^ tc0A i * L ^ tc0C i) * L ^ 2 * k0 ^ 2 *
            ((tc0ConstF i : ℝ) * X ^ tc0B i * L ^ tc0D i)
          = (2 : ℝ) ^ (30 : ℕ) * (tc0ConstC i : ℝ) * (tc0ConstF i : ℝ) *
              (X ^ tc0A i * X ^ tc0B i) * (L ^ tc0C i * L ^ tc0D i * L ^ 2) * k0 ^ 2 := by ring
        _ = (2 : ℝ) ^ (30 : ℕ) * (tc0ConstC i : ℝ) * (tc0ConstF i : ℝ) *
              (X ^ tc0E i * X) * L ^ (tc0C i + tc0D i + 2) * k0 ^ 2 := by
            rw [← pow_add, ← hXpow, hLpow]
        _ = ((2 : ℝ) ^ (30 : ℕ) * (tc0ConstC i : ℝ) * (tc0ConstF i : ℝ) *
              X ^ tc0E i * L ^ (tc0C i + tc0D i + 2) * k0 ^ 2) * X := by ring
    rw [hAB_prod]
    refine mul_le_mul_of_nonneg_right ?_ hX_pos.le
    obtain ⟨_, _, _, _, hE_le, hF_le⟩ := tc0Rec_mono hi
    obtain ⟨hC_le, hFconst_le⟩ := tc0Const_mono hi
    have hCR_le : (tc0ConstC i : ℝ) ≤ (tc0ConstC r : ℝ) := by exact_mod_cast hC_le
    have hFR_le : (tc0ConstF i : ℝ) ≤ (tc0ConstF r : ℝ) := by exact_mod_cast hFconst_le
    have hX_le : X ^ tc0E i ≤ X ^ tc0E r := pow_le_pow_right₀ hX hE_le
    have hL_le : L ^ tc0F i ≤ L ^ tc0F r := pow_le_pow_right₀ hL hF_le
    have hmono :
        (2 : ℝ) ^ (30 : ℕ) * (tc0ConstC i : ℝ) * (tc0ConstF i : ℝ) * X ^ tc0E i * L ^ tc0F i * k0 ^ 2 ≤
          (2 : ℝ) ^ (30 : ℕ) * (tc0ConstC r : ℝ) * (tc0ConstF r : ℝ) * X ^ tc0E r * L ^ tc0F r * k0 ^ 2 := by
      gcongr
    exact hmono.trans hN0
  · intro i hi
    have hBi1_pos := hB_pos (i + 1)
    have hrat := stageP_div_16_eq_ratio hX hL i
    have hpN_eq : stepP (stageA X L i) L * N i = 16 * (N i * stageB X L i) / stageB X L (i + 1) := by
      have hp16 : stepP (stageA X L i) L = 16 * (stageB X L i / stageB X L (i + 1)) := by
        linarith
      rw [hp16]; ring
    have h1 : 16 * N 0 * X / stageB X L (i + 1) ≤ stepP (stageA X L i) L * N i := by
      rw [hpN_eq]
      have hcap_i := hcap i (Nat.le_of_lt hi)
      have hnum : 16 * N 0 * X ≤ 16 * (N i * stageB X L i) := by linarith
      exact div_le_div_of_nonneg_right hnum hBi1_pos.le
    refine ⟨h1, ?_⟩
    rw [le_div_iff₀ hBi1_pos]
    -- Show 128 * k0^2 * B_{i+1} ≤ 16 * N 0 * X, i.e., 8 * k0^2 * B_{i+1} ≤ N 0 * X
    have hi1_le : i + 1 ≤ r := hi
    obtain ⟨_, hB_le, _, hD_le, _, _⟩ := tc0Rec_mono hi1_le
    obtain ⟨_, hFconst_le⟩ := tc0Const_mono hi1_le
    obtain ⟨hCr_ge1, _⟩ := tc0Const_pos_and_le r
    have hB_lt_e1 : tc0B (i + 1) ≤ tc0E r + 1 := by
      have he := (tc0Rec_pos_and_le r).2.2.2
      omega
    have hD_le_f : tc0D (i + 1) ≤ tc0F r := by
      unfold tc0F; omega
    have hBi1_le : stageB X L (i + 1) ≤
        (tc0ConstC r : ℝ) * (tc0ConstF r : ℝ) * (X ^ tc0E r * X) * L ^ tc0F r := by
      unfold stageB
      have hF_le' : (tc0ConstF (i + 1) : ℝ) ≤ (tc0ConstC r : ℝ) * (tc0ConstF r : ℝ) := by
        have h1 : tc0ConstF (i + 1) ≤ tc0ConstF r := hFconst_le
        have h2 : tc0ConstF r ≤ tc0ConstC r * tc0ConstF r := Nat.le_mul_of_pos_left _ hCr_ge1
        exact_mod_cast (h1.trans h2)
      have hX_le' : X ^ tc0B (i + 1) ≤ X ^ tc0E r * X := by
        rw [← pow_succ]
        exact pow_le_pow_right₀ hX hB_lt_e1
      have hL_le' : L ^ tc0D (i + 1) ≤ L ^ tc0F r := pow_le_pow_right₀ hL hD_le_f
      gcongr
    have h8 : (128 : ℝ) * k0 ^ 2 * stageB X L (i + 1) ≤
        16 * ((2 : ℝ) ^ (30 : ℕ) * (tc0ConstC r : ℝ) * (tc0ConstF r : ℝ) *
          X ^ tc0E r * L ^ tc0F r * k0 ^ 2) * X := by
      have hconst : (128 : ℝ) ≤ 16 * (2 : ℝ) ^ (30 : ℕ) := by norm_num
      have hmul : (128 : ℝ) * k0 ^ 2 * stageB X L (i + 1) ≤
          (16 * (2 : ℝ) ^ (30 : ℕ)) * k0 ^ 2 *
            ((tc0ConstC r : ℝ) * (tc0ConstF r : ℝ) * (X ^ tc0E r * X) * L ^ tc0F r) := by
        gcongr
      linarith
    have hN0X :
        16 * ((2 : ℝ) ^ (30 : ℕ) * (tc0ConstC r : ℝ) * (tc0ConstF r : ℝ) *
          X ^ tc0E r * L ^ tc0F r * k0 ^ 2) * X ≤ 16 * N 0 * X := by
      have : 0 ≤ 16 * X := by positivity
      nlinarith
    exact h8.trans hN0X

/-- **Depth-`3 + r` Superlinear Wire Exponent Corollary (`95W §3`):**
For any fixed `r : ℕ`, with `N_0 ≥ n / 2`, `k_0 = C_k * L^4` (`C_k > 0`, `L ≥ 1`, `n > 0`),
setting `X = c_r * n^{1 / e_r} / L^{(8 + f_r) / e_r}` with
`c_r = (2^{31} * C_r * F_r * C_k²)^{-1 / e_r}` satisfies the exact initial threshold
`2^{30} * C_r * F_r * X^{e_r} * L^{f_r} * k_0² ≤ N_0` AND achieves wire lower bound
`X * N_0 ≥ (c_r / 2) * n^{1 + 1 / e_r} / L^{(8 + f_r) / e_r}`! -/
theorem tc0d_asymptotic_wire_bound (r : ℕ) {n L C_k N0 : ℝ}
    (hn : 0 < n) (hL : 1 ≤ L) (hCk : 0 < C_k) (hN0 : n / 2 ≤ N0) :
    let e := (tc0E r : ℝ)
    let f := (tc0F r : ℝ)
    let cr : ℝ := ((2 : ℝ) ^ (31 : ℕ) * (tc0ConstC r : ℝ) * (tc0ConstF r : ℝ) * C_k ^ 2) ^ (-1 / e)
    let X : ℝ := cr * n ^ (1 / e) / L ^ ((8 + f) / e)
    (2 : ℝ) ^ (30 : ℕ) * (tc0ConstC r : ℝ) * (tc0ConstF r : ℝ) *
        X ^ tc0E r * L ^ tc0F r * (C_k * L ^ 4) ^ 2 ≤ N0 ∧
      (cr / 2) * (n ^ (1 + 1 / e) / L ^ ((8 + f) / e)) ≤ X * N0 := by
  intro e f cr X
  have he_nat : 1 ≤ tc0E r := (tc0Rec_pos_and_le r).2.2.1
  have he_pos : 0 < e := by dsimp only [e]; exact_mod_cast he_nat
  have hC_pos : (0 : ℝ) < (tc0ConstC r : ℝ) := by exact_mod_cast (tc0Const_pos_and_le r).1
  have hF_pos : (0 : ℝ) < (tc0ConstF r : ℝ) := by
    exact_mod_cast (le_trans (tc0Const_pos_and_le r).1 (tc0Const_pos_and_le r).2)
  have hL_pos : 0 < L := by linarith
  set K : ℝ := (2 : ℝ) ^ (31 : ℕ) * (tc0ConstC r : ℝ) * (tc0ConstF r : ℝ) * C_k ^ 2
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  have hcr_pow : cr ^ tc0E r = K⁻¹ := by
    dsimp only [cr]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hK_pos.le]
    have hmul : (-1 / e) * (tc0E r : ℝ) = -1 := by
      change (-1 / e) * e = -1; field_simp [he_pos.ne']
    rw [hmul, Real.rpow_neg_one]
  have hn_pow : (n ^ (1 / e)) ^ tc0E r = n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]
    have hmul : (1 / e) * (tc0E r : ℝ) = 1 := by
      change (1 / e) * e = 1; field_simp [he_pos.ne']
    rw [hmul, Real.rpow_one]
  have hL_pow : (L ^ ((8 + f) / e)) ^ tc0E r = L ^ (tc0F r + 8) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]
    have hmul : ((8 + f) / e) * (tc0E r : ℝ) = ((tc0F r + 8 : ℕ) : ℝ) := by
      change ((8 + f) / e) * e = ((tc0F r + 8 : ℕ) : ℝ)
      field_simp [he_pos.ne']
      dsimp only [f]; push_cast; ring
    rw [hmul, Real.rpow_natCast]
  have hX_pow : X ^ tc0E r = K⁻¹ * n / L ^ (tc0F r + 8) := by
    dsimp only [X]
    rw [div_pow, mul_pow, hcr_pow, hn_pow, hL_pow]
  constructor
  · rw [hX_pow]
    have hsimp :
        (2 : ℝ) ^ (30 : ℕ) * (tc0ConstC r : ℝ) * (tc0ConstF r : ℝ) *
            (K⁻¹ * n / L ^ (tc0F r + 8)) * L ^ tc0F r * (C_k * L ^ 4) ^ 2 = n / 2 := by
      dsimp only [K]
      rw [mul_pow, pow_add, show (L ^ 4) ^ 2 = L ^ 8 by ring]
      have h231 : (2 : ℝ) ^ (31 : ℕ) = 2 * (2 : ℝ) ^ (30 : ℕ) := by norm_num
      rw [h231]
      field_simp [hC_pos.ne', hF_pos.ne', hCk.ne', hL_pos.ne']
    linarith
  · have hX_nn : 0 ≤ X := by dsimp only [X, cr]; positivity
    have h1 : X * (n / 2) ≤ X * N0 := mul_le_mul_of_nonneg_left hN0 hX_nn
    have h2 : X * (n / 2) = (cr / 2) * (n ^ (1 + 1 / e) / L ^ ((8 + f) / e)) := by
      dsimp only [X]
      rw [Real.rpow_add hn, Real.rpow_one]
      ring
    linarith

end Part2_TC0dCollapseRecurrence

/-! ============================================================================================
## Part III (`95W §4`): Dense-Normal Pigeonhole Cancellation & Projection Obstruction
============================================================================================ -/

section Part3_DenseNormalsAndProjectionObstruction

/-! ### 3A. Dense-Normal Pigeonhole Cancellation & Bit Encoding (`95W §4`) -/

/-- Integer indicator of a `Bool`: `true ↦ 1`, `false ↦ 0`. -/
def boolIndInt (b : Bool) : ℤ := if b then 1 else 0

/-- **Dense-Normal Pigeonhole Cancellation Lemma (`95W §4`):**
Given `r` common integer rows `M : Fin r → Fin t → ℤ` with `|M j u| ≤ H` and
`(2 * t * H + 1)^r < 2^t`, there exist two DISTINCT Boolean assignments `a, b : Fin t → Bool`
with identical sums on EVERY common row `j : Fin r`. -/
theorem dense_normal_pigeonhole_cancellation {r t H : ℕ}
    (M : Fin r → Fin t → ℤ) (hH : ∀ j u, |M j u| ≤ (H : ℤ))
    (hcard : (2 * t * H + 1) ^ r < 2 ^ t) :
    ∃ a b : Fin t → Bool, a ≠ b ∧
      ∀ j : Fin r,
        ∑ u : Fin t, M j u * boolIndInt (a u) = ∑ u : Fin t, M j u * boolIndInt (b u) := by
  have hrange : ∀ (x : Fin t → Bool) (j : Fin r),
      -(t * H : ℤ) ≤ ∑ u : Fin t, M j u * boolIndInt (x u) ∧
        ∑ u : Fin t, M j u * boolIndInt (x u) ≤ (t * H : ℤ) := by
    intro x j
    have habs : |∑ u : Fin t, M j u * boolIndInt (x u)| ≤ (t * H : ℤ) := by
      calc
        |∑ u : Fin t, M j u * boolIndInt (x u)|
          ≤ ∑ u : Fin t, |M j u * boolIndInt (x u)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _u : Fin t, (H : ℤ) := by
            refine Finset.sum_le_sum fun u _ => ?_
            rw [abs_mul]
            cases x u
            · simp [boolIndInt]
            · simp [boolIndInt]; exact hH j u
        _ = (t * H : ℤ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact abs_le.mp habs
  let rowMap : (Fin t → Bool) → (Fin r → Fin (2 * t * H + 1)) := fun x j =>
    ⟨((∑ u : Fin t, M j u * boolIndInt (x u)) + (t * H : ℤ)).toNat, by
      obtain ⟨hlo, hhi⟩ := hrange x j
      have h2tH : ((2 * t * H : ℕ) : ℤ) = 2 * ((t : ℤ) * (H : ℤ)) := by push_cast; ring
      omega⟩
  have hlt : Fintype.card (Fin r → Fin (2 * t * H + 1)) < Fintype.card (Fin t → Bool) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    exact hcard
  obtain ⟨a, b, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt rowMap hlt
  refine ⟨a, b, hne, fun j => ?_⟩
  have hj := congrArg Fin.val (congrFun heq j)
  dsimp only [rowMap] at hj
  obtain ⟨hlo_a, _⟩ := hrange a j
  obtain ⟨hlo_b, _⟩ := hrange b j
  omega

/-- **Pigeonhole 1-Bit Literal/Constant Encoding (`95W §4`):**
Given two distinct assignments `a, b : Fin t → Bool` cancelling all `r` common rows `M`,
the 1-bit encoding `enc z u := if z then a u else b u` turns:
1. every coordinate `u` into either a constant or a literal (`z` or `!z`),
2. every real linear combination of the `r` common rows into a constant independent of `z`, and
3. some differing coordinate `u₀` into an exact literal (`enc true u₀ ≠ enc false u₀`) so masking
   to `{u₀}` preserves `z` up to a fixed offset. -/
theorem pigeonhole_bit_encoding {r t : ℕ} (M : Fin r → Fin t → ℤ)
    (a b : Fin t → Bool) (hne : a ≠ b)
    (hcancel : ∀ j : Fin r,
      ∑ u : Fin t, M j u * boolIndInt (a u) = ∑ u : Fin t, M j u * boolIndInt (b u)) :
    let enc : Bool → (Fin t → Bool) := fun z u => if z then a u else b u
    (∀ u : Fin t,
      (∀ z, enc z u = a u) ∨ (∀ z, enc z u = z) ∨ (∀ z, enc z u = !z)) ∧
    (∀ (α : Fin r → ℝ) (z : Bool),
      ∑ j : Fin r, α j * (∑ u : Fin t, (M j u : ℝ) * bitInd (enc z u)) =
      ∑ j : Fin r, α j * (∑ u : Fin t, (M j u : ℝ) * bitInd (b u))) ∧
    (∃ u₀ : Fin t, enc true u₀ ≠ enc false u₀) := by
  intro enc
  refine ⟨?_, ?_, ?_⟩
  · intro u
    cases ha : a u <;> cases hb : b u
    · left; intro z; cases z <;> simp [enc, ha, hb]
    · right; right; intro z; cases z <;> simp [enc, ha, hb]
    · right; left; intro z; cases z <;> simp [enc, ha, hb]
    · left; intro z; cases z <;> simp [enc, ha, hb]
  · intro α z
    cases z
    · simp [enc]
    · refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      have hcast :
          ∑ u : Fin t, (M j u : ℝ) * bitInd (a u) = ∑ u : Fin t, (M j u : ℝ) * bitInd (b u) := by
        have hbit : ∀ c : Bool, bitInd c = ((boolIndInt c : ℤ) : ℝ) := by
          intro c; cases c <;> simp [bitInd, boolIndInt]
        simp_rw [hbit]
        have hz := congrArg (Int.cast (R := ℝ)) (hcancel j)
        simpa [Int.cast_sum, Int.cast_mul] using hz
      simpa [enc] using hcast
  · by_contra hall
    push Not at hall
    apply hne
    funext u
    simpa [enc] using hall u

/-- Binary-row kernel cancellation (`95W §4`, parity bottoms):
for any `r` binary rows over `ZMod 2` on `t = r + 1` bits, there exists a nonzero vector in their
common kernel, yielding the `t = r + 1` encoding without the `log H` factor. -/
theorem binary_rows_kernel_encoding {r : ℕ}
    (M : (Fin (r + 1) → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2)) :
    ∃ v : Fin (r + 1) → ZMod 2, v ≠ 0 ∧ M v = 0 := by
  have hlt : Fintype.card (Fin r → ZMod 2) < Fintype.card (Fin (r + 1) → ZMod 2) := by
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    exact Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self r)
  obtain ⟨x, y, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt M hlt
  refine ⟨x - y, sub_ne_zero.mpr hne, ?_⟩
  rw [map_sub, heq, sub_self]

/-- Fixed-`k` alternating count-cut parity reconstruction (`95W §4`):
for any integer sum `0 ≤ S ≤ b`, `∑_{j=1}^b (-1)^{j-1} [S ≥ j] = S mod 2`. -/
theorem alternating_count_cut_parity {S b : ℕ} (hSb : S ≤ b) :
    ∑ j ∈ Finset.Icc 1 b, ((-1 : ℤ) ^ (j - 1) * (if j ≤ S then (1 : ℤ) else 0)) =
      if S % 2 = 1 then 1 else 0 := by
  induction b generalizing S with
  | zero =>
    have hS0 : S = 0 := by omega
    subst hS0; simp
  | succ b ih =>
    have hIcc : Finset.Icc 1 (b + 1) = insert (b + 1) (Finset.Icc 1 b) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : b + 1 ∉ Finset.Icc 1 b := by simp
    rw [hIcc, Finset.sum_insert hnot]
    by_cases hlt : S ≤ b
    · have hnotle : ¬(b + 1 ≤ S) := by omega
      simp only [hnotle, ↓reduceIte, mul_zero, zero_add]
      exact ih hlt
    · have hSeq : S = b + 1 := by omega
      subst hSeq
      have hsum_prev :
          ∑ j ∈ Finset.Icc 1 b, ((-1 : ℤ) ^ (j - 1) * (if j ≤ b + 1 then (1 : ℤ) else 0)) =
            ∑ j ∈ Finset.Icc 1 b, ((-1 : ℤ) ^ (j - 1) * (if j ≤ b then (1 : ℤ) else 0)) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjb : j ≤ b := (Finset.mem_Icc.mp hj).2
        have hjb1 : j ≤ b + 1 := by omega
        simp [hjb, hjb1]
      rw [hsum_prev, ih le_rfl]
      simp only [le_refl, ↓reduceIte, mul_one, Nat.add_sub_cancel]
      rcases Nat.even_or_odd b with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have h1 : (-1 : ℤ) ^ (k + k) = 1 := by
          rw [show k + k = 2 * k by omega, pow_mul]; norm_num
        have hm1 : (k + k + 1) % 2 = 1 := by omega
        have hm2 : (k + k) % 2 ≠ 1 := by omega
        simp [h1, hm1, hm2]
      · have h1 : (-1 : ℤ) ^ (2 * k + 1) = -1 := by
          rw [pow_succ, pow_mul]; norm_num
        have hm1 : (2 * k + 1 + 1) % 2 ≠ 1 := by omega
        have hm2 : (2 * k + 1) % 2 = 1 := by omega
        simp [h1, hm1, hm2]

/-! ### 3B. Exact Linear-Scale Parity-Projection Obstruction (`95W §4`) -/

/-- Bilinear inner product on `𝔽₂^n = Fin n → ZMod 2`. -/
def dotF2 {n : ℕ} (a x : Fin n → ZMod 2) : ZMod 2 :=
  ∑ i : Fin n, a i * x i

/-- A parity gate `(a, b) ∈ (𝔽₂^n)²` is local on `U × V` iff `a ⊥ U` or `b ⊥ V`. -/
def IsLocalParity {n : ℕ} (U V : Submodule (ZMod 2) (Fin n → ZMod 2))
    (g : (Fin n → ZMod 2) × (Fin n → ZMod 2)) : Prop :=
  (∀ u ∈ U, dotF2 g.1 u = 0) ∨ (∀ v ∈ V, dotF2 g.2 v = 0)

/-- Exact annihilator cardinality over `𝔽₂^n`:
if `dim U = k`, then `|{a ∈ 𝔽₂^n : a ⊥ U}| = 2^{n - k}`. -/
theorem card_annihilator_f2 {n k : ℕ} (U : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hdim : Module.finrank (ZMod 2) U = k)
    [DecidablePred (fun a : Fin n → ZMod 2 => ∀ u ∈ U, dotF2 a u = 0)] :
    (Finset.univ.filter (fun a : Fin n → ZMod 2 => ∀ u ∈ U, dotF2 a u = 0)).card =
      2 ^ (n - k) := by
  let B : Module.Basis (Fin k) (ZMod 2) U := (Module.finBasis (ZMod 2) U).reindex (finCongr hdim)
  let evalU : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) :=
    { toFun := fun a j => dotF2 a (B j).1
      map_add' := fun a₁ a₂ => by
        ext j; simp only [Pi.add_apply, dotF2, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c a => by
        ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, dotF2, mul_assoc,
          ← Finset.mul_sum] }
  -- Step 1: ker evalU coincides with {a | ∀ u ∈ U, dotF2 a u = 0}
  have hker_iff : ∀ a : Fin n → ZMod 2, a ∈ LinearMap.ker evalU ↔ ∀ u ∈ U, dotF2 a u = 0 := by
    intro a
    constructor
    · intro ha u hu
      have hexp : ∑ j : Fin k, (B.repr ⟨u, hu⟩ j) • B j = ⟨u, hu⟩ := B.sum_repr ⟨u, hu⟩
      have hu_eq : u = ∑ j : Fin k, (B.repr ⟨u, hu⟩ j) • (B j).1 := by
        have hval := congrArg U.subtype hexp
        rw [map_sum] at hval
        simpa only [map_smul, Submodule.coe_subtype] using hval.symm
      rw [hu_eq]
      unfold dotF2
      simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj : dotF2 a (B j).1 = 0 := congrFun ha j
      calc
        ∑ i : Fin n, a i * (B.repr ⟨u, hu⟩ j * (B j).1 i)
          = B.repr ⟨u, hu⟩ j * dotF2 a (B j).1 := by
              unfold dotF2; rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [hj, mul_zero]
    · intro hall
      ext j
      exact hall (B j).1 (B j).2
  -- Step 2: evalU has full range of finrank k (via nondegeneracy of dotF2 and linear independence of B)
  have hrange_fin : Module.finrank (ZMod 2) (LinearMap.range evalU) = k := by
    have hle : Module.finrank (ZMod 2) (LinearMap.range evalU) ≤ k := by
      calc
        Module.finrank (ZMod 2) (LinearMap.range evalU)
          ≤ Module.finrank (ZMod 2) (Fin k → ZMod 2) := Submodule.finrank_le _
        _ = k := by simp
    by_contra hne
    have hlt : Module.finrank (ZMod 2) (LinearMap.range evalU) < k := lt_of_le_of_ne hle hne
    set r := Module.finrank (ZMod 2) (LinearMap.range evalU)
    let bW : Module.Basis (Fin r) (ZMod 2) (LinearMap.range evalU) := Module.finBasis (ZMod 2) _
    let ψ : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2) :=
      { toFun := fun c m => dotF2 (bW m).1 c
        map_add' := fun c₁ c₂ => by
          ext m; simp only [Pi.add_apply, dotF2, mul_add, Finset.sum_add_distrib]
        map_smul' := fun s c => by
          ext m
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, dotF2]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring }
    have hker_pos : 0 < Module.finrank (ZMod 2) (LinearMap.ker ψ) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker ψ
      have hdom : Module.finrank (ZMod 2) (Fin k → ZMod 2) = k := by simp
      have hrng : Module.finrank (ZMod 2) (LinearMap.range ψ) ≤ r := by
        calc
          Module.finrank (ZMod 2) (LinearMap.range ψ)
            ≤ Module.finrank (ZMod 2) (Fin r → ZMod 2) := Submodule.finrank_le _
          _ = r := by simp
      omega
    have hker_ne_bot : LinearMap.ker ψ ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hker_pos
      omega
    obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
    -- c annihilates every vector in range evalU
    have hc_ann : ∀ w ∈ LinearMap.range evalU, dotF2 w c = 0 := by
      intro w hw
      have hexp : ∑ m : Fin r, (bW.repr ⟨w, hw⟩ m) • bW m = ⟨w, hw⟩ := bW.sum_repr ⟨w, hw⟩
      have hw_eq : w = ∑ m : Fin r, (bW.repr ⟨w, hw⟩ m) • (bW m).1 := by
        have hval := congrArg (LinearMap.range evalU).subtype hexp
        rw [map_sum] at hval
        simpa only [map_smul, Submodule.coe_subtype] using hval.symm
      rw [hw_eq]
      unfold dotF2
      simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun m _ => ?_
      have hm : dotF2 (bW m).1 c = 0 := congrFun hc_mem m
      calc
        ∑ j : Fin k, bW.repr ⟨w, hw⟩ m * (bW m).1 j * c j
          = bW.repr ⟨w, hw⟩ m * dotF2 (bW m).1 c := by
              unfold dotF2; rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ = 0 := by rw [hm, mul_zero]
    -- Hence ∑ j, c j • (B j).1 = 0, contradicting linear independence of B
    have hlin_zero : ∑ j : Fin k, c j • B j = 0 := by
      apply Subtype.ext
      ext i
      have hzero := hc_ann (evalU (Pi.single i 1)) ⟨Pi.single i 1, rfl⟩
      have heval_i : ∀ j : Fin k, evalU (Pi.single i 1) j = (B j).1 i := by
        intro j
        change dotF2 (Pi.single i 1) (B j).1 = (B j).1 i
        unfold dotF2
        rw [Finset.sum_eq_single i]
        · simp
        · intro l _ hli; simp [Pi.single_eq_of_ne hli]
        · simp
      have hsum_val : (∑ j : Fin k, c j • B j).1 i = ∑ j : Fin k, c j * (B j).1 i := by
        change U.subtype (∑ j : Fin k, c j • B j) i = _
        rw [map_sum]
        simp only [Finset.sum_apply, map_smul, Submodule.coe_subtype, Pi.smul_apply, smul_eq_mul]
      have hdot : dotF2 (evalU (Pi.single i 1)) c = (∑ j : Fin k, c j • B j).1 i := by
        rw [hsum_val]
        unfold dotF2
        simp_rw [heval_i]
        refine Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [← hdot]
      exact hzero
    have hcj : ∀ j : Fin k, c j = 0 := fun j =>
      Fintype.linearIndependent_iff.mp B.linearIndependent c hlin_zero j
    exact hc_ne (funext hcj)
  -- Step 3: Rank-nullity gives finrank (ker evalU) = n - k, hence card = 2^{n - k}
  have hker_fin : Module.finrank (ZMod 2) (LinearMap.ker evalU) = n - k := by
    have hrn := LinearMap.finrank_range_add_finrank_ker evalU
    have hdom : Module.finrank (ZMod 2) (Fin n → ZMod 2) = n := by simp
    omega
  let bK : Module.Basis (Fin (n - k)) (ZMod 2) (LinearMap.ker evalU) :=
    (Module.finBasis (ZMod 2) (LinearMap.ker evalU)).reindex (finCongr hker_fin)
  let _ : Fintype (LinearMap.ker evalU) := Fintype.ofFinite _
  have hcard_ker : Fintype.card (LinearMap.ker evalU) = 2 ^ (n - k) := by
    have heq := Fintype.card_congr bK.equivFun.toEquiv
    simpa [Fintype.card_fun, Fintype.card_fin, ZMod.card] using heq
  have hcard_filt :
      (Finset.univ.filter (fun a : Fin n → ZMod 2 => ∀ u ∈ U, dotF2 a u = 0)).card =
        Fintype.card (LinearMap.ker evalU) := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun x => ⟨x.1, (hker_iff x.1).mpr (Finset.mem_filter.mp x.2).2⟩
        invFun := fun y => ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ y.1, (hker_iff y.1).mp y.2⟩⟩
        left_inv := fun x => Subtype.ext rfl
        right_inv := fun y => Subtype.ext rfl }
  exact hcard_filt.trans hcard_ker

/-- **Exact Single-Gate Localization Probability (`95W §4`):**
For any fixed pair of `k`-dimensional subspaces `U, V ≤ 𝔽₂^n` (`k ≤ n`), the number of parity
gates `(a, b) ∈ (𝔽₂^n)²` that are local on `U × V` is
`2 * 2^{2 n - k} - 2^{2 n - 2 k}`,
so the exact probability under uniform random `(a, b)` is `2^{1 - k} - 2^{-2 k}`. -/
theorem card_localParity_eq {n k : ℕ} (hk : k ≤ n)
    (U V : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hU : Module.finrank (ZMod 2) U = k) (hV : Module.finrank (ZMod 2) V = k)
    [DecidablePred (fun g : (Fin n → ZMod 2) × (Fin n → ZMod 2) => IsLocalParity U V g)] :
    let localSet := Finset.univ.filter (fun g => IsLocalParity U V g)
    localSet.card = 2 * 2 ^ (2 * n - k) - 2 ^ (2 * n - 2 * k) ∧
      (localSet.card : ℝ) / (2 : ℝ) ^ (2 * n) =
        (2 : ℝ) ^ (1 - (k : ℤ)) - (2 : ℝ) ^ (-(2 * (k : ℤ))) := by
  classical
  set A : Finset (Fin n → ZMod 2) := Finset.univ.filter (fun a => ∀ u ∈ U, dotF2 a u = 0)
  set B : Finset (Fin n → ZMod 2) := Finset.univ.filter (fun b => ∀ v ∈ V, dotF2 b v = 0)
  have hA : A.card = 2 ^ (n - k) := card_annihilator_f2 U hU
  have hB : B.card = 2 ^ (n - k) := card_annihilator_f2 V hV
  set S₁ : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2)) := A ×ˢ Finset.univ
  set S₂ : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2)) := Finset.univ ×ˢ B
  have hunion :
      Finset.univ.filter (fun g : (Fin n → ZMod 2) × (Fin n → ZMod 2) => IsLocalParity U V g) =
        S₁ ∪ S₂ := by
    ext ⟨a, b⟩
    rw [Finset.mem_filter, Finset.mem_union, Finset.mem_product, Finset.mem_product,
      Finset.mem_filter, Finset.mem_filter]
    simp [IsLocalParity]
  have hinter : S₁ ∩ S₂ = A ×ˢ B := by
    ext ⟨a, b⟩; simp [S₁, S₂]
  have hS1 : S₁.card = 2 ^ (2 * n - k) := by
    rw [Finset.card_product, hA, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      ← pow_add, show n - k + n = 2 * n - k by omega]
  have hS2 : S₂.card = 2 ^ (2 * n - k) := by
    rw [Finset.card_product, hB, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      ← pow_add, show n + (n - k) = 2 * n - k by omega]
  have hS12 : (S₁ ∩ S₂).card = 2 ^ (2 * n - 2 * k) := by
    rw [hinter, Finset.card_product, hA, hB, ← pow_add, show n - k + (n - k) = 2 * n - 2 * k by omega]
  have hcard :
      (Finset.univ.filter (fun g : (Fin n → ZMod 2) × (Fin n → ZMod 2) => IsLocalParity U V g)).card =
        2 * 2 ^ (2 * n - k) - 2 ^ (2 * n - 2 * k) := by
    have hie := Finset.card_union_add_card_inter S₁ S₂
    rw [← hunion, hS1, hS2, hS12] at hie
    omega
  refine ⟨hcard, ?_⟩
  have hle_pow : 2 ^ (2 * n - 2 * k) ≤ 2 * 2 ^ (2 * n - k) := by
    have h1 : 2 ^ (2 * n - 2 * k) ≤ 2 ^ (2 * n - k) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  rw [hcard, Nat.cast_sub hle_pow]
  push_cast
  have hpow1 : (2 : ℝ) ^ (2 * n - k) / (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ (-(k : ℤ)) := by
    rw [← zpow_natCast (2 : ℝ) (2 * n - k), ← zpow_natCast (2 : ℝ) (2 * n),
      ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1; omega
  have hpow2 : (2 : ℝ) ^ (2 * n - 2 * k) / (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ (-(2 * (k : ℤ))) := by
    rw [← zpow_natCast (2 : ℝ) (2 * n - 2 * k), ← zpow_natCast (2 : ℝ) (2 * n),
      ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1; omega
  rw [sub_div, mul_div_assoc, hpow1, hpow2]
  have htwo : (2 : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) = (2 : ℝ) ^ (1 - (k : ℤ)) := by
    rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  rw [htwo]

/-- **Linear-Scale Union Bound Inequality (`95W §4`):**
For EVERY `k ≥ 2` and `n ≥ 1`, `2^{2 k n} * (2^{1 - k} - 2^{-2 k})^{5 n} < 1`! -/
theorem parity_projection_union_bound_lt_one {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    (2 : ℝ) ^ (2 * k * n) * ((2 : ℝ) ^ (1 - (k : ℤ)) - (2 : ℝ) ^ (-(2 * (k : ℤ)))) ^ (5 * n) < 1 := by
  have hbase_nat : (2 ^ (k + 1) - 1) ^ 5 < 2 ^ (8 * k) := by
    by_cases hk2 : k = 2
    · subst hk2; norm_num
    · have hk3 : 3 ≤ k := by omega
      have h1 : 2 ^ (k + 1) - 1 < 2 ^ (k + 1) := Nat.sub_lt (Nat.pos_of_ne_zero (by positivity)) (by norm_num)
      calc
        (2 ^ (k + 1) - 1) ^ 5 < (2 ^ (k + 1)) ^ 5 := Nat.pow_lt_pow_left h1 (by omega)
        _ = 2 ^ (5 * (k + 1)) := by rw [← pow_mul]; ring_nf
        _ ≤ 2 ^ (8 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsingle : (2 : ℝ) ^ (2 * k) * ((2 : ℝ) ^ (1 - (k : ℤ)) - (2 : ℝ) ^ (-(2 * (k : ℤ)))) ^ 5 < 1 := by
    have hrew : (2 : ℝ) ^ (1 - (k : ℤ)) - (2 : ℝ) ^ (-(2 * (k : ℤ))) =
        ((2 ^ (k + 1) - 1 : ℕ) : ℝ) / (2 : ℝ) ^ (2 * k) := by
      have hle1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by norm_num)
      rw [Nat.cast_sub hle1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_div]
      have h1 : (2 : ℝ) ^ (k + 1) / (2 : ℝ) ^ (2 * k) = (2 : ℝ) ^ (1 - (k : ℤ)) := by
        rw [← zpow_natCast (2 : ℝ) (k + 1), ← zpow_natCast (2 : ℝ) (2 * k),
          ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; omega
      have h2 : (1 : ℝ) / (2 : ℝ) ^ (2 * k) = (2 : ℝ) ^ (-(2 * (k : ℤ))) := by
        rw [one_div, ← zpow_natCast (2 : ℝ) (2 * k), ← zpow_neg]
        congr 1
      rw [h1, h2]
    rw [hrew, div_pow]
    have hden_pos : (0 : ℝ) < ((2 : ℝ) ^ (2 * k)) ^ 5 := by positivity
    rw [mul_div_assoc', div_lt_one hden_pos]
    have hbaseR : (((2 ^ (k + 1) - 1 : ℕ) : ℝ) ^ 5) < (2 : ℝ) ^ (8 * k) := by
      exact_mod_cast hbase_nat
    have hrhs : (2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ (8 * k) = ((2 : ℝ) ^ (2 * k)) ^ 5 := by
      rw [← pow_add, ← pow_mul]; congr 1; omega
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * k) := by positivity
    calc
      (2 : ℝ) ^ (2 * k) * ((2 ^ (k + 1) - 1 : ℕ) : ℝ) ^ 5
        < (2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ (8 * k) := mul_lt_mul_of_pos_left hbaseR h2k_pos
      _ = ((2 : ℝ) ^ (2 * k)) ^ 5 := hrhs
  have hsingle_nn : 0 ≤ (2 : ℝ) ^ (2 * k) * ((2 : ℝ) ^ (1 - (k : ℤ)) - (2 : ℝ) ^ (-(2 * (k : ℤ)))) ^ 5 := by
    have hdiff_nn : 0 ≤ (2 : ℝ) ^ (1 - (k : ℤ)) - (2 : ℝ) ^ (-(2 * (k : ℤ))) := by
      have hle : (-(2 * (k : ℤ))) ≤ 1 - (k : ℤ) := by omega
      have hpow := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle
      linarith
    positivity
  have hpow_lt :
      ((2 : ℝ) ^ (2 * k) * ((2 : ℝ) ^ (1 - (k : ℤ)) - (2 : ℝ) ^ (-(2 * (k : ℤ)))) ^ 5) ^ n < 1 := by
    calc
      ((2 : ℝ) ^ (2 * k) * ((2 : ℝ) ^ (1 - (k : ℤ)) - (2 : ℝ) ^ (-(2 * (k : ℤ)))) ^ 5) ^ n
        < 1 ^ n := pow_lt_pow_left₀ hsingle hsingle_nn (by omega)
      _ = 1 := one_pow n
  rw [mul_pow, ← pow_mul, ← pow_mul] at hpow_lt
  exact hpow_lt

/-- **Exact Linear-Scale Parity-Projection Obstruction (`95W §4`):**
For EVERY `n ≥ 1` and `2 ≤ k ≤ n`, there EXISTS a family of `5 n` parity gates
`G : Fin (5 n) → (𝔽₂^n)²` that CANNOT be localized on ANY pair of `k`-dimensional subspaces
`U, V ≤ 𝔽₂^n`! -/
theorem parity_projection_obstruction_5n {n k : ℕ} (hn : 1 ≤ n) (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    ∃ G : Fin (5 * n) → (Fin n → ZMod 2) × (Fin n → ZMod 2),
      ∀ (U V : Submodule (ZMod 2) (Fin n → ZMod 2)),
        Module.finrank (ZMod 2) U = k →
        Module.finrank (ZMod 2) V = k →
        ∃ i : Fin (5 * n), ¬ IsLocalParity U V (G i) := by
  classical
  -- Index all k-dimensional subspace pairs via linearly independent k-tuples (u, v)
  let TuplePair := (Fin k → (Fin n → ZMod 2)) × (Fin k → (Fin n → ZMod 2))
  let GoodBases : Finset TuplePair :=
    Finset.univ.filter (fun p : TuplePair =>
      LinearIndependent (ZMod 2) p.1 ∧ LinearIndependent (ZMod 2) p.2)
  let BadFamilies : TuplePair → Finset (Fin (5 * n) → (Fin n → ZMod 2) × (Fin n → ZMod 2)) :=
    fun p =>
      Finset.univ.filter (fun G =>
        ∀ i : Fin (5 * n),
          IsLocalParity (Submodule.span (ZMod 2) (Set.range p.1))
            (Submodule.span (ZMod 2) (Set.range p.2)) (G i))
  -- For each linearly independent pair p, |BadFamilies p| = |localSet|^{5 n}
  have hbad_card : ∀ p ∈ GoodBases,
      ((BadFamilies p).card : ℝ) / ((2 : ℝ) ^ (2 * n)) ^ (5 * n) =
        ((2 : ℝ) ^ (1 - (k : ℤ)) - (2 : ℝ) ^ (-(2 * (k : ℤ)))) ^ (5 * n) := by
    intro p hp
    obtain ⟨hli1, hli2⟩ := (Finset.mem_filter.mp hp).2
    set U := Submodule.span (ZMod 2) (Set.range p.1)
    set V := Submodule.span (ZMod 2) (Set.range p.2)
    have hU : Module.finrank (ZMod 2) U = k := by
      rw [finrank_span_eq_card hli1, Fintype.card_fin]
    have hV : Module.finrank (ZMod 2) V = k := by
      rw [finrank_span_eq_card hli2, Fintype.card_fin]
    set L : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2)) :=
      Finset.univ.filter (fun g => IsLocalParity U V g)
    have hcard_fn : (BadFamilies p).card = L.card ^ (5 * n) := by
      have heq : (BadFamilies p).card = Fintype.card (Fin (5 * n) → L) := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr
          { toFun := fun G i =>
              ⟨G.1 i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp G.2).2 i⟩⟩
            invFun := fun f =>
              ⟨fun i => (f i).1,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => (Finset.mem_filter.mp (f i).2).2⟩⟩
            left_inv := fun G => Subtype.ext rfl
            right_inv := fun f => funext fun i => Subtype.ext rfl }
      rw [heq, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    rw [hcard_fn, Nat.cast_pow, ← div_pow]
    rw [(card_localParity_eq hkn U V hU hV).2]
  -- Total bad families across all GoodBases is strictly less than |univ| = (2^{2n})^{5n}
  have hunion_lt : (GoodBases.biUnion BadFamilies).card <
      Fintype.card (Fin (5 * n) → (Fin n → ZMod 2) × (Fin n → ZMod 2)) := by
    have htotal_card :
        Fintype.card (Fin (5 * n) → (Fin n → ZMod 2) × (Fin n → ZMod 2)) = (2 ^ (2 * n)) ^ (5 * n) := by
      simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ZMod.card, ← pow_add,
        show n + n = 2 * n by omega]
    rw [htotal_card]
    have hden_pos : (0 : ℝ) < ((2 : ℝ) ^ (2 * n)) ^ (5 * n) := by positivity
    have hlt_real : ((GoodBases.biUnion BadFamilies).card : ℝ) < ((2 : ℝ) ^ (2 * n)) ^ (5 * n) := by
      rw [← div_lt_one hden_pos]
      have hbi_le : ((GoodBases.biUnion BadFamilies).card : ℝ) ≤
          ∑ p ∈ GoodBases, ((BadFamilies p).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      have hdiv_le : ((GoodBases.biUnion BadFamilies).card : ℝ) / ((2 : ℝ) ^ (2 * n)) ^ (5 * n) ≤
          ∑ p ∈ GoodBases, ((BadFamilies p).card : ℝ) / ((2 : ℝ) ^ (2 * n)) ^ (5 * n) := by
        rw [← Finset.sum_div]
        exact div_le_div_of_nonneg_right hbi_le hden_pos.le
      have hsum_eq :
          ∑ p ∈ GoodBases, ((BadFamilies p).card : ℝ) / ((2 : ℝ) ^ (2 * n)) ^ (5 * n) =
            (GoodBases.card : ℝ) * ((2 : ℝ) ^ (1 - (k : ℤ)) - (2 : ℝ) ^ (-(2 * (k : ℤ)))) ^ (5 * n) := by
        calc
          ∑ p ∈ GoodBases, ((BadFamilies p).card : ℝ) / ((2 : ℝ) ^ (2 * n)) ^ (5 * n)
            = ∑ _p ∈ GoodBases, ((2 : ℝ) ^ (1 - (k : ℤ)) - (2 : ℝ) ^ (-(2 * (k : ℤ)))) ^ (5 * n) :=
                Finset.sum_congr rfl hbad_card
          _ = (GoodBases.card : ℝ) * ((2 : ℝ) ^ (1 - (k : ℤ)) - (2 : ℝ) ^ (-(2 * (k : ℤ)))) ^ (5 * n) := by
                rw [Finset.sum_const, nsmul_eq_mul]
      have hGB_le : (GoodBases.card : ℝ) ≤ (2 : ℝ) ^ (2 * k * n) := by
        have hnat : GoodBases.card ≤ Fintype.card TuplePair := Finset.card_le_univ _
        have htp : Fintype.card TuplePair = 2 ^ (2 * k * n) := by
          dsimp only [TuplePair]
          simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card,
            ← pow_mul, ← pow_add]
          congr 1; ring
        rw [htp] at hnat
        exact_mod_cast hnat
      have hprob_nn : 0 ≤ ((2 : ℝ) ^ (1 - (k : ℤ)) - (2 : ℝ) ^ (-(2 * (k : ℤ)))) ^ (5 * n) := by
        have hle : (-(2 * (k : ℤ))) ≤ 1 - (k : ℤ) := by omega
        have hpow := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle
        have : 0 ≤ (2 : ℝ) ^ (1 - (k : ℤ)) - (2 : ℝ) ^ (-(2 * (k : ℤ))) := by linarith
        positivity
      calc
        ((GoodBases.biUnion BadFamilies).card : ℝ) / ((2 : ℝ) ^ (2 * n)) ^ (5 * n)
          ≤ (GoodBases.card : ℝ) * ((2 : ℝ) ^ (1 - (k : ℤ)) - (2 : ℝ) ^ (-(2 * (k : ℤ)))) ^ (5 * n) :=
              hdiv_le.trans_eq hsum_eq
        _ ≤ (2 : ℝ) ^ (2 * k * n) * ((2 : ℝ) ^ (1 - (k : ℤ)) - (2 : ℝ) ^ (-(2 * (k : ℤ)))) ^ (5 * n) :=
              mul_le_mul_of_nonneg_right hGB_le hprob_nn
        _ < 1 := parity_projection_union_bound_lt_one hk2 hn
    exact_mod_cast hlt_real
  -- Pick a gate family G outside the bad union!
  have hex : ∃ G : Fin (5 * n) → (Fin n → ZMod 2) × (Fin n → ZMod 2),
      G ∉ GoodBases.biUnion BadFamilies := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset (Fin (5 * n) → (Fin n → ZMod 2) × (Fin n → ZMod 2))) ⊆
        GoodBases.biUnion BadFamilies := fun G _ => hall G
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ] at hle
    omega
  obtain ⟨G, hG_not⟩ := hex
  refine ⟨G, fun U V hU hV => ?_⟩
  let BU : Module.Basis (Fin k) (ZMod 2) U := (Module.finBasis (ZMod 2) U).reindex (finCongr hU)
  let BV : Module.Basis (Fin k) (ZMod 2) V := (Module.finBasis (ZMod 2) V).reindex (finCongr hV)
  let p : TuplePair := (fun j => (BU j).1, fun j => (BV j).1)
  have hli1 : LinearIndependent (ZMod 2) p.1 := by
    have h1 : p.1 = U.subtype ∘ BU := rfl
    rw [h1]
    exact BU.linearIndependent.map' U.subtype U.ker_subtype
  have hli2 : LinearIndependent (ZMod 2) p.2 := by
    have h2 : p.2 = V.subtype ∘ BV := rfl
    rw [h2]
    exact BV.linearIndependent.map' V.subtype V.ker_subtype
  have hspanU : Submodule.span (ZMod 2) (Set.range p.1) = U := by
    have h1 : Set.range p.1 = U.subtype '' Set.range BU := by
      ext x; simp [p]
    rw [h1, ← Submodule.map_span, BU.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hspanV : Submodule.span (ZMod 2) (Set.range p.2) = V := by
    have h2 : Set.range p.2 = V.subtype '' Set.range BV := by
      ext x; simp [p]
    rw [h2, ← Submodule.map_span, BV.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hp_mem : p ∈ GoodBases := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hli1, hli2⟩
  by_contra hall_loc
  push Not at hall_loc
  apply hG_not
  rw [Finset.mem_biUnion]
  refine ⟨p, hp_mem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  rw [hspanU, hspanV]
  exact hall_loc

/-- **Matching Positive Upper Bound (`95W §4`):**
For ANY `k ≤ n` and ANY list of `m ≤ 2 (n - k)` parity gates over `(𝔽₂^n)²`, splitting into two
lists of size at most `n - k` and eliminating the left normals on the first half and right
normals on the second half yields `k`-dimensional subspaces `U, V ≤ 𝔽₂^n` on which EVERY gate
is local! -/
theorem parity_projection_positive_2nk {n k m : ℕ} (hk : k ≤ n) (hm : m ≤ 2 * (n - k))
    (G : Fin m → (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    ∃ U V : Submodule (ZMod 2) (Fin n → ZMod 2),
      Module.finrank (ZMod 2) U = k ∧
      Module.finrank (ZMod 2) V = k ∧
      ∀ i : Fin m, IsLocalParity U V (G i) := by
  set m1 : ℕ := min m (n - k)
  set m2 : ℕ := m - m1
  have hm1_le : m1 ≤ n - k := min_le_right _ _
  have hm2_le : m2 ≤ n - k := by omega
  let A1 : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m1 → ZMod 2) :=
    { toFun := fun u i => dotF2 (G ⟨i.1, lt_of_lt_of_le i.2 (min_le_left _ _)⟩).1 u
      map_add' := fun u₁ u₂ => by
        ext i; simp only [Pi.add_apply, dotF2, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, dotF2]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring }
  let A2 : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m2 → ZMod 2) :=
    { toFun := fun v i => dotF2 (G ⟨m1 + i.1, by omega⟩).2 v
      map_add' := fun v₁ v₂ => by
        ext i; simp only [Pi.add_apply, dotF2, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, dotF2]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring }
  have hker1 : k ≤ Module.finrank (ZMod 2) (LinearMap.ker A1) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker A1
    have hdom : Module.finrank (ZMod 2) (Fin n → ZMod 2) = n := by simp
    have hrng : Module.finrank (ZMod 2) (LinearMap.range A1) ≤ m1 :=
      (Submodule.finrank_le _).trans (by simp)
    omega
  have hker2 : k ≤ Module.finrank (ZMod 2) (LinearMap.ker A2) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker A2
    have hdom : Module.finrank (ZMod 2) (Fin n → ZMod 2) = n := by simp
    have hrng : Module.finrank (ZMod 2) (LinearMap.range A2) ≤ m2 :=
      (Submodule.finrank_le _).trans (by simp)
    omega
  -- Take k-dimensional subspaces U ≤ ker A1 and V ≤ ker A2
  let b1 := Module.finBasis (ZMod 2) (LinearMap.ker A1)
  let b2 := Module.finBasis (ZMod 2) (LinearMap.ker A2)
  let emb1 : Fin k → Fin (Module.finrank (ZMod 2) (LinearMap.ker A1)) :=
    fun j => ⟨j.1, lt_of_lt_of_le j.2 hker1⟩
  let emb2 : Fin k → Fin (Module.finrank (ZMod 2) (LinearMap.ker A2)) :=
    fun j => ⟨j.1, lt_of_lt_of_le j.2 hker2⟩
  let U : Submodule (ZMod 2) (Fin n → ZMod 2) :=
    Submodule.span (ZMod 2) (Set.range (fun j : Fin k => (b1 (emb1 j)).1))
  let V : Submodule (ZMod 2) (Fin n → ZMod 2) :=
    Submodule.span (ZMod 2) (Set.range (fun j : Fin k => (b2 (emb2 j)).1))
  have hli1 : LinearIndependent (ZMod 2) (fun j : Fin k => (b1 (emb1 j)).1) := by
    have hinj : Function.Injective emb1 := fun j₁ j₂ h => Fin.ext (by simpa [emb1] using congrArg Fin.val h)
    have hcomp : (fun j : Fin k => (b1 (emb1 j)).1) = (LinearMap.ker A1).subtype ∘ (b1 ∘ emb1) := rfl
    rw [hcomp]
    exact (b1.linearIndependent.comp emb1 hinj).map' (LinearMap.ker A1).subtype
      (LinearMap.ker A1).ker_subtype
  have hli2 : LinearIndependent (ZMod 2) (fun j : Fin k => (b2 (emb2 j)).1) := by
    have hinj : Function.Injective emb2 := fun j₁ j₂ h => Fin.ext (by simpa [emb2] using congrArg Fin.val h)
    have hcomp : (fun j : Fin k => (b2 (emb2 j)).1) = (LinearMap.ker A2).subtype ∘ (b2 ∘ emb2) := rfl
    rw [hcomp]
    exact (b2.linearIndependent.comp emb2 hinj).map' (LinearMap.ker A2).subtype
      (LinearMap.ker A2).ker_subtype
  have hU_dim : Module.finrank (ZMod 2) U = k := by
    rw [finrank_span_eq_card hli1, Fintype.card_fin]
  have hV_dim : Module.finrank (ZMod 2) V = k := by
    rw [finrank_span_eq_card hli2, Fintype.card_fin]
  have hU_le : U ≤ LinearMap.ker A1 := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact (b1 (emb1 j)).2
  have hV_le : V ≤ LinearMap.ker A2 := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact (b2 (emb2 j)).2
  refine ⟨U, V, hU_dim, hV_dim, fun i => ?_⟩
  by_cases hi : i.1 < m1
  · left
    intro u hu
    have hker := hU_le hu
    have hi_eq : (⟨i.1, lt_of_lt_of_le hi (min_le_left _ _)⟩ : Fin m) = i := Fin.ext rfl
    have h0 : A1 u ⟨i.1, hi⟩ = 0 := congrFun hker ⟨i.1, hi⟩
    simpa [A1, hi_eq] using h0
  · right
    intro v hv
    have hker := hV_le hv
    have hidx : i.1 - m1 < m2 := by omega
    have hi_eq : (⟨m1 + (i.1 - m1), by omega⟩ : Fin m) = i := Fin.ext (by dsimp only; omega)
    have h0 : A2 v ⟨i.1 - m1, hidx⟩ = 0 := congrFun hker ⟨i.1 - m1, hidx⟩
    simpa [A2, hi_eq] using h0

end Part3_DenseNormalsAndProjectionObstruction

/-! ============================================================================================
## Part IV (`95W §§5–6`): Realizable Hidden Cycles, Known-Support Recovery & Multiscale DP
============================================================================================ -/

section Part4_HiddenCyclesRecoveryAndMultiscaleDP

/-! ### 4A. Hidden-Cycle Vertex/Edge Law & Conditional-Independence Tensor Formula (`95W §5`) -/

/-- Vertex sign variables `U = s + t`, `V = s - t` parameterized by `(h, s)` with `t = h * s`
so `s * t = h` (`95W §5`). -/
def cycleU (h s : Bool) : ℤ :=
  boolSignInt s + boolSignInt h * boolSignInt s

def cycleV (h s : Bool) : ℤ :=
  boolSignInt s - boolSignInt h * boolSignInt s

/-- Single-edge hidden-cycle threshold score `T_i = 1 + 2 z_i + U_i + V_{i+1}` (`95W §5`). -/
def cycleEdgeScore (h1 h2 s1 s2 z : Bool) : ℤ :=
  1 + 2 * boolSignInt z + cycleU h1 s1 + cycleV h2 s2

/-- Exact activation law of `(U_i, V_i)` given `h_i`:
when `h_i = true`, `V_i = 0` and `U_i = 2 s_i`; when `h_i = false`, `U_i = 0` and `V_i = 2 s_i`. -/
theorem cycle_UV_cases (h s : Bool) :
    (h = true → cycleU h s = 2 * boolSignInt s ∧ cycleV h s = 0) ∧
    (h = false → cycleU h s = 0 ∧ cycleV h s = 2 * boolSignInt s) := by
  cases h <;> cases s <;> decide

/-- `cycleEdgeScore` is ALWAYS odd (nonzero) and strictly bounded by `16` (`|T_i| ≤ 7 < 16`). -/
theorem cycleEdgeScore_nonzero_and_lt_16 (h1 h2 s1 s2 z : Bool) :
    cycleEdgeScore h1 h2 s1 s2 z ≠ 0 ∧ |cycleEdgeScore h1 h2 s1 s2 z| < 16 := by
  cases h1 <;> cases h2 <;> cases s1 <;> cases s2 <;> cases z <;> decide

/-- **Exact Single-Edge Threshold Law (`95W §5`):**
For every vertex-sign pair `(h_i, h_{i+1})`,
`Pr[1 + 2 z_i + U_i + V_{i+1} > 0 | h_i, h_{i+1}] = 5 / 8 + (1 / 8) * h_i * h_{i+1}`. -/
theorem cycle_edge_threshold_prob (h1 h2 : Bool) :
    ((Finset.univ.filter (fun x : Bool × Bool × Bool =>
        0 < cycleEdgeScore h1 h2 x.1 x.2.1 x.2.2)).card : ℝ) / 8 =
      5 / 8 + (1 / 8 : ℝ) * bitSign h1 * bitSign h2 := by
  have hcount :
      (Finset.univ.filter (fun x : Bool × Bool × Bool =>
          0 < cycleEdgeScore h1 h2 x.1 x.2.1 x.2.2)).card =
        if h1 = h2 then 6 else 4 := by
    cases h1 <;> cases h2 <;> decide
  rw [hcount]
  cases h1 <;> cases h2 <;> norm_num [bitSign]

/-- Cyclic-shift invariance on `Fin g` (`g ≥ 1`):
a subset `S ⊆ Fin g` equals its cyclic shift `S + 1` iff `S = ∅` or `S = Finset.univ`. -/
theorem cycle_shift_invariant_iff {g : ℕ} [NeZero g] (S : Finset (Fin g)) :
    S.image (fun i : Fin g => i + 1) = S ↔ S = ∅ ∨ S = Finset.univ := by
  constructor
  · intro hshift
    by_cases hemp : S = ∅
    · exact Or.inl hemp
    · right
      obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have hadd : ∀ k : ℕ, a + Fin.ofNat g k ∈ S := by
        intro k
        induction k with
        | zero =>
          have h0 : Fin.ofNat g 0 = 0 := Fin.ext (by simp)
          simpa [h0] using ha
        | succ k ih =>
          have hmem : a + Fin.ofNat g k + 1 ∈ S.image (fun i : Fin g => i + 1) :=
            Finset.mem_image.mpr ⟨a + Fin.ofNat g k, ih, rfl⟩
          rw [hshift] at hmem
          have hsucc : Fin.ofNat g (k + 1) = Fin.ofNat g k + 1 := by
            apply Fin.ext
            have hg_pos : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
            simp [Fin.val_add, Nat.add_mod, Nat.mod_mod_of_dvd]
          rw [hsucc, ← add_assoc]
          exact hmem
      ext b
      simp only [Finset.mem_univ, iff_true]
      have hcast : a + Fin.ofNat g (b - a).1 = b := by
        have hba : Fin.ofNat g (b - a).1 = b - a := Fin.ext (by simp)
        rw [hba, add_sub_cancel]
      simpa [hcast] using hadd (b - a).1
  · rintro (rfl | rfl)
    · simp
    · ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact ⟨x - 1, sub_add_cancel x 1⟩

/-- **Hidden-Cycle Conditional-Independence Tensor Expectation Theorem (`95W §5`):**
For any cycle length `g ≥ 1` (in particular `g ≥ 3`), any output space `α`, and any edge laws
`μ_i + h_i h_{i+1} ν_i`, averaging over independent uniform vertex signs `h : Fin g → Bool`
yields the exact tensor sum
`E_h [ ⊗_{i=1}^g (μ_i + h_i h_{i+1} ν_i) ] = ⊗_{i=1}^g μ_i + ⊗_{i=1}^g ν_i`! -/
theorem hidden_cycle_tensor_expectation {g : ℕ} [NeZero g] {α : Type*}
    (μ ν : Fin g → α → ℝ) (y : Fin g → α) :
    (∑ h : Fin g → Bool,
        ∏ i : Fin g, (μ i (y i) + bitSign (h i) * bitSign (h (i + 1)) * ν i (y i))) /
        (2 : ℝ) ^ g =
      (∏ i : Fin g, μ i (y i)) + (∏ i : Fin g, ν i (y i)) := by
  classical
  -- Step 1: Expand each product over edge subsets S ⊆ Fin g
  have hexpand : ∀ h : Fin g → Bool,
      ∏ i : Fin g, (μ i (y i) + bitSign (h i) * bitSign (h (i + 1)) * ν i (y i)) =
        ∑ S ∈ (Finset.univ : Finset (Fin g)).powerset,
          (∏ i ∈ S, (bitSign (h i) * bitSign (h (i + 1)))) *
          ((∏ i ∈ S, ν i (y i)) * (∏ i ∈ Finset.univ \ S, μ i (y i))) := by
    intro h
    have hcomm : ∀ i : Fin g,
        μ i (y i) + bitSign (h i) * bitSign (h (i + 1)) * ν i (y i) =
          bitSign (h i) * bitSign (h (i + 1)) * ν i (y i) + μ i (y i) := fun i => add_comm _ _
    simp_rw [hcomm]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_mul_distrib]
    ring
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  -- Step 2: Evaluate ∑_h ∏_{i ∈ S} (h_i h_{i+1}) via Walsh characters
  have hwalsh : ∀ (S : Finset (Fin g)) (h : Fin g → Bool),
      ∏ i ∈ S, (bitSign (h i) * bitSign (h (i + 1))) =
        walshChar (symmDiff S (S.image (fun i : Fin g => i + 1))) h := by
    intro S h
    rw [Finset.prod_mul_distrib]
    have hshift : ∏ i ∈ S, bitSign (h (i + 1)) =
        ∏ j ∈ S.image (fun i : Fin g => i + 1), bitSign (h j) := by
      rw [Finset.prod_image]
      intro a _ b _ hab
      exact add_right_cancel hab
    rw [hshift]
    exact walshChar_mul S (S.image (fun i : Fin g => i + 1)) h
  have hsum_h : ∀ S : Finset (Fin g),
      ∑ h : Fin g → Bool, ∏ i ∈ S, (bitSign (h i) * bitSign (h (i + 1))) =
        if S = ∅ ∨ S = Finset.univ then (2 : ℝ) ^ g else 0 := by
    intro S
    simp_rw [hwalsh S, sum_walshChar]
    have hiff : symmDiff S (S.image (fun i : Fin g => i + 1)) = ∅ ↔ S = ∅ ∨ S = Finset.univ := by
      conv_lhs => rw [← Finset.bot_eq_empty]
      rw [symmDiff_eq_bot, eq_comm, cycle_shift_invariant_iff S]
    by_cases hcond : S = ∅ ∨ S = Finset.univ
    · simp only [hcond, hiff.mpr hcond, ↓reduceIte]
    · have hne : symmDiff S (S.image (fun i : Fin g => i + 1)) ≠ ∅ := fun h => hcond (hiff.mp h)
      simp only [hcond, hne, ↓reduceIte]
  have hsum_powerset :
      ∑ S ∈ (Finset.univ : Finset (Fin g)).powerset,
          ∑ h : Fin g → Bool,
            (∏ i ∈ S, (bitSign (h i) * bitSign (h (i + 1)))) *
              ((∏ i ∈ S, ν i (y i)) * (∏ i ∈ Finset.univ \ S, μ i (y i))) =
        (2 : ℝ) ^ g * ((∏ i : Fin g, μ i (y i)) + (∏ i : Fin g, ν i (y i))) := by
    have hpull : ∀ S : Finset (Fin g),
        ∑ h : Fin g → Bool,
            (∏ i ∈ S, (bitSign (h i) * bitSign (h (i + 1)))) *
              ((∏ i ∈ S, ν i (y i)) * (∏ i ∈ Finset.univ \ S, μ i (y i))) =
          (if S = ∅ ∨ S = Finset.univ then (2 : ℝ) ^ g else 0) *
            ((∏ i ∈ S, ν i (y i)) * (∏ i ∈ Finset.univ \ S, μ i (y i))) := by
      intro S
      rw [← Finset.sum_mul, hsum_h S]
    simp_rw [hpull]
    have hne_eu : (∅ : Finset (Fin g)) ≠ Finset.univ := by
      intro h
      have h0 : (0 : Fin g) ∈ (∅ : Finset (Fin g)) := by rw [h]; exact Finset.mem_univ 0
      exact Finset.notMem_empty _ h0
    have hsub : ({∅, Finset.univ} : Finset (Finset (Fin g))) ⊆ (Finset.univ : Finset (Fin g)).powerset := by
      intro S hS
      simp only [Finset.mem_powerset]
      exact Finset.subset_univ S
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair hne_eu]
      simp [mul_add]
    · intro S _ hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      simp [hnot.1, hnot.2]
  rw [hsum_powerset]
  have h2g : (2 : ℝ) ^ g ≠ 0 := by positivity
  field_simp [h2g]

/-- **Proper-Subset Marginal Independence (`95W §5`):**
When each edge perturbation `ν_i` has total mass `∑_a ν_i(a) = 0` and each baseline `μ_i` has
total mass `∑_a μ_i(a) = 1`, marginalizing the hidden-cycle tensor law over ANY proper subset
`J ⊂ Finset.univ` (`J ≠ Finset.univ`) cancels `⊗ ν_i` completely and recovers the EXACT
independent product baseline `∏_{i ∈ J} μ_i(y_i)`! -/
theorem hidden_cycle_proper_marginal_eq_prod {g : ℕ} [NeZero g] {α : Type*} [Fintype α] [DecidableEq α]
    (μ ν : Fin g → α → ℝ)
    (hμ_mass : ∀ i : Fin g, ∑ a : α, μ i a = 1)
    (hν_zero : ∀ i : Fin g, ∑ a : α, ν i a = 0)
    (J : Finset (Fin g)) (hJ_proper : J ≠ Finset.univ)
    (yJ : Fin g → α) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin g → α => ∀ i ∈ J, y i = yJ i),
        ((∑ h : Fin g → Bool,
            ∏ i : Fin g, (μ i (y i) + bitSign (h i) * bitSign (h (i + 1)) * ν i (y i))) /
            (2 : ℝ) ^ g) =
      ∏ i ∈ J, μ i (yJ i) := by
  classical
  simp_rw [hidden_cycle_tensor_expectation, Finset.sum_add_distrib]
  -- Helper: sum of ∏_{i : Fin g} f i (y i) over extensions of yJ on J
  have hfact : ∀ f : Fin g → α → ℝ,
      ∑ y ∈ Finset.univ.filter (fun y : Fin g → α => ∀ i ∈ J, y i = yJ i),
          ∏ i : Fin g, f i (y i) =
        (∏ i ∈ J, f i (yJ i)) * ∏ i ∈ Finset.univ \ J, ∑ a : α, f i a := by
    intro f
    -- Bijection between extensions of yJ on J and assignments on (Finset.univ \ J)
    set K : Finset (Fin g) := Finset.univ \ J
    let extFun : (K → α) → (Fin g → α) := fun z i => if hi : i ∈ K then z ⟨i, hi⟩ else yJ i
    have hbij :
        ∑ y ∈ Finset.univ.filter (fun y : Fin g → α => ∀ i ∈ J, y i = yJ i),
            ∏ i : Fin g, f i (y i) =
          ∑ z : K → α, ∏ i : Fin g, f i (extFun z i) := by
      refine Finset.sum_bij (fun y hy => fun k => y k.1) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro y₁ hy₁ y₂ hy₂ heq
        ext i
        by_cases hi : i ∈ J
        · exact ((Finset.mem_filter.mp hy₁).2 i hi).trans ((Finset.mem_filter.mp hy₂).2 i hi).symm
        · have hiK : i ∈ K := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
          exact congrFun heq ⟨i, hiK⟩
      · intro z _
        refine ⟨extFun z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩, ?_⟩
        · have hnotK : i ∉ K := fun h => (Finset.mem_sdiff.mp h).2 hi
          simp [extFun, hnotK]
        · ext k; simp [extFun, k.2]
      · intro y hy
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hiK : i ∈ K
        · simp [extFun, hiK]
        · have hiJ : i ∈ J := by
            by_contra hnot
            exact hiK (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hnot⟩)
          simp [extFun, hiK, (Finset.mem_filter.mp hy).2 i hiJ]
    rw [hbij]
    have hsplit : ∀ z : K → α,
        ∏ i : Fin g, f i (extFun z i) =
          (∏ i ∈ J, f i (yJ i)) * ∏ k : K, f k.1 (z k) := by
      intro z
      have hunion : (Finset.univ : Finset (Fin g)) = J ∪ K := by
        ext i; simp only [K, Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]
        tauto
      have hdisj : Disjoint J K := Finset.disjoint_sdiff
      conv_lhs => rw [hunion, Finset.prod_union hdisj]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hnotK : i ∉ K := fun h => (Finset.mem_sdiff.mp h).2 hi
        simp [extFun, hnotK]
      · rw [← Finset.prod_coe_sort K (fun i => f i (extFun z i))]
        refine Finset.prod_congr rfl fun k _ => by simp [extFun, k.2]
    simp_rw [hsplit, ← Finset.mul_sum]
    congr 1
    rw [← Fintype.prod_sum (fun (k : K) (a : α) => f k.1 a)]
    exact Finset.prod_coe_sort K (fun i => ∑ a : α, f i a)
  rw [hfact μ, hfact ν]
  have hμ_one : ∏ i ∈ Finset.univ \ J, ∑ a : α, μ i a = 1 :=
    Finset.prod_eq_one fun i _ => hμ_mass i
  have hK_ne : (Finset.univ \ J).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    exact hJ_proper (Finset.Subset.antisymm (Finset.subset_univ J) hemp)
  obtain ⟨i₀, hi₀⟩ := hK_ne
  have hν_prod_zero : ∏ i ∈ Finset.univ \ J, ∑ a : α, ν i a = 0 :=
    Finset.prod_eq_zero hi₀ (hν_zero i₀)
  rw [hμ_one, hν_prod_zero, mul_one, mul_zero, add_zero]

/-! ### 4B. Exact Flexible-Pair Halfspace Weight Tables (`95W §5`) -/

/-- The six weights of `K = (1, 1, 2, 8, 10, 11)` (`95W §5`). -/
def K_weights : Fin 6 → ℤ := ![1, 1, 2, 8, 10, 11]

/-- The six weights of `J = (1, 1, 3, 4, 4, 6)` (`95W §5`). -/
def J_weights : Fin 6 → ℤ := ![1, 1, 3, 4, 4, 6]

/-- Integer sum `K(x)` of six fair bits with weights `(1, 1, 2, 8, 10, 11)`. -/
def K_sum (x : Fin 6 → Bool) : ℤ :=
  ∑ i : Fin 6, if x i then K_weights i else 0

/-- Integer sum `J(y)` of six fair bits with weights `(1, 1, 3, 4, 4, 6)`. -/
def J_sum (y : Fin 6 → Bool) : ℤ :=
  ∑ i : Fin 6, if y i then J_weights i else 0

/-- Explicit equivalence between `Fin 6 → Bool` and 6-tuples of `Bool` for fast kernel counting
(ZERO `native_decide`). -/
def fin6BoolEquiv : (Fin 6 → Bool) ≃ Bool × Bool × Bool × Bool × Bool × Bool where
  toFun x := (x 0, x 1, x 2, x 3, x 4, x 5)
  invFun t i := match i with
    | ⟨0, _⟩ => t.1
    | ⟨1, _⟩ => t.2.1
    | ⟨2, _⟩ => t.2.2.1
    | ⟨3, _⟩ => t.2.2.2.1
    | ⟨4, _⟩ => t.2.2.2.2.1
    | ⟨5, _⟩ => t.2.2.2.2.2
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv t := by rcases t with ⟨a, b, c, d, e, f⟩; rfl

private def K_tuple (t : Bool × Bool × Bool × Bool × Bool × Bool) : ℤ :=
  (if t.1 then 1 else 0) + (if t.2.1 then 1 else 0) + (if t.2.2.1 then 2 else 0) +
  (if t.2.2.2.1 then 8 else 0) + (if t.2.2.2.2.1 then 10 else 0) + (if t.2.2.2.2.2 then 11 else 0)

private def J_tuple (t : Bool × Bool × Bool × Bool × Bool × Bool) : ℤ :=
  (if t.1 then 1 else 0) + (if t.2.1 then 1 else 0) + (if t.2.2.1 then 3 else 0) +
  (if t.2.2.2.1 then 4 else 0) + (if t.2.2.2.2.1 then 4 else 0) + (if t.2.2.2.2.2 then 6 else 0)

private theorem K_sum_eq_tuple (x : Fin 6 → Bool) : K_sum x = K_tuple (fin6BoolEquiv x) := by
  simp only [K_sum, K_weights, K_tuple, fin6BoolEquiv, Fin.sum_univ_six, Equiv.coe_fn_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rfl

private theorem J_sum_eq_tuple (y : Fin 6 → Bool) : J_sum y = J_tuple (fin6BoolEquiv y) := by
  simp only [J_sum, J_weights, J_tuple, fin6BoolEquiv, Fin.sum_univ_six, Equiv.coe_fn_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rfl

private theorem card_filter_fin6 {p : ℤ → Prop} [DecidablePred p]
    (g : (Fin 6 → Bool) → ℤ) (gt : Bool × Bool × Bool × Bool × Bool × Bool → ℤ)
    (h : ∀ x, g x = gt (fin6BoolEquiv x)) :
    (Finset.univ.filter (fun x : Fin 6 → Bool => p (g x))).card =
      (Finset.univ.filter (fun t : Bool × Bool × Bool × Bool × Bool × Bool => p (gt t))).card := by
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun x => ⟨fin6BoolEquiv x.1, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [← h]; exact (Finset.mem_filter.mp x.2).2⟩⟩
      invFun := fun t => ⟨fin6BoolEquiv.symm t.1, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [h, fin6BoolEquiv.apply_symm_apply]; exact (Finset.mem_filter.mp t.2).2⟩⟩
      left_inv := fun x => Subtype.ext (fin6BoolEquiv.symm_apply_apply x.1)
      right_inv := fun t => Subtype.ext (fin6BoolEquiv.apply_symm_apply t.1) }

/-- **Exact Weight Table for `K = (1, 1, 2, 8, 10, 11)` (`95W §5`):**
Counts `< 10`, `= 10`, `= 11` are `(11, 3, 5)`, and baseline `[K ≥ 11]` has count `50` (mean `50/64`)! -/
theorem K_weight_table_counts :
    (Finset.univ.filter (fun x : Fin 6 → Bool => K_sum x < 10)).card = 11 ∧
    (Finset.univ.filter (fun x : Fin 6 → Bool => K_sum x = 10)).card = 3 ∧
    (Finset.univ.filter (fun x : Fin 6 → Bool => K_sum x = 11)).card = 5 ∧
    (Finset.univ.filter (fun x : Fin 6 → Bool => 11 ≤ K_sum x)).card = 50 ∧
    (Finset.univ.filter (fun x : Fin 6 → Bool => 10 ≤ K_sum x)).card = 53 ∧
    (Finset.univ.filter (fun x : Fin 6 → Bool => 12 ≤ K_sum x)).card = 45 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_filter_fin6 (p := fun s => s < 10) K_sum K_tuple K_sum_eq_tuple]; decide
  · rw [card_filter_fin6 (p := fun s => s = 10) K_sum K_tuple K_sum_eq_tuple]; decide
  · rw [card_filter_fin6 (p := fun s => s = 11) K_sum K_tuple K_sum_eq_tuple]; decide
  · rw [card_filter_fin6 (p := fun s => 11 ≤ s) K_sum K_tuple K_sum_eq_tuple]; decide
  · rw [card_filter_fin6 (p := fun s => 10 ≤ s) K_sum K_tuple K_sum_eq_tuple]; decide
  · rw [card_filter_fin6 (p := fun s => 12 ≤ s) K_sum K_tuple K_sum_eq_tuple]; decide

/-- **Exact Weight Table for `J = (1, 1, 3, 4, 4, 6)` (`95W §5`):**
Counts `< 5`, `= 5`, `= 6` are `(9, 5, 3)`, and baseline `[J ≥ 6]` has count `50` (mean `50/64`)! -/
theorem J_weight_table_counts :
    (Finset.univ.filter (fun y : Fin 6 → Bool => J_sum y < 5)).card = 9 ∧
    (Finset.univ.filter (fun y : Fin 6 → Bool => J_sum y = 5)).card = 5 ∧
    (Finset.univ.filter (fun y : Fin 6 → Bool => J_sum y = 6)).card = 3 ∧
    (Finset.univ.filter (fun y : Fin 6 → Bool => 6 ≤ J_sum y)).card = 50 ∧
    (Finset.univ.filter (fun y : Fin 6 → Bool => 5 ≤ J_sum y)).card = 55 ∧
    (Finset.univ.filter (fun y : Fin 6 → Bool => 7 ≤ J_sum y)).card = 47 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_filter_fin6 (p := fun s => s < 5) J_sum J_tuple J_sum_eq_tuple]; decide
  · rw [card_filter_fin6 (p := fun s => s = 5) J_sum J_tuple J_sum_eq_tuple]; decide
  · rw [card_filter_fin6 (p := fun s => s = 6) J_sum J_tuple J_sum_eq_tuple]; decide
  · rw [card_filter_fin6 (p := fun s => 6 ≤ s) J_sum J_tuple J_sum_eq_tuple]; decide
  · rw [card_filter_fin6 (p := fun s => 5 ≤ s) J_sum J_tuple J_sum_eq_tuple]; decide
  · rw [card_filter_fin6 (p := fun s => 7 ≤ s) J_sum J_tuple J_sum_eq_tuple]; decide

/-- First flexible-pair halfspace `[16 (K - 10 - r) + T > 0]` (`95W §5`). -/
def flexVote1 (x : Fin 6 → Bool) (r : Bool) (T : ℤ) : Bool :=
  decide (0 < 16 * (K_sum x - 10 - boolIndInt r) + T)

/-- Second flexible-pair halfspace `[16 (J - 5 - r) - T > 0]` (`95W §5`). -/
def flexVote2 (y : Fin 6 → Bool) (r : Bool) (T : ℤ) : Bool :=
  decide (0 < 16 * (J_sum y - 5 - boolIndInt r) - T)

/-- Exact characterization of `flexVote1` for any nonzero `T` with `|T| < 16`. -/
theorem flexVote1_eq_true_iff (x : Fin 6 → Bool) (r : Bool) {T : ℤ}
    (hT_ne : T ≠ 0) (hT_lt : |T| < 16) :
    flexVote1 x r T = true ↔
      (r = false ∧ ((0 < T ∧ 10 ≤ K_sum x) ∨ (T < 0 ∧ 11 ≤ K_sum x))) ∨
      (r = true ∧ ((0 < T ∧ 11 ≤ K_sum x) ∨ (T < 0 ∧ 12 ≤ K_sum x))) := by
  unfold flexVote1
  rw [decide_eq_true_eq]
  rcases abs_lt.mp hT_lt with ⟨hT_lo, hT_hi⟩
  cases r <;> simp only [boolIndInt, ↓reduceIte, Bool.false_eq_true, reduceCtorEq, false_and,
    true_and, or_false, false_or] <;> omega

/-- Exact characterization of `flexVote2` for any nonzero `T` with `|T| < 16`. -/
theorem flexVote2_eq_true_iff (y : Fin 6 → Bool) (r : Bool) {T : ℤ}
    (hT_ne : T ≠ 0) (hT_lt : |T| < 16) :
    flexVote2 y r T = true ↔
      (r = false ∧ ((0 < T ∧ 6 ≤ J_sum y) ∨ (T < 0 ∧ 5 ≤ J_sum y))) ∨
      (r = true ∧ ((0 < T ∧ 7 ≤ J_sum y) ∨ (T < 0 ∧ 6 ≤ J_sum y))) := by
  unfold flexVote2
  rw [decide_eq_true_eq]
  rcases abs_lt.mp hT_lt with ⟨hT_lo, hT_hi⟩
  cases r <;> simp only [boolIndInt, ↓reduceIte, Bool.false_eq_true, reduceCtorEq, false_and,
    true_and, or_false, false_or] <;> omega

/-- Independent baseline product law `μ_base` of two independent Bernoulli`(50/64)` votes (`95W §5`). -/
noncomputable def flexBaseLaw (b1 b2 : Bool) : ℝ :=
  (if b1 then (50 : ℝ) / 64 else 14 / 64) * (if b2 then (50 : ℝ) / 64 else 14 / 64)

/-- Exact joint probability of `(flexVote1, flexVote2) = (b1, b2)` over uniform `(x, y, r)`
for fixed score `T` (`95W §5`). -/
noncomputable def flexPairProbGivenT (T : ℤ) (b1 b2 : Bool) : ℝ :=
  ((Finset.univ.filter (fun p : (Fin 6 → Bool) × (Fin 6 → Bool) × Bool =>
      flexVote1 p.1 p.2.2 T = b1 ∧ flexVote2 p.2.1 p.2.2 T = b2)).card : ℝ) / 8192

private theorem card_filter_prod_bool {α β : Type*} [Fintype α] [Fintype β]
    (p1 : α → Bool → Prop) (p2 : β → Bool → Prop)
    [DecidablePred fun x : α × β × Bool => p1 x.1 x.2.2 ∧ p2 x.2.1 x.2.2]
    [DecidablePred fun a : α => p1 a false] [DecidablePred fun a : α => p1 a true]
    [DecidablePred fun b : β => p2 b false] [DecidablePred fun b : β => p2 b true] :
    (Finset.univ.filter (fun x : α × β × Bool => p1 x.1 x.2.2 ∧ p2 x.2.1 x.2.2)).card =
      (Finset.univ.filter (fun a : α => p1 a false)).card *
        (Finset.univ.filter (fun b : β => p2 b false)).card +
      (Finset.univ.filter (fun a : α => p1 a true)).card *
        (Finset.univ.filter (fun b : β => p2 b true)).card := by
  let P := fun x : α × β × Bool => p1 x.1 x.2.2 ∧ p2 x.2.1 x.2.2
  have hsplit : (Finset.univ.filter P).card =
      ((Finset.univ.filter P).filter (fun x => x.2.2 = false)).card +
      ((Finset.univ.filter P).filter (fun x => x.2.2 = true)).card := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter P)
      (p := fun x : α × β × Bool => x.2.2 = false)
    have hnot : (Finset.univ.filter P).filter (fun x => ¬(x.2.2 = false)) =
        (Finset.univ.filter P).filter (fun x => x.2.2 = true) := by
      ext x; simp
    rw [hnot] at h
    exact h.symm
  have hbranch : ∀ (r : Bool) [DecidablePred fun a : α => p1 a r] [DecidablePred fun b : β => p2 b r],
      ((Finset.univ.filter P).filter (fun x => x.2.2 = r)).card =
        (Finset.univ.filter (fun a : α => p1 a r)).card *
        (Finset.univ.filter (fun b : β => p2 b r)).card := by
    intro r _ _
    rw [← Finset.card_product]
    refine Finset.card_bij (fun x _ => (x.1, x.2.1)) ?_ ?_ ?_
    · intro x hx
      have hx' := Finset.mem_filter.mp hx
      have hP := (Finset.mem_filter.mp hx'.1).2
      have hr : x.2.2 = r := hx'.2
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr ▸ hP.1⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr ▸ hP.2⟩⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      have hr1 : x₁.2.2 = r := (Finset.mem_filter.mp hx₁).2
      have hr2 : x₂.2.2 = r := (Finset.mem_filter.mp hx₂).2
      exact Prod.ext h1 (Prod.ext h2 (hr1.trans hr2.symm))
    · intro q hq
      have hq' := Finset.mem_product.mp hq
      exact ⟨(q.1, q.2, r),
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨(Finset.mem_filter.mp hq'.1).2, (Finset.mem_filter.mp hq'.2).2⟩⟩, rfl⟩,
        rfl⟩
  rw [hsplit, hbranch false, hbranch true]

/-- **Exact Flexible-Pair Law Given `T_i` (`95W §5`):**
For ANY nonzero integer `T` with `|T| < 16` (putting `S = (0 < T)`):
- The joint `(1, 1)` probability is IDENTICALLY `(50 / 64)²` regardless of `S`!
- The joint `(0, 0)` probability is IDENTICALLY `(14 / 64)²` regardless of `S`!
- The full joint law is `μ_base + ((8 * S - 5) / 128) * (1_{10} - 1_{01})`! -/
theorem flexPairProbGivenT_exact {T : ℤ} (hT_ne : T ≠ 0) (hT_lt : |T| < 16) (b1 b2 : Bool) :
    let S : Bool := decide (0 < T)
    flexPairProbGivenT T b1 b2 =
      flexBaseLaw b1 b2 +
        ((8 * bitInd S - 5) / 128 : ℝ) *
          ((if b1 = true ∧ b2 = false then (1 : ℝ) else 0) -
           (if b1 = false ∧ b2 = true then (1 : ℝ) else 0)) := by
  intro S
  -- Factor the (x, y, r) count into ∑_{r : Bool} count_x(r) * count_y(r)
  have hfactor :
      (Finset.univ.filter (fun p : (Fin 6 → Bool) × (Fin 6 → Bool) × Bool =>
          flexVote1 p.1 p.2.2 T = b1 ∧ flexVote2 p.2.1 p.2.2 T = b2)).card =
        (Finset.univ.filter (fun x : Fin 6 → Bool => flexVote1 x false T = b1)).card *
          (Finset.univ.filter (fun y : Fin 6 → Bool => flexVote2 y false T = b2)).card +
        (Finset.univ.filter (fun x : Fin 6 → Bool => flexVote1 x true T = b1)).card *
          (Finset.univ.filter (fun y : Fin 6 → Bool => flexVote2 y true T = b2)).card :=
    card_filter_prod_bool (fun x r => flexVote1 x r T = b1) (fun y r => flexVote2 y r T = b2)
  -- Exact counts for flexVote1 and flexVote2 at r = false, true
  have hK := K_weight_table_counts
  have hJ := J_weight_table_counts
  have hcard6 : (Finset.univ : Finset (Fin 6 → Bool)).card = 64 := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    norm_num
  have hcompl : ∀ (p : (Fin 6 → Bool) → Bool) (c : ℕ),
      (Finset.univ.filter (fun x => p x = true)).card = c →
      (Finset.univ.filter (fun x => p x = false)).card = 64 - c := by
    intro p c hc
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 6 → Bool)))
      (p := fun x => p x = true)
    have hnot : Finset.univ.filter (fun x : Fin 6 → Bool => ¬(p x = true)) =
        Finset.univ.filter (fun x => p x = false) := by
      ext x; simp
    rw [hnot, hcard6, hc] at h; omega
  have hV1_pos_f : 0 < T →
      (Finset.univ.filter (fun x => flexVote1 x false T = true)).card = 53 := by
    intro hpos
    have hfilt : Finset.univ.filter (fun x => flexVote1 x false T = true) =
        Finset.univ.filter (fun x => 10 ≤ K_sum x) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        flexVote1_eq_true_iff x false hT_ne hT_lt]
      have : ¬(T < 0) := not_lt.mpr hpos.le
      simp [hpos, this]
    rw [hfilt]; exact hK.2.2.2.2.1
  have hV1_pos_t : 0 < T →
      (Finset.univ.filter (fun x => flexVote1 x true T = true)).card = 50 := by
    intro hpos
    have hfilt : Finset.univ.filter (fun x => flexVote1 x true T = true) =
        Finset.univ.filter (fun x => 11 ≤ K_sum x) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        flexVote1_eq_true_iff x true hT_ne hT_lt]
      have : ¬(T < 0) := not_lt.mpr hpos.le
      simp [hpos, this]
    rw [hfilt]; exact hK.2.2.2.1
  have hV1_neg_f : T < 0 →
      (Finset.univ.filter (fun x => flexVote1 x false T = true)).card = 50 := by
    intro hneg
    have hfilt : Finset.univ.filter (fun x => flexVote1 x false T = true) =
        Finset.univ.filter (fun x => 11 ≤ K_sum x) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        flexVote1_eq_true_iff x false hT_ne hT_lt]
      have : ¬(0 < T) := not_lt.mpr hneg.le
      simp [hneg, this]
    rw [hfilt]; exact hK.2.2.2.1
  have hV1_neg_t : T < 0 →
      (Finset.univ.filter (fun x => flexVote1 x true T = true)).card = 45 := by
    intro hneg
    have hfilt : Finset.univ.filter (fun x => flexVote1 x true T = true) =
        Finset.univ.filter (fun x => 12 ≤ K_sum x) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        flexVote1_eq_true_iff x true hT_ne hT_lt]
      have : ¬(0 < T) := not_lt.mpr hneg.le
      simp [hneg, this]
    rw [hfilt]; exact hK.2.2.2.2.2
  have hV2_pos_f : 0 < T →
      (Finset.univ.filter (fun y => flexVote2 y false T = true)).card = 50 := by
    intro hpos
    have hfilt : Finset.univ.filter (fun y => flexVote2 y false T = true) =
        Finset.univ.filter (fun y => 6 ≤ J_sum y) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        flexVote2_eq_true_iff y false hT_ne hT_lt]
      have : ¬(T < 0) := not_lt.mpr hpos.le
      simp [hpos, this]
    rw [hfilt]; exact hJ.2.2.2.1
  have hV2_pos_t : 0 < T →
      (Finset.univ.filter (fun y => flexVote2 y true T = true)).card = 47 := by
    intro hpos
    have hfilt : Finset.univ.filter (fun y => flexVote2 y true T = true) =
        Finset.univ.filter (fun y => 7 ≤ J_sum y) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        flexVote2_eq_true_iff y true hT_ne hT_lt]
      have : ¬(T < 0) := not_lt.mpr hpos.le
      simp [hpos, this]
    rw [hfilt]; exact hJ.2.2.2.2.2
  have hV2_neg_f : T < 0 →
      (Finset.univ.filter (fun y => flexVote2 y false T = true)).card = 55 := by
    intro hneg
    have hfilt : Finset.univ.filter (fun y => flexVote2 y false T = true) =
        Finset.univ.filter (fun y => 5 ≤ J_sum y) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        flexVote2_eq_true_iff y false hT_ne hT_lt]
      have : ¬(0 < T) := not_lt.mpr hneg.le
      simp [hneg, this]
    rw [hfilt]; exact hJ.2.2.2.2.1
  have hV2_neg_t : T < 0 →
      (Finset.univ.filter (fun y => flexVote2 y true T = true)).card = 50 := by
    intro hneg
    have hfilt : Finset.univ.filter (fun y => flexVote2 y true T = true) =
        Finset.univ.filter (fun y => 6 ≤ J_sum y) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        flexVote2_eq_true_iff y true hT_ne hT_lt]
      have : ¬(0 < T) := not_lt.mpr hneg.le
      simp [hneg, this]
    rw [hfilt]; exact hJ.2.2.2.1
  unfold flexPairProbGivenT
  rw [hfactor]
  rcases lt_or_gt_of_ne hT_ne with hneg | hpos
  · have hS : S = false := decide_eq_false (not_lt.mpr hneg.le)
    have c1f := hV1_neg_f hneg; have c1t := hV1_neg_t hneg
    have c2f := hV2_neg_f hneg; have c2t := hV2_neg_t hneg
    have d1f := hcompl _ _ c1f; have d1t := hcompl _ _ c1t
    have d2f := hcompl _ _ c2f; have d2t := hcompl _ _ c2t
    cases b1 <;> cases b2 <;>
      simp [hS, bitInd, flexBaseLaw, c1f, c1t, c2f, c2t, d1f, d1t, d2f, d2t] <;> norm_num
  · have hS : S = true := decide_eq_true hpos
    have c1f := hV1_pos_f hpos; have c1t := hV1_pos_t hpos
    have c2f := hV2_pos_f hpos; have c2t := hV2_pos_t hpos
    have d1f := hcompl _ _ c1f; have d1t := hcompl _ _ c1t
    have d2f := hcompl _ _ c2f; have d2t := hcompl _ _ c2t
    cases b1 <;> cases b2 <;>
      simp [hS, bitInd, flexBaseLaw, c1f, c1t, c2f, c2t, d1f, d1t, d2f, d2t] <;> norm_num

/-- Conditional joint distribution of the flexible pair given vertex signs `(h_i, h_{i+1})`,
obtained by averaging `flexPairProbGivenT` over `(s_i, s_{i+1}, z_i)` (`95W §5`). -/
noncomputable def flexPairProbGivenH (h1 h2 b1 b2 : Bool) : ℝ :=
  (∑ x : Bool × Bool × Bool,
      flexPairProbGivenT (cycleEdgeScore h1 h2 x.1 x.2.1 x.2.2) b1 b2) / 8

/-- **Exact Conditional Flexible-Pair Law Given `h` (`95W §5`):**
Conditional on `h`, the two halfspaces `[16(K-10-r)+T_i > 0]` and `[16(J-5-r)-T_i > 0]` have
joint `(1, 1)` probability identically `(50 / 64)²`, and exact joint law
`μ_base + (1 / 128) * h_i * h_{i+1} * (1_{10} - 1_{01})`! -/
theorem flexPairProbGivenH_exact (h1 h2 b1 b2 : Bool) :
    flexPairProbGivenH h1 h2 b1 b2 =
      flexBaseLaw b1 b2 +
        (1 / 128 : ℝ) * bitSign h1 * bitSign h2 *
          ((if b1 = true ∧ b2 = false then (1 : ℝ) else 0) -
           (if b1 = false ∧ b2 = true then (1 : ℝ) else 0)) := by
  unfold flexPairProbGivenH
  have hterm : ∀ x : Bool × Bool × Bool,
      flexPairProbGivenT (cycleEdgeScore h1 h2 x.1 x.2.1 x.2.2) b1 b2 =
        flexBaseLaw b1 b2 +
          ((8 * bitInd (decide (0 < cycleEdgeScore h1 h2 x.1 x.2.1 x.2.2)) - 5) / 128 : ℝ) *
            ((if b1 = true ∧ b2 = false then (1 : ℝ) else 0) -
             (if b1 = false ∧ b2 = true then (1 : ℝ) else 0)) := by
    intro x
    obtain ⟨hne, hlt⟩ := cycleEdgeScore_nonzero_and_lt_16 h1 h2 x.1 x.2.1 x.2.2
    exact flexPairProbGivenT_exact hne hlt b1 b2
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ]
  have hcard8 : Fintype.card (Bool × Bool × Bool) = 8 := by decide
  rw [hcard8, nsmul_eq_mul]
  have hsum_ind :
      ∑ x : Bool × Bool × Bool,
          bitInd (decide (0 < cycleEdgeScore h1 h2 x.1 x.2.1 x.2.2)) =
        ((Finset.univ.filter (fun x : Bool × Bool × Bool =>
            0 < cycleEdgeScore h1 h2 x.1 x.2.1 x.2.2)).card : ℝ) := by
    have hbit : ∀ x : Bool × Bool × Bool,
        bitInd (decide (0 < cycleEdgeScore h1 h2 x.1 x.2.1 x.2.2)) =
          if 0 < cycleEdgeScore h1 h2 x.1 x.2.1 x.2.2 then (1 : ℝ) else 0 := by
      intro x; by_cases h : 0 < cycleEdgeScore h1 h2 x.1 x.2.1 x.2.2 <;> simp [bitInd, h]
    simp_rw [hbit, Finset.sum_boole]
  have havg :
      (∑ x : Bool × Bool × Bool,
          ((8 * bitInd (decide (0 < cycleEdgeScore h1 h2 x.1 x.2.1 x.2.2)) - 5) / 128 : ℝ)) / 8 =
        (1 / 128 : ℝ) * bitSign h1 * bitSign h2 := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, hcard8, nsmul_eq_mul, hsum_ind]
    have hprob := cycle_edge_threshold_prob h1 h2
    have hcnt : ((Finset.univ.filter (fun x : Bool × Bool × Bool =>
          0 < cycleEdgeScore h1 h2 x.1 x.2.1 x.2.2)).card : ℝ) =
        5 + bitSign h1 * bitSign h2 := by linarith
    rw [hcnt]; ring
  have h8 : ((8 : ℕ) : ℝ) * flexBaseLaw b1 b2 / 8 = flexBaseLaw b1 b2 := by norm_num
  rw [add_div, h8, mul_div_right_comm, havg]

/-- The flexible-pair perturbation `(1/128) * (1_{10} - 1_{01})` has total mass `0` (so any proper
subset of edges on the hidden cycle has exact independent baseline distribution!). -/
theorem flexPairPerturbation_total_mass_zero :
    ∑ p : Bool × Bool,
      ((1 / 128 : ℝ) * ((if p.1 = true ∧ p.2 = false then (1 : ℝ) else 0) -
        (if p.1 = false ∧ p.2 = true then (1 : ℝ) else 0))) = 0 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  norm_num

/-- Multiplicity difference polynomial divisibility (`95W §5`):
whenever `j ∣ (a - b)` (with `b ≤ a`), `(X^j - 1) ∣ (X^a - X^b)` in `ℤ[X]`, so any unprobed
cycle edge assigned to modulus `j` kills the weight-histogram difference modulo `j`. -/
theorem X_pow_sub_one_dvd_X_pow_sub_X_pow {a b j : ℕ} (hba : b ≤ a) (hdvd : j ∣ (a - b)) :
    (Polynomial.X ^ j - 1 : Polynomial ℤ) ∣ (Polynomial.X ^ a - Polynomial.X ^ b) := by
  rcases hdvd with ⟨k, hk⟩
  have ha : a = b + j * k := by omega
  rw [ha, pow_add, pow_mul]
  have hfac : (Polynomial.X : Polynomial ℤ) ^ b * ((Polynomial.X ^ j) ^ k) - Polynomial.X ^ b =
      Polynomial.X ^ b * ((Polynomial.X ^ j) ^ k - 1 ^ k) := by
    rw [one_pow]; ring
  rw [hfac]
  exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow (Polynomial.X ^ j) 1 k) _

/-! ### 4C. Known-Support Recovery & Elementary Farey Root-Count `≥ n² / 8` (`95W §5`) -/

/-- Elementary telescoping inverse-squares bound (`95W §5`):
`∑_{i = 2}^n i⁻² ≤ 1 / 4 + 1 / 2 = 3 / 4` for EVERY `n : ℕ`. -/
theorem sum_inv_sq_from_two_le (n : ℕ) :
    ∑ i ∈ Finset.Icc 2 n, ((i : ℝ) ^ 2)⁻¹ ≤ 3 / 4 := by
  by_cases hn2 : n < 2
  · have hemp : Finset.Icc 2 n = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp]; norm_num
  · have hn2' : 2 ≤ n := by omega
    have hsplit : Finset.Icc 2 n = insert 2 (Finset.Icc 3 n) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : 2 ∉ Finset.Icc 3 n := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have htail : ∑ i ∈ Finset.Icc 3 n, ((i : ℝ) ^ 2)⁻¹ ≤ 1 / 2 := by
      have hterm : ∀ i ∈ Finset.Icc 3 n,
          ((i : ℝ) ^ 2)⁻¹ ≤ ((i - 1 : ℕ) : ℝ)⁻¹ - (i : ℝ)⁻¹ := by
        intro i hi
        have hi3 : 3 ≤ i := (Finset.mem_Icc.mp hi).1
        have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : 0 < i)
        have hi1_pos : (0 : ℝ) < ((i - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < i - 1)
        have hcast : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one]
        rw [hcast, inv_sub_inv (by linarith) hi_pos.ne']
        have hsub : (i : ℝ) - ((i : ℝ) - 1) = 1 := by ring
        rw [hsub, one_div, inv_le_inv₀ (sq_pos_of_pos hi_pos) (mul_pos (by linarith) hi_pos)]
        nlinarith
      have htele : ∀ m : ℕ, 2 ≤ m →
          ∑ i ∈ Finset.Icc 3 m, (((i - 1 : ℕ) : ℝ)⁻¹ - (i : ℝ)⁻¹) = (1 / 2 : ℝ) - (m : ℝ)⁻¹ := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ih =>
          by_cases hm2 : m = 1
          · subst hm2; simp
          · have hm2' : 2 ≤ m := by omega
            have hIcc : Finset.Icc 3 (m + 1) = insert (m + 1) (Finset.Icc 3 m) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hnot' : m + 1 ∉ Finset.Icc 3 m := by simp
            rw [hIcc, Finset.sum_insert hnot', ih hm2']
            simp only [Nat.add_sub_cancel]
            ring
      calc
        ∑ i ∈ Finset.Icc 3 n, ((i : ℝ) ^ 2)⁻¹
          ≤ ∑ i ∈ Finset.Icc 3 n, (((i - 1 : ℕ) : ℝ)⁻¹ - (i : ℝ)⁻¹) :=
            Finset.sum_le_sum hterm
        _ = (1 / 2 : ℝ) - (n : ℝ)⁻¹ := htele n hn2'
        _ ≤ 1 / 2 := by
            have : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
            linarith
    norm_num at htail ⊢
    linarith

/-- **Elementary Farey Root-Count Lower Bound (`95W §5`):**
For EVERY `n ≥ 1`, `n² / 8 ≤ |fareyPairs n|` (via `noncoprime ≤ n² ∑_{i ≥ 2} i⁻² ≤ (3/4) n²`). -/
theorem fareyPairs_card_ge_sq_div_eight (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) ^ 2 / 8 ≤ ((fareyPairs n).card : ℝ) := by
  set noncop := ((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter (fun p => ¬Nat.Coprime p.1 p.2)
  have hsub : noncop ⊆ (Finset.Icc 2 n).biUnion (fun q =>
      ((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter (fun p => q ∣ p.1 ∧ q ∣ p.2)) := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hgcd_ne1 : Nat.gcd p.1 p.2 ≠ 1 := hp'.2
    have hp1_pos : 1 ≤ p.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hp'.1).1).1
    have hp1_le : p.1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_product.mp hp'.1).1).2
    have hgcd_pos : 0 < Nat.gcd p.1 p.2 := Nat.gcd_pos_of_pos_left p.2 (by omega)
    have hgcd_ge2 : 2 ≤ Nat.gcd p.1 p.2 := by omega
    have hgcd_le : Nat.gcd p.1 p.2 ≤ n := (Nat.gcd_le_left p.2 (by omega)).trans hp1_le
    rw [Finset.mem_biUnion]
    exact ⟨Nat.gcd p.1 p.2, Finset.mem_Icc.mpr ⟨hgcd_ge2, hgcd_le⟩,
      Finset.mem_filter.mpr ⟨hp'.1, Nat.gcd_dvd_left p.1 p.2, Nat.gcd_dvd_right p.1 p.2⟩⟩
  have hnoncop_le : (noncop.card : ℝ) ≤ (3 / 4 : ℝ) * (n : ℝ) ^ 2 := by
    have h1 : noncop.card ≤ ∑ q ∈ Finset.Icc 2 n,
        (((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter (fun p => q ∣ p.1 ∧ q ∣ p.2)).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h2 : (noncop.card : ℝ) ≤ ∑ q ∈ Finset.Icc 2 n, ((n / q : ℕ) : ℝ) ^ 2 := by
      have hnat : noncop.card ≤ ∑ q ∈ Finset.Icc 2 n, (n / q) ^ 2 :=
        h1.trans (Finset.sum_le_sum fun q hq =>
          card_divisible_pairs_le n q (by have := (Finset.mem_Icc.mp hq).1; omega))
      exact_mod_cast hnat
    have h3 : ∑ q ∈ Finset.Icc 2 n, ((n / q : ℕ) : ℝ) ^ 2 ≤
        (n : ℝ) ^ 2 * ∑ q ∈ Finset.Icc 2 n, ((q : ℝ) ^ 2)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q hq => ?_
      have hq_pos : (0 : ℝ) < (q : ℝ) := by
        have := (Finset.mem_Icc.mp hq).1; exact_mod_cast (by omega : 0 < q)
      have hdiv : ((n / q : ℕ) : ℝ) ≤ (n : ℝ) / (q : ℝ) := by
        rw [le_div_iff₀ hq_pos]
        exact_mod_cast Nat.div_mul_le_self n q
      calc
        ((n / q : ℕ) : ℝ) ^ 2 ≤ ((n : ℝ) / (q : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hdiv 2
        _ = (n : ℝ) ^ 2 * ((q : ℝ) ^ 2)⁻¹ := by rw [div_pow, div_eq_mul_inv]
    calc
      (noncop.card : ℝ) ≤ (n : ℝ) ^ 2 * ∑ q ∈ Finset.Icc 2 n, ((q : ℝ) ^ 2)⁻¹ := h2.trans h3
      _ ≤ (n : ℝ) ^ 2 * (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_from_two_le n) (sq_nonneg _)
      _ = (3 / 4 : ℝ) * (n : ℝ) ^ 2 := by ring
  have hpart : (coprimePairs n).card + noncop.card = n ^ 2 := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n))
      (p := fun p : ℕ × ℕ => Nat.Coprime p.1 p.2)
    simpa [coprimePairs, noncop, sq] using h
  have hpartR : ((coprimePairs n).card : ℝ) + (noncop.card : ℝ) = (n : ℝ) ^ 2 := by
    exact_mod_cast hpart
  have hfarey := two_mul_fareyPairs_card n hn
  have hfareyR : 2 * ((fareyPairs n).card : ℝ) = ((coprimePairs n).card : ℝ) + 1 := by
    exact_mod_cast hfarey
  linarith

/-- Every Farey root `fareyRoot (a, b)` satisfies `(fareyRoot (a, b)) ^ b = 1`. -/
theorem fareyRoot_pow_eq_one {a b : ℕ} (hb : 1 ≤ b) :
    (fareyRoot (a, b)) ^ b = 1 := by
  unfold fareyRoot
  rw [← Complex.exp_nat_mul]
  have hbC : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : (b : ℂ) * (2 * ↑Real.pi * Complex.I * (a : ℂ) / (b : ℂ)) =
      (a : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    field_simp [hbC]
  rw [harg]
  exact Complex.exp_nat_mul_two_pi_mul_I a

/-- **Known-Support Shifted Weight-Polynomial Uniqueness Theorem (`95W §5`):**
For ANY `n ≥ 1`, if two polynomials `P, Q : Polynomial ℂ` have degree strictly below `n² / 8`
(in particular span `< n² / 10`) and agree modulo `X^j - 1` for EVERY `1 ≤ j ≤ n`
(i.e. identical weight residue histograms mod every `j ≤ n`), then `P = Q`! -/
theorem known_support_poly_unique_from_residues {n : ℕ} (hn : 1 ≤ n)
    (P Q : Polynomial ℂ)
    (hP_deg : (P.natDegree : ℝ) < (n : ℝ) ^ 2 / 8)
    (hQ_deg : (Q.natDegree : ℝ) < (n : ℝ) ^ 2 / 8)
    (hres : ∀ j ∈ Finset.Icc 1 n, (Polynomial.X ^ j - 1 : Polynomial ℂ) ∣ (P - Q)) :
    P = Q := by
  by_contra hne
  have hsub_ne : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hdeg_lt : ((P - Q).natDegree : ℝ) < (n : ℝ) ^ 2 / 8 := by
    have h1 : (P - Q).natDegree ≤ max P.natDegree Q.natDegree := Polynomial.natDegree_sub_le P Q
    have h2 : ((P - Q).natDegree : ℝ) ≤ max (P.natDegree : ℝ) (Q.natDegree : ℝ) := by
      exact_mod_cast h1
    exact h2.trans_lt (max_lt hP_deg hQ_deg)
  -- Every Farey root is a root of P - Q
  have hroot : ∀ p ∈ fareyPairs n, (P - Q).eval (fareyRoot p) = 0 := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hb_mem : p.2 ∈ Finset.Icc 1 n := (Finset.mem_product.mp hp'.1).2
    have hb1 : 1 ≤ p.2 := (Finset.mem_Icc.mp hb_mem).1
    obtain ⟨R, hR⟩ := hres p.2 hb_mem
    rw [hR, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, fareyRoot_pow_eq_one hb1, sub_self, zero_mul]
  have hsub_roots : (fareyPairs n).image fareyRoot ⊆ (P - Q).roots.toFinset := by
    intro z hz
    rw [Finset.mem_image] at hz
    rcases hz with ⟨p, hp, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne]
    exact hroot p hp
  have hcard_roots : (fareyPairs n).card ≤ (P - Q).natDegree := by
    calc
      (fareyPairs n).card = ((fareyPairs n).image fareyRoot).card :=
          (Finset.card_image_of_injOn (fareyRoot_injOn n)).symm
      _ ≤ (P - Q).roots.toFinset.card := Finset.card_le_card hsub_roots
      _ ≤ (P - Q).roots.card := Multiset.toFinset_card_le _
      _ ≤ (P - Q).natDegree := Polynomial.card_roots' (P - Q)
  have hcard_real : ((fareyPairs n).card : ℝ) ≤ ((P - Q).natDegree : ℝ) := by
    exact_mod_cast hcard_roots
  have hfarey := fareyPairs_card_ge_sq_div_eight n hn
  linarith

/-- Corollary at the manuscript's exact span `< n² / 10` threshold (`95W §5`). -/
theorem known_support_poly_unique_span_tenth {n : ℕ} (hn : 1 ≤ n)
    (P Q : Polynomial ℂ)
    (hP_deg : (P.natDegree : ℝ) < (n : ℝ) ^ 2 / 10)
    (hQ_deg : (Q.natDegree : ℝ) < (n : ℝ) ^ 2 / 10)
    (hres : ∀ j ∈ Finset.Icc 1 n, (Polynomial.X ^ j - 1 : Polynomial ℂ) ∣ (P - Q)) :
    P = Q := by
  have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    positivity
  exact known_support_poly_unique_from_residues hn P Q (by linarith) (by linarith) hres

/-- **Known-Support Sampling Separation Probability Bound (`95W §5`):**
Sampling `s ≥ 100 M / n` positions with replacement gives collision probability
`(1 - n² / (10 M))^s ≤ exp(-10 n)` for any pair at distance `≥ n² / 10`, and unioning over
`(2^{2n})² = 2^{4n}` pairs gives `2^{4n} * exp(-10 n) < 1` for every `n ≥ 1`. -/
theorem known_support_sampling_separation_bound {n s : ℕ} {M : ℝ}
    (hn : 1 ≤ n) (hM : (n : ℝ) ^ 2 / 10 ≤ M)
    (hs : 100 * M / (n : ℝ) ≤ (s : ℝ)) :
    (1 - (n : ℝ) ^ 2 / (10 * M)) ^ s ≤ Real.exp (-10 * (n : ℝ)) ∧
      (2 : ℝ) ^ (4 * n) * Real.exp (-10 * (n : ℝ)) < 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hM
  have hfrac_le1 : (n : ℝ) ^ 2 / (10 * M) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hbase_nn : 0 ≤ 1 - (n : ℝ) ^ 2 / (10 * M) := by linarith
  have h1 : (1 - (n : ℝ) ^ 2 / (10 * M)) ^ s ≤ Real.exp (-10 * (n : ℝ)) := by
    have hexp1 : 1 - (n : ℝ) ^ 2 / (10 * M) ≤ Real.exp (-((n : ℝ) ^ 2 / (10 * M))) := by
      have := Real.add_one_le_exp (-((n : ℝ) ^ 2 / (10 * M)))
      linarith
    calc
      (1 - (n : ℝ) ^ 2 / (10 * M)) ^ s
        ≤ (Real.exp (-((n : ℝ) ^ 2 / (10 * M)))) ^ s := pow_le_pow_left₀ hbase_nn hexp1 s
      _ = Real.exp ((s : ℝ) * (-((n : ℝ) ^ 2 / (10 * M)))) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (-10 * (n : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have hprod : 10 * (n : ℝ) ≤ (s : ℝ) * ((n : ℝ) ^ 2 / (10 * M)) := by
            have hmul := mul_le_mul_of_nonneg_right hs (show (0 : ℝ) ≤ (n : ℝ) ^ 2 / (10 * M) by positivity)
            have hsimp : (100 * M / (n : ℝ)) * ((n : ℝ) ^ 2 / (10 * M)) = 10 * (n : ℝ) := by
              field_simp [hn_pos.ne', hM_pos.ne']; ring
            linarith
          linarith
  have h2 : (2 : ℝ) ^ (4 * n) * Real.exp (-10 * (n : ℝ)) < 1 := by
    have hlog2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hpow : (2 : ℝ) ^ (4 * n) = Real.exp ((4 * (n : ℝ)) * Real.log 2) := by
      rw [show (4 * (n : ℝ)) * Real.log 2 = ((4 * n : ℕ) : ℝ) * Real.log 2 by push_cast; ring,
        Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [hpow, ← Real.exp_add]
    have hneg : 4 * (n : ℝ) * Real.log 2 + -10 * (n : ℝ) < 0 := by nlinarith
    exact Real.exp_lt_one_iff.mpr hneg
  exact ⟨h1, h2⟩

/-! ### 4D. Multiscale Lexicographic Normals, Vandermonde Invertibility & Common Rank `≥ n / 2` (`95W §6`) -/

/-- The `n × n` multiscale lexicographic normal matrix (`95W §6`):
`W_{i, j} = (3 * (i + 1))^{n - 1 - j}` (`i, j ∈ Fin n`). -/
def lexMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ((3 * (i.1 + 1) : ℕ) : ℝ) ^ (n - 1 - j.1)

/-- **Strict Lexicographic Positional Dominance (`95W §6`):**
In every row `i` of `lexMatrix n`, every positional weight `(3(i+1))^{n-1-j}` STRICTLY EXCEEDS
the sum of all later positional weights `∑_{j' > j} (3(i+1))^{n-1-j'}`! -/
theorem lexMatrix_strict_dominance (n : ℕ) (i j : Fin n) :
    ∑ j' ∈ Finset.univ.filter (fun j' : Fin n => j.1 < j'.1), lexMatrix n i j' <
      lexMatrix n i j := by
  set B : ℝ := ((3 * (i.1 + 1) : ℕ) : ℝ)
  have hB3 : 3 ≤ B := by
    dsimp only [B]
    have : 3 ≤ 3 * (i.1 + 1) := by omega
    exact_mod_cast this
  set m : ℕ := n - 1 - j.1
  have hbij :
      ∑ j' ∈ Finset.univ.filter (fun j' : Fin n => j.1 < j'.1), lexMatrix n i j' =
        ∑ k ∈ Finset.range m, B ^ k := by
    refine Finset.sum_bij (fun j' _ => n - 1 - j'.1) ?_ ?_ ?_ ?_
    · intro j' hj'
      have hgt := (Finset.mem_filter.mp hj').2
      exact Finset.mem_range.mpr (by dsimp only [m]; omega)
    · intro j₁ hj₁ j₂ hj₂ heq
      exact Fin.ext (by omega)
    · intro k hk
      have hk_lt : k < m := Finset.mem_range.mp hk
      refine ⟨⟨n - 1 - k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          dsimp only [m] at hk_lt ⊢; omega⟩, ?_⟩
      dsimp only; omega
    · intro j' _; rfl
  rw [hbij]
  change ∑ k ∈ Finset.range m, B ^ k < B ^ m
  have hgeom : (B - 1) * ∑ k ∈ Finset.range m, B ^ k = B ^ m - 1 := by
    have := geom_sum_mul B m
    linarith
  have hB1 : 1 < B - 1 := by linarith
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range m, B ^ k := Finset.sum_nonneg fun k _ => by positivity
  nlinarith

/-- **Row-Scaled Vandermonde Invertibility via Univariate Root Counting (`95W §6`):**
For any `m : ℕ`, injective nodes `x : Fin m → ℝ`, and nonzero row factors `r : Fin m → ℝ`,
the `m × m` matrix `M_{i, k} = r_i * x_i^{m - 1 - k}` has trivial kernel, linearly independent
rows, and `M.det ≠ 0`! -/
theorem rowScaled_vandermonde_det_ne_zero {m : ℕ}
    (x r : Fin m → ℝ) (hx : Function.Injective x) (hr : ∀ i, r i ≠ 0) :
    let M : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i k => r i * (x i) ^ (m - 1 - k.1)
    M.det ≠ 0 ∧ LinearIndependent ℝ (fun i : Fin m => M i) := by
  intro M
  -- Step 1: Show M.mulVecLin is injective by univariate polynomial root counting
  have hinj : Function.Injective M.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    let P : Polynomial ℝ := ∑ k : Fin m, Polynomial.C (c k) * Polynomial.X ^ (m - 1 - k.1)
    have hP_eval : ∀ i : Fin m, P.eval (x i) = 0 := by
      intro i
      have hi := congrFun hc i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M, Matrix.of_apply,
        Pi.zero_apply] at hi
      have hfac : r i * P.eval (x i) = 0 := by
        dsimp only [P]
        have heval_sum :
            (∑ k : Fin m, Polynomial.C (c k) * (Polynomial.X : Polynomial ℝ) ^ (m - 1 - k.1)).eval (x i) =
              ∑ k : Fin m, (Polynomial.C (c k) * (Polynomial.X : Polynomial ℝ) ^ (m - 1 - k.1)).eval (x i) :=
          map_sum (Polynomial.evalRingHom (x i)) _ _
        rw [heval_sum, Finset.mul_sum]
        calc
          ∑ k : Fin m, r i * (Polynomial.C (c k) * Polynomial.X ^ (m - 1 - k.1)).eval (x i)
            = ∑ k : Fin m, r i * x i ^ (m - 1 - k.1) * c k := by
                refine Finset.sum_congr rfl fun k _ => ?_
                simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
                ring
          _ = 0 := hi
      exact (mul_eq_zero.mp hfac).resolve_left (hr i)
    have hP_zero : P = 0 := by
      by_contra hne
      have hdeg_lt : P.natDegree < m := by
        have hm_pos : 0 < m := by
          by_contra hm0
          have : m = 0 := by omega
          subst this
          exact hne (by simp [P])
        have hle : P.natDegree ≤ m - 1 := by
          dsimp only [P]
          refine (Polynomial.natDegree_sum_le _ _).trans ?_
          rw [Finset.fold_max_le]
          refine ⟨Nat.zero_le _, fun k _ => ?_⟩
          calc
            (Polynomial.C (c k) * (Polynomial.X : Polynomial ℝ) ^ (m - 1 - k.1)).natDegree
              ≤ (Polynomial.C (c k)).natDegree +
                  ((Polynomial.X : Polynomial ℝ) ^ (m - 1 - k.1)).natDegree :=
                Polynomial.natDegree_mul_le
            _ ≤ 0 + (m - 1 - k.1) := by
                gcongr
                · simp
                · exact Polynomial.natDegree_X_pow_le _
            _ ≤ m - 1 := by omega
        omega
      have hsub : Finset.univ.image x ⊆ P.roots.toFinset := by
        intro z hz
        rw [Finset.mem_image] at hz
        rcases hz with ⟨i, _, rfl⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
        exact hP_eval i
      have hle_roots : m ≤ P.natDegree := by
        calc
          m = (Finset.univ.image x).card := by
              rw [Finset.card_image_of_injective _ hx, Finset.card_univ, Fintype.card_fin]
          _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
          _ ≤ P.roots.card := Multiset.toFinset_card_le _
          _ ≤ P.natDegree := Polynomial.card_roots' P
      omega
    -- Extract each c k from coeff (m - 1 - k.1) of P = 0
    funext k
    have hcoeff : P.coeff (m - 1 - k.1) = c k := by
      dsimp only [P]
      have hsum_c :
          (∑ l : Fin m, Polynomial.C (c l) * (Polynomial.X : Polynomial ℝ) ^ (m - 1 - l.1)).coeff (m - 1 - k.1) =
            ∑ l : Fin m, (Polynomial.C (c l) * (Polynomial.X : Polynomial ℝ) ^ (m - 1 - l.1)).coeff (m - 1 - k.1) :=
        map_sum (Polynomial.lcoeff ℝ (m - 1 - k.1)) _ _
      rw [hsum_c, Finset.sum_eq_single k]
      · simp
      · intro l _ hlk
        have hne_exp : m - 1 - l.1 ≠ m - 1 - k.1 := by
          intro h; apply hlk; exact Fin.ext (by omega)
        simp [hne_exp.symm]
      · simp
    exact hcoeff.symm.trans (by rw [hP_zero]; rfl)
  -- Step 2: Injectivity of M.mulVecLin on finite-dimensional Fin m → ℝ implies M.det ≠ 0
  have hdet_ne : M.det ≠ 0 := by
    intro hdet0
    obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    exact hv_ne (hinj (by simpa using hv_zero))
  -- Step 3: M.det ≠ 0 implies rows of M are linearly independent
  have hrows_li : LinearIndependent ℝ (fun i : Fin m => M i) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hmul : Mᵀ.mulVec g = 0 := by
      ext k
      have hk := congrFun hg k
      simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hk
    have hdetT : Mᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
    have hinv : Mᵀ⁻¹ * Mᵀ = 1 := Matrix.nonsing_inv_mul Mᵀ (isUnit_iff_ne_zero.mpr hdetT)
    have hg0 : g = 0 := by
      calc
        g = (1 : Matrix (Fin m) (Fin m) ℝ).mulVec g := (Matrix.one_mulVec g).symm
        _ = (Mᵀ⁻¹ * Mᵀ).mulVec g := by rw [hinv]
        _ = Mᵀ⁻¹.mulVec (Mᵀ.mulVec g) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hmul, Matrix.mulVec_zero]
    intro i; exact congrFun hg0 i
  exact ⟨hdet_ne, hrows_li⟩

/-- **Half-Side Square Minors of `lexMatrix (2 m)` Are ALWAYS Invertible (`95W §6`):**
For ANY `m` distinct rows `row : Fin m → Fin (2 m)`, BOTH the left-half `m × m` minor
(factoring out `(3(i+1))^m`) AND the right-half `m × m` minor have nonzero determinant and
linearly independent rows! -/
theorem lexMatrix_half_minors_invertible {m : ℕ}
    (row : Fin m → Fin (2 * m)) (hrow : Function.Injective row) :
    let ML : Matrix (Fin m) (Fin m) ℝ :=
      Matrix.of fun i k => lexMatrix (2 * m) (row i) ⟨k.1, by omega⟩
    let MR : Matrix (Fin m) (Fin m) ℝ :=
      Matrix.of fun i k => lexMatrix (2 * m) (row i) ⟨m + k.1, by omega⟩
    (ML.det ≠ 0 ∧ LinearIndependent ℝ (fun i : Fin m => ML i)) ∧
    (MR.det ≠ 0 ∧ LinearIndependent ℝ (fun i : Fin m => MR i)) := by
  intro ML MR
  let x : Fin m → ℝ := fun i => ((3 * ((row i).1 + 1) : ℕ) : ℝ)
  have hx : Function.Injective x := by
    intro i₁ i₂ h
    dsimp only [x] at h
    have hnat : 3 * ((row i₁).1 + 1) = 3 * ((row i₂).1 + 1) := by exact_mod_cast h
    exact hrow (Fin.ext (by omega))
  have hx_nz : ∀ i : Fin m, x i ≠ 0 := by
    intro i; dsimp only [x]; positivity
  -- Left half: (3(row i + 1))^{2m - 1 - k} = (x i)^m * (x i)^{m - 1 - k}
  have hML : ML = Matrix.of (fun i k => (x i ^ m) * (x i) ^ (m - 1 - k.1)) := by
    ext i k
    simp only [ML, lexMatrix, Matrix.of_apply, x]
    rw [← pow_add]
    congr 1; omega
  -- Right half: (3(row i + 1))^{2m - 1 - (m + k)} = 1 * (x i)^{m - 1 - k}
  have hMR : MR = Matrix.of (fun i k => (1 : ℝ) * (x i) ^ (m - 1 - k.1)) := by
    ext i k
    simp only [MR, lexMatrix, Matrix.of_apply, x, one_mul]
    congr 1; omega
  constructor
  · rw [hML]
    exact rowScaled_vandermonde_det_ne_zero x (fun i => x i ^ m) hx (fun i => pow_ne_zero m (hx_nz i))
  · rw [hMR]
    exact rowScaled_vandermonde_det_ne_zero x (fun _ => 1) hx (fun _ => one_ne_zero)

/-- **Forced Common Rank `≥ n / 2` Theorem for Multiscale Lexicographic Normals (`95W §6`):**
For even `n = 2 m`, consider ANY `94W §5`-style decomposition of the `2 m` rows of
`lexMatrix (2 m)` across the balanced split `[0, m) ⊔ [m, 2 m)`:
`lexMatrix (2 m) i = C i + E i`, where every `C i` lies in a common subspace
`U ≤ (Fin (2 m) → ℝ)` and every residual `E i` is supported on EITHER the left half
(`∀ j ≥ m, E i j = 0`) OR the right half (`∀ j < m, E i j = 0`).
Then NECESSARILY `m ≤ Module.finrank ℝ U` (common rank `≥ n / 2`)! -/
theorem lexMatrix_common_rank_ge_half {m : ℕ}
    (U : Submodule ℝ (Fin (2 * m) → ℝ))
    (C E : Fin (2 * m) → (Fin (2 * m) → ℝ))
    (hdecomp : ∀ i, lexMatrix (2 * m) i = C i + E i)
    (hC_mem : ∀ i, C i ∈ U)
    (hE_side : ∀ i, (∀ j : Fin (2 * m), m ≤ j.1 → E i j = 0) ∨
                    (∀ j : Fin (2 * m), j.1 < m → E i j = 0)) :
    m ≤ Module.finrank ℝ U := by
  classical
  set SLeft : Finset (Fin (2 * m)) :=
    Finset.univ.filter (fun i => ∀ j : Fin (2 * m), m ≤ j.1 → E i j = 0)
  set SRight : Finset (Fin (2 * m)) :=
    Finset.univ.filter (fun i => ∀ j : Fin (2 * m), j.1 < m → E i j = 0)
  have hcover : (Finset.univ : Finset (Fin (2 * m))) ⊆ SLeft ∪ SRight := by
    intro i _
    rw [Finset.mem_union]
    rcases hE_side i with hL | hR
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hL⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hR⟩)
  have hsum_ge : 2 * m ≤ SLeft.card + SRight.card := by
    calc
      2 * m = (Finset.univ : Finset (Fin (2 * m))).card := by simp
      _ ≤ (SLeft ∪ SRight).card := Finset.card_le_card hcover
      _ ≤ SLeft.card + SRight.card := Finset.card_union_le SLeft SRight
  -- Helper: given m distinct rows whose residuals vanish on a half-projection π, finrank U ≥ m
  have hrank_of_proj :
      ∀ (π : (Fin (2 * m) → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (row : Fin m → Fin (2 * m)),
        LinearIndependent ℝ (fun i : Fin m => π (lexMatrix (2 * m) (row i))) →
        (∀ i : Fin m, π (E (row i)) = 0) →
        m ≤ Module.finrank ℝ U := by
    intro π row hli hE0
    have hli_C : LinearIndependent ℝ (fun i : Fin m => (⟨C (row i), hC_mem (row i)⟩ : U)) := by
      have hcomp : (fun i : Fin m => π (lexMatrix (2 * m) (row i))) =
          (π.comp U.subtype) ∘ (fun i : Fin m => (⟨C (row i), hC_mem (row i)⟩ : U)) := by
        funext i
        simp only [Function.comp_apply, LinearMap.comp_apply, Submodule.coe_subtype,
          hdecomp (row i), map_add, hE0 i, add_zero]
      rw [hcomp] at hli
      exact LinearIndependent.of_comp (π.comp U.subtype) hli
    have hle := LinearIndependent.fintype_card_le_finrank hli_C
    simpa [Fintype.card_fin] using hle
  -- Pigeonhole: either SLeft.card ≥ m (project to right half) or SRight.card ≥ m (project to left half)
  by_cases hSL : m ≤ SLeft.card
  · -- Pick m distinct rows in SLeft via orderEmbOfFin / equivFin
    let eS := SLeft.equivFin
    let row : Fin m → Fin (2 * m) := fun i => (eS.symm ⟨i.1, lt_of_lt_of_le i.2 hSL⟩).1
    have hrow_inj : Function.Injective row := by
      intro i₁ i₂ h
      have hsub : eS.symm ⟨i₁.1, lt_of_lt_of_le i₁.2 hSL⟩ =
          eS.symm ⟨i₂.1, lt_of_lt_of_le i₂.2 hSL⟩ := Subtype.ext h
      have hfin := eS.symm.injective hsub
      exact Fin.ext (by simpa using congrArg Fin.val hfin)
    let πR : (Fin (2 * m) → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
      { toFun := fun v k => v ⟨m + k.1, by omega⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hliR : LinearIndependent ℝ (fun i : Fin m => πR (lexMatrix (2 * m) (row i))) :=
      (lexMatrix_half_minors_invertible row hrow_inj).2.2
    have hER : ∀ i : Fin m, πR (E (row i)) = 0 := by
      intro i
      ext k
      have hmem : row i ∈ SLeft := (eS.symm ⟨i.1, lt_of_lt_of_le i.2 hSL⟩).2
      exact (Finset.mem_filter.mp hmem).2 ⟨m + k.1, by omega⟩ (by dsimp only; omega)
    exact hrank_of_proj πR row hliR hER
  · have hSR : m ≤ SRight.card := by omega
    let eS := SRight.equivFin
    let row : Fin m → Fin (2 * m) := fun i => (eS.symm ⟨i.1, lt_of_lt_of_le i.2 hSR⟩).1
    have hrow_inj : Function.Injective row := by
      intro i₁ i₂ h
      have hsub : eS.symm ⟨i₁.1, lt_of_lt_of_le i₁.2 hSR⟩ =
          eS.symm ⟨i₂.1, lt_of_lt_of_le i₂.2 hSR⟩ := Subtype.ext h
      have hfin := eS.symm.injective hsub
      exact Fin.ext (by simpa using congrArg Fin.val hfin)
    let πL : (Fin (2 * m) → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
      { toFun := fun v k => v ⟨k.1, by omega⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hliL : LinearIndependent ℝ (fun i : Fin m => πL (lexMatrix (2 * m) (row i))) :=
      (lexMatrix_half_minors_invertible row hrow_inj).1.2
    have hEL : ∀ i : Fin m, πL (E (row i)) = 0 := by
      intro i
      ext k
      have hmem : row i ∈ SRight := (eS.symm ⟨i.1, lt_of_lt_of_le i.2 hSR⟩).2
      exact (Finset.mem_filter.mp hmem).2 ⟨k.1, by omega⟩ k.2
    exact hrank_of_proj πL row hliL hEL

end Part4_HiddenCyclesRecoveryAndMultiscaleDP

end CampWishlist.Seam95W

