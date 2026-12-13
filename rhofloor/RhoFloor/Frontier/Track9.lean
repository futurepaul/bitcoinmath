module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic

/-!
# Track 9 Frontier Formalization: Two Layers of Decoys, Two-Crown Contact-Tilt Barriers,
  Vertical-Pole Unshieldability, and Paul's False-Summit Polar-Cone Ridge Climber

This self-contained module (importing only Mathlib4, zero imports of `Track4.lean`) certifies
both Missions of Track 9 strictly within `[propext, Classical.choice, Quot.sound]`, with zero
`sorry`, zero custom axioms, zero `native_decide`, and zero warnings.
-/

@[expose] public section

namespace RhoFloor.Frontier.Track9

open scoped BigOperators Matrix

/-! ## Helper: Real Dot Product & Square-Root Bracketing -/

/-- Standard Euclidean dot product on `ι → ℝ`. -/
def dotR {ι : Type*} [Fintype ι] (u v : ι → ℝ) : ℝ :=
  ∑ i : ι, u i * v i

theorem dotR_comm {ι : Type*} [Fintype ι] (u v : ι → ℝ) : dotR u v = dotR v u := by
  dsimp [dotR]; refine Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem dotR_self_nonneg {ι : Type*} [Fintype ι] (u : ι → ℝ) : 0 ≤ dotR u u :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem dotR_self_eq_sum_sq {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    dotR u u = ∑ i : ι, u i ^ 2 := by
  dsimp [dotR]; refine Finset.sum_congr rfl fun i _ => (sq (u i)).symm

theorem dotR_add_left {ι : Type*} [Fintype ι] (u v w : ι → ℝ) :
    dotR (u + v) w = dotR u w + dotR v w := by
  dsimp [dotR]; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by simp [add_mul]

theorem dotR_add_right {ι : Type*} [Fintype ι] (u v w : ι → ℝ) :
    dotR u (v + w) = dotR u v + dotR u w := by
  rw [dotR_comm, dotR_add_left, dotR_comm v u, dotR_comm w u]

theorem dotR_sub_left {ι : Type*} [Fintype ι] (u v w : ι → ℝ) :
    dotR (u - v) w = dotR u w - dotR v w := by
  dsimp [dotR]; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => by simp [sub_mul]

theorem dotR_sub_right {ι : Type*} [Fintype ι] (u v w : ι → ℝ) :
    dotR u (v - w) = dotR u v - dotR u w := by
  rw [dotR_comm, dotR_sub_left, dotR_comm v u, dotR_comm w u]

theorem dotR_smul_left {ι : Type*} [Fintype ι] (c : ℝ) (u v : ι → ℝ) :
    dotR (c • u) v = c * dotR u v := by
  dsimp [dotR]; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by simp [mul_assoc]

theorem dotR_smul_right {ι : Type*} [Fintype ι] (c : ℝ) (u v : ι → ℝ) :
    dotR u (c • v) = c * dotR u v := by
  rw [dotR_comm, dotR_smul_left, dotR_comm]

theorem dotR_neg_left {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    dotR (-u) v = -dotR u v := by
  dsimp [dotR]; rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => by simp

theorem dotR_neg_right {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    dotR u (-v) = -dotR u v := by
  rw [dotR_comm, dotR_neg_left, dotR_comm]

theorem dotR_zero_left {ι : Type*} [Fintype ι] (v : ι → ℝ) : dotR 0 v = 0 := by
  simp [dotR]

theorem dotR_zero_right {ι : Type*} [Fintype ι] (u : ι → ℝ) : dotR u 0 = 0 := by
  simp [dotR]

theorem dotR_eq_zero_of_self_zero {ι : Type*} [Fintype ι] {u : ι → ℝ} (h : dotR u u = 0) :
    u = 0 := by
  rw [dotR_self_eq_sum_sq] at h
  ext i
  have hi : u i ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (u j))).1 h i (Finset.mem_univ i)
  exact sq_eq_zero_iff.1 hi

theorem cauchy_schwarz_dotR {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    (dotR u v) ^ 2 ≤ dotR u u * dotR v v := by
  rw [dotR, dotR_self_eq_sum_sq, dotR_self_eq_sum_sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v

/-- Elementary square-root bracket helper: `a² < x < b²` (`a, b ≥ 0`) implies `a < √x < b`. -/
theorem sqrt_bracket {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hlo : a ^ 2 < x) (hhi : x < b ^ 2) :
    a < Real.sqrt x ∧ Real.sqrt x < b := by
  constructor
  · exact (Real.lt_sqrt ha).2 hlo
  · exact (Real.sqrt_lt' (by nlinarith only [ha, hb, hlo, hhi])).2 hhi

/-! ## Section 0. Exact John / Kiefer–Wolfowitz MVEE Optimality (Weighted General & Basis Forms) -/

/-- **General Weighted John / Kiefer–Wolfowitz MVEE Optimality Theorem:**
Let `{s_k}_{k ∈ κ}` be any finite family of vectors in `ℝ^ι` (`|ι| ≥ 1`) with nonnegative weights
`u : κ → ℝ` summing to `1` (`∑ k, u k = 1`), such that `M := ∑ k, u k • (s_k s_kᵀ)` is
symmetric positive-definite (`M.PosDef`). Set `H₀ := (1 / |ι|) • M⁻¹`. Then:
1. `H₀.det = (|ι| ^ |ι| * M.det)⁻¹`.
2. **Minimum-Volume Optimality:** For EVERY symmetric positive-definite matrix `A` enclosing all
   positively weighted vectors (`∀ k, 0 < u k → s_k ⬝ᵥ (A *ᵥ s_k) ≤ 1`), we have `A.det ≤ H₀.det`!
   Thus whenever `∀ k, s_k ⬝ᵥ (H₀ *ᵥ s_k) ≤ 1`, `H₀` is an EXACT global Origin-MVEE! -/
theorem mvee_weighted_exact_optimality {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] (s : κ → (ι → ℝ)) (u : κ → ℝ)
    (hu_nn : ∀ k, 0 ≤ u k) (hu_sum : ∑ k : κ, u k = 1)
    (M : Matrix ι ι ℝ)
    (hM_eq : ∀ i j : ι, M i j = ∑ k : κ, u k * (s k i * s k j))
    (hM_pos : M.PosDef) :
    let d : ℝ := (Fintype.card ι : ℝ)
    let H0 : Matrix ι ι ℝ := (1 / d) • M⁻¹
    H0.det = (d ^ Fintype.card ι * M.det)⁻¹ ∧
    ∀ A : Matrix ι ι ℝ, A.PosDef →
      (∀ k : κ, 0 < u k → s k ⬝ᵥ (A *ᵥ s k) ≤ 1) →
      A.det ≤ H0.det := by
  intro d H0
  have hd_pos : 0 < d := Nat.cast_pos.2 Fintype.card_pos
  have hM_det_pos : 0 < M.det := hM_pos.det_pos
  have hH0_det : H0.det = (d ^ Fintype.card ι * M.det)⁻¹ := by
    dsimp [H0]
    rw [Matrix.det_smul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', one_div, inv_pow, mul_inv]
  refine ⟨hH0_det, ?_⟩
  intro A hA hEnc
  let hMh := hM_pos.isHermitian
  let U : Matrix ι ι ℝ := (hMh.eigenvectorUnitary : Matrix ι ι ℝ)
  let lam : ι → ℝ := hMh.eigenvalues
  have hlam_pos : ∀ i, 0 < lam i := hM_pos.eigenvalues_pos
  let R : Matrix ι ι ℝ := U * Matrix.diagonal (fun i => Real.sqrt (lam i)) * Uᵀ
  have hUt_mul_U : Uᵀ * U = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.1 hMh.eigenvectorUnitary.prop
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hR_sym : Rᵀ = R := by
    dsimp [R]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hR_sq : R * R = M := by
    have hspec := hMh.spectral_theorem
    have hM_diag : M = U * Matrix.diagonal lam * Uᵀ := by
      simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using hspec
    rw [hM_diag]
    dsimp [R]
    calc U * Matrix.diagonal (fun i => Real.sqrt (lam i)) * Uᵀ *
            (U * Matrix.diagonal (fun i => Real.sqrt (lam i)) * Uᵀ)
        = U * Matrix.diagonal (fun i => Real.sqrt (lam i)) * (Uᵀ * U) *
            Matrix.diagonal (fun i => Real.sqrt (lam i)) * Uᵀ := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => Real.sqrt (lam i)) *
            Matrix.diagonal (fun i => Real.sqrt (lam i))) * Uᵀ := by
            rw [hUt_mul_U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal lam * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2; ext i j
            by_cases hij : i = j
            · subst hij; simp [Real.mul_self_sqrt (hlam_pos i).le]
            · simp [hij]
  have hR_det_sq : R.det ^ 2 = M.det := by
    rw [sq, ← Matrix.det_mul, hR_sq]
  have hR_det_ne : R.det ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num)] at hR_det_sq; exact hM_det_pos.ne' hR_det_sq.symm
  let B : Matrix ι ι ℝ := R * A * R
  have hAh : Aᵀ = A := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian
  have hB_herm : B.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    calc Bᵀ = (R * A * R)ᵀ := rfl
      _ = Rᵀ * (R * A)ᵀ := Matrix.transpose_mul (R * A) R
      _ = R * (Aᵀ * R) := by rw [Matrix.transpose_mul R A, hR_sym]
      _ = R * (A * R) := by rw [hAh]
      _ = R * A * R := (Matrix.mul_assoc R A R).symm
  have hB_pos : B.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hB_herm, fun x hx => ?_⟩
    have hRx : R *ᵥ x ≠ 0 := by
      intro h0; apply hx
      have hRu : IsUnit R.det := isUnit_iff_ne_zero.2 hR_det_ne
      have h := congrArg (fun v => R⁻¹ *ᵥ v) h0
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul R hRu, Matrix.one_mulVec,
        Matrix.mulVec_zero] at h
      exact h
    have hquadB : star x ⬝ᵥ (B *ᵥ x) = star (R *ᵥ x) ⬝ᵥ (A *ᵥ (R *ᵥ x)) := by
      change star x ⬝ᵥ ((R * A * R) *ᵥ x) = star (R *ᵥ x) ⬝ᵥ (A *ᵥ (R *ᵥ x))
      rw [star_trivial, star_trivial, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← hR_sym, Matrix.vecMul_transpose, hR_sym]
    rw [hquadB]
    exact (Matrix.posDef_iff_dotProduct_mulVec.1 hA).2 hRx
  have hB_trace_eq : B.trace = ∑ k : κ, u k * (s k ⬝ᵥ (A *ᵥ s k)) := by
    have hcyc : B.trace = (M * A).trace := by
      change (R * A * R).trace = (M * A).trace
      rw [Matrix.trace_mul_cycle, hR_sq]
    rw [hcyc, Matrix.trace]
    simp only [Matrix.diag, Matrix.mul_apply, hM_eq, Finset.sum_mul]
    rw [Finset.sum_comm]
    calc ∑ j : ι, ∑ i : ι, ∑ k : κ, u k * (s k i * s k j) * A j i
        = ∑ j : ι, ∑ k : κ, ∑ i : ι, u k * (s k i * s k j) * A j i := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ k : κ, ∑ j : ι, ∑ i : ι, u k * (s k i * s k j) * A j i := Finset.sum_comm
      _ = ∑ k : κ, u k * (s k ⬝ᵥ (A *ᵥ s k)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            refine Finset.sum_congr rfl fun i _ => ?_
            have hAsym : A j i = A i j := by
              simpa [Matrix.transpose_apply] using congrFun (congrFun hAh i) j
            rw [hAsym]; ring
  have hB_trace_le : B.trace ≤ 1 := by
    rw [hB_trace_eq, ← hu_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rcases lt_or_eq_of_le (hu_nn k) with hkpos | hk0
    · nlinarith only [hkpos, hEnc k hkpos]
    · rw [← hk0]; simp
  let μ : ι → ℝ := hB_herm.eigenvalues
  have hμ_pos : ∀ i, 0 < μ i := hB_pos.eigenvalues_pos
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : ι => (1 : ℝ) / d) μ
    (fun _ _ => by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div, div_self hd_pos.ne'])
    (fun i _ => (hμ_pos i).le)
  have hrhs_le : ∑ i : ι, ((1 : ℝ) / d) * μ i ≤ 1 / d := by
    rw [← Finset.mul_sum]
    have htr : ∑ i : ι, μ i = B.trace := by simpa [μ] using hB_herm.trace_eq_sum_eigenvalues.symm
    rw [htr]; nlinarith only [div_pos one_pos hd_pos, hB_trace_le]
  have hgm_le : ∏ i : ι, μ i ^ ((1 : ℝ) / d) ≤ 1 / d := le_trans hamgm hrhs_le
  have hgm_nn : 0 ≤ ∏ i : ι, μ i ^ ((1 : ℝ) / d) :=
    Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hμ_pos i).le _
  have hpow_le : (∏ i : ι, μ i ^ ((1 : ℝ) / d)) ^ Fintype.card ι ≤ (1 / d) ^ Fintype.card ι :=
    pow_le_pow_left₀ hgm_nn hgm_le (Fintype.card ι)
  have hprod_eq : (∏ i : ι, μ i ^ ((1 : ℝ) / d)) ^ Fintype.card ι = ∏ i : ι, μ i := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hμ_pos i).le, one_div_mul_cancel hd_pos.ne',
      Real.rpow_one]
  have hBdet_le : B.det ≤ (1 / d) ^ Fintype.card ι := by
    have hdet_eig : B.det = ∏ i : ι, μ i := by simpa [μ] using hB_herm.det_eq_prod_eigenvalues
    rw [hdet_eig, ← hprod_eq]; exact hpow_le
  have hBdet_eq : B.det = M.det * A.det := by
    change (R * A * R).det = M.det * A.det
    rw [Matrix.det_mul, Matrix.det_mul, ← hR_det_sq]; ring
  rw [hBdet_eq] at hBdet_le
  rw [hH0_det]
  have h1 := mul_le_mul_of_nonneg_left hBdet_le (inv_pos.2 hM_det_pos).le
  rw [← mul_assoc, inv_mul_cancel₀ hM_det_pos.ne', one_mul] at h1
  convert h1 using 1
  rw [one_div, inv_pow, mul_inv, mul_comm]

/-- **Exact John / MVEE Optimality Theorem for a Basis:**
For any invertible `S : Matrix ι ι ℝ`, `H₀ := (S⁻¹)ᵀ * S⁻¹` encloses every column with equality
`1`, evaluates `(S *ᵥ α)ᵀ H₀ (S *ᵥ α) = ∑ α_j²`, and maximizes `det A` over all enclosing `A ≻ 0`. -/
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
  have hquad : ∀ α : ι → ℝ, (S *ᵥ α) ⬝ᵥ (H0 *ᵥ (S *ᵥ α)) = ∑ j : ι, (α j) ^ 2 := by
    intro α
    have h1 : H0 *ᵥ (S *ᵥ α) = (S⁻¹)ᵀ *ᵥ α := by
      dsimp [H0]; rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hSinvL, Matrix.mul_one]
    rw [h1, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hSinvL,
      Matrix.one_mulVec]
    dsimp [dotProduct]; refine Finset.sum_congr rfl fun j _ => (sq (α j)).symm
  refine ⟨?_, hquad, ?_⟩
  · intro j
    have hcol : col j = S *ᵥ Pi.single (M := fun _ => ℝ) j 1 := by
      ext i; simp [col, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hcol, hquad]
    have hsq : ∀ k : ι, (Pi.single (M := fun _ => ℝ) j 1 k) ^ 2 = if k = j then 1 else 0 := by
      intro k; by_cases hk : k = j
      · subst hk; simp
      · simp [hk]
    simp_rw [hsq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · intro A hA hEnc
    let d : ℝ := (Fintype.card ι : ℝ)
    have hd_pos : 0 < d := Nat.cast_pos.2 Fintype.card_pos
    let M : Matrix ι ι ℝ := (1 / d) • (S * Sᵀ)
    have hM_eq : ∀ i j : ι, M i j = ∑ k : ι, (1 / d) * (col k i * col k j) := by
      intro i j
      simp only [M, col, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.mul_sum]
    have hM_pos : M.PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨?_, fun x hx => ?_⟩
      · dsimp [M, Matrix.IsHermitian]
        rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul,
          Matrix.transpose_mul, Matrix.transpose_transpose]
      · have hStx : Sᵀ *ᵥ x ≠ 0 := by
          intro h0; apply hx
          have hSt_u : IsUnit Sᵀ.det := by rwa [Matrix.det_transpose]
          have h := congrArg (fun v => (Sᵀ)⁻¹ *ᵥ v) h0
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Sᵀ hSt_u, Matrix.one_mulVec,
            Matrix.mulVec_zero] at h
          exact h
        have hq : star x ⬝ᵥ (M *ᵥ x) = (1 / d) * dotR (Sᵀ *ᵥ x) (Sᵀ *ᵥ x) := by
          dsimp [M, dotR]
          rw [star_trivial, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
          congr 1
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
          have hvm : x ᵥ* S = Sᵀ *ᵥ x := by
            ext k; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
          rw [hvm]; rfl
        rw [hq]
        have hpos : 0 < dotR (Sᵀ *ᵥ x) (Sᵀ *ᵥ x) := by
          rcases lt_or_eq_of_le (dotR_self_nonneg (Sᵀ *ᵥ x)) with hlt | h0
          · exact hlt
          · exact False.elim (hStx (dotR_eq_zero_of_self_zero h0.symm))
        positivity
    have hopt := mvee_weighted_exact_optimality col (fun _ => 1 / d)
      (fun _ => by positivity)
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div, div_self hd_pos.ne'])
      M hM_eq hM_pos
    have hdet_eq : ((1 / d) • M⁻¹).det = H0.det := by
      rw [hopt.1]
      have hMdet : M.det = (1 / d) ^ Fintype.card ι * S.det ^ 2 := by
        dsimp [M]; rw [Matrix.det_smul, Matrix.det_mul, Matrix.det_transpose, sq]
      rw [hMdet]
      dsimp [H0]
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      have hdd : d ^ Fintype.card ι ≠ 0 := pow_ne_zero _ hd_pos.ne'
      rw [one_div, inv_pow, ← mul_assoc, mul_inv_cancel₀ hdd, one_mul, sq, mul_inv]
    rw [← hdet_eq]
    exact hopt.2 A hA (fun j _ => hEnc j)

/-- **Exact Affine-MVEE Volume Optimality for Any Full-Dimensional Simplex (`d + 1` Contacts in `ℝ^d`):**
Given any nonempty finite coordinate type `ι` (`d := Fintype.card ι ≥ 1`) and `d + 1` points
`s : Unit ⊕ ι → (ι → ℝ)` whose lifted `(d + 1) × (d + 1)` matrix
`S_aff r j := match r with | Sum.inl () => 1 | Sum.inr i => s j i` is invertible (`IsUnit S_aff.det`),
let `H_aff := S_aff⁻¹ᵀ * S_aff⁻¹`, let `c₀ : ι → ℝ := fun i => (1 / (d + 1 : ℝ)) * ∑ j, s j i`
be the simplex barycenter, and let `A₀ := ((d + 1 : ℝ) / (d : ℝ)) • H_aff.submatrix Sum.inr Sum.inr`.
Then:
1. `A₀.PosDef` (so `{x : (x - c₀)ᵀ A₀ (x - c₀) ≤ 1}` is a nondegenerate ellipsoid in `ℝ^d`);
2. **Exact Mahalanobis Equivalence:** for EVERY `x : ι → ℝ`,
   `(x - c₀) ⬝ᵥ (A₀ *ᵥ (x - c₀)) = ((d + 1) / d) * ((1, x) ⬝ᵥ (H_aff *ᵥ (1, x))) - 1 / d`
   (so `x` lies strictly inside the Affine-MVEE iff `(1, x)ᵀ H_aff (1, x) < 1`);
3. **Exact Contact:** `∀ j, (s j - c₀) ⬝ᵥ (A₀ *ᵥ (s j - c₀)) = 1`;
4. **Exact Affine Volume Optimality:** For EVERY positive definite `A : Matrix ι ι ℝ` and EVERY
   center `c : ι → ℝ`, if `∀ j, (s j - c) ⬝ᵥ (A *ᵥ (s j - c)) ≤ 1`, then **`A.det ≤ A₀.det`**! -/
theorem mvee_affine_simplex_exact_optimality {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (S_aff : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ)
    (hS_top : ∀ j : Unit ⊕ ι, S_aff (Sum.inl ()) j = 1)
    (hS : IsUnit S_aff.det) :
    let d : ℝ := (Fintype.card ι : ℝ)
    let s : Unit ⊕ ι → (ι → ℝ) := fun j i => S_aff (Sum.inr i) j
    let H_aff : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ := S_aff⁻¹ᵀ * S_aff⁻¹
    let c₀ : ι → ℝ := fun i => (1 / (d + 1)) * ∑ j : Unit ⊕ ι, s j i
    let A₀ : Matrix ι ι ℝ := ((d + 1) / d) • H_aff.submatrix Sum.inr Sum.inr
    A₀.PosDef ∧
    (∀ x : ι → ℝ,
      let xLift : Unit ⊕ ι → ℝ := fun | Sum.inl () => 1 | Sum.inr i => x i
      (x - c₀) ⬝ᵥ (A₀ *ᵥ (x - c₀)) = ((d + 1) / d) * (xLift ⬝ᵥ (H_aff *ᵥ xLift)) - 1 / d) ∧
    (∀ j : Unit ⊕ ι, (s j - c₀) ⬝ᵥ (A₀ *ᵥ (s j - c₀)) = 1) ∧
    (∀ (A : Matrix ι ι ℝ) (c : ι → ℝ), A.PosDef →
      (∀ j : Unit ⊕ ι, (s j - c) ⬝ᵥ (A *ᵥ (s j - c)) ≤ 1) → A.det ≤ A₀.det) := by
  intro d s H_aff c₀ A₀
  have hd_pos : 0 < d := by dsimp [d]; exact_mod_cast (Fintype.card_pos (α := ι))
  have hd1_pos : 0 < d + 1 := by linarith
  have hBasis := mvee_basis_exact_optimality S_aff hS
  have hH_pos : H_aff.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      dsimp [H_aff]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    · intro v hv
      simp only [star_trivial]
      have h1 : v ⬝ᵥ (H_aff *ᵥ v) = dotR (S_aff⁻¹ *ᵥ v) (S_aff⁻¹ *ᵥ v) := by
        dsimp [H_aff]
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]; rfl
      rw [h1]
      have hne : S_aff⁻¹ *ᵥ v ≠ 0 := by
        intro h0; apply hv
        have hmul := congrArg (S_aff *ᵥ ·) h0
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hS, Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
        exact hmul
      rcases lt_or_eq_of_le (dotR_self_nonneg (S_aff⁻¹ *ᵥ v)) with hlt | heq
      · exact hlt
      · exact False.elim (hne (dotR_eq_zero_of_self_zero heq.symm))
  have hH_sym : ∀ a b : Unit ⊕ ι, H_aff a b = H_aff b a := fun a b => by
    have h1 := congrFun (congrFun hH_pos.1 b) a
    simpa [Matrix.conjTranspose_apply, star_trivial] using h1
  -- Standard homogeneous lifting `Q A c = L(c)ᵀ D(A) L(c)` for any `(A, c)`:
  let L : (ι → ℝ) → Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ := fun c =>
    Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) 0 (Matrix.of fun i _ => -c i) (1 : Matrix ι ι ℝ)
  let D : Matrix ι ι ℝ → Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ := fun A =>
    Matrix.fromBlocks ((1 / (d + 1)) • (1 : Matrix Unit Unit ℝ)) 0 0 ((d / (d + 1)) • A)
  let Q : Matrix ι ι ℝ → (ι → ℝ) → Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ := fun A c =>
    (L c)ᵀ * D A * L c
  have hL_mulVec : ∀ (c : ι → ℝ) (v : Unit ⊕ ι → ℝ),
      L c *ᵥ v = Sum.elim (fun _ => v (Sum.inl ())) (fun i => v (Sum.inr i) - v (Sum.inl ()) * c i) := by
    intro c v
    dsimp [L]; rw [Matrix.fromBlocks_mulVec]
    ext x; rcases x with ⟨⟩ | i
    · simp
    · simp [Matrix.mulVec, dotProduct]; ring
  have hQ_quad : ∀ (A : Matrix ι ι ℝ) (c : ι → ℝ) (v : Unit ⊕ ι → ℝ),
      v ⬝ᵥ (Q A c *ᵥ v) =
        (1 / (d + 1)) * (v (Sum.inl ())) ^ 2 +
        (d / (d + 1)) * ((fun i => v (Sum.inr i) - v (Sum.inl ()) * c i) ⬝ᵥ
          (A *ᵥ (fun i => v (Sum.inr i) - v (Sum.inl ()) * c i))) := by
    intro A c v
    have h1 : v ⬝ᵥ (Q A c *ᵥ v) = (L c *ᵥ v) ⬝ᵥ (D A *ᵥ (L c *ᵥ v)) := by
      dsimp [Q]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [h1, hL_mulVec]
    dsimp [D]; rw [Matrix.fromBlocks_mulVec]
    simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr,
      Matrix.zero_mulVec, add_zero, zero_add, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.smul_apply, smul_eq_mul, Function.comp_def]
    have hexp : ∀ a₂ : ι,
        (v (Sum.inr a₂) - v (Sum.inl ()) * c a₂) *
          (d / (d + 1) * (A *ᵥ fun i => v (Sum.inr i) - v (Sum.inl ()) * c i) a₂) =
        (d / (d + 1)) * ((v (Sum.inr a₂) - v (Sum.inl ()) * c a₂) *
          (A *ᵥ fun i => v (Sum.inr i) - v (Sum.inl ()) * c i) a₂) := fun _ => by ring
    simp_rw [hexp, ← Finset.mul_sum]; ring
  have hQ_det : ∀ (A : Matrix ι ι ℝ) (c : ι → ℝ),
      (Q A c).det = (1 / (d + 1)) * ((d / (d + 1)) ^ Fintype.card ι * A.det) := by
    intro A c
    have hLdet : (L c).det = 1 := by
      dsimp [L]; rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
    have hDdet : (D A).det = (1 / (d + 1)) * ((d / (d + 1)) ^ Fintype.card ι * A.det) := by
      dsimp [D]
      rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, Matrix.det_one, Fintype.card_unit,
        pow_one, mul_one, Matrix.det_smul]
    dsimp [Q]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hLdet, hDdet]; ring
  have hQ_posDef : ∀ (A : Matrix ι ι ℝ) (c : ι → ℝ), A.PosDef → (Q A c).PosDef := by
    intro A c hA
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      have hAT : Aᵀ = A := by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA.1
      have hDT : (D A)ᵀ = D A := by
        dsimp [D]; simp only [Matrix.fromBlocks_transpose, Matrix.transpose_zero,
          Matrix.transpose_smul, Matrix.transpose_one, hAT]
      dsimp [Q]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hDT, Matrix.mul_assoc]
    · intro v hv
      simp only [star_trivial]
      rw [hQ_quad]
      set y : ι → ℝ := fun i => v (Sum.inr i) - v (Sum.inl ()) * c i
      by_cases hv0 : v (Sum.inl ()) = 0
      · have hy0 : y ≠ 0 := by
          intro hy; apply hv; ext x; rcases x with ⟨⟩ | i
          · exact hv0
          · have := congrFun hy i; dsimp [y] at this; rw [hv0, zero_mul, sub_zero] at this; exact this
        have hAy : 0 < y ⬝ᵥ (A *ᵥ y) := by
          simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.1 hA).2 hy0
        rw [hv0]; positivity
      · have hAy_nn : 0 ≤ y ⬝ᵥ (A *ᵥ y) := by
          by_cases hy0 : y = 0
          · rw [hy0, Matrix.mulVec_zero, dotProduct_zero]
          · have hAy : 0 < y ⬝ᵥ (A *ᵥ y) := by
              simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.1 hA).2 hy0
            exact hAy.le
        have hsq_pos : 0 < (v (Sum.inl ())) ^ 2 := sq_pos_of_ne_zero hv0
        have hterm1 : 0 < (1 / (d + 1)) * (v (Sum.inl ())) ^ 2 := by positivity
        have hterm2 : 0 ≤ (d / (d + 1)) * (y ⬝ᵥ (A *ᵥ y)) := by positivity
        linarith
  -- Step 1: `A₀.PosDef` directly from `H_aff.PosDef` on `{0} × ℝ^ι`:
  have hA0_pos : A₀.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i j; dsimp [A₀]; exact congrArg (((d + 1) / d) * ·) (hH_sym (Sum.inr j) (Sum.inr i))
    · intro y hy
      simp only [star_trivial]
      let vy : Unit ⊕ ι → ℝ := Sum.elim (fun _ => 0) y
      have hvy : vy ≠ 0 := by
        intro h0; apply hy; ext i; exact congrFun h0 (Sum.inr i)
      have hHvy : 0 < vy ⬝ᵥ (H_aff *ᵥ vy) := by
        simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.1 hH_pos).2 hvy
      have hrel : y ⬝ᵥ (A₀ *ᵥ y) = ((d + 1) / d) * (vy ⬝ᵥ (H_aff *ᵥ vy)) := by
        dsimp [A₀, vy, dotProduct, Matrix.mulVec]
        simp only [Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr,
          zero_mul, zero_add]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hexp : ∀ j : ι, ((d + 1) / d) * H_aff (Sum.inr i) (Sum.inr j) * y j =
            ((d + 1) / d) * (H_aff (Sum.inr i) (Sum.inr j) * y j) := fun _ => by ring
        simp_rw [hexp, ← Finset.mul_sum]; ring
      rw [hrel]; positivity
  -- Step 2: Exact barycenter identity `H_aff *ᵥ (1, c₀) = (1/(d+1), 0)` ⇒ `Q A₀ c₀ = H_aff`!
  let v₀ : Unit ⊕ ι → ℝ := fun | Sum.inl () => 1 | Sum.inr i => c₀ i
  have hS_bary : S_aff *ᵥ (fun _ : Unit ⊕ ι => (1 / (d + 1) : ℝ)) = v₀ := by
    ext r; rcases r with ⟨⟩ | i
    · dsimp [v₀, Matrix.mulVec, dotProduct]
      simp_rw [hS_top]
      simp only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_unit,
        nsmul_eq_mul]
      push_cast; dsimp [d]; field_simp [hd1_pos.ne']; ring
    · dsimp [v₀, c₀, s, Matrix.mulVec, dotProduct]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  have hSinv_v0 : S_aff⁻¹ *ᵥ v₀ = fun _ : Unit ⊕ ι => (1 / (d + 1) : ℝ) := by
    rw [← hS_bary, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hS, Matrix.one_mulVec]
  have hHv0_inr : ∀ r : ι, (H_aff *ᵥ v₀) (Sum.inr r) = 0 := by
    intro r
    let er : Unit ⊕ ι → ℝ := Pi.single (Sum.inr r) 1
    have h1 : (H_aff *ᵥ v₀) (Sum.inr r) = er ⬝ᵥ (H_aff *ᵥ v₀) := by
      dsimp [er, dotProduct]; rw [Finset.sum_eq_single (Sum.inr r)]
      · simp
      · intro b _ hb; simp [Pi.single_eq_of_ne hb]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have h2 : er ⬝ᵥ (H_aff *ᵥ v₀) = (S_aff⁻¹ *ᵥ er) ⬝ᵥ (S_aff⁻¹ *ᵥ v₀) := by
      dsimp [H_aff]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have h3 : (S_aff⁻¹ *ᵥ er) ⬝ᵥ (S_aff⁻¹ *ᵥ v₀) = (1 / (d + 1)) * ∑ j : Unit ⊕ ι, (S_aff⁻¹ *ᵥ er) j := by
      rw [hSinv_v0]; dsimp [dotProduct]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => by ring
    have h4 : ∑ j : Unit ⊕ ι, (S_aff⁻¹ *ᵥ er) j = 0 := by
      have hmul := congrFun (show S_aff *ᵥ (S_aff⁻¹ *ᵥ er) = er by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hS, Matrix.one_mulVec]) (Sum.inl ())
      change ∑ j : Unit ⊕ ι, S_aff (Sum.inl ()) j * (S_aff⁻¹ *ᵥ er) j = er (Sum.inl ()) at hmul
      simp_rw [hS_top, one_mul] at hmul
      simpa [er] using hmul
    rw [h1, h2, h3, h4, mul_zero]
  have hHv0_inl : (H_aff *ᵥ v₀) (Sum.inl ()) = 1 / (d + 1) := by
    have h1 : v₀ ⬝ᵥ (H_aff *ᵥ v₀) = (S_aff⁻¹ *ᵥ v₀) ⬝ᵥ (S_aff⁻¹ *ᵥ v₀) := by
      dsimp [H_aff]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have h2 : (S_aff⁻¹ *ᵥ v₀) ⬝ᵥ (S_aff⁻¹ *ᵥ v₀) = 1 / (d + 1) := by
      rw [hSinv_v0]; dsimp [dotProduct]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_unit, nsmul_eq_mul]
      push_cast; dsimp [d]; field_simp [hd1_pos.ne']; ring
    have h3 : v₀ ⬝ᵥ (H_aff *ᵥ v₀) = (H_aff *ᵥ v₀) (Sum.inl ()) := by
      dsimp [dotProduct]
      simp only [Fintype.sum_sum_type, Fintype.sum_unique, v₀, one_mul, hHv0_inr, mul_zero,
        Finset.sum_const_zero, add_zero]
    linarith
  have hQ_eq_H : Q A₀ c₀ = H_aff := by
    have hblock : (d / (d + 1)) • A₀ = H_aff.submatrix Sum.inr Sum.inr := by
      dsimp [A₀]; rw [smul_smul]; have : (d / (d + 1)) * ((d + 1) / d) = 1 := by
        field_simp [hd_pos.ne', hd1_pos.ne']
      rw [this, one_smul]
    have hrel_inr : ∀ i : ι, H_aff (Sum.inr i) (Sum.inl ()) = -∑ k : ι, H_aff (Sum.inr i) (Sum.inr k) * c₀ k := by
      intro i
      have h := hHv0_inr i
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, v₀, mul_one] at h
      linarith
    have hrel_inl : H_aff (Sum.inl ()) (Sum.inl ()) =
        1 / (d + 1) - ∑ k : ι, H_aff (Sum.inl ()) (Sum.inr k) * c₀ k := by
      have h := hHv0_inl
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, v₀, mul_one] at h
      linarith
    dsimp [Q, L, D]
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero, Matrix.transpose_one,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, hblock]
    simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    ext a b; rcases a with ⟨⟩ | i <;> rcases b with ⟨⟩ | j
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.of_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, mul_one,
        Matrix.submatrix_apply]
      rw [hrel_inl]
      have hsum : ∑ k : ι, (∑ l : ι, -c₀ l * H_aff (Sum.inr l) (Sum.inr k)) * -c₀ k =
          -∑ k : ι, H_aff (Sum.inl ()) (Sum.inr k) * c₀ k := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hk := hrel_inr k
        have hsymk : H_aff (Sum.inl ()) (Sum.inr k) = H_aff (Sum.inr k) (Sum.inl ()) := hH_sym _ _
        rw [hsymk, hk]
        have hinner : ∑ l : ι, -c₀ l * H_aff (Sum.inr l) (Sum.inr k) =
            -∑ l : ι, H_aff (Sum.inr k) (Sum.inr l) * c₀ l := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun l _ => by rw [hH_sym (Sum.inr l) (Sum.inr k)]; ring
        rw [hinner]; ring
      linarith
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.of_apply, Matrix.submatrix_apply]
      rw [hH_sym (Sum.inl ()) (Sum.inr j), hrel_inr j, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => by rw [hH_sym (Sum.inr k) (Sum.inr j)]; ring
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.mul_apply, Matrix.of_apply, Matrix.submatrix_apply]
      rw [hrel_inr i, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.submatrix_apply]
  -- Step 3: All 4 conclusions follow immediately!
  have hmah : ∀ x : ι → ℝ,
      let xLift : Unit ⊕ ι → ℝ := fun | Sum.inl () => 1 | Sum.inr i => x i
      (x - c₀) ⬝ᵥ (A₀ *ᵥ (x - c₀)) = ((d + 1) / d) * (xLift ⬝ᵥ (H_aff *ᵥ xLift)) - 1 / d := by
    intro x xLift
    have h1 := hQ_quad A₀ c₀ xLift
    rw [hQ_eq_H] at h1
    have hsub : (fun i => xLift (Sum.inr i) - xLift (Sum.inl ()) * c₀ i) = x - c₀ := by
      ext i; simp [xLift]
    rw [hsub] at h1
    have h2 : xLift (Sum.inl ()) = 1 := rfl
    rw [h2, one_pow, mul_one] at h1
    field_simp [hd_pos.ne', hd1_pos.ne'] at h1 ⊢
    linarith
  refine ⟨hA0_pos, hmah, ?_, ?_⟩
  · intro j
    have h1 := hmah (s j)
    have hcol : (fun r : Unit ⊕ ι => match r with | Sum.inl () => (1 : ℝ) | Sum.inr i => s j i) =
        (fun r => S_aff r j) := by
      ext r; rcases r with ⟨⟩ | i
      · exact (hS_top j).symm
      · rfl
    have hhit : (fun r : Unit ⊕ ι => match r with | Sum.inl () => (1 : ℝ) | Sum.inr i => s j i) ⬝ᵥ
        (H_aff *ᵥ (fun r : Unit ⊕ ι => match r with | Sum.inl () => (1 : ℝ) | Sum.inr i => s j i)) = 1 := by
      rw [hcol]; exact hBasis.1 j
    dsimp only at h1; rw [hhit, mul_one] at h1
    rw [h1]; field_simp [hd_pos.ne']; ring
  · intro A c hA hEnc
    have hQpos := hQ_posDef A c hA
    have hQenc : ∀ j : Unit ⊕ ι,
        (fun r => S_aff r j) ⬝ᵥ (Q A c *ᵥ (fun r => S_aff r j)) ≤ 1 := by
      intro j
      rw [hQ_quad A c (fun r => S_aff r j)]
      have hsub : (fun i => S_aff (Sum.inr i) j - S_aff (Sum.inl ()) j * c i) = s j - c := by
        ext i; simp [s, hS_top j]
      rw [hsub, hS_top j, one_pow, mul_one]
      have hj := hEnc j
      have hcoeff : 0 ≤ d / (d + 1) := by positivity
      have hle : (d / (d + 1)) * ((s j - c) ⬝ᵥ (A *ᵥ (s j - c))) ≤ d / (d + 1) * 1 :=
        mul_le_mul_of_nonneg_left hj hcoeff
      have hsum : 1 / (d + 1) + d / (d + 1) = 1 := by field_simp [hd1_pos.ne']; ring
      linarith
    have hdet_le : (Q A c).det ≤ H_aff.det := hBasis.2.2 (Q A c) hQpos hQenc
    rw [← hQ_eq_H, hQ_det A c, hQ_det A₀ c₀] at hdet_le
    have hscale : 0 < (1 / (d + 1)) * (d / (d + 1)) ^ Fintype.card ι := by positivity
    nlinarith only [hdet_le, hscale]

/-! ## Section 1. `[WALL 9A]` Exact Certification of Astra's Track 9 Joint Counterexample (`d = 64`) -/

/-- Coordinates `Unit ⊕ Fin (m^2)` for the balanced acute safe shell in `ℝ^{1 + m²}`. -/
abbrev AcuteCoord (m : ℕ) := Unit ⊕ Fin (m ^ 2)

/-- Balanced acute safe-shell basis vectors in `ℝ^{1 + m²}` (`d + 1` vectors: `u_bal` and `u_k`). -/
noncomputable def acuteBasisVec (m : ℕ) (c_s r_s : ℝ) : AcuteCoord m → (AcuteCoord m → ℝ)
  | Sum.inl () => fun
      | Sum.inl () => c_s
      | Sum.inr _  => -r_s / (m : ℝ)
  | Sum.inr k => fun
      | Sum.inl () => c_s
      | Sum.inr j  => if j = k then r_s else 0

/-- North-pole vector `e₀` in `ℝ^{1 + m²}`. -/
def acutePole (m : ℕ) : AcuteCoord m → ℝ
  | Sum.inl () => 1
  | Sum.inr _  => 0

/-- Basis matrix `S` for Origin-MVEE of the balanced acute safe shell. -/
noncomputable def acuteBasisMat (m : ℕ) (c_s r_s : ℝ) : Matrix (AcuteCoord m) (AcuteCoord m) ℝ :=
  fun i j => acuteBasisVec m c_s r_s j i

/-- Lifted `(d + 2) × (d + 2)` matrix `S_aff` for Affine-MVEE of the shell + north pole. -/
noncomputable def acuteAffineMat (m : ℕ) (c_s r_s : ℝ) :
    Matrix (Unit ⊕ AcuteCoord m) (Unit ⊕ AcuteCoord m) ℝ :=
  fun i j =>
    match i, j with
    | Sum.inl (), _         => 1
    | Sum.inr c, Sum.inl () => acutePole m c
    | Sum.inr c, Sum.inr a  => acuteBasisVec m c_s r_s a c

/-- Exact Origin-MVEE invertibility and closed-form Mahalanobis norm on zero-sum horizontal
vectors `(c_v, v_⊥)` (`∑ v_⊥ = 0`). -/
theorem acute_origin_mvee_exact {m : ℕ} (hm : 1 ≤ m) {c_s r_s : ℝ} (hcs : 0 < c_s) (hrs : 0 < r_s) :
    IsUnit (acuteBasisMat m c_s r_s).det ∧
    ∀ (c_v : ℝ) (v : Fin (m ^ 2) → ℝ),
      (∑ k : Fin (m ^ 2), v k = 0) →
      let x : AcuteCoord m → ℝ := fun
        | Sum.inl () => c_v
        | Sum.inr k  => v k
      let H0 := ((acuteBasisMat m c_s r_s)⁻¹)ᵀ * (acuteBasisMat m c_s r_s)⁻¹
      x ⬝ᵥ (H0 *ᵥ x) = (∑ k : Fin (m ^ 2), v k ^ 2) / r_s ^ 2 +
        2 * c_v ^ 2 / (c_s ^ 2 * ((m : ℝ) + 1) ^ 2) := by
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hS_inj : Function.Injective (acuteBasisMat m c_s r_s).mulVec := by
    intro α β h
    have hdiff : acuteBasisMat m c_s r_s *ᵥ (α - β) = 0 := by
      rw [Matrix.mulVec_sub, h, sub_self]
    suffices h0 : α - β = 0 by exact sub_eq_zero.1 h0
    set w := α - β
    have hw_vert : c_s * (w (Sum.inl ()) + ∑ k : Fin (m ^ 2), w (Sum.inr k)) = 0 := by
      have h0 := congrFun hdiff (Sum.inl ())
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
        acuteBasisMat, acuteBasisVec, Pi.zero_apply] at h0
      rw [← Finset.mul_sum] at h0; linarith
    have hw_horiz : ∀ j : Fin (m ^ 2),
        (-r_s / (m : ℝ)) * w (Sum.inl ()) + r_s * w (Sum.inr j) = 0 := by
      intro j
      have hj := congrFun hdiff (Sum.inr j)
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
        acuteBasisMat, acuteBasisVec, Pi.zero_apply] at hj
      have hsum : ∑ k : Fin (m ^ 2), (if j = k then r_s else 0) * w (Sum.inr k) =
          r_s * w (Sum.inr j) := by
        have hrew : ∀ k : Fin (m ^ 2),
            (if j = k then r_s else 0) * w (Sum.inr k) =
            if k = j then r_s * w (Sum.inr k) else 0 := by
          intro k; by_cases hk : k = j
          · subst hk; simp
          · have hjk : j ≠ k := Ne.symm hk; simp [hk, hjk]
        simp_rw [hrew, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hsum] at hj; linarith
    have hw_eq : ∀ j : Fin (m ^ 2), w (Sum.inr j) = w (Sum.inl ()) / (m : ℝ) := by
      intro j
      have hj := hw_horiz j
      have hfact : r_s * (w (Sum.inr j) - w (Sum.inl ()) / (m : ℝ)) = 0 := by
        calc r_s * (w (Sum.inr j) - w (Sum.inl ()) / (m : ℝ))
            = (-r_s / (m : ℝ)) * w (Sum.inl ()) + r_s * w (Sum.inr j) := by ring
          _ = 0 := hj
      linarith [(mul_eq_zero.1 hfact).resolve_left hrs.ne']
    have hsum0 : w (Sum.inl ()) + ∑ k : Fin (m ^ 2), w (Sum.inr k) = 0 :=
      (mul_eq_zero.1 hw_vert).resolve_left hcs.ne'
    simp_rw [hw_eq] at hsum0
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum0
    have hcoeff : ((m : ℝ) + 1) * w (Sum.inl ()) = 0 := by
      have hcast : ((m ^ 2 : ℕ) : ℝ) * (w (Sum.inl ()) / (m : ℝ)) = (m : ℝ) * w (Sum.inl ()) := by
        push_cast; field_simp [hmpos.ne']
      linarith
    have hw0 : w (Sum.inl ()) = 0 := (mul_eq_zero.1 hcoeff).resolve_left (by linarith)
    ext x; rcases x with ⟨⟩ | j
    · exact hw0
    · rw [hw_eq j, hw0, zero_div]; rfl
  have hS_unit : IsUnit (acuteBasisMat m c_s r_s).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 hS_inj)
  refine ⟨hS_unit, ?_⟩
  intro c_v v hv0 x H0
  set μ : ℝ := c_v / (((m : ℝ) ^ 2 + (m : ℝ)) * c_s)
  let α : AcuteCoord m → ℝ := fun
    | Sum.inl () => (m : ℝ) * μ
    | Sum.inr k  => v k / r_s + μ
  have hx_eq : x = acuteBasisMat m c_s r_s *ᵥ α := by
    ext y; rcases y with ⟨⟩ | j
    · simp only [x, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
        acuteBasisMat, acuteBasisVec, α]
      have hsum : ∑ k : Fin (m ^ 2), c_s * (v k / r_s + μ) = c_s * ((m : ℝ) ^ 2 * μ) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        have h1 : ∑ k : Fin (m ^ 2), c_s * (v k / r_s) = 0 := by
          rw [← Finset.mul_sum, ← Finset.sum_div, hv0, zero_div, mul_zero]
        rw [h1, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
      rw [hsum]; dsimp [μ]
      have hden : ((m : ℝ) ^ 2 + (m : ℝ)) * c_s ≠ 0 := by positivity
      field_simp [hden, hcs.ne']; ring
    · simp only [x, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
        acuteBasisMat, acuteBasisVec, α]
      have hsum : ∑ k : Fin (m ^ 2), (if j = k then r_s else 0) * (v k / r_s + μ) =
          r_s * (v j / r_s + μ) := by
        have hrew : ∀ k : Fin (m ^ 2),
            (if j = k then r_s else 0) * (v k / r_s + μ) =
            if k = j then r_s * (v k / r_s + μ) else 0 := by
          intro k; by_cases hk : k = j
          · subst hk; simp
          · have hjk : j ≠ k := Ne.symm hk; simp [hk, hjk]
        simp_rw [hrew, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hsum]; field_simp [hmpos.ne', hrs.ne']; ring
  have hopt := (mvee_basis_exact_optimality (acuteBasisMat m c_s r_s) hS_unit).2.1 α
  rw [hx_eq]
  change (acuteBasisMat m c_s r_s *ᵥ α) ⬝ᵥ (H0 *ᵥ (acuteBasisMat m c_s r_s *ᵥ α)) = _
  rw [hopt, Fintype.sum_sum_type, Fintype.sum_unique]
  simp only [α]
  have hsq : ∑ k : Fin (m ^ 2), (v k / r_s + μ) ^ 2 =
      (∑ k : Fin (m ^ 2), v k ^ 2) / r_s ^ 2 + (m : ℝ) ^ 2 * μ ^ 2 := by
    have hexp : ∀ k : Fin (m ^ 2), (v k / r_s + μ) ^ 2 =
        v k ^ 2 / r_s ^ 2 + (2 * μ / r_s) * v k + μ ^ 2 := fun k => by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, hv0, mul_zero,
      add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  rw [hsq]; dsimp [μ]
  have hden1 : (m : ℝ) + 1 ≠ 0 := by linarith
  have hden2 : ((m : ℝ) ^ 2 + (m : ℝ)) * c_s ≠ 0 := by positivity
  field_simp [hden1, hden2, hcs.ne', hmpos.ne']; ring

/-- Exact Affine-MVEE invertibility and closed-form Mahalanobis norm on zero-sum horizontal
vectors `(c_v, v_⊥)`. -/
theorem acute_affine_mvee_exact {m : ℕ} (hm : 1 ≤ m) {c_s r_s : ℝ}
    (hcs1 : c_s < 1) (hrs : 0 < r_s) :
    IsUnit (acuteAffineMat m c_s r_s).det ∧
    ∀ (c_v : ℝ) (v : Fin (m ^ 2) → ℝ),
      (∑ k : Fin (m ^ 2), v k = 0) →
      let x_lift : Unit ⊕ AcuteCoord m → ℝ := fun
        | Sum.inl ()           => 1
        | Sum.inr (Sum.inl ()) => c_v
        | Sum.inr (Sum.inr k)  => v k
      let Haff := ((acuteAffineMat m c_s r_s)⁻¹)ᵀ * (acuteAffineMat m c_s r_s)⁻¹
      x_lift ⬝ᵥ (Haff *ᵥ x_lift) =
        ((c_v - c_s) / (1 - c_s)) ^ 2 + (∑ k : Fin (m ^ 2), v k ^ 2) / r_s ^ 2 +
          2 * ((1 - c_v) / (1 - c_s)) ^ 2 / ((m : ℝ) + 1) ^ 2 := by
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have h1mcs : 0 < 1 - c_s := by linarith
  have hS_inj : Function.Injective (acuteAffineMat m c_s r_s).mulVec := by
    intro α β h
    have hdiff : acuteAffineMat m c_s r_s *ᵥ (α - β) = 0 := by
      rw [Matrix.mulVec_sub, h, sub_self]
    suffices h0 : α - β = 0 by exact sub_eq_zero.1 h0
    set w := α - β
    have hw_sum : w (Sum.inl ()) + (w (Sum.inr (Sum.inl ())) +
        ∑ k : Fin (m ^ 2), w (Sum.inr (Sum.inr k))) = 0 := by
      have h0 := congrFun hdiff (Sum.inl ())
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
        acuteAffineMat, one_mul, Pi.zero_apply] at h0; linarith
    have hw_vert : w (Sum.inl ()) + c_s * (w (Sum.inr (Sum.inl ())) +
        ∑ k : Fin (m ^ 2), w (Sum.inr (Sum.inr k))) = 0 := by
      have h0 := congrFun hdiff (Sum.inr (Sum.inl ()))
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
        acuteAffineMat, acutePole, acuteBasisVec, one_mul, Pi.zero_apply] at h0
      rw [← Finset.mul_sum] at h0; linarith
    have hw_tail0 : w (Sum.inr (Sum.inl ())) + ∑ k : Fin (m ^ 2), w (Sum.inr (Sum.inr k)) = 0 := by
      have : (1 - c_s) * (w (Sum.inr (Sum.inl ())) + ∑ k : Fin (m ^ 2), w (Sum.inr (Sum.inr k))) = 0 := by
        linarith
      exact (mul_eq_zero.1 this).resolve_left h1mcs.ne'
    have hw_pole0 : w (Sum.inl ()) = 0 := by linarith
    have hw_horiz : ∀ j : Fin (m ^ 2),
        (-r_s / (m : ℝ)) * w (Sum.inr (Sum.inl ())) + r_s * w (Sum.inr (Sum.inr j)) = 0 := by
      intro j
      have hj := congrFun hdiff (Sum.inr (Sum.inr j))
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
        acuteAffineMat, acutePole, acuteBasisVec, zero_mul, zero_add, Pi.zero_apply] at hj
      have hsum : ∑ k : Fin (m ^ 2), (if j = k then r_s else 0) * w (Sum.inr (Sum.inr k)) =
          r_s * w (Sum.inr (Sum.inr j)) := by
        have hrew : ∀ k : Fin (m ^ 2),
            (if j = k then r_s else 0) * w (Sum.inr (Sum.inr k)) =
            if k = j then r_s * w (Sum.inr (Sum.inr k)) else 0 := by
          intro k; by_cases hk : k = j
          · subst hk; simp
          · have hjk : j ≠ k := Ne.symm hk; simp [hk, hjk]
        simp_rw [hrew, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hsum] at hj; linarith
    have hw_eq : ∀ j : Fin (m ^ 2), w (Sum.inr (Sum.inr j)) = w (Sum.inr (Sum.inl ())) / (m : ℝ) := by
      intro j
      have hj := hw_horiz j
      have hfact : r_s * (w (Sum.inr (Sum.inr j)) - w (Sum.inr (Sum.inl ())) / (m : ℝ)) = 0 := by
        calc r_s * (w (Sum.inr (Sum.inr j)) - w (Sum.inr (Sum.inl ())) / (m : ℝ))
            = (-r_s / (m : ℝ)) * w (Sum.inr (Sum.inl ())) + r_s * w (Sum.inr (Sum.inr j)) := by ring
          _ = 0 := hj
      linarith [(mul_eq_zero.1 hfact).resolve_left hrs.ne']
    simp_rw [hw_eq] at hw_tail0
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hw_tail0
    have hcoeff : ((m : ℝ) + 1) * w (Sum.inr (Sum.inl ())) = 0 := by
      have hcast : ((m ^ 2 : ℕ) : ℝ) * (w (Sum.inr (Sum.inl ())) / (m : ℝ)) =
          (m : ℝ) * w (Sum.inr (Sum.inl ())) := by push_cast; field_simp [hmpos.ne']
      linarith
    have hw_bal0 : w (Sum.inr (Sum.inl ())) = 0 := (mul_eq_zero.1 hcoeff).resolve_left (by linarith)
    ext x; rcases x with ⟨⟩ | (⟨⟩ | j)
    · exact hw_pole0
    · exact hw_bal0
    · rw [hw_eq j, hw_bal0, zero_div]; rfl
  have hS_unit : IsUnit (acuteAffineMat m c_s r_s).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 hS_inj)
  refine ⟨hS_unit, ?_⟩
  intro c_v v hv0 x_lift Haff
  set β0 : ℝ := (c_v - c_s) / (1 - c_s)
  set μ : ℝ := (1 - c_v) / ((1 - c_s) * ((m : ℝ) ^ 2 + (m : ℝ)))
  let β : Unit ⊕ AcuteCoord m → ℝ := fun
    | Sum.inl ()           => β0
    | Sum.inr (Sum.inl ()) => (m : ℝ) * μ
    | Sum.inr (Sum.inr k)  => v k / r_s + μ
  have htail_sum : (m : ℝ) * μ + ∑ k : Fin (m ^ 2), (v k / r_s + μ) = (1 - c_v) / (1 - c_s) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_div, hv0, zero_div, zero_add,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [μ]
    have hden : (1 - c_s) * ((m : ℝ) ^ 2 + (m : ℝ)) ≠ 0 := by positivity
    push_cast; field_simp [hden, h1mcs.ne']; ring
  have hx_eq : x_lift = acuteAffineMat m c_s r_s *ᵥ β := by
    ext y; rcases y with ⟨⟩ | (⟨⟩ | j)
    · simp only [x_lift, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
        acuteAffineMat, one_mul, β]
      rw [htail_sum]; dsimp [β0]; field_simp [h1mcs.ne']; ring
    · simp only [x_lift, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
        acuteAffineMat, acutePole, acuteBasisVec, one_mul, β]
      rw [← Finset.mul_sum, ← mul_add, htail_sum]; dsimp [β0]; field_simp [h1mcs.ne']; ring
    · simp only [x_lift, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
        acuteAffineMat, acutePole, acuteBasisVec, zero_mul, zero_add, β]
      have hsum : ∑ k : Fin (m ^ 2), (if j = k then r_s else 0) * (v k / r_s + μ) =
          r_s * (v j / r_s + μ) := by
        have hrew : ∀ k : Fin (m ^ 2),
            (if j = k then r_s else 0) * (v k / r_s + μ) =
            if k = j then r_s * (v k / r_s + μ) else 0 := by
          intro k; by_cases hk : k = j
          · subst hk; simp
          · have hjk : j ≠ k := Ne.symm hk; simp [hk, hjk]
        simp_rw [hrew, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hsum]; field_simp [hmpos.ne', hrs.ne']; ring
  have hopt := (mvee_basis_exact_optimality (acuteAffineMat m c_s r_s) hS_unit).2.1 β
  rw [hx_eq]
  change (acuteAffineMat m c_s r_s *ᵥ β) ⬝ᵥ (Haff *ᵥ (acuteAffineMat m c_s r_s *ᵥ β)) = _
  rw [hopt, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sum_type, Fintype.sum_unique]
  simp only [β]
  have hsq : ∑ k : Fin (m ^ 2), (v k / r_s + μ) ^ 2 =
      (∑ k : Fin (m ^ 2), v k ^ 2) / r_s ^ 2 + (m : ℝ) ^ 2 * μ ^ 2 := by
    have hexp : ∀ k : Fin (m ^ 2), (v k / r_s + μ) ^ 2 =
        v k ^ 2 / r_s ^ 2 + (2 * μ / r_s) * v k + μ ^ 2 := fun k => by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, hv0, mul_zero,
      add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  rw [hsq]; dsimp [β0, μ]
  have hden1 : (m : ℝ) + 1 ≠ 0 := by linarith
  have hden2 : (1 - c_s) * ((m : ℝ) ^ 2 + (m : ℝ)) ≠ 0 := by positivity
  field_simp [hden1, hden2, h1mcs.ne', hmpos.ne']; ring

/-! ### Part 1A. Kernel-Verified Walsh Orthonormal Rows on `Fin (8 ^ 2)` -/

/-- Canonical indices `0, 1, 2, 3` in `Fin 4` (avoids proof-term mismatches in rewrites). -/
abbrev wIdx0 : Fin 4 := ⟨0, by decide⟩
abbrev wIdx1 : Fin 4 := ⟨1, by decide⟩
abbrev wIdx2 : Fin 4 := ⟨2, by decide⟩
abbrev wIdx3 : Fin 4 := ⟨3, by decide⟩

private lemma wIdx0_eq_zero : wIdx0 = (0 : Fin 4) := rfl
private lemma wIdx1_eq_one : wIdx1 = (1 : Fin 4) := rfl
private lemma wIdx2_eq_two : wIdx2 = (2 : Fin 4) := rfl
private lemma wIdx3_eq_three : wIdx3 = (3 : Fin 4) := rfl

/-- Embed `Fin 3` into `Fin 4` cleanly (`0, 1, 2`). -/
def fin3To4 : Fin 3 → Fin 4
  | ⟨0, _⟩ => wIdx0
  | ⟨1, _⟩ => wIdx1
  | ⟨2, _⟩ => wIdx2

theorem fin3To4_ne_wIdx3 (j : Fin 3) : fin3To4 j ≠ wIdx3 := by
  fin_cases j <;> decide

theorem fin3To4_inj {j j' : Fin 3} (h : fin3To4 j = fin3To4 j') : j = j' := by
  fin_cases j <;> fin_cases j' <;> simp_all [fin3To4]

/-- Integer `±1` Walsh characters for bit positions `0, 1, 2, 3` on `Fin (8 ^ 2)`. -/
def walsh64Int (k : Fin 4) (i : Fin (8 ^ 2)) : ℤ :=
  if (i.val / 2 ^ k.val) % 2 = 0 then 1 else -1

/-- Real orthonormal Walsh rows `h₁, h₂, h₃, z` (`k = 0, 1, 2, 3`) on `Fin (8 ^ 2)`, entries `±1/8`. -/
noncomputable def walsh64 (k : Fin 4) (i : Fin (8 ^ 2)) : ℝ :=
  (walsh64Int k i : ℝ) / 8

theorem walsh64Int_sum_zero : ∀ k : Fin 4, ∑ i : Fin (8 ^ 2), walsh64Int k i = 0 := by
  decide

theorem walsh64Int_ortho :
    ∀ k l : Fin 4, ∑ i : Fin (8 ^ 2), walsh64Int k i * walsh64Int l i = if k = l then 64 else 0 := by
  decide

theorem walsh64_sum_zero (k : Fin 4) : ∑ i : Fin (8 ^ 2), walsh64 k i = 0 := by
  dsimp [walsh64]; rw [← Finset.sum_div]
  have h : (∑ i : Fin (8 ^ 2), (walsh64Int k i : ℝ)) = 0 := by
    have hz := walsh64Int_sum_zero k
    exact_mod_cast hz
  calc (∑ i : Fin (8 ^ 2), (walsh64Int k i : ℝ)) / 8 = 0 / 8 := congrArg (· / 8) h
    _ = 0 := zero_div 8

theorem walsh64_orthonormal (k l : Fin 4) :
    dotR (walsh64 k) (walsh64 l) = if k = l then 1 else 0 := by
  dsimp [dotR, walsh64]
  have hrew : ∀ i : Fin (8 ^ 2),
      ((walsh64Int k i : ℝ) / 8) * ((walsh64Int l i : ℝ) / 8) =
      ((walsh64Int k i * walsh64Int l i : ℤ) : ℝ) / 64 := fun i => by push_cast; ring
  simp_rw [hrew, ← Finset.sum_div]
  have hsum : (∑ i : Fin (8 ^ 2), ((walsh64Int k i * walsh64Int l i : ℤ) : ℝ)) =
      if k = l then 64 else 0 := by
    have hZ := walsh64Int_ortho k l
    by_cases hkl : k = l
    · simp only [hkl, ite_true] at hZ ⊢; exact_mod_cast hZ
    · simp only [hkl, ite_false] at hZ ⊢; exact_mod_cast hZ
  calc (∑ i : Fin (8 ^ 2), ((walsh64Int k i * walsh64Int l i : ℤ) : ℝ)) / 64
      = (if k = l then (64 : ℝ) else 0) / 64 := congrArg (· / 64) hsum
    _ = if k = l then 1 else 0 := by by_cases hkl : k = l <;> simp [hkl]

theorem walsh64_dot_self (k : Fin 4) : ∑ i : Fin (8 ^ 2), walsh64 k i * walsh64 k i = 1 := by
  simpa [dotR] using walsh64_orthonormal k k

theorem walsh64_dot_ne {k l : Fin 4} (h : k ≠ l) :
    ∑ i : Fin (8 ^ 2), walsh64 k i * walsh64 l i = 0 := by
  have ho := walsh64_orthonormal k l
  simp only [h, ite_false] at ho
  exact ho

theorem walsh64_abs_eq (k : Fin 4) (i : Fin (8 ^ 2)) : |walsh64 k i| = 1 / 8 := by
  dsimp [walsh64, walsh64Int]; split_ifs <;> norm_num

/-! ### Part 1B. Astra's Track 9 Multiset (`d = 64`, `ℝ^{65}`) -/

/-- Index type for the `77` distinct vector species in Astra's Track 9 construction. -/
inductive Track9Idx : Type
  | shellBasis (i : Fin (8 ^ 2))
  | shellBal
  | shellPole
  | decoyD
  | guard (j : Fin 3) (sgn : Bool)
  | hidden (a b : Bool)
  deriving DecidableEq

/-- Explicit finite enumeration of `Track9Idx` (`77` distinct species). -/
instance : Fintype Track9Idx where
  elems :=
    (Finset.univ.image Track9Idx.shellBasis) ∪
    {Track9Idx.shellBal, Track9Idx.shellPole, Track9Idx.decoyD} ∪
    ((Finset.univ : Finset (Fin 3 × Bool)).image fun p => Track9Idx.guard p.1 p.2) ∪
    ((Finset.univ : Finset (Bool × Bool)).image fun p => Track9Idx.hidden p.1 p.2)
  complete x := by
    cases x with
    | shellBasis i => simp
    | shellBal => simp
    | shellPole => simp
    | decoyD => simp
    | guard j sgn =>
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
        left; right; exact ⟨j, sgn, rfl⟩
    | hidden a b =>
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
        right; exact ⟨a, b, rfl⟩

/-- Boolean sign `true ↦ +1`, `false ↦ -1`. -/
def bSign (b : Bool) : ℝ := if b then 1 else -1

theorem bSign_sq (b : Bool) : bSign b ^ 2 = 1 := by cases b <;> norm_num [bSign]
theorem bSign_abs (b : Bool) : |bSign b| = 1 := by cases b <;> norm_num [bSign]

/-- Track 9 guard horizontal parameters `p_j ∈ {0.55, 0.56, 0.57}`. -/
noncomputable def t9p : Fin 3 → ℝ
  | ⟨0, _⟩ => 55 / 100
  | ⟨1, _⟩ => 56 / 100
  | ⟨2, _⟩ => 57 / 100

/-- Track 9 exact real parameters matching Astra's `Test 9` stronger construction. -/
noncomputable def t9cs : ℝ := 38 / 100
noncomputable def t9rs : ℝ := Real.sqrt (1 - t9cs ^ 2)
noncomputable def t9g : ℝ := 495 / 1000
noncomputable def t9rg : ℝ := Real.sqrt (1 - t9g ^ 2)
noncomputable def t9alpha : ℝ := t9rg / Real.sqrt 3
noncomputable def t9cD : ℝ := 7 / 10
noncomputable def t9rD : ℝ := Real.sqrt (1 - t9cD ^ 2)
noncomputable def t9ca : ℝ := 61 / 100
noncomputable def t9q (j : Fin 3) : ℝ := Real.sqrt (1 - t9ca ^ 2 - t9p j ^ 2)

/-- Exact vector coordinates in `ℝ^{65}` (`AcuteCoord 8`) for every species of Astra's `Test 9`. -/
noncomputable def t9Vec : Track9Idx → (AcuteCoord 8 → ℝ)
  | .shellBasis i => acuteBasisVec 8 t9cs t9rs (Sum.inr i)
  | .shellBal     => acuteBasisVec 8 t9cs t9rs (Sum.inl ())
  | .shellPole    => acutePole 8
  | .decoyD       => fun
      | Sum.inl () => t9cD
      | Sum.inr k  => t9rD * walsh64 wIdx3 k
  | .guard j sgn  => fun
      | Sum.inl () => t9ca
      | Sum.inr k  => bSign sgn * t9p j * walsh64 (fin3To4 j) k - t9q j * walsh64 wIdx3 k
  | .hidden a b   => fun
      | Sum.inl () => t9g
      | Sum.inr k  => t9alpha * (bSign a * walsh64 wIdx0 k +
                                 bSign b * walsh64 wIdx1 k +
                                 bSign a * bSign b * walsh64 wIdx2 k)

/-- Safe predicate: every species except the 4 hidden tetrahedron vertices. -/
def t9IsSafe : Track9Idx → Bool
  | .hidden _ _ => false
  | _           => true

/-- Exact integer multiplicities in Astra's `Test 9` (`4872` total vectors). -/
def t9Count : Track9Idx → ℕ
  | .decoyD     => 800
  | .hidden _ _ => 1000
  | _           => 1

/-- Exact rational square-root brackets for every parameter in Astra's `Test 9`. -/
theorem t9_param_bounds :
    t9rs ^ 2 = 8556 / 10000 ∧
    t9rg ^ 2 = 30199 / 40000 ∧
    t9alpha ^ 2 = 30199 / 120000 ∧
    t9rD ^ 2 = 51 / 100 ∧
    (9249 / 10000 < t9rs ∧ t9rs < 9250 / 10000) ∧
    (5016 / 10000 < t9alpha ∧ t9alpha < 5017 / 10000) ∧
    (7141 / 10000 < t9rD ∧ t9rD < 7142 / 10000) ∧
    (t9q 0 ^ 2 = 3254 / 10000 ∧ 5704 / 10000 < t9q 0 ∧ t9q 0 < 5705 / 10000) ∧
    (t9q 1 ^ 2 = 3143 / 10000 ∧ 5606 / 10000 < t9q 1 ∧ t9q 1 < 5607 / 10000) ∧
    (t9q 2 ^ 2 = 3030 / 10000 ∧ 5504 / 10000 < t9q 2 ∧ t9q 2 < 5505 / 10000) := by
  have hrs2 : t9rs ^ 2 = 8556 / 10000 := by
    dsimp [t9rs, t9cs]; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hrg2 : t9rg ^ 2 = 30199 / 40000 := by
    dsimp [t9rg, t9g]; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hal2 : t9alpha ^ 2 = 30199 / 120000 := by
    dsimp [t9alpha]; rw [div_pow, hrg2, Real.sq_sqrt (by norm_num)]; norm_num
  have hrD2 : t9rD ^ 2 = 51 / 100 := by
    dsimp [t9rD, t9cD]; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hq02 : t9q 0 ^ 2 = 3254 / 10000 := by
    dsimp [t9q, t9ca, t9p]; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hq12 : t9q 1 ^ 2 = 3143 / 10000 := by
    dsimp [t9q, t9ca, t9p]; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hq22 : t9q 2 ^ 2 = 3030 / 10000 := by
    dsimp [t9q, t9ca, t9p]; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hrs_b : 9249 / 10000 < t9rs ∧ t9rs < 9250 / 10000 :=
    sqrt_bracket (by norm_num) (by norm_num) (by dsimp [t9cs]; norm_num) (by dsimp [t9cs]; norm_num)
  have hal_pos : 0 ≤ t9alpha := by dsimp [t9alpha, t9rg]; positivity
  have hal_b : 5016 / 10000 < t9alpha ∧ t9alpha < 5017 / 10000 := by
    constructor <;> nlinarith only [hal2, hal_pos]
  have hrD_b : 7141 / 10000 < t9rD ∧ t9rD < 7142 / 10000 :=
    sqrt_bracket (by norm_num) (by norm_num) (by dsimp [t9cD]; norm_num) (by dsimp [t9cD]; norm_num)
  have hq0_b : 5704 / 10000 < t9q 0 ∧ t9q 0 < 5705 / 10000 :=
    sqrt_bracket (by norm_num) (by norm_num) (by dsimp [t9ca, t9p]; norm_num) (by dsimp [t9ca, t9p]; norm_num)
  have hq1_b : 5606 / 10000 < t9q 1 ∧ t9q 1 < 5607 / 10000 :=
    sqrt_bracket (by norm_num) (by norm_num) (by dsimp [t9ca, t9p]; norm_num) (by dsimp [t9ca, t9p]; norm_num)
  have hq2_b : 5504 / 10000 < t9q 2 ∧ t9q 2 < 5505 / 10000 :=
    sqrt_bracket (by norm_num) (by norm_num) (by dsimp [t9ca, t9p]; norm_num) (by dsimp [t9ca, t9p]; norm_num)
  exact ⟨hrs2, hrg2, hal2, hrD2, hrs_b, hal_b, hrD_b, ⟨hq02, hq0_b⟩, ⟨hq12, hq1_b⟩, ⟨hq22, hq2_b⟩⟩

/-- Sum split helper over `Track9Idx` into its 6 disjoint species blocks. -/
theorem t9_sum_split {β : Type*} [AddCommMonoid β] (f : Track9Idx → β) :
    ∑ x : Track9Idx, f x =
      (∑ i : Fin (8 ^ 2), f (.shellBasis i)) + (f .shellBal + f .shellPole + f .decoyD) +
      (∑ j : Fin 3, (f (.guard j true) + f (.guard j false))) +
      (f (.hidden true true) + f (.hidden true false) +
       f (.hidden false true) + f (.hidden false false)) := by
  let s1 : Finset Track9Idx := Finset.univ.image Track9Idx.shellBasis
  let s2 : Finset Track9Idx := {Track9Idx.shellBal, Track9Idx.shellPole, Track9Idx.decoyD}
  let s3 : Finset Track9Idx := (Finset.univ : Finset (Fin 3 × Bool)).image fun p => Track9Idx.guard p.1 p.2
  let s4 : Finset Track9Idx := (Finset.univ : Finset (Bool × Bool)).image fun p => Track9Idx.hidden p.1 p.2
  have huniv : (Finset.univ : Finset Track9Idx) = ((s1 ∪ s2) ∪ s3) ∪ s4 := rfl
  have hd12 : Disjoint s1 s2 := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    simp only [s1, s2, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hz1 hz2
    rcases hz1 with ⟨_, rfl⟩; rcases hz2 with h | h | h <;> cases h
  have hd12_3 : Disjoint (s1 ∪ s2) s3 := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    simp only [s1, s2, s3, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Prod.exists] at hz1 hz2
    rcases hz2 with ⟨_, _, rfl⟩
    rcases hz1 with ⟨_, h⟩ | h | h | h <;> cases h
  have hd123_4 : Disjoint ((s1 ∪ s2) ∪ s3) s4 := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    simp only [s1, s2, s3, s4, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Prod.exists] at hz1 hz2
    rcases hz2 with ⟨_, _, rfl⟩
    rcases hz1 with (⟨_, h⟩ | h | h | h) | ⟨_, _, h⟩ <;> cases h
  rw [huniv, Finset.sum_union hd123_4, Finset.sum_union hd12_3, Finset.sum_union hd12]
  have hs1 : ∑ x ∈ s1, f x = ∑ i : Fin (8 ^ 2), f (.shellBasis i) :=
    Finset.sum_image (by intro a _ b _ h; cases h; rfl)
  have hs2 : ∑ x ∈ s2, f x = f .shellBal + f .shellPole + f .decoyD := by
    dsimp [s2]
    have h1 : Track9Idx.shellBal ∉ ({Track9Idx.shellPole, Track9Idx.decoyD} : Finset Track9Idx) := by simp
    have h2 : Track9Idx.shellPole ∉ ({Track9Idx.decoyD} : Finset Track9Idx) := by simp
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton, add_assoc]
  have hs3 : ∑ x ∈ s3, f x = ∑ j : Fin 3, (f (.guard j true) + f (.guard j false)) := by
    rw [Finset.sum_image (by rintro ⟨a1, a2⟩ _ ⟨b1, b2⟩ _ h; cases h; rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => by simp [add_comm]
  have hs4 : ∑ x ∈ s4, f x = f (.hidden true true) + f (.hidden true false) +
      f (.hidden false true) + f (.hidden false false) := by
    rw [Finset.sum_image (by rintro ⟨a1, a2⟩ _ ⟨b1, b2⟩ _ h; cases h; rfl), Fintype.sum_prod_type]
    simp [add_assoc, add_comm]
  rw [hs1, hs2, hs3, hs4]

/-- Every single vector in Astra's Track 9 construction lies on the unit sphere `S^{64}`. -/
theorem t9Vec_unit_norm (x : Track9Idx) : dotR (t9Vec x) (t9Vec x) = 1 := by
  have hb := t9_param_bounds
  rw [dotR_self_eq_sum_sq, Fintype.sum_sum_type, Fintype.sum_unique]
  cases x with
  | shellBasis i =>
      simp only [t9Vec, acuteBasisVec]
      have hsum : ∑ k : Fin (8 ^ 2), (if k = i then t9rs else 0) ^ 2 = t9rs ^ 2 := by
        have hrew : ∀ k : Fin (8 ^ 2), (if k = i then t9rs else 0) ^ 2 = if k = i then t9rs ^ 2 else 0 :=
          fun k => by split_ifs <;> simp
        simp_rw [hrew, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hsum, hb.1]; dsimp [t9cs]; norm_num
  | shellBal =>
      simp only [t9Vec, acuteBasisVec]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num [div_pow, hb.1, t9cs]
  | shellPole =>
      simp [t9Vec, acutePole]
  | decoyD =>
      simp only [t9Vec]
      have hsum : ∑ k : Fin (8 ^ 2), (t9rD * walsh64 wIdx3 k) ^ 2 = t9rD ^ 2 := by
        have hrew : ∀ k : Fin (8 ^ 2), (t9rD * walsh64 wIdx3 k) ^ 2 =
            t9rD ^ 2 * (walsh64 wIdx3 k * walsh64 wIdx3 k) := fun _ => by ring
        simp_rw [hrew, ← Finset.mul_sum, walsh64_dot_self, mul_one]
      rw [hsum, hb.2.2.2.1]; dsimp [t9cD]; norm_num
  | guard j sgn =>
      simp only [t9Vec]
      have hsum : ∑ k : Fin (8 ^ 2),
          (bSign sgn * t9p j * walsh64 (fin3To4 j) k - t9q j * walsh64 wIdx3 k) ^ 2 =
          t9p j ^ 2 + t9q j ^ 2 := by
        have hexp : ∀ k : Fin (8 ^ 2),
            (bSign sgn * t9p j * walsh64 (fin3To4 j) k - t9q j * walsh64 wIdx3 k) ^ 2 =
            (bSign sgn ^ 2 * t9p j ^ 2) * (walsh64 (fin3To4 j) k * walsh64 (fin3To4 j) k) -
            (2 * bSign sgn * t9p j * t9q j) * (walsh64 (fin3To4 j) k * walsh64 wIdx3 k) +
            t9q j ^ 2 * (walsh64 wIdx3 k * walsh64 wIdx3 k) := fun _ => by ring
        simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          walsh64_dot_self, walsh64_dot_ne (fin3To4_ne_wIdx3 j), bSign_sq]
        ring
      rw [hsum]
      fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one]
      · rw [hb.2.2.2.2.2.2.2.1.1]; dsimp [t9ca, t9p]; norm_num
      · rw [hb.2.2.2.2.2.2.2.2.1.1]; dsimp [t9ca, t9p]; norm_num
      · change t9ca ^ 2 + (t9p 2 ^ 2 + t9q 2 ^ 2) = 1
        rw [hb.2.2.2.2.2.2.2.2.2.1]; dsimp [t9ca, t9p]; norm_num
  | hidden a b =>
      simp only [t9Vec]
      have hsum : ∑ k : Fin (8 ^ 2),
          (t9alpha * (bSign a * walsh64 wIdx0 k + bSign b * walsh64 wIdx1 k +
                      bSign a * bSign b * walsh64 wIdx2 k)) ^ 2 = 3 * t9alpha ^ 2 := by
        have hexp : ∀ k : Fin (8 ^ 2),
            (t9alpha * (bSign a * walsh64 wIdx0 k + bSign b * walsh64 wIdx1 k +
                        bSign a * bSign b * walsh64 wIdx2 k)) ^ 2 =
            t9alpha ^ 2 * (
              bSign a ^ 2 * (walsh64 wIdx0 k * walsh64 wIdx0 k) +
              bSign b ^ 2 * (walsh64 wIdx1 k * walsh64 wIdx1 k) +
              (bSign a ^ 2 * bSign b ^ 2) * (walsh64 wIdx2 k * walsh64 wIdx2 k) +
              (2 * bSign a * bSign b) * (walsh64 wIdx0 k * walsh64 wIdx1 k) +
              (2 * bSign a ^ 2 * bSign b) * (walsh64 wIdx0 k * walsh64 wIdx2 k) +
              (2 * bSign a * bSign b ^ 2) * (walsh64 wIdx1 k * walsh64 wIdx2 k)) :=
          fun _ => by ring
        simp_rw [hexp, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
          walsh64_dot_self, walsh64_dot_ne (show wIdx0 ≠ wIdx1 by decide),
          walsh64_dot_ne (show wIdx0 ≠ wIdx2 by decide),
          walsh64_dot_ne (show wIdx1 ≠ wIdx2 by decide), bSign_sq]
        ring
      rw [hsum, hb.2.2.1]; dsimp [t9g]; norm_num

/-- Exact pairwise dot product between hidden tetrahedron vertices:
`+1` when equal, and `g² - α² = -199/30000 < 0` when distinct! -/
theorem t9_hidden_dot (a1 b1 a2 b2 : Bool) :
    dotR (t9Vec (.hidden a1 b1)) (t9Vec (.hidden a2 b2)) =
      if a1 = a2 ∧ b1 = b2 then 1 else -199 / 30000 := by
  have hb := t9_param_bounds
  rw [dotR, Fintype.sum_sum_type, Fintype.sum_unique]
  simp only [t9Vec]
  have hsum : ∑ k : Fin (8 ^ 2),
      (t9alpha * (bSign a1 * walsh64 wIdx0 k + bSign b1 * walsh64 wIdx1 k +
                  bSign a1 * bSign b1 * walsh64 wIdx2 k)) *
      (t9alpha * (bSign a2 * walsh64 wIdx0 k + bSign b2 * walsh64 wIdx1 k +
                  bSign a2 * bSign b2 * walsh64 wIdx2 k)) =
      t9alpha ^ 2 * (bSign a1 * bSign a2 + bSign b1 * bSign b2 +
                     bSign a1 * bSign b1 * bSign a2 * bSign b2) := by
    have hexp : ∀ k : Fin (8 ^ 2),
        (t9alpha * (bSign a1 * walsh64 wIdx0 k + bSign b1 * walsh64 wIdx1 k +
                    bSign a1 * bSign b1 * walsh64 wIdx2 k)) *
        (t9alpha * (bSign a2 * walsh64 wIdx0 k + bSign b2 * walsh64 wIdx1 k +
                    bSign a2 * bSign b2 * walsh64 wIdx2 k)) =
        t9alpha ^ 2 * (
          (bSign a1 * bSign a2) * (walsh64 wIdx0 k * walsh64 wIdx0 k) +
          (bSign b1 * bSign b2) * (walsh64 wIdx1 k * walsh64 wIdx1 k) +
          (bSign a1 * bSign b1 * bSign a2 * bSign b2) * (walsh64 wIdx2 k * walsh64 wIdx2 k) +
          (bSign a1 * bSign b2 + bSign b1 * bSign a2) * (walsh64 wIdx0 k * walsh64 wIdx1 k) +
          (bSign a1 * bSign a2 * bSign b2 + bSign a1 * bSign b1 * bSign a2) *
            (walsh64 wIdx0 k * walsh64 wIdx2 k) +
          (bSign b1 * bSign a2 * bSign b2 + bSign a1 * bSign b1 * bSign b2) *
            (walsh64 wIdx1 k * walsh64 wIdx2 k)) := fun _ => by ring
    simp_rw [hexp, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      walsh64_dot_self, walsh64_dot_ne (show wIdx0 ≠ wIdx1 by decide),
      walsh64_dot_ne (show wIdx0 ≠ wIdx2 by decide),
      walsh64_dot_ne (show wIdx1 ≠ wIdx2 by decide)]
    ring
  rw [hsum, hb.2.2.1]
  cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> norm_num [bSign, t9g]

/-- **Strict Safety of Astra's Track 9 Construction:**
For EVERY safe species `x` (`t9IsSafe x = true`) and EVERY species `y`,
`dotR (t9Vec x) (t9Vec y) > 14 / 1000 > 0`! -/
theorem t9_strict_safety (x y : Track9Idx) (hx : t9IsSafe x = true) :
    (14 / 1000 : ℝ) < dotR (t9Vec x) (t9Vec y) := by
  have hb := t9_param_bounds
  have hrs2 := hb.1
  have hrs_lo := hb.2.2.2.2.1.1; have hrs_hi := hb.2.2.2.2.1.2
  have hal_lo := hb.2.2.2.2.2.1.1; have hal_hi := hb.2.2.2.2.2.1.2
  have hrD_lo := hb.2.2.2.2.2.2.1.1; have hrD_hi := hb.2.2.2.2.2.2.1.2
  have hq_hi : ∀ j : Fin 3, t9q j < 5705 / 10000 := by
    intro j; fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one]
    · exact hb.2.2.2.2.2.2.2.1.2.2
    · linarith only [hb.2.2.2.2.2.2.2.2.1.2.2]
    · change t9q 2 < 5705 / 10000; linarith only [hb.2.2.2.2.2.2.2.2.2.2.2]
  have hq_lo : ∀ j : Fin 3, 5504 / 10000 < t9q j := by
    intro j; fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one]
    · linarith only [hb.2.2.2.2.2.2.2.1.2.1]
    · linarith only [hb.2.2.2.2.2.2.2.2.1.2.1]
    · change 5504 / 10000 < t9q 2; exact hb.2.2.2.2.2.2.2.2.2.2.1
  have hp_hi : ∀ j : Fin 3, t9p j ≤ 57 / 100 := by intro j; fin_cases j <;> norm_num [t9p]
  have hp_lo : ∀ j : Fin 3, 55 / 100 ≤ t9p j := by intro j; fin_cases j <;> norm_num [t9p]
  have hdot_basis : ∀ (i : Fin (8 ^ 2)) (v : AcuteCoord 8 → ℝ),
      dotR (t9Vec (.shellBasis i)) v = t9cs * v (Sum.inl ()) + t9rs * v (Sum.inr i) := by
    intro i v
    rw [dotR, Fintype.sum_sum_type, Fintype.sum_unique]
    simp only [t9Vec, acuteBasisVec]
    have hsum : ∑ k : Fin (8 ^ 2), (if k = i then t9rs else 0) * v (Sum.inr k) = t9rs * v (Sum.inr i) := by
      have hrew : ∀ k : Fin (8 ^ 2), (if k = i then t9rs else 0) * v (Sum.inr k) =
          if k = i then t9rs * v (Sum.inr k) else 0 := fun k => by split_ifs <;> simp
      simp_rw [hrew, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hsum]
  have hdot_bal : ∀ (v : AcuteCoord 8 → ℝ),
      dotR (t9Vec .shellBal) v = t9cs * v (Sum.inl ()) - (t9rs / 8) * ∑ k : Fin (8 ^ 2), v (Sum.inr k) := by
    intro v
    rw [dotR, Fintype.sum_sum_type, Fintype.sum_unique]
    simp only [t9Vec, acuteBasisVec, Nat.cast_ofNat]
    rw [← Finset.mul_sum]; ring
  have hdot_pole : ∀ (v : AcuteCoord 8 → ℝ), dotR (t9Vec .shellPole) v = v (Sum.inl ()) := by
    intro v; rw [dotR, Fintype.sum_sum_type, Fintype.sum_unique]; simp [t9Vec, acutePole]
  have hsum_zero_D : ∑ k : Fin (8 ^ 2), t9Vec .decoyD (Sum.inr k) = 0 := by
    simp only [t9Vec, ← Finset.mul_sum, walsh64_sum_zero, mul_zero]
  have hsum_zero_A : ∀ j sgn, ∑ k : Fin (8 ^ 2), t9Vec (.guard j sgn) (Sum.inr k) = 0 := by
    intro j sgn
    simp only [t9Vec, Finset.sum_sub_distrib, ← Finset.mul_sum, walsh64_sum_zero, mul_zero, sub_zero]
  have hsum_zero_G : ∀ a b, ∑ k : Fin (8 ^ 2), t9Vec (.hidden a b) (Sum.inr k) = 0 := by
    intro a b
    simp only [t9Vec, ← Finset.mul_sum, Finset.sum_add_distrib, walsh64_sum_zero, mul_zero, add_zero]
  have hAD : ∀ (j : Fin 3) (sgn : Bool),
      dotR (t9Vec .decoyD) (t9Vec (.guard j sgn)) = t9cD * t9ca - t9rD * t9q j := by
    intro j sgn
    rw [dotR, Fintype.sum_sum_type, Fintype.sum_unique]; simp only [t9Vec]
    have hsum : ∑ k : Fin (8 ^ 2),
        t9rD * walsh64 wIdx3 k *
        (bSign sgn * t9p j * walsh64 (fin3To4 j) k - t9q j * walsh64 wIdx3 k) = -(t9rD * t9q j) := by
      have hexp : ∀ k : Fin (8 ^ 2),
          t9rD * walsh64 wIdx3 k *
          (bSign sgn * t9p j * walsh64 (fin3To4 j) k - t9q j * walsh64 wIdx3 k) =
          (t9rD * bSign sgn * t9p j) * (walsh64 wIdx3 k * walsh64 (fin3To4 j) k) -
          (t9rD * t9q j) * (walsh64 wIdx3 k * walsh64 wIdx3 k) := fun _ => by ring
      simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum,
        walsh64_dot_ne (Ne.symm (fin3To4_ne_wIdx3 j)), walsh64_dot_self]
      ring
    rw [hsum]; ring
  have hcs_eq : t9cs = 38 / 100 := rfl
  have hcD_eq : t9cD = 7 / 10 := rfl
  have hca_eq : t9ca = 61 / 100 := rfl
  have hg_eq : t9g = 495 / 1000 := rfl
  cases x with
  | hidden a b => simp [t9IsSafe] at hx
  | shellPole =>
      rw [hdot_pole]
      cases y <;> dsimp [t9Vec, acuteBasisVec, acutePole, t9cs, t9cD, t9ca, t9g] <;> norm_num
  | shellBal =>
      rw [hdot_bal]
      cases y with
      | shellBasis i =>
          have hsum : ∑ k : Fin (8 ^ 2), t9Vec (.shellBasis i) (Sum.inr k) = t9rs := by
            simp only [t9Vec, acuteBasisVec, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          rw [hsum]; dsimp [t9Vec, acuteBasisVec]
          nlinarith only [hrs2, hcs_eq]
      | shellBal => rw [← hdot_bal, t9Vec_unit_norm]; norm_num
      | shellPole =>
          simp only [t9Vec, acutePole, Finset.sum_const_zero, mul_zero, sub_zero, t9cs]; norm_num
      | decoyD => rw [hsum_zero_D]; dsimp [t9Vec, t9cs, t9cD]; norm_num
      | guard j sgn => rw [hsum_zero_A]; dsimp [t9Vec, t9cs, t9ca]; norm_num
      | hidden a b => rw [hsum_zero_G]; dsimp [t9Vec, t9cs, t9g]; norm_num
  | shellBasis i =>
      rw [hdot_basis]
      cases y with
      | shellBasis j =>
          dsimp [t9Vec, acuteBasisVec]
          by_cases hij : i = j
          · subst hij; simp only [ite_true]; nlinarith only [hrs2, hcs_eq]
          · simp only [hij, ite_false]; dsimp [t9cs]; norm_num
      | shellBal =>
          dsimp [t9Vec, acuteBasisVec]; nlinarith only [hrs2, hcs_eq]
      | shellPole => dsimp [t9Vec, acutePole, t9cs]; norm_num
      | decoyD =>
          dsimp [t9Vec]
          have hw := abs_le.1 (le_of_eq (walsh64_abs_eq wIdx3 i))
          have h1 : -(t9rD / 8) ≤ t9rD * walsh64 wIdx3 i := by nlinarith only [hrD_lo, hw.1]
          nlinarith only [hrs_hi, hrs_lo, hrD_hi, hrD_lo, h1, hcs_eq, hcD_eq]
      | guard j sgn =>
          dsimp [t9Vec]
          have hw1 := abs_le.1 (le_of_eq (walsh64_abs_eq (fin3To4 j) i))
          have hw2 := abs_le.1 (le_of_eq (walsh64_abs_eq wIdx3 i))
          have h1 : -(t9p j / 8) ≤ bSign sgn * t9p j * walsh64 (fin3To4 j) i := by
            cases sgn
            · simp only [bSign, Bool.false_eq_true, ite_false]; nlinarith only [hp_lo j, hp_hi j, hw1.2]
            · simp only [bSign, ite_true]; nlinarith only [hp_lo j, hp_hi j, hw1.1]
          have h2 : -(t9q j / 8) ≤ -(t9q j * walsh64 wIdx3 i) := by
            nlinarith only [hq_lo j, hq_hi j, hw2.2]
          have hprod : t9rs * (-(t9p j / 8) - t9q j / 8) ≤
              t9rs * (bSign sgn * t9p j * walsh64 (fin3To4 j) i - t9q j * walsh64 wIdx3 i) :=
            mul_le_mul_of_nonneg_left (by linarith only [h1, h2]) (by linarith only [hrs_lo])
          nlinarith only [hrs_hi, hrs_lo, hp_hi j, hq_hi j, hprod, hcs_eq, hca_eq]
      | hidden a b =>
          dsimp [t9Vec]
          have hw0 := abs_le.1 (le_of_eq (walsh64_abs_eq wIdx0 i))
          have hw1 := abs_le.1 (le_of_eq (walsh64_abs_eq wIdx1 i))
          have hw2 := abs_le.1 (le_of_eq (walsh64_abs_eq wIdx2 i))
          have hcomb : -(3 / 8 : ℝ) ≤
              bSign a * walsh64 wIdx0 i + bSign b * walsh64 wIdx1 i +
              bSign a * bSign b * walsh64 wIdx2 i := by
            cases a <;> cases b <;>
              simp only [bSign, ite_true, Bool.false_eq_true, ite_false] <;>
              linarith only [hw0.1, hw0.2, hw1.1, hw1.2, hw2.1, hw2.2]
          have hprod : -(3 / 8 : ℝ) * (t9rs * t9alpha) ≤
              t9rs * (t9alpha * (bSign a * walsh64 wIdx0 i + bSign b * walsh64 wIdx1 i +
                bSign a * bSign b * walsh64 wIdx2 i)) := by
            have h1 := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hcomb (by linarith only [hal_lo])) (by linarith only [hrs_lo])
            convert h1 using 1; ring
          have h0 : wIdx0 = 0 := rfl
          have h1 : wIdx1 = 1 := rfl
          rw [h0, h1] at hprod
          nlinarith only [hrs_hi, hrs_lo, hal_hi, hal_lo, hprod, hcs_eq, hg_eq]
  | decoyD =>
      cases y with
      | shellBasis i =>
          rw [dotR_comm, hdot_basis]; dsimp [t9Vec]
          have hw := abs_le.1 (le_of_eq (walsh64_abs_eq wIdx3 i))
          have h1 : -(t9rD / 8) ≤ t9rD * walsh64 wIdx3 i := by nlinarith only [hrD_lo, hw.1]
          nlinarith only [hrs_hi, hrs_lo, hrD_hi, hrD_lo, h1, hcs_eq, hcD_eq]
      | shellBal =>
          rw [dotR_comm, hdot_bal, hsum_zero_D]; dsimp [t9Vec, t9cs, t9cD]; norm_num
      | shellPole => rw [dotR_comm, hdot_pole]; dsimp [t9Vec, t9cD]; norm_num
      | decoyD => rw [t9Vec_unit_norm]; norm_num
      | guard j sgn =>
          rw [hAD]; nlinarith only [hrD_hi, hrD_lo, hq_hi j, hq_lo j, hcD_eq, hca_eq]
      | hidden a b =>
          rw [dotR, Fintype.sum_sum_type, Fintype.sum_unique]; simp only [t9Vec]
          have hsum : ∑ k : Fin (8 ^ 2),
              t9rD * walsh64 wIdx3 k *
              (t9alpha * (bSign a * walsh64 wIdx0 k + bSign b * walsh64 wIdx1 k +
                          bSign a * bSign b * walsh64 wIdx2 k)) = 0 := by
            have hexp : ∀ k : Fin (8 ^ 2),
                t9rD * walsh64 wIdx3 k *
                (t9alpha * (bSign a * walsh64 wIdx0 k + bSign b * walsh64 wIdx1 k +
                            bSign a * bSign b * walsh64 wIdx2 k)) =
                (t9rD * t9alpha * bSign a) * (walsh64 wIdx3 k * walsh64 wIdx0 k) +
                (t9rD * t9alpha * bSign b) * (walsh64 wIdx3 k * walsh64 wIdx1 k) +
                (t9rD * t9alpha * bSign a * bSign b) * (walsh64 wIdx3 k * walsh64 wIdx2 k) :=
              fun _ => by ring
            simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum,
              walsh64_dot_ne (show wIdx3 ≠ wIdx0 by decide),
              walsh64_dot_ne (show wIdx3 ≠ wIdx1 by decide),
              walsh64_dot_ne (show wIdx3 ≠ wIdx2 by decide)]
            ring
          rw [hsum]; dsimp [t9cD, t9g]; norm_num
  | guard j sgn =>
      cases y with
      | shellBasis i =>
          rw [dotR_comm, hdot_basis]; dsimp [t9Vec]
          have hw1 := abs_le.1 (le_of_eq (walsh64_abs_eq (fin3To4 j) i))
          have hw2 := abs_le.1 (le_of_eq (walsh64_abs_eq wIdx3 i))
          have h1 : -(t9p j / 8) ≤ bSign sgn * t9p j * walsh64 (fin3To4 j) i := by
            cases sgn
            · simp only [bSign, Bool.false_eq_true, ite_false]; nlinarith only [hp_lo j, hp_hi j, hw1.2]
            · simp only [bSign, ite_true]; nlinarith only [hp_lo j, hp_hi j, hw1.1]
          have h2 : -(t9q j / 8) ≤ -(t9q j * walsh64 wIdx3 i) := by
            nlinarith only [hq_lo j, hq_hi j, hw2.2]
          have hprod : t9rs * (-(t9p j / 8) - t9q j / 8) ≤
              t9rs * (bSign sgn * t9p j * walsh64 (fin3To4 j) i - t9q j * walsh64 wIdx3 i) :=
            mul_le_mul_of_nonneg_left (by linarith only [h1, h2]) (by linarith only [hrs_lo])
          nlinarith only [hrs_hi, hrs_lo, hp_hi j, hq_hi j, hprod, hcs_eq, hca_eq]
      | shellBal =>
          rw [dotR_comm, hdot_bal, hsum_zero_A]; dsimp [t9Vec, t9cs, t9ca]; norm_num
      | shellPole => rw [dotR_comm, hdot_pole]; dsimp [t9Vec, t9ca]; norm_num
      | decoyD =>
          rw [dotR_comm, hAD]; nlinarith only [hrD_hi, hrD_lo, hq_hi j, hq_lo j, hcD_eq, hca_eq]
      | guard j' sgn' =>
          rw [dotR, Fintype.sum_sum_type, Fintype.sum_unique]; simp only [t9Vec]
          have hsum : ∑ k : Fin (8 ^ 2),
              (bSign sgn * t9p j * walsh64 (fin3To4 j) k - t9q j * walsh64 wIdx3 k) *
              (bSign sgn' * t9p j' * walsh64 (fin3To4 j') k - t9q j' * walsh64 wIdx3 k) =
              (if j = j' then bSign sgn * bSign sgn' * t9p j * t9p j' else 0) + t9q j * t9q j' := by
            have hexp : ∀ k : Fin (8 ^ 2),
                (bSign sgn * t9p j * walsh64 (fin3To4 j) k - t9q j * walsh64 wIdx3 k) *
                (bSign sgn' * t9p j' * walsh64 (fin3To4 j') k - t9q j' * walsh64 wIdx3 k) =
                (bSign sgn * bSign sgn' * t9p j * t9p j') *
                  (walsh64 (fin3To4 j) k * walsh64 (fin3To4 j') k) -
                (bSign sgn * t9p j * t9q j') * (walsh64 (fin3To4 j) k * walsh64 wIdx3 k) -
                (t9q j * bSign sgn' * t9p j') * (walsh64 wIdx3 k * walsh64 (fin3To4 j') k) +
                (t9q j * t9q j') * (walsh64 wIdx3 k * walsh64 wIdx3 k) := fun _ => by ring
            simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              walsh64_dot_ne (fin3To4_ne_wIdx3 j),
              walsh64_dot_ne (Ne.symm (fin3To4_ne_wIdx3 j')), walsh64_dot_self]
            by_cases hjj : j = j'
            · subst hjj; rw [walsh64_dot_self]; simp
            · have hne : fin3To4 j ≠ fin3To4 j' := fun h => hjj (fin3To4_inj h)
              rw [walsh64_dot_ne hne]; simp [hjj]
          rw [hsum]
          by_cases hjj : j = j'
          · subst hjj; simp only [ite_true]
            cases sgn <;> cases sgn' <;> dsimp [bSign] <;>
              nlinarith only [hp_hi j, hp_lo j, hq_lo j, hca_eq]
          · simp only [hjj, ite_false]
            nlinarith only [hq_lo j, hq_lo j', hca_eq]
      | hidden a b =>
          rw [dotR, Fintype.sum_sum_type, Fintype.sum_unique]; simp only [t9Vec]
          have hsum : ∑ k : Fin (8 ^ 2),
              (bSign sgn * t9p j * walsh64 (fin3To4 j) k - t9q j * walsh64 wIdx3 k) *
              (t9alpha * (bSign a * walsh64 wIdx0 k + bSign b * walsh64 wIdx1 k +
                          bSign a * bSign b * walsh64 wIdx2 k)) =
              t9alpha * bSign sgn * t9p j *
                (match j with
                 | ⟨0, _⟩ => bSign a
                 | ⟨1, _⟩ => bSign b
                 | ⟨2, _⟩ => bSign a * bSign b) := by
            have hexp : ∀ k : Fin (8 ^ 2),
                (bSign sgn * t9p j * walsh64 (fin3To4 j) k - t9q j * walsh64 wIdx3 k) *
                (t9alpha * (bSign a * walsh64 wIdx0 k + bSign b * walsh64 wIdx1 k +
                            bSign a * bSign b * walsh64 wIdx2 k)) =
                (t9alpha * bSign sgn * t9p j * bSign a) * (walsh64 (fin3To4 j) k * walsh64 wIdx0 k) +
                (t9alpha * bSign sgn * t9p j * bSign b) * (walsh64 (fin3To4 j) k * walsh64 wIdx1 k) +
                (t9alpha * bSign sgn * t9p j * bSign a * bSign b) * (walsh64 (fin3To4 j) k * walsh64 wIdx2 k) -
                (t9alpha * t9q j * bSign a) * (walsh64 wIdx3 k * walsh64 wIdx0 k) -
                (t9alpha * t9q j * bSign b) * (walsh64 wIdx3 k * walsh64 wIdx1 k) -
                (t9alpha * t9q j * bSign a * bSign b) * (walsh64 wIdx3 k * walsh64 wIdx2 k) :=
              fun _ => by ring
            simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
              walsh64_dot_ne (show wIdx3 ≠ wIdx0 by decide),
              walsh64_dot_ne (show wIdx3 ≠ wIdx1 by decide),
              walsh64_dot_ne (show wIdx3 ≠ wIdx2 by decide)]
            fin_cases j
            · simp only [fin3To4, walsh64_dot_self, walsh64_dot_ne (show wIdx0 ≠ wIdx1 by decide),
                walsh64_dot_ne (show wIdx0 ≠ wIdx2 by decide)]; ring
            · simp only [fin3To4, walsh64_dot_self, walsh64_dot_ne (show wIdx1 ≠ wIdx0 by decide),
                walsh64_dot_ne (show wIdx1 ≠ wIdx2 by decide)]; ring
            · simp only [fin3To4, walsh64_dot_self, walsh64_dot_ne (show wIdx2 ≠ wIdx0 by decide),
                walsh64_dot_ne (show wIdx2 ≠ wIdx1 by decide)]; ring
          rw [hsum]
          have hpj := hp_hi j; have hpjl := hp_lo j
          fin_cases j <;> cases sgn <;> cases a <;> cases b <;> dsimp [bSign, t9p] <;>
            nlinarith only [hal_hi, hal_lo, hca_eq, hg_eq]

/-- **Exact Negative Pair Mass (`> 50.55%`) of Astra's Track 9 Multiset:**
Total multiplicity `N = 4872`, negative ordered pairs `12,000,000`, ratio `> 5055 / 10000 > 1/2`. -/
theorem t9_neg_fraction_gt_half :
    let N : ℕ := ∑ x : Track9Idx, t9Count x
    let negPairs : ℕ := ∑ x : Track9Idx, ∑ y : Track9Idx,
      if dotR (t9Vec x) (t9Vec y) < 0 then t9Count x * t9Count y else 0
    N = 4872 ∧ negPairs = 12000000 ∧
      (5055 / 10000 : ℝ) < (negPairs : ℝ) / ((N : ℝ) ^ 2) := by
  intro N negPairs
  have hN : N = 4872 := by
    dsimp [N]; rw [t9_sum_split]
    simp [t9Count]
  have hinner : ∀ x : Track9Idx,
      (∑ y : Track9Idx, if dotR (t9Vec x) (t9Vec y) < 0 then t9Count x * t9Count y else 0) =
      match x with
      | .hidden _ _ => 3000000
      | _           => 0 := by
    intro x
    by_cases hxs : t9IsSafe x = true
    · have hzero : ∀ y : Track9Idx,
          (if dotR (t9Vec x) (t9Vec y) < 0 then t9Count x * t9Count y else 0) = 0 := fun y => by
        have hs := t9_strict_safety x y hxs
        have hnot : ¬(dotR (t9Vec x) (t9Vec y) < 0) := by linarith
        simp [hnot]
      rw [Finset.sum_eq_zero fun y _ => hzero y]
      cases x with
      | hidden _ _ => simp [t9IsSafe] at hxs
      | _ => rfl
    · cases x with
      | hidden a1 b1 =>
          rw [t9_sum_split]
          have hsafe0 : ∀ y : Track9Idx, t9IsSafe y = true →
              (if dotR (t9Vec (.hidden a1 b1)) (t9Vec y) < 0 then t9Count (.hidden a1 b1) * t9Count y else 0) = 0 := by
            intro y hy
            have hs := t9_strict_safety y (.hidden a1 b1) hy
            rw [dotR_comm] at hs
            have hnot : ¬(dotR (t9Vec (.hidden a1 b1)) (t9Vec y) < 0) := by linarith
            simp [hnot]
          have hS0 : ∑ i : Fin (8 ^ 2),
              (if dotR (t9Vec (.hidden a1 b1)) (t9Vec (.shellBasis i)) < 0
               then t9Count (.hidden a1 b1) * t9Count (.shellBasis i) else 0) = 0 :=
            Finset.sum_eq_zero fun i _ => hsafe0 (.shellBasis i) rfl
          have hG0 : ∑ j : Fin 3,
              ((if dotR (t9Vec (.hidden a1 b1)) (t9Vec (.guard j true)) < 0
                then t9Count (.hidden a1 b1) * t9Count (.guard j true) else 0) +
               (if dotR (t9Vec (.hidden a1 b1)) (t9Vec (.guard j false)) < 0
                then t9Count (.hidden a1 b1) * t9Count (.guard j false) else 0)) = 0 :=
            Finset.sum_eq_zero fun j _ => by
              rw [hsafe0 (.guard j true) rfl, hsafe0 (.guard j false) rfl, add_zero]
          rw [hS0, hsafe0 .shellBal rfl, hsafe0 .shellPole rfl, hsafe0 .decoyD rfl, hG0]
          simp only [t9_hidden_dot, t9Count]
          cases a1 <;> cases b1 <;> norm_num
      | _ => simp [t9IsSafe] at hxs
  have hneg : negPairs = 12000000 := by
    dsimp [negPairs]
    simp_rw [hinner]
    rw [t9_sum_split]
    simp
  refine ⟨hN, hneg, ?_⟩
  rw [hN, hneg]; norm_num

/-- **Strict Origin-MVEE & Affine-MVEE Interiority of Astra's Track 9 Construction:**
Every hidden tetrahedron vertex, every guard `A_j^±`, and `D` sits strictly inside BOTH:
* Origin-MVEE of the 65-point shell basis (`< 93/100 < 1`, north pole `< 18/100 < 1`);
* Affine-MVEE of the 66-point shell + pole simplex (`< 94/100 < 1`)! -/
theorem t9_both_mvee_strict_interior :
    let S0 := acuteBasisMat 8 t9cs t9rs
    let Saff := acuteAffineMat 8 t9cs t9rs
    let H0 := (S0⁻¹)ᵀ * S0⁻¹
    let Haff := (Saff⁻¹)ᵀ * Saff⁻¹
    IsUnit S0.det ∧ IsUnit Saff.det ∧
    (∀ x : Track9Idx,
      (∀ i, x ≠ .shellBasis i) → x ≠ .shellBal →
      t9Vec x ⬝ᵥ (H0 *ᵥ t9Vec x) < 93 / 100) ∧
    (∀ x : Track9Idx,
      (∀ i, x ≠ .shellBasis i) → x ≠ .shellBal → x ≠ .shellPole →
      let xLift : Unit ⊕ AcuteCoord 8 → ℝ := fun
        | Sum.inl () => 1
        | Sum.inr c  => t9Vec x c
      xLift ⬝ᵥ (Haff *ᵥ xLift) < 94 / 100) := by
  intro S0 Saff H0 Haff
  have hb := t9_param_bounds
  have hcs_pos : 0 < t9cs := by dsimp [t9cs]; norm_num
  have hcs_lt1 : t9cs < 1 := by dsimp [t9cs]; norm_num
  have hrs_pos : 0 < t9rs := by linarith [hb.2.2.2.2.1.1]
  have horig := acute_origin_mvee_exact (m := 8) (by omega) hcs_pos hrs_pos
  have haff := acute_affine_mvee_exact (m := 8) (by omega) hcs_lt1 hrs_pos
  have hhoriz_sq : ∀ x : Track9Idx,
      ∑ k : Fin (8 ^ 2), t9Vec x (Sum.inr k) ^ 2 = 1 - t9Vec x (Sum.inl ()) ^ 2 := by
    intro x
    have hu := t9Vec_unit_norm x
    rw [dotR_self_eq_sum_sq, Fintype.sum_sum_type, Fintype.sum_unique] at hu
    linarith
  have hzero_sum : ∀ x : Track9Idx,
      (∀ i, x ≠ .shellBasis i) → x ≠ .shellBal → ∑ k : Fin (8 ^ 2), t9Vec x (Sum.inr k) = 0 := by
    intro x h1 h2
    cases x with
    | shellBasis i => exact False.elim (h1 i rfl)
    | shellBal => exact False.elim (h2 rfl)
    | shellPole => simp [t9Vec, acutePole]
    | decoyD => simp only [t9Vec, ← Finset.mul_sum, walsh64_sum_zero, mul_zero]
    | guard j sgn =>
        simp only [t9Vec, Finset.sum_sub_distrib, ← Finset.mul_sum, walsh64_sum_zero, mul_zero, sub_zero]
    | hidden a b =>
        simp only [t9Vec, ← Finset.mul_sum, Finset.sum_add_distrib, walsh64_sum_zero, mul_zero, add_zero]
  refine ⟨horig.1, haff.1, ?_, ?_⟩
  · intro x h1 h2
    have hz := hzero_sum x h1 h2
    have hformula := horig.2 (t9Vec x (Sum.inl ())) (fun k => t9Vec x (Sum.inr k)) hz
    dsimp only at hformula
    have hEq := Eq.trans
      (congrArg (fun v => v ⬝ᵥ ((acuteBasisMat 8 t9cs t9rs)⁻¹ᵀ * (acuteBasisMat 8 t9cs t9rs)⁻¹) *ᵥ v)
        (show t9Vec x = _ by ext c; rcases c with ⟨⟩ | k <;> rfl))
      hformula
    dsimp only [H0, S0]
    rw [hEq, hhoriz_sq x, hb.1]
    cases x with
    | shellBasis i => exact False.elim (h1 i rfl)
    | shellBal => exact False.elim (h2 rfl)
    | shellPole => dsimp [t9Vec, acutePole, t9cs]; norm_num
    | decoyD => dsimp [t9Vec, t9cD, t9cs]; norm_num
    | guard j sgn => dsimp [t9Vec, t9ca, t9cs]; norm_num
    | hidden a b => dsimp [t9Vec, t9g, t9cs]; norm_num
  · intro x h1 h2 h3 xLift
    have hz := hzero_sum x h1 h2
    have hformula := haff.2 (t9Vec x (Sum.inl ())) (fun k => t9Vec x (Sum.inr k)) hz
    dsimp only at hformula
    have hEq := Eq.trans
      (congrArg (fun v => v ⬝ᵥ ((acuteAffineMat 8 t9cs t9rs)⁻¹ᵀ * (acuteAffineMat 8 t9cs t9rs)⁻¹) *ᵥ v)
        (show xLift = _ by ext c; rcases c with ⟨⟩ | (⟨⟩ | k) <;> rfl))
      hformula
    dsimp only [Haff, Saff]
    rw [hEq, hhoriz_sq x, hb.1]
    cases x with
    | shellBasis i => exact False.elim (h1 i rfl)
    | shellBal => exact False.elim (h2 rfl)
    | shellPole => exact False.elim (h3 rfl)
    | decoyD => dsimp [t9Vec, t9cD, t9cs]; norm_num
    | guard j sgn => dsimp [t9Vec, t9ca, t9cs]; norm_num
    | hidden a b => dsimp [t9Vec, t9g, t9cs]; norm_num

/-- **True Affine-MVEE Volume Optimality & Strict Interiority for Astra's `Test 9` in `ℝ^{65}`:**
Instantiates `mvee_affine_simplex_exact_optimality` directly on the 66-point shell simplex
`S ⊂ ℝ^{65}`:
1. `A₀.PosDef` defines a genuine nondegenerate ellipsoid `{x : (x - c₀)ᵀ A₀ (x - c₀) ≤ 1}` in `ℝ^{65}`;
2. Every shell vertex hits `(s - c₀)ᵀ A₀ (s - c₀) = 1`;
3. For EVERY positive definite `A` and center `c ∈ ℝ^{65}` enclosing all 66 shell points, `A.det ≤ A₀.det`;
4. Every non-shell point (`D`, all 6 guards `A_j^±`, all 4 hidden vertices `G`) satisfies
   `(t9Vec x - c₀)ᵀ A₀ (t9Vec x - c₀) < 94 / 100 < 1`! -/
theorem t9_affine_mvee_volume_optimal_and_interior :
    let s : Unit ⊕ AcuteCoord 8 → (AcuteCoord 8 → ℝ) := fun j i => acuteAffineMat 8 t9cs t9rs (Sum.inr i) j
    let d : ℝ := (Fintype.card (AcuteCoord 8) : ℝ)
    let Haff := (acuteAffineMat 8 t9cs t9rs)⁻¹ᵀ * (acuteAffineMat 8 t9cs t9rs)⁻¹
    let c₀ : AcuteCoord 8 → ℝ := fun i => (1 / (d + 1)) * ∑ j : Unit ⊕ AcuteCoord 8, s j i
    let A₀ : Matrix (AcuteCoord 8) (AcuteCoord 8) ℝ :=
      ((d + 1) / d) • Haff.submatrix Sum.inr Sum.inr
    A₀.PosDef ∧
    (∀ j : Unit ⊕ AcuteCoord 8, (s j - c₀) ⬝ᵥ (A₀ *ᵥ (s j - c₀)) = 1) ∧
    (∀ (A : Matrix (AcuteCoord 8) (AcuteCoord 8) ℝ) (c : AcuteCoord 8 → ℝ), A.PosDef →
      (∀ j : Unit ⊕ AcuteCoord 8, (s j - c) ⬝ᵥ (A *ᵥ (s j - c)) ≤ 1) → A.det ≤ A₀.det) ∧
    (∀ x : Track9Idx,
      (∀ i, x ≠ .shellBasis i) → x ≠ .shellBal → x ≠ .shellPole →
      (t9Vec x - c₀) ⬝ᵥ (A₀ *ᵥ (t9Vec x - c₀)) < 94 / 100) := by
  intro s d Haff c₀ A₀
  have hboth := t9_both_mvee_strict_interior
  have hopt := mvee_affine_simplex_exact_optimality (acuteAffineMat 8 t9cs t9rs) (fun _ => rfl) hboth.2.1
  refine ⟨hopt.1, hopt.2.2.1, hopt.2.2.2, ?_⟩
  intro x h1 h2 h3
  have hmah := hopt.2.1 (t9Vec x)
  have hlift := hboth.2.2.2 x h1 h2 h3
  have hd_pos : (0 : ℝ) < d := by dsimp [d]; exact_mod_cast (Fintype.card_pos (α := AcuteCoord 8))
  dsimp only at hmah hlift
  rw [hmah]
  have hscale : ((d + 1) / d) * (94 / 100 : ℝ) - 1 / d < 94 / 100 := by
    have hdiff : 94 / 100 - (((d + 1) / d) * (94 / 100 : ℝ) - 1 / d) = (6 / 100 : ℝ) / d := by
      field_simp [hd_pos.ne']; ring
    have hpos : 0 < (6 / 100 : ℝ) / d := by positivity
    linarith
  have hmul : ((d + 1) / d) * _ < ((d + 1) / d) * (94 / 100 : ℝ) :=
    mul_lt_mul_of_pos_left hlift (by positivity)
  exact lt_trans (sub_lt_sub_right hmul _) hscale

/-! ### Part 1C. Uncentered Gram Spectrum, Schur Isolation, All-Real-Mean-Tilt Barrier & Pole Escape -/

/-- Lifted Walsh basis vector `(0, walsh64 k) ∈ ℝ^{65}`. -/
noncomputable def t9LiftedWalsh (k : Fin 4) : AcuteCoord 8 → ℝ
  | Sum.inl () => 0
  | Sum.inr i  => walsh64 k i

/-- Uncentered Gram operator `G_t9 *ᵥ v = ∑ x, t9Count x * ⟨t9Vec x, v⟩ * t9Vec x`. -/
noncomputable def t9GramMulVec (v : AcuteCoord 8 → ℝ) : AcuteCoord 8 → ℝ :=
  fun c => ∑ x : Track9Idx, (t9Count x : ℝ) * dotR (t9Vec x) v * t9Vec x c

/-- Unnormalized mean vector `M = ∑ x, t9Count x * t9Vec x ∈ ℝ^{65}`. -/
noncomputable def t9MeanVec : AcuteCoord 8 → ℝ :=
  fun c => ∑ x : Track9Idx, (t9Count x : ℝ) * t9Vec x c

/-- Exact Walsh eigenvalues `λ_j = r_s² + 4000 α² + 2 p_j²` for `j ∈ {0, 1, 2}`. -/
noncomputable def t9WalshEig (j : Fin 3) : ℝ :=
  t9rs ^ 2 + 4000 * t9alpha ^ 2 + 2 * t9p j ^ 2

/-- Helper: dot product of every `t9Vec x` with `t9LiftedWalsh k`. -/
theorem t9_dot_liftedWalsh (k : Fin 4) :
    (∀ i : Fin (8 ^ 2), dotR (t9Vec (.shellBasis i)) (t9LiftedWalsh k) = t9rs * walsh64 k i) ∧
    dotR (t9Vec .shellBal) (t9LiftedWalsh k) = 0 ∧
    dotR (t9Vec .shellPole) (t9LiftedWalsh k) = 0 ∧
    dotR (t9Vec .decoyD) (t9LiftedWalsh k) = (if k = wIdx3 then t9rD else 0) ∧
    (∀ (j : Fin 3) (sgn : Bool),
      dotR (t9Vec (.guard j sgn)) (t9LiftedWalsh k) =
        (if k = fin3To4 j then bSign sgn * t9p j else 0) -
        (if k = wIdx3 then t9q j else 0)) ∧
    (∀ a b : Bool,
      dotR (t9Vec (.hidden a b)) (t9LiftedWalsh k) =
        t9alpha * (if k = wIdx0 then bSign a
                   else if k = wIdx1 then bSign b
                   else if k = wIdx2 then bSign a * bSign b
                   else 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [dotR, Fintype.sum_sum_type, Fintype.sum_unique]
    simp only [t9Vec, acuteBasisVec, t9LiftedWalsh, mul_zero, zero_add]
    have hrew : ∀ m : Fin (8 ^ 2), (if m = i then t9rs else 0) * walsh64 k m =
        if m = i then t9rs * walsh64 k m else 0 := fun m => by split_ifs <;> simp
    simp_rw [hrew, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · rw [dotR, Fintype.sum_sum_type, Fintype.sum_unique]
    simp only [t9Vec, acuteBasisVec, t9LiftedWalsh, mul_zero, zero_add]
    rw [← Finset.mul_sum, walsh64_sum_zero, mul_zero]
  · rw [dotR, Fintype.sum_sum_type, Fintype.sum_unique]; simp [t9Vec, acutePole, t9LiftedWalsh]
  · rw [dotR, Fintype.sum_sum_type, Fintype.sum_unique]
    simp only [t9Vec, t9LiftedWalsh, mul_zero, zero_add]
    have h : ∑ m : Fin (8 ^ 2), t9rD * walsh64 wIdx3 m * walsh64 k m =
        t9rD * dotR (walsh64 wIdx3) (walsh64 k) := by
      dsimp [dotR]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [h, walsh64_orthonormal]
    by_cases hk : k = wIdx3
    · subst hk; simp
    · simp [hk, Ne.symm hk]
  · intro j sgn
    rw [dotR, Fintype.sum_sum_type, Fintype.sum_unique]
    simp only [t9Vec, t9LiftedWalsh, mul_zero, zero_add]
    have h : ∑ m : Fin (8 ^ 2),
        (bSign sgn * t9p j * walsh64 (fin3To4 j) m - t9q j * walsh64 wIdx3 m) * walsh64 k m =
        bSign sgn * t9p j * dotR (walsh64 (fin3To4 j)) (walsh64 k) -
        t9q j * dotR (walsh64 wIdx3) (walsh64 k) := by
      dsimp [dotR]
      simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring
    rw [h, walsh64_orthonormal, walsh64_orthonormal]
    by_cases h1 : k = fin3To4 j
    · subst h1
      have hne : wIdx3 ≠ fin3To4 j := Ne.symm (fin3To4_ne_wIdx3 j)
      simp [hne, Ne.symm hne]
    · by_cases h2 : k = wIdx3
      · subst h2; simp [h1, Ne.symm h1]
      · simp [h1, Ne.symm h1, h2, Ne.symm h2]
  · intro a b
    rw [dotR, Fintype.sum_sum_type, Fintype.sum_unique]
    simp only [t9Vec, t9LiftedWalsh, mul_zero, zero_add]
    have h : ∑ m : Fin (8 ^ 2),
        t9alpha * (bSign a * walsh64 wIdx0 m + bSign b * walsh64 wIdx1 m +
                   bSign a * bSign b * walsh64 wIdx2 m) * walsh64 k m =
        t9alpha * (bSign a * dotR (walsh64 wIdx0) (walsh64 k) +
                   bSign b * dotR (walsh64 wIdx1) (walsh64 k) +
                   bSign a * bSign b * dotR (walsh64 wIdx2) (walsh64 k)) := by
      dsimp [dotR]
      simp_rw [mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring
      · refine Finset.sum_congr rfl fun _ _ => by ring
    rw [h, walsh64_orthonormal, walsh64_orthonormal, walsh64_orthonormal]
    fin_cases k <;> simp [wIdx0, wIdx1, wIdx2]

/-- **Exact Eigenvector & Spectral Isolation Theorem for Astra's Track 9 Gram Matrix:**
1. Each of the 3 lifted Walsh directions `e_j := (0, h_{j+1})` (`j = 0, 1, 2`) is an EXACT unit
   eigenvector of `t9GramMulVec` with strictly distinct eigenvalues `1008 < λ₀ < λ₁ < λ₂ < 1009`.
2. **Universal Eigenbasis Dichotomy:** EVERY unit eigenvector `e` of `t9GramMulVec` (in ANY
   orthonormal eigenbasis!) either equals `± e_j` for some `j ∈ {0, 1, 2}` OR lies strictly
   inside `W = {e₀, e₁, e₂}⊥`! -/
theorem t9_gram_spectrum_and_dichotomy :
    (∀ j : Fin 3,
      dotR (t9LiftedWalsh (fin3To4 j)) (t9LiftedWalsh (fin3To4 j)) = 1 ∧
      t9GramMulVec (t9LiftedWalsh (fin3To4 j)) = t9WalshEig j • t9LiftedWalsh (fin3To4 j)) ∧
    (1008 < t9WalshEig ⟨0, by decide⟩ ∧
     t9WalshEig ⟨0, by decide⟩ < t9WalshEig ⟨1, by decide⟩ ∧
     t9WalshEig ⟨1, by decide⟩ < t9WalshEig ⟨2, by decide⟩ ∧
     t9WalshEig ⟨2, by decide⟩ < 1009) ∧
    (∀ (v : AcuteCoord 8 → ℝ) (lam : ℝ),
      dotR v v = 1 → t9GramMulVec v = lam • v →
      (∃ j : Fin 3, v = t9LiftedWalsh (fin3To4 j) ∨ v = -t9LiftedWalsh (fin3To4 j)) ∨
      (∀ j : Fin 3, dotR v (t9LiftedWalsh (fin3To4 j)) = 0)) := by
  have hb := t9_param_bounds
  have heig : ∀ j : Fin 3,
      dotR (t9LiftedWalsh (fin3To4 j)) (t9LiftedWalsh (fin3To4 j)) = 1 ∧
      t9GramMulVec (t9LiftedWalsh (fin3To4 j)) = t9WalshEig j • t9LiftedWalsh (fin3To4 j) := by
    intro j
    have hdw := t9_dot_liftedWalsh (fin3To4 j)
    have hj3 := fin3To4_ne_wIdx3 j
    constructor
    · rw [dotR, Fintype.sum_sum_type, Fintype.sum_unique]
      simp only [t9LiftedWalsh, mul_zero, zero_add]; exact walsh64_dot_self (fin3To4 j)
    · ext c
      dsimp [t9GramMulVec, Pi.smul_apply, smul_eq_mul]
      rw [t9_sum_split]
      simp only [hdw.1, hdw.2.1, hdw.2.2.1, hdw.2.2.2.1, hdw.2.2.2.2.1, hdw.2.2.2.2.2,
        hj3, ite_false, mul_zero, zero_mul, sub_zero, add_zero, t9Count, Nat.cast_one, one_mul]
      have hg_sum : ∑ j' : Fin 3,
          ((if fin3To4 j = fin3To4 j' then bSign true * t9p j' else 0) * t9Vec (.guard j' true) c +
           (if fin3To4 j = fin3To4 j' then bSign false * t9p j' else 0) * t9Vec (.guard j' false) c) =
          t9p j * (t9Vec (.guard j true) c - t9Vec (.guard j false) c) := by
        have hrew : ∀ j' : Fin 3,
            ((if fin3To4 j = fin3To4 j' then bSign true * t9p j' else 0) * t9Vec (.guard j' true) c +
             (if fin3To4 j = fin3To4 j' then bSign false * t9p j' else 0) * t9Vec (.guard j' false) c) =
            if j' = j then t9p j * (t9Vec (.guard j true) c - t9Vec (.guard j false) c) else 0 := by
          intro j'; by_cases hjj : j' = j
          · subst hjj; simp [bSign]; ring
          · have hne : fin3To4 j ≠ fin3To4 j' := fun h => hjj (fin3To4_inj h).symm
            simp [hne, hjj]
        simp_rw [hrew, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hg_sum]
      rcases c with ⟨⟩ | m
      · simp only [t9Vec, acuteBasisVec, t9LiftedWalsh, mul_zero]
        have hS0 : ∑ i : Fin (8 ^ 2), t9rs * walsh64 (fin3To4 j) i * t9cs = 0 := by
          have : ∑ i : Fin (8 ^ 2), t9rs * walsh64 (fin3To4 j) i * t9cs =
              (t9rs * t9cs) * ∑ i : Fin (8 ^ 2), walsh64 (fin3To4 j) i := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          rw [this, walsh64_sum_zero, mul_zero]
        rw [hS0]; fin_cases j <;> simp [fin3To4, bSign]
      · simp only [t9Vec, acuteBasisVec, t9LiftedWalsh]
        have hS : ∑ i : Fin (8 ^ 2), t9rs * walsh64 (fin3To4 j) i * (if m = i then t9rs else 0) =
            t9rs ^ 2 * walsh64 (fin3To4 j) m := by
          have hrew : ∀ i : Fin (8 ^ 2),
              t9rs * walsh64 (fin3To4 j) i * (if m = i then t9rs else 0) =
              if i = m then t9rs ^ 2 * walsh64 (fin3To4 j) i else 0 := by
            intro i; by_cases hi : i = m
            · subst hi; simp [sq]; ring
            · simp [hi, Ne.symm hi]
          simp_rw [hrew, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [hS]; dsimp [t9WalshEig]
        fin_cases j <;> simp [fin3To4, bSign] <;> ring
  have hsep : 1008 < t9WalshEig ⟨0, by decide⟩ ∧
      t9WalshEig ⟨0, by decide⟩ < t9WalshEig ⟨1, by decide⟩ ∧
      t9WalshEig ⟨1, by decide⟩ < t9WalshEig ⟨2, by decide⟩ ∧
      t9WalshEig ⟨2, by decide⟩ < 1009 := by
    dsimp [t9WalshEig, t9p]; rw [hb.1, hb.2.2.1]; norm_num
  have hsym : ∀ u v : AcuteCoord 8 → ℝ, dotR u (t9GramMulVec v) = dotR (t9GramMulVec u) v := by
    intro u v
    have hL : dotR u (t9GramMulVec v) =
        ∑ x : Track9Idx, (t9Count x : ℝ) * dotR (t9Vec x) v * dotR (t9Vec x) u := by
      change ∑ i : AcuteCoord 8, u i *
          (∑ x : Track9Idx, (t9Count x : ℝ) * dotR (t9Vec x) v * t9Vec x i) = _
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      change ∑ i : AcuteCoord 8, u i * ((t9Count x : ℝ) * dotR (t9Vec x) v * t9Vec x i) =
          (t9Count x : ℝ) * dotR (t9Vec x) v * ∑ i : AcuteCoord 8, t9Vec x i * u i
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    have hR : dotR (t9GramMulVec u) v =
        ∑ x : Track9Idx, (t9Count x : ℝ) * dotR (t9Vec x) u * dotR (t9Vec x) v := by
      change ∑ i : AcuteCoord 8,
          (∑ x : Track9Idx, (t9Count x : ℝ) * dotR (t9Vec x) u * t9Vec x i) * v i = _
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      change ∑ i : AcuteCoord 8, (t9Count x : ℝ) * dotR (t9Vec x) u * t9Vec x i * v i =
          (t9Count x : ℝ) * dotR (t9Vec x) u * ∑ i : AcuteCoord 8, t9Vec x i * v i
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hL, hR]; refine Finset.sum_congr rfl fun _ _ => by ring
  have hquad_form : ∀ u : AcuteCoord 8 → ℝ,
      dotR u (t9GramMulVec u) = ∑ x : Track9Idx, (t9Count x : ℝ) * (dotR (t9Vec x) u) ^ 2 := by
    intro u
    change ∑ i : AcuteCoord 8, u i *
        (∑ x : Track9Idx, (t9Count x : ℝ) * dotR (t9Vec x) u * t9Vec x i) = _
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    calc ∑ i : AcuteCoord 8, u i * ((t9Count x : ℝ) * dotR (t9Vec x) u * t9Vec x i)
        = (t9Count x : ℝ) * dotR (t9Vec x) u * ∑ i : AcuteCoord 8, t9Vec x i * u i := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ = (t9Count x : ℝ) * (dotR (t9Vec x) u) ^ 2 := by
            change (t9Count x : ℝ) * dotR (t9Vec x) u * dotR (t9Vec x) u = _
            ring
  -- Schur-complement spectral isolation on `W = {e₀, e₁, e₂}⊥`:
  have hschur : ∀ (w : AcuteCoord 8 → ℝ) (lam : ℝ),
      (∀ j : Fin 3, dotR w (t9LiftedWalsh (fin3To4 j)) = 0) →
      t9GramMulVec w = lam • w →
      1000 ≤ lam → lam ≤ 1100 → w = 0 := by
    intro w lam hwW hGw hlam_lo hlam_hi
    set w0 : ℝ := w (Sum.inl ())
    let wp : AcuteCoord 8 → ℝ := fun
      | Sum.inl () => 0
      | Sum.inr k  => w (Sum.inr k)
    have hweq : w = w0 • acutePole 8 + wp := by
      ext c; rcases c with ⟨⟩ | k <;> simp [w0, wp, acutePole]
    have hGsplit : t9GramMulVec w = w0 • t9GramMulVec (acutePole 8) + t9GramMulVec wp := by
      ext c; dsimp [t9GramMulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hweq, dotR_add_right, dotR_smul_right]; ring
    have htop : w0 * dotR (acutePole 8) (t9GramMulVec wp) =
        (lam - dotR (acutePole 8) (t9GramMulVec (acutePole 8))) * w0 ^ 2 := by
      have h1 : dotR (acutePole 8) (t9GramMulVec w) = lam * w0 := by
        rw [hGw, dotR_smul_right]
        have hp : dotR (acutePole 8) w = w0 := by
          rw [dotR, Fintype.sum_sum_type, Fintype.sum_unique]; simp [acutePole, w0]
        rw [hp]
      rw [hGsplit, dotR_add_right, dotR_smul_right] at h1
      have hm := congrArg (w0 * ·) h1
      linarith
    have hbot : w0 * dotR (acutePole 8) (t9GramMulVec wp) =
        lam * dotR wp wp - dotR wp (t9GramMulVec wp) := by
      have h1 : dotR wp (t9GramMulVec w) = lam * dotR wp wp := by
        rw [hGw, dotR_smul_right]
        have hpw : dotR wp w = dotR wp wp := by
          rw [hweq, dotR_add_right, dotR_smul_right]
          have h0 : dotR wp (acutePole 8) = 0 := by
            rw [dotR, Fintype.sum_sum_type, Fintype.sum_unique]; simp [wp, acutePole]
          rw [h0, mul_zero, zero_add]
        rw [hpw]
      rw [hGsplit, dotR_add_right, dotR_smul_right, hsym wp (acutePole 8),
        dotR_comm (t9GramMulVec wp)] at h1
      linarith
    have ha_ge : 1380 < dotR (acutePole 8) (t9GramMulVec (acutePole 8)) := by
      rw [hquad_form, t9_sum_split]
      have hd : ∀ x : Track9Idx, dotR (t9Vec x) (acutePole 8) = t9Vec x (Sum.inl ()) := by
        intro x; rw [dotR, Fintype.sum_sum_type, Fintype.sum_unique]; simp [acutePole]
      simp_rw [hd, t9Count]
      dsimp [t9Vec, acuteBasisVec, acutePole, t9cs, t9cD, t9ca, t9g]
      norm_num [Finset.sum_const]
    have hwp_sq : ∑ k : Fin (8 ^ 2), wp (Sum.inr k) ^ 2 = dotR wp wp := by
      symm
      rw [dotR, Fintype.sum_sum_type, Fintype.sum_unique]
      simp only [wp, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun k _ => (sq (w (Sum.inr k))).symm
    have hC_le : dotR wp (t9GramMulVec wp) ≤ 420 * dotR wp wp := by
      rw [hquad_form, t9_sum_split]
      have hwp_h : ∀ j : Fin 3, ∑ k : Fin (8 ^ 2), walsh64 (fin3To4 j) k * wp (Sum.inr k) = 0 := by
        intro j
        have hj := hwW j
        rw [dotR, Fintype.sum_sum_type, Fintype.sum_unique] at hj
        simp only [t9LiftedWalsh, mul_zero, zero_add] at hj
        simpa [wp, mul_comm] using hj
      have hS_sum : ∑ i : Fin (8 ^ 2), (t9Count (.shellBasis i) : ℝ) * (dotR (t9Vec (.shellBasis i)) wp) ^ 2 =
          t9rs ^ 2 * dotR wp wp := by
        have hterm : ∀ i : Fin (8 ^ 2), dotR (t9Vec (.shellBasis i)) wp = t9rs * wp (Sum.inr i) := by
          intro i; rw [dotR, Fintype.sum_sum_type, Fintype.sum_unique]
          simp only [t9Vec, acuteBasisVec, wp, mul_zero, zero_add]
          have hrew : ∀ k : Fin (8 ^ 2), (if k = i then t9rs else 0) * w (Sum.inr k) =
              if k = i then t9rs * w (Sum.inr k) else 0 := fun k => by split_ifs <;> simp
          simp_rw [hrew, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        simp_rw [t9Count, Nat.cast_one, one_mul, hterm, mul_pow, ← Finset.mul_sum, hwp_sq]
      have hBal_le : (t9Count .shellBal : ℝ) * (dotR (t9Vec .shellBal) wp) ^ 2 ≤
          t9rs ^ 2 * dotR wp wp := by
        have hdot : dotR (t9Vec .shellBal) wp = (-t9rs / 8) * ∑ k : Fin (8 ^ 2), wp (Sum.inr k) := by
          rw [dotR, Fintype.sum_sum_type, Fintype.sum_unique]
          simp only [t9Vec, acuteBasisVec, wp, mul_zero, zero_add]
          rw [← Finset.mul_sum]; norm_num
        have hc : (t9Count .shellBal : ℝ) = 1 := by simp [t9Count]
        rw [hc, one_mul, hdot, mul_pow]
        have hcs : (∑ k : Fin (8 ^ 2), wp (Sum.inr k)) ^ 2 ≤ 64 * dotR wp wp := by
          rw [← hwp_sq]
          have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (8 ^ 2)))
            (fun _ => (1 : ℝ)) (fun k => wp (Sum.inr k))
          simpa [Finset.sum_const, nsmul_eq_mul] using h1
        have hpos : 0 ≤ t9rs ^ 2 := sq_nonneg _
        nlinarith only [hcs, hpos, show (-t9rs / 8) ^ 2 = t9rs ^ 2 / 64 by ring]
      have hPole_eq : (t9Count .shellPole : ℝ) * (dotR (t9Vec .shellPole) wp) ^ 2 = 0 := by
        have h0 : dotR (t9Vec .shellPole) wp = 0 := by
          rw [dotR, Fintype.sum_sum_type, Fintype.sum_unique]; simp [t9Vec, acutePole, wp]
        rw [h0]; ring
      have hz_cs : (∑ k : Fin (8 ^ 2), walsh64 wIdx3 k * wp (Sum.inr k)) ^ 2 ≤ dotR wp wp := by
        have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (8 ^ 2)))
          (fun k => walsh64 wIdx3 k) (fun k => wp (Sum.inr k))
        have hw3 : ∑ k : Fin (8 ^ 2), walsh64 wIdx3 k ^ 2 = 1 := by
          have := walsh64_dot_self wIdx3
          simpa [sq] using this
        rw [hw3, hwp_sq, one_mul] at h1; exact h1
      have hD_le : (t9Count .decoyD : ℝ) * (dotR (t9Vec .decoyD) wp) ^ 2 ≤
          800 * t9rD ^ 2 * dotR wp wp := by
        have hdot : dotR (t9Vec .decoyD) wp = t9rD * ∑ k : Fin (8 ^ 2), walsh64 wIdx3 k * wp (Sum.inr k) := by
          rw [dotR, Fintype.sum_sum_type, Fintype.sum_unique]
          simp only [t9Vec, wp, mul_zero, zero_add]
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        rw [t9Count, hdot, mul_pow]
        have h800 : ((800 : ℕ) : ℝ) = 800 := by norm_num
        rw [h800]
        have hpos : (0 : ℝ) ≤ 800 * t9rD ^ 2 := by positivity
        nlinarith only [hz_cs, hpos]
      have hGuard_le : ∀ (j : Fin 3) (sgn : Bool),
          (t9Count (.guard j sgn) : ℝ) * (dotR (t9Vec (.guard j sgn)) wp) ^ 2 ≤
          t9q j ^ 2 * dotR wp wp := by
        intro j sgn
        have hdot : dotR (t9Vec (.guard j sgn)) wp =
            -(t9q j * ∑ k : Fin (8 ^ 2), walsh64 wIdx3 k * wp (Sum.inr k)) := by
          rw [dotR, Fintype.sum_sum_type, Fintype.sum_unique]
          simp only [t9Vec, wp, mul_zero, zero_add]
          have hlin : ∑ k : Fin (8 ^ 2), (bSign sgn * t9p j * walsh64 (fin3To4 j) k -
                  t9q j * walsh64 wIdx3 k) * w (Sum.inr k) =
              (bSign sgn * t9p j) * (∑ k : Fin (8 ^ 2), walsh64 (fin3To4 j) k * wp (Sum.inr k)) -
              t9q j * (∑ k : Fin (8 ^ 2), walsh64 wIdx3 k * wp (Sum.inr k)) := by
            have hexp : ∀ k : Fin (8 ^ 2),
                (bSign sgn * t9p j * walsh64 (fin3To4 j) k - t9q j * walsh64 wIdx3 k) * w (Sum.inr k) =
                (bSign sgn * t9p j) * (walsh64 (fin3To4 j) k * wp (Sum.inr k)) -
                t9q j * (walsh64 wIdx3 k * wp (Sum.inr k)) := fun _ => by simp only [wp]; ring
            simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum]
          rw [hlin, hwp_h j]; ring
        have hc : (t9Count (.guard j sgn) : ℝ) = 1 := by simp [t9Count]
        rw [hc, one_mul, hdot, neg_sq, mul_pow]
        nlinarith only [hz_cs, sq_nonneg (t9q j)]
      have hHid_eq : ∀ a b : Bool,
          (t9Count (.hidden a b) : ℝ) * (dotR (t9Vec (.hidden a b)) wp) ^ 2 = 0 := by
        intro a b
        have hdot : dotR (t9Vec (.hidden a b)) wp = 0 := by
          rw [dotR, Fintype.sum_sum_type, Fintype.sum_unique]
          simp only [t9Vec, wp, mul_zero, zero_add]
          have hlin : ∑ k : Fin (8 ^ 2), t9alpha * (bSign a * walsh64 wIdx0 k + bSign b * walsh64 wIdx1 k +
                  bSign a * bSign b * walsh64 wIdx2 k) * w (Sum.inr k) =
              (t9alpha * bSign a) * (∑ k : Fin (8 ^ 2), walsh64 wIdx0 k * wp (Sum.inr k)) +
              (t9alpha * bSign b) * (∑ k : Fin (8 ^ 2), walsh64 wIdx1 k * wp (Sum.inr k)) +
              (t9alpha * bSign a * bSign b) * (∑ k : Fin (8 ^ 2), walsh64 wIdx2 k * wp (Sum.inr k)) := by
            have hexp : ∀ k : Fin (8 ^ 2),
                t9alpha * (bSign a * walsh64 wIdx0 k + bSign b * walsh64 wIdx1 k +
                  bSign a * bSign b * walsh64 wIdx2 k) * w (Sum.inr k) =
                (t9alpha * bSign a) * (walsh64 wIdx0 k * wp (Sum.inr k)) +
                (t9alpha * bSign b) * (walsh64 wIdx1 k * wp (Sum.inr k)) +
                (t9alpha * bSign a * bSign b) * (walsh64 wIdx2 k * wp (Sum.inr k)) :=
              fun _ => by simp only [wp]; ring
            simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
          have h0 : ∑ k : Fin (8 ^ 2), walsh64 wIdx0 k * wp (Sum.inr k) = 0 := hwp_h 0
          have h1 : ∑ k : Fin (8 ^ 2), walsh64 wIdx1 k * wp (Sum.inr k) = 0 := hwp_h 1
          have h2 : ∑ k : Fin (8 ^ 2), walsh64 wIdx2 k * wp (Sum.inr k) = 0 := hwp_h 2
          rw [hlin, h0, h1, h2]; ring
        rw [hdot]; ring
      have hGsum_le : ∑ j : Fin 3,
          ((t9Count (.guard j true) : ℝ) * (dotR (t9Vec (.guard j true)) wp) ^ 2 +
           (t9Count (.guard j false) : ℝ) * (dotR (t9Vec (.guard j false)) wp) ^ 2) ≤
          (2 * t9q 0 ^ 2 + 2 * t9q 1 ^ 2 + 2 * t9q 2 ^ 2) * dotR wp wp := by
        rw [Fin.sum_univ_three]
        have h0t := hGuard_le 0 true; have h0f := hGuard_le 0 false
        have h1t := hGuard_le 1 true; have h1f := hGuard_le 1 false
        have h2t := hGuard_le 2 true; have h2f := hGuard_le 2 false
        linarith
      rw [hS_sum, hPole_eq, hHid_eq, hHid_eq, hHid_eq, hHid_eq]
      have hwp_nn : 0 ≤ dotR wp wp := dotR_self_nonneg wp
      have hsum_coeff : 2 * t9rs ^ 2 + 800 * t9rD ^ 2 +
          (2 * t9q 0 ^ 2 + 2 * t9q 1 ^ 2 + 2 * t9q 2 ^ 2) ≤ 420 := by
        rw [hb.1, hb.2.2.2.1, hb.2.2.2.2.2.2.2.1.1, hb.2.2.2.2.2.2.2.2.1.1,
          hb.2.2.2.2.2.2.2.2.2.1]; norm_num
      have htot_eq : t9rs ^ 2 * dotR wp wp + (t9Count .shellBal : ℝ) * (dotR (t9Vec .shellBal) wp) ^ 2 +
          (t9Count .decoyD : ℝ) * (dotR (t9Vec .decoyD) wp) ^ 2 +
          ∑ j : Fin 3, ((t9Count (.guard j true) : ℝ) * (dotR (t9Vec (.guard j true)) wp) ^ 2 +
            (t9Count (.guard j false) : ℝ) * (dotR (t9Vec (.guard j false)) wp) ^ 2) ≤
          (2 * t9rs ^ 2 + 800 * t9rD ^ 2 +
            (2 * t9q 0 ^ 2 + 2 * t9q 1 ^ 2 + 2 * t9q 2 ^ 2)) * dotR wp wp := by
        linarith only [hBal_le, hD_le, hGsum_le]
      nlinarith only [htot_eq, hsum_coeff, hwp_nn]
    have hwp_nn : 0 ≤ dotR wp wp := dotR_self_nonneg wp
    have hw0_sq_nn : 0 ≤ w0 ^ 2 := sq_nonneg w0
    have hwp0 : dotR wp wp = 0 := by nlinarith only [htop, hbot, ha_ge, hC_le, hlam_lo, hlam_hi, hwp_nn, hw0_sq_nn]
    have hw0_0 : w0 = 0 := by nlinarith only [htop, hbot, ha_ge, hC_le, hlam_lo, hlam_hi, hwp0, hw0_sq_nn]
    have hwp_eq0 : wp = 0 := dotR_eq_zero_of_self_zero hwp0
    rw [hweq, hw0_0, zero_smul, hwp_eq0, zero_add]
  refine ⟨heig, hsep, ?_⟩
  intro v lam hv1 hGv
  by_cases hW : ∀ j : Fin 3, dotR v (t9LiftedWalsh (fin3To4 j)) = 0
  · exact Or.inr hW
  · push Not at hW
    obtain ⟨j0, hj0⟩ := hW
    have hlam_eq : lam = t9WalshEig j0 := by
      have h1 : lam * dotR v (t9LiftedWalsh (fin3To4 j0)) =
          t9WalshEig j0 * dotR v (t9LiftedWalsh (fin3To4 j0)) := by
        calc lam * dotR v (t9LiftedWalsh (fin3To4 j0))
            = dotR (lam • v) (t9LiftedWalsh (fin3To4 j0)) := (dotR_smul_left _ _ _).symm
          _ = dotR (t9GramMulVec v) (t9LiftedWalsh (fin3To4 j0)) := by rw [hGv]
          _ = dotR v (t9GramMulVec (t9LiftedWalsh (fin3To4 j0))) := (hsym _ _).symm
          _ = dotR v (t9WalshEig j0 • t9LiftedWalsh (fin3To4 j0)) := by rw [(heig j0).2]
          _ = t9WalshEig j0 * dotR v (t9LiftedWalsh (fin3To4 j0)) := dotR_smul_right _ _ _
      exact mul_right_cancel₀ hj0 h1
    have horth_other : ∀ j : Fin 3, j ≠ j0 → dotR v (t9LiftedWalsh (fin3To4 j)) = 0 := by
      intro j hne
      have h1 : lam * dotR v (t9LiftedWalsh (fin3To4 j)) =
          t9WalshEig j * dotR v (t9LiftedWalsh (fin3To4 j)) := by
        calc lam * dotR v (t9LiftedWalsh (fin3To4 j))
            = dotR (lam • v) (t9LiftedWalsh (fin3To4 j)) := (dotR_smul_left _ _ _).symm
          _ = dotR (t9GramMulVec v) (t9LiftedWalsh (fin3To4 j)) := by rw [hGv]
          _ = dotR v (t9GramMulVec (t9LiftedWalsh (fin3To4 j))) := (hsym _ _).symm
          _ = t9WalshEig j * dotR v (t9LiftedWalsh (fin3To4 j)) := by
                rw [(heig j).2, dotR_smul_right]
      have heig_ne : lam ≠ t9WalshEig j := by
        rw [hlam_eq]
        fin_cases j0 <;> fin_cases j <;> simp_all only [ne_eq, not_true_eq_false] <;>
          first | exact (ne_of_lt hsep.2.1) | exact (ne_of_gt hsep.2.1)
                | exact (ne_of_lt hsep.2.2.1) | exact (ne_of_gt hsep.2.2.1)
                | exact (ne_of_lt (lt_trans hsep.2.1 hsep.2.2.1))
                | exact (ne_of_gt (lt_trans hsep.2.1 hsep.2.2.1))
      by_contra hnz; exact heig_ne (mul_right_cancel₀ hnz h1)
    set c0 : ℝ := dotR v (t9LiftedWalsh (fin3To4 j0))
    let w : AcuteCoord 8 → ℝ := v - c0 • t9LiftedWalsh (fin3To4 j0)
    have hw_W : ∀ j : Fin 3, dotR w (t9LiftedWalsh (fin3To4 j)) = 0 := by
      intro j; dsimp [w]; rw [dotR_sub_left, dotR_smul_left]
      by_cases hjj : j = j0
      · subst hjj; rw [(heig j).1]; dsimp [c0]; ring
      · rw [horth_other j hjj]
        have ho : dotR (t9LiftedWalsh (fin3To4 j0)) (t9LiftedWalsh (fin3To4 j)) = 0 := by
          rw [dotR, Fintype.sum_sum_type, Fintype.sum_unique]
          simp only [t9LiftedWalsh, mul_zero, zero_add]
          exact walsh64_dot_ne (fun h => hjj (fin3To4_inj h).symm)
        rw [ho]; ring
    have hGw_eq : t9GramMulVec w = lam • w := by
      ext c; dsimp [w, t9GramMulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have hlin : ∑ x : Track9Idx, (t9Count x : ℝ) *
            dotR (t9Vec x) (v - c0 • t9LiftedWalsh (fin3To4 j0)) * t9Vec x c =
          t9GramMulVec v c - c0 * t9GramMulVec (t9LiftedWalsh (fin3To4 j0)) c := by
        dsimp [t9GramMulVec]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => by rw [dotR_sub_right, dotR_smul_right]; ring
      rw [hlin, hGv, (heig j0).2, ← hlam_eq]; simp [Pi.smul_apply, smul_eq_mul]; ring
    have hlam_range : 1000 ≤ lam ∧ lam ≤ 1100 := by
      rw [hlam_eq]
      fin_cases j0 <;> constructor <;> linarith only [hsep.1, hsep.2.1, hsep.2.2.1, hsep.2.2.2]
    have hw0 : w = 0 := hschur w lam hw_W hGw_eq hlam_range.1 hlam_range.2
    have hv_eq : v = c0 • t9LiftedWalsh (fin3To4 j0) := sub_eq_zero.1 hw0
    have hc0_sq : c0 ^ 2 = 1 := by
      have := hv1; rw [hv_eq, dotR_smul_left, dotR_smul_right, (heig j0).1] at this
      nlinarith only [this]
    rcases sq_eq_one_iff.1 hc0_sq with hc1 | hcm1
    · left; refine ⟨j0, Or.inl ?_⟩; rw [hv_eq, hc1, one_smul]
    · left; refine ⟨j0, Or.inr ?_⟩; rw [hv_eq, hcm1, neg_one_smul]

/-- **Main Wall 9A (Complete Certification of Astra's Track 9 Joint Counterexample — ALL Real Mean
Tilts, ALL Eigenbases, AND Pole-Contact Escape) `[WALL 9A]`:**
1. **All-Real-Mean-Tilt Barrier:** For EVERY unit eigenvector `e` of `t9GramMulVec` (in ANY
   orthonormal eigenbasis!) and EVERY real tilt `t ∈ ℝ` with `e + t • t9MeanVec ≠ 0`, there
   exists a strictly safe vector `b` strictly beating EVERY hidden tetrahedron vertex!
2. **1-Step Affine Pole-Contact Escape:** For `w_esc := (-1, h₁)`, EVERY safe vector scores
   `≤ -6/100 < 0`, while the hidden vertex `hidden true true` scores `> +6/1000 > 0`! -/
theorem wall9A_astra_joint_barrier_and_pole_escape :
    (∀ (e : AcuteCoord 8 → ℝ) (lam_eig : ℝ),
      dotR e e = 1 → t9GramMulVec e = lam_eig • e →
      ∀ (t : ℝ), e + t • t9MeanVec ≠ 0 →
      ∃ b : Track9Idx, t9IsSafe b = true ∧
        ∀ a1 b1 : Bool, dotR (t9Vec (.hidden a1 b1)) (e + t • t9MeanVec) <
          dotR (t9Vec b) (e + t • t9MeanVec)) ∧
    (let w_esc : AcuteCoord 8 → ℝ := t9LiftedWalsh wIdx0 - t9Vec .shellPole
     (∀ b : Track9Idx, t9IsSafe b = true → dotR (t9Vec b) w_esc ≤ -(6 / 100 : ℝ)) ∧
     (6 / 1000 : ℝ) < dotR (t9Vec (.hidden true true)) w_esc) := by
  have hb := t9_param_bounds
  have hspec := t9_gram_spectrum_and_dichotomy
  have hM_coord :
      t9MeanVec (Sum.inl ()) = 256936 / 100 ∧
      (∀ j : Fin 3, dotR t9MeanVec (t9LiftedWalsh (fin3To4 j)) = 0) ∧
      dotR t9MeanVec (t9LiftedWalsh wIdx3) =
        800 * t9rD - 2 * (t9q 0 + t9q 1 + t9q 2) := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp [t9MeanVec]; rw [t9_sum_split]
      simp only [t9Count, t9Vec, acuteBasisVec, acutePole, t9cs, t9cD, t9ca, t9g]
      norm_num [Finset.sum_const]
    · intro j
      have hdw := t9_dot_liftedWalsh (fin3To4 j)
      have hj3 := fin3To4_ne_wIdx3 j
      have hdot : dotR t9MeanVec (t9LiftedWalsh (fin3To4 j)) =
          ∑ x : Track9Idx, (t9Count x : ℝ) * dotR (t9Vec x) (t9LiftedWalsh (fin3To4 j)) := by
        dsimp [dotR, t9MeanVec]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hdot, t9_sum_split]
      simp only [hdw.1, hdw.2.1, hdw.2.2.1, hdw.2.2.2.1, hdw.2.2.2.2.1, hdw.2.2.2.2.2,
        hj3, ite_false, mul_zero, sub_zero, add_zero, t9Count, Nat.cast_one, one_mul]
      have hS0 : ∑ i : Fin (8 ^ 2), t9rs * walsh64 (fin3To4 j) i = 0 := by
        rw [← Finset.mul_sum, walsh64_sum_zero, mul_zero]
      have hG0 : ∑ j' : Fin 3,
          ((if fin3To4 j = fin3To4 j' then bSign true * t9p j' else 0) +
           (if fin3To4 j = fin3To4 j' then bSign false * t9p j' else 0)) = 0 :=
        Finset.sum_eq_zero fun j' _ => by split_ifs <;> simp [bSign]
      rw [hS0, hG0]; fin_cases j <;> simp [fin3To4, bSign]
    · have hdw := t9_dot_liftedWalsh wIdx3
      have hdot : dotR t9MeanVec (t9LiftedWalsh wIdx3) =
          ∑ x : Track9Idx, (t9Count x : ℝ) * dotR (t9Vec x) (t9LiftedWalsh wIdx3) := by
        dsimp [dotR, t9MeanVec]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hdot, t9_sum_split]
      simp only [hdw.1, hdw.2.1, hdw.2.2.1, hdw.2.2.2.1, hdw.2.2.2.2.1, hdw.2.2.2.2.2,
        t9Count, Nat.cast_one, one_mul]
      have hS0 : ∑ i : Fin (8 ^ 2), t9rs * walsh64 wIdx3 i = 0 := by
        rw [← Finset.mul_sum, walsh64_sum_zero, mul_zero]
      have hG : ∑ j' : Fin 3,
          (((if wIdx3 = fin3To4 j' then bSign true * t9p j' else 0) -
              if wIdx3 = wIdx3 then t9q j' else 0) +
           ((if wIdx3 = fin3To4 j' then bSign false * t9p j' else 0) -
              if wIdx3 = wIdx3 then t9q j' else 0)) =
          -2 * (t9q 0 + t9q 1 + t9q 2) := by
        rw [Fin.sum_univ_three]
        have h0 : wIdx3 ≠ fin3To4 0 := Ne.symm (fin3To4_ne_wIdx3 0)
        have h1 : wIdx3 ≠ fin3To4 1 := Ne.symm (fin3To4_ne_wIdx3 1)
        have h2 : wIdx3 ≠ fin3To4 2 := Ne.symm (fin3To4_ne_wIdx3 2)
        simp only [h0, h1, h2, ite_false, ite_true]; ring
      have hG' : ∑ j' : Fin 3,
          (((if wIdx3 = fin3To4 j' then bSign true * t9p j' else 0) - t9q j') +
           ((if wIdx3 = fin3To4 j' then bSign false * t9p j' else 0) - t9q j')) =
          -2 * (t9q 0 + t9q 1 + t9q 2) := by simpa using hG
      have hS0' : ∑ i : Fin (8 ^ 2), t9rs * walsh64 wIdx3 i = 0 := hS0
      simp only [ite_true]
      rw [hS0', hG']
      have hw0 : wIdx3 ≠ wIdx0 := by decide
      have hw1 : wIdx3 ≠ wIdx1 := by decide
      have hw2 : wIdx3 ≠ wIdx2 := by decide
      simp only [hw0, hw1, hw2, ite_false]; ring
  -- Shared 3-inequality continuum interpolation lemma for BOTH signs `± (0, h_{j+1})`!
  have hinterp : ∀ (j : Fin 3) (sgn : Bool) (t : ℝ),
      let w := bSign sgn • t9LiftedWalsh (fin3To4 j) + t • t9MeanVec
      ∃ b : Track9Idx, t9IsSafe b = true ∧
        ∀ a1 b1 : Bool, dotR (t9Vec (.hidden a1 b1)) w < dotR (t9Vec b) w := by
    intro j sgn t w
    set M0 := t9MeanVec (Sum.inl ())
    set Mz := dotR t9MeanVec (t9LiftedWalsh wIdx3)
    have hM0_eq : M0 = 256936 / 100 := hM_coord.1
    have hMz_b : 5679 / 10 < Mz ∧ Mz < 568 := by
      have hMz_eq : Mz = 800 * t9rD - 2 * (t9q 0 + t9q 1 + t9q 2) := hM_coord.2.2
      rw [hMz_eq]
      constructor <;> linarith only [hb.2.2.2.2.2.2.1.1, hb.2.2.2.2.2.2.1.2,
        hb.2.2.2.2.2.2.2.1.2.1, hb.2.2.2.2.2.2.2.1.2.2,
        hb.2.2.2.2.2.2.2.2.1.2.1, hb.2.2.2.2.2.2.2.2.1.2.2,
        hb.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2]
    have hdw := t9_dot_liftedWalsh (fin3To4 j)
    have hj3 := fin3To4_ne_wIdx3 j
    have hM_dot_w : ∀ k : Fin 4,
        ∑ i : Fin (8 ^ 2), walsh64 k i * t9MeanVec (Sum.inr i) = dotR t9MeanVec (t9LiftedWalsh k) := by
      intro k; symm
      rw [dotR, Fintype.sum_sum_type, Fintype.sum_unique]
      simp only [t9LiftedWalsh, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hA_M : dotR (t9Vec (.guard j sgn)) t9MeanVec = t9ca * M0 - t9q j * Mz := by
      rw [dotR, Fintype.sum_sum_type, Fintype.sum_unique]; simp only [t9Vec]
      have h1 : ∑ k : Fin (8 ^ 2), (bSign sgn * t9p j * walsh64 (fin3To4 j) k -
          t9q j * walsh64 wIdx3 k) * t9MeanVec (Sum.inr k) =
          bSign sgn * t9p j * (∑ k : Fin (8 ^ 2), walsh64 (fin3To4 j) k * t9MeanVec (Sum.inr k)) -
          t9q j * (∑ k : Fin (8 ^ 2), walsh64 wIdx3 k * t9MeanVec (Sum.inr k)) := by
        have hexp : ∀ k : Fin (8 ^ 2),
            (bSign sgn * t9p j * walsh64 (fin3To4 j) k - t9q j * walsh64 wIdx3 k) * t9MeanVec (Sum.inr k) =
            (bSign sgn * t9p j) * (walsh64 (fin3To4 j) k * t9MeanVec (Sum.inr k)) -
            t9q j * (walsh64 wIdx3 k * t9MeanVec (Sum.inr k)) := fun _ => by ring
        simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [h1, hM_dot_w, hM_dot_w, hM_coord.2.1 j]; dsimp [M0, Mz]; ring
    have hD_M : dotR (t9Vec .decoyD) t9MeanVec = t9cD * M0 + t9rD * Mz := by
      rw [dotR, Fintype.sum_sum_type, Fintype.sum_unique]; simp only [t9Vec]
      have h1 : ∑ k : Fin (8 ^ 2), t9rD * walsh64 wIdx3 k * t9MeanVec (Sum.inr k) =
          t9rD * ∑ k : Fin (8 ^ 2), walsh64 wIdx3 k * t9MeanVec (Sum.inr k) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [h1, hM_dot_w]
    have hG_M : ∀ a1 b1 : Bool, dotR (t9Vec (.hidden a1 b1)) t9MeanVec = t9g * M0 := by
      intro a1 b1; rw [dotR, Fintype.sum_sum_type, Fintype.sum_unique]; simp only [t9Vec]
      have h1 : ∑ k : Fin (8 ^ 2), t9alpha * (bSign a1 * walsh64 wIdx0 k + bSign b1 * walsh64 wIdx1 k +
          bSign a1 * bSign b1 * walsh64 wIdx2 k) * t9MeanVec (Sum.inr k) = 0 := by
        have hlin : ∑ k : Fin (8 ^ 2), t9alpha * (bSign a1 * walsh64 wIdx0 k + bSign b1 * walsh64 wIdx1 k +
                bSign a1 * bSign b1 * walsh64 wIdx2 k) * t9MeanVec (Sum.inr k) =
            (t9alpha * bSign a1) * (∑ k : Fin (8 ^ 2), walsh64 wIdx0 k * t9MeanVec (Sum.inr k)) +
            (t9alpha * bSign b1) * (∑ k : Fin (8 ^ 2), walsh64 wIdx1 k * t9MeanVec (Sum.inr k)) +
            (t9alpha * bSign a1 * bSign b1) * (∑ k : Fin (8 ^ 2), walsh64 wIdx2 k * t9MeanVec (Sum.inr k)) := by
          have hexp : ∀ k : Fin (8 ^ 2),
              t9alpha * (bSign a1 * walsh64 wIdx0 k + bSign b1 * walsh64 wIdx1 k +
                bSign a1 * bSign b1 * walsh64 wIdx2 k) * t9MeanVec (Sum.inr k) =
              (t9alpha * bSign a1) * (walsh64 wIdx0 k * t9MeanVec (Sum.inr k)) +
              (t9alpha * bSign b1) * (walsh64 wIdx1 k * t9MeanVec (Sum.inr k)) +
              (t9alpha * bSign a1 * bSign b1) * (walsh64 wIdx2 k * t9MeanVec (Sum.inr k)) := fun _ => by ring
          simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hlin, hM_dot_w, hM_dot_w, hM_dot_w]
        have h0 : dotR t9MeanVec (t9LiftedWalsh wIdx0) = 0 := hM_coord.2.1 0
        have h1' : dotR t9MeanVec (t9LiftedWalsh wIdx1) = 0 := hM_coord.2.1 1
        have h2 : dotR t9MeanVec (t9LiftedWalsh wIdx2) = 0 := hM_coord.2.1 2
        rw [h0, h1', h2]; ring
      rw [h1, add_zero]
    set aM := t9ca * M0 - t9q j * Mz
    set bM := t9g * M0
    set dM := t9cD * M0 + t9rD * Mz
    have h3ineq : aM < bM ∧ bM < dM ∧ t9alpha * (dM - aM) < t9p j * (dM - bM) := by
      dsimp [aM, bM, dM]; rw [hM0_eq]
      have hal_lo := hb.2.2.2.2.2.1.1; have hal_hi := hb.2.2.2.2.2.1.2
      have hrD_lo := hb.2.2.2.2.2.2.1.1; have hrD_hi := hb.2.2.2.2.2.2.1.2
      have hMz_lo := hMz_b.1; have hMz_hi := hMz_b.2
      have hDM_lo : 7 / 10 * (256936 / 100) + (7141 / 10000) * (5679 / 10) < t9cD * (256936 / 100) + t9rD * Mz := by
        dsimp [t9cD]; nlinarith only [hrD_lo, hMz_lo]
      have hDM_hi : t9cD * (256936 / 100) + t9rD * Mz < 7 / 10 * (256936 / 100) + (7142 / 10000) * 568 := by
        dsimp [t9cD]; nlinarith only [hrD_hi, hrD_lo, hMz_hi, hMz_lo]
      fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one]
      · have hq_lo : 5704 / 10000 < t9q 0 := hb.2.2.2.2.2.2.2.1.2.1
        have hq_hi : t9q 0 < 5705 / 10000 := hb.2.2.2.2.2.2.2.1.2.2
        have hAM_lo : 61 / 100 * (256936 / 100) - (5705 / 10000) * 568 < t9ca * (256936 / 100) - t9q 0 * Mz := by
          dsimp [t9ca]; nlinarith only [hq_hi, hq_lo, hMz_hi, hMz_lo]
        have hAM_hi : t9ca * (256936 / 100) - t9q 0 * Mz < 61 / 100 * (256936 / 100) - (5704 / 10000) * (5679 / 10) := by
          dsimp [t9ca]; nlinarith only [hq_lo, hMz_lo]
        have hp0 : t9p 0 = 55 / 100 := rfl
        have hg0 : t9g = 495 / 1000 := rfl
        rw [hp0, hg0]
        set Dval := t9cD * (256936 / 100) + t9rD * Mz
        set Aval := t9ca * (256936 / 100) - t9q 0 * Mz
        have hDA_pos : 0 < Dval - Aval := by linarith only [hDM_lo, hAM_hi]
        have hDA_hi : Dval - Aval < (7 / 10 * (256936 / 100) + (7142 / 10000) * 568) -
            (61 / 100 * (256936 / 100) - (5705 / 10000) * 568) := by linarith only [hDM_hi, hAM_lo]
        refine ⟨by linarith only [hAM_hi], by linarith only [hDM_lo],
          by nlinarith only [hal_lo, hal_hi, hDA_pos, hDA_hi, hDM_lo]⟩
      · have hq_lo : 5606 / 10000 < t9q 1 := hb.2.2.2.2.2.2.2.2.1.2.1
        have hq_hi : t9q 1 < 5607 / 10000 := hb.2.2.2.2.2.2.2.2.1.2.2
        have hAM_lo : 61 / 100 * (256936 / 100) - (5607 / 10000) * 568 < t9ca * (256936 / 100) - t9q 1 * Mz := by
          dsimp [t9ca]; nlinarith only [hq_hi, hq_lo, hMz_hi, hMz_lo]
        have hAM_hi : t9ca * (256936 / 100) - t9q 1 * Mz < 61 / 100 * (256936 / 100) - (5606 / 10000) * (5679 / 10) := by
          dsimp [t9ca]; nlinarith only [hq_lo, hMz_lo]
        have hp1 : t9p 1 = 56 / 100 := rfl
        have hg0 : t9g = 495 / 1000 := rfl
        rw [hp1, hg0]
        set Dval := t9cD * (256936 / 100) + t9rD * Mz
        set Aval := t9ca * (256936 / 100) - t9q 1 * Mz
        have hDA_pos : 0 < Dval - Aval := by linarith only [hDM_lo, hAM_hi]
        have hDA_hi : Dval - Aval < (7 / 10 * (256936 / 100) + (7142 / 10000) * 568) -
            (61 / 100 * (256936 / 100) - (5607 / 10000) * 568) := by linarith only [hDM_hi, hAM_lo]
        refine ⟨by linarith only [hAM_hi], by linarith only [hDM_lo],
          by nlinarith only [hal_lo, hal_hi, hDA_pos, hDA_hi, hDM_lo]⟩
      · change t9ca * (256936 / 100) - t9q 2 * Mz < t9g * (256936 / 100) ∧
          t9g * (256936 / 100) < t9cD * (256936 / 100) + t9rD * Mz ∧
          t9alpha * (t9cD * (256936 / 100) + t9rD * Mz - (t9ca * (256936 / 100) - t9q 2 * Mz)) <
            t9p 2 * (t9cD * (256936 / 100) + t9rD * Mz - t9g * (256936 / 100))
        have hq_lo : 5504 / 10000 < t9q 2 := hb.2.2.2.2.2.2.2.2.2.2.1
        have hq_hi : t9q 2 < 5505 / 10000 := hb.2.2.2.2.2.2.2.2.2.2.2
        have hAM_lo : 61 / 100 * (256936 / 100) - (5505 / 10000) * 568 < t9ca * (256936 / 100) - t9q 2 * Mz := by
          dsimp [t9ca]; nlinarith only [hq_hi, hq_lo, hMz_hi, hMz_lo]
        have hAM_hi : t9ca * (256936 / 100) - t9q 2 * Mz < 61 / 100 * (256936 / 100) - (5504 / 10000) * (5679 / 10) := by
          dsimp [t9ca]; nlinarith only [hq_lo, hMz_lo]
        have hp2 : t9p 2 = 57 / 100 := rfl
        have hg0 : t9g = 495 / 1000 := rfl
        rw [hp2, hg0]
        set Dval := t9cD * (256936 / 100) + t9rD * Mz
        set Aval := t9ca * (256936 / 100) - t9q 2 * Mz
        have hDA_pos : 0 < Dval - Aval := by linarith only [hDM_lo, hAM_hi]
        have hDA_hi : Dval - Aval < (7 / 10 * (256936 / 100) + (7142 / 10000) * 568) -
            (61 / 100 * (256936 / 100) - (5505 / 10000) * 568) := by linarith only [hDM_hi, hAM_lo]
        refine ⟨by linarith only [hAM_hi], by linarith only [hDM_lo],
          by nlinarith only [hal_lo, hal_hi, hDA_pos, hDA_hi, hDM_lo]⟩
    have hA_w : dotR (t9Vec (.guard j sgn)) w = t9p j + t * aM := by
      dsimp [w]; rw [dotR_add_right, dotR_smul_right, dotR_smul_right, hdw.2.2.2.2.1, hA_M]
      simp only [ite_true, hj3, ite_false, sub_zero]
      have hbs : bSign sgn * (bSign sgn * t9p j) = t9p j := by
        rw [← mul_assoc, ← sq, bSign_sq, one_mul]
      rw [hbs]
    have hD_w : dotR (t9Vec .decoyD) w = t * dM := by
      dsimp [w]; rw [dotR_add_right, dotR_smul_right, dotR_smul_right, hdw.2.2.2.1, hD_M]
      simp only [hj3, ite_false, mul_zero, zero_add]
    have hG_le : ∀ a1 b1 : Bool, dotR (t9Vec (.hidden a1 b1)) w ≤ t9alpha + t * bM := by
      intro a1 b1
      dsimp [w]; rw [dotR_add_right, dotR_smul_right, dotR_smul_right, hdw.2.2.2.2.2, hG_M]
      have hal_pos : 0 < t9alpha := by linarith [hb.2.2.2.2.2.1.1]
      have hcoeff : bSign sgn * (if fin3To4 j = wIdx0 then bSign a1
          else if fin3To4 j = wIdx1 then bSign b1
          else if fin3To4 j = wIdx2 then bSign a1 * bSign b1 else 0) ≤ 1 := by
        fin_cases j <;> cases sgn <;> cases a1 <;> cases b1 <;>
          simp [fin3To4, wIdx0, wIdx1, wIdx2, bSign]
      have h1 : bSign sgn * (t9alpha * (if fin3To4 j = wIdx0 then bSign a1
          else if fin3To4 j = wIdx1 then bSign b1
          else if fin3To4 j = wIdx2 then bSign a1 * bSign b1 else 0)) ≤ t9alpha := by
        have hrew : bSign sgn * (t9alpha * (if fin3To4 j = wIdx0 then bSign a1
            else if fin3To4 j = wIdx1 then bSign b1
            else if fin3To4 j = wIdx2 then bSign a1 * bSign b1 else 0)) =
          t9alpha * (bSign sgn * (if fin3To4 j = wIdx0 then bSign a1
            else if fin3To4 j = wIdx1 then bSign b1
            else if fin3To4 j = wIdx2 then bSign a1 * bSign b1 else 0)) := by ring
        rw [hrew]; nlinarith only [hal_pos, hcoeff]
      linarith only [h1]
    have hden : 0 < dM - aM := by linarith [h3ineq.1, h3ineq.2.1]
    have hth1 : 0 < (dM - bM) / (dM - aM) := div_pos (by linarith [h3ineq.2.1]) hden
    have hth2 : 0 < (bM - aM) / (dM - aM) := div_pos (by linarith [h3ineq.1]) hden
    have hsum1 : (dM - bM) / (dM - aM) + (bM - aM) / (dM - aM) = 1 := by
      field_simp [hden.ne']; ring
    have hcomb : t9alpha + t * bM <
        ((dM - bM) / (dM - aM)) * (t9p j + t * aM) + ((bM - aM) / (dM - aM)) * (t * dM) := by
      have hid : ((dM - bM) / (dM - aM)) * (t9p j + t * aM) +
          ((bM - aM) / (dM - aM)) * (t * dM) - (t9alpha + t * bM) =
          (t9p j * (dM - bM) - t9alpha * (dM - aM)) / (dM - aM) := by
        field_simp [hden.ne']; ring
      have hpos : 0 < (t9p j * (dM - bM) - t9alpha * (dM - aM)) / (dM - aM) :=
        div_pos (by linarith [h3ineq.2.2]) hden
      linarith
    by_cases hAD : dotR (t9Vec (.guard j sgn)) w ≥ dotR (t9Vec .decoyD) w
    · refine ⟨.guard j sgn, rfl, fun a1 b1 => ?_⟩
      rw [hA_w, hD_w] at hAD
      set X := t9p j + t * aM
      set Y := t * dM
      set θ1 := (dM - bM) / (dM - aM)
      set θ2 := (bM - aM) / (dM - aM)
      have hle : θ1 * X + θ2 * Y ≤ X := by
        have hdiff : X - (θ1 * X + θ2 * Y) = θ2 * (X - Y) := by
          linear_combination -X * hsum1
        have hnn : 0 ≤ θ2 * (X - Y) := mul_nonneg hth2.le (sub_nonneg.mpr hAD)
        linarith
      rw [hA_w]; exact lt_of_le_of_lt (hG_le a1 b1) (lt_of_lt_of_le hcomb hle)
    · refine ⟨.decoyD, rfl, fun a1 b1 => ?_⟩
      rw [hA_w, hD_w] at hAD
      set X := t9p j + t * aM
      set Y := t * dM
      set θ1 := (dM - bM) / (dM - aM)
      set θ2 := (bM - aM) / (dM - aM)
      have hAD' : X < Y := lt_of_not_ge hAD
      have hle : θ1 * X + θ2 * Y ≤ Y := by
        have hdiff : Y - (θ1 * X + θ2 * Y) = θ1 * (Y - X) := by
          linear_combination -Y * hsum1
        have hnn : 0 ≤ θ1 * (Y - X) := mul_nonneg hth1.le (sub_nonneg.mpr hAD'.le)
        linarith
      rw [hD_w]; exact lt_of_le_of_lt (hG_le a1 b1) (lt_of_lt_of_le hcomb hle)
  constructor
  · intro e lam_eig he1 hGe t hne0
    set w := e + t • t9MeanVec
    rcases hspec.2.2 e lam_eig he1 hGe with ⟨j, rfl | rfl⟩ | hW
    · have := hinterp j true t; simpa [bSign, w] using this
    · have := hinterp j false t; simpa [bSign, w] using this
    · have hw_W : ∀ j : Fin 3, dotR w (t9LiftedWalsh (fin3To4 j)) = 0 := by
        intro j; dsimp [w]; rw [dotR_add_left, dotR_smul_left, hW j, hM_coord.2.1 j]; ring
      have hG_w : ∀ a1 b1 : Bool, dotR (t9Vec (.hidden a1 b1)) w = t9g * w (Sum.inl ()) := by
        intro a1 b1; rw [dotR, Fintype.sum_sum_type, Fintype.sum_unique]; simp only [t9Vec]
        have hz : ∀ m : Fin 3, ∑ k : Fin (8 ^ 2), walsh64 (fin3To4 m) k * w (Sum.inr k) = 0 := by
          intro m; have := hw_W m
          rw [dotR, Fintype.sum_sum_type, Fintype.sum_unique] at this
          simp only [t9LiftedWalsh, mul_zero, zero_add] at this; simpa [mul_comm] using this
        have h1 : ∑ k : Fin (8 ^ 2), t9alpha * (bSign a1 * walsh64 wIdx0 k + bSign b1 * walsh64 wIdx1 k +
            bSign a1 * bSign b1 * walsh64 wIdx2 k) * w (Sum.inr k) = 0 := by
          have hlin : ∑ k : Fin (8 ^ 2), t9alpha * (bSign a1 * walsh64 wIdx0 k + bSign b1 * walsh64 wIdx1 k +
                  bSign a1 * bSign b1 * walsh64 wIdx2 k) * w (Sum.inr k) =
              (t9alpha * bSign a1) * (∑ k : Fin (8 ^ 2), walsh64 wIdx0 k * w (Sum.inr k)) +
              (t9alpha * bSign b1) * (∑ k : Fin (8 ^ 2), walsh64 wIdx1 k * w (Sum.inr k)) +
              (t9alpha * bSign a1 * bSign b1) * (∑ k : Fin (8 ^ 2), walsh64 wIdx2 k * w (Sum.inr k)) := by
            simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
            congr 1
            · congr 1 <;> (rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring)
            · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          have h0 : ∑ k : Fin (8 ^ 2), walsh64 wIdx0 k * w (Sum.inr k) = 0 := hz 0
          have h1' : ∑ k : Fin (8 ^ 2), walsh64 wIdx1 k * w (Sum.inr k) = 0 := hz 1
          have h2 : ∑ k : Fin (8 ^ 2), walsh64 wIdx2 k * w (Sum.inr k) = 0 := hz 2
          rw [hlin, h0, h1', h2]; ring
        rw [h1, add_zero]
      set θ : ℝ := (t9g - t9cs) / (1 - t9cs)
      have hθ1 : 0 < θ := by dsimp [θ, t9g, t9cs]; norm_num
      have hθ2 : 0 < 1 - θ := by dsimp [θ, t9g, t9cs]; norm_num
      have hconv : θ * dotR (t9Vec .shellPole) w +
          (1 - θ) * ((8 / 72 : ℝ) * dotR (t9Vec .shellBal) w +
            (1 / 72 : ℝ) * ∑ i : Fin (8 ^ 2), dotR (t9Vec (.shellBasis i)) w) = t9g * w (Sum.inl ()) := by
        have hP : dotR (t9Vec .shellPole) w = w (Sum.inl ()) := by
          rw [dotR, Fintype.sum_sum_type, Fintype.sum_unique]; simp [t9Vec, acutePole]
        have hB : dotR (t9Vec .shellBal) w =
            t9cs * w (Sum.inl ()) - (t9rs / 8) * ∑ k : Fin (8 ^ 2), w (Sum.inr k) := by
          rw [dotR, Fintype.sum_sum_type, Fintype.sum_unique]
          simp only [t9Vec, acuteBasisVec]
          rw [← Finset.mul_sum]; norm_num [Nat.cast_ofNat]; ring
        have hS : ∑ i : Fin (8 ^ 2), dotR (t9Vec (.shellBasis i)) w =
            64 * t9cs * w (Sum.inl ()) + t9rs * ∑ k : Fin (8 ^ 2), w (Sum.inr k) := by
          have hterm : ∀ i : Fin (8 ^ 2),
              dotR (t9Vec (.shellBasis i)) w = t9cs * w (Sum.inl ()) + t9rs * w (Sum.inr i) := by
            intro i; rw [dotR, Fintype.sum_sum_type, Fintype.sum_unique]
            simp only [t9Vec, acuteBasisVec]
            have hrew : ∀ k : Fin (8 ^ 2), (if k = i then t9rs else 0) * w (Sum.inr k) =
                if k = i then t9rs * w (Sum.inr k) else 0 := fun k => by split_ifs <;> simp
            simp_rw [hrew, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; push_cast; ring
        rw [hP, hB, hS]; dsimp [θ, t9g, t9cs]; ring
      by_contra hno
      push Not at hno
      have hP_le : dotR (t9Vec .shellPole) w ≤ t9g * w (Sum.inl ()) := by
        obtain ⟨a1, b1, h⟩ := hno .shellPole rfl; rwa [hG_w] at h
      have hB_le : dotR (t9Vec .shellBal) w ≤ t9g * w (Sum.inl ()) := by
        obtain ⟨a1, b1, h⟩ := hno .shellBal rfl; rwa [hG_w] at h
      have hS_le : ∀ i : Fin (8 ^ 2), dotR (t9Vec (.shellBasis i)) w ≤ t9g * w (Sum.inl ()) := by
        intro i; obtain ⟨a1, b1, h⟩ := hno (.shellBasis i) rfl; rwa [hG_w] at h
      have hS_sum_le : ∑ i : Fin (8 ^ 2), dotR (t9Vec (.shellBasis i)) w ≤ 64 * (t9g * w (Sum.inl ())) := by
        calc ∑ i : Fin (8 ^ 2), dotR (t9Vec (.shellBasis i)) w
            ≤ ∑ _i : Fin (8 ^ 2), (t9g * w (Sum.inl ())) := Finset.sum_le_sum fun i _ => hS_le i
          _ = 64 * (t9g * w (Sum.inl ())) := by simp
      have hP_eq : dotR (t9Vec .shellPole) w = t9g * w (Sum.inl ()) := by
        nlinarith only [hconv, hθ1, hθ2, hP_le, hB_le, hS_sum_le]
      have hS_sum_eq : ∑ i : Fin (8 ^ 2), dotR (t9Vec (.shellBasis i)) w = 64 * (t9g * w (Sum.inl ())) := by
        nlinarith only [hconv, hθ1, hθ2, hP_le, hB_le, hS_sum_le]
      have hS_eq : ∀ i : Fin (8 ^ 2), dotR (t9Vec (.shellBasis i)) w = t9g * w (Sum.inl ()) := by
        intro i; by_contra hne
        have hlt : dotR (t9Vec (.shellBasis i)) w < t9g * w (Sum.inl ()) :=
          lt_of_le_of_ne (hS_le i) hne
        have hsum_lt : ∑ j : Fin (8 ^ 2), dotR (t9Vec (.shellBasis j)) w <
            ∑ _j : Fin (8 ^ 2), (t9g * w (Sum.inl ())) :=
          Finset.sum_lt_sum (fun j _ => hS_le j) ⟨i, Finset.mem_univ i, hlt⟩
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_lt
        norm_num at hsum_lt; linarith only [hsum_lt, hS_sum_eq]
      have hw0 : w (Sum.inl ()) = 0 := by
        have hP : dotR (t9Vec .shellPole) w = w (Sum.inl ()) := by
          rw [dotR, Fintype.sum_sum_type, Fintype.sum_unique]; simp [t9Vec, acutePole]
        rw [hP] at hP_eq; dsimp [t9g] at hP_eq; linarith
      have hwi : ∀ i : Fin (8 ^ 2), w (Sum.inr i) = 0 := by
        intro i
        have hSi := hS_eq i
        rw [dotR, Fintype.sum_sum_type, Fintype.sum_unique] at hSi
        simp only [t9Vec, acuteBasisVec, hw0, mul_zero, zero_add] at hSi
        have hrew : ∀ k : Fin (8 ^ 2), (if k = i then t9rs else 0) * w (Sum.inr k) =
            if k = i then t9rs * w (Sum.inr k) else 0 := fun k => by split_ifs <;> simp
        simp_rw [hrew, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hSi
        have hrs_pos : 0 < t9rs := by linarith [hb.2.2.2.2.1.1]
        exact (mul_eq_zero.1 hSi).resolve_left hrs_pos.ne'
      apply hne0; ext c; rcases c with ⟨⟩ | i
      · exact hw0
      · exact hwi i
  · intro w_esc
    have hdw := t9_dot_liftedWalsh wIdx0
    have hdot_w : ∀ x : Track9Idx,
        dotR (t9Vec x) w_esc = dotR (t9Vec x) (t9LiftedWalsh wIdx0) - t9Vec x (Sum.inl ()) := by
      intro x; dsimp [w_esc]; rw [dotR_sub_right]; congr 1
      rw [dotR, Fintype.sum_sum_type, Fintype.sum_unique]; simp [t9Vec, acutePole]
    constructor
    · intro b hb_safe
      rw [hdot_w]
      cases b with
      | hidden _ _ => simp [t9IsSafe] at hb_safe
      | shellPole => rw [hdw.2.2.1]; dsimp [t9Vec, acutePole]; norm_num
      | shellBal => rw [hdw.2.1]; dsimp [t9Vec, acuteBasisVec, t9cs]; norm_num
      | decoyD => rw [hdw.2.2.2.1]; dsimp [t9Vec, t9cD]; norm_num
      | shellBasis i =>
          rw [hdw.1]
          have hw := abs_le.1 (le_of_eq (walsh64_abs_eq wIdx0 i))
          have hv : t9Vec (.shellBasis i) (Sum.inl ()) = 38 / 100 := rfl
          rw [hv]
          nlinarith only [hb.2.2.2.2.1.1, hb.2.2.2.2.1.2, hw.1, hw.2]
      | guard j sgn =>
          rw [hdw.2.2.2.2.1]
          fin_cases j <;> cases sgn <;> simp [fin3To4, bSign, t9Vec, t9p, t9ca] <;> norm_num
    · rw [hdot_w, hdw.2.2.2.2.2]
      dsimp [t9Vec, bSign, t9g]; norm_num
      linarith [hb.2.2.2.2.2.1.1]

/-! ## Section 2. `[ADVANCE 9A]` Vertical-Pole Unshieldability & Universal Multi-Crown Pole Recovery -/

/-- **Vertical-Pole Unshieldability Theorem `[ADVANCE 9A]` (Directly Answering Paul's Question!):**
Let `e₀, h : ι → ℝ` be ANY orthogonal unit vectors (`‖e₀‖ = ‖h‖ = 1`, `⟨e₀, h⟩ = 0`), let
`0 < g`, `0 < α₊`, `0 < α₋` satisfy **`g² < α₊ * α₋`**. Suppose a finite hidden cloud `G`
admits convex combinations `x̄₊ = g e₀ + α₊ h` and `x̄₋ = g e₀ - α₋ h` in `conv(G)`.
Then for **EVERY** safe vector `b ∈ ℝ^ι` (`∀ i, 0 < ⟨b, G i⟩`) — of ANY length, inside or
outside ANY ellipsoid! — and EVERY `λ ∈ [g / α₋, α₊ / g)` (note that `λ = 1` lies in this
interval precisely when `α₋ ≥ g` and `α₊ > g`, while `g² < α₊ α₋` guarantees the interval
`[g / α₋, α₊ / g)` is nonempty):
1. `⟨b, e₀⟩ > 0` and `⟨b, h⟩ < (g / α₋) * ⟨b, e₀⟩`;
2. `⟨b, h - λ e₀⟩ < 0` for ALL safe `b`;
3. `∃ i, 0 < α₊ - λ g ≤ ⟨G i, h - λ e₀⟩`! -/
theorem vertical_pole_unshieldable {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    (e0 h : ι → ℝ) (he0 : dotR e0 e0 = 1) (hh : dotR h h = 1) (horth : dotR e0 h = 0)
    (g αp αm : ℝ) (hg : 0 < g) (hαp : 0 < αp) (hαm : 0 < αm) (_hneg : g ^ 2 < αp * αm)
    (G : κ → (ι → ℝ))
    (wp wm : κ → ℝ)
    (hwp_nn : ∀ i, 0 ≤ wp i) (hwp_sum : ∑ i, wp i = 1)
    (hxp : ∀ c, ∑ i, wp i * G i c = g * e0 c + αp * h c)
    (hwm_nn : ∀ i, 0 ≤ wm i) (hwm_sum : ∑ i, wm i = 1)
    (hxm : ∀ c, ∑ i, wm i * G i c = g * e0 c - αm * h c)
    (lam : ℝ) (hlam_lo : g / αm ≤ lam) (hlam_hi : lam < αp / g) :
    (∀ b : ι → ℝ, (∀ i : κ, 0 < dotR b (G i)) →
      0 < dotR b e0 ∧
      dotR b h < (g / αm) * dotR b e0 ∧
      dotR b (h - lam • e0) < 0) ∧
    (∃ i : κ, 0 < αp - lam * g ∧ αp - lam * g ≤ dotR (G i) (h - lam • e0)) := by
  have hdot_wp : ∀ v : ι → ℝ, ∑ i : κ, wp i * dotR (G i) v = g * dotR e0 v + αp * dotR h v := by
    intro v
    calc ∑ i : κ, wp i * dotR (G i) v
        = ∑ i : κ, ∑ c : ι, wp i * (G i c * v c) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [dotR, Finset.mul_sum]
      _ = ∑ c : ι, ∑ i : κ, wp i * (G i c * v c) := Finset.sum_comm
      _ = ∑ c : ι, (∑ i : κ, wp i * G i c) * v c := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ c : ι, (g * e0 c + αp * h c) * v c := Finset.sum_congr rfl fun c _ => by rw [hxp c]
      _ = g * dotR e0 v + αp * dotR h v := by
            dsimp [dotR]
            have hexp : ∀ c : ι, (g * e0 c + αp * h c) * v c = g * (e0 c * v c) + αp * (h c * v c) :=
              fun _ => by ring
            simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hdot_wm : ∀ v : ι → ℝ, ∑ i : κ, wm i * dotR (G i) v = g * dotR e0 v - αm * dotR h v := by
    intro v
    calc ∑ i : κ, wm i * dotR (G i) v
        = ∑ i : κ, ∑ c : ι, wm i * (G i c * v c) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [dotR, Finset.mul_sum]
      _ = ∑ c : ι, ∑ i : κ, wm i * (G i c * v c) := Finset.sum_comm
      _ = ∑ c : ι, (∑ i : κ, wm i * G i c) * v c := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ c : ι, (g * e0 c - αm * h c) * v c := Finset.sum_congr rfl fun c _ => by rw [hxm c]
      _ = g * dotR e0 v - αm * dotR h v := by
            dsimp [dotR]
            have hexp : ∀ c : ι, (g * e0 c - αm * h c) * v c = g * (e0 c * v c) - αm * (h c * v c) :=
              fun _ => by ring
            simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum]
  constructor
  · intro b hsafe
    have hpos_p : 0 < g * dotR e0 b + αp * dotR h b := by
      rw [← hdot_wp]
      have hex : ∃ i : κ, 0 < wp i := by
        by_contra hall; push Not at hall
        have : ∑ i : κ, wp i ≤ 0 := Finset.sum_nonpos fun i _ => hall i
        linarith
      obtain ⟨i0, hi0⟩ := hex
      have hterm : ∀ i : κ, 0 ≤ wp i * dotR (G i) b := fun i => by
        rw [dotR_comm]; exact mul_nonneg (hwp_nn i) (hsafe i).le
      have hstrict : 0 < wp i0 * dotR (G i0) b := by
        rw [dotR_comm]; exact mul_pos hi0 (hsafe i0)
      exact lt_of_lt_of_le hstrict (Finset.single_le_sum (fun i _ => hterm i) (Finset.mem_univ i0))
    have hpos_m : 0 < g * dotR e0 b - αm * dotR h b := by
      rw [← hdot_wm]
      have hex : ∃ i : κ, 0 < wm i := by
        by_contra hall; push Not at hall
        have : ∑ i : κ, wm i ≤ 0 := Finset.sum_nonpos fun i _ => hall i
        linarith
      obtain ⟨i0, hi0⟩ := hex
      have hterm : ∀ i : κ, 0 ≤ wm i * dotR (G i) b := fun i => by
        rw [dotR_comm]; exact mul_nonneg (hwm_nn i) (hsafe i).le
      have hstrict : 0 < wm i0 * dotR (G i0) b := by
        rw [dotR_comm]; exact mul_pos hi0 (hsafe i0)
      exact lt_of_lt_of_le hstrict (Finset.single_le_sum (fun i _ => hterm i) (Finset.mem_univ i0))
    rw [dotR_comm e0 b, dotR_comm h b] at hpos_p hpos_m
    have hbe0 : 0 < dotR b e0 := by
      have hcomb : 0 < (αm + αp) * g * dotR b e0 := by nlinarith only [hpos_p, hpos_m, hαp, hαm]
      have hcoeff : 0 < (αm + αp) * g := by positivity
      nlinarith only [hcomb, hcoeff]
    have hbh : dotR b h < (g / αm) * dotR b e0 := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ hαm]; linarith
    refine ⟨hbe0, hbh, ?_⟩
    rw [dotR_sub_right, dotR_smul_right]
    nlinarith only [hbe0, hbh, hlam_lo]
  · have hgap : 0 < αp - lam * g := by
      have := (lt_div_iff₀ hg).1 hlam_hi; linarith
    have havg : ∑ i : κ, wp i * dotR (G i) (h - lam • e0) = αp - lam * g := by
      rw [hdot_wp, dotR_sub_right, dotR_smul_right, dotR_sub_right, dotR_smul_right,
        he0, hh, horth, dotR_comm h e0, horth]; ring
    by_contra hall; push Not at hall
    have hlt : ∀ i : κ, dotR (G i) (h - lam • e0) < αp - lam * g := fun i => hall i hgap
    have hex : ∃ i : κ, 0 < wp i := by
      by_contra h0; push Not at h0
      have : ∑ i : κ, wp i ≤ 0 := Finset.sum_nonpos fun i _ => h0 i
      linarith
    obtain ⟨i0, hi0⟩ := hex
    have hsum_lt : ∑ i : κ, wp i * dotR (G i) (h - lam • e0) < ∑ i : κ, wp i * (αp - lam * g) :=
      Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hlt i).le (hwp_nn i))
        ⟨i0, Finset.mem_univ i0, mul_lt_mul_of_pos_left (hlt i0) hi0⟩
    rw [← Finset.sum_mul, hwp_sum, one_mul, havg] at hsum_lt
    exact lt_irrefl _ hsum_lt

/-- **Universal `k`-Crown Pole-Recovery Corollary `[ADVANCE 9A]`:**
Splitting the vertical pole `e₀` into ANY `k`-Crown `T : Fin k → (ι → ℝ)` whose centroid
`(1 / k) ∑ T_r = c_hi • e₀` (`c_hi > 0`) lies on `e₀` is unconditionally defeated by
`w_crown := h - (lam / c_hi) • ((1 / k) ∑ T_r)` whenever `lam ∈ [g / α₋, α₊ / g)`! -/
theorem multi_crown_pole_recovery {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    {k : ℕ} (_hk : 1 ≤ k) (T : Fin k → (ι → ℝ)) (c_hi : ℝ) (hchi : 0 < c_hi)
    (e0 h : ι → ℝ) (he0 : dotR e0 e0 = 1) (hh : dotR h h = 1) (horth : dotR e0 h = 0)
    (hcentroid : ∀ c, (∑ r : Fin k, T r c) / (k : ℝ) = c_hi * e0 c)
    (g αp αm : ℝ) (hg : 0 < g) (hαp : 0 < αp) (hαm : 0 < αm) (hneg : g ^ 2 < αp * αm)
    (G : κ → (ι → ℝ)) (wp wm : κ → ℝ)
    (hwp_nn : ∀ i, 0 ≤ wp i) (hwp_sum : ∑ i, wp i = 1)
    (hxp : ∀ c, ∑ i, wp i * G i c = g * e0 c + αp * h c)
    (hwm_nn : ∀ i, 0 ≤ wm i) (hwm_sum : ∑ i, wm i = 1)
    (hxm : ∀ c, ∑ i, wm i * G i c = g * e0 c - αm * h c)
    (lam : ℝ) (hlam_lo : g / αm ≤ lam) (hlam_hi : lam < αp / g) :
    let w_crown : ι → ℝ := fun c => h c - (lam / c_hi) * ((∑ r : Fin k, T r c) / (k : ℝ))
    (∀ b : ι → ℝ, (∀ i : κ, 0 < dotR b (G i)) → dotR b w_crown < 0) ∧
    (∃ i : κ, 0 < αp - lam * g ∧ αp - lam * g ≤ dotR (G i) w_crown) := by
  intro w_crown
  have hw_eq : w_crown = h - lam • e0 := by
    ext c; dsimp [w_crown]; rw [hcentroid c]; field_simp [hchi.ne']
  rw [hw_eq]
  have hv := vertical_pole_unshieldable e0 h he0 hh horth g αp αm hg hαp hαm hneg
    G wp wm hwp_nn hwp_sum hxp hwm_nn hwm_sum hxm lam hlam_lo hlam_hi
  exact ⟨fun b hb => (hv.1 b hb).2.2, hv.2⟩

/-! ## Section 3. `[WALL 9B]` 18-Guard Two-Crown Wall (`d = 256`, `ℝ^{258}`):
Breaking ALL 1-Step Contact Tilts `±e + λ c` (`λ ∈ {-1, 0, 1}`) Inside BOTH MVEEs!

We replace Astra's north pole `(1, 0)` with a symmetric **Two-Crown** `T_± = (c_hi, ±r_hi, 0)` in
`ℝ^{258} = ℝ × ℝ × ℝ^{256}`, using exact rational parameters `c_s = 13/50`, `k = 264`, and the
exact rational conic parametrization `d·A(1 - A) = B(1 - B)` so that BOTH Origin-MVEE (`259`
contacts via `mvee_weighted_exact_optimality`) and Affine-MVEE (`259 × 259` simplex via
`mvee_basis_exact_optimality`) are certified in exact rational arithmetic with ZERO floats. -/

/-! ### Part 3A. Fast Algebraic Walsh Orthonormal Rows on `Fin (16 ^ 2)` -/

/-- Index bijection `Fin 4 × Fin (8 ^ 2) ≃ Fin (16 ^ 2)` (`(q, r) ↦ 64 * q + r`). -/
def fin256Equiv : Fin 4 × Fin (8 ^ 2) ≃ Fin (16 ^ 2) where
  toFun p := ⟨64 * p.1.val + p.2.val, by omega⟩
  invFun i := (⟨i.val / 64, by omega⟩, ⟨i.val % 64, by omega⟩)
  left_inv p := by
    ext <;> dsimp
    · omega
    · omega
  right_inv i := by
    ext; dsimp; omega

/-- Four orthonormal zero-sum `±1/16` Walsh vectors on `Fin (16 ^ 2)`, built by repeating
`walsh64` four times and scaling by `1/2` (instant algebraic proofs, zero extra `decide`). -/
noncomputable def walsh256 (k : Fin 4) (i : Fin (16 ^ 2)) : ℝ :=
  (1 / 2 : ℝ) * walsh64 k ⟨i.val % 64, Nat.mod_lt _ (by decide)⟩

lemma walsh256_abs_eq (k : Fin 4) (i : Fin (16 ^ 2)) : |walsh256 k i| = 1 / 16 := by
  dsimp [walsh256]
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), walsh64_abs_eq]
  norm_num

lemma walsh256_sq (k : Fin 4) (i : Fin (16 ^ 2)) : walsh256 k i ^ 2 = 1 / 256 := by
  rw [← sq_abs, walsh256_abs_eq]; norm_num

lemma walsh256_sum_zero (k : Fin 4) : ∑ i : Fin (16 ^ 2), walsh256 k i = 0 := by
  rw [← Equiv.sum_comp fin256Equiv, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun q _ => ?_
  have hterm : ∀ r : Fin (8 ^ 2),
      walsh256 k (fin256Equiv (q, r)) = (1 / 2 : ℝ) * walsh64 k r := by
    intro r; dsimp [walsh256, fin256Equiv]
    congr 1; congr 1; ext; dsimp; omega
  simp_rw [hterm, ← Finset.mul_sum, walsh64_sum_zero, mul_zero]

lemma walsh256_orthonormal (k l : Fin 4) :
    ∑ i : Fin (16 ^ 2), walsh256 k i * walsh256 l i = if k = l then 1 else 0 := by
  rw [← Equiv.sum_comp fin256Equiv, Fintype.sum_prod_type]
  have hinner : ∀ q : Fin 4,
      ∑ r : Fin (8 ^ 2), walsh256 k (fin256Equiv (q, r)) * walsh256 l (fin256Equiv (q, r)) =
      (1 / 4 : ℝ) * (if k = l then 1 else 0) := by
    intro q
    have hterm : ∀ r : Fin (8 ^ 2),
        walsh256 k (fin256Equiv (q, r)) * walsh256 l (fin256Equiv (q, r)) =
        (1 / 4 : ℝ) * (walsh64 k r * walsh64 l r) := by
      intro r; dsimp [walsh256, fin256Equiv]
      have hmod : (⟨(64 * q.val + r.val) % 64, Nat.mod_lt _ (by decide)⟩ : Fin (8 ^ 2)) = r := by
        ext; dsimp; omega
      rw [hmod]; ring
    rw [Finset.sum_congr rfl fun r _ => hterm r, ← Finset.mul_sum]
    change (1 / 4 : ℝ) * dotR (walsh64 k) (walsh64 l) = _
    rw [walsh64_orthonormal]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; split_ifs <;> norm_num

lemma walsh256_dot_self (k : Fin 4) :
    ∑ i : Fin (16 ^ 2), walsh256 k i * walsh256 k i = 1 := by
  simpa using walsh256_orthonormal k k

/-! ### Part 3B. Two-Crown Coordinates, Exact Rational Constants, Unit Norm, Safety & Negativity -/

/-- Coordinate space `ℝ^{258}` for the 18-Guard Two-Crown Wall:
`Sum.inl ()` = vertical pole `e₀`, `Sum.inr (Sum.inl ())` = crown axis `z₁`,
`Sum.inr (Sum.inr k)` = `k`-th horizontal coordinate (`k : Fin (16 ^ 2)`). -/
abbrev TwoCrownCoord := Unit ⊕ Unit ⊕ Fin (16 ^ 2)

/-- Support shell index (`259` points): `256` basis vectors, `1` balance vector, `2` crown vertices. -/
inductive TwoCrownShellIdx : Type
  | basis (i : Fin (16 ^ 2))
  | bal
  | crown (sgn : Bool)
  deriving DecidableEq

instance : Fintype TwoCrownShellIdx :=
  Fintype.ofEquiv (Fin (16 ^ 2) ⊕ Unit ⊕ Bool)
    { toFun := fun
        | Sum.inl i => .basis i
        | Sum.inr (Sum.inl ()) => .bal
        | Sum.inr (Sum.inr s) => .crown s
      invFun := fun
        | .basis i => Sum.inl i
        | .bal => Sum.inr (Sum.inl ())
        | .crown s => Sum.inr (Sum.inr s)
      left_inv := fun
        | Sum.inl _ | Sum.inr (Sum.inl ()) | Sum.inr (Sum.inr _) => rfl
      right_inv := fun
        | .basis _ | .bal | .crown _ => rfl }

/-- Exact rational Two-Crown parameters (`d = 256, s = 16, D = 258, c_s = 13/50, k = 264`). -/
noncomputable def tcCs : ℝ := 13 / 50
noncomputable def tcRs : ℝ := Real.sqrt (1 - tcCs ^ 2)
noncomputable def tcChi2 : ℝ := 8311589 / 14375000
noncomputable def tcRhi2 : ℝ := 6063411 / 14375000
noncomputable def tcChi : ℝ := Real.sqrt tcChi2
noncomputable def tcRhi : ℝ := Real.sqrt tcRhi2
noncomputable def tcG : ℝ := 495 / 1000
noncomputable def tcRg : ℝ := Real.sqrt (1 - tcG ^ 2)
noncomputable def tcAlpha : ℝ := tcRg / Real.sqrt 3
noncomputable def tcCD : ℝ := 7 / 10
noncomputable def tcRD : ℝ := Real.sqrt (1 - tcCD ^ 2)
noncomputable def tcCm : ℝ := 61 / 100
noncomputable def tcPm : Fin 3 → ℝ
  | ⟨0, _⟩ => 55 / 100
  | ⟨1, _⟩ => 56 / 100
  | ⟨2, _⟩ => 57 / 100
noncomputable def tcQm (j : Fin 3) : ℝ := Real.sqrt (1 - tcCm ^ 2 - tcPm j ^ 2)
noncomputable def tcCa : ℝ := 72 / 100
noncomputable def tcPa : Fin 3 → ℝ
  | ⟨0, _⟩ => 640 / 1000
  | ⟨1, _⟩ => 645 / 1000
  | ⟨2, _⟩ => 650 / 1000
noncomputable def tcQa (j : Fin 3) : ℝ := Real.sqrt (1 - tcCa ^ 2 - tcPa j ^ 2)

/-- Exact rational brackets for all irrational square roots in Wall 9B. -/
lemma tc_param_bounds :
    (tcRs ^ 2 = 2331 / 2500 ∧ 9656 / 10000 < tcRs ∧ tcRs < 9657 / 10000) ∧
    (tcChi ^ 2 = 8311589 / 14375000 ∧ 7603 / 10000 < tcChi ∧ tcChi < 7604 / 10000) ∧
    (tcRhi ^ 2 = 6063411 / 14375000 ∧ 6494 / 10000 < tcRhi ∧ tcRhi < 6495 / 10000) ∧
    (tcRg ^ 2 = 30199 / 40000 ∧ tcAlpha ^ 2 = 30199 / 120000 ∧
      5016 / 10000 < tcAlpha ∧ tcAlpha < 5017 / 10000) ∧
    (tcRD ^ 2 = 51 / 100 ∧ 7141 / 10000 < tcRD ∧ tcRD < 7142 / 10000) ∧
    (tcQm 0 ^ 2 = 1627 / 5000 ∧ 5704 / 10000 < tcQm 0 ∧ tcQm 0 < 5705 / 10000) ∧
    (tcQm 1 ^ 2 = 3143 / 10000 ∧ 5606 / 10000 < tcQm 1 ∧ tcQm 1 < 5607 / 10000) ∧
    (tcQm 2 ^ 2 = 303 / 1000 ∧ 5504 / 10000 < tcQm 2 ∧ tcQm 2 < 5505 / 10000) ∧
    (tcQa 0 ^ 2 = 9 / 125 ∧ 2683 / 10000 < tcQa 0 ∧ tcQa 0 < 2684 / 10000) ∧
    (tcQa 1 ^ 2 = 2623 / 40000 ∧ 2560 / 10000 < tcQa 1 ∧ tcQa 1 < 2561 / 10000) ∧
    (tcQa 2 ^ 2 = 591 / 10000 ∧ 2431 / 10000 < tcQa 2 ∧ tcQa 2 < 2432 / 10000) := by
  have hrs2 : tcRs ^ 2 = 2331 / 2500 := by
    dsimp [tcRs, tcCs]; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hchi2 : tcChi ^ 2 = 8311589 / 14375000 := by
    dsimp [tcChi, tcChi2]; rw [Real.sq_sqrt (by norm_num)]
  have hrhi2 : tcRhi ^ 2 = 6063411 / 14375000 := by
    dsimp [tcRhi, tcRhi2]; rw [Real.sq_sqrt (by norm_num)]
  have hrg2 : tcRg ^ 2 = 30199 / 40000 := by
    dsimp [tcRg, tcG]; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hal2 : tcAlpha ^ 2 = 30199 / 120000 := by
    dsimp [tcAlpha]; rw [div_pow, hrg2, Real.sq_sqrt (by norm_num)]; norm_num
  have hrD2 : tcRD ^ 2 = 51 / 100 := by
    dsimp [tcRD, tcCD]; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hqm0 : tcQm 0 ^ 2 = 1627 / 5000 := by
    dsimp [tcQm, tcCm, tcPm]; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hqm1 : tcQm 1 ^ 2 = 3143 / 10000 := by
    dsimp [tcQm, tcCm, tcPm]; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hqm2 : tcQm 2 ^ 2 = 303 / 1000 := by
    dsimp [tcQm, tcCm, tcPm]; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hqa0 : tcQa 0 ^ 2 = 9 / 125 := by
    dsimp [tcQa, tcCa, tcPa]; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hqa1 : tcQa 1 ^ 2 = 2623 / 40000 := by
    dsimp [tcQa, tcCa, tcPa]; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hqa2 : tcQa 2 ^ 2 = 591 / 10000 := by
    dsimp [tcQa, tcCa, tcPa]; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hnn_rs : 0 ≤ tcRs := Real.sqrt_nonneg _
  have hnn_chi : 0 ≤ tcChi := Real.sqrt_nonneg _
  have hnn_rhi : 0 ≤ tcRhi := Real.sqrt_nonneg _
  have hnn_al : 0 ≤ tcAlpha := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hnn_rD : 0 ≤ tcRD := Real.sqrt_nonneg _
  have hnn_qm : ∀ j, 0 ≤ tcQm j := fun _ => Real.sqrt_nonneg _
  have hnn_qa : ∀ j, 0 ≤ tcQa j := fun _ => Real.sqrt_nonneg _
  refine ⟨⟨hrs2, by nlinarith only [hrs2, hnn_rs], by nlinarith only [hrs2, hnn_rs]⟩,
    ⟨hchi2, by nlinarith only [hchi2, hnn_chi], by nlinarith only [hchi2, hnn_chi]⟩,
    ⟨hrhi2, by nlinarith only [hrhi2, hnn_rhi], by nlinarith only [hrhi2, hnn_rhi]⟩,
    ⟨hrg2, hal2, by nlinarith only [hal2, hnn_al], by nlinarith only [hal2, hnn_al]⟩,
    ⟨hrD2, by nlinarith only [hrD2, hnn_rD], by nlinarith only [hrD2, hnn_rD]⟩,
    ⟨hqm0, by nlinarith only [hqm0, hnn_qm 0], by nlinarith only [hqm0, hnn_qm 0]⟩,
    ⟨hqm1, by nlinarith only [hqm1, hnn_qm 1], by nlinarith only [hqm1, hnn_qm 1]⟩,
    ⟨hqm2, by nlinarith only [hqm2, hnn_qm 2], by nlinarith only [hqm2, hnn_qm 2]⟩,
    ⟨hqa0, by nlinarith only [hqa0, hnn_qa 0], by nlinarith only [hqa0, hnn_qa 0]⟩,
    ⟨hqa1, by nlinarith only [hqa1, hnn_qa 1], by nlinarith only [hqa1, hnn_qa 1]⟩,
    ⟨hqa2, by nlinarith only [hqa2, hnn_qa 2], by nlinarith only [hqa2, hnn_qa 2]⟩⟩

/-- Distinct point families of Wall 9B (`259` shell + `1` decoy `D` + `6` mean-tilt guards `M`
+ `12` crown-tilt guards `A` + `4` hidden tetrahedron vertices `G` = `282` distinct points). -/
inductive TwoCrownIdx : Type
  | shell (s : TwoCrownShellIdx)
  | decoyD
  | guardM (j : Fin 3) (sgn : Bool)
  | guardA (j : Fin 3) (sz sgn : Bool)
  | hidden (a b : Bool)
  deriving DecidableEq

instance : Fintype TwoCrownIdx :=
  Fintype.ofEquiv
    (TwoCrownShellIdx ⊕ Unit ⊕ (Fin 3 × Bool) ⊕ (Fin 3 × Bool × Bool) ⊕ (Bool × Bool))
    { toFun := fun
        | Sum.inl s => .shell s
        | Sum.inr (Sum.inl ()) => .decoyD
        | Sum.inr (Sum.inr (Sum.inl (j, sgn))) => .guardM j sgn
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, sz, sgn)))) => .guardA j sz sgn
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (a, b)))) => .hidden a b
      invFun := fun
        | .shell s => Sum.inl s
        | .decoyD => Sum.inr (Sum.inl ())
        | .guardM j sgn => Sum.inr (Sum.inr (Sum.inl (j, sgn)))
        | .guardA j sz sgn => Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, sz, sgn))))
        | .hidden a b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (a, b))))
      left_inv := fun
        | Sum.inl _ | Sum.inr (Sum.inl ()) | Sum.inr (Sum.inr (Sum.inl _))
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => rfl
      right_inv := fun
        | .shell _ | .decoyD | .guardM _ _ | .guardA _ _ _ | .hidden _ _ => rfl }

/-- Helper to split a sum over `TwoCrownIdx` into its five families. -/
lemma tc_sum_split {β : Type*} [AddCommMonoid β] (f : TwoCrownIdx → β) :
    ∑ x : TwoCrownIdx, f x =
      (∑ i : Fin (16 ^ 2), f (.shell (.basis i))) +
      f (.shell .bal) +
      f (.shell (.crown true)) + f (.shell (.crown false)) +
      f .decoyD +
      (∑ j : Fin 3, (f (.guardM j true) + f (.guardM j false))) +
      (∑ j : Fin 3, (f (.guardA j true true) + f (.guardA j true false) +
                     f (.guardA j false true) + f (.guardA j false false))) +
      (f (.hidden true true) + f (.hidden true false) +
       f (.hidden false true) + f (.hidden false false)) := by
  let e : (Fin (16 ^ 2) ⊕ Unit ⊕ Bool) ⊕ Unit ⊕ (Fin 3 × Bool) ⊕
      (Fin 3 × Bool × Bool) ⊕ (Bool × Bool) ≃ TwoCrownIdx :=
    { toFun := fun
        | Sum.inl (Sum.inl i) => .shell (.basis i)
        | Sum.inl (Sum.inr (Sum.inl ())) => .shell .bal
        | Sum.inl (Sum.inr (Sum.inr s)) => .shell (.crown s)
        | Sum.inr (Sum.inl ()) => .decoyD
        | Sum.inr (Sum.inr (Sum.inl (j, sgn))) => .guardM j sgn
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, sz, sgn)))) => .guardA j sz sgn
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (a, b)))) => .hidden a b
      invFun := fun
        | .shell (.basis i) => Sum.inl (Sum.inl i)
        | .shell .bal => Sum.inl (Sum.inr (Sum.inl ()))
        | .shell (.crown s) => Sum.inl (Sum.inr (Sum.inr s))
        | .decoyD => Sum.inr (Sum.inl ())
        | .guardM j sgn => Sum.inr (Sum.inr (Sum.inl (j, sgn)))
        | .guardA j sz sgn => Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, sz, sgn))))
        | .hidden a b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (a, b))))
      left_inv := fun
        | Sum.inl (Sum.inl _) | Sum.inl (Sum.inr (Sum.inl ())) | Sum.inl (Sum.inr (Sum.inr _))
        | Sum.inr (Sum.inl ()) | Sum.inr (Sum.inr (Sum.inl _))
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => rfl
      right_inv := fun
        | .shell (.basis _) | .shell .bal | .shell (.crown _) | .decoyD
        | .guardM _ _ | .guardA _ _ _ | .hidden _ _ => rfl }
  rw [← Equiv.sum_comp e]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type, Fintype.sum_bool,
    e, Equiv.coe_fn_mk]
  ac_rfl

/-- Support shell vectors `s : TwoCrownShellIdx → TwoCrownCoord → ℝ`. -/
noncomputable def tcShellVec : TwoCrownShellIdx → TwoCrownCoord → ℝ
  | .basis _, Sum.inl () => tcCs
  | .basis _, Sum.inr (Sum.inl ()) => 0
  | .basis i, Sum.inr (Sum.inr k) => if k = i then tcRs else 0
  | .bal, Sum.inl () => tcCs
  | .bal, Sum.inr (Sum.inl ()) => 0
  | .bal, Sum.inr (Sum.inr _) => -tcRs / 16
  | .crown _, Sum.inl () => tcChi
  | .crown sgn, Sum.inr (Sum.inl ()) => bSign sgn * tcRhi
  | .crown _, Sum.inr (Sum.inr _) => 0

/-- All `282` distinct unit vectors of Wall 9B in `ℝ^{258}`. -/
noncomputable def tcVec : TwoCrownIdx → TwoCrownCoord → ℝ
  | .shell s, c => tcShellVec s c
  | .decoyD, Sum.inl () => tcCD
  | .decoyD, Sum.inr (Sum.inl ()) => 0
  | .decoyD, Sum.inr (Sum.inr k) => tcRD * walsh256 wIdx3 k
  | .guardM _ _, Sum.inl () => tcCm
  | .guardM _ _, Sum.inr (Sum.inl ()) => 0
  | .guardM j sgn, Sum.inr (Sum.inr k) =>
      bSign sgn * tcPm j * walsh256 (fin3To4 j) k - tcQm j * walsh256 wIdx3 k
  | .guardA _ _ _, Sum.inl () => tcCa
  | .guardA j sz _, Sum.inr (Sum.inl ()) => bSign sz * tcQa j
  | .guardA j _ sgn, Sum.inr (Sum.inr k) => bSign sgn * tcPa j * walsh256 (fin3To4 j) k
  | .hidden _ _, Sum.inl () => tcG
  | .hidden _ _, Sum.inr (Sum.inl ()) => 0
  | .hidden a b, Sum.inr (Sum.inr k) =>
      tcAlpha * (bSign a * walsh256 wIdx0 k + bSign b * walsh256 wIdx1 k +
        bSign a * bSign b * walsh256 wIdx2 k)

/-- Multiplicities: `20000` per hidden vertex, `16000` for decoy `D`, `1` for every other safe point. -/
def tcCount : TwoCrownIdx → ℕ
  | .hidden _ _ => 20000
  | .decoyD => 16000
  | _ => 1

/-- Safe vs hidden partition (`B` = safe, `G` = hidden tetrahedron). -/
def tcIsSafe : TwoCrownIdx → Bool
  | .hidden _ _ => false
  | _ => true

lemma dotR_tc_split (u v : TwoCrownCoord → ℝ) :
    dotR u v = u (Sum.inl ()) * v (Sum.inl ()) +
      u (Sum.inr (Sum.inl ())) * v (Sum.inr (Sum.inl ())) +
      ∑ k : Fin (16 ^ 2), u (Sum.inr (Sum.inr k)) * v (Sum.inr (Sum.inr k)) := by
  rw [dotR, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sum_type, Fintype.sum_unique]
  ring

/-- Every point of Wall 9B has exact unit norm (`‖tcVec x‖² = 1`). -/
theorem tcVec_unit_norm (x : TwoCrownIdx) : dotR (tcVec x) (tcVec x) = 1 := by
  have hb := tc_param_bounds
  rw [dotR_tc_split]
  cases x with
  | shell s =>
      cases s with
      | basis i =>
          simp only [tcVec, tcShellVec, mul_zero, add_zero]
          have hsum : ∑ k : Fin (16 ^ 2), (if k = i then tcRs else 0) * (if k = i then tcRs else 0) =
              tcRs ^ 2 := by
            have hrew : ∀ k : Fin (16 ^ 2),
                (if k = i then tcRs else 0) * (if k = i then tcRs else 0) =
                if k = i then tcRs ^ 2 else 0 := fun k => by split_ifs <;> ring
            simp_rw [hrew, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          rw [hsum, ← sq, hb.1.1]; dsimp [tcCs]; norm_num
      | bal =>
          simp only [tcVec, tcShellVec, mul_zero, add_zero, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          push_cast; rw [show (-tcRs / 16) * (-tcRs / 16) = tcRs ^ 2 / 256 by ring, ← sq, hb.1.1]
          dsimp [tcCs]; norm_num
      | crown sgn =>
          simp only [tcVec, tcShellVec, mul_zero, Finset.sum_const_zero, add_zero]
          rw [show bSign sgn * tcRhi * (bSign sgn * tcRhi) = bSign sgn ^ 2 * tcRhi ^ 2 by ring,
            bSign_sq, one_mul, ← sq, hb.2.1.1, hb.2.2.1.1]; norm_num
  | decoyD =>
      simp only [tcVec, mul_zero, add_zero]
      have hsum : ∑ k : Fin (16 ^ 2), tcRD * walsh256 wIdx3 k * (tcRD * walsh256 wIdx3 k) = tcRD ^ 2 := by
        have hrew : ∀ k : Fin (16 ^ 2),
            tcRD * walsh256 wIdx3 k * (tcRD * walsh256 wIdx3 k) =
            tcRD ^ 2 * (walsh256 wIdx3 k * walsh256 wIdx3 k) := fun _ => by ring
        simp_rw [hrew, ← Finset.mul_sum, walsh256_dot_self, mul_one]
      rw [hsum, ← sq, hb.2.2.2.2.1.1]; dsimp [tcCD]; norm_num
  | guardM j sgn =>
      simp only [tcVec, mul_zero, add_zero]
      have hne : fin3To4 j ≠ wIdx3 := by fin_cases j <;> decide
      have hsum : ∑ k : Fin (16 ^ 2),
          (bSign sgn * tcPm j * walsh256 (fin3To4 j) k - tcQm j * walsh256 wIdx3 k) *
          (bSign sgn * tcPm j * walsh256 (fin3To4 j) k - tcQm j * walsh256 wIdx3 k) =
          tcPm j ^ 2 + tcQm j ^ 2 := by
        have hexp : ∀ k : Fin (16 ^ 2),
            (bSign sgn * tcPm j * walsh256 (fin3To4 j) k - tcQm j * walsh256 wIdx3 k) *
            (bSign sgn * tcPm j * walsh256 (fin3To4 j) k - tcQm j * walsh256 wIdx3 k) =
            (bSign sgn ^ 2 * tcPm j ^ 2) * (walsh256 (fin3To4 j) k * walsh256 (fin3To4 j) k) +
            (-2 * bSign sgn * tcPm j * tcQm j) * (walsh256 (fin3To4 j) k * walsh256 wIdx3 k) +
            tcQm j ^ 2 * (walsh256 wIdx3 k * walsh256 wIdx3 k) := fun _ => by ring
        simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, walsh256_dot_self,
          walsh256_orthonormal, hne, ite_false, bSign_sq]; ring
      rw [hsum, ← sq]
      fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one]
      · rw [hb.2.2.2.2.2.1.1]; dsimp [tcCm, tcPm]; norm_num
      · rw [hb.2.2.2.2.2.2.1.1]; dsimp [tcCm, tcPm]; norm_num
      · change tcCm ^ 2 + (tcPm 2 ^ 2 + tcQm 2 ^ 2) = 1
        rw [hb.2.2.2.2.2.2.2.1.1]; dsimp [tcCm, tcPm]; norm_num
  | guardA j sz sgn =>
      simp only [tcVec]
      have hsum : ∑ k : Fin (16 ^ 2),
          bSign sgn * tcPa j * walsh256 (fin3To4 j) k * (bSign sgn * tcPa j * walsh256 (fin3To4 j) k) =
          tcPa j ^ 2 := by
        have hexp : ∀ k : Fin (16 ^ 2),
            bSign sgn * tcPa j * walsh256 (fin3To4 j) k * (bSign sgn * tcPa j * walsh256 (fin3To4 j) k) =
            (bSign sgn ^ 2 * tcPa j ^ 2) * (walsh256 (fin3To4 j) k * walsh256 (fin3To4 j) k) :=
          fun _ => by ring
        simp_rw [hexp, ← Finset.mul_sum, walsh256_dot_self, bSign_sq]; ring
      rw [hsum, ← sq, show bSign sz * tcQa j * (bSign sz * tcQa j) = bSign sz ^ 2 * tcQa j ^ 2 by ring,
        bSign_sq, one_mul]
      fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one]
      · rw [hb.2.2.2.2.2.2.2.2.1.1]; dsimp [tcCa, tcPa]; norm_num
      · rw [hb.2.2.2.2.2.2.2.2.2.1.1]; dsimp [tcCa, tcPa]; norm_num
      · change tcCa ^ 2 + tcQa 2 ^ 2 + tcPa 2 ^ 2 = 1
        rw [hb.2.2.2.2.2.2.2.2.2.2.1]; dsimp [tcCa, tcPa]; norm_num
  | hidden a b =>
      simp only [tcVec, mul_zero, add_zero]
      have hsum : ∑ k : Fin (16 ^ 2),
          tcAlpha * (bSign a * walsh256 wIdx0 k + bSign b * walsh256 wIdx1 k +
            bSign a * bSign b * walsh256 wIdx2 k) *
          (tcAlpha * (bSign a * walsh256 wIdx0 k + bSign b * walsh256 wIdx1 k +
            bSign a * bSign b * walsh256 wIdx2 k)) = 3 * tcAlpha ^ 2 := by
        have hexp : ∀ k : Fin (16 ^ 2),
            tcAlpha * (bSign a * walsh256 wIdx0 k + bSign b * walsh256 wIdx1 k +
              bSign a * bSign b * walsh256 wIdx2 k) *
            (tcAlpha * (bSign a * walsh256 wIdx0 k + bSign b * walsh256 wIdx1 k +
              bSign a * bSign b * walsh256 wIdx2 k)) =
            (tcAlpha ^ 2 * bSign a ^ 2) * (walsh256 wIdx0 k * walsh256 wIdx0 k) +
            (tcAlpha ^ 2 * bSign b ^ 2) * (walsh256 wIdx1 k * walsh256 wIdx1 k) +
            (tcAlpha ^ 2 * bSign a ^ 2 * bSign b ^ 2) * (walsh256 wIdx2 k * walsh256 wIdx2 k) +
            (2 * tcAlpha ^ 2 * bSign a * bSign b) * (walsh256 wIdx0 k * walsh256 wIdx1 k) +
            (2 * tcAlpha ^ 2 * bSign a ^ 2 * bSign b) * (walsh256 wIdx0 k * walsh256 wIdx2 k) +
            (2 * tcAlpha ^ 2 * bSign a * bSign b ^ 2) * (walsh256 wIdx1 k * walsh256 wIdx2 k) :=
          fun _ => by ring
        simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, walsh256_dot_self,
          walsh256_orthonormal, bSign_sq]
        have h01 : wIdx0 ≠ wIdx1 := by decide
        have h02 : wIdx0 ≠ wIdx2 := by decide
        have h12 : wIdx1 ≠ wIdx2 := by decide
        simp only [h01, h02, h12, ite_false]; ring
      rw [hsum, ← sq, hb.2.2.2.1.2.1]; dsimp [tcG]; norm_num

/-- Every dot product involving a safe point in Wall 9B is strictly positive (`> 9/1000`). -/
theorem tc_strict_safety :
    ∀ x y : TwoCrownIdx, tcIsSafe x = true → 9 / 1000 < dotR (tcVec x) (tcVec y) := by
  have hb := tc_param_bounds
  have hrs2 := hb.1.1; have hrs_lo := hb.1.2.1; have hrs_hi := hb.1.2.2
  have hchi2 := hb.2.1.1; have hchi_lo := hb.2.1.2.1; have hchi_hi := hb.2.1.2.2
  have hrhi2 := hb.2.2.1.1; have hrhi_lo := hb.2.2.1.2.1; have hrhi_hi := hb.2.2.1.2.2
  have hal_lo := hb.2.2.2.1.2.2.1; have hal_hi := hb.2.2.2.1.2.2.2
  have hrD_lo := hb.2.2.2.2.1.2.1; have hrD_hi := hb.2.2.2.2.1.2.2
  have hqm_lo : ∀ j : Fin 3, 5504 / 10000 < tcQm j := fun j => by
    fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one]
    · linarith [hb.2.2.2.2.2.1.2.1]
    · linarith [hb.2.2.2.2.2.2.1.2.1]
    · change 5504 / 10000 < tcQm 2; linarith [hb.2.2.2.2.2.2.2.1.2.1]
  have hqm_hi : ∀ j : Fin 3, tcQm j < 5705 / 10000 := fun j => by
    fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one]
    · linarith [hb.2.2.2.2.2.1.2.2]
    · linarith [hb.2.2.2.2.2.2.1.2.2]
    · change tcQm 2 < 5705 / 10000; linarith [hb.2.2.2.2.2.2.2.1.2.2]
  have hqa_lo : ∀ j : Fin 3, 2431 / 10000 < tcQa j := fun j => by
    fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one]
    · linarith [hb.2.2.2.2.2.2.2.2.1.2.1]
    · linarith [hb.2.2.2.2.2.2.2.2.2.1.2.1]
    · change 2431 / 10000 < tcQa 2; linarith [hb.2.2.2.2.2.2.2.2.2.2.2.1]
  have hqa_hi : ∀ j : Fin 3, tcQa j < 2684 / 10000 := fun j => by
    fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one]
    · linarith [hb.2.2.2.2.2.2.2.2.1.2.2]
    · linarith [hb.2.2.2.2.2.2.2.2.2.1.2.2]
    · change tcQa 2 < 2684 / 10000; linarith [hb.2.2.2.2.2.2.2.2.2.2.2.2]
  have hpm_hi : ∀ j : Fin 3, tcPm j ≤ 57 / 100 := fun j => by
    fin_cases j <;> dsimp [tcPm] <;> norm_num
  have hpm_pos : ∀ j : Fin 3, 0 < tcPm j := fun j => by
    fin_cases j <;> dsimp [tcPm] <;> norm_num
  have hpa_hi : ∀ j : Fin 3, tcPa j ≤ 65 / 100 := fun j => by
    fin_cases j <;> dsimp [tcPa] <;> norm_num
  have hpa_pos : ∀ j : Fin 3, 0 < tcPa j := fun j => by
    fin_cases j <;> dsimp [tcPa] <;> norm_num
  have hcs : tcCs = 13 / 50 := rfl
  have hcD : tcCD = 7 / 10 := rfl
  have hcm : tcCm = 61 / 100 := rfl
  have hca : tcCa = 72 / 100 := rfl
  have hg : tcG = 495 / 1000 := rfl
  have hdot_basis : ∀ (i : Fin (16 ^ 2)) (v : TwoCrownCoord → ℝ),
      dotR (tcVec (.shell (.basis i))) v = tcCs * v (Sum.inl ()) + tcRs * v (Sum.inr (Sum.inr i)) := by
    intro i v; rw [dotR_tc_split]; simp only [tcVec, tcShellVec, zero_mul, add_zero]
    have hrew : ∀ k : Fin (16 ^ 2), (if k = i then tcRs else 0) * v (Sum.inr (Sum.inr k)) =
        if k = i then tcRs * v (Sum.inr (Sum.inr k)) else 0 := fun k => by split_ifs <;> simp
    simp_rw [hrew, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hdot_bal : ∀ v : TwoCrownCoord → ℝ,
      dotR (tcVec (.shell .bal)) v =
        tcCs * v (Sum.inl ()) - (tcRs / 16) * ∑ k : Fin (16 ^ 2), v (Sum.inr (Sum.inr k)) := by
    intro v; rw [dotR_tc_split]; simp only [tcVec, tcShellVec, zero_mul, add_zero]
    rw [← Finset.mul_sum]; ring
  have hdot_crown : ∀ (s : Bool) (v : TwoCrownCoord → ℝ),
      dotR (tcVec (.shell (.crown s))) v =
        tcChi * v (Sum.inl ()) + bSign s * tcRhi * v (Sum.inr (Sum.inl ())) := by
    intro s v; rw [dotR_tc_split]
    simp only [tcVec, tcShellVec, zero_mul, Finset.sum_const_zero, add_zero]
  have hsum0_D : ∑ k : Fin (16 ^ 2), tcVec .decoyD (Sum.inr (Sum.inr k)) = 0 := by
    simp only [tcVec, ← Finset.mul_sum, walsh256_sum_zero, mul_zero]
  have hsum0_M : ∀ j sgn, ∑ k : Fin (16 ^ 2), tcVec (.guardM j sgn) (Sum.inr (Sum.inr k)) = 0 := by
    intro j sgn
    simp only [tcVec, Finset.sum_sub_distrib, ← Finset.mul_sum, walsh256_sum_zero, mul_zero, sub_zero]
  have hsum0_A : ∀ j sz sgn, ∑ k : Fin (16 ^ 2), tcVec (.guardA j sz sgn) (Sum.inr (Sum.inr k)) = 0 := by
    intro j sz sgn
    simp only [tcVec, ← Finset.mul_sum, walsh256_sum_zero, mul_zero]
  have hsum0_G : ∀ a b, ∑ k : Fin (16 ^ 2), tcVec (.hidden a b) (Sum.inr (Sum.inr k)) = 0 := by
    intro a b
    simp only [tcVec, ← Finset.mul_sum, Finset.sum_add_distrib, walsh256_sum_zero, mul_zero, add_zero]
  have hDM : ∀ j sgn, dotR (tcVec .decoyD) (tcVec (.guardM j sgn)) = tcCD * tcCm - tcRD * tcQm j := by
    intro j sgn; rw [dotR_tc_split]; simp only [tcVec, mul_zero, add_zero]
    have hne : wIdx3 ≠ fin3To4 j := by fin_cases j <;> decide
    have hexp : ∀ k : Fin (16 ^ 2),
        tcRD * walsh256 wIdx3 k * (bSign sgn * tcPm j * walsh256 (fin3To4 j) k - tcQm j * walsh256 wIdx3 k) =
        (tcRD * bSign sgn * tcPm j) * (walsh256 wIdx3 k * walsh256 (fin3To4 j) k) -
        (tcRD * tcQm j) * (walsh256 wIdx3 k * walsh256 wIdx3 k) := fun _ => by ring
    simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, walsh256_dot_self,
      walsh256_orthonormal, hne, ite_false]; ring
  have hDA : ∀ j sz sgn, dotR (tcVec .decoyD) (tcVec (.guardA j sz sgn)) = tcCD * tcCa := by
    intro j sz sgn; rw [dotR_tc_split]; simp only [tcVec, zero_mul, add_zero]
    have hne : wIdx3 ≠ fin3To4 j := by fin_cases j <;> decide
    have hexp : ∀ k : Fin (16 ^ 2),
        tcRD * walsh256 wIdx3 k * (bSign sgn * tcPa j * walsh256 (fin3To4 j) k) =
        (tcRD * bSign sgn * tcPa j) * (walsh256 wIdx3 k * walsh256 (fin3To4 j) k) := fun _ => by ring
    simp_rw [hexp, ← Finset.mul_sum, walsh256_orthonormal, hne, ite_false]; ring
  have hDG : ∀ a b, dotR (tcVec .decoyD) (tcVec (.hidden a b)) = tcCD * tcG := by
    intro a b; rw [dotR_tc_split]; simp only [tcVec, mul_zero, add_zero]
    have h30 : wIdx3 ≠ wIdx0 := by decide
    have h31 : wIdx3 ≠ wIdx1 := by decide
    have h32 : wIdx3 ≠ wIdx2 := by decide
    have hexp : ∀ k : Fin (16 ^ 2),
        tcRD * walsh256 wIdx3 k *
          (tcAlpha * (bSign a * walsh256 wIdx0 k + bSign b * walsh256 wIdx1 k +
            bSign a * bSign b * walsh256 wIdx2 k)) =
        (tcRD * tcAlpha * bSign a) * (walsh256 wIdx3 k * walsh256 wIdx0 k) +
        (tcRD * tcAlpha * bSign b) * (walsh256 wIdx3 k * walsh256 wIdx1 k) +
        (tcRD * tcAlpha * bSign a * bSign b) * (walsh256 wIdx3 k * walsh256 wIdx2 k) := fun _ => by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, walsh256_orthonormal,
      h30, h31, h32, ite_false]; ring
  have hMM : ∀ j1 s1 j2 s2,
      dotR (tcVec (.guardM j1 s1)) (tcVec (.guardM j2 s2)) =
        tcCm ^ 2 + tcQm j1 * tcQm j2 +
          if j1 = j2 then bSign s1 * bSign s2 * tcPm j1 * tcPm j2 else 0 := by
    intro j1 s1 j2 s2; rw [dotR_tc_split]; simp only [tcVec, mul_zero, add_zero]
    have hne1 : fin3To4 j1 ≠ wIdx3 := by fin_cases j1 <;> decide
    have hne2 : wIdx3 ≠ fin3To4 j2 := by fin_cases j2 <;> decide
    have hiff : (fin3To4 j1 = fin3To4 j2) ↔ (j1 = j2) := by
      fin_cases j1 <;> fin_cases j2 <;> decide
    have hexp : ∀ k : Fin (16 ^ 2),
        (bSign s1 * tcPm j1 * walsh256 (fin3To4 j1) k - tcQm j1 * walsh256 wIdx3 k) *
        (bSign s2 * tcPm j2 * walsh256 (fin3To4 j2) k - tcQm j2 * walsh256 wIdx3 k) =
        (bSign s1 * bSign s2 * tcPm j1 * tcPm j2) * (walsh256 (fin3To4 j1) k * walsh256 (fin3To4 j2) k) -
        (bSign s1 * tcPm j1 * tcQm j2) * (walsh256 (fin3To4 j1) k * walsh256 wIdx3 k) -
        (tcQm j1 * bSign s2 * tcPm j2) * (walsh256 wIdx3 k * walsh256 (fin3To4 j2) k) +
        (tcQm j1 * tcQm j2) * (walsh256 wIdx3 k * walsh256 wIdx3 k) := fun _ => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      walsh256_dot_self, walsh256_orthonormal, hne1, hne2, ite_false, hiff]
    split_ifs <;> ring
  have hMA : ∀ j1 s1 j2 sz2 s2,
      dotR (tcVec (.guardM j1 s1)) (tcVec (.guardA j2 sz2 s2)) =
        tcCm * tcCa + if j1 = j2 then bSign s1 * bSign s2 * tcPm j1 * tcPa j2 else 0 := by
    intro j1 s1 j2 sz2 s2; rw [dotR_tc_split]; simp only [tcVec, zero_mul, add_zero]
    have hne2 : wIdx3 ≠ fin3To4 j2 := by fin_cases j2 <;> decide
    have hiff : (fin3To4 j1 = fin3To4 j2) ↔ (j1 = j2) := by
      fin_cases j1 <;> fin_cases j2 <;> decide
    have hexp : ∀ k : Fin (16 ^ 2),
        (bSign s1 * tcPm j1 * walsh256 (fin3To4 j1) k - tcQm j1 * walsh256 wIdx3 k) *
        (bSign s2 * tcPa j2 * walsh256 (fin3To4 j2) k) =
        (bSign s1 * bSign s2 * tcPm j1 * tcPa j2) * (walsh256 (fin3To4 j1) k * walsh256 (fin3To4 j2) k) -
        (tcQm j1 * bSign s2 * tcPa j2) * (walsh256 wIdx3 k * walsh256 (fin3To4 j2) k) := fun _ => by ring
    simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, walsh256_orthonormal,
      hne2, ite_false, hiff]
    split_ifs <;> ring
  have hAA : ∀ j1 sz1 s1 j2 sz2 s2,
      dotR (tcVec (.guardA j1 sz1 s1)) (tcVec (.guardA j2 sz2 s2)) =
        tcCa ^ 2 + bSign sz1 * bSign sz2 * tcQa j1 * tcQa j2 +
          if j1 = j2 then bSign s1 * bSign s2 * tcPa j1 * tcPa j2 else 0 := by
    intro j1 sz1 s1 j2 sz2 s2; rw [dotR_tc_split]; simp only [tcVec]
    have hiff : (fin3To4 j1 = fin3To4 j2) ↔ (j1 = j2) := by
      fin_cases j1 <;> fin_cases j2 <;> decide
    have hexp : ∀ k : Fin (16 ^ 2),
        (bSign s1 * tcPa j1 * walsh256 (fin3To4 j1) k) * (bSign s2 * tcPa j2 * walsh256 (fin3To4 j2) k) =
        (bSign s1 * bSign s2 * tcPa j1 * tcPa j2) * (walsh256 (fin3To4 j1) k * walsh256 (fin3To4 j2) k) :=
      fun _ => by ring
    simp_rw [hexp, ← Finset.mul_sum, walsh256_orthonormal, hiff]
    split_ifs <;> ring
  have hMG_ge : ∀ j sgn a b, tcCm * tcG - tcPm j * tcAlpha ≤ dotR (tcVec (.guardM j sgn)) (tcVec (.hidden a b)) := by
    intro j sgn a b; rw [dotR_tc_split]; simp only [tcVec, mul_zero, add_zero]
    have hne30 : wIdx3 ≠ wIdx0 := by decide
    have hne31 : wIdx3 ≠ wIdx1 := by decide
    have hne32 : wIdx3 ≠ wIdx2 := by decide
    have hexp : ∀ k : Fin (16 ^ 2),
        (bSign sgn * tcPm j * walsh256 (fin3To4 j) k - tcQm j * walsh256 wIdx3 k) *
        (tcAlpha * (bSign a * walsh256 wIdx0 k + bSign b * walsh256 wIdx1 k +
          bSign a * bSign b * walsh256 wIdx2 k)) =
        (bSign sgn * tcPm j * tcAlpha * bSign a) * (walsh256 (fin3To4 j) k * walsh256 wIdx0 k) +
        (bSign sgn * tcPm j * tcAlpha * bSign b) * (walsh256 (fin3To4 j) k * walsh256 wIdx1 k) +
        (bSign sgn * tcPm j * tcAlpha * bSign a * bSign b) * (walsh256 (fin3To4 j) k * walsh256 wIdx2 k) -
        (tcQm j * tcAlpha * bSign a) * (walsh256 wIdx3 k * walsh256 wIdx0 k) -
        (tcQm j * tcAlpha * bSign b) * (walsh256 wIdx3 k * walsh256 wIdx1 k) -
        (tcQm j * tcAlpha * bSign a * bSign b) * (walsh256 wIdx3 k * walsh256 wIdx2 k) := fun _ => by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      walsh256_orthonormal, hne30, hne31, hne32, ite_false]
    have hcoeff : -1 ≤ bSign sgn * bSign a * (if fin3To4 j = wIdx0 then (1 : ℝ) else 0) +
        bSign sgn * bSign b * (if fin3To4 j = wIdx1 then 1 else 0) +
        bSign sgn * bSign a * bSign b * (if fin3To4 j = wIdx2 then 1 else 0) := by
      fin_cases j <;> cases sgn <;> cases a <;> cases b <;>
        simp [fin3To4, wIdx0, wIdx1, wIdx2, bSign]
    have hsum_eq :
        bSign sgn * tcPm j * tcAlpha * bSign a * (if fin3To4 j = wIdx0 then (1 : ℝ) else 0) +
        bSign sgn * tcPm j * tcAlpha * bSign b * (if fin3To4 j = wIdx1 then 1 else 0) +
        bSign sgn * tcPm j * tcAlpha * bSign a * bSign b * (if fin3To4 j = wIdx2 then 1 else 0) -
        tcQm j * tcAlpha * bSign a * 0 - tcQm j * tcAlpha * bSign b * 0 -
        tcQm j * tcAlpha * bSign a * bSign b * 0 =
        (tcPm j * tcAlpha) * (bSign sgn * bSign a * (if fin3To4 j = wIdx0 then (1 : ℝ) else 0) +
          bSign sgn * bSign b * (if fin3To4 j = wIdx1 then 1 else 0) +
          bSign sgn * bSign a * bSign b * (if fin3To4 j = wIdx2 then 1 else 0)) := by ring
    rw [hsum_eq]
    have hpos : 0 < tcPm j * tcAlpha := mul_pos (hpm_pos j) (by linarith only [hal_lo])
    nlinarith only [hcoeff, hpos]
  have hAG_ge : ∀ j sz sgn a b, tcCa * tcG - tcPa j * tcAlpha ≤ dotR (tcVec (.guardA j sz sgn)) (tcVec (.hidden a b)) := by
    intro j sz sgn a b; rw [dotR_tc_split]; simp only [tcVec, mul_zero, add_zero]
    have hexp : ∀ k : Fin (16 ^ 2),
        (bSign sgn * tcPa j * walsh256 (fin3To4 j) k) *
        (tcAlpha * (bSign a * walsh256 wIdx0 k + bSign b * walsh256 wIdx1 k +
          bSign a * bSign b * walsh256 wIdx2 k)) =
        (bSign sgn * tcPa j * tcAlpha * bSign a) * (walsh256 (fin3To4 j) k * walsh256 wIdx0 k) +
        (bSign sgn * tcPa j * tcAlpha * bSign b) * (walsh256 (fin3To4 j) k * walsh256 wIdx1 k) +
        (bSign sgn * tcPa j * tcAlpha * bSign a * bSign b) * (walsh256 (fin3To4 j) k * walsh256 wIdx2 k) :=
      fun _ => by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, walsh256_orthonormal]
    have hcoeff : -1 ≤ bSign sgn * bSign a * (if fin3To4 j = wIdx0 then (1 : ℝ) else 0) +
        bSign sgn * bSign b * (if fin3To4 j = wIdx1 then 1 else 0) +
        bSign sgn * bSign a * bSign b * (if fin3To4 j = wIdx2 then 1 else 0) := by
      fin_cases j <;> cases sgn <;> cases a <;> cases b <;>
        simp [fin3To4, wIdx0, wIdx1, wIdx2, bSign]
    have hsum_eq :
        bSign sgn * tcPa j * tcAlpha * bSign a * (if fin3To4 j = wIdx0 then (1 : ℝ) else 0) +
        bSign sgn * tcPa j * tcAlpha * bSign b * (if fin3To4 j = wIdx1 then 1 else 0) +
        bSign sgn * tcPa j * tcAlpha * bSign a * bSign b * (if fin3To4 j = wIdx2 then 1 else 0) =
        (tcPa j * tcAlpha) * (bSign sgn * bSign a * (if fin3To4 j = wIdx0 then (1 : ℝ) else 0) +
          bSign sgn * bSign b * (if fin3To4 j = wIdx1 then 1 else 0) +
          bSign sgn * bSign a * bSign b * (if fin3To4 j = wIdx2 then 1 else 0)) := by ring
    rw [hsum_eq]
    have hpos : 0 < tcPa j * tcAlpha := mul_pos (hpa_pos j) (by linarith only [hal_lo])
    nlinarith only [hcoeff, hpos]
  intro x y hx
  cases x with
  | hidden _ _ => simp [tcIsSafe] at hx
  | shell s =>
      cases s with
      | basis i =>
          rw [hdot_basis]
          cases y with
          | shell sy =>
              cases sy with
              | basis j =>
                  dsimp [tcVec, tcShellVec]; split_ifs
                  · rw [← sq, ← sq, hrs2]; dsimp [tcCs]; norm_num
                  · dsimp [tcCs]; norm_num
              | bal =>
                  dsimp [tcVec, tcShellVec]; rw [show tcRs * (-tcRs / 16) = -tcRs ^ 2 / 16 by ring, hrs2]
                  dsimp [tcCs]; norm_num
              | crown sgn =>
                  dsimp [tcVec, tcShellVec]; nlinarith only [hchi_lo, hcs]
          | decoyD =>
              dsimp [tcVec]
              have hw := abs_le.1 (le_of_eq (walsh256_abs_eq wIdx3 i))
              have h1 : -(tcRD / 16) ≤ tcRD * walsh256 wIdx3 i := by nlinarith only [hrD_lo, hw.1]
              nlinarith only [hrs_lo, hrs_hi, hrD_lo, hrD_hi, h1, hcs, hcD]
          | guardM j sgn =>
              dsimp [tcVec]
              have hw1 := abs_le.1 (le_of_eq (walsh256_abs_eq (fin3To4 j) i))
              have hw2 := abs_le.1 (le_of_eq (walsh256_abs_eq wIdx3 i))
              have h1 : -(tcPm j / 16) ≤ bSign sgn * tcPm j * walsh256 (fin3To4 j) i := by
                cases sgn <;> simp only [bSign, ite_true, Bool.false_eq_true, ite_false] <;>
                  nlinarith only [hw1.1, hw1.2, hpm_hi j, hpm_pos j]
              have h2 : -(tcQm j / 16) ≤ -(tcQm j * walsh256 wIdx3 i) := by
                nlinarith only [hqm_lo j, hw2.2]
              have hprod : tcRs * (-(tcPm j / 16) - tcQm j / 16) ≤
                  tcRs * (bSign sgn * tcPm j * walsh256 (fin3To4 j) i - tcQm j * walsh256 wIdx3 i) :=
                mul_le_mul_of_nonneg_left (by linarith only [h1, h2]) (by linarith only [hrs_lo])
              nlinarith only [hrs_lo, hrs_hi, hpm_hi j, hqm_hi j, hprod, hcs, hcm]
          | guardA j sz sgn =>
              dsimp [tcVec]
              have hw1 := abs_le.1 (le_of_eq (walsh256_abs_eq (fin3To4 j) i))
              have h1 : -(tcPa j / 16) ≤ bSign sgn * tcPa j * walsh256 (fin3To4 j) i := by
                cases sgn <;> simp only [bSign, ite_true, Bool.false_eq_true, ite_false] <;>
                  nlinarith only [hw1.1, hw1.2, hpa_hi j, hpa_pos j]
              have hprod : tcRs * (-(tcPa j / 16)) ≤
                  tcRs * (bSign sgn * tcPa j * walsh256 (fin3To4 j) i) :=
                mul_le_mul_of_nonneg_left h1 (by linarith only [hrs_lo])
              nlinarith only [hrs_lo, hrs_hi, hpa_hi j, hprod, hcs, hca]
          | hidden a b =>
              dsimp [tcVec]
              have hw0 := abs_le.1 (le_of_eq (walsh256_abs_eq wIdx0 i))
              have hw1 := abs_le.1 (le_of_eq (walsh256_abs_eq wIdx1 i))
              have hw2 := abs_le.1 (le_of_eq (walsh256_abs_eq wIdx2 i))
              have hcomb : -(3 / 16 : ℝ) ≤
                  bSign a * walsh256 wIdx0 i + bSign b * walsh256 wIdx1 i +
                  bSign a * bSign b * walsh256 wIdx2 i := by
                cases a <;> cases b <;>
                  simp only [bSign, ite_true, Bool.false_eq_true, ite_false] <;>
                  linarith only [hw0.1, hw0.2, hw1.1, hw1.2, hw2.1, hw2.2]
              have hprod : -(3 / 16 : ℝ) * (tcRs * tcAlpha) ≤
                  tcRs * (tcAlpha * (bSign a * walsh256 wIdx0 i + bSign b * walsh256 wIdx1 i +
                    bSign a * bSign b * walsh256 wIdx2 i)) := by
                have h1 := mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hcomb (by linarith only [hal_lo])) (by linarith only [hrs_lo])
                convert h1 using 1; ring
              have h0 : wIdx0 = 0 := rfl
              have h1 : wIdx1 = 1 := rfl
              rw [h0, h1] at hprod
              nlinarith only [hrs_lo, hrs_hi, hal_lo, hal_hi, hprod, hcs, hg]
      | bal =>
          rw [hdot_bal]
          cases y with
          | shell sy =>
              cases sy with
              | basis j =>
                  rw [← hdot_bal, dotR_comm, hdot_basis]; dsimp [tcVec, tcShellVec]
                  rw [show tcRs * (-tcRs / 16) = -tcRs ^ 2 / 16 by ring, hrs2]; dsimp [tcCs]; norm_num
              | bal => rw [← hdot_bal, tcVec_unit_norm]; norm_num
              | crown sgn =>
                  simp only [tcVec, tcShellVec, Finset.sum_const_zero, mul_zero, sub_zero]
                  nlinarith only [hchi_lo, hcs]
          | decoyD => rw [hsum0_D]; dsimp [tcVec, tcCs, tcCD]; norm_num
          | guardM j sgn => rw [hsum0_M]; dsimp [tcVec, tcCs, tcCm]; norm_num
          | guardA j sz sgn => rw [hsum0_A]; dsimp [tcVec, tcCs, tcCa]; norm_num
          | hidden a b => rw [hsum0_G]; dsimp [tcVec, tcCs, tcG]; norm_num
      | crown s =>
          rw [hdot_crown]
          cases y with
          | shell sy =>
              cases sy with
              | basis j => dsimp [tcVec, tcShellVec]; nlinarith only [hchi_lo, hcs]
              | bal => dsimp [tcVec, tcShellVec]; nlinarith only [hchi_lo, hcs]
              | crown s2 =>
                  dsimp [tcVec, tcShellVec]
                  cases s <;> cases s2 <;>
                    simp only [bSign, ite_true, Bool.false_eq_true, ite_false] <;>
                    nlinarith only [hchi2, hrhi2]
          | decoyD => dsimp [tcVec]; nlinarith only [hchi_lo, hcD]
          | guardM j sgn => dsimp [tcVec]; nlinarith only [hchi_lo, hcm]
          | guardA j sz sgn =>
              dsimp [tcVec]
              cases s <;> cases sz <;>
                simp only [bSign, ite_true, Bool.false_eq_true, ite_false] <;>
                nlinarith only [hchi_lo, hrhi_lo, hrhi_hi, hqa_lo j, hqa_hi j, hca]
          | hidden a b => dsimp [tcVec]; nlinarith only [hchi_lo, hg]
  | decoyD =>
      cases y with
      | shell sy =>
          cases sy with
          | basis i =>
              rw [dotR_comm, hdot_basis]; dsimp [tcVec]
              have hw := abs_le.1 (le_of_eq (walsh256_abs_eq wIdx3 i))
              have h1 : -(tcRD / 16) ≤ tcRD * walsh256 wIdx3 i := by nlinarith only [hrD_lo, hw.1]
              nlinarith only [hrs_lo, hrs_hi, hrD_lo, hrD_hi, h1, hcs, hcD]
          | bal => rw [dotR_comm, hdot_bal, hsum0_D]; dsimp [tcVec, tcCs, tcCD]; norm_num
          | crown s => rw [dotR_comm, hdot_crown]; dsimp [tcVec]; nlinarith only [hchi_lo, hcD]
      | decoyD => rw [tcVec_unit_norm]; norm_num
      | guardM j sgn => rw [hDM]; nlinarith only [hrD_lo, hrD_hi, hqm_lo j, hqm_hi j, hcD, hcm]
      | guardA j sz sgn => rw [hDA]; dsimp [tcCD, tcCa]; norm_num
      | hidden a b => rw [hDG]; dsimp [tcCD, tcG]; norm_num
  | guardM j sgn =>
      cases y with
      | shell sy =>
          cases sy with
          | basis i =>
              rw [dotR_comm, hdot_basis]; dsimp [tcVec]
              have hw1 := abs_le.1 (le_of_eq (walsh256_abs_eq (fin3To4 j) i))
              have hw2 := abs_le.1 (le_of_eq (walsh256_abs_eq wIdx3 i))
              have h1 : -(tcPm j / 16) ≤ bSign sgn * tcPm j * walsh256 (fin3To4 j) i := by
                cases sgn <;> simp only [bSign, ite_true, Bool.false_eq_true, ite_false] <;>
                  nlinarith only [hw1.1, hw1.2, hpm_hi j, hpm_pos j]
              have h2 : -(tcQm j / 16) ≤ -(tcQm j * walsh256 wIdx3 i) := by
                nlinarith only [hqm_lo j, hw2.2]
              have hprod : tcRs * (-(tcPm j / 16) - tcQm j / 16) ≤
                  tcRs * (bSign sgn * tcPm j * walsh256 (fin3To4 j) i - tcQm j * walsh256 wIdx3 i) :=
                mul_le_mul_of_nonneg_left (by linarith only [h1, h2]) (by linarith only [hrs_lo])
              nlinarith only [hrs_lo, hrs_hi, hpm_hi j, hqm_hi j, hprod, hcs, hcm]
          | bal => rw [dotR_comm, hdot_bal, hsum0_M]; dsimp [tcVec, tcCs, tcCm]; norm_num
          | crown s => rw [dotR_comm, hdot_crown]; dsimp [tcVec]; nlinarith only [hchi_lo, hcm]
      | decoyD => rw [dotR_comm, hDM]; nlinarith only [hrD_lo, hrD_hi, hqm_lo j, hqm_hi j, hcD, hcm]
      | guardM j2 s2 =>
          rw [hMM]; split_ifs with hjj
          · subst hjj
            cases sgn <;> cases s2 <;>
              simp only [bSign, ite_true, Bool.false_eq_true, ite_false] <;>
              nlinarith only [hqm_lo j, hpm_hi j, hpm_pos j, hcm]
          · nlinarith only [hqm_lo j, hqm_lo j2, hcm]
      | guardA j2 sz2 s2 =>
          rw [hMA]; split_ifs with hjj
          · subst hjj
            cases sgn <;> cases s2 <;>
              simp only [bSign, ite_true, Bool.false_eq_true, ite_false] <;>
              nlinarith only [hpm_hi j, hpa_hi j, hpm_pos j, hpa_pos j, hcm, hca]
          · dsimp [tcCm, tcCa]; norm_num
      | hidden a b =>
          have h1 := hMG_ge j sgn a b
          nlinarith only [h1, hpm_hi j, hal_lo, hal_hi, hcm, hg]
  | guardA j sz sgn =>
      cases y with
      | shell sy =>
          cases sy with
          | basis i =>
              rw [dotR_comm, hdot_basis]; dsimp [tcVec]
              have hw1 := abs_le.1 (le_of_eq (walsh256_abs_eq (fin3To4 j) i))
              have h1 : -(tcPa j / 16) ≤ bSign sgn * tcPa j * walsh256 (fin3To4 j) i := by
                cases sgn <;> simp only [bSign, ite_true, Bool.false_eq_true, ite_false] <;>
                  nlinarith only [hw1.1, hw1.2, hpa_hi j, hpa_pos j]
              have hprod : tcRs * (-(tcPa j / 16)) ≤
                  tcRs * (bSign sgn * tcPa j * walsh256 (fin3To4 j) i) :=
                mul_le_mul_of_nonneg_left h1 (by linarith only [hrs_lo])
              nlinarith only [hrs_lo, hrs_hi, hpa_hi j, hprod, hcs, hca]
          | bal => rw [dotR_comm, hdot_bal, hsum0_A]; dsimp [tcVec, tcCs, tcCa]; norm_num
          | crown s =>
              rw [dotR_comm, hdot_crown]; dsimp [tcVec]
              cases s <;> cases sz <;>
                simp only [bSign, ite_true, Bool.false_eq_true, ite_false] <;>
                nlinarith only [hchi_lo, hrhi_lo, hrhi_hi, hqa_lo j, hqa_hi j, hca]
      | decoyD => rw [dotR_comm, hDA]; dsimp [tcCD, tcCa]; norm_num
      | guardM j2 s2 =>
          rw [dotR_comm, hMA]; split_ifs with hjj
          · subst hjj
            cases sgn <;> cases s2 <;>
              simp only [bSign, ite_true, Bool.false_eq_true, ite_false] <;>
              nlinarith only [hpm_hi j2, hpa_hi j2, hpm_pos j2, hpa_pos j2, hcm, hca]
          · dsimp [tcCm, tcCa]; norm_num
      | guardA j2 sz2 s2 =>
          rw [hAA]; split_ifs with hjj
          · subst hjj
            have h1 : -(tcQa j ^ 2) ≤ bSign sz * bSign sz2 * tcQa j * tcQa j := by
              cases sz <;> cases sz2 <;> simp only [bSign, ite_true, Bool.false_eq_true, ite_false] <;>
                nlinarith only [sq_nonneg (tcQa j)]
            have h2 : -(tcPa j ^ 2) ≤ bSign sgn * bSign s2 * tcPa j * tcPa j := by
              cases sgn <;> cases s2 <;> simp only [bSign, ite_true, Bool.false_eq_true, ite_false] <;>
                nlinarith only [sq_nonneg (tcPa j)]
            nlinarith only [h1, h2, hqa_lo j, hqa_hi j, hpa_hi j, hpa_pos j, hca]
          · have h1 : -(tcQa j * tcQa j2) ≤ bSign sz * bSign sz2 * tcQa j * tcQa j2 := by
              cases sz <;> cases sz2 <;> simp only [bSign, ite_true, Bool.false_eq_true, ite_false] <;>
                nlinarith only [hqa_lo j, hqa_lo j2]
            nlinarith only [h1, hqa_lo j, hqa_hi j, hqa_lo j2, hqa_hi j2, hca]
      | hidden a b =>
          have h1 := hAG_ge j sz sgn a b
          nlinarith only [h1, hpa_hi j, hal_lo, hal_hi, hca, hg]

/-- Over `51.78%` (`4,800,000,000 / 96,277² ≈ 51.7841% > 5178/10000 > 1/2`) of all ordered pairs
in Wall 9B have strictly negative inner product. -/
theorem tc_neg_pair_fraction :
    (∀ a1 b1 a2 b2 : Bool, (a1, b1) ≠ (a2, b2) →
      dotR (tcVec (.hidden a1 b1)) (tcVec (.hidden a2 b2)) < 0) ∧
    (5178 / 10000 : ℝ) * ((∑ x : TwoCrownIdx, (tcCount x : ℝ)) ^ 2) <
      ∑ x : TwoCrownIdx, ∑ y : TwoCrownIdx,
        if dotR (tcVec x) (tcVec y) < 0 then (tcCount x : ℝ) * (tcCount y : ℝ) else 0 := by
  have hb := tc_param_bounds
  have hGneg : ∀ a1 b1 a2 b2 : Bool, (a1, b1) ≠ (a2, b2) →
      dotR (tcVec (.hidden a1 b1)) (tcVec (.hidden a2 b2)) < 0 := by
    intro a1 b1 a2 b2 hne
    rw [dotR_tc_split]; simp only [tcVec, mul_zero, add_zero]
    have h01 : wIdx0 ≠ wIdx1 := by decide
    have h02 : wIdx0 ≠ wIdx2 := by decide
    have h10 : wIdx1 ≠ wIdx0 := by decide
    have h12 : wIdx1 ≠ wIdx2 := by decide
    have h20 : wIdx2 ≠ wIdx0 := by decide
    have h21 : wIdx2 ≠ wIdx1 := by decide
    have hexp : ∀ k : Fin (16 ^ 2),
        tcAlpha * (bSign a1 * walsh256 wIdx0 k + bSign b1 * walsh256 wIdx1 k +
          bSign a1 * bSign b1 * walsh256 wIdx2 k) *
        (tcAlpha * (bSign a2 * walsh256 wIdx0 k + bSign b2 * walsh256 wIdx1 k +
          bSign a2 * bSign b2 * walsh256 wIdx2 k)) =
        (tcAlpha ^ 2 * bSign a1 * bSign a2) * (walsh256 wIdx0 k * walsh256 wIdx0 k) +
        (tcAlpha ^ 2 * bSign b1 * bSign b2) * (walsh256 wIdx1 k * walsh256 wIdx1 k) +
        (tcAlpha ^ 2 * bSign a1 * bSign b1 * bSign a2 * bSign b2) * (walsh256 wIdx2 k * walsh256 wIdx2 k) +
        (tcAlpha ^ 2 * bSign a1 * bSign b2) * (walsh256 wIdx0 k * walsh256 wIdx1 k) +
        (tcAlpha ^ 2 * bSign a1 * bSign a2 * bSign b2) * (walsh256 wIdx0 k * walsh256 wIdx2 k) +
        (tcAlpha ^ 2 * bSign b1 * bSign a2) * (walsh256 wIdx1 k * walsh256 wIdx0 k) +
        (tcAlpha ^ 2 * bSign b1 * bSign a2 * bSign b2) * (walsh256 wIdx1 k * walsh256 wIdx2 k) +
        (tcAlpha ^ 2 * bSign a1 * bSign b1 * bSign a2) * (walsh256 wIdx2 k * walsh256 wIdx0 k) +
        (tcAlpha ^ 2 * bSign a1 * bSign b1 * bSign b2) * (walsh256 wIdx2 k * walsh256 wIdx1 k) :=
      fun _ => by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, walsh256_dot_self,
      walsh256_orthonormal, h01, h02, h10, h12, h20, h21, ite_false]
    cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;>
      first | exact False.elim (hne rfl)
            | (simp only [bSign, ite_true, Bool.false_eq_true, ite_false];
               rw [show tcG * tcG = tcG ^ 2 by ring, hb.2.2.2.1.2.1]; dsimp [tcG]; norm_num)
  refine ⟨hGneg, ?_⟩
  have hN : ∑ x : TwoCrownIdx, (tcCount x : ℝ) = 96277 := by
    rw [tc_sum_split]; simp only [tcCount, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; norm_num
  have hneg_ge : (4800000000 : ℝ) ≤
      ∑ x : TwoCrownIdx, ∑ y : TwoCrownIdx,
        if dotR (tcVec x) (tcVec y) < 0 then (tcCount x : ℝ) * (tcCount y : ℝ) else 0 := by
    let F : TwoCrownIdx → ℝ := fun x =>
      ∑ y : TwoCrownIdx, if dotR (tcVec x) (tcVec y) < 0 then (tcCount x : ℝ) * (tcCount y : ℝ) else 0
    have hF_nn : ∀ x, 0 ≤ F x := fun x => Finset.sum_nonneg fun y _ => by split_ifs <;> positivity
    have hG_row : ∀ a1 b1 : Bool, (1200000000 : ℝ) ≤ F (.hidden a1 b1) := by
      intro a1 b1; dsimp [F]; rw [tc_sum_split]
      have hnn1 : 0 ≤ ∑ i : Fin (16 ^ 2),
          (if dotR (tcVec (.hidden a1 b1)) (tcVec (.shell (.basis i))) < 0 then
            (tcCount (.hidden a1 b1) : ℝ) * (tcCount (.shell (.basis i)) : ℝ) else 0) :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
      have hnn2 : 0 ≤ ∑ j : Fin 3,
          ((if dotR (tcVec (.hidden a1 b1)) (tcVec (.guardM j true)) < 0 then
              (tcCount (.hidden a1 b1) : ℝ) * (tcCount (.guardM j true) : ℝ) else 0) +
           (if dotR (tcVec (.hidden a1 b1)) (tcVec (.guardM j false)) < 0 then
              (tcCount (.hidden a1 b1) : ℝ) * (tcCount (.guardM j false) : ℝ) else 0)) :=
        Finset.sum_nonneg fun _ _ => add_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity)
      have hnn3 : 0 ≤ ∑ j : Fin 3,
          ((if dotR (tcVec (.hidden a1 b1)) (tcVec (.guardA j true true)) < 0 then
              (tcCount (.hidden a1 b1) : ℝ) * (tcCount (.guardA j true true) : ℝ) else 0) +
           (if dotR (tcVec (.hidden a1 b1)) (tcVec (.guardA j true false)) < 0 then
              (tcCount (.hidden a1 b1) : ℝ) * (tcCount (.guardA j true false) : ℝ) else 0) +
           (if dotR (tcVec (.hidden a1 b1)) (tcVec (.guardA j false true)) < 0 then
              (tcCount (.hidden a1 b1) : ℝ) * (tcCount (.guardA j false true) : ℝ) else 0) +
           (if dotR (tcVec (.hidden a1 b1)) (tcVec (.guardA j false false)) < 0 then
              (tcCount (.hidden a1 b1) : ℝ) * (tcCount (.guardA j false false) : ℝ) else 0)) :=
        Finset.sum_nonneg fun _ _ => by
          refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_ <;> (split_ifs <;> positivity)
      have hnn_s : ∀ z : TwoCrownIdx,
          0 ≤ (if dotR (tcVec (.hidden a1 b1)) (tcVec z) < 0 then
            (tcCount (.hidden a1 b1) : ℝ) * (tcCount z : ℝ) else 0) := fun _ => by split_ifs <;> positivity
      have h4 : (1200000000 : ℝ) ≤
          (if dotR (tcVec (.hidden a1 b1)) (tcVec (.hidden true true)) < 0 then
            (tcCount (.hidden a1 b1) : ℝ) * (tcCount (.hidden true true) : ℝ) else 0) +
          (if dotR (tcVec (.hidden a1 b1)) (tcVec (.hidden true false)) < 0 then
            (tcCount (.hidden a1 b1) : ℝ) * (tcCount (.hidden true false) : ℝ) else 0) +
          (if dotR (tcVec (.hidden a1 b1)) (tcVec (.hidden false true)) < 0 then
            (tcCount (.hidden a1 b1) : ℝ) * (tcCount (.hidden false true) : ℝ) else 0) +
          (if dotR (tcVec (.hidden a1 b1)) (tcVec (.hidden false false)) < 0 then
            (tcCount (.hidden a1 b1) : ℝ) * (tcCount (.hidden false false) : ℝ) else 0) := by
        cases a1 <;> cases b1
        · simp only [show ¬ dotR (tcVec (.hidden false false)) (tcVec (.hidden false false)) < 0 by
              rw [tcVec_unit_norm]; norm_num,
            hGneg false false true true (by decide),
            hGneg false false true false (by decide),
            hGneg false false false true (by decide), ite_true, ite_false, tcCount]; norm_num
        · simp only [show ¬ dotR (tcVec (.hidden false true)) (tcVec (.hidden false true)) < 0 by
              rw [tcVec_unit_norm]; norm_num,
            hGneg false true true true (by decide),
            hGneg false true true false (by decide),
            hGneg false true false false (by decide), ite_true, ite_false, tcCount]; norm_num
        · simp only [show ¬ dotR (tcVec (.hidden true false)) (tcVec (.hidden true false)) < 0 by
              rw [tcVec_unit_norm]; norm_num,
            hGneg true false true true (by decide),
            hGneg true false false true (by decide),
            hGneg true false false false (by decide), ite_true, ite_false, tcCount]; norm_num
        · simp only [show ¬ dotR (tcVec (.hidden true true)) (tcVec (.hidden true true)) < 0 by
              rw [tcVec_unit_norm]; norm_num,
            hGneg true true true false (by decide),
            hGneg true true false true (by decide),
            hGneg true true false false (by decide), ite_true, ite_false, tcCount]; norm_num
      linarith [hnn1, hnn2, hnn3, hnn_s (.shell .bal), hnn_s (.shell (.crown true)),
        hnn_s (.shell (.crown false)), hnn_s .decoyD, h4]
    change (4800000000 : ℝ) ≤ ∑ x : TwoCrownIdx, F x
    rw [tc_sum_split]
    have hnnA : 0 ≤ ∑ i : Fin (16 ^ 2), F (.shell (.basis i)) := Finset.sum_nonneg fun i _ => hF_nn _
    have hnnB : 0 ≤ ∑ j : Fin 3, (F (.guardM j true) + F (.guardM j false)) :=
      Finset.sum_nonneg fun j _ => add_nonneg (hF_nn _) (hF_nn _)
    have hnnC : 0 ≤ ∑ j : Fin 3, (F (.guardA j true true) + F (.guardA j true false) +
        F (.guardA j false true) + F (.guardA j false false)) :=
      Finset.sum_nonneg fun j _ =>
        add_nonneg (add_nonneg (add_nonneg (hF_nn _) (hF_nn _)) (hF_nn _)) (hF_nn _)
    linarith [hnnA, hnnB, hnnC, hF_nn (.shell .bal), hF_nn (.shell (.crown true)),
      hF_nn (.shell (.crown false)), hF_nn .decoyD,
      hG_row true true, hG_row true false, hG_row false true, hG_row false false]
  rw [hN]; linarith

/-! ### Part 3C. Exact Rational Origin-MVEE (`259` Contacts) & Affine-MVEE (`259×259` Simplex) -/

/-- Exact rational Origin-MVEE dual weights for the `259`-point Two-Crown shell `S_aff`. -/
noncomputable def tcOrigWeight : TwoCrownShellIdx → ℝ
  | .basis _ => (8679 / 8680 : ℝ) / 258
  | .bal     => (1052 / 1085 : ℝ) / 258
  | .crown _ => (230 / 217 : ℝ) / 516

/-- Exact closed-form Origin-MVEE ellipsoid matrix `H₀ = (1/258) M⁻¹` for Two-Crown `S_aff`. -/
noncomputable def tcOrigH0 : Matrix TwoCrownCoord TwoCrownCoord ℝ
  | Sum.inl (), Sum.inl () => 62500 / 639353
  | Sum.inl (), Sum.inr (Sum.inl ()) => 0
  | Sum.inl (), Sum.inr (Sum.inr _) => (-7750 / 639353 : ℝ) / tcRs
  | Sum.inr (Sum.inl ()), Sum.inl () => 0
  | Sum.inr (Sum.inl ()), Sum.inr (Sum.inl ()) => 13562500 / 6063411
  | Sum.inr (Sum.inl ()), Sum.inr (Sum.inr _) => 0
  | Sum.inr (Sum.inr _), Sum.inl () => (-7750 / 639353 : ℝ) / tcRs
  | Sum.inr (Sum.inr _), Sum.inr (Sum.inl ()) => 0
  | Sum.inr (Sum.inr j), Sum.inr (Sum.inr k) =>
      (if j = k then (3100000 / 2890107 : ℝ) else 0) + (-155000 / 343922733 : ℝ)

/-- Exact lifted `259 × 259` Affine-MVEE simplex matrix `S_aff` for Two-Crown (`ℝ^{259}`). -/
noncomputable def tcAffineMat : Matrix (Unit ⊕ TwoCrownCoord) (Unit ⊕ TwoCrownCoord) ℝ :=
  fun r c => match c with
    | Sum.inl () => match r with
        | Sum.inl () => 1
        | Sum.inr x  => tcShellVec (.crown true) x
    | Sum.inr (Sum.inl ()) => match r with
        | Sum.inl () => 1
        | Sum.inr x  => tcShellVec (.crown false) x
    | Sum.inr (Sum.inr (Sum.inl ())) => match r with
        | Sum.inl () => 1
        | Sum.inr x  => tcShellVec .bal x
    | Sum.inr (Sum.inr (Sum.inr k)) => match r with
        | Sum.inl () => 1
        | Sum.inr x  => tcShellVec (.basis k) x

/-- **Exact Rational Two-Crown Origin-MVEE Optimality (`259` Contacts in `ℝ^{258}`):**
1. `tcOrigH0` is positive definite (`tcOrigH0 = (1/258) M⁻¹`);
2. Every shell point `s ∈ S_aff` satisfies `sᵀ tcOrigH0 s = 1` IDENTICALLY;
3. Every PSD matrix `A` enclosing `S_aff` satisfies `det A ≤ det tcOrigH0` (exact KKT optimality!);
4. Every zero-sum horizontal vector `(v₀, v_z, v_h)` has exact quadratic form
   `(62500/639353) v₀² + (13562500/6063411) v_z² + (3100000/2890107) ∑ v_h²`. -/
theorem tc_origin_mvee_exact :
    tcOrigH0.PosDef ∧
    (∀ s : TwoCrownShellIdx, tcShellVec s ⬝ᵥ (tcOrigH0 *ᵥ tcShellVec s) = 1) ∧
    (∀ A : Matrix TwoCrownCoord TwoCrownCoord ℝ, A.PosDef →
      (∀ s : TwoCrownShellIdx, tcShellVec s ⬝ᵥ (A *ᵥ tcShellVec s) ≤ 1) →
      A.det ≤ tcOrigH0.det) ∧
    (∀ (v : TwoCrownCoord → ℝ),
      ∑ k : Fin (16 ^ 2), v (Sum.inr (Sum.inr k)) = 0 →
      v ⬝ᵥ (tcOrigH0 *ᵥ v) =
        (62500 / 639353 : ℝ) * v (Sum.inl ()) ^ 2 +
        (13562500 / 6063411 : ℝ) * v (Sum.inr (Sum.inl ())) ^ 2 +
        (3100000 / 2890107 : ℝ) * ∑ k : Fin (16 ^ 2), v (Sum.inr (Sum.inr k)) ^ 2) := by
  have hb := tc_param_bounds
  have hrs2 := hb.1.1; have hrs_pos : 0 < tcRs := by linarith [hb.1.2.1]
  have hchi2 := hb.2.1.1; have hrhi2 := hb.2.2.1.1
  have hrhi_pos : 0 < tcRhi := by linarith [hb.2.2.1.2.1]
  let M : Matrix TwoCrownCoord TwoCrownCoord ℝ :=
    fun i j => ∑ s : TwoCrownShellIdx, tcOrigWeight s * (tcShellVec s i * tcShellVec s j)
  have hsum_shell : ∀ (f : TwoCrownShellIdx → ℝ),
      ∑ s : TwoCrownShellIdx, f s =
        (∑ i : Fin (16 ^ 2), f (.basis i)) + f .bal + f (.crown true) + f (.crown false) := by
    intro f
    let e : Fin (16 ^ 2) ⊕ Unit ⊕ Bool ≃ TwoCrownShellIdx :=
      { toFun := fun | Sum.inl i => .basis i | Sum.inr (Sum.inl ()) => .bal | Sum.inr (Sum.inr b) => .crown b
        invFun := fun | .basis i => Sum.inl i | .bal => Sum.inr (Sum.inl ()) | .crown b => Sum.inr (Sum.inr b)
        left_inv := fun | Sum.inl _ | Sum.inr (Sum.inl ()) | Sum.inr (Sum.inr _) => rfl
        right_inv := fun | .basis _ | .bal | .crown _ => rfl }
    rw [← Equiv.sum_comp e]
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_bool, e, Equiv.coe_fn_mk]
    ac_rfl
  have hu_nn : ∀ s, 0 ≤ tcOrigWeight s := by
    intro s; cases s <;> dsimp [tcOrigWeight] <;> norm_num
  have hu_pos : ∀ s, 0 < tcOrigWeight s := by
    intro s; cases s <;> dsimp [tcOrigWeight] <;> norm_num
  have hu_sum : ∑ s : TwoCrownShellIdx, tcOrigWeight s = 1 := by
    rw [hsum_shell]; simp only [tcOrigWeight, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; norm_num
  -- Explicit entries of `258 • M`:
  have hM258 : ∀ i j : TwoCrownCoord,
      (258 : ℝ) * M i j = match i, j with
        | Sum.inl (), Sum.inl () => 7867119 / 437500
        | Sum.inl (), Sum.inr (Sum.inl ()) => 0
        | Sum.inl (), Sum.inr (Sum.inr _) => (3419 / 14000 : ℝ) * tcRs
        | Sum.inr (Sum.inl ()), Sum.inl () => 0
        | Sum.inr (Sum.inl ()), Sum.inr (Sum.inl ()) => 6063411 / 13562500
        | Sum.inr (Sum.inl ()), Sum.inr (Sum.inr _) => 0
        | Sum.inr (Sum.inr _), Sum.inl () => (3419 / 14000 : ℝ) * tcRs
        | Sum.inr (Sum.inr _), Sum.inr (Sum.inl ()) => 0
        | Sum.inr (Sum.inr a), Sum.inr (Sum.inr b) =>
            (if a = b then (8679 / 8680 : ℝ) * (2331 / 2500) else 0) +
            (1052 / 1085 : ℝ) * (2331 / 2500) / 256 := by
    intro i j; dsimp only [M]; rw [hsum_shell]
    rcases i with ⟨⟩ | (⟨⟩ | a) <;> rcases j with ⟨⟩ | (⟨⟩ | b)
    · simp only [tcOrigWeight, tcShellVec, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [show tcChi * tcChi = tcChi ^ 2 by ring, hchi2]; dsimp [tcCs]; norm_num
    · simp only [tcOrigWeight, tcShellVec, bSign, ite_true, Bool.false_eq_true, ite_false,
        mul_zero, Finset.sum_const_zero]; ring
    · simp only [tcOrigWeight, tcShellVec, mul_zero]
      have hite : ∑ x : Fin (16 ^ 2), ((8679 / 8680 : ℝ) / 258) * (tcCs * if b = x then tcRs else 0) =
          ((8679 / 8680 : ℝ) / 258) * (tcCs * tcRs) := by
        have hrew : ∀ x : Fin (16 ^ 2),
            ((8679 / 8680 : ℝ) / 258) * (tcCs * if b = x then tcRs else 0) =
            if x = b then ((8679 / 8680 : ℝ) / 258) * (tcCs * tcRs) else 0 := by
          intro x; by_cases hx : x = b
          · subst hx; simp
          · have hbx : b ≠ x := Ne.symm hx; simp [hx, hbx]
        simp_rw [hrew, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hite]; dsimp [tcCs]; ring
    · simp only [tcOrigWeight, tcShellVec, bSign, ite_true, Bool.false_eq_true, ite_false,
        zero_mul, mul_zero, Finset.sum_const_zero]; ring
    · simp only [tcOrigWeight, tcShellVec, bSign, ite_true, Bool.false_eq_true, ite_false,
        mul_zero, Finset.sum_const_zero]
      rw [show 1 * tcRhi * (1 * tcRhi) = tcRhi ^ 2 by ring,
        show -(1 : ℝ) * tcRhi * (-(1 : ℝ) * tcRhi) = tcRhi ^ 2 by ring, hrhi2]; norm_num
    · simp only [tcOrigWeight, tcShellVec, zero_mul, mul_zero, Finset.sum_const_zero]; ring
    · simp only [tcOrigWeight, tcShellVec, zero_mul, mul_zero]
      have hite : ∑ x : Fin (16 ^ 2), ((8679 / 8680 : ℝ) / 258) * ((if a = x then tcRs else 0) * tcCs) =
          ((8679 / 8680 : ℝ) / 258) * (tcRs * tcCs) := by
        have hrew : ∀ x : Fin (16 ^ 2),
            ((8679 / 8680 : ℝ) / 258) * ((if a = x then tcRs else 0) * tcCs) =
            if x = a then ((8679 / 8680 : ℝ) / 258) * (tcRs * tcCs) else 0 := by
          intro x; by_cases hx : x = a
          · subst hx; simp
          · have hax : a ≠ x := Ne.symm hx; simp [hx, hax]
        simp_rw [hrew, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hite]; dsimp [tcCs]; ring
    · simp only [tcOrigWeight, tcShellVec, zero_mul, mul_zero, Finset.sum_const_zero]; ring
    · simp only [tcOrigWeight, tcShellVec, mul_zero]
      have hite : ∑ x : Fin (16 ^ 2), ((8679 / 8680 : ℝ) / 258) *
            ((if a = x then tcRs else 0) * (if b = x then tcRs else 0)) =
          if a = b then ((8679 / 8680 : ℝ) / 258) * tcRs ^ 2 else 0 := by
        have hrew : ∀ x : Fin (16 ^ 2),
            ((8679 / 8680 : ℝ) / 258) * ((if a = x then tcRs else 0) * (if b = x then tcRs else 0)) =
            if x = a then (if a = b then ((8679 / 8680 : ℝ) / 258) * tcRs ^ 2 else 0) else 0 := by
          intro x; by_cases hx : x = a
          · subst hx; by_cases hab : x = b
            · subst hab; simp [sq]
            · have hbx : b ≠ x := Ne.symm hab; simp [hab, hbx]
          · have hax : a ≠ x := Ne.symm hx; simp [hx, hax]
        simp_rw [hrew, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hite, show (-tcRs / 16) * (-tcRs / 16) = tcRs ^ 2 / 256 by ring, hrs2]
      split_ifs <;> norm_num
  -- Prove `tcOrigH0 * ((258 : ℝ) • M) = 1`:
  have hHM_eq1 : tcOrigH0 * ((258 : ℝ) • M) = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.smul_apply, smul_eq_mul, hM258]
    rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sum_type, Fintype.sum_unique]
    rcases i with ⟨⟩ | (⟨⟩ | a) <;> rcases j with ⟨⟩ | (⟨⟩ | b)
    · simp only [tcOrigH0, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ite_true]
      push_cast; field_simp [hrs_pos.ne']; norm_num
    · simp [tcOrigH0]
    · simp only [tcOrigH0, reduceCtorEq, ite_false]
      have hsum : ∑ k : Fin (16 ^ 2), (-7750 / 639353 : ℝ) / tcRs *
          ((if k = b then (8679 / 8680 : ℝ) * (2331 / 2500) else 0) +
            (1052 / 1085 : ℝ) * (2331 / 2500) / 256) =
          ((-7750 / 639353 : ℝ) / tcRs) * (((8679 / 8680 : ℝ) + (1052 / 1085 : ℝ)) * (2331 / 2500)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast; ring
      rw [hsum]
      field_simp [hrs_pos.ne']; rw [show tcRs ^ 2 = 2331 / 2500 from hrs2]; norm_num
    · simp [tcOrigH0]
    · simp only [tcOrigH0, mul_zero, zero_add, add_zero, Finset.sum_const_zero, ite_true]; norm_num
    · simp [tcOrigH0]
    · simp only [tcOrigH0, reduceCtorEq, ite_false]
      have hsum : ∑ k : Fin (16 ^ 2),
          ((if a = k then (3100000 / 2890107 : ℝ) else 0) + (-155000 / 343922733 : ℝ)) *
            ((3419 / 14000 : ℝ) * tcRs) =
          ((3100000 / 2890107 : ℝ) + 256 * (-155000 / 343922733 : ℝ)) * ((3419 / 14000 : ℝ) * tcRs) := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib]
        have hite : ∑ k : Fin (16 ^ 2), (if a = k then (3100000 / 2890107 : ℝ) else 0) = 3100000 / 2890107 := by
          have hrew : ∀ k : Fin (16 ^ 2), (if a = k then (3100000 / 2890107 : ℝ) else 0) =
              if k = a then 3100000 / 2890107 else 0 := fun k => by
            by_cases hk : k = a
            · subst hk; simp
            · have hak : a ≠ k := Ne.symm hk; simp [hk, hak]
          simp_rw [hrew, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [hite, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      rw [hsum]; field_simp [hrs_pos.ne']; ring_nf; rw [hrs2]; norm_num
    · simp [tcOrigH0]
    · simp only [tcOrigH0, Sum.inr.injEq]
      set hp : ℝ := 3100000 / 2890107
      set ho : ℝ := -155000 / 343922733
      set Md : ℝ := (8679 / 8680 : ℝ) * (2331 / 2500)
      set Mo : ℝ := (1052 / 1085 : ℝ) * (2331 / 2500) / 256
      have hsum : ∑ k : Fin (16 ^ 2), ((if a = k then hp else 0) + ho) * ((if k = b then Md else 0) + Mo) =
          (if a = b then hp * Md else 0) + hp * Mo + ho * Md + 256 * ho * Mo := by
        have hexp : ∀ k : Fin (16 ^ 2), ((if a = k then hp else 0) + ho) * ((if k = b then Md else 0) + Mo) =
            (if k = a then (if a = b then hp * Md else 0) else 0) +
            (if k = a then hp * Mo else 0) +
            (if k = b then ho * Md else 0) + ho * Mo := by
          intro k; by_cases hka : k = a <;> by_cases hkb : k = b
          · subst hka; subst hkb; simp; ring
          · subst hka; simp [hkb]; ring
          · subst hkb; have hak : a ≠ k := Ne.symm hka; simp [hka, hak]; ring
          · have hak : a ≠ k := Ne.symm hka; simp [hka, hkb, hak]
        simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
      rw [hsum]
      have h0k : (-7750 / 639353 : ℝ) / tcRs * ((3419 / 14000 : ℝ) * tcRs) =
          (-7750 / 639353 : ℝ) * (3419 / 14000 : ℝ) := by field_simp [hrs_pos.ne']
      rw [h0k]; dsimp [hp, ho, Md, Mo]; split_ifs <;> norm_num
  -- `M.PosDef` because `vᵀ M v = ∑ u_s (s · v)² ≥ 0` and `tcOrigH0 * (258 • M) = 1` implies `M` is injective!
  have hM_herm : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    change ∑ s : TwoCrownShellIdx, tcOrigWeight s * (tcShellVec s j * tcShellVec s i) =
      ∑ s : TwoCrownShellIdx, tcOrigWeight s * (tcShellVec s i * tcShellVec s j)
    refine Finset.sum_congr rfl fun _ _ => by ring
  have hM_pos : M.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hM_herm, fun v hv => ?_⟩
    have hq : v ⬝ᵥ (M *ᵥ v) = ∑ s : TwoCrownShellIdx, tcOrigWeight s * (dotR (tcShellVec s) v) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, M]
      calc ∑ i : TwoCrownCoord, v i * ∑ j : TwoCrownCoord,
              (∑ s : TwoCrownShellIdx, tcOrigWeight s * (tcShellVec s i * tcShellVec s j)) * v j
          = ∑ i : TwoCrownCoord, ∑ j : TwoCrownCoord,
              v i * ((∑ s : TwoCrownShellIdx, tcOrigWeight s * (tcShellVec s i * tcShellVec s j)) * v j) :=
              Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
        _ = ∑ i : TwoCrownCoord, ∑ s : TwoCrownShellIdx, ∑ j : TwoCrownCoord,
              tcOrigWeight s * (tcShellVec s i * v i) * (tcShellVec s j * v j) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              have hinner : ∀ j : TwoCrownCoord,
                  v i * ((∑ s : TwoCrownShellIdx, tcOrigWeight s * (tcShellVec s i * tcShellVec s j)) * v j) =
                  ∑ s : TwoCrownShellIdx, tcOrigWeight s * (tcShellVec s i * v i) * (tcShellVec s j * v j) := by
                intro j; rw [Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun _ _ => by ring
              simp_rw [hinner]; exact Finset.sum_comm
        _ = ∑ s : TwoCrownShellIdx, ∑ i : TwoCrownCoord, ∑ j : TwoCrownCoord,
              tcOrigWeight s * (tcShellVec s i * v i) * (tcShellVec s j * v j) := Finset.sum_comm
        _ = ∑ s : TwoCrownShellIdx, tcOrigWeight s * (dotR (tcShellVec s) v) ^ 2 := by
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [pow_two (dotR (tcShellVec s) v)]; dsimp [dotR]
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp only [star_trivial]
    rw [hq]
    have hnn : ∀ s, 0 ≤ tcOrigWeight s * (dotR (tcShellVec s) v) ^ 2 := fun s =>
      mul_nonneg (hu_nn s) (sq_nonneg _)
    by_contra hle; push Not at hle
    have h0sum : ∑ s : TwoCrownShellIdx, tcOrigWeight s * (dotR (tcShellVec s) v) ^ 2 = 0 :=
      le_antisymm hle (Finset.sum_nonneg fun s _ => hnn s)
    have hall0 : ∀ s, dotR (tcShellVec s) v = 0 := by
      intro s
      have hterm0 : tcOrigWeight s * (dotR (tcShellVec s) v) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => hnn t)).1 h0sum s (Finset.mem_univ s)
      exact sq_eq_zero_iff.1 ((mul_eq_zero.1 hterm0).resolve_left (hu_pos s).ne')
    have hMv0 : M *ᵥ v = 0 := by
      ext i; simp only [Matrix.mulVec, dotProduct, M, Pi.zero_apply]
      have hrew : ∀ j : TwoCrownCoord,
          (∑ s : TwoCrownShellIdx, tcOrigWeight s * (tcShellVec s i * tcShellVec s j)) * v j =
          ∑ s : TwoCrownShellIdx, (tcOrigWeight s * tcShellVec s i) * (tcShellVec s j * v j) := by
        intro j; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [hrew]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [← Finset.mul_sum]; change tcOrigWeight s * tcShellVec s i * dotR (tcShellVec s) v = 0
      rw [hall0 s, mul_zero]
    have hv0 : v = 0 := by
      have h1 := congrArg (fun w => tcOrigH0 *ᵥ ((258 : ℝ) • w)) hMv0
      simp only [smul_zero, Matrix.mulVec_zero] at h1
      rw [← Matrix.smul_mulVec, Matrix.mulVec_mulVec, hHM_eq1, Matrix.one_mulVec] at h1
      exact h1
    exact hv hv0
  -- Identify `tcOrigH0 = (1 / Fintype.card TwoCrownCoord) • M⁻¹`:
  have hcard : (Fintype.card TwoCrownCoord : ℝ) = 258 := by
    simp only [Fintype.card_sum, Fintype.card_unique, Fintype.card_fin]; norm_num
  have hH0_eq : tcOrigH0 = (1 / (Fintype.card TwoCrownCoord : ℝ)) • M⁻¹ := by
    rw [hcard]
    have hMinv : M⁻¹ = (258 : ℝ) • tcOrigH0 := by
      refine Matrix.inv_eq_left_inv ?_
      calc ((258 : ℝ) • tcOrigH0) * M = tcOrigH0 * ((258 : ℝ) • M) := by
            rw [Matrix.smul_mul, Matrix.mul_smul]
        _ = 1 := hHM_eq1
    rw [hMinv, smul_smul]; norm_num
  have hopt := mvee_weighted_exact_optimality tcShellVec tcOrigWeight hu_nn hu_sum M (fun _ _ => rfl) hM_pos
  dsimp only at hopt
  rw [← hH0_eq] at hopt
  -- Quadratic form of `tcOrigH0`:
  have hH0_quad : ∀ v : TwoCrownCoord → ℝ,
      v ⬝ᵥ (tcOrigH0 *ᵥ v) =
        (62500 / 639353 : ℝ) * v (Sum.inl ()) ^ 2 +
        (13562500 / 6063411 : ℝ) * v (Sum.inr (Sum.inl ())) ^ 2 +
        2 * ((-7750 / 639353 : ℝ) / tcRs) * v (Sum.inl ()) *
          (∑ k : Fin (16 ^ 2), v (Sum.inr (Sum.inr k))) +
        (3100000 / 2890107 : ℝ) * (∑ k : Fin (16 ^ 2), v (Sum.inr (Sum.inr k)) ^ 2) +
        (-155000 / 343922733 : ℝ) * (∑ k : Fin (16 ^ 2), v (Sum.inr (Sum.inr k))) ^ 2 := by
    intro v
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fintype.sum_unique, tcOrigH0,
      PUnit.default_eq_unit, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
    have h1 : ∑ k : Fin (16 ^ 2), (-7750 / 639353 : ℝ) / tcRs * v (Sum.inr (Sum.inr k)) =
        ((-7750 / 639353 : ℝ) / tcRs) * ∑ k : Fin (16 ^ 2), v (Sum.inr (Sum.inr k)) := by
      rw [← Finset.mul_sum]
    have h2 : ∀ j : Fin (16 ^ 2),
        ∑ k : Fin (16 ^ 2), ((if j = k then (3100000 / 2890107 : ℝ) else 0) + (-155000 / 343922733 : ℝ)) *
          v (Sum.inr (Sum.inr k)) =
        (3100000 / 2890107 : ℝ) * v (Sum.inr (Sum.inr j)) +
        (-155000 / 343922733 : ℝ) * ∑ k : Fin (16 ^ 2), v (Sum.inr (Sum.inr k)) := by
      intro j
      have hexp : ∀ k : Fin (16 ^ 2),
          ((if j = k then (3100000 / 2890107 : ℝ) else 0) + (-155000 / 343922733 : ℝ)) *
            v (Sum.inr (Sum.inr k)) =
          (if k = j then (3100000 / 2890107 : ℝ) * v (Sum.inr (Sum.inr k)) else 0) +
          (-155000 / 343922733 : ℝ) * v (Sum.inr (Sum.inr k)) := by
        intro k; by_cases hk : k = j
        · subst hk; simp; ring
        · have hjk : j ≠ k := Ne.symm hk; simp [hk, hjk]
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.mul_sum]
    simp_rw [h1, h2]
    set S : ℝ := ∑ k : Fin (16 ^ 2), v (Sum.inr (Sum.inr k))
    have h3 : ∑ j : Fin (16 ^ 2), v (Sum.inr (Sum.inr j)) *
        ((-7750 / 639353 : ℝ) / tcRs * v (Sum.inl ()) +
          ((3100000 / 2890107 : ℝ) * v (Sum.inr (Sum.inr j)) + (-155000 / 343922733 : ℝ) * S)) =
        ((-7750 / 639353 : ℝ) / tcRs * v (Sum.inl ())) * S +
        (3100000 / 2890107 : ℝ) * (∑ j : Fin (16 ^ 2), v (Sum.inr (Sum.inr j)) ^ 2) +
        ((-155000 / 343922733 : ℝ) * S) * S := by
      have hexp : ∀ j : Fin (16 ^ 2),
          v (Sum.inr (Sum.inr j)) *
            ((-7750 / 639353 : ℝ) / tcRs * v (Sum.inl ()) +
              ((3100000 / 2890107 : ℝ) * v (Sum.inr (Sum.inr j)) + (-155000 / 343922733 : ℝ) * S)) =
          ((-7750 / 639353 : ℝ) / tcRs * v (Sum.inl ())) * v (Sum.inr (Sum.inr j)) +
          (3100000 / 2890107 : ℝ) * (v (Sum.inr (Sum.inr j)) ^ 2) +
          ((-155000 / 343922733 : ℝ) * S) * v (Sum.inr (Sum.inr j)) := fun _ => by ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
      rfl
    rw [h3]; ring
  have hH0_herm : tcOrigH0.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; rcases i with ⟨⟩ | (⟨⟩ | a) <;> rcases j with ⟨⟩ | (⟨⟩ | b) <;>
      simp only [Matrix.transpose_apply, tcOrigH0]
    by_cases h : b = a <;> simp [h, Ne.symm]
  have hH0_pos : tcOrigH0.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hH0_herm, fun v hv => ?_⟩
    simp only [star_trivial]
    let w := tcOrigH0 *ᵥ v
    have hw0 : w ≠ 0 := by
      intro h0; apply hv
      have h1 := congrArg (fun u => ((258 : ℝ) • M) *ᵥ u) h0
      simp only [Matrix.mulVec_zero] at h1
      have hMH : ((258 : ℝ) • M) * tcOrigH0 = 1 :=
        mul_eq_one_comm.1 hHM_eq1
      rw [Matrix.mulVec_mulVec, hMH, Matrix.one_mulVec] at h1
      exact h1
    have hMpos := (Matrix.posDef_iff_dotProduct_mulVec.1 hM_pos).2 hw0
    simp only [star_trivial] at hMpos
    have hid : v ⬝ᵥ (tcOrigH0 *ᵥ v) = 258 * (w ⬝ᵥ (M *ᵥ w)) := by
      have hT : tcOrigH0ᵀ = tcOrigH0 := by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hH0_herm
      have h1 : w ⬝ᵥ (((258 : ℝ) • M) *ᵥ w) = v ⬝ᵥ (tcOrigH0 *ᵥ v) := by
        calc w ⬝ᵥ (((258 : ℝ) • M) *ᵥ w)
            = (tcOrigH0 *ᵥ v) ⬝ᵥ (((258 : ℝ) • M) *ᵥ (tcOrigH0 *ᵥ v)) := rfl
          _ = (v ᵥ* tcOrigH0ᵀ) ⬝ᵥ (((258 : ℝ) • M) *ᵥ (tcOrigH0 *ᵥ v)) := by
                rw [Matrix.vecMul_transpose]
          _ = v ⬝ᵥ (tcOrigH0ᵀ *ᵥ (((258 : ℝ) • M) *ᵥ (tcOrigH0 *ᵥ v))) :=
                (Matrix.dotProduct_mulVec v tcOrigH0ᵀ _).symm
          _ = v ⬝ᵥ ((tcOrigH0 * ((258 : ℝ) • M)) *ᵥ (tcOrigH0 *ᵥ v)) := by
                rw [hT, Matrix.mulVec_mulVec]
          _ = v ⬝ᵥ (tcOrigH0 *ᵥ v) := by rw [hHM_eq1, Matrix.one_mulVec]
      rw [← h1, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [hid]; positivity
  refine ⟨hH0_pos, ?_, ?_, ?_⟩
  · intro s; rw [hH0_quad]
    cases s with
    | basis i =>
        simp only [tcShellVec, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero]
        have hs1 : ∑ k : Fin (16 ^ 2), (if k = i then tcRs else 0) = tcRs := by
          simp [Finset.sum_ite_eq']
        have hs2 : ∑ k : Fin (16 ^ 2), (if k = i then tcRs else 0) ^ 2 = tcRs ^ 2 := by
          have hrew : ∀ k : Fin (16 ^ 2), (if k = i then tcRs else 0) ^ 2 =
              if k = i then tcRs ^ 2 else 0 := fun k => by split_ifs <;> norm_num
          simp_rw [hrew, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [hs1, hs2]; field_simp [hrs_pos.ne']; rw [hrs2]; dsimp [tcCs]; norm_num
    | bal =>
        simp only [tcShellVec, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; field_simp [hrs_pos.ne']; rw [hrs2]; dsimp [tcCs]; norm_num
    | crown sgn =>
        simp only [tcShellVec, Finset.sum_const_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero]
        rw [mul_pow, bSign_sq, one_mul, hchi2, hrhi2]; norm_num
  · intro A hA hEnc
    exact hopt.2 A hA (fun s _ => hEnc s)
  · intro v hv0
    rw [hH0_quad, hv0]; ring

/-- **Exact Two-Crown Affine-MVEE Simplex Optimality (`259 × 259` Lifted Basis):**
1. `tcAffineMat` is invertible (`IsUnit tcAffineMat.det`), so `H_aff = S_aff⁻¹ᵀ S_aff⁻¹` is the
   UNIQUE exact Affine-MVEE matrix of `S_aff` by `mvee_basis_exact_optimality`;
2. Every zero-sum horizontal vector `v : TwoCrownCoord → ℝ` has exact lifted quadratic form
   `(bt² + bd²) / 2 + (∑ v_h²) / tcRs² + 2 (1 - bt)² / 289` where `bt = (v₀ - tcCs)/(tcChi - tcCs)`
   and `bd = v_z / tcRhi`. -/
theorem tc_affine_mvee_exact :
    IsUnit tcAffineMat.det ∧
    ∀ (v : TwoCrownCoord → ℝ),
      ∑ k : Fin (16 ^ 2), v (Sum.inr (Sum.inr k)) = 0 →
      let xLift : Unit ⊕ TwoCrownCoord → ℝ := fun
        | Sum.inl () => 1
        | Sum.inr c  => v c
      let Haff := tcAffineMat⁻¹ᵀ * tcAffineMat⁻¹
      let bt := (v (Sum.inl ()) - tcCs) / (tcChi - tcCs)
      let bd := v (Sum.inr (Sum.inl ())) / tcRhi
      xLift ⬝ᵥ (Haff *ᵥ xLift) =
        (bt ^ 2 + bd ^ 2) / 2 +
        (∑ k : Fin (16 ^ 2), v (Sum.inr (Sum.inr k)) ^ 2) / tcRs ^ 2 +
        2 * (1 - bt) ^ 2 / 289 := by
  have hb := tc_param_bounds
  have hrs_pos : 0 < tcRs := by linarith [hb.1.2.1]
  have hrhi_pos : 0 < tcRhi := by linarith [hb.2.2.1.2.1]
  have hdiff_pos : 0 < tcChi - tcCs := by dsimp [tcCs]; linarith [hb.2.1.2.1]
  have hS_unit : IsUnit tcAffineMat.det := by
    rw [isUnit_iff_ne_zero]
    intro hdet0
    obtain ⟨x, hx0, hSx0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet0
    have hrow0 : x (Sum.inl ()) + x (Sum.inr (Sum.inl ())) +
        x (Sum.inr (Sum.inr (Sum.inl ()))) +
        ∑ k : Fin (16 ^ 2), x (Sum.inr (Sum.inr (Sum.inr k))) = 0 := by
      have h := congrFun hSx0 (Sum.inl ())
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
        tcAffineMat, one_mul, Pi.zero_apply] at h
      linarith
    have hrow1 : tcChi * (x (Sum.inl ()) + x (Sum.inr (Sum.inl ()))) +
        tcCs * (x (Sum.inr (Sum.inr (Sum.inl ()))) +
          ∑ k : Fin (16 ^ 2), x (Sum.inr (Sum.inr (Sum.inr k)))) = 0 := by
      have h := congrFun hSx0 (Sum.inr (Sum.inl ()))
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
        tcAffineMat, tcShellVec, Pi.zero_apply] at h
      rw [← Finset.mul_sum] at h; linarith
    have hrow2 : tcRhi * (x (Sum.inl ()) - x (Sum.inr (Sum.inl ()))) = 0 := by
      have h := congrFun hSx0 (Sum.inr (Sum.inr (Sum.inl ())))
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
        tcAffineMat, tcShellVec, bSign, ite_true, Bool.false_eq_true, ite_false,
        zero_mul, Finset.sum_const_zero, Pi.zero_apply] at h
      linarith
    have hrowk : ∀ k : Fin (16 ^ 2),
        (-tcRs / 16) * x (Sum.inr (Sum.inr (Sum.inl ()))) +
        tcRs * x (Sum.inr (Sum.inr (Sum.inr k))) = 0 := by
      intro k
      have h := congrFun hSx0 (Sum.inr (Sum.inr (Sum.inr k)))
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
        tcAffineMat, tcShellVec, zero_mul, zero_add, Pi.zero_apply] at h
      have hrew : ∀ j : Fin (16 ^ 2),
          (if k = j then tcRs else 0) * x (Sum.inr (Sum.inr (Sum.inr j))) =
          if j = k then tcRs * x (Sum.inr (Sum.inr (Sum.inr j))) else 0 := by
        intro j; by_cases hj : j = k
        · subst hj; simp
        · have hkj : k ≠ j := Ne.symm hj; simp [hj, hkj]
      simp_rw [hrew, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
      exact h
    have hsum_top : x (Sum.inl ()) + x (Sum.inr (Sum.inl ())) = 0 := by
      have h1 : (tcChi - tcCs) * (x (Sum.inl ()) + x (Sum.inr (Sum.inl ()))) = 0 := by
        linear_combination hrow1 - tcCs * hrow0
      exact (mul_eq_zero.1 h1).resolve_left hdiff_pos.ne'
    have hdiff_top : x (Sum.inl ()) - x (Sum.inr (Sum.inl ())) = 0 :=
      (mul_eq_zero.1 hrow2).resolve_left hrhi_pos.ne'
    have hx_tp : x (Sum.inl ()) = 0 := by linarith
    have hx_tm : x (Sum.inr (Sum.inl ())) = 0 := by linarith
    have hx_k : ∀ k : Fin (16 ^ 2),
        x (Sum.inr (Sum.inr (Sum.inr k))) = x (Sum.inr (Sum.inr (Sum.inl ()))) / 16 := by
      intro k
      have h1 : tcRs * (x (Sum.inr (Sum.inr (Sum.inr k))) - x (Sum.inr (Sum.inr (Sum.inl ()))) / 16) = 0 := by
        linarith [hrowk k]
      have h2 := (mul_eq_zero.1 h1).resolve_left hrs_pos.ne'
      linarith
    have hx_bal : x (Sum.inr (Sum.inr (Sum.inl ()))) = 0 := by
      simp_rw [hx_k, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hrow0
      push_cast at hrow0; linarith
    apply hx0; ext c
    rcases c with ⟨⟩ | (⟨⟩ | (⟨⟩ | k))
    · exact hx_tp
    · exact hx_tm
    · exact hx_bal
    · rw [hx_k k, hx_bal]; norm_num
  refine ⟨hS_unit, ?_⟩
  intro v hv0 xLift Haff bt bd
  let μ : ℝ := (1 - bt) / 272
  let β : Unit ⊕ TwoCrownCoord → ℝ
    | Sum.inl () => (bt + bd) / 2
    | Sum.inr (Sum.inl ()) => (bt - bd) / 2
    | Sum.inr (Sum.inr (Sum.inl ())) => 16 * μ
    | Sum.inr (Sum.inr (Sum.inr k)) => v (Sum.inr (Sum.inr k)) / tcRs + μ
  have hβ_sum_k : ∑ k : Fin (16 ^ 2), (v (Sum.inr (Sum.inr k)) / tcRs + μ) = 256 * μ := by
    rw [Finset.sum_add_distrib, ← Finset.sum_div, hv0, zero_div, zero_add,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have hx_eq : xLift = tcAffineMat *ᵥ β := by
    ext r; rcases r with ⟨⟩ | (⟨⟩ | (⟨⟩ | j))
    · simp only [xLift, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
        tcAffineMat, one_mul, β]
      rw [hβ_sum_k]; dsimp [μ]; ring
    · simp only [xLift, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
        tcAffineMat, tcShellVec, β]
      rw [← Finset.mul_sum, hβ_sum_k]; dsimp [bt, μ]; field_simp [hdiff_pos.ne']; ring
    · simp only [xLift, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
        tcAffineMat, tcShellVec, bSign, ite_true, Bool.false_eq_true, ite_false,
        zero_mul, Finset.sum_const_zero, add_zero, β]
      dsimp [bd]; field_simp [hrhi_pos.ne']; ring
    · simp only [xLift, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
        tcAffineMat, tcShellVec, zero_mul, zero_add, β]
      have hrew : ∀ k : Fin (16 ^ 2),
          (if j = k then tcRs else 0) * (v (Sum.inr (Sum.inr k)) / tcRs + μ) =
          if k = j then tcRs * (v (Sum.inr (Sum.inr k)) / tcRs + μ) else 0 := by
        intro k; by_cases hk : k = j
        · subst hk; simp
        · have hjk : j ≠ k := Ne.symm hk; simp [hk, hjk]
      simp_rw [hrew, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      field_simp [hrs_pos.ne']; ring
  have hopt := (mvee_basis_exact_optimality tcAffineMat hS_unit).2.1 β
  rw [hx_eq]
  change (tcAffineMat *ᵥ β) ⬝ᵥ (Haff *ᵥ (tcAffineMat *ᵥ β)) = _
  rw [hopt, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sum_type, Fintype.sum_unique,
    Fintype.sum_sum_type, Fintype.sum_unique]
  simp only [β]
  have hsq : ∑ k : Fin (16 ^ 2), (v (Sum.inr (Sum.inr k)) / tcRs + μ) ^ 2 =
      (∑ k : Fin (16 ^ 2), v (Sum.inr (Sum.inr k)) ^ 2) / tcRs ^ 2 + 256 * μ ^ 2 := by
    have hexp : ∀ k : Fin (16 ^ 2), (v (Sum.inr (Sum.inr k)) / tcRs + μ) ^ 2 =
        v (Sum.inr (Sum.inr k)) ^ 2 / tcRs ^ 2 + (2 * μ / tcRs) * v (Sum.inr (Sum.inr k)) + μ ^ 2 :=
      fun _ => by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, hv0, mul_zero,
      add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  rw [hsq]; dsimp [μ]; ring

/-- Every non-shell point of Wall 9B (`D`, all `6` `M`-guards, all `12` `A`-guards, and all `4`
hidden vertices `G`) lies STRICTLY inside BOTH Origin-MVEE (`< 84/100 < 1`) AND Affine-MVEE
(`< 95/100 < 1`)! -/
theorem tc_both_mvee_strict_interior :
    (∀ x : TwoCrownIdx, (∀ s : TwoCrownShellIdx, x ≠ .shell s) →
      tcVec x ⬝ᵥ (tcOrigH0 *ᵥ tcVec x) < 84 / 100) ∧
    (∀ x : TwoCrownIdx, (∀ s : TwoCrownShellIdx, x ≠ .shell s) →
      let xLift : Unit ⊕ TwoCrownCoord → ℝ := fun | Sum.inl () => 1 | Sum.inr c => tcVec x c
      xLift ⬝ᵥ ((tcAffineMat⁻¹ᵀ * tcAffineMat⁻¹) *ᵥ xLift) < 95 / 100) := by
  have hb := tc_param_bounds
  have horig := tc_origin_mvee_exact
  have haff := tc_affine_mvee_exact
  have hzero : ∀ x : TwoCrownIdx, (∀ s : TwoCrownShellIdx, x ≠ .shell s) →
      ∑ k : Fin (16 ^ 2), tcVec x (Sum.inr (Sum.inr k)) = 0 := by
    intro x hns
    cases x with
    | shell s => exact False.elim (hns s rfl)
    | decoyD => simp only [tcVec, ← Finset.mul_sum, walsh256_sum_zero, mul_zero]
    | guardM j sgn =>
        simp only [tcVec, Finset.sum_sub_distrib, ← Finset.mul_sum, walsh256_sum_zero, mul_zero, sub_zero]
    | guardA j sz sgn => simp only [tcVec, ← Finset.mul_sum, walsh256_sum_zero, mul_zero]
    | hidden a b =>
        simp only [tcVec, ← Finset.mul_sum, Finset.sum_add_distrib, walsh256_sum_zero, mul_zero, add_zero]
  have hhoriz : ∀ x : TwoCrownIdx,
      ∑ k : Fin (16 ^ 2), tcVec x (Sum.inr (Sum.inr k)) ^ 2 =
        1 - tcVec x (Sum.inl ()) ^ 2 - tcVec x (Sum.inr (Sum.inl ())) ^ 2 := by
    intro x
    have hu := tcVec_unit_norm x
    rw [dotR_tc_split] at hu
    have hsq : ∑ k : Fin (16 ^ 2), tcVec x (Sum.inr (Sum.inr k)) ^ 2 =
        ∑ k : Fin (16 ^ 2), tcVec x (Sum.inr (Sum.inr k)) * tcVec x (Sum.inr (Sum.inr k)) :=
      Finset.sum_congr rfl fun _ _ => sq _
    linarith [hsq, hu, sq (tcVec x (Sum.inl ())), sq (tcVec x (Sum.inr (Sum.inl ())))]
  constructor
  · intro x hns
    rw [horig.2.2.2 (tcVec x) (hzero x hns), hhoriz x]
    cases x with
    | shell s => exact False.elim (hns s rfl)
    | decoyD => dsimp [tcVec, tcCD]; norm_num
    | guardM j sgn => dsimp [tcVec, tcCm]; norm_num
    | guardA j sz sgn =>
        dsimp [tcVec, tcCa]; rw [mul_pow, bSign_sq, one_mul]
        fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one]
        · rw [hb.2.2.2.2.2.2.2.2.1.1]; norm_num
        · rw [hb.2.2.2.2.2.2.2.2.2.1.1]; norm_num
        · change (62500 / 639353 : ℝ) * (72 / 100) ^ 2 + (13562500 / 6063411 : ℝ) * tcQa 2 ^ 2 +
            (3100000 / 2890107 : ℝ) * (1 - (72 / 100) ^ 2 - tcQa 2 ^ 2) < 84 / 100
          rw [hb.2.2.2.2.2.2.2.2.2.2.1]; norm_num
    | hidden a b => dsimp [tcVec, tcG]; norm_num
  · intro x hns xLift
    have hf := haff.2 (tcVec x) (hzero x hns)
    dsimp only at hf
    have hEq := Eq.trans
      (congrArg (fun v => v ⬝ᵥ ((tcAffineMat⁻¹ᵀ * tcAffineMat⁻¹) *ᵥ v))
        (show xLift = _ by ext c; rcases c with ⟨⟩ | c <;> rfl))
      hf
    rw [hEq, hhoriz x, hb.1.1]
    have hdiff_lo : 5003 / 10000 < tcChi - tcCs := by dsimp [tcCs]; linarith [hb.2.1.2.1]
    have hdiff_hi : tcChi - tcCs < 5004 / 10000 := by dsimp [tcCs]; linarith [hb.2.1.2.2]
    cases x with
    | shell s => exact False.elim (hns s rfl)
    | decoyD =>
        simp only [tcVec, tcCD, tcCs, zero_div, zero_pow (by norm_num : 2 ≠ 0), add_zero, sub_zero]
        have hbt_lo : (7 / 10 - 13 / 50 : ℝ) / (5004 / 10000) < (7 / 10 - 13 / 50) / (tcChi - 13 / 50) :=
          div_lt_div_of_pos_left (by norm_num) (by dsimp [tcCs] at hdiff_lo; linarith) (by dsimp [tcCs] at hdiff_hi; exact hdiff_hi)
        have hbt_hi : (7 / 10 - 13 / 50 : ℝ) / (tcChi - 13 / 50) < (7 / 10 - 13 / 50) / (5003 / 10000) :=
          div_lt_div_of_pos_left (by norm_num) (by norm_num) (by dsimp [tcCs] at hdiff_lo; exact hdiff_lo)
        nlinarith only [hbt_lo, hbt_hi]
    | guardM j sgn =>
        simp only [tcVec, tcCm, tcCs, zero_div, zero_pow (by norm_num : 2 ≠ 0), add_zero, sub_zero]
        have hbt_lo : (61 / 100 - 13 / 50 : ℝ) / (5004 / 10000) < (61 / 100 - 13 / 50) / (tcChi - 13 / 50) :=
          div_lt_div_of_pos_left (by norm_num) (by dsimp [tcCs] at hdiff_lo; linarith) (by dsimp [tcCs] at hdiff_hi; exact hdiff_hi)
        have hbt_hi : (61 / 100 - 13 / 50 : ℝ) / (tcChi - 13 / 50) < (61 / 100 - 13 / 50) / (5003 / 10000) :=
          div_lt_div_of_pos_left (by norm_num) (by norm_num) (by dsimp [tcCs] at hdiff_lo; exact hdiff_lo)
        nlinarith only [hbt_lo, hbt_hi]
    | guardA j sz sgn =>
        simp only [tcVec, tcCa, tcCs]
        rw [show (bSign sz * tcQa j / tcRhi) ^ 2 = tcQa j ^ 2 / tcRhi ^ 2 by rw [div_pow, mul_pow, bSign_sq, one_mul],
          show (bSign sz * tcQa j) ^ 2 = tcQa j ^ 2 by rw [mul_pow, bSign_sq, one_mul], hb.2.2.1.1]
        have hbt_lo : (72 / 100 - 13 / 50 : ℝ) / (5004 / 10000) < (72 / 100 - 13 / 50) / (tcChi - 13 / 50) :=
          div_lt_div_of_pos_left (by norm_num) (by dsimp [tcCs] at hdiff_lo; linarith) (by dsimp [tcCs] at hdiff_hi; exact hdiff_hi)
        have hbt_hi : (72 / 100 - 13 / 50 : ℝ) / (tcChi - 13 / 50) < (72 / 100 - 13 / 50) / (5003 / 10000) :=
          div_lt_div_of_pos_left (by norm_num) (by norm_num) (by dsimp [tcCs] at hdiff_lo; exact hdiff_lo)
        fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one]
        · rw [hb.2.2.2.2.2.2.2.2.1.1]; nlinarith only [hbt_lo, hbt_hi]
        · rw [hb.2.2.2.2.2.2.2.2.2.1.1]; nlinarith only [hbt_lo, hbt_hi]
        · change (((72 / 100 - 13 / 50) / (tcChi - 13 / 50)) ^ 2 + tcQa 2 ^ 2 / (6063411 / 14375000)) / 2 +
            (1 - (72 / 100) ^ 2 - tcQa 2 ^ 2) / (2331 / 2500) +
            2 * (1 - (72 / 100 - 13 / 50) / (tcChi - 13 / 50)) ^ 2 / 289 < 95 / 100
          rw [hb.2.2.2.2.2.2.2.2.2.2.1]; nlinarith only [hbt_lo, hbt_hi]
    | hidden a b =>
        simp only [tcVec, tcG, tcCs, zero_div, zero_pow (by norm_num : 2 ≠ 0), add_zero, sub_zero]
        have hbt_lo : (495 / 1000 - 13 / 50 : ℝ) / (5004 / 10000) < (495 / 1000 - 13 / 50) / (tcChi - 13 / 50) :=
          div_lt_div_of_pos_left (by norm_num) (by dsimp [tcCs] at hdiff_lo; linarith) (by dsimp [tcCs] at hdiff_hi; exact hdiff_hi)
        have hbt_hi : (495 / 1000 - 13 / 50 : ℝ) / (tcChi - 13 / 50) < (495 / 1000 - 13 / 50) / (5003 / 10000) :=
          div_lt_div_of_pos_left (by norm_num) (by norm_num) (by dsimp [tcCs] at hdiff_lo; exact hdiff_lo)
        nlinarith only [hbt_lo, hbt_hi]

/-- **True Affine-MVEE Volume Optimality & Strict Interiority for Wall 9B in `ℝ^{258}`:**
Instantiates `mvee_affine_simplex_exact_optimality` directly on the 259-point Two-Crown shell
simplex `S_aff ⊂ ℝ^{258}`:
1. `A₀.PosDef` defines a genuine nondegenerate ellipsoid `{x : (x - c₀)ᵀ A₀ (x - c₀) ≤ 1}` in `ℝ^{258}`;
2. Every shell vertex hits `(s - c₀)ᵀ A₀ (s - c₀) = 1`;
3. For EVERY positive definite `A` and center `c ∈ ℝ^{258}` enclosing all 259 shell contacts, `A.det ≤ A₀.det`;
4. Every non-shell point (`D`, all 6 `M`-guards, all 12 `A`-guards, all 4 hidden vertices `G`) satisfies
   `(tcVec x - c₀)ᵀ A₀ (tcVec x - c₀) < 95 / 100 < 1`! -/
theorem tc_affine_mvee_volume_optimal_and_interior :
    let s : Unit ⊕ TwoCrownCoord → (TwoCrownCoord → ℝ) := fun j i => tcAffineMat (Sum.inr i) j
    let d : ℝ := (Fintype.card TwoCrownCoord : ℝ)
    let Haff := tcAffineMat⁻¹ᵀ * tcAffineMat⁻¹
    let c₀ : TwoCrownCoord → ℝ := fun i => (1 / (d + 1)) * ∑ j : Unit ⊕ TwoCrownCoord, s j i
    let A₀ : Matrix TwoCrownCoord TwoCrownCoord ℝ :=
      ((d + 1) / d) • Haff.submatrix Sum.inr Sum.inr
    A₀.PosDef ∧
    (∀ j : Unit ⊕ TwoCrownCoord, (s j - c₀) ⬝ᵥ (A₀ *ᵥ (s j - c₀)) = 1) ∧
    (∀ (A : Matrix TwoCrownCoord TwoCrownCoord ℝ) (c : TwoCrownCoord → ℝ), A.PosDef →
      (∀ j : Unit ⊕ TwoCrownCoord, (s j - c) ⬝ᵥ (A *ᵥ (s j - c)) ≤ 1) → A.det ≤ A₀.det) ∧
    (∀ x : TwoCrownIdx, (∀ sh : TwoCrownShellIdx, x ≠ .shell sh) →
      (tcVec x - c₀) ⬝ᵥ (A₀ *ᵥ (tcVec x - c₀)) < 95 / 100) := by
  intro s d Haff c₀ A₀
  have hopt := mvee_affine_simplex_exact_optimality tcAffineMat (fun j => by
    rcases j with ⟨⟩ | ⟨⟩ | ⟨⟩ | k <;> rfl) tc_affine_mvee_exact.1
  refine ⟨hopt.1, hopt.2.2.1, hopt.2.2.2, ?_⟩
  intro x hns
  have hmah := hopt.2.1 (tcVec x)
  have hlift := tc_both_mvee_strict_interior.2 x hns
  have hd_pos : (0 : ℝ) < d := by dsimp [d]; exact_mod_cast (Fintype.card_pos (α := TwoCrownCoord))
  dsimp only at hmah hlift
  rw [hmah]
  have hscale : ((d + 1) / d) * (95 / 100 : ℝ) - 1 / d < 95 / 100 := by
    have hdiff : 95 / 100 - (((d + 1) / d) * (95 / 100 : ℝ) - 1 / d) = (5 / 100 : ℝ) / d := by
      field_simp [hd_pos.ne']; ring
    have hpos : 0 < (5 / 100 : ℝ) / d := by positivity
    linarith
  have hstep : ∀ z : ℝ, z < 95 / 100 →
      (((Fintype.card TwoCrownCoord : ℝ) + 1) / (Fintype.card TwoCrownCoord : ℝ)) * z -
        1 / (Fintype.card TwoCrownCoord : ℝ) < 95 / 100 := fun z hz => by
    have hmul : ((d + 1) / d) * z < ((d + 1) / d) * (95 / 100 : ℝ) :=
      mul_lt_mul_of_pos_left hz (by positivity)
    change ((d + 1) / d) * z - 1 / d < 95 / 100
    linarith only [hmul, hscale]
  apply hstep
  have hfeq : ∀ (f g : Unit ⊕ TwoCrownCoord → ℝ), f = g →
      f ⬝ᵥ ((tcAffineMat⁻¹ᵀ * tcAffineMat⁻¹) *ᵥ f) < 95 / 100 →
      g ⬝ᵥ ((tcAffineMat⁻¹ᵀ * tcAffineMat⁻¹) *ᵥ g) < 95 / 100 := by
    intro f g hfg h; rwa [← hfg]
  exact hfeq _ _ (by ext a; rcases a with ⟨⟩ | i <;> rfl) hlift

/-! ### Part 3D. Exact Uncentered Gram Decomposition & 5-Class Universal Eigenvector Dichotomy -/

/-- Canonical vertical pole `e₀ = (1, 0, 0) ∈ ℝ^{258}`. -/
def tcE0 : TwoCrownCoord → ℝ
  | Sum.inl () => 1
  | _ => 0

/-- Canonical crown-splitting axis `z₁ = (0, 1, 0) ∈ ℝ^{258}`. -/
def tcZ1 : TwoCrownCoord → ℝ
  | Sum.inr (Sum.inl ()) => 1
  | _ => 0

/-- Canonical horizontal constant unit vector `u₁ = (0, 0, 1/16) ∈ ℝ^{258}`. -/
noncomputable def tcU1 : TwoCrownCoord → ℝ
  | Sum.inr (Sum.inr _) => 1 / 16
  | _ => 0

/-- Lifted Walsh basis vectors `tcLiftedWalsh k = (0, 0, walsh256 k) ∈ ℝ^{258}`
(`wIdx0 = h₀`, `wIdx1 = h₁`, `wIdx2 = h₂`, `wIdx3 = z₂`). -/
noncomputable def tcLiftedWalsh (k : Fin 4) : TwoCrownCoord → ℝ
  | Sum.inr (Sum.inr i) => walsh256 k i
  | _ => 0

/-- Uncentered weighted Gram action `G_U v = ∑ x, tcCount x * ⟨tcVec x, v⟩ • tcVec x` on `ℝ^{258}`. -/
noncomputable def tcGramMulVec (v : TwoCrownCoord → ℝ) : TwoCrownCoord → ℝ :=
  fun c => ∑ x : TwoCrownIdx, (tcCount x : ℝ) * dotR (tcVec x) v * tcVec x c

/-- Unnormalized weighted mean vector `M_U = ∑ x, tcCount x • tcVec x` of Wall 9B. -/
noncomputable def tcMeanVec : TwoCrownCoord → ℝ :=
  fun c => ∑ x : TwoCrownIdx, (tcCount x : ℝ) * tcVec x c

/-- Exact block-matrix constants of `tcGramMulVec` in the orthonormal basis `{e₀, z₁, u₁, z₂, h₀, h₁, h₂}`. -/
noncomputable def tcM00 : ℝ := 394866630553 / 14375000
noncomputable def tcM11 : ℝ := 40814089 / 5000
noncomputable def tcM22 : ℝ := 2331 / 1250
noncomputable def tcM01 : ℝ := 16000 * tcCD * tcRD - 2 * tcCm * (tcQm 0 + tcQm 1 + tcQm 2)
noncomputable def tcM02 : ℝ := 15 * tcCs * tcRs
noncomputable def tcLamZ1 : ℝ := 46871269 / 28750000
noncomputable def tcLamH : Fin 3 → ℝ
  | ⟨0, _⟩ => 302037637 / 15000
  | ⟨1, _⟩ => 604076711 / 30000
  | ⟨2, _⟩ => 302039083 / 15000

/-- Exact closed-form action of `tcGramMulVec` on EVERY vector `v ∈ ℝ^{258}` in terms of its
projections `(a, sz, c, b, p₀, p₁, p₂)` onto `{e₀, z₁, u₁, z₂, h₀, h₁, h₂}` and residual `v_res`. -/
lemma tcGramMulVec_closed_form (v : TwoCrownCoord → ℝ) :
    let a := dotR v tcE0
    let sz := dotR v tcZ1
    let c := dotR v tcU1
    let b := dotR v (tcLiftedWalsh wIdx3)
    let p : Fin 3 → ℝ := fun j => dotR v (tcLiftedWalsh (fin3To4 j))
    let vres : TwoCrownCoord → ℝ :=
      v - a • tcE0 - sz • tcZ1 - c • tcU1 - b • tcLiftedWalsh wIdx3 -
        p 0 • tcLiftedWalsh wIdx0 - p 1 • tcLiftedWalsh wIdx1 - p 2 • tcLiftedWalsh wIdx2
    tcGramMulVec v =
      (tcM00 * a + tcM01 * b + tcM02 * c) • tcE0 +
      (tcLamZ1 * sz) • tcZ1 +
      (tcM01 * a + tcM11 * b) • tcLiftedWalsh wIdx3 +
      (tcM02 * a + tcM22 * c) • tcU1 +
      (tcLamH 0 * p 0) • tcLiftedWalsh wIdx0 +
      (tcLamH 1 * p 1) • tcLiftedWalsh wIdx1 +
      (tcLamH 2 * p 2) • tcLiftedWalsh wIdx2 +
      tcRs ^ 2 • vres := by
  have hb := tc_param_bounds
  intro a sz c b p vres
  have ha_eq : a = v (Sum.inl ()) := by
    dsimp [a]; rw [dotR_tc_split]; simp [tcE0]
  have hsz_eq : sz = v (Sum.inr (Sum.inl ())) := by
    dsimp [sz]; rw [dotR_tc_split]; simp [tcZ1]
  have hc_eq : c = (1 / 16 : ℝ) * ∑ k : Fin (16 ^ 2), v (Sum.inr (Sum.inr k)) := by
    dsimp [c]; rw [dotR_tc_split]; simp only [tcU1, mul_zero, zero_add]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  have hw_eq : ∀ k : Fin 4, dotR v (tcLiftedWalsh k) = ∑ i : Fin (16 ^ 2), walsh256 k i * v (Sum.inr (Sum.inr i)) := by
    intro k; rw [dotR_tc_split]; simp only [tcLiftedWalsh, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun _ _ => by ring
  have hd_basis : ∀ i : Fin (16 ^ 2), dotR (tcVec (.shell (.basis i))) v = tcCs * a + tcRs * v (Sum.inr (Sum.inr i)) := by
    intro i; rw [dotR_tc_split, ha_eq]; simp only [tcVec, tcShellVec, zero_mul, add_zero]
    have hrew : ∀ k : Fin (16 ^ 2), (if k = i then tcRs else 0) * v (Sum.inr (Sum.inr k)) =
        if k = i then tcRs * v (Sum.inr (Sum.inr k)) else 0 := fun k => by split_ifs <;> simp
    simp_rw [hrew, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hd_bal : dotR (tcVec (.shell .bal)) v = tcCs * a - tcRs * c := by
    rw [dotR_tc_split, ha_eq, hc_eq]; simp only [tcVec, tcShellVec, zero_mul, add_zero]
    rw [← Finset.mul_sum]; ring
  have hd_crown : ∀ s : Bool, dotR (tcVec (.shell (.crown s))) v = tcChi * a + bSign s * tcRhi * sz := by
    intro s; rw [dotR_tc_split, ha_eq, hsz_eq]
    simp only [tcVec, tcShellVec, zero_mul, Finset.sum_const_zero, add_zero]
  have hd_D : dotR (tcVec .decoyD) v = tcCD * a + tcRD * b := by
    rw [dotR_tc_split, ha_eq]; simp only [tcVec, zero_mul, add_zero]
    have h1 : ∑ k : Fin (16 ^ 2), tcRD * walsh256 wIdx3 k * v (Sum.inr (Sum.inr k)) =
        tcRD * ∑ k : Fin (16 ^ 2), walsh256 wIdx3 k * v (Sum.inr (Sum.inr k)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, ← hw_eq wIdx3]
  have hd_M : ∀ j sgn, dotR (tcVec (.guardM j sgn)) v = tcCm * a + bSign sgn * tcPm j * p j - tcQm j * b := by
    intro j sgn; rw [dotR_tc_split, ha_eq]; simp only [tcVec, zero_mul, add_zero]
    have h1 : ∑ k : Fin (16 ^ 2),
        (bSign sgn * tcPm j * walsh256 (fin3To4 j) k - tcQm j * walsh256 wIdx3 k) * v (Sum.inr (Sum.inr k)) =
        (bSign sgn * tcPm j) * (∑ k : Fin (16 ^ 2), walsh256 (fin3To4 j) k * v (Sum.inr (Sum.inr k))) -
        tcQm j * (∑ k : Fin (16 ^ 2), walsh256 wIdx3 k * v (Sum.inr (Sum.inr k))) := by
      have hexp : ∀ k : Fin (16 ^ 2),
          (bSign sgn * tcPm j * walsh256 (fin3To4 j) k - tcQm j * walsh256 wIdx3 k) * v (Sum.inr (Sum.inr k)) =
          (bSign sgn * tcPm j) * (walsh256 (fin3To4 j) k * v (Sum.inr (Sum.inr k))) -
          tcQm j * (walsh256 wIdx3 k * v (Sum.inr (Sum.inr k))) := fun _ => by ring
      simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h1, ← hw_eq (fin3To4 j), ← hw_eq wIdx3]; dsimp [p, b]; ring
  have hd_A : ∀ j sz1 sgn, dotR (tcVec (.guardA j sz1 sgn)) v =
      tcCa * a + bSign sz1 * tcQa j * sz + bSign sgn * tcPa j * p j := by
    intro j sz1 sgn; rw [dotR_tc_split, ha_eq, hsz_eq]; simp only [tcVec]
    have h1 : ∑ k : Fin (16 ^ 2), bSign sgn * tcPa j * walsh256 (fin3To4 j) k * v (Sum.inr (Sum.inr k)) =
        (bSign sgn * tcPa j) * (∑ k : Fin (16 ^ 2), walsh256 (fin3To4 j) k * v (Sum.inr (Sum.inr k))) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, ← hw_eq (fin3To4 j)]
  have hd_G : ∀ a1 b1 : Bool, dotR (tcVec (.hidden a1 b1)) v =
      tcG * a + tcAlpha * (bSign a1 * p 0 + bSign b1 * p 1 + bSign a1 * bSign b1 * p 2) := by
    intro a1 b1; rw [dotR_tc_split, ha_eq]; simp only [tcVec, zero_mul, add_zero]
    have h1 : ∑ k : Fin (16 ^ 2),
        tcAlpha * (bSign a1 * walsh256 wIdx0 k + bSign b1 * walsh256 wIdx1 k +
          bSign a1 * bSign b1 * walsh256 wIdx2 k) * v (Sum.inr (Sum.inr k)) =
        (tcAlpha * bSign a1) * (∑ k : Fin (16 ^ 2), walsh256 wIdx0 k * v (Sum.inr (Sum.inr k))) +
        (tcAlpha * bSign b1) * (∑ k : Fin (16 ^ 2), walsh256 wIdx1 k * v (Sum.inr (Sum.inr k))) +
        (tcAlpha * bSign a1 * bSign b1) * (∑ k : Fin (16 ^ 2), walsh256 wIdx2 k * v (Sum.inr (Sum.inr k))) := by
      have hexp : ∀ k : Fin (16 ^ 2),
          tcAlpha * (bSign a1 * walsh256 wIdx0 k + bSign b1 * walsh256 wIdx1 k +
            bSign a1 * bSign b1 * walsh256 wIdx2 k) * v (Sum.inr (Sum.inr k)) =
          (tcAlpha * bSign a1) * (walsh256 wIdx0 k * v (Sum.inr (Sum.inr k))) +
          (tcAlpha * bSign b1) * (walsh256 wIdx1 k * v (Sum.inr (Sum.inr k))) +
          (tcAlpha * bSign a1 * bSign b1) * (walsh256 wIdx2 k * v (Sum.inr (Sum.inr k))) := fun _ => by ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h1, ← hw_eq wIdx0, ← hw_eq wIdx1, ← hw_eq wIdx2]
    have hp0 : p 0 = dotR v (tcLiftedWalsh wIdx0) := rfl
    have hp1 : p 1 = dotR v (tcLiftedWalsh wIdx1) := rfl
    have hp2 : p 2 = dotR v (tcLiftedWalsh wIdx2) := rfl
    rw [hp0, hp1, hp2]; ring
  ext coord
  dsimp only [tcGramMulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, vres]
  rw [tc_sum_split]
  simp_rw [hd_basis, hd_bal, hd_crown, hd_D, hd_M, hd_A, hd_G, tcCount]
  rcases coord with ⟨⟩ | (⟨⟩ | m)
  · -- Coordinate `e₀`:
    simp only [tcVec, tcShellVec, tcE0, tcZ1, tcU1, tcLiftedWalsh, bSign, ite_true,
      Bool.false_eq_true, ite_false, mul_zero, add_zero, sub_zero, Fin.sum_univ_three, ha_eq]
    have hS0 : ∑ i : Fin (16 ^ 2), (1 : ℝ) * (tcCs * v (Sum.inl ()) + tcRs * v (Sum.inr (Sum.inr i))) * tcCs =
        256 * tcCs ^ 2 * v (Sum.inl ()) + 16 * tcCs * tcRs * c := by
      have hexp : ∀ i : Fin (16 ^ 2),
          (1 : ℝ) * (tcCs * v (Sum.inl ()) + tcRs * v (Sum.inr (Sum.inr i))) * tcCs =
          (tcCs ^ 2 * v (Sum.inl ())) + (tcCs * tcRs) * v (Sum.inr (Sum.inr i)) := fun _ => by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum]
      rw [hc_eq]; push_cast; ring
    simp only [Nat.cast_one]
    rw [hS0]
    have h16000 : ((16000 : ℕ) : ℝ) = 16000 := by norm_num
    have h20000 : ((20000 : ℕ) : ℝ) = 20000 := by norm_num
    rw [h16000, h20000]
    dsimp [tcM00, tcM01, tcM02, tcCs, tcCD, tcCm, tcCa, tcG]
    ring_nf; rw [hb.2.1.1]; ring
  · -- Coordinate `z₁`:
    simp only [tcVec, tcShellVec, tcE0, tcZ1, tcU1, tcLiftedWalsh, bSign, ite_true,
      Bool.false_eq_true, ite_false, mul_zero, add_zero, zero_add, sub_zero,
      Finset.sum_const_zero, Fin.sum_univ_three, Nat.cast_one, one_mul, hsz_eq]
    ring_nf
    rw [hb.2.2.1.1, hb.2.2.2.2.2.2.2.2.1.1, hb.2.2.2.2.2.2.2.2.2.1.1, hb.2.2.2.2.2.2.2.2.2.2.1]
    dsimp [tcLamZ1]; ring
  · -- Coordinate `Sum.inr (Sum.inr m)` (`m : Fin (16 ^ 2)`):
    simp only [tcVec, tcShellVec, tcE0, tcZ1, tcU1, tcLiftedWalsh, bSign, ite_true,
      Bool.false_eq_true, ite_false, mul_zero, add_zero, zero_add, sub_zero,
      Fin.sum_univ_three, Nat.cast_one, one_mul, fin3To4]
    have hSm : ∑ i : Fin (16 ^ 2), (tcCs * a + tcRs * v (Sum.inr (Sum.inr i))) * (if m = i then tcRs else 0) =
        tcCs * tcRs * a + tcRs ^ 2 * v (Sum.inr (Sum.inr m)) := by
      have hrew : ∀ i : Fin (16 ^ 2),
          (tcCs * a + tcRs * v (Sum.inr (Sum.inr i))) * (if m = i then tcRs else 0) =
          if i = m then tcCs * tcRs * a + tcRs ^ 2 * v (Sum.inr (Sum.inr i)) else 0 := by
        intro i; by_cases hi : i = m
        · subst hi; simp; ring
        · have hmi : m ≠ i := Ne.symm hi; simp [hi, hmi]
      simp_rw [hrew, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hSm]
    have h16000 : ((16000 : ℕ) : ℝ) = 16000 := by norm_num
    have h20000 : ((20000 : ℕ) : ℝ) = 20000 := by norm_num
    rw [h16000, h20000]
    have hpm0 : tcPm 0 = 55 / 100 := rfl
    have hpm1 : tcPm 1 = 56 / 100 := rfl
    have hpm2 : tcPm 2 = 57 / 100 := rfl
    have hpa0 : tcPa 0 = 640 / 1000 := rfl
    have hpa1 : tcPa 1 = 645 / 1000 := rfl
    have hpa2 : tcPa 2 = 650 / 1000 := rfl
    have hlam0 : tcLamH 0 = 302037637 / 15000 := rfl
    have hlam1 : tcLamH 1 = 604076711 / 30000 := rfl
    have hlam2 : tcLamH 2 = 302039083 / 15000 := rfl
    rw [hpm0, hpm1, hpm2, hpa0, hpa1, hpa2, hlam0, hlam1, hlam2]
    dsimp only [tcM01, tcM02, tcM11, tcM22]
    ring_nf
    rw [hb.1.1, hb.2.2.2.1.2.1, hb.2.2.2.2.1.1, hb.2.2.2.2.2.1.1, hb.2.2.2.2.2.2.1.1, hb.2.2.2.2.2.2.2.1.1]
    ring

/-- Helper: `3×3` block `V₃ = span(e₀, z₂, u₁)` algebraic eigenvalue/eigenvector localization
(no cubic solver, pure 2-region quadratic isolation!). -/
private lemma tc_V3_spec (a b c lam : ℝ)
    (hnorm_le : a ^ 2 + b ^ 2 + c ^ 2 ≤ 1)
    (hrow0 : (tcM00 - lam) * a + tcM01 * b + tcM02 * c = 0)
    (hrow1 : tcM01 * a + (tcM11 - lam) * b = 0)
    (hrow2 : tcM02 * a + (tcM22 - lam) * c = 0)
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    ((186 / 100 < lam ∧ lam < 187 / 100) ∧ (|a| ≤ 1 / 1000 ∧ |b| ≤ 1 / 1000)) ∨
    ((1000 ≤ lam ∧ ¬ (20135 < lam ∧ lam < 20136)) ∧ |c| ≤ 1 / 200) := by
  have hb := tc_param_bounds
  have hM00_b : 27468 < tcM00 ∧ tcM00 < 27469 := by dsimp [tcM00]; norm_num
  have hM11_b : 8162 < tcM11 ∧ tcM11 < 8163 := by dsimp [tcM11]; norm_num
  have hM22_b : 1864 / 1000 < tcM22 ∧ tcM22 < 1865 / 1000 := by dsimp [tcM22]; norm_num
  have hM01_b : 7995 < tcM01 ∧ tcM01 < 7998 := by
    dsimp [tcM01, tcCD, tcCm]
    constructor <;>
      linarith [hb.2.2.2.2.1.2.1, hb.2.2.2.2.1.2.2, hb.2.2.2.2.2.1.2.1, hb.2.2.2.2.2.1.2.2,
        hb.2.2.2.2.2.2.1.2.1, hb.2.2.2.2.2.2.1.2.2, hb.2.2.2.2.2.2.2.1.2.1, hb.2.2.2.2.2.2.2.1.2.2]
  have hM02_b : 376 / 100 < tcM02 ∧ tcM02 < 377 / 100 := by
    dsimp [tcM02, tcCs]; constructor <;> linarith [hb.1.2.1, hb.1.2.2]
  have ha_le1 : |a| ≤ 1 := by
    have ha2 : a ^ 2 ≤ 1 := by nlinarith only [hnorm_le, sq_nonneg b, sq_nonneg c]
    exact abs_le.2 ⟨by nlinarith only [ha2], by nlinarith only [ha2]⟩
  have hc_le1 : |c| ≤ 1 := by
    have hc2 : c ^ 2 ≤ 1 := by nlinarith only [hnorm_le, sq_nonneg a, sq_nonneg b]
    exact abs_le.2 ⟨by nlinarith only [hc2], by nlinarith only [hc2]⟩
  by_cases hlam1000 : lam < 1000
  · left
    have hquad_pos : 4000 * (a ^ 2 + b ^ 2) ≤ (tcM00 - lam) * a ^ 2 + 2 * tcM01 * a * b + (tcM11 - lam) * b ^ 2 := by
      have h1 : (22468 : ℝ) * a ^ 2 + 2 * tcM01 * a * b + 3162 * b ^ 2 ≥ 0 := by
        have hdisc : tcM01 ^ 2 ≤ 22468 * 3162 := by nlinarith only [hM01_b.1, hM01_b.2]
        have hsq : 0 ≤ (22468 * a + tcM01 * b) ^ 2 := sq_nonneg _
        nlinarith only [hsq, hdisc, sq_nonneg b]
      nlinarith only [h1, hM00_b.1, hM11_b.1, hlam1000, sq_nonneg a, sq_nonneg b]
    have hquad_eq : (tcM00 - lam) * a ^ 2 + 2 * tcM01 * a * b + (tcM11 - lam) * b ^ 2 = -tcM02 * a * c := by
      linear_combination a * hrow0 + b * hrow1
    have h4000 : 4000 * (a ^ 2 + b ^ 2) ≤ 4 * |a| * |c| := by
      have h1 : -tcM02 * a * c ≤ tcM02 * (|a| * |c|) := by
        have := neg_le_abs (a * c); rw [abs_mul] at this; nlinarith only [this, hM02_b.1]
      have h2 : tcM02 * (|a| * |c|) ≤ 4 * (|a| * |c|) := by
        nlinarith only [hM02_b.2, mul_nonneg (abs_nonneg a) (abs_nonneg c)]
      linarith
    have hab_sq : a ^ 2 + b ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 * c ^ 2 := by
      have h1 : (1000 * (a ^ 2 + b ^ 2)) ^ 2 ≤ (|a| * |c|) ^ 2 := by
        have hnn : 0 ≤ 1000 * (a ^ 2 + b ^ 2) := by positivity
        nlinarith only [h4000, hnn]
      rw [mul_pow, mul_pow, sq_abs, sq_abs] at h1
      have h2 : 1000000 * (a ^ 2 + b ^ 2) ^ 2 ≤ (a ^ 2 + b ^ 2) * c ^ 2 := by
        nlinarith only [h1, sq_nonneg b, sq_nonneg c]
      by_cases h0 : a ^ 2 + b ^ 2 = 0
      · rw [h0]; positivity
      · have hpos : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
        nlinarith only [h2, hpos]
    have ha_small : |a| ≤ (1 / 1000 : ℝ) * |c| := by
      have h1 : a ^ 2 ≤ ((1 / 1000 : ℝ) * |c|) ^ 2 := by
        rw [mul_pow, sq_abs]; nlinarith only [hab_sq, sq_nonneg b]
      exact abs_le_of_sq_le_sq h1 (by positivity)
    have hb_small : |b| ≤ (1 / 1000 : ℝ) * |c| := by
      have h1 : b ^ 2 ≤ ((1 / 1000 : ℝ) * |c|) ^ 2 := by
        rw [mul_pow, sq_abs]; nlinarith only [hab_sq, sq_nonneg a]
      exact abs_le_of_sq_le_sq h1 (by positivity)
    have hc_ne0 : c ≠ 0 := by
      intro hc0; rw [hc0, abs_zero, mul_zero] at ha_small hb_small
      have ha0 : a = 0 := abs_nonpos_iff.1 ha_small
      have hb0 : b = 0 := abs_nonpos_iff.1 hb_small
      rcases hne with h | h | h <;> exact h (by assumption)
    have hlam_diff : |tcM22 - lam| * |c| ≤ (4 / 1000 : ℝ) * |c| := by
      have h1 : (tcM22 - lam) * c = -(tcM02 * a) := by linarith [hrow2]
      have h2 := congrArg abs h1
      rw [abs_mul, abs_neg, abs_mul, abs_of_pos (show (0 : ℝ) < tcM02 by linarith [hM02_b.1])] at h2
      rw [h2]; nlinarith only [hM02_b.2, ha_small, abs_nonneg a, abs_nonneg c]
    have hlam_close : |tcM22 - lam| ≤ 4 / 1000 := by
      have hcpos : 0 < |c| := abs_pos.2 hc_ne0
      nlinarith only [hlam_diff, hcpos]
    have hclose := abs_le.1 hlam_close
    refine ⟨⟨by linarith [hM22_b.1, hclose.2], by linarith [hM22_b.2, hclose.1]⟩,
      by nlinarith only [ha_small, hc_le1], by nlinarith only [hb_small, hc_le1]⟩
  · right
    have hlam_ge : 1000 ≤ lam := le_of_not_gt hlam1000
    have hc_small : |c| ≤ 1 / 200 := by
      have h1 : (lam - tcM22) * c = tcM02 * a := by linarith [hrow2]
      have h2 := congrArg abs h1
      rw [abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < lam - tcM22 by linarith [hlam_ge, hM22_b.2]),
        abs_of_pos (show (0 : ℝ) < tcM02 by linarith [hM02_b.1])] at h2
      have h3 : (lam - tcM22) * |c| ≤ 4 := by nlinarith only [h2, hM02_b.2, ha_le1, abs_nonneg a]
      nlinarith only [h3, hlam_ge, hM22_b.2, abs_nonneg c]
    refine ⟨⟨hlam_ge, ?_⟩, hc_small⟩
    rintro ⟨hlo, hhi⟩
    have hden1 : 0 < lam - tcM11 := by linarith [hlo, hM11_b.2]
    have hden2 : 0 < lam - tcM22 := by linarith [hlo, hM22_b.2]
    have hb_eq : b = tcM01 / (lam - tcM11) * a := by
      rw [div_mul_eq_mul_div, eq_div_iff hden1.ne']; linarith [hrow1]
    have hc_eq' : c = tcM02 / (lam - tcM22) * a := by
      rw [div_mul_eq_mul_div, eq_div_iff hden2.ne']; linarith [hrow2]
    have ha_zero : ((tcM00 - lam) + tcM01 ^ 2 / (lam - tcM11) + tcM02 ^ 2 / (lam - tcM22)) * a = 0 := by
      calc ((tcM00 - lam) + tcM01 ^ 2 / (lam - tcM11) + tcM02 ^ 2 / (lam - tcM22)) * a
          = (tcM00 - lam) * a + tcM01 * (tcM01 / (lam - tcM11) * a) +
            tcM02 * (tcM02 / (lam - tcM22) * a) := by ring
        _ = (tcM00 - lam) * a + tcM01 * b + tcM02 * c := by rw [← hb_eq, ← hc_eq']
        _ = 0 := hrow0
    have hcoeff_pos : 0 < (tcM00 - lam) + tcM01 ^ 2 / (lam - tcM11) + tcM02 ^ 2 / (lam - tcM22) := by
      have h1 : 0 < tcM00 - lam := by linarith [hM00_b.1, hhi]
      have h2 : 0 ≤ tcM01 ^ 2 / (lam - tcM11) := div_nonneg (sq_nonneg _) hden1.le
      have h3 : 0 ≤ tcM02 ^ 2 / (lam - tcM22) := div_nonneg (sq_nonneg _) hden2.le
      linarith
    have ha0 : a = 0 := (mul_eq_zero.1 ha_zero).resolve_left hcoeff_pos.ne'
    rw [ha0, mul_zero] at hb_eq hc_eq'
    rcases hne with h | h | h <;> exact h (by assumption)

/-- Helper: decompose any unit eigenvector `v` of `tcGramMulVec` into the 7 orthonormal
basis directions `{e₀, z₁, u₁, w₃, w₀, w₁, w₂}` plus residual `vres`, giving Parseval and all
8 eigen-projection equations cleanly within a small heartbeat budget. -/
private lemma tc_gram_eigen_coords (v : TwoCrownCoord → ℝ) (lam : ℝ)
    (hv1 : dotR v v = 1) (hGv : tcGramMulVec v = lam • v) :
    ∃ (a sz c b p0 p1 p2 : ℝ) (vres : TwoCrownCoord → ℝ),
      a = dotR v tcE0 ∧
      sz = dotR v tcZ1 ∧
      c = dotR v tcU1 ∧
      b = dotR v (tcLiftedWalsh wIdx3) ∧
      p0 = dotR v (tcLiftedWalsh wIdx0) ∧
      p1 = dotR v (tcLiftedWalsh wIdx1) ∧
      p2 = dotR v (tcLiftedWalsh wIdx2) ∧
      (v = a • tcE0 + sz • tcZ1 + c • tcU1 + b • tcLiftedWalsh wIdx3 +
          p0 • tcLiftedWalsh wIdx0 + p1 • tcLiftedWalsh wIdx1 + p2 • tcLiftedWalsh wIdx2 + vres) ∧
      (a ^ 2 + sz ^ 2 + c ^ 2 + b ^ 2 + p0 ^ 2 + p1 ^ 2 + p2 ^ 2 + dotR vres vres = 1) ∧
      ((tcM00 - lam) * a + tcM01 * b + tcM02 * c = 0) ∧
      (tcM01 * a + (tcM11 - lam) * b = 0) ∧
      (tcM02 * a + (tcM22 - lam) * c = 0) ∧
      ((tcLamZ1 - lam) * sz = 0) ∧
      ((tcLamH 0 - lam) * p0 = 0) ∧
      ((tcLamH 1 - lam) * p1 = 0) ∧
      ((tcLamH 2 - lam) * p2 = 0) ∧
      ((tcRs ^ 2 - lam) * dotR vres vres = 0) := by
  set a := dotR v tcE0
  set sz := dotR v tcZ1
  set c := dotR v tcU1
  set b := dotR v (tcLiftedWalsh wIdx3)
  set p0 := dotR v (tcLiftedWalsh wIdx0)
  set p1 := dotR v (tcLiftedWalsh wIdx1)
  set p2 := dotR v (tcLiftedWalsh wIdx2)
  set vres : TwoCrownCoord → ℝ :=
    v - a • tcE0 - sz • tcZ1 - c • tcU1 - b • tcLiftedWalsh wIdx3 -
      p0 • tcLiftedWalsh wIdx0 - p1 • tcLiftedWalsh wIdx1 - p2 • tcLiftedWalsh wIdx2
  have hcf := tcGramMulVec_closed_form v
  dsimp only at hcf
  have hE0_E0 : dotR tcE0 tcE0 = 1 := by rw [dotR_tc_split]; simp [tcE0]
  have hZ1_Z1 : dotR tcZ1 tcZ1 = 1 := by rw [dotR_tc_split]; simp [tcZ1]
  have hU1_U1 : dotR tcU1 tcU1 = 1 := by
    rw [dotR_tc_split]; simp [tcU1, Finset.sum_const, nsmul_eq_mul]; norm_num
  have hW_W : ∀ k l : Fin 4, dotR (tcLiftedWalsh k) (tcLiftedWalsh l) = if k = l then 1 else 0 := by
    intro k l; rw [dotR_tc_split]; simp only [tcLiftedWalsh, mul_zero, zero_add]
    exact walsh256_orthonormal k l
  have hE0_Z1 : dotR tcE0 tcZ1 = 0 := by rw [dotR_tc_split]; simp [tcE0, tcZ1]
  have hE0_U1 : dotR tcE0 tcU1 = 0 := by rw [dotR_tc_split]; simp [tcE0, tcU1]
  have hE0_W : ∀ k, dotR tcE0 (tcLiftedWalsh k) = 0 := fun k => by
    rw [dotR_tc_split]; simp [tcE0, tcLiftedWalsh]
  have hZ1_U1 : dotR tcZ1 tcU1 = 0 := by rw [dotR_tc_split]; simp [tcZ1, tcU1]
  have hZ1_W : ∀ k, dotR tcZ1 (tcLiftedWalsh k) = 0 := fun k => by
    rw [dotR_tc_split]; simp [tcZ1, tcLiftedWalsh]
  have hU1_W : ∀ k, dotR tcU1 (tcLiftedWalsh k) = 0 := fun k => by
    rw [dotR_tc_split]; simp only [tcU1, tcLiftedWalsh, mul_zero, zero_add]
    rw [← Finset.mul_sum, walsh256_sum_zero, mul_zero]
  have hvres_E0 : dotR vres tcE0 = 0 := by
    dsimp [vres]; simp only [dotR_sub_left, dotR_smul_left, hE0_E0, dotR_comm tcZ1 tcE0, hE0_Z1,
      dotR_comm tcU1 tcE0, hE0_U1, dotR_comm (tcLiftedWalsh _) tcE0, hE0_W]; ring
  have hvres_Z1 : dotR vres tcZ1 = 0 := by
    dsimp [vres]; simp only [dotR_sub_left, dotR_smul_left, hE0_Z1, hZ1_Z1,
      dotR_comm tcU1 tcZ1, hZ1_U1, dotR_comm (tcLiftedWalsh _) tcZ1, hZ1_W]; ring
  have hvres_U1 : dotR vres tcU1 = 0 := by
    dsimp [vres]; simp only [dotR_sub_left, dotR_smul_left, hE0_U1, hZ1_U1, hU1_U1,
      dotR_comm (tcLiftedWalsh _) tcU1, hU1_W]; ring
  have hvres_W : ∀ k : Fin 4, dotR vres (tcLiftedWalsh k) = 0 := by
    intro k; dsimp [vres]
    simp only [dotR_sub_left, dotR_smul_left, hE0_W, hZ1_W, hU1_W, hW_W]
    fin_cases k <;> simp [wIdx0, wIdx1, wIdx2, wIdx3, b, p0, p1, p2]
  have hdecomp : v = a • tcE0 + sz • tcZ1 + c • tcU1 + b • tcLiftedWalsh wIdx3 +
      p0 • tcLiftedWalsh wIdx0 + p1 • tcLiftedWalsh wIdx1 + p2 • tcLiftedWalsh wIdx2 + vres := by
    ext i; dsimp [vres, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hparseval : a ^ 2 + sz ^ 2 + c ^ 2 + b ^ 2 + p0 ^ 2 + p1 ^ 2 + p2 ^ 2 + dotR vres vres = 1 := by
    have h1 := hv1
    conv_lhs at h1 => arg 1; rw [hdecomp]
    simp only [dotR_add_left, dotR_smul_left] at h1
    have hdot_v_res : dotR vres v = dotR vres vres := by
      conv_lhs => rw [hdecomp]
      simp only [dotR_add_right, dotR_smul_right, hvres_E0, hvres_Z1, hvres_U1, hvres_W]; ring
    rw [hdot_v_res] at h1
    have h1' : a * a + sz * sz + c * c + b * b + p0 * p0 + p1 * p1 + p2 * p2 + dotR vres vres = 1 := by
      simpa only [dotR_comm tcE0 v, dotR_comm tcZ1 v, dotR_comm tcU1 v,
        dotR_comm (tcLiftedWalsh _) v] using h1
    linarith [h1', sq a, sq sz, sq c, sq b, sq p0, sq p1, sq p2]
  have hEq : (tcM00 * a + tcM01 * b + tcM02 * c) • tcE0 +
      (tcLamZ1 * sz) • tcZ1 +
      (tcM01 * a + tcM11 * b) • tcLiftedWalsh wIdx3 +
      (tcM02 * a + tcM22 * c) • tcU1 +
      (tcLamH 0 * p0) • tcLiftedWalsh wIdx0 +
      (tcLamH 1 * p1) • tcLiftedWalsh wIdx1 +
      (tcLamH 2 * p2) • tcLiftedWalsh wIdx2 +
      tcRs ^ 2 • vres = lam • v := hcf.symm.trans hGv
  have hrow0 : (tcM00 - lam) * a + tcM01 * b + tcM02 * c = 0 := by
    have h := congrArg (fun u => dotR u tcE0) hEq
    simp only [dotR_add_left, dotR_smul_left, hE0_E0, dotR_comm tcZ1 tcE0, hE0_Z1,
      dotR_comm tcU1 tcE0, hE0_U1, dotR_comm (tcLiftedWalsh _) tcE0, hE0_W, hvres_E0] at h
    dsimp [a] at h ⊢; linarith
  have hrow1 : tcM01 * a + (tcM11 - lam) * b = 0 := by
    have h := congrArg (fun u => dotR u (tcLiftedWalsh wIdx3)) hEq
    simp only [dotR_add_left, dotR_smul_left, hE0_W, hZ1_W, hU1_W, hW_W, hvres_W] at h
    have h30 : wIdx0 ≠ wIdx3 := by decide
    have h31 : wIdx1 ≠ wIdx3 := by decide
    have h32 : wIdx2 ≠ wIdx3 := by decide
    simp only [h30, h31, h32, ite_true, ite_false] at h
    dsimp [b] at h ⊢; linarith
  have hrow2 : tcM02 * a + (tcM22 - lam) * c = 0 := by
    have h := congrArg (fun u => dotR u tcU1) hEq
    simp only [dotR_add_left, dotR_smul_left, hE0_U1, hZ1_U1, hU1_U1,
      dotR_comm (tcLiftedWalsh _) tcU1, hU1_W, hvres_U1] at h
    dsimp [c] at h ⊢; linarith
  have hrowZ1 : (tcLamZ1 - lam) * sz = 0 := by
    have h := congrArg (fun u => dotR u tcZ1) hEq
    simp only [dotR_add_left, dotR_smul_left, hE0_Z1, hZ1_Z1, dotR_comm tcU1 tcZ1, hZ1_U1,
      dotR_comm (tcLiftedWalsh _) tcZ1, hZ1_W, hvres_Z1] at h
    dsimp [sz] at h ⊢; linarith
  have hrowP0 : (tcLamH 0 - lam) * p0 = 0 := by
    have h := congrArg (fun u => dotR u (tcLiftedWalsh wIdx0)) hEq
    simp only [dotR_add_left, dotR_smul_left, hE0_W, hZ1_W, hU1_W, hW_W, hvres_W] at h
    have h1 : wIdx3 ≠ wIdx0 := by decide
    have h2 : wIdx1 ≠ wIdx0 := by decide
    have h3 : wIdx2 ≠ wIdx0 := by decide
    simp only [h1, h2, h3, ite_true, ite_false] at h
    dsimp [p0] at h ⊢; linarith
  have hrowP1 : (tcLamH 1 - lam) * p1 = 0 := by
    have h := congrArg (fun u => dotR u (tcLiftedWalsh wIdx1)) hEq
    simp only [dotR_add_left, dotR_smul_left, hE0_W, hZ1_W, hU1_W, hW_W, hvres_W] at h
    have h1 : wIdx3 ≠ wIdx1 := by decide
    have h2 : wIdx0 ≠ wIdx1 := by decide
    have h3 : wIdx2 ≠ wIdx1 := by decide
    simp only [h1, h2, h3, ite_true, ite_false] at h
    dsimp [p1] at h ⊢; linarith
  have hrowP2 : (tcLamH 2 - lam) * p2 = 0 := by
    have h := congrArg (fun u => dotR u (tcLiftedWalsh wIdx2)) hEq
    simp only [dotR_add_left, dotR_smul_left, hE0_W, hZ1_W, hU1_W, hW_W, hvres_W] at h
    have h1 : wIdx3 ≠ wIdx2 := by decide
    have h2 : wIdx0 ≠ wIdx2 := by decide
    have h3 : wIdx1 ≠ wIdx2 := by decide
    simp only [h1, h2, h3, ite_true, ite_false] at h
    dsimp [p2] at h ⊢; linarith
  have hrowRes : (tcRs ^ 2 - lam) * dotR vres vres = 0 := by
    have h := congrArg (fun u => dotR u vres) hEq
    simp only [dotR_add_left, dotR_smul_left, dotR_comm tcE0 vres, hvres_E0,
      dotR_comm tcZ1 vres, hvres_Z1, dotR_comm tcU1 vres, hvres_U1,
      dotR_comm (tcLiftedWalsh _) vres, hvres_W] at h
    have hvv : dotR v vres = dotR vres vres := by
      rw [dotR_comm]; conv_lhs => rw [hdecomp]
      simp only [dotR_add_right, dotR_smul_right, hvres_E0, hvres_Z1, hvres_U1, hvres_W]; ring
    rw [hvv] at h; linarith
  exact ⟨a, sz, c, b, p0, p1, p2, vres, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    hdecomp, hparseval, hrow0, hrow1, hrow2, hrowZ1, hrowP0, hrowP1, hrowP2, hrowRes⟩

/-- **Complete 5-Class Universal Eigenvector Dichotomy for Wall 9B (`ℝ^{258}`):**
EVERY unit eigenvector `v` of `tcGramMulVec` (`‖v‖ = 1, G_U v = λ v`) MUST belong to ONE of
five exact algebraic classes (zero numerical eigensolver, works for EVERY orthonormal eigenbasis!):
1. `v = ±tcLiftedWalsh (fin3To4 j)` (`j ∈ {0, 1, 2}`);
2. `v = ±tcZ1`;
3. `v = a • tcE0 + b • tcLiftedWalsh wIdx3 + c • tcU1` with `a² + b² + c² = 1` and `|c| ≤ 1 / 200`;
4. `v = a • tcE0 + b • tcLiftedWalsh wIdx3 + c • tcU1` with `a² + b² + c² = 1`, `|a| ≤ 1 / 1000`, `|b| ≤ 1 / 1000`;
5. `v ∈ W_res` (`dotR v tcE0 = 0`, `dotR v tcZ1 = 0`, `dotR v tcU1 = 0`, `∀ k : Fin 4, dotR v (tcLiftedWalsh k) = 0`). -/
private lemma ne_zero_or_of_not_and {a b c : ℝ} (h : ¬(a = 0 ∧ b = 0 ∧ c = 0)) :
    a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · right; right; intro hc; exact h ⟨ha, hb, hc⟩
    · right; left; exact hb
  · left; exact ha

theorem tc_gram_spectrum_and_dichotomy (v : TwoCrownCoord → ℝ) (lam : ℝ)
    (hv1 : dotR v v = 1) (hGv : tcGramMulVec v = lam • v) :
    (∃ j : Fin 3, v = tcLiftedWalsh (fin3To4 j) ∨ v = -tcLiftedWalsh (fin3To4 j)) ∨
    (v = tcZ1 ∨ v = -tcZ1) ∨
    (∃ a b c : ℝ, v = a • tcE0 + b • tcLiftedWalsh wIdx3 + c • tcU1 ∧
      a ^ 2 + b ^ 2 + c ^ 2 = 1 ∧ (|c| ≤ 1 / 200 ∨ (|a| ≤ 1 / 1000 ∧ |b| ≤ 1 / 1000))) ∨
    (dotR v tcE0 = 0 ∧ dotR v tcZ1 = 0 ∧ dotR v tcU1 = 0 ∧
      ∀ k : Fin 4, dotR v (tcLiftedWalsh k) = 0) := by
  obtain ⟨a, sz, c, b, p0, p1, p2, vres, ha_def, hsz_def, hc_def, hb_def, hp0_def, hp1_def, hp2_def,
    hdecomp, hparseval, hrow0, hrow1, hrow2, hrowZ1, hrowP0, hrowP1, hrowP2, hrowRes⟩ :=
    tc_gram_eigen_coords v lam hv1 hGv
  have hZ1_b : 163 / 100 < tcLamZ1 ∧ tcLamZ1 < 164 / 100 := by dsimp [tcLamZ1]; norm_num
  have hH_sep : 20135 < tcLamH 0 ∧ tcLamH 0 < tcLamH 1 ∧ tcLamH 1 < tcLamH 2 ∧ tcLamH 2 < 20136 := by
    dsimp [tcLamH]; norm_num
  have hrs2_b : 93 / 100 < tcRs ^ 2 ∧ tcRs ^ 2 < 94 / 100 := by rw [tc_param_bounds.1.1]; norm_num
  have hnorm_le : a ^ 2 + b ^ 2 + c ^ 2 ≤ 1 := by
    nlinarith only [hparseval, sq_nonneg sz, sq_nonneg p0, sq_nonneg p1, sq_nonneg p2, dotR_self_nonneg vres]
  have hV3_spec := tc_V3_spec a b c lam hnorm_le hrow0 hrow1 hrow2
  -- Now split by which disjoint eigenvalue component is nonzero!
  have hvres_eq0_of : dotR vres vres = 0 → vres = 0 := by
    intro h0; ext coord
    have hnn : ∀ i : TwoCrownCoord, 0 ≤ vres i ^ 2 := fun _ => sq_nonneg _
    have hsum0 : ∑ i : TwoCrownCoord, vres i ^ 2 = 0 := by
      simpa [dotR, sq] using h0
    exact sq_eq_zero_iff.1 ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn i)).1 hsum0 coord (Finset.mem_univ _))
  by_cases hp0 : p0 ≠ 0
  · left; refine ⟨0, ?_⟩
    have hlam : lam = tcLamH 0 := by
      have := (mul_eq_zero.1 hrowP0).resolve_right hp0; linarith
    have hp1' : p1 = 0 := (mul_eq_zero.1 hrowP1).resolve_left (by rw [hlam]; linarith [hH_sep.2.1])
    have hp2' : p2 = 0 := (mul_eq_zero.1 hrowP2).resolve_left (by rw [hlam]; linarith [hH_sep.2.1, hH_sep.2.2.1])
    have hsz' : sz = 0 := (mul_eq_zero.1 hrowZ1).resolve_left (by rw [hlam]; linarith [hZ1_b.2, hH_sep.1])
    have hres' : vres = 0 := hvres_eq0_of ((mul_eq_zero.1 hrowRes).resolve_left (by rw [hlam]; linarith [hrs2_b.2, hH_sep.1]))
    have habc0 : a = 0 ∧ b = 0 ∧ c = 0 := by
      by_contra hne
      have hne' : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := ne_zero_or_of_not_and hne
      rcases hV3_spec hne' with ⟨⟨_, hlt⟩, _⟩ | ⟨⟨_, hnot⟩, _⟩
      · rw [hlam] at hlt; linarith [hH_sep.1]
      · exact hnot ⟨by rw [hlam]; exact hH_sep.1, by rw [hlam]; linarith [hH_sep.2.1, hH_sep.2.2.1, hH_sep.2.2.2]⟩
    have hp0_sq : p0 ^ 2 = 1 := by
      rw [habc0.1, habc0.2.1, habc0.2.2, hsz', hp1', hp2', hres', dotR_zero_left] at hparseval
      linarith only [hparseval]
    rcases sq_eq_one_iff.1 hp0_sq with h1 | hm1
    · left; rw [hdecomp, habc0.1, habc0.2.1, habc0.2.2, hsz', hp1', hp2', hres', h1]
      ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, fin3To4]; ring
    · right; rw [hdecomp, habc0.1, habc0.2.1, habc0.2.2, hsz', hp1', hp2', hres', hm1]
      ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Pi.neg_apply, smul_eq_mul, fin3To4]; ring
  · push Not at hp0
    by_cases hp1 : p1 ≠ 0
    · left; refine ⟨1, ?_⟩
      have hlam : lam = tcLamH 1 := by
        have := (mul_eq_zero.1 hrowP1).resolve_right hp1; linarith only [this]
      have hp2' : p2 = 0 := (mul_eq_zero.1 hrowP2).resolve_left (by rw [hlam]; linarith only [hH_sep.2.2.1])
      have hsz' : sz = 0 := (mul_eq_zero.1 hrowZ1).resolve_left (by rw [hlam]; linarith only [hZ1_b.2, hH_sep.1, hH_sep.2.1])
      have hres' : vres = 0 := hvres_eq0_of ((mul_eq_zero.1 hrowRes).resolve_left (by rw [hlam]; linarith only [hrs2_b.2, hH_sep.1, hH_sep.2.1]))
      have habc0 : a = 0 ∧ b = 0 ∧ c = 0 := by
        by_contra hne
        have hne' : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := ne_zero_or_of_not_and hne
        rcases hV3_spec hne' with ⟨⟨_, hlt⟩, _⟩ | ⟨⟨_, hnot⟩, _⟩
        · rw [hlam] at hlt; linarith only [hlt, hH_sep.1, hH_sep.2.1]
        · exact hnot ⟨by rw [hlam]; linarith only [hH_sep.1, hH_sep.2.1], by rw [hlam]; linarith only [hH_sep.2.2.1, hH_sep.2.2.2]⟩
      have hp1_sq : p1 ^ 2 = 1 := by
        rw [habc0.1, habc0.2.1, habc0.2.2, hsz', hp0, hp2', hres', dotR_zero_left] at hparseval
        linarith only [hparseval]
      rcases sq_eq_one_iff.1 hp1_sq with h1 | hm1
      · left; rw [hdecomp, habc0.1, habc0.2.1, habc0.2.2, hsz', hp0, hp2', hres', h1]
        ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, fin3To4]; ring
      · right; rw [hdecomp, habc0.1, habc0.2.1, habc0.2.2, hsz', hp0, hp2', hres', hm1]
        ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Pi.neg_apply, smul_eq_mul, fin3To4]; ring
    · push Not at hp1
      by_cases hp2 : p2 ≠ 0
      · left; refine ⟨2, ?_⟩
        have hlam : lam = tcLamH 2 := by
          have := (mul_eq_zero.1 hrowP2).resolve_right hp2; linarith only [this]
        have hsz' : sz = 0 := (mul_eq_zero.1 hrowZ1).resolve_left (by rw [hlam]; linarith only [hZ1_b.2, hH_sep.1, hH_sep.2.1, hH_sep.2.2.1])
        have hres' : vres = 0 := hvres_eq0_of ((mul_eq_zero.1 hrowRes).resolve_left (by rw [hlam]; linarith only [hrs2_b.2, hH_sep.1, hH_sep.2.1, hH_sep.2.2.1]))
        have habc0 : a = 0 ∧ b = 0 ∧ c = 0 := by
          by_contra hne
          have hne' : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := ne_zero_or_of_not_and hne
          rcases hV3_spec hne' with ⟨⟨_, hlt⟩, _⟩ | ⟨⟨_, hnot⟩, _⟩
          · rw [hlam] at hlt; linarith only [hlt, hH_sep.1, hH_sep.2.1, hH_sep.2.2.1]
          · exact hnot ⟨by rw [hlam]; linarith only [hH_sep.1, hH_sep.2.1, hH_sep.2.2.1], by rw [hlam]; exact hH_sep.2.2.2⟩
        have hp2_sq : p2 ^ 2 = 1 := by
          rw [habc0.1, habc0.2.1, habc0.2.2, hsz', hp0, hp1, hres', dotR_zero_left] at hparseval
          linarith only [hparseval]
        rcases sq_eq_one_iff.1 hp2_sq with h1 | hm1
        · left; rw [hdecomp, habc0.1, habc0.2.1, habc0.2.2, hsz', hp0, hp1, hres', h1]
          ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, fin3To4]; ring
        · right; rw [hdecomp, habc0.1, habc0.2.1, habc0.2.2, hsz', hp0, hp1, hres', hm1]
          ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Pi.neg_apply, smul_eq_mul, fin3To4]; ring
      · push Not at hp2
        by_cases hsz : sz ≠ 0
        · right; left
          have hlam : lam = tcLamZ1 := by
            have := (mul_eq_zero.1 hrowZ1).resolve_right hsz; linarith only [this]
          have hres' : vres = 0 := hvres_eq0_of ((mul_eq_zero.1 hrowRes).resolve_left (by rw [hlam]; linarith only [hrs2_b.2, hZ1_b.1]))
          have habc0 : a = 0 ∧ b = 0 ∧ c = 0 := by
            by_contra hne
            have hne' : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := ne_zero_or_of_not_and hne
            rcases hV3_spec hne' with ⟨⟨hlo, _⟩, _⟩ | ⟨⟨hge, _⟩, _⟩
            · rw [hlam] at hlo; linarith only [hlo, hZ1_b.2]
            · rw [hlam] at hge; linarith only [hge, hZ1_b.2]
          have hsz_sq : sz ^ 2 = 1 := by
            rw [habc0.1, habc0.2.1, habc0.2.2, hp0, hp1, hp2, hres', dotR_zero_left] at hparseval
            linarith only [hparseval]
          rcases sq_eq_one_iff.1 hsz_sq with h1 | hm1
          · left; rw [hdecomp, habc0.1, habc0.2.1, habc0.2.2, hp0, hp1, hp2, hres', h1]
            ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; ring
          · right; rw [hdecomp, habc0.1, habc0.2.1, habc0.2.2, hp0, hp1, hp2, hres', hm1]
            ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Pi.neg_apply, smul_eq_mul]; ring
        · push Not at hsz
          by_cases habc : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0
          · right; right; left
            have hspec := hV3_spec habc
            have hlam_gt1 : 1 < lam := by
              rcases hspec with ⟨⟨hlo, _⟩, _⟩ | ⟨⟨hge, _⟩, _⟩ <;> linarith
            have hres' : vres = 0 := hvres_eq0_of ((mul_eq_zero.1 hrowRes).resolve_left (by linarith only [hrs2_b.2, hlam_gt1]))
            have hnorm : a ^ 2 + b ^ 2 + c ^ 2 = 1 := by
              rw [hsz, hp0, hp1, hp2, hres', dotR_zero_left] at hparseval
              linarith only [hparseval]
            have hveq : v = a • tcE0 + b • tcLiftedWalsh wIdx3 + c • tcU1 := by
              rw [hdecomp, hsz, hp0, hp1, hp2, hres']; ext i
              simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, zero_mul, add_zero]; ring
            refine ⟨a, b, c, hveq, hnorm, ?_⟩
            rcases hspec with ⟨_, hsmall⟩ | ⟨_, hcsmall⟩
            · exact Or.inr hsmall
            · exact Or.inl hcsmall
          · right; right; right
            have ha0 : a = 0 := not_not.1 fun h => habc (Or.inl h)
            have hb0 : b = 0 := not_not.1 fun h => habc (Or.inr (Or.inl h))
            have hc0 : c = 0 := not_not.1 fun h => habc (Or.inr (Or.inr h))
            refine ⟨ha_def.symm.trans ha0, hsz_def.symm.trans hsz, hc_def.symm.trans hc0, fun k => ?_⟩
            fin_cases k
            · exact hp0_def.symm.trans hp0
            · exact hp1_def.symm.trans hp1
            · exact hp2_def.symm.trans hp2
            · exact hb_def.symm.trans hb0

/-! ### Part 3E. Modular Helpers & Main Theorem `[WALL 9B]`: Breaking ALL 1-Step Contact Tilts
`±e + λ c` (`λ ∈ {-1, 0, 1}`) Inside BOTH MVEEs, Plus 2-Step Crown Escape! -/

/-- Helper: strict convex hull of `S_aff` beats `G` for EVERY nonzero `w ⊥ {h₀, h₁, h₂}`. -/
private lemma tc_conv_W (w : TwoCrownCoord → ℝ)
    (hwW : ∀ j : Fin 3, dotR w (tcLiftedWalsh (fin3To4 j)) = 0) (hw0 : w ≠ 0) :
    ∃ b : TwoCrownIdx, tcIsSafe b = true ∧
      ∀ a1 b1 : Bool, dotR (tcVec (.hidden a1 b1)) w < dotR (tcVec b) w := by
  have hb := tc_param_bounds
  have hrs_lo := hb.1.2.1; have hchi_lo := hb.2.1.2.1; have hrhi_lo := hb.2.2.1.2.1
  · have hG_w : ∀ a1 b1 : Bool, dotR (tcVec (.hidden a1 b1)) w = tcG * w (Sum.inl ()) := by
      intro a1 b1; rw [dotR_tc_split]; simp only [tcVec, zero_mul, add_zero]
      have hz : ∀ j : Fin 3, ∑ k : Fin (16 ^ 2), walsh256 (fin3To4 j) k * w (Sum.inr (Sum.inr k)) = 0 := by
        intro j; have hj := hwW j; rw [dotR_tc_split] at hj
        simp only [tcLiftedWalsh, mul_zero, zero_add] at hj; simpa [mul_comm] using hj
      have h1 : ∑ k : Fin (16 ^ 2), tcAlpha * (bSign a1 * walsh256 wIdx0 k + bSign b1 * walsh256 wIdx1 k +
          bSign a1 * bSign b1 * walsh256 wIdx2 k) * w (Sum.inr (Sum.inr k)) = 0 := by
        have hexp : ∀ k : Fin (16 ^ 2),
            tcAlpha * (bSign a1 * walsh256 wIdx0 k + bSign b1 * walsh256 wIdx1 k +
              bSign a1 * bSign b1 * walsh256 wIdx2 k) * w (Sum.inr (Sum.inr k)) =
            (tcAlpha * bSign a1) * (walsh256 wIdx0 k * w (Sum.inr (Sum.inr k))) +
            (tcAlpha * bSign b1) * (walsh256 wIdx1 k * w (Sum.inr (Sum.inr k))) +
            (tcAlpha * bSign a1 * bSign b1) * (walsh256 wIdx2 k * w (Sum.inr (Sum.inr k))) := fun _ => by ring
        simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
        have h0 : ∑ k : Fin (16 ^ 2), walsh256 wIdx0 k * w (Sum.inr (Sum.inr k)) = 0 := hz 0
        have h1' : ∑ k : Fin (16 ^ 2), walsh256 wIdx1 k * w (Sum.inr (Sum.inr k)) = 0 := hz 1
        have h2 : ∑ k : Fin (16 ^ 2), walsh256 wIdx2 k * w (Sum.inr (Sum.inr k)) = 0 := hz 2
        rw [h0, h1', h2]; ring
      rw [h1, add_zero]
    set θ : ℝ := (tcG - tcCs) / (tcChi - tcCs)
    have hdiff_pos : 0 < tcChi - tcCs := by dsimp [tcCs]; linarith [hchi_lo]
    have hθ1 : 0 < θ := div_pos (by dsimp [tcG, tcCs]; norm_num) hdiff_pos
    have hθ2 : 0 < 1 - θ := by
      rw [sub_pos, div_lt_one hdiff_pos]; dsimp [tcG]; linarith [hchi_lo]
    have hconv : θ * ((1 / 2 : ℝ) * dotR (tcVec (.shell (.crown true))) w +
        (1 / 2 : ℝ) * dotR (tcVec (.shell (.crown false))) w) +
        (1 - θ) * ((16 / 272 : ℝ) * dotR (tcVec (.shell .bal)) w +
          (1 / 272 : ℝ) * ∑ i : Fin (16 ^ 2), dotR (tcVec (.shell (.basis i))) w) =
        tcG * w (Sum.inl ()) := by
      have hTp : dotR (tcVec (.shell (.crown true))) w = tcChi * w (Sum.inl ()) + tcRhi * w (Sum.inr (Sum.inl ())) := by
        rw [dotR_tc_split]; simp [tcVec, tcShellVec, bSign]
      have hTm : dotR (tcVec (.shell (.crown false))) w = tcChi * w (Sum.inl ()) - tcRhi * w (Sum.inr (Sum.inl ())) := by
        rw [dotR_tc_split]; simp [tcVec, tcShellVec, bSign]; ring
      have hBal : dotR (tcVec (.shell .bal)) w = tcCs * w (Sum.inl ()) - (tcRs / 16) * ∑ k : Fin (16 ^ 2), w (Sum.inr (Sum.inr k)) := by
        rw [dotR_tc_split]; simp only [tcVec, tcShellVec, zero_mul, add_zero]; rw [← Finset.mul_sum]; ring
      have hBas : ∑ i : Fin (16 ^ 2), dotR (tcVec (.shell (.basis i))) w =
          256 * tcCs * w (Sum.inl ()) + tcRs * ∑ k : Fin (16 ^ 2), w (Sum.inr (Sum.inr k)) := by
        have hterm : ∀ i : Fin (16 ^ 2), dotR (tcVec (.shell (.basis i))) w =
            tcCs * w (Sum.inl ()) + tcRs * w (Sum.inr (Sum.inr i)) := by
          intro i; rw [dotR_tc_split]; simp only [tcVec, tcShellVec, zero_mul, add_zero]
          have hrew : ∀ k : Fin (16 ^ 2), (if k = i then tcRs else 0) * w (Sum.inr (Sum.inr k)) =
              if k = i then tcRs * w (Sum.inr (Sum.inr k)) else 0 := fun k => by split_ifs <;> simp
          simp_rw [hrew, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum]; push_cast; ring
      rw [hTp, hTm, hBal, hBas]; dsimp [θ]; field_simp [hdiff_pos.ne']; ring
    by_contra hno; push Not at hno
    have hle : ∀ s : TwoCrownShellIdx, dotR (tcVec (.shell s)) w ≤ tcG * w (Sum.inl ()) := fun s => by
      obtain ⟨a1, b1, h⟩ := hno (.shell s) rfl; rwa [hG_w] at h
    have hS_sum_le : ∑ i : Fin (16 ^ 2), dotR (tcVec (.shell (.basis i))) w ≤ 256 * (tcG * w (Sum.inl ())) := by
      calc ∑ i : Fin (16 ^ 2), dotR (tcVec (.shell (.basis i))) w
          ≤ ∑ _i : Fin (16 ^ 2), (tcG * w (Sum.inl ())) := Finset.sum_le_sum fun i _ => hle (.basis i)
        _ = 256 * (tcG * w (Sum.inl ())) := by simp
    have hTp_eq : dotR (tcVec (.shell (.crown true))) w = tcG * w (Sum.inl ()) := by
      nlinarith only [hconv, hθ1, hθ2, hle (.crown true), hle (.crown false), hle .bal, hS_sum_le]
    have hTm_eq : dotR (tcVec (.shell (.crown false))) w = tcG * w (Sum.inl ()) := by
      nlinarith only [hconv, hθ1, hθ2, hle (.crown true), hle (.crown false), hle .bal, hS_sum_le]
    have hBal_eq : dotR (tcVec (.shell .bal)) w = tcG * w (Sum.inl ()) := by
      nlinarith only [hconv, hθ1, hθ2, hle (.crown true), hle (.crown false), hle .bal, hS_sum_le]
    have hS_sum_eq : ∑ i : Fin (16 ^ 2), dotR (tcVec (.shell (.basis i))) w = 256 * (tcG * w (Sum.inl ())) := by
      nlinarith only [hconv, hθ1, hθ2, hle (.crown true), hle (.crown false), hle .bal, hS_sum_le]
    have hS_eq : ∀ i : Fin (16 ^ 2), dotR (tcVec (.shell (.basis i))) w = tcG * w (Sum.inl ()) := by
      intro i; by_contra hne
      have hlt := lt_of_le_of_ne (hle (.basis i)) hne
      have hsum_lt : ∑ j : Fin (16 ^ 2), dotR (tcVec (.shell (.basis j))) w <
          ∑ _j : Fin (16 ^ 2), (tcG * w (Sum.inl ())) :=
        Finset.sum_lt_sum (fun j _ => hle (.basis j)) ⟨i, Finset.mem_univ i, hlt⟩
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_lt
      norm_num at hsum_lt; linarith only [hsum_lt, hS_sum_eq]
    have hTp_val : dotR (tcVec (.shell (.crown true))) w = tcChi * w (Sum.inl ()) + tcRhi * w (Sum.inr (Sum.inl ())) := by
      rw [dotR_tc_split]; simp [tcVec, tcShellVec, bSign]
    have hTm_val : dotR (tcVec (.shell (.crown false))) w = tcChi * w (Sum.inl ()) - tcRhi * w (Sum.inr (Sum.inl ())) := by
      rw [dotR_tc_split]; simp [tcVec, tcShellVec, bSign]; ring
    have hw_inl : w (Sum.inl ()) = 0 := by
      have hsum : 2 * tcChi * w (Sum.inl ()) = 2 * tcG * w (Sum.inl ()) := by linarith [hTp_eq, hTm_eq, hTp_val, hTm_val]
      have h1 : (tcChi - tcG) * w (Sum.inl ()) = 0 := by linarith
      exact (mul_eq_zero.1 h1).resolve_left (by dsimp [tcG]; linarith [hchi_lo])
    have hw_z1 : w (Sum.inr (Sum.inl ())) = 0 := by
      have h1 : tcRhi * w (Sum.inr (Sum.inl ())) = 0 := by linarith [hTp_eq, hTp_val, hw_inl]
      exact (mul_eq_zero.1 h1).resolve_left (by linarith [hrhi_lo])
    have hw_k : ∀ i : Fin (16 ^ 2), w (Sum.inr (Sum.inr i)) = 0 := by
      intro i; have hSi := hS_eq i
      rw [dotR_tc_split] at hSi; simp only [tcVec, tcShellVec, hw_inl, hw_z1, mul_zero, zero_add, add_zero] at hSi
      have hrew : ∀ k : Fin (16 ^ 2), (if k = i then tcRs else 0) * w (Sum.inr (Sum.inr k)) =
          if k = i then tcRs * w (Sum.inr (Sum.inr k)) else 0 := fun k => by split_ifs <;> simp
      simp_rw [hrew, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hSi
      exact (mul_eq_zero.1 hSi).resolve_left (by linarith [hrs_lo])
    apply hw0; ext c; rcases c with ⟨⟩ | (⟨⟩ | i)
    · exact hw_inl
    · exact hw_z1
    · exact hw_k i
/-- Helper: exact inner products of all Wall 9B vectors with `tcLiftedWalsh k`. -/
private lemma tc_dot_W (k : Fin 4) :
    (∀ i : Fin (16 ^ 2), dotR (tcVec (.shell (.basis i))) (tcLiftedWalsh k) = tcRs * walsh256 k i) ∧
    dotR (tcVec (.shell .bal)) (tcLiftedWalsh k) = 0 ∧
    (∀ s, dotR (tcVec (.shell (.crown s))) (tcLiftedWalsh k) = 0) ∧
    (dotR (tcVec .decoyD) (tcLiftedWalsh k) = if k = wIdx3 then tcRD else 0) ∧
    (∀ j sgn, dotR (tcVec (.guardM j sgn)) (tcLiftedWalsh k) =
      (if k = fin3To4 j then bSign sgn * tcPm j else 0) - (if k = wIdx3 then tcQm j else 0)) ∧
    (∀ j sz sgn, dotR (tcVec (.guardA j sz sgn)) (tcLiftedWalsh k) =
      if k = fin3To4 j then bSign sgn * tcPa j else 0) ∧
    (∀ a1 b1, dotR (tcVec (.hidden a1 b1)) (tcLiftedWalsh k) =
      tcAlpha * (if k = wIdx0 then bSign a1 else if k = wIdx1 then bSign b1 else
        if k = wIdx2 then bSign a1 * bSign b1 else 0)) := by
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; rw [dotR_tc_split]; simp only [tcVec, tcShellVec, tcLiftedWalsh, mul_zero, zero_add]
      have hrew : ∀ m : Fin (16 ^ 2), (if m = i then tcRs else 0) * walsh256 k m =
          if m = i then tcRs * walsh256 k m else 0 := fun m => by split_ifs <;> simp
      simp_rw [hrew, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · rw [dotR_tc_split]; simp only [tcVec, tcShellVec, tcLiftedWalsh, mul_zero, zero_add]
      rw [← Finset.mul_sum, walsh256_sum_zero, mul_zero]
    · intro s; rw [dotR_tc_split]; simp [tcVec, tcShellVec, tcLiftedWalsh]
    · rw [dotR_tc_split]; simp only [tcVec, tcLiftedWalsh, mul_zero, zero_add]
      have h1 : ∑ m : Fin (16 ^ 2), tcRD * walsh256 wIdx3 m * walsh256 k m =
          tcRD * ∑ m : Fin (16 ^ 2), walsh256 wIdx3 m * walsh256 k m := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [h1, walsh256_orthonormal]; by_cases hk : k = wIdx3 <;> simp [hk, Ne.symm]
    · intro j sgn; rw [dotR_tc_split]; simp only [tcVec, tcLiftedWalsh, mul_zero, zero_add]
      have hexp : ∀ m : Fin (16 ^ 2),
          (bSign sgn * tcPm j * walsh256 (fin3To4 j) m - tcQm j * walsh256 wIdx3 m) * walsh256 k m =
          (bSign sgn * tcPm j) * (walsh256 (fin3To4 j) m * walsh256 k m) -
          tcQm j * (walsh256 wIdx3 m * walsh256 k m) := fun _ => by ring
      simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, walsh256_orthonormal]
      have hne3 : fin3To4 j ≠ wIdx3 := by fin_cases j <;> decide
      by_cases h1 : k = fin3To4 j <;> by_cases h2 : k = wIdx3 <;> simp [h1, h2, hne3, Ne.symm]
    · intro j sz sgn; rw [dotR_tc_split]; simp only [tcVec, tcLiftedWalsh, mul_zero, zero_add]
      have hexp : ∀ m : Fin (16 ^ 2),
          bSign sgn * tcPa j * walsh256 (fin3To4 j) m * walsh256 k m =
          (bSign sgn * tcPa j) * (walsh256 (fin3To4 j) m * walsh256 k m) := fun _ => by ring
      simp_rw [hexp, ← Finset.mul_sum, walsh256_orthonormal]
      by_cases h1 : k = fin3To4 j <;> simp [h1, Ne.symm]
    · intro a1 b1; rw [dotR_tc_split]; simp only [tcVec, tcLiftedWalsh, mul_zero, zero_add]
      have hexp : ∀ m : Fin (16 ^ 2),
          tcAlpha * (bSign a1 * walsh256 wIdx0 m + bSign b1 * walsh256 wIdx1 m +
            bSign a1 * bSign b1 * walsh256 wIdx2 m) * walsh256 k m =
          (tcAlpha * bSign a1) * (walsh256 wIdx0 m * walsh256 k m) +
          (tcAlpha * bSign b1) * (walsh256 wIdx1 m * walsh256 k m) +
          (tcAlpha * bSign a1 * bSign b1) * (walsh256 wIdx2 m * walsh256 k m) := fun _ => by ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, walsh256_orthonormal]
      fin_cases k <;> simp [wIdx0, wIdx1, wIdx2]; ring
/-- Helper: exact mean-vector coordinates and rational bounds for Wall 9B. -/
private lemma tc_mean_coord :
    (50880 < tcMeanVec (Sum.inl ()) ∧ tcMeanVec (Sum.inl ()) < 50881) ∧
    (∀ j : Fin 3, dotR tcMeanVec (tcLiftedWalsh (fin3To4 j)) = 0) ∧
    (11422 < dotR tcMeanVec (tcLiftedWalsh wIdx3) ∧ dotR tcMeanVec (tcLiftedWalsh wIdx3) < 11424) := by
  have hb := tc_param_bounds
  have hchi_lo := hb.2.1.2.1; have hchi_hi := hb.2.1.2.2
  have hrD_lo := hb.2.2.2.2.1.2.1; have hrD_hi := hb.2.2.2.2.1.2.2
  have hdot_W := tc_dot_W
  set M0 : ℝ := tcMeanVec (Sum.inl ())
  set Mz2 : ℝ := dotR tcMeanVec (tcLiftedWalsh wIdx3)
  · have hM0_eq : M0 = 1271978 / 25 + 2 * tcChi := by
      dsimp [M0, tcMeanVec]; rw [tc_sum_split]
      simp only [tcCount, tcVec, tcShellVec, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      dsimp [tcCs, tcCD, tcCm, tcCa, tcG]; norm_num; ring
    have hM_lin : ∀ w : TwoCrownCoord → ℝ,
        dotR tcMeanVec w = ∑ x : TwoCrownIdx, (tcCount x : ℝ) * dotR (tcVec x) w := by
      intro w; dsimp [dotR, tcMeanVec]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    refine ⟨⟨by linarith [hM0_eq, hchi_lo], by linarith [hM0_eq, hchi_hi]⟩, ?_, ?_⟩
    · intro j; rw [hM_lin, tc_sum_split]
      have hdw := hdot_W (fin3To4 j)
      have hj3 : fin3To4 j ≠ wIdx3 := by fin_cases j <;> decide
      simp_rw [hdw.1, hdw.2.1, hdw.2.2.1, hdw.2.2.2.1, hdw.2.2.2.2.1, hdw.2.2.2.2.2.1, hdw.2.2.2.2.2.2]
      simp only [tcCount, hj3, ite_false, mul_zero, add_zero, sub_zero, Nat.cast_one, one_mul]
      have hS0 : ∑ i : Fin (16 ^ 2), tcRs * walsh256 (fin3To4 j) i = 0 := by
        rw [← Finset.mul_sum, walsh256_sum_zero, mul_zero]
      have hM0' : ∑ j' : Fin 3, ((if fin3To4 j = fin3To4 j' then bSign true * tcPm j' else 0) +
          (if fin3To4 j = fin3To4 j' then bSign false * tcPm j' else 0)) = 0 :=
        Finset.sum_eq_zero fun j' _ => by split_ifs <;> simp [bSign]
      have hA0' : ∑ j' : Fin 3, ((if fin3To4 j = fin3To4 j' then bSign true * tcPa j' else 0) +
          (if fin3To4 j = fin3To4 j' then bSign false * tcPa j' else 0) +
          (if fin3To4 j = fin3To4 j' then bSign true * tcPa j' else 0) +
          (if fin3To4 j = fin3To4 j' then bSign false * tcPa j' else 0)) = 0 :=
        Finset.sum_eq_zero fun j' _ => by split_ifs <;> simp [bSign]
      rw [hS0, hM0', hA0']; fin_cases j <;> simp [fin3To4, bSign]
    · have hMz_eq : Mz2 = 16000 * tcRD - 2 * (tcQm 0 + tcQm 1 + tcQm 2) := by
        dsimp [Mz2]; rw [hM_lin, tc_sum_split]
        have hdw := hdot_W wIdx3
        simp_rw [hdw.1, hdw.2.1, hdw.2.2.1, hdw.2.2.2.1, hdw.2.2.2.2.1, hdw.2.2.2.2.2.1, hdw.2.2.2.2.2.2]
        have hS0 : ∑ i : Fin (16 ^ 2), (tcCount (.shell (.basis i)) : ℝ) * (tcRs * walsh256 wIdx3 i) = 0 := by
          simp only [tcCount, Nat.cast_one, one_mul, ← Finset.mul_sum, walsh256_sum_zero, mul_zero]
        have hne : ∀ j : Fin 3, wIdx3 ≠ fin3To4 j := fun j => by fin_cases j <;> decide
        rw [hS0]; simp only [tcCount, hne, ite_true, ite_false, mul_zero, zero_add, add_zero, zero_sub,
          Nat.cast_one, one_mul, Fin.sum_univ_three]
        have h0 : wIdx3 ≠ wIdx0 := by decide
        have h1 : wIdx3 ≠ wIdx1 := by decide
        have h2 : wIdx3 ≠ wIdx2 := by decide
        simp only [h0, h1, h2, ite_false, mul_zero, add_zero]; norm_num; ring
      constructor <;>
        linarith [hMz_eq, hrD_lo, hrD_hi, hb.2.2.2.2.2.1.2.1, hb.2.2.2.2.2.1.2.2,
          hb.2.2.2.2.2.2.1.2.1, hb.2.2.2.2.2.2.1.2.2, hb.2.2.2.2.2.2.2.1.2.1, hb.2.2.2.2.2.2.2.1.2.2]
/-- Helper: universal upper bound on `⟨G_{a,b}, ±S_base[i]⟩`. -/
private lemma tc_G_basis_ub (i : Fin (16 ^ 2)) (sLam : ℝ) (a1 b1 : Bool)
    (hsLam : sLam = 1 ∨ sLam = -1) :
    dotR (tcVec (.hidden a1 b1)) (sLam • tcShellVec (.basis i)) ≤
      sLam * tcG * tcCs + (3 / 16 : ℝ) * tcRs * tcAlpha := by
  have hb := tc_param_bounds
  have hrs_lo := hb.1.2.1; have hal_lo := hb.2.2.2.1.2.2.1
  · rw [dotR_smul_right, dotR_tc_split]; simp only [tcVec, tcShellVec, mul_zero, add_zero]
    have hrew : ∀ k : Fin (16 ^ 2),
        tcAlpha * (bSign a1 * walsh256 wIdx0 k + bSign b1 * walsh256 wIdx1 k +
          bSign a1 * bSign b1 * walsh256 wIdx2 k) * (if k = i then tcRs else 0) =
        if k = i then tcRs * tcAlpha * (bSign a1 * walsh256 wIdx0 k + bSign b1 * walsh256 wIdx1 k +
          bSign a1 * bSign b1 * walsh256 wIdx2 k) else 0 := fun k => by split_ifs <;> ring
    simp_rw [hrew, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hw0 := abs_le.1 (le_of_eq (walsh256_abs_eq wIdx0 i))
    have hw1 := abs_le.1 (le_of_eq (walsh256_abs_eq wIdx1 i))
    have hw2 := abs_le.1 (le_of_eq (walsh256_abs_eq wIdx2 i))
    have hcomb : |bSign a1 * walsh256 wIdx0 i + bSign b1 * walsh256 wIdx1 i +
        bSign a1 * bSign b1 * walsh256 wIdx2 i| ≤ 3 / 16 := by
      rw [abs_le]; cases a1 <;> cases b1 <;>
        simp only [bSign, ite_true, Bool.false_eq_true, ite_false] <;>
        constructor <;> linarith only [hw0.1, hw0.2, hw1.1, hw1.2, hw2.1, hw2.2]
    have hcomb' := abs_le.1 hcomb
    have hpos : 0 ≤ tcRs * tcAlpha := by nlinarith only [hrs_lo, hal_lo]
    rcases hsLam with rfl | rfl <;> nlinarith only [hcomb'.1, hcomb'.2, hpos]
/-- Helper: 3-inequality continuum mean-tilt barrier for `±tcLiftedWalsh (fin3To4 j)`. -/
private lemma tc_mean_tilt_H (j : Fin 3) (sgn : Bool) (t : ℝ) :
    let w := bSign sgn • tcLiftedWalsh (fin3To4 j) + t • tcMeanVec
    ∃ b : TwoCrownIdx, tcIsSafe b = true ∧
      ∀ a1 b1 : Bool, dotR (tcVec (.hidden a1 b1)) w < dotR (tcVec b) w := by
  have hb := tc_param_bounds
  have hal_lo := hb.2.2.2.1.2.2.1; have hal_hi := hb.2.2.2.1.2.2.2
  have hrD_lo := hb.2.2.2.2.1.2.1; have hrD_hi := hb.2.2.2.2.1.2.2
  have hdot_W := tc_dot_W
  have hM_coord := tc_mean_coord
  set M0 : ℝ := tcMeanVec (Sum.inl ())
  set Mz2 : ℝ := dotR tcMeanVec (tcLiftedWalsh wIdx3)
  intro w
  · have hdw := hdot_W (fin3To4 j)
    have hj3 : fin3To4 j ≠ wIdx3 := by fin_cases j <;> decide
    have hM_dot_w : ∀ k : Fin 4,
        ∑ i : Fin (16 ^ 2), walsh256 k i * tcMeanVec (Sum.inr (Sum.inr i)) = dotR tcMeanVec (tcLiftedWalsh k) := by
      intro k; rw [dotR_tc_split]; simp only [tcLiftedWalsh, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun _ _ => by ring
    set aM : ℝ := tcCm * M0 - tcQm j * Mz2
    set bM : ℝ := tcG * M0
    set dM : ℝ := tcCD * M0 + tcRD * Mz2
    have hM_A : dotR (tcVec (.guardM j sgn)) tcMeanVec = aM := by
      rw [dotR_tc_split]; simp only [tcVec, zero_mul, add_zero]
      have hexp : ∀ i : Fin (16 ^ 2),
          (bSign sgn * tcPm j * walsh256 (fin3To4 j) i - tcQm j * walsh256 wIdx3 i) *
            tcMeanVec (Sum.inr (Sum.inr i)) =
          (bSign sgn * tcPm j) * (walsh256 (fin3To4 j) i * tcMeanVec (Sum.inr (Sum.inr i))) -
          tcQm j * (walsh256 wIdx3 i * tcMeanVec (Sum.inr (Sum.inr i))) := fun _ => by ring
      simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, hM_dot_w, hM_coord.2.1 j]
      dsimp [aM, M0, Mz2]; ring
    have hM_D : dotR (tcVec .decoyD) tcMeanVec = dM := by
      rw [dotR_tc_split]; simp only [tcVec, zero_mul, add_zero]
      have h1 : ∑ i : Fin (16 ^ 2), tcRD * walsh256 wIdx3 i * tcMeanVec (Sum.inr (Sum.inr i)) =
          tcRD * ∑ i : Fin (16 ^ 2), walsh256 wIdx3 i * tcMeanVec (Sum.inr (Sum.inr i)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [h1, hM_dot_w]
    have hM_G : ∀ a1 b1 : Bool, dotR (tcVec (.hidden a1 b1)) tcMeanVec = bM := by
      intro a1 b1; rw [dotR_tc_split]; simp only [tcVec, zero_mul, add_zero]
      have hexp : ∀ i : Fin (16 ^ 2),
          tcAlpha * (bSign a1 * walsh256 wIdx0 i + bSign b1 * walsh256 wIdx1 i +
            bSign a1 * bSign b1 * walsh256 wIdx2 i) * tcMeanVec (Sum.inr (Sum.inr i)) =
          (tcAlpha * bSign a1) * (walsh256 wIdx0 i * tcMeanVec (Sum.inr (Sum.inr i))) +
          (tcAlpha * bSign b1) * (walsh256 wIdx1 i * tcMeanVec (Sum.inr (Sum.inr i))) +
          (tcAlpha * bSign a1 * bSign b1) * (walsh256 wIdx2 i * tcMeanVec (Sum.inr (Sum.inr i))) := fun _ => by ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hM_dot_w]
      have h0 : dotR tcMeanVec (tcLiftedWalsh wIdx0) = 0 := hM_coord.2.1 0
      have h1 : dotR tcMeanVec (tcLiftedWalsh wIdx1) = 0 := hM_coord.2.1 1
      have h2 : dotR tcMeanVec (tcLiftedWalsh wIdx2) = 0 := hM_coord.2.1 2
      rw [h0, h1, h2]; dsimp [bM, M0]; ring
    have h3ineq : aM < bM ∧ bM < dM ∧ tcAlpha * (dM - aM) < tcPm j * (dM - bM) := by
      have hM0_lo := hM_coord.1.1; have hM0_hi := hM_coord.1.2
      have hMz_lo := hM_coord.2.2.1; have hMz_hi := hM_coord.2.2.2
      have hbM_lo : (495 / 1000 : ℝ) * 50880 < bM := by dsimp [bM, tcG]; linarith
      have hbM_hi : bM < (495 / 1000 : ℝ) * 50881 := by dsimp [bM, tcG]; linarith
      have hdM_lo : (7 / 10 : ℝ) * 50880 + (7141 / 10000) * 11422 < dM := by
        dsimp [dM, tcCD]; nlinarith only [hM0_lo, hrD_lo, hMz_lo]
      have hdM_hi : dM < (7 / 10 : ℝ) * 50881 + (7142 / 10000) * 11424 := by
        dsimp [dM, tcCD]; nlinarith only [hM0_hi, hrD_lo, hrD_hi, hMz_lo, hMz_hi]
      have hqm_lo : 5504 / 10000 < tcQm j := by
        fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one]
        · linarith [hb.2.2.2.2.2.1.2.1]
        · linarith [hb.2.2.2.2.2.2.1.2.1]
        · change 5504 / 10000 < tcQm 2; linarith [hb.2.2.2.2.2.2.2.1.2.1]
      have hqm_hi : tcQm j < 5705 / 10000 := by
        fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one]
        · linarith [hb.2.2.2.2.2.1.2.2]
        · linarith [hb.2.2.2.2.2.2.1.2.2]
        · change tcQm 2 < 5705 / 10000; linarith [hb.2.2.2.2.2.2.2.1.2.2]
      have hpm_ge : 55 / 100 ≤ tcPm j := by fin_cases j <;> dsimp [tcPm] <;> norm_num
      have haM_lo : (61 / 100 : ℝ) * 50880 - (5705 / 10000) * 11424 < aM := by
        dsimp [aM, tcCm]; nlinarith only [hM0_lo, hqm_lo, hqm_hi, hMz_lo, hMz_hi]
      have haM_hi : aM < (61 / 100 : ℝ) * 50881 - (5504 / 10000) * 11422 := by
        dsimp [aM, tcCm]; nlinarith only [hM0_hi, hqm_lo, hMz_lo]
      have hDA_pos : 0 < dM - aM := by linarith only [hdM_lo, haM_hi]
      have hDA_hi : dM - aM < ((7 / 10 : ℝ) * 50881 + (7142 / 10000) * 11424) -
          ((61 / 100 : ℝ) * 50880 - (5705 / 10000) * 11424) := by linarith only [hdM_hi, haM_lo]
      have hDB_lo : ((7 / 10 : ℝ) * 50880 + (7141 / 10000) * 11422) - (495 / 1000 : ℝ) * 50881 < dM - bM := by
        linarith only [hdM_lo, hbM_hi]
      refine ⟨by linarith only [haM_hi, hbM_lo], by linarith only [hbM_hi, hdM_lo], ?_⟩
      have hL : tcAlpha * (dM - aM) < (5017 / 10000 : ℝ) *
          (((7 / 10 : ℝ) * 50881 + (7142 / 10000) * 11424) -
            ((61 / 100 : ℝ) * 50880 - (5705 / 10000) * 11424)) :=
        mul_lt_mul hal_hi hDA_hi.le hDA_pos (by norm_num)
      have hDB_pos : 0 < ((7 / 10 : ℝ) * 50880 + (7141 / 10000) * 11422) - (495 / 1000 : ℝ) * 50881 := by
        norm_num
      have hR : (55 / 100 : ℝ) *
          (((7 / 10 : ℝ) * 50880 + (7141 / 10000) * 11422) - (495 / 1000 : ℝ) * 50881) <
          tcPm j * (dM - bM) := by
        nlinarith only [hpm_ge, hDB_lo, hDB_pos]
      linarith only [hL, hR]
    have hA_w : dotR (tcVec (.guardM j sgn)) w = tcPm j + t * aM := by
      dsimp [w]; rw [dotR_add_right, dotR_smul_right, dotR_smul_right, hdw.2.2.2.2.1, hM_A]
      simp only [ite_true, hj3, ite_false, sub_zero]
      rw [← mul_assoc, ← sq, bSign_sq, one_mul]
    have hD_w : dotR (tcVec .decoyD) w = t * dM := by
      dsimp [w]; rw [dotR_add_right, dotR_smul_right, dotR_smul_right, hdw.2.2.2.1, hM_D]
      simp only [hj3, ite_false, mul_zero, zero_add]
    have hG_le : ∀ a1 b1 : Bool, dotR (tcVec (.hidden a1 b1)) w ≤ tcAlpha + t * bM := by
      intro a1 b1; dsimp [w]; rw [dotR_add_right, dotR_smul_right, dotR_smul_right, hdw.2.2.2.2.2.2, hM_G]
      have hcoeff : bSign sgn * (if fin3To4 j = wIdx0 then bSign a1
          else if fin3To4 j = wIdx1 then bSign b1
          else if fin3To4 j = wIdx2 then bSign a1 * bSign b1 else 0) ≤ 1 := by
        fin_cases j <;> cases sgn <;> cases a1 <;> cases b1 <;>
          simp [fin3To4, wIdx0, wIdx1, wIdx2, bSign]
      have h1 : bSign sgn * (tcAlpha * (if fin3To4 j = wIdx0 then bSign a1
          else if fin3To4 j = wIdx1 then bSign b1
          else if fin3To4 j = wIdx2 then bSign a1 * bSign b1 else 0)) ≤ tcAlpha := by
        rw [show bSign sgn * (tcAlpha * (if fin3To4 j = wIdx0 then bSign a1
            else if fin3To4 j = wIdx1 then bSign b1
            else if fin3To4 j = wIdx2 then bSign a1 * bSign b1 else 0)) =
          tcAlpha * (bSign sgn * (if fin3To4 j = wIdx0 then bSign a1
            else if fin3To4 j = wIdx1 then bSign b1
            else if fin3To4 j = wIdx2 then bSign a1 * bSign b1 else 0)) by ring]
        nlinarith only [hal_lo, hcoeff]
      linarith only [h1]
    have hden : 0 < dM - aM := by linarith [h3ineq.1, h3ineq.2.1]
    set θ1 := (dM - bM) / (dM - aM)
    set θ2 := (bM - aM) / (dM - aM)
    have hth1 : 0 < θ1 := div_pos (by linarith [h3ineq.2.1]) hden
    have hth2 : 0 < θ2 := div_pos (by linarith [h3ineq.1]) hden
    have hsum1 : θ1 + θ2 = 1 := by dsimp [θ1, θ2]; field_simp [hden.ne']; ring
    set X := tcPm j + t * aM
    set Y := t * dM
    have hcomb : tcAlpha + t * bM < θ1 * X + θ2 * Y := by
      have hid : θ1 * X + θ2 * Y - (tcAlpha + t * bM) =
          (tcPm j * (dM - bM) - tcAlpha * (dM - aM)) / (dM - aM) := by
        dsimp [θ1, θ2, X, Y]; field_simp [hden.ne']; ring
      have hpos : 0 < (tcPm j * (dM - bM) - tcAlpha * (dM - aM)) / (dM - aM) :=
        div_pos (by linarith [h3ineq.2.2]) hden
      linarith
    by_cases hAD : Y ≤ X
    · refine ⟨.guardM j sgn, rfl, fun a1 b1 => ?_⟩
      have hdiff : X - (θ1 * X + θ2 * Y) = θ2 * (X - Y) := by linear_combination -X * hsum1
      have hle : θ1 * X + θ2 * Y ≤ X := by linarith [mul_nonneg hth2.le (sub_nonneg.mpr hAD)]
      rw [hA_w]; exact lt_of_le_of_lt (hG_le a1 b1) (lt_of_lt_of_le hcomb hle)
    · refine ⟨.decoyD, rfl, fun a1 b1 => ?_⟩
      have hAD' : X ≤ Y := le_of_not_ge hAD
      have hdiff : Y - (θ1 * X + θ2 * Y) = θ1 * (Y - X) := by linear_combination -Y * hsum1
      have hle : θ1 * X + θ2 * Y ≤ Y := by linarith [mul_nonneg hth1.le (sub_nonneg.mpr hAD')]
      rw [hD_w]; exact lt_of_le_of_lt (hG_le a1 b1) (lt_of_lt_of_le hcomb hle)
/-- Helper: 1-step contact-tilt barrier for `±tcLiftedWalsh (fin3To4 j)` (`λ ∈ {-1, 0, 1}`). -/
private lemma tc_contact_H (j : Fin 3) (sgn : Bool) (s : TwoCrownShellIdx) (cLam : ℝ)
    (hcLam : cLam = -1 ∨ cLam = 0 ∨ cLam = 1) :
    let w := bSign sgn • tcLiftedWalsh (fin3To4 j) + cLam • tcShellVec s
    ∃ b : TwoCrownIdx, tcIsSafe b = true ∧
      ∀ a1 b1 : Bool, dotR (tcVec (.hidden a1 b1)) w < dotR (tcVec b) w := by
  have hb := tc_param_bounds
  have hrs_lo := hb.1.2.1; have hrs_hi := hb.1.2.2
  have hchi_lo := hb.2.1.2.1; have hchi_hi := hb.2.1.2.2
  have hrhi_lo := hb.2.2.1.2.1
  have hal_lo := hb.2.2.2.1.2.2.1; have hal_hi := hb.2.2.2.1.2.2.2
  have hdot_W := tc_dot_W
  have hG_basis_ub := tc_G_basis_ub
  have hinterp := tc_mean_tilt_H
  intro w
  · rcases hcLam with rfl | rfl | rfl
    · -- `cLam = -1`: `w = bSign sgn • h_j - tcShellVec s`
      have hdw := hdot_W (fin3To4 j)
      have hpa_ge : 64 / 100 ≤ tcPa j := by fin_cases j <;> dsimp [tcPa] <;> norm_num
      have hpa_le : tcPa j ≤ 65 / 100 := by fin_cases j <;> dsimp [tcPa] <;> norm_num
      have hqa_ge : 2431 / 10000 < tcQa j := by
        fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one]
        · linarith [hb.2.2.2.2.2.2.2.2.1.2.1]
        · linarith [hb.2.2.2.2.2.2.2.2.2.1.2.1]
        · change 2431 / 10000 < tcQa 2; linarith [hb.2.2.2.2.2.2.2.2.2.2.2.1]
      have hG_h_le : ∀ a1 b1 : Bool, dotR (tcVec (.hidden a1 b1)) (bSign sgn • tcLiftedWalsh (fin3To4 j)) ≤ tcAlpha := by
        intro a1 b1; rw [dotR_smul_right, hdw.2.2.2.2.2.2]
        have hcoeff : bSign sgn * (if fin3To4 j = wIdx0 then bSign a1
            else if fin3To4 j = wIdx1 then bSign b1
            else if fin3To4 j = wIdx2 then bSign a1 * bSign b1 else 0) ≤ 1 := by
          fin_cases j <;> cases sgn <;> cases a1 <;> cases b1 <;>
            simp [fin3To4, wIdx0, wIdx1, wIdx2, bSign]
        rw [show bSign sgn * (tcAlpha * (if fin3To4 j = wIdx0 then bSign a1
            else if fin3To4 j = wIdx1 then bSign b1
            else if fin3To4 j = wIdx2 then bSign a1 * bSign b1 else 0)) =
          tcAlpha * (bSign sgn * (if fin3To4 j = wIdx0 then bSign a1
            else if fin3To4 j = wIdx1 then bSign b1
            else if fin3To4 j = wIdx2 then bSign a1 * bSign b1 else 0)) by ring]
        nlinarith only [hal_lo, hcoeff]
      cases s with
      | crown sc =>
          -- Witness: `guardA j (!sc) sgn` gives `tcPa j - tcCa * tcChi + tcQa j * tcRhi` vs `tcAlpha - tcG * tcChi`!
          refine ⟨.guardA j (!sc) sgn, rfl, fun a1 b1 => ?_⟩
          have hA_val : dotR (tcVec (.guardA j (!sc) sgn)) w = tcPa j - tcCa * tcChi + tcQa j * tcRhi := by
            dsimp [w]; rw [dotR_add_right, dotR_smul_right, dotR_smul_right, hdw.2.2.2.2.2.1]
            simp only [ite_true]
            rw [← mul_assoc, ← sq, bSign_sq, one_mul, dotR_tc_split]
            simp only [tcVec, tcShellVec, mul_zero, Finset.sum_const_zero, add_zero]
            cases sc <;> simp [bSign] <;> ring
          have hG_s : dotR (tcVec (.hidden a1 b1)) ((-1 : ℝ) • tcShellVec (.crown sc)) = -tcG * tcChi := by
            rw [dotR_smul_right, dotR_tc_split]; simp [tcVec, tcShellVec]
          have hG_le : dotR (tcVec (.hidden a1 b1)) w ≤ tcAlpha - tcG * tcChi := by
            dsimp [w]; rw [dotR_add_right, hG_s]; linarith [hG_h_le a1 b1]
          rw [hA_val]; dsimp [tcCa, tcG] at *
          nlinarith only [hG_le, hpa_ge, hqa_ge, hrhi_lo, hchi_lo, hchi_hi, hal_hi]
      | bal =>
          -- Witness: `guardA j true sgn` gives `tcPa j - tcCa * tcCs` vs `tcAlpha - tcG * tcCs`!
          refine ⟨.guardA j true sgn, rfl, fun a1 b1 => ?_⟩
          have hA_val : dotR (tcVec (.guardA j true sgn)) w = tcPa j - tcCa * tcCs := by
            dsimp [w]; rw [dotR_add_right, dotR_smul_right, dotR_smul_right, hdw.2.2.2.2.2.1]
            simp only [ite_true]
            rw [← mul_assoc, ← sq, bSign_sq, one_mul, dotR_tc_split]
            simp only [tcVec, tcShellVec, mul_zero, add_zero]
            have hsum : ∑ k : Fin (16 ^ 2), bSign sgn * tcPa j * walsh256 (fin3To4 j) k * (-tcRs / 16) = 0 := by
              have hexp : ∀ k : Fin (16 ^ 2),
                  bSign sgn * tcPa j * walsh256 (fin3To4 j) k * (-tcRs / 16) =
                  (bSign sgn * tcPa j * (-tcRs / 16)) * walsh256 (fin3To4 j) k := fun _ => by ring
              simp_rw [hexp, ← Finset.mul_sum, walsh256_sum_zero, mul_zero]
            rw [hsum]; ring
          have hG_s : dotR (tcVec (.hidden a1 b1)) ((-1 : ℝ) • tcShellVec .bal) = -tcG * tcCs := by
            rw [dotR_smul_right, dotR_tc_split]; simp only [tcVec, tcShellVec, mul_zero, add_zero]
            have hsum : ∑ k : Fin (16 ^ 2), tcAlpha * (bSign a1 * walsh256 wIdx0 k + bSign b1 * walsh256 wIdx1 k +
                bSign a1 * bSign b1 * walsh256 wIdx2 k) * (-tcRs / 16) = 0 := by
              have hexp : ∀ k : Fin (16 ^ 2),
                  tcAlpha * (bSign a1 * walsh256 wIdx0 k + bSign b1 * walsh256 wIdx1 k +
                    bSign a1 * bSign b1 * walsh256 wIdx2 k) * (-tcRs / 16) =
                  (tcAlpha * (-tcRs / 16)) * (bSign a1 * walsh256 wIdx0 k + bSign b1 * walsh256 wIdx1 k +
                    bSign a1 * bSign b1 * walsh256 wIdx2 k) := fun _ => by ring
              simp_rw [hexp, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
                walsh256_sum_zero, mul_zero, add_zero]; ring
            rw [hsum]; ring
          have hG_le : dotR (tcVec (.hidden a1 b1)) w ≤ tcAlpha - tcG * tcCs := by
            dsimp [w]; rw [dotR_add_right, hG_s]; linarith [hG_h_le a1 b1]
          rw [hA_val]; dsimp [tcCa, tcG, tcCs] at *
          linarith only [hG_le, hpa_ge, hal_hi]
      | basis i =>
          -- Witness: `guardA j true sgn` beats `G` cleanly (tracking matched sign of `h_j[i]`)!
          refine ⟨.guardA j true sgn, rfl, fun a1 b1 => ?_⟩
          have hA_val : dotR (tcVec (.guardA j true sgn)) w =
              tcPa j - tcCa * tcCs - bSign sgn * tcPa j * tcRs * walsh256 (fin3To4 j) i := by
            dsimp [w]; rw [dotR_add_right, dotR_smul_right, dotR_smul_right, hdw.2.2.2.2.2.1]
            simp only [ite_true]
            rw [← mul_assoc, ← sq, bSign_sq, one_mul, dotR_tc_split]
            simp only [tcVec, tcShellVec, mul_zero, add_zero]
            have hrew : ∀ k : Fin (16 ^ 2),
                bSign sgn * tcPa j * walsh256 (fin3To4 j) k * (if k = i then tcRs else 0) =
                if k = i then bSign sgn * tcPa j * tcRs * walsh256 (fin3To4 j) k else 0 := fun k => by split_ifs <;> ring
            simp_rw [hrew, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
          -- Evaluate `dotR (tcVec (.hidden a1 b1)) w`:
          have hG_val : dotR (tcVec (.hidden a1 b1)) w =
              bSign sgn * tcAlpha * (if fin3To4 j = wIdx0 then bSign a1
                else if fin3To4 j = wIdx1 then bSign b1
                else if fin3To4 j = wIdx2 then bSign a1 * bSign b1 else 0) -
              tcG * tcCs - tcRs * tcAlpha * (bSign a1 * walsh256 wIdx0 i + bSign b1 * walsh256 wIdx1 i +
                bSign a1 * bSign b1 * walsh256 wIdx2 i) := by
            dsimp [w]; rw [dotR_add_right, dotR_smul_right, dotR_smul_right, hdw.2.2.2.2.2.2, dotR_tc_split]
            simp only [tcVec, tcShellVec, mul_zero, add_zero]
            have hrew : ∀ k : Fin (16 ^ 2),
                tcAlpha * (bSign a1 * walsh256 wIdx0 k + bSign b1 * walsh256 wIdx1 k +
                  bSign a1 * bSign b1 * walsh256 wIdx2 k) * (if k = i then tcRs else 0) =
                if k = i then tcRs * tcAlpha * (bSign a1 * walsh256 wIdx0 k + bSign b1 * walsh256 wIdx1 k +
                  bSign a1 * bSign b1 * walsh256 wIdx2 k) else 0 := fun k => by split_ifs <;> ring
            simp_rw [hrew, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
            simp only [wIdx0_eq_zero, wIdx1_eq_one]; ring
          rw [hA_val, hG_val]
          have hw0 := abs_le.1 (le_of_eq (walsh256_abs_eq wIdx0 i))
          have hw1 := abs_le.1 (le_of_eq (walsh256_abs_eq wIdx1 i))
          have hw2 := abs_le.1 (le_of_eq (walsh256_abs_eq wIdx2 i))
          -- Compare `G` vs `A` using `|w_k(i)| = 1/16`:
          -- Notice when the `j`-th sign of `G` equals `sgn`, BOTH `A` and `G` carry `-bSign sgn * walsh(j, i) * tcRs`!
          -- And when the `j`-th sign of `G` equals `-sgn`, `G` has `-tcAlpha` (losing by > 1.0!).
          set sj : ℝ := if fin3To4 j = wIdx0 then bSign a1
            else if fin3To4 j = wIdx1 then bSign b1
            else if fin3To4 j = wIdx2 then bSign a1 * bSign b1 else 0
          have hrem : |bSign a1 * walsh256 wIdx0 i + bSign b1 * walsh256 wIdx1 i +
              bSign a1 * bSign b1 * walsh256 wIdx2 i - sj * walsh256 (fin3To4 j) i| ≤ 2 / 16 := by
            rw [wIdx0_eq_zero] at hw0; rw [wIdx1_eq_one] at hw1; rw [wIdx2_eq_two] at hw2
            rw [abs_le]; fin_cases j <;> cases a1 <;> cases b1 <;>
              (simp [sj, fin3To4, bSign, wIdx2_eq_two];
               constructor <;> linarith only [hw0.1, hw0.2, hw1.1, hw1.2, hw2.1, hw2.2])
          have hrem' := abs_le.1 hrem
          have hG_split : -(tcRs * tcAlpha * (bSign a1 * walsh256 wIdx0 i + bSign b1 * walsh256 wIdx1 i +
              bSign a1 * bSign b1 * walsh256 wIdx2 i)) ≤
              -(tcRs * tcAlpha * (sj * walsh256 (fin3To4 j) i)) + (2 / 16 : ℝ) * (tcRs * tcAlpha) := by
            have hpos : 0 ≤ tcRs * tcAlpha := by nlinarith only [hrs_lo, hal_lo]
            nlinarith only [hrem'.1, hpos]
          have hwj := abs_le.1 (le_of_eq (walsh256_abs_eq (fin3To4 j) i))
          have hsj_cases : bSign sgn * sj = 1 ∨ bSign sgn * sj = -1 := by
            fin_cases j <;> cases sgn <;> cases a1 <;> cases b1 <;>
              simp [sj, fin3To4, wIdx0, wIdx1, wIdx2, bSign]
          rcases hsj_cases with hmatch | hmismatch
          · have hsj_eq : sj = bSign sgn := by
              have := congrArg (bSign sgn * ·) hmatch
              rw [← mul_assoc, ← sq, bSign_sq, one_mul, mul_one] at this; exact this
            have hdiff_w : -(tcRs * tcAlpha * (bSign sgn * walsh256 (fin3To4 j) i)) -
                (-(bSign sgn * tcPa j * tcRs * walsh256 (fin3To4 j) i)) =
                (tcPa j - tcAlpha) * tcRs * (bSign sgn * walsh256 (fin3To4 j) i) := by ring
            have hbw : |bSign sgn * walsh256 (fin3To4 j) i| ≤ 1 / 16 := by
              rw [abs_mul, bSign_abs, one_mul, walsh256_abs_eq]
            have hbw' := abs_le.1 hbw
            have hprod_le : (tcPa j - tcAlpha) * tcRs * (bSign sgn * walsh256 (fin3To4 j) i) ≤
                (tcPa j - tcAlpha) * tcRs * (1 / 16) := by
              have hpos : 0 ≤ (tcPa j - tcAlpha) * tcRs := by nlinarith only [hpa_ge, hal_hi, hrs_lo]
              nlinarith only [hbw'.2, hpos]
            have h1 : bSign sgn * tcAlpha * sj = tcAlpha := by
              rw [show bSign sgn * tcAlpha * sj = tcAlpha * (bSign sgn * sj) by ring, hmatch, mul_one]
            rw [h1]; rw [hsj_eq] at hG_split
            have hca_eq : tcCa = 72 / 100 := rfl
            have hg_eq : tcG = 495 / 1000 := rfl
            have hcs_eq : tcCs = 13 / 50 := rfl
            nlinarith only [hG_split, hdiff_w, hprod_le, hpa_ge, hpa_le, hal_lo, hal_hi, hrs_lo, hrs_hi,
              hca_eq, hg_eq, hcs_eq]
          · have h1 : bSign sgn * tcAlpha * sj = -tcAlpha := by
              rw [show bSign sgn * tcAlpha * sj = tcAlpha * (bSign sgn * sj) by ring, hmismatch]; ring
            have hbw1 : -(tcRs * tcAlpha * (sj * walsh256 (fin3To4 j) i)) ≤ (1 / 16 : ℝ) * (tcRs * tcAlpha) := by
              have hsj_abs : |sj| = 1 := by
                have := congrArg abs hmismatch; rw [abs_mul, bSign_abs, one_mul] at this
                simpa using this
              have hle : |sj * walsh256 (fin3To4 j) i| = 1 / 16 := by
                rw [abs_mul, hsj_abs, one_mul, walsh256_abs_eq]
              have hle' := abs_le.1 (le_of_eq hle)
              have hpos : 0 ≤ tcRs * tcAlpha := by nlinarith only [hrs_lo, hal_lo]
              nlinarith only [hle'.1, hpos]
            have hbw2 : -(1 / 16 : ℝ) * (tcPa j * tcRs) ≤ -(bSign sgn * tcPa j * tcRs * walsh256 (fin3To4 j) i) := by
              have hle : |bSign sgn * walsh256 (fin3To4 j) i| = 1 / 16 := by
                rw [abs_mul, bSign_abs, one_mul, walsh256_abs_eq]
              have hle' := abs_le.1 (le_of_eq hle)
              have hpos : 0 ≤ tcPa j * tcRs := by nlinarith only [hpa_ge, hrs_lo]
              nlinarith only [hle'.2, hpos]
            rw [h1]
            have hca_eq : tcCa = 72 / 100 := rfl
            have hg_eq : tcG = 495 / 1000 := rfl
            have hcs_eq : tcCs = 13 / 50 := rfl
            nlinarith only [hG_split, hbw1, hbw2, hpa_ge, hpa_le, hal_lo, hal_hi, hrs_lo, hrs_hi,
              hca_eq, hg_eq, hcs_eq]
    · -- `cLam = 0`: reuse `hinterp` at `t = 0`!
      have h0 := hinterp j sgn 0
      simpa [w] using h0
    · -- `cLam = +1`: `w = bSign sgn • h_j + tcShellVec s`
      have hdw := hdot_W (fin3To4 j)
      have hpa_ge : 64 / 100 ≤ tcPa j := by fin_cases j <;> dsimp [tcPa] <;> norm_num
      have hqa_ge : 2431 / 10000 < tcQa j := by
        fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one]
        · linarith [hb.2.2.2.2.2.2.2.2.1.2.1]
        · linarith [hb.2.2.2.2.2.2.2.2.2.1.2.1]
        · change 2431 / 10000 < tcQa 2; linarith [hb.2.2.2.2.2.2.2.2.2.2.2.1]
      have hG_h_le : ∀ a1 b1 : Bool, dotR (tcVec (.hidden a1 b1)) (bSign sgn • tcLiftedWalsh (fin3To4 j)) ≤ tcAlpha := by
        intro a1 b1; rw [dotR_smul_right, hdw.2.2.2.2.2.2]
        have hcoeff : bSign sgn * (if fin3To4 j = wIdx0 then bSign a1
            else if fin3To4 j = wIdx1 then bSign b1
            else if fin3To4 j = wIdx2 then bSign a1 * bSign b1 else 0) ≤ 1 := by
          fin_cases j <;> cases sgn <;> cases a1 <;> cases b1 <;>
            simp [fin3To4, wIdx0, wIdx1, wIdx2, bSign]
        rw [show bSign sgn * (tcAlpha * (if fin3To4 j = wIdx0 then bSign a1
            else if fin3To4 j = wIdx1 then bSign b1
            else if fin3To4 j = wIdx2 then bSign a1 * bSign b1 else 0)) =
          tcAlpha * (bSign sgn * (if fin3To4 j = wIdx0 then bSign a1
            else if fin3To4 j = wIdx1 then bSign b1
            else if fin3To4 j = wIdx2 then bSign a1 * bSign b1 else 0)) by ring]
        nlinarith only [hal_lo, hcoeff]
      cases s with
      | crown sc =>
          refine ⟨.guardA j sc sgn, rfl, fun a1 b1 => ?_⟩
          have hA_val : dotR (tcVec (.guardA j sc sgn)) w = tcPa j + tcCa * tcChi + tcQa j * tcRhi := by
            dsimp [w]; rw [dotR_add_right, dotR_smul_right, dotR_smul_right, hdw.2.2.2.2.2.1]
            simp only [ite_true, one_mul]
            rw [← mul_assoc, ← sq, bSign_sq, one_mul, dotR_tc_split]
            simp only [tcVec, tcShellVec, mul_zero, Finset.sum_const_zero, add_zero]
            cases sc <;> simp [bSign] <;> ring
          have hG_s : dotR (tcVec (.hidden a1 b1)) ((1 : ℝ) • tcShellVec (.crown sc)) = tcG * tcChi := by
            rw [dotR_smul_right, dotR_tc_split]; simp [tcVec, tcShellVec]
          have hG_le : dotR (tcVec (.hidden a1 b1)) w ≤ tcAlpha + tcG * tcChi := by
            dsimp [w]; rw [dotR_add_right, hG_s]; linarith [hG_h_le a1 b1]
          rw [hA_val]; dsimp [tcCa, tcG] at *
          nlinarith only [hG_le, hpa_ge, hqa_ge, hrhi_lo, hchi_lo, hal_hi]
      | bal =>
          refine ⟨.guardA j true sgn, rfl, fun a1 b1 => ?_⟩
          have hA_val : dotR (tcVec (.guardA j true sgn)) w = tcPa j + tcCa * tcCs := by
            dsimp [w]; rw [dotR_add_right, dotR_smul_right, dotR_smul_right, hdw.2.2.2.2.2.1]
            simp only [ite_true, one_mul]
            rw [← mul_assoc, ← sq, bSign_sq, one_mul, dotR_tc_split]
            simp only [tcVec, tcShellVec, mul_zero, add_zero]
            have hsum : ∑ k : Fin (16 ^ 2), bSign sgn * tcPa j * walsh256 (fin3To4 j) k * (-tcRs / 16) = 0 := by
              have hexp : ∀ k : Fin (16 ^ 2),
                  bSign sgn * tcPa j * walsh256 (fin3To4 j) k * (-tcRs / 16) =
                  (bSign sgn * tcPa j * (-tcRs / 16)) * walsh256 (fin3To4 j) k := fun _ => by ring
              simp_rw [hexp, ← Finset.mul_sum, walsh256_sum_zero, mul_zero]
            rw [hsum]; ring
          have hG_s : dotR (tcVec (.hidden a1 b1)) ((1 : ℝ) • tcShellVec .bal) = tcG * tcCs := by
            rw [dotR_smul_right, dotR_tc_split]; simp only [tcVec, tcShellVec, mul_zero, add_zero]
            have hsum : ∑ k : Fin (16 ^ 2), tcAlpha * (bSign a1 * walsh256 wIdx0 k + bSign b1 * walsh256 wIdx1 k +
                bSign a1 * bSign b1 * walsh256 wIdx2 k) * (-tcRs / 16) = 0 := by
              have hexp : ∀ k : Fin (16 ^ 2),
                  tcAlpha * (bSign a1 * walsh256 wIdx0 k + bSign b1 * walsh256 wIdx1 k +
                    bSign a1 * bSign b1 * walsh256 wIdx2 k) * (-tcRs / 16) =
                  (tcAlpha * (-tcRs / 16)) * (bSign a1 * walsh256 wIdx0 k + bSign b1 * walsh256 wIdx1 k +
                    bSign a1 * bSign b1 * walsh256 wIdx2 k) := fun _ => by ring
              simp_rw [hexp, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
                walsh256_sum_zero, mul_zero, add_zero]; ring
            rw [hsum]; ring
          have hG_le : dotR (tcVec (.hidden a1 b1)) w ≤ tcAlpha + tcG * tcCs := by
            dsimp [w]; rw [dotR_add_right, hG_s]; linarith [hG_h_le a1 b1]
          rw [hA_val]; dsimp [tcCa, tcG, tcCs] at *
          linarith only [hG_le, hpa_ge, hal_hi]
      | basis i =>
          -- Witness: `shell (.basis i)` itself gives `≥ 1 - tcRs / 16 > 0.93` vs `G ≤ 0.73`!
          refine ⟨.shell (.basis i), rfl, fun a1 b1 => ?_⟩
          have hS_val : dotR (tcVec (.shell (.basis i))) w = bSign sgn * tcRs * walsh256 (fin3To4 j) i + 1 := by
            dsimp [w]; rw [dotR_add_right, dotR_smul_right, dotR_smul_right, hdw.1]
            have h1 : dotR (tcVec (.shell (.basis i))) (tcShellVec (.basis i)) = 1 := tcVec_unit_norm (.shell (.basis i))
            rw [h1]; ring
          have hbw : -(tcRs / 16) ≤ bSign sgn * tcRs * walsh256 (fin3To4 j) i := by
            have hle : |bSign sgn * walsh256 (fin3To4 j) i| = 1 / 16 := by
              rw [abs_mul, bSign_abs, one_mul, walsh256_abs_eq]
            have hle' := abs_le.1 (le_of_eq hle)
            nlinarith only [hle'.1, hrs_lo]
          have hG_le : dotR (tcVec (.hidden a1 b1)) w ≤ tcAlpha + tcG * tcCs + (3 / 16 : ℝ) * tcRs * tcAlpha := by
            dsimp [w]; rw [dotR_add_right]
            have hb1 := hG_basis_ub i 1 a1 b1 (Or.inl rfl)
            linarith [hG_h_le a1 b1, hb1]
          rw [hS_val]; dsimp [tcG, tcCs] at hG_le
          nlinarith only [hG_le, hbw, hrs_lo, hrs_hi, hal_lo, hal_hi]
/-- Helper: 1-step contact-tilt barrier for `V₃ = span(e₀, z₂, u₁)` eigenvectors. -/
private lemma tc_contact_V3 (a b c : ℝ) (hnorm : a ^ 2 + b ^ 2 + c ^ 2 = 1)
    (hreg : |c| ≤ 1 / 200 ∨ (|a| ≤ 1 / 1000 ∧ |b| ≤ 1 / 1000))
    (s : TwoCrownShellIdx) (cLam : ℝ) (hcLam : cLam = -1 ∨ cLam = 0 ∨ cLam = 1)
    (hne0 : a • tcE0 + b • tcLiftedWalsh wIdx3 + c • tcU1 + cLam • tcShellVec s ≠ 0) :
    ∃ x : TwoCrownIdx, tcIsSafe x = true ∧
      ∀ a1 b1 : Bool,
        dotR (tcVec (.hidden a1 b1)) (a • tcE0 + b • tcLiftedWalsh wIdx3 + c • tcU1 + cLam • tcShellVec s) <
          dotR (tcVec x) (a • tcE0 + b • tcLiftedWalsh wIdx3 + c • tcU1 + cLam • tcShellVec s) := by
  have hb := tc_param_bounds
  have hrs2 := hb.1.1; have hrs_lo := hb.1.2.1; have hrs_hi := hb.1.2.2
  have hchi_lo := hb.2.1.2.1
  have hal_lo := hb.2.2.2.1.2.2.1; have hal_hi := hb.2.2.2.1.2.2.2
  have hrD_lo := hb.2.2.2.2.1.2.1; have hrD_hi := hb.2.2.2.2.1.2.2
  have hconv_W := tc_conv_W
  have hdot_W := tc_dot_W
  have hG_basis_ub := tc_G_basis_ub
  set eV := a • tcE0 + b • tcLiftedWalsh wIdx3 + c • tcU1
  have hV_W : ∀ j : Fin 3, dotR eV (tcLiftedWalsh (fin3To4 j)) = 0 := fun j => by
    dsimp [eV]; rw [dotR_add_left, dotR_add_left, dotR_smul_left, dotR_smul_left, dotR_smul_left]
    have h1 : dotR tcE0 (tcLiftedWalsh (fin3To4 j)) = 0 := by rw [dotR_tc_split]; simp [tcE0, tcLiftedWalsh]
    have h2 : dotR (tcLiftedWalsh wIdx3) (tcLiftedWalsh (fin3To4 j)) = 0 := by
      rw [dotR_tc_split]; simp only [tcLiftedWalsh, mul_zero, zero_add]
      have hne : wIdx3 ≠ fin3To4 j := by fin_cases j <;> decide
      rw [walsh256_orthonormal]; simp only [hne, ite_false]
    have h3 : dotR tcU1 (tcLiftedWalsh (fin3To4 j)) = 0 := by
      rw [dotR_tc_split]; simp only [tcU1, tcLiftedWalsh, mul_zero, zero_add]
      rw [← Finset.mul_sum, walsh256_sum_zero, mul_zero]
    rw [h1, h2, h3]; ring
  cases s with
  | crown sc =>
      apply hconv_W _ ?_ hne0
      intro j; rw [dotR_add_left, dotR_smul_left, hV_W j]
      have := (hdot_W (fin3To4 j)).2.2.1 sc
      change 0 + cLam * dotR (tcVec (.shell (.crown sc))) (tcLiftedWalsh (fin3To4 j)) = 0
      rw [this, mul_zero, add_zero]
  | bal =>
      apply hconv_W _ ?_ hne0
      intro j; rw [dotR_add_left, dotR_smul_left, hV_W j]
      have := (hdot_W (fin3To4 j)).2.1
      change 0 + cLam * dotR (tcVec (.shell .bal)) (tcLiftedWalsh (fin3To4 j)) = 0
      rw [this, mul_zero, add_zero]
  | basis i =>
      have hG_eV : ∀ a1 b1 : Bool, dotR (tcVec (.hidden a1 b1)) eV = tcG * a := by
        intro a1 b1; dsimp [eV]; rw [dotR_add_right, dotR_add_right, dotR_smul_right, dotR_smul_right, dotR_smul_right]
        have h1 : dotR (tcVec (.hidden a1 b1)) tcE0 = tcG := by rw [dotR_tc_split]; simp [tcVec, tcE0]
        have h2 : dotR (tcVec (.hidden a1 b1)) (tcLiftedWalsh wIdx3) = 0 := by
          rw [(hdot_W wIdx3).2.2.2.2.2.2]
          have h2' : wIdx3 ≠ wIdx2 := by decide
          simp [h2']
        have h3 : dotR (tcVec (.hidden a1 b1)) tcU1 = 0 := by
          rw [dotR_tc_split]; simp only [tcVec, tcU1, mul_zero, zero_add]
          have hexp : ∀ k : Fin (16 ^ 2),
              tcAlpha * (bSign a1 * walsh256 wIdx0 k + bSign b1 * walsh256 wIdx1 k +
                bSign a1 * bSign b1 * walsh256 wIdx2 k) * (1 / 16 : ℝ) =
              (tcAlpha / 16) * (bSign a1 * walsh256 wIdx0 k + bSign b1 * walsh256 wIdx1 k +
                bSign a1 * bSign b1 * walsh256 wIdx2 k) := fun _ => by ring
          simp_rw [hexp, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
            walsh256_sum_zero, mul_zero, add_zero]; ring
        rw [h1, h2, h3]; ring
      have ha_abs1 : |a| ≤ 1 := by
        have ha2 : a ^ 2 ≤ 1 := by nlinarith only [hnorm, sq_nonneg b, sq_nonneg c]
        exact abs_le.2 ⟨by nlinarith only [ha2], by nlinarith only [ha2]⟩
      have hb_abs1 : |b| ≤ 1 := by
        have hb2 : b ^ 2 ≤ 1 := by nlinarith only [hnorm, sq_nonneg a, sq_nonneg c]
        exact abs_le.2 ⟨by nlinarith only [hb2], by nlinarith only [hb2]⟩
      have ha_b := abs_le.1 ha_abs1; have hb_b := abs_le.1 hb_abs1
      have hw3 := abs_le.1 (le_of_eq (walsh256_abs_eq wIdx3 i))
      rcases hcLam with rfl | rfl | rfl
      · have hG_ub : ∀ a1 b1 : Bool,
            dotR (tcVec (.hidden a1 b1)) (eV + (-1 : ℝ) • tcShellVec (.basis i)) ≤
              tcG * (a - tcCs) + (3 / 16 : ℝ) * tcRs * tcAlpha := by
          intro a1 b1; rw [dotR_add_right, hG_eV]
          have h1 := hG_basis_ub i (-1) a1 b1 (Or.inr rfl); linarith
        rcases hreg with hc_small | ⟨ha_small, hb_small⟩
        · have hc_b := abs_le.1 hc_small
          by_cases ha_hi : 65 / 100 ≤ a
          · refine ⟨.shell (.crown true), rfl, fun a1 b1 => ?_⟩
            have hT : dotR (tcVec (.shell (.crown true))) (eV + (-1 : ℝ) • tcShellVec (.basis i)) =
                tcChi * (a - tcCs) := by
              rw [dotR_add_right, dotR_smul_right]; dsimp [eV]
              rw [dotR_add_right, dotR_add_right, dotR_smul_right, dotR_smul_right, dotR_smul_right]
              have h1 : dotR (tcVec (.shell (.crown true))) tcE0 = tcChi := by
                rw [dotR_tc_split]; simp [tcVec, tcShellVec, tcE0]
              have h2 := (hdot_W wIdx3).2.2.1 true
              have h3 : dotR (tcVec (.shell (.crown true))) tcU1 = 0 := by
                rw [dotR_tc_split]; simp [tcVec, tcShellVec, tcU1]
              have h4 : dotR (tcVec (.shell (.crown true))) (tcShellVec (.basis i)) = tcChi * tcCs := by
                rw [dotR_tc_split]; simp [tcVec, tcShellVec]
              rw [h1, h2, h3, h4]; ring
            rw [hT]; have hG := hG_ub a1 b1; dsimp [tcG, tcCs] at *
            nlinarith only [hG, ha_hi, hchi_lo, hrs_lo, hrs_hi, hal_lo, hal_hi]
          · by_cases ha_lo : a ≤ -15 / 100
            · refine ⟨.shell .bal, rfl, fun a1 b1 => ?_⟩
              have hBal : dotR (tcVec (.shell .bal)) (eV + (-1 : ℝ) • tcShellVec (.basis i)) =
                  tcCs * (a - tcCs) - tcRs * c + tcRs ^ 2 / 16 := by
                rw [dotR_add_right, dotR_smul_right]; dsimp [eV]
                rw [dotR_add_right, dotR_add_right, dotR_smul_right, dotR_smul_right, dotR_smul_right]
                have h1 : dotR (tcVec (.shell .bal)) tcE0 = tcCs := by
                  rw [dotR_tc_split]; simp [tcVec, tcShellVec, tcE0]
                have h2 := (hdot_W wIdx3).2.1
                have h3 : dotR (tcVec (.shell .bal)) tcU1 = -tcRs := by
                  rw [dotR_tc_split]; simp only [tcVec, tcShellVec, tcU1, mul_zero, zero_add,
                    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
                have h4 : dotR (tcVec (.shell .bal)) (tcShellVec (.basis i)) = tcCs ^ 2 - tcRs ^ 2 / 16 := by
                  rw [dotR_tc_split]; simp only [tcVec, tcShellVec, mul_zero, add_zero]
                  have hrew : ∀ k : Fin (16 ^ 2), (-tcRs / 16) * (if k = i then tcRs else 0) =
                      if k = i then -tcRs ^ 2 / 16 else 0 := fun k => by split_ifs <;> ring
                  simp_rw [hrew, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
                rw [h1, h2, h3, h4]; ring
              rw [hBal, hrs2]; have hG := hG_ub a1 b1; dsimp [tcG, tcCs] at *
              nlinarith only [hG, ha_lo, hc_b.1, hc_b.2, hrs_lo, hrs_hi, hal_lo, hal_hi]
            · have hb_sq_gt : (75 / 100 : ℝ) ^ 2 < b ^ 2 := by
                have h1 : a < 65 / 100 := lt_of_not_ge ha_hi
                have h2 : -15 / 100 < a := lt_of_not_ge ha_lo
                nlinarith only [hnorm, h1, h2, hc_b.1, hc_b.2]
              by_cases hb_pos : 0 ≤ b
              · have hb_gt : 75 / 100 < b := by nlinarith only [hb_sq_gt, hb_pos]
                refine ⟨.decoyD, rfl, fun a1 b1 => ?_⟩
                have hD : dotR (tcVec .decoyD) (eV + (-1 : ℝ) • tcShellVec (.basis i)) =
                    tcCD * (a - tcCs) + tcRD * b - tcRD * tcRs * walsh256 wIdx3 i := by
                  rw [dotR_add_right, dotR_smul_right]; dsimp [eV]
                  rw [dotR_add_right, dotR_add_right, dotR_smul_right, dotR_smul_right, dotR_smul_right]
                  have h1 : dotR (tcVec .decoyD) tcE0 = tcCD := by rw [dotR_tc_split]; simp [tcVec, tcE0]
                  have h2 : dotR (tcVec .decoyD) (tcLiftedWalsh wIdx3) = tcRD := by
                    rw [(hdot_W wIdx3).2.2.2.1]; simp
                  have h3 : dotR (tcVec .decoyD) tcU1 = 0 := by
                    rw [dotR_tc_split]; simp only [tcVec, tcU1, mul_zero, zero_add]
                    have hexp : ∀ k : Fin (16 ^ 2), tcRD * walsh256 wIdx3 k * (1 / 16 : ℝ) =
                        (tcRD / 16) * walsh256 wIdx3 k := fun _ => by ring
                    simp_rw [hexp, ← Finset.mul_sum, walsh256_sum_zero, mul_zero]
                  have h4 : dotR (tcVec .decoyD) (tcShellVec (.basis i)) =
                      tcCD * tcCs + tcRD * tcRs * walsh256 wIdx3 i := by
                    rw [dotR_tc_split]; simp only [tcVec, tcShellVec, mul_zero, add_zero]
                    have hrew : ∀ k : Fin (16 ^ 2),
                        tcRD * walsh256 wIdx3 k * (if k = i then tcRs else 0) =
                        if k = i then tcRD * tcRs * walsh256 wIdx3 k else 0 := fun k => by split_ifs <;> ring
                    simp_rw [hrew, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
                  rw [h1, h2, h3, h4]; ring
                have hterm_ge : -(tcRD * tcRs / 16) ≤ -(tcRD * tcRs * walsh256 wIdx3 i) := by
                  have hpos : 0 ≤ tcRD * tcRs := by nlinarith only [hrD_lo, hrs_lo]
                  nlinarith only [hw3.2, hpos]
                rw [hD]; have hG := hG_ub a1 b1; have ha_gt : -15 / 100 < a := lt_of_not_ge ha_lo
                dsimp [tcCD, tcG, tcCs] at *
                nlinarith only [hG, ha_gt, hb_gt, hterm_ge, hrD_lo, hrD_hi, hrs_lo, hrs_hi, hal_lo, hal_hi]
              · have hb_lt : b < -75 / 100 := by nlinarith only [hb_sq_gt, hb_pos]
                refine ⟨.guardM 0 true, rfl, fun a1 b1 => ?_⟩
                have hM0_val : dotR (tcVec (.guardM 0 true)) (eV + (-1 : ℝ) • tcShellVec (.basis i)) =
                    tcCm * (a - tcCs) - tcQm 0 * b - tcPm 0 * tcRs * walsh256 wIdx0 i +
                    tcQm 0 * tcRs * walsh256 wIdx3 i := by
                  rw [dotR_add_right, dotR_smul_right]; dsimp [eV]
                  rw [dotR_add_right, dotR_add_right, dotR_smul_right, dotR_smul_right, dotR_smul_right]
                  have h1 : dotR (tcVec (.guardM 0 true)) tcE0 = tcCm := by rw [dotR_tc_split]; simp [tcVec, tcE0]
                  have h2 : dotR (tcVec (.guardM 0 true)) (tcLiftedWalsh wIdx3) = -tcQm 0 := by
                    rw [(hdot_W wIdx3).2.2.2.2.1]; simp [fin3To4]
                  have h3 : dotR (tcVec (.guardM 0 true)) tcU1 = 0 := by
                    rw [dotR_tc_split]; simp only [tcVec, tcU1, mul_zero, zero_add]
                    have hexp : ∀ k : Fin (16 ^ 2),
                        (bSign true * tcPm 0 * walsh256 (fin3To4 0) k - tcQm 0 * walsh256 wIdx3 k) * (1 / 16 : ℝ) =
                        (bSign true * tcPm 0 / 16) * walsh256 (fin3To4 0) k -
                        (tcQm 0 / 16) * walsh256 wIdx3 k := fun _ => by ring
                    simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, walsh256_sum_zero, mul_zero, sub_zero]
                  have h4 : dotR (tcVec (.guardM 0 true)) (tcShellVec (.basis i)) =
                      tcCm * tcCs + tcPm 0 * tcRs * walsh256 wIdx0 i - tcQm 0 * tcRs * walsh256 wIdx3 i := by
                    rw [dotR_tc_split]; simp only [tcVec, tcShellVec, mul_zero, add_zero, fin3To4, bSign, ite_true, one_mul]
                    have hrew : ∀ k : Fin (16 ^ 2),
                        (tcPm 0 * walsh256 wIdx0 k - tcQm 0 * walsh256 wIdx3 k) * (if k = i then tcRs else 0) =
                        if k = i then tcPm 0 * tcRs * walsh256 wIdx0 k - tcQm 0 * tcRs * walsh256 wIdx3 k else 0 :=
                      fun k => by split_ifs <;> ring
                    simp_rw [hrew, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
                  rw [h1, h2, h3, h4]; rw [wIdx0_eq_zero, wIdx3_eq_three]; ring
                have hw0 := abs_le.1 (le_of_eq (walsh256_abs_eq wIdx0 i))
                have hqm0_lo := hb.2.2.2.2.2.1.2.1; have hqm0_hi := hb.2.2.2.2.2.1.2.2
                have hpm0 : tcPm 0 = 55 / 100 := rfl
                have ht1 : -(tcPm 0 * tcRs / 16) ≤ -(tcPm 0 * tcRs * walsh256 wIdx0 i) := by
                  have hpos : 0 ≤ tcPm 0 * tcRs := by rw [hpm0]; nlinarith only [hrs_lo]
                  nlinarith only [hw0.2, hpos]
                have ht2 : -(tcQm 0 * tcRs / 16) ≤ tcQm 0 * tcRs * walsh256 wIdx3 i := by
                  have hpos : 0 ≤ tcQm 0 * tcRs := by nlinarith only [hqm0_lo, hrs_lo]
                  nlinarith only [hw3.1, hpos]
                rw [hM0_val]; rw [hpm0] at ht1 ⊢; have hG := hG_ub a1 b1
                have ha_gt : -15 / 100 < a := lt_of_not_ge ha_lo
                dsimp [tcCm, tcG, tcCs] at *
                nlinarith only [hG, ha_gt, hb_lt, ht1, ht2, hqm0_lo, hqm0_hi, hrs_lo, hrs_hi, hal_lo, hal_hi]
        · have ha_s := abs_le.1 ha_small; have hb_s := abs_le.1 hb_small
          have hc_sq : (999 / 1000 : ℝ) ^ 2 < c ^ 2 := by nlinarith only [hnorm, ha_s.1, ha_s.2, hb_s.1, hb_s.2]
          by_cases hc_pos : 0 ≤ c
          · have hc_gt : 999 / 1000 < c := by nlinarith only [hc_sq, hc_pos]
            let k : Fin (16 ^ 2) := ⟨(i.val + 1) % 256, Nat.mod_lt _ (by decide)⟩
            have hki : k ≠ i := by
              intro heq; have hv := congrArg Fin.val heq; dsimp [k] at hv; omega
            refine ⟨.shell (.basis k), rfl, fun a1 b1 => ?_⟩
            have hSk : dotR (tcVec (.shell (.basis k))) (eV + (-1 : ℝ) • tcShellVec (.basis i)) =
                tcCs * (a - tcCs) + tcRs * b * walsh256 wIdx3 k + tcRs * c / 16 := by
              rw [dotR_add_right, dotR_smul_right]; dsimp [eV]
              rw [dotR_add_right, dotR_add_right, dotR_smul_right, dotR_smul_right, dotR_smul_right]
              have h1 : dotR (tcVec (.shell (.basis k))) tcE0 = tcCs := by
                rw [dotR_tc_split]; simp [tcVec, tcShellVec, tcE0]
              have h2 := (hdot_W wIdx3).1 k
              have h3 : dotR (tcVec (.shell (.basis k))) tcU1 = tcRs / 16 := by
                rw [dotR_tc_split]; simp only [tcVec, tcShellVec, tcU1, mul_zero, zero_add]
                have hrew : ∀ m : Fin (16 ^ 2), (if m = k then tcRs else 0) * (1 / 16 : ℝ) =
                    if m = k then tcRs / 16 else 0 := fun m => by split_ifs <;> ring
                simp_rw [hrew, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
              have h4 : dotR (tcVec (.shell (.basis k))) (tcShellVec (.basis i)) = tcCs ^ 2 := by
                rw [dotR_tc_split]; simp only [tcVec, tcShellVec, mul_zero, add_zero]
                have hrew : ∀ m : Fin (16 ^ 2), (if m = k then tcRs else 0) * (if m = i then tcRs else 0) = 0 := by
                  intro m; by_cases hm : m = k
                  · subst hm; simp [hki]
                  · simp [hm]
                simp_rw [hrew, Finset.sum_const_zero, add_zero]; ring
              rw [h1, h2, h3, h4]; ring
            have hw3k := abs_le.1 (le_of_eq (walsh256_abs_eq wIdx3 k))
            have hbw_ge : -(tcRs / 16000) ≤ tcRs * b * walsh256 wIdx3 k := by
              have hbw1 : -(1 / 16000 : ℝ) ≤ b * walsh256 wIdx3 k := by
                nlinarith only [hb_s.1, hb_s.2, hw3k.1, hw3k.2]
              have := mul_le_mul_of_nonneg_left hbw1 (by linarith only [hrs_lo])
              linarith
            rw [hSk]; have hG := hG_ub a1 b1; dsimp [tcCs, tcG] at *
            nlinarith only [hG, ha_s.1, ha_s.2, hc_gt, hbw_ge, hrs_lo, hrs_hi, hal_lo, hal_hi]
          · have hc_lt : c < -999 / 1000 := by nlinarith only [hc_sq, hc_pos]
            refine ⟨.shell .bal, rfl, fun a1 b1 => ?_⟩
            have hBal : dotR (tcVec (.shell .bal)) (eV + (-1 : ℝ) • tcShellVec (.basis i)) =
                tcCs * (a - tcCs) - tcRs * c + tcRs ^ 2 / 16 := by
              rw [dotR_add_right, dotR_smul_right]; dsimp [eV]
              rw [dotR_add_right, dotR_add_right, dotR_smul_right, dotR_smul_right, dotR_smul_right]
              have h1 : dotR (tcVec (.shell .bal)) tcE0 = tcCs := by rw [dotR_tc_split]; simp [tcVec, tcShellVec, tcE0]
              have h2 := (hdot_W wIdx3).2.1
              have h3 : dotR (tcVec (.shell .bal)) tcU1 = -tcRs := by
                rw [dotR_tc_split]; simp only [tcVec, tcShellVec, tcU1, mul_zero, zero_add,
                  Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
              have h4 : dotR (tcVec (.shell .bal)) (tcShellVec (.basis i)) = tcCs ^ 2 - tcRs ^ 2 / 16 := by
                rw [dotR_tc_split]; simp only [tcVec, tcShellVec, mul_zero, add_zero]
                have hrew : ∀ m : Fin (16 ^ 2), (-tcRs / 16) * (if m = i then tcRs else 0) =
                    if m = i then -tcRs ^ 2 / 16 else 0 := fun m => by split_ifs <;> ring
                simp_rw [hrew, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
              rw [h1, h2, h3, h4]; ring
            rw [hBal, hrs2]; have hG := hG_ub a1 b1; dsimp [tcCs, tcG] at *
            nlinarith only [hG, ha_s.1, ha_s.2, hc_lt, hrs_lo, hrs_hi, hal_lo, hal_hi]
      · apply hconv_W _ ?_ hne0
        intro j; rw [zero_smul, add_zero, hV_W j]
      · have hG_ub : ∀ a1 b1 : Bool,
            dotR (tcVec (.hidden a1 b1)) (eV + (1 : ℝ) • tcShellVec (.basis i)) ≤
              tcG * (a + tcCs) + (3 / 16 : ℝ) * tcRs * tcAlpha := by
          intro a1 b1; rw [dotR_add_right, hG_eV]
          have h1 := hG_basis_ub i 1 a1 b1 (Or.inl rfl); linarith
        by_cases ha_hi : 1 / 5 ≤ a
        · refine ⟨.shell (.crown true), rfl, fun a1 b1 => ?_⟩
          have hT : dotR (tcVec (.shell (.crown true))) (eV + (1 : ℝ) • tcShellVec (.basis i)) =
              tcChi * (a + tcCs) := by
            rw [dotR_add_right, one_smul]; dsimp [eV]
            rw [dotR_add_right, dotR_add_right, dotR_smul_right, dotR_smul_right, dotR_smul_right]
            have h1 : dotR (tcVec (.shell (.crown true))) tcE0 = tcChi := by
              rw [dotR_tc_split]; simp [tcVec, tcShellVec, tcE0]
            have h2 := (hdot_W wIdx3).2.2.1 true
            have h3 : dotR (tcVec (.shell (.crown true))) tcU1 = 0 := by
              rw [dotR_tc_split]; simp [tcVec, tcShellVec, tcU1]
            have h4 : dotR (tcVec (.shell (.crown true))) (tcShellVec (.basis i)) = tcChi * tcCs := by
              rw [dotR_tc_split]; simp [tcVec, tcShellVec]
            rw [h1, h2, h3, h4]; ring
          rw [hT]; have hG := hG_ub a1 b1; dsimp [tcG, tcCs] at *
          nlinarith only [hG, ha_hi, hchi_lo, hrs_lo, hrs_hi, hal_lo, hal_hi]
        · refine ⟨.shell (.basis i), rfl, fun a1 b1 => ?_⟩
          have hSi : dotR (tcVec (.shell (.basis i))) (eV + (1 : ℝ) • tcShellVec (.basis i)) =
              tcCs * a + tcRs * b * walsh256 wIdx3 i + tcRs * c / 16 + 1 := by
            rw [dotR_add_right, one_smul]; dsimp [eV]
            rw [dotR_add_right, dotR_add_right, dotR_smul_right, dotR_smul_right, dotR_smul_right]
            have h1 : dotR (tcVec (.shell (.basis i))) tcE0 = tcCs := by
              rw [dotR_tc_split]; simp [tcVec, tcShellVec, tcE0]
            have h2 := (hdot_W wIdx3).1 i
            have h3 : dotR (tcVec (.shell (.basis i))) tcU1 = tcRs / 16 := by
              rw [dotR_tc_split]; simp only [tcVec, tcShellVec, tcU1, mul_zero, zero_add]
              have hrew : ∀ m : Fin (16 ^ 2), (if m = i then tcRs else 0) * (1 / 16 : ℝ) =
                  if m = i then tcRs / 16 else 0 := fun m => by split_ifs <;> ring
              simp_rw [hrew, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
            have h4 : dotR (tcVec (.shell (.basis i))) (tcShellVec (.basis i)) = 1 :=
              tcVec_unit_norm (.shell (.basis i))
            rw [h1, h2, h3, h4]; ring
          have hc_abs1 : |c| ≤ 1 := by
            have hc2 : c ^ 2 ≤ 1 := by nlinarith only [hnorm, sq_nonneg a, sq_nonneg b]
            exact abs_le.2 ⟨by nlinarith only [hc2], by nlinarith only [hc2]⟩
          have hc_b := abs_le.1 hc_abs1
          have hbw_ge : -(tcRs / 16) ≤ tcRs * b * walsh256 wIdx3 i := by
            have h1 : -(1 / 16 : ℝ) ≤ b * walsh256 wIdx3 i := by
              nlinarith only [hb_b.1, hb_b.2, hw3.1, hw3.2]
            have := mul_le_mul_of_nonneg_left h1 (by linarith only [hrs_lo])
            linarith
          rw [hSi]; have hG := hG_ub a1 b1; have ha_lt : a < 1 / 5 := lt_of_not_ge ha_hi
          dsimp [tcCs, tcG] at *
          nlinarith only [hG, ha_b.1, ha_lt, hc_b.1, hbw_ge, hrs_lo, hrs_hi, hal_lo, hal_hi]

/-- **Main Theorem `[WALL 9B]` (18-Guard Two-Crown Wall in `ℝ^{258}` — Breaking Track 9's Exact Fence!):**
In `ℝ^{258}` (`282` distinct unit vectors, total weighted count `96,277`), the Two-Crown construction
simultaneously satisfies:
1. Every point is unit-norm (`tcVec_unit_norm`), strictly safe (`tc_strict_safety`, `> 9/1000`),
   and `> 51.7%` of all ordered pairs are strictly negative (`tc_neg_pair_fraction`);
2. Every non-shell point sits STRICTLY inside **BOTH** exact Origin-MVEE (`< 84/100 < 1`) and
   exact Affine-MVEE (`< 95/100 < 1`) (`tc_origin_mvee_exact`, `tc_affine_mvee_exact`,
   `tc_both_mvee_strict_interior`);
3. **Negated-Contact Barrier:** Every negated contact `-s` (`s ∈ S_aff`) misses `G`;
4. **Universal SVD + ALL-Real-Mean-Tilt Barrier:** For **EVERY** unit eigenvector `e` of the
   uncentered Gram matrix (across **EVERY** choice of orthonormal eigenbasis!) and **EVERY**
   real tilt `t : ℝ` (`e + t • M_U ≠ 0`), a strictly safe point strictly beats all of `G`;
5. **Universal 1-Step Contact-Tilt Barrier (Breaking Track 9's Exact Fence!):** For **EVERY**
   unit eigenvector `e` of the uncentered Gram matrix, **EVERY** contact `s ∈ S_aff` (all `259`
   contacts of BOTH Origin-MVEE and Affine-MVEE!), and **EVERY** `λ ∈ {-1, 0, 1}` with
   `e + λ • s ≠ 0`, a strictly safe point strictly beats all of `G`!
6. **2-Step Crown Contact Escape:** The unit-coefficient 2-step crown tilt
   `w₂ := h₀ - T_+ - T_-` strictly exposes `G` (`∀ b ∈ B, ⟨b, w₂⟩ < -33/100`, while
   `⟨G_{++}, w₂⟩ > -26/100`, margin `> +0.07`!). -/
theorem wall9B_two_crown_breaks_one_step_contacts :
    -- (1) Negated contacts miss `G`
    (∀ s : TwoCrownShellIdx,
      ∃ b : TwoCrownIdx, tcIsSafe b = true ∧
        ∀ a1 b1 : Bool, dotR (tcVec (.hidden a1 b1)) (-tcShellVec s) < dotR (tcVec b) (-tcShellVec s)) ∧
    -- (2) EVERY unit eigenvector `e` + EVERY real mean tilt `t • tcMeanVec` misses `G`
    (∀ (e : TwoCrownCoord → ℝ) (lam : ℝ),
      dotR e e = 1 → tcGramMulVec e = lam • e →
      ∀ t : ℝ, e + t • tcMeanVec ≠ 0 →
        ∃ b : TwoCrownIdx, tcIsSafe b = true ∧
          ∀ a1 b1 : Bool,
            dotR (tcVec (.hidden a1 b1)) (e + t • tcMeanVec) < dotR (tcVec b) (e + t • tcMeanVec)) ∧
    -- (3) EVERY unit eigenvector `e` + EVERY 1-step contact tilt `λ ∈ {-1, 0, 1}` misses `G`
    (∀ (e : TwoCrownCoord → ℝ) (lam : ℝ),
      dotR e e = 1 → tcGramMulVec e = lam • e →
      ∀ (s : TwoCrownShellIdx) (cLam : ℝ), (cLam = -1 ∨ cLam = 0 ∨ cLam = 1) →
        e + cLam • tcShellVec s ≠ 0 →
        ∃ b : TwoCrownIdx, tcIsSafe b = true ∧
          ∀ a1 b1 : Bool,
            dotR (tcVec (.hidden a1 b1)) (e + cLam • tcShellVec s) <
              dotR (tcVec b) (e + cLam • tcShellVec s)) ∧
    -- (4) 2-step crown pair `w₂ := h₀ - T_+ - T_-` strictly exposes `G`
    (let w2 : TwoCrownCoord → ℝ :=
      tcLiftedWalsh wIdx0 - tcShellVec (.crown true) - tcShellVec (.crown false);
     (∀ b : TwoCrownIdx, tcIsSafe b = true → dotR (tcVec b) w2 < -33 / 100) ∧
     (-26 / 100 < dotR (tcVec (.hidden true true)) w2)) := by
  have hb := tc_param_bounds
  have hrs2 := hb.1.1; have hrs_lo := hb.1.2.1; have hrs_hi := hb.1.2.2
  have hchi_lo := hb.2.1.2.1; have hchi_hi := hb.2.1.2.2
  have hrhi_lo := hb.2.2.1.2.1
  have hal_lo := hb.2.2.2.1.2.2.1; have hal_hi := hb.2.2.2.1.2.2.2
  have hconv_W := tc_conv_W
  have hdot_W := tc_dot_W
  have hM_coord := tc_mean_coord
  have hG_basis_ub := tc_G_basis_ub
  have hinterp := tc_mean_tilt_H
  have hcontact_H := tc_contact_H
  have hex_walsh_sgn : ∀ (k : Fin 4) (i : Fin (16 ^ 2)),
      ∃ sgn : Bool, bSign sgn * walsh256 k i = 1 / 16 := by
    intro k i
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 16) |>.1 (walsh256_abs_eq k i) with hpos | hneg
    · exact ⟨true, by simp [bSign, hpos]⟩
    · exact ⟨false, by simp [bSign, hneg]⟩
  -- NOW assemble all 4 conclusions of `wall9B_two_crown_breaks_one_step_contacts`!
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Negated contacts `-tcShellVec s` miss `G`:
    intro s
    cases s with
    | crown sc =>
        apply hconv_W (-tcShellVec (.crown sc))
        · intro j; rw [dotR_neg_left]; have := (hdot_W (fin3To4 j)).2.2.1 sc
          change -(dotR (tcVec (.shell (.crown sc))) (tcLiftedWalsh (fin3To4 j))) = 0; rw [this, neg_zero]
        · intro h0; have h1 := congrFun h0 (Sum.inl ()); simp [tcShellVec] at h1; linarith [hchi_lo]
    | bal =>
        apply hconv_W (-tcShellVec .bal)
        · intro j; rw [dotR_neg_left]; have := (hdot_W (fin3To4 j)).2.1
          change -(dotR (tcVec (.shell .bal)) (tcLiftedWalsh (fin3To4 j))) = 0; rw [this, neg_zero]
        · intro h0; have h1 := congrFun h0 (Sum.inl ()); simp [tcShellVec, tcCs] at h1
    | basis i =>
        -- Witness: `shell .bal` gives `-tcCs² + tcRs²/16 > -0.01` vs `G ≤ -tcG*tcCs + 3*tcRs*tcAlpha/16 < -0.03`!
        refine ⟨.shell .bal, rfl, fun a1 b1 => ?_⟩
        have hBal : dotR (tcVec (.shell .bal)) (-tcShellVec (.basis i)) = -tcCs ^ 2 + tcRs ^ 2 / 16 := by
          rw [dotR_neg_right, dotR_tc_split]; simp only [tcVec, tcShellVec, mul_zero, add_zero]
          have hrew : ∀ k : Fin (16 ^ 2), (-tcRs / 16) * (if k = i then tcRs else 0) =
              if k = i then -tcRs ^ 2 / 16 else 0 := fun k => by split_ifs <;> ring
          simp_rw [hrew, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
        have hG_le : dotR (tcVec (.hidden a1 b1)) (-tcShellVec (.basis i)) ≤
            -tcG * tcCs + (3 / 16 : ℝ) * tcRs * tcAlpha := by
          have := hG_basis_ub i (-1) a1 b1 (Or.inr rfl)
          simpa using this
        rw [hBal, hrs2]; dsimp [tcCs, tcG] at *
        nlinarith only [hG_le, hrs_lo, hrs_hi, hal_lo, hal_hi]
  · -- (2) Universal SVD + ALL-Real-Mean-Tilt Barrier:
    intro e lam he1 hGe t hne0
    rcases tc_gram_spectrum_and_dichotomy e lam he1 hGe with
      ⟨j, rfl | rfl⟩ | (rfl | rfl) | ⟨a, b, c, rfl, _, _⟩ | ⟨_, _, _, hW⟩
    · have := hinterp j true t; simpa [bSign] using this
    · have := hinterp j false t; simpa [bSign] using this
    · apply hconv_W _ ?_ hne0
      intro j; rw [dotR_add_left, dotR_smul_left, hM_coord.2.1 j]
      have h0 : dotR tcZ1 (tcLiftedWalsh (fin3To4 j)) = 0 := by
        rw [dotR_tc_split]; simp [tcZ1, tcLiftedWalsh]
      rw [h0]; ring
    · apply hconv_W _ ?_ hne0
      intro j; rw [dotR_add_left, dotR_neg_left, dotR_smul_left, hM_coord.2.1 j]
      have h0 : dotR tcZ1 (tcLiftedWalsh (fin3To4 j)) = 0 := by
        rw [dotR_tc_split]; simp [tcZ1, tcLiftedWalsh]
      rw [h0]; ring
    · apply hconv_W _ ?_ hne0
      intro j; rw [dotR_add_left, dotR_add_left, dotR_add_left, dotR_smul_left, dotR_smul_left,
        dotR_smul_left, dotR_smul_left, hM_coord.2.1 j]
      have h1 : dotR tcE0 (tcLiftedWalsh (fin3To4 j)) = 0 := by rw [dotR_tc_split]; simp [tcE0, tcLiftedWalsh]
      have h2 : dotR (tcLiftedWalsh wIdx3) (tcLiftedWalsh (fin3To4 j)) = 0 := by
        rw [dotR_tc_split]; simp only [tcLiftedWalsh, mul_zero, zero_add]
        have hne : wIdx3 ≠ fin3To4 j := by fin_cases j <;> decide
        rw [walsh256_orthonormal]; simp only [hne, ite_false]
      have h3 : dotR tcU1 (tcLiftedWalsh (fin3To4 j)) = 0 := by
        rw [dotR_tc_split]; simp only [tcU1, tcLiftedWalsh, mul_zero, zero_add]
        rw [← Finset.mul_sum, walsh256_sum_zero, mul_zero]
      rw [h1, h2, h3]; ring
    · apply hconv_W _ ?_ hne0
      intro j; rw [dotR_add_left, dotR_smul_left, hW (fin3To4 j), hM_coord.2.1 j]; ring
  · -- (3) Universal 1-Step Contact-Tilt Barrier (`λ ∈ {-1, 0, 1}`, ALL `259` contacts `S_aff`, ALL eigenbases!):
    intro e lam he1 hGe s cLam hcLam hne0
    rcases tc_gram_spectrum_and_dichotomy e lam he1 hGe with
      ⟨j, rfl | rfl⟩ | (rfl | rfl) | ⟨a, b, c, rfl, hnorm, hreg⟩ | ⟨he0, hz1, hu1, hW⟩
    · have := hcontact_H j true s cLam hcLam; simpa [bSign] using this
    · have := hcontact_H j false s cLam hcLam; simpa [bSign] using this
    · -- `e = +tcZ1`
      have hZ_W : ∀ j : Fin 3, dotR tcZ1 (tcLiftedWalsh (fin3To4 j)) = 0 := fun j => by
        rw [dotR_tc_split]; simp [tcZ1, tcLiftedWalsh]
      cases s with
      | crown sc =>
          apply hconv_W _ ?_ hne0
          intro j; rw [dotR_add_left, dotR_smul_left, hZ_W j]
          have := (hdot_W (fin3To4 j)).2.2.1 sc
          change 0 + cLam * dotR (tcVec (.shell (.crown sc))) (tcLiftedWalsh (fin3To4 j)) = 0
          rw [this, mul_zero, add_zero]
      | bal =>
          apply hconv_W _ ?_ hne0
          intro j; rw [dotR_add_left, dotR_smul_left, hZ_W j]
          have := (hdot_W (fin3To4 j)).2.1
          change 0 + cLam * dotR (tcVec (.shell .bal)) (tcLiftedWalsh (fin3To4 j)) = 0
          rw [this, mul_zero, add_zero]
      | basis i =>
          rcases hcLam with rfl | rfl | rfl
          · -- `tcZ1 - S[i]`: witness `shell (.crown true)` gives `tcRhi - tcChi*tcCs > 0.45` vs `G < -0.03`!
            refine ⟨.shell (.crown true), rfl, fun a1 b1 => ?_⟩
            have hT : dotR (tcVec (.shell (.crown true))) (tcZ1 + (-1 : ℝ) • tcShellVec (.basis i)) =
                tcRhi - tcChi * tcCs := by
              rw [dotR_add_right, dotR_smul_right, dotR_tc_split, dotR_tc_split]
              simp [tcVec, tcShellVec, tcZ1, bSign]; ring
            have hG_z : dotR (tcVec (.hidden a1 b1)) tcZ1 = 0 := by rw [dotR_tc_split]; simp [tcVec, tcZ1]
            have hG_le := hG_basis_ub i (-1) a1 b1 (Or.inr rfl)
            rw [dotR_add_right, hG_z, zero_add, hT]
            dsimp [tcG, tcCs] at *
            nlinarith only [hG_le, hrhi_lo, hchi_hi, hrs_hi, hal_hi, hrs_lo, hal_lo]
          · apply hconv_W _ ?_ hne0
            intro j; rw [zero_smul, add_zero, hZ_W j]
          · -- `tcZ1 + S[i]`: witness `shell (.basis i)` gives `1.0` vs `G < 0.23`!
            refine ⟨.shell (.basis i), rfl, fun a1 b1 => ?_⟩
            have hS : dotR (tcVec (.shell (.basis i))) (tcZ1 + (1 : ℝ) • tcShellVec (.basis i)) = 1 := by
              rw [dotR_add_right, one_smul]
              have h1 : dotR (tcVec (.shell (.basis i))) tcZ1 = 0 := by rw [dotR_tc_split]; simp [tcVec, tcShellVec, tcZ1]
              have h2 : dotR (tcVec (.shell (.basis i))) (tcShellVec (.basis i)) = 1 := tcVec_unit_norm (.shell (.basis i))
              rw [h1, h2, zero_add]
            have hG_z : dotR (tcVec (.hidden a1 b1)) tcZ1 = 0 := by rw [dotR_tc_split]; simp [tcVec, tcZ1]
            have hG_le := hG_basis_ub i 1 a1 b1 (Or.inl rfl)
            rw [dotR_add_right, hG_z, zero_add, hS]
            dsimp [tcG, tcCs] at *
            nlinarith only [hG_le, hrs_hi, hal_hi, hrs_lo, hal_lo]
    · -- `e = -tcZ1`
      have hZ_W : ∀ j : Fin 3, dotR (-tcZ1) (tcLiftedWalsh (fin3To4 j)) = 0 := fun j => by
        rw [dotR_neg_left, dotR_tc_split]; simp [tcZ1, tcLiftedWalsh]
      cases s with
      | crown sc =>
          apply hconv_W _ ?_ hne0
          intro j; rw [dotR_add_left, dotR_smul_left, hZ_W j]
          have := (hdot_W (fin3To4 j)).2.2.1 sc
          change 0 + cLam * dotR (tcVec (.shell (.crown sc))) (tcLiftedWalsh (fin3To4 j)) = 0
          rw [this, mul_zero, add_zero]
      | bal =>
          apply hconv_W _ ?_ hne0
          intro j; rw [dotR_add_left, dotR_smul_left, hZ_W j]
          have := (hdot_W (fin3To4 j)).2.1
          change 0 + cLam * dotR (tcVec (.shell .bal)) (tcLiftedWalsh (fin3To4 j)) = 0
          rw [this, mul_zero, add_zero]
      | basis i =>
          rcases hcLam with rfl | rfl | rfl
          · -- `-tcZ1 - S[i]`: witness `shell (.crown false)` gives `tcRhi - tcChi*tcCs > 0.45`!
            refine ⟨.shell (.crown false), rfl, fun a1 b1 => ?_⟩
            have hT : dotR (tcVec (.shell (.crown false))) (-tcZ1 + (-1 : ℝ) • tcShellVec (.basis i)) =
                tcRhi - tcChi * tcCs := by
              rw [dotR_add_right, dotR_neg_right, dotR_smul_right, dotR_tc_split, dotR_tc_split]
              simp [tcVec, tcShellVec, tcZ1, bSign]; ring
            have hG_z : dotR (tcVec (.hidden a1 b1)) (-tcZ1) = 0 := by
              rw [dotR_neg_right, dotR_tc_split]; simp [tcVec, tcZ1]
            have hG_le := hG_basis_ub i (-1) a1 b1 (Or.inr rfl)
            rw [dotR_add_right, hG_z, zero_add, hT]
            dsimp [tcG, tcCs] at *
            nlinarith only [hG_le, hrhi_lo, hchi_hi, hrs_hi, hal_hi, hrs_lo, hal_lo]
          · apply hconv_W _ ?_ hne0
            intro j; rw [zero_smul, add_zero, hZ_W j]
          · -- `-tcZ1 + S[i]`: witness `shell (.basis i)` gives `1.0` vs `G < 0.23`!
            refine ⟨.shell (.basis i), rfl, fun a1 b1 => ?_⟩
            have hS : dotR (tcVec (.shell (.basis i))) (-tcZ1 + (1 : ℝ) • tcShellVec (.basis i)) = 1 := by
              rw [dotR_add_right, one_smul]
              have h1 : dotR (tcVec (.shell (.basis i))) (-tcZ1) = 0 := by
                rw [dotR_neg_right, dotR_tc_split]; simp [tcVec, tcShellVec, tcZ1]
              have h2 : dotR (tcVec (.shell (.basis i))) (tcShellVec (.basis i)) = 1 := tcVec_unit_norm (.shell (.basis i))
              rw [h1, h2, zero_add]
            have hG_z : dotR (tcVec (.hidden a1 b1)) (-tcZ1) = 0 := by
              rw [dotR_neg_right, dotR_tc_split]; simp [tcVec, tcZ1]
            have hG_le := hG_basis_ub i 1 a1 b1 (Or.inl rfl)
            rw [dotR_add_right, hG_z, zero_add, hS]
            dsimp [tcG, tcCs] at *
            nlinarith only [hG_le, hrs_hi, hal_hi, hrs_lo, hal_lo]
    · exact tc_contact_V3 a b c hnorm hreg s cLam hcLam hne0
    · -- `e ∈ W_res` (`dotR e tcE0 = 0, dotR e tcZ1 = 0, dotR e tcU1 = 0, ∀ k, dotR e (tcLiftedWalsh k) = 0`)!
      cases s with
      | crown sc =>
          apply hconv_W _ ?_ hne0
          intro j; rw [dotR_add_left, dotR_smul_left, hW (fin3To4 j)]
          have := (hdot_W (fin3To4 j)).2.2.1 sc
          change 0 + cLam * dotR (tcVec (.shell (.crown sc))) (tcLiftedWalsh (fin3To4 j)) = 0
          rw [this, mul_zero, add_zero]
      | bal =>
          apply hconv_W _ ?_ hne0
          intro j; rw [dotR_add_left, dotR_smul_left, hW (fin3To4 j)]
          have := (hdot_W (fin3To4 j)).2.1
          change 0 + cLam * dotR (tcVec (.shell .bal)) (tcLiftedWalsh (fin3To4 j)) = 0
          rw [this, mul_zero, add_zero]
      | basis i =>
          have hG_e : ∀ a1 b1 : Bool, dotR (tcVec (.hidden a1 b1)) e = 0 := by
            intro a1 b1; rw [dotR_tc_split]; simp only [tcVec, zero_mul, add_zero]
            have he0' : e (Sum.inl ()) = 0 := by
              rw [dotR_tc_split] at he0; simp [tcE0] at he0; exact he0
            have hw : ∀ k : Fin 4, ∑ m : Fin (16 ^ 2), walsh256 k m * e (Sum.inr (Sum.inr m)) = 0 := by
              intro k; have := hW k; rw [dotR_tc_split] at this
              simp only [tcLiftedWalsh, mul_zero, zero_add] at this; simpa [mul_comm] using this
            have hexp : ∀ m : Fin (16 ^ 2),
                tcAlpha * (bSign a1 * walsh256 wIdx0 m + bSign b1 * walsh256 wIdx1 m +
                  bSign a1 * bSign b1 * walsh256 wIdx2 m) * e (Sum.inr (Sum.inr m)) =
                (tcAlpha * bSign a1) * (walsh256 wIdx0 m * e (Sum.inr (Sum.inr m))) +
                (tcAlpha * bSign b1) * (walsh256 wIdx1 m * e (Sum.inr (Sum.inr m))) +
                (tcAlpha * bSign a1 * bSign b1) * (walsh256 wIdx2 m * e (Sum.inr (Sum.inr m))) := fun _ => by ring
            simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hw, he0']; ring
          rcases hcLam with rfl | rfl | rfl
          · -- `e - S[i]` (`e ∈ W_res`): witness `shell .bal` gives `-tcCs² + tcRs²/16` (independent of `e`!!)!
            refine ⟨.shell .bal, rfl, fun a1 b1 => ?_⟩
            have hBal_e : dotR (tcVec (.shell .bal)) e = 0 := by
              rw [dotR_tc_split]; simp only [tcVec, tcShellVec, zero_mul, add_zero]
              have he0' : e (Sum.inl ()) = 0 := by rw [dotR_tc_split] at he0; simp [tcE0] at he0; exact he0
              have hu1' : ∑ k : Fin (16 ^ 2), e (Sum.inr (Sum.inr k)) = 0 := by
                rw [dotR_tc_split] at hu1; simp only [tcU1, mul_zero, zero_add] at hu1
                rw [← Finset.sum_mul] at hu1; linarith
              rw [he0', mul_zero, zero_add, ← Finset.mul_sum, hu1', mul_zero]
            have hBal_S : dotR (tcVec (.shell .bal)) (tcShellVec (.basis i)) = tcCs ^ 2 - tcRs ^ 2 / 16 := by
              rw [dotR_tc_split]; simp only [tcVec, tcShellVec, mul_zero, add_zero]
              have hrew : ∀ m : Fin (16 ^ 2), (-tcRs / 16) * (if m = i then tcRs else 0) =
                  if m = i then -tcRs ^ 2 / 16 else 0 := fun m => by split_ifs <;> ring
              simp_rw [hrew, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
            rw [dotR_add_right, dotR_add_right, hG_e, hBal_e, zero_add, zero_add]
            conv_rhs => rw [dotR_smul_right, hBal_S]
            have hG_le := hG_basis_ub i (-1) a1 b1 (Or.inr rfl)
            rw [hrs2]; dsimp [tcCs, tcG] at *
            nlinarith only [hG_le, hrs_lo, hrs_hi, hal_lo, hal_hi]
          · apply hconv_W _ ?_ hne0
            intro j; rw [zero_smul, add_zero, hW (fin3To4 j)]
          · -- `e + S[i]` (`e ∈ W_res`): witness `guardA 2 true sgn` where `bSign sgn * w2(i) = 1/16` (independent of `e`!!)!
            obtain ⟨sgn, hsgn⟩ := hex_walsh_sgn wIdx2 i
            refine ⟨.guardA 2 true sgn, rfl, fun a1 b1 => ?_⟩
            have hA_e : dotR (tcVec (.guardA 2 true sgn)) e = 0 := by
              rw [dotR_tc_split]; simp only [tcVec, fin3To4]
              have he0' : e (Sum.inl ()) = 0 := by rw [dotR_tc_split] at he0; simp [tcE0] at he0; exact he0
              have hz1' : e (Sum.inr (Sum.inl ())) = 0 := by rw [dotR_tc_split] at hz1; simp [tcZ1] at hz1; exact hz1
              have hw2 : ∑ m : Fin (16 ^ 2), walsh256 wIdx2 m * e (Sum.inr (Sum.inr m)) = 0 := by
                have := hW wIdx2; rw [dotR_tc_split] at this
                simp only [tcLiftedWalsh, mul_zero, zero_add] at this; simpa [mul_comm] using this
              have hexp : ∀ m : Fin (16 ^ 2),
                  bSign sgn * tcPa 2 * walsh256 wIdx2 m * e (Sum.inr (Sum.inr m)) =
                  (bSign sgn * tcPa 2) * (walsh256 wIdx2 m * e (Sum.inr (Sum.inr m))) := fun _ => by ring
              simp_rw [hexp, ← Finset.mul_sum, hw2, he0', hz1']; ring
            have hA_S : dotR (tcVec (.guardA 2 true sgn)) (tcShellVec (.basis i)) =
                tcCa * tcCs + tcPa 2 * tcRs / 16 := by
              rw [dotR_tc_split]; simp only [tcVec, tcShellVec, fin3To4, mul_zero, add_zero]
              have hrew : ∀ m : Fin (16 ^ 2),
                  bSign sgn * tcPa 2 * walsh256 wIdx2 m * (if m = i then tcRs else 0) =
                  if m = i then tcPa 2 * tcRs * (bSign sgn * walsh256 wIdx2 m) else 0 := fun m => by split_ifs <;> ring
              simp_rw [hrew, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hsgn]; ring
            rw [dotR_add_right, dotR_add_right, hG_e, hA_e, one_smul, hA_S, zero_add, zero_add]
            have hG_le := hG_basis_ub i 1 a1 b1 (Or.inl rfl)
            rw [one_smul] at hG_le
            have hpa2 : tcPa 2 = 650 / 1000 := rfl
            rw [hpa2]; dsimp [tcCa, tcCs, tcG] at *
            nlinarith only [hG_le, hrs_lo, hrs_hi, hal_lo, hal_hi]
  · -- (4) 2-Step Crown Escape: `w₂ := h₀ - T_+ - T_-` strictly exposes `G`!
    intro w2
    have hdw0 := hdot_W wIdx0
    have hdot_w2 : ∀ x : TwoCrownIdx,
        dotR (tcVec x) w2 = dotR (tcVec x) (tcLiftedWalsh wIdx0) - 2 * tcChi * tcVec x (Sum.inl ()) := by
      intro x
      have hct : dotR (tcVec x) (tcShellVec (.crown true)) =
          tcVec x (Sum.inl ()) * tcChi + tcVec x (Sum.inr (Sum.inl ())) * tcRhi := by
        rw [dotR_tc_split]; simp [tcShellVec, bSign]
      have hcf : dotR (tcVec x) (tcShellVec (.crown false)) =
          tcVec x (Sum.inl ()) * tcChi - tcVec x (Sum.inr (Sum.inl ())) * tcRhi := by
        rw [dotR_tc_split]; simp [tcShellVec, bSign]; ring
      dsimp [w2]; rw [dotR_sub_right, dotR_sub_right, hct, hcf]; ring
    constructor
    · intro b hbsafe; rw [hdot_w2]
      cases b with
      | hidden _ _ => simp [tcIsSafe] at hbsafe
      | shell s =>
          cases s with
          | basis i =>
              rw [hdw0.1]; dsimp [tcVec, tcShellVec, tcCs]
              have hw0 := abs_le.1 (le_of_eq (walsh256_abs_eq wIdx0 i))
              have h1 : tcRs * walsh256 wIdx0 i ≤ tcRs / 16 := by nlinarith only [hrs_lo, hw0.2]
              rw [wIdx0_eq_zero] at h1
              nlinarith only [h1, hrs_hi, hchi_lo]
          | bal => rw [hdw0.2.1]; dsimp [tcVec, tcShellVec, tcCs]; linarith [hchi_lo]
          | crown sc => rw [hdw0.2.2.1]; dsimp [tcVec, tcShellVec]; nlinarith only [hchi_lo]
      | decoyD =>
          rw [hdw0.2.2.2.1]; dsimp [tcVec, tcCD]; linarith [hchi_lo]
      | guardM j sgn =>
          rw [hdw0.2.2.2.2.1]; dsimp [tcVec, tcCm]
          simp only [sub_zero]
          fin_cases j <;> cases sgn <;> simp [fin3To4, wIdx0, bSign, tcPm] <;> linarith [hchi_lo]
      | guardA j sz sgn =>
          rw [hdw0.2.2.2.2.2.1]; dsimp [tcVec, tcCa]
          fin_cases j <;> cases sgn <;> simp [fin3To4, wIdx0, bSign, tcPa] <;> linarith [hchi_lo]
    · rw [hdot_w2, hdw0.2.2.2.2.2.2]; dsimp [tcVec, tcG, bSign]
      simp only [mul_one]; nlinarith only [hal_lo, hchi_hi]

/-! ## Section 4. `[ADVANCE 9B]` Paul's Active-Set Polar-Cone False-Summit Climber Convergence
Theorem & The Sharp `g > α` High-Rank Fence Obstruction

Paul's iterative false-summit climbing algorithm starts from any unit direction `h` (e.g. an SVD
axis `±e`), maintains an active set `F_t ⊆ B` of safe false summits discovered so far, projects
`h` onto `cone(F_t)` to get `p_t = argmin_{p ∈ cone(F_t)} ‖h - p‖²`, and aims the next camera along
the polar-cone residual `w_t = h - p_t = Π_{F_t^∘}(h)`.

Whenever `g² < α₊ * α₋` (which holds for EVERY low-rank / `k`-simplex negative cloud, regardless of
ambient dimension `D`, number of decoy layers, crown-splitting `k`, or MVEE geometry!), Paul's
climber is **provably guaranteed** to expose `G` in at most `g² / ((g² + α₋²) γ²)` steps
(`g² / ((g² + α²)(α - g)²)` in the symmetric case `α₊ = α₋ = α > g`). Conversely, when `g > α`,
an explicit rational safe-guard pair traps even the full polar-cone projection `Π_{B^∘}(h)`! -/

/-- Cauchy–Schwarz inequality for `dotR` on any finite coordinate type. -/
lemma dotR_sq_le {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    dotR u v ^ 2 ≤ dotR u u * dotR v v := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) u v
  simpa only [dotR, sq] using h1

/-- **Safe Cone Distance Floor (`[ADVANCE 9B]` Lemma 1):**
Let `e₀, h : ι → ℝ` be orthogonal unit vectors, `g, α₊, α₋ > 0`, and suppose `x̄₊ = g e₀ + α₊ h`
and `x̄₋ = g e₀ - α₋ h` lie in `conv(G)`. Then EVERY vector `p = ∑ s, c s • B s` in the conical
hull `cone(B)` of ANY safe set `B` (`∀ s i, ⟨B s, G i⟩ > 0`) obeys:
1. `0 ≤ ⟨p, e₀⟩`;
2. `α₋ ⟨p, h⟩ ≤ g ⟨p, e₀⟩`;
3. `α₋² / (g² + α₋²) ≤ ‖h - p‖₂²`! -/
theorem cone_dist_lower_bound {ι κ σ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ] [Fintype σ]
    (e0 h : ι → ℝ) (he0 : dotR e0 e0 = 1) (hh : dotR h h = 1) (horth : dotR e0 h = 0)
    (g αp αm : ℝ) (hg : 0 < g) (hαp : 0 < αp) (hαm : 0 < αm)
    (G : κ → (ι → ℝ)) (wp wm : κ → ℝ)
    (hwp_nn : ∀ i, 0 ≤ wp i) (hwp_sum : ∑ i, wp i = 1)
    (hxp : ∀ r, ∑ i, wp i * G i r = g * e0 r + αp * h r)
    (hwm_nn : ∀ i, 0 ≤ wm i) (hwm_sum : ∑ i, wm i = 1)
    (hxm : ∀ r, ∑ i, wm i * G i r = g * e0 r - αm * h r)
    (B : σ → (ι → ℝ)) (hsafe : ∀ s i, 0 < dotR (B s) (G i))
    (c : σ → ℝ) (hc_nn : ∀ s, 0 ≤ c s) :
    let p : ι → ℝ := fun r => ∑ s : σ, c s * B s r
    0 ≤ dotR p e0 ∧
    αm * dotR p h ≤ g * dotR p e0 ∧
    αm ^ 2 / (g ^ 2 + αm ^ 2) ≤ dotR (h - p) (h - p) := by
  intro p
  have hdot_wp : ∀ v : ι → ℝ, ∑ i : κ, wp i * dotR (G i) v = g * dotR e0 v + αp * dotR h v := by
    intro v
    calc ∑ i : κ, wp i * dotR (G i) v
        = ∑ i : κ, ∑ r : ι, wp i * (G i r * v r) := Finset.sum_congr rfl fun i _ => by rw [dotR, Finset.mul_sum]
      _ = ∑ r : ι, ∑ i : κ, wp i * (G i r * v r) := Finset.sum_comm
      _ = ∑ r : ι, (∑ i : κ, wp i * G i r) * v r :=
            Finset.sum_congr rfl fun r _ => by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ r : ι, (g * e0 r + αp * h r) * v r := Finset.sum_congr rfl fun r _ => by rw [hxp r]
      _ = g * dotR e0 v + αp * dotR h v := by
            dsimp [dotR]
            have hexp : ∀ r : ι, (g * e0 r + αp * h r) * v r = g * (e0 r * v r) + αp * (h r * v r) := fun _ => by ring
            simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hdot_wm : ∀ v : ι → ℝ, ∑ i : κ, wm i * dotR (G i) v = g * dotR e0 v - αm * dotR h v := by
    intro v
    calc ∑ i : κ, wm i * dotR (G i) v
        = ∑ i : κ, ∑ r : ι, wm i * (G i r * v r) := Finset.sum_congr rfl fun i _ => by rw [dotR, Finset.mul_sum]
      _ = ∑ r : ι, ∑ i : κ, wm i * (G i r * v r) := Finset.sum_comm
      _ = ∑ r : ι, (∑ i : κ, wm i * G i r) * v r :=
            Finset.sum_congr rfl fun r _ => by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ r : ι, (g * e0 r - αm * h r) * v r := Finset.sum_congr rfl fun r _ => by rw [hxm r]
      _ = g * dotR e0 v - αm * dotR h v := by
            dsimp [dotR]
            have hexp : ∀ r : ι, (g * e0 r - αm * h r) * v r = g * (e0 r * v r) - αm * (h r * v r) := fun _ => by ring
            simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hB_cone : ∀ s : σ, 0 < dotR (B s) e0 ∧ αm * dotR (B s) h < g * dotR (B s) e0 := by
    intro s
    have hpos_p : 0 < g * dotR e0 (B s) + αp * dotR h (B s) := by
      rw [← hdot_wp]
      have hex : ∃ i : κ, 0 < wp i := by
        by_contra hall; push Not at hall
        have : ∑ i : κ, wp i ≤ 0 := Finset.sum_nonpos fun i _ => hall i
        linarith
      obtain ⟨i0, hi0⟩ := hex
      have hterm : ∀ i : κ, 0 ≤ wp i * dotR (G i) (B s) := fun i => by
        rw [dotR_comm]; exact mul_nonneg (hwp_nn i) (hsafe s i).le
      exact lt_of_lt_of_le (by rw [dotR_comm]; exact mul_pos hi0 (hsafe s i0))
        (Finset.single_le_sum (fun i _ => hterm i) (Finset.mem_univ i0))
    have hpos_m : 0 < g * dotR e0 (B s) - αm * dotR h (B s) := by
      rw [← hdot_wm]
      have hex : ∃ i : κ, 0 < wm i := by
        by_contra hall; push Not at hall
        have : ∑ i : κ, wm i ≤ 0 := Finset.sum_nonpos fun i _ => hall i
        linarith
      obtain ⟨i0, hi0⟩ := hex
      have hterm : ∀ i : κ, 0 ≤ wm i * dotR (G i) (B s) := fun i => by
        rw [dotR_comm]; exact mul_nonneg (hwm_nn i) (hsafe s i).le
      exact lt_of_lt_of_le (by rw [dotR_comm]; exact mul_pos hi0 (hsafe s i0))
        (Finset.single_le_sum (fun i _ => hterm i) (Finset.mem_univ i0))
    rw [dotR_comm e0 (B s), dotR_comm h (B s)] at hpos_p hpos_m
    have hbe0 : 0 < dotR (B s) e0 := by
      have hcomb : 0 < (αm + αp) * g * dotR (B s) e0 := by nlinarith only [hpos_p, hpos_m, hαp, hαm]
      have hcoeff : 0 < (αm + αp) * g := by positivity
      nlinarith only [hcomb, hcoeff]
    exact ⟨hbe0, by linarith⟩
  have hdot_p : ∀ u : ι → ℝ, dotR p u = ∑ s : σ, c s * dotR (B s) u := by
    intro u; dsimp [dotR, p]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  have hpe0 : 0 ≤ dotR p e0 := by
    rw [hdot_p]; exact Finset.sum_nonneg fun s _ => mul_nonneg (hc_nn s) (hB_cone s).1.le
  have hcone : αm * dotR p h ≤ g * dotR p e0 := by
    rw [hdot_p, hdot_p, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    have h1 := (hB_cone s).2.le
    have hcs := hc_nn s
    nlinarith only [h1, hcs]
  refine ⟨hpe0, hcone, ?_⟩
  set w : ι → ℝ := h - p
  set x : ℝ := dotR w e0
  set y : ℝ := dotR w h
  -- Bessel inequality on orthonormal pair `{e0, h}`: `x² + y² ≤ ‖w‖²`
  have hbessel : x ^ 2 + y ^ 2 ≤ dotR w w := by
    have hnn := dotR_self_nonneg (w - x • e0 - y • h)
    have hexp : dotR (w - x • e0 - y • h) (w - x • e0 - y • h) = dotR w w - x ^ 2 - y ^ 2 := by
      simp only [dotR_sub_left, dotR_sub_right, dotR_smul_left, dotR_smul_right,
        he0, hh, horth, dotR_comm h e0, dotR_comm e0 w, dotR_comm h w]
      dsimp [x, y]; ring
    linarith
  have hx_eq : x = -dotR p e0 := by
    dsimp [x, w]; rw [dotR_sub_left, dotR_comm h e0, horth]; ring
  have hy_eq : y = 1 - dotR p h := by
    dsimp [y, w]; rw [dotR_sub_left, hh]
  have hlin : αm ≤ αm * y - g * x := by rw [hx_eq, hy_eq]; linarith
  have h2d : (αm * y - g * x) ^ 2 ≤ (g ^ 2 + αm ^ 2) * (x ^ 2 + y ^ 2) := by
    have : 0 ≤ (g * y + αm * x) ^ 2 := sq_nonneg _
    linarith
  have hden : 0 < g ^ 2 + αm ^ 2 := by positivity
  rw [div_le_iff₀ hden]
  have hsq_le : αm ^ 2 ≤ (αm * y - g * x) ^ 2 := by nlinarith only [hlin, hαm]
  nlinarith only [hsq_le, h2d, hbessel, hden]

/-- **Polar-Cone Projection Exposes Hidden Cloud (`[ADVANCE 9B]` Lemma 2):**
Whenever **`g² < α₊ * α₋`**, for EVERY `p ∈ cone(B)` satisfying cone-scaling stationarity
(`∀ t ≥ 0, ‖h - p‖² ≤ ‖h - t • p‖²`), the polar-cone residual `w := h - p` satisfies:
1. `⟨w, p⟩ = 0` and `⟨h, w⟩ = ‖w‖²`;
2. `0 < γ` where `γ := ((g² + α₊²) / α₊) * d₋ * (d₋ - d₊)` (`d₋ = α₋ / √(g² + α₋²)`,
   `d₊ = g / √(g² + α₊²)`);
3. `∃ i : κ, γ ≤ ⟨G i, w⟩`!
4. When `α₊ = α₋ = α > g`, `γ = α - g` identically! -/
theorem polar_cone_projection_exposes_hidden {ι κ σ : Type*}
    [Fintype ι] [Fintype κ] [Nonempty κ] [Fintype σ]
    (e0 h : ι → ℝ) (he0 : dotR e0 e0 = 1) (hh : dotR h h = 1) (horth : dotR e0 h = 0)
    (g αp αm : ℝ) (hg : 0 < g) (hαp : 0 < αp) (hαm : 0 < αm) (hneg : g ^ 2 < αp * αm)
    (G : κ → (ι → ℝ)) (wp wm : κ → ℝ)
    (hwp_nn : ∀ i, 0 ≤ wp i) (hwp_sum : ∑ i, wp i = 1)
    (hxp : ∀ r, ∑ i, wp i * G i r = g * e0 r + αp * h r)
    (hwm_nn : ∀ i, 0 ≤ wm i) (hwm_sum : ∑ i, wm i = 1)
    (hxm : ∀ r, ∑ i, wm i * G i r = g * e0 r - αm * h r)
    (B : σ → (ι → ℝ)) (hsafe : ∀ s i, 0 < dotR (B s) (G i))
    (c : σ → ℝ) (hc_nn : ∀ s, 0 ≤ c s)
    (hstat : ∀ t : ℝ, 0 ≤ t →
      dotR (h - (fun r => ∑ s : σ, c s * B s r)) (h - (fun r => ∑ s : σ, c s * B s r)) ≤
      dotR (h - t • (fun r => ∑ s : σ, c s * B s r)) (h - t • (fun r => ∑ s : σ, c s * B s r))) :
    let p : ι → ℝ := fun r => ∑ s : σ, c s * B s r
    let w : ι → ℝ := h - p
    let dm : ℝ := αm / Real.sqrt (g ^ 2 + αm ^ 2)
    let dp : ℝ := g / Real.sqrt (g ^ 2 + αp ^ 2)
    let γ : ℝ := ((g ^ 2 + αp ^ 2) / αp) * dm * (dm - dp)
    dotR w p = 0 ∧ dotR h w = dotR w w ∧ 0 < γ ∧ (∃ i : κ, γ ≤ dotR (G i) w) ∧
    (αp = αm → γ = αp - g) := by
  intro p w dm dp γ
  -- Step 1: KKT stationarity `dotR w p = 0` from ray-minimality `hstat`!
  have hwp0 : dotR w p = 0 := by
    have hexp : ∀ t : ℝ, dotR (h - t • p) (h - t • p) =
        dotR w w + 2 * (1 - t) * dotR w p + (1 - t) ^ 2 * dotR p p := by
      intro t
      have hsub : h - t • p = w + (1 - t) • p := by
        ext r; dsimp [w, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hsub, dotR_add_left, dotR_add_right, dotR_add_right, dotR_smul_left, dotR_smul_right,
        dotR_smul_left, dotR_smul_right, dotR_comm p w]; ring
    set a := dotR p p
    set b := dotR w p
    have ha_nn : 0 ≤ a := dotR_self_nonneg p
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- `b < 0`: pick `δ := min (1/2) (-b / (a + 1)) > 0`, `t := 1 - δ ≥ 1/2 ≥ 0`
      set δ := min (1 / 2 : ℝ) (-b / (a + 1))
      have ha1 : 0 < a + 1 := by linarith
      have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos (by linarith) ha1)
      have hδ_le1 : δ ≤ 1 / 2 := min_le_left _ _
      have hδ_le2 : δ ≤ -b / (a + 1) := min_le_right _ _
      have ht_nn : 0 ≤ 1 - δ := by linarith
      have h1 := hstat (1 - δ) ht_nn
      rw [hexp (1 - δ)] at h1
      have h1' : 0 ≤ 2 * δ * b + δ ^ 2 * a := by
        have hsub : 1 - (1 - δ) = δ := by ring
        rw [hsub] at h1; linarith
      have hδa : δ * a ≤ -b := by
        have hmul : δ * (a + 1) ≤ -b := (le_div_iff₀ ha1).1 hδ_le2
        nlinarith only [hmul, hδ_pos]
      have hneg' : δ * (2 * b + δ * a) < 0 := mul_neg_of_pos_of_neg hδ_pos (by linarith)
      linarith
    · -- `b > 0`: pick `δ := b / (a + 1) > 0`, `t := 1 + δ > 1 ≥ 0`
      have ha1 : 0 < a + 1 := by linarith
      set δ := b / (a + 1)
      have hδ_pos : 0 < δ := div_pos hgt ha1
      have ht_nn : 0 ≤ 1 + δ := by linarith
      have h1 := hstat (1 + δ) ht_nn
      rw [hexp (1 + δ)] at h1
      have hsub : 1 - (1 + δ) = -δ := by ring
      rw [hsub] at h1
      have hδa : δ * a < b := by
        have hmul : δ * (a + 1) = b := div_mul_cancel₀ b ha1.ne'
        nlinarith only [hmul, hδ_pos]
      have hneg' : δ * (-2 * b + δ * a) < 0 := mul_neg_of_pos_of_neg hδ_pos (by linarith)
      linarith
  have hhw : dotR h w = dotR w w := by
    have h1 : h = w + p := by ext r; dsimp [w, Pi.add_apply, Pi.sub_apply]; ring
    conv_lhs => rw [h1]
    rw [dotR_add_left, dotR_comm p w, hwp0, add_zero]
  -- Step 2: `dm > dp > 0`, hence `γ > 0`!
  have hden_m : 0 < g ^ 2 + αm ^ 2 := by positivity
  have hden_p : 0 < g ^ 2 + αp ^ 2 := by positivity
  have hsq_m : 0 < Real.sqrt (g ^ 2 + αm ^ 2) := Real.sqrt_pos.2 hden_m
  have hsq_p : 0 < Real.sqrt (g ^ 2 + αp ^ 2) := Real.sqrt_pos.2 hden_p
  have hdm_pos : 0 < dm := div_pos hαm hsq_m
  have hdp_pos : 0 < dp := div_pos hg hsq_p
  have hdp_lt_dm : dp < dm := by
    have hsq_lt : dp ^ 2 < dm ^ 2 := by
      dsimp [dp, dm]; rw [div_pow, div_pow, Real.sq_sqrt hden_p.le, Real.sq_sqrt hden_m.le,
        div_lt_div_iff₀ hden_p hden_m]
      have h4 : g ^ 4 < αp ^ 2 * αm ^ 2 := by
        have h1 : (g ^ 2) ^ 2 < (αp * αm) ^ 2 := by nlinarith only [hneg, hg, hαp, hαm]
        linarith
      linarith
    nlinarith only [hsq_lt, hdp_pos, hdm_pos]
  have hγ_pos : 0 < γ := by
    dsimp [γ]
    have hc : 0 < (g ^ 2 + αp ^ 2) / αp := div_pos hden_p hαp
    have hdiff : 0 < dm - dp := by linarith
    positivity
  -- Step 3: Lower-bound `∑ wp i * dotR (G i) w ≥ γ` using `cone_dist_lower_bound` + Cauchy–Schwarz!
  have hfloor := (cone_dist_lower_bound e0 h he0 hh horth g αp αm hg hαp hαm
    G wp wm hwp_nn hwp_sum hxp hwm_nn hwm_sum hxm B hsafe c hc_nn).2.2
  have hnw_ge : dm ≤ Real.sqrt (dotR w w) := by
    have h1 : dm ^ 2 ≤ dotR w w := by
      dsimp [dm]; rw [div_pow, Real.sq_sqrt hden_m.le]; exact hfloor
    have h2 : Real.sqrt (dm ^ 2) ≤ Real.sqrt (dotR w w) := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq hdm_pos.le] at h2
  set ts : ℝ := αp / (g ^ 2 + αp ^ 2)
  have hts_pos : 0 < ts := div_pos hαp hden_p
  set xbar : ι → ℝ := g • e0 + αp • h
  set r : ι → ℝ := h - ts • xbar
  have hr_norm : dotR r r = dp ^ 2 := by
    have h1 : dotR r r = ts ^ 2 * g ^ 2 + (1 - ts * αp) ^ 2 := by
      dsimp [r, xbar]
      simp only [dotR_sub_left, dotR_sub_right, dotR_add_left, dotR_add_right,
        dotR_smul_left, dotR_smul_right, he0, hh, horth, dotR_comm h e0]; ring
    rw [h1]; dsimp [ts, dp]; simp only [div_pow, Real.sq_sqrt hden_p.le]
    field_simp [hden_p.ne']; ring
  have hrw_le : dotR r w ≤ dp * Real.sqrt (dotR w w) := by
    have hcs := dotR_sq_le r w
    rw [hr_norm] at hcs
    have hnn : 0 ≤ dp * Real.sqrt (dotR w w) := mul_nonneg hdp_pos.le (Real.sqrt_nonneg _)
    have hsq : dotR r w ^ 2 ≤ (dp * Real.sqrt (dotR w w)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (dotR_self_nonneg w)]; exact hcs
    nlinarith only [hsq, hnn]
  have hxbar_w : ts * dotR xbar w ≥ Real.sqrt (dotR w w) * (Real.sqrt (dotR w w) - dp) := by
    have hrw_eq : dotR r w = dotR w w - ts * dotR xbar w := by
      change dotR (h - ts • xbar) w = dotR w w - ts * dotR xbar w
      rw [dotR_sub_left, dotR_smul_left, hhw]
    have hsq : dotR w w = Real.sqrt (dotR w w) * Real.sqrt (dotR w w) :=
      (Real.mul_self_sqrt (dotR_self_nonneg w)).symm
    nlinarith only [hrw_eq, hrw_le, hsq]
  have hxbar_ge : γ ≤ dotR xbar w := by
    have hprod_ge : dm * (dm - dp) ≤ Real.sqrt (dotR w w) * (Real.sqrt (dotR w w) - dp) := by
      nlinarith only [hnw_ge, hdm_pos, hdp_lt_dm]
    have h1 : dm * (dm - dp) ≤ ts * dotR xbar w := le_trans hprod_ge hxbar_w
    dsimp [γ]
    have hinv : (g ^ 2 + αp ^ 2) / αp * ts = 1 := by dsimp [ts]; field_simp [hαp.ne', hden_p.ne']
    have hmul := mul_le_mul_of_nonneg_left h1 (div_pos hden_p hαp).le
    have hrew : (g ^ 2 + αp ^ 2) / αp * (ts * dotR xbar w) = dotR xbar w := by
      rw [← mul_assoc, hinv, one_mul]
    rw [hrew] at hmul; linarith
  have havg : ∑ i : κ, wp i * dotR (G i) w = dotR xbar w := by
    calc ∑ i : κ, wp i * dotR (G i) w
        = ∑ i : κ, ∑ j : ι, wp i * (G i j * w j) := Finset.sum_congr rfl fun i _ => by rw [dotR, Finset.mul_sum]
      _ = ∑ j : ι, ∑ i : κ, wp i * (G i j * w j) := Finset.sum_comm
      _ = ∑ j : ι, (∑ i : κ, wp i * G i j) * w j :=
            Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ j : ι, xbar j * w j := Finset.sum_congr rfl fun j _ => by rw [hxp j]; rfl
      _ = dotR xbar w := rfl
  refine ⟨hwp0, hhw, hγ_pos, ?_, ?_⟩
  · by_contra hall; push Not at hall
    have hex : ∃ i : κ, 0 < wp i := by
      by_contra h0; push Not at h0
      have : ∑ i : κ, wp i ≤ 0 := Finset.sum_nonpos fun i _ => h0 i
      linarith
    obtain ⟨i0, hi0⟩ := hex
    have hsum_lt : ∑ i : κ, wp i * dotR (G i) w < ∑ i : κ, wp i * γ :=
      Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hall i).le (hwp_nn i))
        ⟨i0, Finset.mem_univ i0, mul_lt_mul_of_pos_left (hall i0) hi0⟩
    rw [← Finset.sum_mul, hwp_sum, one_mul, havg] at hsum_lt
    linarith
  · intro heq; subst heq; dsimp [γ, dm, dp]
    have hsq_eq : Real.sqrt (g ^ 2 + αp ^ 2) ^ 2 = g ^ 2 + αp ^ 2 := Real.sq_sqrt hden_p.le
    field_simp [hαp.ne', hsq_p.ne']
    rw [hsq_eq]

/-- **Strict Quadratic Descent of Paul's Polar-Cone Climber (`[ADVANCE 9B]` Lemma 3):**
Adding ANY unit false summit `f` (`‖f‖ = 1`) with score `⟨f, w⟩ ≥ γ ≥ 0` strictly decreases
the squared cone residual by at least `γ²`: `‖h - p_next‖² ≤ ‖h - p‖² - γ²`! -/
theorem paul_polar_cone_climber_step_descent {ι : Type*} [Fintype ι]
    (h p p_next f : ι → ℝ) (hf1 : dotR f f = 1) (γ : ℝ) (hγ : 0 ≤ γ)
    (hscore : γ ≤ dotR f (h - p))
    (hopt : dotR (h - p_next) (h - p_next) ≤
      dotR (h - (p + dotR f (h - p) • f)) (h - (p + dotR f (h - p) • f))) :
    dotR (h - p_next) (h - p_next) ≤ dotR (h - p) (h - p) - γ ^ 2 := by
  have hid_w : ∀ w : ι → ℝ,
      dotR (w - dotR f w • f) (w - dotR f w • f) = dotR w w - dotR f w ^ 2 := fun w => by
    rw [dotR_sub_left, dotR_sub_right, dotR_sub_right, dotR_smul_left, dotR_smul_right,
      dotR_smul_left, dotR_smul_right, hf1, dotR_comm w f]; ring
  have hsub : h - (p + dotR f (h - p) • f) = (h - p) - dotR f (h - p) • f := by
    ext r; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hsub, hid_w] at hopt
  have hsq : γ ^ 2 ≤ dotR f (h - p) ^ 2 := by nlinarith only [hscore, hγ]
  linarith

/-- **Main Constructive Theorem `[ADVANCE 9B]` (Conditional Dimension-Free, Decoy-Layer-Free
Finite Trace-Length Bound for Paul's Active-Set Polar-Cone False-Summit Climber):**
Given a unit seed direction `h`, an orthogonal unit axis `e₀`, positive constants `g, α₊, α₋`
satisfying **`g² < α₊ * α₋`**, convex-hull witnesses `g e₀ + α₊ h, g e₀ - α₋ h ∈ conv(G)`,
a unit safe cloud `B` strictly positive against `G`, and ANY trace `(p_t)_{t=0}^T` starting at
`p_0 = 0` (`w_0 = h`) that maintains cone-ray stationarity through step `T` and satisfies the
projection-improvement condition (`hproj_step`) on each false-summit step `t < T` where a safe
unit peak `f_t ∈ B` beats all of `G`, the number `T` of false-summit updates (prior to the
final exposing query) MUST satisfy the **dimension-free, layer-free, crown-free** upper bound:
$$T \;\le\; \frac{g^2}{(g^2 + \alpha_-^2)\,\gamma^2} \qquad
  \Bigl(\text{and when } \alpha_+ = \alpha_- = \alpha > g:\;\;
  T \;\le\; \frac{g^2}{(g^2 + \alpha^2)\,(\alpha - g)^2}\Bigr)!$$ -/
theorem paul_polar_cone_climber_finite_termination {ι κ σ : Type*}
    [Fintype ι] [Fintype κ] [Nonempty κ] [Fintype σ]
    (e0 h : ι → ℝ) (he0 : dotR e0 e0 = 1) (hh : dotR h h = 1) (horth : dotR e0 h = 0)
    (g αp αm : ℝ) (hg : 0 < g) (hαp : 0 < αp) (hαm : 0 < αm) (hneg : g ^ 2 < αp * αm)
    (G : κ → (ι → ℝ)) (wp wm : κ → ℝ)
    (hwp_nn : ∀ i, 0 ≤ wp i) (hwp_sum : ∑ i, wp i = 1)
    (hxp : ∀ r, ∑ i, wp i * G i r = g * e0 r + αp * h r)
    (hwm_nn : ∀ i, 0 ≤ wm i) (hwm_sum : ∑ i, wm i = 1)
    (hxm : ∀ r, ∑ i, wm i * G i r = g * e0 r - αm * h r)
    (B : σ → (ι → ℝ)) (hsafe : ∀ s i, 0 < dotR (B s) (G i))
    (hB_unit : ∀ s, dotR (B s) (B s) = 1)
    (T : ℕ) (c : ℕ → σ → ℝ) (f_idx : ℕ → σ)
    (hc_nn : ∀ t s, 0 ≤ c t s)
    (hc_zero : ∀ s, c 0 s = 0)
    (hstat : ∀ t ≤ T, ∀ lam : ℝ, 0 ≤ lam →
      dotR (h - (fun r => ∑ s : σ, c t s * B s r)) (h - (fun r => ∑ s : σ, c t s * B s r)) ≤
      dotR (h - lam • (fun r => ∑ s : σ, c t s * B s r)) (h - lam • (fun r => ∑ s : σ, c t s * B s r)))
    (hfalse_summit : ∀ t < T, ∀ i : κ,
      dotR (G i) (h - (fun r => ∑ s : σ, c t s * B s r)) ≤
        dotR (B (f_idx t)) (h - (fun r => ∑ s : σ, c t s * B s r)))
    (hproj_step : ∀ t < T,
      let pt : ι → ℝ := fun r => ∑ s : σ, c t s * B s r
      let pnext : ι → ℝ := fun r => ∑ s : σ, c (t + 1) s * B s r
      let f := B (f_idx t)
      dotR (h - pnext) (h - pnext) ≤
        dotR (h - (pt + dotR f (h - pt) • f)) (h - (pt + dotR f (h - pt) • f))) :
    let dm : ℝ := αm / Real.sqrt (g ^ 2 + αm ^ 2)
    let dp : ℝ := g / Real.sqrt (g ^ 2 + αp ^ 2)
    let γ : ℝ := ((g ^ 2 + αp ^ 2) / αp) * dm * (dm - dp)
    (T : ℝ) ≤ g ^ 2 / ((g ^ 2 + αm ^ 2) * γ ^ 2) ∧
    (αp = αm → (T : ℝ) ≤ g ^ 2 / ((g ^ 2 + αp ^ 2) * (αp - g) ^ 2)) := by
  intro dm dp γ
  let p : ℕ → ι → ℝ := fun t r => ∑ s : σ, c t s * B s r
  have hγ_pos : 0 < γ :=
    (polar_cone_projection_exposes_hidden e0 h he0 hh horth g αp αm hg hαp hαm hneg
      G wp wm hwp_nn hwp_sum hxp hwm_nn hwm_sum hxm B hsafe (c 0) (hc_nn 0) (hstat 0 (Nat.zero_le T))).2.2.1
  have hstep : ∀ t < T, dotR (h - p (t + 1)) (h - p (t + 1)) ≤ dotR (h - p t) (h - p t) - γ ^ 2 := by
    intro t ht
    have hex := (polar_cone_projection_exposes_hidden e0 h he0 hh horth g αp αm hg hαp hαm hneg
      G wp wm hwp_nn hwp_sum hxp hwm_nn hwm_sum hxm B hsafe (c t) (hc_nn t) (hstat t ht.le)).2.2.2.1
    obtain ⟨i0, hi0⟩ := hex
    have hscore : γ ≤ dotR (B (f_idx t)) (h - p t) := le_trans hi0 (hfalse_summit t ht i0)
    exact paul_polar_cone_climber_step_descent h (p t) (p (t + 1)) (B (f_idx t))
      (hB_unit (f_idx t)) γ hγ_pos.le hscore (hproj_step t ht)
  have htele : ∀ n ≤ T, dotR (h - p n) (h - p n) ≤ 1 - (n : ℝ) * γ ^ 2 := by
    intro n
    induction n with
    | zero =>
        intro _
        have hp0 : p 0 = 0 := by ext r; simp [p, hc_zero]
        rw [hp0, sub_zero, hh]; norm_num
    | succ k ih =>
        intro hk
        have h1 := ih (Nat.le_of_succ_le hk)
        have h2 := hstep k (Nat.lt_of_succ_le hk)
        push_cast; linarith
  have hT_ub := htele T (le_refl T)
  have hT_lb := (cone_dist_lower_bound e0 h he0 hh horth g αp αm hg hαp hαm
    G wp wm hwp_nn hwp_sum hxp hwm_nn hwm_sum hxm B hsafe (c T) (hc_nn T)).2.2
  have hden : 0 < g ^ 2 + αm ^ 2 := by positivity
  have hden2 : 0 < (g ^ 2 + αm ^ 2) * γ ^ 2 := by positivity
  have hmain : (T : ℝ) ≤ g ^ 2 / ((g ^ 2 + αm ^ 2) * γ ^ 2) := by
    rw [le_div_iff₀ hden2]
    have h1 : (T : ℝ) * γ ^ 2 ≤ 1 - αm ^ 2 / (g ^ 2 + αm ^ 2) := by linarith
    have h2 : 1 - αm ^ 2 / (g ^ 2 + αm ^ 2) = g ^ 2 / (g ^ 2 + αm ^ 2) := by
      field_simp [hden.ne']; ring
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_left h1 hden.le
    have h4 : (g ^ 2 + αm ^ 2) * (g ^ 2 / (g ^ 2 + αm ^ 2)) = g ^ 2 := mul_div_cancel₀ _ hden.ne'
    linarith
  refine ⟨hmain, ?_⟩
  intro heq
  have hγ_sym : γ = αp - g :=
    (polar_cone_projection_exposes_hidden e0 h he0 hh horth g αp αm hg hαp hαm hneg
      G wp wm hwp_nn hwp_sum hxp hwm_nn hwm_sum hxm B hsafe (c 0) (hc_nn 0) (hstat 0 (Nat.zero_le T))).2.2.2.2 heq
  rw [← heq, hγ_sym] at hmain
  exact hmain

/-- **Explicit Unit-Vector Negative-Pair Cone Obstruction in the `g > α` Regime (`[FENCE 9]`):**
In `ℝ⁴`, at `g = 3/10 > α = 12/100` (with orthogonal completion `r = √(2239/2500)`), the two
**unit** hidden vectors `G_± = g e₀ ± α h ± r u` form a **genuine negative pair**
(`‖G_±‖² = 1`, `⟨G_+, G_-⟩ = -41/50 = -0.82 < 0`), while the safe symmetric pair of **unit** guards
`b^± = (45/100) e₀ ± (65/100) h + √(3/8) z` is strictly mutually positive
(`⟨b^+, b^-⟩ = +155/1000 > 0`) AND strictly safe against `G_±` (`⟨b^±, G_±⟩ ≥ +57/1000 > 0`).
Yet the exact **full-cone** polar projection `w_proj := h - (65/100) b^+ = Π_{cone(b^+, b^-)^∘}(h)`
satisfies:
1. Full-cone KKT optimality: `⟨b^+, w_proj⟩ = 0` and `⟨b^-, w_proj⟩ = -3003/4000 < 0`, implying
   `‖w_proj‖² ≤ ‖h - (c₁ b^+ + c₂ b^-)‖²` for ALL `c₁, c₂ ≥ 0`;
2. `‖w_proj‖² = 5775/10000 < g² / (g² + α²)`;
3. **BOTH** unit hidden vectors score strictly NEGATIVE on `w_proj`:
   `⟨G_+, w_proj⟩ = -369/20000 < 0` and `⟨G_-, w_proj⟩ = -3141/20000 < 0`! -/
theorem high_rank_cone_obstruction :
    let e0 : Fin 4 → ℝ := ![1, 0, 0, 0]
    let h  : Fin 4 → ℝ := ![0, 1, 0, 0]
    let z  : Fin 4 → ℝ := ![0, 0, 1, 0]
    let u  : Fin 4 → ℝ := ![0, 0, 0, 1]
    let g  : ℝ := 3 / 10
    let α  : ℝ := 12 / 100
    let q  : ℝ := Real.sqrt (3 / 8)
    let r  : ℝ := Real.sqrt (2239 / 2500)
    let G  : Bool → Fin 4 → ℝ := fun s => g • e0 + (bSign s * α) • h + (bSign s * r) • u
    let B  : Bool → Fin 4 → ℝ := fun s => (45 / 100 : ℝ) • e0 + (bSign s * (65 / 100)) • h + q • z
    let w_proj : Fin 4 → ℝ := h - (65 / 100 : ℝ) • B true
    (∀ s : Bool, dotR (G s) (G s) = 1) ∧
    (dotR (G true) (G false) = -41 / 50) ∧
    (∀ s : Bool, dotR (B s) (B s) = 1) ∧
    (dotR (B true) (B false) = 155 / 1000) ∧
    (∀ s1 s2 : Bool, 57 / 1000 ≤ dotR (B s1) (G s2)) ∧
    (dotR (B true) w_proj = 0 ∧ dotR (B false) w_proj = -3003 / 4000) ∧
    (∀ c1 c2 : ℝ, 0 ≤ c1 → 0 ≤ c2 →
      dotR w_proj w_proj ≤ dotR (h - (c1 • B true + c2 • B false)) (h - (c1 • B true + c2 • B false))) ∧
    (dotR w_proj w_proj = 5775 / 10000 ∧ dotR w_proj w_proj < g ^ 2 / (g ^ 2 + α ^ 2)) ∧
    (dotR (G true) w_proj = -369 / 20000 ∧ dotR (G false) w_proj = -3141 / 20000) := by
  intro e0 h z u g α q r G B w_proj
  have hq2 : q ^ 2 = 3 / 8 := Real.sq_sqrt (by norm_num)
  have hr2 : r ^ 2 = 2239 / 2500 := Real.sq_sqrt (by norm_num)
  have hdot4 : ∀ v1 v2 : Fin 4 → ℝ,
      dotR v1 v2 = v1 0 * v2 0 + v1 1 * v2 1 + v1 2 * v2 2 + v1 3 * v2 3 := fun v1 v2 => by
    dsimp [dotR]; rw [Fin.sum_univ_four]
  have hBt_w : dotR (B true) w_proj = 0 := by
    rw [hdot4]; simp [w_proj, B, e0, h, z, bSign]; linarith [hq2, sq q]
  have hBf_w : dotR (B false) w_proj = -3003 / 4000 := by
    rw [hdot4]; simp [w_proj, B, e0, h, z, bSign]; linarith [hq2, sq q]
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨hBt_w, hBf_w⟩, ?_, ?_, ?_⟩
  · intro s; rw [hdot4]; cases s <;>
      simp [G, e0, h, u, g, α, bSign] <;> nlinarith only [hr2]
  · rw [hdot4]; simp [G, e0, h, u, g, α, bSign]; linarith [hr2, sq r]
  · intro s; rw [hdot4]; cases s <;>
      simp [B, e0, h, z, bSign] <;> nlinarith only [hq2]
  · rw [hdot4]; simp [B, e0, h, z, bSign]; linarith [hq2, sq q]
  · intro s1 s2; rw [hdot4]; cases s1 <;> cases s2 <;>
      simp [B, G, e0, h, z, u, g, α, bSign] <;> norm_num
  · intro c1 c2 _ hc2
    let dvec : Fin 4 → ℝ := (65 / 100 - c1) • B true - c2 • B false
    have hsplit : h - (c1 • B true + c2 • B false) = w_proj + dvec := by
      ext i; dsimp [w_proj, dvec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hsplit, dotR_add_left, dotR_add_right, dotR_add_right]
    have hcross : dotR dvec w_proj = (3003 / 4000 : ℝ) * c2 := by
      dsimp [dvec]; rw [dotR_sub_left, dotR_smul_left, dotR_smul_left, hBt_w, hBf_w]; ring
    have hcomm : dotR w_proj dvec = dotR dvec w_proj := dotR_comm _ _
    have hdnn : 0 ≤ dotR dvec dvec := dotR_self_nonneg dvec
    linarith [mul_nonneg (show (0 : ℝ) ≤ 3003 / 4000 by norm_num) hc2]
  · constructor
    · rw [hdot4]; simp [w_proj, B, e0, h, z, bSign]; linarith [hq2, sq q]
    · rw [hdot4]; simp [w_proj, B, e0, h, z, g, α, bSign]; linarith [hq2, sq q]
  · constructor
    · rw [hdot4]; simp [w_proj, B, G, e0, h, z, u, g, α, bSign]; norm_num
    · rw [hdot4]; simp [w_proj, B, G, e0, h, z, u, g, α, bSign]; norm_num

end RhoFloor.Frontier.Track9
