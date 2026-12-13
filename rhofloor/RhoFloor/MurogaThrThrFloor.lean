module

public import RhoFloor.ForsterSignRankFloor
public import RhoFloor.SingleKeyForsterTC0Floor
public import RhoFloor.KaneWilliamsTC0Floor
public import RhoFloor.Secp384k1CurveFloor
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Muroga–Toda–Takasu–Hadamard Integer-Weight Rounding, Completely Unrestricted Depth-2 `TC⁰` (`THR_s ∘ THR`) Lower Bounds on `secp256k1` / `secp384k1`, and FKLMS Weighted Spectral Margin for Valid-Curve-Only Partial Functions

This module lifts depth-2 `TC⁰` lower bounds from integer-top `MAJ_s / THR_W ∘ LTF` circuits to
**completely unrestricted depth-2 `TC⁰` (`THR_s ∘ THR` = arbitrary unbounded real weights on BOTH
the bottom layer AND the top layer)** across four sections:

1. **Section 1 — Hadamard's Determinant Inequality & Sharp Exact Muroga–Toda–Takasu
   Integer-Weight Representation Theorem (`hadamard_det_le_prod_rowNorm`,
   `realLTF_exists_intLTF_hadamard`, `depth2Thr_to_intTop_muroga`):**
   * Proves Hadamard's Determinant Inequality `|A.det| ≤ ∏ i, √(∑ j, (A i j)^2)` for every real
     `m × m` matrix via row normalization, spectral decomposition of `B * Bᵀ`, and `λ ≤ exp(λ - 1)`.
   * Proves the sharp `{0, 1}`-with-all-ones-last-column Hadamard determinant bound
     `2^s · |A.det| ≤ (s + 1)^((s + 1)/2)` via the lower-triangular `{0, 1} → {-1, +1}` column
     transform.
   * Proves via finite-dimensional LP vertex extraction (pointed polyhedron + rank-increasing walk
     + Cramer's rule, zero external LP library) the sharp **Muroga–Toda–Takasu–Hadamard
     Integer-Weight Theorem (`realLTF_exists_intLTF_hadamard`)**: every arbitrary real-weight
     `RealLTF s` on `{0, 1}^s` is computed identically on ALL of `{0, 1}^s` by integer weights
     `w' : Fin s → ℤ` and threshold `θ' : ℤ` satisfying
     `|(w' j : ℝ)| ≤ (s + 1)^((s + 1)/2) / 2^s` (`(w' j).natAbs ≤ murogaCoordBound s`) and
     `∑ j, (w' j).natAbs ≤ murogaWeightBound s := s * (Nat.sqrt ((s + 1)^(s + 1)) / 2^s)`.
   * Proves monotonicity of `murogaCoordBound` and `murogaWeightBound` on all of `ℕ` and builds
     the universal master upgrades (`realThrOfLTF_to_intTop_muroga`, `depth2Thr_to_intTop_muroga`,
     `depth2Thr_gates_lower_of_weightSum_lower`, `realThrOfLTF_gates_lower_of_weightSum_lower`).

2. **Section 2 — Unconditional Completely Unrestricted `THR_s ∘ THR` Lower Bounds on `IP_n`,
   Bitcoin `secp256k1`, and All Five `secp384k1` Candidates:**
   * **General `IP_n` Asymptotic `Ω(n / log n)` (`ip_unrestricted_thrOfThr_omega_n_div_log_n`):**
     every unrestricted `Depth2ThrCircuit (n + n) s` computing `IP_n` (`n ≥ 1`) obeys
     `2^(n + 2s) ≤ (n + 2)^2 · s^2 · (s + 1)^(s + 1)`, `n ≤ (s + 5) · Nat.clog 2 (n + 2)`,
     `n · ln 2 ≤ (s + 5) · ln(n + 2)`, and `n / (3 ln(n + 2)) ≤ s` for all `n ≥ 64`.
   * **Split-Key Bitcoin `secp256k1` (`secp256k1_split_innerProd_unrestricted_thrOfThr_lower`):**
     every completely unrestricted `RealThrOfLTF s ShortKeys ShortKeys`,
     `Depth2ThrCircuit (255 + 255) s`, and compressed-key `Depth2ThrCircuit (257 + 257) s`
     computing `secpSplitInnerProd` requires **`58 ≤ s`** (and **`59 ≤ C.size`** for
     `TC0Circuit (257 + 257) 2`), via `2^119 < W` and `murogaWeightBound 57 ≤ 2^119`.
   * **Split-Key `secp384k1` (`secp384k1_split_innerProd_unrestricted_thrOfThr_lower`):**
     upgrading all five audited 384-bit candidates via `stairConst (2^383) ≤ 171` to `2^184 < W`,
     every completely unrestricted `RealThrOfLTF`, `Depth2ThrCircuit (383 + 383) s`, and
     `TC0Circuit (383 + 383) 2` computing `secp384k1SplitInnerProd c384` requires **`81 ≤ s`**
     (`82 ≤ C.size`)!
   * **Single-Key Bitcoin `secp256k1` `isValidSecpXBool`:**
     - **Unconditional right now (`secp256k1_isValidSecpX_unrestricted_thrOfThr_ge_3`):**
       via `murogaWeightBound 2 = 2 < 4` and `Low20`'s `4 ≤ W`, EVERY completely unrestricted
       `Depth2ThrCircuit 256 s` requires **`3 ≤ s`** (`4 ≤ C.size` for `TC0Circuit 256 2`).
     - **Wave 23 Ready-to-Wire Transfer (`secp256k1_isValidSecpX_unrestricted_thrOfThr_of_weightSum_gt_5M`
       & `secp256k1_isValidSecpX_unrestricted_thrOfThr_ge_16_of_weil_pv`):**
       any `5,000,000 < W_top` weight-sum floor (e.g. Wave 23 Lane A / unbalanced `(2^200, 2^55)`
       Weil + Pólya–Vinogradov) immediately forces **`16 ≤ s`** (`17 ≤ C.size`) for EVERY
       completely unrestricted `Depth2ThrCircuit 256 s` on ONE single 256-bit Bitcoin key!

3. **Section 3 — FKLMS Weighted Spectral Margin (`fklms_weighted_margin_le_opNorm`) &
   Valid-Curve-Only Partial-Function `THR_W ∘ RealLTF` / `THR_s ∘ THR` Bridge
   (`partial_valid_only_thrOfThr_floor`):**
   * Formalizes Forster–Krause–Lokam–Mubarakzjanov–Schmitt–Simon (2001) Weighted Spectral Margin
     for arbitrary real matrices `M` and probability distributions `p, q`:
     `γ · ∑_{(x,y) ∈ supp(M)} p_x q_y |M_{xy}| ≤ ‖diag(√p) · M · diag(√q)‖_op`.
   * Formalizes zero-padded partial sign matrices `partialSignMatrix V f` (`boolSign (f x y)` on
     valid points `V`, `0` on invalid don't-care points) and proves that agreement ONLY on `V`
     (with arbitrary don't-care outputs outside `V`) still enforces both exact bias-aware and pure
     operator-norm `THR_W ∘ RealLTF` and completely unrestricted `THR_s ∘ THR` lower bounds
     (`partial_thrOfLTF_weightSum_lower_trig_right`, `partial_valid_only_thrOfThr_floor`,
     `partial_valid_only_depth2Thr_lowBits_floor`).

4. **Section 4 — Master Unified Scorecard (`muroga_unrestricted_thrOfThr_master_scorecard`).**
-/

@[expose] public section

set_option maxRecDepth 65536

namespace RhoFloor.MurogaThrThrFloor

open scoped Matrix BigOperators
open RhoFloor.Secp256k1
open RhoFloor.CircuitDefs
open RhoFloor.AC0Floor
open RhoFloor.AC0ECBridge
open RhoFloor.RangeAvoidance
open RhoFloor.FormulaHittingFloor
open RhoFloor.GoldreichLevin
open RhoFloor.PTFFloor
open RhoFloor.MAJ3SpectralPush
open RhoFloor.CommunicationFloor
open RhoFloor.ForsterSignRankFloor
open RhoFloor.KaneWilliamsTC0Floor
open RhoFloor.SingleKeyMajTC0Floor
open RhoFloor.SingleKeyForsterTC0Floor
open RhoFloor.ShadowDimensionFloor
open RhoFloor.TC0FunnelFloor
open RhoFloor.Secp384k1CurveFloor

/-! ## Section 1: Hadamard's Determinant Inequality & Exact Muroga–Toda–Takasu Integer-Weight Theorem -/

/-! ### 1.1 Hadamard's Determinant Inequality -/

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

/-- Exact sharp per-coordinate Muroga–Toda–Takasu–Hadamard integer-weight ceiling on `s` Boolean
inputs: `⌊√((s + 1)^(s + 1)) / 2^s⌋`. -/
def murogaCoordBound (s : ℕ) : ℕ :=
  Nat.sqrt ((s + 1) ^ (s + 1)) / 2 ^ s

/-- Exact sharp `ℓ₁` weight-sum ceiling for ANY real-weight `RealLTF s` on `{0, 1}^s`:
`s * ⌊√((s + 1)^(s + 1)) / 2^s⌋`. -/
def murogaWeightBound (s : ℕ) : ℕ :=
  s * murogaCoordBound s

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

/-- Exact 2-bit corollary: EVERY arbitrary real-weight `RealLTF 2` on 2 Boolean bits admits exact
`{-1, 0, +1}` integer weights with `∑ |w'_j| ≤ 2`. -/
theorem realLTF_two_exists_intLTF_weightSum_le_2 (g : RealLTF 2) :
    ∃ (w' : Fin 2 → ℤ) (θ' : ℤ),
      (∀ x : Cube 2, evalLTF w' θ' x = g.eval x) ∧
      (∀ j : Fin 2, (w' j).natAbs ≤ 1) ∧
      (∑ j : Fin 2, (w' j).natAbs ≤ 2) := by
  obtain ⟨w', θ', hev, hcoord, hsum⟩ := realLTF_exists_intLTF_muroga g
  rw [murogaCoordBound_two] at hcoord
  rw [murogaWeightBound_two] at hsum
  exact ⟨w', θ', hev, hcoord, hsum⟩

/-! ### 1.4 Unrestricted Bipartite `RealThrOfLTF` & Universal Master Muroga Upgrades -/

/-- Completely unrestricted bipartite depth-2 `THR_s ∘ LTF` circuit: arbitrary real weights on BOTH
the `s` bottom `SeparableLTF X Y` gates AND the top `RealLTF s` gate. -/
structure RealThrOfLTF (s : ℕ) (X Y : Type*) where
  gates : Fin s → SeparableLTF X Y
  top : RealLTF s

namespace RealThrOfLTF

noncomputable def eval {s : ℕ} {X Y : Type*} (C : RealThrOfLTF s X Y) (x : X) (y : Y) : Bool :=
  C.top.eval (fun j => (C.gates j).eval x y)

def comap {s : ℕ} {X Y X' Y' : Type*} (C : RealThrOfLTF s X Y) (fX : X' → X) (fY : Y' → Y) :
    RealThrOfLTF s X' Y' where
  gates j := (C.gates j).comap fX fY
  top := C.top

@[simp] theorem eval_comap {s : ℕ} {X Y X' Y' : Type*} (C : RealThrOfLTF s X Y)
    (fX : X' → X) (fY : Y' → Y) (x' : X') (y' : Y') :
    (C.comap fX fY).eval x' y' = C.eval (fX x') (fY y') := rfl

/-- Embed any concrete `RealLTF (n + m)` on `Cube (n + m)` as a `SeparableLTF (Cube n) (Cube m)`
across `Fin.append`. -/
def realLTFToSeparableAppend {n m : ℕ} (g : RealLTF (n + m)) : SeparableLTF (Cube n) (Cube m) where
  a x := ∑ i : Fin n, if x i then g.w (Fin.castAdd m i) else 0
  b y := ∑ j : Fin m, if y j then g.w (Fin.natAdd n j) else 0
  θ := g.θ

theorem realLTFToSeparableAppend_eval {n m : ℕ} (g : RealLTF (n + m)) (x : Cube n) (y : Cube m) :
    (realLTFToSeparableAppend g).eval x y = g.eval (Fin.append x y) := by
  classical
  unfold SeparableLTF.eval realLTFToSeparableAppend RealLTF.eval linSum
  refine decide_eq_decide.mpr (iff_of_eq (congrArg (g.θ ≤ ·) ?_))
  dsimp only
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => by simp [Fin.append_left]
  · refine Finset.sum_congr rfl fun j _ => by simp [Fin.append_right]

/-- Lossless embedding of ANY unrestricted `Depth2ThrCircuit (n + m) s` into
`RealThrOfLTF s (Cube n) (Cube m)` across `Fin.append`. -/
def ofDepth2ThrAppend {n m s : ℕ} (C : Depth2ThrCircuit (n + m) s) :
    RealThrOfLTF s (Cube n) (Cube m) where
  gates j := realLTFToSeparableAppend (C.bottom j)
  top := C.top

theorem ofDepth2ThrAppend_eval {n m s : ℕ} (C : Depth2ThrCircuit (n + m) s)
    (x : Cube n) (y : Cube m) :
    (ofDepth2ThrAppend C).eval x y = C.eval (Fin.append x y) := by
  unfold RealThrOfLTF.eval ofDepth2ThrAppend Depth2ThrCircuit.eval
  congr 1
  funext j
  exact realLTFToSeparableAppend_eval (C.bottom j) x y

/-- Lossless embedding of ANY single-input unrestricted `Depth2ThrCircuit n s` across any low-bits
split `splitLowBits a b n hi`. -/
def ofDepth2ThrLowBits {n s : ℕ} (a b hi : ℕ) (C : Depth2ThrCircuit n s) :
    RealThrOfLTF s (Fin (2 ^ a)) (Fin (2 ^ b)) where
  gates j := realLTFToSeparableLowBits a b hi (C.bottom j)
  top := C.top

theorem ofDepth2ThrLowBits_eval {n s : ℕ} (a b hi : ℕ) (C : Depth2ThrCircuit n s)
    (u : Fin (2 ^ a)) (v : Fin (2 ^ b)) :
    (ofDepth2ThrLowBits a b hi C).eval u v = C.eval (splitLowBits a b n hi u v) := by
  unfold RealThrOfLTF.eval ofDepth2ThrLowBits Depth2ThrCircuit.eval
  congr 1
  funext j
  exact realLTFToSeparableLowBits_eval a b hi (C.bottom j) u v

end RealThrOfLTF

/-- **Master Bipartite Muroga Upgrade (`realThrOfLTF_to_intTop_muroga`):**
Every completely unrestricted `RealThrOfLTF s X Y` (arbitrary real weights on BOTH layers) is
functionally equivalent on ALL of `X × Y` to an integer-top `ThrOfLTF s X Y` with the exact same
bottom gates and `T.weightSum ≤ murogaWeightBound s`. -/
theorem realThrOfLTF_to_intTop_muroga {s : ℕ} {X Y : Type*} (C : RealThrOfLTF s X Y) :
    ∃ T : ThrOfLTF s X Y,
      T.gates = C.gates ∧
      T.weightSum ≤ murogaWeightBound s ∧
      ∀ x y, T.eval x y = C.eval x y := by
  obtain ⟨w', θ', hev, _, hsum⟩ := realLTF_exists_intLTF_muroga C.top
  let T : ThrOfLTF s X Y := { gates := C.gates, weights := w', threshold := θ' }
  refine ⟨T, rfl, hsum, fun x y => ?_⟩
  simpa [T, ThrOfLTF.eval, evalLTF, RealThrOfLTF.eval] using hev (fun j => (C.gates j).eval x y)

/-- **Master Single-Input Muroga Upgrade (`depth2Thr_to_intTop_muroga`):**
Every completely unrestricted `Depth2ThrCircuit n s` (arbitrary real weights on BOTH layers) is
functionally equivalent on ALL of `Cube n` to an integer-top `THR_W ∘ RealLTF` with the exact same
bottom gates and `∑ j, (wTop j).natAbs ≤ murogaWeightBound s`. -/
theorem depth2Thr_to_intTop_muroga {n s : ℕ} (C : Depth2ThrCircuit n s) :
    ∃ (wTop : Fin s → ℤ) (θTop : ℤ),
      (∑ j : Fin s, (wTop j).natAbs ≤ murogaWeightBound s) ∧
      ∀ x : Cube n, evalLTF wTop θTop (fun j => (C.bottom j).eval x) = C.eval x := by
  obtain ⟨w', θ', hev, _, hsum⟩ := realLTF_exists_intLTF_muroga C.top
  exact ⟨w', θ', hsum, fun x => hev (fun j => (C.bottom j).eval x)⟩

/-- **Universal Single-Input Weight-Sum → Unrestricted `THR_s ∘ THR` Gate Transfer:**
Any integer-top weight-sum lower bound `W_min < ∑ |wTop_j|` automatically yields
`W_min < murogaWeightBound s` (and `s₀ + 1 ≤ s` whenever `murogaWeightBound s₀ ≤ W_min`) for EVERY
completely unrestricted `Depth2ThrCircuit n s`! -/
theorem depth2Thr_gates_lower_of_weightSum_lower {n s W_min : ℕ}
    (P : Cube n → Prop) (f : Cube n → Bool)
    (hFloor : ∀ (g : Fin s → RealLTF n) (wTop : Fin s → ℤ) (θTop : ℤ),
      (∀ x, P x → evalLTF wTop θTop (fun j => (g j).eval x) = f x) →
      W_min < ∑ j : Fin s, (wTop j).natAbs)
    (C : Depth2ThrCircuit n s)
    (hC : ∀ x, P x → C.eval x = f x) :
    W_min < murogaWeightBound s := by
  obtain ⟨wTop, θTop, hsum, hev⟩ := depth2Thr_to_intTop_muroga C
  have hlt : W_min < ∑ j : Fin s, (wTop j).natAbs :=
    hFloor C.bottom wTop θTop fun x hx => (hev x).trans (hC x hx)
  exact lt_of_lt_of_le hlt hsum

/-- **Universal Bipartite Weight-Sum → Unrestricted `THR_s ∘ THR` Gate Transfer:** -/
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

/-! ## Section 2: Unconditional Completely Unrestricted `THR_s ∘ THR` Lower Bounds on `IP_n`, Bitcoin `secp256k1` & `secp384k1` -/

/-! ### 2.1 Asymptotic `Ω(n / log n)` Unrestricted `THR_s ∘ THR` Lower Bound on `IP_n` (`L-clb-026`) -/

/-- Exact non-asymptotic unrestricted `RealThrOfLTF` inequality on `IP_n` (`n ≥ 1`):
`1 ≤ s`, `2^(n / 2) ≤ murogaWeightBound s * (n + 1)`, and
`2^(n + 2s) ≤ (n + 2)^2 · s^2 · (s + 1)^(s + 1)`. -/
theorem ip_unrestricted_realThrOfLTF_exact {s n : ℕ} (hn : 1 ≤ n)
    (C : RealThrOfLTF s (Cube n) (Cube n))
    (hC : ∀ x y, C.eval x y = innerProdMod2 x y) :
    1 ≤ s ∧
    2 ^ (n / 2) ≤ murogaWeightBound s * (n + 1) ∧
    2 ^ (n + 2 * s) ≤ (n + 2) ^ 2 * s ^ 2 * (s + 1) ^ (s + 1) := by
  obtain ⟨T, _, hW_le, hTev⟩ := realThrOfLTF_to_intTop_muroga C
  have hTcomp : ∀ x y, T.eval x y = innerProdMod2 x y := fun x y => (hTev x y).trans (hC x y)
  have hexp := (ip_thr_ltf_exp_lower hn T hTcomp).1
  have hmw : 2 ^ (n / 2) ≤ murogaWeightBound s * (n + 1) :=
    hexp.trans (Nat.mul_le_mul_right (n + 1) hW_le)
  have hs_pos : 1 ≤ s := by
    by_contra h0
    have hs0 : s = 0 := by omega
    subst hs0
    rw [murogaWeightBound_zero, zero_mul] at hmw
    have hpos : 0 < 2 ^ (n / 2) := Nat.two_pow_pos _
    omega
  have hexact := ip_thr_ltf_exact_ineq hn T hTcomp
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ n) := by
    refine Real.le_sqrt_of_sq_le ?_
    simpa using (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) : (1 : ℝ) ≤ (2 : ℝ) ^ n)
  have hW_nn : (0 : ℝ) ≤ (T.weightSum : ℝ) := Nat.cast_nonneg _
  have hmul_le : (2 : ℝ) ^ n ≤ (T.weightSum : ℝ) * ((n : ℝ) + 2) * Real.sqrt ((2 : ℝ) ^ n) := by
    have h1 : ((n : ℝ) + 1) * Real.sqrt ((2 : ℝ) ^ n) + 1 ≤
        ((n : ℝ) + 2) * Real.sqrt ((2 : ℝ) ^ n) := by linarith
    have h2 : (T.weightSum : ℝ) * (((n : ℝ) + 1) * Real.sqrt ((2 : ℝ) ^ n) + 1) ≤
        (T.weightSum : ℝ) * (((n : ℝ) + 2) * Real.sqrt ((2 : ℝ) ^ n)) :=
      mul_le_mul_of_nonneg_left h1 hW_nn
    linarith
  have hsqrt_pos : 0 < Real.sqrt ((2 : ℝ) ^ n) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt_le : Real.sqrt ((2 : ℝ) ^ n) ≤ (T.weightSum : ℝ) * ((n : ℝ) + 2) := by
    have hrew : Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt ((2 : ℝ) ^ n) ≤
        ((T.weightSum : ℝ) * ((n : ℝ) + 2)) * Real.sqrt ((2 : ℝ) ^ n) := by
      rwa [Real.mul_self_sqrt (by positivity)]
    exact le_of_mul_le_mul_right hrew hsqrt_pos
  have h2n_le_R : (2 : ℝ) ^ n ≤ ((T.weightSum : ℝ) * ((n : ℝ) + 2)) ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have h2n_le_nat : 2 ^ n ≤ (n + 2) ^ 2 * T.weightSum ^ 2 := by
    have hR : ((2 ^ n : ℕ) : ℝ) ≤ (((n + 2) ^ 2 * T.weightSum ^ 2 : ℕ) : ℝ) := by
      push_cast
      linarith [show ((T.weightSum : ℝ) * ((n : ℝ) + 2)) ^ 2 = ((n : ℝ) + 2) ^ 2 * (T.weightSum : ℝ) ^ 2 by ring]
    exact_mod_cast hR
  have hpow_nat : 2 ^ (n + 2 * s) ≤ (n + 2) ^ 2 * s ^ 2 * (s + 1) ^ (s + 1) := by
    have h4 : 2 ^ (2 * s) = 4 ^ s := by rw [pow_mul]; norm_num
    have hmw_sq := murogaWeightBound_sq_mul_four_pow_le s
    have hW_sq : T.weightSum ^ 2 ≤ (murogaWeightBound s) ^ 2 := Nat.pow_le_pow_left hW_le 2
    calc 2 ^ (n + 2 * s)
        = 2 ^ n * 4 ^ s := by rw [pow_add, h4]
      _ ≤ ((n + 2) ^ 2 * T.weightSum ^ 2) * 4 ^ s := Nat.mul_le_mul_right (4 ^ s) h2n_le_nat
      _ ≤ ((n + 2) ^ 2 * (murogaWeightBound s) ^ 2) * 4 ^ s :=
          Nat.mul_le_mul_right (4 ^ s) (Nat.mul_le_mul_left _ hW_sq)
      _ = (n + 2) ^ 2 * ((murogaWeightBound s) ^ 2 * 4 ^ s) := by ring
      _ ≤ (n + 2) ^ 2 * (s ^ 2 * (s + 1) ^ (s + 1)) := Nat.mul_le_mul_left _ hmw_sq
      _ = (n + 2) ^ 2 * s ^ 2 * (s + 1) ^ (s + 1) := by ring
  exact ⟨hs_pos, hmw, hpow_nat⟩

/-- **Unconditional `Ω(n / log n)` Lower Bound for Completely Unrestricted Depth-2 `TC⁰`
(`THR_s ∘ THR`) on `IP_n` (matching `pequalnp.com` `L-clb-026`):**
For EVERY `n ≥ 1` and EVERY completely unrestricted `Depth2ThrCircuit (n + n) s` (arbitrary real
weights on BOTH the bottom layer AND the top layer) computing `innerProdMod2 x y` on `Fin.append x y`:
1. `1 ≤ s`,
2. `2^(n + 2s) ≤ (n + 2)^2 · s^2 · (s + 1)^(s + 1)`,
3. `n ≤ (s + 5) · Nat.clog 2 (n + 2)`,
4. `(n : ℝ) · Real.log 2 ≤ ((s : ℝ) + 5) · Real.log ((n : ℝ) + 2)`,
5. For every `n ≥ 64`: `(n : ℝ) / (3 · Real.log ((n : ℝ) + 2)) ≤ (s : ℝ)`. -/
theorem ip_unrestricted_thrOfThr_omega_n_div_log_n {s n : ℕ} (hn : 1 ≤ n)
    (C : Depth2ThrCircuit (n + n) s)
    (hC : ∀ x y : Cube n, C.eval (Fin.append x y) = innerProdMod2 x y) :
    1 ≤ s ∧
    2 ^ (n + 2 * s) ≤ (n + 2) ^ 2 * s ^ 2 * (s + 1) ^ (s + 1) ∧
    n ≤ (s + 5) * Nat.clog 2 (n + 2) ∧
    (n : ℝ) * Real.log 2 ≤ ((s : ℝ) + 5) * Real.log ((n : ℝ) + 2) ∧
    (64 ≤ n → (n : ℝ) / (3 * Real.log ((n : ℝ) + 2)) ≤ (s : ℝ)) := by
  let R := RealThrOfLTF.ofDepth2ThrAppend C
  have hR : ∀ x y : Cube n, R.eval x y = innerProdMod2 x y := fun x y => by
    rw [RealThrOfLTF.ofDepth2ThrAppend_eval]; exact hC x y
  obtain ⟨hs_pos, _, hpow⟩ := ip_unrestricted_realThrOfLTF_exact hn R hR
  have hclog : n ≤ (s + 5) * Nat.clog 2 (n + 2) := by
    let L := Nat.clog 2 (n + 2)
    have hL_ge : 2 ≤ L := by
      have h3 : 2 ^ 1 < n + 2 := by omega
      have hlt : 1 < Nat.clog 2 (n + 2) := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr h3
      omega
    by_cases hsn : n + 2 ≤ s + 1
    · calc n ≤ s + 5 := by omega
        _ ≤ (s + 5) * L := Nat.le_mul_of_pos_right _ (by omega)
    · have hs1 : s + 1 ≤ n + 2 := by omega
      have hn2 : n + 2 ≤ 2 ^ L := Nat.le_pow_clog (by decide : 1 < 2) (n + 2)
      have hs_le : s ≤ 2 ^ L := le_trans (by omega) hn2
      have hs1_le : s + 1 ≤ 2 ^ L := le_trans hs1 hn2
      have h2n : 2 ^ n ≤ 2 ^ ((s + 5) * L) := by
        calc 2 ^ n
            ≤ 2 ^ (n + 2 * s) := Nat.pow_le_pow_right (by decide) (by omega)
          _ ≤ (n + 2) ^ 2 * s ^ 2 * (s + 1) ^ (s + 1) := hpow
          _ ≤ (2 ^ L) ^ 2 * (2 ^ L) ^ 2 * (2 ^ L) ^ (s + 1) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hn2 2) (Nat.pow_le_pow_left hs_le 2))
                (Nat.pow_le_pow_left hs1_le (s + 1))
          _ = 2 ^ ((s + 5) * L) := by
              simp only [← pow_mul, ← pow_add]
              congr 1; ring
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2n
  have hlog : (n : ℝ) * Real.log 2 ≤ ((s : ℝ) + 5) * Real.log ((n : ℝ) + 2) := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hn1_R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlogn_ge : Real.log 2 ≤ Real.log ((n : ℝ) + 2) :=
      Real.log_le_log (by norm_num) (by linarith)
    by_cases hsn : n + 2 ≤ s + 1
    · have hle_ns : (n : ℝ) ≤ (s : ℝ) + 5 := by exact_mod_cast (show n ≤ s + 5 by omega)
      exact mul_le_mul hle_ns hlogn_ge hlog2_pos.le (by positivity)
    · have hs1 : (s : ℝ) + 1 ≤ (n : ℝ) + 2 := by exact_mod_cast (show s + 1 ≤ n + 2 by omega)
      have hs_le : (s : ℝ) ≤ (n : ℝ) + 2 := by linarith
      have hs_pos_R : (0 : ℝ) < s := Nat.cast_pos.mpr hs_pos
      have hpow_R : (2 : ℝ) ^ n ≤ ((n : ℝ) + 2) ^ 2 * (s : ℝ) ^ 2 * ((s : ℝ) + 1) ^ (s + 1) := by
        have h1 : 2 ^ n ≤ (n + 2) ^ 2 * s ^ 2 * (s + 1) ^ (s + 1) :=
          (Nat.pow_le_pow_right (by decide) (by omega : n ≤ n + 2 * s)).trans hpow
        exact_mod_cast h1
      have hrhs_le : ((n : ℝ) + 2) ^ 2 * (s : ℝ) ^ 2 * ((s : ℝ) + 1) ^ (s + 1) ≤
          ((n : ℝ) + 2) ^ (s + 5) := by
        calc ((n : ℝ) + 2) ^ 2 * (s : ℝ) ^ 2 * ((s : ℝ) + 1) ^ (s + 1)
            ≤ ((n : ℝ) + 2) ^ 2 * ((n : ℝ) + 2) ^ 2 * ((n : ℝ) + 2) ^ (s + 1) :=
              mul_le_mul
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs_pos_R.le hs_le 2) (by positivity))
                (pow_le_pow_left₀ (by positivity) hs1 (s + 1))
                (by positivity) (by positivity)
          _ = ((n : ℝ) + 2) ^ (s + 5) := by
              rw [← pow_add, ← pow_add]; congr 1; omega
      have hlog_le := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ n) (hpow_R.trans hrhs_le)
      rw [Real.log_pow, Real.log_pow] at hlog_le
      push_cast at hlog_le
      exact hlog_le
  refine ⟨hs_pos, hpow, hclog, hlog, fun hn64 => ?_⟩
  have hn_R : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn64
  have hlogn_pos : 0 < Real.log ((n : ℝ) + 2) := Real.log_pos (by linarith)
  have hlog_ub : Real.log ((n : ℝ) + 2) ≤ 6 * Real.log 2 + ((n : ℝ) + 2) / 64 - 1 := by
    have hdiv : ((n : ℝ) + 2) = 64 * (((n : ℝ) + 2) / 64) := by ring
    have h64 : (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) := by norm_num
    have htang : Real.log (((n : ℝ) + 2) / 64) ≤ ((n : ℝ) + 2) / 64 - 1 :=
      Real.log_le_sub_one_of_pos (by linarith)
    calc Real.log ((n : ℝ) + 2)
        = Real.log (64 * (((n : ℝ) + 2) / 64)) := by rw [← hdiv]
      _ = Real.log 64 + Real.log (((n : ℝ) + 2) / 64) :=
          Real.log_mul (by norm_num) (by linarith)
      _ = 6 * Real.log 2 + Real.log (((n : ℝ) + 2) / 64) := by rw [h64, Real.log_pow]; norm_num
      _ ≤ 6 * Real.log 2 + (((n : ℝ) + 2) / 64 - 1) := by linarith
      _ = 6 * Real.log 2 + ((n : ℝ) + 2) / 64 - 1 := by ring
  have hlog2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have h5log : 5 * Real.log ((n : ℝ) + 2) ≤ (n : ℝ) * (Real.log 2 - 1 / 3) := by
    nlinarith
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 3 * Real.log ((n : ℝ) + 2))]
  nlinarith

/-! ### 2.2 Concrete Split-Key Bitcoin `secp256k1` Unrestricted `THR_s ∘ THR` Lower Bound (`58 ≤ s`!) -/

/-- Machine-checked Muroga ceiling at `s = 57`: `murogaWeightBound 57 ≤ 2 ^ 119`. -/
theorem murogaWeightBound_57_le_2pow119 : murogaWeightBound 57 ≤ 2 ^ 119 :=
  murogaWeightBound_le_of_pow_lt (K := 11659894699867683095647430353336355)
    (by decide) (by decide)

/-- **Bitcoin `secp256k1` Split-Key Unrestricted `RealThrOfLTF` Lower Bound (`58 ≤ s`):**
Every completely unrestricted bipartite depth-2 `THR_s ∘ LTF` circuit (arbitrary real weights on
BOTH the bottom separable `LTF` gates AND the top `RealLTF s` gate!) computing Bitcoin's split-key
inner product `secpSplitInnerProd` requires at least **`58`** bottom threshold gates. -/
theorem secp256k1_split_innerProd_realThrOfLTF_ge_58 {s : ℕ}
    (C : RealThrOfLTF s ShortKeys ShortKeys)
    (hC : ∀ P Q, C.eval P Q = secpSplitInnerProd P Q) :
    58 ≤ s := by
  have hgt : 2 ^ 119 < murogaWeightBound s :=
    realThrOfLTF_gates_lower_of_weightSum_lower (fun _ _ => True) secpSplitInnerProd
      (fun T hT => secp256k1_split_innerProd_thr_ltf_gt_2pow119 T fun P Q => hT P Q trivial)
      C fun P Q _ => hC P Q
  exact succ_le_of_murogaWeightBound_gt hgt murogaWeightBound_57_le_2pow119

/-- **Unconditional Bitcoin `secp256k1` Completely Unrestricted Depth-2 `TC⁰` (`THR_s ∘ THR`)
Lower Bound (`58 ≤ s`!):**
1. Every completely unrestricted `Depth2ThrCircuit (255 + 255) s` (arbitrary real weights on BOTH
   layers!) computing `secpSplitInnerProd (shortKeyEquiv x) (shortKeyEquiv y)` on `Fin.append x y`
   requires **`58 ≤ s`**.
2. Every completely unrestricted `Depth2ThrCircuit (257 + 257) s` acting directly on compressed
   Bitcoin public keys `(encodeCompressedSecpPoint P.val, encodeCompressedSecpPoint Q.val)`
   computing `secpSplitInnerProd P Q` requires **`58 ≤ s`**.
3. Every `RangeAvoidance.TC0Circuit (257 + 257) 2` computing `secpSplitInnerProd` on compressed
   Bitcoin public keys requires **`59 ≤ C.size`** (`58` bottom gates + `1` top gate). -/
theorem secp256k1_split_innerProd_unrestricted_thrOfThr_lower :
    (∀ (s : ℕ) (C : Depth2ThrCircuit (255 + 255) s),
      (∀ x y : Cube 255, C.eval (Fin.append x y) =
        secpSplitInnerProd (shortKeyEquiv x) (shortKeyEquiv y)) →
      58 ≤ s) ∧
    (∀ (s : ℕ) (C : Depth2ThrCircuit (257 + 257) s),
      (∀ P Q : ShortKeys,
        C.eval (Fin.append (encodeCompressedSecpPoint P.val) (encodeCompressedSecpPoint Q.val)) =
          secpSplitInnerProd P Q) →
      58 ≤ s) ∧
    (∀ (C : TC0Circuit (257 + 257) 2),
      (∀ P Q : ShortKeys,
        C.eval (Fin.append (encodeCompressedSecpPoint P.val) (encodeCompressedSecpPoint Q.val)) =
          secpSplitInnerProd P Q) →
      59 ≤ C.size) := by
  have hcompressed : ∀ (s : ℕ) (C : Depth2ThrCircuit (257 + 257) s),
      (∀ P Q : ShortKeys,
        C.eval (Fin.append (encodeCompressedSecpPoint P.val) (encodeCompressedSecpPoint Q.val)) =
          secpSplitInnerProd P Q) →
      58 ≤ s := by
    intro s C hC
    let R : RealThrOfLTF s ShortKeys ShortKeys :=
      (RealThrOfLTF.ofDepth2ThrAppend C).comap
        (fun P : ShortKeys => encodeCompressedSecpPoint P.val)
        (fun Q : ShortKeys => encodeCompressedSecpPoint Q.val)
    refine secp256k1_split_innerProd_realThrOfLTF_ge_58 R fun P Q => ?_
    rw [RealThrOfLTF.eval_comap, RealThrOfLTF.ofDepth2ThrAppend_eval]
    exact hC P Q
  refine ⟨?_, hcompressed, ?_⟩
  · intro s C hC
    let R : RealThrOfLTF s ShortKeys ShortKeys :=
      (RealThrOfLTF.ofDepth2ThrAppend C).comap shortKeyEquiv.symm shortKeyEquiv.symm
    refine secp256k1_split_innerProd_realThrOfLTF_ge_58 R fun P Q => ?_
    rw [RealThrOfLTF.eval_comap, RealThrOfLTF.ofDepth2ThrAppend_eval,
      hC (shortKeyEquiv.symm P) (shortKeyEquiv.symm Q),
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  · intro C hC
    obtain ⟨D, _, hDev⟩ := tc0Circuit_depth2_to_depth2Thr C
    have h58 : 58 ≤ C.size - 1 := hcompressed (C.size - 1) D fun P Q => (hDev _).trans (hC P Q)
    omega

/-! ### 2.3 Concrete Split-Key `secp384k1` Unrestricted `THR_s ∘ THR` Lower Bound (`81 ≤ s` Across All 5 Candidates!) -/

/-- Sharp odd-harmonic staircase constant bound at `m = 2^383`: `stairConst (2^383) ≤ 171`. -/
theorem stairConst_2pow383_le : stairConst (2 ^ 383) ≤ 171 := by
  have h := stairConst_two_pow_le 383 (by decide)
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h4pi : 4 / Real.pi ≤ 4 / 3.1415 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi_lo.le
  have hnn : 0 ≤ (1 : ℝ) + (1 / 2 : ℝ) * ((383 - 1 : ℕ) : ℝ) * Real.log 2 := by
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  have hinner : (1 : ℝ) + (1 / 2 : ℝ) * ((383 - 1 : ℕ) : ℝ) * Real.log 2 ≤
      1 + (1 / 2 : ℝ) * 382 * 0.6931471808 := by
    have h382 : ((383 - 1 : ℕ) : ℝ) = 382 := by norm_num
    rw [h382]; linarith
  have hprod := mul_le_mul h4pi hinner hnn (by norm_num)
  calc stairConst (2 ^ 383)
      ≤ (4 / Real.pi) * (1 + (1 / 2 : ℝ) * ((383 - 1 : ℕ) : ℝ) * Real.log 2) + Real.pi / 14 := h
    _ ≤ (4 / 3.1415 : ℝ) * (1 + (1 / 2 : ℝ) * 382 * 0.6931471808) + 3.1416 / 14 := by linarith
    _ ≤ 171 := by norm_num

/-- Nonnegativity of `stairConst m` for every `m : ℕ`. -/
private theorem stairConst_nonneg (m : ℕ) : 0 ≤ stairConst m := by
  unfold stairConst
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun r hr => ?_)
  have hlt : r < m := Finset.mem_range.mp hr
  have hsin : 0 < Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (m : ℝ))) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      positivity
    · have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have hr' : (2 * (r : ℝ) + 1) < 2 * (m : ℝ) := by
        exact_mod_cast (show 2 * r + 1 < 2 * m by omega)
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
  exact (one_div_pos.mpr hsin).le

/-- Sharp trigonometric `THR_W ∘ LTF` upgrade on `IP_383`: `2^184 < C.weightSum` (improving
`TC0FunnelFloor`'s `2^182 < W` by `4×` via `stairConst (2^383) ≤ 171`). -/
theorem ip383_thr_ltf_gt_2pow184 {s : ℕ}
    (C : ThrOfLTF s (Cube 383) (Cube 383))
    (hC : ∀ x y, C.eval x y = innerProdMod2 x y) :
    2 ^ 184 < C.weightSum := by
  have htrue : ∃ x₁ y₁ : Cube 383, innerProdMod2 x₁ y₁ = true := by
    let e₀ : Cube 383 := basisVec ⟨0, by decide⟩
    refine ⟨e₀, e₀, ?_⟩
    have hfilt : (Finset.univ.filter fun i : Fin 383 => (e₀ i && e₀ i) = true) =
        {⟨0, by decide⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        e₀, basisVec, Bool.and_self, decide_eq_true_eq]
    unfold innerProdMod2
    rw [hfilt, Finset.card_singleton]; rfl
  have hfalse : ∃ x₀ y₀ : Cube 383, innerProdMod2 x₀ y₀ = false :=
    ⟨fun _ => false, fun _ => false, by simp [innerProdMod2]⟩
  have hsum_ip : (∑ x : Cube 383, ∑ y : Cube 383, (boolSign (innerProdMod2 x y) : ℝ)) =
      (2 : ℝ) ^ 383 := by
    have h1 : ∀ x : Cube 383, (∑ y : Cube 383, (boolSign (innerProdMod2 x y) : ℝ)) =
        if x = fun _ => false then (2 : ℝ) ^ 383 else 0 := fun x => by
      have hterm : ∀ y : Cube 383, (boolSign (innerProdMod2 x y) : ℝ) = (walshChar x y : ℝ) :=
        fun y => by rw [walshChar_eq_boolSign]
      simp_rw [hterm]
      rw [← Int.cast_sum, sum_walshChar]
      split_ifs
      · rw [Int.cast_pow, Int.cast_ofNat]
      · simp
    simp_rw [h1]; simp
  have htrig := thrOfLTF_weightSum_lower_trig C (innerProdMod2 (m := 383))
    (Real.sqrt ((2 : ℝ) ^ 383)) (ipMatrix_hasOpNormLe 383) hC htrue hfalse
  have hcard : Fintype.card (Cube 383) = 2 ^ 383 := by
    unfold Cube; rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [hcard, hsum_ip, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 383)] at htrig
  have hcast383 : ((2 ^ 383 : ℕ) : ℝ) = (2 : ℝ) ^ 383 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  rw [hcast383, Real.sqrt_mul_self (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 383)] at htrig
  have hpos : (0 : ℝ) < (2 : ℝ) ^ 383 := by positivity
  have hdiv : ((2 : ℝ) ^ 383 + 1) * (2 : ℝ) ^ 383 ≤
      ((C.weightSum : ℝ) * (stairConst (2 ^ 383) * Real.sqrt ((2 : ℝ) ^ 383) + 1)) *
        (2 : ℝ) ^ 383 := by
    have h1 : ((2 : ℝ) ^ 383 + 1) * (2 : ℝ) ^ 383 =
        (2 : ℝ) ^ 383 * (2 : ℝ) ^ 383 + (2 : ℝ) ^ 383 := by rw [add_mul, one_mul]
    have h2 : ((C.weightSum : ℝ) * (stairConst (2 ^ 383) * Real.sqrt ((2 : ℝ) ^ 383) + 1)) *
          (2 : ℝ) ^ 383 =
        (((C.weightSum : ℝ) - 1) * (2 : ℝ) ^ 383 +
          (C.weightSum : ℝ) * stairConst (2 ^ 383) * Real.sqrt ((2 : ℝ) ^ 383) * (2 : ℝ) ^ 383) +
        (2 : ℝ) ^ 383 := by
      generalize (2 : ℝ) ^ 383 = P
      ring
    rw [h1, h2]
    exact add_le_add htrig le_rfl
  have hineq : (2 : ℝ) ^ 383 + 1 ≤
      (C.weightSum : ℝ) * (stairConst (2 ^ 383) * Real.sqrt ((2 : ℝ) ^ 383) + 1) :=
    le_of_mul_le_mul_right hdiv hpos
  have hsqrt_lt : Real.sqrt ((2 : ℝ) ^ 383) < (142 / 100 : ℝ) * (2 : ℝ) ^ 191 := by
    rw [Real.sqrt_lt' (by positivity)]
    have hpow : (2 : ℝ) ^ 383 = 2 * ((2 : ℝ) ^ 191) ^ 2 := by
      rw [← pow_mul, ← pow_succ']
    have hpos2 : (0 : ℝ) < ((2 : ℝ) ^ 191) ^ 2 := by positivity
    rw [hpow, mul_pow]
    have h142 : (2 : ℝ) < (142 / 100 : ℝ) ^ 2 := by norm_num
    exact mul_lt_mul_of_pos_right h142 hpos2
  by_contra hle
  have hW_le : (C.weightSum : ℝ) ≤ (2 : ℝ) ^ 184 := by exact_mod_cast (not_lt.mp hle)
  have hsc : stairConst (2 ^ 383) ≤ 171 := stairConst_2pow383_le
  have hsc_nn : 0 ≤ stairConst (2 ^ 383) := stairConst_nonneg (2 ^ 383)
  have hprod : stairConst (2 ^ 383) * Real.sqrt ((2 : ℝ) ^ 383) ≤
      171 * ((142 / 100 : ℝ) * (2 : ℝ) ^ 191) :=
    mul_le_mul hsc hsqrt_lt.le (Real.sqrt_nonneg _) (by norm_num)
  have htot : (C.weightSum : ℝ) * (stairConst (2 ^ 383) * Real.sqrt ((2 : ℝ) ^ 383) + 1) ≤
      (2 : ℝ) ^ 184 * (171 * ((142 / 100 : ℝ) * (2 : ℝ) ^ 191) + 1) :=
    mul_le_mul hW_le (add_le_add hprod le_rfl) (by positivity) (by positivity)
  have hnum : (2 : ℝ) ^ 184 * (171 * ((142 / 100 : ℝ) * (2 : ℝ) ^ 191) + 1) <
      (2 : ℝ) ^ 383 + 1 := by
    have hsplit : (2 : ℝ) ^ 383 = 256 * ((2 : ℝ) ^ 184 * (2 : ℝ) ^ 191) := by
      have h256 : (256 : ℝ) = (2 : ℝ) ^ 8 := by norm_num
      rw [h256, ← pow_add, ← pow_add]
    have hP184 : (0 : ℝ) < (2 : ℝ) ^ 184 := by positivity
    have hP191 : (1 : ℝ) < (2 : ℝ) ^ 191 := one_lt_pow₀ (by norm_num) (by decide)
    have hPprod : (0 : ℝ) < (2 : ℝ) ^ 184 * (2 : ℝ) ^ 191 := by positivity
    have hsmall : (2 : ℝ) ^ 184 < (2 : ℝ) ^ 184 * (2 : ℝ) ^ 191 := by
      simpa using mul_lt_mul_of_pos_left hP191 hP184
    have hcoeff : (171 * (142 / 100 : ℝ) + 1) < 256 := by norm_num
    have hmain : (171 * (142 / 100 : ℝ) + 1) * ((2 : ℝ) ^ 184 * (2 : ℝ) ^ 191) <
        256 * ((2 : ℝ) ^ 184 * (2 : ℝ) ^ 191) := mul_lt_mul_of_pos_right hcoeff hPprod
    have hstep : (2 : ℝ) ^ 184 * (171 * ((142 / 100 : ℝ) * (2 : ℝ) ^ 191) + 1) <
        (171 * (142 / 100 : ℝ) + 1) * ((2 : ℝ) ^ 184 * (2 : ℝ) ^ 191) := by
      have hL : (2 : ℝ) ^ 184 * (171 * ((142 / 100 : ℝ) * (2 : ℝ) ^ 191) + 1) =
          (171 * (142 / 100 : ℝ)) * ((2 : ℝ) ^ 184 * (2 : ℝ) ^ 191) + (2 : ℝ) ^ 184 := by ring
      have hR : (171 * (142 / 100 : ℝ) + 1) * ((2 : ℝ) ^ 184 * (2 : ℝ) ^ 191) =
          (171 * (142 / 100 : ℝ)) * ((2 : ℝ) ^ 184 * (2 : ℝ) ^ 191) +
            (2 : ℝ) ^ 184 * (2 : ℝ) ^ 191 := by ring
      rw [hL, hR]
      exact add_lt_add_of_le_of_lt le_rfl hsmall
    rw [hsplit]
    exact (hstep.trans hmain).trans (lt_add_one _)
  exact not_lt_of_ge (hineq.trans htot) hnum

/-- Machine-checked Muroga ceiling at `s = 80`: `murogaWeightBound 80 ≤ 2 ^ 184`. -/
theorem murogaWeightBound_80_le_2pow184 : murogaWeightBound 80 ≤ 2 ^ 184 :=
  murogaWeightBound_le_of_pow_lt (K := 306499108173177771671669405430061836723747824436720435)
    (by decide) (by decide)

/-- **Unconditional `secp384k1` Completely Unrestricted Depth-2 `TC⁰` (`THR_s ∘ THR`) Lower Bound
(`81 ≤ s` Across All Five Audited 384-Bit Candidates!):**
For EVERY `c384 ∈ allSecp384k1Candidates` (`callebtc384k1`, `roasbeefMain384k1`,
`roasbeefSmallC384k1`, `roasbeefTwistOptB11`, `roasbeefLeanCert384k1`):
1. Every completely unrestricted `RealThrOfLTF s (ShortScalars c384.n 383) (ShortScalars c384.n 383)`
   computing `secp384k1SplitInnerProd c384` requires **`81 ≤ s`**.
2. Every completely unrestricted `Depth2ThrCircuit (383 + 383) s` computing
   `secp384k1SplitInnerProd c384 (shortScalarEquiv h383 x) (shortScalarEquiv h383 y)` requires
   **`81 ≤ s`**.
3. Every `TC0Circuit (383 + 383) 2` computing it requires **`82 ≤ C.size`**. -/
theorem secp384k1_split_innerProd_unrestricted_thrOfThr_lower
    (c384 : J0CurveParams) (hc : c384 ∈ allSecp384k1Candidates) :
    (∀ (s : ℕ) (C : RealThrOfLTF s (ShortScalars c384.n 383) (ShortScalars c384.n 383)),
      (∀ x y, C.eval x y = secp384k1SplitInnerProd c384 x y) → 81 ≤ s) ∧
    (∀ (s : ℕ) (C : Depth2ThrCircuit (383 + 383) s),
      (∀ x y : Cube 383, C.eval (Fin.append x y) =
        secp384k1SplitInnerProd c384 (shortScalarEquiv (all_secp384k1_n_gt_2pow383 c384 hc) x)
          (shortScalarEquiv (all_secp384k1_n_gt_2pow383 c384 hc) y)) →
      81 ≤ s) ∧
    (∀ (C : TC0Circuit (383 + 383) 2),
      (∀ x y : Cube 383, C.eval (Fin.append x y) =
        secp384k1SplitInnerProd c384 (shortScalarEquiv (all_secp384k1_n_gt_2pow383 c384 hc) x)
          (shortScalarEquiv (all_secp384k1_n_gt_2pow383 c384 hc) y)) →
      82 ≤ C.size) := by
  have h383 : 2 ^ 383 < c384.n := all_secp384k1_n_gt_2pow383 c384 hc
  let e := shortScalarEquiv h383
  have he_ip : ∀ x y : Cube 383, secp384k1SplitInnerProd c384 (e x) (e y) = innerProdMod2 x y :=
    fun x y => by
      unfold secp384k1SplitInnerProd
      have hx : encodeNat 383 (e x).val.val = x := e.left_inv x
      have hy : encodeNat 383 (e y).val.val = y := e.left_inv y
      rw [hx, hy]
  have hreal : ∀ (s : ℕ) (C : RealThrOfLTF s (ShortScalars c384.n 383) (ShortScalars c384.n 383)),
      (∀ x y, C.eval x y = secp384k1SplitInnerProd c384 x y) → 81 ≤ s := by
    intro s C hC
    let R : RealThrOfLTF s (Cube 383) (Cube 383) := C.comap e e
    have hgt : 2 ^ 184 < murogaWeightBound s :=
      realThrOfLTF_gates_lower_of_weightSum_lower (fun _ _ => True) (innerProdMod2 (m := 383))
        (fun T hT => ip383_thr_ltf_gt_2pow184 T fun x y => hT x y trivial)
        R fun x y _ => by rw [RealThrOfLTF.eval_comap, hC (e x) (e y), he_ip x y]
    exact succ_le_of_murogaWeightBound_gt hgt murogaWeightBound_80_le_2pow184
  have hdepth2 : ∀ (s : ℕ) (C : Depth2ThrCircuit (383 + 383) s),
      (∀ x y : Cube 383, C.eval (Fin.append x y) = secp384k1SplitInnerProd c384 (e x) (e y)) →
      81 ≤ s := by
    intro s C hC
    let R : RealThrOfLTF s (ShortScalars c384.n 383) (ShortScalars c384.n 383) :=
      (RealThrOfLTF.ofDepth2ThrAppend C).comap e.symm e.symm
    refine hreal s R fun x y => ?_
    rw [RealThrOfLTF.eval_comap, RealThrOfLTF.ofDepth2ThrAppend_eval,
      hC (e.symm x) (e.symm y), Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine ⟨hreal, hdepth2, fun C hC => ?_⟩
  obtain ⟨D, _, hDev⟩ := tc0Circuit_depth2_to_depth2Thr C
  have h81 : 81 ≤ C.size - 1 := hdepth2 (C.size - 1) D fun x y => (hDev _).trans (hC x y)
  omega

/-! ### 2.4 Single-Key Bitcoin `secp256k1` `isValidSecpXBool`: Unconditional `3 ≤ s` Now & Wave 23 `16 ≤ s` Transfer! -/

/-- **Unconditional Right-Now Single-Key Bitcoin `secp256k1` Completely Unrestricted `THR_s ∘ THR`
Lower Bound (`3 ≤ s`, Zero Weight Restrictions on EITHER Layer!):**
Combines `SingleKeyForsterTC0Floor.secp256k1_isValidSecpX_singleKey_unbounded_thrOfLTF_ge_4`
(kernel-certified `Low20` `512 × 2048` spectral norm `≤ 68`) with Muroga's exact 2-bit ceiling
`murogaWeightBound 2 = 2 < 4`:
1. Every completely unrestricted `Depth2ThrCircuit 256 s` agreeing with `isValidSecpXBool` on
   `x < Secp256k1.p` requires **`3 ≤ s`**.
2. Every `TC0Circuit 256 2` agreeing with `isValidSecpXBool` on `x < Secp256k1.p` requires
   **`4 ≤ C.size`**. -/
theorem secp256k1_isValidSecpX_unrestricted_thrOfThr_ge_3 :
    (∀ (s : ℕ) (C : Depth2ThrCircuit 256 s),
      (∀ x < Secp256k1.p, C.eval (encodeNat 256 x) = isValidSecpXBool (encodeNat 256 x)) →
      3 ≤ s) ∧
    (∀ (C : TC0Circuit 256 2),
      (∀ x < Secp256k1.p, C.eval (encodeNat 256 x) = isValidSecpXBool (encodeNat 256 x)) →
      4 ≤ C.size) := by
  have hDepth2 : ∀ (s : ℕ) (C : Depth2ThrCircuit 256 s),
      (∀ x < Secp256k1.p, C.eval (encodeNat 256 x) = isValidSecpXBool (encodeNat 256 x)) →
      3 ≤ s := by
    intro s C hC
    obtain ⟨wTop, θTop, hsum, hev⟩ := depth2Thr_to_intTop_muroga C
    have h4 : 4 ≤ ∑ j : Fin s, (wTop j).natAbs :=
      secp256k1_isValidSecpX_singleKey_unbounded_thrOfLTF_ge_4 C.bottom wTop θTop fun x hx =>
        (hev (encodeNat 256 x)).trans (hC x hx)
    have hgt : 3 < murogaWeightBound s := by omega
    have h2 : murogaWeightBound 2 ≤ 3 := by rw [murogaWeightBound_two]; omega
    exact succ_le_of_murogaWeightBound_gt hgt h2
  refine ⟨hDepth2, fun C hC => ?_⟩
  obtain ⟨D, _, hDev⟩ := tc0Circuit_depth2_to_depth2Thr C
  have h3 : 3 ≤ C.size - 1 := hDepth2 (C.size - 1) D fun x hx => (hDev _).trans (hC x hx)
  omega

/-- Machine-checked Muroga ceiling at `s = 15`: `murogaWeightBound 15 ≤ 5,000,000`
(exact value `1,966,080`). -/
theorem murogaWeightBound_15_le_5M : murogaWeightBound 15 ≤ 5000000 :=
  murogaWeightBound_le_of_pow_lt (K := 333333) (by decide) (by decide)

/-- **Ready-to-Wire Wave 23 Transfer Theorem (`16 ≤ s` Completely Unrestricted `THR_s ∘ THR` on
ONE Single 256-Bit Bitcoin Key!):**
Given ANY integer-top `THR_W ∘ RealLTF` weight-sum floor `5,000,000 < ∑ |wTop_j|` on single-key
`isValidSecpXBool` (e.g. proved unconditionally via Weil + Pólya–Vinogradov on the `(2^200, 2^55)`
split), Muroga's exact ceiling `murogaWeightBound 15 = 1,966,080 ≤ 5,000,000` IMMEDIATELY forces:
1. **`16 ≤ s`** for EVERY completely unrestricted `Depth2ThrCircuit 256 s` (arbitrary real weights
   on BOTH layers!) computing `isValidSecpXBool` on `x < Secp256k1.p`, and
2. **`17 ≤ C.size`** for EVERY `TC0Circuit 256 2`! -/
theorem secp256k1_isValidSecpX_unrestricted_thrOfThr_of_weightSum_gt_5M
    (h5M : ∀ (s : ℕ) (g : Fin s → RealLTF 256) (wTop : Fin s → ℤ) (θTop : ℤ),
      (∀ x < Secp256k1.p,
        evalLTF wTop θTop (fun j => (g j).eval (encodeNat 256 x)) =
          isValidSecpXBool (encodeNat 256 x)) →
      5000000 < ∑ j : Fin s, (wTop j).natAbs) :
    (∀ (s : ℕ) (C : Depth2ThrCircuit 256 s),
      (∀ x < Secp256k1.p, C.eval (encodeNat 256 x) = isValidSecpXBool (encodeNat 256 x)) →
      16 ≤ s) ∧
    (∀ (C : TC0Circuit 256 2),
      (∀ x < Secp256k1.p, C.eval (encodeNat 256 x) = isValidSecpXBool (encodeNat 256 x)) →
      17 ≤ C.size) := by
  have hDepth2 : ∀ (s : ℕ) (C : Depth2ThrCircuit 256 s),
      (∀ x < Secp256k1.p, C.eval (encodeNat 256 x) = isValidSecpXBool (encodeNat 256 x)) →
      16 ≤ s := by
    intro s C hC
    obtain ⟨wTop, θTop, hsum, hev⟩ := depth2Thr_to_intTop_muroga C
    have hgt : 5000000 < murogaWeightBound s :=
      lt_of_lt_of_le
        (h5M s C.bottom wTop θTop fun x hx => (hev (encodeNat 256 x)).trans (hC x hx))
        hsum
    exact succ_le_of_murogaWeightBound_gt hgt murogaWeightBound_15_le_5M
  refine ⟨hDepth2, fun C hC => ?_⟩
  obtain ⟨D, _, hDev⟩ := tc0Circuit_depth2_to_depth2Thr C
  have h16 : 16 ≤ C.size - 1 := hDepth2 (C.size - 1) D fun x hx => (hDev _).trans (hC x hx)
  omega

/-- **Direct Unbalanced `(2^200, 2^55)` Weil + Pólya–Vinogradov → Single-Key `16 ≤ s` Unrestricted
`THR_s ∘ THR` Wiring:**
Composes `SingleKeyForsterTC0Floor.secp256k1_unbalanced_200_55_weil_pv_floors` directly into
`secp256k1_isValidSecpX_unrestricted_thrOfThr_of_weightSum_gt_5M`. -/
theorem secp256k1_isValidSecpX_unrestricted_thrOfThr_ge_16_of_weil_pv
    (hpv : ∀ v₁ v₂ : Fin (2 ^ 55), v₁ ≠ v₂ →
      |∑ u : Fin (2 ^ 200),
        (legendreSym Secp256k1.p
          ((((u.val + 2 ^ 200 * v₁.val : ℕ) : ℤ) ^ 3 + 7) *
           (((u.val + 2 ^ 200 * v₂.val : ℕ) : ℤ) ^ 3 + 7)) : ℝ)| ≤ (2 : ℝ) ^ 144) :
    (∀ (s : ℕ) (C : Depth2ThrCircuit 256 s),
      (∀ x < Secp256k1.p, C.eval (encodeNat 256 x) = isValidSecpXBool (encodeNat 256 x)) →
      16 ≤ s) ∧
    (∀ (C : TC0Circuit 256 2),
      (∀ x < Secp256k1.p, C.eval (encodeNat 256 x) = isValidSecpXBool (encodeNat 256 x)) →
      17 ≤ C.size) :=
  secp256k1_isValidSecpX_unrestricted_thrOfThr_of_weightSum_gt_5M
    (secp256k1_unbalanced_200_55_weil_pv_floors hpv).2.2.1

/-! ## Section 3: FKLMS Weighted Spectral Margin & Valid-Curve-Only Partial-Function `THR_s ∘ THR` Bridge -/

/-! ### 3.1 FKLMS (2001) Weighted Spectral Margin Theorem -/

/-- Weighted spectral matrix `diag(√p) · M · diag(√q)` for probability weights `p : X → NNReal`
and `q : Y → NNReal`. -/
noncomputable def weightedMatrix {X Y : Type*} (M : Matrix X Y ℝ)
    (p : X → NNReal) (q : Y → NNReal) : Matrix X Y ℝ :=
  Matrix.of fun x y => Real.sqrt (p x : ℝ) * M x y * Real.sqrt (q y : ℝ)

theorem weightedMatrix_eq_diagonal_mul {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (M : Matrix X Y ℝ) (p : X → NNReal) (q : Y → NNReal) :
    weightedMatrix M p q =
      Matrix.diagonal (fun x => Real.sqrt (p x : ℝ)) * M *
        Matrix.diagonal (fun y => Real.sqrt (q y : ℝ)) := by
  ext x y
  simp [weightedMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal]

/-- A `d`-dimensional unit-bounded margin-`γ` realization on the nonzero support
`{(x, y) | M x y ≠ 0}`: for every `(x, y)` with `M x y ≠ 0`, `⟨u x, v y⟩` matches the sign of
`M x y` with margin at least `γ` (compactly `γ · |M x y| ≤ M x y · ⟨u x, v y⟩`). -/
def PartialMarginRealizes {X Y : Type*} (d : ℕ) (M : Matrix X Y ℝ)
    (u : X → Fin d → ℝ) (v : Y → Fin d → ℝ) (γ : ℝ) : Prop :=
  (∀ x, ∑ i : Fin d, u x i ^ 2 ≤ 1) ∧
  (∀ y, ∑ i : Fin d, v y i ^ 2 ≤ 1) ∧
  ∀ x y, M x y ≠ 0 → γ * |M x y| ≤ M x y * (∑ i : Fin d, u x i * v y i)

/-- Equivalence helper: explicit sign agreement + magnitude `≥ γ` on `M x y ≠ 0` implies
`PartialMarginRealizes`. -/
theorem partialMarginRealizes_of_sign_and_abs {X Y : Type*} {d : ℕ} {M : Matrix X Y ℝ}
    {u : X → Fin d → ℝ} {v : Y → Fin d → ℝ} {γ : ℝ}
    (hu : ∀ x, ∑ i : Fin d, u x i ^ 2 ≤ 1)
    (hv : ∀ y, ∑ i : Fin d, v y i ^ 2 ≤ 1)
    (hsign : ∀ x y, M x y ≠ 0 →
      (0 < M x y → γ ≤ ∑ i : Fin d, u x i * v y i) ∧
      (M x y < 0 → ∑ i : Fin d, u x i * v y i ≤ -γ)) :
    PartialMarginRealizes d M u v γ := by
  refine ⟨hu, hv, fun x y hne => ?_⟩
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · rw [abs_of_neg hneg]
    have hle := (hsign x y hne).2 hneg
    nlinarith
  · rw [abs_of_pos hpos]
    have hge := (hsign x y hne).1 hpos
    nlinarith

/-- Helper: Cauchy–Schwarz on sums of products of square roots. -/
private theorem sum_sqrt_mul_sqrt_le_muroga {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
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

/-- **FKLMS (2001) Weighted Spectral Margin Theorem (`fklms_weighted_margin_le_opNorm`):**
For ANY real matrix `M : Matrix X Y ℝ`, ANY probability distributions `p : X → NNReal`,
`q : Y → NNReal` (`∑ x, p x = 1`, `∑ y, q y = 1`), ANY spectral norm ceiling `B` with
`HasOpNormLe (weightedMatrix M p q) B`, and ANY `d`-dimensional unit-bounded realization `(u, v)`
achieving margin `γ` on the nonzero support `S = {(x, y) | M x y ≠ 0}`:
`γ · (∑_{(x,y) ∈ S} p_x q_y |M_{xy}|) ≤ B` (and identically over all `(x, y)`). -/
theorem fklms_weighted_margin_le_opNorm {X Y : Type*} [Fintype X] [Fintype Y] {d : ℕ}
    {M : Matrix X Y ℝ} {p : X → NNReal} {q : Y → NNReal}
    (hp : ∑ x : X, p x = 1) (hq : ∑ y : Y, q y = 1)
    {B γ : ℝ} {u : X → Fin d → ℝ} {v : Y → Fin d → ℝ}
    (hB : HasOpNormLe (weightedMatrix M p q) B)
    (hM : PartialMarginRealizes d M u v γ) :
    (letI := Classical.propDecidable
     γ * (∑ xy ∈ Finset.univ.filter (fun xy : X × Y => M xy.1 xy.2 ≠ 0),
       (p xy.1 : ℝ) * (q xy.2 : ℝ) * |M xy.1 xy.2|) ≤ B) ∧
    γ * (∑ x : X, ∑ y : Y, (p x : ℝ) * (q y : ℝ) * |M x y|) ≤ B := by
  classical
  have hp_sum : (∑ x : X, (p x : ℝ)) = 1 := by exact_mod_cast hp
  have hq_sum : (∑ y : Y, (q y : ℝ)) = 1 := by exact_mod_cast hq
  have hsupp_eq :
      (∑ xy ∈ Finset.univ.filter (fun xy : X × Y => M xy.1 xy.2 ≠ 0),
        (p xy.1 : ℝ) * (q xy.2 : ℝ) * |M xy.1 xy.2|) =
      ∑ x : X, ∑ y : Y, (p x : ℝ) * (q y : ℝ) * |M x y| := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases h0 : M x y = 0
    · simp [h0]
    · simp [h0]
  have hlow : γ * (∑ x : X, ∑ y : Y, (p x : ℝ) * (q y : ℝ) * |M x y|) ≤
      ∑ x : X, ∑ y : Y, (p x : ℝ) * (q y : ℝ) * M x y * (∑ i : Fin d, u x i * v y i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have hpq_nn : 0 ≤ (p x : ℝ) * (q y : ℝ) := mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
    by_cases h0 : M x y = 0
    · simp [h0]
    · have hm := hM.2.2 x y h0
      have h1 : (p x : ℝ) * (q y : ℝ) * (γ * |M x y|) ≤
          (p x : ℝ) * (q y : ℝ) * (M x y * (∑ i : Fin d, u x i * v y i)) :=
        mul_le_mul_of_nonneg_left hm hpq_nn
      linarith
  have hswap :
      (∑ x : X, ∑ y : Y, (p x : ℝ) * (q y : ℝ) * M x y * (∑ i : Fin d, u x i * v y i)) =
      ∑ i : Fin d, ∑ x : X, ∑ y : Y,
        weightedMatrix M p q x y * (Real.sqrt (p x : ℝ) * u x i) * (Real.sqrt (q y : ℝ) * v y i) := by
    have hinner : ∀ x : X,
        (∑ y : Y, (p x : ℝ) * (q y : ℝ) * M x y * (∑ i : Fin d, u x i * v y i)) =
        ∑ i : Fin d, ∑ y : Y,
          weightedMatrix M p q x y * (Real.sqrt (p x : ℝ) * u x i) *
            (Real.sqrt (q y : ℝ) * v y i) := fun x => by
      calc (∑ y : Y, (p x : ℝ) * (q y : ℝ) * M x y * (∑ i : Fin d, u x i * v y i))
          = ∑ y : Y, ∑ i : Fin d,
              weightedMatrix M p q x y * (Real.sqrt (p x : ℝ) * u x i) *
                (Real.sqrt (q y : ℝ) * v y i) := by
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              have hp_sq : Real.sqrt (p x : ℝ) * Real.sqrt (p x : ℝ) = (p x : ℝ) :=
                Real.mul_self_sqrt (NNReal.coe_nonneg _)
              have hq_sq : Real.sqrt (q y : ℝ) * Real.sqrt (q y : ℝ) = (q y : ℝ) :=
                Real.mul_self_sqrt (NNReal.coe_nonneg _)
              simp only [weightedMatrix, Matrix.of_apply]
              calc (p x : ℝ) * (q y : ℝ) * M x y * (u x i * v y i)
                  = (Real.sqrt (p x : ℝ) * Real.sqrt (p x : ℝ)) *
                    (Real.sqrt (q y : ℝ) * Real.sqrt (q y : ℝ)) * M x y * (u x i * v y i) := by
                      rw [hp_sq, hq_sq]
                _ = Real.sqrt (p x : ℝ) * M x y * Real.sqrt (q y : ℝ) *
                    (Real.sqrt (p x : ℝ) * u x i) * (Real.sqrt (q y : ℝ) * v y i) := by ring
        _ = ∑ i : Fin d, ∑ y : Y,
              weightedMatrix M p q x y * (Real.sqrt (p x : ℝ) * u x i) *
                (Real.sqrt (q y : ℝ) * v y i) := Finset.sum_comm
    simp_rw [hinner]
    exact Finset.sum_comm
  have hup :
      (∑ i : Fin d, ∑ x : X, ∑ y : Y,
        weightedMatrix M p q x y * (Real.sqrt (p x : ℝ) * u x i) *
          (Real.sqrt (q y : ℝ) * v y i)) ≤ B := by
    calc (∑ i : Fin d, ∑ x : X, ∑ y : Y,
            weightedMatrix M p q x y * (Real.sqrt (p x : ℝ) * u x i) *
              (Real.sqrt (q y : ℝ) * v y i))
        ≤ ∑ i : Fin d,
            B * Real.sqrt (∑ x : X, (Real.sqrt (p x : ℝ) * u x i) ^ 2) *
              Real.sqrt (∑ y : Y, (Real.sqrt (q y : ℝ) * v y i) ^ 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact (le_abs_self _).trans
            (bilinear_abs_le_of_hasOpNormLe hB (fun x => Real.sqrt (p x : ℝ) * u x i)
              (fun y => Real.sqrt (q y : ℝ) * v y i))
      _ = B * ∑ i : Fin d,
            Real.sqrt (∑ x : X, (Real.sqrt (p x : ℝ) * u x i) ^ 2) *
              Real.sqrt (∑ y : Y, (Real.sqrt (q y : ℝ) * v y i) ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ ≤ B * (Real.sqrt (∑ i : Fin d, ∑ x : X, (Real.sqrt (p x : ℝ) * u x i) ^ 2) *
            Real.sqrt (∑ i : Fin d, ∑ y : Y, (Real.sqrt (q y : ℝ) * v y i) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ hB.1
          exact sum_sqrt_mul_sqrt_le_muroga Finset.univ _ _
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ ≤ B * (Real.sqrt 1 * Real.sqrt 1) := by
          refine mul_le_mul_of_nonneg_left ?_ hB.1
          have hu_le : (∑ i : Fin d, ∑ x : X, (Real.sqrt (p x : ℝ) * u x i) ^ 2) ≤ 1 := by
            rw [Finset.sum_comm]
            have hterm : ∀ x : X,
                (∑ i : Fin d, (Real.sqrt (p x : ℝ) * u x i) ^ 2) =
                (p x : ℝ) * ∑ i : Fin d, u x i ^ 2 := fun x => by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [mul_pow, Real.sq_sqrt (NNReal.coe_nonneg _)]
            simp_rw [hterm]
            calc ∑ x : X, (p x : ℝ) * ∑ i : Fin d, u x i ^ 2
                ≤ ∑ x : X, (p x : ℝ) * 1 :=
                  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hM.1 x) (NNReal.coe_nonneg _)
              _ = 1 := by simp [hp_sum]
          have hv_le : (∑ i : Fin d, ∑ y : Y, (Real.sqrt (q y : ℝ) * v y i) ^ 2) ≤ 1 := by
            rw [Finset.sum_comm]
            have hterm : ∀ y : Y,
                (∑ i : Fin d, (Real.sqrt (q y : ℝ) * v y i) ^ 2) =
                (q y : ℝ) * ∑ i : Fin d, v y i ^ 2 := fun y => by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [mul_pow, Real.sq_sqrt (NNReal.coe_nonneg _)]
            simp_rw [hterm]
            calc ∑ y : Y, (q y : ℝ) * ∑ i : Fin d, v y i ^ 2
                ≤ ∑ y : Y, (q y : ℝ) * 1 :=
                  Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hM.2.1 y) (NNReal.coe_nonneg _)
              _ = 1 := by simp [hq_sum]
          exact mul_le_mul (Real.sqrt_le_sqrt hu_le) (Real.sqrt_le_sqrt hv_le)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = B := by simp
  have hmain : γ * (∑ x : X, ∑ y : Y, (p x : ℝ) * (q y : ℝ) * |M x y|) ≤ B :=
    hlow.trans (hswap ▸ hup)
  refine ⟨?_, hmain⟩
  convert hmain using 1
  congr 1
  rw [← hsupp_eq]
  congr 1
  exact Finset.filter_congr_decidable _ _ _

/-! ### 3.2 Zero-Padded Valid-Curve-Only Partial Sign Matrix `M_V` & Partial-Function `THR_W / THR_s ∘ THR` Floors -/

/-- Zero-padded partial sign matrix `M_V`: equals `boolSign (f x y) ∈ {-1, +1}` on valid points
`(x, y) ∈ V`, and `0` on invalid don't-care points `(x, y) ∉ V`. -/
def partialSignMatrix {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (V : Finset (X × Y)) (f : X → Y → Bool) : Matrix X Y ℝ :=
  Matrix.of fun x y => if (x, y) ∈ V then (boolSign (f x y) : ℝ) else 0

/-- Uniform FKLMS partial-matrix margin bound: for ANY valid subset `V ⊆ X × Y`,
`HasOpNormLe (partialSignMatrix V f) B` and `PartialMarginRealizes d (partialSignMatrix V f) u v γ`
force `γ · |V| ≤ B · √(|X| · |Y|)`. -/
theorem fklms_partial_uniform_margin_le_opNorm {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y] {d : ℕ}
    (V : Finset (X × Y)) (f : X → Y → Bool) {B γ : ℝ}
    {u : X → Fin d → ℝ} {v : Y → Fin d → ℝ}
    (hB : HasOpNormLe (partialSignMatrix V f) B)
    (hM : PartialMarginRealizes d (partialSignMatrix V f) u v γ) :
    γ * (V.card : ℝ) ≤ B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
  have hXpos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hYpos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  have hXYpos : 0 < (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) := mul_pos hXpos hYpos
  let p : X → NNReal := fun _ => (Fintype.card X : NNReal)⁻¹
  let q : Y → NNReal := fun _ => (Fintype.card Y : NNReal)⁻¹
  have hp : ∑ x : X, p x = 1 := by
    simp only [p, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hq : ∑ y : Y, q y = 1 := by
    simp only [q, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hp_coe : ∀ x : X, (p x : ℝ) = (Fintype.card X : ℝ)⁻¹ := fun _ => by simp [p]
  have hq_coe : ∀ y : Y, (q y : ℝ) = (Fintype.card Y : ℝ)⁻¹ := fun _ => by simp [q]
  have hB_w : HasOpNormLe (weightedMatrix (partialSignMatrix V f) p q)
      (B / Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) := by
    refine ⟨div_nonneg hB.1 (Real.sqrt_nonneg _), fun w => ?_⟩
    have hscale : ∀ x y, weightedMatrix (partialSignMatrix V f) p q x y =
        (1 / Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) *
          partialSignMatrix V f x y := fun x y => by
      simp only [weightedMatrix, Matrix.of_apply, hp_coe, hq_coe]
      rw [Real.sqrt_inv, Real.sqrt_inv, Real.sqrt_mul hXpos.le]
      field_simp [Real.sqrt_pos.mpr hXpos |>.ne', Real.sqrt_pos.mpr hYpos |>.ne']
    simp_rw [hscale]
    have hpull : (∑ x : X, (∑ y : Y,
        1 / Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) *
          partialSignMatrix V f x y * w y) ^ 2) =
        (1 / ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) *
          ∑ x : X, (∑ y : Y, partialSignMatrix V f x y * w y) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hinner : (∑ y : Y,
          1 / Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) *
            partialSignMatrix V f x y * w y) =
          (1 / Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) *
            ∑ y : Y, partialSignMatrix V f x y * w y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      rw [hinner, mul_pow, one_div, inv_pow, Real.sq_sqrt hXYpos.le, one_div]
    rw [hpull, div_pow, Real.sq_sqrt hXYpos.le]
    have h2 := hB.2 w
    calc 1 / ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) *
            ∑ x : X, (∑ y : Y, partialSignMatrix V f x y * w y) ^ 2
        ≤ 1 / ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) * (B ^ 2 * ∑ y : Y, w y ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = B ^ 2 / ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) * ∑ y : Y, w y ^ 2 := by ring
  have hfklms := (fklms_weighted_margin_le_opNorm hp hq hB_w hM).2
  have hsum_V : (∑ x : X, ∑ y : Y, (p x : ℝ) * (q y : ℝ) * |partialSignMatrix V f x y|) =
      (V.card : ℝ) / ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
    have hterm : ∀ x : X, ∀ y : Y,
        |partialSignMatrix V f x y| = if (x, y) ∈ V then (1 : ℝ) else 0 := fun x y => by
      simp only [partialSignMatrix, Matrix.of_apply]
      by_cases hmem : (x, y) ∈ V
      · simp only [hmem, ↓reduceIte]
        cases f x y <;> simp [boolSign]
      · simp [hmem]
    simp_rw [hterm]
    calc (∑ x : X, ∑ y : Y, (p x : ℝ) * (q y : ℝ) * if (x, y) ∈ V then (1 : ℝ) else 0)
        = ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))⁻¹ *
            ∑ xy : X × Y, if xy ∈ V then (1 : ℝ) else 0 := by
          rw [Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          simp only [hp_coe, hq_coe, mul_inv]
      _ = (V.card : ℝ) / ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          simp [div_eq_inv_mul]
  rw [hsum_V] at hfklms
  have hmul : (γ * ((V.card : ℝ) / ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)))) *
        ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤
      (B / Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) *
        ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) :=
    mul_le_mul_of_nonneg_right hfklms hXYpos.le
  have hlhs : γ * ((V.card : ℝ) / ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) *
        ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) = γ * (V.card : ℝ) := by
    field_simp [hXYpos.ne']
  have hrhs : B / Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) *
        ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) =
      B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
    have hsq := Real.mul_self_sqrt hXYpos.le
    have hpos_s : Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≠ 0 :=
      (Real.sqrt_pos.mpr hXYpos).ne'
    calc B / Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) *
            ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))
        = B / Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) *
            (Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) *
              Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) := by rw [hsq]
      _ = B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by field_simp [hpos_s]
  linarith

/-- **Valid-Curve-Only Partial-Function `THR_W ∘ LTF` Lower Bound (Right-Side `stairConst |Y|`,
Exact Bias-Aware Form):**
If `C : ThrOfLTF s X Y` agrees with `f` ONLY on valid points `(x, y) ∈ V` (with **COMPLETELY
ARBITRARY don't-care outputs on invalid points!**), and `f` takes both values on `V`, then setting
`M_V = partialSignMatrix V f` with `HasOpNormLe M_V B` enforces:
`1 ≤ C.weightSum` AND
`|V| ≤ (C.weightSum - 1) · |∑_{p ∈ V} boolSign (f p.1 p.2)| + C.weightSum · stairConst(|Y|) · B · √(|X| · |Y|)`. -/
theorem partial_thrOfLTF_weightSum_lower_trig_right {s : ℕ} {X Y : Type*}
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    (V : Finset (X × Y)) (C : ThrOfLTF s X Y) (f : X → Y → Bool) (B : ℝ)
    (hB : HasOpNormLe (partialSignMatrix V f) B)
    (hC : ∀ p ∈ V, C.eval p.1 p.2 = f p.1 p.2)
    (htrue : ∃ p ∈ V, f p.1 p.2 = true)
    (hfalse : ∃ p ∈ V, f p.1 p.2 = false) :
    1 ≤ C.weightSum ∧
    (V.card : ℝ) ≤
      ((C.weightSum : ℝ) - 1) * |∑ p ∈ V, (boolSign (f p.1 p.2) : ℝ)| +
      (C.weightSum : ℝ) * stairConst (Fintype.card Y) * B *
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
  have hsign_ge_V : ∀ x y, (x, y) ∈ V →
      (1 : ℝ) ≤ -(boolSign (f x y) : ℝ) *
        ((c₀ : ℝ) - ∑ i : Fin s, (C.weights i : ℝ) * (boolSign ((C.gates i).eval x y) : ℝ)) := by
    intro x y hmem
    rw [hlin x y]
    have hev : C.eval x y = f x y := hC (x, y) hmem
    unfold ThrOfLTF.eval at hev
    cases hf : f x y with
    | true =>
      rw [hf] at hev
      have hge := of_decide_eq_true hev
      have h1 : (1 : ℤ) ≤ 2 * (∑ i : Fin s, if (C.gates i).eval x y then C.weights i else 0) -
          (2 * C.threshold - 1) := by omega
      simp only [boolSign, ↓reduceIte, Int.cast_neg, Int.cast_one, neg_neg, one_mul]
      exact_mod_cast h1
    | false =>
      rw [hf] at hev
      have hlt := of_decide_eq_false hev
      have h1 : (1 : ℤ) ≤ -(2 * (∑ i : Fin s, if (C.gates i).eval x y then C.weights i else 0) -
          (2 * C.threshold - 1)) := by omega
      simp only [boolSign, Bool.false_eq_true, ↓reduceIte, Int.cast_one, neg_mul, one_mul]
      exact_mod_cast h1
  have hW_abs : (∑ i : Fin s, |(C.weights i : ℝ)|) = (C.weightSum : ℝ) := by
    unfold ThrOfLTF.weightSum; push_cast
    refine Finset.sum_congr rfl fun i _ => by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hW_ge1 : 1 ≤ C.weightSum := by
    by_contra hlt
    have hW0 : C.weightSum = 0 := by omega
    have hzero : ∀ i : Fin s, C.weights i = 0 := fun i => by
      have hle : (C.weights i).natAbs ≤ C.weightSum :=
        Finset.single_le_sum (f := fun j => (C.weights j).natAbs) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
      omega
    rcases htrue with ⟨p₁, hp₁V, hf₁⟩
    rcases hfalse with ⟨p₀, hp₀V, hf₀⟩
    have e1 := hC p₁ hp₁V
    have e0 := hC p₀ hp₀V
    simp only [ThrOfLTF.eval, hzero, ite_self, Finset.sum_const_zero] at e1 e0
    rw [hf₁] at e1; rw [hf₀] at e0
    exact absurd (e1.symm.trans e0) (by decide)
  have hc0_le : |(c₀ : ℝ)| ≤ (C.weightSum : ℝ) - 1 := by
    have hsum_le : ∀ x y,
        |∑ i : Fin s, (C.weights i : ℝ) * (boolSign ((C.gates i).eval x y) : ℝ)| ≤
          (C.weightSum : ℝ) := fun x y => by
      calc |∑ i : Fin s, (C.weights i : ℝ) * (boolSign ((C.gates i).eval x y) : ℝ)|
          ≤ ∑ i : Fin s, |(C.weights i : ℝ) * (boolSign ((C.gates i).eval x y) : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin s, |(C.weights i : ℝ)| := Finset.sum_congr rfl fun i _ => by
            rw [abs_mul]; cases (C.gates i).eval x y <;> simp [boolSign]
        _ = (C.weightSum : ℝ) := hW_abs
    rcases htrue with ⟨⟨x₁, y₁⟩, hp₁V, hf₁⟩
    rcases hfalse with ⟨⟨x₀, y₀⟩, hp₀V, hf₀⟩
    have h1 := hsign_ge_V x₁ y₁ hp₁V; rw [hf₁] at h1
    have h0 := hsign_ge_V x₀ y₀ hp₀V; rw [hf₀] at h0
    have hbs1 : (boolSign true : ℝ) = -1 := by simp [boolSign]
    have hbs0 : (boolSign false : ℝ) = 1 := by simp [boolSign]
    rw [hbs1] at h1; rw [hbs0] at h0
    have hb1 := abs_le.mp (hsum_le x₁ y₁)
    have hb0 := abs_le.mp (hsum_le x₀ y₀)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hM_sum_eq : (∑ x : X, ∑ y : Y, partialSignMatrix V f x y) =
      ∑ p ∈ V, (boolSign (f p.1 p.2) : ℝ) := by
    rw [← Fintype.sum_prod_type (f := fun p : X × Y => partialSignMatrix V f p.1 p.2)]
    have h1 : (∑ p : X × Y, partialSignMatrix V f p.1 p.2) =
        ∑ p : X × Y, if p ∈ V then (boolSign (f p.1 p.2) : ℝ) else 0 :=
      Finset.sum_congr rfl fun p _ => by simp [partialSignMatrix]
    rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hcard_eq : (V.card : ℝ) = ∑ x : X, ∑ y : Y, if (x, y) ∈ V then (1 : ℝ) else 0 := by
    rw [← Fintype.sum_prod_type (f := fun p : X × Y => if p ∈ V then (1 : ℝ) else 0)]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp
  refine ⟨hW_ge1, ?_⟩
  calc (V.card : ℝ)
      = ∑ x : X, ∑ y : Y, if (x, y) ∈ V then (1 : ℝ) else 0 := hcard_eq
    _ ≤ ∑ x : X, ∑ y : Y, -(partialSignMatrix V f x y) *
          ((c₀ : ℝ) - ∑ i : Fin s, (C.weights i : ℝ) * (boolSign ((C.gates i).eval x y) : ℝ)) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        by_cases hmem : (x, y) ∈ V
        · simp only [hmem, ↓reduceIte, partialSignMatrix, Matrix.of_apply]
          exact hsign_ge_V x y hmem
        · simp [hmem, partialSignMatrix]
    _ = -(c₀ : ℝ) * (∑ x : X, ∑ y : Y, partialSignMatrix V f x y) +
        ∑ i : Fin s, (C.weights i : ℝ) *
          (∑ x : X, ∑ y : Y, partialSignMatrix V f x y * (boolSign ((C.gates i).eval x y) : ℝ)) := by
        have hstep : ∀ x : X,
            (∑ y : Y, -(partialSignMatrix V f x y) *
              ((c₀ : ℝ) - ∑ i : Fin s, (C.weights i : ℝ) * (boolSign ((C.gates i).eval x y) : ℝ))) =
            (-(c₀ : ℝ) * ∑ y : Y, partialSignMatrix V f x y) +
              ∑ i : Fin s, (C.weights i : ℝ) *
                ∑ y : Y, partialSignMatrix V f x y * (boolSign ((C.gates i).eval x y) : ℝ) := fun x => by
          have hexp : ∀ y : Y,
              -(partialSignMatrix V f x y) *
                ((c₀ : ℝ) - ∑ i : Fin s, (C.weights i : ℝ) * (boolSign ((C.gates i).eval x y) : ℝ)) =
              (-(c₀ : ℝ) * partialSignMatrix V f x y) +
                ∑ i : Fin s, (C.weights i : ℝ) *
                  (partialSignMatrix V f x y * (boolSign ((C.gates i).eval x y) : ℝ)) := fun y => by
            rw [mul_sub, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
            congr 1
            · ring
            · refine Finset.sum_congr rfl fun i _ => by ring
          simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]
        simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]
    _ ≤ |(c₀ : ℝ)| * |∑ p ∈ V, (boolSign (f p.1 p.2) : ℝ)| +
        ∑ i : Fin s, |(C.weights i : ℝ)| *
          |∑ x : X, ∑ y : Y, partialSignMatrix V f x y * (boolSign ((C.gates i).eval x y) : ℝ)| := by
        rw [hM_sum_eq]
        refine add_le_add ?_ (Finset.sum_le_sum fun i _ => ?_)
        · exact (le_abs_self _).trans_eq (by rw [abs_mul, abs_neg])
        · exact (le_abs_self _).trans_eq (abs_mul _ _)
    _ ≤ ((C.weightSum : ℝ) - 1) * |∑ p ∈ V, (boolSign (f p.1 p.2) : ℝ)| +
        (C.weightSum : ℝ) * stairConst (Fintype.card Y) * B *
          Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
        refine add_le_add (mul_le_mul_of_nonneg_right hc0_le (abs_nonneg _)) ?_
        calc (∑ i : Fin s, |(C.weights i : ℝ)| *
                |∑ x : X, ∑ y : Y, partialSignMatrix V f x y * (boolSign ((C.gates i).eval x y) : ℝ)|)
            ≤ ∑ i : Fin s, |(C.weights i : ℝ)| *
                (stairConst (Fintype.card Y) * B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) :=
              Finset.sum_le_sum fun i _ =>
                mul_le_mul_of_nonneg_left (separableLTF_corr_le_trig_right hB (C.gates i)) (abs_nonneg _)
          _ = (C.weightSum : ℝ) * stairConst (Fintype.card Y) * B *
                Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
              rw [← Finset.sum_mul, hW_abs]; ring

/-- **Pure Operator-Norm Valid-Curve-Only Partial-Function `THR_W ∘ LTF` Floor (Right-Side):**
Eliminating the bias term via `|∑ M_V| ≤ B · √(|X| · |Y|)` yields:
`|V| ≤ C.weightSum · (stairConst(|Y|) + 1) · B · √(|X| · |Y|)`. -/
theorem partial_thrOfLTF_weightSum_lower_opNorm_right {s : ℕ} {X Y : Type*}
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    (V : Finset (X × Y)) (C : ThrOfLTF s X Y) (f : X → Y → Bool) (B : ℝ)
    (hB : HasOpNormLe (partialSignMatrix V f) B)
    (hC : ∀ p ∈ V, C.eval p.1 p.2 = f p.1 p.2)
    (htrue : ∃ p ∈ V, f p.1 p.2 = true)
    (hfalse : ∃ p ∈ V, f p.1 p.2 = false) :
    (V.card : ℝ) ≤
      (C.weightSum : ℝ) * (stairConst (Fintype.card Y) + 1) * B *
        Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
  obtain ⟨hW_ge1, htrig⟩ := partial_thrOfLTF_weightSum_lower_trig_right V C f B hB hC htrue hfalse
  have hM_sum_eq : (∑ x : X, ∑ y : Y, partialSignMatrix V f x y) =
      ∑ p ∈ V, (boolSign (f p.1 p.2) : ℝ) := by
    rw [← Fintype.sum_prod_type (f := fun p : X × Y => partialSignMatrix V f p.1 p.2)]
    have h1 : (∑ p : X × Y, partialSignMatrix V f p.1 p.2) =
        ∑ p : X × Y, if p ∈ V then (boolSign (f p.1 p.2) : ℝ) else 0 :=
      Finset.sum_congr rfl fun p _ => by simp [partialSignMatrix]
    rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hfull : |∑ p ∈ V, (boolSign (f p.1 p.2) : ℝ)| ≤
      B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
    rw [← hM_sum_eq]
    simpa using rect_sum_abs_le_of_hasOpNormLe hB Finset.univ Finset.univ
  have hW_ge_R : (1 : ℝ) ≤ (C.weightSum : ℝ) := by exact_mod_cast hW_ge1
  have hterm1 : ((C.weightSum : ℝ) - 1) * |∑ p ∈ V, (boolSign (f p.1 p.2) : ℝ)| ≤
      (C.weightSum : ℝ) * (B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) := by
    calc ((C.weightSum : ℝ) - 1) * |∑ p ∈ V, (boolSign (f p.1 p.2) : ℝ)|
        ≤ ((C.weightSum : ℝ) - 1) * (B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) :=
          mul_le_mul_of_nonneg_left hfull (by linarith)
      _ ≤ (C.weightSum : ℝ) * (B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hB.1 (Real.sqrt_nonneg _))
  linarith

/-- **Balanced-on-`V` Sharp Partial-Function `THR_W ∘ LTF` Floor:**
When `f` is perfectly balanced on valid points `V` (`∑_{p ∈ V} boolSign (f p.1 p.2) = 0`), the bias
term vanishes completely, yielding literally `|V| ≤ C.weightSum · stairConst(|Y|) · B · √(|X| · |Y|)`. -/
theorem partial_thrOfLTF_weightSum_lower_balanced_right {s : ℕ} {X Y : Type*}
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    (V : Finset (X × Y)) (C : ThrOfLTF s X Y) (f : X → Y → Bool) (B : ℝ)
    (hB : HasOpNormLe (partialSignMatrix V f) B)
    (hC : ∀ p ∈ V, C.eval p.1 p.2 = f p.1 p.2)
    (htrue : ∃ p ∈ V, f p.1 p.2 = true)
    (hfalse : ∃ p ∈ V, f p.1 p.2 = false)
    (hbal : ∑ p ∈ V, (boolSign (f p.1 p.2) : ℝ) = 0) :
    (V.card : ℝ) ≤
      (C.weightSum : ℝ) * stairConst (Fintype.card Y) * B *
        Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
  have h := (partial_thrOfLTF_weightSum_lower_trig_right V C f B hB hC htrue hfalse).2
  simpa [hbal] using h

/-- **Symmetric Left-Side Partial-Function `THR_W ∘ LTF` Floor (`stairConst |X|`):** -/
theorem partial_thrOfLTF_weightSum_lower_opNorm_left {s : ℕ} {X Y : Type*}
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Nonempty X]
    (V : Finset (X × Y)) (C : ThrOfLTF s X Y) (f : X → Y → Bool) (B : ℝ)
    (hB : HasOpNormLe (partialSignMatrix V f) B)
    (hC : ∀ p ∈ V, C.eval p.1 p.2 = f p.1 p.2)
    (htrue : ∃ p ∈ V, f p.1 p.2 = true)
    (hfalse : ∃ p ∈ V, f p.1 p.2 = false) :
    (V.card : ℝ) ≤
      (C.weightSum : ℝ) * (stairConst (Fintype.card X) + 1) * B *
        Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
  let V' : Finset (Y × X) := V.image Prod.swap
  let CT : ThrOfLTF s Y X :=
    { gates := fun j => ⟨(C.gates j).b, (C.gates j).a, (C.gates j).θ⟩
      weights := C.weights
      threshold := C.threshold }
  have hswap_mem : ∀ y x, (y, x) ∈ V' ↔ (x, y) ∈ V := fun y x => by
    simp only [V', Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨a, b, hab, rfl, rfl⟩; exact hab
    · intro h; exact ⟨x, y, h, rfl, rfl⟩
  have hcard : V'.card = V.card := Finset.card_image_of_injective V Prod.swap_injective
  have hBT : HasOpNormLe (partialSignMatrix V' (fun y x => f x y)) B := by
    have heq : partialSignMatrix V' (fun y x => f x y) = (partialSignMatrix V f)ᵀ := by
      ext y x
      simp only [partialSignMatrix, Matrix.of_apply, Matrix.transpose_apply, hswap_mem]
    rw [heq]; exact hasOpNormLe_transpose hB
  have hCT : ∀ q ∈ V', CT.eval q.1 q.2 = f q.2 q.1 := by
    rintro ⟨y, x⟩ hq
    have hxy : (x, y) ∈ V := (hswap_mem y x).mp hq
    rw [← hC (x, y) hxy]
    classical
    unfold ThrOfLTF.eval SeparableLTF.eval CT
    refine decide_eq_decide.mpr (iff_of_eq (congrArg (C.threshold ≤ ·) ?_))
    refine Finset.sum_congr rfl fun j _ => by simp [add_comm]
  rcases htrue with ⟨⟨x₁, y₁⟩, hp₁, hf₁⟩
  rcases hfalse with ⟨⟨x₀, y₀⟩, hp₀, hf₀⟩
  have h := partial_thrOfLTF_weightSum_lower_opNorm_right V' CT (fun y x => f x y) B hBT hCT
    ⟨(y₁, x₁), (hswap_mem y₁ x₁).mpr hp₁, hf₁⟩ ⟨(y₀, x₀), (hswap_mem y₀ x₀).mpr hp₀, hf₀⟩
  simpa [CT, ThrOfLTF.weightSum, hcard, mul_comm (Fintype.card Y : ℝ) (Fintype.card X : ℝ)] using h

/-- **Valid-Curve-Only Partial-Function Completely Unrestricted `THR_s ∘ THR` Master Theorem
(`partial_valid_only_thrOfThr_floor`):**
If a completely unrestricted bipartite depth-2 `RealThrOfLTF s X Y` circuit (arbitrary real
weights on BOTH layers!) agrees with `f` ONLY on valid points `V ⊆ X × Y` (with **COMPLETELY
ARBITRARY don't-care outputs on invalid points!**), and `HasOpNormLe (partialSignMatrix V f) B`,
then Muroga rounding + zero-padded spectral correlation unconditionally enforce:
1. `1 ≤ murogaWeightBound s` (hence `1 ≤ s`),
2. Exact bias-aware floor:
   `|V| ≤ (murogaWeightBound s - 1) · |∑_{p ∈ V} boolSign(f p.1 p.2)| + murogaWeightBound s · stairConst(|Y|) · B · √(|X| · |Y|)`,
3. Pure operator-norm floor:
   `|V| ≤ murogaWeightBound s · (stairConst(|Y|) + 1) · B · √(|X| · |Y|)`! -/
theorem partial_valid_only_thrOfThr_floor {s : ℕ} {X Y : Type*}
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    (V : Finset (X × Y)) (C : RealThrOfLTF s X Y) (f : X → Y → Bool) (B : ℝ)
    (hB : HasOpNormLe (partialSignMatrix V f) B)
    (hC : ∀ p ∈ V, C.eval p.1 p.2 = f p.1 p.2)
    (htrue : ∃ p ∈ V, f p.1 p.2 = true)
    (hfalse : ∃ p ∈ V, f p.1 p.2 = false) :
    1 ≤ s ∧
    (V.card : ℝ) ≤
      ((murogaWeightBound s : ℝ) - 1) * |∑ p ∈ V, (boolSign (f p.1 p.2) : ℝ)| +
      (murogaWeightBound s : ℝ) * stairConst (Fintype.card Y) * B *
        Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ∧
    (V.card : ℝ) ≤
      (murogaWeightBound s : ℝ) * (stairConst (Fintype.card Y) + 1) * B *
        Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
  obtain ⟨T, _, hW_le, hTev⟩ := realThrOfLTF_to_intTop_muroga C
  have hTcomp : ∀ p ∈ V, T.eval p.1 p.2 = f p.1 p.2 := fun p hp => (hTev p.1 p.2).trans (hC p hp)
  obtain ⟨hW_ge1, hbias⟩ := partial_thrOfLTF_weightSum_lower_trig_right V T f B hB hTcomp htrue hfalse
  have hop := partial_thrOfLTF_weightSum_lower_opNorm_right V T f B hB hTcomp htrue hfalse
  have hs_ge1 : 1 ≤ s := by
    by_contra h0
    have hs0 : s = 0 := by omega
    subst hs0; rw [murogaWeightBound_zero] at hW_le; omega
  have hW_le_R : (T.weightSum : ℝ) ≤ (murogaWeightBound s : ℝ) := by exact_mod_cast hW_le
  have hsc_nn : 0 ≤ stairConst (Fintype.card Y) := by
    unfold stairConst
    have hYpos : 0 < Fintype.card Y := Fintype.card_pos
    have : 0 ≤ ∑ r ∈ Finset.range (Fintype.card Y),
        1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (Fintype.card Y : ℝ))) :=
      Finset.sum_nonneg fun r hr => by
        have hlt : r < Fintype.card Y := Finset.mem_range.mp hr
        have hsin : 0 < Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (Fintype.card Y : ℝ))) := by
          apply Real.sin_pos_of_pos_of_lt_pi
          · positivity
          · have hr' : (2 * (r : ℝ) + 1) < 2 * (Fintype.card Y : ℝ) := by
              exact_mod_cast (show 2 * r + 1 < 2 * Fintype.card Y by omega)
            rw [div_lt_iff₀ (by positivity)]
            nlinarith [Real.pi_pos]
        exact (one_div_pos.mpr hsin).le
    positivity
  have hbias_m : (V.card : ℝ) ≤
      ((murogaWeightBound s : ℝ) - 1) * |∑ p ∈ V, (boolSign (f p.1 p.2) : ℝ)| +
      (murogaWeightBound s : ℝ) * stairConst (Fintype.card Y) * B *
        Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
    have h1 : ((T.weightSum : ℝ) - 1) * |∑ p ∈ V, (boolSign (f p.1 p.2) : ℝ)| ≤
        ((murogaWeightBound s : ℝ) - 1) * |∑ p ∈ V, (boolSign (f p.1 p.2) : ℝ)| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have h2 : (T.weightSum : ℝ) * stairConst (Fintype.card Y) * B *
          Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤
        (murogaWeightBound s : ℝ) * stairConst (Fintype.card Y) * B *
          Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
      have hfac_nn : 0 ≤ stairConst (Fintype.card Y) * B *
          Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) :=
        mul_nonneg (mul_nonneg hsc_nn hB.1) (Real.sqrt_nonneg _)
      have := mul_le_mul_of_nonneg_right hW_le_R hfac_nn
      linarith
    linarith
  have hop_m : (V.card : ℝ) ≤
      (murogaWeightBound s : ℝ) * (stairConst (Fintype.card Y) + 1) * B *
        Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
    have hfac_nn : 0 ≤ (stairConst (Fintype.card Y) + 1) * B *
        Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) :=
      mul_nonneg (mul_nonneg (by linarith) hB.1) (Real.sqrt_nonneg _)
    have := mul_le_mul_of_nonneg_right hW_le_R hfac_nn
    linarith
  exact ⟨hs_ge1, hbias_m, hop_m⟩

/-- **Single-Key Valid-Curve-Only Partial-Function `Depth2ThrCircuit n s` Specialization
(directly ready for compressed 257-bit `lsb(k)` on valid `secp256k1` points!):**
For ANY single-input bitwidth `n`, ANY low-bits split `(a, b, hi)`, ANY valid subset
`V ⊆ Fin (2^a) × Fin (2^b)`, and ANY partial target `f : Cube n → Bool`: every completely
unrestricted `Depth2ThrCircuit n s` agreeing with `f` ONLY on valid inputs
`splitLowBits a b n hi u v` (`(u, v) ∈ V`, completely arbitrary don't-care outputs on invalid
points!) obeys the exact zero-padded spectral floor against `partialSignMatrix V (fun u v => f (splitLowBits a b n hi u v))`. -/
theorem partial_valid_only_depth2Thr_lowBits_floor {n s : ℕ} (a b hi : ℕ)
    (V : Finset (Fin (2 ^ a) × Fin (2 ^ b))) (f : Cube n → Bool) (B : ℝ)
    (hB : HasOpNormLe (partialSignMatrix V (fun u v => f (splitLowBits a b n hi u v))) B)
    (htrue : ∃ p ∈ V, f (splitLowBits a b n hi p.1 p.2) = true)
    (hfalse : ∃ p ∈ V, f (splitLowBits a b n hi p.1 p.2) = false)
    (C : Depth2ThrCircuit n s)
    (hC : ∀ p ∈ V, C.eval (splitLowBits a b n hi p.1 p.2) = f (splitLowBits a b n hi p.1 p.2)) :
    1 ≤ s ∧
    (V.card : ℝ) ≤
      (murogaWeightBound s : ℝ) * (stairConst (2 ^ b) + 1) * B * Real.sqrt ((2 : ℝ) ^ (a + b)) := by
  have : Nonempty (Fin (2 ^ b)) := ⟨⟨0, Nat.two_pow_pos b⟩⟩
  let R := RealThrOfLTF.ofDepth2ThrLowBits a b hi C
  have hR : ∀ p ∈ V, R.eval p.1 p.2 = f (splitLowBits a b n hi p.1 p.2) := fun p hp => by
    rw [RealThrOfLTF.ofDepth2ThrLowBits_eval]; exact hC p hp
  obtain ⟨hs, _, hop⟩ := partial_valid_only_thrOfThr_floor V R
    (fun u v => f (splitLowBits a b n hi u v)) B hB hR htrue hfalse
  have hcard : (Fintype.card (Fin (2 ^ a)) : ℝ) * (Fintype.card (Fin (2 ^ b)) : ℝ) =
      (2 : ℝ) ^ (a + b) := by simp [pow_add]
  rw [hcard, Fintype.card_fin] at hop
  exact ⟨hs, hop⟩

/-! ## Section 4: Master Unified Unrestricted `THR_s ∘ THR` Scorecard -/

/-- **Wave 24 Headline Scorecard — Completely Unrestricted Depth-2 `TC⁰` (`THR_s ∘ THR`, Arbitrary
Real Weights on BOTH Bottom & Top Layers!):**
Bundles all verified unrestricted depth-2 `TC⁰` lower bounds:
1. Split-key Bitcoin `secp256k1` (`Depth2ThrCircuit (255+255)` & compressed `(257+257)`): **`58 ≤ s`**
   (`59 ≤ C.size` for `TC0Circuit`),
2. Split-key `secp384k1` (all 5 candidates, `Depth2ThrCircuit (383+383)`): **`81 ≤ s`**
   (`82 ≤ C.size` for `TC0Circuit`),
3. Unconditional single-key Bitcoin `secp256k1` `isValidSecpXBool` (`Depth2ThrCircuit 256 s`):
   **`3 ≤ s`** (`4 ≤ C.size` for `TC0Circuit`),
4. Wave 23 `> 5M` transfer on single-key Bitcoin `secp256k1` `isValidSecpXBool`: **`16 ≤ s`**
   (`17 ≤ C.size` for `TC0Circuit`),
5. General asymptotic `IP_n` `Ω(n / log n)` (`L-clb-026`): `n ≤ (s + 5) · Nat.clog 2 (n + 2)` and
   `n / (3 ln(n + 2)) ≤ s` for all `n ≥ 64`. -/
theorem muroga_unrestricted_thrOfThr_master_scorecard :
    (∀ (s : ℕ) (C : Depth2ThrCircuit (255 + 255) s),
      (∀ x y : Cube 255, C.eval (Fin.append x y) =
        secpSplitInnerProd (shortKeyEquiv x) (shortKeyEquiv y)) → 58 ≤ s) ∧
    (∀ (s : ℕ) (C : Depth2ThrCircuit (257 + 257) s),
      (∀ P Q : ShortKeys,
        C.eval (Fin.append (encodeCompressedSecpPoint P.val) (encodeCompressedSecpPoint Q.val)) =
          secpSplitInnerProd P Q) → 58 ≤ s) ∧
    (∀ c384, (hc : c384 ∈ allSecp384k1Candidates) → ∀ (s : ℕ) (C : Depth2ThrCircuit (383 + 383) s),
      (∀ x y : Cube 383, C.eval (Fin.append x y) =
        secp384k1SplitInnerProd c384
          (shortScalarEquiv (all_secp384k1_n_gt_2pow383 c384 hc) x)
          (shortScalarEquiv (all_secp384k1_n_gt_2pow383 c384 hc) y)) → 81 ≤ s) ∧
    (∀ (s : ℕ) (C : Depth2ThrCircuit 256 s),
      (∀ x < Secp256k1.p, C.eval (encodeNat 256 x) = isValidSecpXBool (encodeNat 256 x)) →
      3 ≤ s) ∧
    ((∀ (s : ℕ) (g : Fin s → RealLTF 256) (wTop : Fin s → ℤ) (θTop : ℤ),
      (∀ x < Secp256k1.p,
        evalLTF wTop θTop (fun j => (g j).eval (encodeNat 256 x)) =
          isValidSecpXBool (encodeNat 256 x)) →
      5000000 < ∑ j : Fin s, (wTop j).natAbs) →
      ∀ (s : ℕ) (C : Depth2ThrCircuit 256 s),
        (∀ x < Secp256k1.p, C.eval (encodeNat 256 x) = isValidSecpXBool (encodeNat 256 x)) →
        16 ≤ s) ∧
    (∀ (n s : ℕ), 64 ≤ n → ∀ (C : Depth2ThrCircuit (n + n) s),
      (∀ x y : Cube n, C.eval (Fin.append x y) = innerProdMod2 x y) →
      (n : ℝ) / (3 * Real.log ((n : ℝ) + 2)) ≤ (s : ℝ)) := by
  refine ⟨secp256k1_split_innerProd_unrestricted_thrOfThr_lower.1,
    secp256k1_split_innerProd_unrestricted_thrOfThr_lower.2.1,
    fun c384 hc => (secp384k1_split_innerProd_unrestricted_thrOfThr_lower c384 hc).2.1,
    secp256k1_isValidSecpX_unrestricted_thrOfThr_ge_3.1,
    fun h5M => (secp256k1_isValidSecpX_unrestricted_thrOfThr_of_weightSum_gt_5M h5M).1,
    fun n s hn64 C hC => (ip_unrestricted_thrOfThr_omega_n_div_log_n (by omega) C hC).2.2.2.2 hn64⟩

end RhoFloor.MurogaThrThrFloor
