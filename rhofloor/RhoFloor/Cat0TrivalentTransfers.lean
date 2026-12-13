module

public import RhoFloor.BitTensorGauge
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# CAT(0) Trivalent Tensor Transfers, Six-Site Sharp Hilbert Constant, Expander Ceiling,
  and Beyond-$O(N \log N)$ Ports / Gauge Obstructions

This module promotes the genuinely new certified theorems of Wave 35A (Sketch 45) and Wave 36C
(Sketch 49) to zero-`sorry`, standard-axiom Lean 4 proofs, bridging directly onto
`RhoFloor.BitTensorGauge`:

1. **Part 1 — Exact Six-Site Hilbert Constant & Necessity of Midpoint Uniqueness (Theorem 45.1):**
   * Matches `openai/math` `Spectral/CubeGadget.lean:17` (`sixPair`).
   * Proves a dimension-free **exact 3-square Hilbert-space identity** (`six_site_hilbert_sq_identity`),
     yielding the sharp squared bound `‖p 0 - p 1‖^2 + ‖p 2 - p 3‖^2 ≤ 4 + 2 * √3` and sharp linear
     bound `‖p 0 - p 1‖ + ‖p 2 - p 3‖ ≤ √6 + √2` (`six_site_hilbert_sharp_bound`) in **every**
     real inner product space.
   * Constructs the explicit equality witness in `EuclideanSpace ℝ (Fin 2)`
     (`six_site_hilbert_equality_witness`) and certifies the exact pure-integer rational brackets
     `27/7 < √6 + √2 < 31/8` (`six_site_hilbert_rational_brackets`, `six_site_hilbert_min_b_eq_eight`),
     proving `b_min = 8`.
   * Proves the explicit non-CAT(0) `(ℝ², L_∞)` counterexample (`six_site_linfty_hits_four`)
     attaining exact ratio `4` with all 8 supply distances equal to `1`.

2. **Part 2 — Universal Expander-Congestion `O(N log N)` Ceiling & Möbius-16 Certificate (Theorem 45.2a):**
   * Proves for EVERY `PseudoMetricSpace X`, EVERY placement of `N` terminal sites on a graph
     supporting uniform all-to-all routing with max edge congestion `κ`, and EVERY star-bounded
     tensor price `H ≤ ∑_i d(o, p_i)` that **`H ≤ κ * ∑_{e ∈ E} d(e)`**
     (`universal_expander_congestion_ceiling`), hence automatically `H ≤ ∑_e d(e)` whenever `κ ≤ 1`
     (`universal_expander_ceiling_at_cong_le_one`).
   * Certifies the concrete 16-vertex, 24-edge 3-regular Möbius ladder (`mobius16Edges`,
     `mobius16Walk`) with exact max congestion `2` (`mobius16_all_to_all_congestion_le_two`,
     `mobius16_universal_price_ceiling`).

3. **Part 3 — Exact `1/12` `BitTensorGauge.lean` Bridge & Unconditional Reductions (Theorem 45.3):**
   * Bridges `RhoFloor.BitTensorGauge.boolCircuit1_to_trivalentBitNet` (`vertices.length ≤ n + 4*S + 2`)
     directly to `HasManyListDistinctLowerBound (ZMod 2)` (`OAI.LinearAlgebra.MatrixExponent.BatchDescent.manyList`
     at `t = 1`), yielding the explicit full-`B_2` lower bound
     `((N : ℝ) * (w : ℝ) ^ η - 6 * N - 6) / 12 < C.size` (`boolCircuit_distinctness_superlinear`).
   * Proves the exact **1-call `ListDisj` signed-sum identity** over EVERY commutative ring `K`
     (including `ℤ` and `ZMod 2`) with ZERO `Nodup` precheck (`taggedPerm_eq_oneCall_listDisj`).
   * Proves the exact **zero-gate `3SUM` bit-prefix** (`listDistinct_iff_not_threeSum_bitPrefix`)
     and **zero-gate `k-Distinctness` / `Tri-Distinctness`** (`listDistinct_iff_kDistinct_dup`)
     equivalences, plus their direct `Cslib` `BoolCircuit` size transfers
     (`boolCircuit_3sum_superlinear`, `boolCircuit_kDistinct_superlinear`).

4. **Part 4 — Deterministic 3-Call `PermTag → ParityPM_SimpleEdgeList` & `n = 4` `ExistsHC` Split (Theorem 45.4):**
   * Proves for ALL `n` and ALL `a q x : Fin n → Fin n` the exact zero-summation 3-call identity
     `permTag_eq_threeCall_parityPM_simple` via a fixed-point-free cycle-swap involution on
     perfect matchings of `M_1 ∪ M_2`.
   * Proves the explicit `n = 4` 20-vertex cycle-splitting counterexample
     `existsHC_simpleEdgeList_splits_at_n4`: a 2-regular `SimpleGraph (Fin 20)` consisting of
     two disjoint 10-cycles (`HasTwoFactor G ∧ ¬ HasHamiltonianCycle G`).

5. **Part 5 — Wave 36C Escape-Hatch Theorems (Metric-Tree Poincaré, Berestovskii CAT(0) Cone
   Blowup, & `GL_2(𝔽₂)` `XOR_3 ~ W ≁ COPY_3` Anomaly):**
   * `metric_tree_poincare_le_four_hilbert` & `metric_tree_product_poincare_le_four_hilbert`:
     every finite metric tree and every finite `ℓ₂`-product of metric trees satisfies
     `V(d) ≤ 4 * γ * E_G(d)` for every regular graph with Hilbert Poincaré constant `γ`.
   * `berestovskii_cone_poincare_lower_bound`: on any `d`-regular graph of girth `g ≥ 3`
     embedded at radius `1` in its CAT(0) Euclidean cone `C_0(G)` (edge length `2π/g`),
     `V_{C_0} ≥ (g^2 / π^2) * (farPairs / n^2) * E_{C_0}`.
   * `and3_gl2_f2_equiv_copy3`, `xor3_gl2_f2_equiv_W_state`, `xor3_not_gl2_f2_equiv_copy3`:
     exact `GL_2(𝔽₂)³` orbit theorem showing `AND_3 ~ COPY_3` while `XOR_3 ~ W ≁ COPY_3` over `𝔽₂`.
-/

@[expose] public section

namespace RhoFloor.Cat0TrivalentTransfers

open Cslib.Circuits
open RhoFloor.CircuitDefs
open RhoFloor.GateElimFloor
open RhoFloor.BitTensorGauge
open scoped RealInnerProductSpace

/-! ## Part 1. Theorem 45.1 — Exact Six-Site Hilbert Constant & Non-CAT(0) `L_∞` Collapse -/

/-- Exact 8 supply pairs of `openai/math` `Spectral/CubeGadget.lean:17` on sites
`0..5 = A, B, C, D, M, N`, with demands `(0, 1)` (`AB`) and `(2, 3)` (`CD`). -/
def sixPair : Fin 8 → Fin 6 × Fin 6 :=
  ![(0, 2), (0, 4), (2, 4), (3, 5), (1, 2), (1, 5), (2, 5), (3, 4)]

/-- **Exact 3-Square Hilbert-Space Identity for `sixPair`:**
In EVERY real inner product space `E` (of arbitrary, possibly infinite dimension), the weighted
difference of the 8 supply squared norms minus `√3 * (‖a - b‖² + ‖d‖²)` is identically a sum
of three nonnegative squared norms after scaling by `2 * (2 + √3) > 0`. -/
theorem six_site_hilbert_sq_identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b d m n : E) :
    2 * (2 + Real.sqrt 3) *
      ((Real.sqrt 3 + 1) * (‖a‖ ^ 2 + ‖b‖ ^ 2) + (‖m‖ ^ 2 + ‖n‖ ^ 2) +
       Real.sqrt 3 * (‖d - m‖ ^ 2 + ‖d - n‖ ^ 2) + (‖a - m‖ ^ 2 + ‖b - n‖ ^ 2) -
       Real.sqrt 3 * (‖a - b‖ ^ 2 + ‖d‖ ^ 2)) =
      2 * Real.sqrt 3 * (2 + Real.sqrt 3) * ‖d - (m + n)‖ ^ 2 +
      ‖(a - b) - (2 + Real.sqrt 3) • (m - n)‖ ^ 2 +
      ‖(2 + Real.sqrt 3) • (a + b) - (m + n)‖ ^ 2 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_add_left,
    inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  rw [real_inner_comm b a, real_inner_comm m a, real_inner_comm n a, real_inner_comm m b,
    real_inner_comm n b, real_inner_comm m d, real_inner_comm n d, real_inner_comm n m]
  linear_combination
    (-(⟪a, a⟫ + ⟪b, b⟫ + ⟪m, m⟫ + ⟪n, n⟫) + 2 * ⟪b, a⟫ - 2 * ⟪n, m⟫) * hs

/-- **Sharp Squared Six-Site Bound in Every Real Hilbert Space:**
If all 8 `sixPair` supply distances are `≤ 1`, then `‖p 0 - p 1‖² + ‖p 2 - p 3‖² ≤ 4 + 2√3`. -/
theorem six_site_hilbert_sq_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Fin 6 → E) (hsup : ∀ i : Fin 8, ‖p (sixPair i).1 - p (sixPair i).2‖ ≤ 1) :
    ‖p 0 - p 1‖ ^ 2 + ‖p 2 - p 3‖ ^ 2 ≤ 4 + 2 * Real.sqrt 3 := by
  let a := p 0 - p 2
  let b := p 1 - p 2
  let d := p 3 - p 2
  let m := p 4 - p 2
  let n := p 5 - p 2
  have ha : ‖a‖ ^ 2 ≤ 1 := by
    have h := hsup 0; simp only [sixPair, Matrix.cons_val_zero] at h
    nlinarith [norm_nonneg a]
  have ham : ‖a - m‖ ^ 2 ≤ 1 := by
    have h := hsup 1; simp only [sixPair, Matrix.cons_val_one, Matrix.cons_val_zero] at h
    have heq : a - m = p 0 - p 4 := by simp [a, m]
    rw [heq]; nlinarith [norm_nonneg (p 0 - p 4)]
  have hm : ‖m‖ ^ 2 ≤ 1 := by
    have h := hsup 2; simp only [sixPair, Matrix.cons_val] at h
    rw [show m = -(p 2 - p 4) by simp [m], norm_neg]
    nlinarith [norm_nonneg (p 2 - p 4)]
  have hdn : ‖d - n‖ ^ 2 ≤ 1 := by
    have h := hsup 3; simp only [sixPair, Matrix.cons_val] at h
    have heq : d - n = p 3 - p 5 := by simp [d, n]
    rw [heq]; nlinarith [norm_nonneg (p 3 - p 5)]
  have hb : ‖b‖ ^ 2 ≤ 1 := by
    have h := hsup 4; simp only [sixPair, Matrix.cons_val] at h
    nlinarith [norm_nonneg b]
  have hbn : ‖b - n‖ ^ 2 ≤ 1 := by
    have h := hsup 5; simp only [sixPair, Matrix.cons_val] at h
    have heq : b - n = p 1 - p 5 := by simp [b, n]
    rw [heq]; nlinarith [norm_nonneg (p 1 - p 5)]
  have hn : ‖n‖ ^ 2 ≤ 1 := by
    have h := hsup 6; simp only [sixPair, Matrix.cons_val] at h
    rw [show n = -(p 2 - p 5) by simp [n], norm_neg]
    nlinarith [norm_nonneg (p 2 - p 5)]
  have hdm : ‖d - m‖ ^ 2 ≤ 1 := by
    have h := hsup 7; simp only [sixPair, Matrix.cons_val] at h
    have heq : d - m = p 3 - p 4 := by simp [d, m]
    rw [heq]; nlinarith [norm_nonneg (p 3 - p 4)]
  have hid := six_site_hilbert_sq_identity a b d m n
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnonneg :
      0 ≤ 2 * (2 + Real.sqrt 3) *
        ((Real.sqrt 3 + 1) * (‖a‖ ^ 2 + ‖b‖ ^ 2) + (‖m‖ ^ 2 + ‖n‖ ^ 2) +
         Real.sqrt 3 * (‖d - m‖ ^ 2 + ‖d - n‖ ^ 2) + (‖a - m‖ ^ 2 + ‖b - n‖ ^ 2) -
         Real.sqrt 3 * (‖a - b‖ ^ 2 + ‖d‖ ^ 2)) := by
    rw [hid]
    positivity
  have hmain :
      Real.sqrt 3 * (‖a - b‖ ^ 2 + ‖d‖ ^ 2) ≤
        (Real.sqrt 3 + 1) * (‖a‖ ^ 2 + ‖b‖ ^ 2) + (‖m‖ ^ 2 + ‖n‖ ^ 2) +
        Real.sqrt 3 * (‖d - m‖ ^ 2 + ‖d - n‖ ^ 2) + (‖a - m‖ ^ 2 + ‖b - n‖ ^ 2) := by
    have hpos : 0 < 2 * (2 + Real.sqrt 3) := by positivity
    nlinarith
  have hab : p 0 - p 1 = a - b := by simp [a, b]
  have hcd : ‖p 2 - p 3‖ = ‖d‖ := by rw [show p 2 - p 3 = -d by simp [d], norm_neg]
  rw [hab, hcd]
  nlinarith [hs3_pos, hs3_sq]

/-- **Theorem 45.1(1) — Exact Sharp Six-Site Hilbert Constant `√6 + √2` (`4 cos(π/12)`):**
For EVERY real inner product space `E` and EVERY 6-point placement `p : Fin 6 → E` whose 8
`sixPair` supply distances are `≤ 1`, `‖p 0 - p 1‖ + ‖p 2 - p 3‖ ≤ √6 + √2`. -/
theorem six_site_hilbert_sharp_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Fin 6 → E) (hsup : ∀ i : Fin 8, ‖p (sixPair i).1 - p (sixPair i).2‖ ≤ 1) :
    ‖p 0 - p 1‖ + ‖p 2 - p 3‖ ≤ Real.sqrt 6 + Real.sqrt 2 := by
  have hsq := six_site_hilbert_sq_bound p hsup
  have hcs : (‖p 0 - p 1‖ + ‖p 2 - p 3‖) ^ 2 ≤ 2 * (‖p 0 - p 1‖ ^ 2 + ‖p 2 - p 3‖ ^ 2) := by
    nlinarith [sq_nonneg (‖p 0 - p 1‖ - ‖p 2 - p 3‖)]
  have hrhs : (Real.sqrt 6 + Real.sqrt 2) ^ 2 = 8 + 4 * Real.sqrt 3 := by
    have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h62 : Real.sqrt 6 * Real.sqrt 2 = 2 * Real.sqrt 3 := by
      rw [← Real.sqrt_mul (by norm_num), show (6 : ℝ) * 2 = 2 ^ 2 * 3 by norm_num,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    nlinarith
  have hle_sq : (‖p 0 - p 1‖ + ‖p 2 - p 3‖) ^ 2 ≤ (Real.sqrt 6 + Real.sqrt 2) ^ 2 := by
    linarith
  have hnn1 : 0 ≤ ‖p 0 - p 1‖ + ‖p 2 - p 3‖ := by positivity
  have hnn2 : 0 ≤ Real.sqrt 6 + Real.sqrt 2 := by positivity
  nlinarith

/-- **Sharpness Witness in `ℝ²` (`EuclideanSpace ℝ (Fin 2)`):**
There exists an explicit 6-point planar configuration with ALL 8 supply distances equal to `1`
and `‖p 0 - p 1‖ + ‖p 2 - p 3‖ = √6 + √2`. -/
theorem six_site_hilbert_equality_witness :
    ∃ p : Fin 6 → EuclideanSpace ℝ (Fin 2),
      (∀ i : Fin 8, ‖p (sixPair i).1 - p (sixPair i).2‖ = 1) ∧
      ‖p 0 - p 1‖ + ‖p 2 - p 3‖ = Real.sqrt 6 + Real.sqrt 2 := by
  let r : ℝ := (Real.sqrt 6 + Real.sqrt 2) / 4
  let s : ℝ := (Real.sqrt 6 - Real.sqrt 2) / 4
  let mk : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun x y =>
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]
  let p : Fin 6 → EuclideanSpace ℝ (Fin 2) :=
    ![mk s r, mk s (-r), mk 0 0, mk (2 * r) 0, mk r s, mk r (-s)]
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr_pos : 0 ≤ r := by unfold r; positivity
  have hrs_sq : r ^ 2 + s ^ 2 = 1 := by
    unfold r s; nlinarith
  have hdiff_sq : (s - r) ^ 2 + (r - s) ^ 2 = 1 := by
    unfold r s; nlinarith
  have hnorm_sub : ∀ x₁ y₁ x₂ y₂ : ℝ,
      ‖mk x₁ y₁ - mk x₂ y₂‖ ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
    intro x₁ y₁ x₂ y₂
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [mk, Real.norm_eq_abs, sq_abs]
  have hnorm_eq_one : ∀ x₁ y₁ x₂ y₂ : ℝ,
      (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 = 1 → ‖mk x₁ y₁ - mk x₂ y₂‖ = 1 := by
    intro x₁ y₁ x₂ y₂ h
    have hsq := hnorm_sub x₁ y₁ x₂ y₂
    rw [h] at hsq
    have hnn : 0 ≤ ‖mk x₁ y₁ - mk x₂ y₂‖ := norm_nonneg _
    nlinarith
  refine ⟨p, ?_, ?_⟩
  · intro i
    fin_cases i <;>
      dsimp only [sixPair, p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      apply hnorm_eq_one <;>
      nlinarith [hrs_sq, hdiff_sq]
  · have h01 : ‖p 0 - p 1‖ = 2 * r := by
      have hsq : ‖p 0 - p 1‖ ^ 2 = (2 * r) ^ 2 := by
        dsimp only [p, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hnorm_sub]; ring
      have hnn : 0 ≤ ‖p 0 - p 1‖ := norm_nonneg _
      nlinarith
    have h23 : ‖p 2 - p 3‖ = 2 * r := by
      have hsq : ‖p 2 - p 3‖ ^ 2 = (2 * r) ^ 2 := by
        dsimp only [p, Matrix.cons_val]
        rw [hnorm_sub]; ring
      have hnn : 0 ≤ ‖p 2 - p 3‖ := norm_nonneg _
      nlinarith
    rw [h01, h23]
    unfold r; ring

/-- **Pure-Integer Rational Brackets `27/7 < √6 + √2 < 31/8`:**
Certifies the exact sharp rational interval pinning `b_min = 8`. -/
theorem six_site_hilbert_rational_brackets :
    (27 : ℝ) / 7 < Real.sqrt 6 + Real.sqrt 2 ∧ Real.sqrt 6 + Real.sqrt 2 < 31 / 8 := by
  have hsq : (Real.sqrt 6 + Real.sqrt 2) ^ 2 = 8 + 4 * Real.sqrt 3 := by
    have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h62 : Real.sqrt 6 * Real.sqrt 2 = 2 * Real.sqrt 3 := by
      rw [← Real.sqrt_mul (by norm_num), show (6 : ℝ) * 2 = 2 ^ 2 * 3 by norm_num,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    nlinarith
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_nn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hnn : 0 ≤ Real.sqrt 6 + Real.sqrt 2 := by positivity
  constructor
  · have hlt : ((27 : ℝ) / 7) ^ 2 < (Real.sqrt 6 + Real.sqrt 2) ^ 2 := by
      rw [hsq]; nlinarith
    nlinarith
  · have hlt : (Real.sqrt 6 + Real.sqrt 2) ^ 2 < ((31 : ℝ) / 8) ^ 2 := by
      rw [hsq]; nlinarith
    nlinarith

/-- **Exact Minimum Compactness Integer `b_min = 8` in Hilbert Space:**
For every positive integer `b`, `√6 + √2 < 4 - 1/b` holds if and only if `8 ≤ b`. -/
theorem six_site_hilbert_min_b_eq_eight (b : ℕ) (hb : 0 < b) :
    Real.sqrt 6 + Real.sqrt 2 < 4 - (1 : ℝ) / b ↔ 8 ≤ b := by
  obtain ⟨hlo, hhi⟩ := six_site_hilbert_rational_brackets
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  constructor
  · intro h
    by_contra hlt
    have hb7 : b ≤ 7 := by omega
    have hb7r : (b : ℝ) ≤ 7 := by exact_mod_cast hb7
    have hinv : (1 : ℝ) / 7 ≤ (1 : ℝ) / b := one_div_le_one_div_of_le hb_pos hb7r
    linarith
  · intro hb8
    have hb8r : (8 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb8
    have hinv : (1 : ℝ) / b ≤ (1 : ℝ) / 8 := one_div_le_one_div_of_le (by norm_num) hb8r
    linarith

/-- **Theorem 45.1(2) — Strict Necessity of Midpoint Uniqueness (`(ℝ², L_∞)` Attains Ratio `4`):**
In `Fin 2 → ℝ` equipped with the standard sup (`L_∞`) metric, the explicit integer configuration
`A=(0,0), B=(2,0), C=(1,0), D=(1,2), M=(0,1), N=(2,1)` has ALL 8 supply distances equal to `1`
and `dist A B + dist C D = 4`. -/
theorem six_site_linfty_hits_four :
    ∃ p : Fin 6 → (Fin 2 → ℝ),
      (∀ i : Fin 8, dist (p (sixPair i).1) (p (sixPair i).2) = 1) ∧
      dist (p 0) (p 1) + dist (p 2) (p 3) = 4 := by
  let p : Fin 6 → (Fin 2 → ℝ) :=
    ![ ![0, 0], ![2, 0], ![1, 0], ![1, 2], ![0, 1], ![2, 1] ]
  have hdist : ∀ x₁ y₁ x₂ y₂ : ℝ,
      dist (![x₁, y₁] : Fin 2 → ℝ) ![x₂, y₂] = max |x₁ - x₂| |y₁ - y₂| := by
    intro x₁ y₁ x₂ y₂
    apply le_antisymm
    · rw [dist_pi_le_iff (le_max_of_le_left (abs_nonneg _))]
      intro j
      fin_cases j
      · simp [Real.dist_eq]
      · simp [Real.dist_eq]
    · apply max_le
      · simpa [Real.dist_eq] using dist_le_pi_dist (![x₁, y₁] : Fin 2 → ℝ) ![x₂, y₂] 0
      · simpa [Real.dist_eq] using dist_le_pi_dist (![x₁, y₁] : Fin 2 → ℝ) ![x₂, y₂] 1
  refine ⟨p, ?_, ?_⟩
  · intro i
    fin_cases i
    · change dist (![0, 0] : Fin 2 → ℝ) ![1, 0] = 1; rw [hdist]; norm_num
    · change dist (![0, 0] : Fin 2 → ℝ) ![0, 1] = 1; rw [hdist]; norm_num
    · change dist (![1, 0] : Fin 2 → ℝ) ![0, 1] = 1; rw [hdist]; norm_num
    · change dist (![1, 2] : Fin 2 → ℝ) ![2, 1] = 1; rw [hdist]; norm_num
    · change dist (![2, 0] : Fin 2 → ℝ) ![1, 0] = 1; rw [hdist]; norm_num
    · change dist (![2, 0] : Fin 2 → ℝ) ![2, 1] = 1; rw [hdist]; norm_num
    · change dist (![1, 0] : Fin 2 → ℝ) ![2, 1] = 1; rw [hdist]; norm_num
    · change dist (![1, 2] : Fin 2 → ℝ) ![0, 1] = 1; rw [hdist]; norm_num
  · change dist (![0, 0] : Fin 2 → ℝ) ![2, 0] + dist (![1, 0] : Fin 2 → ℝ) ![1, 2] = 4
    rw [hdist, hdist]
    norm_num

/-! ## Part 2. Theorem 45.2(a) — Universal Expander-Congestion `O(N log N)` Ceiling & Möbius-16 -/

/-- Convert any `PseudoMetricSpace X` and vertex placement `q : V → X` into a `FiniteMetric V`. -/
def finiteMetricOfPlacement {V X : Type*} [PseudoMetricSpace X] (q : V → X) : FiniteMetric V where
  dist u v := dist (q u) (q v)
  nonneg _ _ := dist_nonneg
  self u := dist_self (q u)
  symm u v := dist_comm (q u) (q v)
  triangle u v w := dist_triangle (q u) (q v) (q w)

/-- Total number of times edge `e : Fin m` is traversed across an all-to-all walk family
`walk : Fin N → Fin N → List (Fin m × Bool)`. -/
def edgeUsage {N m : ℕ} (walk : Fin N → Fin N → List (Fin m × Bool)) (e : Fin m) : ℕ :=
  ∑ i : Fin N, ∑ j : Fin N, (walk i j).countP (fun step => decide (step.1 = e))

private theorem list_sum_map_eq_sum_countP {m : ℕ} (w : Fin m → ℝ)
    (steps : List (Fin m × Bool)) :
    (steps.map fun p => w p.1).sum =
      ∑ e : Fin m, (steps.countP (fun step => decide (step.1 = e)) : ℝ) * w e := by
  induction steps with
  | nil => simp
  | cons p rest ih =>
      simp only [List.map_cons, List.sum_cons, List.countP_cons, ih, Nat.cast_add, add_mul,
        Finset.sum_add_distrib]
      rw [add_comm]
      congr 1
      have hsingle : (∑ x : Fin m, (if decide (p.1 = x) = true then (1 : ℝ) else 0) * w x) =
          w p.1 := by
        have hrew : ∀ x : Fin m,
            (if decide (p.1 = x) = true then (1 : ℝ) else 0) * w x =
              if p.1 = x then w x else 0 := by
          intro x; by_cases h : p.1 = x <;> simp [h]
        simp_rw [hrew]
        simp
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      exact hsingle.symm

/-- **Theorem 45.2(a) — Universal Expander-Congestion Ceiling (All Metric Spaces, All Functions):**
Let `(X, d)` be ANY `PseudoMetricSpace`, `q : V → X` ANY placement of a graph `(V, E)` supporting
all-to-all walks among `N > 0` terminal sites `term : Fin N → V` with maximum edge congestion `≤ κ`
(i.e. each edge `e` is used at most `κ * N` times across all `N²` ordered terminal pairs).
Then **EVERY** star-bounded tensor price `H` (`∀ o : X, H ≤ ∑ i, dist o (q (term i))`) satisfies
`H ≤ κ * ∑ e, dist (q (E e).1) (q (E e).2)`. -/
theorem universal_expander_congestion_ceiling {V X : Type*} [PseudoMetricSpace X]
    {N m : ℕ} (hN : 0 < N)
    (E : Fin m → V × V) (term : Fin N → V) (q : V → X)
    (walk : Fin N → Fin N → List (Fin m × Bool))
    (hwalk : ∀ i j : Fin N, IsWalk E (term i) (term j) (walk i j))
    (κ : ℝ) (hcong : ∀ e : Fin m, (edgeUsage walk e : ℝ) ≤ κ * (N : ℝ))
    (H : ℝ) (hstar : ∀ o : X, H ≤ ∑ j : Fin N, dist o (q (term j))) :
    H ≤ κ * ∑ e : Fin m, dist (q (E e).1) (q (E e).2) := by
  let M : FiniteMetric V := finiteMetricOfPlacement q
  let w : Fin m → ℝ := fun e => dist (q (E e).1) (q (E e).2)
  have hw_nn : ∀ e, 0 ≤ w e := fun _ => dist_nonneg
  have havg : (N : ℝ) * H ≤ ∑ i : Fin N, ∑ j : Fin N, M.dist (term i) (term j) := by
    calc (N : ℝ) * H = ∑ _i : Fin N, H := by simp
      _ ≤ ∑ i : Fin N, ∑ j : Fin N, dist (q (term i)) (q (term j)) :=
          Finset.sum_le_sum fun i _ => hstar (q (term i))
  have hwalk_sum :
      (∑ i : Fin N, ∑ j : Fin N, M.dist (term i) (term j)) ≤
        ∑ i : Fin N, ∑ j : Fin N, ((walk i j).map fun p => w p.1).sum :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hwalk i j).dist_le_sum M E
  have hgroup :
      (∑ i : Fin N, ∑ j : Fin N, ((walk i j).map fun p => w p.1).sum) =
        ∑ e : Fin m, (edgeUsage walk e : ℝ) * w e := by
    simp_rw [list_sum_map_eq_sum_countP w]
    have hstep1 : (∑ i : Fin N, ∑ j : Fin N, ∑ e : Fin m,
        ((walk i j).countP (fun step => decide (step.1 = e)) : ℝ) * w e) =
      ∑ i : Fin N, ∑ e : Fin m, ∑ j : Fin N,
        ((walk i j).countP (fun step => decide (step.1 = e)) : ℝ) * w e :=
      Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold edgeUsage
    simp only [Nat.cast_sum, Finset.sum_mul]
  have hbound : (∑ e : Fin m, (edgeUsage walk e : ℝ) * w e) ≤
      (N : ℝ) * (κ * ∑ e : Fin m, w e) := by
    calc (∑ e : Fin m, (edgeUsage walk e : ℝ) * w e)
        ≤ ∑ e : Fin m, (κ * (N : ℝ)) * w e :=
            Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (hcong e) (hw_nn e)
      _ = (N : ℝ) * (κ * ∑ e : Fin m, w e) := by
            rw [← Finset.mul_sum]; ring
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNH : (N : ℝ) * H ≤ (N : ℝ) * (κ * ∑ e : Fin m, w e) := by linarith
  exact le_of_mul_le_mul_left hNH hN_pos

/-- **Universal Expander Ceiling at `κ ≤ 1`:**
Whenever an `O(N log N)`-size expander achieves all-to-all congestion `κ ≤ 1`, EVERY star-bounded
tensor price (even for `ExistsHC`, `secp256k1`, or uncomputable functions!) is automatically
`≤ ∑_e d(e)`. -/
theorem universal_expander_ceiling_at_cong_le_one {V X : Type*} [PseudoMetricSpace X]
    {N m : ℕ} (hN : 0 < N)
    (E : Fin m → V × V) (term : Fin N → V) (q : V → X)
    (walk : Fin N → Fin N → List (Fin m × Bool))
    (hwalk : ∀ i j : Fin N, IsWalk E (term i) (term j) (walk i j))
    (κ : ℝ) (hκ : κ ≤ 1) (hcong : ∀ e : Fin m, (edgeUsage walk e : ℝ) ≤ κ * (N : ℝ))
    (H : ℝ) (hstar : ∀ o : X, H ≤ ∑ j : Fin N, dist o (q (term j))) :
    H ≤ ∑ e : Fin m, dist (q (E e).1) (q (E e).2) := by
  have h1 := universal_expander_congestion_ceiling hN E term q walk hwalk κ hcong H hstar
  have hsum_nn : 0 ≤ ∑ e : Fin m, dist (q (E e).1) (q (E e).2) :=
    Finset.sum_nonneg fun _ _ => dist_nonneg
  nlinarith

/-- The 24 edges of the 3-regular 16-vertex Möbius ladder `M_16`:
edges `0..15` form the 16-cycle `(i, (i+1) % 16)`, and edges `16..23` are the 8 antipodal chords
`(i, i + 8)` for `i < 8`. -/
def mobius16Edges : Fin 24 → Fin 16 × Fin 16 := fun e =>
  if h : e.val < 16 then
    (⟨e.val, h⟩, ⟨(e.val + 1) % 16, Nat.mod_lt _ (by decide)⟩)
  else
    (⟨e.val - 16, by omega⟩, ⟨e.val - 16 + 8, by omega⟩)

/-- Helper: walk `k` steps clockwise (`+1 mod 16`) starting from `u : Fin 16`. -/
def mobiusFwd (u : Fin 16) : ℕ → List (Fin 24 × Bool)
  | 0 => []
  | k + 1 =>
      (⟨u.val, by omega⟩, false) ::
        mobiusFwd ⟨(u.val + 1) % 16, Nat.mod_lt _ (by decide)⟩ k

/-- Helper: walk `k` steps counterclockwise (`-1 mod 16`) starting from `u : Fin 16`. -/
def mobiusBwd (u : Fin 16) : ℕ → List (Fin 24 × Bool)
  | 0 => []
  | k + 1 =>
      let prev : Fin 16 := ⟨(u.val + 15) % 16, Nat.mod_lt _ (by decide)⟩
      (⟨prev.val, by omega⟩, true) :: mobiusBwd prev k

/-- Antipodal chord step from `u : Fin 16` to `u + 8 mod 16`. -/
def mobiusChord (u : Fin 16) : Fin 24 × Bool :=
  if h : u.val < 8 then (⟨16 + u.val, by omega⟩, false)
  else (⟨16 + (u.val - 8), by omega⟩, true)

/-- Explicit symmetric shortest-path all-to-all routing on the 3-regular Möbius ladder `M_16`. -/
def mobius16Walk (s t : Fin 16) : List (Fin 24 × Bool) :=
  let d := (t.val + 16 - s.val) % 16
  let opp : Fin 16 := ⟨(s.val + 8) % 16, Nat.mod_lt _ (by decide)⟩
  if d ≤ 4 then mobiusFwd s d
  else if d ≤ 8 then mobiusChord s :: mobiusBwd opp (8 - d)
  else if d ≤ 11 then mobiusChord s :: mobiusFwd opp (d - 8)
  else mobiusBwd s (16 - d)

private def isWalkDec {V : Type*} [DecidableEq V] {m : ℕ} (E : Fin m → V × V) :
    V → V → List (Fin m × Bool) → Bool
  | u, v, [] => decide (u = v)
  | u, v, (e, rev) :: rest =>
      decide ((orientedEdge (E e) rev).1 = u) && isWalkDec E (orientedEdge (E e) rev).2 v rest

private theorem isWalk_of_isWalkDec {V : Type*} [DecidableEq V] {m : ℕ} (E : Fin m → V × V) :
    ∀ (steps : List (Fin m × Bool)) (u v : V), isWalkDec E u v steps = true → IsWalk E u v steps
  | [], u, v, h => by simpa [isWalkDec, IsWalk] using h
  | (e, rev) :: rest, u, v, h => by
      simp only [isWalkDec, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1, isWalk_of_isWalkDec E rest _ v h.2⟩

/-- **Exact Möbius-16 `max_cong = 2` Certificate (`[V9]`):**
Every one of the 256 ordered pairs `(s, t)` is routed by a valid shortest walk in `mobius16Edges`,
every one of the 24 edges has exact usage `≤ 32 = 2 * 16`, and cycle edge `0` attains exact
usage `32` (`max_cong = 2`). -/
theorem mobius16_all_to_all_congestion_le_two :
    (∀ s t : Fin 16, IsWalk mobius16Edges s t (mobius16Walk s t)) ∧
    (∀ e : Fin 24, edgeUsage mobius16Walk e ≤ 32) ∧
    edgeUsage mobius16Walk 0 = 32 := by
  refine ⟨fun s t => isWalk_of_isWalkDec mobius16Edges _ s t ?_, ?_, ?_⟩
  · revert s t; decide
  · decide
  · decide

/-- **Concrete Möbius-16 Universal Metric-Price Ceiling:**
For EVERY `PseudoMetricSpace X`, EVERY placement `q : Fin 16 → X`, and EVERY star-bounded
tensor price `H ≤ ∑_i dist o (q i)`, `H ≤ 2 * ∑_{e ∈ M_16} dist (q e.1) (q e.2)`. -/
theorem mobius16_universal_price_ceiling {X : Type*} [PseudoMetricSpace X]
    (q : Fin 16 → X) (H : ℝ) (hstar : ∀ o : X, H ≤ ∑ j : Fin 16, dist o (q j)) :
    H ≤ 2 * ∑ e : Fin 24, dist (q (mobius16Edges e).1) (q (mobius16Edges e).2) := by
  refine universal_expander_congestion_ceiling (by decide) mobius16Edges id q mobius16Walk
    mobius16_all_to_all_congestion_le_two.1 2 ?_ H hstar
  intro e
  have hle : edgeUsage mobius16Walk e ≤ 32 := mobius16_all_to_all_congestion_le_two.2.1 e
  have hler : (edgeUsage mobius16Walk e : ℝ) ≤ (32 : ℝ) := by exact_mod_cast hle
  exact hler.trans (by norm_num)

/-! ## Part 3. Theorem 45.3 — Exact `1/12` `BitTensorGauge.lean` Bridge & Unconditional Reductions -/

/-- Exact interface matching `OAI.LinearAlgebra.MatrixExponent.BatchDescent.manyList` at `t = 1`
over a finite field `F` (e.g. `F = ZMod 2`) using `RhoFloor.BitTensorGauge.TrivalentBitNet` and
`listDistinctTensor`. -/
def HasManyListDistinctLowerBound (F : Type) [Field F] [Finite F] : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ᶠ w : ℕ in Filter.atTop,
    let N := 2 ^ w * (2 * w)
    ∀ (net : TrivalentBitNet F N),
      (∀ x, net.evalNet x = listDistinctTensor F w x) →
      (N : ℝ) * (w : ℝ) ^ η < 3 * ((net.vertices.length + N : ℕ) : ℝ)

/-- Exact vertex count bound for `boolCircuit1_to_trivalentBitNet`:
`vertices.length ≤ n + 4 * C.size + 2`. -/
theorem boolCircuit1_to_trivalentBitNet_vertices_le (K : Type*) [CommRing K] {n : ℕ}
    (C : BoolCircuit n 1) :
    (boolCircuit1_to_trivalentBitNet K C).vertices.length ≤ n + 4 * C.size + 2 := by
  unfold boolCircuit1_to_trivalentBitNet pinLastBit
  simp only [List.length_cons, List.length_map]
  have h := (boolCircuit_to_trivalentBitNet_size_linear K C).1
  omega

/-- **Exact `1/12` Bridge from `ManyList` to Unrestricted Full-`B_2` `Cslib` `BoolCircuit`:**
Any `BoolCircuit N 1` deciding `2^w`-word Element Distinctness (`N = 2^w * (2 * w)`) has size
strictly greater than `(1/12) * N * w^η - (1/2) * N - 1/2`. -/
theorem boolCircuit_distinctness_superlinear
    (hOAI : HasManyListDistinctLowerBound (ZMod 2)) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ w : ℕ in Filter.atTop,
      let N := 2 ^ w * (2 * w)
      ∀ (C : BoolCircuit N 1),
        (∀ x, evalBool C x 0 = decide (Function.Injective (unflattenWords (2 ^ w) (2 * w) x))) →
        ((N : ℝ) * (w : ℝ) ^ η - 6 * (N : ℝ) - 6) / 12 < (C.size : ℝ) := by
  rcases hOAI with ⟨η, hη, hEv⟩
  refine ⟨η, hη, hEv.mono fun w hw => ?_⟩
  dsimp only at hw ⊢
  intro C hC
  let net := boolCircuit1_to_trivalentBitNet (ZMod 2) C
  have heval : ∀ x, net.evalNet x = listDistinctTensor (ZMod 2) w x := by
    intro x
    rw [boolCircuit1_to_trivalentBitNet_sound, hC x]
    unfold listDistinctTensor listDistinctWords
    by_cases h : Function.Injective (unflattenWords (2 ^ w) (2 * w) x) <;> simp [h]
  have hlb := hw net heval
  have hv : net.vertices.length ≤ 2 ^ w * (2 * w) + 4 * C.size + 2 :=
    boolCircuit1_to_trivalentBitNet_vertices_le (ZMod 2) C
  have hvr : ((net.vertices.length + 2 ^ w * (2 * w) : ℕ) : ℝ) ≤
      2 * ((2 ^ w * (2 * w) : ℕ) : ℝ) + 4 * (C.size : ℝ) + 2 := by
    have : net.vertices.length + 2 ^ w * (2 * w) ≤ 2 * (2 ^ w * (2 * w)) + 4 * C.size + 2 := by
      omega
    exact_mod_cast this
  linarith

/-- Two-list disjointness indicator over any commutative ring `K`: `1` iff the two lists share no
common element, else `0`. -/
noncomputable def listDisjIndicator (K : Type*) [CommRing K] {α β : Type*}
    (L₁ L₂ : α → β) : K :=
  by classical exact if ∀ i j, L₁ i ≠ L₂ j then 1 else 0

/-- Left list of `2^h` tagged records `(false, (tags i, xs i))` for the 1-call `ListDisj` identity. -/
def listDisjLeft {h : ℕ} (tags xs : Word h → Word h) (i : Word h) :
    Bool × (Word h × Word h) :=
  (false, (tags i, xs i))

/-- Right list of `2^h` `z`-routed target records `(z j, (j, ys j))` for the 1-call `ListDisj`
identity. -/
def listDisjRight {h : ℕ} (ys : Word h → Word h) (z : Word h → Bool) (j : Word h) :
    Bool × (Word h × Word h) :=
  (z j, (j, ys j))

/-- **Theorem 45.3(1) — Exact 1-Call `ListDisj` Signed-Sum Identity (Zero `Nodup` Precheck!):**
In **EVERY** commutative ring `K` (including `ℤ` and `ZMod 2`), `Tag(h, h)` equals the signed sum
over `z : Word h → Bool` of a **SINGLE** `ListDisj` call — strictly sharper than 2-call `D_{h+1}`
because Pigeonhole enforces `Function.Bijective tags` with ZERO separate `Nodup` precheck! -/
theorem taggedPerm_eq_oneCall_listDisj (K : Type*) [CommRing K] (h : ℕ)
    (tags xs ys : Word h → Word h) :
    taggedPermTensor K h tags xs ys =
      ∑ z : Word h → Bool,
        ((-1 : K) ^ (Finset.univ.filter fun j : Word h => z j = false).card) *
          listDisjIndicator K (listDisjLeft tags xs) (listDisjRight ys z) := by
  classical
  let f : Word h → Bool → K := fun j bit =>
    if bit then 1
    else if ∀ i : Word h, (tags i, xs i) ≠ (j, ys j) then (-1 : K) else 0
  have hterm : ∀ z : Word h → Bool,
      ((-1 : K) ^ (Finset.univ.filter fun j : Word h => z j = false).card) *
        listDisjIndicator K (listDisjLeft tags xs) (listDisjRight ys z) =
      ∏ j : Word h, f j (z j) := by
    intro z
    have hpow : ((-1 : K) ^ (Finset.univ.filter fun j : Word h => z j = false).card) =
        ∏ j : Word h, if z j = false then (-1 : K) else 1 := by
      rw [← Finset.prod_filter (p := fun j => z j = false) (f := fun _ => (-1 : K))]
      simp [Finset.prod_const]
    have hdisj : (∀ i j : Word h, listDisjLeft tags xs i ≠ listDisjRight ys z j) ↔
        ∀ j : Word h, z j = false → ∀ i : Word h, (tags i, xs i) ≠ (j, ys j) := by
      constructor
      · intro H j hzj i heq
        have := H i j
        simp [listDisjLeft, listDisjRight, hzj, heq] at this
      · intro H i j heq
        simp only [listDisjLeft, listDisjRight, Prod.mk.injEq] at heq
        exact H j heq.1.symm i (Prod.ext heq.2.1 heq.2.2)
    have hprod_ind :
        listDisjIndicator K (listDisjLeft tags xs) (listDisjRight ys z) =
          ∏ j : Word h, if (z j = false → ∀ i : Word h, (tags i, xs i) ≠ (j, ys j)) then (1 : K) else 0 := by
      unfold listDisjIndicator
      have hfin : ∀ (P : Word h → Prop) [DecidablePred P],
          (∏ j : Word h, if P j then (1 : K) else 0) = if ∀ j, P j then (1 : K) else 0 := by
        intro P _
        by_cases hp : ∀ j, P j
        · simp [hp]
        · simp only [hp, ↓reduceIte]
          push Not at hp
          rcases hp with ⟨j₀, hj₀⟩
          exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
      rw [hfin]
      exact ite_congr (propext hdisj) (fun _ => rfl) (fun _ => rfl)
    rw [hpow, hprod_ind, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    dsimp only [f]
    cases hz : z j <;> by_cases hall : ∀ i : Word h, (tags i, xs i) ≠ (j, ys j) <;> simp [hall]
  simp_rw [hterm]
  rw [← Fintype.prod_sum f]
  have hinner : ∀ j : Word h,
      (∑ bit : Bool, f j bit) = if ∃ i : Word h, tags i = j ∧ xs i = ys j then (1 : K) else 0 := by
    intro j
    simp only [f, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    by_cases hex : ∃ i : Word h, tags i = j ∧ xs i = ys j
    · have hnot : ¬ ∀ i : Word h, (tags i, xs i) ≠ (j, ys j) := by
        push Not; rcases hex with ⟨i, h1, h2⟩; exact ⟨i, Prod.ext h1 h2⟩
      simp only [hex, hnot, ↓reduceIte]; ring
    · have hall : ∀ i : Word h, (tags i, xs i) ≠ (j, ys j) := by
        intro i hpair
        exact hex ⟨i, (Prod.mk.inj hpair).1, (Prod.mk.inj hpair).2⟩
      simp only [hex, ↓reduceIte]
      rw [ite_eq_left_iff.mpr (fun hn => absurd hall hn)]
      ring
  simp_rw [hinner]
  have hfin : (∏ j : Word h, if ∃ i : Word h, tags i = j ∧ xs i = ys j then (1 : K) else 0) =
      if ∀ j : Word h, ∃ i : Word h, tags i = j ∧ xs i = ys j then (1 : K) else 0 := by
    by_cases hp : ∀ j : Word h, ∃ i : Word h, tags i = j ∧ xs i = ys j
    · simp [hp]
    · simp only [hp, ↓reduceIte]
      push Not at hp
      rcases hp with ⟨j₀, hj₀⟩
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      have hnot : ¬ ∃ i : Word h, tags i = j₀ ∧ xs i = ys j₀ := by
        rintro ⟨i, h1, h2⟩; exact hj₀ i h1 h2
      simp only [hnot, ↓reduceIte]
  rw [hfin]
  unfold taggedPermTensor
  have hpigeon : (Function.Bijective tags ∧ ∀ i : Word h, xs i = ys (tags i)) ↔
      ∀ j : Word h, ∃ i : Word h, tags i = j ∧ xs i = ys j := by
    constructor
    · rintro ⟨hbij, hxy⟩ j
      obtain ⟨i, hi⟩ := hbij.2 j
      exact ⟨i, hi, by rw [hxy i, hi]⟩
    · intro H
      have hsurj : Function.Surjective tags := fun j =>
        let ⟨i, hi, _⟩ := H j; ⟨i, hi⟩
      have hbij : Function.Bijective tags :=
        (Fintype.bijective_iff_surjective_and_card tags).mpr ⟨hsurj, rfl⟩
      refine ⟨hbij, fun i => ?_⟩
      obtain ⟨i', hi', hxy'⟩ := H (tags i)
      have hii' : i' = i := hbij.1 hi'
      simpa [hii'] using hxy'
  exact ite_congr (propext hpigeon) (fun _ => rfl) (fun _ => rfl)

/-- Direct `ℤ` specialization of `taggedPerm_eq_oneCall_listDisj`. -/
theorem taggedPerm_eq_oneCall_listDisj_int (h : ℕ) (tags xs ys : Word h → Word h) :
    taggedPermTensor ℤ h tags xs ys =
      ∑ z : Word h → Bool,
        ((-1 : ℤ) ^ (Finset.univ.filter fun j : Word h => z j = false).card) *
          listDisjIndicator ℤ (listDisjLeft tags xs) (listDisjRight ys z) :=
  taggedPerm_eq_oneCall_listDisj ℤ h tags xs ys

/-- Direct `𝔽₂ = ZMod 2` specialization of `taggedPerm_eq_oneCall_listDisj` (where `-1 = 1`). -/
theorem taggedPerm_eq_oneCall_listDisj_f2 (h : ℕ) (tags xs ys : Word h → Word h) :
    taggedPermTensor (ZMod 2) h tags xs ys =
      ∑ z : Word h → Bool,
        listDisjIndicator (ZMod 2) (listDisjLeft tags xs) (listDisjRight ys z) := by
  rw [taggedPerm_eq_oneCall_listDisj (ZMod 2) h tags xs ys]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hneg : (-1 : ZMod 2) = 1 := by decide
  rw [hneg, one_pow, one_mul]

/-- `3SUM` predicate on a tuple of natural numbers `v : Fin k → ℕ`:
there exist three pairwise distinct indices `i, j, l` with `v i + v j = v l`. -/
def HasThreeSum {k : ℕ} (v : Fin k → ℕ) : Prop :=
  ∃ i j l : Fin k, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ v i + v j = v l

/-- Zero-gate bit-prefix lift for `3SUM`: prepend `0` at index `0` and add MSB `M = 2^m` to
each of the `n` `m`-bit words. -/
def threeSumBitPrefixLift {n m : ℕ} (u : Fin n → Word m) : Fin (n + 1) → ℕ :=
  Fin.cases 0 (fun i => 2 ^ m + decodeNat (u i))

/-- **Theorem 45.3(2) — Exact Zero-Gate `3SUM` Bit-Prefix Reduction:**
Because `(2^m + u_i) + (2^m + u_j) ≥ 2^(m+1) > 2^(m+1) - 1 ≥ 2^m + u_l`, no three nonzero
entries can ever sum, so the ONLY possible `3SUM` triples use `0` and certify a duplicate word! -/
theorem listDistinct_iff_not_threeSum_bitPrefix {n m : ℕ} (u : Fin n → Word m) :
    Function.Injective u ↔ ¬ HasThreeSum (threeSumBitPrefixLift u) := by
  constructor
  · intro hinj ⟨i, j, l, hij, hil, hjl, hsum⟩
    cases l using Fin.cases with
    | zero =>
        cases i using Fin.cases with
        | zero => exact hil rfl
        | succ i' =>
            simp only [threeSumBitPrefixLift, Fin.cases_zero, Fin.cases_succ] at hsum
            have hpow : 0 < 2 ^ m := Nat.two_pow_pos m
            omega
    | succ l' =>
        cases i using Fin.cases with
        | zero =>
            cases j using Fin.cases with
            | zero => exact hij rfl
            | succ j' =>
                simp only [threeSumBitPrefixLift, Fin.cases_zero, Fin.cases_succ, zero_add] at hsum
                have hdec : decodeNat (u j') = decodeNat (u l') := by omega
                have hjl' : j' = l' := hinj (decodeNat_injective hdec)
                exact hjl (congrArg Fin.succ hjl')
        | succ i' =>
            cases j using Fin.cases with
            | zero =>
                simp only [threeSumBitPrefixLift, Fin.cases_zero, Fin.cases_succ, add_zero] at hsum
                have hdec : decodeNat (u i') = decodeNat (u l') := by omega
                have hil' : i' = l' := hinj (decodeNat_injective hdec)
                exact hil (congrArg Fin.succ hil')
            | succ j' =>
                simp only [threeSumBitPrefixLift, Fin.cases_succ] at hsum
                have hlt : decodeNat (u l') < 2 ^ m := decodeNat_lt (u l')
                omega
  · intro hno i j hEq
    by_contra hne
    apply hno
    refine ⟨0, i.succ, j.succ, (Fin.succ_ne_zero i).symm, (Fin.succ_ne_zero j).symm,
      fun h => hne (Fin.succ_injective _ h), ?_⟩
    simp [threeSumBitPrefixLift, hEq]

/-- Input-wiring map implementing `threeSumBitPrefixLift` on flattened `((n + 1) * (m + 1))`-bit
inputs with ZERO extra gates: slot `0` is wired to `false` (value `0`), slot `i + 1` has low `m`
bits wired to word `i` and MSB bit `m` wired to constant `true` (value `2^m + u_i`). -/
def threeSumInMap (n m : ℕ) : Fin ((n + 1) * (m + 1)) → Bool ⊕ Fin (n * m) := fun idx =>
  let q := idx.val / (m + 1)
  let r := idx.val % (m + 1)
  if hq : q = 0 then .inl false
  else if hr : r < m then
    .inr ⟨(q - 1) * m + r, by
      have hqlt : q < n + 1 := Nat.div_lt_of_lt_mul (Nat.mul_comm (n + 1) (m + 1) ▸ idx.isLt)
      have hq_pos : 0 < q := Nat.pos_of_ne_zero hq
      have hq1 : q - 1 + 1 ≤ n := by
        rw [Nat.sub_add_cancel hq_pos]
        exact Nat.le_of_lt_succ hqlt
      have hmul : (q - 1 + 1) * m ≤ n * m := Nat.mul_le_mul_right m hq1
      rw [Nat.add_mul, one_mul] at hmul
      exact lt_of_lt_of_le (Nat.add_lt_add_left hr _) hmul⟩
  else .inl true

private theorem decodeNat_snoc_bit {m : ℕ} (w : Word m) (msb : Bool) :
    decodeNat (fun k : Fin (m + 1) => if hk : k.val < m then w ⟨k.val, hk⟩ else msb) =
      decodeNat w + if msb then 2 ^ m else 0 := by
  unfold decodeNat
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.isLt, ↓reduceDIte, Fin.eta, Fin.val_last, lt_self_iff_false]

/-- **Full-`B_2` `BoolCircuit` Superlinear Lower Bound for `3SUM` (Theorem 45.3(2)):**
Every unrestricted full-`B_2` Boolean circuit deciding `3SUM` on `2^w + 1` words of width `2w + 1`
has size `Ω(N (log N)^η)` unconditionally from `HasManyListDistinctLowerBound (ZMod 2)`!
Pinning the compiled output wire to `false` implements negation with ZERO extra gates! -/
theorem boolCircuit_3sum_superlinear
    (hOAI : HasManyListDistinctLowerBound (ZMod 2)) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ w : ℕ in Filter.atTop,
      let N := 2 ^ w * (2 * w)
      ∀ (C : BoolCircuit ((2 ^ w + 1) * (2 * w + 1)) 1),
        (∀ y, evalBool C y 0 =
          @decide (HasThreeSum (fun i : Fin (2 ^ w + 1) =>
            decodeNat (unflattenWords (2 ^ w + 1) (2 * w + 1) y i))) (Classical.propDecidable _)) →
        ((N : ℝ) * (w : ℝ) ^ η - 6 * (N : ℝ) - 18) / 12 < (C.size : ℝ) := by
  rcases hOAI with ⟨η, hη, hEv⟩
  refine ⟨η, hη, hEv.mono fun w hw => ?_⟩
  dsimp only at hw ⊢
  intro C hC
  let Csub : BoolCircuit (2 ^ w * (2 * w)) 1 :=
    boolCircuit_substPosConst C (threeSumInMap (2 ^ w) (2 * w))
  let net : TrivalentBitNet (ZMod 2) (2 ^ w * (2 * w)) :=
    pinLastBit (boolCircuit_to_trivalentBitNet (ZMod 2) Csub)
      (boolCircuit_to_trivalentBitNet_ext_exact (ZMod 2) Csub (Fin.last _)) false
  have hnet_eval : ∀ x, net.evalNet x = listDistinctTensor (ZMod 2) w x := by
    intro x
    unfold net
    rw [evalNet_pinLastBit]
    have hsnoc : Fin.snoc x false = Fin.append x (fun _ : Fin 1 => false) := by
      funext i
      cases i using Fin.lastCases with
      | last =>
          have h : Fin.last (2 ^ w * (2 * w)) = Fin.natAdd (2 ^ w * (2 * w)) (0 : Fin 1) := by ext; simp
          rw [Fin.snoc_last, h, Fin.append_right]
      | cast j =>
          have h : j.castSucc = Fin.castAdd 1 j := by ext; simp
          rw [Fin.snoc_castSucc, h, Fin.append_left]
    rw [hsnoc, boolCircuit_to_trivalentBitNet_sound]
    have hwords : (fun i : Fin (2 ^ w + 1) =>
        decodeNat (unflattenWords (2 ^ w + 1) (2 * w + 1)
          (evalInMap (threeSumInMap (2 ^ w) (2 * w)) x) i)) =
        threeSumBitPrefixLift (unflattenWords (2 ^ w) (2 * w) x) := by
      funext i
      cases i using Fin.cases with
      | zero =>
          have hzero : unflattenWords (2 ^ w + 1) (2 * w + 1)
              (evalInMap (threeSumInMap (2 ^ w) (2 * w)) x) 0 = fun _ => false := by
            funext r
            unfold unflattenWords evalInMap threeSumInMap
            have hle : r.val ≤ 2 * w := Nat.le_of_lt_succ r.isLt
            simp [hle]
          rw [hzero]
          simp [decodeNat, threeSumBitPrefixLift]
      | succ i' =>
          have hword : unflattenWords (2 ^ w + 1) (2 * w + 1)
              (evalInMap (threeSumInMap (2 ^ w) (2 * w)) x) i'.succ =
              fun k : Fin (2 * w + 1) =>
                if hk : k.val < 2 * w then unflattenWords (2 ^ w) (2 * w) x i' ⟨k.val, hk⟩ else true := by
            funext r
            unfold unflattenWords evalInMap threeSumInMap
            have hdiv : ((i'.val + 1) * (2 * w + 1) + r.val) / (2 * w + 1) = i'.val + 1 := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
                Nat.div_eq_of_lt r.isLt, zero_add]
            have hmod : ((i'.val + 1) * (2 * w + 1) + r.val) % (2 * w + 1) = r.val := by
              rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
            simp only [Fin.val_succ, hdiv, hmod, Nat.succ_ne_zero, ↓reduceDIte,
              Nat.add_sub_cancel]
            split_ifs with hr <;> rfl
          rw [hword, decodeNat_snoc_bit]
          simp [threeSumBitPrefixLift, add_comm]
    have hiff_out : ((fun _ : Fin 1 => false) = evalBool Csub x) ↔
        Function.Injective (unflattenWords (2 ^ w) (2 * w) x) := by
      have hsub : evalBool Csub x 0 =
          @decide (HasThreeSum (threeSumBitPrefixLift (unflattenWords (2 ^ w) (2 * w) x)))
            (Classical.propDecidable _) := by
        dsimp only [Csub]
        rw [eval_boolCircuit_substPosConst, hC, hwords]
      have h1 : ((fun _ : Fin 1 => false) = evalBool Csub x) ↔ evalBool Csub x 0 = false := by
        constructor
        · intro h; exact (congrFun h 0).symm
        · intro h; funext j; fin_cases j; exact h.symm
      rw [h1, hsub, decide_eq_false_iff_not]
      exact (listDistinct_iff_not_threeSum_bitPrefix (unflattenWords (2 ^ w) (2 * w) x)).symm
    unfold listDistinctTensor listDistinctWords
    exact ite_congr (propext hiff_out) (fun _ => rfl) (fun _ => rfl)
  have hlb := hw net hnet_eval
  have hv_sub : net.vertices.length ≤ 2 ^ w * (2 * w) + 4 * Csub.size + 2 := by
    unfold net pinLastBit
    simp only [List.length_cons, List.length_map]
    have h := (boolCircuit_to_trivalentBitNet_size_linear (ZMod 2) Csub).1
    omega
  have hsize_sub : Csub.size ≤ C.size + 1 := by
    have hcons := simplifyProgram_size_add_eliminated (threeSumInMap (2 ^ w) (2 * w)) C.program
    dsimp only [Csub, boolCircuit_substPosConst]
    cases (simplifyProgram (threeSumInMap (2 ^ w) (2 * w)) C.program).env (C.outputs 0) <;>
      dsimp only <;> omega
  have hvr : ((net.vertices.length + 2 ^ w * (2 * w) : ℕ) : ℝ) ≤
      2 * ((2 ^ w * (2 * w) : ℕ) : ℝ) + 4 * (C.size : ℝ) + 6 := by
    have : net.vertices.length + 2 ^ w * (2 * w) ≤ 2 * (2 ^ w * (2 * w)) + 4 * C.size + 6 := by
      omega
    exact_mod_cast this
  linarith

/-- `k`-Distinctness predicate: no value appears `≥ k` times. -/
def IsKDistinct {ι α : Type*} [Fintype ι] [DecidableEq α] (k : ℕ) (f : ι → α) : Prop :=
  ∀ a : α, (Finset.univ.filter fun x : ι => f x = a).card < k

/-- Zero-gate `(k - 1)`-duplication of an `n`-element list `u`. -/
def dupWords (k : ℕ) {n : ℕ} {α : Type*} (u : Fin n → α) : Fin n × Fin (k - 1) → α :=
  fun p => u p.1

/-- **Theorem 45.3(3) — Exact Zero-Gate `k-Distinctness` Duplication Equivalence (`k ≥ 2`):**
Duplicating every input word `k - 1` times maps any duplicate (`≥ 2` occurrences) to
`≥ 2 * (k - 1) ≥ k` occurrences while keeping distinct words at `k - 1 < k` occurrences! -/
theorem listDistinct_iff_kDistinct_dup {n : ℕ} {α : Type*} [DecidableEq α]
    (k : ℕ) (hk : 2 ≤ k) (u : Fin n → α) :
    Function.Injective u ↔ IsKDistinct k (dupWords k u) := by
  have hcard : ∀ a : α,
      (Finset.univ.filter fun p : Fin n × Fin (k - 1) => dupWords k u p = a).card =
        (Finset.univ.filter fun i : Fin n => u i = a).card * (k - 1) := by
    intro a
    have heq : (Finset.univ.filter fun p : Fin n × Fin (k - 1) => dupWords k u p = a) =
        (Finset.univ.filter fun i : Fin n => u i = a) ×ˢ (Finset.univ : Finset (Fin (k - 1))) := by
      ext ⟨i, j⟩
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_filter]
      simp [dupWords]
    rw [heq, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  constructor
  · intro hinj a
    rw [hcard a]
    have hle1 : (Finset.univ.filter fun i : Fin n => u i = a).card ≤ 1 :=
      Finset.card_le_one.mpr fun i hi j hj => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
        exact hinj (hi.trans hj.symm)
    have hmul : (Finset.univ.filter fun i : Fin n => u i = a).card * (k - 1) ≤ 1 * (k - 1) :=
      Nat.mul_le_mul_right (k - 1) hle1
    omega
  · intro hkd i j hEq
    by_contra hne
    have hlt := hkd (u i)
    rw [hcard (u i)] at hlt
    have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ.filter fun idx : Fin n => u idx = u i := by
      intro idx hidx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hidx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hidx with rfl | rfl
      · rfl
      · exact hEq.symm
    have hge2 : 2 ≤ (Finset.univ.filter fun idx : Fin n => u idx = u i).card := by
      have hpair : ({i, j} : Finset (Fin n)).card = 2 := Finset.card_pair hne
      calc 2 = ({i, j} : Finset (Fin n)).card := hpair.symm
        _ ≤ (Finset.univ.filter fun idx : Fin n => u idx = u i).card := Finset.card_le_card hsub
    have hmul : 2 * (k - 1) ≤ (Finset.univ.filter fun idx : Fin n => u idx = u i).card * (k - 1) :=
      Nat.mul_le_mul_right (k - 1) hge2
    omega

/-- Specialization of `listDistinct_iff_kDistinct_dup` to `Tri-Distinctness` (`k = 3`). -/
theorem listDistinct_iff_triDistinct_dup {n : ℕ} {α : Type*} [DecidableEq α] (u : Fin n → α) :
    Function.Injective u ↔ IsKDistinct 3 (dupWords 3 u) :=
  listDistinct_iff_kDistinct_dup 3 (by decide) u

/-- Input-wiring map duplicating each of `n` `m`-bit words `k - 1` times with ZERO extra gates. -/
def kDupInMap (k n m : ℕ) (_hk : 2 ≤ k) :
    Fin ((n * (k - 1)) * m) → Bool ⊕ Fin (n * m) := fun idx =>
  if hm : m = 0 then
    False.elim (by have := idx.isLt; subst hm; simp at this)
  else
    let wordIdx := idx.val / m
    let bitIdx := idx.val % m
    let origWord := wordIdx / (k - 1)
    .inr ⟨origWord * m + bitIdx, by
      have hw : wordIdx < n * (k - 1) := Nat.div_lt_of_lt_mul (Nat.mul_comm (n * (k - 1)) m ▸ idx.isLt)
      have ho : origWord < n := Nat.div_lt_of_lt_mul (Nat.mul_comm n (k - 1) ▸ hw)
      have ho1 : origWord + 1 ≤ n := ho
      have hmul : (origWord + 1) * m ≤ n * m := Nat.mul_le_mul_right m ho1
      have hbm : bitIdx < m := Nat.mod_lt _ (Nat.pos_of_ne_zero hm)
      rw [Nat.add_mul, one_mul] at hmul
      omega⟩

/-- **Full-`B_2` `BoolCircuit` Superlinear Lower Bound for `k-Distinctness` (`k ≥ 2`, Theorem 45.3(3)):**
Every unrestricted full-`B_2` Boolean circuit deciding `k-Distinctness` on `(k - 1) * 2^w` words of
width `2w` has size `Ω(N (log N)^η)` unconditionally from `HasManyListDistinctLowerBound (ZMod 2)`! -/
theorem boolCircuit_kDistinct_superlinear (k : ℕ) (hk : 2 ≤ k)
    (hOAI : HasManyListDistinctLowerBound (ZMod 2)) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ w : ℕ in Filter.atTop,
      let N := 2 ^ w * (2 * w)
      ∀ (C : BoolCircuit ((2 ^ w * (k - 1)) * (2 * w)) 1),
        (∀ y, evalBool C y 0 =
          @decide (IsKDistinct k (unflattenWords (2 ^ w * (k - 1)) (2 * w) y))
            (Classical.propDecidable _)) →
        ((N : ℝ) * (w : ℝ) ^ η - 6 * (N : ℝ) - 18) / 12 < (C.size : ℝ) := by
  obtain ⟨η, hη, hEv⟩ := boolCircuit_distinctness_superlinear hOAI
  refine ⟨η, hη, (hEv.and (Filter.eventually_ge_atTop 1)).mono fun w ⟨hw, hw1⟩ => ?_⟩
  dsimp only at hw ⊢
  intro C hC
  let Csub : BoolCircuit (2 ^ w * (2 * w)) 1 :=
    boolCircuit_substPosConst C (kDupInMap k (2 ^ w) (2 * w) hk)
  have heval : ∀ x, evalBool Csub x 0 =
      decide (Function.Injective (unflattenWords (2 ^ w) (2 * w) x)) := by
    intro x
    rw [eval_boolCircuit_substPosConst, hC]
    have h2w : 2 * w ≠ 0 := by omega
    let eqIdx : Fin (2 ^ w * (k - 1)) ≃ Fin (2 ^ w) × Fin (k - 1) :=
      finProdFinEquiv.symm
    have hwords : ∀ idx : Fin (2 ^ w * (k - 1)),
        unflattenWords (2 ^ w * (k - 1)) (2 * w)
          (evalInMap (kDupInMap k (2 ^ w) (2 * w) hk) x) idx =
        dupWords k (unflattenWords (2 ^ w) (2 * w) x) (eqIdx idx) := by
      intro idx
      funext b
      unfold unflattenWords evalInMap kDupInMap dupWords
      simp only [h2w, ↓reduceDIte]
      have hdiv : (idx.val * (2 * w) + b.val) / (2 * w) = idx.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
          Nat.div_eq_of_lt b.isLt, zero_add]
      have hmod : (idx.val * (2 * w) + b.val) % (2 * w) = b.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.isLt]
      simp only [hdiv, hmod]
      congr 1
    have hkd_iff :
        IsKDistinct k (unflattenWords (2 ^ w * (k - 1)) (2 * w)
          (evalInMap (kDupInMap k (2 ^ w) (2 * w) hk) x)) ↔
        IsKDistinct k (dupWords k (unflattenWords (2 ^ w) (2 * w) x)) := by
      unfold IsKDistinct
      refine forall_congr' fun a => ?_
      have hcard :
          (Finset.univ.filter fun idx : Fin (2 ^ w * (k - 1)) =>
            unflattenWords (2 ^ w * (k - 1)) (2 * w)
              (evalInMap (kDupInMap k (2 ^ w) (2 * w) hk) x) idx = a).card =
          (Finset.univ.filter fun p : Fin (2 ^ w) × Fin (k - 1) =>
            dupWords k (unflattenWords (2 ^ w) (2 * w) x) p = a).card := by
        refine Finset.card_bij (fun idx _ => eqIdx idx) ?_ ?_ ?_
        · intro idx hidx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
          rwa [← hwords idx]
        · intro i₁ _ i₂ _ h; exact eqIdx.injective h
        · intro p hp
          refine ⟨eqIdx.symm p, ?_, eqIdx.apply_symm_apply p⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          rw [hwords, eqIdx.apply_symm_apply]; exact hp
      rw [hcard]
    have hiff := (listDistinct_iff_kDistinct_dup k hk (unflattenWords (2 ^ w) (2 * w) x)).trans
      hkd_iff.symm
    by_cases h : Function.Injective (unflattenWords (2 ^ w) (2 * w) x)
    · rw [@decide_eq_true _ (Classical.propDecidable _) (hiff.mp h), decide_eq_true h]
    · rw [@decide_eq_false _ (Classical.propDecidable _) (fun H => h (hiff.mpr H)), decide_eq_false h]
  have hlb := hw Csub heval
  have hsize_sub : Csub.size ≤ C.size + 1 := by
    have hcons := simplifyProgram_size_add_eliminated (kDupInMap k (2 ^ w) (2 * w) hk) C.program
    dsimp only [Csub, boolCircuit_substPosConst]
    cases (simplifyProgram (kDupInMap k (2 ^ w) (2 * w) hk) C.program).env (C.outputs 0) <;>
      dsimp only <;> omega
  have hcr : (Csub.size : ℝ) ≤ (C.size : ℝ) + 1 := by exact_mod_cast hsize_sub
  linarith

/-! ## Part 4. Theorem 45.4 — Deterministic 3-Call `PermTag → ParityPM_SimpleEdgeList` & `n = 4` Split -/

/-- Simple bipartite edge set formed by deduplicating the edge list `[(u i, v i) | i : Fin n]`. -/
def matchEdges {n : ℕ} (u v : Fin n → Fin n) : Finset (Fin n × Fin n) :=
  Finset.univ.image fun i : Fin n => (u i, v i)

/-- The finite set of all perfect matchings (permutations `π`) contained in a simple bipartite
edge set `S ⊆ Fin n × Fin n`. -/
def bipartitePMs {n : ℕ} (S : Finset (Fin n × Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun π => ∀ i : Fin n, (i, π i) ∈ S

/-- Simple-graph parity of perfect matchings (`det_{𝔽₂}` of the deduplicated bipartite adjacency
matrix): `true` iff `(bipartitePMs S).card` is odd. -/
def parityPM_simple {n : ℕ} (S : Finset (Fin n × Fin n)) : Bool :=
  decide (Odd (bipartitePMs S).card)

/-- Permutation-restricted tag indicator `PermTag(n)`: `true` iff `a` and `x` are bijections and
`q i = x (a i)` for all `i` (equivalently `matchEdges a q = matchEdges id x` are matching bijections). -/
def permTagIndicator {n : ℕ} (a q x : Fin n → Fin n) : Bool :=
  decide (Function.Bijective a ∧ Function.Bijective x ∧ ∀ i : Fin n, q i = x (a i))

private theorem bipartitePMs_graph_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    bipartitePMs (matchEdges id σ) = {σ} := by
  ext π
  simp only [bipartitePMs, matchEdges, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_image, id_eq, Finset.mem_singleton]
  constructor
  · intro h
    refine Equiv.ext fun i => ?_
    obtain ⟨j, hj⟩ := h i
    rcases Prod.mk.inj hj with ⟨rfl, h2⟩
    exact h2.symm
  · rintro rfl i
    exact ⟨i, rfl⟩

private theorem matchEdges_eq_graph_of_bijective {n : ℕ} {u v : Fin n → Fin n}
    (hu : Function.Bijective u) (hv : Function.Bijective v) :
    matchEdges u v = matchEdges id ((Equiv.ofBijective u hu).symm.trans (Equiv.ofBijective v hv)) := by
  ext ⟨r, c⟩
  let eu : Fin n ≃ Fin n := Equiv.ofBijective u hu
  let ev : Fin n ≃ Fin n := Equiv.ofBijective v hv
  simp only [matchEdges, Finset.mem_image, Finset.mem_univ, true_and, id_eq, Prod.mk.injEq,
    Equiv.trans_apply]
  constructor
  · rintro ⟨i, rfl, rfl⟩
    refine ⟨u i, rfl, ?_⟩
    change ev (eu.symm (eu i)) = v i
    rw [eu.symm_apply_apply]; rfl
  · rintro ⟨j, rfl, rfl⟩
    refine ⟨eu.symm j, eu.apply_symm_apply j, rfl⟩

private theorem parityPM_simple_matchEdges_iff {n : ℕ} (u v : Fin n → Fin n) :
    parityPM_simple (matchEdges u v) = true ↔ Function.Bijective u ∧ Function.Bijective v := by
  constructor
  · intro h
    simp only [parityPM_simple, decide_eq_true_eq] at h
    have hne : (bipartitePMs (matchEdges u v)).Nonempty := by
      rcases h with ⟨k, hk⟩
      exact Finset.card_pos.mp (by omega)
    obtain ⟨π, hπ⟩ := hne
    simp only [bipartitePMs, matchEdges, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image] at hπ
    have hu_surj : Function.Surjective u := fun r =>
      let ⟨i, hi⟩ := hπ r; ⟨i, (Prod.mk.inj hi).1⟩
    have hv_surj : Function.Surjective v := fun c =>
      let ⟨i, hi⟩ := hπ (π.symm c)
      ⟨i, by rw [(Prod.mk.inj hi).2, π.apply_symm_apply]⟩
    exact ⟨(Fintype.bijective_iff_surjective_and_card u).mpr ⟨hu_surj, rfl⟩,
      (Fintype.bijective_iff_surjective_and_card v).mpr ⟨hv_surj, rfl⟩⟩
  · rintro ⟨hu, hv⟩
    let σ : Equiv.Perm (Fin n) := (Equiv.ofBijective u hu).symm.trans (Equiv.ofBijective v hv)
    rw [matchEdges_eq_graph_of_bijective hu hv, parityPM_simple, bipartitePMs_graph_perm σ,
      Finset.card_singleton]
    decide

private theorem even_card_bipartitePMs_union_of_ne {n : ℕ} {σ₁ σ₂ : Equiv.Perm (Fin n)}
    (hne : σ₁ ≠ σ₂) :
    Even (bipartitePMs (matchEdges id σ₁ ∪ matchEdges id σ₂)).card := by
  classical
  -- Pick a witness i₀ where σ₁ i₀ ≠ σ₂ i₀, and let O be its orbit under τ = σ₁⁻¹ ∘ σ₂.
  have hex : ∃ i : Fin n, σ₁ i ≠ σ₂ i := by
    by_contra hall
    push Not at hall
    exact hne (Equiv.ext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  let τ : Equiv.Perm (Fin n) := σ₂.trans σ₁.symm
  have hτ_apply : ∀ j, σ₁ (τ j) = σ₂ j := fun j => σ₁.apply_symm_apply (σ₂ j)
  let inOrb : Fin n → Prop := fun j => ∃ k : ℕ, (τ ^ k) i₀ = j
  have hi₀_orb : inOrb i₀ := ⟨0, rfl⟩
  have horb_step : ∀ j, inOrb j → inOrb (τ j) := by
    rintro j ⟨k, rfl⟩
    refine ⟨k + 1, ?_⟩
    rw [pow_succ']
    rfl
  -- Any π ∈ PMs(σ₁ ∪ σ₂) maps every j to σ₁ j or σ₂ j.
  have hmem_iff : ∀ π : Equiv.Perm (Fin n),
      π ∈ bipartitePMs (matchEdges id σ₁ ∪ matchEdges id σ₂) ↔
        ∀ j : Fin n, π j = σ₁ j ∨ π j = σ₂ j := by
    intro π
    simp only [bipartitePMs, matchEdges, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_image, id_eq, Prod.mk.injEq]
    refine forall_congr' fun j => ?_
    constructor
    · rintro (⟨k, rfl, h2⟩ | ⟨k, rfl, h2⟩)
      · left; exact h2.symm
      · right; exact h2.symm
    · rintro (h1 | h2)
      · left; exact ⟨j, rfl, h1.symm⟩
      · right; exact ⟨j, rfl, h2.symm⟩
  -- Key rigidity along the cycle O: if π j = σ₂ j and σ₁ j ≠ σ₂ j, then π (τ j) = σ₂ (τ j);
  -- and if π j = σ₁ j, then π (τ j) = σ₁ (τ j) (since σ₂ (τ⁻¹ j) = σ₁ j forces the reverse!).
  have hconst_on_orb : ∀ π ∈ bipartitePMs (matchEdges id σ₁ ∪ matchEdges id σ₂),
      (∀ j, inOrb j → π j = σ₁ j) ∨ (∀ j, inOrb j → π j = σ₂ j) := by
    intro π hπ
    have hchoice := (hmem_iff π).mp hπ
    have hprop2 : ∀ j, π j = σ₂ j → σ₁ j ≠ σ₂ j → π (τ j) = σ₂ (τ j) := by
      intro j h2 hdiff
      rcases hchoice (τ j) with h1' | h2'
      · exfalso
        have hinj : τ j = j := π.injective (by rw [h1', hτ_apply j, h2])
        exact hdiff (by rw [← hτ_apply j, hinj])
      · exact h2'
    have horb_ne : ∀ j, inOrb j → σ₁ j ≠ σ₂ j := by
      rintro j ⟨k, rfl⟩
      induction k with
      | zero => simpa using hi₀
      | succ k ih =>
          intro hEq
          have hfix : τ ((τ ^ k) i₀) = (τ ^ k) i₀ := by
            have h1 : σ₁ (τ ((τ ^ (k + 1)) i₀)) = σ₁ ((τ ^ (k + 1)) i₀) := by
              rw [hτ_apply]; exact hEq.symm
            have h2 := σ₁.injective h1
            have h3 : (τ ^ (k + 1)) i₀ = τ ((τ ^ k) i₀) := by rw [pow_succ']; rfl
            rw [h3] at h2
            exact τ.injective h2
          exact ih (by rw [← hτ_apply, hfix])
    rcases hchoice i₀ with h1₀ | h2₀
    · left
      -- If π i₀ = σ₁ i₀, then π cannot equal σ₂ at any point in O (else propagating forward
      -- around the finite cycle returns to i₀ and forces π i₀ = σ₂ i₀, contradicting σ₁ i₀ ≠ σ₂ i₀!).
      intro j hj
      rcases hchoice j with hj1 | hj2
      · exact hj1
      · exfalso
        -- Propagate π ((τ^m) j) = σ₂ ((τ^m) j) for all m : ℕ
        have hfwd : ∀ m : ℕ, π ((τ ^ m) j) = σ₂ ((τ ^ m) j) := by
          intro m
          induction m with
          | zero => simpa using hj2
          | succ m ih =>
              have hmem_m : inOrb ((τ ^ m) j) := by
                rcases hj with ⟨k, rfl⟩
                exact ⟨m + k, by rw [pow_add]; rfl⟩
              have hstep := hprop2 ((τ ^ m) j) ih (horb_ne _ hmem_m)
              simpa [pow_succ'] using hstep
        -- Since τ is a finite permutation, τ ^ (orderOf τ) = 1, so some power returns from j to i₀!
        rcases hj with ⟨k, rfl⟩
        let ord := orderOf τ
        have hord_pos : 0 < ord := orderOf_pos τ
        have hmul : k ≤ k * ord := Nat.le_mul_of_pos_right k hord_pos
        let m := k * ord - k
        have hret : (τ ^ m) ((τ ^ k) i₀) = i₀ := by
          have hpow : (τ ^ m) ((τ ^ k) i₀) = (τ ^ (m + k)) i₀ := by
            rw [pow_add]; rfl
          rw [hpow, Nat.sub_add_cancel hmul, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
          rfl
        have hcontra := hfwd m
        rw [hret, h1₀] at hcontra
        exact hi₀ hcontra
    · right
      rintro j ⟨k, rfl⟩
      induction k with
      | zero => simpa using h2₀
      | succ k ih =>
          have hstep := hprop2 ((τ ^ k) i₀) ih (horb_ne _ ⟨k, rfl⟩)
          simpa [pow_succ'] using hstep
  -- Define the fixed-point-free involution swapping σ₁|_O ↔ σ₂|_O!
  have himg_orb : ∀ j, inOrb j → inOrb (τ.symm j) := by
    rintro j ⟨k, rfl⟩
    let ord := orderOf τ
    have hord_pos : 0 < ord := orderOf_pos τ
    refine ⟨k + ord - 1, ?_⟩
    have h1 : (τ ^ (k + ord - 1 + 1)) i₀ = (τ ^ k) i₀ := by
      rw [Nat.sub_add_cancel (by omega), pow_add]
      change (τ ^ k) ((τ ^ ord) i₀) = (τ ^ k) i₀
      rw [pow_orderOf_eq_one]; rfl
    apply τ.injective
    rw [τ.apply_symm_apply]
    simpa [pow_succ'] using h1
  let swapFun : Equiv.Perm (Fin n) → Fin n → Fin n := fun π j =>
    if inOrb j then (if π i₀ = σ₁ i₀ then σ₂ j else σ₁ j) else π j
  have hswap_bij : ∀ π ∈ bipartitePMs (matchEdges id σ₁ ∪ matchEdges id σ₂),
      Function.Bijective (swapFun π) := by
    intro π hπ
    rw [Fintype.bijective_iff_injective_and_card, and_iff_left rfl]
    have horb_case := hconst_on_orb π hπ
    intro a b hab
    dsimp only [swapFun] at hab
    by_cases ha : inOrb a <;> by_cases hb : inOrb b <;> simp only [ha, hb, ↓reduceIte] at hab
    · split_ifs at hab with h1
      · exact σ₂.injective hab
      · exact σ₁.injective hab
    · exfalso
      -- swapFun π a lies in σ₁(O) = σ₂(O) = π(O), while π b ∉ π(O)!
      have hmem_pi_O : ∃ a', inOrb a' ∧ π a' = (if π i₀ = σ₁ i₀ then σ₂ a else σ₁ a) := by
        split_ifs with h1
        · have hall1 : ∀ j, inOrb j → π j = σ₁ j := by
            rcases horb_case with h | h
            · exact h
            · exfalso; exact hi₀ (h1.symm.trans (h i₀ hi₀_orb))
          exact ⟨τ a, horb_step a ha, by rw [hall1 _ (horb_step a ha), hτ_apply a]⟩
        · have hall2 : ∀ j, inOrb j → π j = σ₂ j := by
            rcases horb_case with h | h
            · exfalso; exact h1 (h i₀ hi₀_orb)
            · exact h
          exact ⟨τ.symm a, himg_orb a ha, by
            rw [hall2 _ (himg_orb a ha), ← hτ_apply (τ.symm a), τ.apply_symm_apply]⟩
      rcases hmem_pi_O with ⟨a', ha', ha'eq⟩
      have hba' : b = a' := π.injective (hab.symm.trans ha'eq.symm)
      exact hb (hba' ▸ ha')
    · exfalso
      have hmem_pi_O : ∃ b', inOrb b' ∧ π b' = (if π i₀ = σ₁ i₀ then σ₂ b else σ₁ b) := by
        split_ifs with h1
        · have hall1 : ∀ j, inOrb j → π j = σ₁ j := by
            rcases horb_case with h | h
            · exact h
            · exfalso; exact hi₀ (h1.symm.trans (h i₀ hi₀_orb))
          exact ⟨τ b, horb_step b hb, by rw [hall1 _ (horb_step b hb), hτ_apply b]⟩
        · have hall2 : ∀ j, inOrb j → π j = σ₂ j := by
            rcases horb_case with h | h
            · exfalso; exact h1 (h i₀ hi₀_orb)
            · exact h
          exact ⟨τ.symm b, himg_orb b hb, by
            rw [hall2 _ (himg_orb b hb), ← hτ_apply (τ.symm b), τ.apply_symm_apply]⟩
      rcases hmem_pi_O with ⟨b', hb', hb'eq⟩
      have hab' : a = b' := π.injective (hab.trans hb'eq.symm)
      exact ha (hab' ▸ hb')
    · exact π.injective hab
  -- Partition `bipartitePMs` into `S₁ = {π | π i₀ = σ₁ i₀}` and `S₂ = {π | π i₀ = σ₂ i₀}`
  let P := bipartitePMs (matchEdges id σ₁ ∪ matchEdges id σ₂)
  let S₁ := P.filter fun π => π i₀ = σ₁ i₀
  let S₂ := P.filter fun π => π i₀ ≠ σ₁ i₀
  have hsplit : P.card = S₁.card + S₂.card :=
    (Finset.card_filter_add_card_filter_not fun π : Equiv.Perm (Fin n) => π i₀ = σ₁ i₀).symm
  have hcards_eq : S₁.card = S₂.card := by
    refine Finset.card_bij (fun π hπ => Equiv.ofBijective (swapFun π) (hswap_bij π (Finset.mem_filter.mp hπ).1))
      ?_ ?_ ?_
    · intro π hπ
      obtain ⟨hP, h1⟩ := Finset.mem_filter.mp hπ
      refine Finset.mem_filter.mpr ⟨(hmem_iff _).mpr fun j => ?_, ?_⟩
      · dsimp only [Equiv.ofBijective_apply, swapFun]
        by_cases hj : inOrb j
        · simp [hj, h1]
        · simp only [hj, ↓reduceIte]; exact (hmem_iff π).mp hP j
      · dsimp only [Equiv.ofBijective_apply, swapFun]
        simp only [hi₀_orb, h1, ↓reduceIte]
        exact hi₀.symm
    · intro π₁ hπ₁ π₂ hπ₂ hEq
      obtain ⟨hP₁, h1₁⟩ := Finset.mem_filter.mp hπ₁
      obtain ⟨hP₂, h1₂⟩ := Finset.mem_filter.mp hπ₂
      have hall1 : ∀ j, inOrb j → π₁ j = σ₁ j := by
        rcases hconst_on_orb π₁ hP₁ with h | h
        · exact h
        · exfalso; exact hi₀ (h1₁.symm.trans (h i₀ hi₀_orb))
      have hall2 : ∀ j, inOrb j → π₂ j = σ₁ j := by
        rcases hconst_on_orb π₂ hP₂ with h | h
        · exact h
        · exfalso; exact hi₀ (h1₂.symm.trans (h i₀ hi₀_orb))
      refine Equiv.ext fun j => ?_
      by_cases hj : inOrb j
      · rw [hall1 j hj, hall2 j hj]
      · have hjEq := congrFun (congrArg DFunLike.coe hEq) j
        simpa [swapFun, hj] using hjEq
    · intro π hπ
      obtain ⟨hP, hne1⟩ := Finset.mem_filter.mp hπ
      let π' := Equiv.ofBijective (swapFun π) (hswap_bij π hP)
      have hπ'P : π' ∈ P := (hmem_iff π').mpr fun j => by
        dsimp only [π', Equiv.ofBijective_apply, swapFun]
        by_cases hj : inOrb j
        · simp [hj, hne1]
        · simp only [hj, ↓reduceIte]; exact (hmem_iff π).mp hP j
      have hπ'1 : π' i₀ = σ₁ i₀ := by
        simp [π', swapFun, hi₀_orb, hne1]
      refine ⟨π', Finset.mem_filter.mpr ⟨hπ'P, hπ'1⟩, ?_⟩
      have hall2 : ∀ j, inOrb j → π j = σ₂ j := by
        rcases hconst_on_orb π hP with h | h
        · exfalso; exact hne1 (h i₀ hi₀_orb)
        · exact h
      refine Equiv.ext fun j => ?_
      by_cases hj : inOrb j
      · simp [π', swapFun, hj, hπ'1, hall2 j hj]
      · simp [π', swapFun, hj]
  exact ⟨S₁.card, by rw [hsplit, hcards_eq]⟩

/-- **Theorem 45.4(3) — Exact 3-Call Deterministic Zero-Summation `PermTag → ParityPM_SimpleEdgeList`:**
For ALL `n : ℕ` and ALL `a q x : Fin n → Fin n`:
`PermTag(a, q, x) = ParityPM_simple(M_1) && ParityPM_simple(M_2) && ParityPM_simple(M_1 ∪ M_2)`. -/
theorem permTag_eq_threeCall_parityPM_simple (n : ℕ) (a q x : Fin n → Fin n) :
    permTagIndicator a q x =
      (parityPM_simple (matchEdges a q) &&
       parityPM_simple (matchEdges id x) &&
       parityPM_simple (matchEdges a q ∪ matchEdges id x)) := by
  by_cases ha : Function.Bijective a <;> by_cases hx : Function.Bijective x
  · by_cases hq : Function.Bijective q
    · let σ₁ : Equiv.Perm (Fin n) := (Equiv.ofBijective a ha).symm.trans (Equiv.ofBijective q hq)
      let σ₂ : Equiv.Perm (Fin n) := Equiv.ofBijective x hx
      have hm1 : matchEdges a q = matchEdges id σ₁ := matchEdges_eq_graph_of_bijective ha hq
      have hm2 : matchEdges id x = matchEdges id σ₂ := rfl
      have hp1 : parityPM_simple (matchEdges a q) = true :=
        (parityPM_simple_matchEdges_iff a q).mpr ⟨ha, hq⟩
      have hp2 : parityPM_simple (matchEdges id x) = true :=
        (parityPM_simple_matchEdges_iff id x).mpr ⟨Function.bijective_id, hx⟩
      have hσ_iff : σ₁ = σ₂ ↔ ∀ i : Fin n, q i = x (a i) := by
        constructor
        · intro h i
          have := congrFun (congrArg DFunLike.coe h) (a i)
          simpa [σ₁, σ₂, Equiv.trans_apply, Equiv.symm_apply_apply] using this
        · intro h
          refine Equiv.ext fun j => ?_
          obtain ⟨i, rfl⟩ := ha.2 j
          simpa [σ₁, σ₂, Equiv.trans_apply, Equiv.symm_apply_apply] using h i
      rw [hp1, hp2, Bool.true_and, Bool.true_and, hm1, hm2]
      by_cases hEq : σ₁ = σ₂
      · have hrel := hσ_iff.mp hEq
        have hperm : permTagIndicator a q x = true := by
          unfold permTagIndicator
          exact decide_eq_true ⟨ha, hx, hrel⟩
        rw [hperm, hEq, Finset.union_idempotent, parityPM_simple, bipartitePMs_graph_perm σ₂,
          Finset.card_singleton]
        decide
      · have hnot : ¬ ∀ i : Fin n, q i = x (a i) := fun H => hEq (hσ_iff.mpr H)
        have hperm : permTagIndicator a q x = false := by
          unfold permTagIndicator
          exact decide_eq_false (fun H => hnot H.2.2)
        have heven : Even (bipartitePMs (matchEdges id σ₁ ∪ matchEdges id σ₂)).card :=
          even_card_bipartitePMs_union_of_ne hEq
        have hnotodd : ¬ Odd (bipartitePMs (matchEdges id σ₁ ∪ matchEdges id σ₂)).card :=
          Nat.not_odd_iff_even.mpr heven
        rw [hperm, parityPM_simple, decide_eq_false hnotodd]
    · have hp1 : parityPM_simple (matchEdges a q) = false := by
        cases h : parityPM_simple (matchEdges a q)
        · rfl
        · exact absurd ((parityPM_simple_matchEdges_iff a q).mp h).2 hq
      have hnot : ¬ ∀ i : Fin n, q i = x (a i) := by
        intro H
        have hqeq : q = x ∘ a := funext H
        exact hq (hqeq ▸ hx.comp ha)
      have hperm : permTagIndicator a q x = false := by
        unfold permTagIndicator
        exact decide_eq_false (fun H => hnot H.2.2)
      rw [hperm, hp1]; rfl
  · have hp2 : parityPM_simple (matchEdges id x) = false := by
      cases h : parityPM_simple (matchEdges id x)
      · rfl
      · exact absurd ((parityPM_simple_matchEdges_iff id x).mp h).2 hx
    have hperm : permTagIndicator a q x = false := by
      unfold permTagIndicator
      exact decide_eq_false (fun H => hx H.2.1)
    rw [hperm, hp2]; simp
  · have hp1 : parityPM_simple (matchEdges a q) = false := by
      cases h : parityPM_simple (matchEdges a q)
      · rfl
      · exact absurd ((parityPM_simple_matchEdges_iff a q).mp h).1 ha
    have hperm : permTagIndicator a q x = false := by
      unfold permTagIndicator
      exact decide_eq_false (fun H => ha H.1)
    rw [hperm, hp1]; rfl
  · have hp1 : parityPM_simple (matchEdges a q) = false := by
      cases h : parityPM_simple (matchEdges a q)
      · rfl
      · exact absurd ((parityPM_simple_matchEdges_iff a q).mp h).1 ha
    have hperm : permTagIndicator a q x = false := by
      unfold permTagIndicator
      exact decide_eq_false (fun H => ha H.1)
    rw [hperm, hp1]; rfl

/-- A simple graph `G` on `Fin n` has a spanning 2-factor if it admits a 2-regular spanning
subgraph `H ≤ G`. -/
def HasTwoFactor {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  by classical exact ∃ H : SimpleGraph (Fin n), H ≤ G ∧ ∀ v : Fin n,
    (Finset.univ.filter fun w : Fin n => H.Adj v w).card = 2

/-- A simple graph `G` on `Fin n` (`n > 0`) has a Hamiltonian cycle if there is a cyclic ordering
`c : Fin n ≃ Fin n` such that consecutive vertices are adjacent in `G`. -/
def HasHamiltonianCycle {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ c : Fin n ≃ Fin n, ∀ i : Fin n,
    G.Adj (c i) (c ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩)

/-- The explicit 20-edge gadget `G_{z = 1111}` for `n = 4, a = x = (0,1,2,3), q = (1,0,3,2)` from
`[V8]`: two disjoint 10-cycles on `Fin 20`. -/
def n4SplitEdges : List (Fin 20 × Fin 20) :=
  [(0, 5), (1, 4), (2, 7), (3, 6),
   (0, 8), (8, 9), (9, 10), (10, 4),
   (1, 11), (11, 12), (12, 13), (13, 5),
   (2, 14), (14, 15), (15, 16), (16, 6),
   (3, 17), (17, 18), (18, 19), (19, 7)]

def n4SplitAdj (u v : Fin 20) : Bool :=
  n4SplitEdges.any fun e => decide ((e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u))

def n4SplitGraph : SimpleGraph (Fin 20) where
  Adj u v := n4SplitAdj u v = true
  symm := ⟨fun u v h => by revert u v h; decide⟩
  loopless := ⟨fun u h => by revert u h; decide⟩

instance : DecidableRel n4SplitGraph.Adj := fun u v =>
  inferInstanceAs (Decidable (n4SplitAdj u v = true))

/-- **Theorem 45.4 — Explicit `n = 4` 20-Vertex `ExistsHC` Cycle-Splitting Counterexample (`[V8]`):**
`n4SplitGraph` is 2-regular (hence `HasTwoFactor n4SplitGraph`), yet splits into two disjoint
10-cycles (`{0,1,4,5,8,9,10,11,12,13}` and its complement), so `¬ HasHamiltonianCycle _ n4SplitGraph`. -/
theorem existsHC_simpleEdgeList_splits_at_n4 :
    HasTwoFactor n4SplitGraph ∧ ¬ HasHamiltonianCycle (by decide) n4SplitGraph := by
  constructor
  · refine ⟨n4SplitGraph, le_rfl, fun v => ?_⟩
    have hdeg : ∀ u : Fin 20, (Finset.univ.filter fun w : Fin 20 => n4SplitAdj u w = true).card = 2 := by
      decide
    convert hdeg v
    exact Iff.rfl
  · rintro ⟨c, hc⟩
    let comp0 : Finset (Fin 20) := {0, 1, 4, 5, 8, 9, 10, 11, 12, 13}
    have hclosed : ∀ u v : Fin 20, n4SplitGraph.Adj u v → (u ∈ comp0 ↔ v ∈ comp0) := by decide
    have h0_mem : (0 : Fin 20) ∈ comp0 := by decide
    have h2_nmem : (2 : Fin 20) ∉ comp0 := by decide
    -- Along the cyclic ordering `c`, membership in `comp0` is constant!
    have hstep : ∀ k : ℕ, (hk : k < 20) →
        (c ⟨k, hk⟩ ∈ comp0 ↔ c ⟨0, by decide⟩ ∈ comp0) := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
          have hadj := hc ⟨k, by omega⟩
          have hmod : (k + 1) % 20 = k + 1 := Nat.mod_eq_of_lt hk
          have hmem := hclosed _ _ hadj
          have hidx : (⟨(k + 1) % 20, Nat.mod_lt _ (by decide)⟩ : Fin 20) = ⟨k + 1, hk⟩ :=
            Fin.ext hmod
          rw [hidx] at hmem
          exact hmem.symm.trans (ih (by omega))
    have h0_eq := hstep (c.symm 0).val (c.symm 0).isLt
    have h2_eq := hstep (c.symm 2).val (c.symm 2).isLt
    simp only [Fin.eta, Equiv.apply_symm_apply] at h0_eq h2_eq
    have hc0 : c ⟨0, by decide⟩ ∈ comp0 := h0_eq.mp h0_mem
    have h2_in : (2 : Fin 20) ∈ comp0 := h2_eq.mpr hc0
    exact h2_nmem h2_in

/-! ## Part 5. Brand-New Wave 36C Escape-Hatch Theorems Promoted to Lean 4 -/

/-- Normalized all-pairs squared-distance variance `V(d) = (1/|V|²) ∑_{u,v} d(u,v)²`
(matching `Euclidean` Definition 11.1). -/
noncomputable def poincareV {V : Type*} [Fintype V] (d : V → V → ℝ) : ℝ :=
  (∑ u : V, ∑ v : V, d u v ^ 2) / ((Fintype.card V : ℝ) ^ 2)

/-- Normalized Markov-kernel edge energy `E_G(d) = (1/|V|) ∑_{u,v} G(u,v) d(u,v)²`
(matching `Euclidean` Definition 11.1). -/
noncomputable def poincareE {V : Type*} [Fintype V] (G : V → V → ℝ) (d : V → V → ℝ) : ℝ :=
  (∑ u : V, ∑ v : V, G u v * d u v ^ 2) / (Fintype.card V : ℝ)

/-- Real-valued Poincaré inequality constant `γ` for a kernel `G` on `V`:
`∀ h : V → ℝ, V(|h u - h v|) ≤ γ * E_G(|h u - h v|)`. -/
def HasHilbertPoincare {V : Type*} [Fintype V] (G : V → V → ℝ) (γ : ℝ) : Prop :=
  ∀ h : V → ℝ,
    poincareV (fun u v => |h u - h v|) ≤ γ * poincareE G (fun u v => |h u - h v|)

/-- Centroid-branch decomposition of a placement `f : V → T` into a finite metric tree `T`:
each vertex `u` has nonnegative distance `rad u` from a centroid `r ∈ T` and belongs to a
branch `branch u : ι` (with each branch carrying mass at most `|V| / 2`); tree distances satisfy
the exact triangle upper bound `d u v ≤ rad u + rad v`, same-branch reverse triangle lower bound
`|rad u - rad v| ≤ d u v`, and cross-branch additivity `rad u + rad v ≤ d u v`. -/
structure CentroidTreeMetric (V ι : Type*) [Fintype V] [Fintype ι] [DecidableEq ι] where
  dist : V → V → ℝ
  rad : V → ℝ
  branch : V → ι
  rad_nonneg : ∀ u, 0 ≤ rad u
  branch_half : ∀ α : ι, 2 * (Finset.univ.filter fun u : V => branch u = α).card ≤ Fintype.card V
  dist_le_add : ∀ u v, dist u v ≤ rad u + rad v
  dist_ge_same : ∀ u v, branch u = branch v → |rad u - rad v| ≤ dist u v
  dist_ge_diff : ∀ u v, branch u ≠ branch v → rad u + rad v ≤ dist u v

/-- **Theorem 49.1 — Exact `4×` Hilbert Poincaré Bound for EVERY Metric Tree:**
If a symmetric nonnegative Markov kernel `G` satisfies the real/Hilbert Poincaré inequality with
constant `γ ≥ 0`, then for **EVERY** finite metric tree `(T, d_T)` and **EVERY** placement into `T`,
`V(d_T) ≤ 4 * γ * E_G(d_T)`. (Hence trees and tree products CANNOT separate `Ports` from `ℓ₂`!) -/
theorem metric_tree_poincare_le_four_hilbert {V ι : Type*}
    [Fintype V] [Nonempty V] [Fintype ι] [DecidableEq ι]
    (G : V → V → ℝ) (hG_nn : ∀ u v, 0 ≤ G u v)
    (γ : ℝ) (hγ : 0 ≤ γ) (hHilb : HasHilbertPoincare G γ)
    (T : CentroidTreeMetric V ι) :
    poincareV T.dist ≤ 4 * γ * poincareE G T.dist := by
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  -- Branch coordinate functions h_α(u) = rad(u) if branch(u) = α else 0
  let h : ι → V → ℝ := fun α u => if T.branch u = α then T.rad u else 0
  -- 1. Pointwise edge-energy contraction: ∑_α (h_α u - h_α v)² ≤ d(u, v)²
  have hlip : ∀ u v : V, ∑ α : ι, (h α u - h α v) ^ 2 ≤ T.dist u v ^ 2 := by
    intro u v
    by_cases hbr : T.branch u = T.branch v
    · have hsum : (∑ α : ι, (h α u - h α v) ^ 2) = (T.rad u - T.rad v) ^ 2 := by
        rw [Finset.sum_eq_single (T.branch u)]
        · simp [h, hbr]
        · intro α _ hne; simp [h, Ne.symm hne, hbr ▸ Ne.symm hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hsum, ← sq_abs (T.rad u - T.rad v)]
      have hge := T.dist_ge_same u v hbr
      nlinarith [abs_nonneg (T.rad u - T.rad v)]
    · have hsum : (∑ α : ι, (h α u - h α v) ^ 2) = T.rad u ^ 2 + T.rad v ^ 2 := by
        have hpair : (∑ α : ι, (h α u - h α v) ^ 2) =
            (h (T.branch u) u - h (T.branch u) v) ^ 2 + (h (T.branch v) u - h (T.branch v) v) ^ 2 := by
          rw [← Finset.sum_subset (s₁ := {T.branch u, T.branch v}) (Finset.subset_univ _)]
          · rw [Finset.sum_pair hbr]
          · intro α _ hα
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hα
            simp [h, Ne.symm hα.1, Ne.symm hα.2]
        rw [hpair]
        simp [h, hbr, Ne.symm hbr]
      rw [hsum]
      have hge := T.dist_ge_diff u v hbr
      have hru := T.rad_nonneg u
      have hrv := T.rad_nonneg v
      nlinarith
  -- 2. Branch-centroid variance lower bound: (1/n) ∑_u h_α(u)² ≤ V(|h_α u - h_α v|)
  have hvar : ∀ α : ι,
      (∑ u : V, h α u ^ 2) / n ≤ poincareV (fun u v => |h α u - h α v|) := by
    intro α
    let Sα := Finset.univ.filter fun u : V => T.branch u = α
    have hcs : (∑ u : V, h α u) ^ 2 ≤ (Sα.card : ℝ) * ∑ u : V, h α u ^ 2 := by
      have hsum_eq : (∑ u : V, h α u) = ∑ u ∈ Sα, h α u := by
        rw [← Finset.sum_subset (Finset.subset_univ Sα)]
        intro u _ hu
        simp only [Sα, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        simp [h, hu]
      have hsq_eq : (∑ u : V, h α u ^ 2) = ∑ u ∈ Sα, h α u ^ 2 := by
        rw [← Finset.sum_subset (Finset.subset_univ Sα)]
        intro u _ hu
        simp only [Sα, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        simp [h, hu]
      rw [hsum_eq, hsq_eq]
      -- Self-contained 4-line Cauchy-Schwarz on `Sα`: `0 ≤ ∑ u ∈ Sα, ∑ v ∈ Sα, (f u - f v)²`!
      have hsq_diff : 0 ≤ ∑ u ∈ Sα, ∑ v ∈ Sα, (h α u - h α v) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : (∑ u ∈ Sα, ∑ v ∈ Sα, (h α u - h α v) ^ 2) =
          2 * (Sα.card : ℝ) * (∑ u ∈ Sα, h α u ^ 2) - 2 * (∑ u ∈ Sα, h α u) ^ 2 := by
        simp_rw [sub_sq]
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
          nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
        ring
      linarith
    have hhalf : 2 * (Sα.card : ℝ) ≤ n := by
      have hnat : 2 * Sα.card ≤ Fintype.card V := T.branch_half α
      have hcast : ((2 * Sα.card : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hnat
      push_cast at hcast
      exact hcast
    have hident : (∑ u : V, ∑ v : V, |h α u - h α v| ^ 2) =
        2 * n * (∑ u : V, h α u ^ 2) - 2 * (∑ u : V, h α u) ^ 2 := by
      simp_rw [sq_abs, sub_sq]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      dsimp only [n]
      ring
    unfold poincareV
    change (∑ u : V, h α u ^ 2) / n ≤ (∑ u : V, ∑ v : V, |h α u - h α v| ^ 2) / n ^ 2
    rw [hident, div_le_div_iff₀ hn_pos (pow_pos hn_pos 2)]
    have hsq_nn : 0 ≤ ∑ u : V, h α u ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : 2 * (∑ u : V, h α u) ^ 2 ≤ n * ∑ u : V, h α u ^ 2 := by
      nlinarith [hcs, hhalf, hsq_nn]
    nlinarith [h2, hn_pos]
  -- 3. Combine: V(d) ≤ 4 * (1/n) ∑_u rad(u)² = 4 * ∑_α (1/n) ∑_u h_α(u)² ≤ 4 * γ * E_G(d)!
  have hV_le : poincareV T.dist ≤ 4 * ∑ α : ι, (∑ u : V, h α u ^ 2) / n := by
    have hrad_sum : ∀ u : V, T.rad u ^ 2 = ∑ α : ι, h α u ^ 2 := by
      intro u
      rw [Finset.sum_eq_single (T.branch u)]
      · simp [h]
      · intro α _ hne; simp [h, Ne.symm hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hpair_le : (∑ u : V, ∑ v : V, T.dist u v ^ 2) ≤ 4 * n * ∑ u : V, T.rad u ^ 2 := by
      have hpt : ∀ u v : V, T.dist u v ^ 2 ≤ 2 * T.rad u ^ 2 + 2 * T.rad v ^ 2 := by
        intro u v
        have hle := T.dist_le_add u v
        have hnn : 0 ≤ T.dist u v := by
          by_cases hbr : T.branch u = T.branch v
          · exact le_trans (abs_nonneg _) (T.dist_ge_same u v hbr)
          · exact le_trans (add_nonneg (T.rad_nonneg u) (T.rad_nonneg v)) (T.dist_ge_diff u v hbr)
        nlinarith [sq_nonneg (T.rad u - T.rad v)]
      calc (∑ u : V, ∑ v : V, T.dist u v ^ 2)
          ≤ ∑ u : V, ∑ v : V, (2 * T.rad u ^ 2 + 2 * T.rad v ^ 2) :=
              Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hpt u v
        _ = 4 * n * ∑ u : V, T.rad u ^ 2 := by
              simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                ← Finset.mul_sum]
              change n * (2 * ∑ u : V, T.rad u ^ 2) + n * (2 * ∑ u : V, T.rad u ^ 2) = _
              ring
    unfold poincareV
    change (∑ u : V, ∑ v : V, T.dist u v ^ 2) / n ^ 2 ≤ 4 * ∑ α : ι, (∑ u : V, h α u ^ 2) / n
    have hrhs : (∑ α : ι, ∑ u : V, h α u ^ 2) = ∑ u : V, T.rad u ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ => (hrad_sum u).symm
    rw [← Finset.sum_div, hrhs, mul_div_assoc', div_le_div_iff₀ (pow_pos hn_pos 2) hn_pos]
    nlinarith
  have hE_le : (∑ α : ι, poincareE G (fun u v => |h α u - h α v|)) ≤ poincareE G T.dist := by
    unfold poincareE
    change (∑ α : ι, (∑ u : V, ∑ v : V, G u v * |h α u - h α v| ^ 2) / n) ≤
      (∑ u : V, ∑ v : V, G u v * T.dist u v ^ 2) / n
    rw [← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ hn_pos.le
    rw [Finset.sum_comm]
    have hsw : (∑ u : V, ∑ α : ι, ∑ v : V, G u v * |h α u - h α v| ^ 2) =
        ∑ u : V, ∑ v : V, ∑ α : ι, G u v * |h α u - h α v| ^ 2 :=
      Finset.sum_congr rfl fun u _ => Finset.sum_comm
    rw [hsw]
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    simp_rw [sq_abs, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hlip u v) (hG_nn u v)
  have hsum_hilb : (∑ α : ι, (∑ u : V, h α u ^ 2) / n) ≤
      γ * ∑ α : ι, poincareE G (fun u v => |h α u - h α v|) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun α _ => (hvar α).trans (hHilb (h α))
  nlinarith

/-- **Corollary — Finite `ℓ₂`-Products of Metric Trees (`T₁ × ⋯ × T_k`):**
Because both `V` and `E_G` add across `ℓ₂`-product factors, EVERY finite `ℓ₂`-product of metric
trees STILL satisfies `V(d_prod) ≤ 4 * γ * E_G(d_prod)`. -/
theorem metric_tree_product_poincare_le_four_hilbert {V ι : Type*} {k : ℕ}
    [Fintype V] [Nonempty V] [Fintype ι] [DecidableEq ι]
    (G : V → V → ℝ) (hG_nn : ∀ u v, 0 ≤ G u v)
    (γ : ℝ) (hγ : 0 ≤ γ) (hHilb : HasHilbertPoincare G γ)
    (Ts : Fin k → CentroidTreeMetric V ι) :
    poincareV (fun u v => Real.sqrt (∑ j : Fin k, (Ts j).dist u v ^ 2)) ≤
      4 * γ * poincareE G (fun u v => Real.sqrt (∑ j : Fin k, (Ts j).dist u v ^ 2)) := by
  have hsq : ∀ u v : V,
      Real.sqrt (∑ j : Fin k, (Ts j).dist u v ^ 2) ^ 2 = ∑ j : Fin k, (Ts j).dist u v ^ 2 :=
    fun u v => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hV_add : poincareV (fun u v => Real.sqrt (∑ j : Fin k, (Ts j).dist u v ^ 2)) =
      ∑ j : Fin k, poincareV (Ts j).dist := by
    unfold poincareV
    simp_rw [hsq]
    rw [← Finset.sum_div]
    congr 1
    have h1 : (∑ u : V, ∑ v : V, ∑ j : Fin k, (Ts j).dist u v ^ 2) =
        ∑ u : V, ∑ j : Fin k, ∑ v : V, (Ts j).dist u v ^ 2 :=
      Finset.sum_congr rfl fun u _ => Finset.sum_comm
    rw [h1, Finset.sum_comm]
  have hE_add : poincareE G (fun u v => Real.sqrt (∑ j : Fin k, (Ts j).dist u v ^ 2)) =
      ∑ j : Fin k, poincareE G (Ts j).dist := by
    unfold poincareE
    simp_rw [hsq, Finset.mul_sum]
    rw [← Finset.sum_div]
    congr 1
    have h1 : (∑ u : V, ∑ v : V, ∑ j : Fin k, G u v * (Ts j).dist u v ^ 2) =
        ∑ u : V, ∑ j : Fin k, ∑ v : V, G u v * (Ts j).dist u v ^ 2 :=
      Finset.sum_congr rfl fun u _ => Finset.sum_comm
    rw [h1, Finset.sum_comm]
  rw [hV_add, hE_add, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => metric_tree_poincare_le_four_hilbert G hG_nn γ hγ hHilb (Ts j)

/-- Berestovskii CAT(0) Euclidean-cone unit-sphere distance for a graph metric `dG` of girth `g`:
`d_{C_0}(u, v) = 2 * sin(min(π, (2π / g) * dG u v) / 2)`. -/
noncomputable def berestovskiiConeDist {n : ℕ} (g : ℕ) (dG : Fin n → Fin n → ℕ)
    (u v : Fin n) : ℝ :=
  2 * Real.sin (min Real.pi ((2 * Real.pi / (g : ℝ)) * (dG u v : ℝ)) / 2)

/-- **Theorem 49.2 — Exact Berestovskii CAT(0) Euclidean-Cone Poincaré Blowup Lower Bound:**
On any `n`-vertex `d`-regular graph of girth `g ≥ 3` embedded at radius `1` into its CAT(0)
Euclidean cone `C_0(G)` (edge length `2π / g`), the edge energy satisfies `E_{C_0} ≤ 4π² / g²`
while every pair at graph distance `≥ g / 2` attains squared distance `4`, proving
`V_{C_0} ≥ (g² / π²) * (farPairs / n²) * E_{C_0}` (yielding `Ω((log n)²)` on high-girth expanders!). -/
theorem berestovskii_cone_poincare_lower_bound {n : ℕ} (hn : 0 < n) (g : ℕ) (hg : 3 ≤ g)
    (G : Fin n → Fin n → ℝ) (hG_nn : ∀ u v, 0 ≤ G u v)
    (hG_row : ∀ u : Fin n, ∑ v : Fin n, G u v = 1)
    (dG : Fin n → Fin n → ℕ)
    (hG_edge : ∀ u v : Fin n, 0 < G u v → dG u v = 1) :
    let farPairs := (Finset.univ.filter fun p : Fin n × Fin n => g ≤ 2 * dG p.1 p.2).card
    ((g : ℝ) ^ 2 / Real.pi ^ 2) * ((farPairs : ℝ) / (n : ℝ) ^ 2) *
      poincareE G (berestovskiiConeDist g dG) ≤
        poincareV (berestovskiiConeDist g dG) := by
  intro farPairs
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hg_pos : (0 : ℝ) < (g : ℝ) := by positivity
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hg3 : (3 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  -- 1. Edge energy bound: for every edge (G u v > 0), dG u v = 1 => d_{C_0}(u,v)² ≤ 4π² / g²
  have hedge_le : ∀ u v : Fin n, 0 < G u v →
      berestovskiiConeDist g dG u v ^ 2 ≤ 4 * Real.pi ^ 2 / (g : ℝ) ^ 2 := by
    intro u v huv
    have hd1 : dG u v = 1 := hG_edge u v huv
    unfold berestovskiiConeDist
    rw [hd1, Nat.cast_one, mul_one]
    have hmin : min Real.pi (2 * Real.pi / (g : ℝ)) = 2 * Real.pi / (g : ℝ) := by
      apply min_eq_right
      rw [div_le_iff₀ hg_pos]
      nlinarith
    rw [hmin, show 2 * Real.pi / (g : ℝ) / 2 = Real.pi / (g : ℝ) by ring]
    have harg_nn : 0 ≤ Real.pi / (g : ℝ) := by positivity
    have hsin_nn : 0 ≤ Real.sin (Real.pi / (g : ℝ)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi harg_nn (by rw [div_le_iff₀ hg_pos]; nlinarith)
    have hsin_le : Real.sin (Real.pi / (g : ℝ)) ≤ Real.pi / (g : ℝ) := Real.sin_le harg_nn
    have hsq : Real.sin (Real.pi / (g : ℝ)) ^ 2 ≤ (Real.pi / (g : ℝ)) ^ 2 := by nlinarith
    calc (2 * Real.sin (Real.pi / (g : ℝ))) ^ 2
        = 4 * Real.sin (Real.pi / (g : ℝ)) ^ 2 := by ring
      _ ≤ 4 * (Real.pi / (g : ℝ)) ^ 2 := by linarith
      _ = 4 * Real.pi ^ 2 / (g : ℝ) ^ 2 := by ring
  have hE_le : poincareE G (berestovskiiConeDist g dG) ≤ 4 * Real.pi ^ 2 / (g : ℝ) ^ 2 := by
    unfold poincareE
    rw [Fintype.card_fin]
    have hsum : (∑ u : Fin n, ∑ v : Fin n, G u v * berestovskiiConeDist g dG u v ^ 2) ≤
        (n : ℝ) * (4 * Real.pi ^ 2 / (g : ℝ) ^ 2) := by
      calc (∑ u : Fin n, ∑ v : Fin n, G u v * berestovskiiConeDist g dG u v ^ 2)
          ≤ ∑ u : Fin n, ∑ v : Fin n, G u v * (4 * Real.pi ^ 2 / (g : ℝ) ^ 2) := by
              refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
              rcases lt_or_eq_of_le (hG_nn u v) with hpos | h0
              · exact mul_le_mul_of_nonneg_left (hedge_le u v hpos) hpos.le
              · rw [← h0, zero_mul, zero_mul]
        _ = ∑ u : Fin n, (∑ v : Fin n, G u v) * (4 * Real.pi ^ 2 / (g : ℝ) ^ 2) := by
              refine Finset.sum_congr rfl fun u _ => by rw [← Finset.sum_mul]
        _ = (n : ℝ) * (4 * Real.pi ^ 2 / (g : ℝ) ^ 2) := by
              simp [hG_row]
    rw [div_le_iff₀ hn_pos]
    linarith
  -- 2. All-pairs variance lower bound: every far pair (g ≤ 2 * dG u v) has d_{C_0}(u,v)² = 4
  have hV_ge : 4 * ((farPairs : ℝ) / (n : ℝ) ^ 2) ≤ poincareV (berestovskiiConeDist g dG) := by
    unfold poincareV
    rw [Fintype.card_fin]
    rw [mul_div_assoc']
    apply div_le_div_of_nonneg_right _ (pow_nonneg hn_pos.le 2)
    let Fset := Finset.univ.filter fun p : Fin n × Fin n => g ≤ 2 * dG p.1 p.2
    have hfar_val : ∀ p ∈ Fset, berestovskiiConeDist g dG p.1 p.2 ^ 2 = 4 := by
      intro p hp
      simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      unfold berestovskiiConeDist
      have hge_pi : Real.pi ≤ (2 * Real.pi / (g : ℝ)) * (dG p.1 p.2 : ℝ) := by
        have hpr : (g : ℝ) ≤ 2 * (dG p.1 p.2 : ℝ) := by exact_mod_cast hp
        rw [div_mul_eq_mul_div, le_div_iff₀ hg_pos]
        nlinarith
      rw [min_eq_left hge_pi, Real.sin_pi_div_two]
      norm_num
    have hsum_ge : 4 * (farPairs : ℝ) ≤ ∑ p : Fin n × Fin n, berestovskiiConeDist g dG p.1 p.2 ^ 2 := by
      calc 4 * (farPairs : ℝ) = ∑ _p ∈ Fset, (4 : ℝ) := by
              simp [farPairs, Fset, mul_comm]
        _ = ∑ p ∈ Fset, berestovskiiConeDist g dG p.1 p.2 ^ 2 :=
              Finset.sum_congr rfl fun p hp => (hfar_val p hp).symm
        _ ≤ ∑ p : Fin n × Fin n, berestovskiiConeDist g dG p.1 p.2 ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    rw [← Fintype.sum_prod_type']
    exact hsum_ge
  -- 3. Multiply `hE_le` by `(g²/π²) * (farPairs/n²) ≥ 0` and chain with `hV_ge`!
  have hfac_nn : 0 ≤ ((g : ℝ) ^ 2 / Real.pi ^ 2) * ((farPairs : ℝ) / (n : ℝ) ^ 2) := by positivity
  calc ((g : ℝ) ^ 2 / Real.pi ^ 2) * ((farPairs : ℝ) / (n : ℝ) ^ 2) *
        poincareE G (berestovskiiConeDist g dG)
      ≤ ((g : ℝ) ^ 2 / Real.pi ^ 2) * ((farPairs : ℝ) / (n : ℝ) ^ 2) *
          (4 * Real.pi ^ 2 / (g : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hE_le hfac_nn
    _ = 4 * ((farPairs : ℝ) / (n : ℝ) ^ 2) := by
          field_simp [ne_of_gt hg_pos, ne_of_gt hpi_pos]
    _ ≤ poincareV (berestovskiiConeDist g dG) := hV_ge

/-! ### Exact `GL_2(𝔽₂)³` Orbit Classification of Trivalent `𝔽₂`-Tensors (Theorem 49.3) -/

/-- A 3-leg binary tensor over `𝔽₂ = ZMod 2`. -/
abbrev Tensor3F2 : Type := Bool → Bool → Bool → ZMod 2

/-- A `2 × 2` matrix over `𝔽₂ = ZMod 2` acting on binary legs. -/
abbrev Mat2F2 : Type := Bool → Bool → ZMod 2

/-- Determinant of a `2 × 2` matrix over `𝔽₂`. -/
def det2F2 (g : Mat2F2) : ZMod 2 :=
  g false false * g true true - g false true * g true false

/-- Action of `(g₀, g₁, g₂) ∈ GL_2(𝔽₂)³` on a `Tensor3F2`. -/
def actGL2F2 (g₀ g₁ g₂ : Mat2F2) (T : Tensor3F2) : Tensor3F2 :=
  fun i j k =>
    ∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
      g₀ i a * g₁ j b * g₂ k c * T a b c

def copy3F2 : Tensor3F2 := fun a b c => if a = b ∧ b = c then 1 else 0
def and3F2  : Tensor3F2 := fun a b c => if c = (a && b) then 1 else 0
def wStateF2 : Tensor3F2 := fun a b c =>
  if (a = true ∧ b = false ∧ c = false) ∨
     (a = false ∧ b = true ∧ c = false) ∨
     (a = false ∧ b = false ∧ c = true) then 1 else 0
def xor3F2  : Tensor3F2 := fun a b c => if xor (xor a b) c = false then 1 else 0

/-- **Theorem 49.3(a) — Over `𝔽₂`, `AND_3` Is `GL_2(𝔽₂)³`-Equivalent to `COPY_3` (Rank 2, Subrank 2).** -/
theorem and3_gl2_f2_equiv_copy3 :
    ∃ g₀ g₁ g₂ : Mat2F2,
      det2F2 g₀ = 1 ∧ det2F2 g₁ = 1 ∧ det2F2 g₂ = 1 ∧
      actGL2F2 g₀ g₁ g₂ and3F2 = copy3F2 := by
  let gA : Mat2F2 := fun i a => if i = false ∧ a = true then 0 else 1
  let gC : Mat2F2 := fun k c => if k = true ∧ c = false then 0 else 1
  -- Explicitly: gA = [[1, 0], [1, 1]], gC = [[1, 1], [0, 1]]!
  refine ⟨gA, gA, gC, by decide, by decide, by decide, ?_⟩
  funext i j k
  revert i j k
  decide

/-- **Theorem 49.3(b) — Over `𝔽₂`, `XOR_3` Is `GL_2(𝔽₂)³`-Equivalent to the `W`-State (Rank 3, Subrank 1)!**
(In sharp contrast to characteristic `0`, where Hadamard maps `XOR_3` to `COPY_3`!) -/
theorem xor3_gl2_f2_equiv_W_state :
    ∃ g₀ g₁ g₂ : Mat2F2,
      det2F2 g₀ = 1 ∧ det2F2 g₁ = 1 ∧ det2F2 g₂ = 1 ∧
      actGL2F2 g₀ g₁ g₂ xor3F2 = wStateF2 := by
  let gR : Mat2F2 := fun i a => if i = false ∧ a = false then 0 else 1
  refine ⟨gR, gR, gR, by decide, by decide, by decide, ?_⟩
  funext i j k
  revert i j k
  decide

/-- **Theorem 49.3(c) — `XOR_3` Is NOT `GL_2(𝔽₂)³`-Equivalent to `COPY_3` Over `𝔽₂`:**
Exhaustively certified over all `6³ = 216` invertible triples in `GL_2(𝔽₂)³`. -/
theorem xor3_not_gl2_f2_equiv_copy3 :
    ¬ ∃ g₀ g₁ g₂ : Mat2F2,
      det2F2 g₀ = 1 ∧ det2F2 g₁ = 1 ∧ det2F2 g₂ = 1 ∧
      actGL2F2 g₀ g₁ g₂ xor3F2 = copy3F2 := by
  -- Use the GL_2(𝔽₂)³-invariant: number of nonzero vectors `v : Bool → ZMod 2` whose contraction
  -- slice `M_v(b, c) = ∑_a v a * T a b c` is singular (`det2F2 M_v = 0`).
  -- For `copy3F2`: `M_{(1,0)} = diag(1,0)` (det=0), `M_{(0,1)} = diag(0,1)` (det=0), `M_{(1,1)} = I` (det=1) => 2 singular slices!
  -- For `xor3F2`:  `M_{(1,0)} = I` (det=1), `M_{(0,1)} = X` (det=1), `M_{(1,1)} = J` (det=0) => ONLY 1 singular slice!
  rintro ⟨g₀, g₁, g₂, h0, h1, h2, hEq⟩
  let sliceDet : Tensor3F2 → (Bool → ZMod 2) → ZMod 2 := fun T v =>
    det2F2 fun j k => ∑ a : Bool, v a * T a j k
  have hdet_mul : ∀ (A B : Mat2F2),
      det2F2 (fun i k => ∑ j : Bool, A i j * B j k) = det2F2 A * det2F2 B := by
    intro A B
    unfold det2F2
    simp only [Fintype.sum_bool]
    ring
  have hslice_inv : ∀ (v : Bool → ZMod 2),
      sliceDet (actGL2F2 g₀ g₁ g₂ xor3F2) v =
        det2F2 g₁ * det2F2 g₂ * sliceDet xor3F2 (fun a => ∑ i : Bool, v i * g₀ i a) := by
    intro v
    dsimp only [sliceDet]
    let M : Mat2F2 := fun b c => ∑ a : Bool, (∑ i : Bool, v i * g₀ i a) * xor3F2 a b c
    let Mg2 : Mat2F2 := fun b k => ∑ c : Bool, M b c * g₂ k c
    have hmat : (fun j k => ∑ i : Bool, v i * actGL2F2 g₀ g₁ g₂ xor3F2 i j k) =
        fun j k => ∑ b : Bool, g₁ j b * Mg2 b k := by
      funext j k
      simp only [actGL2F2, Mg2, M, Fintype.sum_bool]
      ring
    rw [hmat, hdet_mul g₁ Mg2]
    have hmat2 : Mg2 = fun b k => ∑ c : Bool, M b c * (fun c' k' => g₂ k' c') c k := rfl
    rw [hmat2, hdet_mul M (fun c' k' => g₂ k' c')]
    have htrans : det2F2 (fun c' k' => g₂ k' c') = det2F2 g₂ := by
      unfold det2F2; ring
    rw [htrans]
    ring
  -- Define the bijection `φ(v)(a) = ∑_i v i * g₀ i a` on `(Bool → ZMod 2)`:
  -- Since `det2F2 g₀ = 1`, `φ` is injective, so it maps two distinct nonzero singular slices of `copy3F2`
  -- (`v₁ = (1, 0)` and `v₂ = (0, 1)`) to two distinct nonzero singular slices of `xor3F2` — impossible!
  let v₁ : Bool → ZMod 2 := fun i => if i = false then 1 else 0
  let v₂ : Bool → ZMod 2 := fun i => if i = true then 1 else 0
  let φ : (Bool → ZMod 2) → (Bool → ZMod 2) := fun v a => ∑ i : Bool, v i * g₀ i a
  have hφ_inj : Function.Injective φ := by
    intro u w h
    have hf := congrFun h false
    have ht := congrFun h true
    simp only [φ, Fintype.sum_bool] at hf ht
    have hdet : g₀ false false * g₀ true true - g₀ false true * g₀ true false = 1 := h0
    funext b
    cases b
    · have := congrArg (· * g₀ true true) hf
      have := congrArg (· * g₀ true false) ht
      linear_combination g₀ true true * hf - g₀ true false * ht - (u false - w false) * hdet
    · linear_combination g₀ false false * ht - g₀ false true * hf - (u true - w true) * hdet
  have hs1 : sliceDet xor3F2 (φ v₁) = 0 := by
    have hs := hslice_inv v₁
    rw [hEq, h1, h2, one_mul, one_mul] at hs
    have hc : sliceDet copy3F2 v₁ = 0 := by decide
    exact hs.symm.trans hc
  have hs2 : sliceDet xor3F2 (φ v₂) = 0 := by
    have hs := hslice_inv v₂
    rw [hEq, h1, h2, one_mul, one_mul] at hs
    have hc : sliceDet copy3F2 v₂ = 0 := by decide
    exact hs.symm.trans hc
  -- The ONLY singular slice of `xor3F2` among nonzero vectors is `fun _ => 1` (plus zero vector)!
  have huniq : ∀ w : Bool → ZMod 2, sliceDet xor3F2 w = 0 → w = (fun _ => 0) ∨ w = (fun _ => 1) := by
    decide
  have hne01 : φ v₁ ≠ (fun _ => 0) := fun h => by
    have h0' : φ (fun _ => 0) = (fun _ => 0) := by funext a; simp [φ]
    have hv := hφ_inj (h.trans h0'.symm)
    have := congrFun hv false; simp [v₁] at this
  have hne02 : φ v₂ ≠ (fun _ => 0) := fun h => by
    have h0' : φ (fun _ => 0) = (fun _ => 0) := by funext a; simp [φ]
    have hv := hφ_inj (h.trans h0'.symm)
    have := congrFun hv true; simp [v₂] at this
  have h1_eq : φ v₁ = (fun _ => 1) := (huniq _ hs1).resolve_left hne01
  have h2_eq : φ v₂ = (fun _ => 1) := (huniq _ hs2).resolve_left hne02
  have hv12 : v₁ = v₂ := hφ_inj (h1_eq.trans h2_eq.symm)
  have := congrFun hv12 false; simp [v₁, v₂] at this

end RhoFloor.Cat0TrivalentTransfers
