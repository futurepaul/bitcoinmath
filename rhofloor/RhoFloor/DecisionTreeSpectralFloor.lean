module

public import RhoFloor.MAJ3HigherOrderPush
public import RhoFloor.PTFSensitivityFloor
public import RhoFloor.AC0Floor
public import RhoFloor.AC0ECBridge
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Order.Compact

/-!
# Hao Huang's (2019) Sensitivity Theorem, Complete Boolean Complexity-Measure Web, and Concrete `secp256k1` Instantiations

This module establishes the complete polynomial-equivalence web linking the five fundamental
Boolean complexity measures — maximum sensitivity `s(f)`, block sensitivity `bs(f)`,
certificate complexity `C(f)`, deterministic decision-tree depth `D(f)`, and exact real
polynomial degree `deg(f)` — via Hao Huang's (2019) elementary linear-algebraic proof of the
Sensitivity Theorem and Nisan–Szegedy's (1994) symmetrization + Markov/Ehlich–Zeller bound,
and wires the resulting floors directly onto concrete Bitcoin `secp256k1` predicates:

1. **Part 1 — Hao Huang's (2019) Sensitivity Theorem (`huangMatrix`, `huangMatrix_sq`,
   `huang_pos_eigenspace_finrank`, `huang_hypercube_max_degree`,
   `huang_sensitivity_ge_sqrt_degree`):**
   * Constructs the recursive `2^n × 2^n` signed hypercube adjacency matrix `A_n` satisfying
     `A_nᵀ = A_n`, `A_n * A_n = n • I`, and unit `±1` entries exclusively on Hamming-1 edges.
   * Uses the parity-sign involution `(S v) x = (-1)^|x| * v x` (`A_n *ᵥ (S v) = -S (A_n *ᵥ v)`)
     to exhibit an explicit linear isomorphism `V_+ ≃ₗ[ℝ] V_-`, yielding
     `finrank ℝ V_+ = 2^(n - 1)` directly without matrix traces.
   * Intersects `V_+` with the coordinate-support subspace `W_H` for any `H ⊆ {0, 1}^n` of
     cardinality `> 2^(n - 1)` to prove `√n ≤ inducedDeg H x*` (`n ≤ (inducedDeg H x*)^2`).
   * Establishes exact Walsh–Fourier expansion, uniqueness of the multilinear representation,
     the exact-degree equivalence `exactRealDeg f = min { P.totalDegree | P = boolSign ∘ f }`,
     and Gotsman–Linial's subcube parity reduction to conclude
     **`exactRealDeg f ≤ (maxSensitivity f) ^ 2`** (`√deg(f) ≤ s(f)`).

2. **Part 2 — Complete Boolean Complexity-Measure Web & The Sensitivity Conjecture
   (`maxSensitivity_le_blockSensitivity`, `blockSensitivity_le_certComplexity`,
   `certComplexity_le_dtDepth`, `exactRealDeg_le_dtDepth`, `certComplexity_le_s_mul_bs`,
   `dtDepth_le_C_mul_bs`, `bernstein_inequality`, `markov_brothers_inequality`,
   `blockSensitivity_le_two_mul_deg_sq`, `sensitivity_conjecture_bs`,
   `sensitivity_conjecture_cert`, `sensitivity_conjecture_dtDepth`):**
   * Proves `s(f) ≤ bs(f) ≤ C(f) ≤ D(f)`, `deg(f) ≤ D(f)`, Nisan's `C(f) ≤ s(f) * bs(f)`,
     and Nisan–Beals–Buhrman's hitting-set recursion `D(f) ≤ C(f) * bs(f)`.
   * Proves Bernstein's inequality (via finite complex geometric-series Riesz interpolation),
     Markov Brothers' exact inequality `|p'(x)| ≤ d^2 * M` on `[-1, 1]` (combining Bernstein
     on `[0, cos(π/(2d))]` with Chebyshev Lagrange interpolation on `[cos(π/(2d)), 1]`),
     Ehlich–Zeller's discrete-grid bound `k ≤ 2 d^2`, and Minsky–Papert symmetrization to obtain
     **`blockSensitivity f ≤ 2 * (exactRealDeg f) ^ 2`**.
   * Combines all inequalities into the Sensitivity Theorem web:
     **`bs(f) ≤ 2 * s(f)^4`**, **`C(f) ≤ 2 * s(f)^5`**, **`D(f) ≤ 4 * s(f)^9`**.

3. **Part 3 — Concrete Bitcoin `secp256k1` Instantiations:**
   * **256-Bit Curve Membership (`isValidSecpXBool`):** Wired from
     `MAJ3HigherOrderPush.secp256k1_isValidSecpX_point_sensitivity_ge_172` and
     `secp256k1_isValidSecpX_ptf_degree_ge_6`:
     `172 ≤ s, bs, C, D` (every `DecTree 256` testing `y² = x³ + 7 (mod p)` has depth `≥ 172`),
     `6 ≤ exactRealDeg` directly from the degree-6 PTF floor, and via Nisan–Szegedy upgraded to
     **`10 ≤ exactRealDeg isValidSecpXBool`** (`172 ≤ 2 * deg²` ⇒ `86 ≤ deg²` ⇒ `10 ≤ deg`)!
   * **257-Bit Single-Key `secp256k1` `lsb(k)` & Full-Key `ValTree`:**
     For every total Boolean extension `f : Cube 257 → Bool` of `secp256k1` `lsb(k)` on
     `Icc 1 (n - 1)`: `3 ≤ exactRealDeg f`, `3 ≤ dtDepth f`, and via Huang's Sensitivity Theorem
     `2 ≤ maxSensitivity f`, `2 ≤ blockSensitivity f`, `2 ≤ certComplexity f`.
     For full-key recovery (`AC0Floor.secp256k1_compressed_tree_depth_ge_256` on `ValTree 257 ℕ`),
     any 256 Boolean bit-functions recovering `k` satisfy `256 ≤ ∑ j, dtDepth (bits j)`,
     `256 ≤ ∑ j, (blockSensitivity (bits j))^3`, and `256 ≤ 4 * ∑ j, (maxSensitivity (bits j))^9`.
   * **Multi-Point `secp256k1` Summation (`secp256k1_iterAdd`):**
     Exact simultaneous equality `m = s = bs = C = D = exactRealDeg` on `{0, G}` inputs for all
     `m < Secp256k1.n`, and `m ≤ bs, C, D, exactRealDeg` plus `m ≤ s^2` (`√m ≤ s`) on compressed
     `m * 257`-bit inputs!
-/

@[expose] public section

namespace RhoFloor.DecisionTreeSpectralFloor

open scoped BigOperators Matrix Polynomial
open RhoFloor.Secp256k1
open RhoFloor.CircuitDefs
open RhoFloor.AC0Floor
open RhoFloor.AC0ECBridge
open RhoFloor.PTFFloor
open RhoFloor.PTFSensitivityFloor
open RhoFloor.MAJ3SpectralPush
open RhoFloor.MAJ3HigherOrderPush

noncomputable section

/-- Shorthand for `PTFSensitivityFloor.flip`, avoiding ambiguity with `_root_.flip`. -/
abbrev flipBit {n : ℕ} (i : Fin n) (x : Cube n) : Cube n :=
  PTFSensitivityFloor.flip i x

/-! ## Section 1: Hao Huang's (2019) Hypercube Theorem -/

/-- Recursive `2^n × 2^n` signed hypercube adjacency matrix `A_n` from Huang (2019):
`A_0 = 0`, `A_{n+1} = [[A_n, I], [I, -A_n]]` indexed by `Cube n := Fin n → Bool`. -/
def huangMatrix : (n : ℕ) → Matrix (Cube n) (Cube n) ℝ
  | 0 => 0
  | n + 1 => fun x y =>
      match x 0, y 0 with
      | false, false => huangMatrix n (Fin.tail x) (Fin.tail y)
      | false, true  => if Fin.tail x = Fin.tail y then 1 else 0
      | true,  false => if Fin.tail x = Fin.tail y then 1 else 0
      | true,  true  => -huangMatrix n (Fin.tail x) (Fin.tail y)

/-- Symmetry of Huang's signed hypercube matrix: `A_nᵀ = A_n`. -/
theorem huangMatrix_isSymm (n : ℕ) : (huangMatrix n)ᵀ = huangMatrix n := by
  induction n with
  | zero =>
      ext x y
      simp [huangMatrix]
  | succ n ih =>
      ext x y
      change huangMatrix (n + 1) y x = huangMatrix (n + 1) x y
      simp only [huangMatrix]
      cases hx : x 0 <;> cases hy : y 0
      · exact congrFun (congrFun ih (Fin.tail x)) (Fin.tail y)
      · simp [eq_comm]
      · simp [eq_comm]
      · exact congrArg Neg.neg (congrFun (congrFun ih (Fin.tail x)) (Fin.tail y))

private theorem sum_cube_succ {n : ℕ} {α : Type*} [AddCommMonoid α] (g : Cube (n + 1) → α) :
    ∑ z : Cube (n + 1), g z =
      (∑ z' : Cube n, g (Fin.cons false z')) + (∑ z' : Cube n, g (Fin.cons true z')) := by
  let e : (Bool × Cube n) ≃ Cube (n + 1) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun z => (z 0, Fin.tail z)
      left_inv := fun ⟨b, z'⟩ => by simp
      right_inv := fun z => Fin.cons_self_tail z }
  rw [← Fintype.sum_equiv e (fun p => g (e p)) g (fun _ => rfl)]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  rfl

/-- **Key Spectral Identity (`huangMatrix_sq`):** `A_n * A_n = n • I`. -/
theorem huangMatrix_sq (n : ℕ) :
    huangMatrix n * huangMatrix n = (n : ℝ) • (1 : Matrix (Cube n) (Cube n) ℝ) := by
  induction n with
  | zero =>
      ext x y
      simp [huangMatrix]
  | succ n ih =>
      ext x y
      rw [Matrix.mul_apply, sum_cube_succ]
      have hih : ∀ u v : Cube n,
          ∑ z' : Cube n, huangMatrix n u z' * huangMatrix n z' v =
            if u = v then (n : ℝ) else 0 := by
        intro u v
        have h := congrFun (congrFun ih u) v
        simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] using h
      have htail_eq : x = y ↔ x 0 = y 0 ∧ Fin.tail x = Fin.tail y := by
        constructor
        · intro h; subst h; exact ⟨rfl, rfl⟩
        · rintro ⟨h0, ht⟩
          rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y, h0, ht]
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        htail_eq, Nat.cast_succ]
      cases hx : x 0 <;> cases hy : y 0
      · simp only [huangMatrix, hx, hy, Fin.cons_zero, Fin.tail_cons, true_and]
        rw [hih (Fin.tail x) (Fin.tail y)]
        have hdelta :
            ∑ z' : Cube n,
              (if Fin.tail x = z' then (1 : ℝ) else 0) * (if z' = Fin.tail y then 1 else 0) =
                if Fin.tail x = Fin.tail y then 1 else 0 := by
          simp [eq_comm]
        rw [hdelta]
        split_ifs <;> ring
      · simp only [huangMatrix, hx, hy, Fin.cons_zero, Fin.tail_cons, Bool.false_eq_true,
          false_and, ↓reduceIte, mul_neg, Finset.sum_neg_distrib]
        have h1 :
            ∑ z' : Cube n,
              huangMatrix n (Fin.tail x) z' * (if z' = Fin.tail y then (1 : ℝ) else 0) =
                huangMatrix n (Fin.tail x) (Fin.tail y) := by
          simp
        have h2 :
            ∑ z' : Cube n,
              (if Fin.tail x = z' then (1 : ℝ) else 0) * huangMatrix n z' (Fin.tail y) =
                huangMatrix n (Fin.tail x) (Fin.tail y) := by
          simp [eq_comm]
        rw [h1, h2, add_neg_cancel]
      · simp only [huangMatrix, hx, hy, Fin.cons_zero, Fin.tail_cons, Bool.true_eq_false,
          false_and, ↓reduceIte, neg_mul, Finset.sum_neg_distrib]
        have h1 :
            ∑ z' : Cube n,
              (if Fin.tail x = z' then (1 : ℝ) else 0) * huangMatrix n z' (Fin.tail y) =
                huangMatrix n (Fin.tail x) (Fin.tail y) := by
          simp [eq_comm]
        have h2 :
            ∑ z' : Cube n,
              huangMatrix n (Fin.tail x) z' * (if z' = Fin.tail y then (1 : ℝ) else 0) =
                huangMatrix n (Fin.tail x) (Fin.tail y) := by
          simp
        rw [h1, h2, add_neg_cancel]
      · simp only [huangMatrix, hx, hy, Fin.cons_zero, Fin.tail_cons, true_and, neg_mul_neg]
        rw [hih (Fin.tail x) (Fin.tail y)]
        have hdelta :
            ∑ z' : Cube n,
              (if Fin.tail x = z' then (1 : ℝ) else 0) * (if z' = Fin.tail y then 1 else 0) =
                if Fin.tail x = Fin.tail y then 1 else 0 := by
          simp [eq_comm]
        rw [hdelta]
        split_ifs <;> ring

private theorem flipBit_zero_cons {n : ℕ} (b : Bool) (u : Cube n) :
    flipBit (0 : Fin (n + 1)) (Fin.cons b u) = Fin.cons (!b) u := by
  funext j
  refine Fin.cases ?_ ?_ j
  · simp [flipBit, PTFSensitivityFloor.flip]
  · intro i
    simp [flipBit, PTFSensitivityFloor.flip]

private theorem flipBit_succ_cons {n : ℕ} (i : Fin n) (b : Bool) (u : Cube n) :
    flipBit i.succ (Fin.cons b u) = Fin.cons b (flipBit i u) := by
  funext j
  refine Fin.cases ?_ ?_ j
  · simp [flipBit, PTFSensitivityFloor.flip, Function.update_of_ne (Fin.succ_ne_zero i).symm]
  · intro k
    by_cases hki : k = i
    · subst hki; simp [flipBit, PTFSensitivityFloor.flip]
    · have hne : k.succ ≠ i.succ := fun h => hki (Fin.succ_injective _ h)
      simp [flipBit, PTFSensitivityFloor.flip, hki, hne]

/-- Every nonzero entry of `huangMatrix n` connects Hamming-distance-`1` vertices and has
absolute value `1`. -/
theorem huangMatrix_entry_ne_zero {n : ℕ} {x y : Cube n} (h : huangMatrix n x y ≠ 0) :
    (∃! i : Fin n, y = flipBit i x) ∧ |huangMatrix n x y| = 1 := by
  induction n with
  | zero =>
      simp [huangMatrix] at h
  | succ n ih =>
      have hex_unique : ∀ i : Fin (n + 1), y = flipBit i x → ∃! j : Fin (n + 1), y = flipBit j x :=
        fun i hi => ⟨i, hi, fun j hj => flip_injective_direction x (hj.symm.trans hi)⟩
      simp only [huangMatrix] at h ⊢
      cases hx : x 0 <;> cases hy : y 0 <;> simp only [hx, hy] at h ⊢
      · obtain ⟨⟨i, hi, _⟩, habs⟩ := ih h
        refine ⟨hex_unique i.succ ?_, habs⟩
        rw [← Fin.cons_self_tail y, ← Fin.cons_self_tail x, hx, hy, hi, flipBit_succ_cons]
      · split_ifs at h with ht
        · refine ⟨hex_unique 0 ?_, by simp [ht]⟩
          rw [← Fin.cons_self_tail y, ← Fin.cons_self_tail x, hx, hy, ht, flipBit_zero_cons]
          rfl
        · exact absurd rfl h
      · split_ifs at h with ht
        · refine ⟨hex_unique 0 ?_, by simp [ht]⟩
          rw [← Fin.cons_self_tail y, ← Fin.cons_self_tail x, hx, hy, ht, flipBit_zero_cons]
          rfl
        · exact absurd rfl h
      · have h' : huangMatrix n (Fin.tail x) (Fin.tail y) ≠ 0 := neg_ne_zero.mp h
        obtain ⟨⟨i, hi, _⟩, habs⟩ := ih h'
        refine ⟨hex_unique i.succ ?_, by rw [abs_neg]; exact habs⟩
        rw [← Fin.cons_self_tail y, ← Fin.cons_self_tail x, hx, hy, hi, flipBit_succ_cons]

/-- Every entry of `huangMatrix n` has absolute value at most `1`. -/
theorem huangMatrix_abs_le_one {n : ℕ} (x y : Cube n) : |huangMatrix n x y| ≤ 1 := by
  by_cases h : huangMatrix n x y = 0
  · simp [h]
  · exact le_of_eq (huangMatrix_entry_ne_zero h).2

/-- Hamming weight of a Boolean cube vertex `x : Cube n`. -/
def hammingWeight {n : ℕ} (x : Cube n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => x i = true).card

/-- Parity sign `(-1)^(|x|) ∈ {-1, 1}` of vertex `x : Cube n`. -/
def paritySign {n : ℕ} (x : Cube n) : ℝ :=
  (-1 : ℝ) ^ (hammingWeight x)

@[simp] theorem paritySign_sq {n : ℕ} (x : Cube n) : paritySign x * paritySign x = 1 := by
  unfold paritySign
  rw [← mul_pow]
  norm_num

theorem paritySign_cases {n : ℕ} (x : Cube n) : paritySign x = 1 ∨ paritySign x = -1 := by
  unfold paritySign
  rcases Nat.even_or_odd (hammingWeight x) with he | ho
  · left; exact he.neg_one_pow
  · right; exact ho.neg_one_pow

/-- Flipping any single coordinate negates `paritySign`. -/
theorem paritySign_flip {n : ℕ} (i : Fin n) (x : Cube n) :
    paritySign (flipBit i x) = -paritySign x := by
  unfold paritySign hammingWeight
  let S : Finset (Fin n) := Finset.univ.filter fun j => x j = true
  let S' : Finset (Fin n) := Finset.univ.filter fun j => flipBit i x j = true
  change (-1 : ℝ) ^ S'.card = -((-1 : ℝ) ^ S.card)
  cases hxi : x i
  · have hS' : S' = insert i S := by
      ext j
      simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hji : j = i
      · subst hji; simp [flipBit, flip_apply_same, hxi]
      · simp [flipBit, flip_apply_ne i x j hji, hji]
    have hnot : i ∉ S := by simp [S, hxi]
    rw [hS', Finset.card_insert_of_notMem hnot, pow_succ]
    ring
  · have hS : S = insert i S' := by
      ext j
      simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hji : j = i
      · subst hji; simp [flipBit, flip_apply_same, hxi]
      · simp [flipBit, flip_apply_ne i x j hji, hji]
    have hnot : i ∉ S' := by simp [S', flipBit, flip_apply_same, hxi]
    rw [hS, Finset.card_insert_of_notMem hnot, pow_succ]
    ring

/-- The diagonal parity-sign involution `(S v) x = (-1)^|x| * v x`. -/
def paritySignLin (n : ℕ) : (Cube n → ℝ) →ₗ[ℝ] (Cube n → ℝ) where
  toFun v x := paritySign x * v x
  map_add' u v := funext fun x => mul_add _ _ _
  map_smul' c v := funext fun x => by simp [mul_left_comm]

@[simp] theorem paritySignLin_invol (n : ℕ) (v : Cube n → ℝ) :
    paritySignLin n (paritySignLin n v) = v := by
  funext x
  simp [paritySignLin, ← mul_assoc]

/-- **Anticommutation Identity (`huangMatrix_anticomm`):**
Because `A_n` connects only vertices of opposite parity, `A_n (S v) = - S (A_n v)`. -/
theorem huangMatrix_anticomm (n : ℕ) (v : Cube n → ℝ) :
    (huangMatrix n).mulVec (paritySignLin n v) = -paritySignLin n ((huangMatrix n).mulVec v) := by
  funext x
  simp only [Matrix.mulVec, dotProduct, paritySignLin, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.neg_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : huangMatrix n x y = 0
  · simp [h]
  · obtain ⟨⟨i, rfl, _⟩, _⟩ := huangMatrix_entry_ne_zero h
    rw [paritySign_flip]
    ring

/-- The `+√n` eigenspace `V_+ = ker(A_n - √n · I)` of `huangMatrix n`. -/
def huangPosEigenspace (n : ℕ) : Submodule ℝ (Cube n → ℝ) :=
  LinearMap.ker ((Matrix.mulVecLin (huangMatrix n)) - Real.sqrt (n : ℝ) • LinearMap.id)

/-- The `-√n` eigenspace `V_- = ker(A_n + √n · I)` of `huangMatrix n`. -/
def huangNegEigenspace (n : ℕ) : Submodule ℝ (Cube n → ℝ) :=
  LinearMap.ker ((Matrix.mulVecLin (huangMatrix n)) + Real.sqrt (n : ℝ) • LinearMap.id)

theorem mem_huangPosEigenspace {n : ℕ} {v : Cube n → ℝ} :
    v ∈ huangPosEigenspace n ↔ (huangMatrix n).mulVec v = Real.sqrt (n : ℝ) • v := by
  simp [huangPosEigenspace, LinearMap.mem_ker, sub_eq_zero]

theorem mem_huangNegEigenspace {n : ℕ} {v : Cube n → ℝ} :
    v ∈ huangNegEigenspace n ↔ (huangMatrix n).mulVec v = -(Real.sqrt (n : ℝ) • v) := by
  simp [huangNegEigenspace, LinearMap.mem_ker, add_eq_zero_iff_eq_neg]

private theorem huangMatrix_mulVec_mulVec (n : ℕ) (v : Cube n → ℝ) :
    (huangMatrix n).mulVec ((huangMatrix n).mulVec v) = (n : ℝ) • v := by
  rw [Matrix.mulVec_mulVec, huangMatrix_sq, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- **Exact Half-Space Eigenspace Dimension (`huang_pos_eigenspace_finrank`):**
For every `n ≥ 1`, `V_+ ⊕ V_- = ℝ^(2^n)` and `paritySignLin` gives `V_+ ≃ₗ[ℝ] V_-`, hence
`Module.finrank ℝ (huangPosEigenspace n) = 2 ^ (n - 1)`. -/
theorem huang_pos_eigenspace_finrank {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℝ (huangPosEigenspace n) = 2 ^ (n - 1) := by
  set lam : ℝ := Real.sqrt (n : ℝ) with hlam_def
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
  have hlam_sq : lam * lam = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
  -- Step 1: `V_+ ⊓ V_- = ⊥`
  have hinf : huangPosEigenspace n ⊓ huangNegEigenspace n = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_inf, mem_huangPosEigenspace, mem_huangNegEigenspace] at hv
    rw [Submodule.mem_bot]
    funext x
    have h1 := congrFun hv.1 x
    have h2 := congrFun hv.2 x
    simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul, ← hlam_def] at h1 h2
    have hmul : (2 * lam) * v x = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h2l | hvx
    · exfalso; linarith
    · exact hvx
  -- Step 2: `V_+ ⊔ V_- = ⊤`
  have hsup : huangPosEigenspace n ⊔ huangNegEigenspace n = ⊤ := by
    rw [eq_top_iff]
    intro v _
    let vp : Cube n → ℝ := (1 / (2 * lam)) • ((huangMatrix n).mulVec v + lam • v)
    let vm : Cube n → ℝ := (1 / (2 * lam)) • (lam • v - (huangMatrix n).mulVec v)
    have hvp : vp ∈ huangPosEigenspace n := by
      rw [mem_huangPosEigenspace]
      dsimp only [vp]
      rw [Matrix.mulVec_smul, Matrix.mulVec_add, huangMatrix_mulVec_mulVec, Matrix.mulVec_smul]
      funext x
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← hlam_def]
      rw [← hlam_sq]
      ring
    have hvm : vm ∈ huangNegEigenspace n := by
      rw [mem_huangNegEigenspace]
      dsimp only [vm]
      rw [Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, huangMatrix_mulVec_mulVec]
      funext x
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul, ← hlam_def]
      rw [← hlam_sq]
      ring
    have hadd : vp + vm = v := by
      funext x
      simp only [vp, vm, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp [hlam_ne]
      ring
    rw [← hadd]
    exact Submodule.add_mem_sup hvp hvm
  -- Step 3: `paritySignLin` maps `V_+ ≃ₗ[ℝ] V_-`
  have hmap_pos : ∀ v ∈ huangPosEigenspace n, paritySignLin n v ∈ huangNegEigenspace n := by
    intro v hv
    rw [mem_huangPosEigenspace] at hv
    rw [mem_huangNegEigenspace, huangMatrix_anticomm, hv, map_smul]
  have hmap_neg : ∀ v ∈ huangNegEigenspace n, paritySignLin n v ∈ huangPosEigenspace n := by
    intro v hv
    rw [mem_huangNegEigenspace] at hv
    rw [mem_huangPosEigenspace, huangMatrix_anticomm, hv, map_neg, map_smul, neg_neg]
  let e : huangPosEigenspace n ≃ₗ[ℝ] huangNegEigenspace n :=
    { toFun := fun v => ⟨paritySignLin n v.1, hmap_pos v.1 v.2⟩
      map_add' := fun u v => Subtype.ext (map_add (paritySignLin n) u.1 v.1)
      map_smul' := fun c v => Subtype.ext (map_smul (paritySignLin n) c v.1)
      invFun := fun v => ⟨paritySignLin n v.1, hmap_neg v.1 v.2⟩
      left_inv := fun v => Subtype.ext (paritySignLin_invol n v.1)
      right_inv := fun v => Subtype.ext (paritySignLin_invol n v.1) }
  have hrank_eq : Module.finrank ℝ (huangPosEigenspace n) =
      Module.finrank ℝ (huangNegEigenspace n) := e.finrank_eq
  -- Step 4: `finrank V_+ + finrank V_- = 2^n`
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (huangPosEigenspace n) (huangNegEigenspace n)
  rw [hsup, hinf, finrank_top, finrank_bot, add_zero, hrank_eq] at hsum
  have htot : Module.finrank ℝ (Cube n → ℝ) = 2 ^ n := by
    rw [Module.finrank_pi, card_cube]
  rw [htot] at hsum
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  omega

/-- Coordinates `i` along which `x` has an adjacent neighbor inside `H`. -/
def inducedNeighbors {n : ℕ} (H : Finset (Cube n)) (x : Cube n) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => flipBit i x ∈ H

/-- Induced hypercube degree of vertex `x` inside subset `H ⊆ {0, 1}^n`. -/
def inducedDeg {n : ℕ} (H : Finset (Cube n)) (x : Cube n) : ℕ :=
  (inducedNeighbors H x).card

/-- Coordinate-support subspace `{v : Cube n → ℝ | ∀ x ∉ H, v x = 0}`. -/
def supportSubspace {n : ℕ} (H : Finset (Cube n)) : Submodule ℝ (Cube n → ℝ) where
  carrier := {v | ∀ x, x ∉ H → v x = 0}
  add_mem' hu hv x hx := by simp [hu x hx, hv x hx]
  zero_mem' _ _ := rfl
  smul_mem' c _ hv x hx := by simp [hv x hx]

theorem supportSubspace_finrank {n : ℕ} (H : Finset (Cube n)) :
    Module.finrank ℝ (supportSubspace H) = H.card := by
  let e : supportSubspace H ≃ₗ[ℝ] (H → ℝ) :=
    { toFun := fun v x => v.1 x.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun u =>
        ⟨fun x => if hx : x ∈ H then u ⟨x, hx⟩ else 0,
         fun x hx => by simp [hx]⟩
      left_inv := fun v => by
        ext x
        by_cases hx : x ∈ H
        · simp [hx]
        · simp [hx, v.2 x hx]
      right_inv := fun u => by
        ext x
        simp [x.2] }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_coe]

/-- **Hao Huang's (2019) Hypercube Theorem (`huang_hypercube_max_degree`):**
Every induced subgraph `H ⊆ {0, 1}^n` (`n ≥ 1`) with strictly more than half the vertices
(`2 ^ (n - 1) < H.card`) contains a vertex `x ∈ H` of induced degree at least `√n`
(`n ≤ (inducedDeg H x) ^ 2`). -/
theorem huang_hypercube_max_degree {n : ℕ} (hn : 1 ≤ n) (H : Finset (Cube n))
    (hcard : 2 ^ (n - 1) < H.card) :
    ∃ x ∈ H, Real.sqrt (n : ℝ) ≤ (inducedDeg H x : ℝ) ∧ n ≤ (inducedDeg H x) ^ 2 := by
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (supportSubspace H) (huangPosEigenspace n)
  rw [supportSubspace_finrank, huang_pos_eigenspace_finrank hn] at hsum
  have hsup_le : Module.finrank ℝ (supportSubspace H ⊔ huangPosEigenspace n : Submodule ℝ (Cube n → ℝ)) ≤
      2 ^ n := by
    calc Module.finrank ℝ (supportSubspace H ⊔ huangPosEigenspace n : Submodule ℝ (Cube n → ℝ))
        ≤ Module.finrank ℝ (Cube n → ℝ) := Submodule.finrank_le _
      _ = 2 ^ n := by rw [Module.finrank_pi, card_cube]
  have hpow : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ', two_mul]
  have hinf_pos : 0 < Module.finrank ℝ (supportSubspace H ⊓ huangPosEigenspace n : Submodule ℝ (Cube n → ℝ)) := by
    omega
  have hinf_ne : (supportSubspace H ⊓ huangPosEigenspace n) ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hinf_pos
    exact Nat.lt_irrefl 0 hinf_pos
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne
  rw [Submodule.mem_inf, mem_huangPosEigenspace] at hv_mem
  have hv_supp : ∀ x, x ∉ H → v x = 0 := hv_mem.1
  have hv_eig : (huangMatrix n).mulVec v = Real.sqrt (n : ℝ) • v := hv_mem.2
  have hH_ne : H.Nonempty := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hcard)
  obtain ⟨x, hxH, hxmax⟩ := Finset.exists_max_image H (fun y => |v y|) hH_ne
  have hvx_pos : 0 < |v x| := by
    by_contra hle
    have hzero : |v x| = 0 := le_antisymm (not_lt.mp hle) (abs_nonneg _)
    apply hv_ne
    funext y
    by_cases hyH : y ∈ H
    · exact abs_eq_zero.mp (le_antisymm ((hxmax y hyH).trans_eq hzero) (abs_nonneg _))
    · exact hv_supp y hyH
  -- Bound `√n * |v x| = |(A_n v) x| ≤ (inducedDeg H x) * |v x|`
  have heig_x : Real.sqrt (n : ℝ) * v x = ∑ y : Cube n, huangMatrix n x y * v y := by
    have h := congrFun hv_eig x
    simpa [Matrix.mulVec, dotProduct] using h.symm
  have hsum_restrict :
      ∑ y : Cube n, huangMatrix n x y * v y =
        ∑ i ∈ inducedNeighbors H x, huangMatrix n x (flipBit i x) * v (flipBit i x) := by
    have hsub :
        (inducedNeighbors H x).image (fun i => flipBit i x) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image]
      intro i _ j _ hij
      exact flip_injective_direction x hij
    · intro y _ hy_not
      by_cases hA : huangMatrix n x y = 0
      · simp [hA]
      · obtain ⟨⟨i, rfl, _⟩, _⟩ := huangMatrix_entry_ne_zero hA
        have hnotH : flipBit i x ∉ H := by
          intro hmem
          apply hy_not
          refine Finset.mem_image.mpr ⟨i, ?_, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmem⟩
        rw [hv_supp (flipBit i x) hnotH, mul_zero]
  have hbound : Real.sqrt (n : ℝ) * |v x| ≤ (inducedDeg H x : ℝ) * |v x| := by
    calc Real.sqrt (n : ℝ) * |v x|
        = |Real.sqrt (n : ℝ) * v x| := by rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      _ = |∑ i ∈ inducedNeighbors H x, huangMatrix n x (flipBit i x) * v (flipBit i x)| := by
            rw [heig_x, hsum_restrict]
      _ ≤ ∑ i ∈ inducedNeighbors H x, |huangMatrix n x (flipBit i x) * v (flipBit i x)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ inducedNeighbors H x, |v x| := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hmemH : flipBit i x ∈ H := by
              unfold inducedNeighbors at hi
              exact (Finset.mem_filter.mp hi).2
            rw [abs_mul]
            calc |huangMatrix n x (flipBit i x)| * |v (flipBit i x)|
                ≤ 1 * |v x| := mul_le_mul (huangMatrix_abs_le_one x (flipBit i x))
                    (hxmax (flipBit i x) hmemH) (abs_nonneg _) zero_le_one
              _ = |v x| := one_mul _
      _ = (inducedDeg H x : ℝ) * |v x| := by
            simp [inducedDeg, nsmul_eq_mul]
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ (inducedDeg H x : ℝ) :=
    le_of_mul_le_mul_right hbound hvx_pos
  have hsq_le : n ≤ (inducedDeg H x) ^ 2 := by
    have hreal : (n : ℝ) ≤ ((inducedDeg H x : ℝ)) ^ 2 := by
      calc (n : ℝ) = (Real.sqrt (n : ℝ)) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg n)).symm
        _ ≤ (inducedDeg H x : ℝ) ^ 2 :=
            pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    exact_mod_cast hreal
  exact ⟨x, hxH, hsqrt_le, hsq_le⟩

/-! ## Section 2: Walsh–Fourier Expansion, `exactRealDeg`, Integer-PTF Bridge, and Huang's Sensitivity Theorem -/

/-- Walsh character `χ_S(x) = ∏_{i ∈ S} cubeCoord x i ∈ {-1, 1}`. -/
def walsh {n : ℕ} (S : Finset (Fin n)) (x : Cube n) : ℝ :=
  ∏ i ∈ S, cubeCoord x i

/-- Exact Walsh–Fourier coefficient `f̂(S) = 2^(-n) ∑_x f(x) χ_S(x)`. -/
def fourierCoeff {n : ℕ} (f : Cube n → ℝ) (S : Finset (Fin n)) : ℝ :=
  (∑ x : Cube n, f x * walsh S x) / (2 : ℝ) ^ n

theorem walsh_empty {n : ℕ} (x : Cube n) : walsh (∅ : Finset (Fin n)) x = 1 := by
  simp [walsh]

theorem walsh_flip_of_mem {n : ℕ} {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) (x : Cube n) :
    walsh S (flipBit i x) = -walsh S x := by
  unfold walsh
  rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi, flipBit, cubeCoord_flip_same]
  have hrest : ∏ j ∈ S.erase i, cubeCoord (flipBit i x) j = ∏ j ∈ S.erase i, cubeCoord x j :=
    Finset.prod_congr rfl fun j hj => cubeCoord_flip_ne x i j (Finset.ne_of_mem_erase hj)
  rw [hrest]
  ring

theorem walsh_mul {n : ℕ} (S T : Finset (Fin n)) (x : Cube n) :
    walsh S x * walsh T x = walsh (symmDiff S T) x := by
  unfold walsh
  have hST : S = (S \ T) ∪ (S ∩ T) := (Finset.sdiff_union_inter S T).symm
  have hTS : T = (T \ S) ∪ (S ∩ T) := by
    rw [Finset.inter_comm]; exact (Finset.sdiff_union_inter T S).symm
  have hd1 : Disjoint (S \ T) (S ∩ T) := Finset.disjoint_sdiff_inter S T
  have hd2 : Disjoint (T \ S) (S ∩ T) := by
    rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter T S
  have hd3 : Disjoint (S \ T) (T \ S) := disjoint_sdiff_sdiff
  have hsq : (∏ i ∈ S ∩ T, cubeCoord x i) * (∏ i ∈ S ∩ T, cubeCoord x i) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => by simpa [sq] using cubeCoord_sq x i
  have h1 : ∏ i ∈ S, cubeCoord x i =
      (∏ i ∈ S \ T, cubeCoord x i) * (∏ i ∈ S ∩ T, cubeCoord x i) := by
    conv_lhs => rw [hST]
    exact Finset.prod_union hd1
  have h2 : ∏ i ∈ T, cubeCoord x i =
      (∏ i ∈ T \ S, cubeCoord x i) * (∏ i ∈ S ∩ T, cubeCoord x i) := by
    conv_lhs => rw [hTS]
    exact Finset.prod_union hd2
  calc (∏ i ∈ S, cubeCoord x i) * (∏ i ∈ T, cubeCoord x i)
      = ((∏ i ∈ S \ T, cubeCoord x i) * (∏ i ∈ S ∩ T, cubeCoord x i)) *
          ((∏ i ∈ T \ S, cubeCoord x i) * (∏ i ∈ S ∩ T, cubeCoord x i)) := by rw [h1, h2]
    _ = (∏ i ∈ S \ T, cubeCoord x i) * (∏ i ∈ T \ S, cubeCoord x i) *
          ((∏ i ∈ S ∩ T, cubeCoord x i) * (∏ i ∈ S ∩ T, cubeCoord x i)) := by ring
    _ = (∏ i ∈ S \ T, cubeCoord x i) * (∏ i ∈ T \ S, cubeCoord x i) := by rw [hsq, mul_one]
    _ = ∏ i ∈ (S \ T) ∪ (T \ S), cubeCoord x i := (Finset.prod_union hd3).symm
    _ = ∏ i ∈ symmDiff S T, cubeCoord x i := by rw [Finset.symmDiff_def]

theorem sum_walsh {n : ℕ} (S : Finset (Fin n)) :
    ∑ x : Cube n, walsh S x = if S = ∅ then (2 : ℝ) ^ n else 0 := by
  by_cases hS : S = ∅
  · subst hS
    simp [walsh]
  · simp only [hS, ↓reduceIte]
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    have hbij : ∑ x : Cube n, walsh S (flipBit i x) = ∑ x : Cube n, walsh S x := by
      let e : Cube n ≃ Cube n :=
        { toFun := flipBit i
          invFun := flipBit i
          left_inv := flip_flip i
          right_inv := flip_flip i }
      exact Fintype.sum_equiv e (fun x => walsh S (flipBit i x)) (fun x => walsh S x) (fun _ => rfl)
    have hneg : ∑ x : Cube n, walsh S (flipBit i x) = -(∑ x : Cube n, walsh S x) := by
      simp_rw [walsh_flip_of_mem hi, Finset.sum_neg_distrib]
    linarith

/-- Walsh character orthogonality: `∑_x χ_S(x) χ_T(x) = 2^n · δ_{S, T}`. -/
theorem sum_walsh_mul {n : ℕ} (S T : Finset (Fin n)) :
    ∑ x : Cube n, walsh S x * walsh T x = if S = T then (2 : ℝ) ^ n else 0 := by
  simp_rw [walsh_mul]
  rw [sum_walsh]
  have hiff : symmDiff S T = ∅ ↔ S = T := by
    rw [← Finset.bot_eq_empty, symmDiff_eq_bot]
  simp only [hiff]

/-- Dual orthogonality: `∑_S χ_S(x) χ_S(y) = 2^n · δ_{x, y}`. -/
theorem sum_walsh_dual {n : ℕ} (x y : Cube n) :
    ∑ S : Finset (Fin n), walsh S x * walsh S y = if x = y then (2 : ℝ) ^ n else 0 := by
  have hprod :
      ∑ S : Finset (Fin n), walsh S x * walsh S y =
        ∏ i : Fin n, (1 + cubeCoord x i * cubeCoord y i) := by
    have h1 : ∀ S : Finset (Fin n),
        walsh S x * walsh S y = ∏ i ∈ S, (cubeCoord x i * cubeCoord y i) := by
      intro S; simp only [walsh, Finset.prod_mul_distrib]
    simp_rw [h1]
    rw [Finset.prod_one_add]
    exact Finset.sum_congr (by ext S; simp) fun _ _ => rfl
  rw [hprod]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    have hterm : ∀ i : Fin n, 1 + cubeCoord x i * cubeCoord x i = (2 : ℝ) := by
      intro i
      have hsq : cubeCoord x i * cubeCoord x i = 1 := by simpa [sq] using cubeCoord_sq x i
      linarith
    simp_rw [hterm]
    simp
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ i : Fin n, x i ≠ y i := by
      by_contra hall
      push Not at hall
      exact hxy (funext hall)
    obtain ⟨i, hi⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    cases hx : x i <;> cases hy : y i <;> simp [hx, hy] at hi <;> simp [cubeCoord, hx, hy]

/-- Exact Walsh–Fourier expansion on `{0, 1}^n`. -/
theorem fourier_expansion {n : ℕ} (f : Cube n → ℝ) (x : Cube n) :
    f x = ∑ S : Finset (Fin n), fourierCoeff f S * walsh S x := by
  symm
  unfold fourierCoeff
  have h2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  calc ∑ S : Finset (Fin n), (∑ y : Cube n, f y * walsh S y) / (2 : ℝ) ^ n * walsh S x
      = (∑ S : Finset (Fin n), ∑ y : Cube n, f y * (walsh S y * walsh S x)) / (2 : ℝ) ^ n := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [div_mul_eq_mul_div, Finset.sum_mul]
          congr 1
          exact Finset.sum_congr rfl fun y _ => by ring
    _ = (∑ y : Cube n, f y * ∑ S : Finset (Fin n), walsh S y * walsh S x) / (2 : ℝ) ^ n := by
          rw [Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    _ = (∑ y : Cube n, f y * (if y = x then (2 : ℝ) ^ n else 0)) / (2 : ℝ) ^ n := by
          simp_rw [sum_walsh_dual]
    _ = f x := by
          simp [h2n]

/-- Canonical multilinear real Fourier polynomial representing `f : Cube n → ℝ`. -/
def fourierPoly {n : ℕ} (f : Cube n → ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => fourierCoeff f S ≠ 0),
    MvPolynomial.C (fourierCoeff f S) * ∏ i ∈ S, MvPolynomial.X i

theorem fourierPoly_eval {n : ℕ} (f : Cube n → ℝ) (x : Cube n) :
    (fourierPoly f).eval (cubeCoord x) = f x := by
  unfold fourierPoly
  rw [map_sum]
  simp only [map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X]
  change ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => fourierCoeff f S ≠ 0),
      fourierCoeff f S * walsh S x = f x
  rw [fourier_expansion f x]
  symm
  refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
  intro S _ hnot
  have hz : fourierCoeff f S = 0 := by
    by_contra hne
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hne⟩)
  simp [hz]

/-- Exact real polynomial degree of a Boolean function `f : Cube n → Bool`:
the maximum size of a subset `S` with nonzero Walsh–Fourier coefficient `f̂(S)`. -/
def exactRealDeg {n : ℕ} (f : Cube n → Bool) : ℕ :=
  (Finset.univ.filter fun S : Finset (Fin n) => fourierCoeff (boolSign ∘ f) S ≠ 0).sup Finset.card

theorem exactRealDeg_le_n {n : ℕ} (f : Cube n → Bool) : exactRealDeg f ≤ n := by
  unfold exactRealDeg
  refine Finset.sup_le fun S _ => ?_
  calc S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ S
    _ = n := Fintype.card_fin n

private theorem totalDegree_sum_le {ι σ R : Type*} [CommSemiring R]
    (s : Finset ι) (g : ι → MvPolynomial σ R) (d : ℕ)
    (h : ∀ i ∈ s, (g i).totalDegree ≤ d) :
    (∑ i ∈ s, g i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · exact h a (Finset.mem_insert_self a t)
      · exact ih fun i hi => h i (Finset.mem_insert_of_mem hi)

private theorem totalDegree_prod_le {ι σ R : Type*} [CommSemiring R]
    (s : Finset ι) (g : ι → MvPolynomial σ R) :
    (∏ i ∈ s, g i).totalDegree ≤ ∑ i ∈ s, (g i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

theorem fourierPoly_totalDegree_le {n : ℕ} (f : Cube n → Bool) :
    (fourierPoly (boolSign ∘ f)).totalDegree ≤ exactRealDeg f := by
  unfold fourierPoly exactRealDeg
  refine totalDegree_sum_le _ _ _ fun S hS => ?_
  have h1 : (MvPolynomial.C (fourierCoeff (boolSign ∘ f) S) *
      ∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ)).totalDegree ≤ S.card := by
    calc (MvPolynomial.C (fourierCoeff (boolSign ∘ f) S) *
            ∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ)).totalDegree
        ≤ (MvPolynomial.C (fourierCoeff (boolSign ∘ f) S)).totalDegree +
            (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ)).totalDegree :=
              MvPolynomial.totalDegree_mul _ _
      _ ≤ ∑ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ).totalDegree := by
            rw [MvPolynomial.totalDegree_C, zero_add]
            exact totalDegree_prod_le S (fun i => (MvPolynomial.X i : MvPolynomial (Fin n) ℝ))
      _ = S.card := by
            simp
  exact h1.trans (Finset.le_sup (f := Finset.card) hS)

/-- **Uniqueness / Minimality of `exactRealDeg`:**
Every real multivariate polynomial `P` computing `boolSign ∘ f` on `{-1, 1}^n` has total degree
at least `exactRealDeg f`. -/
theorem exactRealDeg_le_of_poly_eval {n : ℕ} (f : Cube n → Bool)
    (P : MvPolynomial (Fin n) ℝ)
    (hP : ∀ x : Cube n, P.eval (cubeCoord x) = boolSign (f x)) :
    exactRealDeg f ≤ P.totalDegree := by
  let oddSupp : (Fin n →₀ ℕ) → Finset (Fin n) := fun m =>
    Finset.univ.filter fun i : Fin n => m i % 2 = 1
  have hmon : ∀ (m : Fin n →₀ ℕ) (x : Cube n),
      (∏ i : Fin n, cubeCoord x i ^ m i) = walsh (oddSupp m) x := by
    intro m x
    have hpow : ∀ i : Fin n, cubeCoord x i ^ m i =
        if i ∈ oddSupp m then cubeCoord x i else 1 := by
      intro i
      have hdiv := Nat.div_add_mod (m i) 2
      have hsq : (cubeCoord x i ^ 2) ^ (m i / 2) = 1 := by rw [cubeCoord_sq, one_pow]
      have hsplit : cubeCoord x i ^ m i = (cubeCoord x i ^ 2) ^ (m i / 2) * cubeCoord x i ^ (m i % 2) := by
        rw [← pow_mul, ← pow_add, hdiv]
      rw [hsplit, hsq, one_mul]
      rcases Nat.mod_two_eq_zero_or_one (m i) with h0 | h1
      · have hnot : i ∉ oddSupp m := by simp [oddSupp, h0]
        simp [h0, hnot]
      · have hmem : i ∈ oddSupp m := by simp [oddSupp, h1]
        simp [h1, hmem]
    calc ∏ i : Fin n, cubeCoord x i ^ m i
        = ∏ i : Fin n, (if i ∈ oddSupp m then cubeCoord x i else 1) :=
            Finset.prod_congr rfl fun i _ => hpow i
      _ = ∏ i ∈ oddSupp m, cubeCoord x i := by
            rw [Finset.prod_ite_mem, Finset.univ_inter]
      _ = walsh (oddSupp m) x := rfl
  have hcoeff : ∀ S : Finset (Fin n),
      fourierCoeff (boolSign ∘ f) S =
        ∑ m ∈ P.support, if oddSupp m = S then P.coeff m else 0 := by
    intro S
    unfold fourierCoeff
    have hev : ∀ x : Cube n,
        (boolSign ∘ f) x = ∑ m ∈ P.support, P.coeff m * walsh (oddSupp m) x := by
      intro x
      simp only [Function.comp_apply, ← hP x, MvPolynomial.eval_eq']
      refine Finset.sum_congr rfl fun m _ => by rw [hmon m x]
    simp_rw [hev, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ => ?_
    have h2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    calc (∑ x : Cube n, P.coeff m * walsh (oddSupp m) x * walsh S x) / (2 : ℝ) ^ n
        = P.coeff m * (∑ x : Cube n, walsh (oddSupp m) x * walsh S x) / (2 : ℝ) ^ n := by
            congr 1
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ => by ring
      _ = P.coeff m * (if oddSupp m = S then (2 : ℝ) ^ n else 0) / (2 : ℝ) ^ n := by
            rw [sum_walsh_mul]
      _ = if oddSupp m = S then P.coeff m else 0 := by
            split_ifs <;> simp [h2n]
  unfold exactRealDeg
  refine Finset.sup_le fun S hS => ?_
  have hne : fourierCoeff (boolSign ∘ f) S ≠ 0 := (Finset.mem_filter.mp hS).2
  rw [hcoeff S] at hne
  have hex : ∃ m ∈ P.support, oddSupp m = S := by
    by_contra hall
    push Not at hall
    apply hne
    exact Finset.sum_eq_zero fun m hm => ite_eq_right (hall m hm)
  obtain ⟨m, hmP, hmS⟩ := hex
  have hcard_le : (oddSupp m).card ≤ m.sum (fun _ k => k) := by
    have hsub : oddSupp m ⊆ m.support := by
      intro i hi
      have h1 : m i % 2 = 1 := (Finset.mem_filter.mp hi).2
      rw [Finsupp.mem_support_iff]; omega
    calc (oddSupp m).card
        = ∑ _i ∈ oddSupp m, 1 := by simp
      _ ≤ ∑ i ∈ oddSupp m, m i := by
            refine Finset.sum_le_sum fun i hi => ?_
            have h1 : m i % 2 = 1 := (Finset.mem_filter.mp hi).2
            omega
      _ ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum_of_subset hsub
      _ = m.sum (fun _ k => k) := rfl
  rw [← hmS]
  exact hcard_le.trans (MvPolynomial.le_totalDegree hmP)

/-- Exact integer-scaled Fourier polynomial `2^n · fourierPoly f` over `{0, 1}^n` (`MvPolynomial (Fin n) ℤ`),
bridging every integer PTF degree lower bound directly onto `exactRealDeg f`. -/
def intFourierPoly01 {n : ℕ} (f : Cube n → Bool) : MvPolynomial (Fin n) ℤ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => fourierCoeff (boolSign ∘ f) S ≠ 0),
    MvPolynomial.C (∑ x : Cube n, (if f x then (1 : ℤ) else -1) *
        ∏ i ∈ S, (if x i then (1 : ℤ) else -1)) *
      ∏ i ∈ S, (2 * MvPolynomial.X i - 1)

theorem intFourierPoly01_totalDegree_le {n : ℕ} (f : Cube n → Bool) :
    (intFourierPoly01 f).totalDegree ≤ exactRealDeg f := by
  unfold intFourierPoly01 exactRealDeg
  refine totalDegree_sum_le _ _ _ fun S hS => ?_
  have hlin : ∀ i : Fin n, (2 * (MvPolynomial.X i : MvPolynomial (Fin n) ℤ) - 1).totalDegree ≤ 1 := by
    intro i
    calc (2 * (MvPolynomial.X i : MvPolynomial (Fin n) ℤ) - 1).totalDegree
        ≤ max (2 * (MvPolynomial.X i : MvPolynomial (Fin n) ℤ)).totalDegree (1 : MvPolynomial (Fin n) ℤ).totalDegree :=
            MvPolynomial.totalDegree_sub _ _
      _ ≤ max ((2 : MvPolynomial (Fin n) ℤ).totalDegree + (MvPolynomial.X i : MvPolynomial (Fin n) ℤ).totalDegree) 0 := by
            rw [MvPolynomial.totalDegree_one]
            exact max_le_max_right 0 (MvPolynomial.totalDegree_mul _ _)
      _ ≤ 1 := by
            have h2 : (2 : MvPolynomial (Fin n) ℤ).totalDegree = 0 := by
              simpa using (MvPolynomial.totalDegree_C (2 : ℤ) (σ := Fin n))
            simp [h2]
  have h1 :
      (MvPolynomial.C (∑ x : Cube n, (if f x then (1 : ℤ) else -1) *
          ∏ i ∈ S, (if x i then (1 : ℤ) else -1)) *
        ∏ i ∈ S, (2 * (MvPolynomial.X i : MvPolynomial (Fin n) ℤ) - 1)).totalDegree ≤ S.card := by
    calc _ ≤ (MvPolynomial.C (∑ x : Cube n, (if f x then (1 : ℤ) else -1) *
              ∏ i ∈ S, (if x i then (1 : ℤ) else -1))).totalDegree +
            (∏ i ∈ S, (2 * (MvPolynomial.X i : MvPolynomial (Fin n) ℤ) - 1)).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
      _ ≤ ∑ i ∈ S, (2 * (MvPolynomial.X i : MvPolynomial (Fin n) ℤ) - 1).totalDegree := by
            rw [MvPolynomial.totalDegree_C, zero_add]
            exact totalDegree_prod_le S (fun i => 2 * (MvPolynomial.X i : MvPolynomial (Fin n) ℤ) - 1)
      _ ≤ ∑ _i ∈ S, 1 := Finset.sum_le_sum fun i _ => hlin i
      _ = S.card := by simp
  exact h1.trans (Finset.le_sup (f := Finset.card) hS)

theorem intFourierPoly01_evalPTF {n : ℕ} (f : Cube n → Bool) (x : Cube n) :
    evalPTF (intFourierPoly01 f) 0 x = f x := by
  have hreal :
      (((intFourierPoly01 f).eval (fun i => boolToInt (x i)) : ℤ) : ℝ) =
        (2 : ℝ) ^ n * boolSign (f x) := by
    have hcoeff_cast : ∀ S : Finset (Fin n),
        ((∑ y : Cube n, (if f y then (1 : ℤ) else -1) *
          ∏ i ∈ S, (if y i then (1 : ℤ) else -1) : ℤ) : ℝ) =
          (2 : ℝ) ^ n * fourierCoeff (boolSign ∘ f) S := by
      intro S
      unfold fourierCoeff
      have h2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
      rw [mul_div_cancel₀ _ h2n]
      push_cast
      refine Finset.sum_congr rfl fun y _ => ?_
      have hb : (if f y = true then (1 : ℝ) else -1) = boolSign (f y) := by
        cases f y <;> simp [boolSign]
      have hw : (∏ i ∈ S, if y i = true then (1 : ℝ) else -1) = walsh S y := by
        unfold walsh
        refine Finset.prod_congr rfl fun i _ => ?_
        cases hyi : y i <;> simp [cubeCoord, hyi]
      rw [hb, hw]
      rfl
    have hterm_cast : ∀ i : Fin n,
        (((2 * boolToInt (x i) - 1 : ℤ)) : ℝ) = cubeCoord x i := by
      intro i
      cases hxi : x i <;> simp [boolToInt, cubeCoord, hxi]
    unfold intFourierPoly01
    rw [map_sum]
    push_cast
    simp only [map_mul, MvPolynomial.eval_C, map_prod, map_sub, map_one, map_ofNat, MvPolynomial.eval_X,
      Int.cast_mul, Int.cast_prod]
    have hsum :
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => fourierCoeff (boolSign ∘ f) S ≠ 0),
          (((∑ y : Cube n, (if f y then (1 : ℤ) else -1) *
            ∏ i ∈ S, (if y i then (1 : ℤ) else -1) : ℤ) : ℝ)) *
          ∏ i ∈ S, (((2 * boolToInt (x i) - 1 : ℤ)) : ℝ) =
        (2 : ℝ) ^ n * (fourierPoly (boolSign ∘ f)).eval (cubeCoord x) := by
      unfold fourierPoly
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [hcoeff_cast S]
      simp only [map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X]
      have hprod : ∏ i ∈ S, (((2 * boolToInt (x i) - 1 : ℤ)) : ℝ) =
          ∏ i ∈ S, cubeCoord x i := Finset.prod_congr rfl fun i _ => hterm_cast i
      rw [hprod, mul_assoc]
    rw [hsum, fourierPoly_eval]
    rfl
  unfold evalPTF
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  cases hfx : f x
  · rw [hfx] at hreal
    simp only [boolSign, Bool.false_eq_true, ↓reduceIte, mul_neg, mul_one] at hreal
    have hlt : ((intFourierPoly01 f).eval (fun i => boolToInt (x i)) : ℝ) < 0 := by linarith
    have hlt_int : (intFourierPoly01 f).eval (fun i => boolToInt (x i)) < 0 := by exact_mod_cast hlt
    exact decide_eq_false (not_le.mpr hlt_int)
  · rw [hfx] at hreal
    simp only [boolSign, ↓reduceIte, mul_one] at hreal
    have hge : (0 : ℝ) ≤ ((intFourierPoly01 f).eval (fun i => boolToInt (x i)) : ℝ) := by linarith
    have hge_int : 0 ≤ (intFourierPoly01 f).eval (fun i => boolToInt (x i)) := by exact_mod_cast hge
    exact decide_eq_true hge_int

/-- Any integer PTF degree lower bound for `f` immediately lower-bounds `exactRealDeg f`. -/
theorem exactRealDeg_ge_of_intPTF_lower {n k : ℕ} (f : Cube n → Bool)
    (hptf : ∀ (P : MvPolynomial (Fin n) ℤ) (θ : ℤ),
      (∀ x : Cube n, evalPTF P θ x = f x) → k ≤ P.totalDegree) :
    k ≤ exactRealDeg f :=
  (hptf (intFourierPoly01 f) 0 (intFourierPoly01_evalPTF f)).trans (intFourierPoly01_totalDegree_le f)

/-- Coordinates at which flipping a single bit changes `f x`. -/
def sensitiveCoords {n : ℕ} (f : Cube n → Bool) (x : Cube n) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => f (flipBit i x) ≠ f x

/-- Local point sensitivity `s(f, x)` of `f` at `x`. -/
def pointSensitivity {n : ℕ} (f : Cube n → Bool) (x : Cube n) : ℕ :=
  (sensitiveCoords f x).card

/-- Maximum sensitivity `s(f) = max_x s(f, x)` of `f : Cube n → Bool`. -/
def maxSensitivity {n : ℕ} (f : Cube n → Bool) : ℕ :=
  Finset.univ.sup (pointSensitivity f)

theorem pointSensitivity_le_maxSensitivity {n : ℕ} (f : Cube n → Bool) (x : Cube n) :
    pointSensitivity f x ≤ maxSensitivity f :=
  Finset.le_sup (f := pointSensitivity f) (Finset.mem_univ x)

theorem maxSensitivity_le_n {n : ℕ} (f : Cube n → Bool) : maxSensitivity f ≤ n := by
  refine Finset.sup_le fun x _ => ?_
  calc (sensitiveCoords f x).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
    _ = n := Fintype.card_fin n

/-- **Hao Huang's (2019) Sensitivity Theorem (`huang_sensitivity_ge_sqrt_degree`):**
For EVERY Boolean function `f : Cube n → Bool`,
`exactRealDeg f ≤ (maxSensitivity f) ^ 2` (equivalently `√(exactRealDeg f) ≤ maxSensitivity f`). -/
theorem huang_sensitivity_ge_sqrt_degree {n : ℕ} (f : Cube n → Bool) :
    exactRealDeg f ≤ (maxSensitivity f) ^ 2 ∧
      Real.sqrt (exactRealDeg f : ℝ) ≤ (maxSensitivity f : ℝ) := by
  set d := exactRealDeg f
  have hmain : d ≤ (maxSensitivity f) ^ 2 := by
    by_cases hd0 : d = 0
    · simp [hd0]
    · have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
      -- Step 1: Pick a top-degree Fourier monomial `S` of size `d` with `f̂(S) ≠ 0`
      let supp : Finset (Finset (Fin n)) :=
        Finset.univ.filter fun S => fourierCoeff (boolSign ∘ f) S ≠ 0
      have hsupp_ne : supp.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have : d = 0 := by simp [d, exactRealDeg, supp, hemp]
        exact hd0 this
      obtain ⟨S, hS_mem, hS_card⟩ := Finset.exists_mem_eq_sup supp hsupp_ne Finset.card
      have hS_ne : fourierCoeff (boolSign ∘ f) S ≠ 0 := (Finset.mem_filter.mp hS_mem).2
      have hScard : S.card = d := hS_card.symm
      -- Step 2: Restrict to a `d`-dimensional subcube indexed by `e : Fin d ≃ S`
      let e : Fin d ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hScard])).symm
      let embed : ({i : Fin n // i ∉ S} → Bool) → Cube d → Cube n := fun a u i =>
        if hi : i ∈ S then u (e.symm ⟨i, hi⟩) else a ⟨i, hi⟩
      let eqCube : (({i : Fin n // i ∉ S} → Bool) × Cube d) ≃ Cube n :=
        { toFun := fun p => embed p.1 p.2
          invFun := fun x => (fun i => x i.1, fun j => x (e j).1)
          left_inv := fun ⟨a, u⟩ => by
            ext i
            · simp [embed, i.2]
            · simp [embed, (e i).2]
          right_inv := fun x => by
            funext i
            by_cases hi : i ∈ S
            · simp [embed, hi]
            · simp [embed, hi] }
      have hsum_ne : ∑ x : Cube n, boolSign (f x) * walsh S x ≠ 0 := by
        unfold fourierCoeff at hS_ne
        exact fun h0 => hS_ne (by simp [Function.comp_apply, h0])
      rw [← Fintype.sum_equiv eqCube (fun p => boolSign (f (eqCube p)) * walsh S (eqCube p))
        (fun x => boolSign (f x) * walsh S x) (fun _ => rfl), Fintype.sum_prod_type] at hsum_ne
      have hex_a : ∃ a : {i : Fin n // i ∉ S} → Bool,
          ∑ u : Cube d, boolSign (f (embed a u)) * walsh S (embed a u) ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hsum_ne (Finset.sum_eq_zero fun a _ => hall a)
      obtain ⟨a, ha_ne⟩ := hex_a
      -- Step 3: On the subcube `g u := f (embed a u)`, relate `walsh S` to `paritySign`
      let g : Cube d → Bool := fun u => f (embed a u)
      have hwalsh_eq : ∀ u : Cube d,
          walsh S (embed a u) = (-1 : ℝ) ^ d * paritySign u := by
        intro u
        have h1 : walsh S (embed a u) = ∏ j : Fin d, cubeCoord u j := by
          unfold walsh
          rw [← Finset.prod_coe_sort S]
          refine (Fintype.prod_equiv e (fun j => cubeCoord u j)
            (fun s : S => cubeCoord (embed a u) s.1) fun j => ?_).symm
          have hmem : (e j).1 ∈ S := (e j).2
          have hval : embed a u (e j).1 = u j := by
            simp only [embed, hmem, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
          simp [cubeCoord, hval]
        rw [h1]
        have hcoord : ∀ j : Fin d, cubeCoord u j = -((-1 : ℝ) ^ (if u j = true then 1 else 0)) := by
          intro j; cases huj : u j <;> simp [cubeCoord, huj]
        simp_rw [hcoord, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
        congr 1
        rw [Finset.prod_pow_eq_pow_sum]
        unfold paritySign hammingWeight
        congr 1
        rw [Finset.card_filter]
      have hpar_sum_ne : ∑ u : Cube d, boolSign (g u) * paritySign u ≠ 0 := by
        intro h0
        apply ha_ne
        calc ∑ u : Cube d, boolSign (f (embed a u)) * walsh S (embed a u)
            = (-1 : ℝ) ^ d * ∑ u : Cube d, boolSign (g u) * paritySign u := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun u _ => by rw [hwalsh_eq u]; ring
          _ = 0 := by rw [h0, mul_zero]
      -- Step 4: Partition `{0, 1}^d` into `H_pos = {g = parity}` and `H_neg = {g ≠ parity}`
      let Hpos : Finset (Cube d) := Finset.univ.filter fun u => boolSign (g u) = paritySign u
      let Hneg : Finset (Cube d) := Finset.univ.filter fun u => boolSign (g u) ≠ paritySign u
      have hpart : Hpos.card + Hneg.card = 2 ^ d := by
        have hu : Hpos ∪ Hneg = Finset.univ := by
          ext u; simp [Hpos, Hneg, em]
        have hd : Disjoint Hpos Hneg := by
          rw [Finset.disjoint_left]
          intro u h1 h2
          exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
        rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, card_cube]
      have hdiff : ∑ u : Cube d, boolSign (g u) * paritySign u = (Hpos.card : ℝ) - (Hneg.card : ℝ) := by
        have hterm : ∀ u : Cube d,
            boolSign (g u) * paritySign u = if u ∈ Hpos then 1 else -1 := by
          intro u
          by_cases heq : boolSign (g u) = paritySign u
          · have hmem : u ∈ Hpos := Finset.mem_filter.mpr ⟨Finset.mem_univ u, heq⟩
            rw [ite_eq_left hmem, heq, paritySign_sq]
          · have hnot : u ∉ Hpos := fun h => heq (Finset.mem_filter.mp h).2
            rw [ite_eq_right hnot]
            rcases boolSign_cases (g u) with h1 | h1 <;> rcases paritySign_cases u with h2 | h2
            · exact absurd (h1.trans h2.symm) heq
            · rw [h1, h2]; norm_num
            · rw [h1, h2]; norm_num
            · exact absurd (h1.trans h2.symm) heq
        simp_rw [hterm]
        have hu : Hpos ∪ Hneg = Finset.univ := by ext u; simp [Hpos, Hneg, em]
        have hd : Disjoint Hpos Hneg := by
          rw [Finset.disjoint_left]
          intro u h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
        rw [← hu, Finset.sum_union hd]
        have s1 : ∑ u ∈ Hpos, (if u ∈ Hpos then (1 : ℝ) else -1) = (Hpos.card : ℝ) := by
          rw [Finset.sum_congr rfl fun u hu => ite_eq_left hu]; simp
        have s2 : ∑ u ∈ Hneg, (if u ∈ Hpos then (1 : ℝ) else -1) = -(Hneg.card : ℝ) := by
          rw [Finset.sum_congr rfl fun u hu => ite_eq_right (Finset.disjoint_right.mp hd hu)]; simp
        rw [s1, s2, sub_eq_add_neg]
      have hcard_ne : Hpos.card ≠ Hneg.card := by
        intro heq
        apply hpar_sum_ne
        rw [hdiff, heq, sub_self]
      have hpow : 2 ^ d = 2 ^ (d - 1) + 2 ^ (d - 1) := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ', two_mul]
      -- Step 5: Apply Huang's hypercube theorem to the larger half `H`
      have hsens_from_half : ∀ (H : Finset (Cube d)),
          2 ^ (d - 1) < H.card →
          (∀ u ∈ H, ∀ j : Fin d, flipBit j u ∈ H → g (flipBit j u) ≠ g u) →
          d ≤ (maxSensitivity f) ^ 2 := by
        intro H hHcard hHflip
        obtain ⟨u, huH, _, hdeg_sq⟩ := huang_hypercube_max_degree hd1 H hHcard
        have hdeg_le : inducedDeg H u ≤ pointSensitivity f (embed a u) := by
          unfold inducedDeg pointSensitivity
          refine Finset.card_le_card_of_injOn (fun j : Fin d => (e j).1) ?_ ?_
          · intro j hj
            rw [Finset.mem_coe] at hj ⊢
            have hflipH : flipBit j u ∈ H := by
              unfold inducedNeighbors at hj
              exact (Finset.mem_filter.mp hj).2
            have hg_ne : g (flipBit j u) ≠ g u := hHflip u huH j hflipH
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hflip_embed : flipBit (e j).1 (embed a u) = embed a (flipBit j u) := by
              funext i
              by_cases hi : i = (e j).1
              · subst hi
                rw [flipBit, flip_apply_same]
                simp [embed, (e j).2, flipBit, flip_apply_same]
              · rw [flipBit, flip_apply_ne _ _ _ hi]
                by_cases hiS : i ∈ S
                · have hne_sym : e.symm ⟨i, hiS⟩ ≠ j := fun h =>
                    hi (by have := congrArg (fun k => (e k).1) h; simpa using this)
                  simp [embed, hiS, flipBit, flip_apply_ne j u _ hne_sym]
                · simp [embed, hiS]
            rw [hflip_embed]
            exact hg_ne
          · intro j₁ _ j₂ _ h12
            exact e.injective (Subtype.ext h12)
        have hle_max : inducedDeg H u ≤ maxSensitivity f :=
          hdeg_le.trans (pointSensitivity_le_maxSensitivity f (embed a u))
        exact hdeg_sq.trans (Nat.pow_le_pow_left hle_max 2)
      rcases Nat.lt_or_gt_of_ne hcard_ne with hlt | hgt
      · refine hsens_from_half Hneg (by omega) fun u hu j hju => ?_
        have h1 : boolSign (g u) ≠ paritySign u := (Finset.mem_filter.mp hu).2
        have h2 : boolSign (g (flipBit j u)) ≠ paritySign (flipBit j u) := (Finset.mem_filter.mp hju).2
        have hb1 : boolSign (g u) = -paritySign u := by
          rcases boolSign_cases (g u) with hb | hb <;> rcases paritySign_cases u with hp | hp <;>
            simp [hb, hp] at h1 ⊢
        have hb2 : boolSign (g (flipBit j u)) = -paritySign (flipBit j u) := by
          rcases boolSign_cases (g (flipBit j u)) with hb | hb <;>
            rcases paritySign_cases (flipBit j u) with hp | hp <;> simp [hb, hp] at h2 ⊢
        rw [← boolSign_ne_iff, hb1, hb2, paritySign_flip]
        rcases paritySign_cases u with hp | hp <;> simp [hp] <;> norm_num
      · refine hsens_from_half Hpos (by omega) fun u hu j hju => ?_
        have h1 : boolSign (g u) = paritySign u := (Finset.mem_filter.mp hu).2
        have h2 : boolSign (g (flipBit j u)) = paritySign (flipBit j u) := (Finset.mem_filter.mp hju).2
        rw [← boolSign_ne_iff, h1, h2, paritySign_flip]
        rcases paritySign_cases u with hp | hp <;> simp [hp] <;> norm_num
  refine ⟨hmain, ?_⟩
  calc Real.sqrt (d : ℝ) ≤ Real.sqrt (((maxSensitivity f : ℝ)) ^ 2) :=
        Real.sqrt_le_sqrt (by exact_mod_cast hmain)
    _ = (maxSensitivity f : ℝ) := Real.sqrt_sq (Nat.cast_nonneg _)

/-! ## Section 3: Complete Boolean Complexity-Measure Web (`s`, `bs`, `C`, `D`, `deg`) -/

/-- Flip all coordinates in block `B : Finset (Fin n)` simultaneously. -/
def flipBlock {n : ℕ} (B : Finset (Fin n)) (x : Cube n) : Cube n :=
  fun i => if i ∈ B then !(x i) else x i

@[simp] theorem flipBlock_empty {n : ℕ} (x : Cube n) : flipBlock ∅ x = x := by
  funext i; simp [flipBlock]

theorem flipBlock_singleton {n : ℕ} (i : Fin n) (x : Cube n) : flipBlock {i} x = flipBit i x := by
  funext j
  by_cases h : j = i
  · subst h; simp [flipBlock, flipBit, PTFSensitivityFloor.flip]
  · simp [flipBlock, flipBit, PTFSensitivityFloor.flip, h]

theorem flipBit_flipBlock_mem {n : ℕ} {B : Finset (Fin n)} {i : Fin n} (hi : i ∈ B) (x : Cube n) :
    flipBit i (flipBlock B x) = flipBlock (B.erase i) x := by
  funext j
  by_cases hji : j = i
  · subst hji; simp [flipBit, PTFSensitivityFloor.flip, flipBlock, hi]
  · simp [flipBit, PTFSensitivityFloor.flip, flipBlock, hji]

/-- A nonempty block `B` is sensitive for `f` at `x` if flipping all bits in `B` changes `f x`. -/
def IsSensitiveBlock {n : ℕ} (f : Cube n → Bool) (x : Cube n) (B : Finset (Fin n)) : Prop :=
  B.Nonempty ∧ f (flipBlock B x) ≠ f x

/-- A pairwise-disjoint collection `ℱ` of sensitive blocks for `f` at `x`. -/
def IsDisjointSensitiveFamily {n : ℕ} (f : Cube n → Bool) (x : Cube n)
    (ℱ : Finset (Finset (Fin n))) : Prop :=
  (∀ B ∈ ℱ, IsSensitiveBlock f x B) ∧ (ℱ : Set (Finset (Fin n))).PairwiseDisjoint id

/-- Local block sensitivity `bs(f, x)` of `f` at `x`. -/
def blockSensitivityAt {n : ℕ} (f : Cube n → Bool) (x : Cube n) : ℕ := by
  classical
  exact (Finset.univ.filter fun ℱ : Finset (Finset (Fin n)) =>
    IsDisjointSensitiveFamily f x ℱ).sup Finset.card

/-- Block sensitivity `bs(f) = max_x bs(f, x)` of `f : Cube n → Bool`. -/
def blockSensitivity {n : ℕ} (f : Cube n → Bool) : ℕ :=
  Finset.univ.sup (blockSensitivityAt f)

theorem card_le_blockSensitivityAt {n : ℕ} {f : Cube n → Bool} {x : Cube n}
    {ℱ : Finset (Finset (Fin n))} (hℱ : IsDisjointSensitiveFamily f x ℱ) :
    ℱ.card ≤ blockSensitivityAt f x := by
  classical
  unfold blockSensitivityAt
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ ℱ, hℱ⟩)

theorem exists_max_disjointSensitiveFamily {n : ℕ} (f : Cube n → Bool) (x : Cube n) :
    ∃ ℱ : Finset (Finset (Fin n)),
      IsDisjointSensitiveFamily f x ℱ ∧ ℱ.card = blockSensitivityAt f x := by
  classical
  unfold blockSensitivityAt
  let U := Finset.univ.filter fun ℱ : Finset (Finset (Fin n)) => IsDisjointSensitiveFamily f x ℱ
  have hne : U.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · intro B hB; simp at hB
    · intro A hA; simp at hA
  obtain ⟨ℱ, hℱ, hcard⟩ := Finset.exists_mem_eq_sup U hne Finset.card
  exact ⟨ℱ, (Finset.mem_filter.mp hℱ).2, hcard.symm⟩

theorem blockSensitivityAt_le_blockSensitivity {n : ℕ} (f : Cube n → Bool) (x : Cube n) :
    blockSensitivityAt f x ≤ blockSensitivity f :=
  Finset.le_sup (f := blockSensitivityAt f) (Finset.mem_univ x)

theorem exists_point_eq_blockSensitivity {n : ℕ} (f : Cube n → Bool) :
    ∃ x : Cube n, blockSensitivityAt f x = blockSensitivity f := by
  have hne : (Finset.univ : Finset (Cube n)).Nonempty := ⟨fun _ => false, Finset.mem_univ _⟩
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Cube n)) hne (blockSensitivityAt f)
  exact ⟨x, hx.symm⟩

/-- `S` is a certificate for `f` at `x` if fixing the coordinates in `S` to `x` fixes `f`. -/
def IsCertificate {n : ℕ} (f : Cube n → Bool) (x : Cube n) (S : Finset (Fin n)) : Prop :=
  ∀ y : Cube n, (∀ i ∈ S, y i = x i) → f y = f x

theorem exists_certificate {n : ℕ} (f : Cube n → Bool) (x : Cube n) :
    ∃ k : ℕ, ∃ S : Finset (Fin n), S.card ≤ k ∧ IsCertificate f x S :=
  ⟨n, Finset.univ, by simp, fun y hy => by
    congr; funext i; exact hy i (Finset.mem_univ i)⟩

/-- Local certificate complexity `C(f, x)` of `f` at `x`. -/
def certComplexityAt {n : ℕ} (f : Cube n → Bool) (x : Cube n) : ℕ := by
  classical
  exact Nat.find (exists_certificate f x)

/-- Certificate complexity `C(f) = max_x C(f, x)` of `f : Cube n → Bool`. -/
def certComplexity {n : ℕ} (f : Cube n → Bool) : ℕ :=
  Finset.univ.sup (certComplexityAt f)

theorem certComplexityAt_le_of_isCertificate {n : ℕ} {f : Cube n → Bool} {x : Cube n}
    {S : Finset (Fin n)} (hS : IsCertificate f x S) :
    certComplexityAt f x ≤ S.card := by
  classical
  exact Nat.find_min' (exists_certificate f x) ⟨S, le_rfl, hS⟩

theorem exists_min_certificate {n : ℕ} (f : Cube n → Bool) (x : Cube n) :
    ∃ S : Finset (Fin n), S.card = certComplexityAt f x ∧ IsCertificate f x S := by
  classical
  obtain ⟨S, hle, hcert⟩ := Nat.find_spec (exists_certificate f x)
  exact ⟨S, le_antisymm hle (certComplexityAt_le_of_isCertificate hcert), hcert⟩

theorem certComplexityAt_le_certComplexity {n : ℕ} (f : Cube n → Bool) (x : Cube n) :
    certComplexityAt f x ≤ certComplexity f :=
  Finset.le_sup (f := certComplexityAt f) (Finset.mem_univ x)

theorem certComplexity_le_n {n : ℕ} (f : Cube n → Bool) : certComplexity f ≤ n := by
  refine Finset.sup_le fun x _ => ?_
  calc certComplexityAt f x ≤ (Finset.univ : Finset (Fin n)).card :=
        certComplexityAt_le_of_isCertificate fun y hy => by
          congr; funext i; exact hy i (Finset.mem_univ i)
    _ = n := Fintype.card_fin n

/-- Remap variables of a `DecTree m` along `σ : Fin m → Fin n`. -/
def decTreeMapVars {m n : ℕ} (σ : Fin m → Fin n) : DecTree m → DecTree n
  | .leaf b => .leaf b
  | .branch v lo hi => .branch (σ v) (decTreeMapVars σ lo) (decTreeMapVars σ hi)

theorem decTreeMapVars_depth {m n : ℕ} (σ : Fin m → Fin n) (t : DecTree m) :
    (decTreeMapVars σ t).depth = t.depth := by
  induction t with
  | leaf _ => rfl
  | branch _ _ _ ihl ihr => simp [decTreeMapVars, DecTree.depth, ihl, ihr]

theorem decTreeMapVars_eval {m n : ℕ} (σ : Fin m → Fin n) (t : DecTree m) (x : Cube n) :
    (decTreeMapVars σ t).eval x = t.eval (x ∘ σ) := by
  induction t with
  | leaf _ => rfl
  | branch v lo hi ihl ihr =>
      simp only [decTreeMapVars, DecTree.eval, Function.comp_apply]
      split_ifs <;> [exact ihr; exact ihl]

/-- Every Boolean function `f : Cube n → Bool` is computed by a `DecTree n` of depth `≤ n`. -/
theorem exists_decTree_computing {n : ℕ} (f : Cube n → Bool) :
    ∃ d : ℕ, ∃ t : DecTree n, t.depth ≤ d ∧ ∀ x : Cube n, t.eval x = f x := by
  suffices h : ∀ (n : ℕ) (f : Cube n → Bool),
      ∃ t : DecTree n, t.depth ≤ n ∧ ∀ x : Cube n, t.eval x = f x by
    obtain ⟨t, hd, hev⟩ := h n f
    exact ⟨n, t, hd, hev⟩
  intro n
  induction n with
  | zero =>
      intro f
      refine ⟨.leaf (f Fin.elim0), by simp [DecTree.depth], fun x => ?_⟩
      simp only [DecTree.eval]
      congr 1; funext i; exact Fin.elim0 i
  | succ n ih =>
      intro f
      obtain ⟨tlo, hdlo, hevlo⟩ := ih (fun u => f (Fin.cons false u))
      obtain ⟨thi, hdhi, hevhi⟩ := ih (fun u => f (Fin.cons true u))
      refine ⟨.branch 0 (decTreeMapVars Fin.succ tlo) (decTreeMapVars Fin.succ thi), ?_, fun x => ?_⟩
      · simp only [DecTree.depth, decTreeMapVars_depth]
        omega
      · simp only [DecTree.eval, decTreeMapVars_eval]
        cases hx0 : x 0
        · simp only [Bool.false_eq_true, ↓reduceIte, hevlo]
          congr 1
          conv_rhs => rw [← Fin.cons_self_tail x, hx0]
          rfl
        · simp only [↓reduceIte, hevhi]
          congr 1
          conv_rhs => rw [← Fin.cons_self_tail x, hx0]
          rfl

/-- Deterministic decision-tree depth `D(f)` of `f : Cube n → Bool` over `AC0Floor.DecTree n`. -/
def dtDepth {n : ℕ} (f : Cube n → Bool) : ℕ := by
  classical
  exact Nat.find (exists_decTree_computing f)

theorem dtDepth_le_of_decTree {n : ℕ} {f : Cube n → Bool} (t : DecTree n)
    (ht : ∀ x : Cube n, t.eval x = f x) :
    dtDepth f ≤ t.depth := by
  classical
  exact Nat.find_min' (exists_decTree_computing f) ⟨t, le_rfl, ht⟩

theorem exists_opt_decTree {n : ℕ} (f : Cube n → Bool) :
    ∃ t : DecTree n, t.depth = dtDepth f ∧ ∀ x : Cube n, t.eval x = f x := by
  classical
  obtain ⟨t, hle, hev⟩ := Nat.find_spec (exists_decTree_computing f)
  exact ⟨t, le_antisymm hle (dtDepth_le_of_decTree t hev), hev⟩

theorem dtDepth_le_n {n : ℕ} (f : Cube n → Bool) : dtDepth f ≤ n := by
  have h : ∀ (n : ℕ) (f : Cube n → Bool), dtDepth f ≤ n := by
    intro n
    induction n with
    | zero =>
        intro f
        exact dtDepth_le_of_decTree (.leaf (f Fin.elim0)) fun x => by
          simp only [DecTree.eval]; congr 1; funext i; exact Fin.elim0 i
    | succ n ih =>
        intro f
        obtain ⟨tlo, hdlo, hevlo⟩ := exists_opt_decTree (fun u => f (Fin.cons false u))
        obtain ⟨thi, hdhi, hevhi⟩ := exists_opt_decTree (fun u => f (Fin.cons true u))
        have h1 : tlo.depth ≤ n := hdlo ▸ ih _
        have h2 : thi.depth ≤ n := hdhi ▸ ih _
        refine (dtDepth_le_of_decTree (.branch 0 (decTreeMapVars Fin.succ tlo) (decTreeMapVars Fin.succ thi))
          fun x => ?_).trans ?_
        · simp only [DecTree.eval, decTreeMapVars_eval]
          cases hx0 : x 0
          · simp only [Bool.false_eq_true, ↓reduceIte, hevlo]
            congr 1
            conv_rhs => rw [← Fin.cons_self_tail x, hx0]
            rfl
          · simp only [↓reduceIte, hevhi]
            congr 1
            conv_rhs => rw [← Fin.cons_self_tail x, hx0]
            rfl
        · simp only [DecTree.depth, decTreeMapVars_depth]; omega
  exact h n f

/-- **`s(f) ≤ bs(f)` (`maxSensitivity_le_blockSensitivity`):**
Singleton sensitive coordinates form a pairwise-disjoint sensitive block family. -/
theorem maxSensitivity_le_blockSensitivity {n : ℕ} (f : Cube n → Bool) :
    maxSensitivity f ≤ blockSensitivity f := by
  refine Finset.sup_le fun x _ => ?_
  let ℱ : Finset (Finset (Fin n)) := (sensitiveCoords f x).image (fun i => ({i} : Finset (Fin n)))
  have hℱ : IsDisjointSensitiveFamily f x ℱ := by
    refine ⟨?_, ?_⟩
    · intro B hB
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hB
      exact ⟨Finset.singleton_nonempty i, by
        rw [flipBlock_singleton]; exact (Finset.mem_filter.mp hi).2⟩
    · intro A hA B hB hAB
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB
      have hij : i ≠ j := fun h => hAB (by rw [h])
      change Disjoint ({i} : Finset (Fin n)) {j}
      exact Finset.disjoint_singleton.mpr hij
  have hcard : ℱ.card = pointSensitivity f x := by
    unfold ℱ pointSensitivity
    exact Finset.card_image_of_injective _ (fun i j h => Finset.singleton_injective h)
  calc pointSensitivity f x = ℱ.card := hcard.symm
    _ ≤ blockSensitivityAt f x := card_le_blockSensitivityAt hℱ
    _ ≤ blockSensitivity f := blockSensitivityAt_le_blockSensitivity f x

/-- **`bs(f) ≤ C(f)` (`blockSensitivity_le_certComplexity`):**
Every certificate at `x` must hit every sensitive block at `x`. -/
theorem blockSensitivity_le_certComplexity {n : ℕ} (f : Cube n → Bool) :
    blockSensitivity f ≤ certComplexity f := by
  refine Finset.sup_le fun x _ => ?_
  obtain ⟨ℱ, hℱ, hℱcard⟩ := exists_max_disjointSensitiveFamily f x
  obtain ⟨S, hScard, hScert⟩ := exists_min_certificate f x
  have hhit : ∀ B ∈ ℱ, (B ∩ S).Nonempty := by
    intro B hB
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hdisj : Disjoint B S := Finset.disjoint_iff_inter_eq_empty.mpr hemp
    have hagree : ∀ i ∈ S, flipBlock B x i = x i := fun i hi => by
      simp [flipBlock, Finset.disjoint_right.mp hdisj hi]
    exact (hℱ.1 B hB).2 (hScert (flipBlock B x) hagree)
  classical
  have hle : ℱ.card ≤ S.card := by
    have hinj : Function.Injective (fun B : ℱ => (hhit B.1 B.2).choose) := by
      intro A B hAB
      dsimp only at hAB
      have hAmem := (hhit A.1 A.2).choose_spec
      have hBmem := (hhit B.1 B.2).choose_spec
      rw [Finset.mem_inter] at hAmem hBmem
      by_contra hne
      have hdisj := hℱ.2 A.2 B.2 (fun h => hne (Subtype.ext h))
      have h1 : (hhit A.1 A.2).choose ∈ A.1 := hAmem.1
      have h2 : (hhit A.1 A.2).choose ∈ B.1 := by rw [hAB]; exact hBmem.1
      exact Finset.disjoint_left.mp hdisj h1 h2
    have hmaps : ∀ B : ℱ, (hhit B.1 B.2).choose ∈ S :=
      fun B => (Finset.mem_inter.mp (hhit B.1 B.2).choose_spec).2
    let φ : ℱ → S := fun B => ⟨(hhit B.1 B.2).choose, hmaps B⟩
    have hφ : Function.Injective φ := fun A B h => hinj (congrArg Subtype.val h)
    simpa using Fintype.card_le_of_injective φ hφ
  calc blockSensitivityAt f x = ℱ.card := hℱcard.symm
    _ ≤ S.card := hle
    _ = certComplexityAt f x := hScard
    _ ≤ certComplexity f := certComplexityAt_le_certComplexity f x

/-- Set of variables queried by a `DecTree n` along the root-to-leaf path for input `x`. -/
def decTreeQueriedVars {n : ℕ} : DecTree n → Cube n → Finset (Fin n)
  | .leaf _, _ => ∅
  | .branch v lo hi, x => insert v (if x v then decTreeQueriedVars hi x else decTreeQueriedVars lo x)

theorem decTreeQueriedVars_card_le_depth {n : ℕ} (t : DecTree n) (x : Cube n) :
    (decTreeQueriedVars t x).card ≤ t.depth := by
  induction t with
  | leaf _ => simp [decTreeQueriedVars, DecTree.depth]
  | branch v lo hi ihl ihr =>
      simp only [decTreeQueriedVars, DecTree.depth]
      calc (insert v (if x v then decTreeQueriedVars hi x else decTreeQueriedVars lo x)).card
          ≤ (if x v then decTreeQueriedVars hi x else decTreeQueriedVars lo x).card + 1 :=
              Finset.card_insert_le _ _
        _ ≤ max lo.depth hi.depth + 1 := by
              split_ifs
              · exact Nat.add_le_add_right (ihr.trans (le_max_right _ _)) 1
              · exact Nat.add_le_add_right (ihl.trans (le_max_left _ _)) 1

theorem decTree_eval_eq_of_agree_queriedVars {n : ℕ} (t : DecTree n) (x y : Cube n)
    (h : ∀ i ∈ decTreeQueriedVars t x, y i = x i) :
    t.eval y = t.eval x := by
  induction t with
  | leaf _ => rfl
  | branch v lo hi ihl ihr =>
      have hv : y v = x v := h v (by simp [decTreeQueriedVars])
      simp only [DecTree.eval, hv]
      split_ifs with hxv
      · exact ihr fun i hi => h i (by simp [decTreeQueriedVars, hxv, hi])
      · exact ihl fun i hi => h i (by simp [decTreeQueriedVars, hxv, hi])

/-- **`C(f) ≤ D(f)` (`certComplexity_le_dtDepth`):**
Every root-to-leaf path of an optimal decision tree certifies `f` at `x`. -/
theorem certComplexity_le_dtDepth {n : ℕ} (f : Cube n → Bool) :
    certComplexity f ≤ dtDepth f := by
  obtain ⟨t, ht_depth, ht_eval⟩ := exists_opt_decTree f
  rw [← ht_depth]
  refine Finset.sup_le fun x _ => ?_
  have hcert : IsCertificate f x (decTreeQueriedVars t x) := fun y hy => by
    rw [← ht_eval y, ← ht_eval x]
    exact decTree_eval_eq_of_agree_queriedVars t x y hy
  exact (certComplexityAt_le_of_isCertificate hcert).trans (decTreeQueriedVars_card_le_depth t x)

/-- Exact multilinear real polynomial representing a `DecTree n` on `{-1, 1}^n`. -/
def decTreeToRealPoly {n : ℕ} : DecTree n → MvPolynomial (Fin n) ℝ
  | .leaf b => MvPolynomial.C (boolSign b)
  | .branch v lo hi =>
      MvPolynomial.C (1 / 2 : ℝ) * (1 + MvPolynomial.X v) * decTreeToRealPoly hi +
      MvPolynomial.C (1 / 2 : ℝ) * (1 - MvPolynomial.X v) * decTreeToRealPoly lo

theorem decTreeToRealPoly_eval {n : ℕ} (t : DecTree n) (x : Cube n) :
    (decTreeToRealPoly t).eval (cubeCoord x) = boolSign (t.eval x) := by
  induction t with
  | leaf b => simp [decTreeToRealPoly, DecTree.eval]
  | branch v lo hi ihl ihr =>
      simp only [decTreeToRealPoly, DecTree.eval, map_add, map_mul, map_sub, map_one,
        MvPolynomial.eval_C, MvPolynomial.eval_X, ihl, ihr]
      cases hxv : x v <;> simp [cubeCoord, hxv] <;> ring

theorem decTreeToRealPoly_totalDegree_le {n : ℕ} (t : DecTree n) :
    (decTreeToRealPoly t).totalDegree ≤ t.depth := by
  induction t with
  | leaf b => simp [decTreeToRealPoly, DecTree.depth]
  | branch v lo hi ihl ihr =>
      simp only [decTreeToRealPoly, DecTree.depth]
      have hplus : (1 + (MvPolynomial.X v : MvPolynomial (Fin n) ℝ)).totalDegree ≤ 1 := by
        calc (1 + (MvPolynomial.X v : MvPolynomial (Fin n) ℝ)).totalDegree
            ≤ max (1 : MvPolynomial (Fin n) ℝ).totalDegree (MvPolynomial.X v : MvPolynomial (Fin n) ℝ).totalDegree :=
                MvPolynomial.totalDegree_add _ _
          _ ≤ 1 := by simp
      have hminus : (1 - (MvPolynomial.X v : MvPolynomial (Fin n) ℝ)).totalDegree ≤ 1 := by
        calc (1 - (MvPolynomial.X v : MvPolynomial (Fin n) ℝ)).totalDegree
            ≤ max (1 : MvPolynomial (Fin n) ℝ).totalDegree (MvPolynomial.X v : MvPolynomial (Fin n) ℝ).totalDegree :=
                MvPolynomial.totalDegree_sub _ _
          _ ≤ 1 := by simp
      have hhi : (MvPolynomial.C (1 / 2 : ℝ) * (1 + MvPolynomial.X v) * decTreeToRealPoly hi).totalDegree ≤
          hi.depth + 1 := by
        calc _ ≤ (MvPolynomial.C (1 / 2 : ℝ) * (1 + MvPolynomial.X v)).totalDegree + (decTreeToRealPoly hi).totalDegree :=
                MvPolynomial.totalDegree_mul _ _
          _ ≤ ((MvPolynomial.C (1 / 2 : ℝ)).totalDegree + (1 + MvPolynomial.X v).totalDegree) + hi.depth :=
                add_le_add (MvPolynomial.totalDegree_mul _ _) ihr
          _ ≤ hi.depth + 1 := by rw [MvPolynomial.totalDegree_C]; omega
      have hlo : (MvPolynomial.C (1 / 2 : ℝ) * ((1 : MvPolynomial (Fin n) ℝ) - MvPolynomial.X v) * decTreeToRealPoly lo).totalDegree ≤
          lo.depth + 1 := by
        calc _ ≤ (MvPolynomial.C (1 / 2 : ℝ) * ((1 : MvPolynomial (Fin n) ℝ) - MvPolynomial.X v)).totalDegree + (decTreeToRealPoly lo).totalDegree :=
                MvPolynomial.totalDegree_mul _ _
          _ ≤ ((MvPolynomial.C (1 / 2 : ℝ)).totalDegree + ((1 : MvPolynomial (Fin n) ℝ) - MvPolynomial.X v).totalDegree) + lo.depth :=
                add_le_add (MvPolynomial.totalDegree_mul _ _) ihl
          _ ≤ lo.depth + 1 := by rw [MvPolynomial.totalDegree_C]; omega
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · exact hhi.trans (by omega)
      · exact hlo.trans (by omega)

/-- **`deg(f) ≤ D(f)` (`exactRealDeg_le_dtDepth`):**
Every decision tree of depth `d` compiles to an exact real polynomial of degree `≤ d`. -/
theorem exactRealDeg_le_dtDepth {n : ℕ} (f : Cube n → Bool) :
    exactRealDeg f ≤ dtDepth f := by
  obtain ⟨t, ht_depth, ht_eval⟩ := exists_opt_decTree f
  calc exactRealDeg f ≤ (decTreeToRealPoly t).totalDegree :=
        exactRealDeg_le_of_poly_eval f (decTreeToRealPoly t) fun x => by
          rw [decTreeToRealPoly_eval, ht_eval]
    _ ≤ t.depth := decTreeToRealPoly_totalDegree_le t
    _ = dtDepth f := ht_depth

/-- **Nisan's (1991) Certificate Bound (`certComplexity_le_s_mul_bs`):**
`C(f) ≤ s(f) * bs(f)`. Every minimal sensitive block at `x` has size `≤ s(f)`, and the union
of any maximal pairwise-disjoint family of minimal sensitive blocks at `x` is a certificate. -/
theorem certComplexity_le_s_mul_bs {n : ℕ} (f : Cube n → Bool) :
    certComplexity f ≤ maxSensitivity f * blockSensitivity f := by
  classical
  refine Finset.sup_le fun x _ => ?_
  let IsMinBlock : Finset (Fin n) → Prop := fun B =>
    IsSensitiveBlock f x B ∧ ∀ B' ⊂ B, ¬ IsSensitiveBlock f x B'
  -- Step 1: Every minimal sensitive block has cardinality ≤ maxSensitivity f
  have hmin_card : ∀ B, IsMinBlock B → B.card ≤ maxSensitivity f := by
    intro B ⟨⟨_, hflip⟩, hmin⟩
    let y : Cube n := flipBlock B x
    have hsub : B ⊆ sensitiveCoords f y := by
      intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      rw [show flipBit i y = flipBlock (B.erase i) x from flipBit_flipBlock_mem hi x]
      by_cases hemp : (B.erase i).Nonempty
      · have hnot : ¬ IsSensitiveBlock f x (B.erase i) := hmin (B.erase i) (Finset.erase_ssubset hi)
        have heq : f (flipBlock (B.erase i) x) = f x := by
          by_contra hne
          exact hnot ⟨hemp, hne⟩
        rw [heq]
        exact hflip.symm
      · rw [Finset.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, flipBlock_empty]
        exact hflip.symm
    calc B.card ≤ (sensitiveCoords f y).card := Finset.card_le_card hsub
      _ ≤ maxSensitivity f := pointSensitivity_le_maxSensitivity f y
  -- Step 2: Pick a maximum-cardinality pairwise-disjoint family of minimal sensitive blocks
  let validFams : Finset (Finset (Finset (Fin n))) :=
    Finset.univ.filter fun ℱ =>
      (∀ B ∈ ℱ, IsMinBlock B) ∧ (ℱ : Set (Finset (Fin n))).PairwiseDisjoint id
  have hne_valid : validFams.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · intro B hB; simp at hB
    · intro A hA; simp at hA
  obtain ⟨ℱ, hℱ_mem, hℱ_max⟩ := Finset.exists_max_image validFams Finset.card hne_valid
  obtain ⟨hℱ_min, hℱ_disj⟩ := (Finset.mem_filter.mp hℱ_mem).2
  have hℱ_sens : IsDisjointSensitiveFamily f x ℱ :=
    ⟨fun B hB => (hℱ_min B hB).1, hℱ_disj⟩
  -- Step 3: `S := ℱ.biUnion id` is a certificate at `x`
  let S : Finset (Fin n) := ℱ.biUnion id
  have hS_cert : IsCertificate f x S := by
    intro y hy
    by_contra hne
    let D : Finset (Fin n) := Finset.univ.filter fun i => y i ≠ x i
    have hD_flip : flipBlock D x = y := by
      funext i
      by_cases h : y i = x i
      · simp [flipBlock, D, h]
      · have hiD : i ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
        simp only [flipBlock, hiD, ↓reduceIte]
        cases hyi : y i <;> cases hxi : x i <;> simp [hyi, hxi] at h ⊢
    have hD_ne : D.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, flipBlock_empty] at hD_flip
      exact hne (by rw [← hD_flip])
    have hD_disj : Disjoint D S := by
      rw [Finset.disjoint_left]
      intro i hiD hiS
      exact (Finset.mem_filter.mp hiD).2 (hy i hiS)
    -- Pick a minimum-cardinality sensitive block `B0 ⊆ D`
    let subSens : Finset (Finset (Fin n)) :=
      D.powerset.filter fun B => IsSensitiveBlock f x B
    have hsub_ne : subSens.Nonempty :=
      ⟨D, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self D, hD_ne, by rw [hD_flip]; exact hne⟩⟩
    obtain ⟨B0, hB0_mem, hB0_min⟩ := Finset.exists_min_image subSens Finset.card hsub_ne
    have hB0_sub : B0 ⊆ D := Finset.mem_powerset.mp (Finset.mem_filter.mp hB0_mem).1
    have hB0_sens : IsSensitiveBlock f x B0 := (Finset.mem_filter.mp hB0_mem).2
    have hB0_isMin : IsMinBlock B0 := by
      refine ⟨hB0_sens, fun B' hB' hB'_sens => ?_⟩
      have hB'_mem : B' ∈ subSens :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hB'.le.trans hB0_sub), hB'_sens⟩
      have hle := hB0_min B' hB'_mem
      have hlt := Finset.card_lt_card hB'
      omega
    have hB0_disj_all : ∀ B ∈ ℱ, Disjoint B0 B := by
      intro B hB
      have hB_sub_S : B ⊆ S := Finset.subset_biUnion_of_mem id hB
      exact (hD_disj.mono_left hB0_sub).mono_right hB_sub_S
    have hB0_not_mem : B0 ∉ ℱ := by
      intro hmem
      have hd := hB0_disj_all B0 hmem
      obtain ⟨i, hi⟩ := hB0_sens.1
      exact Finset.disjoint_left.mp hd hi hi
    let ℱ' : Finset (Finset (Fin n)) := insert B0 ℱ
    have hℱ'_mem : ℱ' ∈ validFams := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro B hB
        rcases Finset.mem_insert.mp hB with rfl | hB
        · exact hB0_isMin
        · exact hℱ_min B hB
      · intro A hA B hB hAB
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hA) with rfl | hA' <;>
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hB) with rfl | hB'
        · exact absurd rfl hAB
        · exact hB0_disj_all B hB'
        · exact (hB0_disj_all A hA').symm
        · exact hℱ_disj hA' hB' hAB
    have hle := hℱ_max ℱ' hℱ'_mem
    rw [Finset.card_insert_of_notMem hB0_not_mem] at hle
    omega
  -- Step 4: Bound `S.card ≤ maxSensitivity f * blockSensitivity f`
  calc certComplexityAt f x ≤ S.card := certComplexityAt_le_of_isCertificate hS_cert
    _ ≤ ∑ B ∈ ℱ, B.card := Finset.card_biUnion_le
    _ ≤ ∑ _B ∈ ℱ, maxSensitivity f := Finset.sum_le_sum fun B hB => hmin_card B (hℱ_min B hB)
    _ = ℱ.card * maxSensitivity f := by simp
    _ = maxSensitivity f * ℱ.card := Nat.mul_comm _ _
    _ ≤ maxSensitivity f * blockSensitivityAt f x :=
        Nat.mul_le_mul_left _ (card_le_blockSensitivityAt hℱ_sens)
    _ ≤ maxSensitivity f * blockSensitivity f :=
        Nat.mul_le_mul_left _ (blockSensitivityAt_le_blockSensitivity f x)

/-- Build a decision tree querying all coordinates in `L` and dispatching to `base` on the
resulting partial assignment recorded in `cur`. -/
def queryListTree {n : ℕ} : List (Fin n) → (Cube n → DecTree n) → Cube n → DecTree n
  | [], base, cur => base cur
  | v :: vs, base, cur =>
      .branch v
        (queryListTree vs base (Function.update cur v false))
        (queryListTree vs base (Function.update cur v true))

private theorem queryListTree_depth_le {n : ℕ} (L : List (Fin n)) (base : Cube n → DecTree n)
    (D : ℕ) (hD : ∀ α, (base α).depth ≤ D) (cur : Cube n) :
    (queryListTree L base cur).depth ≤ L.length + D := by
  induction L generalizing cur with
  | nil => simp [queryListTree, hD cur]
  | cons v vs ih =>
      simp only [queryListTree, DecTree.depth, List.length_cons]
      have h1 := ih (Function.update cur v false)
      have h2 := ih (Function.update cur v true)
      omega

private theorem queryListTree_eval {n : ℕ} (L : List (Fin n)) (hL : L.Nodup)
    (base : Cube n → DecTree n) (cur x : Cube n) :
    (queryListTree L base cur).eval x =
      (base (fun i => if i ∈ L then x i else cur i)).eval x := by
  induction L generalizing cur with
  | nil => simp [queryListTree]
  | cons v vs ih =>
      obtain ⟨hv_not, hvs_nodup⟩ := List.nodup_cons.mp hL
      simp only [queryListTree, DecTree.eval]
      cases hxv : x v
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ih hvs_nodup]
        congr 2; funext i
        by_cases hivs : i ∈ vs
        · simp [hivs]
        · by_cases hiv : i = v
          · subst hiv; simp [hivs, hxv]
          · simp [hivs, hiv]
      · simp only [↓reduceIte]
        rw [ih hvs_nodup]
        congr 2; funext i
        by_cases hivs : i ∈ vs
        · simp [hivs]
        · by_cases hiv : i = v
          · subst hiv; simp [hivs, hxv]
          · simp [hivs, hiv]

/-- One-sided block sensitivity `bs_b(f) = max_{x : f x = b} bs(f, x)`. -/
def bsVal {n : ℕ} (f : Cube n → Bool) (b : Bool) : ℕ :=
  (Finset.univ.filter fun x : Cube n => f x = b).sup (blockSensitivityAt f)

theorem bsVal_le_blockSensitivity {n : ℕ} (f : Cube n → Bool) (b : Bool) :
    bsVal f b ≤ blockSensitivity f :=
  Finset.sup_le fun x _ => blockSensitivityAt_le_blockSensitivity f x

/-- **Nisan–Beals–Buhrman Decision-Tree Bound (`dtDepth_le_C_mul_bsVal`):**
`D(f) ≤ C(f) * bs_1(f) ≤ C(f) * bs(f)`. Querying any `0`-certificate strictly decreases `bs_1(f)`
on every branch while never increasing `C(f)`. -/
theorem dtDepth_le_C_mul_bsVal {n : ℕ} (f : Cube n → Bool) :
    dtDepth f ≤ certComplexity f * bsVal f true := by
  suffices h : ∀ (k : ℕ) (f : Cube n → Bool), bsVal f true ≤ k →
      dtDepth f ≤ certComplexity f * k by
    exact h (bsVal f true) f le_rfl
  intro k
  induction k with
  | zero =>
      intro f hk
      by_cases hall_f : ∀ x : Cube n, f x = false
      · have hdt : dtDepth f ≤ 0 := dtDepth_le_of_decTree (.leaf false) fun x => (hall_f x).symm
        omega
      · push Not at hall_f
        obtain ⟨x1, hx1⟩ := hall_f
        have hx1t : f x1 = true := Bool.eq_true_of_not_eq_false hx1
        have hall_t : ∀ y : Cube n, f y = true := by
          intro y
          by_contra hyt
          have hyf : f y = false := Bool.eq_false_iff.mpr hyt
          let D : Finset (Fin n) := Finset.univ.filter fun i => y i ≠ x1 i
          have hD_flip : flipBlock D x1 = y := by
            funext i
            by_cases h : y i = x1 i
            · simp [flipBlock, D, h]
            · have hiD : i ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
              simp only [flipBlock, hiD, ↓reduceIte]
              cases hyi : y i <;> cases hxi : x1 i <;> simp [hyi, hxi] at h ⊢
          have hD_ne : D.Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            rw [hemp, flipBlock_empty] at hD_flip
            rw [hD_flip, hyf] at hx1t; exact Bool.noConfusion hx1t
          have h1le : 1 ≤ blockSensitivityAt f x1 := by
            have hfam : IsDisjointSensitiveFamily f x1 {D} := by
              refine ⟨fun B hB => ?_, by simp⟩
              rw [Finset.mem_singleton.mp hB]
              exact ⟨hD_ne, by rw [hD_flip, hyf, hx1t]; decide⟩
            simpa using card_le_blockSensitivityAt hfam
          have hle0 : blockSensitivityAt f x1 ≤ 0 :=
            (Finset.le_sup (f := blockSensitivityAt f)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ x1, hx1t⟩)).trans hk
          omega
        have hdt : dtDepth f ≤ 0 := dtDepth_le_of_decTree (.leaf true) fun x => (hall_t x).symm
        omega
  | succ k ih =>
      intro f hk
      by_cases hall_t : ∀ x : Cube n, f x = true
      · have hdt : dtDepth f ≤ 0 := dtDepth_le_of_decTree (.leaf true) fun x => (hall_t x).symm
        omega
      · push Not at hall_t
        obtain ⟨x0, hx0⟩ := hall_t
        have hx0f : f x0 = false := Bool.eq_false_iff.mpr hx0
        obtain ⟨S, hScard, hScert⟩ := exists_min_certificate f x0
        have hS_le_C : S.card ≤ certComplexity f :=
          hScard ▸ certComplexityAt_le_certComplexity f x0
        let res : Cube n → Cube n → Bool := fun α y => f (fun i => if i ∈ S then α i else y i)
        have hC_res : ∀ α : Cube n, certComplexity (res α) ≤ certComplexity f := by
          intro α
          refine Finset.sup_le fun y _ => ?_
          let y' : Cube n := fun i => if i ∈ S then α i else y i
          obtain ⟨T, hTcard, hTcert⟩ := exists_min_certificate f y'
          have hT_res : IsCertificate (res α) y T := fun z hz => by
            apply hTcert
            intro i hi
            by_cases hiS : i ∈ S
            · simp [y', hiS]
            · simp [y', hiS, hz i hi]
          calc certComplexityAt (res α) y ≤ T.card := certComplexityAt_le_of_isCertificate hT_res
            _ = certComplexityAt f y' := hTcard
            _ ≤ certComplexity f := certComplexityAt_le_certComplexity f y'
        have hbs_res : ∀ α : Cube n, bsVal (res α) true ≤ k := by
          intro α
          refine Finset.sup_le fun y hy => ?_
          have hyt : res α y = true := (Finset.mem_filter.mp hy).2
          let y' : Cube n := fun i => if i ∈ S then α i else y i
          have hy't : f y' = true := hyt
          obtain ⟨ℱ, hℱ, hℱcard⟩ := exists_max_disjointSensitiveFamily (res α) y
          let ℱ' : Finset (Finset (Fin n)) := ℱ.image (fun B => B \ S)
          have hB_sdiff_sens : ∀ B ∈ ℱ, IsSensitiveBlock f y' (B \ S) := by
            intro B hB
            have hflip_eq :
                (fun i => if i ∈ S then α i else flipBlock B y i) = flipBlock (B \ S) y' := by
              funext i
              by_cases hiS : i ∈ S
              · simp [y', flipBlock, hiS]
              · by_cases hiB : i ∈ B <;> simp [y', flipBlock, hiS, hiB]
            have hne : f (flipBlock (B \ S) y') ≠ f y' := by
              rw [← hflip_eq]
              exact (hℱ.1 B hB).2
            have hnonemp : (B \ S).Nonempty := by
              by_contra hemp
              rw [Finset.not_nonempty_iff_eq_empty] at hemp
              rw [hemp, flipBlock_empty] at hne
              exact hne rfl
            exact ⟨hnonemp, hne⟩
          have hinj_sdiff : Set.InjOn (fun B => B \ S) ℱ := by
            intro A hA B hB hEq
            dsimp only at hEq
            by_contra hne
            have hdisj := hℱ.2 hA hB hne
            obtain ⟨i, hi⟩ := (hB_sdiff_sens A hA).1
            have hiA : i ∈ A := (Finset.mem_sdiff.mp hi).1
            have hiB : i ∈ B := (Finset.mem_sdiff.mp (hEq ▸ hi)).1
            exact Finset.disjoint_left.mp hdisj hiA hiB
          have hℱ'_card : ℱ'.card = ℱ.card := Finset.card_image_of_injOn hinj_sdiff
          let Bextra : Finset (Fin n) := S.filter fun i => y' i ≠ x0 i
          have hBextra_agree : ∀ i ∈ S, flipBlock Bextra y' i = x0 i := by
            intro i hiS
            by_cases h : y' i = x0 i
            · simp [flipBlock, Bextra, hiS, h]
            · have hiB : i ∈ Bextra := Finset.mem_filter.mpr ⟨hiS, h⟩
              simp only [flipBlock, hiB, ↓reduceIte]
              cases hyi : y' i <;> cases hxi : x0 i <;> simp [hyi, hxi] at h ⊢
          have hBextra_ne_f : f (flipBlock Bextra y') ≠ f y' := by
            rw [hScert (flipBlock Bextra y') hBextra_agree, hx0f, hy't]
            decide
          have hBextra_nonemp : Bextra.Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            rw [hemp, flipBlock_empty] at hBextra_ne_f
            exact hBextra_ne_f rfl
          have hBextra_disj : ∀ B' ∈ ℱ', Disjoint Bextra B' := by
            intro B' hB'
            obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hB'
            rw [Finset.disjoint_left]
            intro i hi1 hi2
            exact (Finset.mem_sdiff.mp hi2).2 (Finset.mem_filter.mp hi1).1
          have hBextra_not_mem : Bextra ∉ ℱ' := by
            intro hmem
            obtain ⟨i, hi⟩ := hBextra_nonemp
            exact Finset.disjoint_left.mp (hBextra_disj Bextra hmem) hi hi
          have hfam : IsDisjointSensitiveFamily f y' (insert Bextra ℱ') := by
            refine ⟨?_, ?_⟩
            · intro B hB
              rcases Finset.mem_insert.mp hB with rfl | hB
              · exact ⟨hBextra_nonemp, hBextra_ne_f⟩
              · obtain ⟨B0, hB0, rfl⟩ := Finset.mem_image.mp hB
                exact hB_sdiff_sens B0 hB0
            · intro A hA B hB hAB
              rcases Finset.mem_insert.mp (Finset.mem_coe.mp hA) with rfl | hA' <;>
              rcases Finset.mem_insert.mp (Finset.mem_coe.mp hB) with rfl | hB'
              · exact absurd rfl hAB
              · exact hBextra_disj B hB'
              · exact (hBextra_disj A hA').symm
              · obtain ⟨A0, hA0, rfl⟩ := Finset.mem_image.mp hA'
                obtain ⟨B0, hB0, rfl⟩ := Finset.mem_image.mp hB'
                have hne0 : A0 ≠ B0 := fun h => hAB (by rw [h])
                exact (hℱ.2 hA0 hB0 hne0).mono Finset.sdiff_subset Finset.sdiff_subset
          have hcard_ins : ℱ.card + 1 ≤ blockSensitivityAt f y' := by
            have := card_le_blockSensitivityAt hfam
            rwa [Finset.card_insert_of_notMem hBextra_not_mem, hℱ'_card] at this
          have hle_succ : blockSensitivityAt f y' ≤ k + 1 :=
            (Finset.le_sup (f := blockSensitivityAt f)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ y', hy't⟩)).trans hk
          omega
        let subTree : Cube n → DecTree n := fun α => (exists_opt_decTree (res α)).choose
        have hsub_depth : ∀ α, (subTree α).depth ≤ certComplexity f * k := fun α => by
          have hspec := (exists_opt_decTree (res α)).choose_spec.1
          calc (subTree α).depth = dtDepth (res α) := hspec
            _ ≤ certComplexity (res α) * k := ih (res α) (hbs_res α)
            _ ≤ certComplexity f * k := Nat.mul_le_mul_right k (hC_res α)
        have hsub_eval : ∀ α y, (subTree α).eval y = res α y :=
          fun α => (exists_opt_decTree (res α)).choose_spec.2
        let T : DecTree n := queryListTree S.toList subTree (fun _ => false)
        have hT_eval : ∀ x : Cube n, T.eval x = f x := fun x => by
          dsimp only [T]
          rw [queryListTree_eval S.toList (Finset.nodup_toList S), hsub_eval]
          dsimp only [res]
          congr 1; funext i
          by_cases hi : i ∈ S <;> simp [hi]
        have hT_depth : T.depth ≤ S.card + certComplexity f * k := by
          have := queryListTree_depth_le S.toList subTree (certComplexity f * k) hsub_depth (fun _ => false)
          rwa [Finset.length_toList] at this
        calc dtDepth f ≤ T.depth := dtDepth_le_of_decTree T hT_eval
          _ ≤ S.card + certComplexity f * k := hT_depth
          _ ≤ certComplexity f + certComplexity f * k := Nat.add_le_add_right hS_le_C _
          _ = certComplexity f * (k + 1) := by ring

theorem dtDepth_le_C_mul_bs {n : ℕ} (f : Cube n → Bool) :
    dtDepth f ≤ certComplexity f * blockSensitivity f :=
  (dtDepth_le_C_mul_bsVal f).trans (Nat.mul_le_mul_left _ (bsVal_le_blockSensitivity f true))

/-- **`D(f) ≤ bs(f)^3`** (combining `s ≤ bs`, `C ≤ s * bs`, and `D ≤ C * bs`). -/
theorem dtDepth_le_bs_cube {n : ℕ} (f : Cube n → Bool) :
    dtDepth f ≤ (blockSensitivity f) ^ 3 := by
  have hs : maxSensitivity f ≤ blockSensitivity f := maxSensitivity_le_blockSensitivity f
  have hC : certComplexity f ≤ blockSensitivity f * blockSensitivity f :=
    (certComplexity_le_s_mul_bs f).trans (Nat.mul_le_mul_right _ hs)
  calc dtDepth f ≤ certComplexity f * blockSensitivity f := dtDepth_le_C_mul_bs f
    _ ≤ (blockSensitivity f * blockSensitivity f) * blockSensitivity f :=
        Nat.mul_le_mul_right _ hC
    _ = (blockSensitivity f) ^ 3 := by ring

/-! ## Section 4: Bernstein, Markov Brothers, Ehlich–Zeller, Nisan–Szegedy (`bs ≤ 2 deg²`), and the Sensitivity Theorem -/

/-! ### 4A. Bernstein's Inequality via Finite Complex Geometric-Series Riesz Interpolation -/

private def rieszAngle (d k : ℕ) : ℝ :=
  ((2 * (k : ℝ) + 1) * Real.pi) / (2 * (d : ℝ))

private def rieszZeta (d k : ℕ) : ℂ :=
  Complex.exp (Complex.I * (rieszAngle d k : ℂ))

private def rieszWeight (d k : ℕ) : ℝ :=
  1 / (2 * (Real.sin (((2 * (k : ℝ) + 1) * Real.pi) / (4 * (d : ℝ)))) ^ 2)

private theorem rieszWeight_pos {d k : ℕ} (hd : 1 ≤ d) (hk : k < 2 * d) :
    0 < rieszWeight d k := by
  unfold rieszWeight
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpos : 0 < ((2 * (k : ℝ) + 1) * Real.pi) / (4 * (d : ℝ)) := by positivity
  have hlt : ((2 * (k : ℝ) + 1) * Real.pi) / (4 * (d : ℝ)) < Real.pi := by
    rw [div_lt_iff₀ (by positivity)]
    have hk_le : (2 * (k : ℝ) + 1) < 4 * (d : ℝ) := by
      have : 2 * k + 1 < 4 * d := by omega
      exact_mod_cast this
    nlinarith [Real.pi_pos]
  have hsin : 0 < Real.sin (((2 * (k : ℝ) + 1) * Real.pi) / (4 * (d : ℝ))) :=
    Real.sin_pos_of_pos_of_lt_pi hpos hlt
  positivity

private theorem rieszZeta_zpow (d k : ℕ) (N : ℤ) :
    (rieszZeta d k) ^ N =
      Complex.exp (Complex.I * ((N : ℂ) * Real.pi / (2 * (d : ℂ)))) *
      (Complex.exp (Complex.I * ((N : ℂ) * Real.pi / (d : ℂ)))) ^ k := by
  unfold rieszZeta rieszAngle
  rw [← Complex.exp_int_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem sum_rieszZeta_zpow {d : ℕ} (hd : 1 ≤ d) (N : ℤ) :
    ∑ k ∈ Finset.range (2 * d), (rieszZeta d k) ^ N =
      if (2 * (d : ℤ)) ∣ N then (2 * (d : ℂ)) * (-1 : ℂ) ^ (N / (2 * (d : ℤ))) else 0 := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2d_ne : (2 * (d : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hd_ne
  simp_rw [rieszZeta_zpow d _ N, ← Finset.mul_sum]
  set r : ℂ := Complex.exp (Complex.I * ((N : ℂ) * Real.pi / (d : ℂ)))
  by_cases hdvd : (2 * (d : ℤ)) ∣ N
  · rw [ite_eq_left hdvd]
    rcases hdvd with ⟨q, hq⟩
    have hq_div : N / (2 * (d : ℤ)) = q := by
      rw [hq]; exact Int.mul_ediv_cancel_left q (by omega)
    have hqC : (N : ℂ) = 2 * (d : ℂ) * (q : ℂ) := by exact_mod_cast hq
    have hr1 : r = 1 := by
      dsimp only [r]
      have harg : Complex.I * ((N : ℂ) * Real.pi / (d : ℂ)) = (q : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [hqC]; field_simp [hd_ne]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hpre : Complex.exp (Complex.I * ((N : ℂ) * Real.pi / (2 * (d : ℂ)))) = (-1 : ℂ) ^ q := by
      have harg : Complex.I * ((N : ℂ) * Real.pi / (2 * (d : ℂ))) = (q : ℂ) * (Real.pi * Complex.I) := by
        rw [hqC]; field_simp [h2d_ne]
      rw [harg, Complex.exp_int_mul, Complex.exp_pi_mul_I]
    rw [hr1, hpre, hq_div]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul,
      Nat.cast_ofNat]
    ring
  · rw [ite_eq_right hdvd]
    have hr_ne : r ≠ 1 := by
      intro hr1
      rw [Complex.exp_eq_one_iff] at hr1
      rcases hr1 with ⟨q, hq⟩
      have hpiI : (Real.pi : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)) Complex.I_ne_zero
      have hNC : (N : ℂ) = ((2 * (d : ℤ) * q : ℤ) : ℂ) := by
        have h1 : ((N : ℂ) / (d : ℂ) - 2 * (q : ℂ)) * ((Real.pi : ℂ) * Complex.I) = 0 := by
          linear_combination hq
        have h2 : (N : ℂ) / (d : ℂ) = 2 * (q : ℂ) := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hpiI)
        push_cast
        have h3 := congrArg (· * (d : ℂ)) h2
        rw [div_mul_cancel₀ _ hd_ne] at h3
        linear_combination h3
      have hN : N = 2 * (d : ℤ) * q := Int.cast_injective hNC
      exact hdvd ⟨q, hN⟩
    have hr_pow : r ^ (2 * d) = 1 := by
      dsimp only [r]
      rw [← Complex.exp_nat_mul]
      have harg : ((2 * d : ℕ) : ℂ) * (Complex.I * ((N : ℂ) * Real.pi / (d : ℂ))) =
          (N : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hd_ne]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [geom_sum_eq hr_ne, hr_pow, sub_self, zero_div, mul_zero]

private theorem rieszZeta_pow_d {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    (rieszZeta d k) ^ d = Complex.I * (-1 : ℂ) ^ k := by
  unfold rieszZeta rieszAngle
  rw [← Complex.exp_nat_mul]
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : (d : ℂ) * (Complex.I * (((2 * (k : ℝ) + 1) * Real.pi / (2 * (d : ℝ)) : ℝ) : ℂ)) =
      (Real.pi / 2) * Complex.I + (k : ℂ) * (Real.pi * Complex.I) := by
    push_cast; field_simp [hd_ne]; ring
  rw [harg, Complex.exp_add, Complex.exp_pi_div_two_mul_I, Complex.exp_nat_mul, Complex.exp_pi_mul_I]

private theorem rieszWeight_eq_geom_prod {d k : ℕ} (hd : 1 ≤ d) (hk : k < 2 * d) :
    ((rieszWeight d k : ℝ) : ℂ) =
      (∑ j₁ ∈ Finset.range d, (rieszZeta d k) ^ j₁) *
      (∑ j₂ ∈ Finset.range d, (rieszZeta d k) ^ (-(j₂ : ℤ))) := by
  set z : ℂ := rieszZeta d k
  have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
  have hz_inv : z⁻¹ = Complex.exp (-(Complex.I * (rieszAngle d k : ℂ))) :=
    (Complex.exp_neg _).symm
  have hcos : z + z⁻¹ = (2 * Real.cos (rieszAngle d k) : ℝ) := by
    rw [hz_inv, show z = Complex.exp ((rieszAngle d k : ℂ) * Complex.I) by simp [z, rieszZeta, mul_comm]]
    rw [show -(Complex.I * (rieszAngle d k : ℂ)) = -(rieszAngle d k : ℂ) * Complex.I by ring]
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
    ring
  have hhalf : 2 - (2 * Real.cos (rieszAngle d k)) =
      4 * (Real.sin (((2 * (k : ℝ) + 1) * Real.pi) / (4 * (d : ℝ)))) ^ 2 := by
    set α : ℝ := ((2 * (k : ℝ) + 1) * Real.pi) / (4 * (d : ℝ))
    have h2 : rieszAngle d k = 2 * α := by unfold rieszAngle; dsimp only [α]; ring
    rw [h2, Real.cos_two_mul', Real.cos_sq']
    ring
  have hfactor : (1 - z) * (1 - z⁻¹) =
      ((4 * (Real.sin (((2 * (k : ℝ) + 1) * Real.pi) / (4 * (d : ℝ)))) ^ 2 : ℝ) : ℂ) := by
    have h1 : (1 - z) * (1 - z⁻¹) = 2 - (z + z⁻¹) := by
      calc (1 - z) * (1 - z⁻¹) = 1 - z - z⁻¹ + z * z⁻¹ := by ring
        _ = 1 - z - z⁻¹ + 1 := by rw [mul_inv_cancel₀ hz_ne]
        _ = 2 - (z + z⁻¹) := by ring
    rw [h1, hcos, ← hhalf]
    push_cast; ring
  have hsin_ne : (4 * (Real.sin (((2 * (k : ℝ) + 1) * Real.pi) / (4 * (d : ℝ)))) ^ 2 : ℝ) ≠ 0 := by
    have hw := rieszWeight_pos hd hk
    unfold rieszWeight at hw
    intro h0
    have hs0 : (Real.sin (((2 * (k : ℝ) + 1) * Real.pi) / (4 * (d : ℝ)))) ^ 2 = 0 := by linarith
    rw [hs0] at hw; simp at hw
  have hfac_ne : (1 - z) * (1 - z⁻¹) ≠ 0 := by
    rw [hfactor]; exact Complex.ofReal_ne_zero.mpr hsin_ne
  have hzd : z ^ d = Complex.I * (-1 : ℂ) ^ k := rieszZeta_pow_d hd k
  have hzd_inv : (z⁻¹) ^ d = -(Complex.I * (-1 : ℂ) ^ k) := by
    rw [inv_pow, hzd]
    have hI : (Complex.I * (-1 : ℂ) ^ k) * (-(Complex.I * (-1 : ℂ) ^ k)) = 1 := by
      have hsq : ((-1 : ℂ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
      calc (Complex.I * (-1 : ℂ) ^ k) * (-(Complex.I * (-1 : ℂ) ^ k))
          = -(Complex.I ^ 2) * ((-1 : ℂ) ^ k) ^ 2 := by ring
        _ = 1 := by rw [Complex.I_sq, hsq]; ring
    exact inv_eq_of_mul_eq_one_right hI
  have hgeom1 : (1 - z) * (∑ j₁ ∈ Finset.range d, z ^ j₁) = 1 - z ^ d := by
    have := mul_geom_sum z d
    linear_combination -this
  have hgeom2 : (1 - z⁻¹) * (∑ j₂ ∈ Finset.range d, z ^ (-(j₂ : ℤ))) = 1 - (z⁻¹) ^ d := by
    have hpow_eq : ∀ j₂ : ℕ, z ^ (-(j₂ : ℤ)) = (z⁻¹) ^ j₂ := fun j₂ => by
      rw [zpow_neg, zpow_natCast, inv_pow]
    simp_rw [hpow_eq]
    have := mul_geom_sum z⁻¹ d
    linear_combination -this
  have hprod_mul : ((1 - z) * (1 - z⁻¹)) *
      ((∑ j₁ ∈ Finset.range d, z ^ j₁) * (∑ j₂ ∈ Finset.range d, z ^ (-(j₂ : ℤ)))) = 2 := by
    calc ((1 - z) * (1 - z⁻¹)) *
          ((∑ j₁ ∈ Finset.range d, z ^ j₁) * (∑ j₂ ∈ Finset.range d, z ^ (-(j₂ : ℤ))))
        = ((1 - z) * (∑ j₁ ∈ Finset.range d, z ^ j₁)) *
          ((1 - z⁻¹) * (∑ j₂ ∈ Finset.range d, z ^ (-(j₂ : ℤ)))) := by ring
      _ = (1 - z ^ d) * (1 - (z⁻¹) ^ d) := by rw [hgeom1, hgeom2]
      _ = 1 - (z ^ d + (z⁻¹) ^ d) + (z ^ d) * ((z⁻¹) ^ d) := by ring
      _ = 2 := by
          rw [hzd, hzd_inv, add_neg_cancel, sub_zero]
          have hsq : ((-1 : ℂ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
          calc 1 + (Complex.I * (-1 : ℂ) ^ k) * -(Complex.I * (-1 : ℂ) ^ k)
              = 1 - (Complex.I ^ 2) * ((-1 : ℂ) ^ k) ^ 2 := by ring
            _ = 2 := by rw [Complex.I_sq, hsq]; norm_num
  have hwl : ((1 - z) * (1 - z⁻¹)) * ((rieszWeight d k : ℝ) : ℂ) = 2 := by
    rw [hfactor, ← Complex.ofReal_mul]
    have hr : (4 * (Real.sin (((2 * (k : ℝ) + 1) * Real.pi) / (4 * (d : ℝ)))) ^ 2) *
        rieszWeight d k = 2 := by
      unfold rieszWeight
      have hss : Real.sin (((2 * (k : ℝ) + 1) * Real.pi) / (4 * (d : ℝ))) ≠ 0 := by
        intro h0; apply hsin_ne; rw [h0]; norm_num
      field_simp [hss]
      ring
    rw [hr]; norm_num
  exact mul_left_cancel₀ hfac_ne (hwl.trans hprod_mul.symm)

/-- **Riesz Interpolation Identity on Characters (`riesz_interp_char`):**
For every `d ≥ 1` and every integer `m` with `-d ≤ m ≤ d`:
`(1 / (2d)) * ∑_{k=0}^{2d-1} (-1)^k * w_{d,k} * ζ_k^m = I * m`. -/
private theorem riesz_interp_char {d : ℕ} (hd : 1 ≤ d) {m : ℤ} (hm1 : -(d : ℤ) ≤ m) (hm2 : m ≤ (d : ℤ)) :
    (1 / (2 * (d : ℂ))) *
      ∑ k ∈ Finset.range (2 * d), (-1 : ℂ) ^ k * ((rieszWeight d k : ℝ) : ℂ) * (rieszZeta d k) ^ m =
      Complex.I * (m : ℂ) := by
  have hterm : ∀ k ∈ Finset.range (2 * d),
      (-1 : ℂ) ^ k * ((rieszWeight d k : ℝ) : ℂ) * (rieszZeta d k) ^ m =
        (-Complex.I) * ∑ j₁ ∈ Finset.range d, ∑ j₂ ∈ Finset.range d,
          (rieszZeta d k) ^ ((d : ℤ) + (j₁ : ℤ) - (j₂ : ℤ) + m) := by
    intro k hk
    have hk_lt : k < 2 * d := Finset.mem_range.mp hk
    rw [rieszWeight_eq_geom_prod hd hk_lt]
    have hsign : (-1 : ℂ) ^ k = (-Complex.I) * (rieszZeta d k) ^ d := by
      rw [rieszZeta_pow_d hd k]
      calc (-1 : ℂ) ^ k = (-(Complex.I ^ 2)) * (-1 : ℂ) ^ k := by rw [Complex.I_sq]; ring
        _ = (-Complex.I) * (Complex.I * (-1 : ℂ) ^ k) := by ring
    rw [hsign, Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
    have hz : rieszZeta d k ≠ 0 := Complex.exp_ne_zero _
    have hpow : (rieszZeta d k) ^ d * ((rieszZeta d k) ^ j₁ * (rieszZeta d k) ^ (-(j₂ : ℤ))) *
        (rieszZeta d k) ^ m = (rieszZeta d k) ^ ((d : ℤ) + (j₁ : ℤ) - (j₂ : ℤ) + m) := by
      rw [← zpow_natCast (rieszZeta d k) d, ← zpow_natCast (rieszZeta d k) j₁]
      rw [← zpow_add₀ hz, ← zpow_add₀ hz, ← zpow_add₀ hz]
      congr 1; ring
    calc (-Complex.I) * (rieszZeta d k) ^ d *
          ((rieszZeta d k) ^ j₁ * (rieszZeta d k) ^ (-(j₂ : ℤ))) * (rieszZeta d k) ^ m
        = (-Complex.I) * ((rieszZeta d k) ^ d *
          ((rieszZeta d k) ^ j₁ * (rieszZeta d k) ^ (-(j₂ : ℤ))) * (rieszZeta d k) ^ m) := by ring
      _ = (-Complex.I) * (rieszZeta d k) ^ ((d : ℤ) + (j₁ : ℤ) - (j₂ : ℤ) + m) := by rw [hpow]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap :
      ∑ j₁ ∈ Finset.range d, ∑ k ∈ Finset.range (2 * d), ∑ j₂ ∈ Finset.range d,
        (rieszZeta d k) ^ ((d : ℤ) + (j₁ : ℤ) - (j₂ : ℤ) + m) =
      ∑ j₁ ∈ Finset.range d, ∑ j₂ ∈ Finset.range d, ∑ k ∈ Finset.range (2 * d),
        (rieszZeta d k) ^ ((d : ℤ) + (j₁ : ℤ) - (j₂ : ℤ) + m) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hswap]
  simp_rw [sum_rieszZeta_zpow hd]
  have h2d_ne : (2 * (d : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  -- Evaluate the double sum by cases on the sign of `m`
  have hdouble :
      ∑ j₁ ∈ Finset.range d, ∑ j₂ ∈ Finset.range d,
        (if (2 * (d : ℤ)) ∣ ((d : ℤ) + (j₁ : ℤ) - (j₂ : ℤ) + m) then
          (2 * (d : ℂ)) * (-1 : ℂ) ^ (((d : ℤ) + (j₁ : ℤ) - (j₂ : ℤ) + m) / (2 * (d : ℤ)))
        else 0) = -(2 * (d : ℂ)) * (m : ℂ) := by
    by_cases hm0 : m = 0
    · subst hm0
      simp only [Int.cast_zero, mul_zero]
      refine Finset.sum_eq_zero fun j₁ hj₁ => Finset.sum_eq_zero fun j₂ hj₂ => ?_
      have h1 : j₁ < d := Finset.mem_range.mp hj₁
      have h2 : j₂ < d := Finset.mem_range.mp hj₂
      have hndvd : ¬ (2 * (d : ℤ)) ∣ ((d : ℤ) + (j₁ : ℤ) - (j₂ : ℤ) + 0) := by
        rintro ⟨q, hq⟩
        have : q ≤ 0 ∨ 1 ≤ q := by omega
        rcases this with hle | hge <;> nlinarith
      exact ite_eq_right hndvd
    · rcases lt_or_gt_of_ne hm0 with hmlt | hmgt
      · -- Case `-d ≤ m < 0`: unique multiple of `2d` is `0`, occurring iff `j₂ = j₁ + (d + m)`
        have hm_nat : (0 : ℤ) ≤ -m := by omega
        lift (-m) to ℕ using hm_nat with k hk
        have hk_le : k ≤ d := by omega
        have hk_eq : m = -(k : ℤ) := by omega
        have hinner : ∀ j₁ ∈ Finset.range d,
            ∑ j₂ ∈ Finset.range d,
              (if (2 * (d : ℤ)) ∣ ((d : ℤ) + (j₁ : ℤ) - (j₂ : ℤ) + m) then
                (2 * (d : ℂ)) * (-1 : ℂ) ^ (((d : ℤ) + (j₁ : ℤ) - (j₂ : ℤ) + m) / (2 * (d : ℤ)))
              else 0) = if j₁ < k then (2 * (d : ℂ)) else 0 := by
          intro j₁ hj₁
          have h1 : j₁ < d := Finset.mem_range.mp hj₁
          have hiff : ∀ j₂ ∈ Finset.range d,
              ((2 * (d : ℤ)) ∣ ((d : ℤ) + (j₁ : ℤ) - (j₂ : ℤ) + m)) ↔
                (j₁ < k ∧ j₂ = j₁ + (d - k)) := by
            intro j₂ hj₂
            have h2 : j₂ < d := Finset.mem_range.mp hj₂
            constructor
            · rintro ⟨q, hq⟩
              have hq0 : q = 0 := by
                have : q ≤ -1 ∨ q = 0 ∨ 1 ≤ q := by omega
                rcases this with h | h | h
                · exfalso; nlinarith
                · exact h
                · exfalso; nlinarith
              subst hq0; omega
            · rintro ⟨_, rfl⟩
              refine ⟨0, by omega⟩
          by_cases hjk : j₁ < k
          · rw [ite_eq_left hjk]
            have hmem : j₁ + (d - k) ∈ Finset.range d := Finset.mem_range.mpr (by omega)
            rw [Finset.sum_eq_single (j₁ + (d - k))]
            · have hdvd0 : (2 * (d : ℤ)) ∣ ((d : ℤ) + (j₁ : ℤ) - ((j₁ + (d - k) : ℕ) : ℤ) + m) :=
                (hiff _ hmem).mpr ⟨hjk, rfl⟩
              rw [ite_eq_left hdvd0]
              have hzero : (d : ℤ) + (j₁ : ℤ) - ((j₁ + (d - k) : ℕ) : ℤ) + m = 0 := by omega
              rw [hzero, Int.zero_ediv, zpow_zero, mul_one]
            · intro j₂ hj₂ hne
              exact ite_eq_right fun hdvd => hne ((hiff j₂ hj₂).mp hdvd).2
            · intro hnot; exact absurd hmem hnot
          · rw [ite_eq_right hjk]
            refine Finset.sum_eq_zero fun j₂ hj₂ => ite_eq_right fun hdvd =>
              hjk ((hiff j₂ hj₂).mp hdvd).1
        rw [Finset.sum_congr rfl hinner]
        have hsub : Finset.range k ⊆ Finset.range d := Finset.range_mono hk_le
        rw [← Finset.sum_filter, show (Finset.range d).filter (· < k) = Finset.range k by
          ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hk_eq, Int.cast_neg,
          Int.cast_natCast]
        ring
      · -- Case `0 < m ≤ d`: unique multiple of `2d` is `2d`, occurring iff `j₁ = j₂ + (d - m)`
        have hm_nat : (0 : ℤ) ≤ m := by omega
        lift m to ℕ using hm_nat with k
        have hk_le : k ≤ d := by omega
        rw [Finset.sum_comm]
        have hinner : ∀ j₂ ∈ Finset.range d,
            ∑ j₁ ∈ Finset.range d,
              (if (2 * (d : ℤ)) ∣ ((d : ℤ) + (j₁ : ℤ) - (j₂ : ℤ) + (k : ℤ)) then
                (2 * (d : ℂ)) * (-1 : ℂ) ^ (((d : ℤ) + (j₁ : ℤ) - (j₂ : ℤ) + (k : ℤ)) / (2 * (d : ℤ)))
              else 0) = if j₂ < k then -(2 * (d : ℂ)) else 0 := by
          intro j₂ hj₂
          have h2 : j₂ < d := Finset.mem_range.mp hj₂
          have hiff : ∀ j₁ ∈ Finset.range d,
              ((2 * (d : ℤ)) ∣ ((d : ℤ) + (j₁ : ℤ) - (j₂ : ℤ) + (k : ℤ))) ↔
                (j₂ < k ∧ j₁ = j₂ + (d - k)) := by
            intro j₁ hj₁
            have h1 : j₁ < d := Finset.mem_range.mp hj₁
            constructor
            · rintro ⟨q, hq⟩
              have hq1 : q = 1 := by
                have : q ≤ 0 ∨ q = 1 ∨ 2 ≤ q := by omega
                rcases this with h | h | h
                · exfalso; nlinarith
                · exact h
                · exfalso; nlinarith
              subst hq1; omega
            · rintro ⟨_, rfl⟩
              refine ⟨1, by omega⟩
          by_cases hjk : j₂ < k
          · rw [ite_eq_left hjk]
            have hmem : j₂ + (d - k) ∈ Finset.range d := Finset.mem_range.mpr (by omega)
            rw [Finset.sum_eq_single (j₂ + (d - k))]
            · have hdvd1 : (2 * (d : ℤ)) ∣ ((d : ℤ) + ((j₂ + (d - k) : ℕ) : ℤ) - (j₂ : ℤ) + (k : ℤ)) :=
                (hiff _ hmem).mpr ⟨hjk, rfl⟩
              rw [ite_eq_left hdvd1]
              have h2d : (d : ℤ) + ((j₂ + (d - k) : ℕ) : ℤ) - (j₂ : ℤ) + (k : ℤ) = 2 * (d : ℤ) := by omega
              rw [h2d, Int.ediv_self (by omega), zpow_one]
              ring
            · intro j₁ hj₁ hne
              exact ite_eq_right fun hdvd => hne ((hiff j₁ hj₁).mp hdvd).2
            · intro hnot; exact absurd hmem hnot
          · rw [ite_eq_right hjk]
            refine Finset.sum_eq_zero fun j₁ hj₁ => ite_eq_right fun hdvd =>
              hjk ((hiff j₁ hj₁).mp hdvd).1
        rw [Finset.sum_congr rfl hinner]
        rw [← Finset.sum_filter, show (Finset.range d).filter (· < k) = Finset.range k by
          ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Int.cast_natCast]
        ring
  rw [hdouble]
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hd_ne]

private theorem sum_rieszWeight {d : ℕ} (hd : 1 ≤ d) :
    (1 / (2 * (d : ℝ))) * ∑ k ∈ Finset.range (2 * d), rieszWeight d k = (d : ℝ) := by
  have h := riesz_interp_char hd (m := (d : ℤ)) (by omega) le_rfl
  have hterm : ∀ k ∈ Finset.range (2 * d),
      (-1 : ℂ) ^ k * ((rieszWeight d k : ℝ) : ℂ) * (rieszZeta d k) ^ (d : ℤ) =
        Complex.I * ((rieszWeight d k : ℝ) : ℂ) := by
    intro k _
    rw [zpow_natCast, rieszZeta_pow_d hd k]
    have hsq : ((-1 : ℂ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    calc (-1 : ℂ) ^ k * ((rieszWeight d k : ℝ) : ℂ) * (Complex.I * (-1 : ℂ) ^ k)
        = Complex.I * ((rieszWeight d k : ℝ) : ℂ) * ((-1 : ℂ) ^ k) ^ 2 := by ring
      _ = Complex.I * ((rieszWeight d k : ℝ) : ℂ) := by rw [hsq, mul_one]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Int.cast_natCast] at h
  have hmul : Complex.I * ((1 / (2 * (d : ℂ))) * ∑ k ∈ Finset.range (2 * d), ((rieszWeight d k : ℝ) : ℂ)) =
      Complex.I * (d : ℂ) := by
    linear_combination h
  have hC := mul_left_cancel₀ Complex.I_ne_zero hmul
  have hR := congrArg Complex.re hC
  have hlhs : ((1 / (2 * (d : ℂ))) * ∑ k ∈ Finset.range (2 * d), ((rieszWeight d k : ℝ) : ℂ)) =
      (((1 / (2 * (d : ℝ))) * ∑ k ∈ Finset.range (2 * d), rieszWeight d k : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hlhs, Complex.ofReal_re] at hR
  simpa using hR

private theorem riesz_interp_cos_pow {d j : ℕ} (hd : 1 ≤ d) (hj : j ≤ d) (θ : ℝ) :
    -(j : ℝ) * (Real.cos θ) ^ (j - 1) * Real.sin θ =
      (1 / (2 * (d : ℝ))) *
        ∑ k ∈ Finset.range (2 * d), (-1 : ℝ) ^ k * rieszWeight d k * (Real.cos (θ + rieszAngle d k)) ^ j := by
  have hcos_pow : ∀ φ : ℝ,
      ((Real.cos φ : ℝ) ^ j : ℂ) =
        ((1 / (2 : ℂ) ^ j) * ∑ r ∈ Finset.range (j + 1),
          ((Nat.choose j r : ℕ) : ℂ) * Complex.exp (Complex.I * (((2 * (r : ℤ) - (j : ℤ) : ℤ) : ℂ) * (φ : ℂ)))) := by
    intro φ
    have hc : (Real.cos φ : ℂ) = (Complex.exp (Complex.I * (φ : ℂ)) + Complex.exp (-(Complex.I * (φ : ℂ)))) / 2 := by
      rw [Complex.ofReal_cos, Complex.cos]
      rw [show (φ : ℂ) * Complex.I = Complex.I * (φ : ℂ) by ring]
      rw [show -(φ : ℂ) * Complex.I = -(Complex.I * (φ : ℂ)) by ring]
    rw [hc, div_pow, add_pow]
    rw [div_eq_mul_inv, mul_comm, one_div, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr_le : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    have harg : (r : ℂ) * (Complex.I * (φ : ℂ)) + ((j - r : ℕ) : ℂ) * -(Complex.I * (φ : ℂ)) =
        Complex.I * (((2 * (r : ℤ) - (j : ℤ) : ℤ) : ℂ) * (φ : ℂ)) := by
      rw [Nat.cast_sub hr_le]; push_cast; ring
    rw [harg]; ring
  have hC :
      ((-(j : ℝ) * (Real.cos θ) ^ (j - 1) * Real.sin θ : ℝ) : ℂ) =
        ((1 / (2 * (d : ℂ))) *
          ∑ k ∈ Finset.range (2 * d), (-1 : ℂ) ^ k * ((rieszWeight d k : ℝ) : ℂ) *
            ((Real.cos (θ + rieszAngle d k) : ℝ) ^ j : ℂ)) := by
    -- Compute RHS via `hcos_pow` and `riesz_interp_char`
    have hrhs :
        (1 / (2 * (d : ℂ))) *
          ∑ k ∈ Finset.range (2 * d), (-1 : ℂ) ^ k * ((rieszWeight d k : ℝ) : ℂ) *
            ((Real.cos (θ + rieszAngle d k) : ℝ) ^ j : ℂ) =
        (1 / (2 : ℂ) ^ j) * ∑ r ∈ Finset.range (j + 1),
          ((Nat.choose j r : ℕ) : ℂ) *
            (Complex.I * ((2 * (r : ℤ) - (j : ℤ) : ℤ) : ℂ) *
              Complex.exp (Complex.I * (((2 * (r : ℤ) - (j : ℤ) : ℤ) : ℂ) * (θ : ℂ)))) := by
      simp_rw [hcos_pow (θ + rieszAngle d _)]
      have hpull :
          ∀ k : ℕ, (-1 : ℂ) ^ k * ((rieszWeight d k : ℝ) : ℂ) *
            ((1 / (2 : ℂ) ^ j) * ∑ r ∈ Finset.range (j + 1),
              ((Nat.choose j r : ℕ) : ℂ) *
                Complex.exp (Complex.I * (((2 * (r : ℤ) - (j : ℤ) : ℤ) : ℂ) * ((θ + rieszAngle d k : ℝ) : ℂ)))) =
          (1 / (2 : ℂ) ^ j) * ∑ r ∈ Finset.range (j + 1),
            ((Nat.choose j r : ℕ) : ℂ) *
              Complex.exp (Complex.I * (((2 * (r : ℤ) - (j : ℤ) : ℤ) : ℂ) * (θ : ℂ))) *
              ((-1 : ℂ) ^ k * ((rieszWeight d k : ℝ) : ℂ) * (rieszZeta d k) ^ (2 * (r : ℤ) - (j : ℤ))) := by
        intro k
        rw [← mul_assoc, mul_comm ((-1 : ℂ) ^ k * ((rieszWeight d k : ℝ) : ℂ)) (1 / (2 : ℂ) ^ j),
          mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        have hexp :
            Complex.exp (Complex.I * (((2 * (r : ℤ) - (j : ℤ) : ℤ) : ℂ) * ((θ + rieszAngle d k : ℝ) : ℂ))) =
              Complex.exp (Complex.I * (((2 * (r : ℤ) - (j : ℤ) : ℤ) : ℂ) * (θ : ℂ))) *
              (rieszZeta d k) ^ (2 * (r : ℤ) - (j : ℤ)) := by
          unfold rieszZeta
          rw [← Complex.exp_int_mul, ← Complex.exp_add]
          congr 1; push_cast; ring
        rw [hexp]; ring
      simp_rw [hpull, ← Finset.mul_sum]
      rw [← mul_assoc, mul_comm (1 / (2 * (d : ℂ))) (1 / (2 : ℂ) ^ j), mul_assoc]
      congr 1
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr_le : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [← Finset.mul_sum]
      have hchar := riesz_interp_char hd (m := 2 * (r : ℤ) - (j : ℤ)) (by omega) (by omega)
      calc (1 / (2 * (d : ℂ))) *
            (((Nat.choose j r : ℕ) : ℂ) *
              Complex.exp (Complex.I * (((2 * (r : ℤ) - (j : ℤ) : ℤ) : ℂ) * (θ : ℂ))) *
              ∑ k ∈ Finset.range (2 * d),
                (-1 : ℂ) ^ k * ((rieszWeight d k : ℝ) : ℂ) * (rieszZeta d k) ^ (2 * (r : ℤ) - (j : ℤ)))
          = ((Nat.choose j r : ℕ) : ℂ) *
              Complex.exp (Complex.I * (((2 * (r : ℤ) - (j : ℤ) : ℤ) : ℂ) * (θ : ℂ))) *
              ((1 / (2 * (d : ℂ))) *
                ∑ k ∈ Finset.range (2 * d),
                  (-1 : ℂ) ^ k * ((rieszWeight d k : ℝ) : ℂ) * (rieszZeta d k) ^ (2 * (r : ℤ) - (j : ℤ))) := by
              ring
        _ = ((Nat.choose j r : ℕ) : ℂ) *
              (Complex.I * ((2 * (r : ℤ) - (j : ℤ) : ℤ) : ℂ) *
                Complex.exp (Complex.I * (((2 * (r : ℤ) - (j : ℤ) : ℤ) : ℂ) * (θ : ℂ)))) := by
              rw [hchar]; ring
    rw [hrhs]
    -- Both sides equal the derivative at `θ` of `φ ↦ ((Real.cos φ : ℝ) ^ j : ℂ)`!
    have hderiv1 : HasDerivAt (fun φ : ℝ => ((Real.cos φ : ℝ) ^ j : ℂ))
        ((-(j : ℝ) * (Real.cos θ) ^ (j - 1) * Real.sin θ : ℝ) : ℂ) θ := by
      have hr : HasDerivAt (fun φ : ℝ => (Real.cos φ) ^ j)
          (-(j : ℝ) * (Real.cos θ) ^ (j - 1) * Real.sin θ) θ := by
        have h1 := (Real.hasDerivAt_cos θ).pow j
        convert h1 using 1
        ring
      simpa only [Complex.ofReal_pow] using hr.ofReal_comp
    have hderiv2 : HasDerivAt
        (fun φ : ℝ => (1 / (2 : ℂ) ^ j) * ∑ r ∈ Finset.range (j + 1),
          ((Nat.choose j r : ℕ) : ℂ) *
            Complex.exp (Complex.I * (((2 * (r : ℤ) - (j : ℤ) : ℤ) : ℂ) * (φ : ℂ))))
        ((1 / (2 : ℂ) ^ j) * ∑ r ∈ Finset.range (j + 1),
          ((Nat.choose j r : ℕ) : ℂ) *
            (Complex.I * ((2 * (r : ℤ) - (j : ℤ) : ℤ) : ℂ) *
              Complex.exp (Complex.I * (((2 * (r : ℤ) - (j : ℤ) : ℤ) : ℂ) * (θ : ℂ))))) θ := by
      refine HasDerivAt.const_mul (1 / (2 : ℂ) ^ j) ?_
      refine HasDerivAt.fun_sum fun r _ => ?_
      refine HasDerivAt.const_mul ((Nat.choose j r : ℕ) : ℂ) ?_
      set c : ℂ := Complex.I * ((2 * (r : ℤ) - (j : ℤ) : ℤ) : ℂ)
      have hlin : HasDerivAt (fun φ : ℝ => c * (φ : ℂ)) c θ := by
        have hid : HasDerivAt (fun φ : ℝ => (φ : ℂ)) (1 : ℂ) θ := by
          simpa using (hasDerivAt_id θ).ofReal_comp
        simpa using hid.const_mul c
      have hexp := hlin.cexp
      convert hexp using 1
      · funext φ; congr 1; dsimp only [c]; ring
      · rw [mul_comm _ c]
        congr 1
        congr 1
        dsimp only [c]; ring
    have heq_fn : (fun φ : ℝ => ((Real.cos φ : ℝ) ^ j : ℂ)) =
        (fun φ : ℝ => (1 / (2 : ℂ) ^ j) * ∑ r ∈ Finset.range (j + 1),
          ((Nat.choose j r : ℕ) : ℂ) *
            Complex.exp (Complex.I * (((2 * (r : ℤ) - (j : ℤ) : ℤ) : ℂ) * (φ : ℂ)))) :=
      funext hcos_pow
    rw [heq_fn] at hderiv1
    exact hderiv1.unique hderiv2
  have hre := congrArg Complex.re hC
  have hrhs_cast :
      (1 / (2 * (d : ℂ))) *
        ∑ k ∈ Finset.range (2 * d), (-1 : ℂ) ^ k * ((rieszWeight d k : ℝ) : ℂ) *
          ((Real.cos (θ + rieszAngle d k) : ℝ) ^ j : ℂ) =
      (((1 / (2 * (d : ℝ))) *
        ∑ k ∈ Finset.range (2 * d), (-1 : ℝ) ^ k * rieszWeight d k *
          (Real.cos (θ + rieszAngle d k)) ^ j : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hrhs_cast, Complex.ofReal_re, Complex.ofReal_re] at hre
  exact hre

/-- **Bernstein's Inequality (`bernstein_inequality`):**
For every real polynomial `q : ℝ[X]` of degree `≤ d` (`d ≥ 1`) bounded by `|q(t)| ≤ M` on `[-1, 1]`,
`|q'(cos θ) * sin θ| ≤ d * M` for all `θ : ℝ` (equivalently `|q'(x)| ≤ d * M / √(1 - x^2)`). -/
theorem bernstein_inequality {d : ℕ} (hd : 1 ≤ d) {q : ℝ[X]} (hq : q.natDegree ≤ d)
    {M : ℝ} (hM : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |q.eval t| ≤ M) (θ : ℝ) :
    |(Polynomial.derivative q).eval (Real.cos θ) * Real.sin θ| ≤ (d : ℝ) * M := by
  have hriesz :
      -((Polynomial.derivative q).eval (Real.cos θ) * Real.sin θ) =
        (1 / (2 * (d : ℝ))) *
          ∑ k ∈ Finset.range (2 * d), (-1 : ℝ) ^ k * rieszWeight d k *
            q.eval (Real.cos (θ + rieszAngle d k)) := by
    have hq_exp : ∀ t : ℝ, q.eval t = ∑ j ∈ Finset.range (d + 1), q.coeff j * t ^ j := by
      intro t
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hq)]
    have hderiv_exp :
        -((Polynomial.derivative q).eval (Real.cos θ) * Real.sin θ) =
          ∑ j ∈ Finset.range (d + 1), q.coeff j * (-(j : ℝ) * (Real.cos θ) ^ (j - 1) * Real.sin θ) := by
      have hder : HasDerivAt (fun φ : ℝ => q.eval (Real.cos φ))
          (-((Polynomial.derivative q).eval (Real.cos θ) * Real.sin θ)) θ := by
        have h1 := (q.hasDerivAt (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)
        simpa only [Function.comp_def, mul_neg] using h1
      have hder2 : HasDerivAt (fun φ : ℝ => ∑ j ∈ Finset.range (d + 1), q.coeff j * (Real.cos φ) ^ j)
          (∑ j ∈ Finset.range (d + 1), q.coeff j * (-(j : ℝ) * (Real.cos θ) ^ (j - 1) * Real.sin θ)) θ := by
        refine HasDerivAt.fun_sum fun j _ => HasDerivAt.const_mul (q.coeff j) ?_
        have h1 := (Real.hasDerivAt_cos θ).pow j
        convert h1 using 1; ring
      have heq : (fun φ : ℝ => q.eval (Real.cos φ)) =
          (fun φ : ℝ => ∑ j ∈ Finset.range (d + 1), q.coeff j * (Real.cos φ) ^ j) :=
        funext fun φ => hq_exp (Real.cos φ)
      rw [heq] at hder
      exact hder.unique hder2
    rw [hderiv_exp]
    have hstep :
        ∑ j ∈ Finset.range (d + 1), q.coeff j * (-(j : ℝ) * (Real.cos θ) ^ (j - 1) * Real.sin θ) =
          ∑ j ∈ Finset.range (d + 1), q.coeff j *
            ((1 / (2 * (d : ℝ))) *
              ∑ k ∈ Finset.range (2 * d), (-1 : ℝ) ^ k * rieszWeight d k *
                (Real.cos (θ + rieszAngle d k)) ^ j) :=
      Finset.sum_congr rfl fun j hj => by
        rw [riesz_interp_cos_pow hd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) θ]
    rw [hstep]
    simp_rw [hq_exp (Real.cos (θ + rieszAngle d _))]
    calc ∑ j ∈ Finset.range (d + 1), q.coeff j *
            ((1 / (2 * (d : ℝ))) *
              ∑ k ∈ Finset.range (2 * d), (-1 : ℝ) ^ k * rieszWeight d k *
                (Real.cos (θ + rieszAngle d k)) ^ j)
        = (1 / (2 * (d : ℝ))) *
            ∑ j ∈ Finset.range (d + 1), ∑ k ∈ Finset.range (2 * d),
              (-1 : ℝ) ^ k * rieszWeight d k * (q.coeff j * (Real.cos (θ + rieszAngle d k)) ^ j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← mul_assoc, mul_comm (q.coeff j), mul_assoc]
            congr 1
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by ring
      _ = (1 / (2 * (d : ℝ))) *
            ∑ k ∈ Finset.range (2 * d), (-1 : ℝ) ^ k * rieszWeight d k *
              ∑ j ∈ Finset.range (d + 1), q.coeff j * (Real.cos (θ + rieszAngle d k)) ^ j := by
            congr 1; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
  have h1d_pos : 0 ≤ (1 / (2 * (d : ℝ))) := by positivity
  calc |(Polynomial.derivative q).eval (Real.cos θ) * Real.sin θ|
      = |-((Polynomial.derivative q).eval (Real.cos θ) * Real.sin θ)| := (abs_neg _).symm
    _ = |(1 / (2 * (d : ℝ))) *
          ∑ k ∈ Finset.range (2 * d), (-1 : ℝ) ^ k * rieszWeight d k *
            q.eval (Real.cos (θ + rieszAngle d k))| := by rw [hriesz]
    _ = (1 / (2 * (d : ℝ))) *
          |∑ k ∈ Finset.range (2 * d), (-1 : ℝ) ^ k * rieszWeight d k *
            q.eval (Real.cos (θ + rieszAngle d k))| := by rw [abs_mul, abs_of_nonneg h1d_pos]
    _ ≤ (1 / (2 * (d : ℝ))) *
          ∑ k ∈ Finset.range (2 * d),
            |(-1 : ℝ) ^ k * rieszWeight d k * q.eval (Real.cos (θ + rieszAngle d k))| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) h1d_pos
    _ ≤ (1 / (2 * (d : ℝ))) * ∑ k ∈ Finset.range (2 * d), rieszWeight d k * M := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => ?_) h1d_pos
          have hw_pos : 0 < rieszWeight d k := rieszWeight_pos hd (Finset.mem_range.mp hk)
          rw [abs_mul, abs_mul, abs_neg_one_pow, one_mul, abs_of_pos hw_pos]
          exact mul_le_mul_of_nonneg_left
            (hM _ ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩) hw_pos.le
    _ = ((1 / (2 * (d : ℝ))) * ∑ k ∈ Finset.range (2 * d), rieszWeight d k) * M := by
          rw [← Finset.sum_mul, mul_assoc]
    _ = (d : ℝ) * M := by rw [sum_rieszWeight hd]

/-! ### 4B. Chebyshev Endpoint-Zone Inequality & Markov Brothers' Exact Inequality -/

private theorem chebyshev_W_eq_nodal {d : ℕ} (hd : 2 ≤ d) :
    (1 - (Polynomial.X : ℝ[X]) ^ 2) * Polynomial.derivative (Polynomial.Chebyshev.T ℝ d) =
      Polynomial.C (-((d : ℝ) * 2 ^ (d - 1))) *
        Lagrange.nodal (Finset.range (d + 1)) (Polynomial.Chebyshev.node d) := by
  set W : ℝ[X] := (1 - Polynomial.X ^ 2) * Polynomial.derivative (Polynomial.Chebyshev.T ℝ d)
  set N : ℝ[X] := Lagrange.nodal (Finset.range (d + 1)) (Polynomial.Chebyshev.node d)
  set c : ℝ := -((d : ℝ) * 2 ^ (d - 1))
  have hc_ne : c ≠ 0 := by
    dsimp only [c]
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    exact neg_ne_zero.mpr (by positivity)
  have hT_deg : (Polynomial.Chebyshev.T ℝ d).natDegree = d := by
    simp
  have hT_lc : (Polynomial.Chebyshev.T ℝ d).leadingCoeff = 2 ^ (d - 1) := by
    simp
  have hdT_deg : (Polynomial.derivative (Polynomial.Chebyshev.T ℝ d)).natDegree = d - 1 := by
    rw [Polynomial.natDegree_derivative, hT_deg]
  have hdT_lc : (Polynomial.derivative (Polynomial.Chebyshev.T ℝ d)).leadingCoeff = (d : ℝ) * 2 ^ (d - 1) := by
    have hT_c : (Polynomial.Chebyshev.T ℝ d).coeff d = 2 ^ (d - 1) := by
      calc (Polynomial.Chebyshev.T ℝ d).coeff d
          = (Polynomial.Chebyshev.T ℝ d).coeff (Polynomial.Chebyshev.T ℝ d).natDegree := by rw [hT_deg]
        _ = (Polynomial.Chebyshev.T ℝ d).leadingCoeff := Polynomial.coeff_natDegree
        _ = 2 ^ (d - 1) := hT_lc
    have hcoeff : (Polynomial.derivative (Polynomial.Chebyshev.T ℝ d)).coeff (d - 1) =
        (d : ℝ) * 2 ^ (d - 1) := by
      rw [Polynomial.coeff_derivative, show d - 1 + 1 = d by omega, hT_c]
      have hd1 : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; ring
      rw [hd1]; ring
    rw [Polynomial.leadingCoeff, hdT_deg, hcoeff]
  have h1x_deg : (1 - (Polynomial.X : ℝ[X]) ^ 2).natDegree = 2 := by
    have h : (1 - (Polynomial.X : ℝ[X]) ^ 2) = -(Polynomial.X ^ 2) + 1 := by ring
    rw [h, Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp
  have h1x_lc : (1 - (Polynomial.X : ℝ[X]) ^ 2).leadingCoeff = -1 := by
    have h : (1 - (Polynomial.X : ℝ[X]) ^ 2) = 1 + -(Polynomial.X ^ 2) := by ring
    rw [h, Polynomial.leadingCoeff_add_of_degree_lt]
    · rw [Polynomial.leadingCoeff_neg, Polynomial.leadingCoeff_X_pow]
    · rw [Polynomial.degree_neg, Polynomial.degree_X_pow, Polynomial.degree_one]
      norm_cast
  have hdT_ne : Polynomial.derivative (Polynomial.Chebyshev.T ℝ d) ≠ 0 := by
    intro h0; rw [h0, Polynomial.leadingCoeff_zero] at hdT_lc
    have : (0 : ℝ) < (d : ℝ) * 2 ^ (d - 1) := by positivity
    linarith
  have h1x_ne : (1 - (Polynomial.X : ℝ[X]) ^ 2) ≠ 0 := by
    intro h0; rw [h0, Polynomial.leadingCoeff_zero] at h1x_lc; norm_num at h1x_lc
  have hW_deg : W.natDegree = d + 1 := by
    dsimp only [W]
    rw [Polynomial.natDegree_mul h1x_ne hdT_ne, h1x_deg, hdT_deg]; omega
  have hW_lc : W.leadingCoeff = c := by
    dsimp only [W, c]
    rw [Polynomial.leadingCoeff_mul, h1x_lc, hdT_lc]; ring
  have hN_monic : N.Monic := Lagrange.nodal_monic
  have hN_deg : N.natDegree = d + 1 := by
    dsimp only [N]; rw [Lagrange.natDegree_nodal, Finset.card_range]
  have hcN_deg : (Polynomial.C c * N).natDegree = d + 1 := by
    rw [Polynomial.natDegree_C_mul hc_ne, hN_deg]
  have hcN_lc : (Polynomial.C c * N).leadingCoeff = c := by
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hN_monic.leadingCoeff, mul_one]
  -- Every Chebyshev node `node d i` (`i ≤ d`) is a root of `W - C c * N`
  let D : ℝ[X] := W - Polynomial.C c * N
  have hD_root : ∀ i ∈ Finset.range (d + 1), D.eval (Polynomial.Chebyshev.node d i) = 0 := by
    intro i hi
    have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hN0 : N.eval (Polynomial.Chebyshev.node d i) = 0 := Lagrange.eval_nodal_at_node hi
    have hW0 : W.eval (Polynomial.Chebyshev.node d i) = 0 := by
      dsimp only [W]
      rw [Polynomial.eval_mul, mul_eq_zero]
      by_cases hi0 : i = 0
      · subst hi0; left; simp [Polynomial.Chebyshev.node_eq_one]
      · by_cases hid : i = d
        · left; rw [hid, Polynomial.Chebyshev.node_eq_neg_one (by omega : d ≠ 0)]; simp
        · right
          rw [Polynomial.Chebyshev.T_derivative_eq_U (R := ℝ) (d : ℤ), Polynomial.eval_mul]
          have hU : (Polynomial.Chebyshev.U ℝ ((d : ℤ) - 1)).eval (Polynomial.Chebyshev.node d i) = 0 := by
            have hsin_pos : 0 < Real.sin ((i : ℝ) * Real.pi / (d : ℝ)) := by
              refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
              · have : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
                have : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
                positivity
              · rw [div_lt_iff₀ (Nat.cast_pos.mpr (by omega))]
                have : (i : ℝ) < (d : ℝ) := Nat.cast_lt.mpr (by omega)
                nlinarith [Real.pi_pos]
            have hmul := Polynomial.Chebyshev.U_real_cos (θ := (i : ℝ) * Real.pi / (d : ℝ)) (n := (d : ℤ) - 1)
            have harg : (((d : ℤ) - 1 : ℤ) + 1 : ℝ) * ((i : ℝ) * Real.pi / (d : ℝ)) = (i : ℝ) * Real.pi := by
              have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              push_cast; field_simp [hd_ne]; ring
            have hzero : Real.sin ((((d : ℤ) - 1 : ℤ) + 1 : ℝ) * ((i : ℝ) * Real.pi / (d : ℝ))) = 0 := by
              rw [harg, Real.sin_nat_mul_pi]
            have hprod0 : (Polynomial.Chebyshev.U ℝ ((d : ℤ) - 1)).eval (Polynomial.Chebyshev.node d i) *
                Real.sin ((i : ℝ) * Real.pi / (d : ℝ)) = 0 := by
              unfold Polynomial.Chebyshev.node
              rw [hmul]
              simpa using hzero
            exact (mul_eq_zero.mp hprod0).resolve_right (ne_of_gt hsin_pos)
          rw [hU, mul_zero]
    simp [D, hW0, hN0]
  -- Meanwhile `D.natDegree < d + 1` since the degree-`(d+1)` leading coefficients cancel!
  have hD_zero : D = 0 := by
    by_contra hD_ne
    have hD_deg_lt : D.natDegree < d + 1 := by
      have hle : D.natDegree ≤ d + 1 := by
        dsimp only [D]
        exact (Polynomial.natDegree_sub_le _ _).trans (max_le (le_of_eq hW_deg) (le_of_eq hcN_deg))
      have hne_eq : D.natDegree ≠ d + 1 := by
        intro heq
        have hW_c : W.coeff (d + 1) = c := by rw [← hW_deg, Polynomial.coeff_natDegree, hW_lc]
        have hcN_c : (Polynomial.C c * N).coeff (d + 1) = c := by
          rw [← hcN_deg, Polynomial.coeff_natDegree, hcN_lc]
        have hlc0 : D.coeff (d + 1) = 0 := by
          dsimp only [D]; rw [Polynomial.coeff_sub, hW_c, hcN_c, sub_self]
        rw [← heq, Polynomial.coeff_natDegree] at hlc0
        exact hD_ne (Polynomial.leadingCoeff_eq_zero.mp hlc0)
      omega
    let rootSet : Finset ℝ := (Finset.range (d + 1)).image (Polynomial.Chebyshev.node d)
    have hcard_roots : rootSet.card = d + 1 := by
      rw [Finset.card_image_of_injOn (Polynomial.Chebyshev.strictAntiOn_node d).injOn, Finset.card_range]
    have hsub : rootSet.val ⊆ D.roots := by
      intro x hx
      rw [Finset.mem_val, Finset.mem_image] at hx
      rcases hx with ⟨i, hi, rfl⟩
      exact (Polynomial.mem_roots hD_ne).mpr (hD_root i hi)
    have hcard_le : rootSet.card ≤ D.roots.card :=
      Multiset.card_le_card ((Multiset.le_iff_subset rootSet.nodup).mpr hsub)
    have hroots_le : D.roots.card ≤ D.natDegree := Polynomial.card_roots' D
    omega
  exact sub_eq_zero.mp hD_zero

private theorem chebyshev_deriv_T_factored {d : ℕ} (hd : 2 ≤ d) :
    Polynomial.derivative (Polynomial.Chebyshev.T ℝ d) =
      Polynomial.C ((d : ℝ) * 2 ^ (d - 1)) *
        ∏ k ∈ Finset.Ico 1 d, (Polynomial.X - Polynomial.C (Polynomial.Chebyshev.node d k)) := by
  have hW := chebyshev_W_eq_nodal hd
  have hsplit : Lagrange.nodal (Finset.range (d + 1)) (Polynomial.Chebyshev.node d) =
      (Polynomial.X - 1) * (Polynomial.X + 1) *
        ∏ k ∈ Finset.Ico 1 d, (Polynomial.X - Polynomial.C (Polynomial.Chebyshev.node d k)) := by
    rw [Lagrange.nodal_eq]
    have hset : Finset.range (d + 1) = insert 0 (insert d (Finset.Ico 1 d)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have h0_not : 0 ∉ insert d (Finset.Ico 1 d) := by
      simp only [Finset.mem_insert, Finset.mem_Ico]; omega
    have hd_not : d ∉ Finset.Ico 1 d := by simp only [Finset.mem_Ico]; omega
    rw [hset, Finset.prod_insert h0_not, Finset.prod_insert hd_not,
      Polynomial.Chebyshev.node_eq_one, Polynomial.Chebyshev.node_eq_neg_one (by omega : d ≠ 0)]
    simp only [map_one, map_neg, sub_neg_eq_add, mul_assoc]
  rw [hsplit] at hW
  have h1x : (1 - (Polynomial.X : ℝ[X]) ^ 2) = -((Polynomial.X - 1) * (Polynomial.X + 1)) := by ring
  have hfactor : ((Polynomial.X - 1) * (Polynomial.X + 1) : ℝ[X]) ≠ 0 := by
    intro h0
    have he := congrArg (Polynomial.eval (0 : ℝ)) h0
    simp at he
  have hmul : ((Polynomial.X - 1) * (Polynomial.X + 1) : ℝ[X]) *
      Polynomial.derivative (Polynomial.Chebyshev.T ℝ d) =
      ((Polynomial.X - 1) * (Polynomial.X + 1)) *
        (Polynomial.C ((d : ℝ) * 2 ^ (d - 1)) *
          ∏ k ∈ Finset.Ico 1 d, (Polynomial.X - Polynomial.C (Polynomial.Chebyshev.node d k))) := by
    have hneg : Polynomial.C (-((d : ℝ) * 2 ^ (d - 1))) = -Polynomial.C ((d : ℝ) * 2 ^ (d - 1)) := by
      rw [map_neg]
    rw [h1x, hneg] at hW
    linear_combination -hW
  exact mul_left_cancel₀ hfactor hmul

/-- **Markov Endpoint-Zone Inequality (`markov_endpoint_zone`):**
For `d ≥ 2`, `q.natDegree ≤ d`, `|q| ≤ M` on `[-1, 1]`, and `x ∈ [cos (π / (2 * d)), 1]`,
`|(derivative q).eval x| ≤ d ^ 2 * M`. -/
private theorem markov_endpoint_zone {d : ℕ} (hd : 2 ≤ d) {q : ℝ[X]} (hq : q.natDegree ≤ d)
    {M : ℝ} (hM : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |q.eval t| ≤ M)
    {x : ℝ} (hx_lo : Real.cos (Real.pi / (2 * (d : ℝ))) ≤ x) (hx_hi : x ≤ 1) :
    |(Polynomial.derivative q).eval x| ≤ (d : ℝ) ^ 2 * M := by
  have hM_nonneg : 0 ≤ M := (abs_nonneg (q.eval 0)).trans (hM 0 ⟨by norm_num, by norm_num⟩)
  by_cases hM0 : M = 0
  · subst hM0
    have hq0 : q = 0 := by
      by_contra hne
      have hroots : ∀ i ∈ Finset.range (d + 1), q.eval (Polynomial.Chebyshev.node d i) = 0 :=
        fun i _ => abs_nonpos_iff.mp (hM _ Polynomial.Chebyshev.node_mem_Icc)
      let R := (Finset.range (d + 1)).image (Polynomial.Chebyshev.node d)
      have hcard : R.card = d + 1 := by
        rw [Finset.card_image_of_injOn (Polynomial.Chebyshev.strictAntiOn_node d).injOn, Finset.card_range]
      have hsub : R.val ⊆ q.roots := by
        intro r hr; rw [Finset.mem_val, Finset.mem_image] at hr
        rcases hr with ⟨i, hi, rfl⟩
        exact (Polynomial.mem_roots hne).mpr (hroots i hi)
      have h1 : d + 1 ≤ q.roots.card :=
        hcard ▸ Multiset.card_le_card ((Multiset.le_iff_subset R.nodup).mpr hsub)
      have h2 := Polynomial.card_roots' q
      omega
    simp [hq0]
  have hM_pos : 0 < M := lt_of_le_of_ne hM_nonneg (Ne.symm hM0)
  -- Rescale to `|P| ≤ 1` on `[-1, 1]`
  set P : ℝ[X] := Polynomial.C M⁻¹ * q
  have hP_deg : P.degree ≤ d :=
    Polynomial.degree_le_of_natDegree_le ((Polynomial.natDegree_C_mul_le _ _).trans hq)
  have hP_bnd : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |P.eval t| ≤ 1 := fun t ht => by
    simp only [P, Polynomial.eval_mul, Polynomial.eval_C, abs_mul, abs_inv, abs_of_pos hM_pos]
    rw [inv_mul_le_iff₀ hM_pos, mul_one]
    exact hM t ht
  -- Key inequalities on `x ∈ [cos(π/(2d)), 1]`
  have hnode1_lt : Polynomial.Chebyshev.node d 1 < x := by
    refine lt_of_lt_of_le ?_ hx_lo
    unfold Polynomial.Chebyshev.node
    refine Real.strictAntiOn_cos ?_ ?_ ?_
    · refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ (by positivity)]
      have : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
      nlinarith [Real.pi_pos]
    · refine ⟨by positivity, ?_⟩
      simp only [Nat.cast_one, one_mul]
      rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
      have : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
      nlinarith [Real.pi_pos]
    · simp only [Nat.cast_one, one_mul]
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [div_lt_div_iff₀ (by positivity) hd_pos]
      nlinarith [Real.pi_pos]
  have hx_pos : 0 < x := by
    have hcos_pos : 0 < Real.cos (Real.pi / (2 * (d : ℝ))) := by
      refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
      · have : (0 : ℝ) < Real.pi / (2 * (d : ℝ)) := by positivity
        linarith [Real.pi_pos]
      · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        have : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
        nlinarith [Real.pi_pos]
    exact lt_of_lt_of_le hcos_pos hx_lo
  have hnode_lt_x : ∀ i : ℕ, 1 ≤ i → i ≤ d → Polynomial.Chebyshev.node d i < x := by
    intro i hi1 hid
    by_cases h1 : i = 1
    · subst h1; exact hnode1_lt
    · exact lt_trans (Polynomial.Chebyshev.node_lt hid (by omega)) hnode1_lt
  have hTd_nonneg : 0 ≤ (Polynomial.Chebyshev.T ℝ d).eval x := by
    have hx_mem : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hx_hi⟩
    have hcos_arccos : Real.cos (Real.arccos x) = x := Real.cos_arccos hx_mem.1 hx_mem.2
    rw [← hcos_arccos, Polynomial.Chebyshev.T_real_cos]
    have harccos_le : Real.arccos x ≤ Real.pi / (2 * (d : ℝ)) := by
      have hmem1 : Real.pi / (2 * (d : ℝ)) ∈ Set.Icc 0 Real.pi := by
        refine ⟨by positivity, ?_⟩
        rw [div_le_iff₀ (by positivity)]
        have : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
        nlinarith [Real.pi_pos]
      rw [← Real.arccos_cos hmem1.1 hmem1.2]
      exact Real.arccos_le_arccos hx_lo
    have hprod_le : (d : ℝ) * Real.arccos x ≤ Real.pi / 2 := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      calc (d : ℝ) * Real.arccos x ≤ (d : ℝ) * (Real.pi / (2 * (d : ℝ))) :=
            mul_le_mul_of_nonneg_left harccos_le hd_pos.le
        _ = Real.pi / 2 := by field_simp [ne_of_gt hd_pos]
    have hprod_nonneg : 0 ≤ (d : ℝ) * Real.arccos x :=
      mul_nonneg (Nat.cast_nonneg d) (Real.arccos_nonneg x)
    rw [Int.cast_natCast]
    refine Real.cos_nonneg_of_mem_Icc ⟨?_, hprod_le⟩
    linarith [Real.pi_pos]
  have hdT_pos : 0 < (Polynomial.derivative (Polynomial.Chebyshev.T ℝ d)).eval x := by
    rw [chebyshev_deriv_T_factored hd, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    refine mul_pos (by positivity) (Finset.prod_pos fun k hk => ?_)
    have hk_b := Finset.mem_Ico.mp hk
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact sub_pos.mpr (hnode_lt_x k hk_b.1 (by omega))
  have hddT_nonneg : 0 ≤ (Polynomial.derivative (Polynomial.derivative (Polynomial.Chebyshev.T ℝ d))).eval x := by
    rw [chebyshev_deriv_T_factored hd, Polynomial.derivative_C_mul, Polynomial.derivative_prod_finset,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k hk => ?_)
    rw [Polynomial.eval_mul, Polynomial.eval_prod]
    have hder1 : (Polynomial.derivative (Polynomial.X - Polynomial.C (Polynomial.Chebyshev.node d k))).eval x = 1 := by
      simp
    rw [hder1, mul_one]
    refine Finset.prod_nonneg fun j hj => ?_
    have hj_b := Finset.mem_Ico.mp (Finset.mem_of_mem_erase hj)
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact sub_nonneg.mpr (hnode_lt_x j hj_b.1 (by omega)).le
  -- Sign of `(-1)^i * (derivative (L i)).eval x` for all `i ≤ d`
  set s : Finset ℕ := Finset.range (d + 1)
  set t : ℕ → ℝ := Polynomial.Chebyshev.node d
  set L : ℕ → ℝ[X] := fun i => Lagrange.basis s t i
  set denom : ℕ → ℝ := fun i => ∏ j ∈ s.erase i, (t i - t j)
  set c : ℝ := -((d : ℝ) * 2 ^ (d - 1))
  have hc_neg : c < 0 := neg_lt_zero.mpr (by positivity)
  have hc_ne : c ≠ 0 := ne_of_lt hc_neg
  set W : ℝ[X] := (1 - Polynomial.X ^ 2) * Polynomial.derivative (Polynomial.Chebyshev.T ℝ d)
  have hW_eq : W = Polynomial.C c * Lagrange.nodal s t := chebyshev_W_eq_nodal hd
  have hW_deriv : Polynomial.derivative W =
      -(Polynomial.X * Polynomial.derivative (Polynomial.Chebyshev.T ℝ d) +
        Polynomial.C ((d : ℝ) ^ 2) * Polynomial.Chebyshev.T ℝ d) := by
    dsimp only [W]
    have hode := Polynomial.Chebyshev.one_sub_X_sq_mul_derivative_derivative_T_eq_poly_in_T (R := ℝ) (d : ℤ)
    rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply] at hode
    have hderW : Polynomial.derivative ((1 - Polynomial.X ^ 2) * Polynomial.derivative (Polynomial.Chebyshev.T ℝ d)) =
        -(2 * Polynomial.X) * Polynomial.derivative (Polynomial.Chebyshev.T ℝ d) +
          (1 - Polynomial.X ^ 2) * Polynomial.derivative (Polynomial.derivative (Polynomial.Chebyshev.T ℝ d)) := by
      simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_one,
        Polynomial.derivative_pow, Polynomial.derivative_X, zero_sub, mul_one, Nat.cast_ofNat,
        Polynomial.C_ofNat]
      ring
    rw [hderW, hode]
    have hd2 : ((d : ℤ) ^ 2 : ℝ[X]) = Polynomial.C ((d : ℝ) ^ 2) := by
      simp only [Int.cast_natCast, Polynomial.C_pow, Polynomial.C_eq_natCast]
    rw [hd2]
    ring
  have hW_nonneg : 0 ≤ W.eval x := by
    dsimp only [W]
    rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X]
    exact mul_nonneg (by nlinarith) hdT_pos.le
  have hW'_neg : (Polynomial.derivative W).eval x < 0 := by
    rw [hW_deriv, Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_mul, Polynomial.eval_C]
    have h1 : 0 < x * (Polynomial.derivative (Polynomial.Chebyshev.T ℝ d)).eval x :=
      mul_pos hx_pos hdT_pos
    have h2 : 0 ≤ (d : ℝ) ^ 2 * (Polynomial.Chebyshev.T ℝ d).eval x :=
      mul_nonneg (sq_nonneg _) hTd_nonneg
    linarith
  have hL_nodal : ∀ i ≤ d,
      L i * Polynomial.C (denom i) * (Polynomial.X - Polynomial.C (t i)) = Polynomial.C c⁻¹ * W := by
    intro i hi
    have hi_s : i ∈ s := Finset.mem_range.mpr (by omega)
    have h1 : L i * Polynomial.C (denom i) = ∏ j ∈ s.erase i, (Polynomial.X - Polynomial.C (t j)) := by
      dsimp only [L, denom]
      rw [Lagrange.basis, map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : t i ≠ t j := by
        intro heq
        exact (Finset.ne_of_mem_erase hj).symm
          ((Polynomial.Chebyshev.strictAntiOn_node d).injOn hi_s (Finset.mem_of_mem_erase hj) heq)
      rw [Lagrange.basisDivisor]
      have hsub_ne : t i - t j ≠ 0 := sub_ne_zero.mpr hne
      calc Polynomial.C (t i - t j)⁻¹ * (Polynomial.X - Polynomial.C (t j)) * Polynomial.C (t i - t j)
          = (Polynomial.C (t i - t j)⁻¹ * Polynomial.C (t i - t j)) * (Polynomial.X - Polynomial.C (t j)) := by ring
        _ = Polynomial.C ((t i - t j)⁻¹ * (t i - t j)) * (Polynomial.X - Polynomial.C (t j)) := by rw [← map_mul]
        _ = Polynomial.X - Polynomial.C (t j) := by rw [inv_mul_cancel₀ hsub_ne, map_one, one_mul]
    rw [h1, mul_comm, Finset.mul_prod_erase s (fun j => Polynomial.X - Polynomial.C (t j)) hi_s,
      ← Lagrange.nodal_eq, hW_eq, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc_ne, map_one, one_mul]
  have hcoeff_nonneg : ∀ i ≤ d, 0 ≤ (-1 : ℝ) ^ i * (Polynomial.derivative (L i)).eval x := by
    intro i hi
    have hdenom_pos : 0 < (-1 : ℝ) ^ i * denom i :=
      Polynomial.Chebyshev.zero_lt_prod_node_sub_node hi
    by_cases hi0 : i = 0
    · subst hi0
      simp only [pow_zero, one_mul] at hdenom_pos ⊢
      have hL0 := hL_nodal 0 hi
      have ht0 : t 0 = 1 := Polynomial.Chebyshev.node_eq_one
      rw [ht0, map_one] at hL0
      have hW_fac : Polynomial.C c⁻¹ * W =
          (Polynomial.X - 1) * (Polynomial.C (-c⁻¹) * (Polynomial.X + 1) *
            Polynomial.derivative (Polynomial.Chebyshev.T ℝ d)) := by
        dsimp only [W]
        rw [map_neg]
        ring
      rw [hW_fac, mul_comm _ (Polynomial.X - 1)] at hL0
      have hx1_ne : (Polynomial.X - 1 : ℝ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
      have hL0_eq : L 0 * Polynomial.C (denom 0) =
          Polynomial.C (-c⁻¹) * (Polynomial.X + 1) * Polynomial.derivative (Polynomial.Chebyshev.T ℝ d) :=
        mul_left_cancel₀ hx1_ne hL0
      have hder := congrArg (fun R => (Polynomial.derivative R).eval x) hL0_eq
      simp only [Polynomial.derivative_mul, Polynomial.derivative_C, mul_zero, add_zero,
        Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_one,
        Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_one, zero_mul, zero_add] at hder
      have hcinv_pos : 0 < -c⁻¹ := neg_pos.mpr (inv_neg''.mpr hc_neg)
      have hrhs_nonneg : 0 ≤ (-c⁻¹) * ((Polynomial.derivative (Polynomial.Chebyshev.T ℝ d)).eval x +
          (x + 1) * (Polynomial.derivative (Polynomial.derivative (Polynomial.Chebyshev.T ℝ d))).eval x) := by
        refine mul_nonneg hcinv_pos.le (add_nonneg hdT_pos.le (mul_nonneg (by linarith) hddT_nonneg))
      have hmul_nonneg : 0 ≤ (Polynomial.derivative (L 0)).eval x * denom 0 := by
        rw [hder]; linarith
      exact nonneg_of_mul_nonneg_left hmul_nonneg hdenom_pos
    · have hi1 : 1 ≤ i := by omega
      have hxti_pos : 0 < x - t i := sub_pos.mpr (hnode_lt_x i hi1 hi)
      have hrel := hL_nodal i hi
      have heval_rel := congrArg (Polynomial.eval x) hrel
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X] at heval_rel
      have hder_rel := congrArg (fun R => (Polynomial.derivative R).eval x) hrel
      simp only [Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_sub,
        Polynomial.derivative_X, sub_zero, mul_zero, add_zero, mul_one,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
        Polynomial.eval_X, zero_mul, zero_add] at hder_rel
      have hkey :
          (((-1 : ℝ) ^ i * (Polynomial.derivative (L i)).eval x) * ((-1 : ℝ) ^ i * denom i)) *
            (x - t i) ^ 2 = c⁻¹ * ((Polynomial.derivative W).eval x * (x - t i) - W.eval x) := by
        have hsq : ((-1 : ℝ) ^ i) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        have h1 : (Polynomial.derivative (L i)).eval x * denom i * (x - t i) ^ 2 =
            c⁻¹ * ((Polynomial.derivative W).eval x * (x - t i) - W.eval x) := by
          linear_combination (x - t i) * hder_rel - heval_rel
        calc (((-1 : ℝ) ^ i * (Polynomial.derivative (L i)).eval x) * ((-1 : ℝ) ^ i * denom i)) *
              (x - t i) ^ 2
            = ((-1 : ℝ) ^ i) ^ 2 * ((Polynomial.derivative (L i)).eval x * denom i * (x - t i) ^ 2) := by ring
          _ = c⁻¹ * ((Polynomial.derivative W).eval x * (x - t i) - W.eval x) := by rw [hsq, one_mul, h1]
      have hrhs_nonneg : 0 ≤ c⁻¹ * ((Polynomial.derivative W).eval x * (x - t i) - W.eval x) := by
        refine mul_nonneg_of_nonpos_of_nonpos (inv_neg''.mpr hc_neg).le ?_
        have hneg1 : (Polynomial.derivative W).eval x * (x - t i) < 0 :=
          mul_neg_of_neg_of_pos hW'_neg hxti_pos
        linarith
      rw [← hkey] at hrhs_nonneg
      have hpos_fac : 0 < ((-1 : ℝ) ^ i * denom i) * (x - t i) ^ 2 :=
        mul_pos hdenom_pos (sq_pos_of_pos hxti_pos)
      have hprod' : 0 ≤ ((-1 : ℝ) ^ i * (Polynomial.derivative (L i)).eval x) *
          (((-1 : ℝ) ^ i * denom i) * (x - t i) ^ 2) := by linarith
      exact nonneg_of_mul_nonneg_left hprod' hpos_fac
  -- Apply `Polynomial.Chebyshev.sumNodes_le_sumNodes_T` to `P` and `-P`!
  have hsum_eq : ∀ R : ℝ[X], R.degree ≤ d →
      Polynomial.Chebyshev.sumNodes d (fun i => (Polynomial.derivative (L i)).eval x) R =
        (Polynomial.derivative R).eval x := by
    intro R hR
    have hlt : R.degree < (Finset.range (d + 1)).card := by
      rw [Finset.card_range]
      exact lt_of_le_of_lt hR (by exact_mod_cast Nat.lt_succ_self d)
    have hinterp := Lagrange.eq_interpolate (Polynomial.Chebyshev.strictAntiOn_node d).injOn hlt
    have hder := congrArg (fun Q => (Polynomial.derivative Q).eval x) hinterp
    rw [Lagrange.interpolate_apply] at hder
    simp only [map_sum, Polynomial.derivative_C_mul, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C] at hder
    rw [hder, Polynomial.Chebyshev.sumNodes]
    have hrange : Finset.Iic d = Finset.range (d + 1) := by ext i; simp
    rw [hrange]
  have hT_deg_le : (Polynomial.Chebyshev.T ℝ d).degree ≤ d := by
    rw [Polynomial.Chebyshev.degree_T]; exact le_rfl
  have hpos_bound : (Polynomial.derivative P).eval x ≤ (d : ℝ) ^ 2 := by
    have h1 := Polynomial.Chebyshev.sumNodes_le_sumNodes_T hcoeff_nonneg hP_bnd
    rw [hsum_eq P hP_deg, hsum_eq (Polynomial.Chebyshev.T ℝ d) hT_deg_le] at h1
    have h2 := Polynomial.Chebyshev.abs_iterate_derivative_T_real_le (d : ℤ) 1
      (x := x) (abs_le.mpr ⟨by linarith, hx_hi⟩)
    rw [Function.iterate_one, Polynomial.Chebyshev.derivative_T_eval_one] at h2
    have h3 : (Polynomial.derivative (Polynomial.Chebyshev.T ℝ d)).eval x ≤ (d : ℝ) ^ 2 := by
      simpa using (le_abs_self _).trans h2
    exact h1.trans h3
  have hneg_bound : -(Polynomial.derivative P).eval x ≤ (d : ℝ) ^ 2 := by
    have hnP_deg : (-P).degree ≤ d := by rwa [Polynomial.degree_neg]
    have hnP_bnd : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |(-P).eval t| ≤ 1 := fun t ht => by
      simpa [Polynomial.eval_neg, abs_neg] using hP_bnd t ht
    have h1 := Polynomial.Chebyshev.sumNodes_le_sumNodes_T hcoeff_nonneg hnP_bnd
    rw [hsum_eq (-P) hnP_deg, hsum_eq (Polynomial.Chebyshev.T ℝ d) hT_deg_le] at h1
    have h2 := Polynomial.Chebyshev.abs_iterate_derivative_T_real_le (d : ℤ) 1
      (x := x) (abs_le.mpr ⟨by linarith, hx_hi⟩)
    rw [Function.iterate_one, Polynomial.Chebyshev.derivative_T_eval_one] at h2
    have h3 : (Polynomial.derivative (Polynomial.Chebyshev.T ℝ d)).eval x ≤ (d : ℝ) ^ 2 := by
      simpa using (le_abs_self _).trans h2
    have hder_neg : (Polynomial.derivative (-P)).eval x = -(Polynomial.derivative P).eval x := by
      simp
    rw [hder_neg] at h1
    exact h1.trans h3
  have hP_abs : |(Polynomial.derivative P).eval x| ≤ (d : ℝ) ^ 2 :=
    abs_le.mpr ⟨by linarith, hpos_bound⟩
  have hP_deriv : (Polynomial.derivative P).eval x = M⁻¹ * (Polynomial.derivative q).eval x := by
    simp [P]
  rw [hP_deriv, abs_mul, abs_inv, abs_of_pos hM_pos, inv_mul_le_iff₀ hM_pos] at hP_abs
  linarith

/-- **Markov Brothers' Inequality (`markov_brothers_inequality`):**
For EVERY real polynomial `q : ℝ[X]` of degree `≤ d` with `|q(t)| ≤ M` for all `t ∈ [-1, 1]`,
`|q'(x)| ≤ d ^ 2 * M` for ALL `x ∈ [-1, 1]`. -/
theorem markov_brothers_inequality {d : ℕ} {q : ℝ[X]} (hq : q.natDegree ≤ d)
    {M : ℝ} (hM : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |q.eval t| ≤ M)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(Polynomial.derivative q).eval x| ≤ (d : ℝ) ^ 2 * M := by
  have hM_nonneg : 0 ≤ M := (abs_nonneg (q.eval 0)).trans (hM 0 ⟨by norm_num, by norm_num⟩)
  -- First prove the `[0, 1]` case, then deduce `[-1, 0]` by reflection `t ↦ -t`
  suffices hnonneg : ∀ (r : ℝ[X]), r.natDegree ≤ d →
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, |r.eval t| ≤ M) →
      ∀ y ∈ Set.Icc (0 : ℝ) 1, |(Polynomial.derivative r).eval y| ≤ (d : ℝ) ^ 2 * M by
    by_cases hx0 : 0 ≤ x
    · exact hnonneg q hq hM x ⟨hx0, hx.2⟩
    · let r : ℝ[X] := q.comp (-Polynomial.X)
      have hr_deg : r.natDegree ≤ d := by
        dsimp only [r]
        calc (q.comp (-Polynomial.X)).natDegree
            ≤ q.natDegree * (-Polynomial.X : ℝ[X]).natDegree := Polynomial.natDegree_comp_le
          _ ≤ d * 1 := Nat.mul_le_mul hq (by simp)
          _ = d := mul_one d
      have hr_bnd : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |r.eval t| ≤ M := fun t ht => by
        simp only [r, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X]
        exact hM (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hr_der : (Polynomial.derivative r).eval (-x) = -(Polynomial.derivative q).eval x := by
        dsimp only [r]
        rw [Polynomial.derivative_comp]
        simp
      have h := hnonneg r hr_deg hr_bnd (-x) ⟨by linarith, by linarith [hx.1]⟩
      rwa [hr_der, abs_neg] at h
  intro r hr hrbnd y hy
  by_cases hd0 : d = 0
  · subst hd0
    have hr0 : r.natDegree = 0 := Nat.eq_zero_of_le_zero hr
    rw [Polynomial.eq_C_of_natDegree_eq_zero hr0, Polynomial.derivative_C]
    simp
  · by_cases hd1 : d = 1
    · subst hd1
      have hlin : r = Polynomial.C (r.coeff 0) + Polynomial.C (r.coeff 1) * Polynomial.X := by
        ext k
        rcases k with _ | _ | k
        · simp
        · simp
        · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hr (by omega : 1 < k + 2))]
      have hder : (Polynomial.derivative r).eval y = r.coeff 1 := by
        conv_lhs => rw [hlin]
        simp
      have h1 : r.eval 1 = r.coeff 0 + r.coeff 1 := by conv_lhs => rw [hlin]; simp
      have hm1 : r.eval (-1) = r.coeff 0 - r.coeff 1 := by
        conv_lhs => rw [hlin]
        simp [sub_eq_add_neg]
      have hdiff : r.coeff 1 = (r.eval 1 - r.eval (-1)) / 2 := by linarith
      rw [hder, hdiff]
      have hb1 := hrbnd 1 ⟨by norm_num, le_rfl⟩
      have hbm1 := hrbnd (-1) ⟨le_rfl, by norm_num⟩
      calc |(r.eval 1 - r.eval (-1)) / 2|
          = |r.eval 1 - r.eval (-1)| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ (|r.eval 1| + |r.eval (-1)|) / 2 := by
              gcongr; exact abs_sub _ _
        _ ≤ (M + M) / 2 := by linarith
        _ = ((1 : ℕ) : ℝ) ^ 2 * M := by norm_num
    · have hd2 : 2 ≤ d := by omega
      by_cases hy_hi : Real.cos (Real.pi / (2 * (d : ℝ))) ≤ y
      · exact markov_endpoint_zone hd2 hr hrbnd hy_hi hy.2
      · -- Middle zone `0 ≤ y < cos (π / (2 * d))`: apply Bernstein + `sin (π / (2 * d)) ≥ 1 / d`
        have hy_lt : y < Real.cos (Real.pi / (2 * (d : ℝ))) := not_le.mp hy_hi
        set θ : ℝ := Real.arccos y
        have hcosθ : Real.cos θ = y := Real.cos_arccos (by linarith [hy.1]) hy.2
        have hθ_ge : Real.pi / (2 * (d : ℝ)) ≤ θ := by
          have hmem : Real.pi / (2 * (d : ℝ)) ∈ Set.Icc 0 Real.pi := by
            refine ⟨by positivity, ?_⟩
            rw [div_le_iff₀ (by positivity)]
            have : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd2
            nlinarith [Real.pi_pos]
          rw [← Real.arccos_cos hmem.1 hmem.2]
          exact Real.arccos_le_arccos hy_lt.le
        have hθ_le : θ ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hy.1
        have hsin_ge : 1 / (d : ℝ) ≤ Real.sin θ := by
          have hsin_mono : Real.sin (Real.pi / (2 * (d : ℝ))) ≤ Real.sin θ :=
            Real.sin_le_sin_of_le_of_le_pi_div_two
              (by linarith [Real.pi_pos, show (0 : ℝ) < Real.pi / (2 * (d : ℝ)) by positivity])
              hθ_le hθ_ge
          have hmul := Real.mul_le_sin (x := Real.pi / (2 * (d : ℝ))) (by positivity) (by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd2
            nlinarith [Real.pi_pos])
          have heq : 2 / Real.pi * (Real.pi / (2 * (d : ℝ))) = 1 / (d : ℝ) := by
            have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
            have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            field_simp [hpi, hd_ne]
          linarith
        have hsin_pos : 0 < Real.sin θ := lt_of_lt_of_le (by positivity) hsin_ge
        have hbern := bernstein_inequality (by omega : 1 ≤ d) hr hrbnd θ
        rw [hcosθ, abs_mul, abs_of_pos hsin_pos] at hbern
        have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
        calc |(Polynomial.derivative r).eval y|
            = |(Polynomial.derivative r).eval y| * (1 / (d : ℝ)) * (d : ℝ) := by
                field_simp [ne_of_gt hd_pos]
          _ ≤ (|(Polynomial.derivative r).eval y| * Real.sin θ) * (d : ℝ) := by
                gcongr
          _ ≤ ((d : ℝ) * M) * (d : ℝ) := by gcongr
          _ = (d : ℝ) ^ 2 * M := by ring

/-! ### 4C. Ehlich–Zeller Discrete-Grid Bound (`k ≤ 2 * d ^ 2`) -/

/-- **Ehlich–Zeller (1964) / Rivlin–Cheney (1966) Discrete-Grid Bound (`ehlich_zeller_bound`):**
If `p : ℝ[X]` has degree `≤ d`, `p(0) = 1`, `p(1) = -1`, and `|p(m)| ≤ 1` for all integers
`m ∈ {0, 1, ..., k}`, then **`k ≤ 2 * d ^ 2`**. -/
theorem ehlich_zeller_bound {d k : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d)
    (hp0 : p.eval 0 = 1) (hp1 : p.eval 1 = -1)
    (hbnd : ∀ m : ℕ, m ≤ k → |p.eval (m : ℝ)| ≤ 1) :
    k ≤ 2 * d ^ 2 := by
  by_cases hk0 : k = 0
  · simp [hk0]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
  -- Step 1: Compactness on `[0, k]` gives global maxima `M` of `|p|` and `M'` of `|p'|`
  have hcomp : IsCompact (Set.Icc (0 : ℝ) (k : ℝ)) := isCompact_Icc
  have hne : (Set.Icc (0 : ℝ) (k : ℝ)).Nonempty := ⟨0, le_rfl, hk_pos.le⟩
  obtain ⟨x0, hx0_mem, hx0_max⟩ := hcomp.exists_isMaxOn hne
    (p.continuous.abs.continuousOn)
  obtain ⟨x1, hx1_mem, hx1_max⟩ := hcomp.exists_isMaxOn hne
    ((Polynomial.derivative p).continuous.abs.continuousOn)
  set M : ℝ := |p.eval x0|
  set M' : ℝ := |(Polynomial.derivative p).eval x1|
  -- Step 2: MVT on `[0, 1]` gives `2 ≤ M'`
  have hM'_ge_2 : 2 ≤ M' := by
    have hdiff : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt (fun s => p.eval s) ((Polynomial.derivative p).eval t) t :=
      fun t _ => p.hasDerivAt t
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun s => p.eval s)
      (fun t => (Polynomial.derivative p).eval t) (by norm_num : (0 : ℝ) < 1)
      p.continuous.continuousOn hdiff
    have hξ_Icc : ξ ∈ Set.Icc (0 : ℝ) (k : ℝ) :=
      ⟨hξ_mem.1.le, hξ_mem.2.le.trans (by exact_mod_cast hk1)⟩
    have hslope : (Polynomial.derivative p).eval ξ = -2 := by
      rw [hξ_eq, hp1, hp0]; norm_num
    have h2 : 2 = |(Polynomial.derivative p).eval ξ| := by rw [hslope]; norm_num
    rw [h2]
    exact hx1_max hξ_Icc
  -- Step 3: Nearest integer `m ∈ {0, ..., k}` to `x0` gives `M ≤ 1 + M' / 2`
  have hM_le : M ≤ 1 + M' / 2 := by
    let m : ℕ := min k (Nat.floor (x0 + 1 / 2))
    have hm_le_k : m ≤ k := Nat.min_le_left _ _
    have hdist : |x0 - (m : ℝ)| ≤ 1 / 2 := by
      by_cases hfl : Nat.floor (x0 + 1 / 2) ≤ k
      · have hm_eq : m = Nat.floor (x0 + 1 / 2) := Nat.min_eq_right hfl
        rw [hm_eq]
        have h1 : (Nat.floor (x0 + 1 / 2) : ℝ) ≤ x0 + 1 / 2 :=
          Nat.floor_le (by linarith [hx0_mem.1])
        have h2 : x0 + 1 / 2 < (Nat.floor (x0 + 1 / 2) : ℝ) + 1 :=
          Nat.lt_floor_add_one (x0 + 1 / 2)
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · have hm_eq : m = k := Nat.min_eq_left (le_of_not_ge hfl)
        rw [hm_eq]
        have hgt : (k : ℝ) + 1 ≤ x0 + 1 / 2 := by
          have hsucc : k + 1 ≤ Nat.floor (x0 + 1 / 2) := by omega
          have h1 := Nat.floor_le (show 0 ≤ x0 + 1 / 2 by linarith [hx0_mem.1])
          have h2 : ((k + 1 : ℕ) : ℝ) ≤ (Nat.floor (x0 + 1 / 2) : ℝ) := Nat.cast_le.mpr hsucc
          push_cast at h2; linarith
        exact abs_le.mpr ⟨by linarith [hx0_mem.2], by linarith [hx0_mem.2]⟩
    have hm_mem : (m : ℝ) ∈ Set.Icc (0 : ℝ) (k : ℝ) := ⟨Nat.cast_nonneg m, Nat.cast_le.mpr hm_le_k⟩
    have hdiff_le : |p.eval x0 - p.eval (m : ℝ)| ≤ M' * |x0 - (m : ℝ)| := by
      by_cases heq : x0 = (m : ℝ)
      · simp [heq]
      · rcases lt_or_gt_of_ne heq with hlt | hgt
        · obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun s => p.eval s)
            (fun t => (Polynomial.derivative p).eval t) hlt p.continuous.continuousOn
            (fun t _ => p.hasDerivAt t)
          have hξ_Icc : ξ ∈ Set.Icc (0 : ℝ) (k : ℝ) :=
            ⟨hx0_mem.1.trans hξ.1.le, hξ.2.le.trans hm_mem.2⟩
          have hmul : p.eval (m : ℝ) - p.eval x0 = (Polynomial.derivative p).eval ξ * ((m : ℝ) - x0) := by
            rw [hξeq, div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt hlt))]
          rw [abs_sub_comm x0 (m : ℝ), abs_sub_comm (p.eval x0) (p.eval (m : ℝ)), hmul, abs_mul]
          exact mul_le_mul_of_nonneg_right (hx1_max hξ_Icc) (abs_nonneg _)
        · obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun s => p.eval s)
            (fun t => (Polynomial.derivative p).eval t) hgt p.continuous.continuousOn
            (fun t _ => p.hasDerivAt t)
          have hξ_Icc : ξ ∈ Set.Icc (0 : ℝ) (k : ℝ) :=
            ⟨hm_mem.1.trans hξ.1.le, hξ.2.le.trans hx0_mem.2⟩
          have hmul : p.eval x0 - p.eval (m : ℝ) = (Polynomial.derivative p).eval ξ * (x0 - (m : ℝ)) := by
            rw [hξeq, div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt hgt))]
          rw [hmul, abs_mul]
          exact mul_le_mul_of_nonneg_right (hx1_max hξ_Icc) (abs_nonneg _)
    have hM'_nonneg : 0 ≤ M' := abs_nonneg _
    calc M = |p.eval x0| := rfl
      _ = |p.eval (m : ℝ) + (p.eval x0 - p.eval (m : ℝ))| := by congr 1; ring
      _ ≤ |p.eval (m : ℝ)| + |p.eval x0 - p.eval (m : ℝ)| := abs_add_le _ _
      _ ≤ 1 + M' * |x0 - (m : ℝ)| := add_le_add (hbnd m hm_le_k) hdiff_le
      _ ≤ 1 + M' * (1 / 2) := by
            have := mul_le_mul_of_nonneg_left hdist hM'_nonneg
            linarith
      _ = 1 + M' / 2 := by ring
  -- Step 4: Rescale `[0, k]` to `[-1, 1]` and apply Markov Brothers' inequality!
  let q : ℝ[X] := p.comp (Polynomial.C ((k : ℝ) / 2) * Polynomial.X + Polynomial.C ((k : ℝ) / 2))
  have hq_deg : q.natDegree ≤ d := by
    dsimp only [q]
    have hlin_deg : (Polynomial.C ((k : ℝ) / 2) * Polynomial.X + Polynomial.C ((k : ℝ) / 2)).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    calc q.natDegree ≤ p.natDegree * (Polynomial.C ((k : ℝ) / 2) * Polynomial.X + Polynomial.C ((k : ℝ) / 2)).natDegree :=
          Polynomial.natDegree_comp_le
      _ ≤ d * 1 := Nat.mul_le_mul hp hlin_deg
      _ = d := mul_one d
  have hq_bnd : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |q.eval t| ≤ M := fun t ht => by
    have harg : (k : ℝ) / 2 * t + (k : ℝ) / 2 ∈ Set.Icc (0 : ℝ) (k : ℝ) :=
      ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    simpa [q, Polynomial.eval_comp] using hx0_max harg
  let t1 : ℝ := (2 * x1 - (k : ℝ)) / (k : ℝ)
  have ht1_mem : t1 ∈ Set.Icc (-1 : ℝ) 1 := by
    dsimp only [t1]
    constructor
    · rw [le_div_iff₀ hk_pos]; linarith [hx1_mem.1]
    · rw [div_le_iff₀ hk_pos]; linarith [hx1_mem.2]
  have hmarkov := markov_brothers_inequality hq_deg hq_bnd ht1_mem
  have hq_der : (Polynomial.derivative q).eval t1 = ((k : ℝ) / 2) * (Polynomial.derivative p).eval x1 := by
    dsimp only [q]
    rw [Polynomial.derivative_comp]
    have hlin_der : Polynomial.derivative (Polynomial.C ((k : ℝ) / 2) * Polynomial.X + Polynomial.C ((k : ℝ) / 2)) =
        Polynomial.C ((k : ℝ) / 2) := by
      simp [Polynomial.derivative_add]
    rw [hlin_der, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_C]
    have harg : (Polynomial.C ((k : ℝ) / 2) * Polynomial.X + Polynomial.C ((k : ℝ) / 2)).eval t1 = x1 := by
      simp only [t1, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      field_simp [ne_of_gt hk_pos]; ring
    rw [harg, mul_comm]
  rw [hq_der, abs_mul, abs_of_pos (by positivity : 0 < (k : ℝ) / 2)] at hmarkov
  -- Step 5: Combine `(k / 2) * M' ≤ d^2 * M ≤ d^2 * (1 + M'/2)` and `2 ≤ M'` ⇒ `k ≤ 2 * d^2`!
  have hcomb : ((k : ℝ) / 2) * M' ≤ (d : ℝ) ^ 2 * (1 + M' / 2) :=
    hmarkov.trans (mul_le_mul_of_nonneg_left hM_le (sq_nonneg _))
  have hreal : (k : ℝ) ≤ 2 * (d : ℝ) ^ 2 := by nlinarith
  exact_mod_cast hreal

/-! ### 4D. Minsky–Papert Symmetrization & Nisan–Szegedy's `bs(f) ≤ 2 * deg(f) ^ 2` -/

private theorem choose_sdiff_mul_descFactorial {k r m : ℕ} (hr : r ≤ k) (hm : m ≤ k) :
    ((Nat.choose (k - r) (m - r) : ℝ) * (k.descFactorial r : ℝ)) =
      if r ≤ m then (Nat.choose k m : ℝ) * (m.descFactorial r : ℝ) else
        (Nat.choose (k - r) (m - r) : ℝ) * (k.descFactorial r : ℝ) := by
  split_ifs with hrm
  · have hnat : Nat.choose (k - r) (m - r) * k.descFactorial r =
        Nat.choose k m * m.descFactorial r := by
      have h1 : (k - r).factorial * k.descFactorial r = k.factorial :=
        Nat.factorial_mul_descFactorial hr
      have h2 : (m - r).factorial * m.descFactorial r = m.factorial :=
        Nat.factorial_mul_descFactorial hrm
      have h3 := Nat.choose_mul_factorial_mul_factorial hm
      have h4 := Nat.choose_mul_factorial_mul_factorial (show m - r ≤ k - r by omega)
      have hsub : k - r - (m - r) = k - m := by omega
      rw [hsub] at h4
      have hpos : 0 < (k - r).factorial * (m - r).factorial * (k - m).factorial :=
        Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)
      have hmul : (Nat.choose (k - r) (m - r) * k.descFactorial r) *
          ((k - r).factorial * (m - r).factorial * (k - m).factorial) =
          (Nat.choose k m * m.descFactorial r) *
          ((k - r).factorial * (m - r).factorial * (k - m).factorial) := by
        calc (Nat.choose (k - r) (m - r) * k.descFactorial r) *
              ((k - r).factorial * (m - r).factorial * (k - m).factorial)
            = (Nat.choose (k - r) (m - r) * (m - r).factorial * (k - m).factorial) *
              ((k - r).factorial * k.descFactorial r) := by ring
          _ = (k - r).factorial * k.factorial := by rw [h4, h1]
          _ = (Nat.choose k m * m.factorial * (k - m).factorial) * (k - r).factorial := by
                rw [h3]; ring
          _ = (Nat.choose k m * ((m - r).factorial * m.descFactorial r) * (k - m).factorial) *
              (k - r).factorial := by rw [h2]
          _ = (Nat.choose k m * m.descFactorial r) *
              ((k - r).factorial * (m - r).factorial * (k - m).factorial) := by ring
      exact Nat.eq_of_mul_eq_mul_right hpos hmul
    exact_mod_cast hnat
  · rfl

private theorem card_slice_contains {k : ℕ} (S : Finset (Fin k)) (m : ℕ) :
    (Finset.univ.filter fun y : Cube k => hammingWeight y = m ∧ ∀ j ∈ S, y j = true).card =
      if S.card ≤ m then Nat.choose (k - S.card) (m - S.card) else 0 := by
  let sub : Finset (Finset (Fin k)) :=
    (Finset.univ \ S).powersetCard (m - S.card)
  by_cases hSm : S.card ≤ m
  · rw [ite_eq_left hSm]
    have hcard_sub : sub.card = Nat.choose (k - S.card) (m - S.card) := by
      dsimp only [sub]
      rw [Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_univ,
        Finset.card_univ, Fintype.card_fin]
    rw [← hcard_sub]
    refine Finset.card_bij
      (fun y _ => (Finset.univ.filter fun j => y j = true) \ S) ?_ ?_ ?_
    · intro y hy
      obtain ⟨hwt, hall⟩ := (Finset.mem_filter.mp hy).2
      dsimp only [sub]
      rw [Finset.mem_powersetCard]
      have hSsub : S ⊆ Finset.univ.filter fun j => y j = true := fun j hj =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hall j hj⟩
      refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl S), ?_⟩
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSsub, ← hammingWeight, hwt]
    · intro y₁ hy₁ y₂ hy₂ heq
      obtain ⟨_, hall₁⟩ := (Finset.mem_filter.mp hy₁).2
      obtain ⟨_, hall₂⟩ := (Finset.mem_filter.mp hy₂).2
      funext j
      by_cases hjS : j ∈ S
      · rw [hall₁ j hjS, hall₂ j hjS]
      · have hiff : y₁ j = true ↔ y₂ j = true := by
          have hm1 : j ∈ (Finset.univ.filter fun i => y₁ i = true) \ S ↔ y₁ j = true := by
            simp [hjS]
          have hm2 : j ∈ (Finset.univ.filter fun i => y₂ i = true) \ S ↔ y₂ j = true := by
            simp [hjS]
          rw [← hm1, ← hm2, heq]
        cases hy1 : y₁ j <;> cases hy2 : y₂ j <;> simp [hy1, hy2] at hiff ⊢
    · intro T hT
      dsimp only [sub] at hT
      obtain ⟨hTsub, hTcard⟩ := Finset.mem_powersetCard.mp hT
      have hdisj : Disjoint T S := by
        rw [Finset.disjoint_left]
        intro j hjT hjS
        exact (Finset.mem_sdiff.mp (hTsub hjT)).2 hjS
      let y : Cube k := fun j => decide (j ∈ T ∪ S)
      have hsupp : (Finset.univ.filter fun j => y j = true) = T ∪ S := by
        ext j; simp [y]
      refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · unfold hammingWeight
        rw [hsupp, Finset.card_union_of_disjoint hdisj, hTcard]
        omega
      · intro j hjS; simp [y, hjS]
      · rw [hsupp, Finset.union_sdiff_cancel_right hdisj]
  · rw [ite_eq_right hSm]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y _ ⟨hwt, hall⟩
    have hsub : S ⊆ Finset.univ.filter fun j => y j = true := fun j hj =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hall j hj⟩
    have hle : S.card ≤ hammingWeight y := Finset.card_le_card hsub
    omega

private theorem card_slice {k m : ℕ} :
    (Finset.univ.filter fun y : Cube k => hammingWeight y = m).card = Nat.choose k m := by
  have h := card_slice_contains (k := k) ∅ m
  simp only [Finset.card_empty, Nat.zero_le, ↓reduceIte, Nat.sub_zero, Finset.notMem_empty,
    IsEmpty.forall_iff, implies_true, and_true] at h
  exact h

/-- **Nisan–Szegedy (1994) Block-Sensitivity vs. Exact Real Degree (`blockSensitivity_le_two_mul_deg_sq`):**
For EVERY Boolean function `f : Cube n → Bool`,
**`blockSensitivity f ≤ 2 * (exactRealDeg f) ^ 2`**. -/
theorem blockSensitivity_le_two_mul_deg_sq {n : ℕ} (f : Cube n → Bool) :
    blockSensitivity f ≤ 2 * (exactRealDeg f) ^ 2 := by
  obtain ⟨x, hx⟩ := exists_point_eq_blockSensitivity f
  obtain ⟨ℱ, hℱ, hℱcard⟩ := exists_max_disjointSensitiveFamily f x
  set k : ℕ := blockSensitivity f
  set d : ℕ := exactRealDeg f
  have hcard : ℱ.card = k := hℱcard.trans hx
  by_cases hk0 : k = 0
  · simp [hk0]
  -- Step 1: Index the `k` disjoint sensitive blocks via `e : Fin k ≃ ℱ`
  let e : Fin k ≃ ℱ := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
  let blk : Fin k → Finset (Fin n) := fun j => (e j).1
  have hblk_sens : ∀ j : Fin k, IsSensitiveBlock f x (blk j) := fun j => hℱ.1 (e j).1 (e j).2
  have hblk_disj : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → Disjoint (blk j₁) (blk j₂) := fun j₁ j₂ hne =>
    hℱ.2 (e j₁).2 (e j₂).2 (fun h => hne (e.injective (Subtype.ext h)))
  -- Define the block-restricted Boolean function `F : Cube k → ℝ` with `F(0) = 1`, `F(e_j) = -1`
  let liftCube : Cube k → Cube n := fun y i =>
    if ∃ j : Fin k, i ∈ blk j ∧ y j = true then !(x i) else x i
  have hlift_zero : liftCube (fun _ => false) = x := by
    funext i; simp [liftCube]
  have hlift_single : ∀ j : Fin k,
      liftCube (fun j' => decide (j' = j)) = flipBlock (blk j) x := by
    intro j; funext i
    by_cases hi : i ∈ blk j
    · simp [liftCube, flipBlock, hi]
    · simp [liftCube, flipBlock, hi]
  let s0 : ℝ := boolSign (f x)
  have hs0_sq : s0 * s0 = 1 := by rcases boolSign_cases (f x) with h | h <;> simp [s0, h]
  let F : Cube k → ℝ := fun y => s0 * boolSign (f (liftCube y))
  have hF0 : F (fun _ => false) = 1 := by
    dsimp only [F]
    rw [hlift_zero]
    exact hs0_sq
  have hF1 : ∀ j : Fin k, F (fun j' => decide (j' = j)) = -1 := by
    intro j
    simp only [F, hlift_single]
    have hne : boolSign (f (flipBlock (blk j) x)) ≠ boolSign (f x) :=
      (boolSign_ne_iff _ _).mpr (hblk_sens j).2
    rcases boolSign_cases (f x) with h1 | h1 <;>
    rcases boolSign_cases (f (flipBlock (blk j) x)) with h2 | h2 <;>
      simp [s0, h1, h2] at hne ⊢
  have hF_abs : ∀ y : Cube k, |F y| = 1 := fun y => by
    dsimp only [F]; rw [abs_mul]
    rcases boolSign_cases (f x) with h1 | h1 <;>
    rcases boolSign_cases (f (liftCube y)) with h2 | h2 <;> simp [s0, h1, h2]
  -- Step 2: Pull back `fourierPoly (boolSign ∘ f)` to a multilinear `{0, 1}` polynomial on `Cube k`
  -- of degree `≤ d`!
  -- First, for each coordinate `i : Fin n`, `cubeCoord (liftCube y) i` is affine in `z_j ∈ {0, 1}`!
  classical
  let sub : Fin n → MvPolynomial (Fin k) ℝ := fun i =>
    if h : ∃ j : Fin k, i ∈ blk j then
      MvPolynomial.C (cubeCoord x i) * (1 - 2 * MvPolynomial.X h.choose)
    else
      MvPolynomial.C (cubeCoord x i)
  have hsub_deg : ∀ i : Fin n, (sub i).totalDegree ≤ 1 := by
    intro i; dsimp only [sub]
    split_ifs with h
    · have h12 : ((1 : MvPolynomial (Fin k) ℝ) - 2 * MvPolynomial.X h.choose).totalDegree ≤ 1 := by
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
        have h2 : (2 : MvPolynomial (Fin k) ℝ).totalDegree = 0 := by
          rw [← map_ofNat (MvPolynomial.C : ℝ →+* MvPolynomial (Fin k) ℝ) 2, MvPolynomial.totalDegree_C]
        exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [h2])
      exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, zero_add]; exact h12)
    · simp
  have hsub_eval : ∀ (y : Cube k) (i : Fin n),
      (sub i).eval (fun j => if y j then (1 : ℝ) else 0) = cubeCoord (liftCube y) i := by
    intro y i
    dsimp only [sub]
    by_cases h : ∃ j : Fin k, i ∈ blk j
    · rw [dite_eq_left h]
      set j0 : Fin k := h.choose
      have hj0 : i ∈ blk j0 := h.choose_spec
      have huniq : ∀ j : Fin k, i ∈ blk j → j = j0 := fun j hj => by
        by_contra hne
        exact Finset.disjoint_left.mp (hblk_disj j j0 hne) hj hj0
      simp only [map_mul, map_sub, map_one, map_ofNat, MvPolynomial.eval_C, MvPolynomial.eval_X]
      cases hyj : y j0
      · have hno : ¬ ∃ j : Fin k, i ∈ blk j ∧ y j = true := by
          rintro ⟨j, hj, hy⟩; rw [huniq j hj, hyj] at hy; exact Bool.noConfusion hy
        have hlift_i : liftCube y i = x i := by simp [liftCube, hno]
        simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, sub_zero, mul_one, cubeCoord, hlift_i]
      · have hex : ∃ j : Fin k, i ∈ blk j ∧ y j = true := ⟨j0, hj0, hyj⟩
        have hlift_i : liftCube y i = !(x i) := by simp [liftCube, hex]
        simp only [↓reduceIte, mul_one, cubeCoord, hlift_i]
        cases x i <;> norm_num
    · rw [dite_eq_right h]
      have hno : ¬ ∃ j : Fin k, i ∈ blk j ∧ y j = true := fun ⟨j, hj, _⟩ => h ⟨j, hj⟩
      have hlift_i : liftCube y i = x i := by simp [liftCube, hno]
      simp [cubeCoord, hlift_i]
  let Q0 : MvPolynomial (Fin k) ℝ :=
    MvPolynomial.C s0 * MvPolynomial.eval₂ MvPolynomial.C sub (fourierPoly (boolSign ∘ f))
  have hQ0_deg : Q0.totalDegree ≤ d := by
    have hev2_deg : ∀ P : MvPolynomial (Fin n) ℝ,
        (MvPolynomial.eval₂ MvPolynomial.C sub P).totalDegree ≤ P.totalDegree := by
      intro P
      rw [MvPolynomial.eval₂_eq']
      refine totalDegree_sum_le _ _ _ fun m hm => ?_
      have hprod_eq : (∏ i : Fin n, sub i ^ m i) = ∏ i ∈ m.support, sub i ^ m i := by
        symm
        refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
        rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
      rw [hprod_eq]
      have hmon : (MvPolynomial.C (P.coeff m) * ∏ i ∈ m.support, sub i ^ m i).totalDegree ≤
          m.sum (fun _ e => e) := by
        calc _ ≤ (MvPolynomial.C (P.coeff m)).totalDegree + (∏ i ∈ m.support, sub i ^ m i).totalDegree :=
                MvPolynomial.totalDegree_mul _ _
          _ ≤ ∑ i ∈ m.support, (sub i ^ m i).totalDegree := by
                rw [MvPolynomial.totalDegree_C, zero_add]; exact totalDegree_prod_le _ _
          _ ≤ ∑ i ∈ m.support, m i := by
                refine Finset.sum_le_sum fun i _ => ?_
                calc (sub i ^ m i).totalDegree ≤ m i * (sub i).totalDegree := MvPolynomial.totalDegree_pow _ _
                  _ ≤ m i * 1 := Nat.mul_le_mul_left _ (hsub_deg i)
                  _ = m i := mul_one _
          _ = m.sum (fun _ e => e) := rfl
      exact hmon.trans (MvPolynomial.le_totalDegree hm)
    calc Q0.totalDegree
        ≤ (MvPolynomial.C s0).totalDegree + (MvPolynomial.eval₂ MvPolynomial.C sub (fourierPoly (boolSign ∘ f))).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
      _ ≤ (fourierPoly (boolSign ∘ f)).totalDegree := by
            rw [MvPolynomial.totalDegree_C, zero_add]; exact hev2_deg _
      _ ≤ d := fourierPoly_totalDegree_le f
  have hQ0_eval : ∀ y : Cube k, Q0.eval (fun j => if y j then (1 : ℝ) else 0) = F y := by
    intro y
    dsimp only [Q0, F]
    rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_eval₂]
    have hcomp : (MvPolynomial.eval fun j => if y j then (1 : ℝ) else 0).comp MvPolynomial.C =
        RingHom.id ℝ := by ext; simp
    rw [hcomp]
    have hfun : (fun i => (MvPolynomial.eval fun j => if y j then (1 : ℝ) else 0) (sub i)) =
        cubeCoord (liftCube y) := funext (hsub_eval y)
    rw [hfun]
    change s0 * (fourierPoly (boolSign ∘ f)).eval (cubeCoord (liftCube y)) = _
    rw [fourierPoly_eval]
    rfl
  -- Step 3: Multilinearize `Q0` on `{0, 1}^k` (`z_j^r = z_j` for `r ≥ 1`)
  -- So `F(y) = ∑_{S ⊆ Fin k, |S| ≤ d} c_S * (if ∀ j ∈ S, y j = true then 1 else 0)`!
  let coeff01 : Finset (Fin k) → ℝ := fun S =>
    ∑ m ∈ Q0.support, if m.support = S then Q0.coeff m else 0
  have hF_ml : ∀ y : Cube k,
      F y = ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun S => S.card ≤ d),
        coeff01 S * (if ∀ j ∈ S, y j = true then (1 : ℝ) else 0) := by
    intro y
    rw [← hQ0_eval y, MvPolynomial.eval_eq']
    have hmon01 : ∀ m : Fin k →₀ ℕ,
        (∏ j : Fin k, (if y j then (1 : ℝ) else 0) ^ m j) =
          if ∀ j ∈ m.support, y j = true then 1 else 0 := by
      intro m
      by_cases hall : ∀ j ∈ m.support, y j = true
      · rw [ite_eq_left hall]
        refine Finset.prod_eq_one fun j _ => ?_
        by_cases hm0 : m j = 0
        · simp [hm0]
        · have hj : j ∈ m.support := Finsupp.mem_support_iff.mpr hm0
          simp [hall j hj]
      · rw [ite_eq_right hall]
        push Not at hall
        obtain ⟨j, hj_supp, hj_f⟩ := hall
        have hm_pos : m j ≠ 0 := Finsupp.mem_support_iff.mp hj_supp
        have hj_eq : y j = false := Bool.eq_false_iff.mpr hj_f
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        simp [hj_eq, zero_pow hm_pos]
    simp_rw [hmon01]
    have hcard_le : ∀ m ∈ Q0.support, m.support.card ≤ d := by
      intro m hm
      have h1 : m.support.card ≤ m.sum (fun _ e => e) := by
        calc m.support.card = ∑ _j ∈ m.support, 1 := by simp
          _ ≤ ∑ j ∈ m.support, m j := Finset.sum_le_sum fun j hj =>
                Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
          _ = m.sum (fun _ e => e) := rfl
      exact h1.trans ((MvPolynomial.le_totalDegree hm).trans hQ0_deg)
    -- Re-group `∑ m ∈ Q0.support` by `S = m.support`
    dsimp only [coeff01]
    simp_rw [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmemS : m.support ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun S => S.card ≤ d) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard_le m hm⟩
    rw [Finset.sum_eq_single m.support]
    · simp
    · intro S _ hne; exact ite_eq_right (Ne.symm hne)
    · intro hnot; exact absurd hmemS hnot
  -- Step 4: Construct the Minsky–Papert symmetrized univariate polynomial `p : ℝ[X]` of degree `≤ d`!
  let fallPoly : ℕ → ℝ[X] := fun r => ∏ t ∈ Finset.range r, (Polynomial.X - Polynomial.C (t : ℝ))
  have hfall_deg : ∀ r : ℕ, (fallPoly r).natDegree ≤ r := by
    intro r; dsimp only [fallPoly]
    calc (∏ t ∈ Finset.range r, (Polynomial.X - Polynomial.C (t : ℝ))).natDegree
        ≤ ∑ t ∈ Finset.range r, (Polynomial.X - Polynomial.C (t : ℝ)).natDegree :=
            Polynomial.natDegree_prod_le _ _
      _ = r := by simp_rw [Polynomial.natDegree_X_sub_C]; simp
  have hfall_eval : ∀ (r m : ℕ), (fallPoly r).eval (m : ℝ) = (m.descFactorial r : ℝ) := by
    intro r m
    induction r with
    | zero => simp [fallPoly]
    | succ r ih =>
        dsimp only [fallPoly] at ih ⊢
        rw [Finset.prod_range_succ, Polynomial.eval_mul, ih, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C, Nat.descFactorial_succ]
        by_cases hrm : r ≤ m
        · rw [Nat.cast_mul, Nat.cast_sub hrm]; ring
        · have h0 : m.descFactorial r = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
          have h1 : m - r = 0 := by omega
          simp [h0, h1]
  let p : ℝ[X] :=
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun S => S.card ≤ d),
      Polynomial.C (coeff01 S / (k.descFactorial S.card : ℝ)) * fallPoly S.card
  have hp_deg : p.natDegree ≤ d := by
    dsimp only [p]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun S hS => ?_
    have hSd : S.card ≤ d := (Finset.mem_filter.mp hS).2
    exact (Polynomial.natDegree_C_mul_le _ _).trans ((hfall_deg S.card).trans hSd)
  -- Step 5: Prove `p(m) = (1 / C(k, m)) * ∑_{weight y = m} F(y)` for every `m ≤ k`!
  have hp_slice : ∀ m : ℕ, m ≤ k →
      p.eval (m : ℝ) =
        (∑ y ∈ Finset.univ.filter (fun y : Cube k => hammingWeight y = m), F y) / (Nat.choose k m : ℝ) := by
    intro m hm
    have hch_ne : (Nat.choose k m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hm))
    rw [eq_div_iff hch_ne]
    simp_rw [hF_ml]
    rw [Finset.sum_comm]
    dsimp only [p]
    rw [Polynomial.eval_finsetSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hSk : S.card ≤ k := (Finset.card_le_univ S).trans (by simp)
    have hdesc_ne : (k.descFactorial S.card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.descFactorial_pos.mpr hSk))
    rw [Polynomial.eval_mul, Polynomial.eval_C, hfall_eval]
    have hcount :
        ∑ y ∈ Finset.univ.filter (fun y : Cube k => hammingWeight y = m),
          coeff01 S * (if ∀ j ∈ S, y j = true then (1 : ℝ) else 0) =
        coeff01 S * (if S.card ≤ m then (Nat.choose (k - S.card) (m - S.card) : ℝ) else 0) := by
      rw [← Finset.mul_sum]
      congr 1
      rw [← Finset.sum_filter, Finset.filter_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, card_slice_contains]
      split_ifs <;> simp
    rw [hcount]
    have hident := choose_sdiff_mul_descFactorial hSk hm
    by_cases hSm : S.card ≤ m
    · rw [ite_eq_left hSm] at hident ⊢
      field_simp [hdesc_ne]
      linear_combination -coeff01 S * hident
    · rw [ite_eq_right hSm, mul_zero]
      have hm0 : m.descFactorial S.card = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      simp [hm0]
  have hp0 : p.eval 0 = 1 := by
    have h := hp_slice 0 (Nat.zero_le k)
    have hslice0 : (Finset.univ.filter fun y : Cube k => hammingWeight y = 0) = {fun _ => false} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hwt
        have hemp : (Finset.univ.filter fun j : Fin k => y j = true) = ∅ :=
          Finset.card_eq_zero.mp hwt
        funext j
        have hnot : j ∉ Finset.univ.filter fun i : Fin k => y i = true := by rw [hemp]; simp
        exact Bool.eq_false_iff.mpr (by simpa using hnot)
      · rintro rfl; simp [hammingWeight]
    rw [show (0 : ℝ) = ((0 : ℕ) : ℝ) by norm_num, h, hslice0, Finset.sum_singleton, hF0]
    simp
  have hp1 : p.eval 1 = -1 := by
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have h := hp_slice 1 hk1
    have hslice1 :
        (Finset.univ.filter fun y : Cube k => hammingWeight y = 1) =
          Finset.univ.image (fun j : Fin k => fun j' : Fin k => decide (j' = j)) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hwt
        obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hwt
        refine ⟨j, funext fun j' => ?_⟩
        have hmem : j' ∈ Finset.univ.filter (fun i => y i = true) ↔ j' = j := by
          rw [hj, Finset.mem_singleton]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        by_cases hjj : j' = j
        · subst hjj; simp [hmem.mpr rfl]
        · simp [hjj, Bool.eq_false_iff.mpr (mt hmem.mp hjj)]
      · rintro ⟨j, rfl⟩
        unfold hammingWeight
        have hfilt : (Finset.univ.filter fun i : Fin k => decide (i = j) = true) = {j} := by
          ext i; simp
        rw [hfilt, Finset.card_singleton]
    have hinj : Function.Injective (fun j : Fin k => fun j' : Fin k => decide (j' = j)) := by
      intro j₁ j₂ heq
      have h1 := congrFun heq j₁
      simp at h1
      exact h1
    rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, h, hslice1, Finset.sum_image (fun _ _ _ _ h => hinj h)]
    simp_rw [hF1]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.choose_one_right]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
    field_simp [hk_ne]
    norm_num
  have hpbnd : ∀ m : ℕ, m ≤ k → |p.eval (m : ℝ)| ≤ 1 := by
    intro m hm
    rw [hp_slice m hm]
    have hch_pos : (0 : ℝ) < (Nat.choose k m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm)
    rw [abs_div, abs_of_pos hch_pos, div_le_one hch_pos]
    calc |∑ y ∈ Finset.univ.filter (fun y : Cube k => hammingWeight y = m), F y|
        ≤ ∑ y ∈ Finset.univ.filter (fun y : Cube k => hammingWeight y = m), |F y| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ _y ∈ Finset.univ.filter (fun y : Cube k => hammingWeight y = m), (1 : ℝ) :=
            Finset.sum_congr rfl fun y _ => hF_abs y
      _ = (Nat.choose k m : ℝ) := by simp [card_slice]
  -- Step 6: Invoke Ehlich–Zeller!
  exact ehlich_zeller_bound hp_deg hp0 hp1 hpbnd

/-! ### 4E. The Sensitivity Conjecture (Huang + Nisan–Szegedy + Nisan + Beals–Buhrman) -/

/-- **Sensitivity Theorem for Block Sensitivity (`sensitivity_conjecture_bs`):**
For EVERY Boolean function `f : Cube n → Bool`, **`bs(f) ≤ 2 * s(f) ^ 4`**. -/
theorem sensitivity_conjecture_bs {n : ℕ} (f : Cube n → Bool) :
    blockSensitivity f ≤ 2 * (maxSensitivity f) ^ 4 := by
  have h1 : blockSensitivity f ≤ 2 * (exactRealDeg f) ^ 2 := blockSensitivity_le_two_mul_deg_sq f
  have h2 : exactRealDeg f ≤ (maxSensitivity f) ^ 2 := (huang_sensitivity_ge_sqrt_degree f).1
  calc blockSensitivity f ≤ 2 * (exactRealDeg f) ^ 2 := h1
    _ ≤ 2 * ((maxSensitivity f) ^ 2) ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h2 2)
    _ = 2 * (maxSensitivity f) ^ 4 := by ring

/-- **Sensitivity Theorem for Certificate Complexity (`sensitivity_conjecture_cert`):**
For EVERY Boolean function `f : Cube n → Bool`, **`C(f) ≤ 2 * s(f) ^ 5`**. -/
theorem sensitivity_conjecture_cert {n : ℕ} (f : Cube n → Bool) :
    certComplexity f ≤ 2 * (maxSensitivity f) ^ 5 := by
  calc certComplexity f ≤ maxSensitivity f * blockSensitivity f := certComplexity_le_s_mul_bs f
    _ ≤ maxSensitivity f * (2 * (maxSensitivity f) ^ 4) :=
        Nat.mul_le_mul_left _ (sensitivity_conjecture_bs f)
    _ = 2 * (maxSensitivity f) ^ 5 := by ring

/-- **Sensitivity Theorem for Decision-Tree Depth (`sensitivity_conjecture_dtDepth`):**
For EVERY Boolean function `f : Cube n → Bool`, **`D(f) ≤ 4 * s(f) ^ 9`**. -/
theorem sensitivity_conjecture_dtDepth {n : ℕ} (f : Cube n → Bool) :
    dtDepth f ≤ 4 * (maxSensitivity f) ^ 9 := by
  calc dtDepth f ≤ certComplexity f * blockSensitivity f := dtDepth_le_C_mul_bs f
    _ ≤ (2 * (maxSensitivity f) ^ 5) * (2 * (maxSensitivity f) ^ 4) :=
        Nat.mul_le_mul (sensitivity_conjecture_cert f) (sensitivity_conjecture_bs f)
    _ = 4 * (maxSensitivity f) ^ 9 := by ring

/-- **`D(f) ≤ 8 * deg(f)^6`** (combining `D ≤ bs^3` and `bs ≤ 2 * deg^2`). -/
theorem dtDepth_le_eight_mul_deg_pow_six {n : ℕ} (f : Cube n → Bool) :
    dtDepth f ≤ 8 * (exactRealDeg f) ^ 6 := by
  calc dtDepth f ≤ (blockSensitivity f) ^ 3 := dtDepth_le_bs_cube f
    _ ≤ (2 * (exactRealDeg f) ^ 2) ^ 3 :=
        Nat.pow_le_pow_left (blockSensitivity_le_two_mul_deg_sq f) 3
    _ = 8 * (exactRealDeg f) ^ 6 := by ring

/-- **Complete Boolean Complexity-Measure Web Summary (`boolean_complexity_web`):**
Packages all fundamental polynomial equivalences among `s(f), bs(f), C(f), D(f), deg(f)`. -/
theorem boolean_complexity_web {n : ℕ} (f : Cube n → Bool) :
    maxSensitivity f ≤ blockSensitivity f ∧
    blockSensitivity f ≤ certComplexity f ∧
    certComplexity f ≤ dtDepth f ∧
    exactRealDeg f ≤ dtDepth f ∧
    exactRealDeg f ≤ (maxSensitivity f) ^ 2 ∧
    blockSensitivity f ≤ 2 * (exactRealDeg f) ^ 2 ∧
    certComplexity f ≤ maxSensitivity f * blockSensitivity f ∧
    dtDepth f ≤ certComplexity f * blockSensitivity f ∧
    blockSensitivity f ≤ 2 * (maxSensitivity f) ^ 4 ∧
    certComplexity f ≤ 2 * (maxSensitivity f) ^ 5 ∧
    dtDepth f ≤ 4 * (maxSensitivity f) ^ 9 :=
  ⟨maxSensitivity_le_blockSensitivity f,
   blockSensitivity_le_certComplexity f,
   certComplexity_le_dtDepth f,
   exactRealDeg_le_dtDepth f,
   (huang_sensitivity_ge_sqrt_degree f).1,
   blockSensitivity_le_two_mul_deg_sq f,
   certComplexity_le_s_mul_bs f,
   dtDepth_le_C_mul_bs f,
   sensitivity_conjecture_bs f,
   sensitivity_conjecture_cert f,
   sensitivity_conjecture_dtDepth f⟩

/-! ## Section 5: Concrete Bitcoin `secp256k1` Instantiations -/

/-! ### 5A. Concrete 256-Bit `secp256k1` Curve Membership (`isValidSecpXBool`) -/

/-- **Concrete `secp256k1` Curve Membership Maximum Sensitivity Floor (`172 ≤ s`):** -/
theorem secp256k1_isValidSecpX_maxSensitivity_ge_172 :
    172 ≤ maxSensitivity isValidSecpXBool := by
  obtain ⟨_, _, h172⟩ := secp256k1_isValidSecpX_point_sensitivity_ge_172
  have hsub :
      (Finset.univ.filter fun j : Fin 256 =>
        decodeNat (PTFSensitivityFloor.flip j (encodeNat 256 10144602)) < Secp256k1.p ∧
        isValidSecpXBool (PTFSensitivityFloor.flip j (encodeNat 256 10144602)) ≠
          isValidSecpXBool (encodeNat 256 10144602)) ⊆
      sensitiveCoords isValidSecpXBool (encodeNat 256 10144602) := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.2⟩
  have hle : (Finset.univ.filter fun j : Fin 256 =>
      decodeNat (PTFSensitivityFloor.flip j (encodeNat 256 10144602)) < Secp256k1.p ∧
      isValidSecpXBool (PTFSensitivityFloor.flip j (encodeNat 256 10144602)) ≠
        isValidSecpXBool (encodeNat 256 10144602)).card ≤
      pointSensitivity isValidSecpXBool (encodeNat 256 10144602) :=
    Finset.card_le_card hsub
  exact h172.trans (hle.trans (pointSensitivity_le_maxSensitivity _ _))

/-- **Concrete `secp256k1` Curve Membership Block Sensitivity Floor (`172 ≤ bs`):** -/
theorem secp256k1_isValidSecpX_blockSensitivity_ge_172 :
    172 ≤ blockSensitivity isValidSecpXBool :=
  secp256k1_isValidSecpX_maxSensitivity_ge_172.trans (maxSensitivity_le_blockSensitivity _)

/-- **Concrete `secp256k1` Curve Membership Certificate Complexity Floor (`172 ≤ C`):** -/
theorem secp256k1_isValidSecpX_certComplexity_ge_172 :
    172 ≤ certComplexity isValidSecpXBool :=
  secp256k1_isValidSecpX_blockSensitivity_ge_172.trans (blockSensitivity_le_certComplexity _)

/-- **Concrete `secp256k1` Curve Membership Decision-Tree Depth Floor (`172 ≤ D`):** -/
theorem secp256k1_isValidSecpX_dtDepth_ge_172 :
    172 ≤ dtDepth isValidSecpXBool :=
  secp256k1_isValidSecpX_certComplexity_ge_172.trans (certComplexity_le_dtDepth _)

/-- Every deterministic `DecTree 256` testing Bitcoin `secp256k1` curve membership
(`y² = x³ + 7 (mod p)`) must have depth at least **`172`**. -/
theorem secp256k1_isValidSecpX_decTree_depth_ge_172 (t : DecTree 256)
    (ht : ∀ xb : Cube 256, t.eval xb = isValidSecpXBool xb) :
    172 ≤ t.depth :=
  secp256k1_isValidSecpX_dtDepth_ge_172.trans (dtDepth_le_of_decTree t ht)

/-- Direct degree-`≥ 6` floor on `exactRealDeg isValidSecpXBool` bridged from
`MAJ3HigherOrderPush.secp256k1_isValidSecpX_ptf_degree_ge_6`. -/
theorem secp256k1_isValidSecpX_exactRealDeg_ge_6_of_ptf :
    6 ≤ exactRealDeg isValidSecpXBool :=
  exactRealDeg_ge_of_intPTF_lower isValidSecpXBool secp256k1_isValidSecpX_ptf_degree_ge_6

/-- **Upgraded Exact Real Polynomial Degree Floor (`10 ≤ exactRealDeg isValidSecpXBool`):**
Combines `172 ≤ bs(isValidSecpXBool)` with Nisan–Szegedy's `bs(f) ≤ 2 * deg(f) ^ 2`
(`86 ≤ deg²` ⇒ `10 ≤ deg`), upgrading the `deg ≥ 6` PTF floor to **`deg ≥ 10`**! -/
theorem secp256k1_isValidSecpX_exactRealDeg_ge_10 :
    10 ≤ exactRealDeg isValidSecpXBool := by
  have hbs := secp256k1_isValidSecpX_blockSensitivity_ge_172
  have hns := blockSensitivity_le_two_mul_deg_sq isValidSecpXBool
  have hsq : 86 ≤ (exactRealDeg isValidSecpXBool) ^ 2 := by omega
  by_contra hlt
  have hle9 : exactRealDeg isValidSecpXBool ≤ 9 := by omega
  have hle81 : (exactRealDeg isValidSecpXBool) ^ 2 ≤ 81 := by
    calc (exactRealDeg isValidSecpXBool) ^ 2 ≤ 9 ^ 2 := Nat.pow_le_pow_left hle9 2
      _ = 81 := by decide
  omega

/-- Every real multivariate polynomial `P : MvPolynomial (Fin 256) ℝ` computing
`boolSign ∘ isValidSecpXBool` on `{-1, 1}^256` has total degree at least **`10`**. -/
theorem secp256k1_isValidSecpX_realPoly_degree_ge_10 (P : MvPolynomial (Fin 256) ℝ)
    (hP : ∀ xb : Cube 256, P.eval (cubeCoord xb) = boolSign (isValidSecpXBool xb)) :
    10 ≤ P.totalDegree :=
  secp256k1_isValidSecpX_exactRealDeg_ge_10.trans (exactRealDeg_le_of_poly_eval _ P hP)

/-! ### 5B. Concrete 257-Bit `secp256k1` `lsb(k)` & Full-Key `ValTree` Decision-Tree & Sensitivity Web -/

/-- **Concrete Single-Key `secp256k1` `lsb(k)` Exact Real Degree Floor (`3 ≤ deg`):**
Bridges `PTFFloor.secp256k1_lsb_ptf_degree_ge_3` onto ANY total Boolean extension
`f : Cube 257 → Bool` of `secp256k1` private-key `lsb(k)` on `Icc 1 (n - 1)`. -/
theorem secp256k1_lsb_exactRealDeg_ge_3 (f : Cube 257 → Bool)
    (hcomp : ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      f (encodeCompressedSecp k) = decide (k % 2 = 1)) :
    3 ≤ exactRealDeg f := by
  have hptf : 3 ≤ (intFourierPoly01 f).totalDegree :=
    secp256k1_lsb_ptf_degree_ge_3 (intFourierPoly01 f) 0 fun k hk => by
      rw [intFourierPoly01_evalPTF, hcomp k hk]
  exact hptf.trans (intFourierPoly01_totalDegree_le f)

/-- **Concrete Single-Key `secp256k1` `lsb(k)` Complete Measure-Web Floor:**
For EVERY total Boolean extension `f : Cube 257 → Bool` of `secp256k1` private-key `lsb(k)`:
- `3 ≤ exactRealDeg f` and `3 ≤ dtDepth f`,
- via Hao Huang's Sensitivity Theorem (`3 ≤ deg ≤ s²`): **`2 ≤ maxSensitivity f`**,
  **`2 ≤ blockSensitivity f`**, and **`2 ≤ certComplexity f`**. -/
theorem secp256k1_lsb_sensitivity_web (f : Cube 257 → Bool)
    (hcomp : ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      f (encodeCompressedSecp k) = decide (k % 2 = 1)) :
    2 ≤ maxSensitivity f ∧
    2 ≤ blockSensitivity f ∧
    2 ≤ certComplexity f ∧
    3 ≤ dtDepth f ∧
    3 ≤ exactRealDeg f := by
  have hdeg : 3 ≤ exactRealDeg f := secp256k1_lsb_exactRealDeg_ge_3 f hcomp
  have hdt : 3 ≤ dtDepth f := hdeg.trans (exactRealDeg_le_dtDepth f)
  have hhuang : 3 ≤ (maxSensitivity f) ^ 2 := hdeg.trans (huang_sensitivity_ge_sqrt_degree f).1
  have hs : 2 ≤ maxSensitivity f := by
    by_contra hlt
    have hle1 : maxSensitivity f ≤ 1 := by omega
    have hsq : (maxSensitivity f) ^ 2 ≤ 1 := by
      calc (maxSensitivity f) ^ 2 ≤ 1 ^ 2 := Nat.pow_le_pow_left hle1 2
        _ = 1 := by decide
    omega
  have hbs : 2 ≤ blockSensitivity f := hs.trans (maxSensitivity_le_blockSensitivity f)
  have hC : 2 ≤ certComplexity f := hbs.trans (blockSensitivity_le_certComplexity f)
  exact ⟨hs, hbs, hC, hdt, hdeg⟩

/-- **General Sensitivity-Theorem Inversion at Depth `≥ 256`:**
Any Boolean function `f : Cube n → Bool` with `256 ≤ dtDepth f` automatically satisfies
`2 ≤ maxSensitivity f` (via `D ≤ 4 s^9`), `7 ≤ blockSensitivity f` (via `D ≤ bs^3`),
`7 ≤ certComplexity f`, and `2 ≤ exactRealDeg f` (via `D ≤ 8 deg^6`). -/
theorem sensitivity_web_of_dtDepth_ge_256 {n : ℕ} (f : Cube n → Bool) (hdt : 256 ≤ dtDepth f) :
    2 ≤ maxSensitivity f ∧
    7 ≤ blockSensitivity f ∧
    7 ≤ certComplexity f ∧
    2 ≤ exactRealDeg f := by
  have hs : 2 ≤ maxSensitivity f := by
    have h := hdt.trans (sensitivity_conjecture_dtDepth f)
    by_contra hlt
    have hle1 : maxSensitivity f ≤ 1 := by omega
    have hpow : (maxSensitivity f) ^ 9 ≤ 1 := by
      calc (maxSensitivity f) ^ 9 ≤ 1 ^ 9 := Nat.pow_le_pow_left hle1 9
        _ = 1 := by decide
    omega
  have hbs : 7 ≤ blockSensitivity f := by
    have h := hdt.trans (dtDepth_le_bs_cube f)
    by_contra hlt
    have hle6 : blockSensitivity f ≤ 6 := by omega
    have hpow : (blockSensitivity f) ^ 3 ≤ 216 := by
      calc (blockSensitivity f) ^ 3 ≤ 6 ^ 3 := Nat.pow_le_pow_left hle6 3
        _ = 216 := by decide
    omega
  have hC : 7 ≤ certComplexity f := hbs.trans (blockSensitivity_le_certComplexity f)
  have hdeg : 2 ≤ exactRealDeg f := by
    have h := hdt.trans (dtDepth_le_eight_mul_deg_pow_six f)
    by_contra hlt
    have hle1 : exactRealDeg f ≤ 1 := by omega
    have hpow : (exactRealDeg f) ^ 6 ≤ 1 := by
      calc (exactRealDeg f) ^ 6 ≤ 1 ^ 6 := Nat.pow_le_pow_left hle1 6
        _ = 1 := by decide
    omega
  exact ⟨hs, hbs, hC, hdeg⟩

/-- Sequence a Boolean `DecTree` into a `ValTree` continuation. -/
def bindDecValTree {n : ℕ} {Out : Type} : DecTree n → (Bool → ValTree n Out) → ValTree n Out
  | .leaf b, k => k b
  | .branch v lo hi, k => .branch v (bindDecValTree lo k) (bindDecValTree hi k)

private theorem bindDecValTree_eval {n : ℕ} {Out : Type} (t : DecTree n) (k : Bool → ValTree n Out)
    (x : Cube n) : (bindDecValTree t k).eval x = (k (t.eval x)).eval x := by
  induction t with
  | leaf b => rfl
  | branch v lo hi ihl ihr =>
      simp only [bindDecValTree, ValTree.eval, DecTree.eval]
      split_ifs <;> [exact ihr; exact ihl]

private theorem bindDecValTree_depth_le {n : ℕ} {Out : Type} (t : DecTree n)
    (k : Bool → ValTree n Out) (D : ℕ) (hD : ∀ b, (k b).depth ≤ D) :
    (bindDecValTree t k).depth ≤ t.depth + D := by
  induction t with
  | leaf b => simp [bindDecValTree, DecTree.depth, hD b]
  | branch v lo hi ihl ihr =>
      simp only [bindDecValTree, ValTree.depth, DecTree.depth]
      omega

/-- Compose a list of single-bit `DecTree 257`s into a single `ValTree 257 ℕ` assembling the
corresponding binary integer. -/
def composeBitTrees (ts : Fin 256 → DecTree 257) : List (Fin 256) → ℕ → ValTree 257 ℕ
  | [], acc => .leaf acc
  | j :: js, acc =>
      bindDecValTree (ts j) fun b =>
        composeBitTrees ts js (if b then acc + 2 ^ j.val else acc)

private theorem composeBitTrees_depth_le (ts : Fin 256 → DecTree 257) (L : List (Fin 256)) (acc : ℕ) :
    (composeBitTrees ts L acc).depth ≤ (L.map fun j => (ts j).depth).sum := by
  induction L generalizing acc with
  | nil => simp [composeBitTrees, ValTree.depth]
  | cons j js ih =>
      simp only [composeBitTrees, List.map_cons, List.sum_cons]
      exact bindDecValTree_depth_le (ts j) _ _ fun b => ih _

private theorem composeBitTrees_eval (ts : Fin 256 → DecTree 257) (L : List (Fin 256))
    (acc : ℕ) (x : Cube 257) :
    (composeBitTrees ts L acc).eval x =
      acc + (L.map fun j => if (ts j).eval x then 2 ^ j.val else 0).sum := by
  induction L generalizing acc with
  | nil => simp [composeBitTrees, ValTree.eval]
  | cons j js ih =>
      simp only [composeBitTrees, bindDecValTree_eval, ih, List.map_cons, List.sum_cons]
      cases (ts j).eval x
      · simp
      · simp; omega

/-- **Full-Key Compressed `secp256k1` Bit-Family Decision-Tree & Sensitivity Floor
(`secp256k1_fullKey_bit_sensitivity_web`):**
Bridging `AC0Floor.secp256k1_compressed_tree_depth_ge_256` onto any 256 Boolean bit-functions
`bits : Fin 256 → Cube 257 → Bool` recovering all 256 bits of private key `k` on `Icc 1 (n - 1)`:
- `256 ≤ ∑ j : Fin 256, dtDepth (bits j)`,
- `256 ≤ ∑ j : Fin 256, (blockSensitivity (bits j)) ^ 3`,
- `256 ≤ 4 * ∑ j : Fin 256, (maxSensitivity (bits j)) ^ 9`. -/
theorem secp256k1_fullKey_bit_sensitivity_web (bits : Fin 256 → Cube 257 → Bool)
    (hcomp : ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1), ∀ j : Fin 256,
      bits j (encodeCompressedSecp k) = k.testBit j.val) :
    256 ≤ (∑ j : Fin 256, dtDepth (bits j)) ∧
    256 ≤ (∑ j : Fin 256, (blockSensitivity (bits j)) ^ 3) ∧
    256 ≤ 4 * (∑ j : Fin 256, (maxSensitivity (bits j)) ^ 9) := by
  let ts : Fin 256 → DecTree 257 := fun j => (exists_opt_decTree (bits j)).choose
  have hts_depth : ∀ j : Fin 256, (ts j).depth = dtDepth (bits j) :=
    fun j => (exists_opt_decTree (bits j)).choose_spec.1
  have hts_eval : ∀ j : Fin 256, ∀ x : Cube 257, (ts j).eval x = bits j x :=
    fun j => (exists_opt_decTree (bits j)).choose_spec.2
  let T : ValTree 257 ℕ := composeBitTrees ts (List.finRange 256) 0
  have hT_comp : ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1), T.eval (encodeCompressedSecp k) = k := by
    intro k hk
    dsimp only [T]
    rw [composeBitTrees_eval, zero_add]
    have hsum_eq :
        ((List.finRange 256).map fun j =>
          if (ts j).eval (encodeCompressedSecp k) then 2 ^ j.val else 0).sum =
        decodeNat (encodeNat 256 k) := by
      unfold decodeNat encodeNat
      have hfin : ∑ j : Fin 256, (if k.testBit j.val then 2 ^ j.val else 0) =
          ((List.finRange 256).map fun j => if k.testBit j.val then 2 ^ j.val else 0).sum := by
        rw [← Fin.sum_univ_def]
      rw [hfin]
      exact congrArg List.sum (List.map_congr_left fun j _ => by rw [hts_eval j, hcomp k hk j])
    rw [hsum_eq]
    have hkn : k < Secp256k1.n := by
      have := (Finset.mem_Icc.mp hk).2
      have hpos : 1 ≤ Secp256k1.n := by decide
      omega
    exact decodeNat_encodeNat 256 k (lt_trans hkn Secp256k1.n_bit_bounds.2)
  have hT_ge : 256 ≤ T.depth := secp256k1_compressed_tree_depth_ge_256 T hT_comp
  have hT_le : T.depth ≤ ∑ j : Fin 256, dtDepth (bits j) := by
    calc T.depth ≤ ((List.finRange 256).map fun j => (ts j).depth).sum :=
          composeBitTrees_depth_le ts (List.finRange 256) 0
      _ = ∑ j : Fin 256, (ts j).depth := (Fin.sum_univ_def _).symm
      _ = ∑ j : Fin 256, dtDepth (bits j) := Finset.sum_congr rfl fun j _ => hts_depth j
  have hdt_sum : 256 ≤ ∑ j : Fin 256, dtDepth (bits j) := hT_ge.trans hT_le
  have hbs_sum : 256 ≤ ∑ j : Fin 256, (blockSensitivity (bits j)) ^ 3 :=
    hdt_sum.trans (Finset.sum_le_sum fun j _ => dtDepth_le_bs_cube (bits j))
  have hs_sum : 256 ≤ 4 * ∑ j : Fin 256, (maxSensitivity (bits j)) ^ 9 := by
    rw [Finset.mul_sum]
    exact hdt_sum.trans (Finset.sum_le_sum fun j _ => sensitivity_conjecture_dtDepth (bits j))
  exact ⟨hdt_sum, hbs_sum, hs_sum⟩

/-! ### 5C. Multi-Point `secp256k1` Summation (`secp256k1_iterAdd`) & Exact `Parity m` Web -/

private theorem parityFn_eq_hammingWeight_mod_two {m : ℕ} (x : Cube m) :
    parityFn m x = decide (hammingWeight x % 2 = 1) := by
  unfold parityFn hammingWeight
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
  rw [hgo (List.finRange m) false]
  have hcnt : ((List.finRange m).countP fun i => x i) =
      (Finset.univ.filter fun i : Fin m => x i = true).card := by
    rw [List.countP_eq_length_filter]
    have hnod : ((List.finRange m).filter fun i => x i).Nodup :=
      (List.nodup_finRange m).filter _
    rw [← List.toFinset_card_of_nodup hnod]
    congr 1; ext i; simp
  simp [hcnt]

private theorem boolSign_parityFn {m : ℕ} (x : Cube m) :
    boolSign (parityFn m x) = -paritySign x := by
  rw [parityFn_eq_hammingWeight_mod_two]
  unfold paritySign
  rcases Nat.even_or_odd (hammingWeight x) with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hmod : hammingWeight x % 2 = 0 := by omega
    rw [hmod]
    have hev : Even (hammingWeight x) := ⟨k, hk⟩
    rw [hev.neg_one_pow]; simp [boolSign]
  · have hmod : hammingWeight x % 2 = 1 := by omega
    rw [hmod]
    have hodd : Odd (hammingWeight x) := ⟨k, hk⟩
    rw [hodd.neg_one_pow]; simp [boolSign]

/-- **Exact Simultaneous Equality Across All Five Complexity Measures for `Parity m`:**
`s = bs = C = D = deg = m`. -/
theorem parityFn_exact_web (m : ℕ) :
    maxSensitivity (parityFn m) = m ∧
    blockSensitivity (parityFn m) = m ∧
    certComplexity (parityFn m) = m ∧
    dtDepth (parityFn m) = m ∧
    exactRealDeg (parityFn m) = m := by
  have hflip : ∀ (i : Fin m) (x : Cube m), parityFn m (flipBit i x) ≠ parityFn m x := by
    intro i x
    rw [← boolSign_ne_iff, boolSign_parityFn, boolSign_parityFn, paritySign_flip]
    rcases paritySign_cases x with h | h <;> simp [h] <;> norm_num
  have hs_ge : m ≤ maxSensitivity (parityFn m) := by
    have hpt : pointSensitivity (parityFn m) (fun _ => false) = m := by
      unfold pointSensitivity sensitiveCoords
      have huniv : (Finset.univ.filter fun i : Fin m =>
          parityFn m (flipBit i fun _ => false) ≠ parityFn m (fun _ => false)) = Finset.univ := by
        ext i; simp [hflip i]
      rw [huniv, Finset.card_univ, Fintype.card_fin]
    calc m = pointSensitivity (parityFn m) (fun _ => false) := hpt.symm
      _ ≤ maxSensitivity (parityFn m) := pointSensitivity_le_maxSensitivity (parityFn m) (fun _ => false)
  have hs_eq : maxSensitivity (parityFn m) = m := le_antisymm (maxSensitivity_le_n _) hs_ge
  have hbs_eq : blockSensitivity (parityFn m) = m := by
    have hle : blockSensitivity (parityFn m) ≤ m :=
      (blockSensitivity_le_certComplexity _).trans (certComplexity_le_n _)
    have hge : m ≤ blockSensitivity (parityFn m) :=
      calc m = maxSensitivity (parityFn m) := hs_eq.symm
        _ ≤ blockSensitivity (parityFn m) := maxSensitivity_le_blockSensitivity (parityFn m)
    exact le_antisymm hle hge
  have hC_eq : certComplexity (parityFn m) = m := by
    have hge : m ≤ certComplexity (parityFn m) :=
      calc m = blockSensitivity (parityFn m) := hbs_eq.symm
        _ ≤ certComplexity (parityFn m) := blockSensitivity_le_certComplexity (parityFn m)
    exact le_antisymm (certComplexity_le_n _) hge
  have hD_eq : dtDepth (parityFn m) = m := by
    have hge : m ≤ dtDepth (parityFn m) :=
      calc m = certComplexity (parityFn m) := hC_eq.symm
        _ ≤ dtDepth (parityFn m) := certComplexity_le_dtDepth (parityFn m)
    exact le_antisymm (dtDepth_le_n _) hge
  have hdeg_eq : exactRealDeg (parityFn m) = m := by
    have hcoeff_ne : fourierCoeff (boolSign ∘ parityFn m) Finset.univ ≠ 0 := by
      unfold fourierCoeff
      have hwalsh : ∀ x : Cube m, walsh Finset.univ x = (-1 : ℝ) ^ m * paritySign x := by
        intro x
        unfold walsh
        have hcoord : ∀ j : Fin m, cubeCoord x j = -((-1 : ℝ) ^ (if x j = true then 1 else 0)) := by
          intro j; cases hxj : x j <;> simp [cubeCoord, hxj]
        simp_rw [hcoord, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
        congr 1
        rw [Finset.prod_pow_eq_pow_sum]
        unfold paritySign hammingWeight
        congr 1; rw [Finset.card_filter]
      have hterm : ∀ x : Cube m, (boolSign ∘ parityFn m) x * walsh Finset.univ x = -((-1 : ℝ) ^ m) := by
        intro x
        simp only [Function.comp_apply, boolSign_parityFn, hwalsh]
        have hsq := paritySign_sq x
        calc -paritySign x * ((-1 : ℝ) ^ m * paritySign x)
            = -((-1 : ℝ) ^ m) * (paritySign x * paritySign x) := by ring
          _ = -((-1 : ℝ) ^ m) := by rw [hsq, mul_one]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, card_cube, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat]
      have h2m : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
      rw [mul_div_cancel_left₀ _ h2m]
      exact neg_ne_zero.mpr (pow_ne_zero m (by norm_num))
    have hge : m ≤ exactRealDeg (parityFn m) := by
      have hmem : (Finset.univ : Finset (Fin m)) ∈
          Finset.univ.filter (fun S : Finset (Fin m) => fourierCoeff (boolSign ∘ parityFn m) S ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcoeff_ne⟩
      have h := Finset.le_sup (f := Finset.card) hmem
      simpa [exactRealDeg] using h
    exact le_antisymm (exactRealDeg_le_n _) hge
  exact ⟨hs_eq, hbs_eq, hC_eq, hD_eq, hdeg_eq⟩

/-- **Exact Simultaneous Five-Measure Equality for `m`-Point `secp256k1` Summation
(`secp256k1_iterAdd_exact_web`):**
*(Multi-point summation + discrete-log parity readout on `{0, G}` inputs, NOT single-point `ECDLP`.)*
For every `m < Secp256k1.n`, the Boolean function
`f_m(x) := decide (secpDlog (secpIterAdd m (fun i => bitToSecp (x i))) % 2 = 1)`
satisfies **`s = bs = C = D = exactRealDeg = m`** simultaneously across all five measures! -/
theorem secp256k1_iterAdd_exact_web {m : ℕ} (hm : m < Secp256k1.n) :
    let f : Cube m → Bool := fun x =>
      decide (secpDlog (secpIterAdd m (fun i => bitToSecp (x i))) % 2 = 1)
    maxSensitivity f = m ∧
    blockSensitivity f = m ∧
    certComplexity f = m ∧
    dtDepth f = m ∧
    exactRealDeg f = m := by
  intro f
  have hf_eq : f = parityFn m := by
    funext x
    dsimp only [f]
    rw [secpIterAdd_bitToSecp]
    have hcnt_lt : ((List.finRange m).countP fun i => x i) < Secp256k1.n :=
      lt_of_le_of_lt (le_trans List.countP_le_length (by simp)) hm
    rw [secpDlog_nsmul_gen hcnt_lt, parityFn_eq_hammingWeight_mod_two]
    have hcnt_eq : ((List.finRange m).countP fun i => x i) = hammingWeight x := by
      rw [List.countP_eq_length_filter]
      have hnod : ((List.finRange m).filter fun i => x i).Nodup :=
        (List.nodup_finRange m).filter _
      rw [← List.toFinset_card_of_nodup hnod]
      unfold hammingWeight
      exact congrArg Finset.card (by ext i; simp)
    rw [hcnt_eq]
  rw [hf_eq]
  exact parityFn_exact_web m

/-- **Compressed `m * 257`-Bit `secp256k1` Multi-Point Summation Complexity Web
(`secp256k1_compressed_iterAdd_web`):**
For EVERY `m < Secp256k1.n` and EVERY total Boolean function `f : Cube (m * 257) → Bool`
computing `dlog_G (P₁ + ... + P_m) % 2` on compressed tuples `encodeCompressedSecpTuple Ps`:
- `m ≤ blockSensitivity f`, `m ≤ certComplexity f`, `m ≤ dtDepth f`,
- `m ≤ exactRealDeg f`, and
- via **Hao Huang's Sensitivity Theorem**: **`m ≤ (maxSensitivity f) ^ 2`**
  (`√m ≤ maxSensitivity f`)! -/
theorem secp256k1_compressed_iterAdd_web {m : ℕ} (hm : m < Secp256k1.n)
    (f : Cube (m * 257) → Bool)
    (hcomp : ∀ Ps : Fin m → Secp256k1.Subgroup,
      f (encodeCompressedSecpTuple Ps) = decide (secpDlog (secpIterAdd m Ps) % 2 = 1)) :
    m ≤ blockSensitivity f ∧
    m ≤ certComplexity f ∧
    m ≤ dtDepth f ∧
    m ≤ exactRealDeg f ∧
    m ≤ (maxSensitivity f) ^ 2 ∧
    Real.sqrt (m : ℝ) ≤ (maxSensitivity f : ℝ) := by
  -- Pull back `f` along the `{0, G}` embedding `x : Cube m ↦ encodeCompressedSecpTuple (bitToSecp ∘ x)`
  have hzero_bits : encodeCompressedSecpTuple (fun _ : Fin m => (0 : Secp256k1.Subgroup)) =
      fun _ => false := by
    funext j
    simp [encodeCompressedSecpTuple, encodeCompressedSecpPoint]
  have henc1_ne : ∃ r : Fin 257, encodeCompressedSecp 1 r = true := by
    by_contra hall
    push Not at hall
    have heq : encodeCompressedSecpPoint Secp256k1.gen = encodeCompressedSecpPoint 0 := by
      funext r
      simp only [encodeCompressedSecpPoint, Secp256k1.gen_ne_zero, secpDlog_gen]
      exact Bool.eq_false_iff.mpr (hall r)
    exact Secp256k1.gen_ne_zero (encodeCompressedSecpPoint_injective heq)
  -- Block `B_k` flips the true bits of `encodeCompressedSecp 1` inside slot `k`
  let blk : Fin m → Finset (Fin (m * 257)) := fun k =>
    Finset.univ.filter fun j : Fin (m * 257) =>
      j.val / 257 = k.val ∧
      encodeCompressedSecp 1 ⟨j.val % 257, Nat.mod_lt _ (by decide)⟩ = true
  have hblk_ne : ∀ k : Fin m, (blk k).Nonempty := fun k => by
    obtain ⟨r, hr⟩ := henc1_ne
    refine ⟨⟨k.val * 257 + r.val, by have := k.isLt; have := r.isLt; omega⟩, ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · dsimp only; have := r.isLt; omega
    · have hmod : (k.val * 257 + r.val) % 257 = r.val := by have := r.isLt; omega
      simpa [hmod] using hr
  have hblk_disj : ∀ k₁ k₂ : Fin m, k₁ ≠ k₂ → Disjoint (blk k₁) (blk k₂) := by
    intro k₁ k₂ hne
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have h1 := (Finset.mem_filter.mp hj1).2.1
    have h2 := (Finset.mem_filter.mp hj2).2.1
    exact hne (Fin.ext (h1.symm.trans h2))
  have hflip_blk : ∀ k : Fin m,
      flipBlock (blk k) (fun _ => false) =
        encodeCompressedSecpTuple (fun i => bitToSecp (decide (i = k))) := by
    intro k; funext j
    unfold flipBlock encodeCompressedSecpTuple bitToSecp encodeCompressedSecpPoint
    by_cases hdiv : j.val / 257 = k.val
    · simp only [blk, Finset.mem_filter, Finset.mem_univ, true_and, hdiv, Bool.not_false,
        decide_true, ↓reduceIte, Secp256k1.gen_ne_zero, secpDlog_gen]
      cases encodeCompressedSecp 1 ⟨j.val % 257, Nat.mod_lt _ (by decide)⟩ <;> rfl
    · have hfin : (⟨j.val / 257, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin m) ≠ k :=
        fun h => hdiv (congrArg Fin.val h)
      have hdec : decide ((⟨j.val / 257, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin m) = k) = false :=
        decide_eq_false hfin
      simp only [blk, Finset.mem_filter, Finset.mem_univ, true_and, hdiv, false_and,
        ↓reduceIte, hdec, Bool.false_eq_true]
  have hpar_eq : ∀ x : Cube m,
      f (encodeCompressedSecpTuple (fun i => bitToSecp (x i))) = parityFn m x := by
    intro x
    rw [hcomp, secpIterAdd_bitToSecp]
    have hcnt_lt : ((List.finRange m).countP fun i => x i) < Secp256k1.n :=
      lt_of_le_of_lt (le_trans List.countP_le_length (by simp)) hm
    rw [secpDlog_nsmul_gen hcnt_lt, parityFn_eq_hammingWeight_mod_two]
    have hcnt_eq : ((List.finRange m).countP fun i => x i) = hammingWeight x := by
      rw [List.countP_eq_length_filter]
      have hnod : ((List.finRange m).filter fun i => x i).Nodup :=
        (List.nodup_finRange m).filter _
      rw [← List.toFinset_card_of_nodup hnod]
      unfold hammingWeight
      exact congrArg Finset.card (by ext i; simp)
    rw [hcnt_eq]
  -- 1. `m ≤ blockSensitivity f` via the `m` disjoint sensitive blocks at `fun _ => false`
  have hbs : m ≤ blockSensitivity f := by
    let ℱ : Finset (Finset (Fin (m * 257))) := Finset.univ.image blk
    have hinj_blk : Function.Injective blk := by
      intro k₁ k₂ heq
      by_contra hne
      obtain ⟨j, hj⟩ := hblk_ne k₁
      exact Finset.disjoint_left.mp (hblk_disj k₁ k₂ hne) hj (heq ▸ hj)
    have hℱ : IsDisjointSensitiveFamily f (fun _ => false) ℱ := by
      refine ⟨?_, ?_⟩
      · intro B hB
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hB
        refine ⟨hblk_ne k, ?_⟩
        have hfx0 : f (fun _ => false) = parityFn m (fun _ => false) := by
          rw [← hzero_bits]
          exact hpar_eq (fun _ => false)
        rw [hflip_blk k, hpar_eq, hfx0]
        rw [parityFn_eq_hammingWeight_mod_two, parityFn_eq_hammingWeight_mod_two]
        have hw1 : hammingWeight (fun i : Fin m => decide (i = k)) = 1 := by
          unfold hammingWeight
          have : (Finset.univ.filter fun i : Fin m => decide (i = k) = true) = {k} := by
            ext i; simp
          rw [this, Finset.card_singleton]
        have hw0 : hammingWeight (fun _ : Fin m => false) = 0 := by
          simp [hammingWeight]
        rw [hw1, hw0]; decide
      · intro A hA B hB hAB
        obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hA)
        obtain ⟨k₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hB)
        exact hblk_disj k₁ k₂ (fun h => hAB (by rw [h]))
    have hcard : ℱ.card = m := by
      dsimp only [ℱ]; rw [Finset.card_image_of_injective _ hinj_blk, Finset.card_univ, Fintype.card_fin]
    calc m = ℱ.card := hcard.symm
      _ ≤ blockSensitivityAt f (fun _ => false) := card_le_blockSensitivityAt hℱ
      _ ≤ blockSensitivity f := blockSensitivityAt_le_blockSensitivity _ _
  have hC : m ≤ certComplexity f := hbs.trans (blockSensitivity_le_certComplexity f)
  have hD : m ≤ dtDepth f := hC.trans (certComplexity_le_dtDepth f)
  -- 2. `m ≤ exactRealDeg f` by degree-preserving affine substitution into `fourierPoly (boolSign ∘ f)`
  have hdeg : m ≤ exactRealDeg f := by
    let sub : Fin (m * 257) → MvPolynomial (Fin m) ℝ := fun j =>
      if encodeCompressedSecp 1 ⟨j.val % 257, Nat.mod_lt _ (by decide)⟩ then
        MvPolynomial.X ⟨j.val / 257, Nat.div_lt_of_lt_mul (by omega)⟩
      else
        MvPolynomial.C (-1 : ℝ)
    have hsub_deg : ∀ j : Fin (m * 257), (sub j).totalDegree ≤ 1 := fun j => by
      dsimp only [sub]; split_ifs <;> simp
    let P' : MvPolynomial (Fin m) ℝ :=
      MvPolynomial.eval₂ MvPolynomial.C sub (fourierPoly (boolSign ∘ f))
    have hP'_deg : P'.totalDegree ≤ exactRealDeg f := by
      have hev2_deg : ∀ P : MvPolynomial (Fin (m * 257)) ℝ,
          (MvPolynomial.eval₂ MvPolynomial.C sub P).totalDegree ≤ P.totalDegree := by
        intro P
        rw [MvPolynomial.eval₂_eq']
        refine totalDegree_sum_le _ _ _ fun e he => ?_
        have hprod_eq : (∏ j : Fin (m * 257), sub j ^ e j) = ∏ j ∈ e.support, sub j ^ e j := by
          symm
          refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj => ?_
          rw [Finsupp.notMem_support_iff.mp hj, pow_zero]
        rw [hprod_eq]
        have hmon : (MvPolynomial.C (P.coeff e) * ∏ j ∈ e.support, sub j ^ e j).totalDegree ≤
            e.sum (fun _ k => k) := by
          calc _ ≤ (MvPolynomial.C (P.coeff e)).totalDegree + (∏ j ∈ e.support, sub j ^ e j).totalDegree :=
                  MvPolynomial.totalDegree_mul _ _
            _ ≤ ∑ j ∈ e.support, (sub j ^ e j).totalDegree := by
                  rw [MvPolynomial.totalDegree_C, zero_add]; exact totalDegree_prod_le _ _
            _ ≤ ∑ j ∈ e.support, e j := by
                  refine Finset.sum_le_sum fun j _ => ?_
                  calc (sub j ^ e j).totalDegree ≤ e j * (sub j).totalDegree := MvPolynomial.totalDegree_pow _ _
                    _ ≤ e j * 1 := Nat.mul_le_mul_left _ (hsub_deg j)
                    _ = e j := mul_one _
            _ = e.sum (fun _ k => k) := rfl
        exact hmon.trans (MvPolynomial.le_totalDegree he)
      exact (hev2_deg _).trans (fourierPoly_totalDegree_le f)
    have hP'_eval : ∀ x : Cube m, P'.eval (cubeCoord x) = boolSign (parityFn m x) := by
      intro x
      dsimp only [P']
      rw [MvPolynomial.eval_eval₂]
      have hcomp_id : (MvPolynomial.eval (cubeCoord x)).comp MvPolynomial.C = RingHom.id ℝ := by
        ext; simp
      rw [hcomp_id]
      have hfun : (fun j : Fin (m * 257) => (MvPolynomial.eval (cubeCoord x)) (sub j)) =
          cubeCoord (encodeCompressedSecpTuple (fun i => bitToSecp (x i))) := by
        funext j
        dsimp only [sub]
        unfold encodeCompressedSecpTuple bitToSecp encodeCompressedSecpPoint
        cases hxj : x ⟨j.val / 257, Nat.div_lt_of_lt_mul (by omega)⟩
        · by_cases hbit : encodeCompressedSecp 1 ⟨j.val % 257, Nat.mod_lt _ (by decide)⟩ = true
          · rw [ite_eq_left hbit, MvPolynomial.eval_X]
            simp only [hxj, Bool.false_eq_true, ↓reduceIte, cubeCoord]
          · rw [ite_eq_right hbit, MvPolynomial.eval_C]
            simp only [hxj, Bool.false_eq_true, ↓reduceIte, cubeCoord]
        · by_cases hbit : encodeCompressedSecp 1 ⟨j.val % 257, Nat.mod_lt _ (by decide)⟩ = true
          · rw [ite_eq_left hbit, MvPolynomial.eval_X]
            simp only [hxj, ↓reduceIte, Secp256k1.gen_ne_zero, secpDlog_gen, hbit, cubeCoord]
          · have hbf : encodeCompressedSecp 1 ⟨j.val % 257, Nat.mod_lt _ (by decide)⟩ = false :=
              Bool.eq_false_iff.mpr hbit
            rw [ite_eq_right hbit, MvPolynomial.eval_C]
            simp only [hxj, ↓reduceIte, Secp256k1.gen_ne_zero, secpDlog_gen, hbf,
              Bool.false_eq_true, cubeCoord]
      rw [hfun]
      change (fourierPoly (boolSign ∘ f)).eval _ = _
      rw [fourierPoly_eval]
      exact congrArg boolSign (hpar_eq x)
    have hpar_deg := (parityFn_exact_web m).2.2.2.2
    calc m = exactRealDeg (parityFn m) := hpar_deg.symm
      _ ≤ P'.totalDegree := exactRealDeg_le_of_poly_eval (parityFn m) P' hP'_eval
      _ ≤ exactRealDeg f := hP'_deg
  -- 3. `m ≤ (maxSensitivity f)^2` via Huang's Sensitivity Theorem!
  have hs_sq : m ≤ (maxSensitivity f) ^ 2 := hdeg.trans (huang_sensitivity_ge_sqrt_degree f).1
  have hs_sqrt : Real.sqrt (m : ℝ) ≤ (maxSensitivity f : ℝ) :=
    (Real.sqrt_le_sqrt (Nat.cast_le.mpr hdeg)).trans (huang_sensitivity_ge_sqrt_degree f).2
  exact ⟨hbs, hC, hD, hdeg, hs_sq, hs_sqrt⟩

end

end RhoFloor.DecisionTreeSpectralFloor
