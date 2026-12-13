module

public import RhoFloor.KikuchiAvoidFloor
public import RhoFloor.FormulaHittingFloor
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Direct Degree-2 (`QuadPrinter`) Valiant Matrix Rigidity, Ishai–Kushilevitz Degree-3 & `NC⁰_4` Perfect Randomized Encodings, and `Cslib` Tseitin Tableau Compilation

This module formalizes **Wave 25B** — attacking **Smuggler #4 (`Avoid` → Explicit Valiant Matrix
Rigidity & Hard Formulas)** via four self-contained, 100% kernel-verified pillars:

1. **Section 1 — Direct Degree-2 (`QuadPrinter`) Bilinear Matrix-Rank & Valiant Matrix-Rigidity
   Printers (Zero PRGs, Zero Tseitin Overhead):**
   * Constructs the direct bilinear rank-`r` printer `rankQuadPrinter N r : QuadPrinter (2*N*r) (N*N)`
     computing `(U, V) ↦ U * V` over `𝔽₂ = ZMod 2`, proving `rankQuadPrinter_eval`,
     `avoid_rankQuadPrinter_iff_not_hasRankLe`, and `avoid_rankQuadPrinter_rank_gt`.
   * Proves `hasRankLe_of_sparsity_le` and `hasRankLe_add`, showing that `rankQuadPrinter N (r + s)`
     is ALREADY a genuine `RangeAvoidanceDeepFloor.IsRigidityGen N r s` (`rankQuadPrinter_isRigidityGen`),
     so every avoided target yields a Valiant `(r, s)`-rigid `𝔽₂` matrix
     (`avoid_rankQuadPrinter_is_valiant_rigid`), strictly stretching at `r = N / 4, s = N / 4 - 1`
     (`N ≥ 4`), wired directly to `KikuchiAvoidCert` and `SyzygyDegDCert`.
   * Constructs the `b × b`-tiled bilinear rigidity printer
     `tileRigidQuadPrinter k b r : QuadPrinter (2*(k*b)*r + 2*(k*k*b)) ((k*b)*(k*b))`, achieving
     exact **`4 / 3×` linear stretch** (`48 k² → 64 k²`) at `b = 8, r = 2 k = N / 4` in PURE
     DEGREE 2, where every avoided matrix is unconditionally resistant to `rank ≤ N / 4` plus ANY
     1-per-tile sparse (or tile-rank-1) corruption of up to `k² = N² / 64` entries
     (`avoid_tileRigidQuadPrinter_rigid`, wired to `KikuchiAvoidCert` & `SyzygyDegDCert`).

2. **Section 2 — Exact Degree-3 (`L · M(x) · R`) & `NC⁰_4` Perfect Randomized Encodings Preserving
   Exact Stretch `N - m`:**
   * Defines `PerfectRandEnc f ρ` and proves its fundamental laws: exact avoidance equivalence
     (`perfectRandEnc_avoid_iff`), exact stretch preservation (`perfectRandEnc_stretch_preserved`),
     balancedness & fiber bijectivity on non-constant 1-bit functions
     (`perfectRandEnc_balanced_and_bijective`), composition (`perfectRandEnc_comp`), and parallel
     tuple product (`perfectRandEnc_pi`).
   * Formalizes unit-subdiagonal Hessenberg matrices (`IsUnitHessenberg`) and `ParityBP m n`
     (`(n + 1) × (n + 1)` affine-entry matrices computing `det(M(x))` over `ZMod 2`), proving the
     exact **Ishai–Kushilevitz (2002) `L · M(x) · R` Bijection Theorem** (`ik_matrix_bijection`,
     `ikRandEnc`, `ikRandEnc_injective_in_rand`) with formal `BoolPoly` degree certification
     `∀ out, (ikOutputPoly bp out).deg ≤ 3`.
   * Compiles EVERY `FormulaHittingFloor.DeMorganFormula m` of leaf size `s` into a `ParityBP` of
     dimension `≤ s + 1` (zero-overhead negation via the top-right entry, block lower-triangular
     `AND` via `Matrix.det_fromBlocks_zero₁₂`), and composes with the Applebaum–Ishai–Kushilevitz
     (2006) degree-3 → `NC⁰_4` (`LocalPrinter _ _ 4`) localizing gadget (`deg3Tuple_nc04_perfectRandEnc`)
     to compile ANY stretching `N`-tuple of `DeMorganFormula`s (`m < N`) into BOTH a degree-3
     `PerfectRandEnc` AND an explicit **`NC⁰_4` `LocalPrinter` `PerfectRandEnc`** preserving exact
     stretch `N - m`, wired directly to `KikuchiAvoidFloor.LocalSpectralAvoidCert`!

3. **Section 3 — Exact Degree-2 (`QuadPrinter`) Tseitin Local-Tableau Encoding of ANY `Cslib`
   `BoolCircuit m N` & Honest Degree-2 vs. Degree-3 Boundary:**
   * Compiles ANY `C : Cslib.Circuits.BoolCircuit m N` into its exact degree-2 Tseitin residual
     `tseitinResidualQuadPrinter C : QuadPrinter (m + C.size) C.size` and stretch-preserving
     `tseitinAugmentedQuadPrinter C : QuadPrinter (m + C.size) (C.size + N)`, proving
     `tseitinResidualQuadPrinter_zero_iff` and `tseitinAugmented_zeroPad_avoid_iff`.
   * Proves the honest **Degree-2 `PerfectRandEnc` Barrier** on `AND₃(x₀, x₁, x₂) = x₀ x₁ x₂`:
     (a) NO `r`-affine `QuadPrinter` (for ANY `ρ : ℕ`, including all `ρ ≤ 1` `QuadPrinter`s) can
         perfectly encode any Boolean function of `𝔽₂`-degree `≥ 3`
         (`perfectRandEnc_affineInRand_deg_le`, `no_affineInRand_deg2_perfectRandEnc_and3`);
     (b) EVEN WITH arbitrary `r₀ r₁` quadratic crosstalk, NO `QuadPrinter (m + 2) 3` (`ρ = 2`) can
         perfectly encode any function of `𝔽₂`-degree `≥ 3` (`deg2_perfectRandEnc_rho2_deg_le_two`,
         `no_deg2_perfectRandEnc_and3_le_two`), proved via the exact `GL(2, 𝔽₂)` identity
         `q₀ q₁ = u₂ v₂`;
     (c) Contrasted directly with the concrete degree-3 `ikRandEnc` witness for `AND₃`
         (`and3_ik_deg3_perfectRandEnc`).

4. **Section 4 — Unified Capstone (`wave25b_degree2_rigidity_and_ik_randEnc_master`):**
   Unifies all four pillars cleanly with `0` banned tokens and standard Lean axioms.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.Degree2RigidityAvoidFloor

open Cslib.Circuits
open RhoFloor.CircuitDefs
open RhoFloor.RangeAvoidance
open RhoFloor.RangeAvoidanceDeepFloor
open RhoFloor.BeamAvoidFloor
open RhoFloor.SyzygyAvoidFloor
open RhoFloor.KikuchiAvoidFloor
open RhoFloor.FormulaHittingFloor
open RhoFloor.CellProbeHybridFloor
open scoped BigOperators Matrix

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ## Elementary `𝔽₂ = ZMod 2`, Vector-Joining, & `BoolPoly` Interpolation Helpers -/

@[simp] theorem f2_mul_self (a : ZMod 2) : a * a = a := by
  fin_cases a <;> rfl

@[simp] theorem f2_neg_eq (a : ZMod 2) : -a = a := by
  fin_cases a <;> rfl

theorem f2_units_zsmul (u : ℤˣ) (a : ZMod 2) : u • a = a := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simp

/-- Join two `ZMod 2` vectors of lengths `a` and `b` into length `a + b`. -/
def joinF2 {a b : ℕ} (x : Fin a → ZMod 2) (y : Fin b → ZMod 2) : Fin (a + b) → ZMod 2 :=
  fun i => if h : i.val < a then x ⟨i.val, h⟩ else y ⟨i.val - a, by omega⟩

/-- Left slice of a joined `ZMod 2` vector of length `a + b`. -/
def fstF2 {a b : ℕ} (z : Fin (a + b) → ZMod 2) : Fin a → ZMod 2 :=
  fun i => z ⟨i.val, by omega⟩

/-- Right slice of a joined `ZMod 2` vector of length `a + b`. -/
def sndF2 {a b : ℕ} (z : Fin (a + b) → ZMod 2) : Fin b → ZMod 2 :=
  fun j => z ⟨a + j.val, by omega⟩

@[simp] theorem fstF2_joinF2 {a b : ℕ} (x : Fin a → ZMod 2) (y : Fin b → ZMod 2) :
    fstF2 (joinF2 x y) = x := by
  funext i; simp [fstF2, joinF2, i.isLt]

@[simp] theorem sndF2_joinF2 {a b : ℕ} (x : Fin a → ZMod 2) (y : Fin b → ZMod 2) :
    sndF2 (joinF2 x y) = y := by
  funext j
  have hnot : ¬ (a + j.val < a) := by omega
  simp [sndF2, joinF2, hnot]

@[simp] theorem joinF2_fstF2_sndF2 {a b : ℕ} (z : Fin (a + b) → ZMod 2) :
    joinF2 (fstF2 z) (sndF2 z) = z := by
  funext i
  unfold joinF2 fstF2 sndF2
  split_ifs with h
  · rfl
  · congr 1; ext; dsimp; omega

/-- Canonical multilinear polynomial `BoolPoly m` interpolating ANY `f : (Fin m → ZMod 2) → ZMod 2`. -/
def boolPolyOfFn {m : ℕ} (f : (Fin m → ZMod 2) → ZMod 2) : BoolPoly m :=
  ∑ x : Fin m → ZMod 2,
    f x • ∏ j : Fin m, (if x j = 1 then BoolPoly.var j else 1 + BoolPoly.var j)

private theorem eval_prod_boolPoly {m : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → BoolPoly m) (y : Fin m → ZMod 2) :
    (∏ i ∈ s, g i).eval y = ∏ i ∈ s, (g i).eval y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, BoolPoly.eval_mul, ih]

@[simp] theorem eval_boolPolyOfFn {m : ℕ} (f : (Fin m → ZMod 2) → ZMod 2)
    (y : Fin m → ZMod 2) :
    (boolPolyOfFn f).eval y = f y := by
  unfold boolPolyOfFn
  rw [BoolPoly.eval_sum]
  have hterm : ∀ x : Fin m → ZMod 2,
      (f x • ∏ j : Fin m, (if x j = 1 then BoolPoly.var j else 1 + BoolPoly.var j)).eval y =
        if x = y then f y else 0 := by
    intro x
    rw [BoolPoly.smul_eq_const_mul, BoolPoly.eval_mul, BoolPoly.eval_const, eval_prod_boolPoly]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte]
      have h1 : (∏ j : Fin m, (if x j = 1 then BoolPoly.var j else 1 + BoolPoly.var j).eval x) = 1 := by
        refine Finset.prod_eq_one fun j _ => ?_
        rcases f2_eq_zero_or_one (x j) with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [h1, mul_one]
    · simp only [hxy, ↓reduceIte]
      have hex : ∃ j : Fin m, x j ≠ y j := by
        by_contra hall; push Not at hall; exact hxy (funext hall)
      obtain ⟨j, hj⟩ := hex
      have h0 : (∏ i : Fin m, (if x i = 1 then BoolPoly.var i else 1 + BoolPoly.var i).eval y) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        rcases f2_eq_zero_or_one (x j) with hx0 | hx1 <;>
          rcases f2_eq_zero_or_one (y j) with hy0 | hy1
        · exact (hj (hx0.trans hy0.symm)).elim
        · simp [hx0, hy1, f2_add_self]
        · simp [hx1, hy0]
        · exact (hj (hx1.trans hy1.symm)).elim
      rw [h0, mul_zero]
  simp_rw [hterm]
  simp

theorem boolPolyOfFn_eval {m : ℕ} (p : BoolPoly m) : boolPolyOfFn p.eval = p :=
  BoolPoly.ext_eval fun y => eval_boolPolyOfFn p.eval y

theorem boolPolyOfFn_add {m : ℕ} (f g : (Fin m → ZMod 2) → ZMod 2) :
    boolPolyOfFn (fun x => f x + g x) = boolPolyOfFn f + boolPolyOfFn g :=
  BoolPoly.ext_eval fun x => by simp

theorem boolPolyOfFn_mul {m : ℕ} (f g : (Fin m → ZMod 2) → ZMod 2) :
    boolPolyOfFn (fun x => f x * g x) = boolPolyOfFn f * boolPolyOfFn g :=
  BoolPoly.ext_eval fun x => by simp

theorem boolPolyOfFn_const {m : ℕ} (c : ZMod 2) :
    boolPolyOfFn (fun _ : Fin m → ZMod 2 => c) = BoolPoly.const c :=
  BoolPoly.ext_eval fun _ => by simp

theorem boolPolyOfFn_deg_le_of_eq {m d : ℕ} {f : (Fin m → ZMod 2) → ZMod 2}
    (p : BoolPoly m) (hp : p.deg ≤ d) (heq : ∀ x, p.eval x = f x) :
    (boolPolyOfFn f).deg ≤ d := by
  have hEq : boolPolyOfFn f = p := BoolPoly.ext_eval fun x => by rw [eval_boolPolyOfFn, heq]
  rw [hEq]; exact hp

/-! ## Section 1 — Direct Degree-2 (`QuadPrinter`) Bilinear Matrix-Rank & Valiant Rigidity Printers -/

/-! ### 1A. Packing `𝔽₂` Matrices & Direct Degree-2 Rank-`r` Printer (`rankQuadPrinter`) -/

/-- Pack an `N × N` matrix over `𝔽₂ = ZMod 2` into `Fin (N * N) → ZMod 2`. -/
def packF2Matrix {N : ℕ} (M : Matrix (Fin N) (Fin N) (ZMod 2)) : Fin (N * N) → ZMod 2 :=
  fun idx => M (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2

/-- Unpack `Fin (N * N) → ZMod 2` into an `N × N` matrix over `𝔽₂ = ZMod 2`. -/
def unpackF2Matrix {N : ℕ} (y : Fin (N * N) → ZMod 2) : Matrix (Fin N) (Fin N) (ZMod 2) :=
  Matrix.of fun i j => y (finProdFinEquiv (i, j))

@[simp] theorem unpackF2Matrix_packF2Matrix {N : ℕ} (M : Matrix (Fin N) (Fin N) (ZMod 2)) :
    unpackF2Matrix (packF2Matrix M) = M := by
  ext i j
  simp [unpackF2Matrix, packF2Matrix]

@[simp] theorem packF2Matrix_unpackF2Matrix {N : ℕ} (y : Fin (N * N) → ZMod 2) :
    packF2Matrix (unpackF2Matrix y) = y := by
  funext idx
  simp only [packF2Matrix, unpackF2Matrix, Matrix.of_apply, Prod.mk.eta, Equiv.apply_symm_apply]

/-- Exact compatibility with `RangeAvoidanceDeepFloor.unpackMatrix` via `f2ToBool`. -/
theorem unpackF2Matrix_eq_unpackMatrix {N : ℕ} (y : Fin (N * N) → ZMod 2) :
    unpackF2Matrix y = unpackMatrix (fun idx => f2ToBool (y idx)) := by
  ext i j
  simp [unpackF2Matrix, unpackMatrix, boolToF2_f2ToBool]

/-- Dial index of `U i k` inside `Fin (2 * N * r)`. -/
def uIdx (N r : ℕ) (i : Fin N) (k : Fin r) : Fin (2 * N * r) :=
  ⟨(finProdFinEquiv (i, k)).val, by
    have hlt : (finProdFinEquiv (i, k)).val < N * r := (finProdFinEquiv (i, k)).isLt
    have h2 : 2 * N * r = N * r + N * r := by ring
    omega⟩

/-- Dial index of `V k j` inside `Fin (2 * N * r)`. -/
def vIdx (N r : ℕ) (k : Fin r) (j : Fin N) : Fin (2 * N * r) :=
  ⟨N * r + (finProdFinEquiv (k, j)).val, by
    have hlt : (finProdFinEquiv (k, j)).val < r * N := (finProdFinEquiv (k, j)).isLt
    have h2 : 2 * N * r = N * r + r * N := by ring
    omega⟩

theorem uIdx_lt_vIdx (N r : ℕ) (i : Fin N) (k₁ k₂ : Fin r) (j : Fin N) :
    uIdx N r i k₁ < vIdx N r k₂ j := by
  change (finProdFinEquiv (i, k₁)).val < N * r + (finProdFinEquiv (k₂, j)).val
  have hlt : (finProdFinEquiv (i, k₁)).val < N * r := (finProdFinEquiv (i, k₁)).isLt
  omega

/-- Pack `(U, V)` into `Fin (2 * N * r) → ZMod 2`. -/
def packUV {N r : ℕ} (U : Matrix (Fin N) (Fin r) (ZMod 2))
    (V : Matrix (Fin r) (Fin N) (ZMod 2)) : Fin (2 * N * r) → ZMod 2 :=
  fun idx =>
    if h : idx.val < N * r then
      let p := (finProdFinEquiv (m := N) (n := r)).symm ⟨idx.val, h⟩
      U p.1 p.2
    else
      let p := (finProdFinEquiv (m := r) (n := N)).symm ⟨idx.val - N * r, by
        have hlt := idx.isLt
        have h2 : 2 * N * r = N * r + r * N := by ring
        omega⟩
      V p.1 p.2

/-- Unpack `U : Matrix (Fin N) (Fin r) (ZMod 2)` from `x : Fin (2 * N * r) → ZMod 2`. -/
def unpackU {N r : ℕ} (x : Fin (2 * N * r) → ZMod 2) : Matrix (Fin N) (Fin r) (ZMod 2) :=
  Matrix.of fun i k => x (uIdx N r i k)

/-- Unpack `V : Matrix (Fin r) (Fin N) (ZMod 2)` from `x : Fin (2 * N * r) → ZMod 2`. -/
def unpackV {N r : ℕ} (x : Fin (2 * N * r) → ZMod 2) : Matrix (Fin r) (Fin N) (ZMod 2) :=
  Matrix.of fun k j => x (vIdx N r k j)

@[simp] theorem unpackU_packUV {N r : ℕ} (U : Matrix (Fin N) (Fin r) (ZMod 2))
    (V : Matrix (Fin r) (Fin N) (ZMod 2)) :
    unpackU (packUV U V) = U := by
  ext i k
  have hlt : (finProdFinEquiv (i, k)).val < N * r := (finProdFinEquiv (i, k)).isLt
  simp only [unpackU, Matrix.of_apply, packUV, uIdx, hlt, ↓reduceDIte]
  have hEq : (⟨(finProdFinEquiv (i, k)).val, hlt⟩ : Fin (N * r)) = finProdFinEquiv (i, k) := by
    ext; rfl
  rw [hEq, Equiv.symm_apply_apply]

@[simp] theorem unpackV_packUV {N r : ℕ} (U : Matrix (Fin N) (Fin r) (ZMod 2))
    (V : Matrix (Fin r) (Fin N) (ZMod 2)) :
    unpackV (packUV U V) = V := by
  ext k j
  have hnot : ¬ (N * r + (finProdFinEquiv (k, j)).val < N * r) := by omega
  simp only [unpackV, Matrix.of_apply, packUV, vIdx, hnot, ↓reduceDIte]
  have hEq :
      (⟨N * r + (finProdFinEquiv (k, j)).val - N * r, by
        have hlt := (finProdFinEquiv (k, j)).isLt; omega⟩ : Fin (r * N)) =
      finProdFinEquiv (k, j) := by
    ext; dsimp; omega
  rw [hEq, Equiv.symm_apply_apply]

/-- **Direct Degree-2 Bilinear Rank-`r` Printer (`rankQuadPrinter N r`):**
Pure homogeneous quadratic `QuadPrinter (2 * N * r) (N * N)` computing `(U, V) ↦ U * V` over `𝔽₂`
with ZERO constant terms, ZERO linear terms, and ZERO auxiliary Tseitin wires! -/
def rankQuadPrinter (N r : ℕ) : QuadPrinter (2 * N * r) (N * N) where
  constBit _ := 0
  lin _ _ := 0
  quad out a b :=
    let ij := (finProdFinEquiv (m := N) (n := N)).symm out
    if ha : a.val < N * r then
      if hb : N * r ≤ b.val then
        let ik := (finProdFinEquiv (m := N) (n := r)).symm ⟨a.val, ha⟩
        let kj := (finProdFinEquiv (m := r) (n := N)).symm ⟨b.val - N * r, by
          have hlt := b.isLt
          have h2 : 2 * N * r = N * r + r * N := by ring
          omega⟩
        if ik.1 = ij.1 ∧ ik.2 = kj.1 ∧ kj.2 = ij.2 then 1 else 0
      else 0
    else 0

/-- Exact evaluation of `rankQuadPrinter N r` on an arbitrary dial vector `x`. -/
theorem rankQuadPrinter_eval_raw {N r : ℕ} (x : Fin (2 * N * r) → ZMod 2) :
    (rankQuadPrinter N r).eval x = packF2Matrix (unpackU x * unpackV x) := by
  funext out
  set ij := (finProdFinEquiv (m := N) (n := N)).symm out
  unfold QuadPrinter.eval packF2Matrix
  simp only [rankQuadPrinter, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  change (∑ p ∈ upperPairs (2 * N * r),
      (rankQuadPrinter N r).quad out p.1 p.2 * x p.1 * x p.2) =
    (unpackU x * unpackV x) ij.1 ij.2
  rw [Matrix.mul_apply]
  let emb : Fin r → Fin (2 * N * r) × Fin (2 * N * r) :=
    fun k => (uIdx N r ij.1 k, vIdx N r k ij.2)
  have hemb_mem : ∀ k : Fin r, emb k ∈ upperPairs (2 * N * r) := fun k =>
    (mem_upperPairs _).mpr (uIdx_lt_vIdx N r ij.1 k k ij.2)
  have hemb_inj : Function.Injective emb := by
    intro k₁ k₂ hEq
    have h1 := congrArg (fun p : Fin (2 * N * r) × Fin (2 * N * r) => p.1.val) hEq
    have hfin : finProdFinEquiv (ij.1, k₁) = finProdFinEquiv (ij.1, k₂) := Fin.ext h1
    exact congrArg Prod.snd (finProdFinEquiv.injective hfin)
  let S : Finset (Fin (2 * N * r) × Fin (2 * N * r)) := Finset.univ.image emb
  have hS_sub : S ⊆ upperPairs (2 * N * r) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨k, _, rfl⟩
    exact hemb_mem k
  rw [← Finset.sum_subset hS_sub]
  · rw [Finset.sum_image (fun k₁ _ k₂ _ h => hemb_inj h)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have ha : (uIdx N r ij.1 k).val < N * r := (finProdFinEquiv (ij.1, k)).isLt
    have hb : N * r ≤ (vIdx N r k ij.2).val := by simp [vIdx]
    have hq1 : (rankQuadPrinter N r).quad out (uIdx N r ij.1 k) (vIdx N r k ij.2) = 1 := by
      unfold rankQuadPrinter
      dsimp only
      simp only [ha, hb, ↓reduceDIte]
      have hA : (⟨(uIdx N r ij.1 k).val, ha⟩ : Fin (N * r)) = finProdFinEquiv (ij.1, k) := by
        ext; rfl
      have hB :
          (⟨(vIdx N r k ij.2).val - N * r, by
            have hlt := (vIdx N r k ij.2).isLt
            have h2 : 2 * N * r = N * r + r * N := by ring
            omega⟩ : Fin (r * N)) = finProdFinEquiv (k, ij.2) := by
        ext; simp [vIdx]
      rw [hA, hB, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      simp [ij]
    simp only [emb, hq1, one_mul, unpackU, unpackV, Matrix.of_apply]
  · intro p _ hpNotS
    have hq0 : (rankQuadPrinter N r).quad out p.1 p.2 = 0 := by
      unfold rankQuadPrinter
      dsimp only
      split_ifs with ha hb hcond
      · exfalso
        apply hpNotS
        refine Finset.mem_image.mpr ⟨((finProdFinEquiv (m := N) (n := r)).symm ⟨p.1.val, ha⟩).2,
          Finset.mem_univ _, ?_⟩
        set ik := (finProdFinEquiv (m := N) (n := r)).symm ⟨p.1.val, ha⟩
        set kj := (finProdFinEquiv (m := r) (n := N)).symm ⟨p.2.val - N * r, by
          have hlt := p.2.isLt
          have h2 : 2 * N * r = N * r + r * N := by ring
          omega⟩
        have h1 : ik.1 = ij.1 := hcond.1
        have h2 : ik.2 = kj.1 := hcond.2.1
        have h3 : kj.2 = ij.2 := hcond.2.2
        apply Prod.ext
        · apply Fin.ext
          change (finProdFinEquiv (ij.1, ik.2)).val = p.1.val
          rw [← h1]
          have hback := (finProdFinEquiv (m := N) (n := r)).apply_symm_apply ⟨p.1.val, ha⟩
          exact congrArg Fin.val hback
        · apply Fin.ext
          change N * r + (finProdFinEquiv (ik.2, ij.2)).val = p.2.val
          rw [h2, ← h3]
          have hback := (finProdFinEquiv (m := r) (n := N)).apply_symm_apply ⟨p.2.val - N * r, by
            have hlt := p.2.isLt
            have h2' : 2 * N * r = N * r + r * N := by ring
            omega⟩
          have hv : (finProdFinEquiv (kj.1, kj.2)).val = p.2.val - N * r := by
            rw [Prod.mk.eta]; exact congrArg Fin.val hback
          omega
      · rfl
      · rfl
      · rfl
    simp [hq0]

/-- **Exact Bilinear Evaluation (`rankQuadPrinter_eval`):**
`(rankQuadPrinter N r).eval (packUV U V) = packF2Matrix (U * V)`. -/
theorem rankQuadPrinter_eval {N r : ℕ} (U : Matrix (Fin N) (Fin r) (ZMod 2))
    (V : Matrix (Fin r) (Fin N) (ZMod 2)) :
    (rankQuadPrinter N r).eval (packUV U V) = packF2Matrix (U * V) := by
  rw [rankQuadPrinter_eval_raw, unpackU_packUV, unpackV_packUV]

/-- Exact characterization of `rankQuadPrinter` avoidance: `y` avoids `rankQuadPrinter N r`
if and only if `unpackF2Matrix y` cannot be factored as `U * V` of inner dimension `r`. -/
theorem avoid_rankQuadPrinter_iff_not_hasRankLe {N r : ℕ} (y : Fin (N * N) → ZMod 2) :
    (rankQuadPrinter N r).Avoids y ↔ ¬ HasRankLe r (unpackF2Matrix y) := by
  constructor
  · rintro hAvoid ⟨U, V, hEq⟩
    apply hAvoid (packUV U V)
    rw [rankQuadPrinter_eval, ← hEq, packF2Matrix_unpackF2Matrix]
  · intro hNot x hx
    apply hNot
    refine ⟨unpackU x, unpackV x, ?_⟩
    rw [← hx, rankQuadPrinter_eval_raw, unpackF2Matrix_packF2Matrix]

/-- Every target `y` avoiding `rankQuadPrinter N r` unpacks to a matrix of `𝔽₂`-rank `> r`. -/
theorem avoid_rankQuadPrinter_rank_gt {N r : ℕ} (y : Fin (N * N) → ZMod 2)
    (hAvoid : (rankQuadPrinter N r).Avoids y) :
    r < (unpackF2Matrix y).rank := by
  have hnot := (avoid_rankQuadPrinter_iff_not_hasRankLe y).mp hAvoid
  rw [hasRankLe_iff_rank_le] at hnot
  omega

/-! ### 1B. Direct Degree-2 Valiant `(r, s)` Matrix Rigidity from `rankQuadPrinter N (r + s)` -/

/-- Every `s`-sparse `N × N` matrix over `𝔽₂` has rank `≤ s` (`HasRankLe s S`). -/
theorem hasRankLe_of_sparsity_le {N s : ℕ} (S : Matrix (Fin N) (Fin N) (ZMod 2))
    (hS : matrixSparsity S ≤ s) : HasRankLe s S := by
  classical
  let supp : Finset (Fin N × Fin N) := Finset.univ.filter fun p : Fin N × Fin N => S p.1 p.2 ≠ 0
  have hcard : supp.card ≤ s := hS
  let e : Fin supp.card ≃ supp := supp.equivFin.symm
  let U : Matrix (Fin N) (Fin s) (ZMod 2) := Matrix.of fun i t =>
    if ht : t.val < supp.card then if i = (e ⟨t.val, ht⟩).1.1 then 1 else 0 else 0
  let V : Matrix (Fin s) (Fin N) (ZMod 2) := Matrix.of fun t j =>
    if ht : t.val < supp.card then if j = (e ⟨t.val, ht⟩).1.2 then 1 else 0 else 0
  refine ⟨U, V, ?_⟩
  ext i j
  rw [Matrix.mul_apply]
  have hsub :
      (∑ t : Fin s, U i t * V t j) =
        ∑ k : Fin supp.card,
          (if i = (e k).1.1 then (1 : ZMod 2) else 0) *
          (if j = (e k).1.2 then (1 : ZMod 2) else 0) := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun t : Fin s => t.val < supp.card) Finset.univ)]
    · refine Finset.sum_bij (fun t ht => ⟨t.val, (Finset.mem_filter.mp ht).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro t₁ _ t₂ _ hEq; exact Fin.ext (by simpa using congrArg Fin.val hEq)
      · intro k _
        refine ⟨⟨k.val, lt_of_lt_of_le k.isLt hcard⟩, by simp [k.isLt], by ext; rfl⟩
      · intro t ht
        have hlt : t.val < supp.card := (Finset.mem_filter.mp ht).2
        simp [U, V, hlt]
    · intro t _ ht
      have hge : ¬ (t.val < supp.card) := by simpa using ht
      simp [U, V, hge]
  rw [hsub]
  have heq_supp :
      (∑ k : Fin supp.card,
          (if i = (e k).1.1 then (1 : ZMod 2) else 0) *
          (if j = (e k).1.2 then (1 : ZMod 2) else 0)) =
        ∑ p ∈ supp, if (i, j) = p then (1 : ZMod 2) else 0 := by
    rw [← Finset.sum_coe_sort supp]
    rw [← Equiv.sum_comp e (fun p : supp => if (i, j) = p.1 then (1 : ZMod 2) else 0)]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h1 : i = (e k).1.1 <;> by_cases h2 : j = (e k).1.2
    · have hp : (i, j) = (e k).1 := Prod.ext h1 h2
      simp only [hp, ↓reduceIte]
      simp [h1, h2]
    · have hp : (i, j) ≠ (e k).1 := fun h => h2 (congrArg Prod.snd h)
      simp only [hp, ↓reduceIte]
      simp [h1, h2]
    · have hp : (i, j) ≠ (e k).1 := fun h => h1 (congrArg Prod.fst h)
      simp only [hp, ↓reduceIte]
      simp [h1, h2]
    · have hp : (i, j) ≠ (e k).1 := fun h => h1 (congrArg Prod.fst h)
      simp only [hp, ↓reduceIte]
      simp [h1, h2]
  rw [heq_supp]
  by_cases hij : (i, j) ∈ supp
  · rw [Finset.sum_eq_single (i, j)]
    · simp only [↓reduceIte]
      exact ((f2_ne_zero_iff (S i j)).mp (Finset.mem_filter.mp hij).2)
    · intro p _ hne; simp [Ne.symm hne]
    · intro hnot; exact (hnot hij).elim
  · rw [Finset.sum_eq_zero]
    · have h0 : ¬ (S i j ≠ 0) := fun hne => hij (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      exact (not_not.mp h0)
    · intro p hp
      have hne : (i, j) ≠ p := fun hEq => hij (hEq ▸ hp)
      simp [hne]

/-- Rank subadditivity directly on `HasRankLe`: `HasRankLe r₁ A → HasRankLe r₂ B → HasRankLe (r₁ + r₂) (A + B)`. -/
theorem hasRankLe_add {N r₁ r₂ : ℕ} {A B : Matrix (Fin N) (Fin N) (ZMod 2)}
    (hA : HasRankLe r₁ A) (hB : HasRankLe r₂ B) : HasRankLe (r₁ + r₂) (A + B) := by
  rcases hA with ⟨U₁, V₁, rfl⟩
  rcases hB with ⟨U₂, V₂, rfl⟩
  let U : Matrix (Fin N) (Fin (r₁ + r₂)) (ZMod 2) := Matrix.of fun i k =>
    if h : k.val < r₁ then U₁ i ⟨k.val, h⟩ else U₂ i ⟨k.val - r₁, by omega⟩
  let V : Matrix (Fin (r₁ + r₂)) (Fin N) (ZMod 2) := Matrix.of fun k j =>
    if h : k.val < r₁ then V₁ ⟨k.val, h⟩ j else V₂ ⟨k.val - r₁, by omega⟩ j
  refine ⟨U, V, ?_⟩
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_add, U, V, Matrix.of_apply]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => by simp [k.isLt]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hnot : ¬ (r₁ + k.val < r₁) := by omega
    simp [hnot]

/-- **`rankQuadPrinter N (r + s)` is a Genuine `RangeAvoidanceDeepFloor.IsRigidityGen`:**
Compiles directly into `IsRigidityGen N r s (2 * N * (r + s))` with zero extra machinery! -/
theorem rankQuadPrinter_isRigidityGen (N r s : ℕ) :
    IsRigidityGen N r s (2 * N * (r + s)) (quadPrinterToBoolCircuit (rankQuadPrinter N (r + s))) := by
  intro L S hL hS
  have hsum : HasRankLe (r + s) (L + S) := hasRankLe_add hL (hasRankLe_of_sparsity_le S hS)
  rcases hsum with ⟨U, V, hEq⟩
  refine ⟨fun idx => f2ToBool (packUV U V idx), ?_⟩
  have hev : evalBool (quadPrinterToBoolCircuit (rankQuadPrinter N (r + s)))
      (fun idx => f2ToBool (packUV U V idx)) =
      fun out => f2ToBool (packF2Matrix (U * V) out) := by
    funext out
    rw [quadPrinterToBoolCircuit_eval]
    have hback : (fun a => boolToF2 (f2ToBool (packUV U V a))) = packUV U V := by
      funext a; exact boolToF2_f2ToBool _
    rw [hback, rankQuadPrinter_eval]
  rw [hev, ← unpackF2Matrix_eq_unpackMatrix, unpackF2Matrix_packF2Matrix, hEq]

/-- **Direct Degree-2 `Avoid` → Valiant `(r, s)`-Rigid Matrix (`avoid_rankQuadPrinter_is_valiant_rigid`):**
Every target `y` avoiding `rankQuadPrinter N (r + s)` unpacks to a genuine Valiant `(r, s)`-rigid
`N × N` matrix over `𝔽₂` (and strictly stretches whenever `2 * (r + s) < N`, e.g. `r = N/4, s = N/4 - 1`). -/
theorem avoid_rankQuadPrinter_is_valiant_rigid {N r s : ℕ} (y : Fin (N * N) → ZMod 2)
    (hAvoid : (rankQuadPrinter N (r + s)).Avoids y) :
    IsRigidMatrix N r s (unpackF2Matrix y) := by
  rw [unpackF2Matrix_eq_unpackMatrix]
  exact avoid_rigidity_gen_yields_rigid_matrix
    (quadPrinterToBoolCircuit (rankQuadPrinter N (r + s)))
    (fun i => f2ToBool (y i))
    (rankQuadPrinter_isRigidityGen N r s)
    ((quadPrinter_avoids_iff_avoidsRange _ _).mp hAvoid)

/-- Strict stretch of `rankQuadPrinter N (N / 4 + (N / 4 - 1))` for every `N ≥ 4`. -/
theorem rankQuadPrinter_valiant_stretch (N : ℕ) (hN : 4 ≤ N) :
    2 * N * (N / 4 + (N / 4 - 1)) < N * N := by
  have h1 : 2 * (N / 4 + (N / 4 - 1)) < N := by omega
  have h2 : 2 * N * (N / 4 + (N / 4 - 1)) = (2 * (N / 4 + (N / 4 - 1))) * N := by ring
  rw [h2]
  exact Nat.mul_lt_mul_of_pos_right h1 (by omega)

/-- **Kikuchi Spectral Wiring:** Any `KikuchiAvoidCert` for `rankQuadPrinter N (r + s)` certifies
BOTH `IsRigidMatrix N r s` AND `r + s < rank`! -/
theorem kikuchiCert_rankQuadPrinter_yields_rigid_matrix {N r s : ℕ}
    {y : Fin (N * N) → ZMod 2} (cert : KikuchiAvoidCert (rankQuadPrinter N (r + s)) y) :
    IsRigidMatrix N r s (unpackF2Matrix y) ∧ r + s < (unpackF2Matrix y).rank :=
  ⟨avoid_rankQuadPrinter_is_valiant_rigid y (kikuchiCert_sound cert),
   avoid_rankQuadPrinter_rank_gt y (kikuchiCert_sound cert)⟩

/-- **Boolean-Ring Syzygy Wiring:** Any `SyzygyDegDCert` for `rankQuadPrinter N (r + s)` certifies
BOTH `IsRigidMatrix N r s` AND `r + s < rank`! -/
theorem syzygyCert_rankQuadPrinter_yields_rigid_matrix {D N r s : ℕ}
    {y : Fin (N * N) → ZMod 2} (cert : SyzygyDegDCert D (rankQuadPrinter N (r + s)) y) :
    IsRigidMatrix N r s (unpackF2Matrix y) ∧ r + s < (unpackF2Matrix y).rank :=
  ⟨avoid_rankQuadPrinter_is_valiant_rigid y (syzygyDegDCert_sound cert),
   avoid_rankQuadPrinter_rank_gt y (syzygyDegDCert_sound cert)⟩

/-! ### 1C. Direct Degree-2 (`QuadPrinter`) Tiled Block-Rigid Matrix Printer (`tileRigidQuadPrinter`) -/

/-- Extract the `(ti, tj)`-th `b × b` tile submatrix of a `(k * b) × (k * b)` matrix over `𝔽₂`. -/
def tileSub {k b : ℕ} (M : Matrix (Fin (k * b)) (Fin (k * b)) (ZMod 2))
    (ti tj : Fin k) : Matrix (Fin b) (Fin b) (ZMod 2) :=
  Matrix.of fun u v => M (finProdFinEquiv (ti, u)) (finProdFinEquiv (tj, v))

/-- Every `b × b` tile of `E` has at most `1` nonzero entry (allowing up to `k² = N² / b²`
total sparse entries across the `(k * b) × (k * b)` matrix!). -/
def IsOnePerTileSparse (k b : ℕ) (E : Matrix (Fin (k * b)) (Fin (k * b)) (ZMod 2)) : Prop :=
  ∀ ti tj : Fin k, matrixSparsity (tileSub E ti tj) ≤ 1

/-- Every `b × b` tile of `E` has `𝔽₂`-rank `≤ 1` (strictly stronger than `IsOnePerTileSparse`!). -/
def IsTileRankOne (k b : ℕ) (E : Matrix (Fin (k * b)) (Fin (k * b)) (ZMod 2)) : Prop :=
  ∀ ti tj : Fin k, HasRankLe 1 (tileSub E ti tj)

theorem isOnePerTileSparse_imp_isTileRankOne {k b : ℕ}
    {E : Matrix (Fin (k * b)) (Fin (k * b)) (ZMod 2)} (h : IsOnePerTileSparse k b E) :
    IsTileRankOne k b E :=
  fun ti tj => hasRankLe_of_sparsity_le (tileSub E ti tj) (h ti tj)

/-- Tile-rigidity: `M` cannot be written as `L + E` with `rank(L) ≤ r` and `E` 1-per-tile sparse. -/
def IsTileRigidMatrix (k b r : ℕ) (M : Matrix (Fin (k * b)) (Fin (k * b)) (ZMod 2)) : Prop :=
  ∀ (L E : Matrix (Fin (k * b)) (Fin (k * b)) (ZMod 2)),
    HasRankLe r L → IsOnePerTileSparse k b E → M ≠ L + E

/-- Stronger tile-rank-1 rigidity: `M ≠ L + E` for any `rank(L) ≤ r` and tile-rank-1 `E`. -/
def IsTileRankOneRigidMatrix (k b r : ℕ) (M : Matrix (Fin (k * b)) (Fin (k * b)) (ZMod 2)) : Prop :=
  ∀ (L E : Matrix (Fin (k * b)) (Fin (k * b)) (ZMod 2)),
    HasRankLe r L → IsTileRankOne k b E → M ≠ L + E

theorem isTileRankOneRigidMatrix_imp_isTileRigidMatrix {k b r : ℕ}
    {M : Matrix (Fin (k * b)) (Fin (k * b)) (ZMod 2)} (h : IsTileRankOneRigidMatrix k b r M) :
    IsTileRigidMatrix k b r M :=
  fun L E hL hE => h L E hL (isOnePerTileSparse_imp_isTileRankOne hE)

/-- Assemble `k × k` rank-1 outer products `P ti tj ⊗ Q ti tj` into a `(k * b) × (k * b)` matrix. -/
def assembleTiles {k b : ℕ} (P Q : Fin k → Fin k → Fin b → ZMod 2) :
    Matrix (Fin (k * b)) (Fin (k * b)) (ZMod 2) :=
  Matrix.of fun i j =>
    let pi := (finProdFinEquiv (m := k) (n := b)).symm i
    let pj := (finProdFinEquiv (m := k) (n := b)).symm j
    P pi.1 pj.1 pi.2 * Q pi.1 pj.1 pj.2

/-- Total input bits of `tileRigidQuadPrinter k b r`: `2 * (k * b) * r + 2 * (k * k * b)`. -/
abbrev tileRigidInputBits (k b r : ℕ) : ℕ :=
  2 * (k * b) * r + 2 * (k * k * b)

/-- Disjoint dial indices for `U`, `V`, `P`, `Q` inside `Fin (tileRigidInputBits k b r)`. -/
def tileUIdx (k b r : ℕ) (i : Fin (k * b)) (t : Fin r) : Fin (tileRigidInputBits k b r) :=
  ⟨(finProdFinEquiv (i, t)).val, by
    have hlt := (finProdFinEquiv (i, t)).isLt
    have h2 : 2 * (k * b) * r = (k * b) * r + (k * b) * r := by ring
    unfold tileRigidInputBits; omega⟩

def tileVIdx (k b r : ℕ) (t : Fin r) (j : Fin (k * b)) : Fin (tileRigidInputBits k b r) :=
  ⟨(k * b) * r + (finProdFinEquiv (t, j)).val, by
    have hlt := (finProdFinEquiv (t, j)).isLt
    have h2 : 2 * (k * b) * r = (k * b) * r + r * (k * b) := by ring
    unfold tileRigidInputBits; omega⟩

def tilePIdx (k b r : ℕ) (ti tj : Fin k) (u : Fin b) : Fin (tileRigidInputBits k b r) :=
  ⟨2 * (k * b) * r + (finProdFinEquiv (finProdFinEquiv (ti, tj), u)).val, by
    have hlt := (finProdFinEquiv (finProdFinEquiv (ti, tj), u)).isLt
    have h2 : 2 * (k * k * b) = (k * k) * b + (k * k) * b := by ring
    unfold tileRigidInputBits; omega⟩

def tileQIdx (k b r : ℕ) (ti tj : Fin k) (v : Fin b) : Fin (tileRigidInputBits k b r) :=
  ⟨2 * (k * b) * r + k * k * b + (finProdFinEquiv (finProdFinEquiv (ti, tj), v)).val, by
    have hlt := (finProdFinEquiv (finProdFinEquiv (ti, tj), v)).isLt
    have h2 : 2 * (k * k * b) = k * k * b + (k * k) * b := by ring
    unfold tileRigidInputBits; omega⟩

theorem tileUIdx_lt_tileVIdx (k b r : ℕ) (i : Fin (k * b)) (t₁ t₂ : Fin r) (j : Fin (k * b)) :
    tileUIdx k b r i t₁ < tileVIdx k b r t₂ j := by
  change (finProdFinEquiv (i, t₁)).val < (k * b) * r + (finProdFinEquiv (t₂, j)).val
  have hlt := (finProdFinEquiv (i, t₁)).isLt
  omega

theorem tilePIdx_lt_tileQIdx (k b r : ℕ) (ti₁ tj₁ ti₂ tj₂ : Fin k) (u v : Fin b) :
    tilePIdx k b r ti₁ tj₁ u < tileQIdx k b r ti₂ tj₂ v := by
  change 2 * (k * b) * r + (finProdFinEquiv (finProdFinEquiv (ti₁, tj₁), u)).val <
    2 * (k * b) * r + k * k * b + (finProdFinEquiv (finProdFinEquiv (ti₂, tj₂), v)).val
  have hlt := (finProdFinEquiv (finProdFinEquiv (ti₁, tj₁), u)).isLt
  omega

/-- Pack `(U, V, P, Q)` into `Fin (tileRigidInputBits k b r) → ZMod 2`. -/
def packTileUVPQ {k b r : ℕ}
    (U : Matrix (Fin (k * b)) (Fin r) (ZMod 2))
    (V : Matrix (Fin r) (Fin (k * b)) (ZMod 2))
    (P Q : Fin k → Fin k → Fin b → ZMod 2) : Fin (tileRigidInputBits k b r) → ZMod 2 :=
  fun idx =>
    if h1 : idx.val < (k * b) * r then
      let p := (finProdFinEquiv (m := k * b) (n := r)).symm ⟨idx.val, h1⟩
      U p.1 p.2
    else if h2 : idx.val < 2 * (k * b) * r then
      let p := (finProdFinEquiv (m := r) (n := k * b)).symm ⟨idx.val - (k * b) * r, by
        have hEq : 2 * (k * b) * r = (k * b) * r + r * (k * b) := by ring
        omega⟩
      V p.1 p.2
    else if h3 : idx.val < 2 * (k * b) * r + k * k * b then
      let pu := (finProdFinEquiv (m := k * k) (n := b)).symm ⟨idx.val - 2 * (k * b) * r, by omega⟩
      let tt := (finProdFinEquiv (m := k) (n := k)).symm pu.1
      P tt.1 tt.2 pu.2
    else
      let pv := (finProdFinEquiv (m := k * k) (n := b)).symm
        ⟨idx.val - (2 * (k * b) * r + k * k * b), by
          have hlt := idx.isLt
          have hEq : tileRigidInputBits k b r = (2 * (k * b) * r + k * k * b) + (k * k) * b := by
            unfold tileRigidInputBits; ring
          omega⟩
      let tt := (finProdFinEquiv (m := k) (n := k)).symm pv.1
      Q tt.1 tt.2 pv.2

private theorem packTileUVPQ_tileU {k b r : ℕ} (U : Matrix (Fin (k * b)) (Fin r) (ZMod 2))
    (V : Matrix (Fin r) (Fin (k * b)) (ZMod 2)) (P Q : Fin k → Fin k → Fin b → ZMod 2)
    (i : Fin (k * b)) (t : Fin r) :
    packTileUVPQ U V P Q (tileUIdx k b r i t) = U i t := by
  have h1 : (tileUIdx k b r i t).val < (k * b) * r := (finProdFinEquiv (i, t)).isLt
  simp only [packTileUVPQ, h1, ↓reduceDIte]
  have hEq : (⟨(tileUIdx k b r i t).val, h1⟩ : Fin ((k * b) * r)) = finProdFinEquiv (i, t) := by
    ext; rfl
  rw [hEq, Equiv.symm_apply_apply]

private theorem packTileUVPQ_tileV {k b r : ℕ} (U : Matrix (Fin (k * b)) (Fin r) (ZMod 2))
    (V : Matrix (Fin r) (Fin (k * b)) (ZMod 2)) (P Q : Fin k → Fin k → Fin b → ZMod 2)
    (t : Fin r) (j : Fin (k * b)) :
    packTileUVPQ U V P Q (tileVIdx k b r t j) = V t j := by
  have h1 : ¬ ((tileVIdx k b r t j).val < (k * b) * r) := by simp [tileVIdx]
  have h2 : (tileVIdx k b r t j).val < 2 * (k * b) * r := by
    simp only [tileVIdx]
    have hlt := (finProdFinEquiv (t, j)).isLt
    have hEq : 2 * (k * b) * r = (k * b) * r + r * (k * b) := by ring
    omega
  simp only [packTileUVPQ, h1, h2, ↓reduceDIte]
  have hEq : (⟨(tileVIdx k b r t j).val - (k * b) * r, by
      have hEq' : 2 * (k * b) * r = (k * b) * r + r * (k * b) := by ring
      omega⟩ :
      Fin (r * (k * b))) = finProdFinEquiv (t, j) := by
    ext; simp [tileVIdx]
  rw [hEq, Equiv.symm_apply_apply]

private theorem packTileUVPQ_tileP {k b r : ℕ} (U : Matrix (Fin (k * b)) (Fin r) (ZMod 2))
    (V : Matrix (Fin r) (Fin (k * b)) (ZMod 2)) (P Q : Fin k → Fin k → Fin b → ZMod 2)
    (ti tj : Fin k) (u : Fin b) :
    packTileUVPQ U V P Q (tilePIdx k b r ti tj u) = P ti tj u := by
  have h2 : ¬ ((tilePIdx k b r ti tj u).val < 2 * (k * b) * r) := by simp [tilePIdx]
  have h1 : ¬ ((tilePIdx k b r ti tj u).val < (k * b) * r) := by
    have hle : (k * b) * r ≤ 2 * (k * b) * r := by
      have hEq : 2 * (k * b) * r = (k * b) * r + (k * b) * r := by ring
      omega
    omega
  have h3 : (tilePIdx k b r ti tj u).val < 2 * (k * b) * r + k * k * b := by
    simp only [tilePIdx]
    have hlt := (finProdFinEquiv (finProdFinEquiv (ti, tj), u)).isLt
    omega
  simp only [packTileUVPQ, h1, h2, h3, ↓reduceDIte]
  have hEq : (⟨(tilePIdx k b r ti tj u).val - 2 * (k * b) * r, by omega⟩ :
      Fin ((k * k) * b)) = finProdFinEquiv (finProdFinEquiv (ti, tj), u) := by
    ext; simp [tilePIdx]
  rw [hEq, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private theorem packTileUVPQ_tileQ {k b r : ℕ} (U : Matrix (Fin (k * b)) (Fin r) (ZMod 2))
    (V : Matrix (Fin r) (Fin (k * b)) (ZMod 2)) (P Q : Fin k → Fin k → Fin b → ZMod 2)
    (ti tj : Fin k) (v : Fin b) :
    packTileUVPQ U V P Q (tileQIdx k b r ti tj v) = Q ti tj v := by
  have h3 : ¬ ((tileQIdx k b r ti tj v).val < 2 * (k * b) * r + k * k * b) := by simp [tileQIdx]
  have h2 : ¬ ((tileQIdx k b r ti tj v).val < 2 * (k * b) * r) := by omega
  have h1 : ¬ ((tileQIdx k b r ti tj v).val < (k * b) * r) := by
    have hle : (k * b) * r ≤ 2 * (k * b) * r := by
      have hEq : 2 * (k * b) * r = (k * b) * r + (k * b) * r := by ring
      omega
    omega
  simp only [packTileUVPQ, h1, h2, h3, ↓reduceDIte]
  have hEq : (⟨(tileQIdx k b r ti tj v).val - (2 * (k * b) * r + k * k * b), by
      have hlt := (tileQIdx k b r ti tj v).isLt
      have hEq' : tileRigidInputBits k b r = (2 * (k * b) * r + k * k * b) + (k * k) * b := by
        unfold tileRigidInputBits; ring
      omega⟩ : Fin ((k * k) * b)) = finProdFinEquiv (finProdFinEquiv (ti, tj), v) := by
    ext; simp [tileQIdx]
  rw [hEq, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- **Direct Degree-2 Tiled Rigidity Printer (`tileRigidQuadPrinter k b r`):**
Pure homogeneous quadratic `QuadPrinter` computing `(U, V, P, Q) ↦ U * V + assembleTiles P Q`. -/
def tileRigidQuadPrinter (k b r : ℕ) :
    QuadPrinter (tileRigidInputBits k b r) ((k * b) * (k * b)) where
  constBit _ := 0
  lin _ _ := 0
  quad out xIdx yIdx :=
    let ij := (finProdFinEquiv (m := k * b) (n := k * b)).symm out
    let pi := (finProdFinEquiv (m := k) (n := b)).symm ij.1
    let pj := (finProdFinEquiv (m := k) (n := b)).symm ij.2
    if hx : xIdx.val < (k * b) * r then
      if hy1 : (k * b) * r ≤ yIdx.val then
        if hy2 : yIdx.val < 2 * (k * b) * r then
          let it := (finProdFinEquiv (m := k * b) (n := r)).symm ⟨xIdx.val, hx⟩
          let tj := (finProdFinEquiv (m := r) (n := k * b)).symm ⟨yIdx.val - (k * b) * r, by
            have hEq : 2 * (k * b) * r = (k * b) * r + r * (k * b) := by ring
            omega⟩
          if it.1 = ij.1 ∧ it.2 = tj.1 ∧ tj.2 = ij.2 then 1 else 0
        else 0
      else 0
    else if xIdx = tilePIdx k b r pi.1 pj.1 pi.2 ∧ yIdx = tileQIdx k b r pi.1 pj.1 pj.2 then 1
    else 0

/-- Exact evaluation of `tileRigidQuadPrinter k b r` on `(U, V, P, Q)`. -/
theorem tileRigidQuadPrinter_eval {k b r : ℕ}
    (U : Matrix (Fin (k * b)) (Fin r) (ZMod 2))
    (V : Matrix (Fin r) (Fin (k * b)) (ZMod 2))
    (P Q : Fin k → Fin k → Fin b → ZMod 2) :
    (tileRigidQuadPrinter k b r).eval (packTileUVPQ U V P Q) =
      packF2Matrix (U * V + assembleTiles P Q) := by
  funext out
  set x := packTileUVPQ U V P Q
  set ij := (finProdFinEquiv (m := k * b) (n := k * b)).symm out
  set pi := (finProdFinEquiv (m := k) (n := b)).symm ij.1
  set pj := (finProdFinEquiv (m := k) (n := b)).symm ij.2
  unfold QuadPrinter.eval packF2Matrix
  simp only [tileRigidQuadPrinter, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  change (∑ p ∈ upperPairs (tileRigidInputBits k b r),
      (tileRigidQuadPrinter k b r).quad out p.1 p.2 * x p.1 * x p.2) =
    (U * V + assembleTiles P Q) ij.1 ij.2
  let embUV : Fin r → Fin (tileRigidInputBits k b r) × Fin (tileRigidInputBits k b r) :=
    fun t => (tileUIdx k b r ij.1 t, tileVIdx k b r t ij.2)
  let pqPair : Fin (tileRigidInputBits k b r) × Fin (tileRigidInputBits k b r) :=
    (tilePIdx k b r pi.1 pj.1 pi.2, tileQIdx k b r pi.1 pj.1 pj.2)
  have hpq_mem : pqPair ∈ upperPairs (tileRigidInputBits k b r) :=
    (mem_upperPairs _).mpr (tilePIdx_lt_tileQIdx k b r pi.1 pj.1 pi.1 pj.1 pi.2 pj.2)
  have hemb_mem : ∀ t : Fin r, embUV t ∈ upperPairs (tileRigidInputBits k b r) := fun t =>
    (mem_upperPairs _).mpr (tileUIdx_lt_tileVIdx k b r ij.1 t t ij.2)
  have hemb_inj : Function.Injective embUV := by
    intro t₁ t₂ hEq
    have h1 := congrArg (fun p : Fin (tileRigidInputBits k b r) × _ => p.1.val) hEq
    exact congrArg Prod.snd (finProdFinEquiv.injective (Fin.ext h1))
  let SUV : Finset _ := Finset.univ.image embUV
  have hpq_not_SUV : pqPair ∉ SUV := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨t, _, hEq⟩
    have hv := congrArg (fun p : Fin (tileRigidInputBits k b r) × _ => p.1.val) hEq
    simp only [embUV, pqPair, tileUIdx, tilePIdx] at hv
    have hlt := (finProdFinEquiv (ij.1, t)).isLt
    have h2 : 2 * (k * b) * r = (k * b) * r + (k * b) * r := by ring
    omega
  have hsub : insert pqPair SUV ⊆ upperPairs (tileRigidInputBits k b r) := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hS
    · exact hpq_mem
    · rcases Finset.mem_image.mp hS with ⟨t, _, rfl⟩
      exact hemb_mem t
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_insert hpq_not_SUV, Finset.sum_image (fun t₁ _ t₂ _ h => hemb_inj h)]
    have hq_pq : (tileRigidQuadPrinter k b r).quad out pqPair.1 pqPair.2 = 1 := by
      unfold tileRigidQuadPrinter
      dsimp only
      have hnot : ¬ (pqPair.1.val < (k * b) * r) := by
        simp only [pqPair, tilePIdx]
        have h2 : 2 * (k * b) * r = (k * b) * r + (k * b) * r := by ring
        omega
      simp only [hnot, ↓reduceDIte]
      simp [pqPair, ij, pi, pj]
    have hq_uv : ∀ t : Fin r, (tileRigidQuadPrinter k b r).quad out (embUV t).1 (embUV t).2 = 1 := by
      intro t
      unfold tileRigidQuadPrinter
      dsimp only
      have hx : (tileUIdx k b r ij.1 t).val < (k * b) * r := (finProdFinEquiv (ij.1, t)).isLt
      have hy1 : (k * b) * r ≤ (tileVIdx k b r t ij.2).val := by simp [tileVIdx]
      have hy2 : (tileVIdx k b r t ij.2).val < 2 * (k * b) * r := by
        simp only [tileVIdx]
        have hlt := (finProdFinEquiv (t, ij.2)).isLt
        have h2 : 2 * (k * b) * r = (k * b) * r + r * (k * b) := by ring
        omega
      simp only [embUV, hx, hy1, hy2, ↓reduceDIte]
      have hA : (⟨(tileUIdx k b r ij.1 t).val, hx⟩ : Fin ((k * b) * r)) = finProdFinEquiv (ij.1, t) := by
        ext; rfl
      have hB : (⟨(tileVIdx k b r t ij.2).val - (k * b) * r, by
          have hEq : 2 * (k * b) * r = (k * b) * r + r * (k * b) := by ring
          omega⟩ :
          Fin (r * (k * b))) = finProdFinEquiv (t, ij.2) := by
        ext; simp [tileVIdx]
      rw [hA, hB, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      simp [ij]
    rw [hq_pq, one_mul]
    simp_rw [hq_uv, one_mul]
    rw [Matrix.add_apply, Matrix.mul_apply, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun t _ => ?_
      simp [embUV, x, packTileUVPQ_tileU, packTileUVPQ_tileV]
    · simp [pqPair, x, assembleTiles, packTileUVPQ_tileP, packTileUVPQ_tileQ, pi, pj]
  · intro p _ hpNot
    have hq0 : (tileRigidQuadPrinter k b r).quad out p.1 p.2 = 0 := by
      unfold tileRigidQuadPrinter
      dsimp only
      split_ifs with hx hy1 hy2 hcond hpq
      · exfalso
        apply hpNot
        refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ?_)
        set it := (finProdFinEquiv (m := k * b) (n := r)).symm ⟨p.1.val, hx⟩
        set tj := (finProdFinEquiv (m := r) (n := k * b)).symm ⟨p.2.val - (k * b) * r, by
          have hEq : 2 * (k * b) * r = (k * b) * r + r * (k * b) := by ring
          omega⟩
        refine ⟨it.2, Finset.mem_univ _, ?_⟩
        apply Prod.ext
        · apply Fin.ext
          change (finProdFinEquiv (ij.1, it.2)).val = p.1.val
          rw [← hcond.1]
          exact congrArg Fin.val ((finProdFinEquiv (m := k * b) (n := r)).apply_symm_apply ⟨p.1.val, hx⟩)
        · apply Fin.ext
          change (k * b) * r + (finProdFinEquiv (it.2, ij.2)).val = p.2.val
          rw [hcond.2.1, ← hcond.2.2]
          have hv : (finProdFinEquiv (tj.1, tj.2)).val = p.2.val - (k * b) * r := by
            rw [Prod.mk.eta]
            exact congrArg Fin.val ((finProdFinEquiv (m := r) (n := k * b)).apply_symm_apply
              ⟨p.2.val - (k * b) * r, by
                have hEq : 2 * (k * b) * r = (k * b) * r + r * (k * b) := by ring
                omega⟩)
          omega
      · rfl
      · rfl
      · rfl
      · exfalso
        apply hpNot
        exact Finset.mem_insert_self _ _ |> fun hm => by
          have hEq : p = pqPair := Prod.ext hpq.1 hpq.2
          rwa [hEq]
      · rfl
    simp [hq0]

/-- **Every Target Avoiding `tileRigidQuadPrinter k b r` is Unconditionally Tile-Rank-1 Rigid
(hence 1-per-Tile Rigid Against `k² = N² / b²` Sparse Corruptions)!** -/
theorem avoid_tileRigidQuadPrinter_rigid {k b r : ℕ}
    (y : Fin ((k * b) * (k * b)) → ZMod 2)
    (hAvoid : (tileRigidQuadPrinter k b r).Avoids y) :
    IsTileRankOneRigidMatrix k b r (unpackF2Matrix y) ∧
    IsTileRigidMatrix k b r (unpackF2Matrix y) := by
  have h1 : IsTileRankOneRigidMatrix k b r (unpackF2Matrix y) := by
    intro L E ⟨U, V, hL⟩ hE hEq
    have hPQ : ∃ P Q : Fin k → Fin k → Fin b → ZMod 2, E = assembleTiles P Q := by
      have hchoose : ∀ ti tj : Fin k,
          ∃ (p q : Fin b → ZMod 2), ∀ u v : Fin b, tileSub E ti tj u v = p u * q v := by
        intro ti tj
        rcases hE ti tj with ⟨A, B, hAB⟩
        refine ⟨fun u => A u 0, fun v => B 0 v, fun u v => ?_⟩
        rw [hAB, Matrix.mul_apply, Fin.sum_univ_one]
      choose P Q hPQ using hchoose
      refine ⟨P, Q, ?_⟩
      ext i j
      set pi := (finProdFinEquiv (m := k) (n := b)).symm i
      set pj := (finProdFinEquiv (m := k) (n := b)).symm j
      have hsub := hPQ pi.1 pj.1 pi.2 pj.2
      simp only [tileSub, Matrix.of_apply, Prod.mk.eta] at hsub
      have hpi : finProdFinEquiv pi = i := (finProdFinEquiv (m := k) (n := b)).apply_symm_apply i
      have hpj : finProdFinEquiv pj = j := (finProdFinEquiv (m := k) (n := b)).apply_symm_apply j
      rw [hpi, hpj] at hsub
      exact hsub
    rcases hPQ with ⟨P, Q, rfl⟩
    apply hAvoid (packTileUVPQ U V P Q)
    rw [tileRigidQuadPrinter_eval, ← hL, ← hEq, packF2Matrix_unpackF2Matrix]
  exact ⟨h1, isTileRankOneRigidMatrix_imp_isTileRigidMatrix h1⟩

/-- Exact `4 / 3×` linear stretch (`48 k² < 64 k²`) for `tileRigidQuadPrinter k 8 (2 * k)` (`N = 8 k`). -/
theorem tileRigidQuadPrinter_linear_stretch_b8 (k : ℕ) (hk : 1 ≤ k) :
    tileRigidInputBits k 8 (2 * k) = 48 * (k * k) ∧
    (k * 8) * (k * 8) = 64 * (k * k) ∧
    tileRigidInputBits k 8 (2 * k) < (k * 8) * (k * 8) := by
  unfold tileRigidInputBits
  refine ⟨by ring, by ring, ?_⟩
  have hk2 : 1 ≤ k * k := Nat.mul_le_mul hk hk
  nlinarith

/-- Pigeonhole existence of a tile-rigid avoiding target for `tileRigidQuadPrinter k 8 (2 * k)`. -/
theorem exists_avoid_tileRigidQuadPrinter_b8 (k : ℕ) (hk : 1 ≤ k) :
    ∃ y : Fin ((k * 8) * (k * 8)) → ZMod 2,
      (tileRigidQuadPrinter k 8 (2 * k)).Avoids y ∧
      IsTileRankOneRigidMatrix k 8 (2 * k) (unpackF2Matrix y) ∧
      IsTileRigidMatrix k 8 (2 * k) (unpackF2Matrix y) := by
  have hlt := (tileRigidQuadPrinter_linear_stretch_b8 k hk).2.2
  have hEx : ∃ y : Fin ((k * 8) * (k * 8)) → ZMod 2,
      (tileRigidQuadPrinter k 8 (2 * k)).Avoids y := by
    by_contra hno
    push Not at hno
    have hsurj : Function.Surjective (tileRigidQuadPrinter k 8 (2 * k)).eval := fun y => by
      by_contra hnone; exact hno y (fun x hx => hnone ⟨x, hx⟩)
    have hle := Fintype.card_le_of_surjective _ hsurj
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card] at hle
    have hpow := Nat.pow_lt_pow_right (by decide : 1 < 2) hlt
    omega
  obtain ⟨y, hy⟩ := hEx
  exact ⟨y, hy, avoid_tileRigidQuadPrinter_rigid y hy⟩

/-- **Kikuchi Spectral Wiring for Tiled Rigidity:** Any `KikuchiAvoidCert` for
`tileRigidQuadPrinter k b r` certifies a tile-rank-1 & 1-per-tile rigid `𝔽₂` matrix! -/
theorem kikuchiCert_tileRigidQuadPrinter_rigid {k b r : ℕ}
    {y : Fin ((k * b) * (k * b)) → ZMod 2}
    (cert : KikuchiAvoidCert (tileRigidQuadPrinter k b r) y) :
    IsTileRankOneRigidMatrix k b r (unpackF2Matrix y) ∧
    IsTileRigidMatrix k b r (unpackF2Matrix y) :=
  avoid_tileRigidQuadPrinter_rigid y (kikuchiCert_sound cert)

/-- **Syzygy Wiring for Tiled Rigidity:** Any `SyzygyDegDCert` for `tileRigidQuadPrinter k b r`
certifies a tile-rank-1 & 1-per-tile rigid `𝔽₂` matrix! -/
theorem syzygyCert_tileRigidQuadPrinter_rigid {D k b r : ℕ}
    {y : Fin ((k * b) * (k * b)) → ZMod 2}
    (cert : SyzygyDegDCert D (tileRigidQuadPrinter k b r) y) :
    IsTileRankOneRigidMatrix k b r (unpackF2Matrix y) ∧
    IsTileRigidMatrix k b r (unpackF2Matrix y) :=
  avoid_tileRigidQuadPrinter_rigid y (syzygyDegDCert_sound cert)


/-! ## Section 2 — Exact Degree-3 (`L · M(x) · R`) & `NC⁰_4` Perfect Randomized Encodings -/

/-! ### 2A. General `PerfectRandEnc` Framework & Fundamental Laws -/

/-- **Stretch-Preserving Perfect Randomized Encoding (`PerfectRandEnc f ρ`):**
Encodes `f : (Fin m → ZMod 2) → (Fin N → ZMod 2)` using `ρ` random bits into `ρ + N` output bits,
with exact correctness `dec (enc x r) = f x` and exact fiber surjectivity
`dec z = f x → ∃ r, enc x r = z`. -/
structure PerfectRandEnc {m N : ℕ} (f : (Fin m → ZMod 2) → (Fin N → ZMod 2)) (ρ : ℕ) where
  enc : (Fin m → ZMod 2) → (Fin ρ → ZMod 2) → (Fin (ρ + N) → ZMod 2)
  dec : (Fin (ρ + N) → ZMod 2) → (Fin N → ZMod 2)
  correct : ∀ x r, dec (enc x r) = f x
  fiber_surj : ∀ x z, dec z = f x → ∃ r, enc x r = z

/-- **Fundamental Law 1 (Avoidance Soundness & Exact Equivalence):**
`z` avoids `R.enc` (over all `(x, r)`) IF AND ONLY IF `R.dec z` strictly avoids `f`! -/
theorem perfectRandEnc_avoid_iff {m N ρ : ℕ}
    {f : (Fin m → ZMod 2) → (Fin N → ZMod 2)} (R : PerfectRandEnc f ρ)
    (z : Fin (ρ + N) → ZMod 2) :
    (∀ x r, R.enc x r ≠ z) ↔ (∀ x, f x ≠ R.dec z) := by
  constructor
  · intro hAvoid x hx
    obtain ⟨r, hr⟩ := R.fiber_surj x z hx.symm
    exact hAvoid x r hr
  · intro hAvoid x r hxr
    apply hAvoid x
    rw [← hxr, R.correct]

theorem perfectRandEnc_avoid_sound {m N ρ : ℕ}
    {f : (Fin m → ZMod 2) → (Fin N → ZMod 2)} (R : PerfectRandEnc f ρ)
    (z : Fin (ρ + N) → ZMod 2) (hAvoid : ∀ x r, R.enc x r ≠ z) :
    ∀ x, f x ≠ R.dec z :=
  (perfectRandEnc_avoid_iff R z).mp hAvoid

/-- **Fundamental Law 2 (Exact Stretch Preservation):**
Adding `ρ` random input bits and `ρ` output bits preserves exact additive stretch `N - m`
and strict stretching `m < N ↔ m + ρ < ρ + N`. -/
theorem perfectRandEnc_stretch_preserved (m N ρ : ℕ) :
    (ρ + N) - (m + ρ) = N - m ∧ (m < N ↔ m + ρ < ρ + N) := by
  omega

/-- **Fundamental Law 3 (Automatic Balancedness & Fiber Bijectivity for Non-Constant 1-Bit `f`):**
For any non-constant 1-bit function `f`, EVERY `PerfectRandEnc f ρ` has both fibers of exact size
`2 ^ ρ`, and `r ↦ R.enc x r` is a BIJECTION onto `{z | R.dec z 0 = f x 0}` for EVERY `x`! -/
theorem perfectRandEnc_balanced_and_bijective {m ρ : ℕ}
    {f : (Fin m → ZMod 2) → (Fin 1 → ZMod 2)} (R : PerfectRandEnc f ρ)
    (hx0 : ∃ x₀, f x₀ 0 = 0) (hx1 : ∃ x₁, f x₁ 0 = 1) :
    (Finset.univ.filter fun z : Fin (ρ + 1) → ZMod 2 => R.dec z 0 = 0).card = 2 ^ ρ ∧
    (Finset.univ.filter fun z : Fin (ρ + 1) → ZMod 2 => R.dec z 0 = 1).card = 2 ^ ρ ∧
    ∀ x : Fin m → ZMod 2,
      Function.Injective (R.enc x) ∧
      Finset.univ.image (R.enc x) =
        Finset.univ.filter fun z : Fin (ρ + 1) → ZMod 2 => R.dec z 0 = f x 0 := by
  classical
  have himg_eq : ∀ x : Fin m → ZMod 2,
      Finset.univ.image (R.enc x) =
        Finset.univ.filter fun z : Fin (ρ + 1) → ZMod 2 => R.dec z 0 = f x 0 := by
    intro x
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨r, rfl⟩
      exact congrFun (R.correct x r) 0
    · intro hz
      have hz' : R.dec z = f x := funext fun i => by fin_cases i; exact hz
      exact R.fiber_surj x z hz'
  have hle_fib : ∀ x : Fin m → ZMod 2,
      (Finset.univ.filter fun z : Fin (ρ + 1) → ZMod 2 => R.dec z 0 = f x 0).card ≤ 2 ^ ρ := by
    intro x
    rw [← himg_eq x]
    calc (Finset.univ.image (R.enc x)).card
        ≤ (Finset.univ : Finset (Fin ρ → ZMod 2)).card := Finset.card_image_le
      _ = 2 ^ ρ := by simp [Fintype.card_fin, ZMod.card]
  rcases hx0 with ⟨x₀, hx₀⟩
  rcases hx1 with ⟨x₁, hx₁⟩
  have hle0 : (Finset.univ.filter fun z : Fin (ρ + 1) → ZMod 2 => R.dec z 0 = 0).card ≤ 2 ^ ρ := by
    simpa [hx₀] using hle_fib x₀
  have hle1 : (Finset.univ.filter fun z : Fin (ρ + 1) → ZMod 2 => R.dec z 0 = 1).card ≤ 2 ^ ρ := by
    simpa [hx₁] using hle_fib x₁
  have hsum :
      (Finset.univ.filter fun z : Fin (ρ + 1) → ZMod 2 => R.dec z 0 = 0).card +
      (Finset.univ.filter fun z : Fin (ρ + 1) → ZMod 2 => R.dec z 0 = 1).card = 2 ^ (ρ + 1) := by
    have h1 : (Finset.univ.filter fun z : Fin (ρ + 1) → ZMod 2 => R.dec z 0 = 1) =
        (Finset.univ.filter fun z : Fin (ρ + 1) → ZMod 2 => ¬ (R.dec z 0 = 0)) := by
      ext z; simp [f2_ne_zero_iff]
    rw [h1, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, ZMod.card]
  have hpow : 2 ^ (ρ + 1) = 2 ^ ρ + 2 ^ ρ := by rw [pow_succ]; ring
  have hc0 : (Finset.univ.filter fun z : Fin (ρ + 1) → ZMod 2 => R.dec z 0 = 0).card = 2 ^ ρ := by
    omega
  have hc1 : (Finset.univ.filter fun z : Fin (ρ + 1) → ZMod 2 => R.dec z 0 = 1).card = 2 ^ ρ := by
    omega
  refine ⟨hc0, hc1, fun x => ⟨?_, himg_eq x⟩⟩
  have hcard_img : (Finset.univ.image (R.enc x)).card = (Finset.univ : Finset (Fin ρ → ZMod 2)).card := by
    rw [himg_eq x, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    rcases f2_eq_zero_or_one (f x 0) with h | h <;> simp [h, hc0, hc1]
  have hinjOn := Finset.injOn_of_card_image_eq hcard_img
  intro r₁ r₂ hEq
  exact hinjOn (Finset.mem_univ r₁) (Finset.mem_univ r₂) hEq

/-- **Fundamental Law 4 (Composition of Perfect Randomized Encodings):**
Composing `R₁ : PerfectRandEnc f ρ₁` with `R₂ : PerfectRandEnc (uncurry R₁.enc) ρ₂` yields a
`PerfectRandEnc f (ρ₂ + ρ₁)`! -/
def perfectRandEnc_comp {m N ρ₁ ρ₂ : ℕ}
    {f : (Fin m → ZMod 2) → (Fin N → ZMod 2)}
    (R₁ : PerfectRandEnc f ρ₁)
    (R₂ : PerfectRandEnc (fun xr : Fin (m + ρ₁) → ZMod 2 => R₁.enc (fstF2 xr) (sndF2 xr)) ρ₂) :
    PerfectRandEnc f (ρ₂ + ρ₁) where
  enc x r :=
    let r₂ := fstF2 r
    let r₁ := sndF2 r
    fun i => R₂.enc (joinF2 x r₁) r₂ (Fin.cast (by omega) i)
  dec z :=
    R₁.dec (R₂.dec (fun i => z (Fin.cast (by omega) i)))
  correct x r := by
    have hcast : (fun i : Fin (ρ₂ + (ρ₁ + N)) =>
        R₂.enc (joinF2 x (sndF2 r)) (fstF2 r)
          (Fin.cast (by omega : (ρ₂ + ρ₁) + N = ρ₂ + (ρ₁ + N))
            (Fin.cast (by omega : ρ₂ + (ρ₁ + N) = (ρ₂ + ρ₁) + N) i))) =
        R₂.enc (joinF2 x (sndF2 r)) (fstF2 r) := by
      funext i; simp
    rw [hcast, R₂.correct, fstF2_joinF2, sndF2_joinF2, R₁.correct]
  fiber_surj x z hz := by
    let z' : Fin (ρ₂ + (ρ₁ + N)) → ZMod 2 := fun i => z (Fin.cast (by omega) i)
    obtain ⟨r₁, hr₁⟩ := R₁.fiber_surj x (R₂.dec z') hz
    have hz₂ : R₂.dec z' = R₁.enc (fstF2 (joinF2 x r₁)) (sndF2 (joinF2 x r₁)) := by
      rw [fstF2_joinF2, sndF2_joinF2, hr₁]
    obtain ⟨r₂, hr₂⟩ := R₂.fiber_surj (joinF2 x r₁) z' hz₂
    refine ⟨joinF2 r₂ r₁, funext fun i => ?_⟩
    simp only [fstF2_joinF2, sndF2_joinF2, hr₂, z']
    simp

/-- Pack `N` vectors of length `k` into `Fin (N * k) → ZMod 2`. -/
def packF2Blocks {N k : ℕ} (bs : Fin N → Fin k → ZMod 2) : Fin (N * k) → ZMod 2 :=
  fun idx =>
    let p := (finProdFinEquiv (m := N) (n := k)).symm idx
    bs p.1 p.2

/-- Extract the `i`-th `k`-bit block from `Fin (N * k) → ZMod 2`. -/
def unpackF2Block {N k : ℕ} (z : Fin (N * k) → ZMod 2) (i : Fin N) : Fin k → ZMod 2 :=
  fun j => z (finProdFinEquiv (i, j))

@[simp] theorem unpackF2Block_packF2Blocks {N k : ℕ} (bs : Fin N → Fin k → ZMod 2) (i : Fin N) :
    unpackF2Block (packF2Blocks bs) i = bs i := by
  funext j; simp [unpackF2Block, packF2Blocks]

@[simp] theorem packF2Blocks_unpackF2Block {N k : ℕ} (z : Fin (N * k) → ZMod 2) :
    packF2Blocks (unpackF2Block z) = z := by
  funext idx; simp only [packF2Blocks, unpackF2Block, Prod.mk.eta, Equiv.apply_symm_apply]

/-- **Fundamental Law 5 (Parallel Tuple Product `perfectRandEnc_pi`):**
Given `N` scalar functions `f i : (Fin m → ZMod 2) → ZMod 2` and a `PerfectRandEnc` with `ρ` random
bits for each coordinate `i : Fin N`, running all `N` encodings in parallel with independent
randomness gives a `PerfectRandEnc` for the `N`-output vector function `fun x i => f i x` with
`N * ρ` random bits and exact stretch `(N * ρ + N) - (m + N * ρ) = N - m`! -/
def perfectRandEnc_pi {m N ρ : ℕ}
    (f : Fin N → (Fin m → ZMod 2) → ZMod 2)
    (R : ∀ i : Fin N, PerfectRandEnc (fun x (_ : Fin 1) => f i x) ρ) :
    PerfectRandEnc (fun x i => f i x) (N * ρ) where
  enc x r :=
    fun idx =>
      packF2Blocks (fun i : Fin N => (R i).enc x (unpackF2Block r i))
        (Fin.cast (by ring : N * ρ + N = N * (ρ + 1)) idx)
  dec z :=
    fun i =>
      (R i).dec (unpackF2Block (fun idx => z (Fin.cast (by ring : N * (ρ + 1) = N * ρ + N) idx)) i) 0
  correct x r := by
    funext i
    have hre : (fun idx : Fin (N * (ρ + 1)) =>
        packF2Blocks (fun j : Fin N => (R j).enc x (unpackF2Block r j))
          (Fin.cast (by ring : N * ρ + N = N * (ρ + 1))
            (Fin.cast (by ring : N * (ρ + 1) = N * ρ + N) idx))) =
        packF2Blocks (fun j : Fin N => (R j).enc x (unpackF2Block r j)) := by
      funext idx; simp
    rw [hre, unpackF2Block_packF2Blocks]
    exact congrFun ((R i).correct x (unpackF2Block r i)) 0
  fiber_surj x z hz := by
    let zblk : Fin N → Fin (ρ + 1) → ZMod 2 :=
      unpackF2Block (fun idx => z (Fin.cast (by ring : N * (ρ + 1) = N * ρ + N) idx))
    have hex : ∀ i : Fin N, ∃ ri : Fin ρ → ZMod 2, (R i).enc x ri = zblk i := by
      intro i
      apply (R i).fiber_surj x (zblk i)
      funext j; fin_cases j
      exact congrFun hz i
    choose rblk hrblk using hex
    refine ⟨packF2Blocks rblk, funext fun idx => ?_⟩
    have hstep : (fun i : Fin N => (R i).enc x (unpackF2Block (packF2Blocks rblk) i)) = zblk := by
      funext i; rw [unpackF2Block_packF2Blocks, hrblk i]
    rw [hstep]
    change packF2Blocks zblk (Fin.cast (by ring : N * ρ + N = N * (ρ + 1)) idx) = z idx
    simp only [zblk, packF2Blocks_unpackF2Block]
    simp

/-! ### 2B. Exact Ishai–Kushilevitz (2002) `L · M(x) · R` Bijection Theorem for ALL `n : ℕ` -/

/-- A `(n + 1) × (n + 1)` matrix over `ZMod 2` is **unit-subdiagonal Hessenberg** if its
subdiagonal (`i = j + 1`) is identically `1` and all entries strictly below (`j + 1 < i`) are `0`. -/
def IsUnitHessenberg {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)) : Prop :=
  (∀ i j : Fin (n + 1), i.val = j.val + 1 → M i j = 1) ∧
  (∀ i j : Fin (n + 1), j.val + 1 < i.val → M i j = 0)

/-- Upper-unitriangular `(n + 1) × (n + 1)` matrix built from `l : Fin (n + 1) → Fin (n + 1) → ZMod 2`. -/
def mkL {n : ℕ} (l : Fin (n + 1) → Fin (n + 1) → ZMod 2) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2) :=
  Matrix.of fun i j => if i = j then 1 else if i < j then l i j else 0

/-- Last-column upper-unitriangular `(n + 1) × (n + 1)` matrix `I + (r in last col)`. -/
def mkR {n : ℕ} (r : Fin n → ZMod 2) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2) :=
  Matrix.of fun i j =>
    if i = j then 1
    else if h : i.val < n ∧ j = Fin.last n then r ⟨i.val, h.1⟩
    else 0

theorem det_mkL {n : ℕ} (l : Fin (n + 1) → Fin (n + 1) → ZMod 2) : (mkL l).det = 1 := by
  have htri : (mkL l).BlockTriangular id := by
    intro i j hij
    have hne : i ≠ j := ne_of_gt hij
    have hnot : ¬ (i < j) := not_lt.mpr (le_of_lt hij)
    simp [mkL, hne, hnot]
  rw [Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_eq_one fun i _ => by simp [mkL]

theorem det_mkR {n : ℕ} (r : Fin n → ZMod 2) : (mkR r).det = 1 := by
  have htri : (mkR r).BlockTriangular id := by
    intro i j hij
    have hne : i ≠ j := ne_of_gt hij
    have hnot : ¬ (i.val < n ∧ j = Fin.last n) := by
      rintro ⟨_, rfl⟩
      exact absurd hij (not_lt.mpr (Fin.le_last i))
    simp [mkR, hne, hnot]
  rw [Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_eq_one fun i _ => by simp [mkR]

theorem isUnitHessenberg_mkL_mul {n : ℕ} (l : Fin (n + 1) → Fin (n + 1) → ZMod 2)
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)} (hM : IsUnitHessenberg M) :
    IsUnitHessenberg (mkL l * M) := by
  constructor
  · intro i j hij
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [mkL, hM.1 i j hij]
    · intro t _ hti
      by_cases hlt : t < i
      · have hne : i ≠ t := ne_of_gt hlt
        have hnot : ¬ (i < t) := not_lt.mpr (le_of_lt hlt)
        simp [mkL, hne, hnot]
      · have hgt : i < t := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hti)
        have hbel : j.val + 1 < t.val := by
          have : i.val < t.val := hgt
          omega
        rw [hM.2 t j hbel, mul_zero]
    · intro h; exact (h (Finset.mem_univ i)).elim
  · intro i j hij
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases hlt : t < i
    · have hne : i ≠ t := ne_of_gt hlt
      have hnot : ¬ (i < t) := not_lt.mpr (le_of_lt hlt)
      simp [mkL, hne, hnot]
    · have hle : i.val ≤ t.val := not_lt.mp hlt
      rw [hM.2 t j (by omega), mul_zero]

/-- `mkR r` leaves columns `j ≠ Fin.last n` untouched! -/
theorem mul_mkR_of_ne_last {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2))
    (r : Fin n → ZMod 2) (i j : Fin (n + 1)) (hj : j ≠ Fin.last n) :
    (A * mkR r) i j = A i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · simp [mkR]
  · intro t _ htj
    simp [mkR, htj, hj]
  · intro h; exact (h (Finset.mem_univ j)).elim

theorem isUnitHessenberg_mul_mkR {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)}
    (hA : IsUnitHessenberg A) (r : Fin n → ZMod 2) :
    IsUnitHessenberg (A * mkR r) := by
  constructor
  · intro i j hij
    have hj : j ≠ Fin.last n := by intro h; subst h; simp only [Fin.val_last] at hij; omega
    rw [mul_mkR_of_ne_last A r i j hj]
    exact hA.1 i j hij
  · intro i j hij
    have hj : j ≠ Fin.last n := by intro h; subst h; simp only [Fin.val_last] at hij; omega
    rw [mul_mkR_of_ne_last A r i j hj]
    exact hA.2 i j hij

/-- **Exact Top-Right Determinant Difference Identity for Unit-Hessenberg Matrices over `ZMod 2`:**
If two `IsUnitHessenberg` matrices `W` and `Z` agree on EVERY entry except possibly `(0, Fin.last n)`,
then `W.det + Z.det = W 0 (Fin.last n) + Z 0 (Fin.last n)`! -/
theorem det_add_of_unitHessenberg_agree_except_topRight {n : ℕ}
    {W Z : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)}
    (hW : IsUnitHessenberg W) (hZ : IsUnitHessenberg Z)
    (hAgree : ∀ i j : Fin (n + 1), ¬ (i = 0 ∧ j = Fin.last n) → W i j = Z i j) :
    W.det + Z.det = W 0 (Fin.last n) + Z 0 (Fin.last n) := by
  -- Define the unique cyclic shift `σ₀` mapping `Fin.last n ↦ 0` and `j < n ↦ j + 1`.
  let σ₀ : Equiv.Perm (Fin (n + 1)) :=
    { toFun := fun j => if h : j.val < n then ⟨j.val + 1, by omega⟩ else 0
      invFun := fun i => if h : 0 < i.val then ⟨i.val - 1, by omega⟩ else Fin.last n
      left_inv := fun j => by
        by_cases hj : j.val < n
        · simp only [hj, ↓reduceDIte]
          have hpos : 0 < j.val + 1 := by omega
          simp only [hpos, ↓reduceDIte]
          ext; simp
        · have hlast : j.val = n := by omega
          simp only [hj, ↓reduceDIte]
          have h0 : ¬ (0 < (0 : Fin (n + 1)).val) := by simp
          simp only [h0, ↓reduceDIte]
          ext; simp [hlast]
      right_inv := fun i => by
        by_cases hi : 0 < i.val
        · simp only [hi, ↓reduceDIte]
          have hlt : i.val - 1 < n := by omega
          simp only [hlt, ↓reduceDIte]
          ext; dsimp; omega
        · have hi0 : i.val = 0 := by omega
          simp only [hi, ↓reduceDIte]
          have hnot : ¬ ((Fin.last n).val < n) := by simp
          simp only [hnot, ↓reduceDIte]
          ext; simp [hi0] }
  have hσ₀_last : σ₀ (Fin.last n) = 0 := by
    change (if h : (Fin.last n).val < n then _ else 0) = 0
    simp
  have hσ₀_lt : ∀ j : Fin (n + 1), j ≠ Fin.last n → (σ₀ j).val = j.val + 1 := by
    intro j hj
    have hlt : j.val < n := by
      have := j.isLt
      have hne : j.val ≠ n := fun h => hj (Fin.ext h)
      omega
    change (if h : j.val < n then (⟨j.val + 1, by omega⟩ : Fin (n + 1)) else 0).val = j.val + 1
    simp [hlt]
  have hprod_σ₀ : ∀ {M : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)},
      IsUnitHessenberg M → (∏ j : Fin (n + 1), M (σ₀ j) j) = M 0 (Fin.last n) := by
    intro M hM
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (Fin.last n)), hσ₀_last]
    have hrest : (∏ j ∈ Finset.univ.erase (Fin.last n), M (σ₀ j) j) = 1 :=
      Finset.prod_eq_one fun j hj => hM.1 (σ₀ j) j (hσ₀_lt j (Finset.ne_of_mem_erase hj))
    rw [hrest, mul_one]
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_add_distrib]
  simp_rw [f2_units_zsmul]
  rw [Finset.sum_eq_single σ₀]
  · rw [hprod_σ₀ hW, hprod_σ₀ hZ]
  · intro σ _ hne
    by_cases hlast : σ (Fin.last n) = 0
    · -- Since `σ ≠ σ₀` and `σ (last n) = 0`, some `j < n` MUST have `j.val + 1 < (σ j).val`!
      have hex : ∃ j : Fin (n + 1), j.val + 1 < (σ j).val := by
        by_contra hall
        push Not at hall
        -- Sum values over `Finset.univ.erase (Fin.last n)`: `∑_{j < n} (σ j).val = ∑_{j < n} (j.val + 1)`.
        have hsum_eq :
            (∑ j ∈ Finset.univ.erase (Fin.last n), (σ j).val) =
              ∑ j ∈ Finset.univ.erase (Fin.last n), (j.val + 1) := by
          have htot : (∑ j : Fin (n + 1), (σ j).val) = ∑ j : Fin (n + 1), j.val :=
            Equiv.sum_comp σ (fun i : Fin (n + 1) => i.val)
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last n)), hlast] at htot
          have htotR : (∑ j : Fin (n + 1), j.val) =
              (∑ j ∈ Finset.univ.erase (Fin.last n), (j.val + 1)) - 0 := by
            have h1 : (∑ j : Fin (n + 1), j.val) = (∑ j : Fin (n + 1), (σ₀ j).val) :=
              (Equiv.sum_comp σ₀ (fun i : Fin (n + 1) => i.val)).symm
            rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last n)), hσ₀_last]
            simp only [Fin.val_zero, zero_add, Nat.sub_zero]
            exact Finset.sum_congr rfl fun j hj => hσ₀_lt j (Finset.ne_of_mem_erase hj)
          simp only [Fin.val_zero, zero_add, Nat.sub_zero] at htot htotR
          omega
        have hle_each : ∀ j ∈ Finset.univ.erase (Fin.last n), (σ j).val ≤ j.val + 1 :=
          fun j _ => hall j
        have heq_each : ∀ j ∈ Finset.univ.erase (Fin.last n), (σ j).val = j.val + 1 := by
          intro j hj
          by_contra hneq
          have hlt : (σ j).val < j.val + 1 := lt_of_le_of_ne (hle_each j hj) hneq
          have hstrict := Finset.sum_lt_sum hle_each ⟨j, hj, hlt⟩
          omega
        apply hne
        ext j
        by_cases hj : j = Fin.last n
        · rw [hj, hlast, hσ₀_last]
        · rw [heq_each j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩), hσ₀_lt j hj]
      obtain ⟨j₀, hj₀⟩ := hex
      have hW0 : (∏ j : Fin (n + 1), W (σ j) j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) (hW.2 (σ j₀) j₀ hj₀)
      have hZ0 : (∏ j : Fin (n + 1), Z (σ j) j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) (hZ.2 (σ j₀) j₀ hj₀)
      rw [hW0, hZ0, add_zero]
    · have hprod_eq : (∏ j : Fin (n + 1), W (σ j) j) = ∏ j : Fin (n + 1), Z (σ j) j := by
        refine Finset.prod_congr rfl fun j _ => hAgree (σ j) j ?_
        rintro ⟨h0, rfl⟩
        exact hlast h0
      rw [hprod_eq, f2_add_self]
  · intro h; exact (h (Finset.mem_univ σ₀)).elim

/-- Forward recursion solving for `l i k` (`i < k`) in `mkL l * M = Z` (columns `0..n-1`). -/
def solveLRec {n : ℕ} (M Z : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2))
    (i : Fin (n + 1)) : ℕ → ZMod 2
  | 0 => 0
  | j + 1 =>
    if hj : j < n then
      if i.val ≤ j then
        Z i ⟨j, by omega⟩ + M i ⟨j, by omega⟩ +
          ∑ t : Fin (j + 1),
            if i.val < t.val then
              solveLRec M Z i t.val * M ⟨t.val, by omega⟩ ⟨j, by omega⟩
            else 0
      else 0
    else 0
termination_by k => k
decreasing_by exact t.isLt

def solveL {n : ℕ} (M Z : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)) :
    Fin (n + 1) → Fin (n + 1) → ZMod 2 :=
  fun i k => solveLRec M Z i k.val

/-- Exact entry identity for `(mkL l * M) i j` when `i ≤ j < n` and `M` is `IsUnitHessenberg`. -/
private theorem mkL_mul_entry_lt_last {n : ℕ}
    (l : Fin (n + 1) → Fin (n + 1) → ZMod 2)
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)} (hM : IsUnitHessenberg M)
    (i j : Fin (n + 1)) (hij : i.val ≤ j.val) (hj : j.val < n) :
    (mkL l * M) i j =
      l i ⟨j.val + 1, by omega⟩ + M i j +
        ∑ t : Fin (j.val + 1),
          if i.val < t.val then l i ⟨t.val, by omega⟩ * M ⟨t.val, by omega⟩ j else 0 := by
  rw [Matrix.mul_apply]
  let j1 : Fin (n + 1) := ⟨j.val + 1, by omega⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j1)]
  have hj1_lt : i < j1 := by change i.val < j.val + 1; omega
  have hj1_ne : i ≠ j1 := ne_of_lt hj1_lt
  have hterm_j1 : (mkL l) i j1 * M j1 j = l i j1 := by
    simp [mkL, hj1_ne, hj1_lt, hM.1 j1 j rfl]
  rw [hterm_j1]
  have hsum_rest :
      (∑ t ∈ Finset.univ.erase j1, mkL l i t * M t j) =
        M i j + ∑ t : Fin (j.val + 1),
          if i.val < t.val then l i ⟨t.val, by omega⟩ * M ⟨t.val, by omega⟩ j else 0 := by
    have hsplit : (∑ t ∈ Finset.univ.erase j1, mkL l i t * M t j) =
        ∑ t : Fin (j.val + 1), mkL l i ⟨t.val, by omega⟩ * M ⟨t.val, by omega⟩ j := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun t : Fin (n + 1) => t.val < j.val + 1)
          (Finset.univ.erase j1))]
      · refine Finset.sum_bij (fun t ht => ⟨t.val, (Finset.mem_filter.mp ht).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro t₁ _ t₂ _ hEq; exact Fin.ext (by simpa using congrArg Fin.val hEq)
        · intro t _
          refine ⟨⟨t.val, by omega⟩, ?_, by ext; rfl⟩
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
          refine ⟨?_, t.isLt⟩
          intro hEq; have := congrArg Fin.val hEq; dsimp [j1] at this; omega
        · intro t _; rfl
      · intro t ht hnot
        have hne_j1 : t ≠ j1 := (Finset.mem_erase.mp ht).1
        have hge : j.val + 1 ≤ t.val := by
          by_contra hlt; apply hnot; exact Finset.mem_filter.mpr ⟨ht, by omega⟩
        have hgt : j.val + 1 < t.val := by
          have hne_val : t.val ≠ j.val + 1 := fun h => hne_j1 (Fin.ext h)
          omega
        rw [hM.2 t j hgt, mul_zero]
    rw [hsplit]
    let iFin : Fin (j.val + 1) := ⟨i.val, by omega⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iFin)]
    have hi_term : mkL l i ⟨iFin.val, by omega⟩ * M ⟨iFin.val, by omega⟩ j = M i j := by
      have hEq : (⟨iFin.val, by omega⟩ : Fin (n + 1)) = i := Fin.ext rfl
      rw [hEq]; simp [mkL]
    rw [hi_term]
    congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iFin)]
    simp only [iFin, lt_irrefl, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hne_val : t.val ≠ i.val := fun h => (Finset.mem_erase.mp ht).1 (Fin.ext h)
    by_cases hit : i.val < t.val
    · have hne' : i ≠ ⟨t.val, by omega⟩ := fun h => hne_val (congrArg Fin.val h).symm
      have hlt' : i < ⟨t.val, by omega⟩ := hit
      simp [mkL, hit, hne', hlt']
    · have hne' : i ≠ ⟨t.val, by omega⟩ := fun h => hne_val (congrArg Fin.val h).symm
      have hnot' : ¬ (i < (⟨t.val, by omega⟩ : Fin (n + 1))) := hit
      simp [mkL, hit, hne', hnot']
  rw [hsum_rest]; ring

theorem mkL_solveL_mul_eq {n : ℕ} {M Z : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)}
    (hM : IsUnitHessenberg M) (hZ : IsUnitHessenberg Z)
    (i j : Fin (n + 1)) (hj : j.val < n) :
    (mkL (solveL M Z) * M) i j = Z i j := by
  by_cases hij : i.val ≤ j.val
  · rw [mkL_mul_entry_lt_last (solveL M Z) hM i j hij hj]
    unfold solveL
    dsimp only
    rw [solveLRec]
    simp only [hj, hij, ↓reduceDIte, ↓reduceIte]
    have hEqJ : (⟨j.val, by omega⟩ : Fin (n + 1)) = j := Fin.ext rfl
    rw [hEqJ]
    ring_nf
    simp [show (2 : ZMod 2) = 0 by decide]
  · have hA := isUnitHessenberg_mkL_mul (solveL M Z) hM
    by_cases hsub : i.val = j.val + 1
    · rw [hA.1 i j hsub, hZ.1 i j hsub]
    · have hbel : j.val + 1 < i.val := by omega
      rw [hA.2 i j hbel, hZ.2 i j hbel]

theorem solveL_unique {n : ℕ} (l : Fin (n + 1) → Fin (n + 1) → ZMod 2)
    {M Z : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)} (hM : IsUnitHessenberg M)
    (hMatch : ∀ i j : Fin (n + 1), j.val < n → (mkL l * M) i j = Z i j)
    (i k : Fin (n + 1)) (hik : i < k) :
    l i k = solveL M Z i k := by
  have hstrong : ∀ m : ℕ, m ≤ n → ∀ (hm : m < n + 1), i.val < m →
      l i ⟨m, hm⟩ = solveLRec M Z i m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hmn hm him
      cases m with
      | zero => omega
      | succ j =>
        have hj : j < n := by omega
        have hij : i.val ≤ j := by omega
        have hEq := hMatch i ⟨j, by omega⟩ hj
        rw [mkL_mul_entry_lt_last l hM i ⟨j, by omega⟩ hij hj] at hEq
        rw [solveLRec]
        simp only [hj, hij, ↓reduceDIte, ↓reduceIte]
        have hsum_eq :
            (∑ t : Fin (j + 1),
                if i.val < t.val then l i ⟨t.val, by omega⟩ * M ⟨t.val, by omega⟩ ⟨j, by omega⟩
                else 0) =
              ∑ t : Fin (j + 1),
                if i.val < t.val then solveLRec M Z i t.val * M ⟨t.val, by omega⟩ ⟨j, by omega⟩
                else 0 := by
          refine Finset.sum_congr rfl fun t _ => ?_
          split_ifs with hit
          · rw [ih t.val t.isLt (by omega) (by omega) hit]
          · rfl
        rw [hsum_eq] at hEq
        have hadd := congrArg (· + (M i ⟨j, by omega⟩ +
          ∑ t : Fin (j + 1),
            if i.val < t.val then solveLRec M Z i t.val * M ⟨t.val, by omega⟩ ⟨j, by omega⟩
            else 0)) hEq
        have hsimp :
            l i ⟨j + 1, hm⟩ + M i ⟨j, by omega⟩ +
              (∑ t : Fin (j + 1),
                if i.val < t.val then solveLRec M Z i t.val * M ⟨t.val, by omega⟩ ⟨j, by omega⟩
                else 0) +
              (M i ⟨j, by omega⟩ +
                ∑ t : Fin (j + 1),
                  if i.val < t.val then solveLRec M Z i t.val * M ⟨t.val, by omega⟩ ⟨j, by omega⟩
                  else 0) =
              l i ⟨j + 1, hm⟩ := by
          ring_nf; simp [show (2 : ZMod 2) = 0 by decide]
        rw [hsimp] at hadd
        rw [hadd]; ring
  exact hstrong k.val (by omega) k.isLt hik

/-- Backward recursion solving for `r s` in `(A * mkR r) (s + 1) (last n) = Z (s + 1) (last n)`. -/
def solveRRec {n : ℕ} (A Z : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)) : ℕ → ZMod 2
  | d =>
    if hd : d < n then
      let s : Fin n := ⟨n - 1 - d, by omega⟩
      Z s.succ (Fin.last n) + A s.succ (Fin.last n) +
        ∑ e : Fin d,
          A s.succ ⟨n - 1 - e.val, by omega⟩ * solveRRec A Z e.val
    else 0
termination_by d => d
decreasing_by exact e.isLt

def solveR {n : ℕ} (A Z : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)) : Fin n → ZMod 2 :=
  fun s => solveRRec A Z (n - 1 - s.val)

/-- Exact last-column entry formula `(A * mkR r) s.succ (last n)` for unit-Hessenberg `A`. -/
private theorem mul_mkR_entry_succ_last {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)} (hA : IsUnitHessenberg A)
    (r : Fin n → ZMod 2) (s : Fin n) :
    (A * mkR r) s.succ (Fin.last n) =
      r s + A s.succ (Fin.last n) +
        ∑ e : Fin (n - 1 - s.val),
          A s.succ ⟨n - 1 - e.val, by omega⟩ * r ⟨n - 1 - e.val, by omega⟩ := by
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  have hlast_term : A s.succ (Fin.last n) * mkR r (Fin.last n) (Fin.last n) = A s.succ (Fin.last n) := by
    simp [mkR]
  rw [hlast_term]
  have hcast_term : ∀ t : Fin n,
      A s.succ t.castSucc * mkR r t.castSucc (Fin.last n) = A s.succ t.castSucc * r t := by
    intro t
    have hne : t.castSucc ≠ Fin.last n := Fin.castSucc_ne_last t
    simp [mkR, hne, t.isLt]
  simp_rw [hcast_term]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
  have hs_term : A s.succ s.castSucc * r s = r s := by
    rw [hA.1 s.succ s.castSucc rfl, one_mul]
  rw [hs_term]
  have hrest :
      (∑ t ∈ Finset.univ.erase s, A s.succ t.castSucc * r t) =
        ∑ e : Fin (n - 1 - s.val),
          A s.succ ⟨n - 1 - e.val, by omega⟩ * r ⟨n - 1 - e.val, by omega⟩ := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun t : Fin n => s.val < t.val) (Finset.univ.erase s))]
    · refine Finset.sum_bij (fun t ht => ⟨n - 1 - t.val, by
        have hgt := (Finset.mem_filter.mp ht).2; omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro t₁ ht₁ t₂ ht₂ hEq
        have h1 := congrArg Fin.val hEq
        dsimp at h1
        exact Fin.ext (by omega)
      · intro e _
        refine ⟨⟨n - 1 - e.val, by omega⟩, ?_, by ext; dsimp; omega⟩
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
        refine ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, by omega⟩
      · intro t ht
        have hgt := (Finset.mem_filter.mp ht).2
        have ht_eq : (⟨n - 1 - (n - 1 - t.val), by omega⟩ : Fin n) = t := by ext; dsimp; omega
        have ht_cast : (⟨n - 1 - (n - 1 - t.val), by omega⟩ : Fin (n + 1)) = t.castSucc := by
          ext; dsimp; omega
        rw [ht_eq, ht_cast]
    · intro t ht hnot
      have hne : t ≠ s := (Finset.mem_erase.mp ht).1
      have hle : t.val ≤ s.val := by
        by_contra hgt; apply hnot; exact Finset.mem_filter.mpr ⟨ht, by omega⟩
      have hlt : t.val < s.val := lt_of_le_of_ne hle (fun h => hne (Fin.ext h))
      have hbel : t.castSucc.val + 1 < s.succ.val := by simp; omega
      rw [hA.2 s.succ t.castSucc hbel, zero_mul]
  rw [hrest]; ring

theorem mul_mkR_solveR_eq {n : ℕ} {A Z : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)}
    (hA : IsUnitHessenberg A) (s : Fin n) :
    (A * mkR (solveR A Z)) s.succ (Fin.last n) = Z s.succ (Fin.last n) := by
  rw [mul_mkR_entry_succ_last hA (solveR A Z) s]
  unfold solveR
  dsimp only
  have hd : n - 1 - s.val < n := by omega
  conv_lhs => rw [solveRRec]
  simp only [hd, ↓reduceDIte]
  have hs_eq : (⟨n - 1 - (n - 1 - s.val), by omega⟩ : Fin n) = s := by ext; dsimp; omega
  rw [hs_eq]
  have hsum :
      (∑ e : Fin (n - 1 - s.val),
          A s.succ ⟨n - 1 - e.val, by omega⟩ * solveRRec A Z (n - 1 - (n - 1 - e.val))) =
        ∑ e : Fin (n - 1 - s.val),
          A s.succ ⟨n - 1 - e.val, by omega⟩ * solveRRec A Z e.val := by
    refine Finset.sum_congr rfl fun e _ => ?_
    have he : n - 1 - (n - 1 - e.val) = e.val := by omega
    rw [he]
  rw [hsum]
  ring_nf; simp [show (2 : ZMod 2) = 0 by decide]

theorem solveR_unique {n : ℕ} {A Z : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)}
    (hA : IsUnitHessenberg A) (r : Fin n → ZMod 2)
    (hMatch : ∀ s : Fin n, (A * mkR r) s.succ (Fin.last n) = Z s.succ (Fin.last n)) :
    r = solveR A Z := by
  have hstrong : ∀ d : ℕ, (hd : d < n) → r ⟨n - 1 - d, by omega⟩ = solveRRec A Z d := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hd
      let s : Fin n := ⟨n - 1 - d, by omega⟩
      have hEq := hMatch s
      rw [mul_mkR_entry_succ_last hA r s] at hEq
      conv_rhs => rw [solveRRec]
      simp only [hd, ↓reduceDIte]
      have hd_eq : n - 1 - s.val = d := by dsimp [s]; omega
      have hsum_eq :
          (∑ e : Fin (n - 1 - s.val),
              A s.succ ⟨n - 1 - e.val, by omega⟩ * r ⟨n - 1 - e.val, by omega⟩) =
            ∑ e : Fin d, A s.succ ⟨n - 1 - e.val, by omega⟩ * solveRRec A Z e.val := by
        refine Finset.sum_bij (fun e _ => ⟨e.val, by omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro e₁ _ e₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro e _; exact ⟨⟨e.val, by omega⟩, Finset.mem_univ _, by ext; rfl⟩
        · intro e _
          have he_lt : e.val < d := by omega
          rw [ih e.val he_lt (by omega)]
      rw [hsum_eq] at hEq
      have hadd := congrArg (· + (A s.succ (Fin.last n) +
        ∑ e : Fin d, A s.succ ⟨n - 1 - e.val, by omega⟩ * solveRRec A Z e.val)) hEq
      have hsimp :
          r s + A s.succ (Fin.last n) +
            (∑ e : Fin d, A s.succ ⟨n - 1 - e.val, by omega⟩ * solveRRec A Z e.val) +
            (A s.succ (Fin.last n) +
              ∑ e : Fin d, A s.succ ⟨n - 1 - e.val, by omega⟩ * solveRRec A Z e.val) = r s := by
        ring_nf; simp [show (2 : ZMod 2) = 0 by decide]
      rw [hsimp] at hadd
      rw [hadd]; ring
  funext s
  unfold solveR
  have h := hstrong (n - 1 - s.val) (by omega)
  have hs_eq : (⟨n - 1 - (n - 1 - s.val), by omega⟩ : Fin n) = s := by ext; dsimp; omega
  rwa [hs_eq] at h

/-- **Ishai–Kushilevitz (2002) Exact `L · M · R` Matrix Bijection Theorem (`ik_matrix_bijection`):**
For ANY unit-Hessenberg `M, Z` of size `(n + 1) × (n + 1)` over `ZMod 2` with `Z.det = M.det`,
there exists a **UNIQUE** `(l|_{i < j}, r)` such that `mkL l * M * mkR r = Z`! -/
theorem ik_matrix_bijection {n : ℕ} {M Z : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)}
    (hM : IsUnitHessenberg M) (hZ : IsUnitHessenberg Z) (hDet : Z.det = M.det) :
    (mkL (solveL M Z) * M * mkR (solveR (mkL (solveL M Z) * M) Z) = Z) ∧
    ∀ (l : Fin (n + 1) → Fin (n + 1) → ZMod 2) (r : Fin n → ZMod 2),
      mkL l * M * mkR r = Z →
      (∀ i k : Fin (n + 1), i < k → l i k = solveL M Z i k) ∧
      r = solveR (mkL (solveL M Z) * M) Z := by
  let l₀ := solveL M Z
  let A₀ := mkL l₀ * M
  let r₀ := solveR A₀ Z
  let W := A₀ * mkR r₀
  have hA₀ : IsUnitHessenberg A₀ := isUnitHessenberg_mkL_mul l₀ hM
  have hW : IsUnitHessenberg W := isUnitHessenberg_mul_mkR hA₀ r₀
  have hAgree : ∀ i j : Fin (n + 1), ¬ (i = 0 ∧ j = Fin.last n) → W i j = Z i j := by
    intro i j hnot
    by_cases hj : j = Fin.last n
    · subst hj
      have hi0 : i ≠ 0 := fun h => hnot ⟨h, rfl⟩
      have hipos : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi0 (Fin.ext h))
      let s : Fin n := ⟨i.val - 1, by omega⟩
      have hi_eq : i = s.succ := by ext; simp [s]; omega
      rw [hi_eq]
      exact mul_mkR_solveR_eq hA₀ s
    · dsimp only [W]
      rw [mul_mkR_of_ne_last A₀ r₀ i j hj]
      have hjlt : j.val < n := by
        have := j.isLt
        have hne : j.val ≠ n := fun h => hj (Fin.ext h)
        omega
      exact mkL_solveL_mul_eq hM hZ i j hjlt
  have hWdet : W.det = Z.det := by
    dsimp [W, A₀]
    rw [Matrix.det_mul, Matrix.det_mul, det_mkL, det_mkR, one_mul, mul_one, hDet]
  have htop : W 0 (Fin.last n) = Z 0 (Fin.last n) := by
    have hdiff := det_add_of_unitHessenberg_agree_except_topRight hW hZ hAgree
    rw [hWdet, f2_add_self] at hdiff
    exact (f2_add_eq_zero_iff _ _).mp hdiff.symm
  have hWZ : W = Z := by
    ext i j
    by_cases hij : i = 0 ∧ j = Fin.last n
    · rcases hij with ⟨rfl, rfl⟩; exact htop
    · exact hAgree i j hij
  refine ⟨hWZ, fun l r hEq => ?_⟩
  have hMatchL : ∀ i j : Fin (n + 1), j.val < n → (mkL l * M) i j = Z i j := by
    intro i j hj
    have hjne : j ≠ Fin.last n := fun h => by subst h; simp at hj
    have h1 := congrFun (congrFun hEq i) j
    rwa [mul_mkR_of_ne_last (mkL l * M) r i j hjne] at h1
  have hl_eq : ∀ i k : Fin (n + 1), i < k → l i k = l₀ i k :=
    fun i k hik => solveL_unique l hM hMatchL i k hik
  have hmkL_eq : mkL l = mkL l₀ := by
    ext i j
    unfold mkL
    simp only [Matrix.of_apply]
    split_ifs with h1 h2
    · rfl
    · exact hl_eq i j h2
    · rfl
  have hMatchR : ∀ s : Fin n, (A₀ * mkR r) s.succ (Fin.last n) = Z s.succ (Fin.last n) := by
    intro s
    have h1 := congrFun (congrFun hEq s.succ) (Fin.last n)
    rwa [hmkL_eq] at h1
  exact ⟨hl_eq, solveR_unique hA₀ r hMatchR⟩

/-! ### 2C. `ParityBP`, `ikRandEnc` (`PerfectRandEnc`), & Formal `BoolPoly` Degree `≤ 3` Certificate -/

/-- A **`(n + 1) × (n + 1)` Parity Branching Program (`ParityBP m n`)** over `𝔽₂ = ZMod 2`:
an affine matrix `M(x)` that is unit-subdiagonal Hessenberg for every input `x : Fin m → ZMod 2`,
evaluating to `det(M(x)) : ZMod 2`. -/
structure ParityBP (m n : ℕ) where
  constEntry : Fin (n + 1) → Fin (n + 1) → ZMod 2
  linEntry : Fin (n + 1) → Fin (n + 1) → Fin m → ZMod 2
  hSubdiagConst : ∀ i j : Fin (n + 1), i.val = j.val + 1 → constEntry i j = 1
  hBelowConst : ∀ i j : Fin (n + 1), j.val + 1 < i.val → constEntry i j = 0
  hLowerLin : ∀ (i j : Fin (n + 1)) (a : Fin m), j.val < i.val → linEntry i j a = 0

def ParityBP.evalMatrix {m n : ℕ} (bp : ParityBP m n) (x : Fin m → ZMod 2) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2) :=
  Matrix.of fun i j => bp.constEntry i j + ∑ a : Fin m, bp.linEntry i j a * x a

theorem ParityBP.evalMatrix_isUnitHessenberg {m n : ℕ} (bp : ParityBP m n) (x : Fin m → ZMod 2) :
    IsUnitHessenberg (bp.evalMatrix x) := by
  constructor
  · intro i j hij
    unfold evalMatrix
    simp only [Matrix.of_apply, bp.hSubdiagConst i j hij]
    have h0 : (∑ a : Fin m, bp.linEntry i j a * x a) = 0 :=
      Finset.sum_eq_zero fun a _ => by rw [bp.hLowerLin i j a (by omega), zero_mul]
    rw [h0, add_zero]
  · intro i j hij
    unfold evalMatrix
    simp only [Matrix.of_apply, bp.hBelowConst i j hij, zero_add]
    exact Finset.sum_eq_zero fun a _ => by rw [bp.hLowerLin i j a (by omega), zero_mul]

/-- Boolean output `det(M(x))` of `bp : ParityBP m n`. -/
def ParityBP.eval {m n : ℕ} (bp : ParityBP m n) (x : Fin m → ZMod 2) : ZMod 2 :=
  (bp.evalMatrix x).det

/-- Exact randomness count of Ishai–Kushilevitz encoding for `(n + 1) × (n + 1)` `ParityBP`:
`ρ = (n + 1).choose 2 + n` (`(n + 1)(n + 2)/2 - 1`). -/
abbrev ikRandLen (n : ℕ) : ℕ := (n + 1).choose 2 + n

/-- Equivalence between `upperPairs k` and `Fin (k.choose 2)`. -/
noncomputable def upperPairsFinEquiv (k : ℕ) : upperPairs k ≃ Fin (k.choose 2) :=
  (upperPairs k).equivFin.trans (finCongr (card_upperPairs k))

/-- Unpack the `L` matrix coordinates from `r : Fin (ikRandLen n) → ZMod 2`. -/
noncomputable def unpackIKL {n : ℕ} (r : Fin (ikRandLen n) → ZMod 2) :
    Fin (n + 1) → Fin (n + 1) → ZMod 2 :=
  fun i j =>
    if h : i < j then
      r ⟨(upperPairsFinEquiv (n + 1) ⟨(i, j), (mem_upperPairs _).mpr h⟩).val, by
        have := (upperPairsFinEquiv (n + 1) ⟨(i, j), (mem_upperPairs _).mpr h⟩).isLt
        unfold ikRandLen; omega⟩
    else 0

/-- Unpack the `R` last-column vector from `r : Fin (ikRandLen n) → ZMod 2`. -/
def unpackIKR {n : ℕ} (r : Fin (ikRandLen n) → ZMod 2) : Fin n → ZMod 2 :=
  fun s => r ⟨(n + 1).choose 2 + s.val, by unfold ikRandLen; omega⟩

/-- Pack `(l, rVec)` into `Fin (ikRandLen n) → ZMod 2`. -/
noncomputable def packIKLR {n : ℕ} (l : Fin (n + 1) → Fin (n + 1) → ZMod 2)
    (rVec : Fin n → ZMod 2) : Fin (ikRandLen n) → ZMod 2 :=
  fun idx =>
    if h : idx.val < (n + 1).choose 2 then
      let p := ((upperPairsFinEquiv (n + 1)).symm ⟨idx.val, h⟩).1
      l p.1 p.2
    else
      rVec ⟨idx.val - (n + 1).choose 2, by have := idx.isLt; unfold ikRandLen at *; omega⟩

theorem unpackIKL_packIKLR {n : ℕ} (l : Fin (n + 1) → Fin (n + 1) → ZMod 2)
    (rVec : Fin n → ZMod 2) (i j : Fin (n + 1)) (hij : i < j) :
    unpackIKL (packIKLR l rVec) i j = l i j := by
  unfold unpackIKL packIKLR
  have hlt := (upperPairsFinEquiv (n + 1) ⟨(i, j), (mem_upperPairs _).mpr hij⟩).isLt
  simp only [hij, hlt, ↓reduceDIte]
  have hEq :
      (⟨(upperPairsFinEquiv (n + 1) ⟨(i, j), (mem_upperPairs _).mpr hij⟩).val, hlt⟩ :
        Fin ((n + 1).choose 2)) =
      upperPairsFinEquiv (n + 1) ⟨(i, j), (mem_upperPairs _).mpr hij⟩ := by ext; rfl
  rw [hEq, Equiv.symm_apply_apply]

@[simp] theorem unpackIKR_packIKLR {n : ℕ} (l : Fin (n + 1) → Fin (n + 1) → ZMod 2)
    (rVec : Fin n → ZMod 2) :
    unpackIKR (packIKLR l rVec) = rVec := by
  funext s
  unfold unpackIKR packIKLR
  have hnot : ¬ ((n + 1).choose 2 + s.val < (n + 1).choose 2) := by omega
  simp only [hnot, ↓reduceDIte]
  congr 1; ext; dsimp; omega

/-- Pack the `(n + 1)(n + 2)/2` upper-triangular entries of a matrix into `Fin (ikRandLen n + 1) → ZMod 2`. -/
noncomputable def packUpperTri {n : ℕ} (Z : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)) :
    Fin (ikRandLen n + 1) → ZMod 2 :=
  fun idx =>
    if h : idx.val < (n + 1).choose 2 then
      let p := ((upperPairsFinEquiv (n + 1)).symm ⟨idx.val, h⟩).1
      Z p.1 p.2
    else
      let i : Fin (n + 1) := ⟨idx.val - (n + 1).choose 2, by
        have := idx.isLt; unfold ikRandLen at *; omega⟩
      Z i i

/-- Unpack `Fin (ikRandLen n + 1) → ZMod 2` into a unit-subdiagonal Hessenberg matrix. -/
noncomputable def unpackUpperTri {n : ℕ} (z : Fin (ikRandLen n + 1) → ZMod 2) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2) :=
  Matrix.of fun i j =>
    if i = j then
      z ⟨(n + 1).choose 2 + i.val, by unfold ikRandLen; omega⟩
    else if h : i < j then
      z ⟨(upperPairsFinEquiv (n + 1) ⟨(i, j), (mem_upperPairs _).mpr h⟩).val, by
        have := (upperPairsFinEquiv (n + 1) ⟨(i, j), (mem_upperPairs _).mpr h⟩).isLt
        unfold ikRandLen; omega⟩
    else if i.val = j.val + 1 then 1
    else 0

theorem unpackUpperTri_isUnitHessenberg {n : ℕ} (z : Fin (ikRandLen n + 1) → ZMod 2) :
    IsUnitHessenberg (unpackUpperTri z) := by
  constructor
  · intro i j hij
    have hne : i ≠ j := fun h => by subst h; omega
    have hnot : ¬ (i < j) := fun h => by have : i.val < j.val := h; omega
    simp [unpackUpperTri, hne, hnot, hij]
  · intro i j hij
    have hne : i ≠ j := fun h => by subst h; omega
    have hnot : ¬ (i < j) := fun h => by have : i.val < j.val := h; omega
    have hns : ¬ (i.val = j.val + 1) := by omega
    simp [unpackUpperTri, hne, hnot, hns]

@[simp] theorem packUpperTri_unpackUpperTri {n : ℕ} (z : Fin (ikRandLen n + 1) → ZMod 2) :
    packUpperTri (unpackUpperTri z) = z := by
  funext idx
  unfold packUpperTri
  by_cases h : idx.val < (n + 1).choose 2
  · simp only [h, ↓reduceDIte]
    set p := (upperPairsFinEquiv (n + 1)).symm ⟨idx.val, h⟩
    have hlt : p.1.1 < p.1.2 := (mem_upperPairs p.1).mp p.2
    have hne : p.1.1 ≠ p.1.2 := ne_of_lt hlt
    simp only [unpackUpperTri, Matrix.of_apply, hne, ↓reduceIte, hlt, ↓reduceDIte]
    have hback : upperPairsFinEquiv (n + 1) ⟨(p.1.1, p.1.2), (mem_upperPairs _).mpr hlt⟩ =
        ⟨idx.val, h⟩ := by
      have hp : (⟨(p.1.1, p.1.2), (mem_upperPairs _).mpr hlt⟩ : upperPairs (n + 1)) = p := by
        ext <;> rfl
      rw [hp, Equiv.apply_symm_apply]
    have hv := congrArg Fin.val hback
    dsimp at hv
    congr 1; exact Fin.ext hv
  · simp only [h, ↓reduceDIte, unpackUpperTri, Matrix.of_apply, ↓reduceIte]
    congr 1; ext; dsimp; omega

theorem unpackUpperTri_packUpperTri {n : ℕ}
    {Z : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)} (hZ : IsUnitHessenberg Z) :
    unpackUpperTri (packUpperTri Z) = Z := by
  ext i j
  unfold unpackUpperTri
  simp only [Matrix.of_apply]
  by_cases h1 : i = j
  · subst h1
    simp only [↓reduceIte, packUpperTri]
    have hnot : ¬ ((n + 1).choose 2 + i.val < (n + 1).choose 2) := by omega
    simp only [hnot, ↓reduceDIte]
    have hi : (⟨(n + 1).choose 2 + i.val - (n + 1).choose 2, by
        have := i.isLt; omega⟩ : Fin (n + 1)) = i := by ext; dsimp; omega
    rw [hi]
  · by_cases h2 : i < j
    · simp only [h1, ↓reduceIte, h2, ↓reduceDIte, packUpperTri]
      have hlt := (upperPairsFinEquiv (n + 1) ⟨(i, j), (mem_upperPairs _).mpr h2⟩).isLt
      simp only [hlt, ↓reduceDIte]
      have hEq :
          (⟨(upperPairsFinEquiv (n + 1) ⟨(i, j), (mem_upperPairs _).mpr h2⟩).val, hlt⟩ :
            Fin ((n + 1).choose 2)) =
          upperPairsFinEquiv (n + 1) ⟨(i, j), (mem_upperPairs _).mpr h2⟩ := by ext; rfl
      rw [hEq, Equiv.symm_apply_apply]
    · by_cases h3 : i.val = j.val + 1
      · simp only [h1, ↓reduceIte, h2, ↓reduceDIte, h3]
        exact (hZ.1 i j h3).symm
      · simp only [h1, ↓reduceIte, h2, ↓reduceDIte, h3]
        have hgt : j.val < i.val := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm fun h => h1 (Fin.ext h))
        exact (hZ.2 i j (by omega)).symm

/-- **Ishai–Kushilevitz (2002) Perfect Randomized Encoding for ANY `ParityBP m n` (`ikRandEnc bp`):**
Uses `ρ = (n + 1).choose 2 + n` random bits, outputs `ρ + 1` upper-triangular bits of `L · M(x) · R`,
decodes via `det`, and is an EXACT bijection on every fiber! -/
noncomputable def ikRandEnc {m n : ℕ} (bp : ParityBP m n) :
    PerfectRandEnc (fun x (_ : Fin 1) => bp.eval x) (ikRandLen n) where
  enc x r := packUpperTri (mkL (unpackIKL r) * bp.evalMatrix x * mkR (unpackIKR r))
  dec z _ := (unpackUpperTri z).det
  correct x r := by
    funext i; fin_cases i
    have hH := isUnitHessenberg_mul_mkR
      (isUnitHessenberg_mkL_mul (unpackIKL r) (bp.evalMatrix_isUnitHessenberg x)) (unpackIKR r)
    rw [unpackUpperTri_packUpperTri hH, Matrix.det_mul, Matrix.det_mul, det_mkL, det_mkR,
      one_mul, mul_one]
    rfl
  fiber_surj x z hz := by
    let Z := unpackUpperTri z
    have hZ : IsUnitHessenberg Z := unpackUpperTri_isUnitHessenberg z
    have hDet : Z.det = (bp.evalMatrix x).det := congrFun hz 0
    have hbij := (ik_matrix_bijection (bp.evalMatrix_isUnitHessenberg x) hZ hDet).1
    let l₀ := solveL (bp.evalMatrix x) Z
    let r₀ := solveR (mkL l₀ * bp.evalMatrix x) Z
    refine ⟨packIKLR l₀ r₀, ?_⟩
    have hmkL : mkL (unpackIKL (packIKLR l₀ r₀)) = mkL l₀ := by
      ext i j; unfold mkL; simp only [Matrix.of_apply]
      split_ifs with h1 h2
      · rfl
      · exact unpackIKL_packIKLR l₀ r₀ i j h2
      · rfl
    rw [hmkL, unpackIKR_packIKLR, hbij]
    exact packUpperTri_unpackUpperTri z

/-- Exact fiber injectivity of `ikRandEnc bp`: distinct random seeds `(l, r)` produce distinct
encodings for every input `x`. -/
theorem ikRandEnc_injective_in_rand {m n : ℕ} (bp : ParityBP m n) (x : Fin m → ZMod 2) :
    Function.Injective ((ikRandEnc bp).enc x) := by
  intro r₁ r₂ hEq
  let W₁ := mkL (unpackIKL r₁) * bp.evalMatrix x * mkR (unpackIKR r₁)
  let W₂ := mkL (unpackIKL r₂) * bp.evalMatrix x * mkR (unpackIKR r₂)
  have hH₁ := isUnitHessenberg_mul_mkR
    (isUnitHessenberg_mkL_mul (unpackIKL r₁) (bp.evalMatrix_isUnitHessenberg x)) (unpackIKR r₁)
  have hH₂ := isUnitHessenberg_mul_mkR
    (isUnitHessenberg_mkL_mul (unpackIKL r₂) (bp.evalMatrix_isUnitHessenberg x)) (unpackIKR r₂)
  have hW : W₁ = W₂ := by
    have := congrArg unpackUpperTri hEq
    simpa only [ikRandEnc, unpackUpperTri_packUpperTri hH₁, unpackUpperTri_packUpperTri hH₂] using this
  have hDet : W₂.det = (bp.evalMatrix x).det := by
    dsimp [W₂]; rw [Matrix.det_mul, Matrix.det_mul, det_mkL, det_mkR, one_mul, mul_one]
  have hu₁ := (ik_matrix_bijection (bp.evalMatrix_isUnitHessenberg x) hH₂ hDet).2
    (unpackIKL r₁) (unpackIKR r₁) hW
  have hu₂ := (ik_matrix_bijection (bp.evalMatrix_isUnitHessenberg x) hH₂ hDet).2
    (unpackIKL r₂) (unpackIKR r₂) rfl
  funext idx
  by_cases h : idx.val < (n + 1).choose 2
  · set p := (upperPairsFinEquiv (n + 1)).symm ⟨idx.val, h⟩
    have hlt : p.1.1 < p.1.2 := (mem_upperPairs p.1).mp p.2
    have hL := (hu₁.1 p.1.1 p.1.2 hlt).trans (hu₂.1 p.1.1 p.1.2 hlt).symm
    have hev : ∀ r : Fin (ikRandLen n) → ZMod 2, unpackIKL r p.1.1 p.1.2 = r idx := by
      intro r
      unfold unpackIKL
      simp only [hlt, ↓reduceDIte]
      have hp : (⟨(p.1.1, p.1.2), (mem_upperPairs _).mpr hlt⟩ : upperPairs (n + 1)) = p := by
        ext <;> rfl
      congr 1; ext; dsimp
      rw [hp, Equiv.apply_symm_apply]
    rwa [hev r₁, hev r₂] at hL
  · let s : Fin n := ⟨idx.val - (n + 1).choose 2, by have := idx.isLt; unfold ikRandLen at *; omega⟩
    have hR := congrFun (hu₁.2.trans hu₂.2.symm) s
    unfold unpackIKR at hR
    have hidx : (⟨(n + 1).choose 2 + s.val, by unfold ikRandLen; omega⟩ : Fin (ikRandLen n)) = idx := by
      ext; dsimp [s]; omega
    rwa [hidx] at hR

/-- **Formal `BoolPoly` Representation & Degree-`≤ 3` Certificate for `ikRandEnc bp`:**
Every output coordinate of `ikRandEnc bp` is explicitly represented as a `BoolPoly (m + ikRandLen n)`
of multilinear degree `≤ 3`! -/
noncomputable def ikEntryPoly {m n : ℕ} (bp : ParityBP m n)
    (i j : Fin (n + 1)) : BoolPoly (m + ikRandLen n) :=
  let polyL (a b : Fin (n + 1)) : BoolPoly (m + ikRandLen n) :=
    if a = b then 1
    else if h : a < b then
      BoolPoly.var ⟨m + (upperPairsFinEquiv (n + 1) ⟨(a, b), (mem_upperPairs _).mpr h⟩).val, by
        have := (upperPairsFinEquiv (n + 1) ⟨(a, b), (mem_upperPairs _).mpr h⟩).isLt
        unfold ikRandLen; omega⟩
    else 0
  let polyM (a b : Fin (n + 1)) : BoolPoly (m + ikRandLen n) :=
    BoolPoly.const (bp.constEntry a b) +
      ∑ v : Fin m, bp.linEntry a b v • BoolPoly.var ⟨v.val, by omega⟩
  let polyR (a b : Fin (n + 1)) : BoolPoly (m + ikRandLen n) :=
    if a = b then 1
    else if h : a.val < n ∧ b = Fin.last n then
      BoolPoly.var ⟨m + ((n + 1).choose 2 + a.val), by unfold ikRandLen; omega⟩
    else 0
  ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), polyL i a * polyM a b * polyR b j

noncomputable def ikOutputPoly {m n : ℕ} (bp : ParityBP m n)
    (out : Fin (ikRandLen n + 1)) : BoolPoly (m + ikRandLen n) :=
  if h : out.val < (n + 1).choose 2 then
    let p := ((upperPairsFinEquiv (n + 1)).symm ⟨out.val, h⟩).1
    ikEntryPoly bp p.1 p.2
  else
    let i : Fin (n + 1) := ⟨out.val - (n + 1).choose 2, by
      have := out.isLt; unfold ikRandLen at *; omega⟩
    ikEntryPoly bp i i

theorem ikEntryPoly_deg_le_three {m n : ℕ} (bp : ParityBP m n) (i j : Fin (n + 1)) :
    (ikEntryPoly bp i j).deg ≤ 3 := by
  unfold ikEntryPoly
  dsimp only
  refine BoolPoly.deg_sum_le _ _ 3 fun a _ => BoolPoly.deg_sum_le _ _ 3 fun b _ => ?_
  have hdL : (if i = a then (1 : BoolPoly (m + ikRandLen n))
      else if h : i < a then
        BoolPoly.var ⟨m + (upperPairsFinEquiv (n + 1) ⟨(i, a), (mem_upperPairs _).mpr h⟩).val, by
          have := (upperPairsFinEquiv (n + 1) ⟨(i, a), (mem_upperPairs _).mpr h⟩).isLt
          unfold ikRandLen; omega⟩
      else 0).deg ≤ 1 := by
    split_ifs <;> simp
  have hdM : (BoolPoly.const (bp.constEntry a b) +
      ∑ v : Fin m, bp.linEntry a b v • BoolPoly.var (⟨v.val, by omega⟩ : Fin (m + ikRandLen n))).deg ≤ 1 := by
    refine le_trans (BoolPoly.deg_add_le _ _) (max_le (by simp) ?_)
    refine BoolPoly.deg_sum_le _ _ 1 fun v _ => ?_
    rw [BoolPoly.smul_eq_const_mul]
    exact le_trans (BoolPoly.deg_mul_le _ _) (by simp)
  have hdR : (if b = j then (1 : BoolPoly (m + ikRandLen n))
      else if h : b.val < n ∧ j = Fin.last n then
        BoolPoly.var ⟨m + ((n + 1).choose 2 + b.val), by unfold ikRandLen; omega⟩
      else 0).deg ≤ 1 := by
    split_ifs <;> simp
  exact le_trans (BoolPoly.deg_mul_le _ _)
    (le_trans (Nat.add_le_add (BoolPoly.deg_mul_le _ _) (le_refl _)) (by omega))

theorem ikOutputPoly_deg_le_three {m n : ℕ} (bp : ParityBP m n) (out : Fin (ikRandLen n + 1)) :
    (ikOutputPoly bp out).deg ≤ 3 := by
  unfold ikOutputPoly
  split_ifs
  · exact ikEntryPoly_deg_le_three bp _ _
  · exact ikEntryPoly_deg_le_three bp _ _

theorem ikEntryPoly_eval {m n : ℕ} (bp : ParityBP m n) (i j : Fin (n + 1))
    (x : Fin m → ZMod 2) (r : Fin (ikRandLen n) → ZMod 2) :
    (ikEntryPoly bp i j).eval (joinF2 x r) =
      (mkL (unpackIKL r) * bp.evalMatrix x * mkR (unpackIKR r)) i j := by
  unfold ikEntryPoly
  simp only [BoolPoly.eval_sum, BoolPoly.eval_mul]
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hL : (if i = a then (1 : BoolPoly (m + ikRandLen n))
      else if h : i < a then
        BoolPoly.var ⟨m + (upperPairsFinEquiv (n + 1) ⟨(i, a), (mem_upperPairs _).mpr h⟩).val, by
          have := (upperPairsFinEquiv (n + 1) ⟨(i, a), (mem_upperPairs _).mpr h⟩).isLt
          unfold ikRandLen; omega⟩
      else 0).eval (joinF2 x r) = mkL (unpackIKL r) i a := by
    unfold mkL unpackIKL
    simp only [Matrix.of_apply]
    split_ifs with h1 h2
    · simp
    · simp only [BoolPoly.eval_var, joinF2]
      have hnot : ¬ (m + (upperPairsFinEquiv (n + 1) ⟨(i, a), (mem_upperPairs _).mpr h2⟩).val < m) := by
        omega
      simp only [hnot, ↓reduceDIte]
      congr 1; ext; dsimp; omega
    · simp
  have hM : (BoolPoly.const (bp.constEntry a b) +
      ∑ v : Fin m, bp.linEntry a b v • BoolPoly.var (⟨v.val, by omega⟩ : Fin (m + ikRandLen n))).eval
      (joinF2 x r) = bp.evalMatrix x a b := by
    unfold ParityBP.evalMatrix
    simp only [Matrix.of_apply, BoolPoly.eval_add, BoolPoly.eval_const, BoolPoly.eval_sum,
      BoolPoly.smul_eq_const_mul, BoolPoly.eval_mul, BoolPoly.eval_var]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    simp [joinF2, v.isLt]
  have hR : (if b = j then (1 : BoolPoly (m + ikRandLen n))
      else if h : b.val < n ∧ j = Fin.last n then
        BoolPoly.var ⟨m + ((n + 1).choose 2 + b.val), by unfold ikRandLen; omega⟩
      else 0).eval (joinF2 x r) = mkR (unpackIKR r) b j := by
    unfold mkR unpackIKR
    simp only [Matrix.of_apply]
    split_ifs with h1 h2
    · simp
    · simp only [BoolPoly.eval_var, joinF2]
      have hnot : ¬ (m + ((n + 1).choose 2 + b.val) < m) := by omega
      simp only [hnot, ↓reduceDIte]
      congr 1; ext; dsimp; omega
    · simp
  rw [hL, hM, hR]

theorem ikOutputPoly_eval {m n : ℕ} (bp : ParityBP m n) (out : Fin (ikRandLen n + 1))
    (x : Fin m → ZMod 2) (r : Fin (ikRandLen n) → ZMod 2) :
    (ikOutputPoly bp out).eval (joinF2 x r) = (ikRandEnc bp).enc x r out := by
  unfold ikOutputPoly ikRandEnc packUpperTri
  dsimp only
  split_ifs <;> exact ikEntryPoly_eval bp _ _ x r

/-! ### 2D. Exact Compilation of `FormulaHittingFloor.DeMorganFormula` into `ParityBP` -/

namespace ParityBP

/-- Constant `1 × 1` `ParityBP` outputting `c : ZMod 2`. -/
def constBP (m : ℕ) (c : ZMod 2) : ParityBP m 0 where
  constEntry _ _ := c
  linEntry _ _ _ := 0
  hSubdiagConst i j h := by omega
  hBelowConst i j h := by omega
  hLowerLin i j _ h := by omega

@[simp] theorem eval_constBP (m : ℕ) (c : ZMod 2) (x : Fin m → ZMod 2) :
    (constBP m c).eval x = c := by
  unfold eval evalMatrix constBP
  simp [Matrix.det_unique]

/-- Single-variable `1 × 1` `ParityBP` outputting `x v`. -/
def varBP {m : ℕ} (v : Fin m) : ParityBP m 0 where
  constEntry _ _ := 0
  linEntry _ _ a := if a = v then 1 else 0
  hSubdiagConst i j h := by omega
  hBelowConst i j h := by omega
  hLowerLin i j _ h := by omega

@[simp] theorem eval_varBP {m : ℕ} (v : Fin m) (x : Fin m → ZMod 2) :
    (varBP v).eval x = x v := by
  unfold eval evalMatrix varBP
  simp [Matrix.det_unique]

/-- **Zero-Size-Overhead Negation (`notBP`):** flips the single top-right constant entry `(0, last n)`
by `+ 1`, flipping `det(M(x))` by `+ 1` with ZERO extra rows or columns! -/
def notBP {m n : ℕ} (bp : ParityBP m n) : ParityBP m n where
  constEntry i j := bp.constEntry i j + if i = 0 ∧ j = Fin.last n then 1 else 0
  linEntry := bp.linEntry
  hSubdiagConst i j hij := by
    have hnot : ¬ (i = 0 ∧ j = Fin.last n) := by rintro ⟨rfl, _⟩; simp at hij
    simp [hnot, bp.hSubdiagConst i j hij]
  hBelowConst i j hij := by
    have hnot : ¬ (i = 0 ∧ j = Fin.last n) := by rintro ⟨rfl, _⟩; simp at hij
    simp [hnot, bp.hBelowConst i j hij]
  hLowerLin := bp.hLowerLin

@[simp] theorem eval_notBP {m n : ℕ} (bp : ParityBP m n) (x : Fin m → ZMod 2) :
    (notBP bp).eval x = bp.eval x + 1 := by
  have hAgree : ∀ i j : Fin (n + 1), ¬ (i = 0 ∧ j = Fin.last n) →
      (notBP bp).evalMatrix x i j = bp.evalMatrix x i j := by
    intro i j hnot
    simp [evalMatrix, notBP, hnot]
  have hdiff := det_add_of_unitHessenberg_agree_except_topRight
    ((notBP bp).evalMatrix_isUnitHessenberg x) (bp.evalMatrix_isUnitHessenberg x) hAgree
  have htop : (notBP bp).evalMatrix x 0 (Fin.last n) + bp.evalMatrix x 0 (Fin.last n) = 1 := by
    simp only [evalMatrix, notBP, Matrix.of_apply, and_self, ↓reduceIte]
    ring_nf; simp [show (2 : ZMod 2) = 0 by decide]
  rw [htop] at hdiff
  have hadd := congrArg (· + bp.eval x) hdiff
  change (notBP bp).eval x + bp.eval x + bp.eval x = 1 + bp.eval x at hadd
  rw [add_assoc, f2_add_self, add_zero, add_comm] at hadd
  exact hadd

/-- **Block Lower-Triangular `AND` (`andBP`):**
Combines `bp₁ : ParityBP m n₁` (size `n₁ + 1`) and `bp₂ : ParityBP m n₂` (size `n₂ + 1`) into a
`ParityBP m (n₁ + n₂ + 1)` (size `(n₁ + 1) + (n₂ + 1)`) computing `bp₁.eval x * bp₂.eval x`! -/
def andBP {m n₁ n₂ : ℕ} (bp₁ : ParityBP m n₁) (bp₂ : ParityBP m n₂) :
    ParityBP m (n₁ + n₂ + 1) where
  constEntry i j :=
    if hi : i.val < n₁ + 1 then
      if hj : j.val < n₁ + 1 then bp₁.constEntry ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if hj : j.val < n₁ + 1 then
        if i.val = n₁ + 1 ∧ j.val = n₁ then 1 else 0
      else bp₂.constEntry ⟨i.val - (n₁ + 1), by omega⟩ ⟨j.val - (n₁ + 1), by omega⟩
  linEntry i j a :=
    if hi : i.val < n₁ + 1 then
      if hj : j.val < n₁ + 1 then bp₁.linEntry ⟨i.val, hi⟩ ⟨j.val, hj⟩ a else 0
    else
      if hj : j.val < n₁ + 1 then 0
      else bp₂.linEntry ⟨i.val - (n₁ + 1), by omega⟩ ⟨j.val - (n₁ + 1), by omega⟩ a
  hSubdiagConst i j hij := by
    split_ifs with hi hj hj2 hcorner
    · exact bp₁.hSubdiagConst _ _ hij
    · omega
    · rfl
    · omega
    · exact bp₂.hSubdiagConst _ _ (by dsimp; omega)
  hBelowConst i j hij := by
    split_ifs with hi hj hj2 hcorner
    · exact bp₁.hBelowConst _ _ hij
    · omega
    · omega
    · rfl
    · exact bp₂.hBelowConst _ _ (by dsimp; omega)
  hLowerLin i j a hij := by
    split_ifs with hi hj hj2
    · exact bp₁.hLowerLin _ _ a hij
    · rfl
    · rfl
    · exact bp₂.hLowerLin _ _ a (by dsimp; omega)

@[simp] theorem eval_andBP {m n₁ n₂ : ℕ} (bp₁ : ParityBP m n₁) (bp₂ : ParityBP m n₂)
    (x : Fin m → ZMod 2) :
    (andBP bp₁ bp₂).eval x = bp₁.eval x * bp₂.eval x := by
  let e : Fin (n₁ + 1) ⊕ Fin (n₂ + 1) ≃ Fin ((n₁ + n₂ + 1) + 1) :=
    finSumFinEquiv.trans (finCongr (by omega))
  let Esub : Matrix (Fin (n₂ + 1)) (Fin (n₁ + 1)) (ZMod 2) :=
    Matrix.of fun i j => if i.val = 0 ∧ j.val = n₁ then 1 else 0
  have hsub :
      ((andBP bp₁ bp₂).evalMatrix x).submatrix e e =
        Matrix.fromBlocks (bp₁.evalMatrix x) 0 Esub (bp₂.evalMatrix x) := by
    ext i j
    cases i with
    | inl i₁ =>
      cases j with
      | inl j₁ =>
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, evalMatrix, andBP,
          Matrix.of_apply, e, Equiv.trans_apply, finSumFinEquiv_apply_left, finCongr_apply,
          Fin.val_cast, Fin.val_castAdd, i₁.isLt, j₁.isLt, ↓reduceDIte]
      | inr j₂ =>
        have hnot : ¬ (n₁ + 1 + j₂.val < n₁ + 1) := by omega
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, evalMatrix, andBP,
          Matrix.of_apply, Matrix.zero_apply, e, Equiv.trans_apply, finSumFinEquiv_apply_left,
          finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast, Fin.val_castAdd,
          Fin.val_natAdd, i₁.isLt, hnot, ↓reduceDIte, zero_mul, Finset.sum_const_zero, add_zero]
    | inr i₂ =>
      cases j with
      | inl j₁ =>
        have hnot : ¬ (n₁ + 1 + i₂.val < n₁ + 1) := by omega
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, evalMatrix, andBP, Esub,
          Matrix.of_apply, e, Equiv.trans_apply, finSumFinEquiv_apply_right,
          finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast, Fin.val_natAdd,
          Fin.val_castAdd, hnot, j₁.isLt, ↓reduceDIte, zero_mul, Finset.sum_const_zero, add_zero]
        simp
      | inr j₂ =>
        have hnot1 : ¬ (n₁ + 1 + i₂.val < n₁ + 1) := by omega
        have hnot2 : ¬ (n₁ + 1 + j₂.val < n₁ + 1) := by omega
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, evalMatrix, andBP,
          Matrix.of_apply, e, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply,
          Fin.val_cast, Fin.val_natAdd, hnot1, hnot2, ↓reduceDIte, Nat.add_sub_cancel_left]
  unfold eval
  rw [← Matrix.det_submatrix_equiv_self e ((andBP bp₁ bp₂).evalMatrix x), hsub,
    Matrix.det_fromBlocks_zero₁₂]

/-- De Morgan `OR` (`orBP`) of size `n₁ + n₂ + 1`: `¬(¬bp₁ ∧ ¬bp₂)`. -/
def orBP {m n₁ n₂ : ℕ} (bp₁ : ParityBP m n₁) (bp₂ : ParityBP m n₂) :
    ParityBP m (n₁ + n₂ + 1) :=
  notBP (andBP (notBP bp₁) (notBP bp₂))

@[simp] theorem eval_orBP {m n₁ n₂ : ℕ} (bp₁ : ParityBP m n₁) (bp₂ : ParityBP m n₂)
    (x : Fin m → ZMod 2) :
    (orBP bp₁ bp₂).eval x = bp₁.eval x + bp₂.eval x + bp₁.eval x * bp₂.eval x := by
  simp only [orBP, eval_notBP, eval_andBP]
  ring_nf; simp [show (2 : ZMod 2) = 0 by decide]

/-- Dimension-cast a `ParityBP m n₁` along `n₁ = n₂`. -/
def castDim {m n₁ n₂ : ℕ} (h : n₁ = n₂) (bp : ParityBP m n₁) : ParityBP m n₂ :=
  h ▸ bp

@[simp] theorem eval_castDim {m n₁ n₂ : ℕ} (h : n₁ = n₂) (bp : ParityBP m n₁)
    (x : Fin m → ZMod 2) :
    (castDim h bp).eval x = bp.eval x := by
  subst h; rfl

/-- Add `d` padding dimensions to a `ParityBP m n` without changing its function. -/
def padAdd {m n : ℕ} : (d : ℕ) → ParityBP m n → ParityBP m (n + d)
  | 0, bp => bp
  | d + 1, bp => castDim (by omega) (andBP (padAdd d bp) (constBP m 1))

theorem eval_padAdd {m n : ℕ} (d : ℕ) (bp : ParityBP m n) (x : Fin m → ZMod 2) :
    (padAdd d bp).eval x = bp.eval x := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp [padAdd, ih]

/-- Pad a `ParityBP m n` up to any larger dimension `N ≥ n` without changing its function! -/
def padTo {m n N : ℕ} (h : n ≤ N) (bp : ParityBP m n) : ParityBP m N :=
  castDim (by omega) (padAdd (N - n) bp)

theorem eval_padTo {m n N : ℕ} (h : n ≤ N) (bp : ParityBP m n) (x : Fin m → ZMod 2) :
    (padTo h bp).eval x = bp.eval x := by
  simp [padTo, eval_padAdd]

end ParityBP

theorem literalTree_leafSize_pos {m : ℕ} (t : DeMorganFormula.LiteralTree m) :
    1 ≤ t.toFormula.leafSize := by
  induction t with
  | lit neg i => cases neg <;> simp [DeMorganFormula.LiteralTree.toFormula]
  | and p q ihp _ =>
    simp only [DeMorganFormula.LiteralTree.toFormula, DeMorganFormula.leafSize_and]; omega
  | or p q ihp _ =>
    simp only [DeMorganFormula.LiteralTree.toFormula, DeMorganFormula.leafSize_or]; omega

/-- Direct structural compilation of any `LiteralTree m` into a `ParityBP` of dimension
`t.toFormula.leafSize - 1` (i.e. matrix size EXACTLY `t.toFormula.leafSize`!). -/
def literalTreeToParityBP {m : ℕ} :
    (t : DeMorganFormula.LiteralTree m) → ParityBP m (t.toFormula.leafSize - 1)
  | .lit neg i =>
    let base : ParityBP m 0 := ParityBP.varBP i
    ParityBP.castDim (by cases neg <;> simp [DeMorganFormula.LiteralTree.toFormula])
      (if neg then ParityBP.notBP base else base)
  | .and p q =>
    have hp : 1 ≤ p.toFormula.leafSize := literalTree_leafSize_pos p
    have hq : 1 ≤ q.toFormula.leafSize := literalTree_leafSize_pos q
    ParityBP.castDim (by
      simp only [DeMorganFormula.LiteralTree.toFormula, DeMorganFormula.leafSize_and]; omega)
      (ParityBP.andBP (literalTreeToParityBP p) (literalTreeToParityBP q))
  | .or p q =>
    have hp : 1 ≤ p.toFormula.leafSize := literalTree_leafSize_pos p
    have hq : 1 ≤ q.toFormula.leafSize := literalTree_leafSize_pos q
    ParityBP.castDim (by
      simp only [DeMorganFormula.LiteralTree.toFormula, DeMorganFormula.leafSize_or]; omega)
      (ParityBP.orBP (literalTreeToParityBP p) (literalTreeToParityBP q))

private theorem boolToF2_not (b : Bool) : boolToF2 (!b) = boolToF2 b + 1 := by
  cases b <;> decide

private theorem boolToF2_or (a b : Bool) :
    boolToF2 (a || b) = boolToF2 a + boolToF2 b + boolToF2 a * boolToF2 b := by
  cases a <;> cases b <;> decide

theorem eval_literalTreeToParityBP {m : ℕ} (t : DeMorganFormula.LiteralTree m)
    (x : Fin m → ZMod 2) :
    (literalTreeToParityBP t).eval x = boolToF2 (t.toFormula.eval (fun i => f2ToBool (x i))) := by
  induction t with
  | lit neg i =>
    cases neg
    · rw [literalTreeToParityBP, ParityBP.eval_castDim]
      simp [DeMorganFormula.LiteralTree.toFormula, DeMorganFormula.eval, boolToF2_f2ToBool]
    · rw [literalTreeToParityBP, ParityBP.eval_castDim]
      simp [DeMorganFormula.LiteralTree.toFormula, DeMorganFormula.eval, boolToF2_not, boolToF2_f2ToBool]
  | and p q ihp ihq =>
    rw [literalTreeToParityBP, ParityBP.eval_castDim]
    simp [DeMorganFormula.LiteralTree.toFormula, DeMorganFormula.eval, boolToF2_and, ihp, ihq]
  | or p q ihp ihq =>
    rw [literalTreeToParityBP, ParityBP.eval_castDim]
    simp [DeMorganFormula.LiteralTree.toFormula, DeMorganFormula.eval, boolToF2_or, ihp, ihq]

/-- Helper compiling a reduced `Sum Bool (LiteralTree m)` of leaf size `≤ s` into `ParityBP m s`. -/
def reducedToParityBP {m s : ℕ} :
    (r : Sum Bool (DeMorganFormula.LiteralTree m)) →
    (DeMorganFormula.fromReduced r).leafSize ≤ s → ParityBP m s
  | .inl b, _ => ParityBP.padTo (Nat.zero_le s) (ParityBP.constBP m (boolToF2 b))
  | .inr t, hle => ParityBP.padTo (by change t.toFormula.leafSize ≤ s at hle; omega) (literalTreeToParityBP t)

theorem eval_reducedToParityBP {m s : ℕ} (r : Sum Bool (DeMorganFormula.LiteralTree m))
    (hle : (DeMorganFormula.fromReduced r).leafSize ≤ s) (x : Fin m → ZMod 2) :
    (reducedToParityBP r hle).eval x =
      boolToF2 ((DeMorganFormula.fromReduced r).eval (fun i => f2ToBool (x i))) := by
  cases r with
  | inl b => simp [reducedToParityBP, ParityBP.eval_padTo, DeMorganFormula.fromReduced, DeMorganFormula.eval]
  | inr t => simp [reducedToParityBP, ParityBP.eval_padTo, eval_literalTreeToParityBP, DeMorganFormula.fromReduced]

/-- **Compile ANY `DeMorganFormula m` of Leaf Size `s` into a `ParityBP m s` (Matrix Size `s + 1`!):**
Folds constants via `DeMorganFormula.reduce`, compiles `LiteralTree` directly, and pads cleanly to
dimension `φ.leafSize`. -/
def deMorganFormulaToParityBP {m : ℕ} (φ : DeMorganFormula m) : ParityBP m φ.leafSize :=
  reducedToParityBP (φ.reduce false) (φ.reduce_leafSize_le false)

/-- Exact evaluation agreement between `deMorganFormulaToParityBP φ` and `φ.eval`. -/
theorem eval_deMorganFormulaToParityBP {m : ℕ} (φ : DeMorganFormula m) (x : Fin m → ZMod 2) :
    (deMorganFormulaToParityBP φ).eval x = boolToF2 (φ.eval (fun i => f2ToBool (x i))) := by
  unfold deMorganFormulaToParityBP
  rw [eval_reducedToParityBP, φ.reduce_eval false]
  simp

/-- **Ishai–Kushilevitz Degree-3 Stretch-Preserving Compilation of ANY `DeMorganFormula` Tuple:**
Given `N` De Morgan formulas `φ : Fin N → DeMorganFormula m` each of leaf size `≤ S`, compiles the
entire `N`-output Boolean map `x ↦ (φ 0 x, ..., φ (N-1) x)` into a degree-3 `PerfectRandEnc` with
`ρ = N * ikRandLen S` random bits, exact preserved stretch `(ρ + N) - (m + ρ) = N - m`, and exact
degree-`≤ 3` polynomial certificates for EVERY output bit! -/
noncomputable def formulaTupleIKRandEnc {m N S : ℕ}
    (φ : Fin N → DeMorganFormula m) (hS : ∀ i : Fin N, (φ i).leafSize ≤ S) :
    PerfectRandEnc
      (fun (x : Fin m → ZMod 2) (i : Fin N) => boolToF2 ((φ i).eval (fun a => f2ToBool (x a))))
      (N * ikRandLen S) :=
  let bp : Fin N → ParityBP m S := fun i => ParityBP.padTo (hS i) (deMorganFormulaToParityBP (φ i))
  let R : ∀ i : Fin N, PerfectRandEnc
      (fun (x : Fin m → ZMod 2) (_ : Fin 1) => boolToF2 ((φ i).eval (fun a => f2ToBool (x a))))
      (ikRandLen S) := fun i =>
    { enc := (ikRandEnc (bp i)).enc
      dec := (ikRandEnc (bp i)).dec
      correct := fun x r => by
        rw [(ikRandEnc (bp i)).correct]
        funext j; fin_cases j
        dsimp [bp]
        rw [ParityBP.eval_padTo, eval_deMorganFormulaToParityBP]
      fiber_surj := fun x z hz => by
        apply (ikRandEnc (bp i)).fiber_surj x z
        rw [hz]
        funext j; fin_cases j
        dsimp [bp]
        rw [ParityBP.eval_padTo, eval_deMorganFormulaToParityBP] }
  perfectRandEnc_pi (fun i x => boolToF2 ((φ i).eval (fun a => f2ToBool (x a)))) R

/-- Every output bit of `formulaTupleIKRandEnc φ hS` has `BoolPoly` degree `≤ 3`! -/
theorem formulaTupleIKRandEnc_deg_le_three {m N S : ℕ}
    (φ : Fin N → DeMorganFormula m) (hS : ∀ i : Fin N, (φ i).leafSize ≤ S)
    (out : Fin (N * ikRandLen S + N)) :
    (boolPolyOfFn (fun xr : Fin (m + N * ikRandLen S) → ZMod 2 =>
      (formulaTupleIKRandEnc φ hS).enc (fstF2 xr) (sndF2 xr) out)).deg ≤ 3 := by
  let p := (finProdFinEquiv (m := N) (n := ikRandLen S + 1)).symm
    (Fin.cast (by ring : N * ikRandLen S + N = N * (ikRandLen S + 1)) out)
  let bp : ParityBP m S := ParityBP.padTo (hS p.1) (deMorganFormulaToParityBP (φ p.1))
  let basePoly : BoolPoly (m + ikRandLen S) := ikOutputPoly bp p.2
  -- Relabel variables from `Fin (m + ikRandLen S)` into `Fin (m + N * ikRandLen S)`.
  let emb : Fin (m + ikRandLen S) → Fin (m + N * ikRandLen S) := fun u =>
    if h : u.val < m then ⟨u.val, by omega⟩
    else ⟨m + (finProdFinEquiv (p.1, (⟨u.val - m, by omega⟩ : Fin (ikRandLen S)))).val, by
      have := (finProdFinEquiv (p.1, (⟨u.val - m, by omega⟩ : Fin (ikRandLen S)))).isLt
      omega⟩
  let lifted : BoolPoly (m + N * ikRandLen S) :=
    ∑ T ∈ basePoly.supp, BoolPoly.monomial (T.image emb)
  apply boolPolyOfFn_deg_le_of_eq lifted
  · refine BoolPoly.deg_sum_le _ _ 3 fun T hT => ?_
    rw [BoolPoly.deg_monomial]
    exact le_trans Finset.card_image_le
      (le_trans (BoolPoly.card_le_deg hT) (ikOutputPoly_deg_le_three bp p.2))
  · intro xr
    have heval : lifted.eval xr = basePoly.eval (joinF2 (fstF2 xr) (unpackF2Block (sndF2 xr) p.1)) := by
      unfold lifted
      rw [BoolPoly.eval_sum]
      conv_rhs => unfold BoolPoly.eval
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [BoolPoly.eval_monomial]
      have hemb_inj : Function.Injective emb := by
        intro u₁ u₂ hEq
        unfold emb at hEq
        split_ifs at hEq with h1 h2 h2
        · exact Fin.ext (by simpa using congrArg Fin.val hEq)
        · have hv := congrArg Fin.val hEq; dsimp at hv; omega
        · have hv := congrArg Fin.val hEq; dsimp at hv; omega
        · have hv := congrArg Fin.val hEq; dsimp at hv
          have hfin : finProdFinEquiv (p.1, (⟨u₁.val - m, by omega⟩ : Fin (ikRandLen S))) =
              finProdFinEquiv (p.1, (⟨u₂.val - m, by omega⟩ : Fin (ikRandLen S))) :=
            Fin.ext (by omega)
          have h2' := congrArg Prod.snd (finProdFinEquiv.injective hfin)
          exact Fin.ext (by have := congrArg Fin.val h2'; dsimp at this; omega)
      rw [Finset.prod_image (fun a _ b _ h => hemb_inj h)]
      refine Finset.prod_congr rfl fun u _ => ?_
      unfold emb joinF2 fstF2 sndF2 unpackF2Block
      split_ifs with hu
      · rfl
      · rfl
    rw [heval]
    change (ikOutputPoly bp p.2).eval (joinF2 (fstF2 xr) (unpackF2Block (sndF2 xr) p.1)) = _
    rw [ikOutputPoly_eval]
    rfl

/-! ### 2E. Applebaum–Ishai–Kushilevitz (2006) Degree-3 → `NC⁰_4` (`LocalPrinter _ _ 4`) Localizing Gadget -/

/-- Optional degree-`≤ 3` monomial term (`none` evaluates to `0`, `some S` evaluates to `∏ j ∈ S, x j`). -/
def evalOptMon {M : ℕ} (x : Fin M → ZMod 2) : Option (Finset (Fin M)) → ZMod 2
  | none => 0
  | some S => ∏ j ∈ S, x j

/-- Computable sorted list of elements of `S : Finset (Fin M)`. -/
def finsetElems {M : ℕ} (S : Finset (Fin M)) : List (Fin M) :=
  (List.finRange M).filter fun a => decide (a ∈ S)

private theorem nodup_finsetElems {M : ℕ} (S : Finset (Fin M)) : (finsetElems S).Nodup :=
  (List.nodup_finRange M).filter _

private theorem mem_finsetElems {M : ℕ} (S : Finset (Fin M)) (a : Fin M) :
    a ∈ finsetElems S ↔ a ∈ S := by
  simp [finsetElems]

private theorem length_finsetElems {M : ℕ} (S : Finset (Fin M)) :
    (finsetElems S).length = S.card := by
  have hto : (finsetElems S).toFinset = S := by ext a; simp [mem_finsetElems]
  rw [← List.toFinset_card_of_nodup (nodup_finsetElems S), hto]

private theorem prod_finsetElems {M : ℕ} (S : Finset (Fin M)) (x : Fin M → ZMod 2) :
    ((finsetElems S).map x).prod = ∏ j ∈ S, x j := by
  have hto : (finsetElems S).toFinset = S := by ext a; simp [mem_finsetElems]
  conv_rhs => rw [← hto]
  rw [← List.prod_toFinset _ (nodup_finsetElems S)]

/-- **AIK '06 `NC⁰_4` Perfect Randomized Encoding of ANY Sum of `T` Degree-`≤ 3` Monomials:**
Uses `2 * T` random bits `(s, u)` and outputs `2 * T + 1` bits, EVERY output depending on at most
`4` variables (`m_t(x) + s_t` has `≤ 3 + 1 = 4` vars; chain bits `u_{t-1} + s_t + u_t` have `≤ 3` vars)! -/
def aikSumRandEnc {M T : ℕ} (terms : Fin T → Option (Finset (Fin M))) :
    PerfectRandEnc
      (fun (x : Fin M → ZMod 2) (_ : Fin 1) => ∑ t : Fin T, evalOptMon x (terms t))
      (2 * T) where
  enc x r :=
    let s : Fin T → ZMod 2 := fun t => r ⟨t.val, by omega⟩
    let u : Fin T → ZMod 2 := fun t => r ⟨T + t.val, by omega⟩
    fun idx =>
      if h1 : idx.val < T then
        evalOptMon x (terms ⟨idx.val, h1⟩) + s ⟨idx.val, h1⟩
      else if h2 : idx.val < 2 * T then
        let t : Fin T := ⟨idx.val - T, by omega⟩
        (if ht : 0 < t.val then u ⟨t.val - 1, by omega⟩ else 0) + s t + u t
      else
        if hT : 0 < T then u ⟨T - 1, by omega⟩ else 0
  dec z _ := ∑ i : Fin (2 * T + 1), z i
  correct x r := by
    funext j; fin_cases j
    dsimp only
    let s : Fin T → ZMod 2 := fun t => r ⟨t.val, by omega⟩
    let u : Fin T → ZMod 2 := fun t => r ⟨T + t.val, by omega⟩
    -- Split `Fin (2 * T + 1)` into `[0, T)`, `[T, 2T)`, and `2T`.
    have hsplit :
        (∑ idx : Fin (2 * T + 1),
            if h1 : idx.val < T then evalOptMon x (terms ⟨idx.val, h1⟩) + s ⟨idx.val, h1⟩
            else if h2 : idx.val < 2 * T then
              let t : Fin T := ⟨idx.val - T, by omega⟩
              (if ht : 0 < t.val then u ⟨t.val - 1, by omega⟩ else 0) + s t + u t
            else if hT : 0 < T then u ⟨T - 1, by omega⟩ else 0) =
        (∑ t : Fin T, (evalOptMon x (terms t) + s t)) +
        (∑ t : Fin T, ((if ht : 0 < t.val then u ⟨t.val - 1, by omega⟩ else 0) + s t + u t)) +
        (if hT : 0 < T then u ⟨T - 1, by omega⟩ else 0) := by
      rw [Fin.sum_univ_castSucc]
      have hlast : ¬ ((Fin.last (2 * T)).val < T) ∧ ¬ ((Fin.last (2 * T)).val < 2 * T) := by
        simp; omega
      simp only [hlast.1, hlast.2, ↓reduceDIte]
      congr 1
      have h2T : 2 * T = T + T := by ring
      let e : Fin (T + T) ≃ Fin (2 * T) := finCongr h2T.symm
      rw [← Equiv.sum_comp e, Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun t _ => ?_
        have ht : (e (Fin.castAdd T t)).val = t.val := by simp [e]
        simp [ht, t.isLt]
      · refine Finset.sum_congr rfl fun t _ => ?_
        have hv : (e (Fin.natAdd T t)).val = T + t.val := by simp [e]; omega
        have h1 : ¬ (T + t.val < T) := by omega
        have h2 : T + t.val < 2 * T := by omega
        simp only [Fin.val_castSucc, hv, h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left]
    rw [hsplit]
    -- Telescoping sum `∑ t : Fin T, ((if 0 < t then u (t-1) else 0) + u t) = if 0 < T then u (T-1) else 0`.
    have htele : ∀ (k : ℕ) (v : Fin k → ZMod 2),
        (∑ t : Fin k, ((if ht : 0 < t.val then v ⟨t.val - 1, by omega⟩ else 0) + v t)) =
          if hk : 0 < k then v ⟨k - 1, by omega⟩ else 0 := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro v
        rw [Fin.sum_univ_castSucc]
        have hrec := ih (fun t : Fin k => v t.castSucc)
        have hcast :
            (∑ t : Fin k, ((if ht : 0 < t.castSucc.val then v ⟨t.castSucc.val - 1, by omega⟩ else 0) +
              v t.castSucc)) =
            ∑ t : Fin k, ((if ht : 0 < t.val then v (⟨t.val - 1, by omega⟩ : Fin k).castSucc else 0) +
              v t.castSucc) := by
          refine Finset.sum_congr rfl fun t _ => by simp
        rw [hcast, hrec]
        by_cases hk : 0 < k
        · simp only [hk, Nat.zero_lt_succ, Fin.val_last, ↓reduceDIte, Nat.add_sub_cancel]
          have heq : (⟨k - 1, by omega⟩ : Fin k).castSucc = ⟨k - 1, by omega⟩ := rfl
          have hcancel : ∀ a b : ZMod 2, a + (a + b) = b := fun a b => by
            ring_nf; simp [show (2 : ZMod 2) = 0 by decide]
          rw [heq, hcancel]
          rfl
        · have hk0 : k = 0 := by omega
          subst hk0; simp
    have hsum1 : (∑ t : Fin T, (evalOptMon x (terms t) + s t)) =
        (∑ t : Fin T, evalOptMon x (terms t)) + ∑ t : Fin T, s t := Finset.sum_add_distrib
    have hsum2 :
        (∑ t : Fin T, ((if ht : 0 < t.val then u ⟨t.val - 1, by omega⟩ else 0) + s t + u t)) =
        (∑ t : Fin T, ((if ht : 0 < t.val then u ⟨t.val - 1, by omega⟩ else 0) + u t)) +
          ∑ t : Fin T, s t := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hsum1, hsum2, htele T u]
    ring_nf; simp [show (2 : ZMod 2) = 0 by decide]
  fiber_surj x z hz := by
    let s : Fin T → ZMod 2 := fun t => z ⟨t.val, by omega⟩ + evalOptMon x (terms t)
    let u : Fin T → ZMod 2 := fun t =>
      ∑ i : Fin T, if i.val ≤ t.val then z ⟨T + i.val, by omega⟩ + s i else 0
    let r : Fin (2 * T) → ZMod 2 := fun idx =>
      if h : idx.val < T then s ⟨idx.val, h⟩ else u ⟨idx.val - T, by omega⟩
    have hrs : ∀ t : Fin T, r ⟨t.val, by omega⟩ = s t := fun t => by simp [r, t.isLt]
    have hru : ∀ t : Fin T, r ⟨T + t.val, by omega⟩ = u t := fun t => by
      have hnot : ¬ (T + t.val < T) := by omega
      simp [r, hnot]
    refine ⟨r, funext fun idx => ?_⟩
    dsimp only
    by_cases h1 : idx.val < T
    · simp only [h1, ↓reduceDIte]
      have hs1 := hrs ⟨idx.val, h1⟩
      dsimp only at hs1
      rw [hs1]
      simp only [s]; ring_nf; simp [show (2 : ZMod 2) = 0 by decide]
    · by_cases h2 : idx.val < 2 * T
      · simp only [h1, h2, ↓reduceDIte]
        set t : Fin T := ⟨idx.val - T, by omega⟩
        rw [hrs t, hru t]
        by_cases ht : 0 < idx.val - T
        · have ht' : 0 < t.val := ht
          simp only [ht, ↓reduceDIte]
          have hru_prev : r ⟨T + (idx.val - T - 1), by omega⟩ = u ⟨t.val - 1, by omega⟩ :=
            hru ⟨t.val - 1, by omega⟩
          rw [hru_prev]
          have hu_diff : u ⟨t.val - 1, by omega⟩ + u t = z ⟨T + t.val, by omega⟩ + s t := by
            unfold u
            rw [← Finset.sum_add_distrib, Finset.sum_eq_single t]
            · have hnot : ¬ (t.val ≤ t.val - 1) := by omega
              simp [hnot]
            · intro i _ hit
              have hne : i.val ≠ t.val := fun h => hit (Fin.ext h)
              by_cases hle : i.val ≤ t.val
              · have hle' : i.val ≤ t.val - 1 := by omega
                simp [hle, hle', f2_add_self]
              · have hle' : ¬ (i.val ≤ t.val - 1) := by omega
                simp [hle, hle']
            · intro h; exact (h (Finset.mem_univ t)).elim
          have hstep : u ⟨t.val - 1, by omega⟩ + s t + u t =
              (u ⟨t.val - 1, by omega⟩ + u t) + s t := by ring
          rw [hstep, hu_diff]
          have hidx : (⟨T + t.val, by omega⟩ : Fin (2 * T + 1)) = idx := by ext; dsimp [t]; omega
          rw [hidx]; ring_nf; simp [show (2 : ZMod 2) = 0 by decide]
        · simp only [ht, ↓reduceDIte, zero_add]
          have ht0 : t.val = 0 := by change idx.val - T = 0; omega
          have hu0 : u t = z ⟨T + t.val, by omega⟩ + s t := by
            unfold u
            rw [Finset.sum_eq_single t]
            · simp
            · intro i _ hit
              have hnot : ¬ (i.val ≤ t.val) := by
                have hne : i.val ≠ t.val := fun h => hit (Fin.ext h)
                omega
              simp [hnot]
            · intro h; exact (h (Finset.mem_univ t)).elim
          rw [hu0]
          have hidx : (⟨T + t.val, by omega⟩ : Fin (2 * T + 1)) = idx := by ext; dsimp [t]; omega
          rw [hidx]; ring_nf; simp [show (2 : ZMod 2) = 0 by decide]
      · simp only [h1, h2, ↓reduceDIte]
        have hidx_last : idx = Fin.last (2 * T) := by ext; simp; omega
        rw [hidx_last]
        have hz0 : (∑ i : Fin (2 * T + 1), z i) = ∑ t : Fin T, evalOptMon x (terms t) :=
          congrFun hz 0
        rw [Fin.sum_univ_castSucc] at hz0
        have h2T : 2 * T = T + T := by ring
        let e : Fin (T + T) ≃ Fin (2 * T) := finCongr h2T.symm
        rw [← Equiv.sum_comp e, Fin.sum_univ_add] at hz0
        have hA : (∑ t : Fin T, z (e (Fin.castAdd T t)).castSucc) =
            ∑ t : Fin T, z ⟨t.val, by omega⟩ :=
          Finset.sum_congr rfl fun t _ =>
            congrArg z (Fin.ext (by simp [e]))
        have hB : (∑ t : Fin T, z (e (Fin.natAdd T t)).castSucc) =
            ∑ t : Fin T, z ⟨T + t.val, by omega⟩ :=
          Finset.sum_congr rfl fun t _ =>
            congrArg z (Fin.ext (by simp [e]; omega))
        rw [hA, hB] at hz0
        by_cases hT : 0 < T
        · simp only [hT, ↓reduceDIte]
          rw [hru ⟨T - 1, by omega⟩]
          have huLast : u ⟨T - 1, by omega⟩ =
              (∑ t : Fin T, z ⟨T + t.val, by omega⟩) +
              (∑ t : Fin T, z ⟨t.val, by omega⟩) +
              (∑ t : Fin T, evalOptMon x (terms t)) := by
            unfold u
            have hall : ∀ i : Fin T, i.val ≤ T - 1 := fun i => by omega
            simp only [hall, ↓reduceIte, s]
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]; ring
          rw [huLast, ← hz0]
          ring_nf; simp [show (2 : ZMod 2) = 0 by decide]
        · have hT0 : T = 0 := by omega
          subst hT0
          simp only [lt_irrefl, ↓reduceDIte]
          simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, zero_add] at hz0
          exact hz0.symm

/-- Clean 4-tuple selector on `Fin 4` avoiding `Matrix.vecHead`/`Matrix.vecTail` reduction noise. -/
def fin4Sel {α : Type*} (a b c d : α) (k : Fin 4) : α :=
  match k.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

@[simp] theorem fin4Sel_0 {α : Type*} (a b c d : α) : fin4Sel a b c d 0 = a := rfl
@[simp] theorem fin4Sel_1 {α : Type*} (a b c d : α) : fin4Sel a b c d 1 = b := rfl
@[simp] theorem fin4Sel_2 {α : Type*} (a b c d : α) : fin4Sel a b c d 2 = c := rfl
@[simp] theorem fin4Sel_3 {α : Type*} (a b c d : α) : fin4Sel a b c d 3 = d := rfl

/-- **Explicit `NC⁰_4` (`LocalPrinter (M + 2 * T) (2 * T + 1) 4`) Realization of `aikSumRandEnc`!** -/
def aikSumLocalPrinter {M T : ℕ} (hpos : 0 < M + 2 * T)
    (terms : Fin T → Option (Finset (Fin M))) :
    LocalPrinter (M + 2 * T) (2 * T + 1) 4 where
  deps idx :=
    let d0 : Fin (M + 2 * T) := ⟨0, hpos⟩
    if h1 : idx.val < T then
      let sWire : Fin (M + 2 * T) := ⟨M + idx.val, by omega⟩
      match terms ⟨idx.val, h1⟩ with
      | none => fun _ => sWire
      | some S =>
        let L := finsetElems S
        fin4Sel
          ((L[0]?.map (fun a => (⟨a.val, by omega⟩ : Fin (M + 2 * T)))).getD d0)
          ((L[1]?.map (fun a => (⟨a.val, by omega⟩ : Fin (M + 2 * T)))).getD d0)
          ((L[2]?.map (fun a => (⟨a.val, by omega⟩ : Fin (M + 2 * T)))).getD d0)
          sWire
    else if h2 : idx.val < 2 * T then
      let t := idx.val - T
      let sWire : Fin (M + 2 * T) := ⟨M + t, by omega⟩
      let uWire : Fin (M + 2 * T) := ⟨M + (T + t), by omega⟩
      let uPrev : Fin (M + 2 * T) := if ht : 0 < t then ⟨M + (T + (t - 1)), by omega⟩ else d0
      fin4Sel uPrev sWire uWire d0
    else
      let uLast : Fin (M + 2 * T) := if hT : 0 < T then ⟨M + (T + (T - 1)), by omega⟩ else d0
      fin4Sel uLast d0 d0 d0
  localFn idx bits :=
    if h1 : idx.val < T then
      match terms ⟨idx.val, h1⟩ with
      | none => bits 3
      | some S =>
        let prodBit : Bool :=
          match (finsetElems S).length with
          | 0 => true
          | 1 => bits 0
          | 2 => bits 0 && bits 1
          | _ => bits 0 && bits 1 && bits 2
        xor prodBit (bits 3)
    else if h2 : idx.val < 2 * T then
      let t := idx.val - T
      if 0 < t then xor (xor (bits 0) (bits 1)) (bits 2)
      else xor (bits 1) (bits 2)
    else
      if 0 < T then bits 0 else false

theorem eval_aikSumLocalPrinter {M T : ℕ} (hpos : 0 < M + 2 * T)
    (terms : Fin T → Option (Finset (Fin M)))
    (hDeg : ∀ t S, terms t = some S → S.card ≤ 3)
    (x : Fin M → ZMod 2) (r : Fin (2 * T) → ZMod 2) :
    (aikSumLocalPrinter hpos terms).eval (fun i => f2ToBool (joinF2 x r i)) =
      fun idx => f2ToBool ((aikSumRandEnc terms).enc x r idx) := by
  funext idx
  unfold LocalPrinter.eval aikSumLocalPrinter aikSumRandEnc
  dsimp only
  by_cases h1 : idx.val < T
  · simp only [h1, ↓reduceDIte]
    cases ht : terms ⟨idx.val, h1⟩ with
    | none =>
      simp only [evalOptMon, zero_add]
      have hnot : ¬ (M + idx.val < M) := by omega
      simp only [joinF2, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
    | some S =>
      have hcard : (finsetElems S).length ≤ 3 := by rw [length_finsetElems]; exact hDeg _ S ht
      have hmon :
          boolToF2 (match (finsetElems S).length with
            | 0 => true
            | 1 => f2ToBool (joinF2 x r ((finsetElems S)[0]?.map (fun a => (⟨a.val, by omega⟩ : Fin (M + 2 * T))) |>.getD ⟨0, hpos⟩))
            | 2 => f2ToBool (joinF2 x r ((finsetElems S)[0]?.map (fun a => (⟨a.val, by omega⟩ : Fin (M + 2 * T))) |>.getD ⟨0, hpos⟩)) &&
                   f2ToBool (joinF2 x r ((finsetElems S)[1]?.map (fun a => (⟨a.val, by omega⟩ : Fin (M + 2 * T))) |>.getD ⟨0, hpos⟩))
            | _ => f2ToBool (joinF2 x r ((finsetElems S)[0]?.map (fun a => (⟨a.val, by omega⟩ : Fin (M + 2 * T))) |>.getD ⟨0, hpos⟩)) &&
                   f2ToBool (joinF2 x r ((finsetElems S)[1]?.map (fun a => (⟨a.val, by omega⟩ : Fin (M + 2 * T))) |>.getD ⟨0, hpos⟩)) &&
                   f2ToBool (joinF2 x r ((finsetElems S)[2]?.map (fun a => (⟨a.val, by omega⟩ : Fin (M + 2 * T))) |>.getD ⟨0, hpos⟩))) =
          evalOptMon x (some S) := by
        rw [evalOptMon, ← prod_finsetElems]
        cases hL : finsetElems S with
        | nil => simp [boolToF2]
        | cons a l1 =>
          cases l1 with
          | nil =>
            simp [joinF2, a.isLt, boolToF2_f2ToBool]
          | cons b l2 =>
            cases l2 with
            | nil =>
              simp [joinF2, a.isLt, b.isLt, boolToF2_and, boolToF2_f2ToBool]
            | cons c l3 =>
              cases l3 with
              | nil =>
                simp [joinF2, a.isLt, b.isLt, c.isLt, boolToF2_and, boolToF2_f2ToBool, mul_assoc]
              | cons d l4 =>
                rw [hL] at hcard; simp at hcard; omega
      have hs : f2ToBool (joinF2 x r ⟨M + idx.val, by omega⟩) = f2ToBool (r ⟨idx.val, by omega⟩) := by
        have hnot : ¬ (M + idx.val < M) := by omega
        simp [joinF2, hnot]
      simp only [fin4Sel_0, fin4Sel_1, fin4Sel_2, fin4Sel_3]
      rw [hs, f2ToBool_add, ← hmon, f2ToBool_boolToF2]
  · by_cases h2 : idx.val < 2 * T
    · simp only [h1, h2, ↓reduceDIte]
      have hnot1 : ¬ (M + (idx.val - T) < M) := by omega
      have hnot2 : ¬ (M + (T + (idx.val - T)) < M) := by omega
      by_cases ht : 0 < idx.val - T
      · have hnot0 : ¬ (M + (T + (idx.val - T - 1)) < M) := by omega
        simp only [ht, ↓reduceDIte, ↓reduceIte, fin4Sel_0, fin4Sel_1, fin4Sel_2,
          joinF2, hnot0, hnot1, hnot2, Nat.add_sub_cancel_left, f2ToBool_add]
      · simp only [ht, ↓reduceDIte, ↓reduceIte, fin4Sel_1, fin4Sel_2,
          joinF2, hnot1, hnot2, Nat.add_sub_cancel_left, zero_add, f2ToBool_add]
    · simp only [h1, h2, ↓reduceDIte]
      by_cases hT : 0 < T
      · have hnot : ¬ (M + (T + (T - 1)) < M) := by omega
        simp only [hT, ↓reduceDIte, ↓reduceIte, fin4Sel_0, joinF2, hnot, Nat.add_sub_cancel_left]
      · simp only [hT, ↓reduceDIte, ↓reduceIte]; rfl

/-- Represent any `BoolPoly M` of `deg ≤ 3` as `T` optional monomials (`T ≥ p.supp.card`). -/
noncomputable def polyToDeg3Terms {M T : ℕ} (p : BoolPoly M) :
    Fin T → Option (Finset (Fin M)) :=
  let e : Fin p.supp.card ≃ p.supp := p.supp.equivFin.symm
  fun t => if ht : t.val < p.supp.card then some (e ⟨t.val, ht⟩).1 else none

theorem polyToDeg3Terms_spec {M T : ℕ} (p : BoolPoly M) (hdeg : p.deg ≤ 3)
    (hcard : p.supp.card ≤ T) :
    (∀ t S, polyToDeg3Terms (T := T) p t = some S → S.card ≤ 3) ∧
    ∀ x : Fin M → ZMod 2, p.eval x = ∑ t : Fin T, evalOptMon x (polyToDeg3Terms (T := T) p t) := by
  constructor
  · intro t S hS
    unfold polyToDeg3Terms at hS
    split_ifs at hS with ht
    · cases hS
      exact le_trans (BoolPoly.card_le_deg (p.supp.equivFin.symm ⟨t.val, ht⟩).2) hdeg
  · intro x
    unfold BoolPoly.eval
    rw [← Finset.sum_coe_sort p.supp,
      ← Equiv.sum_comp p.supp.equivFin.symm (fun S : p.supp => ∏ j ∈ S.1, x j)]
    symm
    rw [← Finset.sum_subset (Finset.filter_subset (fun t : Fin T => t.val < p.supp.card) Finset.univ)]
    · refine Finset.sum_bij (fun t ht => ⟨t.val, (Finset.mem_filter.mp ht).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro t₁ _ t₂ _ hEq; exact Fin.ext (by simpa using congrArg Fin.val hEq)
      · intro k _
        exact ⟨⟨k.val, lt_of_lt_of_le k.isLt hcard⟩, by simp [k.isLt], by ext; rfl⟩
      · intro t ht
        have hlt := (Finset.mem_filter.mp ht).2
        simp [polyToDeg3Terms, evalOptMon, hlt]
    · intro t _ hnot
      have hge : ¬ (t.val < p.supp.card) := by simpa using hnot
      simp [polyToDeg3Terms, evalOptMon, hge]

/-- **Full End-to-End Ishai–Kushilevitz (2002) + Applebaum–Ishai–Kushilevitz (2006) Theorem
(`formulaTuple_nc04_perfectRandEnc`):**
For ANY stretching `N`-tuple of `DeMorganFormula m` (`0 < m`, `m < N`) of leaf size `≤ S`, there
exists an explicit `ρ_total : ℕ`, a **`4`-local (`NC⁰_4`) `LocalPrinter (m + ρ_total) (ρ_total + N) 4`**,
and a `PerfectRandEnc` of `φ` realized identically by that `NC⁰_4` `LocalPrinter` with:
1. Exact stretch preservation `(ρ_total + N) - (m + ρ_total) = N - m` (strictly stretching!);
2. Every avoided target of the `NC⁰_4` `LocalPrinter` decodes via `R.dec` to an explicit string
   avoiding the `DeMorganFormula` tuple `φ`;
3. Direct wiring to `KikuchiAvoidFloor.LocalSpectralAvoidCert`! -/
theorem formulaTuple_nc04_perfectRandEnc {m N S : ℕ} (hm : 0 < m)
    (φ : Fin N → DeMorganFormula m) (hS : ∀ i : Fin N, (φ i).leafSize ≤ S) :
    ∃ (ρ : ℕ)
      (R : PerfectRandEnc
        (fun (x : Fin m → ZMod 2) (i : Fin N) => boolToF2 ((φ i).eval (fun a => f2ToBool (x a))))
        ρ)
      (G : LocalPrinter (m + ρ) (ρ + N) 4),
      (ρ + N) - (m + ρ) = N - m ∧
      (∀ x r, G.eval (fun a => f2ToBool (joinF2 x r a)) = fun out => f2ToBool (R.enc x r out)) ∧
      (∀ y : Fin (ρ + N) → Bool, G.Avoids y →
        ∀ x : Fin m → Bool, (fun i => (φ i).eval x) ≠ fun i => f2ToBool (R.dec (fun o => boolToF2 (y o)) i)) := by
  let R₁ := formulaTupleIKRandEnc φ hS
  let M₁ := m + N * ikRandLen S
  let N₁ := N * ikRandLen S + N
  let polys : Fin N₁ → BoolPoly M₁ := fun j =>
    boolPolyOfFn fun xr : Fin M₁ → ZMod 2 => R₁.enc (fstF2 xr) (sndF2 xr) j
  let T : ℕ := Finset.univ.sup fun j : Fin N₁ => (polys j).supp.card
  have hT : ∀ j : Fin N₁, (polys j).supp.card ≤ T :=
    fun j => Finset.le_sup (f := fun j : Fin N₁ => (polys j).supp.card) (Finset.mem_univ j)
  have hDeg : ∀ j : Fin N₁, (polys j).deg ≤ 3 := fun j => formulaTupleIKRandEnc_deg_le_three φ hS j
  let terms : Fin N₁ → Fin T → Option (Finset (Fin M₁)) :=
    fun j => polyToDeg3Terms (T := T) (polys j)
  let R₂coord : ∀ j : Fin N₁,
      PerfectRandEnc (fun xr (_ : Fin 1) => R₁.enc (fstF2 xr) (sndF2 xr) j) (2 * T) := fun j =>
    { enc := (aikSumRandEnc (terms j)).enc
      dec := (aikSumRandEnc (terms j)).dec
      correct := fun xr r => by
        rw [(aikSumRandEnc (terms j)).correct]
        funext u; fin_cases u
        rw [← (polyToDeg3Terms_spec (polys j) (hDeg j) (hT j)).2 xr, eval_boolPolyOfFn]
      fiber_surj := fun xr z hz => by
        apply (aikSumRandEnc (terms j)).fiber_surj xr z
        rw [hz]; funext u; fin_cases u
        rw [← (polyToDeg3Terms_spec (polys j) (hDeg j) (hT j)).2 xr, eval_boolPolyOfFn] }
  let R₂ : PerfectRandEnc (fun xr => R₁.enc (fstF2 xr) (sndF2 xr)) (N₁ * (2 * T)) :=
    perfectRandEnc_pi (fun j xr => R₁.enc (fstF2 xr) (sndF2 xr) j) R₂coord
  let R := perfectRandEnc_comp R₁ R₂
  let ρ := N₁ * (2 * T) + N * ikRandLen S
  -- Build the 4-local `LocalPrinter (m + ρ) (ρ + N) 4` directly from `aikSumLocalPrinter`!
  have hpos : 0 < M₁ + 2 * T := by dsimp [M₁]; omega
  let coordLP : Fin N₁ → LocalPrinter (M₁ + 2 * T) (2 * T + 1) 4 :=
    fun j => aikSumLocalPrinter hpos (terms j)
  -- Wire embedding from coordinate `j`'s local `Fin (M₁ + 2 * T)` into global `Fin (m + ρ)`.
  let wireEmb (j : Fin N₁) (u : Fin (M₁ + 2 * T)) : Fin (m + ρ) :=
    if h1 : u.val < m then ⟨u.val, by omega⟩
    else if h2 : u.val < M₁ then
      ⟨m + (N₁ * (2 * T) + (u.val - m)), by dsimp [M₁, ρ] at *; omega⟩
    else
      ⟨m + (finProdFinEquiv (j, (⟨u.val - M₁, by omega⟩ : Fin (2 * T)))).val, by
        have := (finProdFinEquiv (j, (⟨u.val - M₁, by omega⟩ : Fin (2 * T)))).isLt
        dsimp [ρ]; omega⟩
  let G : LocalPrinter (m + ρ) (ρ + N) 4 :=
    { deps := fun out =>
        let out' : Fin (N₁ * (2 * T) + N₁) := Fin.cast (by dsimp [ρ, N₁]; omega) out
        let p := (finProdFinEquiv (m := N₁) (n := 2 * T + 1)).symm
          (Fin.cast (by ring : N₁ * (2 * T) + N₁ = N₁ * (2 * T + 1)) out')
        fun k => wireEmb p.1 ((coordLP p.1).deps p.2 k)
      localFn := fun out =>
        let out' : Fin (N₁ * (2 * T) + N₁) := Fin.cast (by dsimp [ρ, N₁]; omega) out
        let p := (finProdFinEquiv (m := N₁) (n := 2 * T + 1)).symm
          (Fin.cast (by ring : N₁ * (2 * T) + N₁ = N₁ * (2 * T + 1)) out')
        (coordLP p.1).localFn p.2 }
  have hG_eval : ∀ x r, G.eval (fun a => f2ToBool (joinF2 x r a)) =
      fun out => f2ToBool (R.enc x r out) := by
    intro x r
    funext out
    let out' : Fin (N₁ * (2 * T) + N₁) := Fin.cast (by dsimp [ρ, N₁]; omega) out
    let p := (finProdFinEquiv (m := N₁) (n := 2 * T + 1)).symm
      (Fin.cast (by ring : N₁ * (2 * T) + N₁ = N₁ * (2 * T + 1)) out')
    have hwire : ∀ u : Fin (M₁ + 2 * T),
        joinF2 x r (wireEmb p.1 u) =
          joinF2 (joinF2 x (sndF2 r)) (unpackF2Block (fstF2 r) p.1) u := by
      intro u
      unfold wireEmb
      by_cases h1 : u.val < m
      · have h1M : u.val < m + N * ikRandLen S := by omega
        simp only [h1, h1M, ↓reduceDIte, joinF2]
      · by_cases h2 : u.val < M₁
        · have h2' : u.val < m + N * ikRandLen S := h2
          simp only [h1, h2, h2', ↓reduceDIte, joinF2, sndF2]
          have hnot : ¬ (m + (N₁ * (2 * T) + (u.val - m)) < m) := by omega
          simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
        · have h2' : ¬ (u.val < m + N * ikRandLen S) := h2
          simp only [h1, h2, h2', ↓reduceDIte, joinF2, fstF2, unpackF2Block]
          have hnot : ¬ (m + (finProdFinEquiv (p.1, (⟨u.val - M₁, by omega⟩ : Fin (2 * T)))).val < m) := by
            omega
          simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left]; rfl
    have hloc := congrFun (eval_aikSumLocalPrinter hpos (terms p.1)
      (polyToDeg3Terms_spec (polys p.1) (hDeg p.1) (hT p.1)).1
      (joinF2 x (sndF2 r)) (unpackF2Block (fstF2 r) p.1)) p.2
    have harg : (fun k : Fin 4 => f2ToBool (joinF2 x r (wireEmb p.1 ((coordLP p.1).deps p.2 k)))) =
        fun k : Fin 4 => f2ToBool (joinF2 (joinF2 x (sndF2 r)) (unpackF2Block (fstF2 r) p.1)
          ((coordLP p.1).deps p.2 k)) := by
      funext k; rw [hwire]
    change (coordLP p.1).localFn p.2
        (fun k => f2ToBool (joinF2 x r (wireEmb p.1 ((coordLP p.1).deps p.2 k)))) = _
    rw [harg]
    exact hloc
  refine ⟨ρ, R, G, (perfectRandEnc_stretch_preserved m N ρ).1, hG_eval, ?_⟩
  intro y hAvoid x hx
  have hAvoidR : ∀ x' r', R.enc x' r' ≠ fun o => boolToF2 (y o) := by
    intro x' r' hEq
    apply hAvoid (fun a => f2ToBool (joinF2 x' r' a))
    rw [hG_eval, hEq]
    funext o; exact f2ToBool_boolToF2 (y o)
  have hAvF := perfectRandEnc_avoid_sound R (fun o => boolToF2 (y o)) hAvoidR (fun a => boolToF2 (x a))
  apply hAvF
  funext i
  have hi := congrFun hx i
  have hback : (fun a => f2ToBool (boolToF2 (x a))) = x := by funext a; exact f2ToBool_boolToF2 _
  rw [hback, hi, boolToF2_f2ToBool]

/-- **Kikuchi `LocalSpectralAvoidCert` Wiring onto the `NC⁰_4` Formula Encoding:**
ANY `LocalSpectralAvoidCert G y` on the compiled `NC⁰_4` `LocalPrinter` decodes directly to an
explicit string avoiding the `DeMorganFormula` tuple `φ`! -/
theorem localSpectralAvoidCert_formulaTuple_avoids {m N ρ : ℕ}
    (φ : Fin N → DeMorganFormula m)
    (R : PerfectRandEnc
      (fun (x : Fin m → ZMod 2) (i : Fin N) => boolToF2 ((φ i).eval (fun a => f2ToBool (x a)))) ρ)
    (G : LocalPrinter (m + ρ) (ρ + N) 4)
    (hAgree : ∀ x r, G.eval (fun a => f2ToBool (joinF2 x r a)) = fun out => f2ToBool (R.enc x r out))
    {y : Fin (ρ + N) → Bool} (cert : LocalSpectralAvoidCert G y) :
    ∀ x : Fin m → Bool, (fun i => (φ i).eval x) ≠ fun i => f2ToBool (R.dec (fun o => boolToF2 (y o)) i) := by
  have hAv := localSpectralAvoidCert_sound cert
  intro x hx
  have hAvoidR : ∀ x' r', R.enc x' r' ≠ fun o => boolToF2 (y o) := by
    intro x' r' hEq
    apply hAv (fun a => f2ToBool (joinF2 x' r' a))
    rw [hAgree, hEq]
    funext o; exact f2ToBool_boolToF2 (y o)
  have hAvF := perfectRandEnc_avoid_sound R (fun o => boolToF2 (y o)) hAvoidR (fun a => boolToF2 (x a))
  apply hAvF
  funext i
  have hback : (fun a => f2ToBool (boolToF2 (x a))) = x := by funext a; exact f2ToBool_boolToF2 _
  rw [hback, congrFun hx i, boolToF2_f2ToBool]


/-! ## Section 3 — Degree-2 Tseitin Local-Tableau Compilation & Honest Degree-2 vs. Degree-3 Boundary -/

/-! ### 3A. Exact Degree-2 (`QuadPrinter`) Tseitin Residual & Augmented Printers for ANY `BoolCircuit` -/

/-- A single degree-`≤ 2` polynomial row over `Fin n → ZMod 2` (one output pin of a `QuadPrinter`). -/
structure QuadRow (n : ℕ) where
  constBit : ZMod 2
  lin : Fin n → ZMod 2
  quad : Fin n → Fin n → ZMod 2

def QuadRow.eval {n : ℕ} (r : QuadRow n) (z : Fin n → ZMod 2) : ZMod 2 :=
  r.constBit + (∑ a : Fin n, r.lin a * z a) +
    ∑ p ∈ upperPairs n, r.quad p.1 p.2 * z p.1 * z p.2

def QuadRow.const {n : ℕ} (c : ZMod 2) : QuadRow n :=
  ⟨c, fun _ => 0, fun _ _ => 0⟩

def QuadRow.var {n : ℕ} (u : Fin n) : QuadRow n :=
  ⟨0, fun a => if a = u then 1 else 0, fun _ _ => 0⟩

/-- Exact degree-`≤ 2` row computing `z u * z v` (handling `u = v`, `u < v`, and `v < u`!). -/
def QuadRow.prod {n : ℕ} (u v : Fin n) : QuadRow n :=
  if u = v then QuadRow.var u
  else if u < v then ⟨0, fun _ => 0, fun a b => if a = u ∧ b = v then 1 else 0⟩
  else ⟨0, fun _ => 0, fun a b => if a = v ∧ b = u then 1 else 0⟩

def QuadRow.add {n : ℕ} (r₁ r₂ : QuadRow n) : QuadRow n :=
  ⟨r₁.constBit + r₂.constBit, fun a => r₁.lin a + r₂.lin a, fun a b => r₁.quad a b + r₂.quad a b⟩

/-- Lift a `QuadRow n` to `QuadRow (n + 1)` via `Fin.castSucc`. -/
def QuadRow.lift {n : ℕ} (r : QuadRow n) : QuadRow (n + 1) where
  constBit := r.constBit
  lin a := if h : a.val < n then r.lin ⟨a.val, h⟩ else 0
  quad a b :=
    if ha : a.val < n then
      if hb : b.val < n then r.quad ⟨a.val, ha⟩ ⟨b.val, hb⟩ else 0
    else 0

@[simp] theorem QuadRow.eval_const {n : ℕ} (c : ZMod 2) (z : Fin n → ZMod 2) :
    (QuadRow.const c).eval z = c := by
  simp [QuadRow.eval, QuadRow.const]

@[simp] theorem QuadRow.eval_var {n : ℕ} (u : Fin n) (z : Fin n → ZMod 2) :
    (QuadRow.var u).eval z = z u := by
  simp [QuadRow.eval, QuadRow.var]

@[simp] theorem QuadRow.eval_add {n : ℕ} (r₁ r₂ : QuadRow n) (z : Fin n → ZMod 2) :
    (r₁.add r₂).eval z = r₁.eval z + r₂.eval z := by
  unfold QuadRow.eval QuadRow.add
  simp only [add_mul, Finset.sum_add_distrib]
  ring

theorem QuadRow.eval_prod {n : ℕ} (u v : Fin n) (z : Fin n → ZMod 2) :
    (QuadRow.prod u v).eval z = z u * z v := by
  unfold QuadRow.prod
  split_ifs with h1 h2
  · subst h1; simp [f2_mul_self]
  · unfold QuadRow.eval
    simp only [zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    rw [Finset.sum_eq_single (u, v)]
    · simp
    · intro p _ hne
      have hnot : ¬ (p.1 = u ∧ p.2 = v) := fun h => hne (Prod.ext h.1 h.2)
      simp [hnot]
    · intro hnot; exact (hnot ((mem_upperPairs _).mpr h2)).elim
  · have hlt : v < u := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm h1)
    unfold QuadRow.eval
    simp only [zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    rw [Finset.sum_eq_single (v, u)]
    · simp [mul_comm]
    · intro p _ hne
      have hnot : ¬ (p.1 = v ∧ p.2 = u) := fun h => hne (Prod.ext h.1 h.2)
      simp [hnot]
    · intro hnot; exact (hnot ((mem_upperPairs _).mpr hlt)).elim

theorem QuadRow.eval_lift {n : ℕ} (r : QuadRow n) (z : Fin (n + 1) → ZMod 2) :
    r.lift.eval z = r.eval (z ∘ Fin.castSucc) := by
  unfold QuadRow.eval QuadRow.lift
  dsimp only
  congr 1
  · congr 1
    rw [Fin.sum_univ_castSucc]
    have hlast : ¬ ((Fin.last n).val < n) := by simp
    simp only [hlast, ↓reduceDIte, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun a _ => by simp [a.isLt]
  · let emb : Fin n × Fin n → Fin (n + 1) × Fin (n + 1) :=
      fun p => (p.1.castSucc, p.2.castSucc)
    have hsub : (upperPairs n).image emb ⊆ upperPairs (n + 1) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
      exact (mem_upperPairs _).mpr ((mem_upperPairs q).mp hq)
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun q _ => by simp [emb, q.1.isLt, q.2.isLt]
      · intro q₁ _ q₂ _ hEq
        exact Prod.ext (Fin.castSucc_injective n (congrArg Prod.fst hEq))
          (Fin.castSucc_injective n (congrArg Prod.snd hEq))
    · intro p hp hnot
      have hlt : p.1 < p.2 := (mem_upperPairs p).mp hp
      split_ifs with ha hb
      · exfalso
        apply hnot
        refine Finset.mem_image.mpr ⟨(⟨p.1.val, ha⟩, ⟨p.2.val, hb⟩), ?_, ?_⟩
        · exact (mem_upperPairs _).mpr hlt
        · exact Prod.ext (Fin.ext rfl) (Fin.ext rfl)
      · simp
      · simp

/-- Single-gate degree-`≤ 2` Tseitin residual row `z_out + gate(z_in)` for any `Cslib` De Morgan line. -/
def lineTseitinRow {m g : ℕ} (line : Line Boolean.signature m g) : QuadRow (m + (g + 1)) :=
  let outV : Fin (m + (g + 1)) := ⟨m + g, by omega⟩
  let liftW (w : Wire m g) : Fin (m + (g + 1)) := (wireToVar w).castSucc
  match line with
  | ⟨.const b, _⟩ => (QuadRow.var outV).add (QuadRow.const (boolToF2 b))
  | ⟨.not, ws⟩ => ((QuadRow.var outV).add (QuadRow.var (liftW (ws 0)))).add (QuadRow.const 1)
  | ⟨.and, ws⟩ => (QuadRow.var outV).add (QuadRow.prod (liftW (ws 0)) (liftW (ws 1)))
  | ⟨.or, ws⟩ =>
    (((QuadRow.var outV).add (QuadRow.var (liftW (ws 0)))).add (QuadRow.var (liftW (ws 1)))).add
      (QuadRow.prod (liftW (ws 0)) (liftW (ws 1)))

theorem eval_lineTseitinRow_eq_zero_iff {m g : ℕ} (line : Line Boolean.signature m g)
    (z : Fin (m + (g + 1)) → ZMod 2) :
    (lineTseitinRow line).eval z = 0 ↔
      z ⟨m + g, by omega⟩ =
        boolToF2 (Boolean.interpretation line.op
          (fun i => f2ToBool (z (wireToVar (line.wires i)).castSucc))) := by
  rcases line with ⟨op, ws⟩
  cases op with
  | const b =>
    simp [lineTseitinRow, Boolean.interpretation, f2_add_eq_zero_iff]
  | not =>
    simp only [lineTseitinRow, QuadRow.eval_add, QuadRow.eval_var, QuadRow.eval_const,
      Boolean.interpretation, boolToF2_not, boolToF2_f2ToBool]
    rw [add_assoc, f2_add_eq_zero_iff]
  | and =>
    simp only [lineTseitinRow, QuadRow.eval_add, QuadRow.eval_var, QuadRow.eval_prod,
      Boolean.interpretation, boolToF2_and, boolToF2_f2ToBool, f2_add_eq_zero_iff]
  | or =>
    simp only [lineTseitinRow, QuadRow.eval_add, QuadRow.eval_var, QuadRow.eval_prod,
      Boolean.interpretation, boolToF2_or, boolToF2_f2ToBool]
    have hrew :
        z ⟨m + g, by omega⟩ + z (wireToVar (ws 0)).castSucc + z (wireToVar (ws 1)).castSucc +
            z (wireToVar (ws 0)).castSucc * z (wireToVar (ws 1)).castSucc =
          z ⟨m + g, by omega⟩ +
            (z (wireToVar (ws 0)).castSucc + z (wireToVar (ws 1)).castSucc +
              z (wireToVar (ws 0)).castSucc * z (wireToVar (ws 1)).castSucc) := by ring
    rw [hrew, f2_add_eq_zero_iff]

/-- Stack `N` `QuadRow m` pins into a `QuadPrinter m N`. -/
def quadPrinterOfRows {m N : ℕ} (rows : Fin N → QuadRow m) : QuadPrinter m N where
  constBit i := (rows i).constBit
  lin i := (rows i).lin
  quad i := (rows i).quad

theorem eval_quadPrinterOfRows {m N : ℕ} (rows : Fin N → QuadRow m)
    (x : Fin m → ZMod 2) (i : Fin N) :
    (quadPrinterOfRows rows).eval x i = (rows i).eval x := rfl

/-- All gate-residual `QuadRow`s of a `Cslib` De Morgan `Program Boolean.signature m g`. -/
def programTseitinRows {m : ℕ} :
    ∀ {g : ℕ}, Program Boolean.signature m g → Fin g → QuadRow (m + g)
  | 0, .empty => Fin.elim0
  | _ + 1, .gate p line =>
    Fin.snoc (fun j => (programTseitinRows p j).lift) (lineTseitinRow line)

theorem programTseitinRows_zero_iff {m : ℕ} :
    ∀ {g : ℕ} (P : Program Boolean.signature m g) (z : Fin (m + g) → ZMod 2),
      (∀ j : Fin g, (programTseitinRows P j).eval z = 0) ↔
        ∀ w : Wire m g,
          z (wireToVar w) =
            boolToF2 (P.trace Boolean.interpretation (fun i => f2ToBool (z ⟨i.val, by omega⟩)) w)
  | 0, .empty, z => by
    constructor
    · intro _ w
      cases w with
      | input i => simp [wireToVar, Program.trace_input, boolToF2_f2ToBool]
      | gate j => exact j.elim0
    · intro _ j; exact j.elim0
  | g + 1, .gate p line, z => by
    have ih := programTseitinRows_zero_iff p (z ∘ Fin.castSucc)
    have hsplit : (∀ j : Fin (g + 1), (programTseitinRows (p.gate line) j).eval z = 0) ↔
        (∀ j : Fin g, (programTseitinRows p j).eval (z ∘ Fin.castSucc) = 0) ∧
        (lineTseitinRow line).eval z = 0 := by
      constructor
      · intro h
        refine ⟨fun j => ?_, ?_⟩
        · have hj := h j.castSucc
          simpa [programTseitinRows, QuadRow.eval_lift] using hj
        · have hl := h (Fin.last g)
          simpa [programTseitinRows] using hl
      · rintro ⟨hp, hl⟩ j
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · simpa [programTseitinRows] using hl
        · simpa [programTseitinRows, QuadRow.eval_lift] using hp j'
    rw [hsplit, ih, eval_lineTseitinRow_eq_zero_iff]
    constructor
    · rintro ⟨hp, hl⟩ w
      induction w using Wire.lastCases with
      | castSucc w' =>
        have hw' : wireToVar w'.castSucc = (wireToVar w').castSucc := by cases w' <;> rfl
        rw [hw', Program.trace_gate_castSucc]
        exact hp w'
      | last =>
        have hlast : (p.gate line).trace Boolean.interpretation
            (fun i => f2ToBool (z ⟨i.val, by omega⟩)) (.gate (Fin.last g)) =
            Boolean.interpretation line.op (fun i =>
              p.trace Boolean.interpretation (fun j => f2ToBool (z ⟨j.val, by omega⟩)) (line.wires i)) := by
          simp [Program.trace, Program.eval_gate_last, Line.eval, Function.comp_def]
        rw [hlast]
        change z ⟨m + g, by omega⟩ = _
        rw [hl]
        congr 2
        funext i
        have hi := congrArg f2ToBool (hp (line.wires i))
        simpa [f2ToBool_boolToF2] using hi
    · intro hall
      have hp : ∀ w' : Wire m g,
          (z ∘ Fin.castSucc) (wireToVar w') =
            boolToF2 (p.trace Boolean.interpretation
              (fun i : Fin m => f2ToBool ((z ∘ Fin.castSucc)
                ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m g)⟩)) w') := by
        intro w'
        have h1 := hall w'.castSucc
        have hw' : wireToVar w'.castSucc = (wireToVar w').castSucc := by cases w' <;> rfl
        rw [hw', Program.trace_gate_castSucc] at h1
        exact h1
      refine ⟨hp, ?_⟩
      have hlast := hall (.gate (Fin.last g))
      have htr : (p.gate line).trace Boolean.interpretation
          (fun i => f2ToBool (z ⟨i.val, by omega⟩)) (.gate (Fin.last g)) =
          Boolean.interpretation line.op (fun i =>
            p.trace Boolean.interpretation (fun j => f2ToBool (z ⟨j.val, by omega⟩)) (line.wires i)) := by
        simp [Program.trace, Program.eval_gate_last, Line.eval, Function.comp_def]
      rw [htr] at hlast
      change z ⟨m + g, by omega⟩ = _ at hlast
      rw [hlast]
      congr 2
      funext i
      have hi := congrArg f2ToBool (hp (line.wires i))
      simpa [f2ToBool_boolToF2] using hi.symm

/-- **Degree-2 (`QuadPrinter`) Tseitin Residual System (`tseitinResidualQuadPrinter C`):**
For ANY `Cslib` `BoolCircuit m N`, prints the `C.size` degree-`≤ 2` gate consistency residuals. -/
def tseitinResidualQuadPrinter {m N : ℕ} (C : BoolCircuit m N) :
    QuadPrinter (m + C.size) C.size :=
  quadPrinterOfRows (programTseitinRows C.program)

/-- Exact zero-residual characterization: `r(z) = 0 ↔ z` is the exact wire trace of `C`! -/
theorem tseitinResidualQuadPrinter_zero_iff {m N : ℕ} (C : BoolCircuit m N)
    (z : Fin (m + C.size) → ZMod 2) :
    (tseitinResidualQuadPrinter C).eval z = 0 ↔
      ∀ w : Wire m C.size,
        z (wireToVar w) =
          boolToF2 (C.program.trace Boolean.interpretation (fun i => f2ToBool (z ⟨i.val, by omega⟩)) w) := by
  have h0 : (tseitinResidualQuadPrinter C).eval z = 0 ↔
      ∀ j : Fin C.size, (programTseitinRows C.program j).eval z = 0 := by
    constructor
    · intro h j; exact congrFun h j
    · intro h; funext j; exact h j
  rw [h0, programTseitinRows_zero_iff]

/-- **Stretch-Preserving Degree-2 Tseitin Augmented Printer (`tseitinAugmentedQuadPrinter C`):**
Outputs `(residuals(z), outputWires(z)) : Fin (C.size + N) → ZMod 2` with exact additive stretch
`(C.size + N) - (m + C.size) = N - m`. -/
def tseitinAugmentedQuadPrinter {m N : ℕ} (C : BoolCircuit m N) :
    QuadPrinter (m + C.size) (C.size + N) :=
  quadPrinterOfRows fun idx =>
    if h : idx.val < C.size then
      programTseitinRows C.program ⟨idx.val, h⟩
    else
      QuadRow.var (wireToVar (C.outputs ⟨idx.val - C.size, by omega⟩))

/-- Zero-pad target `y : Fin N → ZMod 2` into `(0^s, y) : Fin (s + N) → ZMod 2`. -/
def zeroPadTarget {s N : ℕ} (y : Fin N → ZMod 2) : Fin (s + N) → ZMod 2 :=
  fun idx => if h : idx.val < s then 0 else y ⟨idx.val - s, by omega⟩

theorem tseitinAugmented_stretch_preserved {m N : ℕ} (C : BoolCircuit m N) :
    (C.size + N) - (m + C.size) = N - m ∧ (m < N ↔ m + C.size < C.size + N) := by
  omega

/-- **Exact Zero-Padded Tseitin Avoidance Equivalence (`tseitinAugmented_zeroPad_avoid_iff`):**
`(0^{C.size}, y)` avoids `tseitinAugmentedQuadPrinter C` IF AND ONLY IF `f2ToBool ∘ y` avoids `C`! -/
theorem tseitinAugmented_zeroPad_avoid_iff {m N : ℕ} (C : BoolCircuit m N)
    (y : Fin N → ZMod 2) :
    (tseitinAugmentedQuadPrinter C).Avoids (zeroPadTarget (s := C.size) y) ↔
      AvoidsRange C (fun o => f2ToBool (y o)) := by
  have hhit : (∃ z : Fin (m + C.size) → ZMod 2,
        (tseitinAugmentedQuadPrinter C).eval z = zeroPadTarget (s := C.size) y) ↔
      ∃ x : Fin m → Bool, evalBool C x = fun o => f2ToBool (y o) := by
    constructor
    · rintro ⟨z, hz⟩
      have hres : ∀ j : Fin C.size, (programTseitinRows C.program j).eval z = 0 := by
        intro j
        have hj := congrFun hz ⟨j.val, by omega⟩
        simpa [tseitinAugmentedQuadPrinter, eval_quadPrinterOfRows, zeroPadTarget, j.isLt] using hj
      have htr := (programTseitinRows_zero_iff C.program z).mp hres
      refine ⟨fun i => f2ToBool (z ⟨i.val, by omega⟩), funext fun o => ?_⟩
      have ho := congrFun hz ⟨C.size + o.val, by omega⟩
      have hnot : ¬ (C.size + o.val < C.size) := by omega
      simp only [tseitinAugmentedQuadPrinter, eval_quadPrinterOfRows, hnot, ↓reduceDIte,
        Nat.add_sub_cancel_left, QuadRow.eval_var, zeroPadTarget] at ho
      have hw := htr (C.outputs o)
      rw [ho] at hw
      have := congrArg f2ToBool hw
      simpa [evalBool, Circuit.eval, f2ToBool_boolToF2] using this.symm
    · rintro ⟨x, hx⟩
      let z : Fin (m + C.size) → ZMod 2 := fun idx =>
        if h : idx.val < m then
          boolToF2 (C.program.trace Boolean.interpretation x (.input ⟨idx.val, h⟩))
        else
          boolToF2 (C.program.trace Boolean.interpretation x (.gate ⟨idx.val - m, by omega⟩))
      have hz_wire : ∀ w : Wire m C.size,
          z (wireToVar w) = boolToF2 (C.program.trace Boolean.interpretation x w) := by
        intro w
        cases w with
        | input i => simp [z, wireToVar, i.isLt]
        | gate j =>
          have hnot : ¬ (m + j.val < m) := by omega
          simp [z, wireToVar, hnot]
      have hz_inp : (fun i : Fin m => f2ToBool (z ⟨i.val, by omega⟩)) = x := by
        funext i
        have h := hz_wire (.input i)
        simp only [wireToVar, Program.trace_input] at h
        rw [h, f2ToBool_boolToF2]
      have hres := (programTseitinRows_zero_iff C.program z).mpr (fun w => by
        rw [hz_inp]; exact hz_wire w)
      refine ⟨z, funext fun idx => ?_⟩
      unfold tseitinAugmentedQuadPrinter zeroPadTarget
      rw [eval_quadPrinterOfRows]
      split_ifs with h
      · exact hres ⟨idx.val, h⟩
      · rw [QuadRow.eval_var, hz_wire]
        have ho := congrFun hx ⟨idx.val - C.size, by omega⟩
        change C.program.trace Boolean.interpretation x (C.outputs ⟨idx.val - C.size, by omega⟩) =
          f2ToBool (y ⟨idx.val - C.size, by omega⟩) at ho
        rw [ho, boolToF2_f2ToBool]
  constructor
  · intro hAv x hx
    obtain ⟨z, hz⟩ := hhit.mpr ⟨x, hx⟩
    exact hAv z hz
  · intro hAv z hz
    obtain ⟨x, hx⟩ := hhit.mp ⟨z, hz⟩
    exact hAv x hx

/-! ### 3B. Honest Degree-2 vs. Degree-3 Boundary on `PerfectRandEnc` (`AND₃`) -/

/-- Canonical 3-input `AND₃(x₀, x₁, x₂) = x₀ * x₁ * x₂` over `ZMod 2`. -/
def and3Fn (x : Fin 3 → ZMod 2) : ZMod 2 := x 0 * x 1 * x 2

theorem boolPolyOfFn_and3Fn :
    boolPolyOfFn and3Fn = BoolPoly.monomial ({0, 1, 2} : Finset (Fin 3)) := by
  apply BoolPoly.ext_eval
  intro x
  rw [eval_boolPolyOfFn, BoolPoly.eval_monomial]
  have h3 : ({0, 1, 2} : Finset (Fin 3)) = Finset.univ := by decide
  rw [h3, Fin.prod_univ_three]
  rfl

theorem deg_and3Fn : (boolPolyOfFn and3Fn).deg = 3 := by
  rw [boolPolyOfFn_and3Fn, BoolPoly.deg_monomial]
  decide

/-- An encoding `enc : (Fin m → ZMod 2) → (Fin ρ → ZMod 2) → (Fin N' → ZMod 2)` is **affine in
its randomness `r`** if for every `x`, `r ↦ enc x r + enc x 0` is `𝔽₂`-linear in `r`. -/
def IsAffineInRand {m ρ N' : ℕ}
    (enc : (Fin m → ZMod 2) → (Fin ρ → ZMod 2) → (Fin N' → ZMod 2)) : Prop :=
  ∀ x : Fin m → ZMod 2, ∀ r₁ r₂ : Fin ρ → ZMod 2,
    enc x (r₁ + r₂) + enc x 0 = (enc x r₁ + enc x 0) + (enc x r₂ + enc x 0)

/-- Any `QuadPrinter (m + ρ) N'` with zero random-random quadratic crosstalk (`r_a * r_b`) is
automatically `IsAffineInRand`! (And in particular EVERY `QuadPrinter` at `ρ ≤ 1` is `IsAffineInRand`!) -/
theorem quadPrinter_isAffineInRand_of_no_rr {m ρ N' : ℕ} (G : QuadPrinter (m + ρ) N')
    (hNoRR : ∀ (i : Fin N') (a b : Fin (m + ρ)), m ≤ a.val → m ≤ b.val → a < b → G.quad i a b = 0) :
    IsAffineInRand (fun x r => G.eval (joinF2 x r)) := by
  intro x r₁ r₂
  funext i
  simp only [Pi.add_apply]
  unfold QuadPrinter.eval
  have hlin :
      (∑ a : Fin (m + ρ), G.lin i a * joinF2 x (r₁ + r₂) a) +
      (∑ a : Fin (m + ρ), G.lin i a * joinF2 x 0 a) =
      (∑ a : Fin (m + ρ), G.lin i a * joinF2 x r₁ a) +
      (∑ a : Fin (m + ρ), G.lin i a * joinF2 x r₂ a) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold joinF2
    split_ifs with h
    · rfl
    · simp only [Pi.add_apply, Pi.zero_apply]; ring
  have hquad :
      (∑ p ∈ upperPairs (m + ρ), G.quad i p.1 p.2 * joinF2 x (r₁ + r₂) p.1 * joinF2 x (r₁ + r₂) p.2) +
      (∑ p ∈ upperPairs (m + ρ), G.quad i p.1 p.2 * joinF2 x 0 p.1 * joinF2 x 0 p.2) =
      (∑ p ∈ upperPairs (m + ρ), G.quad i p.1 p.2 * joinF2 x r₁ p.1 * joinF2 x r₁ p.2) +
      (∑ p ∈ upperPairs (m + ρ), G.quad i p.1 p.2 * joinF2 x r₂ p.1 * joinF2 x r₂ p.2) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hlt : p.1 < p.2 := (mem_upperPairs p).mp hp
    by_cases h1 : p.1.val < m <;> by_cases h2 : p.2.val < m
    · simp only [joinF2, h1, h2, ↓reduceDIte]
    · simp only [joinF2, h1, h2, ↓reduceDIte, Pi.add_apply, Pi.zero_apply]; ring
    · simp only [joinF2, h1, h2, ↓reduceDIte, Pi.add_apply, Pi.zero_apply]; ring
    · rw [hNoRR i p.1 p.2 (not_lt.mp h1) (not_lt.mp h2) hlt]; simp
  calc (G.constBit i + ∑ a : Fin (m + ρ), G.lin i a * joinF2 x (r₁ + r₂) a +
          ∑ p ∈ upperPairs (m + ρ), G.quad i p.1 p.2 * joinF2 x (r₁ + r₂) p.1 * joinF2 x (r₁ + r₂) p.2) +
        (G.constBit i + ∑ a : Fin (m + ρ), G.lin i a * joinF2 x 0 a +
          ∑ p ∈ upperPairs (m + ρ), G.quad i p.1 p.2 * joinF2 x 0 p.1 * joinF2 x 0 p.2)
      = ((∑ a : Fin (m + ρ), G.lin i a * joinF2 x (r₁ + r₂) a) +
          (∑ a : Fin (m + ρ), G.lin i a * joinF2 x 0 a)) +
        ((∑ p ∈ upperPairs (m + ρ), G.quad i p.1 p.2 * joinF2 x (r₁ + r₂) p.1 * joinF2 x (r₁ + r₂) p.2) +
          (∑ p ∈ upperPairs (m + ρ), G.quad i p.1 p.2 * joinF2 x 0 p.1 * joinF2 x 0 p.2)) := by
        ring_nf; simp [show (2 : ZMod 2) = 0 by decide]
    _ = ((∑ a : Fin (m + ρ), G.lin i a * joinF2 x r₁ a) +
          (∑ a : Fin (m + ρ), G.lin i a * joinF2 x r₂ a)) +
        ((∑ p ∈ upperPairs (m + ρ), G.quad i p.1 p.2 * joinF2 x r₁ p.1 * joinF2 x r₁ p.2) +
          (∑ p ∈ upperPairs (m + ρ), G.quad i p.1 p.2 * joinF2 x r₂ p.1 * joinF2 x r₂ p.2)) := by
        rw [hlin, hquad]
    _ = (G.constBit i + ∑ a : Fin (m + ρ), G.lin i a * joinF2 x r₁ a +
          ∑ p ∈ upperPairs (m + ρ), G.quad i p.1 p.2 * joinF2 x r₁ p.1 * joinF2 x r₁ p.2 +
        (G.constBit i + ∑ a : Fin (m + ρ), G.lin i a * joinF2 x 0 a +
          ∑ p ∈ upperPairs (m + ρ), G.quad i p.1 p.2 * joinF2 x 0 p.1 * joinF2 x 0 p.2)) +
        (G.constBit i + ∑ a : Fin (m + ρ), G.lin i a * joinF2 x r₂ a +
          ∑ p ∈ upperPairs (m + ρ), G.quad i p.1 p.2 * joinF2 x r₂ p.1 * joinF2 x r₂ p.2 +
        (G.constBit i + ∑ a : Fin (m + ρ), G.lin i a * joinF2 x 0 a +
          ∑ p ∈ upperPairs (m + ρ), G.quad i p.1 p.2 * joinF2 x 0 p.1 * joinF2 x 0 p.2)) := by
        ring_nf
        simp [show (2 : ZMod 2) = 0 by decide, show (4 : ZMod 2) = 0 by decide]

/-- **Exact Degree Collapse for ALL `r`-Affine `PerfectRandEnc`s (`perfectRandEnc_affineInRand_deg_le`):**
For ANY `ρ : ℕ` and ANY non-constant 1-bit function `f`, if `R : PerfectRandEnc f ρ` is affine in
its randomness `r`, then `R.dec` MUST be an affine function of `z`, and therefore
`(boolPolyOfFn (fun x => f x 0)).deg ≤ max_i (boolPolyOfFn (fun x => R.enc x 0 i)).deg`! -/
theorem perfectRandEnc_affineInRand_deg_le {m ρ d : ℕ}
    {f : (Fin m → ZMod 2) → (Fin 1 → ZMod 2)} (R : PerfectRandEnc f ρ)
    (hx0 : ∃ x₀, f x₀ 0 = 0) (hx1 : ∃ x₁, f x₁ 0 = 1)
    (hAff : IsAffineInRand R.enc)
    (hDeg : ∀ i : Fin (ρ + 1), (boolPolyOfFn (fun x => R.enc x 0 i)).deg ≤ d) :
    (boolPolyOfFn (fun x => f x 0)).deg ≤ d := by
  classical
  obtain ⟨hc0, _, hbij⟩ := perfectRandEnc_balanced_and_bijective R hx0 hx1
  rcases hx0 with ⟨x₀, hx₀⟩
  let c₀ : Fin (ρ + 1) → ZMod 2 := R.enc x₀ 0
  let L : (Fin ρ → ZMod 2) →ₗ[ZMod 2] (Fin (ρ + 1) → ZMod 2) :=
    { toFun := fun r => R.enc x₀ r + c₀
      map_add' := fun r₁ r₂ => hAff x₀ r₁ r₂
      map_smul' := fun a r => by
        rcases f2_eq_zero_or_one a with rfl | rfl
        · funext i; simp [c₀, f2_add_self]
        · simp }
  -- Since `L` maps `𝔽₂^ρ → 𝔽₂^{ρ+1}`, its image has dimension `≤ ρ < ρ + 1`, so there is a nonzero
  -- vector `v : Fin (ρ + 1) → ZMod 2` orthogonal to the entire range of `L`!
  let M : (Fin (ρ + 1) → ZMod 2) →ₗ[ZMod 2] (Fin ρ → ZMod 2) :=
    { toFun := fun v j => ∑ i : Fin (ρ + 1), v i * L (Pi.single j 1) i
      map_add' := fun v₁ v₂ => by
        funext j; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a v => by
        funext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum] }
  have hker_nontriv : LinearMap.ker M ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective M := LinearMap.ker_eq_bot.mp hbot
    have hle := Fintype.card_le_of_injective M hinj
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card] at hle
    have hlt : 2 ^ ρ < 2 ^ (ρ + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_nontriv
  have hv_orth : ∀ r : Fin ρ → ZMod 2, (∑ i : Fin (ρ + 1), v i * L r i) = 0 := by
    intro r
    have hr : r = ∑ j : Fin ρ, r j • Pi.single j (1 : ZMod 2) := by
      funext k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hr, map_sum]
    simp_rw [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj : (∑ i : Fin (ρ + 1), v i * L (Pi.single j 1) i) = 0 := congrFun hv_mem j
    have hpull : (∑ i : Fin (ρ + 1), v i * (r j * L (Pi.single j 1) i)) =
        r j * ∑ i : Fin (ρ + 1), v i * L (Pi.single j 1) i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hpull, hj, mul_zero]
  let a₀ : ZMod 2 := ∑ i : Fin (ρ + 1), v i * c₀ i
  -- Every `z` with `R.dec z 0 = 0` satisfies `∑ i, v i * z i = a₀`.
  have hsub : (Finset.univ.filter fun z : Fin (ρ + 1) → ZMod 2 => R.dec z 0 = 0) ⊆
      (Finset.univ.filter fun z : Fin (ρ + 1) → ZMod 2 => (∑ i : Fin (ρ + 1), v i * z i) = a₀) := by
    intro z hz
    have hmem : z ∈ Finset.univ.image (R.enc x₀) := by
      rw [(hbij x₀).2, hx₀]; exact hz
    rcases Finset.mem_image.mp hmem with ⟨r, _, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have horth := hv_orth r
    have hexp : (∑ i : Fin (ρ + 1), v i * L r i) = (∑ i : Fin (ρ + 1), v i * R.enc x₀ r i) + a₀ := by
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, mul_add, Finset.sum_add_distrib, a₀]
    rw [hexp] at horth
    exact (f2_add_eq_zero_iff _ _).mp horth
  -- Since `v ≠ 0`, `{z | ∑ v_i z_i = a₀}` has cardinality `2 ^ ρ` (bijecting via flipping a pivot `i₀`).
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (ρ + 1), v i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hv_ne (funext hall)
  have hi₀1 : v i₀ = 1 := (f2_ne_zero_iff _).mp hi₀
  let H₀ := Finset.univ.filter fun z : Fin (ρ + 1) → ZMod 2 => (∑ i : Fin (ρ + 1), v i * z i) = a₀
  let H₁ := Finset.univ.filter fun z : Fin (ρ + 1) → ZMod 2 => (∑ i : Fin (ρ + 1), v i * z i) ≠ a₀
  have hH_eq : H₀.card = H₁.card := by
    let flip0 : (Fin (ρ + 1) → ZMod 2) → (Fin (ρ + 1) → ZMod 2) :=
      fun z => Function.update z i₀ (z i₀ + 1)
    have hinv : Function.Involutive flip0 := fun z => by
      funext i; by_cases h : i = i₀
      · subst h; simp [flip0, add_assoc, f2_add_self]
      · simp [flip0, h]
    refine Finset.card_bijective flip0 hinv.bijective fun z => ?_
    have hsum_flip : (∑ i : Fin (ρ + 1), v i * flip0 z i) = (∑ i : Fin (ρ + 1), v i * z i) + 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hrest : ∑ i ∈ Finset.univ.erase i₀, v i * flip0 z i =
          ∑ i ∈ Finset.univ.erase i₀, v i * z i :=
        Finset.sum_congr rfl fun i hi => by simp [flip0, Finset.ne_of_mem_erase hi]
      rw [hrest]; simp only [flip0, Function.update_self, hi₀1, one_mul]; ring
    simp only [H₀, H₁, Finset.mem_filter, Finset.mem_univ, true_and, hsum_flip]
    rcases f2_eq_zero_or_one (∑ i : Fin (ρ + 1), v i * z i) with h | h <;>
      rcases f2_eq_zero_or_one a₀ with ha | ha <;> simp [h, ha]
  have hH_sum : H₀.card + H₁.card = 2 ^ (ρ + 1) := by
    simpa [H₀, H₁, Fintype.card_fun, Fintype.card_fin, ZMod.card] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun z : Fin (ρ + 1) → ZMod 2 => (∑ i : Fin (ρ + 1), v i * z i) = a₀)
  have hH0_card : H₀.card = 2 ^ ρ := by
    have hpow : 2 ^ (ρ + 1) = 2 ^ ρ + 2 ^ ρ := by rw [pow_succ]; ring
    omega
  have hEqSet : (Finset.univ.filter fun z : Fin (ρ + 1) → ZMod 2 => R.dec z 0 = 0) = H₀ :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hc0, hH0_card])
  -- Hence `R.dec z 0 = a₀ + ∑ i, v i * z i` for ALL `z`!
  have hdec_aff : ∀ z : Fin (ρ + 1) → ZMod 2, R.dec z 0 = a₀ + ∑ i : Fin (ρ + 1), v i * z i := by
    intro z
    have hiff : R.dec z 0 = 0 ↔ (∑ i : Fin (ρ + 1), v i * z i) = a₀ := by
      have hm := Finset.ext_iff.mp hEqSet z
      simpa [H₀] using hm
    rcases f2_eq_zero_or_one (R.dec z 0) with h0 | h1
    · have hsum := hiff.mp h0
      rw [h0, hsum, f2_add_self]
    · have hne : (∑ i : Fin (ρ + 1), v i * z i) ≠ a₀ := fun hs => by
        have := hiff.mpr hs; rw [h1] at this; exact absurd this (by decide)
      rcases f2_eq_zero_or_one a₀ with ha | ha <;>
        rcases f2_eq_zero_or_one (∑ i : Fin (ρ + 1), v i * z i) with hb | hb <;>
        simp_all
  -- Plug in `z = R.enc x 0` to bound `(boolPolyOfFn (fun x => f x 0)).deg ≤ d`!
  let p : BoolPoly m :=
    BoolPoly.const a₀ + ∑ i : Fin (ρ + 1), v i • boolPolyOfFn (fun x => R.enc x 0 i)
  apply boolPolyOfFn_deg_le_of_eq p
  · refine le_trans (BoolPoly.deg_add_le _ _) (max_le (by simp) ?_)
    refine BoolPoly.deg_sum_le _ _ d fun i _ => ?_
    rw [BoolPoly.smul_eq_const_mul]
    exact le_trans (BoolPoly.deg_mul_le _ _) (by simpa using hDeg i)
  · intro x
    have hfx := congrFun (R.correct x 0) 0
    rw [hdec_aff] at hfx
    simp only [p, BoolPoly.eval_add, BoolPoly.eval_const, BoolPoly.eval_sum,
      BoolPoly.smul_eq_const_mul, BoolPoly.eval_mul, eval_boolPolyOfFn]
    exact hfx

/-- **Barrier Corollary 1 (`no_affineInRand_deg2_perfectRandEnc_and3`):**
For EVERY `ρ : ℕ`, NO `r`-affine `QuadPrinter (3 + ρ) (ρ + 1)` (including ALL `QuadPrinter`s with
no `r_a r_b` crosstalk, and ALL `QuadPrinter`s at `ρ ≤ 1`) can be a `PerfectRandEnc` of `AND₃`! -/
theorem no_affineInRand_deg2_perfectRandEnc_and3 {ρ : ℕ}
    (G : QuadPrinter (3 + ρ) (ρ + 1))
    (hNoRR : ∀ (i : Fin (ρ + 1)) (a b : Fin (3 + ρ)), 3 ≤ a.val → 3 ≤ b.val → a < b → G.quad i a b = 0)
    (R : PerfectRandEnc (fun x (_ : Fin 1) => and3Fn x) ρ)
    (hEnc : ∀ x r, R.enc x r = G.eval (joinF2 x r)) : False := by
  have hx0 : ∃ x₀ : Fin 3 → ZMod 2, and3Fn x₀ = 0 := ⟨fun _ => 0, by simp [and3Fn]⟩
  have hx1 : ∃ x₁ : Fin 3 → ZMod 2, and3Fn x₁ = 1 := ⟨fun _ => 1, by simp [and3Fn]⟩
  have hAff : IsAffineInRand R.enc := by
    intro x r₁ r₂
    simp only [hEnc]
    exact quadPrinter_isAffineInRand_of_no_rr G hNoRR x r₁ r₂
  have hDeg : ∀ i : Fin (ρ + 1), (boolPolyOfFn (fun x => R.enc x 0 i)).deg ≤ 2 := by
    intro i
    let p : BoolPoly 3 :=
      BoolPoly.const (G.constBit i) +
      (∑ a : Fin 3, G.lin i ⟨a.val, by omega⟩ • BoolPoly.var a) +
      (∑ q ∈ upperPairs 3, G.quad i ⟨q.1.val, by omega⟩ ⟨q.2.val, by omega⟩ • BoolPoly.monomial {q.1, q.2})
    apply boolPolyOfFn_deg_le_of_eq p
    · refine le_trans (BoolPoly.deg_add_le _ _) (max_le ?_ ?_)
      · refine le_trans (BoolPoly.deg_add_le _ _) (max_le (by simp) ?_)
        refine BoolPoly.deg_sum_le _ _ 2 fun a _ => ?_
        rw [BoolPoly.smul_eq_const_mul]; exact le_trans (BoolPoly.deg_mul_le _ _) (by simp)
      · refine BoolPoly.deg_sum_le _ _ 2 fun q _ => ?_
        rw [BoolPoly.smul_eq_const_mul]
        refine le_trans (BoolPoly.deg_mul_le _ _) ?_
        simp only [BoolPoly.deg_const, zero_add, BoolPoly.deg_monomial]
        exact Finset.card_le_two
    · intro x
      rw [hEnc x 0]
      unfold p QuadPrinter.eval
      simp only [BoolPoly.eval_add, BoolPoly.eval_const, BoolPoly.eval_sum,
        BoolPoly.smul_eq_const_mul, BoolPoly.eval_mul, BoolPoly.eval_var, BoolPoly.eval_monomial]
      congr 1
      · congr 1
        rw [Fin.sum_univ_add]
        have h0 : (∑ a : Fin ρ, G.lin i (Fin.natAdd 3 a) * joinF2 x 0 (Fin.natAdd 3 a)) = 0 :=
          Finset.sum_eq_zero fun a _ => by
            have hnot : ¬ (3 + a.val < 3) := by omega
            simp [joinF2, hnot]
        rw [h0, add_zero]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hcast : Fin.castAdd ρ a = ⟨a.val, by omega⟩ := rfl
        simp [hcast, joinF2, a.isLt]
      · let emb : Fin 3 × Fin 3 → Fin (3 + ρ) × Fin (3 + ρ) :=
          fun q => (⟨q.1.val, by omega⟩, ⟨q.2.val, by omega⟩)
        have hsub : (upperPairs 3).image emb ⊆ upperPairs (3 + ρ) := by
          intro q hq
          rcases Finset.mem_image.mp hq with ⟨r, hr, rfl⟩
          exact (mem_upperPairs _).mpr ((mem_upperPairs r).mp hr)
        symm
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun q hq => ?_
            have hne : q.1 ≠ q.2 := ne_of_lt ((mem_upperPairs q).mp hq)
            simp [emb, joinF2, q.1.isLt, q.2.isLt, Finset.prod_pair hne, mul_assoc]
          · intro q₁ _ q₂ _ hEq
            exact Prod.ext (Fin.ext (congrArg (fun t => t.1.val) hEq))
              (Fin.ext (congrArg (fun t => t.2.val) hEq))
        · intro q hq hnot
          by_cases h1 : q.1.val < 3
          · by_cases h2 : q.2.val < 3
            · exfalso; apply hnot
              refine Finset.mem_image.mpr ⟨(⟨q.1.val, h1⟩, ⟨q.2.val, h2⟩),
                (mem_upperPairs _).mpr ((mem_upperPairs q).mp hq),
                Prod.ext (Fin.ext rfl) (Fin.ext rfl)⟩
            · simp [joinF2, h2]
          · simp [joinF2, h1]
  have hle := perfectRandEnc_affineInRand_deg_le R hx0 hx1 hAff hDeg
  rw [deg_and3Fn] at hle
  omega

/-- **The `GL(2, 𝔽₂)` Degree-2 Identity:** for ANY 8 bits over `ZMod 2`, if `(u0, v0; u1, v1) ∈ GL₂(𝔽₂)`
and `q0 u1 + q1 u0 + u0 u1 = u2`, `q0 v1 + q1 v0 + v0 v1 = v2`, then `q0 * q1 = u2 * v2`! -/
private theorem gl2_f2_quadratic_collapse (q0 q1 u0 u1 v0 v1 u2 v2 : ZMod 2)
    (hdet : u0 * v1 + v0 * u1 = 1)
    (hu : q0 * u1 + q1 * u0 + u0 * u1 = u2)
    (hv : q0 * v1 + q1 * v0 + v0 * v1 = v2) :
    q0 * q1 = u2 * v2 := by
  revert q0 q1 u0 u1 v0 v1 u2 v2
  decide

/-- Helper: decompose any single `QuadPrinter (m + 2) 1` output into `Q(x) + u(x)*r0 + v(x)*r1 + w*r0*r1`
with `deg Q ≤ 2` and `deg u, deg v ≤ 1`. -/
private theorem quadPrinter_rho2_decomp {m N' : ℕ} (G : QuadPrinter (m + 2) N') (i : Fin N') :
    ∃ (Q u v : BoolPoly m) (w : ZMod 2),
      Q.deg ≤ 2 ∧ u.deg ≤ 1 ∧ v.deg ≤ 1 ∧
      ∀ (x : Fin m → ZMod 2) (r : Fin 2 → ZMod 2),
        G.eval (joinF2 x r) i = Q.eval x + u.eval x * r 0 + v.eval x * r 1 + w * r 0 * r 1 := by
  let r0Idx : Fin (m + 2) := ⟨m, by omega⟩
  let r1Idx : Fin (m + 2) := ⟨m + 1, by omega⟩
  let Q : BoolPoly m :=
    BoolPoly.const (G.constBit i) +
    (∑ a : Fin m, G.lin i ⟨a.val, by omega⟩ • BoolPoly.var a) +
    (∑ p ∈ upperPairs m, G.quad i ⟨p.1.val, by omega⟩ ⟨p.2.val, by omega⟩ • BoolPoly.monomial {p.1, p.2})
  let u : BoolPoly m :=
    BoolPoly.const (G.lin i r0Idx) +
    ∑ a : Fin m, G.quad i ⟨a.val, by omega⟩ r0Idx • BoolPoly.var a
  let v : BoolPoly m :=
    BoolPoly.const (G.lin i r1Idx) +
    ∑ a : Fin m, G.quad i ⟨a.val, by omega⟩ r1Idx • BoolPoly.var a
  let w : ZMod 2 := G.quad i r0Idx r1Idx
  have hQdeg : Q.deg ≤ 2 := by
    refine le_trans (BoolPoly.deg_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (BoolPoly.deg_add_le _ _) (max_le (by simp) ?_)
      refine BoolPoly.deg_sum_le _ _ 2 fun a _ => ?_
      rw [BoolPoly.smul_eq_const_mul]; exact le_trans (BoolPoly.deg_mul_le _ _) (by simp)
    · refine BoolPoly.deg_sum_le _ _ 2 fun p _ => ?_
      rw [BoolPoly.smul_eq_const_mul]
      refine le_trans (BoolPoly.deg_mul_le _ _) ?_
      simp only [BoolPoly.deg_const, zero_add, BoolPoly.deg_monomial]; exact Finset.card_le_two
  have hudeg : u.deg ≤ 1 := by
    refine le_trans (BoolPoly.deg_add_le _ _) (max_le (by simp) ?_)
    refine BoolPoly.deg_sum_le _ _ 1 fun a _ => ?_
    rw [BoolPoly.smul_eq_const_mul]; exact le_trans (BoolPoly.deg_mul_le _ _) (by simp)
  have hvdeg : v.deg ≤ 1 := by
    refine le_trans (BoolPoly.deg_add_le _ _) (max_le (by simp) ?_)
    refine BoolPoly.deg_sum_le _ _ 1 fun a _ => ?_
    rw [BoolPoly.smul_eq_const_mul]; exact le_trans (BoolPoly.deg_mul_le _ _) (by simp)
  refine ⟨Q, u, v, w, hQdeg, hudeg, hvdeg, fun x r => ?_⟩
  unfold QuadPrinter.eval
  -- Split linear sum over `Fin (m + 2)` into `Fin m`, `r0Idx`, `r1Idx`.
  have hlin : (∑ a : Fin (m + 2), G.lin i a * joinF2 x r a) =
      (∑ a : Fin m, G.lin i ⟨a.val, by omega⟩ * x a) +
      G.lin i r0Idx * r 0 + G.lin i r1Idx * r 1 := by
    rw [Fin.sum_univ_add, Fin.sum_univ_two]
    have hA : (∑ a : Fin m, G.lin i (Fin.castAdd 2 a) * joinF2 x r (Fin.castAdd 2 a)) =
        ∑ a : Fin m, G.lin i ⟨a.val, by omega⟩ * x a :=
      Finset.sum_congr rfl fun a _ => by
        have hcast : Fin.castAdd 2 a = ⟨a.val, by omega⟩ := rfl
        simp [hcast, joinF2, a.isLt]
    have h0 : Fin.natAdd m (0 : Fin 2) = r0Idx := by ext; simp [r0Idx]
    have h1 : Fin.natAdd m (1 : Fin 2) = r1Idx := by ext; simp [r1Idx]
    have hj0 : joinF2 x r r0Idx = r 0 := by simp [joinF2, r0Idx]
    have hj1 : joinF2 x r r1Idx = r 1 := by
      have hnot : ¬ (m + 1 < m) := by omega
      simp [joinF2, r1Idx, hnot]
    rw [hA, h0, h1, hj0, hj1]; ring
  -- Partition `upperPairs (m + 2)` into `(xx)`, `(x, r0)`, `(x, r1)`, `(r0, r1)`.
  let fTerm : Fin (m + 2) × Fin (m + 2) → ZMod 2 := fun p => G.quad i p.1 p.2 * joinF2 x r p.1 * joinF2 x r p.2
  let Sxx := (upperPairs (m + 2)).filter fun p => p.2.val < m
  let Sxr0 := (upperPairs (m + 2)).filter fun p => p.1.val < m ∧ p.2 = r0Idx
  let Sxr1 := (upperPairs (m + 2)).filter fun p => p.1.val < m ∧ p.2 = r1Idx
  let Srr : Finset (Fin (m + 2) × Fin (m + 2)) := {(r0Idx, r1Idx)}
  have hpart : upperPairs (m + 2) = Sxx ∪ Sxr0 ∪ Sxr1 ∪ Srr := by
    ext ⟨a, b⟩
    simp only [Finset.mem_union, Sxx, Sxr0, Sxr1, Srr, Finset.mem_filter, Finset.mem_singleton,
      mem_upperPairs, Prod.mk.injEq]
    constructor
    · intro hab
      have hlt : a.val < b.val := hab
      have hblt : b.val < m + 2 := b.isLt
      by_cases hb : b.val < m
      · exact Or.inl (Or.inl (Or.inl ⟨hab, hb⟩))
      · by_cases hb0 : b.val = m
        · have hbEq : b = r0Idx := Fin.ext hb0
          exact Or.inl (Or.inl (Or.inr ⟨hab, by omega, hbEq⟩))
        · have hb1 : b = r1Idx := Fin.ext (by dsimp [r1Idx]; omega)
          by_cases ha : a.val < m
          · exact Or.inl (Or.inr ⟨hab, ha, hb1⟩)
          · have ha0 : a = r0Idx := Fin.ext (by dsimp [r0Idx]; omega)
            exact Or.inr ⟨ha0, hb1⟩
    · rintro (((⟨h, _⟩ | ⟨h, _, _⟩) | ⟨h, _, _⟩) | ⟨rfl, rfl⟩)
      · exact h
      · exact h
      · exact h
      · change m < m + 1; omega
  have hd1 : Disjoint Sxx Sxr0 := Finset.disjoint_left.mpr fun p h1 h2 => by
    have hlt := (Finset.mem_filter.mp h1).2
    have heq := (Finset.mem_filter.mp h2).2.2
    rw [heq] at hlt; simp [r0Idx] at hlt
  have hd2 : Disjoint (Sxx ∪ Sxr0) Sxr1 := Finset.disjoint_left.mpr fun p h1 h2 => by
    have hp2 := (Finset.mem_filter.mp h2).2.2
    rcases Finset.mem_union.mp h1 with h | h
    · have hlt := (Finset.mem_filter.mp h).2; rw [hp2] at hlt; simp [r1Idx] at hlt
    · have heq := (Finset.mem_filter.mp h).2.2; rw [hp2] at heq
      have hv := congrArg Fin.val heq; simp [r0Idx, r1Idx] at hv
  have hd3 : Disjoint (Sxx ∪ Sxr0 ∪ Sxr1) Srr := Finset.disjoint_left.mpr fun p h1 h2 => by
    rcases Finset.mem_singleton.mp h2 with rfl
    rcases Finset.mem_union.mp h1 with (h | h)
    · rcases Finset.mem_union.mp h with h' | h'
      · have hlt := (Finset.mem_filter.mp h').2; simp [r1Idx] at hlt
      · have hlt := (Finset.mem_filter.mp h').2.1; simp [r0Idx] at hlt
    · have hlt := (Finset.mem_filter.mp h).2.1; simp [r0Idx] at hlt
  have hq_split : (∑ p ∈ upperPairs (m + 2), fTerm p) =
      (∑ p ∈ Sxx, fTerm p) + (∑ p ∈ Sxr0, fTerm p) + (∑ p ∈ Sxr1, fTerm p) + fTerm (r0Idx, r1Idx) := by
    rw [hpart, Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1,
      Finset.sum_singleton]
  have hSxx : (∑ p ∈ Sxx, fTerm p) =
      ∑ p ∈ upperPairs m, G.quad i ⟨p.1.val, by omega⟩ ⟨p.2.val, by omega⟩ * x p.1 * x p.2 := by
    refine Finset.sum_bij (fun p hp => (⟨p.1.val, by
        have h1 : p.1.val < p.2.val := (mem_upperPairs p).mp (Finset.mem_filter.mp hp).1
        have h2 := (Finset.mem_filter.mp hp).2; omega⟩,
      ⟨p.2.val, (Finset.mem_filter.mp hp).2⟩)) ?_ ?_ ?_ ?_
    · intro p hp; exact (mem_upperPairs _).mpr ((mem_upperPairs p).mp (Finset.mem_filter.mp hp).1)
    · intro p₁ _ p₂ _ hEq
      exact Prod.ext (Fin.ext (congrArg (fun t => t.1.val) hEq))
        (Fin.ext (congrArg (fun t => t.2.val) hEq))
    · intro q hq
      refine ⟨(⟨q.1.val, by omega⟩, ⟨q.2.val, by omega⟩), ?_, Prod.ext (Fin.ext rfl) (Fin.ext rfl)⟩
      exact Finset.mem_filter.mpr ⟨(mem_upperPairs _).mpr ((mem_upperPairs q).mp hq), q.2.isLt⟩
    · intro p hp
      have h1 : p.1.val < m := by
        have := (mem_upperPairs p).mp (Finset.mem_filter.mp hp).1
        have := (Finset.mem_filter.mp hp).2; omega
      have h2 : p.2.val < m := (Finset.mem_filter.mp hp).2
      simp [fTerm, joinF2, h1, h2]
  have hSxr0 : (∑ p ∈ Sxr0, fTerm p) =
      (∑ a : Fin m, G.quad i ⟨a.val, by omega⟩ r0Idx * x a) * r 0 := by
    rw [Finset.sum_mul]
    refine Finset.sum_bij (fun p hp => ⟨p.1.val, (Finset.mem_filter.mp hp).2.1⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ hEq
      exact Prod.ext (Fin.ext (by simpa using congrArg Fin.val hEq))
        ((Finset.mem_filter.mp hp₁).2.2.trans (Finset.mem_filter.mp hp₂).2.2.symm)
    · intro a _
      refine ⟨(⟨a.val, by omega⟩, r0Idx), ?_, Fin.ext rfl⟩
      exact Finset.mem_filter.mpr ⟨(mem_upperPairs _).mpr (by change a.val < m; exact a.isLt),
        a.isLt, rfl⟩
    · intro p hp
      have h1 : p.1.val < m := (Finset.mem_filter.mp hp).2.1
      have h2 : p.2 = r0Idx := (Finset.mem_filter.mp hp).2.2
      simp only [fTerm, h2, joinF2, h1, ↓reduceDIte, r0Idx, lt_irrefl, Nat.sub_self]
      rfl
  have hSxr1 : (∑ p ∈ Sxr1, fTerm p) =
      (∑ a : Fin m, G.quad i ⟨a.val, by omega⟩ r1Idx * x a) * r 1 := by
    rw [Finset.sum_mul]
    refine Finset.sum_bij (fun p hp => ⟨p.1.val, (Finset.mem_filter.mp hp).2.1⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ hEq
      exact Prod.ext (Fin.ext (by simpa using congrArg Fin.val hEq))
        ((Finset.mem_filter.mp hp₁).2.2.trans (Finset.mem_filter.mp hp₂).2.2.symm)
    · intro a _
      refine ⟨(⟨a.val, by omega⟩, r1Idx), ?_, Fin.ext rfl⟩
      exact Finset.mem_filter.mpr ⟨(mem_upperPairs _).mpr (by change a.val < m + 1; omega),
        a.isLt, rfl⟩
    · intro p hp
      have h1 : p.1.val < m := (Finset.mem_filter.mp hp).2.1
      have h2 : p.2 = r1Idx := (Finset.mem_filter.mp hp).2.2
      have hnot : ¬ (m + 1 < m) := by omega
      simp only [fTerm, h2, joinF2, h1, ↓reduceDIte, r1Idx, hnot, Nat.add_sub_cancel_left]
      rfl
  have hSrr : fTerm (r0Idx, r1Idx) = w * r 0 * r 1 := by
    have hnot : ¬ (m + 1 < m) := by omega
    simp [fTerm, w, joinF2, r0Idx, r1Idx, hnot]
  have hQev : Q.eval x = G.constBit i + (∑ a : Fin m, G.lin i ⟨a.val, by omega⟩ * x a) +
      ∑ p ∈ upperPairs m, G.quad i ⟨p.1.val, by omega⟩ ⟨p.2.val, by omega⟩ * x p.1 * x p.2 := by
    unfold Q
    simp only [BoolPoly.eval_add, BoolPoly.eval_const, BoolPoly.eval_sum,
      BoolPoly.smul_eq_const_mul, BoolPoly.eval_mul, BoolPoly.eval_var, BoolPoly.eval_monomial]
    congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    have hne : p.1 ≠ p.2 := ne_of_lt ((mem_upperPairs p).mp hp)
    rw [Finset.prod_pair hne, mul_assoc]
  have huev : u.eval x = G.lin i r0Idx + ∑ a : Fin m, G.quad i ⟨a.val, by omega⟩ r0Idx * x a := by
    simp [u, BoolPoly.smul_eq_const_mul]
  have hvev : v.eval x = G.lin i r1Idx + ∑ a : Fin m, G.quad i ⟨a.val, by omega⟩ r1Idx * x a := by
    simp [v, BoolPoly.smul_eq_const_mul]
  change G.constBit i + (∑ a : Fin (m + 2), G.lin i a * joinF2 x r a) +
    (∑ p ∈ upperPairs (m + 2), fTerm p) = _
  rw [hlin, hq_split, hSxx, hSxr0, hSxr1, hSrr, hQev, huev, hvev]
  ring

/-- **Classification of Balanced Functions on `𝔽₂^3`:**
Every `d : (Fin 3 → ZMod 2) → ZMod 2` with `|{z | d z = 1}| = 4` is EITHER affine OR linearly
equivalent (`T : GL₃(𝔽₂)`) to `c + (T z 0) * (T z 1) + T z 2`! -/
private theorem balanced_f2_3_normal_form (d : (Fin 3 → ZMod 2) → ZMod 2)
    (hbal : (Finset.univ.filter fun z : Fin 3 → ZMod 2 => d z = 1).card = 4) :
    (∃ (c : ZMod 2) (a : Fin 3 → ZMod 2), ∀ z, d z = c + ∑ i : Fin 3, a i * z i) ∨
    (∃ (c : ZMod 2) (M : Matrix (Fin 3) (Fin 3) (ZMod 2)),
      Function.Bijective (fun z : Fin 3 → ZMod 2 => M *ᵥ z) ∧
      ∀ z : Fin 3 → ZMod 2, d z = c + (M *ᵥ z) 0 * (M *ᵥ z) 1 + (M *ᵥ z) 2) := by
  let P := boolPolyOfFn d
  -- First show `P.coeff {0, 1, 2} = 0` since `∑_z d z = 4 = 0 (mod 2)`.
  have hsum_d : (∑ z : Fin 3 → ZMod 2, d z) = 0 := by
    have h1 : (∑ z : Fin 3 → ZMod 2, d z) =
        ∑ z ∈ Finset.univ.filter (fun z : Fin 3 → ZMod 2 => d z = 1), (1 : ZMod 2) := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun z : Fin 3 → ZMod 2 => d z = 1) Finset.univ)]
      · refine Finset.sum_congr rfl fun z hz => (Finset.mem_filter.mp hz).2
      · intro z _ hz
        have hne : d z ≠ 1 := by simpa using hz
        rcases f2_eq_zero_or_one (d z) with h0 | h1
        · exact h0
        · exact (hne h1).elim
    rw [h1, Finset.sum_const, hbal]; decide
  have hdeg2 : P.deg ≤ 2 := by
    have htop0 : P.coeff ({0, 1, 2} : Finset (Fin 3)) = 0 := by
      -- For every subset `S ≠ univ`, `∑_{z} ∏_{j ∈ S} z_j = 0` over `ZMod 2`; for `S = univ`, it's `1`.
      have hsum_mon : ∀ S : Finset (Fin 3),
          (∑ z : Fin 3 → ZMod 2, ∏ j ∈ S, z j) = if S = Finset.univ then 1 else 0 := by
        intro S
        by_cases hS : S = Finset.univ
        · subst hS
          rw [Finset.sum_eq_single (fun _ => (1 : ZMod 2))]
          · simp
          · intro z _ hne
            have hex : ∃ j : Fin 3, z j = 0 := by
              by_contra hall; push Not at hall
              apply hne; funext j; exact (f2_ne_zero_iff _).mp (hall j)
            obtain ⟨j, hj⟩ := hex
            exact Finset.prod_eq_zero (Finset.mem_univ j) hj
          · intro h; exact (h (Finset.mem_univ _)).elim
        · simp only [hS, ↓reduceIte]
          have hex : ∃ j₀ : Fin 3, j₀ ∉ S := by
            by_contra hall; push Not at hall
            exact hS (Finset.eq_univ_iff_forall.mpr hall)
          obtain ⟨j₀, hj₀⟩ := hex
          let fl : (Fin 3 → ZMod 2) → (Fin 3 → ZMod 2) := fun z => Function.update z j₀ (z j₀ + 1)
          have hinv : Function.Involutive fl := fun z => by
            funext j; by_cases h : j = j₀
            · subst h; simp [fl, add_assoc, f2_add_self]
            · simp [fl, h]
          -- Partition `Fin 3 → ZMod 2` into `z j₀ = 0` and `z j₀ = 1` — identical sums cancel!
          have hpair : (∑ z : Fin 3 → ZMod 2, ∏ j ∈ S, z j) =
              (∑ z ∈ Finset.univ.filter (fun z : Fin 3 → ZMod 2 => z j₀ = 0), ∏ j ∈ S, z j) +
              (∑ z ∈ Finset.univ.filter (fun z : Fin 3 → ZMod 2 => z j₀ ≠ 0), ∏ j ∈ S, z j) :=
            (Finset.sum_filter_add_sum_filter_not _ _ _).symm
          have hsame :
              (∑ z ∈ Finset.univ.filter (fun z : Fin 3 → ZMod 2 => z j₀ ≠ 0), ∏ j ∈ S, z j) =
              (∑ z ∈ Finset.univ.filter (fun z : Fin 3 → ZMod 2 => z j₀ = 0), ∏ j ∈ S, z j) := by
            refine Finset.sum_bij (fun z _ => fl z) ?_ ?_ ?_ ?_
            · intro z hz
              have h1 := (f2_ne_zero_iff _).mp (Finset.mem_filter.mp hz).2
              simp [fl, h1]
            · intro z₁ _ z₂ _ hEq; exact hinv.injective hEq
            · intro z hz
              have h0 := (Finset.mem_filter.mp hz).2
              refine ⟨fl z, ?_, hinv z⟩
              simp [fl, h0]
            · intro z _
              refine Finset.prod_congr rfl fun j hj => ?_
              have hne : j ≠ j₀ := fun h => hj₀ (h ▸ hj)
              simp [fl, hne]
          rw [hpair, hsame, f2_add_self]
      have hcalc : (∑ z : Fin 3 → ZMod 2, d z) = P.coeff Finset.univ := by
        have hev : ∀ z, d z = P.eval z := fun z => (eval_boolPolyOfFn d z).symm
        simp_rw [hev, BoolPoly.eval_eq_univ_sum]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, hsum_mon]
        simp
      have huniv : ({0, 1, 2} : Finset (Fin 3)) = Finset.univ := by decide
      rw [huniv, ← hcalc, hsum_d]
    rw [BoolPoly.deg_le_iff]
    intro S hS
    have hle3 : S.card ≤ 3 := by simpa using Finset.card_le_univ S
    by_contra hgt
    have hcard3 : S.card = 3 := by omega
    have hSu : S = ({0, 1, 2} : Finset (Fin 3)) := by
      have : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hcard3)
      rw [this]; decide
    subst hSu
    exact absurd ((BoolPoly.coeff_eq_one_iff P _).mpr hS) (by rw [htop0]; decide)
  -- Expand `d z` using its `≤ 2`-degree coefficients.
  let c0 := P.coeff ∅
  let a0 := P.coeff {0}; let a1 := P.coeff {1}; let a2 := P.coeff {2}
  let b01 := P.coeff {0, 1}; let b02 := P.coeff {0, 2}; let b12 := P.coeff {1, 2}
  have hexp : ∀ z : Fin 3 → ZMod 2,
      d z = c0 + a0 * z 0 + a1 * z 1 + a2 * z 2 +
            b01 * (z 0 * z 1) + b02 * (z 0 * z 2) + b12 * (z 1 * z 2) := by
    intro z
    rw [← eval_boolPolyOfFn d z, BoolPoly.eval_eq_univ_sum]
    have hsub : (Finset.univ : Finset (Finset (Fin 3))) =
        {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by decide
    have htop0 : P.coeff ({0, 1, 2} : Finset (Fin 3)) = 0 := by
      rw [BoolPoly.coeff_eq_zero_iff]; intro hm
      have hc := le_trans (BoolPoly.card_le_deg hm) hdeg2
      have : ({0, 1, 2} : Finset (Fin 3)).card = 3 := by decide
      omega
    rw [hsub,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, htop0, zero_mul, add_zero]
    simp only [Finset.prod_empty, mul_one, Finset.prod_singleton,
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1),
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
      Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2)]
    dsimp only [c0, a0, a1, a2, b01, b02, b12]
    ring
  -- Helper handling the `b01 = 1` normal form on ANY permutation of `Fin 3`!
  have hcase : ∀ (c a0' a1' a2' b02' b12' : ZMod 2) (π : Equiv.Perm (Fin 3)),
      (∀ z : Fin 3 → ZMod 2,
        d z = c + a0' * z (π 0) + a1' * z (π 1) + a2' * z (π 2) +
              z (π 0) * z (π 1) + b02' * (z (π 0) * z (π 2)) + b12' * (z (π 1) * z (π 2))) →
      ∃ (c' : ZMod 2) (M : Matrix (Fin 3) (Fin 3) (ZMod 2)),
        Function.Bijective (fun z : Fin 3 → ZMod 2 => M *ᵥ z) ∧
        ∀ z : Fin 3 → ZMod 2, d z = c' + (M *ᵥ z) 0 * (M *ᵥ z) 1 + (M *ᵥ z) 2 := by
    intro c a0' a1' a2' b02' b12' π hd
    let lam : ZMod 2 := a0' * b12' + a1' * b02' + a2' + b02' * b12'
    -- Prove `lam = 1`, otherwise `d` has weight 2 or 6 (not 4!).
    have hlam : lam = 1 := by
      rcases f2_eq_zero_or_one lam with h0 | h1
      · exfalso
        -- If `lam = 0`, changing `z (π 2)` while preserving `y0 = z(π 0) + b12' z(π 2)`,
        -- `y1 = z(π 1) + b02' z(π 2)` preserves `d z`, giving `d z = c + y0*y1 + a0'*y0 + a1'*y1`
        -- whose fiber `{d z = 1}` has size `2 * |{(y0, y1) | c + y0*y1 + a0'*y0 + a1'*y1 = 1}|`
        -- which is `2 * 1 = 2` or `2 * 3 = 6`, never `4`!
        let g : ZMod 2 × ZMod 2 → ZMod 2 := fun p => c + p.1 * p.2 + a0' * p.1 + a1' * p.2
        let φ : (Fin 3 → ZMod 2) → (ZMod 2 × ZMod 2) × ZMod 2 :=
          fun z => ((z (π 0) + b12' * z (π 2), z (π 1) + b02' * z (π 2)), z (π 2))
        have hφ_bij : Function.Bijective φ := by
          let inv : (ZMod 2 × ZMod 2) × ZMod 2 → (Fin 3 → ZMod 2) := fun q i =>
            if π.symm i = 0 then q.1.1 + b12' * q.2
            else if π.symm i = 1 then q.1.2 + b02' * q.2
            else q.2
          refine Function.bijective_iff_has_inverse.mpr ⟨inv, fun z => ?_, fun q => ?_⟩
          · funext i
            dsimp [inv, φ]
            have hcases : π.symm i = 0 ∨ π.symm i = 1 ∨ π.symm i = 2 := by
              generalize π.symm i = k; fin_cases k <;> simp
            rcases hcases with h | h | h
            · have hi : i = π 0 := by rw [← h, Equiv.apply_symm_apply]
              rw [h, hi]; simp only [↓reduceIte]
              ring_nf; simp [show (2 : ZMod 2) = 0 by decide]
            · have hi : i = π 1 := by rw [← h, Equiv.apply_symm_apply]
              rw [h, hi]; simp only [show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte]
              ring_nf; simp [show (2 : ZMod 2) = 0 by decide]
            · have hi : i = π 2 := by rw [← h, Equiv.apply_symm_apply]
              rw [h, hi]; simp only [show (2 : Fin 3) ≠ 0 by decide,
                show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
          · rcases q with ⟨⟨y0, y1⟩, y2⟩
            simp only [φ, inv, Equiv.symm_apply_apply, ↓reduceIte,
              show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
              show (2 : Fin 3) ≠ 1 by decide]
            apply Prod.ext
            · apply Prod.ext <;> (ring_nf; simp [show (2 : ZMod 2) = 0 by decide])
            · rfl
        have hd_g : ∀ z : Fin 3 → ZMod 2, d z = g (φ z).1 := by
          intro z
          rw [hd z]
          dsimp only [g, φ]
          have hsub : a2' = a0' * b12' + a1' * b02' + b02' * b12' := by
            have := congrArg (· + a2') h0
            dsimp [lam] at this
            ring_nf at this ⊢
            simp [show (2 : ZMod 2) = 0 by decide] at this ⊢
            exact this.symm
          rw [hsub]
          have hz2 : z (π 2) * z (π 2) = z (π 2) := f2_mul_self _
          calc c + a0' * z (π 0) + a1' * z (π 1) +
                (a0' * b12' + a1' * b02' + b02' * b12') * z (π 2) +
                z (π 0) * z (π 1) + b02' * (z (π 0) * z (π 2)) + b12' * (z (π 1) * z (π 2))
              = c + (z (π 0) + b12' * z (π 2)) * (z (π 1) + b02' * z (π 2)) +
                a0' * (z (π 0) + b12' * z (π 2)) + a1' * (z (π 1) + b02' * z (π 2)) +
                b02' * b12' * (z (π 2) + z (π 2) * z (π 2)) := by
                ring_nf; simp [show (2 : ZMod 2) = 0 by decide]
            _ = c + (z (π 0) + b12' * z (π 2)) * (z (π 1) + b02' * z (π 2)) +
                a0' * (z (π 0) + b12' * z (π 2)) + a1' * (z (π 1) + b02' * z (π 2)) := by
                rw [hz2, f2_add_self, mul_zero, add_zero]
        have hcard_eq : (Finset.univ.filter fun z : Fin 3 → ZMod 2 => d z = 1).card =
            (Finset.univ.filter fun q : (ZMod 2 × ZMod 2) × ZMod 2 => g q.1 = 1).card := by
          refine Finset.card_bijective φ hφ_bij fun z => by simp [hd_g]
        have hcard_prod :
            (Finset.univ.filter fun q : (ZMod 2 × ZMod 2) × ZMod 2 => g q.1 = 1).card =
            2 * (Finset.univ.filter fun p : ZMod 2 × ZMod 2 => g p = 1).card := by
          have hfilt : (Finset.univ.filter fun q : (ZMod 2 × ZMod 2) × ZMod 2 => g q.1 = 1) =
              (Finset.univ.filter fun p : ZMod 2 × ZMod 2 => g p = 1) ×ˢ
              (Finset.univ : Finset (ZMod 2)) := by
            ext ⟨p, y2⟩; simp
          rw [hfilt, Finset.card_product, Finset.card_univ, ZMod.card, mul_comm]
        have hodd : (Finset.univ.filter fun p : ZMod 2 × ZMod 2 => g p = 1).card ≠ 2 := by
          fin_cases c <;> fin_cases a0' <;> fin_cases a1' <;> decide
        omega
      · exact h1
    -- Build the invertible `3 × 3` matrix `M` sending `z ↦ (z(π 0) + b12' z(π 2), z(π 1) + b02' z(π 2), a0' z(π 0) + a1' z(π 1) + (a2' + b02' b12') z(π 2))`!
    let r0 : Fin 3 → ZMod 2 := fun j =>
      if π.symm j = 0 then 1 else if π.symm j = 2 then b12' else 0
    let r1 : Fin 3 → ZMod 2 := fun j =>
      if π.symm j = 1 then 1 else if π.symm j = 2 then b02' else 0
    let r2 : Fin 3 → ZMod 2 := fun j =>
      if π.symm j = 0 then a0' else if π.symm j = 1 then a1' else a2' + b02' * b12'
    let M : Matrix (Fin 3) (Fin 3) (ZMod 2) := Matrix.of ![r0, r1, r2]
    have hM0 : ∀ z : Fin 3 → ZMod 2, (M *ᵥ z) 0 = z (π 0) + b12' * z (π 2) := by
      intro z
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Matrix.cons_val_zero]
      rw [← Equiv.sum_comp π, Fin.sum_univ_three]
      simp [r0]
    have hM1 : ∀ z : Fin 3 → ZMod 2, (M *ᵥ z) 1 = z (π 1) + b02' * z (π 2) := by
      intro z
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Matrix.cons_val_one]
      rw [← Equiv.sum_comp π, Fin.sum_univ_three]
      simp [r1]
    have hM2 : ∀ z : Fin 3 → ZMod 2,
        (M *ᵥ z) 2 = a0' * z (π 0) + a1' * z (π 1) + (a2' + b02' * b12') * z (π 2) := by
      intro z
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Matrix.cons_val_two]
      rw [← Equiv.sum_comp π, Fin.sum_univ_three]
      simp [r2]
    have hM_bij : Function.Bijective (fun z : Fin 3 → ZMod 2 => M *ᵥ z) := by
      -- Since domain and codomain are finite of equal size, injectivity suffices!
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
      intro z₁ z₂ hEq
      have h0 := congrFun hEq 0
      have h1 := congrFun hEq 1
      have h2 := congrFun hEq 2
      dsimp only at h0 h1 h2
      rw [hM0, hM0] at h0; rw [hM1, hM1] at h1; rw [hM2, hM2] at h2
      -- Eliminate `z(π 0)` and `z(π 1)` in `h2` using `h0` and `h1` to get `lam * z₁(π 2) = lam * z₂(π 2)`!
      have hcomb : lam * z₁ (π 2) = lam * z₂ (π 2) := by
        have hA := congrArg (a0' * ·) h0
        have hB := congrArg (a1' * ·) h1
        have hC : a0' * (z₁ (π 0) + b12' * z₁ (π 2)) + a1' * (z₁ (π 1) + b02' * z₁ (π 2)) +
              (a0' * z₁ (π 0) + a1' * z₁ (π 1) + (a2' + b02' * b12') * z₁ (π 2)) =
            a0' * (z₂ (π 0) + b12' * z₂ (π 2)) + a1' * (z₂ (π 1) + b02' * z₂ (π 2)) +
              (a0' * z₂ (π 0) + a1' * z₂ (π 1) + (a2' + b02' * b12') * z₂ (π 2)) := by
          rw [hA, hB, h2]
        have hsimp : ∀ z : Fin 3 → ZMod 2,
            a0' * (z (π 0) + b12' * z (π 2)) + a1' * (z (π 1) + b02' * z (π 2)) +
              (a0' * z (π 0) + a1' * z (π 1) + (a2' + b02' * b12') * z (π 2)) =
            lam * z (π 2) := fun z => by
          dsimp [lam]; ring_nf; simp [show (2 : ZMod 2) = 0 by decide]
        rwa [hsimp z₁, hsimp z₂] at hC
      rw [hlam, one_mul, one_mul] at hcomb
      have hz0 : z₁ (π 0) = z₂ (π 0) := by
        rw [hcomb] at h0; exact add_right_cancel h0
      have hz1 : z₁ (π 1) = z₂ (π 1) := by
        rw [hcomb] at h1; exact add_right_cancel h1
      funext i
      have hcases : π.symm i = 0 ∨ π.symm i = 1 ∨ π.symm i = 2 := by
        generalize π.symm i = k; fin_cases k <;> simp
      rcases hcases with h | h | h
      · have hi : i = π 0 := by rw [← h, Equiv.apply_symm_apply]
        rw [hi, hz0]
      · have hi : i = π 1 := by rw [← h, Equiv.apply_symm_apply]
        rw [hi, hz1]
      · have hi : i = π 2 := by rw [← h, Equiv.apply_symm_apply]
        rw [hi, hcomb]
    refine ⟨c, M, hM_bij, fun z => ?_⟩
    rw [hd z, hM0 z, hM1 z, hM2 z]
    have hz2 : z (π 2) * z (π 2) = z (π 2) := f2_mul_self _
    calc c + a0' * z (π 0) + a1' * z (π 1) + a2' * z (π 2) +
          z (π 0) * z (π 1) + b02' * (z (π 0) * z (π 2)) + b12' * (z (π 1) * z (π 2))
        = c + (z (π 0) + b12' * z (π 2)) * (z (π 1) + b02' * z (π 2)) +
          (a0' * z (π 0) + a1' * z (π 1) + (a2' + b02' * b12') * z (π 2)) +
          b02' * b12' * (z (π 2) + z (π 2) * z (π 2)) := by
          ring_nf; simp [show (2 : ZMod 2) = 0 by decide]
      _ = c + (z (π 0) + b12' * z (π 2)) * (z (π 1) + b02' * z (π 2)) +
          (a0' * z (π 0) + a1' * z (π 1) + (a2' + b02' * b12') * z (π 2)) := by
          rw [hz2, f2_add_self, mul_zero, add_zero]
  rcases f2_eq_zero_or_one b01 with hb01 | hb01
  · rcases f2_eq_zero_or_one b02 with hb02 | hb02
    · rcases f2_eq_zero_or_one b12 with hb12 | hb12
      · left
        refine ⟨c0, ![a0, a1, a2], fun z => ?_⟩
        rw [hexp z, hb01, hb02, hb12, Fin.sum_univ_three]
        simp; ring
      · right
        exact hcase c0 a2 a1 a0 b02 b01 (Equiv.swap 0 2) (fun z => by
          rw [hexp z, hb12]; simp [Equiv.swap_apply_def]; ring)
    · right
      exact hcase c0 a0 a2 a1 b01 b12 (Equiv.swap 1 2) (fun z => by
        rw [hexp z, hb02]; simp [Equiv.swap_apply_def]; ring)
  · right
    exact hcase c0 a0 a1 a2 b02 b12 (Equiv.refl (Fin 3)) (fun z => by
      rw [hexp z, hb01]; simp)

/-- **Unconditional `ρ = 2` Degree-2 `PerfectRandEnc` Barrier (`deg2_perfectRandEnc_rho2_deg_le_two`):**
EVEN ALLOWING arbitrary `r₀ * r₁` quadratic randomness crosstalk, EVERY non-constant 1-bit Boolean
function `f : (Fin m → ZMod 2) → ZMod 2` admitting a degree-2 (`QuadPrinter (m + 2) 3`)
`PerfectRandEnc` MUST have `BoolPoly` degree `≤ 2`! -/
theorem deg2_perfectRandEnc_rho2_deg_le_two {m : ℕ}
    {f : (Fin m → ZMod 2) → (Fin 1 → ZMod 2)}
    (G : QuadPrinter (m + 2) 3)
    (R : PerfectRandEnc f 2)
    (hEnc : ∀ x r, R.enc x r = G.eval (joinF2 x r))
    (hx0 : ∃ x₀, f x₀ 0 = 0) (hx1 : ∃ x₁, f x₁ 0 = 1) :
    (boolPolyOfFn (fun x => f x 0)).deg ≤ 2 := by
  classical
  obtain ⟨_, hc1, hbij⟩ := perfectRandEnc_balanced_and_bijective R hx0 hx1
  -- Decompose each of the 3 `G` outputs into `Q_i + u_i * r0 + v_i * r1 + w_i * r0 * r1`.
  have hdecG : ∀ i : Fin 3, ∃ (Q u v : BoolPoly m) (w : ZMod 2),
      Q.deg ≤ 2 ∧ u.deg ≤ 1 ∧ v.deg ≤ 1 ∧
      ∀ x r, G.eval (joinF2 x r) i = Q.eval x + u.eval x * r 0 + v.eval x * r 1 + w * r 0 * r 1 :=
    fun i => quadPrinter_rho2_decomp G i
  choose Qg ug vg wg hQdeg hugdeg hvgdeg hGform using hdecG
  rcases balanced_f2_3_normal_form (fun z => R.dec z 0) hc1 with
    ⟨c, a, hAffDec⟩ | ⟨c, M, hM_bij, hQuadDec⟩
  · -- Case 1: `R.dec` is affine → `f x 0 = c + ∑ a_i Q_i(x)` has degree `≤ 2`!
    let p : BoolPoly m := BoolPoly.const c + ∑ i : Fin 3, a i • Qg i
    apply boolPolyOfFn_deg_le_of_eq p
    · refine le_trans (BoolPoly.deg_add_le _ _) (max_le (by simp) ?_)
      refine BoolPoly.deg_sum_le _ _ 2 fun i _ => ?_
      rw [BoolPoly.smul_eq_const_mul]
      exact le_trans (BoolPoly.deg_mul_le _ _) (by simpa using hQdeg i)
    · intro x
      have hfx := congrFun (R.correct x 0) 0
      rw [hAffDec, hEnc] at hfx
      simp only [p, BoolPoly.eval_add, BoolPoly.eval_const, BoolPoly.eval_sum,
        BoolPoly.smul_eq_const_mul, BoolPoly.eval_mul]
      rw [← hfx]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have hgi := hGform i x 0
      simp only [Pi.zero_apply, mul_zero, add_zero] at hgi
      rw [hgi]
  · -- Case 2: `R.dec z 0 = c + (M *ᵥ z) 0 * (M *ᵥ z) 1 + (M *ᵥ z) 2`!
    let Qy (k : Fin 3) : BoolPoly m := ∑ i : Fin 3, M k i • Qg i
    let uy (k : Fin 3) : BoolPoly m := ∑ i : Fin 3, M k i • ug i
    let vy (k : Fin 3) : BoolPoly m := ∑ i : Fin 3, M k i • vg i
    let wy (k : Fin 3) : ZMod 2 := ∑ i : Fin 3, M k i * wg i
    have hQy_deg : ∀ k, (Qy k).deg ≤ 2 := fun k =>
      BoolPoly.deg_sum_le _ _ 2 fun i _ => by
        rw [BoolPoly.smul_eq_const_mul]; exact le_trans (BoolPoly.deg_mul_le _ _) (by simpa using hQdeg i)
    have huy_deg : ∀ k, (uy k).deg ≤ 1 := fun k =>
      BoolPoly.deg_sum_le _ _ 1 fun i _ => by
        rw [BoolPoly.smul_eq_const_mul]; exact le_trans (BoolPoly.deg_mul_le _ _) (by simpa using hugdeg i)
    have hvy_deg : ∀ k, (vy k).deg ≤ 1 := fun k =>
      BoolPoly.deg_sum_le _ _ 1 fun i _ => by
        rw [BoolPoly.smul_eq_const_mul]; exact le_trans (BoolPoly.deg_mul_le _ _) (by simpa using hvgdeg i)
    have hYform : ∀ (k : Fin 3) (x : Fin m → ZMod 2) (r : Fin 2 → ZMod 2),
        (M *ᵥ R.enc x r) k = (Qy k).eval x + (uy k).eval x * r 0 + (vy k).eval x * r 1 + wy k * r 0 * r 1 := by
      intro k x r
      simp only [Matrix.mulVec, dotProduct, hEnc x r, hGform, Qy, uy, vy, wy,
        BoolPoly.eval_sum, BoolPoly.smul_eq_const_mul, BoolPoly.eval_mul, BoolPoly.eval_const,
        Finset.sum_mul, mul_add, Finset.sum_add_distrib]
      congr 1; congr 1; congr 1
      · refine Finset.sum_congr rfl fun i _ => by ring
      · refine Finset.sum_congr rfl fun i _ => by ring
      · refine Finset.sum_congr rfl fun i _ => by ring
    -- For every `x`, `r ↦ ((M *ᵥ R.enc x r) 0, (M *ᵥ R.enc x r) 1)` is a BIJECTION `𝔽₂^2 → 𝔽₂^2`!
    have hproj_bij : ∀ x : Fin m → ZMod 2,
        Function.Bijective (fun r : Fin 2 → ZMod 2 => ((M *ᵥ R.enc x r) 0, (M *ᵥ R.enc x r) 1)) := by
      intro x
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp [Fintype.card_fin, ZMod.card]⟩
      intro r₁ r₂ hEq
      have h0 : (M *ᵥ R.enc x r₁) 0 = (M *ᵥ R.enc x r₂) 0 := congrArg Prod.fst hEq
      have h1 : (M *ᵥ R.enc x r₁) 1 = (M *ᵥ R.enc x r₂) 1 := congrArg Prod.snd hEq
      have hc1' := congrFun (R.correct x r₁) 0
      have hc2' := congrFun (R.correct x r₂) 0
      rw [hQuadDec] at hc1' hc2'
      have h2 : (M *ᵥ R.enc x r₁) 2 = (M *ᵥ R.enc x r₂) 2 := by
        have hcomb := hc1'.trans hc2'.symm
        rw [h0, h1] at hcomb
        exact add_left_cancel hcomb
      have hMv : M *ᵥ R.enc x r₁ = M *ᵥ R.enc x r₂ := by
        funext k; fin_cases k
        · exact h0
        · exact h1
        · exact h2
      exact (hbij x).1 (hM_bij.1 hMv)
    -- Summing over `r ∈ 𝔽₂^2` kills `wy 0 = 0` and `wy 1 = 0`!
    have hwy01 : wy 0 = 0 ∧ wy 1 = 0 := by
      let x₀ : Fin m → ZMod 2 := fun _ => 0
      have hsum_pair :
          (∑ r : Fin 2 → ZMod 2, (M *ᵥ R.enc x₀ r) 0) = 0 ∧
          (∑ r : Fin 2 → ZMod 2, (M *ᵥ R.enc x₀ r) 1) = 0 := by
        let e := Equiv.ofBijective _ (hproj_bij x₀)
        constructor
        · rw [show (∑ r : Fin 2 → ZMod 2, (M *ᵥ R.enc x₀ r) 0) =
              ∑ r : Fin 2 → ZMod 2, (e r).1 from rfl, Equiv.sum_comp e Prod.fst]
          decide
        · rw [show (∑ r : Fin 2 → ZMod 2, (M *ᵥ R.enc x₀ r) 1) =
              ∑ r : Fin 2 → ZMod 2, (e r).2 from rfl, Equiv.sum_comp e Prod.snd]
          decide
      have hsum_form : ∀ k : Fin 3, (∑ r : Fin 2 → ZMod 2, (M *ᵥ R.enc x₀ r) k) = wy k := by
        intro k
        simp_rw [hYform k x₀]
        have huniv : (Finset.univ : Finset (Fin 2 → ZMod 2)) =
            {![0, 0], ![1, 0], ![0, 1], ![1, 1]} := by decide
        rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        ring_nf; simp [show (2 : ZMod 2) = 0 by decide, show (4 : ZMod 2) = 0 by decide]
      rw [hsum_form 0] at hsum_pair
      rw [hsum_form 1] at hsum_pair
      exact hsum_pair
    -- Now for EVERY `x`, `u0*v1 + v0*u1 = 1` and our `gl2_f2_quadratic_collapse` gives `Q0*Q1 = u2*v2`!
    have hfx_eq : ∀ x : Fin m → ZMod 2,
        f x 0 = c + (uy 2).eval x * (vy 2).eval x + (Qy 2).eval x := by
      intro x
      set q0 := (Qy 0).eval x; set q1 := (Qy 1).eval x; set q2 := (Qy 2).eval x
      set u0 := (uy 0).eval x; set u1 := (uy 1).eval x; set u2 := (uy 2).eval x
      set v0 := (vy 0).eval x; set v1 := (vy 1).eval x; set v2 := (vy 2).eval x
      have hdet : u0 * v1 + v0 * u1 = 1 := by
        have hinj := (hproj_bij x).1
        have hY0 : ∀ r : Fin 2 → ZMod 2, (M *ᵥ R.enc x r) 0 = q0 + u0 * r 0 + v0 * r 1 := fun r => by
          rw [hYform 0 x r, hwy01.1]; simp [q0, u0, v0]
        have hY1 : ∀ r : Fin 2 → ZMod 2, (M *ᵥ R.enc x r) 1 = q1 + u1 * r 0 + v1 * r 1 := fun r => by
          rw [hYform 1 x r, hwy01.2]; simp [q1, u1, v1]
        have hne10 : (![1, 0] : Fin 2 → ZMod 2) ≠ ![0, 0] := by decide
        have hne01 : (![0, 1] : Fin 2 → ZMod 2) ≠ ![0, 0] := by decide
        have hne11 : (![1, 1] : Fin 2 → ZMod 2) ≠ ![0, 0] := by decide
        have h10 : ¬ (u0 = 0 ∧ u1 = 0) := by
          rintro ⟨hu0, hu1⟩
          apply hne10; apply hinj
          ext <;> simp [hY0, hY1, hu0, hu1]
        have h01 : ¬ (v0 = 0 ∧ v1 = 0) := by
          rintro ⟨hv0, hv1⟩
          apply hne01; apply hinj
          ext <;> simp [hY0, hY1, hv0, hv1]
        have h11 : ¬ (u0 + v0 = 0 ∧ u1 + v1 = 0) := by
          rintro ⟨huv0, huv1⟩
          apply hne11; apply hinj
          ext <;> simp [hY0, hY1, add_assoc, huv0, huv1]
        rcases f2_eq_zero_or_one u0 with hu0 | hu0 <;>
          rcases f2_eq_zero_or_one u1 with hu1 | hu1 <;>
          rcases f2_eq_zero_or_one v0 with hv0 | hv0 <;>
          rcases f2_eq_zero_or_one v1 with hv1 | hv1 <;>
          simp_all
      have heval_r : ∀ r : Fin 2 → ZMod 2,
          c + (q0 + u0 * r 0 + v0 * r 1) * (q1 + u1 * r 0 + v1 * r 1) +
            (q2 + u2 * r 0 + v2 * r 1 + wy 2 * r 0 * r 1) = f x 0 := by
        intro r
        have hc := congrFun (R.correct x r) 0
        rw [hQuadDec, hYform 0, hYform 1, hYform 2, hwy01.1, hwy01.2] at hc
        simpa [q0, q1, q2, u0, u1, u2, v0, v1, v2] using hc
      have h00 := heval_r ![0, 0]
      have h10 := heval_r ![1, 0]
      have h01 := heval_r ![0, 1]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, mul_one] at h00 h10 h01
      have hu_eq : q0 * u1 + q1 * u0 + u0 * u1 = u2 := by
        have h := congrArg (· + (c + q0 * q1 + q2)) (h10.trans h00.symm)
        have h2 : u0 * u1 + q0 * u1 + q1 * u0 + u2 = 0 := by
          ring_nf at h ⊢
          simpa [show (2 : ZMod 2) = 0 by decide] using h
        have h3 := congrArg (· + u2) h2
        ring_nf at h3 ⊢
        simpa [show (2 : ZMod 2) = 0 by decide] using h3
      have hv_eq : q0 * v1 + q1 * v0 + v0 * v1 = v2 := by
        have h := congrArg (· + (c + q0 * q1 + q2)) (h01.trans h00.symm)
        have h2 : v0 * v1 + q0 * v1 + q1 * v0 + v2 = 0 := by
          ring_nf at h ⊢
          simpa [show (2 : ZMod 2) = 0 by decide] using h
        have h3 := congrArg (· + v2) h2
        ring_nf at h3 ⊢
        simpa [show (2 : ZMod 2) = 0 by decide] using h3
      have hcoll := gl2_f2_quadratic_collapse q0 q1 u0 u1 v0 v1 u2 v2 hdet hu_eq hv_eq
      rw [← h00, hcoll]
    let p : BoolPoly m := BoolPoly.const c + uy 2 * vy 2 + Qy 2
    apply boolPolyOfFn_deg_le_of_eq p
    · refine le_trans (BoolPoly.deg_add_le _ _) (max_le ?_ (hQy_deg 2))
      refine le_trans (BoolPoly.deg_add_le _ _) (max_le (by simp) ?_)
      have hm := BoolPoly.deg_mul_le (uy 2) (vy 2)
      have h1 := huy_deg 2; have h2 := hvy_deg 2; omega
    · intro x
      rw [hfx_eq x]
      simp [p]

/-- **Barrier Corollary 2 (`no_deg2_perfectRandEnc_and3_le_two`):**
NO `QuadPrinter (3 + ρ) (ρ + 1)` AT ALL with `ρ ≤ 2` (EVEN WITH arbitrary `r₀ * r₁` quadratic
randomness crosstalk!) can be a `PerfectRandEnc` of `AND₃(x₀, x₁, x₂)`! -/
theorem no_deg2_perfectRandEnc_and3_le_two {ρ : ℕ} (hρ : ρ ≤ 2)
    (G : QuadPrinter (3 + ρ) (ρ + 1))
    (R : PerfectRandEnc (fun x (_ : Fin 1) => and3Fn x) ρ)
    (hEnc : ∀ x r, R.enc x r = G.eval (joinF2 x r)) : False := by
  have hx0 : ∃ x₀ : Fin 3 → ZMod 2, and3Fn x₀ = 0 := ⟨fun _ => 0, by simp [and3Fn]⟩
  have hx1 : ∃ x₁ : Fin 3 → ZMod 2, and3Fn x₁ = 1 := ⟨fun _ => 1, by simp [and3Fn]⟩
  interval_cases ρ
  · exact no_affineInRand_deg2_perfectRandEnc_and3 G
      (fun _ a b ha hb hlt => by omega) R hEnc
  · exact no_affineInRand_deg2_perfectRandEnc_and3 G
      (fun _ a b ha hb hlt => by have := a.isLt; have := b.isLt; have : a.val < b.val := hlt; omega)
      R hEnc
  · have hle := deg2_perfectRandEnc_rho2_deg_le_two G R hEnc hx0 hx1
    rw [deg_and3Fn] at hle
    omega

/-- **Concrete Degree-3 Positive Separation Witness (`and3_ik_deg3_perfectRandEnc`):**
In stark contrast to the degree-2 barriers above, our Ishai–Kushilevitz `L · M(x) · R` encoding
produces an explicit degree-`≤ 3` `PerfectRandEnc` of `AND₃` (`k = 3, ρ = 5`)! -/
theorem and3_ik_deg3_perfectRandEnc :
    ∃ R : PerfectRandEnc (fun x (_ : Fin 1) => and3Fn x) (ikRandLen 2),
      (∀ x, Function.Injective (R.enc x)) ∧
      (∀ out : Fin (ikRandLen 2 + 1),
        (boolPolyOfFn fun xr : Fin (3 + ikRandLen 2) → ZMod 2 =>
          R.enc (fstF2 xr) (sndF2 xr) out).deg ≤ 3) := by
  let bp : ParityBP 3 2 :=
    ParityBP.andBP (ParityBP.andBP (ParityBP.varBP 0) (ParityBP.varBP 1)) (ParityBP.varBP 2)
  have hbp : ∀ x : Fin 3 → ZMod 2, bp.eval x = and3Fn x := fun x => by
    simp [bp, and3Fn]
  let R : PerfectRandEnc (fun x (_ : Fin 1) => and3Fn x) (ikRandLen 2) :=
    { enc := (ikRandEnc bp).enc
      dec := (ikRandEnc bp).dec
      correct := fun x r => by
        rw [(ikRandEnc bp).correct]; funext i; fin_cases i; exact hbp x
      fiber_surj := fun x z hz => by
        apply (ikRandEnc bp).fiber_surj x z
        rw [hz]; funext i; fin_cases i; exact (hbp x).symm }
  refine ⟨R, fun x => ikRandEnc_injective_in_rand bp x, fun out => ?_⟩
  apply boolPolyOfFn_deg_le_of_eq (ikOutputPoly bp out) (ikOutputPoly_deg_le_three bp out)
  intro xr
  have hev := ikOutputPoly_eval bp out (fstF2 xr) (sndF2 xr)
  rw [joinF2_fstF2_sndF2] at hev
  exact hev


/-! ## Section 4 — Unified Wave 25B Master Capstone -/

/-- **Wave 25B Master Capstone (`wave25b_degree2_rigidity_and_ik_randEnc_master`):**
Unifies all four pillars attacking Smuggler #4 (`Avoid` → Explicit Valiant Matrix Rigidity & Hard
Formulas via Degree-2 `QuadPrinter` and Degree-3 / `NC⁰_4` Perfect Randomized Encodings):
1. **Direct Degree-2 Bilinear Valiant Rigidity (`rankQuadPrinter`):**
   Pure degree-2 `QuadPrinter` with strict stretch at `r = N / 4, s = N / 4 - 1` (`N ≥ 4`) whose
   avoided targets (and any `KikuchiAvoidCert` / `SyzygyDegDCert`) certify `IsRigidMatrix N r s`
   AND `r + s < rank`.
2. **Direct Degree-2 Tiled Linear-Stretch Rigidity (`tileRigidQuadPrinter`):**
   Pure degree-2 `QuadPrinter` with exact `4 / 3×` linear stretch (`48 k² → 64 k²` at `b = 8, r = N / 4`)
   whose avoided targets certify unconditional tile-rank-1 & 1-per-tile rigidity against up to
   `N² / 64` sparse corruptions, wired directly to `KikuchiAvoidCert` and `SyzygyDegDCert`.
3. **Exact Ishai–Kushilevitz Degree-3 & AIK '06 `NC⁰_4` Stretch-Preserving Compilation:**
   Every stretching `N`-tuple of `FormulaHittingFloor.DeMorganFormula m` (`0 < m`) compiles with
   EXACT preserved stretch `N - m` into BOTH a degree-3 `PerfectRandEnc` AND an explicit `NC⁰_4`
   `LocalPrinter _ _ 4` `PerfectRandEnc` whose avoided targets decode directly to strings avoiding
   the formula tuple.
4. **Exact `Cslib` `BoolCircuit` Tseitin `QuadPrinter` & Honest Degree-2 vs. Degree-3 Boundary:**
   Every `Cslib` `BoolCircuit m N` compiles into a stretch-preserving degree-2 Tseitin `QuadPrinter`
   matching `AvoidsRange` on zero-padded targets, while `AND₃` unconditionally separates degree-3
   `PerfectRandEnc` (`ikRandEnc`) from ALL `r`-affine degree-2 `PerfectRandEnc`s (`∀ ρ`) and ALL
   general degree-2 `PerfectRandEnc`s at `ρ ≤ 2`! -/
theorem wave25b_degree2_rigidity_and_ik_randEnc_master :
    -- (1) Direct degree-2 bilinear Valiant `(r, s)` rigidity + Kikuchi/Syzygy wiring
    (∀ (N r s : ℕ) (y : Fin (N * N) → ZMod 2),
      (rankQuadPrinter N (r + s)).Avoids y →
      IsRigidMatrix N r s (unpackF2Matrix y) ∧ r + s < (unpackF2Matrix y).rank) ∧
    (∀ N : ℕ, 4 ≤ N → 2 * N * (N / 4 + (N / 4 - 1)) < N * N) ∧
    -- (2) Direct degree-2 `4/3×`-stretch tiled rigidity (`b = 8, r = N/4`, `N²/64` sparse errors)
    (∀ k : ℕ, 1 ≤ k →
      tileRigidInputBits k 8 (2 * k) = 48 * (k * k) ∧
      (k * 8) * (k * 8) = 64 * (k * k) ∧
      ∃ y : Fin ((k * 8) * (k * 8)) → ZMod 2,
        (tileRigidQuadPrinter k 8 (2 * k)).Avoids y ∧
        IsTileRankOneRigidMatrix k 8 (2 * k) (unpackF2Matrix y) ∧
        IsTileRigidMatrix k 8 (2 * k) (unpackF2Matrix y)) ∧
    -- (3) Ishai–Kushilevitz degree-3 + AIK '06 `NC⁰_4` stretch-preserving `DeMorganFormula` compilation
    (∀ {m N S : ℕ}, 0 < m → ∀ (φ : Fin N → DeMorganFormula m),
      (∀ i, (φ i).leafSize ≤ S) →
      ∃ (ρ : ℕ)
        (R : PerfectRandEnc
          (fun (x : Fin m → ZMod 2) (i : Fin N) => boolToF2 ((φ i).eval (fun a => f2ToBool (x a))))
          ρ)
        (G : LocalPrinter (m + ρ) (ρ + N) 4),
        (ρ + N) - (m + ρ) = N - m ∧
        (∀ y : Fin (ρ + N) → Bool, G.Avoids y →
          ∀ x : Fin m → Bool,
            (fun i => (φ i).eval x) ≠ fun i => f2ToBool (R.dec (fun o => boolToF2 (y o)) i))) ∧
    -- (4) Exact `Cslib` Tseitin `QuadPrinter` + Degree-2 vs. Degree-3 `AND₃` separation
    (∀ {m N : ℕ} (C : BoolCircuit m N) (y : Fin N → ZMod 2),
      (tseitinAugmentedQuadPrinter C).Avoids (zeroPadTarget (s := C.size) y) ↔
        AvoidsRange C (fun o => f2ToBool (y o))) ∧
    (∀ {ρ : ℕ}, ρ ≤ 2 → ∀ (G : QuadPrinter (3 + ρ) (ρ + 1))
      (R : PerfectRandEnc (fun x (_ : Fin 1) => and3Fn x) ρ),
      (∀ x r, R.enc x r = G.eval (joinF2 x r)) → False) ∧
    (∃ R : PerfectRandEnc (fun x (_ : Fin 1) => and3Fn x) (ikRandLen 2),
      ∀ out : Fin (ikRandLen 2 + 1),
        (boolPolyOfFn fun xr : Fin (3 + ikRandLen 2) → ZMod 2 =>
          R.enc (fstF2 xr) (sndF2 xr) out).deg ≤ 3) := by
  refine ⟨?_, rankQuadPrinter_valiant_stretch, ?_, ?_, ?_, ?_, ?_⟩
  · intro N r s y hAv
    exact ⟨avoid_rankQuadPrinter_is_valiant_rigid y hAv, avoid_rankQuadPrinter_rank_gt y hAv⟩
  · intro k hk
    have hst := tileRigidQuadPrinter_linear_stretch_b8 k hk
    exact ⟨hst.1, hst.2.1, exists_avoid_tileRigidQuadPrinter_b8 k hk⟩
  · intro m N S hm φ hS
    obtain ⟨ρ, R, G, hst, _, hAv⟩ := formulaTuple_nc04_perfectRandEnc hm φ hS
    exact ⟨ρ, R, G, hst, hAv⟩
  · intro m N C y
    exact tseitinAugmented_zeroPad_avoid_iff C y
  · intro ρ hρ G R hEnc
    exact no_deg2_perfectRandEnc_and3_le_two hρ G R hEnc
  · obtain ⟨R, _, hdeg⟩ := and3_ik_deg3_perfectRandEnc
    exact ⟨R, hdeg⟩

end RhoFloor.Degree2RigidityAvoidFloor
