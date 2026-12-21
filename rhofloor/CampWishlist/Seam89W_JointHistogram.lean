module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.UniqueProds.Basic
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

/-!
# Seam 89W Core Formalization (`CampWishlist.Seam89W_JointHistogram`)

**ZERO `sorry`s, ZERO custom `axiom`s, ZERO `native_decide`.**

Formally certifies the five core mathematical engines underlying the **Seam 89W** Camp-3
breakthrough (`sketches/blueprints/seam_89w_camp3_past_n52_symthr_capp_joint_residue_histograms/SEAM_REPORT.md`):

1. **Prime-Power Lifting Polynomial `J_r(Y)` (`89W` §4):**
   `liftPoly r Y` lifts any indicator congruent to `0` or `1` modulo `q` to the exact same bit
   modulo `q ^ r`, with polynomial degree `≤ 2 * r - 1` independent of `q`, certifying exact
   batch-sum counting modulo `q ^ r`.
2. **Characteristic-Free Consecutive-Interval Pascal Determinant (`89W` §4):**
   The `m × m` consecutive binomial evaluation matrix `pascalMat a m` has integer determinant `1`,
   hence is unimodular and yields unique interpolation over **every** commutative ring `R`
   (including every prime field `ZMod q` even when `m > q`).
3. **1D Multi-Characteristic Root-Counting & Prime-Count Lower Bound (`89W` §2):**
   Elementary central binomial lower bound `4^l ≤ (2l + 1) * choose (2l) l`, Kummer/Legendre
   prime-power bound `p ^ padicValNat p (choose (2l) l) ≤ 2l`, Chebyshev prime-count bound
   `choose (2l) l ≤ (2l) ^ π(2l)`, and multi-prime root-of-unity vanishing uniqueness over `ℂ`.
4. **Multivariate Laurent Substitution Kernel & Width Additivity (`89W` §2):**
   Exact integer kernel `W.mulVec m = 0 ↔ ∃ k : ℤ, m = k • v` for primitive normals `v`,
   exact Laurent substitution kernel divisibility `substHom W P = 0 ↔ (X^v - 1) ∣ P`,
   primality of `(X^v - 1)`, non-divisibility/non-associateness across distinct primitive positive
   normals, finite product divisibility `(∏ v ∈ S, (X^v - 1)) ∣ P`, and coordinate/total width
   additivity `coordWidth i (P * Q) = coordWidth i P + coordWidth i Q` for nonzero Laurent
   polynomials.
5. **Exact Rational Exponent Verification (`89W` §§1, 2, 5):**
   Exact rational identities certifying the `1 + 1/h` induction step, `7/2` (`h=1`) and `3` (`h=2`)
   gate/wire exponents, MOD fan-in `n^{1/3}` wire specialization, exact `497α/10000` box-side
   slack for all `h ≥ 1`, and inner-dimension exponent bounds `< 1`.
-/

@[expose] public section

namespace CampWishlist.Seam89W

open scoped BigOperators Pointwise

/-! ## Section 1: Prime-Power Lifting Polynomial `J_r(Y)` (`89W` §4) -/

section LiftPoly

/-- The prime-power indicator lifting polynomial evaluated at `Y` in any commutative ring `R`:
`J_r(Y) = ∑_{j=r}^{2r-1} C(2r-1, j) Y^j (1 - Y)^{2r-1-j}` (`89W` §4). -/
def liftPoly {R : Type*} [CommRing R] (r : ℕ) (Y : R) : R :=
  ∑ j ∈ Finset.Ico r (2 * r),
    (Nat.choose (2 * r - 1) j : R) * Y ^ j * (1 - Y) ^ (2 * r - 1 - j)

/-- The lifting polynomial `J_r(X)` as a formal univariate polynomial in `Polynomial R`. -/
noncomputable def liftPolynomial (R : Type*) [CommRing R] (r : ℕ) : Polynomial R :=
  ∑ j ∈ Finset.Ico r (2 * r),
    Polynomial.C (Nat.choose (2 * r - 1) j : R) *
      Polynomial.X ^ j * (1 - Polynomial.X) ^ (2 * r - 1 - j)

/-- Evaluating `liftPolynomial R r` at `Y` reproduces `liftPoly r Y`. -/
theorem eval_liftPolynomial {R : Type*} [CommRing R] (r : ℕ) (Y : R) :
    (liftPolynomial R r).eval Y = liftPoly r Y := by
  unfold liftPolynomial liftPoly
  change (Polynomial.evalRingHom Y) _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

/-- Degree bound for `J_r(X)`: `natDegree (liftPolynomial R r) ≤ 2 * r - 1`,
completely independent of the prime modulus `q`. -/
theorem natDegree_liftPolynomial_le {R : Type*} [CommRing R] (r : ℕ) :
    (liftPolynomial R r).natDegree ≤ 2 * r - 1 := by
  unfold liftPolynomial
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun j hj => ?_⟩
  have hj_lt : j < 2 * r := (Finset.mem_Ico.mp hj).2
  have h1 : (1 - Polynomial.X : Polynomial R).natDegree ≤ 1 := by
    calc (1 - Polynomial.X : Polynomial R).natDegree
        = (Polynomial.C (1 : R) - Polynomial.X).natDegree := by simp
      _ ≤ max (Polynomial.C (1 : R)).natDegree (Polynomial.X : Polynomial R).natDegree :=
          Polynomial.natDegree_sub_le _ _
      _ ≤ 1 := by simp [Polynomial.natDegree_X_le]
  calc
    (Polynomial.C (Nat.choose (2 * r - 1) j : R) *
        Polynomial.X ^ j * (1 - Polynomial.X) ^ (2 * r - 1 - j)).natDegree
      ≤ (Polynomial.C (Nat.choose (2 * r - 1) j : R) * Polynomial.X ^ j).natDegree +
          ((1 - Polynomial.X : Polynomial R) ^ (2 * r - 1 - j)).natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ ((Polynomial.C (Nat.choose (2 * r - 1) j : R)).natDegree +
          (Polynomial.X ^ j : Polynomial R).natDegree) +
          (2 * r - 1 - j) * (1 - Polynomial.X : Polynomial R).natDegree := by
        gcongr
        · exact Polynomial.natDegree_mul_le
        · exact Polynomial.natDegree_pow_le
    _ ≤ (0 + j) + (2 * r - 1 - j) * 1 := by
        gcongr
        · simp
        · exact Polynomial.natDegree_X_pow_le j
    _ = 2 * r - 1 := by omega

/-- If `q ∣ Y` in a commutative ring `R`, then `q ^ r ∣ liftPoly r Y` for every `r ≥ 1`. -/
theorem liftPoly_dvd_of_dvd {R : Type*} [CommRing R] {r : ℕ} (_hr : 1 ≤ r)
    {q Y : R} (hq : q ∣ Y) : q ^ r ∣ liftPoly r Y := by
  unfold liftPoly
  refine Finset.dvd_sum fun j hj => ?_
  have hle : r ≤ j := (Finset.mem_Ico.mp hj).1
  have hqr : q ^ r ∣ Y ^ j := (pow_dvd_pow_of_dvd hq r).trans (pow_dvd_pow Y hle)
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hqr _) _

/-- Complementary binomial expansion:
`1 - liftPoly r Y = ∑_{j=0}^{r-1} C(2r-1, j) Y^j (1 - Y)^{2r-1-j}`. -/
theorem one_sub_liftPoly_eq_sum {R : Type*} [CommRing R] {r : ℕ} (hr : 1 ≤ r) (Y : R) :
    1 - liftPoly r Y =
      ∑ j ∈ Finset.range r,
        (Nat.choose (2 * r - 1) j : R) * Y ^ j * (1 - Y) ^ (2 * r - 1 - j) := by
  have hbinom :
      (1 : R) = ∑ j ∈ Finset.range (2 * r),
        (Nat.choose (2 * r - 1) j : R) * Y ^ j * (1 - Y) ^ (2 * r - 1 - j) := by
    have hsum : (Y + (1 - Y)) ^ (2 * r - 1) = (1 : R) := by ring
    have h2r : 2 * r - 1 + 1 = 2 * r := by omega
    calc
      (1 : R) = (Y + (1 - Y)) ^ (2 * r - 1) := hsum.symm
      _ = ∑ j ∈ Finset.range (2 * r - 1 + 1),
            Y ^ j * (1 - Y) ^ (2 * r - 1 - j) * (Nat.choose (2 * r - 1) j : R) := add_pow _ _ _
      _ = ∑ j ∈ Finset.range (2 * r),
            (Nat.choose (2 * r - 1) j : R) * Y ^ j * (1 - Y) ^ (2 * r - 1 - j) := by
          rw [h2r]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
  have hsplit :
      (∑ j ∈ Finset.range (2 * r),
          (Nat.choose (2 * r - 1) j : R) * Y ^ j * (1 - Y) ^ (2 * r - 1 - j)) =
        (∑ j ∈ Finset.range r,
          (Nat.choose (2 * r - 1) j : R) * Y ^ j * (1 - Y) ^ (2 * r - 1 - j)) +
        liftPoly r Y := by
    unfold liftPoly
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : r ≤ 2 * r)]
  calc
    1 - liftPoly r Y
      = ((∑ j ∈ Finset.range r,
            (Nat.choose (2 * r - 1) j : R) * Y ^ j * (1 - Y) ^ (2 * r - 1 - j)) +
          liftPoly r Y) - liftPoly r Y := congrArg (· - liftPoly r Y) (hbinom.trans hsplit)
    _ = ∑ j ∈ Finset.range r,
          (Nat.choose (2 * r - 1) j : R) * Y ^ j * (1 - Y) ^ (2 * r - 1 - j) :=
        add_sub_cancel_right _ _

/-- If `q ∣ (1 - Y)` in a commutative ring `R`, then `q ^ r ∣ (1 - liftPoly r Y)` for every `r ≥ 1`. -/
theorem one_sub_liftPoly_dvd_of_dvd {R : Type*} [CommRing R] {r : ℕ} (hr : 1 ≤ r)
    {q Y : R} (hq : q ∣ (1 - Y)) : q ^ r ∣ (1 - liftPoly r Y) := by
  rw [one_sub_liftPoly_eq_sum hr Y]
  refine Finset.dvd_sum fun j hj => ?_
  have hlt : j < r := Finset.mem_range.mp hj
  have hle : r ≤ 2 * r - 1 - j := by omega
  have hqr : q ^ r ∣ (1 - Y) ^ (2 * r - 1 - j) :=
    (pow_dvd_pow_of_dvd hq r).trans (pow_dvd_pow (1 - Y) hle)
  exact dvd_mul_of_dvd_right hqr _

/-- Integer exact-lifting corollary: for any `Y : ℤ` congruent to `0` or `1` modulo `q`,
`liftPoly r Y ≡ (if q ∣ Y then 0 else 1) [ZMOD q ^ r]`. -/
theorem liftPoly_modEq_of_bit {r : ℕ} (hr : 1 ≤ r) (q Y : ℤ)
    (hbit : q ∣ Y ∨ q ∣ (1 - Y)) :
    liftPoly r Y ≡ (if q ∣ Y then (0 : ℤ) else 1) [ZMOD q ^ r] := by
  by_cases h0 : q ∣ Y
  · simp only [h0, ↓reduceIte, Int.modEq_zero_iff_dvd]
    exact liftPoly_dvd_of_dvd hr h0
  · simp only [h0, ↓reduceIte]
    have h1 : q ∣ (1 - Y) := hbit.resolve_left h0
    exact Int.modEq_iff_dvd.mpr (one_sub_liftPoly_dvd_of_dvd hr h1)

/-- Congruence-form integer exact-lifting corollary: for any `Y : ℤ` congruent to `0` or `1`
modulo `q`, `liftPoly r Y ≡ (if q ∣ Y then 0 else 1) [ZMOD q ^ r]`. -/
theorem liftPoly_modEq_of_modEq_bit {r : ℕ} (hr : 1 ≤ r) (q Y : ℤ)
    (hbit : Y ≡ 0 [ZMOD q] ∨ Y ≡ 1 [ZMOD q]) :
    liftPoly r Y ≡ (if q ∣ Y then (0 : ℤ) else 1) [ZMOD q ^ r] := by
  refine liftPoly_modEq_of_bit hr q Y ?_
  rcases hbit with h0 | h1
  · exact Or.inl (Int.modEq_zero_iff_dvd.mp h0)
  · exact Or.inr (Int.modEq_iff_dvd.mp h1)

/-- `ZMod (q ^ r)` exact-lifting corollary for `Y : ℤ` representing a bit mod `q`. -/
theorem liftPoly_zmod_of_bit {r q : ℕ} (hr : 1 ≤ r) (Y : ℤ)
    (hbit : (q : ℤ) ∣ Y ∨ (q : ℤ) ∣ (1 - Y)) :
    ((liftPoly r Y : ℤ) : ZMod (q ^ r)) = if (q : ℤ) ∣ Y then 0 else 1 := by
  have hmod := liftPoly_modEq_of_bit hr (q : ℤ) Y hbit
  have hmod' : liftPoly r Y ≡ (if (q : ℤ) ∣ Y then (0 : ℤ) else 1) [ZMOD ((q ^ r : ℕ) : ℤ)] := by
    simpa [Nat.cast_pow] using hmod
  rw [← ZMod.intCast_eq_intCast_iff] at hmod'
  split_ifs at hmod' ⊢ <;> simpa using hmod'

/-- Exact batch-counting modulo `q ^ r`: summing `liftPoly r (f x)` over any finite batch `s`
gives the number of `1`-bits modulo `q ^ r`. -/
theorem sum_liftPoly_modEq_card {α : Type*} (s : Finset α) {r : ℕ} (hr : 1 ≤ r)
    (q : ℤ) (f : α → ℤ) (hbit : ∀ x ∈ s, q ∣ f x ∨ q ∣ (1 - f x)) :
    (∑ x ∈ s, liftPoly r (f x)) ≡ ((s.filter (fun x => ¬ q ∣ f x)).card : ℤ) [ZMOD q ^ r] := by
  classical
  have hcard :
      ((s.filter (fun x => ¬ q ∣ f x)).card : ℤ) =
        ∑ x ∈ s, (if q ∣ f x then (0 : ℤ) else 1) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  rw [hcard, Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun x hx => ?_
  exact Int.modEq_iff_dvd.mp (liftPoly_modEq_of_bit hr q (f x) (hbit x hx))

/-- Exact integer recovery of batch counts from the least nonnegative residue modulo `q ^ r`
whenever `s.card < q ^ r` (e.g. `r = b + 1` for a `b`-bit batch and any prime `q ≥ 2`). -/
theorem sum_liftPoly_mod_eq_card {α : Type*} (s : Finset α) {r q : ℕ} (hr : 1 ≤ r)
    (f : α → ℤ) (hbit : ∀ x ∈ s, (q : ℤ) ∣ f x ∨ (q : ℤ) ∣ (1 - f x))
    (hcard : s.card < q ^ r) :
    (∑ x ∈ s, liftPoly r (f x)) % ((q ^ r : ℕ) : ℤ) =
      ((s.filter (fun x => ¬ (q : ℤ) ∣ f x)).card : ℤ) := by
  classical
  have hmod := sum_liftPoly_modEq_card s hr (q : ℤ) f hbit
  have hmod' :
      (∑ x ∈ s, liftPoly r (f x)) ≡
        ((s.filter (fun x => ¬ (q : ℤ) ∣ f x)).card : ℤ) [ZMOD ((q ^ r : ℕ) : ℤ)] := by
    simpa [Nat.cast_pow] using hmod
  rw [Int.ModEq] at hmod'
  rw [hmod']
  have hlt : (s.filter (fun x => ¬ (q : ℤ) ∣ f x)).card < q ^ r :=
    lt_of_le_of_lt (Finset.card_filter_le _ _) hcard
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hlt)

end LiftPoly

/-! ## Section 2: Characteristic-Free Consecutive-Interval Pascal Determinant (`89W` §4) -/

section PascalDeterminant

/-- The `m × m` consecutive-interval binomial evaluation matrix with `(i, j)` entry
`C(a + i, j)` over `ℤ` (`89W` §4 line 84). -/
def pascalMat (a m : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  fun i j => (Nat.choose (a + i.val) j.val : ℤ)

/-- Unit lower-bidiagonal row-differencing matrix: row `0` is unchanged and row `i + 1`
becomes `row (i + 1) - row i`. -/
private def rowDiffMat (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
  fun i k => if i = k then 1 else if i.val = k.val + 1 then -1 else 0

private lemma rowDiffMat_isLowerTriangular (m : ℕ) :
    (rowDiffMat m).IsLowerTriangular := by
  intro i k hik
  unfold rowDiffMat
  have hne : i ≠ k := ne_of_lt hik
  have hne1 : i.val ≠ k.val + 1 := by
    have : i.val < k.val := hik
    omega
  simp [hne, hne1]

private lemma det_rowDiffMat (m : ℕ) : (rowDiffMat m).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (rowDiffMat_isLowerTriangular m)]
  refine Finset.prod_eq_one fun i _ => ?_
  simp [rowDiffMat]

private lemma rowDiffMat_mul_pascalMat_zero (a m : ℕ) (j : Fin (m + 1)) :
    (rowDiffMat m * pascalMat a (m + 1)) 0 j = pascalMat a (m + 1) 0 j := by
  rw [Matrix.mul_apply]
  refine (Finset.sum_eq_single (0 : Fin (m + 1)) ?_ ?_).trans ?_
  · intro k _ hk
    have hk0 : (0 : Fin (m + 1)) ≠ k := hk.symm
    simp [rowDiffMat, hk0]
  · intro h; exact absurd (Finset.mem_univ _) h
  · simp [rowDiffMat]

private lemma rowDiffMat_mul_pascalMat_succ (a m : ℕ) (i : Fin m) (j : Fin (m + 1)) :
    (rowDiffMat m * pascalMat a (m + 1)) i.succ j =
      pascalMat a (m + 1) i.succ j - pascalMat a (m + 1) i.castSucc j := by
  rw [Matrix.mul_apply]
  have hne : i.succ ≠ i.castSucc := by
    intro h
    have := congrArg Fin.val h
    simp at this
  have hsum :
      (∑ k : Fin (m + 1), rowDiffMat m i.succ k * pascalMat a (m + 1) k j) =
        rowDiffMat m i.succ i.succ * pascalMat a (m + 1) i.succ j +
        rowDiffMat m i.succ i.castSucc * pascalMat a (m + 1) i.castSucc j := by
    rw [← Finset.sum_subset (s₁ := {i.succ, i.castSucc}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hne]
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have h1 : i.succ ≠ k := Ne.symm hk.1
      have h2 : i.val ≠ k.val := by
        intro heq
        apply hk.2
        ext
        exact heq.symm
      simp [rowDiffMat, h1, h2]
  rw [hsum]
  simp [rowDiffMat, hne, sub_eq_add_neg]

private lemma rowDiffMat_mul_pascalMat_succ_zero (a m : ℕ) (i : Fin m) :
    (rowDiffMat m * pascalMat a (m + 1)) i.succ 0 = 0 := by
  rw [rowDiffMat_mul_pascalMat_succ]
  simp [pascalMat]

private lemma rowDiffMat_mul_pascalMat_submatrix (a m : ℕ) :
    (rowDiffMat m * pascalMat a (m + 1)).submatrix Fin.succ Fin.succ = pascalMat a m := by
  ext i j
  simp only [Matrix.submatrix_apply]
  rw [rowDiffMat_mul_pascalMat_succ]
  simp only [pascalMat, Fin.val_succ, Fin.val_castSucc]
  have hadd : a + (i.val + 1) = (a + i.val) + 1 := by omega
  rw [hadd, Nat.choose_succ_succ]
  push_cast
  ring

/-- **Consecutive-Interval Pascal Determinant Theorem (`89W` §4 line 84):**
For every starting offset `a` and interval length `m`, `det (pascalMat a m) = 1` over `ℤ`. -/
theorem det_pascalMat_eq_one (a m : ℕ) : (pascalMat a m).det = 1 := by
  induction m generalizing a with
  | zero => exact Matrix.det_fin_zero
  | succ m ih =>
    have hmul : (rowDiffMat m * pascalMat a (m + 1)).det = (pascalMat a (m + 1)).det := by
      rw [Matrix.det_mul, det_rowDiffMat, one_mul]
    rw [← hmul, Matrix.det_succ_column_zero]
    rw [Fin.sum_univ_succ]
    have hrest :
        (∑ i : Fin m,
          (-1 : ℤ) ^ (i.succ : ℕ) *
            (rowDiffMat m * pascalMat a (m + 1)) i.succ 0 *
            ((rowDiffMat m * pascalMat a (m + 1)).submatrix i.succ.succAbove Fin.succ).det) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [rowDiffMat_mul_pascalMat_succ_zero]
      ring
    rw [hrest, add_zero]
    have h00 : (rowDiffMat m * pascalMat a (m + 1)) 0 0 = 1 := by
      rw [rowDiffMat_mul_pascalMat_zero]
      simp [pascalMat]
    have hsub :
        (rowDiffMat m * pascalMat a (m + 1)).submatrix (0 : Fin (m + 1)).succAbove Fin.succ =
          pascalMat a m := by
      convert rowDiffMat_mul_pascalMat_submatrix a m using 1
      ext i j
      simp [Fin.succAbove_zero]
    rw [h00, hsub, ih a]
    simp

/-- Casting `pascalMat a m` into **any** commutative ring `R` preserves determinant `1`. -/
theorem det_pascalMat_cast (R : Type*) [CommRing R] (a m : ℕ) :
    ((pascalMat a m).map (Int.castRingHom R)).det = 1 := by
  have h := RingHom.map_det (Int.castRingHom R) (pascalMat a m)
  rw [det_pascalMat_eq_one, map_one] at h
  simpa using h.symm

/-- **Characteristic-Free Unimodularity (`89W` §4 line 84):**
Over EVERY commutative ring `R` (in particular every prime field `ZMod q`, even when `m > q`),
the consecutive-interval binomial evaluation matrix has a unit determinant! -/
theorem isUnit_det_pascalMat_cast (R : Type*) [CommRing R] (a m : ℕ) :
    IsUnit (((pascalMat a m).map (Int.castRingHom R)).det) := by
  rw [det_pascalMat_cast]
  exact isUnit_one

/-- **Characteristic-Free Unique Consecutive-Interval Interpolation:**
Over EVERY commutative ring `R`, any target function `y : Fin m → R` on the consecutive
integer interval `[a, a + m - 1]` is interpolated uniquely by a linear combination of
`C(w, 0), C(w, 1), ..., C(w, m - 1)`. -/
theorem pascalMat_cast_unique_interp (R : Type*) [CommRing R] (a m : ℕ) (y : Fin m → R) :
    ∃! c : Fin m → R, ((pascalMat a m).map (Int.castRingHom R)).mulVec c = y := by
  let M : Matrix (Fin m) (Fin m) R := (pascalMat a m).map (Int.castRingHom R)
  have hunit : IsUnit M.det := isUnit_det_pascalMat_cast R a m
  refine ⟨M⁻¹.mulVec y, ?_, ?_⟩
  · change M.mulVec (M⁻¹.mulVec y) = y
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hunit, Matrix.one_mulVec]
  · intro c hc
    have h1 := congrArg (M⁻¹.mulVec) hc
    change M⁻¹.mulVec (M.mulVec c) = M⁻¹.mulVec y at h1
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hunit, Matrix.one_mulVec] at h1
    exact h1

end PascalDeterminant

/-! ## Section 3: 1D Multi-Characteristic Root-Counting & Prime-Count Lower Bound (`89W` §2) -/

section RootCountingAndPrimes

/-- Elementary central binomial lower bound (`89W` §2 line 22):
`4 ^ l ≤ (2 * l + 1) * choose (2 * l) l`. -/
theorem centralBinom_lower (l : ℕ) : 4 ^ l ≤ (2 * l + 1) * Nat.choose (2 * l) l := by
  have hpow : 4 ^ l = 2 ^ (2 * l) := by
    rw [pow_mul]
    norm_num
  rw [hpow, ← Nat.sum_range_choose (2 * l)]
  calc
    ∑ k ∈ Finset.range (2 * l + 1), Nat.choose (2 * l) k
      ≤ ∑ _k ∈ Finset.range (2 * l + 1), Nat.choose (2 * l) l := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hmid := Nat.choose_le_middle k (2 * l)
        simpa [Nat.mul_div_cancel_left l (by decide : 0 < 2)] using hmid
    _ = (2 * l + 1) * Nat.choose (2 * l) l := by
        simp [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- Legendre floor-difference bound (`89W` §2 line 22):
for every `l, d : ℕ`, `2 * (l / d) ≤ (2 * l) / d` and `(2 * l) / d - 2 * (l / d) ≤ 1`. -/
theorem floor_double_bounds (l d : ℕ) :
    2 * (l / d) ≤ (2 * l) / d ∧ (2 * l) / d - 2 * (l / d) ≤ 1 := by
  by_cases hd : d = 0
  · subst hd; simp
  · have hpos : 0 < d := Nat.pos_of_ne_zero hd
    have hmod : l % d < d := Nat.mod_lt l hpos
    have hdiv : l = d * (l / d) + l % d := (Nat.div_add_mod l d).symm
    have h2l : 2 * l = d * (2 * (l / d)) + 2 * (l % d) := by linarith
    have hq : (2 * l) / d = 2 * (l / d) + (2 * (l % d)) / d := by
      rw [h2l, Nat.mul_add_div hpos]
    have hrem : (2 * (l % d)) / d ≤ 1 := by
      rw [Nat.div_le_iff_le_mul_add_pred hpos]
      omega
    rw [hq]
    exact ⟨Nat.le_add_right _ _, by rw [Nat.add_sub_cancel_left]; exact hrem⟩

/-- **Kummer / Legendre Prime-Power Bound (`89W` §2 line 22):**
For any prime `p` and `l ≥ 1`, the exact prime-power dividing `choose (2 * l) l`
satisfies `p ^ padicValNat p (choose (2 * l) l) ≤ 2 * l`. -/
theorem centralBinom_prime_power_bound {p l : ℕ} (hp : p.Prime) (hl : 1 ≤ l) :
    p ^ padicValNat p (Nat.choose (2 * l) l) ≤ 2 * l := by
  have : Fact p.Prime := ⟨hp⟩
  have hval_le : padicValNat p (Nat.choose (2 * l) l) ≤ Nat.log p (2 * l) := by
    rw [Nat.padicValNat_def]
    rw [multiplicity_choose (by omega : l ≤ 2 * l) (Nat.lt_succ_self (Nat.log p (2 * l)))]
    calc
      ((Finset.Ico 1 (Nat.log p (2 * l) + 1)).filter fun i =>
          p ^ i ≤ l % p ^ i + (2 * l - l) % p ^ i).card
        ≤ (Finset.Ico 1 (Nat.log p (2 * l) + 1)).card := Finset.card_filter_le _ _
      _ = Nat.log p (2 * l) := by simp
  exact (Nat.pow_le_pow_right hp.pos hval_le).trans (Nat.pow_log_le_self p (by omega))

private lemma prime_le_of_dvd_factorial {p n : ℕ} (hp : p.Prime) (h : p ∣ n.factorial) :
    p ≤ n := by
  induction n with
  | zero => exact absurd h hp.not_dvd_one
  | succ n ih =>
    rw [Nat.factorial_succ] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact Nat.le_of_dvd (Nat.succ_pos n) h1
    · exact (ih h2).trans (Nat.le_succ n)

/-- **Prime-Count Upper Bound on the Central Binomial Coefficient (`89W` §2 line 22):**
`choose (2 * l) l ≤ (2 * l) ^ π(2 * l)`, where `π(2 * l)` is the number of primes in `[1, 2 * l]`. -/
theorem centralBinom_le_pow_prime_count {l : ℕ} (hl : 1 ≤ l) :
    Nat.choose (2 * l) l ≤ (2 * l) ^ ((Finset.Icc 1 (2 * l)).filter Nat.Prime).card := by
  have hne : Nat.choose (2 * l) l ≠ 0 := Nat.choose_ne_zero (by omega)
  have hfac := Nat.prod_primeFactors_pow_factorization hne
  have hsub : (Nat.choose (2 * l) l).primeFactors ⊆ (Finset.Icc 1 (2 * l)).filter Nat.Prime := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    rcases hp with ⟨hp_prime, hp_dvd, _⟩
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hp_prime.one_le, ?_⟩, hp_prime⟩
    have hdvd_fact : p ∣ (2 * l).factorial := by
      have hmul := Nat.choose_mul_factorial_mul_factorial (by omega : l ≤ 2 * l)
      refine hp_dvd.trans ?_
      exact ⟨l.factorial * (2 * l - l).factorial, by linarith⟩
    exact prime_le_of_dvd_factorial hp_prime hdvd_fact
  calc
    Nat.choose (2 * l) l
      = ∏ p ∈ (Nat.choose (2 * l) l).primeFactors, p ^ ((Nat.choose (2 * l) l).factorization p) :=
        hfac
    _ ≤ ∏ _p ∈ (Nat.choose (2 * l) l).primeFactors, (2 * l) := by
        refine Finset.prod_le_prod fun p hp => ?_
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
        rw [Nat.factorization_def _ hp_prime, ← Nat.padicValNat_def]
        exact centralBinom_prime_power_bound hp_prime hl
    _ ≤ ∏ _p ∈ (Finset.Icc 1 (2 * l)).filter Nat.Prime, (2 * l) := by
        refine Finset.prod_le_prod_of_subset_of_one_le hsub fun p _ _ => by omega
    _ = (2 * l) ^ ((Finset.Icc 1 (2 * l)).filter Nat.Prime).card := by
        simp [Finset.prod_const]

/-- **Chebyshev Prime-Count Lower Bound (`89W` §2 line 22):**
Combining `centralBinom_lower` and `centralBinom_le_pow_prime_count` yields
`4 ^ l ≤ (2 * l + 1) * (2 * l) ^ π(2 * l)`, giving `π(2 * l) = Ω(l / log l)`. -/
theorem chebyshev_prime_count_lower {l : ℕ} (hl : 1 ≤ l) :
    4 ^ l ≤ (2 * l + 1) * (2 * l) ^ ((Finset.Icc 1 (2 * l)).filter Nat.Prime).card :=
  (centralBinom_lower l).trans (Nat.mul_le_mul_left _ (centralBinom_le_pow_prime_count hl))

/-- The `q - 1` primitive `q`-th roots of unity in `ℂ` as a `Finset ℂ`. -/
private noncomputable def primRootsFinset (q : ℕ) : Finset ℂ :=
  (Finset.Ico 1 q).image (fun k : ℕ => Complex.exp (2 * Real.pi * Complex.I / (q : ℂ)) ^ k)

private lemma mem_primRootsFinset_isPrimitiveRoot {q : ℕ} (hq : q.Prime) {ζ : ℂ}
    (hζ : ζ ∈ primRootsFinset q) : IsPrimitiveRoot ζ q := by
  unfold primRootsFinset at hζ
  rw [Finset.mem_image] at hζ
  rcases hζ with ⟨k, hk, rfl⟩
  rw [Finset.mem_Ico] at hk
  have hbase : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (q : ℂ))) q :=
    Complex.isPrimitiveRoot_exp q hq.ne_zero
  have hcop : k.Coprime q := by
    rw [Nat.coprime_comm]
    exact hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk.1 hk.2)
  exact hbase.pow_of_coprime k hcop

private lemma card_primRootsFinset {q : ℕ} (hq : q.Prime) :
    (primRootsFinset q).card = q - 1 := by
  unfold primRootsFinset
  have hbase : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (q : ℂ))) q :=
    Complex.isPrimitiveRoot_exp q hq.ne_zero
  rw [Finset.card_image_of_injOn]
  · simp
  · intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_Ico] at ha hb
    exact hbase.injOn_pow
      (Finset.mem_coe.mpr (Finset.mem_range.mpr ha.2))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr hb.2)) hab

private lemma one_not_mem_primRootsFinset {q : ℕ} (hq : q.Prime) :
    (1 : ℂ) ∉ primRootsFinset q := by
  intro h1
  have hprim := mem_primRootsFinset_isPrimitiveRoot hq h1
  have hq1 : q = 1 := hprim.unique IsPrimitiveRoot.one
  exact hq.ne_one hq1

private lemma disjoint_primRootsFinset {q₁ q₂ : ℕ} (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (hne : q₁ ≠ q₂) : Disjoint (primRootsFinset q₁) (primRootsFinset q₂) := by
  rw [Finset.disjoint_left]
  intro ζ h1 h2
  have hp1 := mem_primRootsFinset_isPrimitiveRoot hq₁ h1
  have hp2 := mem_primRootsFinset_isPrimitiveRoot hq₂ h2
  exact hne (hp1.unique hp2)

/-- **1D Multi-Characteristic Root-Counting Uniqueness (`89W` §2 line 22):**
If `P : Polynomial ℂ` vanishes on all primitive `q`-th roots of unity for every prime `q ∈ S`,
and `P.natDegree < ∑ q ∈ S, (q - 1)`, then `P = 0`. -/
theorem poly_eq_zero_of_vanishes_on_prime_roots {S : Finset ℕ}
    (hS : ∀ q ∈ S, Nat.Prime q) {P : Polynomial ℂ}
    (hvan : ∀ q ∈ S, ∀ ζ : ℂ, IsPrimitiveRoot ζ q → P.eval ζ = 0)
    (hdeg : P.natDegree < ∑ q ∈ S, (q - 1)) : P = 0 := by
  classical
  by_contra hP
  let R : Finset ℂ := S.biUnion primRootsFinset
  have hcardR : R.card = ∑ q ∈ S, (q - 1) := by
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun q hq => card_primRootsFinset (hS q hq)
    · intro q₁ hq₁ q₂ hq₂ hne
      exact disjoint_primRootsFinset (hS q₁ hq₁) (hS q₂ hq₂) hne
  have hsub : R.val ⊆ P.roots := by
    intro ζ hζ
    rw [Polynomial.mem_roots hP, Polynomial.IsRoot.def]
    have hζ' : ζ ∈ R := hζ
    rw [Finset.mem_biUnion] at hζ'
    rcases hζ' with ⟨q, hqS, hζq⟩
    exact hvan q hqS ζ (mem_primRootsFinset_isPrimitiveRoot (hS q hqS) hζq)
  have hle : R.card ≤ P.natDegree := Polynomial.card_le_degree_of_subset_roots hsub
  omega

/-- **1D Multi-Characteristic Root-Counting Uniqueness with `P(1) = 0` (`89W` §2 line 22):**
If `P : Polynomial ℂ` vanishes at `1` and on all primitive `q`-th roots of unity for every prime
`q ∈ S`, and `P.natDegree < 1 + ∑ q ∈ S, (q - 1)`, then `P = 0`. -/
theorem poly_eq_zero_of_vanishes_on_one_and_prime_roots {S : Finset ℕ}
    (hS : ∀ q ∈ S, Nat.Prime q) {P : Polynomial ℂ}
    (h1 : P.eval 1 = 0)
    (hvan : ∀ q ∈ S, ∀ ζ : ℂ, IsPrimitiveRoot ζ q → P.eval ζ = 0)
    (hdeg : P.natDegree < 1 + ∑ q ∈ S, (q - 1)) : P = 0 := by
  classical
  by_contra hP
  let R : Finset ℂ := S.biUnion primRootsFinset
  have h1not : (1 : ℂ) ∉ R := by
    simp only [R, Finset.mem_biUnion, not_exists, not_and]
    intro q hqS
    exact one_not_mem_primRootsFinset (hS q hqS)
  let R' : Finset ℂ := insert 1 R
  have hcardR' : R'.card = 1 + ∑ q ∈ S, (q - 1) := by
    rw [Finset.card_insert_of_notMem h1not, Finset.card_biUnion]
    · rw [add_comm]
      congr 1
      exact Finset.sum_congr rfl fun q hq => card_primRootsFinset (hS q hq)
    · intro q₁ hq₁ q₂ hq₂ hne
      exact disjoint_primRootsFinset (hS q₁ hq₁) (hS q₂ hq₂) hne
  have hsub : R'.val ⊆ P.roots := by
    intro ζ hζ
    rw [Polynomial.mem_roots hP, Polynomial.IsRoot.def]
    have hζ' : ζ ∈ R' := hζ
    rw [Finset.mem_insert] at hζ'
    rcases hζ' with rfl | hζR
    · exact h1
    · rw [Finset.mem_biUnion] at hζR
      rcases hζR with ⟨q, hqS, hζq⟩
      exact hvan q hqS ζ (mem_primRootsFinset_isPrimitiveRoot (hS q hqS) hζq)
  have hle : R'.card ≤ P.natDegree := Polynomial.card_le_degree_of_subset_roots hsub
  omega

/-- **1D Full-Grid Vanishing Uniqueness (`89W` §2 line 22):**
If `S` is a nonempty finite set of primes and `P : Polynomial ℂ` vanishes on every `q`-th root
of unity (`ζ ^ q = 1`) for all `q ∈ S`, with `P.natDegree < 1 + ∑ q ∈ S, (q - 1)`, then `P = 0`. -/
theorem poly_eq_zero_of_vanishes_on_all_prime_roots {S : Finset ℕ}
    (hSne : S.Nonempty) (hS : ∀ q ∈ S, Nat.Prime q) {P : Polynomial ℂ}
    (hvan : ∀ q ∈ S, ∀ ζ : ℂ, ζ ^ q = 1 → P.eval ζ = 0)
    (hdeg : P.natDegree < 1 + ∑ q ∈ S, (q - 1)) : P = 0 := by
  rcases hSne with ⟨q0, hq0⟩
  have h1 : P.eval 1 = 0 := hvan q0 hq0 1 (one_pow q0)
  exact poly_eq_zero_of_vanishes_on_one_and_prime_roots hS h1
    (fun q hq ζ hprim => hvan q hq ζ hprim.pow_eq_one) hdeg

end RootCountingAndPrimes

/-! ## Section 4: Multivariate Laurent Substitution Kernel & Width Additivity (`89W` §2) -/

section LaurentSubstitutionAndWidth

/-- **Exact Integer Kernel Theorem (`89W` §2 lines 26–28):**
If `v : Fin h → ℤ` is primitive (witnessed by `∑ i, u i * v i = 1`) and `W : Matrix ι (Fin h) ℤ`
has rational nullspace `ℚ • v`, then its exact integer nullspace is `ℤ • v`. -/
theorem exact_int_kernel_of_rat_kernel {ι : Type*} {h : ℕ}
    (W : Matrix ι (Fin h) ℤ) (v u : Fin h → ℤ)
    (hprim : ∑ i : Fin h, u i * v i = 1)
    (hKer : ∀ m : Fin h → ℚ,
      (W.map (Int.castRingHom ℚ)).mulVec m = 0 ↔ ∃ c : ℚ, m = c • (fun i => (v i : ℚ))) :
    ∀ m : Fin h → ℤ, W.mulVec m = 0 ↔ ∃ k : ℤ, m = k • v := by
  intro m
  constructor
  · intro hm
    have hmQ : (W.map (Int.castRingHom ℚ)).mulVec (fun i => (m i : ℚ)) = 0 := by
      ext r
      have hmr : (W.mulVec m) r = 0 := congrFun hm r
      have hcast : (((W.mulVec m) r : ℤ) : ℚ) = 0 := by simp [hmr]
      simpa [Matrix.mulVec, dotProduct] using hcast
    obtain ⟨c, hc⟩ := (hKer (fun i => (m i : ℚ))).mp hmQ
    let k : ℤ := ∑ i : Fin h, u i * m i
    have hck : (k : ℚ) = c := by
      have hsum :
          (∑ i : Fin h, (u i : ℚ) * (m i : ℚ)) =
            c * (∑ i : Fin h, (u i : ℚ) * (v i : ℚ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hci : (m i : ℚ) = c * (v i : ℚ) := congrFun hc i
        rw [hci]
        ring
      have hprimQ : (∑ i : Fin h, (u i : ℚ) * (v i : ℚ)) = 1 := by
        exact_mod_cast hprim
      have hkQ : (k : ℚ) = ∑ i : Fin h, (u i : ℚ) * (m i : ℚ) := by
        simp [k]
      rw [hkQ, hsum, hprimQ, mul_one]
    refine ⟨k, ?_⟩
    ext i
    have hci : (m i : ℚ) = c * (v i : ℚ) := congrFun hc i
    rw [← hck] at hci
    have hci' : (m i : ℚ) = ((k * v i : ℤ) : ℚ) := by simpa using hci
    exact Int.cast_injective hci'
  · rintro ⟨k, rfl⟩
    have hmQ : (W.map (Int.castRingHom ℚ)).mulVec (fun i => ((k • v) i : ℚ)) = 0 := by
      refine (hKer _).mpr ⟨(k : ℚ), ?_⟩
      ext i
      simp
    ext r
    have hmrQ : ((W.map (Int.castRingHom ℚ)).mulVec (fun i => ((k • v) i : ℚ))) r = 0 :=
      congrFun hmQ r
    have hcast : (((W.mulVec (k • v)) r : ℤ) : ℚ) = 0 := by
      simpa [Matrix.mulVec, dotProduct] using hmrQ
    exact Int.cast_eq_zero.mp hcast

/-- Specialization of `exact_int_kernel_of_rat_kernel` to the `(h - 1) × h` orthogonal matrix
of `89W` §2 lines 26–28. -/
theorem exact_int_kernel_hyperplane {h : ℕ}
    (W : Matrix (Fin (h - 1)) (Fin h) ℤ) (v u : Fin h → ℤ)
    (hprim : ∑ i : Fin h, u i * v i = 1)
    (hKer : ∀ m : Fin h → ℚ,
      (W.map (Int.castRingHom ℚ)).mulVec m = 0 ↔ ∃ c : ℚ, m = c • (fun i => (v i : ℚ))) :
    ∀ m : Fin h → ℤ, W.mulVec m = 0 ↔ ∃ k : ℤ, m = k • v :=
  exact_int_kernel_of_rat_kernel W v u hprim hKer

/-- Exponent substitution additive homomorphism `m ↦ W.mulVec m`. -/
def mulVecAddHom {ι : Type*} {h : ℕ} (W : Matrix ι (Fin h) ℤ) :
    (Fin h → ℤ) →+ (ι → ℤ) where
  toFun := W.mulVec
  map_zero' := Matrix.mulVec_zero W
  map_add' := Matrix.mulVec_add W

/-- The Laurent substitution ring homomorphism `K[ℤ^h] →+* K[ℤ^ι]` induced by `m ↦ W.mulVec m`. -/
noncomputable def laurentSubstHom (K : Type*) [CommRing K] {ι : Type*} {h : ℕ}
    (W : Matrix ι (Fin h) ℤ) :
    AddMonoidAlgebra K (Fin h → ℤ) →+* AddMonoidAlgebra K (ι → ℤ) :=
  AddMonoidAlgebra.mapDomainRingHom K (mulVecAddHom W)

/-- The binomial `X^v - 1` in the `h`-variate Laurent polynomial ring `AddMonoidAlgebra K (Fin h → ℤ)`. -/
noncomputable def laurentBinom (K : Type*) [CommRing K] {h : ℕ} (v : Fin h → ℤ) :
    AddMonoidAlgebra K (Fin h → ℤ) :=
  AddMonoidAlgebra.single v 1 - AddMonoidAlgebra.single 0 1

private lemma single_zero_one_eq_one {K : Type*} [CommRing K] {h : ℕ} :
    (AddMonoidAlgebra.single (0 : Fin h → ℤ) (1 : K)) = 1 := rfl

private lemma coeff_single_val {K G : Type*} [CommRing K] [DecidableEq G]
    (a b : G) (c : K) :
    (AddMonoidAlgebra.single a c).coeff b = if a = b then c else 0 := by
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

private lemma coeff_laurentBinom_apply {K : Type*} [CommRing K] {h : ℕ}
    (v m : Fin h → ℤ) :
    (laurentBinom K v).coeff m =
      (if v = m then (1 : K) else 0) - (if (0 : Fin h → ℤ) = m then (1 : K) else 0) := by
  classical
  simp [laurentBinom, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, Finsupp.single_apply]

private lemma laurentBinom_ne_zero_of_ne_zero {K : Type*} [CommRing K] [Nontrivial K] {h : ℕ}
    {v : Fin h → ℤ} (hv : v ≠ 0) : laurentBinom K v ≠ 0 := by
  intro h0
  have hcoeff : (laurentBinom K v).coeff v = 0 := by simp [h0]
  rw [coeff_laurentBinom_apply] at hcoeff
  simp [hv.symm] at hcoeff

private lemma laurentBinom_dvd_single_zsmul_sub_one {K : Type*} [CommRing K] {h : ℕ}
    (v : Fin h → ℤ) (k : ℤ) :
    laurentBinom K v ∣ (AddMonoidAlgebra.single (k • v) (1 : K) - AddMonoidAlgebra.single 0 1) := by
  have hnat : ∀ n : ℕ,
      (AddMonoidAlgebra.single (n • v) (1 : K)) = (AddMonoidAlgebra.single v (1 : K)) ^ n := by
    intro n
    induction n with
    | zero => simp [single_zero_one_eq_one]
    | succ n ih =>
      rw [pow_succ, ← ih, AddMonoidAlgebra.single_mul_single, one_mul, succ_nsmul]
  cases k with
  | ofNat n =>
    change laurentBinom K v ∣ (AddMonoidAlgebra.single (n • v) (1 : K) - 1)
    rw [hnat n]
    have h1 : (1 : AddMonoidAlgebra K (Fin h → ℤ)) = 1 ^ n := (one_pow n).symm
    rw [h1]
    exact sub_dvd_pow_sub_pow (AddMonoidAlgebra.single v 1) 1 n
  | negSucc n =>
    let m : ℕ := n + 1
    have hneg : Int.negSucc n • v = -(m • v) := by
      ext i
      simp [m, Int.negSucc_eq]
      ring
    change laurentBinom K v ∣ (AddMonoidAlgebra.single (Int.negSucc n • v) (1 : K) - 1)
    rw [hneg]
    have hinv :
        AddMonoidAlgebra.single (-(m • v)) (1 : K) - 1 =
          (-AddMonoidAlgebra.single (-(m • v)) (1 : K)) *
            ((AddMonoidAlgebra.single v (1 : K)) ^ m - 1) := by
      rw [← hnat m]
      have hprod :
          AddMonoidAlgebra.single (-(m • v)) (1 : K) * AddMonoidAlgebra.single (m • v) (1 : K) = 1 := by
        rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, one_mul, single_zero_one_eq_one]
      calc
        AddMonoidAlgebra.single (-(m • v)) (1 : K) - 1
          = -1 + AddMonoidAlgebra.single (-(m • v)) (1 : K) := by ring
        _ = -(AddMonoidAlgebra.single (-(m • v)) (1 : K) *
              AddMonoidAlgebra.single (m • v) (1 : K)) +
              AddMonoidAlgebra.single (-(m • v)) (1 : K) := by rw [hprod]
        _ = (-AddMonoidAlgebra.single (-(m • v)) (1 : K)) *
              (AddMonoidAlgebra.single (m • v) (1 : K) - 1) := by ring
    rw [hinv]
    have hdvd : laurentBinom K v ∣ ((AddMonoidAlgebra.single v (1 : K)) ^ m - 1) := by
      have h1 : (1 : AddMonoidAlgebra K (Fin h → ℤ)) = 1 ^ m := (one_pow m).symm
      rw [h1]
      exact sub_dvd_pow_sub_pow (AddMonoidAlgebra.single v 1) 1 m
    exact dvd_mul_of_dvd_right hdvd _

private lemma laurentBinom_dvd_single_add_zsmul_sub {K : Type*} [CommRing K] {h : ℕ}
    (v m₀ : Fin h → ℤ) (k : ℤ) :
    laurentBinom K v ∣
      (AddMonoidAlgebra.single (m₀ + k • v) (1 : K) - AddMonoidAlgebra.single m₀ 1) := by
  have hfac :
      AddMonoidAlgebra.single (m₀ + k • v) (1 : K) - AddMonoidAlgebra.single m₀ 1 =
        AddMonoidAlgebra.single m₀ (1 : K) *
          (AddMonoidAlgebra.single (k • v) (1 : K) - AddMonoidAlgebra.single 0 1) := by
    rw [mul_sub, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
      add_zero, one_mul]
  rw [hfac]
  exact dvd_mul_of_dvd_right (laurentBinom_dvd_single_zsmul_sub_one v k) _

private lemma finsupp_sum_apply {α G K : Type*} [CommRing K]
    (s : Finset α) (f : α → G →₀ K) (a : G) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih => simp [Finset.sum_insert hx, Finsupp.add_apply, ih]

private lemma laurent_eq_sum_support {K : Type*} [CommRing K] {G : Type*} [AddMonoid G]
    (P : AddMonoidAlgebra K G) :
    P = ∑ m ∈ P.coeff.support, AddMonoidAlgebra.single m (P.coeff m) := by
  classical
  ext a
  rw [AddMonoidAlgebra.coeff_sum, finsupp_sum_apply]
  simp only [coeff_single_val]
  by_cases ha : a ∈ P.coeff.support
  · rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [hba]
    · intro h; exact absurd ha h
  · rw [Finset.sum_eq_zero]
    · exact Finsupp.notMem_support_iff.mp ha
    · intro b hb
      have hba : b ≠ a := fun h => ha (h ▸ hb)
      simp [hba]

private lemma laurentSubstHom_single {K : Type*} [CommRing K] {ι : Type*} {h : ℕ}
    (W : Matrix ι (Fin h) ℤ) (m : Fin h → ℤ) (c : K) :
    laurentSubstHom K W (AddMonoidAlgebra.single m c) =
      AddMonoidAlgebra.single (W.mulVec m) c := by
  simp [laurentSubstHom, mulVecAddHom]

/-- **Laurent Substitution Kernel Divisibility (`89W` §2 line 28):**
If `W.mulVec` has exact integer kernel `ℤ • v`, then a Laurent polynomial `P` lies in the
kernel of the substitution `m ↦ W.mulVec m` if and only if `(X^v - 1) ∣ P`. -/
theorem laurentSubstHom_eq_zero_iff_dvd {K : Type*} [CommRing K] {ι : Type*} {h : ℕ}
    (W : Matrix ι (Fin h) ℤ) (v : Fin h → ℤ)
    (hIntKer : ∀ m : Fin h → ℤ, W.mulVec m = 0 ↔ ∃ k : ℤ, m = k • v)
    (P : AddMonoidAlgebra K (Fin h → ℤ)) :
    laurentSubstHom K W P = 0 ↔ laurentBinom K v ∣ P := by
  classical
  constructor
  · intro hP
    rw [laurent_eq_sum_support P]
    rw [← Finset.sum_fiberwise_of_maps_to (g := W.mulVec) (t := P.coeff.support.image W.mulVec)
      (fun m hm => Finset.mem_image_of_mem W.mulVec hm)]
    refine Finset.dvd_sum fun y hy => ?_
    rcases Finset.mem_image.mp hy with ⟨m₀, _, hm₀⟩
    have hcoeff_y :
        ∑ m ∈ P.coeff.support.filter (fun m => W.mulVec m = y), P.coeff m = 0 := by
      have h0 : (laurentSubstHom K W P).coeff y = 0 := by simp [hP]
      rw [laurent_eq_sum_support P, map_sum, AddMonoidAlgebra.coeff_sum,
        finsupp_sum_apply] at h0
      simp only [laurentSubstHom_single, coeff_single_val] at h0
      rw [← Finset.sum_filter] at h0
      exact h0
    have hfiber :
        (∑ m ∈ P.coeff.support.filter (fun m => W.mulVec m = y),
            AddMonoidAlgebra.single m (P.coeff m)) =
          ∑ m ∈ P.coeff.support.filter (fun m => W.mulVec m = y),
            AddMonoidAlgebra.single (0 : Fin h → ℤ) (P.coeff m) *
              (AddMonoidAlgebra.single m (1 : K) - AddMonoidAlgebra.single m₀ 1) := by
      have hsub0 :
          (∑ m ∈ P.coeff.support.filter (fun m => W.mulVec m = y),
              AddMonoidAlgebra.single (0 : Fin h → ℤ) (P.coeff m) *
                AddMonoidAlgebra.single m₀ (1 : K)) = 0 := by
        have hfact :
            (∑ m ∈ P.coeff.support.filter (fun m => W.mulVec m = y),
                AddMonoidAlgebra.single (0 : Fin h → ℤ) (P.coeff m) *
                  AddMonoidAlgebra.single m₀ (1 : K)) =
              AddMonoidAlgebra.single m₀ (∑ m ∈ P.coeff.support.filter (fun m => W.mulVec m = y),
                P.coeff m) := by
          ext a
          rw [AddMonoidAlgebra.coeff_sum, finsupp_sum_apply]
          simp only [AddMonoidAlgebra.single_mul_single, zero_add, mul_one, coeff_single_val]
          by_cases ha : m₀ = a
          · subst ha; simp
          · simp [ha]
        rw [hfact, hcoeff_y]
        simp
      have hrewrite :
          ∀ m : Fin h → ℤ,
            AddMonoidAlgebra.single (0 : Fin h → ℤ) (P.coeff m) *
              (AddMonoidAlgebra.single m (1 : K) - AddMonoidAlgebra.single m₀ 1) =
            AddMonoidAlgebra.single m (P.coeff m) -
              AddMonoidAlgebra.single (0 : Fin h → ℤ) (P.coeff m) *
                AddMonoidAlgebra.single m₀ (1 : K) := by
        intro m
        rw [mul_sub, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
      simp_rw [hrewrite, Finset.sum_sub_distrib, hsub0, sub_zero]
    rw [hfiber]
    refine Finset.dvd_sum fun m hm => ?_
    have hmy : W.mulVec m = y := (Finset.mem_filter.mp hm).2
    have hdiff : W.mulVec (m - m₀) = 0 := by
      rw [Matrix.mulVec_sub, hmy, hm₀, sub_self]
    obtain ⟨k, hk⟩ := (hIntKer (m - m₀)).mp hdiff
    have hm_eq : m = m₀ + k • v := by
      have := congrArg (· + m₀) hk
      simpa [sub_add_cancel, add_comm] using this
    rw [hm_eq]
    exact dvd_mul_of_dvd_right (laurentBinom_dvd_single_add_zsmul_sub v m₀ k) _
  · rintro ⟨Q, rfl⟩
    have hv0 : W.mulVec v = 0 := (hIntKer v).mpr ⟨1, by simp⟩
    have hbin : laurentSubstHom K W (laurentBinom K v) = 0 := by
      simp [laurentBinom, laurentSubstHom_single, hv0, Matrix.mulVec_zero]
    rw [map_mul, hbin, zero_mul]

/-- **Primality of `X^v - 1` in the Laurent Ring (`89W` §2 line 28):**
Over any integral domain `K` (e.g., `ℚ` or `ℂ`), if `v ≠ 0` is the primitive generator of the
integer kernel of `W`, then `X^v - 1` is a prime element of `AddMonoidAlgebra K (Fin h → ℤ)`. -/
theorem prime_laurentBinom {K : Type*} [CommRing K] [IsDomain K] {ι : Type*} {h : ℕ}
    (W : Matrix ι (Fin h) ℤ) (v : Fin h → ℤ) (hv : v ≠ 0)
    (hIntKer : ∀ m : Fin h → ℤ, W.mulVec m = 0 ↔ ∃ k : ℤ, m = k • v) :
    Prime (laurentBinom K v) := by
  refine ⟨laurentBinom_ne_zero_of_ne_zero hv, ?_, ?_⟩
  · intro hunit
    have hunit' : IsUnit (laurentSubstHom K W (laurentBinom K v)) :=
      hunit.map (laurentSubstHom K W)
    have hzero : laurentSubstHom K W (laurentBinom K v) = 0 :=
      (laurentSubstHom_eq_zero_iff_dvd W v hIntKer _).mpr dvd_rfl
    rw [hzero] at hunit'
    exact not_isUnit_zero hunit'
  · intro a b hab
    have hmul : laurentSubstHom K W (a * b) = 0 :=
      (laurentSubstHom_eq_zero_iff_dvd W v hIntKer _).mpr hab
    rw [map_mul] at hmul
    rcases mul_eq_zero.mp hmul with ha | hb
    · exact Or.inl ((laurentSubstHom_eq_zero_iff_dvd W v hIntKer _).mp ha)
    · exact Or.inr ((laurentSubstHom_eq_zero_iff_dvd W v hIntKer _).mp hb)

/-- The principal ideal `(X^v - 1)` is a prime ideal in `AddMonoidAlgebra K (Fin h → ℤ)`. -/
theorem isPrime_span_laurentBinom {K : Type*} [CommRing K] [IsDomain K] {ι : Type*} {h : ℕ}
    (W : Matrix ι (Fin h) ℤ) (v : Fin h → ℤ) (hv : v ≠ 0)
    (hIntKer : ∀ m : Fin h → ℤ, W.mulVec m = 0 ↔ ∃ k : ℤ, m = k • v) :
    (Ideal.span ({laurentBinom K v} : Set (AddMonoidAlgebra K (Fin h → ℤ)))).IsPrime := by
  have hp := prime_laurentBinom (K := K) W v hv hIntKer
  exact (Ideal.span_singleton_prime hp.ne_zero).mpr hp

/-- **Non-Divisibility Across Distinct Primitive Positive Normals (`89W` §2 line 28):**
For distinct primitive positive integer normals `v₁ ≠ v₂` (`h ≥ 1`), `X^{v₁} - 1` does not
divide `X^{v₂} - 1` in the Laurent ring. -/
theorem not_dvd_laurentBinom_of_ne_primitive_pos {K : Type*} [CommRing K] [Nontrivial K]
    {ι : Type*} {h : ℕ} (hh : 1 ≤ h)
    (W₁ : Matrix ι (Fin h) ℤ) (v₁ v₂ u₂ : Fin h → ℤ)
    (hpos₁ : ∀ i, 0 < v₁ i) (hpos₂ : ∀ i, 0 < v₂ i)
    (hprim₂ : ∑ i : Fin h, u₂ i * v₂ i = 1)
    (hIntKer₁ : ∀ m : Fin h → ℤ, W₁.mulVec m = 0 ↔ ∃ k : ℤ, m = k • v₁)
    (hne : v₁ ≠ v₂) :
    ¬ (laurentBinom K v₁ ∣ laurentBinom K v₂) := by
  classical
  intro hdvd
  have hzero : laurentSubstHom K W₁ (laurentBinom K v₂) = 0 :=
    (laurentSubstHom_eq_zero_iff_dvd W₁ v₁ hIntKer₁ _).mpr hdvd
  have hWv2 : W₁.mulVec v₂ = 0 := by
    by_contra hne0
    have hcoeff : (laurentSubstHom K W₁ (laurentBinom K v₂)).coeff (W₁.mulVec v₂) = 0 := by
      simp [hzero]
    simp only [laurentBinom, map_sub, laurentSubstHom_single, Matrix.mulVec_zero,
      AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_single_val, ite_true,
      Ne.symm hne0, ite_false, sub_zero] at hcoeff
    exact one_ne_zero hcoeff
  obtain ⟨k, hk⟩ := (hIntKer₁ v₂).mp hWv2
  have hk_dvd : k ∣ (1 : ℤ) := by
    refine ⟨∑ i : Fin h, u₂ i * v₁ i, ?_⟩
    rw [Finset.mul_sum]
    have : ∑ i : Fin h, k * (u₂ i * v₁ i) = ∑ i : Fin h, u₂ i * v₂ i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hki : v₂ i = k * v₁ i := congrFun hk i
      rw [hki]
      ring
    rw [this, hprim₂]
  have i0 : Fin h := ⟨0, hh⟩
  have hk_pos : 0 < k := by
    have h1 := hpos₁ i0
    have h2 := hpos₂ i0
    have hki : v₂ i0 = k * v₁ i0 := congrFun hk i0
    nlinarith
  have hk_one : k = 1 := by
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hk_dvd) with rfl | rfl
    · rfl
    · omega
  apply hne
  rw [hk, hk_one, one_smul]

/-- Distinct primitive positive normals generate non-associate prime elements in
`AddMonoidAlgebra K (Fin h → ℤ)`. -/
theorem not_associated_laurentBinom_of_ne_primitive_pos {K : Type*} [CommRing K] [Nontrivial K]
    {ι : Type*} {h : ℕ} (hh : 1 ≤ h)
    (W₁ : Matrix ι (Fin h) ℤ) (v₁ v₂ u₂ : Fin h → ℤ)
    (hpos₁ : ∀ i, 0 < v₁ i) (hpos₂ : ∀ i, 0 < v₂ i)
    (hprim₂ : ∑ i : Fin h, u₂ i * v₂ i = 1)
    (hIntKer₁ : ∀ m : Fin h → ℤ, W₁.mulVec m = 0 ↔ ∃ k : ℤ, m = k • v₁)
    (hne : v₁ ≠ v₂) :
    ¬ Associated (laurentBinom K v₁) (laurentBinom K v₂) := fun hassoc =>
  not_dvd_laurentBinom_of_ne_primitive_pos hh W₁ v₁ v₂ u₂ hpos₁ hpos₂ hprim₂ hIntKer₁ hne
    hassoc.dvd

/-- Distinct primitive positive normals give distinct principal prime ideals `(X^v - 1)`. -/
theorem span_laurentBinom_ne_of_ne_primitive_pos {K : Type*} [CommRing K] [Nontrivial K]
    {ι : Type*} {h : ℕ} (hh : 1 ≤ h)
    (W₁ : Matrix ι (Fin h) ℤ) (v₁ v₂ u₂ : Fin h → ℤ)
    (hpos₁ : ∀ i, 0 < v₁ i) (hpos₂ : ∀ i, 0 < v₂ i)
    (hprim₂ : ∑ i : Fin h, u₂ i * v₂ i = 1)
    (hIntKer₁ : ∀ m : Fin h → ℤ, W₁.mulVec m = 0 ↔ ∃ k : ℤ, m = k • v₁)
    (hne : v₁ ≠ v₂) :
    Ideal.span ({laurentBinom K v₁} : Set (AddMonoidAlgebra K (Fin h → ℤ))) ≠
      Ideal.span ({laurentBinom K v₂} : Set (AddMonoidAlgebra K (Fin h → ℤ))) := by
  intro heq
  have hdvd : laurentBinom K v₁ ∣ laurentBinom K v₂ :=
    Ideal.mem_span_singleton.mp (heq ▸ Ideal.subset_span (Set.mem_singleton _))
  exact not_dvd_laurentBinom_of_ne_primitive_pos hh W₁ v₁ v₂ u₂ hpos₁ hpos₂ hprim₂ hIntKer₁ hne hdvd

private lemma prime_dvd_finset_prod {R α : Type*} [CommRing R] {p : R} (hp : Prime p)
    (s : Finset α) (f : α → R) (h : p ∣ ∏ a ∈ s, f a) : ∃ a ∈ s, p ∣ f a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at h
    exact absurd (isUnit_of_dvd_one h) hp.not_isUnit
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat] at h
    rcases hp.dvd_or_dvd h with ha | ht
    · exact ⟨a, Finset.mem_insert_self a t, ha⟩
    · rcases ih ht with ⟨b, hbt, hpb⟩
      exact ⟨b, Finset.mem_insert_of_mem hbt, hpb⟩

/-- **Product-of-Distinct-Binomials Divisibility (`89W` §2 line 28):**
If `P` is divisible by `X^v - 1` for every primitive positive normal `v ∈ S`, then `P` is
divisible by the product `∏ v ∈ S, (X^v - 1)`. -/
theorem finset_prod_laurentBinom_dvd {K : Type*} [CommRing K] [IsDomain K]
    {ι : Type*} {h : ℕ} (hh : 1 ≤ h)
    (S : Finset (Fin h → ℤ))
    (W : (Fin h → ℤ) → Matrix ι (Fin h) ℤ)
    (u : (Fin h → ℤ) → (Fin h → ℤ))
    (hpos : ∀ v ∈ S, ∀ i, 0 < v i)
    (hprim : ∀ v ∈ S, ∑ i : Fin h, u v i * v i = 1)
    (hIntKer : ∀ v ∈ S, ∀ m : Fin h → ℤ, (W v).mulVec m = 0 ↔ ∃ k : ℤ, m = k • v)
    {P : AddMonoidAlgebra K (Fin h → ℤ)}
    (hdvd : ∀ v ∈ S, laurentBinom K v ∣ P) :
    (∏ v ∈ S, laurentBinom K v) ∣ P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert v T hvT ih =>
    rw [Finset.prod_insert hvT]
    have hT_dvd : (∏ w ∈ T, laurentBinom K w) ∣ P :=
      ih
        (fun w hw => hpos w (Finset.mem_insert_of_mem hw))
        (fun w hw => hprim w (Finset.mem_insert_of_mem hw))
        (fun w hw => hIntKer w (Finset.mem_insert_of_mem hw))
        (fun w hw => hdvd w (Finset.mem_insert_of_mem hw))
    rcases hT_dvd with ⟨Q, hQ⟩
    have hv_ne0 : v ≠ 0 := by
      intro hv0
      have := hpos v (Finset.mem_insert_self v T) ⟨0, hh⟩
      simp [hv0] at this
    have hv_prime : Prime (laurentBinom K v) :=
      prime_laurentBinom (K := K) (W v) v hv_ne0 (hIntKer v (Finset.mem_insert_self v T))
    have hv_dvd_prodQ : laurentBinom K v ∣ (∏ w ∈ T, laurentBinom K w) * Q := by
      rw [← hQ]
      exact hdvd v (Finset.mem_insert_self v T)
    rcases hv_prime.dvd_or_dvd hv_dvd_prodQ with hv_dvd_T | hv_dvd_Q
    · exfalso
      obtain ⟨w, hwT, hv_dvd_w⟩ := prime_dvd_finset_prod hv_prime T _ hv_dvd_T
      have hvw : v ≠ w := fun h => hvT (h ▸ hwT)
      exact not_dvd_laurentBinom_of_ne_primitive_pos hh (W v) v w (u w)
        (hpos v (Finset.mem_insert_self v T))
        (hpos w (Finset.mem_insert_of_mem hwT))
        (hprim w (Finset.mem_insert_of_mem hwT))
        (hIntKer v (Finset.mem_insert_self v T))
        hvw hv_dvd_w
    · rcases hv_dvd_Q with ⟨R, rfl⟩
      exact ⟨R, by rw [hQ]; ring⟩

/-! ### Coordinate Width & Additivity on Nonzero Laurent Polynomials -/

/-- Maximum exponent in coordinate `i` among monomials in the support of `P` (0 if `P = 0`). -/
noncomputable def coordMaxDeg {K : Type*} [CommRing K] {h : ℕ}
    (i : Fin h) (P : AddMonoidAlgebra K (Fin h → ℤ)) : ℤ :=
  if hne : P.coeff.support.Nonempty then
    (P.coeff.support.image (fun m => m i)).max' (hne.image _)
  else 0

/-- Minimum exponent in coordinate `i` among monomials in the support of `P` (0 if `P = 0`). -/
noncomputable def coordMinDeg {K : Type*} [CommRing K] {h : ℕ}
    (i : Fin h) (P : AddMonoidAlgebra K (Fin h → ℤ)) : ℤ :=
  if hne : P.coeff.support.Nonempty then
    (P.coeff.support.image (fun m => m i)).min' (hne.image _)
  else 0

/-- Coordinate width `maxDeg - minDeg` of a Laurent polynomial `P` along axis `i`. -/
noncomputable def coordWidth {K : Type*} [CommRing K] {h : ℕ}
    (i : Fin h) (P : AddMonoidAlgebra K (Fin h → ℤ)) : ℤ :=
  coordMaxDeg i P - coordMinDeg i P

/-- Sum of coordinate widths across all `h` axes (`89W` §2 line 28). -/
noncomputable def totalWidth {K : Type*} [CommRing K] {h : ℕ}
    (P : AddMonoidAlgebra K (Fin h → ℤ)) : ℤ :=
  ∑ i : Fin h, coordWidth i P

private lemma support_nonempty_of_ne_zero {K : Type*} [CommRing K] {h : ℕ}
    {P : AddMonoidAlgebra K (Fin h → ℤ)} (hP : P ≠ 0) : P.coeff.support.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  apply hP
  ext m
  have : P.coeff = 0 := Finsupp.support_eq_empty.mp hemp
  simp [this]

private lemma le_coordMaxDeg_of_mem {K : Type*} [CommRing K] {h : ℕ}
    {i : Fin h} {P : AddMonoidAlgebra K (Fin h → ℤ)} {m : Fin h → ℤ}
    (hm : m ∈ P.coeff.support) : m i ≤ coordMaxDeg i P := by
  have hne : P.coeff.support.Nonempty := ⟨m, hm⟩
  simp only [coordMaxDeg, hne, ↓reduceDIte]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem (fun x : Fin h → ℤ => x i) hm)

private lemma coordMinDeg_le_of_mem {K : Type*} [CommRing K] {h : ℕ}
    {i : Fin h} {P : AddMonoidAlgebra K (Fin h → ℤ)} {m : Fin h → ℤ}
    (hm : m ∈ P.coeff.support) : coordMinDeg i P ≤ m i := by
  have hne : P.coeff.support.Nonempty := ⟨m, hm⟩
  simp only [coordMinDeg, hne, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem (fun x : Fin h → ℤ => x i) hm)

private lemma exists_mem_coordMaxDeg {K : Type*} [CommRing K] {h : ℕ}
    (i : Fin h) {P : AddMonoidAlgebra K (Fin h → ℤ)} (hP : P ≠ 0) :
    ∃ m ∈ P.coeff.support, m i = coordMaxDeg i P := by
  have hne : P.coeff.support.Nonempty := support_nonempty_of_ne_zero hP
  have hmem : (P.coeff.support.image (fun x => x i)).max' (hne.image _) ∈
      P.coeff.support.image (fun x => x i) := Finset.max'_mem _ _
  rcases Finset.mem_image.mp hmem with ⟨m, hm, hmi⟩
  exact ⟨m, hm, by simpa [coordMaxDeg, hne] using hmi⟩

private lemma exists_mem_coordMinDeg {K : Type*} [CommRing K] {h : ℕ}
    (i : Fin h) {P : AddMonoidAlgebra K (Fin h → ℤ)} (hP : P ≠ 0) :
    ∃ m ∈ P.coeff.support, m i = coordMinDeg i P := by
  have hne : P.coeff.support.Nonempty := support_nonempty_of_ne_zero hP
  have hmem : (P.coeff.support.image (fun x => x i)).min' (hne.image _) ∈
      P.coeff.support.image (fun x => x i) := Finset.min'_mem _ _
  rcases Finset.mem_image.mp hmem with ⟨m, hm, hmi⟩
  exact ⟨m, hm, by simpa [coordMinDeg, hne] using hmi⟩

/-- Coordinate width is always nonnegative. -/
theorem coordWidth_nonneg {K : Type*} [CommRing K] {h : ℕ}
    (i : Fin h) (P : AddMonoidAlgebra K (Fin h → ℤ)) : 0 ≤ coordWidth i P := by
  by_cases hP : P = 0
  · subst hP
    simp [coordWidth, coordMaxDeg, coordMinDeg]
  · obtain ⟨m, hm, _⟩ := exists_mem_coordMaxDeg i hP
    have hle : coordMinDeg i P ≤ coordMaxDeg i P :=
      (coordMinDeg_le_of_mem (i := i) hm).trans (le_coordMaxDeg_of_mem (i := i) hm)
    unfold coordWidth
    omega

/-- Total width is always nonnegative. -/
theorem totalWidth_nonneg {K : Type*} [CommRing K] {h : ℕ}
    (P : AddMonoidAlgebra K (Fin h → ℤ)) : 0 ≤ totalWidth P :=
  Finset.sum_nonneg fun i _ => coordWidth_nonneg i P

/-- **Additivity of Maximum Coordinate Degree (`89W` §2 line 28):**
Over any integral domain `K`, `coordMaxDeg i (P * Q) = coordMaxDeg i P + coordMaxDeg i Q`
for all nonzero Laurent polynomials `P, Q`. -/
theorem coordMaxDeg_mul {K : Type*} [CommRing K] [IsDomain K] {h : ℕ}
    (i : Fin h) {P Q : AddMonoidAlgebra K (Fin h → ℤ)} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    coordMaxDeg i (P * Q) = coordMaxDeg i P + coordMaxDeg i Q := by
  classical
  have hPQ : P * Q ≠ 0 := mul_ne_zero hP hQ
  have hle : coordMaxDeg i (P * Q) ≤ coordMaxDeg i P + coordMaxDeg i Q := by
    obtain ⟨c, hc, hci⟩ := exists_mem_coordMaxDeg i hPQ
    have hc_sum := AddMonoidAlgebra.support_coeff_mul_subset P Q hc
    rcases Finset.mem_add.mp hc_sum with ⟨a, ha, b, hb, rfl⟩
    rw [← hci]
    exact add_le_add (le_coordMaxDeg_of_mem ha) (le_coordMaxDeg_of_mem hb)
  have hge : coordMaxDeg i P + coordMaxDeg i Q ≤ coordMaxDeg i (P * Q) := by
    let A := P.coeff.support.filter (fun m => m i = coordMaxDeg i P)
    let B := Q.coeff.support.filter (fun m => m i = coordMaxDeg i Q)
    have hA : A.Nonempty := by
      obtain ⟨m, hm, hmi⟩ := exists_mem_coordMaxDeg i hP
      exact ⟨m, Finset.mem_filter.mpr ⟨hm, hmi⟩⟩
    have hB : B.Nonempty := by
      obtain ⟨m, hm, hmi⟩ := exists_mem_coordMaxDeg i hQ
      exact ⟨m, Finset.mem_filter.mpr ⟨hm, hmi⟩⟩
    obtain ⟨a0, ha0, b0, hb0, huniq⟩ := UniqueSums.uniqueAdd_of_nonempty hA hB
    have ha0' := Finset.mem_filter.mp ha0
    have hb0' := Finset.mem_filter.mp hb0
    have huniqFull : UniqueAdd P.coeff.support Q.coeff.support a0 b0 := by
      intro a b ha hb hab
      have hsumi : a i + b i = coordMaxDeg i P + coordMaxDeg i Q := by
        have := congrFun hab i
        simpa [Pi.add_apply, ha0'.2, hb0'.2] using this
      have hai : a i ≤ coordMaxDeg i P := le_coordMaxDeg_of_mem ha
      have hbi : b i ≤ coordMaxDeg i Q := le_coordMaxDeg_of_mem hb
      have haA : a ∈ A := Finset.mem_filter.mpr ⟨ha, by omega⟩
      have hbB : b ∈ B := Finset.mem_filter.mpr ⟨hb, by omega⟩
      exact huniq haA hbB hab
    have hcoeff : (P * Q).coeff (a0 + b0) = P.coeff a0 * Q.coeff b0 :=
      AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd huniqFull
    have hmem : a0 + b0 ∈ (P * Q).coeff.support := by
      rw [Finsupp.mem_support_iff, hcoeff]
      exact mul_ne_zero (Finsupp.mem_support_iff.mp ha0'.1) (Finsupp.mem_support_iff.mp hb0'.1)
    have hle' := le_coordMaxDeg_of_mem (i := i) hmem
    simpa [Pi.add_apply, ha0'.2, hb0'.2] using hle'
  exact le_antisymm hle hge

/-- **Additivity of Minimum Coordinate Degree (`89W` §2 line 28):**
Over any integral domain `K`, `coordMinDeg i (P * Q) = coordMinDeg i P + coordMinDeg i Q`
for all nonzero Laurent polynomials `P, Q`. -/
theorem coordMinDeg_mul {K : Type*} [CommRing K] [IsDomain K] {h : ℕ}
    (i : Fin h) {P Q : AddMonoidAlgebra K (Fin h → ℤ)} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    coordMinDeg i (P * Q) = coordMinDeg i P + coordMinDeg i Q := by
  classical
  have hPQ : P * Q ≠ 0 := mul_ne_zero hP hQ
  have hge : coordMinDeg i P + coordMinDeg i Q ≤ coordMinDeg i (P * Q) := by
    obtain ⟨c, hc, hci⟩ := exists_mem_coordMinDeg i hPQ
    have hc_sum := AddMonoidAlgebra.support_coeff_mul_subset P Q hc
    rcases Finset.mem_add.mp hc_sum with ⟨a, ha, b, hb, rfl⟩
    rw [← hci]
    exact add_le_add (coordMinDeg_le_of_mem ha) (coordMinDeg_le_of_mem hb)
  have hle : coordMinDeg i (P * Q) ≤ coordMinDeg i P + coordMinDeg i Q := by
    let A := P.coeff.support.filter (fun m => m i = coordMinDeg i P)
    let B := Q.coeff.support.filter (fun m => m i = coordMinDeg i Q)
    have hA : A.Nonempty := by
      obtain ⟨m, hm, hmi⟩ := exists_mem_coordMinDeg i hP
      exact ⟨m, Finset.mem_filter.mpr ⟨hm, hmi⟩⟩
    have hB : B.Nonempty := by
      obtain ⟨m, hm, hmi⟩ := exists_mem_coordMinDeg i hQ
      exact ⟨m, Finset.mem_filter.mpr ⟨hm, hmi⟩⟩
    obtain ⟨a0, ha0, b0, hb0, huniq⟩ := UniqueSums.uniqueAdd_of_nonempty hA hB
    have ha0' := Finset.mem_filter.mp ha0
    have hb0' := Finset.mem_filter.mp hb0
    have huniqFull : UniqueAdd P.coeff.support Q.coeff.support a0 b0 := by
      intro a b ha hb hab
      have hsumi : a i + b i = coordMinDeg i P + coordMinDeg i Q := by
        have := congrFun hab i
        simpa [Pi.add_apply, ha0'.2, hb0'.2] using this
      have hai : coordMinDeg i P ≤ a i := coordMinDeg_le_of_mem ha
      have hbi : coordMinDeg i Q ≤ b i := coordMinDeg_le_of_mem hb
      have haA : a ∈ A := Finset.mem_filter.mpr ⟨ha, by omega⟩
      have hbB : b ∈ B := Finset.mem_filter.mpr ⟨hb, by omega⟩
      exact huniq haA hbB hab
    have hcoeff : (P * Q).coeff (a0 + b0) = P.coeff a0 * Q.coeff b0 :=
      AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd huniqFull
    have hmem : a0 + b0 ∈ (P * Q).coeff.support := by
      rw [Finsupp.mem_support_iff, hcoeff]
      exact mul_ne_zero (Finsupp.mem_support_iff.mp ha0'.1) (Finsupp.mem_support_iff.mp hb0'.1)
    have hle' := coordMinDeg_le_of_mem (i := i) hmem
    simpa [Pi.add_apply, ha0'.2, hb0'.2] using hle'
  exact le_antisymm hle hge

/-- **Coordinate Width Additivity (`89W` §2 line 28):**
`coordWidth i (P * Q) = coordWidth i P + coordWidth i Q` for all nonzero Laurent polynomials. -/
theorem coordWidth_mul {K : Type*} [CommRing K] [IsDomain K] {h : ℕ}
    (i : Fin h) {P Q : AddMonoidAlgebra K (Fin h → ℤ)} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    coordWidth i (P * Q) = coordWidth i P + coordWidth i Q := by
  unfold coordWidth
  rw [coordMaxDeg_mul i hP hQ, coordMinDeg_mul i hP hQ]
  ring

/-- **Total Coordinate Width Additivity (`89W` §2 line 28):**
`totalWidth (P * Q) = totalWidth P + totalWidth Q` for all nonzero Laurent polynomials. -/
theorem totalWidth_mul {K : Type*} [CommRing K] [IsDomain K] {h : ℕ}
    {P Q : AddMonoidAlgebra K (Fin h → ℤ)} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    totalWidth (P * Q) = totalWidth P + totalWidth Q := by
  unfold totalWidth
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => coordWidth_mul i hP hQ

/-- Total width of `1` is `0`. -/
theorem totalWidth_one {K : Type*} [CommRing K] [Nontrivial K] {h : ℕ} :
    totalWidth (1 : AddMonoidAlgebra K (Fin h → ℤ)) = 0 := by
  unfold totalWidth coordWidth
  refine Finset.sum_eq_zero fun i _ => ?_
  simp [coordMaxDeg, coordMinDeg]

/-- Total width is additive over finite products of nonzero Laurent polynomials. -/
theorem totalWidth_finset_prod {K : Type*} [CommRing K] [IsDomain K] {α : Type*} {h : ℕ}
    (s : Finset α) (f : α → AddMonoidAlgebra K (Fin h → ℤ)) (hf : ∀ a ∈ s, f a ≠ 0) :
    totalWidth (∏ a ∈ s, f a) = ∑ a ∈ s, totalWidth (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [totalWidth_one]
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.sum_insert hat]
    have ha : f a ≠ 0 := hf a (Finset.mem_insert_self a t)
    have ht : ∏ b ∈ t, f b ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun b hb => hf b (Finset.mem_insert_of_mem hb)
    rw [totalWidth_mul ha ht, ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))]

/-- For any nonzero nonnegative vector `v`, the coordinate width of `X^v - 1` along axis `i`
equals `v i`. -/
theorem coordWidth_laurentBinom_of_nonneg {K : Type*} [CommRing K] [Nontrivial K] {h : ℕ}
    {v : Fin h → ℤ} (hv : v ≠ 0) (hnonneg : ∀ i, 0 ≤ v i) (i : Fin h) :
    coordWidth i (laurentBinom K v) = v i := by
  classical
  have hsupp : (laurentBinom K v).coeff.support = {v, 0} := by
    ext m
    rw [Finsupp.mem_support_iff, coeff_laurentBinom_apply, Finset.mem_insert, Finset.mem_singleton]
    by_cases hmv : m = v
    · subst hmv
      simp [hv.symm]
    · by_cases hm0 : m = 0
      · subst hm0
        simp [hv]
      · simp [Ne.symm hmv, Ne.symm hm0, hmv, hm0]
  have hne : (laurentBinom K v).coeff.support.Nonempty := by
    rw [hsupp]; exact Finset.insert_nonempty v {0}
  have himg : (laurentBinom K v).coeff.support.image (fun m => m i) = {v i, 0} := by
    rw [hsupp]
    simp [Finset.image_insert]
  have hmax : coordMaxDeg i (laurentBinom K v) = v i := by
    simp only [coordMaxDeg, hne, ↓reduceDIte]
    refine le_antisymm ?_ ?_
    · refine Finset.max'_le _ _ _ fun x hx => ?_
      rw [himg, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact le_rfl
      · exact hnonneg i
    · refine Finset.le_max' _ _ ?_
      rw [himg]
      exact Finset.mem_insert_self _ _
  have hmin : coordMinDeg i (laurentBinom K v) = 0 := by
    simp only [coordMinDeg, hne, ↓reduceDIte]
    refine le_antisymm ?_ ?_
    · refine Finset.min'_le _ _ ?_
      rw [himg]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · refine Finset.le_min' _ _ _ fun x hx => ?_
      rw [himg, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hnonneg i
      · exact le_rfl
  unfold coordWidth
  rw [hmax, hmin, sub_zero]

/-- For any nonzero nonnegative vector `v`, `totalWidth (X^v - 1) = ∑ i, v i`. -/
theorem totalWidth_laurentBinom_of_nonneg {K : Type*} [CommRing K] [Nontrivial K] {h : ℕ}
    {v : Fin h → ℤ} (hv : v ≠ 0) (hnonneg : ∀ i, 0 ≤ v i) :
    totalWidth (laurentBinom K v) = ∑ i : Fin h, v i := by
  unfold totalWidth
  exact Finset.sum_congr rfl fun i _ => coordWidth_laurentBinom_of_nonneg hv hnonneg i

/-- **Width Lower Bound from Many Primitive Positive Normals (`89W` §2 line 28):**
If a nonzero Laurent polynomial `P` is divisible by `X^v - 1` for every primitive positive normal
`v ∈ S`, then `∑ v ∈ S, ∑ i, v i ≤ totalWidth P`. -/
theorem sum_normals_le_totalWidth_of_dvd {K : Type*} [CommRing K] [IsDomain K]
    {ι : Type*} {h : ℕ} (hh : 1 ≤ h)
    (S : Finset (Fin h → ℤ))
    (W : (Fin h → ℤ) → Matrix ι (Fin h) ℤ)
    (u : (Fin h → ℤ) → (Fin h → ℤ))
    (hpos : ∀ v ∈ S, ∀ i, 0 < v i)
    (hprim : ∀ v ∈ S, ∑ i : Fin h, u v i * v i = 1)
    (hIntKer : ∀ v ∈ S, ∀ m : Fin h → ℤ, (W v).mulVec m = 0 ↔ ∃ k : ℤ, m = k • v)
    {P : AddMonoidAlgebra K (Fin h → ℤ)} (hP : P ≠ 0)
    (hdvd : ∀ v ∈ S, laurentBinom K v ∣ P) :
    ∑ v ∈ S, ∑ i : Fin h, v i ≤ totalWidth P := by
  obtain ⟨Q, hQ⟩ := finset_prod_laurentBinom_dvd hh S W u hpos hprim hIntKer hdvd
  have hprod_ne : ∏ v ∈ S, laurentBinom K v ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hQ
    exact hP hQ
  have hQ_ne : Q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hQ
    exact hP hQ
  have hfac_ne : ∀ v ∈ S, laurentBinom K v ≠ 0 := by
    intro v hv
    have hv_ne0 : v ≠ 0 := by
      intro hv0
      have := hpos v hv ⟨0, hh⟩
      simp [hv0] at this
    exact laurentBinom_ne_zero_of_ne_zero hv_ne0
  have hsum :
      totalWidth (∏ v ∈ S, laurentBinom K v) = ∑ v ∈ S, ∑ i : Fin h, v i := by
    rw [totalWidth_finset_prod S _ hfac_ne]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hv_ne0 : v ≠ 0 := by
      intro hv0
      have := hpos v hv ⟨0, hh⟩
      simp [hv0] at this
    exact totalWidth_laurentBinom_of_nonneg hv_ne0 (fun i => le_of_lt (hpos v hv i))
  rw [hQ, totalWidth_mul hprod_ne hQ_ne, hsum]
  linarith [totalWidth_nonneg Q]

/-! ### Grid-Vanishing Preservation Under Laurent Substitution (`89W` §2 line 28) -/

/-- Evaluate a multivariate Laurent polynomial `P ∈ K[ℤ^ι]` at a torus point `z : ι → Kˣ`. -/
noncomputable def evalLaurent {K ι : Type*} [Field K] [Fintype ι]
    (z : ι → Kˣ) (P : AddMonoidAlgebra K (ι → ℤ)) : K :=
  P.coeff.sum fun m c => c * ∏ j : ι, (z j : K) ^ (m j)

/-- Pullback of a torus point `z : ι → Kˣ` along an integer exponent matrix `W : Matrix ι (Fin h) ℤ`:
`(pullbackGrid W z) i = ∏ j, (z j) ^ (W j i)`. -/
def pullbackGrid {K ι : Type*} [Field K] [Fintype ι] {h : ℕ}
    (W : Matrix ι (Fin h) ℤ) (z : ι → Kˣ) : Fin h → Kˣ :=
  fun i => ∏ j : ι, (z j) ^ (W j i)

/-- Products and integer powers (including inverses) of `q`-th roots of unity remain `q`-th roots
of unity (`89W` §2 line 28). -/
theorem pullbackGrid_pow_eq_one {K ι : Type*} [Field K] [Fintype ι] {h q : ℕ}
    (W : Matrix ι (Fin h) ℤ) (z : ι → Kˣ) (hz : ∀ j : ι, z j ^ q = 1) (i : Fin h) :
    (pullbackGrid W z i) ^ q = 1 := by
  unfold pullbackGrid
  rw [← Finset.prod_pow]
  refine Finset.prod_eq_one fun j _ => ?_
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hz j, one_zpow]

private lemma evalLaurent_add {K ι : Type*} [Field K] [Fintype ι]
    (z : ι → Kˣ) (P Q : AddMonoidAlgebra K (ι → ℤ)) :
    evalLaurent z (P + Q) = evalLaurent z P + evalLaurent z Q := by
  unfold evalLaurent
  rw [AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

private lemma evalLaurent_zero {K ι : Type*} [Field K] [Fintype ι] (z : ι → Kˣ) :
    evalLaurent z (0 : AddMonoidAlgebra K (ι → ℤ)) = 0 := by
  simp [evalLaurent]

private lemma evalLaurent_finset_sum {K ι α : Type*} [Field K] [Fintype ι]
    (z : ι → Kˣ) (s : Finset α) (f : α → AddMonoidAlgebra K (ι → ℤ)) :
    evalLaurent z (∑ a ∈ s, f a) = ∑ a ∈ s, evalLaurent z (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalLaurent_zero]
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat, evalLaurent_add, ih]

private lemma evalLaurent_single {K ι : Type*} [Field K] [Fintype ι]
    (z : ι → Kˣ) (m : ι → ℤ) (c : K) :
    evalLaurent z (AddMonoidAlgebra.single m c) = c * ∏ j : ι, (z j : K) ^ (m j) := by
  unfold evalLaurent
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (zero_mul _)]

private lemma unit_zpow_sum {K α : Type*} [Field K] (u : Kˣ) (s : Finset α) (f : α → ℤ) :
    u ^ (∑ i ∈ s, f i) = ∏ i ∈ s, u ^ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.prod_insert hat, zpow_add, ih]

/-- Evaluating the substituted Laurent polynomial `laurentSubstHom K W P` at `z` equals
evaluating `P` at the pullback torus point `pullbackGrid W z`. -/
theorem evalLaurent_laurentSubstHom {K ι : Type*} [Field K] [Fintype ι] {h : ℕ}
    (W : Matrix ι (Fin h) ℤ) (z : ι → Kˣ) (P : AddMonoidAlgebra K (Fin h → ℤ)) :
    evalLaurent z (laurentSubstHom K W P) = evalLaurent (pullbackGrid W z) P := by
  conv_lhs => rw [laurent_eq_sum_support P]
  conv_rhs => rw [laurent_eq_sum_support P]
  rw [map_sum, evalLaurent_finset_sum, evalLaurent_finset_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [laurentSubstHom_single, evalLaurent_single, evalLaurent_single]
  congr 1
  have hunit :
      (∏ j : ι, (z j) ^ ((W.mulVec m) j)) = ∏ i : Fin h, (pullbackGrid W z i) ^ (m i) := by
    calc
      ∏ j : ι, (z j) ^ ((W.mulVec m) j)
        = ∏ j : ι, (z j) ^ (∑ i : Fin h, W j i * m i) := rfl
      _ = ∏ j : ι, ∏ i : Fin h, ((z j) ^ (W j i)) ^ (m i) := by
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [unit_zpow_sum]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [zpow_mul]
      _ = ∏ i : Fin h, ∏ j : ι, ((z j) ^ (W j i)) ^ (m i) := Finset.prod_comm
      _ = ∏ i : Fin h, (pullbackGrid W z i) ^ (m i) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          simp [pullbackGrid, Finset.prod_zpow]
  have hval := congrArg (Units.coeHom K) hunit
  simpa [map_prod, map_zpow] using hval

/-- **Laurent Substitution Preserves `q`-th Root-of-Unity Grid Vanishing (`89W` §2 line 28):**
If `P ∈ K[ℤ^h]` vanishes on every `q`-th root-of-unity grid point in `(Fin h → Kˣ)`, then
`laurentSubstHom K W P` vanishes on every `q`-th root-of-unity grid point in `(ι → Kˣ)`. -/
theorem laurentSubstHom_preserves_grid_vanishing {K ι : Type*} [Field K] [Fintype ι] {h q : ℕ}
    (W : Matrix ι (Fin h) ℤ) {P : AddMonoidAlgebra K (Fin h → ℤ)}
    (hvan : ∀ w : Fin h → Kˣ, (∀ i, w i ^ q = 1) → evalLaurent w P = 0)
    (z : ι → Kˣ) (hz : ∀ j, z j ^ q = 1) :
    evalLaurent z (laurentSubstHom K W P) = 0 := by
  rw [evalLaurent_laurentSubstHom]
  exact hvan (pullbackGrid W z) (pullbackGrid_pow_eq_one W z hz)

end LaurentSubstitutionAndWidth

/-! ## Section 5: Exact Rational Exponent Verification (`89W` §§1, 2, 5) -/

section ExponentVerification

/-- **Dimension-Induction Exponent Identity (`89W` §2 lines 24–28):**
For every `h ≥ 2`, adding the `L = Q^{1/(h(h-1))}` side-length blowup to the `h`-dimensional
box exponent `1 + 1/h` lands on the `(h - 1)`-dimensional induction exponent `1 + 1/(h - 1)`. -/
theorem induction_exponent_identity {h : ℕ} (hh : 2 ≤ h) :
    (1 + 1 / (h : ℚ)) + 1 / ((h : ℚ) * ((h : ℚ) - 1)) = 1 + 1 / ((h : ℚ) - 1) := by
  have hh0 : (h : ℚ) ≠ 0 := by positivity
  have hh1 : (h : ℚ) - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ (h : ℚ) := by exact_mod_cast hh
    linarith
  field_simp [hh0, hh1]
  ring

/-- Equivalent natural-subtraction form of the dimension-induction exponent identity. -/
theorem induction_exponent_identity_nat {h : ℕ} (hh : 2 ≤ h) :
    (1 + 1 / (h : ℚ)) + 1 / ((h : ℚ) * ((h - 1 : ℕ) : ℚ)) = 1 + 1 / ((h - 1 : ℕ) : ℚ) := by
  have hsub : ((h - 1 : ℕ) : ℚ) = (h : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_one]
  rw [hsub]
  exact induction_exponent_identity hh

/-- Gate-exponent specialization for `h = 1` (`89W` §1): `5/2 + 1/1 = 7/2`. -/
theorem gate_exponent_h1 : (5 / 2 : ℚ) + 1 / (1 : ℚ) = 7 / 2 := by norm_num

/-- Gate-exponent specialization for `h = 2` (`89W` §1): `5/2 + 1/2 = 3`. -/
theorem gate_exponent_h2 : (5 / 2 : ℚ) + 1 / (2 : ℚ) = 3 := by norm_num

/-- General `89W` §1 equation (1) gate/wire exponent relation with `e = (1 - λ)(2 + 1/h)`. -/
theorem wire_exponent_general (h : ℕ) (lam : ℚ) :
    (1 / 2 : ℚ) + (1 - lam) * (2 + 1 / (h : ℚ)) =
      ((5 / 2 : ℚ) + 1 / (h : ℚ)) - lam * (2 + 1 / (h : ℚ)) := by
  ring

/-- One-head wire bound with MOD fan-in `O(n^{1/3})` (`λ = 1/6`, `89W` §1 line 14):
`1/2 + (1 - 1/6)(2 + 1/1) = 3` and `2λ = 1/3`. -/
theorem wire_exponent_h1_mod_fanin_one_third :
    (1 / 2 : ℚ) + (1 - 1 / 6) * (2 + 1 / (1 : ℚ)) = 3 ∧ 2 * (1 / 6 : ℚ) = 1 / 3 := by
  norm_num

/-- **Exact Box-Side Slack Bound (`89W` §5 line 111):**
For all `h ≥ 1` and `α ≥ 0`,
`α / 4 - 3 * α / 10000 - (1 + 1 / h) * (α / 10) ≥ 497 * α / 10000`. -/
theorem box_side_slack_ge {h : ℕ} (hh : 1 ≤ h) {α : ℚ} (hα : 0 ≤ α) :
    α / 4 - 3 * α / 10000 - (1 + 1 / (h : ℚ)) * (α / 10) ≥ 497 * α / 10000 := by
  have hh1 : (1 : ℚ) ≤ (h : ℚ) := by exact_mod_cast hh
  have hinv : 1 / (h : ℚ) ≤ 1 := (div_le_one (by linarith)).mpr hh1
  nlinarith

/-- Full side-length exponent domination in `89W` §5 line 111:
`p * n^{(1-λ)(1+1/h) - α/4} ≤ Q^{1+1/h} * n^{-497α/10000}` for `p = n^{3α/10000}`
and `Q = n^{1 - λ - α/10}`, uniformly for all `h ≥ 1`, `λ`, and `α ≥ 0`. -/
theorem box_side_exponent_le {h : ℕ} (hh : 1 ≤ h) (lam : ℚ) {α : ℚ} (hα : 0 ≤ α) :
    3 * α / 10000 + (1 - lam) * (1 + 1 / (h : ℚ)) - α / 4 ≤
      (1 - lam - α / 10) * (1 + 1 / (h : ℚ)) - 497 * α / 10000 := by
  have hslack := box_side_slack_ge hh hα
  linarith

/-- First retained cap exponent identity (`89W` §5 line 116):
`((e - α/2) - (1 - λ)/h) / 2 = 1 - λ - α/4` for `e = (1 - λ)(2 + 1/h)`. -/
theorem retained_sqrt_exponent_identity (h : ℕ) (lam α : ℚ) :
    (((1 - lam) * (2 + 1 / (h : ℚ)) - α / 2) - (1 - lam) / (h : ℚ)) / 2 =
      1 - lam - α / 4 := by
  ring

/-- Inner-dimension exponent bound (`89W` §5 lines 115–116):
for any `α > 0`, the lifted histogram inner-dimension exponent `6*(3α/10000) + (1 - λ - α/10) + λ`
equals `1 - 982α/10000 < 1`, certifying `o(n)` inner log-dimension in Section 4. -/
theorem inner_dim_exponent_lt_one (lam : ℚ) {α : ℚ} (hα : 0 < α) :
    6 * (3 * α / 10000) + (1 - lam - α / 10) + lam = 1 - 982 * α / 10000 ∧
      1 - 982 * α / 10000 < 1 := by
  constructor <;> linarith

/-- Complete `89W` parameter-regime consistency check for `h ≥ 1`, `0 ≤ λ < 1`,
`0 < α < min (1 / h) (1 - λ)`: `Q`'s exponent `1 - λ - α/10` is strictly positive,
the box-side slack exceeds `0`, `1 - λ > 0`, `2 * λ ≥ 0`, and the inner-dimension
exponent `1 - 982α/10000` is strictly below `1`. -/
theorem seam89w_parameter_regime_valid {h : ℕ} (hh : 1 ≤ h) {lam α : ℚ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hα0 : 0 < α)
    (hα_lt : α < min (1 / (h : ℚ)) (1 - lam)) :
    0 ≤ 2 * lam ∧ 0 < 1 - lam ∧ 0 < 1 - lam - α / 10 ∧
      0 < α / 4 - 3 * α / 10000 - (1 + 1 / (h : ℚ)) * (α / 10) ∧
      1 - 982 * α / 10000 < 1 := by
  have hα_lam : α < 1 - lam := lt_of_lt_of_le hα_lt (min_le_right _ _)
  have hslack := box_side_slack_ge hh (le_of_lt hα0)
  refine ⟨by linarith [hlam0], sub_pos.mpr hlam1, by linarith, by linarith, by linarith⟩

end ExponentVerification

end CampWishlist.Seam89W
