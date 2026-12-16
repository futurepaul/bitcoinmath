module
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.CharP.Lemmas

@[expose] public section
noncomputable section
namespace RhoFloor.Track97
open Finset Polynomial

variable {K : Type} [Field K] [CharP K 2]

theorem odd_coeff (p : K[X]) :
    derivative p = 0 ↔ ∀ i : ℕ, ¬ 2 ∣ i → p.coeff i = 0 := by
  constructor
  · intro h i hi
    cases i with
    | zero => simp at hi
    | succ i =>
      have e := congrArg (fun q : K[X] => q.coeff i) h
      simp only [coeff_derivative, coeff_zero] at e
      exact (mul_eq_zero.mp e).resolve_right (by
        rw [← Nat.cast_succ, CharP.cast_eq_zero_iff K 2]
        exact hi)
  · intro h
    ext i
    rw [coeff_derivative, coeff_zero, ← Nat.cast_succ, mul_eq_zero, CharP.cast_eq_zero_iff K 2]
    exact or_iff_not_imp_right.mpr (h _)

def upward (x : K) : K[X] := 1 + C x * X

omit [CharP K 2] in
private theorem nonzero_factor (x : K) : upward x ≠ 0 := by
  intro h
  have := congrArg (eval 0) h
  simp [upward] at this

omit [CharP K 2] in
private theorem root_test {x : K} (hx : x ≠ 0) (y : K) :
    eval (-x⁻¹) (upward y) = 0 ↔ y = x := by
  simp only [upward, eval_add, eval_one, eval_mul, eval_C, eval_X, mul_neg, ← sub_eq_add_neg]
  rw [sub_eq_zero, eq_comm, ← div_eq_mul_inv, div_eq_one_iff_eq hx]

theorem derivative_counts [Fintype K] (m : K → ℕ) :
    derivative (∏ x : K, upward x ^ m x) = 0 ↔ ∀ x : K, x ≠ 0 → 2 ∣ m x := by
  classical
  constructor
  · intro h x hx
    by_contra hn
    have hp : 0 < m x := Nat.pos_of_ne_zero (fun he => hn (he ▸ dvd_zero 2))
    let R := ∏ y ∈ univ.erase x, upward y ^ m y
    have hR : eval (-x⁻¹) R ≠ 0 := by
      unfold R
      rw [eval_prod]
      apply prod_ne_zero_iff.mpr
      intro y hy
      rw [eval_pow]
      exact pow_ne_zero _ (mt (root_test hx y).mp (mem_erase.mp hy).1)
    rw [← mul_prod_erase univ (fun y => upward y ^ m y) (mem_univ x),
      derivative_mul, derivative_pow] at h
    have hf : upward x ^ (m x - 1) *
        (C (m x : K) * derivative (upward x) * R + upward x * derivative R) = 0 := by
      calc
        _ = C (m x : K) * upward x^(m x-1) * derivative (upward x) * R +
            upward x^(m x-1+1) * derivative R := by rw [pow_succ]; ring
        _ = 0 := by rw [Nat.sub_add_cancel hp]; exact h
    have he := congrArg (eval (-x⁻¹)) ((mul_eq_zero.mp hf).resolve_left
      (pow_ne_zero _ (nonzero_factor x)))
    have hd : derivative (upward x) = C x := by simp [upward]
    have hz := (root_test hx x).mpr rfl
    simp only [hd, eval_add, eval_mul, eval_C, hz, zero_mul, add_zero, eval_zero] at he
    exact (mul_ne_zero (mul_ne_zero (mt (CharP.cast_eq_zero_iff K 2 _).mp hn) hx) hR) he
  · intro h
    rw [derivative_prod_finset]
    apply sum_eq_zero
    intro x _
    by_cases hx : x = 0
    · simp [hx, upward]
    have hz := (CharP.cast_eq_zero_iff K 2 _).mpr (h x hx)
    rw [derivative_pow, hz]
    simp

theorem even_power_sums {s : ℕ} (x : Fin s → K) (k : ℕ) :
    ∑ i, x i ^ (k*2) = (∑ i, x i ^ k)^2 := by
  rw [sum_pow_char 2]
  simp_rw [pow_mul]

theorem fill_moments {s : ℕ} (x : Fin s → K) (hs : 2 ∣ s)
    (odd : ∀ i : ℕ, i < s → ¬ 2 ∣ i → ∑ j, x j ^ i = 0) :
    ∀ i : ℕ, i < s → ∑ j, x j ^ i = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    by_cases hd : 2 ∣ i
    · obtain ⟨k,rfl⟩ := hd
      by_cases hk : k = 0
      · simp [hk, (CharP.cast_eq_zero_iff K 2 s).mpr hs]
      rw [Nat.mul_comm, even_power_sums, ih k (by omega) (by omega)]
      simp
    exact odd i hi hd

theorem vandermonde_moments {d : ℕ} (x : Fin d → K) (hx : Function.Injective x)
    (count : Fin d → ℕ)
    (moments : ∀ j : Fin d, ∑ i, x i ^ j.val * (count i : K) = 0) :
    ∀ i, 2 ∣ count i := by
  have hu : IsUnit (Matrix.vandermonde x).transpose := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, isUnit_iff_ne_zero,
      Matrix.det_vandermonde_ne_zero_iff]
    exact hx
  have hf : (Matrix.vandermonde x).transpose.mulVec (fun i => (count i:K)) =
      (Matrix.vandermonde x).transpose.mulVec 0 := by
    rw [Matrix.mulVec_zero]
    funext j
    simpa [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply] using moments j
  intro i
  exact (CharP.cast_eq_zero_iff K 2 _).mp
    (congrFun (Matrix.mulVec_injective_of_isUnit hu hf) i)

end RhoFloor.Track97
