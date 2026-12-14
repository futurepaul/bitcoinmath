module

public import RhoFloor.Frontier.Track66Moments
@[expose] public section
namespace RhoFloor.Track66
open Matrix Finset
open scoped Matrix
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem reversible_pow (P : Matrix V V ℝ) (d : V → ℝ)
    (hs : ∀ i j, d i * P i j = d j * P j i) (n : ℕ) :
    ∀ i j, d i * (P^n) i j = d j * (P^n) j i := by
  induction n with
  | zero =>
    intro i j
    by_cases h : i = j <;> simp [h, Ne.symm]
  | succ n ih =>
    intro i j
    conv_lhs => rw [pow_succ', Matrix.mul_apply, Finset.mul_sum]
    conv_rhs => rw [pow_succ, Matrix.mul_apply, Finset.mul_sum]
    apply sum_congr rfl
    intro k _
    rw [← mul_assoc, hs, mul_right_comm, ih, mul_assoc]

private theorem stationary_pow (P : Matrix V V ℝ) (d : V → ℝ)
    (hs : ∀ i j, d i * P i j = d j * P j i)
    (hr : ∀ i, ∑ j, d i * P i j = d i) (n : ℕ) :
    ∀ i, ∑ j, d i * (P^n) i j = d i := by
  induction n with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    intro i
    simp only [pow_succ', Matrix.mul_apply, Finset.mul_sum]
    rw [sum_comm]
    apply Eq.trans _ (hr i)
    apply sum_congr rfl
    intro j _
    simp_rw [← mul_assoc, hs i j, mul_right_comm (d j) (P j i)]
    rw [← Finset.sum_mul, ih, hs]

private theorem reversible_square (u v a b D : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : u*a = v*b) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * D * (u*a) ≤ D^2 * (a*b) + u*v := by
  rcases hv.eq_or_lt with hv|hv
  · rw [h, ← hv, zero_mul, mul_zero]
    exact add_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg ha hb)) (mul_nonneg hu le_rfl)
  apply le_of_mul_le_mul_right _ hv
  linarith only [mul_nonneg hu (sq_nonneg (D*a-v)), congrArg (· * (D^2*a)) h]

theorem reversible_even_trace (P : Matrix V V ℝ) (d : V → ℝ)
    (hn : ∀ i j, 0 ≤ P i j) (hd : ∀ i, 0 ≤ d i) (hp : 0 < ∑ i, d i)
    (hs : ∀ i j, d i * P i j = d j * P j i)
    (hr : ∀ i, ∑ j, d i * P i j = d i) (n : ℕ) :
    1 ≤ (P^(2*n)).trace := by
  let D := ∑ i, d i
  have nn (k : ℕ) : ∀ i j, 0 ≤ (P^k) i j := by
    induction k with
    | zero => intro i j; simp [Matrix.one_apply]; split <;> norm_num
    | succ k ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      exact sum_nonneg fun l _ => mul_nonneg (ih _ _) (hn _ _)
  have ht := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ =>
    reversible_square _ _ _ _ D (hd i) (hd j) (reversible_pow P d hs n i j) (nn n _ _) (nn n _ _)
  simp only [sum_add_distrib, ← Finset.mul_sum, stationary_pow P d hs hr n,
    ← Finset.sum_mul] at ht
  rw [two_mul, pow_add, trace]
  simp only [diag_apply, Matrix.mul_apply]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  unfold D at ht
  linarith only [ht]

def degree (A : Matrix V V ℝ) (i : V) := ∑ j, A i j

def normalizeBy (d : V → ℝ) (A : Matrix V V ℝ) : Matrix V V ℝ :=
  of fun i j => (d i)⁻¹ * A i j

theorem normalized_trace (A : Matrix V V ℝ) (hn : ∀ i j, 0 ≤ A i j)
    (hs : ∀ i j, A i j = A j i) (hp : ∃ i j, 0 < A i j) (n : ℕ) :
    1 ≤ ((normalizeBy (degree A) A)^(2*n)).trace := by
  have hd (i) : 0 ≤ degree A i := sum_nonneg fun j _ => hn i j
  have he (i j) : degree A i * normalizeBy (degree A) A i j = A i j := by
    rw [normalizeBy, of_apply, ← mul_assoc]
    by_cases hz : degree A i = 0
    · have hh : A i j ≤ degree A i := single_le_sum (f := A i) (fun k _ => hn i k) (mem_univ j)
      rw [hz, zero_mul, zero_mul]
      exact le_antisymm (hn _ _) (hh.trans hz.le)
    rw [mul_inv_cancel₀ hz, one_mul]
  apply reversible_even_trace (normalizeBy (degree A) A) (degree A) (fun i j => mul_nonneg (inv_nonneg.mpr (hd _)) (hn i j))
    hd _ (by intros; rw [he,he,hs]) (by intro i; exact sum_congr rfl fun j _ => he i j)
  obtain ⟨i,j,h⟩ := hp
  exact h.trans_le ((single_le_sum (f := A i) (fun k _ => hn i k) (mem_univ j)).trans
    (single_le_sum (f := degree A) (fun k _ => hd k) (mem_univ i)))
