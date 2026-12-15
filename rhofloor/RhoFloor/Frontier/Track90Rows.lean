module

public import RhoFloor.Frontier.Track67Program
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

@[expose] public section
noncomputable section
namespace RhoFloor.Track90
open Track67 Finset Module Submodule

/-- Include the empty test temporarily. The outer index counts late rows. -/
def rowSum (k : ℕ) :=
  ∑ j ∈ range ((k+1)/2+1), (k-1).choose j *
    ∑ i ∈ range (k+1-2*j+1), (k+1).choose i

def rows (k : ℕ) := rowSum k - 1

def fastBinom (n i : ℕ) :=
  if i ≤ n then n.factorial / (i.factorial * (n-i).factorial) else 0

private theorem binom_eq (n i : ℕ) : fastBinom n i = n.choose i := by
  unfold fastBinom
  split
  · exact (Nat.choose_eq_factorial_div_factorial ‹_›).symm
  exact (Nat.choose_eq_zero_of_lt (by omega)).symm

def sumN (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => sumN f j + f j

private theorem sumN_eq (f : ℕ → ℕ) (n : ℕ) : (∑ i ∈ range n, f i) = sumN f n := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => rw [sum_range_succ, ih, sumN]

theorem finite_rows :
    rows 204 = 76519096524054417373482885119673105033627004048136827408380579689115201972898803730956557425365433480160854873263 ∧
    512 * rows 204 ≤ Nat.choose 512 113 ∧ 2*512 + 204 - 113 - 2 = 1113 ∧
    (2160964 : ℕ)*512 < 1113*1000000 := by
  unfold rows rowSum
  simp only [← binom_eq,sumN_eq]
  decide +kernel

private theorem tilted (n : ℕ) (b : ℝ) :
    (1+b)^n = ∑ i ∈ range (n+1), (n.choose i : ℝ)*b^i := by
  rw [add_comm,add_pow]
  simp [mul_comm]

theorem row_upper (k : ℕ) {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) :
    (rowSum k : ℝ) * b^(k+1) ≤ (1+b)^(k+1) * (1+b^2)^(k-1) := by
  rw [tilted _ b, tilted _ (b^2),mul_comm (∑ _i ∈ _, _),sum_mul]
  unfold rowSum
  push_cast
  rw [sum_mul]
  by_cases hk : 2 ≤ k
  · refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono (show (k+1)/2+1 ≤ k-1+1 by omega))
      (fun _ _ _ => by positivity))
    refine sum_le_sum fun j hj => ?_
    rw [mul_assoc, mul_assoc, sum_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (range_mono (show k+1-2*j+1 ≤ k+1+1 by omega)) (fun _ _ _ => by positivity))
    refine sum_le_sum fun i hi => ?_
    have e := pow_le_pow_of_le_one hb.le hb' (show 2*j+i ≤ k+1 from by
      simp only [mem_range] at hi hj; omega)
    rw [pow_add b (2*j),pow_mul] at e
    exact (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg ((k+1).choose i))).trans_eq (by ring)
  interval_cases k <;> norm_num [rowSum,sum_range_succ,Nat.choose] <;> nlinarith

private theorem mode (n : ℕ) {b : ℝ} (hb : 0 < b) :
    ∃ i ≤ n, (i : ℝ) ≤ (n+1:ℝ)*b/(1+b) ∧ (n+1:ℝ)*b/(1+b) ≤ i+1 ∧
      (1+b)^n ≤ (n+1:ℝ) * (n.choose i * b^i) := by
  let f (i : ℕ) : ℝ := n.choose i * b^i
  obtain ⟨i,hi,hm⟩ := exists_max_image (range (n+1)) f (nonempty_range_iff.mpr (by omega))
  have hin : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  have pos (j : ℕ) (hj : j ≤ n) : 0 < f j :=
    mul_pos (by exact_mod_cast Nat.choose_pos hj) (by positivity)
  have ratio (j : ℕ) (hj : j ≤ n) :
      f (j+1) * (j+1:ℝ) = f j * ((n:ℝ)-j) * b := by
    have he := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq n j)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hj,Nat.cast_add,Nat.cast_one] at he
    unfold f
    rw [pow_succ]
    linear_combination b^j*b * he
  refine ⟨i, hin, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)]
    cases i with
    | zero => simp; positivity
    | succ j =>
      have h := mul_le_mul_of_nonneg_right (hm j (mem_range.mpr (by omega)))
        (show 0 ≤ (j+1:ℝ) by positivity)
      rw [ratio j (by omega)] at h
      push_cast
      rw [mul_assoc (f j) _ b] at h
      have hx := le_of_mul_le_mul_left h (pos j (by omega))
      linarith
  · rw [div_le_iff₀ (by positivity)]
    have h : f (i+1) ≤ f i := by
      by_cases he : i = n
      · subst i
        simp [f]
        positivity
      exact hm _ (mem_range.mpr (by omega))
    have e := mul_le_mul_of_nonneg_right h (show 0 ≤ (i+1:ℝ) by positivity)
    rw [ratio _ hin, mul_assoc] at e
    have ht := le_of_mul_le_mul_left e (pos i hin)
    linarith
  · rw [tilted]
    simpa [f] using sum_le_card_nsmul _ _ _ hm

/-- The upper bound has only polynomial relative loss at the cubic root.
This pins the exponential rate including the shifts k+1 and k-1. -/
theorem row_lower {k : ℕ} (hk : 1 ≤ k) {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1)
    (root : 2*b^3+b^2 = 1) :
    (1+b)^(k+1) * (1+b^2)^(k-1) * b^4 ≤
      (k+2:ℝ) * k * (rowSum k : ℝ) * b^(k+1) := by
  obtain ⟨i,hi,hi₁,hi₂,hi₃⟩ := mode (k+1) hb
  obtain ⟨j,_,hj₁,hj₂,hj₃⟩ := mode (k-1) (show 0 < b^2 by positivity)
  rw [Nat.cast_sub hk,Nat.cast_one,sub_add_cancel] at hj₁ hj₂ hj₃
  push_cast at hi₁ hi₂ hi₃
  have iden : ((k:ℝ)+1+1)*b/(1+b) + 2*(k*b^2/(1+b^2)) = k + 2*b/(1+b) := by
    field_simp
    linear_combination (k:ℝ) * root
  have ha : i + 2*j ≤ k+1 := by
    have h2 : 2*b/(1+b) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
    exact_mod_cast (show (i:ℝ) + 2*j ≤ k+1 by linarith)
  have hl : k+1 ≤ i + 2*j + 4 := by
    have h2 : 0 ≤ 2*b/(1+b) := by positivity
    exact_mod_cast (show (k:ℝ)+1 ≤ i+2*j+4 by linarith)
  have hr : (k-1).choose j * (k+1).choose i ≤ rowSum k := by
    apply le_trans _ (single_le_sum (f := fun l => (k-1).choose l *
      ∑ a ∈ range (k+1-2*l+1), (k+1).choose a) (fun _ _ => Nat.zero_le _)
      (show j ∈ range ((k+1)/2+1) by rw [mem_range]; omega))
    exact Nat.mul_le_mul_left _ (single_le_sum (fun _ _ => Nat.zero_le _) (by rw [mem_range]; omega))
  have hr' : ((k-1).choose j:ℝ) * (k+1).choose i ≤ rowSum k := by exact_mod_cast hr
  have hp := pow_le_pow_of_le_one hb.le hb' hl
  apply (mul_le_mul_of_nonneg_right (mul_le_mul hi₃ hj₃ (by positivity) (by positivity))
    (show 0 ≤ b^4 by positivity)).trans
  apply le_trans _ (mul_le_mul (mul_le_mul_of_nonneg_left hr'
    (show 0 ≤ (k+2:ℝ)*k by positivity)) hp (by positivity) (by positivity))
  rw [pow_add b (i+2*j),pow_add b i,pow_mul]
  exact le_of_eq (by ring)

end RhoFloor.Track90
