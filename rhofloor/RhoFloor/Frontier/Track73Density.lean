module

public import RhoFloor.Frontier.Track73Annihilator
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Algebra.Order.Archimedean.Basic

@[expose] public section
namespace RhoFloor.Track73
open Finset

variable {m n d : ℕ}

theorem upper_volume (m d : ℕ) : volume m d ≤ (m+d).choose d := by
  rw [volume,Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_le_sum
  intro i _
  exact Nat.le_mul_of_pos_right _ (Nat.choose_pos (Nat.sub_le _ _))

theorem factorial_gap (d : ℕ) : d^d * d.factorial ≤ (2*d).factorial := by
  have h := (2*d).pow_sub_le_descFactorial d
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h
  have ha := Nat.pow_le_pow_left (show d ≤ 2*d+1-d by omega) d
  apply (Nat.mul_le_mul_right d.factorial (ha.trans h)).trans
  have he := Nat.choose_mul_factorial_mul_factorial (show d ≤ 2*d by omega)
  rw [show 2*d-d = d by omega] at he
  rw [mul_comm d.factorial,he]

theorem volume_gap (hd : 1 ≤ d) (hk : (m+2*d)^2 < d*(n+1-d)) :
    volume m (2*d) < volume n d := by
  apply (upper_volume m (2*d)).trans_lt
  have hlow : n.choose d ≤ volume n d := by
    rw [volume,sum_range_succ]; exact Nat.le_add_left _ _
  apply lt_of_lt_of_le _ hlow
  apply lt_of_mul_lt_mul_left _ (Nat.factorial_pos (2*d)).le
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  apply (Nat.descFactorial_le_pow _ _).trans_lt
  rw [pow_mul]
  apply (Nat.pow_lt_pow_left hk (by omega : d ≠ 0)).trans_le
  rw [mul_pow]
  apply (Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial n d)).trans
  rw [Nat.descFactorial_eq_factorial_mul_choose, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (factorial_gap d)

/-- A fully explicit sufficient cutoff. For fixed k the degree is independent of m. -/
theorem reciprocal_density {k : ℕ} (hk : 1 ≤ k) (hm : 20*k ≤ m) (hn : m^2 ≤ k*n) :
    volume m (2*(10*k)) < volume n (10*k) := by
  apply volume_gap (by omega)
  have h₁ := Nat.pow_le_pow_left hm 2
  have h₂ := Nat.pow_le_pow_left (show m + 2*(10*k) ≤ 2*m by omega) 2
  have h₃ := Nat.sub_add_cancel (show 10*k ≤ n+1 from by
    by_contra! h
    nlinarith [Nat.mul_le_mul_left k (show n ≤ 10*k by omega)])
  nlinarith [congrArg (k * ·) h₃]

theorem epsilon_density (ε : ℚ) (hε : 0 < ε) :
    ∃ D M : ℕ, 1 ≤ D ∧ ∀ (m n : ℕ), M ≤ m → ε * (m : ℚ)^2 ≤ n →
      ∀ G : Bits m → Bits n, Dense G → Annihilator G D := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  have hk' : 0 < (k : ℚ) := lt_trans (by positivity) hk
  have hk₀ : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hk'.ne')
  refine ⟨10*k,20*k,by omega,fun m n hm hn G hg => annihilator hg
    (reciprocal_density hk₀ hm ?_)⟩
  have h := (div_lt_iff₀ hε).mp hk
  have h' : (m : ℚ)^2 ≤ k*n := by
    linarith only [mul_le_mul_of_nonneg_left hn hk'.le,
      mul_le_mul_of_nonneg_right h.le (sq_nonneg (m : ℚ))]
  exact_mod_cast h'
