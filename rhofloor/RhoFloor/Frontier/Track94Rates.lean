module

public import RhoFloor.Frontier.Track94Keys
public import RhoFloor.Frontier.Track94Matching

@[expose] public section
noncomputable section
namespace RhoFloor.Track94
open Track67 Finset
open scoped Classical

open Track72 Track87 Equiv
variable {Ω : Type} [Fintype Ω] {n s k j A : ℕ}

theorem cubic_loss (hn : 10 ≤ n) (hk : k ≤ n) (dim : 4*n^2 ≤ n.choose 3)
    {b : ℕ} (coins : 4*n^2 ≤ b) :
    (2:ℚ)^bits n 1 k * (1/2^(n.choose 3)+(2*(1/2)^(4*n^2)+3*(1/2)^b)) ≤
      6*(1/2)^(n^2/2) := by
  have size : bits n 1 k + n^2/2 ≤ 4*n^2 := by
    unfold bits
    nlinarith [Nat.mul_le_mul hk (show 2*n+k+1 ≤ 2*n+n+1 by omega),Nat.div_mul_le_self (n^2) 2]
  have a := pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 1/2) (by norm_num) dim
  rw [one_div_pow] at a
  have c := pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 1/2) (by norm_num) coins
  have h : (2:ℚ)^bits n 1 k*(1/2)^(4*n^2) ≤ (1/2)^(n^2/2) := by
    rw [one_div_pow,one_div_pow,← mul_div_assoc,mul_one,
      div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) size
  rw [← one_div_pow] at a
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℚ) ≤ 6))
  have hh : (1:ℚ)/2^(n.choose 3) ≤ (1/2)^(4*n^2) := by simpa only [one_div_pow] using a
  linarith [mul_le_mul_of_nonneg_left hh (by positivity : (0:ℚ) ≤ 2^bits n 1 k),
    mul_le_mul_of_nonneg_left c (by positivity : (0:ℚ) ≤ 2^bits n 1 k)]

theorem key_rates (law : Ω → ℚ) (P : Ω → Perm (Cube n))
    (nn : ∀ i, 0 ≤ law i) (norm : ∑ i, law i = 1)
    (hn : 10 ≤ n) (hk : k ≤ n) (dim : 4*n^2 ≤ n.choose 3) (budget : bits n 1 j+bits n 1 s ≤ A)
    (coins : 4*n^2 ≤ 10*A)
    (bias : ∀ h ∈ pool n k, ∀ a : Coeffs n, a ≠ 0 →
      ∑ i, law i * paritySign (moment (cubicWord a) (h ∘ P i)) ≤
        2*(1/2)^(4*n^2)+3*(1/2)^(10*A))
    (agreement : ∀ h ∈ pool n j, ∀ g ∈ pool n s, chance law (fun i => h ∘ P i = g) ≤
      (4/5)^(32*A)+2*(1/2)^(10*A)) :
    chance law (fun i => ¬Layout.Detects (P i) 3 k) ≤ 6*(1/2)^(n^2/2) ∧
    chance law (fun i => ¬Separated (P i) s j) ≤ 3*(1/2)^(9*A) := by
  refine ⟨(cubic_failure law P nn norm (by positivity) bias).trans (cubic_loss hn hk dim coins),?_⟩
  apply (program_failure law P nn (by positivity) agreement).trans
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) budget)
    (by positivity)).trans long_failure

theorem key_conclusion (law : Ω → ℚ) (P : Ω → Perm (Cube n))
    (nn : ∀ i, 0 ≤ law i) (norm : ∑ i, law i = 1)
    (room : 2*Nat.clog 2 n+6 ≤ n) (long : 1+Nat.clog 2 (32*A) ≤ n) (pos : 0 < A)
    (cubic : chance law (fun i => ¬Layout.Detects (P i) 3 (n-(2*Nat.clog 2 n+6))) ≤
      6*(1/2)^(n^2/2))
    (direct : chance law (fun i => ¬Separated (P i) s (n-1-Nat.clog 2 (32*A))) ≤
      3*(1/2)^(9*A)) :
    ∃ i, 3*n-2*Nat.clog 2 n-11 ≤ Tclean (P i) ∧
      s+2*n-1-Nat.clog 2 (32*A) ≤ Tclean (P i) ∧ s < MC (P i) := by
  have slack : 6*(1/2:ℚ)^(n^2/2)+3*(1/2:ℚ)^(9*A) < 1 := by
    have m : 6 ≤ n := by omega
    have t := Nat.pow_le_pow_left m 2
    have few {z : ℕ} (h : 5 ≤ z) := pow_le_pow_of_le_one
      (by norm_num : (0:ℚ) ≤ 1/2) (by norm_num) h
    linarith [few (show 5 ≤ n^2/2 by omega),few (show 5 ≤ 9*A by omega)]
  obtain ⟨i,u,v⟩ := same_key law P nn norm cubic direct slack
  exact ⟨i,combined_clean (P i) A room long u v⟩

end RhoFloor.Track94
