module

public import RhoFloor.Frontier.Track67Program

@[expose] public section
noncomputable section
namespace RhoFloor.Track94
open Track67 Finset
open scoped Classical

theorem recurrence_constants :
    (0.89:ℚ)/0.9+0.001/0.9^2 = 401/405 ∧
    (0.996:ℚ)/0.998+0.0001/0.998^2 = 248527/249001 ∧
    (1-0.49/2:ℚ)/0.8+0.001/0.8^2 = 121/128 := by norm_num

theorem matching_induction (U : ℕ → ℚ) {x y r : ℚ}
    (base : U 0 ≤ 1) (last : U 1 ≤ r)
    (step : ∀ n, U (n+2) ≤ x*U (n+1)+y*U n)
    (px : 0 ≤ x) (py : 0 ≤ y) (pr : 0 ≤ r) (loss : x*r+y ≤ r^2) (n : ℕ) :
    U n ≤ r^n := by
  induction n using Nat.twoStepInduction with
  | zero => simpa using base
  | one => simpa using last
  | more n ih jh =>
    apply (step n).trans
    apply (add_le_add (mul_le_mul_of_nonneg_left jh px) (mul_le_mul_of_nonneg_left ih py)).trans
    rw [pow_add r n 2,pow_succ r n]
    linarith [mul_le_mul_of_nonneg_left loss (pow_nonneg pr n)]

theorem crossing_pairs (U : ℕ → ℚ) (A : ℕ) (base : U 0 ≤ 1) (last : U 1 ≤ 1-0.49/2)
    (step : ∀ n, U (n+2) ≤ (1-0.49/2)*U (n+1)+0.001*U n) :
    U (32*A) ≤ (4/5:ℚ)^(32*A) ∧ U (32*A) ≤ (1/2:ℚ)^(10*A) := by
  have h := matching_induction U base (last.trans (by norm_num : (1-0.49/2:ℚ) ≤ 4/5))
    step (by norm_num) (by norm_num) (by norm_num) (by norm_num) (32*A)
  refine ⟨h,h.trans ?_⟩
  rw [pow_mul,pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) _

theorem cubic_match (U V : ℕ → ℚ) (n : ℕ) (base : U 0 ≤ 1) (last : U 1 ≤ 0.89)
    (step : ∀ i, U (i+2) ≤ 0.89*U (i+1)+0.001*U i)
    (start : V 0 ≤ 1) (endgame : V 1 ≤ 0.996)
    (large : ∀ i, V (i+2) ≤ 0.996*V (i+1)+0.0001*V i) :
    U (32*n^2) ≤ (1/2:ℚ)^(4*n^2) ∧ V (2048*n^2) ≤ (1/2:ℚ)^(4*n^2) := by
  constructor
  · apply (matching_induction U base (last.trans (by norm_num : (0.89:ℚ) ≤ 0.9))
      step (by norm_num) (by norm_num) (by norm_num) (by norm_num) _).trans
    rw [pow_mul,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  apply (matching_induction V start (endgame.trans (by norm_num : (0.996:ℚ) ≤ 0.998))
    large (by norm_num) (by norm_num) (by norm_num) (by norm_num) _).trans
  rw [pow_mul,pow_mul]
  have h : (0.998:ℚ)^128 ≤ 4/5 := by norm_num
  rw [show (2048:ℕ) = 128*16 by decide,pow_mul]
  exact pow_le_pow_left₀ (by positivity)
    ((pow_le_pow_left₀ (by positivity) h 16).trans (by norm_num)) _

theorem opposite_cells {a b c d t : ℚ} (s : 2*t ≤ a+b) (l : 2*t ≤ c+d)
    (f : 2*t ≤ a+c) (g : 2*t ≤ b+d) :
    (t ≤ a ∧ t ≤ d) ∨ (t ≤ b ∧ t ≤ c) := by
  by_cases h : t ≤ a
  · by_cases j : t ≤ d
    · exact .inl ⟨h,j⟩
    exact .inr ⟨by linarith,by linarith⟩
  exact .inr ⟨by linarith,by linarith⟩

theorem long_failure {A : ℕ} :
    (2:ℚ)^A*((4/5)^(32*A)+2*(1/2)^(10*A)) ≤ 3*(1/2)^(9*A) := by
  have h : (4/5:ℚ)^(32*A) ≤ (1/2:ℚ)^(10*A) := by
    rw [pow_mul,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  have e : (2:ℚ)^A*(1/2)^(10*A) = (1/2)^(9*A) := by
    rw [show 10*A = A+9*A by omega,pow_add,← mul_assoc,← mul_pow]
    norm_num
  linarith [mul_le_mul_of_nonneg_left h (by positivity : (0:ℚ) ≤ 2^A)]

end RhoFloor.Track94
