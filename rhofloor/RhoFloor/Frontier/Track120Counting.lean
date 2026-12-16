module
public import RhoFloor.Frontier.Track117Joint
public import RhoFloor.Frontier.Track113Width

@[expose] public section
noncomputable section
namespace RhoFloor.Track120
open Finset Real Matrix
open scoped Classical

-- Monomials indexed by an exponent box suffice even if degrees are only
-- bounded coordinatewise. Evaluating indicators factors an identity matrix.
abbrev Box (k d : ℕ) := Fin k → Fin (d+1)

theorem polynomial_dimension {T : Type} [Fintype T] (k d : ℕ)
    (a : T → Box k d → ℂ) (v : Box k d → T → ℂ)
    (delta : ∀ i j, ∑ e, a i e * v e j = if i = j then 1 else 0) :
    Fintype.card T ≤ (d+1)^k := by
  let A : Matrix T (Box k d) ℂ := of a
  let V : Matrix (Box k d) T ℂ := of v
  have eq : A * V = 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    exact delta i j
  have le := (rank_mul_le_left A V).trans (rank_le_card_width A)
  simpa [eq,rank_one,Box,Fintype.card_fun] using le

theorem shattered (d k V : ℕ) (a : (Fin d → Bool) → Box k (d*V) → ℂ)
    (v : Box k (d*V) → (Fin d → Bool) → ℂ)
    (pull : ∀ x y, ∑ e, a x e * v e y = ∏ i, if x i = y i then 1 else 0) :
    2^d ≤ (d*V+1)^k := by
  have h := polynomial_dimension k (d*V) a v (fun x y => by
    rw [pull,prod_ite_zero]
    simp [funext_iff])
  simpa [Fintype.card_fun] using h

-- The top coefficient of ∏(x_i - opposite_i) is 1.
theorem missing_pattern {I : Type} (s : Finset I) (x opposite : I → ℂ)
    (miss : ∃ i ∈ s, x i = opposite i) :
    ∏ i ∈ s, x i = -∑ t ∈ s.powerset.erase ∅,
      ((-1:ℂ)^t.card * ∏ i ∈ s \ t, x i) * ∏ i ∈ t, opposite i := by
  obtain ⟨i,hi,eq⟩ := miss
  have z : ∏ i ∈ s, (x i - opposite i) = 0 :=
    prod_eq_zero hi (sub_eq_zero.mpr eq)
  rw [prod_sub,← add_sum_erase _ _ (show ∅ ∈ s.powerset by simp)] at z
  simpa using eq_neg_of_add_eq_zero_left z

theorem check_choose (n j : ℕ) (hj : 0 < j) :
    (n.choose j : ℝ) ≤ (exp 1 * n / j)^j := by
  have p : (0:ℝ) < j := by exact_mod_cast hj
  have h := pow_div_factorial_le_exp (j:ℝ) p.le j
  rw [show exp (j:ℝ) = exp 1 ^ j by simp] at h
  apply (Nat.choose_le_pow_div j n).trans
  rw [div_pow,mul_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  rw [div_le_iff₀ (by positivity)] at h
  nlinarith [mul_le_mul_of_nonneg_left h (pow_nonneg (Nat.cast_nonneg (α := ℝ) n) j)]

theorem random_checks (n j : ℕ) (hn : 0 < n) (hj : 0 < j) :
    ((2*n).choose j : ℝ) * (n.choose (3*j) : ℝ) * (3*j/(n:ℝ))^(6*j) ≤
      (54*exp 1^4*(j/(n:ℝ))^2)^j := by
  have a := check_choose (2*n) j hj
  have b := check_choose n (3*j) (by omega)
  apply (mul_le_mul_of_nonneg_right (mul_le_mul a b (by positivity) (by positivity))
    (by positivity : (0:ℝ) ≤ (3*j/(n:ℝ))^(6*j))).trans
  push_cast
  rw [pow_mul,pow_mul,← mul_pow,← mul_pow]
  apply le_of_eq
  congr 1
  field_simp
  ring

theorem union_quarter (m : ℕ) (p : ℕ → ℝ)
    (cap : ∀ j < m, p j ≤ (1/4:ℝ)^(j+1)) : ∑ j ∈ range m, p j < 1 := by
  have h (n : ℕ) : (∑ j ∈ range n, (1/4:ℝ)^(j+1)) = (1-(1/4:ℝ)^n)/3 := by
    induction n with
    | zero => norm_num
    | succ n ih => rw [sum_range_succ,ih,pow_succ]; ring
  apply (sum_le_sum (fun j hj => cap j (mem_range.mp hj))).trans_lt
  rw [h]
  linarith [show (0:ℝ) ≤ (1/4:ℝ)^m by positivity]

-- Only positive-mass fibers are normalized. A zero-mass fiber contributes zero.
theorem fiber_product {X I : Type} [Fintype X] [Fintype I] (mass : X → ℝ)
    (nn : ∀ x, 0 ≤ mass x) (event : I → X → ℝ) (base : X) (i : I)
    (fixed : ∀ j, j ≠ i → ∀ x, event j x = event j base) :
    let total := ∑ x, mass x
    (∑ x, mass x * ∏ j, event j x) =
      if 0 < total then total * ∏ j, ∑ x, mass x / total * event j x else 0 := by
  intro total
  have nonneg : 0 ≤ total := sum_nonneg fun i _ => nn i
  split
  next pos =>
    have norm : ∑ x, mass x / total = 1 := by rw [← sum_div]; exact div_self pos.ne'
    rw [← Track117.simultaneous_ci _ norm _ base i fixed,mul_sum]
    apply sum_congr rfl
    intro x _
    field_simp
  next h =>
    have z : ∑ x, mass x = 0 := le_antisymm (not_lt.mp h) nonneg
    have zero (x) := (sum_eq_zero_iff_of_nonneg (fun j _ => nn j)).mp z x (mem_univ x)
    simp [zero]

end RhoFloor.Track120
