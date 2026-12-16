module
public import RhoFloor.Frontier.Track113Rational
public import RhoFloor.Frontier.Track120Prefix

@[expose] public section
noncomputable section
namespace RhoFloor.Track120
open Track113 Matrix Finset Real
open scoped Classical

theorem nearest_advice {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [DecidableEq J]
    (B : K → I → ℝ) (d : K → ℝ) (z : I → ℝ) (feas : ∀ i, B i ⬝ᵥ z ≤ d i)
    (basis : ∀ x, (∀ i, B i ⬝ᵥ x ≤ d i) → ∃ A : Matrix J I ℝ,
      (∀ v, A *ᵥ v = 0 → ∀ i, B i ⬝ᵥ x = d i → B i ⬝ᵥ v = 0) ∧ IsUnit (A*Aᵀ).det) :
    ∃ x : I → ℝ, (∀ i, B i ⬝ᵥ x ≤ d i) ∧
      (∀ y, (∀ i, B i ⬝ᵥ y ≤ d i) → x ⬝ᵥ x ≤ y ⬝ᵥ y) ∧
      ∃ A : Matrix J I ℝ, IsUnit (A*Aᵀ).det ∧ x = Aᵀ *ᵥ ((A*Aᵀ)⁻¹ *ᵥ (A *ᵥ x)) := by
  let S := {x | ∀ i, B i ⬝ᵥ x ≤ d i}
  have closed : IsClosed S := by
    simp only [S,Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (by unfold dotProduct; fun_prop) continuous_const
  obtain ⟨x,hx,m⟩ := minimum_point S closed ⟨z,feas⟩
  obtain ⟨A,span,inv⟩ := basis x hx
  exact ⟨x,hx,m,A,inv,gram_functional B d A x hx m span inv⟩

theorem cramer_advice {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (b : Fin n → ℤ)
    (x : Fin n → ℝ) (bits : ℕ) (entries : ∀ i j, |M i j| ≤ 2^bits)
    (rhs : ∀ i, |b i| ≤ 2^bits) (ne : M.det ≠ 0)
    (inj : Function.Injective (M.map (Int.cast : ℤ → ℝ)).mulVec)
    (solve : (M.map (Int.cast : ℤ → ℝ)) *ᵥ x = fun i => (b i : ℝ)) :
    ∃ d : ℤ, d ≠ 0 ∧ |d| ≤ 2^(n*n+bits*n) ∧ ∃ a : Fin n → ℤ,
      (∀ i, |a i| ≤ 2^(n*n+bits*n)) ∧ ∀ i, x i = (((a i : ℚ)/d : ℚ) : ℝ) := by
  have h := integer_cramer M b _ entries rhs
  simp only [Fintype.card_fin] at h
  have le : (n.factorial:ℤ) * ((2:ℤ)^bits)^n ≤ 2^(n*n+bits*n) := by
    exact_mod_cast polynomial_bits n (2^bits) bits le_rfl
  exact ⟨M.det,ne,h.2.1.trans le,cramer M b,fun i => (h.2.2 i).trans le,
    by simpa only [Rat.cast_div] using solve_types M b x ne inj solve⟩

-- Natural logarithms only change the constant in the precision schedule.
theorem exp_contraction (x y : ℝ) (hx : x ≤ 0) (hy : y ≤ 0) :
    |exp x - exp y| ≤ |x-y| := by
  have one (a b : ℝ) (ha : a ≤ 0) (ord : b ≤ a) : exp a - exp b ≤ a - b := by
    have m := mul_le_mul_of_nonneg_left (add_one_le_exp (b-a)) (exp_pos a).le
    rw [← exp_add,add_sub_cancel] at m
    nlinarith [exp_le_one_iff.mpr ha]
  rcases le_total y x with l|l
  · rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr l)),abs_of_nonneg (sub_nonneg.mpr l)]
    exact one x y hx l
  rw [abs_sub_comm,abs_sub_comm x y,abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr l)),
    abs_of_nonneg (sub_nonneg.mpr l)]
  exact one y x hy l

theorem simultaneous_estimates {I X : Type} [Fintype I] (row : X → I → ℝ)
    (logWeights : I → ℝ) (advice : I → ℚ) (ε : ℝ) (q : X → ℝ)
    (bound : ∀ x, row x ⬝ᵥ logWeights ≤ 0)
    (mesh : ∀ x, let a := row x ⬝ᵥ logWeights
                 let b := row x ⬝ᵥ (fun i => (advice i : ℝ))
                 (exp a ≤ ε ∧ q x = 0) ∨
                 (b ≤ 0 ∧ |a-b| ≤ ε/4 ∧ |exp b-q x| ≤ ε/2)) :
    ∀ x, |exp (row x ⬝ᵥ logWeights)-q x| ≤ ε := by
  intro x
  rcases mesh x with ⟨le,h⟩|⟨neg,h,e⟩
  · rwa [h,sub_zero,abs_of_pos (exp_pos _)]
  have d := (exp_contraction _ _ (bound x) neg).trans h
  exact (abs_sub_le _ _ _).trans (by linarith [abs_nonneg (exp (row x ⬝ᵥ logWeights) -
    exp (row x ⬝ᵥ fun i => (advice i : ℝ)))])

theorem tie_order (a b : ℝ) (i j : ℕ) (ne : i ≠ j) :
    (a > b ∨ a = b ∧ i < j) ↔ ¬(b > a ∨ b = a ∧ j < i) := by
  rcases lt_trichotomy a b with l|e|l
  · simp [l,l.ne,l.ne',l.le]
  · subst b; simp; omega
  simp [l,l.ne,l.ne',l.le]

theorem unit_budget (V B S copies sinks wires n d : ℕ) (pos : 0 < n)
    (poly : S+n ≤ (V+B+1)^d) (fan : copies ≤ 2*S+1) (cap : sinks ≤ n+1)
    (degree : 2*wires+n ≤ 3*(S+copies+sinks)) :
    volume (S+copies+sinks) wires n ≤ 10*(V+B+1)^d :=
  (gate_cost S n copies sinks wires pos fan cap degree).trans (Nat.mul_le_mul_left _ poly)

end RhoFloor.Track120
