module

public import RhoFloor.Frontier.Track89Calculus
public import RhoFloor.Frontier.Track89Dual

@[expose] public section
namespace RhoFloor.Track89

open MvPolynomial
noncomputable section

def p5Equation (i j k : Fin 8) (t : Bit) : Polynomial (Fin 8) :=
  X i + X j + X k + X 6 * X 7 + C t

def oddSystem (y : Fin 4 → Bit) (p : Polynomial (Fin 8)) :=
  p = p5Equation 0 1 2 (y 0) ∨ p = p5Equation 0 3 4 (y 1) ∨
  p = p5Equation 1 3 5 (y 2) ∨ p = p5Equation 2 4 5 (y 3)

theorem p5_quadratic (i j k : Fin 8) (t : Bit) :
    (p5Equation i j k t).totalDegree ≤ 2 := by
  unfold p5Equation
  apply (totalDegree_add _ _).trans
  refine max_le ?_ (by simp)
  apply (totalDegree_add _ _).trans
  refine max_le ?_ ((totalDegree_mul _ _).trans (by simp))
  apply (totalDegree_add _ _).trans
  exact max_le ((totalDegree_add _ _).trans (by simp)) (by simp)

theorem p5_refutation (y : Fin 4 → Bit) (hy : y 0+y 1+y 2+y 3 = 1) :
    PC (oddSystem y) 2 1 := by
  have rows (i j k t) (h : oddSystem y (p5Equation i j k t)) :
      PC (oddSystem y) 2 (p5Equation i j k t) := .initial h (p5_quadratic i j k t)
  have hp := PC.add (PC.add
    (rows 0 1 2 (y 0) (.inl rfl)) (rows 0 3 4 (y 1) (.inr (.inl rfl))))
    (PC.add (rows 1 3 5 (y 2) (.inr (.inr (.inl rfl)))) (rows 2 4 5 (y 3) (.inr (.inr (.inr rfl)))))
  let p : Polynomial (Fin 8) := X 0+X 1+X 2+X 3+X 4+X 5+X 6*X 7+X 6*X 7
  have e : p5Equation 0 1 2 (y 0) + p5Equation 0 3 4 (y 1) +
      (p5Equation 1 3 5 (y 2) + p5Equation 2 4 5 (y 3)) = p+p+C (y 0+y 1+y 2+y 3) := by
    simp only [p5Equation,p,map_add]
    ring
  rw [e,binary_cancel,hy,map_one,zero_add] at hp
  exact hp


theorem product_affine (a b c d : ℝ)
    (h : ∀ x y : ℝ, x*x = x → y*y = y → a+b*x+c*y+d*(x*y) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have h₀ := h 0 0 (by norm_num) (by norm_num)
  have h₁ := h 1 0 (by norm_num) (by norm_num)
  have h₂ := h 0 1 (by norm_num) (by norm_num)
  have h₃ := h 1 1 (by norm_num) (by norm_num)
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem parity_affine (a b c d s : ℝ) (hs : s^2 = 1)
    (h : ∀ x y : ℝ, x*x = 1 → y*y = 1 → a+b*x+c*y+d*(s*x*y) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have h₀ := h 1 1 (by norm_num) (by norm_num)
  have h₁ := h 1 (-1) (by norm_num) (by norm_num)
  have h₂ := h (-1) 1 (by norm_num) (by norm_num)
  have h₃ := h (-1) (-1) (by norm_num) (by norm_num)
  have hd : d*s = 0 := by linarith
  refine ⟨by linarith, by linarith, by linarith, (mul_eq_zero.mp hd).resolve_right ?_⟩
  rintro rfl
  norm_num at hs
