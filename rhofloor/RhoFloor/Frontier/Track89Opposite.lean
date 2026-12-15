module

public import RhoFloor.Frontier.Track89Dual

@[expose] public section
namespace RhoFloor.Track89
noncomputable section

/-- Degree-four tests acting on a normalized spin functional. -/
structure RowPair (Ω : Type) where
  moment : (Ω → ℝ) →ₗ[ℝ] ℝ
  norm : moment 1 = 1
  a : Fin 3 → Ω → ℝ
  b : Fin 3 → Ω → ℝ
  sa : ∀ i, a i * a i = 1
  sb : ∀ i, b i * b i = 1
  sign : ℝ
  unit : sign^2 = 1
  leafA : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    moment ((a i*a j)*(b i*b j)) = sign*moment (a k*(b i*b j))
  leafB : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    moment (a k*(b i*b j)) = -sign*moment (a k*b k)

variable {Ω : Type} (P : RowPair Ω)

def crossSpin (i : Fin 3) := P.a i * P.b i

theorem opposite_pairs (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    P.moment (crossSpin P i * crossSpin P j) = -P.moment (crossSpin P k) := by
  unfold crossSpin
  rw [mul_mul_mul_comm,P.leafA i j k hij hik hjk,P.leafB i j k hij hik hjk,
    ← mul_assoc,mul_neg,← pow_two,P.unit]
  ring

def rowSquare (t : ℝ) :=
  let f := crossSpin P 0 + crossSpin P 1 + crossSpin P 2 - t • (1 : Ω → ℝ)
  P.moment (f*f)

theorem opposite_square (t : ℝ) : rowSquare P t =
    3 + t^2 - (2+2*t)*(P.moment (crossSpin P 0) + P.moment (crossSpin P 1) +
      P.moment (crossSpin P 2)) := by
  have h (i) : crossSpin P i * crossSpin P i = 1 := by
    unfold crossSpin
    rw [mul_mul_mul_comm,P.sa,P.sb,mul_one]
  have pair (i j k : Fin 3) (h₁ : i ≠ j) (h₂ : i ≠ k) (h₃ : j ≠ k) :=
    opposite_pairs P i j k h₁ h₂ h₃
  simp only [rowSquare,sub_mul,mul_sub,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,
    one_mul,mul_one,h,map_add,map_sub,map_smul,smul_eq_mul,P.norm,
    mul_comm (crossSpin P 1) (crossSpin P 0),mul_comm (crossSpin P 2) (crossSpin P 0),
    mul_comm (crossSpin P 2) (crossSpin P 1)]
  rw [pair 0 1 2 (by decide) (by decide) (by decide),
    pair 0 2 1 (by decide) (by decide) (by decide),pair 1 2 0 (by decide) (by decide) (by decide)]
  ring

theorem fixed_pairs (h : ∀ i, P.moment (crossSpin P i) = 1/2) :
    rowSquare P (3/2) = -9/4 := by
  rw [opposite_square,h,h,h]; norm_num

theorem opposite_limit (h : 0 ≤ rowSquare P 1) :
    P.moment (crossSpin P 0)+P.moment (crossSpin P 1)+P.moment (crossSpin P 2) ≤ 1 := by
  rw [opposite_square] at h
  linarith

theorem no_homogeneous {Ω' : Type} (Q : RowPair Ω') (u v : ℝ) (hu : 0 ≤ u)
    (huv : u*v = 1/2) (h : ∀ i, P.moment (crossSpin P i) = 2*v-1)
    (g : ∀ i, Q.moment (crossSpin Q i) = 2*u-1)
    (hp : 0 ≤ rowSquare P 1) (hq : 0 ≤ rowSquare Q 1) : False := by
  have h₁ := opposite_limit P hp
  have h₂ := opposite_limit Q hq
  simp only [h] at h₁
  simp only [g] at h₂
  nlinarith only [huv,h₂,mul_le_mul_of_nonneg_right (show v ≤ 2/3 by linarith) hu]

theorem fourier_budget (w c : ℝ) (h : ∀ a b : ℝ, a^2 = 1 → b^2 = 1 → 0 ≤ 1+a*w+b*c) :
    |w|+|c| ≤ 1 := by
  rw [abs_eq_max_neg,abs_eq_max_neg]
  have h1 := h 1 1 (by norm_num) (by norm_num)
  have h2 := h 1 (-1) (by norm_num) (by norm_num)
  have h3 := h (-1) 1 (by norm_num) (by norm_num)
  have h4 := h (-1) (-1) (by norm_num) (by norm_num)
  cases max_choice w (-w) <;> cases max_choice c (-c) <;> linarith

theorem triple_probability (w c a b t σ : ℝ) (hw : |w|+|c| ≤ 1)
    (ha : a^2 = 1) (hb : b^2 = 1) (ht : t^2 = 1) (hσ : σ^2 = 1) :
    0 ≤ (1+t*w+a*b*t*σ*c)/8 := by
  have ab (x : ℝ) (hx : x^2 = 1) : |x| = 1 := by
    rcases sq_eq_one_iff.mp hx with rfl|rfl <;> norm_num
  have h := ab (a*b*t*σ) (by simp [mul_pow,ha,hb,ht,hσ])
  have g := ab t ht
  have h₁ := neg_abs_le (t*w)
  have h₂ := neg_abs_le (a*b*t*σ*c)
  rw [abs_mul,g,one_mul] at h₁
  rw [abs_mul,h,one_mul] at h₂
  linarith

theorem hyperbola_pivots :
    (3/4:ℝ)^2*(8/9)+(2/3:ℝ)^2*(3/4)+1/6 = 1 ∧
    (1/6:ℝ) ≤ 8/9 ∧ (1/6:ℝ) ≤ 3/4 ∧ (1/6:ℝ) ≤ 1 ∧
    (3/4:ℝ)^2*(8/9) = 1/2 ∧ (2/3:ℝ)^2*(3/4) = 1/3 := by norm_num
