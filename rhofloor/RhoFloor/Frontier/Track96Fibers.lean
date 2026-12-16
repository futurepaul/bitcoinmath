module

public import RhoFloor.Frontier.Track96Fourier

@[expose] public section
namespace RhoFloor.Track96

open Finset
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] [AddCommGroup I] {k : ℕ}
variable {L : I → Fin k → Bit} {a b c : Pin I}

/-- Coordinates are ordered by the constant, singles, cyclic pairs and cubic. -/
def tests (p : Fin 8 → ℝ) (o x y z a b c t : ℝ) :=
  p 0*o+p 1*x+p 2*y+p 3*z+p 4*a+p 5*b+p 6*c+p 7*t

def cube (p : Fin 8 → ℝ) (x y z : ℝ) := tests p 1 x y z (x*y) (y*z) (z*x) (x*y*z)

theorem xor_kernel (p : Fin 8 → ℝ) (s : ℝ) (hs : s^2 = 1)
    (h : ∀ x y : ℝ, x^2 = 1 → y^2 = 1 → cube p x y (s*x*y) = 0)
    (o x y z : ℝ) : tests p o x y z (s*z) (s*x) (s*y) (s*o) = 0 := by
  have e₁ := h 1 1 (by norm_num) (by norm_num)
  have e₂ := h 1 (-1) (by norm_num) (by norm_num)
  have e₃ := h (-1) 1 (by norm_num) (by norm_num)
  have e₄ := h (-1) (-1) (by norm_num) (by norm_num)
  unfold cube tests at *
  rcases sq_eq_one_iff.mp hs with rfl|rfl
  · linear_combination ((o+x+y+z)/4)*e₁+((o+x-y-z)/4)*e₂+
      ((o-x+y-z)/4)*e₃+((o-x-y+z)/4)*e₄
  linear_combination ((o+x+y-z)/4)*e₁+((o+x-y+z)/4)*e₂+
    ((o-x+y+z)/4)*e₃+((o-x-y-z)/4)*e₄

theorem xor_vanishing (inj : Function.Injective L) (τ : Signs I) (signs : ∀ s, τ s ^ 2 = 1)
    (g : Line L a b c) (p : Fin 8 → ℝ)
    (h : ∀ x y : ℝ, x^2 = 1 → y^2 = 1 → cube p x y (τ {a,b,c}*x*y) = 0) (w : Wire I) :
    let A : Wire I := .inr a
    let B : Wire I := .inr b
    let C : Wire I := .inr c
    let M := moment L τ
    tests p 1 (mean A) (mean B) (mean C) (pair A B) (pair B C) (pair C A) (M A B C) = 0 ∧
    (p 7 = 0 → tests p (mean w) (pair A w) (pair B w) (pair C w)
      (M A B w) (M B C w) (M C A w) 0 = 0) := by
  have h₁ := xor_equations inj τ g w
  have h₂ := xor_equations inj τ (cycle_line g) w
  have h₃ := xor_equations inj τ (cycle_line (cycle_line g)) w
  rw [show ({b,c,a} : Finset (Pin I)) = {a,b,c} by ext; simp; tauto] at h₂
  rw [show ({c,a,b} : Finset (Pin I)) = {a,b,c} by ext; simp; tauto] at h₃
  dsimp only
  rw [h₁.1,h₂.1,h₃.1,h₁.2.2,h₁.2.1,h₂.2.1,h₃.2.1]
  constructor
  · simpa only [mul_one] using xor_kernel p _ (signs _) h 1
      (mean (.inr a)) (mean (.inr b)) (mean (.inr c))
  intro hz
  simpa only [tests,hz,zero_mul] using xor_kernel p _ (signs _) h (mean w)
    (pair (.inr a) w) (pair (.inr b) w) (pair (.inr c) w)

theorem product_vanishing (L : I → Fin k → Bit) (τ : Signs I) (a : Pin I) (p : Fin 8 → ℝ)
    (h : ∀ x y : ℝ, x^2 = 1 → y^2 = 1 → cube p x y ((1+x+y-x*y)/2) = 0) (w : Wire I) :
    let A : Wire I := .inl (.inl a.1)
    let B : Wire I := .inl (.inr a.2)
    let C : Wire I := .inr a
    let M := moment L τ
    tests p 1 (mean A) (mean B) (mean C) (pair A B) (pair B C) (pair C A) (M A B C) = 0 ∧
    (p 7 = 0 → tests p (mean w) (pair A w) (pair B w) (pair C w)
      (M A B w) (M B C w) (M C A w) 0 = 0) := by
  intro A B C M
  have ha : onGate a A := Or.inl rfl
  have hb : onGate a B := Or.inr rfl
  have hc : onGate a C := rfl
  have he (t) : cube p (spin A t) (spin B t) (spin C t) = 0 := by
    have e : spin C t = (1+spin A t+spin B t-spin A t*spin B t)/2 := by
      simp only [A,B,C,spin,Sum.elim_inl,Sum.elim_inr]; ring
    rw [e]
    exact h _ _ (spin_sq _ _) (spin_sq _ _)
  unfold M
  rw [product_multiple L τ a A B C ha hb,product_multiple L τ a A B w ha hb,
    product_multiple L τ a B C w hb hc,product_multiple L τ a C A w hc ha]
  constructor
  · unfold tests mean pair base avg
    rw [← total_mass (I := I)]
    simp only [mul_sum,← sum_add_distrib]
    apply sum_eq_zero
    intro t _
    specialize he t
    unfold cube tests at he
    linear_combination density t * he
  intro hp
  unfold tests mean pair base avg
  simp only [mul_sum,← sum_add_distrib,mul_zero,add_zero]
  apply sum_eq_zero
  intro t _
  specialize he t
  unfold cube tests at he
  rw [hp] at he
  linear_combination density t * spin w t * he

omit [AddCommGroup I] in
theorem fourier_mass (u v w : Wire I) (t x y : ℝ) :
    fourier u v w x y 1 t/8+fourier u v w x y (-1) t/8 =
      (1+x*mean u+y*mean v+x*y*pair u v)/4 := by
  unfold fourier; ring
