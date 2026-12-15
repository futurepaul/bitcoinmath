module

public import RhoFloor.Frontier.Track80Fibers
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-! The generator, carré du champ and its iterate, with arbitrary real weights. -/

@[expose] public section
noncomputable section
namespace RhoFloor.Track80.Cayley
open Finset RhoFloor.Track67

abbrev Obs (r : ℕ) := Cube r → ℝ
variable {r : ℕ} (w g : Obs r)

def lap (x : Cube r) := ∑ a, w a * (g (x+a) - g x)
def gamma (h : Obs r) (x : Cube r) :=
  (∑ a, w a * ((g (x+a) - g x)*(h (x+a) - h x))) / 2
def iter (x : Cube r) := (lap w (gamma w g g) x - 2*gamma w g (lap w g) x) / 2

theorem generator_identity (h : Obs r) (x : Cube r) :
    gamma w g h x = (lap w (g*h) x - g x*lap w h x - h x*lap w g x)/2 := by
  unfold lap gamma
  rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intros; simp only [Pi.mul_apply]; ring

theorem gamma_zero (hg : g 0 = 0) :
    gamma w g g 0 = (∑ a, w a * g a ^ 2)/2 := by simp [gamma,hg,sq]

private def term (a b : Cube r) :=
  w a * (w b * ((g (a+b)-g a)^2 - g b^2) / 2 -
    g a * (w b * (g (a+b)-g a-g b))) / 2

private theorem sum_div {ι : Type} (s : Finset ι) (f : ι → ℝ) (c : ℝ) :
    (∑ i ∈ s, f i)/c = ∑ i ∈ s, f i/c := by simp only [div_eq_mul_inv,sum_mul]

private theorem expand (hg : g 0 = 0) : iter w g 0 = ∑ a, ∑ b, term w g a b := by
  rw [iter,gamma,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  rw [lap,← sum_sub_distrib,sum_div]
  apply sum_congr rfl
  intro a _
  simp only [zero_add,hg,sub_zero,gamma,lap,← sub_div,← sum_sub_distrib,
    sum_div,mul_sum,← mul_assoc]
  unfold term
  apply sum_congr rfl
  intros; ring

theorem iter_identity (hg : g 0 = 0) :
    iter w g 0 = (∑ a, ∑ b, w a*w b*(g (a+b)-g a-g b)^2)/4 := by
  rw [expand w g hg]
  have e : (∑ a, ∑ b, term w g a b) = ∑ a, ∑ b, term w g b a := sum_comm
  have z : (∑ a, ∑ b, term w g a b) + (∑ a, ∑ b, term w g b a) =
      (∑ a, ∑ b, w a*w b*(g (a+b)-g a-g b)^2)/2 := by
    rw [← sum_add_distrib,sum_div]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_add_distrib,sum_div]
    refine sum_congr rfl fun b _ => ?_
    unfold term; rw [add_comm b a]; ring
  linarith

abbrev size (r : ℕ) := (2 : ℝ)^r
def total (g : Obs r) := ∑ x, g x
def energy (g : Obs r) := ∑ x, g x^2

theorem cube_card (r : ℕ) : (Fintype.card (Cube r) : ℝ) = size r := by
  simp [Cube,Word,B,ZMod.card,size]

private theorem translate_sum (a : Cube r) :
    ∑ b, g (a+b) = ∑ b, g b := Equiv.sum_comp (Equiv.addLeft a) g

private theorem shifted_cross :
    (∑ a, ∑ b, g (a+b) * g b) = total g ^ 2 := by
  rw [sum_comm]
  have h (b : Cube r) : (∑ a, g (a+b) * g b) = total g * g b := by
    rw [← sum_mul,show (∑ a, g (a+b)) = total g from Equiv.sum_comp (Equiv.addRight b) g]
  simp_rw [h]
  rw [← mul_sum,sq]; rfl

theorem square_sum :
    (∑ a, ∑ b, (g (a+b)-g a-g b)^2) = 3*size r*energy g - 2*total g^2 := by
  have e (a b : Cube r) :
      (g (a+b)-g a-g b)^2 = g (a+b)^2 + g a^2 + g b^2 -
        g (a+b)*g a*2 - g (a+b)*g b*2 + g a*g b*2 := by ring
  have t (a : Cube r) : ∑ b, g (a+b)^2 = energy g := translate_sum (fun x => g x^2) a
  simp_rw [e,sum_add_distrib,sum_sub_distrib]
  simp only [sum_add_distrib,t,← sum_mul,sum_const,card_univ,nsmul_eq_mul,cube_card,← mul_sum,
    translate_sum,shifted_cross]
  unfold energy total
  ring

theorem uniform_moments (hg : g 0 = 0) {t : ℝ} (hw : ∀ a ≠ 0, w a = t) :
    lap w g 0 = t*total g ∧ gamma w g g 0 = t*energy g/2 ∧
    iter w g 0 = t^2*(3*size r*energy g - 2*total g^2)/4 := by
  refine ⟨?_,?_,?_⟩
  · rw [lap,total,mul_sum]
    refine sum_congr rfl fun a _ => ?_
    by_cases h : a = 0
    · simp [h,hg]
    · simp [hw a h,hg]
  · rw [gamma_zero w g hg,energy,mul_sum]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    by_cases h : a = 0
    · simp [h,hg]
    · rw [hw a h]
  rw [iter_identity w g hg,← square_sum,mul_sum]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  by_cases h : a = 0
  · simp [h,hg]
  by_cases e : b = 0
  · simp [e,hg]
  rw [hw a h,hw b e,sq t]

end RhoFloor.Track80.Cayley
