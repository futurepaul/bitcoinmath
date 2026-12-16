module
-- Shared finite lemmas adapted from Track 109. See the Track 113 proof draft.
public import RhoFloor.Frontier.Track113Fidelity

@[expose] public section
noncomputable section
namespace RhoFloor.Track113

open Finset Real
open scoped Classical
variable {I X : Type} [Fintype I] [Fintype X]

def tv (p q : X → ℝ) := (∑ x, |p x-q x|)/2
def fidelity (p q : X → ℝ) := ∑ x, √(p x)*√(q x)

theorem overlap {p q : X → ℝ} (hp : Law p) (hq : Law q) :
    1-tv p q ≤ fidelity p q := by
  have h (x) : p x + q x - |p x-q x| ≤ 2*(√(p x)*√(q x)) := by
    have a := hp.1 x
    have b := hq.1 x
    rw [← sqrt_mul a]
    rcases le_total (p x) (q x) with l|l
    · rw [abs_of_nonpos (sub_nonpos.mpr l)]
      linarith [le_sqrt_of_sq_le (show p x^2 ≤ p x*q x by nlinarith)]
    rw [abs_of_nonneg (sub_nonneg.mpr l)]
    linarith [le_sqrt_of_sq_le (show q x^2 ≤ p x*q x by nlinarith)]
  have u := sum_le_sum (s := univ) fun x _ => h x
  rw [sum_sub_distrib,sum_add_distrib,hp.2,hq.2,← mul_sum] at u
  unfold tv fidelity
  linarith

private theorem sub_sqrt (g : I → ℝ) (pos : ∀ i, 0 ≤ g i) :
    √(∑ i, g i) ≤ ∑ i, √(g i) := by
  suffices ∀ s : Finset I, √(∑ i ∈ s, g i) ≤ ∑ i ∈ s, √(g i) from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    have a := pos i
    have b := sum_nonneg (s := s) fun i _ => pos i
    apply le_trans _ (add_le_add le_rfl ih)
    apply sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith [sq_sqrt a,sq_sqrt b,mul_nonneg (sqrt_nonneg (g i)) (sqrt_nonneg (∑ j ∈ s, g j))]⟩

theorem robust_separator {p q : X → ℝ} (hp : Law p) (hq : Law q)
    (w : I → ℝ) (hw : Law w) (u : I → X → ℝ) (hu : ∀ i, Law (u i))
    (mix : ∀ x, q x = ∑ i, w i*u i x) (h : I → ℝ)
    (pieces : ∀ i, fidelity p (u i) ≤ √(1/(2:ℝ)^h i)) :
    1-tv p q ≤ fidelity p q ∧ fidelity p q ≤ ∑ i, √(w i)*√(1/(2:ℝ)^h i) ∧
    (∑ i, √(w i)*√(1/(2:ℝ)^h i)) ≤ √(∑ i, 1/(2:ℝ)^h i) := by
  refine ⟨overlap hp hq,?_,?_⟩
  · have per (x) : √(p x)*√(q x) ≤ ∑ i, √(w i)*(√(p x)*√(u i x)) := by
      rw [mix]
      apply (mul_le_mul_of_nonneg_left (sub_sqrt _ (fun i => mul_nonneg (hw.1 i)
        ((hu i).1 x))) (sqrt_nonneg _)).trans_eq
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [sqrt_mul (hw.1 i),mul_left_comm]
    apply (sum_le_sum (s := univ) (fun x _ => per x)).trans
    rw [sum_comm]
    apply sum_le_sum
    intro i _
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (pieces i) (sqrt_nonneg _)
  have := Real.sum_sqrt_mul_sqrt_le univ hw.1 (g := fun i => 1/(2:ℝ)^h i) (fun _ => by positivity)
  simpa only [hw.2,sqrt_one,one_mul] using this

end RhoFloor.Track113
