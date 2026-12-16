module

public import Mathlib.Analysis.Real.Sqrt
public import RhoFloor.Frontier.Track73Trace

@[expose] public section
namespace RhoFloor.Track96

def ScalarBudget (p t₀' L h : ℝ) :=
  ∀ g f : ℝ, 0 ≤ g → 0 ≤ f →
    ∃ a b r t : ℝ, 0 < b ∧ (r^2-a*b)*g ≤ b ∧ (r^2-a*b)*f ≤ a ∧
    ∀ w σ : ℝ, ((w = -2 ∧ σ = -1) ∨ (w = 0 ∧ σ = 1) ∨ (w = 2 ∧ σ = 1)) →
      1+p*(w+t₀')^2+a+b*(w+t)^2-2*r*σ*(w+t) ≤ L*(g+p*f)-h

variable {p u L h : ℝ}

theorem pin_extreme (H : ScalarBudget p u L h) {q : ℝ} (hq : 0 < q) :
    h + 1+p*(2+u)^2 ≤ L*q+1/q := by
  obtain ⟨a,b,r,t,hb,hg,_,hh⟩ := H q 0 hq.le le_rfl
  have hw := hh 2 1 (by simp)
  have he : -1/q ≤ a+b*(2+t)^2-2*r*(2+t) := by
    rw [div_le_iff₀ hq]
    apply le_of_mul_le_mul_left _ hb
    linarith only [hg,mul_nonneg hq.le (sq_nonneg (b*(2+t)-r))]
  rw [neg_div] at he
  linarith only [hw,he]

theorem tail_extreme (H : ScalarBudget p u L h) (hp : 0 < p) {q : ℝ} (hq : 0 < q) :
    h + 1+p*(1+(u-1)^2) ≤ L*q+p/q := by
  obtain ⟨a,b,r,t,hb,_,hf,hh⟩ := H 0 (q/p) le_rfl (by positivity)
  have hw := hh 0 1 (by simp)
  have hv := hh (-2) (-1) (by simp)
  rw [mul_div_cancel₀ _ hp.ne'] at hw hv
  have he : -p/q ≤ a+b-2*r := by
    rw [← mul_div_assoc,div_le_iff₀ hp] at hf
    rw [div_le_iff₀ hq]
    apply le_of_mul_le_mul_left _ (show 0 < b*q+p by positivity)
    linarith only [mul_le_mul_of_nonneg_left hf hq.le,sq_nonneg (q*(r-b)-p)]
  rw [neg_div] at he
  linarith only [he,hw,hv,mul_nonneg hb.le (sq_nonneg (t-1))]

theorem weighted_floor (H : ScalarBudget p u L h) (hp : 0 < p) (hl : 0 < L) :
    h ≤ 2*Real.sqrt L*(1+2*Real.sqrt p)/3-1-8*p/3 := by
  have hx := Real.sqrt_pos.mpr hl
  have hy := Real.sqrt_pos.mpr hp
  have a := pin_extreme H (show 0 < 1/Real.sqrt L by positivity)
  have b := tail_extreme H hp (show 0 < Real.sqrt p/Real.sqrt L by positivity)
  have ea : L*(1/Real.sqrt L)+1/(1/Real.sqrt L) = 2*Real.sqrt L := by
    field_simp
    linarith only [Real.sq_sqrt hl.le]
  have eb : L*(Real.sqrt p/Real.sqrt L)+p/(Real.sqrt p/Real.sqrt L) =
      2*Real.sqrt L*Real.sqrt p := by
    field_simp
    rw [Real.sq_sqrt hp.le,Real.sq_sqrt hl.le]
    ring
  rw [ea] at a
  rw [eb] at b
  linarith only [a,b,mul_nonneg hp.le (sq_nonneg u)]

theorem scalar_floor (H : ScalarBudget p u L h) (hp : 0 < p) (hl : 0 < L) (hh : 0 < h) :
    18/5 ≤ 9*(1+8*p/3)/(1+2*Real.sqrt p)^2 ∧ 9*(1+8*p/3)/(1+2*Real.sqrt p)^2 ≤ L/h := by
  have hx := Real.sqrt_pos.mpr hp
  have hd : 0 < (1+2*Real.sqrt p)^2 := by positivity
  constructor
  · rw [le_div_iff₀ hd]
    linarith only [sq_nonneg (4*Real.sqrt p-3),Real.sq_sqrt hp.le]
  rw [div_le_div_iff₀ hd hh]
  have k := sq_nonneg (Real.sqrt L*(1+2*Real.sqrt p)-3*(1+8*p/3))
  have he := congrArg (· * (1+2*Real.sqrt p)^2) (Real.sq_sqrt hl.le)
  linarith only [k,he,mul_le_mul_of_nonneg_left (weighted_floor H hp hl) (show 0 ≤ 1+8*p/3 by positivity)]
