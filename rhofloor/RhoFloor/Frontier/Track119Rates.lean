module
public import RhoFloor.Frontier.Track115

@[expose] public section
namespace RhoFloor.Track119
open Finset Module Track105 Track114 Track115
open scoped Classical
noncomputable section

def ε₀ : ℝ := 48547/1000000
def ν₀ : ℝ := 148041/100000
def μ₀ : ℝ := 6193/1000000
def save₀ : ℝ := 1-2*ε₀
def γ₀ : ℝ := 1-ε₀*μ₀
def B₀ := (2:ℝ)^((1+ν₀)*μ₀)
def Z₀ := (2:ℝ)^(-delta+(delta+ε₀)*μ₀)
def T₀ := (2:ℝ)^(-save₀*μ₀)
def A₀ : ℝ := 16/5
def L₁ : ℝ := 5922/10000
def L₂ : ℝ := 3307/10000

theorem rate_identity :
    γ₀ = 999699348429/10^12 ∧ γ₀ < 19993991891/20000000000 ∧
    1/γ₀ = 10^12/999699348429 ∧
    1/γ₀-1.00030074 = 99447673127/49984967421450000000 ∧
    1.00030074 < 1/γ₀ ∧ (L₁-L₂)/(1+A₀) > 0.062 := by
  norm_num [γ₀,ε₀,μ₀,L₁,L₂,A₀]

theorem upper_power (i j u v : ℕ) (hj : j ≠ 0) (hv : 0 < v) (p : 2^i*v^j < u^j) :
    (2:ℝ)^((i:ℝ)/j) < u/(v:ℝ) := by
  apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) hj).mp
  rw [← Real.rpow_mul_natCast (by norm_num),div_mul_cancel₀ _ (by positivity),
    Real.rpow_natCast,div_pow,lt_div_iff₀ (by positivity)]
  exact_mod_cast p

theorem neg_power (i j u v : ℕ) (hj : j ≠ 0) (hv : 0 < v) (p : v^j < u^j*2^i) :
    (2:ℝ)^(-(i:ℝ)/j) < u/(v:ℝ) := by
  apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) hj).mp
  rw [← Real.rpow_mul_natCast (by norm_num),div_mul_cancel₀ _ (by positivity),
    Real.rpow_neg (by norm_num),Real.rpow_natCast,div_pow,← one_div,
    div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast p

theorem lower_power (i j u v : ℕ) (hj : j ≠ 0) (hv : 0 < v) (p : u^j < 2^i*v^j) :
    u/(v:ℝ) < (2:ℝ)^((i:ℝ)/j) := by
  apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) hj).mp
  rw [← Real.rpow_mul_natCast (by norm_num),div_mul_cancel₀ _ (by positivity),
    Real.rpow_natCast,div_pow,div_lt_iff₀ (by positivity)]
  exact_mod_cast p

theorem growth_bounds :
    B₀ < 10107046/10000000 ∧ Z₀ < 9407620/10000000 ∧ T₀ < 9961318/10000000 := by
  refine ⟨lt_trans ?_ (upper_power 71 4622 10107046 10000000 (by decide) (by decide)
    (by decide +kernel)),lt_trans ?_ (neg_power 265 3008 9407620 10000000 (by decide)
    (by decide) (by decide +kernel)),lt_trans ?_ (neg_power 25 4471 9961318 10000000
      (by decide) (by decide) (by decide +kernel))⟩
  all_goals apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
  all_goals norm_num [ν₀,μ₀,ε₀,save₀,delta]

theorem rational_slack :
    let b : ℚ := 10107046/10000000
    let z : ℚ := 9407620/10000000
    let t : ℚ := 9961318/10000000
    1-b/2-b^2*(t+z)/4 = 963447133456899/(5*10^20) ∧
    0 < 1-b/2-b^2*(t+z)/4 ∧ b*(1+z)/2 < 1 := by norm_num

theorem contraction :
    Z₀ < 1 ∧ B₀*(1+Z₀)/2 < 1 ∧ B₀/2+B₀^2*(T₀+Z₀)/4 < 1 := by
  obtain ⟨b,z,t⟩ := growth_bounds
  have bp : 0 < B₀ := by unfold B₀; positivity
  have zp : 0 < Z₀ := by unfold Z₀; positivity
  have tp : 0 < T₀ := by unfold T₀; positivity
  refine ⟨by linarith,?_,?_⟩
  · calc
      _ < (10107046/10000000:ℝ)*(1+9407620/10000000)/2 := by gcongr
      _ < 1 := by norm_num
  calc
    _ < (10107046/10000000:ℝ)/2+
      (10107046/10000000)^2*(9961318/10000000+9407620/10000000)/4 := by gcongr
    _ < 1 := by norm_num

theorem exchange_powers :
    let y := (2:ℝ)^(-A₀*sigma)
    y < 507543/1000000 ∧ 1+y < 2^L₁ ∧ 1+y^2 < 2^L₂ := by
  intro y
  have e : y < 507543/1000000 := by
    rw [show y = (2:ℝ)^(-(1223:ℝ)/1250) by norm_num [y,A₀,sigma]]
    exact neg_power 1223 1250 507543 1000000 (by decide) (by decide) (by decide +kernel)
  have p : 0 < y := by unfold y; positivity
  refine ⟨e,?_,?_⟩
  · refine lt_trans (b := (1507543:ℝ)/1000000) (by linarith) ?_
    exact lower_power 5922 10000 1507543 1000000 (by decide) (by decide) (by decide +kernel)
  have v := pow_lt_pow_left₀ e p.le (by decide : 2 ≠ 0)
  refine lt_trans (b := (1257599896849:ℝ)/1000000000000) (by linarith) ?_
  exact lower_power 3307 10000 1257599896849 1000000000000 (by decide) (by decide)
    (by decide +kernel)

end
end RhoFloor.Track119
