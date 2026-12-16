module
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.ZMod.Basic

@[expose] public section
noncomputable section
namespace RhoFloor.Track97
open Real Filter Topology

theorem power_ratio {a b : ℝ} (h : a < b) :
    Tendsto (fun x : ℝ => x ^ a / x ^ b) atTop (𝓝 0) := by
  apply (tendsto_rpow_neg_atTop (sub_pos.mpr h)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [neg_sub, rpow_sub hx]

theorem absorb {a b : ℝ} (C : ℝ) (h : a < b) :
    ∀ᶠ x : ℝ in atTop, C * x ^ a < x ^ b := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr h)).eventually (eventually_gt_atTop C)] with x hx hC
  rw [rpow_sub hx] at hC
  exact (lt_div_iff₀ (by positivity)).mp hC

theorem absorb_log {a : ℝ} (C : ℝ) (h : 0 < a) :
    ∀ᶠ x : ℝ in atTop, C * log x < x ^ a := by
  have t := ((isLittleO_log_rpow_atTop h).const_mul_left C).tendsto_div_nhds_zero
  filter_upwards [eventually_gt_atTop (0 : ℝ), t.eventually (gt_mem_nhds zero_lt_one)] with x hx he
  simpa using (div_lt_iff₀ (show 0 < x ^ a by positivity)).mp he

theorem poly_batch {σ : ℝ} (A C : ℝ) (hs : 0 < σ) (hc : 0 < C) :
    ∀ᶠ n : ℝ in atTop, C * n ^ A ≤ (2 : ℝ) ^ (n ^ σ) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop C,
    absorb_log ((A+1)/log 2) hs] with n hn hC he
  have hn' : 0 < n := by linarith
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  apply (le_rpow_iff_log_le (by positivity) (by norm_num)).mpr
  rw [log_mul hc.ne' (by positivity), log_rpow hn']
  rw [div_mul_eq_mul_div, div_lt_iff₀ h₂] at he
  linarith [log_le_log hc hC]

theorem exponent (k : ℝ) (hk : 0 < k) :
    k * 1 < 1 * (k + 1) ∧ (2*k+1)^2 / (4*k) = k+1+1/(4*k) := by
  constructor
  · linarith
  · field_simp
    ring

theorem choose_block {ε : ℝ} (he : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧ ∃ τ : ℝ, 0 < τ ∧ 1/(4*(k:ℝ)) + τ < ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/(4*ε))
  have hp : 0 < (k:ℝ) := lt_trans (by positivity) hk
  have h : 1/(4*(k:ℝ)) < ε := by
    rw [div_lt_iff₀ (by positivity)] at hk ⊢
    linarith
  exact ⟨k, by exact_mod_cast hp, (ε-1/(4*(k:ℝ)))/2, by linarith, by linarith⟩

theorem loss_inf : (⨅ k : ℕ, 1/(4*((k:ℝ)+1))) = 0 := by
  have lb (k : ℕ) : 0 ≤ 1/(4*((k:ℝ)+1)) := by positivity
  refine le_antisymm ?_ (le_ciInf lb)
  by_contra! hp
  obtain ⟨k,hk,τ,ht,h⟩ := choose_block hp
  have hh := ciInf_le (f := fun i : ℕ => 1/(4*((i:ℝ)+1)))
    (show BddBelow _ from ⟨0, by rintro _ ⟨i,rfl⟩; exact lb i⟩) k
  have : 1/(4*((k:ℝ)+1)) ≤ 1/(4*(k:ℝ)) := by gcongr; linarith
  linarith

theorem blocking (k : ℕ) {q T ε τ : ℝ} (hq : 1 ≤ q) (ht : q ^ k ≤ T)
    (he : 1/(4*(k:ℝ)) + τ ≤ ε) :
    (⌈T/q^k⌉₊ : ℝ) * q ^ ((k:ℝ)+1+1/(4*(k:ℝ))+τ) ≤ 2*T*q^(1+ε) := by
  have hp : 0 < q := by linarith
  have hc : (⌈T/q^k⌉₊ : ℝ) ≤ 2*(T/q^k) := by
    have hv : 1 ≤ T/q^k := (one_le_div (by positivity)).mpr ht
    linarith [Nat.ceil_lt_add_one (show 0 ≤ T/q^k by linarith)]
  have hw := rpow_le_rpow_of_exponent_le hq
    (show (k:ℝ)+1+1/(4*(k:ℝ))+τ ≤ k+(1+ε) by linarith)
  rw [rpow_add hp (k:ℝ), rpow_natCast] at hw
  calc
    _ ≤ 2*(T/q^k)*(q^k*q^(1+ε)) := mul_le_mul hc hw (by positivity)
      (le_trans (by positivity) hc)
    _ = _ := by field_simp

end RhoFloor.Track97
