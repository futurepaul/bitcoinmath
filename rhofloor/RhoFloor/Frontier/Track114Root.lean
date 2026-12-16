module
public import RhoFloor.Frontier.Track114Streams

@[expose] public section
namespace RhoFloor.Track114
open Finset Module Track105
open scoped Classical
noncomputable section

def delta : ℝ := 1779/20000
def mu : ℝ := 557/100000
def B (t : ℝ) := (2:ℝ)^((2+nu)*t)
def Z (t : ℝ) := (2:ℝ)^(-delta+(delta+eps)*t)
def forkMean (t : ℝ) := B t/2+B t^2*(1+Z t)/4

theorem B_upper : B (557/100000) < (2:ℝ)^((61:ℝ)/4230) ∧ (2:ℝ)^((61:ℝ)/4230) < 10100459/10000000 := by
  have rate : B (557/100000) < (2:ℝ)^((61:ℝ)/4230) := by
    unfold B
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    norm_num [delta,eps,nu]
  refine ⟨rate,?_⟩
  apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 4230 ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num),Nat.cast_ofNat,div_mul_cancel₀ _ (by norm_num),
    Real.rpow_ofNat,div_pow,lt_div_iff₀ (by positivity)]
  simpa only [Nat.cast_ofNat,Nat.cast_mul,Nat.cast_pow] using
    (Nat.cast_lt (α := ℝ)).mpr (show (2^61*10000000^4230 : ℕ) < 10100459^4230 by decide +kernel)

theorem Z_upper : Z (557/100000) < (2:ℝ)^((-50:ℝ)/567) ∧ (2:ℝ)^((-50:ℝ)/567) < 9407066/10000000 := by
  have rate : Z (557/100000) < (2:ℝ)^((-50:ℝ)/567) := by
    unfold Z
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    norm_num [delta,eps,nu]
  refine ⟨rate,?_⟩
  apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 567 ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num),Nat.cast_ofNat,div_mul_cancel₀ _ (by norm_num),
    Real.rpow_neg (by norm_num),Real.rpow_ofNat,div_pow,← one_div,
    div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
  simpa only [Nat.cast_ofNat,Nat.cast_mul,Nat.cast_pow] using
    (Nat.cast_lt (α := ℝ)).mpr (show (10000000^567 : ℕ) < 9407066^567*2^50 by decide +kernel)

theorem B_lower : 1010063/1000000 < (2:ℝ)^((9:ℝ)/623) ∧ (2:ℝ)^((9:ℝ)/623) < B (558/100000) := by
  have rate : (2:ℝ)^((9:ℝ)/623) < B (558/100000) := by
    unfold B
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    norm_num [delta,eps,nu]
  refine ⟨?_,rate⟩
  apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 623 ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num),Nat.cast_ofNat,div_mul_cancel₀ _ (by norm_num),
    Real.rpow_ofNat,div_pow,div_lt_iff₀ (by positivity)]
  simpa only [Nat.cast_ofNat,Nat.cast_mul,Nat.cast_pow] using
    (Nat.cast_lt (α := ℝ)).mpr (show (1010063^623 : ℕ) < 2^9*1000000^623 by decide +kernel)

theorem Z_lower : 940707/1000000 < (2:ℝ)^((-147:ℝ)/1667) ∧ (2:ℝ)^((-147:ℝ)/1667) < Z (558/100000) := by
  have rate : (2:ℝ)^((-147:ℝ)/1667) < Z (558/100000) := by
    unfold Z
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    norm_num [delta,eps,nu]
  refine ⟨?_,rate⟩
  apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 1667 ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num),Nat.cast_ofNat,div_mul_cancel₀ _ (by norm_num),
    Real.rpow_neg (by norm_num),Real.rpow_ofNat,div_pow,← one_div,
    div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
  simpa only [Nat.cast_ofNat,Nat.cast_mul,Nat.cast_pow] using
    (Nat.cast_lt (α := ℝ)).mpr (show (940707^1667*2^147 : ℕ) < 1000000^1667 by decide +kernel)

theorem strict_slack :
    B mu*(1+Z mu)/2 < 1 ∧
    forkMean mu < 1-6727408380564027/2000000000000000000000 ∧ Z mu < 1 := by
  have b : B mu < 10100459/10000000 := B_upper.1.trans B_upper.2
  have z : Z mu < 9407066/10000000 := Z_upper.1.trans Z_upper.2
  have hb : 0 < B mu := by unfold B; positivity
  have hz : 0 < Z mu := by unfold Z; positivity
  refine ⟨?_,?_,by linarith⟩
  · calc
      _ ≤ (10100459/10000000:ℝ)*(1+9407066/10000000)/2 := by gcongr
      _ < 1 := by norm_num
  unfold forkMean
  calc
    _ < (10100459/10000000:ℝ)/2+(10100459/10000000)^2*(1+9407066/10000000)/4 := by gcongr
    _ = _ := by norm_num

theorem root_exists :
    ∃ t : ℝ, mu < t ∧ t < 558/100000 ∧ forkMean t = 1 ∧ B t*(1+Z t)/2 < 1 ∧
      ∀ y, forkMean y = 1 → y = t := by
  have lo : forkMean mu < 1 := by linarith [strict_slack.2.1]
  have hi : 1 < forkMean (558/100000) := by
    have b := B_lower.1.trans B_lower.2
    have z := Z_lower.1.trans Z_lower.2
    unfold forkMean
    calc
      1 < (1010063/1000000:ℝ)/2+(1010063/1000000)^2*(1+940707/1000000)/4 := by norm_num
      _ ≤ _ := by gcongr
  have inc : StrictMono B := by
    intro x y h
    unfold B
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
      (mul_lt_mul_of_pos_left h (by norm_num [nu]))
  have iz : StrictMono Z := by
    intro x y h
    unfold Z
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
      (by unfold eps delta; linarith)
  have mono : StrictMono forkMean := by
    intro x y h
    have bp : 0 < B x := by unfold B; positivity
    have zp : 0 < Z x := by unfold Z; positivity
    have := inc h
    have := iz h
    unfold forkMean
    gcongr
  have cont : Continuous forkMean := by
    unfold forkMean B Z
    fun_prop (disch := norm_num)
  obtain ⟨t,bounds,e⟩ := intermediate_value_Ioo (show mu ≤ 558/100000 by norm_num [mu])
    cont.continuousOn ⟨lo,hi⟩
  refine ⟨t,bounds.1,bounds.2,e,?_,fun y hy => mono.injective (hy.trans e.symm)⟩
  have h : 1 < B t := by
    have := inc (show 0 < t from lt_trans (by norm_num [mu]) bounds.1)
    simpa [B] using this
  unfold forkMean at e
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ B t by linarith)
  linarith

end
end RhoFloor.Track114
