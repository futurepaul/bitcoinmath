module
public import RhoFloor.Frontier.Track114

@[expose] public section
namespace RhoFloor.Track115
open Finset Module Track105 Track114
open scoped Classical
noncomputable section

def gain : ℝ := 4857/100000
def checks : ℝ := 1483/1000
def discount : ℝ := 1-2*gain
def mix : ℝ := 1237/200000
def beta : ℝ := (2:ℝ)^((1+checks)*mix)
def idle : ℝ := (2:ℝ)^(-delta+(delta+gain)*mix)
def late : ℝ := (2:ℝ)^(-discount*mix)
def rate : ℝ := 1-gain*mix

theorem beta_bound : beta < 1010702/1000000 := by
  refine lt_trans (b := (2:ℝ)^((61:ℝ)/3972)) ?_ ?_
  · unfold beta
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    norm_num [discount,delta,gain,checks,mix]
  apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3972 ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num),Nat.cast_ofNat,div_mul_cancel₀ _ (by norm_num),
    Real.rpow_ofNat,div_pow,lt_div_iff₀ (by positivity)]
  simpa only [Nat.cast_ofNat,Nat.cast_mul,Nat.cast_pow] using
    (Nat.cast_lt (α := ℝ)).mpr (show (2^61*1000000^3972 : ℕ) < 1010702^3972 by decide +kernel)

theorem idle_bound : idle < 940762/1000000 := by
  refine lt_trans (b := (2:ℝ)^((-305:ℝ)/3462)) ?_ ?_
  · unfold idle
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    norm_num [discount,delta,gain,checks,mix]
  apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3462 ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num),Nat.cast_ofNat,div_mul_cancel₀ _ (by norm_num),
    Real.rpow_neg (by norm_num),Real.rpow_ofNat,div_pow,← one_div,
    div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
  simpa only [Nat.cast_ofNat,Nat.cast_mul,Nat.cast_pow] using
    (Nat.cast_lt (α := ℝ)).mpr (show (1000000^3462 : ℕ) < 940762^3462*2^305 by decide +kernel)

theorem late_bound : late < 996137/1000000 := by
  refine lt_trans (b := (2:ℝ)^((-12:ℝ)/2149)) ?_ ?_
  · unfold late
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    norm_num [discount,delta,gain,checks,mix]
  apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2149 ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num),Nat.cast_ofNat,div_mul_cancel₀ _ (by norm_num),
    Real.rpow_neg (by norm_num),Real.rpow_ofNat,div_pow,← one_div,
    div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
  simpa only [Nat.cast_ofNat,Nat.cast_mul,Nat.cast_pow] using
    (Nat.cast_lt (α := ℝ)).mpr (show (1000000^2149 : ℕ) < 996137^2149*2^12 by decide +kernel)

theorem multiplier :
    beta*(1+idle)/2 < 490383008731/500000000000 ∧
    beta/2+beta^2*(late+idle)/4 < 999995556167383699/1000000000000000000 ∧
    (999995556167383699:ℚ)/1000000000000000000 < 1 ∧
    (1010702:ℚ)/2000000+(1010702/1000000)^2*(1+940762/1000000)/4 > 1 := by
  have b := beta_bound
  have z := idle_bound
  have t := late_bound
  have bp : 0 < beta := by unfold beta; positivity
  have zp : 0 < idle := by unfold idle; positivity
  have tp : 0 < late := by unfold late; positivity
  refine ⟨?_,?_,by norm_num,by norm_num⟩
  · calc
      _ < (1010702/1000000:ℝ)*(1+940762/1000000)/2 := by gcongr
      _ = _ := by norm_num
  calc
    _ < (1010702/1000000:ℝ)/2+(1010702/1000000)^2*(996137/1000000+940762/1000000)/4 := by gcongr
    _ = _ := by norm_num

theorem exact_rate :
    rate = 19993991891/20000000000 ∧ rate < 149959339/150000000 ∧
    1/rate = 20000000000/19993991891 := by norm_num [rate,gain,mix]

theorem thresholds :
    (1101:ℚ)/5000*(399/250)+1-2*(1101/5000) = 9110392/10000000 ∧
    (31581-8371*(399/250):ℚ)/20000 = 9110442/10000000 ∧
    max (9110392/10000000:ℚ) (9110442/10000000) < 91105/100000 ∧
    (91105:ℚ)/100000 = 18221/20000 ∧
    (1-5871/10000)/(2*(1+13/4))-gain = 11/1700000 ∧
    checks-(1-gain+13/17*(2777/4000)) = 143/212500 ∧
    (1-5522/10000:ℚ)/(2*(1+18/5)) = 2239/46000 ∧
    (43761:ℚ)/46000 < 1427/1500 := by norm_num [gain,checks]

theorem general_moment : 1+(2:ℝ)^(-(13/4)*sigma) < 2^((5871:ℝ)/10000) := by
  have e : (2:ℝ)^(-(13/4)*sigma) < 50220/100000 := by
    apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 16000 ≠ 0)).mp
    rw [← Real.rpow_mul_natCast (by norm_num),show -(13/4)*sigma*(↑(16000:ℕ)) = -15899 by
      norm_num [sigma],Real.rpow_neg (by norm_num),Real.rpow_ofNat,div_pow,← one_div,
      div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
    simpa only [Nat.cast_ofNat,Nat.cast_mul,Nat.cast_pow] using
      (Nat.cast_lt (α := ℝ)).mpr (show (100000:ℕ)^16000 < 50220^16000*2^15899 by decide +kernel)
  refine lt_trans (b := (150220:ℝ)/100000) (by linarith) ?_
  apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 10000 ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num),Nat.cast_ofNat,div_mul_cancel₀ _ (by norm_num),
    Real.rpow_ofNat,div_pow,div_lt_iff₀ (by positivity)]
  simpa only [Nat.cast_ofNat,Nat.cast_mul,Nat.cast_pow] using
    (Nat.cast_lt (α := ℝ)).mpr (show (150220:ℕ)^10000 < 2^5871*100000^10000 by decide +kernel)

theorem bare_moment : 1+(2:ℝ)^(-(18/5)*sigma) < 2^((2761:ℝ)/5000) := by
  have e : (2:ℝ)^(-(18/5)*sigma) < 46630/100000 := by
    apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 10000 ≠ 0)).mp
    rw [← Real.rpow_mul_natCast (by norm_num),show -(18/5)*sigma*(↑(10000:ℕ)) = -11007 by
      norm_num [sigma],Real.rpow_neg (by norm_num),Real.rpow_ofNat,div_pow,← one_div,
      div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
    simpa only [Nat.cast_ofNat,Nat.cast_mul,Nat.cast_pow] using
      (Nat.cast_lt (α := ℝ)).mpr (show (100000:ℕ)^10000 < 46630^10000*2^11007 by decide +kernel)
  refine lt_trans (b := (146630:ℝ)/100000) (by linarith) ?_
  apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 5000 ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num),Nat.cast_ofNat,div_mul_cancel₀ _ (by norm_num),
    Real.rpow_ofNat,div_pow,div_lt_iff₀ (by positivity)]
  simpa only [Nat.cast_ofNat,Nat.cast_mul,Nat.cast_pow] using
    (Nat.cast_lt (α := ℝ)).mpr (show (146630:ℕ)^5000 < 2^2761*100000^5000 by decide +kernel)

end
end RhoFloor.Track115
