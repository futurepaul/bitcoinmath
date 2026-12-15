module

public import RhoFloor.Frontier.Track93Log

@[expose] public section
noncomputable section
namespace RhoFloor.Track93
open Real

def entropy (x : ℝ) := (x * log (1/x) + (1-x) * log (1/(1-x))) / log 2

private theorem ln1469_0 :
    (531708833:ℝ)/10^9 + 2 * log 2 ≤ log (1/(1469/10000)) ∧
    log (1/(1469/10000)) ≤ (531708836:ℝ)/10^9 + 2 * log 2 := by
  have h := log_test_sound (z := (1031/3969)) (l := 531708833/10^9) (u := 531708836/10^9)
    (by decide +kernel)
  rw [show (1:ℝ)/(1469/10000) = (1+(((1031/3969):ℚ):ℝ))/(1-(((1031/3969):ℚ):ℝ)) * 2^2 by norm_num,
    Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
  push_cast at h ⊢
  exact ⟨add_le_add_left h.1 _,add_le_add_left h.2 _⟩

private theorem ln1469_1 :
    (158878504:ℝ)/10^9 + 0 * log 2 ≤ log (1/(8531/10000)) ∧
    log (1/(8531/10000)) ≤ (158878507:ℝ)/10^9 + 0 * log 2 := by
  have h := log_test_sound (z := (1469/18531)) (l := 158878504/10^9) (u := 158878507/10^9)
    (by decide +kernel)
  rw [show (1:ℝ)/(8531/10000) = (1+(((1469/18531):ℚ):ℝ))/(1-(((1469/18531):ℚ):ℝ)) * 2^0 by norm_num,
    Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
  push_cast at h ⊢
  exact ⟨add_le_add_left h.1 _,add_le_add_left h.2 _⟩

theorem entropy1469 :
    (6020278:ℝ)/10^7 ≤ entropy (1469/10000) ∧ entropy (1469/10000) ≤ (6020280:ℝ)/10^7 := by
  unfold entropy
  rw [show (1:ℝ) - (1469/10000) = (8531/10000) by norm_num]
  have p := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  rw [le_div_iff₀ p,div_le_iff₀ p]
  constructor <;> linarith only [ln1469_0,ln1469_1,log_two]

private theorem ln1643_0 :
    (419766891:ℝ)/10^9 + 2 * log 2 ≤ log (1/(1643/10000)) ∧
    log (1/(1643/10000)) ≤ (419766894:ℝ)/10^9 + 2 * log 2 := by
  have h := log_test_sound (z := (857/4143)) (l := 419766891/10^9) (u := 419766894/10^9)
    (by decide +kernel)
  rw [show (1:ℝ)/(1643/10000) = (1+(((857/4143):ℚ):ℝ))/(1-(((857/4143):ℚ):ℝ)) * 2^2 by norm_num,
    Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
  push_cast at h ⊢
  exact ⟨add_le_add_left h.1 _,add_le_add_left h.2 _⟩

private theorem ln1643_1 :
    (179485580:ℝ)/10^9 + 0 * log 2 ≤ log (1/(8357/10000)) ∧
    log (1/(8357/10000)) ≤ (179485583:ℝ)/10^9 + 0 * log 2 := by
  have h := log_test_sound (z := (1643/18357)) (l := 179485580/10^9) (u := 179485583/10^9)
    (by decide +kernel)
  rw [show (1:ℝ)/(8357/10000) = (1+(((1643/18357):ℚ):ℝ))/(1-(((1643/18357):ℚ):ℝ)) * 2^0 by norm_num,
    Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
  push_cast at h ⊢
  exact ⟨add_le_add_left h.1 _,add_le_add_left h.2 _⟩

theorem entropy1643 :
    (6444979:ℝ)/10^7 ≤ entropy (1643/10000) ∧ entropy (1643/10000) ≤ (6444981:ℝ)/10^7 := by
  unfold entropy
  rw [show (1:ℝ) - (1643/10000) = (8357/10000) by norm_num]
  have p := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  rw [le_div_iff₀ p,div_le_iff₀ p]
  constructor <;> linarith only [ln1643_0,ln1643_1,log_two]

private theorem ln3286_0 :
    (419766891:ℝ)/10^9 + 1 * log 2 ≤ log (1/(1643/5000)) ∧
    log (1/(1643/5000)) ≤ (419766894:ℝ)/10^9 + 1 * log 2 := by
  have h := log_test_sound (z := (857/4143)) (l := 419766891/10^9) (u := 419766894/10^9)
    (by decide +kernel)
  rw [show (1:ℝ)/(1643/5000) = (1+(((857/4143):ℚ):ℝ))/(1-(((857/4143):ℚ):ℝ)) * 2^1 by norm_num,
    Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
  push_cast at h ⊢
  exact ⟨add_le_add_left h.1 _,add_le_add_left h.2 _⟩

private theorem ln3286_1 :
    (398390193:ℝ)/10^9 + 0 * log 2 ≤ log (1/(3357/5000)) ∧
    log (1/(3357/5000)) ≤ (398390196:ℝ)/10^9 + 0 * log 2 := by
  have h := log_test_sound (z := (1643/8357)) (l := 398390193/10^9) (u := 398390196/10^9)
    (by decide +kernel)
  rw [show (1:ℝ)/(3357/5000) = (1+(((1643/8357):ℚ):ℝ))/(1-(((1643/8357):ℚ):ℝ)) * 2^0 by norm_num,
    Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
  push_cast at h ⊢
  exact ⟨add_le_add_left h.1 _,add_le_add_left h.2 _⟩

theorem entropy3286 :
    (9134895:ℝ)/10^7 ≤ entropy (1643/5000) ∧ entropy (1643/5000) ≤ (9134897:ℝ)/10^7 := by
  unfold entropy
  rw [show (1:ℝ) - (1643/5000) = (3357/5000) by norm_num]
  have p := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  rw [le_div_iff₀ p,div_le_iff₀ p]
  constructor <;> linarith only [ln3286_0,ln3286_1,log_two]

private theorem ln159537_0 :
    (449185046:ℝ)/10^9 + 2 * log 2 ≤ log (1/(159537/1000000)) ∧
    log (1/(159537/1000000)) ≤ (449185049:ℝ)/10^9 + 2 * log 2 := by
  have h := log_test_sound (z := (90463/409537)) (l := 449185046/10^9) (u := 449185049/10^9)
    (by decide +kernel)
  rw [show (1:ℝ)/(159537/1000000) = (1+(((90463/409537):ℚ):ℝ))/(1-(((90463/409537):ℚ):ℝ)) * 2^2 by norm_num,
    Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
  push_cast at h ⊢
  exact ⟨add_le_add_left h.1 _,add_le_add_left h.2 _⟩

private theorem ln159537_1 :
    (173802347:ℝ)/10^9 + 0 * log 2 ≤ log (1/(840463/1000000)) ∧
    log (1/(840463/1000000)) ≤ (173802350:ℝ)/10^9 + 0 * log 2 := by
  have h := log_test_sound (z := (159537/1840463)) (l := 173802347/10^9) (u := 173802350/10^9)
    (by decide +kernel)
  rw [show (1:ℝ)/(840463/1000000) = (1+(((159537/1840463):ℚ):ℝ))/(1-(((159537/1840463):ℚ):ℝ)) * 2^0 by norm_num,
    Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
  push_cast at h ⊢
  exact ⟨add_le_add_left h.1 _,add_le_add_left h.2 _⟩

theorem entropy159537 :
    (6332007:ℝ)/10^7 ≤ entropy (159537/1000000) ∧ entropy (159537/1000000) ≤ (6332009:ℝ)/10^7 := by
  unfold entropy
  rw [show (1:ℝ) - (159537/1000000) = (840463/1000000) by norm_num]
  have p := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  rw [le_div_iff₀ p,div_le_iff₀ p]
  constructor <;> linarith only [ln159537_0,ln159537_1,log_two]

private theorem ln187219_0 :
    (289181862:ℝ)/10^9 + 2 * log 2 ≤ log (1/(187219/1000000)) ∧
    log (1/(187219/1000000)) ≤ (289181865:ℝ)/10^9 + 2 * log 2 := by
  have h := log_test_sound (z := (62781/437219)) (l := 289181862/10^9) (u := 289181865/10^9)
    (by decide +kernel)
  rw [show (1:ℝ)/(187219/1000000) = (1+(((62781/437219):ℚ):ℝ))/(1-(((62781/437219):ℚ):ℝ)) * 2^2 by norm_num,
    Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
  push_cast at h ⊢
  exact ⟨add_le_add_left h.1 _,add_le_add_left h.2 _⟩

private theorem ln187219_1 :
    (207293577:ℝ)/10^9 + 0 * log 2 ≤ log (1/(812781/1000000)) ∧
    log (1/(812781/1000000)) ≤ (207293580:ℝ)/10^9 + 0 * log 2 := by
  have h := log_test_sound (z := (187219/1812781)) (l := 207293577/10^9) (u := 207293580/10^9)
    (by decide +kernel)
  rw [show (1:ℝ)/(812781/1000000) = (1+(((187219/1812781):ℚ):ℝ))/(1-(((187219/1812781):ℚ):ℝ)) * 2^0 by norm_num,
    Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
  push_cast at h ⊢
  exact ⟨add_le_add_left h.1 _,add_le_add_left h.2 _⟩

theorem entropy187219 :
    (6956174:ℝ)/10^7 ≤ entropy (187219/1000000) ∧ entropy (187219/1000000) ≤ (6956176:ℝ)/10^7 := by
  unfold entropy
  rw [show (1:ℝ) - (187219/1000000) = (812781/1000000) by norm_num]
  have p := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  rw [le_div_iff₀ p,div_le_iff₀ p]
  constructor <;> linarith only [ln187219_0,ln187219_1,log_two]

end RhoFloor.Track93
