module

public import RhoFloor.Frontier.Track94Logs

@[expose] public section
noncomputable section
namespace RhoFloor.Track94
open Track67 Finset
open scoped Classical

open Real

theorem entropy_crossing :
    binEntropy 0.2270921952 < (1-0.2270921952)*log 2 ∧
    (1-0.2270921953)*log 2 < binEntropy 0.2270921953 := by
  have a0 := checked_log 0.2270921952 2 9 (-0.096104836581) (-0.096104836579)
    (by unfold checkLog; decide +kernel)
  have b0 := checked_log (1-0.2270921952) 0 9 (-0.257595506849) (-0.257595506847)
    (by unfold checkLog; decide +kernel)
  have a1 := checked_log 0.2270921953 2 9 (-0.096104836141) (-0.096104836139)
    (by unfold checkLog; decide +kernel)
  have b1 := checked_log (1-0.2270921953) 0 9 (-0.257595506978) (-0.257595506977)
    (by unfold checkLog; decide +kernel)
  norm_num [binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog_def] at a0 a1 b0 b1 ⊢
  constructor <;> linarith [log_two_bounds]

theorem crossing_exists :
    ∃ r ∈ Set.Icc (0.2270921952:ℝ) 0.2270921953, binEntropy r = (1-r)*log 2 := by
  let f (x : ℝ) := binEntropy x - (1-x)*log 2
  have c : Continuous f := binEntropy_continuous.sub ((continuous_const.sub continuous_id).mul continuous_const)
  obtain ⟨r,h,e⟩ := intermediate_value_Icc (a := (0.2270921952:ℝ)) (b := 0.2270921953)
    (by norm_num) c.continuousOn (show (0:ℝ) ∈ Set.Icc _ _ from
      ⟨sub_nonpos.mpr entropy_crossing.1.le,sub_nonneg.mpr entropy_crossing.2.le⟩)
  exact ⟨r,h,sub_eq_zero.mp e⟩

private theorem log_support {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) :
    -x * log x ≤ -x * log a + (a-x) := by
  rcases hx.eq_or_lt with h|h
  · subst x; simp; exact ha.le
  have le := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos ha h)) h.le
  rw [Real.log_div ha.ne' h.ne',mul_sub x (a/x),mul_div_cancel₀ _ h.ne'] at le
  linarith

theorem entropy_tangent {x a : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1) (ha : 0 < a) (hb : a < 1) :
    binEntropy x ≤ -x * log a - (1-x)*log (1-a) := by
  simp only [binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog_def]
  linarith [log_support hx ha,log_support (sub_nonneg.mpr hy) (sub_pos.mpr hb)]

theorem identity_ceiling {x p r : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1)
    (hr : 0 < r) (third : r ≤ 1/3) (root : binEntropy r = (1-r)*log 2)
    (vol : p*log 2 ≤ binEntropy x) (cancel : p+x ≤ 1) :
    2+p-x ≤ 3-2*r := by
  rcases le_total r x with h|h
  · linarith
  have t := entropy_tangent hx hy hr (by linarith : r < 1)
  have l := Real.log_le_log (by positivity : 0 < 2*r) (show 2*r ≤ 1-r by linarith)
  rw [Real.log_mul (by norm_num) hr.ne'] at l
  simp only [binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog_def] at root
  apply le_of_mul_le_mul_right _ (Real.log_pos (by norm_num : (1:ℝ) < 2))
  linarith [mul_le_mul_of_nonneg_left l (sub_nonneg.mpr h)]

def splitEntropy (p r a : ℝ) :=
  (1-p)*binEntropy (a/(1-p)) + p*binEntropy ((r-a)/p)

theorem prefix_witness {a : ℝ} (ha : 0 ≤ a)
    (necessary : 0.7*log 2 ≤ splitEntropy 0.7 0.3 a) : 0.0011415 < a := by
  by_contra! h
  have a2 := checked_log 0.003805 8 9 (-0.026261843190) (-0.026261843188)
    (by unfold checkLog; decide +kernel)
  have b2 := checked_log (1-0.003805) 0 9 (-0.003812257429) (-0.003812257427)
    (by unfold checkLog; decide +kernel)
  have a3 := checked_log (0.2988585/0.7) 1 9 (-0.157962937256) (-0.157962937254)
    (by unfold checkLog; decide +kernel)
  have b3 := checked_log (1-(0.2988585/0.7)) 1 9 (0.136381078409) (0.136381078411)
    (by unfold checkLog; decide +kernel)
  have t := entropy_tangent (x := a/(1-0.7)) (a := 0.003805)
    (by positivity) (by rw [div_le_iff₀ (by norm_num)]; linarith) (by norm_num) (by norm_num)
  have u := entropy_tangent (x := (0.3-a)/0.7) (a := 0.2988585/0.7)
    (div_nonneg (by linarith) (by norm_num)) (by rw [div_le_iff₀ (by norm_num)]; linarith) (by norm_num) (by norm_num)
  unfold splitEntropy at necessary
  norm_num at a2 b2 a3 b3 t u necessary
  have slope : 0 ≤ -log (0.003805:ℝ) + log (1-0.003805) +
      log (0.2988585/0.7) - log (1-0.2988585/0.7) := by
    norm_num
    linarith [log_two_bounds]
  linarith [mul_nonneg (sub_nonneg.mpr h) slope,log_two_bounds]

end RhoFloor.Track94
