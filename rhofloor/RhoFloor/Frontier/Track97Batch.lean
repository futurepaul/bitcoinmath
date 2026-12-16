module
public import RhoFloor.Frontier.Track97Growth

@[expose] public section
noncomputable section
namespace RhoFloor.Track97
open Real Filter Topology

def processors (A h : ℝ) := ((2:ℝ)^h)^(⌈A⌉₊+2)

theorem batch_range {A : ℝ} (ha : 0 ≤ A) :
    ∀ᶠ h : ℝ in atTop, ∀ t : ℝ, t ≤ (4*(2:ℝ)^h*(h+1))^A →
      t*(2:ℝ)^h ≤ processors A h := by
  filter_upwards [eventually_ge_atTop (1:ℝ), poly_batch A (8^A) one_pos (by positivity)]
    with h hh hp
  rw [rpow_one] at hp
  have hq := one_le_rpow (by norm_num : (1:ℝ) ≤ 2) (show 0 ≤ h by linarith)
  intro t ht
  have h1 : 4*(2:ℝ)^h*(h+1) ≤ (8*h)*(2:ℝ)^h := by nlinarith
  have h2 := rpow_le_rpow_of_exponent_le hq (Nat.le_ceil A)
  rw [rpow_natCast] at h2
  have hh0 : 0 < h := by linarith
  calc
    _ ≤ ((8*h)*(2:ℝ)^h)^A * (2:ℝ)^h := by
      exact mul_le_mul_of_nonneg_right (ht.trans (rpow_le_rpow (by positivity) h1 ha)) (by positivity)
    _ = (8^A*h^A)*((2:ℝ)^h)^A*(2:ℝ)^h := by
      rw [mul_rpow (by positivity) (by positivity), mul_rpow (by positivity) (by positivity)]
    _ ≤ (2:ℝ)^h*((2:ℝ)^h)^⌈A⌉₊*(2:ℝ)^h := by gcongr
    _ = _ := by unfold processors; rw [pow_add]; ring

theorem last_group {A η b : ℝ} (ha : 0 ≤ A) (hb : 3+η < b) :
    (∀ᶠ h : ℝ in atTop, ∀ t d j l : ℝ, 0 ≤ t → t ≤ (4*(2:ℝ)^h*(h+1))^A →
      1 ≤ d → processors A h ≤ j → h^b ≤ l →
      t*(2:ℝ)^h*h^(1+η)/(d*j*l) ≤ h^(3+η-b)) ∧
    Tendsto (fun h : ℝ => h^(3+η-b)) atTop (𝓝 0) := by
  constructor
  · filter_upwards [batch_range ha, eventually_ge_atTop (1:ℝ)] with h ht hh
    intro t d j l _ hT hd hj hl
    have hh0 : 0 < h := by linarith
    have h0 : 0 < processors A h := by unfold processors; positivity
    have hj0 := h0.trans_le hj
    have hl0 := lt_of_lt_of_le (show 0 < h^b by positivity) hl
    have hd0 : 0 < d := by linarith
    rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ processors A h * h^(3+η) := by
        exact mul_le_mul (ht t hT) (rpow_le_rpow_of_exponent_le hh (by linarith))
          (by positivity) h0.le
      _ = h^(3+η-b)*(1*processors A h*h^b) := by rw [rpow_sub hh0]; field_simp
      _ ≤ _ := by gcongr
  · simpa only [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.mpr hb)

theorem descend {x : ℕ → ℝ} {h a η A : ℝ} (hh : 1 ≤ h) (ha : h^(-a/2) ≤ 1/2)
    (init : x 0 ≤ h^A) (step : ∀ i, x (i+1) ≤ h^(-a/2)*x i+h^(2*η)) (L : ℕ) :
    x L ≤ h^(A-L*a/2)+2*h^(2*η) := by
  have hh0 : 0 < h := by linarith
  induction L with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, zero_div, sub_zero]
    exact init.trans (le_add_of_nonneg_right (by positivity))
  | succ i ih =>
    rw [Nat.cast_succ, show A-((i:ℝ)+1)*a/2 = -a/2+(A-i*a/2) by ring, rpow_add hh0]
    have h1 := mul_le_mul_of_nonneg_right ha (show 0 ≤ h^(2*η) by positivity)
    have h2 := mul_le_mul_of_nonneg_left ih (show 0 ≤ h^(-a/2) by positivity)
    linarith only [step i,h1,h2]

theorem fixed_rounds {A a η b δ : ℝ} (ha : 0 < a) (he : 0 < η)
    (hd : 0 < δ) (slack : 2*η < b*δ) :
    ∃ L : ℕ, ∀ᶠ h : ℝ in atTop, ∀ (x : ℕ → ℝ) (l : ℝ), h^b ≤ l →
      x 0 ≤ h^A → (∀ i, x (i+1) ≤ h^(-a/2)*x i+h^(2*η)) → x L < l^δ := by
  obtain ⟨L,hL⟩ := exists_nat_gt (2*A/a)
  rw [div_lt_iff₀ ha] at hL
  refine ⟨L,?_⟩
  have ht := tendsto_rpow_neg_atTop (show 0 < a/2 by linarith)
  filter_upwards [eventually_ge_atTop (1:ℝ), absorb 3 slack,
    ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with h hh hs hh'
  intro x l hl init step
  rw [← neg_div] at hh'
  have h0 : 0 < h := by linarith
  have h1 := descend hh hh'.le init step L
  have h2 := rpow_le_rpow_of_exponent_le hh (show A-L*a/2 ≤ 2*η by linarith)
  rw [rpow_mul h0.le b] at hs
  exact lt_of_lt_of_le (by linarith only [h1,h2,hs]) (rpow_le_rpow (by positivity) hl hd.le)

theorem descent_window (A : ℝ) {b ξ : ℝ} (hξ : 0 < ξ) (h : 1 < b*ξ) :
    ∀ᶠ u : ℝ in atTop, ∀ j l : ℝ, j ≤ ((2:ℝ)^u)^(⌈A⌉₊+4) → u^b ≤ l →
      j ≤ (2:ℝ)^(l^ξ) := by
  filter_upwards [eventually_gt_atTop (0:ℝ), absorb ((↑(⌈A⌉₊+4 : ℕ)):ℝ) h] with u hu h1
  intro j l hj hl
  rw [rpow_one, rpow_mul hu.le] at h1
  refine hj.trans ?_
  rw [← rpow_mul_natCast (by norm_num), mul_comm]
  exact rpow_le_rpow_of_exponent_le (by norm_num)
    (h1.le.trans (rpow_le_rpow (by positivity) hl hξ.le))

end RhoFloor.Track97
