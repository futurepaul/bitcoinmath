module
public import RhoFloor.Frontier.Track97Growth

@[expose] public section
noncomputable section
namespace RhoFloor.Track97
open Real Filter Topology

def bits (n : ℕ) : ℝ := ⌈logb 2 (n:ℝ)⌉₊
def scale (K n : ℕ) : ℝ := bits n ^ K

theorem bits_top : Tendsto bits atTop atTop := by
  exact tendsto_atTop_mono (fun n => Nat.le_ceil (logb 2 (n:ℝ)))
    ((tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp tendsto_natCast_atTop_atTop)

theorem scale_top {K : ℕ} (hk : 1 ≤ K) : Tendsto (scale K) atTop atTop := by
  unfold scale
  simpa [Function.comp_def] using
    (tendsto_rpow_atTop (show 0 < (K:ℝ) by exact_mod_cast hk)).comp bits_top

theorem choose_scale {σ ρ δ : ℝ} (hs : 0 < σ) (hsr : σ < ρ) (hd : 0 < δ) :
    ∃ K : ℕ, 1 ≤ K ∧ 1 < K*σ ∧ 1 < K*ρ ∧ 1/2 < K*δ := by
  obtain ⟨K,hK⟩ := exists_nat_gt (max (1/σ) ((1/2)/δ))
  rw [max_lt_iff, div_lt_iff₀ hs, div_lt_iff₀ hd] at hK
  have hp : 0 < (K:ℝ) := pos_of_mul_pos_left (by linarith : 0 < K*σ) hs.le
  exact ⟨K,by exact_mod_cast hp,hK.1,hK.1.trans (by gcongr),hK.2⟩

-- The quarter power is a separate record target. The half power alone
-- suffices for both integer length and guess caps.
theorem both_caps {a c z pG ρ : ℝ} (half : a+2*c*z+pG*ρ < 1/2) (C : ℝ) :
    ∀ᶠ N : ℝ in atTop, ∀ len guesses : ℕ,
      max (len:ℝ) (guesses:ℝ) ≤ C*N^(a+2*c*z+pG*ρ) →
      len ≤ ⌊√N⌋₊ ∧ guesses ≤ ⌊√N⌋₊ := by
  filter_upwards [absorb C half] with N h
  rw [← sqrt_eq_rpow] at h
  intro len guesses hmax
  exact ⟨Nat.le_floor ((le_max_left _ _).trans (hmax.trans h.le)),
    Nat.le_floor ((le_max_right _ _).trans (hmax.trans h.le))⟩

theorem record_slack {a c z pG ρ σ : ℝ} (hs : 0 < σ) (hsr : σ < ρ)
    (quarter : a+2*c*z+pG*ρ < 1/4) :
    0 < ρ ∧ a+2*c*z+pG*ρ < 1/2 ∧
    Tendsto (fun N : ℝ => N^(a+2*c*z+pG*ρ)/N^((1:ℝ)/4)) atTop (𝓝 0) :=
  ⟨hs.trans hsr,by linarith,power_ratio quarter⟩

theorem eval_ratio {δ b p ρ C : ℝ} (hp : 0 ≤ p) (hc : 0 < C)
    (slack : δ+p*ρ < b) (w : ℝ → ℝ) (hw : ∀ᶠ N in atTop, 0 ≤ w N ∧ w N ≤ C*N^ρ) :
    Tendsto (fun N : ℝ => N^(δ-b)*(w N)^p) atTop (𝓝 0) := by
  have t := (power_ratio slack).const_mul (C^p)
  rw [mul_zero] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t ?_ ?_
  · filter_upwards [hw, eventually_gt_atTop 0] with N hn h
    have := hn.1
    positivity
  filter_upwards [hw, eventually_gt_atTop 0] with N hn h
  have hv := rpow_le_rpow hn.1 hn.2 hp
  calc
    _ ≤ N^(δ-b)*(C*N^ρ)^p := mul_le_mul_of_nonneg_left hv (by positivity)
    _ = _ := by
      rw [rpow_sub h, mul_rpow hc.le (by positivity), ← rpow_mul h.le,
        rpow_add h δ, mul_comm ρ]
      ring

theorem absorb_batches {K : ℕ} {σ : ℝ} (hk : 1 < K*σ) (A : ℝ) (ha : 0 ≤ A) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^A ≤ (2:ℝ)^(scale K n ^ σ) := by
  filter_upwards [eventually_ge_atTop 1, bits_top.eventually (absorb A hk)] with n hn h
  have h0 : (0:ℝ) < n := by exact_mod_cast hn
  have m : 0 ≤ bits n := by unfold bits; positivity
  rw [rpow_one] at h
  unfold scale
  rw [← rpow_natCast_mul m]
  calc
    _ = (2:ℝ)^(A*logb 2 n) := by
      rw [mul_comm, rpow_mul (by norm_num : (0:ℝ) ≤ 2), rpow_logb (by norm_num) (by norm_num) h0]
    _ ≤ _ := rpow_le_rpow_of_exponent_le (by norm_num)
      ((mul_le_mul_of_nonneg_left (Nat.le_ceil _) ha).trans h.le)

theorem qp_clock {K : ℕ} (hk : 1 ≤ K) {p : ℝ} (hp : 0 ≤ p) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^p*(2:ℝ)^√(scale K n) ≤ (2:ℝ)^(bits n ^ (K+1)) := by
  filter_upwards [eventually_ge_atTop 1, bits_top.eventually (eventually_ge_atTop (p+1))]
    with n hn h
  have h0 : (0:ℝ) < n := by exact_mod_cast hn
  have hb : 1 ≤ bits n := by linarith
  have hN : bits n ≤ scale K n := by
    simpa [scale] using pow_le_pow_right₀ hb hk
  have hroot : √(scale K n) ≤ scale K n := by
    rw [sqrt_eq_rpow]
    simpa using rpow_le_rpow_of_exponent_le (hb.trans hN) (show (1:ℝ)/2 ≤ 1 by norm_num)
  have e : (n:ℝ)^p = (2:ℝ)^(p*logb 2 n) := by
    rw [mul_comm, rpow_mul (by norm_num : (0:ℝ) ≤ 2), rpow_logb (by norm_num) (by norm_num) h0]
  rw [e, ← rpow_add (by norm_num : (0:ℝ) < 2), pow_succ]
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  have h1 := mul_le_mul_of_nonneg_left ((show logb 2 n ≤ bits n from Nat.le_ceil _).trans hN) hp
  have h2 := mul_le_mul_of_nonneg_left h (show 0 ≤ scale K n by linarith)
  change _ ≤ scale K n * bits n
  linarith

def replicas (K n : ℕ) (ρ t : ℝ) := t*(2:ℝ)^(⌈scale K n ^ ρ⌉₊ : ℝ)

theorem storage {K : ℕ} {ρ δ : ℝ} (hr : 1 < K*ρ) (hd : 0 ≤ δ)
    (t : ℕ → ℝ) (ht : ∀ n, 0 < t n) :
    Tendsto (fun n : ℕ => t n * n * scale K n ^ δ / replicas K n ρ (t n)) atTop (𝓝 0) := by
  have hpoly : ∀ᶠ n : ℕ in atTop, scale K n ≤ (n:ℝ) := by
    have b := poly_batch K 2 one_pos (by norm_num)
    filter_upwards [eventually_ge_atTop 1, bits_top.eventually b] with n hn h
    rw [rpow_one, rpow_natCast] at h
    have hn0 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hceil : bits n ≤ logb 2 n + 1 :=
      (Nat.ceil_lt_add_one (div_nonneg (log_nonneg hn0) (log_nonneg (by norm_num)))).le
    have h2 := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hceil
    rw [rpow_add (by norm_num), rpow_one, rpow_logb (by norm_num) (by norm_num)
      (show (0:ℝ) < n by linarith)] at h2
    unfold scale
    linarith
  have t0 := (power_ratio (show 1+δ < 2+δ by linarith)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t0 ?_ ?_
  · filter_upwards with n
    have := ht n
    unfold replicas scale bits
    positivity
  filter_upwards [eventually_ge_atTop 1, hpoly, absorb_batches hr (2+δ) (by positivity)]
    with n hn hnN h
  have ht0 := ht n
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hp : 0 ≤ scale K n := by unfold scale bits; positivity
  unfold replicas
  rw [mul_assoc, mul_div_mul_left _ _ ht0.ne']
  simp only [Function.comp_apply, rpow_add hn0 1, rpow_one]
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (rpow_le_rpow hp hnN hd) hn0.le)
    (by positivity) (h.trans (rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)))

def wordBits (n : ℕ) (R : ℝ) : ℝ := ⌈20*logb 2 ((n:ℝ)*R)⌉₊

theorem word_budget {K : ℕ} {ρ σ : ℝ} (hk : 1 ≤ K) (hr : 1 < K*ρ)
    (hs : 0 < σ) (hsr : σ < ρ) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 1 ≤ t → t ≤ (2:ℝ)^(scale K n ^ σ) →
      let Y := scale K n ^ ρ
      let R := replicas K n ρ t
      Y ≤ logb 2 R ∧ logb 2 R ≤ 3*Y ∧ 20*Y ≤ wordBits n R ∧ wordBits n R ≤ 81*Y := by
  filter_upwards [eventually_ge_atTop 1, (scale_top hk).eventually (eventually_ge_atTop 1),
    absorb_batches hr 1 zero_le_one] with n hn hN h
  intro t ht ht'
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h2 : 1 ≤ scale K n ^ ρ := one_le_rpow hN (hs.trans hsr).le
  have ht0 : 0 < t := by linarith
  have hn0 : (0:ℝ) < n := by linarith
  have hlog (v r : ℝ) (hv : 1 ≤ v) (e : v ≤ (2:ℝ)^r) : 0 ≤ logb 2 v ∧ logb 2 v ≤ r := by
    have hu := (logb_le_logb (by norm_num : (1:ℝ) < 2)
      (show 0 < v by linarith) (by positivity)).mpr e
    rw [logb_rpow (by norm_num) (by norm_num)] at hu
    exact ⟨div_nonneg (log_nonneg hv) (log_nonneg (by norm_num)),hu⟩
  rw [rpow_one] at h
  obtain ⟨hl,hu⟩ := hlog n _ h1 h
  obtain ⟨tl,tu⟩ := hlog t _ ht ht'
  have ts := tu.trans (rpow_le_rpow_of_exponent_le hN hsr.le)
  have hc := Nat.ceil_lt_add_one (show 0 ≤ scale K n ^ ρ by linarith)
  have hc' := Nat.le_ceil (scale K n ^ ρ)
  let R := replicas K n ρ t
  have hR : scale K n ^ ρ ≤ logb 2 R ∧ logb 2 R ≤ 3*scale K n ^ ρ := by
    unfold R replicas
    rw [logb_mul ht0.ne' (by positivity), logb_rpow (by norm_num) (by norm_num)]
    constructor <;> linarith
  refine ⟨hR.1,hR.2,?_⟩
  change 20*scale K n ^ ρ ≤ wordBits n R ∧ wordBits n R ≤ _
  unfold wordBits
  have hp : 0 < R := by unfold R replicas; positivity
  rw [logb_mul hn0.ne' hp.ne']
  constructor
  · exact le_trans (by linarith [hR.1]) (Nat.le_ceil _)
  have he := Nat.ceil_lt_add_one (show 0 ≤ 20*(logb 2 n + logb 2 R) by linarith [hR.1])
  linarith [hR.2]

end RhoFloor.Track97
