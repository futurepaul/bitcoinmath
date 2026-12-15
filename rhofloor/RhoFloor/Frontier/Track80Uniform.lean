module

public import RhoFloor.Frontier.Track80Cayley

/-! Sharp CD(K,∞) and CD(0,N) constants. A common test function attains both. -/

@[expose] public section
noncomputable section
namespace RhoFloor.Track80.Cayley
open RhoFloor.Track67 Finset
variable {r : ℕ}

def Sharp (w : Obs r) (K N : ℝ) :=
  (∀ g : Obs r, g 0 = 0 → K * gamma w g g 0 ≤ iter w g 0 ∧
    (lap w g 0)^2 ≤ N * iter w g 0) ∧
  ∃ g : Obs r, g 0 = 0 ∧ 0 < gamma w g g 0 ∧ 0 < iter w g 0 ∧
    K * gamma w g g 0 = iter w g 0 ∧ (lap w g 0)^2 = N * iter w g 0

theorem optimal {w : Obs r} {K N : ℝ} (h : Sharp w K N) (k d : ℝ)
    (hk : ∀ g : Obs r, g 0 = 0 → k * gamma w g g 0 ≤ iter w g 0)
    (hd : ∀ g : Obs r, g 0 = 0 → (lap w g 0)^2 ≤ d * iter w g 0) :
    k ≤ K ∧ N ≤ d := by
  obtain ⟨g,hg,hp,hq,e,u⟩ := h.2
  exact ⟨(mul_le_mul_iff_left₀ hp).mp ((hk g hg).trans_eq e.symm),
    (mul_le_mul_iff_left₀ hq).mp (u.symm.trans_le (hd g hg))⟩

def spike (r : ℕ) : Obs r := fun x => 1 - if x = 0 then 1 else 0

theorem spike_data (r : ℕ) :
    spike r 0 = 0 ∧ total (spike r) = size r-1 ∧ energy (spike r) = size r-1 := by
  have e : total (spike r) = size r-1 := by
    unfold total spike
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,cube_card]
    simp
  refine ⟨by simp [spike],e,Eq.trans ?_ e⟩
  apply sum_congr rfl
  intro x _
  unfold spike; split <;> norm_num

theorem cs (g : Obs r) (hg : g 0 = 0) : total g ^ 2 ≤ (size r-1)*energy g := by
  have e (x : Cube r) : spike r x * g x = g x := by
    by_cases h : x = 0 <;> simp [spike,h,hg]
  have h := sum_mul_sq_le_sq_mul_sq univ (spike r) g
  simp_rw [e] at h
  rw [← (spike_data r).2.2]
  exact h

def dimension (r : ℕ) := 4*(size r-1)/(size r+2)

private theorem cd {M t S Q : ℝ} (hm : 1 < M) (e : S^2 ≤ (M-1)*Q) :
    t*(M+2)/2*(t*Q/2) ≤ t^2*(3*M*Q-2*S^2)/4 ∧
    (t*S)^2 ≤ 4*(M-1)/(M+2)*(t^2*(3*M*Q-2*S^2)/4) := by
  have z := sub_nonneg.mpr e
  constructor
  · linarith only [mul_nonneg (sq_nonneg t) z]
  rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith : 0 < M+2)]
  linarith only [mul_nonneg (mul_nonneg (sq_nonneg t) (by linarith : 0 ≤ M)) z]

private theorem attain {M t : ℝ} (hm : 1 < M) (ht : 0 < t) :
    0 < t*(M-1)/2 ∧ 0 < t^2*(3*M*(M-1)-2*(M-1)^2)/4 ∧
    t*(M+2)/2*(t*(M-1)/2) = t^2*(3*M*(M-1)-2*(M-1)^2)/4 ∧
    (t*(M-1))^2 = 4*(M-1)/(M+2)*(t^2*(3*M*(M-1)-2*(M-1)^2)/4) := by
  have : 0 < M-1 := by linarith
  have hm' : 0 < M := by linarith
  rw [show 3*M*(M-1)-2*(M-1)^2 = (M+2)*(M-1) by ring]
  refine ⟨by positivity,by positivity,by ring,?_⟩
  field_simp

theorem size_gt (hr : 1 ≤ r) : 1 < size r := by
  exact one_lt_pow₀ (by norm_num : (1:ℝ) < 2) (by omega)

theorem uniform_sharp (hr : 1 ≤ r) (w : Obs r) {t : ℝ} (ht : 0 < t) (hw : ∀ a ≠ 0, w a = t) :
    Sharp w (t*(size r+2)/2) (dimension r) := by
  have hm := size_gt hr
  constructor
  · intro g hg
    obtain ⟨e1,e2,e3⟩ := uniform_moments w g hg hw
    rw [e1,e2,e3]
    exact cd hm (cs g hg)
  obtain ⟨h0,h1,h2⟩ := spike_data r
  obtain ⟨e1,e2,e3⟩ := uniform_moments w _ h0 hw
  refine ⟨_,h0,?_⟩
  rw [e1,e2,e3,h1,h2]
  exact attain hm ht

theorem bounded_dimension (hr : 1 ≤ r) : dimension r < 4 := by
  have := size_gt hr
  rw [dimension,div_lt_iff₀ (by linarith : 0 < size r+2)]
  linarith

def complete (r : ℕ) : Obs r := fun _ => 1/size r
def loopless (r : ℕ) : Obs r := fun a => if a = 0 then 0 else 1/(size r-1)

theorem complete_walk (hr : 1 ≤ r) :
    Sharp (complete r) (1/2+1/size r) (dimension r) := by
  have hm := size_gt hr
  have he : 1/size r*(size r+2)/2 = 1/2+1/size r := by
    have : 0 < size r := by linarith
    field_simp
  rw [← he]
  exact uniform_sharp hr _ (by unfold size; positivity) (fun _ _ => rfl)

theorem loopless_walk (hr : 1 ≤ r) :
    Sharp (loopless r) ((size r+2)/(2*(size r-1))) (dimension r) ∧
    1/2+1/size r < (size r+2)/(2*(size r-1)) := by
  have hm := size_gt hr
  have h : 0 < size r-1 := by linarith
  have hh : 0 < size r := by linarith
  constructor
  · rw [show (size r+2)/(2*(size r-1)) = 1/(size r-1)*(size r+2)/2 by field_simp]
    exact uniform_sharp hr _ (by positivity) (fun _ ha => by simp [loopless,ha])
  field_simp
  linarith

end RhoFloor.Track80.Cayley
