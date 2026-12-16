module
public import RhoFloor.Frontier.Track97Motif

@[expose] public section
noncomputable section
namespace RhoFloor.Track97
open Real

-- Constant factors in the two initial lower bounds can be folded into U.
theorem hostile_ceiling (W P : ℕ → ℝ) {D T G U : ℝ} (L : ℕ)
    (hd : 0 ≤ D) (ht : 0 < T) (hg : 0 < G)
    (hp : ∀ i, 0 ≤ P i) (pack : ∀ i, 2048*P (i+1) ≤ P i)
    (keep : ∀ i, mu*W i - D*P i ≤ W (i+1))
    (scan : P 0 ≤ T) (publicBits : W L ≤ T)
    (initial : U ≤ W 0) (hidden : U ≤ G*P L) :
    U/T ≤ (1+4*D)*G^ceilingPower := by
  obtain ⟨h1,h2⟩ := geometric_loss W P D hd hp pack keep L
  obtain ⟨_,hl,hu⟩ := retention_factor
  have hm : 0 < mu := by linarith
  have hm1 := pow_le_one₀ hm.le hu (n := L)
  have hr : mu^L*U ≤ (1+4*D)*T := by
    have a := mul_le_mul_of_nonneg_left initial (show 0 ≤ mu^L by positivity)
    have b := mul_le_mul_of_nonneg_left scan hd
    have c := mul_le_mul_of_nonneg_right hm1 (mul_nonneg hd (hp 0))
    linarith only [a,b,c,h1,publicBits,mul_nonneg hd (hp L)]
  have hp1 : U/T ≤ (1+4*D)*(2:ℝ)^(beta*L) := by
    rw [rpow_mul_natCast (by norm_num), beta_factor, inv_pow, ← div_eq_mul_inv,
      div_le_div_iff₀ ht (by positivity)]
    linarith only [hr]
  have hp2 : U/T ≤ (1+4*D)*(G/(2:ℝ)^(11*(L:ℝ))) := by
    rw [rpow_mul_natCast (by norm_num), show (2:ℝ)^(11:ℝ) = 2048 by norm_num,
      ← mul_div_assoc, div_le_div_iff₀ ht (by positivity)]
    have a := mul_le_mul_of_nonneg_right hidden (show 0 ≤ (2048:ℝ)^L by positivity)
    have b := mul_le_mul_of_nonneg_left (h2.trans scan) hg.le
    linarith only [a,b,show 0 ≤ D*G*T by positivity]
  have h := mul_le_mul_of_nonneg_left (minimax (L := L) hg) (show 0 ≤ 1+4*D by positivity)
  rw [mul_min_of_nonneg _ _ (by positivity)] at h
  exact (le_min hp1 hp2).trans h

theorem budget_window {a c z d γ : ℝ} (hc : 0 ≤ c) (h : d ≤ min (a-c*z) z)
    (guess : a+2*c*z < γ) : (1+3*c)*d < γ := by
  rw [le_min_iff] at h
  linarith [mul_le_mul_of_nonneg_left h.2 hc]

theorem flat_capacity {G T U jobs : ℝ} (hg : 0 ≤ G) (ht : 0 < T)
    (issue : jobs ≤ T) (store : U ≤ G*jobs) : U/T ≤ G := by
  exact (div_le_iff₀ ht).mpr (store.trans (mul_le_mul_of_nonneg_left issue hg))

end RhoFloor.Track97
