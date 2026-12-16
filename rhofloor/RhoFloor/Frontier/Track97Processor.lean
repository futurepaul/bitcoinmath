module
public import RhoFloor.Frontier.Track97Growth

@[expose] public section
noncomputable section
namespace RhoFloor.Track97
open Real Filter Finset Topology

-- Sum first over genuine accepting prefixes. Each has its own remaining capacity.
theorem forced_suffix {P : Type} [Fintype P] (left : P → ℕ) (weight : P → ℕ) :
    ∑ p, ∑ z : Fin (left p) → Bool, (if z = (fun _ => false) then weight p else 0) =
      ∑ p, weight p := by simp

theorem chunk_fill {J H L G m p c : ℕ} (used : Fin c → ℕ)
    (record : H = 1+L+G) (space : 2*(1+L+G) < J)
    (roll : ∀ i, J < used i + H)
    (bill : ∑ i, used i ≤ (1+L)*m + p) :
    (c+1)*J ≤ J + 2*((1+L)*m+p) := by
  have h : ∑ _i : Fin c, J ≤ ∑ i, 2*used i := by
    apply sum_le_sum
    intro i _
    have := roll i
    omega
  rw [← mul_sum] at h
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
  rw [add_mul, one_mul]
  omega

theorem pin_filler (a : ZMod 2) (k : ℕ) :
    (∑ z : Fin k → Bool, if z = (fun _ => false) then a else 0) = a ∧
    (∑ _b : Bool, a) = 0 := by
  constructor
  · simp
  simp only [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul]
  rw [CharP.cast_eq_zero (ZMod 2) 2, zero_mul]

theorem contraction {H I P : Type} [Fintype H] [Fintype I] [DecidableEq I] [Fintype P]
    (test : H → I → P → ZMod 2) :
    ∑ h, ∑ f : I → P, ∏ i, test h i (f i) = ∑ h, ∏ i, ∑ p, test h i p := by
  classical
  simp_rw [prod_univ_sum]
  simp

theorem weight_claims {I P : Type} [Fintype I] [DecidableEq I] [Fintype P] (α : ZMod 2)
    (e : I → P → ℕ) (N : I → P → ℕ) :
    ∑ f : I → P, α^(∑ i, e i (f i)) * ∏ i, (N i (f i) : ZMod 2) =
    ∏ i, ∑ p, α^(e i p) * (N i p : ZMod 2) := by
  classical
  simp_rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib, prod_univ_sum]
  simp

theorem diagonal (z count : ZMod 2) (genuine : z = 1+count) (evaluation : count = z) :
    False := by
  rw [evaluation] at genuine
  exact one_ne_zero (add_right_cancel (genuine.symm.trans (zero_add z).symm))

theorem private_growth {a c z ρ pG pT : ℝ} (h : c*z < a/4)
    (hg : 3*a/2 + pG*ρ < 1/4) (ht : 13*a/4 + pT*ρ < 2) :
    a+2*c*z < 3*a/2 ∧ c*z+2*(a+2*c*z) < 13*a/4 ∧
    Tendsto (fun n : ℝ => n^(a+2*c*z+pG*ρ) / n^((1:ℝ)/4)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℝ => n^(2*a+5*c*z+pT*ρ) / n^(2:ℝ)) atTop (𝓝 0) := by
  refine ⟨by linarith, by linarith, power_ratio ?_, power_ratio ?_⟩ <;> linarith

theorem public_saving {a c z b p ρ : ℝ}
    (h : 2*b+p*ρ < min (a-c*z) (min z (1+b))) :
    Tendsto (fun n : ℝ =>
      ((n^(-a+c*z) + n^(-z) + n^(-(1+b))) * n^(p*ρ)) / n^(-2*b))
      atTop (𝓝 0) := by
  simp only [lt_min_iff] at h
  have t := ((power_ratio (show -a+c*z+p*ρ < -2*b by linarith)).add
    (power_ratio (show -z+p*ρ < -2*b by linarith))).add
      (power_ratio (show -(1+b)+p*ρ < -2*b by linarith))
  rw [zero_add, zero_add] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with n hn
  simp only [rpow_add hn, add_mul, add_div]

theorem enumeration_time (p : ℝ) :
    ∀ᶠ n : ℝ in atTop, n^p*(2:ℝ)^√n ≤ (2:ℝ)^(2*√n) := by
  filter_upwards [poly_batch p 1 (show 0 < (1:ℝ)/2 by norm_num) one_pos] with n hn
  rw [one_mul, ← sqrt_eq_rpow] at hn
  rw [two_mul, rpow_add (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_right hn (by positivity)

theorem joint_verifier {jobs n : ℕ} (hj : jobs ≤ n)
    (steps : Fin jobs → ℕ) (h : ∀ i, steps i ≤ n^20) :
    (∑ i, steps i) + n^100 ≤ n^21 + n^100 := by
  have he : ∑ i, steps i ≤ ∑ _i : Fin jobs, n^20 := sum_le_sum fun i _ => h i
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at he
  rw [show n^21 = n*n^20 by ring]
  exact Nat.add_le_add_right (he.trans (Nat.mul_le_mul_right _ hj)) _

theorem parity_paths {I P : Type} [Fintype I] [DecidableEq I] [Fintype P] (accept : I → P → ZMod 2) :
    ∑ tape : I → P, ∏ i, accept i (tape i) = ∏ i, ∑ path, accept i path := by
  classical
  rw [prod_univ_sum]
  simp

end RhoFloor.Track97
