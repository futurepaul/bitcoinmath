module

public import RhoFloor.Frontier.Track90Rows
public import RhoFloor.Frontier.Track67Degree

@[expose] public section
noncomputable section
namespace RhoFloor.Track90
open Track67 Finset Module Submodule

/-- Degree-refined catalog including the empty subset. -/
abbrev Catalog (k : ℕ) := Σ j : Fin ((k+1)/2+1), Layer (Fin (k-1)) j.val ×
  (Σ i : Fin (k+1-2*j.val+1), Layer (Fin (k+1)) i.val)

theorem catalog_size (k : ℕ) : Fintype.card (Catalog k) = rowSum k := by
  have hc (n d : ℕ) : Fintype.card (Layer (Fin n) d) = n.choose d := by
    rw [← Nat.card_eq_fintype_card,Set.powersetCard.card,Nat.card_fin]
  unfold Catalog rowSum
  simp_rw [Fintype.card_sigma,Fintype.card_prod,hc]
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  rw [← Fin.sum_univ_eq_sum_range,Fintype.card_sigma]
  simp_rw [hc]

private theorem binomial_term {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (n i : ℕ) :
    (n.choose i : ℝ) * x^i * y^(n-i) ≤ (x+y)^n := by
  by_cases h : i ≤ n
  · rw [add_pow,mul_assoc,mul_comm (n.choose i : ℝ)]
    exact single_le_sum (s := range (n+1)) (f := fun a => x^a*y^(n-a)*(n.choose a : ℝ)) (fun i _ => by positivity) (show i ∈ range (n+1) from mem_range.mpr (by omega))
  rw [Nat.choose_eq_zero_of_lt (not_le.mp h)]
  simp; positivity

/-- For A free suffix positions, v suffix patch positions and w main
patch positions. Charging an extra choice of the final free bit gives
a binomial bound without any infinite-series truncation. -/
theorem suffix_charge {A v w N : ℕ} (hn : A+v ≤ N) {z : ℝ} (hz : 0 < z) :
    ((A+v-1).choose v : ℝ) * (N-A-v).choose w * 2^(A+v+2*w) * z^(v+w) ≤
      (1+4*z)^N * (2/(1+2*z))^A := by
  have h₁ := binomial_term (show 0 ≤ 2*z by positivity)
    (show 0 ≤ 1+2*z by positivity) (A+v) v
  rw [Nat.add_sub_cancel,show 2*z+(1+2*z) = 1+4*z by ring] at h₁
  have h₂ := binomial_term (show 0 ≤ 4*z by positivity) (show (0:ℝ) ≤ 1 by norm_num) (N-A-v) w
  rw [one_pow,mul_one,add_comm (4*z)] at h₂
  have h₃ : ((A+v-1).choose v : ℝ) ≤ (A+v).choose v := by
    exact_mod_cast Nat.choose_le_choose _ (Nat.sub_le _ _)
  have hs := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₃
    (show 0 ≤ (2*z)^v by positivity)) (show 0 ≤ (1+2*z)^A by positivity)
  have hh := mul_le_mul (hs.trans h₁) h₂ (by positivity) (by positivity)
  rw [← pow_add,show A+v+(N-A-v) = N by omega] at hh
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_right hh (show (0:ℝ) ≤ 2^A by positivity))
  rw [pow_add,pow_add,pow_mul,pow_add,mul_pow,mul_pow]
  ring_nf
  exact le_rfl

theorem row_charge {k i j : ℕ} (hw : i+2*j ≤ k+1) {z t : ℝ} (hz : 0 < z)
    (ht : 0 < t) (ht' : t ≤ 1) :
    ((k+1).choose i : ℝ) * (k-1).choose j * t^(k+1) ≤
      (1+t/z)^(k+1) * (1+t^2/z)^(k-1) * z^(i+j) := by
  have ha := binomial_term (show 0 ≤ t/z by positivity) (show (0:ℝ) ≤ 1 by norm_num) (k+1) i
  have hb := binomial_term (show 0 ≤ t^2/z by positivity) (show (0:ℝ) ≤ 1 by norm_num) (k-1) j
  rw [one_pow,mul_one,add_comm (t/z)] at ha
  rw [one_pow,mul_one,add_comm (t^2/z)] at hb
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le ht' hw) (by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul ha hb (by positivity) (by positivity))
    (show 0 ≤ z^(i+j) by positivity))
  rw [pow_add,pow_mul,div_pow,div_pow,pow_add]
  apply le_of_eq
  field_simp

theorem joint_charge {A v w N k i j : ℕ} (hn : A+v ≤ N) (degree : i+j = v+w)
    (hw : i+2*j ≤ k+1) {z t : ℝ} (hz : 0 < z) (ht : 0 < t) (ht' : t ≤ 1) :
    ((A+v-1).choose v : ℝ) * (N-A-v).choose w * 2^(A+v+2*w) *
      ((k+1).choose i * ((k-1).choose j : ℝ)) ≤
      (1+4*z)^N * (2/(1+2*z))^A * ((1+t/z)^(k+1)*(1+t^2/z)^(k-1)) / t^(k+1) := by
  rw [le_div_iff₀ (by positivity),mul_assoc _ ((k+1).choose i * ((k-1).choose j : ℝ))]
  have h := row_charge hw hz ht ht'
  rw [degree] at h
  apply le_trans (mul_le_mul_of_nonneg_left h (by positivity))
  rw [mul_comm _ (z^(v+w)),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (suffix_charge hn hz) (by positivity)

end RhoFloor.Track90
