module

public import RhoFloor.Frontier.Track90Log

@[expose] public section
noncomputable section
namespace RhoFloor.Track90
open Track67 Finset Module Submodule

private theorem lg1 : 2.76590192 ≤ lg (1/(0.1470214)) ∧ lg (1/(0.1470214)) ≤ 2.76590195 := by
  have h := log_interval (1/(0.1470214)) 2.76590192 2.76590195 2 (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem lg2 : 0.22941853 ≤ lg (1/(1-(0.1470214))) ∧ lg (1/(1-(0.1470214))) ≤ 0.22941856 := by
  have h := log_interval (1/(1-(0.1470214))) 0.22941853 0.22941856 0 (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem ent2 : 0.60233586 ≤ entropy (0.1470214) ∧ entropy (0.1470214) ≤ 0.60233591 := by
  unfold entropy
  constructor <;> linarith [lg1.1,lg1.2,lg2.1,lg2.2]

private theorem lg3 : 2.74747000 ≤ lg (1/(0.1489118)) ∧ lg (1/(0.1489118)) ≤ 2.74747003 := by
  have h := log_interval (1/(0.1489118)) 2.74747000 2.74747003 2 (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem lg4 : 0.23261943 ≤ lg (1/(1-(0.1489118))) ∧ lg (1/(1-(0.1489118))) ≤ 0.23261946 := by
  have h := log_interval (1/(1-(0.1489118))) 0.23261943 0.23261946 0 (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem ent4 : 0.60711035 ≤ entropy (0.1489118) ∧ entropy (0.1489118) ≤ 0.60711040 := by
  unfold entropy
  constructor <;> linarith [lg3.1,lg3.2,lg4.1,lg4.2]

private theorem lg5 : 4.27058661 ≤ lg (1/(0.0518114)) ∧ lg (1/(0.0518114)) ≤ 4.27058664 := by
  have h := log_interval (1/(0.0518114)) 4.27058661 4.27058664 4 (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem lg6 : 0.07675403 ≤ lg (1/(1-(0.0518114))) ∧ lg (1/(1-(0.0518114))) ≤ 0.07675406 := by
  have h := log_interval (1/(1-(0.0518114))) 0.07675403 0.07675406 0 (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem lg7 : 4.39490243 ≤ lg (1/(0.0475338)) ∧ lg (1/(0.0475338)) ≤ 4.39490246 := by
  have h := log_interval (1/(0.0475338)) 4.39490243 4.39490246 4 (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem lg8 : 0.07026018 ≤ lg (1/(1-(0.0475338))) ∧ lg (1/(1-(0.0475338))) ≤ 0.07026021 := by
  have h := log_interval (1/(1-(0.0475338))) 0.07026018 0.07026021 0 (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem lg9 : 2.32192808 ≤ lg (1/(0.2)) ∧ lg (1/(0.2)) ≤ 2.32192811 := by
  have h := log_interval (1/(0.2)) 2.32192808 2.32192811 2 (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem lg10 : 0.32192808 ≤ lg (1/(1-(0.2))) ∧ lg (1/(1-(0.2))) ≤ 0.32192811 := by
  have h := log_interval (1/(1-(0.2))) 0.32192808 0.32192811 0 (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem ent10 : 0.72192807 ≤ entropy (0.2) ∧ entropy (0.2) ≤ 0.72192812 := by
  unfold entropy
  constructor <;> linarith [lg9.1,lg9.2,lg10.1,lg10.2]

private theorem lg11 : 2.20499162 ≤ lg (1/(0.21688593)) ∧ lg (1/(0.21688593)) ≤ 2.20499165 := by
  have h := log_interval (1/(0.21688593)) 2.20499162 2.20499165 2 (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem lg12 : 0.35270561 ≤ lg (1/(1-(0.21688593))) ∧ lg (1/(1-(0.21688593))) ≤ 0.35270564 := by
  have h := log_interval (1/(1-(0.21688593))) 0.35270561 0.35270564 0 (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem ent12 : 0.75444037 ≤ entropy (0.21688593) ∧ entropy (0.21688593) ≤ 0.75444042 := by
  unfold entropy
  constructor <;> linarith [lg11.1,lg11.2,lg12.1,lg12.2]

private theorem lg13 : 1.85228597 ≤ lg (3.61071860) ∧ lg (3.61071860) ≤ 1.85228600 := by
  have h := log_interval (3.61071860) 1.85228597 1.85228600 1 (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem lg14 : 1.85228599 ≤ lg (3.61071863) ∧ lg (3.61071863) ≤ 1.85228602 := by
  have h := log_interval (3.61071863) 1.85228599 1.85228602 1 (by decide +kernel)
  norm_num at h ⊢
  exact h


def rowRate (b : ℝ) := lg ((1+b)*(1+b^2)/b)

theorem row_exponent :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ 2*b^3+b^2 = 1 ∧
      1.85228597 ≤ rowRate b ∧ rowRate b ≤ 1.85228602 := by
  obtain ⟨b,⟨hl,hu⟩,he⟩ := intermediate_value_Icc
    (show (0.657298106:ℝ) ≤ 0.657298107 by norm_num)
    (f := fun x => 2*x^3+x^2) (by fun_prop) (show (1:ℝ) ∈ _ from ⟨by norm_num,by norm_num⟩)
  have hb : 0 < b := by linarith
  have h1 : 3.61071860 ≤ (1+b)*(1+b^2)/b := by
    rw [le_div_iff₀ hb]
    apply le_trans _ (mul_le_mul (add_le_add_right hl 1)
      (add_le_add_right (pow_le_pow_left₀ (by norm_num) hl 2) 1) (by positivity) (by positivity))
    linarith
  have h2 : (1+b)*(1+b^2)/b ≤ 3.61071863 := by
    rw [div_le_iff₀ hb]
    apply le_trans (mul_le_mul (add_le_add_right hu 1)
      (add_le_add_right (pow_le_pow_left₀ hb.le hu 2) 1) (by positivity) (by positivity))
    linarith
  have mono {x y : ℝ} (h : x ≤ y) (p : 0 < x) : lg x ≤ lg y :=
    div_le_div_of_nonneg_right (Real.log_le_log p h) (Real.log_pos (by norm_num)).le
  exact ⟨b,hb,by linarith,he,lg13.1.trans (mono h1 (by norm_num)),
    (mono h2 (by positivity)).trans lg14.2⟩

private theorem tangent {p a b y : ℝ} (h : lg (1/p) ≤ a) (g : lg (1/(1-p)) ≤ b)
    (h₀ : 0 < p) (h₁ : p < 1) (hy : 0 < y) (hy' : y < 1) :
    entropy y ≤ y*a+(1-y)*b :=
  (entropy_tangent h₀ h₁ hy hy').trans (add_le_add
    (mul_le_mul_of_nonneg_left h hy.le) (mul_le_mul_of_nonneg_left g (by linarith)))

/-- Upper bounds and feasible points for the distinct-row entropy constraint alone. -/
theorem row_ceiling {c : ℝ} (hc : 1.85228597 ≤ c) (hc' : c ≤ 1.85228602) :
    (∀ x y : ℝ, 0 < y → y < 1 → 2*x ≤ entropy y → 2+x-y < 2.1609641) ∧
    (∀ x y : ℝ, 0 < y → y < 1 → c*x ≤ entropy y → 2+x-y < 2.1904165) ∧
    2*(0.160964+0.2) ≤ entropy 0.2 ∧
    c*(0.1904163+0.21688593) ≤ entropy 0.21688593 := by
  refine ⟨?_,?_,by linarith [ent10.1],by linarith [ent12.1]⟩
  · intro x y h h' hx
    linarith [tangent lg9.2 lg10.2 (by norm_num) (by norm_num) h h']
  · intro x y h h' hx
    by_contra! hn
    have hp : 0 < x := by linarith
    linarith [tangent lg11.2 lg12.2 (by norm_num) (by norm_num) h h',
      mul_le_mul_of_nonneg_right hc hp.le]

private theorem ent_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1/2) :
    entropy x ≤ entropy y := by
  have hr := Real.binEntropy_strictMonoOn.monotoneOn
    (show x ∈ Set.Icc 0 (2:ℝ)⁻¹ from ⟨hx,by linarith⟩)
    (show y ∈ Set.Icc 0 (2:ℝ)⁻¹ from ⟨hx.trans h,by linarith⟩) h
  unfold entropy lg
  simp only [← mul_div_assoc,← add_div,one_div]
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
  simpa only [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,Real.negMulLog_def,
    Real.log_inv,neg_mul,mul_neg] using hr

/-- Format-specific caps at the limiting row and active-address budgets. -/
theorem address_ceiling {x y : ℝ} (hx : x ≤ 1/2) (hy : 0 < y) (hy' : y < 1)
    (volume : entropy x + 2*(x+y) ≤ 1) :
    (2*x ≤ entropy y → 2+x-y < 2.095210) ∧
    (1.85228597*x ≤ entropy y → 2+x-y < 2.101378) := by
  constructor
  · intro h
    by_contra! hn
    by_cases hs : y ≤ 0.0518114
    · linarith [tangent lg5.2 lg6.2 (by norm_num) (by norm_num) hy hy']
    linarith [ent2.1,ent_mono (x := 0.1470214) (by norm_num) (by linarith) hx]
  · intro h
    by_contra! hn
    by_cases hs : y ≤ 0.0475338
    · linarith [tangent lg7.2 lg8.2 (by norm_num) (by norm_num) hy hy']
    linarith [ent4.1,ent_mono (x := 0.1489118) (by norm_num) (by linarith) hx]

end RhoFloor.Track90
