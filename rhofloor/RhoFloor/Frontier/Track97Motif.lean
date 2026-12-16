module
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section
noncomputable section
namespace RhoFloor.Track97
open Real Finset

def mu : ℝ := √(31/32)
def beta : ℝ := logb 2 (32/31) / 2
def ceilingPower : ℝ := beta/(11+beta)

theorem retention_factor : mu^2 = 31/32 ∧ 1/2 ≤ mu ∧ mu ≤ 1 := by
  have he : mu^2 = 31/32 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ mu := sqrt_nonneg _
  exact ⟨he, by nlinarith, by nlinarith⟩

theorem beta_factor : (2:ℝ)^beta = mu⁻¹ := by
  unfold beta
  rw [div_eq_mul_one_div, rpow_mul (by norm_num), rpow_logb (by norm_num)
    (by norm_num) (by norm_num), ← sqrt_eq_rpow]
  unfold mu
  rw [← sqrt_inv]
  norm_num

theorem certified_beta : 0.02290184 < beta ∧ beta < 0.02290185 := by
  have a := sum_range_le_log_div (show (0:ℝ) ≤ 1/63 by norm_num)
    (by norm_num) 3
  have b := log_div_le_sum_range_add (show (0:ℝ) ≤ 1/63 by norm_num)
    (by norm_num) 3
  rw [show ((1+(1:ℝ)/63)/(1-1/63)) = 32/31 by norm_num] at a b
  norm_num [sum_range_succ] at a b
  have h := log_two_gt_d9
  have k := log_two_lt_d9
  have hp : 0 < log 2 := by linarith
  unfold beta logb
  rw [lt_div_iff₀ (by norm_num), lt_div_iff₀ hp, div_lt_iff₀ (by norm_num), div_lt_iff₀ hp]
  constructor <;> linarith

theorem certified_ceiling :
    0.0020776 < ceilingPower ∧ ceilingPower < 0.0020777 ∧
    0.0010388 < ceilingPower/2 ∧ ceilingPower/2 < 0.00103885 := by
  obtain ⟨h,k⟩ := certified_beta
  have hp : 0 < 11+beta := by linarith
  have a : 0.0020776 < ceilingPower := (lt_div_iff₀ hp).mpr (by linarith)
  have b : ceilingPower < 0.0020777 := (div_lt_iff₀ hp).mpr (by linarith)
  exact ⟨a,b,by linarith,by linarith⟩

theorem demand_cs (x y : ℝ) :
    (x+y)^2 ≤ (4/3:ℝ)*(3*x^2+y^2) := by nlinarith [sq_nonneg (3*x-y)]

def payload (x y w : ℝ) : ℝ := ⌊mu*(x+y)*w/(4/3)⌋₊

theorem balanced {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i) (hm : ∑ i, w i = 4/3) :
    mu*(x+y)-4 ≤ ∑ i, payload x y (w i) ∧
    ∑ i, payload x y (w i)^2 / w i ≤ (31/32:ℝ)*(3*x^2+y^2) := by
  have hu := retention_factor
  have hm0 : 0 < mu := by linarith [hu.2.1]
  constructor
  · have h : ∑ i, mu*(x+y)*w i/(4/3) ≤ ∑ i, (payload x y (w i)+1) :=
      sum_le_sum fun i _ => (Nat.lt_floor_add_one _).le
    rw [← sum_div, ← mul_sum, hm, sum_add_distrib] at h
    norm_num at h
    linarith
  calc
    _ ≤ ∑ i, (mu*(x+y)/(4/3))^2 * w i := by
      apply sum_le_sum
      intro i _
      have hi := hw i
      rw [div_le_iff₀ hi]
      calc
        _ ≤ (mu*(x+y)*w i/(4/3))^2 := by
          unfold payload
          exact pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity)) _
        _ = _ := by ring
    _ = mu^2*(x+y)^2/(4/3) := by rw [← mul_sum, hm]; ring
    _ ≤ _ := by rw [hu.1]; linarith [demand_cs x y]

theorem both_layouts {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (u v : Fin 4 → ℝ) (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (su : ∑ i, u i = 4/3) (sv : ∑ i, v i = 4/3) :
    mu*(x+y)-4 ≤ min (∑ i, payload x y (u i)) (∑ i, payload x y (v i)) ∧
    (∑ i, payload x y (u i)^2/u i) + (∑ i, payload x y (v i)^2/v i)
      ≤ (31/16:ℝ)*(3*x^2+y^2) := by
  obtain ⟨a,b⟩ := balanced hx hy u hu su
  obtain ⟨c,d⟩ := balanced hx hy v hv sv
  exact ⟨le_min a c,by linarith⟩

theorem packing_factor {d : ℕ} (h : 4 ≤ d) : 2^11 ≤ 2^(2*d+1)*d := by
  calc
    2^11 = 2^(2*4+1)*4 := by norm_num
    _ ≤ 2^(2*d+1)*d := by gcongr

-- The geometric rounding allowance is invariant under one shrink.
theorem geometric_loss (W P : ℕ → ℝ) (D : ℝ) (hd : 0 ≤ D)
    (hp : ∀ i, 0 ≤ P i) (pack : ∀ i, 2048*P (i+1) ≤ P i)
    (keep : ∀ i, mu*W i - D*P i ≤ W (i+1)) (L : ℕ) :
    mu^L*(W 0-4*D*P 0) ≤ W L - 4*D*P L ∧ 2048^L*P L ≤ P 0 := by
  have hmu := retention_factor.2.1
  induction L with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, pow_succ]
    have h1 := mul_le_mul_of_nonneg_left ih.1 (show 0 ≤ mu by linarith)
    have h2 := mul_le_mul_of_nonneg_left (pack i) hd
    have h3 := mul_le_mul_of_nonneg_right hmu (mul_nonneg hd (hp i))
    have h4 := mul_nonneg hd (hp (i+1))
    constructor
    · linarith only [keep i,h1,h2,h3,h4]
    · rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left (pack i) (by positivity)).trans ih.2

theorem minimax {G L : ℝ} (hg : 0 < G) :
    min ((2:ℝ)^(beta*L)) (G/(2:ℝ)^(11*L)) ≤ G^ceilingPower := by
  have hb : 0 < beta := by linarith [certified_beta.1]
  have hp : 0 < 11+beta := by linarith
  let z := logb 2 G
  have hz : (2:ℝ)^z = G := rpow_logb (by norm_num) (by norm_num) hg
  rw [← hz, ← rpow_mul (by norm_num), ← rpow_sub (by norm_num)]
  unfold ceilingPower
  rw [← mul_div_assoc]
  rcases le_total ((11+beta)*L) z with h|h
  · exact min_le_of_left_le (rpow_le_rpow_of_exponent_le (by norm_num)
      ((le_div_iff₀ hp).mpr (by nlinarith [mul_le_mul_of_nonneg_right h hb.le])))
  exact min_le_of_right_le (rpow_le_rpow_of_exponent_le (by norm_num)
    ((le_div_iff₀ hp).mpr (by linarith)))

theorem sqrt_ceiling {n : ℝ} (hn : 0 ≤ n) :
    (√n)^ceilingPower = n^(ceilingPower/2) := by
  rw [sqrt_eq_rpow, ← rpow_mul hn]
  congr 1
  ring

end RhoFloor.Track97
