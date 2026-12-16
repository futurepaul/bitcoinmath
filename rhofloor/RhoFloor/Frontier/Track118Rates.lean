module
public import RhoFloor.Frontier.Track118Frontier
public import RhoFloor.Frontier.Track118Mass

@[expose] public section
noncomputable section
namespace RhoFloor.Track118
open Finset Track112 Track116
open scoped Classical

open Real

def fallbackRate (H s : ℝ) := H * Real.log (s/H)/Real.log 2
def modularRate (H s : ℝ) := H * √(H/s)

theorem dyadic_fallback (H s L : ℕ) (pos : 0 < H) (lower : H*2^L ≤ s)
    (upper : s ≤ H*2^(L+1)) :
    (H:ℝ)*L ≤ fallbackRate H s ∧ fallbackRate H s ≤ H*(L+1:ℝ) := by
  have p : (0:ℝ) < H := by positivity
  have l : (2:ℝ)^L ≤ s/(H:ℝ) := (le_div_iff₀ p).mpr (by rw [mul_comm]; exact_mod_cast lower)
  have r : s/(H:ℝ) ≤ 2^(L+1) := (div_le_iff₀ p).mpr (by rw [mul_comm]; exact_mod_cast upper)
  have a := Real.log_le_log (by positivity) l
  have b := Real.log_le_log ((show (0:ℝ)<2^L by positivity).trans_le l) r
  rw [Real.log_pow] at a b
  push_cast at b
  have two : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold fallbackRate
  rw [le_div_iff₀ two,div_le_iff₀ two]
  constructor <;> nlinarith

-- T=H*L, with j a small constant fraction of T. The dyadic slack
-- 4*L^2*2^r ≤ 2^L is enough for the charge contribution.
theorem fallback_upper (s H L r j d : ℕ) (p q mass : ℝ)
    (hp : 0 < H) (lp : 0 < L) (ratio : H*2^L ≤ s)
    (slack : 4*L^2*2^r ≤ 2^L) (fit : 32*(d+j) ≤ H*L) (le : j ≤ r*H)
    (markov : p*((H*L:ℕ):ℝ)^j ≤ mass) (moment : mass ≤ (16*((d:ℝ)+j))^j)
    (non : 0 ≤ q) (charges : q*(s:ℝ)^(2*H) ≤ s.choose H*((H*L:ℕ):ℝ)^(2*H)) :
    2^j*(p+q) ≤ 2 := by
  have a := rise_tail _ _ _ _ _ (Nat.mul_pos hp lp) fit markov moment
  have scale : 4*(H*L)^2*2^r ≤ s*H := by
    nlinarith [Nat.mul_le_mul_left (H^2) slack,Nat.mul_le_mul_right H ratio]
  have b : (s.choose H:ℝ)*((H*L:ℕ):ℝ)^(2*H)*2^(r*H) ≤ (s:ℝ)^(2*H) := by
    exact_mod_cast charge_union _ _ _ _ hp scale
  have sp : 0 < s := (Nat.mul_pos hp (by positivity)).trans_le ratio
  have bound : q*2^(r*H) ≤ 1 := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < (s:ℝ)^(2*H) by positivity)
    rw [one_mul,mul_right_comm]
    exact (mul_le_mul_of_nonneg_right charges (by positivity)).trans b
  have c := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) le) non
  linarith

theorem fallback_zero (D k r a : ℕ) (positive : 0 < D) (bound : D ≤ k*2^r) (bits : D ≤ 2^a)
    (error : ℝ) (forced : (k.factorial:ℝ)^2 ≤ error*D*16^k*D^(2*k)) :
    1 ≤ error*2^(a+(8+2*r)*k) := by
  have h := discarded_fallback D k r bound
  have h' : (16:ℕ)^k*D^(2*k) ≤ 2^((8+2*r)*k)*k.factorial^2 := by
    rw [mul_assoc D,mul_assoc D] at h
    exact Nat.le_of_mul_le_mul_left h positive
  have t : (D:ℝ)*(16^k*D^(2*k)) ≤ 2^a*(2^((8+2*r)*k)*(k.factorial:ℝ)^2) := by
    exact_mod_cast Nat.mul_le_mul bits h'
  have fp : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have ep : 0 ≤ error := by
    by_contra! neg
    have : error*D*16^k*D^(2*k) < 0 := by
      rw [mul_assoc,mul_assoc]
      exact mul_neg_of_neg_of_pos neg (by positivity)
    linarith [sq_nonneg (k.factorial:ℝ)]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (k.factorial:ℝ)^2 by positivity)
  rw [pow_add]
  linarith [mul_le_mul_of_nonneg_left t ep]

theorem modular_upper (H h S error : ℝ) (hp : 0 < H) (pos : 0 < S) (lo : H ≤ 4*h)
    (hi : 2*h ≤ H) (non : 0 ≤ error) (tail : error*exp ((H-h)*log (1+perturb S h)) ≤ 2)
    (small : perturb S h ≤ 1) :
    error*exp (modularRate H S / 8192) ≤ 2 := by
  have hh : 0 < h := by linarith
  have p : 0 ≤ perturb S h := by unfold perturb; positivity
  have factor : √(H/S) ≤ 2*√(h/S) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    field_simp; linarith
  have lg : perturb S h/2 ≤ log (1+perturb S h) := by
    have u := Real.log_le_sub_one_of_pos (inv_pos.mpr (show 0 < 1+perturb S h by linarith))
    rw [Real.log_inv] at u
    have v : (1+perturb S h)⁻¹ ≤ 1-perturb S h/2 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      nlinarith
    linarith
  apply le_trans _ tail
  apply mul_le_mul_of_nonneg_left _ non
  apply Real.exp_le_exp.mpr
  unfold modularRate
  have c : √(H/S) ≤ 2048*perturb S h := by unfold perturb; linarith
  nlinarith [mul_le_mul_of_nonneg_left c hp.le,
    mul_le_mul_of_nonneg_left lg (show 0 ≤ H-h by linarith)]

theorem modular_zero (error cost chance K E A C : ℝ)
    (pos : 0 < C) (non : 0 ≤ cost) (forced : 1 ≤ cost*exp K)
    (moment : 4 ≤ C*chance) (hit : cost*chance ≤ error)
    (rate : K ≤ A*E) : 4 ≤ C*error*exp (A*E) := by
  have p : 0 ≤ chance := by nlinarith
  calc
    _ ≤ C*chance*1 := by simpa
    _ ≤ C*chance*(cost*exp K) := mul_le_mul_of_nonneg_left forced (by positivity)
    _ = C*(cost*chance)*exp K := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hit pos.le)
      (exp_le_exp.mpr rate) (by positivity) (mul_nonneg pos.le ((mul_nonneg non p).trans hit))

end RhoFloor.Track118
