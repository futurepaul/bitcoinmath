module
public import RhoFloor.Frontier.Track116Tails
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section
noncomputable section
namespace RhoFloor.Track118
open Finset Track112 Track116
open scoped Classical

open Real

theorem factorial_budget (x n : ℕ) : x^n ≤ 2^(2*x)*n.factorial := by
  have e : exp x ≤ (2:ℝ)^(2*x) := by
    rw [pow_mul,show (x:ℝ) = ↑x*1 by ring,exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [exp_one_lt_d9]) _
  have p : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  exact_mod_cast (div_le_iff₀ p).mp ((pow_div_factorial_le_exp (x:ℝ) (by positivity) n).trans e)

theorem rising_step (x j : ℕ) (p D : ℝ) (pos : 0 < D) (lo : 0 ≤ p)
    (chance : D*p ≤ 2*x) :
    (1-p)*x.ascFactorial j + p*(x+1).ascFactorial j ≤
      (1+2*j/D)*x.ascFactorial j := by
  have ratio : (x:ℝ)*(x+1).ascFactorial j = (x+(j:ℝ))*x.ascFactorial j := by
    exact_mod_cast Nat.succ_ascFactorial x j
  by_cases z : x = 0
  · subst x
    have zero : p = 0 := by
      apply le_antisymm _ lo
      exact le_of_mul_le_mul_left (by simpa using chance) pos
    rw [zero]
    nlinarith [show 0 ≤ (2*(j:ℝ)/D)*Nat.ascFactorial 0 j by positivity]
  field_simp
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < x by positivity)
  nlinarith [congrArg (fun t => D*p*t) ratio,
    mul_le_mul_of_nonneg_right chance (show 0 ≤ (j:ℝ)*x.ascFactorial j by positivity)]

theorem rise_iterate (μ : ℕ → ℝ) (s D d j : ℕ) (pos : 0 < D) (room : s ≤ D)
    (initial : μ 0 ≤ d.ascFactorial j)
    (step : ∀ i < s, μ (i+1) ≤ (1+2*j/(D:ℝ))*μ i) :
    μ s ≤ (16*((d:ℝ)+j))^j := by
  let r := 1+2*j/(D:ℝ)
  have non : 0 ≤ r := by unfold r; positivity
  have it (i : ℕ) (hi : i ≤ s) : μ i ≤ r^i * d.ascFactorial j := by
    induction i with
    | zero => simpa using initial
    | succ i ih =>
      rw [pow_succ',mul_assoc]
      exact (step i hi).trans (mul_le_mul_of_nonneg_left (ih (by omega)) non)
  have e : r^s ≤ (16:ℝ)^j := by
    calc
      _ ≤ exp (2*j/(D:ℝ)) ^ s := pow_le_pow_left₀ non (by
        unfold r; linarith [add_one_le_exp (2*j/(D:ℝ))]) _
      _ = exp (s*(2*j/(D:ℝ))) := (exp_nat_mul ..).symm
      _ ≤ exp (j*2) := exp_le_exp.mpr (by
        have sd : (s:ℝ) ≤ D := by exact_mod_cast room
        field_simp
        nlinarith)
      _ = (exp 1 ^ 2)^j := by rw [exp_nat_mul]; norm_num
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by nlinarith [exp_one_lt_d9,exp_pos 1]) _
  apply (it s le_rfl).trans
  rw [mul_pow]
  have h (k : ℕ) : d.ascFactorial k ≤ (d+k)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.ascFactorial_succ,pow_succ' _ k]
      exact Nat.mul_le_mul (by omega) (ih.trans (Nat.pow_le_pow_left (by omega) _))
  exact mul_le_mul e (by exact_mod_cast h j) (by positivity) (by positivity)

theorem rise_tail (M p : ℝ) (j d T : ℕ) (pos : 0 < T) (scale : 32*(d+j) ≤ T)
    (markov : p*T^j ≤ M) (moment : M ≤ (16*((d:ℝ)+j))^j) : 2^j*p ≤ 1 := by
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (T:ℝ)^j by positivity)
  rw [mul_assoc,one_mul]
  apply (mul_le_mul_of_nonneg_left (markov.trans moment) (by positivity : (0:ℝ) ≤ 2^j)).trans
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have h : (32:ℝ)*(d+j) ≤ T := by exact_mod_cast scale
  linarith

theorem charge_union (s H T r : ℕ) (pos : 0 < H)
    (scale : 4*T^2*2^r ≤ s*H) :
    s.choose H*T^(2*H)*2^(r*H) ≤ s^(2*H) := by
  have h : s.choose H*H^H ≤ (4*s)^H := by
    apply (Nat.mul_le_mul_left _ (factorial_budget H H)).trans
    rw [pow_mul,mul_pow]
    have e := Nat.descFactorial_le_pow s H
    rw [Nat.descFactorial_eq_factorial_mul_choose] at e
    convert Nat.mul_le_mul_left ((2^2)^H) e using 1; ring
  apply Nat.le_of_mul_le_mul_right _ (show 0 < H^H by positivity)
  calc
    _ = (s.choose H*H^H)*(T^2*2^r)^H := by rw [mul_pow,← pow_mul,← pow_mul]; ring
    _ ≤ (4*s)^H*(T^2*2^r)^H := Nat.mul_le_mul_right _ h
    _ ≤ _ := by
      rw [← mul_pow,pow_mul,← mul_pow]
      exact Nat.pow_le_pow_left (by nlinarith [Nat.mul_le_mul_left s scale]) _

theorem projection_histories (k : ℕ) : ∏ i ∈ range k, (i+1)^2 = k.factorial^2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [prod_range_succ,ih,Nat.factorial_succ,mul_pow,mul_comm]

theorem discarded_fallback (D k r : ℕ) (bound : D ≤ k*2^r) :
    D*16^k*D^(2*k) ≤ D*2^((8+2*r)*k)*(k.factorial)^2 := by
  have e : D^k ≤ (2^(2*k)*k.factorial)*(2^r)^k := (Nat.pow_le_pow_left bound k).trans (by
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (factorial_budget k k))
  have q := Nat.pow_le_pow_left e 2
  rw [mul_comm 2 k,pow_mul]
  apply (Nat.mul_le_mul_left _ q).trans
  rw [show 16 = (2:ℕ)^4 by decide,← pow_mul,← pow_mul,mul_pow,mul_pow,← pow_mul,← pow_mul]
  apply le_of_eq
  rw [show (8+2*r)*k = 4*k+2*k*2+r*k*2 by ring,pow_add,pow_add]
  ring

end RhoFloor.Track118
