module

public import RhoFloor.Frontier.Track87Weight

@[expose] public section
noncomputable section
namespace RhoFloor.Track87
open Finset
variable {N w i : ℕ} {p q : ℝ}

def binMass (N : ℕ) (p q : ℝ) (i : ℕ) := (N.choose i : ℝ)*p^i*q^(N-i)

private theorem adjacent (hi : i < N) :
    binMass N p q (i+1)*((i+1:ℝ)*q) = binMass N p q i*((N-i:ℝ)*p) := by
  have he : (N.choose (i+1) : ℝ)*(i+1) = (N.choose i : ℝ)*(N-i) := by
    have hh := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq N i)
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub hi.le] using hh
  unfold binMass
  rw [pow_succ,show N-i = N-(i+1)+1 by omega,pow_succ]
  linear_combination (p^i*q^(N-(i+1))*p*q) * he

private theorem peak (hp : 0 < p) (hq : 0 < q) (hs : p+q = 1) (hw : w < N)
    (he : N*p = w) (hi : i ≤ N) : binMass N p q i ≤ binMass N p q w := by
  have nonneg (j) : 0 ≤ binMass N p q j := by unfold binMass; positivity
  rcases le_total i w with h|h
  · induction h using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ j hj ih =>
      apply le_trans _ (ih (by omega))
      apply le_of_mul_le_mul_right _ (show 0 < ((j:ℝ)+1)*q by positivity)
      rw [adjacent (by omega : j < N)]
      apply mul_le_mul_of_nonneg_left _ (nonneg _)
      have hj' : (j:ℝ)+1 ≤ w := by exact_mod_cast hj
      nlinarith [congrArg ((j:ℝ) * ·) hs]
  induction h with
  | refl => exact le_rfl
  | @step j hj ih =>
    apply le_trans _ (ih (by omega))
    apply le_of_mul_le_mul_right _ (show 0 < ((j:ℝ)+1)*q by positivity)
    rw [adjacent (by omega : j < N)]
    apply mul_le_mul_of_nonneg_left _ (nonneg _)
    have hj' : (w:ℝ) ≤ j := by exact_mod_cast hj
    nlinarith [congrArg ((j:ℝ) * ·) hs]

theorem binomial_mode (hp : 0 < p) (hq : 0 < q) (hs : p+q = 1) (hw : w < N)
    (he : N*p = w) :
    1 ≤ ((N:ℝ)+1)*((N.choose w : ℝ)*p^w*q^(N-w)) := by
  have eq : ∑ i ∈ range (N+1), binMass N p q i = 1 := by
    conv_rhs => rw [← one_pow N,← hs,add_pow]
    exact sum_congr rfl fun i _ => by unfold binMass; ring
  have h := sum_le_sum (s := range (N+1)) (fun i hi =>
    peak hp hq hs hw he (Nat.le_of_lt_succ (mem_range.mp hi)))
  rw [eq,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at h
  exact h

theorem decay (hp : 0 < p) (hq : 0 < q) (hs : p+q = 1)
    {m : ℕ}  (hN : N = 8*m) (he : N*p = w)
    {b : ℕ} (hb : 8*b ≤ w) (hb' : 8*b+w ≤ N) :
    (q^2+p^2)^m ≤ Real.exp (-(b:ℝ)) := by
  have hn : (N:ℝ) = 8*m := by exact_mod_cast hN
  have h₁ : (8:ℝ)*b ≤ w := by exact_mod_cast hb
  have h₂ : (8:ℝ)*b+w ≤ N := by exact_mod_cast hb'
  have h₃ : (b:ℝ) ≤ m*p := by nlinarith
  have h₄ : (b:ℝ) ≤ m*q := by nlinarith [congrArg ((m:ℝ) * ·) hs]
  have h : (b:ℝ) ≤ m*(2*p*q) := by
    rcases le_total p q with h|h
    · exact h₃.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
    exact h₄.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
  have hx : q^2+p^2 ≤ Real.exp (-(2*p*q)) := by
    nlinarith [Real.add_one_le_exp (-(2*p*q)),congrArg (· ^ 2) hs]
  apply (pow_le_pow_left₀ (by positivity) hx m).trans
  rw [← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (by linarith)

end RhoFloor.Track87
