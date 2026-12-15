module

public import RhoFloor.Frontier.Track72Narrow
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Exact integer inequalities. The permutation count uses a rational
exponential estimate. All large instances reduce to small exponents. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Track72
open Track67 Submodule
variable {X A I J : Type} {S P Q : Space X} {n m j k b : ℕ}

def cubic4 (n : ℕ) := 2*n^3+7*n^2+23*n+12
def reversible (n : ℕ) := 3*n^3+13*n^2+28*n

theorem exact_debit (n m : ℕ) :
    4*gates n m + 4*2^n + 2^n*n*(2*n+m) =
      2^n*((n^2+4)*(2*n+m) + 4*n*(2*n+2+2*m) + 8*m) + 8 := by
  have hd := debit_eq (2*n+1+m) (2*n+2+m) n
  have hs := sort_count n
  have ht : 2*2^n-1+1 = 2*2^n := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by positivity))
  unfold gates
  have hm := congrArg (· * (2*n+m)) hs
  have hv := congrArg (· * m) ht
  linarith only [hd,hm,hv]

theorem gates_scalar (hn : 1 ≤ n) : 4*gates n 1 ≤ 2^n*cubic4 n := by
  have h := exact_debit n 1
  have p : 2 ≤ 2^n := Nat.pow_le_pow_right (n := 2) (by decide) hn
  unfold cubic4
  linarith only [h,p]

theorem gates_perm (hn : 1 ≤ n) : 4*gates n n ≤ 2^n*reversible n := by
  have h := exact_debit n n
  have p : 2 ≤ 2^n := Nat.pow_le_pow_right (n := 2) (by decide) hn
  unfold reversible
  linarith only [h,p]

theorem factorial_floor (h : 15*k + 22*2^n < 15*n*2^n) :
    2^k < (2^n).factorial := by
  let b : ℕ := 2^n
  have he : Real.exp 1 ^ 15 ≤ 2^22 :=
    (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 15).trans (by norm_num)
  have hb : (b : ℝ)^b ≤ Real.exp 1 ^ b * b.factorial := by
    have g := Real.pow_div_factorial_le_exp b (by positivity) b
    rw [← Real.exp_nat_mul, mul_one]
    exact (div_le_iff₀ (by positivity)).mp g
  have hh : (b : ℝ)^(b*15) ≤ (2^22)^b * (b.factorial : ℝ)^15 := by
    rw [pow_mul]
    have q := pow_le_pow_left₀ (by positivity) hb 15
    rw [mul_pow,← pow_mul (Real.exp 1),mul_comm b,pow_mul (Real.exp 1)] at q
    exact q.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) he _) (by positivity))
  have hh' : b^(b*15) ≤ (2^22)^b * b.factorial^15 := by exact_mod_cast hh
  apply (Nat.pow_lt_pow_iff_left (by decide : 15 ≠ 0)).mp
  apply lt_of_mul_lt_mul_left' (a := (2^22)^b)
  refine lt_of_lt_of_le ?_ hh'
  change (2^22)^b * (2^k)^15 < (2^n)^(b*15)
  rw [← pow_mul,← pow_mul,← pow_add,← pow_mul]
  apply Nat.pow_lt_pow_right (by decide)
  change 15*k+22*b < 15*n*b at h
  linarith

theorem scalar27 : ∃ f : Cube 27 → B, 11558 ≤ MC₁ f :=
  hard_scalar (k := 11557) (by decide)

theorem scalar40 : ∃ f : Cube 40 → B, 1048536 ≤ MC₁ f :=
  hard_scalar (k := 1048535) (by decide)

theorem clean28 : ∃ F : Equiv.Perm (Cube 28), 84398 ≤ Tclean F :=
  hard_clean (t := 84397) (w := 160) (k := 84265) (by decide) (by decide)
    (factorial_floor (by decide))

theorem clean40 : ∃ F : Equiv.Perm (Cube 40), 6511034 ≤ Tclean F :=
  hard_clean (t := 6511033) (w := 2200) (k := 6508873) (by decide) (by decide)
    (factorial_floor (by decide))

theorem bits_sq (n m k : ℕ) : bits n m k ≤ (k+n+m+1)^2 := by
  unfold bits
  nlinarith

theorem growth (p : ℕ → ℕ) (a c : ℕ)
    (start : p a ^ 2 < c * 2^a) (step : ∀ i ≥ a, 3 * p (i+1) ≤ 4 * p i)
    (h : a ≤ n) : p n ^ 2 < c * 2^n := by
  induction h with
  | refl => exact start
  | @step i hi ih =>
    have hs := Nat.pow_le_pow_left (step i hi) 2
    change p (i+1)^2 < _
    rw [pow_succ 2 i]
    linarith [Nat.zero_le (p i ^ 2)]

theorem scalar_growth (h : 27 ≤ n) : bits n 1 (cubic4 n / 4) < 2^n := by
  let p := fun i => cubic4 i + 4*(i+2)
  have g : p n ^ 2 < 16*2^n := by
    apply growth p 27 16 (by decide) _ h
    intro i hi
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hi
    simp only [p,cubic4]
    ring_nf
    gcongr <;> omega
  refine (bits_sq ..).trans_lt ?_
  have le : 4*(cubic4 n / 4 + n + 1 + 1) ≤ p n := by unfold p; omega
  linarith only [g,Nat.pow_le_pow_left le 2]

theorem perm_growth (h : 28 ≤ n) : 2^bits n n (reversible n) < (2^n).factorial := by
  let p := fun i => reversible i + i + i + 1
  have g : p n ^ 2 < 26*2^n := by
    apply growth p 28 26 (by decide) _ h
    intro i hi
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hi
    simp only [p,reversible]
    ring_nf
    gcongr <;> omega
  apply factorial_floor
  have s := (bits_sq ..).trans_lt g
  linarith only [s, Nat.mul_le_mul_right (2^n) h,show 0 < 2^n by positivity]

end RhoFloor.Track72
