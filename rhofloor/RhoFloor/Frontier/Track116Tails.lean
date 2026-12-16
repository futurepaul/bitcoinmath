module
public import RhoFloor.Frontier.Track116Exposure

@[expose] public section
noncomputable section
namespace RhoFloor.Track116
open Finset Track112
open scoped Classical

open Real
def fallbackGF (y : ℝ) := (257/256)*(1+y)^2

theorem fallback_step (y D : ℝ) (pos : 0 < D) (lo : 0 ≤ y) (hi : y ≤ 1) :
    0 ≤ y+(fallbackGF y-1)/D ∧
    4*(y+(fallbackGF y-1)/D)+1/256 ≤ (1+4/D)*(4*y+1/256) := by
  unfold fallbackGF
  constructor
  · have h : 0 ≤ 257/256*(1+y)^2-1 := by nlinarith
    positivity
  field_simp
  nlinarith

theorem exp_limit (D i : ℕ) (pos : 0 < D) (le : i ≤ D) : (1+4/(D:ℝ))^i < 81 := by
  have p : 0 < (D:ℝ) := by positivity
  calc
    _ ≤ exp (4/D)^i := pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (4/D)]) _
    _ = exp (i*(4/(D:ℝ))) := (exp_nat_mul ..).symm
    _ ≤ exp (4*1) := exp_le_exp.mpr (by
      have : (i:ℝ) ≤ D := by exact_mod_cast le
      field_simp; linarith)
    _ = exp 1 ^ 4 := by simp
    _ < 3^4 := pow_lt_pow_left₀ (by linarith [exp_one_lt_d9]) (by positivity) (by decide)
    _ = 81 := by norm_num

theorem fallback_bootstrap (D : ℕ) (pos : 0 < D) (y : ℕ → ℝ) (init : y 0 = 0)
    (step : ∀ i, y (i+1) = y i+(fallbackGF (y i)-1)/D) (i : ℕ) (le : i ≤ D) :
    0 ≤ y i ∧ y i ≤ 1 ∧ fallbackGF (y i) < 5 := by
  have bound (j) (m : j ≤ D) : 0 ≤ y j ∧ 4*y j+1/256 ≤ (1+4/(D:ℝ))^j/256 := by
    induction j with
    | zero => simp [init]
    | succ j ih =>
      obtain ⟨a,b⟩ := ih (by omega)
      have h : y j ≤ 1 := by linarith [exp_limit D j pos (by omega)]
      obtain ⟨k,r⟩ := fallback_step _ D (by positivity) a h
      rw [step,pow_succ]
      exact ⟨k,r.trans (by nlinarith [mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 1+4/(D:ℝ))])⟩
  obtain ⟨a,b⟩ := bound i le
  have h : y i ≤ 1 := by linarith [exp_limit D i pos le]
  exact ⟨a,h,by unfold fallbackGF; nlinarith⟩

theorem fallback_markov {X : Type} [Fintype X] (gates tree : X → ℕ)
    (dom : ∀ i, gates i ≤ tree i) (H : ℕ)
    (gf : (∑ i, (257/256:ℝ)^tree i) ≤ 5*Fintype.card X) :
    (#{i | H < gates i} : ℝ) ≤ 5*(256/257:ℝ)^H*Fintype.card X := by
  let s := univ.filter fun i => H < gates i
  have h : (#s:ℝ)*(257/256:ℝ)^H ≤ 5*Fintype.card X := by
    rw [← nsmul_eq_mul,← sum_const]
    exact (sum_le_sum fun i hi => pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 257/256)
      ((mem_filter.mp hi).2.le.trans (dom i))).trans
        ((sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun _ _ _ => by positivity)).trans gf)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (257/256:ℝ)^H)
  apply h.trans
  rw [mul_right_comm, mul_assoc 5,← mul_pow]
  norm_num

-- Modular names send the surplus to the initial segment.
theorem modular_cdf (m D k : ℕ) (pos : 0 < m) (km : k ≤ m) :
    k*D ≤ m*(k*(D/m)+min k (D%m)) := by
  have h := congrArg (k * ·) (Nat.mod_add_div D m)
  have r := Nat.mod_lt D pos
  rcases le_total k (D%m) with e|e
  · rw [min_eq_left e]
    nlinarith [Nat.mul_le_mul_left k r.le]
  rw [min_eq_right e]
  nlinarith [Nat.mul_le_mul_right (D%m) km]

-- A finite geometric comparison. q is the tail ratio 1-h/m.
def doubleTail (q : ℝ) (k : ℕ) := q^k*(1+k*(1-q))

theorem geometric_convolution (q : ℝ) (k : ℕ) :
    q^k + ∑ i ∈ range k, ((1-q)*q^i)*q^(k-i) = doubleTail q k := by
  have e (i) (hi : i ∈ range k) : (1-q)*q^i*q^(k-i) = (1-q)*q^k := by
    rw [mul_assoc,← pow_add,Nat.add_sub_of_le (mem_range.mp hi).le]
  rw [sum_congr rfl e,sum_const,card_range,nsmul_eq_mul]
  unfold doubleTail
  ring

theorem tangent_pow (q δ : ℝ) (a : 0 ≤ q) (b : 0 ≤ δ) (k : ℕ) :
    q^(k+1)+(k+1:ℝ)*δ*q^k ≤ (q+δ)^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := mul_le_mul_of_nonneg_right ih (show 0 ≤ q+δ by positivity)
    rw [pow_succ _ (k+1),pow_succ (q+δ) (k+1)]
    push_cast
    rw [pow_succ q k] at h ⊢
    nlinarith [show 0 ≤ ((k:ℝ)+1)*δ^2*q^k by positivity]

theorem population_step (m q : ℝ) (k : ℕ) (m₀ : 0 < m) (lo : 0 ≤ q) (hi : q ≤ 1) :
    (m*q^(k+1)+doubleTail q k)/(m+1) ≤ (q+(1-q)/(m+1))^(k+1) := by
  have pos : 0 < m+1 := by linarith
  apply le_trans _ (tangent_pow q _ lo (div_nonneg (by linarith) pos.le) k)
  unfold doubleTail
  rw [pow_succ]
  field_simp
  exact le_of_eq (by ring)

theorem geometric_population (h : ℕ) (p : 0 < h) (T : ℕ → ℕ → ℝ)
    (base : ∀ k, T h k = 0)
    (next : ∀ m ≥ h, ∀ k, (∀ i, T m i ≤ (1-(h:ℝ)/m)^(i+1)) →
      T (m+1) k ≤ ((m:ℝ)*T m k+doubleTail (1-(h:ℝ)/m) k)/(m+1:ℝ))
    (m : ℕ) (large : h ≤ m) (k : ℕ) : T m k ≤ (1-(h:ℝ)/m)^(k+1) := by
  induction m,large using Nat.le_induction generalizing k with
  | base => rw [base,div_self (by positivity : (h:ℝ) ≠ 0)]; simp
  | succ m hm ih =>
    have pos : 0 < (m:ℝ) := by exact_mod_cast p.trans_le hm
    have q : 0 ≤ 1-(h:ℝ)/m := sub_nonneg.mpr ((div_le_one pos).mpr (by exact_mod_cast hm))
    have step := population_step m _ k pos q (sub_le_self _ (by positivity))
    rw [show 1-(h:ℝ)/m + (1-(1-(h:ℝ)/m))/(m+1) = 1-(h:ℝ)/(m+1) by field_simp; ring] at step
    push_cast
    apply (next m hm k ih).trans
    exact (div_le_div_of_nonneg_right
      (add_le_add_left (mul_le_mul_of_nonneg_left (ih k) pos.le) _) (by positivity)).trans step

theorem geometric_decay (p : ℝ) (hi : p ≤ 1) (k : ℕ) :
    2*(1-p)^k ≤ 2*exp (-(k*p)) := by
  rw [← mul_neg,exp_nat_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by
    linarith [add_one_le_exp (-p)]) _) (by norm_num)

end RhoFloor.Track116
