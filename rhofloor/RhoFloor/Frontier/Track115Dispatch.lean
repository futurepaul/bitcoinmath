module
public import RhoFloor.Frontier.Track115Potential

@[expose] public section
namespace RhoFloor.Track115
open Finset Module Track105 Track114
open scoped Classical
noncomputable section

theorem rare_cost (r M : ℕ) (A L : ℝ) (pos : 0 ≤ A)
    (h : 1+(2:ℝ)^(-A*sigma) ≤ 2^L) :
    (∑ j ∈ range (r+1), if j < M then (r.choose j:ℝ) else 0) ≤
      2^(A*sigma*M+L*r) := by
  rw [Real.rpow_add (by norm_num),Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2) L r]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) h r) (by positivity))
  rw [add_comm (1:ℝ),add_pow,mul_sum]
  apply sum_le_sum
  intro j _
  rw [one_pow,mul_one,← mul_assoc]
  split
  · rename_i hj
    apply le_mul_of_one_le_left (by positivity)
    rw [← Real.rpow_mul_natCast (by norm_num),← Real.rpow_add (by norm_num)]
    apply Real.one_le_rpow (by norm_num)
    rw [neg_mul,neg_mul,← sub_eq_add_neg,← mul_sub]
    have : 0 < sigma := by norm_num [sigma]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hj.le))
  positivity

theorem projected_moment {s r : ℕ} {K : Type} [Fintype K] (P : Finset (Cube s))
    (e : Cube s ≃ (Fin r → Bit) × K) (z : Cube s → ℕ)
    (pivot : ∀ x ∈ P, #{i | (e x).1 i = 0} ≤ z x)
    (A L : ℝ) (pos : 0 ≤ A) (rateL : 1+(2:ℝ)^(-A*sigma) ≤ 2^L) :
    (∑ x ∈ P, (2:ℝ)^(-A*sigma*z x)) ≤ 2^((s:ℝ)-r+r*L) := by
  let v := (2:ℝ)^(-A*sigma)
  have hv : v ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num [sigma]))
  have h := independent_moment r e (fun y => if y = 0 then v else 1) ((1+v)/2)
    (by rw [sum_bits]; norm_num [Bit,ZMod.card]; ring)
  rw [show Fintype.card (Cube s) = 2^s by simp [Cube,Bit,ZMod.card],
    Nat.cast_pow,Nat.cast_ofNat] at h
  have budget : (2:ℝ)^((s:ℝ)-r+r*L) = 2^s*(2^L/2)^r := by
    rw [show (s:ℝ)-r+r*L = s+(L-1)*r by ring,Real.rpow_add (by norm_num),
      Real.rpow_natCast,Real.rpow_mul_natCast (by norm_num),Real.rpow_sub (by norm_num),
      Real.rpow_one]
  rw [budget]
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (show 0 ≤ (1+v)/2 by unfold v; positivity)
    (div_le_div_of_nonneg_right rateL (by norm_num)) r) (by positivity))
  refine le_trans ?_ h.le
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ P) ?_)
  · apply sum_le_sum
    intro x hx
    rw [← prod_filter (fun i => (e x).1 i = 0) (fun _ => v),prod_const,
      Real.rpow_mul_natCast (by norm_num)]
    exact pow_le_pow_of_le_one (by unfold v; positivity) hv (pivot x hx)
  intros
  apply prod_nonneg
  intros
  unfold v
  split <;> positivity

theorem holder_clock {X : Type} (P : Finset X) (z : X → ℕ) (A U V : ℝ) (ha : 0 < A)
    (mass : ∑ x ∈ P, (2:ℝ)^(sigma*z x) ≤ 2^U)
    (second : ∑ x ∈ P, (2:ℝ)^(-A*sigma*z x) ≤ 2^V) :
    (P.card : ℝ) ≤ (2:ℝ)^((A*U+V)/(1+A)) := by
  let t := 1/(1+A)
  have pos : 0 < t := by unfold t; positivity
  have small : t < 1 := (div_lt_iff₀ (by positivity : 0 < 1+A)).mpr (by linarith)
  have h := interpolate_sums P (fun x => (2:ℝ)^(sigma*z x))
    (fun x => (2:ℝ)^(-A*sigma*z x)) t pos small (by intros; positivity) (by intros; positivity)
  have eq (n : ℕ) : ((2:ℝ)^(sigma*n))^(1-t)*((2:ℝ)^(-A*sigma*n))^t = 1 := by
    rw [← Real.rpow_mul (by norm_num),← Real.rpow_mul (by norm_num),
      ← Real.rpow_add (by norm_num),show sigma*n*(1-t)+ -A*sigma*n*t = 0 by
        unfold t; field_simp; ring,Real.rpow_zero]
  simp only [eq,sum_const,nsmul_eq_mul,mul_one] at h
  refine h.trans ((mul_le_mul (Real.rpow_le_rpow (by positivity) mass (by linarith))
    (Real.rpow_le_rpow (by positivity) second pos.le) (by positivity) (by positivity)).trans ?_)
  rw [← Real.rpow_mul (by norm_num),← Real.rpow_mul (by norm_num),← Real.rpow_add (by norm_num)]
  apply le_of_eq
  congr 1
  unfold t
  field_simp
  ring

def dispatchCost (l f q j A L : ℝ) :=
  let X := l+(1+2777/4000)*f
  let Y := q+j+q*L
  let V := l+f-q+q*L
  let M := ⌈(X-Y)/((1+A)*sigma)⌉₊
  if 2*q+j ≤ l+f then max (X-sigma*M) (Y+A*sigma*M)
  else (A*X+V)/(1+A)

theorem binary_ceiling (l f q j b : ℝ) (_hl : 0 ≤ l) (hf : 0 ≤ f) (hq : 0 ≤ q)
    (_hj : 0 ≤ j) (loss : j ≤ b) :
    dispatchCost l f q j (13/4) (5871/10000) ≤ jointBill (l+b) f b+13/4*sigma := by
  unfold dispatchCost jointBill discount gain checks sigma
  dsimp only
  split
  · rename_i h
    let t := (l+(1+2777/4000)*f-(q+j+q*(5871/10000)))/((1+13/4)*(1223/4000))
    have pos : 0 ≤ t := by unfold t; ring_nf; linarith
    have a := Nat.le_ceil t
    have c := Nat.ceil_lt_add_one pos
    unfold t at a c
    ring_nf at a c ⊢
    rw [max_le_iff]
    constructor <;> linarith
  ring_nf
  by_cases h : j ≤ l+f <;> linarith

theorem no_checks (l q j b : ℝ) (_hl : 0 ≤ l) (hq : 0 ≤ q)
    (_hj : 0 ≤ j) (loss : j ≤ b) :
    dispatchCost l 0 q j (18/5) (5522/10000) ≤ 43761/46000*l+2239/46000*b+18/5*sigma := by
  unfold dispatchCost sigma
  dsimp only
  split
  · rename_i h
    let t := (l+(1+2777/4000)*0-(q+j+q*(5522/10000)))/((1+18/5)*(1223/4000))
    have pos : 0 ≤ t := by unfold t; ring_nf; linarith
    have a := Nat.le_ceil t
    have c := Nat.ceil_lt_add_one pos
    unfold t at a c
    ring_nf at a c ⊢
    rw [max_le_iff]
    constructor <;> linarith
  ring_nf
  linarith

theorem scan_start (l f M : ℝ) (hl : 0 ≤ l) (hf : 0 ≤ f) (run : M ≤ l) :
    f ≤ l+(1+2777/4000)*f-sigma*M := by unfold sigma; linarith

end
end RhoFloor.Track115
