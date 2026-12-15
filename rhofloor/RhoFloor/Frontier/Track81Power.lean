module

public import RhoFloor.Frontier.Track81Walk
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section
namespace RhoFloor.Track81
open Track73 Track73.Atlas
noncomputable section

open Finset
variable {V J E : Type} [Fintype V] [DecidableEq V]

def innerQ (d x y : Vec V) := ∑ i, d i * x i * y i

omit [DecidableEq V] in
theorem inner_sym (d x y : Vec V) : innerQ d x y = innerQ d y x :=
  sum_congr rfl (fun _ _ => by ring)

omit [DecidableEq V] in
private theorem inner_nn {d : Vec V} (hd : ∀ i, 0 < d i) (x : Vec V) :
    0 ≤ innerQ d x x := by
  apply sum_nonneg
  intro i _
  rw [mul_assoc,← sq]
  exact mul_nonneg (hd i).le (sq_nonneg _)

omit [DecidableEq V] in
theorem inner_cs {d : Vec V} (hd : ∀ i, 0 < d i) (x y : Vec V) :
    innerQ d x y ^ 2 ≤ innerQ d x x * innerQ d y y := by
  unfold innerQ
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro i _; rw [mul_assoc,← sq]; exact mul_nonneg (hd i).le (sq_nonneg _)
  · intro i _; rw [mul_assoc,← sq]; exact mul_nonneg (hd i).le (sq_nonneg _)
  intro i _; exact le_of_eq (by ring)

private theorem inner_unit (d x : Vec V) (v : V) :
    innerQ d x (unitV v) = d v * x v := by simp [innerQ,unitV,Pi.single_apply]

def Reversible (d : Vec V) (M : Vec V → Vec V) :=
  ∀ x y, innerQ d x (M y) = innerQ d (M x) y

omit [DecidableEq V] in
private theorem reversible_iterate {d : Vec V} {M : Vec V → Vec V}
    (h : Reversible d M) (k : ℕ) : Reversible d (M^[k]) := by
  induction k with
  | zero => intro x y; rfl
  | succ k ih =>
    intro x y
    rw [Function.iterate_succ_apply',h,ih,Function.iterate_succ_apply]

private theorem half_trace {d : Vec V} (hd : ∀ i, 0 < d i) {M : Vec V → Vec V}
    (h : Reversible d M) (x : Vec V) :
    innerQ d (M x) (M x) ≤ innerQ d x x * ∑ i, M (M (unitV i)) i := by
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  have he := inner_cs hd x (M (unitV i))
  rw [h,inner_unit,← h,inner_sym d (unitV i),inner_unit] at he
  apply le_of_mul_le_mul_left _ (hd i)
  linarith only [he]

omit [DecidableEq V] in
private theorem power_step {d : Vec V} (hd : ∀ i, 0 < d i) {M : Vec V → Vec V}
    (h : Reversible d M) (x : Vec V) {δ : ℚ} (hδ : 0 < δ)
    (hx : 0 < innerQ d x x) (hb : δ * innerQ d x x ≤ |innerQ d x (M x)|)
    (k : ℕ) :
    δ^(2^k) * innerQ d x x ≤ |innerQ d x (M^[2^k] x)| := by
  induction k with
  | zero => simpa using hb
  | succ k ih =>
    have hh := pow_le_pow_left₀ (by positivity) ih 2
    rw [sq_abs] at hh
    have he := hh.trans (inner_cs hd x _)
    rw [pow_succ, mul_two,Function.iterate_add_apply,reversible_iterate h]
    apply le_trans _ (le_abs_self _)
    apply le_of_mul_le_mul_left _ hx
    rw [pow_add]
    linarith only [he]

theorem trace_controls {d : Vec V} (hd : ∀ i, 0 < d i) {M : Vec V → Vec V}
    (h : Reversible d M) (k : ℕ) :
    let T := ∑ i, M^[2^(k+1)] (unitV i) i
    0 ≤ T ∧ ∀ δ : ℚ, 0 < δ → T < δ^(2^(k+1)) →
      ∀ x, |innerQ d x (M x)| ≤ δ * innerQ d x x := by
  intro T
  have e (x) : M^[2^(k+1)] x = M^[2^k] (M^[2^k] x) := by
    rw [pow_succ,mul_two,Function.iterate_add_apply]
  have hr := reversible_iterate h (2^k)
  constructor
  · apply sum_nonneg
    intro i _
    rw [e]
    apply nonneg_of_mul_nonneg_right _ (hd i)
    rw [← inner_unit,inner_sym,hr]
    exact inner_nn hd _
  intro δ hδ ht x
  by_contra! hh
  have hx : 0 < innerQ d x x := by
    by_contra! he
    have hz := (inner_nn hd x).antisymm he
    rw [← hz,mul_zero] at hh
    have hc := inner_cs hd x (M x)
    rw [← hz,zero_mul,← sq_abs] at hc
    exact (not_lt.mpr hc) (by positivity)
  have hl := power_step hd h x hδ hx hh.le (k+1)
  rw [e,hr,abs_of_nonneg (inner_nn hd _)] at hl
  have hu := hl.trans (half_trace hd hr x)
  have eT : T = ∑ i, M^[2^k] (M^[2^k] (unitV i)) i := sum_congr rfl fun i _ => congrFun (e (unitV i)) i
  rw [← eT,mul_comm] at hu
  exact (not_lt.mpr hu) (mul_lt_mul_of_pos_left ht hx)

variable [Fintype E]

def transfer (A : Walk J V E) (s : Cube J) (x : Vec V) : Vec V :=
  fun u => ∑ e, A.row u e * (phase s (A.label e) * x (A.next e))

omit [Fintype V] [DecidableEq V] in
theorem paths_apply (A : Walk J V E) (s : Cube J)
    (h : ∀ e S, phase s (A.change e S) = phase s S * phase s (A.label e))
    (x : Vec V) (n : ℕ) (S : Finset J) (u : V) :
    paths A (phase s) x n S u = phase s S * (transfer A s)^[n] x u := by
  induction n generalizing S u with
  | zero => rfl
  | succ n ih =>
    rw [paths,Function.iterate_succ_apply',transfer,Finset.mul_sum]
    apply sum_congr rfl
    intro e _
    rw [ih,h]; ring

theorem power_certificate (A : Walk J V E) (s : Cube J)
    (hc : ∀ e S, phase s (A.change e S) = phase s S * phase s (A.label e))
    {d : Vec V} (hd : ∀ i, 0 < d i) (h : Reversible d (transfer A s)) (k : ℕ) :
    let T := walkTrace A (2^(k+1)) (phase s)
    0 ≤ T ∧ ∀ δ : ℚ, 0 < δ → T < δ^(2^(k+1)) →
      ∀ x, |innerQ d x (transfer A s x)| ≤ δ * innerQ d x x := by
  have e : walkTrace A (2^(k+1)) (phase s) =
      ∑ i, (transfer A s)^[2^(k+1)] (unitV i) i := by
    apply sum_congr rfl
    intro i _
    rw [paths_apply A s hc,show phase s ∅ = 1 from prod_empty,one_mul]
  rw [e]; exact trace_controls hd h k
