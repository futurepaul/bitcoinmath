module
public import RhoFloor.Frontier.Track109Moments

@[expose] public section
noncomputable section
namespace RhoFloor.Track109

open Finset Real
open scoped Classical

variable {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]

def Law (p : X → ℝ) := (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1
def entropy (p : X → ℝ) := -∑ x, p x*log (p x)
def kl (p q : X → ℝ) := ∑ x, p x*(log (p x)-log (q x))
def covered (p q : X → ℝ) := ∀ x, 0 < p x → 0 < q x

omit [Fintype Z] in
theorem cut_independence (left : Z → X → ℝ) (right : Z → Y → ℝ)
    (prior : X → Y → ℝ) (factor : ∃ a : X → ℝ, ∃ b : Y → ℝ, ∀ x y, prior x y = a x*b y) :
    ∀ z,
    let w := fun x y => prior x y * (left z x * right z y)
    ∀ x y, w x y * (∑ i, ∑ j, w i j) = (∑ j, w x j)*(∑ i, w i y) := by
  obtain ⟨a,b,h⟩ := factor
  intro z w x y
  have e (i j) : w i j = (a i*left z i)*(b j*right z j) := by unfold w; rw [h]; ring
  simp only [e,← mul_sum,← sum_mul]
  ring

-- Every residual component has its own prior factor. The prior need not
-- split any further inside a component.
theorem joint_components (prior : (I → X) → ℝ) (part : I → X → ℝ)
    (factor : ∃ a : I → X → ℝ, (∀ i x, 0 ≤ a i x) ∧ ∀ x, prior x = ∏ i, a i (x i))
    (nonneg : ∀ i x, 0 ≤ part i x)
    (positive : 0 < ∑ x : I → X, prior x * ∏ i, part i (x i)) :
    ∃ p : I → X → ℝ, (∀ i, Law (p i)) ∧
      ∀ x, prior x * (∏ i, part i (x i)) /
        (∑ y : I → X, prior y * ∏ i, part i (y i)) = ∏ i, p i (x i) := by
  obtain ⟨a,ha,h⟩ := factor
  let g := fun i x => a i x*part i x
  let s := fun i => ∑ x, g i x
  have eq : (∑ x : I → X, prior x * ∏ i, part i (x i)) = ∏ i, s i := by
    simp only [h,← prod_mul_distrib,s,g,Fintype.prod_sum]
  rw [eq] at positive
  have nz (i) : s i ≠ 0 := fun e => positive.ne' (prod_eq_zero (mem_univ i) e)
  have np (i x) : 0 ≤ g i x := mul_nonneg (ha i x) (nonneg i x)
  refine ⟨fun i x => g i x / s i,fun i => ⟨fun x => div_nonneg (np i x)
    (sum_nonneg fun y _ => np i y),?_⟩,?_⟩
  · simp only [div_eq_mul_inv,← sum_mul]
    exact mul_inv_cancel₀ (nz i)
  intro x
  rw [eq,h,← prod_mul_distrib,prod_div_distrib]

def pathPrior (a _b c : Bool) : ℚ := if a = c then 1/4 else 0
def wirePath (a b c i j : Bool) : ℚ :=
  pathPrior a b c * (if i then 0 else 1) * (if j then 0 else 1)

theorem three_bit_counterexample :
    let P := fun a b c => wirePath a b c false false
    (∀ a b c i j, wirePath a b c i j ≠ 0 → i = false ∧ j = false) ∧
    (∀ a b c, P a b c = (if a = c then (1:ℚ)/2 else 0)*(1/2)) ∧
    (∑ a, ∑ b, ∑ c, P a b c) = 1 ∧
    (∀ x, (∑ b, ∑ c, P x b c) = 1/2 ∧ (∑ a, ∑ c, P a x c) = 1/2 ∧
      (∑ a, ∑ b, P a b x) = 1/2) ∧
    P false false false = 1/4 ∧ P false false false ≠ 1/2* (1/2) * (1/2) ∧
    (1/2:ℚ)*(1/2)*(1/2) = 1/8 := by
  simp only [Fintype.sum_bool]
  decide +kernel

theorem relative_entropy {p q : X → ℝ} (hp : Law p) (hq : Law q) (supp : covered p q) :
    0 ≤ kl p q := by
  have h (x) : p x - q x ≤ p x * (log (p x)-log (q x)) := by
    rcases (hp.1 x).eq_or_lt with e|e
    · rw [← e]; simpa using hq.1 x
    have u := supp x e
    have b := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos u e)) e.le
    rw [log_div u.ne' e.ne',mul_sub,mul_sub,mul_div_cancel₀ _ e.ne'] at b
    linarith
  have := sum_le_sum (s := univ) fun x _ => h x
  rwa [sum_sub_distrib,hp.2,hq.2,sub_self] at this

theorem log_sum (p q : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (supp : covered p q) :
    (∑ x, p x)*(log (∑ x, p x) - log (∑ x, q x)) ≤ kl p q := by
  let P := ∑ x, p x
  let Q := ∑ x, q x
  by_cases zero : ∀ x, p x = 0
  · simp [zero,kl]
  push Not at zero
  obtain ⟨i,hi⟩ := zero
  have a : 0 < P := (lt_of_le_of_ne (hp i) hi.symm).trans_le
    (single_le_sum (fun x _ => hp x) (mem_univ i))
  have b : 0 < Q := (supp i (lt_of_le_of_ne (hp i) hi.symm)).trans_le
    (single_le_sum (fun x _ => hq x) (mem_univ i))
  have step (x) : p x*(log P-log Q) + p x - P/Q*q x ≤ p x*(log (p x)-log (q x)) := by
    rcases (hp x).eq_or_lt with e|e
    · rw [← e]; simp; exact mul_nonneg (div_nonneg a.le b.le) (hq x)
    have c := supp x e
    have d := mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (div_pos (mul_pos (div_pos a b) c) e)) e.le
    rw [log_div (by positivity) e.ne',log_mul (by positivity) c.ne',
      log_div a.ne' b.ne',mul_sub,mul_sub,mul_div_cancel₀ _ e.ne'] at d
    linarith
  have h := sum_le_sum (s := univ) fun x _ => step x
  rw [sum_sub_distrib,sum_add_distrib,← sum_mul,← mul_sum] at h
  change P*(log P-log Q)+P-P/Q*Q ≤ _ at h
  rwa [div_mul_cancel₀ _ b.ne',add_sub_cancel_right] at h

def channel (p : X → ℝ) (K : X → Y → ℝ) (y : Y) := ∑ x, p x*K x y

theorem kl_processing {p q : X → ℝ} (hp : Law p) (hq : Law q) (supp : covered p q)
    (K : X → Y → ℝ) (stoch : ∀ x, Law (K x)) : kl (channel p K) (channel q K) ≤ kl p q := by
  have per (y) : channel p K y*(log (channel p K y)-log (channel q K y)) ≤
      ∑ x, p x * (log (p x)-log (q x))*K x y := by
    apply (log_sum (fun x => p x*K x y) (fun x => q x*K x y)
      (fun x => mul_nonneg (hp.1 x) ((stoch x).1 y))
      (fun x => mul_nonneg (hq.1 x) ((stoch x).1 y)) ?_).trans
    · apply sum_le_sum
      intro x _
      rcases (hp.1 x).eq_or_lt with e|e
      · simp [← e]
      rcases ((stoch x).1 y).eq_or_lt with t|t
      · simp [← t]
      rw [log_mul e.ne' t.ne',log_mul (supp x e).ne' t.ne']
      exact le_of_eq (by ring)
    intro x h
    exact mul_pos (supp x (pos_of_mul_pos_left h ((stoch x).1 y))) (pos_of_mul_pos_right h (hp.1 x))
  apply (sum_le_sum (s := univ) (fun y _ => per y)).trans_eq
  rw [sum_comm]
  simp only [← mul_sum,fun x => (stoch x).2,mul_one,kl]

theorem infinite_wire : ¬covered (fun x : Bool => if x then 1 else 0)
    (fun x => if x then 0 else 1) := by
  intro h
  simpa using h true (by simp)

end RhoFloor.Track109
