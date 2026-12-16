module
-- Shared finite lemmas adapted from Track 109. See the Track 113 proof draft.
public import RhoFloor.Frontier.Track113Moments

@[expose] public section
noncomputable section
namespace RhoFloor.Track113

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

theorem atom_bill {p : X → ℝ} (h : Law p) (x : X) : p x ≤ 1 :=
  (single_le_sum (s := univ) (fun i _ => h.1 i) (mem_univ x)).trans_eq h.2

theorem entropy_nonneg {p : X → ℝ} (h : Law p) : 0 ≤ entropy p := by
  apply neg_nonneg.mpr
  exact sum_nonpos fun x _ => mul_nonpos_of_nonneg_of_nonpos (h.1 x)
    (log_nonpos (h.1 x) (atom_bill h _))

theorem entropy_max [Nonempty X] {p : X → ℝ} (h : Law p) :
    entropy p ≤ log (Fintype.card X) := by
  let q := fun _ : X => (Fintype.card X : ℝ)⁻¹
  have u : Law q := ⟨fun x => by unfold q; positivity,by simp [q,card_univ,Fintype.card_ne_zero]⟩
  have m := relative_entropy h u (fun _ _ => by unfold q; positivity)
  simp only [kl,q,log_inv,mul_sub,sum_sub_distrib,← sum_mul,h.2,one_mul] at m
  unfold entropy
  linarith

def info (w : X → ℝ) (p : X → Z → ℝ) (q : Z → ℝ) := ∑ x, w x * kl (p x) q

theorem info_bound (w : X → ℝ) (p : X → Z → ℝ) (q : Z → ℝ)
    (hw : Law w) (hp : ∀ x, Law (p x)) (mix : ∀ z, ∑ x, w x*p x z = q z) :
    info w p q ≤ entropy q := by
  have split (x) : kl (p x) q = -entropy (p x) - ∑ z, p x z * log (q z) := by
    simp [kl,entropy,mul_sub,sum_sub_distrib]
  simp only [info,split,mul_sub,sum_sub_distrib,mul_sum]
  rw [sum_comm (f := fun x z => w x*(p x z * log (q z)))]
  simp only [← mul_assoc,← sum_mul,mix]
  have h : ∑ x, w x * -entropy (p x) ≤ 0 :=
    sum_nonpos fun x _ => mul_nonpos_of_nonneg_of_nonpos (hw.1 x) (neg_nonpos.mpr (entropy_nonneg (hp x)))
  unfold entropy at *
  linarith

theorem info_processing (w : X → ℝ) (p : X → Z → ℝ) (q : Z → ℝ) (K : Z → Y → ℝ)
    (hw : Law w) (hp : ∀ x, Law (p x)) (hq : Law q)
    (supp : ∀ x, covered (p x) q) (stoch : ∀ z, Law (K z)) :
    info w (fun x => channel (p x) K) (channel q K) ≤ info w p q :=
  sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (kl_processing (hp x) hq (supp x) K stoch) (hw.1 x)

theorem cut_information {k : ℕ} (w : X → ℝ) (p : X → (Fin k → Bool) → ℝ)
    (q : (Fin k → Bool) → ℝ) (K : (Fin k → Bool) → Y → ℝ)
    (hw : Law w) (hp : ∀ x, Law (p x)) (hq : Law q)
    (mix : ∀ z, ∑ x, w x*p x z = q z)
    (supp : ∀ x, covered (p x) q) (stoch : ∀ z, Law (K z)) :
    info w (fun x => channel (p x) K) (channel q K) ≤ info w p q ∧
    info w p q ≤ entropy q ∧ entropy q ≤ k * log 2 := by
  refine ⟨info_processing w p q K hw hp hq supp stoch,info_bound _ _ _ hw hp mix,?_⟩
  simpa [log_pow] using entropy_max hq

theorem wire_entropy (p : (I → Bool) → ℝ) (m : I → Bool → ℝ)
    (law : Law p) (laws : ∀ i, Law (m i))
    (marginal : ∀ i b, (∑ z : I → Bool, if z i = b then p z else 0) = m i b) :
    entropy p ≤ ∑ i, entropy (m i) := by
  let q := fun z : I → Bool => ∏ i, m i (z i)
  have qlaw : Law q := by
    refine ⟨fun z => prod_nonneg (fun i _ => (laws i).1 _),?_⟩
    unfold q
    rw [← Fintype.prod_sum]
    simp only [fun i => (laws i).2,prod_const_one]
  have pos (z) (h : 0 < p z) (i) : 0 < m i (z i) := by
    rw [← marginal]
    apply sum_pos' (fun x _ => by split; exact law.1 _; exact le_rfl)
    exact ⟨z,mem_univ _,by simpa⟩
  have u := relative_entropy law qlaw (fun z h => prod_pos fun i _ => pos z h i)
  have eq (z) : p z*log (q z) = ∑ i, p z*log (m i (z i)) := by
    rcases (law.1 z).eq_or_lt with e|e
    · simp [← e]
    rw [← mul_sum,show log (q z) = _ from log_prod (fun i _ => (pos z e i).ne')]
  have me (i) : ∑ z, p z*log (m i (z i)) = ∑ b, m i b*log (m i b) := by
    conv => rhs; arg 2; ext b; lhs; rw [← marginal]
    simp only [sum_mul,ite_mul,zero_mul]
    rw [sum_comm (s := univ (α := Bool))]
    simp
  simp only [kl,mul_sub,sum_sub_distrib,eq] at u
  rw [sum_comm] at u
  simp_rw [me] at u
  simp only [entropy,sum_neg_distrib]
  linarith

end RhoFloor.Track113
