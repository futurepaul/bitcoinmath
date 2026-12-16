module
public import RhoFloor.Frontier.Track109Laws
public import RhoFloor.Frontier.Track109Witnesses

@[expose] public section
noncomputable section
namespace RhoFloor.Track109

open Finset Real
open scoped Classical
variable {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]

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

theorem small_sets_entropy {p : X → ℝ} (h : Law p) (k : ℕ)
    (light : ∀ s : Finset X, #s ≤ 2^k → ∑ i ∈ s, p i ≤ 0.6) :
    0.4*k*log 2 ≤ entropy p := by
  let a : ℝ := 1/2^k
  let H := univ.filter fun i => a < p i
  have pos : 0 < a := by unfold a; positivity
  have count : #H ≤ 2^k := by
    have hi := sum_le_sum (s := H) fun i hi => (mem_filter.mp hi).2.le
    have hi' := (hi.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun i _ _ => h.1 i))).trans_eq h.2
    rw [sum_const,nsmul_eq_mul] at hi'
    unfold a at hi'
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul] at hi'
    exact_mod_cast hi'
  have small := light H count
  have low := sum_filter_add_sum_filter_not univ (fun i => a < p i) p
  rw [h.2] at low
  have step (i : X) : (if ¬a < p i then p i else 0) * (k*log 2) ≤ -(p i*log (p i)) := by
    split
    next l =>
      rcases (h.1 i).eq_or_lt with e|e
      · simp [← e]
      have up := mul_le_mul_of_nonneg_left (log_le_log e (le_of_not_gt l)) e.le
      simp only [a,one_div,log_inv,log_pow] at up
      linarith
    · rw [zero_mul]
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (h.1 i)
        (log_nonpos (h.1 i) (atom_bill h i)))
  have v := sum_le_sum (s := univ) fun i _ => step i
  rw [← sum_mul,← sum_filter,sum_neg_distrib] at v
  rw [mul_assoc]
  apply le_trans _ v
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by positivity) (log_nonneg (by norm_num)))
  unfold H at small
  linarith

end RhoFloor.Track109
