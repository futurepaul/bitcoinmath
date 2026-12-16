module
public import RhoFloor.Frontier.Track103Game
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section
namespace RhoFloor.Track103
open Finset Real Filter Topology

def entropy {I : Type} [Fintype I] (p : I → ℝ) := -(∑ i, p i * log (p i))

theorem atom_cap {I : Type} [Fintype I] {p : I → ℝ} (hp : p ∈ laws I) {a : ℝ}
    (cap : ∀ i, p i ≤ a) : -log a ≤ entropy p := by
  apply neg_le_neg
  simpa only [← sum_mul,hp.2,one_mul] using sum_le_sum (s := univ) fun i _ =>
    (show p i * log (p i) ≤ p i * log a by
      rcases (hp.1 i).eq_or_lt with h|h
      · simp [← h]
      exact mul_le_mul_of_nonneg_left (log_le_log h (cap i)) h.le)

theorem entropy_max {I : Type} [Fintype I] [Nonempty I] {p : I → ℝ}
    (hp : p ∈ laws I) : entropy p ≤ log (Fintype.card I) := by
  let n : ℝ := Fintype.card I
  have hn : 0 < n := by unfold n; exact_mod_cast Fintype.card_pos
  have h (i) : - (p i * log (p i)) ≤ p i * log n + (1/n-p i) := by
    rcases (hp.1 i).eq_or_lt with e|e
    · rw [← e]; simp; positivity
    have t := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
      (show 0 < (1/n)/p i by positivity)) e.le
    rw [log_div (by positivity) e.ne',one_div,log_inv,mul_sub,mul_sub,
      mul_div_cancel₀ _ e.ne'] at t
    rw [one_div]; linarith
  have b := sum_le_sum (s := univ) fun i _ => h i
  rw [sum_neg_distrib,sum_add_distrib,← sum_mul,sum_sub_distrib,sum_const,card_univ,
    nsmul_eq_mul,hp.2,one_mul] at b
  change _ ≤ log n + (n*(1/n)-1) at b
  rwa [mul_one_div_cancel hn.ne',sub_self,add_zero] at b

def marginal {I J : Type} [Fintype J] (p : I × J → ℝ) (i : I) := ∑ j, p (i,j)

theorem conditional_entropy {I J : Type} [Fintype I] [Nonempty I] [Fintype J]
    {q : ℝ} (hq : 0 < q) {p : I × J → ℝ} (hp : p ∈ laws (I × J))
    (cap : ∀ a, p a ≤ 2/(Fintype.card I*q)) :
    logb 2 (q/2) ≤ (entropy p - entropy (marginal p))/log 2 := by
  have hn : 0 < (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  have hm : marginal p ∈ laws I :=
    ⟨fun i => sum_nonneg fun j _ => hp.1 (i,j),by rw [← hp.2,Fintype.sum_prod_type]; rfl⟩
  have h := atom_cap hp cap
  rw [log_div (by norm_num) (by positivity),log_mul hn.ne' hq.ne'] at h
  rw [logb,div_le_div_iff_of_pos_right (log_pos (by norm_num)),log_div hq.ne' (by norm_num)]
  linarith [entropy_max hm]

def capped {I : Type} [Fintype I] (μ : I → ℝ) :=
  laws I ∩ {η | ∀ i, η i ≤ 2 * μ i}

theorem capped_space {I : Type} [Fintype I] [Nonempty I] {μ : I → ℝ} (h : μ ∈ laws I) :
    (capped μ).Nonempty ∧ Convex ℝ (capped μ) ∧ IsCompact (capped μ) := by
  refine ⟨⟨μ,h,fun i => by linarith [h.1 i]⟩,(law_space I).2.1.inter ?_,
    (law_space I).2.2.inter_right ?_⟩
  · intro x hx y hy a b ha hb hab i
    change a*x i+b*y i ≤ _
    exact (add_le_add (mul_le_mul_of_nonneg_left (hx i) ha)
      (mul_le_mul_of_nonneg_left (hy i) hb)).trans_eq (by rw [← add_mul,hab,one_mul])
  · rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (continuous_apply i) continuous_const

def payoff {E D : Type} [Fintype E] [Fintype D] (b : ℝ)
    (u t : (E → ℝ) × (D → ℝ)) :=
  (∑ a, u.2 a * t.2 a) - b * ∑ e, u.1 e * t.1 e

theorem table_game {E D : Type} [Fintype E] [Nonempty E] [Fintype D] [Nonempty D]
    {μ : D → ℝ} (hμ : μ ∈ laws D) (b : ℝ)
    {K : Set ((E → ℝ) × (D → ℝ))} (hk : K.Nonempty ∧ Convex ℝ K ∧ IsCompact K)
    (pair : ∀ α ∈ laws E, ∀ η ∈ capped μ, ∃ t ∈ K, 0 < payoff b (α,η) t) :
    ∃ t ∈ K, ∀ η ∈ capped μ, ∀ e, b * t.1 e < ∑ a, η a * t.2 a := by
  classical
  obtain ⟨en,ec,ek⟩ := law_space E
  obtain ⟨dn,dc,dk⟩ := capped_space hμ
  obtain ⟨⟨α,η⟩,⟨ha,hd⟩,t,ht,h⟩ := game (payoff b)
    (X := laws E ×ˢ capped μ) ⟨en.prod dn,ec.prod dc,ek.prod dk⟩ hk
    (by unfold Function.uncurry payoff; fun_prop)
    (by intros; simp only [payoff,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
          Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,sum_add_distrib,← mul_sum]; ring)
    (by intro r s x y z; simp only [payoff,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
          Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,sum_add_distrib]
        simp only [mul_left_comm _ r, mul_left_comm _ s, ← mul_sum]; ring)
  obtain ⟨v,hv,pos⟩ := pair α ha η hd
  refine ⟨t,ht,fun ξ hξ e => ?_⟩
  have m := pos.trans_le (h ((fun j => if j = e then 1 else 0),ξ) ⟨point_law e,hξ⟩ v hv)
  simpa [payoff,ite_mul,sub_pos] using m

theorem cheap_half {D : Type} [Fintype D] {μ : D → ℝ} (hμ : μ ∈ laws D)
    (x : D → ℝ) {c : ℝ} (gap : ∀ η ∈ capped μ, c < ∑ i, η i * x i) :
    1/2 ≤ ∑ i with c ≤ x i, μ i := by
  let s := univ.filter fun i => x i < c
  let a := ∑ i ∈ s, μ i
  by_contra! small
  have m := sum_filter_add_sum_filter_not univ (fun i => x i < c) μ
  simp only [not_lt,hμ.2] at m
  have ha : 1/2 < a := by unfold a s; linarith
  have pos : 0 < a := by linarith
  let η := fun i => if x i < c then μ i/a else 0
  have law : η ∈ laws D := by
    refine ⟨fun i => by unfold η; split; exact div_nonneg (hμ.1 i) pos.le; exact le_rfl,?_⟩
    rw [show (∑ i, η i) = a/a by simp [η,← sum_filter,div_eq_mul_inv,← sum_mul,a,s]]
    exact div_self pos.ne'
  have cap : η ∈ capped μ := by
    refine ⟨law,fun i => ?_⟩
    unfold η
    split
    · rw [div_le_iff₀ pos]; nlinarith [hμ.1 i]
    · linarith [hμ.1 i]
  have h (i) : η i * x i ≤ η i * c := by
    by_cases e : x i < c
    · exact mul_le_mul_of_nonneg_left e.le (law.1 i)
    simp [η,e]
  have t := sum_le_sum (s := univ) fun i _ => h i
  rw [← sum_mul,law.2,one_mul] at t
  exact (gap η cap).not_ge t

theorem simultaneous_moments {D : Type} [Fintype D] {μ : D → ℝ} (hμ : μ ∈ laws D)
    (x : D → ℝ) (hx : ∀ i, 0 ≤ x i) {b : ℝ} (hb : 0 ≤ b)
    (mass : 1/2 ≤ ∑ i with b ≤ x i, μ i) (p : ℝ) (hp : 1 ≤ p) :
    b^p/2 ≤ ∑ i, μ i * x i ^ p := by
  have e := mul_le_mul_of_nonneg_right mass (rpow_nonneg hb p)
  rw [sum_mul,one_div] at e
  rw [div_eq_inv_mul]
  apply e.trans
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun i => b ≤ x i) univ)
    (fun i _ _ => mul_nonneg (hμ.1 i) (rpow_nonneg (hx i) p)))
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (rpow_le_rpow hb (mem_filter.mp hi).2 (by linarith)) (hμ.1 i)

end RhoFloor.Track103
