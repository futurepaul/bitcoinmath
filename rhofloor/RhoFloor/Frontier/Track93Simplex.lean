module

public import RhoFloor.Frontier.Track93Draws
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section
noncomputable section
namespace RhoFloor.Track93
open Track67 Finset Submodule

open Filter Topology
variable {I : Type} [Fintype I] {d : I → I → ℝ} {q : I → ℝ}

theorem prob_compact : IsCompact {q : I → ℝ | prob q} := by
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : I → ℝ)) (b := 1)) ?_ ?_
  · rw [show {q : I → ℝ | prob q} =
        (⋂ i, {q : I → ℝ | 0 ≤ q i}) ∩ {q | ∑ i, q i = 1} by ext; simp [prob]]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  intro p hp
  change prob p at hp
  exact ⟨hp.1,fun i => (single_le_sum (f := p) (fun j _ => hp.1 j) (mem_univ i)).trans hp.2.le⟩

theorem stationary (sym : ∀ i j, d i j = d j i) (zero : ∀ i, d i i = 0)
    (hq : prob q) (opt : ∀ p, prob p → energy d p ≤ energy d q) {a : I} (ha : 0 < q a) :
    avg q (d a) = energy d q := by
  classical
  let f (t : ℝ) := (1-t)^2*energy d q + 2*(1-t)*t*avg q (d a)
  have hm : IsLocalMax f 0 := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr ha) (show (0:ℝ) < 1 by norm_num)] with t ht
    have valid : prob (shift q a (1-t) t) := by
      refine ⟨?_,by rw [shift_sum,hq.2]; ring⟩
      intro i
      unfold shift
      split
      next h =>
        subst i
        have l : q a ≤ 1 := (single_le_sum (f := q) (fun j _ => hq.1 j) (mem_univ a)).trans hq.2.le
        rcases le_total 0 t with h|h
        · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2.le) ha.le) h
        nlinarith [ht.1]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2.le) (hq.1 _)) le_rfl
    have e := opt _ valid
    rw [shift_energy sym zero] at e
    simpa [f] using e
  have h := (hasDerivAt_id' (0:ℝ)).const_sub 1
  have eq := hm.hasDerivAt_eq_zero (((h.pow 2).mul_const (energy d q)).add
    ((((h.const_mul 2).mul (hasDerivAt_id' (0:ℝ)))).mul_const (avg q (d a))))
  norm_num at eq
  linarith

theorem triangle_optimal (sym : ∀ i j, d i j = d j i) (zero : ∀ i, d i i = 0)
    (pos : ∀ i j, 0 ≤ d i j) (tri : ∀ i j k, d i j + d i k + d j k ≤ 2)
    (hq : prob q) {a : I} (stat : avg q (d a) = energy d q) (ep : 0 < energy d q) :
    q a ≤ 1/2 ∧ energy d q ≤ 2*(1-q a)^2/(3-4*q a) := by
  classical
  let r := shift q a 1 (-q a)
  have hr (i) : 0 ≤ r i := by
    by_cases e : i = a
    · simp [r,shift,e]
    simpa [r,shift,e] using hq.1 i
  have sum : ∑ i, r i = 1-q a := by rw [show r = shift q a 1 (-q a) from rfl,shift_sum,hq.2]; ring
  have inc : avg r (d a) = energy d q := by
    rw [← stat]
    simp [avg,r,shift,add_mul,ite_mul,sum_add_distrib,zero]
  have en : energy d r = (1-2*q a)*energy d q := by
    rw [show r = shift q a 1 (-q a) from rfl,shift_energy sym zero,stat]; ring
  have nonneg : 0 ≤ energy d r :=
    sum_nonneg fun i _ => mul_nonneg (hr i) (sum_nonneg fun j _ => mul_nonneg (hr j) (pos i j))
  have half : q a ≤ 1/2 := by nlinarith
  refine ⟨half,(le_div_iff₀ (by linarith : 0 < 3-4*q a)).mpr ?_⟩
  have bound : (avg r fun i => avg r fun j => d a i + d a j + d i j) ≤
      avg r (fun _ => avg r fun _ => 2) :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (tri a i j) (hr j)) (hr i)
  have sc (c : ℝ) : avg r (fun _ => c) = (1-q a)*c := by rw [avg,← sum_mul,sum]
  have sm : (avg r fun i => (1-q a)*d a i) = (1-q a)*avg r (d a) := by
    simp only [avg,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp only [avg_add,sc,sm,inc] at bound
  unfold energy at en bound ⊢
  linarith only [en,bound]

theorem strict_limit {E α : ℝ} (a : α ≤ 1/2) (e : E ≤ 1/2+7*α/20)
    (t : E ≤ 2*(1-α)^2/(3-4*α)) : E < 576/1000 := by
  rcases le_total α (216/1000) with h|h
  · linarith
  rw [le_div_iff₀ (by linarith : 0 < 3-4*α)] at t
  apply lt_of_mul_lt_mul_right _ (by linarith : 0 ≤ 3-4*α)
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr a)]

theorem weighted_collision {n : ℕ} (x : I → Cube n) (hx : Function.Injective x)
    (sym : ∀ i j, d i j = d j i) (zero : ∀ i, d i i = 0) (pos : ∀ i j, 0 ≤ d i j)
    (sets : ∀ T : Finset I, 2*(∑ i ∈ T, ∑ j ∈ T, d i j) ≤ (T.card:ℝ)^2)
    (tri : ∀ i j k, d i j + d i k + d j k ≤ 2)
    (ind : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      x i + x j ≠ x k + x l → six d i j k l ≤ 3)
    (hq : prob q) : energy d q < 576/1000 := by
  classical
  have cont : Continuous (energy d) := by unfold energy avg; fun_prop
  obtain ⟨p,hp,maxim⟩ := prob_compact.exists_isMaxOn ⟨q,hq⟩ cont.continuousOn
  change prob p at hp
  have opt : ∀ v, prob v → energy d v ≤ energy d p := fun _ hv => maxim hv
  apply lt_of_le_of_lt (opt q hq)
  by_cases ep : 0 < energy d p
  · obtain ⟨i,hi⟩ : ∃ i, 0 < p i := by
      by_contra! h
      have := sum_nonpos (s := univ) fun i _ => h i
      linarith [hp.2]
    obtain ⟨a,_,ha⟩ := exists_max_image univ p ⟨i,mem_univ _⟩
    have stat := stationary sym zero hp opt (hi.trans_le (ha i (mem_univ _)))
    obtain ⟨half,t⟩ := triangle_optimal sym zero pos tri hp stat ep
    exact strict_limit half (combined_bound (matching_bound sym zero sets hp fun j => ha j (mem_univ _))
      (four_draw x hx tri ind hp)) t
  linarith

end RhoFloor.Track93
