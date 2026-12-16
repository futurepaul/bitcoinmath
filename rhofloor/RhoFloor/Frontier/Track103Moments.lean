module
public import RhoFloor.Frontier.Track103Expansion
public import RhoFloor.Frontier.Track103Ports

@[expose] public section
noncomputable section
namespace RhoFloor.Track103
open Finset Real Filter Topology

theorem upper_half {V : Type} [Fintype V] (a : V → ℝ) (ha : ∀ v, 0 ≤ a v)
    {b : ℝ} (hb : 0 ≤ b) (mean : ∑ v, a v ≤ Fintype.card V*b) :
    2*#{v | 2*b < a v} ≤ Fintype.card V := by
  let s := univ.filter fun v => 2*b < a v
  by_cases e : s.Nonempty
  · have h := sum_lt_sum_of_nonempty e (fun v hv => (mem_filter.mp hv).2)
    have u := h.trans_le ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun v _ _ => ha v)).trans mean)
    rw [sum_const,nsmul_eq_mul] at u
    have x : 2*(s.card:ℝ) < Fintype.card V := by
      by_contra! no
      linarith [mul_le_mul_of_nonneg_right no hb]
    exact_mod_cast x.le
  change 2*s.card ≤ _
  simp [not_nonempty_iff_eq_empty.mp e]

-- Existence is uniform in the order p, the constant is not.
theorem matching_power (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] :
    ∃ σ : Draw V, Expands σ ∧ ∀ (a : V → ℝ) (d : V → V → ℝ) (p E C τ : ℝ),
      let n : ℝ := Fintype.card V
      let L := (1+logb 2 n)^(1/2+τ)
      1 ≤ p → 0 ≤ E → 0 ≤ C → 0 < τ → (∀ v, 0 ≤ a v) →
      (∀ v w, |a v-a w| ≤ d v w) → (∀ v w, d v w ≤ a v+a w) →
      (∑ v, a v) ≤ n*(C*L*E) → (∑ i, ∑ v, d v (σ i v)^p) ≤ n*C*E^p →
      (∑ v, ∑ w, d v w^p)/n^2 ≤ ((8*C)^p + 4*4^p*(32*p)^p*C)*(L*E)^p := by
  obtain ⟨σ,h⟩ := expansion_exists V
  refine ⟨σ,h,?_⟩
  intro a d p E C τ n L hp he hc ht ha metric via mean edges
  have hn : 1 ≤ n := by unfold n; exact_mod_cast Fintype.card_pos (α := V)
  have hl : 1 ≤ L := Real.one_le_rpow
    (by have : 0 ≤ logb 2 n := div_nonneg (log_nonneg hn) (log_nonneg (by norm_num)); linarith)
    (by linarith)
  have lp : 0 < L := by linarith
  have pp : 0 < p := by linarith
  have np : 0 < n := by linarith
  have m := upper_moment h a d (2*(C*L*E)) (by positivity)
    (upper_half a ha (by positivity) mean) metric via p hp
  have e := edges.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow he (le_mul_of_one_le_left he hl) pp.le) (by positivity : 0 ≤ n*C))
  rw [div_le_iff₀ (by positivity)]
  rw [show 4*(2*(C*L*E)) = 8*C*(L*E) by ring,
    mul_rpow (show 0 ≤ 8*C by positivity) (by positivity : 0 ≤ L*E)] at m
  apply m.trans
  apply (add_le_add_right (mul_le_mul_of_nonneg_left e
    (show 0 ≤ 4*(Fintype.card V : ℝ)*4^p*(32*p)^p by positivity)) _).trans
  unfold n
  exact le_of_eq (by ring)

theorem path_radius {V I : Type} [Fintype V] [Fintype I] [DecidableEq I] (home : V → I)
    (r : I → ℝ) (a cost : V → ℝ) {L : ℝ} (hr : ∀ i, 0 ≤ r i)
    (route : ∀ v, a v ≤ r (home v) + cost v)
    (size : ∀ i, (#{v | home v = i} : ℝ) ≤ L) :
    ∑ v, a v ≤ L * ∑ i, r i + ∑ v, cost v := by
  apply (sum_le_sum (s := univ) fun v _ => route v).trans
  rw [sum_add_distrib,← sum_fiberwise univ home (fun v => r (home v)),mul_sum]
  refine add_le_add_left (sum_le_sum fun i _ => ?_) _
  have h := mul_le_mul_of_nonneg_right (size i) (hr i)
  simpa only [sum_const,nsmul_eq_mul] using
    (sum_congr (s₁ := univ.filter fun v => home v = i) rfl
      (f := fun v => r (home v)) (g := fun _ => r i) (fun v hv =>
        congrArg r (mem_filter.mp hv).2)).le.trans (by simpa using h : (∑ _v ∈
        univ.filter fun v => home v = i, r i) ≤ L*r i)

theorem four_site_game :
    let μ := fun _ : Fin 4 × Fin 4 => (1/16:ℝ)
    let D := fun a : Fin 4 × Fin 4 => if a.1 = a.2 then (0:ℝ) else 1
    μ ∈ laws (Fin 4 × Fin 4) ∧
    (∀ η ∈ capped μ, ∀ α ∈ laws (Fin 4), 0 < payoff (1/4) (α,η) (fun _ => 1,D)) ∧
    (∀ p : ℝ, 1 ≤ p → (∑ a, μ a * (D a)^p) = 3/4) := by
  intro μ D
  refine ⟨⟨fun _ => by norm_num [μ],by norm_num [μ]⟩,?_,?_⟩
  · intro η h α ha
    have c := sum_le_sum (s := univ) fun i : Fin 4 => fun _ => h.2 (i,i)
    norm_num [μ] at c
    have e : ∑ a, η a * D a = 1 - ∑ i, η (i,i) := by
      rw [← h.1.2,Fintype.sum_prod_type,Fintype.sum_prod_type,← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      have f (j : Fin 4) : η (i,j) * D (i,j) = η (i,j) - (if j = i then η (i,j) else 0) := by
        by_cases g : j = i <;> simp [D,g,Ne.symm]
      simp_rw [f,sum_sub_distrib]
      simp
    simp only [payoff,e,mul_one,ha.2]
    linarith
  · intro p hp
    have pos : 0 < p := by linarith
    norm_num [Fintype.sum_prod_type,Fin.sum_univ_succ,μ,D,zero_rpow pos.ne']

end RhoFloor.Track103
