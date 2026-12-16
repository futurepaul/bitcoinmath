module
public import RhoFloor.Frontier.Track103Entropy

@[expose] public section
noncomputable section
namespace RhoFloor.Track103
open Finset Real Filter Topology

theorem normalize_table {E D : Type} [Fintype E] [Nonempty E] [Fintype D]
    {μ : D → ℝ} (hμ : μ ∈ laws D) (u : E → ℝ) (v : D → ℝ)
    (hu : ∀ i, 0 ≤ u i) (connect : (∀ i, u i = 0) → ∀ j, v j = 0)
    {b : ℝ} (hb : 0 ≤ b)
    (gap : ∀ η ∈ capped μ, ∀ i, b*u i < ∑ j, η j * v j) :
    ∃ m : ℝ, 0 < m ∧ (∀ i, √(u i/m) ≤ 1) ∧
      1/2 ≤ ∑ j with √b ≤ √(v j/m), μ j := by
  obtain ⟨e,_,top⟩ := exists_max_image univ u univ_nonempty
  have hm : 0 < u e := by
    by_contra! h
    have z := connect fun i => le_antisymm ((top i (mem_univ i)).trans h) (hu i)
    have g := gap μ ⟨hμ,fun i => by linarith [hμ.1 i]⟩ e
    simp only [z,mul_zero,sum_const_zero] at g
    exact g.not_ge (mul_nonneg hb (hu e))
  refine ⟨u e,hm,fun i => sqrt_le_iff.mpr ⟨zero_le_one,by
    rw [one_pow,div_le_iff₀ hm,one_mul]; exact top i (mem_univ i)⟩,?_⟩
  have h := cheap_half hμ v (c := b*u e) (fun η hη => gap η hη e)
  apply h.trans
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hμ.1 i)
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,sqrt_le_sqrt ((le_div_iff₀ hm).mpr (mem_filter.mp hi).2)⟩

-- The pair-law estimate is the paper input. All edge laws are allowed.
theorem no_ports_separation {E I J : Type} [Fintype E] [Nonempty E]
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {μ : I × J → ℝ} (hμ : μ ∈ laws (I × J)) {q b C : ℝ}
    (hq : 0 < q) (hb : 0 ≤ b) (small : C*(1+b) < logb 2 (q/2))
    (uniform : ∀ a, μ a ≤ 1/(Fintype.card I*q))
    {K : Set ((E → ℝ) × (I × J → ℝ))} (hk : K.Nonempty ∧ Convex ℝ K ∧ IsCompact K)
    (positive : ∀ t ∈ K, ∀ i, 0 ≤ t.1 i)
    (connected : ∀ t ∈ K, (∀ i, t.1 i = 0) → ∀ j, t.2 j = 0)
    (pair : ∀ α ∈ laws E, ∀ η ∈ capped μ, (∀ t ∈ K, payoff b (α,η) t ≤ 0) →
      (entropy η - entropy (marginal η))/log 2 ≤ C*(1+b)) :
    ∃ t ∈ K, ∃ m : ℝ, 0 < m ∧ (∀ i, √(t.1 i/m) ≤ 1) ∧
      ∀ p : ℝ, 1 ≤ p → (√b)^p/2 ≤ ∑ j, μ j * (√(t.2 j/m))^p := by
  have sep : ∀ α ∈ laws E, ∀ η ∈ capped μ, ∃ t ∈ K, 0 < payoff b (α,η) t := by
    intro α hα η hη
    by_contra! no
    have h := conditional_entropy hq hη.1 fun a => (hη.2 a).trans
      ((mul_le_mul_of_nonneg_left (uniform a) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))
    exact small.not_ge (h.trans (pair α hα η hη no))
  obtain ⟨t,ht,g⟩ := table_game hμ b hk sep
  obtain ⟨m,hm,e,h⟩ := normalize_table hμ _ _ (positive t ht) (connected t ht) hb g
  exact ⟨t,ht,m,hm,e,simultaneous_moments hμ _ (fun _ => sqrt_nonneg _) (sqrt_nonneg _) h⟩

theorem separation_scale {C W : ℝ} (hc : 0 < C) (large : 2*C+2 < W) :
    C*(1 + W/(2*C)) < W-1 := by field_simp; nlinarith

-- A placement is summarized by mean distance, pair RMS, edge RMS and
-- maximum edge length. The parameter d bounds degrees throughout a family.
abbrev Stats := ℝ × ℝ × ℝ × ℝ

def fullPorts {G : Type} (valid : ℕ → G → Prop) (regular : G → Prop)
    (order : G → ℕ) (tests : G → Set Stats) : Prop :=
  ∃ (d : ℕ) (a : ℕ → G) (C : ℝ), 0 < C ∧ Tendsto (order ∘ a) atTop atTop ∧
    ∀ i, valid d (a i) ∧ regular (a i) ∧ ∀ s ∈ tests (a i), s.2.1 ≤ C*s.2.2.1

def weakPorts {G : Type} (valid : ℕ → G → Prop) (order : G → ℕ) (tests : G → Set Stats) : Prop :=
  ∃ (d : ℕ) (a : ℕ → G), Tendsto (order ∘ a) atTop atTop ∧ (∀ i, valid d (a i)) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ s ∈ tests (a i), s.2.2.2 ≤ 1 →
      s.1 ≤ ε * √(logb 2 (order (a i)))

theorem weak_equivalence {G : Type} (valid : ℕ → G → Prop) (regular : G → Prop)
    (order : G → ℕ) (tests : G → Set Stats)
    (means : ∀ g s, s ∈ tests g → s.1 ≤ s.2.1 ∧ s.2.2.1 ≤ s.2.2.2)
    (separationLaw : ¬fullPorts valid regular order tests → ∀ d, ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n : ℕ in atTop, ∀ g, valid d g → order g = n →
        ∃ s ∈ tests g, s.2.2.2 ≤ 1 ∧ c*√(logb 2 n) ≤ s.1) :
    fullPorts valid regular order tests ↔ weakPorts valid order tests := by
  constructor
  · rintro ⟨d,a,C,hc,top,h⟩
    refine ⟨d,a,top,fun i => (h i).1,fun ε he => ?_⟩
    have t := tendsto_sqrt_atTop.comp ((tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp top))
    filter_upwards [t.eventually (eventually_ge_atTop (C/ε))] with i hi
    intro s hs u
    obtain ⟨x,y⟩ := means _ _ hs
    have z : C ≤ ε * √(logb 2 (order (a i))) := by rw [mul_comm,← div_le_iff₀ he]; exact hi
    exact x.trans (((h i).2.2 s hs).trans
      ((mul_le_of_le_one_right hc.le (y.trans u)).trans z))
  · rintro ⟨d,a,top,h,weak⟩
    by_contra no
    obtain ⟨c,hc,sep⟩ := separationLaw no d
    obtain ⟨i,low,up,big⟩ := ((top.eventually sep).and
      ((weak (c/2) (by positivity)).and (top.eventually (eventually_gt_atTop 1)))).exists
    obtain ⟨s,hs,u,hv⟩ := low (a i) (h i) rfl
    have p := sqrt_pos.mpr (logb_pos (by norm_num : (1:ℝ) < 2)
      (show (1:ℝ) < order (a i) by exact_mod_cast big))
    exact (mul_lt_mul_of_pos_right (by linarith : c/2 < c) p).not_ge (hv.trans (up s hs u))

theorem atom_example :
    let p := fun _ : Bool × Bool => (1/4:ℝ)
    p ∈ laws (Bool × Bool) ∧ entropy p - entropy (marginal p) = log 2 := by
  intro p
  refine ⟨⟨fun _ => by norm_num [p],by norm_num [p,Fintype.sum_prod_type,Fintype.sum_bool]⟩,?_⟩
  have e : log 4 = 2 * log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]; norm_num
  norm_num [p,entropy,marginal,Fintype.sum_prod_type,Fintype.sum_bool,log_div,e]
  ring

end RhoFloor.Track103
