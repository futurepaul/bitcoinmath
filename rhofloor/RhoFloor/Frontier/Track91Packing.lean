module
public import RhoFloor.Frontier.Track91Fourier

@[expose] public section
noncomputable section
namespace RhoFloor.Track91
open RhoFloor.Frontier.Track52 Finset

variable {D K s : ℕ}
abbrev Graph (D K : ℕ) := Fin D × Fin 8 → Fin K

def edges (a : Finset (Fin D)) := a ×ˢ (univ : Finset (Fin 8))
def neighbors (g : Graph D K) (a : Finset (Fin D)) := (edges a).image g
def Expands (g : Graph D K) (s : ℕ) :=
  ∀ a : Finset (Fin D), a.Nonempty → a.card ≤ s → 4*a.card < (neighbors g a).card

def trapped (a : Finset (Fin D)) (b : Finset (Fin K)) : Finset (Graph D K) :=
  Fintype.piFinset (fun p => if p ∈ edges a then b else univ)

private theorem trapped_count (a : Finset (Fin D)) (b : Finset (Fin K)) :
    (trapped a b).card = b.card^(8*a.card)*K^(8*D-8*a.card) := by
  rw [trapped,Fintype.card_piFinset]
  simp only [apply_ite Finset.card,card_univ,Fintype.card_fin]
  rw [prod_ite,filter_mem_eq_inter,univ_inter,prod_const,prod_const]
  have h : #{p | p ∉ edges a} = Fintype.card (Fin D × Fin 8) - (edges a).card :=
    by rw [← card_compl]; congr 1; ext; simp
  rw [h,Fintype.card_prod,edges,card_product,card_univ,Fintype.card_fin,Fintype.card_fin,
    Nat.mul_comm D,Nat.mul_comm a.card]

open scoped Classical

def badGraphs (D K s : ℕ) := univ.filter fun g : Graph D K => ¬ Expands g s
def unionCost (D K s : ℕ) := ∑ l ∈ Icc 1 s,
  D.choose l * (K.choose (4*l) * ((4*l)^(8*l)*K^(8*D-8*l)))

/-- Count bad assignments of all labelled edges, allowing repetitions. -/
theorem peeling_union (h : 4*s ≤ K) : (badGraphs D K s).card ≤ unionCost D K s := by
  let A (l) := powersetCard l (univ : Finset (Fin D))
  let B (l) := powersetCard (4*l) (univ : Finset (Fin K))
  have he : badGraphs D K s ⊆ (Icc 1 s).biUnion fun l =>
      (A l).biUnion fun a => (B l).biUnion fun b => trapped a b := by
    intro g hg
    have hn := (mem_filter.mp hg).2
    unfold Expands at hn
    push Not at hn
    obtain ⟨a,ha,hl,hc⟩ := hn
    obtain ⟨b,hb,hm⟩ := exists_superset_card_eq hc (by rw [Fintype.card_fin]; omega)
    refine mem_biUnion.mpr ⟨a.card,mem_Icc.mpr ⟨card_pos.mpr ha,hl⟩,mem_biUnion.mpr
      ⟨a,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,mem_biUnion.mpr
      ⟨b,mem_powersetCard.mpr ⟨subset_univ _,hm⟩,Fintype.mem_piFinset.mpr ?_⟩⟩⟩
    intro p
    split
    next hp => exact hb (mem_image_of_mem g hp)
    exact mem_univ _
  apply ((card_le_card he).trans card_biUnion_le).trans
  apply sum_le_sum
  intro l _
  have ca : (A l).card = D.choose l := by simp [A]
  have cb : (B l).card = K.choose (4*l) := by simp [B]
  rw [← ca,← cb,← smul_eq_mul,← sum_const]
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro a ha
  rw [← smul_eq_mul,← sum_const]
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro b hb
  rw [trapped_count,(mem_powersetCard.mp ha).2,(mem_powersetCard.mp hb).2]

theorem expander_exists (h : 4*s ≤ K) (hc : unionCost D K s < K^(8*D)) :
    ∃ g : Graph D K, Expands g s := by
  by_contra! hn
  have hb : badGraphs D K s = univ := eq_univ_of_forall fun g =>
    mem_filter.mpr ⟨mem_univ _,hn g⟩
  have he := (peeling_union (D := D) h).trans_lt hc
  rw [hb,card_univ] at he
  simp [Graph,Nat.mul_comm D] at he

def degree (g : Graph D K) (a : Finset (Fin D)) (b : Fin K) :=
  ((edges a).filter fun p => g p = b).card

theorem unique_neighbor {g : Graph D K} {a : Finset (Fin D)}
    (h : 4*a.card < (neighbors g a).card) :
    ∃ p ∈ edges a, degree g a (g p) = 1 := by
  have he : (edges a).card = ∑ b ∈ neighbors g a, degree g a b :=
    card_eq_sum_card_fiberwise (f := g) (fun _ hp => mem_image_of_mem _ hp)
  by_contra! hn
  have hh : ∑ _ ∈ neighbors g a, 2 ≤ ∑ b ∈ neighbors g a, degree g a b := by
    apply sum_le_sum
    intro b hb
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hb
    have hl := hn p hp
    have hh : 0 < degree g a (g p) := card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,rfl⟩⟩
    omega
  rw [← he,sum_const,smul_eq_mul,edges,card_product,card_univ,Fintype.card_fin] at hh
  omega

def peel (g : Graph D K) (a : Finset (Fin D)) :=
  a.filter fun i => ∀ j, degree g a (g (i,j)) ≠ 1

theorem parallel_peeling {g : Graph D K} (h : Expands g s) (a : Finset (Fin D))
    (ha : a.card ≤ s) (n : ℕ) (hn : a.card ≤ n) : (peel g)^[n] a = ∅ := by
  induction n generalizing a with
  | zero => exact card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    have hl : peel g a ⊆ a := filter_subset ..
    apply ih _ ((card_le_card hl).trans ha)
    by_cases he : a.Nonempty
    · obtain ⟨⟨i,j⟩,hp,hp'⟩ := unique_neighbor (h _ he ha)
      have hh : peel g a ⊂ a := (ssubset_iff_of_subset hl).mpr
        ⟨i,(mem_product.mp hp).1,fun hi => (mem_filter.mp hi).2 j hp'⟩
      exact Nat.le_of_lt_succ ((card_lt_card hh).trans_le hn)
    exact (card_le_card hl).trans (by simp [not_nonempty_iff_eq_empty.mp he])

def rankAt (a : Finset ℕ) (i : ℕ) := (a.filter (· < i)).card

theorem consecutive (a : Finset ℕ) {i j : ℕ} (hi : i ∈ a) (h : i < j) :
    rankAt a i < rankAt a j ∧ rankAt a j ≤ rankAt a i + (j-i) := by
  have hs : a.filter (· < i) ⊆ a.filter (· < j) :=
    fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,lt_trans (mem_filter.mp hx).2 h⟩
  have hu : a.filter (· < j) ⊆ a.filter (· < i) ∪ Ico i j := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
    exact mem_union.mpr ((lt_or_ge x i).imp (fun e => mem_filter.mpr ⟨h₁,e⟩)
      fun e => mem_Ico.mpr ⟨e,h₂⟩)
  refine ⟨card_lt_card ((ssubset_iff_of_subset hs).mpr
    ⟨i,mem_filter.mpr ⟨hi,h⟩,by simp⟩),?_⟩
  simpa only [rankAt,Nat.card_Ico] using (card_le_card hu).trans (card_union_le ..)

theorem aligned_distinct (a : Finset ℕ) {i j lo w : ℕ} (hi : i ∈ a)
    (h : i < j) (hl : lo ≤ i) (hu : j < lo+w) :
    rankAt a i % w ≠ rankAt a j % w := by
  obtain ⟨he,hb⟩ := consecutive a hi h
  intro hn
  have hm : 0 ≡ rankAt a j - rankAt a i [MOD w] :=
    Nat.ModEq.add_left_cancel' (rankAt a i) (by rw [add_zero,Nat.add_sub_of_le he.le]; exact hn)
  have := hm.eq_of_lt_of_lt (by omega) (by omega)
  omega

theorem switch_safe (a : Finset ℕ) {i j lo stage : ℕ} (hi : i ∈ a)
    (h : i < j) (hl : lo ≤ i) (hu : j < lo+2^(stage+1))
    (same : rankAt a i % 2^stage = rankAt a j % 2^stage) :
    rankAt a i / 2^stage % 2 ≠ rankAt a j / 2^stage % 2 := by
  intro hh
  apply aligned_distinct a hi h hl hu
  rw [pow_succ,Nat.mod_mul,Nat.mod_mul (x := rankAt a j),same,hh]

end RhoFloor.Track91
