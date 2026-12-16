module
public import RhoFloor.Frontier.Track115

@[expose] public section
namespace RhoFloor.Track119
open Finset Module Track105 Track114 Track115
open scoped Classical
noncomputable section

variable {I J : Type}

theorem top_entries (s : Finset J) (c : J → ℕ) (n : ℕ) (h : n ≤ s.card) :
    ∃ t ⊆ s, t.card = n ∧ ∀ j ∈ t, ∀ k ∈ s, k ∉ t → c k ≤ c j := by
  induction n generalizing s with
  | zero => exact ⟨∅,by simp⟩
  | succ n ih =>
    obtain ⟨j,hj,hi⟩ := exists_max_image s c (card_pos.mp (by omega))
    obtain ⟨t,p,e,r⟩ := ih (s.erase j) (by rw [card_erase_of_mem hj]; omega)
    have ne : j ∉ t := fun h => notMem_erase j s (p h)
    refine ⟨insert j t,insert_subset hj (p.trans (erase_subset ..)),by simp [ne,e],?_⟩
    intro l hl k hk nk
    rcases mem_insert.mp hl with rfl|hl
    · exact hi k hk
    exact r _ hl k (mem_erase.mpr ⟨fun u => nk (mem_insert.mpr (.inl u)),hk⟩)
      (fun h => nk (mem_insert_of_mem h))

variable [Fintype J]

def passesCut (rows : Finset I) (r : I → ℕ) (c : J → ℕ) :=
  ∀ s ⊆ rows, ∑ i ∈ s, r i ≤ ∑ j, min s.card (c j)

def mark (t : Finset J) (j : J) : ℕ := if j ∈ t then 1 else 0

theorem mark_size (t : Finset J) : ∑ j, mark t j = t.card := by
  simp [mark]

theorem greedy_step (rows : Finset I) (i : I) (outside : i ∉ rows) (r : I → ℕ) (c : J → ℕ)
    (cut : passesCut (insert i rows) r c) :
    ∃ t : Finset J, t.card = r i ∧ (∀ j, mark t j ≤ c j) ∧
      passesCut rows r (fun j => c j-mark t j) := by
  let support := univ.filter (fun j => 0 < c j)
  have room : r i ≤ support.card := by
    have h := cut {i} (by simp)
    rw [sum_singleton,card_singleton] at h
    rw [← mark_size]
    exact h.trans (sum_le_sum fun j _ => by simp [mark,support]; split <;> omega)
  obtain ⟨t,sub,eq,top⟩ := top_entries support c _ room
  have pos (j) : mark t j ≤ c j := by
    unfold mark
    split
    · rename_i h
      exact (mem_filter.mp (sub h)).2
    omega
  refine ⟨t,eq,pos,?_⟩
  intro s hs
  by_cases high : ∀ j ∈ t, s.card < c j
  · apply (cut s (hs.trans (subset_insert ..))).trans
    exact sum_le_sum fun j _ => by
      by_cases h : j ∈ t
      · have := high _ h
        simp [mark,h]
        omega
      simp [mark,h]
  push Not at high
  obtain ⟨j,hj,low⟩ := high
  have h := cut (insert i s) (insert_subset_insert i hs)
  have ne : i ∉ s := fun hx => outside (hs hx)
  rw [sum_insert ne,card_insert_of_notMem ne,← eq,← mark_size] at h
  apply Nat.le_of_add_le_add_left (h.trans _)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro k _
  have := pos k
  by_cases hk : k ∈ t
  · simp [mark,hk] at this ⊢
    omega
  have small : c k ≤ s.card := by
    by_cases h : 0 < c k
    · exact (top _ hj _ (mem_filter.mpr ⟨mem_univ _,h⟩) hk).trans low
    omega
  simp [mark,hk]
  omega

theorem integral_fill (rows : Finset I) (r : I → ℕ) (c : J → ℕ)
    (cut : passesCut rows r c) :
    ∃ x : I → J → ℕ, (∀ i j, x i j ≤ 1) ∧
      (∀ i ∈ rows, ∑ j, x i j = r i) ∧ ∀ j, ∑ i ∈ rows, x i j ≤ c j := by
  induction rows using Finset.induction_on generalizing c with
  | empty => exact ⟨fun _ _ => 0,by simp⟩
  | @insert i rows hi ih =>
    obtain ⟨t,eq,fit,pass⟩ := greedy_step rows i hi r c cut
    obtain ⟨x,unit,a,b⟩ := ih _ pass
    refine ⟨fun k j => if k = i then mark t j else x k j,?_,?_,?_⟩
    · intro k j
      dsimp only
      split
      · unfold mark; split <;> omega
      exact unit ..
    · intro k hk
      by_cases h : k = i
      · simp [h,mark_size,eq]
      simpa [h] using a k ((mem_insert.mp hk).resolve_left h)
    intro j
    simp only [sum_insert hi, ↓reduceIte]
    have e : ∑ k ∈ rows, (if k = i then mark t j else x k j) = ∑ k ∈ rows, x k j :=
      sum_congr rfl fun k hk => by rw [ite_eq_right (show k ≠ i by rintro rfl; contradiction)]
    rw [e]
    have := b j
    have := fit j
    omega

variable [Fintype I]

theorem realizability (r : I → ℕ) (c : J → ℕ) (tot : ∑ i, r i = ∑ j, c j) :
    passesCut univ r c ↔ ∃ x : I → J → ℕ, (∀ i j, x i j ≤ 1) ∧
      (∀ i, ∑ j, x i j = r i) ∧ ∀ j, ∑ i, x i j = c j := by
  constructor
  · intro cut
    obtain ⟨x,unit,a,b⟩ := integral_fill _ _ _ cut
    simp only [mem_univ,forall_true_left] at a
    refine ⟨x,unit,a,fun j => (b j).eq_or_lt.resolve_right fun lt => ?_⟩
    have strict := sum_lt_sum (s := univ) (fun k _ => b k) ⟨j,mem_univ _,lt⟩
    rw [sum_comm] at strict
    simp only [a,tot,lt_self_iff_false] at strict
  rintro ⟨x,unit,a,b⟩ s _
  simp_rw [← a]
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  refine le_min (by simpa using sum_le_sum (s := s) (fun i _ => unit i j)) ?_
  rw [← b]
  exact sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

theorem sorted_cuts (r : I → ℕ) (c : J → ℕ) (largest : ℕ → Finset I)
    (prefixSum : ∀ s : Finset I, ∑ i ∈ s, r i ≤ ∑ i ∈ largest s.card, r i)
    (check : ∀ k ≤ Fintype.card I, ∑ i ∈ largest k, r i ≤ ∑ j, min k (c j)) :
    passesCut univ r c := fun s _ => (prefixSum s).trans (check _ (card_le_univ _))

end
end RhoFloor.Track119
