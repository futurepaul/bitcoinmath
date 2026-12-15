module

public import RhoFloor.Frontier.Track88Scores

@[expose] public section
noncomputable section
namespace RhoFloor.Track88
open RhoFloor.Track74 Finset

variable {I : Type} [DecidableEq I]

/-- Closed neighborhoods include the vertex itself. -/
theorem greedy_support (N : I → Finset I) (self : ∀ i, i ∈ N i)
    (sym : ∀ i j, i ∈ N j → j ∈ N i) (s : Finset I) :
    ∃ T ⊆ s, (∀ i ∈ T, ∀ j ∈ T, j ∈ N i → j = i) ∧
      ∑ i ∈ s, 1/((N i).card : ℝ) ≤ T.card := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · subst s; exact ⟨∅,by simp⟩
    obtain ⟨v,hv,minimal⟩ := exists_min_image s (fun i => (N i).card) h
    let D := s ∩ N v
    have hvd : v ∈ D := mem_inter.mpr ⟨hv,self v⟩
    have sub : D ⊆ s := inter_subset_left
    obtain ⟨T,hT,free,size⟩ := ih _ (sdiff_ssubset sub ⟨v,hvd⟩)
    have outside (i) (hi : i ∈ T) : i ∉ N v := by
      obtain ⟨a,b⟩ := mem_sdiff.mp (hT hi)
      exact fun c => b (mem_inter.mpr ⟨a,c⟩)
    refine ⟨insert v T,insert_subset hv (hT.trans sdiff_subset),?_,?_⟩
    · intro i hi j hj hji
      rcases mem_insert.mp hi with rfl|h1 <;> rcases mem_insert.mp hj with rfl|h2
      · rfl
      · exact (outside _ h2 hji).elim
      · exact (outside _ h1 (sym _ _ hji)).elim
      · exact free i h1 j h2 hji
    · have pos : (0:ℝ) < (N v).card := by exact_mod_cast card_pos.mpr ⟨v,self v⟩
      have loss : ∑ i ∈ D, 1/((N i).card : ℝ) ≤ 1 := by
        calc
          _ ≤ ∑ _i ∈ D, 1/((N v).card : ℝ) := by
            apply sum_le_sum
            intro i hi
            exact one_div_le_one_div_of_le pos (by exact_mod_cast minimal i (sub hi))
          _ ≤ _ := by
            rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_iff₀ pos,one_mul]
            exact_mod_cast card_le_card (show D ⊆ N v from inter_subset_right)
      rw [card_insert_of_notMem (fun h => outside _ h (self v)),Nat.cast_add,Nat.cast_one,
        ← sum_sdiff sub]
      exact add_le_add size loss

theorem independent_ratio (N : I → Finset I) (self : ∀ i, i ∈ N i)
    (sym : ∀ i j, i ∈ N j → j ∈ N i) (s : Finset I) (hs : s.Nonempty)
    (C a : ℝ) (bound : ∑ i ∈ s, ((N i).card : ℝ) ≤ s.card*(1+C*a*(a-1))) :
    ∃ T ⊆ s, (∀ i ∈ T, ∀ j ∈ T, j ∈ N i → j = i) ∧
      s.card/(1+C*a*(a-1)) ≤ (T.card : ℝ) := by
  obtain ⟨T,sub,free,h⟩ := greedy_support N self sym s
  have pos (i : I) (_ : i ∈ s) : (0:ℝ) < (N i).card := by exact_mod_cast card_pos.mpr ⟨i,self i⟩
  have cs := sq_sum_div_le_sum_sq_div s (fun _ => (1:ℝ)) pos
  simp only [sum_const,nsmul_eq_mul,mul_one,one_pow] at cs
  have hn : (s.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (card_pos.mpr hs)).ne'
  refine ⟨T,sub,free,le_trans ?_ (cs.trans h)⟩
  rw [← mul_div_mul_left _ _ hn,← sq]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (sum_pos pos hs) bound

theorem negative_weight (b : ℤ) (w : ℤ) : -w*b = w*(1-b)-w := by ring

theorem radix_step (a b w : ℕ) (ha : a < w) :
    (a+w*b)%w = a ∧ (a+w*b)/w = b := by
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt ha,zero_add]
  exact ⟨rfl,rfl⟩

theorem split_exponent (n k b : ℕ) (hk : k ≤ n) :
    n-k+2*b+(k+1)/2 = n-k/2+2*b := by omega

end RhoFloor.Track88
