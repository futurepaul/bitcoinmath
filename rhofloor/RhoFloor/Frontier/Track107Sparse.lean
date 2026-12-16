module
public import RhoFloor.Frontier.Track104Transfer

@[expose] public section
noncomputable section
namespace RhoFloor.Track107
open Finset Module Track104
open scoped Classical

def masks (L h : ℕ) := ∑ j ∈ Icc 1 h, (j-1)*L.choose j

def sparseBill (d M t L h : ℕ) :=
  2*(M/L+L)+d+masks L h+2*(M/L+t/h)

theorem mask_library (L h : ℕ) :
    ∑ j ∈ Icc 1 h, ∑ _ ∈ (univ : Finset (Fin L)).powersetCard j, (j-1) = masks L h := by
  simp [masks,mul_comm]

theorem split_groups {L : ℕ} (h : ℕ) (pos : 0 < h) (S : Finset (Fin L)) :
    ∃ groups : List (Finset (Fin L)), groups.length ≤ 1+#S/h ∧
      (∀ g ∈ groups, 1 ≤ #g ∧ #g ≤ h) ∧
      ∀ f : Fin L → Bit, (groups.map fun g => ∑ j ∈ g, f j).sum = ∑ j ∈ S, f j := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases empty : #S = 0
    · rw [card_eq_zero.mp empty]; exact ⟨[],by simp⟩
    by_cases small : #S ≤ h
    · exact ⟨[S],by simp,by simp [small,card_pos.mp (Nat.pos_of_ne_zero empty)],by simp⟩
    obtain ⟨A,sub,size⟩ := exists_subset_card_eq (s := S) (n := h) (by omega)
    have card : #(S \ A) = #S-h := by rw [card_sdiff_of_subset sub,size]
    obtain ⟨gs,le,ok,eq⟩ := ih (S \ A) (ssubset_iff_of_subset sdiff_subset |>.mpr (by
      obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #A by omega)
      exact ⟨i,sub hi,by simp [hi]⟩))
    refine ⟨A::gs,?_,?_,?_⟩
    · rw [card] at le
      have div := Nat.add_div_right (#S-h) pos
      rw [Nat.sub_add_cancel (by omega)] at div
      simp only [List.length_cons]; omega
    · simp only [List.mem_cons]; rintro g (rfl|hg)
      · omega
      exact ok g hg
    intro f
    simp only [List.map_cons,List.sum_cons,eq]
    rw [add_comm,sum_sdiff sub]

theorem floors (t : ℕ) {I : Type} [Fintype I] (sizes : I → ℕ)
    (h : ℕ) (pos : 0 < h) (total : ∑ i, sizes i ≤ t) :
    ∑ i, sizes i / h ≤ t/h := by
  rw [Nat.le_div_iff_mul_le pos,sum_mul]
  exact (sum_le_sum (fun i _ => Nat.div_mul_le_self (sizes i) h)).trans total

theorem ceil_groups {I : Type} [Fintype I] (sizes : I → ℕ) (h : ℕ) (pos : 0 < h) :
    ∑ i, (sizes i + h - 1) / h ≤ Fintype.card I + (∑ i, sizes i)/h := by
  have e (i : I) : (sizes i+h-1)/h ≤ 1+sizes i/h := by
    rw [add_comm 1,← Nat.add_div_right _ pos]
    exact Nat.div_le_div_right (by omega)
  exact (sum_le_sum (fun i _ => e i)).trans (by
    rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one]
    exact Nat.add_le_add_left (floors _ sizes _ pos le_rfl) _)

-- Both minterms and squarefree monomials use the same binary tensor identity.
theorem sparse_synthesis {L h t d M : ℕ} (pos : 0 < h)
    (S : Fin (M/L) → Finset (Fin L)) (light : ∑ i, #(S i) ≤ t) :
    ∃ G : Fin (M/L) → List (Finset (Fin L)),
      (∀ i g, g ∈ G i → 1 ≤ #g ∧ #g ≤ h) ∧
      (∀ (row : Fin (M/L) → Bit) (col : Fin L → Bit),
        ∑ i, row i * ((G i).map fun g => ∑ j ∈ g, col j).sum =
        ∑ i, ∑ j ∈ S i, row i * col j) ∧
      2*(M/L+L)+d+masks L h+2*(∑ i, (G i).length) ≤ sparseBill d M t L h := by
  choose G len ok eq using fun i => split_groups h pos (S i)
  refine ⟨G,ok,fun row col => sum_congr rfl (fun i _ => ?_),?_⟩
  · rw [eq,mul_sum]
  have lim := sum_le_sum (s := univ) (fun i _ => len i)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at lim
  have b := floors t (fun i => #(S i)) h pos light
  unfold sparseBill
  omega

theorem pivot_support {I : Type} [Fintype I] {r : ℕ} (A : (I → Bit) →ₗ[Bit] Bits r)
    (onto : Function.Surjective A) (b : Bits r) :
    ∃ x, A x = b ∧ #{i | x i ≠ 0} ≤ r := by
  let v (i : I) := A (Pi.single i 1)
  obtain ⟨J,a,inj,span,li⟩ := exists_linearIndependent' Bit v
  let _ : Fintype J := Fintype.ofInjective a inj
  have mem : b ∈ Submodule.span Bit (Set.range (v ∘ a)) := by
    rw [span,Submodule.mem_span_range_iff_exists_fun]
    obtain ⟨x,rfl⟩ := onto b
    refine ⟨x,?_⟩
    simp only [v,← map_smul,← map_sum]
    congr 1
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun Bit).mp mem
  refine ⟨∑ j, c j • Pi.single (a j) (1:Bit),by simpa only [map_sum,map_smul,v,Function.comp_apply] using hc,?_⟩
  have dim : Fintype.card J ≤ r := by simpa [Bits,finrank_pi] using li.fintype_card_le_finrank
  apply le_trans _ ((card_image_le (f := a)).trans ((card_univ (α := J)).le.trans dim))
  apply card_le_card
  intro i hi
  by_contra h
  have ne (j : J) : i ≠ a j := fun e => h (e ▸ mem_image_of_mem a (mem_univ j))
  exact (mem_filter.mp hi).2 (by simp [Finset.sum_apply,ne])

theorem rank_test {M r k s : ℕ} (A : Bits M →ₗ[Bit] Bits r) (onto : Function.Surjective A)
    (cost : Bits M → ℕ) (price : ∀ x, #{i | x i ≠ 0} ≤ M/k → cost x ≤ s)
    (rank : r ≤ M/k) (b : Bits r) : ∃ x, cost x ≤ s ∧ A x = b := by
  obtain ⟨x,hx,h⟩ := pivot_support A onto b
  exact ⟨x,price x (h.trans rank),hx⟩

theorem missing_syndrome {b M : ℕ} (U : Bits b → Bits M) (A : Bits M →ₗ[Bit] Bits (b+1)) :
    ∃ y, ¬∃ x, A (U x) = y := by
  by_contra! h
  have t := Fintype.card_le_of_surjective (fun x => A (U x)) h
  rw [bits_card,bits_card] at t
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self b)).not_ge t

theorem block_price {P Q d L h t : ℕ} (w : Fin P → ℕ) (pos : 0 < h)
    (total : ∑ i, w i ≤ t) :
    (∑ i, sparseBill d Q (w i) L h) + 3*(P-1) ≤
      P*sparseBill d Q 0 L h + 2*(t/h)+3*(P-1) := by
  have e (i) : sparseBill d Q (w i) L h = sparseBill d Q 0 L h + 2*(w i/h) := by
    simp [sparseBill]; ring
  simp only [e,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← mul_sum]
  have := floors t w h pos total
  omega

end RhoFloor.Track107
