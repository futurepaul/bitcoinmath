module

public import RhoFloor.Frontier.Track93Eight
public import RhoFloor.Frontier.Track93Syndrome

@[expose] public section
noncomputable section
namespace RhoFloor.Track93
open Track67 Finset Submodule

variable {n d : ℕ}

theorem ball_unique {f g : Word (Cube n)} (hf : f ∈ Poly n d) (hg : g ∈ Poly n d)
    (agree : ∀ J : Finset (Fin n), J.card ≤ d → f (word J) = g (word J)) : f = g := by
  calc
    _ = low d f := (low_exact hf).symm
    _ = low d g := by
      apply sum_congr rfl
      intro J hj
      exact congrArg (· • mon (coords id) J) (sum_congr rfl fun s hs =>
        agree s ((card_le_card (mem_powerset.mp hs)).trans (mem_filter.mp hj).2))
    _ = _ := low_exact hg

private theorem triple_value (h : Word (Cube 8)) (deg : h ∈ Poly 8 3) (a b : B)
    (base : ∀ J : Finset (Fin 8), 0 ∉ J → J.card ≤ 3 → h (word J) = a)
    (up : ∀ J : Finset (Fin 8), 0 ∉ J → J.card ≤ 2 →
      h (word (insert 0 J)) = if J.card = 2 then b else a)
    (T : Finset (Fin 8)) (ht : 0 ∉ T) (size : T.card = 3) : h (word (insert 0 T)) = b := by
  have e := high_coeff_zero deg (J := insert 0 T) (by rw [card_insert_of_notMem ht,size]; decide)
  rw [coeff,sum_powerset_insert ht] at e
  let f : ℕ → B := fun i => if i = 3 then h (word (insert 0 T)) else if i = 2 then b else a
  have eq : (∑ J ∈ T.powerset, h (word J)) + (∑ J ∈ T.powerset, h (word (insert 0 J))) =
      (∑ _J ∈ T.powerset, a) + ∑ J ∈ T.powerset, f J.card := by
    congr 1
    · apply sum_congr rfl
      intro J hj
      have s := mem_powerset.mp hj
      exact base J (fun he => ht (s he)) ((card_le_card s).trans size.le)
    apply sum_congr rfl
    intro J hj
    have s := mem_powerset.mp hj
    have := card_le_card s
    by_cases l : J.card = 3
    · have j := eq_of_subset_of_card_le s (by omega)
      simp [f,j,size]
    simpa [f,l] using up J (fun he => ht (s he)) (by omega)
  rw [eq,sum_const,card_powerset,sum_powerset] at e
  simp_rw [sum_powersetCard _ _ f,size] at e
  unfold f at e
  exact (show ∀ a b c : B, 2^3 • a + (∑ i ∈ range (3+1), (3:ℕ).choose i •
    (if i = 3 then c else if i = 2 then b else a)) = 0 → c = b by decide +kernel) a b _ e

theorem cheap_on_parts {h : Word (Cube 8)} (cheap : Cheap (Masks 8) 2 h) (a b : B)
    (value : ∀ x ∈ punctured, h x = if topSplit x = 1 then b else a) :
    ∀ x y, h x = h y := by
  have rule (J : Finset (Fin 8)) (lo : 1 ≤ J.card) (hi : J.card ≤ 3) :
      h (word J) = if J.card = 3 ∧ 0 ∈ J then b else a := by
    rw [value _ (by simp [punctured,support_word,card_pos.mp lo,hi])]
    by_cases h : J.card = 3 <;> simp [topSplit,support_word,word,h]
  have h0 : h 0 = a := by
    obtain ⟨T,hT,s,e⟩ := flat_pair_or_triple cheap 0
    rw [zero_add,rule _ (by omega) (by omega)] at e
    simpa [hT] using e.symm
  have base (J : Finset (Fin 8)) (hj : 0 ∉ J) (le : J.card ≤ 3) : h (word J) = a := by
    by_cases he : J = ∅
    · rw [he,show word (∅ : Finset (Fin 8)) = 0 by ext; simp [word],h0]
    simpa [hj] using rule J (card_pos.mpr (nonempty_iff_ne_empty.mpr he)) le
  have up (J : Finset (Fin 8)) (hj : 0 ∉ J) (le : J.card ≤ 2) :
      h (word (insert 0 J)) = if J.card = 2 then b else a := by
    have size := card_insert_of_notMem hj
    simpa [size] using rule (insert 0 J) (by omega) (by omega)
  have ba : b = a := by
    obtain ⟨T,ht,s,e⟩ := flat_pair_or_triple cheap (word {0})
    rw [← word_insert ht,rule {0} (by simp) (by simp)] at e
    rcases s with s|s
    · rw [up _ ht s.le] at e; simpa [s] using e
    rw [triple_value h (cheap_degree cheap) a b base up _ ht s] at e
    simpa using e
  have c : (a • (1 : Word (Cube 8))) ∈ Poly 8 3 := by
    apply smul_mem
    simpa using pow_up (aff_one (coords (id : Cube 8 → Cube 8))) (Nat.zero_le 3)
  have e := ball_unique (cheap_degree cheap) c (by
    intro J hj
    by_cases he : J = ∅
    · simpa using base J (by simp [he]) hj
    simp [rule J (card_pos.mpr (nonempty_iff_ne_empty.mpr he)) hj,ba])
  simp [e]

theorem eight_detects : Detects (paired topSplit) 3 2 := by
  intro h cheap zero
  have edges (x) (hx : x ∈ punctured) : h x = h (paired topSplit x) := by
    have hz := zero (dual 3 x) (dual_degree _)
    rw [no_returns (H := ∅) (fun i hi _ => (parts_invariant topSplit).2 i hi) (dual_degree _)
      (cheap_degree cheap) (by decide) (by simp),sum_eq_single_of_mem x hx] at hz
    · rw [dual_value _ _ (mem_Icc.mp (mem_filter.mp hx).2).2,ite_eq_left rfl,one_mul] at hz
      exact add_right_cancel (hz.trans (twice _).symm)
    intro y hy ne
    rw [dual_value _ _ (mem_Icc.mp (mem_filter.mp hy).2).2,ite_eq_right ne.symm,zero_mul]
  have ne (c : B) : parts topSplit c ≠ [] := by
    intro e
    obtain ⟨a,b,_⟩ := eight_other
    rcases bit c with rfl|rfl <;> simp [e] at *
  choose y hy using fun c => List.exists_mem_of_ne_nil _ (ne c)
  apply cheap_on_parts cheap (h (y 0)) (h (y 1))
  intro x hx
  have mem := (parts_mem topSplit (topSplit x) x).mpr ⟨hx,rfl⟩
  have nd : (parts topSplit (topSplit x)).Nodup :=
    List.Nodup.map bits_bijective.injective ((List.nodup_finRange _).filter _)
  have e := cycle_const nd h (fun i hi => by
    rw [← parts_step _ _ _ hi]; exact edges i ((parts_mem _ _ _).mp hi).1) x mem _ (hy _)
  rw [e]
  rcases bit (topSplit x) with he|he <;> simp [he]

end RhoFloor.Track93
