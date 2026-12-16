module
public import RhoFloor.Frontier.Track110Isolation

@[expose] public section
namespace RhoFloor.Track110
open Finset Module Track105
open scoped Classical
noncomputable section

variable {n : ℕ} {J : Type}

theorem iso_bound (C : J → Finset (Fin n)) (p : J → Fin n → Bool)
    (V : Finset (Fin n)) (T : Finset J) (S : Finset (Fin n → Bool))
    (L : ℕ) (hl : 2 ≤ L) (sol : isolated C p V T S) :
    (S.card:ℝ) ≤ (2:ℝ)^(baseCost L*V.card)*(1+extraCost L)^T.card := by
  have cost : 0 ≤ extraCost L := by unfold extraCost; positivity
  induction T using Finset.strongInductionOn generalizing V S with
  | _ T ih =>
    by_cases h : ∀ c ∈ T, (C c ∩ V).card ≤ L
    · exact (narrow C p V T S L (by omega) sol h).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith)))
    push Not at h
    obtain ⟨c,hc,large⟩ := h
    let A := C c ∩ V
    let W := V \ A
    let U := T.erase c
    let R := S.filter fun x => ¬∃ i ∈ A, critical (C c) (p c) x i
    let P := fun i => S.filter fun x => critical (C c) (p c) x i
    have su : U ⊂ T := erase_ssubset hc
    have rest : isolated C p V U R := by
      refine ⟨fun x hx y hy => sol.1 _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1,
        fun x hx t ht => sol.2.1 _ (mem_filter.mp hx).1 _ (su.1 ht),?_⟩
      intro x hx i hi
      obtain ⟨t,ht,e⟩ := sol.2.2 x (mem_filter.mp hx).1 _ hi
      refine ⟨t,mem_erase.mpr ⟨?_,ht⟩,e⟩
      rintro rfl
      exact (mem_filter.mp hx).2 ⟨i,mem_inter.mpr ⟨e.1,hi⟩,e⟩
    have part (i) : isolated C p W U (P i) := by
      refine ⟨?_,fun x hx t ht => sol.2.1 _ (mem_filter.mp hx).1 _ (su.1 ht),?_⟩
      · intro x hx y hy j hj
        by_cases hv : j ∈ V
        · have ha : j ∈ A := of_not_not fun miss => hj (mem_sdiff.mpr ⟨hv,miss⟩)
          have e := (mem_filter.mp hx).2.2 j (mem_inter.mp ha).1
          have f := (mem_filter.mp hy).2.2 j (mem_inter.mp ha).1
          exact (show ∀ a b d : Bool, (a = d ↔ b = d) → a = b by decide) _ _ _ (e.trans f.symm)
        exact sol.1 _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1 j hv
      intro x hx j hj
      obtain ⟨hv,ha⟩ := mem_sdiff.mp hj
      obtain ⟨t,ht,e⟩ := sol.2.2 _ (mem_filter.mp hx).1 _ hv
      exact ⟨t,mem_erase.mpr ⟨fun eq => ha (mem_inter.mpr ⟨eq ▸ e.1,hv⟩),ht⟩,e⟩
    have sub : S ⊆ R ∪ A.biUnion P := by
      intro x hx
      by_cases b : ∃ i ∈ A, critical (C c) (p c) x i
      · obtain ⟨i,hi,e⟩ := b
        exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hx,e⟩⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨hx,b⟩)
    have h : (S.card:ℝ) ≤ R.card + ∑ i ∈ A, ((P i).card:ℝ) := by
      exact_mod_cast (card_le_card sub).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left card_biUnion_le _))
    apply h.trans
    apply (add_le_add (ih U su _ _ rest) (sum_le_sum fun i _ => ih U su W _ (part i))).trans
    rw [sum_const,nsmul_eq_mul,show T.card = U.card+1 from (card_erase_add_one hc).symm,pow_succ]
    have e : (V.card:ℝ) = W.card+(A.card:ℝ) := by
      exact_mod_cast (card_sdiff_add_card_eq_card (show A ⊆ V from inter_subset_right)).symm
    have charge := mul_le_mul_of_nonneg_right (long_discount L A.card hl large)
      (show (0:ℝ) ≤ 2^(baseCost L*W.card)*(1+extraCost L)^U.card by positivity)
    rw [e,mul_add,Real.rpow_add (by norm_num)]
    linarith

theorem width_independent (C : J → Finset (Fin n)) (p : J → Fin n → Bool)
    (T : Finset J) (S : Finset (Fin n → Bool)) (L : ℕ) (hl : 2 ≤ L)
    (sol : isolated C p univ T S) :
    (S.card:ℝ) ≤ (2:ℝ)^((1-1/(L:ℝ))*n)*(1+(1+L:ℝ)*2^((1:ℝ)-L))^T.card := by
  simpa [baseCost,extraCost] using iso_bound C p univ T S L hl sol

theorem density_certificate : (8207:ℕ)^336 < 2*8192^336 := by decide +kernel

theorem density_three (n : ℕ) (hn : 0 < n) :
    (2:ℝ)^((1-1/(14:ℝ))*n)*(1+extraCost 14)^(3*n) < 2^((15:ℝ)/16*n) := by
  have h : (1+extraCost 14)^336 < 2^(1:ℕ) := by
    rw [show 1+extraCost 14 = 8207/8192 by
      unfold extraCost
      norm_num [Real.rpow_neg],div_pow,pow_one,div_lt_iff₀ (by positivity)]
    simpa only [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] using
      (Nat.cast_lt (α := ℝ)).mpr density_certificate
  have e : 1+extraCost 14 < (2:ℝ)^((1:ℝ)/336) := by
    apply lt_of_pow_lt_pow_left₀ 336 (by positivity)
    rw [← Real.rpow_mul_natCast (by norm_num),Nat.cast_ofNat,div_mul_cancel₀ _ (by norm_num),
      Real.rpow_one]
    exact h.trans_eq (pow_one _)
  apply lt_of_lt_of_eq (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ e
    (by unfold extraCost; positivity) (by omega : 3*n ≠ 0)) (by positivity))
  rw [← Real.rpow_mul_natCast (by norm_num),← Real.rpow_add (by norm_num)]
  congr 1
  push_cast
  ring

theorem width64 (n : ℕ) (hn : 0 < n) (m : ℝ)
    (bound : m ≤ 2^((1-1/(14:ℝ))*n)*(1+extraCost 14)^(3*n)) :
    (2:ℝ)^((3:ℝ)*n/64)*m < 2^((63:ℝ)*n/64) := by
  apply lt_of_lt_of_eq (mul_lt_mul_of_pos_left (bound.trans_lt (density_three n hn)) (by positivity))
  rw [← Real.rpow_add (by norm_num)]
  congr 1
  ring

end
end RhoFloor.Track110
