module

public import RhoFloor.Frontier.Track85Deletion
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section
noncomputable section
namespace RhoFloor.Track85.Deletion
open Finset Equiv

variable {n : ℕ}

abbrev Order (n : ℕ) := Equiv.Perm (Fin n)

def prefixSet (N : Neighbors n) (p : Order n) :=
  (univ : Finset (Pair n)).filter fun a => ∀ b ∈ N a.2, p a.1 < p b

theorem order_bound (N : Neighbors n) (p : Order n) : (prefixSet N p).card ≤ mais N := by
  classical
  apply le_sup (f := Finset.card)
  exact mem_filter.mpr ⟨mem_univ _,⟨fun a => (p a.1).val,
    fun _ h _ _ hb => (mem_filter.mp h).2 _ hb⟩⟩

def first (s : Finset (Fin n)) (i : Fin n) (p : Order n) : ℚ :=
  if ∀ b ∈ s, p i ≤ p b then 1 else 0

private theorem first_symm (s : Finset (Fin n)) {i j : Fin n} (hi : i ∈ s) (hj : j ∈ s) :
    ∑ p, first s i p = ∑ p, first s j p := by
  have mem (b : Fin n) (hb : b ∈ s) : swap i j b ∈ s := by
    by_cases h : b = i
    · simpa [h] using hj
    by_cases g : b = j
    · simpa [g] using hi
    rwa [swap_apply_of_ne_of_ne h g]
  apply Fintype.sum_equiv (Equiv.mulRight (swap i j))
  intro p
  change first s i p = first s j (p * swap i j)
  simp only [first,Perm.mul_apply,swap_apply_right]
  have iff : (∀ b ∈ s, p i ≤ p b) ↔ ∀ b ∈ s, p i ≤ p (swap i j b) :=
    ⟨fun h b hb => h _ (mem b hb),fun h b hb => by simpa using h _ (mem b hb)⟩
  simp only [iff]

private theorem first_count (s : Finset (Fin n)) {i : Fin n} (hi : i ∈ s) :
    ∑ p, first s i p = (Fintype.card (Order n) : ℚ) / s.card := by
  have step (p : Order n) : ∑ j ∈ s, first s j p = 1 := by
    obtain ⟨b,hb,minb⟩ := exists_min_image s p ⟨i,hi⟩
    rw [sum_eq_single_of_mem b hb]
    · exact ite_eq_left minb
    intro a ha hab
    exact ite_eq_right (fun h => hab (p.injective (le_antisymm (h _ hb) (minb a ha))))
  have hp : (0 : ℚ) < s.card := by exact_mod_cast card_pos.mpr (show s.Nonempty from ⟨i,hi⟩)
  rw [eq_div_iff hp.ne',mul_comm,← nsmul_eq_mul,← sum_const]
  calc
    _ = ∑ j ∈ s, ∑ p, first s j p := sum_congr rfl fun j hj => first_symm s hi hj
    _ = _ := by rw [sum_comm]; simp [step]

private theorem column (s : Finset (Fin n)) :
    (∑ i : Fin n, ∑ p : Order n, if ∀ b ∈ s, p i < p b then (1:ℚ) else 0) =
      Fintype.card (Order n) * (((n:ℚ) - s.card) / (s.card + 1 : ℚ)) := by
  have eq (i : Fin n) :
      (∑ p : Order n, if ∀ b ∈ s, p i < p b then (1:ℚ) else 0) =
      if i ∈ sᶜ then (Fintype.card (Order n) : ℚ) / (s.card + 1 : ℚ) else 0 := by
    by_cases hi : i ∈ s
    · rw [ite_eq_right (by simpa using hi : i ∉ sᶜ)]
      exact sum_eq_zero fun p _ => ite_eq_right fun h => lt_irrefl _ (h i hi)
    rw [ite_eq_left (mem_compl.mpr hi),← Nat.cast_add_one,← card_insert_of_notMem hi,← first_count _ (mem_insert_self i s)]
    apply sum_congr rfl
    intro p _
    have iff : (∀ b ∈ s, p i < p b) ↔ ∀ b ∈ insert i s, p i ≤ p b := by
      simp only [forall_mem_insert,le_refl,true_and]
      exact ⟨fun h b hb => (h b hb).le,fun h b hb =>
        lt_of_le_of_ne (h b hb) fun e => hi (p.injective e ▸ hb)⟩
    simp only [first,iff]
  simp_rw [eq]
  rw [← sum_filter,sum_const,nsmul_eq_mul,filter_mem_eq_inter,univ_inter,card_compl,Fintype.card_fin]
  rw [Nat.cast_sub (by simpa using s.card_le_univ)]
  ring

theorem expected (N : Neighbors n) :
    (∑ j, ((n:ℚ) - (N j).card) / ((N j).card + 1 : ℚ)) ≤ mais N := by
  have eq : (∑ p : Order n, ((prefixSet N p).card : ℚ)) =
      Fintype.card (Order n) * (∑ j, ((n:ℚ) - (N j).card) / ((N j).card + 1 : ℚ)) := by
    simp only [prefixSet,← sum_boole,Fintype.sum_prod_type]
    rw [sum_comm]
    conv_lhs => arg 2; ext; rw [sum_comm]
    rw [sum_comm,mul_sum]
    exact sum_congr rfl fun j _ => column (N j)
  have le : (∑ p : Order n, ((prefixSet N p).card : ℚ)) ≤ ∑ _p : Order n, (mais N : ℚ) :=
    sum_le_sum fun p _ => by exact_mod_cast order_bound N p
  rw [eq,sum_const,card_univ,nsmul_eq_mul] at le
  exact le_of_mul_le_mul_left le (by positivity : (0:ℚ) < Fintype.card (Order n))

theorem row_order (N : Neighbors n) :
    mais N = univ.sup (fun p => (prefixSet N p).card) := by
  classical
  unfold mais
  refine le_antisymm (Finset.sup_le fun U hu => ?_) (Finset.sup_le fun p _ => order_bound N p)
  obtain ⟨t,ht⟩ := (mem_filter.mp hu).2
  let key (i : Fin n) := (U.filter fun a => a.1 = i).inf (fun a => (t a : WithTop ℕ))
  let p := (Tuple.sort key).symm
  apply le_trans _ (le_sup (f := fun q => (prefixSet N q).card) (mem_univ p))
  apply card_le_card
  intro a ha
  refine mem_filter.mpr ⟨mem_univ _,fun b hb => ?_⟩
  have h : key a.1 < key b := by
    refine lt_of_le_of_lt (inf_le (f := fun d => (t d : WithTop ℕ))
      (mem_filter.mpr ⟨ha,rfl⟩)) ?_
    apply (Finset.lt_inf_iff (WithTop.coe_lt_top _)).mpr
    intro d hd
    obtain ⟨hd,eq⟩ := mem_filter.mp hd
    exact WithTop.coe_lt_coe.mpr (ht _ ha _ hd (eq.symm ▸ hb))
  by_contra! he
  have ho := Tuple.monotone_sort key he
  exact h.not_ge (by simpa [p] using ho)

end RhoFloor.Track85.Deletion
