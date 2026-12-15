module

public import RhoFloor.Frontier.Track79Greedy

@[expose] public section
namespace RhoFloor.Track79
noncomputable section
open Track58 Track70 Finset

open Compile

section
variable {I : Type} [DecidableEq I] [Fintype I]

def restrictedSum (f : BoolFn (Word I)) (H : Finset I) :=
  ∑ p, f p * ∏ i ∈ H, (1+p i)

theorem restrict_step (f : BoolFn (Word I)) (H : Finset I) {i : I} (hi : i ∉ H) :
    restrictedSum (diff (unitBit i) f) (insert i H) = restrictedSum f H := by
  unfold restrictedSum
  simp only [diff_apply,prod_insert hi,sub_mul,sum_sub_distrib]
  rw [← Equiv.sum_comp (Equiv.addRight (unitBit i)) (fun p : Word I =>
    f (p + unitBit i) * ((1 + p i) * ∏ j ∈ H, (1+p j))),← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  have h : ∏ j ∈ H, (1+(p + unitBit i) j) = ∏ j ∈ H, (1+p j) := by
    apply prod_congr rfl
    intro j hj
    have he : j ≠ i := fun e => hi (e ▸ hj)
    simp [unitBit,he]
  simp only [Equiv.coe_addRight,cancel₂,h]
  rw [Pi.add_apply,show unitBit i i = 1 by simp [unitBit],sub_eq_add_neg,ZMod.neg_eq_self_mod_two]
  linear_combination f p * (∏ j ∈ H, (1+p j)) * twice (1+p i)

theorem restricted_zero {d : ℕ} {f : BoolFn (Word I)} (hf : f ∈ RM _ d)
    (H : Finset I) (hh : d < Fintype.card I - H.card) : restrictedSum f H = 0 := by
  induction d generalizing f H
  all_goals
    obtain ⟨i,_,hi⟩ := not_subset.mp (show ¬(univ : Finset I) ⊆ H from fun h =>
      (show H.card < (univ : Finset I).card by rw [card_univ]; omega).not_ge (card_le_card h))
    rw [← restrict_step f H hi]
  · have he : ∀ p, f p = f 0 := fun p => hf 0 p
    simp [restrictedSum,he]
  · rename_i d ih _
    apply ih (rm_succ.mp hf _)
    rw [card_insert_of_notMem hi]
    omega

open Classical in
theorem degree_budget {P : Word I → Prop} {s : ℕ} (hb : Budget s (lamp P)) :
    anfDegree (univ.filter P) ≤ s+1 := by
  obtain ⟨C,hc,hf⟩ := hb
  apply Finset.sup_le
  intro H hh
  by_contra! h
  apply (mem_filter.mp hh).2
  have hz := restricted_zero (Track61.wire_degree _ C.legal hf) H
    (lt_of_le_of_lt (Nat.add_le_add_right (show C.gates.length ≤ s from hc) 1) h)
  simpa [coef,sum_filter,restrictedSum,lamp,ite_mul] using hz

end

namespace Grass
variable {J : Type} [LinearOrder J] [Fintype J] {s : ℕ}

theorem gr2_lower (hn : 3 ≤ Fintype.card J) (h : Budget s (lamp (Cone (J := J) (k := 2)))) :
    (Fintype.card J).choose 2 - Fintype.card J - 1 ≤ s := by
  have he : anfDegree (points J 2) ≤ s+1 := degree_budget (I := Edge J 2) (P := Cone) h
  rw [gr2_degree hn] at he
  omega

open Classical in
theorem mcsp_lower (hn : 3 ≤ Fintype.card J) (h : Budget s (lamp (Budget (W := Word J) 1))) :
    2^Fintype.card J - 2*Fintype.card J - 2 ≤ s := by
  have he := degree_budget (I := Word J) (P := Budget 1) h
  have eq : (univ.filter (Budget (W := Word J) 1)) = total J := by ext; simp
  rw [eq] at he
  rw [mcsp_degree hn] at he
  omega

end Grass

end
end RhoFloor.Track79
