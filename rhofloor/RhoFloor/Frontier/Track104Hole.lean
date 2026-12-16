module
public import RhoFloor.Frontier.Track104Majority
public import RhoFloor.Frontier.Track104Compiler

@[expose] public section
noncomputable section
namespace RhoFloor.Track104
open Finset Module
open scoped Classical

variable {n d k : ℕ}
def maj (x : Bits n) : Bit := if 2*weight x < n then 0 else 1

theorem half_cube (odd : n%2 = 1) :
    2 * #{x : Bits n | 2*weight x < n} = 2^n := by
  let f := fun x : Bits n => (1 : Bits n)-x
  have flip (x : Bits n) : weight (f x) + weight x = n := by
    have h := card_filter_add_card_filter_not (s := univ) (fun i => x i = 0)
    have e : weight (f x) = #{i | x i = 0} := by
      unfold weight
      congr 1
      apply filter_congr
      intro i _
      exact (show ∀ a : Bit, 1-a ≠ 0 ↔ a = 0 by decide) (x i)
    rw [e]
    simpa [weight] using h
  let B := univ.filter fun x : Bits n => 2*weight x < n
  let D := univ.filter fun x : Bits n => ¬2*weight x < n
  have eq : #B = #D := by
    apply card_bij' (fun x _ => f x) (fun x _ => f x)
    · intro x h; have e := (mem_filter.mp h).2; have := flip x
      exact mem_filter.mpr ⟨mem_univ _,by omega⟩
    · intro x h; have e := (mem_filter.mp h).2; have := flip x
      exact mem_filter.mpr ⟨mem_univ _,by omega⟩
    · intros; simp [f]
    · intros; simp [f]
  have u : #B + #D = 2^n := (card_filter_add_card_filter_not _).trans
    (card_univ.trans (bits_card n))
  change 2*#B = _
  omega

theorem majority_gap (odd : n%2 = 1) (room : k+k+d < n)
    (tail : 15*2^n < 32*#(smallSets n k)) (g : Bits n → Bit) (deg : Degree d g) :
    7*2^n < 16*distance (fun x => maj x + g x) 0 := by
  let B := univ.filter fun x : Bits n => 2*weight x < n
  let S := univ.filter fun x : Bits n => 1+g x = 1
  have h : 2*#(smallSets n k) ≤ #B + #(B \ S) + #(S \ B) :=
    majority_bound _ (degree_sum _ _ _ (degree_const _ 1) deg) room
  have e : distance (fun x => maj x + g x) 0 = #(B \ S) + #(S \ B) := by
    rw [← card_union_of_disjoint (show Disjoint (B \ S) (S \ B) from
      disjoint_left.mpr fun _ h t => (mem_sdiff.mp h).2 (mem_sdiff.mp t).1)]
    unfold distance
    trans #{x | maj x + g x ≠ 0}
    · congr! 4
    congr 1
    ext x
    rw [mem_filter]
    have b : ∀ t : Bit, t = 0 ∨ t = 1 := by decide
    by_cases a : 2*weight x < n <;> rcases b (g x) with z|z <;>
      simp [B,S,maj,a,z,CharTwo.add_self_eq_zero]
  have c : 2*#B = 2^n := half_cube odd
  omega

theorem slices {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y]
    (E : Bits n × Y ≃ X) (f : X → Bit)
    (low : ∀ y, Degree d (fun x => f (E (x,y))-maj x))
    (odd : n%2 = 1) (room : k+k+d < n) (tail : 15*2^n < 32*#(smallSets n k)) :
    7*Fintype.card X < 16*distance f 0 := by
  have row (y : Y) : 7*2^n < 16*distance (fun x => f (E (x,y))) 0 := by
    have h := majority_gap odd room tail _ (low y)
    simpa using h
  have a := sum_lt_sum_of_nonempty univ_nonempty (fun y _ => row y)
  rw [sum_const,card_univ,smul_eq_mul,← mul_sum] at a
  rw [← Fintype.card_congr E,Fintype.card_prod,bits_card,mul_left_comm,mul_comm (2^n)]
  unfold distance at *
  conv_rhs at a => arg 2; arg 2; ext; rw [card_filter]
  rw [card_filter,← E.sum_comp, Fintype.sum_prod_type_right]
  rw [mul_assoc, mul_left_comm]
  exact a

theorem two_column_hole {I : Type} [Fintype I] (P Y : Table I)
    (r s : Row I → Bit) (left : ∀ x, r x = Y x 0 - P x 0)
    (right : ∀ x, s x = Y x 1 - P x 1)
    (a : 7 * Fintype.card (Row I) < 16 * distance r 0)
    (b : 7 * Fintype.card (Row I) < 16 * distance s 0)
    (c : 7 * Fintype.card (Row I) < 16 * distance (r+s) 0)
    (sel : I → Byte) (zeroBound : 16*#{i | sel i = 0} ≤ 5*Fintype.card I)
    (v : Table I) : raw P sel v ≠ Y := by
  have h := joint_distance r s a b c
  have u : #{x | r x ≠ 0 ∨ s x ≠ 0} ≤ distance Y P := by
    apply card_le_card
    intro x
    simp only [mem_filter,mem_univ,true_and]
    intro ne e
    simp [left,right,e] at ne
  rw [Fintype.card_prod,bits_card] at h
  exact hole P Y sel v (H := 128*(Fintype.card I + #{i | sel i = 0})) (by omega) le_rfl

theorem gap_witness :
    15*2^1 < 32*#(smallSets 1 0) ∧
    (∀ x : Bit, 7*2^1 < 16*distance (fun z : Bits 1 => maj z + x) 0) := by
  have a : 15*2^1 < 32*#(smallSets 1 0) := by
    have ne : (smallSets 1 0).Nonempty := ⟨∅,by simp [smallSets]⟩
    have := card_pos.mpr ne
    omega
  exact ⟨a,fun x => majority_gap (by decide) (by decide : 0+0+0 < 1) a _ (degree_const _ x)⟩

end RhoFloor.Track104
