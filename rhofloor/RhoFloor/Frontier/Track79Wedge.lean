module

public import RhoFloor.Frontier.Track79Top
public import RhoFloor.Frontier.Track79Koszul

@[expose] public section
namespace RhoFloor.Track79
noncomputable section
open Track58 Track70 Finset

namespace Grass
open Matrix
variable {J : Type} [LinearOrder J]

theorem slice_relation {p : Form J 3} (h : Cone p) (a b c d e : J) :
    tri a b c p * tri a d e p + tri a b d p * tri a c e p + tri a b e p * tri a c d p = 0 := by
  obtain ⟨A,rfl⟩ := h
  rw [← bit_sub (_*_) (_*_)]
  simp only [tri,minor,det_fin_three,select,of_apply,Function.comp_apply,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two]
  ring!

theorem tri_front (a b c : J) (p : Form J 3) : tri a b c p = tri b a c p := by
  rw [tri,tri,← perm_entry p ![b,a,c] (Equiv.swap 0 1)]
  congr 1; funext i; fin_cases i <;> rfl

theorem tri_add (a b c : J) (p q : Form J 3) : tri a b c (p+q) = tri a b c p + tri a b c q := by
  unfold tri entry
  split <;> simp

theorem slice_obstruction {p t : Form J 3} (h : Cone p) (h' : Cone (p+t)) (a b c d e : J)
    (ht : tri a b c t = 1 ∧ tri a d e t = 1 ∧ tri a b d t = 0 ∧
      tri a c e t = 0 ∧ tri a b e t = 0 ∧ tri a c d t = 0) :
    tri a b c p + tri a d e p = 1 := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := ht
  have he := slice_relation h' a b c d e
  simp only [tri_add,h1,h2,h3,h4,h5,h6,add_zero] at he
  rw [← ZMod.neg_eq_self_mod_two (1:Bit)]
  linear_combination he - slice_relation h a b c d e

theorem top3_add (f g : Table J) : top3 (f+g) = top3 f + top3 g := by
  funext s
  simp only [top3,map_add,Pi.add_apply]

end Grass

namespace Cubic
open Grass

theorem tri_tan (i j k : Fin 6) :
    Grass.tri i j k (top3 tan) =
      (select (slopes (x 0) (x 1) (x 2)) ![i,j,k]).det +
      (select (slopes (x 0) (x 3) (x 4)) ![i,j,k]).det +
      (select (slopes (x 1) (x 3) (x 5)) ![i,j,k]).det := by
  rw [tan,top3_add,top3_add,tri_add,tri_add,
    third_minor (coordinate 0) (coordinate 1) (coordinate 2),
    third_minor (coordinate 0) (coordinate 3) (coordinate 4),
    third_minor (coordinate 1) (coordinate 3) (coordinate 5)]
  simp only [Grass.tri,minor]

theorem tan_not_two (p q : Form (Fin 6) 3) (hp : Cone p) (hq : Cone q) :
    p+q ≠ top3 tan := by
  intro he
  have hh : Cone (p+top3 tan) := by rw [← he,← add_assoc,twice_fn,zero_add]; exact hq
  have a := slice_obstruction hp hh 0 1 2 3 4 (by
    simp only [tri_tan,Matrix.det_fin_three]
    decide +kernel)
  have b := slice_obstruction hp hh 1 0 2 3 5 (by
    simp only [tri_tan,Matrix.det_fin_three]
    decide +kernel)
  have c := slice_obstruction hp hh 3 0 4 1 5 (by
    simp only [tri_tan,Matrix.det_fin_three]
    decide +kernel)
  rw [tri_front 1 0] at b
  rw [tri_front 3 0,tri_front 3 1] at c
  have e := add_left_cancel (a.trans b.symm)
  rw [e,twice] at c
  exact zero_ne_one c

theorem tan_wedge_rank :
    (∃ p q r : Form (Fin 6) 3, Cone p ∧ Cone q ∧ Cone r ∧ p+q+r = top3 tan) ∧
    ∀ p q : Form (Fin 6) 3, Cone p → Cone q → p+q ≠ top3 tan := by
  have h (i j k : Fin 6) := top3_cone (two_product (coordinate i) (coordinate j) (coordinate k))
  exact ⟨⟨_,_,_,h 0 1 2,h 0 3 4,h 1 3 5,by rw [tan,top3_add,top3_add]⟩,tan_not_two⟩

end Cubic

end
end RhoFloor.Track79
