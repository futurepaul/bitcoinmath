module

public import RhoFloor.Frontier.Track79BigCell

@[expose] public section
namespace RhoFloor.Track79
noncomputable section
open Track58 Track70 Finset

namespace Grass
open Submodule Matrix
variable {V : Type} [AddCommGroup V] [Module Bit V]

theorem two_normal {f : BoolFn V} (h : Budget 2 f) :
    ∃ a ∈ RM V 1, ∃ b ∈ RM V 1, ∃ c ∈ RM V 1, ∃ q ∈ RM V 2, f = a*b*c + q := by
  have low (hf : f ∈ RM V 2) : ∃ a ∈ RM V 1, ∃ b ∈ RM V 1, ∃ c ∈ RM V 1,
      ∃ q ∈ RM V 2, f = a*b*c + q :=
    ⟨0,zero_mem _,0,zero_mem _,0,zero_mem _,f,hf,by simp⟩
  obtain ⟨⟨l,hl⟩,hs,hf⟩ := h
  have hn : l.length ≤ 2 := hs
  change f ∈ wires l at hf
  match l with
  | [] => exact low (affine_low le_rfl hf)
  | [g] => exact low (stage_low (mul_low hl.2.1 hl.2.2) hf)
  | g::b::l =>
    have : l = [] := by simpa using hn
    subst l
    rw [wires] at hf
    have hb : b.1 * b.2 ∈ RM V 2 := mul_low hl.1.2.1 hl.1.2.2
    rcases peel hf with he|⟨u,hu,rfl⟩
    · exact low (stage_low hb he)
    obtain ⟨a,ha,q,hq,he⟩ := stage_split (A := b.1*b.2) (u := g.1) (v := g.2) hl.2.1 hl.2.2
    exact ⟨b.1,hl.1.2.1,b.2,hl.1.2.2,a,ha,q+u,add_mem hq (stage_low hb hu),
      by rw [he,add_assoc]⟩

omit [Module Bit V] in
theorem two_product {a b c : BoolFn V} (ha : a ∈ RM V 1) (hb : b ∈ RM V 1)
    (hc : c ∈ RM V 1) : Budget 2 (a*b*c) :=
  ⟨⟨[(a*b,c),(a,b)],⟨trivial,ha,hb⟩,mem_sup_right (mem_span_singleton_self _),
    mem_sup_left hc⟩,le_rfl,mem_sup_right (mem_span_singleton_self _)⟩

def linearPart (a : BoolFn V) (x : V) := a x + a 0
def shiftBy (x : V) (a : BoolFn V) (y : V) := a (y+x)

omit [Module Bit V] in
theorem shifted (x : V) {a : BoolFn V} (ha : a ∈ RM V 1) :
    shiftBy x a ∈ RM V 1 ∧ linearPart (shiftBy x a) = linearPart a := by
  constructor
  · intro v y
    have he : diff (v 0) a (y+x) = diff (v 0) a x := by rw [show diff (v 0) a (y+x) = diff (v 0) a 0 from ha v (y+x),show diff (v 0) a x = diff (v 0) a 0 from ha v x]
    simpa [cube,shiftBy,add_right_comm y (v 0),add_comm (v 0) x] using he
  · funext y
    simp only [linearPart,shiftBy,affine_step ha]
    rw [add_add_add_comm,twice,add_zero]

omit [Module Bit V] in
theorem third_step (x : V) {a b c : BoolFn V} (ha : a ∈ RM V 1) (hb : b ∈ RM V 1)
    (hc : c ∈ RM V 1) :
    diff x (a*b*c) = linearPart a x • (shiftBy x b * shiftBy x c) +
      linearPart b x • (a * shiftBy x c) + linearPart c x • (a*b) := by
  funext y
  simp only [diff_apply,Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,linearPart,
    shiftBy,affine_step ha,affine_step hb,affine_step hc]
  ring

omit [Module Bit V] in
theorem polar_mul (x y : V) {a b : BoolFn V} (ha : a ∈ RM V 1) (hb : b ∈ RM V 1) :
    diff y (diff x (a*b)) 0 = linearPart a x * linearPart b y + linearPart b x * linearPart a y := by
  have h := polar_product ha hb (zero_mem _) x y
  simp only [add_zero,polar,det2] at h
  simp only [linearPart,diff_apply,zero_add,bit_sub,← h,add_comm y x]
  ac_rfl

variable {J : Type} [LinearOrder J]

def top3 (f : Table J) (s : Edge J 3) :=
  diff (unitBit (enumeration s 2)) (diff (unitBit (enumeration s 1))
    (diff (unitBit (enumeration s 0)) f)) 0

def slopes (a b c : Table J) : Frame J 3 := fun i =>
  ![linearPart a (unitBit i),linearPart b (unitBit i),linearPart c (unitBit i)]

theorem third_minor {a b c : Table J} (ha : a ∈ RM _ 1) (hb : b ∈ RM _ 1)
    (hc : c ∈ RM _ 1) : top3 (a*b*c) = plucker (slopes a b c) := by
  funext s
  have hb' := shifted (unitBit (enumeration s 0)) hb
  have hc' := shifted (unitBit (enumeration s 0)) hc
  rw [top3,third_step _ ha hb hc,plucker,det_fin_three]
  simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    polar_mul _ _ hb'.1 hc'.1,polar_mul _ _ ha hc'.1,polar_mul _ _ ha hb,hb'.2,hc'.2,
    select,of_apply,Function.comp_apply,slopes,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,bit_sub]
  ring!

theorem top3_cone {f : Table J} (h : Budget 2 f) : Cone (top3 f) := by
  obtain ⟨a,ha,b,hb,c,hc,q,hq,rfl⟩ := two_normal h
  refine ⟨slopes a b c,?_⟩
  rw [← third_minor ha hb hc]
  funext s
  have he (x y z : Word J) : diff z (diff y (diff x q)) 0 = 0 := by
    rw [diff_apply,zero_add,show diff y (diff x q) z = diff y (diff x q) 0 from
      hq ![x,y] z,sub_self]
  simp only [top3,map_add,Pi.add_apply,he,add_zero]

theorem cubic_image [Fintype J] (p : Form J 3) :
    Cone p ↔ ∃ f : Table J, Budget 2 f ∧ top3 f = p := by
  refine ⟨?_,fun ⟨_,h,e⟩ => e ▸ top3_cone h⟩
  rintro ⟨A,rfl⟩
  let g (i : Fin 3) := dot (fun j => A j i)
  have h (i) : g i ∈ RM _ 1 := dot_affine _
  refine ⟨_,two_product (h 0) (h 1) (h 2),?_⟩
  rw [third_minor (h 0) (h 1) (h 2)]
  congr 1
  funext j i
  have he (k : Fin 3) : linearPart (g k) (unitBit j) = A j k := by
    rw [linearPart,show g k (unitBit j) = A j k from dot_unit _ _]
    simp [g,dot]
  fin_cases i <;> simp [slopes,he]

end Grass

end
end RhoFloor.Track79
