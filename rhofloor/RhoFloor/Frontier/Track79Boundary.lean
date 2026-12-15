module

public import RhoFloor.Frontier.Track79Top

@[expose] public section
namespace RhoFloor.Track79
noncomputable section
open Track58 Track70 Finset

namespace Grass
open Submodule
variable {V : Type} [AddCommGroup V] [Module Bit V]

/-- A degree-three output of two gates is affine on the zero set of
a nonconstant affine function. The constant-zero case is harmless. -/
theorem serial_face {f : BoolFn V} (hf : Budget 2 f) (hn : f ∉ RM V 2) :
    ∃ y ∈ RM V 1, y ≠ 1 ∧ ∃ a ∈ RM V 1, ∀ x, y x = 0 → f x = a x := by
  obtain ⟨⟨l,hl⟩,hs,hf⟩ := hf
  have he : l.length ≤ 2 := hs
  change f ∈ wires l at hf
  match l with
  | [] => exact (hn (affine_low le_rfl hf)).elim
  | [g] => exact (hn (stage_low (mul_low hl.2.1 hl.2.2) hf)).elim
  | g::b::l =>
    have : l = [] := by simpa using he
    subst l
    rw [wires] at hf
    have hb : b.1 * b.2 ∈ RM V 2 := mul_low hl.1.2.1 hl.1.2.2
    rcases peel hf with hu|⟨w,hw,rfl⟩
    · exact (hn (stage_low hb hu)).elim
    rcases peel_product (A := b.1*b.2) (u := g.1) (v := g.2) affine_one hl.2.1 hl.2.2 with
      ⟨x,hx,y,hy,h⟩|⟨x,hx,y,hy,h⟩
    · rw [h] at hn
      exact (hn (add_mem (mul_low hx hy) (stage_low hb hw))).elim
    obtain ⟨m,hm,a,ha,eq⟩ := remove_feedback affine_one hy hw x hx
    rw [h,eq] at hn ⊢
    refine ⟨m,hm,?_,a,ha,fun t ht => by simp [ht]⟩
    rintro rfl
    rw [mul_one] at hn
    exact hn (add_mem (add_mem hb (affine_low le_rfl hx)) (affine_low le_rfl ha))

namespace Boundary
abbrev Five := Word (Fin 5)

/-- The pure homogeneous representative of lexicographic coefficient mask 507. -/
def pure5 (x : Five) :=
  x 0*x 1*x 2+x 0*x 1*x 3+x 0*x 2*x 3+x 0*x 2*x 4+
  x 0*x 3*x 4+x 1*x 2*x 3+x 1*x 2*x 4+x 1*x 3*x 4

def frame5 : Frame (Fin 5) 3 :=
  ![![1,0,0],![0,1,0],![0,0,1],![1,1,1],![1,1,0]]

theorem simple5 : Cone (top3 pure5) := by
  have h : ∀ i j k : Fin 5, i < j → j < k →
      (select frame5 ![i,j,k]).det =
        diff (unitBit k) (diff (unitBit j) (diff (unitBit i) pure5)) 0 := by
    simp only [Matrix.det_fin_three]
    decide +kernel
  refine ⟨frame5,funext fun s => ?_⟩
  have he : enumeration s = ![chosen s 0,chosen s 1,chosen s 2] := by
    ext i; fin_cases i <;> rfl
  rw [plucker,he]
  exact h _ _ _ (strict3 s).1 (strict3 s).2

def vec (n : ℕ) : Five := fun i => if n.testBit i.val then 1 else 0

/-- Three corners of an odd parallelogram for each affine cut.
The entry for the empty cut is ignored. -/
def corners : List (ℕ × ℕ × ℕ) :=
  [(0,1,6),(0,2,12),(0,1,12),(0,3,4),(0,1,10),(0,2,5),(0,1,6),(0,3,8),
   (0,1,6),(0,2,9),(0,1,10),(0,3,4),(0,1,12),(0,2,5),(0,1,6),(0,5,16),
   (0,1,6),(0,2,12),(0,1,12),(0,3,4),(0,1,10),(0,2,5),(0,1,6),(0,3,8),
   (0,1,6),(0,2,9),(0,1,10),(0,3,4),(0,1,12),(0,2,5),(0,1,6),(0,3,20),
   (0,0,0),(1,3,5),(2,3,6),(1,5,9),(4,5,6),(1,3,9),(2,3,10),(1,2,4),
   (8,9,10),(1,3,5),(2,3,6),(1,2,8),(4,5,6),(1,3,13),(2,3,14),(1,2,4),
   (16,17,20),(1,3,5),(2,3,6),(1,2,20),(4,5,6),(1,3,9),(2,3,10),(1,2,4),
   (8,9,10),(1,3,5),(2,3,6),(1,2,8),(4,5,6),(1,3,13),(2,3,14),(1,2,4)]

def address (w : Five) (b : Bit) :=
  (w 0).val+2*(w 1).val+4*(w 2).val+8*(w 3).val+16*(w 4).val+32*b.val

theorem cuts : ∀ (w : Five) (b : Bit), w = 0 ∧ b = 1 ∨
    let t := corners[address w b]?.getD (0,0,0)
    let x := vec t.1
    let y := vec t.2.1
    let z := vec t.2.2
    dot w x+b = 0 ∧ dot w y+b = 0 ∧ dot w z+b = 0 ∧
      pure5 (x+(y+z)) ≠ pure5 x+(pure5 y+pure5 z) := by
  decide +kernel

theorem no_two : ¬ Budget 2 pure5 := by
  intro h
  have hn : pure5 ∉ RM Five 2 := by
    intro hc
    exact (by decide +kernel : diff (vec 2) (diff (vec 1) pure5) (vec 4) ≠
      diff (vec 2) (diff (vec 1) pure5) 0) (hc ![vec 1,vec 2] (vec 4))
  obtain ⟨m,hm,hne,a,ha,e⟩ := serial_face h hn
  let w (i : Fin 5) := slope m hm (unitBit i)
  have eq (p : Five) : m p = dot w p + m 0 := by
    have hp : ∑ i, p i • unitBit i = p := by funext j; simp [unitBit,Pi.single_apply]
    have hx := slope_step hm 0 p
    conv_rhs at hx => rhs; rw [← hp,map_sum]
    simpa [dot,w,mul_comm,add_comm] using hx
  rcases cuts w (m 0) with ⟨hw,hb⟩|⟨hx,hy,hz,hh⟩
  · apply hne
    funext p; rw [eq,hw,hb]; simp [dot]
  rw [← eq] at hx hy hz
  have affine {u : BoolFn Five} (hu : u ∈ RM Five 1) (x y z : Five) :
      u (x+(y+z)) = u x+(u y+u z) := by
    rw [affine_step hu,affine_step hu,← add_assoc (u y),cancel₂]
  apply hh
  rw [e _ (by rw [affine hm,hx,hy,hz]; simp),e _ hx,e _ hy,e _ hz,affine ha]

theorem cubic_boundary : Cone (top3 pure5) ∧ ¬ Budget 2 pure5 := ⟨simple5,no_two⟩

end Boundary
end Grass

end
end RhoFloor.Track79
