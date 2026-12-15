module

public import RhoFloor.Frontier.Track79Greedy

@[expose] public section
namespace RhoFloor.Track79
noncomputable section
open Track58 Track70 Finset

namespace Cubic
open Submodule

abbrev Six := Word (Fin 6)
def x (i : Fin 6) (w : Six) := w i
def tan : BoolFn Six := x 0*x 1*x 2 + x 0*x 3*x 4 + x 1*x 3*x 5
def hyp : BoolFn Six := x 0*x 1*x 2 + x 3*x 4*x 5
def ell : BoolFn Six := (x 0+x 3)*(x 1+x 4)*(x 2+x 5) + hyp
def ModQuad (f : BoolFn Six) (s : ℕ) := ∃ q ∈ RM Six 2, Budget s (f + q)

theorem coordinate (i : Fin 6) : x i ∈ RM Six 1 := by intro y z; simp [x,cube]

def q1 := x 0*x 4 + x 1*x 5
def q2 := x 0*x 1
def shift := x 2+x 4+x 5

theorem koszul : q1*q2 = q2*(x 4+x 5) := by
  unfold q1 q2
  rw [add_mul,mul_add,show x 0*x 4*(x 0*x 1) = (x 0*x 0)*x 1*x 4 by ring,
    show x 1*x 5*(x 0*x 1) = x 0*(x 1*x 1)*x 5 by ring,fn_sq,fn_sq]

theorem wedge_zero : q1*q2 ∈ RM Six 3 := by
  rw [koszul]
  exact Track61.RM_mul (mul_low (coordinate 0) (coordinate 1))
    (add_mem (coordinate _) (coordinate _))

theorem shift_low : shift ∈ RM Six 1 :=
  add_mem (add_mem (coordinate _) (coordinate _)) (coordinate _)

theorem cancellation : (q1+shift)*(q2+x 3) = tan + shift*x 3 := by
  rw [add_mul,mul_add,mul_add,koszul]
  unfold shift q2 tan q1
  funext w
  simp only [Pi.add_apply,Pi.mul_apply]
  ring_nf
  simp [show (2:Bit) = 0 by decide]

def tanProgram : Circuit Six where
  gates := [(q1+shift,q2+x 3),(x 0,x 1),(x 1,x 5),(x 0,x 4)]
  legal := by
    refine ⟨⟨⟨⟨trivial,coordinate _,coordinate _⟩,mem_sup_left (coordinate _),
      mem_sup_left (coordinate _)⟩,mem_sup_left (mem_sup_left (coordinate _)),
      mem_sup_left (mem_sup_left (coordinate _))⟩,?_,?_⟩
    · exact mem_sup_left (add_mem
        (add_mem (mem_sup_left (mem_sup_right (mem_span_singleton_self _)))
          (mem_sup_right (mem_span_singleton_self _))) (mem_sup_left (mem_sup_left shift_low)))
    · exact add_mem (mem_sup_right (mem_span_singleton_self _))
        (mem_sup_left (mem_sup_left (mem_sup_left (coordinate _))))

theorem tan_four : ModQuad tan 4 := by
  refine ⟨shift*x 3,mul_low shift_low (coordinate _),tanProgram,le_rfl,?_⟩
  rw [← cancellation]
  exact mem_sup_right (mem_span_singleton_self _)

def a := x 0*x 1
def b := x 3*x 4
def c := (x 0+x 3)*(x 1+x 4)
def e := (a+c)*x 2
def g := (b+c)*x 5

theorem ell_identity : e+g = ell := by
  unfold e g a b c ell hyp; ring

def ellProgram : Circuit Six where
  gates := [(b+c,x 5),(a+c,x 2),(x 0+x 3,x 1+x 4),(x 3,x 4),(x 0,x 1)]
  legal := by
    refine ⟨⟨⟨⟨⟨trivial,coordinate _,coordinate _⟩,mem_sup_left (coordinate _),
      mem_sup_left (coordinate _)⟩,mem_sup_left (mem_sup_left (add_mem (coordinate _) (coordinate _))),
      mem_sup_left (mem_sup_left (add_mem (coordinate _) (coordinate _)))⟩,?_,?_⟩,?_,?_⟩
    · exact add_mem (mem_sup_left (mem_sup_left (mem_sup_right (mem_span_singleton_self _))))
        (mem_sup_right (mem_span_singleton_self _))
    · exact mem_sup_left (mem_sup_left (mem_sup_left (coordinate _)))
    · exact mem_sup_left (add_mem (mem_sup_left (mem_sup_right (mem_span_singleton_self _)))
        (mem_sup_right (mem_span_singleton_self _)))
    · exact mem_sup_left (mem_sup_left (mem_sup_left (mem_sup_left (coordinate _))))

theorem ell_five : Budget 5 ell := by
  rw [← ell_identity]
  exact ⟨ellProgram,le_rfl,add_mem (mem_sup_left (mem_sup_right (mem_span_singleton_self _)))
    (mem_sup_right (mem_span_singleton_self _))⟩

end Cubic

end
end RhoFloor.Track79
