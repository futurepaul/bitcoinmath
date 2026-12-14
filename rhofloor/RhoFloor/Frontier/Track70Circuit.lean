module

public import RhoFloor.Frontier.Track70Wall

@[expose] public section

namespace RhoFloor.Track70
noncomputable section
open Module Finset Track58

variable {V : Type} [AddCommGroup V] [Module Bit V]

open Submodule
variable {A B u v w f : BoolFn V} {W : Wires V}

omit [AddCommGroup V] [Module Bit V] in
theorem twice_fn (a : BoolFn V) : a+a = 0 := funext fun _ => twice _

omit [AddCommGroup V] [Module Bit V] in
theorem fn_sq (a : BoolFn V) : a*a = a := funext fun _ => bit_sq _

omit [AddCommGroup V] [Module Bit V] in
theorem peel (h : f ∈ W ⊔ Bit ∙ A) : f ∈ W ∨ ∃ u ∈ W, f = A+u := by
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup.mp h
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp hv
  rcases bit_cases c with rfl|rfl
  · left; simpa using hu
  · exact Or.inr ⟨u,hu,by simp [add_comm]⟩

omit [AddCommGroup V] [Module Bit V] in
/-- Two occurrences of the same gate collapse by Boolean idempotence. -/
theorem peel_product (h1 : (1 : BoolFn V) ∈ W)
    (hu : u ∈ W ⊔ Bit ∙ A) (hv : v ∈ W ⊔ Bit ∙ A) :
    (∃ x ∈ W, ∃ y ∈ W, u*v = x*y) ∨ (∃ x ∈ W, ∃ y ∈ W, u*v = (A+x)*y) := by
  rcases peel hu with h|⟨x,hx,rfl⟩ <;> rcases peel hv with k|⟨y,hy,rfl⟩
  · exact Or.inl ⟨u,h,v,k,rfl⟩
  · exact Or.inr ⟨y,hy,u,h,mul_comm _ _⟩
  · exact Or.inr ⟨x,hx,v,k,rfl⟩
  · refine Or.inr ⟨x,hx,1+(x+y),add_mem h1 (add_mem hx hy),?_⟩
    rw [show 1+(x+y) = 1+((A+x)+(A+y)) by rw [add_add_add_comm,twice_fn,zero_add],
      mul_add _ 1,mul_one,mul_add _ (A+x),fn_sq,← add_assoc,twice_fn,zero_add]

omit [AddCommGroup V] [Module Bit V] in
theorem remove_feedback (h1 : (1 : BoolFn V) ∈ W) (hv : v ∈ W)
    (hw : w ∈ W ⊔ Bit ∙ A) (a : BoolFn V) (ha : a ∈ W) :
    ∃ y ∈ W, ∃ z ∈ W, (A+a)*v+w = (A+a)*y+z := by
  rcases peel hw with h|⟨z,hz,rfl⟩
  · exact ⟨v,hv,w,h,rfl⟩
  · refine ⟨v+1,add_mem hv h1,a+z,add_mem ha hz,?_⟩
    rw [mul_add,mul_one,add_assoc,add_assoc,← add_assoc a,twice_fn,zero_add]

omit [Module Bit V] in
theorem affine_one : (1 : BoolFn V) ∈ RM V 1 := by intro y x; simp [cube]

abbrev stage (A : BoolFn V) := RM V 1 ⊔ Bit ∙ A

omit [Module Bit V] in
theorem stage_one (A : BoolFn V) : (1 : BoolFn V) ∈ stage A := mem_sup_left affine_one

omit [Module Bit V] in
theorem stage_low (h : A ∈ RM V 2) (hu : u ∈ stage A) : u ∈ RM V 2 := by
  rcases peel hu with ha|⟨a,ha,rfl⟩
  · exact affine_low le_rfl ha
  · exact add_mem h (affine_low le_rfl ha)

theorem stage_split (hu : u ∈ stage A) (hv : v ∈ stage A) :
    ∃ a ∈ RM V 1, ∃ Q ∈ RM V 2, u*v = A*a + Q := by
  rcases peel_product affine_one hu hv with ⟨x,hx,y,hy,he⟩|⟨x,hx,y,hy,he⟩
  · exact ⟨0,zero_mem _,x*y,mul_low hx hy,by rw [he,mul_zero,zero_add]⟩
  · exact ⟨y,hy,x*y,mul_low hx hy,by rw [he,add_mul]⟩

omit [Module Bit V] in
/-- Inside a product with A+u the value of A can be replaced by 1+u. -/
theorem substitute_wire (ha : u ∈ RM V 1) (hv : v ∈ stage A) :
    ∃ x ∈ RM V 1, v*(A+u) = x*(A+u) := by
  rcases peel hv with h|⟨x,hx,rfl⟩
  · exact ⟨v,h,rfl⟩
  · refine ⟨1+u+x,add_mem (add_mem affine_one ha) hx,?_⟩
    have he : A*(A+u) = (1+u)*(A+u) := by
      rw [mul_add,fn_sq,add_mul,one_mul,mul_add,fn_sq,mul_comm u,add_assoc,add_comm _ u,← add_assoc u,twice_fn,zero_add]
    rw [add_mul,he,add_mul (1+u)]

variable [Fintype V]

theorem dressed_wall (h : cGrMW f ≤ 1/2) (hw : w ∈ RM V 2) :
    cGrMW (f+w) ≤ 1/2 := by rwa [quadratic_invariance _ hw]

theorem parallel_wall (hA : A ∈ RM V 2) {r s : BoolFn V}
    (hu : u ∈ stage A) (hv : v ∈ stage A) (hr : r ∈ stage A) (hs : s ∈ stage A)
    (hw : w ∈ stage A) : cGrMW (u*v + (r*s+w)) ≤ 1/2 := by
  obtain ⟨a,ha,Q,hQ,he⟩ := stage_split hu hv
  obtain ⟨b,hb,R,hR,hf⟩ := stage_split hr hs
  rw [he,hf,add_assoc (A*b),add_add_add_comm,← mul_add]
  exact dressed_wall (controlled_wall hA (add_mem ha hb))
    (add_mem hQ (add_mem hR (stage_low hA hw)))

theorem nested_wall (hA : OneGate A) {r s : BoolFn V}
    (hr : r ∈ stage A) (hs : s ∈ stage A) (hu : u ∈ stage A) (hv : v ∈ stage A) :
    cGrMW ((r*s+u)*v) ≤ 1/2 := by
  rcases peel hv with hv'|⟨b,hb,rfl⟩
  · rcases peel_product affine_one hr hs with ⟨c,hc,d,hd,he⟩|⟨c,hc,d,hd,he⟩
    · rw [he]
      exact controlled_wall (add_mem (mul_low hc hd) (stage_low hA.low hu)) hv'
    · have h : OneGate (A+c) := by
        obtain ⟨l,m,e,hl,hm,h3,rfl⟩ := hA.repr
        exact ⟨l,m,e+c,hl,hm,add_mem h3 hc,add_assoc _ _ _⟩
      obtain ⟨y,hy,z,hz,hh⟩ := remove_feedback affine_one hd hu c hc
      rw [he,hh,add_mul,mul_assoc]
      apply dressed_wall _ (mul_low hz hv')
      exact product_wall h ⟨y,v,0,hy,hv',zero_mem _,(add_zero _).symm⟩
  · obtain ⟨x,hx,h1⟩ := substitute_wire hb hr
    obtain ⟨y,hy,h2⟩ := substitute_wire hb hs
    obtain ⟨z,hz,h3⟩ := substitute_wire hb hu
    have h : OneGate (A+b) := by
      obtain ⟨l,m,e,hl,hm,he,rfl⟩ := hA.repr
      exact ⟨l,m,e+b,hl,hm,add_mem he hb,add_assoc _ _ _⟩
    rw [add_mul,h3,mul_assoc,h2,mul_left_comm,h1,mul_left_comm,← mul_assoc,← add_mul]
    exact product_wall ⟨x,y,z,hx,hy,hz,rfl⟩ h

theorem final_stage (hA : OneGate A) {r s : BoolFn V}
    (hr : r ∈ stage A) (hs : s ∈ stage A)
    (hu : u ∈ stage A ⊔ Bit ∙ (r*s)) (hv : v ∈ stage A ⊔ Bit ∙ (r*s))
    (hw : w ∈ stage A ⊔ Bit ∙ (r*s)) : cGrMW (u*v+w) ≤ 1/2 := by
  rcases peel_product (stage_one A) hu hv with ⟨a,ha,b,hb,he⟩|⟨a,ha,b,hb,he⟩
  · rw [he]
    rcases peel hw with hh|⟨z,hz,rfl⟩
    · simpa using parallel_wall hA.low ha hb (zero_mem _) (zero_mem _) hh
    · exact parallel_wall hA.low ha hb hr hs hz
  · obtain ⟨y,hy,z,hz,h⟩ := remove_feedback (stage_one A) hb hw a ha
    rw [he,h]
    exact dressed_wall (nested_wall hA hr hs ha hy) (stage_low hA.low hz)

theorem three_gates (g h k : Gate V) (hl : Legal [g,h,k]) (hf : f ∈ wires [g,h,k]) :
    cGrMW f ≤ 1/2 := by
  have hk : OneGate (k.1*k.2) :=
    ⟨k.1,k.2,0,hl.1.1.2.1,hl.1.1.2.2,zero_mem _,(add_zero _).symm⟩
  rw [wires] at hf
  rcases peel hf with ho|⟨w,hw,rfl⟩
  · simpa using final_stage hk hl.1.2.1 hl.1.2.2 (zero_mem _) (zero_mem _) ho
  · exact final_stage hk hl.1.2.1 hl.1.2.2 hl.2.1 hl.2.2 hw

omit [Module Bit V] [Fintype V] in
theorem pad (l : List (Gate V)) (hl : Legal l) (hf : f ∈ wires l) :
    Legal ((0,0)::l) ∧ f ∈ wires ((0,0)::l) :=
  ⟨⟨hl,zero_mem _,zero_mem _⟩,mem_sup_left hf⟩

/-- Any output in the final affine span is allowed. Earlier gates
can appear in both operands and in the final span simultaneously. -/
theorem fanout_wall (C : Circuit V) (hc : C.mcSize ≤ 3) (hf : f ∈ wires C.gates) :
    cGrMW f ≤ 1/2 := by
  obtain ⟨l,hl⟩ := C
  change l.length ≤ 3 at hc
  change f ∈ wires l at hf
  match l with
  | [] =>
    obtain ⟨h1,w1⟩ := pad _ hl hf
    obtain ⟨h2,w2⟩ := pad _ h1 w1
    obtain ⟨h3,w3⟩ := pad _ h2 w2
    exact three_gates _ _ _ h3 w3
  | [_] =>
    obtain ⟨h1,w1⟩ := pad _ hl hf
    obtain ⟨h2,w2⟩ := pad _ h1 w1
    exact three_gates _ _ _ h2 w2
  | [_,_] =>
    obtain ⟨h1,w1⟩ := pad _ hl hf
    exact three_gates _ _ _ h1 w1
  | [g,h,k] => exact three_gates g h k hl hf
  | _::_::_::_::_ => simp at hc; omega

end
end RhoFloor.Track70
