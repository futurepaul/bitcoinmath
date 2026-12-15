module

public import RhoFloor.Frontier.Track79Jump

@[expose] public section
namespace RhoFloor.Track79
noncomputable section
open Track58 Track70 Finset

open Submodule Function
variable {V : Type} [AddCommGroup V]

def readings : (l : List (Gate V)) → V → Fin l.length → Bit × Bit
  | [], _ => Fin.elim0
  | g::l, x => Fin.cons (g.1 x,g.2 x) (readings l x)

omit [AddCommGroup V] in
theorem readings_cons (g : Gate V) (l : List (Gate V)) (x y : V) :
    readings (g::l) x = readings (g::l) y ↔
    (g.1 x,g.2 x) = (g.1 y,g.2 y) ∧ readings l x = readings l y := by
  constructor
  · intro h
    exact ⟨congrFun h 0,funext fun i => congrFun h i.succ⟩
  rintro ⟨a,b⟩
  simp only [readings,a,b]

/-- Equal gate inputs at two points give a translation under which every
wire changes by a constant. -/
theorem shift_law {x y : V} (l : List (Gate V)) (hl : Legal l)
    (h : readings l x = readings l y) {f : BoolFn V} (hf : f ∈ wires l) (z : V) :
    f (z+(x+y)) = f z + (f x+f y) := by
  induction l generalizing f with
  | nil =>
    rw [affine_step hf,affine_step hf,← add_assoc (f x),cancel₂]
  | cons g l ih =>
    obtain ⟨e,r⟩ := (readings_cons _ _ _ _).mp h
    obtain ⟨a,b⟩ := Prod.mk.inj e
    rw [wires] at hf
    rcases peel hf with hw|⟨w,hw,rfl⟩
    · exact ih hl.1 r hw
    simp only [Pi.add_apply,Pi.mul_apply,ih hl.1 r hl.2.1,ih hl.1 r hl.2.2,ih hl.1 r hw,
      a,b,twice,add_zero]
    rw [add_add_add_comm (g.1 y * g.2 y) (w x),twice,zero_add,add_assoc]

def Essential (f : BoolFn V) := ∀ a, (∀ x, f (x+a) = f x + (f a+f 0)) → a = 0

variable [Module Bit V] {f : BoolFn V}
theorem reads_injective (hf : Essential f) (l : List (Gate V)) (hl : Legal l)
    (hw : f ∈ wires l) : Injective (readings l) := by
  intro x y h
  have e := shift_law l hl h hw
  have ee : f (x+y)+f 0 = f x + f y := by
    rw [show f (x+y) = f 0 + (f x+f y) by simpa using e 0,add_comm (f 0),cancel₂]
  have hz := hf (x+y) (by rw [ee]; exact e)
  rw [← add_zero x,← hz,← add_assoc,ZModModule.add_self,zero_add]

omit [Module Bit V] in
theorem active_pair (g : Gate V) (l : List (Gate V)) (hl : Legal (g::l))
    (hs : Surjective (readings (g::l))) {w : BoolFn V} (hw : w ∈ wires l) :
    ∃ u v, ∀ x, diff v (diff u (g.1*g.2+w)) x = 1 := by
  have get (a b : Bit) : ∃ u, readings l u = readings l 0 ∧
      g.1 u = a+g.1 0 ∧ g.2 u = b+g.2 0 := by
    obtain ⟨u,hu⟩ := hs (Fin.cons (a+g.1 0,b+g.2 0) (readings l 0))
    exact ⟨u,funext fun i => congrFun hu i.succ,Prod.mk.inj (congrFun hu 0)⟩
  obtain ⟨u,hu,au,bu⟩ := get 1 0
  obtain ⟨v,hv,av,bv⟩ := get 0 1
  have shift (t : V) (h : readings l t = readings l 0)
      {a : BoolFn V} (ha : a ∈ wires l) (z : V) :
      a (z+t) = a z + (a t+a 0) := by simpa only [add_zero] using shift_law l hl.1 h ha z
  refine ⟨u,v,fun x => ?_⟩
  simp only [diff_apply,Pi.add_apply,Pi.mul_apply,shift u hu hl.2.1,shift u hu hl.2.2,
    shift u hu hw,shift v hv hl.2.1,shift v hv hl.2.2,shift v hv hw,au,bu,av,bv,
    cancel₂,twice,zero_add,add_zero]
  ring

/-- Equality in the gate-input counting bound forces a constant-one second
difference if the newest gate is used. -/
theorem strict_input_bound [Fintype V] (he : Essential f)
    (h0 : ∀ u v, ∃ x, diff v (diff u f) x = 0) (l : List (Gate V))
    (hl : Legal l) (hw : f ∈ wires l) (hp : l ≠ []) :
    Fintype.card V < 4^l.length := by
  obtain ⟨g,l,rfl⟩ := List.exists_cons_of_ne_nil hp
  have size (s : List (Gate V)) :
      Fintype.card (Fin s.length → Bit × Bit) = 4^s.length := by
    simp [Bit]
  have hi := reads_injective he _ hl hw
  rw [wires] at hw
  rcases peel hw with ha|⟨w,hw2,rfl⟩
  · have h := Fintype.card_le_of_injective _ (reads_injective he l hl.1 ha)
    rw [size] at h
    exact h.trans_lt (Nat.pow_lt_pow_right (by decide) (by simp))
  have h := Fintype.card_le_of_injective _ hi
  rw [← size]
  refine h.lt_of_ne fun eq => ?_
  obtain ⟨u,v,hu⟩ := active_pair g l hl
    (((Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,eq⟩).2) hw2
  obtain ⟨x,hx⟩ := h0 u v
  exact one_ne_zero ((hu x).symm.trans hx)

end
end RhoFloor.Track79
