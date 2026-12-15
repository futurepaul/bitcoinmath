module

public import RhoFloor.Frontier.Track76Gluing

@[expose] public section
noncomputable section
namespace RhoFloor.Track76.Ports.LinearND
open Fintype LinearMap Module

variable {V E I F : Type} [Field F] {G : Ports V I E}
  {A : V → Type} [∀ v, AddCommGroup (A v)] [∀ v, Module F (A v)]
  (C : G.LinearND A F)

def asRelation : G.Relation A F where
  src i := C.src i
  dst i := C.dst i
  lval e := C.lval e
  rval e := C.rval e
  sound := C.sound
  complete x := ⟨C.lift x,C.matchEdge x,C.read x⟩

include C in
/-- The alphabet can be infinite. Extend crossing messages by zero,
then restrict a linear lift to the cut. -/
theorem linear_cut [Fintype I] [Fintype E] (S : V → Bool) :
    card {i // S (G.s i) ≠ S (G.t i)} ≤ card {e // S (G.l e) ≠ S (G.r e)} := by
  classical
  let J := {i // S (G.s i) ≠ S (G.t i)}
  let K := {e // S (G.l e) ≠ S (G.r e)}
  let ext : (J → F) →ₗ[F] (I → F) :=
    LinearMap.pi fun i => if h : S (G.s i) ≠ S (G.t i) then proj (⟨i,h⟩ : J) else 0
  let enc : (J → F) →ₗ[F] (K → F) :=
    LinearMap.pi fun e => (C.lval e.val).comp ((proj (G.l e.val)).comp (C.lift.comp ext))
  have inj : Function.Injective enc := by
    intro x y h
    funext i
    have eq := C.asRelation.hybrid S _ _ (C.matchEdge (ext x)) (C.matchEdge (ext y))
      (fun e he => congrFun h ⟨e,he⟩) i.val i.property
    change C.src _ (C.lift _ _) = C.src _ (C.lift _ _) at eq
    rw [C.read,C.read] at eq
    simpa [ext,i.property] using eq
  simpa only [finrank_pi] using LinearMap.finrank_le_finrank_of_injective inj

end RhoFloor.Track76.Ports.LinearND
