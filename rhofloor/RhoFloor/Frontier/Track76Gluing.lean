module

public import RhoFloor.Frontier.Track76Network
public import Mathlib.Data.Fintype.Card

@[expose] public section
noncomputable section
namespace RhoFloor.Track76
open Module LinearMap Fintype

/-- Scalar slots, with one index per message coordinate and one per
certificate coordinate. Local states range only over accepting views. -/
structure Ports (V I E : Type) where
  s : I → V
  t : I → V
  l : E → V
  r : E → V

namespace Ports
variable {V I E F : Type} (G : Ports V I E)

structure Relation (A : V → Type) (Q : Type) where
  src : ∀ i, A (G.s i) → Q
  dst : ∀ i, A (G.t i) → Q
  lval : ∀ e, A (G.l e) → Q
  rval : ∀ e, A (G.r e) → Q
  sound : ∀ a : ∀ v, A v, (∀ e, lval e (a (G.l e)) = rval e (a (G.r e))) →
    ∀ i, src i (a (G.s i)) = dst i (a (G.t i))
  complete : ∀ x : I → Q, ∃ a : ∀ v, A v,
    (∀ e, lval e (a (G.l e)) = rval e (a (G.r e))) ∧ ∀ i, src i (a (G.s i)) = x i

variable {G} {A : V → Type} {Q : Type}

theorem Relation.hybrid (C : G.Relation A Q) (S : V → Bool) (a b : ∀ v, A v)
    (ha : ∀ e, C.lval e (a (G.l e)) = C.rval e (a (G.r e)))
    (hb : ∀ e, C.lval e (b (G.l e)) = C.rval e (b (G.r e)))
    (eq : ∀ e, S (G.l e) ≠ S (G.r e) → C.lval e (a (G.l e)) = C.lval e (b (G.l e)))
    (i : I) (hi : S (G.s i) ≠ S (G.t i)) :
    C.src i (a (G.s i)) = C.src i (b (G.s i)) := by
  let z := fun v => if S v then a v else b v
  have h : ∀ e, C.lval e (z (G.l e)) = C.rval e (z (G.r e)) := by
    intro e
    unfold z
    split <;> split
    · exact ha _
    · exact (eq e (by simp_all)).trans (hb e)
    · exact (eq e (by simp_all)).symm.trans (ha e)
    exact hb _
  have := C.sound z h i
  unfold z at this
  split at this <;> split at this
  · simp_all
  · exact this.trans (C.sound b hb i).symm
  · exact (C.sound a ha i).trans this.symm
  simp_all

theorem Relation.hybrid_cut [Fintype E] [Fintype I] [Fintype Q] (C : G.Relation A Q)
    (hq : 1 < card Q) (S : V → Bool) :
    card {i // S (G.s i) ≠ S (G.t i)} ≤ card {e // S (G.l e) ≠ S (G.r e)} := by
  classical
  have := Fintype.card_pos_iff.mp (show 0 < card Q by omega)
  let J := {i // S (G.s i) ≠ S (G.t i)}
  let K := {e // S (G.l e) ≠ S (G.r e)}
  let extend := fun (x : J → Q) i =>
    if h : S (G.s i) ≠ S (G.t i) then x ⟨i,h⟩ else Classical.arbitrary Q
  choose a ha hx using fun x => C.complete (extend x)
  let f := fun (x : J → Q) (e : K) => C.lval e.val (a x (G.l e.val))
  have hf : Function.Injective f := by
    intro x y h
    ext i
    have he := C.hybrid S _ _ (ha x) (ha y) (fun e h' => congrFun h ⟨e,h'⟩) i.val i.property
    rw [hx,hx] at he
    simpa [extend,i.property] using he
  apply (Nat.pow_le_pow_iff_right hq).mp
  simpa [Fintype.card_fun,J,K] using Fintype.card_le_of_injective f hf

variable [Field F] [∀ v, AddCommGroup (A v)] [∀ v, Module F (A v)]

/-- Completeness is specified by a linear choice of accepting states.
Any surjective source projection has such a right inverse over a field. -/
structure LinearND (G : Ports V I E) (A : V → Type) (F : Type) [Field F]
    [∀ v, AddCommGroup (A v)] [∀ v, Module F (A v)] where
  src : ∀ i, A (G.s i) →ₗ[F] F
  dst : ∀ i, A (G.t i) →ₗ[F] F
  lval : ∀ e, A (G.l e) →ₗ[F] F
  rval : ∀ e, A (G.r e) →ₗ[F] F
  sound : ∀ a : ∀ v, A v, (∀ e, lval e (a (G.l e)) = rval e (a (G.r e))) →
    ∀ i, src i (a (G.s i)) = dst i (a (G.t i))
  lift : (I → F) →ₗ[F] (∀ v, A v)
  matchEdge : ∀ x e, lval e (lift x (G.l e)) = rval e (lift x (G.r e))
  read : ∀ x i, src i (lift x (G.s i)) = x i

namespace LinearND
variable (C : G.LinearND A F)

def glue : (∀ v, A v) →ₗ[F] (E → F) :=
  LinearMap.pi fun e => (C.lval e).comp (proj (G.l e)) - (C.rval e).comp (proj (G.r e))

abbrev W := LinearMap.ker C.glue

def observe (v : V) : A v →ₗ[F] (E → F) := by
  classical
  exact LinearMap.pi fun e =>
    if h : G.l e = v then h ▸ C.lval e else if h : G.r e = v then h ▸ C.rval e else 0

def U (v : V) := LinearMap.range ((C.observe v).comp ((proj v).comp C.W.subtype))

theorem vertex_gluing [Fintype V] [Fintype E] [∀ v, Module.Finite F (A v)] :
    (∑ v, finrank F (C.U v)) ≤ finrank F C.W + card E := by
  have hr := C.glue.finrank_range_add_finrank_ker
  rw [finrank_pi_fintype] at hr
  have h := C.glue.range.finrank_le
  rw [finrank_pi] at h
  calc
    _ ≤ ∑ v, finrank F (A v) := Finset.sum_le_sum fun v _ =>
      (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans (C.observe v).finrank_range_le
    _ ≤ _ := by unfold W; omega

theorem zero_edges (sep : ∀ i, G.s i ≠ G.t i) {x : I → F}
    (h : ∀ e, C.lval e (C.lift x (G.l e)) = 0) : x = 0 := by
  classical
  ext i
  let a := fun v => if v = G.s i then C.lift x v else 0
  have hm : ∀ e, C.lval e (a (G.l e)) = C.rval e (a (G.r e)) := by
    intro e
    have hr := (C.matchEdge x e).symm.trans (h e)
    unfold a
    split <;> split <;> simp [hr,h]
  have hi := C.sound a hm i
  simpa [a, (sep i).symm, C.read] using hi

/-- One independent perturbation at each source, superimposed on
the restriction of a global lift to the first color. -/
def test (side : V → Bool) : ((I → F) × (I → F)) →ₗ[F] (∀ v, A v) := by
  classical
  exact LinearMap.pi fun v => (proj v).comp
    (C.lift.comp ((if side v then LinearMap.fst F (I → F) (I → F) else 0) +
      (LinearMap.pi fun i => if G.s i = v then (proj (φ := fun _ : I => F) i).comp (LinearMap.snd F (I → F) (I → F)) else 0)))

theorem test_injective (side : V → Bool) (supply : ∀ e, side (G.l e) ≠ side (G.r e))
    (intra : ∀ i, side (G.s i) = side (G.t i)) (sep : ∀ i, G.s i ≠ G.t i) :
    Function.Injective (C.glue.comp (C.test side)) := by
  classical
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  rintro ⟨x,y⟩ hz
  have hm : ∀ e, C.lval e (C.test side (x,y) (G.l e)) =
      C.rval e (C.test side (x,y) (G.r e)) := fun e => sub_eq_zero.mp (congrFun hz e)
  have hy : y = 0 := by
    ext i
    have hi := C.sound _ hm i
    have rd : ∀ z, C.dst i (C.lift z (G.t i)) = z i :=
      fun z => (C.sound _ (C.matchEdge z) i).symm.trans (C.read z i)
    cases hs : side (G.s i) <;>
      simp [test,C.read,rd,sep i,hs,← intra] at hi <;> exact hi
  subst y
  suffices x = 0 by simp [this]
  apply C.zero_edges sep
  intro e
  have h := hm e
  have he := supply e
  have vanish (v : V) : (LinearMap.pi fun i => if G.s i = v then
      (proj (φ := fun _ : I => F) i).comp (LinearMap.snd F (I → F) (I → F)) else 0) (x,0) = 0 := by
    ext i
    by_cases h : G.s i = v <;> simp [h]
  cases hl : side (G.l e) <;> cases hr : side (G.r e) <;>
    simp [hl,hr,test,vanish,← C.matchEdge] at he h <;> first | exact h | exact h.symm

include C in
theorem intra_part [Fintype I] [Fintype E] (side : V → Bool)
    (supply : ∀ e, side (G.l e) ≠ side (G.r e))
    (intra : ∀ i, side (G.s i) = side (G.t i)) (sep : ∀ i, G.s i ≠ G.t i) :
    2 * card I ≤ card E := by
  simpa [finrank_prod,finrank_pi,two_mul] using
    LinearMap.finrank_le_finrank_of_injective (C.test_injective side supply intra sep)

end LinearND
end Ports
end RhoFloor.Track76
