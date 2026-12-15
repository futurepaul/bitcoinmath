module

public import RhoFloor.Frontier.Track76LinearCut
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace RhoFloor.Track85
open Track76 LinearMap Module Fintype

variable {V I E F : Type} {G : Ports V I E} {A : V → Type}
  [Field F] [∀ v, AddCommGroup (A v)] [∀ v, Module F (A v)]
  (C : G.LinearND A F)

/-- The joint image forgets invisible local coordinates, even if the
original state spaces are infinite dimensional. -/
def traceMap : C.W →ₗ[F] ((E ⊕ I) → F) :=
  LinearMap.pi fun j => Sum.elim
    (fun e => (C.lval e).comp ((proj (G.l e)).comp C.W.subtype))
    (fun i => (C.src i).comp ((proj (G.s i)).comp C.W.subtype)) j

abbrev Trace := LinearMap.range (traceMap C)

theorem realizes (x : Trace C) :
    ∃ a : ∀ v, A v, (∀ e, C.lval e (a (G.l e)) = C.rval e (a (G.r e))) ∧
    (∀ e, C.lval e (a (G.l e)) = x.val (.inl e)) ∧
    ∀ i, C.src i (a (G.s i)) = x.val (.inr i) := by
  obtain ⟨a,ha⟩ := x.property
  refine ⟨a.val, fun e => sub_eq_zero.mp (congrFun (LinearMap.mem_ker.mp a.property) e),
    fun e => congrFun ha (.inl e), fun i => congrFun ha (.inr i)⟩

theorem trace_cut (x : Trace C) (s : V → Bool)
    (zero : ∀ e, s (G.l e) ≠ s (G.r e) → x.val (.inl e) = 0)
    (i : I) (hi : s (G.s i) ≠ s (G.t i)) : x.val (.inr i) = 0 := by
  obtain ⟨a,ha,he,hd⟩ := realizes C x
  rw [← hd]
  have h := C.asRelation.hybrid s a 0 ha (fun e => by simp [Ports.LinearND.asRelation])
    (fun e h => by simpa [Ports.LinearND.asRelation] using (he e).trans (zero e h)) i hi
  simpa [Ports.LinearND.asRelation] using h

def view (p : E → Prop) : Trace C →ₗ[F] (E → F) := by
  classical
  exact LinearMap.pi fun e => if p e then (proj (.inl e)).comp (Trace C).subtype else 0

theorem view_at {p : E → Prop} (x : Trace C) {e : E} (h : p e) :
    view C p x e = x.val (.inl e) := by simp [view,h]

variable {K : Type} (g : V → K)

variable (keep : E → Prop)

def touch (G : Ports V I E) (g : V → K) (keep : E → Prop) (k : K) (e : E) : Prop :=
  keep e ∧ (g (G.l e) = k ∨ g (G.r e) = k)

abbrev LocalView (k : K) := LinearMap.range (view C (touch G g keep k))

def pack : Trace C →ₗ[F] (∀ k, LocalView C g keep k) :=
  LinearMap.pi fun k => (view C (touch G g keep k)).rangeRestrict

abbrev Boundary (G : Ports V I E) (g : V → K) := {e // g (G.l e) ≠ g (G.r e)}

def defect : (∀ k, LocalView C g keep k) →ₗ[F] (Boundary G g → F) :=
  LinearMap.pi fun e =>
    (proj e.val).comp ((LocalView C g keep (g (G.l e.val))).subtype.comp (proj _)) -
    (proj e.val).comp ((LocalView C g keep (g (G.r e.val))).subtype.comp (proj _))

theorem splice (vis : ∀ e, g (G.l e) ≠ g (G.r e) → keep e) : LinearMap.ker (defect C g keep) = LinearMap.range (pack C g keep) := by
  classical
  ext y
  constructor
  · intro hy
    choose x hx using fun k => (y k).property
    choose a ha he hd using fun k => realizes C (x k)
    have edge (e : E) :
        (x (g (G.l e))).val (.inl e) = (x (g (G.r e))).val (.inl e) := by
      by_cases h : g (G.l e) = g (G.r e)
      · rw [h]
      have ht : (y (g (G.l e))).val e = (y (g (G.r e))).val e :=
        sub_eq_zero.mp (congrFun (LinearMap.mem_ker.mp hy) ⟨e,h⟩)
      rwa [← hx, ← hx, view_at C _ (show touch G g keep (g (G.l e)) e from ⟨vis e h,Or.inl rfl⟩), view_at C _ (show touch G g keep (g (G.r e)) e from ⟨vis e h,Or.inr rfl⟩)] at ht
    let b := fun v => a (g v) v
    have hb : b ∈ C.W := by
      apply LinearMap.mem_ker.mpr
      funext e
      exact sub_eq_zero.mpr ((he _ e).trans ((edge e).trans
        ((he _ e).symm.trans (ha _ e))))
    refine ⟨(traceMap C).rangeRestrict ⟨b,hb⟩, ?_⟩
    funext k
    apply Subtype.ext
    rw [← hx]
    change view C (touch G g keep k) _ = _
    funext e
    by_cases h : touch G g keep k e
    · rw [view_at _ _ h, view_at _ _ h]
      change C.lval e (a (g (G.l e)) (G.l e)) = _
      rw [he]
      rcases h.2 with h|h
      · rw [h]
      rw [edge,h]
    simp [view,h]
  · rintro ⟨x,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext e
    apply sub_eq_zero.mpr
    change view C (touch G g keep (g (G.l e.val))) x e.val =
      view C (touch G g keep (g (G.r e.val))) x e.val
    rw [view_at C _ (show touch G g keep (g (G.l e.val)) e.val from ⟨vis _ e.property,Or.inl rfl⟩), view_at C _ (show touch G g keep (g (G.r e.val)) e.val from ⟨vis _ e.property,Or.inr rfl⟩)]

variable [Fintype E] [Fintype I] [Fintype K] [DecidableEq K]

theorem selected_vgrn (vis : ∀ e, g (G.l e) ≠ g (G.r e) → keep e) :
    (∑ k, finrank F (LocalView C g keep k)) ≤
      finrank F (pack C g keep).range + card (Boundary G g) := by
  have hr := (defect C g keep).finrank_range_add_finrank_ker
  rw [splice C g keep vis, finrank_pi_fintype] at hr
  have h := (defect C g keep).range.finrank_le
  rw [finrank_pi] at h
  omega

theorem cluster_vgrn :
    (∑ k, finrank F (LocalView C g (fun _ => True) k)) ≤
      finrank F (Trace C) + card (Boundary G g) :=
  (selected_vgrn C g (fun _ => True) (fun _ _ => trivial)).trans
    (Nat.add_le_add_right (pack C g (fun _ => True)).finrank_range_le _)

theorem cluster_states [FiniteDimensional F C.W] :
    (∑ k, finrank F (LocalView C g (fun _ => True) k)) ≤
      finrank F C.W + card (Boundary G g) :=
  (cluster_vgrn C g).trans (Nat.add_le_add_right (traceMap C).finrank_range_le _)

end RhoFloor.Track85
