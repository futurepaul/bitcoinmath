module

public import RhoFloor.Frontier.Track85Cluster

@[expose] public section
noncomputable section
namespace RhoFloor.Track85
open Track76 LinearMap Module

variable {V I E F : Type} {G : Ports V I E} {A : V → Type}
  [Field F] [∀ v, AddCommGroup (A v)] [∀ v, Module F (A v)]
  (C : G.LinearND A F) {K J : Type} (g : V → K) (keep : E → Prop)

/-- A group of crossing slots, for example all copies of one edge.
A group may have either orientation but must join the same two clusters. -/
def bundle (part : Boundary G g → J) (j : J) : Trace C →ₗ[F]
    ({e : Boundary G g // part e = j} → F) :=
  LinearMap.pi fun e => (proj (.inl e.val.val)).comp (Trace C).subtype

def distribute : (K → Trace C) →ₗ[F] (∀ k, LocalView C g keep k) :=
  LinearMap.pi fun k => (view C (touch G g keep k)).rangeRestrict.comp (proj k)

def discrepancy (part : Boundary G g → J) (l r : J → K) :
    (K → Trace C) →ₗ[F] (∀ j, (bundle C g part j).range) :=
  LinearMap.pi fun j => (bundle C g part j).rangeRestrict.comp ((proj (l j) : (K → Trace C) →ₗ[F] Trace C) - proj (r j))

variable (part : Boundary G g → J) (l r : J → K)
  (vis : ∀ e, g (G.l e) ≠ g (G.r e) → keep e)
  (aligned : ∀ e : Boundary G g,
    (g (G.l e.val) = l (part e) ∧ g (G.r e.val) = r (part e)) ∨
    (g (G.l e.val) = r (part e) ∧ g (G.r e.val) = l (part e)))

include vis aligned in
theorem disagreement_kernel :
    ker (discrepancy C g part l r) = ker ((defect C g keep).comp (distribute C g keep)) := by
  have h (x : K → Trace C) (e : Boundary G g) :
      (defect C g keep (distribute C g keep x)) e = 0 ↔
        (x (l (part e))).val (.inl e.val) = (x (r (part e))).val (.inl e.val) := by
    change view C (touch G g keep (g (G.l e.val))) (x (g (G.l e.val))) e.val -
      view C (touch G g keep (g (G.r e.val))) (x (g (G.r e.val))) e.val = 0 ↔ _
    rw [view_at C _ (show touch G g keep (g (G.l e.val)) e.val from
        ⟨vis _ e.property, Or.inl rfl⟩),view_at C _ (show touch G g keep (g (G.r e.val)) e.val from
        ⟨vis _ e.property, Or.inr rfl⟩),sub_eq_zero]
    rcases aligned e with ⟨a,b⟩|⟨a,b⟩
    · rw [a,b]
    rw [a,b,eq_comm]
  ext x
  rw [mem_ker,mem_ker,comp_apply]
  constructor
  · intro hx
    funext e
    exact (h x e).mpr (sub_eq_zero.mp (congrFun (congrArg Subtype.val
      (congrFun hx (part e))) ⟨e,rfl⟩))
  intro hx
  funext j
  apply Subtype.ext
  funext ⟨e,he⟩
  subst j
  exact sub_eq_zero.mpr ((h x e).mp (congrFun hx e))

variable [Fintype K] [Fintype E] [Fintype I]

include vis aligned in
theorem bundle_identity :
    (∑ k, finrank F (LocalView C g keep k)) = finrank F (pack C g keep).range +
      finrank F (discrepancy C g part l r).range := by
  have onto : Function.Surjective (distribute C g keep) := by
    intro y
    choose x hx using fun k => (y k).property
    exact ⟨x,funext fun k => Subtype.ext (hx k)⟩
  have a := (discrepancy C g part l r).finrank_range_add_finrank_ker
  have b := ((defect C g keep).comp (distribute C g keep)).finrank_range_add_finrank_ker
  have d := (defect C g keep).finrank_range_add_finrank_ker
  rw [disagreement_kernel C g keep part l r vis aligned] at a
  rw [range_comp_of_range_eq_top _ (range_eq_top.mpr onto)] at b
  classical
  rw [splice C g keep vis,finrank_pi_fintype] at d
  omega

include vis aligned in
theorem bundle_bound [Fintype J] [DecidableEq J] :
    (∑ k, finrank F (LocalView C g keep k)) ≤ finrank F (pack C g keep).range +
      ∑ j, finrank F (bundle C g part j).range := by
  rw [bundle_identity C g keep part l r vis aligned]
  have h := (discrepancy C g part l r).range.finrank_le
  rw [finrank_pi_fintype] at h
  exact Nat.add_le_add_left h _

theorem cut_markov (s : V → Bool) (seen : ∀ e, s (G.l e) ≠ s (G.r e) → keep e) :
    (∑ k, finrank F (LocalView C s keep k)) = finrank F (pack C s keep).range +
      finrank F (bundle C s (fun _ => ()) ()).range := by
  have align (e : Boundary G s) :
      (s (G.l e.val) = true ∧ s (G.r e.val) = false) ∨
      (s (G.l e.val) = false ∧ s (G.r e.val) = true) := by
    have := e.property
    grind
  rw [bundle_identity C s keep (fun _ => ()) (fun _ => true) (fun _ => false) seen align]
  have onto : Function.Surjective (discrepancy C s (fun _ => ()) (fun _ => true) (fun _ => false)) := by
    intro y
    obtain ⟨x,hx⟩ := (y ()).property
    refine ⟨fun b => if b then x else 0,?_⟩
    funext j
    apply Subtype.ext
    change bundle C s (fun _ => ()) () (x-0) = _
    rw [sub_zero]
    exact hx
  rw [range_eq_top.mpr onto,finrank_top,finrank_pi_fintype]
  simp

omit [Fintype K] [Fintype E] [Fintype I] in
theorem full_rank (sep : ∀ i, G.s i ≠ G.t i) :
    finrank F (pack C g (fun _ => True)).range = finrank F (Trace C) := by
  classical
  apply LinearMap.finrank_range_of_inj
  rw [← ker_eq_bot,ker_eq_bot']
  intro x hx
  have he (e : E) : x.val (.inl e) = 0 := by
    have h := congrFun (congrArg Subtype.val (congrFun hx (g (G.l e)))) e
    exact (view_at C x (show touch G g (fun _ => True) (g (G.l e)) e from
      ⟨trivial,Or.inl rfl⟩)).symm.trans h
  apply Subtype.ext
  funext u
  rcases u with e|i
  · exact he e
  exact trace_cut C x (fun v => decide (v = G.t i)) (fun e _ => he e) i (by simp [sep i])

end RhoFloor.Track85
