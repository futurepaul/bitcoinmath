module
public import RhoFloor.Frontier.Track107Forest

@[expose] public section
noncomputable section
namespace RhoFloor.Track107
open Finset Module Track104
open scoped Classical

variable {X V : Type} {m k : ℕ}

def side (b : Bool) (i : ℕ) := decide (i%2 = if b then 0 else 1)

def afterEdge (i : Fin k) : Fin k := if h : i.val+1 < k then ⟨i.val+1,h⟩ else ⟨0,by omega⟩

def port (b : Bool) (fit : m ≤ k) (a : Fin m × Bool) : Fin k × Bool :=
  let i := a.1.castLE fit
  (if a.2 then afterEdge i else i,side b i.val)

theorem port_injective (b : Bool) (fit : m ≤ k) (wrap : m = k → k%2 = 0) :
    Function.Injective (port b fit) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ eq
  obtain ⟨h,e⟩ := Prod.mk.inj eq
  have pos := congrArg Fin.val h
  have parity : i.val%2 = j.val%2 := by
    change side b i.val = side b j.val at e
    unfold side at e
    cases b <;> simp only [↓reduceIte,decide_eq_decide,Bool.false_eq_true] at e <;> omega
  change (if u then afterEdge (i.castLE fit) else i.castLE fit).val =
    (if v then afterEdge (j.castLE fit) else j.castLE fit).val at pos
  cases u <;> cases v <;>
    simp only [↓reduceIte,Bool.false_eq_true,afterEdge,Fin.val_castLE] at pos <;>
    (try split_ifs at pos) <;> (try dsimp at pos) <;> simp <;> omega

variable [DecidableEq X]

def cycleSet (h : X → Bool → V) (C : Finset X) :=
  ∃ k ≥ 2, k%2 = 0 ∧ ∃ (b : Bool) (e : Fin k ↪ X), C = univ.image e ∧
    ∀ i, h (e i) (side b i.val) = h (e (afterEdge i)) (side b i.val)

-- Follow alternating exits in a leafless set. Stop at the first repeated
-- edge. In the odd case remove the repeated edge and join at its common end.
theorem cycle_extract (h : X → Bool → V) (S : Finset X) (bad : ¬forest h S) :
    ∃ C ⊆ S, cycleSet h C := by
  unfold forest at bad
  push Not at bad
  obtain ⟨E,sub,⟨a,ha⟩,move⟩ := bad
  have walk (i : ↥E) (n : ℕ) :
      ∃ j : ↥E, j ≠ i ∧ h j (decide (n%2=0)) = h i (decide (n%2=0)) := by
    obtain ⟨j,hj,ne,eq⟩ := move i i.property (decide (n%2=0))
    exact ⟨⟨j,hj⟩,fun t => ne (congrArg Subtype.val t),eq⟩
  choose advance spec using walk
  let e : ℕ → ↥E := Nat.rec (motive := fun _ => ↥E) ⟨a,ha⟩ (fun i x => advance x i)
  have step (i : ℕ) : e (i+1) ≠ e i ∧
      h (e i).val (decide (i%2=0)) = h (e (i+1)).val (decide (i%2=0)) :=
    ⟨(spec (e i) i).1,(spec (e i) i).2.symm⟩
  have repeatEdge : ∃ j : ℕ, ∃ i : ℕ, i < j ∧ e i = e j := by
    obtain ⟨x,y,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (#E+1) => e i.val) (by simp)
    rcases lt_or_gt_of_ne ne with h'|h'
    · exact ⟨_,_,h',eq⟩
    exact ⟨_,_,h',eq.symm⟩
  let P (n : ℕ) := ∃ i < n, e i = e n
  let : DecidablePred P := Classical.decPred _
  let j : ℕ := Nat.find (p := P) repeatEdge
  obtain ⟨i,lt,eq⟩ := (show ∃ i < j, e i = e j from Nat.find_spec (p := P) repeatEdge)
  have far : i+1 < j := by
    by_contra! h'
    have : j = i+1 := by omega
    exact (step i).1 (by rw [← this,eq])
  have distinct (u v : ℕ) (hu : u < j) (hv : v < j) (same : e u = e v) : u = v := by
    rcases lt_trichotomy u v with h'|h'|h'
    · exact (Nat.find_min (p := P) repeatEdge hv ⟨u,h',same⟩).elim
    · exact h'
    exact (Nat.find_min (p := P) repeatEdge hu ⟨v,h',same.symm⟩).elim
  have start : ∃ r, r+2 ≤ j ∧ (j-r)%2 = 0 ∧
      h (e (j-1)).val (decide ((j-1)%2=0)) = h (e r).val (decide ((j-1)%2=0)) := by
    have last := (step (j-1)).2
    rw [Nat.sub_add_cancel (by omega),← eq] at last
    by_cases even : (j-i)%2 = 0
    · exact ⟨i,by omega,even,last⟩
    refine ⟨i+1,by omega,by omega,last.trans ?_⟩
    rw [show (j-1)%2 = i%2 by omega]
    exact (step i).2
  obtain ⟨r,gap,even,close⟩ := start
  let run : Fin (j-r) ↪ X := ⟨fun u => (e (r+u.val)).val,by
    intro u v same
    have rel := distinct (r+u.val) (r+v.val) (by omega) (by omega) (Subtype.ext same)
    exact Fin.ext (by omega)⟩
  refine ⟨univ.image run,?_,j-r,by omega,even,decide (r%2=0),run,rfl,?_⟩
  · intro x hx
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    exact sub (e _).property
  intro u
  have color : side (decide (r%2=0)) u.val = decide ((r+u.val)%2=0) := by
    unfold side
    split <;> simp_all only [decide_eq_true_eq,decide_eq_decide] <;> omega
  rw [color]
  unfold afterEdge
  split
  · exact (step (r+u.val)).2
  rename_i last
  change h (e (r+u.val)).val _ = h (e (r+0)).val _
  rw [show r+u.val = j-1 by omega,add_zero]
  exact close

end RhoFloor.Track107
