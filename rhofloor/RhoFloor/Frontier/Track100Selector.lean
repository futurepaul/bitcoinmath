module

public import RhoFloor.Frontier.Track100ShortKey

@[expose] public section
noncomputable section
open Finset Module
namespace RhoFloor.Track100

variable {I A B K D : Type}

/-- One failed query gives a hole by projecting the missing layer
output to one of its child pairs or to the missing stretch-one word. -/
def backSearch (X : ℕ → Type) (search : ∀ j, X (j+1) → Option (X j))
    (project : ∀ j, X (j+1) → B) : ∀ j, X j → X 0 ⊕ B
  := Nat.rec (motive := fun j => X j → X 0 ⊕ B) Sum.inl
    fun j prev y => (search j y).elim (.inr (project j y)) prev

theorem backSearch_correct (C : A → B) (X : ℕ → Type) (search : ∀ j, X (j+1) → Option (X j))
    (project : ∀ j, X (j+1) → B) (expand : ∀ j, X 0 → X j)
    (root : ∀ x, expand 0 x = x)
    (lift : ∀ j y x, search j y = some x → ∀ z, expand j z = x → expand (j+1) z = y)
    (fail : ∀ j y, search j y = none → ∀ x, C x ≠ project j y)
    (n : ℕ) (y : X n) :
    (backSearch X search project n y).elim (fun z => expand n z = y) (fun w => ∀ x, C x ≠ w) := by
  induction n with
  | zero => exact root _
  | succ j ih =>
    change ((search j y).elim (.inr (project j y)) (backSearch X search project j)).elim _ _
    cases h : search j y with
    | none => exact fail _ _ h
    | some x =>
      have e := ih x
      simp only [Option.elim_some]
      cases r : backSearch X search project j x with
      | inl z => rw [r] at e; exact lift j y x h z e
      | inr w => rw [r] at e; exact e

/-- Algorithm classes enter only through closure under the two specified
maps. The reverse map actually runs the supplied preimage searches. -/
theorem selector_equivalence (C : I → A → B) (decoder : I → D → K)
    (good : I → K → Prop) (idx : I → I) (pack : I → B → K)
    (compile : ∀ i y, pack i y ∈ Set.range (decoder i) → y ∈ Set.range (C (idx i)))
    (cover : ∀ i k, ¬good i k → k ∈ Set.range (decoder i))
    (X : I → ℕ → Type) (depth : I → ℕ)
    (expand : ∀ i j, X i 0 → X i j) (target : ∀ i, K → X i (depth i))
    (hard : ∀ i k, good i k → ∀ x, expand i (depth i) x ≠ target i k)
    (search : ∀ i j, X i (j+1) → Option (X i j)) (project : ∀ i j, X i (j+1) → B)
    (root : ∀ i x, expand i 0 x = x)
    (lift : ∀ i j y x, search i j y = some x → ∀ z, expand i j z = x → expand i (j+1) z = y)
    (fail : ∀ i j y, search i j y = none → ∀ x, C i x ≠ project i j y)
    (fallback : B) (holes : (I → B) → Prop) (keys : (I → K) → Prop)
    (forward : ∀ f, holes f → keys (fun i => pack i (f (idx i))))
    (backward : ∀ g, keys g → holes (fun i =>
      (backSearch (X i) (search i) (project i) (depth i) (target i (g i))).elim (fun _ => fallback) id)) :
    (∃ f, holes f ∧ ∀ i, f i ∉ Set.range (C i)) ↔ (∃ g, keys g ∧ ∀ i, good i (g i)) := by
  constructor
  · rintro ⟨f,h,ok⟩
    refine ⟨_,forward f h,fun i => ?_⟩
    by_contra hn
    exact ok _ (compile _ _ (cover _ _ hn))
  rintro ⟨g,h,ok⟩
  refine ⟨_,backward g h,fun i => ?_⟩
  have e := backSearch_correct (C i) _ _ _ _ (root i) (lift i) (fail i) (depth i) (target i (g i))
  cases eq : backSearch (X i) (search i) (project i) (depth i) (target i (g i)) with
  | inl z => rw [eq] at e; exact (hard i _ (ok i) z e).elim
  | inr w => rw [eq] at e; exact fun ⟨x,hx⟩ => e x hx


theorem selector_instance :
    let C := fun (_ : Unit) (_ : Bool) => false
    let good := fun (_ : Unit) (y : Bool) => y = true
    (∃ f : Unit → Bool, True ∧ ∀ i, f i ∉ Set.range (C i)) ↔ (∃ g : Unit → Bool, True ∧ ∀ i, good i (g i)) := by
  intro C good
  let X := fun (_ : Unit) (_ : ℕ) => Bool
  let expand := fun (_ : Unit) (j : ℕ) (x : Bool) => if j = 0 then x else false
  let search := fun (_ : Unit) (_ : ℕ) (y : Bool) => if y then (none : Option Bool) else some false
  refine selector_equivalence C C good id (fun _ => id) (by simp) (by simp [C,good])
    X (fun _ => 1) expand (fun _ => id) (by simp [good,expand]) search (fun _ _ => id)
    (by simp [expand]) ?_ (by simp [search,C]) false (fun _ => True) (fun _ => True)
    (by simp) (by simp)
  intro i j y x h z _
  cases y <;> simp_all [expand,search]

end RhoFloor.Track100
