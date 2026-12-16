module

public import RhoFloor.Frontier.Track88Transfer
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section
noncomputable section
namespace RhoFloor.Track95
open RhoFloor.Track74 RhoFloor.Track88 Finset
open scoped BigOperators

variable {I : Type} [DecidableEq I]

/-- None is the scratch slot on the left and the constant source on the right. -/
abbrev Wiring (I : Type) := Option I → Option I × F

def pad (q : I → Option I × F) : Wiring I
  | none => (none,0)
  | some i => q i

def layout (σ : Equiv.Perm I) := pad fun i => (some (σ i),0)

def Step (p q : Wiring I) :=
  ∃ i a, q = Function.update p i a ∧ (a.1 = none ∨ ∃ j, (p j).1 = a.1)

def Route (p : Wiring I) (n : ℕ) : Wiring I → Prop :=
  Nat.rec (motive := fun _ => Wiring I → Prop) (fun q => q = p)
    (fun _ prior q => ∃ r, prior r ∧ Step r q) n

private theorem exchange (σ : Equiv.Perm I) (i j : I) (p : Wiring I) (k : ℕ)
    (h : Route p k (layout σ)) :
    Route p (k+4) (layout ((Equiv.swap i j).trans σ)) := by
  let a := Function.update (layout σ) none (some (σ i),0)
  let b := Function.update a (some i) (some (σ j),0)
  let c := Function.update b (some j) (some (σ i),0)
  refine ⟨c,⟨b,⟨a,⟨_,h,none,_,rfl,Or.inr ⟨some i,rfl⟩⟩,some i,_,rfl,
    Or.inr ⟨some j,?_⟩⟩,some j,_,rfl,Or.inr ⟨none,?_⟩⟩,none,(none,0),?_,Or.inl rfl⟩
  · simp [a,layout,pad]
  · simp [b,a]
  funext t
  cases t with
  | none => simp [layout,pad]
  | some l =>
    by_cases hj : l = j
    · subst l; simp [c,layout,pad]
    by_cases hi : l = i
    · subst l; simp [c,b,layout,pad,hj]
    simp [c,b,a,layout,pad,hj,hi,Equiv.swap_apply_of_ne_of_ne hi hj]

theorem permutation_route [Fintype I] (σ : Equiv.Perm I) :
    Route (layout (Equiv.refl I)) (4*Fintype.card I) (layout σ) := by
  have aux (s : Finset I) : ∃ τ : Equiv.Perm I, (∀ i ∈ s, τ i = σ i) ∧
      Route (layout (Equiv.refl I)) (4*s.card) (layout τ) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨Equiv.refl I,by simp,by simp [Route]⟩
    | @insert i s hi ih =>
      obtain ⟨τ,ht,hp⟩ := ih
      let j := τ.symm (σ i)
      refine ⟨(Equiv.swap i j).trans τ,?_,?_⟩
      · intro l hl
        rcases mem_insert.mp hl with rfl|hl
        · simp [j]
        have ha : l ≠ i := by rintro rfl; contradiction
        have hb : l ≠ j := fun e => ha (σ.injective (by rw [← ht l hl,e]; simp [j]))
        simp [Equiv.swap_apply_of_ne_of_ne ha hb,ht l hl]
      rw [card_insert_of_notMem hi,mul_add,mul_one]
      exact exchange τ i j _ _ hp
  obtain ⟨τ,ht,hp⟩ := aux univ
  rwa [show τ = σ from Equiv.ext fun i => ht i (mem_univ i),card_univ] at hp

theorem signed_projection_route [Fintype I] (q : I → Option I × F) :
    Route (layout (Equiv.refl I)) (5*Fintype.card I+1) (pad q) := by
  classical
  let U := {j : I // ∃ i, (q i).1 = some j}
  let r : U → I := fun j => j.property.choose
  have hr (j : U) : (q (r j)).1 = some j.val := j.property.choose_spec
  have hin : Function.Injective r := fun i j e =>
    Subtype.ext (Option.some.inj (by rw [← hr,← hr,e]))
  obtain ⟨σ,hs⟩ := Equiv.Perm.exists_extending_pair r Subtype.val hin Subtype.val_injective
  let w (s : Finset I) := pad fun i => if i ∈ s then q i else (some (σ i),0)
  have aux (s : Finset I) :
      Route (layout (Equiv.refl I)) (4*Fintype.card I+s.card) (w s) := by
    induction s using Finset.induction_on with
    | empty => simpa [w,layout] using permutation_route σ
    | @insert i s hi ih =>
      rw [card_insert_of_notMem hi,← add_assoc]
      refine ⟨_,ih,some i,q i,?_,?_⟩
      · funext t
        cases t with
        | none => simp [w,pad]
        | some l =>
          by_cases h : l = i <;> simp [w,pad,h]
      cases e : (q i).1 with
      | none => exact .inl rfl
      | some j =>
        let a : U := ⟨j,i,e⟩
        refine .inr ⟨some (r a),?_⟩
        by_cases h : r a ∈ s <;> simp [w,pad,h,hr,hs,a]
  have hp := aux univ
  rw [card_univ,show 4*Fintype.card I+Fintype.card I = 5*Fintype.card I by omega,
    show w univ = pad q by simp [w]] at hp
  exact ⟨_,hp,none,(none,0),by rw [← show pad q none = (none,0) by rfl,
    Function.update_eq_self],Or.inl rfl⟩

def readWire (x : I → F) (a : Option I × F) : F := a.1.elim 0 x + a.2

theorem conditional_shift {p q : Wiring I} (h : Step p q) :
    ∃ (i : Option I) (S : Finset I), S.card ≤ 2 ∧
      ∀ x : I → F, ∃ δ : Option I → F, (∀ j, j ≠ i → δ j = 0) ∧
        ∀ y : I → F, (∀ j ∈ S, y j = x j) →
          readWire y ∘ q = (readWire y ∘ p) + δ := by
  obtain ⟨i,a,rfl,_⟩ := h
  let S := [a.1,(p i).1].filterMap id
  refine ⟨i,S.toFinset,le_trans (List.toFinset_card_le S) (List.length_filterMap_le id [a.1,(p i).1]),
    fun x => ⟨Pi.single i (readWire x a + readWire x (p i)),fun j hj =>
      Pi.single_eq_of_ne hj _,?_⟩⟩
  intro y hy
  have same (b : Option I × F) (hb : b = a ∨ b = p i) : readWire y b = readWire x b := by
    unfold readWire
    cases e : b.1 with
    | none => rfl
    | some j =>
      have hj : j ∈ S.toFinset := by
        rcases hb with rfl|rfl <;> simp [S,List.mem_filterMap,e]
      simp [hy j hj]
  funext j
  by_cases e : j = i
  · subst j
    simp only [Function.comp_apply,Function.update_self,Pi.add_apply,Pi.single_eq_same,
      same a (.inl rfl),same (p i) (.inr rfl)]
    exact (show ∀ x y : F, x = y + (x+y) by decide) _ _
  simp [e,Pi.single_eq_of_ne]

end RhoFloor.Track95
