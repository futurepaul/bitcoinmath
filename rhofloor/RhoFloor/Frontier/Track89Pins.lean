module

public import RhoFloor.Frontier.Track89Plane

@[expose] public section
namespace RhoFloor.Track89
open Finset
open scoped LinearAlgebra.Projectivization
noncomputable section

variable {A B : Type}

abbrev TwinWord (A B : Type) := Finset ((A × B) × Bool)

def syndrome (W : TwinWord A B) : Finset (A × B) := by
  classical
  exact (W.image Prod.fst).filter fun e => ((e,true) ∈ W) ≠ ((e,false) ∈ W)

def targetBit (W : TwinWord A B) (e : A × B) (b : Bool) : Bit := by
  classical
  exact if (e,b) ∈ W then 1 else 0

def fullTwinHit (R : A → B → Prop) (W : TwinWord A B) := ∃ (u : A → TwinColor)
    (v : B → TwinColor) (p : A × B → Bit), ∀ x y, R x y →
    (u x).1*(v y).1+p (x,y) = targetBit W (x,y) true ∧
    (u x).2*(v y).2+p (x,y) = targetBit W (x,y) false

theorem syndrome_eval (W : TwinWord A B) (e : A × B) :
    e ∈ syndrome W ↔ targetBit W e true + targetBit W e false = 1 := by
  classical
  have ht : (e,true) ∈ W → e ∈ W.image Prod.fst := fun h => mem_image_of_mem _ h
  have hf : (e,false) ∈ W → e ∈ W.image Prod.fst := fun h => mem_image_of_mem _ h
  by_cases h : (e,true) ∈ W <;> by_cases g : (e,false) ∈ W <;>
    simp [syndrome,targetBit,h,g,CharTwo.add_self_eq_zero]

theorem pin_equivalence (R : A → B → Prop) (W : TwinWord A B) :
    fullTwinHit R W ↔ twinHit R (syndrome W) := by
  constructor
  · rintro ⟨u,v,p,h⟩
    refine ⟨u,v,fun x y hr => ?_⟩
    obtain ⟨h₁,h₂⟩ := h x y hr
    rw [syndrome_eval,← h₁,← h₂,add_add_add_comm,CharTwo.add_self_eq_zero,add_zero]
    rfl
  rintro ⟨u,v,h⟩
  refine ⟨u,v,fun e => targetBit W e true - (u e.1).1*(v e.2).1,fun x y hr => ?_⟩
  have e := h x y hr
  rw [syndrome_eval] at e
  have eq : ∀ a b c d : Bit, (a+b = 1 ↔ c+d = 1) → a+(c-a) = c ∧ b+(c-a) = d := by decide
  exact eq _ _ _ _ e

def twinWeights (R : A → B → Prop) : Set ℕ :=
  {w | ∃ W : TwinWord A B, W.card = w ∧ (∀ z ∈ W, R z.1.1 z.1.2) ∧ ¬fullTwinHit R W}

theorem weight_transfer (R : A → B → Prop) (h : IsLeast (missedWeights R) 5) :
    IsLeast (twinWeights R) 5 := by
  classical
  constructor
  · obtain ⟨P,hc,hr,hn⟩ := h.1
    let W := P.image (fun e => (e,true))
    have he : syndrome W = P := by
      ext z
      rw [syndrome_eval]
      simp [targetBit,W]
    refine ⟨W,?_,?_,?_⟩
    · rwa [show W.card = P.card by
        exact card_image_of_injective _ (fun _ _ e => (Prod.mk.inj e).1)]
    · intro z hz
      obtain ⟨e,he',rfl⟩ := mem_image.mp hz
      exact hr e he'
    rw [pin_equivalence,he]
    exact hn
  rintro w ⟨W,rfl,hr,hn⟩
  have hs : ∀ z ∈ syndrome W, R z.1 z.2 := by
    intro z hz
    obtain ⟨e,he,rfl⟩ := mem_image.mp (mem_filter.mp hz).1
    exact hr _ he
  rw [pin_equivalence] at hn
  exact le_trans (h.2 (show (syndrome W).card ∈ missedWeights R from ⟨_,rfl,hs,hn⟩))
    ((card_filter_le _ _).trans card_image_le)

theorem twin_projective_weight (K : Type) [Field K] [Finite K] :
    IsLeast (twinWeights (fun (a b : ℙ K (Fin 3 → K)) => a ∈ b)) 5 :=
  weight_transfer _ (projective_minimum K)
