module

public import RhoFloor.Frontier.Track99Periods
public import RhoFloor.Frontier.Track99Pinning
public import RhoFloor.Frontier.Track99Fourier

@[expose] public section
open Finset Module
namespace RhoFloor.Track99

variable {V : Type} [AddCommGroup V]

/-- Ternary closure describes a binary affine flat, allowing empty code fibers. -/
def flatCell (S : Set V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+y+z ∈ S

def affineCell (S : Set V) (A : V → ZMod 2) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, A (x+y+z) = A x + A y + A z

def wirePair (S : Set V) (A A' : V → ZMod 2) : Prop :=
  affineCell S A ∧ ∃ α, ∀ x ∈ S, A' x = A x + α

theorem wire_add (S : Set V) (A B C D : V → ZMod 2)
    (left : wirePair S A C) (right : wirePair S B D) :
    wirePair S (fun x => A x + B x) (fun x => C x + D x) := by
  obtain ⟨a,α,u⟩ := left
  obtain ⟨b,β,v⟩ := right
  constructor
  · intro x hx y hy z hz
    dsimp only
    rw [a x hx y hy z hz,b x hx y hy z hz]
    ring
  exact ⟨α+β,fun x hx => by dsimp only; rw [u x hx,v x hx]; ring⟩

theorem wire_input (S : Set V) [Module (ZMod 2) V] (L : Dual (ZMod 2) V)
    (b c : ZMod 2) : wirePair S (fun x => L x + b) (fun x => L x + c) := by
  constructor
  · intro x _ y _ z _
    dsimp only
    rw [map_add,map_add]
    have : b+b = 0 := CharTwo.add_self_eq_zero b
    calc
      _ = L x + L y + L z + b + (b+b) := by rw [this,add_zero]
      _ = _ := by ring
  exact ⟨c-b,fun _ _ => by dsimp only; ring⟩

theorem gate_split (S : Set V) (A B C D : V → ZMod 2) (flat : flatCell S)
    (left : wirePair S A C) (right : wirePair S B D) :
    ∃ q : V → ZMod 2, affineCell S q ∧ ∀ c : ZMod 2,
      let T := {x | x ∈ S ∧ q x = c}
      flatCell T ∧ wirePair T (fun x => A x * B x) (fun x => C x * D x) := by
  obtain ⟨a,α,u⟩ := left
  obtain ⟨b,β,v⟩ := right
  let q := fun x => query α β (A x) (B x)
  have lin : affineCell S q := by
    intro x hx y hy z hz
    unfold q query
    rw [a x hx y hy z hz,b x hx y hy z hz]
    split <;> ring
  refine ⟨q,lin,fun c => ?_⟩
  let T := {x | x ∈ S ∧ q x = c}
  have sub : flatCell T := by
    intro x hx y hy z hz
    refine ⟨flat x hx.1 y hy.1 z hz.1,?_⟩
    rw [lin x hx.1 y hy.1 z hz.1,hx.2,hy.2,hz.2,CharTwo.add_self_eq_zero,zero_add]
  obtain ⟨m,n,d,rule⟩ := paired_affine A B α β c
  refine ⟨sub,?_,d,?_⟩
  · intro x hx y hy z hz
    dsimp only
    rw [(rule _ (sub x hx y hy z hz).2).1,(rule x hx.2).1,(rule y hy.2).1,
      (rule z hz.2).1,a x hx.1 y hy.1 z hz.1,b x hx.1 y hy.1 z hz.1]
    ring
  · intro x hx
    dsimp only
    rw [u x hx.1,v x hx.1,(rule x hx.2).2.1,(rule x hx.2).1]

/-- The free wiring contract is local to the current flat. Inputs,
constants and additions preserve the invariant, allowing arbitrary fan-out. -/
def ready (A B C D : ℕ → V → ZMod 2) (n : ℕ) (S : Set V) : Prop :=
  ∀ i < n, wirePair S (fun x => A i x * B i x) (fun x => C i x * D i x)

theorem common_tree (s : ℕ) (A B C D : ℕ → V → ZMod 2)
    (wiring : ∀ i < s, ∀ S, flatCell S → ready A B C D i S →
      wirePair S (A i) (C i) ∧ wirePair S (B i) (D i)) :
    ∃ code : V → ℕ, (∀ x, code x < 2^s) ∧
      ∀ j, flatCell {x | code x = j} ∧ ready A B C D s {x | code x = j} := by
  induction s with
  | zero => exact ⟨fun _ => 0,by simp,fun j => ⟨fun _ h _ _ _ _ => h,fun i h => (Nat.not_lt_zero i h).elim⟩⟩
  | succ s ih =>
    obtain ⟨old,bound,cells⟩ := ih (fun i hi => wiring i (by omega))
    have split (j : ℕ) := gate_split _ _ _ _ _ (cells j).1
      (wiring s (by omega) _ (cells j).1 (cells j).2).1
      (wiring s (by omega) _ (cells j).1 (cells j).2).2
    choose q _ rule using split
    let code := fun x => 2 * old x + (q (old x) x).val
    have small (x : V) : (q (old x) x).val < 2 := ZMod.val_lt _
    refine ⟨code,?_,?_⟩
    · intro x
      unfold code
      rw [pow_succ]
      have := bound x
      have := small x
      omega
    intro j
    let bit := (j : ZMod 2)
    have eq : {x | code x = j} = {x | old x = j/2 ∧ q (j/2) x = bit} := by
      ext x
      simp only [Set.mem_ofPred_eq,code]
      have hx := small x
      have vb : bit.val = j % 2 := ZMod.val_natCast _ _
      constructor
      · intro h
        have e : old x = j/2 := by omega
        refine ⟨e,?_⟩
        rw [← e]
        exact ZMod.val_injective _ (by omega)
      rintro ⟨e,k⟩
      rw [e,k,vb]
      omega
    rw [eq]
    refine ⟨(rule (j/2) bit).1,?_⟩
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | h
    · exact (rule (j/2) bit).2
    obtain ⟨lin,a,offset⟩ := (cells (j/2)).2 i h
    exact ⟨fun x hx y hy z hz => lin x hx.1 y hy.1 z hz.1,
      a,fun x hx => offset x hx.1⟩

theorem joint_leaf_bound (n s : ℕ) (A B C D : ℕ → (Fin n → ZMod 2) → ZMod 2)
    (wiring : ∀ i < s, ∀ S, flatCell S → ready A B C D i S →
      wirePair S (A i) (C i) ∧ wirePair S (B i) (D i)) :
    ∃ code : (Fin n → ZMod 2) → ℕ, (univ.image code).card ≤ 2^(min s n) ∧
      ∀ j, flatCell {x | code x = j} ∧ ready A B C D s {x | code x = j} := by
  obtain ⟨code,bound,all⟩ := common_tree s A B C D wiring
  refine ⟨code,?_,all⟩
  have sub : univ.image code ⊆ range (2^s) := by
    intro j hj
    obtain ⟨x,_,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (bound x)
  rcases le_total s n with h | h
  · rw [min_eq_left h]
    simpa using card_le_card sub
  rw [min_eq_right h]
  exact card_image_le.trans (by simp [ZMod.card])

theorem tree_example (S : Set (ZMod 2)) :
    wirePair S (fun x => x) (fun x => x+1) ∧
    wirePair S (fun x => x+1) (fun x => x) := by
  have h := wire_input S (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2)
  exact ⟨by simpa using h 0 1,by simpa using h 1 0⟩

end RhoFloor.Track99
