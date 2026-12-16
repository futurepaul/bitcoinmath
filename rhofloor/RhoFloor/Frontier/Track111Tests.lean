module
public import RhoFloor.Frontier.Track111Mixed
public import RhoFloor.Frontier.Track111Menus

@[expose] public section
noncomputable section
namespace RhoFloor.Track111
open Finset Real Filter

/-- One request per desired restriction (with repetitions). A request
may instead forbid the image of a given projection menu. -/
theorem assemble_tests {I X : Type} [DecidableEq X] [Fintype I]
    (P R : I → Type) [∀ i, Fintype (P i)] [∀ i, Fintype (R i)]
    (addr : ∀ i, P i × R i → X) (axis : ∀ i, Function.Injective (addr i))
    (space : ∀ i, (∑ j, Fintype.card (R j)) < Fintype.card (P i))
    (requests : ∀ i, (R i → Bool) ⊕ Finset (R i → Bool))
    (room : ∀ i s, requests i = .inr s → s.card < 2^Fintype.card (R i)) :
    ∃ out : X → Bool, ∀ i, ∃ p : P i,
      (∀ t, requests i = .inl t → (fun r => out (addr i (p,r))) = t) ∧
      (∀ s, requests i = .inr s → (fun r => out (addr i (p,r))) ∉ s) := by
  classical
  have pick (i : I) : ∃ v : R i → Bool,
      (∀ t, requests i = .inl t → v = t) ∧ (∀ s, requests i = .inr s → v ∉ s) := by
    cases e : requests i with
    | inl t => exact ⟨t,by simp⟩
    | inr s =>
      obtain ⟨v,h⟩ := menu_hole s (by simpa [Fintype.card_fun] using room _ _ e)
      exact ⟨v,by simp [h]⟩
  choose v spec using pick
  obtain ⟨_,out,_,cover⟩ := disjoint_tests P R addr axis v univ (fun i _ => space i)
  refine ⟨out,fun i => ?_⟩
  obtain ⟨p,h⟩ := cover i (mem_univ i)
  refine ⟨p,?_⟩
  rw [show (fun r => out (addr i (p,r))) = v i from funext fun r => (h r).2]
  exact spec i

abbrev Word (j : ℕ) := (Fin j → Bool) → Bool

def afterPin {X : Type} (out : X → Bool) {j : ℕ} (subcube : (Fin j → Bool) → X) :
    Word j := fun y => out (subcube y)

abbrev SideCode (b : ℕ) := Option ((Fin b → Bool) × Bool) ⊕ Unit

/-- The restriction depends on the pinning only through the side values
and a unary output map. Constants can be encoded without the side values. -/
theorem side_decoder {X : Type} {j b : ℕ} (out : X → Bool)
    (pin : Word j → (Fin j → Bool) → X)
    (rich : ∀ t, afterPin out (pin t) = t)
    (localFn : (Fin b → Bool) → Word j)
    (cut : ∀ t, ∃ (s : Fin b → Bool) (post : Bool → Bool),
      afterPin out (pin t) = post ∘ localFn s) :
    ∃ decode : SideCode b → Word j, Function.Surjective decode := by
  let decode : SideCode b → Word j := fun c => match c with
    | .inr _ => fun _ => true
    | .inl none => fun _ => false
    | .inl (some (s,a)) => fun x => if localFn s x then !a else a
  refine ⟨decode,fun t => ?_⟩
  obtain ⟨s,post,h⟩ := cut t
  rw [rich] at h
  rw [h]
  cases e : post false <;> cases f : post true
  · refine ⟨.inl none,?_⟩
    funext x
    cases hx : localFn s x <;> simp [decode,hx,e,f]
  · refine ⟨.inl (some (s,false)),?_⟩
    funext x
    cases hx : localFn s x <;> simp [decode,hx,e,f]
  · refine ⟨.inl (some (s,true)),?_⟩
    funext x
    cases hx : localFn s x <;> simp [decode,hx,e,f]
  refine ⟨.inr (),?_⟩
  funext x
  cases hx : localFn s x <;> simp [decode,hx,e,f]

theorem one_bit_cut {X : Type} (wire : X → Bool) (out : X → Bool)
    (separates : ∀ a b, wire a = wire b → out a = out b) :
    ∃ post : Bool → Bool, out = post ∘ wire := by
  classical
  refine ⟨fun b => decide (∃ x, wire x = b ∧ out x),?_⟩
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply,decide_eq_true_eq]
  exact ⟨fun h => ⟨x,rfl,h⟩,fun ⟨y,e,p⟩ => (separates x y e.symm).trans p⟩

/-- Mixed lower bound in terms of the actual restrictions seen at cuts.
The incidence equalities express conservation on the trimmed graph. -/
theorem tested_mixed {X V : Type} [Fintype V] (out : X → Bool)
    (j f u c o : V → ℕ) {n s pins h k : ℕ}
    (live : ∀ i, 1 ≤ j i + u i)
    (sink : ∑ i, terminal (f i) = 1)
    (mark : ∑ i, j i = n + ∑ i, forward (j i) (f i))
    (wire : (∑ i, j i) + (∑ i, u i) = n + pins + ∑ i, f i)
    (charge : (∑ i, j i) + (∑ i, u i) + (∑ i, o i) = Fintype.card V + s)
    (carry : ∑ i, c i = ∑ i, credit (j i) (f i) (u i) (c i))
    (low : 2 ≤ h) (large : 5*k ≤ 2^h)
    (binary : ∀ i, 2 ≤ j i → o i = 0 →
      ∃ op : Fin 16, ∀ z : Fin 16, realizes op z.val)
    (menu : V → Finset (Word k))
    (testCube : V → (Fin k → Bool) → X)
    (test2 : ∀ i, afterPin out (testCube i) ∉ menu i)
    (project : ∀ i, 2 ≤ j i → k ≤ j i → afterPin out (testCube i) ∈ menu i)
    (test1 : ∀ i, 2 ≤ j i →
      ∃ pin : Word (min (j i) h) → (Fin (min (j i) h) → Bool) → X,
      (∀ t, afterPin out (pin t) = t) ∧
      ∃ localFn : (Fin (u i+c i+(j i-h)) → Bool) → Word (min (j i) h),
      ∀ t, ∃ (z : Fin (u i+c i+(j i-h)) → Bool) (post : Bool → Bool),
        afterPin out (pin t) = post ∘ localFn z) :
    3*s ≥ 5*n-5 := by
  apply mixed_lower_bound j f u c o live sink mark wire charge carry low large
  · intro i hj hz
    obtain ⟨op,e⟩ := binary i hj hz
    exact ⟨op,e 8,e 6⟩
  · intro i hj big
    exact test2 i (project i hj big)
  intro i hj
  obtain ⟨p,rich,l,hcut⟩ := test1 i hj
  obtain ⟨d,surj⟩ := side_decoder out p rich l hcut
  exact information_count (by simp [Word]) d surj

end RhoFloor.Track111
