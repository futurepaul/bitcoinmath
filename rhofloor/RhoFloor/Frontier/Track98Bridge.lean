module

public import RhoFloor.Frontier.Track98Selection
public import RhoFloor.Frontier.Track98Codec
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section
noncomputable section
namespace RhoFloor.Track98
open Track67 Finset Module Equiv Polynomial
open scoped Classical

theorem projected_interpolation {K Y I : Type} [Field K] [Fintype I]
    (nodes : I ↪ K) (project : K → Y) (onto : Function.Surjective project)
    (target : I → Y) :
    ∃ p : K[X], p.degree < Fintype.card I ∧ ∀ i, project (p.eval (nodes i)) = target i := by
  choose values e using fun i => onto (target i)
  refine ⟨Lagrange.interpolate univ nodes values,?_,fun i => ?_⟩
  · rw [← card_univ]
    exact Lagrange.degree_interpolate_lt values nodes.injective.injOn
  rw [Lagrange.eval_interpolate_at_node values nodes.injective.injOn (mem_univ _)]
  exact e i

variable {n s d L a : ℕ}

/-- Every parity on the original d inputs, with a specified affine coordinate chart. -/
theorem local_inputs (P : Perm (Cube n)) (hard : LocalHard P s d)
    (c : Fin n → B) (nz : c ≠ 0) (x : Cube n) (K : Submodule B (Cube n))
    (dimK : d ≤ finrank B K) (emb : Cube d → Cube n) (back : Cube n → Cube d)
    (left : Function.LeftInverse back emb) (affine : ∀ i, coords back i ∈ inputs n)
    (flat : ∀ v ∈ K, x+v ∈ Set.range emb) :
    ¬ Cheap (inputs d) s (fun t => ∑ i, c i * P (emb t) i) := by
  intro small
  obtain ⟨g,cg,e⟩ := extend_program emb back left affine _ small
  obtain ⟨v,hv,bad⟩ := local_mask P hard c nz x K dimK g cg
  obtain ⟨t,ht⟩ := flat v hv
  apply bad
  rw [← ht]
  exact (e t).symm

/-- Decode the common key directly from the primary order and the most steps.
The first argument of valid chains and the tie-breaking data contain no query word. -/
theorem from_doubling {A X : Type} [LinearOrder A] [LinearOrder X] [Fintype A] [Fintype X]
    (hn : 2 ≤ n) (ha : 0 < a)
    (family : Bits L → Perm (Cube n)) (read : ℕ → Bits L)
    (recover : Replay family read a s d) (free : ∀ z x, family z x ≠ x)
    (inv : ∀ z, Function.Involutive (family z))
    (dom : X ≃ Bits (L-1)) (cod : X × Bool ≃ Bits L)
    (C : X → X × Bool) (circuit : ∀ x, cod (C x) = decoder read (dom x))
    (out : A → X × List Bool) (p : A) (least : ∀ q, p ≤ q)
    (length : (out p).2.length = L-1) (missing : out p ∉ Set.range (doubled C (L-1))) :
    ∃ (j : Fin (L-1+1)) (x : X) (b : Bool),
      Valid C (out p) j x ∧ (∀ q (i : Fin (L-1+1)) y, Valid C (out q) i y → chain p j x ≤ chain q i y) ∧
      (out p).2.drop j.val = b :: (out p).2.drop (j.val+1) ∧
      let P := family (cod (x,b))
      Perm.sign P = 1 ∧ Function.Involutive P ∧ s+2*n-1-d ≤ Tclean P ∧
      s+n ≤ MC P ∧ LocalHard P s d ∧ ∀ u, P.symm u = P u := by
  obtain ⟨j,x,b,h,m,t,miss⟩ := primary_minimum C out p least length missing
  have hole : cod (x,b) ∉ Set.range (decoder read) := by
    rintro ⟨w,e⟩
    obtain ⟨z,rfl⟩ := dom.surjective w
    exact miss ⟨z,cod.injective ((circuit z).trans e)⟩
  obtain ⟨l,u,g⟩ := exact_coverage (by omega) ha _ _ recover _ hole
  exact ⟨j,x,b,h,m,t,(all_swap hn _ (inv _) (free _)).1,inv _,l,u,g,fun v =>
    (family _).injective (by rw [apply_symm_apply,inv _ _])⟩

/-- A fully instantiated conversion, including both finite bijections and a genuine
missing doubled word. The constant generator emits seven copies of the constant suffix bit c.2. -/
theorem conversion_model :
    ∃ (dom : Bits 7 ≃ Bits (8-1)) (cod : Bits 7 × Bool ≃ Bits 8)
      (C : Bits 7 → Bits 7 × Bool) (y : Bits 7 × List Bool),
      (∀ x, cod (C x) = decoder (L := 8) (fun _ => 0) (dom x)) ∧
      y.2.length = 8-1 ∧ y ∉ Set.range (doubled C (8-1)) := by
  let e : Bits 7 × Bool ≃ Bits 8 := Fintype.equivOfCardEq (by simp [Bits])
  let c := e.symm 0
  let C := fun _ : Bits 7 => c
  refine ⟨Equiv.refl _,e,C,(c.1,(!c.2)::List.replicate 6 false),fun _ => e.apply_symm_apply _,rfl,?_⟩
  rintro ⟨z,h⟩
  have step : (doubled C 7 z).2.head? = some c.2 := by
    rfl
  rw [h] at step
  simp at step

end RhoFloor.Track98
