module

public import RhoFloor.Frontier.Track100Charts
public import Mathlib.Tactic

@[expose] public section
noncomputable section
open Module RhoFloor.Track67 Submodule
namespace RhoFloor.Track100

open Finset

theorem interpolate_union {V X G : Type} [AddCommGroup V] [Module B V]
    (T : Finset X) (group : X → G) (A : Space X) (φ : X → V)
    (low : ∀ L : V →ₗ[B] B, L ∘ φ ∈ A^8)
    (outside : ∀ x ∈ T, φ x ∉ span B (φ '' {y | y ∈ T ∧ group y ≠ group x}))
    (ball : ∀ x ∈ T, ∃ h ∈ A^4, h x = 1 ∧
      ∀ y ∈ T, group y = group x → y ≠ x → h y = 0)
    (target : X → B) : ∃ g ∈ A^12, ∀ x ∈ T, g x = target x := by
  classical
  have isolate (x : T) : ∃ p ∈ A^12, ∀ y ∈ T, p y = if x.val = y then 1 else 0 := by
    obtain ⟨L,nz,kill⟩ := exists_le_ker_of_notMem (outside _ x.property)
    obtain ⟨h,mem,one,rest⟩ := ball _ x.property
    have hit := (bit _).resolve_left nz
    refine ⟨(L ∘ φ)*h,?_,?_⟩
    · rw [show (12:ℕ) = 8+4 by decide,pow_add]
      exact Submodule.mul_mem_mul (low L) mem
    intro y hy
    by_cases xy : x.val = y
    · subst y; simp [hit,one]
    by_cases same : group y = group x.val
    · simp [xy,rest y hy same (Ne.symm xy)]
    have e : L (φ y) = 0 := kill (subset_span ⟨y,⟨hy,same⟩,rfl⟩)
    simp [xy,e]
  choose p mem eval using isolate
  refine ⟨∑ x : T, target x • p x,Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (mem i),?_⟩
  intro x hx
  simp only [Word,Finset.sum_apply]
  rw [sum_eq_single (⟨x,hx⟩ : T)]
  · simp [eval _ x hx]
  · intro i _ ne
    have h : i.val ≠ x := fun e => ne (Subtype.ext e)
    simp [eval i _ hx,h]
  simp

theorem interpolate_example :
    let A : Space (Cube 64) := aff (coords id)
    let T := ({0} : Finset (Cube 64))
    (∀ L : B →ₗ[B] B, L ∘ (fun _ : Cube 64 => (1:B)) ∈ A^8) ∧
    (∀ x ∈ T, (1:B) ∉ span B ((fun _ : Cube 64 => (1:B)) '' {y | y ∈ T ∧ y 0 ≠ x 0})) ∧
    (∀ x ∈ T, ∃ h ∈ A^4, h x = 1 ∧ ∀ y ∈ T, y 0 = x 0 → y ≠ x → h y = 0) := by
  intro A T
  have one (d : ℕ) : 1 ∈ A^d := one_le.mp (one_le_pow₀ (aff_one _))
  refine ⟨?_,?_,?_⟩
  · intro L
    change (fun _ : Cube 64 => L 1) ∈ A^8
    rcases bit (L 1) with h|h
    · rw [h]; exact zero_mem _
    rw [h]; exact one 8
  · intro x hx
    have empty : {y | y ∈ T ∧ y 0 ≠ x 0} = (∅ : Set (Cube 64)) := by
      have e := mem_singleton.mp hx
      ext y; simp [T,e]; rintro rfl; rfl
    rw [empty,Set.image_empty,span_empty]; simp
  intro x hx
  refine ⟨1,one 4,rfl,?_⟩
  simp [T] at hx ⊢
  simp [hx]

end RhoFloor.Track100
