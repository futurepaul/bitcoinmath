module
public import RhoFloor.Frontier.Track107Boundaries
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Data.Fintype.CardEmbedding

@[expose] public section
noncomputable section
namespace RhoFloor.Track107
open Finset Module Track104
open scoped Classical

open Polynomial

variable {F K I : Type} [Field F] [AddCommGroup K] [Fintype I] {n : ℕ}

def hashed (π : F →+ K) (p : Fin n → F) (x : F) :=
  π (eval x ((degreeLTEquiv F n).symm p).val)

theorem interpolation (π : F →+ K) (onto : Function.Surjective π) (x : I → F)
    (inj : Function.Injective x) (size : Fintype.card I ≤ n) :
    Function.Surjective (fun p : Fin n → F => fun i => hashed π p (x i)) := by
  intro y
  choose r hr using fun i => onto (y i)
  have deg : Lagrange.interpolate univ x r ∈ degreeLT F n := by
    rw [mem_degreeLT]
    exact (Lagrange.degree_interpolate_lt r inj.injOn).trans_le (by rw [card_univ]; exact_mod_cast size)
  refine ⟨degreeLTEquiv F n ⟨_,deg⟩,funext fun i => ?_⟩
  simp only [hashed,LinearEquiv.symm_apply_apply,Lagrange.eval_interpolate_at_node r
    inj.injOn (mem_univ i),hr]

theorem polynomial_hash [Fintype F] [Fintype K] (π : F →+ K)
    (onto : Function.Surjective π) (x : I → F) (inj : Function.Injective x)
    (size : Fintype.card I ≤ n) (y : I → K) :
    (Fintype.card K)^Fintype.card I *
      #{p : Fin n → F | (fun i => hashed π p (x i)) = y} = (Fintype.card F)^n := by
  have h := uniform_fiber _ (by intros; funext i; simp [hashed])
    (interpolation π onto x inj size) y
  simp only [Fintype.card_fun,Fintype.card_fin] at h
  convert h using 3
  ext p
  simp

theorem collision_probability [Fintype F] [Fintype K] (π : F →+ K)
    (onto : Function.Surjective π) (x : I × Bool → F) (inj : Function.Injective x)
    (size : 2*Fintype.card I ≤ n) :
    (Fintype.card K)^Fintype.card I *
      #{p : Fin n → F | ∀ i, hashed π p (x (i,false)) = hashed π p (x (i,true))} =
      Fintype.card (Fin n → F) := by
  let diff (p : Fin n → F) (i : I) := hashed π p (x (i,false)) - hashed π p (x (i,true))
  have surj : Function.Surjective diff := by
    intro y
    obtain ⟨p,hp⟩ := interpolation (n := n) π onto x inj
      (by rw [Fintype.card_prod,Fintype.card_bool,mul_comm]; exact size)
      (fun i => if i.2 then 0 else y i.1)
    refine ⟨p,funext fun i => ?_⟩
    unfold diff
    have h := congrFun hp (i,false)
    have k := congrFun hp (i,true)
    simp only [Bool.false_eq_true,↓reduceIte] at h k
    rw [h,k,sub_zero]
  have h := uniform_fiber diff (by intros; funext i; simp [diff,hashed]; abel) surj 0
  simpa only [Fintype.card_fun,funext_iff,diff,Pi.zero_apply,sub_eq_zero] using h

-- Greedy disjoint collision packing. Deleting two points loses at most two
-- units of deficit. Indexing by a finite type avoids ordering the field.
theorem pack_pairs {X Y : Type} (f : X → Y) (S : Finset X) (k : ℕ)
    (bad : #(S.image f)+2*k ≤ #S) :
    ∃ (J : Type) (_ : Fintype J) (p : J × Bool → X),
      Fintype.card J = k ∧ Function.Injective p ∧ (∀ i, p i ∈ S) ∧
      ∀ j, f (p (j,false)) = f (p (j,true)) := by
  induction k generalizing S with
  | zero => exact ⟨Empty,inferInstance,fun i => i.1.elim,by simp,
      fun i => i.1.elim,fun i => i.1.elim,fun i => i.elim⟩
  | succ k ih =>
    have ne : ¬Set.InjOn f (S : Set X) := fun h => by rw [card_image_of_injOn h] at bad; omega
    unfold Set.InjOn at ne
    push Not at ne
    obtain ⟨x,hx,y,hy,eq,diff⟩ := ne
    let A := (S.erase x).erase y
    have sub : A ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
    have card : #A = #S-1-1 := by
      unfold A
      rw [card_erase_of_mem (mem_erase.mpr ⟨diff.symm,hy⟩),card_erase_of_mem hx]
    obtain ⟨J,fin,p,c,inj,mem,pair⟩ := ih A (by have := card_le_card (image_subset_image sub (f := f)); omega)
    let g (i : Option J × Bool) := i.1.elim (if i.2 then y else x) fun j => p (j,i.2)
    have away (i) : p i ≠ x ∧ p i ≠ y := by
      have h := mem i
      simp only [A,mem_erase] at h
      exact ⟨h.2.1,h.1⟩
    refine ⟨Option J,inferInstance,g,by simp [c],?_,?_,?_⟩
    · rintro ⟨_|a,b⟩ ⟨_|a',b'⟩ <;> cases b <;> cases b' <;>
        simp [g,diff,diff.symm,(away _).1,(away _).2,Ne.symm (away _).1,Ne.symm (away _).2,inj.eq_iff]
    · rintro ⟨_|a,b⟩
      · cases b
        · exact hx
        exact hy
      exact sub (mem _)
    rintro (_|j)
    · exact eq
    exact pair j

theorem ordered_choices (u l : ℕ) (fit : l ≤ u) :
    (u+1)^l ≤ Fintype.card (Fin l ↪ Fin (2*u)) := by
  rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin,Nat.descFactorial_eq_prod_range]
  simpa using prod_le_prod (s := range l) (f := fun _ => u+1) (g := fun i => 2*u-i)
    (fun i hi => by have := mem_range.mp hi; omega)

theorem horner (d : ℕ) (pos : 1 ≤ d) :
    d^2 + (d^2-(2*d-1)) + d*(2*d-2) + d = 4*d^2-3*d+1 ∧
      4*d^2-3*d+1 ≤ 4*d^2 := by
  have : 2*d ≤ d^2+1 := by nlinarith
  rw [Nat.mul_sub,show d*(2*d) = 2*d^2 by ring]
  omega

end RhoFloor.Track107
