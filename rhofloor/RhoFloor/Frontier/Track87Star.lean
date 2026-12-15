module

public import RhoFloor.Frontier.Track87Covers
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
noncomputable section
namespace RhoFloor.Track87
open Finset
open scoped Classical

def star : Pairs (Fin 5) (Fin 4) :=
  ⟨Fin.castSucc,fun _ => 4,by decide⟩

def routes : Pairs (Fin 5) (Fin 2) :=
  ⟨fun i => i.castAdd 3,fun i => (i.natAdd 2).castSucc,by decide⟩

def leaves (j : Fin 3) : Set (Fin 5) :=
  if j = 0 then {0,1} else if j = 1 then {2,3} else {0}

theorem star_cut : CutBound star routes 1 ∧
    edgeCut star {0} = 1 ∧ edgeCut routes {0} = 1 := by
  have tri {J : Type} (a b c : J) :
      (if a ≠ b then (1:ℝ) else 0) ≤
        (if a ≠ c then 1 else 0) + (if b ≠ c then 1 else 0) := by
    by_cases h : a = c
    · subst c; simp [ne_comm]
    split_ifs <;> norm_num
  refine ⟨fun S => ?_,?_⟩
  · simp only [edgeCut,crossing,Fin.sum_univ_succ,Finset.univ_eq_empty,
      sum_empty,add_zero,one_mul]
    have h := tri (0 ∈ S) (2 ∈ S) (4 ∈ S)
    have g := tri (1 ∈ S) (3 ∈ S) (4 ∈ S)
    convert add_le_add h g using 1
    · rfl
    rw [add_add_add_comm,add_assoc]
    rfl
  norm_num [edgeCut,crossing,Fin.sum_univ_succ,star,routes]

private theorem star_forced (j : Fin 3) :
    forced star routes (leaves j) =
      ∑ i : Fin 2, if routes.l i ∈ leaves j ∨ routes.r i ∈ leaves j then 1 else 0 := by
  have hv : (4 : Fin 5) ∉ leaves j := by fin_cases j <;> simp [leaves]
  have eq (a : Fin 4) (ha : a.castSucc ∉ leaves j) :
      profile star (leaves j) a.castSucc = profile star (leaves j) 4 := by
    by_contra hn
    obtain ⟨S,h₁,h₂,h⟩ := (separated_cut ..).mp hn
    exact h₂ ((h a ha hv).mp h₁)
  unfold forced crossing
  apply sum_congr rfl
  intro i _
  by_cases h : routes.l i ∈ leaves j ∨ routes.r i ∈ leaves j
  · rw [ite_eq_left h,ite_eq_left (ends_forced star _ (routes.ne i) h)]
  rw [ite_eq_right h]
  push Not at h
  exact ite_eq_right (not_not.mpr ((eq (i.castAdd 2) h.1).trans (eq (i.natAdd 2) h.2).symm))

/-- Covering edges alone, even with positive excess, does not ensure a half-cut floor. -/
theorem star_example :
    (∀ e, ∃ j, star.l e ∈ leaves j ∨ star.r e ∈ leaves j) ∧
    multiplicity star leaves = 5/4 ∧ excess star routes leaves = 3 ∧
    ratio star routes leaves = 1/3 ∧ ratio star routes leaves < 1/2 := by
  have load₁ : load star leaves = 5 := by
    norm_num [load,touch,Fin.sum_univ_succ,leaves,star]
  have ex : excess star routes leaves = 3 := by
    simp only [excess,star_forced,Fin.sum_univ_succ,Finset.univ_eq_empty,sum_empty,add_zero]
    norm_num [Fin.sum_univ_succ,leaves,routes]
  refine ⟨?_,?_,ex,?_⟩
  · intro e
    fin_cases e
    · exact ⟨0,.inl (by simp [leaves,star])⟩
    · exact ⟨0,.inl (by simp [leaves,star])⟩
    · exact ⟨1,.inl (by simp [leaves,star])⟩
    · exact ⟨1,.inl (by simp [leaves,star])⟩
  · norm_num [multiplicity,load₁]
  norm_num [ratio,ex,load₁]

end RhoFloor.Track87
