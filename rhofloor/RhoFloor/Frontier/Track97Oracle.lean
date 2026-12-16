module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section
noncomputable section
namespace RhoFloor.Track97
open Finset

variable {I : Type}

def Agree (S : Finset I) (x y : I → ZMod 2) : Prop := ∀ i ∈ S, x i = y i

-- The cells of one successful path certify a positive answer.
def Certificate (q : (I → ZMod 2) → Bool) (k : ℕ) : Prop :=
  ∀ x, q x = true → ∃ S : Finset I, S.card ≤ k ∧ ∀ y, Agree S x y → q y = true

theorem direct_bit (i : I) : Certificate (fun x => decide (x i = 1)) 1 := by
  intro x hx
  refine ⟨{i},by simp,?_⟩
  intro y hy
  change decide (y i = 1) = true
  rw [← hy i (by simp)]
  exact hx

theorem stable_step {k : ℕ} {q : (I → ZMod 2) → Bool} (cert : Certificate q k)
    (S : Finset I) (x : I → ZMod 2) :
    ∃ T : Finset I, ∃ y : I → ZMod 2, S ⊆ T ∧ T.card ≤ S.card + k ∧ Agree S x y ∧
      ∀ z, Agree T y z → q z = q y := by
  classical
  by_cases yes : ∃ y, Agree S x y ∧ q y = true
  · obtain ⟨y,eq,hy⟩ := yes
    obtain ⟨U,hu,h⟩ := cert y hy
    refine ⟨S ∪ U,y,subset_union_left,(card_union_le _ _).trans (by omega),eq,?_⟩
    intro z hz
    exact (h z (fun i hi => hz i (mem_union_right _ hi))).trans hy.symm
  have no (y) (h : Agree S x y) : q y = false :=
    Bool.eq_false_iff.mpr fun e => yes ⟨y,h,e⟩
  have hx : Agree S x x := fun _ _ => rfl
  exact ⟨S,x,Subset.rfl,by omega,hx,fun z hz => (no z hz).trans (no x hx).symm⟩

-- Histories are stored newest answer first.
def transcript (query : List Bool → (I → ZMod 2) → Bool) (x : I → ZMod 2) :
    ℕ → List Bool :=
  Nat.rec [] (fun _ h => query h x :: h)

private theorem next_answer (query : List Bool → (I → ZMod 2) → Bool) (x : I → ZMod 2)
    (n : ℕ) : transcript query x (n+1) =
    query (transcript query x n) x :: transcript query x n := rfl

theorem stable_transcript {query : List Bool → (I → ZMod 2) → Bool}
    {k : ℕ} (cert : ∀ h, Certificate (query h) k) (n : ℕ) :
    ∃ S : Finset I, ∃ x : I → ZMod 2, S.card ≤ n*k ∧
      ∀ y, Agree S x y → transcript query y n = transcript query x n := by
  induction n with
  | zero => exact ⟨∅,0,by simp,by simp [transcript]⟩
  | succ n ih =>
    obtain ⟨S,x,hs,prev⟩ := ih
    obtain ⟨T,y,sub,ht,hxy,stable⟩ := stable_step (cert (transcript query x n)) S x
    refine ⟨T,y,by rw [Nat.succ_mul]; omega,?_⟩
    intro z hz
    have hxz : Agree S x z := fun i hi => (hxy i hi).trans (hz i (sub hi))
    simp only [next_answer,prev z hxz,prev y hxy,stable z hz]

theorem oracle_obstruction [Fintype I] {query : List Bool → (I → ZMod 2) → Bool}
    {k n : ℕ} (cert : ∀ h, Certificate (query h) k) (room : n*k < Fintype.card I) :
    ∃ x y : I → ZMod 2, transcript query x n = transcript query y n ∧
      (∑ i, x i) ≠ ∑ i, y i := by
  classical
  obtain ⟨S,x,hs,h⟩ := stable_transcript cert n
  obtain ⟨i,hi⟩ : ∃ i, i ∉ S := by
    by_contra! he
    have e : S = univ := eq_univ_of_forall he
    rw [e,card_univ] at hs
    omega
  let y := fun j => x j + if j = i then 1 else 0
  refine ⟨x,y,(h y ?_).symm,?_⟩
  · intro j hj
    have hne : j ≠ i := by rintro rfl; contradiction
    simp [y,hne]
  · simp [y,sum_add_distrib]

end RhoFloor.Track97
