module
public import RhoFloor.Frontier.Track114

@[expose] public section
namespace RhoFloor.Track115
open Finset Module Track105 Track114
open scoped Classical
noncomputable section

variable {I X : Type} [Fintype I]

def linearCost (a : ℚ) (c : I → ℚ) (x : I → Bool) :=
  a+∑ i, if x i then c i else 0

def freeMin (a : ℚ) (c : I → ℚ) := a+∑ i, min 0 (c i)

theorem independent_minimum (a : ℚ) (c : I → ℚ)
    (positive : ∀ x, 0 ≤ linearCost a c x) (x : I → Bool) :
    0 ≤ freeMin a c ∧ freeMin a c ≤ linearCost a c x ∧
    (linearCost a c x = freeMin a c ↔ ∀ i, c i ≠ 0 → x i = decide (c i < 0)) := by
  have point (i : I) : min 0 (c i) ≤ if x i then c i else 0 := by split <;> simp
  unfold freeMin linearCost
  refine ⟨?_,add_le_add_right (sum_le_sum (fun i _ => point i)) _,?_⟩
  · have h := positive (fun i => decide (c i < 0))
    unfold linearCost at h
    have e (i) : min 0 (c i) = if c i < 0 then c i else 0 := by split <;> simp <;> linarith
    simpa [e] using h
  rw [add_right_inj,← sub_eq_zero,← sum_sub_distrib,sum_eq_zero_iff_of_nonneg
    (fun i _ => sub_nonneg.mpr (point i))]
  simp only [mem_univ,forall_const,sub_eq_zero]
  apply forall_congr'
  intro i
  cases t : x i <;> rcases lt_trichotomy (c i) 0 with h|h|h <;>
    simp [h,ne_of_lt,ne_of_gt,min_def]

theorem perfect_sum (a : I → ℚ) (m : I → ℚ) (lower : ∀ i, 0 ≤ m i ∧ m i ≤ a i) :
    (∑ i, a i) = 0 ↔ (∑ i, m i) = 0 ∧ ∀ i, a i = m i := by
  constructor
  · intro h
    have z (i : I) := (sum_eq_zero_iff_of_nonneg (s := univ)
      (fun j _ => (lower j).1.trans (lower j).2)).mp h i (mem_univ i)
    have e (i) : a i = m i := by linarith [z i,(lower i).1,(lower i).2]
    exact ⟨by simpa only [e] using h,e⟩
  rintro ⟨h,e⟩
  simpa only [e] using h

omit [Fintype I] in
theorem prescriptions (S : I → Set X) (b : I → Bool) :
    (∃ w : X → Bool, ∀ i, ∀ x ∈ S i, w x = b i) ↔
    ∀ i j, b i ≠ b j → Disjoint (S i) (S j) := by
  constructor
  · rintro ⟨w,h⟩ i j ne
    exact Set.disjoint_left.mpr fun x a c => ne ((h i x a).symm.trans (h j x c))
  intro h
  refine ⟨fun x => decide (∃ i, x ∈ S i ∧ b i = true),?_⟩
  intro i x hx
  cases eq : b i with
  | true => exact decide_eq_true ⟨i,hx,eq⟩
  | false =>
    apply decide_eq_false
    rintro ⟨j,hj,t⟩
    exact Set.disjoint_left.mp (h i j (by simp [eq,t])) hx hj

variable {V : Type} [AddCommGroup V] [Module Bit V]
open Submodule

theorem syndrome_intersection (U W : Submodule Bit V) (a b : V) :
    (∃ x, x-a ∈ U ∧ x-b ∈ W) ↔
      (U ⊔ W : Submodule Bit V).mkQ a = (U ⊔ W : Submodule Bit V).mkQ b := by
  rw [← sub_eq_zero,← map_sub,← LinearMap.mem_ker,ker_mkQ,Submodule.mem_sup]
  constructor
  · rintro ⟨x,h,k⟩
    exact ⟨-(x-a),U.neg_mem h,x-b,k,by abel⟩
  rintro ⟨u,h,v,k,e⟩
  refine ⟨a-u,by simpa using U.neg_mem h,?_⟩
  rw [sub_right_comm,← e,add_sub_cancel_left]
  exact k

theorem full_pair {A B : Type} (p : Bool → Bool → Prop) (f : A → Bool) (g : B → Bool) :
    (∀ x y, p (f x) (g y)) ↔
      ∃ L R : Set Bool, (∀ x, f x ∈ L) ∧ (∀ y, g y ∈ R) ∧ ∀ u ∈ L, ∀ v ∈ R, p u v := by
  constructor
  · intro h
    refine ⟨Set.range f,Set.range g,fun x => ⟨x,rfl⟩,fun y => ⟨y,rfl⟩,?_⟩
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    exact h _ _
  rintro ⟨L,R,a,b,c⟩ x y
  exact c _ (a x) _ (b y)

end
end RhoFloor.Track115
