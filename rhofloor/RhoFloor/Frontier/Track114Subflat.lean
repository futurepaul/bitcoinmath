module
public import RhoFloor.Frontier.Track114Base

@[expose] public section
namespace RhoFloor.Track114
open Finset Module Track105
open scoped Classical
noncomputable section

open Submodule
variable {V : Type} [AddCommGroup V] {D : ℕ} {f : V → Bit}

theorem degree_raise (hf : Degree D f) {d : ℕ} (h : D ≤ d) : Degree d f := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
  simpa using degree_product D n f (fun _ => 1) hf (degree_const _ 1)

theorem degree_map {W : Type} [AddCommGroup W] (hf : Degree D f)
    (g : W → V) (add : ∀ x y, g (x+y) = g x+g y) : Degree D (fun x => f (g x)) := by
  induction D generalizing f with
  | zero => exact fun _ _ => (degree_base f).mp hf _ _
  | succ d ih =>
    rw [degree_step] at *
    intro v
    convert ih (hf (g v)) using 1
    funext x
    simp [derivBit,add]

/-- Values at Hamming weight at most d determine a degree d function.
Apply the same test to a derivative on the remaining directions. -/
theorem small_support {I : Type} (v : I → V) (S : Finset I)
    (hf : Degree D f) (test : ∀ T ⊆ S, T.card ≤ D → f (∑ i ∈ T, v i) = 0) :
    f (∑ i ∈ S, v i) = 0 := by
  induction S using Finset.induction_on generalizing D f with
  | empty => exact test ∅ (by simp) (by simp)
  | @insert i S hi ih =>
    cases D with
    | zero =>
      rw [degree_base] at hf
      exact (hf _ _).trans (test ∅ (by simp) (by simp))
    | succ d =>
      have ht := ih hf (fun T h => test T (h.trans (subset_insert ..)))
      have h := ih ((degree_step d _).mp hf (v i)) (by
        intro T sub small
        have ni := fun h => hi (sub h)
        have e := test (insert i T) (insert_subset_insert i sub)
          (by rw [card_insert_of_notMem ni]; omega)
        rw [sum_insert ni,add_comm] at e
        rw [derivBit,e,test T (sub.trans (subset_insert ..)) (by omega),sub_self])
      rw [derivBit,ht,sub_zero] at h
      rwa [sum_insert hi,add_comm]

variable [Module Bit V] [FiniteDimensional Bit V]

theorem warning_direction {I : Type} (S : Finset I) (g : I → V → Bit)
    (degree : ∀ i ∈ S, Degree D (g i)) (zero : ∀ i ∈ S, g i 0 = 1)
    (U : Submodule Bit V) (room : finrank Bit U + S.card*D < finrank Bit V) :
    ∃ z ∉ U, ∀ i ∈ S, g i z = 1 := by
  obtain ⟨W,c⟩ := U.exists_isCompl
  let e := (finBasis Bit W).equivFun.symm
  let A := fun x => W.subtype (e x)
  have h := cube_parity _ _ A (by intros; simp [A])
    _ (system_degree S D g degree) (by have := finrank_add_eq_of_isCompl c; omega)
  by_contra! fail
  rw [sum_eq_single 0] at h
  · have eq : A 0 = 0 := by simp [A]
    rw [eq,prod_eq_one zero] at h
    exact one_ne_zero h
  · intro x _ hx
    have out : A x ∉ U := by
      intro hu
      have k := Submodule.disjoint_def.mp c.disjoint (A x) hu (e x).property
      exact hx (e.injective (by rw [map_zero]; exact Subtype.ext k))
    obtain ⟨i,hi,ne⟩ := fail _ out
    exact prod_eq_zero hi ((show ∀ b : Bit, b ≠ 1 → b = 0 by unfold Bit; decide) _ ne)
  simp

def flatCost (k D : ℕ) := k + D * ∑ j ∈ range D, k.choose j

theorem constant_subflat (hf : Degree D f) (k : ℕ) (room : flatCost k D < finrank Bit V) :
    ∃ U : Submodule Bit V, finrank Bit U = k ∧ ∀ x ∈ U, f x = f 0 := by
  have step (i : ℕ) (cap : i ≤ k) :
      ∃ U : Submodule Bit V, finrank Bit U = i ∧ ∀ x ∈ U, f x = f 0 := by
    induction i with
    | zero => exact ⟨⊥,by simp,by simp⟩
    | succ i ih =>
      obtain ⟨U,dim,same⟩ := ih (by omega)
      let b := finBasisOfFinrankEq Bit U dim
      let v (j : Fin i) : V := (b j).val
      let S := (range D).biUnion fun j => powersetCard j (univ : Finset (Fin i))
      have count : S.card ≤ ∑ j ∈ range D, k.choose j := by
        apply card_biUnion_le.trans
        apply sum_le_sum
        intro j _
        simpa using Nat.choose_le_choose j (show i ≤ k by omega)
      let g (T : Finset (Fin i)) (z : V) := 1 + (f (z+∑ j ∈ T, v j) - f (∑ j ∈ T, v j))
      have deg (T) (_ : T ∈ S) : Degree D (g T) := by
        unfold g
        simp only [sub_eq_add_neg]
        exact degree_sum _ _ _ (degree_const _ _) (degree_sum _ _ _
          (degree_shift _ f hf _) (degree_const _ _))
      have space : finrank Bit U + S.card*D < finrank Bit V := by
        unfold flatCost at room
        rw [dim,mul_comm]
        exact lt_of_le_of_lt (Nat.add_le_add (by omega : i ≤ k) (Nat.mul_le_mul_left _ count)) room
      obtain ⟨z,out,pass⟩ := warning_direction S g deg (by simp [g]) U space
      refine ⟨U ⊔ span Bit {z},by rw [finrank_sup_span_singleton out,dim],?_⟩
      intro x hx
      obtain ⟨y,hy,w,hw,rfl⟩ := mem_sup.mp hx
      obtain ⟨a,rfl⟩ := mem_span_singleton.mp hw
      rcases (show ∀ a : Bit, a = 0 ∨ a = 1 by unfold Bit; decide) a with rfl|rfl
      · simpa using same y hy
      rw [one_smul,← same y hy,← sub_eq_zero]
      cases D with
      | zero => exact sub_eq_zero.mpr ((degree_base _).mp hf _ _)
      | succ d =>
        let T := univ.filter fun j => b.repr ⟨y,hy⟩ j = 1
        have rep : (∑ j ∈ T, v j) = y := by
          have eq := congrArg U.subtype (b.sum_repr ⟨y,hy⟩)
          rw [map_sum] at eq
          rw [← show U.subtype ⟨y,hy⟩ = y from rfl,← eq]
          unfold T
          rw [sum_filter]
          apply sum_congr rfl
          intro j _
          rcases (show ∀ a : Bit, a = 0 ∨ a = 1 by unfold Bit; decide)
            (b.repr ⟨y,hy⟩ j) with e|e <;> simp [e,v]
        change derivBit f z y = 0
        rw [← rep]
        apply small_support v T ((degree_step d _).mp hf z)
        intro A _ size
        have ha : A ∈ S := mem_biUnion.mpr ⟨A.card,mem_range.mpr (by omega),
          mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
        have h := pass A ha
        simpa [g,derivBit,add_comm z] using h
  exact step k le_rfl

end
end RhoFloor.Track114
