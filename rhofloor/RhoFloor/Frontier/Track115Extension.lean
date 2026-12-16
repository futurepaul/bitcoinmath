module
public import RhoFloor.Frontier.Track115Partition

@[expose] public section
namespace RhoFloor.Track115
open Finset Module Track105 Track114
open scoped Classical
noncomputable section

open Submodule

def weight (i D : ℕ) := ∑ j ∈ range D, (D-j)*i.choose j

theorem pascal_weight (i D : ℕ) :
    weight (i+1) (D+1) = weight i (D+1) + weight i D := by
  unfold weight
  rw [sum_range_succ',sum_range_succ' (fun j => (D+1-j)*i.choose j)]
  simp only [Nat.choose_zero_right,mul_one,Nat.sub_zero,Nat.choose_succ_succ,
    Nat.succ_sub_succ_eq_sub,mul_add,sum_add_distrib,Nat.succ_eq_add_one]
  omega

variable {V : Type} [AddCommGroup V] {D : ℕ} {f : V → Bit}

/-- Split off one basis direction. Its derivative pays one less degree. -/
theorem direction_test {I : Type} (v : I → V) (s : Finset I) (deg : Degree D f) :
    ∃ g : V → Bit, Degree (weight s.card D) g ∧
      ∀ z, g z = 1 ↔ ∀ T ⊆ s, f (z+∑ i ∈ T, v i) = f (∑ i ∈ T, v i) := by
  induction s using Finset.induction_on generalizing D f with
  | empty =>
    have h : weight 0 D = D := by
      cases D with
      | zero => simp [weight]
      | succ d => simp [weight,sum_range_succ',Nat.choose_zero_succ]
    refine ⟨fun z => 1+(f z-f 0),?_,?_⟩
    · rw [card_empty,h]
      simp only [sub_eq_add_neg]
      exact degree_sum _ _ _ (degree_const _ _) (degree_sum _ _ _ deg (degree_const _ _))
    simp [sub_eq_zero]
  | @insert i s hi ih =>
    cases D with
    | zero =>
      refine ⟨_,degree_const _ 1,?_⟩
      exact fun _ => iff_of_true rfl (fun _ _ => (degree_base _).mp deg _ _)
    | succ d =>
      obtain ⟨g,h,a⟩ := ih deg
      obtain ⟨q,u,b⟩ := ih ((degree_step d _).mp deg (v i))
      rw [card_insert_of_notMem hi,pascal_weight]
      refine ⟨_,degree_product _ _ _ _ h u,?_⟩
      intro z
      rw [show ∀ x y : Bit, x*y = 1 ↔ x = 1 ∧ y = 1 by unfold Bit; decide,a,b]
      have eq (T : Finset I) (ht : T ⊆ s) :
          ∑ j ∈ insert i T, v j = (∑ j ∈ T, v j)+v i := by
        rw [sum_insert (fun h => hi (ht h)),add_comm]
      constructor
      · rintro ⟨p,r⟩ T hT
        by_cases mem : i ∈ T
        · have sub : T.erase i ⊆ s := fun x hx => (mem_insert.mp (hT (mem_of_mem_erase hx))).resolve_left (mem_erase.mp hx).1
          have k := r _ sub
          rw [derivBit,derivBit,p _ sub,sub_left_inj,add_assoc] at k
          conv => lhs; rw [← insert_erase mem,eq _ sub]
          conv => rhs; rw [← insert_erase mem,eq _ sub]
          exact k
        exact p T ((subset_insert_iff_of_notMem mem).mp hT)
      intro p
      have base := fun T h => p T (Subset.trans h (subset_insert i s))
      refine ⟨base,?_⟩
      intro T sub
      have k := p _ (insert_subset_insert i sub)
      rw [eq _ sub,← add_assoc] at k
      rw [derivBit,derivBit,k,base _ sub]

variable [Module Bit V] [FiniteDimensional Bit V]

theorem common_zero {b : ℕ} (p : Fin b → V → Bit) (deg : ∀ j, Degree D (p j)) (k : ℕ)
    (room : k-1+b*weight (k-1) D < finrank Bit V) :
    ∃ U : Submodule Bit V, finrank Bit U = k ∧ ∀ j, ∀ x ∈ U, p j x = p j 0 := by
  suffices h : ∀ i ≤ k, ∃ U : Submodule Bit V, finrank Bit U = i ∧
      ∀ j, ∀ x ∈ U, p j x = p j 0 from h k le_rfl
  intro i hi
  induction i with
  | zero => exact ⟨⊥,by simp,by simp⟩
  | succ i ih =>
    obtain ⟨U,dim,same⟩ := ih (by omega)
    let basis := finBasisOfFinrankEq Bit U dim
    let v (j : Fin i) : V := (basis j).val
    choose g d good using fun j => direction_test v univ (deg j)
    simp only [card_univ,Fintype.card_fin] at d
    have cap : weight i D ≤ weight (k-1) D :=
      sum_le_sum fun j _ => Nat.mul_le_mul_left _ (Nat.choose_le_choose j (by omega))
    have size : finrank Bit U + (univ : Finset (Fin b)).card * weight i D < finrank Bit V := by
      rw [card_univ,Fintype.card_fin,dim]
      exact lt_of_le_of_lt (Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ cap)) room
    obtain ⟨z,out,pass⟩ := warning_direction univ g (fun j _ => d j)
      (fun j _ => (good j 0).mpr (by simp)) U size
    refine ⟨U ⊔ span Bit {z},by rw [finrank_sup_span_singleton out,dim],?_⟩
    intro j x hx
    obtain ⟨y,hy,w,hw,rfl⟩ := mem_sup.mp hx
    obtain ⟨a,rfl⟩ := mem_span_singleton.mp hw
    rcases (show ∀ x : Bit, x = 0 ∨ x = 1 by unfold Bit; decide) a with rfl|rfl
    · simpa using same j y hy
    let T := univ.filter fun j => basis.repr ⟨y,hy⟩ j = 1
    have rep : (∑ j ∈ T, v j) = y := by
      have eq := congrArg U.subtype (basis.sum_repr ⟨y,hy⟩)
      rw [map_sum] at eq
      rw [← show U.subtype ⟨y,hy⟩ = y from rfl,← eq]
      unfold T
      rw [sum_filter]
      apply sum_congr rfl
      intro r _
      rcases (show ∀ a : Bit, a = 0 ∨ a = 1 by unfold Bit; decide)
        (basis.repr ⟨y,hy⟩ r) with e|e <;> simp [e,v]
    have result := (good j z).mp (pass j (mem_univ _)) T (subset_univ T)
    rw [rep,add_comm] at result
    rw [one_smul,result,same j y hy]

theorem correction_bound {a k N s K : ℕ} (p : Fin (a+1) → V → Bit)
    (degree : ∀ j, Degree (K+1) (p j))
    (flat : N+a ≤ finrank Bit V+(s+s/oddSize K)/2)
    (projection : ∀ U : Submodule Bit V, finrank Bit U = k →
      (∀ j, ∀ x ∈ U, p j x = p j 0) → False) :
    N+a ≤ (s+s/oddSize K)/2+(k-1)+(a+1)*weight (k-1) (K+1) := by
  by_contra! fail
  obtain ⟨U,d,h⟩ := common_zero p degree k (by omega)
  exact projection U d h

end
end RhoFloor.Track115
