module

public import RhoFloor.Frontier.Track64Clean

@[expose] public section

namespace RhoFloor.Track64
noncomputable section
open Module Submodule Finset Equiv RhoFloor.Track58 RhoFloor.Track61

variable {n w t : ℕ} {A B H : Reg n}

def stateSpace (x : Cube n → Cube w) : Reg n :=
  span Bit (insert 1 (Set.range fun i => fun z => x z i))

private theorem affine_read (x : Cube n → Cube w) {f : BoolFn (Cube n)}
    (h : f ∈ stateSpace x) :
    ∃ l : Dual Bit (Cube w), ∀ z, f z - f 0 = l (x z - x 0) := by
  induction h using Submodule.span_induction with
  | mem f hf =>
    rcases hf with rfl|⟨i,rfl⟩
    · exact ⟨0,by simp⟩
    exact ⟨LinearMap.proj i,fun _ => rfl⟩
  | zero => exact ⟨0,by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨l,hl⟩ := hf
    obtain ⟨m,hm⟩ := hg
    exact ⟨l+m,fun z => by rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm,hl,hm]; rfl⟩
  | smul r f _ hf =>
    obtain ⟨l,hl⟩ := hf
    exact ⟨r • l,fun z => by rw [Pi.smul_apply,Pi.smul_apply,← smul_sub,hl]; rfl⟩

private theorem affine_reads (x y : Cube n → Cube w) (h : stateSpace y ≤ stateSpace x) :
    ∃ L : Cube w →ₗ[Bit] Cube w, ∀ z, L (x z - x 0) = y z - y 0 := by
  have ex (i : Fin w) := affine_read x (f := fun z => y z i)
    (h (subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self i))))
  choose l hl using ex
  exact ⟨LinearMap.pi l,fun z => funext fun i => (hl i z).symm⟩

/-- Equality of augmented wire spans really is a free reversible layer,
including when a register has dependent or constant coordinates. -/
theorem free_layer (x y : Cube n → Cube w) (h : stateSpace x = stateSpace y) :
    ∃ E : Cube w ≃ₗ[Bit] Cube w, ∃ c, ∀ z, E (x z) + c = y z := by
  obtain ⟨L,hl⟩ := affine_reads x y h.ge
  obtain ⟨M,hm⟩ := affine_reads y x h.le
  let U := span Bit (Set.range fun z => x z - x 0)
  have he (a : Cube w) (ha : a ∈ U) : M (L a) = a := by
    induction ha using Submodule.span_induction with
    | mem a h => obtain ⟨z,rfl⟩ := h; rw [hl,hm]
    | zero => simp
    | add _ _ _ _ h k => rw [map_add,map_add,h,k]
    | smul _ _ _ h => rw [map_smul,map_smul,h]
  have hi : Function.Injective (L.comp U.subtype) := by
    intro a b he'
    exact Subtype.ext ((he _ a.property).symm.trans ((congrArg M he').trans (he _ b.property)))
  let e := LinearEquiv.ofInjective _ hi
  obtain ⟨E,hE⟩ := U.exists_linearEquiv_restrict_eq e
  refine ⟨E,y 0 - E (x 0),fun z => ?_⟩
  have eq : L (x z - x 0) = E (x z - x 0) :=
    hE ⟨_,subset_span (Set.mem_range_self z)⟩
  rw [map_sub E,hl] at eq
  rw [← sub_add_cancel (y z) (y 0),eq]
  abel

def bank (S : Finset (BoolFn (Cube n))) : Reg n := span Bit (insert 1 (S : Set _))

/-- The protected positions are indexed by S. The target is a separate
position even when its value z equals a control. Pad the other slots by zero. -/
inductive Physical (w : ℕ) : Reg n → Reg n → ℕ → Reg n → Prop
  | free {A : Reg n} (ha : finrank Bit A ≤ w+1) : Physical w A A 0 A
  | tof (S : Finset (BoolFn (Cube n))) (u v z : BoolFn (Cube n))
      (hu : u ∈ S) (hv : v ∈ S) (hne : u ≠ v) (hs : S.card < w) :
      Physical w (bank S ⊔ Bit ∙ z) (bank S ⊔ Bit ∙ (z+u*v)) 1
        ((bank S ⊔ Bit ∙ z) ⊔ (bank S ⊔ Bit ∙ (z+u*v)))
  | seq {A B C H K : Reg n} {i j : ℕ} :
      Physical w A B i H → Physical w B C j K → Physical w A C (i+j) (H ⊔ K)

private theorem bank_insert (S : Finset (BoolFn (Cube n))) (u : BoolFn (Cube n)) :
    bank (insert u S) = bank S ⊔ Bit ∙ u := by
  unfold bank
  rw [coe_insert,Set.insert_comm,Submodule.span_insert,sup_comm]

private theorem rank_bank (S : Finset (BoolFn (Cube n))) :
    finrank Bit (bank S) ≤ S.card+1 := by
  induction S using Finset.induction_on with
  | empty =>
    have he : bank (n := n) ∅ = Bit ∙ (1 : BoolFn (Cube n)) := by simp [bank]
    rw [he,finrank_span_singleton one_ne_zero]; simp
  | @insert a S ha ih =>
    rw [bank_insert,card_insert_of_notMem ha]
    have hh := sum_dim (bank S) (Bit ∙ a)
    have hr := finrank_span_le_card (R := Bit) ({a} : Set (BoolFn (Cube n)))
    simp at hr
    omega

theorem Physical.run (h : Physical w A B t H) : Run w A B t H := by
  induction h with
  | free ha => exact .free ha
  | tof S u v z hu hv _ hs =>
    exact .gate _ _ _ _ (subset_span (Set.mem_insert _ _))
      (subset_span (Set.mem_insert_of_mem _ hu)) (subset_span (Set.mem_insert_of_mem _ hv))
      ((rank_bank S).trans hs)
  | seq _ _ h k => exact .seq h k

private theorem fill (S : Finset (BoolFn (Cube n))) (h : bank S ≤ A)
    (hd : S.card+1 ≤ finrank Bit (bank S)) :
    ∃ T : Finset (BoolFn (Cube n)), S ⊆ T ∧ bank T = A ∧ T.card+1 ≤ finrank Bit A := by
  classical
  generalize he : finrank Bit A - finrank Bit (bank S) = i
  induction i using Nat.strong_induction_on generalizing S with
  | ind i ih =>
    by_cases e : bank S = A
    · exact ⟨S,Subset.rfl,e,e ▸ hd⟩
    obtain ⟨u,hu,hn⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne h e)
    have hne : u ∉ S := fun hm => hn (subset_span (Set.mem_insert_of_mem _ hm))
    have hle : bank (insert u S) ≤ A := by
      rw [bank_insert]
      exact sup_le h ((span_singleton_le_iff_mem _ _).mpr hu)
    have heq : finrank Bit (bank (insert u S)) = finrank Bit (bank S) + 1 := by
      rw [bank_insert,finrank_sup_span_singleton hn]
    have hl := finrank_mono hle
    obtain ⟨T,ht,hT⟩ := ih _ (show finrank Bit A - finrank Bit (bank (insert u S)) < i by
      omega) _ hle (by rw [card_insert_of_notMem hne,heq]; omega) rfl
    exact ⟨T,(subset_insert _ _).trans ht,hT⟩

private theorem controls (h1 : (1 : BoolFn (Cube n)) ∈ A) {u v : BoolFn (Cube n)}
    (hu : u ∈ A) (hv : v ∈ A) (hp : u*v ∉ A) :
    ∃ S, u ∈ S ∧ v ∈ S ∧ u ≠ v ∧ bank S = A ∧ S.card+1 ≤ finrank Bit A := by
  have hid : u*u = u := by
    funext x; rcases bit_cases (u x) with h|h <;> simp [h]
  have hne : u ≠ v := by rintro rfl; exact hp (by rwa [hid])
  let S : Finset (BoolFn (Cube n)) := ∅
  have hs : bank S = Bit ∙ (1 : BoolFn (Cube n)) := by simp [bank,S]
  have hn : u ∉ bank S := by
    rw [hs]
    intro h
    obtain ⟨a,rfl⟩ := mem_span_singleton.mp h
    apply hp
    rw [smul_mul_assoc,one_mul]
    exact smul_mem _ a hv
  have hm : v ∉ bank (insert u S) := by
    rw [bank_insert,hs]
    intro h
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sup.mp h
    obtain ⟨a,rfl⟩ := mem_span_singleton.mp hx
    obtain ⟨b,rfl⟩ := mem_span_singleton.mp hy
    apply hp
    rw [mul_add,mul_smul_comm,mul_smul_comm,mul_one,hid]
    exact add_mem (smul_mem _ _ hu) (smul_mem _ _ hu)
  obtain ⟨T,ht,he,hd⟩ := fill (A := A) (insert v (insert u S)) (by
    rw [bank_insert,bank_insert,hs]
    simp [sup_le_iff,span_singleton_le_iff_mem,h1,hu,hv]) (by
      rw [bank_insert,finrank_sup_span_singleton hm,bank_insert,finrank_sup_span_singleton hn,hs]
      simp [S,hne.symm,finrank_span_singleton])
  exact ⟨T,ht (by simp),ht (by simp),hne,he,hd⟩

theorem Run.compile (h : Run w A B t H) : ∃ j ≤ t, Physical w A B j H := by
  induction h with
  | free ha => exact ⟨0,le_rfl,.free ha⟩
  | gate A u v z h1 hu hv ha =>
    by_cases hp : u*v ∈ A
    · have he : A ⊔ Bit ∙ (z+u*v) = A ⊔ Bit ∙ z := by
        apply le_antisymm <;> refine sup_le le_sup_left ((span_singleton_le_iff_mem _ _).mpr ?_)
        · exact add_mem (mem_sup_right (mem_span_singleton_self _)) (mem_sup_left hp)
        have hmem : z+u*v ∈ A ⊔ Bit ∙ (z+u*v) := mem_sup_right (mem_span_singleton_self _)
        simpa using sub_mem hmem (mem_sup_left hp)
      rw [he,sup_idem]
      have hh := sum_dim A (Bit ∙ z)
      have hr := finrank_span_le_card (R := Bit) ({z} : Set (BoolFn (Cube n)))
      simp at hr
      exact ⟨0,by decide,.free (by omega)⟩
    obtain ⟨S,hs,ht,hn,he,hd⟩ := controls h1 hu hv hp
    rw [← he]
    exact ⟨1,le_rfl,.tof S u v z hs ht hn (by omega)⟩
  | seq _ _ h k =>
    obtain ⟨i,hi,hh⟩ := h
    obtain ⟨j,hj,hk⟩ := k
    exact ⟨_,Nat.add_le_add hi hj,.seq hh hk⟩

theorem physical_scratch_compression {F : Perm (Cube n)} {a L : ℕ}
    (h : Physical (n+a) (input n) (output F) t H) (hL : n+1+L ≤ finrank Bit H) :
    ∃ b ≤ t-L, ∃ j ≤ t, ∃ D, Physical (n+b) (input n) (output F) j D := by
  obtain ⟨b,hb,i,hi,D,hD⟩ := cleanToffoli_scratch_compression h.run hL
  obtain ⟨j,hj,hj'⟩ := Run.compile hD
  exact ⟨b,hb,j,hj.trans hi,D,hj'⟩

end
end RhoFloor.Track64
