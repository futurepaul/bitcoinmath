module

public import RhoFloor.Frontier.Track87Inverse

@[expose] public section
noncomputable section
namespace RhoFloor.Track87
open Track67 Track72 Finset Submodule Module

variable {n s : ℕ} {P : Space (Cube n)} {K : Submodule B (Cube n)}

def Flat (K : Submodule B (Cube n)) (f : Word (Cube n)) :=
  ∀ v ∈ K, ∀ x, f (x+v) = f x + (f v - f 0)

private theorem flat_affine (K : Submodule B (Cube n)) {f : Word (Cube n)}
    (hf : f ∈ inputs n) : Flat K f := by
  intro v _ x
  exact (show ∀ a b c d : B, a+b+c+d = 0 → d = b + (c-a) by decide)
    _ _ _ _ (Track82.affine_parity hf x v)

private theorem trim {f : Word (Cube n)} (hf : Flat K f) :
    ∃ U : Submodule B (Cube n), U ≤ K ∧ finrank B K ≤ finrank B U + 1 ∧
      ∀ v ∈ U, ∀ x, f (x+v) = f x := by
  let L : K →ₗ[B] B := {
    toFun := fun v => f v - f 0
    map_add' := by
      intro u v
      change f (u.val+v.val)-f 0 = _
      rw [hf _ v.property]
      abel
    map_smul' := by
      intro c v
      rcases bit c with rfl|rfl <;> simp }
  refine ⟨(LinearMap.ker L).map K.subtype,map_subtype_le _ _,?_,?_⟩
  · rw [← (Submodule.equivMapOfInjective K.subtype K.injective_subtype L.ker).finrank_eq]
    have h := L.finrank_range_add_finrank_ker
    have ht := finrank_le L.range
    rw [Module.finrank_self] at ht
    omega
  rintro _ ⟨v,hv,rfl⟩ x
  change f (x+v.val) = _
  rw [hf _ v.property,show f v - f 0 = 0 from hv,add_zero]

private theorem program_flat (p : Program (inputs n) s P) :
    ∃ K : Submodule B (Cube n), n ≤ finrank B K + 2*s ∧ ∀ f ∈ P, Flat K f := by
  induction p with
  | start =>
    refine ⟨⊤,by simp [Cube,Word],fun _ h => flat_affine _ h⟩
  | @gate s P a b _ ha hb ih =>
    obtain ⟨K,hk,h⟩ := ih
    obtain ⟨U,hu,du,ea⟩ := trim (h _ ha)
    obtain ⟨W,hw,dw,eb⟩ := trim (K := U) (f := b) (fun v hv => h _ hb v (hu hv))
    refine ⟨W,by omega,fun f hf v hv x => ?_⟩
    rcases cases_plus hf with hh|⟨g,hg,rfl⟩
    · exact h _ hh v (hu (hw hv)) x
    have av := ea v (hw hv) 0
    have bv := eb v hv 0
    rw [zero_add] at av bv
    simp only [Pi.add_apply,Pi.mul_apply,h g hg v (hu (hw hv)),ea v (hw hv),eb v hv,av,bv]
    abel

theorem inverse_kernel (F : Equiv.Perm (Cube n)) (hc : MC F ≤ s) :
    ∃ K : Submodule B (Cube n), n ≤ finrank B K + 2*s ∧
      ∀ f ∈ aff (coords F.symm), Flat K f := by
  obtain ⟨P,p,hp⟩ := MC_spec F
  obtain ⟨K,hk,h⟩ := program_flat p
  have shift (v : K) (x) : F (x+v.val) = F x + (F v - F 0) := by
    funext i
    exact h _ (hp (aff_mem _ i)) v v.property x
  let L : K →ₗ[B] Cube n := {
    toFun := fun v => F v - F 0
    map_add' := by
      intro u v
      change F (u.val+v.val)-F 0 = _
      rw [shift]
      abel
    map_smul' := by
      intro c v
      rcases bit c with rfl|rfl <;> simp }
  have hi : Function.Injective L := by
    intro u v e
    exact Subtype.ext (F.injective (sub_left_inj.mp (show F u - F 0 = F v - F 0 from e)))
  refine ⟨L.range,by rw [LinearMap.finrank_range_of_inj hi]; omega,?_⟩
  rintro f hf _ ⟨v,rfl⟩ x
  have g : f ∘ F ∈ inputs n := by
    have he : ⇑F.symm ∘ ⇑F = id := by funext y; simp
    have hm := pull_aff F F.symm
    rw [he] at hm
    rw [inputs,← hm]
    exact ⟨_,hf,rfl⟩
  have eq (y) : f (y+L v) = f y + ((f ∘ F) v - (f ∘ F) 0) := by
    obtain ⟨z,rfl⟩ := F.surjective y
    change f (F z + (F v - F 0)) = _
    rw [← shift]
    exact flat_affine K g v v.property z
  have e := eq 0
  rw [zero_add] at e
  rw [eq,e]
  abel

end RhoFloor.Track87
