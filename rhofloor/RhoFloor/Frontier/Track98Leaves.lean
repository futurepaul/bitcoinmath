module

public import RhoFloor.Frontier.Track67Cleanup

@[expose] public section
noncomputable section
namespace RhoFloor.Track98
open Track67 Finset
open scoped Classical

open Module Submodule
variable {n j k : ℕ} {P : Space (Cube n)}
theorem affine_parity {f : Word (Cube n)} (h : f ∈ inputs n) (x y : Cube n) :
    f 0 + f x + f y + f (x+y) = 0 := by
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup.mp h
  obtain ⟨c,rfl⟩ := (mem_span_range_iff_exists_fun B).mp hv
  have parity (b a d : B) : b + (b+a) + (b+d) + (b+(a+d)) = 0 := by
    revert b a d; decide
  obtain ⟨b,rfl⟩ := mem_one.mp hu
  simp only [Pi.add_apply,Finset.sum_apply,coords,id_eq,Pi.zero_apply,
    Pi.smul_apply,smul_eq_mul,mul_zero,Finset.sum_const_zero,add_zero,mul_add,
    Finset.sum_add_distrib]
  exact parity _ _ _


private theorem trim_affine (x : Cube n) (K : Submodule B (Cube n))
    {g : Word (Cube n)} (hg : g ∈ inputs n) :
    ∃ U : Submodule B (Cube n), U ≤ K ∧ finrank B K ≤ finrank B U + 1 ∧
      ∀ v ∈ U, g (x+v) = g x := by
  have shift (u v) : g (u+v) = g u + (g v - g 0) :=
    (show ∀ a b c d : B, a+b+c+d = 0 → d = b+(c-a) by decide) _ _ _ _
      (affine_parity hg u v)
  let T : K →ₗ[B] B := {
    toFun := fun v => g v - g 0
    map_add' := by intro u v; change g (u.val+v.val)-g 0 = _; rw [shift]; abel
    map_smul' := by intro b v; rcases bit b with rfl|rfl <;> simp }
  refine ⟨T.ker.map K.subtype,map_subtype_le _ _,?_,?_⟩
  · rw [← (equivMapOfInjective K.subtype K.injective_subtype T.ker).finrank_eq]
    have := T.finrank_range_add_finrank_ker
    have ht := finrank_le T.range
    rw [Module.finrank_self] at ht
    omega
  rintro _ ⟨v,hv,rfl⟩
  change g (x+v.val) = _
  rw [shift,show g v - g 0 = 0 from hv,add_zero]

private theorem locally_affine (x : Cube n) (prog : Program (inputs n) j P) :
    ∃ K : Submodule B (Cube n), n ≤ finrank B K + j ∧
      ∀ f ∈ P, ∃ g ∈ inputs n, ∀ v ∈ K, f (x+v) = g (x+v) := by
  induction prog with
  | start => exact ⟨⊤,by simp [Cube,Word],fun f h => ⟨f,h,fun _ _ => rfl⟩⟩
  | @gate i Q a b _ ha hb ih =>
    obtain ⟨K,hd,H⟩ := ih
    obtain ⟨u,hu,eu⟩ := H a ha
    obtain ⟨w,hw,ew⟩ := H b hb
    obtain ⟨U,sub,du,h⟩ := trim_affine x K hu
    refine ⟨U,by omega,fun f hf => ?_⟩
    rcases cases_plus hf with hq|⟨q,hq,rfl⟩
    · obtain ⟨g,hg,eg⟩ := H f hq
      exact ⟨g,hg,fun v hv => eg v (sub hv)⟩
    obtain ⟨g,hg,eg⟩ := H q hq
    refine ⟨g + u x • w,add_mem hg (smul_mem _ _ hw),fun v hv => ?_⟩
    simp only [Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,
      eg v (sub hv),eu v (sub hv),ew v (sub hv),h v hv]

theorem cheap_flat (x : Cube n) {f : Word (Cube n)} (cheap : Cheap (inputs n) k f) :
    f ∈ inputs n ^ (k+1) ∧ ∃ K : Submodule B (Cube n),
      n ≤ finrank B K + k + 1 ∧ ∀ v ∈ K, f (x+v) = f x := by
  obtain ⟨j,hj,Q,p,hf⟩ := cheap
  obtain ⟨K,hd,H⟩ := locally_affine x p
  obtain ⟨g,hg,e⟩ := H f hf
  obtain ⟨U,sub,du,h⟩ := trim_affine x K hg
  refine ⟨pow_up (aff_one _) (Nat.succ_le_succ hj) (p.degree (aff_one _) hf),
    U,by omega,fun v hv => ?_⟩
  simpa using (e v (sub hv)).trans ((h v hv).trans (by simpa using (e 0 K.zero_mem).symm))

end RhoFloor.Track98
