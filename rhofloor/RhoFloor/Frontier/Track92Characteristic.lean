module
public import RhoFloor.Frontier.Track92Spaces

@[expose] public section
noncomputable section
namespace RhoFloor.Track92
open Module LinearMap Submodule

variable {K : Type} [Field K] {B M : ℕ}

def overlapN (r : NonFano K B M) :=
  middle r.toBoardCode ⊓ (r.S ⊓ (A K B ⊔ r.W))

theorem nonfano_intersection (r : NonFano K B M) :
    B ≤ finrank K (overlapN r) + 2 * (M-B) := by
  have a : Disjoint (A K B) r.W := disjoint_def.mpr (by
    rintro _ ⟨x,rfl⟩ hx
    have h : x = 0 := omit_a (r.parentW hx)
    rw [h,map_zero])
  have t := decode_dimension r.getA a
  have := (axes K B).1
  have := middle_size r.toBoardCode
  have := (middle r.toBoardCode).finrank_sup_add_finrank_inf_eq (r.S ⊓ (A K B ⊔ r.W))
  have := finrank_mono (show middle r.toBoardCode ⊔ (r.S ⊓ (A K B ⊔ r.W)) ≤ r.S from
    sup_le (le_trans inf_le_left inf_le_left) inf_le_left)
  have := r.sizeS
  unfold overlapN
  omega

private theorem last_pair (r : NonFano K B M) (x : Row K B) (hx : x ∈ overlapN r) :
    (0,x.2.1,x.2.2) ∈ r.W := by
  obtain ⟨_,⟨a,rfl⟩,⟨u,v,w⟩,hy,rfl⟩ := mem_sup.mp hx.2.2
  have hu : u = 0 := omit_a (r.parentW hy)
  subst u
  simpa [ax] using hy

theorem nonfano_kernel [CharP K 2] (r : NonFano K B M) :
    3*B + finrank K (overlapN r) ≤ 3*M := by
  let f : (r.U × r.V × r.W) →ₗ[K] Row K B :=
    { toFun := fun p => p.1.val + p.2.1.val + p.2.2.val
      map_add' := by intro x y; simp; abel
      map_smul' := by intro a x; simp [smul_add] }
  have full : f.range = ⊤ := by
    apply eq_top_iff.mpr
    intro x hx
    rw [← r.triple] at hx
    obtain ⟨y,hy,w,hw,rfl⟩ := mem_sup.mp hx
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup.mp hy
    exact ⟨(⟨u,hu⟩,⟨v,hv⟩,⟨w,hw⟩),rfl⟩
  let j : overlapN r →ₗ[K] (r.U × r.V × r.W) :=
    { toFun := fun x =>
        (⟨(x.val.1,x.val.2.1,0),(restrictions _ _ x.property.1).1⟩,
         ⟨(x.val.1,0,x.val.2.2),(restrictions _ _ x.property.1).2⟩,
         ⟨(0,x.val.2.1,x.val.2.2),last_pair r _ x.property⟩)
      map_add' := by intro x y; ext <;> simp
      map_smul' := by intro a x; ext <;> simp }
  have inj : Function.Injective j := by
    intro x y eq
    apply Subtype.ext
    exact Prod.ext (congrArg (fun p => p.1.val.1) eq)
      (Prod.ext (congrArg (fun p => p.1.val.2.1) eq) (congrArg (fun p => p.2.1.val.2.2) eq))
  have sub : j.range ≤ LinearMap.ker f := by
    rintro _ ⟨x,rfl⟩
    apply LinearMap.mem_ker.mpr
    ext <;> simp [f,j,CharTwo.add_self_eq_zero]
  have hr := f.finrank_range_add_finrank_ker
  rw [full,finrank_top,(axes K B).2.2.2.1,finrank_prod,finrank_prod] at hr
  have hi := finrank_mono sub
  rw [finrank_range_of_inj inj] at hi
  have := r.sizeU
  have := r.sizeV
  have := r.sizeW
  omega

theorem nonfano_bound [CharP K 2] (r : NonFano K B M) : 6*B ≤ 5*M := by
  have := nonfano_kernel r
  have := nonfano_intersection r
  have := r.gateway
  omega

def correction (r : Fano K B M) := r.W ⊓ (B₀ K B ⊔ C K B)

def overlapF (r : Fano K B M) := A K B ⊓ (middle r.toBoardCode ⊔ correction r)

theorem fano_intersection (r : Fano K B M) :
    B ≤ finrank K (overlapF r) + 3 * (M-B) := by
  have sep : Disjoint (B₀ K B) (C K B) := disjoint_def.mpr (by
    rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
    have h : 0 = x := congrArg (fun p => p.2.1) hy
    rw [← h,map_zero])
  have w : B ≤ finrank K (correction r) := (axes K B).2.1.ge.trans (decode_dimension r.sideW sep)
  let D := middle r.toBoardCode
  have d : D ≤ r.S := le_trans inf_le_left inf_le_left
  have u : correction r ≤ r.W := inf_le_left
  have bound := finrank_mono
    (show A K B ⊔ (D ⊔ correction r) ≤ r.S ⊔ r.W from sup_le r.getA (sup_le_sup d u))
  have meet := finrank_mono (inf_le_inf d u)
  have := (A K B).finrank_sup_add_finrank_inf_eq (D ⊔ correction r)
  have := D.finrank_sup_add_finrank_inf_eq (correction r)
  have := r.S.finrank_sup_add_finrank_inf_eq r.W
  have := middle_size r.toBoardCode
  have := (axes K B).1
  have := r.sizeS
  have := r.sizeW
  unfold overlapF
  unfold D at *
  omega

theorem pure_intersection (r : BoardCode K B M) :
    (r.U ⊔ r.V) ⊓ A K B = (r.U ⊓ A K B) ⊔ (r.V ⊓ A K B) := by
  apply le_antisymm _ (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right))
  rintro x ⟨hu,ha⟩
  obtain ⟨⟨a,b,c⟩,h₁,⟨d,e,f⟩,h₂,rfl⟩ := mem_sup.mp hu
  have hc : c = 0 := omit_c (r.parentU h₁)
  have he : e = 0 := omit_b (r.parentV h₂)
  subst c e
  obtain ⟨y,hy⟩ := ha
  have hb : (0 : Word K B) = b + 0 := congrArg (fun p => p.2.1) hy
  have hf : (0 : Word K B) = 0 + f := congrArg (fun p => p.2.2) hy
  rw [add_zero] at hb
  rw [zero_add] at hf
  subst b f
  exact mem_sup.mpr ⟨_,⟨h₁,⟨a,rfl⟩⟩,_,⟨h₂,⟨d,rfl⟩⟩,rfl⟩

theorem doubled (r : Fano K B M) (x : Row K B) (hx : x ∈ overlapF r) :
    (2 : K) • x ∈ (r.U ⊔ r.V) ⊓ A K B := by
  refine ⟨?_,(A K B).smul_mem _ hx.1⟩
  obtain ⟨⟨a,b,c⟩,ht,⟨d,e,f⟩,hw,eq⟩ := mem_sup.mp hx.2
  have hd : d = 0 := omit_a hw.2
  subst d
  obtain ⟨y,hy⟩ := hx.1
  have hxy := eq.trans hy.symm
  have e₁ : a + 0 = y := congrArg Prod.fst hxy
  have e₂ : b + e = 0 := congrArg (fun p => p.2.1) hxy
  have e₃ : c + f = 0 := congrArg (fun p => p.2.2) hxy
  obtain ⟨hu,hv⟩ := restrictions r.toBoardCode _ ht
  have hz := (r.U ⊔ r.V).add_mem (mem_sup.mpr ⟨_,hu,_,hv,rfl⟩) (r.parentW hw.1)
  rw [← hy,two_smul]
  rw [add_zero] at e₁
  subst y
  simp [ax,Prod.mk_add_mk,e₂,e₃] at hz ⊢
  exact hz

theorem fano_bound (odd : ¬ CharP K 2) (r : Fano K B M) : 6*B ≤ 5*M := by
  have nz : (2 : K) ≠ 0 := by
    intro h
    apply odd
    exact (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa using h)
  have inc : overlapF r ≤ (r.U ⊓ A K B) ⊔ (r.V ⊓ A K B) := by
    rw [← pure_intersection r.toBoardCode]
    intro x hx
    simpa [inv_smul_smul₀ nz] using ((r.U ⊔ r.V) ⊓ A K B).smul_mem (2 : K)⁻¹ (doubled r x hx)
  have hu := finrank_mono (show A K B ⊔ B₀ K B ≤ r.U ⊔ A K B from sup_le le_sup_right r.sideU)
  have hv := finrank_mono (show A K B ⊔ C K B ≤ r.V ⊔ A K B from sup_le le_sup_right r.sideV)
  have sepB : A K B ⊓ B₀ K B = ⊥ := Disjoint.eq_bot (disjoint_def.mpr (by
    rintro _ ⟨a,rfl⟩ ⟨b,hb⟩
    have hh : 0 = a := congrArg Prod.fst hb
    rw [← hh,map_zero]))
  have sepC : A K B ⊓ C K B = ⊥ := Disjoint.eq_bot (disjoint_def.mpr (by
    rintro _ ⟨a,rfl⟩ ⟨b,hb⟩
    have hh : 0 = a := congrArg Prod.fst hb
    rw [← hh,map_zero]))
  have l := (A K B).finrank_sup_add_finrank_inf_eq (B₀ K B)
  have m := (A K B).finrank_sup_add_finrank_inf_eq (C K B)
  rw [sepB,finrank_bot] at l
  rw [sepC,finrank_bot] at m
  obtain ⟨ha,hb,hc,_⟩ := axes K B
  have := r.U.finrank_sup_add_finrank_inf_eq (A K B)
  have := r.V.finrank_sup_add_finrank_inf_eq (A K B)
  have := (r.U ⊓ A K B).finrank_sup_add_finrank_inf_eq (r.V ⊓ A K B)
  have := finrank_mono inc
  have := fano_intersection r
  have := r.sizeU
  have := r.sizeV
  have := r.gateway
  omega

theorem common_field (f : Fano K B M) (n : NonFano K B M) : 6*B ≤ 5*M := by
  by_cases p : CharP K 2
  · exact nonfano_bound n
  exact fano_bound p f

end RhoFloor.Track92
