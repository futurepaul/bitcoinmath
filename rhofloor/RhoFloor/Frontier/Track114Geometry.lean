module
public import RhoFloor.Frontier.Track114Routing
public import RhoFloor.Frontier.Track114Clock

@[expose] public section
namespace RhoFloor.Track114
open Finset Module Track105
open scoped Classical
noncomputable section

open Submodule
variable {V U W : Type} [AddCommGroup V] [Module Bit V] [AddCommGroup U] [Module Bit U]
  [AddCommGroup W] [Module Bit W]

def avg {X : Type} [Fintype X] (f : X → ℝ) := (∑ x, f x) / Fintype.card X

theorem avg_surj [Fintype V] [Fintype U] (A : V →ₗ[Bit] U) (onto : Function.Surjective A)
    (f : U → ℝ) : avg (fun x => f (A x)) = avg f := by
  have eq (u : U) : ∑ x, f (A x+u) = ∑ x, f (A x) := by
    obtain ⟨y,rfl⟩ := onto u
    simpa using (Equiv.sum_comp (Equiv.addRight y) (fun x => f (A x)))
  have h (x : V) : ∑ u, f (A x+u) = ∑ u, f u := Equiv.sum_comp (Equiv.addLeft (A x)) f
  unfold avg
  rw [div_eq_div_iff (by positivity) (by positivity)]
  have ex := sum_comm (s := (univ : Finset U)) (t := (univ : Finset V))
    (f := fun u x => f (A x+u))
  simp only [eq,h,sum_const,card_univ,nsmul_eq_mul] at ex
  rw [mul_comm,mul_comm _ (Fintype.card V:ℝ)]
  exact ex

theorem row_space [FiniteDimensional Bit V] (A : V →ₗ[Bit] U) (B : V →ₗ[Bit] W)
    (H : Submodule Bit V) (comp : IsCompl (A.ker ⊔ B.ker) H) :
    finrank Bit H = finrank Bit (A.dualMap.range ⊓ B.dualMap.range : Submodule Bit (Dual Bit V)) ∧
    finrank Bit H + finrank Bit (A.prod B).range =
      finrank Bit A.range + finrank Bit B.range := by
  rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,LinearMap.range_dualMap_eq_dualAnnihilator_ker,
    ← dualAnnihilator_sup_eq]
  have a := finrank_add_eq_of_isCompl comp
  have b := Subspace.finrank_add_finrank_dualAnnihilator_eq (A.ker ⊔ B.ker)
  have c := finrank_sup_add_finrank_inf_eq A.ker B.ker
  have d := (A.prod B).finrank_range_add_finrank_ker
  rw [LinearMap.ker_prod] at d
  have := A.finrank_range_add_finrank_ker
  have := B.finrank_range_add_finrank_ker
  omega

theorem asymmetric [Fintype V] (A : V →ₗ[Bit] U) (B : V →ₗ[Bit] W)
    (H : Submodule Bit V) (comp : IsCompl (A.ker ⊔ B.ker) H)
    [Fintype H] [Fintype A.ker] [Fintype B.ker] (F : U → ℝ) (G : W → ℝ) :
    avg (fun x => F (A x)*G (B x)) =
      avg (fun z : H => avg (fun y : B.ker => F (A (z.val+y.val))) *
        avg (fun x : A.ker => G (B (z.val+x.val)))) := by
  let P : (H × B.ker × A.ker) →ₗ[Bit] V :=
    { toFun := fun t => t.1.val+t.2.1.val+t.2.2.val
      map_add' := by intros; simp; abel
      map_smul' := by intros; simp [smul_add] }
  have onto : Function.Surjective P := by
    intro x
    have h : x ∈ (A.ker ⊔ B.ker) ⊔ H := by rw [comp.sup_eq_top]; trivial
    obtain ⟨w,hw,z,hz,rfl⟩ := mem_sup.mp h
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup.mp hw
    exact ⟨(⟨z,hz⟩,⟨b,hb⟩,⟨a,ha⟩),by simp [P]; abel⟩
  rw [← avg_surj P onto]
  simp only [avg,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul]
  have eq (z : H) (y : B.ker) (x : A.ker) :
      F (A (P (z,y,x)))*G (B (P (z,y,x))) =
      F (A (z.val+y.val))*G (B (z.val+x.val)) := by
    simp [P,map_add,show A x.val = 0 from x.property,show B y.val = 0 from y.property]
  simp_rw [eq,← mul_sum,← sum_mul,div_mul_div_comm,← sum_div]
  rw [div_div,mul_comm _ (Fintype.card H:ℝ)]

theorem skew_cost (s r h : ℝ) :
    h+min r ((23210*s-8371*r)/20000) ≤ h+23210*s/28371 := add_le_add_right (dispatch s r).1 _

theorem influence_rank [FiniteDimensional Bit U] (A : V →ₗ[Bit] U) (d : U) (ne : d ≠ 0) :
    ∃ L : Dual Bit U, ∃ P : U →ₗ[Bit] U, L d = 1 ∧ P d = 0 ∧
      finrank Bit (P.comp A).range + (if d ∈ A.range then 1 else 0) = finrank Bit A.range := by
  obtain ⟨L,e⟩ := Module.Projective.exists_dual_eq_one Bit ne
  let P := LinearMap.id (R := Bit) (M := U) - L.smulRight d
  let Q := P.comp A.range.subtype
  have zero : P d = 0 := by simp [P,e]
  refine ⟨L,P,e,zero,?_⟩
  have same : (P.comp A).range = Q.range :=
    LinearMap.range_comp_of_range_eq_top Q A.range_rangeRestrict
  rw [same,← Q.finrank_range_add_finrank_ker]
  congr 1
  have rep (x : A.range) (hx : x ∈ Q.ker) : x.val = L x.val • d := by
    have h : P x.val = 0 := hx
    simpa [P,sub_eq_zero] using h
  split
  · rename_i hd
    let v : A.range := ⟨d,hd⟩
    have ker : Q.ker = span Bit {v} := by
      apply le_antisymm
      · intro x hx
        exact mem_span_singleton.mpr ⟨L x.val,Subtype.ext (rep _ hx).symm⟩
      exact span_le.mpr (Set.singleton_subset_iff.mpr zero)
    rw [ker,finrank_span_singleton (show v ≠ 0 from fun h => ne (congrArg Subtype.val h))]
  rename_i hd
  have ker : Q.ker = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have h := rep _ hx
    rcases (show ∀ b : Bit, b = 0 ∨ b = 1 by unfold Bit; decide) (L x.val) with k|k
    · rw [k,zero_smul] at h
      exact Subtype.ext h
    rw [k,one_smul] at h
    exact (hd (h ▸ x.property)).elim
  rw [ker]; simp

theorem embedding [Fintype V] (A : V →ₗ[Bit] U) (P : U →ₗ[Bit] U) (L : Dual Bit U) (d a : U)
    (flip : L d = 1) (keep : P d = 0)
    [Fintype (P.comp A).range] (F : (P.comp A).range → Bit → Bit) :
    ∃ Y : U →ₗ[Bit] (P.comp A).range,
      let C := fun x => F (Y (x-a)) (L (x-a))
      avg (fun x => (value (C (A x+a)+C (A x+a+d)):ℝ)) =
        avg (fun y => (value (F y 0+F y 1):ℝ)) := by
  obtain ⟨R,hR⟩ := (P.comp A).range.subtype.exists_leftInverse_of_injective
    (P.comp A).range.ker_subtype
  refine ⟨R.comp P,?_⟩
  intro C
  rw [← avg_surj (P.comp A).rangeRestrict (LinearMap.range_eq_top.mp
    (P.comp A).range_rangeRestrict)]
  congr 1
  funext x
  have eq : R (P (A x)) = (P.comp A).rangeRestrict x :=
    DFunLike.congr_fun hR ((P.comp A).rangeRestrict x)
  simp only [C,add_sub_cancel_right,add_right_comm (A x) a d,LinearMap.comp_apply,
    map_add,keep,flip,add_zero,eq]
  rcases (show ∀ b : Bit, b = 0 ∨ b = 1 by unfold Bit; decide) (L (A x)) with k|k <;>
    simp [k,bit_cancel,add_comm]

end
end RhoFloor.Track114
