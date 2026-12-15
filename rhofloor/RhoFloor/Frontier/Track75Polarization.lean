import RhoFloor.Frontier.Track75Pencils
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Ordinary homogeneous cubics and polarization in characteristic prime to six. -/
noncomputable section
namespace RhoFloor.Track75
open Module MvPolynomial Submodule

variable {K I J V : Type} [Field K]

abbrev Forms (V K : Type) [Field K] (n : ℕ) := homogeneousSubmodule V K n

def formCube (a : Forms V K 1) : Forms V K 3 :=
  ⟨a.val^3, by simpa using ((mem_homogeneousSubmodule _ _).mp a.property).pow 3⟩

private theorem polarize (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (a b c : Forms V K 1) :
    a.val*b.val*c.val ∈ span K (Set.range fun x : Forms V K 1 => x.val^3) := by
  let U := span K (Set.range fun x : Forms V K 1 => x.val^3)
  have h (x : Forms V K 1) : x.val^3 ∈ U := subset_span ⟨x,rfl⟩
  have e := U.add_mem (U.add_mem (U.add_mem (U.sub_mem (U.sub_mem
    (U.sub_mem (h (a+b+c)) (h (a+b))) (h (b+c))) (h (a+c))) (h a)) (h b)) (h c)
  simp only [Submodule.coe_add] at e
  apply (U.smul_mem_iff (mul_ne_zero h2 h3)).mp
  convert e using 1
  rw [smul_eq_C_mul,map_mul,map_ofNat,map_ofNat]
  ring

variable [Fintype V]

theorem ordinary_span (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (f : Forms V K 3) :
    f.val ∈ span K (Set.range fun x : Forms V K 1 => x.val^3) := by
  classical
  let U := span K (Set.range fun x : Forms V K 1 => x.val^3)
  have hf := (mem_homogeneousSubmodule _ _).mp f.property
  rw [← U.smul_mem_iff h3, ← Nat.cast_ofNat (R := K) (n := 3),
    Nat.cast_smul_eq_nsmul, ← hf.sum_X_mul_pderiv]
  refine U.sum_mem fun i _ => ?_
  have hg : (pderiv i f.val).IsHomogeneous 2 := hf.pderiv
  rw [← U.smul_mem_iff h2, ← Nat.cast_ofNat (R := K) (n := 2),
    ← mul_smul_comm, Nat.cast_smul_eq_nsmul, ← hg.sum_X_mul_pderiv,Finset.mul_sum]
  refine U.sum_mem fun j _ => ?_
  rw [← mul_assoc]
  exact polarize h2 h3 ⟨X i,isHomogeneous_X K i⟩ ⟨X j,isHomogeneous_X K j⟩
    ⟨_,hg.pderiv⟩

private def formTri {W : Type} [AddCommGroup W] [Module K W]
    (L : MvPolynomial V K →ₗ[K] W) : Tri K (Forms V K 1) W where
  toFun a := LinearMap.mk₂ K (fun b c => L (a.val*b.val*c.val))
    (by intros; simp only [coe_add,mul_add,add_mul,map_add])
    (by intros; simp only [coe_smul,mul_smul_comm,smul_mul_assoc,map_smul])
    (by intros; simp only [coe_add,mul_add,map_add])
    (by intros; simp only [coe_smul,mul_smul_comm,map_smul])
  map_add' := by
    intro a b
    apply LinearMap.ext
    intro c
    apply LinearMap.ext
    intro d
    simp only [coe_add, LinearMap.add_apply, LinearMap.mk₂_apply,add_mul,map_add]
  map_smul' := by
    intro r a
    apply LinearMap.ext
    intro b
    apply LinearMap.ext
    intro c
    simp only [RingHom.id_apply,coe_smul, LinearMap.smul_apply, LinearMap.mk₂_apply,
      smul_mul_assoc,map_smul]

theorem ordinary_egow [Fintype I] [Fintype J] {s : ℕ} (size : ArcSize K s)
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (L : Forms V K 3 →ₗ[K] Matrix I J K)
    (hs : ∀ a, (L (formCube a)).rank ≤ s) (f : Forms V K 3) :
    (L f).rank ≤ 2*Fintype.card V*s := by
  classical
  obtain ⟨g,hg⟩ := L.exists_extend
  rw [← hg] at hs ⊢
  let M := (Matrix.mulVecBilin K K).comp g
  have eq (x : Forms V K 1) : formTri M x x x = M (x.val^3) := by
    change M (x.val*x.val*x.val) = _
    rw [pow_succ, sq]
  have h := Submodule.mem_map_of_mem (f := M) (ordinary_span h2 h3 f)
  rw [Submodule.map_span, ← Set.range_comp] at h
  have hm : M f.val ∈ span K (Set.range fun x => formTri M x x x) := by
    simp only [eq]
    exact h
  have : Module.Finite K (Forms V K 1) := by
    rw [Forms, homogeneousSubmodule_one_eq_span_X]
    exact Module.Finite.span_of_finite K (Set.finite_range X)
  have dim : finrank K (Forms V K 1) ≤ Fintype.card V := by
    rw [Forms, homogeneousSubmodule_one_eq_span_X]
    exact finrank_range_le_card (R := K) X
  apply (veronese_bound (formTri M) size _ hm).trans
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ dim)
  · intro a
    rw [eq]
    exact hs a

end RhoFloor.Track75
