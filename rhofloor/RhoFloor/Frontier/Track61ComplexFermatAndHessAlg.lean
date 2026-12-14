module

public import RhoFloor.Frontier.Track61FermatBound

@[expose] public section

namespace RhoFloor.Track61
noncomputable section
open Module Submodule Finset Equiv RhoFloor.Track58

open Matrix
variable {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]

theorem triangular_dual (A : End ℂ E) (T : End ℂ (E × Dual ℂ E))
    (hl : ∀ x, T (x,0) = (A x,0))
    (hr : ∀ y, (T (0,y)).2 = Dual.transpose A y) :
    T.charpoly = A.charpoly ^ 2 := by
  classical
  let b := Module.finBasis ℂ E
  let c := b.dualBasis
  let D := LinearMap.toMatrix b b A
  let B := Matrix.of fun i j => b.repr (T (0,c j)).1 i
  have ht : LinearMap.toMatrix (b.prod c) (b.prod c) T = fromBlocks D B 0 Dᵀ := by
    have he : Dᵀ = LinearMap.toMatrix c c (Dual.transpose A) :=
      (LinearMap.toMatrix_transpose A).symm
    rw [he]
    ext (i|i) (j|j) <;>
      simp [LinearMap.toMatrix_apply,Basis.prod_apply,hl,hr,D,B]
  rw [← LinearMap.charpoly_toMatrix T (b.prod c),ht,charpoly_fromBlocks_zero₂₁,
    charpoly_transpose,sq]
  simp [D]

/-- Choose a section of the perfect pairing with Z. Its image gives
the complementary block. Only the off-diagonal pairing is needed. -/
theorem lagrangian_split (Z : Submodule ℂ E) (hd : finrank ℂ E = 2 * finrank ℂ Z)
    (F : E →ₗ[ℂ] Dual ℂ Z) (hs : Function.Surjective F)
    (hz : ∀ x : Z, F x = 0) :
    ∃ e : (Z × Dual ℂ Z) ≃ₗ[ℂ] E, (∀ x, e (x,0) = x.val) ∧
      ∀ x, (e.symm x).2 = F x := by
  obtain ⟨g,hg⟩ := LinearMap.exists_rightInverse_of_surjective F (LinearMap.range_eq_top.mpr hs)
  let L : (Z × Dual ℂ Z) →ₗ[ℂ] E := Z.subtype.coprod g
  have hf (x : Z × Dual ℂ Z) : F (L x) = x.2 := by
    change F (x.1.val + g x.2) = _
    rw [map_add,hz,zero_add]
    exact DFunLike.congr_fun hg x.2
  have hi : Function.Injective L := by
    rintro ⟨x,y⟩ ⟨x',y'⟩ h
    have hy : y = y' := (hf (x,y)).symm.trans ((congrArg F h).trans (hf (x',y')))
    subst y'
    change x.val + g y = x'.val + g y at h
    exact Prod.ext (Subtype.ext (add_right_cancel h)) rfl
  have ht : L.range = ⊤ := eq_of_le_of_finrank_le le_top (by
    rw [finrank_top,LinearMap.finrank_range_of_inj hi,Module.finrank_prod,
      Subspace.dual_finrank_eq,hd,two_mul])
  let e := LinearEquiv.ofBijective L ⟨hi,LinearMap.range_eq_top.mp ht⟩
  refine ⟨e,fun x => ?_,fun x => ?_⟩
  · change x.val + g 0 = _
    rw [map_zero,add_zero]
  · exact (hf (e.symm x)).symm.trans (congrArg F (e.apply_symm_apply x))

/-- Any polarization that vanishes when its last argument lies in Z
lands in Z upon raising that argument by the nondegenerate pairing. -/
theorem lagrangian_closure (H : E ≃ₗ[ℂ] Dual ℂ E)
    (Z : Submodule ℂ E) (hd : finrank ℂ E = 2 * finrank ℂ Z)
    (hz : ∀ x y : Z, H x y = 0) (l : Dual ℂ E) :
    H.symm l ∈ Z ↔ ∀ y : Z, l y = 0 := by
  let F := Z.subtype.dualMap.comp H.toLinearMap
  have hs : Function.Surjective F :=
    (LinearMap.dualMap_surjective_iff.mpr Z.subtype_injective).comp H.surjective
  have hk : Z ≤ F.ker := fun x hx => LinearMap.ext (hz ⟨x,hx⟩)
  have hr := F.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,Subspace.dual_finrank_eq,hd] at hr
  have he : Z = F.ker := eq_of_le_of_finrank_le hk (by omega)
  have hmem : H.symm l ∈ Z ↔ F (H.symm l) = 0 := by
    exact (SetLike.ext_iff.mp he _).trans LinearMap.mem_ker
  rw [hmem]
  have hf : F (H.symm l) = Z.subtype.dualMap l :=
    congrArg Z.subtype.dualMap (H.apply_symm_apply l)
  rw [hf]
  exact ⟨fun h y => DFunLike.congr_fun h y,fun h => LinearMap.ext h⟩

theorem lagrangian_operator (H : E ≃ₗ[ℂ] Dual ℂ E)
    (Z : Submodule ℂ E) (hd : finrank ℂ E = 2 * finrank ℂ Z)
    (hz : ∀ x y : Z, H x y = 0) (M : End ℂ E)
    (ha : ∀ x y, H (M x) y = H x (M y)) (hm : ∀ x ∈ Z, M x ∈ Z) :
    M.charpoly = (M.restrict hm).charpoly ^ 2 := by
  let F := Z.subtype.dualMap.comp H.toLinearMap
  have hs : Function.Surjective F :=
    (LinearMap.dualMap_surjective_iff.mpr Z.subtype_injective).comp H.surjective
  obtain ⟨e,he,hf⟩ := lagrangian_split Z hd F hs (fun x => LinearMap.ext (hz x))
  rw [← e.symm.charpoly_conj M]
  apply triangular_dual
  · intro x
    change e.symm (M (e (x,0))) = _
    rw [he,LinearEquiv.symm_apply_eq,he]
    rfl
  · intro y
    change (e.symm (M (e (0,y)))).2 = _
    rw [hf]
    have hh := hf (e (0,y))
    rw [e.symm_apply_apply] at hh
    change y = F (e (0,y)) at hh
    apply LinearMap.ext
    intro z
    exact (ha (e (0,y)) z).trans (DFunLike.congr_fun hh.symm (M.restrict hm z))

theorem lagrangian_hessianAlgebra_charpoly_sq {I : Type} [Fintype I] [DecidableEq I]
    (H M : Matrix I I ℂ) (hinv : H.det ≠ 0) (_hsym : Hᵀ = H)
    (Z : Space I) (hd : Fintype.card I = 2 * finrank ℂ Z)
    (hz : ∀ x y : Z, x.val ⬝ᵥ H *ᵥ y.val = 0)
    (ha : H * M = Mᵀ * H) (hm : ∀ x ∈ Z, M.mulVecLin x ∈ Z) :
    M.charpoly = (M.mulVecLin.restrict hm).charpoly ^ 2 := by
  let B := H.toBilin'.toDual (Matrix.nondegenerate_of_det_ne_zero hinv).toBilin'
  have he (x y : I → ℂ) : B x y = x ⬝ᵥ H *ᵥ y := toBilin'_apply' _ _ _
  rw [← charpoly_mulVecLin]
  apply lagrangian_operator B Z (by rw [Module.finrank_pi,hd]) _ M.mulVecLin _ hm
  · intro x y; rw [he]; exact hz x y
  · intro x y
    rw [he,he,mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,ha,← mulVec_mulVec,
      dotProduct_mulVec x,vecMul_transpose]

theorem even_fermat_corollary (m d : ℕ) (hm : 2 ≤ m) (hd : 3 ≤ d) :
    ((m+1 : ℕ) : ℕ∞) ≤ borderDC ℂ (fermatForm d (2*m)) := by
  refine le_trans ?_ (complex_fermat_asymptotic_border_dc_lb d (2*m) hd (by omega))
  rw [Nat.cast_le,le_min_iff]
  refine ⟨by omega,?_⟩
  rw [Nat.le_div_iff_mul_le (by omega)]
  nlinarith

end
end RhoFloor.Track61
