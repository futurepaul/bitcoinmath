module

public import RhoFloor.Frontier.Track61ComplexFermatAndHessAlg

@[expose] public section

namespace RhoFloor.Track64
noncomputable section
open Module Submodule Finset Equiv RhoFloor.Track58 RhoFloor.Track61

open Polynomial Matrix

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private theorem partner (Z : Space I)
    (hs : ∀ x ∈ Z, ∃ p : ℂ[X], (∏ i, (X - C (x i))) = p^2) (a : I) :
    ∃ b, b ≠ a ∧ ∀ x ∈ Z, x a = x b := by
  classical
  by_contra! h
  let pr : I → Dual ℂ (I → ℂ) := fun i => LinearMap.proj i
  let f := fun b : {b // b ≠ a} => pr a - pr b.val
  obtain ⟨x,hx,hn⟩ := Dual.exists_forall_mem_ne_zero_of_forall_exists Z f (by
    intro b
    obtain ⟨y,hy,he⟩ := h _ b.property
    exact ⟨y,hy,sub_ne_zero.mpr he⟩)
  obtain ⟨p,hp⟩ := hs x hx
  rw [← mul_prod_erase _ _ (mem_univ a)] at hp
  have hz := congrArg (eval (x a)) hp
  have h0 : eval (x a) p = 0 := by simpa using hz.symm
  have hd := congrArg (fun q : ℂ[X] => eval (x a) (derivative q)) hp
  simp [derivative_pow,h0,eval_prod] at hd
  exact (prod_ne_zero_iff.mpr (fun b hb => hn ⟨b,(mem_erase.mp hb).1⟩)) hd

private theorem paired (Z : Space I) (hc : Fintype.card I = 2*finrank ℂ Z)
    (hs : ∀ x ∈ Z, ∃ p : ℂ[X], (∏ i, (X - C (x i))) = p^2)
    (P : Pivots Z (finrank ℂ Z)) :
    ∀ b, ∃ j, ∀ x ∈ Z, x b = x (P.a j) := by
  choose b hb he using fun i => partner Z hs (P.a i)
  let g : Fin (finrank ℂ Z) × Bool → I := fun p => if p.2 then b p.1 else P.a p.1
  have hg (p) (x) (hx : x ∈ Z) : x (g p) = x (P.a p.1) := by
    simp only [g]; split <;> first | rfl | exact (he _ x hx).symm
  have hi : Function.Injective g := by
    rintro ⟨i,u⟩ ⟨j,v⟩ h
    have h' := hg (i,u) _ (P.u_mem i)
    rw [h,hg _ _ (P.u_mem i)] at h'
    have hh : j = i := by simpa [P.u_at] using h'
    subst j
    cases u <;> cases v <;> simp [g,hb,Ne.symm (hb i)] at h ⊢
  have ht := (Fintype.bijective_iff_injective_and_card g).mpr ⟨hi,by simp [hc,mul_comm]⟩
  intro a
  obtain ⟨p,rfl⟩ := ht.surjective a
  exact ⟨_,hg p⟩

abbrev Triples (J : Type) := Fin 3 × J → ℂ
def cubicSum (w : J → ℂ) (x : Triples J) := ∑ j, w j * x (0,j) * x (1,j) * x (2,j)

omit [DecidableEq J] in
private theorem no_pairs (w : J → ℂ)
    (hw : ∀ S : Finset J, S.Nonempty → S ≠ univ → ∑ i ∈ S, w i ≠ 0)
    (Z : Space (Fin 3 × J)) (ho : (1 : Triples J) ∈ Z)
    (hz : ∀ x ∈ Z, cubicSum w x = 0) (hm : 3 < finrank ℂ Z)
    (P : Pivots Z (finrank ℂ Z)) (h : ∀ b, ∃ j, ∀ x ∈ Z, x b = x (P.a j)) : False := by
  classical
  choose f hf using h
  let j := (P.a ⟨0,by omega⟩).2
  obtain ⟨i,hi⟩ : ∃ i, ∀ a, f (a,j) ≠ i := by
    by_contra! he
    have hs : Function.Surjective (fun a => f (a,j)) := he
    have ht := Fintype.card_le_of_surjective _ hs
    simp at ht; omega
  let S := univ.filter fun k => ∀ a, f (a,k) ≠ i
  have hj : j ∈ S := mem_filter.mpr ⟨mem_univ _,hi⟩
  have hn : S ≠ univ := by
    intro he
    have hmem : (P.a i).2 ∈ S := he.symm ▸ mem_univ _
    have hit := (mem_filter.mp hmem).2 (P.a i).1
    have hx := hf (P.a i) _ (P.u_mem i)
    simp [P.u_at,hit] at hx
  apply hw S ⟨_,hj⟩ hn
  rw [← hz _ (Z.sub_mem ho (P.u_mem i))]
  unfold S cubicSum
  rw [sum_filter]
  apply sum_congr rfl
  intro k _
  have hu a := (hf (a,k) _ (P.u_mem i)).trans (P.u_at i _)
  simp only [Pi.sub_apply,Pi.one_apply,hu]
  by_cases he : ∀ a, f (a,k) ≠ i
  · simp [he]
  push Not at he
  obtain ⟨a,ha⟩ := he
  rw [ite_eq_right (fun h => h a ha)]
  fin_cases a <;> simp_all

def thirdBlock (w x y z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0,w*z,w*y; w*z,0,w*x; w*y,w*x,0]

private theorem det_third (w x y z : ℂ) :
    (thirdBlock w x y z).det = 2*w^3*x*y*z := by
  simp [thirdBlock,det_fin_three]; ring

def third (w : J → ℂ) (v : Triples J) :=
  blockDiagonal fun j => thirdBlock (w j) (v (0,j)) (v (1,j)) (v (2,j))

omit [Fintype J] in
private theorem third_symm (w : J → ℂ) (v : Triples J) : (third w v)ᵀ = third w v := by
  unfold third
  rw [blockDiagonal_transpose]
  congr 1
  funext j
  ext i k; fin_cases i <;> fin_cases k <;> rfl

private theorem third_det (w : J → ℂ) (v : Triples J) :
    (third w v).det = (∏ i, 2*w i^3) * ∏ i, v i := by
  rw [third,det_blockDiagonal,Fintype.prod_prod_type_right]
  simp only [det_third,Fin.prod_univ_three,prod_mul_distrib]
  ring

private theorem spectral (H S : Matrix I I ℂ) (hh : H.det ≠ 0)
    (x : I → ℂ) (he : ∀ t : ℂ, (t • H - S).det = H.det * ∏ i, (t - x i)) :
    (H⁻¹ * S).charpoly = ∏ i, (X - C (x i)) := by
  apply Polynomial.funext
  intro t
  rw [eval_charpoly,eval_prod]
  simp only [eval_sub,eval_X,eval_C]
  apply mul_left_cancel₀ hh
  rw [← det_mul,Matrix.mul_sub,show scalar I t = t • (1 : Matrix I I ℂ) by ext i j; by_cases h : i=j <;> simp [scalar_apply,h],Matrix.mul_smul,Matrix.mul_one,← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hh),Matrix.one_mul,he]

theorem singleCubicMonomial_hessOp_charpoly (x y z : ℂ) :
    ((thirdBlock 1 1 1 1)⁻¹ * thirdBlock 1 x y z).charpoly =
      (X - C x)*(X - C y)*(X - C z) := by
  rw [spectral _ _ (by norm_num [det_third]) ![x,y,z]]
  · simp [Fin.prod_univ_three,mul_assoc]
  intro t
  have he : t • thirdBlock 1 1 1 1 - thirdBlock 1 x y z =
      thirdBlock 1 (t-x) (t-y) (t-z) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [thirdBlock]
  rw [he]
  simp [det_third,Fin.prod_univ_three]; ring

private theorem third_polar (w : J → ℂ) (v x y : Triples J) :
    x ⬝ᵥ third w v *ᵥ y = cubicSum w (v+x+y) - cubicSum w (v+x) -
      cubicSum w (x+y) - cubicSum w (v+y) + cubicSum w x + cubicSum w y + cubicSum w v := by
  have hh (i : Fin 3) (j : J) : (third w v *ᵥ y) (i,j) =
      ∑ a : Fin 3, thirdBlock (w j) (v (0,j)) (v (1,j)) (v (2,j)) i a * y (a,j) := by
    simp [Matrix.mulVec,dotProduct,third,Fintype.sum_prod_type,blockDiagonal_apply]
  rw [dotProduct,Fintype.sum_prod_type_right]
  unfold cubicSum
  simp only [← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  simp [hh,Fin.sum_univ_succ,thirdBlock]
  ring

private theorem cubic_cap (w : J → ℂ) (hw : ∀ j, w j ≠ 0)
    (hs : ∀ S : Finset J, S.Nonempty → S ≠ univ → ∑ i ∈ S, w i ≠ 0)
    (Z : Space (Fin 3 × J)) (ho : (1 : Triples J) ∈ Z)
    (hz : ∀ x ∈ Z, cubicSum w x = 0) (hm : 3 < finrank ℂ Z)
    (hc : Fintype.card (Fin 3 × J) = 2*finrank ℂ Z) : False := by
  let H := third w 1
  have hi : H.det ≠ 0 := by simp [H,third_det,prod_ne_zero_iff,hw]
  have zero (v x y : Triples J) (hv : v ∈ Z) (hx : x ∈ Z) (hy : y ∈ Z) :
      x ⬝ᵥ third w v *ᵥ y = 0 := by
    rw [third_polar,hz _ (add_mem (add_mem hv hx) hy),hz _ (add_mem hv hx),
      hz _ (add_mem hx hy),hz _ (add_mem hv hy),hz _ hx,hz _ hy,hz _ hv]
    ring
  have iso (x y : Z) : x.val ⬝ᵥ H *ᵥ y.val = 0 := zero _ _ _ ho x.property y.property
  obtain ⟨a,e,he⟩ := information_set Z id (fun x _ h => funext h)
  let P : Pivots Z (finrank ℂ Z) := ⟨a,e,he⟩
  refine no_pairs w hs Z ho hz hm P (paired Z hc ?_ P)
  intro v hv
  let S := third w v
  let M := H⁻¹ * S
  have hM : H*M = S := by
    rw [show M = H⁻¹*S from rfl,← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hi),Matrix.one_mul]
  have hH : Hᵀ = H := third_symm _ _
  have ha : H*M = Mᵀ*H := by
    have hh := congrArg Matrix.transpose hM
    rw [transpose_mul,hH,show Sᵀ = S from third_symm _ _] at hh
    exact hM.trans hh.symm
  let B := H.toBilin'.toDual (Matrix.nondegenerate_of_det_ne_zero hi).toBilin'
  have hB (x y : Triples J) : B x y = x ⬝ᵥ H *ᵥ y := toBilin'_apply' _ _ _
  have hmz (x) (hx : x ∈ Z) : M.mulVecLin x ∈ Z := by
    rw [← B.symm_apply_apply (M.mulVecLin x)]
    apply (lagrangian_closure B Z (by rw [Module.finrank_pi,hc])
      (fun a b => (hB _ _).trans (iso a b)) _).mpr
    intro y
    rw [hB,mulVecLin_apply,dotProduct_mulVec,← mulVec_transpose,hH,mulVec_mulVec,hM,
      dotProduct_comm]
    exact zero _ _ _ hv y.property hx
  refine ⟨_,Eq.trans ?_ (lagrangian_hessianAlgebra_charpoly_sq H M hi hH Z hc iso ha hmz)⟩
  symm
  apply spectral _ _ hi
  intro t
  have he' : t • H - S = third w (fun i => t - v i) := by
    unfold H S third
    rw [← blockDiagonal_smul,← blockDiagonal_sub]
    congr 1
    funext j
    simp only [Pi.sub_apply,Pi.smul_apply,Pi.one_apply]
    ext i k; fin_cases i <;> fin_cases k <;> simp [thirdBlock] <;> ring
  rw [he',third_det]
  simp [H,third_det]

def sumDisjointCubicsForm (k : ℕ) : Triples (Fin k) → ℂ := cubicSum 1

private theorem cubic_bound (k : ℕ) (hk : 4 ≤ k) (heven : Even k)
    (w : Fin k → ℂ) (hw : ∀ j, w j ≠ 0) (h0 : ∑ j, w j = 0)
    (hs : ∀ S : Finset (Fin k), S.Nonempty → S ≠ univ → ∑ i ∈ S, w i ≠ 0) :
    ((3*k/2+1 : ℕ) : ℕ∞) ≤ borderDC ℂ (sumDisjointCubicsForm k) := by
  let L : Triples (Fin k) →ₗ[ℂ] Triples (Fin k) := {
    toFun x i := if i.1 = 0 then w i.2 * x i else x i
    map_add' x y := by ext i; simp [mul_add]; split <;> simp
    map_smul' c x := by ext i; simp; split <;> ring }
  have hi : Function.Injective L := by
    intro x y h
    funext i
    have hh := congrFun h i
    by_cases he : i.1 = 0 <;> simpa [L,he,hw] using hh
  have eq (x) : sumDisjointCubicsForm k (L x) = cubicSum w x := by
    simp [sumDisjointCubicsForm,cubicSum,L]
  let j : Fin k := ⟨0,by omega⟩
  let u : Triples (Fin k) := Pi.single (0,j) 1
  have hp : SmoothZero (sumDisjointCubicsForm k) (L 1) := by
    refine ⟨by simp [eq,cubicSum,h0],L u,w j,hw j,?_⟩
    have hl (t : ℂ) : sumDisjointCubicsForm k (L 1 + t • L u) = t * w j := by
      rw [← map_smul,← map_add,eq]
      simp [cubicSum,u,Pi.single_apply,mul_add,sum_add_distrib,h0,mul_comm]
    simp_rw [hl]
    simpa using (hasDerivAt_id' (0:ℂ)).mul_const (w j)
  have ha : alphaLin ℂ (sumDisjointCubicsForm k) (L 1) ≤ 3*k/2-1 := by
    apply csSup_le'
    rintro _ ⟨W,hW,hz,rfl⟩
    by_contra! h
    let E := LinearEquiv.ofBijective L ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
    have ho : 1 ∈ W.map E.symm.toLinearMap := ⟨_,hW,E.symm_apply_apply 1⟩
    have he := (W.equivMapOfInjective _ E.symm.injective).finrank_eq
    obtain ⟨Z,hZ,h1,hd⟩ := pointed_subspace ho (by omega : 0 < 3*k/2) ((show 3*k/2 ≤ finrank ℂ W by omega).trans he.le)
    apply cubic_cap w hw hs Z h1 _ (by rw [hd]; omega) (by
      rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,hd]
      obtain ⟨m,hm⟩ := heven; omega)
    intro x hx
    obtain ⟨y,hy,rfl⟩ := hZ hx
    rw [← eq]
    change sumDisjointCubicsForm k (E (E.symm y)) = _
    rw [E.apply_symm_apply]; exact hz _ hy
  have hom (t : ℂ) (x) : sumDisjointCubicsForm k (t • x) = t^3 * sumDisjointCubicsForm k x := by
    simp [sumDisjointCubicsForm,cubicSum,mul_sum]
    apply sum_congr rfl; intros; ring
  refine le_trans ?_ (grassmannian_linearSubspace_border_dc_lb
    (by unfold sumDisjointCubicsForm cubicSum; fun_prop) hom hp)
  rw [Nat.cast_le,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  omega

theorem complex_sumDisjointCubics_border_dc_gt_half (k : ℕ) (hk : 4 ≤ k) (heven : Even k) :
    ((3*k/2+1 : ℕ) : ℕ∞) ≤ borderDC ℂ (sumDisjointCubicsForm k) := by
  cases k with
  | zero => omega
  | succ m =>
    let e : Fin (m+1) ≃ Ix m := finSuccEquivLast
    apply cubic_bound _ hk heven (binaryWeight m ∘ e) (fun i => binaryWeight_ne (by omega) _)
      ((e.sum_comp _).trans (binaryWeight_sum _))
    intro S hn ht
    have he : S.map e.toEmbedding ≠ univ := by
      intro h
      apply ht
      apply eq_of_subset_of_card_le (subset_univ _)
      have hh := congrArg Finset.card h
      simpa [Ix] using hh.ge
    simpa using subset_sum_free (S.map e.toEmbedding) hn.map he

end
end RhoFloor.Track64
