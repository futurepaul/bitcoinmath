module

public import Mathlib

/-! Determinantal degenerations, Jacobian symmetries, and the first Koszul flattening. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Frontier.Track54
open Matrix Module MvPolynomial
variable {ι K R : Type*} [Fintype ι] [DecidableEq ι] [Field K] [CommRing R] {s : ℕ}

section Hessian
def Hess (p : MvPolynomial ι R) : Matrix ι ι (MvPolynomial ι R) :=
  Matrix.of fun i j => pderiv i (pderiv j p)

def hessian (p : MvPolynomial ι R) (x : ι → R) : Matrix ι ι R :=
  (eval x).mapMatrix (Hess p)

def pencil (A : Matrix (Fin s) (Fin s) R) (B : ι → Matrix (Fin s) (Fin s) R) :
    Matrix (Fin s) (Fin s) (MvPolynomial ι R) :=
  Matrix.of fun i j => C (A i j) + ∑ k, C (B k i j) * X k

def plane (x u v : ι → K) (i : ι) : MvPolynomial Bool K :=
  C (x i) + C (u i) * X false + C (v i) * X true

private lemma plane_deriv (x u v : ι → K) (b : Bool) (p : MvPolynomial ι K) :
    pderiv b (aeval (plane x u v) p) =
      ∑ i, C ((if b then v else u) i) * aeval (plane x u v) (pderiv i p) := by
  have hp (i) : pderiv b (plane x u v i) = C ((if b then v else u) i) := by
    cases b <;> simp [plane,pderiv_X]
  induction p using MvPolynomial.induction_on with
  | C => simp
  | add p q hp hq => simp only [map_add,hp,hq,mul_add,Finset.sum_add_distrib]
  | mul_X p j ih =>
    simp only [map_mul,aeval_X,pderiv_mul,hp,ih,pderiv_X,Pi.single_apply,map_add,
      mul_add,Finset.sum_add_distrib,← mul_assoc,Finset.sum_mul]
    simp [apply_ite, mul_comm]

private lemma plane_zero (x u v : ι → K) (p : MvPolynomial ι K)
    (h : aeval (plane x u v) p = 0) :
    u ⬝ᵥ (hessian p x *ᵥ v) = 0 := by
  have he : (eval (0 : Bool → K)).comp (aeval (plane x u v)).toRingHom = eval x := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp [plane]
  have ev (q : MvPolynomial ι K) : eval (0 : Bool → K) (aeval (plane x u v) q) = eval x q :=
    DFunLike.congr_fun he q
  have hd := congrArg (fun q => eval (0 : Bool → K) (pderiv false (pderiv true q))) h
  simp only [plane_deriv,map_sum,pderiv_mul,pderiv_C,zero_mul,zero_add,map_mul,eval_C,ev,
    map_zero,Finset.mul_sum,Bool.false_eq_true,↓reduceIte] at hd
  simp only [hessian,Hess,RingHom.mapMatrix_apply,Matrix.map_apply,of_apply,
    mulVec,dotProduct,Finset.mul_sum]
  rw [Finset.sum_comm] at hd
  convert hd using 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [DecidableEq ι] in
private lemma isotropic_bound (H : Matrix ι ι K) (L : Matrix (Fin s) ι K)
    (h : ∀ u v, L *ᵥ u = 0 → L *ᵥ v = 0 → u ⬝ᵥ (H *ᵥ v) = 0) : H.rank ≤ 2*s := by
  let W := LinearMap.ker L.mulVecLin
  let d := finrank K W
  let e : (Fin d → K) ≃ₗ[K] W := (Module.finBasis K W).equivFun.symm
  let B := LinearMap.toMatrix' (W.subtype.comp e.toLinearMap)
  have hb (z) : B *ᵥ z = (e z).val := LinearMap.toMatrix'_mulVec _ _
  have hr : B.rank = d := by
    have hi : Function.Injective B.mulVecLin := by
      intro x y he
      rw [mulVecLin_apply,mulVecLin_apply,hb,hb] at he
      exact e.injective (Subtype.ext he)
    rw [Matrix.rank,LinearMap.finrank_range_of_inj hi,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  have hc (i) : L *ᵥ B.col i = 0 := by
    simpa [mulVec_single] using (show L *ᵥ (B *ᵥ Pi.single i 1) = 0 from
      by rw [hb]; exact (e _).property)
  have hz : Bᵀ * (H * B) = 0 := by
    ext i j
    exact h _ _ (hc i) (hc j)
  have h0 := rank_add_rank_le_card_of_mul_eq_zero hz
  rw [rank_transpose,hr] at h0
  have h1 := rank_mul_ge H B
  rw [hr] at h1
  have h2 : L.rank + d = Fintype.card ι := by
    simpa [Matrix.rank,d,W] using L.mulVecLin.finrank_range_add_finrank_ker
  have h3 : L.rank ≤ s := by simpa using L.rank_le_card_height
  omega

omit [DecidableEq ι] in
private lemma eval_pencil (A : Matrix (Fin s) (Fin s) K)
    (B : ι → Matrix (Fin s) (Fin s) K) (x : ι → K) :
    (eval x).mapMatrix (pencil A B) = A + ∑ k, x k • B k := by
  ext i j
  simp [pencil,Matrix.sum_apply,mul_comm]

omit [DecidableEq ι] in
private lemma plane_pencil (A : Matrix (Fin s) (Fin s) K)
    (B : ι → Matrix (Fin s) (Fin s) K) (x u v : ι → K) :
    (aeval (plane x u v)).toRingHom.mapMatrix (pencil A B) =
      (A + ∑ k, x k • B k).map (C : K →+* MvPolynomial Bool K) +
      (X false : MvPolynomial Bool K) • (∑ k, u k • B k).map (C : K →+* MvPolynomial Bool K) + (X true : MvPolynomial Bool K) • (∑ k, v k • B k).map (C : K →+* MvPolynomial Bool K) := by
  ext i j : 2
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,pencil,of_apply,AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom,map_sum,map_add,map_mul,aeval_C,aeval_X,plane,Matrix.add_apply,Matrix.smul_apply,MvPolynomial.algebraMap_eq,
    Matrix.sum_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  simp only [mul_comm,mul_left_comm,add_assoc]

/-- This applies to any affine section, including the universal matrix of variables. -/
theorem det_s_singular_hessian_rank_le_two_mul_s
    (A : Matrix (Fin s) (Fin s) K) (B : ι → Matrix (Fin s) (Fin s) K) (x : ι → K)
    (hs : eval x (pencil A B).det = 0) : (hessian (pencil A B).det x).rank ≤ 2*s := by
  rw [RingHom.map_det,eval_pencil] at hs
  obtain ⟨w,hw,hM⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hs
  let L := Matrix.of fun i k => (B k *ᵥ w) i
  have hl (u : ι → K) (hu : L *ᵥ u = 0) : (∑ k, u k • B k) *ᵥ w = 0 := by
    rw [Matrix.sum_mulVec]
    ext i
    simpa [L,mulVec,dotProduct,Finset.mul_sum,mul_assoc,mul_comm,mul_left_comm] using congrFun hu i
  apply isotropic_bound _ L
  intro u v hu hv
  apply plane_zero
  change (aeval (plane x u v)).toRingHom (pencil A B).det = 0
  rw [RingHom.map_det,plane_pencil]
  let c : K →+* MvPolynomial Bool K := C
  have hm (M : Matrix (Fin s) (Fin s) K) (h : M *ᵥ w = 0) : M.map c *ᵥ c ∘ w = 0 := by
    ext i
    rw [← RingHom.map_mulVec,h]
    simp
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨c ∘ w,fun e => hw (funext fun i => MvPolynomial.C_injective Bool K (by simpa [c] using congrFun e i)),?_⟩
  rw [add_mulVec,add_mulVec,smul_mulVec,smul_mulVec,hm _ hM,hm _ (hl _ hu),hm _ (hl _ hv)]
  simp

end Hessian

section Border

universe u
/-- A determinantal degeneration over a local GCD domain. This includes DVRs,
with poles allowed in every entry of the generic pencil. -/
structure Place (k : Type u) [Field k] where
  O : Type u
  E : Type u
  [ring : CommRing O]
  [dom : IsDomain O]
  [gcd : IsGCDMonoid O]
  [field : Field E]
  reduce : O →+* E
  [localMap : IsLocalHom reduce]
  embed : k →+* E

attribute [instance] Place.ring Place.dom Place.gcd Place.field Place.localMap

variable {k : Type u} [Field k]
def BorderDet (p : MvPolynomial ι k) (s : ℕ) : Prop :=
  ∃ (V : Place k) (q : MvPolynomial ι V.O)
    (A : Matrix (Fin s) (Fin s) (FractionRing V.O))
    (B : ι → Matrix (Fin s) (Fin s) (FractionRing V.O)),
    MvPolynomial.map V.reduce q = MvPolynomial.map V.embed p ∧
    MvPolynomial.map (algebraMap V.O (FractionRing V.O)) q = (pencil A B).det

def borderDetComplexity (p : MvPolynomial ι k) : ℕ∞ :=
  ⨅ s : ℕ, ⨅ _ : BorderDet p s, (s : ℕ∞)

def hessDet (p : MvPolynomial ι R) := (Hess p).det

omit [Fintype ι] [DecidableEq ι] in
lemma transport {S T : Type*} [CommRing S] [CommRing T] (φ : R →+* S)
    (ψ : MvPolynomial ι R →+* T) (γ : S →+* T) (hc : ∀ r, ψ (C r) = γ (φ r))
    (p : MvPolynomial ι R) :
    ψ p = eval₂Hom γ (fun i => ψ (X i)) (MvPolynomial.map φ p) := by
  let e := eval₂Hom γ (fun i => ψ (X i))
  have he : ψ = e.comp (MvPolynomial.map φ) := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp [e,hc]
  exact DFunLike.congr_fun he p

lemma map_hessDet {S : Type*} [CommRing S] (φ : R →+* S) (p : MvPolynomial ι R) :
    MvPolynomial.map φ (hessDet p) = hessDet (MvPolynomial.map φ p) := by
  rw [hessDet,RingHom.map_det,hessDet]
  congr 1
  ext i j : 2
  simp [Hess,pderiv_map]

theorem singular_radical (A : Matrix (Fin s) (Fin s) K)
    (B : ι → Matrix (Fin s) (Fin s) K) (hs : 2*s < Fintype.card ι) :
    hessDet (pencil A B).det ∈ (Ideal.span {(pencil A B).det}).radical := by
  let p := (pencil A B).det
  rw [Ideal.radical_eq_sInf,Ideal.mem_sInf]
  intro J hJ
  have : J.IsPrime := hJ.2
  let L := FractionRing (MvPolynomial ι K ⧸ J)
  let φ := (algebraMap _ L).comp (Ideal.Quotient.mk J)
  let γ := φ.comp C
  let x := fun i => φ (X i)
  have ht (q : MvPolynomial ι K) : φ q = eval x (MvPolynomial.map γ q) := by
    have e : φ = (eval x).comp (MvPolynomial.map γ) := by
      apply MvPolynomial.ringHom_ext <;> intro i <;> simp [γ,x]
    exact DFunLike.congr_fun e q
  have he : MvPolynomial.map γ p = (pencil (A.map γ) (fun i => (B i).map γ)).det := by
    unfold p
    rw [RingHom.map_det]
    congr 1
    ext i j : 2
    simp [pencil]
  have hz (q : MvPolynomial ι K) : φ q = 0 ↔ q ∈ J := by
    rw [show φ q = algebraMap _ L (Ideal.Quotient.mk J q) from rfl,
      map_eq_zero_iff _ (IsFractionRing.injective _ L),Ideal.Quotient.eq_zero_iff_mem]
  have hp := (hz p).mpr (hJ.1 (Ideal.subset_span rfl))
  rw [ht,he] at hp
  have h := det_s_singular_hessian_rank_le_two_mul_s _ _ _ hp
  change hessDet p ∈ J
  rw [← hz,ht,map_hessDet,he,hessDet,RingHom.map_det]
  by_contra hne
  exact hs.not_ge ((Matrix.rank_of_det_ne_zero hne).symm.le.trans h)

abbrev Nine := Fin 9
def perm3 (R : Type*) [CommRing R] : MvPolynomial Nine R :=
  X 0 * (X 4 * X 8 + X 5 * X 7) + X 1 * (X 3 * X 8 + X 5 * X 6) +
  X 2 * (X 3 * X 7 + X 4 * X 6)

def tiny : Nine → ℤ := ![1,-1,-1,-1,1,1,1,-1,2]
def unitPoint : Nine → ℤ := ![1,0,0,0,1,0,0,0,1]
def across (R : Type*) [CommRing R] : MvPolynomial Nine R →+* Polynomial R :=
  eval₂Hom Polynomial.C fun i =>
    Polynomial.C (tiny i : R) + Polynomial.X * Polynomial.C ((unitPoint i : R) - tiny i)

lemma across_map {S : Type*} [CommRing S] (φ : R →+* S) (q : MvPolynomial Nine R) :
    Polynomial.map φ (across R q) = across S (MvPolynomial.map φ q) := by
  have e : (Polynomial.mapRingHom φ).comp (across R) = (across S).comp (MvPolynomial.map φ) := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp [across]
  exact DFunLike.congr_fun e q

lemma across_zero (p : MvPolynomial Nine R) :
    (across R p).eval 0 = eval (fun i => (tiny i : R)) p := by
  have e : (Polynomial.evalRingHom (0:R)).comp (across R) = eval (fun i => (tiny i : R)) := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp [across]
  exact DFunLike.congr_fun e p

lemma across_one : (across R (perm3 R)).eval 1 = 1 := by
  simp [perm3,across,unitPoint,tiny]

lemma perm3_tiny_zero : eval (fun i => (tiny i : R)) (perm3 R) = 0 := by
  simp [perm3,tiny]
  ring

theorem border_specialization (hs : 2*s < 9) (h : BorderDet (perm3 k) s) :
    eval (fun i => (tiny i : k)) (hessDet (perm3 k)) = 0 := by
  obtain ⟨V,q,A,B,hr,hg⟩ := h
  have hm {S : Type u} [CommRing S] (f : k →+* S) :
      MvPolynomial.map f (perm3 k) = perm3 S := by simp [perm3]
  rw [hm V.embed] at hr
  have hp : (across V.O q).IsPrimitive := by
    apply Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mpr
    intro r hd
    have ht := map_dvd ((Polynomial.evalRingHom 1).comp (Polynomial.mapRingHom V.reduce)) hd
    simp only [RingHom.comp_apply,Polynomial.coe_mapRingHom,Polynomial.coe_evalRingHom,
      Polynomial.map_C,Polynomial.eval_C,across_map,hr,across_one] at ht
    exact isUnit_of_map_unit V.reduce _ (isUnit_of_dvd_one ht)
  obtain ⟨m,hd⟩ := Ideal.mem_radical_iff.mp (singular_radical A B (by simpa [Nine] using hs))
  rw [← hg,← map_hessDet,Ideal.mem_span_singleton] at hd
  have hdiv : across V.O q ∣ (across V.O (hessDet q))^m := by
    apply hp.dvd_of_fraction_map_dvd_fraction_map (K := FractionRing V.O)
    simpa only [Polynomial.map_pow,across_map,map_pow] using map_dvd (across (FractionRing V.O)) hd
  have hz := map_dvd ((Polynomial.evalRingHom 0).comp (Polynomial.mapRingHom V.reduce)) hdiv
  simp only [map_pow,RingHom.comp_apply,Polynomial.coe_mapRingHom,Polynomial.coe_evalRingHom,
    across_map,map_hessDet,hr,across_zero,perm3_tiny_zero,zero_dvd_iff] at hz
  have hz' := eq_zero_of_pow_eq_zero hz
  apply V.embed.injective
  have ht : V.embed.comp (eval (fun i => (tiny i : k))) =
      (eval fun i => (tiny i : V.E)).comp (MvPolynomial.map V.embed) := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp
  rw [map_zero,← RingHom.comp_apply,ht,RingHom.comp_apply,map_hessDet,hm]
  exact hz'

end Border

section Tiny
def H9 : Matrix Nine Nine ℤ :=
  ![![0,0,0,0,2,-1,0,1,1],
    ![0,0,0,2,0,1,1,0,-1],
    ![0,0,0,-1,1,0,1,-1,0],
    ![0,2,-1,0,0,0,0,-1,-1],
    ![2,0,1,0,0,0,-1,0,1],
    ![-1,1,0,0,0,0,-1,1,0],
    ![0,1,1,0,-1,-1,0,0,0],
    ![1,0,-1,-1,0,1,0,0,0],
    ![1,-1,0,-1,1,0,0,0,0]]

def L9 : Matrix Nine Nine ℤ :=
  ![![1,0,0,0,0,0,0,0,0],
    ![0,1,0,0,0,0,0,0,0],
    ![1,-1,2,0,0,0,0,0,0],
    ![0,0,0,1,0,0,0,0,0],
    ![0,0,0,0,1,0,0,0,0],
    ![0,0,0,1,-1,2,0,0,0],
    ![-3,1,-6,3,-1,6,4,0,0],
    ![-3,-5,3,3,5,-3,7,9,0],
    ![-1,1,1,1,-1,-1,1,-1,4]]

def U9 : Matrix Nine Nine ℤ :=
  ![![2,0,1,0,0,0,-1,0,1],
    ![0,2,-1,0,0,0,0,-1,-1],
    ![0,0,2,0,0,0,-3,3,2],
    ![0,0,0,2,0,1,1,0,-1],
    ![0,0,0,0,2,-1,0,1,1],
    ![0,0,0,0,0,2,3,-3,-2],
    ![0,0,0,0,0,0,18,-14,-8],
    ![0,0,0,0,0,0,0,16,4],
    ![0,0,0,0,0,0,0,0,-4]]

def swap9 : Equiv.Perm Nine := Equiv.swap 0 4 * Equiv.swap 1 3 * Equiv.swap 2 5

theorem H9_det : H9.det = 128 := by
  have he : L9 * H9.submatrix swap9 id = U9 := by
    apply Matrix.ext
    intro i; fin_cases i <;> decide +kernel
  have hl : L9.IsLowerTriangular := by unfold IsLowerTriangular BlockTriangular; intro i; fin_cases i <;> decide +kernel
  have hu : U9.IsUpperTriangular := by unfold IsUpperTriangular BlockTriangular; intro i; fin_cases i <;> decide +kernel
  have h := congrArg Matrix.det he
  rw [Matrix.det_mul,det_permute,det_of_isLowerTriangular _ hl,det_of_isUpperTriangular hu,
    show (∏ i, L9 i i) = 576 by decide +kernel,
    show (∏ i, U9 i i) = -73728 by decide +kernel] at h
  norm_num [swap9,Equiv.Perm.sign_swap] at h
  omega

def hessPerm3 (x : Nine → R) := hessian (perm3 R) x

theorem perm3_tiny_hessian : hessPerm3 tiny = H9 := by
  apply Matrix.ext
  intro i j
  simp only [hessPerm3,hessian,Hess,perm3,RingHom.mapMatrix_apply,Matrix.map_apply,of_apply,
    map_add,pderiv_mul,pderiv_X,Pi.single_apply,apply_ite (pderiv i),map_zero,
    Derivation.map_one_eq_zero,map_mul,eval_X,apply_ite (eval tiny),map_one]
  revert j
  fin_cases i <;> decide +kernel

theorem perm3_tiny_witness_hessian_det_eq_128 (R : Type*) [CommRing R] :
    (hessPerm3 (fun i => (tiny i : R))).det = 128 := by
  let φ := Int.castRingHom R
  have he : φ.comp (eval tiny) = (eval fun i => (tiny i : R)).comp (MvPolynomial.map φ) := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp [φ]
  have h : eval tiny (hessDet (perm3 ℤ)) = 128 := by
    rw [hessDet,RingHom.map_det]
    exact (congrArg Matrix.det perm3_tiny_hessian).trans H9_det
  have hm : MvPolynomial.map φ (perm3 ℤ) = perm3 R := by simp [perm3]
  have hh := congrArg φ h
  rw [← RingHom.comp_apply,he,RingHom.comp_apply,map_hessDet,hm,hessDet,RingHom.map_det,
    map_ofNat] at hh
  exact hh

theorem perm3_hessian_full_rank_9 (hc : ringChar K ≠ 2) :
    (hessPerm3 (fun i => (tiny i : K))).rank = 9 := by
  refine Matrix.rank_of_det_ne_zero ?_ |>.trans (Fintype.card_fin _)
  rw [perm3_tiny_witness_hessian_det_eq_128,show (128:K) = 2^7 by norm_num]
  exact pow_ne_zero _ (Ring.two_ne_zero hc)

theorem borderDetComplexity_perm3_ge_five (hc : ringChar K ≠ 2) :
    5 ≤ borderDetComplexity (perm3 K) := by
  refine le_iInf fun s => le_iInf fun h => ?_
  suffices 5 ≤ s by exact_mod_cast this
  by_contra! hlt
  have hz := border_specialization (by omega) h
  rw [hessDet,RingHom.map_det] at hz
  change (hessPerm3 (fun i => (tiny i : K))).det = 0 at hz
  rw [perm3_tiny_witness_hessian_det_eq_128,show (128:K) = 2^7 by norm_num] at hz
  exact pow_ne_zero 7 (Ring.two_ne_zero hc) hz

end Tiny

section Padding
def bordered (H : Matrix ι ι K) (c : K) (g : ι → K) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) K :=
  Matrix.fromBlocks H (Matrix.of fun i _ => c * g i) (Matrix.of fun _ i => c * g i) 0

theorem euler_padding_hessian_rank_invariant (H : Matrix ι ι K) (g x : ι → K)
    (d k : ℕ) (ℓ : K) (hl : ℓ ≠ 0) (hd : (d : K)-1 ≠ 0) (sym : H.IsSymm)
    (euler : H *ᵥ x = ((d:K)-1) • g) (zero : x ⬝ᵥ g = 0) :
    (ℓ^k • bordered H ((k:K)/ℓ) g).rank = H.rank ∧ H.rank ≤ Fintype.card ι := by
  let c := (k:K)/ℓ
  let y := (c / ((d:K)-1)) • x
  let B : Matrix ι (ι ⊕ Unit) K := Matrix.fromCols 1 (Matrix.of fun i _ => y i)
  have hy : H *ᵥ y = c • g := by rw [show y = _ from rfl,mulVec_smul,euler,smul_smul,div_mul_cancel₀ _ hd]
  have hz : y ⬝ᵥ (H *ᵥ y) = 0 := by rw [hy]; simp [y,dotProduct_smul,smul_dotProduct,zero]
  have he : bordered H c g = Bᵀ * (H * B) := by
    have hb (i) : (H * B) i (.inr ()) = c * g i := congrFun hy i
    ext (i|i) (j|j)
    · simp [bordered,Matrix.mul_apply,B,Matrix.one_apply]
    · cases j
      simpa [bordered,Matrix.mul_apply,B,Matrix.one_apply] using (hb i).symm
    · cases i
      simp only [bordered,fromBlocks_apply₂₁,of_apply,Matrix.mul_apply,transpose_apply]
      simpa [B,Matrix.one_apply,Matrix.mul_apply, mulVec,dotProduct,← sym.apply j,mul_comm]
        using (congrFun hy j).symm
    · cases i; cases j
      simpa [bordered,Matrix.mul_apply,B,mulVec,dotProduct] using hz.symm
  rw [rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k hl))]
  refine ⟨le_antisymm ?_ ?_,H.rank_le_card_width⟩
  · rw [he]
    exact (rank_mul_le_right ..).trans (rank_mul_le_left ..)
  · exact (bordered H c g).rank_submatrix_le Sum.inl Sum.inl

end Padding

section Koszul
abbrev Four := Fin 4
abbrev Coord := Four × Four × Four
abbrev Tensor (R : Type*) := Coord → R

def wedgePair : Fin 6 → Four × Four :=
  ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

def whichPair (i : Fin 24) := wedgePair ⟨i.val/4,by omega⟩
def axis {n : ℕ} (i : Fin n) : Four := ⟨i.val%4,by omega⟩
def blade (j : Fin 16) : Four := ⟨j.val/4,by omega⟩

def K1 (T : Tensor R) : Matrix (Fin 24) (Fin 16) R :=
  Matrix.of fun i j =>
    let p := whichPair i
    (if blade j = p.1 then T (p.2,axis j,axis i) else 0) -
    (if blade j = p.2 then T (p.1,axis j,axis i) else 0)

def rankOne (a b c : Four → R) : Tensor R := fun i => a i.1 * b i.2.1 * c i.2.2

def T_MM2 (R : Type*) [CommRing R] : Tensor R :=
  fun ⟨a,b,c⟩ => if a.val%2 = b.val/2 ∧ c.val = a.val/2*2 + b.val%2 then 1 else 0

theorem koszul_flattening_K1_rank1_le_3 (a b c : Four → K) :
    (K1 (rankOne a b c)).rank ≤ 3 := by
  let U : Matrix (Fin 24) Four K := Matrix.of fun i p =>
    ((if p = (whichPair i).1 then a (whichPair i).2 else 0) -
     (if p = (whichPair i).2 then a (whichPair i).1 else 0)) * c (axis i)
  let V : Matrix Four (Fin 16) K := Matrix.of fun p j => if p = blade j then b (axis j) else 0
  have h : K1 (rankOne a b c) = U * V := by
    ext i j
    simp [K1,U,V,rankOne,Matrix.mul_apply,mul_ite]
    split_ifs <;> ring
  rw [h]
  apply (rank_mul_le_left U V).trans
  by_cases ha : a = 0
  · have hu : U = 0 := by ext; simp [U,ha]
    simp [hu]
  have hk : a ∈ LinearMap.ker U.mulVecLin := by
    rw [LinearMap.mem_ker,mulVecLin_apply]
    ext i
    simp [U,mulVec,dotProduct,sub_mul,Finset.sum_sub_distrib,ite_mul]
    ring
  have ht := U.mulVecLin.finrank_range_add_finrank_ker
  have hp : 0 < finrank K (LinearMap.ker U.mulVecLin) :=
    finrank_pos_iff.mpr ⟨⟨⟨a,hk⟩,0,fun e => ha (congrArg Subtype.val e)⟩⟩
  rw [finrank_fintype_fun_eq_card,Fintype.card_fin] at ht
  unfold Matrix.rank
  omega

def minorRow : Fin 16 → Fin 24 := ![4,5,6,7,8,9,10,0,11,1,12,13,16,17,18,19]
def minorCol : Fin 16 → Fin 16 := ![8,9,0,1,12,13,2,4,3,5,10,11,14,15,6,7]

def minor16 (T : Tensor R) := (K1 T).submatrix minorRow minorCol

theorem mm2_minor_integer : (minor16 (T_MM2 ℤ)).det = 1 := by
  have h : (minor16 (T_MM2 ℤ)).IsLowerTriangular := by
    unfold IsLowerTriangular BlockTriangular
    intro i; fin_cases i <;> decide +kernel
  rw [det_of_isLowerTriangular _ h]
  decide +kernel

lemma map_minor16 {S : Type*} [CommRing S] (φ : R →+* S) (T : Tensor R) :
    φ (minor16 T).det = (minor16 (φ ∘ T)).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j : 2
  simp [minor16,K1,apply_ite φ]

theorem mm2_minor_det : (minor16 (T_MM2 ℚ)).det = 1 := by
  have h : Int.castRingHom ℚ ∘ T_MM2 ℤ = T_MM2 ℚ := by ext; simp [T_MM2]
  rw [← h, ← map_minor16,mm2_minor_integer,map_one]

theorem koszul_flattening_K1_mm2_rank_16 : (K1 (T_MM2 ℚ)).rank = 16 := by
  have h : (minor16 (T_MM2 ℚ)).rank = 16 :=
    (rank_of_det_ne_zero (by rw [mm2_minor_det]; exact one_ne_zero)).trans (Fintype.card_fin _)
  exact le_antisymm (rank_le_width _) (h.ge.trans (rank_submatrix_le _ minorRow minorCol))

def TensorSize (r : ℕ) (T : Tensor ℚ) : Prop :=
  ∃ a b c : Fin r → Four → ℚ, T = ∑ i, rankOne (a i) (b i) (c i)

/-- Zariski closure in the space of tensor entries. -/
def BorderTensor (r : ℕ) (T : Tensor ℚ) : Prop :=
  ∀ p : MvPolynomial Coord ℚ, (∀ U, TensorSize r U → eval U p = 0) → eval T p = 0

def borderTensorRank (T : Tensor ℚ) : ℕ∞ := ⨅ r : ℕ, ⨅ _ : BorderTensor r T, (r : ℕ∞)

lemma K1_size {T : Tensor ℚ} {r} (hr : TensorSize r T) : (K1 T).rank ≤ 3*r := by
  obtain ⟨a,b,c,rfl⟩ := hr
  suffices ∀ S : Finset (Fin r), (K1 (∑ i ∈ S, rankOne (a i) (b i) (c i))).rank ≤ 3*S.card by
    simpa using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    have hz : K1 (0 : Tensor ℚ) = 0 := by ext; simp [K1]
    simp [hz]
  | @insert i S hi ih =>
    have ha (T U : Tensor ℚ) : (K1 (T+U)).rank ≤ (K1 T).rank + (K1 U).rank := by
      have he : K1 (T+U) = K1 T + K1 U := by
        ext i j
        simp [K1]
        split_ifs <;> ring
      rw [he,Matrix.rank,mulVecLin_add]
      exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
        (Submodule.finrank_add_le_finrank_add_finrank _ _)
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,mul_add,mul_one,add_comm (3*S.card)]
    exact (ha _ _).trans (Nat.add_le_add (koszul_flattening_K1_rank1_le_3 ..) ih)

theorem borderTensorRank_mm2_ge_six : 6 ≤ borderTensorRank (T_MM2 ℚ) := by
  refine le_iInf fun r => le_iInf fun hr => ?_
  suffices 6 ≤ r by exact_mod_cast this
  by_contra! h
  have he (T : Tensor ℚ) :
      eval T (minor16 (X : Tensor (MvPolynomial Coord ℚ))).det = (minor16 T).det := by
    rw [map_minor16,show eval T ∘ X = T by ext; simp]
  have hz := hr (minor16 X).det (by
    intro T ht
    rw [he]
    by_contra hn
    have hh : 16 ≤ (K1 T).rank :=
      (show (minor16 T).rank = 16 from (rank_of_det_ne_zero hn).trans (Fintype.card_fin _)).ge.trans
        (rank_submatrix_le _ minorRow minorCol)
    have := K1_size ht
    omega)
  rw [he,mm2_minor_det] at hz
  exact one_ne_zero hz

theorem borderTensorRank_le_sixty_four (T : Tensor ℚ) : borderTensorRank T ≤ 64 := by
  let e : Fin 64 ≃ Coord := (Fintype.equivFinOfCardEq (by simp [Coord,Four])).symm
  let f (p : Coord) := rankOne (Pi.single p.1 (T p)) (Pi.single p.2.1 1) (Pi.single p.2.2 1)
  have ht : TensorSize 64 T := by
    refine ⟨fun i => Pi.single (e i).1 (T (e i)),fun i => Pi.single (e i).2.1 1,
      fun i => Pi.single (e i).2.2 1,?_⟩
    change T = ∑ i, f (e i)
    rw [Equiv.sum_comp e f]
    ext p
    rw [Finset.sum_apply,Finset.sum_eq_single p]
    · simp [f,rankOne]
    · rintro ⟨x,y,z⟩ _ h
      rcases p with ⟨a,b,c⟩
      simp [f,rankOne,Pi.single_apply]
      grind
    · simp
  have hb : BorderTensor 64 T := fun _ h => h T ht
  exact iInf_le_of_le 64 (iInf_le_of_le hb (by norm_num))

end Koszul

section Symmetry
open Submodule
variable {U V : Type*} [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
  [AddCommGroup V] [Module ℚ V]

def stabilizer (J : U →ₗ[ℚ] V) (f : V) := (ℚ ∙ f).comap J

theorem stabilizer_kernel_plus_one (J : U →ₗ[ℚ] V) (f : V)
    (hf : f ≠ 0) (x : U) (hx : J x = f) :
    finrank ℚ (stabilizer J f) = finrank ℚ (LinearMap.ker J) + 1 := by
  have he : stabilizer J f = LinearMap.ker J ⊔ ℚ ∙ x := by
    apply le_antisymm
    · intro y hy
      obtain ⟨c,hc⟩ := mem_span_singleton.mp (show J y ∈ ℚ ∙ f from hy)
      exact mem_sup.mpr ⟨y - c • x,by simp [LinearMap.mem_ker,hx,hc],_,
        mem_span_singleton.mpr ⟨c,rfl⟩,sub_add_cancel _ _⟩
    · rw [stabilizer,sup_le_iff,span_singleton_le_iff_mem]
      exact ⟨fun y hy => show J y ∈ ℚ ∙ f from by rw [LinearMap.mem_ker.mp hy]; exact zero_mem _,
        show J x ∈ ℚ ∙ f from hx.symm ▸ mem_span_singleton_self _⟩
  rw [he,finrank_sup_span_singleton (by simpa [LinearMap.mem_ker,hx] using hf)]

def jacAction (f : MvPolynomial ι ℚ) : Matrix ι ι ℚ →ₗ[ℚ] MvPolynomial ι ℚ where
  toFun A := ∑ i, ∑ j, A i j • (X j * pderiv i f)
  map_add' A B := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c A := by simp [Finset.smul_sum,smul_smul]

theorem lie_stabilizer_dim_eq_jacobian_betti_add_one (f : MvPolynomial ι ℚ)
    (hf : f ≠ 0) {d : ℕ} (hd : 0 < d) (hom : f.IsHomogeneous d) :
    finrank ℚ (stabilizer (jacAction f) f) = finrank ℚ (LinearMap.ker (jacAction f)) + 1 := by
  apply stabilizer_kernel_plus_one _ _ hf ((d:ℚ)⁻¹ • 1)
  have he : jacAction f 1 = (d:ℚ) • f := by
    simpa [jacAction,Matrix.one_apply,ite_smul,Nat.cast_smul_eq_nsmul] using hom.sum_X_mul_pderiv
  rw [map_smul,he,inv_smul_smul₀ (by positivity : (d:ℚ) ≠ 0)]

/-- Sparse integer coefficient vectors. A cubic monomial is indexed by its
nine base-four exponents, so repeated variables and repeated terms are allowed. -/
abbrev Code := Fin (4^9)
abbrev Sparse := List (Code × ℤ)

def atCode (i : Code) : Sparse → ℤ
  | [] => 0
  | (j,a)::l => (if i=j then a else 0) + atCode i l

def readVec (v : Sparse) (i : Code) : ℚ := atCode i v

def pivot (v : Sparse) := v.find? (fun a => atCode a.1 v != 0)

lemma pivot_none {v : Sparse} (h : pivot v = none) : readVec v = 0 := by
  funext i
  suffices atCode i v = 0 by simp [readVec,this]
  by_contra he
  have hex : ∀ l : Sparse, atCode i l ≠ 0 → ∃ a, (i,a) ∈ l := by
    intro l
    induction l with
    | nil => simp [atCode]
    | cons a t ih =>
      by_cases e : i = a.1
      · exact fun _ => ⟨a.2,by simp [e]⟩
      · intro he
        obtain ⟨b,hb⟩ := ih (by simpa [atCode,e] using he)
        exact ⟨b,List.mem_cons_of_mem _ hb⟩
  obtain ⟨a,ha⟩ := hex v he
  have hh := List.find?_eq_none.mp h (i,a) ha
  simp [he] at hh

def scaled (c : ℤ) (v : Sparse) := v.map fun t => (t.1,c*t.2)
def clearAt (v : Sparse) (i : Code) (w : Sparse) : Sparse :=
  if atCode i w = 0 then w else scaled (atCode i v) w ++ scaled (-(atCode i w)) v

lemma read_append (u v : Sparse) : readVec (u++v) = readVec u + readVec v := by
  ext i
  have h : atCode i (u++v) = atCode i u + atCode i v := by
    induction u <;> simp [atCode, *,add_assoc]
  simp [readVec,h]

lemma read_scaled (c : ℤ) (v : Sparse) : readVec (scaled c v) = (c:ℚ) • readVec v := by
  ext i
  have h : atCode i (scaled c v) = c * atCode i v := by
    induction v with
    | nil => simp [scaled,atCode]
    | cons a t ih =>
      simp only [scaled,List.map_cons,atCode] at *
      rw [ih,mul_add]
      split <;> simp
  simp [readVec,h]

lemma clear_formula (v : Sparse) (i : Code) (w : Sparse) (h : atCode i w ≠ 0) :
    readVec (clearAt v i w) = readVec v i • readVec w - readVec w i • readVec v := by
  rw [clearAt,ite_eq_right h,read_append,read_scaled,read_scaled]
  simp [readVec,sub_eq_add_neg]

def colsSpace (L : List Sparse) :=
  Submodule.span ℚ (readVec '' {v | v ∈ L})

lemma cols_le (L : List Sparse) (W : Submodule ℚ (Code → ℚ)) :
    colsSpace L ≤ W ↔ ∀ v ∈ L, readVec v ∈ W := by
  rw [colsSpace,span_le,Set.image_subset_iff]
  rfl

lemma cols_cons (v : Sparse) (L : List Sparse) :
    colsSpace (v::L) = colsSpace L ⊔ ℚ ∙ readVec v := by
  have h : {w | w ∈ v::L} = insert v {w | w ∈ L} := by ext; simp
  rw [colsSpace,h,Set.image_insert_eq,span_insert,sup_comm]
  rfl

lemma pivot_step (v : Sparse) (L : List Sparse) (i : Code) (h : atCode i v ≠ 0) :
    finrank ℚ (colsSpace (v::L)) = finrank ℚ (colsSpace (L.map (clearAt v i))) + 1 := by
  let T := colsSpace (L.map (clearAt v i))
  have hn : readVec v i ≠ 0 := by simpa [readVec] using h
  have ht : T ≤ LinearMap.ker (LinearMap.proj i) := by
    rw [show T = _ from rfl,cols_le]
    intro u hu
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hu
    by_cases hw : atCode i w = 0
    · simp [clearAt,hw,LinearMap.mem_ker,readVec]
    · simp [LinearMap.mem_ker,clear_formula v i w hw,mul_comm]
  have hn' : readVec v ∉ T := fun hmem => hn (LinearMap.mem_ker.mp (ht hmem))
  have he : colsSpace (v::L) = T ⊔ ℚ ∙ readVec v := by
    rw [cols_cons]
    have hv (W : Submodule ℚ (Code → ℚ)) : readVec v ∈ W ⊔ ℚ ∙ readVec v :=
      (le_sup_right : ℚ ∙ readVec v ≤ W ⊔ ℚ ∙ readVec v) (mem_span_singleton_self _)
    apply le_antisymm
    · refine sup_le ((cols_le _ _).mpr ?_) le_sup_right
      intro w hw
      let W := T ⊔ ℚ ∙ readVec v
      have hm : readVec (clearAt v i w) ∈ W :=
        (le_sup_left : T ≤ W) ((cols_le _ _).mp le_rfl _ (List.mem_map_of_mem hw))
      by_cases hz : atCode i w = 0
      · simpa [clearAt,hz] using hm
      · rw [clear_formula v i w hz] at hm
        have hu := W.add_mem hm (W.smul_mem (readVec w i) (hv T))
        rw [sub_add_cancel] at hu
        exact (W.smul_mem_iff hn).mp hu
    · refine sup_le ((cols_le _ _).mpr ?_) le_sup_right
      intro u hu
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hu
      let W := colsSpace L ⊔ ℚ ∙ readVec v
      have hm : readVec w ∈ W := (le_sup_left : colsSpace L ≤ W) ((cols_le _ _).mp le_rfl _ hw)
      by_cases hz : atCode i w = 0
      · simpa [clearAt,hz] using hm
      · rw [clear_formula v i w hz]
        exact W.sub_mem (W.smul_mem _ hm) (W.smul_mem _ (hv _))
  rw [he,finrank_sup_span_singleton hn']

def sparseRank : ℕ → List Sparse → ℕ
  | 0,_ => 0
  | _+1,[] => 0
  | n+1,v::L => match pivot v with
    | none => sparseRank n L
    | some a => sparseRank n (L.map (clearAt v a.1)) + 1

theorem sparseRank_correct (L : List Sparse) :
    finrank ℚ (colsSpace L) = sparseRank L.length L := by
  induction L using WellFounded.induction (measure List.length).wf with
  | _ L ih =>
    cases L with
    | nil =>
      have he : {v : Sparse | v ∈ ([] : List Sparse)} = ∅ := by ext; simp
      rw [colsSpace,he,Set.image_empty,span_empty]
      simp [sparseRank]
    | cons v L =>
      rw [List.length_cons,sparseRank]
      cases h : pivot v with
      | none =>
        rw [cols_cons,pivot_none h,span_singleton_eq_bot.mpr rfl,sup_bot_eq]
        exact ih L (show L.length < (v::L).length by simp)
      | some a =>
        have ha : atCode a.1 v ≠ 0 := by simpa using List.find?_some h
        rw [pivot_step v L _ ha,ih (L.map (clearAt v a.1)) (show (L.map (clearAt v a.1)).length < (v::L).length by simp)]
        simp

abbrev Term3 := Nine × Nine × Nine × ℤ

def code3 (i j k : Nine) : Code := ⟨4^i.val + 4^j.val + 4^k.val,by
  have h (t : Nine) : 4^t.val ≤ (4:ℕ)^8 := Nat.pow_le_pow_right (by decide) (by omega)
  have := h i; have := h j; have := h k; omega⟩

def cubic (T : List Term3) : Sparse := T.map fun ⟨a,b,c,w⟩ => (code3 a b c,w)

/-- Column (i,j) replaces each occurrence of i in turn by j. -/
def derivativeColumn (T : List Term3) (p : Nine × Nine) : Sparse :=
  T.flatMap fun ⟨a,b,c,w⟩ =>
    (if p.1 = a then [(code3 p.2 b c,w)] else []) ++
    (if p.1 = b then [(code3 a p.2 c,w)] else []) ++
    (if p.1 = c then [(code3 a b p.2,w)] else [])

def jacMatrix (T : List Term3) : Matrix Code (Nine × Nine) ℚ :=
  Matrix.of fun i p => readVec (derivativeColumn T p) i

def orderedColumns (T : List Term3) : List Sparse :=
  (List.finRange 9).flatMap fun i => (List.finRange 9).map fun j => derivativeColumn T (i,j)

lemma jac_rank (T : List Term3) :
    (jacMatrix T).rank = sparseRank (orderedColumns T).length (orderedColumns T) := by
  rw [← sparseRank_correct,rank_eq_finrank_span_cols,colsSpace]
  suffices Set.range (jacMatrix T).col = readVec '' {v | v ∈ orderedColumns T} by rw [this]
  ext x
  constructor
  · rintro ⟨⟨i,j⟩,rfl⟩
    exact ⟨derivativeColumn T (i,j),List.mem_flatMap.mpr
      ⟨i,List.mem_finRange i,List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩⟩,rfl⟩
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨i,_,h⟩ := List.mem_flatMap.mp hv
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    exact ⟨(i,j),rfl⟩

lemma jac_euler (T : List Term3) :
    (jacMatrix T).mulVecLin (fun p => if p.1 = p.2 then 1 else 0) =
      (3:ℚ) • readVec (cubic T) := by
  ext m
  simp only [mulVecLin_apply,mulVec,dotProduct,Fintype.sum_prod_type,jacMatrix,of_apply,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte,Pi.smul_apply,smul_eq_mul]
  induction T with
  | nil => simp [derivativeColumn,readVec,atCode,cubic]
  | cons t T ih =>
    rcases t with ⟨a,b,c,w⟩
    have he (i : Nine) : readVec (derivativeColumn ((a,b,c,w)::T) (i,i)) m =
        (if i=a then readVec [(code3 a b c,w)] m else 0) +
        (if i=b then readVec [(code3 a b c,w)] m else 0) +
        (if i=c then readVec [(code3 a b c,w)] m else 0) +
        readVec (derivativeColumn T (i,i)) m := by
      simp only [derivativeColumn,List.flatMap_cons,read_append,Pi.add_apply]
      split_ifs <;> subst_vars <;> simp [readVec,atCode]
    simp only [he,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte,ih]
    have ec : cubic ((a,b,c,w)::T) = [(code3 a b c,w)] ++ cubic T := rfl
    rw [ec,read_append,Pi.add_apply]
    ring

def signedCubic (w : ℤ) : List Term3 :=
  [(0,4,8,1),(0,5,7,w),(1,3,8,w),(1,5,6,1),(2,3,7,1),(2,4,6,w)]

def fermatCubic : List Term3 := (List.finRange 9).map fun i => (i,i,i,1)

def symDims (T : List Term3) :=
  (finrank ℚ (stabilizer (jacMatrix T).mulVecLin (readVec (cubic T))),
    finrank ℚ (LinearMap.ker (jacMatrix T).mulVecLin))

lemma symDims_result (T : List Term3) (i : Code) (r : ℕ) (hn : atCode i (cubic T) ≠ 0)
    (h : sparseRank (orderedColumns T).length (orderedColumns T) = r) :
    symDims T = (81-r+1,81-r) := by
  have he : readVec (cubic T) ≠ 0 := fun e => hn (by simpa [readVec] using congrFun e i)
  have hk := (jacMatrix T).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_fintype_fun_eq_card,Fintype.card_prod,Fintype.card_fin] at hk
  have ht : finrank ℚ (LinearMap.range (jacMatrix T).mulVecLin) = r := (jac_rank T).trans h
  unfold symDims
  rw [stabilizer_kernel_plus_one _ _ he ((3:ℚ)⁻¹ • fun p => if p.1 = p.2 then 1 else 0)
    (by rw [map_smul,jac_euler,inv_smul_smul₀ (by norm_num : (3:ℚ) ≠ 0)])]
  congr 1 <;> omega

theorem det3_stabilizer_17_16 : symDims (signedCubic (-1)) = (17,16) :=
  symDims_result _ (code3 0 4 8) 65 (by decide +kernel) (by decide +kernel)

theorem perm3_stabilizer_5_4 : symDims (signedCubic 1) = (5,4) :=
  symDims_result _ (code3 0 4 8) 77 (by decide +kernel) (by decide +kernel)

theorem generic_cubic_witness_1_0 : symDims fermatCubic = (1,0) :=
  symDims_result _ (code3 0 0 0) 81 (by decide +kernel) (by decide +kernel)

end Symmetry

section Attainment
abbrev Idx7 := (Fin 1 ⊕ Fin 3) ⊕ Fin 3

def seven (R : Type*) [CommRing R] : Matrix Idx7 Idx7 (MvPolynomial Nine R) :=
  let x : Matrix (Fin 1) (Fin 3) (MvPolynomial Nine R) := !![X 0,X 1,X 2]
  let y : Matrix (Fin 3) (Fin 1) (MvPolynomial Nine R) := !![X 6;X 7;X 8]
  let M : Matrix (Fin 3) (Fin 3) (MvPolynomial Nine R) :=
    !![0,X 5,X 4;X 5,0,X 3;X 4,X 3,0]
  fromBlocks (fromBlocks 0 x 0 1) (fromRows 0 M) (fromCols y 0) 1

theorem seven_det : (seven R).det = perm3 R := by
  let _ : Invertible (1 : Matrix (Fin 3) (Fin 3) (MvPolynomial Nine R)) := invertibleOne
  unfold seven
  dsimp only
  rw [det_fromBlocks₂₂,invOf_one,Matrix.mul_one,det_one,one_mul,fromRows_mul_fromCols,
    sub_eq_add_neg,fromBlocks_neg,fromBlocks_add]
  simp only [Matrix.zero_mul,Matrix.mul_zero,neg_zero,add_zero,zero_add]
  rw [det_fromBlocks₂₂,invOf_one,Matrix.mul_one,det_one,one_mul,Matrix.mul_neg,zero_sub,neg_neg,
    det_fin_one]
  simp [Matrix.mul_apply, Fin.sum_univ_succ,perm3]
  ring

def simpleEntry (f : MvPolynomial Nine K) := f = 0 ∨ f = 1 ∨ ∃ i, f = X i

theorem seven_simple (i j : Idx7) : simpleEntry ((seven K) i j) := by
  rcases i with (i|i)|i <;> rcases j with (j|j)|j <;>
    simp [simpleEntry,seven,Matrix.one_apply]
  all_goals fin_cases i <;> fin_cases j <;> simp

lemma simple_pencil (f : MvPolynomial Nine K) (hf : simpleEntry f) :
    ∃ a : K, ∃ b : Nine → K, f = C a + ∑ i, C (b i) * X i := by
  rcases hf with rfl|rfl|⟨j,rfl⟩
  · exact ⟨0,0,by simp⟩
  · exact ⟨1,0,by simp⟩
  · exact ⟨0,fun i => if j=i then 1 else 0,by simp [ite_mul]⟩

theorem perm3_determinant_size_seven (K : Type*) [Field K] :
    ∃ (A : Matrix (Fin 7) (Fin 7) K) (B : Nine → Matrix (Fin 7) (Fin 7) K),
      (pencil A B).det = perm3 K := by
  let e : Idx7 ≃ Fin 7 := Fintype.equivFinOfCardEq (by simp [Idx7])
  choose a b hab using fun i j => simple_pencil _ (seven_simple (K := K) (e.symm i) (e.symm j))
  refine ⟨Matrix.of a,fun k => Matrix.of fun i j => b i j k,?_⟩
  have he : pencil (Matrix.of a) (fun k => Matrix.of fun i j => b i j k) =
      Matrix.reindex e e (seven K) := by
    apply Matrix.ext
    exact fun i j => (hab i j).symm
  rw [he,det_reindex_self,seven_det]

theorem borderDetComplexity_perm3_le_seven (K : Type*) [Field K] :
    borderDetComplexity (perm3 K) ≤ 7 := by
  let V : Place K := { O := K, E := K, reduce := RingHom.id K, embed := RingHom.id K }
  obtain ⟨A,B,h⟩ := perm3_determinant_size_seven (FractionRing K)
  have hd : BorderDet (perm3 K) 7 := by
    refine ⟨V,perm3 K,A,B,rfl,?_⟩
    change MvPolynomial.map (algebraMap K (FractionRing K)) _ = _
    rw [h]
    simp [perm3]
  exact (iInf_le_of_le 7 (iInf_le_of_le hd (by norm_num)) :
    borderDetComplexity (perm3 K) ≤ 7)

end Attainment
end RhoFloor.Frontier.Track54
