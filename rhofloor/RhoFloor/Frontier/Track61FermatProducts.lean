module

public import RhoFloor.Frontier.Track61DiagonalCongruence

@[expose] public section

namespace RhoFloor.Track61
noncomputable section
open Module Submodule Finset Equiv RhoFloor.Track58

open Matrix
variable {I : Type} {m d s : ℕ} {V : Space I}

/-- Systematic coordinates for the degree-one evaluation code. -/
structure Pivots (V : Space I) (m : ℕ) where
  a : Fin m → I
  e : V ≃ₗ[ℂ] (Fin m → ℂ)
  eval : ∀ x i, e x i = x.val (a i)

namespace Pivots
variable (P : Pivots V m)

def u (i : Fin m) : I → ℂ := (P.e.symm (Pi.single i 1)).val

theorem u_mem (i : Fin m) : P.u i ∈ V := (P.e.symm _).property

theorem u_at (i j : Fin m) : P.u i (P.a j) = if j = i then 1 else 0 := by
  simp [u,← P.eval,Pi.single_apply]

theorem expand (x : V) (b : I) : x.val b = ∑ i, P.u i b * P.e x i := by
  have he : x = ∑ i, P.e x i • P.e.symm (Pi.single i 1) := by
    apply P.e.injective
    ext j
    simp [map_sum,Finset.sum_apply,Pi.single_apply]
  exact (congrArg (fun y : V => y.val b) he).trans (by
    simp [u,Finset.sum_apply,mul_comm])

def Site (b : I) := ∃ i j, i ≠ j ∧ P.u i b ≠ 0 ∧ P.u j b ≠ 0

theorem pure_site (h1 : (1 : I → ℂ) ∈ V) (b : I) (hb : ¬ P.Site b) :
    ∃ i, ∀ x ∈ V, x b = x (P.a i) := by
  have hsum := P.expand ⟨1,h1⟩ b
  simp only [P.eval,Pi.one_apply,mul_one] at hsum
  obtain ⟨i,hi⟩ : ∃ i, P.u i b ≠ 0 := by
    by_contra! h
    simp [h] at hsum
  have hz (j) (hj : j ≠ i) : P.u j b = 0 := by
    by_contra h
    exact hb ⟨j,i,hj,h,hi⟩
  rw [Fintype.sum_eq_single i hz] at hsum
  refine ⟨i,fun x hx => ?_⟩
  have he := P.expand ⟨x,hx⟩ b
  rw [Fintype.sum_eq_single i (fun j hj => by rw [hz j hj,zero_mul]),← hsum,one_mul,
    P.eval] at he
  exact he

end Pivots

theorem equal_powers {a b : I} (h : ∀ x ∈ V, x a = x b) (r : ℕ) :
    ∀ x ∈ V^r, x a = x b := by
  let E := ((LinearMap.proj a : (I → ℂ) →ₗ[ℂ] ℂ) - (LinearMap.proj b : (I → ℂ) →ₗ[ℂ] ℂ)).ker
  have he (x : I → ℂ) : x ∈ E ↔ x a = x b := sub_eq_zero
  suffices V^r ≤ E from fun x hx => (he x).mp (this hx)
  induction r with
  | zero =>
    rw [pow_zero,Submodule.one_eq_span,span_singleton_le_iff_mem,he]
    rfl
  | succ r ih =>
    rw [pow_succ,Submodule.mul_le]
    intro x hx y hy
    rw [he,Pi.mul_apply,Pi.mul_apply,(he x).mp (ih hx),h _ hy]

theorem powers_mono (h1 : (1 : I → ℂ) ∈ V) {r s : ℕ} (h : r ≤ s) : V^r ≤ V^s := by
  induction s,h using Nat.le_induction with
  | base => exact le_rfl
  | succ s _ ih =>
    rw [pow_succ]
    exact fun x hx => by simpa using Submodule.mul_mem_mul (ih hx) h1

theorem powers_include (h1 : (1 : I → ℂ) ∈ V) (h : 1 ≤ s) : V ≤ V^s :=
  (pow_one V).symm.le.trans (powers_mono h1 h)

variable (P : Pivots V m)
def pureEval (P : Pivots V m) (s : ℕ) : (V^s : Space I) →ₗ[ℂ] (Fin m → ℂ) :=
  LinearMap.pi fun i => (LinearMap.proj (P.a i)).comp (V^s : Space I).subtype

variable [Fintype I]

omit [Fintype I] in
/-- Evaluating a linear combination of the pure powers recovers every coefficient. -/
theorem pure_section (hs : 1 ≤ s) (y : Fin m → ℂ) :
    ∃ z : (V^s : Space I), z.val = ∑ i, y i • (P.u i)^s ∧ pureEval P s z = y := by
  have h : ∑ i, y i • (P.u i)^s ∈ V^s :=
    Submodule.sum_mem _ fun i _ => smul_mem _ _ (Submodule.pow_mem_pow _ (P.u_mem i) s)
  refine ⟨⟨_,h⟩,rfl,?_⟩
  funext i
  change (∑ j, y j • (P.u j)^s) (P.a i) = _
  rw [Finset.sum_apply,Fintype.sum_eq_single i]
  · simp [P.u_at]
  intro j hj
  simp [P.u_at,Ne.symm hj,zero_pow (by omega : s ≠ 0)]

omit [Fintype I] in
theorem pure_direct_sum (hs : 1 ≤ s) :
    ∃ L : (Fin m → ℂ) →ₗ[ℂ] (V^s : Space I),
      (∀ y, (L y).val = ∑ i, y i • (P.u i)^s) ∧
      (pureEval P s).comp L = LinearMap.id ∧ IsCompl L.range (pureEval P s).ker := by
  choose z hz he using pure_section P hs
  let L : (Fin m → ℂ) →ₗ[ℂ] (V^s : Space I) := {
    toFun := z
    map_add' := by intros; apply Subtype.ext; simp only [Submodule.coe_add,hz,
      Pi.add_apply,add_smul,sum_add_distrib]
    map_smul' := by intros; apply Subtype.ext; simp only [Submodule.coe_smul_of_tower,hz,
      Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,RingHom.id_apply] }
  have hh (y) : pureEval P s (L y) = y := he y
  refine ⟨L,hz,LinearMap.ext hh,?_,?_⟩
  · rw [disjoint_iff]
    apply eq_bot_iff.mpr
    rintro _ ⟨⟨y,rfl⟩,hy⟩
    change pureEval P s (L y) = 0 at hy
    rw [hh] at hy
    rw [hy,map_zero]
    exact zero_mem _
  · rw [codisjoint_iff]
    apply eq_top_iff.mpr
    intro x _
    exact mem_sup.mpr ⟨_,⟨pureEval P s x,rfl⟩,x-L (pureEval P s x),
      by rw [LinearMap.mem_ker,map_sub,hh,sub_self],add_sub_cancel _ _⟩

/-- The kernel of evaluation on the m coordinate points is the mixed
part. Pure powers of the systematic words split evaluation. -/
theorem pure_split (_h1 : (1 : I → ℂ) ∈ V) (hs : 1 ≤ s) :
    finrank ℂ (V^s : Space I) = m + finrank ℂ (pureEval P s).ker := by
  have h : Function.Surjective (pureEval P s) := by
    intro y
    obtain ⟨z,_,hz⟩ := pure_section P hs y
    exact ⟨z,hz⟩
  have he := (pureEval P s).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr h,finrank_top,Module.finrank_pi,Fintype.card_fin] at he
  exact he.symm

theorem fermat_catalecticant_directSum_orth (w : I → ℂ) (hw : ∀ i, w i ≠ 0)
    (h1 : (1 : I → ℂ) ∈ V) (h : ∀ x ∈ V, weighted w (x^d) = 0)
    (hs : 1 ≤ s) (hd : s < d) :
    finrank ℂ (V^s : Space I) = m + finrank ℂ (pureEval P s).ker ∧
    finrank ℂ (V^s : Space I) + finrank ℂ (V^(d-s) : Space I) ≤
      (Fintype.card I - m) + m := by
  have hm := V.finrank_le
  rw [P.e.finrank_eq,Module.finrank_pi,Module.finrank_pi,Fintype.card_fin] at hm
  rw [Nat.sub_add_cancel hm]
  refine ⟨pure_split P h1 hs,weighted_dimension w hw _ _ (Submodule.mul_le.mp (show V^s * V^(d-s) ≤ (weighted w).ker from ?_))⟩
  rw [← pow_add,Nat.add_sub_of_le hd.le]
  exact weighted_products V w d h

/-- Duplicate coordinates need no division by their multiplicity.
A word supported on pure classes would isolate a nonempty proper subsum. -/
theorem mixed_separates (w : I → ℂ)
    (hsum : ∀ S : Finset I, S.Nonempty → S ≠ univ → ∑ j ∈ S, w j ≠ 0)
    (hm : 2 ≤ m) (h1 : (1 : I → ℂ) ∈ V) (h : ∀ x ∈ V, weighted w (x^d) = 0)
    (hd : s < d) (x : I → ℂ) (hx : x ∈ V^s) (hz : ∀ j, P.Site j → x j = 0) : x = 0 := by
  classical
  have hp : V^(s+1) ≤ (weighted w).ker :=
    weighted_products _ _ _ (weighted_lower _ h1 w hd h)
  have zero (i : Fin m) : x (P.a i) = 0 := by
    let S := univ.filter fun b => P.u i b = 1
    have hne : S.Nonempty := ⟨P.a i,by simp [S,P.u_at]⟩
    have ht : S ≠ univ := by
      have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
      obtain ⟨j,hj⟩ := exists_ne i
      intro he
      have hmem : P.a j ∈ S := he.symm ▸ mem_univ _
      simp [S,P.u_at,hj] at hmem
    let T := S.filter fun b => ¬ P.Site b
    have hne' : T.Nonempty := by
      refine ⟨P.a i,mem_filter.mpr ⟨by simp [S,P.u_at],?_⟩⟩
      rintro ⟨j,k,hjk,hj,hk⟩
      simp [P.u_at] at hj hk
      exact hjk (hj.symm.trans hk)
    have ht' : T ≠ univ := fun he => ht (eq_univ_of_forall fun j =>
      (filter_subset _ S) (show j ∈ T by rw [he]; exact mem_univ _))
    have hv (j : I) : w j * (x j * P.u i j) = if j ∈ T then w j * x (P.a i) else 0 := by
      by_cases hj : P.Site j
      · simp [T,hj,hz j hj]
      obtain ⟨k,hk⟩ := P.pure_site h1 j hj
      rw [equal_powers hk s x hx]
      simp [T,S,hj,hk _ (P.u_mem i),P.u_at]
      split <;> simp_all
    rw [pow_succ] at hp
    have hv' : ∑ j, w j * (x j * P.u i j) = 0 := hp (Submodule.mul_mem_mul hx (P.u_mem i))
    simp only [hv,← sum_filter,filter_mem_eq_inter,univ_inter,← Finset.sum_mul] at hv'
    exact (mul_eq_zero.mp hv').resolve_left (hsum T hne' ht')
  funext j
  by_cases hj : P.Site j
  · exact hz j hj
  obtain ⟨i,hi⟩ := P.pure_site h1 j hj
  exact (equal_powers hi s x hx).trans (zero i)


def sampleMixed {B : Type} (b : B → I) (s : ℕ) :
    (pureEval P s).ker →ₗ[ℂ] (B → ℂ) where
  toFun x j := x.val.val (b j)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

omit [Fintype I] in
theorem mixed_product (i j : Fin m) (hij : i ≠ j) :
    ∃ y : (pureEval P 2).ker, y.val.val = P.u i * P.u j := by
  have h : P.u i * P.u j ∈ V^2 := by
    rw [sq]; exact Submodule.mul_mem_mul (P.u_mem _) (P.u_mem _)
  refine ⟨⟨⟨_,h⟩,?_⟩,rfl⟩
  rw [LinearMap.mem_ker]
  funext k
  change P.u i (P.a k) * P.u j (P.a k) = 0
  by_cases hk : k = i <;> simp [P.u_at,hk,hij]

theorem quadratic_base (h1 : (1 : I → ℂ) ∈ V)
    (hsep : ∀ x ∈ V, (∀ j, P.Site j → x j = 0) → x = 0) :
    3*m ≤ 2 * finrank ℂ (V^2 : Space I) := by
  classical
  obtain ⟨a,e,he⟩ := information_set V (Subtype.val : {j // P.Site j} → I)
    (fun x hx hz => hsep x hx fun j hj => hz ⟨j,hj⟩)
  let b (k) := (a k).val
  let U := Matrix.of fun k i => P.u i (b k)
  have hs : Function.Surjective U.mulVec := by
    intro y
    refine ⟨P.e (e.symm y),?_⟩
    funext k
    exact (P.expand _ (b k)).symm.trans
      ((he (e.symm y) k).symm.trans (congrFun (e.apply_symm_apply y) k))
  have hm : finrank ℂ V = m := by rw [P.e.finrank_eq,Module.finrank_pi,Fintype.card_fin]
  have hd := diagonal_congruence_offDiag_rank_ge_half U hs (by simp [hm])
    (fun k => (a k).property)
  let L := sampleMixed P b 2
  have hl : span ℂ (Set.range (offRows U).col) ≤ L.range := by
    apply span_le.mpr
    rintro _ ⟨⟨⟨i,j⟩,hij⟩,rfl⟩
    obtain ⟨y,hy⟩ := mixed_product P i j hij
    refine ⟨y,?_⟩
    funext k
    change y.val.val (b k) = P.u i (b k) * P.u j (b k)
    rw [hy]; rfl
  rw [Fintype.card_fin,rank_eq_finrank_span_cols] at hd
  have hi := (finrank_mono hl).trans (LinearMap.finrank_range_le L)
  rw [pure_split P h1 (by decide : 1 ≤ 2)]
  omega

/-- A dual word of degree r isolates each chosen evaluation point.
Its product with a suitable mixed quadratic still isolates that point. -/
theorem veronese_twoStep_dual_ladder (h1 : (1 : I → ℂ) ∈ V)
    (hsep : ∀ x ∈ V^s, (∀ j, P.Site j → x j = 0) → x = 0) :
    m + finrank ℂ (V^s : Space I) ≤ finrank ℂ (V^(s+2) : Space I) := by
  classical
  obtain ⟨a,e,he⟩ := information_set (V^s) (Subtype.val : {j // P.Site j} → I)
    (fun x hx hz => hsep x hx fun j hj => hz ⟨j,hj⟩)
  let b (k) := (a k).val
  let L := sampleMixed P b (s+2)
  have unit (k) : Pi.single k 1 ∈ L.range := by
    obtain ⟨i,j,hij,hi,hj⟩ := (a k).property
    obtain ⟨y,hy⟩ := mixed_product P i j hij
    let x := e.symm (Pi.single k 1)
    have hh : x.val * y.val.val ∈ V^(s+2) := by
      rw [pow_add]; exact Submodule.mul_mem_mul x.property y.val.property
    have hz : (⟨_,hh⟩ : (V^(s+2) : Space I)) ∈ (pureEval P (s+2)).ker := by
      rw [LinearMap.mem_ker]
      funext l
      change x.val (P.a l) * y.val.val (P.a l) = 0
      rw [show y.val.val (P.a l) = 0 from congrFun (LinearMap.mem_ker.mp y.property) l,mul_zero]
    let c := P.u i (b k) * P.u j (b k)
    have hc : c ≠ 0 := mul_ne_zero hi hj
    refine ⟨c⁻¹ • ⟨_,hz⟩,?_⟩
    rw [map_smul]
    funext l
    change c⁻¹ * (x.val (b l) * y.val.val (b l)) = _
    have hx : x.val (b l) = (Pi.single k 1 : Fin (finrank ℂ (V^s : Space I)) → ℂ) l :=
      by unfold b; rw [← he]; simp [x]
    rw [hx]
    by_cases h : l = k
    · subst l
      rw [Pi.single_eq_same,one_mul,hy]
      exact inv_mul_cancel₀ hc
    simp [h]
  have hs : Function.Surjective L := by
    intro y
    have ht : y = ∑ k, y k • Pi.single k 1 := by
      funext l
      simp [Finset.sum_apply,Pi.single_apply]
    exact show y ∈ L.range from ht.symm ▸ Submodule.sum_mem _ (fun k _ =>
      L.range.smul_mem (y k) (unit k))
  have hr := LinearMap.finrank_le_finrank_of_surjective hs
  rw [Module.finrank_pi,Fintype.card_fin] at hr
  rw [pure_split P h1 (by omega : 1 ≤ s+2)]
  exact Nat.add_le_add_left hr _

end
end RhoFloor.Track61
