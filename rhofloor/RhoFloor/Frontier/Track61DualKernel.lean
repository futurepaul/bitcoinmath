module

public import RhoFloor.Frontier.Track58GrassmannianBorderDC

@[expose] public section

namespace RhoFloor.Track61
noncomputable section
open Module Submodule Finset Equiv RhoFloor.Track58

open Matrix Filter Topology
open scoped Matrix.Norms.Elementwise
variable {K I : Type} [RCLike K] [Fintype I] {s d : ℕ}

/-- Equality of projective differentials expressed by all two-by-two minors.
This definition also allows a singular point on the fiber. -/
def gauss (f : (I → K) → K) (p x : I → K) : Prop :=
  f x = 0 ∧ ∀ a b, fderiv K f x a * fderiv K f p b = fderiv K f x b * fderiv K f p a

theorem line_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace K E] {f : E → K}
    (hf : Differentiable K f) (x v : E) :
    HasDerivAt (fun t : K => f (x + t • v)) (fderiv K f x v) 0 := by
  have he : HasDerivAt (fun t : K => x + t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0:K)).smul_const v).const_add x)
  simpa [Function.comp_def] using (hf _).hasFDerivAt.comp_hasDerivAt 0 he

theorem det_diff : Differentiable K (det : Sq K s → K) := by
  change Differentiable K (fun M : Sq K s => M.det)
  simp_rw [Matrix.det_apply']
  fun_prop

theorem det_null_deriv (A B : Sq K s) (v w : Fin s → K) (hv : v ≠ 0) (hw : w ≠ 0)
    (hl : v ᵥ* A = 0) (hr : A *ᵥ w = 0) (h : v ⬝ᵥ B *ᵥ w = 0) :
    fderiv K det A B = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
  let u : Fin s → K := Pi.single i (w i)⁻¹
  have hu : u ⬝ᵥ w = 1 := by unfold u; rw [single_dotProduct,inv_mul_cancel₀ hi]
  let C := vecMulVec (B *ᵥ w) u
  have hc : v ᵥ* C = 0 := by unfold C; rw [vecMul_vecMulVec,h,zero_smul]
  have he : (B-C) *ᵥ w = 0 := by
    unfold C
    rw [sub_mulVec,vecMulVec_mulVec,hu,MulOpposite.op_one,one_smul,sub_self]
  have left : (fun t : K => (A + t • C).det) = fun _ => 0 := by
    funext t
    rw [← det_transpose]
    exact exists_mulVec_eq_zero_iff.mp ⟨v,hv,by
      rw [mulVec_transpose,vecMul_add,vecMul_smul,hl,hc,smul_zero,zero_add]⟩
  have right : (fun t : K => (A + t • (B-C)).det) = fun _ => 0 := by
    funext t
    exact exists_mulVec_eq_zero_iff.mp ⟨w,hw,by
      rw [add_mulVec,smul_mulVec,hr,he,smul_zero,zero_add]⟩
  have h₁ := line_deriv det_diff A C
  have h₂ := line_deriv det_diff A (B-C)
  rw [left] at h₁
  rw [right] at h₂
  have hd := h₂.unique (hasDerivAt_const _ _)
  rwa [map_sub,h₁.unique (hasDerivAt_const _ _),sub_zero] at hd

theorem pencil_gauss {c : Coeff K I s} (A : Sq K s) (L : (I → K) →ₗ[K] Sq K s)
    (hc : ∀ x, valAt c x = (A+L x).det) (v w : Fin s → K) (hv : v ≠ 0) (hw : w ≠ 0)
    (p x : I → K) (hl : v ᵥ* (A+L p) = 0) (hr : (A+L p) *ᵥ w = 0)
    (hl' : v ᵥ* (A+L x) = 0) (hr' : (A+L x) *ᵥ w = 0) : gauss (valAt c) p x := by
  have hf : Differentiable K (valAt c) := by
    exact (valAt_smooth (s := s) (ι := I) (K := K)).differentiable one_ne_zero |>.comp
      (f := fun x => (c,x)) (by fun_prop)
  let q (y : I → K) := v ⬝ᵥ L y *ᵥ w
  have zero (z : I → K) (lz : v ᵥ* (A+L z) = 0) (rz : (A+L z) *ᵥ w = 0)
      (y : I → K) (hy : q y = 0) : fderiv K (valAt c) z y = 0 := by
    have h := line_deriv hf z y
    simp_rw [hc,map_add,map_smul,← add_assoc] at h
    exact (h.unique (line_deriv det_diff _ _)).trans (det_null_deriv _ _ v w hv hw lz rz hy)
  refine ⟨(hc x).trans (exists_mulVec_eq_zero_iff.mp ⟨w,hw,hr'⟩),?_⟩
  intro a b
  have hz : q (q b • a - q a • b) = 0 := by
    unfold q
    rw [map_sub,map_smul,map_smul,sub_mulVec,smul_mulVec,smul_mulVec,dotProduct_sub,
      dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,mul_comm,sub_self]
  by_cases h : q a = 0
  · rw [zero p hl hr a h,zero x hl' hr' a h,zero_mul,mul_zero]
  have h₁ := zero p hl hr _ hz
  have h₂ := zero x hl' hr' _ hz
  simp only [map_sub,map_smul,smul_eq_mul] at h₁ h₂
  apply mul_left_cancel₀ h
  linear_combination -(fderiv K (valAt c) x a) * h₁ + (fderiv K (valAt c) p a) * h₂

theorem dual_frame {c : Coeff K I s} (hc : c ∈ detCoeffs K I s)
    {p : I → K} (hp : valAt c p = 0) :
    ∃ B : Fin (Fintype.card I + 1 - 2*s) → Euc K I, Orthonormal K B ∧
      ∀ a : Fin (Fintype.card I + 1 - 2*s) → K,
        gauss (valAt c) p (p + ∑ i, a i • unLp K I (B i)) := by
  obtain ⟨A,L,h⟩ := hc
  rw [h] at hp
  obtain ⟨w,hw,hr⟩ := exists_mulVec_eq_zero_iff.mpr hp
  obtain ⟨v,hv,hl⟩ := exists_mulVec_eq_zero_iff.mpr ((det_transpose (A+L p)).trans hp)
  rw [mulVec_transpose] at hl
  let D : Euc K I →ₗ[K] (Fin s → K) × (Fin s → K) := {
    toFun := fun z => (L (unLp K I z) *ᵥ w, v ᵥ* L (unLp K I z))
    map_add' := by intros; simp [add_mulVec,vecMul_add]
    map_smul' := by intros; simp [smul_mulVec,vecMul_smul] }
  have ht : D.range < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro he
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    obtain ⟨z,hz⟩ := LinearMap.range_eq_top.mp he (Pi.single i 1,0)
    have hq : v ⬝ᵥ (D z).1 = (D z).2 ⬝ᵥ w := dotProduct_mulVec v (L (unLp K I z)) w
    rw [hz] at hq
    exact hi (by simpa using hq)
  have hd : Fintype.card I + 1 - 2*s ≤ finrank K D.ker := by
    have h₁ := D.finrank_range_add_finrank_ker
    have h₂ := finrank_lt_finrank_of_lt ht
    rw [finrank_top,Module.finrank_prod,Module.finrank_pi,Fintype.card_fin] at h₂
    rw [finrank_euclideanSpace] at h₁
    omega
  let B := stdOrthonormalBasis K D.ker
  let e := Fin.castLEEmb hd
  refine ⟨fun i => B (e i),B.orthonormal.comp e e.injective,fun a => ?_⟩
  have he : D (∑ i, a i • (B (e i) : Euc K I)) = 0 := by
    rw [map_sum]
    exact sum_eq_zero fun i _ => by rw [map_smul,show D (B (e i)) = 0 from
      (B (e i)).property,smul_zero]
  have he' : L (unLp K I (∑ i, a i • (B (e i) : Euc K I))) *ᵥ w = 0 := congrArg Prod.fst he
  have he'' : v ᵥ* L (unLp K I (∑ i, a i • (B (e i) : Euc K I))) = 0 := congrArg Prod.snd he
  apply pencil_gauss A L h v w hv hw p _ hl hr
  · rw [map_add,← add_assoc,vecMul_add,hl,zero_add]
    simpa only [map_sum,map_smul] using he''
  · rw [map_add,← add_assoc,add_mulVec,hr,zero_add]
    simpa only [map_sum,map_smul] using he'

theorem joint_deriv (a : I → K) :
    Continuous (fun z : Coeff K I s × (I → K) => fderiv K (valAt z.1) z.2 a) := by
  let g : Coeff K I s × (I → K) → K := fun z => valAt z.1 z.2
  have hg : ContDiff K 1 g := valAt_smooth
  have he (z : Coeff K I s × (I → K)) :
      fderiv K (valAt z.1) z.2 a = fderiv K g z (0,a) := by
    have h := line_deriv (hg.differentiable one_ne_zero) z (0,a)
    have hf : Differentiable K (valAt z.1) :=
      (hg.differentiable one_ne_zero).comp (f := fun x => (z.1,x)) (by fun_prop)
    have hh : (fun t : K => g (z + t • ((0,a) : Coeff K I s × (I → K)))) =
        fun t => valAt z.1 (z.2 + t • a) := by funext t; simp [g]
    rw [hh] at h
    exact (line_deriv hf _ _).unique h
  simp_rw [he]
  exact (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem gauss_limit {c : ℕ → Coeff K I s} {c₀ : Coeff K I s} {x p : ℕ → I → K} {x₀ p₀ : I → K}
    (hc : Tendsto c atTop (𝓝 c₀)) (hx : Tendsto x atTop (𝓝 x₀)) (hp : Tendsto p atTop (𝓝 p₀))
    (h : ∀ n, gauss (valAt (c n)) (p n) (x n)) : gauss (valAt c₀) p₀ x₀ := by
  constructor
  · have hv := (valAt_smooth.continuous.tendsto _).comp (hc.prodMk_nhds hx)
    exact tendsto_nhds_unique hv (tendsto_const_nhds.congr fun n => (h n).1.symm)
  intro a b
  have hxa := ((joint_deriv a).tendsto _).comp (hc.prodMk_nhds hx)
  have hxb := ((joint_deriv b).tendsto _).comp (hc.prodMk_nhds hx)
  have hpa := ((joint_deriv a).tendsto _).comp (hc.prodMk_nhds hp)
  have hpb := ((joint_deriv b).tendsto _).comp (hc.prodMk_nhds hp)
  exact tendsto_nhds_unique (hxa.mul hpb) ((hxb.mul hpa).congr fun n => ((h n).2 a b).symm)

theorem dual_incidence {f : (I → K) → K} {p : I → K}
    (hp : SmoothZero f p) (hr : BorderRep f s) :
    ∃ W : Submodule K (I → K), Fintype.card I + 1 - 2*s ≤ finrank K W ∧
      ∀ y ∈ W, gauss f p (p+y) := by
  obtain ⟨c,hc,he⟩ := hr
  obtain ⟨hz,v,b,hb,hd⟩ := hp
  let g := fun z : Coeff K I s × K => valAt z.1 (p + z.2 • v)
  have hg : ContDiff K 1 g := valAt_smooth.comp (f := fun z : Coeff K I s × K =>
    (z.1,p + z.2 • v)) (by fun_prop)
  have h := root_lift hc g hg (by simp [g,he,hz]) hb
    (by simpa only [g,he] using hd)
  obtain ⟨z,hz',ht⟩ := mem_closure_iff_seq_limit.mp h
  choose B hB h0 using fun n => dual_frame (hz' n).1
    (p := p + (z n).2 • v) (hz' n).2
  obtain ⟨U,φ,hu,hφ,ht'⟩ := compact_frame B hB
  let Y := unLp K I ∘ U
  refine ⟨span K (Set.range Y), ?_, ?_⟩
  · have hi : LinearIndependent K Y := hu.linearIndependent.map'
      (unLp K I).toLinearEquiv.toLinearMap (LinearMap.ker_eq_bot.mpr (unLp K I).injective)
    rw [finrank_span_eq_card hi,Fintype.card_fin]
  intro y hy
  obtain ⟨a,rfl⟩ := (mem_span_range_iff_exists_fun K).mp hy
  have ht₀ := ht.comp hφ.tendsto_atTop
  have hsum := tendsto_finsetSum univ fun i _ =>
    (((unLp K I).continuous.tendsto _).comp (tendsto_pi_nhds.mp ht' i)).const_smul (a i)
  have hpoint := (tendsto_const_nhds (x := p)).add (ht₀.snd_nhds.smul (tendsto_const_nhds (x := v)))
  have hlim := gauss_limit ht₀.fst_nhds (hpoint.add hsum) hpoint (fun n => h0 (φ n) a)
  simpa only [Y,Function.comp_apply,zero_smul,add_zero,show valAt c = f from funext he] using hlim

theorem gauss_through {f : (I → K) → K} {p : I → K} (hf : ContDiff K 1 f)
    (hom : ∀ (t : K) x, f (t • x) = t^d * f x)
    (W : Submodule K (I → K)) (h : ∀ y ∈ W, gauss f p (p+y)) :
    ∀ x ∈ K ∙ p ⊔ W, gauss f p x := by
  intro x hx
  refine ⟨through_origin hf.continuous hom W (fun y hy => (h y hy).1) x hx,?_⟩
  intro a b
  obtain ⟨z,hz,y,hy,rfl⟩ := mem_sup.mp hx
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp hz
  let G (t : K) := fderiv K f (t • p + y) a * fderiv K f p b -
    fderiv K f (t • p + y) b * fderiv K f p a
  have he (u : K) (hu : u ≠ 0) : G u = 0 := by
    let w := p + u⁻¹ • y
    have scale (v : I → K) :
        u * fderiv K f (u • p + y) v = u^d * fderiv K f w v := by
      have hd := hf.differentiable one_ne_zero
      have hh := line_deriv hd (u • p+y) (u • v)
      have eq (s : K) : f (u • p + y + s • u • v) = u^d * f (w + s • v) := by
        rw [← hom,smul_add,smul_comm u s]
        simp [w,smul_add,smul_inv_smul₀ hu]
      simp_rw [eq] at hh
      rw [map_smul,smul_eq_mul] at hh
      exact hh.unique ((line_deriv hd w v).const_mul _)
    apply mul_left_cancel₀ hu
    unfold G
    rw [mul_zero,mul_sub,← mul_assoc,← mul_assoc,scale,scale,mul_assoc,mul_assoc (u^d),
      (h _ (W.smul_mem u⁻¹ hy)).2 a b,sub_self]
  apply sub_eq_zero.mp
  change G t = 0
  by_cases ht : t = 0
  · subst t
    have hc : Continuous G := by
      have hD := hf.continuous_fderiv one_ne_zero
      unfold G
      fun_prop
    exact tendsto_nhds_unique ((hc.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := {(0:K)}ᶜ))) (tendsto_const_nhds.congr'
        (eventually_mem_nhdsWithin.mono fun u hu => (he u hu).symm))
  exact he t ht

def alphaGauss (K : Type) [RCLike K] {I : Type} [Fintype I] (f : (I → K) → K) (p : I → K) :=
  sSup {m : ℕ | ∃ Z : Submodule K (I → K), p ∈ Z ∧ (∀ x ∈ Z, gauss f p x) ∧ finrank K Z = m}

theorem dual_kernel_gauss_border_dc_lb {f : (I → K) → K} {p : I → K}
    (hf : ContDiff K 1 f) (hom : ∀ (t : K) x, f (t • x) = t^d * f x) (hp : SmoothZero f p) :
    (((Fintype.card I + 2 - alphaGauss K f p)/2 : ℕ) : ℕ∞) ≤ borderDC K f := by
  refine le_iInf fun s => le_iInf fun hr => ?_
  obtain ⟨W,hw,hg⟩ := dual_incidence hp hr
  let Z := K ∙ p ⊔ W
  have hm : finrank K Z ≤ alphaGauss K f p := by
    apply le_csSup
    · refine ⟨Fintype.card I, ?_⟩
      rintro _ ⟨Y,_,_,rfl⟩
      simpa using Y.finrank_le
    exact ⟨Z,mem_sup_left (mem_span_singleton_self _),gauss_through hf hom W hg,rfl⟩
  have hh := hw.trans ((finrank_mono (show W ≤ Z from le_sup_right)).trans hm)
  rw [Nat.cast_le]
  omega

end
end RhoFloor.Track61
