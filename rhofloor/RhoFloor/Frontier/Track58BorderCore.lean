module

public import Mathlib

@[expose] public section

namespace RhoFloor.Track58
noncomputable section
open Module Submodule Finset

open Filter Topology Matrix

section Lift
variable {K A : Type} [RCLike K] [NormedAddCommGroup A] [NormedSpace K A] [CompleteSpace A]

/-- The simple root lifts over either scalar field by the inverse function theorem. -/
theorem root_lift {a : A} {S : Set A} (ha : a ∈ closure S) (g : A × K → K)
    (hc : ContDiff K 1 g) (hz : g (a,0) = 0)
    {b : K} (hb : b ≠ 0) (hd : HasDerivAt (fun t => g (a,t)) b 0) :
    (a,(0:K)) ∈ closure {x : A × K | x.1 ∈ S ∧ g x = 0} := by
  let D := fderiv K g (a,0)
  have hD : HasStrictFDerivAt g D (a,0) := hc.hasStrictFDerivAt one_ne_zero
  have h1 : D (0,1) = b := by
    have hh : HasDerivAt (fun t : K => (a,t)) (0,1) 0 :=
      (hasDerivAt_const (0:K) a).prodMk (hasDerivAt_id' _)
    exact (hD.hasFDerivAt.comp_hasDerivAt (f := fun t => (a,t)) 0 hh).unique hd
  have hs := (hasStrictFDerivAt_fst.prodMk hD).map_nhds_eq_of_surj
  have hm : Filter.map (fun x : A × K => (x.1,g x)) (𝓝 (a,0)) = 𝓝 (a,0) := by
    nth_rw 2 [← hz]
    apply hs
    apply LinearMap.range_eq_top.mpr
    rintro ⟨x,y⟩
    refine ⟨(x,0) + ((y-D (x,0))/b) • ((0,1) : A × K), ?_⟩
    apply Prod.ext
    · simp
    · change D _ = y
      rw [map_add, map_smul, h1, smul_eq_mul, div_mul_cancel₀ _ hb]; abel
  have hfreq : ∃ᶠ x in 𝓝 (a,(0:K)), x.1 ∈ S ∧ x.2 = 0 := by
    have ht : Tendsto (fun x : A => (x,(0:K))) (𝓝 a) (𝓝 (a,0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    exact ht.frequently (show ∃ᶠ x in 𝓝 a, x ∈ S ∧ (0:K) = 0 by
      simpa using mem_closure_iff_frequently.mp ha)
  rw [← hm, frequently_map] at hfreq
  exact mem_closure_iff_frequently.mpr hfreq

end Lift

variable {K ι : Type} [RCLike K] [Fintype ι] {s d : ℕ}

abbrev Coeff (K ι : Type) (s : ℕ) := (Fin s → Option ι) → K

/-- Ordered monomial coefficients, with `none` denoting a factor of one. -/
def valAt (c : Coeff K ι s) (x : ι → K) :=
  ∑ u, c u * ∏ i, (u i).elim 1 x

theorem valAt_smooth : ContDiff K 1 (fun z : Coeff K ι s × (ι → K) => valAt z.1 z.2) := by
  unfold valAt
  apply ContDiff.sum
  intro u _
  apply ContDiff.mul (by fun_prop)
  apply contDiff_prod
  intro i _
  cases u i <;> simp <;> fun_prop

abbrev Sq (K : Type) (s : ℕ) := Matrix (Fin s) (Fin s) K

def detCoeffs (K ι : Type) [RCLike K] [Fintype ι] (s : ℕ) : Set (Coeff K ι s) :=
  {c | ∃ (A : Sq K s) (L : (ι → K) →ₗ[K] Sq K s), ∀ x, valAt c x = (A + L x).det}

/-- Restricting a homogeneously padded pencil to padding coordinate one gives
an affine pencil. We allow all affine pencils in this coefficient closure. -/
def BorderRep (f : (ι → K) → K) (s : ℕ) :=
  ∃ c ∈ closure (detCoeffs K ι s), ∀ x, valAt c x = f x

def borderDC (K : Type) [RCLike K] {ι : Type} [Fintype ι] (f : (ι → K) → K) : ℕ∞ :=
  ⨅ s : ℕ, ⨅ _ : BorderRep f s, (s : ℕ∞)

def alphaLin (K : Type) [Field K] {ι : Type} [Fintype ι] (f : (ι → K) → K) (p : ι → K) :=
  sSup {m : ℕ | ∃ W : Submodule K (ι → K), p ∈ W ∧ (∀ x ∈ W, f x = 0) ∧ finrank K W = m}

def SmoothZero (f : (ι → K) → K) (p : ι → K) :=
  f p = 0 ∧ ∃ (v : ι → K) (b : K), b ≠ 0 ∧ HasDerivAt (fun t : K => f (p + t • v)) b 0

abbrev Euc (K ι : Type) [RCLike K] := EuclideanSpace K ι
def unLp (K ι : Type) [RCLike K] [Fintype ι] : Euc K ι ≃L[K] (ι → K) :=
  PiLp.continuousLinearEquiv 2 K (fun _ => K)

theorem pencil_frame {c : Coeff K ι s} (hc : c ∈ detCoeffs K ι s)
    {x : ι → K} (hx : valAt c x = 0) :
    ∃ B : Fin (Fintype.card ι - s) → Euc K ι, Orthonormal K B ∧
      ∀ a : Fin (Fintype.card ι - s) → K, valAt c (x + ∑ i, a i • unLp K ι (B i)) = 0 := by
  obtain ⟨A,L,h⟩ := hc
  rw [h] at hx
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hx
  let D : Euc K ι →ₗ[K] (Fin s → K) := {
    toFun := fun z => L (unLp K ι z) *ᵥ v
    map_add' := by intros; simp [add_mulVec]
    map_smul' := by intros; simp [smul_mulVec] }
  have hdim : Fintype.card ι - s ≤ finrank K D.ker := by
    have h1 := D.finrank_range_add_finrank_ker
    have h2 := D.range.finrank_le
    rw [Module.finrank_pi, Fintype.card_fin] at h2
    rw [finrank_euclideanSpace] at h1
    omega
  let B := stdOrthonormalBasis K D.ker
  let e := Fin.castLEEmb hdim
  refine ⟨fun i => B (e i), ?_, ?_⟩
  · rw [orthonormal_iff_ite]
    exact orthonormal_iff_ite.mp (B.orthonormal.comp e e.injective)
  · intro a
    rw [h, map_add, ← add_assoc, map_sum]
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨v,hv,?_⟩
    rw [add_mulVec, he, zero_add, sum_mulVec]
    apply sum_eq_zero
    intro i _
    rw [map_smul, smul_mulVec]
    have hi : L (unLp K ι (B (e i))) *ᵥ v = 0 := (B (e i)).property
    rw [hi, smul_zero]


theorem compact_frame {m : ℕ} (B : ℕ → Fin m → Euc K ι) (hB : ∀ n, Orthonormal K (B n)) :
    ∃ (U : Fin m → Euc K ι) (φ : ℕ → ℕ),
      Orthonormal K U ∧ StrictMono φ ∧ Tendsto (B ∘ φ) atTop (𝓝 U) := by
  have hc : IsCompact {x : Fin m → Euc K ι | ∀ i, x i ∈ Metric.sphere 0 1} :=
    isCompact_pi_infinite fun _ => isCompact_sphere _ _
  obtain ⟨U,_,φ,hφ,ht⟩ := hc.tendsto_subseq (x := B)
    (fun n i => by simpa [Metric.mem_sphere] using (hB n).1 i)
  refine ⟨U,φ,orthonormal_iff_ite.mpr ?_,hφ,ht⟩
  intro i j
  apply tendsto_nhds_unique ((tendsto_pi_nhds.mp ht i).inner (𝕜 := K) (tendsto_pi_nhds.mp ht j))
  simp only [Function.comp_apply, fun n => orthonormal_iff_ite.mp (hB n) i j]
  exact tendsto_const_nhds

theorem incidence_limit {f : (ι → K) → K} {p : ι → K}
    (hp : SmoothZero f p) (hr : BorderRep f s) :
    ∃ W : Submodule K (ι → K), Fintype.card ι - s ≤ finrank K W ∧ ∀ y ∈ W, f (p+y) = 0 := by
  obtain ⟨c,hc,he⟩ := hr
  obtain ⟨hz,v,b,hb,hd⟩ := hp
  let g := fun z : Coeff K ι s × K => valAt z.1 (p + z.2 • v)
  have hg : ContDiff K 1 g := valAt_smooth.comp (f := fun z : Coeff K ι s × K =>
    (z.1,p + z.2 • v)) (by fun_prop)
  have h := root_lift hc g hg (by simp [g,he,hz]) hb (by simpa only [g,he] using hd)
  obtain ⟨z,hz',ht⟩ := mem_closure_iff_seq_limit.mp h
  choose B hB h0 using fun n => pencil_frame (hz' n).1
    (x := p + (z n).2 • v) (hz' n).2
  obtain ⟨U,φ,hu,hφ,ht'⟩ := compact_frame B hB
  let Y := unLp K ι ∘ U
  refine ⟨span K (Set.range Y), ?_, ?_⟩
  · have hi : LinearIndependent K Y := hu.linearIndependent.map'
      (unLp K ι).toLinearEquiv.toLinearMap (LinearMap.ker_eq_bot.mpr (unLp K ι).injective)
    rw [finrank_span_eq_card hi, Fintype.card_fin]
  intro y hy
  obtain ⟨a,rfl⟩ := (mem_span_range_iff_exists_fun K).mp hy
  have ht₀ := ht.comp hφ.tendsto_atTop
  have hsum := tendsto_finsetSum univ fun i _ =>
    (((unLp K ι).continuous.tendsto _).comp (tendsto_pi_nhds.mp ht' i)).const_smul (a i)
  have hpoint := (tendsto_const_nhds (x := p)).add (ht₀.snd_nhds.smul (tendsto_const_nhds (x := v)))
  have hv := (valAt_smooth.continuous.tendsto _).comp
    (ht₀.fst_nhds.prodMk_nhds (hpoint.add hsum))
  simp only [Function.comp_def, zero_smul, add_zero, he, h0] at hv
  exact tendsto_nhds_unique hv tendsto_const_nhds

omit [Fintype ι] in
theorem through_origin {f : (ι → K) → K} {p : ι → K}
    (hf : Continuous f) (hom : ∀ (t : K) x, f (t • x) = t^d * f x)
    (W : Submodule K (ι → K)) (h : ∀ y ∈ W, f (p+y) = 0) :
    ∀ x ∈ K ∙ p ⊔ W, f x = 0 := by
  intro x hx
  obtain ⟨z,hz,y,hy,rfl⟩ := mem_sup.mp hx
  obtain ⟨a,rfl⟩ := mem_span_singleton.mp hz
  have h₁ (t : K) (ht : t ≠ 0) : f (t • p + y) = 0 := by
    have he := hom t (p + t⁻¹ • y)
    simpa [h _ (W.smul_mem _ hy), smul_add, smul_inv_smul₀ ht] using he
  by_cases ha : a = 0
  · subst a
    have hc : Continuous (fun t : K => f (t • p + y)) := by fun_prop
    exact tendsto_nhds_unique (hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0:K)}ᶜ)))
      (tendsto_const_nhds.congr' ((eventually_mem_nhdsWithin (s := {(0:K)}ᶜ)).mono fun t ht => (h₁ t ht).symm))
  exact h₁ a ha

theorem grassmannian_linearSubspace_border_dc_lb {f : (ι → K) → K} {p : ι → K}
    (hf : Continuous f) (hom : ∀ (t : K) x, f (t • x) = t^d * f x) (hp : SmoothZero f p) :
    ((Fintype.card ι - alphaLin K f p : ℕ) : ℕ∞) ≤ borderDC K f := by
  refine le_iInf fun s => le_iInf fun hr => ?_
  obtain ⟨W,hw,hz⟩ := incidence_limit hp hr
  let Z := K ∙ p ⊔ W
  have hm : finrank K Z ≤ alphaLin K f p := by
    apply le_csSup
    · refine ⟨Fintype.card ι, ?_⟩
      rintro _ ⟨Y,_,_,rfl⟩
      simpa using Y.finrank_le
    · exact ⟨Z,mem_sup_left (mem_span_singleton_self _),through_origin hf hom W hz,rfl⟩
  have hh := hw.trans ((finrank_mono (show W ≤ Z from le_sup_right)).trans hm)
  exact_mod_cast (show Fintype.card ι - alphaLin K f p ≤ s by omega)


section Lorentz
variable {n : ℕ}

def lorentz (k : ℕ) (x : Option (Fin n) → ℝ) :=
  (∑ i : Fin n, x (some i)^(2*k)) - x none^(2*k)

theorem real_lorentz_border_dc_ge_pred_N (k n : ℕ) (hk : 1 ≤ k) (hn : 2 ≤ n) :
    ((n+1-1 : ℕ) : ℕ∞) ≤ borderDC ℝ (lorentz (n := n) k) := by
  let j : Fin n := ⟨0,by omega⟩
  let p : Option (Fin n) → ℝ := fun o => o.elim 1 (fun i => if i = j then 1 else 0)
  let v : Option (Fin n) → ℝ := fun o => o.elim 1 (fun _ => 0)
  have hk' : 2*k ≠ 0 := by omega
  have hi : (∑ i : Fin n, p (some i)^(2*k)) = 1 := by
    rw [Fintype.sum_eq_single j]
    · simp [p]
    · intro i h; simp [p,h,zero_pow hk']
  have hp : SmoothZero (lorentz k) p := by
    refine ⟨by simp only [lorentz,hi]; simp [p], v, -((2*k:ℕ) : ℝ), by exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hk'), ?_⟩
    have h : (fun t : ℝ => lorentz k (p + t • v)) = (fun t : ℝ => 1 - (1+t)^(2*k)) := by
      funext t
      simp only [lorentz, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        show ∀ i, v (some i) = 0 from fun _ => rfl, mul_zero, add_zero, hi]
      simp [p,v]
    rw [h]
    simpa using ((((hasDerivAt_id' (0:ℝ)).const_add 1).pow (2*k)).const_sub 1)
  have cap : alphaLin ℝ (lorentz k) p ≤ 1 := by
    apply csSup_le'
    rintro _ ⟨W,_,hw,rfl⟩
    let L : W →ₗ[ℝ] ℝ := (LinearMap.proj none).comp W.subtype
    have hz : L.ker = ⊥ := by
      apply eq_bot_iff.mpr
      intro x hx
      have hn' : x.val none = 0 := hx
      have hs := hw x x.property
      rw [lorentz,hn',zero_pow hk',sub_zero] at hs
      have h₁ := (sum_eq_zero_iff_of_nonneg (fun i _ => by
        rw [mul_comm 2 k, pow_mul]; exact sq_nonneg _)).mp hs
      apply Subtype.ext
      funext o
      cases o with
      | none => exact hn'
      | some i => exact eq_zero_of_pow_eq_zero (h₁ i (mem_univ _))
    have hh := L.finrank_range_add_finrank_ker
    rw [hz,finrank_bot,add_zero] at hh
    exact hh.ge.trans (L.range.finrank_le.trans (Module.finrank_self ℝ).le)
  have hom (t : ℝ) (x : Option (Fin n) → ℝ) : lorentz k (t • x) = t^(2*k)*lorentz k x := by
    simp [lorentz, mul_pow, mul_sub, Finset.mul_sum]
  refine le_trans ?_ (grassmannian_linearSubspace_border_dc_lb
    (by unfold lorentz; fun_prop) hom hp)
  simp only [Fintype.card_option, Fintype.card_fin, Nat.cast_le]
  omega

def schur (t : ℝ) (x : Fin n → ℝ) : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ :=
  fromBlocks (t • (1 : Matrix Unit Unit ℝ)) (of fun _ i => x i) (of fun i _ => x i) (t • 1)

theorem schur_complement_real_lorentz_ub (hn : 1 ≤ n) (x : Fin n → ℝ) (t : ℝ) :
    (schur t x).det = t^(n-1) * (t^2 - ∑ i, x i^2) := by
  have aux (u : ℝ) (hu : u ≠ 0) :
      (schur u x).det = u^(n-1) * (u^2 - ∑ i, x i^2) := by
    let _ : Invertible (u • (1 : Sq ℝ n)) :=
      ⟨u⁻¹ • 1, by rw [smul_mul_assoc, one_mul, smul_smul, inv_mul_cancel₀ hu, one_smul],
        by rw [smul_mul_assoc, one_mul, smul_smul, mul_inv_cancel₀ hu, one_smul]⟩
    rw [schur, det_fromBlocks₂₂, det_smul, det_one, mul_one, Fintype.card_fin,
      show ⅟(u • (1 : Sq ℝ n)) = u⁻¹ • 1 from rfl, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, det_unique]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      Matrix.mul_apply, Matrix.of_apply, sq]
    nth_rw 1 [show n = n-1+1 by omega, pow_succ]
    field_simp
  by_cases h : t = 0
  · subst t
    have hc : Continuous (fun t => (schur t x).det) := by
      apply Continuous.matrix_det
      apply continuous_matrix
      rintro (i|i) (j|j) <;> simp [schur] <;> fun_prop
    have hd : Continuous (fun t : ℝ => t^(n-1) * (t^2 - ∑ i, x i^2)) := by fun_prop
    exact tendsto_nhds_unique ((hc.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))) (((hd.tendsto 0).mono_left nhdsWithin_le_nhds).congr'
        (eventually_mem_nhdsWithin.mono fun u hu => (aux u hu).symm))
  exact aux t h

end Lorentz

section Padding
variable {R X : Type} [CommRing R] [AddCommGroup X] [Module R X]

def detImage (R X I : Type) [CommRing R] [AddCommGroup X] [Module R X]
    [DecidableEq I] [Fintype I] : Set (X → R) :=
  {f | ∃ L : X →ₗ[R] Matrix I I R, ∀ x, (L x).det = f x}

theorem reducible_padding_blockDiag_mem_detImage (k : ℕ) (l : X →ₗ[R] R)
    {f : X → R} (h : f ∈ detImage R X (Fin 3)) :
    (fun x => l x ^ k * f x) ∈ detImage R X (Fin k ⊕ Fin 3) := by
  obtain ⟨L,hL⟩ := h
  refine ⟨{toFun := fun x => Matrix.fromBlocks (l x • (1 : Sq R k)) 0 0 (L x)
           map_add' := ?_, map_smul' := ?_}, ?_⟩
  · intro x y
    ext (i|i) (j|j) <;> simp [add_mul]
  · intro c x
    ext (i|i) (j|j) <;> simp [mul_assoc]
  · intro x
    simp [det_fromBlocks_zero₂₁, hL]

theorem reducible_padding_closure [TopologicalSpace R] [ContinuousMul R]
    (k : ℕ) (l : X →ₗ[R] R) {f : X → R} (h : f ∈ closure (detImage R X (Fin 3))) :
    (fun x => l x ^ k * f x) ∈ closure (detImage R X (Fin k ⊕ Fin 3)) :=
  (show Continuous (fun g : X → R => fun x => l x ^ k * g x) by fun_prop).closure_preimage_subset _
    (closure_mono (fun _ hh => reducible_padding_blockDiag_mem_detImage k l hh) h)

end Padding

end
end RhoFloor.Track58
