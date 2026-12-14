module

public import RhoFloor.Frontier.Track58BorderCore
public import RhoFloor.Frontier.Track58BoundaryCertsAndTeleportation

@[expose] public section
namespace RhoFloor.Track58
noncomputable section
open Module Submodule Finset Filter Topology

/-- A smooth map whose values lie in the range of its derivative at zero
covers a neighborhood there, relative to that linear range. -/
theorem tangent_line_image {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (D : E → F) (hc : ContDiff ℂ 1 D)
    (hD : ∀ u, D u ∈ (fderiv ℂ D 0).toLinearMap.range)
    {y : F} (hy : y ∈ (fderiv ℂ D 0).toLinearMap.range) :
    ∀ᶠ t : ℂ in 𝓝 0, D 0 + t • y ∈ Set.range D := by
  let A := fderiv ℂ D 0
  let B := A.toLinearMap
  obtain ⟨J,hJ⟩ := B.rangeRestrict.exists_rightInverse_of_surjective B.range_rangeRestrict
  obtain ⟨L,hL⟩ := J.exists_extend
  let R := LinearMap.toContinuousLinearMap L
  have hr (u : F) (hu : u ∈ B.range) : A (R u) = u := by
    let v : B.range := ⟨u,hu⟩
    have h : L u = J v := DFunLike.congr_fun hL v
    change A (L u) = u
    rw [h]
    exact congrArg Subtype.val (DFunLike.congr_fun hJ v)
  let G := fun u => u + R (D u - D 0 - A u)
  have hd : HasStrictFDerivAt D A 0 := hc.hasStrictFDerivAt one_ne_zero
  have hg : HasStrictFDerivAt G (ContinuousLinearMap.id ℂ E) 0 := by
    have h := (hasStrictFDerivAt_id (𝕜 := ℂ) (0 : E)).add
      (R.hasStrictFDerivAt.comp 0 ((hd.sub_const (D 0)).sub A.hasStrictFDerivAt))
    simp only [sub_self,ContinuousLinearMap.comp_zero,add_zero] at h
    exact h
  have hg₀ : G 0 = 0 := by simp [G]
  have hn : map G (𝓝 0) = 𝓝 0 := by
    nth_rw 2 [← hg₀]
    exact hg.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr Function.surjective_id)
  obtain ⟨v,hv⟩ := hy
  have ht : Tendsto (fun t : ℂ => t • v) (𝓝 0) (𝓝 0) := by
    simpa using (show Tendsto (fun z : ℂ => z) (𝓝 0) (𝓝 0) from tendsto_id).smul_const v
  have hm : ∀ᶠ x in 𝓝 (0:E), x ∈ Set.range G :=
    hn ▸ (show ∀ᶠ x in map G (𝓝 (0:E)), x ∈ Set.range G from
      eventually_map.mpr (Eventually.of_forall fun x => ⟨x,rfl⟩))
  filter_upwards [ht.eventually hm] with t ht'
  obtain ⟨u,hu⟩ := ht'
  have hh := congrArg A hu
  have hmem : D u - D 0 - A u ∈ B.range :=
    sub_mem (sub_mem (hD _) (hD _)) ⟨u,rfl⟩
  change A v = y at hv
  rw [show G u = u + R (D u - D 0 - A u) from rfl,map_add,hr _ hmem,map_smul,hv] at hh
  exact ⟨u,by rw [← hh]; abel⟩

abbrev Four := Fin 4 → ℂ
abbrev Parameters := Fin 3 → Fin 3 → Four

def initial (x : Four) : Mat₃ ℂ :=
  !![x 0,x 2,x 3; x 1,x 3,x 0; x 2,0,x 1]

def vary (p : Parameters) (x : Four) : Mat₃ ℂ :=
  initial x + Matrix.of fun i j => ∑ k, p i j k * x k

def cofactorFour (x : Four) : Mat₃ ℂ :=
  let a := x 0
  let b := x 1
  let c := x 2
  let d := x 3
  !![d*b,a*c-b*b,-(d*c); -(c*b),a*b-d*c,c*c; a*c-d*d,d*b-a*a,a*d-b*c]

def unitParameter (i j : Fin 3) (k : Fin 4) : Parameters :=
  Pi.single i (Pi.single j (Pi.single k 1))

theorem vary_one (x : Four) (t : ℂ) (i j : Fin 3) (k : Fin 4) :
    (vary (t • unitParameter i j k) x).det =
      (vary 0 x).det + t * (cofactorFour x i j * x k) := by
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.det_fin_three,vary,Matrix.add_apply,Matrix.of_apply] <;>
    simp [initial,unitParameter,cofactorFour,Pi.single_apply,
      mul_ite,ite_mul] <;> ring

variable {ι : Type} [Fintype ι]

def cubicSample (x : ι → Four) (p : Parameters) (i : ι) := (vary p (x i)).det

theorem cubicSample_smooth (x : ι → Four) : ContDiff ℂ 1 (cubicSample x) := by
  unfold cubicSample
  apply contDiff_pi.mpr
  intro i
  simp only [vary,Matrix.det_fin_three,Matrix.add_apply,Matrix.of_apply]
  fun_prop

theorem cofactor_tangent (x : ι → Four) (i j : Fin 3) (k : Fin 4) :
    (fun r => cofactorFour (x r) i j * x r k) ∈
      (fderiv ℂ (cubicSample x) 0).toLinearMap.range := by
  let u := unitParameter i j k
  let y := fun r => cofactorFour (x r) i j * x r k
  have hd := (cubicSample_smooth x).hasStrictFDerivAt (x := 0) one_ne_zero
  have ht : HasDerivAt (fun t : ℂ => t • u) u 0 := by
    simpa using (hasDerivAt_id' (0:ℂ)).smul_const u
  have he : cubicSample x ∘ (fun t : ℂ => t • u) =
      fun t => cubicSample x 0 + t • y := by
    funext t r
    exact vary_one _ _ _ _ _
  have h₁ : HasFDerivAt (cubicSample x) (fderiv ℂ (cubicSample x) 0) ((0:ℂ) • u) := by
    rw [zero_smul]; exact hd.hasFDerivAt
  have h := h₁.comp_hasDerivAt 0 ht
  rw [he] at h
  have h₂ := ((hasDerivAt_id' (0:ℂ)).smul_const y).const_add (cubicSample x 0)
  exact ⟨u,h.unique (by simpa using h₂)⟩

omit [Fintype ι] in
theorem ordered_products (a : Fin 4 → ι → ℂ) (W : Submodule ℂ (ι → ℂ))
    (m000 : a 0*a 0*a 0 ∈ W)
    (m001 : a 0*a 0*a 1 ∈ W)
    (m002 : a 0*a 0*a 2 ∈ W)
    (m003 : a 0*a 0*a 3 ∈ W)
    (m011 : a 0*a 1*a 1 ∈ W)
    (m012 : a 0*a 1*a 2 ∈ W)
    (m013 : a 0*a 1*a 3 ∈ W)
    (m022 : a 0*a 2*a 2 ∈ W)
    (m023 : a 0*a 2*a 3 ∈ W)
    (m033 : a 0*a 3*a 3 ∈ W)
    (m111 : a 1*a 1*a 1 ∈ W)
    (m112 : a 1*a 1*a 2 ∈ W)
    (m113 : a 1*a 1*a 3 ∈ W)
    (m122 : a 1*a 2*a 2 ∈ W)
    (m123 : a 1*a 2*a 3 ∈ W)
    (m133 : a 1*a 3*a 3 ∈ W)
    (m222 : a 2*a 2*a 2 ∈ W)
    (m223 : a 2*a 2*a 3 ∈ W)
    (m233 : a 2*a 3*a 3 ∈ W)
    (m333 : a 3*a 3*a 3 ∈ W)
    (i j k : Fin 4) : a i*a j*a k ∈ W := by
  simp only [mul_left_comm,mul_comm] at *
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp only [Fin.zero_eta,Fin.reduceFinMk,mul_left_comm,mul_comm] <;> assumption

theorem cubic_tangent (x : ι → Four) (i j k : Fin 4) :
    (fun r => x r i * x r j * x r k) ∈
      (fderiv ℂ (cubicSample x) 0).toLinearMap.range := by
  let W := (fderiv ℂ (cubicSample x) 0).toLinearMap.range
  let a := fun (i : Fin 4) (r : ι) => x r i
  have h00 (l) : a 3*a 1*a l ∈ W := cofactor_tangent x 0 0 l
  have h01 (l) : (a 0*a 2-a 1*a 1)*a l ∈ W := cofactor_tangent x 0 1 l
  have h02 (l) : -(a 3*a 2)*a l ∈ W := cofactor_tangent x 0 2 l
  have h10 (l) : -(a 2*a 1)*a l ∈ W := cofactor_tangent x 1 0 l
  have h11 (l) : (a 0*a 1-a 3*a 2)*a l ∈ W := cofactor_tangent x 1 1 l
  have h12 (l) : a 2*a 2*a l ∈ W := cofactor_tangent x 1 2 l
  have h20 (l) : (a 0*a 2-a 3*a 3)*a l ∈ W := cofactor_tangent x 2 0 l
  have h21 (l) : (a 3*a 1-a 0*a 0)*a l ∈ W := cofactor_tangent x 2 1 l
  have h22 (l) : (a 0*a 3-a 1*a 2)*a l ∈ W := cofactor_tangent x 2 2 l
  have m000 : a 0*a 0*a 0 ∈ W := by
    convert (W.sub_mem (h00 0) (h21 0)) using 1; ring
  have m001 : a 0*a 0*a 1 ∈ W := by
    convert (W.add_mem (W.add_mem (h00 1) (h01 3)) (h11 0)) using 1; ring
  have m002 : a 0*a 0*a 2 ∈ W := by
    convert (W.sub_mem (h00 2) (h21 2)) using 1; ring
  have m003 : a 0*a 0*a 3 ∈ W := by
    convert (W.sub_mem (h00 3) (h21 3)) using 1; ring
  have m011 : a 0*a 1*a 1 ∈ W := by
    convert (W.add_mem (h00 2) (h11 1)) using 1; ring
  have m012 : a 0*a 1*a 2 ∈ W := by
    convert (W.neg_mem (h10 0)) using 1; ring
  have m013 : a 0*a 1*a 3 ∈ W := by
    convert (h00 0) using 1; ring
  have m022 : a 0*a 2*a 2 ∈ W := by
    convert (h12 0) using 1; ring
  have m023 : a 0*a 2*a 3 ∈ W := by
    convert (W.add_mem (h00 1) (h01 3)) using 1; ring
  have m033 : a 0*a 3*a 3 ∈ W := by
    convert (W.add_mem (h00 2) (h22 3)) using 1; ring
  have m111 : a 1*a 1*a 1 ∈ W := by
    convert (W.sub_mem (W.neg_mem (h01 1)) (h10 0)) using 1; ring
  have m112 : a 1*a 1*a 2 ∈ W := by
    convert (W.neg_mem (h10 1)) using 1; ring
  have m113 : a 1*a 1*a 3 ∈ W := by
    convert (h00 1) using 1; ring
  have m122 : a 1*a 2*a 2 ∈ W := by
    convert (W.neg_mem (h10 2)) using 1; ring
  have m123 : a 1*a 2*a 3 ∈ W := by
    convert (h00 2) using 1; ring
  have m133 : a 1*a 3*a 3 ∈ W := by
    convert (h00 3) using 1; ring
  have m222 : a 2*a 2*a 2 ∈ W := by
    exact h12 2
  have m223 : a 2*a 2*a 3 ∈ W := by
    convert (W.neg_mem (h02 2)) using 1; ring
  have m233 : a 2*a 3*a 3 ∈ W := by
    convert (W.neg_mem (h02 3)) using 1; ring
  have m333 : a 3*a 3*a 3 ∈ W := by
    convert (W.sub_mem (W.add_mem (h00 1) (h01 3)) (h20 3)) using 1; ring
  change a i*a j*a k ∈ W
  exact ordered_products a W m000 m001 m002 m003 m011 m012 m013 m022 m023 m033
    m111 m112 m113 m122 m123 m133 m222 m223 m233 m333 i j k

def monomial3 (i : Fin 4 × Fin 4 × Fin 4) (x : Four) := x i.1*x i.2.1*x i.2.2

def cubics4 := span ℂ (Set.range monomial3)

theorem sample_cubic_tangent (x : ι → Four) (f : Four → ℂ) (hf : f ∈ cubics4) :
    (fun i => f (x i)) ∈ (fderiv ℂ (cubicSample x) 0).toLinearMap.range := by
  induction hf using Submodule.span_induction with
  | mem v h =>
    obtain ⟨⟨i,j,k⟩,rfl⟩ := h
    exact cubic_tangent x i j k
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul c a _ ha => exact smul_mem _ c ha

theorem triple_mem_cubics4 (a b c : Four →ₗ[ℂ] ℂ) :
    (fun x => a x * b x * c x) ∈ cubics4 := by
  have e (l : Four →ₗ[ℂ] ℂ) (x : Four) : l x = ∑ i, l (Pi.single i 1) * x i := by
    conv => lhs; rw [← Finset.univ_sum_single x,map_sum]
    apply sum_congr rfl
    intro i _
    rw [show Pi.single i (x i) = x i • (Pi.single i 1 : Four) by
      ext j; by_cases h : j = i <;> simp [h],map_smul,smul_eq_mul,mul_comm]
  let u := fun i j k => (a (Pi.single i 1) * b (Pi.single j 1) * c (Pi.single k 1)) •
    monomial3 (i,j,k)
  have he : (fun x => a x*b x*c x) = ∑ k, ∑ j, ∑ i, u i j k := by
    funext x
    rw [e a x,e b x,e c x]
    simp only [Finset.sum_mul, Finset.sum_apply,Finset.mul_sum,u,Pi.smul_apply,monomial3,
      smul_eq_mul]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    apply sum_congr rfl; intro k _
    ring
  rw [he]
  exact Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun j _ =>
    Submodule.sum_mem _ fun i _ => smul_mem _ _ (subset_span ⟨(i,j,k),rfl⟩)

theorem pencil_cubics4 (L : Four →ₗ[ℂ] Mat₃ ℂ) :
    (fun x => (L x).det) ∈ cubics4 ∧ (fun x => perm₃ (L x)) ∈ cubics4 := by
  let a (i j : Fin 3) : Four →ₗ[ℂ] ℂ := {
    toFun := fun x => L x i j
    map_add' := by intros; simp
    map_smul' := by intros; simp }
  let u := fun (i j k : Fin 3) (x : Four) => L x 0 i * L x 1 j * L x 2 k
  have h (i j k) : u i j k ∈ cubics4 := triple_mem_cubics4 (a 0 i) (a 1 j) (a 2 k)
  have he : (fun x => (L x).det) = u 0 1 2 + u 1 2 0 + u 2 0 1 -
      u 2 1 0 - u 1 0 2 - u 0 2 1 := by
    funext x; simp only [Pi.add_apply,Pi.sub_apply,u,Matrix.det_fin_three]; ring
  have hp : (fun x => perm₃ (L x)) = u 0 1 2 + u 1 2 0 + u 2 0 1 +
      u 2 1 0 + u 1 0 2 + u 0 2 1 := by
    funext x; simp only [Pi.add_apply,u,perm₃]; ring
  rw [he,hp]
  constructor <;> repeat' first | exact h _ _ _ | apply add_mem | apply sub_mem

def variedPencil (p : Parameters) : Four →ₗ[ℂ] Mat₃ ℂ where
  toFun := vary p
  map_add' x y := by
    ext i j
    have h : initial (x+y) = initial x + initial y := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [initial]
    simp only [vary,h,Matrix.add_apply,Matrix.of_apply,Pi.add_apply,mul_add,sum_add_distrib]
    abel
  map_smul' c x := by
    ext i j
    have h : initial (c • x) = c • initial x := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [initial]
    simp only [vary,h,Matrix.add_apply,Matrix.of_apply,Pi.smul_apply,Matrix.smul_apply,
      smul_eq_mul,mul_add,Finset.mul_sum,RingHom.id_apply]
    congr 1
    apply sum_congr rfl; intro i _; ring

/-- Every line through the explicit initial cubic in the space of
quaternary cubics has a neighborhood of zero represented by pencils. -/
theorem quaternary_cubic_local (g : Four → ℂ) (hg : g ∈ cubics4) :
    ∀ᶠ t : ℂ in 𝓝 0, (fun x => (vary 0 x).det + t*g x) ∈ detImage ℂ Four (Fin 3) := by
  let _ : Module.Finite ℂ cubics4 := Module.Finite.span_of_finite _ (Set.finite_range _)
  obtain ⟨s,hs⟩ := finite_separation cubics4
  let x := fun i : s => i.val
  have h (p : Parameters) : (fun y => (vary p y).det) ∈ cubics4 :=
    (pencil_cubics4 (variedPencil p)).1
  have him := tangent_line_image (cubicSample x) (cubicSample_smooth x)
    (fun p => sample_cubic_tangent x _ (h p)) (sample_cubic_tangent x _ hg)
  filter_upwards [him] with t ht
  obtain ⟨p,hp⟩ := ht
  have he : (⟨_,h p⟩ : cubics4) = ⟨_,add_mem (h 0) (smul_mem cubics4 t hg)⟩ := hs hp
  exact ⟨variedPencil p, fun y => congrFun (congrArg Subtype.val he) y⟩

/-- Equations may have any degree. It suffices for their restrictions
to complex affine lines to be entire. -/
theorem four_variable_padding_wall (k : ℕ) (l : Four →ₗ[ℂ] ℂ)
    (H : (Four → ℂ) → ℂ)
    (ha : ∀ a b : Four → ℂ, Differentiable ℂ (fun t : ℂ => H (a + t • b)))
    (hz : ∀ f ∈ detImage ℂ Four (Fin k ⊕ Fin 3), H f = 0)
    (f : Four → ℂ) (hf : f ∈ cubics4) : H (fun x => l x^k * f x) = 0 := by
  let c := fun x => (vary 0 x).det
  let g := f - c
  have hg : g ∈ cubics4 := sub_mem hf (pencil_cubics4 (variedPencil 0)).1
  let a := fun x => l x^k * c x
  let b := fun x => l x^k * g x
  let h := fun t : ℂ => H (a + t • b)
  have he : h =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [quaternary_cubic_local g hg] with t ht
    have e : a + t • b = fun x => l x^k * ((vary 0 x).det + t*g x) := by
      funext x; simp [a,b,c]; ring
    exact (congrArg H e).trans (hz _ (reducible_padding_blockDiag_mem_detImage k l ht))
  have han : AnalyticOnNhd ℂ h Set.univ := fun z _ => (ha a b).analyticAt z
  have h₁ : h 1 = 0 := han.eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const isPreconnected_univ (Set.mem_univ _) he (Set.mem_univ 1)
  have e : a + (1:ℂ) • b = fun x => l x^k * f x := by
    funext x; simp [a,b,g]; ring
  exact (congrArg H e.symm).trans h₁

theorem perm3_restriction_padding_wall (k : ℕ) (l : Four →ₗ[ℂ] ℂ)
    (H : (Four → ℂ) → ℂ)
    (ha : ∀ a b : Four → ℂ, Differentiable ℂ (fun t : ℂ => H (a + t • b)))
    (hz : ∀ f ∈ detImage ℂ Four (Fin k ⊕ Fin 3), H f = 0)
    (L : Four →ₗ[ℂ] Mat₃ ℂ) : H (fun x => l x^k * perm₃ (L x)) = 0 :=
  four_variable_padding_wall k l H ha hz _ (pencil_cubics4 L).2

theorem evaluation_equation_entire {X : Type} (Q : MvPolynomial X ℂ) (a b : X → ℂ) :
    Differentiable ℂ (fun t : ℂ => MvPolynomial.eval (a + t • b) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p x hp =>
    simp only [map_mul,MvPolynomial.eval_X]
    apply hp.mul
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    fun_prop

/-- Restrict equations to at most four variables using a split projection.
The cubic hypothesis is stated after pulling back along the projection. -/
theorem small_pencil_padding_equation {X : Type} [AddCommGroup X] [Module ℂ X]
    (π : Four →ₗ[ℂ] X) (hs : Function.Surjective π) (k : ℕ) (l : X →ₗ[ℂ] ℂ)
    (Q : MvPolynomial X ℂ)
    (hz : ∀ f ∈ detImage ℂ X (Fin k ⊕ Fin 3), MvPolynomial.eval f Q = 0)
    (f : X → ℂ) (hf : f ∘ π ∈ cubics4) :
    MvPolynomial.eval (fun x => l x^k * f x) Q = 0 := by
  obtain ⟨E,hE⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  let H := fun g : Four → ℂ => MvPolynomial.eval (g ∘ E) Q
  have ha (a b : Four → ℂ) : Differentiable ℂ (fun t : ℂ => H (a + t • b)) :=
    evaluation_equation_entire Q (a ∘ E) (b ∘ E)
  have hh (g) (h : g ∈ detImage ℂ Four (Fin k ⊕ Fin 3)) : H g = 0 := by
    obtain ⟨L,hL⟩ := h
    exact hz _ ⟨L.comp E,fun x => hL (E x)⟩
  have e (x : X) : π (E x) = x := DFunLike.congr_fun hE x
  simpa [H,Function.comp_def,e] using
    four_variable_padding_wall k (l.comp π) H ha hh (f ∘ π) hf

theorem perm3_padding_equation_le_four {m : ℕ} (hm : m ≤ 4)
    (k : ℕ) (l : (Fin m → ℂ) →ₗ[ℂ] ℂ) (L : (Fin m → ℂ) →ₗ[ℂ] Mat₃ ℂ)
    (Q : MvPolynomial (Fin m → ℂ) ℂ)
    (hz : ∀ f ∈ detImage ℂ (Fin m → ℂ) (Fin k ⊕ Fin 3), MvPolynomial.eval f Q = 0) :
    MvPolynomial.eval (fun x => l x^k * perm₃ (L x)) Q = 0 := by
  let e := Fin.castLEEmb hm
  let π := LinearMap.funLeft ℂ ℂ e
  exact small_pencil_padding_equation π
    (LinearMap.funLeft_surjective_of_injective ℂ ℂ e e.injective) k l Q hz
    (fun x => perm₃ (L x)) (pencil_cubics4 (L.comp π)).2

end
end RhoFloor.Track58
