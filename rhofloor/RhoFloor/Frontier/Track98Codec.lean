module

public import RhoFloor.Frontier.Track98Coverage

@[expose] public section
noncomputable section
namespace RhoFloor.Track98
open Track67 Module Finset

/-- Surjective constraints can be completed to coordinates without losing a bit.
The construction here uses a splitting. A fixed elimination order implements it. -/
theorem completion {w r : ℕ} (E : Cube w →ₗ[B] Cube r) (onto : Function.Surjective E) :
    r ≤ w ∧ ∃ (free : Cube w → Cube (w-r)) (read : Cube r → Cube (w-r) → Cube w),
      (∀ x, read (E x) (free x) = x) ∧ ∀ y z, E (read y z) = y := by
  have full := LinearMap.range_eq_top.mpr onto
  have h := E.finrank_range_add_finrank_ker
  rw [full,finrank_top] at h
  have width (i : ℕ) : finrank B (Cube i) = i := by simp [Cube,Word]
  rw [width,width] at h
  let φ := LinearEquiv.ofFinrankEq (R := B) E.ker (Cube (w-r)) (by rw [width]; omega)
  obtain ⟨g,hg⟩ := E.exists_rightInverse_of_surjective full
  have iden (x : Cube r) : E (g x) = x := DFunLike.congr_fun hg x
  let res (x : Cube w) : E.ker := ⟨x-g (E x),by rw [LinearMap.mem_ker,map_sub,iden,sub_self]⟩
  refine ⟨by omega,fun x => φ (res x),fun y z => (φ.symm z).val + g y,?_,?_⟩
  · intro x
    simp [res]
  intro y z
  rw [map_add,iden,LinearMap.mem_ker.mp (φ.symm z).property,zero_add]

theorem distinct_pivots {I J : Type} [Fintype I] (row : I → Word J) (pivot : I → J)
    (own : ∀ i, row i (pivot i) = 1)
    (fresh : ∀ i j, j ≠ i → row j (pivot i) = 0) : LinearIndependent B row := by
  apply Fintype.linearIndependent_iff.mpr
  intro c e i
  have h := congrFun e (pivot i)
  rw [Finset.sum_apply,Finset.sum_eq_single_of_mem i (mem_univ _)] at h
  · simpa [own] using h
  intro j _ ne
  simp [fresh i j ne]

/-- The u-values are decoded before querying G at those controls. -/
theorem gf_recovery {m t : ℕ} (F : Cube t → Cube m) (G : Cube m → Cube t)
    (a : Cube m) (r e : Cube t) :
    let u := a + F r + F (r+e)
    let v := r+e+G u
    a + F r + u = F (r+e) ∧ r+e+v = G u := by
  intro u v
  unfold v u
  rw [← add_assoc,← add_assoc (r+e) (r+e),double,double,zero_add,zero_add]
  exact ⟨rfl,rfl⟩

theorem pivot_restore {n : ℕ} (x c : Cube n) (j : Fin n) (mask : c j = 1)
    (bit : B) (predict : ∑ i, c i * x i = bit) :
    x j = bit - ∑ i ∈ univ.erase j, c i * x i := by
  rw [← predict,← sum_erase_add _ _ (mem_univ j),mask,one_mul,add_sub_cancel_left]

theorem orient (f : ℕ → B) (x y : ℕ) (hx : f x = 0) (hy : f y = 1) :
    let u := min x y
    let v := max x y
    u < v ∧ (if f u = 0 then (u,v) else (v,u)) = (x,y) := by
  rcases lt_trichotomy x y with l|rfl|g
  · simp [min_eq_left l.le,max_eq_right l.le,hx,l]
  · exact (zero_ne_one (hx.symm.trans hy)).elim
  simp [min_eq_right g.le,max_eq_left g.le,hy,g]

/-- Local programs can be extended to the ambient cube using an affine left inverse. -/
theorem extend_program {n d s : ℕ} (emb : Cube d → Cube n) (back : Cube n → Cube d)
    (left : Function.LeftInverse back emb) (affine : ∀ i, coords back i ∈ inputs n)
    (g : Word (Cube d)) (cheap : Cheap (inputs d) s g) :
    ∃ f, Cheap (inputs n) s f ∧ ∀ x, f (emb x) = g x := by
  obtain ⟨j,hj,Q,p,h⟩ := cheap
  have lift {i : ℕ} {U : Space (Cube d)} (q : Program (inputs d) i U) :
      ∃ V, Program (inputs n) i V ∧ ∀ u ∈ U, u ∘ back ∈ V := by
    induction q with
    | start =>
      refine ⟨_,.start,fun u hu => ?_⟩
      obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hu
      obtain ⟨c,rfl⟩ := Submodule.mem_one.mp ha
      obtain ⟨z,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun B).mp hb
      have eq : (algebraMap B (Word (Cube d)) c + ∑ i, z i • coords id i) ∘ back =
          algebraMap B (Word (Cube n)) c + ∑ i, z i • coords back i := by
        funext x
        simp [coords,Finset.sum_apply]
      rw [eq]
      exact Submodule.add_mem _ (aff_one _ (Submodule.mem_one.mpr ⟨c,rfl⟩))
        (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (affine i))
    | @gate i W a b _ ha hb ih =>
      obtain ⟨V,q,v⟩ := ih
      refine ⟨_,.gate q (v a ha) (v b hb),fun u hu => ?_⟩
      rcases cases_plus hu with hu|⟨x,hx,rfl⟩
      · exact Submodule.mem_sup_left (v _ hu)
      exact Submodule.add_mem _ (Submodule.mem_sup_left (v _ hx)) (new_mem _ _)
  obtain ⟨V,q,v⟩ := lift p
  exact ⟨g ∘ back,⟨j,hj,V,q,v _ h⟩,fun x => congrArg g (left x)⟩

end RhoFloor.Track98
