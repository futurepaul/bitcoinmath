module

public import RhoFloor.Frontier.Track61RealPermBorderDC
public import RhoFloor.Frontier.Track61DualKernel

@[expose] public section

namespace RhoFloor.Track64
noncomputable section
open Module Submodule Finset Equiv RhoFloor.Track58 RhoFloor.Track61

variable {K : Type} [Field K] {n : ℕ}

abbrev Grid (K : Type) (n : ℕ) := Fin n × Fin n → K

def permGrid (x : Grid K n) := ∑ σ : Perm (Fin n), ∏ i, x (i,σ i)

def gridMap (K : Type) [Field K] (n : ℕ) :
    Grid K n ≃ₗ[K] Matrix (Fin n) (Fin n) K where
  toFun x := Matrix.of fun i j => x (j,i)
  invFun M p := M p.2 p.1
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def gridScale (e : Fin (n+1) ≃ Rows n) : Table K n ≃ₗ[K] Grid K (n+1) where
  toFun x p := x (e p.1) (e p.2)
  invFun x i j := x (e.symm i,e.symm j)
  left_inv x := by funext i j; simp
  right_inv x := by funext p; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem scale_perm (e : Fin (n+1) ≃ Rows n) (x : Table K n) :
    permGrid (gridScale e x) = perm x := by
  apply Fintype.sum_equiv e.permCongr
  intro σ
  apply Fintype.prod_equiv e
  intro i
  simp [gridScale,permCongr_apply]

def sliceAt (K : Type) [Field K] (i : Fin n) : Grid K n →ₗ[K] (Fin n → K) :=
  LinearMap.pi fun j => LinearMap.proj (i,j)

open Classical in
def gridSpace (x : Grid K (n+1)) : Submodule K (Grid K (n+1)) :=
  if h : ∃ i, sliceAt K i x = 0 then (sliceAt K h.choose).ker
  else
    let E := gridScale (K := K) (n := n) finSuccEquivLast
    (rowScaling (E.symm x)).range.map E.toLinearMap

private theorem grid_result (hn : 1 ≤ n) (x : Grid K (n+1)) (hx : permGrid x = 0) :
    x ∈ gridSpace x ∧ (∀ y ∈ gridSpace x, permGrid y = 0) ∧
      2*(n+1)-2 ≤ finrank K (gridSpace x) := by
  classical
  unfold gridSpace
  by_cases h : ∃ i, sliceAt K i x = 0
  · rw [dite_eq_left h]
    let i := h.choose
    refine ⟨h.choose_spec,?_,?_⟩
    · intro y hy
      exact sum_eq_zero fun σ _ => prod_eq_zero (mem_univ i) (congrFun
        (show sliceAt K i y = 0 from hy) (σ i))
    · have hh := (sliceAt K i).finrank_range_add_finrank_ker
      have ht := (sliceAt K i).range.finrank_le
      simp only [Grid,Module.finrank_pi,Fintype.card_prod,Fintype.card_fin] at hh ht
      change _ ≤ finrank K (sliceAt K i).ker
      rw [show 2*(n+1)-2 = 2*n by omega]
      nlinarith [Nat.mul_le_mul_left n hn]
  rw [dite_eq_right h]
  let e : Fin (n+1) ≃ Rows n := finSuccEquivLast
  let E := gridScale (K := K) e
  let A := E.symm x
  have he : E A = x := E.apply_symm_apply _
  have hz : perm A = 0 := (scale_perm e A).symm.trans (by rw [← hx]; exact congrArg _ he)
  have hr (j : Fin n) : A (some j) ≠ 0 := by
    intro hh
    refine h ⟨e.symm (some j),?_⟩
    funext l
    change x (e.symm (some j),l) = 0
    simpa [A,E,gridScale] using congrFun hh (e l)
  obtain ⟨U,hU,_,_,hd⟩ := perm_rowScaling_subspace hn A hz hr
  obtain ⟨ha,hv⟩ := perm_rowScaling A hz
  refine ⟨⟨_,ha,he⟩,?_,?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact (scale_perm e y).trans (hv y hy)
  exact hd.ge.trans ((finrank_mono hU).trans ((rowScaling A).range.equivMapOfInjective E.toLinearMap E.injective).finrank_eq.le)

def permUnivSubspace (K : Type) [Field K] :
    (n : ℕ) → Matrix (Fin n) (Fin n) K → Submodule K (Matrix (Fin n) (Fin n) K)
  | 0, _ => ⊥
  | n+1, M => (gridSpace ((gridMap K (n+1)).symm M)).map (gridMap K (n+1)).toLinearMap

theorem perm_univSubspace_dim_ge_2n_sub_2 (K : Type) [Field K] (n : ℕ)
    (M : Matrix (Fin n) (Fin n) K) (hn : 2 ≤ n) (hz : M.permanent = 0) :
    M ∈ permUnivSubspace K n M ∧
    (∀ B ∈ permUnivSubspace K n M, B.permanent = 0) ∧
    2*n-2 ≤ finrank K (permUnivSubspace K n M) := by
  cases n with
  | zero => omega
  | succ n =>
    let E := gridMap K (n+1)
    obtain ⟨ha,hv,hd⟩ := grid_result (by omega) (E.symm M) hz
    refine ⟨⟨_,ha,E.apply_symm_apply M⟩,?_,?_⟩
    · rintro _ ⟨y,hy,rfl⟩; exact hv y hy
    exact hd.trans ((gridSpace (E.symm M)).equivMapOfInjective E.toLinearMap E.injective).finrank_eq.le

theorem min_alphaLin_real_perm_eq_2n_sub_2 (n : ℕ) (hn : 2 ≤ n) :
    IsLeast {m | ∃ p, SmoothZero (permForm n) p ∧ alphaLin ℝ (permForm n) p = m}
      (2*n-2) := by
  cases n with
  | zero => omega
  | succ n =>
    refine ⟨⟨_,(permAn_smooth_zero_and_hess n (by omega)).2.1,
      alphaLin_real_permAn_eq _ hn⟩,?_⟩
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨ha,hv,hd⟩ := grid_result (by omega) p hp.1
    refine hd.trans (le_csSup ?_ ⟨_,ha,hv,rfl⟩)
    refine ⟨Fintype.card (Fin (n+1) × Fin (n+1)),?_⟩
    rintro _ ⟨U,_,_,rfl⟩
    simpa using U.finrank_le

def hessLine (p x : Entries (Fin n)) :=
  deriv (fun t : ℝ => deriv (fun s : ℝ => permForm n (p + t • x + s • x)) 0) 0

/-- Applies to every definite subspace of either sign, even to any anisotropic one. -/
theorem perm_real_hess_inertia_le_pred_sq (n : ℕ) (hn : 2 ≤ n)
    (p : Entries (Fin n)) (hp : SmoothZero (permForm n) p)
    (U : Submodule ℝ (Entries (Fin n))) (ht : ∀ x ∈ U, fderiv ℝ (permForm n) p x = 0)
    (hd : ∀ x ∈ U, x ≠ 0 → hessLine p x ≠ 0) :
    finrank ℝ U ≤ (n-1)^2 := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨ha,hv,hr⟩ := grid_result (by omega) p hp.1
    have hf : Differentiable ℝ (permForm (n+1)) := by
      unfold permForm literal Matrix.permanent
      simp only [Matrix.of_apply]
      fun_prop
    let T := (fderiv ℝ (permForm (n+1)) p).toLinearMap.ker
    have hT : T < ⊤ := by
      obtain ⟨_,v,b,hb,hv'⟩ := hp
      exact lt_top_iff_ne_top.mpr fun he => hb ((hv'.unique (line_deriv hf p v)).trans
        (show v ∈ T by rw [he]; trivial))
    have hs : U ⊔ gridSpace p ≤ T := by
      refine sup_le (fun x hx => ht x hx) ?_
      intro x hx
      have he : (fun t : ℝ => permForm (n+1) (p + t • x)) = fun _ => 0 :=
        funext fun t => hv _ (add_mem ha (smul_mem _ t hx))
      have hl := line_deriv hf p x
      rw [he] at hl
      exact hl.unique (hasDerivAt_const _ _)
    have hi : U ⊓ gridSpace p = ⊥ := by
      apply eq_bot_iff.mpr
      intro x hx
      by_contra h
      apply hd x hx.1 h
      have he (t : ℝ) : (fun s : ℝ => permForm (n+1) (p + t • x + s • x)) = fun _ => 0 :=
        funext fun s => hv _ (add_mem (add_mem ha (smul_mem _ t hx.2)) (smul_mem _ s hx.2))
      simp [hessLine,he]
    have hh := finrank_sup_add_finrank_inf_eq U (gridSpace p)
    rw [hi,finrank_bot] at hh
    have ht' := finrank_lt_finrank_of_lt (lt_of_le_of_lt hs hT)
    simp only [finrank_top,Entries,Module.finrank_pi,Fintype.card_prod,Fintype.card_fin] at ht'
    rw [Nat.add_sub_cancel]
    rw [show 2*(n+1)-2 = 2*n by omega] at hr
    nlinarith

end
end RhoFloor.Track64
