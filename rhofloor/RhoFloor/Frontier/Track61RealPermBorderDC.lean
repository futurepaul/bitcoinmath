module

public import RhoFloor.Frontier.Track61PermSquares

@[expose] public section

namespace RhoFloor.Track61
noncomputable section
open Module Submodule Finset Equiv RhoFloor.Track58

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Simultaneous relabelling of both indices. -/
def relabel (e : I ≃ J) : Entries J ≃ₗ[ℝ] Entries I :=
  LinearEquiv.funCongrLeft ℝ ℝ (e.prodCongr e)

theorem relabel_perm (e : I ≃ J) (x : Entries J) :
    literal (relabel e x) = literal x := by
  apply Fintype.sum_equiv e.permCongr
  intro σ
  apply Fintype.prod_equiv e
  intro i
  change x (e i,e (σ i)) = x (e i,e.permCongr σ (e i))
  simp [permCongr_apply]

theorem relabel_corner (e : I ≃ J) (a : I) : relabel e (corner (e a)) = corner a := by
  funext ⟨i,j⟩
  change corner (e a) (e i,e j) = _
  simp [corner,Fintype.card_congr e]

theorem relabel_alpha (e : I ≃ J) (p : Entries J) :
    alphaLin ℝ literal p ≤ alphaLin ℝ literal (relabel e p) := by
  apply csSup_le'
  rintro _ ⟨W,hw,hz,rfl⟩
  apply le_csSup
  · refine ⟨Fintype.card (I × I),?_⟩
    rintro _ ⟨U,_,_,rfl⟩
    simpa using U.finrank_le
  refine ⟨W.map (relabel e).toLinearMap,⟨_,hw,rfl⟩,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (relabel_perm e x).trans (hz x hx)
  exact (W.equivMapOfInjective _ (relabel e).injective).finrank_eq.symm

theorem isotropic (a : I) (hn : 2 ≤ Fintype.card I)
    (W : Submodule ℝ (Entries I)) (hw : corner a ∈ W) (hz : ∀ x ∈ W, literal x = 0) :
    W ≤ (differential a).ker ∧ ∀ x ∈ W, second a x x = 0 := by
  constructor
  · intro x hx
    have he : (fun t : ℝ => literal (corner a + t • x)) = fun _ => 0 :=
      funext fun t => hz _ (W.add_mem hw (W.smul_mem t hx))
    have h := literal_deriv a hn x
    rw [he] at h
    exact h.unique (hasDerivAt_const _ _)
  intro x hx
  have he (t : ℝ) : (fun s : ℝ => literal (corner a + t • x + s • x)) = fun _ => 0 :=
    funext fun s => hz _ (W.add_mem (W.add_mem hw (W.smul_mem t hx)) (W.smul_mem s hx))
  have h := literal_second a x x
  simp_rw [he,deriv_const] at h
  exact h.unique (hasDerivAt_const _ _)

variable {m : ℕ}

theorem row_witness (hm : 1 ≤ m) :
    ∃ W : Submodule ℝ (Entries (Rows m)), corner none ∈ W ∧
      (∀ x ∈ W, literal x = 0) ∧ finrank ℝ W = 2*m := by
  let L : Table ℝ m →ₗ[ℝ] Entries (Rows m) := {
    toFun := fun x p => x p.1 p.2
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  let A : Table ℝ m := fun i j => corner none (i,j)
  have hi : Function.Injective L := fun _ _ h => funext fun i => funext fun j => congrFun h (i,j)
  have hr (i : Fin m) : A (some i) ≠ 0 := by
    intro h
    simpa [A,corner] using congrFun h none
  obtain ⟨U,_,ha,hz,hd⟩ := perm_rowScaling_subspace hm A (literal_zero none) hr
  refine ⟨U.map L,⟨_,ha,rfl⟩,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact hz x hx
  rw [← (U.equivMapOfInjective L hi).finrank_eq,hd]
  omega

theorem tangent_count (hm : 1 ≤ m) (W : Submodule ℝ (Entries (Rows m)))
    (hw : corner none ∈ W) (hz : ∀ x ∈ W, literal x = 0) :
    finrank ℝ W + finrank ℝ (negSpace m) ≤ 2*m + m^2 := by
  obtain ⟨_,ht,hn⟩ := negative_properties hm
  obtain ⟨hw',he⟩ := isotropic none (by simp; omega) W hw hz
  have hi : W ⊓ negSpace m = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    by_contra h
    exact (hn x hx.2 h).ne (he _ hx.1)
  have hh := finrank_sup_add_finrank_inf_eq W (negSpace m)
  rw [hi,finrank_bot,add_zero] at hh
  let L := differential (none : Rows m)
  have hL : L ≠ 0 := by
    intro h
    have hp := differential_corner (none : Rows m)
    change L _ = _ at hp
    rw [h,LinearMap.zero_apply] at hp
    exact (by positivity : 0 < ((Fintype.card (Rows m) - 1).factorial : ℝ)).ne hp
  have hc := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (LinearMap.surjective_iff_ne_zero.mpr hL),
    finrank_top,Module.finrank_self,Module.finrank_pi,Fintype.card_prod,
    Fintype.card_option,Fintype.card_fin] at hc
  rw [← hh]
  apply (finrank_mono (sup_le hw' ht)).trans
  change finrank ℝ L.ker ≤ _
  nlinarith

theorem option_exact (hm : 1 ≤ m) :
    alphaLin ℝ literal (corner (none : Rows m)) = 2*m ∧ finrank ℝ (negSpace m) = m^2 := by
  obtain ⟨U,ha,hz,hd⟩ := row_witness hm
  have hneg := (negative_properties hm).1
  have he := tangent_count hm U ha hz
  constructor
  · apply le_antisymm
    · apply csSup_le'
      rintro _ ⟨W,hw,hv,rfl⟩
      exact Nat.le_of_add_le_add_right ((Nat.add_le_add_left hneg _).trans (tangent_count hm W hw hv))
    · apply le_csSup
      · refine ⟨Fintype.card (Rows m × Rows m), ?_⟩
        rintro _ ⟨W,_,_,rfl⟩
        simpa using W.finrank_le
      exact ⟨U,ha,hz,hd⟩
  omega

def permAnMatrix (n : ℕ) : Sq ℝ n :=
  Matrix.of fun i j => if j.val + 1 = n ∧ i.val + 1 = n then 1 - (n : ℝ) else 1

def permPoint (n : ℕ) : Entries (Fin n) := fun p => permAnMatrix n p.2 p.1

abbrev permForm (n : ℕ) : Entries (Fin n) → ℝ := literal

theorem permForm_matrix {n : ℕ} (A : Sq ℝ n) :
    permForm n (fun p => A p.1 p.2) = A.permanent :=
  Matrix.permanent_transpose A

theorem point_last (m : ℕ) : permPoint (m+1) = corner (Fin.last m) := by
  funext ⟨i,j⟩
  simp [permPoint,permAnMatrix,corner,Fin.ext_iff]

theorem permAn_smooth_zero_and_hess (m : ℕ) (hm : 1 ≤ m) :
    (permAnMatrix (m+1)).permanent = 0 ∧ SmoothZero (permForm (m+1)) (permPoint (m+1)) ∧
    (∀ v, HasDerivAt (fun t : ℝ => permForm (m+1) (permPoint (m+1) + t • v))
      (differential (Fin.last m) v) 0) ∧
    ∀ u v, HasDerivAt (fun t : ℝ => deriv (fun s : ℝ =>
      permForm (m+1) (permPoint (m+1) + t • v + s • u)) 0)
      (second (Fin.last m) u v) 0 := by
  change literal (permPoint (m+1)) = 0 ∧ _
  rw [point_last]
  have hn : 2 ≤ Fintype.card (Fin (m+1)) := by simp; omega
  exact ⟨literal_zero _,literal_smooth _ hn,literal_deriv _ hn,literal_second _⟩

theorem permAn_zero (n : ℕ) (hn : 2 ≤ n) : (permAnMatrix n).permanent = 0 := by
  cases n with
  | zero => omega
  | succ m => exact (permAn_smooth_zero_and_hess m (by omega)).1

def permAnNegSubspace : (n : ℕ) → Submodule ℝ (Entries (Fin n))
  | 0 => ⊥
  | m+1 => (negSpace m).map (relabel finSuccEquivLast).toLinearMap

theorem permAnNegSubspace_finrank_eq (n : ℕ) (hn : 2 ≤ n) :
    finrank ℝ (permAnNegSubspace n) = (n-1)^2 := by
  cases n with
  | zero => omega
  | succ m =>
    rw [permAnNegSubspace,← ((negSpace m).equivMapOfInjective _
      (relabel finSuccEquivLast).injective).finrank_eq]
    exact (option_exact (by omega : 1 ≤ m)).2

theorem permAn_hess_fourTerm_sos_negDef (m : ℕ) (hm : 1 ≤ m)
    (x : Entries (Fin (m+1))) (hx : x ∈ permAnNegSubspace (m+1)) :
    differential (Fin.last m) x = 0 ∧
    (∃ z : Centered m, x = relabel finSuccEquivLast (assemble m z) ∧
      -second (Fin.last m) x x = fourSquares z.val) ∧
    (x ≠ 0 → second (Fin.last m) x x < 0) := by
  rw [permAnNegSubspace] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  let e : Fin (m+1) ≃ Rows m := finSuccEquivLast
  have h : relabel e (corner none) = corner (Fin.last m) := by
    simpa [e] using relabel_corner e (Fin.last m)
  have eq (t : ℝ) : literal (corner (Fin.last m) + t • relabel e y) =
      literal (corner none + t • y) := by rw [← h,← map_smul,← map_add,relabel_perm]
  have eq' (t s : ℝ) : literal (corner (Fin.last m) + t • relabel e y + s • relabel e y) =
      literal (corner none + t • y + s • y) := by
    rw [← h,← map_smul,← map_add,← map_smul,← map_add,relabel_perm]
  have hd := literal_deriv (Fin.last m) (by simp; omega) (relabel e y)
  have hs := literal_second (Fin.last m) (relabel e y) (relabel e y)
  simp_rw [eq] at hd
  simp_rw [eq'] at hs
  have he := hs.unique (literal_second none y y)
  obtain ⟨_,ht,hp⟩ := negative_properties hm
  refine ⟨(hd.unique (literal_deriv none (by simp; omega) y)).trans (ht hy),?_,?_⟩
  · obtain ⟨z,rfl⟩ := hy
    exact ⟨z,rfl,(congrArg Neg.neg he).trans (centered_spec z).2⟩
  · intro hn
    exact he.trans_lt (hp y hy fun h => hn (by rw [h,map_zero]))

theorem alphaLin_real_permAn_eq (n : ℕ) (hn : 2 ≤ n) :
    alphaLin ℝ (permForm n) (permPoint n) = 2*n-2 := by
  cases n with
  | zero => omega
  | succ m =>
    let e : Fin (m+1) ≃ Rows m := finSuccEquivLast
    have h₁ := relabel_alpha e (corner none)
    have h₂ := relabel_alpha e.symm (corner (Fin.last m))
    have h : relabel e (corner none) = corner (Fin.last m) := by
      simpa [e] using relabel_corner e (Fin.last m)
    have h' : relabel e.symm (corner (Fin.last m)) = corner none := by
      simpa [e] using relabel_corner e.symm none
    rw [h] at h₁
    rw [h'] at h₂
    rw [point_last,show 2*(m+1)-2 = 2*m by omega]
    exact (le_antisymm h₂ h₁).trans (option_exact (by omega)).1

theorem real_perm_border_dc_ge_pred_sq_add_one (n : ℕ) (hn : 2 ≤ n) :
    (((n-1)^2+1 : ℕ) : ℕ∞) ≤ borderDC ℝ (permForm n) := by
  have hs : SmoothZero (permForm n) (permPoint n) := by
    cases n with
    | zero => omega
    | succ m => exact (permAn_smooth_zero_and_hess m (by omega)).2.1
  have hc : Continuous (permForm n) := by
    unfold permForm literal Matrix.permanent
    simp only [Matrix.of_apply]
    fun_prop
  have hom (t : ℝ) (x : Entries (Fin n)) : permForm n (t • x) = t^n * permForm n x := by
    have ht := Matrix.permanent_smul (Matrix.of fun i j => x (j,i)) t
    rw [Fintype.card_fin] at ht
    exact ht
  have h := grassmannian_linearSubspace_border_dc_lb hc hom hs
  rw [Fintype.card_prod,Fintype.card_fin,alphaLin_real_permAn_eq n hn] at h
  convert h using 2
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  simp only [show 2+k-1 = k+1 by omega]
  rw [show 2*(2+k)-2 = 2+2*k by omega,← Nat.add_sub_cancel ((k+1)^2+1) (2+2*k)]
  congr 1
  ring

end
end RhoFloor.Track61
