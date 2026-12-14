module

public import RhoFloor.Frontier.Track58Fermat
public import RhoFloor.Frontier.Track58RowScaling

@[expose] public section

namespace RhoFloor.Track58
noncomputable section
open Module Submodule Finset

section PaddingSlice
open Matrix
variable {K ι : Type} [RCLike K] [Fintype ι] {s : ℕ}

def homValue (c : Coeff K ι s) (x : Option ι → K) := ∑ u, c u * ∏ i, x (u i)

def paddedImage (K ι : Type) [RCLike K] [Fintype ι] (s : ℕ) :=
  {c : Coeff K ι s | ∃ L : (Option ι → K) →ₗ[K] Sq K s, ∀ x, homValue c x = (L x).det}

theorem padded_slice (f : (ι → K) → K) (k : ℕ) (c : Coeff K ι s)
    (h : c ∈ closure (paddedImage K ι s))
    (he : ∀ x, homValue c x = x none ^ k * f (fun i => x (some i))) : BorderRep f s := by
  let E : (ι → K) →ₗ[K] (Option ι → K) := {
    toFun := fun x i => i.elim 0 x
    map_add' := by intros; funext i; cases i <;> simp
    map_smul' := by intros; funext i; cases i <;> simp }
  let u : Option ι → K := fun i => i.elim 1 (fun _ => 0)
  have hy (x : ι → K) : u + E x = fun i : Option ι => i.elim 1 x := by
    funext i; cases i <;> simp [E,u]
  have inc : paddedImage K ι s ⊆ detCoeffs K ι s := by
    rintro a ⟨L,hL⟩
    refine ⟨L u,L.comp E,fun x => ?_⟩
    rw [LinearMap.comp_apply,← map_add,hy,← hL]
    rfl
  refine ⟨c,closure_mono inc h,?_⟩
  intro x
  simpa [homValue,valAt] using he (fun i : Option ι => i.elim 1 x)

end PaddingSlice

section ExactReal
open Matrix

def dc (K : Type) [Field K] {ι : Type} (f : (ι → K) → K) : ℕ∞ :=
  ⨅ s : ℕ, ⨅ _ : ∃ (A : Sq K s) (L : (ι → K) →ₗ[K] Sq K s),
    ∀ x, (A+L x).det = f x, (s : ℕ∞)

abbrev SpaceTime (n : ℕ) := Option (Fin (n+1)) → ℝ

def affineSchur {n : ℕ} (x : SpaceTime n) : Matrix (Fin 2 ⊕ Fin n) (Fin 2 ⊕ Fin n) ℝ :=
  Matrix.fromBlocks !![x (some 0) - x none, 1; 0, x (some 0) + x none]
    (Matrix.of fun i j => if i = 0 then 0 else x (some j.succ))
    (Matrix.of fun i j => if j = 0 then x (some i.succ) else 0) 1

theorem affine_schur_det {n : ℕ} (x : SpaceTime n) : (affineSchur x).det = lorentz 1 x := by
  let _ : Invertible (1 : Sq ℝ n) := ⟨1,one_mul _,one_mul _⟩
  rw [affineSchur, Matrix.det_fromBlocks₂₂,Matrix.det_one,one_mul,invOf_one,Matrix.mul_one,
    Matrix.det_fin_two,lorentz,Fin.sum_univ_succ]
  simp [Matrix.mul_apply,sq]
  ring

theorem real_lorentz_dc_ub (n : ℕ) :
    dc ℝ (lorentz (n := n+1) 1) ≤ ((n+2 : ℕ) : ℕ∞) := by
  let e : Fin (n+2) ≃ Fin 2 ⊕ Fin n := (finCongr (by omega : n+2 = 2+n)).trans finSumFinEquiv.symm
  let T := fun x : SpaceTime n => (affineSchur x).submatrix e e
  let L : SpaceTime n →ₗ[ℝ] Sq ℝ (n+2) := {
    toFun := fun x => T x - T 0
    map_add' := by
      intro x y
      ext i j
      simp only [T,Matrix.submatrix_apply,Matrix.add_apply,Matrix.sub_apply]
      cases e i with
      | inl i =>
        cases e j with
        | inl j => fin_cases i <;> fin_cases j <;> simp [affineSchur] <;> ring
        | inr j => fin_cases i <;> simp [affineSchur]
      | inr i =>
        cases e j with
        | inl j => fin_cases j <;> simp [affineSchur]
        | inr j => simp [affineSchur]
    map_smul' := by
      intro c x
      ext i j
      simp only [T,Matrix.submatrix_apply,Matrix.smul_apply,Matrix.sub_apply,RingHom.id_apply]
      cases e i with
      | inl i =>
        cases e j with
        | inl j => fin_cases i <;> fin_cases j <;> simp [affineSchur] <;> ring
        | inr j => fin_cases i <;> simp [affineSchur]
      | inr i =>
        cases e j with
        | inl j => fin_cases j <;> simp [affineSchur]
        | inr j => simp [affineSchur] }
  have h (x : SpaceTime n) : (T 0 + L x).det = lorentz 1 x := by
    change (T 0 + (T x - T 0)).det = _
    rw [show T 0 + (T x - T 0) = T x by abel]
    unfold T
    rw [det_submatrix_equiv_self,affine_schur_det]
  exact iInf_le_of_le (n+2) (iInf_le_of_le ⟨T 0,L,h⟩ le_rfl)

end ExactReal

/-- After grouping proportional forms, the differentiated relation at
coordinate i has at least d other terms. The linear code here consists of
the values of the grouped forms on a common input vector. -/
theorem support_degree_lower_bound {ι : Type} [Fintype ι] [DecidableEq ι] (V : Space ι) (i : ι)
    (w : ι → ℂ) (hw : w i ≠ 0) (d : ℕ)
    (h : ∀ x ∈ V, weighted w (x^d) = 0)
    (sep : ∀ j, j ≠ i → ∃ u ∈ V, u i ≠ 0 ∧ u j = 0)
    (x : ι → ℂ) (hx : x ∈ V) (hi : x i ≠ 0) :
    d ≤ (univ.filter fun j => j ≠ i ∧ x j ≠ 0).card := by
  classical
  let S := univ.filter fun j => j ≠ i ∧ x j ≠ 0
  by_contra! hlt
  have ht : S.card < d := hlt
  have hs : ∀ j, ∃ u ∈ V, u i ≠ 0 ∧ (j ≠ i → u j = 0) := by
    intro j
    by_cases he : j = i
    · exact ⟨x,hx,hi,by simp [he]⟩
    obtain ⟨u,hu,hui,huj⟩ := sep j he
    exact ⟨u,hu,hui,fun _ => huj⟩
  choose u hu hui huj using hs
  have hm (T : Finset ι) : (∏ j ∈ T, u j) ∈ V^T.card := by
    induction T using Finset.induction_on with
    | empty => simp [Submodule.one_eq_span]
    | @insert j t hj ih =>
      rw [prod_insert hj,card_insert_of_notMem hj,pow_succ']
      exact Submodule.mul_mem_mul (hu j) ih
  have hp (m : ℕ) : x^m ∈ V^m := by
    induction m with
    | zero => simp [Submodule.one_eq_span]
    | succ m ih => rw [pow_succ,pow_succ]; exact Submodule.mul_mem_mul ih hx
  let m := d-S.card
  have hpos : m ≠ 0 := by omega
  have hd : S.card+m = d := by omega
  have ha := Submodule.mul_mem_mul (hm S) (hp m)
  rw [← pow_add,hd] at ha
  have he := weighted_products V w d h ha
  rw [LinearMap.mem_ker] at he
  simp only [weighted,LinearMap.coe_mk,AddHom.coe_mk,Pi.mul_apply,Finset.prod_apply,
    Pi.pow_apply] at he
  rw [Fintype.sum_eq_single i] at he
  · exact (mul_ne_zero hw (mul_ne_zero (prod_ne_zero_iff.mpr fun j _ => hui j)
      (pow_ne_zero m hi))) he
  intro j hj
  by_cases hz : x j = 0
  · simp [hz,zero_pow hpos]
  rw [prod_eq_zero (f := fun c => u c j) (show j ∈ S from mem_filter.mpr ⟨mem_univ _,hj,hz⟩) (huj j hj)]
  simp


section FreeRows
variable {R : Type} [CommRing R] [Nontrivial R] {n : ℕ}

def pivot (n : ℕ) (R : Type) [CommRing R] : Rows n → R :=
  fun i => i.elim 1 (fun _ => 0)

omit [Nontrivial R] in
/-- Over rings a unit pivot provides the free first-row parameters. -/
theorem free_hyperplane (L : (Rows n → R) →ₗ[R] R) (h : IsUnit (L (pivot n R))) :
    Nonempty (L.ker ≃ₗ[R] (Fin n → R)) := by
  let T : L.ker →ₗ[R] (Fin n → R) := {
    toFun := fun u i => u.val (some i)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  obtain ⟨c,hc⟩ := h
  refine ⟨LinearEquiv.ofBijective T ⟨LinearMap.ker_eq_bot.mp ?_,?_⟩⟩
  · apply eq_bot_iff.mpr
    intro x hx
    have he : x.val = x.val none • pivot n R := by
      funext i
      cases i with
      | none => simp [pivot]
      | some i => simpa [pivot] using (show x.val (some i) = 0 from congrFun
          (LinearMap.mem_ker.mp hx) i)
    have hz := LinearMap.mem_ker.mp x.property
    rw [he,map_smul,← hc,smul_eq_mul] at hz
    have h₀ : x.val none = 0 := c.isUnit.mul_left_eq_zero.mp hz
    apply Subtype.ext
    rw [he,h₀,zero_smul]; rfl
  · intro v
    let u := fun i : Rows n => i.elim 0 v
    have hu : u - (L u * ↑c⁻¹) • pivot n R ∈ L.ker := by
      rw [LinearMap.mem_ker,map_sub,map_smul,← hc,smul_eq_mul,mul_assoc,Units.inv_mul,
        mul_one,sub_self]
    exact ⟨⟨_,hu⟩,by funext i; simp [T,pivot,u]⟩

theorem perm_rowScaling_free_rank (A : Table R n) (hz : perm A = 0)
    (hp : IsUnit (firstRow A (pivot n R)))
    (hr : ∀ i : Fin n, Function.Injective (fun a : R => a • A (some i))) :
    A ∈ (rowScaling A).range ∧ (∀ B ∈ (rowScaling A).range, perm B = 0) ∧
    finrank R (rowScaling A).range = 2*(n+1)-2 := by
  have hi : Function.Injective (rowScaling A) := by
    intro x y h
    exact Prod.ext (Subtype.ext (congrFun h none)) (funext fun i => hr i (congrFun h (some i)))
  obtain ⟨e⟩ := free_hyperplane _ hp
  have E := e.prodCongr (LinearEquiv.refl R (Fin n → R))
  refine ⟨(perm_rowScaling A hz).1,(perm_rowScaling A hz).2,?_⟩
  rw [← (LinearEquiv.ofInjective (rowScaling A) hi).finrank_eq,E.finrank_eq,
    Module.finrank_prod,Module.finrank_pi,Fintype.card_fin]
  omega

end FreeRows

/-- For any class of cubics in the small-pencil closure, padding cannot
separate its members by a continuous equation vanishing on the larger image. -/
theorem padding_wall {X : Type} [AddCommGroup X] [Module ℂ X]
    (k : ℕ) (l : X →ₗ[ℂ] ℂ) (S : Set (X → ℂ)) (hs : S ⊆ closure (detImage ℂ X (Fin 3)))
    (H : (X → ℂ) → ℂ) (hc : Continuous H)
    (hH : ∀ g ∈ detImage ℂ X (Fin k ⊕ Fin 3), H g = 0) :
    ∀ f ∈ S, H (fun x => l x^k * f x) = 0 := by
  intro f hf
  exact closure_minimal (fun g hg => hH g hg) (isClosed_eq hc continuous_const)
    (reducible_padding_closure k l (hs hf))

end
end RhoFloor.Track58
