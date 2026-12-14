module

public import RhoFloor.Frontier.Track46RectCore

/-! # Prescribing two corners, and the square obstruction -/

@[expose] public section

namespace RhoFloor.Frontier.Track51

open Module Submodule Matrix
open RhoFloor.Frontier.Track41 RhoFloor.Frontier.Track46

variable {R : Type*} [CommRing R] {r m : ℕ}

def cornerIndex (h : 2 * r ≤ m) :
    ((Fin r ⊕ Fin r) ⊕ Fin (m - 2*r)) ≃ Fin m :=
  ((Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv).trans
    (finCongr (by omega))

/-- Swapping the two parameters inverts the section, including its identity block. -/
def blockInverseUnit (h : 2 * r ≤ m) (U V : Sq R r) : Sq R m :=
  reindexRingEquiv R (cornerIndex h)
    (fromBlocks (fromBlocks U 1 (1 - V * U) (-V)) 0 0 1)

theorem blockInverseUnit_mul_inv (h : 2 * r ≤ m) (U V : Sq R r) :
    blockInverseUnit h U V * blockInverseUnit h V U = 1 := by
  unfold blockInverseUnit
  rw [← map_mul, fromBlocks_multiply, fromBlocks_multiply]
  simp [sub_mul, mul_sub, Matrix.mul_assoc]

theorem blockInverseUnit_corner (h : 2 * r ≤ m) (U V : Sq R r) (i j : Fin r) :
    blockInverseUnit h U V (i.castLE (by omega)) (j.castLE (by omega)) = U i j := by
  have e (k : Fin r) : k.castLE (by omega : r ≤ m) =
      cornerIndex h (.inl (.inl k)) := by
    apply Fin.ext
    simp [cornerIndex]
  rw [e, e]
  simp [blockInverseUnit, coe_reindexRingEquiv, reindex_apply]

theorem blockInverseUnit_surjective (h : 2 * r ≤ m) (U V : Sq R r) :
    ∃ P : (Sq R m)ˣ, ∀ i j : Fin r,
      P.val (i.castLE (by omega)) (j.castLE (by omega)) = U i j ∧
      P.inv (i.castLE (by omega)) (j.castLE (by omega)) = V i j :=
  ⟨⟨_, _, blockInverseUnit_mul_inv h U V, blockInverseUnit_mul_inv h V U⟩,
    fun i j => ⟨blockInverseUnit_corner h U V i j, blockInverseUnit_corner h V U i j⟩⟩

variable {K : Type*} [Field K]

/-- The images of the four trace constraints span at most three directions.
The two orders of the indices account for simultaneous transposition. -/
theorem ab_3plus1_transvection_wall (hm : 4 ≤ m) (P : (Sq K m)ˣ) (u : Fin m → K) :
    let e := Fin.castLE (by omega : 2 ≤ m)
    let A := fun i j : Fin 2 => Matrix.single (e i) (e j) (1 : K)
    let B := fun i j : Fin 2 => if i = 0 ∧ j = 0 then A 0 0 else 0
    ∃ W : Submodule K (Fin m → K), finrank K W ≤ 3 ∧ ∀ i j : Fin 2,
      (B i j * P.val - P.inv * A i j) *ᵥ u ∈ W ∧
      ((B i j)ᵀ * P.val - P.inv * (A i j)ᵀ) *ᵥ u ∈ W := by
  intro e A B
  let a : Fin m → K := Pi.single (e 0) (1 : K)
  let v := fun i => P.inv *ᵥ Pi.single (e i) (1 : K)
  let f : Fin 3 → Fin m → K := ![a, v 0, v 1]
  let W := span K (Set.range f)
  refine ⟨W, (finrank_range_le_card f).trans (by simp), ?_⟩
  have ha : a ∈ W := subset_span ⟨0, rfl⟩
  have hv (i : Fin 2) : v i ∈ W := by
    fin_cases i
    · exact subset_span ⟨1, rfl⟩
    · exact subset_span ⟨2, rfl⟩
  have h (i j : Fin 2) : (B i j * P.val - P.inv * A i j) *ᵥ u ∈ W := by
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    refine W.sub_mem ?_ ?_
    · unfold B
      split
      · unfold A
        rw [single_mulVec_eq]
        exact W.smul_mem _ ha
      · simp
    · unfold A
      rw [single_mulVec_eq, mulVec_smul]
      exact W.smul_mem _ (hv i)
  intro i j
  refine ⟨h i j, ?_⟩
  have hb : (B i j)ᵀ = B j i := by simp [B, A, and_comm, apply_ite Matrix.transpose]
  rw [hb, show (A i j)ᵀ = A j i by simp [A]]
  exact h j i

theorem ab_3plus1_solved (hm : 4 ≤ m) (c : Sq K 2) :
    let e := Fin.castLE (by omega : 2 ≤ m)
    let A := fun i j : Fin 2 => Matrix.single (e i) (e j) (1 : K)
    let B := fun i j : Fin 2 => if i = 0 ∧ j = 0 then A 0 0 else 0
    ∃ P : (Sq K m)ˣ, ∀ i j, (A i j * P.inv + B i j * P.val).trace = c i j := by
  intro e A B
  obtain ⟨P, hp⟩ := blockInverseUnit_surjective (show 2 * 2 ≤ m from hm) (0 : Sq K 2) cᵀ
  refine ⟨P, fun i j => ?_⟩
  have hz : P.val (e 0) (e 0) = 0 := (hp 0 0).1
  have ht : P.inv (e j) (e i) = c i j := (hp j i).2
  rw [trace_add]
  unfold B A
  split <;> simp only [trace_single_mul, hz, ht, zero_mul, trace_zero, one_smul, add_zero]

/-- On a diagonal matrix with two square blocks, use off-diagonal identities.
No choice of eigenvalues or rank case analysis is needed. -/
private lemma splitDiag (A B : Sq K 2) :
    ∃ U : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K,
      IsUnit U ∧ IsUnit (fromBlocks A 0 0 B - U) := by
  let U := fromBlocks (0 : Sq K 2) 1 1 B
  let V := fromBlocks (-B) 1 1 (0 : Sq K 2)
  let W := fromBlocks (0 : Sq K 2) (-1) (-1) (-A)
  refine ⟨U, ⟨⟨U, V, ?_, ?_⟩, rfl⟩, ⟨⟨_, W, ?_, ?_⟩, rfl⟩⟩ <;>
    simp [U, V, W, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, fromBlocks_multiply]

theorem exists_quad_matrix_shift (Y : Sq K 4) :
    ∃ Q : Sq K 4, IsUnit Q ∧ IsUnit (Y - Q) := by
  obtain ⟨L, R, he⟩ := exists_diag_normal_form Y
  let r := finrank K (LinearMap.range Y.mulVecLin)
  let D : Sq K 4 := Matrix.of fun i j => if i = j ∧ i.val < r then 1 else 0
  let e : (Fin 2 ⊕ Fin 2) ≃ Fin 4 := finSumFinEquiv
  let E := reindexRingEquiv K e.symm
  let A : Sq K 2 := (E D).submatrix Sum.inl Sum.inl
  let B : Sq K 2 := (E D).submatrix Sum.inr Sum.inr
  have hd : E D = fromBlocks A 0 0 B := by
    ext (i | i) (j | j)
    · rfl
    · simp [E, coe_reindexRingEquiv, reindex_apply, D]
    · simp [E, coe_reindexRingEquiv, reindex_apply, D]
    · rfl
  obtain ⟨U,hu,hv⟩ := splitDiag A B
  rw [← hd] at hv
  let Q := E.symm U
  have hQ : IsUnit Q := hu.map E.symm
  have hD : IsUnit (D - Q) := by simpa [Q] using hv.map E.symm
  have hi : IsUnit (R⁻¹).1ᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    exact (R⁻¹).isUnit
  refine ⟨(L⁻¹).1 * Q * (R⁻¹).1ᵀ, ((L⁻¹).isUnit.mul hQ).mul hi, ?_⟩
  have h := ((L⁻¹).isUnit.mul hD).mul hi
  rw [Matrix.mul_sub, Matrix.sub_mul, show D = _ from he.symm, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, L.inv_mul, Matrix.one_mul, Matrix.mul_assoc, ← Matrix.transpose_mul,
    R.inv_mul, Matrix.transpose_one, Matrix.mul_one] at h
  exact h

theorem exists_li_quad_shift_li {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (hd : 4 ≤ finrank K V) (y : Fin 4 → V) :
    ∃ q : Fin 4 → V, LinearIndependent K q ∧ LinearIndependent K (fun i => y i - q i) := by
  let e := (Module.finBasis K V).equivFun
  let f : V →ₗ[K] (Fin 4 → K) :=
    { toFun := fun x i => e x (Fin.castLE hd i)
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp }
  have hs : Function.Surjective f := by
    intro v
    refine ⟨e.symm (fun j => if h : j.val < 4 then v ⟨j.val, h⟩ else 0), ?_⟩
    ext i
    simp [f]
  obtain ⟨Q, hQ, hD⟩ := exists_quad_matrix_shift (Matrix.of fun i => f (y i))
  choose q hq using fun i => hs (Q i)
  refine ⟨q, ?_, ?_⟩
  · have h : LinearIndependent K (f ∘ q) := by
      rw [show f ∘ q = Q.row from funext hq]
      exact Matrix.linearIndependent_rows_of_isUnit hQ
    exact h.of_comp f
  · have h : LinearIndependent K (f ∘ fun i => y i - q i) := by
      rw [show (f ∘ fun i => y i - q i) = (Matrix.of (fun i => f (y i)) - Q).row from
        funext fun i => by simp [hq, Matrix.row]; rfl]
      exact Matrix.linearIndependent_rows_of_isUnit hD
    exact h.of_comp f

/-- A surjective four-coordinate projection realizes the affine constraints.
The right hand side is the standard rank m−2 diagonal normal form. -/
theorem matmul_mm_codim4_avoids_rank_m_sub_2 (K : Type*) [Field K] (hm : 3 ≤ m) :
    let a : Fin m := ⟨m-2, by omega⟩
    let b : Fin m := ⟨m-1, by omega⟩
    let x : Fin m := ⟨0, by omega⟩
    let y : Fin m := ⟨1, by omega⟩
    let z : Fin m := ⟨2, by omega⟩
    let T : Sq K m := diagonal fun i => if i.val < m-2 then 1 else 0
    T.rank = m-2 ∧
    ∃ f : (Sq K m × Sq K m) →ₗ[K] (Fin 4 → K),
      (∀ X Y, f (X,Y) = ![X a x, X a y, X b y, Y a z]) ∧
      Function.Surjective f ∧
      ∀ X Y, f (X,Y) = ![1,0,1,1] → X * Yᵀ ≠ T := by
  classical
  intro a b x y z T
  have hab : a ≠ b := by simp [a,b]; omega
  have hxy : x ≠ y := by simp [x,y]
  constructor
  · unfold T
    rw [rank_diagonal, ← Fintype.card_fin (m-2)]
    exact Fintype.card_congr
      { toFun := fun i => ⟨i.1.val, by have hi := i.2; simp at hi; omega⟩
        invFun := fun j => ⟨⟨j.val, by omega⟩, by simp [j.isLt]⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  let f : (Sq K m × Sq K m) →ₗ[K] (Fin 4 → K) :=
    { toFun := fun p => ![p.1 a x, p.1 a y, p.1 b y, p.2 a z]
      map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl }
  refine ⟨f, fun _ _ => rfl, ?_, ?_⟩
  · intro c
    refine ⟨(Matrix.of fun i j => if i = a then (if j = x then c 0 else c 1) else c 2,
      Matrix.of fun _ _ => c 3), ?_⟩
    ext i
    fin_cases i <;> simp [f, Ne.symm hab, Ne.symm hxy]
  intro X Y h he
  have hax : X a x = 1 := congrFun h 0
  have hay : X a y = 0 := congrFun h 1
  have hby : X b y = 1 := congrFun h 2
  have haz : Y a z = 1 := congrFun h 3
  have hcol : X *ᵥ Y a = 0 := by
    funext i
    have ht := congrArg (fun M : Sq K m => M i a) he
    change (X * Yᵀ) i a = T i a at ht
    rw [Matrix.mul_apply] at ht
    change (∑ j, X i j * Y a j) = 0
    rw [show (∑ j, X i j * Y a j) = T i a from ht]
    by_cases hi : i = a
    · subst i; simp [T, a]
    · simp [T, hi]
  have hd : X.det = 0 := exists_mulVec_eq_zero_iff.mp
    ⟨Y a, fun hz => one_ne_zero (haz.symm.trans (congrFun hz z)), hcol⟩
  obtain ⟨v,hv,hvX⟩ := exists_vecMul_eq_zero_iff.mpr hd
  have hvT : v ᵥ* T = 0 := by rw [← he, ← vecMul_vecMul, hvX, zero_vecMul]
  have hs (i : Fin m) (ha : i ≠ a) (hb : i ≠ b) : v i = 0 := by
    have hi : i.val < m - 2 := by
      have h₁ : i.val ≠ m-2 := fun h => ha (Fin.ext h)
      have h₂ : i.val ≠ m-1 := fun h => hb (Fin.ext h)
      omega
    simpa [T, vecMul_diagonal, hi] using congrFun hvT i
  have rel (j : Fin m) : v a * X a j + v b * X b j = 0 := by
    have hr := congrFun hvX j
    change (∑ i, v i * X i j) = 0 at hr
    rw [← Finset.sum_subset (s₁ := {a,b}) (Finset.subset_univ _) (fun i _ hi => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rw [hs i hi.1 hi.2, zero_mul])] at hr
    simpa [hab] using hr
  have hb : v b = 0 := by simpa [hay,hby] using rel y
  have ha : v a = 0 := by simpa [hax,hb] using rel x
  apply hv
  funext i
  by_cases hi : i = a
  · exact hi ▸ ha
  by_cases hj : i = b
  · exact hj ▸ hb
  exact hs i hi hj

end RhoFloor.Frontier.Track51
