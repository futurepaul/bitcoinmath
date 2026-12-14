module

public import RhoFloor.Frontier.Track38.BeyondDegreeCore
public import Mathlib.FieldTheory.Finite.Trace

/-! Boolean face sums and complementary minors of a binary Moore matrix. -/

@[expose] public section
noncomputable section
namespace RhoFloor.Track62
open Frontier.Track38 Matrix Finset Module
local notation "𝔽" => ZMod 2
variable {N d k : ℕ} {K : Type*} [Field K] [Fintype K] [Algebra 𝔽 K]

def decode (b : Basis (Fin N) 𝔽 K) (x : Fin N → Bool) : K :=
  b.equivFun.symm (fun i => boolToZ2 (x i))

def powerPermBool (b : Basis (Fin N) 𝔽 K) (e : ℕ) (x : Fin N → Bool) (i : Fin N) :=
  z2ToBool (b.repr (decode b x ^ e) i)

def mooreMatrix (b : Basis (Fin N) 𝔽 K) : Matrix (Fin N) (Fin N) K :=
  .of fun i j => b i ^ (2 ^ j.val)

theorem mooreMatrix_mul_dual_eq_one (b : Basis (Fin N) 𝔽 K) :
    mooreMatrix b * (mooreMatrix b.traceDual)ᵀ = 1 := by
  ext i j
  have h := FiniteField.algebraMap_trace_eq_sum_pow 𝔽 K (b i * b.traceDual j)
  rw [b.trace_mul_traceDual, finrank_eq_card_basis b, Fintype.card_fin,
    Nat.card_eq_fintype_card, ZMod.card, ← Fin.sum_univ_eq_sum_range] at h
  simpa [Matrix.mul_apply, mooreMatrix, Matrix.one_apply, mul_pow, apply_ite] using h.symm

omit [Fintype K] [Algebra 𝔽 K] in
private theorem cast_sign_one [CharP K 2] (s : ℤˣ) : ((s : ℤ) : K) = 1 := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp [CharTwo.neg_eq]

theorem mooreMatrix_det_eq_one_charTwo (hc : Fintype.card K = 2^N)
    (b : Basis (Fin N) 𝔽 K) : (mooreMatrix b).det = 1 := by
  let : CharP K 2 := charP_of_injective_algebraMap (algebraMap 𝔽 K).injective 2
  have hne := det_ne_zero_of_right_inverse (mooreMatrix_mul_dual_eq_one b)
  have hshift : (frobenius K 2).mapMatrix (mooreMatrix b) =
      (mooreMatrix b).submatrix id (finRotate N) := by
    ext i j
    change (b i ^ (2 ^ j.val)) ^ 2 = b i ^ (2 ^ (finRotate N j).val)
    rw [← pow_mul, ← pow_succ]
    cases N with
    | zero => exact Fin.elim0 j
    | succ N =>
      by_cases hj : j.val + 1 < N+1
      · rw [show (finRotate (N+1) j).val = j.val + 1 by
          rw [coe_finRotate]; split <;> simp_all]
      · have he : (finRotate (N+1) j).val = 0 := by
          rw [coe_finRotate, ite_eq_left (show j = Fin.last N from Fin.ext (by simp; omega))]
        rw [he, pow_zero, pow_one, show j.val+1 = N+1 by omega, ← hc, FiniteField.pow_card]
  apply mul_left_cancel₀ hne
  rw [mul_one, ← sq]
  change frobenius K 2 _ = _
  rw [RingHom.map_det, hshift, det_permute', cast_sign_one, one_mul]

/- Replace the first block of columns by standard basis vectors. Evaluating
the determinant before and after the change of basis gives Jacobi's identity. -/
omit [Fintype K] [Algebra 𝔽 K] in
private theorem jacobi_blocks (A B : Matrix (Fin d ⊕ Fin k) (Fin d ⊕ Fin k) K)
    (hAB : A * B = 1) (hdet : A.det = 1) : A.toBlocks₂₂.det = B.toBlocks₁₁.det := by
  have h : A * fromBlocks B.toBlocks₁₁ 0 B.toBlocks₂₁ (1 : Matrix (Fin k) (Fin k) K) =
      fromBlocks (1 : Matrix (Fin d) (Fin d) K) A.toBlocks₁₂ 0 A.toBlocks₂₂ := by
    ext (i|i) (j|j)
    · simpa [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, toBlocks₁₁, toBlocks₂₁, toBlocks₁₂, toBlocks₂₂] using
        congrArg (fun M => M (Sum.inl i) (Sum.inl j)) hAB
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, toBlocks₁₁, toBlocks₂₁, toBlocks₁₂, toBlocks₂₂]
    · simpa [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, toBlocks₁₁, toBlocks₂₁, toBlocks₁₂, toBlocks₂₂] using
        congrArg (fun M => M (Sum.inr i) (Sum.inl j)) hAB
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, toBlocks₁₁, toBlocks₂₁, toBlocks₁₂, toBlocks₂₂]
  simpa [det_mul, hdet, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁] using
    (congrArg Matrix.det h).symm

omit [Fintype K] in
private theorem jacobi_reindex (A B : Matrix (Fin N) (Fin N) K) (hAB : A * B = 1)
    (hdet : A.det = 1) (r c : (Fin d ⊕ Fin k) ≃ Fin N) :
    (Matrix.of fun i j : Fin k => A (r (.inr i)) (c (.inr j))).det =
    (Matrix.of fun i j : Fin d => B (c (.inl i)) (r (.inl j))).det := by
  let : CharP K 2 := charP_of_injective_algebraMap (algebraMap 𝔽 K).injective 2
  apply jacobi_blocks (reindex r.symm c.symm A) (reindex c.symm r.symm B)
  · ext i j
    change ∑ l, A (r i) (c l) * B (c l) (r j) = _
    rw [Equiv.sum_comp c (fun l => A (r i) l * B l (r j)), ← Matrix.mul_apply, hAB]
    simp [Matrix.one_apply]
  · rw [det_reindex, hdet, cast_sign_one, mul_one]

/- Scalar extension of the Track 38 face expansion. A surviving assignment
of the factors to coordinates has to cover the entire free set. -/
omit [Fintype K] in
private theorem face_det (L : Fin k → Fin N → K) (F : CoordFace N) (e : Fin k ≃ F.free) :
    ∑ x ∈ facePoints F, ∏ r, ∑ i, L r i * algebraMap 𝔽 K (boolToZ2 (x i)) =
      (Matrix.of fun i j : Fin k => L j (e i)).det := by
  let : CharP K 2 := charP_of_injective_algebraMap (algebraMap 𝔽 K).injective 2
  have exp (f : Fin k → Fin N) (x : Fin N → Bool) :
      ∏ r, algebraMap 𝔽 K (boolToZ2 (x (f r))) =
        algebraMap 𝔽 K (monom (univ.image f) x) := by
    rw [← map_prod]
    congr 1
    unfold monom
    by_cases h : ∀ r, x (f r) = true
    · rw [prod_eq_one (fun r _ => by simp [h r]), prod_eq_one (fun i hi => by
        obtain ⟨r,_,rfl⟩ := mem_image.mp hi; simp [h r])]
    · push Not at h
      obtain ⟨r,hr⟩ := h
      rw [prod_eq_zero (mem_univ r) (by simp [Bool.eq_false_iff.mpr hr]),
          prod_eq_zero (mem_image_of_mem f (mem_univ r)) (by simp [Bool.eq_false_iff.mpr hr])]
  simp_rw [Fintype.prod_sum, prod_mul_distrib, exp]
  rw [sum_comm, det_apply']
  simp_rw [← Finset.mul_sum, ← map_sum, cast_sign_one, one_mul]
  have card : F.free.card = k := by simpa using Fintype.card_congr e.symm
  rw [← sum_filter_of_ne (p := fun f : Fin k → Fin N => univ.image f = F.free) (by
    intro f _ hn
    by_contra h
    have hs : ¬ F.free ⊆ univ.image f := fun he =>
      h (eq_of_subset_of_card_le he (by simpa [card] using card_image_le (s := univ) (f := f))).symm
    exact hn (by rw [show ∑ x ∈ facePoints F, monom (univ.image f) x = 0 from
      faceSum_monom_eq_zero_of_not_subset F _ hs, map_zero, mul_zero]))]
  symm
  refine Finset.sum_bij (fun σ _ => fun r => (e (σ r)).1) ?_ ?_ ?_ ?_
  · intro σ _
    simp only [mem_filter, mem_univ, true_and]
    ext a
    simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨r,hr⟩ => hr ▸ (e (σ r)).2,
      fun ha => ⟨σ.symm (e.symm ⟨a,ha⟩),by simp⟩⟩
  · intro σ _h τ _k heq
    apply Equiv.ext; intro r; exact e.injective (Subtype.ext (congrFun heq r))
  · intro f hf
    have hi := (mem_filter.mp hf).2
    have hm (r) : f r ∈ F.free := hi ▸ mem_image_of_mem f (mem_univ r)
    let g := fun r => e.symm ⟨f r, hm r⟩
    have hs : Function.Surjective g := by
      intro c
      obtain ⟨r, _, hr⟩ := mem_image.mp (show (e c).1 ∈ univ.image f from hi.symm ▸ (e c).2)
      exact ⟨r, e.injective (Subtype.ext (by simp [g, hr]))⟩
    exact ⟨Equiv.ofBijective g (Finite.surjective_iff_bijective.mp hs), mem_univ _,
      by funext r; simp [g]⟩
  · intro σ hσ
    have hi : univ.image (fun r => (e (σ r)).1) = F.free := by
      ext a
      simp only [mem_image, mem_univ, true_and]
      exact ⟨fun ⟨r,hr⟩ => hr ▸ (e (σ r)).2,
        fun ha => ⟨σ.symm (e.symm ⟨a,ha⟩),by simp⟩⟩
    rw [hi, show ∑ x ∈ facePoints F, monom F.free x = 1 from faceSum_monom_self F,
      map_one, mul_one]
    rfl

omit [Fintype K] in
private theorem decode_pow (b : Basis (Fin N) 𝔽 K) (x : Fin N → Bool) (t : ℕ) :
    decode b x ^ (2^t) = ∑ i, b i ^ (2^t) * algebraMap 𝔽 K (boolToZ2 (x i)) := by
  let : CharP K 2 := charP_of_injective_algebraMap (algebraMap 𝔽 K).injective 2
  rw [decode, Basis.equivFun_symm_apply, sum_pow_char_pow]
  apply sum_congr rfl
  intro i _
  cases x i <;> simp

private theorem high_pow_sum (d k : ℕ) :
    ∑ i : Fin k, 2 ^ (d+i.val) = 2^(d+k) - 2^d := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    rw [← Nat.add_assoc, pow_succ]
    have : 2^d ≤ (2:ℕ)^(d+k) := Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-- The field-valued face sum. Applying any linear functional gives the
corresponding Boolean ANF coefficient when the fixed bits are zero. -/
theorem gf2n_invPow_topCoeffs_eq_dualMinors (hc : Fintype.card K = 2^N)
    (b : Basis (Fin N) 𝔽 K) (F : CoordFace N) (g : Fin d → Fin N)
    (hg : Function.Injective g) (ho : ∀ i, g i ∉ F.free) (hd : d + F.free.card = N) :
    ∑ x ∈ facePoints F, decode b x ^ (2^N - 2^d) =
      (Matrix.of fun i j : Fin d => b.traceDual (g j) ^ (2^i.val)).det := by
  let k := F.free.card
  let e : Fin k ≃ F.free := (Fintype.equivFinOfCardEq (by simp [k])).symm
  let f := Sum.elim g (fun i => (e i).val)
  have hin : Function.Injective f := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (hg h)
    · exact False.elim (ho i ((show g i = (e j).val from h).symm ▸ (e j).property))
    · exact False.elim (ho j ((show (e i).val = g j from h) ▸ (e i).property))
    · exact congrArg Sum.inr (e.injective (Subtype.ext h))
  let r := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hin, by simp [k, hd]⟩)
  let c : (Fin d ⊕ Fin k) ≃ Fin N := finSumFinEquiv.trans (finCongr hd)
  let L := fun j : Fin k => fun i => b i ^ (2^(d+j.val))
  have hp (x) : decode b x ^ (2^N - 2^d) =
      ∏ j, ∑ i, L j i * algebraMap 𝔽 K (boolToZ2 (x i)) := by
    simp only [L, ← decode_pow, prod_pow_eq_pow_sum, high_pow_sum, show d+k=N from hd]
  simp_rw [hp]
  rw [face_det L F e]
  exact jacobi_reindex _ _ (mooreMatrix_mul_dual_eq_one b)
    (mooreMatrix_det_eq_one_charTwo hc b) r c

theorem trace_coordinates (b : Basis (Fin N) 𝔽 K) (x : K) (i : Fin N) :
    b.repr x i = Algebra.trace 𝔽 K (x * b.traceDual i) := by
  have h := b.traceDual.traceDual_repr_apply x i
  rwa [Basis.traceDual_traceDual, Algebra.traceForm_apply] at h

theorem trace_output (b : Basis (Fin N) 𝔽 K) (e : ℕ) (c : Fin N → 𝔽) (x : Fin N → Bool) :
    ∑ j, c j * boolToZ2 (powerPermBool b e x j) =
      Algebra.trace 𝔽 K (b.traceDual.equivFun.symm c * decode b x ^ e) := by
  rw [Basis.equivFun_symm_apply, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [powerPermBool, boolToZ2_z2ToBool, trace_coordinates, smul_mul_assoc, map_smul,
    smul_eq_mul, mul_comm (b.traceDual j)]

end RhoFloor.Track62
