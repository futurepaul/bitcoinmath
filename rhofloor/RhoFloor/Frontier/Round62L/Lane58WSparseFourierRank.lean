import Mathlib

/-!
# Loop 5. Projection, the majority spectrum and a depth-two twist

Finite real matrices use counting measure. The coefficient matrix of a sign
has unit Frobenius norm under probability-normalized Walsh analysis.
-/

noncomputable section

namespace RhoFloor.Round62L.Lane58W

open Finset Matrix
open scoped RealInnerProductSpace

section Matrices

variable {ι κ : Type} [Fintype ι] [Fintype κ] {r s sr sc : ℕ} {τ δ err : ℝ}

def frobNorm (A : Matrix ι κ ℝ) : ℝ := Real.sqrt (∑ i, ∑ j, A i j ^ 2)

def rmsDist (A B : Matrix ι κ ℝ) : ℝ :=
  frobNorm (A - B) / Real.sqrt (Fintype.card ι * (Fintype.card κ : ℝ))

lemma frob_nonneg (A : Matrix ι κ ℝ) : 0 ≤ frobNorm A := Real.sqrt_nonneg _

lemma frob_sq (A : Matrix ι κ ℝ) : frobNorm A ^ 2 = ∑ i, ∑ j, A i j ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma frob_gram (A : Matrix ι κ ℝ) : frobNorm A ^ 2 = trace (Aᵀ * A) := by
  rw [frob_sq, Finset.sum_comm]
  simp [Matrix.trace, Matrix.mul_apply, sq]

open scoped Matrix.Norms.Frobenius in
lemma frob_add (A B : Matrix ι κ ℝ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  have h (M : Matrix ι κ ℝ) : frobNorm M = ‖M‖ := by
    simp [frobNorm, frobenius_norm_def, Real.sqrt_eq_rpow, Real.norm_eq_abs]
  simpa only [h] using norm_add_le A B

structure Loads (A : Matrix ι κ ℝ) (sr sc : ℕ) (τ : ℝ) : Prop where
  rows : ∀ i, #{j | A i j ≠ 0} ≤ sr
  cols : ∀ j, #{i | A i j ≠ 0} ≤ sc
  entry : ∀ i j, |A i j| ≤ τ
  nonneg : 0 ≤ τ

/-- Cauchy–Schwarz on each support, followed by counting the incidences by column. -/
theorem schur_load {R : Matrix ι κ ℝ} (h : Loads R sr sc τ) (v : κ → ℝ) :
    ∑ i, (∑ j, R i j * v j) ^ 2 ≤ (sr * (sc : ℝ)) * τ ^ 2 * ∑ j, v j ^ 2 := by
  let S (i : ι) := univ.filter fun j => R i j ≠ 0
  have row (i : ι) : (∑ j, R i j * v j) ^ 2 ≤
      (sr * τ ^ 2) * ∑ j ∈ S i, v j ^ 2 := by
    have he : ∑ j, R i j * v j = ∑ j ∈ S i, R i j * v j := by
      unfold S
      rw [sum_filter]
      exact sum_congr rfl fun j _ => by by_cases hj : R i j = 0 <;> simp [hj]
    rw [he]
    refine (sum_mul_sq_le_sq_mul_sq (S i) (R i) v).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc
      _ ≤ ∑ _j ∈ S i, τ ^ 2 := sum_le_sum fun j _ => by
        simpa using pow_le_pow_left₀ (abs_nonneg _) (h.entry i j) 2
      _ = ((S i).card : ℝ) * τ ^ 2 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast h.rows i) (sq_nonneg _)
  calc
    _ ≤ ∑ i, (sr * τ ^ 2) * ∑ j ∈ S i, v j ^ 2 := sum_le_sum fun i _ => row i
    _ = (sr * τ ^ 2) * ∑ j, (#{i | R i j ≠ 0} : ℝ) * v j ^ 2 := by
      rw [← mul_sum]
      simp only [S, sum_filter]
      rw [sum_comm]
      congr 1
      apply sum_congr rfl
      intro j _
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ (sr * τ ^ 2) * ∑ j, (sc : ℝ) * v j ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (by exact_mod_cast h.cols j) (sq_nonneg _)
    _ = _ := by rw [← mul_sum]; ring

open scoped Matrix.Norms.L2Operator

/-- Mathlib's actual Euclidean operator norm. -/
def opBound [DecidableEq κ] (A : Matrix ι κ ℝ) : ℝ := ‖A‖

theorem opBound_load [DecidableEq κ] {R : Matrix ι κ ℝ} (h : Loads R s s τ) :
    opBound R ≤ s * τ := by
  have ht := h.nonneg
  rw [opBound, l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change ‖(EuclideanSpace.equiv ι ℝ).symm (R *ᵥ x.ofLp)‖ ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  convert schur_load h x.ofLp using 1
  · rfl
  · ring

lemma column_le_opBound [DecidableEq κ] (R : Matrix ι κ ℝ) (j : κ) :
    ‖(EuclideanSpace.equiv ι ℝ).symm (R.col j)‖ ≤ opBound R := by
  have h := Matrix.l2_opNorm_mulVec R (EuclideanSpace.single j 1)
  simpa [EuclideanSpace.single, PiLp.ofLp_single, Matrix.mulVec_single_one, opBound] using h

theorem entry_le_opBound [DecidableEq κ] (R : Matrix ι κ ℝ) (i : ι) (j : κ) :
    |R i j| ≤ opBound R := by
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le ((EuclideanSpace.equiv ι ℝ).symm (R.col j)) i).trans
    (column_le_opBound R j)

/-- With a tight entry cap, replacing the load bound can gain at most s² in rank. -/
theorem cancellation_ceiling [DecidableEq κ] {R : Matrix ι κ ℝ}
    (h : Loads R s s τ) (hs : 0 < s) (ht : 0 < τ) (hit : ∃ i j, |R i j| = τ) (gap : ℝ) :
    τ ≤ opBound R ∧ opBound R ≤ s * τ ∧
      (gap / opBound R)^2 ≤ (s : ℝ)^2 * (gap / (s * τ))^2 := by
  obtain ⟨i,j,hij⟩ := hit
  have he := hij ▸ entry_le_opBound R i j
  refine ⟨he, opBound_load h, ?_⟩
  rw [div_pow, ← mul_pow, show s * (gap / (s * τ)) = gap / τ by field_simp, div_pow]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (pow_le_pow_left₀ ht.le he 2)

def frame (u : Fin r → EuclideanSpace ℝ ι) : Matrix (Fin r) ι ℝ :=
  Matrix.of fun t i => u t i

def proj (u : Fin r → EuclideanSpace ℝ ι) := (frame u)ᵀ * frame u

variable {u : Fin r → EuclideanSpace ℝ ι}

omit [Fintype κ] in
lemma frame_inner (u : Fin r → EuclideanSpace ℝ ι) (A : Matrix ι κ ℝ) (t : Fin r) (j : κ) :
    (frame u * A) t j = ⟪u t, (EuclideanSpace.equiv ι ℝ).symm (A.col j)⟫ := by
  rw [Matrix.mul_apply, real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
  simp [frame, dotProduct]

lemma frame_gram (hu : Orthonormal ℝ u) : frame u * (frame u)ᵀ = 1 := by
  ext t l
  rw [frame_inner, Matrix.one_apply]
  exact orthonormal_iff_ite.mp hu t l

lemma proj_idem (hu : Orthonormal ℝ u) : proj u * proj u = proj u := by
  unfold proj
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (frame u), frame_gram hu, Matrix.one_mul]

omit [Fintype ι] in
lemma proj_symm (u : Fin r → EuclideanSpace ℝ ι) : (proj u)ᵀ = proj u := by
  simp [proj]

omit [Fintype κ] in
lemma proj_gram (hu : Orthonormal ℝ u) (A : Matrix ι κ ℝ) :
    (proj u * A)ᵀ * (proj u * A) = Aᵀ * (proj u * A) := by
  rw [transpose_mul, proj_symm, Matrix.mul_assoc, ← Matrix.mul_assoc (proj u), proj_idem hu]

theorem proj_energy (hu : Orthonormal ℝ u) (A : Matrix ι κ ℝ) :
    frobNorm (proj u * A) ^ 2 =
      ∑ t, ∑ j, ⟪u t, (EuclideanSpace.equiv ι ℝ).symm (A.col j)⟫ ^ 2 := by
  have h : frobNorm (proj u * A) ^ 2 = frobNorm (frame u * A) ^ 2 := by
    rw [frob_gram, proj_gram hu, frob_gram, transpose_mul, Matrix.mul_assoc, proj,
      Matrix.mul_assoc (frame u)ᵀ]
  rw [h, frob_sq]
  simp_rw [frame_inner]

theorem proj_pythagoras (hu : Orthonormal ℝ u) (A : Matrix ι κ ℝ) :
    frobNorm (proj u * A) ^ 2 + frobNorm (A - proj u * A) ^ 2 = frobNorm A ^ 2 := by
  rw [frob_gram, frob_gram, frob_gram, transpose_sub, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_sub, proj_gram hu, transpose_mul, proj_symm, Matrix.mul_assoc, sub_self,
    sub_zero, trace_sub]
  ring

theorem spectral_projection [DecidableEq ι] [DecidableEq κ] (hu : Orthonormal ℝ u) (D R : Matrix ι κ ℝ) :
    frobNorm (proj u * (D + R)) ≤ frobNorm D + Real.sqrt r * opBound R := by
  rw [Matrix.mul_add]
  refine (frob_add _ _).trans (add_le_add ?_ ?_)
  · exact le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq
      (proj_pythagoras hu D)) (frob_nonneg _)
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [proj_energy hu, mul_pow, Real.sq_sqrt (by positivity)]
  have ht (t : Fin r) :
      (∑ j, ⟪u t, (EuclideanSpace.equiv ι ℝ).symm (R.col j)⟫ ^ 2) ≤ opBound R ^ 2 := by
    have h := Matrix.l2_opNorm_mulVec Rᵀ (u t)
    rw [hu.1 t, mul_one, ← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose] at h
    have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [EuclideanSpace.norm_sq_eq, conjTranspose_eq_transpose_of_trivial] at hh
    simp only [Real.norm_eq_abs, sq_abs] at hh
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mulVec, opBound] using hh
  simpa [opBound] using sum_le_sum (s := univ) (fun t _ => ht t)

theorem sparse_projection [DecidableEq ι] [DecidableEq κ] (hu : Orthonormal ℝ u) {D R : Matrix ι κ ℝ}
    (hd : frobNorm D ≤ δ) (h : Loads R s s τ) :
    frobNorm (proj u * (D + R)) ≤ δ + Real.sqrt r * (s * τ) :=
  (spectral_projection hu D R).trans
    (add_le_add hd (mul_le_mul_of_nonneg_left (opBound_load h) (Real.sqrt_nonneg _)))

/-- Use exactly the dimension of the approximant's column space, even for rank zero. -/
theorem column_projection (B : Matrix ι κ ℝ) :
    ∃ d, d = B.rank ∧ ∃ w : Fin d → EuclideanSpace ℝ ι, Orthonormal ℝ w ∧ proj w * B = B := by
  let e := (EuclideanSpace.equiv ι ℝ).symm.toLinearEquiv
  let W := Submodule.span ℝ (Set.range B.col)
  let V := W.map e.toLinearMap
  let b := stdOrthonormalBasis ℝ V
  let w := fun t => (b t : EuclideanSpace ℝ ι)
  refine ⟨Module.finrank ℝ V, ?_, w, ?_, ?_⟩
  · rw [rank_eq_finrank_span_cols]
    exact (e.submoduleMap W).finrank_eq.symm
  · exact orthonormal_iff_ite.mpr fun t l => orthonormal_iff_ite.mp b.orthonormal t l
  · ext i j
    have hj : B.col j ∈ W := Submodule.subset_span ⟨j, rfl⟩
    let x : V := ⟨e (B.col j), Submodule.mem_map_of_mem hj⟩
    have he := congrArg (fun y : V => (y.val.ofLp i)) (b.sum_repr x)
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, WithLp.ofLp_sum,
      Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      OrthonormalBasis.repr_apply_apply] at he
    rw [proj, Matrix.mul_assoc, Matrix.mul_apply]
    simp only [transpose_apply, frame_inner]
    simp_rw [mul_comm (frame w _ _)]
    exact he

theorem spectral_error [DecidableEq ι] [DecidableEq κ] (D R B : Matrix ι κ ℝ)
    (hr : B.rank ≤ r) :
    frobNorm (D + R) - frobNorm D - Real.sqrt r * opBound R ≤ frobNorm (D + R - B) := by
  obtain ⟨d, hd, w, hw, hfix⟩ := column_projection B
  let A := D + R
  have he : frobNorm (A - proj w * A) ≤ frobNorm (A - B) := by
    have h := proj_pythagoras hw (A - B)
    rw [Matrix.mul_sub, hfix, sub_sub_sub_cancel_right] at h
    exact le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans_eq h) (frob_nonneg _)
  have hp := (spectral_projection hw D R).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (Nat.cast_le.mpr (hd.le.trans hr))) (show 0 ≤ opBound R from norm_nonneg _)) _)
  have ht := frob_add (proj w * A) (A - proj w * A)
  rw [add_sub_cancel] at ht
  change frobNorm A - frobNorm D - Real.sqrt r * opBound R ≤ frobNorm (A - B)
  change frobNorm (proj w * A) ≤ _ at hp
  linarith

theorem sparse_error {D R : Matrix ι κ ℝ} (B : Matrix ι κ ℝ)
    (hr : B.rank ≤ r) (hd : frobNorm D ≤ δ) (h : Loads R s s τ) :
    frobNorm (D + R) - δ - Real.sqrt r * (s * τ) ≤ frobNorm (D + R - B) := by
  classical
  exact (sub_le_sub (sub_le_sub_left hd _) (mul_le_mul_of_nonneg_left
    (opBound_load h) (Real.sqrt_nonneg r))).trans (spectral_error D R B hr)

theorem sparse_rms {D R : Matrix ι κ ℝ} (B : Matrix ι κ ℝ)
    (hr : B.rank ≤ r) (hd : frobNorm D ≤ δ) (h : Loads R s s τ) :
    (frobNorm (D + R) - δ - Real.sqrt r * (s * τ)) /
      Real.sqrt (Fintype.card ι * (Fintype.card κ : ℝ)) ≤ rmsDist (D + R) B :=
  div_le_div_of_nonneg_right (sparse_error B hr hd h) (Real.sqrt_nonneg _)

lemma invert_capture {gap c : ℝ} (hc : 0 < c) (hg : 0 ≤ gap) (h : gap ≤ Real.sqrt r * c) :
    (gap / c) ^ 2 ≤ (r : ℝ) :=
  (pow_le_pow_left₀ (div_nonneg hg hc.le) ((div_le_iff₀ hc).mpr h) 2).trans_eq
    (Real.sq_sqrt (by positivity))

theorem sparse_rank {D R : Matrix ι κ ℝ} (B : Matrix ι κ ℝ)
    (hr : B.rank ≤ r) (hd : frobNorm D ≤ δ) (h : Loads R s s τ)
    (he : frobNorm (D + R - B) ≤ err) (hc : 0 < s * τ)
    (hg : err + δ ≤ frobNorm (D + R)) :
    ((frobNorm (D + R) - err - δ) / (s * τ)) ^ 2 ≤ (r : ℝ) := by
  apply invert_capture hc (by linarith)
  linarith [sparse_error B hr hd h]

end Matrices

open scoped symmDiff

section Cube

variable {α : Type} [DecidableEq α]

/-- A subset encodes the positions of the negative literals. -/
def chi (S x : Finset α) : ℝ := (-1) ^ (S ∩ x).card

def g (w : ℕ) : ℝ := (-1) ^ (w / 2)

lemma sign_sq (n : ℕ) : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

lemma g_sq (w : ℕ) : g w ^ 2 = 1 := sign_sq _

lemma chi_sq (S x : Finset α) : chi S x ^ 2 = 1 := sign_sq _

lemma chi_comm (S x : Finset α) : chi S x = chi x S := by
  rw [chi, chi, inter_comm]

lemma xor_weight (x b : Finset α) :
    (x ∆ b).card + 2 * (x ∩ b).card = x.card + b.card := by
  have hd : Disjoint (x \ b) (b \ x) := by
    rw [disjoint_left]
    simp only [mem_sdiff]
    tauto
  rw [symmDiff_def, card_union_of_disjoint hd]
  have h := card_sdiff_add_card_inter b x
  rw [inter_comm b] at h
  have := card_sdiff_add_card_inter x b
  omega

theorem even_mask_twist (x b : Finset α) (hb : Even b.card) :
    g b.card * g (x ∆ b).card = g x.card * chi b x := by
  have h := xor_weight x b
  rw [Nat.even_iff] at hb
  have he : b.card / 2 + (x ∆ b).card / 2 + 2 * (x ∩ b).card =
      x.card / 2 + (x ∩ b).card + 2 * (b.card / 2) := by omega
  have hp := congrArg (fun k => (-1 : ℝ) ^ k) he
  simp only [pow_add, pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, mul_one] at hp
  rw [chi_comm]
  exact hp

lemma chi_xor (a b x : Finset α) : chi (a ∆ b) x = chi a x * chi b x := by
  have he : (a ∆ b) ∩ x = (a ∩ x) ∆ (b ∩ x) := by
    ext
    simp only [mem_inter, mem_symmDiff]
    tauto
  have h := congrArg (fun k => (-1 : ℝ) ^ k) (xor_weight (a ∩ x) (b ∩ x))
  simp only [pow_add, pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, mul_one] at h
  unfold chi
  rw [he]
  exact h

lemma chi_prod (S x : Finset α) :
    chi S x = ∏ i ∈ x, (if i ∈ S then (-1 : ℝ) else 1) := by
  rw [← prod_filter, filter_mem_eq_inter, prod_const, chi, inter_comm]

variable [Fintype α]

theorem walsh_orthogonality (a b : Finset α) :
    ∑ x, chi a x * chi b x = if a = b then (Fintype.card (Finset α) : ℝ) else 0 := by
  by_cases h : a = b
  · subst b
    simp [← sq, chi_sq]
  simp only [h, ↓reduceIte]
  simp_rw [← chi_xor, chi_prod]
  have hn : (a ∆ b).Nonempty := nonempty_iff_ne_empty.mpr (mt symmDiff_eq_empty.mp h)
  obtain ⟨i, hi⟩ := hn
  have hp := prod_add_one (f := fun j => if j ∈ a ∆ b then (-1 : ℝ) else 1) univ
  rw [powerset_univ] at hp
  rw [← hp]
  exact prod_eq_zero (mem_univ i) (by simp [hi])

end Cube

section Cancellation

open scoped Matrix.Norms.L2Operator
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Arbitrarily many disjoint Walsh blocks of order 2^|α|. -/
def blocks (α β : Type) [DecidableEq α] [DecidableEq β] :
    Matrix (β × Finset α) (β × Finset α) ℝ :=
  Matrix.of fun i j => if i.1 = j.1 then chi i.2 j.2 else 0

lemma blocks_support (i : β × Finset α) :
    #{j | blocks α β i j ≠ 0} = Fintype.card (Finset α) ∧
    #{j | blocks α β j i ≠ 0} = Fintype.card (Finset α) := by
  have hc (a b : Finset α) : chi a b ≠ 0 := by simp [chi]
  simp only [card_filter, Fintype.sum_prod_type]
  simp [blocks, hc]

theorem blocks_loads (α β : Type) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] :
    Loads (blocks α β) (Fintype.card (Finset α)) (Fintype.card (Finset α)) 1 := by
  refine ⟨fun i => (blocks_support i).1.le, fun i => (blocks_support i).2.le, ?_, zero_le_one⟩
  intro i j
  by_cases h : i.1 = j.1 <;> simp [blocks, h, chi]

lemma blocks_gram (α β : Type) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] :
    (blocks α β)ᴴ * blocks α β = (Fintype.card (Finset α) : ℝ) • (1 : Matrix _ _ ℝ) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.smul_apply, Matrix.one_apply]
  simp only [transpose_apply, blocks, of_apply, ite_mul, zero_mul, mul_ite, mul_zero,
    ← ite_and, smul_eq_mul, Prod.mk.injEq]
  by_cases h : i = j
  · subst j
    simp only [and_self, true_and, ↓reduceIte, ← Finset.ite_sum_zero, sum_ite_eq',
      mem_univ, mul_one]
    simp_rw [chi_comm _ a, chi_comm _ b, walsh_orthogonality]
  · simp [h, show ∀ k, ¬(k = j ∧ k = i) by grind]

theorem blocks_norm [Nonempty β] :
    opBound (blocks α β) = Real.sqrt (Fintype.card (Finset α)) := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (blocks α β)
  rw [blocks_gram, norm_smul, norm_one, Real.norm_of_nonneg (by positivity), mul_one] at h
  rw [opBound, h, Real.sqrt_mul_self (norm_nonneg _)]

theorem cancellation_gain [Nonempty α] [Nonempty β] {r : ℕ} (hr : 0 < r)
    (δ : ℝ) :
    Real.sqrt (Fintype.card (Finset α)) * opBound (blocks α β) =
        (Fintype.card (Finset α) : ℝ) * 1 ∧
    δ + Real.sqrt r * opBound (blocks α β) <
        δ + Real.sqrt r * ((Fintype.card (Finset α) : ℝ) * 1) := by
  rw [blocks_norm, Real.mul_self_sqrt (by positivity), mul_one]
  refine ⟨rfl, add_lt_add_right (mul_lt_mul_of_pos_left ?_ (by positivity)) _⟩
  have hs : (1 : ℝ) < Fintype.card (Finset α) := by
    rw [Fintype.card_finset, Nat.cast_pow, Nat.cast_ofNat]
    exact one_lt_pow₀ (by norm_num) Fintype.card_pos.ne'
  exact (Real.sqrt_lt (by positivity) (by positivity)).mpr (by nlinarith)

end Cancellation

section TwistRank

variable {ι κ : Type} [Fintype ι] [Fintype κ]

omit [Fintype ι] in
lemma rank_add (A B : Matrix ι κ ℝ) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [mulVecLin_add]
  refine (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans ?_
  exact (Nat.le_add_right _ _).trans_eq (Submodule.finrank_sup_add_finrank_inf_eq _ _)

/-- Grouping proportional residue rows improves the four-term expansion to two terms. -/
lemma g_add (a b : ℕ) : g (a + b) = g a * g (a % 2 + b) := by
  unfold g
  rw [← pow_add, show (a + b) / 2 = a / 2 + (a % 2 + b) / 2 by omega]

def twist (l : ι → ℕ) (q : κ → ℕ) (A : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j => g (l i + q j) * A i j

theorem twist_rank_two (l : ι → ℕ) (q : κ → ℕ) (A : Matrix ι κ ℝ) :
    (twist l q A).rank ≤ 2 * A.rank := by
  classical
  let T (b : ℕ) := diagonal (fun i => if l i % 2 = b then g (l i) else 0) *
    A * diagonal (fun j => g (b + q j))
  have ht (b : ℕ) : (T b).rank ≤ A.rank :=
    (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  have he : twist l q A = T 0 + T 1 := by
    ext i j
    rw [twist, of_apply, g_add]
    rcases (show l i % 2 = 0 ∨ l i % 2 = 1 by omega) with h | h <;>
      simp [T, Matrix.mul_diagonal, Matrix.diagonal_mul, h] <;> ring
  rw [he, two_mul]
  exact (rank_add _ _).trans (Nat.add_le_add (ht 0) (ht 1))

theorem twist_rank_four (l : ι → ℕ) (q : κ → ℕ) (A : Matrix ι κ ℝ) :
    (twist l q A).rank ≤ 4 * A.rank :=
  (twist_rank_two l q A).trans (Nat.mul_le_mul_right _ (by decide))

theorem twist_matrix_rank (l : ι → ℕ) (q : κ → ℕ) :
    (Matrix.of fun i j => g (l i + q j)).rank ≤ 2 := by
  have h := (twist_rank_two l q (vecMulVec (fun _ => 1) (fun _ => 1))).trans
    (Nat.mul_le_mul_left 2 (rank_vecMulVec_le _ _))
  simpa [twist, vecMulVec] using h

theorem untwist_rms (l : ι → ℕ) (q : κ → ℕ) (A B : Matrix ι κ ℝ) :
    rmsDist (twist l q A) B = rmsDist A (twist l q B) := by
  have e (i : ι) (j : κ) :
      ((twist l q A - B) i j) ^ 2 = ((A - twist l q B) i j) ^ 2 := by
    simp only [Matrix.sub_apply, twist, of_apply]
    linear_combination (A i j ^ 2 - B i j ^ 2) * g_sq (l i + q j)
  simp only [rmsDist, frobNorm, e]

end TwistRank

section Gates

def threshold (a : ℝ) : ℝ := if 0 ≤ a then 1 else -1

lemma threshold_mul {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    threshold (a * b) = threshold a * threshold b := by
  rcases lt_or_gt_of_ne ha with ha | ha <;> rcases lt_or_gt_of_ne hb with hb | hb <;>
    unfold threshold <;> split_ifs <;> nlinarith

lemma threshold_prod {ι : Type} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i, f i ≠ 0) :
    threshold (∏ i ∈ s, f i) = ∏ i ∈ s, threshold (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [threshold]
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, threshold_mul (hf i)
      (prod_ne_zero_iff.mpr fun j _ => hf j), ih]

lemma threshold_g (a : ℕ) : threshold (g a) = g a := by
  have h := g_sq a
  unfold threshold
  split <;> nlinarith

variable {α : Type} [DecidableEq α]

def literal (x : Finset α) (i : α) : ℝ := if i ∈ x then -1 else 1

lemma literal_unit (x : Finset α) (i : α) : |literal x i| = 1 := by
  unfold literal
  split <;> norm_num

variable [Fintype α]

def dot (b x : Finset α) : ℝ := ∑ i, literal b i * literal x i

lemma literal_total (x : Finset α) :
    ∑ i, literal x i = (Fintype.card α : ℝ) - 2 * x.card := by
  have h (i : α) : literal x i = 1 - 2 * (if i ∈ x then (1 : ℝ) else 0) := by
    by_cases hi : i ∈ x <;> norm_num [literal, hi]
  simp_rw [h, sum_sub_distrib, ← mul_sum]
  simp

theorem dot_weight (b x : Finset α) :
    dot b x = (Fintype.card α : ℝ) - 2 * (x ∆ b).card := by
  rw [← literal_total]
  apply sum_congr rfl
  intro i _
  by_cases hb : i ∈ b <;> by_cases hx : i ∈ x <;> simp [literal, mem_symmDiff, hb, hx]

/-- Jump j is the comparison for weight at least j + 1. -/
def gate (b x : Finset α) (j : ℕ) : ℝ :=
  if dot b x ≤ (Fintype.card α : ℝ) - 2 * (j + 1 : ℝ) then 1 else 0

lemma gate_eq (b x : Finset α) (j : ℕ) :
    gate b x j = if j < (x ∆ b).card then 1 else 0 := by
  rw [gate, dot_weight]
  have h : ((j : ℝ) + 1 ≤ (x ∆ b).card) ↔ j < (x ∆ b).card := by
    exact_mod_cast (show j + 1 ≤ (x ∆ b).card ↔ j < (x ∆ b).card from Iff.rfl)
  simp only [← h]
  split_ifs <;> linarith

def jumpScore (b x : Finset α) : ℝ :=
  1 + ∑ j ∈ range (Fintype.card α), (g (j+1) - g j) * gate b x j

theorem jump_score (b x : Finset α) : jumpScore b x = g (x ∆ b).card := by
  rw [jumpScore, ← sum_subset_zero_on_sdiff (f := fun j => g (j+1) - g j)
    (range_mono (card_le_univ (x ∆ b))) ?_ ?_, sum_range_sub]
  · simp [g]
  · intro j hj
    simp only [mem_sdiff, mem_range] at hj
    simp [gate_eq, hj.2]
  · intro j hj
    simp [gate_eq, mem_range.mp hj]

/-- A homogeneous sign comparison has values ±1. Its affine conversion uses half a jump. -/
def homogeneousGate (b x : Finset α) (z : ℝ) (j : ℕ) :=
  threshold (-2 * dot b x + (2 * (Fintype.card α : ℝ) - 4 * (j + 1 : ℝ) + 1) * z)

def constantGate (x : Finset α) (z : ℝ) :=
  threshold (2 * ∑ i, literal x i + (2 * (Fintype.card α : ℝ) + 1) * z)

def homogeneousScore (b x : Finset α) (z : ℝ) : ℝ :=
  constantGate x z + ∑ j ∈ range (Fintype.card α),
    ((g (j+1) - g j) / 2) * (homogeneousGate b x z j + constantGate x z)

lemma constant_gate (x : Finset α) {z : ℝ} (hz : z = 1 ∨ z = -1) :
    constantGate x z = z := by
  have hx : (x.card : ℝ) ≤ Fintype.card α := by exact_mod_cast card_le_univ x
  rw [constantGate, literal_total, threshold]
  rcases hz with rfl | rfl <;> split <;> first | rfl | linarith [(Nat.cast_nonneg (α := ℝ) x.card)]

lemma homogeneous_gate (b x y : Finset α) {z : ℝ} (j : ℕ)
    (hz : z = 1 ∨ z = -1) (hy : dot b x = z * dot b y) :
    homogeneousGate b x z j + z = 2 * z * gate b y j := by
  rw [homogeneousGate, threshold, hy, dot_weight, gate_eq]
  by_cases h : j < (y ∆ b).card
  · have hj : (j : ℝ) + 1 ≤ (y ∆ b).card := by exact_mod_cast Nat.succ_le_of_lt h
    rcases hz with rfl | rfl <;> simp only [h, ↓reduceIte] <;> split <;> linarith
  · have hj : ((y ∆ b).card : ℝ) ≤ j := by exact_mod_cast le_of_not_gt h
    rcases hz with rfl | rfl <;> simp only [h, ↓reduceIte] <;> split <;> linarith

theorem homogeneous_score (b x : Finset α) {z : ℝ} (hz : z = 1 ∨ z = -1) :
    homogeneousScore b x z = z * g ((if z = 1 then x else xᶜ) ∆ b).card := by
  let y := if z = 1 then x else xᶜ
  have hy : dot b x = z * dot b y := by
    rcases hz with rfl | rfl
    · simp [y]
    · simp only [y, neg_ne_self.mpr (one_ne_zero : (1 : ℝ) ≠ 0), ↓reduceIte, dot, mul_sum]
      apply sum_congr rfl
      intro i _
      by_cases h : i ∈ x <;> by_cases hi : i ∈ b <;> simp [literal, h, hi]
  change _ = z * g (y ∆ b).card
  rw [homogeneousScore, constant_gate x hz, ← jump_score, jumpScore, mul_add, mul_one, mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [homogeneous_gate b x y j hz hy]
  ring

/-- At distance two the doubled jump has the right sign and the wrong score. -/
theorem doubled_jump_witness (b x : Finset α) (h : (x ∆ b).card = 2) :
    let wrong := constantGate x 1 + ∑ j ∈ range (Fintype.card α),
      (g (j+1) - g j) * (homogeneousGate b x 1 j + constantGate x 1)
    homogeneousScore b x 1 = -1 ∧ wrong = -3 ∧
      threshold wrong = threshold (homogeneousScore b x 1) := by
  have good : homogeneousScore b x 1 = -1 := by
    rw [homogeneous_score b x (Or.inl rfl)]
    norm_num [h, g]
  have he (j : ℕ) : (g (j+1) - g j) * (homogeneousGate b x 1 j + constantGate x 1) =
      2 * (((g (j+1) - g j) / 2) * (homogeneousGate b x 1 j + constantGate x 1)) := by ring
  refine ⟨good, ?_⟩
  simp_rw [he, ← mul_sum]
  have hc := constant_gate x (z := 1) (Or.inl rfl)
  rw [homogeneousScore] at good ⊢
  have hw : constantGate x 1 + 2 * (∑ j ∈ range (Fintype.card α),
      ((g (j+1) - g j) / 2) * (homogeneousGate b x 1 j + constantGate x 1)) = -3 := by linarith
  rw [good, hw]
  norm_num [threshold]

variable {p k : ℕ}

def maj (p : ℕ) {ι : Type} (x : Finset ι) : ℝ := if x.card ≤ p then 1 else -1

abbrev Rows (α : Type) (k p : ℕ) := Fin k → Fin (2*p+1) → Finset α
abbrev Picks (k p : ℕ) := Fin k → Fin (2*p+1)

def features (L : Rows α k p) (x : Finset α) (t : Fin k) : Finset (Fin (2*p+1)) :=
  univ.filter fun j => chi (L t j) x = -1

def plain (L : Rows α k p) (x : Finset α) := ∏ t, maj p (features L x t)

def rawScore (L : Rows α k p) (x : Finset α) := ∏ t, ∑ j, chi (L t j) x

omit [Fintype α] in
lemma feature_sum (L : Rows α k p) (x : Finset α) (t : Fin k) :
    (∑ j, chi (L t j) x) = (2 * (p : ℝ) + 1) - 2 * (features L x t).card := by
  have he (j : Fin (2*p+1)) : chi (L t j) x = literal (features L x t) j := by
    simp only [literal, features, mem_filter, mem_univ, true_and]
    have h := sq_eq_one_iff.mp (chi_sq (L t j) x)
    rcases h with h | h <;> norm_num [h]
  simp_rw [he, literal_total, Fintype.card_fin]
  push_cast
  rfl

omit [Fintype α] in
lemma odd_margin (p a : ℕ) :
    (2 * (p : ℝ) + 1 - 2 * a ≠ 0) ∧
      threshold (2 * (p : ℝ) + 1 - 2 * a) = if a ≤ p then 1 else -1 := by
  by_cases h : a ≤ p
  · have ha : (a : ℝ) ≤ p := by exact_mod_cast h
    simp only [threshold, h, ↓reduceIte]
    split <;> constructor <;> first | rfl | linarith
  · have ha : (p : ℝ) + 1 ≤ a := by exact_mod_cast (show p + 1 ≤ a by omega)
    simp only [threshold, h, ↓reduceIte]
    split <;> constructor <;> first | rfl | linarith

omit [Fintype α] in
theorem raw_sign (L : Rows α k p) (x : Finset α) :
    rawScore L x ≠ 0 ∧ threshold (rawScore L x) = plain L x := by
  have hn (t : Fin k) : (∑ j, chi (L t j) x) ≠ 0 := by
    rw [feature_sum]; exact (odd_margin _ _).1
  refine ⟨prod_ne_zero_iff.mpr fun t _ => hn t, ?_⟩
  rw [rawScore, threshold_prod _ _ hn, plain]
  apply prod_congr rfl
  intro t _
  rw [feature_sum]
  exact (odd_margin _ _).2

omit [Fintype α] in
lemma combine_even (L : Rows α k p) (he : ∀ t j, Even (L t j).card)
    (a : Picks k p) (s : Finset (Fin k)) :
    ∃ b : Finset α, Even b.card ∧ ∀ x, chi b x = ∏ t ∈ s, chi (L t (a t)) x := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp [chi]⟩
  | @insert t s ht ih =>
    obtain ⟨b,hb,hx⟩ := ih
    refine ⟨L t (a t) ∆ b, ?_, fun x => ?_⟩
    · have h := xor_weight (L t (a t)) b
      have ha := he t (a t)
      rw [Nat.even_iff] at ha hb ⊢
      omega
    · rw [chi_xor, hx, prod_insert ht]

def Compiles (L : Rows α k p) (b : Picks k p → Finset α) : Prop :=
  ∀ a, Even (b a).card ∧ ∀ x, chi (b a) x = ∏ t, chi (L t (a t)) x

omit [Fintype α] in
theorem compile_even (L : Rows α k p) (he : ∀ t j, Even (L t j).card) :
    ∃ b, Compiles L b := by
  choose b hb hx using fun a => combine_even L he a univ
  exact ⟨b, fun a => ⟨hb a, hx a⟩⟩

def circuitScore (b : Picks k p → Finset α) (x : Finset α) : ℝ :=
  ∑ a, g (b a).card * jumpScore (b a) x

/-- Flatten all jumps into one affine top score. Each bottom comparison
reads the original data with coefficients certified by `literal_unit`. -/
theorem affine_top (b : Picks k p → Finset α) (x : Finset α) :
    circuitScore b x = (∑ a, g (b a).card) +
      ∑ a, ∑ j ∈ range (Fintype.card α),
        (g (b a).card * (g (j+1) - g j)) * gate (b a) x j := by
  simp only [circuitScore, jumpScore, mul_add, mul_one, mul_sum, sum_add_distrib, mul_assoc]

theorem depth_two_score {L : Rows α k p} {b : Picks k p → Finset α}
    (hc : Compiles L b) (x : Finset α) :
    circuitScore b x = g x.card * rawScore L x := by
  rw [circuitScore, rawScore, Fintype.prod_sum, mul_sum]
  exact sum_congr rfl fun a _ => by
    rw [jump_score, even_mask_twist _ _ (hc a).1, (hc a).2]

theorem homogeneous_depth_two_score {L : Rows α k p} {b : Picks k p → Finset α}
    (hc : Compiles L b) (x : Finset α) {z : ℝ} (hz : z = 1 ∨ z = -1) :
    (∑ a, g (b a).card * homogeneousScore (b a) x z) =
      z * (g (if z = 1 then x else xᶜ).card * rawScore L (if z = 1 then x else xᶜ)) := by
  rw [← depth_two_score hc, circuitScore, mul_sum]
  apply sum_congr rfl
  intro a _
  rw [homogeneous_score _ _ hz, jump_score]
  ring

theorem depth_two_sign {L : Rows α k p} {b : Picks k p → Finset α}
    (hc : Compiles L b) (x : Finset α) :
    threshold (circuitScore b x) = g x.card * plain L x := by
  rw [depth_two_score hc, threshold_mul (by simp [g]) (raw_sign L x).1, threshold_g,
    (raw_sign L x).2]

theorem homogeneous_sign {L : Rows α k p} {b : Picks k p → Finset α}
    (hc : Compiles L b) (x : Finset α) {z : ℝ} (hz : z = 1 ∨ z = -1) :
    threshold (∑ a, g (b a).card * homogeneousScore (b a) x z) =
      z * threshold (circuitScore b (if z = 1 then x else xᶜ)) := by
  let y := if z = 1 then x else xᶜ
  have hn : circuitScore b y ≠ 0 := by
    rw [depth_two_score hc]
    exact mul_ne_zero (by simp [g]) (raw_sign L y).1
  have hz' : z ≠ 0 := by rcases hz with rfl | rfl <;> norm_num
  have ht : threshold z = z := by rcases hz with rfl | rfl <;> norm_num [threshold]
  rw [homogeneous_depth_two_score hc _ hz, ← depth_two_score hc, threshold_mul hz' hn, ht]

theorem gate_count (n k p : ℕ) (h : (2*p+1)^k < n) :
    Fintype.card (Picks k p × Fin n) = n * (2*p+1)^k ∧
    Fintype.card (Picks k p × Fin n) < n^2 := by
  have he : Fintype.card (Picks k p × Fin n) = n * (2*p+1)^k := by
    simp [Picks, Nat.mul_comm]
  rw [he, sq]
  exact ⟨rfl, Nat.mul_lt_mul_of_pos_left h (by omega)⟩

theorem total_gate_count (n k p : ℕ) (h : (2*p+1)^k < n) :
    Fintype.card (Picks k p × Fin n) + 1 < n^2 := by
  rw [(gate_count n k p h).1, sq]
  have h₁ : 0 < (2*p+1)^k := by positivity
  have h₂ := Nat.mul_le_mul_left n (show (2*p+1)^k + 1 ≤ n from h)
  rw [Nat.mul_add, Nat.mul_one] at h₂
  omega

end Gates

section Tie

open Polynomial

variable {α : Type} [DecidableEq α] {U S : Finset α} {p l : ℕ}

/-- The generating polynomial of the signed counts on Hamming slices. -/
theorem slice_coeff (hs : S ⊆ U) (d : ℕ) :
    ∑ x ∈ U.powersetCard d, chi S x =
      (((1 - X) ^ S.card * (1 + X) ^ (U.card - S.card) : ℝ[X])).coeff d := by
  let f (i : α) := C (if i ∈ S then (-1 : ℝ) else 1) * X
  have he : (∏ i ∈ U, (f i + 1)) =
      ((1 - X) ^ S.card * (1 + X) ^ (U.card - S.card) : ℝ[X]) := by
    rw [← Finset.prod_sdiff hs, mul_comm]
    congr 1
    · apply prod_eq_pow_card
      intro i hi
      simp [f, hi, sub_eq_add_neg, add_comm]
    · rw [← card_sdiff_of_subset hs]
      apply prod_eq_pow_card
      intro i hi
      simp [f, (mem_sdiff.mp hi).2, add_comm]
  have hx (x : Finset α) : ∏ i ∈ x, f i = C (chi S x) * X ^ x.card := by
    rw [chi_prod, map_prod, ← Finset.prod_const, ← prod_mul_distrib]
  rw [← he, prod_add_one, finsetSum_coeff, powersetCard_eq_filter, sum_filter]
  apply sum_congr rfl
  intro x _
  rw [hx, coeff_C_mul_X_pow]
  split_ifs <;> grind

lemma balanced_coeff (p d : ℕ) :
    ((1 - X ^ 2 : ℝ[X]) ^ p).coeff d =
      ∑ t ∈ range (p+1), if d = 2*t then (-1 : ℝ)^t * p.choose t else 0 := by
  rw [show (1 - X ^ 2 : ℝ[X]) = (-1) * X ^ 2 + 1 by ring, add_pow, finsetSum_coeff]
  apply sum_congr rfl
  intro t _
  rw [one_pow, mul_one, mul_pow, ← pow_mul, mul_right_comm,
    ← C_eq_natCast, ← C_1, ← C_neg, ← C_pow, ← map_mul, coeff_C_mul_X_pow]

/-- Double count the rectangular character table (d-subsets against the tie slice). -/
theorem tie_double_count (hu : U.card = 2*p) (hs : S ⊆ U) :
    ((2*p).choose S.card : ℝ) * ∑ x ∈ U.powersetCard p, chi S x =
      ((2*p).choose p : ℝ) * ((1 - X ^ 2 : ℝ[X]) ^ p).coeff S.card := by
  calc
    _ = ∑ T ∈ U.powersetCard S.card, ∑ x ∈ U.powersetCard p, chi S x := by
      rw [sum_const, nsmul_eq_mul, card_powersetCard, hu]
    _ = ∑ T ∈ U.powersetCard S.card, ∑ x ∈ U.powersetCard p, chi T x := by
      apply sum_congr rfl
      intro T hT
      obtain ⟨ht, hc⟩ := mem_powersetCard.mp hT
      rw [slice_coeff hs, slice_coeff ht, hc]
    _ = ∑ _x ∈ U.powersetCard p, ((1 - X ^ 2 : ℝ[X]) ^ p).coeff S.card := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x hx
      obtain ⟨ht, hc⟩ := mem_powersetCard.mp hx
      simp_rw [chi_comm _ x]
      rw [slice_coeff ht, hc, hu, show 2*p-p = p by omega, ← mul_pow,
        show (1 - X : ℝ[X]) * (1 + X) = 1 - X ^ 2 by ring]
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_powersetCard, hu]

theorem tie_slice (hu : U.card = 2*p) (hs : S ⊆ U) (hl : S.card = 2*l) :
    ∑ x ∈ U.powersetCard p, chi S x =
      ((2*p).choose p : ℝ) * ((-1 : ℝ)^l * p.choose l) / (2*p).choose (2*l) := by
  have hle := card_le_card hs
  rw [hl, hu] at hle
  have h := tie_double_count hu hs
  rw [hl, balanced_coeff] at h
  simp only [Nat.mul_right_inj (by decide : 2 ≠ 0), sum_ite_eq, mem_range,
    show l < p + 1 by omega, ↓reduceIte] at h
  have hn : ((2*p).choose (2*l) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hle).ne'
  rw [eq_div_iff hn, mul_comm]
  exact h

variable [Fintype α]

def walsh (f : Finset α → ℝ) (S : Finset α) : ℝ :=
  (∑ x, f x * chi S x) / Fintype.card (Finset α)

def q (p : ℕ) : ℝ := ((2*p).choose p : ℝ) / 4^p

/-- Pair inputs differing on one included bit. Only ties on the other bits contribute. -/
theorem majority_derivative (hn : Fintype.card α = 2*p+1) {i : α} (hi : i ∈ S) :
    walsh (maj p) S =
      (∑ x ∈ (univ.erase i).powersetCard p, chi (S.erase i) x) / 4^p := by
  let U : Finset α := univ.erase i
  have hu : i ∉ U := notMem_erase _ _
  have e : (insert i U).powerset = univ := by simp [U]
  have hp : (∑ x, maj p x * chi S x) =
      2 * ∑ x ∈ U.powersetCard p, chi (S.erase i) x := by
    rw [← e, sum_powerset_insert hu, ← sum_add_distrib, powersetCard_eq_filter, sum_filter,
      mul_sum]
    apply sum_congr rfl
    intro x hx
    have hix : i ∉ x := fun h => hu (mem_powerset.mp hx h)
    have he : S ∩ x = S.erase i ∩ x := by
      ext j
      simp only [mem_inter, mem_erase]
      grind
    have hchi : chi S (insert i x) = -chi S x := by
      simp only [chi, insert_inter, hi, ↓reduceIte, card_insert_of_notMem (show i ∉ S ∩ x by simp [hix]), pow_succ]
      ring
    rw [hchi]
    have ht : chi S x = chi (S.erase i) x := by rw [chi, chi, he]
    rw [ht, maj, maj, card_insert_of_notMem hix]
    split_ifs <;> first | omega | ring
  rw [walsh, hp, Fintype.card_finset, hn, Nat.cast_pow, Nat.cast_ofNat, pow_succ, pow_mul]
  norm_num
  ring

theorem majority_walsh (hn : Fintype.card α = 2*p+1) (hl : S.card = 2*l+1) :
    walsh (maj p) S = (-1 : ℝ)^l * q p * p.choose l / (2*p).choose (2*l) := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
  rw [majority_derivative hn hi, tie_slice
    (show (univ.erase i).card = 2*p by simp [hn]) (erase_subset_erase i (subset_univ S))
    (show (S.erase i).card = 2*l by rw [card_erase_of_mem hi, hl, Nat.add_sub_cancel]), q]
  ring

theorem majority_even (hn : Fintype.card α = 2*p+1) (hl : Even S.card) :
    walsh (maj p) S = 0 := by
  have he (x : Finset α) : maj p xᶜ * chi S xᶜ = -(maj p x * chi S x) := by
    have hc : chi S xᶜ = chi S x := by
      have hh : xᶜ = univ ∆ x := by ext; simp [mem_symmDiff]
      rw [hh, chi_comm, chi_xor, chi_comm x]
      have hs : chi univ S = 1 := by simp [chi, hl.neg_one_pow]
      rw [hs, one_mul]
    rw [hc, maj, maj, card_compl, hn]
    split_ifs <;> first | omega | ring
  have h := Fintype.sum_equiv (show Finset α ≃ Finset α from
    ⟨(fun x => xᶜ), (fun x => xᶜ), compl_compl, compl_compl⟩)
    (fun x => -(maj p x * chi S x)) (fun x => maj p x * chi S x) (fun x => (he x).symm)
  rw [sum_neg_distrib] at h
  rw [walsh, show (∑ x, maj p x * chi S x) = 0 by linarith, zero_div]

end Tie

section Energy

variable {p k l : ℕ}

lemma central_identity (hl : l ≤ p) :
    (p.choose l : ℝ)^2 * (2*p).choose p =
      ((2*p).choose (2*l) : ℝ) * (2*l).choose l * (2*p-2*l).choose (p-l) := by
  rw [Nat.cast_choose ℝ hl, Nat.cast_choose ℝ (show p ≤ 2*p by omega),
    Nat.cast_choose ℝ (show 2*l ≤ 2*p by omega), Nat.cast_choose ℝ (show l ≤ 2*l by omega),
    Nat.cast_choose ℝ (show p-l ≤ 2*p-2*l by omega), show 2*p-p = p by omega,
    show 2*l-l = l by omega, show 2*p-2*l-(p-l) = p-l by omega]
  have hf (a : ℕ) : (a.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos a).ne'
  field_simp

def levelMass (p l : ℕ) : ℝ :=
  ((2*p+1 : ℕ) : ℝ) * q p ^ 2 * (2*l).choose l * (2*p-2*l).choose (p-l) /
    (((2*l+1 : ℕ) : ℝ) * (2*p).choose p)

lemma mass_algebra (hl : l ≤ p) :
    ((2*p+1).choose (2*l+1) : ℝ) *
      ((-1 : ℝ)^l * q p * p.choose l / (2*p).choose (2*l))^2 = levelMass p l := by
  have ha : ((2*p+1).choose (2*l+1) : ℝ) * ((2*l+1 : ℕ) : ℝ) =
      ((2*p+1 : ℕ) : ℝ) * (2*p).choose (2*l) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq (2*p) (2*l)).symm
  have hb := central_identity hl
  have hc : ((2*p).choose (2*l) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show 2*l ≤ 2*p by omega)).ne'
  have hd : ((2*p).choose p : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show p ≤ 2*p by omega)).ne'
  rw [div_pow, mul_pow, mul_pow, sign_sq, one_mul, levelMass]
  field_simp
  linear_combination
    (q p ^ 2 * (p.choose l : ℝ)^2 * (2*p).choose p) * ha +
    (((2*p+1 : ℕ) : ℝ) * q p ^ 2 * (2*p).choose (2*l)) * hb

abbrev Mask (p : ℕ) := Finset (Fin (2*p+1))

def coeff (p : ℕ) (S : Mask p) : ℝ := walsh (maj p) S

theorem majority_level_mass (hl : l ≤ p) :
    ∑ S ∈ (univ : Mask p).powersetCard (2*l+1), coeff p S ^ 2 = levelMass p l := by
  rw [← mass_algebra hl]
  have h := Fintype.card_fin (2*p+1)
  calc
    _ = ∑ _S ∈ (univ : Mask p).powersetCard (2*l+1),
        ((-1 : ℝ)^l * q p * p.choose l / (2*p).choose (2*l))^2 := by
      exact sum_congr rfl fun S hS => congrArg (· ^ 2)
        (majority_walsh h (mem_powersetCard.mp hS).2)
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_powersetCard, card_univ, h]

variable {α : Type} [Fintype α] [DecidableEq α]

theorem walsh_inversion (f : Finset α → ℝ) (x : Finset α) :
    ∑ S, walsh f S * chi S x = f x := by
  simp only [walsh, div_mul_eq_mul_div, ← Finset.sum_div, sum_mul]
  rw [sum_comm]
  simp_rw [mul_assoc, ← mul_sum, chi_comm _ x]
  have h (y : Finset α) : ∑ S, chi S y * chi x S =
      if y = x then (Fintype.card (Finset α) : ℝ) else 0 := by
    simp_rw [chi_comm _ y, walsh_orthogonality]
  simp_rw [h, mul_ite, mul_zero, Fintype.sum_ite_eq']
  exact mul_div_cancel_right₀ _ (by positivity)

theorem walsh_parseval (f : Finset α → ℝ) :
    ∑ S, walsh f S ^ 2 = (∑ x, f x ^ 2) / Fintype.card (Finset α) := by
  calc
    _ = ∑ S, walsh f S * ((∑ x, f x * chi S x) / Fintype.card (Finset α)) := by
      simp only [sq, walsh]
    _ = _ := by
      simp only [← mul_div_assoc, ← Finset.sum_div, mul_sum]
      rw [sum_comm]
      simp_rw [mul_left_comm (walsh f _) (f _), ← mul_sum, walsh_inversion, sq]

theorem majority_energy (p : ℕ) : ∑ S, coeff p S ^ 2 = 1 := by
  unfold coeff
  rw [walsh_parseval]
  have h (x : Mask p) : maj p x ^ 2 = 1 := by unfold maj; split <;> norm_num
  simp only [h, sum_const, card_univ, nsmul_eq_mul, mul_one]
  exact div_self (by positivity)

def qualifies (W : Finset ℕ) (S : Mask p) : Prop := ∃ l ∈ W, S.card = 2*l+1

instance (W : Finset ℕ) (S : Mask p) : Decidable (qualifies W S) := by
  unfold qualifies
  infer_instance

def windowMass (p : ℕ) (W : Finset ℕ) := ∑ l ∈ W, levelMass p l

theorem qualifying_energy {W : Finset ℕ} (hw : ∀ l ∈ W, l ≤ p) :
    ∑ S : Mask p, (if qualifies W S then coeff p S ^ 2 else 0) = windowMass p W := by
  have he (S : Mask p) : (if qualifies W S then coeff p S ^ 2 else 0) =
      ∑ l ∈ W, if S.card = 2*l+1 then coeff p S ^ 2 else 0 := by
    split
    · rename_i h
      obtain ⟨l,hl,he⟩ := h
      rw [sum_eq_single_of_mem l hl]
      · simp [he]
      · intro j _ hj
        simp [show S.card ≠ 2*j+1 by omega]
    · rename_i h
      exact (sum_eq_zero fun l hl => by simp [show S.card ≠ 2*l+1 from fun e => h ⟨l,hl,e⟩]).symm
  simp_rw [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro l hl
  rw [← majority_level_mass (hw l hl), powersetCard_eq_filter, powerset_univ, sum_filter]

lemma coeff_le_one (S : Mask p) : |coeff p S| ≤ 1 := by
  have h := single_le_sum (f := fun T => coeff p T ^ 2)
    (fun T _ => sq_nonneg _) (mem_univ S)
  rw [majority_energy] at h
  exact le_of_sq_le_sq (by simpa using h) zero_le_one

theorem qualifying_pointwise {W : Finset ℕ} {τ : ℝ} (ht : 0 ≤ τ)
    (hw : ∀ l ∈ W, 1 ≤ ((2*p+1).choose (2*l+1) : ℝ) * τ^2)
    {S : Mask p} (hs : qualifies W S) : |coeff p S| ≤ τ := by
  obtain ⟨l,hl,he⟩ := hs
  have hm := hw l hl
  have hn : 0 < ((2*p+1).choose (2*l+1) : ℝ) := by
    have h := card_le_univ S
    rw [he, Fintype.card_fin] at h
    exact_mod_cast Nat.choose_pos h
  have hf : (∑ T ∈ (univ : Mask p).powersetCard (2*l+1), coeff p T ^ 2) ≤ 1 := by
    rw [← majority_energy p]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have h (T : Mask p) (hT : T ∈ (univ : Mask p).powersetCard (2*l+1)) :
      coeff p T ^ 2 = coeff p S ^ 2 := by
    rw [coeff, coeff, majority_walsh (Fintype.card_fin _) (mem_powersetCard.mp hT).2,
      majority_walsh (Fintype.card_fin _) he]
  rw [sum_congr rfl h, sum_const, nsmul_eq_mul, card_powersetCard, card_univ,
    Fintype.card_fin] at hf
  exact le_of_sq_le_sq (by rw [sq_abs]; exact le_of_mul_le_mul_left (hf.trans hm) hn) ht

abbrev Freq (k p : ℕ) := Fin k → Mask p

def weight (a : Freq k p) := ∏ t, coeff p (a t)

def discarded (W : Finset ℕ) (a : Freq k p) :=
  ∏ t, if qualifies W (a t) then 0 else coeff p (a t)

theorem product_energy (k p : ℕ) : ∑ a : Freq k p, weight a ^ 2 = 1 := by
  simp only [weight, ← prod_pow]
  rw [← Fintype.prod_sum (fun _ : Fin k => fun S : Mask p => coeff p S ^ 2)]
  simp [majority_energy]

theorem discarded_energy (k : ℕ) {W : Finset ℕ} (hw : ∀ l ∈ W, l ≤ p) :
    ∑ a : Freq k p, discarded W a ^ 2 = (1 - windowMass p W) ^ k := by
  have h : (∑ S : Mask p, (if qualifies W S then 0 else coeff p S)^2) = 1 - windowMass p W := by
    rw [← majority_energy p, ← qualifying_energy hw, ← sum_sub_distrib]
    apply sum_congr rfl
    intro S _
    split <;> simp
  simp only [discarded, ← prod_pow]
  rw [← Fintype.prod_sum (fun _ : Fin k => fun S : Mask p =>
    (if qualifies W S then 0 else coeff p S)^2)]
  simp only [h, prod_const, card_univ, Fintype.card_fin]

theorem retained_bound {W : Finset ℕ} {τ : ℝ} (ht : 0 ≤ τ)
    (hw : ∀ l ∈ W, 1 ≤ ((2*p+1).choose (2*l+1) : ℝ) * τ^2) (a : Freq k p) :
    |weight a - discarded W a| ≤ τ := by
  by_cases h : ∃ t, qualifies W (a t)
  · obtain ⟨t,ht'⟩ := h
    have hd : discarded W a = 0 := prod_eq_zero (mem_univ t) (by simp [ht'])
    rw [hd, sub_zero, weight, Finset.abs_prod, ← mul_prod_erase _ _ (mem_univ t)]
    have hprod (s : Finset (Fin k)) : ∏ i ∈ s, |coeff p (a i)| ≤ 1 := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [prod_insert hi]
        exact (mul_le_of_le_one_right (abs_nonneg _) ih).trans (coeff_le_one _)
    exact (mul_le_of_le_one_right (abs_nonneg _) (hprod _)).trans
      (qualifying_pointwise ht hw ht')
  · push Not at h
    simp [discarded, weight, h, ht]

end Energy

section Analysis

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

abbrev Table (α β : Type) := Matrix (Finset α) (Finset β) ℝ

def analysis (A : Table α β) : Table α β :=
  Matrix.of fun i j => walsh (fun x => walsh (A x) j) i

def kernel (α : Type) [Fintype α] [DecidableEq α] : Table α α :=
  Matrix.of fun i x => chi i x / Fintype.card (Finset α)

lemma analysis_matrix (A : Table α β) : analysis A = kernel α * (A * (kernel β)ᵀ) := by
  ext i j
  simp only [analysis, kernel, walsh, of_apply, Matrix.mul_apply, transpose_apply,
    Finset.sum_div]
  apply sum_congr rfl
  intro x _
  simp_rw [← mul_div_assoc]
  ring

theorem analysis_rank (A : Table α β) : (analysis A).rank ≤ A.rank := by
  rw [analysis_matrix]
  exact (rank_mul_le_right _ _).trans (rank_mul_le_left _ _)

theorem analysis_rms (A B : Table α β) :
    frobNorm (analysis A - analysis B) = rmsDist A B := by
  have he : analysis A - analysis B = analysis (A - B) := by
    rw [analysis_matrix, analysis_matrix, analysis_matrix, Matrix.sub_mul, Matrix.mul_sub]
  rw [he, rmsDist, frobNorm, frobNorm, ← Real.sqrt_div (by positivity)]
  congr 1
  simp only [analysis, of_apply]
  rw [sum_comm]
  simp_rw [walsh_parseval, ← Finset.sum_div]
  rw [sum_comm]
  simp_rw [walsh_parseval, ← Finset.sum_div]
  ring

lemma analyze_synthesis (C : Table α β) :
    analysis (Matrix.of fun x y => ∑ i, ∑ j, C i j * chi i x * chi j y) = C := by
  have aux {γ : Type} [Fintype γ] [DecidableEq γ] (f : Finset γ → ℝ) (i : Finset γ) :
      walsh (fun x => ∑ a, f a * chi a x) i = f i := by
    unfold walsh
    simp_rw [sum_mul, mul_assoc]
    rw [sum_comm]
    simp_rw [← mul_sum, walsh_orthogonality, mul_ite, mul_zero, Fintype.sum_ite_eq']
    exact mul_div_cancel_right₀ _ (by positivity)
  have inner (x : Finset α) (j : Finset β) :
      walsh (fun y => ∑ i, ∑ t, C i t * chi i x * chi t y) j = ∑ i, C i j * chi i x := by
    have e (y : Finset β) : (∑ i, ∑ t, C i t * chi i x * chi t y) =
        ∑ t, (∑ i, C i t * chi i x) * chi t y := by
      rw [sum_comm]
      simp_rw [sum_mul]
    simp_rw [e]
    exact aux (fun t => ∑ i, C i t * chi i x) j
  ext i j
  change walsh (fun x => walsh (fun y => ∑ a, ∑ t, C a t * chi a x * chi t y) j) i = C i j
  simp_rw [inner]
  exact aux (fun a => C a j) i

end Analysis

section Placement

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]

def place (e : ν ↪ ι × κ) (c : ν → ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j => Function.extend e c 0 (i, j)

omit [Fintype ι] [Fintype κ] [Fintype ν] in
lemma place_at (e : ν ↪ ι × κ) (c : ν → ℝ) (a : ν) : place e c (e a).1 (e a).2 = c a :=
  e.injective.extend_apply c _ a

omit [Fintype ι] [Fintype κ] [Fintype ν] in
lemma place_off (e : ν ↪ ι × κ) (c : ν → ℝ) {i : ι} {j : κ} (h : (i,j) ∉ Set.range e) :
    place e c i j = 0 := Function.extend_apply' _ _ _ h

theorem place_sum (e : ν ↪ ι × κ) (c : ν → ℝ) (f : ι → κ → ℝ → ℝ)
    (hf : ∀ i j, f i j 0 = 0) :
    ∑ i, ∑ j, f i j (place e c i j) = ∑ a, f (e a).1 (e a).2 (c a) := by
  rw [← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_of_injective e e.injective _ _ ?_ ?_
  · rintro ⟨i,j⟩ h
    change f i j (place e c i j) = 0
    rw [place_off e c h, hf]
  · intro a
    simp only [place_at]

theorem place_norm (e : ν ↪ ι × κ) (c : ν → ℝ) :
    frobNorm (place e c) = Real.sqrt (∑ a, c a ^ 2) := by
  rw [frobNorm, place_sum e c (fun _ _ v => v^2) (by simp)]

omit [Fintype ι] [Fintype κ] [Fintype ν] in
lemma place_split (e : ν ↪ ι × κ) (c d : ν → ℝ) :
    place e c = place e d + place e (fun a => c a - d a) := by
  ext i j
  rw [Matrix.add_apply]
  by_cases h : (i,j) ∈ Set.range e
  · obtain ⟨a,ha⟩ := h
    have hi := congrArg Prod.fst ha
    have hj := congrArg Prod.snd ha
    change (e a).1 = i at hi
    change (e a).2 = j at hj
    rw [← hi, ← hj, place_at, place_at, place_at]
    ring
  · rw [place_off e _ h, place_off e _ h, place_off e _ h, add_zero]

variable [DecidableEq ι] [DecidableEq κ]

structure Fibers (e : ν ↪ ι × κ) (s : ℕ) : Prop where
  left : ∀ i, #{a | (e a).1 = i} ≤ s
  right : ∀ j, #{a | (e a).2 = j} ≤ s

theorem place_loads {e : ν ↪ ι × κ} {s : ℕ} (h : Fibers e s)
    {c : ν → ℝ} {τ : ℝ} (ht : 0 ≤ τ) (hc : ∀ a, |c a| ≤ τ) :
    Loads (place e c) s s τ := by
  have hs (i : ι) (j : κ) (hn : place e c i j ≠ 0) : (i,j) ∈ Set.range e := by
    by_contra h'
    exact hn (place_off e c h')
  refine ⟨?_, ?_, ?_, ht⟩
  · intro i
    refine le_trans ?_ (h.left i)
    refine le_trans (card_le_card ?_) (card_image_le (f := fun a => (e a).2))
    intro j hj
    obtain ⟨a, ha⟩ := hs i j (mem_filter.mp hj).2
    exact mem_image.mpr ⟨a, by simp [ha], by simp [ha]⟩
  · intro j
    refine le_trans ?_ (h.right j)
    refine le_trans (card_le_card ?_) (card_image_le (f := fun a => (e a).1))
    intro i hi
    obtain ⟨a, ha⟩ := hs i j (mem_filter.mp hi).2
    exact mem_image.mpr ⟨a, by simp [ha], by simp [ha]⟩
  · intro i j
    by_cases h' : place e c i j = 0
    · simpa only [h', abs_zero] using ht
    obtain ⟨a, ha⟩ := hs i j h'
    have hh := e.injective.extend_apply c (0 : ι × κ → ℝ) a
    rw [ha] at hh
    rw [place, of_apply, hh]
    exact hc a

end Placement

section Lift

variable {γ α β : Type} [DecidableEq γ] [DecidableEq α] [DecidableEq β] {k p : ℕ}

lemma xor_exists {ι : Type} (f : ι → Finset γ) (s : Finset ι) :
    ∃ b, ∀ x, chi b x = ∏ i ∈ s, chi (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, by simp [chi]⟩
  | @insert i s hi ih =>
    obtain ⟨b,hb⟩ := ih
    exact ⟨f i ∆ b, fun x => by rw [chi_xor, hb, prod_insert hi]⟩

def xorMasks {ι : Type} (f : ι → Finset γ) (s : Finset ι) :=
  Classical.choose (xor_exists f s)

lemma xorMasks_chi {ι : Type} (f : ι → Finset γ) (s : Finset ι) (x : Finset γ) :
    chi (xorMasks f s) x = ∏ i ∈ s, chi (f i) x :=
  Classical.choose_spec (xor_exists f s) x

def lifted (L : Rows γ k p) (a : Freq k p) :=
  xorMasks (fun t => xorMasks (L t) (a t)) univ

theorem lifted_character (L : Rows γ k p) (a : Freq k p) (x : Finset γ) :
    chi (lifted L a) x = ∏ t, chi (a t) (features L x t) := by
  rw [lifted, xorMasks_chi]
  apply prod_congr rfl
  intro t _
  rw [xorMasks_chi, chi_comm (a t), chi_prod]
  apply prod_congr rfl
  intro j _
  simp only [features, mem_filter, mem_univ, true_and]
  rcases sq_eq_one_iff.mp (chi_sq (L t j) x) with h | h <;> norm_num [h]

theorem plain_expansion (L : Rows γ k p) (x : Finset γ) :
    plain L x = ∑ a : Freq k p, weight a * chi (lifted L a) x := by
  have h (t : Fin k) : maj p (features L x t) =
      ∑ S : Mask p, coeff p S * chi S (features L x t) :=
    (walsh_inversion (maj p) _).symm
  rw [plain, prod_congr rfl (fun t _ => h t), Fintype.prod_sum]
  exact sum_congr rfl fun a _ => by rw [prod_mul_distrib, lifted_character, weight]

lemma split_character (b : Finset (α ⊕ β)) (x : Finset α) (y : Finset β) :
    chi b (x.disjSum y) = chi b.toLeft x * chi b.toRight y := by
  rw [chi_prod b, prod_disjSum, chi_prod, chi_prod]
  simp only [mem_toLeft, mem_toRight]

def location (L : Rows (α ⊕ β) k p) (a : Freq k p) :=
  ((lifted L a).toLeft, (lifted L a).toRight)

def plainTable (L : Rows (α ⊕ β) k p) : Table α β :=
  Matrix.of fun x y => plain L (x.disjSum y)

variable [Fintype α] [Fintype β]

theorem lifted_analysis (L : Rows (α ⊕ β) k p) (hi : Function.Injective (location L)) :
    analysis (plainTable L) = place ⟨location L, hi⟩ weight := by
  let e : Freq k p ↪ Finset α × Finset β := ⟨location L, hi⟩
  have h : plainTable L = Matrix.of fun x y => ∑ i, ∑ j,
      place e weight i j * chi i x * chi j y := by
    ext x y
    rw [plainTable, of_apply, plain_expansion, of_apply,
      place_sum e weight (fun i j v => v * chi i x * chi j y) (by simp)]
    exact sum_congr rfl fun a _ => by rw [split_character, ← mul_assoc]; rfl
  rw [h, analyze_synthesis]

def circuitTable (b : Picks k p → Finset (α ⊕ β)) : Table α β :=
  Matrix.of fun x y => threshold (circuitScore b (x.disjSum y))

theorem circuit_twist {L : Rows (α ⊕ β) k p} {b : Picks k p → Finset (α ⊕ β)}
    (hc : Compiles L b) :
    circuitTable b = twist Finset.card Finset.card (plainTable L) := by
  ext x y
  simp only [circuitTable, of_apply, depth_two_sign hc, card_disjSum, twist, plainTable]

end Lift

section Bias

variable {α β ν : Type} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β]
    {Δ : ℝ} {s : ℕ}

lemma dot_self (x : Finset α) : dot x x = Fintype.card α := by
  simp [dot_weight]

lemma dot_sum_nonneg (f : ν → Finset α) (E : Finset ν) :
    0 ≤ ∑ a ∈ E, ∑ b ∈ E, dot (f a) (f b) := by
  simp only [dot]
  rw [sum_comm_cycle]
  apply sum_nonneg
  intro i _
  simp_rw [← mul_sum, ← sum_mul]
  exact mul_self_nonneg _

/-- Unnormalized, one-sided pair bias. The two dot products add up to
the number of coordinates minus twice the distance of the two masks. -/
def PairBias (e : ν → Finset α × Finset β) (Δ : ℝ) : Prop :=
  ∀ a b, a ≠ b → dot (e a).1 (e b).1 + dot (e a).2 (e b).2 ≤ Δ

theorem bias_injective {e : ν → Finset α × Finset β} (hb : PairBias e Δ)
    (hd : Δ < (Fintype.card α : ℝ) + Fintype.card β) : Function.Injective e := by
  intro a b he
  by_contra h
  have := hb a b h
  rw [he, dot_self, dot_self] at this
  exact hd.not_ge this

/-- A common restriction contributes a square to the Gram sum.
The complementary coordinates contribute a nonnegative sum. -/
theorem fiber_bound {e : ν → Finset α × Finset β} (hb : PairBias e Δ)
    (E : Finset ν) (x : Finset α) (hx : ∀ a ∈ E, (e a).1 = x)
    (hd : Δ < Fintype.card α)
    (hs : (Fintype.card α : ℝ) + Fintype.card β - Δ ≤ s * ((Fintype.card α : ℝ) - Δ)) :
    E.card ≤ s := by
  classical
  let n : ℝ := Fintype.card α + (Fintype.card β : ℝ)
  let b : ℝ := E.card
  have lower : (Fintype.card α : ℝ) * b^2 ≤
      ∑ a ∈ E, ∑ c ∈ E, (dot (e a).1 (e c).1 + dot (e a).2 (e c).2) := by
    simp only [sum_add_distrib]
    refine le_add_of_le_of_nonneg ?_ (dot_sum_nonneg (fun a => (e a).2) E)
    have he : (∑ a ∈ E, ∑ c ∈ E, dot (e a).1 (e c).1) =
        ∑ _a ∈ E, ∑ _c ∈ E, (Fintype.card α : ℝ) := by
      refine sum_congr rfl fun a ha => sum_congr rfl fun c hc => ?_
      rw [hx a ha, hx c hc, dot_self]
    rw [he]
    simp only [sum_const, nsmul_eq_mul, b]
    exact le_of_eq (by ring)
  have upper (a : ν) (ha : a ∈ E) :
      (∑ c ∈ E, (dot (e a).1 (e c).1 + dot (e a).2 (e c).2)) ≤ n - Δ + b * Δ := by
    calc
      _ ≤ ∑ c ∈ E, ((if a = c then n - Δ else 0) + Δ) := by
        apply sum_le_sum
        intro c _
        by_cases h : a = c
        · simp [h, dot_self, n]
        · simpa [h] using hb a c h
      _ = _ := by rw [sum_add_distrib, sum_ite_eq_of_mem _ _ _ ha, sum_const, nsmul_eq_mul]
  have h := lower.trans (sum_le_sum upper)
  rw [sum_const, nsmul_eq_mul] at h
  change (Fintype.card α : ℝ) * b ^ 2 ≤ b * (n - Δ + b * Δ) at h
  by_cases h0 : E.card = 0
  · simp [h0]
  have hpos : 0 < b := by unfold b; exact_mod_cast Nat.pos_of_ne_zero h0
  have hcap : b * ((Fintype.card α : ℝ) - Δ) ≤ n - Δ := by
    apply le_of_mul_le_mul_left _ hpos
    nlinarith only [h]
  exact Nat.cast_le (α := ℝ) |>.mp (le_of_mul_le_mul_right (hcap.trans hs) (sub_pos.mpr hd))

variable [Fintype ν]

theorem simultaneous_loads {e : ν ↪ Finset α × Finset β} (hb : PairBias e Δ)
    (hl : Δ < Fintype.card α) (hr : Δ < Fintype.card β)
    (hs : (Fintype.card α : ℝ) + Fintype.card β - Δ ≤
      s * (min (Fintype.card α : ℝ) (Fintype.card β) - Δ)) : Fibers e s := by
  constructor
  · intro x
    exact fiber_bound hb _ x (fun _ h => (mem_filter.mp h).2) hl
      (hs.trans (mul_le_mul_of_nonneg_left (sub_le_sub (min_le_left _ _) le_rfl) (by positivity)))
  · intro x
    have he : PairBias (fun a => (e a).swap) Δ := by
      intro a b h
      simpa only [Prod.fst_swap, Prod.snd_swap, add_comm] using hb a b h
    refine fiber_bound he _ x (fun _ h => (mem_filter.mp h).2) hr ?_
    rw [add_comm]
    exact hs.trans (mul_le_mul_of_nonneg_left
      (sub_le_sub (min_le_right _ _) le_rfl) (by positivity))

end Bias

section Assembly

variable {α β : Type} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β]
    {k p s : ℕ} {L : Rows (α ⊕ β) k p} {b : Picks k p → Finset (α ⊕ β)}
    {W : Finset ℕ} {δ τ err Δ : ℝ}

/-- The split bias test is exactly the unsplit Hamming-distance test. -/
theorem location_dot (L : Rows (α ⊕ β) k p) (a c : Freq k p) :
    dot (location L a).1 (location L c).1 + dot (location L a).2 (location L c).2 =
      (Fintype.card (α ⊕ β) : ℝ) - 2 * (lifted L c ∆ lifted L a).card := by
  rw [← dot_weight]
  simp only [dot, location, Fintype.sum_sum_type, literal, mem_toLeft, mem_toRight]

def tailNorm (k p : ℕ) (W : Finset ℕ) := Real.sqrt ((1 - windowMass p W) ^ k)

def residual (e : Freq k p ↪ Finset α × Finset β) (W : Finset ℕ) :=
  place e (fun a => weight a - discarded W a)

theorem fourier_decomposition (hi : Function.Injective (location L))
    (hw : ∀ l ∈ W, l ≤ p) :
    let e : Freq k p ↪ Finset α × Finset β := ⟨location L, hi⟩
    analysis (plainTable L) = place e (discarded W) + residual e W ∧
    frobNorm (analysis (plainTable L)) = 1 ∧
    frobNorm (place e (discarded W)) = tailNorm k p W := by
  dsimp only
  rw [lifted_analysis _ hi, place_norm, place_norm, product_energy, discarded_energy k hw,
    Real.sqrt_one]
  exact ⟨place_split _ _ _, rfl, rfl⟩

/-- Keep the actual operator norm until the last step. All errors here are RMS errors. -/
theorem spectral_circuit_bound (hc : Compiles L b) (hi : Function.Injective (location L))
    (hw : ∀ l ∈ W, l ≤ p) (B : Table α β) :
    1 - tailNorm k p W - Real.sqrt (2 * (B.rank : ℝ)) *
      opBound (residual ⟨location L, hi⟩ W) ≤ rmsDist (circuitTable b) B := by
  let e : Freq k p ↪ Finset α × Finset β := ⟨location L, hi⟩
  obtain ⟨he, hu, hd⟩ := fourier_decomposition hi hw
  have h := spectral_error (place e (discarded W)) (residual e W)
    (analysis (twist Finset.card Finset.card B))
    ((analysis_rank _).trans (twist_rank_two _ _ _))
  rw [← he, hu, hd, analysis_rms, Nat.cast_mul, Nat.cast_ofNat] at h
  rw [circuit_twist hc, untwist_rms]
  exact h

/-- The factor two on the right is solely the cost of undoing the twist. -/
theorem circuit_rank (hc : Compiles L b) (hi : Function.Injective (location L))
    (hf : Fibers (⟨location L, hi⟩ : Freq k p ↪ Finset α × Finset β) s)
    (hw : ∀ l ∈ W, l ≤ p) (hd : tailNorm k p W ≤ δ)
    (hm : ∀ l ∈ W, 1 ≤ ((2*p+1).choose (2*l+1) : ℝ) * τ^2)
    (ht : 0 ≤ τ) (hs : 0 < s * τ) (hg : err + δ ≤ 1)
    (B : Table α β) (he : rmsDist (circuitTable b) B ≤ err) :
    (1 - err - δ)^2 / (s * τ)^2 ≤ 2 * (B.rank : ℝ) := by
  have hl := place_loads hf ht (retained_bound ht hm)
  have hop : opBound (residual ⟨location L, hi⟩ W) ≤ s * τ := opBound_load hl
  have hb := (spectral_circuit_bound hc hi hw B).trans he
  rw [← div_pow, ← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_mul]
  apply invert_capture hs (by linarith)
  rw [Nat.cast_mul, Nat.cast_ofNat]
  linarith [mul_le_mul_of_nonneg_left hop (Real.sqrt_nonneg (2 * (B.rank : ℝ)))]

/-- A finite depth-two lower bound. The bias premise only concerns distances
between lifted words. The two split sizes enter through their minimum. -/
theorem master_approximate_rank
    (heven : ∀ t j, Even (L t j).card)
    (hb : ∀ a c, a ≠ c → (Fintype.card (α ⊕ β) : ℝ) -
      2 * (lifted L c ∆ lifted L a).card ≤ Δ)
    (hside : Δ < min (Fintype.card α : ℝ) (Fintype.card β))
    (hload : (Fintype.card α : ℝ) + Fintype.card β - Δ ≤
      s * (min (Fintype.card α : ℝ) (Fintype.card β) - Δ))
    (hsize : (2*p+1)^k < Fintype.card (α ⊕ β))
    (hw : ∀ l ∈ W, l ≤ p) (hd : tailNorm k p W ≤ δ)
    (hm : ∀ l ∈ W, 1 ≤ ((2*p+1).choose (2*l+1) : ℝ) * τ^2)
    (ht : 0 ≤ τ) (hs : 0 < s * τ) (hg : err + δ ≤ 1) :
    ∃ masks : Picks k p → Finset (α ⊕ β),
      Compiles L masks ∧
      Fintype.card (Picks k p × (α ⊕ β)) + 1 < Fintype.card (α ⊕ β)^2 ∧
      (∀ x, circuitScore masks x = g x.card * rawScore L x) ∧
      ∀ B : Table α β, rmsDist (circuitTable masks) B ≤ err →
        (1 - err - δ)^2 / (s * τ)^2 ≤ 2 * (B.rank : ℝ) := by
  obtain ⟨masks, hc⟩ := compile_even L heven
  refine ⟨masks, hc, ?_, depth_two_score hc, ?_⟩
  · have h := total_gate_count _ _ _ hsize
    simpa only [Fintype.card_prod, Fintype.card_fin] using h
  have hb' : PairBias (location L) Δ := by
    intro a c h
    rw [location_dot]
    exact hb a c h
  obtain ⟨hl,hr⟩ := lt_min_iff.mp hside
  have hi := bias_injective hb' (hl.trans_le (le_add_of_nonneg_right (by positivity)))
  exact circuit_rank hc hi (simultaneous_loads hb' hl hr hload) hw hd hm ht hs hg

end Assembly

end RhoFloor.Round62L.Lane58W

