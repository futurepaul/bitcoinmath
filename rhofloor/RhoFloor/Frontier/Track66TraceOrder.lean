module

public import RhoFloor.Frontier.Track66RankTwo
@[expose] public section
namespace RhoFloor.Track66
open Matrix Finset
open scoped Matrix
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {D A B : Mat ι}

def pivot (D : Mat ι) (i : ι) := (D i i)⁻¹ • vecMulVec (D.col i) (D.col i)

private theorem residual_psd (hd : D.PosSemidef) (i : ι) (hi : 0 < D i i) :
    (D - pivot D i).PosSemidef := by
  have hm : (vecMulVec (D.col i) (D.col i)).IsHermitian := by
    simpa using (posSemidef_vecMulVec_self_star (D.col i)).1
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨hd.1.sub (hm.smul (star_trivial _)),fun x => ?_⟩
  let e : Vec ι := Pi.single i 1
  have he : D *ᵥ e = D.col i := mulVec_single_one _ _
  have ha : e ⬝ᵥ D *ᵥ x = x ⬝ᵥ D.col i := by rw [hd.1.isSymm.dotProduct_mulVec_comm,he]
  have hb : e ⬝ᵥ D.col i = D i i := single_one_dotProduct _ _
  have ht := qnn hd ((D i i) • x - (x ⬝ᵥ D.col i) • e)
  simp only [mulVec_sub, mulVec_smul, he, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, ha, hb] at ht
  rw [star_trivial, sub_mulVec, dotProduct_sub, pivot, smul_mulVec, vecMulVec_mulVec,
    op_smul_eq_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_comm _ x]
  field_simp
  apply le_of_mul_le_mul_left _ hi
  linarith only [ht]

omit [DecidableEq ι] in
theorem pivot_trace (D A : Mat ι) (i : ι) :
    (pivot D i * A).trace = (D i i)⁻¹ * (D.col i ⬝ᵥ A *ᵥ D.col i) := by
  rw [trace_mul_comm, pivot, mul_smul_comm, trace_smul, smul_eq_mul, mul_vecMulVec,
    trace_vecMulVec, dotProduct_comm]

/-- Rational elimination allows testing a weighted trace on vectors, even when the
    matrix inside the trace is not symmetric. -/
theorem weighted_nonneg (hd : D.PosSemidef) (ha : ∀ x, 0 ≤ x ⬝ᵥ A *ᵥ x) :
    0 ≤ (D*A).trace := by
  suffices hs : ∀ F : Finset ι, ∀ M : Mat ι, M.PosSemidef →
      (∀ i, i ∉ F → M.col i = 0) → 0 ≤ (M*A).trace by
    exact hs univ D hd (by simp)
  intro F
  induction F using Finset.induction_on with
  | empty =>
    intro M _ hz
    have he : M = 0 := by ext i j; exact congrFun (hz j (by simp)) i
    simp [he]
  | @insert i F hi ih =>
    intro M hm hz
    rcases (show 0 ≤ M i i from hm.diag_nonneg).eq_or_lt with he|hp
    · apply ih M hm
      intro j hj
      by_cases hji : j = i
      · subst j
        rw [← mulVec_single_one, ← hm.dotProduct_mulVec_zero_iff, star_trivial, mulVec_single_one,
          single_one_dotProduct]
        exact he.symm
      exact hz j (by simp [hji,hj])
    have hr : ∀ j, j ∉ F → (M - pivot M i).col j = 0 := by
      intro j hj
      funext k
      change M k j - (M i i)⁻¹ * (M k i * M j i) = 0
      by_cases hji : j = i
      · subst j
        field_simp
        ring
      have hh (l) : M l j = 0 := congrFun (hz j (by simp [hj,hji])) l
      rw [show M j i = M i j by simpa using hm.1.apply i j, hh, hh, mul_zero, mul_zero, sub_zero]
    have ht := ih _ (residual_psd hm i hp) hr
    rw [sub_mul, trace_sub, pivot_trace] at ht
    exact (mul_nonneg (inv_nonneg.mpr hp.le) (ha _)).trans (sub_nonneg.mp ht)

theorem weighted_mono (hd : D.PosSemidef) (ha : ∀ x, x ⬝ᵥ A *ᵥ x ≤ x ⬝ᵥ B *ᵥ x) :
    (D*A).trace ≤ (D*B).trace := by
  rw [← sub_nonneg, ← trace_sub, ← mul_sub]
  exact weighted_nonneg hd (fun x => by rw [sub_mulVec,dotProduct_sub]; exact sub_nonneg.mpr (ha x))

theorem weighted_pos [Nonempty ι] (hd : D.PosDef) (ha : A.PosDef) :
    0 < (D*A).trace := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hp : 0 < D i i := hd.diag_pos
  have hn : D.col i ≠ 0 := fun h => hp.ne' (congrFun h i)
  have ht := weighted_nonneg (residual_psd hd.posSemidef i hp) (qnn ha.posSemidef)
  rw [sub_mul, trace_sub, pivot_trace] at ht
  exact (mul_pos (inv_pos.mpr hp) (qpos ha hn)).trans_le (sub_nonneg.mp ht)
