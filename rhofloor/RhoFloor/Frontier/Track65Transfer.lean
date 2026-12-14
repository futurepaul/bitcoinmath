module
public import RhoFloor.Frontier.Track65Overlap

@[expose] public section
namespace RhoFloor.Track65
open AlmanSuperlogRigidityFloor RangeAvoidanceDeepFloor Matrix Finset
noncomputable section
variable {B N r : ℕ}

lemma threshold (hb : 127 ≤ B) (hr : testRank B (lowerScale B) ≤ r)
    (hr' : r ≤ testRank B (upperScale B)) :
    ∃ t, lowerScale B ≤ t ∧ t ≤ upperScale B ∧ r ≤ testRank B t ∧ B*2^t ≤ 8*r := by
  obtain ⟨hl,hu,_⟩ := scale_spec hb
  have hex : ∃ t, lowerScale B ≤ t ∧ r ≤ testRank B t := ⟨_,by omega,hr'⟩
  let t := Nat.find hex
  obtain ⟨h1,h2⟩ := Nat.find_spec hex
  change lowerScale B ≤ t at h1
  refine ⟨t,h1,Nat.find_min' hex ⟨by omega,hr'⟩,h2,?_⟩
  rcases h1.eq_or_lt with h|h
  · rw [← h,← rank_scale hl]; omega
  have h3 : testRank B (t-1) < r := lt_of_not_ge fun h' =>
    Nat.find_min hex (show t-1 < t by omega) ⟨by omega,h'⟩
  rw [show 2^t = 2^(t-1)*2 by rw [← pow_succ,Nat.sub_add_cancel (by omega)],
    ← mul_assoc,← rank_scale (by omega : 2 ≤ t-1)]
  omega

lemma margin (hb : 127 ≤ B) (hn : 2^B ≤ N) {t : ℕ} (ht : t ≤ upperScale B) :
    (1024:ℝ)*2^t ≤ B*(N:ℝ) := by
  exact_mod_cast (calc
    (1024:ℕ)*2^t = 2^(10+t) := by rw [pow_add]; rfl
    _ ≤ 2^B := Nat.pow_le_pow_right (by decide) (by unfold upperScale at ht; omega)
    _ ≤ N := hn
    _ ≤ B*N := Nat.le_mul_of_pos_left _ (by omega))

theorem overlap_box {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι (ZMod 2))
    (hb : 127 ≤ B) (hn : 2^B ≤ N) (hc : Fintype.card ι = N)
    (hov : SmallOverlap A B) (hr : testRank B (lowerScale B) ≤ r)
    (hr' : r ≤ testRank B (upperScale B)) (d : ℕ) (hd : matrixRigidity A r ≤ d + N) :
    (1/32:ℝ)^2 * N^2 * B^2 ≤ (r:ℝ) * d := by
  obtain ⟨t,hl,hu,h1,h2⟩ := threshold hb hr hr'
  have hx := scale_rigidity A hb (by rwa [hc]) hov t hl hu h1
  rw [hc] at hx
  have hs : delta B (2^t) * (N:ℝ)^2 < (d:ℝ) + N := hx.trans_le (by exact_mod_cast hd)
  unfold delta at hs
  push_cast at hs
  field_simp at hs
  have h3 : (B:ℝ)*2^t ≤ 8*r := by exact_mod_cast h2
  have h4 := mul_le_mul_of_nonneg_right (margin hb hn hu) (Nat.cast_nonneg N)
  have hl' : (B:ℝ)*N^2 ≤ 128*2^t*d := by
    nlinarith [mul_le_mul_of_nonneg_left h4 (by norm_num : (0:ℝ) ≤ 1)]
  linarith [mul_le_mul_of_nonneg_left hl' (Nat.cast_nonneg B),
    mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg d)]

theorem epsBiased2m_compositeN_plu_lb (hb : 128 ≤ B) (hn : 2^B ≤ N)
    (A : BinarySquare N) (hov : SmallOverlap A B) :
    ∃ E, Leading (A + Matrix.diagonal E) ∧
    ∀ (P Q : Equiv.Perm (Fin N)) (L U : BinarySquare N),
      L * U = (A + Matrix.diagonal E).submatrix P Q →
      (N:ℝ)*B^2/150 < (matNnz L:ℝ) + matNnz U - 2*N := by
  obtain ⟨E,he,_⟩ := greedyDiagInvert_exists_unique A
  refine ⟨E,he,fun P Q L U h => singleBox_plu_gt_150 hb hn _ P Q L U h ?_⟩
  intro r hr hr'
  apply overlap_box A (by omega : 127 ≤ B) hn (Fintype.card_fin _) hov hr hr'
  have := rigidity_add_diag_ge_sub_N A E r
  omega

lemma paley_overlap {p : ℕ} [Fact p.Prime] (hb : 127 ≤ B) (hp : 2^B ≤ p) :
    SmallOverlap (legendreHankelF2 p) B := by
  let P : ZMod p → Polynomial (ZMod p) := fun y => Polynomial.X + Polynomial.C y
  have mon : ∀ y, (P y).Monic := Polynomial.monic_X_add_C
  have deg : ∀ y, (P y).natDegree = 1 := Polynomial.natDegree_X_add_C
  have irr : ∀ y, Irreducible (P y) := fun y => Polynomial.irreducible_of_degree_eq_one (by
    rw [Polynomial.degree_eq_natDegree (mon y).ne_zero,deg y]; rfl)
  have inj : Function.Injective P := fun _ _ e => by
    simpa [P] using congrArg (fun f : Polynomial (ZMod p) => f.coeff 0) e
  have hp3 : 3 ≤ p := le_trans (by decide : 3 ≤ 2^2)
    ((Nat.pow_le_pow_right (by decide) (by omega : 2 ≤ B)).trans hp)
  intro t _ hu S T hs ht hne
  have hw : 2*1*2^t ≤ 2^(B/3) := by
    rw [mul_one,mul_comm,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by unfold upperScale at hu; omega)
  have h : (2*1*2^t)^2 ≤ p := by
    apply (Nat.pow_le_pow_left hw 2).trans
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans hp
  apply (polyLegendreMatrix_overlap_le hp3 P 1 le_rfl mon deg irr inj h hs ht hne).trans
  rw [ZMod.card]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hw) (by positivity)

theorem paley_singleBox_plu_lb {p : ℕ} [Fact p.Prime] (hb : 128 ≤ B) (hp : 2^B ≤ p)
    (e : Fin p ≃ ZMod p) (P Q : Equiv.Perm (Fin p)) (L U : BinarySquare p)
    (h : L * U = ((legendreHankelF2 p).submatrix e e).submatrix P Q) :
    (p:ℝ)*B^2/150 < (matNnz L:ℝ) + matNnz U - 2*p := by
  apply singleBox_plu_gt_150 hb hp _ P Q L U h
  intro r hr hr'
  rw [matrixRigidity_submatrix_equiv]
  exact overlap_box _ (by omega : 127 ≤ B) hp (ZMod.card p) (paley_overlap (by omega : 127 ≤ B) hp) hr hr' _ (by omega)

end
end RhoFloor.Track65
