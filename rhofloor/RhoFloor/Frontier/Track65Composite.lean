module
public import RhoFloor.Frontier.Track65Sweeps
public import Mathlib.NumberTheory.Bertrand

@[expose] public section
namespace RhoFloor.Track65
open Finset Matrix AlmanSuperlogRigidityFloor RangeAvoidanceDeepFloor
noncomputable section
variable {B n p : ℕ}

def ParityBias (A : BinarySquare n) (m : ℕ) (ε : ℝ) : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty → S.card ≤ 2*m →
    |(∑ x, zmod2SignR (∑ y ∈ S, A x y)) / (n:ℝ)| ≤ ε

theorem overlap_of_bias (A : BinarySquare n) {ε : ℝ} (hn : 0 < n)
    (h : ParityBias A (2^upperScale B) ε)
    (he : ε ≤ 2^(B/3) / Real.sqrt (n:ℝ)) : SmallOverlap A B := by
  have : NeZero n := ⟨hn.ne'⟩
  intro t _ hu S T hs ht hne
  rw [cInner_encF2,Fintype.card_fin,Complex.norm_real,Real.norm_eq_abs]
  simp_rw [mulVec_subsetVec,sum_subset_add_zmod2]
  refine (h _ ?_ ?_).trans he
  · exact nonempty_iff_ne_empty.mpr (fun e => hne (symmDiff_eq_bot.mp e))
  · rw [Finset.symmDiff_def]
    refine (card_union_le ..).trans ((Nat.add_le_add
      (card_le_card sdiff_subset) (card_le_card sdiff_subset)).trans ?_)
    rw [hs,ht,← two_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hu)

theorem bias_powerTwo_twoSweep (hb : 128 ≤ B) (A : BinarySquare (2^B)) {ε : ℝ}
    (h : ParityBias A (2^upperScale B) ε) (he : ε ≤ 2^(B/3) / Real.sqrt (2^B:ℝ)) :
    ∃ E, Leading (A + Matrix.diagonal E) ∧
    ∀ (P Q : Equiv.Perm (Fin (2^B))) (S T : Sweep (2^B)),
      S.matrix * T.matrix = (A + Matrix.diagonal E).submatrix P Q →
      ((2:ℝ)^B)*B^2/150 < (S.edges.card:ℝ)+T.edges.card := by
  simpa using composite_twoSweep_lb hb le_rfl A
    (overlap_of_bias A (by positivity) h (by simpa using he))

lemma rigidity_corner (A : BinarySquare n) (ι : Fin p ↪ Fin n) (r : ℕ) :
    matrixRigidity (A.submatrix ι ι) r ≤ matrixRigidity A r := by
  classical
  let _ : DecidableEq (ZMod 2) := Classical.decEq _
  have hf := (matrixRigidity_gt_iff A r (matrixRigidity A r)).not.mp (lt_irrefl _)
  push Not at hf
  obtain ⟨L,hl,he⟩ := hf
  apply (matrixRigidity_le_of_rank_le ((rank_submatrix_le L ι ι).trans hl)).trans
  apply le_trans _ he
  unfold matHammingDist
  exact card_le_card_of_injOn (Prod.map ι ι)
    (fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩)
    (Function.Injective.injOn (Function.Injective.prodMap ι.injective ι.injective))

def FillBound (B : ℕ) (A : BinarySquare n) :=
  ∀ (P Q : Equiv.Perm (Fin n)) (L U : BinarySquare n), L * U = A.submatrix P Q →
    (n:ℝ)*B^2/400 < (matNnz L:ℝ) + matNnz U - 2*n

lemma corner_bound [Fact p.Prime] (hb : 127 ≤ B) (hn : 2^(B+1) ≤ n)
    (A : BinarySquare n) (ι : Fin p ↪ Fin n) (hp : 2^B ≤ p) (hs : n ≤ 2*p)
    (e : Fin p ≃ ZMod p) (h : A.submatrix ι ι = (legendreHankelF2 p).submatrix e e) (E : Fin n → ZMod 2) :
    FillBound (B+1) (A + Matrix.diagonal E) := by
  intro P Q L U hlu
  let l := testRank B (lowerScale B)
  let u := testRank B (upperScale B)
  let K := upperScale B-lowerScale B-1
  have hw : validScaleWindow n B l u (1/64) K := by
    obtain ⟨a,b,c,d,x,hx,h1,h2⟩ := box_window hb (show 2^B ≤ n/2 by rw [pow_succ] at hn; omega)
    have hn' : 0 < n/2 := by
      rw [pow_succ] at hn
      have : 0 < 2^B := by positivity
      omega
    have h0 : (0:ℝ) < (n/2:ℕ) := by positivity
    -- Scale the continuous dyadic window by n/(2 floor(n/2)).
    refine ⟨a,b,c,d,x*((n:ℝ)/(2*(n/2:ℕ))),?_,?_,?_⟩
    · exact one_le_mul_of_one_le_of_one_le hx ((one_le_div (by positivity)).mpr (by
        exact_mod_cast (show 2*(n/2) ≤ n by omega)))
    · unfold u
      have hu : 0 < testRank B (upperScale B) := by unfold testRank; positivity
      field_simp at h1 ⊢
      linarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)]
    · unfold l K
      field_simp at h2 ⊢
      linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n)]
  have hr (r : ℕ) (hl : l ≤ r) (hu : r ≤ u) :
      (1/64:ℝ)^2*n^2*B^2 ≤ (r:ℝ)*matrixRigidity (A + Matrix.diagonal E) r := by
    have hd : matrixRigidity (A.submatrix ι ι) r ≤ matrixRigidity (A + Matrix.diagonal E) r + p := by
      have hd := rigidity_add_diag_ge_sub_N (A.submatrix ι ι) (E ∘ ι) r
      have he : (A + Matrix.diagonal E).submatrix ι ι =
          A.submatrix ι ι + Matrix.diagonal (E ∘ ι) := by
        ext i j; simp [Matrix.diagonal_apply,ι.injective.eq_iff]
      have hc := rigidity_corner (A + Matrix.diagonal E) ι r
      rw [he] at hc
      omega
    rw [h,matrixRigidity_submatrix_equiv] at hd
    refine le_trans ?_ (overlap_box _ hb hp (ZMod.card p) (paley_overlap hb hp) hl hu _ hd)
    have hn' : (n:ℝ) ≤ 2*p := by exact_mod_cast hs
    linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hn' 2)
      (by positivity : (0:ℝ) ≤ (B:ℝ)^2)]
  have hz := singleBox_dyadic_twoSweepCnot_lb _ P Q L U hlu (by norm_num) le_rfl hr hw
  have hv : (B:ℝ) ≤ 4*K+10 := by
    exact_mod_cast (show B ≤ 4*K+10 by unfold K upperScale lowerScale; omega)
  have hc : (127:ℝ) ≤ B := by exact_mod_cast hb
  have ha : ((B:ℝ)+1)^2/400 + 2 ≤ 1/64*K*B := by
    nlinarith [mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg B)]
  rw [Nat.cast_succ]
  linarith [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg n)]

theorem all_sizes_singleBox (hb : 128 ≤ B) (hn : 2^B ≤ n) :
    ∃ A : BinarySquare n, Leading A ∧ FillBound B A ∧
      ∀ (P Q : Equiv.Perm (Fin n)) (S T : Sweep n), S.matrix * T.matrix = A.submatrix P Q →
        (n:ℝ)*B^2/400 < (S.edges.card:ℝ) + T.edges.card := by
  have hn' : 2^(B-1+1) ≤ n := by rwa [Nat.sub_add_cancel (by omega)]
  rw [pow_succ] at hn'
  obtain ⟨p,hp,h1,h2⟩ := Nat.exists_prime_lt_and_le_two_mul (n/2)
    (by
      have : 0 < 2^(B-1) := by positivity
      omega)
  have : Fact p.Prime := ⟨hp⟩
  let ι : Fin p ↪ Fin n := Fin.castLEEmb (by omega)
  let e : Fin p ≃ ZMod p := Fintype.equivOfCardEq (by simp [ZMod.card])
  let f : Fin n → ZMod p := fun i => ((i.val : ℕ) : ZMod p)
  let g : Fin n → ZMod p := fun i => if h : i.val < p then e ⟨i.val,h⟩ else f i
  let A := (legendreHankelF2 p).submatrix g g
  have he : A.submatrix ι ι = (legendreHankelF2 p).submatrix e e := by
    ext i j; simp [A,g,ι]
  obtain ⟨E,hE,_⟩ := greedyDiagInvert_exists_unique A
  have hh := corner_bound (B := B-1) (by omega) (by rwa [Nat.sub_add_cancel (by omega)])
    A ι (by omega) (by omega) e he E
  rw [Nat.sub_add_cancel (by omega)] at hh
  refine ⟨_,hE,hh,fun P Q S T h => ?_⟩
  have hw (U : Sweep n) : (matNnz U.matrix:ℝ) ≤ n + (U.edges.card:ℝ) := by exact_mod_cast U.fill
  linarith [hh P Q _ _ h,hw S,hw T]

end
end RhoFloor.Track65
