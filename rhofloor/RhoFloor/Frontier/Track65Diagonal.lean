module
public import RhoFloor.Frontier.Track60Depth2DyadicAndSubspaceWalls
public import RhoFloor.Frontier.Track59Depth2LinearViaWeil

@[expose] public section
namespace RhoFloor.Track65
open AlmanSuperlogRigidityFloor Matrix Finset
noncomputable section

abbrev BinarySquare (n : ℕ) := Matrix (Fin n) (Fin n) (ZMod 2)
variable {n : ℕ}

def Leading (A : BinarySquare n) :=
  ∀ k : ℕ, ∀ h : k ≤ n, (A.submatrix (Fin.castLE h) (Fin.castLE h)).det = 1

lemma Leading.det_one {A : BinarySquare n} (h : Leading A) : A.det = 1 := h n le_rfl

lemma leading_succ (A : BinarySquare (n+1)) :
    Leading A ↔ Leading (A.submatrix Fin.castSucc Fin.castSucc) ∧ A.det = 1 := by
  constructor
  · intro h; exact ⟨fun k hk => h k (by omega),h.det_one⟩
  · rintro ⟨h,e⟩ k hk
    rcases hk.eq_or_lt with rfl|ht
    · exact e
    · exact h k (by omega)

def appendBit (v : Fin n → ZMod 2) (x : ZMod 2) := Fin.snoc (α := fun _ => ZMod 2) v x

lemma clip (A : BinarySquare (n+1)) (E : Fin (n+1) → ZMod 2) :
    (A + Matrix.diagonal E).submatrix Fin.castSucc Fin.castSucc =
      A.submatrix Fin.castSucc Fin.castSucc + Matrix.diagonal (fun i => E i.castSucc) := by
  ext i j
  simp [Matrix.diagonal_apply]

lemma det_append (A : BinarySquare (n+1)) (v : Fin n → ZMod 2) (x : ZMod 2)
    (hv : (A.submatrix Fin.castSucc Fin.castSucc + Matrix.diagonal v).det = 1) :
    (A + Matrix.diagonal (appendBit v x)).det =
      (A + Matrix.diagonal (appendBit v 0)).det + x := by
  let B (c) := A + Matrix.diagonal (appendBit v c)
  have row (j : Fin (n+1)) : (B x).submatrix Fin.castSucc j.succAbove =
      (B 0).submatrix Fin.castSucc j.succAbove := by
    ext i k
    simp [B,Matrix.diagonal_apply,appendBit]
  have he (c) : ((B c).submatrix Fin.castSucc Fin.castSucc).det = 1 := by
    simpa [B,clip,appendBit] using hv
  change (B x).det = (B 0).det + x
  rw [det_succ_row _ (Fin.last n),det_succ_row (B 0) (Fin.last n),
    Fin.sum_univ_castSucc,Fin.sum_univ_castSucc,Fin.succAbove_last,he,he]
  have hz : (-1 : ZMod 2) = 1 := by decide
  simp only [row,hz,one_pow,one_mul,mul_one]
  simp [B,appendBit,add_assoc,Ne.symm (Fin.castSucc_ne_last _)]

theorem greedyDiagInvert_exists_unique (A : BinarySquare n) :
    ∃! E : Fin n → ZMod 2, Leading (A + Matrix.diagonal E) := by
  induction n with
  | zero =>
    refine ⟨0,fun k hk => ?_,fun _ _ => Subsingleton.elim _ _⟩
    obtain rfl := Nat.eq_zero_of_le_zero hk
    simp
  | succ n ih =>
    obtain ⟨v,hv,hu⟩ := ih (A.submatrix Fin.castSucc Fin.castSucc)
    let d := (A + Matrix.diagonal (appendBit v 0)).det
    refine ⟨appendBit v (1-d),?_,?_⟩
    · dsimp only
      rw [leading_succ,clip,det_append _ _ _ hv.det_one]
      exact ⟨by simpa [appendBit] using hv,by unfold d; ring⟩
    · intro y hy
      rw [leading_succ,clip] at hy
      have h := hu _ hy.1
      have ey : y = appendBit v (y (Fin.last n)) := by
        rw [← h]
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [appendBit]
      have he := hy.2
      rw [ey,det_append _ _ _ hv.det_one] at he
      exact ey.trans (congrArg (appendBit v) ((eq_sub_iff_add_eq).mpr ((add_comm _ _).trans he)))

theorem rigidity_add_diag_ge_sub_N (A : BinarySquare n) (E : Fin n → ZMod 2) (r : ℕ) :
    matrixRigidity A r - n ≤ matrixRigidity (A + Matrix.diagonal E) r := by
  classical
  let _ : DecidableEq (ZMod 2) := Classical.decEq _
  by_contra! hbad
  have hf := (matrixRigidity_gt_iff (A + Matrix.diagonal E) r
    (matrixRigidity (A + Matrix.diagonal E) r)).not.mp (lt_irrefl _)
  push Not at hf
  obtain ⟨L,hl,he⟩ := hf
  let S := univ.filter (fun p : Fin n × Fin n => (A + Matrix.diagonal E) p.1 p.2 ≠ L p.1 p.2)
  let D := univ.image (fun i : Fin n => (i,i))
  have hd : D.card ≤ n := card_image_le.trans (by simp)
  have ha : matHammingDist A L ≤ (S ∪ D).card := by
    apply card_le_card
    rintro ⟨i,j⟩ h
    by_cases hij : i = j
    · subst j; exact mem_union_right _ (mem_image_of_mem _ (mem_univ i))
    · apply mem_union_left
      apply mem_filter.mpr
      exact ⟨mem_univ _,by simpa [Matrix.diagonal_apply,hij] using (mem_filter.mp h).2⟩
  have h := (matrixRigidity_le_of_rank_le (A := A) hl).trans (ha.trans (card_union_le _ _))
  have h' : S.card ≤ matrixRigidity (A + Matrix.diagonal E) r := he
  omega
end
end RhoFloor.Track65
