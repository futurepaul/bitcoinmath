import RhoFloor.Frontier.Track75Young
import RhoFloor.Frontier.Track75EGOW

/-! The row-block witness and the obstruction for rank-based compositions. -/
noncomputable section
namespace RhoFloor.Track75
open Matrix Finset

variable {α : Type} [Fintype α] [DecidableEq α] {w h : ℕ}

def rowBlocks (D : Diagram α w h) : Matrix α α ℚ :=
  Matrix.of fun x y => if D.row x = D.row y then 1 else 0

omit [DecidableEq α] in
theorem rowBlocks_rank (D : Diagram α w h) : (rowBlocks D).rank ≤ h := by
  let V : Matrix α (Fin h) ℚ := Matrix.of fun x j => if D.row x = j then 1 else 0
  have e : rowBlocks D = V * Vᵀ := by
    ext i j
    simp [rowBlocks,V,Matrix.mul_apply,eq_comm]
  rw [e]
  exact (rank_mul_le_left _ _).trans (by simpa using V.rank_le_card_width)

theorem row_minor_good (D : Diagram α w h) (c : Label α w) (hd : distinctRows D c) :
    minorProduct c (rowBlocks D) = 1 := by
  apply Finset.prod_eq_one
  intro j _
  have : (rowBlocks D).submatrix (fun x : {x // c x = j} => x.val) (fun x : {x // c x = j} => x.val) = 1 := by
    ext x y
    have e : D.row x = D.row y ↔ x = y :=
      ⟨fun h => Subtype.ext (hd _ _ h (x.property.trans y.property.symm)), by rintro rfl; rfl⟩
    simp [rowBlocks,Matrix.one_apply,e]
  rw [this,Matrix.det_one]

theorem row_minor_bad (D : Diagram α w h) (c : Label α w) (hd : ¬ distinctRows D c) :
    minorProduct c (rowBlocks D) = 0 := by
  unfold distinctRows at hd
  push Not at hd
  obtain ⟨i,j,hr,hc,hij⟩ := hd
  apply prod_eq_zero (mem_univ (c j))
  exact Matrix.det_zero_of_column_eq
    (show (⟨i,hc⟩ : {x // c x = c j}) ≠ ⟨j,rfl⟩ from fun e => hij (congrArg Subtype.val e))
    (fun k => by simp [rowBlocks,hr])

theorem row_witness (D : Diagram α w h) : 0 < immanant D (rowBlocks D) := by
  classical
  unfold immanant
  rw [sum_eq_single (1 : Equiv.Perm (Fin (w+1)))]
  · simp only [map_one,Units.val_one,Int.cast_one,one_mul]
    apply Finset.sum_pos'
    · intro c _
      by_cases e : distinctRows D c
      · rw [row_minor_good D c e]
        split <;> simp
      · simp [row_minor_bad D c e]
    · refine ⟨D.col,mem_univ _,?_⟩
      have hd : distinctRows D D.col := D.unique
      have hc : compatible D 1 D.col := by intro; rfl
      simp [hc,row_minor_good D D.col hd]
  · intro σ _ hσ
    apply mul_eq_zero_of_right
    apply sum_eq_zero
    intro c _
    split
    · rename_i hc
      exact row_minor_bad D c (fun hd => hσ (compatible_identity D c σ hc hd))
    · rfl
  · simp

theorem immanant_criterion (D : Diagram α w h) (r : ℕ) :
    (∀ M : Matrix α α ℚ, M.rank ≤ r → immanant D M = 0) ↔ r < h := by
  constructor
  · intro e
    exact lt_of_not_ge fun hr => (row_witness D).ne'
      (e _ ((rowBlocks_rank D).trans hr))
  · exact fun hr M hm => immanant_zero D M (hm.trans_lt hr)

theorem rank_trap (D : Diagram α w h) {r s b : ℕ} (M : Matrix α α ℚ)
    (hz : ∀ A : Matrix α α ℚ, A.rank ≤ r*s → immanant D A = 0)
    (hn : immanant D M ≠ 0) (hb : M.rank ≤ b*s) :
    r < b ∧ r*s < h ∧ h ≤ M.rank ∧ h ≤ Fintype.card α := by
  have e := (immanant_criterion D _).mp hz
  have g := le_of_not_gt (mt (immanant_zero D M) hn)
  exact ⟨lt_of_not_ge fun h' =>
    (e.trans_le (g.trans hb)).not_ge (Nat.mul_le_mul_right s h'), e,g,g.trans M.rank_le_card_width⟩

theorem tensor_trap (D : Diagram α w h) {r s m : ℕ}
    (L : Tensor3 m ℚ →ₗ[ℚ] Matrix α α ℚ)
    (hs : ∀ u v w, (L (pure3 u v w)).rank ≤ s) (T : Tensor3 m ℚ)
    (hz : ∀ A : Matrix α α ℚ, A.rank ≤ r*s → immanant D A = 0)
    (hn : immanant D (L T) ≠ 0) : r < 6*m-4 :=
  (rank_trap D _ hz hn (tensor_egow L hs T)).1

theorem symmetric_trap (D : Diagram α w h) {r s m : ℕ}
    (L : Tensor3 m ℚ →ₗ[ℚ] Matrix α α ℚ)
    (hs : ∀ u, (L (pure3 u u u)).rank ≤ s) {T : Tensor3 m ℚ} (ht : T ∈ symCube m ℚ)
    (hz : ∀ A : Matrix α α ℚ, A.rank ≤ r*s → immanant D A = 0)
    (hn : immanant D (L T) ≠ 0) : r < 2*m :=
  (rank_trap D _ hz hn (symmetric_egow L hs ht)).1

end RhoFloor.Track75
