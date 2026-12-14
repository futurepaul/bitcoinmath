module
public import RhoFloor.Frontier.Track65Transfer

@[expose] public section
namespace RhoFloor.Track65
open Finset Matrix AlmanSuperlogRigidityFloor RangeAvoidanceDeepFloor
noncomputable section
variable {n B : ℕ}

/-- Each pair is (target, control). Controls remain fixed throughout a sweep.
Duplicate pairs in a gate list can be cancelled before forming the set. -/
structure Sweep (n : ℕ) where
  edges : Finset (Fin n × Fin n)
  fresh : ∀ e ∈ edges, ∀ f ∈ edges, e.1 ≠ f.2

def Sweep.matrix (S : Sweep n) : BinarySquare n :=
  Matrix.of fun i j => if i = j ∨ (i,j) ∈ S.edges then 1 else 0

theorem Sweep.fill (S : Sweep n) : matNnz S.matrix ≤ n + S.edges.card := by
  let d := (univ : Finset (Fin n)).image (fun i => (i,i))
  unfold matNnz
  apply le_trans (b := #(d ∪ S.edges))
  · apply card_le_card
    rintro ⟨i,j⟩ h
    simp [matrix] at h
    by_cases e : i = j
    · subst j; exact mem_union_left _ (mem_image_of_mem _ (mem_univ _))
    · exact mem_union_right _ (h e)
  apply (card_union_le ..).trans
  exact Nat.add_le_add_right (card_image_le.trans (by simp)) _

theorem Sweep.diag (S : Sweep n) (i) : S.matrix i i = 1 := by simp [matrix]

def Sweep.reverse (S : Sweep n) : Sweep n where
  edges := S.edges.image Prod.swap
  fresh := by
    intro e he f hf
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hf
    exact (S.fresh b hb a ha).symm

theorem Sweep.transpose (S : Sweep n) : S.reverse.matrix = S.matrixᵀ := by
  ext i j
  simp [reverse,matrix,Prod.exists,eq_comm]

theorem Sweep.rev_card (S : Sweep n) : S.reverse.edges.card = S.edges.card :=
  card_image_of_injective _ Prod.swap_injective

lemma gates_from_fill (S T : Sweep n)
    (h : (n:ℝ)*B^2/150 < (matNnz S.matrix:ℝ) + matNnz T.matrix - 2*n) :
    (n:ℝ)*B^2/150 < (S.edges.card:ℝ)+T.edges.card := by
  have e (U : Sweep n) : (matNnz U.matrix:ℝ) ≤ n + (U.edges.card:ℝ) := by exact_mod_cast U.fill
  linarith [e S,e T]

theorem composite_twoSweep_lb (hb : 128 ≤ B) (hn : 2^B ≤ n)
    (A : BinarySquare n) (hov : SmallOverlap A B) :
    ∃ E, Leading (A + Matrix.diagonal E) ∧
    ∀ (P Q : Equiv.Perm (Fin n)) (S T : Sweep n),
      S.matrix * T.matrix = (A + Matrix.diagonal E).submatrix P Q →
      (n:ℝ)*B^2/150 < (S.edges.card:ℝ)+T.edges.card := by
  obtain ⟨E,h,h'⟩ := epsBiased2m_compositeN_plu_lb hb hn A hov
  exact ⟨E,h,fun P Q S T e => gates_from_fill S T (h' P Q _ _ e)⟩

theorem paley_twoSweep_lb {p : ℕ} [Fact p.Prime] (hb : 128 ≤ B) (hp : 2^B ≤ p)
    (e : Fin p ≃ ZMod p) (P Q : Equiv.Perm (Fin p)) (S T : Sweep p)
    (h : S.matrix * T.matrix = ((legendreHankelF2 p).submatrix e e).submatrix P Q) :
    (p:ℝ)*B^2/150 < (S.edges.card:ℝ)+T.edges.card :=
  gates_from_fill S T (paley_singleBox_plu_lb hb hp e P Q _ _ h)
end
end RhoFloor.Track65
