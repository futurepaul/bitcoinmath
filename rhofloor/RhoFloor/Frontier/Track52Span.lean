module

public import RhoFloor.Frontier.Track48VarietyMM

/-! Containment indicators of binary subspaces. Equality of row and column rank gives a
linear dependence by transporting the containing planes. -/

@[expose] public section

namespace RhoFloor.Frontier.Track52

noncomputable section

open Finset

open Module Submodule RhoFloor.Frontier.Track23 RhoFloor.Frontier.Track48
open scoped Classical
local notation "F" => ZMod 2
local notation "dim" => finrank F

abbrev Vec (n : ℕ) := Fin n → F
abbrev Plane (n k : ℕ) := {W : Submodule F (Vec n) // dim W = k}

/-- Gaussian binomial at two, in its subspace counting definition. -/
def qBinom2 (n k : ℕ) := Fintype.card (Plane n k)

variable {n k : ℕ}

def containsSpace (W : Plane n k) (V : Submodule F (Vec n)) : F :=
  if V ≤ W.val then 1 else 0

def rcIndicator (i : Plane n k ⊕ Plane n k) (A : Mat48 n n) : F :=
  i.elim (fun W => containsSpace W (span F (Set.range A.row)))
    (fun W => containsSpace W (span F (Set.range A.col)))

def rowColSpan (n k : ℕ) := span F (Set.range (@rcIndicator n k))

private lemma counts_eq (U V : Submodule F (Vec n)) (he : dim U = dim V) :
    ∑ W : Plane n k, containsSpace W U = ∑ W : Plane n k, containsSpace W V := by
  let e := LinearEquiv.ofFinrankEq U V he
  obtain ⟨f,hf⟩ := Submodule.exists_linearEquiv_restrict_eq e
  let g := Submodule.orderIsoMapComap f
  have hg : g U = V := by
    change U.map f.toLinearMap = V
    apply eq_of_le_of_finrank_le
    · rintro _ ⟨x,hx,rfl⟩
      change f x ∈ V
      rw [← show e ⟨x,hx⟩ = f x from hf ⟨x,hx⟩]
      exact Subtype.property _
    rw [f.finrank_map_eq,he]
  let b : Plane n k ≃ Plane n k := g.toEquiv.subtypeEquiv (fun W =>
    show dim W = k ↔ dim (W.map f.toLinearMap) = k by rw [f.finrank_map_eq])
  apply Fintype.sum_equiv b
  intro W
  unfold containsSpace
  have h : V ≤ (b W).val ↔ U ≤ W.val := by
    change V ≤ g W.val ↔ _
    rw [← hg,g.le_iff_le]
  simp [h]

lemma row_col_sum : ∑ i, @rcIndicator n k i = 0 := by
  ext A
  have he := counts_eq (k := k) (span F (Set.range A.row)) (span F (Set.range A.col))
    ((Matrix.rank_eq_finrank_span_row A).symm.trans (Matrix.rank_eq_finrank_span_cols A))
  rw [Finset.sum_apply,Fintype.sum_sum_type]
  simp only [rcIndicator,Sum.elim_inl,Sum.elim_inr,he,zmod2_add_self,Pi.zero_apply]

theorem row_col_span_deficit (n k : ℕ) : dim (rowColSpan n k) ≤ 2*qBinom2 n k - 1 := by
  let T := Plane n k ⊕ Plane n k
  have hh : Fintype.card T = 2*qBinom2 n k := by simp [T,Fintype.card_sum,qBinom2,two_mul]
  have hu : dim (rowColSpan n k) ≤ Fintype.card T := finrank_range_le_card _
  rw [← hh]
  cases isEmpty_or_nonempty T with
  | inl h => rw [Fintype.card_eq_zero_iff.mpr h] at hu ⊢; exact hu
  | inr h =>
    have hn : ¬ LinearIndependent F (@rcIndicator n k) := by
      intro hi
      have he := Fintype.linearIndependent_iff.mp hi (fun _ => (1:F))
        (by simpa only [one_smul] using (row_col_sum (n := n) (k := k))) h.some
      exact one_ne_zero he
    have hd : Fintype.card T ≠ dim (rowColSpan n k) :=
      fun he => hn (linearIndependent_iff_card_eq_finrank_span.mpr he)
    omega

lemma plane_count_le : qBinom2 3 2 ≤ 7 := by
  let D := Dual F (Vec 3)
  let : Finite D := Module.finite_of_finite F
  let := Fintype.ofFinite D
  have hw (W : Plane 3 2) : ∃ v : D, v ≠ 0 ∧ W.val.dualAnnihilator = span F {v} := by
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq W.val
    rw [W.property,finrank_pi,Fintype.card_fin] at h
    obtain ⟨v,hv⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := F)
      (M := W.val.dualAnnihilator)).mp (by omega)
    have hn : (v.val : D) ≠ 0 := fun he => hv (Subtype.ext he)
    exact ⟨v.val,hn,(eq_of_le_of_finrank_le
      (span_le.mpr (Set.singleton_subset_iff.mpr v.property)) (by rw [finrank_span_singleton hn]; omega)).symm⟩
  choose v hn hv using hw
  have hi : Function.Injective (fun W => (⟨v W,hn W⟩ : {x : D // x ≠ 0})) := by
    intro W U h
    have he : v W = v U := congrArg Subtype.val h
    apply Subtype.ext
    apply Subspace.dualAnnihilator_inj.mp
    rw [hv W,hv U,he]
  refine (Fintype.card_le_of_injective _ hi).trans ?_
  rw [Fintype.card_subtype_compl (fun x : D => x = 0),
    Module.card_eq_pow_finrank (K := F) (V := D), ZMod.card]
  have he : dim D = 3 := by rw [Subspace.dual_finrank_eq,finrank_pi,Fintype.card_fin]
  rw [he,Fintype.card_unique]
  decide

def singularCubics : Submodule F (Mat48 3 3 → F) where
  carrier := {g | IsDegLe 3 g ∧ ∀ A, g A ≠ 0 → A.rank ≤ 2}
  zero_mem' := ⟨isDegLe_const 3 0,by simp⟩
  add_mem' := by
    rintro g h ⟨hg,sg⟩ ⟨hh,sh⟩
    refine ⟨isDegLe_add hg hh,fun A ha => ?_⟩
    by_cases h' : g A = 0
    · exact sh A (by simpa [h'] using ha)
    exact sg A h'
  smul_mem' := by
    rintro c g ⟨hg,sg⟩
    exact ⟨isDegLe_smul c hg,fun A h => sg _ (right_ne_zero_of_mul h)⟩
