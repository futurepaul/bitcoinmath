module

public import RhoFloor.Frontier.Track96Pads

@[expose] public section
namespace RhoFloor.Track96

open Finset

def residue (ℓ k : ℕ) (i : Fin ℓ) : Fin (k+2) := ⟨i.val%(k+2),Nat.mod_lt _ (by omega)⟩

theorem balanced_residue (ℓ k : ℕ) (j : Fin (k+2)) :
    ℓ/(k+2) ≤ (univ.filter (fun i => residue ℓ k i = j)).card := by
  have bound (t : Fin (ℓ/(k+2))) : j.val+(k+2)*t.val < ℓ := by
    have h := Nat.mul_le_mul_left (k+2) (show t.val+1 ≤ ℓ/(k+2) from t.isLt)
    rw [mul_add,mul_one] at h
    have := Nat.mul_div_le ℓ (k+2)
    omega
  let f := fun t : Fin (ℓ/(k+2)) => (⟨_,bound t⟩ : Fin ℓ)
  have inj : Function.Injective f := by
    intro s t he
    have h := congrArg Fin.val he
    change j.val+(k+2)*s.val = j.val+(k+2)*t.val at h
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega : 0 < k+2) (Nat.add_left_cancel h))
  have hsub : univ.image f ⊆ univ.filter (fun i => residue ℓ k i = j) := by
    intro i hi
    obtain ⟨t,_,rfl⟩ := mem_image.mp hi
    exact mem_filter.mpr ⟨mem_univ _,Fin.ext (by simp [residue,f,Nat.mod_eq_of_lt j.isLt])⟩
  simpa [card_image_of_injective _ inj] using card_le_card hsub

theorem four_local_mc {ℓ k : ℕ} (hk : k ≤ 2) (M : Finset (Finset (Fin ℓ)))
    (hm : ∀ m ∈ M, m.card ≤ k+1) :
    k+2 ≤ 4 ∧ ∃ T : Fin (k+2) → Finset (Finset (Fin ℓ)),
      (∀ j m, m ∈ T j → ∀ i ∈ m, residue ℓ k i ≠ j) ∧
      (∀ f : Finset (Fin ℓ) → Bit, ∑ j, ∑ m ∈ T j, f m = ∑ m ∈ M, f m) ∧
      ∑ j, 2^(univ.filter (fun i => residue ℓ k i ≠ j)).card ≤
        (k+2)*2^(ℓ - ℓ/(k+2)) :=
  by
    have hb := balanced_residue ℓ k
    refine ⟨by omega,?_⟩
    have he := monomial_tables (residue ℓ k) (by simpa only [Fintype.card_fin] using hb) M hm
    simpa only [Fintype.card_fin] using he

/-- On a Boolean monomial an AND placeholder occurs at most once. Constants
and repeated operands are allowed in the replacement support. -/
theorem reverse_degree {I : Type} [DecidableEq I] (k : ℕ) (P : ℕ → Finset I)
    (start : (P 0).card ≤ 1)
    (steps : ∀ i < k, P (i+1) ⊆ P i ∨
      ∃ j ∈ P i, ∃ s : Finset I, s.card ≤ 2 ∧ P (i+1) ⊆ (P i).erase j ∪ s) :
    (P k).card ≤ k+1 := by
  induction k with
  | zero => exact start
  | succ i ih =>
    specialize ih (fun j hj => steps j (by omega))
    rcases steps i (by omega) with h|⟨j,hj,s,hs,h⟩
    · exact (card_le_card h).trans (by omega)
    have he := (card_le_card h).trans (card_union_le _ _)
    rw [card_erase_of_mem hj] at he
    omega
