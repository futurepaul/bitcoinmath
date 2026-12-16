module

public import RhoFloor.Frontier.Track94Dual

@[expose] public section
noncomputable section
namespace RhoFloor.Track94
open Track67 Finset
open scoped Classical

open Module Submodule

variable {n d : ℕ}

theorem rm_dimension (n d : ℕ) :
    dim (inputs n ^ d) ≤ ∑ i ∈ range (d+1), n.choose i := by
  induction d with
  | zero => simp [dim_one]
  | succ d ih =>
    let U := inputs n^d
    let v := fun s : Layer (Fin n) (d+1) => mon (coords (id : Cube n → Cube n)) s.val
    have le : inputs n ^ (d+1) ≤ U ⊔ lin v := fun _ hf => degree_split hf
    have b : dim (inputs n ^ (d+1)) ≤ dim (U ⊔ lin v) := finrank_mono le
    have vol : dim (lin v) ≤ n.choose (d+1) := by
      apply (lin_dim v).trans
      rw [← Nat.card_eq_fintype_card,Set.powersetCard.card,Nat.card_fin]
    have bound : dim (U ⊔ lin v) + dim (U ⊓ lin v) = dim U + dim (lin v) :=
      finrank_sup_add_finrank_inf_eq ..
    rw [sum_range_succ]
    change dim U ≤ _ at ih
    omega

/-- Adjoin the constant row. Evaluation on a return point first kills its coefficient. -/
theorem triangular_dimension (S : Finset (Cube n)) (y : Cube n) (g : Cube n → ℕ)
    (test : ∀ x ∈ S, ∃ t ∈ inputs n ^ d, t x = 1 ∧ t y = 0 ∧
      ∀ z ∈ S, z ≠ x → g z ≤ g x → t z = 0) :
    S.card+1 ≤ ∑ i ∈ range (d+1), n.choose i := by
  choose t ht one ret off using fun x : S => test x x.property
  let P := inputs n ^ d
  have unit : (1 : Word (Cube n)) ∈ P := by
    have h := pow_up (aff_one (coords (id : Cube n → Cube n))) (Nat.zero_le d)
    rw [pow_zero] at h
    exact one_le.mp h
  let row : Option S → P := fun i => i.elim ⟨1,unit⟩ (fun x => ⟨t x,ht x⟩)
  have ind : LinearIndependent B row := by
    apply Fintype.linearIndependent_iff.mpr
    intro c h
    have eval (z : Cube n) : c none + ∑ x : S, c (some x)*t x z = 0 := by
      have e := congrArg (fun r : P => r.val z) h
      rw [Fintype.sum_option] at e
      simpa [row,Finset.sum_apply] using e
    have no : c none = 0 := by simpa [ret] using eval y
    rintro (_|s)
    · exact no
    by_contra hs
    let V := univ.filter fun x : S => c (some x) ≠ 0
    obtain ⟨x,hx,mn⟩ := exists_min_image V (fun x => g x) ⟨s,mem_filter.mpr ⟨mem_univ _,hs⟩⟩
    have e := eval x
    rw [no,zero_add,sum_eq_single x,one,mul_one] at e
    · exact (mem_filter.mp hx).2 e
    · intro z hz ne
      by_cases cz : c (some z) = 0
      · rw [cz,zero_mul]
      rw [off z _ x.property (fun he => ne (Subtype.ext he.symm))
        (mn z (mem_filter.mpr ⟨hz,cz⟩)),mul_zero]
    · simp
  have le := ind.fintype_card_le_finrank
  rw [Fintype.card_option,Fintype.card_coe] at le
  exact le.trans (rm_dimension n d)

theorem chain_volume (X H : Finset (Cube n)) (g : Cube n → ℕ) {k : ℕ}
    (fibres : 2^(k+1) ≤ H.card) (centers : H.card ≤ X.card+1)
    (test : ∀ x ∈ X, ∃ t ∈ inputs n ^ d, t x = 1 ∧ (∀ y ∈ H, t y = 0) ∧
      ∀ z ∈ X, z ≠ x → g z ≤ g x → t z = 0) :
    2^(k+1) ≤ ∑ i ∈ range (d+1), n.choose i := by
  obtain ⟨y,hy⟩ := card_pos.mp ((Nat.two_pow_pos _).trans_le fibres)
  apply (fibres.trans centers).trans (triangular_dimension X y g _)
  intro x hx
  obtain ⟨t,ht,e,r,h⟩ := test x hx
  exact ⟨t,ht,e,r _ hy,h⟩

end RhoFloor.Track94
