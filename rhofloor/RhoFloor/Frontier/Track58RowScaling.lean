module

public import Mathlib

@[expose] public section

namespace RhoFloor.Track58
noncomputable section
open Module Submodule Finset

variable {R : Type} [CommRing R] {n : ℕ}

abbrev Rows (n : ℕ) := Option (Fin n)
abbrev Table (R : Type) (n : ℕ) := Rows n → Rows n → R

def perm (A : Table R n) := ∑ σ : Equiv.Perm (Rows n), ∏ i, A i (σ i)

def firstRow (A : Table R n) : (Rows n → R) →ₗ[R] R where
  toFun u := ∑ σ : Equiv.Perm (Rows n), u (σ none) * ∏ i : Fin n, A (some i) (σ (some i))
  map_add' _ _ := by simp [add_mul,Finset.sum_add_distrib]
  map_smul' _ _ := by simp [mul_assoc,Finset.mul_sum]

def rowScaling (A : Table R n) :
    (firstRow A).ker × (Fin n → R) →ₗ[R] Table R n where
  toFun v i := i.elim v.1.val (fun j => v.2 j • A (some j))
  map_add' x y := by funext i; cases i <;> simp [add_smul]
  map_smul' c x := by funext i; cases i <;> simp [mul_smul]

theorem perm_rowScaling (A : Table R n) (h : perm A = 0) :
    A ∈ (rowScaling A).range ∧ ∀ B ∈ (rowScaling A).range, perm B = 0 := by
  have hx : A none ∈ (firstRow A).ker := by
    rw [LinearMap.mem_ker]
    simpa [perm,firstRow,Rows,Fintype.prod_option] using h
  refine ⟨⟨(⟨_,hx⟩,1),?_⟩,?_⟩
  · funext i; cases i <;> simp [rowScaling]
  rintro _ ⟨⟨u,a⟩,rfl⟩
  have he : perm (rowScaling A (u,a)) = (∏ i, a i) * firstRow A u := by
    simp only [perm,firstRow,rowScaling,LinearMap.coe_mk,AddHom.coe_mk,Finset.mul_sum]
    apply sum_congr rfl
    intro σ _
    rw [Fintype.prod_option]
    change u.val (σ none) * (∏ i : Fin n, a i * A (some i) (σ (some i))) = _
    rw [prod_mul_distrib, mul_left_comm]
  rw [he,show firstRow A u = 0 from u.property,mul_zero]

theorem perm_rowScaling_linearSubspace_dim {K : Type} [Field K] (A : Table K n)
    (hz : perm A = 0) (hrows : ∀ i, A (some i) ≠ 0) (hfirst : firstRow A ≠ 0) :
    A ∈ (rowScaling A).range ∧ (∀ B ∈ (rowScaling A).range, perm B = 0) ∧
    finrank K (rowScaling A).range = 2*(n+1)-2 := by
  have hi : Function.Injective (rowScaling A) := by
    intro x y h
    apply Prod.ext
    · exact Subtype.ext (congrFun h none)
    · funext i
      exact smul_left_injective K (hrows i) (congrFun h (some i))
  have hh := (firstRow A).finrank_range_add_finrank_ker
  have ht : (firstRow A).range = ⊤ := LinearMap.range_eq_top.mpr
    (LinearMap.surjective_iff_ne_zero.mpr hfirst)
  rw [ht,finrank_top,Module.finrank_self,Module.finrank_pi,Fintype.card_option,
    Fintype.card_fin] at hh
  refine ⟨(perm_rowScaling A hz).1,(perm_rowScaling A hz).2,?_⟩
  rw [LinearMap.finrank_range_of_inj hi,Module.finrank_prod,Module.finrank_pi,Fintype.card_fin]
  omega


theorem pointed_subspace {K E : Type} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] {W : Submodule K E} {a : E} (ha : a ∈ W)
    {m : ℕ} (hm : 0 < m) (hw : m ≤ finrank K W) :
    ∃ U ≤ W, a ∈ U ∧ finrank K U = m := by
  classical
  have h : finrank K (K ∙ a) ≤ m := by
    have h₁ := finrank_span_le_card (R := K) ({a} : Set E)
    simp at h₁
    omega
  clear hm
  induction m, h using Nat.le_induction with
  | base => exact ⟨_,(span_singleton_le_iff_mem _ _).mpr ha,mem_span_singleton_self a,rfl⟩
  | succ m _ ih =>
    obtain ⟨U,hU,hu,hr⟩ := ih (by omega)
    have ht : U < W := lt_of_le_of_ne hU (by rintro rfl; omega)
    obtain ⟨x,hx,hx'⟩ := IsConcreteLE.exists_of_lt ht
    have hc : U < U ⊔ K ∙ x := lt_of_le_not_ge le_sup_left
      fun h => hx' (h (mem_sup_right (mem_span_singleton_self x)))
    refine ⟨_,sup_le hU ((span_singleton_le_iff_mem _ _).mpr hx),mem_sup_left hu,?_⟩
    have hl := finrank_lt_finrank_of_lt hc
    have hq := finrank_sup_add_finrank_inf_eq U (K ∙ x)
    have h₁ := finrank_span_le_card (R := K) ({x} : Set E)
    simp at h₁
    omega

/-- A vanished first-row functional can give extra room. Even then one
can select a subspace of the claimed dimension through the marked matrix. -/
theorem perm_rowScaling_subspace {K : Type} [Field K] (hn : 1 ≤ n) (A : Table K n)
    (hz : perm A = 0) (hrows : ∀ i, A (some i) ≠ 0) :
    ∃ U ≤ (rowScaling A).range, A ∈ U ∧ (∀ B ∈ U, perm B = 0) ∧
      finrank K U = 2*(n+1)-2 := by
  have hi : Function.Injective (rowScaling A) := by
    intro x y h
    apply Prod.ext
    · exact Subtype.ext (congrFun h none)
    · funext i
      exact smul_left_injective K (hrows i) (congrFun h (some i))
  have hh := (firstRow A).finrank_range_add_finrank_ker
  have hr := (firstRow A).range.finrank_le
  rw [Module.finrank_self] at hr
  rw [Module.finrank_pi,Fintype.card_option,Fintype.card_fin] at hh
  have lower : 2*(n+1)-2 ≤ finrank K (rowScaling A).range := by
    rw [LinearMap.finrank_range_of_inj hi,Module.finrank_prod,Module.finrank_pi,Fintype.card_fin]
    omega
  obtain ⟨ha,hv⟩ := perm_rowScaling A hz
  obtain ⟨U,hU,hA,h⟩ := pointed_subspace ha (by omega) lower
  exact ⟨U,hU,hA,fun B hB => hv B (hU hB),h⟩

end
end RhoFloor.Track58
