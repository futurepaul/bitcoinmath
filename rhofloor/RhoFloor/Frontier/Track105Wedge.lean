module

-- Adapted from Tracks 99 and 102, with the finite estimates used in Seam 20A.

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

@[expose] public section
open Finset Module
namespace RhoFloor.Track105

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- The two-vector in contraction coordinates. Evaluation at the i-th dual
coordinate, followed by the j-th coordinate, gives the alternating pair entry. -/
def exteriorRow (a : V) : V →ₗ[ZMod 2] (Dual (ZMod 2) V →ₗ[ZMod 2] V) where
  toFun b := {
    toFun := fun φ => φ a • b - φ b • a
    map_add' := by intros; simp [add_smul]; abel
    map_smul' := by intros; simp [mul_smul, smul_sub] }
  map_add' := by intros; ext; simp [smul_add, add_smul]; abel
  map_smul' := by
    intro c b
    ext φ
    simp [smul_sub, smul_smul, mul_comm]

theorem pair_entry (a b : V) (i j : Dual (ZMod 2) V) :
    j (exteriorRow a b i) = i a * j b - i b * j a := by
  change j (i a • b - i b • a) = _
  rw [map_sub, map_smul, map_smul]
  rfl

variable [FiniteDimensional (ZMod 2) V]

private theorem wedge_extension (a : V) (S : Submodule (ZMod 2) V)
    (T : Submodule (ZMod 2) (Dual (ZMod 2) V →ₗ[ZMod 2] V))
    (ha : a ∉ S)
    (support : ∀ φ : Dual (ZMod 2) V, S ≤ LinearMap.ker φ → ∀ w ∈ T, w φ ∈ S) :
    T.comap (exteriorRow a) ≤ S ⊔ Submodule.span (ZMod 2) {a} := by
  obtain ⟨ψ,hψ⟩ := Module.Projective.exists_dual_eq_one (ZMod 2)
    (show S.mkQ a ≠ 0 from fun h => ha ((Submodule.Quotient.mk_eq_zero S).mp h))
  let φ := ψ.comp S.mkQ
  have zero : S ≤ LinearMap.ker φ := by
    intro x hx
    change ψ (S.mkQ x) = 0
    rw [S.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr hx, map_zero]
  intro b hb
  have hv := support φ zero (exteriorRow a b) hb
  change ψ (S.mkQ a) • b - φ b • a ∈ S at hv
  rw [hψ, one_smul] at hv
  exact Submodule.mem_sup.mpr ⟨_, hv, φ b • a, Submodule.mem_span_singleton.mpr
    ⟨φ b, rfl⟩, sub_add_cancel _ _⟩

private theorem quotient_gain {E : Type} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] (A : V →ₗ[ZMod 2] E) (T U : Submodule (ZMod 2) E)
    :
    finrank (ZMod 2) (U.comap A) + finrank (ZMod 2) T ≤
    finrank (ZMod 2) (T.comap A) + finrank (ZMod 2) ↥(T ⊔ (A.range ⊓ U)) := by
  let B := T.mkQ.comp A
  let W := U.comap A
  have h := (B.domRestrict W).finrank_range_add_finrank_ker
  have hk : LinearMap.ker B = T.comap A := by
    ext x
    exact Submodule.Quotient.mk_eq_zero T
  have dk : finrank (ZMod 2) (LinearMap.ker (B.domRestrict W)) ≤
      finrank (ZMod 2) (T.comap A) := by
    let c := (W.subtype.comp (LinearMap.ker (B.domRestrict W)).subtype).codRestrict
      (T.comap A) (fun x => by
        rw [← hk]
        exact x.property)
    apply LinearMap.finrank_le_finrank_of_injective (f := c)
    intro x y hxy
    have e := congrArg Subtype.val hxy
    exact Subtype.ext (Subtype.ext e)
  let Z := T ⊔ (A.range ⊓ U)
  have hr : (B.domRestrict W).range ≤ (T.mkQ.domRestrict Z).range := by
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨A x, Submodule.mem_sup_right ⟨⟨x,rfl⟩,x.property⟩⟩, rfl⟩
  have dr := Submodule.finrank_mono hr
  have hz := (T.mkQ.domRestrict Z).finrank_range_add_finrank_ker
  have dt : finrank (ZMod 2) T ≤ finrank (ZMod 2) (LinearMap.ker (T.mkQ.domRestrict Z)) := by
    let c := (Submodule.inclusion (show T ≤ Z from le_sup_left)).codRestrict
      (LinearMap.ker (T.mkQ.domRestrict Z)) (fun x => (Submodule.Quotient.mk_eq_zero T).mpr x.property)
    exact LinearMap.finrank_le_finrank_of_injective (f := c)
      (fun _ _ e => Subtype.ext (congrArg (fun z => z.val.val) e))
  change finrank (ZMod 2) W + _ ≤ _ + finrank (ZMod 2) Z
  omega

/-- Either all long preimages lie in a space of dimension below t, or we
can choose i independent first factors, gaining at least t-j dimensions
at step j. This version counts b directly, including the line through a. -/
theorem exceptional_cap (U : Submodule (ZMod 2) (Dual (ZMod 2) V →ₗ[ZMod 2] V))
    (t : ℕ) (budget : finrank (ZMod 2) U + t.choose 2 < t*t) :
    ∃ S : Submodule (ZMod 2) V, finrank (ZMod 2) S < t ∧
      ∀ a ∉ S, finrank (ZMod 2) (U.comap (exteriorRow a)) ≤ t := by
  by_contra! fail
  have build : ∀ i ≤ t, ∃ (S : Submodule (ZMod 2) V)
      (T : Submodule (ZMod 2) (Dual (ZMod 2) V →ₗ[ZMod 2] V)),
      finrank (ZMod 2) S ≤ i ∧ T ≤ U ∧ i*t ≤ finrank (ZMod 2) T + i.choose 2 ∧
      ∀ φ : Dual (ZMod 2) V, S ≤ LinearMap.ker φ → ∀ w ∈ T, w φ ∈ S := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨⊥, ⊥, by simp, bot_le, by simp, by simp⟩
    | succ i ih =>
      intro hi
      obtain ⟨S,T,hs,ht,dim,supp⟩ := ih (by omega)
      obtain ⟨a,ha,long⟩ := fail S (by omega)
      have ne : a ≠ 0 := fun h => ha (h.symm ▸ S.zero_mem)
      let R := S ⊔ Submodule.span (ZMod 2) {a}
      have small : finrank (ZMod 2) R ≤ i+1 := by
        have u := Submodule.finrank_sup_add_finrank_inf_eq S (Submodule.span (ZMod 2) {a})
        rw [finrank_span_singleton ne] at u
        unfold R
        omega
      have gain := quotient_gain (exteriorRow a) T U
      have loss := (Submodule.finrank_mono (wedge_extension a S T ha supp)).trans small
      refine ⟨R, T ⊔ ((exteriorRow a).range ⊓ U), small, sup_le ht inf_le_right, ?_, ?_⟩
      · rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.succ_mul, show Nat.succ 1 = 2 by rfl]
        omega
      intro φ hφ w hw
      obtain ⟨u,hu,v,⟨⟨b,rfl⟩,_⟩,rfl⟩ := Submodule.mem_sup.mp hw
      rw [LinearMap.add_apply]
      apply R.add_mem (Submodule.mem_sup_left (supp φ (le_trans le_sup_left hφ) u hu))
      have z : φ a = 0 := hφ (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton a)))
      change φ a • b - φ b • a ∈ R
      rw [z, zero_smul, zero_sub]
      exact R.neg_mem (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨_,rfl⟩))
  obtain ⟨_,T,_,hT,d,_⟩ := build t le_rfl
  have mono := Submodule.finrank_mono hT
  omega

/-- Seam 19A equation (1) in counts. Divide by |V|² to obtain at most 2^(t+1-r). -/
theorem wedge_seeding [Fintype V] (U : Submodule (ZMod 2) (Dual (ZMod 2) V →ₗ[ZMod 2] V))
    (t : ℕ) (budget : finrank (ZMod 2) U + t.choose 2 < t*t) :
    (∑ a : V, Nat.card (U.comap (exteriorRow a))) ≤ 2 * 2^t * Fintype.card V := by
  classical
  obtain ⟨S,hs,good⟩ := exceptional_cap U t budget
  have card (P : Submodule (ZMod 2) V) : Nat.card P = 2^finrank (ZMod 2) P := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_eq_fintype_card, ZMod.card]
  have count : #{a : V | a ∈ S} ≤ 2^t := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    rw [card]
    exact Nat.pow_le_pow_right (by decide) hs.le
  calc
    _ ≤ ∑ a : V, (2^t + if a ∈ S then Fintype.card V else 0) := by
      apply Finset.sum_le_sum
      intro a _
      split_ifs with h
      · exact le_add_left (by
          rw [Nat.card_eq_fintype_card]
          exact Fintype.card_le_of_injective _ Subtype.val_injective)
      · rw [card, add_zero]
        exact Nat.pow_le_pow_right (by decide) (good a h)
    _ = Fintype.card V * 2^t + #{a : V | a ∈ S} * Fintype.card V := by
      rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← sum_filter, sum_const, smul_eq_mul]
    _ ≤ _ := by nlinarith [Nat.mul_le_mul_right (Fintype.card V) count]

theorem wedge_example :
    finrank (ZMod 2) (⊥ : Submodule (ZMod 2)
      (Dual (ZMod 2) (Fin 4 → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2))) + Nat.choose 2 2 < 2*2 := by
  simp

end RhoFloor.Track105
