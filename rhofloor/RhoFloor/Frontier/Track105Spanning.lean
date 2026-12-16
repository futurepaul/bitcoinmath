module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

@[expose] public section
namespace RhoFloor.Track105
open Finset Module
noncomputable section
open scoped Classical
variable {n : ℕ} {K T : Type} [Field K] (x : T → Fin n → Bool)

def mon (S : Finset (Fin n)) : T → K := fun t => if ∀ i ∈ S, x t i then 1 else 0

def columns (d : ℕ) : Finset (Finset (Fin n)) := univ.filter (fun S => S.card ≤ d)

def lowSpace (K : Type) [Field K] (d : ℕ) : Submodule K (T → K) :=
  Submodule.span K (↑((columns (n := n) d).image (mon x : _ → T → K)) : Set (T → K))

theorem column_count (d : ℕ) :
    (columns (n := n) d).card ≤ ∑ j ∈ range (d+1), n.choose j := by
  have h : columns (n := n) d ⊆ (range (d+1)).biUnion
      (fun j => (univ : Finset (Fin n)).powersetCard j) := by
    intro s hs
    exact mem_biUnion.mpr ⟨s.card,mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hs).2),
      mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
  exact (card_le_card h).trans (card_biUnion_le.trans (by simp))

theorem low_mono {d e : ℕ} (h : d ≤ e) : lowSpace x K d ≤ lowSpace x K e := by
  apply Submodule.span_mono
  apply Finset.coe_subset.mpr
  apply image_mono
  intro s hs
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hs).2.trans h⟩

theorem mon_low (S : Finset (Fin n)) (d : ℕ) (h : S.card ≤ d) :
    mon x S ∈ lowSpace x K d :=
  Submodule.subset_span (mem_image.mpr ⟨S,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩)

theorem multiply_low {d e : ℕ} {A B : T → K} (hA : A ∈ lowSpace x K d)
    (hB : B ∈ lowSpace x K e) : A*B ∈ lowSpace x K (d+e) := by
  induction hA,hB using Submodule.span_induction₂ with
  | mem_mem a b ha hb =>
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ha
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hb
    rw [show (mon x s : T → K)*mon x t = mon x (s ∪ t) by
      ext; simp only [mon,Pi.mul_apply,forall_mem_union]; split_ifs <;> first | ring1 | tauto]
    exact mon_low x _ _ ((card_union_le s t).trans
      (Nat.add_le_add (mem_filter.mp hs).2 (mem_filter.mp ht).2))
  | zero_left | zero_right => simp
  | add_left _ _ _ _ _ _ a b => rw [add_mul]; exact Submodule.add_mem _ a b
  | add_right _ _ _ _ _ _ a b => rw [mul_add]; exact Submodule.add_mem _ a b
  | smul_left r _ _ _ _ a => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r a
  | smul_right r _ _ _ _ a => rw [mul_smul_comm]; exact Submodule.smul_mem _ r a

def character (z : K) (s : Finset (Fin n)) : T → K := fun t => ∏ i ∈ s, if x t i then z else 1

theorem character_low (z : K) (s : Finset (Fin n)) : character x z s ∈ lowSpace x K s.card := by
  induction s using Finset.induction_on with
  | empty =>
    rw [show character x z ∅ = mon x ∅ by ext; simp [character,mon]]
    exact mon_low x _ _ le_rfl
  | @insert a s ha ih =>
    have one : (fun t => if x t a then z else 1) ∈ lowSpace x K 1 := by
      convert Submodule.add_mem _ (mon_low (K := K) x ∅ 1 (by simp))
        (Submodule.smul_mem _ (z-1) (mon_low x {a} 1 (by simp))) using 1
      ext t
      cases h : x t a <;> simp [mon,h]
    rw [card_insert_of_notMem ha,add_comm]
    convert multiply_low x one ih using 1
    ext; simp [character,prod_insert ha]

theorem large_character (z : K) (hz : z ≠ 0) (s : Finset (Fin n)) :
    character x z s = character x z univ * character x z⁻¹ (univ \ s) := by
  ext t
  simp only [character,Pi.mul_apply]
  rw [← prod_sdiff (subset_univ s),mul_right_comm,← prod_mul_distrib]
  have h : ∀ i, (if x t i then z else 1) * (if x t i then z⁻¹ else 1) = 1 := by
    intro i; split <;> simp [hz]
  simp [h]

/-- Column separation on any set of distinct Boolean rows. -/
theorem character_spanning [Fintype T] (inj : Function.Injective x)
    (z : K) (hz : z ≠ 1) (B : T → K) (nonzero : ∀ t, B t ≠ 0)
    (W : Submodule K (T → K)) (inW : ∀ s, B * character x z s ∈ W) : W = ⊤ := by
  let f := fun i t => if x t i then z else (1:K)
  have isolate (u : T) : Pi.single u (1:K) ∈ W := by
    let c := fun i => if x u i then (-1:K) else -z
    let P := fun t => B t * ∏ i, (f i t + c i)
    have mem : P ∈ W := by
      have h := W.sum_mem (t := (univ : Finset (Fin n)).powerset) (fun s _ =>
        W.smul_mem (∏ i ∈ univ \ s, c i) (inW s))
      convert h using 1
      ext t
      simp only [P,prod_add,mul_sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,character]
      apply sum_congr rfl
      intro s _
      unfold f
      ring
    have ne : P u ≠ 0 := by
      apply mul_ne_zero (nonzero u)
      apply prod_ne_zero_iff.mpr
      intro i _
      cases h : x u i <;> simp [f,c,h,← sub_eq_add_neg,sub_ne_zero,hz,hz.symm]
    convert W.smul_mem (P u)⁻¹ mem using 1
    ext t
    by_cases h : t = u
    · subst t; simp [ne]
    have diff : ∃ i, x t i ≠ x u i := Function.ne_iff.mp (inj.ne h)
    obtain ⟨i,hi⟩ := diff
    have zero : P t = 0 := by
      unfold P
      rw [prod_eq_zero (mem_univ i) (by unfold f c; cases ht : x t i <;> cases hu : x u i <;> simp_all only [Bool.false_eq_true,ite_true,ite_false,ne_eq,not_true_eq_false,add_neg_cancel]),mul_zero]
    simp [zero,h]
  apply top_unique
  intro g _
  rw [← univ_sum_single g]
  apply W.sum_mem
  intro t _
  convert W.smul_mem (g t) (isolate t) using 1
  ext u
  by_cases h : u = t <;> simp [h]

theorem rational_agreement [Fintype T] (inj : Function.Injective x)
    (a e : ℕ) (odd : n = 2*a+1) (z : K) (nz : z ≠ 0) (diff : z ≠ 1)
    (A B : T → K) (num : A ∈ lowSpace x K e) (den : B ∈ lowSpace x K e)
    (definedAt : ∀ t, B t ≠ 0) (agree : A = B * character x z univ) :
    Fintype.card T ≤ ∑ j ∈ range (a+e+1), n.choose j := by
  have full : lowSpace x K (a+e) = ⊤ := by
    apply character_spanning x inj z diff B definedAt
    intro s
    rw [add_comm]
    by_cases h : s.card ≤ a
    · exact multiply_low x den (low_mono x h (character_low x z s))
    have le : (univ \ s).card ≤ a := by
      rw [card_sdiff_of_subset (subset_univ s),card_univ,Fintype.card_fin]
      omega
    rw [large_character x z nz s,← mul_assoc,← agree]
    exact multiply_low x num (low_mono x le (character_low x z⁻¹ _))
  have h : finrank K (lowSpace x K (a+e)) ≤ (columns (n := n) (a+e)).card :=
    by
      unfold lowSpace
      apply (finrank_span_le_card _).trans
      rw [Finset.toFinset_coe]
      let : DecidableEq (T → K) := fun a b => Classical.propDecidable (a = b)
      exact card_image_le
  rw [full,finrank_top,finrank_pi] at h
  exact h.trans (column_count _)
end

end RhoFloor.Track105
