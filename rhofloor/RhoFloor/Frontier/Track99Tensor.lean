module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

@[expose] public section
open Finset Module
namespace RhoFloor.Track99

/-- Every remainder removal loses at least a fixed fraction, so each
chain is bounded by geometric decay before it crosses the absolute floor. -/
theorem chain_decay (mass : ℕ → ℝ) (q : ℝ) (steps : ℕ)
    (hi : q ≤ 1) (initial : mass 0 ≤ 1)
    (split : ∀ i < steps, mass (i+1) ≤ (1-q)*mass i) :
    mass steps ≤ (1-q)^steps := by
  induction steps with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ']
    exact (split n (by omega)).trans
      (mul_le_mul_of_nonneg_left (ih (fun i h => split i (by omega))) (by linarith))

/-- The overhead absorbs chain lengths and the sum over depths.
All masses in this count are absolute, including tiny atom children. -/
theorem discarded_mass {I : Type} (tiny : Finset I) (mass : I → ℝ)
    (K b : ℕ) (overhead : ℝ)
    (heads : (tiny.card : ℝ) ≤ overhead * 2^(K*b))
    (floor : ∀ i ∈ tiny, mass i ≤ 1/2^((K+2)*b)) :
    ∑ i ∈ tiny, mass i ≤ overhead / 2^(2*b) := by
  have h := sum_le_card_nsmul _ _ _ floor
  rw [nsmul_eq_mul] at h
  apply h.trans
  apply (mul_le_mul_of_nonneg_right heads (by positivity : (0:ℝ) ≤ 1/2^((K+2)*b))).trans
  rw [add_mul, pow_add]
  exact le_of_eq (by field_simp)

/-- Distinct nonzero binary columns can be separated by one functional. -/
theorem separate_column {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    (x y : V) (hx : x ≠ 0) (hne : x ≠ y) :
    ∃ φ : Dual (ZMod 2) V, φ x = 1 ∧ φ y = 0 := by
  let W := Submodule.span (ZMod 2) {y}
  have h : W.mkQ x ≠ 0 := by
    intro e
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero W).mp e)
    have cases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases cases a with rfl | rfl
    · exact hx (by simpa using ha.symm)
    · exact hne (by simpa using ha.symm)
  obtain ⟨ψ,hψ⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) h
  refine ⟨ψ.comp W.mkQ,hψ,?_⟩
  change ψ (W.mkQ y) = 0
  rw [W.mkQ_apply,(Submodule.Quotient.mk_eq_zero W).mpr (Submodule.subset_span (by simp)),map_zero]

/-- The slot assignment reserves one slot per column. The chosen column's
slot and any spare slots use the same nonzero evaluation functional. -/
theorem tensor_contraction {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    [DecidableEq V] (cols : Finset V) (x : V) (hx : x ∈ cols) (nz : x ≠ 0)
    (K : ℕ) (slot : Fin K → V) (covered : ∀ y ∈ cols, ∃ i, slot i = y) :
    ∃ mask : Fin K → Dual (ZMod 2) V, (∑ y ∈ cols, ∏ i, mask i y) = 1 := by
  have sep : ∀ i, ∃ φ : Dual (ZMod 2) V, φ x = 1 ∧ (x ≠ slot i → φ (slot i) = 0) := by
    intro i
    by_cases h : x = slot i
    · obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) nz
      exact ⟨φ,hφ,fun n => (n h).elim⟩
    obtain ⟨φ,a,b⟩ := separate_column x (slot i) nz h
    exact ⟨φ,a,fun _ => b⟩
  choose φ atX other using sep
  refine ⟨φ,?_⟩
  rw [sum_eq_single_of_mem x hx]
  · simp [atX]
  intro y hy h
  obtain ⟨i,rfl⟩ := covered y hy
  exact prod_eq_zero (mem_univ i) (other i (Ne.symm h))

theorem tensor_bias (K positive negative : ℕ) (p : 0 < positive) (n : 0 < negative)
    (space : positive + negative ≤ 2^(K*K)) :
    |((positive:ℝ)-negative)/(positive+negative)| ≤ 1-2/(2:ℝ)^(K*K) := by
  have hp : (1:ℝ) ≤ positive := by exact_mod_cast p
  have hn : (1:ℝ) ≤ negative := by exact_mod_cast n
  have le : (positive:ℝ)+negative ≤ 2^(K*K) := by exact_mod_cast space
  have u := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (by positivity) le
  apply le_trans _ (sub_le_sub_left u 1)
  rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < positive+negative),
    div_le_iff₀ (by positivity),sub_mul,div_mul_cancel₀ _ (by positivity),abs_le]
  constructor <;> linarith

theorem twisted_blocks (K p d : ℕ) (coeff bias : ℝ)
    (norm : |coeff| ≤ 2^(K*K*d)) (indep : |bias| ≤ (1-2/(2:ℝ)^(K*K))^(p-d))
    (unit : |coeff*bias| ≤ 1) :
    |coeff*bias| ≤ min 1 (2^(K*K*d) * (1-2/(2:ℝ)^(K*K))^(p-d)) := by
  apply le_min unit
  rw [abs_mul]
  exact mul_le_mul norm indep (abs_nonneg _) (by positivity)

theorem tensor_examples :
    (∀ y ∈ ({1} : Finset (ZMod 2)), ∃ i : Fin 16, (fun _ : Fin 16 => (1:ZMod 2)) i = y) ∧
    1 + 15 ≤ (2:ℕ)^(2*2) ∧
    ((2:ℝ) ≤ 1 * 2^(2*1)) ∧ ((1:ℝ)/32 ≤ 1/2^((2+2)*1)) := by
  exact ⟨by simp,by decide,by norm_num,by norm_num⟩

end RhoFloor.Track99
