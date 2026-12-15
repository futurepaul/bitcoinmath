module

public import RhoFloor.Frontier.Track93Geometry
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace RhoFloor.Track93
open Track67 Finset Submodule

variable {I : Type} [Fintype I] [DecidableEq I]

def avg (q f : I → ℝ) := ∑ i, q i * f i

def energy (d : I → I → ℝ) (q : I → ℝ) := avg q fun i => avg q (d i)

def shift (q : I → ℝ) (a : I) (s t : ℝ) (i : I) := s*q i + if i = a then t else 0

theorem shift_sum (q : I → ℝ) (a : I) (s t : ℝ) :
    ∑ i, shift q a s t i = s * ∑ i, q i + t := by
  simp [shift,sum_add_distrib,← mul_sum]

theorem shift_energy {d : I → I → ℝ} (sym : ∀ i j, d i j = d j i)
    (zero : ∀ i, d i i = 0) (q : I → ℝ) (a : I) (s t : ℝ) :
    energy d (shift q a s t) = s^2 * energy d q + 2*s*t*avg q (d a) := by
  have e (f : I → ℝ) : avg (shift q a s t) f = s * avg q f + t*f a := by
    simp [avg,shift,add_mul,ite_mul,sum_add_distrib,← mul_sum,mul_assoc]
  rw [energy,e]
  simp_rw [e]
  have g : avg q (fun i => s * avg q (d i) + t * d i a) = s * energy d q + t * avg q (d a) := by
    simp only [energy,avg,mul_add,sum_add_distrib,mul_sum]
    congr 1
    · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    exact sum_congr rfl fun i _ => by rw [sym i a]; ring
  rw [g,zero]; ring

theorem matching_count (r n cost multiplicity : ℝ) (hr : 0 ≤ r)
    (h : cost ≤ r*multiplicity) (hm : multiplicity ≤ n-r) : 4*cost ≤ n^2 := by
  nlinarith [mul_le_mul_of_nonneg_left hm hr,sq_nonneg (n-2*r)]

def penalty (d : I → I → ℝ) (α : ℝ) (q : I → ℝ) :=
  2*energy d q - (∑ i, q i)^2 - α*(∑ i, q i) + ∑ i, q i ^ 2

private theorem penalty_shift {d : I → I → ℝ} (sym : ∀ i j, d i j = d j i)
    (zero : ∀ i, d i i = 0) (q : I → ℝ) (a : I) (α t : ℝ) :
    penalty d α (shift q a 1 t) = penalty d α q +
      t * (4*avg q (d a) - 2*∑ i, q i - α + 2*q a) := by
  have sq : ∑ i, shift q a 1 t i ^ 2 = (∑ i, q i^2) + (2*q a*t+t^2) := by
    calc
      _ = ∑ i, (q i^2 + if i = a then 2*q a*t+t^2 else 0) := by
        apply sum_congr rfl
        intro i _
        by_cases h : i = a <;> simp [shift,h]; ring
      _ = _ := by simp [sum_add_distrib]
  unfold penalty
  rw [sq,shift_sum,shift_energy sym zero]
  ring

private theorem box_bound {d : I → I → ℝ} (sym : ∀ i j, d i j = d j i)
    (zero : ∀ i, d i i = 0) (α : ℝ) (ha : 0 ≤ α)
    (sets : ∀ T : Finset I, 2*(∑ i ∈ T, ∑ j ∈ T, d i j) ≤ (T.card:ℝ)^2)
    (T : Finset I) (q : I → ℝ) (box : ∀ i, 0 ≤ q i ∧ q i ≤ α)
    (ends : ∀ i ∉ T, q i = 0 ∨ q i = α) : penalty d α q ≤ 0 := by
  induction T using Finset.induction_on generalizing q with
  | empty =>
    let A := univ.filter fun i => q i = α
    have eq (i) : q i = if i ∈ A then α else 0 := by
      rcases ends i (by simp) with h|h <;> simp [A,h]
    have val : energy d q = α^2 * (∑ i ∈ A, ∑ j ∈ A, d i j) := by
      simp only [energy,avg,eq,ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter,
        ← mul_sum,sq,mul_assoc]
    have sm : ∑ i, q i = (A.card:ℝ)*α := by
      conv_lhs => enter [2,i]; rw [eq]
      simp
    have sq : ∑ i, q i^2 = (A.card:ℝ)*α^2 := by
      simp only [eq,ite_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,← sum_filter,
        filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    rw [penalty,val,sm,sq]
    linarith only [mul_le_mul_of_nonneg_left (sets A) (sq_nonneg α)]
  | @insert a T _ ih =>
    let slope := 4*avg q (d a) - 2*∑ i, q i - α + 2*q a
    obtain ⟨v,hv,hpos⟩ : ∃ v, (v = 0 ∨ v = α) ∧ 0 ≤ (v-q a)*slope := by
      rcases le_total 0 slope with h|h
      · exact ⟨α,Or.inr rfl,mul_nonneg (sub_nonneg.mpr (box a).2) h⟩
      exact ⟨0,Or.inl rfl,mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (box a).1) h⟩
    have hh := ih (shift q a 1 (v-q a)) (by
      intro i
      by_cases h : i = a
      · rcases hv with rfl|rfl <;> simp [shift,h,ha]
      simpa [shift,h] using box i) (by
        intro i hi
        by_cases h : i = a
        · simpa [shift,h] using hv
        simpa [shift,h] using ends i (by simp [h,hi]))
    rw [penalty_shift sym zero] at hh
    exact le_trans (le_add_of_nonneg_right hpos) hh

def prob (q : I → ℝ) := (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1

theorem matching_bound {d : I → I → ℝ} (sym : ∀ i j, d i j = d j i)
    (zero : ∀ i, d i i = 0)
    (sets : ∀ T : Finset I, 2*(∑ i ∈ T, ∑ j ∈ T, d i j) ≤ (T.card:ℝ)^2)
    {q : I → ℝ} (hq : prob q) {a : I} (ha : ∀ i, q i ≤ q a) :
    energy d q ≤ (1 + q a - ∑ i, q i^2)/2 := by
  have h := box_bound sym zero _ (hq.1 a) sets univ q (fun i => ⟨hq.1 i,ha i⟩) (by simp)
  rw [penalty,hq.2] at h
  linarith

end RhoFloor.Track93
