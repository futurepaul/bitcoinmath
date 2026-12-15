module

public import RhoFloor.Frontier.Track76Matus
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace RhoFloor.Track76.Matus
open Filter Topology

/-- Only the rows actually used in the upper certificate. -/
structure Vamos (h : Rank 5) (R U : ℝ) : Prop where
  a : 2*R ≤ h 1
  b : 2*R ≤ h 2
  c : 2*R ≤ h 4
  ab : h 3 ≤ 3
  ac : h 5 ≤ U
  bc : h 6 ≤ 3
  ad : h 9 ≤ 3
  bd : h 10 ≤ 3
  cd : 4*R ≤ h 12
  abc : 4*R ≤ h 7
  abd : 4*R ≤ h 11

def v1 (s : ℕ) : ℝ := (6*(s:ℝ)^2 + 21*s + 6) / (6*(s:ℝ)^2 + 22*s + 6)
def v3 (s : ℕ) : ℝ := (9*(s:ℝ) + 6) / (10*(s:ℝ) + 6)

variable {h : Rank 5} {R U : ℝ} {s : ℕ}

theorem vamos_rows (v : Vamos h R U) :
    ing h ≤ U + 12 - 16*R ∧ cmi h 1 4 2 ≤ 6 - 6*R ∧ sigma h ≤ 2*U + 6 - 12*R := by
  obtain ⟨a,b,c,ab,ac,bc,ad,bd,cd,abc,abd⟩ := v
  change (h 5 + h 6 - h 4 - h 7) + (h 9 + h 10 - h 8 - h 11) +
    (h 4 + h 8 - h 0 - h 12) - (h 1 + h 2 - h 0 - h 3) ≤ _ ∧
    h 3 + h 6 - h 2 - h 7 ≤ _ ∧
    (h 3 + h 5 - h 1 - h 7) + (h 5 + h 6 - h 4 - h 7) ≤ _
  exact ⟨by linarith,by linarith,by linarith⟩

theorem vamos_dual (v : Vamos h R U) (m : 0 ≤ value h s) :
    0 ≤ (s:ℝ)*(U+12-16*R) + (6-6*R) + s*((s:ℝ)+1)/2*(2*U+6-12*R) := by
  obtain ⟨a,b,c⟩ := vamos_rows v
  exact m.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left a (by positivity)) b)
    (mul_le_mul_of_nonneg_left c (by positivity)))

theorem symmetric_upper (v : Vamos h R 3) (m : 0 ≤ value h s) : R ≤ v1 s := by
  unfold v1
  rw [le_div_iff₀ (by positivity)]
  linarith [vamos_dual v m]

theorem asymmetric_upper (v : Vamos h R (6*R-3)) (m : 0 ≤ value h s) : R ≤ v3 s := by
  unfold v3
  rw [le_div_iff₀ (by positivity)]
  linarith [vamos_dual v m]

theorem ingleton_limits (i : 0 ≤ ing h) :
    (Vamos h R 3 → R ≤ 15/16) ∧ (Vamos h R (6*R-3) → R ≤ 9/10) :=
  ⟨fun v => by linarith [(vamos_rows v).1], fun v => by linarith [(vamos_rows v).1]⟩

theorem v1_sharp : v1 1 = 33/34 ∧ 15/16 < v1 1 ∧ ∀ n, 1 < n → v1 1 < v1 n := by
  norm_num [v1]
  intro n hn
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
  have : (1 : ℝ) < n := by exact_mod_cast hn
  nlinarith [sq_pos_of_pos (sub_pos.mpr this)]

theorem v3_decreasing : StrictAnti v3 := by
  apply strictAnti_nat_of_succ_lt
  intro n
  unfold v3
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  push_cast
  linarith

theorem v1_limit : Tendsto v1 atTop (𝓝 1) := by
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [sub_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds
    (.of_forall fun n => ?_) (.of_forall fun n => ?_)
  · unfold v1
    field_simp
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  unfold v1
  rw [div_le_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem v3_limit : Tendsto v3 atTop (𝓝 (9/10)) := by
  have ht := (tendsto_const_nhds (x := (9/10 : ℝ))).add
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun n => ?_) (.of_forall fun n => ?_)
  · unfold v3
    rw [le_div_iff₀ (by positivity)]
    linarith
  unfold v3
  field_simp
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

end RhoFloor.Track76.Matus
