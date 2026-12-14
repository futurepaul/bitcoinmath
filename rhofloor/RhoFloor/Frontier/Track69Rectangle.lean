module

public import Mathlib
public import RhoFloor.FixedGenWeilTransferFloor

/-! A large constant rectangle for any Boolean function of separable comparisons. -/

@[expose] public section

namespace RhoFloor.Frontier.Track69

open Finset RhoFloor.ForsterSignRankFloor RhoFloor.FixedGenWeilTransferFloor
open RhoFloor.GoldreichLevin RhoFloor.PTFFloor

variable {X Y : Type}

/-- In each column count the accepting rows. Among the columns with a majority
choose the hardest to satisfy, or among the others the easiest to satisfy. -/
private theorem halve (g : SeparableLTF X Y) (A : Finset X) (B : Finset Y) (hb : B.Nonempty) :
    ∃ U ⊆ A, ∃ V ⊆ B, A.card ≤ 2 * U.card ∧ B.card ≤ 2 * V.card ∧
      ∃ z, ∀ x ∈ U, ∀ y ∈ V, g.eval x y = z := by
  classical
  let yes (y : Y) (x : X) := g.θ ≤ g.a x + g.b y
  let many (y : Y) := A.card ≤ 2 * (A.filter (yes y)).card
  have hc := B.card_filter_add_card_filter_not many
  have hp := card_pos.mpr hb
  by_cases h : B.card ≤ 2 * (B.filter many).card
  · obtain ⟨y, hy, hmin⟩ := exists_min_image (B.filter many) g.b (card_pos.mp (by omega))
    refine ⟨_, filter_subset (yes y) A, _, filter_subset many B, (mem_filter.mp hy).2, h,
      true, fun x hx t ht => ?_⟩
    exact decide_eq_true (le_trans (mem_filter.mp hx).2 (by
      exact add_le_add_right (hmin t ht) _))
  · let V := B.filter fun y => ¬ many y
    have hv : B.card ≤ 2 * V.card := by unfold V; omega
    obtain ⟨y, hy, hmax⟩ := exists_max_image V g.b (card_pos.mp (by omega))
    have hn := (mem_filter.mp hy).2
    unfold many at hn
    have hc' := A.card_filter_add_card_filter_not (yes y)
    refine ⟨_, filter_subset (fun x => ¬yes y x) A, V, filter_subset _ B, by omega, hv,
      false, fun x hx t ht => ?_⟩
    exact decide_eq_false (fun ht' => (mem_filter.mp hx).2
      (le_trans ht' (add_le_add_right (hmax t ht) _)))

/-- Each bottom gate costs at most a factor two on each side, including ties. -/
theorem constant_rectangle {s : ℕ} (g : Fin s → SeparableLTF X Y)
    (A : Finset X) (B : Finset Y) (hb : B.Nonempty) :
    ∃ U ⊆ A, ∃ V ⊆ B, A.card ≤ 2 ^ s * U.card ∧ B.card ≤ 2 ^ s * V.card ∧
      ∃ z : Fin s → Bool, ∀ x ∈ U, ∀ y ∈ V, ∀ i, (g i).eval x y = z i := by
  induction s generalizing A B with
  | zero =>
    exact ⟨A, Subset.rfl, B, Subset.rfl, by simp, by simp, Fin.elim0,
      fun _ _ _ _ i => Fin.elim0 i⟩
  | succ s ih =>
    obtain ⟨A', ha, B', hb', h₁, h₂, t, ht⟩ := halve (g 0) A B hb
    obtain ⟨U, hu, V, hv, h₃, h₄, z, hz⟩ :=
      ih (fun i => g i.succ) A' B' (card_pos.mp (by have := card_pos.mpr hb; omega))
    refine ⟨U, hu.trans ha, V, hv.trans hb', ?_, ?_, Fin.cons t z, ?_⟩
    · rw [pow_succ', mul_assoc]; exact h₁.trans (Nat.mul_le_mul_left _ h₃)
    · rw [pow_succ', mul_assoc]; exact h₂.trans (Nat.mul_le_mul_left _ h₄)
    · intro x hx y hy i
      cases i using Fin.cases with
      | zero => exact ht x (hu hx) y (hv hy)
      | succ i => exact hz x hx y hy i

variable [Fintype X] [Fintype Y]

/-- The same two norm bounds used for weighted sign rank also control
monochromatic rectangles, even with completely arbitrary Boolean postprocessing. -/
theorem rectangle_gate_bound [Nonempty X] [Nonempty Y] {s : ℕ}
    (g : Fin s → SeparableLTF X Y) (top : (Fin s → Bool) → Bool)
    {M D : Matrix X Y ℝ} {μ t e : ℝ}
    (hM : HasOpNormLe M (t * Real.sqrt ((Fintype.card X : ℝ) * Fintype.card Y)))
    (hD : HasOpNormLe D (e * Real.sqrt ((Fintype.card X : ℝ) * Fintype.card Y)))
    (hμ : 0 < μ)
    (hd : ∀ x y, μ + D x y ≤ M x y * (boolSign (top (fun i => (g i).eval x y)) : ℝ)) :
    μ ≤ 2 ^ s * (t + e) := by
  obtain ⟨U, _, V, _, hu, hv, z, hz⟩ := constant_rectangle g univ univ univ_nonempty
  rw [card_univ] at hu hv
  let L := (Fintype.card X : ℝ) * Fintype.card Y
  let R := (U.card : ℝ) * V.card
  have hl : 0 < L := by unfold L; positivity
  have hr : 0 < R := by
    have hu' : 0 < U.card := Nat.pos_of_ne_zero fun h => by
      rw [h, mul_zero] at hu; exact (Nat.not_le_of_lt Fintype.card_pos) hu
    have hv' : 0 < V.card := Nat.pos_of_ne_zero fun h => by
      rw [h, mul_zero] at hv; exact (Nat.not_le_of_lt Fintype.card_pos) hv
    unfold R; positivity
  have hsize : Real.sqrt L ≤ 2 ^ s * Real.sqrt R := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hr.le]
    have h : L ≤ (2 ^ s * (U.card : ℝ)) * (2 ^ s * (V.card : ℝ)) := by
      unfold L; exact_mod_cast Nat.mul_le_mul hu hv
    unfold R; linarith only [h]
  have hpt : ∀ x ∈ U, ∀ y ∈ V, μ + D x y ≤ M x y * (boolSign (top z) : ℝ) := by
    intro x hx y hy
    have hh := hd x y
    rwa [funext (hz x hx y hy)] at hh
  have hsum := sum_le_sum fun x hx => sum_le_sum (hpt x hx)
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul] at hsum
  have hm := rect_sum_abs_le_of_hasOpNormLe hM U V
  have he := (abs_le.mp (rect_sum_abs_le_of_hasOpNormLe hD U V)).1
  have hm' : (∑ x ∈ U, ∑ y ∈ V, M x y) * (boolSign (top z) : ℝ) ≤
      t * Real.sqrt L * Real.sqrt R := by
    cases top z <;> simp [boolSign] <;> linarith [abs_le.mp hm]
  have hbound : μ * R ≤ (t + e) * Real.sqrt L * Real.sqrt R := by
    unfold L R at *; linarith only [hsum, hm', he]
  have hcancel : μ * Real.sqrt R ≤ (t + e) * Real.sqrt L := by
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hr)
    rwa [mul_assoc μ, Real.mul_self_sqrt hr.le]
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hl)
  linarith only [mul_le_mul_of_nonneg_left hsize hμ.le,
    mul_le_mul_of_nonneg_left hcancel (show (0 : ℝ) ≤ 2 ^ s by positivity)]

end RhoFloor.Frontier.Track69
