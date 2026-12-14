module

public import RhoFloor.Frontier.Track69Rectangle
public import RhoFloor.Frontier.Track6
import all RhoFloor.Frontier.Track6

/-! One signed matrix and one error matrix certify all the two-party floors.
The mass and bias estimates are also used for every mixed-radix split. -/

@[expose] public section

namespace RhoFloor.Frontier.Track69

open Finset RhoFloor.ForsterSignRankFloor RhoFloor.FixedGenWeilTransferFloor
open RhoFloor.GoldreichLevin RhoFloor.PTFFloor
open RhoFloor.Frontier.Track6

variable {X Y : Type} [Fintype X] [Fintype Y]
  {ok : (X → Y → Bool) → Prop} {M : Matrix X Y ℝ}
  {μ t e : ℝ} {rank weight gates : ℕ}

/-- The predicate `ok` specifies the promise problem, including the unconstrained entries. -/
def TwoFloors {X Y : Type} [Fintype X] (ok : (X → Y → Bool) → Prop)
    (rank weight gates : ℕ) : Prop :=
  (∀ F, ok F → rank ≤ signRank (boolSignMatrix F)) ∧
  (∀ {s} (C : ThrOfLTF s X Y), ok C.eval → weight ≤ C.weightSum) ∧
  (∀ {s} (C : MajOfLTF s X Y), ok C.eval → weight ≤ s) ∧
  (∀ {s} (C : RealThrOfLTF s X Y), ok C.eval → gates ≤ s)

/-- Both norms are normalized by the square root of the number of entries. -/
def Witness (ok : (X → Y → Bool) → Prop) (M : Matrix X Y ℝ) (μ t e : ℝ) : Prop :=
  let L := (Fintype.card X : ℝ) * Fintype.card Y
  HasOpNormLe M (t * Real.sqrt L) ∧
  (∀ F, ok F → ∀ x y, 0 ≤ M x y * (boolSign (F x y) : ℝ)) ∧
  ∃ D : Matrix X Y ℝ, HasOpNormLe D (e * Real.sqrt L) ∧ ∀ x y, μ + D x y ≤ |M x y|

theorem Witness.mass_bias (h : Witness ok M μ t e) :
    let L := (Fintype.card X : ℝ) * Fintype.card Y
    (μ - e) * L ≤ ∑ x, ∑ y, |M x y| ∧ |∑ x, ∑ y, M x y| ≤ t * L := by
  intro L
  obtain ⟨hm, _, D, hd, hl⟩ := h
  have ha := abs_sum_matrix_le_of_hasOpNormLe hm
  have hb := abs_sum_matrix_le_of_hasOpNormLe hd
  rw [mul_assoc, Real.mul_self_sqrt (by positivity)] at ha hb
  refine ⟨?_, ha⟩
  have hc := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ => hl x y
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at hc
  unfold L
  linarith only [hc, (abs_le.mp hb).1]

private theorem signed_abs {x : ℝ} {b : Bool} (h : 0 ≤ x * (boolSign b : ℝ)) :
    |x| = x * (boolSign b : ℝ) := by
  rw [← abs_of_nonneg h, abs_mul]
  cases b <;> simp [boolSign]

theorem Witness.floors [Nonempty X] [Nonempty Y] (h : Witness ok M μ t e)
    {st : ℝ} (hs : stairConst (Fintype.card Y) ≤ st)
    (ht : 0 ≤ t) (he : 0 ≤ e) (hgap : t < μ - e)
    (hr : ((rank : ℝ) - 1) * (t + e) < μ)
    (hw : ((weight : ℝ) - 1) * ((1 + st) * t) < μ - e)
    (hg : (2 : ℝ) ^ (gates - 1) * (t + e) < μ) :
    TwoFloors ok rank weight gates := by
  let L := (Fintype.card X : ℝ) * Fintype.card Y
  have hL : 0 < L := by unfold L; positivity
  have hμ : 0 < μ := by linarith
  obtain ⟨ha, hb⟩ := h.mass_bias
  obtain ⟨hm, agree, D, hd, hl⟩ := h
  have hsign (F) (hf : ok F) (x y) : μ + D x y ≤ M x y * (boolSign (F x y) : ℝ) :=
    (hl x y).trans_eq (signed_abs (agree F hf x y))
  have hweight : ∀ {s} (C : ThrOfLTF s X Y), ok C.eval → weight ≤ C.weightSum := by
    intro s C hc
    have hb' : |∑ x, ∑ y, M x y| < ∑ x, ∑ y, |M x y| :=
      hb.trans_lt ((mul_lt_mul_of_pos_right hgap hL).trans_le ha)
    have hf := partial_thrOfLTF_weightSum_biasAware C hm (agree _ hc) hb'
    have hx : stairConst (Fintype.card Y) * (t * Real.sqrt L) * Real.sqrt L ≤ st * (t * L) := by
      rw [mul_assoc, mul_assoc t, Real.mul_self_sqrt hL.le]
      exact mul_le_mul_of_nonneg_right hs (mul_nonneg ht hL.le)
    have hy : |∑ x, ∑ y, M x y| +
        stairConst (Fintype.card Y) * (t * Real.sqrt L) * Real.sqrt L ≤ (1 + st) * t * L := by
      change _ ≤ t * L at hb
      linarith only [hb, hx]
    have hle : μ - e ≤ (C.weightSum : ℝ) * ((1 + st) * t) := by
      apply le_of_mul_le_mul_right _ hL
      rw [mul_assoc (C.weightSum : ℝ)]
      exact ha.trans (hf.trans (mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _)))
    have hp : 0 < (1 + st) * t := pos_of_mul_pos_right (by linarith : 0 <
        (C.weightSum : ℝ) * ((1 + st) * t)) (Nat.cast_nonneg _)
    have hx' := lt_of_mul_lt_mul_right (hw.trans_le hle) hp.le
    have : (weight : ℝ) < (C.weightSum : ℝ) + 1 := by linarith
    exact Nat.le_of_lt_succ (by exact_mod_cast this)
  refine ⟨?_, hweight, ?_, ?_⟩
  · intro F hf
    have hsr := weighted_partial_to_total_signRank_lower
      (ForsterSignRankFloor.isSignMatrix_boolSignMatrix F) hμ hm hd (agree F hf) (hsign F hf)
    rw [← add_mul, ← mul_assoc] at hsr
    have hx := le_of_mul_le_mul_right hsr (Real.sqrt_pos.mpr hL)
    have hy := lt_of_mul_lt_mul_right (hr.trans_le hx) (add_nonneg ht he)
    have : (rank : ℝ) < (signRank (boolSignMatrix F) : ℝ) + 1 := by linarith
    exact Nat.le_of_lt_succ (by exact_mod_cast this)
  · intro s C hc
    simpa only [MajOfLTF.weightSum_toThrOfLTF] using hweight C.toThrOfLTF hc
  · intro s C hc
    by_contra! hlt
    have hx := rectangle_gate_bound C.gates C.top.eval hm hd hμ (hsign C.eval hc)
    exact hg.not_ge (hx.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (by omega)) (add_nonneg ht he)))

omit [Fintype Y] in
/-- Restrict either party's inputs independently, preserving the integer weight sum. -/
theorem TwoFloors.pullback {X' Y' : Type} [Fintype X'] {ok' : (X' → Y' → Bool) → Prop}
    (h : TwoFloors ok rank weight gates) (f : X → X') (g : Y → Y')
    (hfg : ∀ F, ok' F → ok (fun x y => F (f x) (g y))) :
    TwoFloors ok' rank weight gates := by
  obtain ⟨hr, hw, hm, hg⟩ := h
  refine ⟨fun F hf => (hr _ (hfg F hf)).trans ?_, fun C hc => hw (C.comap f g) (hfg _ hc),
    fun C hc => hm (C.comap f g) (hfg _ hc),
    fun C hc => hg (realThrOfLTFComap C f g) (hfg _ hc)⟩
  exact signRank_submatrix_le (ForsterSignRankFloor.isSignMatrix_boolSignMatrix F) f g

end RhoFloor.Frontier.Track69
