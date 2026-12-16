module
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Topology.Sion
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section
noncomputable section
namespace RhoFloor.Track103
open Finset Real Filter Topology

def laws (I : Type) [Fintype I] : Set (I → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

theorem point_law {I : Type} [Fintype I] [DecidableEq I] (i : I) :
    (fun j => if j = i then (1:ℝ) else 0) ∈ laws I := by
  refine ⟨fun j => by dsimp; split <;> norm_num,by simp⟩

theorem law_space (I : Type) [Fintype I] [Nonempty I] :
    (laws I).Nonempty ∧ Convex ℝ (laws I) ∧ IsCompact (laws I) := by
  classical
  refine ⟨⟨_,point_law (Classical.arbitrary I)⟩,?_,?_⟩
  · intro x hx y hy a b ha hb hab
    refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)),?_⟩
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum,hx.2,hy.2,mul_one,hab]
  · have c : IsClosed (laws I) :=
      (show IsClosed {x : I → ℝ | ∀ i, 0 ≤ x i} by
        rw [Set.ofPred_forall]; exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (by fun_prop : Continuous (fun x : I → ℝ => ∑ i, x i)) continuous_const)
    apply (isCompact_Icc (a := (0 : I → ℝ)) (b := 1)).of_isClosed_subset c
    intro x hx
    exact ⟨hx.1,fun i => (single_le_sum (fun j _ => hx.1 j) (mem_univ i)).trans_eq hx.2⟩

theorem game {E F : Type} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [TopologicalSpace F]
    [AddCommGroup F] [Module ℝ F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    {X : Set E} {Y : Set F} (f : E → F → ℝ)
    (hx : X.Nonempty ∧ Convex ℝ X ∧ IsCompact X)
    (hy : Y.Nonempty ∧ Convex ℝ Y ∧ IsCompact Y)
    (cont : Continuous (Function.uncurry f))
    (left : ∀ a b : ℝ, ∀ x y z, f (a • x + b • y) z = a * f x z + b * f y z)
    (right : ∀ a b : ℝ, ∀ x y z, f x (a • y + b • z) = a * f x y + b * f x z) :
    ∃ x ∈ X, ∃ y ∈ Y, ∀ u ∈ X, ∀ v ∈ Y, f x v ≤ f u y := by
  apply Sion.exists_isSaddlePointOn hx.1 hx.2.1 hx.2.2 _ _ hy.2.1 hy.1 hy.2.2
  · exact fun x _ => (cont.comp (continuous_const.prodMk continuous_id)).continuousOn.upperSemicontinuousOn
  · intro x _
    apply ConcaveOn.quasiconcaveOn
    exact ⟨hy.2.1,fun y _ z _ a b _ _ _ => (right a b x y z).symm.le⟩
  · exact fun y _ => (cont.comp (continuous_id.prodMk continuous_const)).continuousOn.lowerSemicontinuousOn
  · intro y _
    apply ConvexOn.quasiconvexOn
    exact ⟨hx.2.1,fun x _ z _ a b _ _ _ => (left a b x z y).le⟩

-- A zero retained mass means erasure, with reciprocal zero in the reals.
theorem layout_minimax {E L : Type} [Fintype E] [Fintype L] [Nonempty E] [Nonempty L]
    (q : E → ℝ) (r : L → E → ℝ) (b : ℝ) :
    (∀ u ∈ laws E, ∃ l, (∑ e, u e * (q e / r l e)) ≤ b) ↔
    ∃ p ∈ laws L, ∀ e, (∑ l, p l * (q e / r l e)) ≤ b := by
  classical
  let f (p : L → ℝ) (u : E → ℝ) := ∑ l, ∑ e, p l * u e * (q e / r l e)
  constructor
  · intro h
    obtain ⟨p,hp,u,hu,s⟩ := game f (law_space L) (law_space E)
      (by unfold Function.uncurry f; fun_prop)
      (by intros; simp only [f,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,sum_add_distrib,
        mul_assoc, mul_sum])
      (by intros; simp only [f,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,add_mul,
        sum_add_distrib,mul_sum]; congr 1 <;> apply sum_congr rfl <;> intros <;>
        apply sum_congr rfl <;> intros <;> ring)
    obtain ⟨l,hl⟩ := h u hu
    refine ⟨p,hp,fun e => ?_⟩
    have a := s _ (point_law l) _ (point_law e)
    simpa [f,ite_mul,mul_ite] using a.trans (show f _ u ≤ b from by
      simp [f,ite_mul]; exact hl)
  · rintro ⟨p,hp,h⟩ u hu
    have a : (∑ e, u e * (∑ l, p l * (q e / r l e))) ≤ ∑ e, u e * b :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hu.1 i)
    simp only [mul_sum,← sum_mul,hu.2,one_mul] at a
    rw [sum_comm] at a
    by_contra! bad
    have b' : (∑ l, p l * b) < ∑ l, p l * (∑ e, u e * (q e / r l e)) := by
      have pos : ∃ l ∈ univ, 0 < p l := by
        by_contra! no
        have h := sum_nonpos no
        rw [hp.2] at h
        norm_num at h
      obtain ⟨l,hl,hpos⟩ := pos
      exact sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (bad i).le (hp.1 i))
        ⟨l,hl,mul_lt_mul_of_pos_left (bad l) hpos⟩
    rw [← sum_mul,hp.2,one_mul] at b'
    simp_rw [mul_sum, mul_left_comm (p _) (u _)] at b'
    exact (not_lt.mpr a) b'

theorem proportional {L : Type} [Fintype L] [Nonempty L] [DecidableEq L]
    (keep : L) {q δ : ℝ} (hq : 0 < q) (hδ : δ < 1) (r : L → ℝ)
    (killed : ∀ l, l ≠ keep → r l = 0) (common : (1-δ)*q ≤ r keep) :
    ∑ l, (Fintype.card L : ℝ)⁻¹ * (q / r l) ≤ 1 / (Fintype.card L * (1-δ)) := by
  rw [Fintype.sum_eq_single keep]
  · have pos : 0 < 1-δ := by linarith
    have card : 0 < (Fintype.card L : ℝ) := by exact_mod_cast Fintype.card_pos
    have p := (mul_pos pos hq).trans_le common
    field_simp
    linarith
  · intro l hl
    simp [killed l hl]

theorem two_groups :
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 → min u (2*(1-u)) ≤ 2/3) ∧
    (∀ p : ℝ, max p (2*(1-p)) ≥ 2/3) ∧
    max (2/3:ℝ) (2*(1-2/3)) = 2/3 ∧
    max (1/2:ℝ) (2*(1-1/2)) = 1 ∧ (2/3:ℝ) < 1 := by
  refine ⟨fun u _ _ => ?_,fun p => ?_,by norm_num,by norm_num,by norm_num⟩
  · rw [min_le_iff]; by_cases h : u ≤ 2/3 <;> grind
  · rw [ge_iff_le,le_max_iff]; by_cases h : p ≤ 2/3 <;> grind

theorem weighted_pullback {L : Type} [Fintype L] (p r x : L → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hr : ∀ i, 0 ≤ r i) (erase : ∀ i, r i = 0 → x i = 0)
    {q b : ℝ} (hq : 0 ≤ q) (price : (∑ i, p i * (q / r i)) ≤ b) :
    q * (∑ i, p i * x i)^2 ≤ b * ∑ i, p i * r i * (x i)^2 := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun i => √(p i) / √(r i))
    (fun i => √(p i) * √(r i) * x i)
  have e (i) : √(p i) / √(r i) * (√(p i) * √(r i) * x i) = p i * x i := by
    by_cases z : r i = 0
    · simp [erase i z]
    have a := sqrt_pos.mpr (lt_of_le_of_ne (hr i) (Ne.symm z))
    field_simp
    rw [sq_sqrt (hp i),mul_comm]
  simp_rw [e,div_pow,mul_pow,sq_sqrt (hp _),sq_sqrt (hr _)] at h
  apply (mul_le_mul_of_nonneg_left h hq).trans
  rw [← mul_assoc,mul_sum _ _ q]
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (hp i) (hr i)) (sq_nonneg _))
  simpa only [div_eq_mul_inv,mul_left_comm q,mul_assoc] using price

end RhoFloor.Track103
