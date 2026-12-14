module

public import RhoFloor.Cat0TrivalentTransfers

/-! Weighted filling prices, cone boundaries and the Möbius ladder. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.Frontier.Track49

open Finset RhoFloor.BitTensorGauge RhoFloor.Cat0TrivalentTransfers

variable {N m : ℕ}

/-- Natural multiplicities include both ordinary multisets and indicator chains. -/
def triUsage (fill : Fin N → Fin N → Fin N → Fin m → ℕ) (e : Fin m) : ℕ :=
  ∑ o, ∑ u, ∑ v, fill o u v e

/-- The counting argument works for any cycle type and only uses the filling
inequality. For a binary chain use its zero-one multiplicities. -/
theorem universal_2d_filling_congestion_ceiling {Z : Type} (hN : 0 < N)
    (z : Fin N → Fin N → Fin N → Z) (fill : Fin N → Fin N → Fin N → Fin m → ℕ)
    (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e) (A : Z → ℝ)
    (ha : ∀ o u v, A (z o u v) ≤ ∑ e, (fill o u v e : ℝ) * w e)
    (κ : ℝ) (hc : ∀ e, (triUsage fill e : ℝ) ≤ κ * (N : ℝ)^2)
    (H : ℝ) (hs : ∀ o u, H ≤ ∑ v, A (z o u v)) :
    H ≤ κ * ∑ e, w e := by
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < (N : ℝ)^2 by positivity)
  calc
    (N : ℝ)^2 * H = ∑ _o : Fin N, ∑ _u : Fin N, H := by simp [sq, mul_assoc]
    _ ≤ ∑ o, ∑ u, ∑ v, A (z o u v) :=
      sum_le_sum fun o _ => sum_le_sum fun u _ => hs o u
    _ ≤ ∑ o, ∑ u, ∑ v, ∑ e, (fill o u v e : ℝ) * w e :=
      sum_le_sum fun o _ => sum_le_sum fun u _ => sum_le_sum fun v _ => ha o u v
    _ = ∑ e, (triUsage fill e : ℝ) * w e := by
      simp only [triUsage, Nat.cast_sum, sum_mul]
      rw [sum_comm (γ := Fin m)]
      refine sum_congr rfl fun o _ => ?_
      rw [sum_comm (γ := Fin m)]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ e, κ * (N : ℝ)^2 * w e := sum_le_sum fun e _ =>
      mul_le_mul_of_nonneg_right (hc e) (hw e)
    _ = _ := by rw [← mul_sum]; ring

abbrev Routing (N m : ℕ) := Fin N → Fin N → List (Fin m × Bool)

def coneRaw (walk : Routing N m) (o u v : Fin N) (e : Fin m) : ℕ :=
  let count := fun i j => (walk i j).countP (fun p => decide (p.1 = e))
  count o u + count u v + count v o

def coneF2 (walk : Routing N m) (o u v : Fin N) (e : Fin m) : ℕ :=
  coneRaw walk o u v e % 2

theorem cone_raw_usage (walk : Routing N m) (e : Fin m) :
    triUsage (coneRaw walk) e = 3 * N * edgeUsage walk e := by
  let c := fun i j => (walk i j).countP (fun p => decide (p.1 = e))
  have rot : (∑ o, ∑ _u : Fin N, ∑ v, c v o) = N * edgeUsage walk e := by
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum]
    rw [sum_comm]
    rfl
  unfold triUsage coneRaw
  simp only [sum_add_distrib]
  rw [show (∑ o, ∑ _u : Fin N, ∑ v, c v o) = _ from rot]
  simp only [edgeUsage, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum]
  ring

theorem cone_lift_2d_congestion_le_three_mul_1d (walk : Routing N m) (κ : ℝ)
    (hc : ∀ e, (edgeUsage walk e : ℝ) ≤ κ * N) (e : Fin m) :
    (triUsage (coneF2 walk) e : ℝ) ≤ triUsage (coneRaw walk) e ∧
    (triUsage (coneRaw walk) e : ℝ) ≤ 3 * κ * (N : ℝ)^2 := by
  constructor
  · exact Nat.cast_le.mpr (sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
      sum_le_sum fun _ _ => Nat.mod_le _ _)
  rw [cone_raw_usage]
  push_cast
  calc
    _ ≤ 3 * (N : ℝ) * (κ * N) := mul_le_mul_of_nonneg_left (hc e) (by positivity)
    _ = _ := by ring

theorem cone_price_ceiling {Z : Type} (hN : 0 < N) (walk : Routing N m) (κ : ℝ)
    (hc : ∀ e, (edgeUsage walk e : ℝ) ≤ κ * N)
    (z : Fin N → Fin N → Fin N → Z) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e)
    (A : Z → ℝ) (ha : ∀ o u v, A (z o u v) ≤ ∑ e, (coneRaw walk o u v e : ℝ) * w e)
    (H : ℝ) (hs : ∀ o u, H ≤ ∑ v, A (z o u v)) :
    H ≤ 3 * κ * ∑ e, w e :=
  universal_2d_filling_congestion_ceiling hN z (coneRaw walk) w hw A ha _
    (fun e => (cone_lift_2d_congestion_le_three_mul_1d walk κ hc e).2) H hs

theorem cone_f2_price_ceiling {Z : Type} (hN : 0 < N) (walk : Routing N m) (κ : ℝ)
    (hc : ∀ e, (edgeUsage walk e : ℝ) ≤ κ * N)
    (z : Fin N → Fin N → Fin N → Z) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e)
    (A : Z → ℝ) (ha : ∀ o u v, A (z o u v) ≤ ∑ e, (coneF2 walk o u v e : ℝ) * w e)
    (H : ℝ) (hs : ∀ o u, H ≤ ∑ v, A (z o u v)) :
    H ≤ 3 * κ * ∑ e, w e := by
  refine universal_2d_filling_congestion_ceiling hN z (coneF2 walk) w hw A ha _ ?_ H hs
  intro e
  obtain ⟨hr, hb⟩ := cone_lift_2d_congestion_le_three_mul_1d walk κ hc e
  exact hr.trans hb

/-- Even one face per filling allows usage N³ on a single triangle. -/
theorem concentrated_usage (N : ℕ) :
    triUsage (fun (_ _ _ : Fin N) (e : Fin (N+1)) => if e = 0 then 1 else 0) 0 = N^3 := by
  simp [triUsage]; ring

/-- The cone boundary in base-edge and spoke coordinates. -/
def coneBoundary {V : Type} [DecidableEq V] (E : Fin m → V × V) (c : Fin m → ZMod 2) :
    (Fin m → ZMod 2) × (V → ZMod 2) :=
  (c, fun x => ∑ e, c e * ((if (E e).1 = x then 1 else 0) +
    (if (E e).2 = x then 1 else 0)))

/-- In base-edge and spoke coordinates a cycle has spoke vector equal
to the incidence boundary of its base edges. Its base coefficients fill it. -/
theorem cone_cycle_filled {V : Type} [DecidableEq V] (E : Fin m → V × V)
    (c : Fin m → ZMod 2) (s : V → ZMod 2)
    (h : ∀ x, s x + ∑ e, c e * ((if (E e).1 = x then 1 else 0) +
      (if (E e).2 = x then 1 else 0)) = 0) :
    coneBoundary E c = (c,s) := by
  refine Prod.ext rfl (funext fun x => ?_)
  change (coneBoundary E c).2 x = s x
  have hh : s x + (coneBoundary E c).2 x = 0 := h x
  have hz : ∀ a : ZMod 2, -a = a := by decide
  exact ((eq_neg_of_add_eq_zero_left hh).trans (hz _)).symm

private lemma twice (a : ZMod 2) : a + a = 0 := by revert a; decide

private lemma walk_boundary {V : Type} [DecidableEq V] (E : Fin m → V × V)
    (x : V) (s : List (Fin m × Bool)) (u v : V) (h : IsWalk E u v s) :
    (coneBoundary E (fun e => (s.countP (fun p => decide (p.1 = e)) : ZMod 2))).2 x =
      (if u = x then 1 else 0) + (if v = x then 1 else 0) := by
  induction s generalizing u with
  | nil =>
    simp only [IsWalk] at h
    simp [coneBoundary, h, twice]
  | cons p s ih =>
    obtain ⟨e, rev⟩ := p
    rw [IsWalk] at h
    obtain ⟨rfl, hr⟩ := h
    specialize ih _ hr
    simp only [coneBoundary] at ih ⊢
    simp only [List.countP_cons, decide_eq_true_eq, Nat.cast_add, add_mul, sum_add_distrib,
      ih, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul,
      sum_ite_eq, mem_univ, ite_true]
    cases rev <;> simp only [orientedEdge, Bool.false_eq_true, ite_false, ite_true] <;>
      grind [twice]

theorem cone_fills_walk_cycle {V : Type} [DecidableEq V] (E : Fin m → V × V)
    (term : Fin N → V) (walk : Routing N m) (hw : ∀ i j, IsWalk E (term i) (term j) (walk i j))
    (o u v : Fin N) :
    coneBoundary E (fun e => (coneF2 walk o u v e : ZMod 2)) =
      ((fun e => (coneRaw walk o u v e : ZMod 2)), 0) := by
  simp only [coneF2, ZMod.natCast_mod]
  refine Prod.ext rfl (funext fun x => ?_)
  have step := fun i j => walk_boundary E x _ _ _ (hw i j)
  simp only [coneBoundary] at step
  simp only [coneBoundary, coneRaw, Nat.cast_add, add_mul, sum_add_distrib, step, Pi.zero_apply]
  grind [twice]

private theorem reduced_usage_table (e : Fin 24) :
    triUsage (coneF2 mobius16Walk) e = if e.val < 16 then 936 else 588 := by
  fin_cases e <;> decide +kernel

/-- Maxima over the 24 cone triangles, routed on the 16 base terminals. -/
theorem cone_mobius16_exact_2d_congestion_cert :
    (∀ s t, IsWalk mobius16Edges s t (mobius16Walk s t)) ∧
    (∀ e, triUsage (coneRaw mobius16Walk) e ≤ 1536) ∧
    triUsage (coneRaw mobius16Walk) 0 = 1536 ∧
    (∀ e, triUsage (coneF2 mobius16Walk) e ≤ 936) ∧
    triUsage (coneF2 mobius16Walk) 0 = 936 ∧
    (1536 : ℚ) / 16^2 = 6 ∧ (936 : ℚ) / 16^2 = 117/32 := by
  obtain ⟨hw, h, h0⟩ := mobius16_all_to_all_congestion_le_two
  refine ⟨hw, fun e => ?_, ?_, fun e => ?_, ?_, by norm_num, by norm_num⟩
  · rw [cone_raw_usage]; specialize h e; omega
  · rw [cone_raw_usage, h0]
  · rw [reduced_usage_table]; split <;> decide
  · rw [reduced_usage_table]; rfl

/-! On the complete two-skeleton every symmetric cocycle is a cut. On the
six-vertex projective plane a cocycle separates a closed triangle from the
span of the ten boundaries. Edges in chains are unordered. -/

theorem complete_skeleton_cocycle_cut (f : Fin 6 → Fin 6 → ZMod 2)
    (hs : ∀ i j, f i j = f j i)
    (h : ∀ i j k, f i j + f j k + f k i = 0) :
    ∃ g : Fin 6 → ZMod 2, ∀ i j, f i j = g i + g j := by
  refine ⟨f 0, fun i j => ?_⟩
  have hh := h 0 i j
  rw [hs j 0] at hh
  grind [twice]

def rpFaces : Finset (Fin 6 × Fin 6 × Fin 6) :=
  {(0,1,2),(0,2,3),(0,3,4),(0,4,5),(0,5,1),(1,2,4),(2,3,5),(3,4,1),(4,5,2),(5,1,3)}

def triangleChain (t : Fin 6 × Fin 6 × Fin 6) : Sym2 (Fin 6) → ZMod 2 :=
  Pi.single s(t.1,t.2.1) 1 + Pi.single s(t.2.1,t.2.2) 1 + Pi.single s(t.2.2,t.1) 1

theorem rp2_unfillable_cycle :
    (∀ x : Fin 6, ∑ e, triangleChain (0,1,3) e * (if x ∈ e then 1 else 0) = 0) ∧
    triangleChain (0,1,3) ∉ Submodule.span (ZMod 2) (triangleChain '' (rpFaces : Set _)) := by
  let dual : Sym2 (Fin 6) → ZMod 2 := fun e =>
    if e ∈ ({s(1,3),s(2,4),s(3,5),s(4,1),s(5,2)} : Finset (Sym2 (Fin 6))) then 1 else 0
  let pair : (Sym2 (Fin 6) → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun c => ∑ e, c e * dual e
      map_add' := by intros; simp [add_mul, sum_add_distrib]
      map_smul' := by intros; simp [mul_sum, mul_assoc] }
  have eval (t : Fin 6 × Fin 6 × Fin 6) : pair (triangleChain t) =
      dual s(t.1,t.2.1) + dual s(t.2.1,t.2.2) + dual s(t.2.2,t.1) := by
    simp [pair, triangleChain, Pi.single_apply, add_mul, sum_add_distrib, ite_mul]
  constructor
  · intro x
    simp [triangleChain, Pi.single_apply]
    fin_cases x <;> decide
  · have hz : Submodule.span (ZMod 2) (triangleChain '' (rpFaces : Set _)) ≤
        LinearMap.ker pair := by
      apply Submodule.span_le.mpr
      rintro _ ⟨t, ht, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, eval]
      change t ∈ rpFaces at ht
      simp only [rpFaces, mem_insert, mem_singleton] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold dual <;> decide
    intro hm
    have he := LinearMap.mem_ker.mp (hz hm)
    rw [eval] at he
    exact (by unfold dual; decide : (dual s(0,1) + dual s(1,3) + dual s(3,0)) ≠ 0) he

end RhoFloor.Frontier.Track49
