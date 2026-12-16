module
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section
noncomputable section
namespace RhoFloor.Track103
open Finset Real Filter Topology

-- One-leg transport, followed by removal of the padding. The table is a
-- completely free parameter, even when the sites are indexed by a group.
theorem transport {I Z T : Type} [DecidableEq I] (price : T → (I → Z) → ℝ)
    (d : Z → Z → ℝ) (t : T) (z : Z) (x : I → Z)
    (pin : price t (fun _ => z) ≤ 0)
    (move : ∀ (y : I → Z) i, price t (Function.update y i (x i)) ≤ price t y + d (x i) (y i))
    (s : Finset I) :
    price t (fun i => if i ∈ s then x i else z) ≤ ∑ i ∈ s, d (x i) z := by
  induction s using Finset.induction_on with
  | empty => simpa using pin
  | @insert i s hi ih =>
    have e : (fun j => if j ∈ insert i s then x j else z) =
        Function.update (fun j => if j ∈ s then x j else z) i (x i) := by
      funext j
      by_cases h : j = i <;> simp [h]
    rw [e,sum_insert hi,add_comm]
    have step := move (fun j => if j ∈ s then x j else z) i
    rw [ite_eq_right hi] at step
    exact step.trans (add_le_add_left ih _)

theorem translation_total {I : Type} [Fintype I] (σ : I → Equiv.Perm I) (cost : I → I → ℝ) :
    (∑ a, ∑ i, cost i (σ i a)) = ∑ j, ∑ i, cost i j := by
  rw [sum_comm]
  simp_rw [fun i => Equiv.sum_comp (σ i) (cost i)]
  exact sum_comm

theorem common_center {I : Type} [Fintype I] [Nonempty I]
    (σ : I → Equiv.Perm I) (cost : I → I → ℝ) {C : ℝ}
    (pay : ∀ a, ∑ i, cost i (σ i a) ≤ C) :
    ∃ j, ∑ i, cost i j ≤ C := by
  have h := sum_le_sum (s := univ) (fun a _ => pay a)
  rw [translation_total] at h
  obtain ⟨j,_,p⟩ := exists_le_of_sum_le univ_nonempty h
  exact ⟨j,p⟩

theorem exterior_ceiling {I Z T : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    (σ : I → Equiv.Perm I) (x y : I → Z) (d : Z → Z → ℝ)
    (hn : ∀ a b, 0 ≤ d a b) {C : ℝ}
    (pay : ∀ a, ∑ i, d (x i) (y (σ i a)) ≤ C) :
    ∃ j, ∀ (s : Finset I) (price : T → (I → Z) → ℝ) (t : T),
      price t (fun _ => y j) ≤ 0 →
      (∀ (f : I → Z) i, price t (Function.update f i (x i)) ≤ price t f + d (x i) (f i)) →
      price t (fun i => if i ∈ s then x i else y j) ≤ C := by
  obtain ⟨j,h⟩ := common_center σ (fun i j => d (x i) (y j)) pay
  refine ⟨j,fun s p t pin move => (transport p d t (y j) x pin move s).trans ?_⟩
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun _ _ _ => hn _ _)).trans h

theorem aggregate {I E : Type} [Fintype I] [Fintype E] (w p : I → ℝ) (cost : I → E → ℝ)
    (cap : E → ℝ) (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, p i ≤ ∑ e, cost i e)
    (budget : ∀ e, ∑ i, w i * cost i e ≤ cap e) :
    ∑ i, w i * p i ≤ ∑ e, cap e := by
  apply (sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (hp i) (hw i)).trans
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_le_sum fun i _ => budget i

-- Fractional paths have total weight one for each request. At least
-- half of each row is far. Compare the resulting path bill with the load.
theorem fractional_bill {I P : Type} [Fintype I] [Fintype P]
    (σ : I → Equiv.Perm I) (w len : I → I → P → ℝ) (dist : I → I → ℝ)
    {radius congestion edges : ℝ}
    (hw : ∀ i j p, 0 ≤ w i j p) (unit : ∀ i j, ∑ p, w i j p = 1)
    (path : ∀ i j p, dist i j ≤ len i j p)
    (far : ∀ i, radius * Fintype.card I / 2 ≤ ∑ j, dist i j)
    (load : ∀ a, ∑ i, ∑ p, w i (σ i a) p * len i (σ i a) p ≤ congestion * edges)
    [Nonempty I] : radius * Fintype.card I / 2 ≤ congestion * edges := by
  have h := sum_le_sum (s := univ) fun a _ => load a
  let c := fun i j => ∑ p, w i j p * len i j p
  rw [translation_total σ c,sum_comm] at h
  have m (i j : I) : dist i j ≤ c i j := by
    simpa [← sum_mul,unit,c] using sum_le_sum (s := univ)
      (fun p _ => mul_le_mul_of_nonneg_left (path i j p) (hw i j p))
  have f := sum_le_sum (s := univ) fun i _ =>
    (far i).trans (sum_le_sum fun j _ => m i j)
  obtain ⟨_,_,b⟩ := exists_le_of_sum_le univ_nonempty (f.trans h)
  exact b

-- The two-legged equality tensor on a nontrivial two-site cut.
theorem cut_tensor :
    let table := fun a b : Bool => decide (a = b)
    let price := fun (f : Bool → Bool) => if f true = f false then (0:ℝ) else 1
    let d := fun a b : Bool => if a = b then (0:ℝ) else 1
    (table true true ∧ ¬table true false) ∧ price id = 1 ∧
    (∀ z, price (fun _ => z) = 0) ∧
    (∀ (f : Bool → Bool) i z, price (Function.update f i z) ≤ price f + d z (f i)) ∧
    ∀ a : Bool, ∑ i : Bool, d i (xor i a) ≤ 2 := by
  refine ⟨by decide,by norm_num,by simp,?_,?_⟩
  · intro f i z
    cases i <;> cases z <;> cases h : f true <;> cases g : f false <;> norm_num [h,g]
  · intro a
    cases a <;> norm_num [Fintype.sum_bool]

end RhoFloor.Track103
