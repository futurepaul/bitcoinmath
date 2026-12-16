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

/-- In the unchanged case branch on A. An already determined test costs no split. -/
def query (α β A B : ZMod 2) : ZMod 2 :=
  if α = 0 ∧ β = 0 then A else β*A + α*B

def deltaBit (α β c : ZMod 2) : ZMod 2 :=
  if α = 0 ∧ β = 0 then 0 else c + α*β

/-- Coefficients u,v work simultaneously on every point in the branch.
In the both-changed case the restriction of AB is (1+c)A. -/
theorem paired_pinning :
    ∀ α β c : ZMod 2, ∃ u v : ZMod 2, ∀ A B : ZMod 2, query α β A B = c →
      A*B = u*A + v*B ∧ (A+α)*(B+β) = u*A + v*B + deltaBit α β c ∧
      (A+α)*(B+β) + A*B = β*A + α*B + α*β := by
  unfold query deltaBit
  decide

theorem paired_affine {X : Type} (A B : X → ZMod 2) (α β c : ZMod 2) :
    ∃ u v d : ZMod 2, ∀ x, query α β (A x) (B x) = c →
      A x * B x = u*A x + v*B x ∧
      (A x+α)*(B x+β) = u*A x + v*B x + d ∧
      (A x+α)*(B x+β) + A x * B x = d := by
  obtain ⟨u,v,h⟩ := paired_pinning α β c
  refine ⟨u,v,deltaBit α β c,fun x hx => ?_⟩
  obtain ⟨l,r,_⟩ := h _ _ hx
  refine ⟨l,r,?_⟩
  rw [l,r,add_right_comm,CharTwo.add_self_eq_zero,zero_add]

def signedBit (v : ZMod 2) : ℤ := if v = 0 then 1 else -1

theorem gauss_eliminate :
    ∀ U V C : ZMod 2,
      (∑ a : ZMod 2, ∑ b : ZMod 2, signedBit (a*b+a*U+b*V+C)) =
        2 * signedBit (C+U*V) := by
  unfold signedBit
  decide

/-- A nonconstant split removes one dimension by rank-nullity. -/
theorem pin_dimension {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] (A : V →ₗ[ZMod 2] ZMod 2) (h : A ≠ 0) :
    finrank (ZMod 2) (LinearMap.ker A) + 1 = finrank (ZMod 2) V := by
  have k := A.finrank_range_add_finrank_ker
  have l := Submodule.finrank_le A.range
  rw [finrank_self] at l
  have p : finrank (ZMod 2) A.range ≠ 0 := fun e =>
    h (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp e))
  omega

/-- For either statistic, charge each real branch to a fresh processed
gate and a lost dimension. Skips are free. One code per visited leaf. -/
theorem explicit_upper {L : Type} [Fintype L] (s n : ℕ)
    (paths : L → Fin s → Bool) (points : L → Fin n → Bool)
    (hp : Function.Injective paths) (hx : Function.Injective points) :
    Fintype.card L ≤ 2^min s n := by
  have a := Fintype.card_le_of_injective paths hp
  have b := Fintype.card_le_of_injective points hx
  simp at a b
  rcases le_total s n with h | h
  · simpa [min_eq_left h]
  · simpa [min_eq_right h]

/-- Track an arbitrary number of skipped gates by allowing a loss of zero. -/
theorem residual_codimension (width : ℕ → ℕ) (d r : ℕ)
    (pin : ∀ i < d, width i ≤ width (i+1) + 1)
    (large : r + d ≤ width 0) : r ≤ width d := by
  have drop : ∀ i ≤ d, r + (d-i) ≤ width i := by
    intro i
    induction i with
    | zero => intro; simpa using large
    | succ i step =>
      intro hi
      have a := step (by omega)
      have b := pin i (by omega)
      omega
  simpa using drop d le_rfl

/-- Every tile contains an erroneous point, with disjointness ensuring
that a changed word bit is counted at most once. -/
theorem edit_tiling {X I : Type} [Nonempty X] [DecidableEq X] (errors : Finset X)
    (tiles : Finset I) (T : I → Finset X) (r : ℕ)
    (size : ∀ i ∈ tiles, (T i).card = 2^r)
    (apart : ∀ i ∈ tiles, ∀ j ∈ tiles, ∀ x ∈ T i, x ∈ T j → i = j)
    (hit : ∀ i ∈ tiles, ∃ x ∈ T i, x ∈ errors) :
    (tiles.biUnion T).card ≤ errors.card * 2^r := by
  classical
  choose! point hp he using hit
  have h : tiles.card ≤ errors.card :=
    card_le_card_of_injOn point (fun i hi => he i hi)
      (fun i hi j hj e => apart i hi j hj _ (hp i hi) (e.symm ▸ hp j hj))
  exact (card_biUnion_le_card_mul tiles T _ (fun i hi => (size i hi).le)).trans
    (Nat.mul_le_mul_right _ h)

theorem leaf_cover {X I : Type} [DecidableEq X] (leaves : Finset I) (cells : I → Finset X)
    (width : I → ℕ) (n r d : ℕ) (size : ∀ i ∈ leaves, (cells i).card = 2^width i)
    (forbidden : ∀ i ∈ leaves, width i < r+d)
    (mass : 2^n ≤ (leaves.biUnion cells).card) :
    2^n ≤ leaves.card * 2^(r+d-1) := by
  apply mass.trans
  apply card_biUnion_le_card_mul
  intro i hi
  rw [size i hi]
  have := forbidden i hi
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- The variable x measures hard live coordinates per original coordinate.
Allow fixed slack in the construction and vanishing loss in the leaf count.
At c=1 this proves only a leading exponent. -/
theorem exponent_squeeze (c α : ℝ) (ha : 0 ≤ α)
    (upper : α ≤ min c 1)
    (pad : ∀ x ε : ℝ, 0 < x → x < 1 → 0 < ε → (1+ε)*x < c → x-ε ≤ α) :
    α = min c 1 := by
  apply le_antisymm upper
  by_contra! lt
  let x := (α + min c 1)/2
  have xp : 0 < x := by unfold x; linarith
  have xs : x < 1 := by unfold x; linarith [min_le_right c 1]
  have xc : x < c := by unfold x; linarith [min_le_left c 1]
  have xa : α < x := by unfold x; linarith
  let ε := min (x-α) (c-x) / 2
  have ep : 0 < ε := half_pos (lt_min (by linarith) (by linarith))
  have bound : (1+ε)*x < c := by
    have e : 2*ε ≤ c-x := by unfold ε; linarith [min_le_right (x-α) (c-x)]
    nlinarith
  have l := pad x ε xp xs ep bound
  unfold ε at l
  linarith [min_le_left (x-α) (c-x)]

theorem leaf_exponents (c single paired : ℝ)
    (nonneg : 0 ≤ single ∧ 0 ≤ paired)
    (upper : single ≤ min c 1 ∧ paired ≤ min c 1)
    (hard : ∀ x ε : ℝ, 0 < x → x < 1 → 0 < ε → (1+ε)*x < c →
      x-ε ≤ single ∧ x-ε ≤ paired) :
    single = min c 1 ∧ paired = min c 1 :=
  ⟨exponent_squeeze c single nonneg.1 upper.1
    (fun x e a b d f => (hard x e a b d f).1),
   exponent_squeeze c paired nonneg.2 upper.2
    (fun x e a b d f => (hard x e a b d f).2)⟩

theorem asymmetric_charge {I : Type} (s : Finset I) (w err : I → ℝ) (B : ℝ)
    (pos : 0 < B) (mass : ∑ i ∈ s, |w i| ≤ B)
    (bit : ∀ i ∈ s, |err i| ≤ 1/(8*B)) :
    |∑ i ∈ s, w i * err i| ≤ 1/8 := by
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i ∈ s, |w i| * (1/(8*B)) := by
      apply sum_le_sum
      intro i hi
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (bit i hi) (abs_nonneg _)
    _ = (∑ i ∈ s, |w i|) * (1/(8*B)) := by rw [sum_mul]
    _ ≤ B * (1/(8*B)) := mul_le_mul_of_nonneg_right mass (by positivity)
    _ = _ := by field_simp

theorem rejection_gap (trueCost estimate : ℝ) (err : |estimate-trueCost| ≤ 1/8) :
    (trueCost < 1/8 → estimate < 1/4) ∧ (1/2 ≤ trueCost → 1/4 < estimate) := by
  rw [abs_le] at err
  constructor <;> intro <;> linarith

theorem pin_examples :
    (∀ i < 2, 5 - i ≤ 5 - (i+1) + 1) ∧
    (∀ x ε : ℝ, 0 < x → x < 1 → 0 < ε → (1+ε)*x < 1/2 →
      x-ε ≤ 1/2 ∧ x-ε ≤ 1/2) ∧
    |(1:ℝ)/16| ≤ 1/(8*2) := by
  refine ⟨by intros; omega, ?_, by norm_num⟩
  intro x ε hx _ he h
  constructor <;> nlinarith

end RhoFloor.Track99
