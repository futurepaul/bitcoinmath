module

-- Adapted from Tracks 99 and 102, with the finite estimates used in Seam 20A.

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

@[expose] public section
open Finset Module
namespace RhoFloor.Track105

/-- Squarefree graded lex order. Larger indices represent more significant bits. -/
def lowerTerm (a b : Finset ℕ) : Prop :=
  a.card < b.card ∨ (a.card = b.card ∧ (∑ i ∈ a, 2^i : ℕ) < ∑ i ∈ b, 2^i)

theorem leading_union (a b p q : Finset ℕ) (hp : a = p ∨ lowerTerm a p)
    (hq : b = q ∨ lowerTerm b q) (dis : Disjoint p q) (other : (a,b) ≠ (p,q)) :
    lowerTerm (a ∪ b) (p ∪ q) := by
  have n := card_union_le a b
  have w := sum_union_inter (s₁ := a) (s₂ := b) (f := fun i => (2 : ℕ)^i)
  unfold lowerTerm at *
  rw [card_union_of_disjoint dis, sum_union dis]
  rcases hp with rfl | h | h <;> rcases hq with rfl | k | k
  · exact (other rfl).elim
  all_goals omega

/-- In the Boolean convolution only the original leading pair survives at this column. -/
theorem leading_coefficient (P Q : Finset (Finset ℕ)) (p q : Finset ℕ)
    (hp : p ∈ P) (hq : q ∈ Q) (dis : Disjoint p q)
    (lp : ∀ a ∈ P, a = p ∨ lowerTerm a p) (lq : ∀ b ∈ Q, b = q ∨ lowerTerm b q) :
    (∑ ab ∈ P ×ˢ Q, if ab.1 ∪ ab.2 = p ∪ q then (1 : ZMod 2) else 0) = 1 := by
  rw [sum_eq_single_of_mem (p,q) (mem_product.mpr ⟨hp,hq⟩)]
  · simp
  rintro ⟨a,b⟩ hab ne
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  have lt := leading_union a b p q (lp a ha) (lq b hb) dis ne
  exact ite_eq_right (fun eq => by rw [eq] at lt; simp [lowerTerm] at lt)

variable {X : Type} [DecidableEq X]

/-- P3-01. Every candidate q must be disjoint from p. The distinct q's
are counted individually and may overlap each other. U is the current pivot set. -/
def missingPairs (p : Finset X) (Q U : Finset (Finset X)) : Finset (Finset X) :=
  Q.filter (fun q => Disjoint p q ∧ p ∪ q ∉ U)

def deficient (t : ℕ) (p : Finset X) (Q U : Finset (Finset X)) : Prop :=
  2*t ≤ (missingPairs p Q U).card

theorem deficiency_mono (t : ℕ) (p : Finset X) (Q U U' : Finset (Finset X))
    (inc : U ⊆ U') (h : deficient t p Q U') : deficient t p Q U := by
  refine h.trans (card_le_card ?_)
  intro q hq
  obtain ⟨a,b,c⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨a,b,fun k => c (inc k)⟩

theorem overlapping_candidates :
    deficient 1 ({0,1} : Finset ℕ) {{2,3},{2,4}} ∅ ∧
    ¬ Disjoint ({2,3} : Finset ℕ) {2,4} := by
  unfold deficient missingPairs
  decide

theorem distinct_extensions (p : Finset X) (Q U : Finset (Finset X)) :
    ((missingPairs p Q U).image (fun q => p ∪ q)).card = (missingPairs p Q U).card := by
  apply card_image_of_injOn
  intro a ha b hb h
  have da := disjoint_left.mp (mem_filter.mp ha).2.1
  have db := disjoint_left.mp (mem_filter.mp hb).2.1
  change p ∪ a = p ∪ b at h
  ext x
  have e : x ∈ p ∪ a ↔ x ∈ p ∪ b := by rw [h]
  simp only [mem_union] at e
  by_cases hx : x ∈ p
  · simp [da hx, db hx]
  · simpa [hx] using e

/-- The t-low masks in each coset cost at most one trial out of 2^(2t).
Each other mask costs at most 2^(-t) by rank-nullity. -/
theorem deficient_failure (t : ℕ) (f : ℕ → ℝ) (bad : Finset ℕ)
    (one : bad.card ≤ 1) (bound : ∀ i < 2^(2*t), f i ≤ 1)
    (high : ∀ i < 2^(2*t), i ∉ bad → f i ≤ 1 / 2^t) :
    (∑ i ∈ range (2^(2*t)), f i) / (2:ℝ)^(2*t) ≤ 1/2^(2*t) + 1/2^t := by
  let s := range (2^(2*t))
  have le : (∑ i ∈ s, f i) ≤ ∑ i ∈ s, (1/(2:ℝ)^t + if i ∈ bad then 1 else 0) := by
    apply sum_le_sum
    intro i hi
    split_ifs with h
    · exact (bound i (mem_range.mp hi)).trans (le_add_of_nonneg_left (by positivity))
    · simpa using high i (mem_range.mp hi) h
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_boole] at le
  have c : ((s.filter (· ∈ bad)).card : ℝ) ≤ 1 := by
    exact_mod_cast (card_le_card (show s.filter (· ∈ bad) ⊆ bad from
      fun _ h => (mem_filter.mp h).2)).trans one
  unfold s at *
  rw [card_range, Nat.cast_pow, Nat.cast_ofNat] at le
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 2^(2*t))).mpr
  rw [add_mul, div_mul_cancel₀ _ (by positivity)]
  linarith

/-- One counting argument for both growth and selector multiplication.
The list C u encodes the possible right factors of union u. -/
theorem union_count (P : Finset (Finset X)) (Q : Finset X → Finset (Finset X))
    (U : Finset (Finset X)) (C : Finset X → Finset (Finset X))
    (k m : ℕ) (many : ∀ p ∈ P, k ≤ (Q p).card)
    (maps : ∀ p ∈ P, ∀ q ∈ Q p, Disjoint p q ∧ p ∪ q ∈ U ∧ q ∈ C (p ∪ q))
    (fibers : ∀ u ∈ U, (C u).card ≤ m) :
    P.card * k ≤ m * U.card := by
  let code := fun x : Σ _ : Finset X, Finset X => x.1 ∪ x.2
  have step : ∀ x ∈ P.sigma Q, code x ∈ U := by
    intro x hx
    obtain ⟨a,b⟩ := mem_sigma.mp hx
    exact (maps _ a _ b).2.1
  have recover : ∀ x ∈ P.sigma Q, code x \ x.2 = x.1 := by
    intro x hx
    obtain ⟨a,b⟩ := mem_sigma.mp hx
    have d := disjoint_left.mp (maps _ a _ b).1
    ext y
    simp only [code, mem_sdiff, mem_union]
    specialize d (a := y)
    tauto
  calc
    _ ≤ (P.sigma Q).card := by
      rw [card_sigma, ← smul_eq_mul]
      exact card_nsmul_le_sum _ _ _ many
    _ ≤ _ := by
      apply card_le_mul_card_image_of_maps_to step
      intro u hu
      apply le_trans _ (fibers u hu)
      apply card_le_card_of_injOn (fun x => x.2)
      · intro x hx
        obtain ⟨a,b⟩ := mem_filter.mp hx
        obtain ⟨c,d⟩ := mem_sigma.mp a
        rw [← b]
        exact (maps _ c _ d).2.2
      · rintro ⟨p,q⟩ hp ⟨r,s⟩ hr e
        change q = s at e
        subst s
        obtain ⟨a,b⟩ := mem_filter.mp hp
        obtain ⟨c,d⟩ := mem_filter.mp hr
        have eq : p = r := (recover _ a).symm.trans
          ((congrArg (fun v => v \ q) (b.trans d.symm)).trans (recover _ c))
        rw [eq]

theorem pivot_growth (P good U : Finset (Finset X)) (Q : Finset X → Finset (Finset X))
    (j budget k : ℕ) (rows : P.card ≤ 2 * good.card) (density : budget ≤ 2*k)
    (many : ∀ p ∈ good, k ≤ (Q p).card)
    (products : ∀ p ∈ good, ∀ q ∈ Q p, Disjoint p q ∧ p ∪ q ∈ U ∧ q.card = 2)
    (degree : ∀ u ∈ U, u.card = 2*j+2) :
    P.card * budget ≤ 4 * (2*j+2).choose 2 * U.card := by
  have h := union_count good Q U (fun u => u.powersetCard 2) k ((2*j+2).choose 2) many
    (by
      intro p hp q hq
      obtain ⟨a,b,c⟩ := products p hp q hq
      exact ⟨a,b,mem_powersetCard.mpr ⟨subset_union_right,c⟩⟩)
    (by intro u hu; simp [degree u hu])
  nlinarith [Nat.mul_le_mul rows density]

/-- For Seam 19A equation (2), remove the common selector support before counting.
Each distinct remaining union supplies one independent restricted column. -/
theorem selector_span (P U : Finset (Finset X)) (Q : Finset X → Finset (Finset X))
    (J k dimension : ℕ) (first : k ≤ P.card) (second : ∀ p ∈ P, k ≤ (Q p).card)
    (hits : ∀ p ∈ P, ∀ q ∈ Q p, Disjoint p q ∧ p ∪ q ∈ U)
    (degree : ∀ u ∈ U, u.card = 4*J) (indep : U.card ≤ dimension) :
    k^2 ≤ 2^(4*J) * dimension := by
  have h := union_count P Q U powerset k (2^(4*J)) second
    (by
      intro p hp q hq
      obtain ⟨a,b⟩ := hits p hp q hq
      exact ⟨a,b,mem_powerset.mpr subset_union_right⟩)
    (by intro u hu; simp [degree u hu])
  rw [sq]
  exact (Nat.mul_le_mul_right k first).trans (h.trans (Nat.mul_le_mul_left _ indep))

theorem growth_example :
    (∀ p ∈ ({{0,1}} : Finset (Finset ℕ)), ∀ q ∈ ({{2,3}} : Finset (Finset ℕ)),
      Disjoint p q ∧ p ∪ q ∈ ({{0,1,2,3}} : Finset (Finset ℕ)) ∧ q.card = 2) ∧
    (∀ u ∈ ({{0,1,2,3}} : Finset (Finset ℕ)), u.card = 4) ∧
    1^2 ≤ 2^(4*1) * (1:ℕ) := by decide

end RhoFloor.Track105
