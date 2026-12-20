module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Weighted Khrapchenko with per-variable leaf counts, and the fiber mixed norm

**Scope.** This file does not raise the universal coefficient in the formula-composition
(Karchmer–Raz–Wigderson-style) lower bounds studied in Seam 63F. It proves weighted Khrapchenko
sensitivity lemmas and a fiber mixed-norm inequality. Their connection to the heavy-singleton toll
of the Seam 63F price table, and to contraction at fixed base rows, is informal motivation and
interpretation only: neither the price table, the toll, nor the contraction is formalized here.

For a De Morgan formula `p` on `n` Boolean variables write `occ p i` for the number of leaves that
read variable `i`, and `infl p i` for the probability under the uniform law that flipping
coordinate `i` changes the value.

* `edge_bound`: for nonnegative weights `w`, a set `A` of zeros and a set `B` of ones,
  `(∑ i, w i * e_i(A, B)) ^ 2 ≤ (∑ i, occ p i * w i ^ 2) * |A| * |B|`, where `e_i(A, B)` counts the
  pairs of `A × B` that differ exactly in coordinate `i`.
* `weighted_influence`: `(∑ i, w i * infl p i) ^ 2 ≤ ∑ i, occ p i * w i ^ 2`.
* `local_khrapchenko`: `(∑ i ∈ R, infl p i) ^ 2 ≤ ∑ i ∈ R, occ p i` for every set `R` of
  variables. The influence of a set of variables is paid for by its own leaves alone.
* `sum_infl_sq_div_occ_le_one`: `∑ i, infl p i ^ 2 / occ p i ≤ 1`.
* `khrapchenko_total`: the classical `(∑ i, infl p i) ^ 2 ≤ leafSize p`.
* `fiber_mixed_norm`: for a family of formulas `F y` indexed by a finite type with a probability
  law `μ`, and common leaf budgets `occ (F y) i ≤ ℓ i`,
  `∑ i, √(∑ y, μ y * infl (F y) i ^ 2) ≤ √(∑ i, ℓ i)`.

* `norm_order_matters`: with the root mean square over `y` inside and the mean over the cube
  outside, three variables read once each already give `1 + √(3 / 4) > √3`.

In `fiber_mixed_norm` the family models a formula with additional leaves that read a parameter
`y` in an arbitrary way. Those leaves are free of charge. The norm is `L²` in the parameter
outside and `L¹` in the Boolean cube inside. Informally, the opposite order is the one that a
contraction at fixed base rows would produce (this correspondence is not formalized). By
`norm_order_matters` the opposite-order norm is not bounded by `√(∑ i, ℓ i)`.
-/

@[expose] public section

namespace RhoFloor.WeightedKhrapchenkoFiberNorm

open Finset

variable {n : ℕ}

abbrev Cube (n : ℕ) := Fin n → Bool

/-- De Morgan formulas. Leaves are variables and constants, and negation is free. -/
inductive Formula (n : ℕ) where
  | const : Bool → Formula n
  | var : Fin n → Formula n
  | not : Formula n → Formula n
  | and : Formula n → Formula n → Formula n
  | or : Formula n → Formula n → Formula n

namespace Formula

def eval : Formula n → Cube n → Bool
  | .const b, _ => b
  | .var i, x => x i
  | .not p, x => !(p.eval x)
  | .and p q, x => p.eval x && q.eval x
  | .or p q, x => p.eval x || q.eval x

/-- The number of leaves reading variable `i`, with multiplicity. -/
def occ : Formula n → Fin n → ℕ
  | .const _, _ => 0
  | .var j, i => if i = j then 1 else 0
  | .not p, i => p.occ i
  | .and p q, i => p.occ i + q.occ i
  | .or p q, i => p.occ i + q.occ i

def leafSize (p : Formula n) : ℕ := ∑ i, p.occ i

end Formula

/-! ### Directed edge counts on the cube -/

def flip (x : Cube n) (i : Fin n) : Cube n := Function.update x i (!x i)

theorem flip_flip (x : Cube n) (i : Fin n) : flip (flip x i) i = x := by
  funext j
  by_cases h : j = i
  · subst h
    simp [flip]
  · simp [flip, h]

theorem flip_apply_ne (x : Cube n) {i j : Fin n} (h : j ≠ i) : flip x i j = x j := by
  simp [flip, h]

/-- The number of `a ∈ A` whose neighbour in direction `i` lies in `B`. -/
def edges (A B : Finset (Cube n)) (i : Fin n) : ℕ := (A.filter fun a => flip a i ∈ B).card

theorem edges_comm (A B : Finset (Cube n)) (i : Fin n) : edges A B i = edges B A i := by
  unfold edges
  refine Finset.card_nbij' (fun a => flip a i) (fun b => flip b i) ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_coe, Finset.mem_filter] at ha ⊢
    exact ⟨ha.2, by rw [flip_flip]; exact ha.1⟩
  · intro b hb
    rw [Finset.mem_coe, Finset.mem_filter] at hb ⊢
    exact ⟨hb.2, by rw [flip_flip]; exact hb.1⟩
  · intro a _
    exact flip_flip a i
  · intro b _
    exact flip_flip b i

theorem edges_le_left (A B : Finset (Cube n)) (i : Fin n) : edges A B i ≤ A.card :=
  Finset.card_filter_le _ _

theorem edges_le_right (A B : Finset (Cube n)) (i : Fin n) : edges A B i ≤ B.card := by
  rw [edges_comm]
  exact edges_le_left B A i

theorem edges_split_right (A B : Finset (Cube n)) (r : Cube n → Prop) [DecidablePred r]
    (i : Fin n) :
    edges A B i = edges A (B.filter r) i + edges A (B.filter fun b => ¬r b) i := by
  unfold edges
  rw [← Finset.card_filter_add_card_filter_not (s := A.filter fun a => flip a i ∈ B)
    (fun a => r (flip a i))]
  congr 1
  · congr 1
    ext a
    simp only [Finset.mem_filter]
    tauto
  · congr 1
    ext a
    simp only [Finset.mem_filter]
    tauto

theorem edges_split_left (A B : Finset (Cube n)) (r : Cube n → Prop) [DecidablePred r]
    (i : Fin n) :
    edges A B i = edges (A.filter r) B i + edges (A.filter fun a => ¬r a) B i := by
  rw [edges_comm A B, edges_split_right B A r i, edges_comm B (A.filter r),
    edges_comm B (A.filter fun a => ¬r a)]

/-! ### The weighted edge inequality -/

def wsum (w : Fin n → ℝ) (A B : Finset (Cube n)) : ℝ := ∑ i, w i * (edges A B i : ℝ)

def cost (w : Fin n → ℝ) (p : Formula n) : ℝ := ∑ i, (p.occ i : ℝ) * w i ^ 2

theorem wsum_nonneg {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (A B : Finset (Cube n)) :
    0 ≤ wsum w A B :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Nat.cast_nonneg _)

theorem cost_nonneg (w : Fin n → ℝ) (p : Formula n) : 0 ≤ cost w p :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

theorem wsum_comm (w : Fin n → ℝ) (A B : Finset (Cube n)) : wsum w A B = wsum w B A := by
  unfold wsum
  exact Finset.sum_congr rfl fun i _ => by rw [edges_comm]

theorem wsum_split_right (w : Fin n → ℝ) (A B : Finset (Cube n)) (r : Cube n → Prop)
    [DecidablePred r] :
    wsum w A B = wsum w A (B.filter r) + wsum w A (B.filter fun b => ¬r b) := by
  unfold wsum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [edges_split_right A B r i]
  push_cast
  ring

theorem wsum_split_left (w : Fin n → ℝ) (A B : Finset (Cube n)) (r : Cube n → Prop)
    [DecidablePred r] :
    wsum w A B = wsum w (A.filter r) B + wsum w (A.filter fun a => ¬r a) B := by
  rw [wsum_comm w A B, wsum_split_right w B A r, wsum_comm w B (A.filter r),
    wsum_comm w B (A.filter fun a => ¬r a)]

theorem cost_add (w : Fin n → ℝ) (p q : Formula n)
    (occ' : Fin n → ℕ) (h : ∀ i, occ' i = p.occ i + q.occ i) :
    ∑ i, (occ' i : ℝ) * w i ^ 2 = cost w p + cost w q := by
  unfold cost
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h i]
  push_cast
  ring

/-- Two bounds that share the factor `b` combine by Cauchy–Schwarz. -/
theorem combine {X₁ X₂ c₁ c₂ a₁ a₂ b : ℝ} (hX₁ : 0 ≤ X₁) (hX₂ : 0 ≤ X₂)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb : 0 ≤ b)
    (h₁ : X₁ ^ 2 ≤ c₁ * a₁ * b) (h₂ : X₂ ^ 2 ≤ c₂ * a₂ * b) :
    (X₁ + X₂) ^ 2 ≤ (c₁ + c₂) * (a₁ + a₂) * b := by
  have hu : 0 ≤ c₁ * a₂ * b := by positivity
  have hv : 0 ≤ c₂ * a₁ * b := by positivity
  have hP : 0 ≤ X₁ * X₂ := mul_nonneg hX₁ hX₂
  have hsq : (X₁ * X₂) ^ 2 ≤ (c₁ * a₂ * b) * (c₂ * a₁ * b) := by
    have h := mul_le_mul h₁ h₂ (sq_nonneg X₂) (by positivity)
    calc (X₁ * X₂) ^ 2 = X₁ ^ 2 * X₂ ^ 2 := by ring
      _ ≤ c₁ * a₁ * b * (c₂ * a₂ * b) := h
      _ = (c₁ * a₂ * b) * (c₂ * a₁ * b) := by ring
  have key : 2 * (X₁ * X₂) ≤ c₁ * a₂ * b + c₂ * a₁ * b := by
    by_contra hlt
    rw [not_le] at hlt
    have h4 : (c₁ * a₂ * b + c₂ * a₁ * b) ^ 2 < (2 * (X₁ * X₂)) ^ 2 :=
      pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
    nlinarith [sq_nonneg (c₁ * a₂ * b - c₂ * a₁ * b)]
  calc (X₁ + X₂) ^ 2 = X₁ ^ 2 + X₂ ^ 2 + 2 * (X₁ * X₂) := by ring
    _ ≤ c₁ * a₁ * b + c₂ * a₂ * b + (c₁ * a₂ * b + c₂ * a₁ * b) := by linarith
    _ = (c₁ + c₂) * (a₁ + a₂) * b := by ring

/-- **Weighted Khrapchenko, edge form.** Each leaf pays for the weight of its own variable. -/
theorem edge_bound {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (p : Formula n) :
    ∀ A B : Finset (Cube n), (∀ a ∈ A, p.eval a = false) → (∀ b ∈ B, p.eval b = true) →
      wsum w A B ^ 2 ≤ cost w p * A.card * B.card := by
  induction p with
  | const c =>
    intro A B hA hB
    have h0 : wsum w A B = 0 := by
      cases c
      · have hB' : B = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
          simpa [Formula.eval] using hB x hx
        subst hB'
        simp [wsum, edges]
      · have hA' : A = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
          simpa [Formula.eval] using hA x hx
        subst hA'
        simp [wsum, edges]
    rw [h0]
    simp [cost, Formula.occ]
  | var j =>
    intro A B hA hB
    have hz : ∀ i, i ≠ j → edges A B i = 0 := by
      intro i hij
      unfold edges
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a ha hb
      have h1 := hA a ha
      have h2 := hB _ hb
      simp only [Formula.eval] at h1 h2
      rw [flip_apply_ne a (Ne.symm hij), h1] at h2
      exact Bool.false_ne_true h2
    have hs : wsum w A B = w j * (edges A B j : ℝ) := by
      unfold wsum
      rw [Finset.sum_eq_single j]
      · intro i _ hij
        rw [hz i hij]
        simp
      · intro h
        exact absurd (Finset.mem_univ j) h
    have hc : cost w (.var j) = w j ^ 2 := by
      simp [cost, Formula.occ]
    have h1 : (edges A B j : ℝ) ≤ A.card := by exact_mod_cast edges_le_left A B j
    have h2 : (edges A B j : ℝ) ≤ B.card := by exact_mod_cast edges_le_right A B j
    have h0 : (0 : ℝ) ≤ edges A B j := Nat.cast_nonneg _
    have h3 : (edges A B j : ℝ) ^ 2 ≤ A.card * B.card := by nlinarith
    rw [hs, hc]
    calc (w j * (edges A B j : ℝ)) ^ 2 = w j ^ 2 * (edges A B j : ℝ) ^ 2 := by ring
      _ ≤ w j ^ 2 * (A.card * B.card) := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      _ = w j ^ 2 * A.card * B.card := by ring
  | not p ih =>
    intro A B hA hB
    have hA' : ∀ a ∈ A, p.eval a = true := fun a ha => by
      simpa [Formula.eval] using hA a ha
    have hB' : ∀ b ∈ B, p.eval b = false := fun b hb => by
      simpa [Formula.eval] using hB b hb
    have h := ih B A hB' hA'
    rw [wsum_comm w A B]
    calc wsum w B A ^ 2 ≤ cost w p * B.card * A.card := h
      _ = cost w (.not p) * A.card * B.card := by
        simp only [cost, Formula.occ]
        ring
  | and p q ihp ihq =>
    intro A B hA hB
    have hBp : ∀ b ∈ B, p.eval b = true := fun b hb => by
      have h := hB b hb
      simp only [Formula.eval, Bool.and_eq_true] at h
      exact h.1
    have hBq : ∀ b ∈ B, q.eval b = true := fun b hb => by
      have h := hB b hb
      simp only [Formula.eval, Bool.and_eq_true] at h
      exact h.2
    have hA₁ : ∀ a ∈ A.filter (fun a => p.eval a = false), p.eval a = false :=
      fun a ha => (Finset.mem_filter.mp ha).2
    have hA₂ : ∀ a ∈ A.filter (fun a => ¬p.eval a = false), q.eval a = false := by
      intro a ha
      obtain ⟨haA, hp⟩ := Finset.mem_filter.mp ha
      have h := hA a haA
      simp only [Formula.eval, Bool.and_eq_false_iff] at h
      rcases h with h | h
      · exact absurd h hp
      · exact h
    have e₁ := ihp _ B hA₁ hBp
    have e₂ := ihq _ B hA₂ hBq
    have hcard : (A.card : ℝ) = ((A.filter fun a => p.eval a = false).card : ℝ) +
        ((A.filter fun a => ¬p.eval a = false).card : ℝ) := by
      have h := Finset.card_filter_add_card_filter_not (s := A) (fun a => p.eval a = false)
      exact_mod_cast h.symm
    have hcost : cost w (.and p q) = cost w p + cost w q :=
      cost_add w p q _ fun _ => rfl
    rw [wsum_split_left w A B (fun a => p.eval a = false), hcard, hcost]
    exact combine (wsum_nonneg hw _ _) (wsum_nonneg hw _ _) (cost_nonneg _ _) (cost_nonneg _ _)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) e₁ e₂
  | or p q ihp ihq =>
    intro A B hA hB
    have hAp : ∀ a ∈ A, p.eval a = false := fun a ha => by
      have h := hA a ha
      simp only [Formula.eval, Bool.or_eq_false_iff] at h
      exact h.1
    have hAq : ∀ a ∈ A, q.eval a = false := fun a ha => by
      have h := hA a ha
      simp only [Formula.eval, Bool.or_eq_false_iff] at h
      exact h.2
    have hB₁ : ∀ b ∈ B.filter (fun b => p.eval b = true), p.eval b = true :=
      fun b hb => (Finset.mem_filter.mp hb).2
    have hB₂ : ∀ b ∈ B.filter (fun b => ¬p.eval b = true), q.eval b = true := by
      intro b hb
      obtain ⟨hbB, hp⟩ := Finset.mem_filter.mp hb
      have h := hB b hbB
      simp only [Formula.eval, Bool.or_eq_true] at h
      rcases h with h | h
      · exact absurd h hp
      · exact h
    have e₁ := ihp A _ hAp hB₁
    have e₂ := ihq A _ hAq hB₂
    have hcard : (B.card : ℝ) = ((B.filter fun b => p.eval b = true).card : ℝ) +
        ((B.filter fun b => ¬p.eval b = true).card : ℝ) := by
      have h := Finset.card_filter_add_card_filter_not (s := B) (fun b => p.eval b = true)
      exact_mod_cast h.symm
    have hcost : cost w (.or p q) = cost w p + cost w q :=
      cost_add w p q _ fun _ => rfl
    rw [wsum_split_right w A B (fun b => p.eval b = true), hcard, hcost]
    have h := combine (wsum_nonneg hw _ _) (wsum_nonneg hw _ _) (cost_nonneg w p)
      (cost_nonneg w q) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg A.card)
      (by rw [mul_right_comm]; exact e₁) (by rw [mul_right_comm]; exact e₂)
    rw [mul_right_comm]
    exact h

/-! ### Influences -/

def zeros (p : Formula n) : Finset (Cube n) := Finset.univ.filter fun x => p.eval x = false

def ones (p : Formula n) : Finset (Cube n) := Finset.univ.filter fun x => p.eval x = true

/-- The number of inputs at which coordinate `i` is pivotal. -/
def sens (p : Formula n) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun x => p.eval x ≠ p.eval (flip x i)).card

/-- The influence of coordinate `i` under the uniform law on the cube. -/
noncomputable def infl (p : Formula n) (i : Fin n) : ℝ := (sens p i : ℝ) / 2 ^ n

theorem infl_nonneg (p : Formula n) (i : Fin n) : 0 ≤ infl p i :=
  div_nonneg (Nat.cast_nonneg _) (by positivity)

theorem sens_eq (p : Formula n) (i : Fin n) : sens p i = 2 * edges (zeros p) (ones p) i := by
  have h1 : ((Finset.univ.filter fun x => p.eval x ≠ p.eval (flip x i)).filter
      fun x => p.eval x = false) = (zeros p).filter fun a => flip a i ∈ ones p := by
    ext x
    simp only [zeros, ones, Finset.mem_filter, Finset.mem_univ, true_and]
    generalize p.eval x = u
    generalize p.eval (flip x i) = v
    cases u <;> cases v <;> simp
  have h2 : ((Finset.univ.filter fun x => p.eval x ≠ p.eval (flip x i)).filter
      fun x => ¬p.eval x = false) = (ones p).filter fun a => flip a i ∈ zeros p := by
    ext x
    simp only [zeros, ones, Finset.mem_filter, Finset.mem_univ, true_and]
    generalize p.eval x = u
    generalize p.eval (flip x i) = v
    cases u <;> cases v <;> simp
  have h3 := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun x => p.eval x ≠ p.eval (flip x i)) (fun x => p.eval x = false)
  rw [h1, h2] at h3
  have h4 : edges (ones p) (zeros p) i = edges (zeros p) (ones p) i := edges_comm _ _ i
  unfold sens
  unfold edges at h4 ⊢
  omega

theorem card_zeros_add_ones (p : Formula n) : (zeros p).card + (ones p).card = 2 ^ n := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Cube n)))
    (fun x => p.eval x = false)
  have h1 : (Finset.univ.filter fun x : Cube n => ¬p.eval x = false) = ones p := by
    ext x
    simp [ones]
  rw [h1] at h
  have h2 : (Finset.univ : Finset (Cube n)).card = 2 ^ n := by
    simp [Finset.card_univ]
  rw [h2] at h
  exact h

/-- **Weighted Khrapchenko, influence form.** -/
theorem weighted_influence {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (p : Formula n) :
    (∑ i, w i * infl p i) ^ 2 ≤ ∑ i, (p.occ i : ℝ) * w i ^ 2 := by
  have hE := edge_bound hw p (zeros p) (ones p) (fun a ha => (Finset.mem_filter.mp ha).2)
    (fun b hb => (Finset.mem_filter.mp hb).2)
  have hcard : ((zeros p).card : ℝ) + ((ones p).card : ℝ) = 2 ^ n := by
    exact_mod_cast card_zeros_add_ones p
  have hsum : ∑ i, w i * infl p i = 2 * wsum w (zeros p) (ones p) / 2 ^ n := by
    unfold wsum infl
    rw [Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sens_eq]
    push_cast
    ring
  have hpow : (0 : ℝ) < 2 ^ n := by positivity
  have hc : 0 ≤ cost w p := cost_nonneg w p
  have h4 : (4 : ℝ) * (((zeros p).card : ℝ) * ((ones p).card : ℝ)) ≤ ((2 : ℝ) ^ n) ^ 2 := by
    rw [← hcard]
    nlinarith [sq_nonneg (((zeros p).card : ℝ) - ((ones p).card : ℝ))]
  change _ ≤ cost w p
  rw [hsum, div_pow, div_le_iff₀ (pow_pos hpow 2)]
  calc (2 * wsum w (zeros p) (ones p)) ^ 2 = 4 * wsum w (zeros p) (ones p) ^ 2 := by ring
    _ ≤ 4 * (cost w p * (zeros p).card * (ones p).card) := by linarith
    _ = cost w p * (4 * (((zeros p).card : ℝ) * ((ones p).card : ℝ))) := by ring
    _ ≤ cost w p * ((2 : ℝ) ^ n) ^ 2 := mul_le_mul_of_nonneg_left h4 hc

/-- **Local Khrapchenko.** A set of variables is charged to its own leaves only. -/
theorem local_khrapchenko (p : Formula n) (R : Finset (Fin n)) :
    (∑ i ∈ R, infl p i) ^ 2 ≤ ∑ i ∈ R, (p.occ i : ℝ) := by
  have h := weighted_influence (w := fun i => if i ∈ R then (1 : ℝ) else 0)
    (fun i => by split_ifs <;> norm_num) p
  have h1 : ∑ i, (if i ∈ R then (1 : ℝ) else 0) * infl p i = ∑ i ∈ R, infl p i := by
    simp [ite_mul, Finset.sum_ite_mem]
  have h2 : ∑ i, (p.occ i : ℝ) * (if i ∈ R then (1 : ℝ) else 0) ^ 2 =
      ∑ i ∈ R, (p.occ i : ℝ) := by
    simp [Finset.sum_ite_mem]
  rw [h1, h2] at h
  exact h

/-- The classical bound on total influence. -/
theorem khrapchenko_total (p : Formula n) : (∑ i, infl p i) ^ 2 ≤ (p.leafSize : ℝ) := by
  have h := local_khrapchenko p Finset.univ
  unfold Formula.leafSize
  push_cast
  exact h

theorem infl_eq_zero_of_occ_eq_zero (p : Formula n) (i : Fin n) (h : p.occ i = 0) :
    infl p i = 0 := by
  have h1 := local_khrapchenko p {i}
  simp only [Finset.sum_singleton, h, Nat.cast_zero] at h1
  have h2 := sq_nonneg (infl p i)
  exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm h1 h2)

/-- Influences squared, divided by leaf counts, sum to at most one. Division by zero is zero. -/
theorem sum_infl_sq_div_occ_le_one (p : Formula n) :
    ∑ i, infl p i ^ 2 / (p.occ i : ℝ) ≤ 1 := by
  set T : ℝ := ∑ i, infl p i ^ 2 / (p.occ i : ℝ) with hT
  have hT0 : 0 ≤ T :=
    Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have h := weighted_influence (w := fun i => infl p i / (p.occ i : ℝ))
    (fun i => div_nonneg (infl_nonneg p i) (Nat.cast_nonneg _)) p
  have h1 : ∑ i, infl p i / (p.occ i : ℝ) * infl p i = T := by
    rw [hT]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have h2 : ∑ i, (p.occ i : ℝ) * (infl p i / (p.occ i : ℝ)) ^ 2 = T := by
    rw [hT]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h0 : (p.occ i : ℝ) = 0
    · rw [h0]
      simp
    · field_simp
  rw [h1, h2] at h
  by_contra hlt
  rw [not_le] at hlt
  nlinarith

/-! ### A family of fibers with common leaf budgets -/

/-- The averaged form. A leaf budget `ℓ i` valid in every fiber may replace the leaf counts. -/
theorem fiber_average {Y : Type*} [Fintype Y] (μ : Y → ℝ) (hμ : ∀ y, 0 ≤ μ y)
    (hμ1 : ∑ y, μ y = 1) (F : Y → Formula n) (ℓ : Fin n → ℕ)
    (hℓ : ∀ y i, (F y).occ i ≤ ℓ i) :
    ∑ i, (∑ y, μ y * infl (F y) i ^ 2) / (ℓ i : ℝ) ≤ 1 := by
  have hterm : ∀ y i, infl (F y) i ^ 2 / (ℓ i : ℝ) ≤ infl (F y) i ^ 2 / ((F y).occ i : ℝ) := by
    intro y i
    by_cases h0 : (F y).occ i = 0
    · rw [infl_eq_zero_of_occ_eq_zero (F y) i h0]
      simp
    · have hpos : (0 : ℝ) < ((F y).occ i : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
      have hle : ((F y).occ i : ℝ) ≤ (ℓ i : ℝ) := by exact_mod_cast hℓ y i
      exact div_le_div_of_nonneg_left (sq_nonneg _) hpos hle
  have hfib : ∀ y, ∑ i, infl (F y) i ^ 2 / (ℓ i : ℝ) ≤ 1 := fun y =>
    (Finset.sum_le_sum fun i _ => hterm y i).trans (sum_infl_sq_div_occ_le_one (F y))
  calc ∑ i, (∑ y, μ y * infl (F y) i ^ 2) / (ℓ i : ℝ)
      = ∑ y, μ y * ∑ i, infl (F y) i ^ 2 / (ℓ i : ℝ) := by
        simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ => ?_
        ring
    _ ≤ ∑ y, μ y * 1 := Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hfib y) (hμ y)
    _ = 1 := by simp [hμ1]

/-- **Fiber mixed norm.** The root mean square over the parameter of the influence of each
variable, summed over the variables, is at most the square root of the total leaf budget. Leaves
that read the parameter are not counted. -/
theorem fiber_mixed_norm {Y : Type*} [Fintype Y] (μ : Y → ℝ) (hμ : ∀ y, 0 ≤ μ y)
    (hμ1 : ∑ y, μ y = 1) (F : Y → Formula n) (ℓ : Fin n → ℕ)
    (hℓ : ∀ y i, (F y).occ i ≤ ℓ i) :
    ∑ i, √(∑ y, μ y * infl (F y) i ^ 2) ≤ √(∑ i, (ℓ i : ℝ)) := by
  have hm : ∀ i, 0 ≤ ∑ y, μ y * infl (F y) i ^ 2 := fun i =>
    Finset.sum_nonneg fun y _ => mul_nonneg (hμ y) (sq_nonneg _)
  have hsplit : ∀ i, √(∑ y, μ y * infl (F y) i ^ 2) =
      √(ℓ i : ℝ) * √((∑ y, μ y * infl (F y) i ^ 2) / (ℓ i : ℝ)) := by
    intro i
    by_cases h0 : ℓ i = 0
    · have hz : ∑ y, μ y * infl (F y) i ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun y _ => ?_
        have hocc : (F y).occ i = 0 := Nat.le_zero.mp (h0 ▸ hℓ y i)
        rw [infl_eq_zero_of_occ_eq_zero (F y) i hocc]
        simp
      rw [hz, h0]
      simp
    · have hpos : (0 : ℝ) < (ℓ i : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
      rw [← Real.sqrt_mul hpos.le, mul_div_cancel₀ _ hpos.ne']
  have hcs := Real.sum_sqrt_mul_sqrt_le (Finset.univ : Finset (Fin n))
    (f := fun i => (ℓ i : ℝ)) (g := fun i => (∑ y, μ y * infl (F y) i ^ 2) / (ℓ i : ℝ))
    (fun i => Nat.cast_nonneg _) (fun i => div_nonneg (hm i) (Nat.cast_nonneg _))
  have hone : √(∑ i, (∑ y, μ y * infl (F y) i ^ 2) / (ℓ i : ℝ)) ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (fiber_average μ hμ hμ1 F ℓ hℓ)
  calc ∑ i, √(∑ y, μ y * infl (F y) i ^ 2)
      = ∑ i, √(ℓ i : ℝ) * √((∑ y, μ y * infl (F y) i ^ 2) / (ℓ i : ℝ)) :=
        Finset.sum_congr rfl fun i _ => hsplit i
    _ ≤ √(∑ i, (ℓ i : ℝ)) * √(∑ i, (∑ y, μ y * infl (F y) i ^ 2) / (ℓ i : ℝ)) := hcs
    _ ≤ √(∑ i, (ℓ i : ℝ)) * 1 := mul_le_mul_of_nonneg_left hone (Real.sqrt_nonneg _)
    _ = √(∑ i, (ℓ i : ℝ)) := mul_one _

/-! ### The opposite order of the two norms fails

Take the mean over the cube outside and the root mean square over the parameter inside. Three
variables, each read once in every fiber, already exceed `√3`. -/

/-- Coordinate `i` is pivotal at `x`. -/
def piv (p : Formula n) (i : Fin n) (x : Cube n) : Bool := p.eval x != p.eval (flip x i)

theorem sens_eq_card_piv (p : Formula n) (i : Fin n) :
    sens p i = (Finset.univ.filter fun x => piv p i x = true).card := by
  unfold sens piv
  congr 1

/-- A literal on variable `i`, negated when the mask bit is set. -/
def maskedLit (y : Cube 3) (i : Fin 3) : Formula 3 := if y i then .not (.var i) else .var i

/-- `(u₀ ∧ u₁) ∨ u₂` on the masked inputs `u = x ⊕ y`. -/
def masked (y : Cube 3) : Formula 3 :=
  .or (.and (maskedLit y 0) (maskedLit y 1)) (maskedLit y 2)

theorem masked_occ : ∀ (y : Cube 3) (i : Fin 3), (masked y).occ i ≤ 1 := by decide

/-- At every point of the cube the three pivot events have the same number of masks. -/
theorem masked_pivot_counts : ∀ x : Cube 3,
    (Finset.univ.filter fun y : Cube 3 => piv (masked y) 0 x = true).card = 2 ∧
    (Finset.univ.filter fun y : Cube 3 => piv (masked y) 1 x = true).card = 2 ∧
    (Finset.univ.filter fun y : Cube 3 => piv (masked y) 2 x = true).card = 6 := by
  decide

/-- Mean over the cube of the root mean square over a uniform parameter of the pivot indicator,
summed over the variables. -/
noncomputable def mixedInner {Y : Type*} [Fintype Y] (F : Y → Formula n) : ℝ :=
  ∑ i, (∑ x, √((∑ y, if piv (F y) i x = true then (1 : ℝ) else 0) / (Fintype.card Y : ℝ))) /
    2 ^ n

theorem mixedInner_masked : mixedInner masked = 1 + √(3 / 4) := by
  have hc : Fintype.card (Cube 3) = 8 := by simp
  have hterm : ∀ (i : Fin 3) (c : ℕ),
      (∀ x : Cube 3, (Finset.univ.filter fun y : Cube 3 => piv (masked y) i x = true).card = c) →
      (∑ x : Cube 3, √((∑ y : Cube 3, if piv (masked y) i x = true then (1 : ℝ) else 0) /
        (Fintype.card (Cube 3) : ℝ))) / 2 ^ 3 = √((c : ℝ) / 8) := by
    intro i c h
    have hx : ∀ x : Cube 3,
        (∑ y : Cube 3, if piv (masked y) i x = true then (1 : ℝ) else 0) = (c : ℝ) := by
      intro x
      rw [Finset.sum_boole, h x]
    simp only [hx, hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    push_cast
    ring
  have h0 := hterm 0 2 fun x => (masked_pivot_counts x).1
  have h1 := hterm 1 2 fun x => (masked_pivot_counts x).2.1
  have h2 := hterm 2 6 fun x => (masked_pivot_counts x).2.2
  have hhalf : √(((2 : ℕ) : ℝ) / 8) = 1 / 2 := by
    rw [show ((2 : ℕ) : ℝ) / 8 = (1 / 2) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hsix : ((6 : ℕ) : ℝ) / 8 = 3 / 4 := by norm_num
  unfold mixedInner
  rw [Fin.sum_univ_three, h0, h1, h2, hhalf, hsix]
  ring

/-- **The order of the norms matters.** With leaf budget one per variable the bound `√3` of
`fiber_mixed_norm` is exceeded once the root mean square over the parameter is taken inside. -/
theorem norm_order_matters : √(∑ _i : Fin 3, ((1 : ℕ) : ℝ)) < mixedInner masked := by
  rw [mixedInner_masked]
  have h3 : (∑ _i : Fin 3, ((1 : ℕ) : ℝ)) = 3 := by simp
  rw [h3]
  have ha : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hb : √(3 / 4 : ℝ) ^ 2 = 3 / 4 := Real.sq_sqrt (by norm_num)
  have ha0 : 0 ≤ √(3 : ℝ) := Real.sqrt_nonneg _
  have hb0 : 0 ≤ √(3 / 4 : ℝ) := Real.sqrt_nonneg _
  by_contra h
  rw [not_lt] at h
  have h1 : (1 + √(3 / 4 : ℝ)) * (1 + √(3 / 4 : ℝ)) ≤ √(3 : ℝ) * √(3 : ℝ) :=
    mul_self_le_mul_self (by positivity) h
  have h2 : √(3 / 4 : ℝ) ≤ 5 / 8 := by nlinarith
  have h4 : √(3 / 4 : ℝ) * √(3 / 4 : ℝ) ≤ 5 / 8 * (5 / 8) := mul_self_le_mul_self hb0 h2
  nlinarith

/-- Both orders on the same family. The outer root mean square obeys the leaf bound and the inner
one violates it. -/
theorem masked_dichotomy :
    ∑ i, √(∑ y : Cube 3, (1 / 8 : ℝ) * infl (masked y) i ^ 2) ≤
        √(∑ _i : Fin 3, ((1 : ℕ) : ℝ)) ∧
      √(∑ _i : Fin 3, ((1 : ℕ) : ℝ)) < mixedInner masked :=
  ⟨fiber_mixed_norm (fun _ => 1 / 8) (fun _ => by norm_num) (by simp) masked (fun _ => 1)
    masked_occ, norm_order_matters⟩

end RhoFloor.WeightedKhrapchenkoFiberNorm
