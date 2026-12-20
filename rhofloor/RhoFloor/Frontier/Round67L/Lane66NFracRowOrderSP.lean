import Mathlib

/-!
# Round 67L-N: Seam 66N, fractional row-order covers for stored Stabbing Planes

This file formalizes the finite and deterministic content of Seam 66N.

* **Part A.** Row orders, active prefixes, and fractional row-order covers.
  Results: the LP dual bound, the induced-matching and cyclic lower bounds, the
  rectangle upper bound, singleton-first feasibility, and the collapse under
  column-adaptive orders.
* **Part B.** The exact debt sweep of 66N Loop 5. It covers the exact debt
  accounting, the omission count bounded by the fractional price with no
  rounding, and the demand lemma. It also characterizes the drop rule: the
  rule `1 ≤ debt` is the only one for which both lemmas hold on every instance.
  Referee finding F1 is a theorem here. The strict rule `1 < debt` breaks the
  coverage step on the cyclic triangle, on exactly 169 of its 512 failure masks.
* **Part C.** Callable boundaries, local and outer decision trees, and the
  depth-weighted functional (9).
* **Part D.** Stored Stabbing Planes with exact store truth (11). It covers
  sound transfers to true children, the census of 65N store kinds, the
  bipartition theorem giving two rectangles, `θ ≤ 2` with `θ = 2` on the split
  diagonal, and the compilation bound `W_h ≤ 2 c_h² Σ θ_j ≤ 4 c_h² S_h`.
* **Part E.** The conditional pointer-color lower bound (9). Its spread,
  product-step and fixed-map estimates are explicit hypotheses. The debt step,
  the demand lemma and both tree descents are proved.
* **Part F.** Width-two `R(CP)`: the cut-law price ledger (2) and the `a = 16`
  maximum `127/10`. Also the integrality of `T_3` (F2), the tail and strip
  bounds (7), the sequential volume bound (8) with its collinearity control,
  and the 65W to 66N tube-removal compression facts.
* **Part G.** Diagnostics for Round 68. These cover the size consequence in
  terms of `θ` and the four-level ledger.
-/

namespace RhoFloor.Round67L.Lane66N

open Finset

/-! ## Part A. Row orders and fractional covers -/

section Orders

variable {R : Type}

/-- A row order serves row `x` inside slice `S` when `x` lies in the longest
prefix of the order inside `S`. -/
def Serves (π : List R) (S : R → Bool) (x : R) : Prop := x ∈ π.takeWhile S

instance [DecidableEq R] (π : List R) (S : R → Bool) (x : R) : Decidable (Serves π S x) :=
  inferInstanceAs (Decidable (x ∈ π.takeWhile S))

theorem Serves.slice {π : List R} {S : R → Bool} {x : R} (h : Serves π S x) : S x = true :=
  List.mem_takeWhile_imp h

theorem Serves.mem {π : List R} {S : R → Bool} {x : R} (h : Serves π S x) : x ∈ π :=
  (List.takeWhile_sublist S).subset h

/-- The first row of an order is served in every slice containing it. -/
theorem serves_cons_self {π : List R} {S : R → Bool} {x : R} (hx : S x = true) :
    Serves (x :: π) S x := by
  simp [Serves, hx]

/-- Prefix containment: restricting an order to a pool keeps every served
row of the pool served. -/
theorem Serves.filter {π : List R} {S : R → Bool} {x : R} (P : R → Bool)
    (h : Serves π S x) (hx : P x = true) : Serves (π.filter P) S x := by
  induction π with
  | nil => simp [Serves] at h
  | cons a l ih =>
    unfold Serves at h ⊢
    by_cases ha : S a = true
    · rw [List.takeWhile_cons_of_pos ha] at h
      by_cases hP : P a = true
      · rw [List.filter_cons_of_pos hP, List.takeWhile_cons_of_pos ha]
        rcases List.mem_cons.mp h with rfl | h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih h)
      · rw [List.filter_cons_of_neg hP]
        rcases List.mem_cons.mp h with rfl | h
        · exact absurd hx hP
        · exact ih h
    · rw [List.takeWhile_cons_of_neg ha] at h
      simp at h

/-- Putting a block of rows inside the slice first serves the whole block. -/
theorem serves_of_first {l₁ l₂ : List R} {S : R → Bool} {x : R}
    (hall : ∀ a ∈ l₁, S a = true) (hx : x ∈ l₁) : Serves (l₁ ++ l₂) S x := by
  unfold Serves
  rw [List.takeWhile_append_of_pos hall]
  exact List.mem_append_left _ hx

/-- **Crossing lemma.** A served row precedes every row of the order outside
the slice. -/
theorem idxOf_lt_of_serves [DecidableEq R] {π : List R} {S : R → Bool} {x w : R}
    (h : Serves π S x) (hw : w ∈ π) (hS : S w = false) : π.idxOf x < π.idxOf w := by
  induction π with
  | nil => simp at hw
  | cons a l ih =>
    unfold Serves at h
    by_cases ha : S a = true
    · rw [List.takeWhile_cons_of_pos ha] at h
      have hwa : w ≠ a := by rintro rfl; simp [ha] at hS
      rw [List.idxOf_cons_ne l (Ne.symm hwa)]
      by_cases hxa : x = a
      · subst hxa; rw [List.idxOf_cons_self]; exact Nat.succ_pos _
      · have h' : Serves l S x := by
          rcases List.mem_cons.mp h with h | h
          · exact absurd h hxa
          · exact h
        rw [List.idxOf_cons_ne l (Ne.symm hxa)]
        exact Nat.succ_lt_succ (ih h' (List.mem_of_ne_of_mem hwa hw))
    · rw [List.takeWhile_cons_of_neg ha] at h
      simp at h

/-- Two demands whose crosses both fail are never served by one order. -/
theorem not_serves_both [DecidableEq R] {π : List R} {S₁ S₂ : R → Bool} {x₁ x₂ : R}
    (h₁ : Serves π S₁ x₁) (h₂ : Serves π S₂ x₂) (c₁ : S₁ x₂ = false) (c₂ : S₂ x₁ = false) :
    False := by
  have a := idxOf_lt_of_serves h₁ h₂.mem c₁
  have b := idxOf_lt_of_serves h₂ h₁.mem c₂
  omega

end Orders

section Covers

variable {R Y : Type}

/-- A fractional cover is a finite list of weighted row orders. -/
abbrev Cover (R : Type) := List (List R × ℚ)

/-- Total weight of a fractional cover. -/
def Cover.total (C : Cover R) : ℚ := (C.map Prod.snd).sum

/-- All weights are nonnegative. -/
def Cover.Nonneg (C : Cover R) : Prop := ∀ e ∈ C, 0 ≤ e.2

/-- The price `θ` of a cover is the larger of one and its total weight. -/
def Cover.price (C : Cover R) : ℚ := max 1 C.total

@[simp] theorem Cover.total_cons (e : List R × ℚ) (C : Cover R) :
    Cover.total (e :: C) = e.2 + C.total := by simp [Cover.total]

@[simp] theorem Cover.total_nil : Cover.total ([] : Cover R) = 0 := by simp [Cover.total]

theorem Cover.total_nonneg {C : Cover R} (hC : C.Nonneg) : 0 ≤ C.total := by
  induction C with
  | nil => simp
  | cons e C ih =>
    rw [Cover.total_cons]
    have he := hC e List.mem_cons_self
    have := ih (fun f hf => hC f (List.mem_cons_of_mem _ hf))
    linarith

theorem total_map_one {α : Type} (l : List α) (f : α → List R) :
    Cover.total (l.map fun x => (f x, (1 : ℚ))) = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, Cover.total_cons, ih, List.length_cons]; push_cast; ring

variable [DecidableEq R]

/-- Weight of the orders of `C` serving `x` in slice `S`. -/
def Cover.cov (C : Cover R) (S : R → Bool) (x : R) : ℚ :=
  (C.map fun e => if Serves e.1 S x then e.2 else 0).sum

/-- A cover is feasible for a demand system on slices if every demanded point
is covered to weight at least one. Orders do not depend on the column. -/
def Feasible (C : Cover R) (slice : Y → R → Bool) (D : R → Y → Prop) : Prop :=
  C.Nonneg ∧ ∀ x y, D x y → 1 ≤ C.cov (slice y) x

@[simp] theorem Cover.cov_cons (e : List R × ℚ) (C : Cover R) (S : R → Bool) (x : R) :
    Cover.cov (e :: C) S x = (if Serves e.1 S x then e.2 else 0) + C.cov S x := by
  simp [Cover.cov]

@[simp] theorem Cover.cov_nil (S : R → Bool) (x : R) : Cover.cov ([] : Cover R) S x = 0 := by
  simp [Cover.cov]

theorem Cover.cov_nonneg {C : Cover R} (hC : C.Nonneg) (S : R → Bool) (x : R) :
    0 ≤ C.cov S x := by
  induction C with
  | nil => simp
  | cons e C ih =>
    rw [Cover.cov_cons]
    have he := hC e List.mem_cons_self
    have := ih (fun f hf => hC f (List.mem_cons_of_mem _ hf))
    split_ifs <;> linarith

theorem Cover.le_cov_of_mem {C : Cover R} (hC : C.Nonneg) {e : List R × ℚ} (he : e ∈ C)
    {S : R → Bool} {x : R} (hs : Serves e.1 S x) : e.2 ≤ C.cov S x := by
  induction C with
  | nil => simp at he
  | cons f C ih =>
    rw [Cover.cov_cons]
    have hC' : Cover.Nonneg C := fun g hg => hC g (List.mem_cons_of_mem _ hg)
    rcases List.mem_cons.mp he with rfl | he
    · simp only [hs, ↓reduceIte]; linarith [Cover.cov_nonneg hC' S x]
    · have := ih hC' he
      have hf := hC f List.mem_cons_self
      split_ifs <;> linarith

theorem Cover.cov_le_total {C : Cover R} (hC : C.Nonneg) (S : R → Bool) (x : R) :
    C.cov S x ≤ C.total := by
  induction C with
  | nil => simp
  | cons e C ih =>
    rw [Cover.cov_cons, Cover.total_cons]
    have he := hC e List.mem_cons_self
    have := ih (fun f hf => hC f (List.mem_cons_of_mem _ hf))
    split_ifs <;> linarith

/-- A feasible cover with at least one demand already has total weight at least
one, so its price is its total weight. -/
theorem Feasible.price_eq {C : Cover R} {slice : Y → R → Bool} {D : R → Y → Prop}
    (hF : Feasible C slice D) {x : R} {y : Y} (hd : D x y) : C.price = C.total := by
  have := le_trans (hF.2 x y hd) (Cover.cov_le_total hF.1 _ _)
  simp [Cover.price, this]

/-- **LP dual bound.** If every order serves at most `s` demands of a finite
demand set, then the sum of all coverages is at most `s` times the total weight. -/
theorem Cover.sum_cov_le {C : Cover R} (hC : C.Nonneg) (slice : Y → R → Bool)
    (D : Finset (R × Y)) (s : ℕ)
    (hs : ∀ e ∈ C, (D.filter fun d => Serves e.1 (slice d.2) d.1).card ≤ s) :
    ∑ d ∈ D, C.cov (slice d.2) d.1 ≤ s * C.total := by
  induction C with
  | nil => simp
  | cons e C ih =>
    have hC' : Cover.Nonneg C := fun g hg => hC g (List.mem_cons_of_mem _ hg)
    have he := hC e List.mem_cons_self
    simp only [Cover.cov_cons, Cover.total_cons, Finset.sum_add_distrib]
    have h1 : ∑ d ∈ D, (if Serves e.1 (slice d.2) d.1 then e.2 else 0)
        = (D.filter fun d => Serves e.1 (slice d.2) d.1).card * e.2 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [h1]
    have h2 := ih hC' (fun f hf => hs f (List.mem_cons_of_mem _ hf))
    have h3 : ((D.filter fun d => Serves e.1 (slice d.2) d.1).card : ℚ) ≤ s := by
      exact_mod_cast hs e List.mem_cons_self
    nlinarith

/-- Fractional lower bound: `|D| ≤ s · total` for a feasible cover. -/
theorem Feasible.card_le {C : Cover R} {slice : Y → R → Bool} {Dm : R → Y → Prop}
    (hF : Feasible C slice Dm) (D : Finset (R × Y)) (hD : ∀ d ∈ D, Dm d.1 d.2) (s : ℕ)
    (hs : ∀ e ∈ C, (D.filter fun d => Serves e.1 (slice d.2) d.1).card ≤ s) :
    (D.card : ℚ) ≤ s * C.total := by
  have h := Cover.sum_cov_le hF.1 slice D s hs
  have : (D.card : ℚ) ≤ ∑ d ∈ D, C.cov (slice d.2) d.1 := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    exact Finset.sum_le_sum fun d hd => by simpa using hF.2 d.1 d.2 (hD d hd)
  linarith

/-- **Induced-matching (fooling set) lower bound.** If the demands of `D` pairwise
fail both crosses, then every feasible cover has total weight at least `|D|`. -/
theorem Feasible.matching_le {C : Cover R} {slice : Y → R → Bool} {Dm : R → Y → Prop}
    (hF : Feasible C slice Dm) (D : Finset (R × Y)) (hD : ∀ d ∈ D, Dm d.1 d.2)
    (hM : ∀ d ∈ D, ∀ d' ∈ D, d ≠ d' → slice d.2 d'.1 = false) :
    (D.card : ℚ) ≤ C.total := by
  have := hF.card_le D hD 1 (fun e _ => by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter] at ha hb
    by_contra hab
    exact not_serves_both ha.2 hb.2 (hM a ha.1 b hb.1 hab) (hM b hb.1 a ha.1 (Ne.symm hab)))
  simpa using this

/-- **Rectangle upper bound.** If every true point lies in one of finitely many
rectangles inside the truth relation, then one order per rectangle, putting its
rows first, serves every true point. The price is at most the number of
rectangles. -/
def rectCover (L : List R) (rs : List ((R → Bool) × (Y → Bool))) : Cover R :=
  rs.map fun r => (L.filter r.1 ++ L.filter (fun x => !r.1 x), 1)

omit [DecidableEq R] in
theorem rectCover_total (L : List R) (rs : List ((R → Bool) × (Y → Bool))) :
    (rectCover L rs).total = rs.length :=
  total_map_one rs _

theorem rectCover_feasible (L : List R) (hL : ∀ x, x ∈ L) (T : R → Y → Bool)
    (rs : List ((R → Bool) × (Y → Bool)))
    (hsub : ∀ r ∈ rs, ∀ x y, r.1 x = true → r.2 y = true → T x y = true)
    (hcov : ∀ x y, T x y = true → ∃ r ∈ rs, r.1 x = true ∧ r.2 y = true)
    (D : R → Y → Prop) (hD : ∀ x y, D x y → T x y = true) :
    Feasible (rectCover L rs) (fun y x => T x y) D := by
  refine ⟨fun e he => ?_, fun x y hxy => ?_⟩
  · simp only [rectCover, List.mem_map] at he
    obtain ⟨r, _, rfl⟩ := he
    norm_num
  · obtain ⟨r, hr, hx, hy⟩ := hcov x y (hD x y hxy)
    have hmem : (L.filter r.1 ++ L.filter (fun x => !r.1 x), (1 : ℚ)) ∈ rectCover L rs :=
      List.mem_map.mpr ⟨r, hr, rfl⟩
    have hnn : (rectCover L rs).Nonneg := by
      intro e he
      simp only [rectCover, List.mem_map] at he
      obtain ⟨r, _, rfl⟩ := he
      norm_num
    have hs : Serves (L.filter r.1 ++ L.filter (fun x => !r.1 x)) (fun x => T x y) x := by
      apply serves_of_first
      · intro a ha
        exact hsub r hr a y (List.of_mem_filter ha) hy
      · exact List.mem_filter.mpr ⟨hL x, hx⟩
    exact Cover.le_cov_of_mem hnn hmem hs

/-- **Feasibility.** Singleton-first orders, one per row with weight one, form a
feasible cover of any demand system lying inside its callable slices. -/
def singletonCover (L : List R) : Cover R := L.map fun x => (x :: L, 1)

theorem singletonCover_feasible (L : List R) (hL : ∀ x, x ∈ L) (slice : Y → R → Bool)
    (D : R → Y → Prop) (hD : ∀ x y, D x y → slice y x = true) :
    Feasible (singletonCover L) slice D := by
  have hnn : (singletonCover L).Nonneg := by
    intro e he
    simp only [singletonCover, List.mem_map] at he
    obtain ⟨_, _, rfl⟩ := he
    norm_num
  refine ⟨hnn, fun x y hxy => ?_⟩
  have hmem : (x :: L, (1 : ℚ)) ∈ singletonCover L := List.mem_map.mpr ⟨x, hL x, rfl⟩
  exact Cover.le_cov_of_mem hnn hmem (serves_cons_self (hD x y hxy))

omit [DecidableEq R] in
theorem singletonCover_total (L : List R) : (singletonCover L).total = L.length :=
  total_map_one L _

/-- **Collapse under adaptive orders.** If orders could depend on the column,
one order of weight one, putting the current slice first, would serve every
point of every slice. The non-adaptive definition is therefore essential. -/
def AdaptiveServes (π : Y → List R) (slice : Y → R → Bool) (x : R) (y : Y) : Prop :=
  Serves (π y) (slice y) x

omit [DecidableEq R] in
theorem adaptive_collapse (L : List R) (hL : ∀ x, x ∈ L) (slice : Y → R → Bool) :
    ∃ π : Y → List R, ∀ x y, slice y x = true → AdaptiveServes π slice x y :=
  ⟨fun y => L.filter (slice y) ++ L.filter (fun x => !slice y x), fun x _ hx =>
    serves_of_first (fun _ ha => List.of_mem_filter ha) (List.mem_filter.mpr ⟨hL x, hx⟩)⟩

/-- The non-adaptive price of row-column equality on `n` values is exactly `n`:
every feasible cover has total weight at least `n`, and `n` orders suffice. -/
theorem equality_price (n : ℕ) (C : Cover (Fin n))
    (hF : Feasible C (fun y x => decide (x = y)) (fun x y => x = y)) :
    (n : ℚ) ≤ C.total := by
  have := hF.matching_le ((Finset.univ : Finset (Fin n)).image fun i => (i, i))
    (fun d hd => by
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hd
      obtain ⟨i, rfl⟩ := hd; rfl)
    (fun d hd d' hd' hne => by
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hd hd'
      obtain ⟨i, rfl⟩ := hd; obtain ⟨j, rfl⟩ := hd'
      have : j ≠ i := fun h => hne (by rw [h])
      simpa using this)
  rwa [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1),
    Finset.card_univ, Fintype.card_fin] at this

theorem equality_upper (n : ℕ) :
    Feasible (rectCover (List.finRange n)
        ((List.finRange n).map fun i => (fun x => decide (x = i), fun y => decide (y = i))))
      (fun y x => decide (x = y)) (fun x y => x = y) ∧
    (rectCover (List.finRange n)
        ((List.finRange n).map fun i =>
          (fun x => decide (x = i), fun y => decide (y = i)))).total = n := by
  refine ⟨rectCover_feasible _ (List.mem_finRange) _ _ ?_ ?_ _ ?_, ?_⟩
  · intro r hr x y hx hy
    simp only [List.mem_map, List.mem_finRange, true_and] at hr
    obtain ⟨i, rfl⟩ := hr
    simp only [decide_eq_true_eq] at hx hy ⊢
    rw [hx, hy]
  · intro x y h
    simp only [decide_eq_true_eq] at h
    exact ⟨_, List.mem_map.mpr ⟨x, List.mem_finRange x, rfl⟩, by simp, by simp [h]⟩
  · intro x y h; simpa using h
  · rw [rectCover_total, List.length_map, List.length_finRange]

end Covers

/-! ### The cyclic triangle of 66N Loop 5: fractional price `3/2`, integral price `2` -/

section Triangle

/-- Demand `i` is row `i` at column `i`. Its slice excludes row `i + 1`. -/
def triSlice (y : Fin 3) (x : Fin 3) : Bool := decide (x ≠ y + 1)

/-- The three cyclic charts. -/
def triCharts : List (List (Fin 3)) := [[0, 1, 2], [1, 2, 0], [2, 0, 1]]

/-- Half weight on each cyclic chart. -/
def triCover : Cover (Fin 3) := triCharts.map fun π => (π, 1 / 2)

def triDemands : Finset (Fin 3 × Fin 3) := {(0, 0), (1, 1), (2, 2)}

theorem triCover_feasible : Feasible triCover triSlice (fun x y => x = y) := by
  unfold Feasible Cover.Nonneg Cover.cov triCover triCharts triSlice Serves
  decide +kernel

theorem triCover_total : triCover.total = 3 / 2 := by
  unfold triCover triCharts Cover.total; norm_num

/-- Every order, of any shape, serves at most two of the three cyclic demands. -/
theorem tri_serves_le_two (π : List (Fin 3)) :
    (triDemands.filter fun d => Serves π (triSlice d.2) d.1).card ≤ 2 := by
  by_contra hlt
  have hlt := Nat.lt_of_not_le hlt
  have hsub : (triDemands.filter fun d => Serves π (triSlice d.2) d.1) ⊆ triDemands :=
    Finset.filter_subset _ _
  have hcard : triDemands.card = 3 := by decide
  have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
  have h0 : Serves π (triSlice 0) 0 := by
    have : ((0 : Fin 3), (0 : Fin 3)) ∈ triDemands := by decide
    rw [← heq] at this; exact (Finset.mem_filter.mp this).2
  have h1 : Serves π (triSlice 1) 1 := by
    have : ((1 : Fin 3), (1 : Fin 3)) ∈ triDemands := by decide
    rw [← heq] at this; exact (Finset.mem_filter.mp this).2
  have h2 : Serves π (triSlice 2) 2 := by
    have : ((2 : Fin 3), (2 : Fin 3)) ∈ triDemands := by decide
    rw [← heq] at this; exact (Finset.mem_filter.mp this).2
  have a := idxOf_lt_of_serves h0 h1.mem (by decide)
  have b := idxOf_lt_of_serves h1 h2.mem (by decide)
  have c := idxOf_lt_of_serves h2 h0.mem (by decide)
  omega

/-- **Fractional price of the triangle is exactly `3/2`.** -/
theorem tri_fractional_price :
    (∃ C : Cover (Fin 3), Feasible C triSlice (fun x y => x = y) ∧ C.total = 3 / 2) ∧
    ∀ C : Cover (Fin 3), Feasible C triSlice (fun x y => x = y) → 3 / 2 ≤ C.total := by
  refine ⟨⟨triCover, triCover_feasible, triCover_total⟩, fun C hC => ?_⟩
  have := hC.card_le triDemands (fun d hd => by
    simp only [triDemands, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl <;> rfl) 2 (fun e _ => tri_serves_le_two e.1)
  have hcard : triDemands.card = 3 := by decide
  rw [hcard] at this
  push_cast at this
  linarith

/-- **Integral price of the triangle is exactly `2`.** No single order serves all
three demands, while two orders do. -/
theorem tri_integral_price :
    (∀ π : List (Fin 3), ¬ ∀ i : Fin 3, Serves π (triSlice i) i) ∧
    (∀ i : Fin 3, Serves [0, 1, 2] (triSlice i) i ∨ Serves [2, 0, 1] (triSlice i) i) := by
  refine ⟨fun π h => ?_, by unfold Serves triSlice; decide⟩
  have a := idxOf_lt_of_serves (h 0) (h 1).mem (by decide)
  have b := idxOf_lt_of_serves (h 1) (h 2).mem (by decide)
  have c := idxOf_lt_of_serves (h 2) (h 0).mem (by decide)
  omega

end Triangle

/-! ## Part B. The exact debt sweep of 66N Loop 5 -/

section Sweep

/-- One list of the sweep: a row order of some version, its fractional weight,
and the rows of the pool on which its proposal failed. -/
structure Run (R : Type) where
  ord : List R
  w : ℚ
  fail : Finset R
  ver : ℕ

/-- Debt per row and the set of omitted rows. -/
structure SweepState (R : Type) where
  debt : R → ℚ
  out : Finset R

variable {R : Type} [Fintype R] [DecidableEq R]

/-- Initially every debt is zero. A row is omitted at once only if the drop rule
already fires at debt zero. -/
def SweepState.init (drop : ℚ → Bool) : SweepState R :=
  ⟨fun _ => 0, univ.filter fun _ => drop 0⟩

/-- After completing a list of weight `ω`, add `ω` to the debt of each available
row on which it failed. Then omit, from all subsequent lists, every row whose
debt triggers the drop rule. -/
def SweepState.step (drop : ℚ → Bool) (st : SweepState R) (L : Run R) : SweepState R :=
  ⟨fun x => if x ∉ st.out ∧ x ∈ L.fail then st.debt x + L.w else st.debt x,
   st.out ∪ univ.filter fun x =>
     drop (if x ∉ st.out ∧ x ∈ L.fail then st.debt x + L.w else st.debt x)⟩

/-- The sweep through all lists in order. -/
def sweep (drop : ℚ → Bool) (runs : List (Run R)) : SweepState R :=
  runs.foldl (SweepState.step drop) (SweepState.init drop)

/-- The rule of 66N: omit once the debt reaches one. -/
def paperDrop (d : ℚ) : Bool := decide (1 ≤ d)

/-- The strict variant of referee finding F1: omit only once the debt exceeds one. -/
def strictDrop (d : ℚ) : Bool := decide (1 < d)

theorem step_out_mono (drop : ℚ → Bool) (st : SweepState R) (L : Run R) :
    st.out ⊆ (st.step drop L).out := Finset.subset_union_left

theorem sum_filter_mono {α : Type} (l : List α) (p q : α → Bool) (f : α → ℚ)
    (hpq : ∀ a ∈ l, p a = true → q a = true) (hf : ∀ a ∈ l, 0 ≤ f a) :
    ((l.filter p).map f).sum ≤ ((l.filter q).map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih' := ih (fun b hb => hpq b (List.mem_cons_of_mem _ hb))
      (fun b hb => hf b (List.mem_cons_of_mem _ hb))
    have ha := hf a List.mem_cons_self
    by_cases hp : p a = true
    · have hq := hpq a List.mem_cons_self hp
      simp only [List.filter_cons_of_pos hp, List.filter_cons_of_pos hq, List.map_cons,
        List.sum_cons]
      linarith
    · simp only [List.filter_cons_of_neg hp]
      by_cases hq : q a = true
      · simp only [List.filter_cons_of_pos hq, List.map_cons, List.sum_cons]; linarith
      · simp only [List.filter_cons_of_neg hq]; exact ih'

/-- **Exact debt of a row that is never omitted.** Its debt is the sum of the
weights of all lists that failed on it. -/
theorem debt_of_not_out (drop : ℚ → Bool) (x : R) :
    ∀ (runs : List (Run R)) (st : SweepState R),
      x ∉ (runs.foldl (SweepState.step drop) st).out →
      (runs.foldl (SweepState.step drop) st).debt x
          = st.debt x + ((runs.filter fun L => decide (x ∈ L.fail)).map Run.w).sum ∧
        x ∉ st.out := by
  intro runs
  induction runs with
  | nil => intro st h; simpa using h
  | cons L rest ih =>
    intro st h
    rw [List.foldl_cons] at h ⊢
    obtain ⟨h1, h2⟩ := ih _ h
    have hx : x ∉ st.out := fun hm => h2 (step_out_mono drop st L hm)
    refine ⟨?_, hx⟩
    rw [h1]
    by_cases hf : x ∈ L.fail
    · simp [SweepState.step, hx, hf, List.filter_cons_of_pos]; ring
    · simp [SweepState.step, hf, List.filter_cons_of_neg]

/-- At every stage, a row that is still available does not trigger the drop rule. -/
theorem not_drop_of_not_out (drop : ℚ → Bool) (x : R) :
    ∀ (runs : List (Run R)) (st : SweepState R),
      (x ∉ st.out → drop (st.debt x) = false) →
      x ∉ (runs.foldl (SweepState.step drop) st).out →
      drop ((runs.foldl (SweepState.step drop) st).debt x) = false := by
  intro runs
  induction runs with
  | nil => intro st h0 h; exact h0 h
  | cons L rest ih =>
    intro st _ h
    rw [List.foldl_cons] at h ⊢
    refine ih _ (fun hx => ?_) h
    have : x ∉ univ.filter fun x =>
        drop (if x ∉ st.out ∧ x ∈ L.fail then st.debt x + L.w else st.debt x) :=
      fun hm => hx (Finset.mem_union_right _ hm)
    simpa [SweepState.step] using this

/-- **Demand lemma (66N Loop 5).** Assume the drop rule fires at every debt of
at least one, and all weights are nonnegative. If a row is still available after
the sweep, then for every family of serving lists of total weight at least one,
some serving list proposed at that row. -/
theorem demand_lemma (drop : ℚ → Bool) (hdrop : ∀ d, 1 ≤ d → drop d = true)
    (runs : List (Run R)) (hw : ∀ L ∈ runs, 0 ≤ L.w) (x : R)
    (hx : x ∉ (sweep drop runs).out) (serving : Run R → Bool)
    (hcov : 1 ≤ ((runs.filter serving).map Run.w).sum) :
    ∃ L ∈ runs, serving L = true ∧ x ∉ L.fail := by
  by_contra hne
  have hall : ∀ L ∈ runs, serving L = true → decide (x ∈ L.fail) = true := by
    intro L hL hs
    by_contra hf
    exact hne ⟨L, hL, hs, by simpa using hf⟩
  have hle := sum_filter_mono runs serving (fun L => decide (x ∈ L.fail)) Run.w hall hw
  obtain ⟨hd, _⟩ := debt_of_not_out drop x runs (SweepState.init drop) hx
  have hnd := not_drop_of_not_out drop x runs (SweepState.init drop) (fun h => by
    simp only [SweepState.init, Finset.mem_filter, Finset.mem_univ, true_and] at h
    simpa [SweepState.init] using h) hx
  have hlt : (sweep drop runs).debt x < 1 := by
    by_contra hge
    have := hdrop _ (not_lt.mp hge)
    unfold sweep at this
    rw [hnd] at this; exact absurd this (by simp)
  unfold sweep at hlt
  rw [hd] at hlt
  simp only [SweepState.init, zero_add] at hlt
  linarith

/-- Debt and omission invariant for a sound drop rule. -/
theorem sweep_invariant (drop : ℚ → Bool) (hsound : ∀ d, 0 ≤ d → drop d = true → 1 ≤ d) :
    ∀ (runs : List (Run R)) (st : SweepState R), (∀ L ∈ runs, 0 ≤ L.w) →
      (∀ x, 0 ≤ st.debt x) → (∀ x ∈ st.out, 1 ≤ st.debt x) →
      (∀ x, 0 ≤ (runs.foldl (SweepState.step drop) st).debt x) ∧
        (∀ x ∈ (runs.foldl (SweepState.step drop) st).out,
          1 ≤ (runs.foldl (SweepState.step drop) st).debt x) := by
  intro runs
  induction runs with
  | nil => intro st _ h1 h2; exact ⟨h1, h2⟩
  | cons L rest ih =>
    intro st hw h1 h2
    rw [List.foldl_cons]
    have hL := hw L List.mem_cons_self
    apply ih _ (fun M hM => hw M (List.mem_cons_of_mem _ hM))
    · intro x
      simp only [SweepState.step]
      split_ifs <;> linarith [h1 x]
    · intro x hx
      simp only [SweepState.step, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and] at hx ⊢
      rcases hx with hx | hx
      · simp only [hx, not_true_eq_false, false_and, ↓reduceIte]; exact h2 x hx
      · refine hsound _ ?_ hx
        split_ifs <;> linarith [h1 x]

/-- **Exact debt accumulation per list.** The total debt grows by the list weight
times the number of available rows on which the list failed. -/
theorem step_total_debt (drop : ℚ → Bool) (st : SweepState R) (L : Run R) :
    ∑ x, (st.step drop L).debt x
      = ∑ x, st.debt x + L.w * ((L.fail.filter fun x => x ∉ st.out).card) := by
  simp only [SweepState.step]
  have : ∀ x, (if x ∉ st.out ∧ x ∈ L.fail then st.debt x + L.w else st.debt x)
      = st.debt x + (if x ∈ L.fail.filter (fun x => x ∉ st.out) then L.w else 0) := by
    intro x
    by_cases h1 : x ∈ st.out <;> by_cases h2 : x ∈ L.fail <;> simp [h1, h2]
  simp_rw [this, Finset.sum_add_distrib]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem sweep_total_debt_le (drop : ℚ → Bool) :
    ∀ (runs : List (Run R)) (st : SweepState R), (∀ L ∈ runs, 0 ≤ L.w) →
      ∑ x, (runs.foldl (SweepState.step drop) st).debt x
        ≤ ∑ x, st.debt x + (runs.map fun L => L.w * (L.fail.card : ℚ)).sum := by
  intro runs
  induction runs with
  | nil => intro st _; simp
  | cons L rest ih =>
    intro st hw
    rw [List.foldl_cons, List.map_cons, List.sum_cons]
    have h := ih (st.step drop L) (fun M hM => hw M (List.mem_cons_of_mem _ hM))
    rw [step_total_debt] at h
    have hL := hw L List.mem_cons_self
    have hc : ((L.fail.filter fun x => x ∉ st.out).card : ℚ) ≤ L.fail.card := by
      exact_mod_cast Finset.card_filter_le _ _
    have := mul_le_mul_of_nonneg_left hc hL
    linarith

/-- **Omission bound with no rounding.** For a sound drop rule, the number of
omitted rows is at most the total debt, which is at most `Σ ω · |failures|`.
Fractional weights enter exactly. -/
theorem omitted_le_debt (drop : ℚ → Bool) (hsound : ∀ d, 0 ≤ d → drop d = true → 1 ≤ d)
    (runs : List (Run R)) (hw : ∀ L ∈ runs, 0 ≤ L.w) :
    ((sweep drop runs).out.card : ℚ) ≤ ∑ x, (sweep drop runs).debt x ∧
      ∑ x, (sweep drop runs).debt x ≤ (runs.map fun L => L.w * (L.fail.card : ℚ)).sum := by
  have h0 : ∀ x ∈ (SweepState.init drop : SweepState R).out,
      1 ≤ (SweepState.init drop : SweepState R).debt x := by
    intro x hx
    simp only [SweepState.init, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact hsound 0 le_rfl hx
  obtain ⟨hnn, hge⟩ := sweep_invariant drop hsound runs _ hw (fun _ => le_rfl) h0
  refine ⟨?_, ?_⟩
  · calc ((sweep drop runs).out.card : ℚ)
        = ∑ x ∈ (sweep drop runs).out, (1 : ℚ) := by simp
      _ ≤ ∑ x ∈ (sweep drop runs).out, (sweep drop runs).debt x :=
          Finset.sum_le_sum fun x hx => hge x hx
      _ ≤ ∑ x, (sweep drop runs).debt x :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun x _ _ => hnn x)
  · have := sweep_total_debt_le drop runs (SweepState.init drop) hw
    have hz : ∑ x, (SweepState.init drop : SweepState R).debt x = 0 := by
      simp [SweepState.init]
    rw [hz, zero_add] at this
    exact this

/-- The two properties the Loop 5 sweep needs from its drop rule. -/
def DemandLemma (drop : ℚ → Bool) (runs : List (Run R)) : Prop :=
  ∀ x, x ∉ (sweep drop runs).out → ∀ serving : Run R → Bool,
    1 ≤ ((runs.filter serving).map Run.w).sum → ∃ L ∈ runs, serving L = true ∧ x ∉ L.fail

def CountBound (drop : ℚ → Bool) (runs : List (Run R)) : Prop :=
  ((sweep drop runs).out.card : ℚ) ≤ (runs.map fun L => L.w * (L.fail.card : ℚ)).sum

/-- Sufficiency: a drop rule that fires exactly at debts of at least one gives
both properties on every instance with nonnegative weights. -/
theorem exact_rule_sufficient (drop : ℚ → Bool) (h : ∀ d, 0 ≤ d → (drop d = true ↔ 1 ≤ d))
    (runs : List (Run R)) (hw : ∀ L ∈ runs, 0 ≤ L.w) :
    DemandLemma drop runs ∧ CountBound drop runs := by
  refine ⟨fun x hx serving hcov =>
    demand_lemma drop (fun d hd => (h d (by linarith)).mpr hd) runs hw x hx serving hcov, ?_⟩
  obtain ⟨a, b⟩ := omitted_le_debt drop (fun d hd hdr => (h d hd).mp hdr) runs hw
  exact le_trans a b

theorem paper_rule_sound (runs : List (Run R)) (hw : ∀ L ∈ runs, 0 ≤ L.w) :
    DemandLemma paperDrop runs ∧ CountBound paperDrop runs :=
  exact_rule_sufficient paperDrop (fun d _ => by simp [paperDrop]) runs hw

end Sweep

section DropRule

/-- One row, one list of weight `d` that fails on it. -/
def oneRun (d : ℚ) : List (Run (Fin 1)) := [⟨[0], d, {0}, 0⟩]

theorem sweep_oneRun (drop : ℚ → Bool) (h0 : drop 0 = false) (d : ℚ) :
    (sweep drop (oneRun d)).debt 0 = d ∧
      ((0 : Fin 1) ∈ (sweep drop (oneRun d)).out ↔ drop d = true) := by
  simp [sweep, oneRun, SweepState.step, SweepState.init, h0]

/-- **Necessity: the exact debt rule is forced.** If a drop rule gives both the
demand lemma and the omission bound on every one-row instance, then on
nonnegative debts it fires exactly when the debt is at least one. -/
theorem exact_rule_necessary (drop : ℚ → Bool)
    (h : ∀ runs : List (Run (Fin 1)), (∀ L ∈ runs, 0 ≤ L.w) →
      DemandLemma drop runs ∧ CountBound drop runs) :
    ∀ d, 0 ≤ d → (drop d = true ↔ 1 ≤ d) := by
  have h0 : drop 0 = false := by
    by_contra h0
    have hcb := (h [] (by simp)).2
    simp only [CountBound, sweep, List.foldl_nil, SweepState.init, List.map_nil,
      List.sum_nil] at hcb
    have : (univ.filter fun _ : Fin 1 => drop 0 = true) = univ := by
      simp [Bool.not_eq_false] at h0; simp [h0]
    rw [this] at hcb
    norm_num at hcb
  intro d hd
  obtain ⟨hdebt, hout⟩ := sweep_oneRun drop h0 d
  have hw : ∀ L ∈ oneRun d, 0 ≤ L.w := by simp [oneRun, hd]
  obtain ⟨hDL, hCB⟩ := h (oneRun d) hw
  constructor
  · intro hdr
    have hmem := hout.mpr hdr
    have hcard : (sweep drop (oneRun d)).out = univ := by
      ext x; fin_cases x; simpa using hmem
    simp only [CountBound, hcard] at hCB
    simpa [oneRun] using hCB
  · intro h1
    by_contra hdr
    have hnot : (0 : Fin 1) ∉ (sweep drop (oneRun d)).out := fun hm =>
      hdr (hout.mp hm)
    obtain ⟨L, hL, _, hf⟩ := hDL 0 hnot (fun _ => true) (by simpa [oneRun] using h1)
    simp [oneRun] at hL
    subst hL
    simp at hf

/-- **The drop rule characterization.** On the one-row instances, the demand lemma
and the omission bound hold for all nonnegative weights if and only if the rule
fires exactly at debts of at least one. -/
theorem exact_debt_rule_iff (drop : ℚ → Bool) :
    (∀ runs : List (Run (Fin 1)), (∀ L ∈ runs, 0 ≤ L.w) →
      DemandLemma drop runs ∧ CountBound drop runs) ↔
    ∀ d, 0 ≤ d → (drop d = true ↔ 1 ≤ d) :=
  ⟨exact_rule_necessary drop, fun h runs hw => exact_rule_sufficient drop h runs hw⟩

/-- In particular, the strict rule `1 < debt` is not exact. -/
theorem strictDrop_not_exact : ¬ ∀ d : ℚ, 0 ≤ d → (strictDrop d = true ↔ 1 ≤ d) := by
  intro h
  have := (h 1 (by norm_num)).mpr le_rfl
  simp [strictDrop] at this

end DropRule

/-! ### Referee finding F1 on the cyclic triangle -/

section TriangleSweep

/-- The three cyclic charts of weight `1/2`, all of version `0`, with failure
sets read from a nine-bit mask. Bit `3 j + i` means chart `j` failed on row `i`. -/
def triRuns (mask : ℕ) : List (Run (Fin 3)) :=
  [⟨[0, 1, 2], 1 / 2, univ.filter (fun i : Fin 3 => mask.testBit i.val), 0⟩,
   ⟨[1, 2, 0], 1 / 2, univ.filter (fun i : Fin 3 => mask.testBit (3 + i.val)), 0⟩,
   ⟨[2, 0, 1], 1 / 2, univ.filter (fun i : Fin 3 => mask.testBit (6 + i.val)), 0⟩]

/-- The coverage step for a subsequent witness version: every row still available
has, for its own demand, a serving chart that proposed there. -/
def triCoverageOK (drop : ℚ → Bool) (mask : ℕ) : Bool :=
  decide (∀ x : Fin 3, x ∉ (sweep drop (triRuns mask)).out →
    ∃ L ∈ triRuns mask, Serves L.ord (triSlice x) x ∧ x ∉ L.fail)

/-- Row `0` fails on both of its serving charts, `0` and `2`. -/
def f1Mask : ℕ := 0b001000001

/-- **F1 as a theorem: the strict rule breaks the coverage step.** With the strict
rule, row `0` reaches debt exactly one, stays available to the subsequent version,
and is demanded with coverage exactly one, yet no serving chart proposed there. -/
theorem strict_rule_breaks_coverage :
    (0 : Fin 3) ∉ (sweep strictDrop (triRuns f1Mask)).out ∧
    (sweep strictDrop (triRuns f1Mask)).debt 0 = 1 ∧
    (((triRuns f1Mask).filter fun L => decide (Serves L.ord (triSlice 0) 0)).map Run.w).sum = 1 ∧
    ¬ DemandLemma strictDrop (triRuns f1Mask) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun h => ?_⟩
  obtain ⟨L, hL, hs, hf⟩ := h 0 (by decide +kernel)
    (fun L => decide (Serves L.ord (triSlice 0) 0)) (by decide +kernel)
  revert L
  decide +kernel

/-- The paper rule passes the coverage step on all `512` failure masks, while the
strict rule fails on exactly `169` of them. This matches the referee count R4. -/
theorem triangle_mask_census :
    ((List.range 512).filter fun m => triCoverageOK paperDrop m).length = 512 ∧
    ((List.range 512).filter fun m => !triCoverageOK strictDrop m).length = 169 := by
  unfold triCoverageOK
  decide +kernel

/-- **Zero rounding gap on the triangle.** When every chart fails everywhere, the
omitted count equals the accumulated debt, three rows each of debt exactly one.
The fractional weights `1/2` are charged with no rounding to the integral price. -/
theorem triangle_zero_gap :
    (sweep paperDrop (triRuns 511)).out.card = 3 ∧
    ∑ x, (sweep paperDrop (triRuns 511)).debt x = 3 := by
  refine ⟨by decide +kernel, ?_⟩
  rw [Fin.sum_univ_three]
  decide +kernel

end TriangleSweep

/-! ## Part C. Callable boundaries and the depth-weighted functional (9) -/

section Trees

/-- A local decision tree over points `P` with outcomes `O`. -/
inductive LTree (P O : Type) where
  | out : O → LTree P O
  | split : (P → Bool) → LTree P O → LTree P O → LTree P O

namespace LTree

variable {P O : Type}

def eval : LTree P O → P → O
  | out o, _ => o
  | split f a b, p => if f p then a.eval p else b.eval p

/-- Outcome weight one; a binary decision costs `c` times its children. -/
def cost (c : ℚ) : LTree P O → ℚ
  | out _ => 1
  | split _ a b => c * (a.cost c + b.cost c)

/-- Depths of all outcomes. -/
def depths : LTree P O → List ℕ
  | out _ => [0]
  | split _ a b => (a.depths ++ b.depths).map (· + 1)

/-- The recursive cost is `Σ_o c ^ d_o`. -/
theorem cost_eq_sum (c : ℚ) (t : LTree P O) : t.cost c = (t.depths.map (c ^ ·)).sum := by
  induction t with
  | out o => simp [cost, depths]
  | split f a b iha ihb =>
    simp only [cost, depths, List.map_map, iha, ihb, List.map_append, List.sum_append]
    have h : ∀ l : List ℕ, (l.map ((c ^ ·) ∘ (· + 1))).sum = c * (l.map (c ^ ·)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons d l ih => simp only [List.map_cons, List.sum_cons, ih, Function.comp, pow_succ]; ring
    rw [h, h]; ring

theorem one_le_cost {c : ℚ} (hc : 1 ≤ c) (t : LTree P O) : 1 ≤ t.cost c := by
  induction t with
  | out o => simp [cost]
  | split f a b iha ihb => simp only [cost]; nlinarith

end LTree

/-- An outer tree with tests on points and data at its leaves. -/
inductive OTree (P Lf : Type) where
  | leaf : Lf → OTree P Lf
  | split : (P → Bool) → OTree P Lf → OTree P Lf → OTree P Lf

namespace OTree

variable {P Lf : Type}

def W (c : ℚ) (wt : Lf → ℚ) : OTree P Lf → ℚ
  | leaf l => c * wt l
  | split _ a b => c * (a.W c wt + b.W c wt)

def leaves : OTree P Lf → List (ℕ × Lf)
  | leaf l => [(0, l)]
  | split _ a b => (a.leaves ++ b.leaves).map fun p => (p.1 + 1, p.2)

/-- The recursive outer weight is `Σ_ℓ c ^ (d_ℓ + 1) · wt ℓ`. -/
theorem W_eq_sum (c : ℚ) (wt : Lf → ℚ) (t : OTree P Lf) :
    t.W c wt = (t.leaves.map fun p => c ^ (p.1 + 1) * wt p.2).sum := by
  induction t with
  | leaf l => simp [W, leaves]
  | split f a b iha ihb =>
    simp only [W, leaves, iha, ihb, List.map_append, List.sum_append, List.map_map]
    have h : ∀ l : List (ℕ × Lf),
        (l.map ((fun p => c ^ (p.1 + 1) * wt p.2) ∘ fun p => (p.1 + 1, p.2))).sum
          = c * (l.map fun p => c ^ (p.1 + 1) * wt p.2).sum := by
      intro l
      rw [← List.sum_map_mul_left]
      congr 1
      apply List.map_congr_left
      intro p _
      simp only [Function.comp]; ring
    rw [h, h]; ring

end OTree

/-- **The functional (9).** Leaves carry lists of versions, each a price `θ` and a
local tree. Then `W = Σ_ℓ c^(d_ℓ+1) Σ_j θ_ℓj Σ_o c^(d_ℓjo)`. -/
def leafWeight {P O : Type} (c : ℚ) (vs : List (ℚ × LTree P O)) : ℚ :=
  (vs.map fun v => v.1 * v.2.cost c).sum

def functional9 {P O : Type} (c : ℚ) (t : OTree P (List (ℚ × LTree P O))) : ℚ :=
  t.W c (leafWeight c)

theorem functional9_eq {P O : Type} (c : ℚ) (t : OTree P (List (ℚ × LTree P O))) :
    functional9 c t = (t.leaves.map fun ℓ => c ^ (ℓ.1 + 1) *
      (ℓ.2.map fun v => v.1 * (v.2.depths.map (c ^ ·)).sum).sum).sum := by
  rw [functional9, OTree.W_eq_sum]
  congr 1
  apply List.map_congr_left
  intro ℓ _
  simp only [leafWeight, LTree.cost_eq_sum]

end Trees

section Boundary

/-- Outcomes of a local routine: a fixed failed input, or a transfer. -/
inductive Out (J : ℕ) where
  | fail (clause : ℕ) : Out J
  | call (j : Fin J) : Out J

/-- **Callable boundary** at one outer leaf. Each version has a callable predicate
and a local tree. On every callable point, a transfer goes to a strictly earlier
version that is callable there. The start has the full predicate. -/
structure Boundary (R Y : Type) (J : ℕ) where
  callable : Fin J → R → Y → Bool
  tree : Fin J → LTree (R × Y) (Out J)
  start : Fin J
  start_full : ∀ x y, callable start x y = true
  transfer_ok : ∀ j x y j', callable j x y = true → (tree j).eval (x, y) = Out.call j' →
    j' < j ∧ callable j' x y = true

variable {R Y : Type} {J : ℕ}

/-- Demands of a version: the start demands the cell; otherwise, all transfers to
it from callable points of other versions. -/
def Boundary.Demand (B : Boundary R Y J) (j' : Fin J) (x : R) (y : Y) : Prop :=
  j' = B.start ∨ ∃ j, B.callable j x y = true ∧ (B.tree j).eval (x, y) = Out.call j'

theorem Boundary.demand_callable (B : Boundary R Y J) {j' : Fin J} {x : R} {y : Y}
    (h : B.Demand j' x y) : B.callable j' x y = true := by
  rcases h with rfl | ⟨j, hc, he⟩
  · exact B.start_full x y
  · exact (B.transfer_ok j x y j' hc he).2

variable [DecidableEq R]

/-- A priced boundary: one feasible fractional row-order cover per version. -/
structure Priced (B : Boundary R Y J) where
  cover : Fin J → Cover R
  feasible : ∀ j, Feasible (cover j) (fun y x => B.callable j x y) (B.Demand j)

/-- `θ_j`. -/
def Priced.theta {B : Boundary R Y J} (pr : Priced B) (j : Fin J) : ℚ := (pr.cover j).price

/-- The leaf weight `Σ_j θ_j Σ_o c^(d_jo)`. -/
def Priced.weight {B : Boundary R Y J} (pr : Priced B) (c : ℚ) : ℚ :=
  ∑ j, pr.theta j * (B.tree j).cost c

theorem Priced.one_le_theta {B : Boundary R Y J} (pr : Priced B) (j : Fin J) :
    1 ≤ pr.theta j := le_max_left _ _

/-- **Every boundary can be priced**, by singleton-first orders, with
`θ_j ≤ max 1 |rows|`. -/
theorem Boundary.priceable [Fintype R] (B : Boundary R Y J) :
    ∃ pr : Priced B, ∀ j, pr.theta j ≤ max 1 (Fintype.card R : ℚ) := by
  refine ⟨⟨fun _ => singletonCover (Finset.univ.toList), fun j =>
    singletonCover_feasible _ (fun x => Finset.mem_toList.mpr (Finset.mem_univ x)) _ _
      (fun x y h => B.demand_callable h)⟩, fun j => ?_⟩
  simp only [Priced.theta, Cover.price, singletonCover_total, Finset.length_toList,
    Finset.card_univ, le_refl]

end Boundary

/-! ## Part D. Stored Stabbing Planes, exact store truth, and the 65N family -/

section Stored

variable {Z ι : Type} [DecidableEq ι]

/-- Exact store truth: every retained slack is nonnegative. -/
def StoreTrue (sl : ι → Z → ℤ) (s : Finset ι) (z : Z) : Prop := ∀ u ∈ s, 0 ≤ sl u z

instance (sl : ι → Z → ℤ) (s : Finset ι) (z : Z) : Decidable (StoreTrue sl s z) :=
  inferInstanceAs (Decidable (∀ u ∈ s, 0 ≤ sl u z))

omit [DecidableEq ι] in
/-- **The nonlinear promise (11)** `Σ_u min(0, u) ≥ 0` is exactly store truth. -/
theorem storeTrue_iff_promise (sl : ι → Z → ℤ) (s : Finset ι) (z : Z) :
    StoreTrue sl s z ↔ 0 ≤ ∑ u ∈ s, min 0 (sl u z) := by
  constructor
  · intro h
    rw [Finset.sum_eq_zero fun u hu => min_eq_left (h u hu)]
  · intro h u hu
    have hnp : ∀ v ∈ s, min 0 (sl v z) ≤ 0 := fun v _ => min_le_left _ _
    have hz : ∑ v ∈ s, min 0 (sl v z) = 0 :=
      le_antisymm (Finset.sum_nonpos hnp) h
    have := (Finset.sum_eq_zero_iff_of_nonpos hnp).mp hz u hu
    by_contra hneg
    rw [min_eq_right (le_of_lt (not_le.mp hneg))] at this
    exact hneg (le_of_eq this.symm)

/-- **Sound transfer at an integral split.** If the parent store is true and the
children keep a subset of the parent's occurrences plus their answer, then the
child selected by the actual answer is true. Integrality makes the split exhaustive. -/
theorem split_transfer (sl : ι → Z → ℤ) {s sYes sNo : Finset ι} {yes no : ι}
    (hint : ∀ z, sl no z = -1 - sl yes z) (hY : sYes ⊆ insert yes s) (hN : sNo ⊆ insert no s)
    {z : Z} (h : StoreTrue sl s z) :
    (0 ≤ sl yes z → StoreTrue sl sYes z) ∧ (sl yes z < 0 → StoreTrue sl sNo z) := by
  refine ⟨fun hy u hu => ?_, fun hn u hu => ?_⟩
  · rcases Finset.mem_insert.mp (hY hu) with rfl | hu
    · exact hy
    · exact h u hu
  · rcases Finset.mem_insert.mp (hN hu) with rfl | hu
    · rw [hint z]; omega
    · exact h u hu

omit [DecidableEq ι] in
/-- **Sound leaf.** If a nonnegative combination of retained slacks, the input
slack and a nonnegative box term is identically `-1`, then the input is falsified
at every true point of the store. -/
theorem leaf_falsifies (sl : ι → Z → ℤ) (s : Finset ι) (lam : ι → ℤ) (inp box : Z → ℤ)
    (hlam : ∀ u ∈ s, 0 ≤ lam u) (hbox : ∀ z, 0 ≤ box z)
    (hid : ∀ z, ∑ u ∈ s, lam u * sl u z + inp z + box z = -1) {z : Z}
    (h : StoreTrue sl s z) : inp z < 0 := by
  have : 0 ≤ ∑ u ∈ s, lam u * sl u z :=
    Finset.sum_nonneg fun u hu => mul_nonneg (hlam u hu) (h u hu)
  have := hid z
  linarith [hbox z]

/-- One node of a stored proof: an integral split with its two answer occurrences
and two children, or a leaf naming a failed input. -/
inductive SPStep (S : ℕ) (ι : Type) where
  | split (yes no : ι) (cYes cNo : Fin S) : SPStep S ι
  | leaf (clause : ℕ) : SPStep S ι

/-- A stored Stabbing Planes DAG with exact store truth. Children have smaller
indices, so version order is a topological order. -/
structure StoredSP (Z ι : Type) [DecidableEq ι] (S : ℕ) where
  sl : ι → Z → ℤ
  store : Fin S → Finset ι
  step : Fin S → SPStep S ι
  root : Fin S
  root_empty : store root = ∅
  integral : ∀ j yes no cy cn, step j = .split yes no cy cn → ∀ z, sl no z = -1 - sl yes z
  keepYes : ∀ j yes no cy cn, step j = .split yes no cy cn → store cy ⊆ insert yes (store j)
  keepNo : ∀ j yes no cy cn, step j = .split yes no cy cn → store cn ⊆ insert no (store j)
  topo : ∀ j yes no cy cn, step j = .split yes no cy cn → cy < j ∧ cn < j
  falsified : ℕ → Z → Prop
  leafSound : ∀ j cl, step j = .leaf cl → ∀ z, StoreTrue sl (store j) z → falsified cl z

variable {S : ℕ} {R Y : Type}

/-- The local routine of a node: its own test, then transfer to the answer child. -/
def stepTree (sl : ι → Z → ℤ) (e : R → Y → Z) : SPStep S ι → LTree (R × Y) (Out S)
  | .split yes _ cy cn =>
      .split (fun p => decide (0 ≤ sl yes (e p.1 p.2))) (.out (.call cy)) (.out (.call cn))
  | .leaf cl => .out (.fail cl)

omit [DecidableEq ι] in
theorem stepTree_cost_le (sl : ι → Z → ℤ) (e : R → Y → Z) (st : SPStep S ι) {c : ℚ}
    (hc : 1 ≤ c) : (stepTree sl e st).cost c ≤ 2 * c := by
  cases st with
  | split yes no cy cn => simp [stepTree, LTree.cost]; linarith
  | leaf cl => simp [stepTree, LTree.cost]; linarith

/-- **Compilation with one outer cell.** The callable predicate of a version is the
exact store truth at the encoded point. Every transfer goes to a provably true child. -/
def StoredSP.compile (Pf : StoredSP Z ι S) (e : R → Y → Z) : Boundary R Y S where
  callable j x y := decide (StoreTrue Pf.sl (Pf.store j) (e x y))
  tree j := stepTree Pf.sl e (Pf.step j)
  start := Pf.root
  start_full x y := by simp [StoreTrue, Pf.root_empty]
  transfer_ok j x y j' hc he := by
    have hc' : StoreTrue Pf.sl (Pf.store j) (e x y) := of_decide_eq_true hc
    cases hs : Pf.step j with
    | split yes no cy cn =>
      rw [hs] at he
      have htr := split_transfer Pf.sl (Pf.integral j yes no cy cn hs)
        (Pf.keepYes j yes no cy cn hs) (Pf.keepNo j yes no cy cn hs) hc'
      have ht := Pf.topo j yes no cy cn hs
      by_cases hy : 0 ≤ Pf.sl yes (e x y)
      · simp only [stepTree, LTree.eval, hy, decide_true, ↓reduceIte, Out.call.injEq] at he
        subst he
        exact ⟨ht.1, decide_eq_true (htr.1 hy)⟩
      · simp only [stepTree, LTree.eval, hy, decide_false, Bool.false_eq_true, ↓reduceIte,
          Out.call.injEq] at he
        subst he
        exact ⟨ht.2, decide_eq_true (htr.2 (not_le.mp hy))⟩
    | leaf cl =>
      rw [hs] at he
      simp [stepTree, LTree.eval] at he

/-- Outputs of the compiled routines are sound: a reached failed input is falsified. -/
theorem StoredSP.compile_fail_sound (Pf : StoredSP Z ι S) (e : R → Y → Z) (j : Fin S)
    (x : R) (y : Y) (cl : ℕ) (hc : (Pf.compile e).callable j x y = true)
    (he : ((Pf.compile e).tree j).eval (x, y) = Out.fail cl) : Pf.falsified cl (e x y) := by
  have hc' : StoreTrue Pf.sl (Pf.store j) (e x y) := of_decide_eq_true hc
  simp only [StoredSP.compile] at he
  cases hs : Pf.step j with
  | split yes no cy cn =>
    rw [hs] at he
    simp only [stepTree, LTree.eval] at he
    split_ifs at he
  | leaf cl' =>
    rw [hs] at he
    simp only [stepTree, LTree.eval, Out.fail.injEq] at he
    subst he
    exact Pf.leafSound j cl' hs _ hc'

/-- **Compilation bound tracking `θ`.** With one outer cell, `W = c Σ_j θ_j cost_j`,
and since every compiled routine costs at most `2c`, `W ≤ 2 c² Σ_j θ_j`. -/
theorem StoredSP.compile_weight_le [DecidableEq R] (Pf : StoredSP Z ι S) (e : R → Y → Z)
    (pr : Priced (Pf.compile e)) {c : ℚ} (hc : 1 ≤ c) :
    c * pr.weight c ≤ 2 * c ^ 2 * ∑ j, pr.theta j := by
  unfold Priced.weight
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have h1 := stepTree_cost_le Pf.sl e (Pf.step j) hc
  have h2 := pr.one_le_theta j
  have : pr.theta j * ((Pf.compile e).tree j).cost c ≤ pr.theta j * (2 * c) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  simp only [StoredSP.compile] at this ⊢
  nlinarith

theorem StoredSP.compile_weight_le_uniform [DecidableEq R] (Pf : StoredSP Z ι S)
    (e : R → Y → Z) (pr : Priced (Pf.compile e)) {c θ : ℚ} (hc : 1 ≤ c)
    (hθ : ∀ j, pr.theta j ≤ θ) : c * pr.weight c ≤ 2 * c ^ 2 * θ * S := by
  have h := Pf.compile_weight_le e pr hc
  have : ∑ j, pr.theta j ≤ ∑ _j : Fin S, θ := Finset.sum_le_sum fun j _ => hθ j
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  have hc2 : 0 ≤ 2 * c ^ 2 := by positivity
  nlinarith

end Stored

section Census65N

variable {V : Type}

/-- Value of a literal `(v, pol)`: one when `z v = pol`. -/
def litVal (z : V → Bool) (l : V × Bool) : ℤ := if z l.1 = l.2 then 1 else 0

/-- The store occurrences of the 65N family (Loop 3). There are retained bit
answers (address and private scans, site endpoints), negated literal sums (the
aggregation `-D` and the endpoint sum `-g_i`), and slacks of a single control
pair (`u`, `t`, the extreme answers, the late `a` split, and the mismatch
slacks (6)). -/
inductive Occ (V : Type) where
  | bit (v : V) (b : Bool) : Occ V
  | negSum (ls : List (V × Bool)) : Occ V
  | ctrl (a b : V) (f : Bool → Bool → ℤ) : Occ V

/-- Slack of an occurrence at a Boolean point. A bit answer has slack zero on the
answer and `-1` otherwise. -/
def Occ.eval (z : V → Bool) : Occ V → ℤ
  | bit v b => if z v = b then 0 else -1
  | negSum ls => -(ls.map (litVal z)).sum
  | ctrl a b f => f (z a) (z b)

/-- Literal fixings forced by an occurrence. -/
def Occ.fixes : Occ V → List (V × Bool)
  | bit v b => [(v, b)]
  | negSum ls => ls.map fun l => (l.1, !l.2)
  | ctrl _ _ _ => []

/-- Pattern condition on the control pair. -/
def Occ.pat : Occ V → Bool → Bool → Bool
  | bit _ _ => fun _ _ => true
  | negSum _ => fun _ _ => true
  | ctrl _ _ f => fun p q => decide (0 ≤ f p q)

/-- The occurrence reads at most the control pair `(α, β)`. -/
def Occ.OnPair (α β : V) : Occ V → Prop
  | ctrl a b _ => a = α ∧ b = β
  | _ => True

theorem litsum_nonpos_iff (z : V → Bool) (ls : List (V × Bool)) :
    0 ≤ -(ls.map (litVal z)).sum ↔ ∀ l ∈ ls, z l.1 = !l.2 := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    have hnn : 0 ≤ (ls.map (litVal z)).sum :=
      List.sum_nonneg (fun a ha => by
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
        unfold litVal; split_ifs <;> norm_num)
    simp only [List.map_cons, List.sum_cons, List.forall_mem_cons]
    rw [← ih]
    unfold litVal at hnn ⊢
    cases hz : z l.1 <;> cases hl : l.2 <;> simp <;> omega

/-- **Census of one occurrence.** On the Boolean cube the truth of an occurrence
on the pair `(α, β)` is a conjunction of literal fixings and a pattern condition. -/
theorem Occ.truth_iff (o : Occ V) {α β : V} (ho : o.OnPair α β) (z : V → Bool) :
    0 ≤ o.eval z ↔ (∀ l ∈ o.fixes, z l.1 = l.2) ∧ o.pat (z α) (z β) = true := by
  cases o with
  | bit v b =>
    simp only [Occ.eval, Occ.fixes, Occ.pat, List.mem_singleton, forall_eq, and_true]
    split_ifs with h <;> simp [h]
  | negSum ls =>
    simp only [Occ.eval, Occ.fixes, Occ.pat, List.mem_map, and_true, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂]
    exact litsum_nonpos_iff z ls
  | ctrl a b f =>
    obtain ⟨rfl, rfl⟩ := ho
    simp [Occ.eval, Occ.fixes, Occ.pat]

/-- A store shape: literal fixings and a pattern set on one control pair. -/
structure Shape (V : Type) where
  fix : List (V × Bool)
  α : V
  β : V
  pat : Bool → Bool → Bool

def Shape.truth (sh : Shape V) (z : V → Bool) : Prop :=
  (∀ l ∈ sh.fix, z l.1 = l.2) ∧ sh.pat (z sh.α) (z sh.β) = true

instance (sh : Shape V) (z : V → Bool) : Decidable (sh.truth z) :=
  inferInstanceAs (Decidable ((∀ l ∈ sh.fix, z l.1 = l.2) ∧ sh.pat (z sh.α) (z sh.β) = true))

/-- The shape of a store on the control pair `(α, β)`. -/
def storeShape (st : List (Occ V)) (α β : V) : Shape V where
  fix := st.flatMap Occ.fixes
  α := α
  β := β
  pat p q := st.all fun o => o.pat p q

/-- **Census of a 65N store.** If every occurrence of a store reads at most one
control pair, then its exact truth is literal fixings intersected with a set of
patterns of that pair. An empty truth is the case of contradictory fixings or an
empty pattern set. -/
theorem store_census (st : List (Occ V)) {α β : V} (hst : ∀ o ∈ st, o.OnPair α β)
    (z : V → Bool) : (∀ o ∈ st, 0 ≤ o.eval z) ↔ (storeShape st α β).truth z := by
  simp only [Shape.truth, storeShape, List.mem_flatMap, forall_exists_index, and_imp,
    List.all_eq_true]
  constructor
  · intro h
    refine ⟨fun l o ho hl => ((o.truth_iff (hst o ho) z).mp (h o ho)).1 l hl,
      fun o ho => ((o.truth_iff (hst o ho) z).mp (h o ho)).2⟩
  · rintro ⟨h1, h2⟩ o ho
    exact (o.truth_iff (hst o ho) z).mpr ⟨fun l hl => h1 l o ho hl, h2 o ho⟩

/-- A bipartition of the raw variables between rows and columns. Each variable is
read from the row or from the column on its own side. Restricted one-hot products
with evaluated gates on their own sides are instances. -/
structure Bipart (V R Y : Type) where
  side : V → Bool
  rowVal : V → R → Bool
  colVal : V → Y → Bool

variable {R Y : Type}

def Bipart.pt (B : Bipart V R Y) (x : R) (y : Y) : V → Bool :=
  fun v => if B.side v then B.colVal v y else B.rowVal v x

/-- Row part of rectangle `b`, where `b` is the value of the first control. -/
def Shape.rowRect (sh : Shape V) (B : Bipart V R Y) (b : Bool) (x : R) : Bool :=
  decide ((∀ l ∈ sh.fix, B.side l.1 = false → B.rowVal l.1 x = l.2) ∧
    (B.side sh.α = false → B.rowVal sh.α x = b) ∧
    (B.side sh.β = false → sh.pat b (B.rowVal sh.β x) = true))

/-- Column part of rectangle `b`. -/
def Shape.colRect (sh : Shape V) (B : Bipart V R Y) (b : Bool) (y : Y) : Bool :=
  decide ((∀ l ∈ sh.fix, B.side l.1 = true → B.colVal l.1 y = l.2) ∧
    (B.side sh.α = true → B.colVal sh.α y = b) ∧
    (B.side sh.β = true → sh.pat b (B.colVal sh.β y) = true))

/-- **Two rectangles under every bipartition.** The truth of a store shape at the
point `(x, y)` is the union of two combinatorial rectangles, indexed by the value of
the first control bit. -/
theorem Shape.truth_iff_rect (sh : Shape V) (B : Bipart V R Y) (x : R) (y : Y) :
    sh.truth (B.pt x y) ↔ ∃ b, sh.rowRect B b x = true ∧ sh.colRect B b y = true := by
  simp only [Shape.truth, Shape.rowRect, Shape.colRect, decide_eq_true_eq, Bipart.pt]
  constructor
  · rintro ⟨hfix, hpat⟩
    refine ⟨if B.side sh.α then B.colVal sh.α y else B.rowVal sh.α x, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro l hl hs; have := hfix l hl; simpa [hs] using this
    · intro hs; simp [hs]
    · intro hs; simpa [hs] using hpat
    · intro l hl hs; have := hfix l hl; simpa [hs] using this
    · intro hs; simp [hs]
    · intro hs; simpa [hs] using hpat
  · rintro ⟨b, ⟨r1, r2, r3⟩, c1, c2, c3⟩
    refine ⟨fun l hl => ?_, ?_⟩
    · cases hs : B.side l.1
      · simpa [hs] using r1 l hl hs
      · simpa [hs] using c1 l hl hs
    · have hα : (if B.side sh.α then B.colVal sh.α y else B.rowVal sh.α x) = b := by
        cases hs : B.side sh.α
        · simpa [hs] using r2 hs
        · simpa [hs] using c2 hs
      rw [hα]
      cases hs : B.side sh.β
      · simpa [hs] using r3 hs
      · simpa [hs] using c3 hs

/-- The two rectangles of a shape. -/
def Shape.rects (sh : Shape V) (B : Bipart V R Y) : List ((R → Bool) × (Y → Bool)) :=
  [(sh.rowRect B false, sh.colRect B false), (sh.rowRect B true, sh.colRect B true)]

/-- **`θ ≤ 2` for every store shape under every bipartition.** Two row orders,
each putting one rectangle's rows first, serve every true point. -/
theorem Shape.two_orders [DecidableEq R] [Fintype R] (sh : Shape V) (B : Bipart V R Y)
    (D : R → Y → Prop) (hD : ∀ x y, D x y → sh.truth (B.pt x y)) :
    Feasible (rectCover Finset.univ.toList (sh.rects B))
        (fun y x => decide (sh.truth (B.pt x y))) D ∧
      (rectCover Finset.univ.toList (sh.rects B)).total = 2 := by
  have hT : ∀ x y, decide (sh.truth (B.pt x y)) = true ↔
      ∃ b, sh.rowRect B b x = true ∧ sh.colRect B b y = true := by
    intro x y; rw [decide_eq_true_eq]; exact sh.truth_iff_rect B x y
  refine ⟨rectCover_feasible _ (fun x => Finset.mem_toList.mpr (Finset.mem_univ x))
    (fun x y => decide (sh.truth (B.pt x y))) (sh.rects B) ?_ ?_ D
    (fun x y h => decide_eq_true (hD x y h)), ?_⟩
  · intro r hr x y hx hy
    simp only [Shape.rects, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact (hT x y).mpr ⟨false, hx, hy⟩
    · exact (hT x y).mpr ⟨true, hx, hy⟩
  · intro x y h
    obtain ⟨b, hx, hy⟩ := (hT x y).mp h
    cases b
    · exact ⟨_, List.mem_cons_self, hx, hy⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hx, hy⟩
  · rw [rectCover_total]; rfl

/-- **At most four column slices.** The slice of a shape at a column depends only on
the two column-rectangle bits. -/
theorem Shape.slice_factor (sh : Shape V) (B : Bipart V R Y) :
    ∃ F : Bool → Bool → R → Bool, ∀ y x,
      decide (sh.truth (B.pt x y)) = F (sh.colRect B false y) (sh.colRect B true y) x := by
  refine ⟨fun c0 c1 x => (sh.rowRect B false x && c0) || (sh.rowRect B true x && c1),
    fun y x => ?_⟩
  have h := sh.truth_iff_rect B x y
  by_cases ht : sh.truth (B.pt x y)
  · obtain ⟨b, hx, hy⟩ := h.mp ht
    rw [decide_eq_true ht]
    cases b <;> simp [hx, hy]
  · rw [decide_eq_false ht]
    symm
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff]
    constructor
    · by_contra hc
      simp only [not_or, Bool.not_eq_false] at hc
      exact ht (h.mpr ⟨false, hc.1, hc.2⟩)
    · by_contra hc
      simp only [not_or, Bool.not_eq_false] at hc
      exact ht (h.mpr ⟨true, hc.1, hc.2⟩)

/-- **`θ = 2` on a live split diagonal.** If the controls are on opposite sides, the
pattern set is the diagonal, and both diagonal patterns are live on two rows and two
columns satisfying the fixings, then every feasible cover has total weight at least
two. The two demanded crosses both fail. -/
theorem Shape.split_diagonal_two [DecidableEq R] [DecidableEq Y] (sh : Shape V) (B : Bipart V R Y)
    (hpat : ∀ p q, sh.pat p q = decide (p = q))
    (hα : B.side sh.α = false) (hβ : B.side sh.β = true)
    (x : Bool → R) (y : Bool → Y)
    (hfix : ∀ b c, ∀ l ∈ sh.fix, B.pt (x b) (y c) l.1 = l.2)
    (hxα : ∀ b, B.rowVal sh.α (x b) = b) (hyβ : ∀ b, B.colVal sh.β (y b) = b)
    (C : Cover R) (D : R → Y → Prop) (hD : D (x false) (y false) ∧ D (x true) (y true))
    (hF : Feasible C (fun y x => decide (sh.truth (B.pt x y))) D) : 2 ≤ C.total := by
  have ht : ∀ b c, sh.truth (B.pt (x b) (y c)) ↔ b = c := by
    intro b c
    simp only [Shape.truth, Bipart.pt, hα, hβ, hpat, hxα, hyβ, Bool.false_eq_true,
      ↓reduceIte, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨fun l hl => by simpa [Bipart.pt] using hfix b c l hl, h⟩⟩
  have hx : x false ≠ x true := by
    intro h; have := hxα false; rw [h, hxα true] at this; exact Bool.noConfusion this
  have := hF.matching_le {(x false, y false), (x true, y true)}
    (fun d hd => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact hD.1
      · exact hD.2)
    (fun d hd d' hd' hne => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd hd'
      rcases hd with rfl | rfl <;> rcases hd' with rfl | rfl
      · exact absurd rfl hne
      · simp only [decide_eq_false_iff_not, ht]; decide
      · simp only [decide_eq_false_iff_not, ht]; decide
      · exact absurd rfl hne)
  rw [Finset.card_pair (fun h => hx (Prod.mk.inj h).1)] at this
  exact_mod_cast this

end Census65N

/-! ### The 65N control slacks and their identities (5) and (6) -/

section Identities65N

/-- **The four extreme contradictions (5)** hold on the full real space. -/
theorem extreme_contradictions (a b : ℚ) :
    let t := a - b; let u := a + b - 1
    (-1 - u) + (-1 - t) + 2 * a = -1 ∧ (-1 - u) + (t - 1) + 2 * b = -1 ∧
    (u - 1) + (-1 - t) + 2 * (1 - b) = -1 ∧ (u - 1) + (t - 1) + 2 * (1 - a) = -1 := by
  intro t u
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- **The late mismatch identities (6).** In pattern order `00, 01, 10, 11` the
negative mismatch is `-2a + t`, `-2a + u`, `2(a-1) - u`, `2(a-1) - t`. With `-D`,
`-g` and the guarded clause slack they sum to `-1`. -/
theorem late_mismatch (a b D g : ℚ) :
    let t := a - b; let u := a + b - 1
    (-2 * a + t = -(a + b)) ∧ (-2 * a + u = -(a + (1 - b))) ∧
    (2 * (a - 1) - u = -((1 - a) + b)) ∧ (2 * (a - 1) - t = -((1 - a) + (1 - b))) ∧
    ∀ mism : ℚ, (-D) + (-g) + (-mism) + (D + g + mism - 1) = -1 := by
  intro t u
  refine ⟨by ring, by ring, by ring, by ring, fun m => by ring⟩

/-- On the cube, `-D ≥ 0` for a sum `D` of Boolean literals is the conjunction of
the falsifying answers. -/
theorem aggregate_truth {V : Type} (z : V → Bool) (ls : List (V × Bool)) :
    0 ≤ -(ls.map (litVal z)).sum ↔ ∀ l ∈ ls, litVal z l = 0 := by
  rw [litsum_nonpos_iff]
  apply forall₂_congr
  intro l _
  unfold litVal
  cases z l.1 <;> cases l.2 <;> simp

end Identities65N

/-! ### The compilation bound `W_h ≤ 4 c_h² S_h` on the unchanged 65N family -/

section Compile65N

variable {V ι R Y : Type} [DecidableEq ι] {S : ℕ}

/-- A stored proof whose stores are 65N occurrences, each store reading at most one
control pair. -/
structure Family65N (V ι : Type) [DecidableEq ι] (S : ℕ) extends StoredSP (V → Bool) ι S where
  occ : ι → Occ V
  sl_eq : ∀ u z, sl u z = (occ u).eval z
  pairα : Fin S → V
  pairβ : Fin S → V
  onPair : ∀ j, ∀ u ∈ store j, (occ u).OnPair (pairα j) (pairβ j)

/-- The shape of the store of version `j`. -/
noncomputable def Family65N.shape (F : Family65N V ι S) (j : Fin S) : Shape V :=
  storeShape ((F.store j).toList.map F.occ) (F.pairα j) (F.pairβ j)

theorem Family65N.truth_shape (F : Family65N V ι S) (j : Fin S) (z : V → Bool) :
    StoreTrue F.sl (F.store j) z ↔ (F.shape j).truth z := by
  rw [Family65N.shape, ← store_census]
  · simp only [StoreTrue, F.sl_eq, List.mem_map, Finset.mem_toList, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂]
  · intro o ho
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ho
    exact F.onPair j u (Finset.mem_toList.mp hu)

/-- **Every 65N store is served by two row orders** under every bipartition: the
compiled boundary has a pricing with `θ_j ≤ 2` for every version. -/
theorem Family65N.pricing [DecidableEq R] [Fintype R] (F : Family65N V ι S)
    (B : Bipart V R Y) :
    ∃ pr : Priced (F.compile B.pt), ∀ j, pr.theta j ≤ 2 := by
  refine ⟨⟨fun j => rectCover Finset.univ.toList ((F.shape j).rects B), fun j => ?_⟩,
    fun j => ?_⟩
  · have h := ((F.shape j).two_orders B ((F.compile B.pt).Demand j) (fun x y hd => by
      have := (F.compile B.pt).demand_callable hd
      exact (F.truth_shape j _).mp (of_decide_eq_true this))).1
    have heq : (fun y x => (F.compile B.pt).callable j x y)
        = (fun y x => decide ((F.shape j).truth (B.pt x y))) := by
      funext y x
      simp only [StoredSP.compile]
      exact decide_eq_decide.mpr (F.truth_shape j _)
    rw [heq]; exact h
  · simp only [Priced.theta, Cover.price, rectCover_total, Shape.rects, List.length_cons,
      List.length_nil]
    norm_num

/-- With one outer cell, the functional (9) is `c` times the leaf weight. -/
theorem one_cell_W {P Lf : Type} (c : ℚ) (wt : Lf → ℚ) (l : Lf) :
    (OTree.leaf l : OTree P Lf).W c wt = c * wt l := rfl

/-- **The polynomial compilation bound.** On the unchanged 65N family with `S_h`
supplied vertices, one outer cell and exact store truth give
`W_h = c_h Σ_j θ_j cost_j ≤ 2 c_h² Σ_j θ_j ≤ 4 c_h² S_h`. -/
theorem Family65N.compile_bound [DecidableEq R] [Fintype R] (F : Family65N V ι S)
    (B : Bipart V R Y) {c : ℚ} (hc : 1 ≤ c) :
    ∃ pr : Priced (F.compile B.pt),
      c * pr.weight c ≤ 2 * c ^ 2 * ∑ j, pr.theta j ∧ c * pr.weight c ≤ 4 * c ^ 2 * S := by
  obtain ⟨pr, hpr⟩ := F.pricing B
  refine ⟨pr, F.compile_weight_le B.pt pr hc, ?_⟩
  have := F.compile_weight_le_uniform B.pt pr hc hpr
  linarith

end Compile65N

/-! ## Part E. The conditional pointer-color lower bound (9)

The spread, product-step and fixed-map estimates of 56N and 58N enter as explicit
hypotheses. The 66N-specific deterministic content is proved. It consists of the
exact fractional debt step (fewer than `|P|/c` rows are omitted), the demand lemma
in version order, and the descents through the outer tree and the local tree.
Covers are fractional and fixed before the column, with no rounding. -/

section Conditional9

/-- Pools: rows, a nonempty column family, and the scale `r^(k-|Q|)`. -/
structure PoolSystem (R Y Pool : Type) where
  rows : Pool → Finset R
  cols : Pool → Set Y
  cols_nonempty : ∀ P, (cols P).Nonempty
  scale : Pool → ℚ
  scale_pos : ∀ P, 0 < scale P

variable {R Y Pool : Type}

def PoolSystem.pts (PS : PoolSystem R Y Pool) (P : Pool) : Set (R × Y) :=
  {p | p.1 ∈ PS.rows P ∧ p.2 ∈ PS.cols P}

/-- The weight test `|P| > w r^(k-|Q|)`. -/
def PoolSystem.Beats (PS : PoolSystem R Y Pool) (P : Pool) (w : ℚ) : Prop :=
  w * PS.scale P < (PS.rows P).card

/-- **Product step hypothesis** (agreement property, maximizing fibers and the
fixed-map estimate). At a binary decision, a pool beating `c (w_a + w_b)` has a
subpool on which the decision is constant and which beats the weight of the
chosen child. -/
def PoolSystem.ProductStep (PS : PoolSystem R Y Pool) (c : ℚ) : Prop :=
  ∀ (P : Pool) (f : R × Y → Bool) (wa wb : ℚ), PS.Beats P (c * (wa + wb)) →
    ∃ (P' : Pool) (b : Bool), PS.rows P' ⊆ PS.rows P ∧ PS.pts P' ⊆ PS.pts P ∧
      (∀ p ∈ PS.pts P', f p = b) ∧ PS.Beats P' (if b then wa else wb)

/-- **Local descent.** A pool beating the cost of a local tree reaches a subpool
beating weight one on which the tree has a single outcome. -/
theorem local_descent {O : Type} (PS : PoolSystem R Y Pool) {c : ℚ} (hps : PS.ProductStep c) :
    ∀ (t : LTree (R × Y) O) (P : Pool), PS.Beats P (t.cost c) →
      ∃ (P' : Pool) (o : O), PS.rows P' ⊆ PS.rows P ∧ PS.pts P' ⊆ PS.pts P ∧
        PS.Beats P' 1 ∧ ∀ p ∈ PS.pts P', t.eval p = o := by
  intro t
  induction t with
  | out o => exact fun P h => ⟨P, o, subset_rfl, subset_rfl, by simpa [LTree.cost] using h,
      fun p _ => rfl⟩
  | split f a b iha ihb =>
    intro P h
    obtain ⟨P', bb, hr, hp, hf, hb⟩ := hps P f (a.cost c) (b.cost c) (by simpa [LTree.cost] using h)
    cases bb
    · obtain ⟨P'', o, hr', hp', hB, he⟩ := ihb P' (by simpa using hb)
      refine ⟨P'', o, hr'.trans hr, hp'.trans hp, hB, fun p hpp => ?_⟩
      simp [LTree.eval, hf p (hp' hpp), he p hpp]
    · obtain ⟨P'', o, hr', hp', hB, he⟩ := iha P' (by simpa using hb)
      refine ⟨P'', o, hr'.trans hr, hp'.trans hp, hB, fun p hpp => ?_⟩
      simp [LTree.eval, hf p (hp' hpp), he p hpp]

/-- **Outer descent.** A pool beating the outer weight reaches some leaf with a
subpool beating `c` times that leaf's weight. -/
theorem outer_descent {Lf : Type} (PS : PoolSystem R Y Pool) {c : ℚ} (hps : PS.ProductStep c)
    (wt : Lf → ℚ) :
    ∀ (t : OTree (R × Y) Lf) (P : Pool), PS.Beats P (t.W c wt) →
      ∃ (P' : Pool) (l : Lf) (d : ℕ), (d, l) ∈ t.leaves ∧ PS.rows P' ⊆ PS.rows P ∧
        PS.Beats P' (c * wt l) := by
  intro t
  induction t with
  | leaf l => exact fun P h => ⟨P, l, 0, by simp [OTree.leaves], subset_rfl, h⟩
  | split f a b iha ihb =>
    intro P h
    obtain ⟨P', bb, hr, _, _, hb⟩ := hps P f (a.W c wt) (b.W c wt) (by simpa [OTree.W] using h)
    cases bb
    · obtain ⟨P'', l, d, hl, hr', hB⟩ := ihb P' (by simpa using hb)
      have hm : (d + 1, l) ∈ (OTree.split f a b).leaves := by
        simp only [OTree.leaves, List.mem_map, List.mem_append]
        exact ⟨(d, l), Or.inr hl, rfl⟩
      exact ⟨P'', l, d + 1, hm, hr'.trans hr, hB⟩
    · obtain ⟨P'', l, d, hl, hr', hB⟩ := iha P' (by simpa using hb)
      have hm : (d + 1, l) ∈ (OTree.split f a b).leaves := by
        simp only [OTree.leaves, List.mem_map, List.mem_append]
        exact ⟨(d, l), Or.inl hl, rfl⟩
      exact ⟨P'', l, d + 1, hm, hr'.trans hr, hB⟩

variable [Fintype R] [DecidableEq R]

/-- The data at an outer leaf: a callable boundary with a fractional pricing. -/
structure LeafData (R Y : Type) [DecidableEq R] where
  J : ℕ
  B : Boundary R Y J
  pr : Priced B

/-- The lists of version `j` in the sweep, with their realized failure sets. -/
def versionRuns (ld : LeafData R Y) (fl : Fin ld.J → List R × ℚ → Finset R) (j : ℕ) :
    List (Run R) :=
  if h : j < ld.J then (ld.pr.cover ⟨j, h⟩).map fun e => ⟨e.1, e.2, fl ⟨j, h⟩ e, j⟩ else []

/-- All lists of the versions before `n`, swept in earlier-version order. -/
def runsUpTo (ld : LeafData R Y) (fl : Fin ld.J → List R × ℚ → Finset R) (n : ℕ) :
    List (Run R) :=
  (List.range n).flatMap (versionRuns ld fl)

omit [Fintype R] [DecidableEq R] in
theorem sum_filter_flatMap {α : Type} (l : List α) (g : α → List (Run R)) (p : Run R → Bool)
    (f : Run R → ℚ) :
    (((l.flatMap g).filter p).map f).sum = (l.map fun a => (((g a).filter p).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.filter_append, ih]

omit [Fintype R] [DecidableEq R] in
theorem sum_flatMap {α : Type} (l : List α) (g : α → List (Run R)) (f : Run R → ℚ) :
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

omit [Fintype R] [DecidableEq R] in
theorem sum_range_ite (n j' : ℕ) (v : ℚ) :
    ((List.range n).map fun a => if a = j' then v else 0).sum = if j' < n then v else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    by_cases h1 : j' < n
    · have : n ≠ j' := by omega
      simp [h1, this, show j' < n + 1 by omega]
    · by_cases h2 : n = j'
      · subst h2; simp
      · have : ¬ j' < n + 1 := by omega
        simp [h1, h2, this]

omit [Fintype R] [DecidableEq R] in
theorem sum_range_eq (n : ℕ) (g : ℕ → ℚ) :
    ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

omit [Fintype R] in
/-- Coverage of version `j'` inside the sweep before version `n > j'` is exactly the
coverage of its own fractional cover. -/
theorem coverage_upTo (ld : LeafData R Y) (fl : Fin ld.J → List R × ℚ → Finset R) (n : ℕ)
    (j' : Fin ld.J) (hj : j'.val < n) (S : R → Bool) (x : R) :
    (((runsUpTo ld fl n).filter fun L => decide (L.ver = j'.val) && decide (Serves L.ord S x)).map
      Run.w).sum = (ld.pr.cover j').cov S x := by
  unfold runsUpTo
  rw [sum_filter_flatMap]
  have h : ∀ a, (((versionRuns ld fl a).filter fun L =>
      decide (L.ver = j'.val) && decide (Serves L.ord S x)).map Run.w).sum
        = if a = j'.val then (ld.pr.cover j').cov S x else 0 := by
    intro a
    unfold versionRuns
    split_ifs with h1 h2 h2
    · subst h2
      generalize ld.pr.cover ⟨j'.val, h1⟩ = C
      induction C with
      | nil => simp
      | cons e C ih =>
        simp only [List.map_cons, List.filter_cons, decide_true, Bool.true_and, Cover.cov_cons]
        split_ifs with hs hs' hs'
        · simp only [List.map_cons, List.sum_cons, ih]
        · simp at hs; exact absurd hs hs'
        · simp at hs; exact absurd hs' hs
        · simpa using ih
    · have : ∀ L ∈ (ld.pr.cover ⟨a, h1⟩).map (fun e => (⟨e.1, e.2, fl ⟨a, h1⟩ e, a⟩ : Run R)),
          L.ver = a := by
        intro L hL; obtain ⟨e, _, rfl⟩ := List.mem_map.mp hL; rfl
      rw [List.filter_eq_nil_iff.mpr]
      · simp
      · intro L hL; simp [this L hL, h2]
    · omega
    · simp
  simp_rw [h]
  rw [sum_range_ite]
  simp only [hj, ↓reduceIte]

omit [Fintype R] in
theorem runsUpTo_nonneg (ld : LeafData R Y) (fl : Fin ld.J → List R × ℚ → Finset R) (n : ℕ) :
    ∀ L ∈ runsUpTo ld fl n, 0 ≤ L.w := by
  intro L hL
  simp only [runsUpTo, List.mem_flatMap, List.mem_range] at hL
  obtain ⟨a, _, hL⟩ := hL
  unfold versionRuns at hL
  split_ifs at hL with h
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hL
    exact ((ld.pr.feasible ⟨a, h⟩).1 e he)
  · simp at hL

omit [Fintype R] in
/-- **Exact fractional pricing of the sweep.** If each list of version `j` fails on
at most `cost_j · ρ` rows, the total weighted failure is at most
`ρ Σ_j θ_j cost_j`. The weights are the fractional ones, with no rounding. -/
theorem failure_pricing (ld : LeafData R Y) (fl : Fin ld.J → List R × ℚ → Finset R) {c ρ : ℚ}
    (hc : 1 ≤ c) (hρ : 0 ≤ ρ)
    (hfail : ∀ j e, e ∈ ld.pr.cover j → ((fl j e).card : ℚ) ≤ (ld.B.tree j).cost c * ρ) :
    ((runsUpTo ld fl ld.J).map fun L => L.w * (L.fail.card : ℚ)).sum ≤ ρ * ld.pr.weight c := by
  unfold runsUpTo
  rw [sum_flatMap, sum_range_eq]
  have hv : ∀ a ∈ Finset.range ld.J, (((versionRuns ld fl a).map fun L => L.w * (L.fail.card : ℚ)).sum)
      ≤ if h : a < ld.J then ρ * (ld.pr.theta ⟨a, h⟩ * (ld.B.tree ⟨a, h⟩).cost c) else 0 := by
    intro a _
    unfold versionRuns
    split_ifs with h
    · have hcost := LTree.one_le_cost hc (ld.B.tree ⟨a, h⟩)
      have hfe := hfail ⟨a, h⟩
      have hnn := (ld.pr.feasible ⟨a, h⟩).1
      have key : ∀ C : Cover R, (∀ e ∈ C, e ∈ ld.pr.cover ⟨a, h⟩) →
          ((C.map fun e => (⟨e.1, e.2, fl ⟨a, h⟩ e, a⟩ : Run R)).map
            fun L => L.w * (L.fail.card : ℚ)).sum ≤ C.total * ((ld.B.tree ⟨a, h⟩).cost c * ρ) := by
        intro C hC
        induction C with
        | nil => simp
        | cons e C ih =>
          simp only [List.map_cons, List.sum_cons, Cover.total_cons]
          have h1 := ih (fun f hf => hC f (List.mem_cons_of_mem _ hf))
          have h2 := hfe e (hC e List.mem_cons_self)
          have h3 := hnn e (hC e List.mem_cons_self)
          have := mul_le_mul_of_nonneg_left h2 h3
          nlinarith
      have := key _ (fun e he => he)
      have ht : (ld.pr.cover ⟨a, h⟩).total ≤ ld.pr.theta ⟨a, h⟩ := le_max_right _ _
      have hcρ : 0 ≤ (ld.B.tree ⟨a, h⟩).cost c * ρ := mul_nonneg (by linarith) hρ
      have := mul_le_mul_of_nonneg_right ht hcρ
      nlinarith
    · simp
  refine (Finset.sum_le_sum hv).trans (le_of_eq ?_)
  rw [Priced.weight, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range
    (fun a => if h : a < ld.J then ρ * (ld.pr.theta ⟨a, h⟩ * (ld.B.tree ⟨a, h⟩).cost c) else 0)]
  apply Finset.sum_congr rfl
  intro j _
  simp

/-- The 56N and 58N estimates at one outer leaf, as explicit hypotheses. -/
structure LeafEstimates (PS : PoolSystem R Y Pool) (c : ℚ) (ld : LeafData R Y) where
  /-- Realized failure sets of the sweep on a pool. -/
  fl : Pool → Fin ld.J → List R × ℚ → Finset R
  /-- Maximizing-fiber estimate: a list of version `j` fails on at most
  `w_j r^(k-|Q|)` rows, else its last failure fiber would have proposed. -/
  failBound : ∀ P j e, e ∈ ld.pr.cover j →
    ((fl P j e).card : ℚ) ≤ (ld.B.tree j).cost c * PS.scale P
  /-- Collision of a proposal at a row. -/
  collides : Pool → Run R → R → Prop
  /-- Full start and fixed-map estimate off its exception. If fewer than `|P|/c`
  rows are omitted, there is a first active rainbow proposal at some version. Its
  witness beats that version's weight, avoids rows omitted before it, lies in its
  callable domain, and every earlier proposal on it collides. -/
  witness : ∀ P, PS.Beats P (c * ld.pr.weight c) →
    c * ((sweep paperDrop (runsUpTo ld (fl P) ld.J)).out.card : ℚ) < (PS.rows P).card →
    ∃ (j : Fin ld.J) (P' : Pool), PS.pts P' ⊆ PS.pts P ∧
      (∀ x ∈ PS.rows P', x ∉ (sweep paperDrop (runsUpTo ld (fl P) j.val)).out) ∧
      (∀ p ∈ PS.pts P', ld.B.callable j p.1 p.2 = true) ∧
      PS.Beats P' ((ld.B.tree j).cost c) ∧
      ∀ L ∈ runsUpTo ld (fl P) j.val, ∀ x ∈ PS.rows P', x ∉ L.fail → collides P L x
  /-- Fixed-map estimate at a direct output. -/
  noOutput : ∀ (P' : Pool) (j : Fin ld.J) (cl : ℕ), PS.Beats P' 1 →
    (∀ p ∈ PS.pts P', ld.B.callable j p.1 p.2 = true ∧ (ld.B.tree j).eval p = Out.fail cl) → False
  /-- Fixed-map estimate at transfers: colliding labels cannot be issued on a whole
  pool beating weight one. -/
  noLabels : ∀ P P', PS.Beats P' 1 → (∀ p ∈ PS.pts P', ∃ L, collides P L p.1) → False

theorem sweep_out_card_lt (PS : PoolSystem R Y Pool) {c : ℚ} (hc : 1 ≤ c) (ld : LeafData R Y)
    (E : LeafEstimates PS c ld) (P : Pool) (h : PS.Beats P (c * ld.pr.weight c)) :
    c * ((sweep paperDrop (runsUpTo ld (E.fl P) ld.J)).out.card : ℚ) < (PS.rows P).card := by
  have hw := runsUpTo_nonneg ld (E.fl P) ld.J
  obtain ⟨h1, h2⟩ := omitted_le_debt paperDrop (fun d _ hd => by simpa [paperDrop] using hd)
    (runsUpTo ld (E.fl P) ld.J) hw
  have h3 := failure_pricing ld (E.fl P) hc (PS.scale_pos P).le (E.failBound P)
  have hs := PS.scale_pos P
  unfold PoolSystem.Beats at h
  have : ((sweep paperDrop (runsUpTo ld (E.fl P) ld.J)).out.card : ℚ)
      ≤ PS.scale P * ld.pr.weight c := by linarith
  nlinarith

/-- **The outer-leaf step.** No pool beats `c Σ_j θ_j cost_j` at a leaf satisfying the
estimates. The proof is the exact fractional debt sweep, the demand lemma in version
order, and the local descent. -/
theorem leaf_step (PS : PoolSystem R Y Pool) {c : ℚ} (hc : 1 ≤ c) (hps : PS.ProductStep c)
    (ld : LeafData R Y) (E : LeafEstimates PS c ld) (P : Pool)
    (h : PS.Beats P (c * ld.pr.weight c)) : False := by
  obtain ⟨j, P', hpts, havail, hcall, hbeat, hcoll⟩ :=
    E.witness P h (sweep_out_card_lt PS hc ld E P h)
  obtain ⟨P'', o, hr'', hp'', hB'', heval⟩ := local_descent PS hps (ld.B.tree j) P' hbeat
  cases o with
  | fail cl =>
    exact E.noOutput P'' j cl hB'' fun p hp => ⟨hcall p (hp'' hp), heval p hp⟩
  | call j' =>
    refine E.noLabels P P'' hB'' fun p hp => ?_
    have hc' := hcall p (hp'' hp)
    have he := heval p hp
    have hlt := (ld.B.transfer_ok j p.1 p.2 j' hc' he).1
    have hdem : ld.B.Demand j' p.1 p.2 := Or.inr ⟨j, hc', he⟩
    have hcov := (ld.pr.feasible j').2 p.1 p.2 hdem
    rw [← coverage_upTo ld (E.fl P) j.val j' hlt] at hcov
    have hx : p.1 ∉ (sweep paperDrop (runsUpTo ld (E.fl P) j.val)).out :=
      havail p.1 (hp'' hp).1
    obtain ⟨L, hL, _, hf⟩ := demand_lemma paperDrop (fun d hd => by simpa [paperDrop] using hd)
      (runsUpTo ld (E.fl P) j.val) (runsUpTo_nonneg ld (E.fl P) j.val) p.1 hx _ hcov
    exact ⟨L, hcoll L hL p.1 (hp'' hp).1 hf⟩

/-- **The conditional compilation lower bound (9).** Take any outer tree whose leaves
carry callable boundaries with fractional non-adaptive pricings. Assume the product
step and, at every leaf, the 56N and 58N estimates. Suppose the root pool has `m^k`
rows at scale `r^k`. Then `W = Σ_ℓ c^(d_ℓ+1) Σ_j θ_ℓj Σ_o c^(d_ℓjo) ≥ (m/r)^k`. -/
theorem functional9_lower_bound (PS : PoolSystem R Y Pool) {c : ℚ} (hc : 1 ≤ c)
    (hps : PS.ProductStep c) (t : OTree (R × Y) (LeafData R Y))
    (E : ∀ ld d, (d, ld) ∈ t.leaves → LeafEstimates PS c ld)
    (X : Pool) (m r : ℚ) (k : ℕ) (hr : 0 < r)
    (hX : ((PS.rows X).card : ℚ) = m ^ k) (hXs : PS.scale X = r ^ k) :
    (m / r) ^ k ≤ t.W c (fun ld => ld.pr.weight c) := by
  by_contra hlt
  have hlt := lt_of_not_ge hlt
  have hrk : 0 < r ^ k := pow_pos hr k
  have hroot : PS.Beats X (t.W c fun ld => ld.pr.weight c) := by
    unfold PoolSystem.Beats
    rw [hX, hXs]
    rw [div_pow] at hlt
    exact (lt_div_iff₀ hrk).mp hlt
  obtain ⟨P', ld, d, hl, _, hB⟩ := outer_descent PS hps _ t X hroot
  exact leaf_step PS hc hps ld (E ld d hl) P' hB

/-- The same bound written as the explicit sum (9). -/
theorem functional9_lower_bound_sum (PS : PoolSystem R Y Pool) {c : ℚ} (hc : 1 ≤ c)
    (hps : PS.ProductStep c) (t : OTree (R × Y) (LeafData R Y))
    (E : ∀ ld d, (d, ld) ∈ t.leaves → LeafEstimates PS c ld)
    (X : Pool) (m r : ℚ) (k : ℕ) (hr : 0 < r)
    (hX : ((PS.rows X).card : ℚ) = m ^ k) (hXs : PS.scale X = r ^ k) :
    (m / r) ^ k ≤ (t.leaves.map fun ℓ => c ^ (ℓ.1 + 1) * ℓ.2.pr.weight c).sum := by
  have := functional9_lower_bound PS hc hps t E X m r k hr hX hXs
  rwa [OTree.W_eq_sum] at this

end Conditional9

/-! ## Part F. Width-two `R(CP)`: the cut-law ledger, levels, volumes and tubes -/

section Ledger

/-- Gain `λ_i - ν` of a charge of type `i` (`λ = 4, 2, 1/2`). -/
def gain (ν : ℚ) : Fin 3 → ℚ
  | 0 => 4 - ν
  | 1 => 2 - ν
  | 2 => 1 / 2 - ν

/-- Price exponent, including `V`, of the sweep after a charge of type `i`
(`4T_2+4`, `4T_3+4` and `4K+4` orders). -/
def nextPrice (ν : ℚ) : Fin 3 → ℚ
  | 0 => 2 + ν
  | 1 => 1 / 2 + ν
  | 2 => 2 * ν

/-- **The three price ratios are at most `7/13`** for `0 ≤ ν ≤ 1/10`. -/
theorem ratio_le (ν : ℚ) (h1 : ν ≤ 1 / 10) (i : Fin 3) :
    nextPrice ν i ≤ 7 / 13 * gain ν i := by
  fin_cases i <;> simp [nextPrice, gain] <;> linarith

/-- The first ratio attains `7/13` at `ν = 1/10`. -/
theorem ratio_tight : nextPrice (1 / 10) 0 = 7 / 13 * gain (1 / 10) 0 := by
  simp [nextPrice, gain]; norm_num

/-- A general ledger: if every next price is at most `ρ` times its gain, the
preterminal prices are at most `ρ` times the preterminal gains. -/
theorem ledger_general {τ : Type} (g p : τ → ℚ) {ρ : ℚ} (hρ : ∀ i, p i ≤ ρ * g i)
    (pre : List τ) : (pre.map p).sum ≤ ρ * (pre.map g).sum := by
  induction pre with
  | nil => simp
  | cons i pre ih => simp only [List.map_cons, List.sum_cons]; linarith [hρ i]

/-- **The cut-law price ledger (2).** For `a ≥ 16` and `ν ≤ 1/10`, every
preterminal type string, whose gains stay below the stopping threshold `a + 1/8`,
has total price exponent `4 + ν + Σ prices < 4 + ν + (7/13)(a + 1/8) < a - 3`. -/
theorem price_ledger (a ν : ℚ) (ha : 16 ≤ a) (h1 : ν ≤ 1 / 10)
    (pre : List (Fin 3)) (hpre : (pre.map (gain ν)).sum < a + 1 / 8) :
    4 + ν + (pre.map (nextPrice ν)).sum < 4 + ν + 7 / 13 * (a + 1 / 8) ∧
      4 + ν + 7 / 13 * (a + 1 / 8) < a - 3 := by
  have := ledger_general (gain ν) (nextPrice ν) (ratio_le ν h1) pre
  constructor <;> nlinarith

/-- **The `a = 16` maximum is `127/10`.** With `ν = 1/10`, over all preterminal
counts `(i, j, l)` of the three types, the price exponent including the initial
sweep is at most `127/10`, attained at `(4, 0, 1)`. -/
theorem ledger_a16_max :
    (∀ i j l : ℕ, (39 / 10 : ℚ) * i + 19 / 10 * j + 4 / 10 * l < 16 + 1 / 8 →
      (41 / 10 : ℚ) + 21 / 10 * i + 6 / 10 * j + 2 / 10 * l ≤ 127 / 10) ∧
    ((39 / 10 : ℚ) * 4 + 19 / 10 * 0 + 4 / 10 * 1 < 16 + 1 / 8 ∧
      (41 / 10 : ℚ) + 21 / 10 * 4 + 6 / 10 * 0 + 2 / 10 * 1 = 127 / 10) := by
  refine ⟨fun i j l h => ?_, by norm_num, by norm_num⟩
  have h' : 312 * i + 152 * j + 32 * l < 1290 := by
    have : ((312 * i + 152 * j + 32 * l : ℕ) : ℚ) < 1290 := by push_cast; linarith
    exact_mod_cast this
  have h'' : 21 * i + 6 * j + 2 * l ≤ 86 := by omega
  have : ((21 * i + 6 * j + 2 * l : ℕ) : ℚ) ≤ 86 := by exact_mod_cast h''
  push_cast at this
  linarith

end Ledger

section Integrality

/-- **Referee finding F2.** Take `q = 2^e` with `e ≥ 1`, `k = q + 1` and `G = q^k`.
Then `T_3 = G^(1/2)` is an integer exactly when `e` is even, that is when `q` is a
power of four. The other two, `T_1 = G^4` and `T_2 = G^2`, are always integers. -/
theorem T3_integral_iff (e : ℕ) (he : 1 ≤ e) :
    (∃ n : ℕ, n ^ 2 = (2 ^ e) ^ (2 ^ e + 1)) ↔ Even e := by
  have hodd : ¬ Even (2 ^ e + 1) := by
    rw [Nat.even_add_one, not_not, Nat.even_pow]
    exact ⟨even_two, by omega⟩
  rw [← pow_mul]
  constructor
  · rintro ⟨n, hn⟩
    have hn0 : n ≠ 0 := by
      rintro rfl
      simp at hn
      exact (pow_pos (by norm_num : (0 : ℕ) < 2) _).ne' hn.symm
    have hf := congrArg (fun m => m.factorization 2) hn
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.Prime.factorization_self Nat.prime_two, mul_one] at hf
    have hev : Even (e * (2 ^ e + 1)) := ⟨n.factorization 2, by omega⟩
    rcases Nat.even_mul.mp hev with h | h
    · exact h
    · exact absurd h hodd
  · rintro ⟨f, rfl⟩
    exact ⟨2 ^ (f * (2 ^ (f + f) + 1)), by rw [← pow_mul]; congr 1; ring⟩

end Integrality

section Levels

/-- Total scale of the levels after a given one, with `α_{i+1} = α_i / (2 T_i)`. -/
def levelTail (α : ℚ) : List ℚ → ℚ
  | [] => 0
  | T :: Ts => α / (2 * T) + levelTail (α / (2 * T)) Ts

/-- Perturbation with coefficients `ζ`, `|ζ| ≤ 1`, at the same scales. -/
def tailSum (α : ℚ) : List (ℚ × ℚ) → ℚ
  | [] => 0
  | (T, ζ) :: rest => α / (2 * T) * ζ + tailSum (α / (2 * T)) rest

theorem levelTail_le (α : ℚ) (hα : 0 ≤ α) :
    ∀ (T : ℚ) (Ts : List ℚ), 1 ≤ T → (∀ T' ∈ Ts, 1 ≤ T') → levelTail α (T :: Ts) ≤ α / T := by
  intro T Ts
  induction Ts generalizing α T with
  | nil =>
    intro hT _
    simp only [levelTail, add_zero]
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  | cons T' Ts ih =>
    intro hT hTs
    have h1 := ih (α / (2 * T)) (div_nonneg hα (by linarith)) T' (hTs T' List.mem_cons_self)
      (fun T'' h => hTs T'' (List.mem_cons_of_mem _ h))
    simp only [levelTail] at h1 ⊢
    have h2 : α / (2 * T) / T' ≤ α / (2 * T) :=
      div_le_self (div_nonneg hα (by linarith)) (hTs T' List.mem_cons_self)
    have h3 : α / (2 * T) + α / (2 * T) = α / T := by field_simp; ring
    linarith

theorem abs_tailSum_le (α : ℚ) (hα : 0 ≤ α) :
    ∀ l : List (ℚ × ℚ), (∀ e ∈ l, 1 ≤ e.1 ∧ |e.2| ≤ 1) →
      |tailSum α l| ≤ levelTail α (l.map Prod.fst) := by
  intro l
  induction l generalizing α with
  | nil => intro _; simp [tailSum, levelTail]
  | cons e l ih =>
    intro h
    obtain ⟨T, ζ⟩ := e
    have hT := (h (T, ζ) List.mem_cons_self).1
    have hζ := (h (T, ζ) List.mem_cons_self).2
    have hα' : 0 ≤ α / (2 * T) := div_nonneg hα (by linarith)
    have ih' := ih (α / (2 * T)) hα' (fun e he => h e (List.mem_cons_of_mem _ he))
    simp only [tailSum, levelTail, List.map_cons]
    calc |α / (2 * T) * ζ + tailSum (α / (2 * T)) l|
        ≤ |α / (2 * T) * ζ| + |tailSum (α / (2 * T)) l| := abs_add_le _ _
      _ ≤ α / (2 * T) + levelTail (α / (2 * T)) (l.map Prod.fst) := by
          rw [abs_mul, abs_of_nonneg hα']
          have : α / (2 * T) * |ζ| ≤ α / (2 * T) := mul_le_of_le_one_right hα' hζ
          linarith

/-- **Tail bound of Loop 4.** At every level `i`, the remaining terms after `z_iv`,
for any number of later levels and any bounded coefficients chosen adversarially,
are at most `α_i / T_i` in absolute value. -/
theorem level_tail_bound (α : ℚ) (hα : 0 ≤ α) (T ζ : ℚ) (hT : 1 ≤ T) (hζ : |ζ| ≤ 1)
    (l : List (ℚ × ℚ)) (hl : ∀ e ∈ l, 1 ≤ e.1 ∧ |e.2| ≤ 1) :
    |tailSum α ((T, ζ) :: l)| ≤ α / T := by
  have h := abs_tailSum_le α hα ((T, ζ) :: l) (by
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨hT, hζ⟩
    · exact hl e he)
  simp only [List.map_cons] at h
  exact h.trans (levelTail_le α hα T _ hT (fun T' hT' => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hT'
    exact (hl e he).1))

/-- **The strip (7).** Let `|τ| ≤ 1/T` and `j = ⌊T z⌋`. Every row with
`h ≤ (j-1)/T` satisfies the designated sign `h ≤ z + τ`. A row that satisfies the
designated sign but lies beyond that block obeys `-1/T ≤ z - h < 2/T`. -/
theorem strip_seven (T z τ : ℚ) (hT : 0 < T) (hτ : |τ| ≤ 1 / T) :
    (∀ h : ℚ, h ≤ ((⌊T * z⌋ : ℚ) - 1) / T → h ≤ z + τ) ∧
    (∀ h : ℚ, h ≤ z + τ → ((⌊T * z⌋ : ℚ) - 1) / T < h → -1 / T ≤ z - h ∧ z - h < 2 / T) := by
  have hfl := Int.floor_le (T * z)
  have hlt := Int.lt_floor_add_one (T * z)
  obtain ⟨hτ1, hτ2⟩ := abs_le.mp hτ
  have e1 : ((⌊T * z⌋ : ℚ) - 1) / T ≤ z - 1 / T := by
    rw [div_le_iff₀ hT, sub_mul, div_mul_cancel₀ _ hT.ne']; nlinarith
  have e2 : z - 2 / T < ((⌊T * z⌋ : ℚ) - 1) / T := by
    rw [lt_div_iff₀ hT, sub_mul, div_mul_cancel₀ _ hT.ne']; nlinarith
  refine ⟨fun h hh => by linarith, fun h hh hb => ⟨?_, ?_⟩⟩
  · have : -1 / T = -(1 / T) := by ring
    linarith
  · linarith

/-- **The level orders cover the block.** Put the rows with `h ≤ (⌊T z⌋ - 1)/T` first.
Then every such row is served inside the designated-sign slice. Any row that is
not served lies in the strip (7). -/
theorem level_order_serves {R : Type} (L : List R) (hL : ∀ x, x ∈ L) (hv : R → ℚ)
    (T z τ : ℚ) (hT : 0 < T) (hτ : |τ| ≤ 1 / T) (x : R)
    (hx : hv x ≤ ((⌊T * z⌋ : ℚ) - 1) / T) :
    Serves (L.filter (fun r => decide (hv r ≤ ((⌊T * z⌋ : ℚ) - 1) / T)) ++
        L.filter (fun r => !decide (hv r ≤ ((⌊T * z⌋ : ℚ) - 1) / T)))
      (fun r => decide (hv r ≤ z + τ)) x := by
  apply serves_of_first
  · intro a ha
    have := of_decide_eq_true (List.mem_filter.mp ha).2
    exact decide_eq_true ((strip_seven T z τ hT hτ).1 _ this)
  · exact List.mem_filter.mpr ⟨hL x, decide_eq_true hx⟩

end Levels

section Volume

/-- Sequences of integer dot products built in charge order. Each new value lies in
a set that depends only on the previous values. -/
def admissible (I : List ℤ → Finset ℤ) : ℕ → Finset (List ℤ)
  | 0 => {[]}
  | n + 1 => (admissible I n).biUnion fun p => (I p).image fun v => p ++ [v]

theorem admissible_length (I : List ℤ → Finset ℤ) :
    ∀ n, ∀ p ∈ admissible I n, p.length = n := by
  intro n
  induction n with
  | zero => intro p hp; simp [admissible] at hp; simp [hp]
  | succ n ih =>
    intro p hp
    simp only [admissible, Finset.mem_biUnion, Finset.mem_image] at hp
    obtain ⟨q, hq, v, _, rfl⟩ := hp
    simp [ih q hq]

/-- **Sequential count.** If each step allows at most `N j` values, there are at
most `∏_j N j` admissible sequences of length `n`. -/
theorem admissible_card (I : List ℤ → Finset ℤ) (N : ℕ → ℕ)
    (hN : ∀ p : List ℤ, (I p).card ≤ N p.length) :
    ∀ n, (admissible I n).card ≤ ∏ j ∈ Finset.range n, N j := by
  intro n
  induction n with
  | zero => simp [admissible]
  | succ n ih =>
    simp only [admissible, Finset.prod_range_succ]
    calc ((admissible I n).biUnion fun p => (I p).image fun v => p ++ [v]).card
        ≤ ∑ p ∈ admissible I n, ((I p).image fun v => p ++ [v]).card := Finset.card_biUnion_le
      _ ≤ ∑ p ∈ admissible I n, N n := by
          apply Finset.sum_le_sum
          intro p hp
          rw [← admissible_length I n p hp]
          exact Finset.card_image_le.trans (hN p)
      _ = (admissible I n).card * N n := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (∏ j ∈ Finset.range n, N j) * N n := Nat.mul_le_mul_right _ ih

theorem mem_admissible (I : List ℤ → Finset ℤ) (d : List ℤ)
    (h : ∀ j (hj : j < d.length), d[j] ∈ I (d.take j)) : d ∈ admissible I d.length := by
  induction d using List.reverseRecOn with
  | nil => simp [admissible]
  | append_singleton p v ih =>
    have hp : p ∈ admissible I p.length := ih (fun j hj => by
      have := h j (by simp; omega)
      rw [List.getElem_append_left hj, List.take_append_of_le_length hj.le] at this
      exact this)
    have hv : v ∈ I p := by
      have := h p.length (by simp)
      simpa using this
    simp only [List.length_append, List.length_singleton, admissible, Finset.mem_biUnion,
      Finset.mem_image]
    exact ⟨p, hp, v, hv, rfl⟩

/-- A nonsingular integer minor gives an injective map from words to dot products. -/
theorem mulVec_injective_of_det {l : ℕ} (M : Matrix (Fin l) (Fin l) ℤ) (hM : M.det ≠ 0) :
    Function.Injective M.mulVec := by
  intro v w h
  by_contra hne
  have : v - w ≠ 0 := sub_ne_zero.mpr hne
  exact hM (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v - w, this, by rw [Matrix.mulVec_sub, h, sub_self]⟩)

/-- **The volume bound (8).** For a nonsingular `l × l` minor, the number of word
tuples in any finite set whose successive dot products obey intervals of at most
`N j` integers is at most `∏_j N j`. Each interval may depend on the earlier dots. -/
theorem volume_bound {l : ℕ} (M : Matrix (Fin l) (Fin l) ℤ) (hM : M.det ≠ 0)
    (Ω : Finset (Fin l → ℤ)) (I : List ℤ → Finset ℤ) (N : ℕ → ℕ)
    (hN : ∀ p : List ℤ, (I p).card ≤ N p.length) :
    (Ω.filter fun W => ∀ j (hj : j < l),
        (List.ofFn (M.mulVec W))[j]'(by simpa using hj) ∈ I ((List.ofFn (M.mulVec W)).take j)).card
      ≤ ∏ j ∈ Finset.range l, N j := by
  set E := Ω.filter fun W => ∀ j (hj : j < l),
      (List.ofFn (M.mulVec W))[j]'(by simpa using hj) ∈ I ((List.ofFn (M.mulVec W)).take j)
  have hinj : Set.InjOn (fun W => List.ofFn (M.mulVec W)) E :=
    fun a _ b _ h => mulVec_injective_of_det M hM (List.ofFn_injective h)
  rw [← Finset.card_image_of_injOn hinj]
  refine (Finset.card_le_card ?_).trans (admissible_card I N hN l)
  intro d hd
  obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp hd
  have hW' := (Finset.mem_filter.mp hW).2
  have := mem_admissible I (List.ofFn (M.mulVec W)) (fun j hj => hW' j (by simpa using hj))
  simpa using this

/-- **Probability form of (8).** With `L^l` equally likely word tuples and at most
`3 P_0 L / T_j + 1` values per step, the probability is at most
`∏_j (3 P_0 / T_j + 1/L)`. -/
theorem volume_probability (l : ℕ) (L P0 : ℚ) (hL : 0 < L) (T : ℕ → ℚ) (N : ℕ → ℕ)
    (hN : ∀ j, (N j : ℚ) ≤ 3 * P0 * L / T j + 1) (count : ℕ)
    (hc : count ≤ ∏ j ∈ Finset.range l, N j) :
    (count : ℚ) / L ^ l ≤ ∏ j ∈ Finset.range l, (3 * P0 / T j + 1 / L) := by
  have hpow : L ^ l = ∏ _j ∈ Finset.range l, L := by rw [Finset.prod_const, Finset.card_range]
  rw [div_le_iff₀ (pow_pos hL l), hpow, ← Finset.prod_mul_distrib]
  calc (count : ℚ) ≤ ∏ j ∈ Finset.range l, (N j : ℚ) := by exact_mod_cast hc
    _ ≤ ∏ j ∈ Finset.range l, ((3 * P0 / T j + 1 / L) * L) := by
        refine Finset.prod_le_prod₀ (fun j _ => by positivity) (fun j _ => ?_)
        have := hN j
        have e : (3 * P0 / T j + 1 / L) * L = 3 * P0 * L / T j + 1 := by field_simp
        rw [e]; exact this

/-- **Collinearity failure control.** If two levels read the same dot product, the
joint event of two identical intervals has the probability of one. For one word
uniform on `[0, 16)` and the interval `{0, 1, 2}`, the joint probability is `3/16`.
The product bound would predict `(3/16)² = 9/256`. -/
theorem collinear_breaks_product :
    (((Finset.range 16).filter fun w => w ∈ ({0, 1, 2} : Finset ℕ) ∧
        w ∈ ({0, 1, 2} : Finset ℕ)).card : ℚ) / 16 = 3 / 16 ∧
      (3 / 16 : ℚ) ^ 2 < 3 / 16 := by
  constructor
  · rw [show ((Finset.range 16).filter fun w => w ∈ ({0, 1, 2} : Finset ℕ) ∧
        w ∈ ({0, 1, 2} : Finset ℕ)) = {0, 1, 2} by decide]
    norm_num
  · norm_num

/-- In general, a repeated level with marginal probability `p ∈ (0, 1)` violates the
product bound `p²`. -/
theorem collinear_general (p : ℚ) (h0 : 0 < p) (h1 : p < 1) : p ^ 2 < p := by nlinarith

end Volume

section Tubes

/-- **Inclusion-exclusion identity behind (5).** For `l ≤ u`,
`Σ_m (-1)^m C(u, l+m) C(l+m, l) = [u = l]`. -/
theorem choose_alternating (u l : ℕ) (h : l ≤ u) :
    ∑ m ∈ Finset.range (u - l + 1), (-1 : ℤ) ^ m * ((u.choose (l + m) * (l + m).choose l : ℕ) : ℤ)
      = if u = l then 1 else 0 := by
  have hterm : ∀ m ∈ Finset.range (u - l + 1),
      (-1 : ℤ) ^ m * ((u.choose (l + m) * (l + m).choose l : ℕ) : ℤ)
        = (u.choose l : ℤ) * ((-1) ^ m * ((u - l).choose m : ℤ)) := by
    intro m _
    rw [Nat.choose_mul (by omega), show l + m - l = m by omega]
    push_cast; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Int.alternating_sum_range_choose]
  by_cases hul : u = l
  · subst hul; simp
  · have : u - l ≠ 0 := by omega
    simp [this, hul]

/-- **The exact agreement count (5).** For a finite law on patterns, with `a π`
the number of agreeing positions and `S_i = Σ_π mass π · C(a π, i)`, the mass
agreeing at exactly `l` positions is `Σ_{i ≥ l} (-1)^(i-l) C(i,l) S_i`. This
holds whenever the sum runs past every agreement count. -/
theorem exact_agreement {Pt : Type} (pats : Finset Pt) (mass : Pt → ℤ) (agree : Pt → ℕ)
    (l n : ℕ) (hn : ∀ π ∈ pats, agree π ≤ l + n) :
    ∑ m ∈ Finset.range (n + 1), (-1 : ℤ) ^ m * ((l + m).choose l : ℤ) *
        ∑ π ∈ pats, mass π * ((agree π).choose (l + m) : ℤ)
      = ∑ π ∈ pats.filter (fun π => agree π = l), mass π := by
  have key : ∀ π ∈ pats, ∑ m ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ m * ((l + m).choose l : ℤ) * ((agree π).choose (l + m) : ℤ)
        = if agree π = l then 1 else 0 := by
    intro π hπ
    by_cases hl : l ≤ agree π
    · have hsub : Finset.range (agree π - l + 1) ⊆ Finset.range (n + 1) := by
        intro m hm; simp at hm ⊢; have := hn π hπ; omega
      rw [← Finset.sum_subset hsub (fun m hm hm' => by
        simp at hm hm'
        rw [Nat.choose_eq_zero_of_lt (n := agree π) (k := l + m) (by omega)]; simp)]
      rw [← choose_alternating (agree π) l hl]
      apply Finset.sum_congr rfl
      intro m _
      push_cast; ring
    · have : agree π ≠ l := by omega
      simp only [this, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro m _
      rw [Nat.choose_eq_zero_of_lt (n := agree π) (k := l + m) (by omega)]; simp
  calc ∑ m ∈ Finset.range (n + 1), (-1 : ℤ) ^ m * ((l + m).choose l : ℤ) *
        ∑ π ∈ pats, mass π * ((agree π).choose (l + m) : ℤ)
      = ∑ π ∈ pats, mass π * ∑ m ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ m * ((l + m).choose l : ℤ) * ((agree π).choose (l + m) : ℤ) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro π _; apply Finset.sum_congr rfl; intro m _; ring
    _ = ∑ π ∈ pats, mass π * (if agree π = l then 1 else 0) :=
        Finset.sum_congr rfl fun π hπ => by rw [key π hπ]
    _ = ∑ π ∈ pats.filter (fun π => agree π = l), mass π := by
        rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro π _; split_ifs <;> simp

/-- **Mass accounting of the tube removal (4).** With
`τ = (16 t f N_tube N_*)⁻¹`, the discarded mass at a node is
`1/(16tf) + N_tube N_* τ = 1/(8tf)`. Over `f` levels it is `1/(8t)`, and over `t`
stages `1/8`. -/
theorem tube_mass (t f Nt Ns : ℚ) (ht : 0 < t) (hf : 0 < f) (hNt : 0 < Nt) (hNs : 0 < Ns) :
    1 / (16 * t * f) + Nt * Ns * (1 / (16 * t * f * Nt * Ns)) = 1 / (8 * t * f) ∧
      f * (1 / (8 * t * f)) = 1 / (8 * t) ∧ t * (1 / (8 * t)) = 1 / 8 := by
  refine ⟨?_, ?_, ?_⟩
  · field_simp; ring
  · field_simp
  · field_simp

/-- **Rounding at most doubles the distance.** Rounding a real point coordinatewise
at `1/2` gives squared distance to any binary pattern at most four times the
original squared distance. -/
theorem rounding_doubles {D : ℕ} (p : Fin D → ℚ) (σ : Fin D → Bool) :
    ∑ i, ((if (1 / 2 : ℚ) ≤ p i then 1 else 0) - (if σ i then 1 else 0) : ℚ) ^ 2
      ≤ 4 * ∑ i, (p i - (if σ i then 1 else 0)) ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  split_ifs with h1 h2 h2
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith

/-- **One-hot distance.** The squared Euclidean distance between one-hot encodings
is twice the number of unequal symbols. -/
theorem oneHot_distance {V n : ℕ} (s s' : Fin V → Fin n) :
    ∑ v, ∑ a, ((if s v = a then 1 else 0) - (if s' v = a then 1 else 0) : ℚ) ^ 2
      = 2 * ((Finset.univ.filter fun v => s v ≠ s' v).card : ℚ) := by
  have h : ∀ v, ∑ a, ((if s v = a then 1 else 0) - (if s' v = a then 1 else 0) : ℚ) ^ 2
      = if s v ≠ s' v then 2 else 0 := by
    intro v
    have e : ∀ a, ((if s v = a then 1 else 0) - (if s' v = a then 1 else 0) : ℚ) ^ 2
        = (if s v = a then 1 else 0) + (if s' v = a then 1 else 0)
          - 2 * (if s v = a then (if s' v = a then 1 else 0) else 0) := by
      intro a; split_ifs <;> norm_num
    simp_rw [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    by_cases hs : s v = s' v
    · simp [hs]; norm_num
    · have hs' : ¬ s' v = s v := fun h => hs h.symm
      simp [hs, hs']
      norm_num
  simp_rw [h]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **Face count.** `Σ_{i ≤ d} 2^i C(D, i) ≤ (2D + 2)^(d+1) = N_*`. -/
theorem face_count (D d : ℕ) :
    ∑ i ∈ Finset.range (d + 1), 2 ^ i * D.choose i ≤ (2 * D + 2) ^ (d + 1) := by
  have hx : 2 ≤ 2 * D + 2 := by omega
  have geo : ∀ n, ∑ i ∈ Finset.range n, (2 * D + 2) ^ i + 1 ≤ (2 * D + 2) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ]
      nlinarith [Nat.one_le_pow n (2 * D + 2) (by omega)]
  calc ∑ i ∈ Finset.range (d + 1), 2 ^ i * D.choose i
      ≤ ∑ i ∈ Finset.range (d + 1), (2 * D + 2) ^ i := by
        apply Finset.sum_le_sum
        intro i _
        calc 2 ^ i * D.choose i ≤ 2 ^ i * D ^ i := Nat.mul_le_mul_left _ (Nat.choose_le_pow D i)
          _ = (2 * D) ^ i := by rw [mul_pow]
          _ ≤ (2 * D + 2) ^ i := Nat.pow_le_pow_left (by omega) i
    _ ≤ (2 * D + 2) ^ (d + 1) := by have := geo (d + 1); omega

/-- **Adversarial control of Loop 3.** Two copies of one uniform symbol from four
choices hit a fixed common value with probability `1/4`, not `1/16`, even with `n`
further independent fair bits. Diffuseness of the whole bank does not give (3). -/
theorem diffuse_copies (n : ℕ) (v : Fin 4) :
    (((Finset.univ : Finset (Fin 4 × (Fin n → Bool))).filter
        fun w => w.1 = v ∧ w.1 = v).card : ℚ) /
      (Finset.univ : Finset (Fin 4 × (Fin n → Bool))).card = 1 / 4 ∧
      (1 / 4 : ℚ) ≠ (1 / 4) ^ 2 := by
  refine ⟨?_, by norm_num⟩
  have hf : ((Finset.univ : Finset (Fin 4 × (Fin n → Bool))).filter
      fun w => w.1 = v ∧ w.1 = v) = ({v} : Finset (Fin 4)) ×ˢ Finset.univ := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_self, Finset.mem_product,
      Finset.mem_singleton, and_true]
  rw [hf, Finset.card_product, Finset.card_univ, Finset.card_univ, Fintype.card_prod]
  simp only [Finset.card_singleton, Fintype.card_fin, one_mul]
  have : (0 : ℚ) < (Fintype.card (Fin n → Bool) : ℚ) := by
    exact_mod_cast Fintype.card_pos
  field_simp
  push_cast
  ring

end Tubes

/-! ## Part G. Diagnostics for Round 68 -/

section Diagnostics

/-- **Size from `θ`.** Combine the lower bound (9) with the one-cell compilation
`W ≤ 2 c² θ S`. Then `S ≥ (m/r)^k / (2 c² θ)`. The route gives an unrestricted
stored-SP size bound exactly to the extent that `θ` is small. -/
theorem size_from_theta (m r c θ W S : ℚ) (k : ℕ) (hc : 0 < c) (hθ : 0 < θ)
    (hlow : (m / r) ^ k ≤ W) (hup : W ≤ 2 * c ^ 2 * θ * S) :
    (m / r) ^ k / (2 * c ^ 2 * θ) ≤ S := by
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- **`θ` is sandwiched.** For any truth relation, any induced matching of demanded
true points bounds every feasible cover from below. Any rectangle cover of the
truth gives a feasible cover of exactly its size. -/
theorem theta_sandwich {R Y : Type} [DecidableEq R] [Fintype R] (T : R → Y → Bool)
    (rs : List ((R → Bool) × (Y → Bool)))
    (hsub : ∀ r ∈ rs, ∀ x y, r.1 x = true → r.2 y = true → T x y = true)
    (hcov : ∀ x y, T x y = true → ∃ r ∈ rs, r.1 x = true ∧ r.2 y = true)
    (D : Finset (R × Y)) (hD : ∀ d ∈ D, T d.1 d.2 = true)
    (hM : ∀ d ∈ D, ∀ d' ∈ D, d ≠ d' → T d'.1 d.2 = false) :
    (∀ C : Cover R, Feasible C (fun y x => T x y) (fun x y => T x y = true) →
        (D.card : ℚ) ≤ C.total) ∧
      Feasible (rectCover Finset.univ.toList rs) (fun y x => T x y) (fun x y => T x y = true) ∧
      (rectCover Finset.univ.toList rs).total = rs.length :=
  ⟨fun _ hC => hC.matching_le D hD hM,
   rectCover_feasible _ (fun x => Finset.mem_toList.mpr (Finset.mem_univ x)) T rs hsub hcov _
     (fun _ _ h => h),
   rectCover_total _ _⟩

/-- **No fourth level at `a = 16`.** With `ν = 1/10` and ratio `7/13`, no chain
`4 > λ₂ > λ₃ > λ₄` satisfies all four ledger ratios, whatever `λ₂, λ₃, λ₄` are. -/
theorem no_fourth_level_at_tenth :
    ¬ ∃ l2 l3 l4 : ℚ, l2 + 1 / 10 ≤ 7 / 13 * (4 - 1 / 10) ∧
      l3 + 1 / 10 ≤ 7 / 13 * (l2 - 1 / 10) ∧ l4 + 1 / 10 ≤ 7 / 13 * (l3 - 1 / 10) ∧
      2 * (1 / 10) ≤ 7 / 13 * (l4 - 1 / 10) := by
  rintro ⟨l2, l3, l4, h1, h2, h3, h4⟩
  linarith

/-- **Exact threshold for appending a fourth level to `(4, 2, 1/2)`.** Some `λ₄`
passes both new ratio tests if and only if `ν ≤ 49/1138`. -/
theorem fourth_level_iff (ν : ℚ) :
    (∃ l4 : ℚ, l4 + ν ≤ 7 / 13 * (1 / 2 - ν) ∧ 2 * ν ≤ 7 / 13 * (l4 - ν)) ↔ ν ≤ 49 / 1138 := by
  constructor
  · rintro ⟨l4, h1, h2⟩; linarith
  · intro h
    exact ⟨33 * ν / 7, by linarith, by linarith⟩

/-- With `ν = 1/s` and `s = ⌊(a+3)/2⌋ + 1`, the fourth-level threshold holds
exactly for `a ≥ 43`. -/
theorem fourth_level_threshold_a (a : ℕ) :
    (1 : ℚ) / (((a + 3) / 2 + 1 : ℕ) : ℚ) ≤ 49 / 1138 ↔ 43 ≤ a := by
  have hs : (0 : ℚ) < (((a + 3) / 2 + 1 : ℕ) : ℚ) := by positivity
  rw [div_le_div_iff₀ hs (by norm_num), one_mul]
  have key : ((1138 : ℚ) ≤ 49 * (((a + 3) / 2 + 1 : ℕ) : ℚ)) ↔
      1138 ≤ 49 * ((a + 3) / 2 + 1) := by
    constructor
    · intro h; exact_mod_cast h
    · intro h; exact_mod_cast h
  rw [key]
  omega

/-- The four-level table `λ = (4, 2, 1/2, 1/5)`. -/
def gain4 (ν : ℚ) : Fin 4 → ℚ
  | 0 => 4 - ν
  | 1 => 2 - ν
  | 2 => 1 / 2 - ν
  | 3 => 1 / 5 - ν

def nextPrice4 (ν : ℚ) : Fin 4 → ℚ
  | 0 => 2 + ν
  | 1 => 1 / 2 + ν
  | 2 => 1 / 5 + ν
  | 3 => 2 * ν

/-- **A ledger-valid fourth transverse level.** For `ν ≤ 1/24`, which holds
for every `a ≥ 43`, all four ratios of `(4, 2, 1/2, 1/5)` are at most `7/13`, and
the price ledger (2) holds with the same margin. -/
theorem four_level_ledger (a ν : ℚ) (ha : 16 ≤ a) (h1 : ν ≤ 1 / 24)
    (pre : List (Fin 4)) (hpre : (pre.map (gain4 ν)).sum < a + 1 / 8) :
    (∀ i, nextPrice4 ν i ≤ 7 / 13 * gain4 ν i) ∧
      4 + ν + (pre.map (nextPrice4 ν)).sum < a - 3 := by
  have hr : ∀ i, nextPrice4 ν i ≤ 7 / 13 * gain4 ν i := by
    intro i; fin_cases i <;> simp [nextPrice4, gain4] <;> linarith
  refine ⟨hr, ?_⟩
  have := ledger_general (gain4 ν) (nextPrice4 ν) hr pre
  nlinarith

/-- With `L ≥ T`, each step factor of (8) is at most `(3 P_0 + 1) / T`. Hence the
probability is at most `(3P_0+1)^l G^(-Σ λ)`, for any number of levels. -/
theorem step_factor (P0 T L : ℚ) (hT : 0 < T) (hTL : T ≤ L) :
    3 * P0 / T + 1 / L ≤ (3 * P0 + 1) / T := by
  have : 1 / L ≤ 1 / T := one_div_le_one_div_of_le hT hTL
  rw [add_div]; linarith

end Diagnostics

end RhoFloor.Round67L.Lane66N
