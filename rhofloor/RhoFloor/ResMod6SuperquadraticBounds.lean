module

public import Mathlib

/-!
# `Res(MOD₆)` superquadratic line bounds: the name-neighbourhood compression at `κ = 2`

This file treats the graph-theoretic step of the wide-line argument for `Res(MOD₆)` line lower
bounds. In that argument a refutation with `S` lines yields a frozen labelled graph on
`≤ b² f` vertices (`b = Θ(n)`, `f = max 1 (S / b²)`): every vertex `v` carries a set `A v` of more
than `b / 8` live names, an edge loses at most `d = 256` of them, every name occurs on at most
`32 b f` vertices, and the black pebbling price of the graph exceeds `b / 4`. A pebbling of price
`2a + O(1 + b f (1 + log ℓ) / ℓ + x + √m + m / ℓ)` contradicts this, where `ℓ = log₂ b`, `x`
counts exceptional vertices and `m` counts edges of the graph compressed onto terminals. The
earlier accounting gives `m = O(b f³ g²)` with `g = log (2 ℓ)`, hence
`S = Ω(n² (log n / (log log n)²)^{1/3})`. Later refinements stayed at exponent three in `f`
for unrestricted graphs.

## What is proved here

* **Part I (labels and reachability).** Name loss `loss A x z = |A x \ A z|`, terminal-free
  reachability, persistence of sampled names along terminal-free paths (`sticky`), and the fact
  that a walk of length `n` loses at most `n d` names (`loss_le_of_walk`), so every forward ball
  of radius `ρ` lies in the name-neighbourhood of loss `ρ d`.
* **Part II (name-neighbourhood cap).** If no live name occurs on more than `c` current
  terminals, then a vertex with more than `2 θ` live names has at most `2 c` current terminals
  within name loss `θ` (`name_cap`). No path between the two vertices is needed. A purchase
  schedule reaching this state exists (`exists_purchases`) and any such schedule has at most
  `W₀ / (c + 1)` purchases (`purchase_rounds`).
* **Part III (annulus exceptions).** Among `K` consecutive loss annuli of width `d` one is cheap
  (`exists_cheap_annulus`). Deleting it for every terminal confines every first hit of a terminal
  to its name-neighbourhood (`confined`, `first_hit_near`, `exists_exceptions`).
* **Part IV (sampling).** For the Bernoulli-`p` sample of names: exact product formulas
  (`prob_miss`, `prob_hitMiss`) and the three expectation bounds (`expected_terminals`,
  `expected_poor`, `expected_far`). A terminal-free path to a vertex at name loss `> lo` needs
  `lo + 1` unsampled names, and only `≤ 2 · Vcap` vertices lie within the neighbourhood, so the
  expected number of far pairs is at most `N · D · 2 Vcap · p (1 - p)^(lo + 1)`.
* **Part V (compression).** `kappa_two_compression`: some sample `P` and exception set `C`
  satisfy all three counts, and in every later state obeying the cap the compressed graph on
  the surviving terminals has at most `2 c · |T|` edges. With `c = 32 |T| / b` and
  `|T| = O(b f g)` this is `m ≤ 64 |T|² / b = O(b (f g)²)` (`edge_count_kappa_two`).
* **Part VI (closing arithmetic).** `wide_graph_sqrt_log`: a price above `b / 4` together with
  the graph price estimate at `m = A b (f g)²` forces `S₀ > ε √ℓ / g · b²`. With `ℓ = Θ(log n)`
  and `g = Θ(log log n)` this reads `S = Ω(n² √(log n) / log log n)`.
  `sqrt_log_beats_cube_root` compares the two thresholds.

## Scope

Parts I–V are theorems about arbitrary finite labelled graphs. They do not mention proofs. The
two links to `Res(MOD₆)` are **not** formalized here and enter Part VI only as the hypotheses
`hprice` (the price of the wide graph exceeds `b / 4`, from the attainable-answer game) and
`hgraph` (`GraphPriceBoundKappaTwo`, the pebbling simulation that turns the counts of Part V
into a price estimate). The cap of Part II assumes that the current label of a vertex is its
frozen label intersected with one global set of live names. The result is polylogarithmic over
`n²`. It gives no superpolynomial bound.

Two further bridge steps between Parts I–V and Part VI are paper arguments and are **not**
formalized here:

* **(a) Charging exceptions.** Counting the non-terminal exceptions `C` as the `x ≤ b / A` term
  inside `hgraph` relies on preparing the exceptional vertices in topological order during the
  pebbling simulation. This ordering argument is not formalized in this file.
* **(b) Parameter instantiation.** The arithmetic that chooses the parameters (`|C| ≤ b / A`,
  `|T| = O(b f g)`, `c = ⌊32 |T| / b⌋`, and a total purchase budget below `b / 4`) is a paper
  argument. Lean checks the individual inequalities (`edge_count_kappa_two`,
  `graphPrice_of_counts`, `price_bound_lt_kappa_two`) but not this instantiation.
-/

@[expose] public section

namespace RhoFloor.ResMod6SuperquadraticBounds

open Finset

/-! ## Part I · Labels, name loss and terminal-free reachability -/

section Labels

variable {V α : Type*}

/-- The number of names of `x` that are absent at `z`. -/
def loss [DecidableEq α] (A : V → Finset α) (x z : V) : ℕ := (A x \ A z).card

theorem loss_self [DecidableEq α] (A : V → Finset α) (x : V) : loss A x x = 0 := by
  simp [loss]

theorem loss_triangle [DecidableEq α] (A : V → Finset α) (x u v : V) :
    loss A x v ≤ loss A x u + loss A u v := by
  unfold loss
  have hsub : A x \ A v ⊆ (A x \ A u) ∪ (A u \ A v) := by
    intro y hy
    rw [mem_sdiff] at hy
    rw [mem_union, mem_sdiff, mem_sdiff]
    by_cases hyu : y ∈ A u
    · exact Or.inr ⟨hyu, hy.2⟩
    · exact Or.inl ⟨hy.1, hyu⟩
  exact (card_le_card hsub).trans (card_union_le _ _)

/-- `FreeReach E X x v`: there is a directed path from `x` to `v` all of whose vertices after
`x` avoid `X`. -/
inductive FreeReach (E : V → V → Prop) (X : Set V) (x : V) : V → Prop
  | refl : FreeReach E X x x
  | step {u v : V} : FreeReach E X x u → E u v → v ∉ X → FreeReach E X x v

/-- Reachability transfers along any map of admissible steps. -/
theorem FreeReach.mono {E E' : V → V → Prop} {X Y : Set V} {x v : V}
    (hE : ∀ u w, E u w → w ∉ X → E' u w ∧ w ∉ Y) (h : FreeReach E X x v) :
    FreeReach E' Y x v := by
  induction h with
  | refl => exact FreeReach.refl
  | step _ huv hv ih => exact FreeReach.step ih (hE _ _ huv hv).1 (hE _ _ huv hv).2

/-- `Walk E x v n`: a directed walk of length `n` from `x` to `v`. -/
inductive Walk (E : V → V → Prop) (x : V) : V → ℕ → Prop
  | refl : Walk E x x 0
  | step {u v : V} {n : ℕ} : Walk E x u n → E u v → Walk E x v (n + 1)

/-- **Balls lie in name-neighbourhoods.** A walk of length `n` loses at most `n d` names. -/
theorem loss_le_of_walk [DecidableEq α] {E : V → V → Prop} {A : V → Finset α} {d : ℕ}
    (hd : ∀ u v, E u v → loss A u v ≤ d) {x v : V} {n : ℕ} (h : Walk E x v n) :
    loss A x v ≤ n * d := by
  induction h with
  | refl => rw [loss_self]; exact Nat.zero_le _
  | @step u v n _ huv ih =>
    have h1 := loss_triangle A x u v
    have h2 := hd u v huv
    have h3 : (n + 1) * d = n * d + d := by ring
    omega

/-- A vertex is a terminal for the sample `P` when one of its head losses is sampled. -/
def IsTerminal (M : V → Finset α) (P : α → Bool) (v : V) : Prop := ∃ y ∈ M v, P y = true

instance (M : V → Finset α) (P : α → Bool) (v : V) : Decidable (IsTerminal M P v) :=
  inferInstanceAs (Decidable (∃ y ∈ M v, P y = true))

/-- The set of terminals of a sample. -/
def termSet (M : V → Finset α) (P : α → Bool) : Set V := {v | IsTerminal M P v}

/-- **Sampled names are sticky.** Along a terminal-free path every sampled name of the start
persists. -/
theorem sticky [DecidableEq α] {E : V → V → Prop} {A M : V → Finset α} {P : α → Bool}
    (hM : ∀ u v, E u v → A u \ A v ⊆ M v) {x z : V}
    (h : FreeReach E (termSet M P) x z) {y : α} (hy : y ∈ A x) (hP : P y = true) :
    y ∈ A z := by
  induction h with
  | refl => exact hy
  | step _ huv hv ih =>
    by_contra hyv
    exact hv ⟨y, hM _ _ huv (mem_sdiff.mpr ⟨ih, hyv⟩), hP⟩

/-- Every name lost along a terminal-free path is unsampled. -/
theorem unsampled_of_freeReach [DecidableEq α] {E : V → V → Prop} {A M : V → Finset α}
    {P : α → Bool} (hM : ∀ u v, E u v → A u \ A v ⊆ M v) {x z : V}
    (h : FreeReach E (termSet M P) x z) {y : α} (hy : y ∈ A x \ A z) : P y = false := by
  rw [mem_sdiff] at hy
  cases hP : P y with
  | false => rfl
  | true => exact absurd (sticky hM h hy.1 hP) hy.2

/-- The terminal-free closure of a vertex holding a sampled name `y` lies in the support of
`y`. -/
theorem closure_card_le [DecidableEq α] [Fintype V] {E : V → V → Prop} {A M : V → Finset α}
    {P : α → Bool} (hM : ∀ u v, E u v → A u \ A v ⊆ M v) {x : V} {y : α} (hy : y ∈ A x)
    (hP : P y = true) (S : Finset V) (hS : ∀ z ∈ S, FreeReach E (termSet M P) x z) :
    S.card ≤ (univ.filter fun z => y ∈ A z).card :=
  card_le_card fun z hz => mem_filter.mpr ⟨mem_univ _, sticky hM (hS z hz) hy hP⟩

end Labels

/-! ## Part II · The name-neighbourhood cap and its purchase schedule -/

section Cap

variable {V α : Type*}

/-- **Half-retention double count.** If every vertex of `S` misses at most `θ` of the names
`N`, every name of `N` occurs on at most `c` vertices of `S`, and `2 θ < |N|`, then
`|S| ≤ 2 c`. -/
theorem near_card_le [DecidableEq α] (A : V → Finset α) (N : Finset α) (S : Finset V)
    (c θ : ℕ) (hfreq : ∀ y ∈ N, (S.filter fun z => y ∈ A z).card ≤ c)
    (hnear : ∀ z ∈ S, (N \ A z).card ≤ θ) (hwide : 2 * θ < N.card) : S.card ≤ 2 * c := by
  have hdc : ∑ y ∈ N, (S.filter fun z => y ∈ A z).card = ∑ z ∈ S, (N ∩ A z).card := by
    simp_rw [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [← card_filter, filter_mem_eq_inter]
  have h1 : ∑ y ∈ N, (S.filter fun z => y ∈ A z).card ≤ N.card * c := by
    calc ∑ y ∈ N, (S.filter fun z => y ∈ A z).card ≤ ∑ _y ∈ N, c := sum_le_sum hfreq
      _ = N.card * c := by rw [sum_const, smul_eq_mul]
  have h2 : S.card * (N.card - θ) ≤ ∑ z ∈ S, (N ∩ A z).card := by
    calc S.card * (N.card - θ) = ∑ _z ∈ S, (N.card - θ) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ z ∈ S, (N ∩ A z).card := sum_le_sum fun z hz => by
          have e1 := card_inter_add_card_sdiff N (A z)
          have e2 := hnear z hz
          omega
  have h3 : S.card * (N.card - θ) ≤ N.card * c := h2.trans (hdc ▸ h1)
  obtain ⟨m, hm⟩ : ∃ m, N.card = m + θ := ⟨N.card - θ, by omega⟩
  have hm' : N.card - θ = m := by omega
  rw [hm', hm] at h3
  by_contra hcon
  push Not at hcon
  have h4 : (2 * c + 1) * m ≤ S.card * m := Nat.mul_le_mul_right m hcon
  have h5 : (θ + 1) * c ≤ m * c := Nat.mul_le_mul_right c (by omega)
  nlinarith

/-- **Name-neighbourhood cap.** `L` is the set of live names and `Tc` the set of current
terminals. If no live name occurs on more than `c` current terminals and `x` has more than
`2 θ` live names, then at most `2 c` current terminals lie within name loss `θ` of `x`. -/
theorem name_cap [DecidableEq α] (A : V → Finset α) (L : Finset α) (Tc : Finset V) (c θ : ℕ)
    (x : V) (hcap : ∀ y ∈ L, (Tc.filter fun v => y ∈ A v).card ≤ c)
    (hwide : 2 * θ < (A x ∩ L).card) : (Tc.filter fun w => loss A x w ≤ θ).card ≤ 2 * c := by
  refine near_card_le A (A x ∩ L) _ c θ (fun y hy => ?_) (fun z hz => ?_) hwide
  · exact (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans
      (hcap y (mem_inter.mp hy).2)
  · exact (card_le_card (sdiff_subset_sdiff inter_subset_left (subset_refl _))).trans
      (mem_filter.mp hz).2

/-- **Neighbourhood volume.** With every name on at most `Vcap` vertices, at most `2 · Vcap`
vertices lie within name loss `θ` of a vertex with more than `2 θ` names. -/
theorem near_volume [DecidableEq α] [Fintype V] (A : V → Finset α) (Vcap θ : ℕ) (x : V)
    (hfreq : ∀ y, (univ.filter fun z => y ∈ A z).card ≤ Vcap) (hwide : 2 * θ < (A x).card) :
    (univ.filter fun z => loss A x z ≤ θ).card ≤ 2 * Vcap :=
  name_cap A (A x) univ Vcap θ x (fun y _ => hfreq y) (by rwa [inter_self])

/-- **A purchase schedule exists.** Buying a name deletes every terminal that carries it. Some
set `B` of at most `|T| / (c + 1)` names leaves no name on more than `c` surviving terminals. -/
theorem exists_purchases [DecidableEq α] (A : V → Finset α) (c : ℕ) (T : Finset V) :
    ∃ B : Finset α, B.card * (c + 1) ≤ T.card ∧
      ∀ y, ((T.filter fun v => Disjoint (A v) B).filter fun v => y ∈ A v).card ≤ c := by
  suffices h : ∀ (n : ℕ) (T : Finset V), T.card ≤ n → ∃ B : Finset α,
      B.card * (c + 1) ≤ T.card ∧
        ∀ y, ((T.filter fun v => Disjoint (A v) B).filter fun v => y ∈ A v).card ≤ c from
    h T.card T le_rfl
  intro n
  induction n with
  | zero =>
    intro T hT
    refine ⟨∅, by simp, fun y => ?_⟩
    have h1 := card_filter_le (T.filter fun v => Disjoint (A v) ∅) fun v => y ∈ A v
    have h2 := card_filter_le T fun v => Disjoint (A v) (∅ : Finset α)
    omega
  | succ n ih =>
    intro T hT
    by_cases hall : ∀ y, (T.filter fun v => y ∈ A v).card ≤ c
    · refine ⟨∅, by simp, fun y => ?_⟩
      exact (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (hall y)
    · push Not at hall
      obtain ⟨y₀, hy₀⟩ := hall
      have hsplit := card_filter_add_card_filter_not (s := T) fun v => y₀ ∈ A v
      obtain ⟨B, hB, hcap⟩ := ih (T.filter fun v => y₀ ∉ A v) (by omega)
      refine ⟨insert y₀ B, ?_, fun y => ?_⟩
      · have h1 := card_insert_le y₀ B
        have h2 : (insert y₀ B).card * (c + 1) ≤ (B.card + 1) * (c + 1) :=
          Nat.mul_le_mul_right _ h1
        have h3 : (B.card + 1) * (c + 1) = B.card * (c + 1) + (c + 1) := by ring
        omega
      · have hset : (T.filter fun v => Disjoint (A v) (insert y₀ B)) =
            (T.filter fun v => y₀ ∉ A v).filter fun v => Disjoint (A v) B := by
          ext v
          simp only [mem_filter, disjoint_insert_right, and_assoc]
        rw [hset]
        exact hcap y

/-- **Purchase count.** If each of `k` purchases removes more than `c` units of weight, then
`k (c + 1) ≤ W₀`, whatever else disappears between purchases. -/
theorem purchase_rounds (W : ℕ → ℕ) (c k : ℕ) (h : ∀ i < k, W (i + 1) + (c + 1) ≤ W i) :
    k * (c + 1) + W k ≤ W 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
    have h2 := h k (Nat.lt_succ_self k)
    have h3 : (k + 1) * (c + 1) = k * (c + 1) + (c + 1) := by ring
    omega

end Cap

/-! ## Part III · Loss annuli and the exceptional set -/

section Annuli

variable {V α : Type*}

/-- **A cheap annulus.** Among the `K` annuli `(lo + j d, lo + (j + 1) d]` one meets `S` in at
most `|S| / K` vertices. -/
theorem exists_cheap_annulus (S : Finset V) (lv : V → ℕ) (lo d K : ℕ) (hK : 0 < K) :
    ∃ j < K, K * (S.filter fun z => lo + j * d < lv z ∧ lv z ≤ lo + (j + 1) * d).card ≤
      S.card := by
  by_contra hcon
  push Not at hcon
  have hz : ∀ z ∈ S,
      (∑ j ∈ range K, if lo + j * d < lv z ∧ lv z ≤ lo + (j + 1) * d then 1 else 0) ≤ 1 := by
    intro z _
    rw [← card_filter, card_le_one]
    intro j hj j' hj'
    rw [mem_filter] at hj hj'
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have h1 : (j + 1) * d ≤ j' * d := Nat.mul_le_mul_right d hlt
      omega
    · have h1 : (j' + 1) * d ≤ j * d := Nat.mul_le_mul_right d hlt
      omega
  have hsum : ∑ j ∈ range K,
      (S.filter fun z => lo + j * d < lv z ∧ lv z ≤ lo + (j + 1) * d).card ≤ S.card := by
    simp_rw [card_filter]
    rw [sum_comm]
    calc ∑ z ∈ S, ∑ j ∈ range K, (if lo + j * d < lv z ∧ lv z ≤ lo + (j + 1) * d then 1 else 0)
        ≤ ∑ _z ∈ S, 1 := sum_le_sum hz
      _ = S.card := by simp
  have hlt : ∑ _j ∈ range K, S.card < ∑ j ∈ range K,
      K * (S.filter fun z => lo + j * d < lv z ∧ lv z ≤ lo + (j + 1) * d).card :=
    sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hK.ne') fun j hj =>
      hcon j (mem_range.mp hj)
  rw [sum_const, card_range, smul_eq_mul, ← mul_sum] at hlt
  exact absurd (Nat.mul_le_mul_left K hsum) (not_le.mpr hlt)

/-- **Confinement.** If `C` contains the annulus `(lo, lo + d]` of the terminal-free closure of
`x`, then every path from `x` avoiding `T ∪ C` stays at name loss at most `lo`. Losses need
not be monotone along the path. -/
theorem confined [DecidableEq α] {E : V → V → Prop} {A : V → Finset α} {T C : Set V}
    {d lo : ℕ} {x : V} (hd : ∀ u v, E u v → loss A u v ≤ d)
    (hC : ∀ z, FreeReach E T x z → lo < loss A x z → loss A x z ≤ lo + d → z ∈ C) {v : V}
    (h : FreeReach E (T ∪ C) x v) : loss A x v ≤ lo := by
  induction h with
  | refl => rw [loss_self]; exact Nat.zero_le _
  | @step u v hu huv hv ih =>
    have hreach : FreeReach E T x v :=
      (FreeReach.step hu huv hv).mono fun _ _ h1 h2 => ⟨h1, fun hT => h2 (Or.inl hT)⟩
    have h1 := loss_triangle A x u v
    have h2 := hd u v huv
    by_contra hcon
    push Not at hcon
    exact hv (Or.inr (hC v hreach hcon (by omega)))

/-- Every first hit of `x` after deleting `C` is within name loss `lo + d`. -/
theorem first_hit_near [DecidableEq α] {E : V → V → Prop} {A : V → Finset α} {T C : Set V}
    {d lo : ℕ} {x : V} (hd : ∀ u v, E u v → loss A u v ≤ d)
    (hC : ∀ z, FreeReach E T x z → lo < loss A x z → loss A x z ≤ lo + d → z ∈ C) {u w : V}
    (h : FreeReach E (T ∪ C) x u) (huw : E u w) : loss A x w ≤ lo + d := by
  have h1 := confined hd hC h
  have h2 := loss_triangle A x u w
  have h3 := hd u w huw
  omega

open Classical in
/-- The part of the terminal-free closure of `x` at name loss in `(lo, hi]`. -/
noncomputable def midReach [DecidableEq α] [Fintype V] (E : V → V → Prop)
    (A M : V → Finset α) (P : α → Bool) (lo hi : ℕ) (x : V) : Finset V :=
  univ.filter fun z => FreeReach E (termSet M P) x z ∧ lo < loss A x z ∧ loss A x z ≤ hi

theorem mem_midReach [DecidableEq α] [Fintype V] {E : V → V → Prop} {A M : V → Finset α}
    {P : α → Bool} {lo hi : ℕ} {x z : V} :
    z ∈ midReach E A M P lo hi x ↔
      FreeReach E (termSet M P) x z ∧ lo < loss A x z ∧ loss A x z ≤ hi := by
  simp [midReach]

/-- The number of far pairs: a terminal `x` and a vertex of its terminal-free closure at name
loss in `(lo, hi]`. -/
noncomputable def farCount [DecidableEq α] [Fintype V] (E : V → V → Prop)
    (A M : V → Finset α) (P : α → Bool) (lo hi : ℕ) : ℕ :=
  ∑ x : V, if IsTerminal M P x then (midReach E A M P lo hi x).card else 0

/-- **The exceptional set.** For every sample there is a set `C` with `K |C| ≤ farCount` whose
deletion confines every first hit of every terminal to name loss `lo + K d`. -/
theorem exists_exceptions [DecidableEq α] [Fintype V] {E : V → V → Prop} {A M : V → Finset α}
    {P : α → Bool} {d lo K : ℕ} (hd : ∀ u v, E u v → loss A u v ≤ d) (hK : 0 < K) :
    ∃ C : Finset V, K * C.card ≤ farCount E A M P lo (lo + K * d) ∧
      ∀ x, IsTerminal M P x → ∀ u w, FreeReach E (termSet M P ∪ ↑C) x u → E u w →
        loss A x w ≤ lo + K * d := by
  classical
  have hch : ∀ x : V, ∃ j < K, K * ((midReach E A M P lo (lo + K * d) x).filter fun z =>
      lo + j * d < loss A x z ∧ loss A x z ≤ lo + (j + 1) * d).card ≤
        (midReach E A M P lo (lo + K * d) x).card :=
    fun x => exists_cheap_annulus _ (loss A x) lo d K hK
  choose j hjK hj using hch
  refine ⟨(univ.filter fun x => IsTerminal M P x).biUnion fun x =>
    (midReach E A M P lo (lo + K * d) x).filter fun z =>
      lo + j x * d < loss A x z ∧ loss A x z ≤ lo + (j x + 1) * d, ?_, ?_⟩
  · calc K * ((univ.filter fun x => IsTerminal M P x).biUnion fun x =>
          (midReach E A M P lo (lo + K * d) x).filter fun z =>
            lo + j x * d < loss A x z ∧ loss A x z ≤ lo + (j x + 1) * d).card
        ≤ K * ∑ x ∈ univ.filter (fun x => IsTerminal M P x),
            ((midReach E A M P lo (lo + K * d) x).filter fun z =>
              lo + j x * d < loss A x z ∧ loss A x z ≤ lo + (j x + 1) * d).card :=
          Nat.mul_le_mul_left K card_biUnion_le
      _ = ∑ x ∈ univ.filter (fun x => IsTerminal M P x),
            K * ((midReach E A M P lo (lo + K * d) x).filter fun z =>
              lo + j x * d < loss A x z ∧ loss A x z ≤ lo + (j x + 1) * d).card :=
          mul_sum _ _ _
      _ ≤ ∑ x ∈ univ.filter (fun x => IsTerminal M P x),
            (midReach E A M P lo (lo + K * d) x).card := sum_le_sum fun x _ => hj x
      _ = farCount E A M P lo (lo + K * d) := by
          unfold farCount
          rw [sum_filter]
  · intro x hx u w hu huw
    have hmul : (j x + 1) * d ≤ K * d := Nat.mul_le_mul_right d (hjK x)
    have h3 : (j x + 1) * d = j x * d + d := by ring
    have hC : ∀ z, FreeReach E (termSet M P) x z → lo + j x * d < loss A x z →
        loss A x z ≤ lo + j x * d + d → z ∈ (↑((univ.filter fun x => IsTerminal M P x).biUnion
          fun x => (midReach E A M P lo (lo + K * d) x).filter fun z =>
            lo + j x * d < loss A x z ∧ loss A x z ≤ lo + (j x + 1) * d) : Set V) := by
      intro z hz h1 h2
      rw [mem_coe, mem_biUnion]
      refine ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩, mem_filter.mpr ⟨?_, h1, by omega⟩⟩
      exact mem_midReach.mpr ⟨hz, by omega, by omega⟩
    have h4 := first_hit_near hd hC hu huw
    omega

end Annuli

/-! ## Part IV · The Bernoulli sample of names -/

section Sample

variable {V α : Type*}

/-- The Bernoulli-`p` product weight of a sample of names. -/
def bern [Fintype α] (p : ℝ) (P : α → Bool) : ℝ := ∏ y, if P y then p else 1 - p

theorem bern_nonneg [Fintype α] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (P : α → Bool) :
    0 ≤ bern p P :=
  prod_nonneg fun y _ => by split_ifs <;> linarith

theorem bern_pos [Fintype α] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (P : α → Bool) :
    0 < bern p P :=
  prod_pos fun y _ => by split_ifs <;> linarith

/-- Expectation of a product of independent factors. -/
theorem sum_bern_mul_prod [Fintype α] [DecidableEq α] (p : ℝ) (g : α → Bool → ℝ) :
    ∑ P : α → Bool, bern p P * ∏ y, g y (P y) =
      ∏ y, (p * g y true + (1 - p) * g y false) := by
  have h : ∀ P : α → Bool, bern p P * ∏ y, g y (P y) =
      ∏ y, ((if P y then p else 1 - p) * g y (P y)) := by
    intro P
    unfold bern
    rw [← prod_mul_distrib]
  simp_rw [h]
  refine (Fintype.prod_sum fun (y : α) (b : Bool) =>
    (if b then p else 1 - p) * g y b).symm.trans ?_
  refine prod_congr rfl fun y _ => ?_
  rw [Fintype.sum_bool]
  simp

/-- Indicator that no name of `S` is sampled. -/
def miss (P : α → Bool) (S : Finset α) : ℝ := if ∀ y ∈ S, P y = false then 1 else 0

/-- Indicator that `y` is sampled and no name of `S` is. -/
def hitMiss (P : α → Bool) (y : α) (S : Finset α) : ℝ :=
  if P y = true ∧ ∀ y' ∈ S, P y' = false then 1 else 0

theorem hitMiss_nonneg (P : α → Bool) (y : α) (S : Finset α) : 0 ≤ hitMiss P y S := by
  unfold hitMiss
  split_ifs <;> norm_num

theorem hitMiss_eq [DecidableEq α] (P : α → Bool) (y : α) (S : Finset α) :
    hitMiss P y S = miss P S - miss P (insert y S) := by
  simp only [hitMiss, miss, forall_mem_insert]
  cases P y <;> simp

/-- A set of `|S|` names is entirely unsampled with probability `(1 - p)^|S|`. -/
theorem prob_miss [Fintype α] [DecidableEq α] (p : ℝ) (S : Finset α) :
    ∑ P : α → Bool, bern p P * miss P S = (1 - p) ^ S.card := by
  have h : ∀ P : α → Bool,
      miss P S = ∏ y, (if y ∈ S then (if P y then (0 : ℝ) else 1) else 1) := by
    intro P
    unfold miss
    by_cases hall : ∀ y ∈ S, P y = false
    · rw [ite_eq_left hall]
      refine (prod_eq_one fun y _ => ?_).symm
      by_cases hy : y ∈ S
      · simp [hy, hall y hy]
      · simp [hy]
    · rw [ite_eq_right hall]
      push Not at hall
      obtain ⟨y, hy, hPy⟩ := hall
      refine (prod_eq_zero (mem_univ y) ?_).symm
      have hPy' : P y = true := by simpa using hPy
      simp [hy, hPy']
  simp_rw [h]
  refine (sum_bern_mul_prod p fun y b =>
    if y ∈ S then (if b then (0 : ℝ) else 1) else 1).trans ?_
  trans ∏ y : α, (if y ∈ S then 1 - p else 1)
  · refine prod_congr rfl fun y _ => ?_
    by_cases hy : y ∈ S <;> simp [hy]
  · rw [prod_ite_mem, univ_inter, prod_const]

/-- `y ∉ S` is sampled while `S` is entirely unsampled with probability `p (1 - p)^|S|`. -/
theorem prob_hitMiss [Fintype α] [DecidableEq α] (p : ℝ) {y : α} {S : Finset α}
    (hy : y ∉ S) : ∑ P : α → Bool, bern p P * hitMiss P y S = p * (1 - p) ^ S.card := by
  simp_rw [hitMiss_eq, mul_sub, sum_sub_distrib, prob_miss, card_insert_of_notMem hy]
  ring

theorem sum_bern [Fintype α] [DecidableEq α] (p : ℝ) : ∑ P : α → Bool, bern p P = 1 := by
  have h := prob_miss p (∅ : Finset α)
  simpa [miss] using h

/-- **Expected number of terminals.** -/
theorem expected_terminals [Fintype V] [Fintype α] [DecidableEq α] (M : V → Finset α) (D : ℕ)
    (hD : ∀ v, (M v).card ≤ D) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ P : α → Bool, bern p P * ((univ.filter fun v => IsTerminal M P v).card : ℝ) ≤
      Fintype.card V * D * p := by
  have hpt : ∀ P : α → Bool, ((univ.filter fun v => IsTerminal M P v).card : ℝ) ≤
      ∑ v, ∑ y ∈ M v, hitMiss P y ∅ := by
    intro P
    rw [card_filter]
    push_cast
    refine sum_le_sum fun v _ => ?_
    split_ifs with hv
    · obtain ⟨y, hy, hPy⟩ := hv
      refine le_trans (le_of_eq ?_)
        (single_le_sum (f := fun y => hitMiss P y ∅) (fun y _ => hitMiss_nonneg P y ∅) hy)
      simp [hitMiss, hPy]
    · exact sum_nonneg fun y _ => hitMiss_nonneg P y ∅
  have hprob : ∀ y : α, ∑ P : α → Bool, bern p P * hitMiss P y ∅ = p := by
    intro y
    rw [prob_hitMiss p (notMem_empty y)]
    simp
  calc ∑ P : α → Bool, bern p P * ((univ.filter fun v => IsTerminal M P v).card : ℝ)
      ≤ ∑ P : α → Bool, bern p P * ∑ v, ∑ y ∈ M v, hitMiss P y ∅ :=
        sum_le_sum fun P _ => mul_le_mul_of_nonneg_left (hpt P) (bern_nonneg hp0 hp1 P)
    _ = ∑ v, ∑ y ∈ M v, ∑ P : α → Bool, bern p P * hitMiss P y ∅ := by
        simp_rw [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun v _ => sum_comm
    _ = ∑ v : V, ((M v).card : ℝ) * p := by
        refine sum_congr rfl fun v _ => ?_
        simp_rw [hprob]
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ _v : V, (D : ℝ) * p := sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_right (by exact_mod_cast hD v) hp0
    _ = Fintype.card V * D * p := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        ring

/-- **Expected number of vertices without a sampled name.** -/
theorem expected_poor [Fintype V] [Fintype α] [DecidableEq α] (A : V → Finset α) (w : ℕ)
    (hw : ∀ v, w ≤ (A v).card) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ P : α → Bool, bern p P * ((univ.filter fun v => ∀ y ∈ A v, P y = false).card : ℝ) ≤
      Fintype.card V * (1 - p) ^ w := by
  have hpt : ∀ P : α → Bool, ((univ.filter fun v => ∀ y ∈ A v, P y = false).card : ℝ) =
      ∑ v, miss P (A v) := by
    intro P
    rw [card_filter]
    push_cast
    refine sum_congr rfl fun v _ => ?_
    unfold miss
    split_ifs <;> rfl
  simp_rw [hpt, mul_sum]
  rw [sum_comm]
  simp_rw [prob_miss]
  calc ∑ v : V, (1 - p) ^ (A v).card ≤ ∑ _v : V, (1 - p) ^ w := sum_le_sum fun v _ =>
        pow_le_pow_of_le_one (by linarith) (by linarith) (hw v)
    _ = Fintype.card V * (1 - p) ^ w := by rw [sum_const, card_univ, nsmul_eq_mul]

/-- **Expected number of far pairs.** A terminal-free path from a terminal `x` to a vertex at
name loss above `lo` requires `lo + 1` names of `A x` to be unsampled, independently of the
sampled head loss of `x`. Only `2 · Vcap` vertices lie within name loss `hi` of `x`. -/
theorem expected_far [Fintype V] [Fintype α] [DecidableEq α] {E : V → V → Prop}
    {A M : V → Finset α} (hM : ∀ u v, E u v → A u \ A v ⊆ M v)
    (hMA : ∀ v, Disjoint (M v) (A v)) {D Vcap lo hi : ℕ} (hD : ∀ v, (M v).card ≤ D)
    (hfreq : ∀ y, (univ.filter fun z => y ∈ A z).card ≤ Vcap)
    (hwide : ∀ v, 2 * hi < (A v).card) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ P : α → Bool, bern p P * (farCount E A M P lo hi : ℝ) ≤
      Fintype.card V * D * (2 * Vcap) * (p * (1 - p) ^ (lo + 1)) := by
  have hpt : ∀ P : α → Bool, (farCount E A M P lo hi : ℝ) ≤
      ∑ x, ∑ y ∈ M x, ∑ z ∈ univ.filter (fun z => lo < loss A x z ∧ loss A x z ≤ hi),
        hitMiss P y (A x \ A z) := by
    intro P
    unfold farCount
    push_cast
    refine sum_le_sum fun x _ => ?_
    split_ifs with hx
    · obtain ⟨y, hy, hPy⟩ := hx
      refine le_trans ?_ (single_le_sum
        (f := fun y => ∑ z ∈ univ.filter (fun z => lo < loss A x z ∧ loss A x z ≤ hi),
          hitMiss P y (A x \ A z))
        (fun y _ => sum_nonneg fun z _ => hitMiss_nonneg P y _) hy)
      calc ((midReach E A M P lo hi x).card : ℝ)
          = ∑ z ∈ midReach E A M P lo hi x, (1 : ℝ) := by simp
        _ = ∑ z ∈ midReach E A M P lo hi x, hitMiss P y (A x \ A z) := by
            refine sum_congr rfl fun z hz => ?_
            rw [mem_midReach] at hz
            unfold hitMiss
            split_ifs with hc
            · rfl
            · exact absurd ⟨hPy, fun y' hy' => unsampled_of_freeReach hM hz.1 hy'⟩ hc
        _ ≤ ∑ z ∈ univ.filter (fun z => lo < loss A x z ∧ loss A x z ≤ hi),
              hitMiss P y (A x \ A z) :=
            sum_le_sum_of_subset_of_nonneg
              (fun z hz => mem_filter.mpr ⟨mem_univ _, (mem_midReach.mp hz).2⟩)
              fun z _ _ => hitMiss_nonneg P y _
    · exact sum_nonneg fun y _ => sum_nonneg fun z _ => hitMiss_nonneg P y _
  have hprob : ∀ x : V, ∀ y ∈ M x,
      ∀ z ∈ univ.filter (fun z => lo < loss A x z ∧ loss A x z ≤ hi),
        ∑ P : α → Bool, bern p P * hitMiss P y (A x \ A z) ≤ p * (1 - p) ^ (lo + 1) := by
    intro x y hy z hz
    have hyS : y ∉ A x \ A z := fun h => (disjoint_left.mp (hMA x) hy) (mem_sdiff.mp h).1
    rw [prob_hitMiss p hyS]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by linarith) (by linarith) (mem_filter.mp hz).2.1) hp0
  have hmid : ∀ x : V,
      (univ.filter fun z => lo < loss A x z ∧ loss A x z ≤ hi).card ≤ 2 * Vcap := fun x =>
    (card_le_card fun z hz => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2.2⟩).trans
      (near_volume A Vcap hi x hfreq (hwide x))
  have hq0 : 0 ≤ p * (1 - p) ^ (lo + 1) := mul_nonneg hp0 (pow_nonneg (by linarith) _)
  calc ∑ P : α → Bool, bern p P * (farCount E A M P lo hi : ℝ)
      ≤ ∑ P : α → Bool, bern p P * ∑ x, ∑ y ∈ M x,
          ∑ z ∈ univ.filter (fun z => lo < loss A x z ∧ loss A x z ≤ hi),
            hitMiss P y (A x \ A z) :=
        sum_le_sum fun P _ => mul_le_mul_of_nonneg_left (hpt P) (bern_nonneg hp0 hp1 P)
    _ = ∑ x, ∑ y ∈ M x, ∑ z ∈ univ.filter (fun z => lo < loss A x z ∧ loss A x z ≤ hi),
          ∑ P : α → Bool, bern p P * hitMiss P y (A x \ A z) := by
        simp_rw [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun y _ => sum_comm
    _ ≤ ∑ x, ∑ y ∈ M x, ∑ z ∈ univ.filter (fun z => lo < loss A x z ∧ loss A x z ≤ hi),
          p * (1 - p) ^ (lo + 1) :=
        sum_le_sum fun x _ => sum_le_sum fun y hy => sum_le_sum fun z hz => hprob x y hy z hz
    _ = ∑ x : V, ((M x).card : ℝ) *
          ((univ.filter fun z => lo < loss A x z ∧ loss A x z ≤ hi).card : ℝ) *
            (p * (1 - p) ^ (lo + 1)) := by
        refine sum_congr rfl fun x _ => ?_
        simp only [sum_const, nsmul_eq_mul]
        ring
    _ ≤ ∑ _x : V, (D : ℝ) * (2 * Vcap) * (p * (1 - p) ^ (lo + 1)) := by
        refine sum_le_sum fun x _ => ?_
        have h1 : ((M x).card : ℝ) ≤ D := by exact_mod_cast hD x
        have h2 : ((univ.filter fun z => lo < loss A x z ∧ loss A x z ≤ hi).card : ℝ) ≤
            2 * Vcap := by exact_mod_cast hmid x
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul h1 h2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hq0
    _ = Fintype.card V * D * (2 * Vcap) * (p * (1 - p) ^ (lo + 1)) := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        ring

/-- **Three simultaneous Markov bounds.** -/
theorem exists_good_sample {Ω : Type*} [Fintype Ω] (μ X Y Z : Ω → ℝ) (hμ : ∀ ω, 0 < μ ω)
    (hsum : ∑ ω, μ ω = 1) (hX : ∀ ω, 0 ≤ X ω) (hY : ∀ ω, 0 ≤ Y ω) (hZ : ∀ ω, 0 ≤ Z ω)
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hEX : ∑ ω, μ ω * X ω ≤ a)
    (hEY : ∑ ω, μ ω * Y ω ≤ b) (hEZ : ∑ ω, μ ω * Z ω ≤ c) :
    ∃ ω, X ω ≤ 3 * a ∧ Y ω ≤ 3 * b ∧ Z ω ≤ 3 * c := by
  by_contra hcon
  push Not at hcon
  have hne : (univ : Finset Ω).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, sum_empty] at hsum
    exact zero_ne_one hsum
  have hbc := mul_pos hb hc
  have hac := mul_pos ha hc
  have hab := mul_pos ha hb
  have e1 : ∀ (W : Ω → ℝ) (k : ℝ), ∑ ω, μ ω * (W ω * k) = (∑ ω, μ ω * W ω) * k := by
    intro W k
    rw [sum_mul]
    exact sum_congr rfl fun ω _ => by ring
  have hlt : ∑ ω, μ ω * (3 * a * (b * c)) <
      ∑ ω, μ ω * (X ω * (b * c) + Y ω * (a * c) + Z ω * (a * b)) := by
    refine sum_lt_sum_of_nonempty hne fun ω _ => mul_lt_mul_of_pos_left ?_ (hμ ω)
    have hXn := mul_nonneg (hX ω) hbc.le
    have hYn := mul_nonneg (hY ω) hac.le
    have hZn := mul_nonneg (hZ ω) hab.le
    by_cases h1 : X ω ≤ 3 * a
    · by_cases h2 : Y ω ≤ 3 * b
      · have h3 := mul_lt_mul_of_pos_right (hcon ω h1 h2) hab
        nlinarith
      · push Not at h2
        have h3 := mul_lt_mul_of_pos_right h2 hac
        nlinarith
    · push Not at h1
      have h3 := mul_lt_mul_of_pos_right h1 hbc
      nlinarith
  have hle : ∑ ω, μ ω * (X ω * (b * c) + Y ω * (a * c) + Z ω * (a * b)) ≤
      3 * a * (b * c) := by
    have e2 : ∑ ω, μ ω * (X ω * (b * c) + Y ω * (a * c) + Z ω * (a * b)) =
        (∑ ω, μ ω * X ω) * (b * c) + (∑ ω, μ ω * Y ω) * (a * c) +
          (∑ ω, μ ω * Z ω) * (a * b) := by
      rw [← e1, ← e1, ← e1, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun ω _ => by ring
    rw [e2]
    nlinarith [mul_le_mul_of_nonneg_right hEX hbc.le, mul_le_mul_of_nonneg_right hEY hac.le,
      mul_le_mul_of_nonneg_right hEZ hab.le]
  rw [← sum_mul, hsum, one_mul] at hlt
  exact absurd hle (not_le.mpr hlt)

end Sample

/-! ## Part V · The compressed terminal graph -/

section Compression

variable {V α : Type*}

/-- The edge relation induced on a vertex set. -/
def RestrictEdge (E : V → V → Prop) (U : Set V) (u v : V) : Prop := E u v ∧ u ∈ U ∧ v ∈ U

/-- A compressed edge inside `U`: from a terminal `t` to a terminal `w` along a path of `U`
whose interior is terminal-free. -/
def CompEdge (E : V → V → Prop) (T U : Set V) (t w : V) : Prop :=
  t ∈ T ∧ t ∈ U ∧ w ∈ T ∧ ∃ u, FreeReach (RestrictEdge E U) T t u ∧ RestrictEdge E U u w

/-- Compressed edges of the graph without exceptions are name-near. -/
theorem compEdge_near [DecidableEq α] {E : V → V → Prop} {A : V → Finset α} {T U C : Set V}
    {θ : ℕ} (hU : ∀ v ∈ U, v ∉ C)
    (hconf : ∀ x ∈ T, ∀ u w, FreeReach E (T ∪ C) x u → E u w → loss A x w ≤ θ) {t w : V}
    (h : CompEdge E T U t w) : loss A t w ≤ θ := by
  obtain ⟨ht, -, -, u, hu, huw⟩ := h
  refine hconf t ht u w (hu.mono fun a b hab hb => ⟨hab.1, ?_⟩) huw.1
  rintro (hbT | hbC)
  · exact hb hbT
  · exact hU b hab.2.2 hbC

/-- **Compressed edge count.** With confinement to name loss `θ` and the cap `c` on live
names, the compressed graph on the current terminals `Tc` has at most `2 c · |Tc|` edges. -/
theorem compressed_edge_count [DecidableEq α] {E : V → V → Prop} {A : V → Finset α}
    {T U C : Set V} {θ c : ℕ} (L : Finset α) (Tc : Finset V) (hU : ∀ v ∈ U, v ∉ C)
    (hTc : ∀ v, v ∈ T → v ∈ U → v ∈ Tc)
    (hconf : ∀ x ∈ T, ∀ u w, FreeReach E (T ∪ C) x u → E u w → loss A x w ≤ θ)
    (hcap : ∀ y ∈ L, (Tc.filter fun v => y ∈ A v).card ≤ c)
    (hwide : ∀ t ∈ Tc, 2 * θ < (A t ∩ L).card) (Es : Finset (V × V))
    (hEs : ∀ e ∈ Es, CompEdge E T U e.1 e.2) : Es.card ≤ 2 * c * Tc.card := by
  classical
  refine card_le_mul_card_image_of_maps_to (f := Prod.fst)
    (fun e he => hTc _ (hEs e he).1 (hEs e he).2.1) (2 * c) fun t ht => ?_
  refine (card_image_of_injOn (f := Prod.snd) ?_).symm.le.trans ?_
  · intro e he e' he' hsnd
    rw [mem_coe, mem_filter] at he he'
    exact Prod.ext (he.2.trans he'.2.symm) hsnd
  · refine (card_le_card ?_).trans (name_cap A L Tc c θ t hcap (hwide t ht))
    intro w hw
    obtain ⟨e, he, rfl⟩ := mem_image.mp hw
    obtain ⟨heEs, het⟩ := mem_filter.mp he
    have hce := hEs e heEs
    rw [het] at hce
    refine mem_filter.mpr ⟨hTc _ hce.2.2.1 ?_, compEdge_near hU hconf hce⟩
    obtain ⟨-, -, -, u, -, huw⟩ := hce
    exact huw.2.2

/-- **A good sample exists.** Under the frozen invariants some sample `P` and exception set `C`
satisfy the three Markov bounds, and deleting `C` confines every first hit of every terminal
to name loss `lo + K d`. -/
theorem exists_kappa_two_sample [Fintype V] [Nonempty V] [Fintype α] [DecidableEq α]
    {E : V → V → Prop} {A M : V → Finset α} (hM : ∀ u v, E u v → A u \ A v ⊆ M v)
    (hMA : ∀ v, Disjoint (M v) (A v)) {D Vcap d lo K : ℕ} (hD : ∀ v, (M v).card ≤ D)
    (hD0 : 0 < D) (hfreq : ∀ y, (univ.filter fun z => y ∈ A z).card ≤ Vcap) (hV0 : 0 < Vcap)
    (hd : ∀ u v, E u v → loss A u v ≤ d) (hK : 0 < K)
    (hwide : ∀ v, 2 * (lo + K * d) < (A v).card) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ (P : α → Bool) (C : Finset V),
      ((univ.filter fun v => IsTerminal M P v).card : ℝ) ≤ 3 * (Fintype.card V * D * p) ∧
      ((univ.filter fun v => ∀ y ∈ A v, P y = false).card : ℝ) ≤
        3 * (Fintype.card V * (1 - p) ^ (2 * (lo + K * d) + 1)) ∧
      (K : ℝ) * C.card ≤
        3 * (Fintype.card V * D * (2 * Vcap) * (p * (1 - p) ^ (lo + 1))) ∧
      ∀ x, IsTerminal M P x → ∀ u w, FreeReach E (termSet M P ∪ ↑C) x u → E u w →
        loss A x w ≤ lo + K * d := by
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD0
  have hV' : (0 : ℝ) < Vcap := by exact_mod_cast hV0
  have hq : 0 < 1 - p := by linarith
  obtain ⟨P, hT, hPoor, hFar⟩ := exists_good_sample (bern p)
    (fun P => ((univ.filter fun v => IsTerminal M P v).card : ℝ))
    (fun P => ((univ.filter fun v => ∀ y ∈ A v, P y = false).card : ℝ))
    (fun P => (farCount E A M P lo (lo + K * d) : ℝ))
    (fun P => bern_pos hp0 hp1 P) (sum_bern p)
    (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _)
    (a := Fintype.card V * D * p)
    (b := Fintype.card V * (1 - p) ^ (2 * (lo + K * d) + 1))
    (c := Fintype.card V * D * (2 * Vcap) * (p * (1 - p) ^ (lo + 1)))
    (mul_pos (mul_pos hN hD') hp0) (mul_pos hN (pow_pos hq _))
    (mul_pos (mul_pos (mul_pos hN hD') (mul_pos two_pos hV')) (mul_pos hp0 (pow_pos hq _)))
    (expected_terminals M D hD hp0.le hp1.le)
    (expected_poor A _ (fun v => hwide v) hp0.le hp1.le)
    (expected_far hM hMA hD hfreq hwide hp0.le hp1.le)
  obtain ⟨C, hC, hconf⟩ :=
    exists_exceptions (E := E) (A := A) (M := M) (P := P) (lo := lo) hd hK
  refine ⟨P, C, hT, hPoor, ?_, hconf⟩
  calc (K : ℝ) * C.card ≤ (farCount E A M P lo (lo + K * d) : ℝ) := by exact_mod_cast hC
    _ ≤ 3 * (Fintype.card V * D * (2 * Vcap) * (p * (1 - p) ^ (lo + 1))) := hFar

/-- **The `κ = 2` compression.** For a frozen labelled graph with head losses of size at most
`D`, edge loss at most `d`, name frequency at most `Vcap` and labels larger than
`2 (lo + K d)`, some sample `P` and exception set `C` satisfy the three counts, and in every
later state `(L, W')` in which no live name occurs on more than `c` surviving terminals, the
compressed graph on the surviving terminals of `W' \ C` has at most `2 c · |T ∩ W'|` edges. -/
theorem kappa_two_compression [Fintype V] [Nonempty V] [Fintype α] [DecidableEq α]
    {E : V → V → Prop} {A M : V → Finset α} (hM : ∀ u v, E u v → A u \ A v ⊆ M v)
    (hMA : ∀ v, Disjoint (M v) (A v)) {D Vcap d lo K : ℕ} (hD : ∀ v, (M v).card ≤ D)
    (hD0 : 0 < D) (hfreq : ∀ y, (univ.filter fun z => y ∈ A z).card ≤ Vcap) (hV0 : 0 < Vcap)
    (hd : ∀ u v, E u v → loss A u v ≤ d) (hK : 0 < K)
    (hwide : ∀ v, 2 * (lo + K * d) < (A v).card) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ (P : α → Bool) (C : Finset V),
      ((univ.filter fun v => IsTerminal M P v).card : ℝ) ≤ 3 * (Fintype.card V * D * p) ∧
      ((univ.filter fun v => ∀ y ∈ A v, P y = false).card : ℝ) ≤
        3 * (Fintype.card V * (1 - p) ^ (2 * (lo + K * d) + 1)) ∧
      (K : ℝ) * C.card ≤
        3 * (Fintype.card V * D * (2 * Vcap) * (p * (1 - p) ^ (lo + 1))) ∧
      ∀ (L : Finset α) (W' : Finset V) (c : ℕ),
        (∀ y ∈ L, ((W'.filter fun v => IsTerminal M P v).filter fun v => y ∈ A v).card ≤ c) →
        (∀ t ∈ W', 2 * (lo + K * d) < (A t ∩ L).card) →
        ∀ Es : Finset (V × V),
          (∀ e ∈ Es, CompEdge E (termSet M P) {v | v ∈ W' ∧ v ∉ C} e.1 e.2) →
          Es.card ≤ 2 * c * (W'.filter fun v => IsTerminal M P v).card := by
  obtain ⟨P, C, hT, hPoor, hC, hconf⟩ :=
    exists_kappa_two_sample hM hMA hD hD0 hfreq hV0 hd hK hwide hp0 hp1
  refine ⟨P, C, hT, hPoor, hC, fun L W' c hcap hwideL Es hEs => ?_⟩
  exact compressed_edge_count (T := termSet M P) (U := {v | v ∈ W' ∧ v ∉ C})
    (C := (↑C : Set V)) L (W'.filter fun v => IsTerminal M P v)
    (fun v (hv : v ∈ W' ∧ v ∉ C) => hv.2)
    (fun v hvT (hvU : v ∈ W' ∧ v ∉ C) => mem_filter.mpr ⟨hvU.1, hvT⟩)
    (fun x hx => hconf x hx) hcap (fun t ht => hwideL t (mem_filter.mp ht).1) Es hEs

end Compression

/-! ## Part VI · Closing arithmetic at exponent two -/

section Closing

/-- **From counts to `m = O(b (f g)²)`.** With `m ≤ 2 c · Tc`, cap `c b ≤ 32 T`, `Tc ≤ T` and
`T ≤ τ b f g`, the compressed graph has `m ≤ 64 τ² b (f g)²` edges. -/
theorem edge_count_kappa_two {m c Tc T b f g τ : ℝ} (hb : 0 < b) (hTc0 : 0 ≤ Tc)
    (hm : m ≤ 2 * c * Tc) (hc : c * b ≤ 32 * T) (hTc : Tc ≤ T)
    (hT : T ≤ τ * (b * (f * g))) : m ≤ 64 * τ ^ 2 * b * (f * g) ^ 2 := by
  have hT0 : 0 ≤ T := hTc0.trans hTc
  have h1 : c * b * Tc ≤ 32 * T * T :=
    mul_le_mul hc hTc hTc0 (mul_nonneg (by norm_num) hT0)
  have h2 : m * b ≤ 2 * (c * b * Tc) := by
    have h := mul_le_mul_of_nonneg_right hm hb.le
    nlinarith
  have h3 : T * T ≤ τ * (b * (f * g)) * (τ * (b * (f * g))) :=
    mul_le_mul hT hT hT0 (hT0.trans hT)
  have h4 : m * b ≤ 64 * τ ^ 2 * b * (f * g) ^ 2 * b := by nlinarith
  exact le_of_mul_le_mul_right h4 hb

/-- The graph price estimate with the compressed term `m = A b (f g)²`. -/
def GraphPriceBoundKappaTwo (C₀ A b ℓ a f g p : ℝ) : Prop :=
  p ≤ 2 * a + C₀ * (1 + b * f * (1 + Real.log ℓ) / ℓ + b / A +
    Real.sqrt (A * b * (f * g) ^ 2) + A * b * (f * g) ^ 2 / ℓ)

/-- A price estimate in terms of the exception count `x` and the compressed edge count `m`
yields `GraphPriceBoundKappaTwo` once `x ≤ b / A` and `m ≤ A b (f g)²`. -/
theorem graphPrice_of_counts {C₀ A b ℓ a f g p x m : ℝ} (hC₀ : 0 ≤ C₀) (hℓ : 0 < ℓ)
    (hx : x ≤ b / A) (hm : m ≤ A * b * (f * g) ^ 2)
    (hp : p ≤ 2 * a + C₀ * (1 + b * f * (1 + Real.log ℓ) / ℓ + x + Real.sqrt m + m / ℓ)) :
    GraphPriceBoundKappaTwo C₀ A b ℓ a f g p := by
  unfold GraphPriceBoundKappaTwo
  have h1 : Real.sqrt m ≤ Real.sqrt (A * b * (f * g) ^ 2) := Real.sqrt_le_sqrt hm
  have h2 : m / ℓ ≤ A * b * (f * g) ^ 2 / ℓ := by gcongr
  have h3 : x + Real.sqrt m + m / ℓ ≤
      b / A + Real.sqrt (A * b * (f * g) ^ 2) + A * b * (f * g) ^ 2 / ℓ := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h3 hC₀]

theorem log_le_two_sqrt {z : ℝ} (hz : 0 < z) : Real.log z ≤ 2 * Real.sqrt z := by
  have hs : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz
  have h1 : Real.log (Real.sqrt z) ≤ Real.sqrt z - 1 := Real.log_le_sub_one_of_pos hs
  have h2 : Real.log z = 2 * Real.log (Real.sqrt z) := by
    rw [Real.log_sqrt hz.le]; ring
  linarith

/-- **The price estimate is below `b / 4` once `f g ≤ ε √ℓ`.** All constants are explicit;
`ℓ ≤ θ² b` and `C₀ ≤ b / 100` encode `b` large. -/
theorem price_bound_lt_kappa_two {C₀ A ε θ b ℓ f g a : ℝ} (hC₀ : 1 ≤ C₀) (hb : 0 < b)
    (hℓ : 1 ≤ ℓ) (hf : 0 ≤ f) (hg : 1 ≤ g) (hε : 0 < ε) (hfg : f * g ≤ ε * Real.sqrt ℓ)
    (hθ0 : 0 ≤ θ) (hθ : ℓ ≤ θ ^ 2 * b) (ha : 2 * a ≤ b / 100) (h1 : C₀ ≤ b / 100)
    (hAc : 100 * C₀ ≤ A) (hε1 : 300 * C₀ * ε ≤ 1) (hε2 : 100 * C₀ * A * ε ^ 2 ≤ 1)
    (hε3 : 100 * C₀ * (Real.sqrt A * ε * θ) ≤ 1) :
    2 * a + C₀ * (1 + b * f * (1 + Real.log ℓ) / ℓ + b / A +
      Real.sqrt (A * b * (f * g) ^ 2) + A * b * (f * g) ^ 2 / ℓ) < b / 4 := by
  have hℓ0 : 0 < ℓ := by linarith
  have hA0 : 0 < A := by linarith
  have hC0 : 0 ≤ C₀ := by linarith
  have hsℓ0 : 0 ≤ Real.sqrt ℓ := Real.sqrt_nonneg ℓ
  have hss : Real.sqrt ℓ * Real.sqrt ℓ = ℓ := Real.mul_self_sqrt hℓ0.le
  have hs1 : 1 ≤ Real.sqrt ℓ := by rw [Real.one_le_sqrt]; exact hℓ
  have hfg0 : 0 ≤ f * g := mul_nonneg hf (by linarith)
  have hfle : f ≤ ε * Real.sqrt ℓ := by
    have h := mul_le_mul_of_nonneg_left hg hf
    linarith
  have hlog : 1 + Real.log ℓ ≤ 3 * Real.sqrt ℓ := by
    have h := log_le_two_sqrt hℓ0
    linarith
  -- the global-descendant term
  have hD : b * f * (1 + Real.log ℓ) / ℓ ≤ 3 * ε * b := by
    rw [div_le_iff₀ hℓ0]
    have hlog0 : 0 ≤ 1 + Real.log ℓ := by
      have h := Real.log_nonneg hℓ
      linarith
    calc b * f * (1 + Real.log ℓ) ≤ b * (ε * Real.sqrt ℓ) * (3 * Real.sqrt ℓ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hfle hb.le) hlog hlog0
            (mul_nonneg hb.le (mul_nonneg hε.le hsℓ0))
      _ = 3 * ε * b * (Real.sqrt ℓ * Real.sqrt ℓ) := by ring
      _ = 3 * ε * b * ℓ := by rw [hss]
  -- the compressed terms
  have hsq : (f * g) ^ 2 ≤ ε ^ 2 * ℓ := by
    have h := mul_le_mul hfg hfg hfg0 (mul_nonneg hε.le hsℓ0)
    calc (f * g) ^ 2 = f * g * (f * g) := by ring
      _ ≤ ε * Real.sqrt ℓ * (ε * Real.sqrt ℓ) := h
      _ = ε ^ 2 * (Real.sqrt ℓ * Real.sqrt ℓ) := by ring
      _ = ε ^ 2 * ℓ := by rw [hss]
  have hAb : 0 ≤ A * b := mul_nonneg hA0.le hb.le
  have hT5 : A * b * (f * g) ^ 2 / ℓ ≤ A * ε ^ 2 * b := by
    rw [div_le_iff₀ hℓ0]
    have h := mul_le_mul_of_nonneg_left hsq hAb
    linarith
  have hsA : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA0.le
  have hS0 : 0 ≤ Real.sqrt A * ε * θ := mul_nonneg (mul_nonneg (Real.sqrt_nonneg A) hε.le) hθ0
  have hT4 : Real.sqrt (A * b * (f * g) ^ 2) ≤ Real.sqrt A * ε * θ * b := by
    have hin : A * b * (f * g) ^ 2 ≤ (Real.sqrt A * ε * θ * b) ^ 2 := by
      have h' := mul_le_mul_of_nonneg_left hsq hAb
      have h'' : A * b * (ε ^ 2 * ℓ) ≤ A * b * (ε ^ 2 * (θ ^ 2 * b)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hθ (sq_nonneg ε)) hAb
      calc A * b * (f * g) ^ 2 ≤ A * b * (ε ^ 2 * (θ ^ 2 * b)) := h'.trans h''
        _ = Real.sqrt A ^ 2 * (ε ^ 2 * θ ^ 2 * b ^ 2) := by rw [hsA]; ring
        _ = (Real.sqrt A * ε * θ * b) ^ 2 := by ring
    calc Real.sqrt (A * b * (f * g) ^ 2) ≤ Real.sqrt ((Real.sqrt A * ε * θ * b) ^ 2) :=
          Real.sqrt_le_sqrt hin
      _ = Real.sqrt A * ε * θ * b := Real.sqrt_sq (mul_nonneg hS0 hb.le)
  have hT3 : C₀ * (b / A) ≤ b / 100 := by
    rw [mul_div_assoc', div_le_div_iff₀ hA0 (by norm_num)]
    nlinarith
  have e1 : C₀ * (3 * ε * b) ≤ b / 100 := by
    have h := mul_le_mul_of_nonneg_right hε1 hb.le
    nlinarith
  have e2 : C₀ * (A * ε ^ 2 * b) ≤ b / 100 := by
    have h := mul_le_mul_of_nonneg_right hε2 hb.le
    nlinarith
  have e3 : C₀ * (Real.sqrt A * ε * θ * b) ≤ b / 100 := by
    have h := mul_le_mul_of_nonneg_right hε3 hb.le
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hD hC0, mul_le_mul_of_nonneg_left hT4 hC0,
    mul_le_mul_of_nonneg_left hT5 hC0]

/-- **Size bound at exponent two.** The price lower bound `p > b / 4` and the graph price
estimate with `m = A b (f g)²` force the visited wide graph to have more than `ε √ℓ / g · b²`
vertices, where `f = max 1 (S₀ / b²)`. With `ℓ = Θ(log n)`, `g = Θ(log log n)` and `b = Θ(n)`
this reads `S₀ = Ω(n² √(log n) / log log n)`. -/
theorem wide_graph_sqrt_log {S₀ C₀ A ε θ b ℓ g a p : ℝ} (hC₀ : 1 ≤ C₀) (hb : 0 < b)
    (hℓ : 1 ≤ ℓ) (hg : 1 ≤ g) (hε : 0 < ε) (hθ0 : 0 ≤ θ) (hθ : ℓ ≤ θ ^ 2 * b)
    (ha : 2 * a ≤ b / 100) (h1 : C₀ ≤ b / 100) (hAc : 100 * C₀ ≤ A)
    (hε1 : 300 * C₀ * ε ≤ 1) (hε2 : 100 * C₀ * A * ε ^ 2 ≤ 1)
    (hε3 : 100 * C₀ * (Real.sqrt A * ε * θ) ≤ 1) (hone : g ≤ ε * Real.sqrt ℓ)
    (hprice : b / 4 < p)
    (hgraph : GraphPriceBoundKappaTwo C₀ A b ℓ a (max 1 (S₀ / b ^ 2)) g p) :
    ε * Real.sqrt ℓ / g * b ^ 2 < S₀ := by
  by_contra hcon
  push Not at hcon
  have hb2 : 0 < b ^ 2 := by positivity
  have hg0 : 0 < g := by linarith
  have hfle : max 1 (S₀ / b ^ 2) ≤ ε * Real.sqrt ℓ / g :=
    max_le (by rw [le_div_iff₀ hg0, one_mul]; exact hone) (by rw [div_le_iff₀ hb2]; exact hcon)
  have hfg : max 1 (S₀ / b ^ 2) * g ≤ ε * Real.sqrt ℓ := by rwa [le_div_iff₀ hg0] at hfle
  have hlt := price_bound_lt_kappa_two hC₀ hb hℓ (le_trans zero_le_one (le_max_left _ _)) hg hε
    hfg hθ0 hθ ha h1 hAc hε1 hε2 hε3
  exact absurd (lt_of_lt_of_le hprice (hgraph.trans hlt.le)) (lt_irrefl _)

/-- The four `ε`/`A` coupling constraints of `wide_graph_sqrt_log` (`hAc`, `hε1`, `hε2`,
`hε3`) are jointly satisfiable: take `C₀ = 1`, `A = 100`, `ε = 1 / 1000` and `θ = 1`. The
remaining hypotheses `hone`, `hθ`, `h1` and `ha` are size conditions on `b`, `ℓ`, `g` and `a`
that hold for large `b` and `ℓ`; they are not checked by this lemma. -/
theorem closing_constants_consistent :
    100 * (1 : ℝ) ≤ 100 ∧ 300 * (1 : ℝ) * (1 / 1000) ≤ 1 ∧
      100 * (1 : ℝ) * 100 * (1 / 1000) ^ 2 ≤ 1 ∧
        100 * (1 : ℝ) * (Real.sqrt 100 * (1 / 1000) * 1) ≤ 1 := by
  have h : Real.sqrt 100 = 10 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [h]
  norm_num

/-- **Comparison of thresholds.** The exponent-two threshold `√ℓ / g` strictly exceeds the
exponent-three threshold `(ℓ / g²)^{1/3}` as soon as `g² < ℓ`. -/
theorem sqrt_log_beats_cube_root {ℓ g : ℝ} (hg : 0 < g) (hℓ : g ^ 2 < ℓ) :
    (ℓ / g ^ 2) ^ (1 / 3 : ℝ) < Real.sqrt ℓ / g := by
  have hg2 : 0 < g ^ 2 := by positivity
  have hx : 1 < ℓ / g ^ 2 := by rw [lt_div_iff₀ hg2]; linarith
  calc (ℓ / g ^ 2) ^ (1 / 3 : ℝ) < (ℓ / g ^ 2) ^ (1 / 2 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt hx (by norm_num)
    _ = Real.sqrt (ℓ / g ^ 2) := (Real.sqrt_eq_rpow _).symm
    _ = Real.sqrt ℓ / g := by
        rw [Real.sqrt_div (by linarith : (0 : ℝ) ≤ ℓ), Real.sqrt_sq hg.le]

end Closing

end RhoFloor.ResMod6SuperquadraticBounds
