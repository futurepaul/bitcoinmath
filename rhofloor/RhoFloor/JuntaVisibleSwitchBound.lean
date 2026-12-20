module

public import Mathlib

/-!
# The visible-switch obstruction for `k`-ary residuals

**Scope.** This file proves no proof-size lower bound. It does not separate `NP` from `coNP`, and
it does not bound Frege or `Res(MOD₆)` proofs. It studies the *representation test* of Seam 63S
Loop 2 (inequality (4) there, the `vis_switch` stop), which decides whether a replay argument for
dense pure Frege lines can read the inner parity chain of a routing locally.

**The test.** After a routing is fixed there is a cube of independent switch bits, indexed by `ι`.
The inner score of a prefix chain at stage `u ≤ T` is a parity whose coefficient vector on the
switch bits is `s u`. One append changes at most `d` coefficients. A switch has *dwell* `g` if for
either bit `b` its coefficient differs from `b` on at least `g` stages. A replay may fix `r` common
functions `Fn j` of arbitrary shape, restrict to an advice cell `C` holding at least a `2 ^ (-c)`
fraction of the cube, and must then write every stage parity on `C` as a combination of the common
functions plus a *local residual*.

Seam 63S proves `(|P| - 3 (r + c)) g ≤ T + 1` when every residual reads one switch bit. A function
of one bit is affine, so that case never leaves linear algebra.

**Results** (all kernel-checked here).

* `sparse_walk_dwell`: the coefficient-space inequality over any field, for residuals of weight
  `≤ k`, steps of width `≤ d` and a set `X` of ignored coordinates:
  `|P| g ≤ (|X| + (2k + d) dim W) g + k (T + 1)`.
* `junta_independent_card`: if linear forms `lin (s u)` agree on a set `C` with functions of the
  coordinates `K u`, and no nonempty subfamily has its summed form supported inside the union of
  its `K u`, then `2 ^ |M| |C| ≤ 2 ^ |ι|`. The cell and the functions are arbitrary. This replaces
  the kernel-dimension step of 63S, which needs affine residuals.
* `visible_switch`: residuals that are a `k₁`-sparse parity plus an **arbitrary** function of `k₂`
  switch bits, on an **arbitrary** cell, with `r` arbitrary common functions:
  `|P| g ≤ (3 k₂ + 2 k₁ + d) (r + c) g + (k₁ + k₂) (T + 1)`.
  `visible_switch_affine` and `visible_switch_junta` are the two pure cases, and `seam63S_eq4`
  recovers the 63S inequality with its constant `3`.
* `staircase_model`, `staircase_optimum`: for the staircase chain on `(2k + 1) m + k` switches,
  `m` common parities and `k`-sparse parity residuals suffice on the full cube
  (`full_cube_density` gives `c = 0`), and with dwell
  `g > (2k + 1) m + k` no cell, common family and `k`-sparse parity residuals with `r + c < m`
  exist. So for the staircase model at step width `d = 1` the value `r + c = m` is optimal; this
  is the sense in which the factor `2k + 1` is attained. No optimality statement is proved for
  other walks or for `d > 1`.

**Reading.** Residuals reading a bounded number `k` of switches do not pass the 63S prefix
family. By `visible_switch` with `k = k₁ + k₂` and `g > 0`,
`r + c ≥ (|P| - k (T + 1) / g) / (3k + d)`, so the rank plus advice
needed is still `Ω(a / k)` for `a = |P|` visible switches whenever `d = O(k)` and the dwell `g`
dominates `k (T + 1) / |P|` (for example `2 k (T + 1) ≤ |P| g`), also for nonlinear residual
tables and nonlinear advice. In the other direction the staircase shows that
this test stops constraining single-toggle chains once `(2k + 1) (r + c)` reaches the number of
switches.

**Open.** For arbitrary residual tables on arbitrary cells the constant proved here is `3k + d`.
The staircase gives `2k + 1` from below. Whether `2k + d` holds for every walk is not settled.
Nothing here treats erased switches, an adaptive game without a large common cell, or the pair
count of the replay.
-/

@[expose] public section

namespace RhoFloor.JuntaVisibleSwitchBound

open Finset Module

/-! ### Coefficient space -/

section Walk

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]

/-- Vectors that vanish off `S`. -/
def supported (F : Type*) [Field F] {ι : Type*} (S : Finset ι) : Submodule F (ι → F) where
  carrier := {v | ∀ i, i ∉ S → v i = 0}
  add_mem' := by
    intro a b ha hb i hi
    rw [Pi.add_apply, ha i hi, hb i hi, add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' := by
    intro c v hv i hi
    rw [Pi.smul_apply, hv i hi, smul_zero]

omit [Fintype ι] [DecidableEq ι] in
theorem supported_mono {S S' : Finset ι} (h : S ⊆ S') : supported F S ≤ supported F S' :=
  fun _ hv i hi => hv i fun hiS => hi (h hiS)

/-- Finitely many coordinates carry a family of sparse vectors of a subspace: at most `m` new
coordinates per dimension. -/
theorem exists_cover (W : Submodule F (ι → F)) {α : Type*} (δ : α → ι → F) (S : α → Finset ι)
    (X : Finset ι) {m : ℕ} (hW : ∀ a, δ a ∈ W) (hS : ∀ a, δ a ∈ supported F (X ∪ S a))
    (hm : ∀ a, (S a).card ≤ m) :
    ∃ U : Finset ι, U.card ≤ m * finrank F W ∧ ∀ a, δ a ∈ supported F (X ∪ U) := by
  have key : ∀ n : ℕ, ∀ U : Finset ι,
      finrank F W ≤ finrank F ↥(W ⊓ supported F (X ∪ U)) + n →
      ∃ U' : Finset ι, U'.card ≤ U.card + m * n ∧ ∀ a, δ a ∈ supported F (X ∪ U') := by
    intro n
    induction n with
    | zero =>
      intro U hU
      refine ⟨U, by omega, fun a => ?_⟩
      have heq : W ⊓ supported F (X ∪ U) = W :=
        Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
      have hmem : δ a ∈ W ⊓ supported F (X ∪ U) := by
        rw [heq]
        exact hW a
      exact hmem.2
    | succ n ih =>
      intro U hU
      by_cases hall : ∀ a, δ a ∈ supported F (X ∪ U)
      · exact ⟨U, Nat.le_add_right _ _, hall⟩
      · push Not at hall
        obtain ⟨a, ha⟩ := hall
        have hsub1 : X ∪ U ⊆ X ∪ (U ∪ S a) :=
          union_subset_union_right subset_union_left
        have hsub2 : X ∪ S a ⊆ X ∪ (U ∪ S a) :=
          union_subset_union_right subset_union_right
        have hlt : W ⊓ supported F (X ∪ U) < W ⊓ supported F (X ∪ (U ∪ S a)) := by
          refine lt_of_le_of_ne (inf_le_inf_left _ (supported_mono hsub1)) ?_
          intro heq
          have hmem : δ a ∈ W ⊓ supported F (X ∪ (U ∪ S a)) :=
            ⟨hW a, supported_mono hsub2 (hS a)⟩
          rw [← heq] at hmem
          exact ha hmem.2
        have hfr := Submodule.finrank_lt_finrank_of_lt hlt
        obtain ⟨U', hU', hcov⟩ := ih (U ∪ S a) (by omega)
        refine ⟨U', ?_, hcov⟩
        have h1 : (U ∪ S a).card ≤ U.card + m :=
          (card_union_le _ _).trans (Nat.add_le_add_left (hm a) _)
        have h2 : m * (n + 1) = m * n + m := by ring
        omega
  obtain ⟨U', hU', hcov⟩ := key (finrank F W) ∅ (Nat.le_add_left _ _)
  refine ⟨U', ?_, hcov⟩
  rw [card_empty, zero_add] at hU'
  exact hU'

/-- **Sparse walks need rank.** Stages `s 0, …, s T` change at most `d` coordinates per step.
Off the ignored set `X` every stage is within Hamming distance `k` of the subspace `W`. Every
coordinate of `P` differs from each constant on at least `g` stages. Then
`|P| g ≤ (|X| + (2k + d) dim W) g + k (T + 1)`. -/
theorem sparse_walk_dwell [DecidableEq F] {T k d g : ℕ} (W : Submodule F (ι → F))
    (X P : Finset ι) (s : ℕ → ι → F)
    (hstep : ∀ u < T, ∃ D : Finset ι, D.card ≤ d ∧ ∀ i, i ∉ D → s (u + 1) i = s u i)
    (hnear : ∀ u ≤ T, ∃ w ∈ W, ∃ E : Finset ι, E.card ≤ k ∧
      ∀ i, i ∉ X → i ∉ E → s u i = w i)
    (hdwell : ∀ β ∈ P, ∀ c : F, g ≤ ((range (T + 1)).filter fun u => s u β ≠ c).card) :
    P.card * g ≤ (X.card + (2 * k + d) * finrank F W) * g + k * (T + 1) := by
  have hstep' : ∀ u, ∃ D : Finset ι, D.card ≤ d ∧
      (u < T → ∀ i, i ∉ D → s (u + 1) i = s u i) := by
    intro u
    by_cases hu : u < T
    · obtain ⟨D, hD, h⟩ := hstep u hu
      exact ⟨D, hD, fun _ => h⟩
    · exact ⟨∅, Nat.zero_le _, fun h => absurd h hu⟩
  have hnear' : ∀ u, ∃ w ∈ W, ∃ E : Finset ι, E.card ≤ k ∧
      (u ≤ T → ∀ i, i ∉ X → i ∉ E → s u i = w i) := by
    intro u
    by_cases hu : u ≤ T
    · obtain ⟨w, hw, E, hE, h⟩ := hnear u hu
      exact ⟨w, hw, E, hE, fun _ => h⟩
    · exact ⟨0, W.zero_mem, ∅, Nat.zero_le _, fun h => absurd h hu⟩
  choose D hD hDs using hstep'
  choose w hw E hE hEs using hnear'
  have hcover : ∃ U : Finset ι, U.card ≤ (2 * k + d) * finrank F W ∧
      ∀ a : {u // u < T}, w (a.1 + 1) - w a.1 ∈ supported F (X ∪ U) := by
    refine exists_cover W (fun a : {u // u < T} => w (a.1 + 1) - w a.1)
      (fun a => D a.1 ∪ E a.1 ∪ E (a.1 + 1)) X (fun a => W.sub_mem (hw _) (hw _)) ?_ ?_
    · intro a i hi
      have hiX : i ∉ X := fun h => hi (mem_union_left _ h)
      have hiD : i ∉ D a.1 := fun h =>
        hi (mem_union_right _ (mem_union_left _ (mem_union_left _ h)))
      have hiE : i ∉ E a.1 := fun h =>
        hi (mem_union_right _ (mem_union_left _ (mem_union_right _ h)))
      have hiE' : i ∉ E (a.1 + 1) := fun h => hi (mem_union_right _ (mem_union_right _ h))
      have h1 := hEs (a.1 + 1) a.2 i hiX hiE'
      have h2 := hEs a.1 a.2.le i hiX hiE
      have h3 := hDs a.1 a.2 i hiD
      rw [Pi.sub_apply, ← h1, ← h2, h3, sub_self]
    · intro a
      have h1 := card_union_le (D a.1 ∪ E a.1) (E (a.1 + 1))
      have h2 := card_union_le (D a.1) (E a.1)
      have h3 := hD a.1
      have h4 := hE a.1
      have h5 := hE (a.1 + 1)
      omega
  obtain ⟨U, hU, hcov⟩ := hcover
  have hfix : ∀ u, u ≤ T → w u - w 0 ∈ supported F (X ∪ U) := by
    intro u
    induction u with
    | zero =>
      intro _
      rw [sub_self]
      exact Submodule.zero_mem _
    | succ u ih =>
      intro hu
      have h1 := ih (Nat.le_of_succ_le hu)
      have h2 := hcov ⟨u, Nat.lt_of_succ_le hu⟩
      have h3 : w (u + 1) - w 0 = (w (u + 1) - w u) + (w u - w 0) := by abel
      rw [h3]
      exact Submodule.add_mem _ h2 h1
  have hcount : (P \ (X ∪ U)).card * g ≤ k * (T + 1) := by
    calc (P \ (X ∪ U)).card * g = ∑ _β ∈ P \ (X ∪ U), g := by
          rw [sum_const, smul_eq_mul]
      _ ≤ ∑ β ∈ P \ (X ∪ U), ((range (T + 1)).filter fun u => β ∈ E u).card := by
          refine sum_le_sum fun β hβ => ?_
          rw [mem_sdiff] at hβ
          refine (hdwell β hβ.1 (w 0 β)).trans (card_le_card ?_)
          intro u hu
          rw [mem_filter] at hu ⊢
          refine ⟨hu.1, ?_⟩
          by_contra hβE
          have huT : u ≤ T := Nat.lt_succ_iff.mp (mem_range.mp hu.1)
          have hβX : β ∉ X := fun h => hβ.2 (mem_union_left _ h)
          have h1 := hEs u huT β hβX hβE
          have h2 := hfix u huT β hβ.2
          rw [Pi.sub_apply, sub_eq_zero] at h2
          exact hu.2 (h1.trans h2)
      _ = ∑ u ∈ range (T + 1), ((P \ (X ∪ U)).filter fun β => β ∈ E u).card := by
          simp only [card_filter]
          exact sum_comm
      _ ≤ ∑ _u ∈ range (T + 1), k := by
          refine sum_le_sum fun u _ => ?_
          exact (card_le_card fun β hβ => (mem_filter.mp hβ).2).trans (hE u)
      _ = k * (T + 1) := by
          rw [sum_const, card_range, smul_eq_mul, mul_comm]
  have hP : P.card ≤ (P \ (X ∪ U)).card + (X.card + U.card) := by
    have h1 : P ⊆ (P \ (X ∪ U)) ∪ (X ∪ U) := by
      intro β hβ
      by_cases h : β ∈ X ∪ U
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hβ, h⟩)
    have h2 := card_le_card h1
    have h3 := card_union_le (P \ (X ∪ U)) (X ∪ U)
    have h4 := card_union_le X U
    omega
  have h1 : P.card * g ≤ ((P \ (X ∪ U)).card + (X.card + U.card)) * g :=
    Nat.mul_le_mul_right g hP
  have h2 : (X.card + U.card) * g ≤ (X.card + (2 * k + d) * finrank F W) * g :=
    Nat.mul_le_mul_right g (Nat.add_le_add_left hU _)
  have h3 : ((P \ (X ∪ U)).card + (X.card + U.card)) * g
      = (P \ (X ∪ U)).card * g + (X.card + U.card) * g := by ring
  omega

end Walk

/-! ### Linear forms on the switch cube -/

section Cube

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The parity with coefficient vector `s`. -/
def lin (s x : ι → ZMod 2) : ZMod 2 := ∑ i, s i * x i

/-- `G` reads only the coordinates in `K`. -/
def DependsOnly (K : Finset ι) (G : (ι → ZMod 2) → ZMod 2) : Prop :=
  ∀ x y, (∀ i ∈ K, x i = y i) → G x = G y

/-- The sign `(-1) ^ a`. -/
def sgn (a : ZMod 2) : ℤ := if a = 0 then 1 else -1

theorem sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  revert a b
  decide

theorem sgn_add_one (a : ZMod 2) : sgn (a + 1) = -sgn a := by
  revert a
  decide

theorem one_add_sgn_nonneg (a : ZMod 2) : 0 ≤ 1 + sgn a := by
  revert a
  decide

theorem sgn_sum {α : Type*} (Q : Finset α) (f : α → ZMod 2) :
    sgn (∑ u ∈ Q, f u) = ∏ u ∈ Q, sgn (f u) := by
  classical
  induction Q using Finset.induction_on with
  | empty => rfl
  | insert a Q ha ih => rw [sum_insert ha, prod_insert ha, sgn_add, ih]

omit [DecidableEq ι] in
theorem lin_add (s t x : ι → ZMod 2) : lin (s + t) x = lin s x + lin t x := by
  simp only [lin, Pi.add_apply, add_mul, sum_add_distrib]

omit [DecidableEq ι] in
theorem lin_zero (x : ι → ZMod 2) : lin 0 x = 0 := by
  simp only [lin, Pi.zero_apply, zero_mul, sum_const_zero]

omit [DecidableEq ι] in
theorem lin_sum {α : Type*} (Q : Finset α) (s : α → ι → ZMod 2) (x : ι → ZMod 2) :
    lin (∑ u ∈ Q, s u) x = ∑ u ∈ Q, lin (s u) x := by
  simp only [lin, Finset.sum_apply, sum_mul]
  exact sum_comm

theorem lin_single (β : ι) (γ : ZMod 2) (x : ι → ZMod 2) : lin (Pi.single β γ) x = γ * x β := by
  unfold lin
  rw [sum_eq_single β]
  · rw [Pi.single_eq_same]
  · intro i _ hi
    rw [Pi.single_eq_of_ne hi, zero_mul]
  · intro h
    exact absurd (mem_univ β) h

theorem lin_flip (s x : ι → ZMod 2) (β : ι) : lin s (x + Pi.single β 1) = lin s x + s β := by
  have h : ∑ i, s i * (Pi.single β (1 : ZMod 2) : ι → ZMod 2) i = s β := by
    rw [sum_eq_single β]
    · rw [Pi.single_eq_same, mul_one]
    · intro i _ hi
      rw [Pi.single_eq_of_ne hi, mul_zero]
    · intro h
      exact absurd (mem_univ β) h
  simp only [lin, Pi.add_apply, mul_add, sum_add_distrib]
  rw [h]

/-- The summed form of the family `Q` lives inside the union of its junta supports. -/
def Absorbed {α : Type*} (s : α → ι → ZMod 2) (K : α → Finset ι) (Q : Finset α) : Prop :=
  ∀ β, (∑ u ∈ Q, s u) β ≠ 0 → ∃ u ∈ Q, β ∈ K u

/-- No nonempty subfamily of `M` is absorbed. -/
def Independent {α : Type*} (s : α → ι → ZMod 2) (K : α → Finset ι) (M : Finset α) : Prop :=
  ∀ Q, Q ⊆ M → Q.Nonempty → ¬ Absorbed s K Q

/-- **Junta count.** If each parity `lin (s u)`, `u ∈ M`, agrees on `C` with a function of the
coordinates `K u`, and `M` is independent, then `C` has density at most `2 ^ (-|M|)`. Neither `C`
nor the functions `G u` are assumed affine. -/
theorem junta_independent_card {α : Type*} (M : Finset α) (s : α → ι → ZMod 2)
    (K : α → Finset ι) (G : α → (ι → ZMod 2) → ZMod 2)
    (hG : ∀ u ∈ M, DependsOnly (K u) (G u)) (C : Finset (ι → ZMod 2))
    (hC : ∀ x ∈ C, ∀ u ∈ M, lin (s u) x = G u x) (hind : Independent s K M) :
    2 ^ M.card * C.card ≤ 2 ^ Fintype.card ι := by
  classical
  have hvanish : ∀ Q, Q ⊆ M → Q.Nonempty →
      ∑ x : ι → ZMod 2, ∏ u ∈ Q, sgn (lin (s u) x + G u x) = 0 := by
    intro Q hQ hne
    have hna := hind Q hQ hne
    unfold Absorbed at hna
    push Not at hna
    obtain ⟨β, hβ, hK⟩ := hna
    have hβ1 : (∑ u ∈ Q, s u) β = 1 := by
      have h01 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
      exact h01 _ hβ
    have hflip : ∀ x : ι → ZMod 2,
        ∏ u ∈ Q, sgn (lin (s u) (x + Pi.single β 1) + G u (x + Pi.single β 1))
          = -∏ u ∈ Q, sgn (lin (s u) x + G u x) := by
      intro x
      rw [← sgn_sum, ← sgn_sum]
      have hG' : ∀ u ∈ Q, G u (x + Pi.single β 1) = G u x := by
        intro u hu
        refine hG u (hQ hu) _ _ fun i hi => ?_
        have hne' : i ≠ β := fun h => hK u hu (h ▸ hi)
        rw [Pi.add_apply, Pi.single_eq_of_ne hne', add_zero]
      have hsum : ∑ u ∈ Q, (lin (s u) (x + Pi.single β 1) + G u (x + Pi.single β 1))
          = ∑ u ∈ Q, (lin (s u) x + G u x) + 1 := by
        rw [sum_add_distrib, sum_add_distrib, sum_congr rfl hG', ← lin_sum, ← lin_sum,
          lin_flip, hβ1]
        ring
      rw [hsum, sgn_add_one]
    have h := Equiv.sum_comp (Equiv.addRight (Pi.single β (1 : ZMod 2) : ι → ZMod 2))
      (fun x => ∏ u ∈ Q, sgn (lin (s u) x + G u x))
    simp only [Equiv.coe_addRight, hflip, sum_neg_distrib] at h
    linarith
  have htotal : ∑ x : ι → ZMod 2, ∏ u ∈ M, (1 + sgn (lin (s u) x + G u x))
      = (2 : ℤ) ^ Fintype.card ι := by
    simp_rw [prod_one_add]
    rw [sum_comm, sum_eq_single_of_mem ∅ (empty_mem_powerset M)]
    · simp only [prod_empty, sum_const, card_univ, nsmul_eq_mul, mul_one]
      rw [Fintype.card_fun, ZMod.card]
      norm_num
    · intro Q hQ hne
      exact hvanish Q (mem_powerset.mp hQ) (nonempty_iff_ne_empty.mpr hne)
  have hlow : (2 : ℤ) ^ M.card * (C.card : ℤ)
      ≤ ∑ x : ι → ZMod 2, ∏ u ∈ M, (1 + sgn (lin (s u) x + G u x)) := by
    calc (2 : ℤ) ^ M.card * (C.card : ℤ) = ∑ _x ∈ C, (2 : ℤ) ^ M.card := by
          rw [sum_const, nsmul_eq_mul, mul_comm]
      _ = ∑ x ∈ C, ∏ u ∈ M, (1 + sgn (lin (s u) x + G u x)) := by
          refine sum_congr rfl fun x hx => ?_
          rw [← prod_const]
          refine prod_congr rfl fun u hu => ?_
          have hdouble : ∀ a : ZMod 2, sgn (a + a) = 1 := by decide
          rw [hC x hx u hu, hdouble]
          norm_num
      _ ≤ ∑ x : ι → ZMod 2, ∏ u ∈ M, (1 + sgn (lin (s u) x + G u x)) :=
          sum_le_univ_sum_of_nonneg fun x => prod_nonneg fun u _ => one_add_sgn_nonneg _
  rw [htotal] at hlow
  exact_mod_cast hlow

/-- With `r` common functions and a cell of density `≥ 2 ^ (-c)` an independent family has at
most `r + c` members. -/
theorem independent_card_le {α : Type*} {r c : ℕ} (M : Finset α) (t : α → ι → ZMod 2)
    (K : α → Finset ι) (G : α → (ι → ZMod 2) → ZMod 2) (a : α → Fin r → ZMod 2)
    (Fn : Fin r → (ι → ZMod 2) → ZMod 2) (C : Finset (ι → ZMod 2))
    (hCard : 2 ^ Fintype.card ι ≤ 2 ^ c * C.card)
    (hG : ∀ u ∈ M, DependsOnly (K u) (G u))
    (hC : ∀ u ∈ M, ∀ x ∈ C, lin (t u) x = ∑ j, a u j * Fn j x + G u x)
    (hind : Independent t K M) : M.card ≤ r + c := by
  have hfib : ∀ y : Fin r → ZMod 2,
      2 ^ M.card * (C.filter fun x => (fun j => Fn j x) = y).card ≤ 2 ^ Fintype.card ι := by
    intro y
    refine junta_independent_card M t K (fun u x => ∑ j, a u j * y j + G u x) ?_ _ ?_ hind
    · intro u hu x x' hxx'
      show ∑ j, a u j * y j + G u x = ∑ j, a u j * y j + G u x'
      rw [hG u hu x x' hxx']
    · intro x hx u hu
      rw [mem_filter] at hx
      have hy : ∀ j, Fn j x = y j := fun j => congrFun hx.2 j
      show lin (t u) x = ∑ j, a u j * y j + G u x
      rw [hC u hu x hx.1]
      simp only [hy]
  have hsum : C.card = ∑ y : Fin r → ZMod 2, (C.filter fun x => (fun j => Fn j x) = y).card :=
    card_eq_sum_card_fiberwise fun x _ => mem_coe.mpr (mem_univ _)
  have h1 : 2 ^ M.card * C.card ≤ 2 ^ r * 2 ^ Fintype.card ι := by
    rw [hsum, mul_sum]
    calc ∑ y : Fin r → ZMod 2, 2 ^ M.card * (C.filter fun x => (fun j => Fn j x) = y).card
        ≤ ∑ _y : Fin r → ZMod 2, 2 ^ Fintype.card ι := sum_le_sum fun y _ => hfib y
      _ = 2 ^ r * 2 ^ Fintype.card ι := by
          rw [sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, smul_eq_mul]
  have h2 : 2 ^ M.card * 2 ^ Fintype.card ι ≤ 2 ^ (r + c) * 2 ^ Fintype.card ι := by
    calc 2 ^ M.card * 2 ^ Fintype.card ι ≤ 2 ^ M.card * (2 ^ c * C.card) :=
          Nat.mul_le_mul_left _ hCard
      _ = 2 ^ c * (2 ^ M.card * C.card) := by ring
      _ ≤ 2 ^ c * (2 ^ r * 2 ^ Fintype.card ι) := Nat.mul_le_mul_left _ h1
      _ = 2 ^ (r + c) * 2 ^ Fintype.card ι := by ring
  have h3 : 2 ^ M.card ≤ 2 ^ (r + c) := Nat.le_of_mul_le_mul_right h2 (by positivity)
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h3

/-- **Visible switches with `k`-ary residuals.** On a cell `C` of density at least `2 ^ (-c)`,
with `r` common functions `Fn j`, suppose every stage parity `lin (s u)` equals a combination of
the common functions plus a residual. The residual is a parity on at most `k₁` switches (the
difference `s u - t`) plus an arbitrary function `G` of at most `k₂` switches. Then
`|P| g ≤ (3 k₂ + 2 k₁ + d) (r + c) g + (k₁ + k₂) (T + 1)`. -/
theorem visible_switch {T k₁ k₂ d g r c : ℕ} (P : Finset ι) (s : ℕ → ι → ZMod 2)
    (C : Finset (ι → ZMod 2)) (hCard : 2 ^ Fintype.card ι ≤ 2 ^ c * C.card)
    (Fn : Fin r → (ι → ZMod 2) → ZMod 2)
    (hstep : ∀ u < T, ∃ D : Finset ι, D.card ≤ d ∧ ∀ i, i ∉ D → s (u + 1) i = s u i)
    (hrep : ∀ u ≤ T, ∃ (t : ι → ZMod 2) (A K : Finset ι) (G : (ι → ZMod 2) → ZMod 2)
      (a : Fin r → ZMod 2), A.card ≤ k₁ ∧ K.card ≤ k₂ ∧ (∀ i, i ∉ A → s u i = t i) ∧
        DependsOnly K G ∧ ∀ x ∈ C, lin t x = ∑ j, a j * Fn j x + G x)
    (hdwell : ∀ β ∈ P, ∀ b : ZMod 2, g ≤ ((range (T + 1)).filter fun u => s u β ≠ b).card) :
    P.card * g ≤ ((3 * k₂ + 2 * k₁ + d) * (r + c)) * g + (k₁ + k₂) * (T + 1) := by
  classical
  have hrep' : ∀ u, ∃ (t : ι → ZMod 2) (A K : Finset ι) (G : (ι → ZMod 2) → ZMod 2)
      (a : Fin r → ZMod 2), A.card ≤ k₁ ∧ K.card ≤ k₂ ∧ DependsOnly K G ∧
        (u ≤ T → (∀ i, i ∉ A → s u i = t i) ∧ ∀ x ∈ C, lin t x = ∑ j, a j * Fn j x + G x) := by
    intro u
    by_cases hu : u ≤ T
    · obtain ⟨t, A, K, G, a, hA, hK, hs, hG, hx⟩ := hrep u hu
      exact ⟨t, A, K, G, a, hA, hK, hG, fun _ => ⟨hs, hx⟩⟩
    · exact ⟨0, ∅, ∅, fun _ => 0, 0, Nat.zero_le _, Nat.zero_le _, fun _ _ _ => rfl,
        fun h => absurd h hu⟩
  choose t A K G a hA hK hG hrest using hrep'
  obtain ⟨M, hM, hmax⟩ := exists_max_image
    ((range (T + 1)).powerset.filter (Independent t K)) card
    ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, fun Q hQ hne =>
      absurd (subset_empty.mp hQ ▸ hne) Finset.not_nonempty_empty⟩⟩
  rw [mem_filter, mem_powerset] at hM
  obtain ⟨hMsub, hMind⟩ := hM
  have hMT : ∀ u ∈ M, u ≤ T := fun u hu => Nat.lt_succ_iff.mp (mem_range.mp (hMsub hu))
  have hMcard : M.card ≤ r + c :=
    independent_card_le M t K G a Fn C hCard (fun u _ => hG u)
      (fun u hu => (hrest u (hMT u hu)).2) hMind
  have hspan : ∀ v ∈ M, t v ∈ Submodule.span (ZMod 2) ((M.image t : Finset (ι → ZMod 2)) :
      Set (ι → ZMod 2)) := fun v hv =>
    Submodule.subset_span (mem_coe.mpr (mem_image_of_mem t hv))
  have hmain := sparse_walk_dwell (T := T) (k := k₁ + k₂) (d := d) (g := g)
    (Submodule.span (ZMod 2) ((M.image t : Finset (ι → ZMod 2)) : Set (ι → ZMod 2)))
    (M.biUnion K) P s hstep ?_ hdwell
  · have hX : (M.biUnion K).card ≤ M.card * k₂ := card_biUnion_le_card_mul M K k₂ fun u _ => hK u
    have hfr : finrank (ZMod 2)
        (Submodule.span (ZMod 2) ((M.image t : Finset (ι → ZMod 2)) : Set (ι → ZMod 2)))
        ≤ M.card := (finrank_span_finset_le_card (M.image t)).trans card_image_le
    have h1 : (M.biUnion K).card ≤ (r + c) * k₂ := hX.trans (Nat.mul_le_mul_right _ hMcard)
    have h2 : (2 * (k₁ + k₂) + d) * finrank (ZMod 2)
        (Submodule.span (ZMod 2) ((M.image t : Finset (ι → ZMod 2)) : Set (ι → ZMod 2)))
        ≤ (2 * (k₁ + k₂) + d) * (r + c) := Nat.mul_le_mul_left _ (hfr.trans hMcard)
    have h3 : (r + c) * k₂ + (2 * (k₁ + k₂) + d) * (r + c)
        = (3 * k₂ + 2 * k₁ + d) * (r + c) := by ring
    have h4 := Nat.mul_le_mul_right g (Nat.add_le_add h1 h2)
    rw [h3] at h4
    omega
  · intro u hu
    by_cases huM : u ∈ M
    · exact ⟨t u, hspan u huM, A u, (hA u).trans (Nat.le_add_right _ _),
        fun i _ hiA => (hrest u hu).1 i hiA⟩
    · have hnot : ¬ Independent t K (insert u M) := by
        intro hind
        have hmem : insert u M ∈ (range (T + 1)).powerset.filter (Independent t K) :=
          mem_filter.mpr ⟨mem_powerset.mpr
            (insert_subset (mem_range.mpr (Nat.lt_succ_of_le hu)) hMsub), hind⟩
        have hle := hmax _ hmem
        rw [card_insert_of_notMem huM] at hle
        omega
      unfold Independent at hnot
      push Not at hnot
      obtain ⟨Q, hQsub, hQne, hQabs⟩ := hnot
      have huQ : u ∈ Q := by
        by_contra h
        refine hMind Q (fun v hv => ?_) hQne hQabs
        exact (mem_insert.mp (hQsub hv)).resolve_left fun e => h (e ▸ hv)
      refine ⟨∑ v ∈ Q.erase u, t v, ?_, A u ∪ K u, ?_, ?_⟩
      · refine Submodule.sum_mem _ fun v hv => hspan v ?_
        exact (mem_insert.mp (hQsub (mem_of_mem_erase hv))).resolve_left (ne_of_mem_erase hv)
      · exact (card_union_le _ _).trans (Nat.add_le_add (hA u) (hK u))
      · intro i hiX hiE
        rw [mem_union, not_or] at hiE
        rw [(hrest u hu).1 i hiE.1]
        have hzero : (∑ v ∈ Q, t v) i = 0 := by
          by_contra hne
          obtain ⟨v, hvQ, hiv⟩ := hQabs i hne
          by_cases hvu : v = u
          · exact hiE.2 (hvu ▸ hiv)
          · have hvM : v ∈ M := (mem_insert.mp (hQsub hvQ)).resolve_left hvu
            exact hiX (mem_biUnion.mpr ⟨v, hvM, hiv⟩)
        rw [← add_sum_erase Q t huQ, Pi.add_apply] at hzero
        have hchar : ∀ p q : ZMod 2, p + q = 0 → p = q := by decide
        exact hchar _ _ hzero

/-- The full cube is a cell with `c = 0`. -/
theorem full_cube_density :
    2 ^ Fintype.card ι ≤ 2 ^ 0 * (univ : Finset (ι → ZMod 2)).card := by
  rw [card_univ, Fintype.card_fun, ZMod.card, pow_zero, one_mul]

/-- Parity residuals on at most `k` switches: the constant is `2k + d`. -/
theorem visible_switch_affine {T k d g r c : ℕ} (P : Finset ι) (s : ℕ → ι → ZMod 2)
    (C : Finset (ι → ZMod 2)) (hCard : 2 ^ Fintype.card ι ≤ 2 ^ c * C.card)
    (Fn : Fin r → (ι → ZMod 2) → ZMod 2)
    (hstep : ∀ u < T, ∃ D : Finset ι, D.card ≤ d ∧ ∀ i, i ∉ D → s (u + 1) i = s u i)
    (hrep : ∀ u ≤ T, ∃ (t : ι → ZMod 2) (A : Finset ι) (a : Fin r → ZMod 2) (κ : ZMod 2),
      A.card ≤ k ∧ (∀ i, i ∉ A → s u i = t i) ∧ ∀ x ∈ C, lin t x = ∑ j, a j * Fn j x + κ)
    (hdwell : ∀ β ∈ P, ∀ b : ZMod 2, g ≤ ((range (T + 1)).filter fun u => s u β ≠ b).card) :
    P.card * g ≤ ((2 * k + d) * (r + c)) * g + k * (T + 1) := by
  have h := visible_switch (k₁ := k) (k₂ := 0) P s C hCard Fn hstep (fun u hu => by
    obtain ⟨t, A, a, κ, hA, hs, hx⟩ := hrep u hu
    exact ⟨t, A, ∅, fun _ => κ, a, hA, Nat.zero_le _, hs, fun _ _ _ => rfl, hx⟩) hdwell
  have e1 : 3 * 0 + 2 * k + d = 2 * k + d := by ring
  have e2 : k + 0 = k := rfl
  rw [e1, e2] at h
  exact h

/-- Arbitrary residual tables on at most `k` switches: the constant is at most `3k + d`. -/
theorem visible_switch_junta {T k d g r c : ℕ} (P : Finset ι) (s : ℕ → ι → ZMod 2)
    (C : Finset (ι → ZMod 2)) (hCard : 2 ^ Fintype.card ι ≤ 2 ^ c * C.card)
    (Fn : Fin r → (ι → ZMod 2) → ZMod 2)
    (hstep : ∀ u < T, ∃ D : Finset ι, D.card ≤ d ∧ ∀ i, i ∉ D → s (u + 1) i = s u i)
    (hrep : ∀ u ≤ T, ∃ (K : Finset ι) (G : (ι → ZMod 2) → ZMod 2) (a : Fin r → ZMod 2),
      K.card ≤ k ∧ DependsOnly K G ∧ ∀ x ∈ C, lin (s u) x = ∑ j, a j * Fn j x + G x)
    (hdwell : ∀ β ∈ P, ∀ b : ZMod 2, g ≤ ((range (T + 1)).filter fun u => s u β ≠ b).card) :
    P.card * g ≤ ((3 * k + d) * (r + c)) * g + k * (T + 1) := by
  have h := visible_switch (k₁ := 0) (k₂ := k) P s C hCard Fn hstep (fun u hu => by
    obtain ⟨K, G, a, hK, hG, hx⟩ := hrep u hu
    exact ⟨s u, ∅, K, G, a, Nat.zero_le _, hK, fun _ _ => rfl, hG, hx⟩) hdwell
  have e1 : 3 * k + 2 * 0 + d = 3 * k + d := by ring
  have e2 : 0 + k = k := Nat.zero_add k
  rw [e1, e2] at h
  exact h

omit [Fintype ι] in
/-- A function of one switch bit is a parity plus a constant. -/
theorem unary_affine {β : ι} {G : (ι → ZMod 2) → ZMod 2} (hG : DependsOnly {β} G)
    (x : ι → ZMod 2) : G x = G 0 + (G (Pi.single β 1) + G 0) * x β := by
  have hcases : x β = 0 ∨ x β = 1 := by
    have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    exact h01 _
  have hid : ∀ p q : ZMod 2, q = p + (q + p) * 1 := by decide
  rcases hcases with h | h
  · rw [h, mul_zero, add_zero]
    refine hG x 0 fun i hi => ?_
    rw [mem_singleton.mp hi, h, Pi.zero_apply]
  · rw [h, ← hid]
    refine hG x _ fun i hi => ?_
    rw [mem_singleton.mp hi, h, Pi.single_eq_same]

/-- **Seam 63S, inequality (4).** Unit steps, residuals reading one switch bit, arbitrary common
functions and an arbitrary advice cell: `|P| g ≤ 3 (r + c) g + (T + 1)`. -/
theorem seam63S_eq4 {T g r c : ℕ} (P : Finset ι) (s : ℕ → ι → ZMod 2)
    (C : Finset (ι → ZMod 2)) (hCard : 2 ^ Fintype.card ι ≤ 2 ^ c * C.card)
    (Fn : Fin r → (ι → ZMod 2) → ZMod 2)
    (hstep : ∀ u < T, ∃ D : Finset ι, D.card ≤ 1 ∧ ∀ i, i ∉ D → s (u + 1) i = s u i)
    (hrep : ∀ u ≤ T, ∃ (β : ι) (G : (ι → ZMod 2) → ZMod 2) (a : Fin r → ZMod 2),
      DependsOnly {β} G ∧ ∀ x ∈ C, lin (s u) x = ∑ j, a j * Fn j x + G x)
    (hdwell : ∀ β ∈ P, ∀ b : ZMod 2, g ≤ ((range (T + 1)).filter fun u => s u β ≠ b).card) :
    P.card * g ≤ (3 * (r + c)) * g + (T + 1) := by
  have h := visible_switch_affine (k := 1) P s C hCard Fn hstep (fun u hu => by
    obtain ⟨β, G, a, hG, hx⟩ := hrep u hu
    refine ⟨s u + Pi.single β (G (Pi.single β 1) + G 0), {β}, a, G 0,
      (card_singleton β).le, fun i hi => ?_, fun x hxC => ?_⟩
    · have hne : i ≠ β := fun e => hi (mem_singleton.mpr e)
      rw [Pi.add_apply, Pi.single_eq_of_ne hne, add_zero]
    · have hcancel : ∀ p q w : ZMod 2, w + (p + q) + q = w + p := by decide
      rw [lin_add, lin_single, hx x hxC, unary_affine hG x, hcancel]) hdwell
  have e1 : 2 * 1 + 1 = 3 := rfl
  rw [e1, one_mul] at h
  exact h

end Cube

/-! ### The staircase: the constant `2k + 1` is exact -/

section Staircase

/-- Indicator of the first `j` coordinates. -/
def pre (n j : ℕ) : Fin n → ZMod 2 := fun i => if i.val < j then 1 else 0

/-- The padded staircase: `g` idle stages, then one new coordinate per stage. -/
def stair (n g u : ℕ) : Fin n → ZMod 2 := pre n (u - g)

theorem pre_eq_of_not_between {n a b : ℕ} (hab : a ≤ b) {i : Fin n}
    (hi : ¬ (a ≤ i.val ∧ i.val < b)) : pre n a i = pre n b i := by
  unfold pre
  split_ifs with h1 h2 h2
  · rfl
  · exfalso
    omega
  · exfalso
    omega
  · rfl

theorem card_between_le (n a b : ℕ) :
    (univ.filter fun i : Fin n => a ≤ i.val ∧ i.val < b).card ≤ b - a := by
  have h := card_le_card_of_injOn (s := univ.filter fun i : Fin n => a ≤ i.val ∧ i.val < b)
    (t := Finset.Ico a b) (fun i : Fin n => i.val)
    (fun i hi => by
      have hi' := (mem_filter.mp (mem_coe.mp hi)).2
      exact mem_coe.mpr (Finset.mem_Ico.mpr hi'))
    (fun i _ j _ hij => Fin.ext hij)
  rw [Nat.card_Ico] at h
  exact h

/-- Every prefix is within distance `k` of zero or of a checkpoint prefix. -/
theorem pre_near (n k m j : ℕ) (hn : n = (2 * k + 1) * m + k) :
    (∃ E : Finset (Fin n), E.card ≤ k ∧ ∀ i, i ∉ E → pre n j i = 0) ∨
    (∃ q : Fin m, ∃ E : Finset (Fin n), E.card ≤ k ∧
      ∀ i, i ∉ E → pre n j i = pre n ((2 * k + 1) * (q.val + 1)) i) := by
  wlog hj : j ≤ n generalizing j
  · have hpre : ∀ i : Fin n, pre n j i = pre n n i := by
      intro i
      have h1 : i.val < j := by
        have := i.isLt
        omega
      unfold pre
      rw [ite_eq_left h1, ite_eq_left i.isLt]
    rcases this n le_rfl with ⟨E, hE, h⟩ | ⟨q, E, hE, h⟩
    · exact Or.inl ⟨E, hE, fun i hi => (hpre i).trans (h i hi)⟩
    · exact Or.inr ⟨q, E, hE, fun i hi => (hpre i).trans (h i hi)⟩
  by_cases hk : j ≤ k
  · left
    refine ⟨univ.filter fun i : Fin n => 0 ≤ i.val ∧ i.val < j,
      (card_between_le n 0 j).trans (by omega), fun i hi => ?_⟩
    have hi' : ¬ (0 ≤ i.val ∧ i.val < j) := fun h => hi (mem_filter.mpr ⟨mem_univ _, h⟩)
    rw [← pre_eq_of_not_between (Nat.zero_le j) hi']
    unfold pre
    rw [ite_eq_right (Nat.not_lt_zero _)]
  · right
    have hppos : 0 < 2 * k + 1 := by omega
    have hdm := Nat.div_add_mod (j + k) (2 * k + 1)
    have hmod := Nat.mod_lt (j + k) hppos
    have ht1 : 0 < (j + k) / (2 * k + 1) := Nat.div_pos (by omega) hppos
    have htm : (j + k) / (2 * k + 1) < m + 1 := by
      apply Nat.div_lt_of_lt_mul
      have h1 : (2 * k + 1) * (m + 1) = (2 * k + 1) * m + (2 * k + 1) := by ring
      omega
    have hcc : (2 * k + 1) * ((j + k) / (2 * k + 1) - 1 + 1)
        = (2 * k + 1) * ((j + k) / (2 * k + 1)) := by
      rw [Nat.sub_add_cancel ht1]
    refine ⟨⟨(j + k) / (2 * k + 1) - 1, by omega⟩, ?_⟩
    show ∃ E : Finset (Fin n), E.card ≤ k ∧
      ∀ i, i ∉ E → pre n j i = pre n ((2 * k + 1) * ((j + k) / (2 * k + 1) - 1 + 1)) i
    rw [hcc]
    rcases le_total j ((2 * k + 1) * ((j + k) / (2 * k + 1))) with hjc | hcj
    · refine ⟨univ.filter fun i : Fin n =>
          j ≤ i.val ∧ i.val < (2 * k + 1) * ((j + k) / (2 * k + 1)),
        (card_between_le n _ _).trans (by omega), fun i hi => ?_⟩
      exact pre_eq_of_not_between hjc fun h => hi (mem_filter.mpr ⟨mem_univ _, h⟩)
    · refine ⟨univ.filter fun i : Fin n =>
          (2 * k + 1) * ((j + k) / (2 * k + 1)) ≤ i.val ∧ i.val < j,
        (card_between_le n _ _).trans (by omega), fun i hi => ?_⟩
      exact (pre_eq_of_not_between hcj fun h => hi (mem_filter.mpr ⟨mem_univ _, h⟩)).symm

theorem stair_step (n g u : ℕ) :
    ∃ D : Finset (Fin n), D.card ≤ 1 ∧ ∀ i, i ∉ D → stair n g (u + 1) i = stair n g u i := by
  refine ⟨univ.filter fun i : Fin n => i.val = u - g, ?_, fun i hi => ?_⟩
  · rw [card_le_one]
    intro a ha b hb
    exact Fin.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  · have hi' : i.val ≠ u - g := fun h => hi (mem_filter.mpr ⟨mem_univ _, h⟩)
    unfold stair pre
    split_ifs with h1 h2 h2
    · rfl
    · exfalso
      omega
    · exfalso
      omega
    · rfl

theorem stair_dwell (n g : ℕ) (β : Fin n) (b : ZMod 2) :
    g ≤ ((range (n + 2 * g + 1)).filter fun u => stair n g u β ≠ b).card := by
  have hb : b = 0 ∨ b = 1 := by
    have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    exact h01 b
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases hb with rfl | rfl
  · have hsub : Finset.Ico (n + g + 1) (n + 2 * g + 1)
        ⊆ (range (n + 2 * g + 1)).filter fun u => stair n g u β ≠ 0 := by
      intro u hu
      rw [Finset.mem_Ico] at hu
      rw [mem_filter, mem_range]
      refine ⟨hu.2, ?_⟩
      have hlt : β.val < u - g := by
        have := β.isLt
        omega
      unfold stair pre
      rw [ite_eq_left hlt]
      exact h10
    have h := card_le_card hsub
    rw [Nat.card_Ico] at h
    omega
  · have hsub : range g ⊆ (range (n + 2 * g + 1)).filter fun u => stair n g u β ≠ 1 := by
      intro u hu
      rw [mem_range] at hu
      rw [mem_filter, mem_range]
      refine ⟨by omega, ?_⟩
      have hlt : ¬ β.val < u - g := by omega
      unfold stair pre
      rw [ite_eq_right hlt]
      exact h10.symm
    have h := card_le_card hsub
    rw [card_range] at h
    exact h

/-- Rank `m` suffices in coefficient space. -/
theorem staircase_representable (k m g : ℕ) :
    ∃ W : Submodule (ZMod 2) (Fin ((2 * k + 1) * m + k) → ZMod 2), finrank (ZMod 2) W ≤ m ∧
      ∀ u, ∃ w ∈ W, ∃ E : Finset (Fin ((2 * k + 1) * m + k)), E.card ≤ k ∧
        ∀ i, i ∉ E → stair ((2 * k + 1) * m + k) g u i = w i := by
  refine ⟨Submodule.span (ZMod 2) (Set.range fun q : Fin m =>
    pre ((2 * k + 1) * m + k) ((2 * k + 1) * (q.val + 1))), ?_, fun u => ?_⟩
  · have h := finrank_range_le_card (R := ZMod 2) fun q : Fin m =>
      pre ((2 * k + 1) * m + k) ((2 * k + 1) * (q.val + 1))
    rw [Fintype.card_fin] at h
    exact h
  · rcases pre_near _ k m (u - g) rfl with ⟨E, hE, h⟩ | ⟨q, E, hE, h⟩
    · exact ⟨0, Submodule.zero_mem _, E, hE, h⟩
    · exact ⟨_, Submodule.subset_span ⟨q, rfl⟩, E, hE, h⟩

/-- **Upper bound.** On the full cube the staircase on `(2k + 1) m + k` switches is represented
by `m` common parities and `k`-sparse parity residuals. -/
theorem staircase_model (k m g : ℕ) :
    ∃ Fn : Fin m → (Fin ((2 * k + 1) * m + k) → ZMod 2) → ZMod 2,
      ∀ u, ∃ (t : Fin ((2 * k + 1) * m + k) → ZMod 2) (A : Finset (Fin ((2 * k + 1) * m + k)))
        (a : Fin m → ZMod 2) (κ : ZMod 2), A.card ≤ k ∧
          (∀ i, i ∉ A → stair ((2 * k + 1) * m + k) g u i = t i) ∧
          ∀ x ∈ (univ : Finset (Fin ((2 * k + 1) * m + k) → ZMod 2)),
            lin t x = ∑ j, a j * Fn j x + κ := by
  refine ⟨fun q => lin (pre ((2 * k + 1) * m + k) ((2 * k + 1) * (q.val + 1))), fun u => ?_⟩
  rcases pre_near _ k m (u - g) rfl with ⟨E, hE, h⟩ | ⟨q, E, hE, h⟩
  · refine ⟨0, E, 0, 0, hE, h, fun x _ => ?_⟩
    rw [lin_zero, add_zero]
    exact (sum_eq_zero fun j _ => by rw [Pi.zero_apply, zero_mul]).symm
  · refine ⟨_, E, Pi.single q 1, 0, hE, h, fun x _ => ?_⟩
    rw [add_zero, sum_eq_single q]
    · rw [Pi.single_eq_same, one_mul]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, zero_mul]
    · intro hq
      exact absurd (mem_univ q) hq

/-- The arithmetic behind exactness. -/
theorem rank_arith {k m R g : ℕ} (hg : (2 * k + 1) * m + k + 1 ≤ g)
    (h : ((2 * k + 1) * m + k) * g
      ≤ ((2 * k + 1) * R) * g + k * ((2 * k + 1) * m + k + 2 * g + 1)) : m ≤ R := by
  by_contra hlt
  push Not at hlt
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show R + 1 ≤ m from hlt)
  obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le hg
  subst he
  subst hf
  have key : ((2 * k + 1) * (R + 1 + e) + k) * ((2 * k + 1) * (R + 1 + e) + k + 1 + f)
      = ((2 * k + 1) * R) * ((2 * k + 1) * (R + 1 + e) + k + 1 + f)
        + k * ((2 * k + 1) * (R + 1 + e) + k
          + 2 * ((2 * k + 1) * (R + 1 + e) + k + 1 + f) + 1)
        + (((2 * k + 1) * (R + 1 + e) + k + 1) * ((2 * k + 1) * e + 1)
          + f * ((2 * k + 1) * e + k + 1)) := by ring
  have hpos : 1 ≤ ((2 * k + 1) * (R + 1 + e) + k + 1) * ((2 * k + 1) * e + 1) :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hf0 : 0 ≤ f * ((2 * k + 1) * e + k + 1) := Nat.zero_le _
  linarith [key, hpos, hf0, h]

/-- **Exact optimum.** For the staircase on `(2k + 1) m + k` switches with dwell
`g > (2k + 1) m + k`, any common functions, any advice cell and `k`-sparse parity residuals need
`r + c ≥ m`. With `staircase_model` the optimum of `r + c` is exactly `m`. -/
theorem staircase_optimum (k m g r c : ℕ) (hg : (2 * k + 1) * m + k + 1 ≤ g)
    (C : Finset (Fin ((2 * k + 1) * m + k) → ZMod 2))
    (hCard : 2 ^ Fintype.card (Fin ((2 * k + 1) * m + k)) ≤ 2 ^ c * C.card)
    (Fn : Fin r → (Fin ((2 * k + 1) * m + k) → ZMod 2) → ZMod 2)
    (hrep : ∀ u ≤ (2 * k + 1) * m + k + 2 * g, ∃ (t : Fin ((2 * k + 1) * m + k) → ZMod 2)
      (A : Finset (Fin ((2 * k + 1) * m + k))) (a : Fin r → ZMod 2) (κ : ZMod 2), A.card ≤ k ∧
        (∀ i, i ∉ A → stair ((2 * k + 1) * m + k) g u i = t i) ∧
        ∀ x ∈ C, lin t x = ∑ j, a j * Fn j x + κ) :
    m ≤ r + c := by
  have h := visible_switch_affine (T := (2 * k + 1) * m + k + 2 * g) (k := k) (d := 1) (g := g)
    univ (stair ((2 * k + 1) * m + k) g) C hCard Fn (fun u _ => stair_step _ g u) hrep
    (fun β _ b => stair_dwell _ g β b)
  rw [card_univ, Fintype.card_fin] at h
  exact rank_arith hg h

/-- The same optimum in coefficient space: every subspace within distance `k` of all stages has
dimension at least `m`. -/
theorem staircase_rank_exact (k m g : ℕ) (hg : (2 * k + 1) * m + k + 1 ≤ g)
    (W : Submodule (ZMod 2) (Fin ((2 * k + 1) * m + k) → ZMod 2))
    (hW : ∀ u ≤ (2 * k + 1) * m + k + 2 * g, ∃ w ∈ W,
      ∃ E : Finset (Fin ((2 * k + 1) * m + k)), E.card ≤ k ∧
        ∀ i, i ∉ E → stair ((2 * k + 1) * m + k) g u i = w i) :
    m ≤ finrank (ZMod 2) W := by
  have h := sparse_walk_dwell (T := (2 * k + 1) * m + k + 2 * g) (k := k) (d := 1) (g := g)
    W ∅ univ (stair ((2 * k + 1) * m + k) g) (fun u _ => stair_step _ g u)
    (fun u hu => by
      obtain ⟨w, hw, E, hE, h⟩ := hW u hu
      exact ⟨w, hw, E, hE, fun i _ hi => h i hi⟩)
    (fun β _ b => stair_dwell _ g β b)
  rw [card_empty, zero_add, card_univ, Fintype.card_fin] at h
  exact rank_arith hg h

end Staircase

end RhoFloor.JuntaVisibleSwitchBound
