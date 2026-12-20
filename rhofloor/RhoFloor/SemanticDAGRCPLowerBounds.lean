module

public import Mathlib

/-!
# Semantic width-2 DAG `R(CP)`: the tracked-batch potential engine and the telescoping ceiling

This file formalizes the potential engine behind the tracked-batch width-2 `R(CP)` schedules of
Seam 75N (Theorem 1.2(1)), and proves new optimality and ceiling results for the semi-batched
telescoping schedule program of Seam 75N Theorem 1.2(1b).

* **Part A. Potential engine.** Abstract backward induction. If stopped states have weight at
  most `1`, live states have nonnegative potential, every live step pays a toll bounded by the
  potential drop, and the weight recursion is `W s ≤ G ^ ent s * max_t W t`, then every live
  state satisfies `W s ≤ G ^ (ent s + Ψ s)`. Stopped children cost nothing beyond the parent's
  potential (no crossing penalty).
* **Part B. Tracked-batch machine.** Levels `ι` with pending counters `p i < k`, one unbatched
  terminal level. Flushing and non-flushing steps pay the same toll `δ + c i / k`, so the
  potential `ρ (A - φ) + ∑ p i / k * c i` is a valid potential whenever
  `δ + c i / k ≤ ρ w i` and `δ + c_L ≤ ρ w_L`. Combined with Part A this gives the weight bound
  for every `k ≥ 1`, every `ρ ≥ 0` and every finite level set.
* **Part C. The semi-batched schedule program.** Normalized tiers `g n = λ_{L-n} / ν̂`
  (`n = 0` is the bottom tier). Admissibility is `g 0 ≥ 1 + 2/ρ` and
  `ρ k (g (n+1) - g n - 1) ≥ g n + 1`. We prove:
  - the equality recurrence `γ` has the closed form `c^n (2 + 2/ρ + ρk) - (ρk + 1)`,
    `c = 1 + 1/(ρk)`, and is the exact pointwise optimum: every admissible schedule
    dominates it;
  - the **telescoping ceiling**: every admissible schedule has
    `g N ≥ N + 1 + 2/ρ + (N(N-1)/2 + N(2 + 2/ρ)) / (ρk)`, so no batch size and no `ρ` gets the
    top tier below `L + 2/ρ`. (Informal remark, not a separate theorem: by the quadratic term
    of `adm_ceiling`, batch sizes `k = O(L)` keep the top tier a constant factor above `L`.)
  - the un-normalized ceiling `λ_top ≥ (L + 2/ρ) ν` under the exact constraints with
    nonnegative per-step absorption terms `δ_wt, δ_step`;
  - sufficiency of the normalization `ν̂ = ν + δ_step + 2 δ_wt` for every `ρ ≥ 1/2`;
  - the exponential upper bound `γ n ≤ exp (n/(ρk)) (2 + 2/ρ + ρk) - (ρk + 1)`;
  - Seam 75N equation (3), `β₁(L) < 16 L / 5 + 37`, for **every** `L ≥ 1`;
  - monotonicity in the batch size, and the explicit `4L`-batch bound
    `γ*(4L, 1/2, L-1) < 13 L / 10 + 9` against the lower bound `β₁ ≥ 2L + 13 - 10/L` for
    the `L`-batch schedule of Seam 75N.

Scope. Everything here is a statement about the potential argument and the schedule
inequalities. The reduction from width-2 semantic `R(CP)` refutations on a bank to these
inequalities (the bank hypotheses, girth, volume and history counting) is not formalized here.
The `4L`-batch improvement needs `4L`-batch deferred dependence of the bank, which is a
different and in general stronger hypothesis (larger pending buffers) than the `L`-batch
deferred dependence used by Seam 75N.
-/

@[expose] public section

namespace RhoFloor.SemanticDAGRCPLowerBounds

open Real Finset

/-! ## Part A. Potential engine -/

section Engine

variable {σ : Type*}

/-- **Potential engine.** Backward induction for weights of a stopped history process.
`live` marks live states, `succ s t` the children of `s`, `r` a rank that strictly drops along
live steps, `ent t` the exponent of the multiplier paid at `t`, and `Ψ` the potential. -/
theorem potential_engine (live : σ → Prop) (succ : σ → σ → Prop) (r : σ → ℕ)
    (W ent Ψ : σ → ℝ) (G : ℝ) (hG : 1 ≤ G)
    (hdec : ∀ s t, live s → succ s t → r t < r s)
    (hstop : ∀ t, ¬ live t → W t ≤ 1)
    (hΨ : ∀ s, live s → 0 ≤ Ψ s)
    (htoll : ∀ s t, live s → succ s t → live t → ent t + Ψ t ≤ Ψ s)
    (hstep : ∀ s, live s → ∀ B : ℝ, 0 ≤ B → (∀ t, succ s t → W t ≤ B) → W s ≤ G ^ ent s * B) :
    ∀ s, live s → W s ≤ G ^ (ent s + Ψ s) := by
  have hG0 : 0 < G := lt_of_lt_of_le one_pos hG
  suffices h : ∀ n, ∀ s, r s = n → live s → W s ≤ G ^ (ent s + Ψ s) from
    fun s hs => h _ s rfl hs
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hrs hs
    have hchild : ∀ t, succ s t → W t ≤ G ^ Ψ s := by
      intro t ht
      by_cases hlt : live t
      · have h1 := ih (r t) (hrs ▸ hdec s t hs ht) t rfl hlt
        exact h1.trans (Real.rpow_le_rpow_of_exponent_le hG (htoll s t hs ht hlt))
      · exact (hstop t hlt).trans (Real.one_le_rpow hG (hΨ s hs))
    have := hstep s hs (G ^ Ψ s) (Real.rpow_nonneg hG0.le _) hchild
    rwa [Real.rpow_add hG0]

/-- Root form of the engine: the root weight is at most `G ^ (ent + Ψ)` at the root. -/
theorem potential_engine_root (live : σ → Prop) (succ : σ → σ → Prop) (r : σ → ℕ)
    (W ent Ψ : σ → ℝ) (G : ℝ) (hG : 1 ≤ G)
    (hdec : ∀ s t, live s → succ s t → r t < r s)
    (hstop : ∀ t, ¬ live t → W t ≤ 1)
    (hΨ : ∀ s, live s → 0 ≤ Ψ s)
    (htoll : ∀ s t, live s → succ s t → live t → ent t + Ψ t ≤ Ψ s)
    (hstep : ∀ s, live s → ∀ B : ℝ, 0 ≤ B → (∀ t, succ s t → W t ≤ B) → W s ≤ G ^ ent s * B)
    (root : σ) (hroot : live root) (E : ℝ) (hE : ent root + Ψ root ≤ E) :
    W root ≤ G ^ E :=
  (potential_engine live succ r W ent Ψ G hG hdec hstop hΨ htoll hstep root hroot).trans
    (Real.rpow_le_rpow_of_exponent_le hG hE)

end Engine

/-! ## Part B. The tracked-batch machine -/

section Batch

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A state of the tracked-batch machine: accumulated gain `φ`, pending counters `p`, and the
exponent `ent` of the multiplier paid on entering the state. -/
structure BState (ι : Type*) where
  φ : ℝ
  p : ι → ℕ
  ent : ℝ

/-- Parameters: batch size `k`, refresh costs `c i` of batched levels, terminal refresh cost
`cL`, per-step charge `δ`, gains `w (some i)` and terminal gain `w none`. -/
structure BParams (ι : Type*) where
  k : ℕ
  c : ι → ℝ
  cL : ℝ
  δ : ℝ
  w : Option ι → ℝ

/-- One step of the machine at level `j` (`none` is the unbatched terminal level). -/
def bstep (P : BParams ι) (s : BState ι) : Option ι → BState ι
  | none => ⟨s.φ + P.w none, s.p, P.cL + P.δ⟩
  | some i =>
    if s.p i + 1 < P.k then ⟨s.φ + P.w (some i), Function.update s.p i (s.p i + 1), P.δ⟩
    else ⟨s.φ + P.w (some i), Function.update s.p i 0, P.c i + P.δ⟩

/-- The tracked-batch potential `ρ (A - φ) + ∑ p i / k * c i`. -/
noncomputable def bpot (P : BParams ι) (ρ A : ℝ) (s : BState ι) : ℝ :=
  ρ * (A - s.φ) + ∑ i, (s.p i : ℝ) / P.k * P.c i

/-- Live states: not yet stopped, and every pending buffer is below the batch size. -/
def blive (P : BParams ι) (A : ℝ) (s : BState ι) : Prop := s.φ < A ∧ ∀ i, s.p i < P.k

theorem sum_update_eq (p : ι → ℕ) (i : ι) (v : ℕ) (f : ι → ℕ → ℝ) :
    ∑ j, f j (Function.update p i v j) = ∑ j, f j (p j) + (f i v - f i (p i)) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have : ∑ j ∈ Finset.univ.erase i, f j (Function.update p i v j) =
      ∑ j ∈ Finset.univ.erase i, f j (p j) :=
    Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [this, Function.update_self]
  ring

/-- **Equal-toll identity.** Non-flushing and flushing steps at a batched level pay the same
toll `δ + c i / k` against the change of the pending part of the potential. -/
theorem flush_toll_eq (c δ : ℝ) (k : ℕ) (hk : (k : ℝ) ≠ 0) :
    (c + δ) - ((k - 1 : ℝ) / k) * c = δ + c / k := by
  field_simp
  ring

/-- **Tracked-batch toll lemma.** Under the per-level conditions `δ + c i / k ≤ ρ w i` and
`δ + cL ≤ ρ w_L`, every step from a state with `p i < k` satisfies
`ent t + Ψ t ≤ Ψ s`. -/
theorem bstep_toll (P : BParams ι) (ρ A : ℝ) (hk : 1 ≤ P.k)
    (hlev : ∀ i, P.δ + P.c i / P.k ≤ ρ * P.w (some i)) (hlast : P.δ + P.cL ≤ ρ * P.w none)
    (s : BState ι) (hs : ∀ i, s.p i < P.k) (j : Option ι) :
    (bstep P s j).ent + bpot P ρ A (bstep P s j) ≤ bpot P ρ A s := by
  have hk0 : (0 : ℝ) < P.k := by exact_mod_cast hk
  cases j with
  | none =>
    simp only [bstep, bpot]
    nlinarith [hlast]
  | some i =>
    by_cases h : s.p i + 1 < P.k
    · simp only [bstep, h, ↓reduceIte, bpot]
      rw [sum_update_eq s.p i (s.p i + 1) (fun j n => (n : ℝ) / P.k * P.c j)]
      have e : ((s.p i + 1 : ℕ) : ℝ) / P.k * P.c i - (s.p i : ℝ) / P.k * P.c i =
          P.c i / P.k := by
        push_cast; field_simp; ring
      rw [e]
      nlinarith [hlev i]
    · have hpi : s.p i = P.k - 1 := by have := hs i; omega
      simp only [bstep, h, ↓reduceIte, bpot]
      rw [sum_update_eq s.p i 0 (fun j n => (n : ℝ) / P.k * P.c j)]
      have e : ((0 : ℕ) : ℝ) / P.k * P.c i - (s.p i : ℝ) / P.k * P.c i =
          -(((P.k : ℝ) - 1) / P.k * P.c i) := by
        rw [hpi, Nat.cast_sub hk]; push_cast; ring
      rw [e]
      have := flush_toll_eq (P.c i) P.δ P.k hk0.ne'
      nlinarith [hlev i]

omit [Fintype ι] in
/-- Pending counters stay below the batch size. -/
theorem bstep_pending (P : BParams ι) (hk : 1 ≤ P.k) (s : BState ι) (hs : ∀ i, s.p i < P.k)
    (j : Option ι) : ∀ i, (bstep P s j).p i < P.k := by
  intro i'
  cases j with
  | none => exact hs i'
  | some i =>
    by_cases h : s.p i + 1 < P.k
    · simp only [bstep, h, ↓reduceIte]
      by_cases hi : i' = i
      · subst hi; simpa using h
      · rw [Function.update_of_ne hi]; exact hs i'
    · simp only [bstep, h, ↓reduceIte]
      by_cases hi : i' = i
      · subst hi; simp; omega
      · rw [Function.update_of_ne hi]; exact hs i'

omit [DecidableEq ι] in
/-- The potential is nonnegative on live states when `ρ ≥ 0` and refresh costs are
nonnegative. -/
theorem bpot_nonneg (P : BParams ι) (ρ A : ℝ) (hρ : 0 ≤ ρ) (hc : ∀ i, 0 ≤ P.c i)
    (s : BState ι) (hs : blive P A s) : 0 ≤ bpot P ρ A s := by
  unfold bpot
  have h1 : 0 ≤ ρ * (A - s.φ) := mul_nonneg hρ (by linarith [hs.1])
  have h2 : 0 ≤ ∑ i, (s.p i : ℝ) / P.k * P.c i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (div_nonneg (by positivity) (by positivity)) (hc i)
  linarith

theorem ceil_lt_of_le_sub_one {x y : ℝ} (hx : 0 < x) (hy : y ≤ x - 1) : ⌈y⌉₊ < ⌈x⌉₊ := by
  rcases lt_or_ge y 0 with h | h
  · rw [Nat.ceil_eq_zero.mpr h.le]; exact Nat.ceil_pos.mpr hx
  · have : ⌈y + 1⌉₊ ≤ ⌈x⌉₊ := Nat.ceil_mono (by linarith)
    rw [Nat.ceil_add_one h] at this
    omega

/-- **Tracked-batch weight bound (Seam 75N Theorem 1.2(1), formal core).** Let `W` be any
weight on machine states with `W ≤ 1` on stopped states and
`W s ≤ G ^ ent s * max_j W (bstep s j)` on live states. If all gains are at least `wmin > 0`,
`ρ ≥ 0`, refresh costs are nonnegative, `k ≥ 1`, and the per-level toll conditions hold, then
every live state has `W s ≤ G ^ (ent s + ρ (A - φ) + ∑ p i / k * c i)`.

The hypothesis `hstop` ranges over all non-live states. These include the stopped states
`A ≤ φ` and also the overflow states with some `p i ≥ k`, which are unreachable from a live
state (`bstep_pending`); callers may set `W := 1` on the latter. -/
theorem batch_weight_bound (P : BParams ι) (ρ A G wmin : ℝ) (hG : 1 ≤ G) (hk : 1 ≤ P.k)
    (hρ : 0 ≤ ρ) (hc : ∀ i, 0 ≤ P.c i) (hw : 0 < wmin) (hwj : ∀ j, wmin ≤ P.w j)
    (hlev : ∀ i, P.δ + P.c i / P.k ≤ ρ * P.w (some i)) (hlast : P.δ + P.cL ≤ ρ * P.w none)
    (W : BState ι → ℝ)
    (hstop : ∀ t, ¬ blive P A t → W t ≤ 1)
    (hstep : ∀ s, blive P A s → ∀ B : ℝ, 0 ≤ B → (∀ j, W (bstep P s j) ≤ B) →
      W s ≤ G ^ s.ent * B) :
    ∀ s, blive P A s → W s ≤ G ^ (s.ent + bpot P ρ A s) := by
  refine potential_engine (blive P A) (fun s t => ∃ j, t = bstep P s j)
    (fun s => ⌈(A - s.φ) / wmin⌉₊) W BState.ent (bpot P ρ A) G hG ?_ hstop
    (fun s hs => bpot_nonneg P ρ A hρ hc s hs) ?_ ?_
  · rintro s t hs ⟨j, rfl⟩
    apply ceil_lt_of_le_sub_one (div_pos (by linarith [hs.1]) hw)
    have hφ : (bstep P s j).φ = s.φ + P.w j := by
      cases j with
      | none => rfl
      | some i => by_cases h : s.p i + 1 < P.k <;> simp [bstep, h]
    rw [hφ, le_sub_iff_add_le, div_add_one hw.ne']
    exact div_le_div_of_nonneg_right (by linarith [hwj j]) hw.le
  · rintro s t hs ⟨j, rfl⟩ _
    exact bstep_toll P ρ A hk hlev hlast s hs.2 j
  · intro s hs B hB hall
    exact hstep s hs B hB fun j => hall _ ⟨j, rfl⟩

end Batch

/-! ## Part C. The semi-batched telescoping schedule program -/

section Schedule

/-- Normalized admissibility (index `n` counts tiers from the bottom). -/
def Admissible (k ρ : ℝ) (N : ℕ) (g : ℕ → ℝ) : Prop :=
  1 + 2 / ρ ≤ g 0 ∧ ∀ n < N, g n + 1 ≤ ρ * k * (g (n + 1) - g n - 1)

/-- The equality recurrence: `γ 0 = 1 + 2/ρ`, `γ (n+1) = (1 + 1/(ρk)) (γ n + 1)`. -/
noncomputable def gammaStar (k ρ : ℝ) : ℕ → ℝ
  | 0 => 1 + 2 / ρ
  | n + 1 => (1 + 1 / (ρ * k)) * (gammaStar k ρ n + 1)

theorem gammaStar_closed (k ρ : ℝ) (hρk : ρ * k ≠ 0) (n : ℕ) :
    gammaStar k ρ n = (1 + 1 / (ρ * k)) ^ n * (2 + 2 / ρ + ρ * k) - (ρ * k + 1) := by
  have hρ : ρ ≠ 0 := left_ne_zero_of_mul hρk
  have hk : k ≠ 0 := right_ne_zero_of_mul hρk
  induction n with
  | zero => simp [gammaStar]; ring
  | succ n ih =>
    rw [gammaStar, ih, pow_succ]
    field_simp
    ring

theorem gammaStar_admissible (k ρ : ℝ) (hρk : 0 < ρ * k) (N : ℕ) :
    Admissible k ρ N (gammaStar k ρ) := by
  have hρ : ρ ≠ 0 := left_ne_zero_of_mul hρk.ne'
  have hk : k ≠ 0 := right_ne_zero_of_mul hρk.ne'
  refine ⟨le_refl _, fun n _ => ?_⟩
  show gammaStar k ρ n + 1 ≤ ρ * k * ((1 + 1 / (ρ * k)) * (gammaStar k ρ n + 1) -
    gammaStar k ρ n - 1)
  have : ρ * k * ((1 + 1 / (ρ * k)) * (gammaStar k ρ n + 1) - gammaStar k ρ n - 1) =
      gammaStar k ρ n + 1 := by field_simp; ring
  rw [this]

/-- Each admissible step satisfies `g (n+1) ≥ (1 + 1/(ρk)) (g n + 1)`. -/
theorem adm_step {k ρ : ℝ} (hρk : 0 < ρ * k) {N : ℕ} {g : ℕ → ℝ} (hg : Admissible k ρ N g)
    {n : ℕ} (hn : n < N) : (1 + 1 / (ρ * k)) * (g n + 1) ≤ g (n + 1) := by
  have h := hg.2 n hn
  have : (1 + 1 / (ρ * k)) * (g n + 1) = g n + 1 + (g n + 1) / (ρ * k) := by
    field_simp
  rw [this]
  have h2 : (g n + 1) / (ρ * k) ≤ g (n + 1) - g n - 1 := by
    rw [div_le_iff₀ hρk]; linarith
  linarith

/-- **Exact optimum.** The equality recurrence is the pointwise minimum of all admissible
schedules. -/
theorem gammaStar_le (k ρ : ℝ) (hρk : 0 < ρ * k) (N : ℕ) (g : ℕ → ℝ)
    (hg : Admissible k ρ N g) : ∀ n ≤ N, gammaStar k ρ n ≤ g n := by
  intro n
  induction n with
  | zero => intro _; exact hg.1
  | succ n ih =>
    intro hn
    have h1 := ih (by omega)
    have hc : 0 ≤ 1 + 1 / (ρ * k) := by positivity
    calc gammaStar k ρ (n + 1) = (1 + 1 / (ρ * k)) * (gammaStar k ρ n + 1) := rfl
      _ ≤ (1 + 1 / (ρ * k)) * (g n + 1) := by gcongr
      _ ≤ g (n + 1) := adm_step hρk hg (by omega)

/-- **Telescoping ceiling with the batch-size correction.** Every admissible schedule satisfies
`g n ≥ n + 1 + 2/ρ + (n(n-1)/2 + n(2 + 2/ρ)) / (ρk)`. -/
theorem adm_ceiling (k ρ : ℝ) (hρ : 0 < ρ) (hρk : 0 < ρ * k) (N : ℕ) (g : ℕ → ℝ)
    (hg : Admissible k ρ N g) : ∀ n ≤ N,
    (n : ℝ) + 1 + 2 / ρ + ((n : ℝ) * (n - 1) / 2 + n * (2 + 2 / ρ)) / (ρ * k) ≤ g n := by
  have hlin : ∀ n ≤ N, (n : ℝ) + 1 + 2 / ρ ≤ g n := by
    intro n
    induction n with
    | zero => intro _; simpa using hg.1
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have h2 := adm_step hρk hg (show n < N by omega)
      have h2ρ : 0 < 2 / ρ := by positivity
      have h3 : 0 ≤ (g n + 1) / (ρ * k) := div_nonneg (by linarith) hρk.le
      have : (1 + 1 / (ρ * k)) * (g n + 1) = g n + 1 + (g n + 1) / (ρ * k) := by field_simp
      push_cast
      linarith
  intro n
  induction n with
  | zero => intro _; simpa using hg.1
  | succ n ih =>
    intro hn
    have h1 := ih (by omega)
    have h2 := adm_step hρk hg (show n < N by omega)
    have hl := hlin n (by omega)
    have : (1 + 1 / (ρ * k)) * (g n + 1) = g n + 1 + (g n + 1) / (ρ * k) := by field_simp
    have h4 : ((n : ℝ) + 2 + 2 / ρ) / (ρ * k) ≤ (g n + 1) / (ρ * k) :=
      div_le_div_of_nonneg_right (by linarith) hρk.le
    have e : ((((n + 1 : ℕ) : ℝ)) * ((n + 1 : ℕ) - 1) / 2 + (n + 1 : ℕ) * (2 + 2 / ρ)) / (ρ * k)
        = ((n : ℝ) * (n - 1) / 2 + n * (2 + 2 / ρ)) / (ρ * k) + ((n : ℝ) + 2 + 2 / ρ) / (ρ * k) := by
      push_cast; field_simp; ring
    rw [e]
    push_cast
    linarith

/-- The plain ceiling: the top tier of any admissible `L`-tier schedule is at least `L + 2/ρ`,
for every batch size. -/
theorem adm_ceiling_top (k ρ : ℝ) (hρ : 0 < ρ) (hρk : 0 < ρ * k) (L : ℕ) (hL : 1 ≤ L)
    (g : ℕ → ℝ) (hg : Admissible k ρ (L - 1) g) : (L : ℝ) + 2 / ρ ≤ g (L - 1) := by
  have h := adm_ceiling k ρ hρ hρk (L - 1) g hg (L - 1) le_rfl
  have hq : 0 ≤ (((L - 1 : ℕ) : ℝ) * ((L - 1 : ℕ) - 1) / 2 + (L - 1 : ℕ) * (2 + 2 / ρ)) / (ρ * k) := by
    rcases Nat.lt_or_ge L 2 with h2 | h2
    · have : L - 1 = 0 := by omega
      rw [this]; simp
    · apply div_nonneg _ hρk.le
      have h1 : (1 : ℝ) ≤ ((L - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ L - 1 by omega)
      have : 0 ≤ 2 / ρ := by positivity
      nlinarith
  have hc : ((L - 1 : ℕ) : ℝ) = L - 1 := by rw [Nat.cast_sub hL]; simp
  rw [hc] at h hq
  linarith

/-- **Un-normalized telescoping ceiling.** Index tiers from the bottom: `μ 0` is the terminal
tier `λ_L`. Under the exact per-level constraints of the semi-batched schedule, with
nonnegative absorption terms, the top tier satisfies `μ N ≥ (N + 1 + 2/ρ) ν`. -/
theorem exact_ceiling (k ρ ν δw δs : ℝ) (hk : 0 < k) (hρ : 0 < ρ) (hν : 0 ≤ ν)
    (hδw : 0 ≤ δw) (hδs : 0 ≤ δs) (N : ℕ) (μ : ℕ → ℝ)
    (hlast : δw + 2 * ν ≤ ρ * (μ 0 - ν - δs))
    (hlev : ∀ n < N, δw + (μ n + ν) / k ≤ ρ * (μ (n + 1) - μ n - ν - δs)) :
    ∀ n ≤ N, ((n : ℝ) + 1 + 2 / ρ) * ν ≤ μ n := by
  intro n
  induction n with
  | zero =>
    intro _
    have : 2 * ν / ρ ≤ μ 0 - ν - δs := by rw [div_le_iff₀ hρ]; linarith
    have e : ((0 : ℕ) + 1 + 2 / ρ) * ν = ν + 2 * ν / ρ := by push_cast; ring
    rw [e]; linarith
  | succ n ih =>
    intro hn
    have h1 := ih (by omega)
    have h2 := hlev n (by omega)
    have hμ : 0 ≤ μ n := le_trans (by positivity) h1
    have h3 : 0 ≤ δw + (μ n + ν) / k := by positivity
    have h4 : 0 ≤ μ (n + 1) - μ n - ν - δs := by
      by_contra hc; push Not at hc; nlinarith
    push_cast
    nlinarith

/-- **Sufficiency of the normalization for `ρ ≥ 1/2`.** If `g` is admissible and
`ν̂ = ν + δs + 2 δw`, then the tiers `ν̂ g n` meet the exact per-level constraints. -/
theorem normalized_sufficient (k ρ ν δw δs : ℝ) (hk : 0 < k) (hρ : 1 / 2 ≤ ρ) (hν : 0 ≤ ν)
    (hδw : 0 ≤ δw) (hδs : 0 ≤ δs) (N : ℕ) (g : ℕ → ℝ) (hg : Admissible k ρ N g) :
    (δw + 2 * ν ≤ ρ * ((ν + δs + 2 * δw) * g 0 - ν - δs)) ∧
    ∀ n < N, δw + ((ν + δs + 2 * δw) * g n + ν) / k ≤
      ρ * ((ν + δs + 2 * δw) * g (n + 1) - (ν + δs + 2 * δw) * g n - ν - δs) := by
  set nh := ν + δs + 2 * δw with hnh
  have hρ0 : 0 < ρ := by linarith
  have hnh0 : 0 ≤ nh := by positivity
  constructor
  · have h0 := hg.1
    have : ρ * (nh * g 0) ≥ ρ * (nh * (1 + 2 / ρ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h0 hnh0) hρ0.le
    have e : ρ * (nh * (1 + 2 / ρ)) = ρ * nh + 2 * nh := by field_simp
    nlinarith
  · intro n hn
    have h := hg.2 n hn
    have h5 : (g n + 1) * (nh / k) ≤ ρ * nh * (g (n + 1) - g n - 1) := by
      have := mul_le_mul_of_nonneg_right h (div_nonneg hnh0 hk.le)
      have e : ρ * k * (g (n + 1) - g n - 1) * (nh / k) = ρ * nh * (g (n + 1) - g n - 1) := by
        field_simp
      linarith
    have e1 : (nh * g n + ν) / k = (g n + 1) * (nh / k) - (δs + 2 * δw) / k := by
      rw [hnh]; field_simp; ring
    have h6 : 0 ≤ (δs + 2 * δw) / k := by positivity
    rw [e1]
    nlinarith

/-- **Exponential upper bound** for the optimum. -/
theorem gammaStar_le_exp (k ρ : ℝ) (hρ : 0 < ρ) (hρk : 0 < ρ * k) (n : ℕ) :
    gammaStar k ρ n ≤ Real.exp (n / (ρ * k)) * (2 + 2 / ρ + ρ * k) - (ρ * k + 1) := by
  rw [gammaStar_closed k ρ hρk.ne']
  have hX : 0 ≤ 2 + 2 / ρ + ρ * k := by positivity
  have h1 : 1 + 1 / (ρ * k) ≤ Real.exp (1 / (ρ * k)) := by
    have := Real.add_one_le_exp (1 / (ρ * k)); linarith
  have h2 : (1 + 1 / (ρ * k)) ^ n ≤ Real.exp (n / (ρ * k)) := by
    calc (1 + 1 / (ρ * k)) ^ n ≤ Real.exp (1 / (ρ * k)) ^ n :=
          pow_le_pow_left₀ (by positivity) h1 n
      _ = Real.exp (n / (ρ * k)) := by
          rw [← Real.exp_nat_mul]; congr 1; field_simp
  nlinarith

theorem exp_two_lt : Real.exp 2 < 37 / 5 := by
  have h := Real.exp_one_lt_d9
  have h0 := Real.exp_pos 1
  have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [this]
  nlinarith

theorem exp_half_lt : Real.exp (1 / 2) < 33 / 20 := by
  have h := Real.exp_one_lt_d9
  have h0 := Real.exp_pos (1 / 2)
  have : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by rw [← Real.exp_add]; norm_num
  by_contra hc
  push Not at hc
  nlinarith

/-- The `L`-batch, `ρ = 1/2` schedule of Seam 75N Theorem 1.2(1b), as a value of `gammaStar`.
Its top tier is `β₁(L) = gammaStar L (1/2) (L - 1)`. -/
noncomputable def beta75 (L : ℕ) : ℝ := gammaStar (L : ℝ) (1 / 2) (L - 1)

/-- **Seam 75N equation (3) for every `L ≥ 1`** (the seam checked `L ≤ 25`):
`β₁(L) < 16 L / 5 + 37`. -/
theorem beta75_lt (L : ℕ) (hL : 1 ≤ L) : beta75 L < 16 / 5 * L + 37 := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hρk : (0 : ℝ) < 1 / 2 * L := by positivity
  have h := gammaStar_le_exp (L : ℝ) (1 / 2) (by norm_num) hρk (L - 1)
  unfold beta75
  have hc : ((L - 1 : ℕ) : ℝ) = L - 1 := by rw [Nat.cast_sub hL]; simp
  rw [hc] at h
  -- exp ((L-1)/(L/2)) = exp 2 * exp (-2/L) ≤ exp 2 * L / (L + 2)
  have e1 : ((L : ℝ) - 1) / (1 / 2 * L) = 2 - 2 / L := by field_simp
  rw [e1] at h
  have h3 : Real.exp (2 - 2 / L) ≤ Real.exp 2 * (L / (L + 2)) := by
    rw [Real.exp_sub]
    have h4 : 1 + 2 / (L : ℝ) ≤ Real.exp (2 / L) := by
      have := Real.add_one_le_exp (2 / (L : ℝ)); linarith
    have h5 : 0 < Real.exp (2 / L) := Real.exp_pos _
    rw [div_le_iff₀ h5]
    have : (L : ℝ) / (L + 2) * (1 + 2 / L) = 1 := by field_simp
    have h6 := Real.exp_pos 2
    nlinarith [mul_le_mul_of_nonneg_left h4 (le_of_lt (mul_pos h6 (div_pos hL0 (by linarith : (0:ℝ) < L + 2))))]
  have h7 := exp_two_lt
  have hX : (0 : ℝ) ≤ 2 + 2 / (1 / 2) + 1 / 2 * L := by positivity
  have h8 : Real.exp (2 - 2 / L) * (2 + 2 / (1 / 2) + 1 / 2 * L) ≤
      37 / 5 * (L / (L + 2)) * (2 + 2 / (1 / 2) + 1 / 2 * L) := by
    apply mul_le_mul_of_nonneg_right _ hX
    calc Real.exp (2 - 2 / L) ≤ Real.exp 2 * (L / (L + 2)) := h3
      _ ≤ 37 / 5 * (L / (L + 2)) := by
        apply mul_le_mul_of_nonneg_right h7.le; positivity
  have h9 : 37 / 5 * ((L : ℝ) / (L + 2)) * (2 + 2 / (1 / 2) + 1 / 2 * L) - (1 / 2 * L + 1) <
      16 / 5 * L + 37 := by
    rw [← sub_pos]
    have : (16 / 5 * (L : ℝ) + 37) - (37 / 5 * ((L : ℝ) / (L + 2)) * (2 + 2 / (1 / 2) +
        1 / 2 * L) - (1 / 2 * L + 1)) = (1 + 37 * 2 / (L + 2)) := by
      field_simp; ring
    rw [this]; positivity
  linarith

/-- **Monotonicity in the batch size.** Larger batches give a pointwise smaller optimum. -/
theorem gammaStar_anti (ρ k k' : ℝ) (hρ : 0 < ρ) (hk : 0 < k) (hkk : k ≤ k') (n : ℕ) :
    gammaStar k' ρ n ≤ gammaStar k ρ n := by
  have hγ : ∀ m, 0 ≤ gammaStar k' ρ m + 1 := by
    intro m
    induction m with
    | zero => simp only [gammaStar]; positivity
    | succ m ih =>
      simp only [gammaStar]
      have : 0 ≤ 1 + 1 / (ρ * k') := by
        have : 0 < ρ * k' := mul_pos hρ (lt_of_lt_of_le hk hkk); positivity
      positivity
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [gammaStar]
    have h1 : 1 / (ρ * k') ≤ 1 / (ρ * k) :=
      one_div_le_one_div_of_le (mul_pos hρ hk) (mul_le_mul_of_nonneg_left hkk hρ.le)
    have h2 : 0 ≤ 1 + 1 / (ρ * k) := by positivity
    calc (1 + 1 / (ρ * k')) * (gammaStar k' ρ n + 1)
        ≤ (1 + 1 / (ρ * k)) * (gammaStar k' ρ n + 1) := by
          apply mul_le_mul_of_nonneg_right _ (hγ n); linarith
      _ ≤ (1 + 1 / (ρ * k)) * (gammaStar k ρ n + 1) := by gcongr

/-- **`4L`-batch frontier bound.** At batch size `4L` and `ρ = 1/2` the optimal top tier is
below `13 L / 10 + 9`, for every `L ≥ 1`. -/
theorem gamma4L_lt (L : ℕ) (hL : 1 ≤ L) :
    gammaStar (4 * L : ℝ) (1 / 2) (L - 1) < 13 / 10 * L + 9 := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hρk : (0 : ℝ) < 1 / 2 * (4 * L) := by positivity
  have h := gammaStar_le_exp (4 * L : ℝ) (1 / 2) (by norm_num) hρk (L - 1)
  have hc : ((L - 1 : ℕ) : ℝ) = L - 1 := by rw [Nat.cast_sub hL]; simp
  rw [hc] at h
  have h1 : ((L : ℝ) - 1) / (1 / 2 * (4 * L)) ≤ 1 / 2 := by
    rw [div_le_iff₀ hρk]; linarith
  have h2 : Real.exp (((L : ℝ) - 1) / (1 / 2 * (4 * L))) ≤ 33 / 20 :=
    ((Real.exp_le_exp.mpr h1).trans exp_half_lt.le)
  have hX : (0 : ℝ) ≤ 2 + 2 / (1 / 2) + 1 / 2 * (4 * L) := by positivity
  have h3 := mul_le_mul_of_nonneg_right h2 hX
  nlinarith

/-- **Lower bound for the `L`-batch schedule of Seam 75N:** `β₁(L) ≥ 2L + 13 - 10/L`. -/
theorem beta75_ge (L : ℕ) (hL : 1 ≤ L) : 2 * L + 13 - 10 / (L : ℝ) ≤ beta75 L := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hρk : (0 : ℝ) < 1 / 2 * L := by positivity
  have h := adm_ceiling (L : ℝ) (1 / 2) (by norm_num) hρk (L - 1) (gammaStar (L : ℝ) (1 / 2))
    (gammaStar_admissible _ _ hρk _) (L - 1) le_rfl
  unfold beta75
  have hc : ((L - 1 : ℕ) : ℝ) = L - 1 := by rw [Nat.cast_sub hL]; simp
  rw [hc] at h
  have e : ((L : ℝ) - 1) + 1 + 2 / (1 / 2) + (((L : ℝ) - 1) * ((L : ℝ) - 1 - 1) / 2 +
      ((L : ℝ) - 1) * (2 + 2 / (1 / 2))) / (1 / 2 * L) = 2 * L + 13 - 10 / (L : ℝ) := by
    field_simp; ring
  rw [e] at h
  exact h

/-- **Strict improvement over the Seam 75N schedule for every `L ≥ 2`:** the optimal
`4L`-batch top tier is strictly below the `L`-batch top tier, with explicit constants. -/
theorem gamma4L_lt_beta75 (L : ℕ) (hL : 2 ≤ L) :
    gammaStar (4 * L : ℝ) (1 / 2) (L - 1) < beta75 L := by
  have h1 := gamma4L_lt L (by omega)
  have h2 := beta75_ge L (by omega)
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have h3 : 10 / (L : ℝ) ≤ 5 := by rw [div_le_iff₀ (by linarith)]; linarith
  linarith

end Schedule

end RhoFloor.SemanticDAGRCPLowerBounds
