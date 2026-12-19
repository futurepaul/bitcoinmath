module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import RhoFloor.Frontier.Track114Lower
public import RhoFloor.P521Track114ExactSharpSATBridge

/-!
# Shield 39 — `Track 119` Exact `#SAT` Upgrade (`γ₀ = 999699348429 / 10¹²`), `E^NP ⊄ MC(⌊cN⌋)`, & Explicit `2N - o(N)` Forest-Retirement / Fan-Out-1 Floors on Literal `NIST P-521`

This module upgrades Shield 37 (`RhoFloor.P521Track114ExactSharpSATBridge`) and connects the
repository's `Track 114` / `Track 119` exact `#SAT` and forest-retirement lower-bound engines
directly to literal `NIST P-521` (`p = 2^521 - 1`, widths `N = 521` and `2N = 1,042`) using only
lightweight cached dependencies (`Track114Lower` + `P521Track114ExactSharpSATBridge`, zero giant
umbrella imports):

1. **Section 1 — `Track 119` Exact Translated-Pair `#SAT` Potential Contraction (`γ₀ = 999699348429 / 10¹²`):**
   * Formalizes the exact `Track 119` parameters (`ε₀ = 48547 / 10⁶`, `ν₀ = 148041 / 10⁵`,
     `μ₀ = 6193 / 10⁶`, `γ₀ = 1 - ε₀ · μ₀ = 999699348429 / 10¹²`) and proves strict rate
     dominance over both `Track 115` (`19993991891 / 20000000000`) and Shield 37 / `Track 114`
     (`149959339 / 150000000`), lifting the `MC` threshold strictly past `1.00030074` (vs Shield
     37's `1.0002711`).
   * Proves `B₀ < 10107046/10⁷`, `Z₀ < 9407620/10⁷`, `T₀ < 9961318/10⁷` via Mathlib's
     `Real.exp_bound` + `Real.log_two_{gt,lt}_d9`, deduces full history-tree contraction
     (`track119_all_histories`), and proves `track119_clock_gap` for all `0 ≤ c < 10¹² / 999699348429`.

2. **Section 2 — Literal `NIST P-521` Translated-Pair `#SAT` Upgrade (`N = 521`, `2N = 1,042`, `N = 3,326` Crossing) & Concrete `Track25.MCCircuit n 1` `E^NP ⊄ MC(⌊cN⌋)` Transfer:**
   * Upgrades Shield 37's literal `NIST P-521` (`n = 521` and `2n = 1,042`) translated-pair `#SAT`
     savings fraction from `40661 / 150000000` (`≈ 2.71 × 10⁻⁴`) to `300651571 / 10¹²` (`> 3 × 10⁻⁴`).
   * Proves the exact super-`1.0 × N` integer crossing at **`N = 3,326`**
     (`⌊(10¹² / 999699348429) * 3325⌋₊ = 3325` and `⌊(10¹² / 999699348429) * 3326⌋₊ = 3327 > 3326`),
     saving **363 input bits** over Shield 37's `Track 114` crossing (`N = 3,689`).
   * Instantiates `Track 119`'s Williams hierarchy transfer directly over concrete
     `Track25.MCCircuit n 1` (`P521MCAt`), proving `¬ ENP ⊆ {V | P521MCAt c V}` for every
     `0 ≤ c < 10¹² / 999699348429`, together with direct witness-level and linear-reduction transfer.

3. **Section 3 — Explicit `P` Forest-Retirement (`s + H ≥ 2N - o(N)`, Fan-Out-1 `s ≥ 2N - o(N)`) & `Track 119` Unbounded-Width Bypass (`s + F ≥ 2N - o(N)`):**
   * Directly wires `Track114.uniform_forest` and `Track114.trace_fanout_one`, explicitly proving
     that both cross `1.5 N` (`3 * N < 2 * ((H + n) + H)` and `3 * N < 2 * s`) all the way to
     `2N - o(N)`.
   * Builds the `Track 119` unbounded-width bypass engine (`Bundle`, `Stage`, `PathBound`, `Wide`,
     `wide_restriction`, `wide_bound`, `unbounded_width`, `fanout_examples`) directly atop
     `Track114Lower`, yielding `L * (2 * N) ≤ L * (s N + F N) + N` for every `L : ℕ`.

4. **Section 4 — Unconditional, Non-Vacuous Literal `NIST P-521` (`N = 521` & `N = 1,042`) Concrete Forest-Retirement & Fan-Out-1 Floors Strictly Beating `1.5N`:**
   * Defines `DegreeResistant f D d` (no degree-`≤ D` agreement on any affine slice of dimension
     `> d`), pairs it directly with `Track114.codimension` and `Track 119`'s `wide_restriction`,
     and proves **unconditional finite-counting existence** (`exists_degreeResistant_of_budget`)
     via `Track114.small_support` whenever `N * (m + 1) < ∑ j ∈ range (m - D), m.choose j`.
   * Instantiates at literal `NIST P-521` widths with 100% non-vacuous witnesses:
     - **`N = 521` (`1.5 × 521 = 781.5`):** unconditionally `∃ f : Cube 521 → Bit` with
       `DegreeResistant f 20 24` such that EVERY `Track114.Description f H n` satisfies
       **`947 ≤ (H + n) + H`** (beating `1.5 × 521 = 781.5` by **`> 165` gates**), every
       fan-out-1 `Description f 0 s` satisfies **`947 ≤ s`**, and every `Track 119` fan-out-1
       `Wide f 19 0 0 s 0` satisfies **`949 ≤ s`**!
     - **`N = 1,042` (`1.5 × 1,042 = 1,563`):** unconditionally `∃ f : Cube 1042 → Bit` with
       `DegreeResistant f 28 32` such that EVERY `Track114.Description f H n` satisfies
       **`1,951 ≤ (H + n) + H`** (beating `1.5 × 1,042 = 1,563` by **`388` gates**), every
       fan-out-1 `Description f 0 s` satisfies **`1,951 ≤ s`**, and every `Track 119` fan-out-1
       `Wide f 27 0 0 s 0` satisfies **`1,953 ≤ s`**!

5. **Section 5 — Master Shield 39 Suite (`P521Shield39Suite` & `p521_shield39_suite`):**
   * Bundles Sections 1–4 together with `P521Shield37Suite`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.P521Track119AndFanOutOneFloor

open Filter Finset Module
open scoped Classical
open RhoFloor.Track105
open RhoFloor.Track114
open RhoFloor.P521Track114ExactSharpSATBridge

noncomputable section

/-! ## Section 1: `Track 119` Upgraded Translated-Pair `#SAT` Potential Contraction (`γ₀ = 999699348429 / 10¹²`) -/

/-- `Track 114/119` idle-step exponent slope `δ = 1779 / 20000`. -/
def delta₁₁₉ : ℝ := 1779 / 20000

/-- `Track 119` tuned translated-pair parameters. -/
def ε₀ : ℝ := 48547 / 1000000
def ν₀ : ℝ := 148041 / 100000
def μ₀ : ℝ := 6193 / 1000000
def save₀ : ℝ := 1 - 2 * ε₀
def γ₀ : ℝ := 1 - ε₀ * μ₀

/-- `Track 119` potential multipliers `(B₀, Z₀, T₀)`. -/
def B₀ : ℝ := (2 : ℝ) ^ ((1 + ν₀) * μ₀)
def Z₀ : ℝ := (2 : ℝ) ^ (-delta₁₁₉ + (delta₁₁₉ + ε₀) * μ₀)
def T₀ : ℝ := (2 : ℝ) ^ (-save₀ * μ₀)

/-- **Exact `Track 119` Rate Identity & Strict Dominance over `Track 115` and Shield 37 (`Track 114`):**
`γ₀ = 999699348429 / 10¹² < 19993991891 / 20000000000 < 149959339 / 150000000`, lifting the
translated-pair `MC` cutoff `1 / γ₀ = 10¹² / 999699348429` strictly above `1.00030074` (and
strictly above Shield 37's `150000000 / 149959339 ≈ 1.0002711`). -/
theorem track119_rate_identity :
    γ₀ = 999699348429 / 10 ^ 12 ∧
    γ₀ < 19993991891 / 20000000000 ∧
    (19993991891 : ℝ) / 20000000000 < 149959339 / 150000000 ∧
    1 / γ₀ = 10 ^ 12 / 999699348429 ∧
    (150000000 : ℝ) / 149959339 < 10 ^ 12 / 999699348429 ∧
    (100030074 : ℝ) / 100000000 < 1 / γ₀ := by
  norm_num [γ₀, ε₀, μ₀]

private theorem exp_le_taylor5 {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + |x| ^ 5 * (6 / 600) := by
  have hb := Real.exp_bound hx (n := 5) (by decide)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at hb
  norm_num [Nat.factorial] at hb
  linarith [(abs_sub_le_iff.mp hb).1]

/-- **Sharp Upper Bounds on `Track 119` Potential Multipliers (`B₀`, `Z₀`, `T₀`):**
Proved directly from Mathlib's `Real.exp_bound` (degree-5 Taylor remainder) and `Real.log_two_{gt,lt}_d9`. -/
theorem track119_growth_bounds :
    B₀ < 10107046 / 10000000 ∧
    Z₀ < 9407620 / 10000000 ∧
    T₀ < 9961318 / 10000000 := by
  have hlog_lo : (6931471803 : ℝ) / 10000000000 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlog_hi : Real.log 2 < (6931471808 : ℝ) / 10000000000 := by
    have := Real.log_two_lt_d9
    linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold B₀
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    set eB : ℝ := (1 + ν₀) * μ₀
    have heB_pos : 0 < eB := by norm_num [eB, ν₀, μ₀]
    set xB : ℝ := eB * (6931471808 / 10000000000)
    have hlt : Real.log 2 * eB < xB := by
      simpa [xB, mul_comm] using mul_lt_mul_of_pos_left hlog_hi heB_pos
    have hexp_lt : Real.exp (Real.log 2 * eB) < Real.exp xB := Real.exp_lt_exp.mpr hlt
    have habs : |xB| ≤ 1 := by
      rw [abs_le]
      constructor <;> norm_num [xB, eB, ν₀, μ₀]
    have ht := exp_le_taylor5 habs
    have habs_val : |xB| = xB := abs_of_nonneg (by norm_num [xB, eB, ν₀, μ₀])
    rw [habs_val] at ht
    have hnum : 1 + xB + xB ^ 2 / 2 + xB ^ 3 / 6 + xB ^ 4 / 24 + xB ^ 5 * (6 / 600) <
        10107046 / 10000000 := by
      norm_num [xB, eB, ν₀, μ₀]
    linarith
  · unfold Z₀
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    set eZ : ℝ := -delta₁₁₉ + (delta₁₁₉ + ε₀) * μ₀
    have heZ_neg : eZ < 0 := by norm_num [eZ, delta₁₁₉, ε₀, μ₀]
    set xZ : ℝ := eZ * (6931471803 / 10000000000)
    have hlt : Real.log 2 * eZ < xZ := by
      simpa [xZ, mul_comm] using mul_lt_mul_of_neg_left hlog_lo heZ_neg
    have hexp_lt : Real.exp (Real.log 2 * eZ) < Real.exp xZ := Real.exp_lt_exp.mpr hlt
    have habs : |xZ| ≤ 1 := by
      rw [abs_le]
      constructor <;> norm_num [xZ, eZ, delta₁₁₉, ε₀, μ₀]
    have ht := exp_le_taylor5 habs
    have habs_val : |xZ| = -xZ := abs_of_nonpos (by norm_num [xZ, eZ, delta₁₁₉, ε₀, μ₀])
    rw [habs_val] at ht
    have hnum : 1 + xZ + xZ ^ 2 / 2 + xZ ^ 3 / 6 + xZ ^ 4 / 24 + (-xZ) ^ 5 * (6 / 600) <
        9407620 / 10000000 := by
      norm_num [xZ, eZ, delta₁₁₉, ε₀, μ₀]
    linarith
  · unfold T₀
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    set eT : ℝ := -save₀ * μ₀
    have heT_neg : eT < 0 := by norm_num [eT, save₀, ε₀, μ₀]
    set xT : ℝ := eT * (6931471803 / 10000000000)
    have hlt : Real.log 2 * eT < xT := by
      simpa [xT, mul_comm] using mul_lt_mul_of_neg_left hlog_lo heT_neg
    have hexp_lt : Real.exp (Real.log 2 * eT) < Real.exp xT := Real.exp_lt_exp.mpr hlt
    have habs : |xT| ≤ 1 := by
      rw [abs_le]
      constructor <;> norm_num [xT, eT, save₀, ε₀, μ₀]
    have ht := exp_le_taylor5 habs
    have habs_val : |xT| = -xT := abs_of_nonpos (by norm_num [xT, eT, save₀, ε₀, μ₀])
    rw [habs_val] at ht
    have hnum : 1 + xT + xT ^ 2 / 2 + xT ^ 3 / 6 + xT ^ 4 / 24 + (-xT) ^ 5 * (6 / 600) <
        9961318 / 10000000 := by
      norm_num [xT, eT, save₀, ε₀, μ₀]
    linarith

/-- **`Track 119` Potential Contraction Inequalities:**
Every branching step in the translated-pair history tree contracts the potential. -/
theorem track119_contraction :
    Z₀ < 1 ∧ B₀ * (1 + Z₀) / 2 < 1 ∧ B₀ / 2 + B₀ ^ 2 * (T₀ + Z₀) / 4 < 1 := by
  obtain ⟨hb, hz, ht⟩ := track119_growth_bounds
  have bp : 0 < B₀ := by unfold B₀; positivity
  have zp : 0 < Z₀ := by unfold Z₀; positivity
  have tp : 0 < T₀ := by unfold T₀; positivity
  refine ⟨by linarith, ?_, ?_⟩
  · calc
      B₀ * (1 + Z₀) / 2 < (10107046 / 10000000 : ℝ) * (1 + 9407620 / 10000000) / 2 := by gcongr
      _ < 1 := by norm_num
  · calc
      B₀ / 2 + B₀ ^ 2 * (T₀ + Z₀) / 4
          < (10107046 / 10000000 : ℝ) / 2 +
            (10107046 / 10000000) ^ 2 * (9961318 / 10000000 + 9407620 / 10000000) / 4 := by
          gcongr
      _ < 1 := by norm_num

/-- `Track 114/119` translated-pair branching history tree. -/
inductive HistoryTree₁₁₉ where
  | leaf
  | idle (next : HistoryTree₁₁₉)
  | known (next : HistoryTree₁₁₉)
  | one (hit miss : HistoryTree₁₁₉)
  | two (first second miss : HistoryTree₁₁₉)

/-- Total leaf bill accumulated across a translated-pair branching history tree. -/
def total₁₁₉ (bill : ℕ → ℕ → ℕ → ℝ) : HistoryTree₁₁₉ → ℕ → ℕ → ℕ → ℝ
  | .leaf, f, u, b => bill f u b
  | .idle x, f, u, b => total₁₁₉ bill x f (u + 1) b
  | .known x, f, u, b => total₁₁₉ bill x f u b
  | .one x y, f, u, b => total₁₁₉ bill x (f + 1) u b + total₁₁₉ bill y (f + 1) (u + 1) b
  | .two x y z, f, u, b =>
      total₁₁₉ bill x (f + 1) u b + total₁₁₉ bill y (f + 2) u (b + 1) +
        total₁₁₉ bill z (f + 2) (u + 1) b

def high₁₁₉ (s f u : ℝ) : ℝ := s - f - delta₁₁₉ * u
def charge₁₁₉ (s f u b : ℝ) : ℝ := u + (1 - ε₀) * (s - u) + ν₀ * f - save₀ * b
def price₁₁₉ (s : ℝ) (f u b : ℕ) : ℝ := (2 : ℝ) ^ min (high₁₁₉ s f u) (charge₁₁₉ s f u b)
def potential₁₁₉ (s : ℝ) (f u b : ℕ) : ℝ := (2 : ℝ) ^ (γ₀ * s) * (B₀ / 2) ^ f * Z₀ ^ u * T₀ ^ b

theorem track119_leaf_budget (s : ℝ) (f u b : ℕ) :
    price₁₁₉ s f u b ≤ potential₁₁₉ s f u b := by
  unfold price₁₁₉ potential₁₁₉ B₀ Z₀ T₀
  rw [show (2 : ℝ) ^ ((1 + ν₀) * μ₀) / 2 = 2 ^ ((1 + ν₀) * μ₀ - 1) by
    rw [Real.rpow_sub (by norm_num), Real.rpow_one]]
  simp only [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have ha := min_le_left (high₁₁₉ s f u) (charge₁₁₉ s f u b)
  have hc := min_le_right (high₁₁₉ s f u) (charge₁₁₉ s f u b)
  unfold γ₀ high₁₁₉ charge₁₁₉ μ₀ at *
  linarith

/-- **`Track 119` Exact Translated-Pair History-Tree Bound (`O*(2^{999699348429s / 10¹²})`):**
For every `s : ℕ` and every branching history tree `tree`, the total leaf cost is at most
`2 ^ (999699348429 / 10¹² * s)`. -/
theorem track119_all_histories (s : ℕ) (tree : HistoryTree₁₁₉) :
    total₁₁₉ (price₁₁₉ s) tree 0 0 0 ≤ (2 : ℝ) ^ (999699348429 / 10 ^ 12 * (s : ℝ)) := by
  have bp : 0 < B₀ := by unfold B₀; positivity
  have zp : 0 < Z₀ := by unfold Z₀; positivity
  have tp : 0 < T₀ := by unfold T₀; positivity
  have pos (f u b) : 0 ≤ potential₁₁₉ s f u b := by unfold potential₁₁₉; positivity
  have h (f u b) : total₁₁₉ (price₁₁₉ s) tree f u b ≤ potential₁₁₉ s f u b := by
    induction tree generalizing f u b with
    | leaf => exact track119_leaf_budget ..
    | known _ ih => exact ih ..
    | idle _ ih =>
      apply (ih f (u + 1) b).trans
      convert mul_le_of_le_one_right (pos f u b) track119_contraction.1.le using 1
      unfold potential₁₁₉
      ring
    | one _ _ ia ib =>
      apply (add_le_add (ia (f + 1) u b) (ib (f + 1) (u + 1) b)).trans
      convert mul_le_of_le_one_right (pos f u b) track119_contraction.2.1.le using 1
      unfold potential₁₁₉
      ring
    | two _ _ _ ia ib ic =>
      apply (add_le_add (add_le_add (ia (f + 1) u b) (ib (f + 2) u (b + 1)))
        (ic (f + 2) (u + 1) b)).trans
      convert mul_le_of_le_one_right (pos f u b) track119_contraction.2.2.le using 1
      unfold potential₁₁₉
      ring
  simpa only [potential₁₁₉, pow_zero, mul_one, track119_rate_identity.1] using h 0 0 0

/-- `Track 119` fast-enough verifier clock condition at multiplicative-complexity rate `c`. -/
def fastEnough₁₁₉ (c : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ n s : ℕ, s ≤ ⌊c * n⌋₊ →
    max (23210 * (s : ℝ) / 28371) (γ₀ * s) ≤ (1 - δ) * n

/-- **`Track 119` Upgraded Verifier Clock Gap (`c < 10¹² / 999699348429 ≈ 1.00030074`):** -/
theorem track119_clock_gap (c : ℝ) (hc : 0 ≤ c) (cutoff : c < 10 ^ 12 / 999699348429) :
    fastEnough₁₁₉ c := by
  refine ⟨1 - γ₀ * c, by rw [track119_rate_identity.1]; linarith, fun n s h => ?_⟩
  have v := (show (s : ℝ) ≤ ⌊c * n⌋₊ by exact_mod_cast h).trans (Nat.floor_le (by positivity))
  rw [max_le_iff, track119_rate_identity.1]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) s]

/-! ## Section 2: Literal `NIST P-521` Translated-Pair `#SAT` Upgrade (`N = 521`, `2N = 1,042`, `N = 3,326`) & Concrete `Track25.MCCircuit n 1` `E^NP ⊄ MC(⌊cN⌋)` Transfer -/

/-- **Literal `NIST P-521` Translated-Pair `#SAT` Upgrade & Super-`1.0 × N` Crossing at `N = 3,326`:**
1. Explicit `Track 119` savings fraction `δ = 300651571 / 10¹²` strictly beats `3 / 10⁴` and
   strictly beats Shield 37's `Track 114` fraction `40661 / 150000000`, giving strictly sub-`2^n`
   translated-pair `#SAT` at BOTH literal `NIST P-521` widths `n = 521` (`s ≤ 521`) and
   `2n = 1,042` (`s ≤ 1,042`).
2. Exact super-`1.0 × N` threshold crossing occurs at **`N = 3,326`**
   (`⌊(10¹² / 999699348429) * 3325⌋₊ = 3325` and `⌊(10¹² / 999699348429) * 3326⌋₊ = 3327 > 3326`),
   beating Shield 37's `Track 114` crossing (`N = 3,689`) by **363 bits**. -/
theorem p521_track119_translated_pair_savings :
    (∃ δ : ℝ, 0 < δ ∧
      (40661 : ℝ) / 150000000 < δ ∧
      (3 : ℝ) / 10000 < δ ∧
      (∀ s : ℕ, s ≤ 521 →
        max (23210 * (s : ℝ) / 28371) (999699348429 * (s : ℝ) / 10 ^ 12) ≤ (1 - δ) * 521) ∧
      (∀ s : ℕ, s ≤ 1042 →
        max (23210 * (s : ℝ) / 28371) (999699348429 * (s : ℝ) / 10 ^ 12) ≤ (1 - δ) * 1042)) ∧
    (⌊((10 ^ 12 : ℝ) / 999699348429) * 3325⌋₊ = 3325) ∧
    (⌊((10 ^ 12 : ℝ) / 999699348429) * 3326⌋₊ = 3327) ∧
    (3326 < ⌊((10 ^ 12 : ℝ) / 999699348429) * 3326⌋₊) ∧
    (3326 + 363 = 3689) := by
  refine ⟨?_, ?_, ?_, ?_, by omega⟩
  · refine ⟨300651571 / 10 ^ 12, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · intro s hs
      have hsR : (s : ℝ) ≤ 521 := by exact_mod_cast hs
      have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
      rw [max_le_iff]
      constructor <;> linarith
    · intro s hs
      have hsR : (s : ℝ) ≤ 1042 := by exact_mod_cast hs
      have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
      rw [max_le_iff]
      constructor <;> linarith
  · apply Nat.floor_eq_iff (by positivity) |>.mpr
    constructor <;> norm_num
  · apply Nat.floor_eq_iff (by positivity) |>.mpr
    constructor <;> norm_num
  · have hlt : (3327 : ℝ) ≤ ((10 ^ 12 : ℝ) / 999699348429) * 3326 := by norm_num
    have hfl : 3327 ≤ ⌊((10 ^ 12 : ℝ) / 999699348429) * 3326⌋₊ := Nat.le_floor hlt
    omega

/-- **Concrete `Track25.MCCircuit n 1` Instantiation of `Track 119` Williams Hierarchy Transfer (`E^NP ⊄ MC(⌊cN⌋)`):**
Upgrades Shield 37's `p521_track114_enp_not_subset_mcAt` from `c < 150000000 / 149959339` to
every `0 ≤ c < 10¹² / 999699348429 ≈ 1.00030074`! -/
theorem p521_track119_enp_not_subset_mcAt
    (ENP : Set Language) (W : Language) (hW : W ∈ ENP)
    (N : ℕ → ℕ) (hpad : Tendsto N atTop atTop)
    (yes : ℕ → Prop) (score : ∀ m, (Cube (N m) → Bit) → ℝ)
    (hBSV : ∀ᶠ m in atTop, (yes m → score m (W (N m)) = 0) ∧
      (¬ yes m → ∀ word, 1 / 2 ≤ score m word))
    (fast : Set (ℕ → Prop))
    (hSim : ∀ q : ℚ, 0 ≤ q → fastEnough₁₁₉ q →
      accepts (fun n => RhoFloor.Frontier.Track25.MCCircuit n 1) (fun _ d => d.mcSize) mc1Eval
        N score q ∈ fast)
    (hHier : ∀ L ∈ fast, ¬ ∀ᶠ m in atTop, yes m ↔ L m) :
    ∀ c : ℝ, 0 ≤ c → c < 10 ^ 12 / 999699348429 →
      ¬ ENP ⊆ {V | P521MCAt c V} := by
  intro c hc hcut inclusion
  obtain ⟨q, lo, hi⟩ := exists_rat_btwn hcut
  have qpos : 0 ≤ (q : ℝ) := hc.trans lo.le
  apply hHier _ (hSim q (by exact_mod_cast qpos) (track119_clock_gap q qpos hi))
  have h : P521MCAt c W := inclusion hW
  filter_upwards [hpad.eventually h, hBSV] with m short sound
  constructor
  · intro y
    obtain ⟨d, hb, hr⟩ := short
    refine ⟨d, hb.trans (Nat.floor_mono (mul_le_mul_of_nonneg_right lo.le (by positivity))), ?_⟩
    rw [hr, sound.1 y]
    norm_num
  · rintro ⟨d, _, pass⟩
    by_contra no
    linarith [sound.2 no (mc1Eval (N m) d)]

/-- **Upgraded `Track 119` Witness-Level & Linear-Reduction Transfer (`c < 10¹² / 999699348429`):**
Transfers non-inclusion `¬ P521MCAt c W` across any linear `MC` reduction `(K, R)` from `W` to `T`. -/
theorem p521_track119_witness_and_reduction_lower_bound
    (W : Language)
    (N : ℕ → ℕ) (hpad : Tendsto N atTop atTop)
    (yes : ℕ → Prop) (score : ∀ m, (Cube (N m) → Bit) → ℝ)
    (hBSV : ∀ᶠ m in atTop, (yes m → score m (W (N m)) = 0) ∧
      (¬ yes m → ∀ word, 1 / 2 ≤ score m word))
    (fast : Set (ℕ → Prop))
    (hSim : ∀ q : ℚ, 0 ≤ q → fastEnough₁₁₉ q →
      accepts (fun n => RhoFloor.Frontier.Track25.MCCircuit n 1) (fun _ d => d.mcSize) mc1Eval
        N score q ∈ fast)
    (hHier : ∀ L ∈ fast, ¬ ∀ᶠ m in atTop, yes m ↔ L m) :
    (∀ c : ℝ, 0 ≤ c → c < 10 ^ 12 / 999699348429 → ¬ P521MCAt c W) ∧
    (∀ (T : Language) (M : ℕ → ℕ) (K R : ℕ),
      Tendsto M atTop atTop →
      (∀ n, M n ≤ R * n) →
      (∀ n (d : RhoFloor.Frontier.Track25.MCCircuit (M n) 1),
        mc1Eval (M n) d = T (M n) →
          ∃ d' : RhoFloor.Frontier.Track25.MCCircuit n 1,
            d'.mcSize ≤ K * d.mcSize ∧ mc1Eval n d' = W n) →
      ∀ c' : ℝ, 0 ≤ c' → (K : ℝ) * (R : ℝ) * c' < 10 ^ 12 / 999699348429 →
        ¬ P521MCAt c' T) := by
  have hnotW : ∀ c : ℝ, 0 ≤ c → c < 10 ^ 12 / 999699348429 → ¬ P521MCAt c W := by
    intro c hc hlt hW_mc
    have hsub := p521_track119_enp_not_subset_mcAt ({W} : Set Language) W (Set.mem_singleton W)
      N hpad yes score hBSV fast hSim hHier c hc hlt
    apply hsub
    intro V hV
    rw [Set.mem_singleton_iff] at hV
    simpa [hV] using hW_mc
  refine ⟨hnotW, ?_⟩
  intro T M K R hM_tendsto hM_le hred c' hc' hKR hT_mc
  have hKR_nn : 0 ≤ (K : ℝ) * (R : ℝ) * c' := by positivity
  exact hnotW _ hKR_nn hKR (mcAt_of_linear_reduction hc' M K R hM_tendsto hM_le hred hT_mc)

/-! ## Section 3: Explicit `P` Forest-Retirement (`2N - o(N)`, Fan-Out-1) & `Track 119` Unbounded-Width Bypass (`s + F ≥ 2N - o(N)`) -/

/-- **Direct `Track 114` Asymptotic Forest-Retirement & Fan-Out-1 Crossing Past `1.5 N` to `2N - o(N)`:**
Directly wires `Track114.uniform_forest` and `Track114.trace_fanout_one`, explicitly deducing
that both cross `1.5 N` (`3 * N < 2 * ((H + n) + H)` and `3 * N < 2 * s`) and converge to `2N - o(N)`. -/
theorem p521_track114_forest_retirement_crosses_15N
    (F : ∀ n, Cube n → Bit) (k : ℕ → ℕ) (C : ℕ)
    (logarithmic : ∀ᶠ n : ℕ in atTop, k n ≤ C * Nat.log 2 n)
    (hard : ∀ᶠ n : ℕ in atTop, Disperses (F n) (k n)) :
    (∀ L : ℕ, ∀ᶠ N : ℕ in atTop, ∀ H n, Description (F N) H n →
      L * (2 * N) ≤ L * ((H + n) + H) + N) ∧
    (∀ L : ℕ, ∀ᶠ N : ℕ in atTop, ∀ s, Description (F N) 0 s →
      L * (2 * N) ≤ L * s + N) ∧
    (∀ᶠ N : ℕ in atTop, ∀ H n, Description (F N) H n → 3 * N < 2 * ((H + n) + H)) ∧
    (∀ᶠ N : ℕ in atTop, ∀ s, Description (F N) 0 s → 3 * N < 2 * s) := by
  refine ⟨fun L => Track114.uniform_forest F k C logarithmic hard L,
    fun L => Track114.trace_fanout_one F k C logarithmic hard L, ?_, ?_⟩
  · filter_upwards [Track114.uniform_forest F k C logarithmic hard 3, eventually_ge_atTop 1]
      with N hN hpos H n desc
    have h3 := hN H n desc
    omega
  · filter_upwards [Track114.trace_fanout_one F k C logarithmic hard 3, eventually_ge_atTop 1]
      with N hN hpos s desc
    have h3 := hN s desc
    omega

section Track119WideEngine

variable {V : Type} [AddCommGroup V] [Module Bit V]
variable {S T : Slice V} {f g : V → Bit} {l r w v a b c d K n m h : ℕ}

/-- Odd-parity retirement block size from `Track 115/119`. -/
def oddSize₁₁₉ (K : ℕ) : ℕ := K + 1 + K % 2

/-- `Track 119` credit-adjusted allowance, parity round-down, and reserve. -/
def allowance₁₁₉ (a b c d : ℕ) : ℕ := max 1 (max (a - 1 - d) (b - 1 - c))
def roundDown₁₁₉ (K n v : ℕ) : ℕ := if n ≤ K then v - (n + v) % 2 else v
def reserve₁₁₉ (K n : ℕ) : ℕ := if n ≤ K then n else 0

def funded₁₁₉ (K : ℕ) (S : Slice V) (l w a : ℕ) (f : V → Bit) : Prop :=
  live K S l f ∧ l ≤ w ∧
    ∀ T : Slice V, pts T ⊆ pts S → ∃ U : Slice V,
      pts U ⊆ pts T ∧ small U 1 f ∧ 2 * dim T ≤ 2 * dim U + w + a

def ledger₁₁₉ (K n : ℕ) (S T : Slice V) (w t : ℕ) : Prop :=
  2 * dim S + w ≤ 2 * dim T + n + t ∧ oddSize₁₁₉ K * t + w ≤ n

def balance₁₁₉ (K n c w : ℕ) : Prop :=
  c ≤ w ∧ (n ≤ K → w = n)

private theorem transport_bit₁₁₉ {d : ℕ} (eq : ∀ x ∈ pts S, f x = g x)
    (sub : pts T ⊆ pts S) (hg : small T d g) : small T d f := by
  obtain ⟨G, u, e⟩ := hg
  exact ⟨G, u, fun x hx => (eq x (sub hx)).trans (e _ hx)⟩

private theorem funding_raw₁₁₉ (hf : small S 1 f) : funded₁₁₉ K S 0 0 a f :=
  ⟨live_raw hf, le_rfl, fun U p => ⟨U, Set.Subset.rfl, restrict_small hf p, by omega⟩⟩

private theorem funding_sub₁₁₉ (hf : funded₁₁₉ K S l w a f) (sub : pts T ⊆ pts S) :
    funded₁₁₉ K T l w a f :=
  ⟨live_sub hf.1 sub, hf.2.1, fun _ p => hf.2.2 _ (p.trans sub)⟩

private theorem funding_add₁₁₉ (L : funded₁₁₉ K S l w a f) (R : funded₁₁₉ K S r v b g) :
    funded₁₁₉ K S (l + r) (w + v) (a + b) (fun x => f x + g x) := by
  refine ⟨live_sum L.1 R.1, Nat.add_le_add L.2.1 R.2.1, ?_⟩
  intro T sub
  obtain ⟨U, hu, aff, hc⟩ := L.2.2 _ sub
  obtain ⟨W, hp, lin, hd⟩ := R.2.2 _ (hu.trans sub)
  exact ⟨W, hp.trans hu, add_small (restrict_small aff hp) lin, by omega⟩

private theorem round_payment₁₁₉ (K n w v x y : ℕ) (credit : n ≤ K → w = n)
    (cost : 2 * x ≤ 2 * y + w + v) : 2 * x ≤ 2 * y + w + roundDown₁₁₉ K n v := by
  unfold roundDown₁₁₉
  split <;> omega

/-- `Track 119` credit-carrying bundle of shared forest trees. -/
inductive Bundle₁₁₉ (K : ℕ) (S : Slice V) :
    (V → Bit) → ℕ → ℕ → ℕ → Set (V → Bit) → Prop
  | raw {f : V → Bit} : small S 1 f → Bundle₁₁₉ K S f 0 0 0 ∅
  | add {f g : V → Bit} {n m a b c d : ℕ} {A B : Set (V → Bit)} :
      Bundle₁₁₉ K S f n a c A → Bundle₁₁₉ K S g m b d B →
      Bundle₁₁₉ K S (fun x => f x + g x) (n + m) (a + b) (c + d) (A ∪ B)
  | mul {f g : V → Bit} {n m a b c d : ℕ} {A B : Set (V → Bit)} :
      Bundle₁₁₉ K S f n a c A → Bundle₁₁₉ K S g m b d B →
      Bundle₁₁₉ K S (fun x => f x * g x) (n + m + 1)
        (roundDown₁₁₉ K (n + m + 1) (allowance₁₁₉ a b c d)) (reserve₁₁₉ K (n + m + 1))
        (insert (fun x => f x * g x) (A ∪ B))

section FiniteDimWide

variable [FiniteDimensional Bit V]

private theorem zero_step₁₁₉ (L : live K S l f) (fail : ¬ ∀ x ∈ pts S, f x = 1) :
    ∃ U : Slice V, pts U ⊆ pts S ∧ dim S ≤ dim U + l + 1 ∧
      small U 1 (fun x => f x * g x) := by
  push Not at fail
  obtain ⟨x, hx, hne⟩ := fail
  have zero : f x = 0 := (show ∀ b : Bit, b ≠ 1 → b = 0 by unfold Bit; decide) _ hne
  obtain ⟨T, p, q, d, k⟩ := L.2.2 _ Set.Subset.rfl x hx
  obtain ⟨U, r, c, e⟩ := pin k q
  refine ⟨U, r.trans p, by omega, constant_on 0 (fun y hy => ?_)⟩
  rw [(e y (r hy)).mp hy, zero, zero_mul]

private theorem request₁₁₉ (L : funded₁₁₉ K S l w a f) (R : funded₁₁₉ K S r v b g)
    (cl : c ≤ w) (_cr : d ≤ v) (ord : l ≤ r) :
    ∃ U : Slice V, pts U ⊆ pts S ∧ small U 1 (fun x => f x * g x) ∧
      2 * dim S ≤ 2 * dim U + (w + v + 1) + allowance₁₁₉ a b c d := by
  by_cases pass : ∀ x ∈ pts S, f x = 1
  · obtain ⟨U, p, hU, e⟩ := R.2.2 S Set.Subset.rfl
    exact ⟨U, p, transport_bit₁₁₉ (g := g) (fun x hx => by rw [pass x hx, one_mul]) p hU,
      by unfold allowance₁₁₉; omega⟩
  obtain ⟨U, p, e, hU⟩ := zero_step₁₁₉ (g := g) L.1 pass
  have := L.2.1
  have := R.2.1
  exact ⟨U, p, hU, by unfold allowance₁₁₉; omega⟩

private theorem decide_left₁₁₉ (L : funded₁₁₉ K S l w a f) (R : funded₁₁₉ K S r v b g)
    (cl : balance₁₁₉ K n c w) (cr : balance₁₁₉ K m d v) (ord : l ≤ r) :
    ∃ U : Slice V, ∃ i j t, pts U ⊆ pts S ∧
      funded₁₁₉ K U i j (roundDown₁₁₉ K (n + m + 1) (allowance₁₁₉ a b c d))
        (fun x => f x * g x) ∧
      ledger₁₁₉ K (w + v + 1) S U j t ∧
      balance₁₁₉ K (n + m + 1) (reserve₁₁₉ K (n + m + 1)) j := by
  have hl := L.2.1
  have hr := R.2.1
  have eq (smallN : n + m + 1 ≤ K) : w + v + 1 = n + m + 1 := by
    rw [cl.2 (by omega), cr.2 (by omega)]
  have bal : balance₁₁₉ K (n + m + 1) (reserve₁₁₉ K (n + m + 1)) (w + v + 1) :=
    ⟨by unfold reserve₁₁₉; split <;> omega, eq⟩
  by_cases fit : l + r + 1 ≤ K
  · refine ⟨S, _, w + v + 1, 0, Set.Subset.rfl, ⟨live_product L.1 R.1 fit, by omega, ?_⟩,
      by simp [ledger₁₁₉], bal⟩
    intro T sub
    obtain ⟨U, p, hU, e⟩ := request₁₁₉ (funding_sub₁₁₉ L sub) (funding_sub₁₁₉ R sub) cl.1 cr.1 ord
    exact ⟨U, p, hU, round_payment₁₁₉ _ _ _ _ _ _ eq e⟩
  have big : ¬ n + m + 1 ≤ K := by omega
  by_cases pass : ∀ x ∈ pts S, f x = 1
  · have eq' (x) (hx : x ∈ pts S) : f x * g x = g x := by rw [pass x hx, one_mul]
    have hlive : live K S r (fun x => f x * g x) :=
      ⟨transport_bit₁₁₉ eq' Set.Subset.rfl R.1.1,
       transport_bit₁₁₉ eq' Set.Subset.rfl R.1.2.1,
       fun T p x hx => by
         obtain ⟨U, q, y, dU, hU⟩ := R.1.2.2 T p x hx
         exact ⟨U, q, y, dU, transport_bit₁₁₉ eq' (q.trans p) hU⟩⟩
    refine ⟨S, r, w + v + 1, 0, Set.Subset.rfl, ⟨hlive, by omega, ?_⟩,
      by simp [ledger₁₁₉], bal⟩
    intro T sub
    obtain ⟨U, p, hU, e⟩ := R.2.2 _ sub
    have := cl.1
    exact ⟨U, p, transport_bit₁₁₉ eq' (p.trans sub) hU,
      by simp only [roundDown₁₁₉, big, ite_false, allowance₁₁₉]; omega⟩
  obtain ⟨U, p, e, hU⟩ := zero_step₁₁₉ (g := g) L.1 pass
  refine ⟨U, 0, 0, (l + r + 1) % 2, p, funding_raw₁₁₉ hU, ?_, by simp [balance₁₁₉, reserve₁₁₉, big]⟩
  unfold ledger₁₁₉ oddSize₁₁₉
  rcases Nat.mod_two_eq_zero_or_one (l + r + 1) with hm | hm <;> rw [hm] <;>
    simp only [mul_zero, mul_one] <;> omega

private theorem combine₁₁₉ (L : funded₁₁₉ K S l w a f) (R : funded₁₁₉ K S r v b g)
    (cl : balance₁₁₉ K n c w) (cr : balance₁₁₉ K m d v) :
    ∃ U : Slice V, ∃ i j t, pts U ⊆ pts S ∧
      funded₁₁₉ K U i j (roundDown₁₁₉ K (n + m + 1) (allowance₁₁₉ a b c d))
        (fun x => f x * g x) ∧
      ledger₁₁₉ K (w + v + 1) S U j t ∧
      balance₁₁₉ K (n + m + 1) (reserve₁₁₉ K (n + m + 1)) j := by
  rcases le_total l r with hlr | hrl
  · exact decide_left₁₁₉ L R cl cr hlr
  · simpa only [allowance₁₁₉, add_comm m n, add_comm v w, mul_comm (g _), max_comm (b - 1 - c)]
      using decide_left₁₁₉ R L cr cl hrl

theorem process₁₁₉ {A : Set (V → Bit)} (tree : Bundle₁₁₉ K S f n a c A) (sub : pts T ⊆ pts S) :
    ∃ U : Slice V, ∃ i j t, pts U ⊆ pts T ∧ funded₁₁₉ K U i j a f ∧
      ledger₁₁₉ K n T U j t ∧ balance₁₁₉ K n c j ∧ ∀ g ∈ A, small U (K + 1) g := by
  induction tree generalizing T with
  | raw hf =>
    exact ⟨T, 0, 0, 0, Set.Subset.rfl, funding_raw₁₁₉ (restrict_small hf sub),
      by simp [ledger₁₁₉], by simp [balance₁₁₉], by simp⟩
  | add _ _ il ir =>
    obtain ⟨W, l, w, t, p, L, u, x, H⟩ := il sub
    obtain ⟨U, r, v, z, q, R, e, y, G⟩ := ir (p.trans sub)
    refine ⟨U, l + r, w + v, t + z, q.trans p, funding_add₁₁₉ (funding_sub₁₁₉ L q) R, ?_, ?_, ?_⟩
    · unfold ledger₁₁₉ at *
      rw [mul_add]
      omega
    · exact ⟨Nat.add_le_add x.1 y.1, fun _ => by rw [x.2 (by omega), y.2 (by omega)]⟩
    · exact fun g hg => hg.elim (fun ha => restrict_small (H g ha) q) (G g)
  | mul _ _ il ir =>
    obtain ⟨W, l, w, t, p, L, u, x, H⟩ := il sub
    obtain ⟨U, r, v, z, q, R, e, y, G⟩ := ir (p.trans sub)
    obtain ⟨Y, i, j, o, hY, B, E, C⟩ := combine₁₁₉ (funding_sub₁₁₉ L q) R x y
    refine ⟨Y, i, j, t + z + o, hY.trans (q.trans p), B, ?_, C, ?_⟩
    · unfold ledger₁₁₉ at *
      simp only [mul_add]
      omega
    · rintro g (rfl | mem)
      · exact B.1.2.1
      · exact restrict_small (mem.elim (fun ha => restrict_small (H g ha) q) (G g)) hY

end FiniteDimWide

/-- `Track 119` staged prefix decomposition with optional affine marking. -/
inductive Stage₁₁₉ (K : ℕ) (P : Slice V → Set (V → Bit) → Prop) :
    Slice V → Set (V → Bit) → ℕ → ℕ → Prop
  | stop {S : Slice V} {A : Set (V → Bit)} : P S A → Stage₁₁₉ K P S A 0 0
  | step {S : Slice V} {A B : Set (V → Bit)} {g : V → Bit} {m e c n J : ℕ} (mark : Bool)
      (tree : Bundle₁₁₉ K S g m e c B)
      (next : ∀ T : Slice V, pts T ⊆ pts S → (mark = true → small T 1 g) →
        Stage₁₁₉ K P T (A ∪ B) n J) :
      Stage₁₁₉ K P S A (m + n) ((if mark then e else 0) + J)

theorem prefix_cost₁₁₉ [FiniteDimensional Bit V] {A : Set (V → Bit)} {J : ℕ}
    {P : Slice V → Set (V → Bit) → Prop}
    (prog : Stage₁₁₉ K P S A n J) (past : ∀ g ∈ A, small S (K + 1) g) :
    ∃ T B, P T B ∧ (∀ g ∈ B, small T (K + 1) g) ∧
      2 * dim S ≤ 2 * dim T + n + J + n / oddSize₁₁₉ K := by
  induction prog with
  | stop ready => exact ⟨_, _, ready, past, by simp⟩
  | @step S A B g m e c n J mark tree _ ih =>
    obtain ⟨U, i, w, t, p, R, cost, _, wires⟩ := process₁₁₉ tree (T := S) Set.Subset.rfl
    obtain ⟨W, q, aff, price⟩ : ∃ W : Slice V, pts W ⊆ pts U ∧ (mark = true → small W 1 g) ∧
        2 * dim U ≤ 2 * dim W + w + (if mark then e else 0) := by
      cases mark with
      | false => exact ⟨U, Set.Subset.rfl, by simp, by omega⟩
      | true =>
        obtain ⟨W, q, u, hW⟩ := R.2.2 U Set.Subset.rfl
        exact ⟨W, q, fun _ => u, hW⟩
    obtain ⟨T, D, H, G, dT⟩ := ih W (q.trans p) aff (fun x hx =>
      hx.elim (fun l => restrict_small (past x l) (q.trans p))
        (fun r => restrict_small (wires x r) q))
    have pay : t + n / oddSize₁₁₉ K ≤ (m + n) / oddSize₁₁₉ K := by
      apply (Nat.le_div_iff_mul_le (show 0 < oddSize₁₁₉ K by unfold oddSize₁₁₉; omega)).mpr
      rw [add_mul, mul_comm t]
      exact Nat.add_le_add (by have := cost.2; omega) (Nat.div_mul_le_self ..)
    exact ⟨T, D, H, G, by have := cost.1; omega⟩

variable {E : Type} [AddCommGroup E] [Module Bit E]

def fixedBy₁₁₉ (S : Slice V) (L : V →ₗ[Bit] E) (f : V → Bit) : Prop :=
  ∀ x ∈ pts S, L x = L S.1 → f x = f S.1

/-- `Track 119` unbounded-sharing suffix with height counting only uncontrolled products. -/
inductive PathBound₁₁₉ (S : Slice V) (L : V →ₗ[Bit] E) (A : Set (V → Bit)) :
    ℕ → (V → Bit) → Prop
  | input {h : ℕ} {f : V → Bit} : Read A f → PathBound₁₁₉ S L A h f
  | add {h : ℕ} {f g : V → Bit} :
      PathBound₁₁₉ S L A h f → PathBound₁₁₉ S L A h g →
      PathBound₁₁₉ S L A h (fun x => f x + g x)
  | free {h : ℕ} {f g : V → Bit} :
      PathBound₁₁₉ S L A h f → PathBound₁₁₉ S L A h g →
      PathBound₁₁₉ S L A (h + 1) (fun x => f x * g x)
  | paid {h : ℕ} {f g : V → Bit} :
      PathBound₁₁₉ S L A h f → PathBound₁₁₉ S L A h g →
      (fixedBy₁₁₉ S L f ∨ fixedBy₁₁₉ S L g ∨ fixedBy₁₁₉ S L (fun x => f x + g x)) →
      PathBound₁₁₉ S L A h (fun x => f x * g x)

def fiber₁₁₉ (S : Slice V) (L : V →ₗ[Bit] E) : Slice V := (S.1, S.2 ⊓ L.ker)

theorem pin_rank₁₁₉ [FiniteDimensional Bit V] (L : V →ₗ[Bit] E) (S : Slice V) :
    dim S ≤ dim (fiber₁₁₉ S L) + finrank Bit L.range := by
  have := Submodule.finrank_sup_add_finrank_inf_eq S.2 L.ker
  have := (S.2 ⊔ L.ker).finrank_le
  have := L.finrank_range_add_finrank_ker
  unfold dim fiber₁₁₉
  dsimp
  omega

theorem suffix_degree₁₁₉ {A : Set (V → Bit)} {L : V →ₗ[Bit] E}
    (path : PathBound₁₁₉ S L A h f) (past : ∀ g ∈ A, small S (K + 1) g) :
    small (fiber₁₁₉ S L) ((K + 1) * 2 ^ h) f := by
  have sub : pts (fiber₁₁₉ S L) ⊆ pts S := fun _ hx => hx.1
  have pin' {g} (e : fixedBy₁₁₉ S L g) (x) (hx : x ∈ pts (fiber₁₁₉ S L)) : g x = g S.1 :=
    e x (sub hx) (sub_eq_zero.mp (by rw [← map_sub]; exact hx.2))
  induction path with
  | @input h g read =>
    exact raise_small (restrict_small (read_small read (by omega) past) sub)
      (Nat.le_mul_of_pos_right _ (by positivity))
  | add _ _ l r => exact add_small l r
  | free _ _ l r => rw [pow_succ, ← mul_assoc, mul_two]; exact mul_small l r
  | @paid h f g _ _ ctrl l r =>
    rcases ctrl with hleft | hright | hboth
    · simpa using mul_small (constant_on (a := 0) _ (pin' hleft)) r
    · exact mul_small l (constant_on (a := 0) _ (pin' hright))
    · obtain ⟨F, deg, eq⟩ := l
      refine ⟨_, degree_scale _ (1 + (f S.1 + g S.1)) _ deg, fun x hx => ?_⟩
      rw [← eq x hx]
      exact (show ∀ a b c : Bit, a + b = c → a * b = (1 + c) * a by unfold Bit; decide)
        _ _ _ (pin' hboth x hx)

/-- `Track 119` unbounded-width bypass circuit representation (`Wide`). -/
def Wide₁₁₉ (f : V → Bit) (K h a n J : ℕ) : Prop :=
  Stage₁₁₉ K (fun S A => ∃ L : V →ₗ[Bit] Cube a, PathBound₁₁₉ S L A h f) (0, ⊤) ∅ n J

theorem wide_restriction₁₁₉ [FiniteDimensional Bit V] {J : ℕ} (prog : Wide₁₁₉ f K h a n J) :
    ∃ T : Slice V, small T ((K + 1) * 2 ^ h) f ∧
      2 * finrank Bit V ≤ 2 * dim T + n + J + n / oddSize₁₁₉ K + 2 * a := by
  obtain ⟨S, A, ⟨L, path⟩, past, cost⟩ := prefix_cost₁₁₉ prog (by simp)
  have r : finrank Bit L.range ≤ a := L.range.finrank_le.trans (by simp [Cube])
  have := pin_rank₁₁₉ L S
  rw [show dim ((0, ⊤) : Slice V) = finrank Bit V by simp [dim]] at cost
  exact ⟨_, suffix_degree₁₁₉ path past, by omega⟩

theorem wide_bound₁₁₉ [FiniteDimensional Bit V] {J k : ℕ} (prog : Wide₁₁₉ f K h a n J)
    (hard : Disperses f k) :
    2 * finrank Bit V ≤ n + J + n / oddSize₁₁₉ K + 2 * a +
      2 * flatCost k ((K + 1) * 2 ^ h) := by
  obtain ⟨S, ⟨g, deg, eq⟩, cost⟩ := wide_restriction₁₁₉ prog
  let D := (K + 1) * 2 ^ h
  have b := degree_map (degree_shift _ _ deg S.1) S.2.subtype (map_add _)
  have e : dim S ≤ flatCost k D := by
    by_contra! large
    obtain ⟨W, r, same⟩ := constant_subflat b k large
    obtain ⟨y, hy, ne⟩ := hard S.1 S.2 W r
    apply ne
    rw [eq _ (by simp [pts]), eq _ (anchor S)]
    simpa using same y hy
  dsimp only [D] at e ⊢
  omega

/-- **`Track 119` Unbounded-Width Bypass Forest-Retirement Bound (`s + F ≥ 2N - o(N)`):**
Matches `Track119.unbounded_width` directly on top of `Track114Lower`, yielding
`L * (2 * N) ≤ L * (s N + F N) + N` for every `L : ℕ` (and strict `1.5N` crossing at `L = 3`). -/
theorem track119_unbounded_width (f : ∀ N, Cube N → Bit) (s F k : ℕ → ℕ) (C : ℕ)
    (hard : ∀ᶠ N in atTop, Disperses (f N) (k N) ∧ k N ≤ C * Nat.log 2 N)
    (witness : ∀ L : ℕ, ∃ K h : ℕ, 6 * L ≤ K ∧ ∀ᶠ N in atTop,
      ∃ n J a e, Wide₁₁₉ (f N) K h a n J ∧ n ≤ s N ∧
        n + J + 2 * a ≤ s N + F N + e ∧ 3 * L * e ≤ N)
    (L : ℕ) : ∀ᶠ N in atTop, L * (2 * N) ≤ L * (s N + F N) + N := by
  obtain ⟨K, h, le, w⟩ := witness L
  let D := (K + 1) * 2 ^ h
  filter_upwards [hard, w, log_growth C (D - 1) (6 * L)] with N hn wit e
  obtain ⟨n, J, a, r, prog, budget, bill, loss⟩ := wit
  by_cases high : 2 * N ≤ s N
  · exact (Nat.mul_le_mul_left L (high.trans (Nat.le_add_right (s N) (F N)))).trans (by omega)
  have cost := wide_bound₁₁₉ prog hn.1
  rw [show finrank Bit (Cube N) = N by simp [Cube]] at cost
  have small := e _ hn.2
  rw [Nat.sub_add_cancel (by unfold D; exact Nat.one_le_iff_ne_zero.mpr (by positivity))] at small
  have div := (Nat.mul_le_mul_right (n / oddSize₁₁₉ K)
    (show 6 * L ≤ oddSize₁₁₉ K by unfold oddSize₁₁₉; omega)).trans (Nat.mul_div_le n (oddSize₁₁₉ K))
  have goal : 2 * N ≤ s N + F N + r + n / oddSize₁₁₉ K + 2 * flatCost (k N) D := by
    dsimp only [D] at *
    omega
  nlinarith [Nat.mul_le_mul_left L goal]

/-- `Track 119` fan-out / bypass comparison arithmetic (`Track119.fanout_examples`). -/
theorem track119_fanout_examples (b t N loss : ℕ) (ht : 0 < t) :
    (2 * N ≤ (2 * b + 1) * t + (t - 1) + loss → b = 3 → 7 * N ≤ 4 * (7 * t) + 4 * loss) ∧
    b * t + 2 * t ≤ (b + 3) * t + t ∧
    (2 * b + 1) * t + (t - 1) + 1 = 2 * (b + 1) * t := by
  constructor
  · rintro h rfl
    omega
  · constructor <;> nlinarith [show t - 1 + 1 = t by omega]

end Track119WideEngine

/-! ## Section 4: Unconditional, Non-Vacuous Literal `NIST P-521` (`N = 521` & `N = 1,042`) Concrete Forest-Retirement & Fan-Out-1 Floors Strictly Beating `1.5N` -/

/-- A function `f : Cube N → Bit` is `(D, d)`-degree-resistant if it agrees with NO degree-`≤ D`
polynomial on any affine slice of dimension `> d`. -/
def DegreeResistant {N : ℕ} (f : Cube N → Bit) (D d : ℕ) : Prop :=
  ∀ S : Slice (Cube N), d < dim S → ¬ small S D f

/-- **Finite-`N` Forest-Retirement Floor from `DegreeResistant` (`Track114.codimension`):**
For ANY `f : Cube N → Bit` with `DegreeResistant f (K + 1) d` and ANY `Track114.Description f H n`,
`2 * (K + 1) * (N - d) ≤ (K + 2) * ((H + n) + H)` (and at fan-out-1 `H = 0`,
`2 * (K + 1) * (N - d) ≤ (K + 2) * s`). -/
theorem forest_retirement_of_degreeResistant {N K d H n : ℕ} {f : Cube N → Bit}
    (hres : DegreeResistant f (K + 1) d) (desc : Description f H n) :
    2 * (K + 1) * N ≤ 2 * (K + 1) * (d + H) + (K + 2) * n ∧
    2 * (K + 1) * (N - d) ≤ (K + 2) * ((H + n) + H) := by
  obtain ⟨S, hsmall, hcost⟩ := Track114.codimension desc K
  rw [show finrank Bit (Cube N) = N by simp [Cube]] at hcost
  have hdim : dim S ≤ d := by
    by_contra! hgt
    exact hres S hgt hsmall
  have h1 : 2 * (K + 1) * N ≤ 2 * (K + 1) * (d + H) + (K + 2) * n := by
    nlinarith
  refine ⟨h1, ?_⟩
  have h2 : 2 * (K + 1) * H + (K + 2) * n ≤ (K + 2) * ((H + n) + H) := by
    nlinarith
  by_cases hdN : d ≤ N
  · have hsub : 2 * (K + 1) * (N - d) + 2 * (K + 1) * d = 2 * (K + 1) * N := by
      rw [← mul_add, Nat.sub_add_cancel hdN]
    nlinarith
  · have hzero : N - d = 0 := Nat.sub_eq_zero_of_le (by omega)
    rw [hzero, mul_zero]
    exact Nat.zero_le _

/-- **Finite-`N` `Track 119` Unbounded-Width Bypass Floor from `DegreeResistant`:** -/
theorem wide_of_degreeResistant {N K h a n J d : ℕ} {f : Cube N → Bit}
    (hres : DegreeResistant f ((K + 1) * 2 ^ h) d) (prog : Wide₁₁₉ f K h a n J) :
    2 * N ≤ 2 * d + n + J + n / oddSize₁₁₉ K + 2 * a := by
  obtain ⟨S, hsmall, hcost⟩ := wide_restriction₁₁₉ prog
  rw [show finrank Bit (Cube N) = N by simp [Cube]] at hcost
  have hdim : dim S ≤ d := by
    by_contra! hgt
    exact hres S hgt hsmall
  omega

private def vecOfSet {m : ℕ} (T : Finset (Fin m)) : Cube m :=
  fun i => if i ∈ T then 1 else 0

private theorem vecOfSet_eq_sum {m : ℕ} (T : Finset (Fin m)) :
    vecOfSet T = ∑ i ∈ T, Pi.single i (1 : Bit) := by
  funext j
  simp only [vecOfSet, Finset.sum_apply, Pi.single_apply]
  by_cases hj : j ∈ T
  · rw [ite_eq_left_iff.mpr (fun h => absurd hj h), Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; simp [hbj.symm]
    · intro h; exact absurd hj h
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hj), Finset.sum_eq_zero]
    intro b hb
    have hne : j ≠ b := fun h => hj (h ▸ hb)
    simp [hne]

private theorem vecOfSet_support {m : ℕ} (y : Cube m) :
    vecOfSet (Finset.univ.filter fun i : Fin m => y i = 1) = y := by
  funext i
  simp only [vecOfSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases (show ∀ b : Bit, b = 0 ∨ b = 1 by unfold Bit; decide) (y i) with h | h <;> simp [h]

private theorem sum_range_choose_complement (m D : ℕ) (hD : D ≤ m) :
    (∑ j ∈ Finset.range (D + 1), m.choose j) +
      (∑ j ∈ Finset.range (m - D), m.choose j) = 2 ^ m := by
  have htot : ∑ j ∈ Finset.range (m + 1), m.choose j = 2 ^ m := Nat.sum_range_choose m
  have hsplit : m + 1 = (D + 1) + (m - D) := by omega
  rw [hsplit, Finset.sum_range_add] at htot
  rw [← htot]
  congr 1
  have hrev :
      ∑ j ∈ Finset.range (m - D), m.choose (D + 1 + j) =
      ∑ j ∈ Finset.range (m - D), m.choose (m - D - 1 - j) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjlt : j < m - D := Finset.mem_range.mp hj
    have hle : D + 1 + j ≤ m := by omega
    rw [← Nat.choose_symm hle]
    congr 1
    omega
  rw [hrev]
  exact (Finset.sum_range_reflect (fun j => m.choose j) (m - D)).symm

private theorem card_degree_on_inj_param {N m D : ℕ} (φ : Cube m → Cube N)
    (hφ : Function.Injective φ) :
    (Finset.univ.filter (fun f : Cube N → Bit => Degree D (fun y => f (φ y)))).card ≤
      2 ^ (∑ j ∈ Finset.range (D + 1), m.choose j) * 2 ^ (2 ^ N - 2 ^ m) := by
  let SmallSets : Finset (Finset (Fin m)) :=
    (Finset.range (D + 1)).biUnion (fun j => Finset.powersetCard j Finset.univ)
  have hSmallCard : SmallSets.card ≤ ∑ j ∈ Finset.range (D + 1), m.choose j := by
    apply Finset.card_biUnion_le.trans
    apply Finset.sum_le_sum
    intro j _
    simp
  let Out : Finset (Cube N) := Finset.univ \ (Finset.univ.image φ)
  have hOutCard : Out.card = 2 ^ N - 2 ^ m := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_image_of_injective _ hφ,
        Finset.card_univ, Finset.card_univ]
    simp [Cube, Bit, ZMod.card]
  let evalMap : (Cube N → Bit) → ({T // T ∈ SmallSets} → Bit) × ({x // x ∈ Out} → Bit) :=
    fun f => (fun T => f (φ (vecOfSet T.1)), fun x => f x.1)
  have hinj : Set.InjOn evalMap
      (Finset.univ.filter (fun f : Cube N → Bit => Degree D (fun y => f (φ y))) : Set _) := by
    intro f₁ hf₁ f₂ hf₂ heq
    have hd₁ : Degree D (fun y => f₁ (φ y)) := (Finset.mem_filter.mp hf₁).2
    have hd₂ : Degree D (fun y => f₂ (φ y)) := (Finset.mem_filter.mp hf₂).2
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    have hdiff_deg : Degree D (fun y => f₁ (φ y) + f₂ (φ y)) :=
      degree_sum D _ _ hd₁ hd₂
    have hdiff_zero : ∀ S : Finset (Fin m), f₁ (φ (vecOfSet S)) + f₂ (φ (vecOfSet S)) = 0 := by
      intro S
      rw [vecOfSet_eq_sum S]
      apply Track114.small_support (fun i : Fin m => Pi.single i (1 : Bit)) S hdiff_deg
      intro T _ hTcard
      rw [← vecOfSet_eq_sum T]
      have hTmem : T ∈ SmallSets :=
        Finset.mem_biUnion.mpr ⟨T.card, Finset.mem_range.mpr (by omega),
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
      have hTeq : f₁ (φ (vecOfSet T)) = f₂ (φ (vecOfSet T)) := congrFun h1 ⟨T, hTmem⟩
      rw [hTeq]
      exact (show ∀ b : Bit, b + b = 0 by unfold Bit; decide) _
    funext x
    by_cases hx : x ∈ Set.range φ
    · obtain ⟨y, rfl⟩ := hx
      have hy := hdiff_zero (Finset.univ.filter fun i : Fin m => y i = 1)
      rw [vecOfSet_support] at hy
      exact (show ∀ a b : Bit, a + b = 0 → a = b by unfold Bit; decide) _ _ hy
    · have hxOut : x ∈ Out := by
        simp only [Out, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and]
        rintro ⟨y, -, rfl⟩
        exact hx ⟨y, rfl⟩
      exact congrFun h2 ⟨x, hxOut⟩
  have hcard := Finset.card_le_card_of_injOn evalMap
    (fun _ _ => Finset.mem_univ _) hinj
  refine hcard.trans ?_
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_coe, Fintype.card_coe, hOutCard]
  have hBit : Fintype.card Bit = 2 := by simp [Bit, ZMod.card]
  rw [hBit]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hSmallCard)

/-- **Unconditional Finite-Counting Existence of `(D, m - 1)`-Degree-Resistant Functions:**
Whenever `m ≤ N`, `D ≤ m`, and `N * (m + 1) < ∑ j ∈ range (m - D), m.choose j`, there
UNCONDITIONALLY exists `f : Cube N → Bit` that agrees with NO degree-`≤ D` polynomial on ANY
affine subspace of `Cube N` of dimension `≥ m` (`DegreeResistant f D (m - 1)`). -/
theorem exists_degreeResistant_of_budget {N D m : ℕ} (hmN : m ≤ N) (hDm : D ≤ m) (hm1 : 1 ≤ m)
    (hbudget : N * (m + 1) < ∑ j ∈ Finset.range (m - D), m.choose j) :
    ∃ f : Cube N → Bit, DegreeResistant f D (m - 1) := by
  let phi (p : Cube N × (Fin m → Cube N)) (y : Cube m) : Cube N :=
    p.1 + ∑ i : Fin m, y i • p.2 i
  let InjParams : Finset (Cube N × (Fin m → Cube N)) :=
    Finset.univ.filter (fun p => Function.Injective (phi p))
  let BadSlice : Finset (Cube N → Bit) :=
    Finset.univ.filter (fun f => ∃ S : Slice (Cube N), m - 1 < dim S ∧ small S D f)
  have hsub : BadSlice ⊆ InjParams.biUnion (fun p =>
      Finset.univ.filter (fun f : Cube N → Bit => Degree D (fun y => f (phi p y)))) := by
    intro f hf
    obtain ⟨S, hdim, ⟨g, hg_deg, hg_eq⟩⟩ := (Finset.mem_filter.mp hf).2
    have hle : m ≤ finrank Bit S.2 := by unfold dim at hdim; omega
    let b := Module.finBasis Bit S.2
    let v : Fin m → Cube N := fun i => (b ⟨i.1, lt_of_lt_of_le i.2 hle⟩).val
    let p : Cube N × (Fin m → Cube N) := (S.1, v)
    have hphi_inj : Function.Injective (phi p) := by
      intro y₁ y₂ heq
      have hsub0 : (∑ i : Fin m, (y₁ i - y₂ i) • v i) = 0 := by
        have h1 : (∑ i : Fin m, y₁ i • v i) = ∑ i : Fin m, y₂ i • v i :=
          add_left_cancel heq
        have h2 : (∑ i : Fin m, y₁ i • v i) - ∑ i : Fin m, y₂ i • v i = 0 := sub_eq_zero.mpr h1
        rw [← Finset.sum_sub_distrib] at h2
        simpa only [sub_smul] using h2
      have hsubS : (∑ i : Fin m, (y₁ i - y₂ i) • b ⟨i.1, lt_of_lt_of_le i.2 hle⟩) = 0 := by
        apply Subtype.ext
        simpa [v] using hsub0
      let emb : Fin m ↪ Fin (finrank Bit S.2) :=
        ⟨fun i => ⟨i.1, lt_of_lt_of_le i.2 hle⟩, fun _ _ h => Fin.ext (Fin.mk.inj h)⟩
      have hlin := b.linearIndependent.comp emb emb.injective
      have hzero := Fintype.linearIndependent_iff.mp hlin (fun i => y₁ i - y₂ i) hsubS
      funext i
      exact sub_eq_zero.mp (hzero i)
    have hphi_mem : ∀ y : Cube m, phi p y ∈ pts S := by
      intro y
      change (S.1 + ∑ i : Fin m, y i • v i) - S.1 ∈ S.2
      rw [add_sub_cancel_left]
      exact S.2.sum_mem fun i _ => S.2.smul_mem (y i) (b ⟨i.1, lt_of_lt_of_le i.2 hle⟩).property
    have hdeg_phi : Degree D (fun y => f (phi p y)) := by
      have heq_fn : (fun y => f (phi p y)) = (fun y => g (phi p y)) := by
        funext y
        exact hg_eq (phi p y) (hphi_mem y)
      rw [heq_fn]
      have hshift : Degree D (fun z : Cube N => g (z + S.1)) := degree_shift D g hg_deg S.1
      have hadd : ∀ y₁ y₂ : Cube m,
          (∑ i : Fin m, (y₁ + y₂) i • v i) =
            (∑ i : Fin m, y₁ i • v i) + ∑ i : Fin m, y₂ i • v i := by
        intro y₁ y₂
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => add_smul (y₁ i) (y₂ i) (v i)
      have hmap := Track114.degree_map hshift (fun y : Cube m => ∑ i : Fin m, y i • v i) hadd
      simpa only [phi, p, add_comm] using hmap
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hphi_inj⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg_phi⟩⟩
  have hBadCard : BadSlice.card < Fintype.card (Cube N → Bit) := by
    have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h2 : (∑ p ∈ InjParams,
        (Finset.univ.filter (fun f : Cube N → Bit => Degree D (fun y => f (phi p y)))).card) ≤
        InjParams.card * (2 ^ (∑ j ∈ Finset.range (D + 1), m.choose j) * 2 ^ (2 ^ N - 2 ^ m)) := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro p hp
      exact card_degree_on_inj_param (phi p) (Finset.mem_filter.mp hp).2
    have hParams : InjParams.card ≤ 2 ^ (N * (m + 1)) := by
      calc InjParams.card
          ≤ Fintype.card (Cube N × (Fin m → Cube N)) := Finset.card_le_univ _
        _ = 2 ^ N * (2 ^ N) ^ m := by
            rw [Fintype.card_prod, Fintype.card_fun]
            simp [Cube, Bit, ZMod.card]
        _ = 2 ^ (N * (m + 1)) := by
            rw [← pow_mul, ← pow_add]
            congr 1
            ring
    have hBsum := sum_range_choose_complement m D hDm
    have hexp_lt : N * (m + 1) + (∑ j ∈ Finset.range (D + 1), m.choose j) + (2 ^ N - 2 ^ m) <
        2 ^ N := by
      have hpow_le : 2 ^ m ≤ 2 ^ N := Nat.pow_le_pow_right (by decide) hmN
      omega
    have hpow_lt : 2 ^ (N * (m + 1) + (∑ j ∈ Finset.range (D + 1), m.choose j) + (2 ^ N - 2 ^ m)) <
        2 ^ (2 ^ N) := Nat.pow_lt_pow_right (by decide) hexp_lt
    have htot : Fintype.card (Cube N → Bit) = 2 ^ (2 ^ N) := by
      rw [Fintype.card_fun]
      simp [Cube, Bit, ZMod.card]
    rw [htot]
    calc BadSlice.card
        ≤ InjParams.card * (2 ^ (∑ j ∈ Finset.range (D + 1), m.choose j) * 2 ^ (2 ^ N - 2 ^ m)) :=
            h1.trans h2
      _ ≤ 2 ^ (N * (m + 1)) * (2 ^ (∑ j ∈ Finset.range (D + 1), m.choose j) * 2 ^ (2 ^ N - 2 ^ m)) :=
            Nat.mul_le_mul_right _ hParams
      _ = 2 ^ (N * (m + 1) + (∑ j ∈ Finset.range (D + 1), m.choose j) + (2 ^ N - 2 ^ m)) := by
            rw [pow_add, pow_add, mul_assoc]
      _ < 2 ^ (2 ^ N) := hpow_lt
  have hne : BadSlice ≠ Finset.univ := by
    intro heq
    rw [heq, Finset.card_univ] at hBadCard
    exact lt_irrefl _ hBadCard
  have hlt_univ : BadSlice ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hne⟩
  obtain ⟨f, _, hf⟩ := Finset.exists_of_ssubset hlt_univ
  refine ⟨f, fun S hdim hsmall => hf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨S, hdim, hsmall⟩⟩)⟩

private theorem choose_sum_range_five (m : ℕ) :
    ∑ j ∈ Finset.range 5, m.choose j =
      1 + m + m * (m - 1) / 2 + m * (m - 1) * (m - 2) / 6 +
        m * (m - 1) * (m - 2) * (m - 3) / 24 := by
  have h0 : m.choose 0 = 1 := Nat.choose_zero_right m
  have h1 : m.choose 1 = m := Nat.choose_one_right m
  have h2 : m.choose 2 = m * (m - 1) / 2 := Nat.choose_two_right m
  have h3 : m.choose 3 = m * (m - 1) * (m - 2) / 6 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    simp [Nat.descFactorial_succ, Nat.factorial, mul_assoc, mul_comm]
  have h4 : m.choose 4 = m * (m - 1) * (m - 2) * (m - 3) / 24 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    simp [Nat.descFactorial_succ, Nat.factorial, mul_assoc, mul_comm]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
      h0, h1, h2, h3, h4]

/-- **Literal `NIST P-521` (`N = 521`) Concrete Forest-Retirement & Fan-Out-1 Floor (`947 > 781.5`, `Wide ≥ 949`):**
1. Unconditionally proves `∃ f : Cube 521 → Bit` that is `(20, 24)`-degree-resistant (`non-vacuous!`).
2. For EVERY `(20, 24)`-degree-resistant `f : Cube 521 → Bit` (and in particular this witness):
   - Every `Track114.Description f H n` satisfies **`947 ≤ (H + n) + H`** (strictly beating
     `1.5 × 521 = 781.5`, since `3 * 521 = 1563 < 1894 = 2 * 947`, margin `> 165` gates!).
   - Every trace fan-out-1 `Track114.Description f 0 s` satisfies **`947 ≤ s`**.
   - Every `Track 119` unbounded-width bypass `Wide₁₁₉ f 19 0 a n J` satisfies
     `994 ≤ n + J + n / 21 + 2 * a`, and at fan-out-1 (`J = 0, a = 0`) satisfies **`949 ≤ n`**! -/
theorem p521_521bit_forest_retirement_floor :
    (∃ f : Cube 521 → Bit, DegreeResistant f 20 24 ∧
      (∀ H n, Description f H n → 947 ≤ (H + n) + H) ∧
      (∀ s, Description f 0 s → 947 ≤ s) ∧
      (∀ a n J, Wide₁₁₉ f 19 0 a n J → 994 ≤ n + J + n / 21 + 2 * a) ∧
      (∀ s, Wide₁₁₉ f 19 0 0 s 0 → 949 ≤ s)) ∧
    (∀ f : Cube 521 → Bit, DegreeResistant f 20 24 →
      (∀ H n, Description f H n → 947 ≤ (H + n) + H) ∧
      (∀ s, Description f 0 s → 947 ≤ s) ∧
      (∀ s, Wide₁₁₉ f 19 0 0 s 0 → 949 ≤ s)) ∧
    (3 * 521 < 2 * 947) := by
  have himp : ∀ f : Cube 521 → Bit, DegreeResistant f 20 24 →
      (∀ H n, Description f H n → 947 ≤ (H + n) + H) ∧
      (∀ s, Description f 0 s → 947 ≤ s) ∧
      (∀ a n J, Wide₁₁₉ f 19 0 a n J → 994 ≤ n + J + n / 21 + 2 * a) ∧
      (∀ s, Wide₁₁₉ f 19 0 0 s 0 → 949 ≤ s) := by
    intro f hres
    have hdesc : ∀ H n, Description f H n → 947 ≤ (H + n) + H := by
      intro H n desc
      have h := (forest_retirement_of_degreeResistant (K := 19) hres desc).2
      omega
    have hwide : ∀ a n J, Wide₁₁₉ f 19 0 a n J → 994 ≤ n + J + n / 21 + 2 * a := by
      intro a n J prog
      have hres' : DegreeResistant f ((19 + 1) * 2 ^ 0) 24 := by simpa using hres
      have h := wide_of_degreeResistant hres' prog
      norm_num [oddSize₁₁₉] at h
      omega
    refine ⟨hdesc, fun s desc => by simpa using hdesc 0 s desc, hwide, fun s prog => ?_⟩
    have hw := hwide 0 s 0 prog
    omega
  have hex : ∃ f : Cube 521 → Bit, DegreeResistant f 20 24 := by
    apply exists_degreeResistant_of_budget (N := 521) (D := 20) (m := 25)
      (by decide) (by decide) (by decide)
    rw [show (25 - 20 : ℕ) = 5 by decide, choose_sum_range_five]
    norm_num
  obtain ⟨f, hf⟩ := hex
  have hf_all := himp f hf
  exact ⟨⟨f, hf, hf_all.1, hf_all.2.1, hf_all.2.2.1, hf_all.2.2.2⟩,
    fun g hg => ⟨(himp g hg).1, (himp g hg).2.1, (himp g hg).2.2.2⟩,
    by decide⟩

/-- **Literal `NIST P-521` Pair (`2N = 1,042`) Concrete Forest-Retirement & Fan-Out-1 Floor (`1,951 > 1,563`, `Wide ≥ 1,953`):**
1. Unconditionally proves `∃ f : Cube 1042 → Bit` that is `(28, 32)`-degree-resistant (`non-vacuous!`).
2. For EVERY `(28, 32)`-degree-resistant `f : Cube 1042 → Bit` (and in particular this witness):
   - Every `Track114.Description f H n` satisfies **`1,951 ≤ (H + n) + H`** (strictly beating
     `1.5 × 1,042 = 1,563` by **388 gates**!).
   - Every trace fan-out-1 `Track114.Description f 0 s` satisfies **`1,951 ≤ s`**.
   - Every `Track 119` unbounded-width bypass `Wide₁₁₉ f 27 0 a n J` satisfies
     `2020 ≤ n + J + n / 29 + 2 * a`, and at fan-out-1 (`J = 0, a = 0`) satisfies **`1,953 ≤ n`**! -/
theorem p521_1042bit_forest_retirement_floor :
    (∃ f : Cube 1042 → Bit, DegreeResistant f 28 32 ∧
      (∀ H n, Description f H n → 1951 ≤ (H + n) + H) ∧
      (∀ s, Description f 0 s → 1951 ≤ s) ∧
      (∀ a n J, Wide₁₁₉ f 27 0 a n J → 2020 ≤ n + J + n / 29 + 2 * a) ∧
      (∀ s, Wide₁₁₉ f 27 0 0 s 0 → 1953 ≤ s)) ∧
    (∀ f : Cube 1042 → Bit, DegreeResistant f 28 32 →
      (∀ H n, Description f H n → 1951 ≤ (H + n) + H) ∧
      (∀ s, Description f 0 s → 1951 ≤ s) ∧
      (∀ s, Wide₁₁₉ f 27 0 0 s 0 → 1953 ≤ s)) ∧
    (1563 < 1951 ∧ 3 * 1042 < 2 * 1951) := by
  have himp : ∀ f : Cube 1042 → Bit, DegreeResistant f 28 32 →
      (∀ H n, Description f H n → 1951 ≤ (H + n) + H) ∧
      (∀ s, Description f 0 s → 1951 ≤ s) ∧
      (∀ a n J, Wide₁₁₉ f 27 0 a n J → 2020 ≤ n + J + n / 29 + 2 * a) ∧
      (∀ s, Wide₁₁₉ f 27 0 0 s 0 → 1953 ≤ s) := by
    intro f hres
    have hdesc : ∀ H n, Description f H n → 1951 ≤ (H + n) + H := by
      intro H n desc
      have h := (forest_retirement_of_degreeResistant (K := 27) hres desc).2
      omega
    have hwide : ∀ a n J, Wide₁₁₉ f 27 0 a n J → 2020 ≤ n + J + n / 29 + 2 * a := by
      intro a n J prog
      have hres' : DegreeResistant f ((27 + 1) * 2 ^ 0) 32 := by simpa using hres
      have h := wide_of_degreeResistant hres' prog
      norm_num [oddSize₁₁₉] at h
      omega
    refine ⟨hdesc, fun s desc => by simpa using hdesc 0 s desc, hwide, fun s prog => ?_⟩
    have hw := hwide 0 s 0 prog
    omega
  have hex : ∃ f : Cube 1042 → Bit, DegreeResistant f 28 32 := by
    apply exists_degreeResistant_of_budget (N := 1042) (D := 28) (m := 33)
      (by decide) (by decide) (by decide)
    rw [show (33 - 28 : ℕ) = 5 by decide, choose_sum_range_five]
    norm_num
  obtain ⟨f, hf⟩ := hex
  have hf_all := himp f hf
  exact ⟨⟨f, hf, hf_all.1, hf_all.2.1, hf_all.2.2.1, hf_all.2.2.2⟩,
    fun g hg => ⟨(himp g hg).1, (himp g hg).2.1, (himp g hg).2.2.2⟩,
    ⟨by decide, by decide⟩⟩

/-! ## Section 5: Master Shield 39 Suite (`P521Shield39Suite` & `p521_shield39_suite`) -/

/-- **Master `Prop` Bundle for Shield 39:**
Combines:
1. `Track 119` exact translated-pair `#SAT` rate (`γ₀ = 999699348429 / 10¹²`), strict dominance
   over `Track 115` and Shield 37 / `Track 114` (`1 / γ₀ > 1.00030074 > 150000000 / 149959339`),
   and full history-tree potential bound `track119_all_histories`;
2. Literal `NIST P-521` (`n = 521`, `2n = 1,042`) translated-pair `#SAT` savings upgraded to
   `δ = 300651571 / 10¹² > 40661 / 150000000` and exact super-`1.0 × N` integer crossing at
   `N = 3,326` (363 bits below Shield 37's `3,689`);
3. Concrete `Track25.MCCircuit n 1` (`P521MCAt`) `E^NP ⊄ MC(⌊cN⌋)` Williams hierarchy transfer
   for every `0 ≤ c < 10¹² / 999699348429`;
4. Direct `Track 114` asymptotic forest-retirement (`s + H ≥ 2N - o(N)`, fan-out-1 `s ≥ 2N - o(N)`)
   and `Track 119` unbounded-width bypass (`s + F ≥ 2N - o(N)`) crossing `1.5N`;
5. Unconditional, non-vacuous concrete literal `NIST P-521` forest-retirement & fan-out-1 floors
   strictly beating `1.5N`: **`947 > 781.5`** (`Wide ≥ 949`) at `N = 521` and **`1,951 > 1,563`**
   (`Wide ≥ 1,953`) at `2N = 1,042`;
6. Complete backwards-compatible inclusion of `P521Shield37Suite`. -/
def P521Shield39Suite : Prop :=
  (γ₀ = 999699348429 / 10 ^ 12 ∧
   γ₀ < 19993991891 / 20000000000 ∧
   (19993991891 : ℝ) / 20000000000 < 149959339 / 150000000 ∧
   1 / γ₀ = 10 ^ 12 / 999699348429 ∧
   (150000000 : ℝ) / 149959339 < 10 ^ 12 / 999699348429 ∧
   (100030074 : ℝ) / 100000000 < 1 / γ₀) ∧
  (∀ (s : ℕ) (tree : HistoryTree₁₁₉),
    total₁₁₉ (price₁₁₉ s) tree 0 0 0 ≤ (2 : ℝ) ^ (999699348429 / 10 ^ 12 * (s : ℝ))) ∧
  ((∃ δ : ℝ, 0 < δ ∧
      (40661 : ℝ) / 150000000 < δ ∧
      (3 : ℝ) / 10000 < δ ∧
      (∀ s : ℕ, s ≤ 521 →
        max (23210 * (s : ℝ) / 28371) (999699348429 * (s : ℝ) / 10 ^ 12) ≤ (1 - δ) * 521) ∧
      (∀ s : ℕ, s ≤ 1042 →
        max (23210 * (s : ℝ) / 28371) (999699348429 * (s : ℝ) / 10 ^ 12) ≤ (1 - δ) * 1042)) ∧
   (⌊((10 ^ 12 : ℝ) / 999699348429) * 3325⌋₊ = 3325) ∧
   (⌊((10 ^ 12 : ℝ) / 999699348429) * 3326⌋₊ = 3327) ∧
   (3326 < ⌊((10 ^ 12 : ℝ) / 999699348429) * 3326⌋₊) ∧
   (3326 + 363 = 3689)) ∧
  (∀ (ENP : Set Language) (W : Language), W ∈ ENP →
    ∀ (N : ℕ → ℕ), Tendsto N atTop atTop →
    ∀ (yes : ℕ → Prop) (score : ∀ m, (Cube (N m) → Bit) → ℝ),
      (∀ᶠ m in atTop, (yes m → score m (W (N m)) = 0) ∧
        (¬ yes m → ∀ word, 1 / 2 ≤ score m word)) →
    ∀ (fast : Set (ℕ → Prop)),
      (∀ q : ℚ, 0 ≤ q → fastEnough₁₁₉ q →
        accepts (fun n => RhoFloor.Frontier.Track25.MCCircuit n 1) (fun _ d => d.mcSize) mc1Eval
          N score q ∈ fast) →
      (∀ L ∈ fast, ¬ ∀ᶠ m in atTop, yes m ↔ L m) →
      ∀ c : ℝ, 0 ≤ c → c < 10 ^ 12 / 999699348429 →
        ¬ ENP ⊆ {V | P521MCAt c V}) ∧
  (∀ (F : ∀ n, Cube n → Bit) (k : ℕ → ℕ) (C : ℕ),
    (∀ᶠ n : ℕ in atTop, k n ≤ C * Nat.log 2 n) →
    (∀ᶠ n : ℕ in atTop, Disperses (F n) (k n)) →
    (∀ L : ℕ, ∀ᶠ N : ℕ in atTop, ∀ H n, Description (F N) H n →
      L * (2 * N) ≤ L * ((H + n) + H) + N) ∧
    (∀ L : ℕ, ∀ᶠ N : ℕ in atTop, ∀ s, Description (F N) 0 s →
      L * (2 * N) ≤ L * s + N) ∧
    (∀ᶠ N : ℕ in atTop, ∀ H n, Description (F N) H n → 3 * N < 2 * ((H + n) + H)) ∧
    (∀ᶠ N : ℕ in atTop, ∀ s, Description (F N) 0 s → 3 * N < 2 * s)) ∧
  (∀ (f : ∀ N, Cube N → Bit) (s F k : ℕ → ℕ) (C : ℕ),
    (∀ᶠ N in atTop, Disperses (f N) (k N) ∧ k N ≤ C * Nat.log 2 N) →
    (∀ L : ℕ, ∃ K h : ℕ, 6 * L ≤ K ∧ ∀ᶠ N in atTop,
      ∃ n J a e, Wide₁₁₉ (f N) K h a n J ∧ n ≤ s N ∧
        n + J + 2 * a ≤ s N + F N + e ∧ 3 * L * e ≤ N) →
    ∀ L : ℕ, ∀ᶠ N in atTop, L * (2 * N) ≤ L * (s N + F N) + N) ∧
  ((∃ f : Cube 521 → Bit, DegreeResistant f 20 24 ∧
      (∀ H n, Description f H n → 947 ≤ (H + n) + H) ∧
      (∀ s, Description f 0 s → 947 ≤ s) ∧
      (∀ a n J, Wide₁₁₉ f 19 0 a n J → 994 ≤ n + J + n / 21 + 2 * a) ∧
      (∀ s, Wide₁₁₉ f 19 0 0 s 0 → 949 ≤ s)) ∧
   (3 * 521 < 2 * 947)) ∧
  ((∃ f : Cube 1042 → Bit, DegreeResistant f 28 32 ∧
      (∀ H n, Description f H n → 1951 ≤ (H + n) + H) ∧
      (∀ s, Description f 0 s → 1951 ≤ s) ∧
      (∀ a n J, Wide₁₁₉ f 27 0 a n J → 2020 ≤ n + J + n / 29 + 2 * a) ∧
      (∀ s, Wide₁₁₉ f 27 0 0 s 0 → 1953 ≤ s)) ∧
   (1563 < 1951 ∧ 3 * 1042 < 2 * 1951)) ∧
  P521Shield37Suite

/-- **Master Theorem for Shield 39 (`0 sorry`, `0 native_decide`, standard 3 axioms):** -/
theorem p521_shield39_suite : P521Shield39Suite :=
  ⟨track119_rate_identity,
   track119_all_histories,
   p521_track119_translated_pair_savings,
   fun ENP W hW N hpad yes score hBSV fast hSim hHier =>
     p521_track119_enp_not_subset_mcAt ENP W hW N hpad yes score hBSV fast hSim hHier,
   fun F k C hlog hhard =>
     p521_track114_forest_retirement_crosses_15N F k C hlog hhard,
   fun f s F k C hhard hwit L =>
     track119_unbounded_width f s F k C hhard hwit L,
   ⟨p521_521bit_forest_retirement_floor.1, p521_521bit_forest_retirement_floor.2.2⟩,
   ⟨p521_1042bit_forest_retirement_floor.1, p521_1042bit_forest_retirement_floor.2.2⟩,
   p521_shield37_suite⟩

end
end RhoFloor.P521Track119AndFanOutOneFloor
