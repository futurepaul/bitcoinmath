module

public import RhoFloor.P521FrontierSharpSATBreakthrough

/-!
# Shield 51 — Seam 34A Port: Sharp Single-Output (`23242/28433`), Gear-Train Hidden-State
Translated-Pair Clock (`γ₅₁ = 399797/400000`, `N = 1,970` Crossing), Multi-Column Contraction,
and the `1.01N` CAPP Threshold — a Direct Drop-In Upgrade to Shield 42

This module ports the exact rational / real inequalities and the contraction proofs of
**Seam 34A** (`rhofloor/sketches/blueprints/seam_34a_gear_train_state_contraction_and_1p01n_capp_threshold/`)
into zero-axiom Lean, strictly beating Shield 42 (`RhoFloor.P521FrontierSharpSATBreakthrough`)
on both Williams exact-`#SAT` fronts, while keeping the same honest interface model.

Every real bound `2 ^ e < q` (or `q < 2 ^ e`) below is derived from an **exact integer power
certificate** `den ^ k < 2 ^ j * num ^ k` (etc.) checked by the kernel with `decide +kernel` — the
same integer certificates as `probe_seam34a.py`'s `upper()` — through three tiny generic lemmas
(`two_rpow_lt_of_cert`, `two_rpow_neg_lt_of_cert`, `lt_two_rpow_of_cert`). No Taylor slop, no
`native_decide`, no custom axioms.

1. **Section 1 — Single-output exact `#SAT` dispatch (`23242 / 28433 ≈ 0.8174305`):**
   * Seam 34A §2.1 three-group enumeration alternative `(2)`: `7 ^ 125 < 2 ^ 351` gives
     `k - c (k - M/3)₊` with `c = 12/125` (`triangle_cost₅₁`); unary recursion `3 ^ 200 < 2 ^ 317`
     gives `d = 317/800` (`unary_recursion₅₁`); the two together fit `a k + b m`
     (`unary_convex₅₁`, the Seam 34A analogue of `unary_convex₄₂`).
   * Seam 34A §2.2 recursion-node budget `price₅₁ k m h = x k + (a - x)(m + h) + b m` with
     `(a, b, x) = (11528, 3281, 8433) / 20000`, exact split losses (`split_prices₅₁`), the binary
     budget fit (`binary_budget₅₁`), and all three branching inequalities from integer certificates:
     `2^{-(x+b)} + 2^{-(2x+a+b)} < 1` (`rank_three_price₅₁`), `2^{-(a+b)} + 2^{-(2a+b)} < 1`
     (`binary_split_price₅₁`), `2^{-p} + 2^{-2p} < 1` with `p = 2777/4000` (`pair_split_price₅₁`).
   * Exact dual line `(3)`: `price₅₁ (3m - D) m 0 = (a + b + 2x) m - x D`, single-program
     specialisation `D = m + r`, and the dispatch
     **`min r (price₅₁ (2m - r) m 0) ≤ (23242 / 28433) m`** (`single_output_dispatch₅₁`),
     strictly beating Shield 42's `72531 / 88660` and Track 114's `23210 / 28371`
     (inverse cutoff `28433 / 23242 ∈ (1.2233456, 1.2233457)` vs `88660 / 72531 ≈ 1.2223739`).
   * Cyclic systems (`18193 / 20000`): pair dispatch (`pairs_dispatch₅₁`) and root dispatch at the
     `D = 1.599 m` ratio (`cyclic_dispatch₅₁`).
   * Literal `NIST P-521` single-output bounds: `n = 521` (`< 425.89` vs Shield 42's `426.22`),
     `s ≤ 636` (`< 519.89` vs `520.30`), `2n = 1,042` (`< 851.77` vs `852.44`), `s = 1,053`
     (`< 860.76` vs `861.44`).

2. **Section 2 — Translated-pair exact `#SAT` clock (`γ₅₁ = 399797 / 400000 = 0.9994925`):**
   * Seam 34A §3.4 golden-ratio positive moment (`1 + 1/φ < φ`, `φ < 2^p`, `φ = 1.61804`) and
     negative moment / Hölder constants (`A = 21/10`, `2^{-2Aσ} < 4106127/10⁷`,
     `1 + 2^{-2Aσ} < 2^{0.4964}`, `2θ(1 + A) ≤ 1 - 0.4964`, `1 + Ap/(1+A) ≤ ν = 1.4703`),
     and the exact Hölder envelope `(10)` (`holder_envelope₅₁`).
   * Seam 34A §3.5 three-way leaf dispatch between `(5)`, `(9)`, `(10)` with weights
     `(1 - μ, μ)`, `μ = 1/160`, for **every** deficiency `D ≥ 0` (`dispatch₅₁`) — this is the
     "remove many columns at once" multi-column hidden-state contraction.
   * Potential multipliers `B₅₁ < 10107667/10⁷`, `Z₅₁ < 9400439/10⁷`, `T₅₁ < 9960569/10⁷`
     (exactly the probe's integer certificates), contraction `B(1+Z)/2 < 1`,
     `B/2 + B²(T+Z)/4 < 1`, and the full history-tree bound on `Track 119`'s `HistoryTree₁₁₉`
     with an arbitrary nonnegative leaf deficiency function:
     **`total₁₁₉ (price₅₁ s D) tree 0 0 0 ≤ 2 ^ (399797 s / 400000)`** (`all_histories₅₁`).
   * `γ₅₁ < γ₄₂ < γ₀`, `1/γ₅₁ = 400000/399797 ∈ (1.0005077, 1.0005078)`, savings `203/400000`,
     and the exact super-`1.0 × N` integer crossing dropping **1,354 bits** from Shield 42's
     `N = 3,324` to **`N = 1,970`** (`⌊(400000/399797)·1969⌋₊ = 1969`,
     `⌊(400000/399797)·1970⌋₊ = 1971 > 1970`).
   * Concrete `Track25.MCCircuit n 1` `E^NP ⊄ MC(⌊cN⌋)` Williams transfer for all
     `0 ≤ c < 400000 / 399797` (`enp_not_subset_mcAt₅₁`), with the same explicit interface
     hypotheses as Shield 42 (BSV-style PCP score, unary hierarchy, fast simulation).

   * **Section 2b (Shield 51 bonus, not Seam 34A text):** an exact slack analysis of the contraction
     system shows `A = 21/10` is already optimal but `μ = 1/160`
     leaves rank-two slack; `μ = 1/159` still contracts (rank-two value `< 0.999966`) and gives
     **`γ = 397297 / 397500 ≈ 0.9994893`**, crossing **`N = 1,958`** (−12 bits), with the same
     history-tree bound (`allHistoriesSharp₅₁`) and transfer (`enpNotSubsetMcAtSharp₅₁`).

3. **Section 3 — Seam 34A / 33A bonus theorems (clean exact arithmetic only):**
   depth-`≤ 2` common-readout `2s/3`; total-binary-gate pairs
   `min u (.5552 (s - u)) ≤ (.5552/1.5552) s < .357 s` (with `.5552 = 4 · .13880`);
   the check-free pair bound `m / (1 + θ)` past `1.08 N`; the integrality width threshold
   `min r (2s + 1 - r) ≤ s`; the hostile `1.01N` example's exact gate counts and the automatic
   sharing pass to `1.223N + 2` products beating raw enumeration for all `N ≥ 10000`
   (and the probe's `60000 / 120000 / 600000`); the `7/32 > 1/6`, `9/16 > 1/3` disagreement
   arithmetic; and the full list of Seam 34A integer certificates (`seam34a_integer_certificates`).

4. **Section 4 — `P521Shield51Suite` / `p521_shield51_suite`**, which also includes Shield 42's
   `P521WilliamsFrontierSuite` verbatim (drop-in upgrade).

## Scientific honesty

* Everything here is the **arithmetic and contraction layer** of Seam 34A: exact inequalities between
  the stated constants, the leaf dispatch, and the history-tree potential bound. The combinatorial
  content (Gaussian summation, the column-removal certificate `(8)`, the reverse scan) is formalised
  only through its *resulting* exponent bookkeeping, exactly as Shield 42 did for Track 119.
* The `E^NP ⊄ MC(⌊cN⌋)` statement is a transfer theorem: it takes the Ben-Sasson–Viola projected
  proof, the Williams unary hierarchy, and the fast simulation as explicit hypotheses. Nothing here
  claims `P ≠ NP`, `NP ⊄ P/poly`, or any bound on `P-521` `ECDLP` circuits; see Shield 42 §4 for
  the quantified gap, which remains unchanged (constant per-gate rates cannot break `n^k`, `k ≥ 2`).
* At `1.01 N` the pair exponent `(11)` still exceeds `N` (`γ₅₁ · 1.01 > 1`, proved below); the
  hostile example is handled by the sharing compiler plus the *single* bound, not by `(11)`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.P521Seam34ASharpSATUpgrade

open Filter Finset
open scoped Classical
open RhoFloor.Track105
open RhoFloor.Track114
open RhoFloor.P521Track114ExactSharpSATBridge
open RhoFloor.P521Track119AndFanOutOneFloor
open RhoFloor.P521UniformTMPvsNPBridge
open RhoFloor.P521FrontierSharpSATBreakthrough

noncomputable section

/-! ## Section 0: Exact integer power certificates → real `rpow` bounds

`probe_seam34a.py` certifies `u > 2^e` for a rational `u = num/den` and `e = j/k` by the integer
inequality `num^k · 2^{-j} > den^k` (cleared of denominators). The three lemmas below transport
exactly such kernel-checked integer inequalities to the real `rpow` statements used downstream. -/

private theorem rpow_pow_cancel (j k : ℕ) (hk : 0 < k) :
    ((2 : ℝ) ^ ((j : ℝ) / k)) ^ k = (2 : ℝ) ^ j := by
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  calc ((2 : ℝ) ^ ((j : ℝ) / k)) ^ k
      = (2 : ℝ) ^ (((j : ℝ) / k) * k) := by
        rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
    _ = (2 : ℝ) ^ (j : ℝ) := by rw [div_mul_cancel₀ _ hkR]
    _ = (2 : ℝ) ^ j := Real.rpow_natCast 2 j

/-- `num^k < 2^j · den^k` (integers) implies `num/den < 2^{j/k}` (reals). -/
private theorem lt_two_rpow_of_cert {num den j k : ℕ} (hk : 0 < k) (hden : 0 < den)
    (h : num ^ k < 2 ^ j * den ^ k) : (num : ℝ) / den < (2 : ℝ) ^ ((j : ℝ) / k) := by
  have hdenR : (0 : ℝ) < den := by exact_mod_cast hden
  have hcast : (num : ℝ) ^ k < 2 ^ j * (den : ℝ) ^ k := by exact_mod_cast h
  have hlt : ((num : ℝ) / den) ^ k < ((2 : ℝ) ^ ((j : ℝ) / k)) ^ k := by
    rw [rpow_pow_cancel j k hk, div_pow, div_lt_iff₀ (by positivity)]
    exact hcast
  exact lt_of_pow_lt_pow_left₀ k (by positivity) hlt

/-- `2^j · den^k < num^k` (integers) implies `2^{j/k} < num/den` (reals). -/
private theorem two_rpow_lt_of_cert {num den j k : ℕ} (hk : 0 < k) (hden : 0 < den)
    (h : 2 ^ j * den ^ k < num ^ k) : (2 : ℝ) ^ ((j : ℝ) / k) < (num : ℝ) / den := by
  have hdenR : (0 : ℝ) < den := by exact_mod_cast hden
  have hcast : (2 : ℝ) ^ j * (den : ℝ) ^ k < (num : ℝ) ^ k := by exact_mod_cast h
  have hlt : ((2 : ℝ) ^ ((j : ℝ) / k)) ^ k < ((num : ℝ) / den) ^ k := by
    rw [rpow_pow_cancel j k hk, div_pow, lt_div_iff₀ (by positivity)]
    exact hcast
  exact lt_of_pow_lt_pow_left₀ k (by positivity) hlt

/-- `den^k < 2^j · num^k` (integers) implies `2^{-j/k} < num/den` (reals) — the probe's `upper`. -/
private theorem two_rpow_neg_lt_of_cert {num den j k : ℕ} (hk : 0 < k) (hnum : 0 < num)
    (hden : 0 < den) (h : den ^ k < 2 ^ j * num ^ k) :
    (2 : ℝ) ^ (-((j : ℝ) / k)) < (num : ℝ) / den := by
  have hnumR : (0 : ℝ) < num := by exact_mod_cast hnum
  have hdenR : (0 : ℝ) < den := by exact_mod_cast hden
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ((j : ℝ) / k) := by positivity
  have h1 : (den : ℝ) / num < (2 : ℝ) ^ ((j : ℝ) / k) := lt_two_rpow_of_cert hk hnum h
  have h2 : ((2 : ℝ) ^ ((j : ℝ) / k))⁻¹ < ((den : ℝ) / num)⁻¹ :=
    (inv_lt_inv₀ hpos (div_pos hdenR hnumR)).mpr h1
  rw [inv_div] at h2
  rw [Real.rpow_neg (by norm_num)]
  exact h2

/-! ## Section 1: Single-Output Exact `#SAT` Dispatch (`23242 / 28433`, Seam 34A §2) -/

/-- Seam 34A §2.2 budget weights `(a, b, x, v) = (11528, 3281, 8433, 4508) / 20000`. -/
def a₅₁ : ℝ := 11528 / 20000
def b₅₁ : ℝ := 3281 / 20000
def x₅₁ : ℝ := 8433 / 20000
def v₅₁ : ℝ := 4508 / 20000
/-- Pair-splitting slope `p = 2777 / 4000` (`2^{-p} + 2^{-2p} < 1`, `φ < 2^p`). -/
def pPair₅₁ : ℝ := 2777 / 4000
/-- Three-group saving `c = 12 / 125` from `7^125 < 2^351`. -/
def c₅₁ : ℝ := 12 / 125
/-- Unary recursion slope `d = 317 / 800` from `3^200 < 2^317`. -/
def d₅₁ : ℝ := 317 / 800

private theorem seven_pow_125_lt : (7 : ℕ) ^ 125 < 2 ^ 351 := by decide +kernel
private theorem three_pow_200_lt : (3 : ℕ) ^ 200 < 2 ^ 317 := by decide +kernel

/-- The enumeration alternative `(2)` of Seam 34A §2.1: `k - c (k - M/3)₊`. -/
def tri₅₁ (k M : ℝ) : ℝ := k - c₅₁ * max (k - M / 3) 0

private theorem log_bound_of_pow_lt {n : ℕ} {L : ℝ} {j k : ℕ}
    (base : (2 : ℝ) ^ L = n) (h : n ^ k < 2 ^ j) : L * k < j := by
  have hpow : (2 : ℝ) ^ (L * k) < (2 : ℝ) ^ (j : ℝ) := by
    rw [Real.rpow_mul (by norm_num), base, Real.rpow_natCast, Real.rpow_natCast]
    exact_mod_cast h
  exact lt_of_not_ge fun he => hpow.not_ge (Real.rpow_le_rpow_of_exponent_le (by norm_num) he)

/-- **Seam 34A §2.1 three-group matrix sweep (`(2)` with `c = 12/125`):**
For `L = log₂ 7` and `j = (k - M/3)/2`, the `O*(7^j)` seven-product recursion on the `k - 3j`
remaining bits costs at most `k - c (k - M/3)` since `7^125 < 2^351`. -/
theorem triangle_cost₅₁ (k M L : ℝ) (base : (2 : ℝ) ^ L = 7) (hkM : M / 3 ≤ k) :
    k - 3 * ((k - M / 3) / 2) + L * ((k - M / 3) / 2) ≤ tri₅₁ k M := by
  have hL : L * 125 < 351 := by
    have := log_bound_of_pow_lt (n := 7) (j := 351) (k := 125) (by exact_mod_cast base)
      seven_pow_125_lt
    exact_mod_cast this
  unfold tri₅₁ c₅₁
  rw [max_eq_left (by linarith)]
  have hnn : 0 ≤ k - M / 3 := by linarith
  have hprod : (k - M / 3) * (L - 351 / 125) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hnn (by linarith)
  nlinarith [hprod]

/-- **Seam 34A §2.2 unary recursion (`d = 317/800`):** three calls consume four factors net, so
`m` unary weights cost `3^{m/4} = 2^{m L / 4} ≤ 2^{d m}` since `3^200 < 2^317`. -/
theorem unary_recursion₅₁ (m L : ℝ) (hm : 0 ≤ m) (base : (2 : ℝ) ^ L = 3) :
    m * L / 4 ≤ d₅₁ * m := by
  have hL : L * 200 < 317 := by
    have := log_bound_of_pow_lt (n := 3) (j := 317) (k := 200) (by exact_mod_cast base)
      three_pow_200_lt
    exact_mod_cast this
  unfold d₅₁
  nlinarith [mul_nonneg hm (by linarith : (0 : ℝ) ≤ 317 / 200 - L)]

/-- **Seam 34A §2.2 convex hull (`unary_convex₅₁`):** the cheaper of the three-group sweep `(2)`
and the unary recursion fits the linear budget `a k + b m`
(`j = (d - c/3)/(1 - c) > 1/3`, `a < 1 - c`, `d ≤ a j + b`). -/
theorem unary_convex₅₁ (k m : ℝ) (hm : 0 ≤ m) :
    min (tri₅₁ k m) (d₅₁ * m) ≤ a₅₁ * k + b₅₁ * m := by
  unfold tri₅₁ a₅₁ b₅₁ c₅₁ d₅₁
  rcases le_total (k - m / 3) 0 with h | h
  · rw [max_eq_right h, min_le_iff]
    left; linarith
  · rw [max_eq_left h, min_le_iff]
    by_cases ht : k - 12 / 125 * (k - m / 3) ≤ 11528 / 20000 * k + 3281 / 20000 * m
    · left; linarith
    · right; linarith

/-- Seam 34A §2.2 recursion-node budget: `k` variable bits, `m` undecided triples, `h` transferred
quadratic terms: `x k + (a - x)(m + h) + b m`. -/
def price₅₁ (k m h : ℝ) : ℝ := x₅₁ * k + (a₅₁ - x₅₁) * (m + h) + b₅₁ * m

theorem forced_move₅₁ (k m h k' m' h' : ℝ) (hk : k' ≤ k) (hm : m' ≤ m)
    (hmh : m' + h' ≤ m + h) : price₅₁ k' m' h' ≤ price₅₁ k m h := by
  unfold price₅₁ a₅₁ b₅₁ x₅₁
  linarith

/-- **Exact rank-3 split losses (Seam 34A §2.2):** branching to the zero triple loses
`2x + a + b`; forcing `l = 1` (transferring `uw` to the phase) loses `x + b`. -/
theorem split_prices₅₁ (k m h : ℝ) :
    price₅₁ k m h - price₅₁ (k - 3) (m - 1) h = 2 * x₅₁ + a₅₁ + b₅₁ ∧
    price₅₁ k m h - price₅₁ (k - 1) (m - 1) (h + 1) = x₅₁ + b₅₁ := by
  unfold price₅₁
  exact ⟨by ring, by ring⟩

/-- **Binary budget fit (Seam 34A §2.2):** `a · min(k, m + h) ≤ x k + (a - x)(m + h) ≤ price₅₁`. -/
theorem binary_budget₅₁ (k m h : ℝ) (hm : 0 ≤ m) :
    a₅₁ * min k (m + h) ≤ price₅₁ k m h := by
  unfold price₅₁ a₅₁ b₅₁ x₅₁
  rcases le_total k (m + h) with hle | hle
  · rw [min_eq_left hle]; linarith
  · rw [min_eq_right hle]; linarith

/-- **Rank-3 branching inequality:** `2^{-(x+b)} + 2^{-(2x+a+b)} < 1`
(`2^{-5857/10000} < 0.666326`, `2^{-1267/800} < 0.333614`, exact integer certificates). -/
theorem rank_three_price₅₁ :
    (2 : ℝ) ^ (-(x₅₁ + b₅₁)) + (2 : ℝ) ^ (-(2 * x₅₁ + a₅₁ + b₅₁)) < 1 := by
  have h1 : (2 : ℝ) ^ (-(x₅₁ + b₅₁)) < 666326 / 1000000 := by
    have h := two_rpow_neg_lt_of_cert (num := 666326) (den := 1000000) (j := 5857) (k := 10000)
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    have he : -(x₅₁ + b₅₁) = -(((5857 : ℕ) : ℝ) / ((10000 : ℕ) : ℝ)) := by norm_num [x₅₁, b₅₁]
    rw [he]
    exact_mod_cast h
  have h2 : (2 : ℝ) ^ (-(2 * x₅₁ + a₅₁ + b₅₁)) < 333614 / 1000000 := by
    have h := two_rpow_neg_lt_of_cert (num := 333614) (den := 1000000) (j := 1267) (k := 800)
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    have he : -(2 * x₅₁ + a₅₁ + b₅₁) = -(((1267 : ℕ) : ℝ) / ((800 : ℕ) : ℝ)) := by
      norm_num [x₅₁, a₅₁, b₅₁]
    rw [he]
    exact_mod_cast h
  linarith

/-- **Binary split inequality:** `2^{-(a+b)} + 2^{-(2a+b)} < 1`
(`2^{-14809/20000} < 0.598553`, `2^{-26337/20000} < 0.401411`). -/
theorem binary_split_price₅₁ :
    (2 : ℝ) ^ (-(a₅₁ + b₅₁)) + (2 : ℝ) ^ (-(2 * a₅₁ + b₅₁)) < 1 := by
  have h1 : (2 : ℝ) ^ (-(a₅₁ + b₅₁)) < 598553 / 1000000 := by
    have h := two_rpow_neg_lt_of_cert (num := 598553) (den := 1000000) (j := 14809) (k := 20000)
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    have he : -(a₅₁ + b₅₁) = -(((14809 : ℕ) : ℝ) / ((20000 : ℕ) : ℝ)) := by norm_num [a₅₁, b₅₁]
    rw [he]
    exact_mod_cast h
  have h2 : (2 : ℝ) ^ (-(2 * a₅₁ + b₅₁)) < 401411 / 1000000 := by
    have h := two_rpow_neg_lt_of_cert (num := 401411) (den := 1000000) (j := 26337) (k := 20000)
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    have he : -(2 * a₅₁ + b₅₁) = -(((26337 : ℕ) : ℝ) / ((20000 : ℕ) : ℝ)) := by
      norm_num [a₅₁, b₅₁]
    rw [he]
    exact_mod_cast h
  linarith

/-- **Pair split / Fibonacci inequality:** `2^{-p} + 2^{-2p} < 1` for `p = 2777/4000`
(`2^{-2777/4000} < 0.6180306`, `2^{-2777/2000} < 0.3819618`). -/
theorem pair_split_price₅₁ :
    (2 : ℝ) ^ (-pPair₅₁) + (2 : ℝ) ^ (-(2 * pPair₅₁)) < 1 := by
  have h1 : (2 : ℝ) ^ (-pPair₅₁) < 6180306 / 10000000 := by
    have h := two_rpow_neg_lt_of_cert (num := 6180306) (den := 10000000) (j := 2777) (k := 4000)
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    have he : -pPair₅₁ = -(((2777 : ℕ) : ℝ) / ((4000 : ℕ) : ℝ)) := by norm_num [pPair₅₁]
    rw [he]
    exact_mod_cast h
  have h2 : (2 : ℝ) ^ (-(2 * pPair₅₁)) < 3819618 / 10000000 := by
    have h := two_rpow_neg_lt_of_cert (num := 3819618) (den := 10000000) (j := 2777) (k := 2000)
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    have he : -(2 * pPair₅₁) = -(((2777 : ℕ) : ℝ) / ((2000 : ℕ) : ℝ)) := by norm_num [pPair₅₁]
    rw [he]
    exact_mod_cast h
  linarith

/-- **Exact dual line `(3)` and its single-program specialisation `D = m + r`:**
`price₅₁ (3m - D) m 0 = (a + b + 2x) m - x D` and `price₅₁ (2m - r) m 0 = (a + b + x) m - x r`. -/
theorem dual_identities₅₁ (m D : ℝ) :
    price₅₁ (3 * m - D) m 0 = (a₅₁ + b₅₁ + 2 * x₅₁) * m - x₅₁ * D ∧
    price₅₁ (2 * m - D) m 0 = (a₅₁ + b₅₁ + x₅₁) * m - x₅₁ * D := by
  unfold price₅₁
  exact ⟨by ring, by ring⟩

/-- **Seam 34A single-output dispatch `(4)`: `min {r, (a + b + x) m - x r} ≤ (23242 / 28433) m`.**
Exact: `(a + b + x) / (1 + x) = 23242 / 28433`. Strictly beats Shield 42's `72531 / 88660` and
Track 114's `23210 / 28371`; the inverse cutoff `28433 / 23242` lies in `(1.2233456, 1.2233457)`,
above `88660 / 72531` and `28371 / 23210`. -/
theorem single_output_dispatch₅₁ (m r : ℝ) :
    price₅₁ (2 * m - r) m 0 = (23242 * m - 8433 * r) / 20000 ∧
    min r (price₅₁ (2 * m - r) m 0) ≤ 23242 * m / 28433 ∧
    (a₅₁ + b₅₁ + x₅₁) / (1 + x₅₁) = 23242 / 28433 ∧
    (23242 : ℝ) / 28433 < 72531 / 88660 ∧ (72531 : ℝ) / 88660 < 23210 / 28371 ∧
    (88660 : ℝ) / 72531 < 28433 / 23242 ∧
    (12233456 : ℝ) / 10000000 < 28433 / 23242 ∧ (28433 : ℝ) / 23242 < 12233457 / 10000000 := by
  have h2 : price₅₁ (2 * m - r) m 0 = (23242 * m - 8433 * r) / 20000 := by
    unfold price₅₁ a₅₁ b₅₁ x₅₁; ring
  refine ⟨h2, ?_, by norm_num [a₅₁, b₅₁, x₅₁], by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩
  rw [h2, min_le_iff]
  by_cases h : 28433 * r ≤ 23242 * m
  · left; linarith
  · right; linarith

/-- **Seam 34A §2.2 pair dispatch (`AB = 0` pairs of joint rank `r` among `j` pairs):**
`min {p r, (2j - r) - c (4j/3 - r)₊} ≤ v r + (1 - 2v) j`; the two bounds meet at
`r / j = (2 - 4c/3) / (1 - c + p) < 4/3`. -/
theorem pairs_dispatch₅₁ (r j : ℝ) (hr : 0 ≤ r) :
    min (pPair₅₁ * r) (tri₅₁ (2 * j - r) (2 * j)) ≤ v₅₁ * r + (1 - 2 * v₅₁) * j ∧
    (2 - 4 * c₅₁ / 3) / (1 - c₅₁ + pPair₅₁) < 4 / 3 ∧ v₅₁ < pPair₅₁ := by
  refine ⟨?_, by norm_num [c₅₁, pPair₅₁], by norm_num [v₅₁, pPair₅₁]⟩
  unfold tri₅₁ pPair₅₁ v₅₁ c₅₁
  rcases le_total (2 * j - r - 2 * j / 3) 0 with h | h
  · rw [max_eq_right h, min_le_iff]
    right; linarith
  · rw [max_eq_left h, min_le_iff]
    by_cases ht : 2777 / 4000 * r ≤ 4508 / 20000 * r + (1 - 2 * (4508 / 20000)) * j
    · left; linarith
    · right; linarith

/-- **Seam 34A cyclic root dispatch (`18193 / 20000`):** at `D ≥ 1.599 m` use the dual line `(3)`,
below it the primal budget `v D + (1 - 2v) m`; both are below `18193 m / 20000`. -/
theorem cyclic_dispatch₅₁ (m D : ℝ) (hm : 0 ≤ m) :
    min (price₅₁ (3 * m - D) m 0) (v₅₁ * D + (1 - 2 * v₅₁) * m) ≤ 18193 * m / 20000 := by
  rw [(dual_identities₅₁ m D).1, min_le_iff]
  unfold a₅₁ b₅₁ x₅₁ v₅₁
  by_cases h : 1599 * m ≤ 1000 * D
  · left; linarith
  · right; linarith

/-- **Literal `NIST P-521` single-output exact `#SAT` savings, strictly sharper than Shield 42:**
`n = 521`: `< 425.89` (vs `426.22`); `s ≤ 636`: `< 519.89` (vs `520.30`);
`2n = 1,042`: `< 851.77` (vs `852.44`); `s = 1,053`: `< 860.76` (vs `861.44`). -/
theorem p521_single_output_upgrade₅₁ :
    (∀ m r : ℝ, m ≤ 521 → min r (price₅₁ (2 * m - r) m 0) < 42589 / 100) ∧
    (∀ m r : ℝ, m ≤ 636 → min r (price₅₁ (2 * m - r) m 0) < 51989 / 100) ∧
    (∀ m r : ℝ, m ≤ 1042 → min r (price₅₁ (2 * m - r) m 0) < 85177 / 100) ∧
    (∀ m r : ℝ, m ≤ 1053 → min r (price₅₁ (2 * m - r) m 0) < 86076 / 100) ∧
    ((42589 : ℝ) / 100 < 42622 / 100 ∧ (51989 : ℝ) / 100 < 52030 / 100 ∧
     (85177 : ℝ) / 100 < 85244 / 100 ∧ (86076 : ℝ) / 100 < 86144 / 100) := by
  refine ⟨?_, ?_, ?_, ?_, by norm_num⟩ <;> intro m r hm <;>
    have := (single_output_dispatch₅₁ m r).2.1 <;> linarith

/-! ## Section 2: Translated-Pair Exact `#SAT` Clock (`γ₅₁ = 399797 / 400000`, Seam 34A §3) -/

/-- Seam 34A §3 constants: `θ = .0812`, `ν = 1.4703`, `μ = 1/160`, `δ = 1807/20000 = 1 - 18193/20000`,
`A = 21/10`, `σ = 1 - p`, `L₂ = .4964` (`log₂(1 + 2^{-2Aσ}) < L₂`), `φ = 1.61804`. -/
def θ₅₁ : ℝ := 812 / 10000
def ν₅₁ : ℝ := 14703 / 10000
def μ₅₁ : ℝ := 1 / 160
def δ₅₁ : ℝ := 1807 / 20000
def A₅₁ : ℝ := 21 / 10
def σ₅₁ : ℝ := 1 - pPair₅₁
def L₂₅₁ : ℝ := 4964 / 10000
def φ₅₁ : ℝ := 161804 / 100000
/-- **The Seam 34A translated-pair rate `γ₅₁ = 1 - θ μ = 399797 / 400000`.** -/
def γ₅₁ : ℝ := 1 - θ₅₁ * μ₅₁

/-- Seam 34A §3.5 potential multipliers. -/
def B₅₁ : ℝ := (2 : ℝ) ^ ((1 + ν₅₁) * μ₅₁)
def Z₅₁ : ℝ := (2 : ℝ) ^ (-δ₅₁ + (δ₅₁ + θ₅₁ + θ₅₁ * δ₅₁) * μ₅₁)
def T₅₁ : ℝ := (2 : ℝ) ^ (-(1 - θ₅₁) * μ₅₁)

theorem delta_eq_cyclic₅₁ : δ₅₁ = 1 - 18193 / 20000 := by norm_num [δ₅₁]

/-- **Seam 34A §3.4 positive moment (golden ratio):** `1 + 1/φ < φ` (so the branching-zero
multiplier `(2/φ)(1 + 1/φ) ≤ 2`), `φ < 2^p` (`φ^4000 < 2^2777`), and `2^{-p} + 2^{-2p} < 1`. -/
theorem golden_ratio₅₁ :
    1 + 1 / φ₅₁ < φ₅₁ ∧ φ₅₁ < (2 : ℝ) ^ pPair₅₁ ∧
    (2 : ℝ) ^ (-pPair₅₁) + (2 : ℝ) ^ (-(2 * pPair₅₁)) < 1 := by
  refine ⟨by norm_num [φ₅₁], ?_, pair_split_price₅₁⟩
  have h := lt_two_rpow_of_cert (num := 161804) (den := 100000) (j := 2777) (k := 4000)
    (by norm_num) (by norm_num) (by decide +kernel)
  have he : pPair₅₁ = ((2777 : ℕ) : ℝ) / ((4000 : ℕ) : ℝ) := by norm_num [pPair₅₁]
  rw [he]
  unfold φ₅₁
  exact_mod_cast h

/-- **Seam 34A §3.4 negative moment & Hölder constants (`A = 21/10`):**
`2^{-2Aσ} < 4106127/10⁷`, `1 + 2^{-2Aσ} < 2^{L₂}` (`L₂ = .4964`), `2θ(1 + A) ≤ 1 - L₂`, and
`1 + A p / (1 + A) ≤ ν`. -/
theorem negative_moment₅₁ :
    (2 : ℝ) ^ (-(2 * A₅₁ * σ₅₁)) < 4106127 / 10000000 ∧
    1 + (2 : ℝ) ^ (-(2 * A₅₁ * σ₅₁)) < (2 : ℝ) ^ L₂₅₁ ∧
    2 * θ₅₁ * (1 + A₅₁) ≤ 1 - L₂₅₁ ∧
    1 + A₅₁ * pPair₅₁ / (1 + A₅₁) ≤ ν₅₁ := by
  have hy : (2 : ℝ) ^ (-(2 * A₅₁ * σ₅₁)) < 4106127 / 10000000 := by
    have h := two_rpow_neg_lt_of_cert (num := 4106127) (den := 10000000) (j := 25683) (k := 20000)
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    have he : -(2 * A₅₁ * σ₅₁) = -(((25683 : ℕ) : ℝ) / ((20000 : ℕ) : ℝ)) := by
      norm_num [A₅₁, σ₅₁, pPair₅₁]
    rw [he]
    exact_mod_cast h
  refine ⟨hy, ?_, by norm_num [θ₅₁, A₅₁, L₂₅₁], by norm_num [A₅₁, pPair₅₁, ν₅₁]⟩
  have h := lt_two_rpow_of_cert (num := 14106127) (den := 10000000) (j := 4964) (k := 10000)
    (by norm_num) (by norm_num) (by decide +kernel)
  have he : L₂₅₁ = ((4964 : ℕ) : ℝ) / ((10000 : ℕ) : ℝ) := by norm_num [L₂₅₁]
  rw [he]
  have h' : (14106127 : ℝ) / 10000000 < (2 : ℝ) ^ (((4964 : ℕ) : ℝ) / ((10000 : ℕ) : ℝ)) := by
    exact_mod_cast h
  linarith

/-- Seam 34A §3.4 Hölder combination of the positive moment `ℓ + f + p g` (weight `A/(1+A)`) and
the negative moment `ℓ + f + ((ℓ - D)/2)(L₂ - 1)` (weight `1/(1+A)`). -/
def envelope₅₁ (ℓ f g D : ℝ) : ℝ :=
  (A₅₁ * (ℓ + f + pPair₅₁ * g) + (ℓ + f + (ℓ - D) / 2 * (L₂₅₁ - 1))) / (1 + A₅₁)

/-- **Seam 34A Hölder envelope `(10)`:** for `0 ≤ f` fresh tests, `g ≤ f` effective bits and
deficiency `D ≤ ℓ`, `envelope₅₁ ℓ f g D ≤ (1 - θ) ℓ + θ D + ν f`. The exact slack is
`((1 - L₂)/2 - (1 + A) θ)(ℓ - D) + ((1 + A)(ν - 1) - A p) f + A p (f - g)
 = 0.00008 (ℓ - D) + 0.000005 f + 1.457925 (f - g)`, so `0 ≤ f` is genuinely needed. -/
theorem holder_envelope₅₁ (ℓ f g D : ℝ) (hf : 0 ≤ f) (hg : g ≤ f) (hD : D ≤ ℓ) :
    envelope₅₁ ℓ f g D ≤ (1 - θ₅₁) * ℓ + θ₅₁ * D + ν₅₁ * f := by
  unfold envelope₅₁ A₅₁ pPair₅₁ L₂₅₁ θ₅₁ ν₅₁
  rw [div_le_iff₀ (by norm_num)]
  linarith

/-- Leaf exponent `(5)`: enumerate the differences, `H = s - f - δ u`. -/
def high₅₁ (s f u : ℝ) : ℝ := s - f - δ₅₁ * u
/-- Leaf exponent `(9)`: remove the certified column set through its image, `J* = s - f - D`. -/
def image₅₁ (s f D : ℝ) : ℝ := s - f - D
/-- Leaf exponent `(10)` after `ℓ ≤ s - u - b`: `(1 - θ) s + θ u - (1 - θ) b + θ D + ν f`. -/
def charge₅₁ (s u b D f : ℝ) : ℝ :=
  (1 - θ₅₁) * s + θ₅₁ * u - (1 - θ₅₁) * b + θ₅₁ * D + ν₅₁ * f

/-- **Seam 34A §3.5 three-way leaf dispatch (multi-column contraction):** for EVERY real deficiency
`D` (in particular every `D ≥ 0`), the cheapest of `(5)`, `(9)`, `(10)` is at most the potential exponent
`γ₅₁ s + ((1 + ν) μ - 1) f + (-δ + (δ + θ + θ δ) μ) u - (1 - θ) μ b`
(interpolate `(5)`/`(10)` for `D ≤ δ u`, `(9)`/`(10)` for `D > δ u`, weights `(1 - μ, μ)`). -/
theorem dispatch₅₁ (s f u b D : ℝ) :
    min (high₅₁ s f u) (min (image₅₁ s f D) (charge₅₁ s u b D f)) ≤
      γ₅₁ * s + ((1 + ν₅₁) * μ₅₁ - 1) * f + (-δ₅₁ + (δ₅₁ + θ₅₁ + θ₅₁ * δ₅₁) * μ₅₁) * u
        - (1 - θ₅₁) * μ₅₁ * b := by
  have h1 := min_le_left (high₅₁ s f u) (min (image₅₁ s f D) (charge₅₁ s u b D f))
  have h2 := (min_le_right (high₅₁ s f u) (min (image₅₁ s f D) (charge₅₁ s u b D f))).trans
    (min_le_left (image₅₁ s f D) (charge₅₁ s u b D f))
  have h3 := (min_le_right (high₅₁ s f u) (min (image₅₁ s f D) (charge₅₁ s u b D f))).trans
    (min_le_right (image₅₁ s f D) (charge₅₁ s u b D f))
  unfold high₅₁ image₅₁ charge₅₁ γ₅₁ δ₅₁ θ₅₁ ν₅₁ μ₅₁ at *
  by_cases hcase : D ≤ 1807 / 20000 * u
  · linarith
  · linarith

/-- **Seam 34A §3.5 potential multiplier bounds — exactly the probe's integer certificates:**
`B₅₁ < 2^{309/20000} < 10107667/10⁷`, `Z₅₁ < 2^{-1784/20000} < 9400439/10⁷`,
`T₅₁ < 2^{-114/20000} < 9960569/10⁷`. -/
theorem growth_bounds₅₁ :
    B₅₁ < 10107667 / 10000000 ∧ Z₅₁ < 9400439 / 10000000 ∧ T₅₁ < 9960569 / 10000000 := by
  refine ⟨?_, ?_, ?_⟩
  · have hmono : B₅₁ < (2 : ℝ) ^ (((309 : ℕ) : ℝ) / ((20000 : ℕ) : ℝ)) := by
      unfold B₅₁
      apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
      norm_num [ν₅₁, μ₅₁]
    have hcert := two_rpow_lt_of_cert (num := 10107667) (den := 10000000) (j := 309) (k := 20000)
      (by norm_num) (by norm_num) (by decide +kernel)
    exact_mod_cast hmono.trans hcert
  · have hmono : Z₅₁ < (2 : ℝ) ^ (-(((1784 : ℕ) : ℝ) / ((20000 : ℕ) : ℝ))) := by
      unfold Z₅₁
      apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
      norm_num [δ₅₁, θ₅₁, μ₅₁]
    have hcert := two_rpow_neg_lt_of_cert (num := 9400439) (den := 10000000) (j := 1784)
      (k := 20000) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    exact_mod_cast hmono.trans hcert
  · have hmono : T₅₁ < (2 : ℝ) ^ (-(((114 : ℕ) : ℝ) / ((20000 : ℕ) : ℝ))) := by
      unfold T₅₁
      apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
      norm_num [θ₅₁, μ₅₁]
    have hcert := two_rpow_neg_lt_of_cert (num := 9960569) (den := 10000000) (j := 114)
      (k := 20000) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    exact_mod_cast hmono.trans hcert

/-- **Seam 34A §3.5 contraction inequalities:** `Z < 1`, `B (1 + Z) / 2 < 1` (rank one),
`B / 2 + B² (T + Z) / 4 < 1` (rank two). -/
theorem contraction₅₁ :
    Z₅₁ < 1 ∧ B₅₁ * (1 + Z₅₁) / 2 < 1 ∧ B₅₁ / 2 + B₅₁ ^ 2 * (T₅₁ + Z₅₁) / 4 < 1 := by
  obtain ⟨hb, hz, ht⟩ := growth_bounds₅₁
  have bp : 0 < B₅₁ := by unfold B₅₁; positivity
  have zp : 0 < Z₅₁ := by unfold Z₅₁; positivity
  have tp : 0 < T₅₁ := by unfold T₅₁; positivity
  refine ⟨by linarith, ?_, ?_⟩
  · calc
      B₅₁ * (1 + Z₅₁) / 2 < (10107667 / 10000000 : ℝ) * (1 + 9400439 / 10000000) / 2 := by gcongr
      _ < 1 := by norm_num
  · calc
      B₅₁ / 2 + B₅₁ ^ 2 * (T₅₁ + Z₅₁) / 4
          < (10107667 / 10000000 : ℝ) / 2 +
            (10107667 / 10000000) ^ 2 * (9960569 / 10000000 + 9400439 / 10000000) / 4 := by gcongr
      _ < 1 := by norm_num

/-- Leaf bill with an arbitrary deficiency function `D f u b` (the certified deficiency `(8)` of the
leaf reached after `f` fresh tests, `u` inactive positions and `b` doubly-known active positions). -/
def price₅₁Leaf (s : ℝ) (D : ℕ → ℕ → ℕ → ℝ) (f u b : ℕ) : ℝ :=
  (2 : ℝ) ^ min (high₅₁ s f u) (min (image₅₁ s f (D f u b)) (charge₅₁ s u b (D f u b) f))

def potential₅₁ (s : ℝ) (f u b : ℕ) : ℝ :=
  (2 : ℝ) ^ (γ₅₁ * s) * (B₅₁ / 2) ^ f * Z₅₁ ^ u * T₅₁ ^ b

theorem leaf_budget₅₁ (s : ℝ) (D : ℕ → ℕ → ℕ → ℝ) (f u b : ℕ) :
    price₅₁Leaf s D f u b ≤ potential₅₁ s f u b := by
  unfold price₅₁Leaf potential₅₁ B₅₁ Z₅₁ T₅₁
  rw [show (2 : ℝ) ^ ((1 + ν₅₁) * μ₅₁) / 2 = 2 ^ ((1 + ν₅₁) * μ₅₁ - 1) by
    rw [Real.rpow_sub (by norm_num), Real.rpow_one]]
  simp only [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h := dispatch₅₁ s f u b (D f u b)
  unfold γ₅₁ θ₅₁ ν₅₁ μ₅₁ δ₅₁ at *
  linarith

/-- **Seam 34A full translated-pair history-tree bound `(11)`: `O*(2^{399797 s / 400000})`.**
For every `s`, every `Track 119` branching history tree, and every leaf deficiency function
(nonnegativity is not even needed), the summed leaf bills are at most `2^{γ₅₁ s}` — strictly beating Shield 42's
`99969922251136 / 10¹⁴` and Track 119's `999699348429 / 10¹²`. -/
theorem all_histories₅₁ (s : ℕ) (D : ℕ → ℕ → ℕ → ℝ) (tree : HistoryTree₁₁₉) :
    total₁₁₉ (price₅₁Leaf s D) tree 0 0 0 ≤ (2 : ℝ) ^ (399797 / 400000 * (s : ℝ)) := by
  have bp : 0 < B₅₁ := by unfold B₅₁; positivity
  have zp : 0 < Z₅₁ := by unfold Z₅₁; positivity
  have tp : 0 < T₅₁ := by unfold T₅₁; positivity
  have pos (f u b) : 0 ≤ potential₅₁ s f u b := by unfold potential₅₁; positivity
  have h (f u b) : total₁₁₉ (price₅₁Leaf s D) tree f u b ≤ potential₅₁ s f u b := by
    induction tree generalizing f u b with
    | leaf => exact leaf_budget₅₁ s D f u b
    | known _ ih => exact ih ..
    | idle _ ih =>
      apply (ih f (u + 1) b).trans
      convert mul_le_of_le_one_right (pos f u b) contraction₅₁.1.le using 1
      unfold potential₅₁
      ring
    | one _ _ ia ib =>
      apply (add_le_add (ia (f + 1) u b) (ib (f + 1) (u + 1) b)).trans
      convert mul_le_of_le_one_right (pos f u b) contraction₅₁.2.1.le using 1
      unfold potential₅₁
      ring
    | two _ _ _ ia ib ic =>
      apply (add_le_add (add_le_add (ia (f + 1) u b) (ib (f + 2) u (b + 1)))
        (ic (f + 2) (u + 1) b)).trans
      convert mul_le_of_le_one_right (pos f u b) contraction₅₁.2.2.le using 1
      unfold potential₅₁
      ring
  have hγ : γ₅₁ = 399797 / 400000 := by norm_num [γ₅₁, θ₅₁, μ₅₁]
  simpa only [potential₅₁, pow_zero, mul_one, hγ] using h 0 0 0

/-- **Exact Seam 34A rate identity and strict dominance over Shield 42 and Track 119:**
`γ₅₁ = 399797 / 400000 < γ₄₂ < γ₀`, `1 / γ₅₁ = 400000 / 399797 ∈ (1.0005077, 1.0005078)`. -/
theorem rate_identity₅₁ :
    γ₅₁ = 399797 / 400000 ∧ γ₅₁ < γ₄₂ ∧ γ₄₂ < γ₀ ∧ γ₅₁ < γ₀ ∧
    1 / γ₅₁ = 400000 / 399797 ∧ 1 / γ₄₂ < 1 / γ₅₁ ∧
    (10005077 : ℝ) / 10000000 < 1 / γ₅₁ ∧ 1 / γ₅₁ < (10005078 : ℝ) / 10000000 ∧
    γ₅₁ * (101 / 100) > 1 := by
  norm_num [γ₅₁, θ₅₁, μ₅₁, γ₄₂, ε₄₂, μ₄₂, γ₀, ε₀, μ₀]

/-- Seam 34A verifier clock condition: single front `23242/28433` and pair front `γ₅₁`. -/
def fastEnough₅₁ (c : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ n s : ℕ, s ≤ ⌊c * n⌋₊ →
    max (23242 * (s : ℝ) / 28433) (γ₅₁ * s) ≤ (1 - δ) * n

theorem clock_gap₅₁ (c : ℝ) (hc : 0 ≤ c) (cutoff : c < 400000 / 399797) : fastEnough₅₁ c := by
  refine ⟨1 - γ₅₁ * c, by rw [rate_identity₅₁.1]; linarith, fun n s h => ?_⟩
  have v := (show (s : ℝ) ≤ ⌊c * n⌋₊ by exact_mod_cast h).trans (Nat.floor_le (by positivity))
  rw [max_le_iff, rate_identity₅₁.1]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) s]

/-- **Exact super-`1.0 × N` integer crossing dropped 1,354 bits to `N = 1,970`:**
1. Savings `δ₅₁ = 203 / 400000 = 0.0005075`, strictly above Shield 42's `30077748864 / 10¹⁴`,
   with literal `NIST P-521` bounds at `n = 521` and `2n = 1,042`.
2. `⌊(400000/399797) · 1969⌋₊ = 1969` and `⌊(400000/399797) · 1970⌋₊ = 1971 > 1970`,
   i.e. `1,354` bits below Shield 42's `3,324`, `1,356` below Track 119's `3,326`, `1,719` below
   Track 114's `3,689`. -/
theorem translated_pair_savings₅₁ :
    (∃ δ : ℝ, 0 < δ ∧ (30077748864 : ℝ) / 10 ^ 14 < δ ∧
      (∀ s : ℕ, s ≤ 521 →
        max (23242 * (s : ℝ) / 28433) (399797 * (s : ℝ) / 400000) ≤ (1 - δ) * 521) ∧
      (∀ s : ℕ, s ≤ 1042 →
        max (23242 * (s : ℝ) / 28433) (399797 * (s : ℝ) / 400000) ≤ (1 - δ) * 1042)) ∧
    (⌊((400000 : ℝ) / 399797) * 1969⌋₊ = 1969) ∧
    (⌊((400000 : ℝ) / 399797) * 1970⌋₊ = 1971) ∧
    (1970 < ⌊((400000 : ℝ) / 399797) * 1970⌋₊) ∧
    (1970 + 1354 = 3324) ∧ (1970 + 1356 = 3326) ∧ (1970 + 1719 = 3689) := by
  refine ⟨?_, ?_, ?_, ?_, by omega, by omega, by omega⟩
  · refine ⟨203 / 400000, by norm_num, by norm_num, ?_, ?_⟩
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
  · have hlt : (1971 : ℝ) ≤ ((400000 : ℝ) / 399797) * 1970 := by norm_num
    have hfl : 1971 ≤ ⌊((400000 : ℝ) / 399797) * 1970⌋₊ := Nat.le_floor hlt
    omega

/-- **Concrete `Track25.MCCircuit n 1` Williams transfer for all `0 ≤ c < 400000 / 399797`:**
Same explicit interface hypotheses as Shield 42 (`p521_track42_enp_not_subset_mcAt`): a word `W`
in `ENP`, a padding `N → ∞`, a BSV-style score with perfect completeness on YES and soundness
`≥ 1/2` on NO, a `fast` class closed under the `#SAT`-clocked `accepts` simulation whenever
`fastEnough₅₁` holds, and the hierarchy `hHier`. Conclusion: `ENP ⊄ MC(⌊cN⌋)`. -/
theorem enp_not_subset_mcAt₅₁
    (ENP : Set Language) (W : Language) (hW : W ∈ ENP)
    (N : ℕ → ℕ) (hpad : Tendsto N atTop atTop)
    (yes : ℕ → Prop) (score : ∀ m, (Cube (N m) → Bit) → ℝ)
    (hBSV : ∀ᶠ m in atTop, (yes m → score m (W (N m)) = 0) ∧
      (¬ yes m → ∀ word, 1 / 2 ≤ score m word))
    (fast : Set (ℕ → Prop))
    (hSim : ∀ q : ℚ, 0 ≤ q → fastEnough₅₁ q →
      accepts (fun n => RhoFloor.Frontier.Track25.MCCircuit n 1) (fun _ d => d.mcSize) mc1Eval
        N score q ∈ fast)
    (hHier : ∀ L ∈ fast, ¬ ∀ᶠ m in atTop, yes m ↔ L m) :
    ∀ c : ℝ, 0 ≤ c → c < 400000 / 399797 → ¬ ENP ⊆ {V | P521MCAt c V} := by
  intro c hc hcut inclusion
  obtain ⟨q, lo, hi⟩ := exists_rat_btwn hcut
  have qpos : 0 ≤ (q : ℝ) := hc.trans lo.le
  apply hHier _ (hSim q (by exact_mod_cast qpos) (clock_gap₅₁ q qpos hi))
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

/-- The Seam 34A pair clock is a strict drop-in over Shield 42's: `fastEnough₄₂ c → fastEnough₅₁ c`
is not needed (the cutoffs are what matter), but the cutoff interval strictly contains Shield 42's:
`10¹⁴ / 99969922251136 < 400000 / 399797`. -/
theorem cutoff_dominance₅₁ :
    (10 ^ 14 : ℝ) / 99969922251136 < 400000 / 399797 ∧
    (10 ^ 12 : ℝ) / 999699348429 < 400000 / 399797 := by norm_num

/-! ### Section 2b: Shield 51 bonus sharpening — exact slack in the Seam 34A contraction (`μ = 1/159`)

Seam 34A fixes `μ = 1/160`. Scanning the contraction system exactly (every inequality below is
re-checked by the kernel from integer certificates, so the scan needs no external script)
shows that `A = 21/10` is already the optimal Hölder exponent, while the rank-two constraint
`B/2 + B²(T + Z)/4 < 1` is slack at `μ = 1/160` (value `≈ 0.999864`) and first fails near
`μ ≈ 0.0063062`. The clean rational **`μ = 1/159`** still satisfies every contraction inequality
(rank-two value `< 0.999966`) and gives **`γ = 1 - θ/159 = 397297/397500 ≈ 0.9994893`**, moving the
exact super-`1.0 × N` crossing a further **12 bits** down to **`N = 1,958`**. `θ, ν, δ`, the leaf
dispatch and the history tree are unchanged. This is NOT part of Seam 34A's text; it is a Shield 51
bonus obtained from the exact slack analysis, and it is kept separate from the Seam 34A port above. -/

def μSharp₅₁ : ℝ := 1 / 159
/-- **Sharpened translated-pair rate `γ = 1 - θ/159 = 397297 / 397500`.** -/
def γSharp₅₁ : ℝ := 1 - θ₅₁ * μSharp₅₁
def BSharp₅₁ : ℝ := (2 : ℝ) ^ ((1 + ν₅₁) * μSharp₅₁)
def ZSharp₅₁ : ℝ := (2 : ℝ) ^ (-δ₅₁ + (δ₅₁ + θ₅₁ + θ₅₁ * δ₅₁) * μSharp₅₁)
def TSharp₅₁ : ℝ := (2 : ℝ) ^ (-(1 - θ₅₁) * μSharp₅₁)

/-- The three-way leaf dispatch with weights `(1 - 1/159, 1/159)`. -/
theorem dispatchSharp₅₁ (s f u b D : ℝ) :
    min (high₅₁ s f u) (min (image₅₁ s f D) (charge₅₁ s u b D f)) ≤
      γSharp₅₁ * s + ((1 + ν₅₁) * μSharp₅₁ - 1) * f
        + (-δ₅₁ + (δ₅₁ + θ₅₁ + θ₅₁ * δ₅₁) * μSharp₅₁) * u - (1 - θ₅₁) * μSharp₅₁ * b := by
  have h1 := min_le_left (high₅₁ s f u) (min (image₅₁ s f D) (charge₅₁ s u b D f))
  have h2 := (min_le_right (high₅₁ s f u) (min (image₅₁ s f D) (charge₅₁ s u b D f))).trans
    (min_le_left (image₅₁ s f D) (charge₅₁ s u b D f))
  have h3 := (min_le_right (high₅₁ s f u) (min (image₅₁ s f D) (charge₅₁ s u b D f))).trans
    (min_le_right (image₅₁ s f D) (charge₅₁ s u b D f))
  unfold high₅₁ image₅₁ charge₅₁ γSharp₅₁ μSharp₅₁ δ₅₁ θ₅₁ ν₅₁ at *
  by_cases hcase : D ≤ 1807 / 20000 * u
  · linarith
  · linarith

/-- `BSharp₅₁ < 2^{777/50000} < 1.010830`, `ZSharp₅₁ < 2^{-4461/50000} < 0.940032`,
`TSharp₅₁ < 2^{-577/100000} < 0.996009` (exact integer certificates). -/
theorem growthBoundsSharp₅₁ :
    BSharp₅₁ < 1010830 / 1000000 ∧ ZSharp₅₁ < 940032 / 1000000 ∧
    TSharp₅₁ < 996009 / 1000000 := by
  refine ⟨?_, ?_, ?_⟩
  · have hmono : BSharp₅₁ < (2 : ℝ) ^ (((777 : ℕ) : ℝ) / ((50000 : ℕ) : ℝ)) := by
      unfold BSharp₅₁
      apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
      norm_num [ν₅₁, μSharp₅₁]
    have hcert := two_rpow_lt_of_cert (num := 1010830) (den := 1000000) (j := 777) (k := 50000)
      (by norm_num) (by norm_num) (by decide +kernel)
    exact_mod_cast hmono.trans hcert
  · have hmono : ZSharp₅₁ < (2 : ℝ) ^ (-(((4461 : ℕ) : ℝ) / ((50000 : ℕ) : ℝ))) := by
      unfold ZSharp₅₁
      apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
      norm_num [δ₅₁, θ₅₁, μSharp₅₁]
    have hcert := two_rpow_neg_lt_of_cert (num := 940032) (den := 1000000) (j := 4461)
      (k := 50000) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    exact_mod_cast hmono.trans hcert
  · have hmono : TSharp₅₁ < (2 : ℝ) ^ (-(((577 : ℕ) : ℝ) / ((100000 : ℕ) : ℝ))) := by
      unfold TSharp₅₁
      apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
      norm_num [θ₅₁, μSharp₅₁]
    have hcert := two_rpow_neg_lt_of_cert (num := 996009) (den := 1000000) (j := 577)
      (k := 100000) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    exact_mod_cast hmono.trans hcert

/-- Contraction still holds at `μ = 1/159`: rank-two value `< 0.999966`. -/
theorem contractionSharp₅₁ :
    ZSharp₅₁ < 1 ∧ BSharp₅₁ * (1 + ZSharp₅₁) / 2 < 1 ∧
    BSharp₅₁ / 2 + BSharp₅₁ ^ 2 * (TSharp₅₁ + ZSharp₅₁) / 4 < 1 := by
  obtain ⟨hb, hz, ht⟩ := growthBoundsSharp₅₁
  have bp : 0 < BSharp₅₁ := by unfold BSharp₅₁; positivity
  have zp : 0 < ZSharp₅₁ := by unfold ZSharp₅₁; positivity
  have tp : 0 < TSharp₅₁ := by unfold TSharp₅₁; positivity
  refine ⟨by linarith, ?_, ?_⟩
  · calc
      BSharp₅₁ * (1 + ZSharp₅₁) / 2
          < (1010830 / 1000000 : ℝ) * (1 + 940032 / 1000000) / 2 := by gcongr
      _ < 1 := by norm_num
  · calc
      BSharp₅₁ / 2 + BSharp₅₁ ^ 2 * (TSharp₅₁ + ZSharp₅₁) / 4
          < (1010830 / 1000000 : ℝ) / 2 +
            (1010830 / 1000000) ^ 2 * (996009 / 1000000 + 940032 / 1000000) / 4 := by gcongr
      _ < 1 := by norm_num

def potentialSharp₅₁ (s : ℝ) (f u b : ℕ) : ℝ :=
  (2 : ℝ) ^ (γSharp₅₁ * s) * (BSharp₅₁ / 2) ^ f * ZSharp₅₁ ^ u * TSharp₅₁ ^ b

theorem leafBudgetSharp₅₁ (s : ℝ) (D : ℕ → ℕ → ℕ → ℝ) (f u b : ℕ) :
    price₅₁Leaf s D f u b ≤ potentialSharp₅₁ s f u b := by
  unfold price₅₁Leaf potentialSharp₅₁ BSharp₅₁ ZSharp₅₁ TSharp₅₁
  rw [show (2 : ℝ) ^ ((1 + ν₅₁) * μSharp₅₁) / 2 = 2 ^ ((1 + ν₅₁) * μSharp₅₁ - 1) by
    rw [Real.rpow_sub (by norm_num), Real.rpow_one]]
  simp only [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h := dispatchSharp₅₁ s f u b (D f u b)
  unfold γSharp₅₁ θ₅₁ ν₅₁ μSharp₅₁ δ₅₁ at *
  linarith

/-- **Sharpened full history-tree bound: `O*(2^{397297 s / 397500})`** (same leaf bills as Seam 34A). -/
theorem allHistoriesSharp₅₁ (s : ℕ) (D : ℕ → ℕ → ℕ → ℝ) (tree : HistoryTree₁₁₉) :
    total₁₁₉ (price₅₁Leaf s D) tree 0 0 0 ≤ (2 : ℝ) ^ (397297 / 397500 * (s : ℝ)) := by
  have bp : 0 < BSharp₅₁ := by unfold BSharp₅₁; positivity
  have zp : 0 < ZSharp₅₁ := by unfold ZSharp₅₁; positivity
  have tp : 0 < TSharp₅₁ := by unfold TSharp₅₁; positivity
  have pos (f u b) : 0 ≤ potentialSharp₅₁ s f u b := by unfold potentialSharp₅₁; positivity
  have h (f u b) : total₁₁₉ (price₅₁Leaf s D) tree f u b ≤ potentialSharp₅₁ s f u b := by
    induction tree generalizing f u b with
    | leaf => exact leafBudgetSharp₅₁ s D f u b
    | known _ ih => exact ih ..
    | idle _ ih =>
      apply (ih f (u + 1) b).trans
      convert mul_le_of_le_one_right (pos f u b) contractionSharp₅₁.1.le using 1
      unfold potentialSharp₅₁
      ring
    | one _ _ ia ib =>
      apply (add_le_add (ia (f + 1) u b) (ib (f + 1) (u + 1) b)).trans
      convert mul_le_of_le_one_right (pos f u b) contractionSharp₅₁.2.1.le using 1
      unfold potentialSharp₅₁
      ring
    | two _ _ _ ia ib ic =>
      apply (add_le_add (add_le_add (ia (f + 1) u b) (ib (f + 2) u (b + 1)))
        (ic (f + 2) (u + 1) b)).trans
      convert mul_le_of_le_one_right (pos f u b) contractionSharp₅₁.2.2.le using 1
      unfold potentialSharp₅₁
      ring
  have hγ : γSharp₅₁ = 397297 / 397500 := by norm_num [γSharp₅₁, θ₅₁, μSharp₅₁]
  simpa only [potentialSharp₅₁, pow_zero, mul_one, hγ] using h 0 0 0

theorem rateIdentitySharp₅₁ :
    γSharp₅₁ = 397297 / 397500 ∧ γSharp₅₁ < γ₅₁ ∧ γSharp₅₁ < γ₄₂ ∧
    1 / γSharp₅₁ = 397500 / 397297 ∧
    (10005109 : ℝ) / 10000000 < 1 / γSharp₅₁ ∧ 1 / γSharp₅₁ < (10005110 : ℝ) / 10000000 ∧
    1 - γSharp₅₁ = 203 / 397500 := by
  norm_num [γSharp₅₁, θ₅₁, μSharp₅₁, γ₅₁, μ₅₁, γ₄₂, ε₄₂, μ₄₂]

/-- **Sharpened exact integer crossing `N = 1,958`** (12 bits below Seam 34A's `1,970`, 1,366 below
Shield 42's `3,324`): `⌊(397500/397297)·1957⌋₊ = 1957`, `⌊(397500/397297)·1958⌋₊ = 1959`. -/
theorem crossingSharp₅₁ :
    (⌊((397500 : ℝ) / 397297) * 1957⌋₊ = 1957) ∧
    (⌊((397500 : ℝ) / 397297) * 1958⌋₊ = 1959) ∧
    (1958 < ⌊((397500 : ℝ) / 397297) * 1958⌋₊) ∧
    (1958 + 12 = 1970) ∧ (1958 + 1366 = 3324) := by
  refine ⟨?_, ?_, ?_, by omega, by omega⟩
  · apply Nat.floor_eq_iff (by positivity) |>.mpr
    constructor <;> norm_num
  · apply Nat.floor_eq_iff (by positivity) |>.mpr
    constructor <;> norm_num
  · have hlt : (1959 : ℝ) ≤ ((397500 : ℝ) / 397297) * 1958 := by norm_num
    have hfl : 1959 ≤ ⌊((397500 : ℝ) / 397297) * 1958⌋₊ := Nat.le_floor hlt
    omega

def fastEnoughSharp₅₁ (c : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ n s : ℕ, s ≤ ⌊c * n⌋₊ →
    max (23242 * (s : ℝ) / 28433) (γSharp₅₁ * s) ≤ (1 - δ) * n

theorem clockGapSharp₅₁ (c : ℝ) (hc : 0 ≤ c) (cutoff : c < 397500 / 397297) :
    fastEnoughSharp₅₁ c := by
  refine ⟨1 - γSharp₅₁ * c, by rw [rateIdentitySharp₅₁.1]; linarith, fun n s h => ?_⟩
  have v := (show (s : ℝ) ≤ ⌊c * n⌋₊ by exact_mod_cast h).trans (Nat.floor_le (by positivity))
  rw [max_le_iff, rateIdentitySharp₅₁.1]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) s]

/-- Williams transfer at the sharpened cutoff `0 ≤ c < 397500 / 397297` (same interface hypotheses). -/
theorem enpNotSubsetMcAtSharp₅₁
    (ENP : Set Language) (W : Language) (hW : W ∈ ENP)
    (N : ℕ → ℕ) (hpad : Tendsto N atTop atTop)
    (yes : ℕ → Prop) (score : ∀ m, (Cube (N m) → Bit) → ℝ)
    (hBSV : ∀ᶠ m in atTop, (yes m → score m (W (N m)) = 0) ∧
      (¬ yes m → ∀ word, 1 / 2 ≤ score m word))
    (fast : Set (ℕ → Prop))
    (hSim : ∀ q : ℚ, 0 ≤ q → fastEnoughSharp₅₁ q →
      accepts (fun n => RhoFloor.Frontier.Track25.MCCircuit n 1) (fun _ d => d.mcSize) mc1Eval
        N score q ∈ fast)
    (hHier : ∀ L ∈ fast, ¬ ∀ᶠ m in atTop, yes m ↔ L m) :
    ∀ c : ℝ, 0 ≤ c → c < 397500 / 397297 → ¬ ENP ⊆ {V | P521MCAt c V} := by
  intro c hc hcut inclusion
  obtain ⟨q, lo, hi⟩ := exists_rat_btwn hcut
  have qpos : 0 ≤ (q : ℝ) := hc.trans lo.le
  apply hHier _ (hSim q (by exact_mod_cast qpos) (clockGapSharp₅₁ q qpos hi))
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

/-! ## Section 3: Seam 34A / 33A Bonus Theorems (Exact Arithmetic) -/

/-- **Seam 34A §1.3 uniform depth-two bound:** with `m` first-layer and `s - m` second-layer sites,
pinning the operand changes of rank `≤ min(m, 2(s - m))` leaves a quadratic sum, so the exponent is
at most `min m (2(s - m)) ≤ 2s / 3`. -/
theorem depth_two_common_readout₅₁ (m s : ℝ) : min m (2 * (s - m)) ≤ 2 * s / 3 := by
  rw [min_le_iff]
  by_cases h : 3 * m ≤ 2 * s
  · left; linarith
  · right; linarith

/-- **Seam 34A §2.3 total binary gates:** a cubic core on `b = 2(s' - u)` vertices has edge cutwidth
`.13880 b`, four values per crossing edge, so `min u (.5552 (s' - u)) ≤ (.5552 / 1.5552) s' < .357 s'`
(handling every ratio below `1.5552 / .5552 > 2.79`). -/
theorem total_gates₅₁ (u s : ℝ) :
    min u (5552 / 10000 * (s - u)) ≤ 5552 / 15552 * s ∧
    (5552 : ℝ) / 15552 < 357 / 1000 ∧
    (5552 : ℝ) / 10000 = 2 * (2 * (13880 / 100000)) ∧
    (279 : ℝ) / 100 < 15552 / 5552 := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
  rw [min_le_iff]
  by_cases h : 15552 * u ≤ 5552 * s
  · left; linarith
  · right; linarith

/-- **Seam 34A §3.5 check-free pairs:** without fresh row tests the erasure and reverse scan give
`min (m - D) ((1 - θ) m + θ D) ≤ m / (1 + θ)`, which is already below `N` past `1.08 N`. -/
theorem zero_check_pair₅₁ (m D : ℝ) :
    min (m - D) ((1 - θ₅₁) * m + θ₅₁ * D) ≤ m / (1 + θ₅₁) ∧
    (108 : ℝ) / 100 * (1 / (1 + θ₅₁)) < 1 := by
  refine ⟨?_, by norm_num [θ₅₁]⟩
  unfold θ₅₁
  rw [min_le_iff]
  by_cases h : (1 + 812 / 10000) * D ≥ 812 / 10000 * m
  · left; rw [le_div_iff₀ (by norm_num)]; linarith
  · right; rw [le_div_iff₀ (by norm_num)]; linarith

/-- **Seam 34A §4.2 single-circuit width threshold (integrality):** the cheaper of raw rank `r` and
full intersection width `≤ 2s + 1 - r` never beats `s`: `min r (2s + 1 - r) ≤ s`. -/
theorem single_width_threshold₅₁ (r s : ℕ) : min r (2 * s + 1 - r) ≤ s := by
  omega

/-- **Seam 34A §4.1 / §5.1 hostile example gate counts (exact):**
`L + 6M + 2 = 1.01 N` original products, the sharing compiler needs `g = L + l + 2(6M + 2) = 1.223 N + 2`,
and the single bound `(4)` then gives `(23242/28433) g < N - 1` for every real `N ≥ 10000`
(hence for the probe's `60000`, `120000`, `600000`), while Track 114's `23210/28371` does not
(`(23210/28371) · 1.223 > 1`). Also `(23242/28433) · 1.223 = 14212483 / 14216500`, and the
sharing slack at `1.01 N` is `k ≤ .213 N`. -/
theorem hostile_example_counts₅₁ :
    (∀ N : ℝ, 10000 ≤ N →
      23242 / 28433 * (1223 / 1000 * N + 2) < N - 1) ∧
    (1223 : ℝ) / 1000 * (23242 / 28433) = 14212483 / 14216500 ∧
    (14212483 : ℝ) / 14216500 < 1 ∧
    (1223 : ℝ) / 1000 * (23210 / 28371) > 1 ∧
    (1223 : ℝ) / 1000 * (23210 / 28371) = 2838583 / 2837100 ∧
    ((101 : ℝ) / 100 + 213 / 1000) * (23242 / 28433) < 1 ∧
    (∀ N : ℕ, 0 < N → N % 60000 = 0 →
      1008 * N / 1000 - 2 + 6 * (N / 3000) + 2 = 101 * N / 100 ∧
      1008 * N / 1000 - 2 + 211 * N / 1000 + 2 * (6 * (N / 3000) + 2) = 1223 * N / 1000 + 2) ∧
    (23242 * (1223 * 60000 / 1000 + 2) < 28433 * (60000 - 1) ∧
     23242 * (1223 * 120000 / 1000 + 2) < 28433 * (120000 - 1) ∧
     23242 * (1223 * 600000 / 1000 + 2) < 28433 * (600000 - 1)) := by
  refine ⟨fun N hN => by linarith, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_, by norm_num⟩
  intro N hpos hN
  obtain ⟨q, rfl⟩ : ∃ q, N = 60000 * q := ⟨N / 60000, by omega⟩
  constructor <;> omega

/-- **Seam 34A §4 disagreement arithmetic:** endpoint conjunction masses `1/8` give pair
disagreement `2 · (1/8)(7/8) = 7/32 > 1/6`, sign mean `9/16 = (1 - 2/8)² > 1/3`, and the
`η`-gap `25/32 - 7/32 = 9/16`. -/
theorem hostile_example_probabilities₅₁ :
    (2 : ℝ) * (1 / 8) * (7 / 8) = 7 / 32 ∧ (7 : ℝ) / 32 > 1 / 6 ∧
    1 - 2 * ((7 : ℝ) / 32) = 9 / 16 ∧ ((1 : ℝ) - 2 / 8) ^ 2 = 9 / 16 ∧
    (9 : ℝ) / 16 > 1 / 3 ∧ (25 : ℝ) / 32 - 7 / 32 = 9 / 16 := by norm_num

/-- **The complete list of `probe_seam34a.py` integer certificates, kernel-checked:**
`A, X, P = (670635148, 746570289, 618030525) / 10⁹` certify `2^{-a}, 2^{-x}, 2^{-p}` from above;
`(A + A²)^20000 < 2^3281`, `(X + X² A)^20000 < 2^3281`, `P + P² < 1`; `7^125 < 2^351`,
`3^200 < 2^317`; `φ^4000 < 2^2777`; `Y = 4106127/10⁷ > 2^{-2Aσ}` and `(1 + Y)^10000 < 2^4964`;
block-test constants `z = .941` (`z^20000 · 2^1807 > 1`), `ρ = .9855` (`4((3+z)/(4ρ))^10000 < 1`,
`ρ^1000 · 2^21 < 1`). -/
theorem seam34a_integer_certificates :
    10 ^ 180000 < 2 ^ 11528 * 670635148 ^ 20000 ∧
    10 ^ 180000 < 2 ^ 8433 * 746570289 ^ 20000 ∧
    10 ^ 36000 < 2 ^ 2777 * 618030525 ^ 4000 ∧
    618030525 * 10 ^ 9 + 618030525 ^ 2 < 10 ^ 18 ∧
    (670635148 * 1670635148) ^ 20000 < 2 ^ 3281 * 10 ^ 360000 ∧
    (746570289 * 10 ^ 18 + 746570289 ^ 2 * 670635148) ^ 20000 < 2 ^ 3281 * 10 ^ 540000 ∧
    7 ^ 125 < 2 ^ 351 ∧ 3 ^ 200 < 2 ^ 317 ∧
    161804 ^ 4000 < 2 ^ 2777 * 100000 ^ 4000 ∧
    10 ^ 140000 < 2 ^ 25683 * 4106127 ^ 20000 ∧
    14106127 ^ 10000 < 2 ^ 4964 * 10 ^ 70000 ∧
    1000 ^ 20000 < 2 ^ 1807 * 941 ^ 20000 ∧
    4 * 3941 ^ 10000 < 3942 ^ 10000 ∧
    1971 ^ 1000 * 2 ^ 21 < 2000 ^ 1000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ## Section 4: Master Shield 51 Suite -/

/-- **Master `Prop` bundle for Shield 51 (Seam 34A port, drop-in upgrade to Shield 42):**
1. Single-output dispatch `23242 / 28433` with all three branching inequalities, the convex hull,
   the cyclic `18193 / 20000` dispatch, and literal `NIST P-521` bounds;
2. Translated-pair clock `γ₅₁ = 399797 / 400000 < γ₄₂ < γ₀`, golden-ratio / Hölder constants,
   contraction, the full history-tree bound for every nonnegative deficiency function, the
   `N = 1,970` crossing, and the `E^NP ⊄ MC(⌊cN⌋)` transfer for all `0 ≤ c < 400000 / 399797`;
3. Seam 34A / 33A bonus theorems and the kernel-checked integer certificate list;
4. Shield 42's `P521WilliamsFrontierSuite` verbatim. -/
def P521Shield51Suite : Prop :=
  -- 1. Single-output exact #SAT dispatch (23242/28433 < 72531/88660 < 23210/28371)
  ((2 : ℝ) ^ (-(x₅₁ + b₅₁)) + (2 : ℝ) ^ (-(2 * x₅₁ + a₅₁ + b₅₁)) < 1 ∧
   (2 : ℝ) ^ (-(a₅₁ + b₅₁)) + (2 : ℝ) ^ (-(2 * a₅₁ + b₅₁)) < 1 ∧
   (2 : ℝ) ^ (-pPair₅₁) + (2 : ℝ) ^ (-(2 * pPair₅₁)) < 1 ∧
   (∀ k m : ℝ, 0 ≤ m → min (tri₅₁ k m) (d₅₁ * m) ≤ a₅₁ * k + b₅₁ * m) ∧
   (∀ m r : ℝ, min r (price₅₁ (2 * m - r) m 0) ≤ 23242 * m / 28433) ∧
   (∀ m D : ℝ, 0 ≤ m →
     min (price₅₁ (3 * m - D) m 0) (v₅₁ * D + (1 - 2 * v₅₁) * m) ≤ 18193 * m / 20000) ∧
   (23242 : ℝ) / 28433 < 72531 / 88660 ∧ (72531 : ℝ) / 88660 < 23210 / 28371 ∧
   (88660 : ℝ) / 72531 < 28433 / 23242 ∧
   (∀ m r : ℝ, m ≤ 521 → min r (price₅₁ (2 * m - r) m 0) < 42589 / 100) ∧
   (∀ m r : ℝ, m ≤ 1042 → min r (price₅₁ (2 * m - r) m 0) < 85177 / 100)) ∧
  -- 2. Translated-pair exact #SAT clock (γ₅₁ = 399797/400000, N = 1,970)
  ((γ₅₁ = 399797 / 400000 ∧ γ₅₁ < γ₄₂ ∧ γ₄₂ < γ₀ ∧
    (10005077 : ℝ) / 10000000 < 1 / γ₅₁ ∧ 1 / γ₅₁ < (10005078 : ℝ) / 10000000) ∧
   (1 + 1 / φ₅₁ < φ₅₁ ∧ φ₅₁ < (2 : ℝ) ^ pPair₅₁) ∧
   (1 + (2 : ℝ) ^ (-(2 * A₅₁ * σ₅₁)) < (2 : ℝ) ^ L₂₅₁ ∧
    2 * θ₅₁ * (1 + A₅₁) ≤ 1 - L₂₅₁ ∧ 1 + A₅₁ * pPair₅₁ / (1 + A₅₁) ≤ ν₅₁) ∧
   (∀ ℓ f g D : ℝ, 0 ≤ f → g ≤ f → D ≤ ℓ →
     envelope₅₁ ℓ f g D ≤ (1 - θ₅₁) * ℓ + θ₅₁ * D + ν₅₁ * f) ∧
   (Z₅₁ < 1 ∧ B₅₁ * (1 + Z₅₁) / 2 < 1 ∧ B₅₁ / 2 + B₅₁ ^ 2 * (T₅₁ + Z₅₁) / 4 < 1) ∧
   (∀ (s : ℕ) (D : ℕ → ℕ → ℕ → ℝ) (tree : HistoryTree₁₁₉),
     total₁₁₉ (price₅₁Leaf s D) tree 0 0 0 ≤ (2 : ℝ) ^ (399797 / 400000 * (s : ℝ))) ∧
   (⌊((400000 : ℝ) / 399797) * 1969⌋₊ = 1969 ∧
    ⌊((400000 : ℝ) / 399797) * 1970⌋₊ = 1971 ∧
    1970 < ⌊((400000 : ℝ) / 399797) * 1970⌋₊ ∧ 1970 + 1354 = 3324)) ∧
  -- 3. Concrete Track25.MCCircuit E^NP ⊄ MC(⌊cN⌋) transfer up to 400000 / 399797
  (∀ (ENP : Set Language) (W : Language), W ∈ ENP →
    ∀ (N : ℕ → ℕ), Tendsto N atTop atTop →
    ∀ (yes : ℕ → Prop) (score : ∀ m, (Cube (N m) → Bit) → ℝ),
      (∀ᶠ m in atTop, (yes m → score m (W (N m)) = 0) ∧
        (¬ yes m → ∀ word, 1 / 2 ≤ score m word)) →
    ∀ (fast : Set (ℕ → Prop)),
      (∀ q : ℚ, 0 ≤ q → fastEnough₅₁ q →
        accepts (fun n => RhoFloor.Frontier.Track25.MCCircuit n 1) (fun _ d => d.mcSize) mc1Eval
          N score q ∈ fast) →
      (∀ L ∈ fast, ¬ ∀ᶠ m in atTop, yes m ↔ L m) →
      ∀ c : ℝ, 0 ≤ c → c < 400000 / 399797 → ¬ ENP ⊆ {V | P521MCAt c V}) ∧
  -- 3b. Shield 51 bonus sharpening μ = 1/159 (γ = 397297/397500 < γ₅₁, crossing N = 1,958)
  ((γSharp₅₁ = 397297 / 397500 ∧ γSharp₅₁ < γ₅₁ ∧ 1 - γSharp₅₁ = 203 / 397500) ∧
   (ZSharp₅₁ < 1 ∧ BSharp₅₁ * (1 + ZSharp₅₁) / 2 < 1 ∧
    BSharp₅₁ / 2 + BSharp₅₁ ^ 2 * (TSharp₅₁ + ZSharp₅₁) / 4 < 1) ∧
   (∀ (s : ℕ) (D : ℕ → ℕ → ℕ → ℝ) (tree : HistoryTree₁₁₉),
     total₁₁₉ (price₅₁Leaf s D) tree 0 0 0 ≤ (2 : ℝ) ^ (397297 / 397500 * (s : ℝ))) ∧
   (⌊((397500 : ℝ) / 397297) * 1957⌋₊ = 1957 ∧ ⌊((397500 : ℝ) / 397297) * 1958⌋₊ = 1959 ∧
    1958 < ⌊((397500 : ℝ) / 397297) * 1958⌋₊ ∧ 1958 + 12 = 1970) ∧
   (∀ (ENP : Set Language) (W : Language), W ∈ ENP →
    ∀ (N : ℕ → ℕ), Tendsto N atTop atTop →
    ∀ (yes : ℕ → Prop) (score : ∀ m, (Cube (N m) → Bit) → ℝ),
      (∀ᶠ m in atTop, (yes m → score m (W (N m)) = 0) ∧
        (¬ yes m → ∀ word, 1 / 2 ≤ score m word)) →
    ∀ (fast : Set (ℕ → Prop)),
      (∀ q : ℚ, 0 ≤ q → fastEnoughSharp₅₁ q →
        accepts (fun n => RhoFloor.Frontier.Track25.MCCircuit n 1) (fun _ d => d.mcSize) mc1Eval
          N score q ∈ fast) →
      (∀ L ∈ fast, ¬ ∀ᶠ m in atTop, yes m ↔ L m) →
      ∀ c : ℝ, 0 ≤ c → c < 397500 / 397297 → ¬ ENP ⊆ {V | P521MCAt c V})) ∧
  -- 4. Seam 34A / 33A bonus theorems & integer certificates
  ((∀ m s : ℝ, min m (2 * (s - m)) ≤ 2 * s / 3) ∧
   (∀ u s : ℝ, min u (5552 / 10000 * (s - u)) ≤ 5552 / 15552 * s) ∧
   (5552 : ℝ) / 15552 < 357 / 1000 ∧
   (∀ m D : ℝ, min (m - D) ((1 - θ₅₁) * m + θ₅₁ * D) ≤ m / (1 + θ₅₁)) ∧
   (∀ r s : ℕ, min r (2 * s + 1 - r) ≤ s) ∧
   (∀ N : ℝ, 10000 ≤ N → 23242 / 28433 * (1223 / 1000 * N + 2) < N - 1) ∧
   γ₅₁ * (101 / 100) > 1 ∧
   (7 ^ 125 < 2 ^ 351 ∧ 3 ^ 200 < 2 ^ 317 ∧
    (670635148 * 1670635148) ^ 20000 < 2 ^ 3281 * 10 ^ 360000)) ∧
  -- 5. Shield 42 verbatim
  P521WilliamsFrontierSuite

/-- **Master theorem for Shield 51 (`0 sorry`, `0 admit`, `0 native_decide`, standard 3 axioms).** -/
theorem p521_shield51_suite : P521Shield51Suite :=
  ⟨⟨rank_three_price₅₁, binary_split_price₅₁, pair_split_price₅₁,
    unary_convex₅₁,
    fun m r => (single_output_dispatch₅₁ m r).2.1,
    fun m D hm => cyclic_dispatch₅₁ m D hm,
    (single_output_dispatch₅₁ 0 0).2.2.2.1,
    (single_output_dispatch₅₁ 0 0).2.2.2.2.1,
    (single_output_dispatch₅₁ 0 0).2.2.2.2.2.1,
    p521_single_output_upgrade₅₁.1,
    p521_single_output_upgrade₅₁.2.2.1⟩,
   ⟨⟨rate_identity₅₁.1, rate_identity₅₁.2.1, rate_identity₅₁.2.2.1,
     rate_identity₅₁.2.2.2.2.2.2.1, rate_identity₅₁.2.2.2.2.2.2.2.1⟩,
    ⟨golden_ratio₅₁.1, golden_ratio₅₁.2.1⟩,
    ⟨negative_moment₅₁.2.1, negative_moment₅₁.2.2.1, negative_moment₅₁.2.2.2⟩,
    holder_envelope₅₁,
    contraction₅₁,
    fun s D tree => all_histories₅₁ s D tree,
    ⟨translated_pair_savings₅₁.2.1, translated_pair_savings₅₁.2.2.1,
     translated_pair_savings₅₁.2.2.2.1, translated_pair_savings₅₁.2.2.2.2.1⟩⟩,
   fun ENP W hW N hpad yes score hBSV fast hSim hHier =>
     enp_not_subset_mcAt₅₁ ENP W hW N hpad yes score hBSV fast hSim hHier,
   ⟨⟨rateIdentitySharp₅₁.1, rateIdentitySharp₅₁.2.1, rateIdentitySharp₅₁.2.2.2.2.2.2⟩,
    contractionSharp₅₁,
    fun s D tree => allHistoriesSharp₅₁ s D tree,
    ⟨crossingSharp₅₁.1, crossingSharp₅₁.2.1, crossingSharp₅₁.2.2.1, crossingSharp₅₁.2.2.2.1⟩,
    fun ENP W hW N hpad yes score hBSV fast hSim hHier =>
      enpNotSubsetMcAtSharp₅₁ ENP W hW N hpad yes score hBSV fast hSim hHier⟩,
   ⟨depth_two_common_readout₅₁,
    fun u s => (total_gates₅₁ u s).1,
    (total_gates₅₁ 0 0).2.1,
    fun m D => (zero_check_pair₅₁ m D).1,
    single_width_threshold₅₁,
    hostile_example_counts₅₁.1,
    rate_identity₅₁.2.2.2.2.2.2.2.2,
    ⟨seam34a_integer_certificates.2.2.2.2.2.2.1, seam34a_integer_certificates.2.2.2.2.2.2.2.1,
     seam34a_integer_certificates.2.2.2.2.1⟩⟩,
   p521_williams_frontier_suite⟩

end
end RhoFloor.P521Seam34ASharpSATUpgrade
