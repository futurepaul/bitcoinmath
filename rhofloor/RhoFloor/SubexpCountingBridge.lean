module

public import RhoFloor.ComplexityBridge
public import RhoFloor.RangeAvoidance
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Sqrt

/-!
# Post-ETH Subexponential ECDLP Hardening & `#SAT`-Driven Range Avoidance Bridge

This module develops two tightly coupled bridges in response to post-ETH subexponential complexity
paradigms (including subexponential DLP claims such as `2^(O(ℓ / √(log log ℓ))) = p^(o(1))` and
Ryan Williams / Wu–Wang's subexponential `#SAT`-to-circuit-lower-bounds algorithmic method):

1. **Part 1 — Post-ETH Target Hardening (`AsymptoticSuperpolyECDLP` & `AsymptoticSubexpECDLP`):**
   * Defines `AsymptoticSuperpolyECDLP kMin` (`∀ d, ∃ L₀, ∀ ℓ ≥ L₀, ℓ^d < C.size`) and
     `AsymptoticSubexpECDLP kMin f` for any superpolynomial growth function `f : ℕ → ℕ` (`IsSuperpoly f`).
   * Proves the full implication hierarchy:
     `AsymptoticRhoFloor kMin`
       `→ AsymptoticExpECDLP kMin` (`asymptoticRhoFloor_implies_asymptoticExpECDLP`)
       `→ AsymptoticSubexpECDLP kMin sqrtSubexp` (`asymptoticExpECDLP_implies_sqrtSubexpECDLP`)
       `→ AsymptoticSuperpolyECDLP kMin` (`asymptoticSubexpECDLP_implies_asymptoticSuperpolyECDLP`,
         `asymptoticExpECDLP_implies_asymptoticSuperpolyECDLP`)
       `→ ¬ HasPolySizeCircuits ecdlpBitInputBits (ECDLPBitFunc kMin)`
         (`asymptoticSuperpolyECDLP_implies_ECDLPBit_not_Ppoly`).
   * Proves a concrete separation witness `sqrtSubexp ℓ = 2 ^ Nat.sqrt ℓ` that is strictly
     superpolynomial (`sqrtSubexp_isSuperpoly`) yet strictly subexponential
     (`sqrtSubexp_isSubexp`, `sqrtSubexp_lt_any_exp`), showing why even a `2^(o(ℓ))` subexponential
     algorithm refutes `AsymptoticExpECDLP` (`subexp_algorithm_refutes_asymptoticExpECDLP`) while
     `AsymptoticSuperpolyECDLP` / `AsymptoticSubexpECDLP` STILL force `ECDLPBit ∉ P/poly`.

2. **Part 2 — Exact & Approximate `#SAT`-Driven Range Avoidance (`Avoid`) on `Cslib` `BoolCircuit`:**
   * Defines exact `#SAT` (`satCount`) and prefix-hit counting (`prefixRangeCount`) on `Cslib`
     `BoolCircuit`, together with a constructive prefix-matching circuit `prefixMatchCircuit ht G p`
     of size `≤ G.size + 2 * t + 1` satisfying `satCount (prefixMatchCircuit ht G p) = prefixRangeCount ht G p`.
   * **Theorem A (`avoid_of_prefix_counting`):** Greedy bit-by-bit conditional-expectation selection
     (`avoidBitByBitExact`) deterministically outputs an explicit string `y : Fin k → Bool` with
     `AvoidsRange G y` using **exact `m + 1` `#SAT` queries** of size `≤ G.size + 2 * (m + 1) + 1`,
     via the invariant `2 ^ t * prefixRangeCount ≤ 2 ^ m`.
   * **Theorem B (`avoid_of_approx_counting`, `avoid_of_additive_approx_schedule`,
     `avoid_of_mult_approx_counting`, `avoid_of_density_margin_counting`):** Proves that approximate
     `#SAT` / `CAPP` oracles STILL drive `prefixRangeCount` strictly to `0` under decaying additive
     error (`2^(t+1) * e t ≤ 2^m`, `T = 2*m + 2`), arbitrary multiplicative approximation
     (`lo * satCount ≤ d * O ≤ hi * satCount`), or remaining-density additive margin `< 1/2`
     (`α * e_t ≤ β * c_t` with `2 * β < α`).
   * **Theorem C (`exists_universalTruthTableGen`, `counting_algo_implies_explicit_hard_truthTable`,
     `shannon_counting_explicit_hard_truthTable`, `nontrivial_satCount_savings_implies_avoid_in_time`,
     `subexp_counting_implies_circuit_lower_bound`):** Synthesizes a genuine `Cslib` universal
     truth-table generator `universalTruthTableGen ℓ s : BoolCircuit (encBits ℓ s) (2 ^ ℓ)` covering
     every `BoolCircuit ℓ 1` of size `≤ s`, plugs Theorems A & B in to construct explicit hard
     truth tables (`> 2^ℓ / (4ℓ)` gates for `ℓ ≥ 6`, hence `∉ P/poly`), and connects non-trivial
     `#SAT` savings `σ` (`σ * cost ≤ 2^m`) directly to faster-than-brute-force `Avoid` and explicit
     circuit lower bounds.
   * **Theorem D (`avoidOracleTree`, `avoid_is_target_agnostic`,
     `ecdlp_not_Ppoly_of_reduction_from_avoid`):** Exact honesty guardrail showing
     `avoidBitByBitExact` is realized by an explicit `(m + 1)`-query `OracleTree` (querying
     circuits of size `G.size + 2 * (m + 1) + 1`; `SatCountAlgo.cost` is an uninterpreted abstract
     cost parameter rather than formalized Turing-machine `FP^{#SAT}` / `E^{#SAT}` runtime),
     proving that truth-table-generator `Avoid` is target-agnostic (a 1-bit extension forces every
     avoidance witness to miss any fixed target function), and isolating the exact missing reduction
     from the explicit `Avoid` hard family to `ECDLPBitFunc`.
-/

@[expose] public section

namespace RhoFloor.SubexpCountingBridge

open Cslib.Circuits
open RhoFloor.CircuitDefs
open RhoFloor.ComplexityBridge
open RhoFloor.NaturalProofs
open RhoFloor.RangeAvoidance

/-! ## Part 1. Post-ETH Target Hardening: `AsymptoticSuperpolyECDLP` & `AsymptoticSubexpECDLP` -/

/-- A growth function `f : ℕ → ℕ` is **superpolynomial** (`f(ℓ) = ℓ^{ω(1)}`) if it eventually
strictly dominates every polynomial `ℓ ^ d`. -/
def IsSuperpoly (f : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, ∃ L₀ : ℕ, ∀ ℓ ≥ L₀, ℓ ^ d < f ℓ

/-- A growth function `f : ℕ → ℕ` is **strictly subexponential** (`f(ℓ) = 2^{o(ℓ)}`) if for every
integer denominator `c > 0`, `f ℓ < 2 ^ (ℓ / c)` for all sufficiently large `ℓ`. -/
def IsSubexp (f : ℕ → ℕ) : Prop :=
  ∀ c : ℕ, 0 < c → ∃ L₀ : ℕ, ∀ ℓ ≥ L₀, f ℓ < 2 ^ (ℓ / c)

/-- **Post-ETH Asymptotic Superpolynomial ECDLP Conjecture (curve-as-input):**
For every polynomial degree `d : ℕ`, for all sufficiently large `ℓ`, every `Cslib` Boolean circuit
solving ECDLP on all good `ℓ`-bit curves with probability `≥ 1/2` has size strictly exceeding `ℓ^d`.
This strictly relaxes `AsymptoticExpECDLP` (surviving any `2^{o(ℓ)}` subexponential breakthrough)
while preserving `ECDLPBitFunc kMin ∉ P/poly`. -/
def AsymptoticSuperpolyECDLP (kMin : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, ∃ L₀ : ℕ, ∀ ℓ ≥ L₀,
    ∀ C : BoolCircuit (curveInputBits ℓ) ℓ,
      SolvesAllGoodCurves (kMin := kMin) C 1 2 →
      ℓ ^ d < C.size

/-- **Asymptotic Subexponential ECDLP Floor (parameterized by growth function `f : ℕ → ℕ`):**
For all sufficiently large `ℓ`, every `Cslib` Boolean circuit solving ECDLP on all good `ℓ`-bit
curves with probability `≥ 1/2` has size at least `f ℓ`. When `IsSuperpoly f` (e.g.
`f ℓ = 2 ^ Nat.sqrt ℓ` or `2 ^ (ℓ / √(log log ℓ))`), this still implies `AsymptoticSuperpolyECDLP`
and `ECDLPBitFunc kMin ∉ P/poly`. -/
def AsymptoticSubexpECDLP (kMin : ℕ → ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ L₀ : ℕ, ∀ ℓ ≥ L₀,
    ∀ C : BoolCircuit (curveInputBits ℓ) ℓ,
      SolvesAllGoodCurves (kMin := kMin) C 1 2 →
      f ℓ ≤ C.size

/-- Concrete subexponential-yet-superpolynomial separation witness: `f(ℓ) = 2 ^ ⌊√ℓ⌋`. -/
def sqrtSubexp (ℓ : ℕ) : ℕ := 2 ^ Nat.sqrt ℓ

private theorem pow_le_descFactorial_of_forall {n a : ℕ} :
    ∀ k : ℕ, (∀ i : ℕ, i < k → a ≤ n - i) → a ^ k ≤ n.descFactorial k
  | 0, _ => by simp
  | k + 1, h => by
      rw [pow_succ', Nat.descFactorial_succ]
      exact Nat.mul_le_mul (h k (Nat.lt_succ_self k))
        (pow_le_descFactorial_of_forall k fun i hi => h i (Nat.lt_succ_of_lt hi))

/-- Pure-`ℕ` exponential domination over every polynomial: for every degree `d : ℕ`, there exists
`N₀` such that `n ^ d < 2 ^ n` for all `n ≥ N₀`. -/
theorem pow_lt_two_pow_of_ge (d : ℕ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, n ^ d < 2 ^ n := by
  let M : ℕ := 2 ^ (d + 1) * (d + 1).factorial
  refine ⟨max (2 * d) (M + 1), fun n hn => ?_⟩
  have h2d : 2 * d ≤ n := le_trans (le_max_left _ _) hn
  have hMn : M < n := lt_of_lt_of_le (Nat.lt_succ_self M) (le_trans (le_max_right _ _) hn)
  have hM_pos : 0 < M :=
    Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) (Nat.factorial_pos (d + 1))
  have hn_pos : 0 < n := lt_trans hM_pos hMn
  have hd1_le_M : d + 1 ≤ M := by
    calc d + 1 ≤ (d + 1).factorial := Nat.self_le_factorial (d + 1)
      _ = 1 * (d + 1).factorial := (one_mul _).symm
      _ ≤ 2 ^ (d + 1) * (d + 1).factorial :=
          Nat.mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 2))
  have hd1_lt_n : d + 1 < n := lt_of_le_of_lt hd1_le_M hMn
  have hchoose_le : n.choose (d + 1) ≤ 2 ^ n := by
    rw [← Nat.sum_range_choose n]
    exact Finset.single_le_sum (f := fun k => n.choose k) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  have hdesc : (n - d) ^ (d + 1) ≤ n.descFactorial (d + 1) :=
    pow_le_descFactorial_of_forall (d + 1) fun i hi => by omega
  have h2sub : n ≤ 2 * (n - d) := by omega
  have hmul_lt : M * n ^ d < M * 2 ^ n := by
    calc M * n ^ d
        < n * n ^ d := Nat.mul_lt_mul_of_pos_right hMn (Nat.pow_pos hn_pos)
      _ = n ^ (d + 1) := (pow_succ' n d).symm
      _ ≤ (2 * (n - d)) ^ (d + 1) := Nat.pow_le_pow_left h2sub (d + 1)
      _ = 2 ^ (d + 1) * (n - d) ^ (d + 1) := mul_pow 2 (n - d) (d + 1)
      _ ≤ 2 ^ (d + 1) * n.descFactorial (d + 1) := Nat.mul_le_mul_left _ hdesc
      _ = 2 ^ (d + 1) * ((d + 1).factorial * n.choose (d + 1)) := by
          rw [Nat.descFactorial_eq_factorial_mul_choose]
      _ = M * n.choose (d + 1) := by dsimp only [M]; ring
      _ ≤ M * 2 ^ n := Nat.mul_le_mul_left M hchoose_le
  exact Nat.lt_of_mul_lt_mul_left hmul_lt

/-- **Separation Witness (Superpolynomial Side):** `sqrtSubexp ℓ = 2 ^ Nat.sqrt ℓ` strictly
dominates every polynomial `ℓ ^ d` for all sufficiently large `ℓ`. -/
theorem sqrtSubexp_isSuperpoly : IsSuperpoly sqrtSubexp := by
  intro d
  obtain ⟨K₀, hK₀⟩ := pow_lt_two_pow_of_ge (4 * d)
  let K : ℕ := max K₀ 2
  refine ⟨K ^ 2, fun ℓ hℓ => ?_⟩
  have hk_ge_K : K ≤ Nat.sqrt ℓ := Nat.le_sqrt.mpr (by simpa [pow_two] using hℓ)
  have hk_ge_K₀ : K₀ ≤ Nat.sqrt ℓ := le_trans (le_max_left K₀ 2) hk_ge_K
  have hk_ge_2 : 2 ≤ Nat.sqrt ℓ := le_trans (le_max_right K₀ 2) hk_ge_K
  have hk_succ_le : Nat.sqrt ℓ + 1 ≤ (Nat.sqrt ℓ) ^ 2 := by
    nlinarith [pow_two (Nat.sqrt ℓ)]
  have hℓ_le : ℓ ≤ (Nat.sqrt ℓ) ^ 4 := by
    have hlt : ℓ < (Nat.sqrt ℓ + 1) ^ 2 := by
      simpa [pow_two] using Nat.lt_succ_sqrt ℓ
    calc ℓ ≤ (Nat.sqrt ℓ + 1) ^ 2 := le_of_lt hlt
      _ ≤ ((Nat.sqrt ℓ) ^ 2) ^ 2 := Nat.pow_le_pow_left hk_succ_le 2
      _ = (Nat.sqrt ℓ) ^ 4 := by rw [← pow_mul]
  calc ℓ ^ d
      ≤ ((Nat.sqrt ℓ) ^ 4) ^ d := Nat.pow_le_pow_left hℓ_le d
    _ = (Nat.sqrt ℓ) ^ (4 * d) := by rw [← pow_mul]
    _ < 2 ^ Nat.sqrt ℓ := hK₀ (Nat.sqrt ℓ) hk_ge_K₀

/-- **Separation Witness (Subexponential Side, pure `ℕ`):** For every `c > 0`,
`2 ^ Nat.sqrt ℓ < 2 ^ (ℓ / c)` for all sufficiently large `ℓ`. -/
theorem sqrtSubexp_isSubexp : IsSubexp sqrtSubexp := by
  intro c hc
  refine ⟨(2 * c) ^ 2, fun ℓ hℓ => ?_⟩
  have hk_ge : 2 * c ≤ Nat.sqrt ℓ := Nat.le_sqrt.mpr (by simpa [pow_two] using hℓ)
  have hsq : Nat.sqrt ℓ * Nat.sqrt ℓ ≤ ℓ := Nat.sqrt_le ℓ
  have hmul : (Nat.sqrt ℓ + 1) * c ≤ ℓ := by nlinarith
  have hlt : Nat.sqrt ℓ < ℓ / c := by
    have hle : Nat.sqrt ℓ + 1 ≤ ℓ / c := (Nat.le_div_iff_mul_le hc).mpr hmul
    omega
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) hlt

/-- **Separation Witness (Subexponential Side, real exponent):** For every `c : ℝ` with `0 < c`,
`2 ^ Nat.sqrt ℓ < 2 ^ (c * ℓ)` for all sufficiently large `ℓ`. -/
theorem sqrtSubexp_lt_any_exp (c : ℝ) (hc : 0 < c) :
    ∃ L₀ : ℕ, ∀ ℓ ≥ L₀, ((sqrtSubexp ℓ : ℕ) : ℝ) < (2 : ℝ) ^ (c * (ℓ : ℝ)) := by
  obtain ⟨q, hq⟩ := Archimedean.arch (1 : ℝ) hc
  rw [nsmul_eq_mul, mul_comm] at hq
  have hq_pos : 0 < q := by
    by_contra h0
    have hq0 : q = 0 := by omega
    rw [hq0, Nat.cast_zero, mul_zero] at hq
    exact not_lt_of_ge hq zero_lt_one
  obtain ⟨L₀, hL₀⟩ := sqrtSubexp_isSubexp q hq_pos
  refine ⟨L₀, fun ℓ hℓ => ?_⟩
  have hlt_nat : sqrtSubexp ℓ < 2 ^ (ℓ / q) := hL₀ ℓ hℓ
  have hdiv_le : ((ℓ / q : ℕ) : ℝ) ≤ c * (ℓ : ℝ) := by
    have hmul_nat : (ℓ / q) * q ≤ ℓ := Nat.div_mul_le_self ℓ q
    have hmul_real : ((ℓ / q : ℕ) : ℝ) * (q : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hmul_nat
    have h1 : ((ℓ / q : ℕ) : ℝ) * 1 ≤ ((ℓ / q : ℕ) : ℝ) * (c * (q : ℝ)) :=
      mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)
    have h2 : ((ℓ / q : ℕ) : ℝ) * (c * (q : ℝ)) ≤ c * (ℓ : ℝ) := by
      have : ((ℓ / q : ℕ) : ℝ) * (c * (q : ℝ)) = c * (((ℓ / q : ℕ) : ℝ) * (q : ℝ)) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hmul_real (le_of_lt hc)
    linarith
  have hrpow : ((2 ^ (ℓ / q) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (c * (ℓ : ℝ)) := by
    have h1 : (2 : ℝ) ^ (((ℓ / q : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (c * (ℓ : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hdiv_le
    simpa only [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat] using h1
  exact lt_of_lt_of_le (Nat.cast_lt.mpr hlt_nat) hrpow

/-- Hierarchy Step 1: `AsymptoticRhoFloor kMin` implies `AsymptoticExpECDLP kMin`. -/
theorem asymptoticRhoFloor_implies_asymptoticExpECDLP (kMin : ℕ → ℕ)
    (h : AsymptoticRhoFloor kMin) : AsymptoticExpECDLP kMin :=
  asymptoticRhoFloor_implies_exp kMin h

/-- Hierarchy Step 2: `AsymptoticExpECDLP kMin` implies `AsymptoticSubexpECDLP kMin sqrtSubexp`. -/
theorem asymptoticExpECDLP_implies_sqrtSubexpECDLP (kMin : ℕ → ℕ)
    (hExp : AsymptoticExpECDLP kMin) : AsymptoticSubexpECDLP kMin sqrtSubexp := by
  obtain ⟨c, hc, L₁, hL₁⟩ := hExp
  obtain ⟨L₂, hL₂⟩ := sqrtSubexp_lt_any_exp c hc
  refine ⟨max L₁ L₂, fun ℓ hℓ C hC => ?_⟩
  have h1 : ((sqrtSubexp ℓ : ℕ) : ℝ) < (2 : ℝ) ^ (c * (ℓ : ℝ)) :=
    hL₂ ℓ (le_trans (le_max_right L₁ L₂) hℓ)
  have h2 : (2 : ℝ) ^ (c * (ℓ : ℝ)) ≤ (C.size : ℝ) :=
    hL₁ ℓ (le_trans (le_max_left L₁ L₂) hℓ) C hC
  exact le_of_lt (Nat.cast_lt.mp (lt_of_lt_of_le h1 h2))

/-- Hierarchy Step 3: For ANY superpolynomial growth function `f`, `AsymptoticSubexpECDLP kMin f`
implies `AsymptoticSuperpolyECDLP kMin`. -/
theorem asymptoticSubexpECDLP_implies_asymptoticSuperpolyECDLP (kMin : ℕ → ℕ) (f : ℕ → ℕ)
    (hf : IsSuperpoly f) (hSub : AsymptoticSubexpECDLP kMin f) :
    AsymptoticSuperpolyECDLP kMin := by
  obtain ⟨L₁, hL₁⟩ := hSub
  intro d
  obtain ⟨L₂, hL₂⟩ := hf d
  refine ⟨max L₁ L₂, fun ℓ hℓ C hC => ?_⟩
  exact lt_of_lt_of_le (hL₂ ℓ (le_trans (le_max_right L₁ L₂) hℓ))
    (hL₁ ℓ (le_trans (le_max_left L₁ L₂) hℓ) C hC)

/-- Direct corollary: `AsymptoticExpECDLP kMin` implies `AsymptoticSuperpolyECDLP kMin`. -/
theorem asymptoticExpECDLP_implies_asymptoticSuperpolyECDLP (kMin : ℕ → ℕ)
    (hExp : AsymptoticExpECDLP kMin) : AsymptoticSuperpolyECDLP kMin :=
  asymptoticSubexpECDLP_implies_asymptoticSuperpolyECDLP kMin sqrtSubexp
    sqrtSubexp_isSuperpoly (asymptoticExpECDLP_implies_sqrtSubexpECDLP kMin hExp)

/-- **Post-ETH Complexity Bridge (`asymptoticSuperpolyECDLP_implies_ECDLPBit_not_Ppoly`):**
Even if `AsymptoticRhoFloor` (`2^{ℓ/2}`) and `AsymptoticExpECDLP` (`2^{c·ℓ}`) were both refuted by
a subexponential `2^{o(ℓ)}` algorithm (such as a `2^{O(ℓ / √(log log ℓ))}` attack),
`AsymptoticSuperpolyECDLP kMin` STILL rigorously implies `ECDLPBitFunc kMin ∉ P/poly`. -/
theorem asymptoticSuperpolyECDLP_implies_ECDLPBit_not_Ppoly (kMin : ℕ → ℕ)
    (hSuper : AsymptoticSuperpolyECDLP kMin) :
    ¬ HasPolySizeCircuits ecdlpBitInputBits (ECDLPBitFunc kMin) := by
  intro hPoly
  obtain ⟨c, d, hPolyC⟩ := hPoly
  obtain ⟨L₀, hL₀⟩ := hSuper (d + 2)
  let ℓ : ℕ := max L₀ (max 1 (2 + 2 * c))
  have hℓ_L₀ : L₀ ≤ ℓ := le_max_left _ _
  have hℓ_1 : 1 ≤ ℓ := le_trans (le_max_left 1 _) (le_max_right L₀ _)
  have hℓ_K : 2 + 2 * c ≤ ℓ := le_trans (le_max_right 1 _) (le_max_right L₀ _)
  obtain ⟨D, hD_size, hD_eval⟩ := hPolyC ℓ
  let C : BoolCircuit (curveInputBits ℓ) ℓ := ecdlpSolverOfBitDecider ℓ D
  have hSolves : SolvesAllGoodCurves (kMin := kMin) C 1 2 :=
    solvesAllGoodCurves_of_bitDecider D hD_eval
  have hLower : ℓ ^ (d + 2) < C.size := hL₀ ℓ hℓ_L₀ C hSolves
  have hpow_ge1 : 1 ≤ ℓ ^ d := Nat.pow_pos (by omega : 0 < ℓ)
  have hinner : 2 + D.size ≤ (2 + 2 * c) * ℓ ^ d := by
    have h1 : 2 + D.size ≤ 2 + (c * ℓ ^ d + c) := by omega
    have h2 : 2 + c ≤ (2 + c) * ℓ ^ d := by
      calc 2 + c = (2 + c) * 1 := (mul_one _).symm
        _ ≤ (2 + c) * ℓ ^ d := Nat.mul_le_mul_left (2 + c) hpow_ge1
    have hdist : (2 + 2 * c) * ℓ ^ d = (2 + c) * ℓ ^ d + c * ℓ ^ d := by ring
    omega
  have hUpper : C.size ≤ ℓ ^ (d + 2) := by
    calc C.size = ℓ * (2 + D.size) := size_ecdlpSolverOfBitDecider ℓ D
      _ ≤ ℓ * ((2 + 2 * c) * ℓ ^ d) := Nat.mul_le_mul_left ℓ hinner
      _ ≤ ℓ * (ℓ * ℓ ^ d) :=
          Nat.mul_le_mul_left ℓ (Nat.mul_le_mul_right (ℓ ^ d) hℓ_K)
      _ = ℓ ^ (d + 2) := by rw [pow_succ', pow_succ']
  omega

/-- Corollary: ANY superpolynomial subexponential floor (`AsymptoticSubexpECDLP kMin f` with
`IsSuperpoly f`) still implies `ECDLPBitFunc kMin ∉ P/poly`. -/
theorem asymptoticSubexpECDLP_implies_ECDLPBit_not_Ppoly (kMin : ℕ → ℕ) (f : ℕ → ℕ)
    (hf : IsSuperpoly f) (hSub : AsymptoticSubexpECDLP kMin f) :
    ¬ HasPolySizeCircuits ecdlpBitInputBits (ECDLPBitFunc kMin) :=
  asymptoticSuperpolyECDLP_implies_ECDLPBit_not_Ppoly kMin
    (asymptoticSubexpECDLP_implies_asymptoticSuperpolyECDLP kMin f hf hSub)

/-- Sanity check: `AsymptoticSuperpolyECDLP kMin` automatically forces `GoodCurve kMin ℓ` to be
nonempty for all sufficiently large `ℓ` (since otherwise a 0-gate wiring circuit vacuously solves
all good curves, contradicting `ℓ ^ 0 = 1 < 0`). -/
theorem asymptoticSuperpolyECDLP_implies_goodCurves_eventually_nonempty (kMin : ℕ → ℕ)
    (hSuper : AsymptoticSuperpolyECDLP kMin) :
    ∃ L₀ : ℕ, ∀ ℓ ≥ L₀, Nonempty (GoodCurve kMin ℓ) := by
  obtain ⟨L₀, hL₀⟩ := hSuper 0
  refine ⟨L₀, fun ℓ hℓ => ?_⟩
  by_contra hEmpty
  have hno : ∀ E : GoodCurve kMin ℓ, False := fun E => hEmpty ⟨E⟩
  let C : BoolCircuit (curveInputBits ℓ) ℓ :=
    Circuit.wiring Boolean.signature (fun _ => ⟨0, by unfold curveInputBits; omega⟩)
  have hSolves : SolvesAllGoodCurves (kMin := kMin) C 1 2 := fun E => False.elim (hno E)
  have hBound : ℓ ^ 0 < C.size := hL₀ ℓ hℓ C hSolves
  simp [C] at hBound

/-- **Strict Relaxation Witness:** Any subexponential ECDLP algorithm achieving circuit size
`≤ sqrtSubexp ℓ = 2 ^ Nat.sqrt ℓ` for all sufficiently large `ℓ` refutes `AsymptoticExpECDLP kMin`
(and hence `AsymptoticRhoFloor kMin`), whereas `sqrtSubexp` is STILL strictly superpolynomial so
`AsymptoticSubexpECDLP kMin sqrtSubexp` still implies `ECDLPBitFunc kMin ∉ P/poly`. -/
theorem subexp_algorithm_refutes_asymptoticExpECDLP (kMin : ℕ → ℕ)
    (hAlgo : ∃ L₁ : ℕ, ∀ ℓ ≥ L₁, ∃ C : BoolCircuit (curveInputBits ℓ) ℓ,
      SolvesAllGoodCurves (kMin := kMin) C 1 2 ∧ C.size ≤ sqrtSubexp ℓ) :
    ¬ AsymptoticExpECDLP kMin ∧ ¬ AsymptoticRhoFloor kMin := by
  have hNotExp : ¬ AsymptoticExpECDLP kMin := by
    intro hExp
    obtain ⟨c, hc, L₀, hL₀⟩ := hExp
    obtain ⟨L₁, hL₁⟩ := hAlgo
    obtain ⟨L₂, hL₂⟩ := sqrtSubexp_lt_any_exp c hc
    let ℓ : ℕ := max L₀ (max L₁ L₂)
    obtain ⟨C, hSolves, hSize⟩ := hL₁ ℓ (le_trans (le_max_left L₁ L₂) (le_max_right L₀ _))
    have hLow : (2 : ℝ) ^ (c * (ℓ : ℝ)) ≤ (C.size : ℝ) :=
      hL₀ ℓ (le_max_left _ _) C hSolves
    have hUp : (C.size : ℝ) ≤ ((sqrtSubexp ℓ : ℕ) : ℝ) := Nat.cast_le.mpr hSize
    have hSep : ((sqrtSubexp ℓ : ℕ) : ℝ) < (2 : ℝ) ^ (c * (ℓ : ℝ)) :=
      hL₂ ℓ (le_trans (le_max_right L₁ L₂) (le_max_right L₀ _))
    exact not_lt_of_ge (le_trans hLow hUp) hSep
  exact ⟨hNotExp, fun hRho => hNotExp (asymptoticRhoFloor_implies_asymptoticExpECDLP kMin hRho)⟩

/-! ## Part 2. `#SAT` Count & Constructive Prefix-Matching Circuits on `Cslib` `BoolCircuit` -/

/-- Exact `#SAT` count of a single-output `Cslib` Boolean circuit `C : BoolCircuit n 1`:
the number of input assignments `x : Fin n → Bool` on which `evalBool C x 0 = true`. -/
def satCount {n : ℕ} (C : BoolCircuit n 1) : ℕ :=
  (Finset.univ.filter fun x : Fin n → Bool => evalBool C x 0 = true).card

theorem satCount_le_two_pow {n : ℕ} (C : BoolCircuit n 1) :
    satCount C ≤ 2 ^ n := by
  unfold satCount
  calc (Finset.univ.filter fun x : Fin n → Bool => evalBool C x 0 = true).card
      ≤ (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_filter_le _ _
    _ = 2 ^ n := by simp [Finset.card_univ]

theorem satCount_eq_zero_iff {n : ℕ} (C : BoolCircuit n 1) :
    satCount C = 0 ↔ ∀ x : Fin n → Bool, evalBool C x 0 = false := by
  unfold satCount
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h x
    have hx := h x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact Bool.eq_false_iff.mpr hx
  · intro h x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [h x] at hx
    exact Bool.noConfusion hx

/-- Append one bit `b` to the end of a `t`-bit prefix `p : Fin t → Bool`. -/
def snocBit {t : ℕ} (p : Fin t → Bool) (b : Bool) : Fin (t + 1) → Bool :=
  fun i => if h : i.val < t then p ⟨i.val, h⟩ else b

@[simp] theorem snocBit_castSucc {t : ℕ} (p : Fin t → Bool) (b : Bool) (i : Fin t) :
    snocBit p b i.castSucc = p i := by
  simp [snocBit, i.isLt]

@[simp] theorem snocBit_last {t : ℕ} (p : Fin t → Bool) (b : Bool) :
    snocBit p b (Fin.last t) = b := by
  simp [snocBit]

/-- Pad a `t`-bit prefix `p : Fin t → Bool` (`t ≤ k`) with `false` bits to length `k`. -/
def padPrefix {t k : ℕ} (_ht : t ≤ k) (p : Fin t → Bool) : Fin k → Bool :=
  fun i => if h : i.val < t then p ⟨i.val, h⟩ else false

/-- Exact prefix-hit count for generator `G : BoolCircuit m k`: the number of seeds
`x : Fin m → Bool` whose output `evalBool G x` begins with prefix `p : Fin t → Bool`. -/
def prefixRangeCount {m k t : ℕ} (ht : t ≤ k) (G : BoolCircuit m k) (p : Fin t → Bool) : ℕ :=
  (Finset.univ.filter fun x : Fin m → Bool =>
    ∀ i : Fin t, evalBool G x ⟨i.val, lt_of_lt_of_le i.isLt ht⟩ = p i).card

theorem prefixRangeCount_zero {m k : ℕ} (G : BoolCircuit m k) (p : Fin 0 → Bool) :
    prefixRangeCount (Nat.zero_le k) G p = 2 ^ m := by
  unfold prefixRangeCount
  have hfilt :
      (Finset.univ.filter fun x : Fin m → Bool =>
        ∀ i : Fin 0, evalBool G x ⟨i.val, lt_of_lt_of_le i.isLt (Nat.zero_le k)⟩ = p i) =
      Finset.univ :=
    Finset.filter_true_of_mem fun _ _ i => Fin.elim0 i
  rw [hfilt, Finset.card_univ]
  simp

/-- Exact binary branching partition: splitting a `t`-bit prefix `p` on bit `t` (`false` vs `true`)
partitions the matching seed set disjointly. -/
theorem prefixRangeCount_split {m k t : ℕ} (ht : t + 1 ≤ k) (G : BoolCircuit m k)
    (p : Fin t → Bool) :
    prefixRangeCount ht G (snocBit p false) + prefixRangeCount ht G (snocBit p true) =
      prefixRangeCount (Nat.le_of_succ_le ht) G p := by
  unfold prefixRangeCount
  set S0 : Finset (Fin m → Bool) :=
    Finset.univ.filter fun x =>
      ∀ i : Fin (t + 1), evalBool G x ⟨i.val, lt_of_lt_of_le i.isLt ht⟩ = snocBit p false i
  set S1 : Finset (Fin m → Bool) :=
    Finset.univ.filter fun x =>
      ∀ i : Fin (t + 1), evalBool G x ⟨i.val, lt_of_lt_of_le i.isLt ht⟩ = snocBit p true i
  set S : Finset (Fin m → Bool) :=
    Finset.univ.filter fun x =>
      ∀ i : Fin t, evalBool G x ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le ht)⟩ = p i
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hx0 hx1
    have h0 := hx0 (Fin.last t)
    have h1 := hx1 (Fin.last t)
    simp only [Fin.val_last, snocBit_last] at h0 h1
    rw [h0] at h1
    exact Bool.noConfusion h1
  have hunion : S0 ∪ S1 = S := by
    ext x
    simp only [S0, S1, S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h0 | h1) i
      · simpa only [Fin.val_castSucc, snocBit_castSucc] using h0 i.castSucc
      · simpa only [Fin.val_castSucc, snocBit_castSucc] using h1 i.castSucc
    · intro hp
      cases hb : evalBool G x ⟨t, ht⟩
      · left
        intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa only [Fin.val_last, snocBit_last] using hb
        · simpa only [Fin.val_castSucc, snocBit_castSucc] using hp j
      · right
        intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa only [Fin.val_last, snocBit_last] using hb
        · simpa only [Fin.val_castSucc, snocBit_castSucc] using hp j
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- Any prefix `p` with zero matching seeds extends via `padPrefix` to a string avoiding `range(G)`. -/
theorem avoidsRange_padPrefix_of_count_zero {m k t : ℕ} (ht : t ≤ k) (G : BoolCircuit m k)
    (p : Fin t → Bool) (hzero : prefixRangeCount ht G p = 0) :
    AvoidsRange G (padPrefix ht p) := by
  intro x hx
  unfold prefixRangeCount at hzero
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hzero
  apply hzero x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  intro i
  have hi := congrFun hx ⟨i.val, lt_of_lt_of_le i.isLt ht⟩
  simpa [padPrefix, i.isLt] using hi

/-! ### Constructive `Cslib` Prefix-Matching Circuit (`prefixMatchCircuit`) -/

/-- Binary gate argument pairing helper: `0 ↦ a`, `1 ↦ b`. -/
def pairArgs {α : Type*} (a b : α) : Fin 2 → α :=
  fun i => if i.val = 0 then a else b

/-- 1-gate constant-`true` `BoolCircuit k 1`. -/
def constTrueCircuit (k : ℕ) : BoolCircuit k 1 where
  size := 1
  program := (Program.empty : Program Boolean.signature k 0).gate ⟨Boolean.Op.const true, Fin.elim0⟩
  outputs := fun _ => Wire.gate (Fin.last 0)

@[simp] theorem size_constTrueCircuit (k : ℕ) : (constTrueCircuit k).size = 1 := rfl

theorem eval_constTrueCircuit (k : ℕ) (y : Fin k → Bool) :
    evalBool (constTrueCircuit k) y 0 = true := by
  simp only [evalBool, Circuit.eval, constTrueCircuit, Function.comp_apply,
    Program.trace, Wire.elim_gate, Program.eval_gate_last, Line.eval, Boolean.interpretation]

/-- Conjoin output `0` of `C : BoolCircuit k 1` with input bit `y j` using `1` `.and` gate. -/
def andInputGate {k : ℕ} (C : BoolCircuit k 1) (j : Fin k) : BoolCircuit k 1 where
  size := C.size + 1
  program := C.program.gate ⟨Boolean.Op.and, pairArgs (C.outputs 0) (Wire.input j)⟩
  outputs := fun _ => Wire.gate (Fin.last C.size)

@[simp] theorem size_andInputGate {k : ℕ} (C : BoolCircuit k 1) (j : Fin k) :
    (andInputGate C j).size = C.size + 1 := rfl

theorem eval_andInputGate {k : ℕ} (C : BoolCircuit k 1) (j : Fin k) (y : Fin k → Bool) :
    evalBool (andInputGate C j) y 0 = (evalBool C y 0 && y j) := by
  simp only [evalBool, Circuit.eval, andInputGate, Function.comp_apply,
    Program.trace, Wire.elim_gate, Program.eval_gate_last, Line.eval, Boolean.interpretation,
    pairArgs]
  rfl

/-- Conjoin output `0` of `C : BoolCircuit k 1` with `!(y j)` using `2` gates (`.not` then `.and`). -/
def andNotInputGate {k : ℕ} (C : BoolCircuit k 1) (j : Fin k) : BoolCircuit k 1 where
  size := C.size + 2
  program :=
    let p1 := C.program.gate ⟨Boolean.Op.not, fun _ => Wire.input j⟩
    p1.gate ⟨Boolean.Op.and, pairArgs (C.outputs 0).castSucc (Wire.gate (Fin.last C.size))⟩
  outputs := fun _ => Wire.gate (Fin.last (C.size + 1))

@[simp] theorem size_andNotInputGate {k : ℕ} (C : BoolCircuit k 1) (j : Fin k) :
    (andNotInputGate C j).size = C.size + 2 := rfl

theorem eval_andNotInputGate {k : ℕ} (C : BoolCircuit k 1) (j : Fin k) (y : Fin k → Bool) :
    evalBool (andNotInputGate C j) y 0 = (evalBool C y 0 && !(y j)) := by
  simp only [evalBool, Circuit.eval, andNotInputGate, Function.comp_apply,
    Program.trace, Wire.elim_gate, Program.eval_gate_last, Line.eval, Boolean.interpretation,
    pairArgs]
  have h0 :
      (C.program.gate ⟨Boolean.Op.not, fun _ => Wire.input j⟩).trace Boolean.interpretation y
        (C.outputs 0).castSucc = C.program.trace Boolean.interpretation y (C.outputs 0) :=
    Program.trace_gate_castSucc C.program _ Boolean.interpretation y (C.outputs 0)
  have h1 :
      (C.program.gate ⟨Boolean.Op.not, fun _ => Wire.input j⟩).trace Boolean.interpretation y
        (Wire.gate (Fin.last C.size)) = !(y j) := by
    change (C.program.gate ⟨Boolean.Op.not, fun _ => Wire.input j⟩).eval Boolean.interpretation y
      (Fin.last C.size) = !(y j)
    rw [Program.eval_gate_last]
    rfl
  change
    ((C.program.gate ⟨Boolean.Op.not, fun _ => Wire.input j⟩).trace Boolean.interpretation y
        (C.outputs 0).castSucc &&
      (C.program.gate ⟨Boolean.Op.not, fun _ => Wire.input j⟩).trace Boolean.interpretation y
        (Wire.gate (Fin.last C.size))) =
    (C.program.trace Boolean.interpretation y (C.outputs 0) && !(y j))
  rw [h0, h1]

/-- Constructive `Cslib` `BoolCircuit k 1` testing whether the first `t` bits of `y : Fin k → Bool`
match `p : Fin t → Bool`, using at most `2 * t + 1` gates. -/
def prefixTester {k : ℕ} : ∀ {t : ℕ}, t ≤ k → (Fin t → Bool) → BoolCircuit k 1
  | 0, _, _ => constTrueCircuit k
  | t + 1, ht, p =>
      let prev := prefixTester (Nat.le_of_succ_le ht) (fun i => p i.castSucc)
      if p (Fin.last t) then
        andInputGate prev ⟨t, ht⟩
      else
        andNotInputGate prev ⟨t, ht⟩

theorem size_prefixTester_le {k : ℕ} :
    ∀ {t : ℕ} (ht : t ≤ k) (p : Fin t → Bool), (prefixTester ht p).size ≤ 2 * t + 1
  | 0, _, _ => by simp [prefixTester]
  | t + 1, ht, p => by
      have ih := size_prefixTester_le (Nat.le_of_succ_le ht) (fun i => p i.castSucc)
      unfold prefixTester
      split_ifs <;> simp only [size_andInputGate, size_andNotInputGate] <;> omega

theorem eval_prefixTester {k : ℕ} :
    ∀ {t : ℕ} (ht : t ≤ k) (p : Fin t → Bool) (y : Fin k → Bool),
      evalBool (prefixTester ht p) y 0 =
        decide (∀ i : Fin t, y ⟨i.val, lt_of_lt_of_le i.isLt ht⟩ = p i)
  | 0, _, _, y => by
      simp [prefixTester, eval_constTrueCircuit]
  | t + 1, ht, p, y => by
      have ih := eval_prefixTester (Nat.le_of_succ_le ht) (fun i => p i.castSucc) y
      unfold prefixTester
      have hlast :
          (evalBool (prefixTester (Nat.le_of_succ_le ht) (fun i => p i.castSucc)) y 0 &&
            decide (y ⟨t, ht⟩ = p (Fin.last t))) =
          decide (∀ i : Fin (t + 1), y ⟨i.val, lt_of_lt_of_le i.isLt ht⟩ = p i) := by
        rw [ih]
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨hprev, htip⟩ i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simpa only [Fin.val_last] using htip
          · simpa only [Fin.val_castSucc] using hprev j
        · intro hall
          exact ⟨fun j => by simpa only [Fin.val_castSucc] using hall j.castSucc,
            by simpa only [Fin.val_last] using hall (Fin.last t)⟩
      cases hp : p (Fin.last t)
      · simp only [Bool.false_eq_true, ↓reduceIte, eval_andNotInputGate]
        rw [← hlast, hp]
        cases y ⟨t, ht⟩ <;> simp
      · simp only [↓reduceIte, eval_andInputGate]
        rw [← hlast, hp]
        cases y ⟨t, ht⟩ <;> simp

/-- **Constructive Prefix-Matching Circuit (`prefixMatchCircuit`):**
Composes `G : BoolCircuit m k` with `prefixTester ht p`, yielding a single-output `Cslib`
`BoolCircuit m 1` of size `≤ G.size + 2 * t + 1` whose exact `#SAT` count equals
`prefixRangeCount ht G p`. -/
def prefixMatchCircuit {m k t : ℕ} (ht : t ≤ k) (G : BoolCircuit m k) (p : Fin t → Bool) :
    BoolCircuit m 1 :=
  (prefixTester ht p).comp G

theorem size_prefixMatchCircuit_le {m k t : ℕ} (ht : t ≤ k) (G : BoolCircuit m k)
    (p : Fin t → Bool) :
    (prefixMatchCircuit ht G p).size ≤ G.size + 2 * t + 1 := by
  simp only [prefixMatchCircuit, Circuit.size_comp]
  have h := size_prefixTester_le ht p
  omega

theorem eval_prefixMatchCircuit {m k t : ℕ} (ht : t ≤ k) (G : BoolCircuit m k)
    (p : Fin t → Bool) (x : Fin m → Bool) :
    evalBool (prefixMatchCircuit ht G p) x 0 =
      decide (∀ i : Fin t, evalBool G x ⟨i.val, lt_of_lt_of_le i.isLt ht⟩ = p i) := by
  simp only [prefixMatchCircuit, evalBool, Circuit.eval_comp]
  exact eval_prefixTester ht p (evalBool G x)

theorem satCount_prefixMatchCircuit {m k t : ℕ} (ht : t ≤ k) (G : BoolCircuit m k)
    (p : Fin t → Bool) :
    satCount (prefixMatchCircuit ht G p) = prefixRangeCount ht G p := by
  unfold satCount prefixRangeCount
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, eval_prefixMatchCircuit,
    decide_eq_true_eq]

/-! ## Part 3. Theorem A — Exact `#SAT`-Driven `Avoid` Solver (`avoid_of_prefix_counting`) -/

/-- Greedy exact `#SAT`-driven prefix selector tracking `(prefix, currentCount)` and issuing
exactly **1 `#SAT` query per bit** (using `count(p ++ [true]) = count(p) - count(p ++ [false])`). -/
def avoidPrefixExact {m k : ℕ} (O : BoolCircuit m 1 → ℕ) (G : BoolCircuit m k) :
    ∀ (t : ℕ), t ≤ k → (Fin t → Bool) × ℕ
  | 0, _ => (Fin.elim0, 2 ^ m)
  | t + 1, ht =>
      let prev := avoidPrefixExact O G t (Nat.le_of_succ_le ht)
      let a := O (prefixMatchCircuit ht G (snocBit prev.1 false))
      if 2 * a ≤ prev.2 then
        (snocBit prev.1 false, a)
      else
        (snocBit prev.1 true, prev.2 - a)

/-- The exact list of single-output `Cslib` circuits queried by `avoidPrefixExact O G t ht`. -/
def avoidQueriesExact {m k : ℕ} (O : BoolCircuit m 1 → ℕ) (G : BoolCircuit m k) :
    ∀ (t : ℕ), t ≤ k → List (BoolCircuit m 1)
  | 0, _ => []
  | t + 1, ht =>
      let prev := avoidPrefixExact O G t (Nat.le_of_succ_le ht)
      prefixMatchCircuit ht G (snocBit prev.1 false) ::
        avoidQueriesExact O G t (Nat.le_of_succ_le ht)

theorem length_avoidQueriesExact {m k : ℕ} (O : BoolCircuit m 1 → ℕ) (G : BoolCircuit m k) :
    ∀ (t : ℕ) (ht : t ≤ k), (avoidQueriesExact O G t ht).length = t
  | 0, _ => rfl
  | t + 1, ht => by
      simp [avoidQueriesExact, length_avoidQueriesExact O G t (Nat.le_of_succ_le ht)]

theorem size_mem_avoidQueriesExact {m k : ℕ} (O : BoolCircuit m 1 → ℕ) (G : BoolCircuit m k) :
    ∀ (t : ℕ) (ht : t ≤ k) (C : BoolCircuit m 1),
      C ∈ avoidQueriesExact O G t ht → C.size ≤ G.size + 2 * t + 1
  | 0, _, _, hC => by simp [avoidQueriesExact] at hC
  | t + 1, ht, C, hC => by
      simp only [avoidQueriesExact, List.mem_cons] at hC
      rcases hC with rfl | htail
      · exact size_prefixMatchCircuit_le ht G _
      · have h := size_mem_avoidQueriesExact O G t (Nat.le_of_succ_le ht) C htail
        omega

/-- Core halving invariant of `avoidPrefixExact`: after `t` exact `#SAT` queries, the tracked count
equals `prefixRangeCount` and satisfies **`2 ^ t * prefixRangeCount ≤ 2 ^ m`**. -/
theorem avoidPrefixExact_spec {m k : ℕ} (O : BoolCircuit m 1 → ℕ) (G : BoolCircuit m k) :
    ∀ (t : ℕ) (ht : t ≤ k),
      (∀ C : BoolCircuit m 1, C.size ≤ G.size + 2 * t + 1 → O C = satCount C) →
      (avoidPrefixExact O G t ht).2 = prefixRangeCount ht G (avoidPrefixExact O G t ht).1 ∧
      2 ^ t * prefixRangeCount ht G (avoidPrefixExact O G t ht).1 ≤ 2 ^ m
  | 0, ht, _ => by
      simp only [avoidPrefixExact, pow_zero, one_mul]
      have h0 : prefixRangeCount ht G Fin.elim0 = 2 ^ m := prefixRangeCount_zero G Fin.elim0
      exact ⟨h0.symm, le_of_eq h0⟩
  | t + 1, ht, hO => by
      have ih := avoidPrefixExact_spec O G t (Nat.le_of_succ_le ht)
        (fun C hC => hO C (by omega))
      set prev := avoidPrefixExact O G t (Nat.le_of_succ_le ht)
      set C0 := prefixMatchCircuit ht G (snocBit prev.1 false)
      have hC0_size : C0.size ≤ G.size + 2 * (t + 1) + 1 :=
        size_prefixMatchCircuit_le ht G (snocBit prev.1 false)
      have hOa : O C0 = prefixRangeCount ht G (snocBit prev.1 false) := by
        rw [hO C0 hC0_size, satCount_prefixMatchCircuit]
      have hsplit :
          prefixRangeCount ht G (snocBit prev.1 false) +
            prefixRangeCount ht G (snocBit prev.1 true) = prev.2 := by
        rw [ih.1]
        exact prefixRangeCount_split ht G prev.1
      change
        (if 2 * O C0 ≤ prev.2 then (snocBit prev.1 false, O C0)
         else (snocBit prev.1 true, prev.2 - O C0)).2 =
          prefixRangeCount ht G
            (if 2 * O C0 ≤ prev.2 then (snocBit prev.1 false, O C0)
             else (snocBit prev.1 true, prev.2 - O C0)).1 ∧
        2 ^ (t + 1) * prefixRangeCount ht G
            (if 2 * O C0 ≤ prev.2 then (snocBit prev.1 false, O C0)
             else (snocBit prev.1 true, prev.2 - O C0)).1 ≤ 2 ^ m
      split_ifs with hle
      · refine ⟨hOa, ?_⟩
        dsimp only
        rw [pow_succ, mul_assoc, ← hOa]
        calc 2 ^ t * (2 * O C0)
            ≤ 2 ^ t * prev.2 := Nat.mul_le_mul_left (2 ^ t) hle
          _ = 2 ^ t * prefixRangeCount (Nat.le_of_succ_le ht) G prev.1 := by rw [ih.1]
          _ ≤ 2 ^ m := ih.2
      · have htrue : prev.2 - O C0 = prefixRangeCount ht G (snocBit prev.1 true) := by omega
        have h2true : 2 * prefixRangeCount ht G (snocBit prev.1 true) ≤ prev.2 := by omega
        refine ⟨htrue, ?_⟩
        dsimp only
        rw [pow_succ, mul_assoc]
        calc 2 ^ t * (2 * prefixRangeCount ht G (snocBit prev.1 true))
            ≤ 2 ^ t * prev.2 := Nat.mul_le_mul_left (2 ^ t) h2true
          _ = 2 ^ t * prefixRangeCount (Nat.le_of_succ_le ht) G prev.1 := by rw [ih.1]
          _ ≤ 2 ^ m := ih.2

/-- **Deterministic Exact `#SAT`-Driven Range Avoidance Solver (`avoidBitByBitExact`):**
Runs `m + 1` steps of `avoidPrefixExact` and pads the remaining `k - (m + 1)` bits with `false`. -/
def avoidBitByBitExact {m k : ℕ} (O : BoolCircuit m 1 → ℕ) (G : BoolCircuit m k)
    (hmk : m < k) : Fin k → Bool :=
  padPrefix hmk (avoidPrefixExact O G (m + 1) hmk).1

/-- **Theorem A — Exact `#SAT`-Driven `Avoid` Solver (`avoid_of_prefix_counting`):**
For every stretching `Cslib` generator `G : BoolCircuit m k` (`m < k`) and every exact `#SAT`
oracle `O` on `m`-input circuits of size `≤ G.size + 2 * (m + 1) + 1`, the deterministic solver
`avoidBitByBitExact O G hmk`:
1. Drives `prefixRangeCount` to `0` after `m + 1` bits;
2. Outputs an explicit witness `y : Fin k → Bool` strictly avoiding `range(G)` (`AvoidsRange G y`);
3. Issues **exact `m + 1` `#SAT` queries**, every one of size `≤ G.size + 2 * (m + 1) + 1`. -/
theorem avoid_of_prefix_counting {m k : ℕ} (hmk : m < k) (G : BoolCircuit m k)
    (O : BoolCircuit m 1 → ℕ)
    (hO : ∀ C : BoolCircuit m 1, C.size ≤ G.size + 2 * (m + 1) + 1 → O C = satCount C) :
    prefixRangeCount hmk G (avoidPrefixExact O G (m + 1) hmk).1 = 0 ∧
    AvoidsRange G (avoidBitByBitExact O G hmk) ∧
    (avoidQueriesExact O G (m + 1) hmk).length = m + 1 ∧
    ∀ C ∈ avoidQueriesExact O G (m + 1) hmk, C.size ≤ G.size + 2 * (m + 1) + 1 := by
  have hspec := avoidPrefixExact_spec O G (m + 1) hmk hO
  have hzero : prefixRangeCount hmk G (avoidPrefixExact O G (m + 1) hmk).1 = 0 := by
    by_contra hne
    have hpos : 1 ≤ prefixRangeCount hmk G (avoidPrefixExact O G (m + 1) hmk).1 :=
      Nat.pos_of_ne_zero hne
    have hge : 2 ^ (m + 1) ≤ 2 ^ (m + 1) * prefixRangeCount hmk G (avoidPrefixExact O G (m + 1) hmk).1 :=
      Nat.le_mul_of_pos_right (2 ^ (m + 1)) hpos
    have hlt : 2 ^ m < 2 ^ (m + 1) := Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self m)
    omega
  exact ⟨hzero,
    avoidsRange_padPrefix_of_count_zero hmk G _ hzero,
    length_avoidQueriesExact O G (m + 1) hmk,
    size_mem_avoidQueriesExact O G (m + 1) hmk⟩

/-! ## Part 4. Theorem B — Approximate `#SAT` / `CAPP` Suffices (`avoid_of_approx_counting`) -/

/-- Greedy approximate `#SAT` / `CAPP` prefix selector: at each step `t`, queries both branch
extensions `p ++ [false]` and `p ++ [true]` and follows whichever estimate is smaller. -/
def avoidPrefixApprox {m k : ℕ} (O : BoolCircuit m 1 → ℕ) (G : BoolCircuit m k) :
    ∀ (t : ℕ), t ≤ k → (Fin t → Bool)
  | 0, _ => Fin.elim0
  | t + 1, ht =>
      let p := avoidPrefixApprox O G t (Nat.le_of_succ_le ht)
      let aHat := O (prefixMatchCircuit ht G (snocBit p false))
      let bHat := O (prefixMatchCircuit ht G (snocBit p true))
      if aHat ≤ bHat then snocBit p false else snocBit p true

/-- Pad `T` steps of `avoidPrefixApprox` to length `k`. -/
def avoidBitByBitApprox {m k : ℕ} (O : BoolCircuit m 1 → ℕ) (G : BoolCircuit m k)
    (T : ℕ) (hT : T ≤ k) : Fin k → Bool :=
  padPrefix hT (avoidPrefixApprox O G T hT)

/-- Pure-`ℕ` additive approximation predicate: `|O C - satCount C| ≤ e`. -/
def WithinAdditiveError {m : ℕ} (O : BoolCircuit m 1 → ℕ) (C : BoolCircuit m 1) (e : ℕ) : Prop :=
  satCount C ≤ O C + e ∧ O C ≤ satCount C + e

/-- One-step additive-error contraction: if both branch queries at step `t` are within additive
error `e`, then `2 * c_{t+1} ≤ c_t + 2 * e`. -/
theorem avoidPrefixApprox_step_additive {m k t : ℕ} (ht : t + 1 ≤ k)
    (O : BoolCircuit m 1 → ℕ) (G : BoolCircuit m k) (e : ℕ)
    (h0 : WithinAdditiveError O
      (prefixMatchCircuit ht G (snocBit (avoidPrefixApprox O G t (Nat.le_of_succ_le ht)) false)) e)
    (h1 : WithinAdditiveError O
      (prefixMatchCircuit ht G (snocBit (avoidPrefixApprox O G t (Nat.le_of_succ_le ht)) true)) e) :
    2 * prefixRangeCount ht G (avoidPrefixApprox O G (t + 1) ht) ≤
      prefixRangeCount (Nat.le_of_succ_le ht) G (avoidPrefixApprox O G t (Nat.le_of_succ_le ht)) +
        2 * e := by
  set p := avoidPrefixApprox O G t (Nat.le_of_succ_le ht)
  set C0 := prefixMatchCircuit ht G (snocBit p false)
  set C1 := prefixMatchCircuit ht G (snocBit p true)
  unfold WithinAdditiveError at h0 h1
  rw [satCount_prefixMatchCircuit] at h0 h1
  have hsplit := prefixRangeCount_split ht G p
  change 2 * prefixRangeCount ht G (if O C0 ≤ O C1 then snocBit p false else snocBit p true) ≤
    prefixRangeCount (Nat.le_of_succ_le ht) G p + 2 * e
  split_ifs with hle <;> omega

/-- **Master Additive-Schedule Invariant (`avoidPrefixApprox_additive_invariant`):**
If at every step `t < T` the two branch queries are estimated within additive error `e t`, then
`2 ^ T * prefixRangeCount hT G (avoidPrefixApprox O G T hT) ≤ 2 ^ m + ∑ t < T, 2 ^ (t + 1) * e t`. -/
theorem avoidPrefixApprox_additive_invariant {m k : ℕ}
    (O : BoolCircuit m 1 → ℕ) (G : BoolCircuit m k) (e : ℕ → ℕ) :
    ∀ (T : ℕ) (hT : T ≤ k),
      (∀ (t : ℕ), t + 1 ≤ T →
        ∀ C : BoolCircuit m 1, C.size ≤ G.size + 2 * (t + 1) + 1 →
          WithinAdditiveError O C (e t)) →
      2 ^ T * prefixRangeCount hT G (avoidPrefixApprox O G T hT) ≤
        2 ^ m + ∑ t ∈ Finset.range T, 2 ^ (t + 1) * e t
  | 0, hT, _ => by
      simp only [avoidPrefixApprox, pow_zero, one_mul, Finset.range_zero, Finset.sum_empty,
        add_zero]
      exact le_of_eq (prefixRangeCount_zero G Fin.elim0)
  | T + 1, hT, hErr => by
      have ih := avoidPrefixApprox_additive_invariant O G e T (Nat.le_of_succ_le hT)
        (fun t ht C hC => hErr t (Nat.le_succ_of_le ht) C hC)
      set p := avoidPrefixApprox O G T (Nat.le_of_succ_le hT)
      have h0 := hErr T (le_refl (T + 1)) (prefixMatchCircuit hT G (snocBit p false))
        (size_prefixMatchCircuit_le hT G (snocBit p false))
      have h1 := hErr T (le_refl (T + 1)) (prefixMatchCircuit hT G (snocBit p true))
        (size_prefixMatchCircuit_le hT G (snocBit p true))
      have hstep := avoidPrefixApprox_step_additive hT O G (e T) h0 h1
      rw [Finset.sum_range_succ, pow_succ, mul_assoc]
      calc 2 ^ T * (2 * prefixRangeCount hT G (avoidPrefixApprox O G (T + 1) hT))
          ≤ 2 ^ T * (prefixRangeCount (Nat.le_of_succ_le hT) G p + 2 * e T) :=
            Nat.mul_le_mul_left (2 ^ T) hstep
        _ = 2 ^ T * prefixRangeCount (Nat.le_of_succ_le hT) G p +
            2 ^ (T + 1) * e T := by rw [mul_add, pow_succ]; ring
        _ ≤ (2 ^ m + ∑ t ∈ Finset.range T, 2 ^ (t + 1) * e t) + 2 ^ (T + 1) * e T :=
            Nat.add_le_add_right ih _
        _ = 2 ^ m + ((∑ t ∈ Finset.range T, 2 ^ (t + 1) * e t) + 2 ^ (T + 1) * e T) := by ring

/-- **Theorem B1a — General Additive-Schedule `Avoid` (`avoid_of_additive_approx_schedule`):**
Whenever `2 ^ m + ∑ t < T, 2 ^ (t + 1) * e t < 2 ^ T`, greedy approximate `#SAT` selection drives
`prefixRangeCount` to `0` and produces an explicit `AvoidsRange G y`. -/
theorem avoid_of_additive_approx_schedule {m k T : ℕ} (hT : T ≤ k)
    (G : BoolCircuit m k) (O : BoolCircuit m 1 → ℕ) (e : ℕ → ℕ)
    (hErr : ∀ (t : ℕ), t + 1 ≤ T →
      ∀ C : BoolCircuit m 1, C.size ≤ G.size + 2 * (t + 1) + 1 →
        WithinAdditiveError O C (e t))
    (hBudget : 2 ^ m + ∑ t ∈ Finset.range T, 2 ^ (t + 1) * e t < 2 ^ T) :
    prefixRangeCount hT G (avoidPrefixApprox O G T hT) = 0 ∧
    AvoidsRange G (avoidBitByBitApprox O G T hT) := by
  have hinv := avoidPrefixApprox_additive_invariant O G e T hT hErr
  have hzero : prefixRangeCount hT G (avoidPrefixApprox O G T hT) = 0 := by
    by_contra hne
    have hpos : 1 ≤ prefixRangeCount hT G (avoidPrefixApprox O G T hT) := Nat.pos_of_ne_zero hne
    have hge : 2 ^ T ≤ 2 ^ T * prefixRangeCount hT G (avoidPrefixApprox O G T hT) :=
      Nat.le_mul_of_pos_right (2 ^ T) hpos
    omega
  exact ⟨hzero, avoidsRange_padPrefix_of_count_zero hT G _ hzero⟩

private theorem two_mul_add_three_lt_four_mul_two_pow : ∀ m : ℕ, 2 * m + 3 < 4 * 2 ^ m
  | 0 => by decide
  | m + 1 => by
      have ih := two_mul_add_three_lt_four_mul_two_pow m
      rw [pow_succ']
      omega

/-- **Theorem B1b — Approximate `#SAT` / `CAPP` with Decaying Additive Error
(`avoid_of_approx_counting`):**
If `2 * m + 2 ≤ k` and at each step `t < 2 * m + 2` the oracle estimates `#SAT` within additive
error `e t` satisfying **`2 ^ (t + 1) * e t ≤ 2 ^ m`** (the exact pure-`ℕ` form of
`e t ≤ 2 ^ (m - t - 1)`), then `avoidBitByBitApprox O G (2 * m + 2) hk` deterministically produces
an explicit string avoiding `range(G)`. -/
theorem avoid_of_approx_counting {m k : ℕ} (hk : 2 * m + 2 ≤ k)
    (G : BoolCircuit m k) (O : BoolCircuit m 1 → ℕ) (e : ℕ → ℕ)
    (hErr : ∀ (t : ℕ), t + 1 ≤ 2 * m + 2 →
      ∀ C : BoolCircuit m 1, C.size ≤ G.size + 2 * (t + 1) + 1 →
        WithinAdditiveError O C (e t))
    (hDecay : ∀ t < 2 * m + 2, 2 ^ (t + 1) * e t ≤ 2 ^ m) :
    prefixRangeCount hk G (avoidPrefixApprox O G (2 * m + 2) hk) = 0 ∧
    AvoidsRange G (avoidBitByBitApprox O G (2 * m + 2) hk) := by
  apply avoid_of_additive_approx_schedule hk G O e hErr
  have hsum : ∑ t ∈ Finset.range (2 * m + 2), 2 ^ (t + 1) * e t ≤ (2 * m + 2) * 2 ^ m := by
    calc ∑ t ∈ Finset.range (2 * m + 2), 2 ^ (t + 1) * e t
        ≤ ∑ _t ∈ Finset.range (2 * m + 2), 2 ^ m :=
          Finset.sum_le_sum fun t ht => hDecay t (Finset.mem_range.mp ht)
      _ = (2 * m + 2) * 2 ^ m := by simp
  have hlin : 2 * m + 3 < 4 * 2 ^ m := two_mul_add_three_lt_four_mul_two_pow m
  have hpow : 2 ^ (2 * m + 2) = (4 * 2 ^ m) * 2 ^ m := by
    calc 2 ^ (2 * m + 2) = 2 ^ 2 * 2 ^ (m + m) := by rw [← pow_add]; congr 1; omega
      _ = 4 * (2 ^ m * 2 ^ m) := by rw [pow_add]; norm_num
      _ = (4 * 2 ^ m) * 2 ^ m := by ring
  calc 2 ^ m + ∑ t ∈ Finset.range (2 * m + 2), 2 ^ (t + 1) * e t
      ≤ 2 ^ m + (2 * m + 2) * 2 ^ m := Nat.add_le_add_left hsum _
    _ = (2 * m + 3) * 2 ^ m := by ring
    _ < (4 * 2 ^ m) * 2 ^ m := Nat.mul_lt_mul_of_pos_right hlin (Nat.pow_pos (by decide : 0 < 2))
    _ = 2 ^ (2 * m + 2) := hpow.symm

/-- **Theorem B2 — Multiplicative / Relative `#SAT` Approximation (`avoid_of_mult_approx_counting`):**
If `O` approximates `satCount C` within ANY constant multiplicative band
`lo * satCount C ≤ d * O C ≤ hi * satCount C` (`0 < lo`), then `avoidPrefixApprox` contracts by
`hi / (lo + hi) < 1` at every bit, driving `prefixRangeCount` to `0` whenever
`hi ^ T * 2 ^ m < (lo + hi) ^ T`. -/
theorem avoidPrefixApprox_mult_invariant {m k lo d hi : ℕ}
    (O : BoolCircuit m 1 → ℕ) (G : BoolCircuit m k) :
    ∀ (T : ℕ) (hT : T ≤ k),
      (∀ C : BoolCircuit m 1, C.size ≤ G.size + 2 * T + 1 →
        lo * satCount C ≤ d * O C ∧ d * O C ≤ hi * satCount C) →
      (lo + hi) ^ T * prefixRangeCount hT G (avoidPrefixApprox O G T hT) ≤ hi ^ T * 2 ^ m
  | 0, hT, _ => by
      simp only [avoidPrefixApprox, pow_zero, one_mul]
      exact le_of_eq (prefixRangeCount_zero G Fin.elim0)
  | T + 1, hT, hMult => by
      have ih := avoidPrefixApprox_mult_invariant (lo := lo) (d := d) (hi := hi) O G T
        (Nat.le_of_succ_le hT) (fun C hC => hMult C (by omega))
      set p := avoidPrefixApprox O G T (Nat.le_of_succ_le hT)
      set C0 := prefixMatchCircuit hT G (snocBit p false)
      set C1 := prefixMatchCircuit hT G (snocBit p true)
      have h0 := hMult C0 (size_prefixMatchCircuit_le hT G _)
      have h1 := hMult C1 (size_prefixMatchCircuit_le hT G _)
      rw [satCount_prefixMatchCircuit] at h0 h1
      have hsplit := prefixRangeCount_split hT G p
      have hstep :
          (lo + hi) * prefixRangeCount hT G (avoidPrefixApprox O G (T + 1) hT) ≤
            hi * prefixRangeCount (Nat.le_of_succ_le hT) G p := by
        change (lo + hi) * prefixRangeCount hT G (if O C0 ≤ O C1 then snocBit p false else snocBit p true) ≤
          hi * prefixRangeCount (Nat.le_of_succ_le hT) G p
        split_ifs with hle
        · have hcross : lo * prefixRangeCount hT G (snocBit p false) ≤
              hi * prefixRangeCount hT G (snocBit p true) :=
            le_trans h0.1 (le_trans (Nat.mul_le_mul_left d hle) h1.2)
          rw [add_mul, ← hsplit, mul_add]
          linarith
        · have hlt : O C1 ≤ O C0 := by omega
          have hcross : lo * prefixRangeCount hT G (snocBit p true) ≤
              hi * prefixRangeCount hT G (snocBit p false) :=
            le_trans h1.1 (le_trans (Nat.mul_le_mul_left d hlt) h0.2)
          rw [add_mul, ← hsplit, mul_add]
          linarith
      rw [pow_succ, mul_assoc]
      calc (lo + hi) ^ T * ((lo + hi) * prefixRangeCount hT G (avoidPrefixApprox O G (T + 1) hT))
          ≤ (lo + hi) ^ T * (hi * prefixRangeCount (Nat.le_of_succ_le hT) G p) :=
            Nat.mul_le_mul_left _ hstep
        _ = hi * ((lo + hi) ^ T * prefixRangeCount (Nat.le_of_succ_le hT) G p) := by ring
        _ ≤ hi * (hi ^ T * 2 ^ m) := Nat.mul_le_mul_left hi ih
        _ = hi ^ (T + 1) * 2 ^ m := by rw [pow_succ']; ring

theorem avoid_of_mult_approx_counting {m k T lo d hi : ℕ} (hT : T ≤ k)
    (G : BoolCircuit m k) (O : BoolCircuit m 1 → ℕ)
    (hMult : ∀ C : BoolCircuit m 1, C.size ≤ G.size + 2 * T + 1 →
      lo * satCount C ≤ d * O C ∧ d * O C ≤ hi * satCount C)
    (hBudget : hi ^ T * 2 ^ m < (lo + hi) ^ T) :
    prefixRangeCount hT G (avoidPrefixApprox O G T hT) = 0 ∧
    AvoidsRange G (avoidBitByBitApprox O G T hT) := by
  have hinv := avoidPrefixApprox_mult_invariant (lo := lo) (d := d) (hi := hi) O G T hT hMult
  have hzero : prefixRangeCount hT G (avoidPrefixApprox O G T hT) = 0 := by
    by_contra hne
    have hpos : 1 ≤ prefixRangeCount hT G (avoidPrefixApprox O G T hT) := Nat.pos_of_ne_zero hne
    have hge : (lo + hi) ^ T ≤ (lo + hi) ^ T * prefixRangeCount hT G (avoidPrefixApprox O G T hT) :=
      Nat.le_mul_of_pos_right _ hpos
    omega
  exact ⟨hzero, avoidsRange_padPrefix_of_count_zero hT G _ hzero⟩

/-- Concrete weak multiplicative `CAPP` corollary (`±50%`, i.e., `1/2 ≤ O(C)/satCount(C) ≤ 3/2`):
`T = 3 * m + 1 ≤ k` steps ALWAYS suffice to produce an explicit `AvoidsRange G y`. -/
theorem avoid_of_half_mult_approx_counting {m k : ℕ} (hk : 3 * m + 1 ≤ k)
    (G : BoolCircuit m k) (O : BoolCircuit m 1 → ℕ)
    (hMult : ∀ C : BoolCircuit m 1, C.size ≤ G.size + 2 * (3 * m + 1) + 1 →
      satCount C ≤ 2 * O C ∧ 2 * O C ≤ 3 * satCount C) :
    AvoidsRange G (avoidBitByBitApprox O G (3 * m + 1) hk) := by
  have hM : ∀ C : BoolCircuit m 1, C.size ≤ G.size + 2 * (3 * m + 1) + 1 →
      1 * satCount C ≤ 2 * O C ∧ 2 * O C ≤ 3 * satCount C := by
    intro C hC; simpa only [one_mul] using hMult C hC
  have hBudget : 3 ^ (3 * m + 1) * 2 ^ m < (1 + 3) ^ (3 * m + 1) := by
    have h54 : 54 ^ m ≤ 64 ^ m := Nat.pow_le_pow_left (by decide : 54 ≤ 64) m
    have hpos : 0 < 64 ^ m := Nat.pow_pos (by decide : 0 < 64)
    have hlhs : 3 ^ (3 * m + 1) * 2 ^ m = 3 * 54 ^ m := by
      calc 3 ^ (3 * m + 1) * 2 ^ m = 3 * (3 ^ 3) ^ m * 2 ^ m := by
            rw [pow_succ', pow_mul]
        _ = 3 * (27 * 2) ^ m := by rw [mul_assoc, ← mul_pow]; norm_num
        _ = 3 * 54 ^ m := by norm_num
    have hrhs : (1 + 3) ^ (3 * m + 1) = 4 * 64 ^ m := by
      calc (1 + 3) ^ (3 * m + 1) = 4 * (4 ^ 3) ^ m := by
            rw [show 1 + 3 = 4 by decide, pow_succ', pow_mul]
        _ = 4 * 64 ^ m := by norm_num
    rw [hlhs, hrhs]
    omega
  exact (avoid_of_mult_approx_counting hk G O hM hBudget).2

/-- **Theorem B3 — Remaining-Density `< 1/2` Additive Margin (`avoid_of_density_margin_counting`):**
If at each step `t < T` the oracle estimates both branch counts within additive error `e_t`
satisfying `α * e_t ≤ β * c_t` (with `2 * β < α`, i.e., error strictly `< 1/2` of the current
remaining count `c_t`), then `(2 * α) ^ T * c_T ≤ (α + 2 * β) ^ T * 2 ^ m`; hence whenever
`(α + 2 * β) ^ T * 2 ^ m < (2 * α) ^ T`, greedy selection produces an explicit `AvoidsRange G y`. -/
theorem avoidPrefixApprox_density_invariant {m k α β : ℕ}
    (O : BoolCircuit m 1 → ℕ) (G : BoolCircuit m k) :
    ∀ (T : ℕ) (hT : T ≤ k),
      (∀ (t : ℕ) (ht : t + 1 ≤ T),
        ∃ e : ℕ,
          α * e ≤ β * prefixRangeCount (Nat.le_of_succ_le (le_trans ht hT)) G
            (avoidPrefixApprox O G t (Nat.le_of_succ_le (le_trans ht hT))) ∧
          WithinAdditiveError O
            (prefixMatchCircuit (le_trans ht hT) G
              (snocBit (avoidPrefixApprox O G t (Nat.le_of_succ_le (le_trans ht hT))) false)) e ∧
          WithinAdditiveError O
            (prefixMatchCircuit (le_trans ht hT) G
              (snocBit (avoidPrefixApprox O G t (Nat.le_of_succ_le (le_trans ht hT))) true)) e) →
      (2 * α) ^ T * prefixRangeCount hT G (avoidPrefixApprox O G T hT) ≤
        (α + 2 * β) ^ T * 2 ^ m
  | 0, hT, _ => by
      simp only [avoidPrefixApprox, pow_zero, one_mul]
      exact le_of_eq (prefixRangeCount_zero G Fin.elim0)
  | T + 1, hT, hMarg => by
      have ih := avoidPrefixApprox_density_invariant (α := α) (β := β) O G T
        (Nat.le_of_succ_le hT) (fun t ht => hMarg t (Nat.le_succ_of_le ht))
      obtain ⟨e, he, h0, h1⟩ := hMarg T (le_refl (T + 1))
      have hstep := avoidPrefixApprox_step_additive hT O G e h0 h1
      set cPrev := prefixRangeCount (Nat.le_of_succ_le hT) G
        (avoidPrefixApprox O G T (Nat.le_of_succ_le hT))
      set cNext := prefixRangeCount hT G (avoidPrefixApprox O G (T + 1) hT)
      have hscaled : (2 * α) * cNext ≤ (α + 2 * β) * cPrev := by
        calc (2 * α) * cNext
            = α * (2 * cNext) := by ring
          _ ≤ α * (cPrev + 2 * e) := Nat.mul_le_mul_left α hstep
          _ = α * cPrev + 2 * (α * e) := by ring
          _ ≤ α * cPrev + 2 * (β * cPrev) :=
              Nat.add_le_add_left (Nat.mul_le_mul_left 2 he) _
          _ = (α + 2 * β) * cPrev := by ring
      rw [pow_succ, mul_assoc]
      calc (2 * α) ^ T * ((2 * α) * cNext)
          ≤ (2 * α) ^ T * ((α + 2 * β) * cPrev) := Nat.mul_le_mul_left _ hscaled
        _ = (α + 2 * β) * ((2 * α) ^ T * cPrev) := by ring
        _ ≤ (α + 2 * β) * ((α + 2 * β) ^ T * 2 ^ m) := Nat.mul_le_mul_left _ ih
        _ = (α + 2 * β) ^ (T + 1) * 2 ^ m := by rw [pow_succ']; ring

theorem avoid_of_density_margin_counting {m k T α β : ℕ} (hT : T ≤ k)
    (G : BoolCircuit m k) (O : BoolCircuit m 1 → ℕ)
    (hMarg : ∀ (t : ℕ) (ht : t + 1 ≤ T),
      ∃ e : ℕ,
        α * e ≤ β * prefixRangeCount (Nat.le_of_succ_le (le_trans ht hT)) G
          (avoidPrefixApprox O G t (Nat.le_of_succ_le (le_trans ht hT))) ∧
        WithinAdditiveError O
          (prefixMatchCircuit (le_trans ht hT) G
            (snocBit (avoidPrefixApprox O G t (Nat.le_of_succ_le (le_trans ht hT))) false)) e ∧
        WithinAdditiveError O
          (prefixMatchCircuit (le_trans ht hT) G
            (snocBit (avoidPrefixApprox O G t (Nat.le_of_succ_le (le_trans ht hT))) true)) e)
    (hBudget : (α + 2 * β) ^ T * 2 ^ m < (2 * α) ^ T) :
    prefixRangeCount hT G (avoidPrefixApprox O G T hT) = 0 ∧
    AvoidsRange G (avoidBitByBitApprox O G T hT) := by
  have hinv := avoidPrefixApprox_density_invariant (α := α) (β := β) O G T hT hMarg
  have hzero : prefixRangeCount hT G (avoidPrefixApprox O G T hT) = 0 := by
    by_contra hne
    have hpos : 1 ≤ prefixRangeCount hT G (avoidPrefixApprox O G T hT) := Nat.pos_of_ne_zero hne
    have hge : (2 * α) ^ T ≤ (2 * α) ^ T * prefixRangeCount hT G (avoidPrefixApprox O G T hT) :=
      Nat.le_mul_of_pos_right _ hpos
    omega
  exact ⟨hzero, avoidsRange_padPrefix_of_count_zero hT G _ hzero⟩

/-! ## Part 5. Theorem C — Universal `Cslib` Truth-Table Generator & `#SAT`-to-Circuit-Lower-Bounds Engine -/

/-- Bit-width required to address every wire index `< ℓ + s + 1`. -/
def wireBits (ℓ s : ℕ) : ℕ := Nat.clog 2 (ℓ + s + 1)

/-- Bit-width of a single encoded gate `(op : 3 bits, a : wireBits, b : wireBits)`. -/
def gateBits (ℓ s : ℕ) : ℕ := 3 + 2 * wireBits ℓ s

/-- Total seed bit-width `encBits ℓ s` encoding any `Cslib` `BoolCircuit ℓ 1` of size `≤ s`. -/
def encBits (ℓ s : ℕ) : ℕ := wireBits ℓ s + s * gateBits ℓ s

theorem lt_two_pow_wireBits (ℓ s : ℕ) : ℓ + s < 2 ^ wireBits ℓ s := by
  have h := Nat.le_pow_clog (by decide : 1 < 2) (ℓ + s + 1)
  unfold wireBits
  omega

/-- Numeric tag `0..4` for each of the 5 `Boolean.Op` constructors. -/
def opCodeNum : Boolean.Op → ℕ
  | .const false => 0
  | .const true  => 1
  | .not         => 2
  | .and         => 3
  | .or          => 4

/-- 3-bit canonical encoding of each of the 5 `Boolean.Op` constructors. -/
def encodeOp (op : Boolean.Op) : Fin 3 → Bool :=
  encodeNat 3 (opCodeNum op)

private theorem encodeOp_injective : Function.Injective encodeOp := by
  intro op1 op2 h
  have h1 : opCodeNum op1 < 2 ^ 3 := by
    cases op1 with
    | const v => cases v <;> decide
    | not => decide
    | and => decide
    | or => decide
  have h2 : opCodeNum op2 < 2 ^ 3 := by
    cases op2 with
    | const v => cases v <;> decide
    | not => decide
    | and => decide
    | or => decide
  have hnum : opCodeNum op1 = opCodeNum op2 := encodeNat_injective_on h1 h2 h
  cases op1 with
  | const v1 =>
      cases v1 <;> cases op2 with
      | const v2 => cases v2 <;> simp [opCodeNum] at hnum ⊢
      | not => simp [opCodeNum] at hnum
      | and => simp [opCodeNum] at hnum
      | or => simp [opCodeNum] at hnum
  | not =>
      cases op2 with
      | const v2 => cases v2 <;> simp [opCodeNum] at hnum
      | not => rfl
      | and => simp [opCodeNum] at hnum
      | or => simp [opCodeNum] at hnum
  | and =>
      cases op2 with
      | const v2 => cases v2 <;> simp [opCodeNum] at hnum
      | not => simp [opCodeNum] at hnum
      | and => rfl
      | or => simp [opCodeNum] at hnum
  | or =>
      cases op2 with
      | const v2 => cases v2 <;> simp [opCodeNum] at hnum
      | not => simp [opCodeNum] at hnum
      | and => simp [opCodeNum] at hnum
      | or => rfl

/-- Seed slice holding the output-wire index (`0 .. wireBits - 1`). -/
def outWireSlice (ℓ s : ℕ) : Fin (wireBits ℓ s) → Fin (encBits ℓ s) :=
  fun r => ⟨r.val, by unfold encBits; omega⟩

/-- Seed slice holding the 3-bit opcode of gate `g : Fin s`. -/
def opSlice (ℓ s : ℕ) (g : Fin s) : Fin 3 → Fin (encBits ℓ s) :=
  fun r =>
    ⟨wireBits ℓ s + g.val * gateBits ℓ s + r.val, by
      unfold encBits gateBits
      have hg : g.val + 1 ≤ s := g.isLt
      have hmul : (g.val + 1) * (3 + 2 * wireBits ℓ s) ≤ s * (3 + 2 * wireBits ℓ s) :=
        Nat.mul_le_mul_right _ hg
      have hr : r.val < 3 := r.isLt
      nlinarith⟩

/-- Seed slice holding the first operand wire index `a` of gate `g : Fin s`. -/
def argASlice (ℓ s : ℕ) (g : Fin s) : Fin (wireBits ℓ s) → Fin (encBits ℓ s) :=
  fun r =>
    ⟨wireBits ℓ s + g.val * gateBits ℓ s + 3 + r.val, by
      unfold encBits gateBits
      have hg : g.val + 1 ≤ s := g.isLt
      have hmul : (g.val + 1) * (3 + 2 * wireBits ℓ s) ≤ s * (3 + 2 * wireBits ℓ s) :=
        Nat.mul_le_mul_right _ hg
      have hr : r.val < wireBits ℓ s := r.isLt
      nlinarith⟩

/-- Seed slice holding the second operand wire index `b` of gate `g : Fin s`. -/
def argBSlice (ℓ s : ℕ) (g : Fin s) : Fin (wireBits ℓ s) → Fin (encBits ℓ s) :=
  fun r =>
    ⟨wireBits ℓ s + g.val * gateBits ℓ s + 3 + wireBits ℓ s + r.val, by
      unfold encBits gateBits
      have hg : g.val + 1 ≤ s := g.isLt
      have hmul : (g.val + 1) * (3 + 2 * wireBits ℓ s) ≤ s * (3 + 2 * wireBits ℓ s) :=
        Nat.mul_le_mul_right _ hg
      have hr : r.val < wireBits ℓ s := r.isLt
      nlinarith⟩

/-- Pack any `CircuitCode ℓ s` into a flat `encBits ℓ s`-bit seed vector. -/
def encodeCodeBits (ℓ s : ℕ) (code : CircuitCode ℓ s) : Fin (encBits ℓ s) → Bool :=
  let w := wireBits ℓ s
  let gb := gateBits ℓ s
  fun idx =>
    if idx.val < w then
      code.1.val.testBit idx.val
    else
      let off := idx.val - w
      let gIdx := off / gb
      let rem := off % gb
      if hg : gIdx < s then
        let gate := code.2 ⟨gIdx, hg⟩
        if hr3 : rem < 3 then
          encodeOp gate.1 ⟨rem, hr3⟩
        else if rem < 3 + w then
          gate.2.1.val.testBit (rem - 3)
        else
          gate.2.2.val.testBit (rem - 3 - w)
      else
        false

private theorem encodeCodeBits_outWire (ℓ s : ℕ) (code : CircuitCode ℓ s) :
    (fun r => encodeCodeBits ℓ s code (outWireSlice ℓ s r)) =
      encodeNat (wireBits ℓ s) code.1.val := by
  funext r
  simp [encodeCodeBits, outWireSlice, encodeNat, r.isLt]

private theorem encodeCodeBits_op (ℓ s : ℕ) (code : CircuitCode ℓ s) (g : Fin s) :
    (fun r => encodeCodeBits ℓ s code (opSlice ℓ s g r)) = encodeOp (code.2 g).1 := by
  funext r
  unfold encodeCodeBits opSlice
  have hnotlt : ¬ (wireBits ℓ s + g.val * gateBits ℓ s + r.val < wireBits ℓ s) := by omega
  have hoff : wireBits ℓ s + g.val * gateBits ℓ s + r.val - wireBits ℓ s =
      r.val + gateBits ℓ s * g.val := by ring_nf; omega
  have hgb_pos : 0 < gateBits ℓ s := by unfold gateBits; omega
  have hr_lt_gb : r.val < gateBits ℓ s := by unfold gateBits; have := r.isLt; omega
  have hdiv : (r.val + gateBits ℓ s * g.val) / gateBits ℓ s = g.val := by
    rw [Nat.add_mul_div_left _ _ hgb_pos, Nat.div_eq_of_lt hr_lt_gb, zero_add]
  have hmod : (r.val + gateBits ℓ s * g.val) % gateBits ℓ s = r.val := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr_lt_gb]
  simp only [hnotlt, ↓reduceIte, hoff, hdiv, hmod, g.isLt, r.isLt, ↓reduceDIte]

private theorem encodeCodeBits_argA (ℓ s : ℕ) (code : CircuitCode ℓ s) (g : Fin s) :
    (fun r => encodeCodeBits ℓ s code (argASlice ℓ s g r)) =
      encodeNat (wireBits ℓ s) (code.2 g).2.1.val := by
  funext r
  unfold encodeCodeBits argASlice
  have hnotlt : ¬ (wireBits ℓ s + g.val * gateBits ℓ s + 3 + r.val < wireBits ℓ s) := by omega
  have hoff : wireBits ℓ s + g.val * gateBits ℓ s + 3 + r.val - wireBits ℓ s =
      (3 + r.val) + gateBits ℓ s * g.val := by ring_nf; omega
  have hgb_pos : 0 < gateBits ℓ s := by unfold gateBits; omega
  have hr_lt_gb : 3 + r.val < gateBits ℓ s := by unfold gateBits; have := r.isLt; omega
  have hdiv : ((3 + r.val) + gateBits ℓ s * g.val) / gateBits ℓ s = g.val := by
    rw [Nat.add_mul_div_left _ _ hgb_pos, Nat.div_eq_of_lt hr_lt_gb, zero_add]
  have hmod : ((3 + r.val) + gateBits ℓ s * g.val) % gateBits ℓ s = 3 + r.val := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr_lt_gb]
  have hnot3 : ¬ (3 + r.val < 3) := by omega
  have hlt3w : 3 + r.val < 3 + wireBits ℓ s := by have := r.isLt; omega
  have hsub : 3 + r.val - 3 = r.val := by omega
  simp only [hnotlt, ↓reduceIte, hoff, hdiv, hmod, g.isLt, hnot3, hlt3w, hsub, ↓reduceDIte,
    encodeNat]

private theorem encodeCodeBits_argB (ℓ s : ℕ) (code : CircuitCode ℓ s) (g : Fin s) :
    (fun r => encodeCodeBits ℓ s code (argBSlice ℓ s g r)) =
      encodeNat (wireBits ℓ s) (code.2 g).2.2.val := by
  funext r
  unfold encodeCodeBits argBSlice
  have hnotlt :
      ¬ (wireBits ℓ s + g.val * gateBits ℓ s + 3 + wireBits ℓ s + r.val < wireBits ℓ s) := by omega
  have hoff :
      wireBits ℓ s + g.val * gateBits ℓ s + 3 + wireBits ℓ s + r.val - wireBits ℓ s =
      (3 + wireBits ℓ s + r.val) + gateBits ℓ s * g.val := by ring_nf; omega
  have hgb_pos : 0 < gateBits ℓ s := by unfold gateBits; omega
  have hr_lt_gb : 3 + wireBits ℓ s + r.val < gateBits ℓ s := by unfold gateBits; have := r.isLt; omega
  have hdiv : ((3 + wireBits ℓ s + r.val) + gateBits ℓ s * g.val) / gateBits ℓ s = g.val := by
    rw [Nat.add_mul_div_left _ _ hgb_pos, Nat.div_eq_of_lt hr_lt_gb, zero_add]
  have hmod : ((3 + wireBits ℓ s + r.val) + gateBits ℓ s * g.val) % gateBits ℓ s =
      3 + wireBits ℓ s + r.val := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr_lt_gb]
  have hnot3 : ¬ (3 + wireBits ℓ s + r.val < 3) := by omega
  have hnot3w : ¬ (3 + wireBits ℓ s + r.val < 3 + wireBits ℓ s) := by omega
  have hsub : 3 + wireBits ℓ s + r.val - 3 - wireBits ℓ s = r.val := by omega
  simp only [hnotlt, ↓reduceIte, hoff, hdiv, hmod, g.isLt, hnot3, hnot3w, hsub, ↓reduceDIte,
    encodeNat]

/-! ### Self-Contained De Morgan Boolean Circuit Synthesis Helper (`BoolSynth`) -/

private def boolInputs (n : ℕ) : Set ((Fin n → Bool) → Bool) :=
  Set.range fun i : Fin n => fun x : Fin n → Bool => x i

private def boolAvail {n g : ℕ} (p : Program Boolean.signature n g) :
    Set ((Fin n → Bool) → Bool) :=
  Set.range fun w : Wire n g => fun x : Fin n → Bool => p.trace Boolean.interpretation x w

private theorem boolInputs_subset_boolAvail {n g : ℕ} (p : Program Boolean.signature n g) :
    boolInputs n ⊆ boolAvail p := by
  rintro _ ⟨i, rfl⟩
  exact ⟨Wire.input i, funext fun x => Program.trace_input p Boolean.interpretation x i⟩

private def BoolSynth {n : ℕ} (sources targets : Set ((Fin n → Bool) → Bool)) (cost : ℕ) : Prop :=
  ∀ (g₁ : ℕ) (p₁ : Program Boolean.signature n g₁), sources ⊆ boolAvail p₁ →
    ∃ (g₂ : ℕ) (p₂ : Program Boolean.signature n g₂), g₂ ≤ g₁ + cost ∧
      boolAvail p₁ ⊆ boolAvail p₂ ∧ targets ⊆ boolAvail p₂

private theorem BoolSynth.of_subset {n : ℕ} {s t : Set ((Fin n → Bool) → Bool)} (h : t ⊆ s) :
    BoolSynth s t 0 :=
  fun g p hp => ⟨g, p, by omega, Set.Subset.rfl, h.trans hp⟩

private theorem BoolSynth.of_mem {n : ℕ} {s : Set ((Fin n → Bool) → Bool)}
    {f : (Fin n → Bool) → Bool} (hf : f ∈ s) : BoolSynth s {f} 0 :=
  BoolSynth.of_subset (Set.singleton_subset_iff.mpr hf)

private theorem BoolSynth.mono {n : ℕ} {s t s' t' : Set ((Fin n → Bool) → Bool)} {a b : ℕ}
    (h : BoolSynth s t a) (hs : s ⊆ s') (ht : t' ⊆ t) (hab : a ≤ b) : BoolSynth s' t' b := by
  intro g₁ p₁ hp₁
  obtain ⟨g₂, p₂, hg₂, hkeep, hout⟩ := h g₁ p₁ (hs.trans hp₁)
  exact ⟨g₂, p₂, by omega, hkeep, ht.trans hout⟩

private theorem BoolSynth.comp {n : ℕ} {s t t₁ : Set ((Fin n → Bool) → Bool)} {a b : ℕ}
    (h : BoolSynth s t a) (h' : BoolSynth (s ∪ t) t₁ b) : BoolSynth s (t ∪ t₁) (a + b) := by
  intro g₁ p₁ hp₁
  obtain ⟨g₂, p₂, hg₂, h12, ht⟩ := h g₁ p₁ hp₁
  obtain ⟨g₃, p₃, hg₃, h23, ht₁⟩ := h' g₂ p₂ (Set.union_subset (hp₁.trans h12) ht)
  exact ⟨g₃, p₃, by omega, h12.trans h23, Set.union_subset (ht.trans h23) ht₁⟩

private theorem BoolSynth.trans {n : ℕ} {s t t₁ : Set ((Fin n → Bool) → Bool)} {a b : ℕ}
    (h : BoolSynth s t a) (h' : BoolSynth (s ∪ t) t₁ b) : BoolSynth s t₁ (a + b) :=
  (h.comp h').mono Set.Subset.rfl Set.subset_union_right le_rfl

private theorem BoolSynth.union {n : ℕ} {s t t₁ : Set ((Fin n → Bool) → Bool)} {a b : ℕ}
    (h : BoolSynth s t a) (h' : BoolSynth s t₁ b) : BoolSynth s (t ∪ t₁) (a + b) :=
  h.comp (h'.mono Set.subset_union_left Set.Subset.rfl le_rfl)

private theorem BoolSynth.gate {n : ℕ} {s : Set ((Fin n → Bool) → Bool)}
    (op : Boolean.Op) (args : Fin (Boolean.signature.Arity op) → (Fin n → Bool) → Bool)
    (hargs : ∀ i, args i ∈ s) :
    BoolSynth s {fun x => Boolean.interpretation op (fun i => args i x)} 1 := by
  intro g₁ p₁ hp₁
  have hex : ∀ i, ∃ w : Wire n g₁, ∀ x, p₁.trace Boolean.interpretation x w = args i x := by
    intro i
    obtain ⟨w, hw⟩ := hp₁ (hargs i)
    exact ⟨w, fun x => congrFun hw x⟩
  choose wires hw using hex
  let line : Line Boolean.signature n g₁ := ⟨op, wires⟩
  refine ⟨g₁ + 1, p₁.gate line, le_rfl, ?_, ?_⟩
  · rintro _ ⟨w, rfl⟩
    exact ⟨w.castSucc, funext fun x => Program.trace_gate_castSucc p₁ line Boolean.interpretation x w⟩
  · rintro _ rfl
    refine ⟨Wire.gate (Fin.last g₁), funext fun x => ?_⟩
    dsimp only
    have hev : (p₁.gate line).trace Boolean.interpretation x (Wire.gate (Fin.last g₁)) =
        line.eval Boolean.interpretation x (p₁.eval Boolean.interpretation x) :=
      Program.eval_gate_last p₁ line Boolean.interpretation x
    rw [hev]
    change Boolean.interpretation op (fun i => p₁.trace Boolean.interpretation x (wires i)) = _
    simp only [hw]

private theorem BoolSynth.const {n : ℕ} {s : Set ((Fin n → Bool) → Bool)} (v : Bool) :
    BoolSynth s {fun _ => v} 1 :=
  BoolSynth.gate (.const v) Fin.elim0 (fun i => Fin.elim0 i)

private theorem BoolSynth.not {n : ℕ} {s : Set ((Fin n → Bool) → Bool)}
    {f : (Fin n → Bool) → Bool} {a : ℕ} (h : BoolSynth s {f} a) :
    BoolSynth s {fun x => !f x} (a + 1) :=
  h.trans (BoolSynth.gate .not (fun _ => f) (fun _ => Set.mem_union_right _ rfl))

private theorem BoolSynth.and {n : ℕ} {s : Set ((Fin n → Bool) → Bool)}
    {f g : (Fin n → Bool) → Bool} {a b : ℕ} (hf : BoolSynth s {f} a) (hg : BoolSynth s {g} b) :
    BoolSynth s {fun x => f x && g x} (a + b + 1) :=
  (hf.union hg).trans
    (BoolSynth.gate .and (pairArgs f g) fun i => by
      dsimp only [pairArgs]
      split_ifs
      · exact Set.mem_union_right _ (Or.inl rfl)
      · exact Set.mem_union_right _ (Or.inr rfl))

private theorem BoolSynth.or {n : ℕ} {s : Set ((Fin n → Bool) → Bool)}
    {f g : (Fin n → Bool) → Bool} {a b : ℕ} (hf : BoolSynth s {f} a) (hg : BoolSynth s {g} b) :
    BoolSynth s {fun x => f x || g x} (a + b + 1) :=
  (hf.union hg).trans
    (BoolSynth.gate .or (pairArgs f g) fun i => by
      dsimp only [pairArgs]
      split_ifs
      · exact Set.mem_union_right _ (Or.inl rfl)
      · exact Set.mem_union_right _ (Or.inr rfl))

private theorem BoolSynth.family_fin {n : ℕ} {s : Set ((Fin n → Bool) → Bool)} :
    ∀ {k : ℕ} (f : Fin k → (Fin n → Bool) → Bool) (c : ℕ),
      (∀ i : Fin k, BoolSynth s {f i} c) → BoolSynth s (Set.range f) (k * c)
  | 0, f, c, _ =>
      (BoolSynth.of_subset (by rintro _ ⟨i, _⟩; exact Fin.elim0 i)).mono
        Set.Subset.rfl Set.Subset.rfl (Nat.zero_le _)
  | k + 1, f, c, h => by
      have ih := BoolSynth.family_fin (fun i : Fin k => f i.castSucc) c (fun i => h i.castSucc)
      have hcomb := ih.union (h (Fin.last k))
      have hsub : Set.range f ⊆ Set.range (fun i : Fin k => f i.castSucc) ∪ {f (Fin.last k)} := by
        rintro _ ⟨i, rfl⟩
        refine Fin.lastCases ?_ (fun j => ?_) i
        · exact Or.inr rfl
        · exact Or.inl ⟨j, rfl⟩
      have hcost : k * c + c = (k + 1) * c := by ring
      exact hcomb.mono Set.Subset.rfl hsub (le_of_eq hcost)

private theorem BoolSynth.exists_fin {n : ℕ} {s : Set ((Fin n → Bool) → Bool)} :
    ∀ {k : ℕ} (f : Fin k → (Fin n → Bool) → Bool) (c : ℕ),
      (∀ i : Fin k, BoolSynth s {f i} c) →
      BoolSynth s {fun x => decide (∃ i : Fin k, f i x = true)} (k * (c + 1) + 1)
  | 0, _, _, _ => by
      have heq : (fun _ : Fin n → Bool => false) =
          (fun x => decide (∃ i : Fin 0, (fun _ => False.elim (Fin.elim0 i)) x = true)) := by
        funext x; simp
      simpa [heq] using (BoolSynth.const (s := s) false)
  | k + 1, f, c, h => by
      have ih := BoolSynth.exists_fin (fun i : Fin k => f i.castSucc) c (fun i => h i.castSucc)
      have hcomb := ih.or (h (Fin.last k))
      have heq :
          (fun x => decide (∃ i : Fin k, f i.castSucc x = true) || f (Fin.last k) x) =
          (fun x => decide (∃ i : Fin (k + 1), f i x = true)) := by
        funext x
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        constructor
        · rintro (⟨i, hi⟩ | hlast)
          · exact ⟨i.castSucc, hi⟩
          · exact ⟨Fin.last k, hlast⟩
        · rintro ⟨i, hi⟩
          refine Fin.lastCases ?_ (fun j => ?_) i hi
          · intro hlast; exact Or.inr hlast
          · intro hj; exact Or.inl ⟨j, hj⟩
      have hcost : k * (c + 1) + 1 + c + 1 = (k + 1) * (c + 1) + 1 := by ring
      rw [heq, hcost] at hcomb
      exact hcomb

private theorem BoolSynth.minterm {n : ℕ} :
    ∀ {k : ℕ} (wires : Fin k → Fin n) (val : Fin k → Bool),
      BoolSynth (boolInputs n) {fun x => decide ((fun i => x (wires i)) = val)} (2 * k + 1)
  | 0, wires, val => by
      have heq : (fun _ : Fin n → Bool => true) =
          (fun x => decide ((fun i : Fin 0 => x (wires i)) = val)) := by
        funext x
        symm
        rw [decide_eq_true_iff]
        funext i; exact Fin.elim0 i
      simpa [heq] using (BoolSynth.const (s := boolInputs n) true)
  | k + 1, wires, val => by
      have ih := BoolSynth.minterm (fun i : Fin k => wires i.castSucc) (fun i : Fin k => val i.castSucc)
      have hlit :
          BoolSynth (boolInputs n) {fun x => decide (x (wires (Fin.last k)) = val (Fin.last k))} 1 := by
        have hin : BoolSynth (boolInputs n) {fun x => x (wires (Fin.last k))} 0 :=
          BoolSynth.of_mem ⟨wires (Fin.last k), rfl⟩
        cases hv : val (Fin.last k)
        · have heq : (fun x : Fin n → Bool => !(x (wires (Fin.last k)))) =
              (fun x => decide (x (wires (Fin.last k)) = false)) := by
            funext x; cases x (wires (Fin.last k)) <;> simp
          simpa [heq] using hin.not
        · have heq : (fun x : Fin n → Bool => x (wires (Fin.last k))) =
              (fun x => decide (x (wires (Fin.last k)) = true)) := by
            funext x; cases x (wires (Fin.last k)) <;> simp
          exact (heq ▸ hin).mono Set.Subset.rfl Set.Subset.rfl (by decide)
      have hcomb := ih.and hlit
      have heq :
          (fun x : Fin n → Bool =>
            decide ((fun i : Fin k => x (wires i.castSucc)) = fun i => val i.castSucc) &&
              decide (x (wires (Fin.last k)) = val (Fin.last k))) =
          (fun x : Fin n → Bool => decide ((fun i : Fin (k + 1) => x (wires i)) = val)) := by
        funext x
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨hprev, htip⟩
          funext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · exact htip
          · exact congrFun hprev j
        · intro hall
          exact ⟨funext fun j => congrFun hall j.castSucc, congrFun hall (Fin.last k)⟩
      have hcost : 2 * k + 1 + 1 + 1 = 2 * (k + 1) + 1 := by omega
      rw [heq, hcost] at hcomb
      exact hcomb

private theorem BoolSynth.exists_circuit_outputs {n m cost : ℕ}
    {f : Fin m → (Fin n → Bool) → Bool}
    (h : BoolSynth (boolInputs n) (Set.range f) cost) :
    ∃ c : BoolCircuit n m, (∀ x j, evalBool c x j = f j x) ∧ c.size ≤ cost := by
  obtain ⟨g, p, hg, _, hout⟩ := h 0 .empty (boolInputs_subset_boolAvail _)
  have hex : ∀ j : Fin m, ∃ w : Wire n g, ∀ x, p.trace Boolean.interpretation x w = f j x := by
    intro j
    obtain ⟨w, hw⟩ := hout ⟨j, rfl⟩
    exact ⟨w, fun x => congrFun hw x⟩
  choose wires hw using hex
  exact ⟨⟨p, wires⟩, fun x j => hw j x, by simpa using hg⟩

/-! ### Synthesizing the Universal `Cslib` Truth-Table Generator (`universalTruthTableGen`) -/

/-- Multiplexer Boolean function selecting `wireFn j seed` when `sel` bits equal `encodeNat w j`
(and `false` if no `j : Fin n` matches). -/
def muxWireFn (ℓ s n : ℕ) (wireFn : Fin n → (Fin (encBits ℓ s) → Bool) → Bool)
    (sel : Fin (wireBits ℓ s) → Fin (encBits ℓ s)) (seed : Fin (encBits ℓ s) → Bool) : Bool :=
  decide (∃ j : Fin n,
    (decide ((fun r => seed (sel r)) = encodeNat (wireBits ℓ s) j.val) && wireFn j seed) = true)

private theorem synthesis_muxWireFn (ℓ s n : ℕ)
    (S : Set ((Fin (encBits ℓ s) → Bool) → Bool))
    (hIn : boolInputs (encBits ℓ s) ⊆ S)
    (wireFn : Fin n → (Fin (encBits ℓ s) → Bool) → Bool)
    (hWires : ∀ j : Fin n, wireFn j ∈ S)
    (sel : Fin (wireBits ℓ s) → Fin (encBits ℓ s)) :
    BoolSynth S {muxWireFn ℓ s n wireFn sel}
      (n * (2 * wireBits ℓ s + 3) + 1) := by
  have hterm : ∀ j : Fin n,
      BoolSynth S
        {fun seed =>
          decide ((fun r => seed (sel r)) = encodeNat (wireBits ℓ s) j.val) && wireFn j seed}
        (2 * wireBits ℓ s + 2) := by
    intro j
    have hmin := (BoolSynth.minterm sel (encodeNat (wireBits ℓ s) j.val)).mono
      hIn Set.Subset.rfl le_rfl
    have hw := BoolSynth.of_mem (hWires j)
    simpa [Nat.add_assoc] using hmin.and hw
  exact BoolSynth.exists_fin
    (fun j seed =>
      decide ((fun r => seed (sel r)) = encodeNat (wireBits ℓ s) j.val) && wireFn j seed)
    (2 * wireBits ℓ s + 2) hterm

/-- Gate evaluation function computing the Boolean output of gate `g : Fin s` from its decoded
3-bit opcode and operand wire values `valA, valB`. -/
def evalSeedGateVal (ℓ s : ℕ) (g : Fin s)
    (valA valB : (Fin (encBits ℓ s) → Bool) → Bool) (seed : Fin (encBits ℓ s) → Bool) : Bool :=
  let opIs (op : Boolean.Op) : Bool := decide ((fun r => seed (opSlice ℓ s g r)) = encodeOp op)
  ((opIs (.const true) || (opIs .not && !(valA seed))) ||
    (opIs .and && (valA seed && valB seed))) ||
    (opIs .or && (valA seed || valB seed))

private theorem synthesis_evalSeedGateVal (ℓ s : ℕ) (g : Fin s)
    (S : Set ((Fin (encBits ℓ s) → Bool) → Bool))
    (hIn : boolInputs (encBits ℓ s) ⊆ S)
    (valA valB : (Fin (encBits ℓ s) → Bool) → Bool)
    (hA : valA ∈ S) (hB : valB ∈ S) :
    BoolSynth S {evalSeedGateVal ℓ s g valA valB} 37 := by
  have hop : ∀ op : Boolean.Op,
      BoolSynth S {fun seed => decide ((fun r => seed (opSlice ℓ s g r)) = encodeOp op)} 7 :=
    fun op => (BoolSynth.minterm (opSlice ℓ s g) (encodeOp op)).mono hIn Set.Subset.rfl le_rfl
  have hsA : BoolSynth S {valA} 0 := BoolSynth.of_mem hA
  have hsB : BoolSynth S {valB} 0 := BoolSynth.of_mem hB
  have hTrue := hop (.const true)
  have hNot := (hop .not).and hsA.not
  have hAnd := (hop .and).and (hsA.and hsB)
  have hOr := (hop .or).and (hsA.or hsB)
  have hComb := ((hTrue.or hNot).or hAnd).or hOr
  exact hComb.mono Set.Subset.rfl Set.Subset.rfl (by decide)

/-- Step-by-step wire evaluation of an encoded `encBits ℓ s`-bit circuit on fixed input `x`,
producing all `ℓ + k` wire functions for `k ≤ s`. -/
def evalSeedWires (ℓ s : ℕ) (x : Fin ℓ → Bool) :
    (k : ℕ) → k ≤ s → Fin (ℓ + k) → (Fin (encBits ℓ s) → Bool) → Bool
  | 0, _, i, _ => x i
  | k + 1, hk, j, seed =>
      let prev := evalSeedWires ℓ s x k (Nat.le_of_succ_le hk)
      let g : Fin s := ⟨k, hk⟩
      let valA := muxWireFn ℓ s (ℓ + k) prev (argASlice ℓ s g)
      let valB := muxWireFn ℓ s (ℓ + k) prev (argBSlice ℓ s g)
      if hlt : j.val < ℓ + k then
        prev ⟨j.val, hlt⟩ seed
      else
        evalSeedGateVal ℓ s g valA valB seed

/-- Single-input universal circuit evaluator function (output wire selected from `evalSeedWires`). -/
def evalSeedOutput (ℓ s : ℕ) (x : Fin ℓ → Bool) : (Fin (encBits ℓ s) → Bool) → Bool :=
  muxWireFn ℓ s (ℓ + s) (evalSeedWires ℓ s x s le_rfl) (outWireSlice ℓ s)

/-- Gate-count upper bound per truth-table row of `universalTruthTableGen ℓ s`. -/
def universalEvalCost (ℓ s : ℕ) : ℕ :=
  ℓ + s * (2 * ((ℓ + s) * (2 * wireBits ℓ s + 3) + 1) + 37) +
    ((ℓ + s) * (2 * wireBits ℓ s + 3) + 1)

private theorem synthesis_evalSeedWires (ℓ s : ℕ) (x : Fin ℓ → Bool) :
    ∀ (k : ℕ) (hk : k ≤ s),
      BoolSynth (boolInputs (encBits ℓ s))
        (Set.range (evalSeedWires ℓ s x k hk))
        (ℓ + k * (2 * ((ℓ + s) * (2 * wireBits ℓ s + 3) + 1) + 37))
  | 0, _ => by
      have hfam := BoolSynth.family_fin
        (s := boolInputs (encBits ℓ s))
        (fun i : Fin ℓ => fun _ : Fin (encBits ℓ s) → Bool => x i)
        1
        (fun i => BoolSynth.const (x i))
      simpa [evalSeedWires] using hfam
  | k + 1, hk => by
      have ih := synthesis_evalSeedWires ℓ s x k (Nat.le_of_succ_le hk)
      set prev := evalSeedWires ℓ s x k (Nat.le_of_succ_le hk)
      set g : Fin s := ⟨k, hk⟩
      set valA := muxWireFn ℓ s (ℓ + k) prev (argASlice ℓ s g)
      set valB := muxWireFn ℓ s (ℓ + k) prev (argBSlice ℓ s g)
      set newGate := evalSeedGateVal ℓ s g valA valB
      set S0 := boolInputs (encBits ℓ s) ∪ Set.range prev
      have hmux_le : (ℓ + k) * (2 * wireBits ℓ s + 3) + 1 ≤
          (ℓ + s) * (2 * wireBits ℓ s + 3) + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 1
      have hA : BoolSynth S0 {valA} ((ℓ + s) * (2 * wireBits ℓ s + 3) + 1) :=
        (synthesis_muxWireFn ℓ s (ℓ + k) S0 Set.subset_union_left prev
          (fun j => Set.mem_union_right _ ⟨j, rfl⟩) (argASlice ℓ s g)).mono
          Set.Subset.rfl Set.Subset.rfl hmux_le
      have hB : BoolSynth S0 {valB} ((ℓ + s) * (2 * wireBits ℓ s + 3) + 1) :=
        (synthesis_muxWireFn ℓ s (ℓ + k) S0 Set.subset_union_left prev
          (fun j => Set.mem_union_right _ ⟨j, rfl⟩) (argBSlice ℓ s g)).mono
          Set.Subset.rfl Set.Subset.rfl hmux_le
      have hAB := hA.union hB
      have hGate : BoolSynth (S0 ∪ ({valA} ∪ {valB})) {newGate} 37 :=
        synthesis_evalSeedGateVal ℓ s g _
          (Set.subset_union_left.trans Set.subset_union_left)
          valA valB
          (Set.mem_union_right _ (Or.inl rfl))
          (Set.mem_union_right _ (Or.inr rfl))
      have hStep : BoolSynth S0 {newGate}
          (2 * ((ℓ + s) * (2 * wireBits ℓ s + 3) + 1) + 37) :=
        (hAB.trans hGate).mono Set.Subset.rfl Set.Subset.rfl (by omega)
      have hFull := ih.comp hStep
      have hRange : Set.range (evalSeedWires ℓ s x (k + 1) hk) ⊆ Set.range prev ∪ {newGate} := by
        rintro _ ⟨j, rfl⟩
        by_cases hlt : j.val < ℓ + k
        · left
          refine ⟨⟨j.val, hlt⟩, ?_⟩
          funext seed
          simp [evalSeedWires, prev, hlt]
        · right
          show evalSeedWires ℓ s x (k + 1) hk j = newGate
          funext seed
          simp [evalSeedWires, prev, g, valA, valB, newGate, hlt]
      have hcost :
          ℓ + k * (2 * ((ℓ + s) * (2 * wireBits ℓ s + 3) + 1) + 37) +
            (2 * ((ℓ + s) * (2 * wireBits ℓ s + 3) + 1) + 37) =
          ℓ + (k + 1) * (2 * ((ℓ + s) * (2 * wireBits ℓ s + 3) + 1) + 37) := by
        ring
      exact hFull.mono Set.Subset.rfl hRange (le_of_eq hcost)

private theorem synthesis_evalSeedOutput (ℓ s : ℕ) (x : Fin ℓ → Bool) :
    BoolSynth (boolInputs (encBits ℓ s)) {evalSeedOutput ℓ s x} (universalEvalCost ℓ s) := by
  have hwires := synthesis_evalSeedWires ℓ s x s le_rfl
  have hout := synthesis_muxWireFn ℓ s (ℓ + s)
    (boolInputs (encBits ℓ s) ∪ Set.range (evalSeedWires ℓ s x s le_rfl))
    Set.subset_union_left
    (evalSeedWires ℓ s x s le_rfl)
    (fun j => Set.mem_union_right _ ⟨j, rfl⟩)
    (outWireSlice ℓ s)
  exact hwires.trans hout

private theorem muxWireFn_eq_of_encodeNat (ℓ s n : ℕ) (hn : n ≤ ℓ + s)
    (wireFn : Fin n → (Fin (encBits ℓ s) → Bool) → Bool)
    (sel : Fin (wireBits ℓ s) → Fin (encBits ℓ s))
    (seed : Fin (encBits ℓ s) → Bool) (v : ℕ) (hv : v < 2 ^ wireBits ℓ s)
    (hsel : (fun r => seed (sel r)) = encodeNat (wireBits ℓ s) v) :
    muxWireFn ℓ s n wireFn sel seed =
      if h : v < n then wireFn ⟨v, h⟩ seed else false := by
  unfold muxWireFn
  have hlt_pow : ∀ j : Fin n, j.val < 2 ^ wireBits ℓ s := fun j =>
    lt_of_lt_of_le (lt_of_lt_of_le j.isLt hn) (le_of_lt (lt_two_pow_wireBits ℓ s))
  split_ifs with hvn
  · cases hw : wireFn ⟨v, hvn⟩ seed
    · rw [decide_eq_false_iff_not]
      rintro ⟨j, hj⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
      have hjv : v = j.val :=
        encodeNat_injective_on hv (hlt_pow j) (hsel.symm.trans hj.1)
      have hjeq : j = ⟨v, hvn⟩ := Fin.ext hjv.symm
      rw [hjeq, hw] at hj
      exact Bool.noConfusion hj.2
    · rw [decide_eq_true_iff]
      exact ⟨⟨v, hvn⟩, by simp [hsel, hw]⟩
  · rw [decide_eq_false_iff_not]
    rintro ⟨j, hj⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
    have hjv : v = j.val :=
      encodeNat_injective_on hv (hlt_pow j) (hsel.symm.trans hj.1)
    omega

private theorem evalSeedWires_encodeCodeBits (ℓ s : ℕ) (code : CircuitCode ℓ s) (x : Fin ℓ → Bool) :
    ∀ (k : ℕ) (hk : k ≤ s) (j : Fin (ℓ + k)),
      evalSeedWires ℓ s x k hk j (encodeCodeBits ℓ s code) =
        evalCodeWire ℓ s code.2 x j.val
  | 0, _, j => by
      simp only [evalSeedWires]
      rw [evalCodeWire]
      simp
  | k + 1, hk, j => by
      have ih := evalSeedWires_encodeCodeBits ℓ s code x k (Nat.le_of_succ_le hk)
      by_cases hlt : j.val < ℓ + k
      · simp only [evalSeedWires, hlt, ↓reduceDIte]
        exact ih ⟨j.val, hlt⟩
      · have hjval : j.val = ℓ + k := by omega
        simp only [evalSeedWires, hlt, ↓reduceDIte]
        rw [hjval, evalCodeWire]
        have hnotlt : ¬ (ℓ + k < ℓ) := by omega
        have hsublt : ℓ + k - ℓ < s := by omega
        simp only [hnotlt, ↓reduceDIte, hsublt]
        have hge : (⟨ℓ + k - ℓ, hsublt⟩ : Fin s) = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
        rw [hge]
        set g : Fin s := ⟨k, hk⟩
        set seed := encodeCodeBits ℓ s code
        have ha_lt_pow : (code.2 g).2.1.val < 2 ^ wireBits ℓ s :=
          lt_of_lt_of_le (code.2 g).2.1.isLt (Nat.le_pow_clog (by decide : 1 < 2) (ℓ + s + 1))
        have hb_lt_pow : (code.2 g).2.2.val < 2 ^ wireBits ℓ s :=
          lt_of_lt_of_le (code.2 g).2.2.isLt (Nat.le_pow_clog (by decide : 1 < 2) (ℓ + s + 1))
        have hvalA :
            muxWireFn ℓ s (ℓ + k) (evalSeedWires ℓ s x k (Nat.le_of_succ_le hk))
              (argASlice ℓ s g) seed =
            if (code.2 g).2.1.val < ℓ + k then
              evalCodeWire ℓ s code.2 x (code.2 g).2.1.val
            else false := by
          rw [muxWireFn_eq_of_encodeNat ℓ s (ℓ + k) (by omega) _ _ seed
            (code.2 g).2.1.val ha_lt_pow (encodeCodeBits_argA ℓ s code g)]
          split_ifs with ha
          · exact ih ⟨(code.2 g).2.1.val, ha⟩
          · rfl
        have hvalB :
            muxWireFn ℓ s (ℓ + k) (evalSeedWires ℓ s x k (Nat.le_of_succ_le hk))
              (argBSlice ℓ s g) seed =
            if (code.2 g).2.2.val < ℓ + k then
              evalCodeWire ℓ s code.2 x (code.2 g).2.2.val
            else false := by
          rw [muxWireFn_eq_of_encodeNat ℓ s (ℓ + k) (by omega) _ _ seed
            (code.2 g).2.2.val hb_lt_pow (encodeCodeBits_argB ℓ s code g)]
          split_ifs with hb
          · exact ih ⟨(code.2 g).2.2.val, hb⟩
          · rfl
        have hop_eq : ∀ op : Boolean.Op,
            decide ((fun r => seed (opSlice ℓ s g r)) = encodeOp op) =
              decide ((code.2 g).1 = op) := by
          intro op
          rw [encodeCodeBits_op ℓ s code g]
          exact decide_eq_decide.mpr ⟨fun h => encodeOp_injective h, fun h => by rw [h]⟩
        unfold evalSeedGateVal
        simp only [hop_eq, hvalA, hvalB]
        rcases hgate : code.2 g with ⟨op, a, b⟩
        cases op with
        | const v =>
            cases v <;> simp
        | not => simp
        | and => simp
        | or => simp

private theorem encodeWire_lt_add {ℓ g s : ℕ} (hg : g ≤ s) (w : Wire ℓ g) :
    (encodeWire hg w).val < ℓ + s := by
  cases w with
  | input i => dsimp [encodeWire]; omega
  | gate j => dsimp [encodeWire]; omega

/-- **Existence of Genuine `Cslib` Universal Truth-Table Generator (`exists_universalTruthTableGen`):**
For every input width `ℓ` and gate budget `s`, there exists a `Cslib` De Morgan Boolean circuit
`G : BoolCircuit (encBits ℓ s) (2 ^ ℓ)` satisfying `IsTruthTableGen ℓ s (encBits ℓ s) G`
(generating the exact truth table of EVERY `BoolCircuit ℓ 1` of size `≤ s`) with gate count
`G.size ≤ 2 ^ ℓ * universalEvalCost ℓ s`. -/
theorem exists_universalTruthTableGen (ℓ s : ℕ) :
    ∃ G : BoolCircuit (encBits ℓ s) (2 ^ ℓ),
      IsTruthTableGen ℓ s (encBits ℓ s) G ∧
      G.size ≤ 2 ^ ℓ * universalEvalCost ℓ s := by
  have hfam := BoolSynth.family_fin
    (s := boolInputs (encBits ℓ s))
    (fun i : Fin (2 ^ ℓ) => evalSeedOutput ℓ s (encodeNat ℓ i.val))
    (universalEvalCost ℓ s)
    (fun i => synthesis_evalSeedOutput ℓ s (encodeNat ℓ i.val))
  obtain ⟨G, hG_comp, hG_size⟩ := hfam.exists_circuit_outputs
  refine ⟨G, ?_, hG_size⟩
  intro f ⟨C, hC_size, hC_eval⟩
  let code := encodeCircuit C hC_size
  let seed := encodeCodeBits ℓ s code
  refine ⟨seed, fun x => ?_⟩
  rw [hG_comp seed ⟨decodeNat x, decodeNat_lt_two_pow x⟩]
  have hx_rt : encodeNat ℓ (decodeNat x) = x := (finPowEquivBits ℓ).right_inv x
  rw [hx_rt]
  unfold evalSeedOutput
  have hout_lt : code.1.val < ℓ + s := encodeWire_lt_add hC_size (C.outputs 0)
  have hout_pow : code.1.val < 2 ^ wireBits ℓ s :=
    lt_trans hout_lt (lt_two_pow_wireBits ℓ s)
  rw [muxWireFn_eq_of_encodeNat ℓ s (ℓ + s) le_rfl _ _ seed code.1.val hout_pow
    (encodeCodeBits_outWire ℓ s code)]
  simp only [hout_lt, ↓reduceDIte]
  rw [evalSeedWires_encodeCodeBits ℓ s code x s le_rfl ⟨code.1.val, hout_lt⟩]
  change decodeCircuit (encodeCircuit C hC_size) x = f x
  rw [decodeCircuit_encodeCircuit C hC_size]
  exact hC_eval x

/-- Canonical universal truth-table generator `BoolCircuit (encBits ℓ s) (2 ^ ℓ)` for all
size-`≤ s` `Cslib` `BoolCircuit ℓ 1` circuits. -/
noncomputable def universalTruthTableGen (ℓ s : ℕ) : BoolCircuit (encBits ℓ s) (2 ^ ℓ) :=
  Classical.choose (exists_universalTruthTableGen ℓ s)

theorem universalTruthTableGen_isTruthTableGen (ℓ s : ℕ) :
    IsTruthTableGen ℓ s (encBits ℓ s) (universalTruthTableGen ℓ s) :=
  (Classical.choose_spec (exists_universalTruthTableGen ℓ s)).1

theorem universalTruthTableGen_size_le (ℓ s : ℕ) :
    (universalTruthTableGen ℓ s).size ≤ 2 ^ ℓ * universalEvalCost ℓ s :=
  (Classical.choose_spec (exists_universalTruthTableGen ℓ s)).2

private theorem eight_mul_lt_two_pow : ∀ ℓ : ℕ, 6 ≤ ℓ → 8 * ℓ < 2 ^ ℓ
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, h => by omega
  | 5, h => by omega
  | 6, _ => by decide
  | k + 7, _ => by
      have ih := eight_mul_lt_two_pow (k + 6) (by omega)
      rw [pow_succ']
      omega

/-- **Shannon Stretching Bound for `encBits` (`encBits_lt_two_pow_shannon`):**
For every `ℓ ≥ 6` and gate budget `s = 2 ^ ℓ / (4 * ℓ)`, the universal generator strictly
stretches: `encBits ℓ s < 2 ^ ℓ`. -/
theorem encBits_lt_two_pow_shannon (ℓ : ℕ) (hℓ : 6 ≤ ℓ) :
    encBits ℓ (2 ^ ℓ / (4 * ℓ)) < 2 ^ ℓ := by
  set s := 2 ^ ℓ / (4 * ℓ)
  have h8 : 8 * ℓ < 2 ^ ℓ := eight_mul_lt_two_pow ℓ hℓ
  have hmul : 4 * ℓ * s ≤ 2 ^ ℓ := Nat.mul_div_le (2 ^ ℓ) (4 * ℓ)
  have h2s : 2 * s ≤ 2 ^ ℓ := by
    have : 2 * s ≤ 4 * ℓ * s := Nat.mul_le_mul_right s (by omega)
    exact le_trans this hmul
  have hls : ℓ + s + 1 ≤ 2 ^ ℓ := by omega
  have hw : wireBits ℓ s ≤ ℓ := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hls
  unfold encBits gateBits
  have h1 : wireBits ℓ s + s * (3 + 2 * wireBits ℓ s) ≤ ℓ + s * (3 + 2 * ℓ) := by
    have hgb : 3 + 2 * wireBits ℓ s ≤ 3 + 2 * ℓ := by omega
    exact Nat.add_le_add hw (Nat.mul_le_mul_left s hgb)
  have h12 : (8 * ℓ + 12) * s ≤ 12 * ℓ * s := Nat.mul_le_mul_right s (by omega)
  have h4 : 4 * (ℓ + s * (3 + 2 * ℓ)) < 4 * 2 ^ ℓ := by linarith
  omega

/-- For EVERY polynomial degree `d : ℕ`, for all sufficiently large `ℓ`, `encBits ℓ (ℓ ^ d) < 2 ^ ℓ`. -/
theorem encBits_poly_lt_two_pow (d : ℕ) :
    ∃ L₀ : ℕ, ∀ ℓ ≥ L₀, encBits ℓ (ℓ ^ d) < 2 ^ ℓ := by
  obtain ⟨L₁, hL₁⟩ := pow_lt_two_pow_of_ge (d + 2)
  refine ⟨max L₁ 6, fun ℓ hℓ => ?_⟩
  have hℓ6 : 6 ≤ ℓ := le_trans (le_max_right L₁ 6) hℓ
  have hℓL₁ : L₁ ≤ ℓ := le_trans (le_max_left L₁ 6) hℓ
  have hlt : ℓ ^ (d + 2) < 2 ^ ℓ := hL₁ ℓ hℓL₁
  have hpow1 : 1 ≤ ℓ ^ d := Nat.pow_pos (by omega : 0 < ℓ)
  have hℓ_le_mul : ℓ ≤ ℓ * ℓ ^ d := by
    calc ℓ = ℓ * 1 := (mul_one ℓ).symm
      _ ≤ ℓ * ℓ ^ d := Nat.mul_le_mul_left ℓ hpow1
  have hpow2 : ℓ ^ (d + 2) = (ℓ * ℓ) * ℓ ^ d := by
    rw [pow_succ', pow_succ']; ring
  have hls : ℓ + ℓ ^ d + 1 ≤ 2 ^ ℓ := by
    have hcoeff : ℓ + 2 ≤ ℓ * ℓ := by nlinarith
    have h1 : ℓ + ℓ ^ d + 1 ≤ ℓ ^ (d + 2) := by
      calc ℓ + ℓ ^ d + 1
          ≤ ℓ * ℓ ^ d + ℓ ^ d + ℓ ^ d := by omega
        _ = (ℓ + 2) * ℓ ^ d := by ring
        _ ≤ (ℓ * ℓ) * ℓ ^ d := Nat.mul_le_mul_right (ℓ ^ d) hcoeff
        _ = ℓ ^ (d + 2) := hpow2.symm
    omega
  have hw : wireBits ℓ (ℓ ^ d) ≤ ℓ := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hls
  unfold encBits gateBits
  have hgb : 3 + 2 * wireBits ℓ (ℓ ^ d) ≤ 3 + 2 * ℓ := by omega
  have h1 : wireBits ℓ (ℓ ^ d) + ℓ ^ d * (3 + 2 * wireBits ℓ (ℓ ^ d)) ≤
      ℓ + ℓ ^ d * (3 + 2 * ℓ) := Nat.add_le_add hw (Nat.mul_le_mul_left _ hgb)
  have hcoeff2 : 3 * ℓ + 3 ≤ ℓ * ℓ := by nlinarith
  have h2 : ℓ + ℓ ^ d * (3 + 2 * ℓ) ≤ ℓ ^ (d + 2) := by
    calc ℓ + ℓ ^ d * (3 + 2 * ℓ)
        ≤ ℓ * ℓ ^ d + ℓ ^ d * (3 + 2 * ℓ) := Nat.add_le_add_right hℓ_le_mul _
      _ = (3 * ℓ + 3) * ℓ ^ d := by ring
      _ ≤ (ℓ * ℓ) * ℓ ^ d := Nat.mul_le_mul_right (ℓ ^ d) hcoeff2
      _ = ℓ ^ (d + 2) := hpow2.symm
  omega

/-- **Theorem C1 — Exact `#SAT` Oracle ⇒ Explicit Hard Truth Table
(`counting_algo_implies_explicit_hard_truthTable`):**
Given ANY truth-table generator `G : BoolCircuit m (2 ^ ℓ)` for size-`s` circuits with
`m < 2 ^ ℓ` and ANY exact `#SAT` oracle `O` valid on circuits of size `≤ G.size + 2 * (m + 1) + 1`,
the deterministic function `f := unpackTruthTable (avoidBitByBitExact O G hm)` requires strictly
more than `s` De Morgan gates (using exact `m + 1` `#SAT` queries). -/
theorem counting_algo_implies_explicit_hard_truthTable {ℓ s m : ℕ}
    (G : BoolCircuit m (2 ^ ℓ)) (hGen : IsTruthTableGen ℓ s m G) (hm : m < 2 ^ ℓ)
    (O : BoolCircuit m 1 → ℕ)
    (hO : ∀ C : BoolCircuit m 1, C.size ≤ G.size + 2 * (m + 1) + 1 → O C = satCount C) :
    let f := unpackTruthTable (avoidBitByBitExact O G hm)
    ¬ ComputableInSize ℓ s f ∧
    (∀ C : BoolCircuit ℓ 1, (∀ x : Fin ℓ → Bool, evalBool C x 0 = f x) → s < C.size) ∧
    (avoidQueriesExact O G (m + 1) hm).length = m + 1 := by
  have hAv := avoid_of_prefix_counting hm G O hO
  have hFloor := avoid_truthTableGen_gives_circuit_floor G (avoidBitByBitExact O G hm) hGen hAv.2.1
  exact ⟨hFloor.1, hFloor.2, hAv.2.2.1⟩

/-- **Theorem C2 — Universal `#SAT`-to-Circuit-Lower-Bounds Instantiation
(`universal_counting_implies_hard_truthTable`):**
For ANY `(ℓ, s)` with `encBits ℓ s < 2 ^ ℓ` (no external generator hypothesis needed!), any exact
`#SAT` oracle on `universalTruthTableGen ℓ s` deterministically produces (in `encBits ℓ s + 1`
counting queries) an explicit Boolean function requiring `> s` De Morgan gates. -/
theorem universal_counting_implies_hard_truthTable {ℓ s : ℕ} (h : encBits ℓ s < 2 ^ ℓ)
    (O : BoolCircuit (encBits ℓ s) 1 → ℕ)
    (hO : ∀ C : BoolCircuit (encBits ℓ s) 1,
      C.size ≤ (universalTruthTableGen ℓ s).size + 2 * (encBits ℓ s + 1) + 1 → O C = satCount C) :
    let f := unpackTruthTable (avoidBitByBitExact O (universalTruthTableGen ℓ s) h)
    ¬ ComputableInSize ℓ s f ∧
    (∀ C : BoolCircuit ℓ 1, (∀ x : Fin ℓ → Bool, evalBool C x 0 = f x) → s < C.size) ∧
    (avoidQueriesExact O (universalTruthTableGen ℓ s) (encBits ℓ s + 1) h).length =
      encBits ℓ s + 1 :=
  counting_algo_implies_explicit_hard_truthTable
    (universalTruthTableGen ℓ s) (universalTruthTableGen_isTruthTableGen ℓ s) h O hO

/-- **Shannon-Scale Explicit Hard Function via `#SAT` (`shannon_counting_explicit_hard_truthTable`):**
For every `ℓ ≥ 6`, any `#SAT` oracle on `universalTruthTableGen ℓ (2 ^ ℓ / (4 * ℓ))`
deterministically produces an explicit `ℓ`-bit Boolean function requiring strictly more than
`2 ^ ℓ / (4 * ℓ)` `Cslib` De Morgan gates. -/
theorem shannon_counting_explicit_hard_truthTable (ℓ : ℕ) (hℓ : 6 ≤ ℓ)
    (O : BoolCircuit (encBits ℓ (2 ^ ℓ / (4 * ℓ))) 1 → ℕ)
    (hO : ∀ C : BoolCircuit (encBits ℓ (2 ^ ℓ / (4 * ℓ))) 1,
      C.size ≤ (universalTruthTableGen ℓ (2 ^ ℓ / (4 * ℓ))).size +
        2 * (encBits ℓ (2 ^ ℓ / (4 * ℓ)) + 1) + 1 → O C = satCount C) :
    let h := encBits_lt_two_pow_shannon ℓ hℓ
    let f := unpackTruthTable (avoidBitByBitExact O (universalTruthTableGen ℓ (2 ^ ℓ / (4 * ℓ))) h)
    ¬ ComputableInSize ℓ (2 ^ ℓ / (4 * ℓ)) f ∧
    ∀ C : BoolCircuit ℓ 1, (∀ x : Fin ℓ → Bool, evalBool C x 0 = f x) →
      2 ^ ℓ / (4 * ℓ) < C.size := by
  have hres := universal_counting_implies_hard_truthTable (encBits_lt_two_pow_shannon ℓ hℓ) O hO
  exact ⟨hres.1, hres.2.1⟩

/-- **Theorem C3 — Approximate `#SAT` / `CAPP` Oracle ⇒ Explicit Hard Truth Table
(`approx_counting_implies_explicit_hard_truthTable`):**
Plugging Theorem B (`avoid_of_approx_counting`) into any truth-table generator `G` with
`2 * m + 2 ≤ 2 ^ ℓ`, even an approximate `#SAT` oracle with decaying additive error
`2 ^ (t + 1) * e t ≤ 2 ^ m` deterministically yields an explicit function requiring `> s` gates. -/
theorem approx_counting_implies_explicit_hard_truthTable {ℓ s m : ℕ}
    (G : BoolCircuit m (2 ^ ℓ)) (hGen : IsTruthTableGen ℓ s m G) (hm : 2 * m + 2 ≤ 2 ^ ℓ)
    (O : BoolCircuit m 1 → ℕ) (e : ℕ → ℕ)
    (hErr : ∀ (t : ℕ), t + 1 ≤ 2 * m + 2 →
      ∀ C : BoolCircuit m 1, C.size ≤ G.size + 2 * (t + 1) + 1 →
        WithinAdditiveError O C (e t))
    (hDecay : ∀ t < 2 * m + 2, 2 ^ (t + 1) * e t ≤ 2 ^ m) :
    let f := unpackTruthTable (avoidBitByBitApprox O G (2 * m + 2) hm)
    ¬ ComputableInSize ℓ s f ∧
    ∀ C : BoolCircuit ℓ 1, (∀ x : Fin ℓ → Bool, evalBool C x 0 = f x) → s < C.size := by
  have hAv := avoid_of_approx_counting hm G O e hErr hDecay
  exact avoid_truthTableGen_gives_circuit_floor G _ hGen hAv.2

/-! ### Non-Trivial `#SAT` Savings Engine (Williams / Wu–Wang Paradigm) -/

/-- A deterministic exact `#SAT` algorithm for `Cslib` Boolean circuits equipped with a worst-case
cost bound `cost m S` on `m`-input circuits of size `≤ S`. -/
structure SatCountAlgo where
  /-- Exact `#SAT` evaluation procedure on `BoolCircuit n 1`. -/
  run : ∀ {n : ℕ}, BoolCircuit n 1 → ℕ
  /-- Worst-case time/cost bound on `n`-input circuits of size `≤ S`. -/
  cost : ℕ → ℕ → ℕ
  /-- Exact correctness on every `Cslib` `BoolCircuit n 1`. -/
  correct : ∀ {n : ℕ} (C : BoolCircuit n 1), run C = satCount C

/-- Total `#SAT` query cost of running `avoidBitByBitExact A.run G hmk`:
`m + 1` queries, each on an `m`-input circuit of size `≤ G.size + 2 * (m + 1) + 1`. -/
def avoidTotalCost (A : SatCountAlgo) {m k : ℕ} (G : BoolCircuit m k) : ℕ :=
  (m + 1) * A.cost m (G.size + 2 * (m + 1) + 1)

/-- **Williams / Wu–Wang Savings Bridge (`nontrivial_satCount_savings_implies_avoid_in_time`):**
If `#SAT` algorithm `A` achieves savings factor `σ` over `2 ^ m` brute force on `m`-input circuits
of size `≤ G.size + 2 * (m + 1) + 1` (written without division as `σ * A.cost m S' ≤ 2 ^ m`), then
`avoidBitByBitExact A.run G hmk`:
1. Produces an explicit `y` with `AvoidsRange G y` in exact `m + 1` queries;
2. Has total `#SAT` cost satisfying `σ * avoidTotalCost A G ≤ (m + 1) * 2 ^ m`;
3. Strictly beats seed-space brute force (`avoidTotalCost A G < 2 ^ m`) whenever `m + 1 < σ`;
4. Strictly beats output-space brute force (`avoidTotalCost A G < 2 ^ k`) whenever
   `0 < σ` and `m + 1 < σ * 2 ^ (k - m)`. -/
theorem nontrivial_satCount_savings_implies_avoid_in_time {m k σ : ℕ} (hmk : m < k)
    (G : BoolCircuit m k) (A : SatCountAlgo)
    (hSave : σ * A.cost m (G.size + 2 * (m + 1) + 1) ≤ 2 ^ m) :
    AvoidsRange G (avoidBitByBitExact A.run G hmk) ∧
    (avoidQueriesExact A.run G (m + 1) hmk).length = m + 1 ∧
    σ * avoidTotalCost A G ≤ (m + 1) * 2 ^ m ∧
    (m + 1 < σ → avoidTotalCost A G < 2 ^ m) ∧
    (0 < σ → m + 1 < σ * 2 ^ (k - m) → avoidTotalCost A G < 2 ^ k) := by
  have hAv := avoid_of_prefix_counting hmk G A.run (fun C _ => A.correct C)
  have hCostMul : σ * avoidTotalCost A G ≤ (m + 1) * 2 ^ m := by
    unfold avoidTotalCost
    calc σ * ((m + 1) * A.cost m (G.size + 2 * (m + 1) + 1))
        = (m + 1) * (σ * A.cost m (G.size + 2 * (m + 1) + 1)) := by ring
      _ ≤ (m + 1) * 2 ^ m := Nat.mul_le_mul_left (m + 1) hSave
  refine ⟨hAv.2.1, hAv.2.2.1, hCostMul, ?_, ?_⟩
  · intro hlt
    have hσ_pos : 0 < σ := by omega
    have hmul : σ * avoidTotalCost A G < σ * 2 ^ m :=
      lt_of_le_of_lt hCostMul (Nat.mul_lt_mul_of_pos_right hlt (Nat.pow_pos (by decide : 0 < 2)))
    exact Nat.lt_of_mul_lt_mul_left hmul
  · intro hσ_pos hlt
    have hsplit : 2 ^ (k - m) * 2 ^ m = 2 ^ k := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt hmk)]
    have hmul : σ * avoidTotalCost A G < σ * 2 ^ k := by
      calc σ * avoidTotalCost A G
          ≤ (m + 1) * 2 ^ m := hCostMul
        _ < (σ * 2 ^ (k - m)) * 2 ^ m :=
            Nat.mul_lt_mul_of_pos_right hlt (Nat.pow_pos (by decide : 0 < 2))
        _ = σ * (2 ^ (k - m) * 2 ^ m) := by ring
        _ = σ * 2 ^ k := by rw [hsplit]
    exact Nat.lt_of_mul_lt_mul_left hmul

/-- The explicit Boolean function family constructed deterministically by `#SAT` algorithm `A` via
`avoidBitByBitExact` on `universalTruthTableGen ℓ (2 ^ ℓ / (4 * ℓ))` (for `ℓ ≥ 6`). -/
noncomputable def explicitHardFamily (A : SatCountAlgo) (ℓ : ℕ) : (Fin ℓ → Bool) → Bool :=
  if hℓ : 6 ≤ ℓ then
    unpackTruthTable (avoidBitByBitExact A.run
      (universalTruthTableGen ℓ (2 ^ ℓ / (4 * ℓ))) (encBits_lt_two_pow_shannon ℓ hℓ))
  else
    fun _ => false

/-- **Theorem C4 — Subexponential `#SAT` ⇒ Explicit Circuit Lower Bounds Outside `P/poly`
(`subexp_counting_implies_circuit_lower_bound`):**
Given ANY `#SAT` algorithm `A : SatCountAlgo`:
1. Its deterministically constructed family `explicitHardFamily A` requires strictly more than
   `2 ^ ℓ / (4 * ℓ)` `Cslib` De Morgan gates for EVERY `ℓ ≥ 6`, hence **`explicitHardFamily A ∉ P/poly`**!
2. Moreover, for EVERY polynomial gate target `s = ℓ ^ d`, there exists `L₀` such that for all
   `ℓ ≥ L₀`, `m := encBits ℓ (ℓ ^ d) < 2 ^ ℓ`, and whenever `A` has super-linear `#SAT` savings
   `σ > m + 1` (e.g. Williams' `m^ω(1)` or Wu–Wang's `2^(m^ε)` subexponential savings!) on
   `m`-input circuits of size `≤ (universalTruthTableGen ℓ (ℓ ^ d)).size + 2 * (m + 1) + 1`,
   `avoidBitByBitExact A.run (universalTruthTableGen ℓ (ℓ ^ d))` produces an explicit truth table
   requiring `> ℓ ^ d` gates in total `#SAT` cost strictly `< 2 ^ m < 2 ^ (2 ^ ℓ)`. -/
theorem subexp_counting_implies_circuit_lower_bound (A : SatCountAlgo) :
    (∀ ℓ : ℕ, 6 ≤ ℓ →
      ∀ C : BoolCircuit ℓ 1,
        (∀ x : Fin ℓ → Bool, evalBool C x 0 = explicitHardFamily A ℓ x) →
        2 ^ ℓ / (4 * ℓ) < C.size) ∧
    ¬ HasPolySizeCircuits id (explicitHardFamily A) ∧
    (∀ d : ℕ, ∃ L₀ : ℕ, ∀ ℓ ≥ L₀,
      ∃ (hm : encBits ℓ (ℓ ^ d) < 2 ^ ℓ),
        let G := universalTruthTableGen ℓ (ℓ ^ d)
        let f := unpackTruthTable (avoidBitByBitExact A.run G hm)
        (∀ C : BoolCircuit ℓ 1, (∀ x : Fin ℓ → Bool, evalBool C x 0 = f x) → ℓ ^ d < C.size) ∧
        (∀ σ : ℕ, encBits ℓ (ℓ ^ d) + 1 < σ →
          σ * A.cost (encBits ℓ (ℓ ^ d)) (G.size + 2 * (encBits ℓ (ℓ ^ d) + 1) + 1) ≤
            2 ^ encBits ℓ (ℓ ^ d) →
          avoidTotalCost A G < 2 ^ encBits ℓ (ℓ ^ d))) := by
  have hFloor : ∀ ℓ : ℕ, 6 ≤ ℓ →
      ∀ C : BoolCircuit ℓ 1,
        (∀ x : Fin ℓ → Bool, evalBool C x 0 = explicitHardFamily A ℓ x) →
        2 ^ ℓ / (4 * ℓ) < C.size := by
    intro ℓ hℓ C hC
    have hsh := shannon_counting_explicit_hard_truthTable ℓ hℓ A.run (fun D _ => A.correct D)
    apply hsh.2 C
    intro x
    simpa [explicitHardFamily, hℓ] using hC x
  have hNotPpoly : ¬ HasPolySizeCircuits id (explicitHardFamily A) := by
    rintro ⟨c, d, hPoly⟩
    obtain ⟨L₁, hL₁⟩ := pow_lt_two_pow_of_ge (d + 2)
    let ℓ : ℕ := max L₁ (max 6 (4 * (2 * c + 1)))
    have hℓ6 : 6 ≤ ℓ := le_trans (le_max_left 6 _) (le_max_right L₁ _)
    have hℓL₁ : L₁ ≤ ℓ := le_max_left _ _
    have hℓC : 4 * (2 * c + 1) ≤ ℓ := le_trans (le_max_right 6 _) (le_max_right L₁ _)
    obtain ⟨C, hC_size, hC_eval⟩ := hPoly ℓ
    have hLow : 2 ^ ℓ / (4 * ℓ) < C.size := hFloor ℓ hℓ6 C hC_eval
    have hpow1 : 1 ≤ ℓ ^ d := Nat.pow_pos (by omega : 0 < ℓ)
    have hC_le : C.size ≤ (2 * c) * ℓ ^ d := by
      have h1 : c ≤ c * ℓ ^ d := by
        calc c = c * 1 := (mul_one c).symm
          _ ≤ c * ℓ ^ d := Nat.mul_le_mul_left c hpow1
      have h2 : c * ℓ ^ d + c ≤ (2 * c) * ℓ ^ d := by
        have : (2 * c) * ℓ ^ d = c * ℓ ^ d + c * ℓ ^ d := by ring
        omega
      exact le_trans hC_size h2
    have hmul_lt : 4 * ℓ * C.size < 2 ^ ℓ := by
      have hlt : ℓ ^ (d + 2) < 2 ^ ℓ := hL₁ ℓ hℓL₁
      calc 4 * ℓ * C.size
          ≤ 4 * ℓ * ((2 * c) * ℓ ^ d) := Nat.mul_le_mul_left (4 * ℓ) hC_le
        _ = (4 * (2 * c)) * (ℓ * ℓ ^ d) := by ring
        _ ≤ ℓ * (ℓ * ℓ ^ d) :=
            Nat.mul_le_mul_right (ℓ * ℓ ^ d) (by omega : 4 * (2 * c) ≤ ℓ)
        _ = ℓ ^ (d + 2) := by rw [pow_succ', pow_succ']
        _ < 2 ^ ℓ := hlt
    have hdiv_ge : C.size < 2 ^ ℓ / (4 * ℓ) + 1 := by
      have hpos : 0 < 4 * ℓ := by omega
      have hle : C.size ≤ 2 ^ ℓ / (4 * ℓ) := (Nat.le_div_iff_mul_le hpos).mpr (by
        rw [mul_comm]; exact le_of_lt hmul_lt)
      omega
    have hle' : C.size ≤ 2 ^ ℓ / (4 * ℓ) := by omega
    omega
  refine ⟨hFloor, hNotPpoly, fun d => ?_⟩
  obtain ⟨L₀, hL₀⟩ := encBits_poly_lt_two_pow d
  refine ⟨L₀, fun ℓ hℓ => ?_⟩
  have hm : encBits ℓ (ℓ ^ d) < 2 ^ ℓ := hL₀ ℓ hℓ
  refine ⟨hm, ?_, ?_⟩
  · exact (universal_counting_implies_hard_truthTable hm A.run (fun C _ => A.correct C)).2.1
  · intro σ hσ hSave
    exact (nontrivial_satCount_savings_implies_avoid_in_time hm
      (universalTruthTableGen ℓ (ℓ ^ d)) A hSave).2.2.2.1 hσ

/-! ## Part 6. Theorem D — Exact Honesty Guardrail (Why This Still Doesn't Crack `secp256k1`) -/

/-- Recursive `OracleTree` builder executing `r` remaining adaptive `#SAT` queries from step `t`
to reach length `t + r = m + 1`, then padding to `Fin k → Bool`. -/
def avoidOracleTreeGo {m k : ℕ} (G : BoolCircuit m k) :
    ∀ (t r : ℕ), t + r ≤ k → (Fin t → Bool) → ℕ →
      OracleTree (BoolCircuit m 1) ℕ (Fin k → Bool) r
  | t, 0, htk, p, _ => .done (padPrefix htk p)
  | t, r + 1, htk, p, c =>
      have hstep : t + 1 ≤ k := by omega
      .query (prefixMatchCircuit hstep G (snocBit p false)) fun a =>
        if 2 * a ≤ c then
          avoidOracleTreeGo G (t + 1) r (by omega) (snocBit p false) a
        else
          avoidOracleTreeGo G (t + 1) r (by omega) (snocBit p true) (c - a)

/-- **Explicit `(m + 1)`-Query `OracleTree` Realizing `avoidBitByBitExact` (`avoidOracleTree`):**
Directly witnesses that `avoidBitByBitExact` runs in `FP^{#SAT}` with exact `m + 1` adaptive
`#SAT` queries (placing the `2^ℓ`-bit truth-table family `explicitHardFamily` inside `E^{#SAT}`,
matching Williams / Wu–Wang's `E^{NP}` lower-bound class). -/
def avoidOracleTree {m k : ℕ} (G : BoolCircuit m k) (hmk : m < k) :
    OracleTree (BoolCircuit m 1) ℕ (Fin k → Bool) (m + 1) :=
  avoidOracleTreeGo G 0 (m + 1) (by omega) Fin.elim0 (2 ^ m)

private theorem padPrefix_avoidPrefixExact_cast {m k : ℕ} (O : BoolCircuit m 1 → ℕ)
    (G : BoolCircuit m k) {t₁ t₂ : ℕ} (heq : t₁ = t₂) (h1 : t₁ ≤ k) (h2 : t₂ ≤ k) :
    padPrefix h1 (avoidPrefixExact O G t₁ h1).1 = padPrefix h2 (avoidPrefixExact O G t₂ h2).1 := by
  subst heq
  rfl

private theorem avoidOracleTreeGo_eval {m k : ℕ} (O : BoolCircuit m 1 → ℕ) (G : BoolCircuit m k) :
    ∀ (r t : ℕ) (htk : t + r ≤ k),
      (avoidOracleTreeGo G t r htk
        (avoidPrefixExact O G t (by omega)).1
        (avoidPrefixExact O G t (by omega)).2).eval O =
      padPrefix htk (avoidPrefixExact O G (t + r) htk).1
  | 0, t, htk => rfl
  | r + 1, t, htk => by
      unfold avoidOracleTreeGo
      simp only [OracleTree.eval]
      have hstep : t + 1 ≤ k := by omega
      have hnext :
          (avoidPrefixExact O G (t + 1) hstep) =
          if 2 * O (prefixMatchCircuit hstep G (snocBit (avoidPrefixExact O G t (by omega)).1 false)) ≤
              (avoidPrefixExact O G t (by omega)).2
          then (snocBit (avoidPrefixExact O G t (by omega)).1 false,
            O (prefixMatchCircuit hstep G (snocBit (avoidPrefixExact O G t (by omega)).1 false)))
          else (snocBit (avoidPrefixExact O G t (by omega)).1 true,
            (avoidPrefixExact O G t (by omega)).2 -
            O (prefixMatchCircuit hstep G (snocBit (avoidPrefixExact O G t (by omega)).1 false))) := rfl
      split_ifs with hle
      · have heq_pair :
            (snocBit (avoidPrefixExact O G t (by omega)).1 false,
              O (prefixMatchCircuit hstep G (snocBit (avoidPrefixExact O G t (by omega)).1 false))) =
            avoidPrefixExact O G (t + 1) hstep := by
          rw [hnext]; simp [hle]
        have h1 : snocBit (avoidPrefixExact O G t (by omega)).1 false =
            (avoidPrefixExact O G (t + 1) hstep).1 := congrArg Prod.fst heq_pair
        have h2 : O (prefixMatchCircuit hstep G (snocBit (avoidPrefixExact O G t (by omega)).1 false)) =
            (avoidPrefixExact O G (t + 1) hstep).2 := congrArg Prod.snd heq_pair
        rw [h2, h1]
        exact (avoidOracleTreeGo_eval O G r (t + 1) (by omega)).trans
          (padPrefix_avoidPrefixExact_cast O G (by omega) _ htk)
      · have heq_pair :
            (snocBit (avoidPrefixExact O G t (by omega)).1 true,
              (avoidPrefixExact O G t (by omega)).2 -
              O (prefixMatchCircuit hstep G (snocBit (avoidPrefixExact O G t (by omega)).1 false))) =
            avoidPrefixExact O G (t + 1) hstep := by
          rw [hnext]; simp [hle]
        have h1 : snocBit (avoidPrefixExact O G t (by omega)).1 true =
            (avoidPrefixExact O G (t + 1) hstep).1 := congrArg Prod.fst heq_pair
        have h2 : (avoidPrefixExact O G t (by omega)).2 -
              O (prefixMatchCircuit hstep G (snocBit (avoidPrefixExact O G t (by omega)).1 false)) =
            (avoidPrefixExact O G (t + 1) hstep).2 := congrArg Prod.snd heq_pair
        rw [h2, h1]
        exact (avoidOracleTreeGo_eval O G r (t + 1) (by omega)).trans
          (padPrefix_avoidPrefixExact_cast O G (by omega) _ htk)

theorem avoidOracleTree_eval {m k : ℕ} (O : BoolCircuit m 1 → ℕ) (G : BoolCircuit m k)
    (hmk : m < k) :
    (avoidOracleTree G hmk).eval O = avoidBitByBitExact O G hmk := by
  have h := avoidOracleTreeGo_eval O G (m + 1) 0 (by omega)
  exact h.trans (padPrefix_avoidPrefixExact_cast O G (Nat.zero_add (m + 1)) _ hmk)

theorem avoidOracleTree_avoidsRange {m k : ℕ} (G : BoolCircuit m k) (hmk : m < k) :
    AvoidsRange G ((avoidOracleTree G hmk).eval satCount) := by
  rw [avoidOracleTree_eval]
  exact (avoid_of_prefix_counting hmk G satCount (fun _ _ => rfl)).2.1

/-- **Theorem D1 — Target-Agnosticism Guardrail (`avoid_is_target_agnostic`):**
Even when `G : BoolCircuit m (2 ^ ℓ)` is a truth-table generator for size-`s` circuits with
`m + 1 < 2 ^ ℓ`, for ANY fixed target Boolean function `target : (Fin ℓ → Bool) → Bool`
(such as a fixed slice of `ECDLPBitFunc` or a concrete `secp256k1` predicate), there exists a
1-bit extension `G' : BoolCircuit (m + 1) (2 ^ ℓ)` that:
1. Still generates every size-`≤ s` Boolean function (`IsTruthTableGen ℓ s (m + 1) G'`);
2. Includes `target` in its range;
3. Guarantees that **EVERY** avoidance witness `y` for `G'` (including `avoidBitByBitExact`)
   gives a hard function requiring `> s` gates **YET `unpackTruthTable y ≠ target`**! -/
theorem avoid_is_target_agnostic {ℓ s m : ℕ}
    (G : BoolCircuit m (2 ^ ℓ)) (hGen : IsTruthTableGen ℓ s m G) (hm : m + 1 < 2 ^ ℓ)
    (target : (Fin ℓ → Bool) → Bool) :
    ∃ G' : BoolCircuit (m + 1) (2 ^ ℓ),
      IsTruthTableGen ℓ s (m + 1) G' ∧
      (∃ seed : Fin (m + 1) → Bool, unpackTruthTable (evalBool G' seed) = target) ∧
      (∀ y : Fin (2 ^ ℓ) → Bool, AvoidsRange G' y →
        (∀ C : BoolCircuit ℓ 1,
          (∀ x : Fin ℓ → Bool, evalBool C x 0 = unpackTruthTable y x) → s < C.size) ∧
        unpackTruthTable y ≠ target) ∧
      (unpackTruthTable (avoidBitByBitExact satCount G' hm) ≠ target) := by
  -- Build a `2^ℓ`-output multiplexer circuit `M : BoolCircuit (2^ℓ + 1) (2^ℓ)` controlled by
  -- its last input bit: `false ↦ pass through G's output`, `true ↦ output packTruthTable target`.
  let muxFn : Fin (2 ^ ℓ) → (Fin (2 ^ ℓ + 1) → Bool) → Bool := fun i inp =>
    if target (encodeNat ℓ i.val) then
      inp (Fin.castSucc i) || inp (Fin.last (2 ^ ℓ))
    else
      inp (Fin.castSucc i) && !(inp (Fin.last (2 ^ ℓ)))
  have hMuxSynth :
      BoolSynth (boolInputs (2 ^ ℓ + 1)) (Set.range muxFn) (2 ^ ℓ * 2) :=
    BoolSynth.family_fin (s := boolInputs (2 ^ ℓ + 1)) muxFn 2 fun i => by
      dsimp only [muxFn]
      have hi : BoolSynth (boolInputs (2 ^ ℓ + 1)) {fun inp => inp (Fin.castSucc i)} 0 :=
        BoolSynth.of_mem ⟨Fin.castSucc i, rfl⟩
      have hsel : BoolSynth (boolInputs (2 ^ ℓ + 1)) {fun inp => inp (Fin.last (2 ^ ℓ))} 0 :=
        BoolSynth.of_mem ⟨Fin.last (2 ^ ℓ), rfl⟩
      cases ht : target (encodeNat ℓ i.val)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact hi.and hsel.not
      · simp only [↓reduceIte]
        exact (hi.or hsel).mono Set.Subset.rfl Set.Subset.rfl (by decide)
  obtain ⟨M, hM_comp, _⟩ := hMuxSynth.exists_circuit_outputs
  let dropLast : BoolCircuit (m + 1) m :=
    Circuit.wiring Boolean.signature (fun i : Fin m => i.castSucc)
  let pickLast : BoolCircuit (m + 1) 1 :=
    Circuit.wiring Boolean.signature (fun _ : Fin 1 => Fin.last m)
  let G' : BoolCircuit (m + 1) (2 ^ ℓ) := M.comp ((G.comp dropLast).append pickLast)
  have hG'_eval : ∀ (seed : Fin (m + 1) → Bool) (i : Fin (2 ^ ℓ)),
      evalBool G' seed i =
        if seed (Fin.last m) then target (encodeNat ℓ i.val)
        else evalBool G (fun j => seed j.castSucc) i := by
    intro seed i
    simp only [G', evalBool, Circuit.eval_comp]
    have hM := hM_comp (((G.comp dropLast).append pickLast).eval Boolean.interpretation seed) i
    simp only [evalBool] at hM
    rw [hM]
    dsimp only [muxFn]
    have hleft :
        (((G.comp dropLast).append pickLast).eval Boolean.interpretation seed) (Fin.castSucc i) =
          evalBool G (fun j => seed j.castSucc) i := by
      rw [Circuit.eval_append]
      have hcast : Fin.castSucc i = Fin.castAdd 1 i := Fin.ext rfl
      rw [hcast, Fin.append_left, Circuit.eval_comp]
      rfl
    have hright :
        (((G.comp dropLast).append pickLast).eval Boolean.interpretation seed) (Fin.last (2 ^ ℓ)) =
          seed (Fin.last m) := by
      rw [Circuit.eval_append]
      have hlast : Fin.last (2 ^ ℓ) = Fin.natAdd (2 ^ ℓ) (0 : Fin 1) := Fin.ext (by simp)
      rw [hlast, Fin.append_right]
      rfl
    rw [hleft, hright]
    cases seed (Fin.last m) <;> cases target (encodeNat ℓ i.val) <;> simp [evalBool]
  have hG'_gen : IsTruthTableGen ℓ s (m + 1) G' := by
    intro f hf
    obtain ⟨seed, hseed⟩ := hGen f hf
    refine ⟨snocBit seed false, fun x => ?_⟩
    rw [hG'_eval]
    simp only [snocBit_last, Bool.false_eq_true, ↓reduceIte, snocBit_castSucc]
    exact hseed x
  have hG'_hit : ∃ seed : Fin (m + 1) → Bool, unpackTruthTable (evalBool G' seed) = target := by
    refine ⟨fun _ => true, ?_⟩
    funext x
    unfold unpackTruthTable
    rw [hG'_eval]
    simp only [↓reduceIte]
    have hx_rt : encodeNat ℓ (decodeNat x) = x := (finPowEquivBits ℓ).right_inv x
    rw [hx_rt]
  have hMiss : ∀ y : Fin (2 ^ ℓ) → Bool, AvoidsRange G' y →
      (∀ C : BoolCircuit ℓ 1,
        (∀ x : Fin ℓ → Bool, evalBool C x 0 = unpackTruthTable y x) → s < C.size) ∧
      unpackTruthTable y ≠ target := by
    intro y hy
    refine ⟨(avoid_truthTableGen_gives_circuit_floor G' y hG'_gen hy).2, ?_⟩
    intro heq
    obtain ⟨seed, hseed⟩ := hG'_hit
    apply hy seed
    funext i
    have h1 := congrFun (hseed.trans heq.symm) (encodeNat ℓ i.val)
    have hidx : (⟨decodeNat (encodeNat ℓ i.val), decodeNat_lt_two_pow (encodeNat ℓ i.val)⟩ :
        Fin (2 ^ ℓ)) = i := Fin.ext (decodeNat_encodeNat ℓ i.val i.isLt)
    simpa [unpackTruthTable, hidx] using h1
  refine ⟨G', hG'_gen, hG'_hit, hMiss, ?_⟩
  exact (hMiss _ (avoid_of_prefix_counting hm G' satCount (fun _ _ => rfl)).2.1).2

/-- **Polynomial-Size Circuit Reduction From a Boolean Family `f` to `ECDLPBitFunc kMin`:**
Captures the exact additional reduction needed to transfer a superpolynomial circuit lower bound
for an explicit `Avoid` / `E^{#SAT}` hard family `f` onto Bitcoin's fixed `ECDLPBitFunc`. -/
def PolyReducesToECDLPBit (kMin : ℕ → ℕ)
    (f : ∀ ℓ : ℕ, (Fin ℓ → Bool) → Bool) : Prop :=
  ∃ c₁ d₁ c₂ d₂ : ℕ, ∀ ℓ : ℕ,
    let m := c₁ * ℓ ^ d₁ + c₁
    ∀ D : BoolCircuit (ecdlpBitInputBits m) 1,
      (∀ x : Fin (ecdlpBitInputBits m) → Bool, evalBool D x 0 = ECDLPBitFunc kMin m x) →
      ComputableInSize ℓ (c₂ * (ℓ + D.size) ^ d₂ + c₂) (f ℓ)

/-- **Theorem D2 — Exact Missing Bridge to `ECDLPBit ∉ P/poly`
(`ecdlp_not_Ppoly_of_reduction_from_avoid`):**
If ANY family `f ∉ P/poly` (such as `explicitHardFamily A` constructed by `#SAT`-driven `Avoid`)
polynomially reduces to `ECDLPBitFunc kMin` (`PolyReducesToECDLPBit kMin f`), THEN
`ECDLPBitFunc kMin ∉ P/poly`. -/
theorem ecdlp_not_Ppoly_of_reduction_from_avoid (kMin : ℕ → ℕ)
    (f : ∀ ℓ : ℕ, (Fin ℓ → Bool) → Bool)
    (hfHard : ¬ HasPolySizeCircuits id f)
    (hRed : PolyReducesToECDLPBit kMin f) :
    ¬ HasPolySizeCircuits ecdlpBitInputBits (ECDLPBitFunc kMin) := by
  intro hPoly
  apply hfHard
  obtain ⟨c₀, d₀, hPolyD⟩ := hPoly
  obtain ⟨c₁, d₁, c₂, d₂, hRedStep⟩ := hRed
  let K : ℕ := 1 + c₀ * (2 * c₁ + 1) ^ d₀ + c₀
  let deg : ℕ := (d₁ * d₀ + 1) * d₂
  let cTot : ℕ := max (c₂ * K ^ d₂ + c₂) (c₂ * (c₀ * (2 * c₁) ^ d₀ + c₀) ^ d₂ + c₂)
  refine ⟨cTot, deg, fun ℓ => ?_⟩
  let m : ℕ := c₁ * ℓ ^ d₁ + c₁
  obtain ⟨D, hD_size, hD_eval⟩ := hPolyD m
  obtain ⟨C, hC_size, hC_eval⟩ := hRedStep ℓ D hD_eval
  refine ⟨C, ?_, hC_eval⟩
  by_cases hℓ0 : ℓ = 0
  · subst hℓ0
    have hm0 : m ≤ 2 * c₁ := by
      dsimp only [m]
      cases d₁ <;> simp <;> omega
    have hD0 : D.size ≤ c₀ * (2 * c₁) ^ d₀ + c₀ :=
      le_trans hD_size (Nat.add_le_add_right (Nat.mul_le_mul_left c₀ (Nat.pow_le_pow_left hm0 d₀)) c₀)
    rw [zero_add] at hC_size
    have hC0 : C.size ≤ c₂ * (c₀ * (2 * c₁) ^ d₀ + c₀) ^ d₂ + c₂ :=
      le_trans hC_size
        (Nat.add_le_add_right (Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left hD0 d₂)) c₂)
    have hle : c₂ * (c₀ * (2 * c₁) ^ d₀ + c₀) ^ d₂ + c₂ ≤ cTot := le_max_right _ _
    omega
  · have hℓ_pos : 1 ≤ ℓ := Nat.pos_of_ne_zero hℓ0
    have hpow_d1 : 1 ≤ ℓ ^ d₁ := Nat.pow_pos hℓ_pos
    have hm_le : m ≤ (2 * c₁ + 1) * ℓ ^ d₁ := by
      dsimp only [m]
      have h1 : c₁ ≤ (c₁ + 1) * ℓ ^ d₁ := by
        calc c₁ ≤ c₁ + 1 := Nat.le_succ c₁
          _ = (c₁ + 1) * 1 := (mul_one _).symm
          _ ≤ (c₁ + 1) * ℓ ^ d₁ := Nat.mul_le_mul_left _ hpow_d1
      have hdist : (2 * c₁ + 1) * ℓ ^ d₁ = c₁ * ℓ ^ d₁ + (c₁ + 1) * ℓ ^ d₁ := by ring
      omega
    have hm_pow : m ^ d₀ ≤ (2 * c₁ + 1) ^ d₀ * ℓ ^ (d₁ * d₀) := by
      calc m ^ d₀ ≤ ((2 * c₁ + 1) * ℓ ^ d₁) ^ d₀ := Nat.pow_le_pow_left hm_le d₀
        _ = (2 * c₁ + 1) ^ d₀ * (ℓ ^ d₁) ^ d₀ := mul_pow _ _ _
        _ = (2 * c₁ + 1) ^ d₀ * ℓ ^ (d₁ * d₀) := by rw [← pow_mul]
    have hpow_mono1 : ℓ ≤ ℓ ^ (d₁ * d₀ + 1) := by
      simpa only [pow_one] using Nat.pow_le_pow_right hℓ_pos (by omega : 1 ≤ d₁ * d₀ + 1)
    have hpow_mono2 : ℓ ^ (d₁ * d₀) ≤ ℓ ^ (d₁ * d₀ + 1) :=
      Nat.pow_le_pow_right hℓ_pos (Nat.le_succ _)
    have hpow_mono3 : 1 ≤ ℓ ^ (d₁ * d₀ + 1) := Nat.pow_pos hℓ_pos
    have hsum_le : ℓ + D.size ≤ K * ℓ ^ (d₁ * d₀ + 1) := by
      have hD1 : D.size ≤ c₀ * ((2 * c₁ + 1) ^ d₀ * ℓ ^ (d₁ * d₀)) + c₀ :=
        le_trans hD_size (Nat.add_le_add_right (Nat.mul_le_mul_left c₀ hm_pow) c₀)
      have hD2 : c₀ * ((2 * c₁ + 1) ^ d₀ * ℓ ^ (d₁ * d₀)) ≤
          (c₀ * (2 * c₁ + 1) ^ d₀) * ℓ ^ (d₁ * d₀ + 1) := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_left _ hpow_mono2
      have hD3 : c₀ ≤ c₀ * ℓ ^ (d₁ * d₀ + 1) := by
        calc c₀ = c₀ * 1 := (mul_one c₀).symm
          _ ≤ c₀ * ℓ ^ (d₁ * d₀ + 1) := Nat.mul_le_mul_left c₀ hpow_mono3
      have hKdist : K * ℓ ^ (d₁ * d₀ + 1) =
          ℓ ^ (d₁ * d₀ + 1) + (c₀ * (2 * c₁ + 1) ^ d₀) * ℓ ^ (d₁ * d₀ + 1) +
            c₀ * ℓ ^ (d₁ * d₀ + 1) := by
        dsimp only [K]; ring
      omega
    have hC_bound : C.size ≤ (c₂ * K ^ d₂) * ℓ ^ deg + c₂ := by
      have hp : (ℓ + D.size) ^ d₂ ≤ K ^ d₂ * ℓ ^ deg := by
        calc (ℓ + D.size) ^ d₂
            ≤ (K * ℓ ^ (d₁ * d₀ + 1)) ^ d₂ := Nat.pow_le_pow_left hsum_le d₂
          _ = K ^ d₂ * (ℓ ^ (d₁ * d₀ + 1)) ^ d₂ := mul_pow _ _ _
          _ = K ^ d₂ * ℓ ^ deg := by rw [← pow_mul]
      calc C.size ≤ c₂ * (ℓ + D.size) ^ d₂ + c₂ := hC_size
        _ ≤ c₂ * (K ^ d₂ * ℓ ^ deg) + c₂ :=
            Nat.add_le_add_right (Nat.mul_le_mul_left c₂ hp) c₂
        _ = (c₂ * K ^ d₂) * ℓ ^ deg + c₂ := by ring
    have hcoeff : c₂ * K ^ d₂ ≤ cTot := le_trans (Nat.le_add_right _ c₂) (le_max_left _ _)
    have hconst : c₂ ≤ cTot := le_trans (Nat.le_add_left c₂ _) (le_max_left _ _)
    calc C.size ≤ (c₂ * K ^ d₂) * ℓ ^ deg + c₂ := hC_bound
      _ ≤ cTot * ℓ ^ deg + cTot :=
          Nat.add_le_add (Nat.mul_le_mul_right _ hcoeff) hconst

/-- Corollary instantiating Theorem D2 directly on `explicitHardFamily A`: if `#SAT`-driven
`Avoid`'s explicit hard family reduces polynomially to `ECDLPBitFunc kMin`, then
`ECDLPBitFunc kMin ∉ P/poly`. -/
theorem ecdlp_not_Ppoly_of_explicitHardFamily_reduction (kMin : ℕ → ℕ) (A : SatCountAlgo)
    (hRed : PolyReducesToECDLPBit kMin (explicitHardFamily A)) :
    ¬ HasPolySizeCircuits ecdlpBitInputBits (ECDLPBitFunc kMin) :=
  ecdlp_not_Ppoly_of_reduction_from_avoid kMin (explicitHardFamily A)
    (subexp_counting_implies_circuit_lower_bound A).2.1 hRed

end RhoFloor.SubexpCountingBridge
