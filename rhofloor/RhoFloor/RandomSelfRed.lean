module

public import RhoFloor.Secp256k1
public import RhoFloor.CircuitDefs
public import Mathlib.Data.Fintype.Pi

/-!
# Worst-Case = Average-Case on `secp256k1`: Random Self-Reducibility & Adleman Derandomization

This module proves that Bitcoin's `secp256k1` discrete-logarithm problem has **no weak corners**
and **no hard corners**: every single key `x : ZMod n` is equally hard to solve as a uniform
random key.

Specifically, for **any** Boolean circuit `C : BoolCircuit 513 256`, define the shifted query
`shiftedSolve C Q r := C(Q + r • G) - r`:

1. **Exact Uniformity (`shiftedSolve_success_card_invariant`):**
   For *every* target scalar `x : ZMod n`, the number of shifts `r : ZMod n` on which
   `shiftedSolve C (x • G) r = x` is **identically equal** to `secpSuccessCount C`.

2. **Worst-Case-to-Average-Case Reduction (`secp256k1_random_self_reducible`):**
   If `C` solves `secp256k1` on at least a `pNum / pDen` fraction of random keys, then on *every*
   fixed worst-case key `x : ZMod n`, a single uniform random shift succeeds with probability at
   least `pNum / pDen`.

3. **Exponential Error Amplification (`secp256k1_independent_amplification`,
   `secp256k1_half_amplification`):**
   Querying `C` on `k` independent random shifts `Q + r_1 • G, ..., Q + r_k • G` (each verifiable
   in polynomial time via `x̂ • G = Q`) fails on any fixed `x` for exactly
   `(n - secpSuccessCount C) ^ k` shift tuples out of `n ^ k` — driving the failure probability
   below `1 / 2 ^ k` for any `1/2`-accurate circuit.

4. **Adleman Non-Uniform Derandomization on `secp256k1` (`secp256k1_adleman_derandomization`):**
   Since `n < 2 ^ 256`, for *any* circuit `C` solving `secp256k1` with probability `≥ 1/2`, there
   exists a **single fixed tuple of 256 hardcoded shifts** `rs : Fin 256 → ZMod n` such that for
   **every** key `x : ZMod n` on Bitcoin's curve, at least one of the 256 shifted queries recovers
   `x` exactly (`100%` worst-case coverage across all `n` keys).
-/

@[expose] public section

namespace RhoFloor.RandomSelfRed

open RhoFloor.Secp256k1
open RhoFloor.CircuitDefs

/-! ## 1. Shifted query & exact worst-case/average-case invariance -/

/-- Query circuit `C` on the randomly shifted point `Q + r • gen`, then subtract the shift `r`. -/
def shiftedSolve (C : BoolCircuit 513 256) (Q : Secp256k1.Subgroup) (r : ZMod n) : ZMod n :=
  (decodeNat (evalBool C (encodeSecpPoint (Q + r • gen))) : ZMod n) - r

/-- `shiftedSolve C (x • gen) r = x` holds if and only if `C` solves the shifted scalar `x + r`. -/
theorem shiftedSolve_eq_iff (C : BoolCircuit 513 256) (x r : ZMod n) :
    shiftedSolve C (x • gen) r = x ↔ solvesSecpAt C (x + r) := by
  unfold shiftedSolve solvesSecpAt
  rw [← add_smul]
  exact sub_eq_iff_eq_add

/-- **Exact Uniformity (No Weak or Hard Keys on `secp256k1`):**
For every target scalar `x : ZMod n`, the number of shifts `r : ZMod n` where
`shiftedSolve C (x • gen) r = x` is *identical* to `secpSuccessCount C`. -/
theorem shiftedSolve_success_card_invariant (C : BoolCircuit 513 256) (x : ZMod n) :
    (Finset.univ.filter fun r : ZMod n => shiftedSolve C (x • gen) r = x).card =
      secpSuccessCount C := by
  classical
  unfold secpSuccessCount secpSuccessSet
  refine Finset.card_bij (fun r _ => x + r) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact (shiftedSolve_eq_iff C x r).mp hr
  · intro r₁ _ r₂ _ h
    exact add_left_cancel h
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨y - x, ?_, add_sub_cancel x y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [shiftedSolve_eq_iff, add_sub_cancel]
    exact hy

/-- **Worst-Case-to-Average-Case Reduction on `secp256k1`:**
If `C` solves `secp256k1` ECDLP on at least a `pNum / pDen` fraction of keys, then for *every*
target key `x : ZMod n`, a uniform random shift recovers `x` with probability at least
`pNum / pDen`. -/
theorem secp256k1_random_self_reducible (C : BoolCircuit 513 256) (pNum pDen : ℕ)
    (hC : SolvesSecpWithProb C pNum pDen) (x : ZMod n) :
    pNum * n ≤ pDen * (Finset.univ.filter fun r : ZMod n => shiftedSolve C (x • gen) r = x).card := by
  rw [shiftedSolve_success_card_invariant]
  exact hC

/-! ## 2. Exact failure count under `k` independent random shifts -/

/-- Exact number of shifts `r : ZMod n` on which `shiftedSolve C (x • gen) r ≠ x`. -/
theorem shiftedSolve_fail_card (C : BoolCircuit 513 256) (x : ZMod n) :
    (Finset.univ.filter fun r : ZMod n => shiftedSolve C (x • gen) r ≠ x).card =
      n - secpSuccessCount C := by
  have hunion :
      (Finset.univ.filter fun r : ZMod n => shiftedSolve C (x • gen) r = x) ∪
        (Finset.univ.filter fun r : ZMod n => shiftedSolve C (x • gen) r ≠ x) = Finset.univ := by
    ext r
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (Classical.em _)
  have hdisj : Disjoint
      (Finset.univ.filter fun r : ZMod n => shiftedSolve C (x • gen) r = x)
      (Finset.univ.filter fun r : ZMod n => shiftedSolve C (x • gen) r ≠ x) := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h2 h1
  have hsum :
      (Finset.univ.filter fun r : ZMod n => shiftedSolve C (x • gen) r = x).card +
        (Finset.univ.filter fun r : ZMod n => shiftedSolve C (x • gen) r ≠ x).card = n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, ZMod.card]
  rw [shiftedSolve_success_card_invariant] at hsum
  omega

/-- **Exact `k`-Shift Amplification Count:**
Across all `n ^ k` tuples of `k` shifts `rs : Fin k → ZMod n`, the exact number of tuples for
which *every* shifted query fails on a fixed target key `x : ZMod n` is
`(n - secpSuccessCount C) ^ k`. -/
theorem secp256k1_independent_amplification (C : BoolCircuit 513 256) (k : ℕ) (x : ZMod n) :
    (Finset.univ.filter fun rs : Fin k → ZMod n =>
      ∀ i : Fin k, shiftedSolve C (x • gen) (rs i) ≠ x).card =
      (n - secpSuccessCount C) ^ k := by
  let failSet : Finset (ZMod n) :=
    Finset.univ.filter fun r : ZMod n => shiftedSolve C (x • gen) r ≠ x
  have hset : (Finset.univ.filter fun rs : Fin k → ZMod n =>
      ∀ i : Fin k, shiftedSolve C (x • gen) (rs i) ≠ x) =
      Fintype.piFinset (fun _ : Fin k => failSet) := by
    ext rs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, failSet]
  rw [hset, Fintype.card_piFinset]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [shiftedSolve_fail_card]

/-- **Exponential Error Decay for `1/2`-Accurate Solvers:**
If `C` solves `secp256k1` with probability `≥ 1/2`, then `k` independent random shifts fail on
any fixed target `x : ZMod n` with probability at most `1 / 2 ^ k`. -/
theorem secp256k1_half_amplification (C : BoolCircuit 513 256)
    (hC : SolvesSecpWithProb C 1 2) (k : ℕ) (x : ZMod n) :
    2 ^ k * (Finset.univ.filter fun rs : Fin k → ZMod n =>
      ∀ i : Fin k, shiftedSolve C (x • gen) (rs i) ≠ x).card ≤ n ^ k := by
  rw [secp256k1_independent_amplification]
  have h2fail : 2 * (n - secpSuccessCount C) ≤ n := by
    unfold SolvesSecpWithProb at hC
    have hle : secpSuccessCount C ≤ n := by
      unfold secpSuccessCount
      calc (secpSuccessSet C).card ≤ (Finset.univ : Finset (ZMod n)).card := Finset.card_le_univ _
        _ = n := by rw [Finset.card_univ, ZMod.card]
    omega
  calc 2 ^ k * (n - secpSuccessCount C) ^ k
      = (2 * (n - secpSuccessCount C)) ^ k := (mul_pow 2 _ k).symm
    _ ≤ n ^ k := Nat.pow_le_pow_left h2fail k

/-! ## 3. Adleman's Non-Uniform Derandomization on `secp256k1` -/

/-- **General Adleman Derandomization on `secp256k1`:**
Whenever `k` shifts drive the per-key failure count below `n ^ k / n` — i.e.,
`n * (n - secpSuccessCount C) ^ k < n ^ k` — there exists a **single deterministic tuple** of `k`
shifts `rs : Fin k → ZMod n` that recovers **every single scalar `x : ZMod n`** on Bitcoin's
`secp256k1` (`100%` exact worst-case coverage). -/
theorem secp256k1_adleman_of_threshold (C : BoolCircuit 513 256) (k : ℕ)
    (hthresh : n * (n - secpSuccessCount C) ^ k < n ^ k) :
    ∃ rs : Fin k → ZMod n, ∀ x : ZMod n, ∃ i : Fin k, shiftedSolve C (x • gen) (rs i) = x := by
  let badAt : ZMod n → Finset (Fin k → ZMod n) := fun x =>
    Finset.univ.filter fun rs : Fin k → ZMod n =>
      ∀ i : Fin k, shiftedSolve C (x • gen) (rs i) ≠ x
  let allBad : Finset (Fin k → ZMod n) := Finset.univ.biUnion badAt
  have hallBad_lt : allBad.card < (Finset.univ : Finset (Fin k → ZMod n)).card := by
    calc allBad.card
        ≤ ∑ x : ZMod n, (badAt x).card := Finset.card_biUnion_le
      _ = ∑ _x : ZMod n, (n - secpSuccessCount C) ^ k :=
          Finset.sum_congr rfl fun x _ => secp256k1_independent_amplification C k x
      _ = n * (n - secpSuccessCount C) ^ k := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_id]
      _ < n ^ k := hthresh
      _ = (Finset.univ : Finset (Fin k → ZMod n)).card := by
          rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hne : (Finset.univ \ allBad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset (Fin k → ZMod n)) ⊆ allBad :=
      Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨rs, hrs⟩ := hne
  rw [Finset.mem_sdiff] at hrs
  refine ⟨rs, fun x => ?_⟩
  by_contra hnone
  push Not at hnone
  apply hrs.2
  rw [Finset.mem_biUnion]
  exact ⟨x, Finset.mem_univ x, by simp [badAt, hnone]⟩

/-- **Adleman's Theorem for Bitcoin's `secp256k1` (`k = 256` hardcoded shifts):**
Any circuit `C : BoolCircuit 513 256` cracking at least `1/2` of Bitcoin keys can be
derandomized with just **256 hardcoded shifts** `rs : Fin 256 → ZMod n` so that for **every
single one of the `n` keys on `secp256k1`**, at least one of the 256 shifted queries returns
the exact private key `x` (verifiable via `x̂ • G = Q`). -/
theorem secp256k1_adleman_derandomization (C : BoolCircuit 513 256)
    (hC : SolvesSecpWithProb C 1 2) :
    ∃ rs : Fin 256 → ZMod n, ∀ x : ZMod n, ∃ i : Fin 256, shiftedSolve C (x • gen) (rs i) = x := by
  apply secp256k1_adleman_of_threshold C 256
  have h2fail : 2 * (n - secpSuccessCount C) ≤ n := by
    unfold SolvesSecpWithProb at hC
    have hle : secpSuccessCount C ≤ n := by
      unfold secpSuccessCount
      calc (secpSuccessSet C).card ≤ (Finset.univ : Finset (ZMod n)).card := Finset.card_le_univ _
        _ = n := by rw [Finset.card_univ, ZMod.card]
    omega
  have hpow : 2 ^ 256 * (n - secpSuccessCount C) ^ 256 ≤ n ^ 256 := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left h2fail 256
  have hn_lt : n < 2 ^ 256 := Secp256k1.n_bit_bounds.2
  have hn_pow_pos : 0 < n ^ 256 := Nat.pow_pos Secp256k1.n_prime.pos
  have hstrict : 2 ^ 256 * (n * (n - secpSuccessCount C) ^ 256) < 2 ^ 256 * n ^ 256 := by
    calc 2 ^ 256 * (n * (n - secpSuccessCount C) ^ 256)
        = n * (2 ^ 256 * (n - secpSuccessCount C) ^ 256) := by ring
      _ ≤ n * n ^ 256 := Nat.mul_le_mul_left n hpow
      _ < 2 ^ 256 * n ^ 256 := Nat.mul_lt_mul_of_pos_right hn_lt hn_pow_pos
  exact Nat.lt_of_mul_lt_mul_left hstrict

end RhoFloor.RandomSelfRed
