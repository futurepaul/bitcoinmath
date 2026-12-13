# `razborov-smolensky-ac0p`: Quantitative Razborov–Smolensky Lower Bounds for $\mathsf{AC}^0[p]$ Circuits and Constant-Depth Arithmetic Separations

> **Lean Toolchain:** `leanprover/lean4:v4.36.0` · **Mathlib4:** `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
> **Verification Standard:** Self-contained Lean 4 (`module`) package prepared for Palomar submission pending a public commit pin (`Challenge.lean`, `Solution.lean`, `Audit.lean`, `comparator.json`, `formalization.yaml`). Zero `sorry` outside `Challenge.lean`, zero custom `axiom`, zero `native_decide`; all 12 headline theorems depend strictly on `[propext, Classical.choice, Quot.sound]` and pass both `Audit.lean` and `lake comparator` (`nanoda_bin` + Lean default kernel).
> **Author & Methodology Disclosure:** Authored by Paul Miller with AI assistance and mechanically verified in the Lean 4 kernel. Prior to external peer review, results are presented as *proved and verified here* rather than claimed as peer-reviewed priority results.

---

## Abstract

This standalone, pure-Mathlib4 Lean 4 formalization proves the classical **Razborov–Smolensky algebraic lower bounds** for constant-depth Boolean circuits augmented with modular counting gates ($\mathsf{AC}^0[p]$), together with explicit constant-depth upper bounds and unconditional superpolynomial separations for elementary bit-level arithmetic functions.

In plain mathematical terms, the package establishes three interconnected groups of results:
1. **Quantitative Exponential Lower Bounds for Parity over Odd-Prime $\mathsf{AC}^0[p]$ (Formulas and Arbitrary-Fan-Out DAGs):** For every odd prime $p$, integer parameters $\ell \ge 1$, $n \ge 1$, and any depth-$d$ $\mathsf{AC}^0[p]$ formula (`AC0pCircuit p n`) or arbitrary-fan-out circuit (`AC0pDAG p n`) computing `parityFn n`, whenever $16\,(((p - 1)\,\ell)^d)^2 \le n$ the circuit must satisfy $p^\ell \le 8\,|C|$ (`ac0p_parity_exponential_lower_bound`, `ac0pDAG_parity_exponential_lower_bound`). For every fixed depth $d$ and exponent $k$, this yields superpolynomial formula lower bounds $n^k < |C|$ for all sufficiently large $n$ (`parity_not_in_ac0p`).
2. **$\mathrm{MOD}_3$ and Majority Lower Bounds over $\mathsf{AC}^0[2]$:** Lifting probabilistic approximating polynomials over $\mathbb{F}_2$ to the four-element extension field $\mathbb{F}_4$ with third roots of unity proves $2^\ell \le 16\,|C|$ for every `AC0pCircuit 2 (n + 1)` computing `mod3Fn (n + 1)` whenever $16\,(\ell^d)^2 \le n$ (`ac0_2_mod3_exponential_lower_bound`). Reducing $\mathrm{MOD}_3$ to Majority with depth overhead $+2$ yields the corresponding exponential bound for `majFn m` (`ac0_2_maj_exponential_lower_bound`) and superpolynomial separations $\mathrm{MOD}_3, \mathrm{MAJ} \notin \mathsf{AC}^0[2]$ for fixed-depth formulas (`mod3_not_in_ac0_2`, `maj_not_in_ac0_2`).
3. **Complete Constant-Depth Arithmetic Classification (Carryless Multiplication, Integer Addition, Integer Multiplication):**
   - **Carryless ($\mathbb{F}_2[X]$) polynomial multiplication (`mulFnBit`):** Every output bit is computed by an explicit depth-$\le 2$, size-$\le n + 1$ $\mathsf{AC}^0[2]$ circuit (`mul_n_in_ac0_2`), while Parity reduces to the middle bit $k = n - 1$ (fixing the second operand to all ones), which transfers the parity lower bound to prove superpolynomial size in $\mathsf{AC}^0[p]$ for every odd prime $p$ (`mul_n_not_in_ac0p`).
   - **Binary integer addition (`intAddFnBit`):** Every output bit $k \le n$ is computed by an explicit carry-lookahead $\mathsf{AC}^0$ circuit (`intAddAC0Circuit`) of depth $\le 5$ and size $\le 16(n + 1)^2$ (`intAdd_in_ac0`).
   - **Binary integer multiplication (`intMulFnBit`):** Via a block-spaced population-count restriction recovering Parity (low bit) and Majority (high bit), for every fixed depth $d$ and exponent $k$ and **for each circuit class** ($\mathsf{AC}^0[p]$ for odd prime $p$, and $\mathsf{AC}^0[2]$), at every sufficiently large width $N$ there is an output bit `< 2 * N` requiring size $> N^k$ (`intMul_not_in_ac0p`, `intMul_not_in_ac0_2`; the two proofs use distinct bit indices `(m - 1) * t` and `m * t - 1`).

---

## Challenge Provenance & Prior Literature Attribution

| Paper | Contribution Credited | Role in `razborov-smolensky-ac0p` |
|---|---|---|
| Alexander A. Razborov (*Mathematical Notes* 41(4), 1987) | Probabilistic low-degree polynomial approximation over $\mathbb{F}_2$ proving $\mathrm{MAJ} \notin \mathsf{AC}^0[2]$ | Adapted directly for $\mathsf{AC}^0[2]$ approximation and Majority reduction |
| Roman Smolensky (*STOC* 1987, pp. 77–82) | Algebraic degree/rank lower bounds over $\mathbb{F}_p$ proving $\mathrm{MOD}_q \notin \mathsf{AC}^0[p]$ for distinct primes $p \ne q$ and $\mathrm{MAJ} \notin \mathsf{AC}^0[p]$ | Adapted directly with exact finite double-counting and explicit constants (`ac0p_parity_exponential_lower_bound`, `ac0pDAG_parity_exponential_lower_bound`, `ac0_2_mod3_exponential_lower_bound`, `ac0_2_maj_exponential_lower_bound`) |
| Classical constant-depth arithmetic folklore (Chandra–Stockmeyer–Vishkin 1984 / carry-lookahead addition) | $\mathrm{ADD} \in \mathsf{AC}^0$, carryless $\mathrm{MUL} \in \mathsf{AC}^0[2]$, and integer $\mathrm{MUL} \notin \mathsf{AC}^0[p]$ via Parity/Majority reductions | Formalized explicitly with concrete circuits (`intAdd_in_ac0`, `mul_n_in_ac0_2`) and unconditional lower bounds (`mul_n_not_in_ac0p`, `intMul_not_in_ac0p`, `intMul_not_in_ac0_2`) |

### Scope Disclosure (Page 1)

* **Formulas (`AC0pCircuit`) vs. Shared-Gate DAGs (`AC0pDAG`):** Both models are formalized in `Challenge.lean`. The quantitative exponential parity bound is proved for **both** formulas (`ac0p_parity_exponential_lower_bound`) and arbitrary-fan-out DAGs (`ac0pDAG_parity_exponential_lower_bound`), with each shared gate charged once in the union bound. The remaining headline lower bounds (`parity_not_in_ac0p`, `ac0_2_mod3_exponential_lower_bound`, `mod3_not_in_ac0_2`, `ac0_2_maj_exponential_lower_bound`, `maj_not_in_ac0_2`, `mul_n_not_in_ac0p`, `intMul_not_in_ac0p`, `intMul_not_in_ac0_2`) are stated for tree-structured unbounded fan-in formulas (`AC0pCircuit`).
* **Depth & Size Conventions:** `AC0pCircuit.size` counts every non-leaf gate including unary `not` (`not` adds `+1` to size and `+0` to depth); `or`, `and`, and `modq` each add `+1` to both size and depth. `AC0pDAG.size` equals `C.numGates`. `modqBool q bs` returns `true` iff `(bs.count true) % q ≠ 0`.
* **Per-Bit Arithmetic Statements:** `intAdd_in_ac0`, `mul_n_in_ac0_2`, `intMul_not_in_ac0p`, and `intMul_not_in_ac0_2` are stated for single output bits (`k ≤ n` for addition, arbitrary `k` for carryless multiplication, `k = n - 1` for carryless lower bound, and an existentially chosen `bit < 2 * N` for integer multiplication).

For the full mathematical exposition and theorem index, see [`PROOF.md`](./PROOF.md).

---

## Headline Theorems (in `Challenge.lean` and `Solution.lean`)

All 12 headline theorems are declared in [`Challenge.lean`](./Challenge.lean) and proved without `sorry` in [`Solution.lean`](./Solution.lean) inside `namespace RazborovSmolenskyAC0p`:

```lean
-- 1–3. Quantitative & Asymptotic Parity Lower Bounds over Odd-Prime AC^0[p]
theorem ac0p_parity_exponential_lower_bound (p ℓ : ℕ) [Fact p.Prime] (hp_odd : p ≠ 2)
    (hℓ : 1 ≤ ℓ) {n : ℕ} (hn : 1 ≤ n) (C : AC0pCircuit p n)
    (hcomp : ∀ x : Fin n → Bool, C.eval x = parityFn n x)
    (hcond : 16 * (((p - 1) * ℓ) ^ C.depth) ^ 2 ≤ n) :
    p ^ ℓ ≤ 8 * C.size

theorem ac0pDAG_parity_exponential_lower_bound (p ℓ : ℕ) [Fact p.Prime] (hp_odd : p ≠ 2)
    (hℓ : 1 ≤ ℓ) {n : ℕ} (hn : 1 ≤ n) (C : AC0pDAG p n)
    (hcomp : ∀ x : Fin n → Bool, C.eval x = parityFn n x)
    (hcond : 16 * (((p - 1) * ℓ) ^ C.depth) ^ 2 ≤ n) :
    p ^ ℓ ≤ 8 * C.size

theorem parity_not_in_ac0p (p : ℕ) [Fact p.Prime] (hp_odd : p ≠ 2) (d k : ℕ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ C : AC0pCircuit p n, C.depth ≤ d →
      (∀ x : Fin n → Bool, C.eval x = parityFn n x) → n ^ k < C.size

-- 4–7. MOD_3 and Majority Lower Bounds over AC^0[2]
theorem ac0_2_mod3_exponential_lower_bound (ℓ : ℕ) (hℓ : 1 ≤ ℓ) {n : ℕ} (hn : 1 ≤ n)
    (C : AC0pCircuit 2 (n + 1)) (hcomp : ∀ x : Fin (n + 1) → Bool, C.eval x = mod3Fn (n + 1) x)
    (hcond : 16 * (ℓ ^ C.depth) ^ 2 ≤ n) :
    2 ^ ℓ ≤ 16 * C.size

theorem mod3_not_in_ac0_2 (d k : ℕ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ C : AC0pCircuit 2 n, C.depth ≤ d →
      (∀ x : Fin n → Bool, C.eval x = mod3Fn n x) → n ^ k < C.size

theorem ac0_2_maj_exponential_lower_bound (ℓ : ℕ) (hℓ : 1 ≤ ℓ) {m n : ℕ}
    (hn : 1 ≤ n) (hm : 2 * (n + 1) ≤ m) (C : AC0pCircuit 2 m)
    (hcomp : ∀ y : Fin m → Bool, C.eval y = majFn m y)
    (hcond : 16 * (ℓ ^ (C.depth + 2)) ^ 2 ≤ n) :
    2 ^ ℓ ≤ 16 * (2 + ((n + 1) / 3 + 1) * (2 * C.size + 2))

theorem maj_not_in_ac0_2 (d k : ℕ) :
    ∃ M₀ : ℕ, ∀ m ≥ M₀, ∀ C : AC0pCircuit 2 m, C.depth ≤ d →
      (∀ y : Fin m → Bool, C.eval y = majFn m y) → m ^ k < C.size

-- 8–12. Carryless Multiplication, Binary Addition, and Integer Multiplication
theorem mul_n_not_in_ac0p (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (d k : ℕ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ C : AC0pCircuit p (n + n), C.depth ≤ d →
      (∀ z : Fin (n + n) → Bool, C.eval z = mulFnBit n (n - 1) z) → n ^ k < C.size

theorem mul_n_in_ac0_2 (n k : ℕ) :
    (∀ z : Fin (n + n) → Bool, (mulBitAC02Circuit n k).eval z = mulFnBit n k z) ∧
    (mulBitAC02Circuit n k).depth ≤ 2 ∧
    (mulBitAC02Circuit n k).size ≤ n + 1

theorem intAdd_in_ac0 (n k : ℕ) (hk : k ≤ n) :
    (∀ z : Fin (n + n) → Bool, (intAddAC0Circuit n k).eval z = intAddFnBit n k z) ∧
    (intAddAC0Circuit n k).depth ≤ 5 ∧
    (intAddAC0Circuit n k).size ≤ 16 * (n + 1) ^ 2

theorem intMul_not_in_ac0p (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (d k : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ bit < 2 * N, ∀ C : AC0pCircuit p (N + N), C.depth ≤ d →
      (∀ z : Fin (N + N) → Bool, C.eval z = intMulFnBit N bit z) → N ^ k < C.size

theorem intMul_not_in_ac0_2 (d k : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ bit < 2 * N, ∀ C : AC0pCircuit 2 (N + N), C.depth ≤ d →
      (∀ z : Fin (N + N) → Bool, C.eval z = intMulFnBit N bit z) → N ^ k < C.size
```

---

## Package Layout

| File | Lines | Role |
|---|---:|---|
| [`Challenge.lean`](./Challenge.lean) | 261 | Pure-Mathlib4 statement interface (46 shared declarations and 12 `sorry`-stubbed headline theorems) |
| [`Solution.lean`](./Solution.lean) | 3 | Comparator solution root re-exporting `RazborovSmolenskyAC0p` |
| [`Audit.lean`](./Audit.lean) | 127 | `#print axioms` audit and programmatic `Challenge` vs. `Solution` declaration and foundation check |
| [`RazborovSmolenskyAC0p.lean`](./RazborovSmolenskyAC0p.lean) | 3 | Library root |
| [`RazborovSmolenskyAC0p/CircuitModels.lean`](./RazborovSmolenskyAC0p/CircuitModels.lean) | 566 | `AC0pCircuit`, `AC0Circuit`, `AC0pDAG`, and target Boolean functions |
| [`RazborovSmolenskyAC0p/PolynomialApproximation.lean`](./RazborovSmolenskyAC0p/PolynomialApproximation.lean) | 1,541 | Probabilistic low-degree polynomial approximation over $\mathbb{F}_p$ for formulas and DAGs, plus $\mathbb{F}_2 \to \mathbb{F}_4$ coefficient lifting |
| [`RazborovSmolenskyAC0p/SmolenskyRank.lean`](./RazborovSmolenskyAC0p/SmolenskyRank.lean) | 1,106 | Smolensky rank/interpolation bounds and central binomial tail estimates |
| [`RazborovSmolenskyAC0p/BooleanLowerBounds.lean`](./RazborovSmolenskyAC0p/BooleanLowerBounds.lean) | 1,286 | Quantitative and superpolynomial lower bounds for Parity, $\mathrm{MOD}_3$, and Majority |
| [`RazborovSmolenskyAC0p/Arithmetic.lean`](./RazborovSmolenskyAC0p/Arithmetic.lean) | 1,066 | Explicit $\mathsf{AC}^0$ adder, $\mathsf{AC}^0[2]$ carryless multiplier, and integer multiplication lower bounds |
| [`comparator.json`](./comparator.json) | — | `lake comparator` specification (`enable_nanoda: true`) |
| [`formalization.yaml`](./formalization.yaml) | — | `formalization.yaml` v0.4 metadata manifest |
| [`PROOF.md`](./PROOF.md) | — | Mathematical proof guide and theorem index |
| [`LICENSE`](./LICENSE) | — | Apache License, Version 2.0 |

---

## Building and Verifying

Requirements: Lean 4 `v4.36.0` ([`lean-toolchain`](./lean-toolchain)) and Mathlib4 `v4.36.0` ([`lake-manifest.json`](./lake-manifest.json)).

```bash
# 1. Fetch Mathlib4 cache (optional)
lake exe cache get

# 2. Build Challenge, library/Solution with --wfail, and Audit
lake build Challenge && lake build --wfail RazborovSmolenskyAC0p Solution Audit

# 3. Run Lean 4's Comparator (with Nanoda independent kernel check)
export PATH="$(dirname "$(elan which lean)"):$PATH"
lake comparator
# On hosts without bubblewrap (`bwrap`):
lake comparator --inadvisably-no-sandbox
```

## License

Licensed under the Apache License, Version 2.0 (see [`LICENSE`](./LICENSE)).
