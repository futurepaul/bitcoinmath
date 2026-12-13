# `crossing-width-free-fermion`: Crossing-Tensor Decomposition Width Lower Bounds, Frobenius Cancellation Walls, Recurrence Mode Density, and Unimodular Binomial Pairing

> **Lean Toolchain:** `leanprover/lean4:v4.36.0` · **Mathlib4:** `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
> **Verification Standard:** Self-contained Lean 4 (`module`) package prepared for Palomar submission pending a public commit pin (`Challenge.lean`, `Solution.lean`, `Audit.lean`, `comparator.json`, `formalization.yaml`). Zero `sorry` outside `Challenge.lean`, zero custom `axiom`, zero `native_decide`; all 13 headline theorems depend strictly on `[propext, Classical.choice, Quot.sound]` and pass both `Audit.lean` and `lake comparator` (`nanoda_bin` + Lean default kernel).
> **Author & Methodology Disclosure:** Authored by Paul Miller with AI assistance and mechanically verified in the Lean 4 kernel. Prior to external peer review, results are presented as *proved and verified here* rather than claimed as peer-reviewed priority results.
> **Prior Art & Status Note:** The crossing-width bounds here ($N \le r + c$, $N = 3 \implies 4 \le r + c$, and finite-size rate floor $1/2$) are superseded by Xuyang Peng's $2N - 2$ bound ([Hexagon 2611.01470v1](https://hexagonmath.org/pdf/2611.01470v1)) and OpenAI's November 24, 2026 Corollary 6.2 asymptotic exponent $\sqrt{2}$ (and December 11, 2026 Theorem 8.3). This verified package is retained in `mathadjacent` for archival completeness and for its reusable Lean-verified Frobenius cancellation energy floor and auxiliary algebraic lemmas.

---

## Abstract

This standalone, pure-Mathlib4 Lean 4 formalization studies bilinear **row-vs.-column flattening decompositions** of the $N$-alphabet 4-index crossing (swap) tensor $X(x, y, u, v) = \mathbf{1}[x = v \wedge y = u]$, together with Frobenius-norm cancellation barriers over $\mathbb{R}$, linear-recurrence nonzero-mode density and weighted subset-sum counting floors, a unimodular integer alternating Vandermonde identity contrasted with modular factorial vanishing, the characteristic-2 nilpotence of the 1-bit swap difference matrix, and exact rational brackets comparing four explicit closed-form rate constants (one radical and three logarithmic).

In plain mathematical terms, the package proves four groups of statements:
1. **Field-Independent Crossing Decomposition Width Bounds:**
   - Over *every* field $K$ and every $N > 0$, if a nonzero scalar multiple $d \cdot X = R + C$ splits into a tensor $R$ whose row flattening (`rowFlat R`) factors through dimension $r$ (`HasFactorRank (rowFlat R) r`, i.e., $\mathrm{rank}(\mathrm{rowFlat}\,R) \le r$) and a tensor $C$ whose column flattening (`colFlat C`) factors through dimension $c$, then $N \le r + c$ (`crossing_hwy_width_lower_bound`).
   - At $N = 3$, this improves strictly to $4 \le r + c$ over every field $K$ (`crossing_width_exact_N3_gt_3`), via a rank-$\ge 3$ lower bound on the $9 \times 9$ swap flattening perturbed by a tensor of factor rank $\le 1$ in the complementary flattening.
   - Taking base-2 logarithms of the finite-size rank-product inequality $(2^\lambda)^2 \le P^2 M$ yields the explicit finite-size rate floor $\frac{1}{2} - \frac{\log_2 P}{2\lambda} \le \frac{\log_2 M}{4\lambda}$ (`crossing_decomp_rate_floor_half`).
2. **Real Frobenius Cancellation Energy Floor & Orthogonal / Nonnegative Bounds (Full Exponent Requires $P = N^{o(1)}$):**
   - For any real $P$-piece decomposition $\sum_{i=1}^P A_i = X$ with flattening factor ranks satisfying $r_i c_i \le M$, Gram–Schmidt orthonormalization and Parseval's inequality prove the quantitative cancellation-energy floor $N^8 \le P^2 M \bigl(\sum_i \|A_i\|_F^2\bigr)^2$ (`crossing_frobenius_cancellation_energy_floor`).
   - Whenever either total Frobenius energy obeys $\sum_i \|A_i\|_F^2 \le N^2$ (`crossing_orthogonal_wall_rho_one`) or every summand is entrywise nonnegative (`crossing_nonnegative_wall_rho_one`), the bound sharpens to $N^4 \le P^2 M$ (for $P > 0$, $M \ge N^4 / P^2$, forcing full rank-product exponent only when $P = N^{o(1)}$; note that splitting $X$ into its $N^2$ unit coordinate tensors attains equality with $P = N^2$ and $M = 1$).
3. **Recurrence Mode Density, Weighted Subset Counting, Unimodular Binomial Pairing, and Characteristic-2 Nilpotence:**
   - Any sequence $c : \mathbb{N} \to R$ over a ring satisfying an order-$d$ linear recurrence for $n \ge N_0$ with infinitely many nonzero entries has at least $k$ nonzero terms in $[N_0, N_0 + kd)$ (`rational_locality_mode_density_lower_bound`).
   - Any weight vector $w : \mathrm{Fin}\,m \to \mathbb{N}$ with $w_j \le d(j + 1)$ admits all $2^m$ subsets at or below the inclusive cutoff $d \cdot m(m+1)/2$ (`strict_partition_sqrt_entropy_floor`).
   - Over $\mathbb{Z}$, $\sum_{j=0}^n (-1)^{n+j}\binom{n}{j}\binom{k+j}{j} = \binom{k}{n}$ (`free_fermion_unimodular_vandermonde`, hence reducing intact to every characteristic), whereas $(h! : \mathrm{ZMod}\,p) = 0$ for all $1 \le p \le h$ (`anthropic_boson_vanishes_mod_p`).
   - The $4 \times 4$ 1-bit swap-minus-identity matrix $D = \text{swap1BitDiff}\,K$ satisfies $D^2 = (-2) \cdot D$ over every field $K$, so $D^2 = 0 \iff 2 = 0$ in $K$ (`swap_1bit_nilpotent_iff_char2`).
4. **Exact Real-Analytic Rate Constant Hierarchy:**
   - Certifies strict rational brackets separating the four explicit closed-form constants $\rho_{\mathrm{Fock}} = 1/\sqrt{2} \in (\frac{1}{2}, \frac{18}{25})$, $\rho_{\mathbb{F}_2} = \frac{1}{4}\log_2(256/27) \in (\frac{4}{5}, \frac{13}{16})$, $\rho_{\mathbb{Z}} = \frac{1}{4}\log_2 12 \in (\frac{179}{200}, \frac{9}{10})$, and $\rho_{\mathrm{Oct7}} = \frac{\log_2(142129/125)}{4\log_2 7} \in (\frac{9}{10}, \frac{181}{200}) \subset (-\infty, \frac{11}{12})$, together with $\sqrt{2} < 1.42 < 1.62$ (`octonion_N7_char3_chernoff_rate_bound`, `crossing_rate_complete_hierarchy`).

---

## Challenge Provenance & Scope Disclosure (Page 1)

This package is an original standalone Lean 4 formalization authored by Paul Miller with AI assistance (see [`PROOF.md`](./PROOF.md) for the mathematical guide). To avoid any overclaiming, we explicitly distinguish the substantive structural theorems from the standalone algebraic/arithmetic lemmas exported in `Challenge.lean`:

* **Substantive Linear-Algebraic & Analytic Theorems:** `crossing_hwy_width_lower_bound`, `crossing_width_exact_N3_gt_3`, `crossing_frobenius_cancellation_energy_floor`, `crossing_orthogonal_wall_rho_one`, `crossing_nonnegative_wall_rho_one`, `rational_locality_mode_density_lower_bound`, `free_fermion_unimodular_vandermonde`, and `swap_1bit_nilpotent_iff_char2` are complete, self-contained structural theorems proved from first principles.
* **Standalone Arithmetic / Numerical Corollary Statements:**
  - `crossing_decomp_rate_floor_half` takes `(2^lam)^2 ≤ P^2 * M` directly as a hypothesis and proves the base-2 logarithmic rearrangement (the underlying `N^2 ≤ P^2 * M` crossing-decomposition inequality is proved in `CrossingWidthFreeFermion/Proofs.lean`).
  - `strict_partition_sqrt_entropy_floor` and `anthropic_boson_vanishes_mod_p` are elementary finite-combinatorics / modular-factorial lemmas used as building blocks in the wider analysis; they do not formalize a physical Fock-space or thermodynamic entropy model.
  - `octonion_N7_char3_chernoff_rate_bound` and `crossing_rate_complete_hierarchy` certify exact real-analytic inequalities among the four explicitly defined logarithmic/radical expressions; the operational interpretations of those four constants as tensor-network or crossing-decomposition rates are discussed externally and are not formalized as a unified asymptotic coding theorem in `Challenge.lean`.

---

## Headline Theorems (in `Challenge.lean` and `Solution.lean`)

All 13 headline theorems are declared in [`Challenge.lean`](./Challenge.lean) and proved without `sorry` in [`Solution.lean`](./Solution.lean) inside `namespace CrossingWidthFreeFermion`:

```lean
-- 1–3. Crossing Width & Finite-Size Rate Floor
theorem crossing_hwy_width_lower_bound {K : Type*} [Field K] {N r c : ℕ} (hN : 0 < N)
    {d : K} (hd : d ≠ 0)
    (R C : Fin N → Fin N → Fin N → Fin N → K)
    (hsum : ∀ x y u v, R x y u v + C x y u v = d * crossingTensor K N x y u v)
    (hR : HasFactorRank (rowFlat R) r)
    (hC : HasFactorRank (colFlat C) c) :
    N ≤ r + c

theorem crossing_decomp_rate_floor_half (lam P M : ℕ) (hlam : 1 ≤ lam) (hP : 1 ≤ P) (hM : 1 ≤ M)
    (hbound : (2 ^ lam) ^ 2 ≤ P ^ 2 * M) :
    (1 / 2 : ℝ) - Real.logb 2 (P : ℝ) / (2 * (lam : ℝ)) ≤ Real.logb 2 (M : ℝ) / (4 * (lam : ℝ))

theorem crossing_width_exact_N3_gt_3 {K : Type*} [Field K] {r c : ℕ}
    (R C : Fin 3 → Fin 3 → Fin 3 → Fin 3 → K)
    (hsum : ∀ x y u v, R x y u v + C x y u v = crossingTensor K 3 x y u v)
    (hR : HasFactorRank (rowFlat R) r)
    (hC : HasFactorRank (colFlat C) c) :
    4 ≤ r + c

-- 4–6. Real Frobenius Cancellation Energy Floor & Orthogonal / Nonnegative Bounds (N⁴ ≤ P² M; full exponent requires P = N^{o(1)})
theorem crossing_orthogonal_wall_rho_one {N P M : ℕ}
    (A : Fin P → Fin N → Fin N → Fin N → Fin N → ℝ) (r c : Fin P → ℕ)
    (hsum : ∀ x y u v, (∑ i : Fin P, A i x y u v) = crossingTensor ℝ N x y u v)
    (hR : ∀ i, HasFactorRank (rowFlat (A i)) (r i))
    (hC : ∀ i, HasFactorRank (colFlat (A i)) (c i))
    (hprod : ∀ i, r i * c i ≤ M)
    (horth : (∑ i : Fin P, frobNormSq (A i)) ≤ (N : ℝ) ^ 2) :
    N ^ 4 ≤ P ^ 2 * M

theorem crossing_nonnegative_wall_rho_one {N P M : ℕ}
    (A : Fin P → Fin N → Fin N → Fin N → Fin N → ℝ) (r c : Fin P → ℕ)
    (hsum : ∀ x y u v, (∑ i : Fin P, A i x y u v) = crossingTensor ℝ N x y u v)
    (hnn : ∀ i x y u v, 0 ≤ A i x y u v)
    (hR : ∀ i, HasFactorRank (rowFlat (A i)) (r i))
    (hC : ∀ i, HasFactorRank (colFlat (A i)) (c i))
    (hprod : ∀ i, r i * c i ≤ M) :
    N ^ 4 ≤ P ^ 2 * M

theorem crossing_frobenius_cancellation_energy_floor {N P M : ℕ}
    (A : Fin P → Fin N → Fin N → Fin N → Fin N → ℝ) (r c : Fin P → ℕ)
    (hsum : ∀ x y u v, (∑ i : Fin P, A i x y u v) = crossingTensor ℝ N x y u v)
    (hR : ∀ i, HasFactorRank (rowFlat (A i)) (r i))
    (hC : ∀ i, HasFactorRank (colFlat (A i)) (c i))
    (hprod : ∀ i, r i * c i ≤ M) :
    (N : ℝ) ^ 8 ≤ (P : ℝ) ^ 2 * (M : ℝ) * (∑ i : Fin P, frobNormSq (A i)) ^ 2

-- 7–11. Recurrence Mode Density, Weighted Subsets, Binomial Pairing & Char-2 Swap Nilpotence
theorem rational_locality_mode_density_lower_bound {R : Type*} [Ring R]
    (d N₀ : ℕ) (_hd : 1 ≤ d) (α : Fin d → R) (c : ℕ → R)
    (hrec : ∀ n, N₀ ≤ n → c (n + d) = ∑ j : Fin d, α j * c (n + j.val))
    (hinf : ∀ M, ∃ m, M ≤ m ∧ c m ≠ 0) (k : ℕ) :
    k ≤ ((Finset.Ico N₀ (N₀ + k * d)).filter fun w => c w ≠ 0).card

theorem strict_partition_sqrt_entropy_floor (d m : ℕ) (w : Fin m → ℕ)
    (hw : ∀ j : Fin m, w j ≤ d * (j.val + 1)) :
    (Finset.univ.filter fun S : Finset (Fin m) =>
      (∑ j ∈ S, w j) ≤ d * (m * (m + 1) / 2)).card = 2 ^ m

theorem free_fermion_unimodular_vandermonde (n k : ℕ) :
    (∑ j ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ (n + j) * (n.choose j : ℤ) * ((k + j).choose j : ℤ)) = (k.choose n : ℤ)

theorem anthropic_boson_vanishes_mod_p (p h : ℕ) (hp : 1 ≤ p) (hle : p ≤ h) :
    (h.factorial : ZMod p) = 0

theorem swap_1bit_nilpotent_iff_char2 {K : Type*} [Field K] :
    swap1BitDiff K * swap1BitDiff K = (-2 : K) • swap1BitDiff K ∧
    (swap1BitDiff K * swap1BitDiff K = 0 ↔ (2 : K) = 0)

-- 12–13. Exact Real-Analytic Rate Constant Brackets
theorem octonion_N7_char3_chernoff_rate_bound :
    let ρOct7F3 : ℝ := Real.logb 2 ((142129 : ℝ) / 125) / (4 * Real.logb 2 7)
    (9 / 10 : ℝ) < ρOct7F3 ∧ ρOct7F3 < (181 / 200 : ℝ) ∧ ρOct7F3 < (11 / 12 : ℝ)

theorem crossing_rate_complete_hierarchy :
    let ρFock : ℝ := 1 / Real.sqrt 2
    let ρF2   : ℝ := Real.logb 2 ((256 : ℝ) / 27) / 4
    let ρZ    : ℝ := Real.logb 2 12 / 4
    let ρOct7 : ℝ := Real.logb 2 ((142129 : ℝ) / 125) / (4 * Real.logb 2 7)
    (1 / 2 : ℝ) < ρFock ∧ ρFock < (18 / 25 : ℝ) ∧
    (4 / 5 : ℝ) < ρF2 ∧ ρF2 < (13 / 16 : ℝ) ∧
    (179 / 200 : ℝ) < ρZ ∧ ρZ < (9 / 10 : ℝ) ∧
    (9 / 10 : ℝ) < ρOct7 ∧ ρOct7 < (181 / 200 : ℝ) ∧
    (181 / 200 : ℝ) < (11 / 12 : ℝ) ∧
    Real.sqrt 2 < (142 / 100 : ℝ) ∧ (142 / 100 : ℝ) < (162 / 100 : ℝ)
```

---

## Package Layout

| File | Lines | Role |
|---|---:|---|
| [`Challenge.lean`](./Challenge.lean) | 152 | Pure-Mathlib4 statement interface (7 shared definitions and 13 `sorry`-stubbed headline theorems) |
| [`Solution.lean`](./Solution.lean) | 3 | Comparator solution root re-exporting `CrossingWidthFreeFermion` |
| [`Audit.lean`](./Audit.lean) | 93 | `#print axioms` audit and programmatic `Challenge` vs. `Solution` declaration and foundation check |
| [`CrossingWidthFreeFermion.lean`](./CrossingWidthFreeFermion.lean) | 3 | Library root |
| [`CrossingWidthFreeFermion/Proofs.lean`](./CrossingWidthFreeFermion/Proofs.lean) | 1,742 | Complete proofs of all 13 headline theorems and supporting linear-algebra / Frobenius / analytic lemmas |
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
lake build Challenge && lake build --wfail CrossingWidthFreeFermion Solution Audit

# 3. Run Lean 4's Comparator (with Nanoda independent kernel check)
export PATH="$(dirname "$(elan which lean)"):$PATH"
lake comparator
# On hosts without bubblewrap (`bwrap`):
lake comparator --inadvisably-no-sandbox
```

## License

Licensed under the Apache License, Version 2.0 (see [`LICENSE`](./LICENSE)).
