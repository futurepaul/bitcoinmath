# `elliptic-weil-unconditional`: Elementary Unconditional Sharp Weil Exponential-Sum Bounds on Smooth Elliptic Curves, Bitcoin's `secp256k1`, and `NIST P-521`

> **Lean Toolchain:** `leanprover/lean4:v4.36.0` · **Mathlib4:** `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
> **Verification Standard:** Self-contained, pure-Mathlib4 Lean 4 (`module`) package (`Challenge.lean`, `Solution.lean`, `Audit.lean`, `comparator.json`, `formalization.yaml`). Every `.lean` source file is strictly under `6,000` physical lines (Palomar `< 10,000`-line/file cap). Zero `sorry` outside `Challenge.lean` (`0` in definitions/instances), zero `admit`, zero custom `axiom`, zero `native_decide`, zero `unsafe`, zero `maxHeartbeats`; all 8 headline theorems pass `Audit.lean` with foundations strictly within `[propext, Classical.choice, Quot.sound]`.
> **Attribution:** Elementary Weil–Bombieri formalization authored by Paul Miller with AI assistance; Goldwasser–Kilian ECPP verifier (`EllipticWeil/ECPP.lean`) and 27-step unconditional `NIST P-521` group-order primality certificate (`EllipticWeil/P521.lean`) contributed by Ben Carman.

---

## Abstract

This standalone Lean 4 package provides a **100% unconditional, elementary, zero-étale-cohomology formalization** of the classical **Weil–Bombieri sharp additive exponential-sum upper bounds** ($D = 2g - 1 + m_\infty \in \{3, 4\}$; cf. Bombieri 1966, Bombieri 1973) along smooth short Weierstrass elliptic curves $E : y^2 = x^3 + ax + b$ over prime fields $\mathbb{F}_p$ ($p \ge 5$), together with unconditional concrete specializations to cofactor-1 prime-order curves, NIST-type $a = -3$ curves, **Bitcoin's literal `secp256k1`**, and **literal `NIST P-521` (`secp521r1`, $p = 2^{521} - 1$)**.

Specifically, for every prime $p \ge 5$, every smooth curve $E : y^2 = x^3 + ax + b$ over $\mathbb{F}_p$ ($\Delta = -16(4a^3 + 27b^2) \ne 0$), and every nontrivial $(\xi, \eta) \in \mathbb{F}_p^2 \setminus \{(0, 0)\}$, writing
$$S_m(\xi, \eta) = \sum_{(x, y) \in E_{\mathrm{aff}}(\mathbb{F}_{p^m})} \psi_p\!\left(\mathrm{Tr}_{\mathbb{F}_{p^m}/\mathbb{F}_p}(\xi x + \eta y)\right), \qquad \psi_p(t) = e^{2\pi i t / p},$$
the package proves unconditionally inside the Lean 4 kernel:

1. **General Smooth Elliptic Curves ($\eta \ne 0$, all $m \ge 1$ & $m = 1$):**
   `elliptic_expSum_sharp_weil_eta_ne_zero` — $\|S_m(\xi, \eta)\| \le 4 p^{m/2}$ for all $m \ge 1$ and $\|S_1(\xi, \eta)\| \le 4\sqrt{p}$.
2. **General Smooth Elliptic Curves ($\eta = 0, \xi \ne 0$, all $m \ge 1$ & $m = 1$):**
   `elliptic_expSum_sharp_weil_eta_eq_zero` — $\|S_m(\xi, 0)\| \le 3 p^{m/2}$ for all $m \ge 1$ and $\|S_1(\xi, 0)\| \le 3\sqrt{p}$.
3. **Cofactor-1 Prime-Order Curves & NIST-Type $a = -3$ Curves:**
   `cofactor_one_expSum_sharp_weil` and `nist_type_a_neg3_expSum_sharp_weil` — for any smooth curve with generator $G \ne 0$ of prime order $n$ satisfying the explicit Hasse upper-margin inequalities $p + 1 \le 2n$ and $4p < (2n - (p + 1))^2$,
   $$\left\|\sum_{k \in (\mathbb{Z}/n\mathbb{Z}) \setminus \{0\}} \exp\!\left(\frac{2\pi i}{p}\bigl(\xi\, x(kG) + \eta\, y(kG)\bigr)\right)\right\| \le \begin{cases} 4\sqrt{p} & \text{if } \eta \ne 0, \\ 3\sqrt{p} & \text{if } \eta = 0,\; \xi \ne 0. \end{cases}$$
4. **Bitcoin's Literal `secp256k1` ($y^2 = x^3 + 7$, $p = 2^{256} - 2^{32} - 977$, Pocklington-certified prime $p, n$, verified Jacobian $n \cdot G = 0$):**
   `secp256k1_expSum_sharp_weil_eta_ne_zero`, `secp256k1_expSum_sharp_weil_eta_eq_zero`, and `secp256k1_expSum_sharp_weil`.
5. **Literal `NIST P-521` Capstone ($y^2 = x^3 - 3x + b_{521}$, Lucas–Lehmer Mersenne prime $p = 2^{521} - 1$, verified $a = -3$ Jacobian $n \cdot G = 0$, and Ben Carman's 27-step Goldwasser–Kilian ECPP proof of `Nat.Prime p521_n`):**
   `p521_expSum_sharp_weil`.

---

## Classical Attribution & Honest Scope Disclosure

* **Classical Mathematics Formalized:** The bounds $\|S_1(\xi, \eta)\| \le 4\sqrt{p}$ ($\eta \ne 0$) and $\|S_1(\xi, 0)\| \le 3\sqrt{p}$ ($\xi \ne 0$) are classical consequences of Weil–Bombieri (Bombieri 1966) with degree bound $D = 2g - 1 + m_\infty \in \{3, 4\}$ for genus-$1$ smooth short Weierstrass curves. The contribution of this package is a **100% elementary, self-contained Lean 4 formalization** whose divisor-factorization and $L$-polynomial proof bypasses étale cohomology, differentials, residues, and custom Dedekind-domain class-group constructions entirely — relying only on universal $a,b$-free $A/(f)$ matrix-trace formulas, elementary ideal factorization, a finite `PowerSeries ℂ` Euler product, and a unified Bombieri–Stepanov Artin–Schreier engine (while building on Mathlib's existing affine elliptic-curve group law, whose internal associativity/commutativity proof uses `toClass_injective`).
* **Upper Bounds vs. Exact Degree & Purity:** This package formalizes the $L$-polynomial degree upper bounds ($|R| \le 4$ for $\eta \ne 0$, $|R| \le 3$ for $\eta = 0, \xi \ne 0$) and root modulus upper bounds ($|\omega| \le \sqrt{p}$). Exact degree equality and root purity ($|\omega| = \sqrt{p}$) are not separately formalized.
* **Additive vs. Multiplicative/Lang Characters:** Every theorem applies to nontrivial **additive** coordinate characters $\psi_p(\xi x + \eta y)$ ($\alpha = 0$ slice). Nontrivial multiplicative/Lang twists $\chi(k)\psi_p(\xi x(kG) + \eta y(kG))$ ($\alpha \ne 0$) are outside package scope.
* **Explicit Hasse-Margin Hypotheses on `cofactor_one_expSum_sharp_weil`:** Prime order $n$ and cofactor $1$ alone do not automatically imply $p + 1 \le 2n$ for tiny primes (e.g., $y^2 = x^3 + 4$ over $\mathbb{F}_7$ is smooth of prime order $n = 3$ yet $p + 1 = 8 > 6 = 2n$). Accordingly, `cofactor_one_expSum_sharp_weil` and `nist_type_a_neg3_expSum_sharp_weil` state $p + 1 \le 2n$ and $4p < (2n - (p + 1))^2$ explicitly; for `secp256k1` and `NIST P-521`, both margins are discharged unconditionally in the kernel by `decide`.
* **Cryptographic Scope:** This package proves upper bounds on exponential sums (equidistribution / pseudorandomness guarantees) and curve parameter certificates; it establishes no attacks on deployed cryptography.

For the full proof architecture and theorem index, see [`PROOF.md`](./PROOF.md).

---

## Package Layout (All `.lean` Files `< 6,000` Lines)

| File | Lines | Role |
|---|---:|---|
| [`Challenge.lean`](./Challenge.lean) | 562 | Pure-Mathlib4 statement interface (exact copy of `EllipticWeil/Model.lean` with `0` `sorry` in definitions/model lemmas, plus `sorry` stubs for the 8 headline theorems) |
| [`Solution.lean`](./Solution.lean) | 191 | Proves all 8 headline theorems with `0` `sorry`, `0` warnings, and exact kernel signature match |
| [`Audit.lean`](./Audit.lean) | 121 | `#print axioms` + programmatic `Challenge` vs. `Solution` environment check (28 definitions/instances, 12 model theorems, 8 headline theorems, zero `sorryAx` in `Challenge` definitions) |
| [`EllipticWeil.lean`](./EllipticWeil.lean) | 9 | Library root module |
| [`EllipticWeil/Model.lean`](./EllipticWeil/Model.lean) | 467 | Shared definitions, Pocklington verifier, `secp256k1` & `NIST P-521` curve/basepoint definitions and field-prime proofs (`secp256k1_p_prime`, `p521_p_prime`) |
| [`EllipticWeil/WeilCharSumEngine.lean`](./EllipticWeil/WeilCharSumEngine.lean) | 5,102 | Elementary Stepanov–Weil character-sum engine (supplies Hasse's quadratic-character upper bound `norm_sum_quadraticChar_eval_le` for the cofactor-1 bijection) |
| [`EllipticWeil/Secp256k1.lean`](./EllipticWeil/Secp256k1.lean) | 417 | Kernel-verified Pocklington `secp256k1_n_prime` and verified zero-inversion Jacobian `secp256k1_n • secp256k1_G = 0` |
| [`EllipticWeil/ECPP.lean`](./EllipticWeil/ECPP.lean) | 820 | Self-contained Goldwasser–Kilian ECPP primality verifier (Ben Carman) |
| [`EllipticWeil/P521.lean`](./EllipticWeil/P521.lean) | 695 | Verified `a = -3` Jacobian `p521_n • p521_G = 0` and 27-step ECPP proof of `Nat.Prime p521_n` (Ben Carman) |
| [`EllipticWeil/BombieriFence2.lean`](./EllipticWeil/BombieriFence2.lean) | 4,396 | Bombieri (1973) arbitrary-genus engine, genus-1 `EllipticCoordRing`, unified `ArtinSchreierEllipticRing` (`m_∞ ∈ {2, 3}`), `PowerSeries` Bézout zero-counting, all-`m` additive Hilbert 90, and complete Fence 2 discharge |
| [`EllipticWeil/TraceWeilFence1.lean`](./EllipticWeil/TraceWeilFence1.lean) | 5,873 | Universal `a,b`-free `A/(f)` matrix-trace formulas (`quotTrace_X`, `quotTrace_Y`), elementary ideal factorization, Frobenius-descent bijection `divEquivParam`, `c_d = 0`, finite `PowerSeries ℂ` Euler product & Newton's identities, complete Fence 1 discharge, and cofactor-1 bijection |
| [`comparator.json`](./comparator.json) & [`formalization.yaml`](./formalization.yaml) | — | Comparator configuration (`enable_nanoda: true`) and Palomar v0.4 metadata |

---

## Building and Auditing

```sh
# 1. Fetch Mathlib4 cache (optional)
lake exe cache get

# 2. Build Challenge, Solution, and Audit (with --wfail on library, Solution, and Audit)
LEAN_NUM_THREADS=2 lake build Challenge
LEAN_NUM_THREADS=2 lake build --wfail EllipticWeil Solution Audit
```

Running `lake env lean Audit.lean` prints `[propext, Classical.choice, Quot.sound]` for all 8 headline theorems and finishes with:

```text
Audit OK: all 28 Challenge definitions/instances and 12 model theorems match Solution identically with zero sorryAx in Challenge definitions, all 8 headline theorems match Solution identically, and all audited Solution foundations lie strictly in {propext, Classical.choice, Quot.sound}.
```

## License

Licensed under the Apache License, Version 2.0 (see [`LICENSE`](./LICENSE)).
