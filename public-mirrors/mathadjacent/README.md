# `mathadjacent`: Companion Lean 4 Formalizations in Complexity Theory

> **Purpose of This Repository:** This public companion repository holds mechanically verified Lean 4 formalizations that are kept separate from the primary Palomar-targeted `math` repository — either because they use an older toolchain / non-`module` layout or local statement imports that would conflict with repository-wide Palomar checks, because they overlap with existing CSLib / classical formalizations, or because their main quantitative bounds have been superseded while preserving useful self-contained Lean proofs.
> **Methodology & Attribution Disclosure:** Authored by Paul Miller with AI assistance and mechanically verified in the Lean 4 kernel (`Audit.lean` and, where configured, `lake comparator` / Nanoda). Every package explicitly credits prior work on Page 1. Prior to external peer review, results are stated as *proved and verified here* rather than claimed as peer-reviewed priority results.

---

## Packages

| Package | Toolchain | Summary | Why It Lives in `mathadjacent` |
|---|---|---|---|
| [`algebraic-rigidity-and-ips/`](./algebraic-rigidity-and-ips/) | `v4.36.0` (`module`) | We formalize rigidity bounds for explicit binary matrices (including prime-sized Legendre circulants) and quadratic three-tensors alongside lower bounds for specified algebraic proof systems (`PC`, `Res(⊕)` width, `Res-Lin` / `Sem-Lin`, `IPS`). | `Challenge.lean` imports 9 project-local `Statements/` modules (not Palomar-eligible as packaged); Legendre circulant and 3-tensor rigidity merit separate comparison against Alman (Aug. 2026) and Peng–Wu (Dec. 2026). |
| [`b2-4n-floor/`](./b2-4n-floor/) | `v4.36.0` (`module`) | We formalize a $4n - 8d$ affine-disperser circuit lower bound over full $B_2$ (crediting Mishra–Santhanam `ECCC TR26-260`, CSLib Frontier's $4n - 9d$, and the Nov. 5, 2026 CircuitBreaker $4n - 8d$ submission), a computable Ben-Sasson–Kopparty bit-vector variant, and exact rational Farkas LP barriers examining the limits of local gate-elimination potentials. | Supporting library / CSLib-adjacent formalization with exact LP barrier proofs; $4n - 8d$ already appears publicly in a Nov. 5 CircuitBreaker submission. |
| [`razborov-smolensky-ac0p/`](./razborov-smolensky-ac0p/) | `v4.36.0` (`module`) | We formalize classical Razborov–Smolensky circuit lower bounds and their applications to arithmetic functions in Lean 4 with explicit finite parameters. | Classical textbook library overlapping CSLib Frontier and `formalcs`. |
| [`b2-superlinear-distinctness/`](./b2-superlinear-distinctness/) | `v4.34.1` (non-`module`) | We derive padded and batched Boolean circuit lower bounds from OpenAI's Element Distinctness theorem (`openai/math`), building on earlier Lean derivations by Daniel Weis and Rickard Robin. | Uses Lean `v4.34.1` and 318 non-`module` files (kept strictly separate so it never breaks repository-wide Palomar scans on `math`). |
| [`crossing-width-free-fermion/`](./crossing-width-free-fermion/) | `v4.36.0` (`module`) | Records elementary crossing-tensor decomposition width bounds, real Frobenius-norm cancellation energy floors, recurrence mode density, unimodular Vandermonde pairing, and exact rate brackets. | **Superseded on main crossing-rate bounds** by Xuyang Peng (`Hexagon 2611.01470v1`, $2N - 2$) and OpenAI (Nov. 24, 2026 Cor. 6.2 $\sqrt{2}$ exponent); retained for its Lean-verified Frobenius cancellation argument and auxiliary lemmas. |

---

## Verification Summary

All five packages build cleanly with zero `sorry` in their solution libraries, zero custom `axiom`s, zero `native_decide`, and standard foundations `[propext, Classical.choice, Quot.sound]` (see each package's `README.md` for exact build, `Audit.lean`, and `lake comparator` commands).

## License

Licensed under the Apache License, Version 2.0 (see [`LICENSE`](./LICENSE)).
