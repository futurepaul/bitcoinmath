# `truncmul4-mc-8`: Exact Unrestricted Boolean Multiplicative Complexity $\mathrm{MC}(\mathbb{F}_2[t]/(t^4)) = \mathrm{MC}(\mathbb{F}_2[x]/(x^4 + 1)) = 8$

> **Lean Toolchain:** `leanprover/lean4:v4.36.0` · **Mathlib4:** `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
> **Verification Standard:** Standalone, pure-Mathlib4 Lean 4 (`module`) package (`Challenge.lean`, `Solution.lean`, `Audit.lean`, `comparator.json`, `formalization.yaml`). Zero `sorry` outside `Challenge.lean`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero `maxHeartbeats` overrides, zero external C++/SAT oracles; all 6 headline theorems depend strictly on `[propext, Classical.choice, Quot.sound]` and pass `lake build --wfail TruncMul4MC8 Solution Audit` and `Audit.lean` (`comparator.json` configures `enable_nanoda: true` for independent Comparator/Nanoda checking).
> **Author & Methodology Disclosure:** Authored by Paul Miller with AI assistance (including Astra-6.3's analytic Pfaffian simplification) and mechanically verified in the Lean 4.36.0 kernel. Prior to external peer review, results are stated as *proved and verified here* rather than claimed as peer-reviewed priority results.

---

## Abstract

This standalone, pure-Mathlib4 Lean 4 package determines the exact **unrestricted non-bilinear Boolean multiplicative complexity** $\mathrm{MC}(F)$ (the minimum number of `AND` gates in an arbitrary-depth `AND`/`XOR`/`1` circuit with arbitrary nonlinear wire reuse) and **depth-1 quadratic multiplicative complexity** $\mathrm{qMC}(F)$ of four-term truncated binary polynomial multiplication in $\mathbb{F}_2[t]/(t^4)$ (`truncMul4`) and length-four binary cyclic convolution in $\mathbb{F}_2[x]/(x^4 + 1)$ (`cycMul4`):

$$\mathbf{MC(\operatorname{TruncMul}_4) \;=\; qMC(\operatorname{TruncMul}_4) \;=\; 8}$$

$$\mathbf{MC(\operatorname{CycMul}_4) \;=\; qMC(\operatorname{CycMul}_4) \;=\; 8}$$

matching the known bilinear rank $R_{\mathbb{F}_2}(\operatorname{TruncMul}_4) = R_{\mathbb{F}_2}(\operatorname{CycMul}_4) = 8$. Unrestricted arbitrary-depth nonlinear Boolean circuits over $\{\oplus, \wedge, 1\}$ **cannot** beat depth-1 quadratic multiplicative complexity `8` on either map.

In plain mathematical terms, the proof clears the slack-2 / 6-AND nonlinear-reuse regime on 4 outputs (where Yu Yoshimuta's `four-output-gap` shows general 4-output quadratic maps *can* beat `qMC = 7` with `MC = 6`) completely analytically inside the Lean 4 kernel:
1. **Lower-Bound Increment Outside a 2D Dual Span (`circuit_collapse_outside_span2`):** Establishes `MC(F) ≥ k + 1` from `MC(F) ≥ k` on the full space and on every affine hyperplane orthogonal to $w \notin \operatorname{span}\{u, v\}$, cleanly handling the 3 exceptional directions $\{a_0, b_0, a_0 + b_0\}$ without requiring `MC ≥ 7` on them.
2. **Multi-Variable Nonlinear Subspace Elimination (`circuit_elim_subspace`):** Generalizes Lemma 1 of Yuki Obuchi's `MC(F2MM₂) = 7` proof to multi-variable subspace elimination while retaining substituted outputs, immediately proving `MC ≥ 7` on all 3 `a₁`-orbits (`r = 3` variables eliminated down to 4 affine-independent outputs on $\mathbb{F}_2^4$) and `MC ≥ 6` on `a₁ ∩ a₃`.
3. **Analytic Pfaffian Obstruction & Zero-Slack 4-AND Impossibility on $\mathbb{F}_2^5$ (`a2_no_4_rk2_span`, `no_4and_a2_subproblem`):** Eliminating $z = (b_3, a_3)$ on all 4 `a₂`-orbits reduces to a 4-AND subproblem where the fourth output may be non-quadratic. Incorporating **Astra-6.3's** analytic Pfaffian simplification (`a2_pf4_linear_eq`, `a2_rk2_mask_hyperplane`) proves every rank-$\le 2$ mask satisfies a nonzero linear equation—eliminating an earlier 512-case `Alt5` enumeration—and strict-bias collision (`biasSum_a2C0_mul_aff`, `strict_bias_colliding_rank_le_2`) collapses the non-quadratic case to the exact same obstruction, yielding `MC ≥ 7` on all 4 `a₂`-orbits and `MC ≥ 6` on `a₂ ∩ a₃`.
4. **Order-128 Automorphism Normalization & Universal $\mathbb{F}_2^5$ Cond-A Parity Obstruction (`trunc4_orbit_normalize`, `not_qmc5_of_condA`):** The unit-and-swap subgroup of $\operatorname{Aut}(\operatorname{TruncMul}_4)$ partitions all 252 non-exceptional hyperplane normals into `3 + 4 + 5 = 12` orbits. On the 5 `a₃`-orbits, all 300 `w_6 = 0` `(outer rep, inner normal)` pairs lift via `Aut(TruncMul₄)` to `a₁ ∩ a₃` / `a₂ ∩ a₃` (`MC ≥ 6`), while all 320 `w_6 = 1` pairs satisfy a single uniform $\mathbb{F}_2^5$ parity obstruction (`ker5_no_condA`, `not_qmc5_of_condA`) plus slack-1 rigidity (`slack1_rigidity_d_le_4`), proving `MC ≥ 6` analytically and hence `MC ≥ 7` on all 5 `a₃`-orbits.
5. **Exact Transfer to `CycMul₄` (`truncToCyc`, `truncMul4_eq_cycMul4_comp`):** The explicit involutive $\mathbb{F}_2$-linear coordinate change $t = x + 1$ on each 4-block transfers `MC(TruncMul₄) ≥ 8` directly to `MC(CycMul₄) ≥ 8`, matching the explicit separated 8-product depth-1 witnesses `mc_truncMul4_le_8` and `mc_cycMul4_le_8`.

---

## Prior Literature Attribution & Honest Scope

| Prior Work | Contribution Credited | Relationship to `truncmul4-mc-8` |
|---|---|---|
| Winograd (1977); Averbuch–Galil–Winograd; Cenk–Özbudak | Classical bilinear complexity bounds for polynomial & cyclic multiplication | Classical bilinear-complexity foundation |
| Wang (`arXiv:2603.07280`, Tables 5–6) | Exact bilinear rank $R_{\mathbb{F}_2}(\operatorname{TruncMul}_4) = R_{\mathbb{F}_2}(\operatorname{CycMul}_4) = 8$ | Bilinear-rank benchmark matched by our explicit separated 8-product witnesses `mc_truncMul4_le_8`, `mc_cycMul4_le_8` |
| Schnorr (1989); Boyar–Find (`arXiv:1407.6169`) / Find–Peralta | Foundations of unrestricted Boolean multiplicative complexity | Underlying unrestricted XOR–AND circuit model |
| **Yuki Obuchi** (`Tulsyan–Obuchi`, `ObuchiYuki/quadratic-mc-gap`) | `MC(F2MM₂) = 7` hand proof (Lemma 1 nonlinear variable substitution), `MC(GF(16)) = 9` on 8 inputs / 4 outputs, and the `d = 5` slack-1 separation (`quadratic-mc-gap`) | `circuit_elim_subspace` generalizes Lemma 1 of Yuki Obuchi's `F2MM₂ = 7` proof to multi-variable subspace elimination while retaining substituted outputs; note that `MC(GF(16)) = 9` already exceeds 8 on 8 inputs / 4 outputs |
| **Yu Yoshimuta** (`my-name-is-yu/math`, credited in `CITATION.cff` of the `ObuchiYuki/math` fork) | `d = 4` slack-2 separation (`four-output-gap`, `MC = 6 < qMC = 7`), 5-AND transfer theorem (`small-budget/STRUCTURE.md`, implying `slack1_rigidity_d_le_4`), and the light-representative / single-high-degree-direction mechanism | Shows general slack-2 rigidity fails at `d = 4` (so our `a₂` proof exploits algebraic structure); our strict-bias collision step (`no_4and_a2_hole2`) has substantial conceptual overlap with Yu Yoshimuta's light-representative mechanism |
| Gregory Morse (`arXiv:2608.30238`) | Exact unrestricted `MC(Mul₄) = 9` for 7-output full binary polynomial multiplication | Companion unrestricted polynomial multiplication landmark |
| Alhodali–Morse (`arXiv:2611.15992`) | Multiplicative complexity of low-half integer multiplication (with carries) | Related low-half multiplication model (with carries, distinct from carryless $\mathbb{F}_2[t]/(t^4)$) |
| **Astra-6.3** | Analytic Pfaffian linear-functional simplification (`a2_pf4_linear_eq`, `a2_rk2_mask_hyperplane`, `a2_no_4_rk2_span`) | Eliminated an earlier 512-case `Alt5` `decide` enumeration in the `a₂` rank-2 span obstruction |

### Honest Formalization Scope & `decide` Footprint

- **Model & Ring Equivalence Scope:** `truncMul4` and `cycMul4` are defined explicitly on `Vec 8 → ZMod 2` in [`Challenge.lean`](./Challenge.lean) and [`TruncMul4MC8/CircuitModel.lean`](./TruncMul4MC8/CircuitModel.lean). `truncToCyc` and `truncMul4_eq_cycMul4_comp` establish the explicit involutive linear coordinate change between them; no separate `RingEquiv` or bilinear-rank type is formalized (equality with bilinear rank $R = 8$ follows mathematically from the separated 8-product witnesses `mc_truncMul4_le_8`/`mc_cycMul4_le_8` and unrestricted lower bounds). Individual hyperplane MCs (such as `MC(TruncMul₄|_{a₀=0}) = 5`) are not separately formalized.
- **Zero External Oracles & Honest Kernel `decide` Footprint:** Zero external C++/SAT oracles and zero `native_decide`. The `59` kernel `decide` lines across `Rigidity.lean` (`22`) and `LowerBound.lean` (`37`) consist exclusively of:
  1. `pf4_mat_inv` ([`TruncMul4MC8/LowerBound.lean`](./TruncMul4MC8/LowerBound.lean#L1853)): explicit 4×4 inverse identity over the 64 six-bit skew-symmetric patterns in `ZMod 2`.
  2. `trunc4_c2_rk6_inv` and `trunc4_c2_polarMat_eq` ([`TruncMul4MC8/LowerBound.lean`](./TruncMul4MC8/LowerBound.lean#L4413-L4431)): 4-case 6×6 inverse and polar-matrix identities over $(c_0, c_1) \in \mathbb{F}_2^2$.
  3. Tiny local 2–4 bit `ZMod 2` / `chi` identities and concrete `Fin` index/numeric subgoals.

For the full mathematical proof and theorem concordance, see [`PROOF.md`](./PROOF.md).

---

## Package Layout

| File | Lines | Role |
|---|---:|---|
| [`Challenge.lean`](./Challenge.lean) | 118 | Self-contained pure-Mathlib4 statement interface (21 audited entries: 14 explicit definitions + 7 structure projections, plus 6 `sorry`-stubbed headline theorems, zero proof hints) |
| [`Solution.lean`](./Solution.lean) | 46 | Comparator solution root proving all 6 headline theorems with zero `sorry` |
| [`Audit.lean`](./Audit.lean) | 92 | `#print axioms` and programmatic `Challenge` vs. `Solution` type, body, inductive-constructor, projection, and foundation audit |
| [`TruncMul4MC8.lean`](./TruncMul4MC8.lean) | 5 | Umbrella library root re-exporting `CircuitModel`, `Rigidity`, and `LowerBound` |
| [`TruncMul4MC8/CircuitModel.lean`](./TruncMul4MC8/CircuitModel.lean) | 95 | Shared circuit model (`MCAffine`, `MCGate`, `MCProgram`, `MCCircuit`, `IsDepth1Program`, `HasDepth1QMC`) and target maps (`truncMul4`, `cycMul4`) identical to `Challenge.lean` |
| [`TruncMul4MC8/Rigidity.lean`](./TruncMul4MC8/Rigidity.lean) | 3,628 | Fourier-collapse foundation, strict `> 1/2` bias, `mc_deg2_eq_qmc`, `zero_slack_rigidity`, `slack1_rigidity_d_le_4`, affine substitution, and 8-gate witnesses `mc_truncMul4_le_8`, `mc_cycMul4_le_8` |
| [`TruncMul4MC8/LowerBound.lean`](./TruncMul4MC8/LowerBound.lean) | 4,841 | `circuit_collapse_outside_span2`, `circuit_elim_subspace`, `a₁`/`a₂`/`a₃` orbit lower bounds, Astra-6.3 analytic Pfaffian obstruction, `Aut(TruncMul₄)` 12-orbit normalization, Cond-A parity obstruction, `mc_truncMul4_ge_8`, and `CycMul₄` transfer `mc_cycMul4_ge_8` |
| [`comparator.json`](./comparator.json) & [`formalization.yaml`](./formalization.yaml) | — | Comparator (`enable_nanoda: true`) and Palomar v0.4 metadata |

---

## Building and Verifying

```bash
# 1. Fetch Mathlib4 cache (optional)
lake exe cache get

# 2. Build Challenge, Solution, and Audit
LEAN_NUM_THREADS=2 lake build Challenge Solution Audit

# 3. Verify zero warnings on library, Solution, and Audit
LEAN_NUM_THREADS=2 lake build --wfail TruncMul4MC8 Solution Audit

# 4. Run Lean 4 Comparator (with Nanoda independent kernel check, where installed)
lake comparator
```

## License

Licensed under the Apache License, Version 2.0 (see [`LICENSE`](./LICENSE)).
