# `det3-mc-7`: Unrestricted Boolean Multiplicative Complexity $7 \le \mathrm{MC}(\det_3) \le 8$, Exact $\mathrm{MC}(\det_3|_{a=0}) = 6$, and $\mathrm{MC}(\operatorname{TruncMul}_{n+1}) \ge \mathrm{MC}(\operatorname{TruncMul}_n) + 2$

> **Lean Toolchain:** `leanprover/lean4:v4.36.0` · **Mathlib4:** `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
> **Verification Standard:** Standalone, pure-Mathlib4 Lean 4 (`module`) package (`Challenge.lean`, `Solution.lean`, `Audit.lean`, `comparator.json`, `formalization.yaml`). Inside `Solution.lean` and `Det3MC7/`: zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero `maxHeartbeats` overrides, zero external C++/SAT oracles; all 18 headline theorems in `Solution.lean` depend strictly on `[propext, Classical.choice, Quot.sound]` (`Challenge.lean` contains the matching 18 theorem statements with intentional `sorry` stubs for Comparator verification; `comparator.json` configures `enable_nanoda: true`).
> **Author & Methodology Disclosure:** Authored by Paul Miller with AI assistance and mechanically verified inside the Lean 4.36.0 kernel. Prior to external peer review, results are stated as *proved and verified here* rather than claimed as peer-reviewed priority results.

---

## Abstract

This standalone, pure-Mathlib4 Lean 4 package proves unrestricted arbitrary-depth Boolean multiplicative complexity (`MC` over $\mathbb{F}_2$: arbitrary depth, arbitrary nonlinear gate reuse, free XOR/NOT/constants) bounds for two benchmark families:

### Target A — $3 \times 3$ Binary Determinant (= Permanent over $\mathbb{F}_2$) `det3` & All Three $\mathrm{GL}_3(\mathbb{F}_2) \times \mathrm{GL}_3(\mathbb{F}_2)$ Linear-Mask Hyperplane Orbits

$$\mathbf{7 \;\le\; \mathrm{MC}(\det_3) \;\le\; 8} \qquad \text{(\texttt{mc\_det3\_ge\_7}, \texttt{mc\_det3\_le\_8})}$$

$$\mathbf{\mathrm{MC}(\det_3|_{a=0}) \;=\; 6}, \qquad \mathbf{\mathrm{MC}(\det_3|_{a=1}) \;\le\; 6}$$

$$\mathbf{6 \;\le\; \mathrm{MC}(\det_3|_{a+e=1}) \;\le\; 7}, \qquad \mathbf{\mathrm{MC}(\det_3|_{a+e=0}) \;\le\; 7}, \qquad \mathbf{6 \;\le\; \mathrm{MC}(\det_3|_{\operatorname{tr}=0}) \;\le\; 7}$$

Under $\mathrm{GL}_3(\mathbb{F}_2) \times \mathrm{GL}_3(\mathbb{F}_2)$, nonzero linear functionals $w \cdot A$ on $M_3(\mathbb{F}_2)$ fall into **3 linear-mask orbits** (rank 1, rank 2, rank 3) and **6 affine hyperplane orbits** (note that $\operatorname{tr}(A) = 0$ has truth-table weight `80` while $\operatorname{tr}(A) = 1$ has weight `88`, so the two cosets are inequivalent). Eliminating Gate 0 on one strategically chosen canonical coset per mask rank (`a = 0`, `a + e = 1`, `tr = 0`) reduces any $(\le 6)$-AND circuit for $\det_3$ to an 8-variable cubic slice proved inside the Lean 4 kernel to require $\ge 6$ AND gates:
1. **5-Way Penultimate-Gate Kernel Dichotomy (`penultimate_gate_kernel_dichotomy`):** Given any 5-AND circuit for an 8-variable cubic with no nonzero linear structures (`HasNoLinStruct`), its 3-gate prefix has a 2-dimensional invariance subspace $\{0, h_1, h_2, h_1 + h_2\}$, forcing one of five exhaustive cases (`Case A`, `Case B1`, `Case B2`, `Case B3-rk2`, `Case B-rk2`).
2. **Orbit 3 (`det3_rk3_tr0`, traceless $\mathfrak{sl}_3(\mathbb{F}_2)$):** Every nonzero derivative has polar rank $\ge 4$ (so `B3-rk2` and `B-rk2` are vacuous), and `Case B1`, `Case B2`, `Case A` are refuted via 6-orbit $\mathrm{SL}_3(\mathbb{F}_2)$-conjugation/transpose symmetry and dual cubic witnesses (`mc_det3_rk3_tr0_ge_6`).
3. **Orbit 1 (`det3_rk1_a0`, exact $\mathrm{MC} = 6$):** Trilinear structure $d(bi + ch) + g(bf + ce)$ yields an independent 3-step descent $8 \to 7 \to 6$ via `mc_rk1G0_ge_4`, `mc_rk1F_ge_5`, and `mc3_6var_obstruction`, matching the explicit 6-AND circuit `mc_det3_rk1_a0_le_6` (`mc_det3_rk1_a0_ge_6`). On the complementary coset `a = 1`, the Schur-complement identity $(e + bd)(i + cg) + (f + cd)(h + bg)$ gives `mc_det3_rk1_a1_le_6`.
4. **Orbit 2 (`det3_rk2_a1`, $6 \le \mathrm{MC} \le 7$):** Exploits uniqueness of the rank-2 derivative direction $e_7$ ($D_{e_7} \det_3|_{a+e=1} = b \cdot d$), 12-orbit symmetry compression, rank triples `(2, 4, 6)` ($r_2 = 1$) and `(2, 4, 4)` ($r_2 \in \{4, 48\}$) in `Case A`, and the pure-algebra 5-variable refutation `no_3gate_F0_and_Q1` for `Case B-rk2` ("Micro-corner #1") (`mc_det3_rk2_a1_ge_6`).

### Target B — Truncated Binary Polynomial Multiplication `TruncMul₅` ($\mathbb{F}_2[t]/(t^5)$) & Infinite Family `TruncMulₙ`

- **Explicit 11-AND bilinear depth-1 upper bound (`mc_truncMul5_le_11`):** `HasDepth1QMC (truncMul 5) 11` (hence $\mathrm{MC}(\operatorname{TruncMul}_5) \le \mathrm{qMC}(\operatorname{TruncMul}_5) \le R_{\mathbb{F}_2}(\operatorname{TruncMul}_5) \le 11$).
- **General unrestricted inductive $+2$ step (`mc_truncMul_step`):** For all $n \ge 1$,
  $$\mathbf{\mathrm{MC}(\operatorname{TruncMul}_{n+1}) \;\ge\; \mathrm{MC}(\operatorname{TruncMul}_n) + 2}$$
  proved via our output-retaining multi-variable nonlinear subspace-elimination lemma `circuit_elim_subspace` (cf. Yuki Obuchi's unrestricted substitution lemma).
- **Standalone unconditional bounds:** `MC(TruncMul₃) ≥ 5` (`mc_truncMul3_ge_5`), `MC(TruncMul_n) ≥ 2n - 1` for all $n \ge 3$ (`mc_truncMul_ge_two_mul_sub_one`), and `9 ≤ MC(TruncMul₅) ≤ 11` (`mc_truncMul5_ge_9`).
- **Conditional lifts from `MC(TruncMul₄) ≥ 8`:** Taking `h4 : ∀ C : MCCircuit 8 4, C.computes (truncMul 4) → 8 ≤ C.mcSize`, `mc_truncMul5_ge_10_of_truncMul4` yields `10 ≤ MC(TruncMul₅) ≤ 11` and `mc_truncMul_ge_two_mul_of_truncMul4` yields `MC(TruncMul_n) ≥ 2n` for all $n \ge 4$.
  *(Scope note: to keep `det3-mc-7` compact and avoid duplicating the companion `truncmul4-mc-8` package, `h4` is kept as an explicit hypothesis here; bridging from `Track13.mc_truncMul4_ge_8` / `TruncMul4MC8.mc_truncMul4_ge_8` requires translating both separate circuit namespaces (`Track13.MCCircuit` / `TruncMul4MC8.MCCircuit` vs. `Det3MC7.MCCircuit`) and explicit 4-coefficient `truncMul4` vs. parameterized finite-sum `Det3MC7.truncMul 4`.)*

---

## Headline Theorems (18 Kernel-Verified Theorems in `Solution.lean`)

| Declaration in `Det3MC7` (`Solution.lean`) | Mathematical Statement | Scope |
|---|---|---|
| `mc_det3_le_8` | `MC(det₃) ≤ 8` (explicit 8-AND circuit) | Unconditional |
| `mc_det3_ge_7` | **`MC(det₃) ≥ 7`** (`7 ≤ MC(det₃) ≤ 8`) | Unconditional |
| `mc_det3_rk1_a0_le_6` | `MC(det₃|_{a=0}) ≤ 6` | Unconditional |
| `mc_det3_rk1_a0_ge_6` | **`MC(det₃|_{a=0}) ≥ 6`** (exact **`MC(det₃|_{a=0}) = 6`**) | Unconditional |
| `mc_det3_rk1_a1_le_6` | `MC(det₃|_{a=1}) ≤ 6` (Schur-complement `quad × quad` circuit) | Unconditional |
| `mc_det3_rk2_a0_le_7` | `MC(det₃|_{a+e=0}) ≤ 7` | Unconditional |
| `mc_det3_rk2_a1_le_7` | `MC(det₃|_{a+e=1}) ≤ 7` | Unconditional |
| `mc_det3_rk2_a1_ge_6` | **`MC(det₃|_{a+e=1}) ≥ 6`** (`6 ≤ MC(det₃|_{a+e=1}) ≤ 7`) | Unconditional |
| `mc_det3_rk3_tr0_le_7` | `MC(det₃|_{tr=0}) ≤ 7` | Unconditional |
| `mc_det3_rk3_tr0_ge_6` | **`MC(det₃|_{tr=0}) ≥ 6`** (`6 ≤ MC(det₃|_{tr=0}) ≤ 7`) | Unconditional |
| `mc_truncMul5_le_11` | `HasDepth1QMC (truncMul 5) 11` (`MC ≤ qMC ≤ R ≤ 11`) | Unconditional |
| `mc_truncMul_step` | **`MC(TruncMul_{n+1}) ≥ MC(TruncMul_n) + 2`** (`n ≥ 1`) | Unconditional |
| `mc_truncMul_ge_of_base` | Multi-step lift: `MC(TruncMul_k) ≥ B` (`k ≥ 1`) ⇒ `MC(TruncMul_{k+d}) ≥ B + 2d` | Unconditional |
| `mc_truncMul5_ge_10_of_truncMul4` | Given `h4 : MC(TruncMul₄) ≥ 8`: **`MC(TruncMul₅) ≥ 10`** (`10 ≤ MC ≤ 11`) | Conditional on `h4` |
| `mc_truncMul_ge_two_mul_of_truncMul4` | Given `h4 : MC(TruncMul₄) ≥ 8`: **`MC(TruncMul_n) ≥ 2n`** (`n ≥ 4`) | Conditional on `h4` |
| `mc_truncMul3_ge_5` | Standalone base bound **`MC(TruncMul₃) ≥ 5`** | Unconditional |
| `mc_truncMul_ge_two_mul_sub_one` | Standalone **`MC(TruncMul_n) ≥ 2n - 1`** (`n ≥ 3`) | Unconditional |
| `mc_truncMul5_ge_9` | Standalone **`MC(TruncMul₅) ≥ 9`** (`9 ≤ MC(TruncMul₅) ≤ 11`) | Unconditional |

---

## Prior Literature Attribution & Honest Scope

| Prior Work | Contribution Credited | Relationship to `det3-mc-7` |
|---|---|---|
| Schnorr (AAECC-6, 1988 / LNCS 357, 1989); Mirwald–Schnorr (FOCS 1987; *TCS* 1992) | Foundations of Boolean `MC` and exact polar-rank formula `MC(f) = rank(M_f) / 2` for quadratics | Underlying circuit model and quadratic polar-rank theory |
| Boyar–Peralta (*TCS* 2008); Boyar–Find (`arXiv:1407.6169`); Boyar–Find–Peralta (2015/2016); Turan–Peralta (2015, 2021); Çalık–Turan–Peralta (2018); Find–Peralta (2018/2019) | Symmetric, vector-valued, 4–6-variable Boolean MC census, and cubic upper bounds | `det₃` has 9 variables and degree 3, well above the $n \le 6$ census boundary |
| Strassen; Bürgisser–Clausen–Shokrollahi (1997); **Krishna–Makam** (`arXiv:1801.00496`, 2018) | Algebraic/bilinear tensor rank of `3×3` permanent/determinant (`Cross₃` rank 5 over $\mathbb{F}_2$) | Matches the `5 + 3 = 8`-AND circuit formalized in `mc_det3_le_8` |
| Winograd; Lempel–Seroussi–Winograd (1983); Montgomery (2005); **Cenk–Özbudak (2011)**; **Covanov (2019, §7.4)**; **Chengu Wang** (*Automated Lower Bounds for Bilinear Complexity over Finite Fields*, `arXiv:2603.07280`, Table 6) | Classical `2n - 1` bilinear lower bound and exact bilinear rank $R_{\mathbb{F}_2}(\operatorname{TruncMul}_5) = 11$ (upper bound Cenk–Özbudak 2011, lower bound Covanov 2019) | Our `mc_truncMul5_le_11` independently formalizes an explicit 11-AND separated bilinear circuit matching $R = 11$ |
| Gregory Morse (`arXiv:2608.30238`, 2026) | Exact unrestricted `MC(Mul₄) = 9` for the 7-output full 4-term binary polynomial product | Companion unrestricted polynomial multiplication landmark |
| **Yuki Obuchi** ([`ObuchiYuki/quadratic-mc-gap`](https://github.com/ObuchiYuki/quadratic-mc-gap), *Six AND Gates Beat Seven*, Nov 2026; unrestricted substitution lemma) | Unrestricted substitution lemma (applies directly to `(aₙ, bₙ)` in `TruncMul_{n+1}`), `MC(GF(16)) = 9`, and the `d = 5` slack-1 separation `F₅` (`MC = 6 < qMC = 7`) | Formalized here in output-retaining form as `circuit_elim_subspace` and applied in `mc_truncMul_step` |
| **Yu Yoshimuta** (`my-name-is-yu/math`, credited in `CITATION.cff` of the `ObuchiYuki/math` fork) | `d = 4` slack-2 separation (`four-output-gap`, `MC = 6 < qMC = 7`) and 5-AND transfer theorem (`small-budget/STRUCTURE.md`, implying `slack1_rigidity_d_le_4`) | `slack1_rigidity_d_le_4` is used inside the standalone `mc_truncMul3_ge_5` base proof |

### Strict Separation: Kernel-Proved vs. Open Frontiers & Empirical Observations

- **Kernel-Proved (Lean 4):** All 18 headline theorems in `Solution.lean` are 100% formally verified inside the Lean 4.36.0 kernel with zero `native_decide` and zero external C++/SAT solver trust.
- **Open Frontiers (NOT proved here):**
  - Exact `MC(det₃) ∈ {7, 8}` (and `MC(det₃|_{a+e=1}), MC(det₃|_{tr=0}) ∈ {6, 7}`): because `MC(det₃|_{a=0}) = 6` and `MC(det₃|_{a=1}) ≤ 6`, single-slice Gate-0 elimination hits a ceiling at `6 + 1 = 7` on Orbit 1; lifting Orbits 2 and 3 to `≥ 7` and coupling both Orbit-1 slices simultaneously is an open next direction.
  - Exact `MC(TruncMul₅) ∈ {10, 11}` (conditional on `h4`; standalone `9 ≤ MC ≤ 11`): knowing bilinear rank $R_{\mathbb{F}_2}(\operatorname{TruncMul}_5) = 11$ (Cenk–Özbudak 2011; Covanov 2019) does **not** prove $\mathrm{qMC}(\operatorname{TruncMul}_5) = 11$, so all three profiles $(\mathrm{MC}, \mathrm{qMC}, R) \in \{(10, 10, 11), (10, 11, 11), (11, 11, 11)\}$ remain open.
  - Non-exhaustive C++ heuristic searches that guided discovery of the upper-bound circuits and algebraic invariants are empirical probes only and are neither included as dependencies nor claimed as lower-bound proofs.
- **Honest Kernel `decide` Footprint:** Zero `native_decide` and zero external oracles. The kernel `decide` steps inside `Det3MC7/` (`Foundation.lean`: 186 lines; `CubicAndOrbits13.lean`: 247 lines; `Orbit2AndMain.lean`: 323 lines) are purely kernel-reduced finite checks—specifically `Fin` index/nodup inequalities, 2–4 bit `ZMod 2` / `chi` identities, explicit `4×4`/`6×6` Pfaffian and matrix-inverse identities, orbit-normalization tables over `Fin 256` (`tr0`, `rk2`), dual cubic witness checks, `List.finRange` folds for `Case B1` and `rk1F` 64-bit SWAR refutation, and the 64-case finite check `rk2_Q1_4x4_props_dec` feeding the pure-algebra proof `no_3gate_F0_and_Q1`.

For the complete mathematical proof architecture and theorem concordance, see [`PROOF.md`](./PROOF.md).

---

## Package Layout

| File | Lines | Role |
|---|---:|---|
| [`Challenge.lean`](./Challenge.lean) | 205 | Self-contained pure-Mathlib4 statement interface (26 audited entries: 19 explicit definitions + 7 structure projections, plus 18 `sorry`-stubbed headline theorems, zero proof hints) |
| [`Solution.lean`](./Solution.lean) | 119 | Comparator solution root proving all 18 headline theorems with zero `sorry` |
| [`Audit.lean`](./Audit.lean) | 121 | `#print axioms` and programmatic `Challenge` vs. `Solution` type, body, inductive-constructor, projection, and foundation audit |
| [`Det3MC7.lean`](./Det3MC7.lean) | 6 | Umbrella library root re-exporting `CircuitModel`, `Foundation`, `CubicAndOrbits13`, and `Orbit2AndMain` |
| [`Det3MC7/CircuitModel.lean`](./Det3MC7/CircuitModel.lean) | 120 | Shared circuit model (`MCAffine`, `MCGate`, `MCProgram`, `MCCircuit`, `IsDepth1Program`, `HasDepth1QMC`) and target functions (`det3`, 5 hyperplane slices, `truncMul`) identical to `Challenge.lean` |
| [`Det3MC7/Foundation.lean`](./Det3MC7/Foundation.lean) | 6,604 | Fourier-collapse, rigidity, `circuit_elim_subspace`, Pfaffian rank-4 certifier, Target A upper bounds, `GL₃(𝔽₂) × GL₃(𝔽₂)` 3-orbit normalization, and all 8 Target B (`TruncMul₅` / `TruncMulₙ`) theorems |
| [`Det3MC7/CubicAndOrbits13.lean`](./Det3MC7/CubicAndOrbits13.lean) | 7,859 | General cubic derivative machinery, `mc3_6var_obstruction`, 5-way `penultimate_gate_kernel_dichotomy`, Stage 4 utilities, Orbit 3 (`mc_det3_rk3_tr0_ge_6`), and Orbit 1 exact lower bound (`mc_det3_rk1_a0_ge_6`) |
| [`Det3MC7/Orbit2AndMain.lean`](./Det3MC7/Orbit2AndMain.lean) | 6,016 | Orbit 2 (`mc_det3_rk2_a1_ge_6`) including pure-algebra 5-variable `no_3gate_F0_and_Q1`, and flagship theorem `mc_det3_ge_7` |
| [`comparator.json`](./comparator.json) & [`formalization.yaml`](./formalization.yaml) | — | Comparator (`enable_nanoda: true`) and Palomar v0.4 metadata |

---

## Building and Verifying

```bash
# 1. Fetch Mathlib4 cache (optional)
lake exe cache get

# 2. Build Challenge (exits 0 with only the 18 intentional challenge sorry warnings)
LEAN_NUM_THREADS=2 lake build Challenge

# 3. Build library, Solution, and Audit with zero warnings
LEAN_NUM_THREADS=2 lake build --wfail Det3MC7 Solution Audit

# 4. Run programmatic kernel comparison and axiom audit
lake env lean Audit.lean

# 5. Run Lean 4 Comparator (with Nanoda independent kernel check, where installed)
lake comparator
```

## License

Licensed under the Apache License, Version 2.0 (see [`LICENSE`](./LICENSE)).
