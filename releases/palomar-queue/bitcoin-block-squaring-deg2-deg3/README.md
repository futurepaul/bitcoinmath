# `bitcoin-block-squaring-deg2-deg3`: Block-Squaring Degree-2, Degree-3, & Constant-Degree-`d` Boolean Non-Correlation on Literal Bitcoin `secp256k1` & `NIST P-521`, Helper ANDs (`h ≥ 7 / 15`), & `NIST P-521` Shift-Resultant Nonvanishing (via Irreducibility of Its Two Cubic Factors)

> **Lean Toolchain:** `leanprover/lean4:v4.36.0` · **Mathlib4:** `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
> **Verification Standard:** Self-contained, 100% pure-Mathlib4 Lean 4 (`module`) package (`Challenge.lean`, `Solution.lean`, `Audit.lean`, `comparator.json`, `formalization.yaml`, plus independent verifier `verify_track34.py`). Every `.lean` file is strictly under `6,000` lines, and every new Track 34 module (`BlockSquaring/{Defs,KernelAndLyapunov,ShiftSmoothness,BlockSquaringEngine,CircuitFloors}.lean`, `BlockSquaring.lean`, `Solution.lean`, `Audit.lean`) is strictly under `1,700` lines with **default `maxRecDepth`**, **default `maxHeartbeats`**, and **zero** forbidden tokens.
> **Scoped Axiom & `sorry` Guarantee:** Across `Solution.lean`, `BlockSquaring.lean`, and `BlockSquaring/`: **zero** `sorry`, **zero** `admit`, **zero** custom `axiom`, **zero** `native_decide`, **zero** `unsafe`, **zero** `implemented_by`, **zero** `extern`, **zero** `maxHeartbeats`, and **zero** `RhoFloor` imports or references. `Challenge.lean` carries ONLY the 60 intentional headline theorem `sorry` stubs verified against `Solution.lean` by `Audit.lean`, with **zero** `sorry` in all 45 `definition_names` and all 10 model setup certificates (`secp256k1_p_prime`, `p521_p_prime`, etc.) and **zero** proof-witness leaks. All 60 headline theorems in `Solution.lean` depend strictly on `[propext, Classical.choice, Quot.sound]`.
> **Attribution:** Authored by Paul Miller with AI assistance and mechanically verified in the Lean 4.36.0 kernel (`Audit.lean`). Builds on Fouvry & Mauduit's 1996 Walsh–Riesz transfer framework (*Math. Ann.* 305, pp. 571–599; *Acta Arith.* 77, pp. 339–351) and reuses the pure-Mathlib4 Stepanov–Weil character-sum engine (`BlockSquaring/WeilCharSumEngine.lean`) and Pocklington `secp256k1_p_prime` / Mathlib Lucas–Lehmer `p521_p_prime` field-primality certificates (`BlockSquaring/CurvePrimes.lean`; distinct from Ben Carman's subsequent Goldwasser–Kilian ECPP and `NIST P-521` group-order primality work, which is not needed here). Prior to external peer review, new results are stated as *proved and verified here* rather than claimed as peer-reviewed priority results.

---

## Abstract

This standalone pure-Mathlib4 package exports **60 unconditional, zero-hypothesis headline theorems** in [`Solution.lean`](./Solution.lean) against [`Challenge.lean`](./Challenge.lean) proving degree-2, degree-3, and general constant-degree-`d` Boolean polynomial non-correlation, depth-2 polynomial-threshold (`THR_W ∘ Poly_d`, `MAJ_s ∘ Poly_d`) lower bounds, and helper-AND gate lower bounds (with arbitrarily many free terminal AND gates) for literal elliptic-curve `x`-coordinate validity on **Bitcoin `secp256k1`** ($y^2 = x^3 + 7$ over $\mathbb{F}_p$, $p = 2^{256} - 2^{32} - 977$) and **`NIST P-521`** ($y^2 = x^3 - 3x + b_{521}$ over $\mathbb{F}_{2^{521} - 1}$):

1. **Zero-Aliasing Sub-Prime Discrete Trapezoidal Reproducing Kernel & 1- / 2-Term Rational Lyapunov Bounds (`trapKernel_reproduces_walshRieszSum`, `trapKernel_prime_L1_subprime_le`, `walshRiesz_dyadic_L1_le_1term`, `walshRiesz_dyadic_L1_le_2term`, `prime_walshRiesz_L1_subprime_1term`, `prime_walshRiesz_L1_subprime_2term`):**
   - Pure finite-sum formalization (zero explicit `MeasureTheory` usage; note that embedded `BlockSquaring/WeilCharSumEngine.lean` imports standard Mathlib complex-analysis modules which transitively pull `Mathlib.MeasureTheory.*`).
   - Whenever $A = 2^{k+s-1} \le p$ ($s \ge 1$), the only integer multiple of $p$ in $(-A, A)$ is $0$, eliminating all mod-$p$ wrap-around aliasing and giving the exact sub-prime $L^1$ kernel constant $(2^s + 1)/(2^s - 1)$ — which equals $3$ at $s = 1$ and $5/3$ at $s = 2$, and strictly improves over the classical full-cube constant $5/3$ for $s \ge 3$ (approaching a $40\%$ reduction from below: $(5/3 - (2^s+1)/(2^s-1)) / (5/3) = 2/5 - 6/(5(2^s-1)) < 40\%$).
   - Both the 1-term rational Lyapunov bound ($\lambda_1 = 53/40$, $C_{w_1} = 9/7$) and the sharper 2-term Bernstein/Putinar-certified rational Lyapunov bound ($\lambda_2 = 1323/1000$, $C_{w_2} = 263/200$) are proved completely unconditionally.

2. **Universal 2-Shift Non-Squareness & Kernel-Verified Global Shift-Smoothness on `NIST P-521` & `secp256k1` (`weierstrass_cubic_shift_not_isSquare`, `p521_shift_resultant_no_roots`, `p521_cubic_ne_zero`, `p521_2shift_globally_smooth`, `p521_globallyShiftSmooth`, `secp256k1_shift_resultant_no_roots`, `secp256k1_cubic_ne_zero`, `secp256k1_2shift_globally_smooth`, `secp256k1_globallyShiftSmooth`, `shifted_cubic_finset_prod_not_isSquare`):**
   - Universal 2-shift non-squareness of $H(X) H(X + c)$ for every prime $p \ge 5$, every $(a, b) \in \mathbb{F}_p^2$, and every $c \neq 0$.
   - **Kernel-verified `NIST P-521` shift-resultant nonvanishing (via irreducibility of its two cubic factors `c³ - 9c ± s₀`):** over $\mathbb{F}_{2^{521}-1}$, the sextic shift-resultant factor $(c^3 - 9c)^2 - 27(4 - b_{521}^2)$ is itself **reducible** and factors as $(c^3 - 9c - s_0)(c^3 - 9c + s_0)$ (swapped by $c \mapsto -c$). Exact **`16 × 32 + 8 + 1 = 521` squarings** (16 checkpoints of 32 squarings, one 8-squaring step, and one 1-squaring step) plus an explicit Bézout inverse certify that $c^3 - 9c - s_0$ (and likewise $x^3 - 3x + b_{521}$) has no roots in $\mathbb{F}_{2^{521}-1}$ with default `maxRecDepth`.
   - Self-contained cubic non-residuosity certificates for $-1323$ and $-7$ mod `secp256k1_p` yield `secp256k1_globallyShiftSmooth` and zero 2-torsion (`secp256k1_cubic_ne_zero`).
   - Pure `AdjoinRoot` + formal-derivative proof (`shifted_cubic_finset_prod_not_isSquare`) that $\prod_{s \in S} H(X + s)$ is monic of degree $3|S|$ and never a square in $\mathbb{F}_p[X]$ for any nonempty $S \subseteq \mathbb{F}_p$ on any globally shift-smooth curve.

3. **General Constant-Degree-`d` Iterated Dyadic Block-Squaring & Helper-AND Collapse (`deg2_block_squaring_corr_le`, `deg_d_block_squaring_corr_le`, `deg3_block_squaring_corr_le`, `intThreshold_polyDeg_nat_ge`, `majOfPolyDeg_nat_ge`, `mcCircuit_helper_collapse_deg2`, `helperGateCount_nat_ge_of_deg2_corr`):**
   - Dyadic splitting $x = 2^r v + u$ drops `HasBoolDegLe (d + 1)` to `HasBoolDegLe d` via a single discrete derivative while doubling the shifted cubic product with guaranteed disjoint shifts in $[0, p)$ (zero shift collisions at every depth).
   - Straight-line `MCCircuit m 1` structural collapse (`mcCircuit_helper_collapse_deg2`): fixing at most $h = \text{mcCircuitHelperCount } C$ affine equations collapses every non-terminal helper AND gate to affine and every terminal AND gate (arbitrarily many!) to `HasBoolDegLe 2`, yielding $1 < 2^h \cdot \varepsilon_2$.

4. **Literal Full-Width Zero-Hypothesis Lower Bounds on Bitcoin `secp256k1` & `NIST P-521` (`isValid*_eq_true_iff`, 11 correlation bounds, 21 circuit floors, & `track34_master_capstone`):**

> **Threshold-Circuit Conventions (`BlockSquaring/Defs.lean`):** `ComputedByIntThresholdOfPolyDeg d W target` (`THR_W ∘ Poly_d`) and `ComputedByMajOfPolyDeg d s target` (`MAJ_s ∘ Poly_d`) require a **strictly positive signed margin** ($0 < \text{target}(x) \cdot \sum_i w_i (-1)^{q_i(x)}$ at every $x \in \{0,1\}^m$, so exact $0$ ties are excluded). Any constant bias term represented by a degree-$0$ constant polynomial is included in the integer weight budget $W = \sum |w_i|$ (or fan-in $s$ for unweighted `MAJ`).

### Certified Flagship Floors on Literal Bitcoin `secp256k1` ($y^2 = x^3 + 7$, $p = 2^{256} - 2^{32} - 977$)

| Target & Input Domain | Lyapunov Engine | Deg-`d` Correlation | `THR_W / MAJ ∘ Poly_d` Floor | Helper ANDs (`mcCircuitHelperCount`, Unlimited Free Terminal ANDs) | `Solution.lean` Theorem(s) |
| :--- | :---: | :---: | :---: | :---: | :--- |
| `isValidSecpXMod 255` (`[0, 2²⁵⁵) ⊂ [0, p)`) | 1-term (`53/40`) | `< 1/61` | **`≥ 62`** (`deg ≤ 2`) | **`h ≥ 6`** | `secp256k1_255_thr_poly2_ge_62`, `secp256k1_255_helper_ands_ge_6` |
| `isValidSecpXMod 255` (`[0, 2²⁵⁵) ⊂ [0, p)`) | 2-term (`1323/1000`) | `< 1/68` | **`≥ 69`** (`deg ≤ 2`) | **`h ≥ 7`** | `secp256k1_255_thr_poly2_ge_69`, `secp256k1_255_maj_poly2_ge_69`, `secp256k1_255_helper_ands_ge_7` |
| `isValidSecpXStrict` (full 256-bit, strict `x < p`) | 2-term (`1323/1000`) | `< 1/78` (incl. tail `≤ 2⁻²²²`) | **`≥ 79`** (`deg ≤ 2`) | **`h ≥ 7`** | `secp256k1_256_strict_thr_poly2_ge_79`, `secp256k1_256_strict_maj_poly2_ge_79`, `secp256k1_256_strict_helper_ands_ge_7` |
| `isValidSecpXMod 255` (`deg ≤ 3`) | 2-term (`1323/1000`) | `< 1/4` | **`≥ 5`** (`deg ≤ 3`) | — | `secp256k1_255_thr_poly3_ge_5` |
| `isValidSecpXStrict` (full 256-bit, `deg ≤ 3`) | 2-term (`1323/1000`) | `< 1/4` | **`≥ 5`** (`deg ≤ 3`) | — | `secp256k1_256_strict_thr_poly3_ge_5` |

### Certified Flagship Floors on Literal `NIST P-521` ($y^2 = x^3 - 3x + b_{521}$, $p = 2^{521} - 1$)

| Target & Input Domain | Lyapunov Engine | Deg-`d` Correlation | `THR_W / MAJ ∘ Poly_d` Floor | Helper ANDs (`mcCircuitHelperCount`, Unlimited Free Terminal ANDs) | `Solution.lean` Theorem(s) |
| :--- | :---: | :---: | :---: | :---: | :--- |
| `isValidP521XMod 520` (`[0, 2⁵²⁰) ⊂ [0, p)`) | 1-term (`53/40`) | `< 1/13642` | **`≥ 13,643`** (`deg ≤ 2`) | **`h ≥ 14`** | `p521_520_thr_poly2_ge_13643`, `p521_520_helper_ands_ge_14` |
| `isValidP521XMod 520` (`[0, 2⁵²⁰) ⊂ [0, p)`) | 2-term (`1323/1000`) | `< 1/17329` | **`≥ 17,330`** (`deg ≤ 2`) | **`h ≥ 15`** | `p521_520_thr_poly2_ge_17330`, `p521_520_maj_poly2_ge_17330`, `p521_520_helper_ands_ge_15` |
| `isValidP521XStrict` (full 521-bit, strict `x < p`) | 2-term (`1323/1000`) | `< 1/19928` (incl. tail `≤ 2⁻⁵²⁰`) | **`≥ 19,929`** (`deg ≤ 2`) | **`h ≥ 15`** | `p521_521_strict_thr_poly2_ge_19929`, `p521_521_strict_maj_poly2_ge_19929`, `p521_521_strict_helper_ands_ge_15` |
| `isValidP521XMod 520` (`deg ≤ 3`) | 1-term (`53/40`) | `< 1/40` | **`≥ 41`** (`deg ≤ 3`) | — | `p521_520_thr_poly3_ge_41` |
| `isValidP521XMod 520` (`deg ≤ 3`) | 2-term (`1323/1000`) | `< 1/44` | **`≥ 45`** (`deg ≤ 3`) | — | `p521_520_thr_poly3_ge_45` |
| `isValidP521XStrict` (full 521-bit, `deg ≤ 3`) | 2-term (`1323/1000`) | `< 1/47` | **`≥ 48`** (`deg ≤ 3`) | — | `p521_521_strict_thr_poly3_ge_48` |

> **Exact `track34_master_capstone` Contents:** `BlockSquaring.track34_master_capstone` bundles both curves' `GloballyShiftSmooth` and zero-2-torsion theorems (`p521_globallyShiftSmooth`, `p521_cubic_ne_zero`, `secp256k1_globallyShiftSmooth`, `secp256k1_cubic_ne_zero`) together with the strongest 2-term `THR_W ∘ Poly₂`, `THR_W ∘ Poly₃`, and `mcCircuitHelperCount` floors on both `secp256k1` (`m = 255` & `256` strict) and `NIST P-521` (`m = 520` & `521` strict). The four concrete unweighted `MAJ ∘ Poly₂` wrappers (`secp256k1_255_maj_poly2_ge_69`, `secp256k1_256_strict_maj_poly2_ge_79`, `p521_520_maj_poly2_ge_17330`, `p521_521_strict_maj_poly2_ge_19929`), the general degree-`d` majority theorem `majOfPolyDeg_nat_ge` (from which degree-3 `MAJ ∘ Poly₃` floors follow directly alongside the concrete degree-3 `THR_W ∘ Poly₃` exports), raw correlation ceilings, and 1-term Lyapunov floors are exported as separate headline theorems in `Solution.lean`.

---

## Honest Scope Qualifications & `set_option` Disclosure

1. **Strictly Degree-`≤ d` Polynomial Correlation (No Gowers $U^{d+1}$ Uniformity Claim):** This package bounds correlation against **every** degree-$\le d$ $\mathbb{F}_2$ Boolean polynomial (`HasBoolDegLe d q`), notably $d = 2, 3$ and general constant $d$ via `deg_d_block_squaring_corr_le`. It does **not** prove Gowers $U^{d+1}$ uniformity norm bounds — neither full-space $U^{d+1}$ nor low-bit restricted-subgroup $U^{d+1}$ (in particular, no restricted-subgroup $U^3$ claim is made).
2. **`NIST P-521` Shift-Resultant Nonvanishing (Reducible Sextic, Two Irreducible Cubic Factors):** Over $\mathbb{F}_{2^{521}-1}$, the sextic shift-resultant factor $(c^3 - 9c)^2 - 27(4 - b_{521}^2)$ is **reducible**, factoring into the two conjugate cubics $(c^3 - 9c - s_0)(c^3 - 9c + s_0)$. Nonvanishing is proved by certifying irreducibility of these two cubic factors via `16 × 32 + 8 + 1 = 521` squarings.
3. **Pure Finite-Sum Proof vs. Transitive `MeasureTheory` Import:** Every new Track 34 module uses strictly finite sums and zero explicit `MeasureTheory` declarations; embedded `BlockSquaring/WeilCharSumEngine.lean` imports standard Mathlib complex-analysis modules (`Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar`, `Mathlib.Analysis.Complex.Polynomial.Basic`, etc.) which transitively pull `Mathlib.MeasureTheory.*`.
4. **Threshold-Circuit Conventions:** `THR_W ∘ Poly_d` (`ComputedByIntThresholdOfPolyDeg`) and `MAJ_s ∘ Poly_d` (`ComputedByMajOfPolyDeg`) require strictly positive signed margin (ties excluded), and any degree-$0$ constant bias polynomial counts toward integer weight sum $W$ (or fan-in $s$).
5. **Honest Natural-Proofs Remark:** Small correlation against degree-$\le d$ $\mathbb{F}_2$ polynomials is a large property, while exhaustive truth-table verification over all degree-$\le d$ polynomials requires $2^{\Theta(m^d)}$ time — exceeding $\mathrm{poly}(2^m)$ for $d > 1$. Accordingly, we do **not** claim $\mathrm{poly}(2^m)$ constructivity for $d > 1$. Our concrete finite-width lower bounds apply strictly to restricted low-degree / bounded-helper classes (`THR_W/MAJ ∘ Poly₂`, `THR_W/MAJ ∘ Poly₃`, and bounded-helper-AND `MCCircuit`s), do not prove super-linear $\omega(m)$ total multiplicative complexity, and do not threaten PRFs in $\mathsf{TC}^0$ or $\mathsf{P/poly}$.
6. **Transparent `set_option` Disclosure (Every `.lean` File in the Package):**
   - `BlockSquaring.lean`: no `set_option` directives (umbrella re-export module).
   - `Audit.lean`: `autoImplicit false`, `relaxedAutoImplicit false`.
   - `Solution.lean`, `BlockSquaring/Defs.lean`, `BlockSquaring/KernelAndLyapunov.lean`, `BlockSquaring/ShiftSmoothness.lean`, `BlockSquaring/BlockSquaringEngine.lean`, `BlockSquaring/CircuitFloors.lean`: `autoImplicit false`, `relaxedAutoImplicit false`, `exponentiation.threshold 1024` (**zero `maxRecDepth`**, **zero `maxHeartbeats`**, **zero `linter.*`**).
   - `BlockSquaring/CurvePrimes.lean` & `Challenge.lean` (embedded Pocklington `secp256k1_p_prime` + Mathlib Lucas–Lehmer `p521_p_prime` field-primality setup): `autoImplicit false`, `relaxedAutoImplicit false`, `maxRecDepth 16384`, `exponentiation.threshold 2048` (**zero `maxHeartbeats`**).
   - `BlockSquaring/WeilCharSumEngine.lean` (embedded Stepanov–Weil character-sum engine from `bitcoin-taproot-full-e1`): `autoImplicit false`, `relaxedAutoImplicit false`, `maxRecDepth 65536` (**zero `maxHeartbeats`**).
   - **Zero `maxHeartbeats` overrides anywhere in the package.**

For complete mathematical proofs, citations, and the 60-theorem concordance table, see [`PROOF.md`](./PROOF.md).

---

## Package Layout (All `.lean` Files `< 6,000` Lines; All New Track 34 Modules `< 1,700` Lines)

| File | Lines | Role |
|---|---:|---|
| [`Challenge.lean`](./Challenge.lean) | `943` | Standalone pure-Mathlib4 statement interface (0 `sorry` in all 45 `definition_names` and 10 field-prime setup theorems; `sorry` stubs only on the 60 headline theorems; 0 witness leaks) |
| [`Solution.lean`](./Solution.lean) | `478` | Comparator solution root exporting complete kernel-checked proofs of all 60 headline theorems with 0 `sorry`, 0 `maxRecDepth`, 0 `maxHeartbeats`, and exact kernel match to `Challenge.lean` |
| [`Audit.lean`](./Audit.lean) | `255` | `#print axioms` + programmatic `Challenge` vs. `Solution` kernel equality, inductive-constructor, structure-projection, model-theorem, and foundation audit matching `comparator.json` 1-to-1 |
| [`BlockSquaring.lean`](./BlockSquaring.lean) | `9` | Library umbrella re-exporting all 7 pure-Mathlib4 submodules |
| [`BlockSquaring/Defs.lean`](./BlockSquaring/Defs.lean) | `232` | Shared public mathematical interface definitions in `namespace BlockSquaring` (0 `maxRecDepth`, 0 forbidden tokens) |
| [`BlockSquaring/KernelAndLyapunov.lean`](./BlockSquaring/KernelAndLyapunov.lean) | `1,328` | Finite-sum discrete Fejér/trapezoidal reproducing kernel, sub-prime zero-aliasing `L¹` bound, and 1-term (`53/40`) & 2-term (`1323/1000`) Bernstein/Putinar Lyapunov certificates (0 `maxRecDepth`, 0 forbidden tokens) |
| [`BlockSquaring/ShiftSmoothness.lean`](./BlockSquaring/ShiftSmoothness.lean) | `920` | Universal Bézout identities, universal 2-shift non-squareness, `16 × 32 + 8 + 1 = 521`-squaring `NIST P-521` cubic irreducibility, `secp256k1` cubic non-residuosity, and `AdjoinRoot` arbitrary-cardinality non-squareness (0 `maxRecDepth`, 0 forbidden tokens) |
| [`BlockSquaring/BlockSquaringEngine.lean`](./BlockSquaring/BlockSquaringEngine.lean) | `1,028` | `HasBoolDegLe`, dyadic block split & degree drop, `d = 1` Weil + Walsh–Riesz engine, universal `d = 2`, general constant-`d`, and explicit `d = 3` block-squaring correlation bounds (0 `maxRecDepth`, 0 forbidden tokens) |
| [`BlockSquaring/CircuitFloors.lean`](./BlockSquaring/CircuitFloors.lean) | `1,654` | `THR_W / MAJ ∘ Poly_d` correlation-to-size, `MCCircuit` helper-AND structural collapse, small-power rational arithmetic, strict full-width tails, all 11 correlation bounds, all 21 circuit floors, and `track34_master_capstone` (0 `maxRecDepth`, 0 forbidden tokens) |
| [`BlockSquaring/CurvePrimes.lean`](./BlockSquaring/CurvePrimes.lean) | `284` | Embedded pure-Mathlib4 Pocklington `secp256k1_p_prime` and Mathlib Lucas–Lehmer `p521_p_prime` field-primality certificates (`maxRecDepth 16384`, 0 `maxHeartbeats`) |
| [`BlockSquaring/WeilCharSumEngine.lean`](./BlockSquaring/WeilCharSumEngine.lean) | `5,102` | Embedded pure-Mathlib4 unconditional Stepanov–Weil character-sum engine from `bitcoin-taproot-full-e1` (`maxRecDepth 65536`, 0 `maxHeartbeats`) |
| [`verify_track34.py`](./verify_track34.py) | `767` | Standalone Python independent numerical, algebraic, helper-collapse, and package hygiene verifier (`python3 -W error -B`) |
| [`comparator.json`](./comparator.json) & [`formalization.yaml`](./formalization.yaml) | — | Comparator config (`enable_nanoda: true`, matching `Audit.lean` 1-to-1) and Palomar v0.4 metadata |

---

## Reproducible Verification

```bash
# 1. Build standalone Challenge interface (ONLY the 60 expected sorry warnings on headline theorems; 0 in definitions)
lake build Challenge

# 2. Build library, Solution, and Audit with warnings-as-errors (ZERO warnings)
lake build --wfail BlockSquaring Solution Audit

# 3. Run full kernel equality, inductive-constructor, and axiom audit (ZERO warnings)
lake env lean -DwarningAsError=true Audit.lean

# 4. Run independent numerical, algebraic, and hygiene verifier (ZERO warnings)
python3 -W error -B verify_track34.py
```

## License

Licensed under the Apache License, Version 2.0 (see [`LICENSE`](./LICENSE)).
