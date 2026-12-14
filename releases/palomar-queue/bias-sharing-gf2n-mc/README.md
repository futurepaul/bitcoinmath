# `bias-sharing-gf2n-mc`: Unrestricted Analytic Bias-Sharing Lower Bounds (`MC ≥ d + m + 1`) & Kernel-Verified `GF(2^n)` Corollaries

> **Lean Toolchain:** `leanprover/lean4:v4.36.0` · **Mathlib4:** `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
> **Verification Standard:** Self-contained, pure-Mathlib4 Lean 4 (`module`) package (`Challenge.lean`, `Solution.lean`, `Audit.lean`, `comparator.json`, `formalization.yaml`, plus independent verifier `verify_track25.py`). In `Solution.lean` and `BiasSharingGF2n/`, there are zero `sorry`, zero custom `axiom`, zero `native_decide`, and zero `maxHeartbeats` overrides (`Challenge.lean` contains only the 30 intentional `sorry` statement stubs verified against `Solution.lean` by `Audit.lean`, with zero `sorry` in definitions). All 30 headline theorems in `Solution.lean` (and all 60 public theorems across `BiasSharingGF2n/`) depend strictly on `[propext, Classical.choice, Quot.sound]` and pass `lake build Challenge`, `lake build --wfail BiasSharingGF2n Solution Audit`, and `lake env lean -DwarningAsError=true Audit.lean`.
> **Author & Methodology Disclosure:** Authored by Paul Miller with AI assistance and mechanically verified in the Lean 4.36.0 kernel (`Audit.lean`). Primary mathematical lineage (`cave-math`) and prior literature are credited explicitly below. Prior to external peer review (and pending reconciliation of MF-147 / Mirwald–Schnorr Theorem 4.6), results are stated as *proved and kernel-verified here* rather than claimed as an uncontested field-multiplication record.

---

## Abstract

This standalone pure-Mathlib4 Lean 4 package proves a **100% analytic, unrestricted arbitrary-depth non-quadratic Walsh-bias-sharing lower bound** (with **zero finite replay**, even at $m = 5$) for Boolean multiplicative complexity over both the `(AND, XOR, 1)` basis (`MCCircuit`) and the full 16-gate binary basis `B₂` (`B2Circuit`, counting nonlinear gates), proves **exact threshold sharpness** at both cutoffs ($m = 2$ and $m = 4$), and derives **Mirwald–Schnorr-independent unrestricted `GF(2^n)` multiplication lower bounds** across every $\mathbb{F}_2$-basis and every irreducible degree-$n$ modulus as corollaries.

The package exports **30 headline theorems** in `Solution.lean` against `Challenge.lean` (while keeping all **30 additional supporting/variant theorems** public in `BiasSharingGF2n.Proofs`, for all 60 public theorems of Track 25) across five groups:

### 1. Headline Result — General Unrestricted Non-Quadratic Bias-Sharing Theorems
- **Abstract product-program form (`IsProductProgram V p`):** Let $X$ be a nonempty finite domain, let $V \le S \le (X \to \mathbb{F}_2)$ be $\mathbb{F}_2$-linear subspaces, and let $F : \mathrm{Fin}\,d \to (X \to \mathbb{F}_2)$ ($d \ge 2$) satisfy:
  1. $F_i \in S$ for every $i \in \mathrm{Fin}\,d$,
  2. $F_0, \dots, F_{d-1}$ are **$\mathbb{F}_2$-linearly independent modulo $V$** (`∀ c, linComb c F ∈ V → c = 0`), and
  3. every $w \in S \setminus V$ satisfies the uniform Walsh bias cap
     $$\left|\sum_{x \in X} (-1)^{w(x)}\right| \le |X| \cdot 2^{-m} \qquad (\text{\texttt{HasBiasBound V S m}}).$$
  Then every abstract product program $p : \mathrm{Fin}\,G \to (X \to \mathbb{F}_2)$ above $V$ (`IsProductProgram V p`) covering $S$ (`S ≤ prefixSpan V p G`) requires:
  - **`G ≥ d + m - 1`** for all $d \ge 2$ (`sharing_program_ge_d_add_m_sub_1`);
  - **`G ≥ d + m`** for **all $d \ge 2, m \ge 3$** (`sharing_program_ge_d_add_m`);
  - **`G ≥ d + m + 1`** for **all $d \ge 2, m \ge 5$** (`sharing_program_ge_d_add_m_add_1`).
- **Concrete Boolean circuit form (`MCCircuit N d` and full 16-gate `B2Circuit N d`):** Specializing $X = \{0,1\}^N$, $V = \mathrm{affSubspace}\,N$, and $S = \mathrm{affSubspace}\,N \sqcup \mathrm{span}(F)$, let $F : \{0, 1\}^N \to \{0, 1\}^d$ ($d \ge 2$) be **any** (not necessarily quadratic) vector-valued Boolean map whose $d$ output coordinates are $\mathbb{F}_2$-linearly independent modulo `affSubspace N` and satisfy `HasBiasBound (affSubspace N) (affSubspace N ⊔ span(F)) m`. Then every unrestricted arbitrary-depth `MCCircuit N d` and every `B2Circuit N d` computing $F$ requires:
  - **`≥ d + m`** nonlinear gates for **all $d \ge 2, m \ge 3$** (`sharing_mcCircuit_ge_d_add_m`, `sharing_b2Circuit_nl_ge_d_add_m`);
  - **`≥ d + m + 1`** nonlinear gates for **all $d \ge 2, m \ge 5$** (`sharing_mcCircuit_ge_d_add_m_add_1`, `sharing_b2Circuit_nl_ge_d_add_m_add_1`).

### 2. Formal Threshold Sharpness Witnesses (Both Cutoffs Proved Exact)
- **`sharpness_m2_d2_three_ands` ($m = 2, d = 2$):** Explicit 3-AND `MCCircuit 6 2` (`3 = d + m - 1 < d + m`) whose outputs are $\mathbb{F}_2$-linearly independent modulo affine functions and whose nonzero output combinations have **maximum absolute Walsh bias $\le 2^{-2}$** (attained, with vanishing Walsh coefficients on inactive variables; non-bent, which suffices for sharpness of `HasBiasBound` at $m = 2$).
- **`sharpness_m4_d2_six_ands` ($m = 4, d = 2$):** Explicit 6-AND `MCCircuit 12 2` (`6 = d + m < d + m + 1`) whose outputs are $\mathbb{F}_2$-linearly independent modulo affine functions and whose nonzero output combinations have **maximum absolute Walsh bias $\le 2^{-4}$** (attained, with vanishing Walsh coefficients on inactive variables; non-bent, proving $m \ge 5$ is exact for `d + m + 1`).

### 3. Universal Quadratic-Map Polar-Rank Sharing Bridge
- **`quadMap_mcCircuit_ge_d_add_m` ($m \ge 3$) & `quadMap_mcCircuit_ge_d_add_m_add_1` ($m \ge 5$):** Any quadratic map $F : \{0, 1\}^N \to \{0, 1\}^d$ ($d \ge 2$) whose nonzero output combinations all have polar rank $\ge 2m$ satisfies linear independence modulo affine functions and `HasBiasBound` automatically via the self-contained quadratic Walsh-square identity `isQuad_walsh_sum_sq_eq` (no Dickson normal form required), forcing $\mathrm{MC}(F) \ge d + m$ ($m \ge 3$) and $\mathrm{MC}(F) \ge d + m + 1$ ($m \ge 5$).

### 4. Unrestricted Arbitrary-Depth `GF(2^n)` Multiplication Corollaries
Every nonzero $\mathbb{F}_2$-linear functional $\lambda : K \to_{\mathbb{F}_2} \mathbb{F}_2$ on any finite field $K \cong \mathrm{GF}(2^n)$ induces a bent quadratic form $\lambda(xy)$ with nondegenerate polar form (`fieldMulQuad_ker_eq_bot`), polar rank exactly $2n$ (`fieldMulQuad_quadRank_eq_two_n`), and constant Walsh magnitude $2^n$ (normalized bias identically $2^{-n}$, `fieldMulQuad_walsh_exact` / `fieldMulBool_walsh_exact`). Instantiating the sharing theorem with $d = m = n$ yields unrestricted arbitrary-depth lower bounds valid for **every $\mathbb{F}_2$-basis** (polynomial, normal, dual, tower-field; `fieldMulBool`), **every irreducible degree-$n$ modulus $P$** (`gf2nMul`), and Mathlib's canonical `GaloisField 2 n` (`gf2nGaloisMul`), in both `MCCircuit` and full 16-gate `B2Circuit`:

| Cryptographic / Algebraic Target | Previous `gf2n-aes-gcm-mc` Unrestricted Floor | `bias-sharing-gf2n-mc` Unrestricted Floor (`MCCircuit` & `B2Circuit`) | Headline Theorems |
|---|---|---|---|
| General `GF(2^n)`, $n \ge 3$ | `2n` ($3 \le n \le 9$); `2n - 1` ($n \ge 10$) | **`2n`** for **all $n \ge 3$** ($n \le 9$ cap removed) | `mc_fieldMulBool_ge_two_n`, `mc_gf2nMul_ge_two_n`, `mc_gf2nGaloisMul_ge_two_n`, `b2_nl_fieldMulBool_ge_two_n` |
| General `GF(2^n)`, $n \ge 5$ | `2n - 1` (general) / `2n` ($5 \le n \le 9$) | **`2n + 1`** for **all $n \ge 5$** | `mc_fieldMulBool_ge_two_n_add_1`, `mc_gf2nMul_ge_two_n_add_1`, `mc_gf2nGaloisMul_ge_two_n_add_1`, `b2_nl_fieldMulBool_ge_two_n_add_1`, `b2_nl_gf2nMul_ge_two_n_add_1`, `b2_nl_gf2nGaloisMul_ge_two_n_add_1` |
| `GF(2^5)` ($X^5 + X^2 + 1$) | `10` | **`11`** | `mc_gf2_5_ge_11` |
| **AES `GF(2^8)`** ($X^8 + X^4 + X^3 + X + 1$) | `16` | **`17`** | `mc_aes_gf2_8_ge_17`, `b2_nl_aes_gf2_8_ge_17` |
| **GCM `GF(2^{128})`** | `255` | **`257`** | `mc_gcm_gf2_128_ge_257`, `b2_nl_gcm_gf2_128_ge_257` |
| **NIST B-233 `GF(2^{233})`** | `465` | **`467`** | `mc_nist_b233_ge_467`, `b2_nl_nist_b233_ge_467` |
| **NIST B-283 `GF(2^{283})`** | `565` | **`567`** | `mc_nist_b283_ge_567`, `b2_nl_nist_b283_ge_567` |

*(Additional basis-independent and arbitrary-irreducible-modulus variants for AES, GCM, NIST B-233, and NIST B-283 remain public in `BiasSharingGF2n.Proofs`.)*

---

## Literature Context & Honest Reconciliation with MF-147 / Mirwald–Schnorr

### Reconciliation with MF-147 and Mirwald–Schnorr (1992)
- **MF-147** (`https://slopdealer.com/research/papers/mf-147/`, Sep 4, 2026) publicly claimed an unrestricted lower bound $\mathrm{MC}(\mathrm{GF}(2^n)) \ge \lceil 5n/2 \rceil - 2$, describing a trace non-degeneracy argument; companion notes in the same series (`MF-144`, `MF-145`, `MF-146`), notably `MF-145`, explicitly invoke **Mirwald & Schnorr (1992)**, *"The multiplicative complexity of quadratic boolean forms"*, *Theoretical Computer Science* 102(2):307–328 ([`doi:10.1016/0304-3975(92)90235-8`](https://doi.org/10.1016/0304-3975(92)90235-8)), Theorem 4.6 (pp. 323–324) to derive the two-output sharing step underlying that bound.
- Two substantive qualifications prevent treating MF-147 as a settled benchmark without reconciliation:
  1. MF-147's archived evidence bundle contains an unrelated report rather than the claimed proof; and
  2. Mirwald–Schnorr Theorem 4.6 (invoked in the companion `MF-145` argument) appears to assume that eliminating variables from a second residual quadratic form leaves the first quadratic form unchanged — a step that is problematic when the first form has full polar rank $2n$ (as every nonzero `GF(2^n)` output functional does).
- **Positioning of `bias-sharing-gf2n-mc`:** Accordingly, we do **not** claim an uncontested new unrestricted `GF(2^n)` field-multiplication record until MF-147 and Mirwald–Schnorr Theorem 4.6 are reconciled. Instead, the distinctive strengths of this package are:
  1. **100% kernel-verified in Lean 4** (zero `sorry` in `Solution.lean` and `BiasSharingGF2n/`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`);
  2. **Completely independent of Mirwald–Schnorr** (using backward expansion, rank-$\le 3$ classification, and simultaneous-flip averaging, 100% analytic with zero finite replay); and
  3. **Valid for arbitrary non-quadratic Boolean maps** satisfying a uniform Walsh bias cap, not merely quadratic forms.

### Prior Literature & Attribution (Exact Model Scopes)

| Prior Work | Exact Scope & Contribution | Relationship to `bias-sharing-gf2n-mc` |
|---|---|---|
| `cave-math` notes (`stability/rank/README.md`, `stability/sharing/README.md`, unrefereed, audited read-only) | Primary mathematical source for the helper/terminal scan, modified backward expansion, Key Count formula $p(y) = 2^{-r_y}$, single-expression rank-$\le 3$ classification, and simultaneous-flip pairing argument | Adapted and formalized 100% analytically in Lean 4 (zero `replay.py` finite replay even at $m = 5$), incorporating two audit tightenings: unified $a < h$ post-first-terminal helper handling and direct $r = 3$ short-support impossibility under `score ≥ 1/2` / combined singleton multiplicity $M_1 \ge 5$ |
| Winograd (1976/1977, *Math. Systems Theory* 10:169–180, [`doi:10.1007/BF01683270`](https://doi.org/10.1007/BF01683270)); Fiduccia & Zalcstein (1977, *J. ACM* 24(2):311–331, [`doi:10.1145/322003.322014`](https://doi.org/10.1145/322003.322014)); Winograd (1979, *Theor. Comput. Sci.* 8(3):359–377, [`doi:10.1016/0304-3975(79)90017-3`](https://doi.org/10.1016/0304-3975(79)90017-3)) | **Bilinear** multiplicative complexity lower bound $2n - 1$ for multiplication modulo an irreducible degree-$n$ polynomial, with Winograd (1979) characterizing exact $2n - 1$ equality over extension fields | Bilinear complexity restricts gates to bilinear products $L(x)\cdot R(y)$; our `MCCircuit` / `B2Circuit` models allow unrestricted non-bilinear `AND`s ($x_i x_j$, $y_i y_j$, higher-degree intermediates) of arbitrary depth |
| Schnorr (1989, *AAECC-6*, LNCS 357:45–58, [`doi:10.1007/3-540-51083-4_47`](https://doi.org/10.1007/3-540-51083-4_47)); Boyar, Peralta & Pochuev (2000, *Theor. Comput. Sci.* 235(1):43–57, [`doi:10.1016/S0304-3975(99)00182-6`](<https://doi.org/10.1016/S0304-3975(99)00182-6>)) | Foundational unrestricted $(\wedge, \oplus, 1)$ multiplicative complexity model and lower bounds (degree bound, quadratic functions, symmetric/predicate bounds) | Foundations of the unrestricted `MCCircuit` model formalized in `BiasSharingGF2n/Model.lean` |
| Mirwald & Schnorr (1992, *Theor. Comput. Sci.* 102(2):307–328, [`doi:10.1016/0304-3975(92)90235-8`](<https://doi.org/10.1016/0304-3975(92)90235-8>)) | Exact single-output quadratic characterization $\mathrm{MC}(f) = \mathrm{rank}(M_f)/2$; Theorem 4.6 invoked in the related `MF-145` note | See reconciliation above; our proof is completely independent of Mirwald–Schnorr |
| Find, Golovnev, Hirsch & Kulikov (2016, *FOCS 2016*, pp. 89–98, [`doi:10.1109/FOCS.2016.19`](https://doi.org/10.1109/FOCS.2016.19)) | Proves a $(3 + 1/86)n - o(n)$ **total gate-count** lower bound over full $B_2$ for an explicit single-output affine disperser | Distinct metric (total $B_2$ gates, not multiplicative complexity of `GF(2^n)` multiplication) |
| Boyar & Find (2018, *Theor. Comput. Sci.* 720:36–46, [`doi:10.1016/j.tcs.2018.02.023`](https://doi.org/10.1016/j.tcs.2018.02.023)) | Vector-valued Boolean `MC`: coding-theoretic bounds apply to **restricted** (degree-2 / depth-1 multiplicative) circuits; general explicit unrestricted lower bound is $2n - 3$ for another vector-valued function | Establishing unrestricted `GF(2^n)` floors $2n - 1$, $2n$, and $2n + 1$ requires additional arguments beyond depth-1 coding bounds |
| Cenk, Hasan & Negre (2014, *IEEE Trans. Computers* 63(9):2273–2287, [`doi:10.1109/TC.2013.105`](https://doi.org/10.1109/TC.2013.105)); Cenk & Hasan (2015, *J. Cryptogr. Eng.* 5(4):289–303, [`doi:10.1007/s13389-015-0101-6`](https://doi.org/10.1007/s13389-015-0101-6)); Find & Peralta (2019, *IEEE Trans. Computers* 68(4):624–630, [`doi:10.1109/TC.2018.2874662`](https://doi.org/10.1109/TC.2018.2874662)) | Subquadratic **upper-bound** circuits for binary polynomial / `GF(2^n)` multiplication (e.g., 24-AND `GF(2^8)` upper bound in `gf2n-aes-gcm-mc`) | Complementary upper-bound context |
| Yuki Obuchi ([`ObuchiYuki/quadratic-mc-gap`](https://github.com/ObuchiYuki/quadratic-mc-gap)) | Investigates the multiplicative-complexity gap between restricted quadratic/bilinear constructions and unrestricted Boolean circuits for quadratic systems | Related context on restricted vs. unrestricted quadratic complexity |
| Existing `gf2n-aes-gcm-mc` package in this repository | Unrestricted `2n - 1` ($n \ge 1$), unrestricted `2n` ($3 \le n \le 9$, AES $\ge 16$), and `deg ≤ 2`-restricted coding bounds (AES $\ge 20$, GCM $\ge 425$, B-233 $\ge 790$, B-283 $\ge 964$) | `BiasSharingGF2n/Model.lean` aligns with `gf2n-aes-gcm-mc/ChallengeModel.lean` while removing the $n \le 9$ cap and upgrading unrestricted floors to $2n + 1$ for all $n \ge 5$ |

---

## Audit Tightenings & Independent Computational Verification (`verify_track25.py`)

Two substantive mathematical tightenings discovered during adversarial audit are proved directly inside the Lean 4 kernel and cross-checked by [`verify_track25.py`](./verify_track25.py):

1. **Unified handling of helpers appearing after terminal gate 1 ($a < h$):** In `TwoTargetData`, expression 1's coefficients `c₁, uT₁, vT₁` vanish on helper indices $j \ge a$, so `usedMap_supp_lt` guarantees expression 1's backward expansion touches only pre-terminal helpers $< a$ (whose affine offsets lie in $V$), while coordinates $j \ge a$ are automatically forced to $1$ (missing) in $Y_1$. Exhaustive verification across all `7,650` canonical $h = 5$ maps (`2,608,650` coset evaluations) confirms $a \le 3$ always has `score ≤ 1/4 < 1/2` (`0` survivors) and all `51` survivors at $a = 4$ are deterministically $Y_1 = e_4$ (handled automatically as `ExprClass.nonExcShort` in Lean with zero $a = h$ assumption).
2. **Strengthened $r = 3$ short-support impossibility (`r3_short_not_two_singletons`):** When $r = 3$, $p(0) > 0$, no long mask is reachable, **and combined singleton multiplicity satisfies $M_1 \ge 5$ (forced by `score ≥ 1/2`, since $2 M_2 \le 4 \Rightarrow M_2 \le 2$ and $1 + M_1 + M_2 = 8$)**, $|I| = 2$ is impossible; hence every $r = 3$ short survivor with `score ≥ 1/2` has $|I| = 3$ and support size $\le 3$ (verified on all `84` survivors at $h = 4$ and all `336` at $h = 5$). Without the `score ≥ 1/2` / $M_1 \ge 5$ hypothesis, $|I| = 2$ can occur (e.g., at $h = 5, r = 3, \mathrm{score} = 13/32$).
3. **Zero finite replay needed even at $m = 5$:** All `7,650` canonical $h = 5$ maps (`5,681` survivors, `40,206` pairs) are closed by the exact analytic 9-case dispatch in `td_helpers_ge_m_add_1`, and `audit_long_short_inside_branch()` actively exercises the `supp(L) ⊆ U_short` ($|U_{\text{short}}| = 3$) branch.

For the complete self-contained mathematical exposition and theorem concordance, see [`PROOF.md`](./PROOF.md).

---

## Package Layout

| File | Role |
|---|---|
| [`Challenge.lean`](./Challenge.lean) | Standalone pure-Mathlib4 statement interface (60 audited definitions/structures/projections/inductives and 30 `sorry`-stubbed headline theorems, zero proof hints) |
| [`Solution.lean`](./Solution.lean) | Comparator solution root proving all 30 headline theorems from `BiasSharingGF2n` with zero `sorry` |
| [`Audit.lean`](./Audit.lean) | `#print axioms` and programmatic `Challenge` vs. `Solution` kernel equality, inductive-constructor, and foundation audit |
| [`BiasSharingGF2n.lean`](./BiasSharingGF2n.lean) | Library umbrella re-exporting `Model`, `ExpansionAndClassify`, and `SharingAndGF2n` |
| [`BiasSharingGF2n/Model.lean`](./BiasSharingGF2n/Model.lean) | Shared `MCCircuit`, `B2Circuit`, `IsProductProgram`, `affSubspace`, `HasBiasBound`, `IsQuad`/`polarForm`/`quadRank`, `fieldMulBool`, `gf2nMul`, `gf2nGaloisMul`, `polyGF32`, and `polyAES` definitions matching `Challenge.lean` identically |
| [`BiasSharingGF2n/ExpansionAndClassify.lean`](./BiasSharingGF2n/ExpansionAndClassify.lean) | Helper/terminal decomposition, master modified backward expansion, simultaneous-flip identities, Key Count formula $p(y) = 2^{-r_y}$, strict singleton pivot budget, rank-$\le 3$ bound, strengthened $r = 3$ short-support lemma, and 3-way single-expression classification |
| [`BiasSharingGF2n/SharingAndGF2n.lean`](./BiasSharingGF2n/SharingAndGF2n.lean) | `B2Circuit → MCCircuit` simulation, pure-`ℕ` irreducibility certificates for `polyGF32` and `polyAES`, analytic 9-case pairing contradiction (`d + m`, `d + m + 1`), quadratic polar-rank Walsh-bias bridge, `GF(2^n)` bent equality, cryptographic floors, and formal sharpness witnesses |
| [`verify_track25.py`](./verify_track25.py) | Independent Python audit script (`python3 -W error -B verify_track25.py`) |
| [`comparator.json`](./comparator.json) & [`formalization.yaml`](./formalization.yaml) | `lake comparator` (`enable_nanoda: true`, `"definition_names": []`) and Palomar v0.4 metadata |

---

## Building and Verifying

```bash
# 1. Fetch Mathlib4 cache (optional)
lake exe cache get

# 2. Build Challenge (30 intentional sorry stubs on the headline theorems only)
LEAN_NUM_THREADS=1 lake build Challenge

# 3. Build BiasSharingGF2n, Solution, and Audit with warnings-as-errors (zero warnings)
LEAN_NUM_THREADS=1 lake build --wfail BiasSharingGF2n Solution Audit

# 4. Run Audit.lean directly with warnings-as-errors
LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true Audit.lean

# 5. Run the independent Python verification suite
python3 -W error -B verify_track25.py
```

For Comparator / Nanoda replay (when `comparator` is installed on `PATH`):

```bash
export PATH="$(dirname "$(elan which lean)"):$PATH"
lake comparator
```

## License

Licensed under the Apache License, Version 2.0 (see [`LICENSE`](./LICENSE)).
