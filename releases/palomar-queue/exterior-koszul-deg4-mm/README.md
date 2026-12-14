# `exterior-koszul-deg4-mm`: Pointwise-Sharp General-`s` `4s + 2` Exterior 4-Form Koszul Rigidity, Universal `𝔽_{2^s}^4` Galois Family, Unstructured `(2, 2)` Degree-4 `MM_n` Collapse, & Exact `4r² + 8r + 2` `polarForm` Wall

> **Lean Toolchain:** `leanprover/lean4:v4.36.0` · **Mathlib4:** `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
> **Verification Standard:** Self-contained, pure-Mathlib4 Lean 4 (`module`) package (`Challenge.lean`, `Solution.lean`, `Audit.lean`, `comparator.json`, `formalization.yaml`, plus independent verifier `verify_track35.py`). In `Solution.lean` and `ExteriorKoszulDeg4/`, there are zero `sorry`, zero custom `axiom`, zero `native_decide`, and zero `maxHeartbeats` overrides (`Challenge.lean` contains only the 30 intentional `sorry` statement stubs verified against `Solution.lean` by `Audit.lean`, with zero `sorry` in definitions). All 30 headline theorems in `Solution.lean` depend strictly on `[propext, Classical.choice, Quot.sound]` and pass `lake build Challenge`, `lake build --wfail ExteriorKoszulDeg4 Solution Audit`, and `lake env lean -DwarningAsError=true Audit.lean`.
> **Author & Methodology Disclosure:** Authored by Paul Miller with AI assistance and mechanically verified in the Lean 4.36.0 kernel (`Audit.lean`). Prior literature is credited explicitly below. Prior to external peer review, results are stated as *proved and verified here* rather than claimed as peer-reviewed priority results.

---

## Abstract

This standalone pure-Mathlib4 Lean 4 package establishes **pointwise-sharp general-`s` exterior 4-form Koszul rigidity over $\mathbb{F}_2$** at exact minimum symplectic rank $4s + 2$ (matched pointwise at $4s$ for every $s \ge 1$ by an explicit universal Galois obstruction family over $\mathbb{F}_{2^s}^4$), uses it to eliminate **unstructured arbitrary-rank `(2, 2)` degree-4 gates** from binary matrix-multiplication circuits (in the `deg4GateCount ≤ t₄` gate-count variant under `IsDeg3OrUnstructured22Program`), and proves the **exact `4r² + 8r + 2` two-argument `polarForm` rank wall** for the product of two disjoint canonical symplectic bent quadratics on $4r$ variables.

The package exports **30 headline theorems** in [`Solution.lean`](./Solution.lean) against [`Challenge.lean`](./Challenge.lean) (together with **6 public supporting theorems** and **9 embedded foundational `RM(3)` / `MM_n` theorems** in `ExteriorKoszulDeg4.Proofs`) across four pillars:

### 1. Exact Algebraic Bridge (`RM(3)` $\leftrightarrow$ $\Lambda^4$)
1. **`quad_mul_deg4_part_eq_wedge`:** For any quadratics $q_1, q_2 : E \to \mathbb{F}_2$ (`IsDegLe 2`) with alternating polar forms $B_1, B_2$, the 4th iterated discrete derivative satisfies
   $$D_{v_1, v_2, v_3, v_4}(q_1 \cdot q_2)(x) = (B_1 \wedge B_2)(v_1, v_2, v_3, v_4).$$
2. **`quad_mul_isDegLe3_iff_wedge_zero` & `sum_quad_mul_isDegLe3_iff_syzygy`:** A single product $q_1 q_2$ — and more generally any $s$-term sum $\sum_{i=1}^s q_i r_i$ of products of quadratics — has algebraic degree $\le 3$ (`IsDegLe 3`) **if and only if** $\sum_{i=1}^s B_{q_i} \wedge B_{r_i} = 0$ identically in $\Lambda^4(E)$.

### 2. Pointwise-Sharp General-`s` Exterior 4-Form Koszul Rigidity (`4s + 2`) & Universal `𝔽_{2^s}^4` Galois Family
3. **Three-Step Elementary Linear-Algebra Engine at `min_rank ≥ 2s + 2`:**
   - **`exterior_threeForm_contraction_rigidity` (Lemma L1):** $\sum \alpha_i \wedge \Omega_i = 0$ in $\Lambda^3(H)$ forces $\alpha_1 = \dots = \alpha_s = 0$.
   - **`local_span_implies_global_span` (Lemma L2):** Self-contained binary two-preimage union-bound proof that pointwise span membership $\forall v,\, Tu(v) \in \operatorname{span}\{T_j(v)\}$ implies global span membership $Tu \in \operatorname{span}\{T_j\}$ (cf. de Seguins Pazzis 2014, Theorem 1.4).
   - **`exterior_wedge_pair_symmetric_of_sum_zero` & `exterior_wedge_pair_linear_independent` (Lemma L3):** $\sum_{i, j} \alpha_{i,j} (\omega_i \wedge \omega_j) = 0$ forces $\alpha_{i,j} = \alpha_{j,i}$, and the $\binom{s}{2}$ wedge products $\{\omega_i \wedge \omega_j : i < j\}$ are linearly independent in $\Lambda^4(E)$.
4. **General-`s` Koszul Rigidity & Exact Syzygy Dimension (`exterior_4form_koszul_rigidity_on`, `exterior_4form_koszul_rigidity_general_s`, `exterior_4form_koszul_rigidity_s1`, `exterior_4form_koszul_rigidity_s2`, `finrank_syzygySubmodule_eq`):** For **every** $s \in \mathbb{N}$, whenever every nonzero $\mathbb{F}_2$-linear combination of $\omega_1, \dots, \omega_s$ has symplectic rank $\ge 4s + 2$, every 4-form syzygy $\sum_{i=1}^s \omega_i \wedge u_i = 0$ is Koszul-trivial ($u_i = \sum_j \alpha_{i,j} \omega_j$ with symmetric $\alpha$), and
   $$\dim_{\mathbb{F}_2} \operatorname{syzygySubmodule}(\omega) = \frac{s(s + 1)}{2}.$$
   Specializes to $s = 1$ ($\operatorname{rank} \ge 6 \Rightarrow u = 0 \lor u = \omega$) and $s = 2$ ($\min \operatorname{rank} \ge 10$, $\dim = 3$). *(Note: `exterior_4form_koszul_rigidity_s1` and `exterior_4form_koszul_rigidity_s2` prove the forward implication; the converses follow separately from `ExteriorKoszulDeg4.Proofs.isFourFormSyzygyOn_of_isKoszulSyzygyOn`.)*
5. **Universal Sharp Galois Obstruction Family & Exact Threshold Dichotomy (`galois_obstruction_family_general_s`, `s1_f2_4_counterexample_rank4`, `s2_f4_4_counterexample_rank8`, `s3_f8_4_counterexample_rank12`, `exterior_4form_koszul_threshold_exact_dichotomy`):** Constructed via Mathlib's `GaloisField 2 s` on $K^4 \cong \mathbb{F}_2^{4s}$ for **every** $s \ge 1$: explicit $\omega, u : \operatorname{Fin} s \to \operatorname{Alt2Form}(4s)$ with every nonzero $\mathbb{F}_2$-combination of $\omega$ having exact full rank **$4s$**, yet forming a non-Koszul 4-form syzygy. Lean proves $u_0$ is nonzero and singular ($\operatorname{rank}(u_0) < 4s$, already ruling out Koszulness), while [`verify_track35.py`](./verify_track35.py) additionally checks $\operatorname{rank}(u_0) = 2s$ for $s = 1, 2, 3, 4$. Together with the positive theorem, this establishes the **pointwise-sharp transition** between $4s$ and $4s + 2$ for every $s \ge 1$.

### 3. Unstructured Arbitrary-Rank `(2, 2)` Degree-4 `MM_n` Collapse (`deg4GateCount ≤ t₄` Variant)
6. **`unstructured_deg4_collapse_to_deg3_subspace`:** Every `MCProgram N m` satisfying `IsDeg3OrUnstructured22Program P` with `deg4GateCount P ≤ t₄` (**unrestricted symplectic rank!**) collapses on a subspace $W_1 \le \mathbb{F}_2^N$ of codimension $\le 2 t_4^2 + 3 t_4$ to a pure degree-$\le 3$ program $P'$ with $\operatorname{degQuotDimOn}(P', 2, W_1) \le \operatorname{degQuotDim}(P, 2)$ reproducing every globally degree-$\le 3$ affine wire combination of $P$ on $W_1$.
7. **`track35_unstructured_deg4_mm_peeling_tight` & `track35_unstructured_deg4_mm_peeling`:** Feeding $P'$ into the embedded self-contained `RM(3)` non-erasure 1-cut peeling engine and output-only bi-polar bridge yields unconditionally for every `MCCircuit` $C$ computing `f2MM n` under `IsDeg3OrUnstructured22Program C.program` and `deg4GateCount C.program ≤ t₄`:
   $$R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n - \lfloor\sqrt{d_2(C) + 2 t_4^2 + 3 t_4}\rfloor}\right) \;\le\; 3150 \cdot C.\mathrm{mcSize}$$
   and the numerical corollary $R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n - \lfloor\sqrt{d_2(C) + 4 t_4^2 + 2 t_4}\rfloor}\right) \le 3150 \cdot C.\mathrm{mcSize}$ (where $2 t_4^2 + 3 t_4$ is an **improved upper bound** over $4 t_4^2 + 2 t_4$, not a proved optimal codimension).
8. **`track35_unstructured_deg4_mm_linear_scale`:** Whenever $\mathrm{num} < \mathrm{den}$ and $\mathrm{den} \cdot (d_2(C) + 2 t_4^2 + 3 t_4) \le \mathrm{num} \cdot n^2$, unconditionally extracts $c \ge \lfloor ((\mathrm{den} - \mathrm{num}) \cdot n) / (2 \cdot \mathrm{den}) \rfloor$ with $R_{\mathbb{F}_2}(\mathrm{MM}_c) \le 3150 \cdot C.\mathrm{mcSize}$; for any fixed gap $\varepsilon = 1 - \mathrm{num}/\mathrm{den} > 0$ — **for example**, $d_2(C) \le (1 - \varepsilon') n^2$ with $t_4 = o(n)$, or even $t_4 = \Theta(n)$ such as $d_2(C) = 0$ and $t_4 = \lfloor n / 4 \rfloor$ — this yields linear-scale $\Omega(n)$ extraction.

### 4. Degree-4 Gate Anatomy & Exact `4r² + 8r + 2` `polarForm` Wall
9. **`fourier_quad_prod_four_term_field` & `walsh_quad_prod_four_term_sum`:** Exact 4-term Fourier identity $(-1)^{a b} = \frac{1}{2}(1 + (-1)^a + (-1)^b - (-1)^{a+b})$ over every field of characteristic $\ne 2$, and the exact 4-term Walsh correlation identity over $\mathbb{Z}$.
10. **`sympQuad_wt_exact`, `disjointBentQuartic_wt_exact`, `disjointBentQuartic_strict_quarter_weight`, `disjointBentQuartic_bias_exact_int`:** For the canonical Dickson-form symplectic bent quadratic `sympQuad r` on $2r$ variables and the **product of two disjoint bent quadratics** `disjointBentQuartic r` on $4r$ variables ($r \ge 1$; note `disjointBentQuartic r` itself is not a bent function):
    $$\operatorname{wt}(f_r) = \bigl(2^{2r-1} - 2^{r-1}\bigr)^2 < 2^{4r-2}, \qquad \mathbb{E}\bigl[(-1)^{f_r}\bigr] = \frac{1}{2} + 2^{-r} - 2^{-(2r+1)} > \frac{1}{2}.$$
11. **`disjointBentQuartic_polarForm_rank_le`, `disjointBentQuartic_polarForm_rank_ge`, `deg4_gate_anatomy_and_polarform_rank_exact`:** Exact equality for the separable $\mathbb{F}_2$-rank of the two-argument polar form for every $r \ge 1$:
    $$\operatorname{rank}_{\mathrm{sep}}\!\bigl(\operatorname{polarForm}(\mathrm{disjointBentQuartic}\; r)\bigr) \;=\; 4r^2 + 8r + 2,$$
    ruling out naive $O(1)$ single-gate two-argument `polarForm` rank at degree 4 and motivating the algebraic elimination in Section 3.

---

## Literature Positioning & Honest Scope Disclosure

| Prior Work | Contribution Credited | Relationship to `exterior-koszul-deg4-mm` |
|---|---|---|
| Clément de Seguins Pazzis (2014), *On the minimal rank in non-reflexive operator spaces over finite fields*, [`arXiv:1406.3367`](https://arxiv.org/abs/1406.3367), Theorem 1.4 | Establishes algebraic reflexivity of spaces of operators over finite fields under the stronger bound $\operatorname{min\_rank} > 2s - 2$ | `local_span_implies_global_span` gives a self-contained elementary binary two-preimage union-bound proof at $\operatorname{min\_rank} \ge 2s + 2$, directly matching the $2s + 2$ threshold needed by Lemmas L1 and L3 after codimension-$s$ contraction from $4s + 2$ |
| Timothy Hodges, Christophe Petit, & Jacob Schlather (2014), *First Fall Degree and Weil Descent*, *Finite Fields and Their Applications* 30, Def. 2.1, Thms 3.3 & 5.1 | Weil-descent precedent for nontrivial degree-4 relations arising from quadratic forms over extension fields $\mathbb{F}_{2^s}$ | `galois_obstruction_family_general_s` constructs an explicit 4-form syzygy witness over Mathlib's `GaloisField 2 s` for every $s \ge 1$ at exact $\operatorname{min\_rank} = 4s$, paired directly with our positive rigidity theorem at $4s + 2$ |
| Verónica Crispin Quiñonez, Samuel Lundqvist, & Gleb Nenashev (2018), *On ideals generated by two generic quadratic forms in the exterior algebra*, [`arXiv:1803.08918`](https://arxiv.org/abs/1803.08918) | Studies related syzygy phenomena in the generic complex skew-symmetric pencil setting | Differs from our universal deterministic minimum-rank theorem over $\mathbb{F}_2$; we make no unverified global priority claim for the general-$s$ positive theorem over $\mathbb{F}_2$ |
| Claude Carlet, *Boolean Functions for Cryptography and Coding Theory* | Classical Dickson normal form and quadratic Boolean weights | Underlies `sympQuad r`; our `sympQuad_wt_exact` proves the exact Walsh sum and Hamming weight self-contained by induction on $r$ |
| Yuki Obuchi (`ObuchiYuki/quadratic-mc-gap`) & Yu Yoshimuta (`my-name-is-yu/math`) | Track 23 `RM(3)` four-fiber quarter-weight flattening and degree-quotient wire invariant (`degQuotDim`) | Embedded cleanly in `ExteriorKoszulDeg4/RM3Peeling.lean` as the degree-3 backend after degree-4 collapse |
| Avi Wigderson & Jeroen Zuiddam (2025 survey, *Asymptotic Spectra: Theory, Applications and Extensions*, [Theorem 11.12, p. 110](https://www.math.ias.edu/~avi/PUBLICATIONS/Wigderson_Zuiddam_Final_2025.pdf#page=110)); Josh Alman & Baitian Li (CCC 2026, *Asymptotic Rank Speedup Theorems, Revisited*, [§5.4](https://drops.dagstuhl.de/storage/00lipics/lipics-vol383-ccc2026/html/LIPIcs.CCC.2026.36/LIPIcs.CCC.2026.36.html)); Volker Strassen (1987); Claus-Peter Schnorr (1989) | Classical large-field Strassen compression, contemporary matrix compression (§5.4), bilinear tensor rank, and Boolean multiplicative-complexity circuits | Refined over every field $K$ (including $\mathbb{F}_2$) in `ExteriorKoszulDeg4/MMBase.lean` and coupled to `MCCircuit` via the output-only bi-polar bridge |

### Honest Scope & Explicit Boundaries

1. **Exact `IsDeg3OrUnstructured22Program` Two-Branch Predicate & 4-Bit Boundary Witness:**
   - Every gate $g < m$ must possess an equivalent factorization $u \cdot v$ through earlier wires $< N + g$ that is **either** (a) a degree-$\le 3$ output whose **both** operands $u, v$ also have degree $\le 3$, **or** (b) a product of two degree-$\le 2$ operands $u, v$ with genuinely **unrestricted symplectic rank**.
   - Quartic wires **may** feed later `AND` gates whenever such an equivalent factorization exists (e.g., via a cancelling affine combination of degree $\le 3$), whereas arbitrary nonlinear quartic reuse producing a cubic gate without a degree-$\le 3$ earlier-wire factorization is **excluded** — concrete 4-bit boundary witness (verified on all 16 inputs in [`verify_track35.py`](./verify_track35.py)):
     $$A = ab, \quad B = cd, \quad G = AB, \quad H = (G + 1 + A)(c + d + B) = c + d + cd + abc + abd$$
     ($\deg H = 3$, yet the left factor has degree $4$ and no degree-$\le 3$ earlier-wire factorization exists in that basis). Pure `(1, 3)` gates without an equivalent `(2, 2)` factorization are likewise outside this predicate (handled separately by `IsAffineSteppedAbove 3` in companion package `mm-beyond-half-rm3`).
2. **Gate-Count Variant (`deg4GateCount ≤ t₄`) vs. Open Quotient-Dimension Variant (`degQuotDim P 3 ≤ t₄`):**
   - This package formalizes the **`deg4GateCount C.program ≤ t₄`** gate-count variant. The quotient-dimension variant `degQuotDim C.program 3 ≤ t₄` (which can be strictly smaller than `deg4GateCount C.program` when a single quartic wire is duplicated across many gates) remains open.
3. **`2 t₄² + 3 t₄` Is an Improved Upper Bound, Not Proved Optimal:**
   - `2 t₄² + 3 t₄` improves the numerical formula `4 t₄² + 2 t₄` for all $t_4 \ge 1$, but is **not** claimed or proved to be an optimal codimension (for instance, at $t_4 = 1$, a lone quartic wire cannot cancel into a globally degree-$\le 3$ combination, so $0$ cuts suffice vs. the bound's $5$).
4. **Exact Linear-Scale Premise & Definition of `d₂`:**
   - $t_4 = o(n)$ alone does **not** guarantee $\Omega(n)$ extraction (even at $t_4 = 0$, $d_2$ can exceed $n^2$). The exact sufficient premise formalized in `track35_unstructured_deg4_mm_linear_scale` is
     $$d_2 + 2 t_4^2 + 3 t_4 \;\le\; (1 - \varepsilon) n^2$$
     for fixed $\varepsilon > 0$ — **for example**, $d_2 \le (1 - \varepsilon') n^2$ and $t_4 = o(n)$, or even $t_4 = \Theta(n)$ such as $d_2 = 0$ and $t_4 = \lfloor n / 4 \rfloor$.
   - Crucially, $d_2 = \operatorname{degQuotDim}(C.\mathrm{program}, 2)$ counts **all wires modulo degree-$\le 2$ functions**, which therefore **includes quartic wire classes as well as cubic classes**.
5. **Terminology for `disjointBentQuartic r`:**
   - `disjointBentQuartic r` is the **product of two disjoint bent quadratics** on $4r$ variables; the quartic product itself is **not** a bent function.
6. **Axiom & `sorry` Scope; Unconditional Lean Theorems vs. External Asymptotics:**
   - The zero-`sorry` and standard-axiom (`[propext, Classical.choice, Quot.sound]`) guarantee holds strictly for `Solution.lean` and all modules under `ExteriorKoszulDeg4/` (`Challenge.lean` carries only the 30 intentional `sorry` statement stubs audited against `Solution.lean` by `Audit.lean`, with zero `sorry` in definitions).
   - Every proved theorem in `Solution.lean` and `ExteriorKoszulDeg4/` is 100% unconditional; asymptotic `liminf` circuit lower bounds follow externally by substituting a super-linear tensor-rank lower bound on `f2MMTensorRank`.

For the complete mathematical exposition and theorem concordance, see [`PROOF.md`](./PROOF.md).

---

## Package Layout

| File | Role |
|---|---|
| [`Challenge.lean`](./Challenge.lean) | Standalone pure-Mathlib4 statement interface (63 audited definitions/structures/projections and 30 `sorry`-stubbed headline theorems, zero proof hints and zero explicit obstruction witnesses) |
| [`Solution.lean`](./Solution.lean) | Comparator solution root exporting complete kernel-checked proofs of all 30 headline theorems from `ExteriorKoszulDeg4` with zero `sorry` |
| [`Audit.lean`](./Audit.lean) | `#print axioms` and programmatic `Challenge` vs. `Solution` kernel equality, inductive-constructor, and foundation audit matching `comparator.json` 1-to-1 |
| [`ExteriorKoszulDeg4.lean`](./ExteriorKoszulDeg4.lean) | Library umbrella re-exporting all five submodules |
| [`ExteriorKoszulDeg4/Defs.lean`](./ExteriorKoszulDeg4/Defs.lean) | Shared tensor-rank, `MCCircuit`, `f2MM`, discrete-derivative, `degQuotDimOn`/`degQuotDim`, `Alt2FormOn`/`Alt2Form`, wedge-product, syzygy, `IsDeg3OrUnstructured22Program`, `deg4GateCount`, `sympQuad`, `disjointBentQuartic`, and `HasSeparableF2RankLe` definitions matching `Challenge.lean` identically |
| [`ExteriorKoszulDeg4/MMBase.lean`](./ExteriorKoszulDeg4/MMBase.lean) | Linear-algebra & Boolean-circuit infrastructure, Rank-Nullity split, pointwise-sharp rectangular compression, and pointwise-sharp square polarized extraction $c = n - \lfloor\sqrt{h}\rfloor$ |
| [`ExteriorKoszulDeg4/RM3Peeling.lean`](./ExteriorKoszulDeg4/RM3Peeling.lean) | Alternating rank parity, arbitrary-field bounded-slice-rank 3-form kernel bound, self-contained `RM(3, N)` quarter-weight dichotomy, four-fiber non-erasure 1-cut peeling (`deg3_non_erasure_one_cut_peeling`), and pure-induction isotropic subspace existence |
| [`ExteriorKoszulDeg4/KoszulRigidityAndGalois.lean`](./ExteriorKoszulDeg4/KoszulRigidityAndGalois.lean) | Exterior algebra `Λ² ∧ Λ² → Λ⁴` algebraic bridge, Lemmas L1/L2/L3 at `2s + 2`, general-`s` Koszul rigidity at `4s + 2`, exact syzygy kernel dimension `s(s + 1)/2`, universal Galois obstruction family over `GaloisField 2 s`, `s = 1, 2, 3` counterexamples, and exact `4s` vs `4s + 2` dichotomy |
| [`ExteriorKoszulDeg4/UnstructuredDeg4AndPolarWall.lean`](./ExteriorKoszulDeg4/UnstructuredDeg4AndPolarWall.lean) | Iterative low-rank alternating-span peeling, chronological greedy basis, output-only bi-polar bridge, unstructured `(2, 2)` degree-4 collapse & `MM_n` bounds, 4-term Fourier/Walsh identities, exact weight/bias of `disjointBentQuartic r`, and exact `4r² + 8r + 2` separable `polarForm` rank |
| [`verify_track35.py`](./verify_track35.py) | Independent Python verification suite (`python3 -W error -B verify_track35.py`) verifying the algebraic bridge, L1/L2 (positive & below-threshold counterexample)/L3, full Koszul rigidity for $s = 1, 2, 3$, Galois family $\mathbb{F}_{2^s}^4$ for $s = 1, 2, 3, 4$, active peeling & chronological $P'$ rebuild, 4-bit boundary witness, and exact $4r^2 + 8r + 2$ 7-block linear independence of both $G$ and $H$ for $r = 1, 2, 3$ |
| [`comparator.json`](./comparator.json) & [`formalization.yaml`](./formalization.yaml) | `lake comparator` (`enable_nanoda: true`, explicitly enumerating all 59 `definition_names` and all 30 `theorem_names` matching `Audit.lean` 1-to-1) and Palomar v0.4 metadata |

---

## Building and Verifying

```bash
# 1. Fetch Mathlib4 cache (optional)
lake exe cache get

# 2. Build Challenge (only the 30 intentional sorry stubs on the headline theorems)
LEAN_NUM_THREADS=1 lake build Challenge

# 3. Build ExteriorKoszulDeg4, Solution, and Audit with warnings-as-errors (zero warnings)
LEAN_NUM_THREADS=1 lake build --wfail ExteriorKoszulDeg4 Solution Audit

# 4. Run Audit.lean directly with warnings-as-errors
LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true Audit.lean

# 5. Run the independent Python verification suite
python3 -W error -B verify_track35.py
```

For Comparator / Nanoda replay (when `comparator` is installed on `PATH`):

```bash
export PATH="$(dirname "$(elan which lean)"):$PATH"
lake comparator
```

## License

Licensed under the Apache License, Version 2.0 (see [`LICENSE`](./LICENSE)).
