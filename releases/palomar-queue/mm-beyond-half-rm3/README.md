# `mm-beyond-half-rm3`: Breaking the `1/2 → 1` Degree-3 `MM_n` Barrier via Self-Contained `RM(3)` Quarter-Weight Dichotomy, Degree-4 `d₂ + r · d₃`, & Coupled / General-Projection Advances

> **Lean Toolchain:** `leanprover/lean4:v4.36.0` · **Mathlib4:** `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
> **Verification Standard:** Self-contained, pure-Mathlib4 Lean 4 (`module`) package (`Challenge.lean`, `Solution.lean`, `Audit.lean`, `comparator.json`, `formalization.yaml`, plus independent verifier `verify_track23_proof.py`). In `Solution.lean` and `MMBeyondHalfRM3/`, there are zero `sorry`, zero custom `axiom`, zero `native_decide`, and zero `maxHeartbeats` overrides (`Challenge.lean` contains only the 13 intentional `sorry` statement stubs verified against `Solution.lean` by `Audit.lean`, with zero `sorry` in definitions). All 13 headline theorems in `Solution.lean` depend strictly on `[propext, Classical.choice, Quot.sound]` and pass `lake build Challenge`, `lake build --wfail MMBeyondHalfRM3 Solution Audit`, and `lake env lean -DwarningAsError=true Audit.lean`.
> **Author & Methodology Disclosure:** Authored by Paul Miller with AI assistance and mechanically verified in the Lean 4.36.0 kernel (`Audit.lean`). Prior literature is credited explicitly below. Prior to external peer review, results are stated as *proved and verified here* rather than claimed as peer-reviewed priority results.

---

## Abstract

This standalone pure-Mathlib4 Lean 4 package diagnoses why pure cubic-to-quadratic affine erasure caps at `1/2` of the worst-case `h = n²` matrix-multiplication annihilation wall, proves optimality of the universal linear coefficient `c_{3→2} = 2` for simultaneous cubic affine erasure, and then **shatters the `1/2 → 1` barrier** unconditionally by replacing pure `deg ≤ 2` erasure with a **non-erasure `RM(3, N)` quarter-weight dichotomy** coupled to a universal arbitrary-degree bi-polar separable-rank bridge.

The package establishes **13 headline theorems** (exported in `Solution.lean` against `Challenge.lean`) together with **9 public supporting theorems** in `MMBeyondHalfRM3.Proofs` across three pillars:

### 1. Self-Contained `RM(3, N)` Quarter-Weight Dichotomy & Arbitrary-Field Alternating 3-Form Kernel Bound
1. **`alternating_trilinear_bounded_slice_rank_codim_le`:** Over **every field $K$** (finite or infinite, any characteristic), if every 2-form slice $T(a)$ of an alternating trilinear form $T : E \to E \to E \to K$ has rank $\le M$, then
   $$\dim_K E - \dim_K(\ker T) \;\le\; (M + 1)\left(M + \frac{M(M - 1)}{2}\right),$$
   proved from scratch via Schur-complement nondegeneracy (giving $1575$ at $M = 14$; externally, Vaughan-Lee's classical breadth bound as summarized in Skutin, *Sb. Math.*, DOI `10.1070/SM9350`, sharpens this to $M(M + 1)/2 = 105$).
2. **`rm3_quarter_weight_dichotomy`:** Completely self-contained proof (invoking neither Kasami–Tokura 1970 nor Kasami–Tokura–Azumi 1976) that for every $N \in \mathbb{N}$ and every cubic Boolean function $f : \mathbb{F}_2^N \to \mathbb{F}_2$ (`IsDegLe 3 f`) with quarter weight $4 \cdot \mathrm{wt}(f) \le 2^N$:
   - **either** $f$ drops to `IsDegLe 2` on a single linear hyperplane $\ker L$ (`1` cut),
   - **or** its **two-argument polar form** $\mathrm{polarForm}(f)(x, y) := f(x + y) + f(x) + f(y) + f(0)$ has separable rank $\le 3150$ on $\mathbb{F}_2^N$ (**`0` cuts**), via prefix-telescoping rank $\le 2d$ (`deg3_polarForm_separable_rank_le_two_mul_dim`) and a pure-$\mathbb{Z}$ Walsh–Parseval convolution pigeonhole + 8-case symmetry knockout. *(Note: for cubics, `polarForm f` is generally not bilinear, only separable-rank-bounded; it is bilinear when `deg(f) ≤ 2`.)*

### 2. Shattering the `1/2 → 1` Degree-3, `IsAffineSteppedAbove 3`, `IsAffineSteppedAbove 2`, & Degree-4 `d₂ + r · d₃` Barriers
3. **`track23_deg3_mc_f2mm_beyond_half`:** Unconditionally for **every** $n \in \mathbb{N}$ and **every** arbitrary-depth degree-3 multiplicative-complexity circuit $C$ computing $\mathrm{f2MM}_n$ over $\mathbb{F}_2$:
   $$R_{\mathbb{F}_2}\!\bigl(\mathrm{MM}_{n - \lfloor\sqrt{\mathrm{cubicSpanDim}(C.\mathrm{program})}\rfloor}\bigr) \;\le\; 3150 \cdot C.\mathrm{mcSize}.$$
4. **`track23_deg3_mc_f2mm_linear_scale`:** For **every** rational ratio $\mathrm{num} / \mathrm{den} < 1$ ($\mathrm{num} < \mathrm{den}$) with $\mathrm{den} \cdot \mathrm{cubicSpanDim}(C.\mathrm{program}) \le \mathrm{num} \cdot n^2$, unconditionally yields both
   $$\left\lfloor\frac{(\mathrm{den} - \mathrm{num}) \cdot n}{2 \cdot \mathrm{den}}\right\rfloor \;\le\; n - \lfloor\sqrt{\mathrm{cubicSpanDim}(C.\mathrm{program})}\rfloor \qquad\text{and}\qquad R_{\mathbb{F}_2}\!\bigl(\mathrm{MM}_{n - \lfloor\sqrt{\mathrm{cubicSpanDim}(C.\mathrm{program})}\rfloor}\bigr) \;\le\; 3150 \cdot C.\mathrm{mcSize}.$$
5. **`track23_affine_stepped_above3_beyond_half`:** Unconditionally for **every** $n \in \mathbb{N}$ and **every** unbounded-degree circuit $C$ computing $\mathrm{f2MM}_n$ satisfying `IsAffineSteppedAbove 3 C.program` (existential equivalent factorization through earlier wires $< N + g$ with an affine factor):
   $$R_{\mathbb{F}_2}\!\bigl(\mathrm{MM}_{n - \lfloor\sqrt{\mathrm{degQuotDim}(C.\mathrm{program}, 2)}\rfloor}\bigr) \;\le\; 3150 \cdot C.\mathrm{mcSize},$$
   with zero extra codimension penalty from wires of degree $> 3$.
6. **`track23_affine_stepped_above2_sharp`:** Unconditionally for **every** $n \in \mathbb{N}$ and **every** arbitrary-depth circuit $C$ computing $\mathrm{f2MM}_n$ satisfying `IsAffineSteppedAbove 2 C.program`:
   $$R_{\mathbb{F}_2}\!\bigl(\mathrm{MM}_{n - \lfloor\sqrt{\mathrm{degQuotDim}(C.\mathrm{program}, 2)}\rfloor}\bigr) \;\le\; 2 \cdot C.\mathrm{mcSize}$$
   — an unconditional **factor-`2` tensor-rank upper bound** matching Track 19's degree-2 rank multiplier (not an optimality claim for the constant `2` in `MM` circuits).
7. **`track23_bounded_rank_deg4_beyond_track12`:** For **every** $n, r \in \mathbb{N}$ and **every** unbounded-degree `IsRankBoundedAbove3 r` circuit $C$ computing $\mathrm{f2MM}_n$ (existential equivalent factorization through earlier wires $< N + g$ with a quadratic factor of symplectic half-rank $\le r$):
   $$R_{\mathbb{F}_2}\!\bigl(\mathrm{MM}_{n - \lfloor\sqrt{d_2(C) + r \cdot d_3(C)}\rfloor}\bigr) \;\le\; 3150 \cdot C.\mathrm{mcSize}.$$
   This strictly improves Track 12's **codimension budget** $2 d_2 + (r - 1) d_3$ to $d_2 + r d_3$ for every $r \ge 1$ and $d_3 < d_2$ (**at rank multiplier `3150` vs `2`**), and breaks `1/2 → 1` whenever $r \cdot d_3 = o(n^2)$ (in particular for fixed $r$ and $d_3 = o(n^2)$).

### 3. Exact Linear-Coefficient Cubic Erasure Wall & Coupled / General-Projection Advances
8. **`deg3_single_gate_resists_one_affine_cut`:** The explicit 6-variable single-AND-gate cubic $f_1(y) = (y_0 y_1 + y_2)(y_0 y_3 + y_1 y_5 + y_4)$ ($\deg u = \deg v = 2$, $\deg(uv) = 3$) drops to `IsDegLe 2` in 2 cuts, yet **never** drops to `IsDegLe 2` on any affine subspace of codimension $\le 1$ over $\mathbb{F}_2$.
9. **`deg3_disjoint_copies_resist_lt_2t_affine_cuts`:** For every $t \in \mathbb{N}$, $t$ disjoint copies of $f_1$ on $6t$ variables cannot all drop to `IsDegLe 2` on any affine subspace of codimension $< 2t$ — establishing optimality of the universal **linear coefficient $2t$** for simultaneous cubic-to-quadratic affine erasure in general ambient dimension ($6t$ variables; see Honest Scope below regarding $t \le n^2 / 3$ inside the $2n^2$-variable $\mathrm{MM}_n$ domain).
10. **`general_proj_beats_sandwich_wall_by_sqrt_n`:** Over **every field $K$** and every $n \ge 1$, on the codimension-$(n - 1)^2$ block subspace $V_{n-1} = \{(A, B) \mid \forall i, j < n - 1,\, A_{i,j} = 0\}$ (where sandwich extraction $P (A B) Q$ caps at $c = 1$), general linear output projection $\pi : \mathrm{Mat}_n(K) \to_K \mathrm{Mat}_c(K)$ extracts exact **$\mathrm{MM}_{\lfloor\sqrt{n}\rfloor}$** (a $\sqrt{n}$ separation over sandwich extraction).
11. **`coupled_diagonal_extract_half_n`:** Over **every field $K$** and every $m \in \mathbb{N}$, the codimension-$(2m)^2$ diagonal graph $W_{\mathrm{diag}} = \{(A, A)\} \le \mathrm{Mat}_{2m}(K)^2$ embeds exact **$\mathrm{MM}_m$** ($\mathrm{MM}_{n/2}$) via coupled cross-term extraction $A_1 B_2 + A_2 B_1$.
12. **`coupled_transpose_extract_half_n`:** Over **every field $K$** and every $m \in \mathbb{N}$, the codimension-$(2m)^2$ transpose graph $W_{\mathrm{trans}} = \{(A, A^\top)\} \le \mathrm{Mat}_{2m}(K)^2$ embeds exact **$\mathrm{MM}_m$** ($\mathrm{MM}_{n/2}$) via coupled cross-term extraction.
13. **`coupled_graph_annihilation_iff_zero`:** Over **every field $K$** and every $n \ge 2$, a linear graph $\{(A, \Phi(A))\}$ annihilates $A \cdot \Phi(B) + B \cdot \Phi(A)$ identically **if and only if $\Phi = 0$**.

---

## Literature Positioning & Honest Scope Disclosure

| Prior Work | Contribution Credited | Relationship to `mm-beyond-half-rm3` |
|---|---|---|
| Kasami & Tokura (1970, *IEEE Trans. Inform. Theory* 16(6):752–759, [`doi:10.1109/TIT.1970.1054545`](https://doi.org/10.1109/TIT.1970.1054545)) | Classifies Reed–Muller codewords of weight **strictly below** $2 d_{\min}$ ($< 2^{N-2}$ for $\mathrm{RM}(3, N)$) | `rm3_quarter_weight_dichotomy` is proved 100% from scratch without citing KT70; externally, KT70 + periodicity sharpens the essential-variable bound for 1-cut-resistant quarter-weight cubics to $7$ essential variables (two-argument polar-form rank $\le 14$, attained by $012 + 345 + 036$ of weight $32/128$, surviving all $254$ affine hyperplanes in $\mathbb{F}_2^7$) |
| Kasami, Tokura & Azumi (1976, *Information and Control* 30(4):380–395, [`doi:10.1016/S0019-9958(76)90355-7`](<https://doi.org/10.1016/S0019-9958(76)90355-7>)) | Classifies Reed–Muller weights $< 2.5 d_{\min} = 5 \cdot 2^{N-4}$, covering the equality case $\mathrm{wt}(f) = 2^{N-2}$ | Our self-contained `rm3_quarter_weight_dichotomy` handles $\mathrm{wt}(f) \le 2^{N-2}$ directly without invoking KTA76 |
| Carlet, Feukoua & Sălăgean (2025, *Des. Codes Cryptogr.*, Corollary 9, [`doi:10.1007/s10623-025-01702-z`](https://doi.org/10.1007/s10623-025-01702-z)); Dickson (1901) | Related low-weight / degree-drop phenomena in Reed–Muller codes (Cor. 9) and canonical alternating quadratic forms in char. 2 | Related coding-theoretic and alternating-form background |
| Vaughan-Lee; Skutin (*Sb. Math.*, [`doi:10.1070/SM9350`](https://doi.org/10.1070/SM9350)) | Classical breadth bound $\mathrm{codim}(\ker T) \le M(M + 1)/2$ ($105$ at $M = 14$) for alternating trilinear forms of slice rank $\le M$ | `alternating_trilinear_bounded_slice_rank_codim_le` gives a self-contained arbitrary-field proof of $(M + 1)(M + \binom{M}{2})$ ($1575$ at $M = 14$) via Schur-complement nondegeneracy |
| Wigderson & Zuiddam (2025 survey, [Theorem 11.12](https://www.math.ias.edu/~avi/PUBLICATIONS/Wigderson_Zuiddam_Final_2025.pdf#page=110)); Alman & Baitian Li (CCC 2026, *Asymptotic Rank Speedup Theorems, Revisited*, [§5.4](https://drops.dagstuhl.de/storage/00lipics/lipics-vol383-ccc2026/html/LIPIcs.CCC.2026.36/LIPIcs.CCC.2026.36.html)); Strassen (1987, [`doi:10.1515/crll.1987.375-376.406`](https://doi.org/10.1515/crll.1987.375-376.406)) | Classical large-field Strassen compression, contemporary matrix compression (§5.4), and bilinear tensor rank | Refined over every field $K$ (including $\mathbb{F}_2$) in `rect_row_filtration_sharp` / `polarized_sharp_square_extraction` and bridged via `separable_polarForm_span_tensor_rank_le` |
| Schnorr (1989, [`doi:10.1007/3-540-51083-4_47`](https://doi.org/10.1007/3-540-51083-4_47)); Raz & Shpilka | Boolean multiplicative-complexity circuit model (`AND`/`XOR`/`1`); Raz–Shpilka's matrix-multiplication lower bounds in the **bounded-depth edge-count** (linear/bilinear) circuit model | Our model `MCCircuit` is the arbitrary-depth multiplicative-complexity model over $\mathbb{F}_2$ (distinct from Raz–Shpilka's bounded-depth edge-count model) |
| Yuki Obuchi | Degree-quotient wire invariant (`degQuotDim` / `cubicSpanDim`) and four-fiber quarter-weight flattening strategy on `MCProgram` gates | Directly integrated into `degQuotDim`, `cubicSpanDim`, and `exists_quarter_weight_fiber` in `CircuitBounds.lean` |

### Honest Scope & Explicit Boundaries

1. **Unconditional Lean Theorems (`Solution.lean` / `MMBeyondHalfRM3/`) vs. Conditional `liminf t / n² ≥ 1` Deduction:**
   - Every proved theorem in `Solution.lean` and `MMBeyondHalfRM3/` is **100% unconditional**, self-contained over pure Mathlib4, with zero `sorry` and axioms strictly `[propext, Classical.choice, Quot.sound]` (`Challenge.lean` carries only the 13 intentional `sorry` statement stubs).
   - **Conditional asymptotic deduction (outside the Lean package):** Combining `track23_deg3_mc_f2mm_beyond_half` (or `track23_affine_stepped_above3_beyond_half`) with a strictly external tensor-rank lower bound $R_{\mathbb{F}_2}(\mathrm{MM}_c) \ge c^{9/4}$ (not assumed or formalized in Lean here) yields
     $$(n - \lfloor\sqrt{t}\rfloor)^{9/4} \;\le\; R_{\mathbb{F}_2}\!\bigl(\mathrm{MM}_{n - \lfloor\sqrt{t}\rfloor}\bigr) \;\le\; 3150\, m \;\Longrightarrow\; n - \sqrt{t} \;\le\; (3150\, m)^{4/9},$$
     and therefore
     $$t \;\ge\; \Bigl(\max\bigl\{0,\; n - (3150\, m)^{4/9}\bigr\}\Bigr)^2,$$
     giving $\liminf_{n \to \infty} t / n^2 \ge 1$ for every circuit family with $m = o(n^{9/4})$ `AND` gates (and more generally whenever $R_{\mathbb{F}_2}(\mathrm{MM}_c) = \omega(m)$ at $c = \Omega(n)$).
2. **Exact Scope of the Cubic Erasure Wall (`2 t` on `6 t` variables):**
   - `deg3_single_gate_resists_one_affine_cut` and `deg3_disjoint_copies_resist_lt_2t_affine_cuts` establish sharpness of the universal **linear coefficient $2t$** for simultaneous cubic-to-quadratic affine erasure in general ambient dimension ($6t$ variables). Inside the $2n^2$-variable $\mathrm{MM}_n$ input domain, $6t \le 2n^2$ accommodates $t \le n^2 / 3$ (not $n^2 / 2$), so this establishes optimality of the universal $2t$ linear coefficient rather than an $\mathrm{MM}_n$-specific erasure impossibility; also, assembling an `MCProgram` with `cubicSpanDim = t` from the $t$ disjoint copies is an elementary separate step not formalized in `deg3_disjoint_copies_resist_lt_2t_affine_cuts`.
3. **Worst-Case Codimension-`n²` Subspace Wall:**
   - $V_0 = \{(0, B)\} \le \mathrm{Mat}_n(K)^2$ has $\mathrm{codim}\,V_0 = n^2$ and satisfies $A \cdot B \equiv 0$ identically even under arbitrary coupled extraction and arbitrary linear output projection $\pi$; thus no codimension-only subspace argument can exceed $t / n^2 = 1$ without exploiting additional circuit-specific structure beyond codimension.
4. **Existential Equivalent Factorizations (`IsAffineSteppedAbove`, `IsRankBoundedAbove3`):**
   - Both predicates quantify existentially over an equivalent factorization $w_g = u \cdot v$ through earlier wires $< N + g$ (strictly broader than requiring the physical gate operands `line.lhs, line.rhs` themselves to satisfy the degree/rank condition).
5. **Front B (`d₂ + r · d₃`) Codimension vs. Multiplier Tradeoff:**
   - `track23_bounded_rank_deg4_beyond_track12` strictly improves Track 12's codimension budget $2 d_2 + (r - 1) d_3$ to $d_2 + r d_3$ for all $r \ge 1$ and $d_3 < d_2$ (at rank multiplier `3150` vs `2`), and breaks `1/2 → 1` whenever $r \cdot d_3 = o(n^2)$ (in particular for fixed $r$ and $d_3 = o(n^2)$). Unstructured degree-4 circuits (multiplying two high-rank quadratic operands) remain an open frontier.
6. **Factor-`2` Upper Bound in `track23_affine_stepped_above2_sharp`:**
   - Proves an unconditional factor-`2` tensor-rank upper bound ($\le 2 \cdot C.\mathrm{mcSize}$, matching Track 19's degree-2 rank multiplier), not an optimality claim for the constant `2` in `MM` circuits.
7. **Self-Contained Constant `3150`:**
   - The constant `3150` arises solely from our 100% self-contained Walsh–Parseval + Schur-complement proof ($M = 14$, $d \le 1575$, $2d \le 3150$). External Reed–Muller classification (KT70 + periodicity) sharpens the constant from `3150` to `14` without changing the extraction dimension $n - \lfloor\sqrt{t}\rfloor$ or the `liminf t / n² ≥ 1` threshold.

For the complete self-contained mathematical exposition and theorem concordance, see [`PROOF.md`](./PROOF.md).

---

## Package Layout

| File | Role |
|---|---|
| [`Challenge.lean`](./Challenge.lean) | Standalone pure-Mathlib4 statement interface (46 audited definitions/structures/projections and 13 `sorry`-stubbed headline theorems, zero proof hints) |
| [`Solution.lean`](./Solution.lean) | Comparator solution root proving all 13 headline theorems from `MMBeyondHalfRM3` with zero `sorry` |
| [`Audit.lean`](./Audit.lean) | `#print axioms` and programmatic `Challenge` vs. `Solution` kernel equality, inductive-constructor, and foundation audit |
| [`MMBeyondHalfRM3.lean`](./MMBeyondHalfRM3.lean) | Library umbrella re-exporting `Defs`, `ExtractionAndWalls`, `RM3Dichotomy`, and `CircuitBounds` |
| [`MMBeyondHalfRM3/Defs.lean`](./MMBeyondHalfRM3/Defs.lean) | Shared bilinear tensor-rank, `MCCircuit`, `f2MM`, discrete-derivative, `degQuotDim`, `deg3WallFn`, `wtZ2`, and higher-degree predicate definitions matching `Challenge.lean` identically |
| [`MMBeyondHalfRM3/ExtractionAndWalls.lean`](./MMBeyondHalfRM3/ExtractionAndWalls.lean) | Rank-Nullity split, pointwise-sharp rectangular/square extraction, universal arbitrary-degree bi-polar separable-rank bridge, coupled & general-projection advances, and exact `c_{3→2} = 2` cubic affine-erasure walls |
| [`MMBeyondHalfRM3/RM3Dichotomy.lean`](./MMBeyondHalfRM3/RM3Dichotomy.lean) | Alternating rank parity, arbitrary-field bounded-slice-rank 3-form kernel theorem, prefix-telescoping polar-form rank `≤ 2 d`, Walsh–Parseval convolution pigeonhole, rank-4 Gram-block lemma, 8-case symmetry knockout, and self-contained `RM(3, N)` quarter-weight dichotomy |
| [`MMBeyondHalfRM3/CircuitBounds.lean`](./MMBeyondHalfRM3/CircuitBounds.lean) | Four-fiber pigeonhole, non-erasure 1-cut peeling, degree-3 `1/2 → 1` and linear-scale theorems, isotropic subspace existence, Front B degree-4 `d₂ + r · d₃`, unbounded-degree `IsAffineSteppedAbove 3`, and factor-`2` `IsAffineSteppedAbove 2` theorems |
| [`verify_track23_proof.py`](./verify_track23_proof.py) | Independent Python verification suite (`python3 -W error -B verify_track23_proof.py`) covering exact Branch 1/2 rational inequalities, prefix-telescoping identity on 90 random cubics, 8/8 symmetry knockout cases, 200/200 rank-4 Gram-block instances, `V_{n-1}` / `W_diag` / `W_trans` extraction, and exhaustive 63/63 linear (126 affine) hyperplane verification of the `f₁` witness tree |
| [`comparator.json`](./comparator.json) & [`formalization.yaml`](./formalization.yaml) | `lake comparator` (`enable_nanoda: true`, `"definition_names": []`) and Palomar v0.4 metadata |

---

## Building and Verifying

```bash
# 1. Fetch Mathlib4 cache (optional)
lake exe cache get

# 2. Build Challenge (13 intentional sorry stubs on the headline theorems only)
LEAN_NUM_THREADS=1 lake build Challenge

# 3. Build MMBeyondHalfRM3, Solution, and Audit with warnings-as-errors (zero warnings)
LEAN_NUM_THREADS=1 lake build --wfail MMBeyondHalfRM3 Solution Audit

# 4. Run Audit.lean directly with warnings-as-errors
LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true Audit.lean

# 5. Run the independent Python verification suite
python3 -W error -B verify_track23_proof.py
```

For Comparator / Nanoda replay (when `comparator` is installed on `PATH`):

```bash
export PATH="$(dirname "$(elan which lean)"):$PATH"
lake comparator
```

## License

Licensed under the Apache License, Version 2.0 (see [`LICENSE`](./LICENSE)).
