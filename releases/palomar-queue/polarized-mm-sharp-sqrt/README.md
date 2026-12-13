# `polarized-mm-sharp-sqrt`: Exact Pointwise-Sharp Polarized `MM_n` Compression $c^*(n, h, K) = n - \lfloor\sqrt{h}\rfloor$ Over Every Field $K$

> **Lean Toolchain:** `leanprover/lean4:v4.36.0` · **Mathlib4:** `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
> **Verification Standard:** Self-contained, pure-Mathlib4 Lean 4 (`module`) package (`Challenge.lean`, `Solution.lean`, `Audit.lean`, `comparator.json`, `formalization.yaml`, plus independent constructive/exhaustive verifier `verify_track19.py`). Zero `sorry` outside `Challenge.lean`, zero custom `axiom`, zero `native_decide`, zero `maxHeartbeats`; all 7 headline theorems depend strictly on `[propext, Classical.choice, Quot.sound]` and pass `lake build Challenge Solution Audit`, `lake build --wfail PolarizedMMSharp Solution`, and `lake env lean -DwarningAsError=true Audit.lean`.
> **Author & Methodology Disclosure:** Authored by Paul Miller with AI assistance and mechanically verified in the Lean 4.36.0 kernel (`Audit.lean`). Prior literature is credited explicitly below. Prior to external peer review, results are stated as *proved and verified here* rather than claimed as peer-reviewed priority results.

---

## Abstract

This standalone Lean 4 package proves the **exact pointwise-sharp extremal polarized matrix-multiplication compression formula** over **every field $K$ (finite or infinite, any characteristic, including $\mathbb{F}_2$)**:

$$c^*(n, h, K) \;=\; n - \lfloor\sqrt{h}\rfloor \qquad \text{for every } n \ge 0,\; 0 \le h \le n^2,\; \text{and every field } K,$$

together with the matching $D \times D$ block obstruction, the exact $h = n^2$ polarized annihilation threshold, direct square arbitrary-field tensor-rank preservation (no cubing), and the direct square $\mathbb{F}_2$ Boolean-circuit tensor-rank bound $R_{\mathbb{F}_2}(\mathrm{MM}_{n - \lfloor\sqrt{h}\rfloor}) \le 2m$.

Specifically, the package establishes seven headline theorems with **zero $\varepsilon$-loss, zero $n \ge N_0$ threshold, and zero Strassen cubing**:

1. **Exact Pointwise-Sharp Rectangular Compression Over Every Field $K$ (`rect_row_filtration_sharp`):**
   For **every** field $K$ (removing Strassen's large-field restriction), every $1 \le k \le d$, $p \le n$, and every subspace $W \le \mathrm{Mat}_{n \times d}(K)$ satisfying
   $$nd - \dim_K W \;<\; (n - p + 1)(d - k + 1),$$
   there exist $P \in \mathrm{Mat}_{p \times n}(K)$, $T \in \mathrm{Mat}_{d \times k}(K)$, and a linear map $\Phi : \mathrm{Mat}_{p \times k}(K) \to_K \mathrm{Mat}_{n \times d}(K)$ into $W$ such that $P \cdot \Phi(X) \cdot T = X$ identically for all $X \in \mathrm{Mat}_{p \times k}(K)$. The proof uses **1-D line-projection telescoping** on row-filtration pivot spaces $S_i \le K^d$ (averaging over $E \setminus \{0\}$ over finite fields via $(m - k + 2)(Q^s - 1) \le (s + 1 - k)(Q^{m+1} - 1)$, and finite-union avoidance over infinite fields) followed by characteristic-free linear back-substitution.
2. **Exact Pointwise-Sharp Square Polarized Extraction (`polarized_sharp_square_extraction`):**
   For **every** field $K$, every $n, h \in \mathbb{N}$, and every subspace $V \le \mathrm{Mat}_n(K) \times \mathrm{Mat}_n(K)$ with $(2n^2) - \dim_K V \le h$, letting $c := n - \lfloor\sqrt{h}\rfloor$, there exist linear maps $\Phi_A, \Phi_B : \mathrm{Mat}_c(K) \to_K \mathrm{Mat}_n(K)$, $\Lambda : \mathrm{Mat}_n(K) \to_K \mathrm{Mat}_n(K)$, and matrices $P \in \mathrm{Mat}_{c \times n}(K)$, $Q \in \mathrm{Mat}_{n \times c}(K)$ such that
   $$\bigl(\Phi_A(X) + \Lambda(\Phi_B(Y)),\, \Phi_B(Y)\bigr) \in V \quad \text{and} \quad P \cdot \bigl(\Phi_A(X) \cdot \Phi_B(Y)\bigr) \cdot Q = X \cdot Y$$
   identically for all $X, Y \in \mathrm{Mat}_c(K)$.
3. **Exact Matching $D \times D$ Block Obstruction (`polarized_sharp_square_obstruction`):**
   For **every** field $K$, every $D \le n$, and every $c > n - D$, the explicit codimension-$D^2$ subspace $V_D = \{(A, B) \in \mathrm{Mat}_n(K)^2 \mid \forall i < D,\, \forall j < D,\, A_{i,j} = 0\}$ admits **no** polarized $\mathrm{MM}_{c, c, c}$ extraction — matching $c = n - \lfloor\sqrt{h}\rfloor$ identically at every $h = D^2$ across all fields $K$.
4. **Exact $h = n^2$ Annihilation & $\mathrm{MM}_{1,1,1}$ Wall (`polarized_annihilation_threshold_exact_any_field`):**
   Over **every** field $K$ and every $n \in \mathbb{N}$, every $V \le \mathrm{Mat}_n(K)^2$ with $\mathrm{codim}\,V < n^2$ is strictly non-annihilating ($\exists p, q \in V,\, p_1 q_2 + q_1 p_2 \ne 0$) and admits an exact polarized $\mathrm{MM}_{1,1,1}$ extraction, whereas $V_0 = \{(0, B)\}$ has $\mathrm{codim}\,V_0 = n^2$, annihilates $p_1 q_2 + q_1 p_2$ identically, and admits no polarized $\mathrm{MM}_{1,1,1}$ extraction.
5. **Direct Square Arbitrary-Field Tensor-Rank Preservation (`polarized_sharp_square_tensor_rank_lb_any_field`):**
   Over **every** field $K$, any rank-$R$ bilinear decomposition of $p_1.1 \cdot p_2.2 + p_2.1 \cdot p_1.2$ on $V \times V$ ($\mathrm{codim}\,V \le h$) directly forces $R_K(\mathrm{MM}_{n - \lfloor\sqrt{h}\rfloor}) \le R$ (no Strassen cubing!).
6. **Direct Square $\mathbb{F}_2$ Boolean-Circuit Tensor-Rank Bound (`track19_subspace_deg2_sharp_square_tensor_rank_le`):**
   Unconditionally for **every** $n, h \in \mathbb{N}$, any `AND`/`XOR`/`1` Boolean circuit $C$ computing $\mathrm{F2MM}_n$ whose wires drop to semantic algebraic degree $\le 2$ (`IsDegLe 2`) on a subspace $V \le \mathbb{F}_2^{2n^2}$ of codimension $\le h$ satisfies
   $$R_{\mathbb{F}_2}\!\bigl(\mathrm{MM}_{n - \lfloor\sqrt{h}\rfloor}\bigr) \;\le\; 2 \cdot C.\mathrm{mcSize}$$
   directly (zero cubing, zero $n \ge N_0$ threshold).
7. **Direct Linear-Scale Square Corollary (`track19_subspace_deg2_sharp_linear_scale`):**
   For every fixed fractional gap $\varepsilon = (\mathrm{den} - \mathrm{num}) / \mathrm{den} > 0$ ($\mathrm{num} < \mathrm{den}$), every $n, h \in \mathbb{N}$ with $\mathrm{den} \cdot h \le \mathrm{num} \cdot n^2$, and any `MCCircuit` $C$ computing $\mathrm{F2MM}_n$ whose wires drop to `IsDegLe 2` on a subspace $V \le \mathbb{F}_2^{2n^2}$ of codimension $\le h$, unconditionally yields both $\lfloor\frac{(\mathrm{den} - \mathrm{num}) n}{2\,\mathrm{den}}\rfloor \le n - \lfloor\sqrt{h}\rfloor$ and $R_{\mathbb{F}_2}(\mathrm{MM}_{n - \lfloor\sqrt{h}\rfloor}) \le 2 \cdot C.\mathrm{mcSize}$.

---

## Exact Quantifiers (Pointwise vs. Linear-Scale)

- **Pointwise (`0 ≤ h ≤ n²`):** `polarized_sharp_square_extraction`, `polarized_sharp_square_tensor_rank_lb_any_field`, and `track19_subspace_deg2_sharp_square_tensor_rank_le` hold unconditionally for **every** $n, h \in \mathbb{N}$ with exact square dimension $c = n - \lfloor\sqrt{h}\rfloor$. At the boundary $h = n^2 - 1$, $c = 1$ (tightly matched by $V = \mathrm{span}(E_{1,1}) \times \mathrm{Mat}_n(K)$); at $h = n^2$, $c = 0$ (tightly matched by $V_0 = \{(0, B)\}$).
- **Linear-scale (`h ≤ (1 - ε) n²`):** Linear-scale extraction $c = \Omega_\varepsilon(n)$ holds for every **fixed** fractional gap $\varepsilon = (\mathrm{den} - \mathrm{num}) / \mathrm{den} > 0$, where `track19_subspace_deg2_sharp_linear_scale` proves
  $$\left\lfloor \frac{(\mathrm{den} - \mathrm{num}) \cdot n}{2 \cdot \mathrm{den}} \right\rfloor \;\le\; n - \lfloor\sqrt{h}\rfloor$$
  unconditionally for all $n \in \mathbb{N}$ (no asymptotic threshold $n \ge N_0$).

---

## Literature Positioning & Honest Scope Disclosure

| Prior Work | Contribution Credited | Relationship to `polarized-mm-sharp-sqrt` |
|---|---|---|
| Wigderson & Zuiddam (2025), *Asymptotic Spectra: Theory, Applications and Extensions*, [Theorem 11.12](https://www.math.ias.edu/~avi/PUBLICATIONS/Wigderson_Zuiddam_Final_2025.pdf#page=111) | Classical Strassen compression achieving the rectangular threshold $\mathrm{codim}\,W < (n - p + 1)(d - k + 1)$ over sufficiently large fields via duality / Zariski-open projections | `rect_row_filtration_sharp` removes the large-field restriction completely, proving the exact threshold over **every** field $K$ (finite or infinite, including $\mathbb{F}_2$) via 1-D line-projection telescoping on pivot row spaces |
| Alman & Li (CCC 2026), [§5.4](https://drops.dagstuhl.de/storage/00lipics/lipics-vol383-ccc2026/html/LIPIcs.CCC.2026.36/LIPIcs.CCC.2026.36.html) | Contemporary matrix-compression framework in bilinear complexity | Related compression context; here we prove exact arbitrary-field compression (`rect_row_filtration_sharp`), the exact polarized extremal formula $c^*(n, h, K) = n - \lfloor\sqrt{h}\rfloor$ with matching $D \times D$ block obstruction across all fields, and the direct Boolean $\mathbb{F}_2$ circuit bridge |
| Strassen (1987, *J. Reine Angew. Math.* 375/376) | Bilinear tensor-rank framework & cyclic-Kronecker rectangular-to-square tensor powering | Formalized over every field $K$ (`mmTensorRank_cube_le_rect` in `Compression.lean`); our square cascade (`polarized_sharp_square_extraction`) avoids cubing completely |
| Schnorr (1989, `doi:10.1007/3-540-51083-4_47`) | Boolean multiplicative-complexity circuit model (`AND`/`XOR`/`1`) | Formalized as `MCCircuit` over $\mathbb{F}_2$ and bridged directly to `f2MMTensorRank` via Walsh squaring and alternating rank-$\le 2$ polar-form decomposition |

### Scope Disclosure

* **All `Solution.lean` theorems are 100% unconditional:** Every proved theorem in `Solution.lean` depends strictly on `[propext, Classical.choice, Quot.sound]` with zero `sorry` and zero external conjectures (`Challenge.lean` contains only the 7 intentional `sorry` statement stubs verified against `Solution.lean` by `Audit.lean`).
* **Conditional asymptotic cubic-wire consequence (outside the Lean package):** Mathematically combining `track19_subspace_deg2_sharp_square_tensor_rank_le` / `track19_subspace_deg2_sharp_linear_scale` with a separate cubic-wire erasure reduction (e.g., codimension $h = 2t$ for degree-3 or affine-stepped `MM_n` circuits with $t$ cubic-basis wires) and an external pointwise tensor-rank lower bound $R_{\mathbb{F}_2}(\mathrm{MM}_N) \ge N^{9/4}$ (also implied for all $N \ge 2$ by $\omega_{\mathbb{F}_2} = 9/4$ via tensor powering $R(N^r) \le R(N)^r$) implies that any family of such circuits with $m = o(n^{9/4})$ `AND` gates satisfies $\liminf_{n \to \infty} t / n^2 \ge 1/2$. Neither the cubic-wire erasure reduction nor the external $N^{9/4}$ tensor-rank lower bound is assumed or formalized inside this package. Moreover, the constant $1/2$ is sharp **for this codimension-only erasure strategy** ($h = 2t$ against the $h = n^2$ polarized annihilation wall), not a tightness claim for $\mathrm{MM}_n$ circuit complexity itself.

For the complete self-contained mathematical exposition and theorem index, see [`PROOF.md`](./PROOF.md).

---

## Package Layout

| File | Role |
|---|---|
| [`Challenge.lean`](./Challenge.lean) | Standalone pure-Mathlib4 statement interface (33 audited definitions/structures/projections and 7 `sorry`-stubbed headline theorems) |
| [`Solution.lean`](./Solution.lean) | Comparator solution root proving all 7 headline theorems cleanly from `PolarizedMMSharp` with zero `sorry` |
| [`Audit.lean`](./Audit.lean) | `#print axioms` and programmatic `Challenge` vs. `Solution` kernel equality, inductive-constructor, and foundation audit |
| [`PolarizedMMSharp.lean`](./PolarizedMMSharp.lean) | Library umbrella importing `Defs`, `Compression`, and `CircuitBridge` |
| [`PolarizedMMSharp/Defs.lean`](./PolarizedMMSharp/Defs.lean) | Shared bilinear tensor-rank, `MCCircuit`, `f2MM`, and discrete-derivative definitions matching `Challenge.lean` identically |
| [`PolarizedMMSharp/Compression.lean`](./PolarizedMMSharp/Compression.lean) | Arbitrary-field Rank-Nullity split, Strassen cube bound, 1-D line-projection sharp compression (`rect_row_filtration_sharp`), sharp square cascade (`polarized_sharp_square_extraction`), direct square tensor-rank preservation, exact $D \times D$ block obstruction, and exact $h = n^2$ annihilation threshold |
| [`PolarizedMMSharp/CircuitBridge.lean`](./PolarizedMMSharp/CircuitBridge.lean) | Pure-$\mathbb{Z}$ Walsh squaring, alternating rank-$\le 2$ polar-form span, subspace pullback, and direct square $\mathbb{F}_2$ circuit tensor-rank bounds |
| [`verify_track19.py`](./verify_track19.py) | Independent constructive & exhaustive Python verifier (`python3 -W error -B verify_track19.py`) covering all 30,680 pure-$\mathbb{N}$ triples for $1 \le n \le 12$, exhaustive $c^4$ matrix-unit checks over $\mathbb{F}_2$ and $\mathbb{F}_3$, and exhaustive $36/36$ $\mathrm{GL}_2(\mathbb{F}_2)^2$ obstruction verification |
| [`comparator.json`](./comparator.json) & [`formalization.yaml`](./formalization.yaml) | `lake comparator` (`enable_nanoda: true`) and Palomar v0.4 metadata |

---

## Building and Verifying

```bash
# 1. Fetch Mathlib4 cache (optional)
lake exe cache get

# 2. Build Challenge, Solution, and Audit (and verify zero warnings on PolarizedMMSharp, Solution, and Audit)
LEAN_NUM_THREADS=2 lake build Challenge Solution Audit
LEAN_NUM_THREADS=2 lake build --wfail PolarizedMMSharp Solution

# 3. Print full Audit verification output directly with warnings-as-errors
lake env lean -DwarningAsError=true Audit.lean

# 4. Run the independent constructive & exhaustive Python verifier
python3 -W error -B verify_track19.py
```

For Comparator / Nanoda replay (when `comparator` is installed on `PATH`):

```bash
export PATH="$(dirname "$(elan which lean)"):$PATH"
lake comparator
```

## License

Licensed under the Apache License, Version 2.0 (see [`LICENSE`](./LICENSE)).
