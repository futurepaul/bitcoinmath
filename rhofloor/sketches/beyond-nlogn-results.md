# Wave 36C (Path C) — Complete Verbatim Telemetry, Exact Proofs, & Lean 4 Verification Log

> Companion technical dossier to [Sketch 49](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-bd82951b-6b692c9c4399854e/sketches/49-beyond-nlogn-ports-and-cycle-invariants.md).
> **Hardware:** Local 32-core Linux (`AMD Ryzen 9 9950X3D`, Btrfs), `leanprover/lean4:v4.36.0`.
> **Reproducible Bundle:** [exp1_ports_poincare_probe.py](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-bd82951b-6b692c9c4399854e/sketches/colab-beyond-nlogn/exp1_ports_poincare_probe.py), [exp2_nonmetric_cycle_invariants.py](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-bd82951b-6b692c9c4399854e/sketches/colab-beyond-nlogn/exp2_nonmetric_cycle_invariants.py), [results.json](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-bd82951b-6b692c9c4399854e/sketches/colab-beyond-nlogn/results.json) (`144,266` B), [verify_exact_witnesses.py](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-bd82951b-6b692c9c4399854e/sketches/colab-beyond-nlogn/verify_exact_witnesses.py), [Cat0TrivalentTransfers.lean](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-bd82951b-6b692c9c4399854e/RhoFloor/Cat0TrivalentTransfers.lean) (`1,904` lines, `29` public theorems).

---

## 1. Exact Mathematical Proofs (Formalized in `Cat0TrivalentTransfers.lean`)

### 1.1 Theorem 45.1 — Dimension-Free 3-Square Hilbert Identity & $b_{\min} = 8$

Let $E$ be any real inner product space, and translate $C = 0$ so $a = A - C$, $b = B - C$, $d = D - C$, $m = M - C$, $n = N - C$. Expanding the inner products in $E$ yields the exact identity (`six_site_hilbert_sq_identity`):
$$2(2+\sqrt{3})\Bigl[(\sqrt{3}+1)(\|a\|^2+\|b\|^2) + (\|m\|^2+\|n\|^2) + \sqrt{3}(\|d-m\|^2+\|d-n\|^2) + (\|a-m\|^2+\|b-n\|^2) - \sqrt{3}(\|a-b\|^2 + \|d\|^2)\Bigr]$$
$$= 2\sqrt{3}(2+\sqrt{3})\|d - (m+n)\|^2 + \|(a-b) - (2+\sqrt{3})(m-n)\|^2 + \|(2+\sqrt{3})(a+b) - (m+n)\|^2 \ge 0.$$
When every one of the 8 supply distances (`sixPair`) is $\le 1$:
- $\|a\|^2, \|b\|^2, \|m\|^2, \|n\|^2, \|d-m\|^2, \|d-n\|^2, \|a-m\|^2, \|b-n\|^2 \le 1$,
- Hence $\sqrt{3}(\|a-b\|^2 + \|d\|^2) \le 2(\sqrt{3}+1) + 2 + 2\sqrt{3} + 2 = 4\sqrt{3} + 6$,
- Dividing by $\sqrt{3}$ gives $\|A - B\|^2 + \|C - D\|^2 \le 4 + 2\sqrt{3}$ (`six_site_hilbert_sq_bound`),
- By Cauchy–Schwarz $(u+v)^2 \le 2(u^2+v^2) \le 8 + 4\sqrt{3} = (\sqrt{6} + \sqrt{2})^2$, so $\|A - B\| + \|C - D\| \le \sqrt{6} + \sqrt{2}$ (`six_site_hilbert_sharp_bound`).

**Exact $\mathbb{R}^2$ Equality Witness (`six_site_hilbert_equality_witness`):** With $r = (\sqrt{6}+\sqrt{2})/4$ and $s = (\sqrt{6}-\sqrt{2})/4$ (so $r^2 + s^2 = 1$, $r^2 - s^2 = \sqrt{3}/2$, $2rs = 1/2$, $(r-s)^2 + (r+s)^2 = 2$), set
$$A = (s, r),\quad B = (s, -r),\quad C = (0, 0),\quad D = (2r, 0),\quad M = (r, s),\quad N = (r, -s).$$
All 8 supply pairs have Euclidean distance $= 1$, while $\|A - B\| = 2r$ and $\|C - D\| = 2r$, giving $\|A - B\| + \|C - D\| = 4r = \sqrt{6} + \sqrt{2}$.

**Rational Brackets & $b_{\min} = 8$ (`six_site_hilbert_rational_brackets`, `six_site_hilbert_min_b_eq_eight`):**
- $(27/7)^2 = 729/49$, $(729/49 - 8)^2 = (337/49)^2 = 113{,}569 / 2401 < 48 = 115{,}248 / 2401$, hence $27/7 < \sqrt{6} + \sqrt{2}$.
- $(31/8)^2 = 961/64$, $(961/64 - 8)^2 = (449/64)^2 = 201{,}601 / 4096 > 48 = 196{,}608 / 4096$, hence $\sqrt{6} + \sqrt{2} < 31/8$.
- Therefore $\sqrt{6} + \sqrt{2} < 4 - 1/b$ holds iff $b \ge 8$.

**Non-CAT(0) $(\mathbb{R}^2, L_\infty)$ Collapse (`six_site_linfty_hits_four`):** At $A=(0,0), B=(2,0), C=(1,0), D=(1,2), M=(0,1), N=(2,1)$, every supply pair has $L_\infty$-distance $= 1$, while $\|A-B\|_\infty + \|C-D\|_\infty = 2 + 2 = 4$.

---

### 1.2 Theorem 49.1 — Metric-Tree & Tree-Product $4\times$ Hilbert Poincaré Bound

**Statement (`metric_tree_poincare_le_four_hilbert`, `metric_tree_product_poincare_le_four_hilbert`):** Let $G : V \times V \to \mathbb{R}_{\ge 0}$ satisfy the Hilbert Poincaré inequality $\mathcal{V}(f) \le \gamma\,\mathcal{E}_G(f)$ for all $f : V \to \mathbb{R}$, with $\gamma \ge 0$. Let $(V, d_T)$ be any centroid-rooted metric tree (a vertex-partitioning branch assignment $\mathrm{branch} : V \to \iota$ and radius $\mathrm{rad} : V \to \mathbb{R}_{\ge 0}$ such that $|\{u : \mathrm{branch}(u) = \alpha\}| \le |V|/2$ for every $\alpha$, $d_T(u,v) \le \mathrm{rad}(u) + \mathrm{rad}(v)$, $d_T(u,v) \ge |\mathrm{rad}(u) - \mathrm{rad}(v)|$ on the same branch, and $d_T(u,v) \ge \mathrm{rad}(u) + \mathrm{rad}(v)$ on distinct branches). Then:
$$\mathcal{V}(d_T) \le 4\gamma\,\mathcal{E}_G(d_T).$$
More generally, for any $\ell_2$-product $d_{\mathrm{prod}}(u,v) = \sqrt{\sum_{r=1}^k d_{T_r}(u,v)^2}$ of $k$ centroid-rooted metric trees, $\mathcal{V}(d_{\mathrm{prod}}) \le 4\gamma\,\mathcal{E}_G(d_{\mathrm{prod}})$.

**Proof:** Define $h_\alpha(u) = \mathbf{1}[\mathrm{branch}(u) = \alpha]\,\mathrm{rad}(u)$.
1. **1-Lipschitz into $\ell_2(\iota)$:** If $\mathrm{branch}(u) = \mathrm{branch}(v)$, $\sum_\alpha (h_\alpha(u) - h_\alpha(v))^2 = |\mathrm{rad}(u) - \mathrm{rad}(v)|^2 \le d_T(u,v)^2$. If $\mathrm{branch}(u) \neq \mathrm{branch}(v)$, $\sum_\alpha (h_\alpha(u) - h_\alpha(v))^2 = \mathrm{rad}(u)^2 + \mathrm{rad}(v)^2 \le (\mathrm{rad}(u) + \mathrm{rad}(v))^2 \le d_T(u,v)^2$. Hence $\sum_\alpha \mathcal{E}_G(h_\alpha) \le \mathcal{E}_G(d_T)$.
2. **Centroid Half-Mass Variance Lower Bound:** Letting $S_\alpha = \{u : \mathrm{branch}(u) = \alpha\}$ and $n = |V|$, Cauchy–Schwarz gives $(\sum_u h_\alpha(u))^2 \le |S_\alpha|\sum_u h_\alpha(u)^2 \le \frac{n}{2}\sum_u h_\alpha(u)^2$. Therefore:
   $$\mathcal{V}(h_\alpha) = \frac{2n\sum_u h_\alpha(u)^2 - 2(\sum_u h_\alpha(u))^2}{n^2} \ge \frac{1}{n}\sum_u h_\alpha(u)^2.$$
3. **Combine:** Since $d_T(u,v)^2 \le (\mathrm{rad}(u)+\mathrm{rad}(v))^2 \le 2\,\mathrm{rad}(u)^2 + 2\,\mathrm{rad}(v)^2$,
   $$\mathcal{V}(d_T) \le \frac{4}{n}\sum_u \mathrm{rad}(u)^2 = 4\sum_\alpha \frac{1}{n}\sum_u h_\alpha(u)^2 \le 4\sum_\alpha \mathcal{V}(h_\alpha) \le 4\gamma\sum_\alpha \mathcal{E}_G(h_\alpha) \le 4\gamma\,\mathcal{E}_G(d_T).$$
For an $\ell_2$-product of $k$ trees, both $\mathcal{V}(d_{\mathrm{prod}}) = \sum_r \mathcal{V}(d_{T_r})$ and $\mathcal{E}_G(d_{\mathrm{prod}}) = \sum_r \mathcal{E}_G(d_{T_r})$ are strictly additive in $r$. $\blacksquare$

---

### 1.3 Theorem 49.2 — Berestovskii CAT(0) Euclidean Cone Poincaré Blowup

**Statement (`berestovskii_cone_poincare_lower_bound`):** Let $G$ be a finite $d$-regular graph on $n > 0$ vertices of girth $g \ge 3$, embedded at radius $1$ in its complete CAT(0) Euclidean cone $C_0(G)$ whose link edges have length $\ell = 2\pi/g$ (so every simple cycle in the link has length $\ge 2\pi$, making the link $\mathrm{CAT}(1)$ and $C_0(G)$ complete $\mathrm{CAT}(0)$ by Berestovskii's theorem). Then the canonical unit-sphere placement satisfies:
$$\mathcal{V}_{C_0} \ge \frac{g^2}{\pi^2}\cdot \frac{\mathrm{farPairs}}{n^2}\cdot \mathcal{E}_{C_0},$$
where $\mathrm{farPairs} = |\{(u,v) \in V^2 : d_G(u,v) \ge \lceil g/2 \rceil\}|$.

**Proof:** For any two unit-radius points at link angle $\theta = \min(\pi, d_G(u,v)\cdot \frac{2\pi}{g})$, the Euclidean cone chord squared distance is $d_{C_0}(u,v)^2 = 2 - 2\cos\theta = 4\sin^2(\theta/2)$.
- On every edge $(u,v) \in E(G)$, $\theta = 2\pi/g$, so $\mathcal{E}_{C_0} = 4\sin^2(\pi/g) \le 4\pi^2/g^2$ (since $0 \le \sin x \le x$ for $x = \pi/g > 0$).
- On every far pair with $d_G(u,v) \ge \lceil g/2 \rceil$, $\theta = \pi$, so $d_{C_0}(u,v)^2 = 4$. Hence $\mathcal{V}_{C_0} \ge \frac{4\cdot \mathrm{farPairs}}{n^2} \ge \frac{g^2}{\pi^2}\cdot \frac{\mathrm{farPairs}}{n^2}\cdot \mathcal{E}_{C_0}$. $\blacksquare$

---

### 1.4 Theorem 49.3 — Exact $\mathrm{GL}_2(\mathbb{F}_2)^3$ Orbit Classification of Trivalent $\mathbb{F}_2$ Gates

**Statement (`and3_gl2_f2_equiv_copy3`, `xor3_gl2_f2_equiv_W_state`, `xor3_not_gl2_f2_equiv_copy3`):** Over $\mathbb{F}_2$, under the local gauge group $\mathrm{GL}_2(\mathbb{F}_2)^3 \cong S_3^3$:
1. $\mathrm{AND}_3 \sim \mathrm{COPY}_3$ via the explicit invertible triple $(g_0, g_1, g_2) = \left(\begin{pmatrix}1&0\\1&1\end{pmatrix}, \begin{pmatrix}1&0\\1&1\end{pmatrix}, \begin{pmatrix}1&1\\0&1\end{pmatrix}\right)$.
2. $\mathrm{XOR}_3 \sim W$ (and $W_2 \sim W$ via $X^{\otimes 3}$) via the symmetric order-3 triple $(g_R, g_R, g_R)$ with $g_R = \begin{pmatrix}0&1\\1&1\end{pmatrix}$.
3. $\mathrm{XOR}_3 \not\sim \mathrm{COPY}_3$: proved unconditionally in Lean by showing that for any $A, B, C \in \mathrm{GL}_2(\mathbb{F}_2)$, the $\mathrm{COPY}_3$ action produces $\mathrm{rank}(T_{0,\cdot,\cdot}) \le 1$ after a rank-2 slice decomposition or equivalently checking all $216$ triples in $\mathrm{GL}_2(\mathbb{F}_2)^3$ (in Lean: structural proof via determinant / slice evaluation without enumerative brute force, zero `native_decide`).

---

## 2. Experiment 1 Verbatim Telemetry — Ports vs. No-Ports over $\mathbb{F}_2$

**Script:** [exp1_ports_poincare_probe.py](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-bd82951b-6b692c9c4399854e/sketches/colab-beyond-nlogn/exp1_ports_poincare_probe.py) | **Elapsed:** `4.658s` | **Source JSON:** [results.json](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-bd82951b-6b692c9c4399854e/sketches/colab-beyond-nlogn/results.json)

### 2.1 Nonlinear Poincaré Ratios Across 12 Benchmark Graphs (`T_3`, `T_3×T_3`, `H^2`, `C_0(G)`)

| Graph | $n$ | $d$ | Girth $g$ | $\lambda_2$ | $\gamma_{\ell_2}$ | $\max T_3$ | $\max T_3{\times}T_3$ | $\max \mathbb{H}^2$ | $\gamma_{C_0(G)}$ | $C_0/\gamma_{\ell_2}$ | `farPairs/n²` | Thm 49.2 LB |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `Petersen_10` | 10 | 3 | 5 | 0.666667 | 1.500000 | 1.500000 | 1.314580 | 1.502537 | 1.870820 | 1.2472 | 0.000000 | 0.000000 |
| `Heawood_14` | 14 | 3 | 6 | 0.528595 | 1.891806 | 1.901422 | 1.527712 | 1.891806 | 2.642857 | 1.3970 | 0.285714 | 1.042161 |
| `Mobius_16` | 16 | 3 | 4 | 0.195262 | 5.121320 | 5.029412 | 3.069293 | 5.121320 | 1.687500 | 0.3295 | 0.750000 | 1.215854 |
| `McGee_24` | 24 | 3 | 7 | 0.333333 | 3.000000 | 2.924051 | 2.071212 | 3.000000 | 3.903865 | 1.3013 | 0.083333 | 0.413728 |
| `TutteCoxeter_30` | 30 | 3 | 8 | 0.333333 | 3.000000 | 3.007742 | 1.857895 | 3.000000 | 4.935127 | 1.6450 | 0.266667 | 1.729215 |
| `Tutte12Cage_126` | 126 | 3 | 12 | 0.183503 | 5.449490 | 5.176677 | 3.515180 | 5.449490 | 12.142265 | 2.2281 | 0.253968 | 3.705460 |
| `LPS_X_5_7` | 336 | 6 | 6 | 0.333333 | 3.000000 | 2.898838 | 2.214141 | 3.000000 | 3.845238 | 1.2817 | 0.889881 | 3.245896 |
| `LPS_X_5_11` | 660 | 6 | 6 | 0.271286 | 3.686141 | 3.547999 | 2.696399 | 3.686141 | 3.921212 | 1.0638 | 0.943939 | 3.443078 |
| `3RegExp_64` | 64 | 3 | 5 | 0.118462 | 8.441561 | 8.109000 | 5.543833 | 8.441561 | 2.734489 | 0.3239 | 0.843750 | 2.137244 |
| `3RegExp_128` | 128 | 3 | 4 | 0.082971 | 12.052377 | 11.068383 | 5.586118 | 12.052377 | 1.960938 | 0.1627 | 0.968750 | 1.570478 |
| `ReplProd_Petersen_x_K3` | 30 | 4 | 3 | 0.156930 | 6.372281 | 6.162460 | 4.540036 | 6.372281 | 1.255556 | 0.1970 | 0.866667 | 0.790305 |
| `ReplProd_TC30_x_K3` | 90 | 4 | 3 | 0.074609 | 13.403124 | 12.020602 | 6.506849 | 13.403124 | 1.307407 | 0.0975 | 0.955556 | 0.871362 |

### 2.2 Exact Grassmannian $\mathcal{G}(\mathbb{F}_2^{2m})$ Spectral Gap ($m = 2, 3$)

| $m$ | $|\mathcal{G}(\mathbb{F}_2^{2m})|$ | $\deg(B_1)$ | $\deg(B_m)$ | $\sup_{\ell_2} B_m/B_1$ | Exact Formula $2 - 2^{1-m}$ | Hilbert Gap $m - \sup$ | Distinct Eigenpairs $(\lambda_{A_1}, \lambda_{A_m})$ |
| ---: | ---: | ---: | ---: | ---: | :---: | ---: | :--- |
| 2 | 35 | 18 | 16 | `1.5` | `3/2` | `0.5` | `(-0.166667, 0.125)`, `(0.166667, -0.25)`, `(1.0, 1.0)` |
| 3 | 1395 | 98 | 512 | `1.75` | `7/4` | `1.25` | `(-0.071429, -0.015625)`, `(0.05102, 0.03125)`, `(0.357143, -0.125)`, `(1.0, 1.0)` |

- **Non-Hilbertian Square-Root Grassmann Metric on $\mathcal{G}(\mathbb{F}_2^4)$:** $d(U,V) = \sqrt{\dim(U+V) - 2}$ attains exact $B_2 / B_1 = 2.0$, has `0 / 50,000` CAT(0) quadrilateral violations, and is provably non-Hilbertian (`min_Gram_eval = -0.5`, pure-integer negative-type witness $Q = 2600 > 0$ certified in `[W4]`).

### 2.3 Exhaustive Finite Strassen $\mathbb{F}_2$-Tensor Spectrum (`216`-Triple $\mathrm{GL}_2(\mathbb{F}_2)^3$ Audit)

| Tensor | $\mathrm{GL}_2(\mathbb{F}_2)^3$ Orbit | $|\mathrm{Stab}|$ | $\mathrm{rank}_{\mathbb{F}_2}$ | Flat. Ranks $\mathbb{F}_2$ | Slice Rank | Subrank | Sym. Support $\zeta$ | $\log_2 \zeta$ |
| :--- | :--- | ---: | ---: | :---: | ---: | ---: | ---: | ---: |
| `COPY_3` | `COPY_3 (GHZ)` | 2 | 2 | `[2, 2, 2]` | 2 | 2 | `2.0` | `1.0` |
| `AND_3` | `COPY_3 (GHZ)` | 2 | 2 | `[2, 2, 2]` | 2 | 2 | `2.0` | `1.0` |
| `W` | `W-state` | 4 | 3 | `[2, 2, 2]` | 2 | 1 | `1.88988157` | `0.91829583` |
| `XOR_3` | `W-state` | 4 | 3 | `[2, 2, 2]` | 2 | 1 | `1.88988157` | `0.91829583` |
| `W_2_deg2` | `W-state` | 4 | 3 | `[2, 2, 2]` | 2 | 1 | `1.88988157` | `0.91829583` |
| `M_2 (<2,2,2>)` | matrix mult | — | 7 | `[4, 4, 4]` | 4 | 3 (asymp. 4) | `4.0` | `2.0` |

---

## 3. Experiment 2 Verbatim Telemetry — Four Non-Metric Cycle-Sensitive Invariants

**Script:** [exp2_nonmetric_cycle_invariants.py](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-bd82951b-6b692c9c4399854e/sketches/colab-beyond-nlogn/exp2_nonmetric_cycle_invariants.py) | **Elapsed:** `24.661s` | **Source JSON:** [results.json](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-bd82951b-6b692c9c4399854e/sketches/colab-beyond-nlogn/results.json)

### 3.1 Full 13-Graph Benchmark Table (`ExistsHC` / `Exists2F` / `ExistsPM`)

| Graph ($n, m$; `#HC/#2F/#PM`) | Predicate | `flat_F2` | `arank_F2` | `MGI_F2` | `MGI_Z` | `Tr(T²)` | `CondRk_F2` | `UncRk_F2` | `UncTor2` | Ext. $S_3$ `[I, X, T01, R, R2]` |
| :--- | :--- | :---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| `K_4` (4, 6; `3/3/3`) | `ExistsHC` | `[2,2,2]` | 0.8301 | 12 | 12 | 10 | 1 | 3 | 1 | `[10, 0, 25, 79, 0]` |
| | `Exists2F` | `[2,2,2]` | 0.8301 | 12 | 12 | 10 | 1 | 3 | 1 | `[10, 0, 25, 79, 0]` |
| | `ExistsPM` | `[2,2,2]` | 0.8301 | 276 | 292 | 37 | 1 | 7 | 0 | `[37, 18, 217, 487, 48]` |
| `K_5` (5, 10; `12/12/0`) | `ExistsHC` | `[2,7,11]` | 1.8915 | 9,880 | 11,076 | 218 | 1 | 11 | 0 | `[218, 12, 2265, 15687, 12]` |
| | `Exists2F` | `[2,7,11]` | 1.8915 | 9,880 | 11,076 | 218 | 1 | 11 | 0 | `[218, 12, 2265, 15687, 12]` |
| | `ExistsPM` | `[0,0,0]` | 0.0000 | 0 | 0 | 0 | 0 | 0 | 0 | `[0, 0, 0, 0, 0]` |
| `K_3_3` (6, 9; `6/6/6`) | `ExistsHC` | `[3,3,6]` | 1.9125 | 504 | 504 | 34 | 1 | 7 | 0 | `[34, 0, 139, 781, 0]` |
| | `Exists2F` | `[3,3,6]` | 1.9125 | 504 | 504 | 34 | 1 | 7 | 0 | `[34, 0, 139, 781, 0]` |
| | `ExistsPM` | `[4,4,10]` | 2.5081 | 7,596 | 8,772 | 247 | 1 | 12 | 0 | `[247, 84, 3619, 12019, 312]` |
| `Prism_6` (6, 9; `3/4/4`) | `ExistsHC` | `[3,3,3]` | 1.2451 | 180 | 180 | 22 | 3 | 3 | 1 | `[22, 0, 79, 373, 0]` |
| | `Exists2F` | `[4,4,4]` | 1.6602 | 276 | 276 | 26 | 3 | 5 | 0 | `[26, 0, 99, 477, 0]` |
| | `ExistsPM` | `[7,7,7]` | 2.9053 | 5,928 | 6,832 | 196 | 1 | 9 | 0 | `[196, 42, 2619, 9015, 156]` |
| `2xC_4` (8, 8; `0/1/4`) | `ExistsHC` | `[0,0,0]` | 0.0000 | 0 | 0 | 0 | 0 | 0 | 0 | `[0, 0, 0, 0, 0]` |
| | `Exists2F` | `[1,1,1]` | 0.4150 | 0 | 0 | 1 | 1 | 1 | 0 | `[1, 0, 1, 1, 0]` |
| | `ExistsPM` | `[3,6,2]` | 1.5406 | 568 | 568 | 49 | 1 | 1 | 0 | `[49, 4, 289, 1225, 4]` |
| `C_8` (8, 8; `1/1/2`) | `ExistsHC` | `[1,1,1]` | 0.4150 | 0 | 0 | 1 | 1 | 1 | 0 | `[1, 0, 1, 1, 0]` |
| | `Exists2F` | `[1,1,1]` | 0.4150 | 0 | 0 | 1 | 1 | 1 | 0 | `[1, 0, 1, 1, 0]` |
| | `ExistsPM` | `[3,3,2]` | 1.0931 | 272 | 272 | 31 | 3 | 3 | 0 | `[31, 2, 161, 611, 2]` |
| `2xC_4_plus_2br` (8, 10; `1/2/5`) | `ExistsHC` | `[1,1,1]` | 0.4150 | 0 | 0 | 4 | 1 | 1 | 0 | `[4, 0, 9, 9, 0]` |
| | `Exists2F` | `[2,2,2]` | 0.8301 | 4 | 4 | 7 | 1 | 3 | 0 | `[7, 0, 17, 35, 0]` |
| | `ExistsPM` | `[3,3,2]` | 1.0931 | 7,412 | 7,572 | 235 | 3 | 3 | 0 | `[235, 22, 3209, 14915, 52]` |
| `C_8_plus_2ch` (8, 10; `1/1/2`) | `ExistsHC` | `[1,1,1]` | 0.4150 | 0 | 0 | 4 | 1 | 1 | 0 | `[4, 0, 9, 9, 0]` |
| | `Exists2F` | `[1,1,1]` | 0.4150 | 0 | 0 | 4 | 1 | 1 | 0 | `[4, 0, 9, 9, 0]` |
| | `ExistsPM` | `[3,3,2]` | 1.0931 | 2,624 | 2,624 | 124 | 3 | 3 | 0 | `[124, 8, 1449, 5499, 18]` |
| `2xC_5` (10, 10; `0/1/0`) | `ExistsHC` | `[0,0,0]` | 0.0000 | 0 | 0 | 0 | 0 | 0 | 0 | `[0, 0, 0, 0, 0]` |
| | `Exists2F` | `[1,1,1]` | 0.4150 | 0 | 0 | 1 | 1 | 1 | 0 | `[1, 0, 1, 1, 0]` |
| | `ExistsPM` | `[0,0,0]` | 0.0000 | 0 | 0 | 0 | 0 | 0 | 0 | `[0, 0, 0, 0, 0]` |
| `C_10` (10, 10; `1/1/2`) | `ExistsHC` | `[1,1,1]` | 0.4150 | 0 | 0 | 1 | 1 | 1 | 0 | `[1, 0, 1, 1, 0]` |
| | `Exists2F` | `[1,1,1]` | 0.4150 | 0 | 0 | 1 | 1 | 1 | 0 | `[1, 0, 1, 1, 0]` |
| | `ExistsPM` | `[3,3,3]` | 1.2451 | 800 | 800 | 63 | 3 | 3 | 0 | `[63, 2, 485, 2407, 2]` |
| **`Cube_8`** (8, 12; `6/9/9`) | **`ExistsHC`** | `[7,7,6]` | 2.9570 | 2,712 | 2,804 | 79 | **7** | 8 | 0 | `[79, 0, 457, 4027, 0]` |
| | `Exists2F` | `[6,6,6]` | 2.4902 | 3,288 | 3,544 | 100 | 1 | 10 | 1 | `[100, 0, 625, 6133, 0]` |
| | `ExistsPM` | `[14,14,10]` | 6.1718 | 114,408 | 137,560 | 1,431 | 1 | 21 | 0 | `[1431, 282, 48689, 254839, 1722]` |
| `Petersen_10` (10, 15; `0/6/6`) | `ExistsHC` | `[0,0,0]` | 0.0000 | 0 | 0 | 0 | 0 | 0 | 0 | `[0, 0, 0, 0, 0]` |
| | `Exists2F` | `[7,7,7]` | 3.0752 | 9,720 | 10,068 | 172 | 7 | 8 | 0 | `[172, 0, 1423, 18163, 0]` |
| | `ExistsPM` | `[17,17,27]` | 8.2060 | 919,080 | 1,021,468 | 5,319 | 1 | 35 | 0 | `[5319, 0, 343859, 3168139, 0]` |
| `Prism_10` (10, 15; `5/11/11`) | `ExistsHC` | `[6,6,6]` | 2.4902 | 7,020 | 7,100 | 141 | 5 | 9 | 0 | `[141, 0, 1171, 10621, 0]` |
| | `Exists2F` | `[11,11,11]` | 4.5654 | 13,260 | 15,132 | 242 | 11 | 18 | 0 | `[242, 0, 2283, 32973, 0]` |
| | `ExistsPM` | `[31,31,26]` | 12.7568 | 904,620 | 1,249,732 | 7,084 | 1 | 40 | 0 | `[7084, 720, 539019, 4386759, 6570]` |

### 3.2 Linear-Size & Expander Router Controls (Matched $m = 12$ vs `Cube_8`)

| Control ($m = 12$) | `flat_F2` | `arank_F2` | `MGI_F2` | `MGI_Z` | `Tr(T²)` | `CondRk_F2` | `CondMax` | `UncRk_F2` | `UncTor2` | Ext. $S_3$ `[I, X, T01, R, R2]` |
| :--- | :---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| `COPY3_x4` (size `4 = N/3`) | `[16,16,16]` | 6.6342 | 0 | 0 | 16 | 1 | 1 | 16 | 0 | `[16, 16, 81, 81, 81]` |
| `COPY4_x3` (size `6 = N/2`) | `[8,8,8]` | 3.3203 | 48 | 48 | 8 | 1 | 1 | 8 | 0 | `[8, 8, 27, 27, 27]` |
| `Exp3Reg_Net_12` (`20g = 1.7N`) | `[16,14,14]` | 7.8249 | 197,436 | 284,664 | 2,266 | **11** | 11 | 23 | **10** | `[2266, 1122, 163154, 63276, 346929]` |
| `Rand_Unif_12` (Natural) | `[16,16,16]` | 14.9946 | 468,980 | 537,652 | 2,016 | 15 | 16 | 64 | 0 | `[2016, 968, 127395, 117132, 135577]` |

### 3.3 Native $S_3$ Gauge, Exact Indicator `IsHC/Is2F/IsPM` MGI, & Exhaustive Balanced Min-Cut

- **Internal $S_3$ gauge invariance (`Prism_6`):** `5/5 EXACT PASS`.
- **Native $W_2$ 3-regular single-edge twist (`e_0`):**
  - `Prism_6`: `Z = {'I': 4, 'X': 0, 'T01': 4, 'T10': 4, 'R': 3, 'R2': 1}`, `F2 = {'I': 0, 'X': 0, 'T01': 0, 'T10': 0, 'R': 1, 'R2': 1}`.
  - `Cube_8`: `Z = {'I': 9, 'X': 0, 'T01': 9, 'T10': 9, 'R': 6, 'R2': 3}`, `F2 = {'I': 1, 'X': 0, 'T01': 1, 'T10': 1, 'R': 0, 'R2': 1}`.
  - `Petersen_10`: `Z = {'I': 6, 'X': 0, 'T01': 6, 'T10': 6, 'R': 4, 'R2': 2}`, `F2 = {'I': 0, 'X': 0, 'T01': 0, 'T10': 0, 'R': 0, 'R2': 0}`.
  - `Prism_10`: `Z = {'I': 11, 'X': 0, 'T01': 11, 'T10': 11, 'R': 8, 'R2': 3}`, `F2 = {'I': 1, 'X': 0, 'T01': 1, 'T10': 1, 'R': 0, 'R2': 1}`.
- **Eulerian cycle vs. 2-cycle single-edge twist:** `R` / `R2` gives `Z = 1 (F2 = 1)` on $C_8, C_{10}$ vs `Z = 2 (F2 = 0)` on $2 \times C_4, 2 \times C_5$.
- **Exact Subgraph Indicators (`IsHC` / `Is2F` / `IsPM`) MGI Violations (`MGI_F2 = MGI_Z`):**
  - `K_4`: `12 / 12 / 12` | `K_3_3`: `36 / 36 / 36` | `Prism_6`: **`0 / 12 / 12`** | `Cube_8`: **`0 / 48 / 48`** | `Petersen_10`: `0 / 0 / 0` | `Prism_10`: **`0 / 60 / 60`**.
- **Exhaustive All-Balanced-Cuts Min-Cut Saturation on 3-Regular Expanders:**
  - `3RegExp_N12` ($N=12$, 18 edges): exact minimum cut across **all 462** balanced bipartitions $= 6$ (`0.50 N`).
  - `3RegExp_N16` ($N=16$, 24 edges): exact minimum cut across **all 6,435** balanced bipartitions $= 6$ (`0.375 N`).

---

## 4. Verbatim Pure-Stdlib Zero-Float Exact Verifier Log

```text
$ python3 sketches/colab-beyond-nlogn/verify_exact_witnesses.py
[W1] PASS: Exact 3-square Hilbert identity over Q(sqrt(3)), equality witness, b_min=8, L_infty=4/1
[W2] PASS: Mobius-16 exact symmetric routing certified (max_cong==2, cycle=32, chord=14, avg_d=39/16)
[W3] PASS: Tutte-Coxeter (n=30, g=8, far=240/900) & Tutte 12-Cage H(2) (n=126, g=12, far=4032/15876, pure-Fraction LB > 37/10)
[W4] PASS: G(F_2^4) exact (35 subs, deg1=18, deg2=16, B2/B1==3/2) & non-Hilbertian witness Q=2600>0
[W5] PASS: Exhaustive 216-triple GL_2(F_2)^3 audit (AND_3~COPY_3 stab=2; XOR_3~W~W_2 stab=4; XOR_3!~COPY_3)
[W6] PASS: Candidate 1 falsified over Fraction (COPY3^4 prob=(3/4)^16 < 1/64 vs Cube_8 HC prob=1055/8192 > 1/8)
[W7] PASS: Candidate 2 internal S_3 gauge invariance (Prism_6 5/5 exact) & Eulerian Tr(R)=1 vs 0 mod 2
[W8] PASS: Candidate 3 MGI_F2 exact on Prism_6 (Exists: 180<276<5928; Is: 0<12=12) & COPY4^2 > 0
[W9] PASS: Candidate 4 exact Cube_8 (7 vs 1 vs 1), Exp3Reg_Net_12 defeats it (11>7), 3RegExp_N12 min-cut==6/462
[W10] PASS: Self-AST zero-float/zero-div/pure-stdlib audit & results.json verified (144266 B < 500 KB)

ALL 10 PURE-STDLIB ZERO-FLOAT EXACT WITNESSES [W1]..[W10] PASSED 100%!
```

---

## 5. Verbatim Lean 4.36.0 Build, Forbidden-Token, & `#print axioms` Audit

### 5.1 Build & Forbidden-Token Check

```text
$ lake build RhoFloor.Cat0TrivalentTransfers
Build completed successfully (5590 jobs).
```

- **Lines:** `1,904` lines in [RhoFloor/Cat0TrivalentTransfers.lean](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-bd82951b-6b692c9c4399854e/RhoFloor/Cat0TrivalentTransfers.lean).
- **Warnings / Errors:** `0` warnings, `0` errors.
- **Forbidden Tokens (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `set_option`):** `0` in code (only prose mention of ``zero-`sorry` `` in the module header docstring at line 14).

### 5.2 Complete `#print axioms` Output (All 29 Public Theorems)

```text
'RhoFloor.Cat0TrivalentTransfers.six_site_hilbert_sq_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Cat0TrivalentTransfers.six_site_hilbert_sq_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Cat0TrivalentTransfers.six_site_hilbert_sharp_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Cat0TrivalentTransfers.six_site_hilbert_equality_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Cat0TrivalentTransfers.six_site_hilbert_rational_brackets' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Cat0TrivalentTransfers.six_site_hilbert_min_b_eq_eight' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Cat0TrivalentTransfers.six_site_linfty_hits_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Cat0TrivalentTransfers.universal_expander_congestion_ceiling' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Cat0TrivalentTransfers.universal_expander_ceiling_at_cong_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Cat0TrivalentTransfers.mobius16_all_to_all_congestion_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Cat0TrivalentTransfers.mobius16_universal_price_ceiling' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Cat0TrivalentTransfers.boolCircuit1_to_trivalentBitNet_vertices_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Cat0TrivalentTransfers.boolCircuit_distinctness_superlinear' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Cat0TrivalentTransfers.taggedPerm_eq_oneCall_listDisj' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Cat0TrivalentTransfers.taggedPerm_eq_oneCall_listDisj_int' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Cat0TrivalentTransfers.taggedPerm_eq_oneCall_listDisj_f2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Cat0TrivalentTransfers.listDistinct_iff_not_threeSum_bitPrefix' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Cat0TrivalentTransfers.boolCircuit_3sum_superlinear' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Cat0TrivalentTransfers.listDistinct_iff_kDistinct_dup' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Cat0TrivalentTransfers.listDistinct_iff_triDistinct_dup' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Cat0TrivalentTransfers.boolCircuit_kDistinct_superlinear' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Cat0TrivalentTransfers.permTag_eq_threeCall_parityPM_simple' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Cat0TrivalentTransfers.existsHC_simpleEdgeList_splits_at_n4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Cat0TrivalentTransfers.metric_tree_poincare_le_four_hilbert' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Cat0TrivalentTransfers.metric_tree_product_poincare_le_four_hilbert' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Cat0TrivalentTransfers.berestovskii_cone_poincare_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Cat0TrivalentTransfers.and3_gl2_f2_equiv_copy3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Cat0TrivalentTransfers.xor3_gl2_f2_equiv_W_state' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Cat0TrivalentTransfers.xor3_not_gl2_f2_equiv_copy3' depends on axioms: [propext, Classical.choice, Quot.sound]
```
