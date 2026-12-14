# Track 35 Brief: Sharp General-`s` Exterior 4-Form Koszul Rigidity (`4s + 2`), Galois Obstruction Family `𝔽_{2^s}^4`, Unstructured `(2, 2)` Degree-4 `MM_n` Collapse (`t₄ = o(n)`), & Exact `4r² + 8r + 2` `polarForm` Wall

**Status:** 100% formalized and kernel-verified in [`RhoFloor/Frontier/Track35.lean`](../../../RhoFloor/Frontier/Track35.lean) (`4,645` lines, `36` public theorems, `57` public lemmas, `0` warnings under `--wfail`, strictly `[propext, Classical.choice, Quot.sound]`, importing only Mathlib4 + `Track23`).

---

## Executive Summary

Track 35 completely resolves **Blueprint B Tier B-II (`B2.1`–`B2.4`)**, advancing beyond the bounded-rank degree-4 barrier of Track 23 (`r · d₃`) to **completely unstructured arbitrary-rank `(2, 2)` degree-4 gates** (zero symplectic-rank cap on the quadratic operands!), while pinning down the exact algebraic obstruction and exact threshold for exterior 4-form syzygies over `𝔽₂`.

### Four Headline Results Proved Unconditionally in Lean 4

1. **Exact Degree-4 Gate Anatomy & `4r² + 8r + 2` `polarForm` Wall (`B2.1`):**
   - For any quadratics $q_1, q_2 : \mathbb{F}_2^N \to \mathbb{F}_2$, the exact 4-term Fourier identity $(-1)^{q_1 q_2} = \frac{1}{2}(1 + (-1)^{q_1} + (-1)^{q_2} - (-1)^{q_1 + q_2})$ holds.
   - For the disjoint bent quartic $f_r(x_1, x_2) = q_r(x_1) \cdot q_r(x_2)$ on $4r$ variables ($r \ge 1$):
     - Exact Hamming weight $\operatorname{wt}(f_r) = (2^{2r-1} - 2^{r-1})^2 < 2^{4r-2}$ (strictly below quarter weight!).
     - Exact bias $\mathbb{E}[(-1)^{f_r}] = \frac{1}{2} + 2^{-r} - 2^{-(2r+1)} > \frac{1}{2}$ (explaining why Track 23's naive quarter-weight rank-vs-bias dichotomy does **not** directly control high-rank degree-4 gates!).
     - **Exact** two-argument `polarForm` separable $\mathbb{F}_2$-rank:
       $$\operatorname{rank}_{\mathrm{sep}}\!\big(\operatorname{polarForm}(f_r)\big) \;=\; 4r^2 + 8r + 2 \qquad (\forall r \ge 1),$$
       proved both from above (explicit 7-block decomposition) and from below (7-block sparse-evaluation linear independence of both left and right factors).

2. **Pointwise-Sharp General-`s` Exterior 4-Form Koszul Rigidity (`B2.2b` & `B2.3`):**
   - **Exact Algebraic Bridge:** For any quadratics $q_i, r_i$ with alternating polar forms $\omega_i, u_i \in \Lambda^2(E)$, $\sum_{i=1}^s q_i r_i$ lies in $\mathrm{RM}(3)$ **if and only if** $\sum_{i=1}^s \omega_i \wedge u_i = 0$ in $\Lambda^4(E)$.
   - **General-`s` Flagship Theorem (`exterior_4form_koszul_rigidity_general_s`):** For **EVERY** $s \in \mathbb{N}$, if $\omega_1, \dots, \omega_s \in \Lambda^2(\mathbb{F}_2^N)$ satisfy
     $$\min_{c \in \mathbb{F}_2^s \setminus \{0\}} \operatorname{rank}\!\Big(\sum_{i=1}^s c_i \omega_i\Big) \;\ge\; 4s + 2,$$
     then **EVERY** 4-form syzygy $\sum_{i=1}^s \omega_i \wedge u_i = 0$ is Koszul-trivial: there exists a symmetric matrix $A \in \mathbb{F}_2^{s \times s}$ ($A_{ij} = A_{ji}$) with $u_i = \sum_{j=1}^s A_{ij} \omega_j$. Equivalently, $\dim_{\mathbb{F}_2} \ker\!\big((u_1, \dots, u_s) \mapsto \sum \omega_i \wedge u_i\big) = \frac{s(s+1)}{2}$.
   - Specializes directly to **`s = 1` (`min_rank ≥ 6`, `ker_dim = 1`)** and **sharp `s = 2` (`B2.2b`, `min_rank ≥ 10`, `ker_dim = 3`)**.
   - **Elementary Three-Step Proof (no Kronecker canonical form!):** Proved via three clean linear-algebraic lemmas, each needing only `min_rank ≥ 2s + 2`:
     - **L1 (3-Form Contraction Rigidity):** $\sum \alpha_i \wedge \Omega_i = 0$ in $\Lambda^3(H) \Rightarrow \alpha = 0$.
     - **L2 (Local-to-Global Span Rigidity):** $(\forall v,\; \iota_v u \in \operatorname{span}\{\iota_v \omega_j\}) \Rightarrow u \in \operatorname{span}\{\omega_j\}$.
     - **L3 (Wedge Independence):** $\sum A_{ij} \omega_i \wedge \omega_j = 0 \Rightarrow A_{ij} = A_{ji}$.

3. **Universal Sharp Galois Obstruction Family `𝔽_{2^s}^4` (`B2.2a` & General `s ≥ 1`):**
   - For **EVERY** $s \ge 1$, over $K = \mathbb{F}_{2^s}$ (`GaloisField 2 s`) on $V = K^4 \cong \mathbb{F}_2^{4s}$, restricting the $K$-bilinear symplectic form $\Omega = (x_0 y_1 + x_1 y_0) + (x_2 y_3 + x_3 y_2)$ and $\Omega' = x_0 y_2 + x_2 y_0$ along an $\mathbb{F}_2$-basis of $K$ produces explicit $\omega_1, \dots, \omega_s, u_1, \dots, u_s \in \Lambda^2(\mathbb{F}_2^{4s})$ with:
     - **every** nonzero $\mathbb{F}_2$-combination of $\omega_1, \dots, \omega_s$ having exact full rank **`4s`**, yet
     - $\sum \omega_i \wedge u_i = 0$ with $u_0$ having rank $2s < 4s$, hence **non-Koszul**!
   - Establishes the exact pointwise-sharp threshold dichotomy between `4s` and `4s + 2` for every $s \ge 1$ (`s = 1: 4 vs 6`, `s = 2: 8 vs 10`, `s = 3: 12 vs 14`, …).

4. **Unstructured Arbitrary-Rank `(2, 2)` Degree-4 `MM_n` Collapse (`B2.4`, `t₄ = o(n)`):**
   - Combining iterative low-rank alternating-span peeling (`mult = 1`, `min_rank ≥ 2 s* + 2`, codim `≤ 2 t₄² + t₄`), chronological greedy basis selection, affine-tail cuts (`≤ 2 t₄` cuts, killing cubic `ℓ · Q` cross-terms), and Lemma L3 symmetry (`∑ M_{ab} Q_a Q_b = ∑ M_{aa} Q_a` over `𝔽₂`!) collapses every canceled `(2, 2)` degree-4 gate chronologically onto a pure degree-3 program `P'` on `W₁` of codimension `≤ 2 t₄² + 3 t₄`!
   - Feeding `P'` directly into `Track23.deg3_non_erasure_one_cut_peeling` and the output-only bi-polar bridge yields unconditionally:
     $$R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n - \lfloor\sqrt{d_2(C) + 2 t_4^2 + 3 t_4}\rfloor}\right) \;\le\; 3150 \cdot \mathrm{mcSize}(C)$$
     (and Blueprint B's exact $d_2(C) + 4 t_4^2 + 2 t_4$ formula since $2 t_4^2 + 3 t_4 \le 4 t_4^2 + 2 t_4$ for all $t_4 \in \mathbb{N}$), **conquering up to $t_4 = o(n)$ completely unstructured arbitrary-rank `(2, 2)` degree-4 gates with ZERO symplectic-rank cap!**

---

## Honest Scope Notes

- `IsDeg3OrUnstructured22Program` handles programs whose gates exceeding degree `3` admit equivalent `(2, 2)` quadratic-times-quadratic factorizations through earlier wires (arbitrary rank); mixed `(1, 3)` + `(2, 2)` circuits can combine Track 35 with Track 23's `IsAffineSteppedAbove 3` in a direct follow-up.
- The codimension penalty scales quadratically in `t₄` (`2 t₄² + 3 t₄`), so extraction stays linear-scale (`Ω(n)`) for `t₄ = o(n)` (not `t₄ = Ω(n²)`).
- All Lean theorems in `Track35.lean` are 100% unconditional; asymptotic `liminf` circuit lower bounds follow externally by substituting any super-linear tensor-rank lower bound for `f2MMTensorRank`.
