# Track 35 Brief: Sharp General-`s` Exterior 4-Form Koszul Rigidity (`4s + 2`), Galois Obstruction Family `𝔽_{2^s}^4`, Unstructured `(2, 2)` Degree-4 `MM_n` Collapse (`deg4GateCount ≤ t₄`), & Exact `4r² + 8r + 2` `polarForm` Wall

**Status:** 100% formalized and kernel-verified in [`RhoFloor/Frontier/Track35.lean`](../../../RhoFloor/Frontier/Track35.lean) (`4,645` lines, `36` public theorems, `57` public lemmas, `0` warnings under `--wfail`, strictly `[propext, Classical.choice, Quot.sound]`, importing only Mathlib4 + `Track23`).

---

## Executive Summary

Track 35 formalizes **Blueprint B Tier B-II**: it resolves `B2.1`, `B2.2a`, `B2.2b`, and `B2.3` completely and proves the **`deg4GateCount C.program ≤ t₄` gate-count variant of `B2.4` under `IsDeg3OrUnstructured22Program`** (removing the symplectic-rank cap of `Track23.track23_bounded_rank_deg4_beyond_track12` at the cost of changing the circuit predicate and using the gate-count parameter rather than the quotient-dimension variant `degQuotDim C.program 3 ≤ t₄` from `BlueprintB_Degree4AndMM.lean:259–266`, which remains open). Note also that `Track30` is a separate coupled-extraction track.

### Four Headline Results Proved Unconditionally in Lean 4

1. **Exact Degree-4 Gate Anatomy & `4r² + 8r + 2` `polarForm` Wall (`B2.1`):**
   - For any quadratics $q_1, q_2 : \mathbb{F}_2^N \to \mathbb{F}_2$, the exact 4-term Fourier identity $(-1)^{q_1 q_2} = \frac{1}{2}(1 + (-1)^{q_1} + (-1)^{q_2} - (-1)^{q_1 + q_2})$ holds.
   - For the **product of two disjoint bent quadratics** `disjointBentQuartic r` ($f_r(x_1, x_2) = q_r(x_1) \cdot q_r(x_2)$ on $4r$ variables, $r \ge 1$, with $q_r$ in classical Dickson normal form; note $f_r$ itself is not a bent function):
     - Exact Hamming weight $\operatorname{wt}(f_r) = (2^{2r-1} - 2^{r-1})^2 < 2^{4r-2}$ (strictly below quarter weight).
     - Exact bias $\mathbb{E}[(-1)^{f_r}] = \frac{1}{2} + 2^{-r} - 2^{-(2r+1)} > \frac{1}{2}$ (explaining why Track 23's quarter-weight rank-vs-bias dichotomy does not directly control high-rank degree-4 gates).
     - **Exact** two-argument `polarForm` separable $\mathbb{F}_2$-rank:
       $$\operatorname{rank}_{\mathrm{sep}}\!\big(\operatorname{polarForm}(f_r)\big) \;=\; 4r^2 + 8r + 2 \qquad (\forall r \ge 1),$$
       proved from above (explicit 7-block decomposition) and from below (7-block sparse-evaluation linear independence of both left and right factors).

2. **Pointwise-Sharp General-`s` Exterior 4-Form Koszul Rigidity (`B2.2b` & `B2.3`):**
   - **Exact Algebraic Bridge:** For any quadratics $q_i, r_i$ with alternating polar forms $\omega_i, u_i \in \Lambda^2(E)$, $\sum_{i=1}^s q_i r_i$ lies in $\mathrm{RM}(3)$ **if and only if** $\sum_{i=1}^s \omega_i \wedge u_i = 0$ in $\Lambda^4(E)$.
   - **General-`s` Rigidity Theorem (`exterior_4form_koszul_rigidity_general_s`):** For **EVERY** $s \in \mathbb{N}$, if $\omega_1, \dots, \omega_s \in \Lambda^2(\mathbb{F}_2^N)$ satisfy
     $$\min_{c \in \mathbb{F}_2^s \setminus \{0\}} \operatorname{rank}\!\Big(\sum_{i=1}^s c_i \omega_i\Big) \;\ge\; 4s + 2,$$
     then **EVERY** 4-form syzygy $\sum_{i=1}^s \omega_i \wedge u_i = 0$ is Koszul-trivial: there exists a symmetric matrix $A \in \mathbb{F}_2^{s \times s}$ ($A_{ij} = A_{ji}$) with $u_i = \sum_{j=1}^s A_{ij} \omega_j$. Equivalently, $\dim_{\mathbb{F}_2} \ker\!\big((u_1, \dots, u_s) \mapsto \sum \omega_i \wedge u_i\big) = \frac{s(s+1)}{2}$.
   - Specializes directly to **`s = 1` (`min_rank ≥ 6`, `ker_dim = 1`)** and **sharp `s = 2` (`B2.2b`, `min_rank ≥ 10`, `ker_dim = 3`)** (cf. the generic complex skew-symmetric pencil setting of Crispin Quiñonez–Lundqvist–Nenashev 2018, `arXiv:1803.08918`, which differs from our universal binary minimum-rank setting; we make no unverified global priority claim).
   - **Self-Contained Three-Step Proof (no Kronecker canonical form):** Proved via three linear-algebra lemmas, each requiring only `min_rank ≥ 2s + 2`:
     - **L1 (3-Form Contraction Rigidity):** $\sum \alpha_i \wedge \Omega_i = 0$ in $\Lambda^3(H) \Rightarrow \alpha = 0$.
     - **L2 (Local-to-Global Span Rigidity):** $(\forall v,\; \iota_v u \in \operatorname{span}\{\iota_v \omega_j\}) \Rightarrow u \in \operatorname{span}\{\omega_j\}$ via an elementary binary two-preimage union bound (cf. de Seguins Pazzis 2014, Thm 1.4, `arXiv:1406.3367`, which obtains the stronger finite-field reflexivity bound `min_rank > 2s - 2`).
     - **L3 (Wedge Independence):** $\sum A_{ij} \omega_i \wedge \omega_j = 0 \Rightarrow A_{ij} = A_{ji}$.

3. **Universal Sharp Galois Obstruction Family `𝔽_{2^s}^4` (`B2.2a` & General `s ≥ 1`):**
   - For **EVERY** $s \ge 1$, over $K = \mathbb{F}_{2^s}$ (`GaloisField 2 s`) on $V = K^4 \cong \mathbb{F}_2^{4s}$ (following the Weil-descent precedent for nontrivial degree-4 relations in Hodges–Petit–Schlather 2014, *Finite Fields Appl.* 30, Def. 2.1, Thms 3.3 & 5.1), restricting $\Omega = (x_0 y_1 + x_1 y_0) + (x_2 y_3 + x_3 y_2)$ and $\Omega' = x_0 y_2 + x_2 y_0$ along an $\mathbb{F}_2$-basis of $K$ yields explicit $\omega_1, \dots, \omega_s, u_1, \dots, u_s \in \Lambda^2(\mathbb{F}_2^{4s})$ with:
     - **every** nonzero $\mathbb{F}_2$-combination of $\omega_1, \dots, \omega_s$ having exact full rank **`4s`**, yet
     - $\sum \omega_i \wedge u_i = 0$ and $\neg \mathrm{IsKoszulSyzygy}(\omega, u)$: Lean proves $u_0$ is nonzero and singular ($e_1 \in \ker u_0$, hence $\operatorname{rank}(u_0) < 4s$, which already rules out $u_0 \in \operatorname{span}\{\omega_i\}$), while `verify_track35.py` additionally verifies the exact stronger fact $\operatorname{rank}(u_0) = 2s$ for $s = 1, 2, 3, 4$.
   - Pairs directly with the positive theorem to establish the exact pointwise-sharp threshold dichotomy between `4s` and `4s + 2` for every $s \ge 1$ (`s = 1: 4 vs 6`, `s = 2: 8 vs 10`, `s = 3: 12 vs 14`, …).

4. **Unstructured Arbitrary-Rank `(2, 2)` Degree-4 `MM_n` Collapse (`B2.4` Gate-Count Variant):**
   - Combining iterative low-rank alternating-span peeling (`mult = 1`, `min_rank ≥ 2 s* + 2`, codim `≤ 2 t₄² + t₄`), chronological greedy basis selection, affine-tail cuts (`≤ 2 t₄` cuts, killing cubic `ℓ · Q` cross-terms), and Lemma L3 symmetry collapses every canceled `(2, 2)` degree-4 gate chronologically onto a pure degree-3 program `P'` on `W₁` of codimension `≤ 2 t₄² + 3 t₄`.
   - Feeding `P'` directly into `Track23.deg3_non_erasure_one_cut_peeling` and the output-only bi-polar bridge yields unconditionally:
     $$R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n - \lfloor\sqrt{d_2(C) + 2 t_4^2 + 3 t_4}\rfloor}\right) \;\le\; 3150 \cdot \mathrm{mcSize}(C)$$
     (and Blueprint B's exact $d_2(C) + 4 t_4^2 + 2 t_4$ numerical formula since $2 t_4^2 + 3 t_4 \le 4 t_4^2 + 2 t_4$ for all $t_4 \in \mathbb{N}$). Note that $2 t_4^2 + 3 t_4$ is an **improved upper bound** over $4 t_4^2 + 2 t_4$, **not** a proved optimal codimension (e.g., at $t_4 = 1$, a lone quartic wire cannot cancel into a globally degree-$\le 3$ combination, so $0$ cuts suffice vs. the bound's $5$).

---

## Honest Scope Notes

- **Exact `IsDeg3OrUnstructured22Program` circuit class ([Track35.lean:L3025–L3036](../../../RhoFloor/Frontier/Track35.lean#L3025-L3036)):** Every gate `g < m` admits an equivalent factorization through earlier wires `< N + g` that is **EITHER** (a) a degree-`≤ 3` output whose **both** operands also have degree `≤ 3`, **OR** (b) a product of two degree-`≤ 2` operands (with genuinely unrestricted symplectic rank). Quartic wires **may** feed later AND gates when such an equivalent representation exists (e.g., inside a degree-`≤ 3` cancelling combination), whereas arbitrary nonlinear quartic reuse producing a cubic gate without a degree-`≤ 3` earlier-wire factorization is **excluded** — concrete 4-bit boundary witness: $A = ab$, $B = cd$, $G = AB$, $H = (G + 1 + A)(c + d + B) = c + d + cd + abc + abd$ ($\deg H = 3$, yet the left factor has degree 4).
- **Gate-count vs quotient-dimension variant of `B2.4`:** Track 35 formalizes `deg4GateCount C.program ≤ t₄`; the quotient-dimension variant `degQuotDim C.program 3 ≤ t₄` (`BlueprintB_Degree4AndMM.lean:259–266`, which differs when a single quartic wire is duplicated across many gates) remains open.
- **Exact linear-scale extraction condition & `d₂` definition:** `t₄ = o(n)` alone does **not** guarantee `Ω(n)` extraction (even at `t₄ = 0`, `d₂` can exceed `n²`). The exact sufficient condition formalized in `track35_unstructured_deg4_mm_linear_scale` (`L3874–L3886`) is **`d₂ + 2 t₄² + 3 t₄ ≤ (1 - ε) n²`** for fixed `ε > 0` (for example, `d₂ ≤ (1 - ε') n²` and `t₄ = o(n)`, or even `t₄ = Θ(n)` such as `d₂ = 0` and `t₄ = ⌊n/4⌋`). Crucially, `Track23`'s `d₂ = degQuotDim C.program 2` counts **all wires modulo degree-`≤ 2` functions**, so `d₂` includes quartic classes as well as cubic classes.
- **Unconditional Lean theorems vs external asymptotics:** All Lean theorems in `Track35.lean` are 100% unconditional; asymptotic `liminf` circuit lower bounds follow externally by substituting any super-linear tensor-rank lower bound for `f2MMTensorRank`.
