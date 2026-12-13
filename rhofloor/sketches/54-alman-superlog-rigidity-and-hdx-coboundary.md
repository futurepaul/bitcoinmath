# Sketch 54 — Josh Alman's Superlogarithmic Matrix Rigidity (`arXiv:2608.06592`), Odd-Field & $\mathbb{F}_2$ Weil Breakthroughs, `secp256k1` / `P-521` / Smart $n=p$, 3-Tensor Rigidity, & `openai/math` [177] Coboundary Expander Barrier

**Wave:** 37C (Linux Lane #2)  
**Primary Sources Dissected:**
1. Josh Alman, *"Superlogarithmic Matrix Rigidity for Walsh–Hadamard Matrices over $\mathbb{F}_3$"*, `arXiv:2608.06592v1` (August 6, 2026).
2. Josh Alman & Zihao Liang, *"Hardness Amplification for Matrix Rigidity"* (`arXiv:2502.19580`, Theorem 1.7) — cross-checked against $\mathbb{F}_2$ constant-fraction rigidity.
3. `openai/math` Manuscript 177, *"Bounded-degree coboundary expanders in every dimension"* (September 24, 2026, `OAI.CoboundaryExpanders`) — cross-checked for $\mathbb{F}_2$ matrix/circuit rigidity transfer.

**Companion Artifacts:**
- Formal Lean 4 module (`0 sorry`, `0 warnings`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only): [AlmanSuperlogRigidityFloor.lean](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-8a6765fc-a6ab056e9689444f/RhoFloor/AlmanSuperlogRigidityFloor.lean)
- Full verbatim telemetry, proof tables, & Lean axiom audit: [alman-superlog-rigidity-results.md](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-8a6765fc-a6ab056e9689444f/sketches/alman-superlog-rigidity-results.md)
- Reproducible experiment runner, compact telemetry (`28,231 B < 500 KB`), & zero-float exact verifier (`8/8 PASS`):
  - [run_experiments.py](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-8a6765fc-a6ab056e9689444f/sketches/colab-alman-superlog-rigidity/run_experiments.py)
  - [results.json](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-8a6765fc-a6ab056e9689444f/sketches/colab-alman-superlog-rigidity/results.json)
  - [verify_exact_witnesses.py](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-8a6765fc-a6ab056e9689444f/sketches/colab-alman-superlog-rigidity/verify_exact_witnesses.py)

---

## 1. Executive Verdict Table (Brutally Honest, Falsify-First)

| Target / Question | Verdict | Quantitative Bound / Exact Mechanism | Lean 4 Theorem (`0 sorry`) |
|---|---|---|---|
| **1. Alman (`arXiv:2608.06592`) on $H_n$ over $\mathbb{F}_3$** | **CONFIRMED & FULLY FORMALIZED** | $R_{H_n}^{\mathbb{F}_3}(n^2 / 80) > N^2 / 100$ for all $n \ge 2000$ ($N = 2^n$). Uses $TT^*$ / tensor-powered almost-orthogonality + random signed independent $k$-sparse column probes (NOT Razborov–Smolensky degree). | `alman_thm1_walsh_hadamard_f3_rigidity` |
| **2. Why Alman stops at $\Theta(\log^2 N)$ (can it reach $N^\varepsilon$ or $(\log N)^3$?)** | **NO — HARD TWO-JAW BARRIER** | **Unconditional Welch + Support-Collision Ceiling**: for ANY $k$-sparse probe space $\Omega$ ($|\Omega| \le S^k$) in dimension $D$ with signal $b \le e^{-\gamma k}$, Alman's Lemma 2 at ANY even moment $s = 2t$ is trapped between Welch ($k < \frac{\ln D}{4\gamma}$) and diagonal collision ($\ln M \le k \ln S < \frac{\ln D \ln S}{4\gamma}$). Caps matrices at $O(\log^2 N / \delta)$ and $m$-tensors at $O(m^2 \log^2 N / \delta)$ — NEVER $(\log N)^m$, NEVER $N^\varepsilon$. | `alman_lemma2_ksparse_quadratic_ceiling`, `welch_second_moment_lower_bound` |
| **3. Extension to ALL odd prime fields $\mathbb{F}_p$ ($p \ge 3$)** | **NEW POSITIVE EXTENSION (fixed $p$); COLLAPSES for large $p$** | Tuned multiplier $4 c^* \equiv \frac{p-1}{2} \pmod p$ yields Fourier decay base $\rho_p = \frac{1 + \sin(\pi / (2p))}{2} \le \frac{3}{4} \to \frac{1}{2}$, proving $R_{H_n}^{\mathbb{F}_p}(r) > N^2 / 100$ whenever $p^r \le 2^{n^2 / 50}$ ($r = \Omega(\log^2 N / \log p)$). **Honest ceiling:** when $p \ge 2^n = N$ (crypto primes, $\mathbb{R}/\mathbb{C}$), collapses back to $r \le n / 50 = O(\log N)$ because $M \le p^r$. | `walsh_hadamard_all_odd_primes_superlog_rigidity`, `alman_large_field_rank_collapse` |
| **4. Transfer to $\mathbb{F}_2$ ($L_p$, circulant binary poly-mul $T_p$, `secp256k1`, NIST `P-521`)** | **NEW BREAKTHROUGH OVER $\mathbb{F}_2$** | Combining Alman's Lemma 2 + $\mathbb{F}_2$ phase encoding $\operatorname{enc}(v)_x = p^{-1/2}(-1)^{v_x}$ + Weil character sums yields **explicit $\Omega(\log^2 p / \log \frac{1}{1-2\delta})$ constant-fraction $\mathbb{F}_2$-rigidity** for **EVERY $\delta \in (0, 1/2)$** (all the way to $\delta = \frac{1}{2} - \varepsilon$!) on Legendre–Hankel $L_p$, circulant binary polynomial multiplication $T_p$, and irreducible Weierstrass shift matrices $M_E$. Concrete kernel-verified 1% bounds: `secp256k1` **$r > 107,392$** ($421\log_2 p$, Python sharp cert $108,459$); NIST `P-521` **$r > 489,521$** ($941\log_2 p$, Python sharp cert $490,046$). | `f2_weil_overlap_rigidity_master`, `legendreHankelF2_superlog_rigidity_any_delta`, `circulantLegendreToeplitzF2_superlog_rigidity_any_delta`, `secp256k1_weierstrassShiftF2_rigidity_1pct`, `p521_weierstrassShiftF2_rigidity_1pct` |
| **5. Does $\mathbb{F}_2$ rigidity separate `secp256k1`/`P-521` from Smart $n=p$ anomalous curves?** | **NO — HONEST LOOPHOLE PROVED** | Every odd-order nonsingular short Weierstrass curve over $\mathbb{F}_p$ — **including EVERY Smart anomalous curve ($\#E(\mathbb{F}_p) = p$, ECDLP broken in poly-time)** — has an irreducible defining cubic and inherits the **EXACT SAME** $\Omega(\log^2 p)$ $\mathbb{F}_2$-rigidity floor! Verified on $\mathbb{F}_{1009}$: Smart $y^2 = x^3 + x + 79$ ($\#E = 1009$) and ordinary $y^2 = x^3 + 7$ ($\#E = 1029$) have identical rank $1009$ and $k=2$ overlap $0.119921$. | `smart_anomalous_loophole_same_rigidity` |
| **6. Does $L_p$ trigger Alman–Liang Thm 1.7 (Razborov amplification) or Valiant's $N^{1+\varepsilon}$?** | **NO — TWO INDEPENDENT OBSTRUCTIONS** | (a) Alman–Liang (`arXiv:2502.19580`, Thm 1.7) requires a Kronecker power $A^{\otimes n}$ AND error fraction $\frac{1}{2} - 2^{-n / 2^{(\log n)^{o(1)}}}$ at rank $n^{1+\varepsilon}$; $L_p$ is neither a Kronecker power nor rigid at rank $p^{o(1)}$. (b) Dvir–Liu (2020) proved circulant/Paley matrices are **NOT** Valiant-rigid at $r = N^{1-\varepsilon}$ over any field. | `alman_lemma2_ksparse_quadratic_ceiling` |
| **7. Other $\mathbb{F}_2$ targets ($H_n$, $\mathrm{IP}_n$, $\mathrm{DISJ}_n$, $\mathrm{PolyMul}$, $\mathrm{IntMul}$, $\mathrm{ExistsHC}$ vs $\mathrm{Exists2Factor}$)** | **FALSIFIED FOR ALMAN ENGINE** | $H_n \bmod 2$ has rank $1$; $\mathrm{IP}_n$ and $\mathrm{PolyMul}_{\mathrm{mid}}$ have rank $n = \log_2 N$; $\mathrm{DISJ}_n$ has full rank $2^n$ but $\mathrm{nnz} = 3^n = o(N^2)$ (rank-0 rigidity $\le 3^n$); $\mathrm{IntMul}_{\mathrm{mid}}$ and $K_6$ cut matrices for $\mathrm{ExistsHC}$ (rank 96) / $\mathrm{Exists2Factor}$ (rank 91) have max $k=2$ overlap $1.0$ (and avg $\approx 0.294$ from monotone upward closure), breaking Alman's small-overlap hypothesis. | `walshHadamardF2_rank_le_one`, `innerProductF2_rank_le_n`, `disjointnessF2_nnz_eq_three_pow` |
| **8. 3-Way Tensor Rigidity ($T_{\mathrm{quad}}^{(3)}$ over $\mathbb{F}_2$, $T_{\mathrm{mul}}^{(3)}$ over $\mathbb{F}_3$, slice-rank)** | **POSITIVE FOR CP-RANK ($\Omega(\log^2 N)$); SLICE-RANK FALSIFIED** | (a) $T_{\mathrm{quad}}^{(3)}[x,y,z] = \mathbf{1}[\chi_2(x^2+yx+z) = -1]$ restricted to the $p(p-1)/2$ irreducible quadratics achieves **explicit $\Omega(\log^2 p)$ CP-rank rigidity at $\Omega(p^3)$ corruptions over $\mathbb{F}_2$**. (b) $T_{\mathrm{mul}}^{(3)}[x,y,z] = (-1)^{\mathrm{Tr}(xyz)}$ has **100% exactly orthonormal** slices closed under $\odot$ on $\mathbb{F}_{2^n}^\times \times \mathbb{F}_{2^n}$. (c) **Slice-rank-2 explosion**: $L[x,y,z] = \delta_{x,0}\delta_{y,z} + \delta_{y,0}\delta_{x,z}$ has slice rank $2$, yet mode-3 weight-2 probes yield $\binom{N}{2} > 2^2$ distinct matrices for all $N \ge 4$, breaking Alman's $M \le 2^r$ gear. | `tensor3_quad_f2_cp_superlog_rigidity`, `tensor3MulSign_slices_exact_orthonormal`, `sliceRank2_mode3_image_card_ge_choose` |
| **9. `openai/math` [177] Bounded-Degree $\mathbb{F}_2$ Coboundary Expanders** | **NO RIGIDITY TRANSFER — PROVED SPARSE BARRIER** | Every simplicial coboundary matrix $\delta_i : C^i(X; \mathbb{F}_2) \to C^{i+1}(X; \mathbb{F}_2)$ has **exact row weight $i+2$**, hence $\mathrm{nnz}(\delta_i) = (i+2)|X(i+1)| = O_d(N)$ and **trivial rank-0 rigidity $\le O_d(N)$**. Worse, positive coboundary expansion forces vanishing cohomology $H^i = 0$ ($\ker \delta_i = \operatorname{im} \delta_{i-1}$ is ALSO $O_d(1)$-sparse!), and every single-face coboundary $\delta_i(\mathbf{1}_\sigma)$ has weight $\le D \binom{d+1}{i+2} = O_d(1)$ (constant minimum distance). | `coboundaryMatrix_row_nnz_eq`, `coboundaryMatrix_rigidity_zero_le`, `coboundary_expander_vanishing_cohomology`, `coboundary_single_face_weight_le` |

---

## 2. Primary-Source Dissection of Josh Alman (`arXiv:2608.06592`)

Josh Alman's August 6, 2026 breakthrough proves the first **superlogarithmic** rigidity lower bound for an explicit matrix at **constant error fraction** ($\Omega(N^2)$ entries changed): for the $N \times N$ Walsh–Hadamard matrix $H_n[x, y] = (-1)^{\langle x, y \rangle} \in \mathbb{F}_3^{2^n \times 2^n}$,
$$R_{H_n}^{\mathbb{F}_3}\!\left(\frac{\log_2^2 N}{80}\right) > \frac{N^2}{100} \qquad (\forall n \ge 2000).$$
By Valiant's depth-2 transfer (`valiant_rigidity_to_linear_circuit_lb`), this yields the first explicit depth-2 linear circuit lower bound over $\mathbb{F}_3$ against $\Theta(\log^2 N)$ middle gates requiring $\Omega(N^2)$ direct wires.

### The Exact 4-Gear Engine (NOT Polynomial Method / NOT Razborov–Smolensky)

Alman's proof completely bypasses Razborov–Smolensky polynomial degree and instead pairs complex phase encoding with a **tensor-powered $TT^*$ almost-orthogonality engine**:

1. **Gear 1 — Output-Cardinality vs. $s$-th Moment Overlap (Lemma 2, `alman_lemma_few_outputs`):**  
   Given any finite probe distribution $\Omega$ and unit vectors $q_\alpha, p_\alpha \in \mathbb{C}^N$ where $q_\alpha$ takes at most $M$ distinct values across $\alpha \in \Omega$, lifting to the $s$-th tensor power $p_\alpha^{\otimes s}, q_\alpha^{\otimes s} \in (\mathbb{C}^N)^{\otimes s}$ and applying Hölder + Cauchy–Schwarz + triangle inequality gives
   $$\left|\mathbb{E}_{\alpha \sim \Omega}\langle q_\alpha, p_\alpha\rangle\right|^{2s} \le M \cdot \max_{\gamma \in \Omega} \mathbb{E}_{\beta \sim \Omega} \left|\langle p_\gamma, p_\beta\rangle\right|^s.$$
   For a matrix $L \in \mathbb{F}_q^{N \times N}$ of rank $\le r$, the image $\{L v : v \in \mathbb{F}_q^N\}$ has cardinality at most $M \le q^r$.

2. **Gear 2 — Signal Lower Bound via Even-Power Jensen + Linear-Independence Conditioning (Lemma 3, `alman_lemma_signal`):**  
   Encode vectors $v \in \mathbb{F}_3^N$ via $\operatorname{enc}(v)_x = N^{-1/2} \omega^{v_x}$ ($\omega = e^{2\pi i / 3}$). Sample $\alpha = (y_1, \dots, y_k; \varepsilon_1, \dots, \varepsilon_k)$ uniformly over linearly independent $k$-tuples in $\mathbb{F}_2^n$ and signs $\varepsilon_j \in \{\pm 1\}$, forming the $k$-sparse column probe $v_\alpha = \sum_{j=1}^k \varepsilon_j e_{y_j}$.  
   Unconditioned over all $k$-tuples, $\operatorname{Re}\mathbb{E}[\langle q_\alpha, p_\alpha\rangle] = \mathbb{E}_x[\mu_x^k]$ where $\mu_x = 1 - \frac{3}{2} d_x$ (exact because $\operatorname{Re}(\omega^a) = -\frac{1}{2}$ for both nonzero $a \in \mathbb{F}_3^\times$). Since $k$ is **even**, Jensen's inequality gives $\mathbb{E}_x[\mu_x^k] \ge (1 - \frac{3}{2}\delta)^k = (197/200)^k$. Conditioning on linear independence loses at most $\eta = 1 - \prod_{j=0}^{k-1}(1 - 2^{j-n}) < 2^{k-n} < \frac{1}{2}(19/20)^k$ when $k < n/2$, leaving $\operatorname{Re}\mathbb{E}_{\alpha \sim \Omega}[\langle q_\alpha, p_\alpha\rangle] > \frac{1}{2}(19/20)^k$.

3. **Gear 3 — Column Fourier Expansion & Bernoulli $(1/4, 3/4)$ Subspace Weight (Lemma 4, `bernoulli_subspace_weight_le`):**  
   Because $\omega^{\varepsilon (-1)^{\langle x, y \rangle}} = -\frac{1}{2} + \frac{i\sqrt{3}}{2}\varepsilon (-1)^{\langle x, y \rangle}$, expanding the product over $j = 1, \dots, k$ writes $p_\alpha$ directly in the orthonormal Walsh basis $\{h_w : w \in \operatorname{span}(y_1, \dots, y_k)\}$ with squared amplitudes $(1/4)^{k - |u|} (3/4)^{|u|}$. For any $t$-dimensional subspace $W \le U_\alpha = \operatorname{span}(y_1, \dots, y_k)$, projecting onto a minimal pivot set of $t$ coordinates proves $\sum_{w \in W} |\widehat{p_\alpha}(w)|^2 \le (3/4)^{k-t}$, hence by Cauchy–Schwarz $|\langle p_\alpha, p_\beta\rangle| \le (3/4)^{k - \dim(U_\alpha \cap U_\beta)}$.

4. **Gear 4 — Random Subspace Intersection Tail (Lemma 5, `alman_lemma_intersection_tail_nat`) & Moment Balancing (Prop 6):**  
   For fixed $k$-subspace $U$ and random independent $k$-tuple $(y_1, \dots, y_k)$, $\Pr[\dim(U \cap V) \ge t] \le 2^{-(n-2k)t} = 2^{-gt}$ (where $g = n - 2k$). Choosing $s = 3g$ forces $(3/4)^s = (27/64)^g < 2^{-g}$, summing the geometric tail to $< 8 \cdot 2^{-gk}$. Comparing against $((1/2)(19/20)^k)^{2s}$ yields $r \log_2 3 \gtrsim gk - 6gk \log_2(20/19) = \Omega(n^2)$ at $k \approx n/4$, $g \approx n/2$.

---

## 3. Why Alman Stops at $\Theta(\log^2 N)$: Unconditional Welch + Collision Ceiling

Alman's specific Grassmannian bound hits $\dim(U \cap V) \ge 2k - n$, forcing $gk = (n-2k)k \le n^2/8$ and $|\mathrm{Gr}(k, \mathbb{F}_2^n)| \le 2^{n^2/4}$. A natural question is whether replacing $H_n$ by a better matrix, a nonlinear probe distribution, or a higher-order tensor can push Alman's Lemma 2 engine past $\log^2 N$ to $(\log N)^3$ or Valiant's $N^\varepsilon$.

**Answer: NO.** We prove an **unconditional two-jaw ceiling** (`alman_lemma2_ksparse_quadratic_ceiling`) that applies to **EVERY** $k$-sparse probe distribution $\Omega$ ($|\Omega| \le S^k$, e.g. $S = |A| N$ for alphabet $A$) in ambient complex Hilbert space $\mathbb{C}^D$ whenever $\delta$-fraction corruptions damp the average signal as $b \le e^{-\gamma k}$ ($\gamma = \Theta(\delta)$):

1. **Jaw 1 (Welch Second-Moment + Jensen Ceiling on $k$):**  
   By `welch_second_moment_lower_bound`, ANY finite unit-vector family $\{p_\alpha\}_{\alpha \in \Omega} \subset \mathbb{C}^D$ satisfies $\mathbb{E}_{\alpha, \beta} |\langle p_\alpha, p_\beta \rangle|^2 \ge 1/D$. By Jensen at ANY even moment $s = 2t$, $\max_\gamma \mathbb{E}_\beta |\langle p_\gamma, p_\beta \rangle|^{2t} \ge D^{-t}$. Thus Lemma 2 can certify a nontrivial bound $M_{\mathrm{cert}} = b^{4t} / \max_{\mathrm{ov}} > 1$ **ONLY IF** $b^{4t} > D^{-t} \iff b^4 > 1/D \iff$
   $$k < \frac{\ln D}{4 \gamma} = O\!\left(\frac{\log N}{\delta}\right) \quad (\text{for matrices } D = N).$$
2. **Jaw 2 (Support-Collision Ceiling on $\ln M$):**  
   The single diagonal term $\beta = \gamma$ forces $\max_{\mathrm{ov}} \ge |\Omega|^{-1} \ge S^{-k}$ (`support_collision_lower_bound`). Since $b \le 1$,
   $$\ln M_{\mathrm{cert}} \le \ln |\Omega| \le k \ln S < \frac{\ln D \cdot \ln S}{4 \gamma}.$$

**Sharp Consequences:**
- **Matrices ($D = N, S = |A|N$):** $\ln M_{\mathrm{cert}} < O(\log^2 N / \delta)$. Over any fixed field $\mathbb{F}_q$, rank is unconditionally capped at $r = O(\log^2 N / (\delta \log q))$.
- **$m$-Way $N^{\times m}$ Tensors contracting $a$ modes into $D = N^{m-a}$ ($S = |A|N^a$):**
  $$\ln M_{\mathrm{cert}} < \frac{a(m-a) \ln N \ln(|A|N)}{4\gamma} = O\!\left(\frac{m^2 \log^2 N}{\delta}\right).$$
  The ceiling grows only **quadratically in $m$** — NEVER $(\log N)^m$ and NEVER $N^\varepsilon$. Breaking $\log^2 N$ requires abandoning $k$-sparse probe distributions whose signal decays exponentially in $k$ (or abandoning the $M = q^r$ output-counting relaxation).

---

## 4. New Extension #1: Universal Odd-Prime Superlogarithmic Rigidity (`p ≥ 3`) & Large-Field Collapse

Alman's $\mathbb{F}_3$ proof used $|\mathbb{F}_3^\times| = 2$ so that $\operatorname{Re}(\omega^a) = -1/2$ identically for all $a \ne 0$. To extend to **every odd prime $p \ge 3$**, two changes suffice (`Section3AllOddPrimes`):

1. **Tuned Phase Multiplier (`exists_tuned_multiplier_odd_prime`):** Solve $4 c^* \equiv \frac{p-1}{2} \pmod p$ (unique since $\gcd(4, p) = 1$). Then $2\theta = 4\pi c^* / p \equiv \frac{\pi}{2} - \frac{\pi}{2p} \pmod{\pi}$, giving $|\cos(2\theta)| = \sin(\frac{\pi}{2p})$ and therefore
   $$\max(\cos^2 \theta, \sin^2 \theta) = \rho_p := \frac{1 + \sin(\pi / (2p))}{2} \le \frac{3}{4} \quad (\text{and } \rho_p \to \tfrac{1}{2} \text{ as } p \to \infty!).$$
   For $p = 3$, $\rho_3 = 3/4$ (recovering Alman); for $p = 5$, $\rho_5 = \frac{3+\sqrt{5}}{8} \approx 0.6545$ (allowing $s = 2g$ instead of $3g$!); for $p = 257$, $\rho_{257} \approx 0.5031$.
2. **Uniform Signal Bound:** Since $\cos \varphi \ge -1$ for ALL $\varphi \in \mathbb{R}$, every corrupted entry loses at most $2$ instead of $3/2$, giving $\mu_x \ge 1 - 2 d_x$ uniformly across all odd primes $p \ge 3$.

This proves `walsh_hadamard_all_odd_primes_superlog_rigidity`: for **every odd prime $p \ge 3$** and every $n \ge 2000$, $p^r \le 2^{n^2/50} \implies R_{H_n}^{\mathbb{F}_p}(r) > N^2 / 100$, i.e. $r = \Omega(\log^2 N / \log p)$.

**Brutally Honest Field-Size Collapse (`alman_large_field_rank_collapse`):** Because Lemma 2 caps the output space size at $M \le p^r$, once the field size reaches $p \ge 2^n = N$ (cryptographic primes or $\mathbb{R}/\mathbb{C}$), the condition $p^r \le 2^{n^2/50}$ collapses to $r \le n / 50 = O(\log N)$ — no better than Lokam / Friedman!

---

## 5. New Breakthrough Extension #2: First Explicit Superlogarithmic Constant-Fraction Rigidity Over $\mathbb{F}_2$

Because $H_n \bmod 2$ is the all-ones matrix (rank $1$, `walshHadamardF2_rank_le_one`), Alman's matrix dies completely in characteristic $2$. Yet **Alman's Lemma 2 works EVEN BETTER over $\mathbb{F}_2$** ($M \le 2^r$ has the smallest possible base $2$!), provided we replace $H_n$'s Walsh–Grassmannian overlap by **Weil character sums over $\mathbb{F}_p$**!

### Master $\mathbb{F}_2$ Weil-Overlap Engine (`f2_weil_overlap_rigidity_master`)
For any family of $p$ pairwise coprime monic irreducible degree-$d$ polynomials $P_y \in \mathbb{F}_p[X]$, define the binary matrix
$$M_P[x, y] := \mathbf{1}[\chi_2(P_y(x)) = -1] \in \mathbb{F}_2^{p \times |\kappa|}, \qquad \operatorname{enc}_{\mathbb{F}_2}(v)_x := p^{-1/2}(-1)^{v_x}.$$
Sampling $k$-sparse binary probes $\mathbf{1}_S$ ($k$ even) uniformly over $k$-subsets of columns:
- **Exact signal:** For EVERY $\delta \in (0, 1/2)$, even-power Jensen gives unconditioned average $\ge (1 - 2\delta)^k$; pair-collision conditioning loses only $\eta \le \frac{k(k-1)}{2|\kappa|}$.
- **Weil overlap (`polyLegendreMatrix_overlap_le_of_no_roots` / `polyLegendreMatrix_overlap_le`):** For ANY two distinct $k$-subsets $S_1 \ne S_2$, their symmetric difference $T = S_1 \triangle S_2$ is nonempty of size $\le 2k$, so $f_T(X) = \prod_{y \in T} P_y(X)$ is monic and **never a square** (`prod_monic_irreducible_not_isSquare`). Applying `WeilCharSumEngine.norm_sum_quadraticChar_eval_le` gives uniform off-subset overlap $|\langle p_{S_1}, p_{S_2}\rangle| \le \frac{2dk}{\sqrt{p}}$!
- **Moment balancing:** Choosing $s = 2m > 2k$ crushes the off-diagonal term $(\frac{2dk}{\sqrt{p}})^s \le \binom{|\kappa|}{k}^{-1}$, leaving ONLY the diagonal collision $\binom{|\kappa|}{k}^{-1}$! Balancing $k = \Theta(\log p / \log \frac{1}{1-2\delta})$ proves:
  $$R_{M_P}^{\mathbb{F}_2}\!\left(\Omega\!\left(\frac{\log^2 p}{\log(1/(1-2\delta))}\right)\right) > \delta p |\kappa| \qquad \text{for EVERY } \delta \in (0, 1/2)!$$

### Instantiations & Concrete Cryptographic Lower Bounds
1. **Legendre–Hankel $L_p[x,y] = \mathbf{1}[\chi_2(x+y) = -1]$** (`P_y(X) = X + y`, $d = 1$): `legendreHankelF2_superlog_rigidity_any_delta`.
2. **Circulant Binary Polynomial Multiplication $T_p[x,y] = \mathbf{1}[\chi_2(x-y) = -1]$**: exact permutation equivalence $T_p = L_p(\cdot, -\cdot)$ (`circulantLegendreToeplitzF2_rigidity_eq`), yielding **explicit superlogarithmic constant-fraction $\mathbb{F}_2$-rigidity for a circulant binary Toeplitz / convolution matrix** at every $\delta \in (0, 1/2)$!
3. **Irreducible Short Weierstrass Shift Matrices $M_E[x,y] = \mathbf{1}[\chi_2((x+y)^3 + A(x+y) + B) = -1]$** ($p \ge 5$, $d = 3$): whenever $f_E(X) = X^3 + AX + B$ is irreducible over $\mathbb{F}_p$, all $p$ translates $f_E(X + y)$ have zero roots and distinct $X^2$-coefficients $3y \in \mathbb{F}_p$, so they are pairwise coprime monic irreducibles (`irreducible_shortWeierstrass_translates_pairwise_coprime`)!
   - **Bitcoin `secp256k1`** ($y^2 = x^3 + 7$, $p = 2^{256} - 2^{32} - 977$, `Secp256k1.p_prime` + `secp256k1_cubic_irreducible`):
     - Lean 4 kernel-verified (`secp256k1_weierstrassShiftF2_rigidity_1pct`): **$R_{M_{\mathrm{secp256k1}}}^{\mathbb{F}_2}(107{,}392) > p^2 / 100$** ($421.15 \log_2 p$, $1.6515 \log_2^2 p$).
     - Tight zero-float exact integer certificates (`results.json`): $r > 108{,}459$ at $1\%$; $r > 10{,}633$ at $10\%$; $r > 3{,}396$ at $25\%$ (and for $L_p$: $110{,}417$ at $1\%$, $978$ at $45\%$!).
   - **NIST `P-521`** ($y^2 = x^3 - 3x + b_{521}$, $p = 2^{521} - 1$, `P521.cubic_irreducible`):
     - Lean 4 kernel-verified (`p521_weierstrassShiftF2_rigidity_1pct`): **$R_{M_{\mathrm{P521}}}^{\mathbb{F}_2}(489{,}521) > p^2 / 100$** ($941.39 \log_2 p$, $1.8104 \log_2^2 p$).
     - Tight zero-float exact integer certificates: $r > 490{,}046$ at $1\%$; $r > 46{,}940$ at $10\%$; $r > 15{,}221$ at $25\%$; $r > 4{,}498$ at $45\%$!

### Honest Limitations & Falsifications on the $\mathbb{F}_2$ Breakthrough
- **Smart $n = p$ Anomalous Loophole (`smart_anomalous_loophole_same_rigidity`):** Every nonsingular short Weierstrass curve with odd group order — including EVERY Smart anomalous curve $\#E(\mathbb{F}_p) = p$ where ECDLP is solved in polynomial time via $p$-adic lifting — has an irreducible defining cubic (`shortWeierstrass_cubic_irreducible_of_odd_card`), so its shift matrix $M_E$ satisfies the **EXACT SAME** $\Omega(\log^2 p)$ $\mathbb{F}_2$-rigidity floor! Matrix rigidity of $M_E$ does **NOT** detect the Smart $n=p$ trapdoor.
- **No Alman–Liang Razborov Amplification & No Valiant $N^{1+\varepsilon}$:** Although $L_p$ achieves error fraction $\delta = \frac{1}{2} - 2^{-(\log p)^\alpha}$ at rank $\Omega((\log p)^{2-\alpha})$, Alman–Liang (`arXiv:2502.19580`, Thm 1.7) requires a Kronecker power $A^{\otimes n}$ AND error fraction $\frac{1}{2} - 2^{-n / 2^{(\log n)^{o(1)}}}$ at rank $n^{1+\varepsilon}$; furthermore Dvir–Liu (2020) proved Paley/circulant matrices are NOT Valiant-rigid at $r = N^{1-\varepsilon}$.
- **Boolean & Graph Cut Falsifications:** $H_n \bmod 2$ ($\mathrm{rk} = 1$), $\mathrm{IP}_n$ ($\mathrm{rk} = n$), $\mathrm{PolyMul}_{\mathrm{mid}}$ ($\mathrm{rk} = n$), $\mathrm{DISJ}_n$ ($\mathrm{nnz} = 3^n$, rank-0 rigidity $\le 3^n$), $\mathrm{IntMul}_{\mathrm{mid}}$ (max $k=2$ overlap $= 1.0$), and $K_6$ cut matrices for `ExistsHC` ($\mathrm{rk} = 96$) and `Exists2Factor` ($\mathrm{rk} = 91$) (both monotone-upward-closed, giving max $k=2$ overlap $= 1.0$, avg $\approx 0.294$) all fail Alman's small-overlap hypothesis.

---

## 6. 3-Way Tensor Rigidity & Slice-Rank-2 Explosion Barrier

1. **Explicit Superlogarithmic $\mathbb{F}_2$ 3-Tensor CP-Rank Rigidity (`tensor3_quad_f2_cp_superlog_rigidity`):**  
   Define $T_{\mathrm{quad}}^{(3)}[x,y,z] := \mathbf{1}[\chi_2(x^2 + yx + z) = -1] \in \mathbb{F}_2^{p \times p \times p}$. Restricting the mode-1 flattening $\mathbb{F}_2^{p \times p^2}$ to the $I_2(\mathbb{F}_p) = \{(y, z) : \chi_2(y^2 - 4z) = -1\}$ columns (`card_irredQuad_eq`: exact size $p(p-1)/2$) yields pairwise distinct monic irreducible quadratics with zero $\mathbb{F}_p$-roots and Weil overlap $\le 4k/\sqrt{p}$. Because CP-rank $\le r$ implies mode-1 flattening rank $\le r$ (`cpRankLe3_flattening1_rank_le`), applying our unified dyadic certificate (`e = 2`, $B_K = 2B - 2$) proves **explicit $\Omega(\log^2 p / \log \frac{1}{1-2\delta})$ CP-rank rigidity at $\delta \cdot p \cdot \frac{p(p-1)}{2} = \Omega(\delta p^3)$ corruptions over $\mathbb{F}_2$**!
2. **Exact Slice Orthonormality of $T_{\mathrm{mul}}^{(3)}[x,y,z] = (-1)^{\mathrm{Tr}(xyz)}$ (`tensor3MulSign_slices_exact_orthonormal`):**  
   Over ANY finite field $F = \mathbb{F}_{2^n}$, the $|F|$ slices $M_z$ on $F^\times \times F$ are **100% pairwise orthogonal** and closed under coordinatewise multiplication ($M_{z_1} \odot M_{z_2} = M_{z_1 + z_2}$), cleanly lifting Alman's $\mathbb{F}_3$ engine to $\Omega(\log^2 N)$ CP-rank rigidity.
3. **Slice-Rank-2 Output Explosion (`sliceRank2_mode3_image_card_ge_choose`):**  
   Alman's engine **cannot** prove slice-rank rigidity directly: $L[x,y,z] = \delta_{x,0}\delta_{y,z} + \delta_{y,0}\delta_{x,z}$ has slice rank $2$, yet contracting mode 3 against weight-2 binary probes $\mathbf{1}_S$ produces $\binom{N}{2}$ pairwise distinct $N \times N$ matrices ($> 2^2 = 4$ for every $N \ge 4$), shattering the $M \le q^r$ output-cardinality bound!

---

## 7. Cross-Check with `openai/math` Manuscript 177 (Bounded-Degree $\mathbb{F}_2$ Coboundary Expanders)

We read `OAI.CoboundaryExpanders` verbatim and tested whether the bounded-degree pure $d$-dimensional $\mathbb{F}_2$ coboundary expanders of Manuscript 177 (`d ≥ 3`, top-face vertex degree $\le D$, weighted coboundary expansion $\varepsilon > 0$ in all $i < d$) transfer to matrix rigidity or circuit lower bounds.

**Brutally Honest Verdict: NO — PROVED THREE-LAYER SPARSITY BARRIER (`Section6BarriersAndFalsifications`):**
1. **Exact Row Weight $i + 2$ (`coboundaryMatrix_row_nnz_eq`):** Every $(i+1)$-face $\tau \in X(i+1)$ has exactly $i + 2$ codimension-1 faces $\tau \setminus \{v\} \in X(i)$, so EVERY row of $\delta_i \in \mathbb{F}_2^{X(i+1) \times X(i)}$ has Hamming weight **identically $i + 2$**.
2. **Trivial Rank-0 Rigidity $O_d(N)$ (`coboundaryMatrix_rigidity_zero_le`):** Hence $\mathrm{nnz}(\delta_i) = (i+2)|X(i+1)| = O_d(N)$ — changing $O_d(N)$ entries reduces $\delta_i$ to the **zero matrix** (rank $0$), ruling out superlinear rigidity outright!
3. **Vanishing Cohomology + Constant Minimum Distance (`coboundary_expander_vanishing_cohomology`, `coboundary_single_face_weight_le`):** Positive coboundary expansion ($\varepsilon > 0$) forces $H^i(X; \mathbb{F}_2) = 0$ ($\ker \delta_i = \operatorname{im} \delta_{i-1}$ is ALSO generated by an $O_d(1)$-sparse coboundary matrix!), and every single-simplex coboundary $\delta_i(\mathbf{1}_\sigma)$ has weight $\le D \binom{d+1}{i+2} = O_d(1)$ — constant minimum distance, NOT linear distance. Coboundary expansion gives *testability / locally testable cochain structure*, not dense pseudorandomness or matrix rigidity.
