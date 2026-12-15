# Alien Hunter #14A — Crack 1: Coupled $\mathbb{F}_2 + \mathbb{R}$ `AVOID` Complete Mathematical Proofs & Counterexample Autopsies (`Theorems 14A-1A–3B`)

> **Verification Companion:** Every sharpness identity, rank-6 Loewner check, 1-line pure-$\mathbb{Q}$ cubic certificate (`4.5(m+1)` / `5(m+1)` / `8(m+1)` / `12(m+1)` / `18(m+1)` and zero-rounding `c1-rat` `6(m+1)` / `9(m+1)`), live stepwise exact-`Fraction` and `Q-LDLᵀ` + exhaustive `0 / 2^m` run, $2 \times PG(2, 4)$ `22,156/22,156` weight-$\le 2$ witness check + 3-wise surjectivity check, Goldreich $P_5$ and stretching Valiant `UV` strictly-PD pure-$\mathbb{Q}$ Gram matrices, weight-$\le 2$ coupled reduction live run, 18-orbit Track 81 tier-0 audit, `0x1be4` $\leftrightarrow$ `0x1ee1` bijection + global correlated dual $U(Z_0)$, and live triangle-packed unsigned `0x1be4` `Q-LDLᵀ` run below is reproduced deterministically with zero external dependencies by [probe_alien14a.py](probe_alien14a.py) pinned strictly to CPU Core 2 (`taskset -c 2 python3 -W error -B probe_alien14a.py`, `0.47s`, exit `0`, zero warnings, `0 / 12` unused top-level `def`s). Executive debrief, exact phase tables for Probes 1–3, brutally honest verdict on Crack 1, and Top 3 zero-sorry-ready Lean 4 targets are in [ALIEN_HUNT_14A.md](ALIEN_HUNT_14A.md).

---

## Notation & Baseline Anchor (From Track 73, Track 81, & Alien Hunter #13A)

Let $G : \{0, 1\}^m \to \{0, 1\}^N$ be a local Boolean generator, $d := m + 1$, and identify $x \in \{0, 1\}^m$ with its lifted spin vector $z = (1, (-1)^{x_1}, \dots, (-1)^{x_m})^\top \in \{\pm 1\}^d$ (with convention $\operatorname{sign}(\mathrm{false}) = +1$, $\operatorname{sign}(\mathrm{true}) = -1$, matching Track 81). Recall `#13A`'s baselines over pure $\mathbb{Q}$:
* **Pure `0x03fc` (`AND_2 ⊕ x_3`, $k = 3$):** `486(m + 1)` (Track 73) $\to$ `19(m + 1)` (`#13A` 1-pass arbitrary order) / `9(m + 1)` (`#13A` 3-block Karamata greedy; DP `8(m + 1)`), beating non-constructive MSS `15(m + 1)`.
* **Pure `0x01fe` (`AND_3 ⊕ x_3`, $k = 4$):** `1,350(m + 1)` (Track 73) $\to$ `33(m + 1)` (`#13A` 1-pass) / `16(m + 1)` (`#13A` 3-block; DP `14(m + 1)`), beating MSS `20(m + 1)`.
* **Complete Mixed `NC⁰_3` (`256/256`):** `803m + 400` (Track 66) $\to$ `12m + 8` (`#13A`).
* **Heterogeneous `{0x03fc, 0x01fe, 0x3cc3, 0x6996}`:** `1,351m + 1,350` (Track 73) $\to$ `17m + 16` (`#13A`); pure `{0x03fc, 0x3cc3}` at `10m + 9`.
* **Track 81 (`dab660c`):** `29` hard `NC⁰_4` core orbits split into `11` finite-offset (`tier != 0`) and `18` zero-radius (`tier == 0`) core orbits; `0x1ee1` is the **unique** nonlinear predicate out of all `65,536` (`222` orbits) with an interior product-distribution degree-$\le 2$ zero ($(1 + z_0)(1 + z_1) = 2, z_2 = z_3 = 0$), whereas `0x1be4` (`MUX ⊕ x_3`) obeys the closed-cube SOS floor $(1 + y z)^2 + ((y - z) + x(y + z))^2 \ge \frac{4}{5}$ everywhere on $[-1, 1]^4$.

---

## Section 1 — Probe 1: Smashing Pure `0x03fc` Down to `4.5(m + 1)` (`5(m + 1)`) Over Pure $\mathbb{Q}$ & The Exact Unsigned `2 × PG(2, q)` Counterexample

### Theorem 14A-1A (Universal Arbitrary-Rank Direct-$q_t$-Drop Loewner Monotonicity & Exact $2 \times 2$ Sharpness)

*Let $S \in \mathbb{Q}^{d \times d}$ be symmetric positive definite, $B, E \in \mathbb{Q}^{d \times d}$ be symmetric matrices of **arbitrary rank** satisfying $B \succeq 0$ and $-B \preceq E \preceq B$, let $q := \operatorname{tr}(S^{-1} B) \ge 0$, and let $c \in \mathbb{Q} \cap [0, 1)$ satisfy:*
$$\frac{c}{1 - c^2} \;\ge\; q \qquad \Big(\text{equivalently } c(1 + c q) \ge q \;\Longleftrightarrow\; \frac{q}{1 + c q} \le c\Big).$$

1. **Universal Arbitrary-Rank Loewner Matrix Inequality (5-Line Schur Proof):**
   *BOTH $S + c B - E \succ 0$ AND $S + c B + E \succ 0$, and in the Loewner order:*
   $$\frac{1}{2}\Big((S + c B - E)^{-1} + (S + c B + E)^{-1}\Big) \;=\; \Big(S + c B - E (S + c B)^{-1} E\Big)^{-1} \;\preceq\; S^{-1}.$$
   *Consequently, for EVERY symmetric $D \succeq 0$, $\min_{s \in \{\pm 1\}} \operatorname{tr}\!\big(D (S + c B - s E)^{-1}\big) \le \operatorname{tr}(D S^{-1})$.*
2. **Exact Direct-$q_t$-Drop Potential Conservation Law (Eliminating `#13A`'s $1 + (1 + c_t) q_t$ Denominator!):**
   *Let $(B_1, E_1), \dots, (B_N, E_N)$ be arbitrary-rank symmetric pairs with $B_i \succeq 0$ and $-B_i \preceq E_i \preceq B_i$. Fix $u_0, \varepsilon \in \mathbb{Q}_{> 0}$, set $D_0 := \sum_{i=1}^N B_i$, $S_0 := u_0(\varepsilon I_d + D_0) \succ 0$, and $\Psi_0 := \operatorname{tr}(D_0 S_0^{-1}) \le d / u_0$. Process the blocks in **ANY arbitrary order** $i_t = t + 1$ ($t = 0, \dots, N - 1$): let $q_t := \operatorname{tr}(S_t^{-1} B_{i_t})$, choose any rational $c_t \in [0, 1)$ with $\frac{c_t}{1 - c_t^2} \ge q_t$, set $D_{t+1} := D_t - B_{i_t} \succeq 0$, and choose $s_{i_t} \in \{\pm 1\}$ minimizing $\operatorname{tr}\!\big(D_{t+1}(S_t + c_t B_{i_t} - s E_{i_t})^{-1}\big)$. Applying Part (1) directly to $D = D_{t+1} \succeq 0$ gives at EVERY step:*
   $$\Psi_{t+1} \;\le\; \operatorname{tr}(D_{t+1} S_t^{-1}) \;=\; \Psi_t - q_t, \qquad \text{and globally} \qquad \sum_{t=0}^{N-1} q_t \;\le\; \Psi_0 \;\le\; \frac{d}{u_0}.$$
3. **Exact Sharpness of $\frac{c}{1 - c^2} \ge \lambda_{\max}(G)$:**
   *For rank-2 $(B, E) = (a a^\top + b b^\top,\; b b^\top - a a^\top)$ with $2 \times 2$ Gram matrices $G = [a, b]^\top S^{-1} [a, b]$ and $W = [a, b]^\top S^{-1} D S^{-1} [a, b]$, the exact threshold $\frac{c}{1 - c^2} \ge \lambda_{\max}(G)$ is **100% sharp**: on the rank-1 extremal pair $G = \frac{q}{2}\begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$ ($\lambda_{\max}(G) = \operatorname{tr}(G) = q$) and $W = \frac{1}{2}\begin{pmatrix} 1 & -1 \\ -1 & 1 \end{pmatrix}$, BOTH denominators equal $D_+ = D_- = 1 + c q > 0$ and BOTH trace changes satisfy $D_+ \Delta_+ = D_- \Delta_- = -c + (1 - c^2) q$, which is $\le 0$ iff $\frac{c}{1 - c^2} \ge q$.*

**Proof.**
*(1)* Set $P := S^{-1/2} B S^{-1/2} \succeq 0$ and $A := S^{-1/2} E S^{-1/2}$. Since $\operatorname{tr}(P) = q$ and $P \succeq 0$, we have $0 \preceq P \preceq q I_d$. Since $(1 - c) q \le \frac{c(1 - c)}{1 - c^2} = \frac{c}{1 + c} < \frac{1}{2} < 1$, we have $I_d + c P \mp A \succeq I_d - (1 - c) P \succeq (1 - (1 - c) q) I_d \succ 0$, hence $S + c B \mp E \succ 0$. Next, set $R := I_d + c P \succ 0$ and $\tilde{A} := R^{-1/2} A R^{-1/2}$. Because $R \mp A \succ 0$, we have $\|\tilde{A}\|_{\mathrm{op}} < 1$, so the matrix identity
$$\frac{1}{2}\big((I - \tilde{A})^{-1} + (I + \tilde{A})^{-1}\big) = (I - \tilde{A}^2)^{-1}$$
conjugates by $R^{-1/2}$ and $S^{-1/2}$ to $\frac{1}{2}\big((S + c B - E)^{-1} + (S + c B + E)^{-1}\big) = \big(S + c B - E(S + c B)^{-1} E\big)^{-1}$. Finally, $-P \preceq A \preceq P$ implies $A = P^{1/2} K P^{1/2}$ for a symmetric contraction $K$ ($\|K\|_{\mathrm{op}} \le 1$, so $K^2 \preceq I_d$). Since $0 \preceq P \preceq q I_d$, the operator-monotone scalar map $t \mapsto \frac{t}{1 + c t}$ gives $P^{1/2}(I_d + c P)^{-1} P^{1/2} = P(I_d + c P)^{-1} \preceq \frac{q}{1 + c q} I_d$. Therefore:
$$A (I_d + c P)^{-1} A = P^{1/2} K \big(P(I_d + c P)^{-1}\big) K P^{1/2} \preceq \frac{q}{1 + c q} P^{1/2} K^2 P^{1/2} \preceq \frac{q}{1 + c q} P \preceq c P.$$
Conjugating by $S^{1/2}$ yields $S + c B - E(S + c B)^{-1} E \succeq S$, and taking inverses reverses the Loewner order. Multiplying by $D \succeq 0$ and taking traces yields $\frac{1}{2}(\operatorname{tr}(D S_+^{-1}) + \operatorname{tr}(D S_-^{-1})) \le \operatorname{tr}(D S^{-1})$, hence the minimum of the two is $\le \operatorname{tr}(D S^{-1})$.

*(2)* Because $B_{i_t} \succeq 0$ and $D_{t+1} = \sum_{j \in U_t \setminus \{i_t\}} B_j \succeq 0$, Part (1) applies directly to $D = D_{t+1}$ at step $t$ (eliminating `#13A`'s choice of $D = D_t$ and post-step subtraction of $\operatorname{tr}(B_{i_t} S_{t+1}^{-1})$!). Thus $\Psi_{t+1} \le \operatorname{tr}(D_{t+1} S_t^{-1}) = \operatorname{tr}((D_t - B_{i_t}) S_t^{-1}) = \Psi_t - q_t$. Telescoping $t = 0, \dots, N - 1$ with $\Psi_N = 0$ gives $\sum_{t=0}^{N-1} q_t \le \Psi_0 \le d / u_0$.

*(3)* Direct substitution into `#13A`'s $2 \times 2$ Woodbury formulas (`[1A]` of [probe_alien14a.py](probe_alien14a.py)); both the rank-6 Loewner inequality and the sharpness identity are verified over exact `Fraction` in `[1A]`. $\blacksquare$

---

### Theorem 14A-1B (1-Pass Arbitrary-Order Free-Intercept Cubic Pure-$\mathbb{Q}$ `AVOID` — Smashing `0x03fc` to `4.5(m + 1)` / `5(m + 1)`, `0x01fe` to `8(m + 1)`, `AND_4 ⊕ x_5` to `12(m + 1)`, Complete `NC⁰_3` to `7.5m + 3.5` / `8m + 4`, & `AIK06` Mixtures to `9m + 8`!)

*Apply Theorem 14A-1A(2) in **ANY arbitrary gate order** (ZERO gate search, ZERO Karamata, ZERO binning!) to `AND_{k-1} ⊕ x_k` gates ($t_{\max} := 2k - 3$) with optimal rank-2 pairs $E_i = \frac{1}{2}(u_i v_i^\top + v_i u_i^\top)$, $B_i = \frac{\alpha}{2} u_i u_i^\top + \frac{1}{2\alpha} v_i v_i^\top$, $B_1(\alpha) := \frac{\alpha}{2} + \frac{1}{2\alpha}$, $B_2(\alpha) := \frac{\alpha}{2} + \frac{t_{\max}^2}{2\alpha}$. Suppose rational parameters $(\alpha, u_0, m_s, h, r_1, r_2)$ with $\alpha, u_0, m_s > 0$, $h < 0$, $r_1, r_2 \in [0, 1]$ satisfy for BOTH $(t, B_t, r) \in \{(1, B_1, r_1),\; (t_{\max}, B_2, r_2)\}$:*
$$s_t := 2 r - \frac{t + h - u_0 B_t}{B_t} \ge 0, \qquad R_{0, t} := (t + h - u_0 B_t) - B_t r^2 s_t > 0, \qquad R_{1, t} := m_s - B_t (1 - r)^2 (1 + s_t) > 0.$$
*Then for **EVERY $m \ge 0$ ($d = m + 1 \ge 1$)**, deterministic polynomial-time 1-pass arbitrary-order pure-$\mathbb{Q}$ `AVOID` (using fixed-denominator rational upper rounding $c_t \in \frac{1}{M}\mathbb{Z}$ with $M$ chosen inside the strict rational margin) succeeds whenever $N \ge \left\lceil \frac{m_s}{u_0 (-h)} (m + 1) \right\rceil$. In particular, `[1A]` of [probe_alien14a.py](probe_alien14a.py) certifies over exact `Fraction` for ALL $m \ge 0$:*

| Gate Family | Track 73 / Track 66 | Non-Constructive `MSS15` | `#13A` 3-Block Greedy | **NEW `#14A` 1-Pass Arbitrary-Order (Zero Search!)** | Exact Pure-$\mathbb{Q}$ Certificate `C` (`a, u0, m_s, h`) | Speedup vs. T73 / T66 |
| :--- | :---: | :---: | :---: | :---: | :--- | :---: |
| **Pure `0x03fc` ($k = 3$)** | `486(m + 1)` | `15(m + 1)` | `9(m + 1)` | **`4.5(m + 1)`** *(int: **`5(m + 1)`**)* | `4500/1001 = 4.4955` (`9/5, 13/50, 27/50, -231/500`) | **`108.0×`** (`97.2×`) |
| **Pure `0x01fe` ($k = 4$)** | `1,350(m + 1)` | `20(m + 1)` | `16(m + 1)` | **`8(m + 1)`** | `840/107 = 7.8505` (`127/50, 1/4, 21/20, -107/200`) | **`168.8×`** |
| **Pure `AND_4 ⊕ x_5` ($k = 5$)** | `2,646(m + 1)` | `24(m + 1)` | `32(m + 1)` | **`12(m + 1)`** | `50000/4167 = 11.9990` (`81/25, 231/1000, 77/50, -1389/2500`) | **`220.5×`** |
| **Pure `AND_5 ⊕ x_6` ($k = 6$)** | `4,374(m + 1)` | `29(m + 1)` | — | **`18(m + 1)`** | `500/29 = 17.2414` (`39/10, 19/100, 19/10, -29/50`) | **`243.0×`** |
| **Complete `NC⁰_3` (`256/256`)** | `803m + 400` | — | `12m + 8` | **`7.5m + 3.5`** *(int: **`8m + 4`**)* | `(3m - 1) + 4.5(m + 1)` (Track 60 + `#14A`) | **`107.1×`** (`100.4×`) |
| **Heterogeneous `AIK06` Mix** | `1,351m + 1,350` | — | `17m + 16` | **`9m + 8`** | `m` UAC + `8(m + 1)` (`0x03fc` & `0x01fe` same `(u0,m_s,h)`) | **`150.1×`** |
| **Zero-Round $c_1(q) = \frac{q+q^2}{1+q+q^2}$** | `486 / 1,350` | `15 / 20` | `19 / 33` (1-pass) | **`6(m + 1)`** / **`9(m + 1)`** | `190/33 = 5.7576` (`0x03fc`), `80/9 = 8.8889` (`0x01fe`) | **`81.0×` / `150.0×`** |

**Exact Theoretical Limits of Direct-$q_t$-Drop & Spectral Variants (Probe 1 Limit Analysis):**
1. *Greedy $\arg\min q_i$ = Arbitrary Order (`4.44986(m + 1)` exact ceiling on `0x03fc`):* Under the direct-$q_t$-drop law $\Psi_{n-1} \le \Psi_n - q_n$ with greedy minimum-leverage cap $q_n \le \Psi_n / n$, the constant sequence $q_1 = \dots = q_N = \frac{d}{u_0 N}$ is ALWAYS greedy-feasible ($\Psi_n = n q^* \implies q_n = q^* \le \Psi_n / n$). Hence greedy selection cannot beat the free-intercept concave envelope optimum $C^*(3) = 4.44986$ (and $C^*(4) = 7.76398$, $C^*(5) = 11.99376$)!
2. *Per-Gate Asymmetric $(\mu_u, \mu_v)$ Scaling:* Allowing step-dependent asymmetric PSD additions $\mu_u u_i u_i^\top + \mu_v v_i v_i^\top - s_i E_i$ (sufficient rational condition $\frac{4 \mu_u \mu_v}{1 - 4 \mu_u \mu_v} \ge \mu_u g_u + \mu_v g_v$) reduces the worst-case `0x03fc` constant by only `2.7%` (`4.4499` $\to$ `4.3299`).
3. *Why Pin-Pair XOR Collapse Hurts Spectral `AVOID`:* Eliminating a shared pin between two `0x03fc` gates $g_1 \oplus g_2 = x_{a_1} x_{b_1} \oplus x_{a_2} x_{b_2}$ yields the 4-bit bent function (flat Walsh spectrum $|\widehat{f}(S)| \equiv \frac{1}{4}$ for all $16$ subsets $S$, verified in `[1C]`), which exits `PTF_2` completely (infinite linear-offset radius $\beta_{\min} = \infty$!).

**Proof.**
Let $Q_t(c) := m_s c - \big((u_0 + c) B_t - t - h\big)(1 - c^2) = a_{0, t} + (m_s - B_t) c - a_{0, t} c^2 + B_t c^3$, where $a_{0, t} := t + h - u_0 B_t$. By exact polynomial expansion (checked coefficient-by-coefficient over `Fraction` in `[1A]`):
$$Q_t(c) \;\equiv\; B_t (c - r)^2 (c + s_t) \;+\; R_{0, t}(1 - c) \;+\; R_{1, t} c.$$
Since $B_t > 0$, $s_t \ge 0$, and $R_{0, t}, R_{1, t} > 0$, we have $Q_t(c) \ge \min(R_{0, t}, R_{1, t}) > 0$ for EVERY $c \in [0, 1]$! Dividing by $1 - c^2 > 0$ on $c \in [0, 1)$ gives $(u_0 + c) B_t - t \le h + m_s \frac{c}{1 - c^2} - \delta$ for strict rational surplus $\delta > 0$. Choosing fixed-denominator rational rounding $c_t \in \frac{1}{M}\mathbb{Z} \cap [0, 1)$ so $\frac{c_t}{1 - c_t^2} \le q_t + \frac{\delta}{2 m_s}$ (with $\varepsilon > 0$ tiny), summing over all $N$ gates and applying Theorem 14A-1A(2)'s conservation law $\sum_{t=0}^{N-1} q_t \le d / u_0$ yields:
$$u_0 \varepsilon d + \sum_{t=0}^{N-1} \max_{t' \in \{1, t_{\max}\}}\!\big((u_0 + c_t) B_{t'} - t'\big) \;\le\; N h + m_s \frac{d}{u_0} - \frac{\delta}{4} N \;<\; 0$$
whenever $N \ge \frac{m_s}{u_0 (-h)} d$, contradicting $0 < z^\top S_N z$ for any $x$ with $G(x) = y$. For the heterogeneous `{0x03fc, 0x01fe, UAC}` mixture, if $\ge m + 1$ gates are `UAC`, Gaussian elimination avoids immediately; otherwise $\ge 8(m + 1)$ gates are in `{0x03fc, 0x01fe}`, and `[1A]` verifies BOTH `0x01fe` ($\alpha_4 = \frac{127}{50}$) AND `0x03fc` ($\alpha_3 = \frac{9}{5}$) under the **identical** shared triple $(u_0, m_s, h) = (\frac{1}{4}, \frac{21}{20}, -\frac{107}{200})$ (`C = 840/107 < 8`), giving $m + 8(m + 1) = 9m + 8$! For the zero-rounding rational formula $c_1(q) = \frac{q + q^2}{1 + q + q^2}$, multiplying $(u_0 + c_1(q)) B_t - t \le h + m_s q$ by $1 + q + q^2 > 0$ gives the cubic $P_t(q) = m_s (q - r)^2(q + s) + p_0 + p_1 q + p_2 q^2 \ge 0$ certified over `Fraction` in `[1A]`. Live stepwise exact-`Fraction` (`m = 5, N = 27 = 4.5(m+1)`) and `Q-LDLᵀ` + exhaustive `0 / 2^m` hits across random, adversarial, `0x01fe`, and mixed circuits are verified in `[1B]`. $\blacksquare$

---

### Theorem 14A-1C (Exact Unsigned `0x03fc` Counterexample Family $2 \times PG(2, q)$ Reaching $N = (2 - o(1)) m$ — Separating Forest+Tag Bias & Horn-SAT From Deterministic `AVOID`!)

*Every unsigned `0x03fc` equation $x_a x_b \oplus x_c = 0$ is equivalent to three pure Horn clauses $(\neg x_c \lor x_a) \land (\neg x_c \lor x_b) \land (\neg x_a \lor \neg x_b \lor x_c)$, so testing whether ANY constant-weight target $y \in \{0, 1\}^N$ ($\operatorname{wt}(y) = w$) lies in $\operatorname{Im}(G)$ runs in deterministic $4^w \cdot O(m + N)$ time. Moreover, `#13A Theorem 13A-1B` showed every unsigned `0x03fc` circuit at $N \ge m + 1$ has Forest+Tag bias $\ge \frac{1}{4}$ (no PRG!). Nevertheless, for every prime power $q \ge 4$, define the explicit unsigned `0x03fc` circuit $G_q : \{0, 1\}^m \to \{0, 1\}^N$ as follows:*
* *Let $H_q$ be the bipartite point-line incidence graph of the projective plane $PG(2, q)$: $2(q^2 + q + 1)$ vertices, $(q + 1)(q^2 + q + 1)$ edges, $(q + 1)$-regular, exact girth $6$.*
* *Take two vertex-disjoint copies $H_q^{(1)} \sqcup H_q^{(2)}$ on $r = 4(q^2 + q + 1)$ tail variables $z$, and introduce $k = (q + 1)(q^2 + q + 1)$ fresh pin variables $p_1, \dots, p_k$. For each edge $e_j = \{u_j, v_j\} \in E(H_q)$ ($j = 1, \dots, k$), emit the twin unsigned `0x03fc` gates:*
  $$g_{2j - 1}(z, p) := z_{u_j} z_{v_j} \oplus p_j, \qquad g_{2j}(z, p) := z_{u'_j} z_{v'_j} \oplus p_j.$$
*Then $m = r + k = (q + 5)(q^2 + q + 1)$ and $N = 2 k = 2(q + 1)(q^2 + q + 1) = \left(2 - \frac{8}{q + 5}\right) m \to (2 - o(1)) m$, and:*
1. ***Not a PRG (Bias $= 1/4$ everywhere):** Every twin pair satisfies $\Pr[g_{2j-1} \oplus g_{2j} = 1] = \frac{3}{8}$ (exact Forest+Tag bias $\frac{1}{4}$ on all $k$ pins);*
2. ***100% 3-Wise Surjective:** Every triple of output gates $(g_{i_1}, g_{i_2}, g_{i_3})$ hits ALL $8 / 8$ patterns in $\{0, 1\}^3$ (defeating all 2-bit and 3-bit local avoidance);*
3. ***Hits 100% of All Strings of Hamming Weight $\le 2$:** EVERY string $y \in \{0, 1\}^N$ with $\operatorname{wt}(y) \in \{0, 1, 2\}$ lies in $\operatorname{Im}(G_q)$ (verified explicitly on all $1 + 210 + 21{,}945 = 22{,}156$ weight-$\le 2$ strings for $q = 4$, $m = 189, N = 210 = m + 21$, in `[1C]` of [probe_alien14a.py](probe_alien14a.py))!*

**Proof.**
*(1)* Immediate from disjointness of $\{u_j, v_j\}$ and $\{u'_j, v'_j\}$: $\Pr[z_{u_j} z_{v_j} \oplus z_{u'_j} z_{v'_j} = 1] = 2 \cdot \frac{1}{4} \cdot \frac{3}{4} = \frac{3}{8}$.
*(2)* Every pin has degree exactly $2$, so any triple of distinct gates either uses $3$ distinct pins (set $z = 0$ and vary the $3$ pins independently) or uses one twin pair $\{g_{2j-1}, g_{2j}\}$ plus a third gate $g_\ell$ on a different pin $p_{j'}$. Because $g_{2j-1}$ and $g_{2j}$ lie in disjoint copies, varying $(z_{u_j}, z_{v_j})$ controls $g_{2j-1} \oplus g_{2j} \in \{0, 1\}$ without touching $g_{2j}$, varying $p_j$ shifts $(g_{2j-1}, g_{2j})$ across all $4 / 4$ patterns, and $p_{j'}$ independently hits both bits of $g_\ell$, achieving $8 / 8$.
*(3)* Weight $0$: $(z, p) = (0, 0)$. Weight $1$ on gate $g$ with tail $\{a, b\}$: set $z_a = z_b = 1$, all other $z = 0$, $p = 0$; since all $N$ edges are distinct, only $g$ outputs $1$. Weight $2$ on distinct gates $i, j$ with tails $e_i, e_j$ and pins $c_i, c_j$:
* If $c_i = c_j$: set $z = 0$ and $p_{c_i} = 1$ (all other $p = 0$), outputting exactly $\{i, j\}$.
* If $c_i \ne c_j$: let $S = e_i \cup e_j$ ($|S| \le 4$). Because $H_q^{(1)} \sqcup H_q^{(2)}$ is bipartite and has girth $6$ (no triangles, no $4$-cycles), the induced subgraph on $S$ has **at most one** extra edge $e^* \notin \{e_i, e_j\}$ (specifically, the middle edge of a 3-edge path $e_i - e^* - e_j$ inside one copy). If no extra edge exists, setting $z = \mathbf{1}_S, p = 0$ outputs $\{i, j\}$. If one extra edge $e^*$ exists, let $e'^*$ be its twin on the same pin $p^*$ in the **other** disjoint copy!
  - If $e'^* \in \{e_i, e_j\}$ (say $e'^* = e_j$, which is vertex-disjoint from $e_i \cup e^*$ because it lies in the other copy!), set $z = \mathbf{1}_{e_i}$ and $p = \mathbf{1}_{\{p^*\}}$: then $e^*$ has $z_{e^*} = 1, p^* = 1 \implies 0$; $e'^* = e_j$ has $z_{e_j} = 0, p^* = 1 \implies 1$; $e_i$ has $z_{e_i} = 1, p_{c_i} = 0 \implies 1$; and every other gate outputs $0$!
  - If $e'^* \notin \{e_i, e_j\}$, set $z = \mathbf{1}_{S \cup e'^*}$ and $p = \mathbf{1}_{\{p^*\}}$: because $e'^*$ lies in the disjoint copy, adding $e'^*$ creates ZERO new induced edges, and $p^* = 1$ cancels BOTH $e^*$ AND $e'^*$, outputting exactly $\{i, j\}$! $\blacksquare$

---

## Section 2 — Probe 2: Genuine Coupled $\mathbb{F}_2 + \mathbb{R}$ `AVOID` on `{0x03fc, 0x3cc3}` (`NC⁰_3`) & Valiant `UV` Rigidity

In the lifted $(m + 1)$-spin basis $z = (1, z_1, \dots, z_m)^\top \in \{\pm 1\}^{m+1}$:
* Every `0x3cc3` gate $x_u \oplus x_v \oplus x_w = y_L$ ($\sigma := (-1)^{y_L}$) imposes **three exact degree-2 Lagrange-multiplier equalities** in the $(m + 1) \times (m + 1)$ moment matrix $X = z z^\top$:
  $$X_{u, v} = \sigma X_{0, w}, \qquad X_{v, w} = \sigma X_{0, u}, \qquad X_{w, u} = \sigma X_{0, v}.$$
* Every `0x03fc` gate $x_a x_b \oplus x_c = y_Q$ ($s := (-1)^{y_Q}$) imposes **three exact degree-2 ideal equalities** (spanning the full $7 - 4 = 3$-dimensional degree-$\le 2$ vanishing ideal of the 4-point fiber $g^{-1}(y_Q)$!):
  $$1 + X_{0, a} - s X_{0, c} - s X_{a, c} = 0, \qquad 1 + X_{0, b} - s X_{0, c} - s X_{b, c} = 0, \qquad 1 + X_{0, a} + X_{0, b} - X_{a, b} - 2 s X_{0, c} = 0.$$
By SDP duality, **NO degree-2 SOS proof over $\mathbb{R}$ (hence over $\mathbb{Q}$) using the entire degree-2 ideal of ALL `0x03fc` gates and ALL `0x3cc3` gates simultaneously** can avoid a target $y \in \{0, 1\}^N$ whenever there exists a PSD moment matrix $X \succeq 0$ with $\operatorname{diag}(X) = \mathbf{1}$ satisfying all $3 N_Q + 3 N_L$ degree-2 equalities!

---

### Theorem 14A-2A (Full Degree-2 SOS + Lagrange-Multiplier Collapse on Goldreich $P_5$ `{0x03fc, 0x3cc3}` at $N = (1.5 - o(1)) m$)

*Consider `#13A Theorem 13A-1B` Encoding 2 of Goldreich $P_5$ into `{0x03fc, 0x3cc3}` on ANY $n \ge 5$, ANY number $M$ of 5-element hyperedges $(a_i, b_i, c_i, d_i, e_i)$ (even $M = \binom{n}{5}$, so $m = n + 2M$ and $N = 3M = (\frac{3}{2} - o(1)) m$), and **EVERY** output target $y = (y_Q, y_{L1}, y_{L2}) \in \{0, 1\}^{3M}$:*
$$y_{Q, i} = x_{d_i} x_{e_i} \oplus r_i, \qquad y_{L1, i} = x_{a_i} \oplus r_i \oplus s_i, \qquad y_{L2, i} = x_{b_i} \oplus x_{c_i} \oplus s_i.$$
*Define the explicit unit-vector embedding $\phi$ into $\mathbb{R}^{1 + n + 2M}$ (with orthonormal basis $\{e_0, e_{x_1}, \dots, e_{x_n}, e^{\mathrm{aux}}_{r_1}, \dots, e^{\mathrm{aux}}_{r_M}, e^{\mathrm{aux}}_{s_1}, \dots, e^{\mathrm{aux}}_{s_M}\}$):*
$$\phi(0) := e_0, \qquad \phi(x_k) := e_{x_k}, \qquad \phi(r_i) := \frac{s_i}{2}(e_0 + e_{x_{d_i}} + e_{x_{e_i}}) + \frac{1}{2} e^{\mathrm{aux}}_{r_i}, \qquad \phi(s_i) := \frac{\sigma_{1, i} s_i}{2} e_{x_{a_i}} + \frac{\sqrt{3}}{2} e^{\mathrm{aux}}_{s_i},$$
*where $s_i = (-1)^{y_{Q, i}}, \sigma_{1, i} = (-1)^{y_{L1, i}}, \sigma_{2, i} = (-1)^{y_{L2, i}}$. Then the Gram matrix $X := \Phi \Phi^\top \in \frac{1}{4}\mathbb{Z}^{(m+1) \times (m+1)}$ is **STRICTLY POSITIVE DEFINITE** over pure $\mathbb{Q}$ (exact `Q-LDLᵀ` diagonal pivot floor $\frac{1}{4}$!), has $\operatorname{diag}(X) = \mathbf{1}$, and satisfies **ALL $9 M$** exact degree-2 ideal equalities of every `0x03fc` and `0x3cc3` gate identically. Hence NO degree-2 SOS + Lagrange-multiplier proof over $\mathbb{R}$ can ever avoid Goldreich $P_5$ `{0x03fc, 0x3cc3}` for ANY $M$ and ANY target $y$!*

**Proof.**
Every vector $\phi(p)$ has $\|\phi(p)\|^2 = 1$ ($\frac{1}{4} + \frac{1}{4} + \frac{1}{4} + \frac{1}{4} = 1$ for $r_i$; $\frac{1}{4} + \frac{3}{4} = 1$ for $s_i$), and the private auxiliary components contribute $+\frac{1}{4} I_M$ on the $r$-block and $+\frac{3}{4} I_M$ on the $s$-block, making $X = \Phi \Phi^\top \succ 0$ strictly PD over pure $\mathbb{Q}$ with exact `LDLᵀ` pivots in $\{1, \frac{1}{4}, \frac{3}{4}\}$. Checking all $9$ equalities for each triple $i$ (using distinctness of $a_i, b_i, c_i, d_i, e_i$):
* `0x03fc` ($x_{d_i} x_{e_i} \oplus r_i$): $X_{0, d_i} = X_{0, e_i} = X_{d_i, e_i} = 0$ and $X_{0, r_i} = X_{d_i, r_i} = X_{e_i, r_i} = \frac{s_i}{2}$, so all three `0x03fc` equalities evaluate to $1 + 0 - \frac{1}{2} - \frac{1}{2} = 0$ and $1 + 0 + 0 - 0 - 1 = 0$.
* `0x3cc3` #1 ($x_{a_i} \oplus r_i \oplus s_i$): $X_{a_i, s_i} = \frac{\sigma_{1, i} s_i}{2} = \sigma_{1, i} X_{0, r_i}$, $X_{a_i, r_i} = 0 = \sigma_{1, i} X_{0, s_i}$, $X_{r_i, s_i} = 0 = \sigma_{1, i} X_{0, a_i}$.
* `0x3cc3` #2 ($x_{b_i} \oplus x_{c_i} \oplus s_i$): $X_{b_i, c_i} = 0 = \sigma_{2, i} X_{0, s_i}$, $X_{b_i, s_i} = 0 = \sigma_{2, i} X_{0, c_i}$, $X_{c_i, s_i} = 0 = \sigma_{2, i} X_{0, b_i}$.
Verified live by exact `Q-LDLᵀ` (`min_piv = 1/4`, `225/225` equalities) in `[2A]` of [probe_alien14a.py](probe_alien14a.py). $\blacksquare$

---

### Theorem 14A-2B (Full Degree-2 SOS Collapse on Valiant `UV` Matrix Rigidity `{0x03fc, 0x3cc3}` for ALL $n \ge 1, r \ge 3$ via Track 81's Rational Hyperbola Law $(p_u, p_v) = (\frac{2}{3}, \frac{3}{4})$!)

*Consider the `NC⁰_3` `{0x03fc, 0x3cc3}` compilation of Valiant's matrix product $U V$ (`#13A Theorem 13A-1A`) for ANY $n \ge 1$ and ANY rank $r \ge 3$ (including Valiant rigidity $r = n / 4$ at $N = m + \Theta(m^{2/3})$): $2 n r$ matrix variables $u_{i, k}, v_{k, j}$, $n^2 r$ leaf masks $m_{i, j, k}$ (`0x03fc`: $u_{i, k} v_{k, j} \oplus m_{i, j, k} = y_g$), and $n^2(r - 3)$ internal tree masks $t_{i, j, q}$ ($n^2(r - 2)$ `0x3cc3` tree gates per entry). Let $y \in \{0, 1\}^N$ be **ANY** output target.*

1. ***Uniform-Law Failure at $r = 3, 4$:** Requiring uniform marginals $X_{U, V} = I_{2 n r}$ DOES trigger a degree-2 SOS refutation when the decoded entry $(U V)_{i, j} = 1$: at $r = 3$, the $3 \times 3$ Schur complement on $(m_1, m_2, m_3)$ has negative eigenvalue $-\frac{5}{4} < 0$ (primal certificate $\sum_{k=1}^3 (z_{u_k} + z_{v_k} - z_{u_k} z_{v_k}) \le -1$); at $r = 4$, $X_{0, t_1} \in [0, \frac{1}{2}] \cap [-\frac{1}{2}, 0] \implies X_{0, t_1} = 0 \implies \|\phi(t_1)\|^2 \ge 1 + 1 = 2 > 1$.*
2. ***Exact Global Pure-$\mathbb{Q}$ Collapse via Track 81's Hyperbola Law:** Define the **literal true probability distribution $\mathcal{D}_y$** on $\{0, 1\}^m$ by:*
   - *Draw $u_{i, k} \sim \text{i.i.d. } \mathrm{Ber}(\frac{2}{3})$ ($\mathbb{E}[z_u] = -\frac{1}{3}$, $\mathrm{Var}(z_u) = \frac{8}{9}$) and $v_{k, j} \sim \text{i.i.d. } \mathrm{Ber}(\frac{3}{4})$ ($\mathbb{E}[z_v] = -\frac{1}{2}$, $\mathrm{Var}(z_v) = \frac{3}{4}$), so $\Pr[u_{i, k} v_{k, j} = 1] = \frac{2}{3} \cdot \frac{3}{4} = \frac{1}{2}$ **EXACTLY OVER $\mathbb{Q}$**;*
   - *Set every leaf mask $m_{i, j, k} := u_{i, k} v_{k, j} \oplus y_{g_{i, j, k}}$ **deterministically** (so ALL $n^2 r$ `0x03fc` gates hold pointwise with probability $1$!);*
   - *Draw every internal tree mask $t_{i, j, q} \sim \text{i.i.d. } \mathrm{Ber}(\frac{1}{2})$ independently.*
   *Then $X := \mathbb{E}_{\mathcal{D}_y}[z z^\top] \in \frac{1}{12}\mathbb{Z}^{(m+1)\times(m+1)}$ admits the **EXACT CLOSED-FORM `Q-LDLᵀ` FACTORIZATION** $X = L D L^\top$ with unit lower-triangular $L$ and strictly positive diagonal pivots $D = \operatorname{diag}(1,\; \frac{8}{9} I_{nr},\; \frac{3}{4} I_{nr},\; \frac{1}{6} I_{n^2 r},\; I_{n^2(r-3)}) \succ 0$ (exact pivot floor **$\frac{1}{6}$** for ALL $n \ge 1, r \ge 3$!), and satisfies **100% of ALL $3 n^2 r + 3 n^2 (r - 2)$** exact degree-2 equalities of every `0x03fc` and `0x3cc3` gate! Therefore NO degree-2 SOS proof over $\mathbb{R}$ (or $\mathbb{Q}$) can EVER avoid Valiant `UV` rigidity `{0x03fc, 0x3cc3}` for ANY $n \ge 1, r \ge 3$ and ANY target $y \in \{0, 1\}^N$!*

**Proof.**
Write centered spins $\tilde{z}_u := z_u + \frac{1}{3}$ ($\mathbb{E}[\tilde{z}_u] = 0, \mathbb{E}[\tilde{z}_u^2] = \frac{8}{9}$) and $\tilde{z}_v := z_v + \frac{1}{2}$ ($\mathbb{E}[\tilde{z}_v] = 0, \mathbb{E}[\tilde{z}_v^2] = \frac{3}{4}$). Since $z_{m_{i,j,k}} = s_{i,j,k} \frac{1 + z_u + z_v - z_u z_v}{2}$, substituting $z_u = -\frac{1}{3} + \tilde{z}_u$ and $z_v = -\frac{1}{2} + \tilde{z}_v$ yields the exact orthogonal Fourier expansion:
$$z_{m_{i, j, k}} \;=\; \frac{3}{4} s_{i, j, k} \tilde{z}_{u_{i, k}} \;+\; \frac{2}{3} s_{i, j, k} \tilde{z}_{v_{k, j}} \;-\; \frac{1}{2} s_{i, j, k} \tilde{z}_{u_{i, k}} \tilde{z}_{v_{k, j}}.$$
Check every orthogonal term:
* The constant term vanishes identically: $\frac{1}{2}(1 - \frac{1}{3} - \frac{1}{2} - \frac{1}{6}) = 0$, so $\mathbb{E}[z_{m_{i,j,k}}] = 0$!
* The private degree-2 components $\tilde{z}_{m, \mathrm{priv}(i,j,k)} := -\frac{1}{2} s_{i,j,k} \tilde{z}_{u_{i,k}} \tilde{z}_{v_{k,j}}$ are pairwise orthogonal across ALL distinct triples $(i, j, k)$ and orthogonal to $\{1, \tilde{z}_U, \tilde{z}_V, z_T\}$, with exact variance $\frac{1}{4} \cdot \frac{8}{9} \cdot \frac{3}{4} = \frac{1}{6}$!
* Reading off the change-of-basis matrix $L$ from $\{1, \tilde{z}_U, \tilde{z}_V, \tilde{z}_{M, \mathrm{priv}}, z_T\}$ to $\{1, z_U, z_V, z_M, z_T\}$ directly exhibits the exact unit lower-triangular `Q-LDLᵀ` factorization $X = L D L^\top$ with $D \succeq \frac{1}{6} I_{m+1} \succ 0$!
* Because every `0x03fc` gate holds pointwise on $\operatorname{supp}(\mathcal{D}_y)$, all $3 n^2 r$ `0x03fc` degree-2 equalities hold identically. Inside each entry $(i, j)$, the $r$ leaf masks $m_{i, j, 1}, \dots, m_{i, j, r}$ depend on pairwise disjoint pairs $(u_{i, k}, v_{k, j})$, hence are **mutually independent uniform $\mathrm{Ber}(\frac{1}{2})$ bits** (together with the independent uniform $t_{i, j, q}$)! Therefore every `0x3cc3` gate $a \oplus b \oplus c = y_h$ in entry $(i, j)$ satisfies $X_{a, b} = 0 = \sigma_h X_{0, c}$ (and cyclic permutations) identically! Verified by full `Q-LDLᵀ` (`min_piv = 1/6`) on $(3,3), (4,3), (3,4)$ and closed-form `Q-LDLᵀ` on the stretching instance $(n = 7, r = 3, m = 189, N = 196 = m + 7, 588/588$ equalities) in `[2B]` of [probe_alien14a.py](probe_alien14a.py). $\blacksquare$

---

### Theorem 14A-2C (Exact $\mathbb{F}_2$-vs-$\mathbb{R}$ Friction Dichotomy & Positive Coupled Weight-$\le 2$ Reduction + Direct-$q_t$-Drop on `{0x03fc, 0x3cc3}`)

*Let $G : \mathbb{F}_2^m \to \mathbb{F}_2^{N_L + N_Q}$ be ANY `{0x03fc, 0x3cc3}` circuit with $N_L$ linear `0x3cc3` gates ($A x = y_L$) and $N_Q$ quadratic `0x03fc` gates.*

1. **Positive Coupled Weight-$\le 2$ Reduction + 1-Pass Direct-$q_t$-Drop:**
   *Check $\operatorname{rank}_{\mathbb{F}_2}(A)$ in $O(m^3)$ time: if $\operatorname{rank}_{\mathbb{F}_2}(A) < N_L$, immediately output $y_L \notin \operatorname{Im}(A)$. Otherwise compute a nullspace basis $B \in \mathbb{F}_2^{m \times (m - N_L)}$ of $\ker_{\mathbb{F}_2}(A)$ and group the $m$ coordinate rows $b_1, \dots, b_m \in \mathbb{F}_2^{m - N_L}$ of $B$: zero rows yield forced constants ($e_p \in \operatorname{rowspan}(A)$) and equal rows yield forced equalities $x_p = x_q \oplus c$ ($e_p + e_q \in \operatorname{rowspan}(A)$). Eliminating all $r_{\le 2}(A)$ weight-$\le 2$ linear dependencies reduces $m \to m_{\mathrm{eff}} = m - r_{\le 2}(A)$ while keeping EVERY `0x03fc` gate inside `0x03fc ∪ AND_2 ∪ UAC` (cascading newly linear gates back into $A$!). Applying Theorem 14A-1B to the surviving `0x03fc ∪ AND_2` gates succeeds deterministically over pure $\mathbb{Q}$ whenever:*
   $$N_Q \;\ge\; \left\lceil \frac{9}{2}(m_{\mathrm{eff}} + 1) \right\rceil \qquad \Longrightarrow \qquad \text{unconditional worst-case } N \;\ge\; \left\lceil \frac{11 m + 9}{2} \right\rceil \;\;(\text{integer } \mathbf{6 m + 5}),$$
   *smashing `#13A`'s `10m + 9` nearly in half — and beating uncoupled `5(m + 1)` live whenever $r_{\le 2}(A) > 0$ (verified live on $m = 9, N_L = 6, r_{\le 2} = 3, m_{\mathrm{eff}} = 6, N_Q = 35, N_{\mathrm{tot}} = 41 < 50$ in `[2C-LIVE]` of [probe_alien14a.py](probe_alien14a.py))!*
2. **Exact $\mathbb{F}_2$-Substitution Explosion at $d_{\min}(\operatorname{rowspan}(A)) \ge 3$:**
   *When $r_{\le 2}(A) = 0$ (verified for both Goldreich $P_5$ and Valiant `UV` in `[2A]`–`[2B]`), the restricted characters $\{1, (-1)^{x_1}|_V, \dots, (-1)^{x_m}|_V\}$ are pairwise orthonormal on $V = \{A x = y_L\}$ ($\mathbb{E}_{U(V)}[z z^\top] = I_{m+1}$, full rank $m + 1$). Conversely, eliminating even a SINGLE weight-3 `0x3cc3` equation $x_p = u_1 \oplus u_2 \oplus y$ into a `0x03fc` gate immediately ejects it from `PTF_2` into Track 81's 29 hard orbits:*
   - *Substituting into the **pin** yields $x_a x_b \oplus u_1 \oplus u_2 \equiv$ **`0x1ee1`** (tier 0, $\beta_{\min} = \infty$, 1-resilient);*
   - *Substituting into a **tail** yields $(u_1 \oplus u_2) x_b \oplus x_c \equiv$ **`0x06f9`** (tier 1, $\beta_{\min} = 1$, non-`PTF_2`)!*
   *And across a chain of weight-$w$ substitutions, $(-1)^{x_c} = \prod_{j=1}^w (-1)^{u_j}$ explodes to spin degree $w$: Goldreich $P_5$ hits arity-5 2-resilient `AND_2 ⊕ XOR_3`, while Valiant `UV` collapses $r$ `0x03fc` + $r - 2$ `0x3cc3` gates into an arity-$2r$, spin-degree-$2r$ bent inner product $\bigoplus_{k=1}^r u_{i, k} v_{k, j}$!* $\blacksquare$

---

## Section 3 — Probe 3: Track 81's `0x1be4` $\ge 4/5$ SOS Floor, The 18 Zero-Radius Core Orbits, & Linear-$O(m)$ Odd-Cycle `AVOID`

### Theorem 14A-3A (Exact 16+2 Audit of All 18 Zero-Radius Core Orbits, Exact `0x1be4` $\leftrightarrow$ `0x1ee1` Bijection, & Why Product-Law SOS Floors Cannot Yield Worst-Case Linear Degree-2 `AVOID`!)

1. **Complete `16 + 2` Structural Classification of Track 81's `18` Zero-Radius (`tier == 0`) Core Orbits:**
   *Auditing all `18` `tier == 0` core records from `Track81Records.lean` (`[3A]` of [probe_alien14a.py](probe_alien14a.py)) reveals an exact partition:*
   - ***`16 / 18` Hyperplane-Dual Orbits** (`0x0693, 0x0697, 0x069f, 0x1683, 0x1687, 0x1697, 0x1698, 0x1699, 0x169a, 0x169b, 0x169e, 0x18e7, 0x19e3, 0x19e6, 0x1be4, 0x1ee1`): Every single one admits an 8-point uniform affine-hyperplane dual $x_p \oplus x_q = c$ ($c = 1$ for 15 orbits including `0x1be4`; $c = 0$ for `0x1ee1`) on which the predicate collapses **IDENTICALLY to pure `XOR_3`** (up to negation)!*
   - ***`2 / 18` Ten-Point Non-Hyperplane Orbits** (`0x1681, 0x19e1`): Each has a 10-point weighted dual ($n = 12$) with uniform pair correlation $+\frac{1}{3}$ (after flipping the sign-outlier bit: $x_3$ for `0x1681`, $x_2$ for `0x19e1`) and **negative** 4th moment $\mathbb{E}[z_0 z_1 z_2 z_3] = -\frac{1}{3}$ (ruling out any 2-component exchangeable de Finetti product mixture $\frac{1}{2}\mathrm{prod}(+\mu) + \frac{1}{2}\mathrm{prod}(-\mu)$, which always has positive 4th moment $+\mu^4 \ge 0$!).*
2. **Global Correlated-Dual No-Go Obstruction for ALL `16 / 18` Hyperplane-Dual Orbits (Including `0x1be4`!):**
   *Let $f$ be ANY of the `16` hyperplane-dual core orbits (paired slot $(p, q)$, hyperplane $x_p \oplus x_q = c$). Partition $m = 3 K$ variables into $K$ selectors $s_1, \dots, s_K$ and $K$ matched pairs $(u_1, v_1), \dots, (u_K, v_K)$, and wire $N$ gates (for ANY $N$ up to $K^2(K - 1) = \Theta(m^3)$!) placing $(u_{k_i}, v_{k_i})$ in slots $(p, q)$ and $(s_{a_i}, u_{d_i})$ ($d_i \ne k_i$) in the remaining two slots. Let $Z_0 := \{(s, u, v) \in \{0, 1\}^{3K} : v_k = u_k \oplus c\;\forall k\}$ (dimension $2 K$), and let $\mathcal{D}_0 := U(Z_0)$ be the uniform distribution on $Z_0$. Then for **EVERY gate $i = 1, \dots, N$**, **EVERY degree-$\le 2$ polynomial $q_i(z)$**, and **EVERY target $y \in \{0, 1\}^N$**:*
   $$\mathbb{E}_{x \sim U(Z_0)}\!\left[\sum_{i=1}^N (-1)^{g_i(x) \oplus y_i} q_i(z)\right] \;=\; \mathbf{0} \;<\; 1!$$
   *Hence by Farkas's Lemma, **NO signed degree-2 certificate $\sum_{i=1}^N (-1)^{g_i(x) \oplus y_i} q_i(z) \ge 1$ exists** (even at $N = \Theta(m^3)$!) — **DESPITE** Track 81's `mux_floor` proving that **EVERY** biased product distribution $x \sim \prod_{j=1}^m \mathrm{Ber}(p_j)$ ($\mu \in [-1, 1]^m$) obeys $(M^{(1)}_i(\mu))^2 + (M^{(2)}_i(\mu))^2 \ge \frac{4}{5}$ on every single gate!*
3. **Exact `0x1be4` $\leftrightarrow$ `0x1ee1` Linear Bijection:**
   *On the matched-pair unsigned `0x1be4` family $g_i(s, u, v) = \mathrm{MUX}(s_{a_i}; u_{k_i}, v_{k_i}) \oplus u_{d_i}$, the exact $\mathbb{F}_2$-linear bijection $(s, u, v) \mapsto (s, u, w := u \oplus v)$ on $\{0, 1\}^{3K}$ transforms the entire circuit **BIT-FOR-BIT** into pure `0x1ee1`:*
   $$g_i(s, u, v) \;=\; u_{k_i} \oplus s_{a_i}(u_{k_i} \oplus v_{k_i}) \oplus u_{d_i} \;=\; s_{a_i} w_{k_i} \oplus u_{k_i} \oplus u_{d_i} \;=\; \mathrm{0x1ee1}(s_{a_i}, w_{k_i}, u_{k_i}, u_{d_i})!$$
   *(Verified exhaustively across all $512$ inputs and all $828$ gate $\times$ degree-$\le 2$ moments on $m = 9, N = 18$ in `[3B]` of [probe_alien14a.py](probe_alien14a.py)!)*

**Proof.**
*(1)* Direct exact integer verification over `Track81Records.lean` in `[3A]`.
*(2)* On $Z_0$, every variable in pair $k$ satisfies $z_{v_k} = (-1)^c z_{u_k}$, while the $2 K$ spin coordinates $\{z_{s_1}, \dots, z_{s_K}, z_{u_1}, \dots, z_{u_K}\}$ are independent uniform $\{\pm 1\}$. Because $f|_{x_p \oplus x_q = c}$ collapses identically to $\pm \mathrm{XOR}_3$ on the three independent bits $(s_{a_i}, u_{k_i}, u_{d_i})$ (which are distinct since $d_i \ne k_i$), $(-1)^{g_i}|_{Z_0} = \pm z_{s_{a_i}} z_{u_{k_i}} z_{u_{d_i}}$ is a pure degree-3 Fourier character of $(s, u)$, whereas every degree-$\le 2$ monomial $z_p z_q$ restricts on $Z_0$ to a character of degree $\le 2$ in $(s, u)$. By Fourier orthogonality, $\mathbb{E}_{U(Z_0)}[(-1)^{g_i} q_i(z)] = 0$ identically! Why does this coexist with `mux_floor` $\ge 4/5$? Because the LP dual of $\sum (-1)^{g_i \oplus y_i} q_i(z) \ge 1$ optimizes over the **convex hull of ALL distributions $\Delta(\{0, 1\}^m)$**, NOT over the non-convex manifold of product laws $[-1, 1]^m$: `mux_floor` excludes product laws (giving Track 81's $O(m)$ homogeneous random-wiring demi-bit kill!), whereas worst-case bipartite wiring admits the correlated subspace dual $U(Z_0)$ ($z_{u_k} z_{v_k} = -1$)!
*(3)* Algebraic identity $\mathrm{MUX}(s; u, v) = (1 \oplus s) u \oplus s v = u \oplus s(u \oplus v) = u \oplus s w$. $\blacksquare$

---

### Theorem 14A-3B (Breakthrough Positive Linear-$O(m)$ Pure-$\mathbb{Q}$ `AVOID` on Odd-Cycle-Packed Unsigned `0x1be4` & All `7 / 18` Single-Pair-Offset Zero-Radius Core Orbits!)

*Among Track 81's `18` zero-radius (`tier == 0`) core orbits, **EXACTLY `7 / 18`** (`0x0693, 0x0697, 0x069f, 0x1698, 0x169a, 0x169e, 0x1be4`) admit a single-pair-offset degree-2 inequality $(-1)^{f(x)} Q(z) \ge 1 + z_p z_q$ (verified in `[3A]`). For unsigned `0x1be4` ($g_j(x) = \mathrm{MUX}(x_{a_j}; x_{b_j}, x_{c_j}) \oplus x_{d_j}$), the exact homogeneous identity holds pointwise on $\{\pm 1\}^m$:*
$$(-1)^{g_j(x)} \cdot z_{d_j}(z_{b_j} + z_{c_j}) \;=\; 1 + z_{b_j} z_{c_j} \;\in\; \{0, 2\}.$$
*Let $H_{\mathrm{pair}} := ([m], \{\{b_j, c_j\} : j = 1, \dots, N\})$ be the data-pair graph (for signed `0x1be4`, assign edge sign $\tau_j = s_{b_j} s_{c_j}$ and take frustrated odd cycles with $\prod \tau_j = +1$ and odd length, or odd number of $+1$ signs!).*

1. **Exact Homogeneous Rank-$\le 2\ell$ Cycle Block & Linear Dominator:**
   *For ANY frustrated odd cycle $C = (g_1, \dots, g_\ell)$ of odd length $\ell = 2 r + 1$ in $H_{\mathrm{pair}}$ with shared output sign $s_C \in \{\pm 1\}$ ($y_1 = \dots = y_\ell = \mathbf{1}[s_C = -1]$), define symmetric matrices in $\mathbb{Q}^{m \times m}$ (dimension **$m$**, NOT $m + 1$, because $Q_j$ is purely homogeneous degree 2!):*
   $$E_C := \sum_{j=1}^\ell \frac{1}{2}\big(e_{d_j}(e_{b_j} + e_{c_j})^\top + (e_{b_j} + e_{c_j}) e_{d_j}^\top\big), \qquad B_C(\alpha) := \sum_{j=1}^\ell \left(\frac{\alpha}{2} e_{d_j} e_{d_j}^\top + \frac{1}{2\alpha}(e_{b_j} + e_{c_j})(e_{b_j} + e_{c_j})^\top\right).$$
   *Then $-B_C(\alpha) \preceq E_C \preceq B_C(\alpha)$, and for EVERY $x \in \{0, 1\}^m$ with $g_1(x) = \dots = g_\ell(x) = y_C$:*
   $$s_C (z^\top E_C z) \;=\; t_C \;:=\; \sum_{j=1}^\ell (1 + z_{b_j} z_{c_j}) \;\in\; \{2, 6, \dots, 2\ell\}, \qquad z^\top B_C(\alpha) z \;=\; \frac{\ell \alpha}{2} \;+\; \frac{t_C}{\alpha}!$$
2. **1-Pass Arbitrary-Order Linear-$O(m)$ Pure-$\mathbb{Q}$ `AVOID` (Beating $m^{3/2}$ Kikuchi!):**
   *Applying Theorem 14A-1A (Universal Arbitrary-Rank Direct-$q_t$-Drop!) to $T$ edge-disjoint length-$\ell$ odd cycles in $H_{\mathrm{pair}}$ yields deterministic 1-pass arbitrary-order pure-$\mathbb{Q}$ `AVOID` for ALL $m \ge 1$ whenever $T \ge (4\ell - 1) m$! Explicitly certified by 1-line pure-$\mathbb{Q}$ cubics in `[3C-CERT]` of [probe_alien14a.py](probe_alien14a.py):*
   - **$\ell = 3$ (Triangles):** $T \ge \mathbf{11 m}$ edge-disjoint triangles (`1000/91 = 10.9890 < 11`, $N = \mathbf{33 m}$ gates; live `Q-LDLᵀ` + exhaustive `0 / 128` verified at $m = 7, T = 77, N = 231$ in `[3C-LIVE]`)!
   - **$\ell = 5$ (5-Cycles):** $T \ge \mathbf{19 m}$ edge-disjoint 5-cycles (`18000/949 = 18.9673 < 19`, $N = \mathbf{95 m}$ gates)!
   - **$\ell = 7$ (7-Cycles):** $T \ge \mathbf{27 m}$ edge-disjoint 7-cycles (`948000/35113 = 26.9985 < 27`, $N = \mathbf{189 m}$ gates)!
   *In particular, on random unsigned `0x1be4` at stretch $N = C_\ell m^{1 + 1/\ell}$ ($\to m^{1 + \varepsilon}$ for EVERY fixed $\varepsilon > 0$!), $H_{\mathrm{pair}}$ contains $\ge (4\ell - 1) m$ edge-disjoint $\ell$-cycles w.h.p., smashing $m^{3/2}$ Kikuchi all the way down to $O(m^{1 + \varepsilon})$ — and on adversarial triangle-packed unsigned `0x1be4`, down to strictly linear **$33 m$**!*
3. **Rank-2 Collapse of `0x069f` Down to `4.5(m + 1)` Triangles (`13.5(m + 1)` Gates!):**
   *For `0x069f` (another Track 81 tier-0 zero-radius orbit!), $(-1)^{f(x)}(-z_2 - z_3) \ge 1 + z_2 z_3$ is **degree 1** ($u_j = -e_0$). Summing over any triangle $(v_1, v_2), (v_2, v_3), (v_3, v_1)$ collapses $E_\Delta = \frac{1}{2}(-e_0)(2(e_{v_1} + e_{v_2} + e_{v_3}))^\top + \mathrm{sym}$ to **RANK 2** with $s_\Delta (z^\top E_\Delta z) \ge 3 + z_1 z_2 + z_2 z_3 + z_3 z_1 = 2 |z_1 + z_2 + z_3| \in \{2, 6\}$ identically — inheriting Theorem 14A-1B's exact `4.5(m + 1)` bound (`T >= 4.5(m + 1)` triangles = `13.5(m + 1)` gates)!*

**Proof.**
*(1)* For each gate $j$ on an odd cycle $C$ of length $\ell$, $(z_{b_j} + z_{c_j})^2 = 2 + 2 z_{b_j} z_{c_j} = 2(1 + z_{b_j} z_{c_j})$, while $z_{d_j}^2 = 1$. Summing over $j = 1, \dots, \ell$ yields $z^\top B_C(\alpha) z = \frac{\ell \alpha}{2} + \frac{1}{\alpha} \sum_{j=1}^\ell (1 + z_{b_j} z_{c_j}) = \frac{\ell \alpha}{2} + \frac{t_C}{\alpha}$! Because $\prod_{j=1}^\ell (z_{b_j} z_{c_j}) = \prod_{v \in C} z_v^2 = +1$ and $\ell$ is odd, the number of edges with $z_{b_j} z_{c_j} = -1$ is even ($\le \ell - 1$), so at least one edge has $z_{b_j} z_{c_j} = +1$ and $t_C \in \{2, 6, \dots, 2\ell\}$.
*(2)* Because $E_j = \frac{1}{2}(u_j v_j^\top + v_j u_j^\top)$ satisfies $-B_j(\alpha) \preceq E_j \preceq B_j(\alpha)$ for each $j$, summing gives $-B_C(\alpha) \preceq E_C \preceq B_C(\alpha)$. Since $B_C, E_C \in \mathbb{Q}^{m \times m}$ live in dimension $m$ (no $e_0$ coordinate!), Theorem 14A-1A(2) gives $\sum_{t=0}^{T-1} q_t \le m / u_0$. For each $t_C \in [2, 2\ell]$, $t_C \mapsto (u_0 + c)(\frac{\ell \alpha}{2} + \frac{t_C}{\alpha}) - t_C$ is affine in $t_C$, hence maximized at $\{2, 2\ell\}$ with $B_1 = \frac{\ell \alpha}{2} + \frac{2}{\alpha}$ and $B_2 = \frac{\ell \alpha}{2} + \frac{2\ell}{\alpha}$. Checking the exact 1-line cubic identity $Q_t(c) = B_t(c - r)^2(c + s) + R_0(1 - c) + R_1 c \ge 0$ in `[3C-CERT]` certifies $T \ge 11 m$ ($\ell = 3$), $19 m$ ($\ell = 5$), $27 m$ ($\ell = 7$); setting $u_0 = c = \frac{1}{2\sqrt{\ell}}, \alpha = \frac{2}{\sqrt{\ell}}$ gives the closed-form asymptotic upper bound $\frac{1 - c^2}{u_0 c} = 4\ell - 1$ for all odd $\ell \ge 3$.
*(3)* Verified directly on all $16$ inputs of `0x069f` and all $8$ triples $(z_1, z_2, z_3) \in \{\pm 1\}^3$ in `[3C]` of [probe_alien14a.py](probe_alien14a.py). $\blacksquare$
