# Seam 70X · Multi-cut BNS/NOF isolation without short messages, uniform-cutoff tall signed kernels to $1/2$, and right-endpoint quantization `STOP`

Stage 1, lane X, base `1306869`. [Exact rational replay](probe_seam70x.py). Binary logarithms ($\log = \log_2$, $\ln$ natural). Unconditional self-contained proofs are separated explicitly from named-hypothesis reductions and cited external preprints.

| Target | Result |
|---|---|
| **Target A · 3 & $k$ arbitrary bisections** (Loops 1–2) | **Unconditional:** Exact 3-bisection dichotomy $\max(M, |\Delta|) \ge \lceil r/12 \rceil$ and universal **rank-2 quadratic barrier** (every quadratic $F_0$ is beaten with sign advantage $1/4$ by a 3-term rank-2 OR). Every **4 bisections** admit two size-$\ge r/128$ cells separated by $\ge 3$ cuts (extending `69X Loop 5`'s 1-message cubic bound from $3 \to 4$ cuts). Every **$k$ bisections** admit $d = \lfloor\log_2 k\rfloor+2$ blocks split nontrivially by all $k$ cuts, so **$d$-party BNS on `69X`'s universal $F_{d-2}$** eliminates **all $k=O(1)$ buckets with zero short shared message** under real $\ell_1$-rectangle avoidance / bounded overlap / signed Bonferroni depth $H=O(\log t)$, lifting tag power to **$\lambda = 1$** and isolation exponent to **$\epsilon/(100+3\epsilon)$** ($4\times$ over `69X` at 2 cuts, $6\times$ at 3 cuts). **Conditional (`NOF3_F3_RigidityHyp`):** Unrestricted overlapping 3-bisection $\mathbb{F}_3$-rank-$2^{O(t)}$ ORs reduce exactly to 3-party NOF $\mathbb{F}_3$-rigidity. |
| **Target B · Signed kernels past `16/43` to `1/2`** (Loop 3) | **Unconditional:** (i) Retaining $-h_j^2/2$ and $-h_j^2$ in `69X Loop 2` tightens geometric ratios $4 \to 3$ (square, margin $-1/16$) and $8 \to 7$ (alternating, margin $-1/48$ vs `69X`'s $-2/1875$). (ii) **Uniform-cutoff tall-surplus signed kernels** ($\mathbb{E}N_p(k_0,l) \le 8p^{-l^2-\Delta l}$, $\Delta = ct$) kill exponential menus $J \le 2^{O(t)}$ with **no geometric blowup** up to **polynomial depth $D = t^\gamma$ ($\gamma < 1/2$)**, reaching **exponent $1/2$** at $D = t^{o(1)}$ and $\frac{1}{2+\gamma}$ at $D = t^\gamma$. (iii) Signed Bonferroni–Chebyshev composition bypasses `69X Loop 1`'s $2^{-\alpha}-1/2$ wall at exponent **$1/2$** and pins down the exact **3-regime signed $L^1$-blowup boundary**. |
| **Target C · `TRY 69W.rightquant → 70X.signedkern`** (Loop 4) | **Unconditional `STOP`.** `69W Theorem 5.1`'s right-endpoint interval indicators have exact $\mathbb{F}_p$-degree $s$ ($\Omega(\sqrt{s})$ approximate) vs `69X`'s $O_p(\log^2 T)$ pin-degree cap, while `69W (14)` suffers both microscopic OR margin $\delta = 1/(2s)$ and $\zeta^{-1/2}$-blowup ($33\times$ worse than degree-3 Bonferroni on $\mathrm{Bin}(6,1/6)$ even at degree 5). |

---

## Loop 1 · Exact 3-Bisection Dichotomy, Rank-2 Quadratic Barrier, & $k$-Bisection Splitting

Work in the address-cube setting of [69X Loops 4–6](../seam_69x_general_ac0p_kernel_rep_and_arbsplit_wh_rigidity/SEAM_REPORT.md): $r$ even bits, indicator ranks over $\mathbb{F}_3$, bilinear ranks over $\mathbb{F}_2$, real sign correlations.

### Theorem 1.1 (Exact 3-Bisection Dichotomy & Universal Rank-2 Quadratic Barrier — Unconditional)
1. *(Algebraic dichotomy):* For any three bisections $\pi_1,\pi_2,\pi_3$ on $r$ bits with signature cell counts $c_{b_1 b_2 b_3}$ ($(b_1,b_2,b_3) \in \{0,1\}^3$), all four opposite-cell differences coincide identically:
   $$c_{111} - c_{000} \;=\; c_{100} - c_{011} \;=\; c_{010} - c_{101} \;=\; c_{001} - c_{110} \;=:\; \Delta. \tag{1}$$
   Setting $M := \max_s \min(c_s, c_{\bar s})$, we have $r \le 8M + 4|\Delta|$, hence $\max(M, |\Delta|) \ge \lceil r/12 \rceil$ (tight at $r = 12q$, $m_u = |\Delta| = q$). Thus either:
   - **Branch 1 ($M \ge \lceil r/12 \rceil$):** an opposite cell pair of size $\ge \lceil r/12 \rceil$ is separated by all three cuts (`69X Loop 4`, $F_0$, exponent $\epsilon/(400+9\epsilon)$); or
   - **Branch 2 ($|\Delta| \ge \lceil r/12 \rceil$):** after flipping all three cuts if $\Delta < 0$, all four odd-weight cells $A=\{111\}, B=\{100\}, C=\{010\}, D=\{001\}$ have size $\ge \lceil r/12 \rceil$, and the three cuts restrict to the three pairings $\{A,B\}|\{C,D\}$, $\{A,C\}|\{B,D\}$, $\{A,D\}|\{B,C\}$.
2. *(Universal rank-2 quadratic barrier):* In Branch 2, restrict to four size-$h$ blocks $X_A, X_B, X_C, X_D$ ($h \ge \lceil r/12 \rceil$) and freeze outside bits. **Every** $\mathbb{F}_2$-quadratic $F_0(x,y,z,w)$ splits as $F_0 = Q_1 \oplus Q_2 \oplus Q_3$, where $Q_1(x,y;z,w) = Q_{xy} \oplus Q_{zw}$ has $\operatorname{rank}_{\mathbb{F}_3}(Q_1) \le 2$ across Cut 1 (similarly $Q_2, Q_3$ across Cuts 2, 3). The **3-term OR** $V := Q_1 \vee Q_2 \vee Q_3$ (rank $\le 2$ per term, $O(r^2)$ $B_2$ / $O(r^4)$ De Morgan leaves) forces $F_0 = 0$ on $\{V = 0\}$. Whenever every cross-block of $F_0$ has $\mathbb{F}_2$-rank $\ge h/2$ (as in `69X Loop 4`),
   $$\mathbb{E}\big[(-1)^{F_0}(1 - V)\big] \;=\; \Pr[Q_1 = Q_2 = Q_3 = 0] \;=\; \frac{1}{8} \pm \frac{7}{8}\,2^{-h/2}, \qquad \mathbb{E}\big[(-1)^{F_0}(1 - 2V)\big] \;=\; \frac{1}{4} \pm \frac{15}{8}\,2^{-h/2}. \tag{2}$$

*Proof.* **(1)** Set $d(s) := c_s - c_{\bar s}$. Since $d(\bar s) = -d(s)$, $d$ is spanned by odd Walsh characters $\chi_{\{1\}}, \chi_{\{2\}}, \chi_{\{3\}}, \chi_{\{1,2,3\}}$. Balance of cut $j$ forces $\sum_s d(s)\chi_{\{j\}}(s) = 0$ ($j=1,2,3$), leaving $d(s) = \Delta(-1)^{s_1+s_2+s_3}$, i.e. `(1)`. With $\Delta \ge 0$ and $m_0=c_{000}, m_1=c_{011}, m_2=c_{101}, m_3=c_{110} \le M$, $r = 2\sum m_u + 4\Delta \le 8M + 4\Delta$ gives $\max(M, \Delta) \ge \lceil r/12 \rceil$.
**(2)** Group monomials by unordered block pair: $\{A,B\},\{C,D\}$ (plus local/constant terms) go to $Q_1$, $\{A,C\},\{B,D\}$ to $Q_2$, $\{A,D\},\{B,C\}$ to $Q_3$. Each $Q_j = L_j \oplus R_j = L_j(1-R_j) + (1-L_j)R_j$ has $\mathbb{F}_3$-rank $\le 2$ across cut $j$, and $V = 0 \Rightarrow F_0 = 0$. For any nonzero $e \in \{0,1\}^3$, $e \cdot Q$ contains a cross-block bilinear form $u^\top M v$ of $\mathbb{F}_2$-rank $q \ge h/2$; freezing the other two blocks bounds $|\mathbb{E}[(-1)^{e \cdot Q}]| \le 2^{-q} \le 2^{-h/2}$. Fourier inversion over $\{0,1\}^3$ gives `(2)`. $\square$

### Theorem 1.2 (Exact $k$-Bisection Separation & Logarithmic-Order $d$-Block Splitting — Unconditional)
Let $\pi_1, \dots, \pi_k$ ($k \ge 2$) be arbitrary bisections on $r$ bits with cell density $c(s) := c_s / r$ on $\{0,1\}^k$.
1. *(Pairwise separation — extending `69X Loop 5` to $k=4$):* For a largest cell $a_0$ ($c(a_0) \ge 2^{-k}$), there exists $b \in \{0,1\}^k$ with $d_H(a_0, b) \ge D_k := \lfloor k/2 \rfloor + 1$ and
   $$c(b) \;\ge\; 2^{1 - 2k} \;\; (k\text{ even}), \qquad c(b) \;\ge\; \frac{1}{(k+1)2^{k-1}} \;\; (k\text{ odd}). \tag{3}$$
   Hence every **4 bisections** have two cells of size $\ge r/128$ separated by $\ge 3$ cuts (sharp: uniform $1/4$ on $\{1110,1001,0101,0010\}$ has max $d_H = 3$), immediately extending `69X Loop 5`'s $d=1$ cubic one-message bound from $3 \to 4$ cuts at exponent $\epsilon/(600+13\epsilon)$.
2. *(Non-monochromatic $d$-block splitting):* Set $d := \lfloor \log_2 k \rfloor + 2$ ($d=3$ for $k=3$; $d=4$ for $4 \le k \le 7$; $d=5$ for $8 \le k \le 15$). For $r \ge d^2 2^{k+d}$, there exist $d$ disjoint blocks $X_1, \dots, X_d \subset [r]$ of size
   $$h' \;:=\; \left\lfloor \frac{r}{d^2\, 2^{k+d}} \right\rfloor \quad (\text{and } h' = \lceil r/12 \rceil \text{ at } k=3, d=3) \tag{4}$$
   split **nontrivially by every bisection $\pi_j$** ($j \in [k]$).

*Proof.* **(1)** Shifting by $a_0$ keeps coordinate balance, so $\mathbb{E}_{X \sim c}[d_H(X, a_0)] = k/2$. Letting $p_{\ge D_k} = \sum_{d_H(a_0,b) \ge D_k} c(b)$, $\frac{k}{2} \le (D_k-1)(1 - c(a_0) - p_{\ge D_k}) + k p_{\ge D_k}$ gives $p_{\ge D_k} \ge c(a_0) \ge 2^{-k}$ (even $k$) or $p_{\ge D_k} > \frac{1}{k+1}$ (odd $k$). Pigeonhole over $\le 2^{k-1}$ strings at distance $\ge D_k$ yields `(3)`.
**(2)** Discard cells of size $< h_0 := \lfloor r/(d\cdot 2^{k+d})\rfloor$ (total mass $< 1/(d\cdot 2^d)$). Draw $S^{(1)},\dots,S^{(d)} \stackrel{\mathrm{iid}}{\sim} c$. Each cut is monochromatic with probability $2^{1-d}$. Since $k \le 2^{d-1} - 1$, the bad probability is $< k\cdot 2^{1-d} + d\cdot \frac{1}{d\cdot 2^d} \le 1 - 2^{-d} < 1$. Splitting any cell drawn $m \le d$ times into $m$ disjoint subsets of size $\lfloor h_0/d \rfloor \ge h'$ gives `(4)`. $\square$

---

## Loop 2 · Cracking $3$ & $k$ Bisections Without Short Shared Messages: BNS $\ell_1$-Rectangle Breakthrough & 3-Party NOF $\mathbb{F}_3$-Rigidity Reduction

Let $F_{d-2}$ be `69X Loop 5`'s universal homogeneous degree-$d$ binary form on $r$ bits (after $d-2$ nonzero differences on disjoint size-$h'$ blocks $X_1,\dots,X_{d-2}$, the cross form on $X_{d-1}\times X_d$ has $\mathbb{F}_2$-rank $\ge h'/2$ simultaneously for all $h' \ge C_{d-2}\log r$; evaluation takes $O_d(r^d)$ gates).

### Theorem 2.1 (Unconditional $k$-Bisection BNS Theorem Without Short Messages — Tag Power $\lambda = 1$)
Fix any constant $k \ge 2$, $d := \lfloor \log_2 k \rfloor + 2$, and disjoint blocks $X_1, \dots, X_d$ of size $h' \ge C_{d-2}\log r$ from Theorem 1.2(2) (outside bits frozen arbitrarily).
1. *(Universal $d$-party NOF cylinder discrepancy):* For all bounded $\psi_m : (\mathbb{F}_2^{h'})^{d-1} \to [-1,1]$ missing $X_m$,
   $$\left|\mathbb{E}_{X_1,\dots,X_d}\!\left[(-1)^{F_{d-2}(X_1,\dots,X_d)} \prod_{m=1}^d \psi_m(X_{-m})\right]\right| \;\le\; d^{2^{-(d-1)}}\, 2^{-h' / 2^d}. \tag{5}$$
2. *(All $k$ arbitrary bisections with zero short shared message):* Suppose $V = \bigvee_{j=1}^k G_j$ splits into $k$ arbitrary bisection buckets $\pi_1, \dots, \pi_k$ where each bucket avoidance admits a real rectangle expansion across $\pi_j$ (after freezing outside bits),
   $$1 - G_j \;=\; \sum_\ell c_{j,\ell}\, R_{j,\ell} \;+\; \mathrm{err}_j, \qquad L_j := \sum_\ell |c_{j,\ell}|. \tag{6}$$
   (This covers all formula wire-cut-$b$ buckets with $N_j \le K 2^b = 2^{O(t\log m)}$ rectangles and either overlap multiplicity $\le M$ giving $L_j \le (N_j+1)^M, \mathrm{err}_j = 0$, or signed Bonferroni depth $H$ giving $L_j \le (N_j+1)^H, \|\mathrm{err}_j\|_1 = \mathbb{E}[\binom{N_j-1}{H}]$ — with unrestricted individual log-rank $O(t\log m)$ in all $k$ buckets.) Then
   $$\left|\mathbb{E}\!\left[(-1)^{F_{d-2}}\prod_{j=1}^k (1 - G_j)\right]\right| \;\le\; \sum_{j=1}^k \|\mathrm{err}_j\|_1 \;+\; \left(\prod_{j=1}^k L_j\right) d^{2^{-(d-1)}}\, 2^{-h' / 2^d}. \tag{7}$$
3. *(Boosted isolation exponent $\frac{\epsilon}{100+3\epsilon}$):* For constant $k \le 2^{101}$ (at $\delta = \epsilon/100$, or $\delta = \min(\epsilon/100, 1/(d-2))$ for larger constant $k$) and $H = O(\log t)$ with $\sum \|\mathrm{err}_j\|_1 = o(1/t)$, the `64X Loop 4` / `69X Loop 6` simultaneous formula replay (`Tal ECCC TR14-048, Thm 1.2`) runs at **$t = \lfloor r/(C_k H \log^2 m)\rfloor$** (**$\lambda = 1 - o(1)$**), yielding
   $$\mathrm{value} \;=\; n^{-\frac{\delta}{1 + 3\delta} + o(1)} \;=\; n^{-\frac{\epsilon}{100 + 3\epsilon} + o(1)} \quad (k \le 2^{101}), \tag{8}$$
   improving `69X` by **$4\times$** for 2 cuts ($\epsilon/(400+9\epsilon)$) and **$6\times$** for 3 cuts ($\epsilon/(600+13\epsilon)$). *(At growing $k = \lfloor c\log\log r\rfloor$, $h'/2^d = \Omega(r/(k^2(\log k)^2 2^k))$ retains exponential address-cube discrepancy $2^{-r^{1-o(1)}}$ on $F_{d-2}$.)*

*Proof.* **(1)** Apply Cauchy–Schwarz $d - 1$ times duplicating $X_1,\dots,X_{d-1}$ to drop $\psi_1,\dots,\psi_{d-1}$, then bound $|\psi_d| \le 1$ after taking $\mathbb{E}_{X_d}$ inside: the $2^{d-1}$-th power is at most $\mathbb{E}_{v_1,\dots,v_{d-1}} |\mathbb{E}_{X_d}[(-1)^{\Delta_{v_1}\cdots\Delta_{v_{d-1}} F_{d-2}}]|$. Lower-degree monomials cancel or factor out as constants; on $v_1,\dots,v_{d-2} \neq 0$ (complement $\le (d-2)2^{-h'}$), `69X Loop 5` gives cross-rank $\ge h'/2$, so $\Pr_{v_{d-1}}[B(v_{d-1},\cdot) \equiv 0] \le 2^{-h'/2}$, yielding $(d-2)2^{-h'} + 2^{-h'/2} \le d\cdot 2^{-h'/2}$ and `(5)`.
**(2)** Telescope $L^1$ error across the $k$ factors (bounded by $\sum_j \|\mathrm{err}_j\|_1$ since $|1-G_j| \le 1$). Because each $\pi_j$ splits $\{X_1,\dots,X_d\}$ into nonempty $A_j \sqcup B_j$, each rectangle $u(X_{A_j})v(X_{B_j})$ factors into two bounded pieces each missing some $X_m$. Assigning each piece to a missed block merges every $k$-tuple $\prod_j R_{j,\ell_j}$ into one $d$-party cylinder intersection; applying `(5)` gives `(7)`.
**(3)** In `64X (10)–(14)`, $n = \Theta(tmr^2) = m^{1+3\delta+o(1)}$ satisfies $n^{\gamma+1-\epsilon} \le m^{\gamma+1-3\epsilon/4}$ ($9\epsilon/100 < \epsilon/4$) and $O_d(r^d) \le O_d(mr^2)$ since $(d-2)\delta \le 1$; $\prod L_j \le 2^{O(kHt\log m)} \ll 2^{h'/2^d}$ gives `(8)`. $\square$

### Theorem 2.2 (Cubic 2-Unbounded-Bucket Upgrade & Exact Reduction to `NOF3_F3_RigidityHyp`)
1. *(Unconditional cubic 2-unbounded-bucket lemma):* On four size-$h$ blocks $(x,y,z,w)$ with universal cubic $F_1$, let $G_1$ be an unrestricted overlapping OR of total $\mathbb{F}_3$-rank $\le R_1$ across $(x,y)|(z,w)$, and let $U(x,z,w), V(y,z,w) \in [-1,1]$ be arbitrary bounded functions missing $y$ and $x$ respectively (zero message bound). One Cauchy–Schwarz step (cutting `69X (10)`'s exponent $4 \to 2$ and degree $F_2 \to F_1$) gives
   $$\left|\mathbb{E}\big[(-1)^{F_1}(1-G_1) U(x,z,w) V(y,z,w)\big]\right|^2 \;\le\; 2^{-h} + O\!\left(\frac{\log(2+R_1)+\log(2h)}{\sqrt h}\right). \tag{9}$$
2. *(Exact reduction for unrestricted overlapping 3-bisection $\mathbb{F}_3$-rank — Conditional on `NOF3_F3_RigidityHyp`):* In Branch 2 of Theorem 1.1, freeze $D = w_0$ to obtain $(x,y,z) \in (\mathbb{F}_2^h)^3$ with cuts $(x,y)|z$, $(x,z)|y$, $x|(y,z)$. Applying `69X Loop 4`'s ternary squaring $1 - G_j = \mathbb{E}_{\lambda^{(j)}}[1 - \frac{3}{2}\tilde G_j]$ ($\operatorname{rank}_{\mathbb{F}_3}(\tilde G_j) \le R^2$) gives the **pointwise $\mathbb{F}_3$ identity**
   $$(1 - \tilde G_1)(1 - \tilde G_2)(1 - \tilde G_3) \;=\; \sum_{\ell=1}^{L} \alpha_\ell(x,y)\, \beta_\ell(x,z)\, \gamma_\ell(y,z) \pmod 3, \qquad L \le (R^2 + 1)^3. \tag{10}$$
   Moreover, for any trilinear $F_1$, shifts $(a,b,c)$ factor $(-1)^{F_1(x+a,y+b,z+c)\oplus F_1(x,y,z)} = \phi(x,y)\psi(x,z)\omega(y,z)$, so $\mathbb{F}_3$ Vandermonde majority over $O(\eta^{-2})$ trials amplifies correlation $\eta$ to Hamming error $< 1/512$ at 3-party NOF $\mathbb{F}_3$-rank $2^{O(\eta^{-1}(\log L + \log(1/\eta)))}$.
   - **Named Hypothesis `NOF3_F3_RigidityHyp`($\gamma$):** *There is an explicit/universal trilinear $F_1$ on $(\mathbb{F}_2^h)^3$ such that every 3-party NOF $\mathbb{F}_3$-rank $\le 2^{h^\gamma}$ tensor disagrees with $(-1)^{F_1}$ on $> 8^h/512$ entries.*
   - **Consequence:** Under `NOF3_F3_RigidityHyp`($\gamma$), unrestricted overlapping 3-bisection ORs of individual $\mathbb{F}_3$-log-rank $O(t\log m)$ have correlation $O((t\log m + \log h)/h^\gamma)$ with $(-1)^{F_1}$, giving isolation exponent $\frac{\gamma\epsilon}{200 + (4 + \gamma)\epsilon}$ ($\epsilon/(400+9\epsilon)$ at $\gamma = 1/2$).

*Proof.* **(1)** Fix $w$, apply Cauchy–Schwarz over $(x,z)$ dropping $|U| \le 1$ and duplicating $y \to (y_0,y_1)$. On $y_0 \neq y_1$, $V(y_0,z,w)V(y_1,z,w)$ is a convex combination of column signs on $z$, while $G_1(\cdot,y_0;\cdot) \vee G_1(\cdot,y_1;\cdot)$ has total $\mathbb{F}_3$-rank $\le 2R_1$ across $x|z$ and $\Delta_{y_0 \oplus y_1} F_1$ has $\mathbb{F}_2$-rank $\ge h/2$. Apply `69X (8)` (`Cao–Qi–Wang arXiv:2612.21418v1, Thm 1.1`).
**(2)** Expanding $1-\tilde G_1 = \sum f_a(x,y)g_a(z)$, $1-\tilde G_2 = \sum u_b(x,z)v_b(y)$, $1-\tilde G_3 = \sum p_c(x)q_c(y,z)$ regroups each triple as $(p_c(x)f_a(x,y)v_b(y))(u_b(x,z)g_a(z))q_c(y,z)$, proving `(10)`. Trilinearity factors the shift phase into three bivariate factors; entrywise products multiply NOF $\mathbb{F}_3$-rank; `69X Loop 4`'s Vandermonde interpolation amplifies $\eta$ to error $< 1/512$, and $t = \lfloor r^{\gamma/2}/\log^2 r\rfloor$ gives the stated exponent. $\square$

> **Frontier audit:** `NOF3_F3_RigidityHyp` strictly extends 2-party Walsh–Hadamard rigidity (`Cao–Qi–Wang arXiv:2612.21418v1`) to 3-party NOF $\mathsf{MOD}_3\mathsf{P}^{\mathrm{NOF}_3}$. Also `Bucić–He–Lee arXiv:2610.26686v1, Lemma 3` (common-space slice rank) does not discharge it because NOF cylinder factors $\alpha_\ell(x,y)\beta_\ell(x,z)\gamma_\ell(y,z)$ are all bivariate rather than univariate.

---

## Loop 3 · Uniform-Cutoff Tall-Surplus Signed Kernels Past `16/43` to `1/2` & Signed Bonferroni–Chebyshev Blowup Boundary

Return to the depth-2 $\mathsf{AC}^0[p]$ adaptive whole-kernel framework of [69X Loops 1–2](../seam_69x_general_ac0p_kernel_rep_and_arbsplit_wh_rigidity/SEAM_REPORT.md) (prime $p$, sides $\le t$, entry degree $\le \lceil\log^2(t+2)\rceil$, exponential base menu $J \le 2^{C_0 t}$).

### Theorem 3.1 (Sharpened Ratios $4 \to 3$, $8 \to 7$, & Uniform-Cutoff Tall-Surplus Signed Kernels to `1/2` — Unconditional)
1. *(Sharpened geometric schedules):* Retaining $-\frac{1}{2}h_j^2$ (square) and $-h_j^2$ (alternating) in later layers tightens `69X Loop 2`:
   - **Square bases (`69X (3)`):** ratio drops $4 \to 3$ (minimum integer $> 1+\sqrt{3}$), with strict $K = h$ margin $S_1(m) - \frac{1}{2} - \frac{1}{2}S_2(m) = -\frac{3^{-m}}{2} - \frac{1-3^{-2m}}{16} \le -\frac{1}{16}$ for all $m = D - i \ge 0$ (using four fixed tiers $l/h \in \{99/100, 21/20, 6/5, 31/20\}$).
   - **Alternating bases (`69X (5)`):** ratio drops $8 \to 7$ (minimum integer $> 3+\sqrt{10}$), improving the $k = h$ margin $19\times$ from $-2/1875$ to $\frac{7}{48} - \frac{1}{6} = -\frac{1}{48}$, and the exact quadratic row maximum $\max_{\theta\in[0,1]} E_{\mathrm{alt}}(\theta h, \kappa h)/h^2 = \frac{\kappa}{2} + \frac{\kappa^2}{12} - \frac{1}{4}$ ($1 \le \kappa \le 3$) strictly beats `69X`'s $\kappa - \frac{2}{3}$ by $\frac{(5-\kappa)(\kappa-1)}{12} > 0$.
2. *(Uniform-cutoff tall-surplus breakthrough past `16/43` & `2/5` to `1/2`):* Suppose every $a \times d$ base matrix $A$ in an **exponential menu $J \le 2^{C_0 t}$** satisfies the **$\Delta$-surplus test** (realized with constant $4$ by uniform $(d+\Delta) \times d$ matrices and their fair-bit linear hashes as in `69X` line 154) at just **two** tiers:
   $$\mathbb{E} N_p(k_0, l) \;\le\; 8\, p^{-l^2 - \Delta l}, \qquad l \in \big\{h - b,\; \min(d,\, 2 D h)\big\} \quad (l \le d). \tag{11}$$
   Allow arbitrary input-dependent polynomial updates $M = A + E$ of pointwise rank $\le b \le h/4$ and **uniform cutoffs $h_1 = \cdots = h_D = h$** (zero geometric blowup!) across all $D \ge 1$ layers. Whenever
   $$4 D^2 h \;\le\; \Delta \qquad\text{and}\qquad \frac{3}{16}\Delta h \log p \;\ge\; \log(32 J t) + D\log(16 h) + 10\log t, \tag{12}$$
   the depth-$D$ signed kernel tree has joint $L^1$ error $o(t^{-10})$ and signed log-mass $O_p(Dth)$. By `69X (7)` ($n = t^{2+\beta+o(1)}$ for $Dh = t^{\beta+o(1)}$, via `Chattopadhyay–Hatami–Lee–Lovett–Tal–Viola ECCC TR26-208 rev. 1, Thm 1`):
   - **Linear surplus $\Delta = c t$ ($t \times (1-c)t$ bases) & exponential menu $J = 2^{C_0 t}$:** $h = O(1 + b)$ permits **polynomial depth $D = t^\gamma$ ($\gamma < 1/2$)**, yielding **isolation exponent $1/2$** for all $b, D = t^{o(1)}$ (including superlogarithmic $D = (\log t)^C$) and **$\frac{1}{2+\gamma}$** at $D = t^\gamma$ (e.g. $10/21 \approx 0.476$ at $D = t^{1/10}$ and $3/7 \approx 0.429$ at $D = t^{1/3}$, shattering `16/43` and `2/5`).
   - **Sublinear surplus $\Delta = t^\theta$ ($\theta \in [1/2, 1]$) on $J = 2^{C_0 t}$:** $h = \Theta(t^{1-\theta})$, $D = t^{o(1)}$ yields **$\frac{1}{3-\theta}$**, bridging $2/5$ to **$1/2$**.

*Proof.* **(1)** For square bases at $K = h$, later layers contribute $\sum_{a=1}^m (r^{-a} - \frac{1}{2}r^{-2a})h^2$, giving $S_1(m) - \frac{1}{2} - \frac{1}{2}S_2(m) \le -\frac{1}{16}$ at $r = 3$ (while $r = 2$ gives $+1/3 > 0$). For alternating bases, $E_{\mathrm{alt}}(2a, k) = (m-1+a)k - 3a^2 + a - m(m-1)$ ($h=2m$) maximizes at $\theta^* = \min(1, \kappa/3)$, giving $\frac{\kappa}{2} + \frac{\kappa^2}{12} - \frac{1}{4}$ for $1 \le \kappa \le 3$; at $k = h$, later layers have $\kappa_j \ge 3$ and $E_{\mathrm{alt}} \le h_j h - h_j^2$, summing to $\frac{r}{r^2-1}h^2 < \frac{1}{6}h^2$ iff $r \ge 7$ (margin $-\frac{1}{48}h^2$).
**(2)** Let $K := \max_A k_0(A) + b$. On $\{K < h\}$, `(4)` is exact one-hot. On $\{K = k\}$ ($k \ge h$), coalescing up to the first failure layer $i$ leaves $\le D$ layers of cutoff $h$, so pointwise error is $\le 2(16h)^D p^{Dhk}$, while Markov on `(11)` gives $\Pr[K = k] \le 8 J p^{-l(k - b + \Delta)}$ for any tested $l \le k - b$.
- *Subcase 1 ($h \le k \le 2Dh + b$):* Tier $l_1 = h - b \ge \frac{3}{4}h$ gives net exponent $Dhk - l_1(k - b + \Delta) \le Dh(2Dh + b) - \frac{3}{4}h\Delta \le (\frac{1}{2} + \frac{1}{16} - \frac{3}{4})\Delta h = -\frac{3}{16}\Delta h$ by `(12)` ($Db \le \frac{1}{4}Dh \le \frac{1}{16}\Delta$).
- *Subcase 2 ($k > 2Dh + b$):* Tier $l_2 = 2Dh < d$ gives $Dhk - 2Dh(k - b + \Delta) = -Dhk - 2Dh(\Delta - b) \le -\frac{3}{2}Dh\Delta \le -\frac{3}{16}\Delta h$.
Summing over $\le 2t$ values of $k$ gives error $\le 32 J t (16h)^D p^{-\frac{3}{16}\Delta h} \le t^{-10}$ by `(12)`, with log-mass $O_p(Dth)$. $\square$

### Theorem 3.2 (Signed Kernel–Bonferroni/Chebyshev Composition & 3-Regime Blowup Boundary — Unconditional)
Let $V(x) = \bigvee_{i=1}^s T_i(x) = \mathbf{1}[N(x) \ge 1]$ ($N = \sum_{i=1}^s T_i$) be an arbitrarily correlated list of private depth-2 $\mathsf{AC}^0[p]$ predicates (signed log-mass $\le M$, pin degree $\le \log^2 t$) at leaves of a signed kernel tree $\mathcal{T}$ (log-mass $L_{\mathcal{T}}$, error $\epsilon_{\mathcal{T}}$).
1. *(Exact Bonferroni identity & capacity-wall bypass to $1/2$):* For $V_H(x) := \sum_{r=1}^H (-1)^{r-1}\binom{N(x)}{r}$, every $N(x) \ge 1$ and $H \ge 0$ obey
   $$V(x) - V_H(x) \;=\; (-1)^H \binom{N(x) - 1}{H} \;\; (0 \text{ at } N=0), \qquad \|V - V_H\|_{L^1} \;=\; \mathbb{E}\!\left[\binom{N(x) - 1}{H}\right]. \tag{13}$$
   Conjunction expansion has log-mass $\le H\log(1 + s 2^M)$. On `69X Loop 1`'s capacity-wall instance ($q = 1 - 2^{-1/s}$, $M \le t$), $H = \lceil 4\log t / \log\log t \rceil$ gives error $\le (\ln 2 + o(1))^H / H! = o(1/t^2)$ and log-mass $O(t\log t / \log\log t) = t^{1+o(1)}$, bypassing $2^{-\alpha} - 1/2$ at **exponent $1/2$**.
2. *(Exact three-regime signed $L^1$-blowup boundary for correlated lists):*
   - **Regime 1 (Light / sub-Poisson tail):** $\mathbb{E}[\binom{N-1}{H}] = o(1/t)$ at $H = O(\frac{\log t}{\log\log t}) \implies$ Bonferroni stays at $t^{1+o(1)}$ (exponent **$1/2$**).
   - **Regime 2 (Pointwise capped overlap $N(x) \le k$):** On $\{N = k\}$ of probability $\delta \ge 1/t$, Bonferroni at any $H < k$ explodes to error $\ge \delta\binom{k-1}{H}$. Replacing $V_H$ by discrete Chebyshev
     $$P_H^*(N) \;:=\; 1 - \frac{T_H\!\left(\frac{k + 1 - 2N}{k - 1}\right)}{T_H\!\left(\frac{k + 1}{k - 1}\right)}, \qquad \max_{1 \le n \le k} |1 - P_H^*(n)| \;\le\; \frac{1}{T_H\!\left(\frac{k+1}{k-1}\right)} \;\le\; 2 e^{-2 H / \sqrt{k}}, \tag{14}$$
     drops degree $k \to H = \lceil\sqrt{k}\ln(2t^2)\rceil$, keeping log-mass $O(\sqrt{k}(M + \log(sk))\log t)$ inside $p^{O(t h_1)}$ whenever $\sqrt{k}\log t = O(h_1)$ (exponent $\frac{1}{2+\beta}$ at $k = t^{2\beta}$).
   - **Regime 3 (Uncapped heavy overlap or tail leak beyond $k$):** By Paturi / Ehlich–Zeller, approximating $\mathbf{1}[N \ge 1]$ on $\{0,\dots,k\}$ needs degree $H = \Omega(\sqrt{k})$, forcing conjunction log-mass $\Omega(\sqrt{k}\cdot t) \gg t h_1$ for $k \gg h_1^2$; any unclipped tail mass $\delta_0$ at $M_0 > k$ explodes $P_H^*(M_0)$ by $\Theta((2M_0/k)^H)$.

*Proof.* **(1)** Pascal induction on $H$ gives $\sum_{r=0}^H (-1)^r \binom{n}{r} = (-1)^H \binom{n-1}{H}$ for all $n \ge 1$.
**(2)** On $1 \le n \le k$, $\frac{k+1-2n}{k-1} \in [-1,1]$ while $z_0 = \frac{k+1}{k-1}$ gives $z_0 + \sqrt{z_0^2 - 1} = \frac{\sqrt{k}+1}{\sqrt{k}-1} > e^{2/\sqrt{k}}$, so $T_H(z_0) > \frac{1}{2}e^{2H/\sqrt{k}}$. Expanding $P_H^*(N)$ in $\{\binom{N}{r}\}_{r=1}^H$ has coefficient sum $\le (Ck)^H$ (preserving pin degree via `69X` line 144). Outside $[1, k]$, $|T_H(z)| \ge \frac{1}{2}(|z|+\sqrt{z^2-1})^H$. $\square$

---

## Loop 4 · Mandatory Cross-Lane Transfer `TRY 69W.rightquant → 70X.signedkern` (`STOP`)

### Proposition 4.1 (Unconditional `STOP` for `69W.rightquant → 70X.signedkern`)
Neither ingredient of [69W Theorem 5.1](../seam_69w_dense_catalan_capp_and_constd_entropy_rank/SEAM_REPORT.md) transfers to `70X.signedkern` across `69X Loop 1`'s capacity wall:
1. *(Exact $\mathbb{F}_p$-degree explosion of right-endpoint interval indicators):* `69W (13)` makes interval indicators $\mathbf{1}[A(x_L) \in I_k]$ free rank-1 left vectors across $(x_L, x_R)$. In `70X.signedkern`, every atom must be a conjunction of degree-$O_p(\log^2 T)$ $\mathbb{F}_p$-equations (`69X` line 147). Even on $s$ independent bits $y_i \in \{0,1\}$, $\mathbf{1}[\sum_{i=1}^s y_i \ge 2] = \sum_{k=2}^s (-1)^k (k-1) e_k(y)$ has **exact $\mathbb{F}_p$-degree $s$** whenever $p \nmid (s-1)$ (at $s=5, p=3$: degree **$5$**, nonzero levels `(2:10, 3:10, 5:1)`) and Razborov–Smolensky approximate $\mathbb{F}_p$-degree $\Omega(\sqrt{s}) \gg \log^2 T$; moreover, general word matrices $M_i(x)$ do not split additively as $A(x_L) + B(x_R)$.
2. *(Microscopic OR margin & $\zeta^{-1/2}$-blowup of `69W (14)`):* On `69X Loop 1`'s OR ($S = N - \frac{1}{2}$, $W_+ = s$), $\ge 84\%$ of mass sits at $|S|/W_+ = \frac{1}{2s}$, forcing `69W (14)` degree $K = \Omega(s/\sqrt{\zeta}) = \Omega(st)$ for $L^1$ error $o(1/t)$ ($\zeta = o(1/t^2)$). Even at macroscopic margin $\delta = 1/4$, `69W (14)`'s $1/(k|z|)$ tail forces $K = \Omega(t)$ and signed log-mass $\Omega(t^2)$.
3. *(Exact finite separation on $N \sim \mathrm{Bin}(6, 1/6)$):* Even at higher degree $5$ (`P_5(z) = (15/7)z - (40/21)z^3 + (16/21)z^5`, `H_5 = (1+P_5)/2`) and tighter scaling $z = (N - 1/2)/6$, `69W (14)` incurs exact $L^1$ error $\frac{5473147823}{15237476352} \approx 0.3592$, **$33\times$ worse** than degree-$3$ Bonferroni's $\frac{505}{46656} \approx 0.0108$.

*Proof.* $\mathbf{1}[\sum y_i \ge 2] = 1 - \prod_i(1-y_i) - \sum_i y_i\prod_{j\neq i}(1-y_j) = \sum_{k=2}^s (-1)^k (k-1) e_k(y)$ has top coefficient $(-1)^s(s-1) \not\equiv 0 \pmod p$ iff $p \nmid (s-1)$. Parts **(2)–(3)** follow from `69W (14)` and [probe_seam70x.py](probe_seam70x.py). $\square$

---

## Replay, Exact Witnesses, and Mutation Audit

Run from repository root pinned to Core 4:

```sh
p=rhofloor/sketches/blueprints/seam_70x_three_bisections_and_signed_kernel_ac0p/probe_seam70x.py
taskset -c 4 python3 -B "$p"
taskset -c 4 python3 -O -W error -B "$p"
taskset -c 4 ./tools/mutate "$p" --data-checks --check-opt
taskset -c 4 ./tools/mutate "$p" --seed 70 --limit 8 --check-opt
```

* **Hygiene & parity:** [probe_seam70x.py](probe_seam70x.py) (`18,957` bytes, `0.027 s`, SHA-256 `4931c07b898b793f56658e4481c97b5cb5d8444872208c5b330ffb04b1d3ddcb`) uses zero `assert`s and zero floats (`Fraction`/`int` only). Both baselines exit `0` with empty stderr and byte-identical `493`-byte stdout of SHA-256 `c5fdc1696f8252eeaf7c739d5c6f7eb9c9949f01e38043ead2fcd68bad575ce0`.
* **Exact witnesses (`8` records, `79` scalar coordinates):** `dichotomy` (`176` profiles on $r=12$, min gap `1`, `2` tight); `quad_barrier` ($F_0$ full Cut-1 $\mathbb{F}_3$-rank `16`, bias `-1/16`, $Q_1,Q_2,Q_3$ ranks `(2,2,2)`, `48` zeros, avoidance `3/16`, sign `7/16`); `k_split` ($k=4$ witness max $d_H = 3$, positive survival margins `(3/8, 1/8, 7/16, 1/16, 15/32, 1/32)` for $k \in \{2,3,4,7,8,15\}$); `cubic_nof` ($\mathrm{GIP}_3$ BNS `9/16`, `64/64` NOF product & shift identities, CS `1/256 <= 3/32`); `ratios` (square $r=3 \le -1/16$ vs $r=2$ `+1/3`, alt $r=7$ `-1/48` vs $r=6$ `+1/210`, quadratic gains `(19/300, 7/48, 1/4)`); `tall_uniform` (`4,096` $4\times 3$ matrices, moments `(1, 7/16, 7/256, 1/4096)`, uniform-cutoff margins `-1344, -34784 <= -768`); `bonf_cheb` (`84` identities, light `505/46656`, capped `35/4` vs `343/3186`, tail `114607/1593`); `stop_69w` ($\mathbb{F}_3$-degree `5`, `69W` deg-5 error `5473147823/15237476352`, floor ratio `33`).
* **Mutation kills:** `--data-checks --check-opt` scored **79/79 `TARGETED`** in both modes; `--seed 70 --limit 8 --check-opt` scored **8/8 `KILLED_EXC`** in both modes from `1,420` AST candidates (`0` survived).
