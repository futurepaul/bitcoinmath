# Seam 72F · Depth-$\Delta$ `AC^0` & size-bounded $\mathrm{MAJ}_3^{\circ t}$ past $2k/3$, tilted Hellinger Lyapunov & sandwich-duality barriers, fan-out-1 non-monotone $B_2$ $\Omega(N^{9/4}/\log^{23}N)$, and `STOP 71W.gatefree → 72F.b2gamma2`

Stage 1, base `f72961a`, CPU Core 6. [Exact rational replay](probe_seam72f.py). Binary logs ($\log = \log_2$, $\ln$ natural), $N = 2^k, D = N/2$. Unconditional proofs, cited external results (`github.com/openai/math` `#119`, `Hexagon:2612.04433v1`, Reichardt–Špalek `STOC 2008` / Reichardt `SODA 2011`), transfer verdicts, and open boundaries are separated explicitly.

[66F]: ../seam_66f_closing_twothirds_universal_comp_and_b2_past_privacy/SEAM_REPORT.md
[68F]: ../seam_68f_cat0_tensor_comp_and_uncapped_b2/SEAM_REPORT.md
[69F]: ../seam_69f_below_delta_third_and_capfree_b2_budget/SEAM_REPORT.md
[70F]: ../seam_70f_breaking_twothirds_and_joint_b2_cover/SEAM_REPORT.md
[71F]: ../seam_71f_sperner_cheb_comp_and_b2_wire_entropy/SEAM_REPORT.md
[71W]: ../seam_71w_mediantree_gamma2_rank_and_basuhopkins_entropy/SEAM_REPORT.md

| Target | Headline Result & Verdict |
|---|---|
| **A.1 · Read-once depth-$\Delta$ `AC^0`** (`Thm 1.1`) | **Unconditional:** Orthogonal block-telescoping of $P_u = \Pi_{\le d_{\ell-1}}^{\mathbb P} g_u$ bounds $\|\Pi_{>w_0 d_{\mathrm{cl}}^\Delta}^{\mathbb P_{z,t}} T\|_{L^2}^2 \le M_{\mathrm{gates}}(e^{1/6}/2)^{d_{\mathrm{cl}}}$ with zero Hölder blowup. Every $\Delta = O(1)$ read-once `AC^0` syndrome ($M_{\mathrm{gates}} \le 2^{k^{C_m}}, w_0 \le C_w k$) collapses to **$3/4$** ($\delta = 0$), and $\Delta \le \lfloor\frac{\delta k}{\log_2 d_{\mathrm{cl}}}\rfloor$ ($\delta < 1/3$, $\Delta = O(k/\log k)$) **breaks $2/3$** to $\frac{3-\delta}{4}k$. |
| **A.2 · Tilted $\mathrm{MAJ}_3^{\circ t}$ Lyapunov & $> 2k/3$** (`Thm 1.2`) | **Unconditional (`#119` kernel repurposed, Reichardt–Špalek cited):** Biased GFs obey $2\,\mathrm{Var}_{\mathbb P}(\mathrm{MAJ}_3) - I^{\mathbb P}(\mathrm{MAJ}_3) = \frac12\prod_{a<b}(1 - m_a m_b) \ge 0$ (ratio $\uparrow 2$), while $\phi(m) = \sqrt{1-m^2}$ + a 5-simplex certificate prove **$\sup_{\mathbb P} I^{\mathbb P}(\mathrm{MAJ}_3^{\circ t}) = (3/2)^t$** across all product tilts. Size-bounded De Morgan pieces ($5^t \le C_1 s$, even over `Thm 1.1` leaves) **break $2/3$ unconditionally to $v_* = \frac{3}{4+\log_5 2} \approx 0.6771 > \frac23$**. |
| **A.3 · Sandwich duality & $h_i$-energy** (`Thm 1.3`) | **Unconditional:** $W_{\le d}(\mathrm{MAJ}_3^{\circ t}) \le 8(d/(3/2)^t)^{\log_{3/2}(4/3)}$ + duality $\mathbb E_U[U_+ + U_-] \ge 2 - B_0\sqrt{W_{\le d}(f)} - 2\eta_2$ force $\mathbb E_U[U_+ + U_-] \ge 2 - o(1)$ on **every** $[0,B_0]$ tilted-$L^2$ degree-$d$ sandwich for $d = o((3/2)^t)$, isolating **retained-$h_i$ weighted energy** ($\sum_i h_i\mathrm{Inf}_i^{\mathbb P}(\mathrm{MAJ}_3^{\circ t}) \le (5/2)^t = L^{0.5693} \ll L$ vs. $\mathrm{PAR}_{\sqrt L} = L$) as the exact non-degree mechanism for unrestricted $> 2/3$. |
| **B · Fan-out-1 non-monotone $B_2$** (`Thms 2.1–2.2`) | **Unconditional:** LCA 2-hole Steiner cutting + Khrapchenko lift [71F, Thm 4.2][71F] past payload-monotonicity: **$L_f = \Omega(N^{9/4}/\log^{23}N)$** for $K_{\oplus,\neg}^{\mathrm{pay}}(f) \le \frac{\sqrt N}{128}$ globally ($\Omega(\frac{N^{9/4}}{\sqrt{K_{\max}+1}\log^{23}N})$ per piece), and **$L_f = \Omega(\frac{N^{9/4}}{(\kappa(K_{\oplus,\max}+1))^{1/4}\log^{23}N})$** with **unrestricted negations** ($\omega(N^2/\log N)$ for $\kappa(K_{\oplus,\max}+1) \ll N/\log^{88}N$). **Sharp:** $K = \lceil\sqrt N\rceil - 1$ `XOR`s over monotone slices hit $I_P = \Omega(N)$. |
| **C · `TRY 71W.gatefree → 72F.b2gamma2`** (`Thm 3.1`) | **Unconditional `STOP` (`STOP 71W.gatefree → 72F.b2gamma2`):** On $[N]^k \times I_\alpha$, `71W Thm 1.1–1.2` gives identical $\|A\|_* = \gamma_2 = \|\cdot\|_{\pm 1\text{-rect}} = 1$ (MSE-$2^{-b}$ rank $0$) for $M = 2^b$ shares and $M = 1$ covers; on $[N]^k \times \{0,1\}^N$, **one binary wire** $w_1(X,P)$ multiplexing $2^b$ overlapping parities ($\sum_u \mu_P = 2^{b-1} \gg 1$) blows up to $\|A_{(-1)^{w_1}}\|_* = \gamma_2((-1)^{w_1}) = 2^{b/2}$ and $\operatorname{rank}_\zeta^{L^2} = \lceil(1-\zeta)2^b\rceil$. |

---

## Loop 1 · Depth-$\Delta$ read-once `AC^0` to $3/4$, tilted $\mathrm{MAJ}_3^{\circ t}$ Hellinger Lyapunov & $> 2k/3$ pieces, and the sandwich-duality barrier

Use [68F, Loops 2–3][68F] and [71F, Lemma 1.1][71F] parameters on $[D]^m$ ($D = N/2$, $0 \le \delta \le 1/3$, $p = \lfloor\sqrt k\rfloor$, $v = (3-\delta)/4$, $\gamma = (1-\delta)/2$, $s = 2^{\lfloor vk\rfloor - C_0 p}$, $H = 2^{\lfloor\gamma k\rfloor}$, $\mathbb P_{z,t} = \prod_{i=1}^m \rho_i^{(t)}$, $\rho_i^{(t)}(x) = \frac{1 + t z_i g(x)}{D}$).

### Theorem 1.1 (Unconditional Orthogonal-Cluster Depth-$\Delta$ Read-Once `AC^0` Composition to $3/4$ and Growing-Depth $> 2/3$)
*Fix $C_w, C_m \ge 1$ and $0 \le \delta \le 1/3$. Suppose after heavy-row fixing $f_j(X) = L_{j, Z(X)}(X)$ ($Z(X) \in \{0, 1\}^r, r = O(1)$), where $L_{j,\sigma}$ meets [71F, Lemma 1.1][71F] at degree $d_0 = k^C N^\delta$ and each $Z_q(X)$ (or $f_j$ at $d_0 = 0$) is a read-once $\{\wedge, \vee, \neg\}$ tree $T$ of alternation depth $\Delta \ge 1$ and $M_{\mathrm{gates}} \le 2^{k^{C_m}}$ internal gates over pairwise row-disjoint leaf predicates of row width $\le w_0 \le C_w k$. Put $d_{\mathrm{cl}} := \lceil 8(300 p\ln N + \ln(M_{\mathrm{gates}} + 2))\rceil = \Theta(k^{3/2} + \ln(M_{\mathrm{gates}} + 2))$. For every tilt $(z, t)$ ($t \in [0, 1 - N^{-4}]$),*
$$
 \big\|\Pi_{> w_0 d_{\mathrm{cl}}^\Delta}^{\mathbb P_{z,t}} T\big\|_{L^2(\mathbb P_{z,t})}^2 \;\le\; M_{\mathrm{gates}}\Big(\frac{e^{1/6}}{2}\Big)^{d_{\mathrm{cl}}} \;\le\; N^{-240 p}. \tag{1}
$$
*Hence w.p. $1 - o(1)$ over uniform $g$ simultaneously for all $m \ge 1$:* **(1)** *every $\Delta = O(1)$ read-once `AC^0` syndrome collapses to degree $O(w_0(k^{3/2}+\ln M_{\mathrm{gates}})^\Delta)$, giving $\log T \ge m + \frac{3-\delta}{4}k - O(\sqrt k)$ (**$3/4$** when $d_0 = k^{O(1)}$, bypassing read-once `AC^0`'s $\widetilde{\deg}_{1/3} = \Theta(\sqrt s)$ $L^\infty$ wall);* **(2)** *growing depth $\Delta \le \lfloor\frac{\delta k}{\log_2 d_{\mathrm{cl}}}\rfloor$ ($\delta < 1/3$, $\Delta = O(k/\log k)$ at $M_{\mathrm{gates}} \le 2^{k^{O(1)}}$) breaks $2/3$ unconditionally to $\frac{3-\delta}{4}k$.*

*Proof.* Fix $\mathbb P = \mathbb P_{z,t}$, $Q_{\max} := d_{\mathrm{cl}}/6$, and $d_\ell := w_0 d_{\mathrm{cl}}^\ell$ ($0 \le \ell \le \Delta$). Induct bottom-up on gate height $\ell \ge 1$ ($\|\Pi_{>d_0}^{\mathbb P} g_u\|_{L^2}^2 = 0$ at leaves). By complementation ($\|\Pi_{>d}^{\mathbb P}(1 - g)\|_{L^2} = \|\Pi_{>d}^{\mathbb P} g\|_{L^2}$), take $g_w = \prod_{u \in \mathrm{Ch}(w)} g_u$ at height $\ell$, where $\{g_u\}$ live on disjoint row blocks $\{R_u\}$ with $q_u := \Pr_{\mathbb P}[g_u = 0]$ and $\mu_u := 1 - q_u$. If $\sum_{u \in \mathrm{Ch}(w)} q_u > Q_{\max}$, $\|\Pi_{>d_\ell}^{\mathbb P} g_w\|_{L^2}^2 \le \prod_u(1 - q_u) \le e^{-Q_{\max}} \le (e^{1/6}/2)^{d_{\mathrm{cl}}}$.

Else $\sum_u q_u \le Q_{\max}$. Put $P_u := \Pi_{\le d_{\ell-1}}^{\mathbb P_{R_u}} g_u$, $X_u := g_u - \mu_u$, $Y_u := P_u - \mu_u$, and $E_u := X_u - Y_u = \Pi_{>d_{\ell-1}}^{\mathbb P_{R_u}} g_u$, so $\mathbb E_{\mathbb P}[X_u] = \mathbb E_{\mathbb P}[Y_u] = 0$ and $\|Y_u\|_{L^2}^2 + \|E_u\|_{L^2}^2 = \|X_u\|_{L^2}^2 = q_u(1 - q_u)$. In $g_w = \sum_{S \subseteq \mathrm{Ch}(w)}(\prod_{u \notin S}\mu_u)\prod_{u \in S} X_u$, the tail $|S| > d_{\mathrm{cl}}$ has squared $L^2$ norm $\le 2^{-d_{\mathrm{cl}}}\prod_u(1 + q_u) \le (e^{1/6}/2)^{d_{\mathrm{cl}}}$. Set $A_w := \sum_{|S| \le d_{\mathrm{cl}}}(\prod_{u \notin S}\mu_u)\prod_{u \in S} Y_u$ ($\deg_{\mathrm{row}} A_w \le d_{\mathrm{cl}} d_{\ell-1} = d_\ell$). By independence and zero mean across disjoint $R_u$, $D_S := \prod_{u \in S} X_u - \prod_{u \in S} Y_u$ are **pairwise $\mathbb P$-orthogonal** across $S$ and satisfy $\|D_S\|_{L^2}^2 = \prod_{u\in S}\|X_u\|_{L^2}^2 - \prod_{u\in S}\|Y_u\|_{L^2}^2 \le \sum_{v \in S}\|E_v\|_{L^2}^2\prod_{u \in S\setminus\{v\}} q_u(1 - q_u)$. Since $\mu_u^2 + q_u(1 - q_u) = 1 - q_u \le 1$,
$$
 \sum_{|S| \le d_{\mathrm{cl}}}\!\Big(\prod_{u \notin S}\mu_u^2\Big)\|D_S\|_{L^2(\mathbb P)}^2
 \;\le\; \sum_{v \in \mathrm{Ch}(w)}\|E_v\|_{L^2}^2 \prod_{u \ne v}\big(\mu_u^2 + q_u(1 - q_u)\big)
 \;\le\; \sum_{v \in \mathrm{Ch}(w)}\|E_v\|_{L^2(\mathbb P)}^2. \tag{2}
$$
Thus $\|\Pi_{>d_\ell}^{\mathbb P} g_w\|_{L^2}^2 \le \|g_w - A_w\|_{L^2}^2 \le (e^{1/6}/2)^{d_{\mathrm{cl}}} + \sum_{v \in \mathrm{Ch}(w)}\|\Pi_{>d_{\ell-1}}^{\mathbb P} g_v\|_{L^2}^2$. Summing over $M_{\mathrm{gates}}$ gates proves `(1)`, and [71F, Lemma 1.1][71F] finishes. $\square$

### Theorem 1.2 (Biased $\mathrm{MAJ}_3^{\circ t}$ Recurrence, Repurposed `#119` Hellinger Lyapunov Cap $\sup_{\mathbb P} I^{\mathbb P}(\mathrm{MAJ}_3^{\circ t}) = (3/2)^t$, & Size-Bounded $\mathrm{MAJ}_3^{\circ t}$ Past $2k/3$)
*Let $f_t := \mathrm{MAJ}_3^{\circ t} : \{-1, 1\}^{3^t} \to \{-1, 1\}$ ($n = 3^t, L = 5^t$) under **any** product law $\mathbb P = \prod_{u=1}^{3^t}\rho_u$ with leaf means $m_u = \mathbb E_{\mathbb P}[Z_u] \in [-1, 1]$ ($G_v^{\mathbb P}(\rho) := \sum_{j=0}^{3^h}\rho^j W_j^{\mathbb P}(Y_v)$, $I^{\mathbb P}(Y_v) := (G_v^{\mathbb P})'(1)$).*
1. *(Biased Efron–Stein recurrence & three-factor identity — Unconditional):* *At every $\mathrm{MAJ}_3$ gate $v$ with child means $(m_1, m_2, m_3)$ ($m_v = \frac{m_1+m_2+m_3-m_1m_2m_3}{2}$, $\mathrm{Var}_{\mathbb P}(Y_v) = 1 - m_v^2$),*
$$
 4 G_v^{\mathbb P}(\rho) = \sum_{a=1}^3 G_a^{\mathbb P} + 2\!\sum_{a<b}\! m_a m_b - 2\!\sum_{\{a,b,c\}}\! G_a^{\mathbb P} m_b m_c + G_1^{\mathbb P} G_2^{\mathbb P} G_3^{\mathbb P}, \qquad
 I^{\mathbb P}(Y_v) = \sum_{\{a,b,c\}} \frac{1 - m_b m_c}{2}\,I^{\mathbb P}(Y_a), \tag{3}
$$
   *and depth-$1$ tilted influence $I_1^{\mathbb P}(m) := \sum_{\{a,b,c\}}\frac{1-m_b m_c}{2}(1 - m_a^2)$ obeys the **exact factorization***
$$
 2\,\mathrm{Var}_{\mathbb P}(\mathrm{MAJ}_3) - I_1^{\mathbb P}(m_1, m_2, m_3) \;=\; \frac{1}{2}(1 - m_1 m_2)(1 - m_1 m_3)(1 - m_2 m_3) \;\ge\; 0 \qquad \forall m \in [-1, 1]^3, \tag{4}
$$
   *giving $I^{\mathbb P}(f_t) \le 2^t\,\mathrm{Var}_{\mathbb P}(f_t)$ and sharp single-gate ratio $\frac{I_1^{\mathbb P}}{\mathrm{Var}_{\mathbb P}} = \frac{6}{4 - m^2} \uparrow 2$ as $m_1 = m_2 = m_3 = m \to \pm 1$.*
2. *(Exact Hellinger Lyapunov cap — Unconditional; `openai/math #119` cited for context):* *With $\phi(m) := \sqrt{1 - m^2}$, every $m \in [-1, 1]^3$ obeys*
$$
 \sum_{\{a,b,c\}} \frac{1 - m_b m_c}{2}\,\phi(m_a) \;\le\; \frac{3}{2}\,\phi(m_v), \qquad\text{so}\qquad \sup_{\mathbb P} I^{\mathbb P}\big(\mathrm{MAJ}_3^{\circ t}\big) \;=\; \Big(\frac{3}{2}\Big)^t \qquad \Big(I^{\mathbb P}(f_t) \le \Big(\frac{3}{2}\Big)^t\sqrt{1 - (\mathbb E_{\mathbb P}[f_t])^2}\Big). \tag{5}
$$
3. *(Size-bounded $\mathrm{MAJ}_3^{\circ t}$ compositions past $2k/3$ — Unconditional, citing Reichardt–Špalek `STOC 2008, Thm 4.3`):* *If after heavy-row fixing $f_j(X)$ is an $O(1)$-state combination of syndromes $\mathrm{MAJ}_3^{\circ t}(g_1(X), \dots, g_{3^t}(X))$ of De Morgan size $5^t \le C_1 s$ over pairwise row-disjoint $\Delta = O(1)$ read-once `AC^0` leaves $g_u$ (`Theorem 1.1`, $w_0 \le C_w k$), then w.p. $1 - o(1)$ over uniform $g$ simultaneously for all $m \ge 1$,*
$$
 \log T \;\ge\; m + v_* k - O(\sqrt k), \qquad v_* \;:=\; \frac{3}{4 + \log_5 2} \;=\; 0.677097\dots \;>\; \frac{2}{3} \qquad \Big(\frac{677}{1000} < v_* < \frac{678}{1000}\Big). \tag{6}
$$

*Proof.* **(1)** Evaluating $G_v^{\mathbb P}(\rho) = \mathbb E_{(X,X')\sim_\rho\mathbb P}[Y_v(X)Y_v(X')]$ on $Y_v = \frac{Y_1+Y_2+Y_3-Y_1Y_2Y_3}{2}$ via $\mathbb E[Y_a Y'_a] = G_a^{\mathbb P}(\rho)$ and $\mathbb E[Y_a Y'_b] = m_a m_b$ ($a \ne b$) yields `(3)`. With $e_1 = \sum m_a, e_2 = \sum_{a<b} m_a m_b, e_3 = m_1 m_2 m_3$, expanding $2 I_1^{\mathbb P} = 3 - e_1^2 + e_2 + e_1 e_3$ and $4(1 - m_v^2) = 4 - (e_1 - e_3)^2$ gives $4(1 - m_v^2) - 2 I_1^{\mathbb P} = 1 - e_2 + e_1 e_3 - e_3^2 = \prod_{a<b}(1 - m_a m_b) \ge 0$, proving `(4)` and $I^{\mathbb P}(f_t) \le 2^t\mathrm{Var}_{\mathbb P}(f_t)$ by induction from $I^{\mathbb P}(Z_u) = 1 - m_u^2$.

**(2)** Since $1 - m_u^2 \le \phi(m_u)$, induction reduces `(5)` to $\sum_{\{a,b,c\}}(1 - m_b m_c)\sqrt{1 - m_a^2} \le 3\sqrt{1 - m_v^2}$. Cauchy–Schwarz on $\sqrt{1 - m_b m_c}\cdot\sqrt{(1 - m_b m_c)(1 - m_a^2)}$ bounds the squared left side by $S_1\cdot(2 I_1^{\mathbb P})$ ($S_1 := 3 - e_2 \ge 0$), and
$$
 4 Q(m) \;:=\; 4\big(9(1 - m_v^2) - S_1\cdot 2 I_1^{\mathbb P}\big) \;=\; 4 e_2^2 - 4 e_1(e_1 - e_3) e_2 + 3(e_1 - e_3)(e_1 + 3 e_3). \tag{7}
$$
By $Q(-m) = Q(m)$ and $S_3$-symmetry, take $e_1 \ge 0$. Every such $m \in [-1, 1]^3$ up to permutation lies in one of five barycentric simplices ($x_0, x_1, x_2, x_3 \ge 0, \sum x_q = 1$): **(S1)** $(x_0+x_1+x_2, x_0+x_1, x_0)$; **(S2)** $(x_0+x_1+x_2, x_0+x_1, -x_0)$; **(S3)** $(x_0+x_1+x_2, x_0, -(x_0+x_1))$; **(S4)** $(\frac{x_0}{2}+x_1+x_2, \frac{x_0}{2}+x_1, -(x_0+x_1+x_2))$; **(S5)** $(x_0+x_1+x_2, -x_0, -x_1)$. Homogenizing `(7)` to degree $6$ via $\sum x_q = 1$, all $5 \times 84 = 420$ coefficients are nonnegative rationals (minima $0$; sums $14764, 8604, 4716, 60867/16, 2835$), proving $Q \ge 0$ and `(5)`.

**(3)** Reichardt–Špalek (`STOC 2008, Thm 4.3`) gives multilinear $P_t$ of degree $D_0 = O(2^t)$ with $\|P_t - f_t\|_\infty \le 1/3$. Composing $\frac34 P_t \in [-1, 1]$ with [71F, Lemma 2.1][71F]'s $M_{r_0}$ ($r_0 = \lceil 500 pk\rceil$) yields multilinear $Q_t : \{-1, 1\}^{3^t} \to [-1, 1]$ of degree $D_t = O(k^{3/2} 2^t)$ with $\|Q_t - f_t\|_\infty \le N^{-130p}$. Put $y_u := 2 g_u - 1$ ($m_u = \mathbb E_{\mathbb P}[y_u], \sigma_u = \sqrt{1 - m_u^2}$). Pinning $y_u \leftarrow \operatorname{sgn}(m_u)$ on $B_{\mathrm{det}} := \{\sigma_u^2 < N^{-260p}\}$ costs $\le 2\sqrt{3^t N^{-260p}} \le N^{-125p}$ in $L^2(\mathbb P)$. Expanding $Q_t^{\mathrm{pin}}(y) = \sum_{|S|\le D_t} c_{S,\mathbb P}\prod_{u\in S}\frac{y_u - m_u}{\sigma_u}$ ($\sum_S c_{S,\mathbb P}^2 \le 1$) and substituting $P_u = \Pi_{\le w_0 d_{\mathrm{cl}}^\Delta}^{\mathbb P} g_u$ (`Theorem 1.1` with $\|g_u - P_u\|_{L^2}^2 \le N^{-600p}$, normalized error $\|E'_u\|_{L^2}^2 \le 4 N^{-340p}$) telescopes $\mathbb P$-orthogonally across $S$ to squared $L^2(\mathbb P)$ error $\le 4 D_t N^{-340p} \le N^{-300p}$ at row degree $k^{O(1)} s^{\log_5 2}$. Setting $\delta = v_*\log_5 2$ in $v_* = \frac{3-\delta}{4}$ gives `(6)` ($5^{292} > 2^{677}$ and $2^{113} > 5^{48}$). $\square$

### Theorem 1.3 (Sharp Low-Degree Decay, Sandwich Duality Barrier on $\mathrm{MAJ}_3^{\circ t}$, & $h_i$-Weighted Energy Separation — Unconditional)
1. *(Exact-exponent low-degree decay):* *For all $t, d \ge 1$,*
$$
 W_{\le d}\big(\mathrm{MAJ}_3^{\circ t}\big) \;\le\; 8\!\left(\frac{d}{(3/2)^t}\right)^{\log_{3/2}(4/3)} \qquad \Big(\gamma_* := \log_{3/2}(4/3) \approx 0.7095,\;\; W_1(f_t) = (3/4)^t = \big((3/2)^{-t}\big)^{\gamma_*}\Big). \tag{8}
$$
2. *(Universal one-sided sandwich duality barrier):* *For any balanced $f : \mathcal X \to \{-1, 1\}$ ($\mathbb E_U[f] = 0$) and any $U_+, U_- : \mathcal X \to [0, B_0]$ satisfying $U_\pm \ge \mathbf 1[f = \pm 1]$ and $\|\Pi_{>d}^U U_\pm\|_{L^2(U)} \le \eta_2$,*
$$
 \mathbb E_U[U_+ + U_-] \;\ge\; 2 - \big\langle U_+ - U_-,\; f\big\rangle_{L^2(U)} \;\ge\; 2 \;-\; B_0\sqrt{W_{\le d}(f)} \;-\; 2\eta_2. \tag{9}
$$
   *Hence on $f_t = \mathrm{MAJ}_3^{\circ t}$ at **every** $d = o((3/2)^t)$ (blocking $\delta = 0$ / $3/4$ for $t = \omega(\log k)$ and blocking $d \ll N^{1/3}$ on unbounded syndromes with $(3/2)^t \ge N^{1/3}$), every bounded one-sided tilted-$L^2$ degree-$d$ sandwich ([71F, Lemmas 1.1 & 2.1][71F]) degenerates to $\mathbb E_U[U_+ + U_-] \ge 2 - o(1)$ ($100\%$ slack vs. $\mathrm{MAJ}_m$'s $< 1/100$).*
3. *(Exact non-degree separation for unrestricted $> 2/3$):* *At De Morgan leaf size $L$, parity $\mathrm{PAR}_{\sqrt L}$ ($h_i = \sqrt L$) saturates $\sum_i h_i\mathrm{Inf}_i^U = L$ (killed by signed $\mathbb Z_2$ contraction in [70F, Thm 1.3][70F]), whereas $\mathrm{MAJ}_3^{\circ t}$ ($L = 5^t$) obeys $\sum_{i=1}^{3^t} h_i\mathrm{Inf}_i^{\mathbb P}(\mathrm{MAJ}_3^{\circ t}) \le (5/2)^t = L^{1-\log_5 2} \approx L^{0.5693} \ll L$ (under $U$ for asymmetric $(2,2,1)^{\otimes t}$, and under all $\mathbb P$ for symmetric $h_i = (5/3)^t$ by `(5)`). [68F, (6)–(7)][68F] stops at $2/3$ solely because copy release drops $h_{K_i}$ and bounds fresh differences via unweighted degree $d$ instead of retained-$h_i$ weighted Efron–Stein energy.*

*Proof.* **(1)** For $d \ge \frac{1}{11}(3/2)^t$, $8\cdot 11^{-\gamma_*} > 1 \ge W_{\le d}(f_t)$. For $1 \le d < \frac{1}{11}(3/2)^t$, put $u_0 := \frac{1}{2d}, \rho_0 := 1 - u_0$ ($\rho_0^{-d} \le 2$), $s_k := g^{\circ k}(\rho_0)$ ($g(\rho) = \frac{3\rho+\rho^3}{4}$), $u_k := 1 - s_k$, and $k_1 := \min(\{k \le t : s_k \le 1/2\}\cup\{t\})$. On $0 \le k < k_1$, $u_k < 1/2$ gives $u_{k+1} = \frac32 u_k(1 - \frac{u_k}{2} + \frac{u_k^2}{6}) \ge \frac{19}{16}u_k$, so $u_k \le \frac12(\frac{16}{19})^{k_1-1-k}$ and $\prod_{k<k_1}(1 - \frac{u_k}{2}) \ge e^{-19/9} > \frac19$. As $u_{k_1} \le 1 - g(1/2) = \frac{19}{32}$, $\frac{19}{32} \ge \frac19(\frac32)^{k_1} u_0$ forces $k_1 < t$ and $(\frac32)^{k_1} < 11 d$. On $k \ge k_1$, $s_k \le \frac12(\frac{13}{16})^{k-k_1}$ gives $s_t \le \frac12(\frac34)^{t-k_1}\prod_{j\ge 0}(1 + \frac{1}{12}(\frac{13}{16})^{2j}) \le \frac12 e^{64/261}(\frac{11d}{(3/2)^t})^{\gamma_*} < 4(d/(3/2)^t)^{\gamma_*}$; multiplying by $\rho_0^{-d} \le 2$ proves `(8)`.

**(2)** Since $U_\pm \ge 0$ and $U_\pm \ge 1$ on $\{f = \pm 1\}$ ($\Pr_U[f = \pm 1] = 1/2$), $\mathbb E_U[U_+] + \langle U_+, f\rangle = 2\,\mathbb E_U[U_+\mathbf 1_{f=+1}] \ge 1$ and $\mathbb E_U[U_-] - \langle U_-, f\rangle = 2\,\mathbb E_U[U_-\mathbf 1_{f=-1}] \ge 1$. Adding gives $\mathbb E_U[U_+ + U_-] \ge 2 - \langle U_+ - U_-, f\rangle$ (sharp when $U_\pm = 1$ on $\{f = \pm 1\}$), and Cauchy–Schwarz across $1 \le j \le d$ and $> d$ proves `(9)`. At $t_{\mathrm{tilt}} = 0$ ($\mathbb P_{0,0} = U^m$), [71F, Lemma 1.1][71F] requires $\eta_2 \le r_0 N^{-110p}$, so `(8)–(9)` force $\mathbb E_U[U_+ + U_-] \ge 2 - o(1)$ for $d = o((3/2)^t)$. **(3)** Under $U$, $\mathrm{Inf}_i^U(f_t) = 2^{-t}$ gives $\sum_i h_i\mathrm{Inf}_i^U = 5^t 2^{-t} = (5/2)^t$; `(5)` gives the all-$\mathbb P$ bound. $\square$

---

## Loop 2 · Fan-out-1 non-monotone $B_2$ $\Omega(N^{9/4}/\log^{23}N)$ and the sharp $\sqrt N$-XOR slice barrier

Consider [65F, (17)]'s selector $P_{c(X)}$ ($c(X) = g^k(X)$, parity width $w = \Theta(N/k^2)$, $Q \le \max(1, \frac{12 L_f}{w S})$ 2-hole pieces $\{F_v(X, P; y_1, y_2)\}_{v=1}^Q$ of a **fan-out-1** $B_2 = \{\wedge, \vee, \oplus, \neg\}$ formula tree $f(X, P)$ of size $L_f$, with unrestricted $B_2$ pure-address subtrees).

For $\sigma \in \{\pm 1\}^N$, call a payload-dependent node **$\sigma$-non-unate** if it is an internal gate in $\{\oplus, \leftrightarrow, \neg\}$ (pure-address negations absorbed for free) or a literal $P_j^{-\sigma_j}$; set $K_{\oplus,\neg}^{\mathrm{pay}}(f) := \min_{\sigma \in \{\pm 1\}^N}(\#\text{ }\sigma\text{-non-unate nodes in } f)$ and let $K_{\oplus,\neg,v}$ be piece $v$'s count. Separately—with **unrestricted negations everywhere**—let $K_{\oplus,v}$ count internal payload-dependent $\{\oplus, \leftrightarrow\}$ gates in piece $v$, and $\kappa := \max_{v,j}(\#\text{ leaves } P_j^{\pm 1}\text{ in piece } v)$ ($K_{\oplus,\max} := \max_v K_{\oplus,v}$).

### Theorem 2.1 (Unconditional Fan-Out-1 $B_2$ Steiner-Unate & Khrapchenko–XOR Super-Nečiporuk Bounds)
*W.p. $1 - o(1)$ over uniform balanced $g$, every fan-out-1 $B_2$ formula $f(X, P)$ of size $L_f$ for $P_{c(X)}$ satisfies:*
1. *(Global & per-piece payload-non-unate budget — lifting [71F, Thm 4.2(2)][71F] from $K = 0$ to $\Theta(\sqrt N)$):* *$K_{\oplus,\neg}^{\mathrm{pay}}(f) \le \frac{\sqrt N}{128}$ globally forces **$L_f = \Omega(N^{9/4}/\log^{23} N)$**; $\max_v K_{\oplus,\neg,v} \le K_{\max} \le \frac{\sqrt N}{k^{46}}$ forces **$L_f = \Omega\!\left(\frac{N^{9/4}}{\sqrt{K_{\max}+1}\,\log^{23} N}\right)$**.*
2. *(Arbitrary negations via Khrapchenko–XOR cutting):* *With **zero restriction on `NOT` gates**, whenever $\kappa(2 K_{\oplus,\max} + 1) \le \frac{N}{k^{92}}$,*
$$
 L_f \;=\; \Omega\!\left(\frac{N^{9/4}}{\big(\kappa(K_{\oplus,\max} + 1)\big)^{1/4}\,\log^{23} N}\right) \qquad \Big(\Omega(N^{9/4}/\log^{23} N)\text{ at }\kappa, K_{\oplus,\max} = O(1);\;\; \omega(N^2/\log N)\text{ for }\kappa(K_{\oplus,\max}+1) \ll N/\log^{88}N\Big). \tag{10}
$$

*Proof.* At $S = \lfloor N 2^{-h}\rfloor$ and $Q \le c_0 k^{-42} 2^{2h}$, [71F, Theorem 4.2(1)–(2)][71F] gives $\sum_{v=1}^Q \sum_{(y_1,y_2)\in\{0,1\}^2}\mu(S_{v,y_1,y_2}(\cdot; P, i)) \ge \frac12 - o(1)$ for every $(P, i)$, so averaging over $P$ and summing over $i \in [N]$ yields
$$
 \frac{N}{2}\big(1 - o(1)\big) \;\le\; \sum_{v=1}^Q \sum_{(y_1,y_2)\in\{0,1\}^2} \mathbb E_{X \sim \mu}\!\Big[I_P\big(F_v(X, \cdot\,; y_1, y_2)\big)\Big]. \tag{11}
$$

**(1)** In $T_v := F_v(X, \cdot; y_1, y_2)$, cutting at the $K_v := K_{\oplus,\neg,v}$ marked $\sigma$-non-unate nodes and their $\le \max(0, K_v - 1)$ LCAs partitions $T_v$ into $m_v \le 2 K_v + 1$ subpieces $C_r$, each with **$\le 2$ child holes** $(z_1, z_2) \in \{0, 1\}^2$. Each non-marked $C_r(\cdot; z_1, z_2)$ is $\sigma$-unate in $P$ ($I_P \le \sqrt N$), internal marked gates have $0$ direct payload leaves ($I_P = 0$ at fixed holes), and marked leaves have $I_P = 1 \le \sqrt N$. By [71F, Thm 4.2(1)][71F] on the subpiece tree, $I_P(T_v) \le 4(2 K_v + 1)\sqrt N$. Fan-out-1 disjointness gives $\sum_{v=1}^Q K_v \le K_{\oplus,\neg}^{\mathrm{pay}}(f)$, so `(11)` yields $\frac{N}{2}(1-o(1)) \le 16\sqrt N\,(2 K_{\oplus,\neg}^{\mathrm{pay}}(f) + Q)$, forcing $Q = \Omega(\sqrt N)$ (at $2^h = \Theta(k^{21} N^{1/4})$) when $K_{\oplus,\neg}^{\mathrm{pay}}(f) \le \frac{\sqrt N}{128}$, and giving the $K_{\max}$ bound via [71F, Thm 4.2(2)][71F].

**(2)** For any De Morgan $\{\wedge, \vee, \neg\}$ formula $G(P)$ of payload-leaf size $L_P$, pushing negations to leaves preserves $L_P$; routing $(x, y) \in G^{-1}(1) \times G^{-1}(0)$ to the first separating leaf $\ell \in [L_P]$ gives $|G^{-1}(1)|\,|G^{-1}(0)| = \sum_\ell |A_\ell|\,|B_\ell|$ with $\le \min(|A_\ell|,|B_\ell|)$ sensitive edges at $\ell$, so Cauchy–Schwarz gives $I_P(G) \le 2^{-(N-1)}\sqrt{L_P |G^{-1}(1)|\,|G^{-1}(0)|} \le \sqrt{L_P}$ (Khrapchenko). Cutting $T_v$ at its $K_{\oplus,v}$ internal $\{\oplus, \leftrightarrow\}$ gates and their LCAs yields $m_v \le 2 K_{\oplus,v} + 1$ subpieces whose De Morgan trees have disjoint payload leaves summing to $L_{P,v} \le \kappa N$; Cauchy–Schwarz across subpieces and $4$ hole fillings gives $I_P(T_v) \le 4\sum_r\sqrt{L_{P,v,r}} \le 4\sqrt{(2 K_{\oplus,\max}+1)\kappa N}$, and [71F, Thm 4.2(2)][71F] proves `(10)`. $\square$

### Theorem 2.2 (Sharp $\sqrt N$-XOR Alternating-Slice Parity Barrier & Fan-Out-1 Derivative Pushdown — Unconditional, Guided by `Hexagon:2612.04433v1`)
1. *(Sharpness of $O(K\sqrt N)$):* *For $1 \le m \le \sqrt N$ and $a_r := \lfloor\frac{N-m}{2}\rfloor + r$, combining $m$ **payload-monotone** slice thresholds $T_r(P) := \mathbf 1[|P| \ge a_r]$ (`0` negations, $N^{O(1)}$-size AKS monotone formulas) via **$K = m - 1$ `XOR` gates** into $S_m(P) := \bigoplus_{r=1}^m T_r(P)$ flips on every edge crossing levels $\{a_1, \dots, a_m\}$, achieving*
$$
 I_P(S_m) \;=\; \frac{1}{2^{N-1}}\sum_{r=1}^m a_r\binom{N}{a_r} \;=\; \Theta\big(m\sqrt N\big) \qquad \Big(I_P(S_{\lceil\sqrt N\rceil}) = \Omega(N)\text{ at } K = \lceil\sqrt N\rceil - 1\text{ `XOR` gates}\Big). \tag{12}
$$
2. *(Fan-out-1 pushdown of [71F, Countermodel 2][71F]):* *Unrolling [71F, Thm 4.3(2)][71F]'s DAG share $w_1(X, P) = \bigoplus_{u\in\{0,1\}^b}\mathbf 1[g^{[b]}(X)=u]\bigoplus_{j_{[b]}=u} P_j$ into a fan-out-1 tree forces $Q$ disjoint copies $w_{1,v}$; whenever top slab gate $v$ flips across $(P, P\oplus e_i)$, $w_{1,v}$ also flips, so [71F, Thm 4.2(1)][71F]'s bottom-most sensitive piece $v_*$ pushes down into leaf-level parity subtrees ($\delta_{\mathrm{holes}} = 0$), where `Theorem 2.1(2)` applies.*

*Proof.* **(1)** Ordering $a_1 < \cdots < a_m$, $S_m(P)$ flips on $(P, P\oplus e_j)$ ($|P| = w \to w+1$) iff $w + 1 \in \{a_1, \dots, a_m\}$ ($\binom{N}{a_r}a_r$ edges), and $\binom{N}{a_r} = \Theta(2^N/\sqrt N)$ for $|a_r - N/2| \le \sqrt N/2$. **(2)** Child invariance at $v_*$ rules out top slab pieces. $\square$

---

## Loop 3 · Mandatory `TRY 71W.gatefree → 72F.b2gamma2`: Unconditional **`STOP`**

**Verdict: UNCONDITIONAL `STOP` (`STOP 71W.gatefree → 72F.b2gamma2`).** Testing [71W, Theorems 1.1–1.2][71W] on $B_2$ wire covers exhibits an exact two-domain dichotomy blocking transfer on both natural bipartitions.

### Theorem 3.1 (`STOP 71W.gatefree → 72F.b2gamma2`: Alphabet-Blind Collapse vs. Overlapping-Parity 1-Wire $\gamma_2$ Blowup — Unconditional)
*Fix $1 \le b \le k$, balanced $g : [N] \to \{0, 1\}$, and a linear code $I_\alpha \subseteq \{0, 1\}^k$ with $d^\perp(I_\alpha) \ge b + 1$.*
1. *(Two-execution derivative bipartition $[N]^k \times I_\alpha$):* *Under $\mu = \mu_X \otimes \mathrm{Unif}(I_\alpha)$, both $\mathbf 1_{[N]^k \times I_\alpha}$ ($M = 1$, cost $1$) and $S_{\mathrm{slab}}(X, i) := \mathbf 1[g^{[b]}(X) = i_{[b]}]$ ($M = 2^b$, cost $2^{-b}$, exact rank $2^b$) are $w_0 = w_1 = 0, q_{\mathrm{eq}} = 1$ doubly-disjoint slices obeying*
$$
 \|A_{S_{\mathrm{slab}}}\|_* \;=\; \gamma_2(S_{\mathrm{slab}}) \;=\; \|S_{\mathrm{slab}}\|_{\pm 1\text{-rect}} \;=\; 1, \qquad \|0 - S_{\mathrm{slab}}\|_{L^2(\mu)}^2 \;=\; 2^{-b} \qquad \big(\operatorname{rank}_\zeta^{L^2(\mu)}(S_{\mathrm{slab}}) = 0\text{ for }\zeta \ge 2^{-b}\big), \tag{13}
$$
   *and casting $2 S_{\mathrm{slab}} - 1$ as a $Q$-gate `THR ∘ THR` sign ([71W, Thm 1.2(2)][71W]) collapses to $M \equiv -1$ (rank $1$, MSE $4\cdot 2^{-b}$), failing to separate $M = 2^b$ from $M = 1$.*
2. *(Direct Address $\times$ Payload bipartition $[N]^k \times \{0, 1\}^N$):* *Under $\mu_X \otimes \mu_P$, **one binary wire** $w_1(X, P) := \bigoplus_{u \in \{0,1\}^b}\mathbf 1[g^{[b]}(X) = u]\bigoplus_{j_{[b]} = u} P_j$ multiplexes $2^b$ **overlapping** balanced parities ($\sum_u \mu_P(\{\chi_{B_u}=-1\}) = 2^{b-1} \gg 1$) and obeys for all $\zeta \in (0, 1)$:*
$$
 \big\|A_{(-1)^{w_1}}\big\|_* \;=\; \gamma_2\!\big((-1)^{w_1}\big) \;=\; 2^{b/2}, \qquad \operatorname{rank}_\zeta^{L^2(\mu_X \otimes \mu_P)}\!\big((-1)^{w_1}\big) \;=\; \big\lceil(1 - \zeta)2^b\big\rceil \qquad \big(\sqrt N\text{ and }\lceil(1-\zeta)N\rceil\text{ at }b = k\big). \tag{14}
$$

*Proof.* **(1)** $d^\perp(I_\alpha) \ge b + 1$ and balance of $g$ yield $2^b$ doubly-disjoint blocks of mass $2^{-b} \times 2^{-b}$ ($2^b$ singular values $2^{-b}$), giving $\|A_{S_{\mathrm{slab}}}\|_* = 1$, $\|A_{S_{\mathrm{slab}}}\|_F^2 = 2^{-b}$, and $\|S_{\mathrm{slab}}\|_{\pm 1\text{-rect}} = 1$ via `71W (1)–(2)`. **(2)** In $(-1)^{w_1} = \sum_{u \in \{0,1\}^b}\mathbf 1_{A_u}(X)\chi_{B_u}(P)$, $\{2^{b/2}\mathbf 1_{A_u}\}_u$ is orthonormal in $L^2(\mu_X)$ and $\{\chi_{B_u}\}_u$ is orthonormal in $L^2(\mu_P)$ ($\|\chi_{B_u}\|_{L^2} = 1$), giving $2^b$ singular values equal to $2^{-b/2}$, $\|A_{(-1)^{w_1}}\|_* = 2^{b/2}$, and Eckart–Young rank $\lceil(1-\zeta)2^b\rceil$. Factoring $(-1)^{w_1(X,P)} = U(X)V(P)^\top$ with $U(X) = 2^{b/4} e_{g^{[b]}(X)}$ and $V(P) = 2^{-b/4}(\chi_{B_u}(P))_u$ ($\|U\|_{2\to\infty} = \|V\|_{2\to\infty} = 2^{b/4}$) gives $\gamma_2((-1)^{w_1}) \le 2^{b/2} = \|A_{(-1)^{w_1}}\|_*$, forcing equality by `71W (1)`. $\square$

---

## Replay and verification boundary (CPU Core 6)

```sh
d=rhofloor/sketches/blueprints/seam_72f_iterated_maj3_and_fanout1_b2 && p="$d/probe_seam72f.py"
taskset -c 6 python3 -B "$p" && taskset -c 6 python3 -O -W error -B "$p"
taskset -c 6 ./tools/mutate "$p" --data-checks --check-opt
taskset -c 6 ./tools/mutate "$p" --seed 72 --limit 8 --check-opt
```

* **Hygiene & `-O` parity:** [probe_seam72f.py](probe_seam72f.py) (`19,986` B, `0.061 s`, SHA-256 `610a4ce04af6bdc5709e95b08fcf2074d98dca55e748848d33e9bffe115b76b9`) uses `int` and `fractions.Fraction` only (`0` `assert`s, `0` floats). Normal and `-O -W error -B` runs exit `0` with empty stderr and byte-identical `438`-B stdout, SHA-256 `3a79ac3db78f87e5648bab1b2702c82db368325b42d20078e210740cba7a4869`.
* **Witnesses (`5` obligations, `28` coords):** **(1)** depth-3 `AC^0` (`256` tilted states): Parseval `24/125`, tail `509/168750 <= 29099/2250000` (exact block identity) `<= 309/10000`; **(2)** 9-bias $\mathrm{MAJ}_3^{\circ 2}$: `512`-state biased ES matches cubic GF across all `10` degrees (`I = 5289799/2592000`), 3-factor identity & tilt ratio `864/455 -> 2`, `420`-coefficient `5`-simplex positivity of $4Q$ (`min = 0` on all `5`, sums `14764, 8604, 4716, 60867/16, 2835`), $\mathrm{MAJ}_3^{\circ 2}$ minimax $L^\infty$ errors `(13/28, 5/19, 1/16)` at deg `(3, 5, 7)`, integer quotients certifying $v_* \in (677/1000, 678/1000)$; **(3)** $\mathrm{MAJ}_3^{\circ 3}$ spectrum (`W_{\le 3} = 11241/16384`), sharp duality $53/32 + 11/32 = 2$, $h_i$-weighted influence `25/4` ($\mathrm{MAJ}_3^{\circ 2}$) vs. `25` ($\mathrm{PAR}_5$); **(4)** non-unate Khrapchenko ($L=6, I=3/2$), 3-piece fan-out-1 bottom cover `100/100` (`(10, 30, 60)`), $\sqrt N$-XOR slice parity `35/16 -> 91/16 -> 119/16` vs. $\kappa=1$ RO-XOR `3`; **(5)** `STOP 71W.gatefree → 72F.b2gamma2` on $[7,3,4]$ simplex code ($d^\perp = 3$): $M=4$ diagonal $\|A\|_* = \gamma_2 = 1$ (MSE `1/4`) vs. 1-wire $\gamma_2 = \|A\|_* = 2$ (overlap `2`, $\zeta=1/4$ rank `3`).
* **Mutations & scope:** `--data-checks --check-opt`: **28/28 `TARGETED`** (normal & `-O`); `--seed 72 --limit 8 --check-opt` (and `--limit 16`, seeds `70, 71`): **100% `KILLED_EXC`** (`8/8` and `16/16` in both modes out of `2,083` candidates). Unrestricted universal composition across mixed repeated-variable parity + majority De Morgan pieces remains $2/3$; unrestricted fan-out-1 $B_2$ with $\kappa(K_{\oplus,\max}+1) = \Omega(N/\log^{88}N)$ remains open beyond `Theorem 2.1`.
