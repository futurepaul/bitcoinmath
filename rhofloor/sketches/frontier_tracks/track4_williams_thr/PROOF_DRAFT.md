# Track 4 — Geometric Overhead-Camera Barriers for `Gap-UNSAT` (`Batch-LTF`) & Fixed-Step Rounding Fragility on `THR ∘ THR`

**Revision Status (Post-`gpt-6.3-astra` Referee Audit):**
- **WITHDRAWN:** Earlier Theorem 3A (Servedio top-peeling / deterministic `Gap-UNSAT` for $n^{4/3}$ `THR ∘ THR`, the $2.42\times$ claim, and any `NEXP` consequence) is **withdrawn completely**. As `gpt-6.3-astra`'s referee audit established, Theorem 3A had four independent flaws and its advertised size regime was already surpassed for *unrestricted* `THR ∘ THR` by prior work (Tamaki 2016; Alman–Chan–Williams FOCS 2016; Chen–Tal–Wang STOC 2026). There is **no** new `THR ∘ THR` algorithm or circuit lower bound claimed in this note.
- **PROMOTED & REPAIRED:**
  1. **Theorem 1 (Centered-Simplex Adaptive Overhead-Camera Barrier, $> 50\%$ negative — `54.6726%` at $q=8, M=72$, approaching `56.25%` as $M \to \infty$):** Upgraded from the earlier $< 50\%$ 4-MUB construction via `gpt-6.3-astra`'s centered-simplex row-deletion refinement (credited explicitly below). Defeats all $2R$ exact SVD axes, all nonzero coordinate-height tilts, `MeanCam`, and `MWU` for all $T \ge 1$ while maintaining strictly simple positive spectrum and $> 50\%$ negative pairs.
  2. **Theorem 2 (Repaired Oblivious Camera-Bank Barrier, $2^{\Theta(\sqrt{R})}$ banks, $> 50\%$ negative):** Quantifier bug repaired for distinct horizontal banks $\mathcal{W}_U \neq \mathcal{W}_V$ using the two-threshold union bound $t_0 = 3/(4\sqrt{q})$, $t_1 = 1/\sqrt{q}$. Explicitly contrasted with adaptive SVD (which *does* break Theorem 2's oblivious cloud).
  3. **Proposition 3 (Narrowed, Repaired `G5` Fixed-Step Rounding Fragility):** Constructive full-rank covariance ($3r$ distinct cuts of injective $\ell$, unit lower-triangular proof), exact `50.0000%` NO acceptance, exact necessary-and-sufficient weight-only collapse criterion $\{r\widetilde{M}, (r+1)\widetilde{M}\} \cap [\Theta_{\mathrm{YES}}, \Theta_{\mathrm{NO}}) = \varnothing$, and explicit withdrawal of the falsified SVD rank-64 indistinguishability claim.
- **Verification script:** [eraser7_verified_mub_barriers.py](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track4_williams_thr/eraser7_verified_mub_barriers.py) runs **exact integer checks** for Lemma 1 / Lemma 1B identities (Part 7A) and closed-form `G5` evaluation, unit lower-triangular submatrices, and rounding collapse (Part 7D), together with **floating-point numerical checks** on exact-hypothesis instances — spectra, finite angular tilt grids, and live 25-step MWU runs (Parts 7B–7C). The analytical proofs below establish the universal claims over all continuous angles, all $T \ge 1$, and all admissible parameters $q, M$.

---

## 0. Scope, Problem Setup, and Accurate December 2026 Context

### 0.1 Context: Why `THR ∘ THR` and Overhead Cameras?
In Ryan Williams's algorithmic method, deterministic `Gap-UNSAT` / CAPP algorithms running in nontrivial $2^n / n^{\omega(1)}$ time for a circuit class $\mathcal{C}$ (with appropriate polynomial-size coverage, restriction closure, and Boolean composition hypotheses; see Chen–Williams, CCC 2019, Theorem 5 and §2.1) transfer to circuit lower bounds. For depth-2 threshold circuits (`THR ∘ THR`), the Dec 2026 state of the art for **unrestricted** circuits is already strong:
- **Tamaki (2016, ECCC TR16-100, Theorem 1.1):** Deterministic exact `#SAT` for unrestricted depth-2 symmetric and threshold circuits with $m$ gates in time $2^{n - \Omega((n / (\sqrt{m}\,\mathrm{polylog}\,n))^c)}$ for some $c > 0$.
- **Alman–Chan–Williams (FOCS 2016, Theorem I.8):** Deterministic nontrivial SAT for a stronger architecture with $n^{2-\delta}$ bottom LTFs, using small-randomness probabilistic polynomials.
- **Chen–Tal–Wang (STOC 2026, ECCC TR26-039, Theorems 1.1–1.2 & Lemma 3.8):** Deterministic vanishing-error CAPP for XORs of two unrestricted $n^{2.5-\gamma}$-size `THR ∘ THR` circuits in time $2^{n - n^{\Omega(\gamma)}}$, yielding $\mathsf{E}^{\mathsf{NP}} \not\subseteq \mathrm{SIZE}_{\mathsf{THR}\circ\mathsf{THR}}(n^{2.5-\gamma})$.
- **Late-2026 matrix multiplication:** OpenAI's Nov 24, 2026 preprint establishes square exponent $\omega = 9/4$; Amanov–van den Berg–Zuiddam (`arXiv:2610.30054`) give rectangular upper bounds, Vassilevska Williams (`rectangularmultopt.pdf`) claims matching rectangular exponents including $\alpha = 1/2$ (improving the $0.321334$ bound of Vassilevska Williams–Xu–Xu–Zhou, `arXiv:2307.07970`), and Lee (`arXiv:2612.07975`, Dec 4, 2026) proves optimal bilinear rank for thinner rectangular products. Related 2026 threshold-circuit notes (Nag, ECCC TR26-167; Reitwießner, ECCC TR26-330) address wire lower bounds and Andreev's function. None of these currently yields superpolynomial `THR ∘ THR` or `TC⁰` lower bounds.

A recurring subproblem in geometric approaches to `Gap-UNSAT` for low-rank sign matrices (the `Batch-LTF` / "Shadow-Gavel" abstraction) is:
> Given two point clouds $U, V \subset \mathbb{S}^{R-1}$ of size $|U| = |V| = N$ in low dimension $R \ll N$, distinguish the **YES** promise ($\langle u, v \rangle > 0$ for all $(u,v) \in U \times V$) from the **NO** promise ($\Pr_{(u,v) \sim U \times V}[\langle u, v \rangle < 0] \ge 1/2$) deterministically in $O(N \cdot \mathrm{poly}(R))$ time.

A natural $O(N \cdot \mathrm{poly}(R))$ heuristic ("overhead silhouette cameras") picks a small family of probe directions $w \in \mathbb{R}^R \setminus \{0\}$ (e.g., principal SVD axes of $U, V$, tilted axes in $\operatorname{span}(e_0, e_i)$, mean directions, or Multiplicative Weights Updates on the mean direction), selects an extreme point $u^* \in \arg\max_{u \in U} \langle w, u \rangle$ (or $\arg\min$), and checks $\langle u^*, v \rangle$ against all $v \in V$ (and symmetrically $v^*$ against all $u \in U$).

### 0.2 Honest Scope Caveats
1. **Restricted-model barriers only:** Theorems 1 and 2 construct explicit clouds with **$> 50\%$ negative pairs** that defeat the specified overhead-camera families (every maximizer/minimizer returned is *strictly safe*, meaning $\langle u^*, v \rangle > 0$ for all $v \in V$ and $\langle u, v^* \rangle > 0$ for all $u \in U$). Because both constructions use repeated copies of guilty vectors, a multiplicity-aware algorithm (e.g., deduplicating vectors before sampling or probing each distinct vector along its own direction) easily finds negative pairs. These results are therefore **restricted-model geometric barriers** against the stated projection/spectral/MWU cameras, **not** general subquadratic lower bounds for `Batch-LTF`.
2. **Prior literature credit:** Real mutually unbiased bases (MUBs) constructed via bent functions and regular unbiased Hadamard matrices are classical; see Guruswami–Lee–Razborov (`sections.pdf`) and Kodalen (§7, *Algebraic Combinatorics* 2(1), 2019). We claim novelty **only** for the overhead-camera barrier application, and we explicitly credit **`gpt-6.3-astra`'s referee review** for the centered-simplex row-deletion construction in Lemma 1B and Theorem 1.

---

## 1. Real Maiorana–McFarland MUBs & Centered-Simplex Zero-Mean Matrices

### Lemma 1 (Real Maiorana–McFarland MUBs — Classical; cf. Guruswami–Lee–Razborov, Kodalen §7)
Let $m \ge 1$, $q = 2^m$, $d = q^2 = 4^m$, and let $\ell : \mathbb{F}_q \to \mathbb{F}_2$ be any nonzero $\mathbb{F}_2$-linear functional. For each $\alpha \in \mathbb{F}_q$, define the $d \times d$ real matrix $B_\alpha$, with rows indexed by $(x,y) \in \mathbb{F}_q^2$ and columns indexed by $(a,b) \in \mathbb{F}_q^2$, by
$$(B_\alpha)_{(x,y),(a,b)} := \frac{1}{q}(-1)^{\ell(\alpha x y + a x + b y)}.$$
Then:
1. **Orthonormality:** $B_\alpha^\top B_\alpha = B_\alpha B_\alpha^\top = I_d$ for every $\alpha \in \mathbb{F}_q$.
2. **Common constant row and column sum:** Letting $e := e_{(0,0)} \in \mathbb{R}^d$ denote the coordinate basis vector for row $(0,0)$, every entry of row $e$ is $+1/q$, i.e., $e^\top B_\alpha = \frac{1}{q}\mathbf{1}_d^\top$, and consequently $B_\alpha \mathbf{1}_d = q e$.
3. **Mutual unbiasedness and exact negative count:** For all distinct $\alpha, \beta \in \mathbb{F}_q$, every entry of $B_\alpha^\top (-B_\beta)$ belongs to $\{-1/q,\, +1/q\}$. Moreover, every row and every column of $B_\alpha^\top (-B_\beta)$ contains exactly
   $$q + \frac{(q-1)q}{2} = \frac{d + q}{2}$$
   entries equal to $-1/q$ (a fraction $\frac{q+1}{2q} = \frac{1}{2} + \frac{1}{2\sqrt{d}}$) and $\frac{d - q}{2}$ entries equal to $+1/q$, with every row sum and column sum equal to $-1$.

*Proof.* Since $\operatorname{char}(\mathbb{F}_q) = 2$, subtraction equals addition in $\mathbb{F}_q$. Because $\ell \neq 0$, for every $c \in \mathbb{F}_q$ the map $z \mapsto \ell(cz)$ is a nonzero $\mathbb{F}_2$-linear functional iff $c \neq 0$, whence $\sum_{z \in \mathbb{F}_q} (-1)^{\ell(cz)} = q\,\mathbf{1}_{c=0}$.
1. For any columns $(a,b)$ and $(a',b')$,
   $$(B_\alpha^\top B_\alpha)_{(a,b),(a',b')} = \frac{1}{d}\left(\sum_{x \in \mathbb{F}_q}(-1)^{\ell((a+a')x)}\right)\left(\sum_{y \in \mathbb{F}_q}(-1)^{\ell((b+b')y)}\right) = \mathbf{1}_{a=a'}\mathbf{1}_{b=b'}.$$
2. At $(x,y) = (0,0)$, $(B_\alpha)_{(0,0),(a,b)} = \frac{1}{q}(-1)^{\ell(0)} = \frac{1}{q}$, so $e^\top B_\alpha = \frac{1}{q}\mathbf{1}_d^\top$. Multiplying on the left by $B_\alpha$ (using $B_\alpha B_\alpha^\top = I_d$) gives $B_\alpha \mathbf{1}_d = q B_\alpha B_\alpha^\top e = q e$.
3. For $\alpha \neq \beta$, set $\Delta := \alpha + \beta \neq 0$. Then
   $$(B_\alpha^\top (-B_\beta))_{(a,b),(a',b')} = -\frac{1}{d}\sum_{x \in \mathbb{F}_q}(-1)^{\ell((a+a')x)}\sum_{y \in \mathbb{F}_q}(-1)^{\ell((\Delta x + b + b')y)}.$$
   The inner sum equals $q$ iff $x = \Delta^{-1}(b + b')$, and $0$ otherwise. Hence
   $$(B_\alpha^\top (-B_\beta))_{(a,b),(a',b')} = -\frac{1}{q}(-1)^{\ell((a+a')\Delta^{-1}(b+b'))} \in \left\{-\frac{1}{q},\, +\frac{1}{q}\right\}.$$
   Fixing $(a,b)$ and letting $(a',b')$ vary over $\mathbb{F}_q^2$, the pair $(u, v) := (a+a',\, \Delta^{-1}(b+b'))$ ranges bijectively over $\mathbb{F}_q^2$. The entry equals $-1/q$ iff $\ell(uv) = 0$. This occurs for all $q$ choices of $v$ when $u = 0$, and for exactly $q/2$ choices of $v$ for each of the $q-1$ nonzero values of $u$, giving $q + (q-1)q/2 = (d+q)/2$ negative entries and $(d-q)/2$ positive entries per row (and symmetrically per column). The row/column sum is $\frac{1}{q}\cdot\frac{d-q}{2} - \frac{1}{q}\cdot\frac{d+q}{2} = -1$. $\blacksquare$

---

### Lemma 1B (Centered-Simplex Zero-Mean MUB Matrices — `gpt-6.3-astra` Referee Refinement)
Let $m \ge 3$, $q = 2^m \ge 8$, $d = q^2 = 4^m \ge 64$, and fix two distinct $\alpha, \beta \in \mathbb{F}_q$. Let $e = e_{(0,0)} \in \mathbb{R}^d$ be the common constant row from Lemma 1, and define $A, B \in \mathbb{R}^{d \times d}$ by zeroing row $e$ of $B_\alpha$ and $-B_\beta$ and renormalizing columns:
$$A := \sqrt{\frac{d}{d-1}}(I_d - e e^\top) B_\alpha, \qquad B := \sqrt{\frac{d}{d-1}}(I_d - e e^\top)(-B_\beta).$$
Then:
1. **Zero row $e$ and uniform off-$e$ entry magnitude:** Row $e$ of both $A$ and $B$ is identically $0$. Every entry in the remaining $d - 1$ rows has magnitude $\frac{1}{\sqrt{d-1}}$, and every column of $A$ and $B$ is a unit vector in $\mathbb{S}^{d-1}$.
2. **Exact zero horizontal mean:** $A \mathbf{1}_d = B \mathbf{1}_d = \mathbf{0}_d$.
3. **Exact diagonal horizontal Gram matrices:** $A A^\top = B B^\top = \frac{d}{d-1}(I_d - e e^\top)$.
4. **Exact asymmetric two-point cross-Gram:** Every entry of $A^\top B$ belongs to
   $$\left\{-\frac{1}{q+1},\; +\frac{1}{q-1}\right\},$$
   with exactly $\frac{d+q}{2}$ negative entries (fraction $\frac{q+1}{2q} = \frac{1}{2} + \frac{1}{2\sqrt{d}} > \frac{1}{2}$) and $\frac{d-q}{2}$ positive entries in every row and column, and exact zero row and column sums.

*Proof.*
1. Since $e^\top(I_d - e e^\top) = 0$, row $e$ vanishes. On the other $d-1$ rows, each entry of $B_\alpha, -B_\beta$ has magnitude $1/q = 1/\sqrt{d}$, so multiplying by $\sqrt{d/(d-1)}$ yields magnitude $1/\sqrt{d-1}$. Each column has squared $\ell_2$-norm $(d-1)\cdot\frac{1}{d-1} = 1$.
2. By Lemma 1(2), $B_\alpha \mathbf{1}_d = q e$ and $(-B_\beta)\mathbf{1}_d = -q e$, and $(I_d - e e^\top)e = 0$, so $A\mathbf{1}_d = B\mathbf{1}_d = \mathbf{0}_d$.
3. Using $B_\alpha B_\alpha^\top = (-B_\beta)(-B_\beta)^\top = I_d$ and $(I_d - e e^\top)^2 = I_d - e e^\top$,
   $$A A^\top = \frac{d}{d-1}(I_d - e e^\top)B_\alpha B_\alpha^\top(I_d - e e^\top) = \frac{d}{d-1}(I_d - e e^\top),$$
   and identically for $B B^\top$.
4. From Lemma 1(2), $B_\alpha^\top e = \frac{1}{q}\mathbf{1}_d$ and $(-B_\beta)^\top e = -\frac{1}{q}\mathbf{1}_d$, so $B_\alpha^\top e e^\top (-B_\beta) = -\frac{1}{d}\mathbf{1}_d\mathbf{1}_d^\top$. Therefore
   $$A^\top B = \frac{d}{d-1} B_\alpha^\top(I_d - e e^\top)(-B_\beta) = \frac{d}{d-1}\left(B_\alpha^\top(-B_\beta) + \frac{1}{d}\mathbf{1}_d\mathbf{1}_d^\top\right).$$
   Since $d = q^2$ and $(B_\alpha^\top(-B_\beta))_{ij} \in \{-1/q, +1/q\}$:
   - If $(B_\alpha^\top(-B_\beta))_{ij} = -1/q$, then $(A^\top B)_{ij} = \frac{q^2}{q^2-1}\left(-\frac{1}{q} + \frac{1}{q^2}\right) = \frac{-(q-1)}{(q-1)(q+1)} = -\frac{1}{q+1}$.
   - If $(B_\alpha^\top(-B_\beta))_{ij} = +1/q$, then $(A^\top B)_{ij} = \frac{q^2}{q^2-1}\left(\frac{1}{q} + \frac{1}{q^2}\right) = \frac{q+1}{(q-1)(q+1)} = +\frac{1}{q-1}$.
   The negative count per row/column is inherited unchanged from Lemma 1(3) as $(d+q)/2$, and every row/column sum vanishes since $A^\top(B\mathbf{1}_d) = \mathbf{0}_d$ and $(A\mathbf{1}_d)^\top B = \mathbf{0}_d^\top$. $\blacksquare$

*(Remark: Lemma 1B directly disproves the earlier draft's broken Cantelli remark claiming that nonzero horizontal mean is required to exceed $50\%$ negative pairs; the asymmetric two-point cross-Gram $\{-1/(q+1), +1/(q-1)\}$ has exact zero mean, isotropic covariance on its $(d-1)$-dimensional span, and fraction $(q+1)/(2q) > 1/2$ of negative pairs.)*

---

## 2. Theorem 1 — Centered-Simplex Adaptive Overhead-Camera Barrier ($> 50\%$ Negative; `54.67%` at $M=72$, $\to 56.25\%$)

### Theorem 1 (Adaptive `SVD` + All Nonzero Axis-Tilts + `MeanCam` + `MWU` Barrier Above $50\%$)
For every $m \ge 3$, $q = 2^m \ge 8$, $d = q^2 = 4^m \ge 64$, $R = d + 3$, and every integer $M \ge 9q$, there exist explicit finite clouds $U, V \subset \mathbb{S}^{R-1}$ of size $N = 2d + 4 + 2dM$ partitioned into $U = U_{\mathrm{safe}} \sqcup U_{\mathrm{guilty}}$ and $V = V_{\mathrm{safe}} \sqcup V_{\mathrm{guilty}}$ such that:
1. **Strict safety:** $\langle u, v \rangle > 0$ whenever $u \in U_{\mathrm{safe}}$ or $v \in V_{\mathrm{safe}}$.
2. **Above-threshold negative mass ($> 50\%$):** The fraction $p_-$ of pairs $(u,v) \in U \times V$ with $\langle u, v \rangle < 0$ is
   $$p_- = \left(\frac{2dM}{2d + 4 + 2dM}\right)^2 \frac{q+1}{2q} > \frac{1}{2}.$$
   In particular, at $q = 8$, $p_- = 54.6726\%$ at $M = 72$ ($R = 67, N = 9{,}348$) and approaches $9/16 = 56.25\%$ as $M \to \infty$; at $M = 9q$ for larger $q$, $p_- = 52.3891\%$ ($q=16, R=259, N=74{,}244$) and $51.2056\%$ ($q=32, R=1{,}027, N=591{,}876$).
3. **Full-rank strictly simple positive spectrum:** Both Gram matrices $G_U := \sum_{u \in U} u u^\top$ and $G_V := \sum_{v \in V} v v^\top$ are exactly diagonal with $R$ strictly distinct positive eigenvalues; hence their $R$ principal SVD directions are uniquely determined up to sign as the standard basis vectors $\{\pm e_0, \pm e_1, \dots, \pm e_{d+2}\}$.
4. **All $2R$ SVD axes and all nonzero coordinate-height tilts strictly select safe vectors:** For every $i \in \{0, 1, \dots, d+2\}$ and every **nonzero** direction $w \in \operatorname{span}(e_0, e_i) \setminus \{0\}$,
   $$\max_{u \in U_{\mathrm{safe}}} \langle w, u \rangle > \max_{u \in U_{\mathrm{guilty}}} \langle w, u \rangle \qquad \text{and} \qquad \max_{v \in V_{\mathrm{safe}}} \langle w, v \rangle > \max_{v \in V_{\mathrm{guilty}}} \langle w, v \rangle.$$
   Consequently, **every maximizer** of $\langle w, \cdot \rangle$ over $U$ (resp. $V$) is strictly safe.
5. **`MeanCam` and `MWU` trapped for all $T \ge 1$:** Starting from uniform distributions $p^{(1)}, q^{(1)}$ on $U, V$, let any simultaneous or alternating multiplicative-weights algorithm update $p^{(t+1)}(u) \propto p^{(t)}(u) f_t(\langle u, \bar{v}^{(t)} \rangle)$ and $q^{(t+1)}(v) \propto q^{(t)}(v) \tilde{f}_t(\langle v, \bar{u}^{(s_t)} \rangle)$ (with $s_t = t$ for simultaneous updates or $s_t = t + 1$ for alternating updates) using any positive scalar reweighting functions $f_t, \tilde{f}_t > 0$ (e.g., $\exp(-\eta_t s)$ for arbitrary $\eta_t > 0$, or $1 - \eta_t s$ for $\eta_t \in (0,1)$, which is strictly positive since $|s| \le 1$), where $\bar{u}^{(t)} := \mathbb{E}_{p^{(t)}}[u]$ and $\bar{v}^{(t)} := \mathbb{E}_{q^{(t)}}[v]$. Then for **every** $t \ge 1$, $\bar{u}^{(t)}$ and $\bar{v}^{(t)}$ remain strictly positive multiples of $+e_0$, and **every minimizer** of $\langle \cdot, \bar{v}^{(t)} \rangle$ over $U$ (and of $\langle \cdot, \bar{u}^{(t)} \rangle$ over $V$) is strictly safe.

*Proof.* Following `gpt-6.3-astra`'s centered-simplex lift, write coordinates of $\mathbb{R}^R$ as $\{0, 1, \dots, d, d+1, d+2\}$, where coordinate $0$ is the vertical axis $e_0$, coordinates $1, \dots, d$ correspond to the $d$ rows of $A, B$ from Lemma 1B ordered so that coordinate $1$ ($k = 0$) is the deleted row $e$, and coordinates $d+1, d+2$ are auxiliary axes. Set
$$c_g := \sqrt{\frac{0.8}{q + 0.8}}, \qquad r_g := \sqrt{\frac{q}{q + 0.8}}, \qquad c_{\mathrm{low}} := \frac{c_g}{4}, \qquad r_{\mathrm{low}} := \sqrt{1 - c_{\mathrm{low}}^2},$$
$$\varepsilon_{\mathrm{np}} := \frac{c_g}{8}, \qquad c_{\mathrm{np}} := \sqrt{1 - \varepsilon_{\mathrm{np}}^2}, \qquad c_{s,k} := 0.75 + \frac{0.05\,k}{d}, \qquad r_{s,k} := \sqrt{1 - c_{s,k}^2} \quad (0 \le k \le d-1).$$
Note that for all $q \ge 8$: $c_g \le \sqrt{0.8/8.8} = 1/\sqrt{11} < 0.3016$, $r_g \in [\sqrt{10/11}, 1)$, $c_{\mathrm{low}} < 0.0754$, $r_{\mathrm{low}} > 0.9971$, $\varepsilon_{\mathrm{np}} < 0.0377$, $c_{\mathrm{np}} > 0.9992$, $c_{s,k} \in [0.75, 0.80)$, and $r_{s,k} \in (0.6, \sqrt{7}/4]$.

Define $U = U_{\mathrm{safe}} \sqcup U_{\mathrm{guilty}}$ and $V = V_{\mathrm{safe}} \sqcup V_{\mathrm{guilty}}$ in $\mathbb{S}^{R-1}$:
- $U_{\mathrm{safe}}$ ($2d + 4$ vectors): $u_{\mathrm{np}}^\pm := c_{\mathrm{np}} e_0 \pm \varepsilon_{\mathrm{np}} e_{d+2}$, $u_{\mathrm{low}}^\pm := c_{\mathrm{low}} e_0 \pm r_{\mathrm{low}} e_{d+1}$, and $u_{s,k}^\pm := c_{s,k} e_0 \pm r_{s,k} e_{1+k}$ ($0 \le k \le d-1$).
- $U_{\mathrm{guilty}}$ ($2dM$ vectors): $2M$ copies of $u_{g,j} := c_g e_0 + r_g \sum_{k=0}^{d-1} A_{k,j} e_{1+k}$ for each $j \in \{1, \dots, d\}$.
- $V_{\mathrm{safe}}$ ($2d + 4$ vectors): $v_{\mathrm{np}}^\pm := c_{\mathrm{np}} e_0 \pm \varepsilon_{\mathrm{np}} e_{d+1}$, $v_{\mathrm{low}}^\pm := c_{\mathrm{low}} e_0 \pm r_{\mathrm{low}} e_{d+2}$, and $v_{s,k}^\pm := c_{s,k} e_0 \pm r_{s,k} e_{1+k}$ ($0 \le k \le d-1$).
- $V_{\mathrm{guilty}}$ ($2dM$ vectors): $2M$ copies of $v_{g,j} := c_g e_0 + r_g \sum_{k=0}^{d-1} B_{k,j} e_{1+k}$ for each $j \in \{1, \dots, d\}$.

Every vector has unit $\ell_2$-norm by construction and Lemma 1B(1). We check claims (1)–(5) in turn:

**1. Strict safety.**
- $u_{\mathrm{np}}^\pm$ vs. $v_{\mathrm{low}}^\pm$ (and symmetrically $u_{\mathrm{low}}^\pm$ vs. $v_{\mathrm{np}}^\pm$):
  $$\langle u_{\mathrm{np}}^\pm, v_{\mathrm{low}}^\pm \rangle = c_{\mathrm{np}} c_{\mathrm{low}} \pm \varepsilon_{\mathrm{np}} r_{\mathrm{low}} \ge \frac{c_g}{8}(2 c_{\mathrm{np}} - r_{\mathrm{low}}) > \frac{c_g}{8}(1.998 - 1) > 0.$$
- All other pairs involving $u_{\mathrm{np}}^\pm, u_{\mathrm{low}}^\pm, v_{\mathrm{np}}^\pm, v_{\mathrm{low}}^\pm$ have disjoint non-$e_0$ supports, so $\langle u, v \rangle = u_0 v_0 \ge c_{\mathrm{low}}^2 = c_g^2 / 16 > 0$.
- $u_{s,k}^\pm$ vs. $v_{s,k'}^\pm$: if $k \neq k'$, $c_{s,k} c_{s,k'} \ge 0.75^2 = 0.5625 > 0$; if $k = k'$, $\ge c_{s,k}^2 - r_{s,k}^2 = 2 c_{s,k}^2 - 1 \ge 2(0.75)^2 - 1 = 0.125 > 0$.
- $u_{s,k}^\pm$ vs. $v_{g,j}$ (and symmetrically $u_{g,j}$ vs. $v_{s,k}^\pm$): for $k = 0$, $B_{0,j} = 0$, so $\langle u_{s,0}^\pm, v_{g,j} \rangle = 0.75 c_g > 0$. For $1 \le k \le d-1$, $|B_{k,j}| = 1/\sqrt{d-1}$ by Lemma 1B(1), so
  $$\langle u_{s,k}^\pm, v_{g,j} \rangle \ge 0.75 c_g - \frac{\sqrt{7}}{4}\frac{r_g}{\sqrt{q^2 - 1}} > 0,$$
  because squaring and substituting $c_g^2 / r_g^2 = 0.8/q$ gives $\frac{9}{16}\cdot\frac{0.8}{q} > \frac{7}{16(q^2-1)} \iff 7.2(q^2 - 1) > 7q$, which holds for all $q \ge 8$ (at $q=8$: $453.6 > 56$).

**2. Negative fraction $> 1/2$.**
For guilty pairs, $\langle u_{g,i}, v_{g,j} \rangle = c_g^2 + r_g^2 (A^\top B)_{ij}$. By Lemma 1B(4), $(A^\top B)_{ij} = -\frac{1}{q+1}$ for exactly a $\frac{q+1}{2q}$ fraction of $(i,j)$, giving
$$c_g^2 - \frac{r_g^2}{q+1} = \frac{0.8(q+1) - q}{(q + 0.8)(q + 1)} = \frac{0.8 - 0.2q}{(q + 0.8)(q + 1)} < 0 \qquad (\text{all } q \ge 8),$$
and $(A^\top B)_{ij} = +\frac{1}{q-1}$ on the remaining pairs (strictly positive). Hence
$$p_- = \left(\frac{2dM}{2d + 4 + 2dM}\right)^2 \frac{q+1}{2q} = \frac{1}{2}\left(1 + \frac{1}{q}\right)(1 + x)^{-2}, \qquad x := \frac{d+2}{dM}.$$
For $q \ge 8$ ($d \ge 64$) and $M \ge 9q$, we have $x \le \frac{66}{64 \cdot 9q} = \frac{11}{96q} \le \frac{11}{768} < 1$, whence $(1+x)^2 = 1 + 2x + x^2 < 1 + 3x \le 1 + \frac{11}{32q} < 1 + \frac{1}{q}$. Therefore $p_- > 1/2$.

**3. Exact diagonal Gram matrix and strictly simple positive spectrum.**
Each safe pair $\{c e_0 + r e_a,\, c e_0 - r e_a\}$ contributes $2 c^2 e_0 e_0^\top + 2 r^2 e_a e_a^\top$ (strictly diagonal). By Lemma 1B(2)–(3), $A\mathbf{1}_d = \mathbf{0}_d$ (killing all $e_0$–horizontal cross terms) and $AA^\top = \frac{d}{d-1}(I_d - e e^\top)$, so the guilty block contributes $2dM c_g^2 e_0 e_0^\top + 2M r_g^2 \frac{d}{d-1}\sum_{k=1}^{d-1} e_{1+k} e_{1+k}^\top$. Thus $G_U$ is exactly diagonal with eigenvalues:
$$\lambda_{d+2} = 2\varepsilon_{\mathrm{np}}^2 = \frac{0.025}{q + 0.8}, \qquad \lambda_1 = 2r_{s,0}^2 = 0.875, \qquad \lambda_{d+1} = 2r_{\mathrm{low}}^2 = 2\left(1 - \frac{c_g^2}{16}\right),$$
$$\lambda_{1+k} = 2r_{s,k}^2 + 2M r_g^2\frac{d}{d-1} \quad (1 \le k \le d-1), \qquad \lambda_0 = 2c_{\mathrm{np}}^2 + 2c_{\mathrm{low}}^2 + 2\sum_{k=0}^{d-1} c_{s,k}^2 + 2dM c_g^2.$$
For all $q \ge 8$ and $M \ge 9q$:
- $0 < \lambda_{d+2} \le \frac{0.025}{8.8} < 0.003 < 0.875 = \lambda_1 < 1.988 < \lambda_{d+1} < 2$.
- Since $c_{s,k}$ strictly increases with $k$, $r_{s,k}^2$ strictly decreases, giving $\lambda_2 > \lambda_3 > \dots > \lambda_d$. Moreover, $\lambda_d > 2(0.36) + 2(9q)\frac{q}{q+0.8} > 131 > 2 > \lambda_{d+1}$.
- Finally, $\lambda_0 > 1.125 d + \frac{1.6 M q^2}{q+0.8}$ while $\lambda_2 < 0.875 + \frac{2 M q}{q+0.8}\cdot\frac{q^2}{q^2-1}$, so
  $$\lambda_0 - \lambda_2 > (1.125 d - 0.875) + \frac{2Mq}{q+0.8}\left(0.8 q - \frac{q^2}{q^2-1}\right) > 0,$$
  since $0.8q \ge 6.4 > 64/63 \ge q^2/(q^2-1)$.
Hence $0 < \lambda_{d+2} < \lambda_1 < \lambda_{d+1} < \lambda_d < \dots < \lambda_2 < \lambda_0$, and symmetrically for $G_V$ (with $d+1$ and $d+2$ swapped).

**4. Strict safety of every maximizer for every nonzero probe in $\bigcup_{i=0}^{d+2}\operatorname{span}(e_0, e_i) \setminus \{0\}$.**
We verify $U$; the proof for $V$ is identical (swapping $d+1 \leftrightarrow d+2$).
- **$i = 0$ (vertical axis, excluding the zero vector):** Every nonzero direction is a positive scalar multiple of $+e_0$ or $-e_0$. Along $+e_0$, $\max_{U_{\mathrm{safe}}} u_0 = c_{\mathrm{np}} > 0.999 > c_g$; along $-e_0$, $\max_{U_{\mathrm{safe}}}(-u_0) = -c_{\mathrm{low}} = -c_g/4 > -c_g$.
- **$i \in \{1, \dots, d+2\}$, nonzero direction $w = a e_0 + b e_i$ with $(a, b) \neq (0,0)$; set $b' := |b| \ge 0$:**
  - *Case $a \ge 0$:*
    - If $i = 1 + k$ ($0 \le k \le d-1$), every guilty vector satisfies $\langle w, u_{g,j} \rangle \le a c_g + b' \frac{r_g}{\sqrt{d-1}}$, whereas $\max_\pm \langle w, u_{s,k}^\pm \rangle = a c_{s,k} + b' r_{s,k} \ge 0.75 a + 0.6 b'$. Since $c_g < 0.302 < 0.75$, $\frac{r_g}{\sqrt{d-1}} < \frac{1}{\sqrt{63}} < 0.126 < 0.6$, and $(a, b') \neq (0,0)$, strict inequality holds.
    - If $i \in \{d+1, d+2\}$, every guilty vector has $u_i = 0$ and scores $a c_g$. For $a > 0$, $\max_\pm \langle w, u_{\mathrm{np}}^\pm \rangle \ge a c_{\mathrm{np}} > a c_g$; for $a = 0$ (so $b' > 0$), $u_{\mathrm{low}}^\pm$ scores $b' r_{\mathrm{low}} > 0$ ($i=d+1$) and $u_{\mathrm{np}}^\pm$ scores $b' \varepsilon_{\mathrm{np}} > 0$ ($i=d+2$).
  - *Case $a < 0$ (write $s := -a > 0$):*
    - If $i \in \{1, d+1, d+2\}$, every guilty vector has $u_i = 0$ and scores $-s c_g$, strictly beaten by $u_{\mathrm{low}}^\pm$ (score $\ge -s c_g / 4 > -s c_g$).
    - If $i = 1 + k$ ($1 \le k \le d-1$), every guilty vector scores at most $g(s, b') := -s c_g + b' \frac{r_g}{\sqrt{d-1}}$.
      - $u_{\mathrm{low}}^\pm$ (score $-s c_g/4$) strictly beats $g(s, b')$ whenever $\frac{b'}{s} < \frac{3 c_g \sqrt{d-1}}{4 r_g}$.
      - $u_{s,k}^\pm$ (score $> -0.8 s + 0.6 b'$) strictly beats $g(s, b')$ whenever $\frac{b'}{s} > \frac{0.8 - c_g}{0.6 - r_g/\sqrt{d-1}}$.
      - For every $q \ge 8$, the two open intervals overlap:
        $$\frac{0.8 - c_g}{0.6 - r_g/\sqrt{d-1}} < \frac{0.8}{0.6 - 1/\sqrt{63}} < 1.688 < 1.882 < \frac{3\sqrt{0.8}}{4}\sqrt{8 - \frac{1}{8}} \le \frac{3\sqrt{0.8}}{4}\sqrt{q - \frac{1}{q}} = \frac{3 c_g \sqrt{d-1}}{4 r_g}.$$
      Thus for all $s > 0$ and $b' \ge 0$, at least one of $u_{\mathrm{low}}^\pm$ or $u_{s,k}^\pm$ strictly beats every guilty vector.

**5. `MeanCam` and `MWU` invariance.**
Call a pair of distributions $(p, q)$ on $(U, V)$ *class-symmetric* if every safe pair $\{u^+, u^-\}$ (resp. $\{v^+, v^-\}$) carries equal probability and all $2dM$ guilty copies in $U$ (resp. $V$) carry equal probability. Uniform distributions $(p^{(1)}, q^{(1)})$ are class-symmetric. Under class symmetry, opposite safe pairs cancel in every non-$e_0$ coordinate and the guilty horizontal sum vanishes by Lemma 1B(2) ($A\mathbf{1}_d = B\mathbf{1}_d = \mathbf{0}_d$), so $\bar{v}^{(t)} = \bar{v}_0^{(t)} e_0$ and $\bar{u}^{(t)} = \bar{u}_0^{(t)} e_0$ with $\bar{v}_0^{(t)}, \bar{u}_0^{(t)} \ge c_{\mathrm{low}} > 0$. Consequently, $\langle u, \bar{v}^{(t)} \rangle = \bar{v}_0^{(t)} u_0$ depends only on $u_0$, is strictly minimized exclusively on the safe pair $u_{\mathrm{low}}^\pm$ (since $c_{\mathrm{low}} = c_g/4 < c_g < c_{s,k} < c_{\mathrm{np}}$), and any reweighting factor $f_t(\langle u, \bar{v}^{(t)} \rangle) > 0$ assigns equal multipliers to every safe pair and to all guilty vectors, preserving class symmetry for step $t + 1$ (under both simultaneous and alternating updates). By induction, every minimizer at every step $t \ge 1$ is strictly safe. $\blacksquare$

---

## 3. Theorem 2 — Repaired Oblivious Camera-Bank Barrier ($2^{\Theta(\sqrt{R})}$ Banks, $> 50\%$ Negative)

### Lemma 2 (Spherical-Cap Concentration — Standard)
For every integer $d \ge 3$, every fixed unit vector $w \in \mathbb{S}^{d-1}$, a Haar-random $z \sim \mathrm{Unif}(\mathbb{S}^{d-1})$, and every $t \in [0, 1)$,
$$\Pr[|\langle w, z \rangle| \ge t] \le (1 - t^2)^{(d-2)/2} \le \exp\!\left(-\frac{(d-2)t^2}{2}\right).$$

*Proof.* The case $t = 0$ is trivial ($1 \le 1$). For $t \in (0, 1)$, rotational invariance reduces $\langle w, z \rangle$ to $z_1$, which has density $\frac{1}{Z_d}(1 - u^2)^{(d-3)/2}$ on $(-1, 1)$ where $Z_d = \int_{-1}^1 (1 - u^2)^{(d-3)/2}\,du$. Substituting $u = \sqrt{t^2 + (1-t^2)v^2}$ for $v \in [0, 1)$ gives $1 - u^2 = (1 - t^2)(1 - v^2)$ and $\frac{du}{dv} = \frac{(1-t^2)v}{\sqrt{t^2 + (1-t^2)v^2}} \le \sqrt{1 - t^2}$ (interpreted at $v = 0$ as $0 \le \sqrt{1-t^2}$). Therefore
$$\Pr[|z_1| \ge t] = \frac{2}{Z_d}\int_t^1 (1-u^2)^{(d-3)/2}\,du \le (1-t^2)^{(d-2)/2}\cdot\frac{2}{Z_d}\int_0^1 (1-v^2)^{(d-3)/2}\,dv = (1-t^2)^{(d-2)/2}.$$
The second inequality follows from $1 - t^2 \le e^{-t^2}$. $\blacksquare$

---

### Theorem 2 (Oblivious $2^{\Theta(\sqrt{R})}$ Camera-Bank Barrier Above $50\%$ — Repaired Quantifiers)
Let $m \ge 5$, $q = 2^m \ge 32$, $d = q^2 = 4^m \ge 1{,}024$, and $R = d + 3$. Let $\mathcal{W}_U, \mathcal{W}_V \subset \mathbb{S}^{d-1}$ be **any two (possibly distinct)** fixed horizontal camera banks of size $|\mathcal{W}_U| = |\mathcal{W}_V| = K \ge 1$ satisfying
$$K < \frac{1}{2d}\exp\!\left(\frac{9(d-2)}{32\sqrt{d}}\right) = 2^{\Theta(\sqrt{R})}.$$
*(At $q = 32, d = 1{,}024$, the right-hand side is $\approx 3.8876$, allowing $K \in \{1, 2, 3\}$.)* Let $M \ge 1$ be any integer such that $N := (2K + 3) + dM \ge 8(2K + 3)q$. Then there exist unit-sphere clouds $U = U_{\mathrm{safe}} \sqcup U_{\mathrm{guilty}}$ and $V = V_{\mathrm{safe}} \sqcup V_{\mathrm{guilty}}$ in $\mathbb{S}^{R-1}$ of size $|U| = |V| = N$ such that:
1. **Strict safety:** $\langle u, v \rangle > 0$ whenever $u \in U_{\mathrm{safe}}$ or $v \in V_{\mathrm{safe}}$.
2. **Above-threshold negative mass ($> 50\%$):** $p_- := \Pr_{(u,v) \sim U \times V}[\langle u, v \rangle < 0] > 1/2$.
3. **Every nonzero probe in the oblivious tilt planes strictly maximizes on safe vectors:** Letting $\tilde{w} := (0, w, 0, 0) \in \mathbb{S}^{R-1}$ for $w \in \mathbb{S}^{d-1}$, for every $w \in \mathcal{W}_U$ and every nonzero direction $z \in \operatorname{span}(e_0, \tilde{w}) \setminus \{0\}$, every maximizer of $\langle z, \cdot \rangle$ over $U$ belongs to $U_{\mathrm{safe}}$; symmetrically, for every $w \in \mathcal{W}_V$ and every $z \in \operatorname{span}(e_0, \tilde{w}) \setminus \{0\}$, every maximizer of $\langle z, \cdot \rangle$ over $V$ belongs to $V_{\mathrm{safe}}$.
4. **`MeanCam` fooled:** Every minimizer of $\langle \cdot, \bar{v} \rangle$ over $U$ is in $U_{\mathrm{safe}}$, and every minimizer of $\langle \cdot, \bar{u} \rangle$ over $V$ is in $V_{\mathrm{safe}}$.

*(Scope warning: Unlike Theorem 1, Theorem 2 guarantees nothing against **data-dependent** probes outside $\mathcal{W}_U, \mathcal{W}_V$. Indeed, as `gpt-6.3-astra` demonstrated and `eraser7` confirms below, adaptive SVD immediately exposes guilty vectors in this oblivious cloud.)*

*Proof.* Take $M_3 := B_\alpha$ and $M_4 := -B_\beta$ for distinct $\alpha, \beta \in \mathbb{F}_q$ from Lemma 1, and set
$$c_g := \sqrt{\frac{0.9}{q + 0.9}}, \quad r_g := \sqrt{\frac{q}{q + 0.9}}, \quad c_s := 0.75, \quad r_s := \frac{\sqrt{7}}{4}, \quad c_{\mathrm{low}} := \frac{c_g}{10}, \quad r_{\mathrm{low}} := \sqrt{1 - c_{\mathrm{low}}^2},$$
together with the two overlap thresholds (`gpt-6.3-astra`'s quantifier repair):
$$t_0 := \frac{3}{4\sqrt{q}} \qquad (\text{same-side tilts}), \qquad t_1 := \frac{1}{\sqrt{q}} \qquad (\text{opposite-side safety}).$$

**Step 1 (Existence of rotation $Q \in O(d)$ via two-threshold union bound).**
Draw $Q \sim \mathrm{Haar}(O(d))$. For any fixed $w \in \mathbb{S}^{d-1}$ and any unit column $m$, $Qm \sim \mathrm{Unif}(\mathbb{S}^{d-1})$. Consider all $4Kd$ bad events:
- *$2Kd$ same-side events:* $|\langle w, Qm \rangle| \ge t_0$ for $(w, m) \in (\mathcal{W}_U \times \operatorname{cols}(M_3)) \cup (\mathcal{W}_V \times \operatorname{cols}(M_4))$.
  By Lemma 2 and $\ln(1 - x) \le -x - x^2/2$ ($x \in [0, 1)$), each event has probability at most
  $$(1 - t_0^2)^{(d-2)/2} = \exp\!\left(\frac{d-2}{2}\ln\!\left(1 - \frac{9}{16q}\right)\right) \le \exp\!\left(-\frac{9(d-2)}{32q} - \frac{81(d-2)}{1024 d}\right).$$
- *$2Kd$ opposite-side events:* $|\langle w, Qm \rangle| \ge t_1$ for $(w, m) \in (\mathcal{W}_U \times \operatorname{cols}(M_4)) \cup (\mathcal{W}_V \times \operatorname{cols}(M_3))$.
  By Lemma 2's exponential bound with $t_1^2 = 1/q$, each event has probability at most
  $$\exp\!\left(-\frac{d-2}{2q}\right) = \exp\!\left(-\frac{9(d-2)}{32q} - \frac{7(d-2)}{32q}\right).$$

Since $2Kd \exp\!\left(-\frac{9(d-2)}{32q}\right) < 1$ by hypothesis on $K$, a union bound over all $4Kd$ events yields total failure probability strictly less than
$$F(q) := \exp\!\left(-\frac{81(q^2 - 2)}{1024 q^2}\right) + \exp\!\left(-\frac{7(q^2 - 2)}{32 q}\right).$$
Both exponents decrease strictly as $q$ increases; at $q = 32$, $F(32) \approx 0.924088838 + 0.000924435 = 0.925013272 < 1$. Hence there exists $Q \in O(d)$ satisfying simultaneously:
$$\max_{\substack{(w,m) \in (\mathcal{W}_U \times \operatorname{cols}(M_3)) \\ \cup (\mathcal{W}_V \times \operatorname{cols}(M_4))}} |\langle w, Qm \rangle| < t_0 = \frac{3}{4\sqrt{q}}, \qquad \max_{\substack{(w,m) \in (\mathcal{W}_U \times \operatorname{cols}(M_4)) \\ \cup (\mathcal{W}_V \times \operatorname{cols}(M_3))}} |\langle w, Qm \rangle| < t_1 = \frac{1}{\sqrt{q}}.$$

**Step 2 (Cloud construction).**
- $U_{\mathrm{safe}}$ ($2K + 3$ vectors): $e_0$; $u_{\mathrm{low}}^\pm := c_{\mathrm{low}} e_0 \pm r_{\mathrm{low}} e_{d+1}$; and $u_{s,w}^\pm := c_s e_0 \pm r_s \tilde{w}$ for $w \in \mathcal{W}_U$.
- $U_{\mathrm{guilty}}$ ($dM$ vectors): $M$ copies of $u_{g,j} := c_g e_0 + r_g \widetilde{Q m_j}$ for each $m_j \in \operatorname{cols}(M_3)$.
- $V_{\mathrm{safe}}$ ($2K + 3$ vectors): $e_0$; $v_{\mathrm{low}}^\pm := c_{\mathrm{low}} e_0 \pm r_{\mathrm{low}} e_{d+2}$; and $v_{s,w}^\pm := c_s e_0 \pm r_s \tilde{w}$ for $w \in \mathcal{W}_V$.
- $V_{\mathrm{guilty}}$ ($dM$ vectors): $M$ copies of $v_{g,j} := c_g e_0 + r_g \widetilde{Q m'_j}$ for each $m'_j \in \operatorname{cols}(M_4)$.

**Step 3 (Strict safety, using opposite-side bound $t_1$).**
- Safe–safe: $\langle e_0, v \rangle \ge c_{\mathrm{low}} > 0$; $\langle u_{\mathrm{low}}^\pm, v_{\mathrm{low}}^\pm \rangle = c_{\mathrm{low}}^2 > 0$; $\langle u_{\mathrm{low}}^\pm, v_{s,w}^\pm \rangle = c_{\mathrm{low}} c_s > 0$; $\langle u_{s,w}^\pm, v_{s,w'}^\pm \rangle \ge c_s^2 - r_s^2 = 2(0.75)^2 - 1 = 0.125 > 0$.
- Safe–guilty: $e_0, u_{\mathrm{low}}^\pm$ against $v_{g,j}$ give $c_g, c_{\mathrm{low}} c_g > 0$. For $u_{s,w}^\pm$ ($w \in \mathcal{W}_U$) vs. $v_{g,j}$ ($m'_j \in \operatorname{cols}(M_4)$), the **opposite-side** bound $|\langle w, Q m'_j \rangle| < t_1 = 1/\sqrt{q}$ gives
  $$\langle u_{s,w}^\pm, v_{g,j} \rangle \ge c_s c_g - r_s r_g |\langle w, Q m'_j \rangle| > r_s r_g \left(\frac{c_s c_g}{r_s r_g} - \frac{1}{\sqrt{q}}\right) = \frac{r_s r_g}{\sqrt{q}}\left(\sqrt{\frac{8.1}{7}} - 1\right) > 0.$$
  Symmetrically for $V_{\mathrm{safe}} \times U_{\mathrm{guilty}}$ via $\mathcal{W}_V \times Q M_3$.

**Step 4 (Negative fraction $> 1/2$).**
Since $Q$ is orthogonal, $\langle Q m_i, Q m'_j \rangle = (M_3^\top M_4)_{ij} \in \{-1/q, +1/q\}$. On the $\frac{q+1}{2q}$ fraction with $-1/q$ (Lemma 1(3)), $\langle u_{g,i}, v_{g,j} \rangle = c_g^2 - r_g^2/q = \frac{-0.1}{q + 0.9} < 0$. Because $N \ge 8(2K+3)q$,
$$p_- = \left(1 - \frac{2K+3}{N}\right)^2 \frac{q+1}{2q} \ge \left(1 - \frac{1}{8q}\right)^2 \frac{1}{2}\left(1 + \frac{1}{q}\right) > \frac{1}{2}\left(1 - \frac{1}{4q}\right)\left(1 + \frac{1}{q}\right) = \frac{1}{2}\left(1 + \frac{3}{4q} - \frac{1}{4q^2}\right) > \frac{1}{2}.$$

**Step 5 (All nonzero oblivious tilt probes strictly maximize on safe vectors, using same-side bound $t_0$).**
Fix $w \in \mathcal{W}_U$ and any nonzero direction $z = a e_0 + b \tilde{w}$; let $b' := |b| \ge 0$.
- If $b' = 0$: for $a > 0$, $e_0$ scores $a > a c_g$; for $a < 0$, $u_{\mathrm{low}}^\pm$ scores $0.1 a c_g > a c_g$.
- If $a \ge 0$ and $b' > 0$: every guilty vector scores $< a c_g + b' r_g t_0$, whereas $u_{s,w}^\pm$ scores $a c_s + b' r_s$. For $q \ge 32$, $c_g \le \sqrt{0.9/32.9} < 0.1654 < 0.75 = c_s$ and $r_g t_0 < 3/(4\sqrt{32}) < 0.1326 < 0.6614 < r_s$, so $u_{s,w}^\pm$ strictly beats every guilty vector.
- If $a < 0$ and $b' > 0$: write $s := -a > 0$. Every guilty vector satisfies $\langle z, u_{g,j} \rangle < -s c_g + b' r_g t_0$ (strictly, since $b' > 0$ and $|\langle w, Q m_j \rangle| < t_0$).
  - A **sufficient condition** for $u_{\mathrm{low}}^\pm$ (score $-0.1 s c_g$) to strictly beat every guilty vector is $-0.1 s c_g \ge -s c_g + b' r_g t_0$, i.e., $\frac{b'}{s} \le \frac{0.9 c_g}{r_g t_0} = 1.2\sqrt{0.9}$.
  - A **sufficient condition** for $u_{s,w}^\pm$ (score $-s c_s + b' r_s$) to strictly beat every guilty vector is $-s c_s + b' r_s \ge -s c_g + b' r_g t_0$, i.e., $\frac{b'}{s} \ge \frac{c_s - c_g}{r_s - r_g t_0}$ (noting $r_s - r_g t_0 > 0.6614 - 0.1326 > 0.52 > 0$).
  - Using the exact identity $1.2\sqrt{0.9}\,r_g t_0 = 1.2\sqrt{0.9}\cdot\frac{3}{4\sqrt{q}}\,r_g = 0.9\sqrt{\frac{0.9}{q}}\,r_g = 0.9 c_g$ and $1.2\sqrt{0.9}\,r_s = 0.3\sqrt{6.3} = \sqrt{0.567} > 0.7528 > 0.75 = c_s$ (since $0.7528^2 = 0.56670784 < 0.567$), we obtain
    $$1.2\sqrt{0.9}\,(r_s - r_g t_0) - (c_s - c_g) = (\sqrt{0.567} - 0.75) + 0.1 c_g > 0.$$
    Hence $\frac{c_s - c_g}{r_s - r_g t_0} < 1.2\sqrt{0.9} = \frac{0.9 c_g}{r_g t_0}$, so the two sufficient ranges cover all $b'/s > 0$ and every maximizer over $U$ is strictly safe. Symmetrically for $V$ and $\mathcal{W}_V$.

**Step 6 (`MeanCam` fooled).**
Because $V_{\mathrm{safe}}$ is symmetric in all non-$e_0$ coordinates and $M_4 \mathbf{1}_d = (-B_\beta)\mathbf{1}_d = -q e$ (Lemma 1(2)), the mean $\bar{v} = \frac{1}{N}\sum_{v \in V} v$ equals $\bar{v}_0 e_0 - \frac{q M r_g}{N}\widetilde{Qe}$, where $\bar{v}_0 > \frac{dM}{N} c_g$. For $u_{\mathrm{low}}^\pm$, $\langle u_{\mathrm{low}}^\pm, \bar{v} \rangle = 0.1 c_g \bar{v}_0$. For every guilty $u_{g,j}$, since $m_j \in \operatorname{cols}(B_\alpha)$ has $(m_j)_e = +1/q$ (Lemma 1(2)), $\langle Q m_j, Qe \rangle = +1/q$, so
$$\langle u_{g,j}, \bar{v} \rangle - \langle u_{\mathrm{low}}^\pm, \bar{v} \rangle = 0.9 c_g \bar{v}_0 - \frac{M r_g^2}{N} > \frac{M}{N}\left(0.9 d c_g^2 - r_g^2\right) = \frac{M q}{N(q + 0.9)}(0.81 q - 1) > 0.$$
Thus every minimizer of $\langle \cdot, \bar{v} \rangle$ over $U$ is strictly safe. Symmetrically, $\bar{u} = \bar{u}_0 e_0 + \frac{q M r_g}{N}\widetilde{Qe}$ and $(m'_j)_e = -1/q$ gives the identical gap for $V$. $\blacksquare$

---

## 4. Proposition 3 — Fixed-Step Rounding Fragility on Full-Rank Regular `THR ∘ THR` (`G5`, Narrowed & Repaired)

This section retains a narrowly scoped, fully repaired version of the `G5` rounding example. It illustrates that **top-gate regularity plus strictly full-rank bottom-gate covariance does not protect against grid-misaligned fixed-step weight rounding**. It is **not** a general lower bound against polynomial approximations or `THR ∘ THR` algorithms, and the earlier draft's falsified SVD rank-64 indistinguishability claim is **withdrawn** (`gpt-6.3-astra` found negative-count discrepancies at rank 12 — `3,347 vs. 3,349` — and 10 other ranks, and exact arithmetic distinguishes the first moments immediately).

### Proposition 3 (Full-Rank Exact-50% `G5` Family & Exact Fixed-Step Collapse Criterion)
For every integer $r \ge 1$, every $n \ge \lceil \log_2(4r) \rceil$, every choice of positive integer micro weights $u_1, \dots, u_r \in \mathbb{Z}_{\ge 1}$ with $U := \sum_{k=1}^r u_k$, and every integer $M > U + 1$, there exists an explicit pair of depth-2 `THR ∘ THR` circuits $C_{\mathrm{YES}}, C_{\mathrm{NO}} : \{0, 1\}^n \to \{0, 1\}$ with $s = 3r$ bottom LTF gates sharing the same top weight vector $w \in \mathbb{Z}_{>0}^{3r}$ and differing only in their top thresholds $\Theta_{\mathrm{YES}} = rM - 1$ and $\Theta_{\mathrm{NO}} = rM + U + 1$, such that:
1. **Exact `Gap-UNSAT` separation:** $\Pr_{x \sim \{0,1\}^n}[C_{\mathrm{YES}}(x) = 1] = 1$ (100%) and $\Pr_{x \sim \{0,1\}^n}[C_{\mathrm{NO}}(x) = 1] = 1/2$ (exact 50%).
2. **Regular top gate & strictly positive-definite (full-rank $3r$) bottom-gate covariance:**
   $$\frac{\|w\|_\infty}{\|w\|_2} < \frac{1}{\sqrt{2r}}, \qquad \operatorname{rank}\!\big([\mathbf{1},\, g_1, \dots, g_{3r}]\big) = 3r + 1, \qquad \Sigma := \operatorname{Cov}_{x \sim \{0,1\}^n}(g(x)) \succ 0.$$
3. **Exact necessary-and-sufficient collapse criterion for fixed-step weight-only rounding:** Under nearest-multiple rounding $\widetilde{w}_i := \eta \lfloor w_i/\eta + \tfrac{1}{2} \rfloor$ with step size $\eta > 2\max_k u_k$ (so $\widetilde{u}_k = 0$ and $\widetilde{M} := \eta \lfloor M/\eta + \tfrac{1}{2} \rfloor$), keeping exact thresholds $\Theta_{\mathrm{YES}}, \Theta_{\mathrm{NO}}$, the rounded circuits $\widetilde{C}_{\mathrm{YES}}, \widetilde{C}_{\mathrm{NO}}$ satisfy
   $$\widetilde{C}_{\mathrm{YES}} \equiv \widetilde{C}_{\mathrm{NO}} \text{ pointwise on } \{0,1\}^n \quad \Longleftrightarrow \quad \{r\widetilde{M},\, (r+1)\widetilde{M}\} \cap [\Theta_{\mathrm{YES}},\, \Theta_{\mathrm{NO}}) = \varnothing.$$
4. **Joint weight-and-threshold rounding:** If $\Theta_{\mathrm{YES}}, \Theta_{\mathrm{NO}}$ are also rounded on the grid $\eta\mathbb{Z}$ and $\lfloor \Theta_{\mathrm{YES}}/\eta + \tfrac{1}{2}\rfloor = \lfloor \Theta_{\mathrm{NO}}/\eta + \tfrac{1}{2}\rfloor$, then $\widetilde{\Theta}_{\mathrm{YES}} = \widetilde{\Theta}_{\mathrm{NO}}$ and the two rounded circuits are identically equal pointwise.

*Proof.* Let $\ell(x) := \sum_{j=0}^{n-1} 2^j x_j$, which is a bijection $\{0, 1\}^n \to \{0, 1, \dots, 2^n - 1\}$. Because $n \ge \lceil \log_2(4r) \rceil$, we have $2^{n-1} \ge 2r$. Define $3r$ strictly increasing cut points in $\{1, \dots, 2^n - 1\}$:
$$a_k := 3k - 2, \quad c_k := 3k - 1 \quad (1 \le k \le r), \qquad b_k := 3k \quad (1 \le k \le r - 1), \qquad b_r := 2^{n-1} + r.$$
Observe that $b_r \le 2^{n-1} + 2^{n-2} < 2^n$ (indeed $(2^n - 1) - b_r = 2^{n-1} - r - 1 \ge r - 1 \ge 0$), $b_r - a_r = 2^{n-1} - 2r + 2 \ge 2$, and
$$1 = a_1 < c_1 < b_1 < a_2 < c_2 < b_2 < \dots < a_r < c_r < b_r \le 2^n - 1.$$
Thus the $r$ macro slabs $[a_k, b_k) \cap \mathbb{Z}$ are pairwise disjoint and have exact total cardinality
$$\sum_{k=1}^r (b_k - a_k) = 2(r - 1) + (2^{n-1} - 2r + 2) = 2^{n-1}.$$

Define the $3r$ bottom LTF gates: $g_{k,L}(x) := \mathbf{1}[\ell(x) \ge a_k]$ and $g_{k,R}(x) := \mathbf{1}[\ell(x) < b_k]$ (each with top weight $M$), and $h_k(x) := \mathbf{1}[\ell(x) \ge c_k]$ (with top weight $u_k$), for $k = 1, \dots, r$.

1. **Exact staircase identity and 100%-vs-50% gap:** For every $y = \ell(x) \in \{0, \dots, 2^n - 1\}$, a slab $[a_k, b_k)$ contributes $g_{k,L} + g_{k,R} = 2$ if $y \in [a_k, b_k)$ and $1$ otherwise (either $y < a_k < b_k$ gives $0+1$ or $a_k < b_k \le y$ gives $1+0$). Because the slabs are disjoint,
   $$K_{\mathrm{macro}}(x) := \sum_{k=1}^r \big(g_{k,L}(x) + g_{k,R}(x)\big) = r + \mathbf{1}\!\left[\ell(x) \in \bigcup_{k=1}^r [a_k, b_k)\right] \in \{r,\, r+1\}.$$
   Hence $S(x) := M K_{\mathrm{macro}}(x) + \sum_{k=1}^r u_k h_k(x)$ satisfies $S(x) \ge rM > \Theta_{\mathrm{YES}}$ for all $x$ (so $C_{\mathrm{YES}} \equiv 1$); outside the slabs, $S(x) \le rM + U < \Theta_{\mathrm{NO}}$ ($C_{\mathrm{NO}} = 0$); inside the slabs, $S(x) \ge (r+1)M > rM + U + 1 = \Theta_{\mathrm{NO}}$ since $M > U + 1$ ($C_{\mathrm{NO}} = 1$). Since the slabs contain exactly $2^{n-1}$ inputs, $\Pr[C_{\mathrm{NO}}(x) = 1] = 1/2$.
2. **Regularity and constructive full-rank covariance:** Clearly $\|w\|_\infty / \|w\|_2 = M / \sqrt{2rM^2 + \sum u_k^2} < 1/\sqrt{2r}$. For covariance rank, note that $g_{k,R} = 1 - \mathbf{1}[\ell \ge b_k]$, so $\operatorname{span}\{\mathbf{1}, g_{1,L}, g_{1,R}, \dots, h_r\} = \operatorname{span}\{\mathbf{1}, \mathbf{1}[\ell \ge t_1], \dots, \mathbf{1}[\ell \ge t_{3r}]\}$, where $0 < t_1 < \dots < t_{3r} \le 2^n - 1$ are the $3r$ sorted cuts. Evaluating these $3r + 1$ functions at the $3r + 1$ inputs $x^{(0)}, \dots, x^{(3r)}$ defined by $\ell(x^{(0)}) = 0$ and $\ell(x^{(j)}) = t_j$ yields the $(3r+1)\times(3r+1)$ **unit lower-triangular matrix** ($1$ on and below the diagonal, $0$ above), whose determinant is $1$. Hence $\{\mathbf{1}, g_1, \dots, g_{3r}\}$ are linearly independent on $\{0, 1\}^n$, so $v^\top g(x)$ is nonconstant for every nonzero $v \in \mathbb{R}^{3r}$ and $v^\top \Sigma v = \operatorname{Var}(v^\top g(x)) > 0$.
3. **Weight-only collapse criterion:** For $\eta > 2\max_k u_k$, $\widetilde{u}_k = 0$ for all $k$, so $\widetilde{S}(x) = \widetilde{M} K_{\mathrm{macro}}(x)$ attains both values $r\widetilde{M}$ (outside the slabs) and $(r+1)\widetilde{M}$ (inside the slabs). Since $\Theta_{\mathrm{YES}} < \Theta_{\mathrm{NO}}$, $\widetilde{C}_{\mathrm{YES}}(x) \neq \widetilde{C}_{\mathrm{NO}}(x)$ iff $\widetilde{S}(x) \in [\Theta_{\mathrm{YES}}, \Theta_{\mathrm{NO}})$. Thus pointwise equality holds iff neither $r\widetilde{M}$ nor $(r+1)\widetilde{M}$ lies in $[\Theta_{\mathrm{YES}}, \Theta_{\mathrm{NO}})$.
4. **Joint rounding:** Immediate from identical weights and equal rounded thresholds. $\blacksquare$

*(Honest scope notes: (i) Weight-only rounding does **not** collapse for all $\eta > 2U$: e.g., at $r=4, U=4, M=10^6$, choosing $\eta = 800{,}000$ (`gpt-6.3-astra`'s counterexample to the earlier lower-plateau-only criterion) gives $(r+1)\widetilde{M} = 4{,}000{,}000 \in [3{,}999{,}999,\, 4{,}000{,}005)$, preserving distinguishability; likewise any exact divisor $\eta = M/j > 2\max_k u_k$ preserves $\widetilde{M} = M$ and distinguishes $C_{\mathrm{YES}}, C_{\mathrm{NO}}$ with exact thresholds. (ii) By contrast, the earlier `G4` example in `eraser5` had **singular** rank-5 covariance — augmented rank 6 for 12 gates — due to affine dependencies among its paired gates.)*

---

## 5. Exact-Hypothesis Computational Verification (`eraser7_verified_mub_barriers.py`)

All checks were executed under exact theorem hypotheses in single-threaded Python (`eraser7_verified_mub_barriers.py`; Parts 7A and 7D use exact integer arithmetic for the MUB identities, unit lower-triangular evaluation matrices, and rounding outcomes, while Parts 7B–7C perform floating-point numerical checks over spectra, finite angular grids, and 25-step MWU simulations; the universal claims are established analytically above):

| Test | Construction & Exact Hypothesis Check | Verified Metrics |
|---|---|---|
| **7A** | Exact integer Lemma 1 & Lemma 1B ($q=8, d=64$; $q=16, d=256$) | Exact integer $B_\alpha^\top B_\alpha = I_d$, $A\mathbf{1}_d = B\mathbf{1}_d = 0$, $AA^\top = \frac{d}{d-1}(I-ee^\top)$, $A^\top B \in \{-\frac{1}{q+1}, +\frac{1}{q-1}\}$ (`36/64 = 56.25%`, `136/256 = 53.12%` neg) |
| **7B** | **Theorem 1** ($q=8, R=67, N=9{,}348, M=72$; numerical check) | **`neg = 54.6726%`**, `min_safe = 0.0056818`, `min_eig = 0.0028409`, `gap = 0.0023474`, `SVD = 0/134`, `Tilt = 0/5016`, live `MWU(25) = 0/50` (`drift = 7.5e-18`) |
| **7B** | **Theorem 1** ($q=16, R=259, N=74{,}244, M=144$; numerical check) | **`neg = 52.3891%`**, `min_safe = 0.0029762`, `min_eig = 0.0014881`, `gap = 0.0005862`, `SVD = 0/518`, `Tilt = 0/19608`, live `MWU(25) = 0/50` (`drift = 4.1e-18`) |
| **7B** | **Theorem 1** ($q=32, R=1{,}027, N=591{,}876, M=288$; numerical check) | **`neg = 51.2056%`**, `min_safe = 0.0015244`, `min_eig = 0.0007622`, `gap = 0.0001465`, `SVD = 0/2054`, `Tilt = 0/77976`, live `MWU(25) = 0/50` (`drift = 2.0e-18`) |
| **7C** | **Theorem 2** ($q=32, d=1{,}024, R=1{,}027, K=3 < 3.8876, N=3{,}081 \ge 2{,}304, \mathcal{W}_U \neq \mathcal{W}_V$; numerical check) | `ov_same = 0.12368 < t0 = 0.13258`, `ov_opp = 0.12113 < t1 = 0.17678`, `min_safe = +0.00027`, **`neg = 51.2617%`**, `360° hits = 0/216 (U), 0/216 (V)`, `MeanCam = fooled`. *(Honest scope check: adaptive SVD on this oblivious cloud yields `2,041` strict guilty catches + `2` ties on the unused auxiliary axis, out of `2,054` signed eigenvectors!)* |
| **7D** | **Proposition 3** (Exact integer closed-form `G5`, $n=14, r=4, s=12, M=10^6, U=4$; plus $(r=1,n=2), (r=2,n=3)$) | Exact unit lower-triangular eval submatrix PASS; exact `YES = 16,384/16,384 (100.0%)`, `NO = 8,192/16,384 (50.0000%)`, `aug_rank = 13/13`, `min_eig(Sigma) = 1.55e-05 > 0`. Exact weight-only collapse: `eta=350,000` (`True`), Astra's `eta=800,000` (`False`), exact divisor `eta=250,000` (`False`) — 100% match with exact criterion! |
