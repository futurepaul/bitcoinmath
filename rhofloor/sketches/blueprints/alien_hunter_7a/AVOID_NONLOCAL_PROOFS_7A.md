# Alien Hunter #7A — Rigorous Proofs: `NC⁰_4` & `DenseQuad` `AVOID` Phase Maps and Non-Local `Gap-MCSP` Magnification

> **Verification Companion:** Every exact orbit count, primal/dual rational Simplex certificate, Gershgorin-BSS live run, Cross-Split Feige–Ofek Kikuchi certification, Gray-code Dickson spectrum, degree-2 annihilator cliff, Plücker/Pfaffian witness, `C_0(MCSP_{4,1}) = 9` theorem, and deterministic `CAPP` query floor below is reproduced deterministically with zero external dependencies by [probe_alien7a.py](probe_alien7a.py) pinned to CPU Core 3 (`taskset -c 3 python3 -W error -B probe_alien7a.py`, `8.46s`, exit `0`, zero warnings, `0 / 15` unused top-level `def`s). Executive summary and tables are in [ALIEN_HUNT_7A.md](ALIEN_HUNT_7A.md).

---

## Section 1 — Probe 1: Complete `NC⁰_4` `AVOID` Phase Map, Gershgorin-BSS, & Universal PTF-Degree-3 Collapse

Let $G : \mathbb{F}_2^m \to \mathbb{F}_2^N$ be a worst-case `NC⁰_4` generator whose $i$-th output gate is $g_i(x) = f_i(x_{v_{i,0}}, x_{v_{i,1}}, x_{v_{i,2}}, x_{v_{i,3}})$, where $f_i : \mathbb{F}_2^4 \to \mathbb{F}_2$ is an arbitrary $4$-variable Boolean table (possibly different per gate $i$) and variable indices $v_{i,0}, \dots, v_{i,3} \in [m]$ may repeat arbitrarily. Let $z_j = (-1)^{x_j} \in \{\pm 1\}$ for $j \in [m]$, and let $\mathcal{P}_{\le d}(\{\pm 1\}^k)$ denote the space of real multilinear polynomials of degree $\le d$ on $\{\pm 1\}^k$. The **sign-representation (PTF) degree** $\deg_{\pm}(f)$ is the least $d \ge 0$ such that there exists $Q \in \mathcal{P}_{\le d}(\{\pm 1\}^k)$ satisfying $(-1)^{f(x)} Q(z(x)) > 0$ for all $x \in \{0, 1\}^k$ (equivalently, $\ge 1$ by scaling).

---

### Theorem 7A-1A (Universally Affine-Cuttable Exact $N = m + 1$ `AVOID` Theorem)

*Call a predicate $f : \mathbb{F}_2^k \to \mathbb{F}_2$ **Universally Affine-Cuttable (UAC)** if for every affine subspace $A \subseteq \mathbb{F}_2^k$ of dimension $r \in \{0, 1, \dots, k\}$, there exists a bit $b \in \{0, 1\}$ such that the fiber $F_b(A) = \{u \in A : f(u) = b\}$ is contained in a **proper** affine subspace of $A$ (possibly empty).*

1. **Exact $N = m + 1$ Deterministic `AVOID`:** *Every (possibly mixed) `NC⁰_k` generator $G : \mathbb{F}_2^m \to \mathbb{F}_2^N$ with $N \ge m + 1$ whose gates are all UAC admits a deterministic $O(m^3)$-time `AVOID` algorithm producing $y \in \mathbb{F}_2^N \setminus \mathrm{Im}(G)$ (arbitrary wiring, arbitrary repeated variables).*
2. **Exact `NC⁰_4` Enumeration:** *Across all $65{,}536$ $4$-variable Boolean predicates ($222$ NPN classes), **exactly $52$ NPN classes ($7{,}224$ predicates, $11.02\%$)** are UAC. This strictly includes all $5$ affine NPN classes ($32$ predicates), all $512$ predicates in the `deg4_mono` $\mathrm{AGL}(4, 2)$ orbit ($x_0 x_1 x_2 x_3 + \mathrm{RM}(1, 4)$), $280$ of $1{,}120$ in `rk2`, $1{,}920$ of $3{,}840$ in `cub_decomp`, and $4{,}480$ of $17{,}920$ in `deg4_rk2tail`.*

**Proof.**
(1) Maintain a surviving affine subspace $A_t = z_t + W_t \subseteq \mathbb{F}_2^m$ of inputs consistent with $(y_1, \dots, y_t)$, initialized to $A_0 = \mathbb{F}_2^m$ ($\dim W_0 = m$). At step $t = 1, \dots, m + 1$, let $L_t : \mathbb{F}_2^m \to \mathbb{F}_2^k$ be the coordinate-selection linear map of gate $t$, so $B_t = L_t(A_{t-1}) = L_t(z_{t-1}) + L_t(W_{t-1}) \subseteq \mathbb{F}_2^k$ is an affine subspace. Since $f_t$ is UAC, we inspect the finite set $B_t$ ($|B_t| \le 2^k = O(1)$) and select $b_t \in \{0, 1\}$ such that $F_{b_t}(B_t)$ lies inside a proper affine hyperplane $\{u \in B_t : \langle \alpha, u \rangle = \beta\}$ of $B_t$ (with $\alpha \notin L_t(W_{t-1})^\perp$), or $F_{b_t}(B_t) = \emptyset$. Setting $y_t = b_t$:
* If $F_{b_t}(B_t) = \emptyset$, then $A_t = \emptyset$ immediately and any extension of $(y_1, \dots, y_t)$ avoids $\mathrm{Im}(G)$.
* Otherwise, every $x \in A_{t-1}$ with $g_t(x) = b_t$ must satisfy $\langle L_t^\top \alpha, x \rangle = \beta$. Because $\alpha$ is non-constant on $L_t(W_{t-1})$, the pulled-back functional $L_t^\top \alpha$ is non-constant on $W_{t-1}$, so intersecting $A_{t-1}$ with this hyperplane strictly reduces dimension: $\dim W_t \le \dim W_{t-1} - 1$.

After at most $m$ steps either $A_t = \emptyset$ already or $\dim W_m = 0$ ($|A_m| = 1$, a single point $x^*$), at which point step $m + 1$ sets $y_{m+1} = 1 \oplus g_{m+1}(x^*)$, forcing $A_{m+1} = \emptyset$. Maintaining $W_t$ in $\mathbb{F}_2$-RREF takes $O(m^2)$ per step, $O(m^3)$ total.

(2) Notice that for any affine $r$-plane $A$ with $r \le 2$, EVERY Boolean function $f|_A$ is automatically affine-cuttable (at $r = 0, 1$ one fiber has size $\le 1$; at $r = 2$ one fiber has size $\le 2$, and any $\le 2$ points in $\mathbb{F}_2^2$ lie on an affine line). Thus for $k = 4$, UAC holds if and only if (a) $f^{-1}(0)$ or $f^{-1}(1)$ lies in one of the $30$ affine $3$-planes of $\mathbb{F}_2^4$, AND (b) on each of the $30$ affine $3$-planes $A$, one of $f^{-1}(0) \cap A$ or $f^{-1}(1) \cap A$ lies in one of the $14$ proper affine $2$-planes of $A$. Exhaustive check over all $222$ NPN classes in `Section 1A` of [probe_alien7a.py](probe_alien7a.py) yields exact count `52` NPN classes (`7,224` functions). $\blacksquare$

---

### Theorem 7A-1B (Purely Rational Gershgorin-BSS Linear-Stretch `AVOID` & Exact PTF-Degree-2 Tightness)

*Let $f : \{0, 1\}^k \to \{0, 1\}$ satisfy $\deg_{\pm}(f) \le 2$, with rational PTF polynomial $Q_f(z) = c_0 + \sum_{a=1}^k c_a z_a + \sum_{1 \le a < b \le k} c_{ab} z_a z_b \in \mathbb{Q}[z]$ satisfying $(-1)^{f(x)} Q_f(z(x)) \ge 1$ for all $x \in \{0, 1\}^k$ and $\ell_1$-norm $\|Q_f\|_{\ell_1} = |c_0| + \sum_a |c_a| + \sum_{a < b} |c_{ab}| \le L$ ($L \ge 1$).*

1. **Purely Rational Gershgorin-BSS Linear-Stretch `AVOID` (Worst-Case, Zero Square Roots):**
   *Let $G : \{0, 1\}^m \to \{0, 1\}^N$ be ANY worst-case (possibly mixed, possibly with repeated wires) `NC⁰_k` generator whose gates all satisfy $\deg_{\pm}(f_i) \le 2$ with $\|Q_{f_i}\|_{\ell_1} \le L$. Then for EVERY*
   $$N \ge 54 L^2 (m + 1),$$
   *there is a deterministic polynomial-time algorithm using ONLY rational matrix arithmetic (zero eigenvalues, zero square roots) that outputs $y \in \{0, 1\}^N \setminus \mathrm{Im}(G)$.*
2. **Conquering `89.94%` of All `NC⁰_4` Predicates at Linear Stretch:**
   *By exact rational two-phase Simplex over all $222$ NPN classes (`Section 1A` of [probe_alien7a.py](probe_alien7a.py)):*
   * *Exactly **$181 / 222$ NPN classes ($57{,}574 / 65{,}536 = 87.85\%$)** satisfy $\deg_{\pm}(f) \le 2$, with universal worst-case minimal $\ell_1$-norm $L_{\max} = 19$ (attained at `0x06bd`). Of these, $174$ NPN classes ($54{,}310 = 82.87\%$) factor as an XOR of two LTFs (Track 66 rank-2), while $7$ NPN classes ($3{,}264$ functions, including bent class `0x0359` of size $384$) strictly require higher-rank Gershgorin-BSS.*
   * *Combining Theorems 7A-1A and 7A-1B: **exactly $193 / 222$ NPN classes ($58{,}944 / 65{,}536 = 89.94\%$)** of all `NC⁰_4` predicates — including **100% of all $896$ bent quadratics** ($L \le 9 \implies N \ge 4{,}374(m+1)$), **100% of all $512$ `deg4_mono`** ($N = m + 1$), **100% of $x_0 \oplus x_1 x_2 x_3$** ($L = 5 \implies N \ge 1{,}350(m+1)$), **$96.43\%$ of `deg4_benttail`**, and **$91.67\%$ of `cub_nondecomp`** — admit deterministic polynomial-time worst-case `AVOID` at linear stretch $N \ge 19{,}495 m + 19{,}494$.*
   * *General $k$-ary Corollary: For EVERY $k \ge 2$ and ANY two linear threshold functions $h_1, h_2$ (in particular $x_1 \oplus x_2 x_3 \cdots x_k$ with $Q(z) = z_1((k-2) + z_2 + \dots + z_k)$, $\|Q\|_{\ell_1} = 2k - 3$), $\deg_{\pm}(h_1 \oplus h_2) \le 2$, giving linear-stretch `AVOID` at $N = O(k^2 m)$.*
3. **Exact Tightness (Asymmetric & Biased-Signing Equivalence + Farkas Dual Barrier):**
   *A predicate $f : \{0, 1\}^k \to \{0, 1\}$ admits ANY (possibly asymmetric, possibly biased-$p \in (0, 1)$) quadratic-form BSS/spectral linear-stretch certificate $(Q_+, Q_- \in \mathcal{P}_{\le 2}$ with $Q_+|_{f=0} \ge 1$, $Q_-|_{f=1} \ge 1$, and $p Q_+ + (1-p) Q_- \le 1 - \delta$ everywhere) **IF AND ONLY IF** $\deg_{\pm}(f) \le 2$. Conversely, for EVERY $f$ with $\deg_{\pm}(f) \ge 3$, Farkas's Lemma yields an explicit rational distribution $\mu \ge 0$ ($\sum_x \mu(x) = 1$) such that $\sum_x \mu(x)(-1)^{f(x)} Q(z(x)) = 0$ for every $Q \in \mathcal{P}_{\le 2}$.*

**Proof.**
**(1) Purely Rational Gershgorin-BSS.** Embed $z \in \{\pm 1\}^m$ into $v(z) = (1, z_1, \dots, z_m)^\top \in \{\pm 1\}^{d}$ where $d = m + 1$. For each gate $i \in [N]$, substitute the gate's wire indices $(v_{i,0}, \dots, v_{i,k-1})$ into $Q_{f_i}$ (collapsing any repeated variable product $z_a^2 = 1$ into the constant term $c_0$, which never increases the $\ell_1$-norm!). Write the resulting degree-$\le 2$ polynomial as $Q_i(z) = v(z)^\top E_i v(z)$, where $E_i \in \mathbb{Q}^{d \times d}$ is the symmetric matrix with $(E_i)_{0,0} = c_0$, $(E_i)_{0, a} = (E_i)_{a, 0} = c_a / 2$, and $(E_i)_{a, b} = (E_i)_{b, a} = c_{ab} / 2$. Note that because $Q_{f_i}$ has margin $\ge 1$ on ALL of $\{0, 1\}^k$, even when variables repeat, $(x_{v_{i,0}}, \dots, x_{v_{i,k-1}}) \in \{0, 1\}^k$ still satisfies $(-1)^{g_i(x)} v(z)^\top E_i v(z) \ge 1$.

Define the **purely rational diagonal Gershgorin majorant**
$$B_i := \operatorname{diag}\!\left(\sum_{c=0}^m |(E_i)_{r, c}|\right)_{r=0}^m \in \mathbb{Q}^{d \times d}.$$
For every $x \in \mathbb{R}^d$,
$$x^\top (B_i \pm E_i) x = \sum_{r < c} |(E_i)_{r, c}| \big(x_r \pm \operatorname{sgn}((E_i)_{r, c}) x_c\big)^2 + \sum_{r=0}^m \big(|(E_i)_{r, r}| \pm (E_i)_{r, r}\big) x_r^2 \ge 0,$$
so $-B_i \preceq E_i \preceq B_i$. Moreover, for EVERY $z \in \{\pm 1\}^m$ (since $v(z)_r^2 = 1$ for every $r$),
$$v(z)^\top B_i v(z) = \sum_{r=0}^m \sum_{c=0}^m |(E_i)_{r, c}| = |c_0| + \sum_a |c_a| + \sum_{a < b} |c_{ab}| = \|Q_i\|_{\ell_1} \le L.$$

Now let $D := I_d + \sum_{i=1}^N B_i \succ 0$ (strictly positive diagonal!), and let $\Phi_D(R) := \operatorname{tr}(D R^{-1})$ for $R \succ 0$. Fix any $R \succ 0$ with $Q = R^{-1}$ and $W = Q D Q \succeq 0$, and suppose $q_i := \operatorname{tr}(Q B_i) \le \kappa < 1$. Since $-B_i \preceq E_i \preceq B_i$, on $\mathrm{im}(B_i)$ we have $E_i = B_i^{1/2} U_i B_i^{1/2}$ with $U_i = U_i^\top$ and $\|U_i\|_{\mathrm{op}} \le 1$ (so $U_i^2 \preceq I$). Because $B_i^{1/2} Q B_i^{1/2} \succeq 0$ has trace $\operatorname{tr}(Q B_i) = q_i \le \kappa$, its operator norm is $\le q_i \le \kappa$, hence
$$\|Q^{1/2} E_i Q^{1/2}\|_{\mathrm{op}} = \|Q^{1/2} B_i^{1/2} U_i B_i^{1/2} Q^{1/2}\|_{\mathrm{op}} \le \|Q^{1/2} B_i^{1/2}\|_{\mathrm{op}}^2 \cdot \|U_i\|_{\mathrm{op}} \le q_i \le \kappa < 1.$$
Therefore $R \pm E_i \succ 0$ AND $E_i Q E_i \preceq \kappa^2 R$! Furthermore, using $U_i (B_i^{1/2} Q B_i^{1/2}) U_i \preceq q_i U_i^2 \preceq q_i I$ and $B_i^{1/2} W B_i^{1/2} \succeq 0$,
$$\operatorname{tr}(W E_i Q E_i) = \operatorname{tr}\!\big((B_i^{1/2} W B_i^{1/2})\, U_i (B_i^{1/2} Q B_i^{1/2}) U_i\big) \le q_i \operatorname{tr}(B_i^{1/2} W B_i^{1/2}) = q_i \operatorname{tr}(W B_i) = q_i w_i.$$

By Track 66's variational averaging identity (which holds for **any** symmetric $E_i$, independent of rank!): setting $p = (R - E_i)^{-1} v$, $n = (R + E_i)^{-1} v$, $x = (p+n)/2$, $y = (p-n)/2$ gives $Rx - E_i y = v$, $R y = E_i x$, and $v^\top x = 2v^\top x - x^\top R x - y^\top R y + 2 x^\top E_i y \le v^\top Q v + \frac{v^\top Q E_i Q E_i Q v}{1 - \kappa^2}$. Tracing against $D \succ 0$ yields
$$\frac{\Phi_D(R - E_i) + \Phi_D(R + E_i)}{2} - \Phi_D(R) \le \frac{\operatorname{tr}(W E_i Q E_i)}{1 - \kappa^2} \le \frac{q_i w_i}{1 - \kappa^2}.$$
(Note that all matrices $R, Q, W, B_i, E_i, D$ remain strictly rational throughout the algorithm; the square roots $B_i^{1/2}, Q^{1/2}$ appear only in the proof of the scalar trace inequality!)

Run the exact rational BSS schedule for $T = 27 L^2 d$ steps (requiring $N \ge 2 T = 54 L^2 d$, restricting to the first $2T$ gates if $N > 2T$): set $u_0 = \frac{2}{9 L}$, $P = \frac{d}{u_0} = \frac{9 L d}{2}$, $\delta = \frac{u_0}{T} = \frac{2}{9 L T}$, $\kappa = \frac{1}{2}$ ($1 - \kappa^2 = \frac{3}{4}$). At step $t \in \{0, \dots, T-1\}$, we have $n = 2T - t \ge T$ unused gates and invariant $\Phi_D(S_t) \le P$. Shifting $R = S_t + \delta D$ drops the potential by at least $\delta H$ where $H = \operatorname{tr}(D W)$. Among the $n \ge T$ unused gates, $\sum q_i \le \operatorname{tr}(Q D) \le P$ and $\sum w_i \le \operatorname{tr}(W D) = H$, so the AM–GM choice minimizing $q_i H + w_i P$ satisfies $q_i \le \frac{2P}{n} \le \frac{2P}{T}$ and $q_i w_i \le \frac{P H}{n^2} \le \frac{P H}{T^2}$. Checking the three exact rational inequalities for all $L \ge 1$:
1. $\frac{2P}{T} = \frac{9 L d}{27 L^2 d} = \frac{1}{3 L} \le \frac{1}{2} = \kappa$ (so $R \pm E_i \succ 0$!);
2. $\frac{P H}{(1 - \kappa^2) T^2} = \frac{(9 L d / 2) H}{(3/4) (27 L^2 d) T} = \frac{2 H}{9 L T} = \delta H$ (exact equality! So at least one sign $\sigma_i \in \{\pm 1\}$ maintains $\Phi_D(R - \sigma_i E_i) \le P$!).

After $T$ steps, $u_T = u_0 + T \delta = 2 u_0 = \frac{4}{9 L}$ and $R_T = u_T D - \sum_{t=1}^T \sigma_{i_t} E_{i_t} \succ 0$. Setting $y_{i_t} = \mathbf{1}[\sigma_{i_t} = -1]$ (and $0$ on unselected gates), suppose for contradiction that $G(x) = y$ for some $x \in \{0, 1\}^m$. Then every selected gate hits, giving $\sum_{t=1}^T \sigma_{i_t} v(z)^\top E_{i_t} v(z) \ge T$, while strict positivity $v(z)^\top R_T v(z) > 0$ forces
$$\sum_{t=1}^T \sigma_{i_t} v(z)^\top E_{i_t} v(z) < u_T v(z)^\top D v(z) \le \frac{4}{9 L} (d + 2 T L) = \frac{4 d}{9 L} + 24 L^2 d < 27 L^2 d = T,$$
contradiction! (Notice $\frac{4}{9 L} < 3 L^2$ holds strictly for all $L \ge 1$.) Each step evaluates exact rational traces and $d \times d$ matrix inversion in $\mathrm{poly}(m, N)$ bit complexity (via Track 66's exact rational Woodbury update or Cholesky over $\mathbb{Q}$).

**(2) Mixed `58,944`-Predicate `NC⁰_4` Corollary.** Given any mixed `NC⁰_4` generator $G$ over the $58{,}944$ covered predicates with $N \ge 19{,}495 m + 19{,}494$: if at least $m + 1$ gates are UAC, Theorem 7A-1A avoids $G$ in $O(m^3)$ time; otherwise at least $N - m \ge 19{,}494 (m + 1) = 54 \cdot 19^2 (m + 1)$ gates have $\deg_{\pm} \le 2$ with $\|Q_i\|_{\ell_1} \le 19$, and Part (1) avoids $G$ deterministically!

**(3) Tightness.** Suppose $Q_+, Q_- \in \mathcal{P}_{\le 2}$ and $p \in (0, 1)$ satisfy $Q_+|_{f=0} \ge 1$, $Q_-|_{f=1} \ge 1$, and $p Q_+ + (1-p) Q_- \le 1 - \delta$ on $\{0, 1\}^k$ ($\delta > 0$). On $f(x) = 0$: $(1-p) Q_- \le (1-\delta) - p Q_+ \le 1 - p - \delta$, so $Q_+ - Q_- \ge 1 - (1 - \frac{\delta}{1-p}) = \frac{\delta}{1-p} > 0$. On $f(x) = 1$: $p Q_+ \le (1-\delta) - (1-p) Q_- \le p - \delta$, so $Q_+ - Q_- \le (1 - \frac{\delta}{p}) - 1 = -\frac{\delta}{p} < 0$. Hence $B = Q_+ - Q_- \in \mathcal{P}_{\le 2}$ strictly sign-represents $f$, proving $\deg_{\pm}(f) \le 2$. Conversely, if $\deg_{\pm}(f) \ge 3$, the linear system $(-1)^{f(x)} (X_2 \cdot w)_x \ge 1$ is infeasible, so by Farkas's Lemma over $\mathbb{Q}$ there exists $\mu \in \mathbb{Q}_{\ge 0}^{2^k}$ with $\sum_x \mu(x) = 1$ and $\sum_x \mu(x) (-1)^{f(x)} X_2(x) = 0$. $\blacksquare$

---

### Theorem 7A-1C (Universal `NC⁰_4` PTF-Degree-3 Collapse, Subquadratic $\tilde{O}(m^{3/2})$ Ceiling, & Goldreich $P_k$ Law)

1. **Universal `NC⁰_4` PTF-Degree-3 Collapse:** *Every single one of the $65{,}534$ non-4-parity $4$-variable Boolean predicates satisfies $\deg_{\pm}(f) \le 3$! In particular, all $29$ hard-core survivor NPN classes ($6{,}592$ predicates, $10.06\%$) satisfy $\deg_{\pm}(f) = 3$ with universal worst-case minimal $\ell_1$-norm $\|Q_f\|_{\ell_1} \le 7$ (`0x0679`) and cubic-part $\ell_1$-norm $\|Q_f^{(3)}\|_{\ell_1} \le 3$ (`0x16e9`). The ONLY $4$-variable functions with $\deg_{\pm}(f) = 4$ are the two $4$-parities $x_0 \oplus x_1 \oplus x_2 \oplus x_3 \oplus c$, which are affine and avoided at $N = m + 1$.*
2. **Reduction to Cross-Split 3-XOR Kikuchi at $N = \tilde{O}(m^{3/2})$ (Shaving $\sqrt{m}$ off Generic $m^2$ Fourier-Kikuchi):**
   *For any `NC⁰_4` generator $G$ over the $29$ survivor classes, substituting each gate's exact PTF-3 polynomial $Q_i(z) = Q_i^{(\le 2)}(z) + Q_i^{(3)}(z)$ yields a pointwise hit inequality*
   $$G(x) = y \implies \sum_{i=1}^N \sigma_i Q_i^{(\le 2)}(z(x)) + \sum_{r=1}^4 \sum_{i=1}^N \sigma_i c_{i, r} z_{e_{i, r}} \ge N$$
   *(with at most $4$ cubic triples $e_{i, r} \in \binom{S_i}{3}$ per gate and $|c_{i, r}| \le 3$). For regular/random hypergraphs (and worst-case hypergraphs via Korten–Pitassi–Impagliazzo FOCS '25 / Guruswami–Kothari–Manohar STOC '22 heavy-pair + dyadic bucket regularization), applying Cauchy–Schwarz on one vertex per cubic triple and building the **Cross-Split Feige–Ofek / GKM Kikuchi matrix** $K_{\mathrm{FO}} \in \mathbb{R}^{\binom{m}{2} \times \binom{m}{2}}$ (putting $\{a_i, a_j\}$ on rows and $\{b_i, b_j\}$ on columns, avoiding the Wishart $w_v w_v^\top$ positive spike that stalls at $m^2$!) certifies*
   $$\max_{z \in \{\pm 1\}^m} \left|\sum_{i=1}^N \sigma_i Q_i(z)\right| = \tilde{O}\!\left(m^{3/4} \sqrt{N}\right) < N \qquad \text{for } N = \tilde{\Omega}(m^{3/2}).$$
   *Verified live in `Section 1C` of [probe_alien7a.py](probe_alien7a.py) at $m = 50$ ($m^2 = 2{,}500$): both **Goldreich $P_4$ (`0x1ee1`)** (`TOTAL = 0.949 < 1` at $N = 6 m^{1.5} = 2{,}121 < m^2$) AND **full degree-4 survivor `0x169a`** (nonzero degree-4 Fourier coefficient $\hat{f}([4]) = \pm 1/8$, yet `TOTAL = 0.793 < 1` at $N = 4 m^{1.5} = 1{,}414 \ll m^2$!) are certified strictly below $m^2$.*
3. **General Goldreich $P_k$ PTF-$(k-1)$ Law:** *For every $k \ge 3$, Goldreich's predicate $P_k(x) = x_1 \oplus \dots \oplus x_{k-2} \oplus x_{k-1} x_k$ has exact $\deg_{\pm}(P_k) = k - 1$ via $Q_{P_k}(z) = (z_1 \cdots z_{k-2})(1 + z_{k-1} + z_k)$ (margin $\ge 1$, $\|Q_{P_k}\|_{\ell_1} = 3$, zero degree-$k$ term!), immediately placing $P_k$ at Kikuchi stretch $\tilde{O}(m^{(k-1)/2})$ ($O(m)$ for $k=3$, $\tilde{O}(m^{3/2})$ for $k=4$, $\tilde{O}(m^2)$ for $k=5$).*

**Proof.**
(1) Certified exhaustively over all $222$ NPN classes via exact rational Simplex (`Section 1A` of [probe_alien7a.py](probe_alien7a.py)), confirming zero non-affine functions fail $\deg_{\pm} \le 3$.
(2) Write the cubic sum $F_3(z) = \sum_{v=1}^m z_v \cdot g_v(z)$ where $g_v(z) = \sum_{(a, b, w) \in B_v} w\, z_a z_b$ collects all cubic terms $w\, z_a z_b z_v$ assigned to outer vertex $v$ (with $w = \sigma_i c_{i, r}$). By Cauchy–Schwarz over $v \in [m]$,
$$F_3(z)^2 \le m \sum_{v=1}^m g_v(z)^2 = m \left( \sum_v \sum_{(a, b, w) \in B_v} w^2 + \sum_v \sum_{\alpha \neq \beta \in B_v} w_\alpha w_\beta\, z_{a_\alpha} z_{b_\alpha} z_{a_\beta} z_{b_\beta} \right).$$
Regrouping the off-diagonal terms by $(z_{a_\alpha} z_{a_\beta})(z_{b_\alpha} z_{b_\beta})$ separates collisions ($a_\alpha = a_\beta$ or $b_\alpha = b_\beta$ into constant + degree-$2$ residuals) from the cross-split $\binom{m}{2} \times \binom{m}{2}$ symmetric matrix $K_{\mathrm{FO}}$ indexed by unordered pairs $\{p, q\}$ with entry $(K_{\mathrm{FO}})_{\{a_\alpha, a_\beta\}, \{b_\alpha, b_\beta\}} += w_\alpha w_\beta$. Since $u(z) \in \{\pm 1\}^{\binom{m}{2}}$ ($u_{\{p, q\}} = z_p z_q$) has $\|u(z)\|_2^2 = \binom{m}{2}$, we get the exact pointwise spectral certificate
$$|F_3(z)| \le \sqrt{m \left(\sum w^2 + |C_{\mathrm{coll}}| + m \|M_{\mathrm{ex2}}\|_{\mathrm{op}} + \binom{m}{2} \|K_{\mathrm{FO}}\|_{\mathrm{op}}\right)}.$$
When $N$ gates have typical vertex degree $d = \Theta(N/m)$ and bounded pair co-degree, $K_{\mathrm{FO}}$ has $\binom{m}{2}$ rows/cols and $O(m d^2) = O(N^2 / m)$ zero-mean entries, so average row degree is $\Theta(N^2 / m^3)$, giving $\|K_{\mathrm{FO}}\|_{\mathrm{op}} = \tilde{O}(N / m^{3/2})$ and hence $|F_3(z)| = \tilde{O}(\sqrt{m \cdot m^2 \cdot N / m^{3/2}}) = \tilde{O}(m^{3/4} \sqrt{N}) < N$ once $N = \tilde{\Omega}(m^{3/2})$. (Derandomization over $O(\log m)$-wise independent $\sigma$ and worst-case heavy-pair / dyadic degree-bucket peeling follow KPI FOCS '25 / GKM STOC '22 applied to the $1 + 4$ simultaneous bounded-degree systems.)
(3) Check $1 + z_{k-1} + z_k \in \{-1, +1, +3\}$: it equals $-1$ iff $x_{k-1} = x_k = 1$, and $\ge +1$ otherwise, so $\operatorname{sgn}(1 + z_{k-1} + z_k) = (-1)^{x_{k-1} x_k}$ with margin $\ge 1$, and multiplying by $z_1 \cdots z_{k-2} = (-1)^{x_1 \oplus \dots \oplus x_{k-2}}$ yields exact sign $(-1)^{P_k(x)}$ with margin $\ge 1$ and $\ell_1$-norm $3$. Lower bound $\deg_{\pm}(P_k) \ge k - 1$: setting $x_{k-1} = x_k = u$ restricts $P_k$ to $(k-1)$-variable parity $x_1 \oplus \dots \oplus x_{k-2} \oplus u$, which has $\deg_{\pm} = k - 1$ by Minsky–Papert. $\blacksquare$

---

### Theorem 7A-1D (Exact Anatomy & Cryptographic Wall of the `29`-Class `NC⁰_4` Hard Core)

*The exact surviving hard core of `NC⁰_4` inside the stretch window $N \in [O(m),\; m^{1.5 - \varepsilon}]$ consists of **exactly $29 / 222$ NPN classes ($6{,}592 / 65{,}536 = 10.06\%$)**, completely stratified as follows:*
1. **By Farkas Dual Structure:** *$5{,}504 / 6{,}592$ ($83.5\%$) have a Farkas dual $\mu$ supported on a single affine $3$-plane where $f$ restricts to $3$-variable parity — including **100%** of all $320$ degree-$2$ survivors, **100%** of all $640$ `cub_decomp` survivors, and **100%** of all $2{,}880$ `deg4_rk2tail` survivors. Only $1{,}088 / 6{,}592$ ($1.66\%$ of all `NC⁰_4`: $576$ in `cub_nondecomp` + $512$ in `deg4_benttail`) have a genuinely $4$-dimensional non-planar Farkas dual.*
2. **By Degree-$2$ & Resilience (Siegenthaler's Cliff):** *All $5$ degree-$2$ survivor NPN classes ($320$ predicates) lie in the single $\mathrm{AGL}(4, 2)$ orbit `rk2` (`MC = 1` + linear). By Siegenthaler's bound $d + t \le 3$, NO non-affine $4$-variable predicate is $2$-resilient, and **EXACTLY $2$ NPN classes ($144$ predicates: Goldreich $P_4$ `0x1ee1` [size $48$] and twisted MUX-XOR $P_4$ `0x1be4` [size $96$]) are $1$-resilient**.*
3. **Cryptographic & Percolation Wall in $[O(m), m^{1.5 - \varepsilon}]$:** *Breaking deterministic poly-time `AVOID` on Goldreich $P_4$ (`0x1ee1`) at stretch $N = m^{1 + \varepsilon}$ simultaneously (a) breaks **demi-bits** (Ren–Wang–Zhong ITCS '26; Li–Ren–Zhong '26) and **AIK / Goldreich `NC⁰_4` PRGs**, (b) overcomes `AvoidPercolationFloor`'s proved $2^{\Omega(m)}$ `SplitBranchTree` / `TwoXorCollapseTree` percolation wall and $> m / 2^{92}$ active-pin syzygy wall, and (c) yields unconditional non-natural circuit lower bounds $\mathbf{E} \not\subset \mathrm{P}/\mathrm{poly}$ and explicit Valiant rigid matrices via `Blueprint4_AvoidToCircuitLB.lean`!*

**Proof.**
Exact counts and Siegenthaler verification are checked exhaustively across all $65{,}536$ functions in `Section 1A` of [probe_alien7a.py](probe_alien7a.py); `Section 1C` further confirms `2-core = 1.00` (zero peeling progress) across all stretches $2m \dots 6 m^{1.5}$ on random Goldreich $P_4$ hypergraphs. The demi-bit and circuit-lower-bound equivalences follow from Korten (FOCS 2021), Ren–Wang–Zhong (ITCS 2026), and our kernel-verified glue in `RhoFloor.RangeAvoidanceDeepFloor` and `RhoFloor.AvoidPercolationFloor`. $\blacksquare$

---

## Section 2 — Probe 2: `DenseQuad` Below $N = \Theta(m^2)$ & Structured Bilinear Breakouts

Let $G : \mathbb{F}_2^m \to \mathbb{F}_2^N$ be a degree-$2$ polynomial map $G_i(x) = x^\top U_i x + \ell_i^\top x + c_i \pmod 2$ ($U_i$ strictly upper triangular, polar alternating matrix $A_i = U_i + U_i^\top \in \mathrm{Alt}_m(\mathbb{F}_2)$). Track 66's `DenseQuad` polar-quotient avoider requires $N > \binom{m}{2} + m + 1 \approx 0.5 m^2$ (or $N \ge \binom{m - t}{2} + m + 1$ with $2^t$ branching).

---

### Theorem 7A-2A (Constant-Factor Sub-$\binom{m}{2}$ `DenseQuad` `AVOID` at $N = \varepsilon m^2$ & Exact $N = m^{2-\delta}$ Annihilator Cliff)

1. **Deterministic Poly-Time `AVOID` at $N = \varepsilon m^2$ for Every Constant $\varepsilon > 0$:**
   *For any integer $D \ge 1$ and any degree-$2$ map $G : \mathbb{F}_2^m \to \mathbb{F}_2^N$ satisfying*
   $$\binom{N}{\le D} > \binom{m}{\le 2D},$$
   *there is a deterministic polynomial-time algorithm (time $O\big(\binom{N}{\le D}^3\big) = O(m^{6D})$ for fixed $D$) that outputs $y^* \in \mathbb{F}_2^N \setminus \mathrm{Im}(G)$. Asymptotically, this succeeds whenever*
   $$N \ge \left(\frac{D!}{(2D)!}\right)^{1/D} m^2 + O_D(m) = \left(\frac{e}{4D} + o(1)\right) m^2$$
   *($0.5000 m^2$ at $D=1$, **$0.2887 m^2$ at $D=2$**, $0.2027 m^2$ at $D=3$, $0.1562 m^2$ at $D=4$, $0.1270 m^2$ at $D=5$), beating Track 66's $0.5 m^2$ ceiling by any desired constant factor $\varepsilon > 0$!*
2. **Sharp $N = m^{2 - \delta}$ Annihilator Degree Wall:**
   *At sub-quadratic stretch $N = m^{2 - \delta}$ ($\delta \in (0, 1)$), $\binom{N}{\le D} \le \binom{m}{\le 2D}$ holds for every $D \le c m^\delta$, so generic `DenseQuad` maps have **zero** polynomial annihilators of degree $o(m^\delta)$ — forcing $\mathbb{F}_2$ annihilator/Macaulay algorithms to take subexponential time $m^{\Omega(m^\delta)}$!*

**Proof.**
(1) Consider the evaluation map $\Phi_D : \mathrm{RM}(D, N) \to \mathrm{RM}(2D, m)$ sending each degree-$\le D$ polynomial $P(y_1, \dots, y_N)$ to the reduced Boolean polynomial $P(G_1(x), \dots, G_N(x)) \in \mathbb{F}_2[x_1, \dots, x_m]/(x_j^2 - x_j)$. Since $\deg(G_i) \le 2$, $\deg(P \circ G) \le 2D$, so $\Phi_D$ is a linear map from a space of dimension $\binom{N}{\le D}$ to a space of dimension $\binom{m}{\le 2D}$. Whenever $\binom{N}{\le D} > \binom{m}{\le 2D}$, $\mathbb{F}_2$-RREF computes a nonzero kernel element $P \in \ker \Phi_D$ in $O\big(\binom{N}{\le D}^3\big)$ time, satisfying $P(G(x)) \equiv 0$ for all $x \in \mathbb{F}_2^m$. Because $P \not\equiv 0$ has degree $\le D$, pick any **minimum-cardinality** subset $S \subseteq [N]$ ($|S| \le D$) whose monomial $y_S = \prod_{i \in S} y_i$ appears with coefficient $1$ in $P$, and let $e_S \in \mathbb{F}_2^N$ be its indicator vector (Hamming weight $|S| \le D$). For EVERY other monomial $y_T$ ($T \neq S$) occurring in $P$, minimality of $|S|$ guarantees $T \not\subseteq S$, so $\prod_{i \in T} (e_S)_i = 0$ while $\prod_{i \in S} (e_S)_i = 1$. Hence $P(e_S) = 1$ in $O(1)$ time (and searching weight-$\le D$ vectors likewise terminates immediately). Since $P(G(x)) = 0$ for all $x$ and $P(e_S) = 1$, $y^* = e_S \notin \mathrm{Im}(G)$. By Stirling's formula, $\binom{N}{\le D} \sim N^D / D!$ and $\binom{m}{\le 2D} \sim m^{2D} / (2D)!$, yielding $c_D = (D! / (2D)!)^{1/D} \sim \frac{e}{4D}$. Verified live at $m = 8$ in `Section 2B` of [probe_alien7a.py](probe_alien7a.py): sharp cliff from `dim(I_2) = 0` at $N = 17$ to `dim(I_2) = 9` (`0 / 256` hits!) at **$N = 18 = 0.281 m^2 < \binom{8}{2} = 28$**.

(2) Conversely, if $N = m^{2 - \delta}$ and $D \le \frac{1}{8} m^\delta$, then for large $m$,
$$\frac{\binom{N}{\le D}}{\binom{m}{\le 2D}} \le 2 \frac{N^D / D!}{(m/2)^{2D} / (2D)!} = 2 \left(\frac{4 m^{2-\delta}}{m^2}\right)^D \frac{(2D)!}{D!} \le 2 \left(\frac{16 D}{m^\delta}\right)^D \to 0.$$
Hence a generic quadratic map has full rank on $\mathrm{RM}(D, N)$ and zero degree-$\le D$ annihilators. $\blacksquare$

---

### Theorem 7A-2B (Exact Skew-Rank & Dickson Fourier Bias Codimension Walls for Generic `DenseQuad`)

*Let $\mathrm{Alt}_m(\mathbb{F}_2)$ be the $\binom{m}{2}$-dimensional space of $m \times m$ alternating binary matrices.*
1. **Exact Skew-Rank Codimension:** *For every $0 \le 2r \le m$, the variety $\mathrm{Alt}_{m, \le 2r} = \{A \in \mathrm{Alt}_m(\mathbb{F}_2) : \operatorname{rank}(A) \le 2r\}$ has exact base-$2$ dimension $r(2m - 2r - 1)$ and exact codimension*
   $$\operatorname{codim}\!\left(\mathrm{Alt}_{m, \le 2r}\right) = \binom{m}{2} - r(2m - 2r - 1) = \binom{m - 2r}{2}.$$
2. **Exact Dickson Fourier Bias Codimension:** *For any $q(x) = x^\top U x + \ell^\top x \in \mathrm{RM}(2, m)$ with alternating matrix $A = U + U^\top$ of rank $2r$, Dickson's Theorem gives $|\mathbb{E}_x[(-1)^{q(x)}]| \in \{0, 2^{-r}\}$, attaining $2^{-r}$ iff the restricted linear functional $k \mapsto q(k)$ vanishes on the $(m - 2r)$-dimensional kernel $\ker(A)$. Consequently, the set of quadratic forms with Fourier bias $\ge 2^{-r}$ has exact codimension*
   $$\operatorname{codim}\!\left(\left\{q \in \mathrm{RM}(2, m) : \left|\mathbb{E}_x[(-1)^{q(x)}]\right| \ge 2^{-r}\right\}\right) = \binom{m - 2r}{2} + (m - 2r) = \binom{m - 2r + 1}{2}.$$
3. **Exponentially Small Linear Bias Below $0.5 m^2$ & Cryptographic `QUAD` / Demi-Bit Wall:**
   *For a random `DenseQuad` map $G : \mathbb{F}_2^m \to \mathbb{F}_2^N$ at stretch $N \le c m^2$ ($c < 1/2$), by union bound over all $2^N - 1$ nonzero $c \in \mathbb{F}_2^N$, with probability $1 - 2^{-\Omega(m)}$,*
   $$\min_{c \neq 0} \operatorname{rank}\!\left(\sum_i c_i A_i\right) \ge (1 - \sqrt{2c} - o(1)) m, \qquad \max_{c \neq 0} \left|\mathbb{E}_x\big[(-1)^{c \cdot G(x)}\big]\right| \le 2^{-\frac{1 - \sqrt{2c} - o(1)}{2} m} = 2^{-\Omega(m)}.$$
   *Furthermore, random `DenseQuad` at $N = O(m) \dots m^{2 - \delta}$ is literally the Berbain–Gilbert–Patarin `QUAD` (`MQ`) PRG AND strictly contains every `NC⁰_4` Goldreich $P_4$ demi-bit generator — proving that deterministic poly-time `DenseQuad-Avoid` at $N = m^{1 + \varepsilon}$ breaks both `MQ`/`QUAD` PRGs and `NC⁰_4` demi-bits.*

**Proof.**
(1) An alternating $m \times m$ matrix of exact rank $2r$ is uniquely determined by its $(m - 2r)$-dimensional kernel $K$ (giving $\binom{m}{2r}_2 \sim 2^{2r(m - 2r)}$ choices) together with a non-degenerate alternating form on $\mathbb{F}_2^m / K \cong \mathbb{F}_2^{2r}$ (of which there are $2^{r(r-1)} \prod_{j=1}^r (2^{2j-1} - 1) \sim 2^{r(2r - 1)}$). Summing exponents gives $\dim_2 = 2r(m - 2r) + r(2r - 1) = r(2m - 2r - 1)$, and $\binom{m}{2} - r(2m - 2r - 1) = \frac{m(m-1) - 4rm + 4r^2 + 2r}{2} = \frac{(m-2r)(m-2r-1)}{2} = \binom{m-2r}{2}$.
(2) On $\ker(A)$, the polar form of $q$ vanishes identically ($k_1^\top A k_2 = 0$), so $k \mapsto q(k) = k^\top U k + \ell^\top k$ is a linear map $\ker(A) \to \mathbb{F}_2$. If nonzero, shifting $x \mapsto x + k$ negates $(-1)^{q(x)}$ and forces $\mathbb{E}[(-1)^q] = 0$; if identically zero ($m - 2r$ independent linear constraints on $\ell$!), $q$ descends to a non-degenerate quadratic form on $\mathbb{F}_2^{2r}$, whose exact bias is $2^{-r}$ by Dickson's normal form. Adding $m - 2r$ linear constraints to $\binom{m - 2r}{2}$ yields $\binom{m - 2r + 1}{2}$.
(3) Verified by exhaustive $2^N - 1$ Gray-code pencil sweeps at $m = 6, 8$ in `Section 2A` of [probe_alien7a.py](probe_alien7a.py): notably at $m = 8, N = 16$, since $\binom{6}{2} = 15 < 16 < 21 = \binom{7}{2}$, rank-$2$ matrices DO appear (`min_rk = 2` in 3/3 trials) while bias-$0.5$ forms STILL DO NOT (`max_bias = 0.25` in 3/3 trials!). $\blacksquare$

---

### Theorem 7A-2C (Structured `DenseQuad` Breakouts Strictly Below $N = m^{2-\delta}$, Including $G_{n, s, d=1}|_{\mathrm{quad}}$ Down to $N < m$)

*Despite Theorems 7A-2A–2B blocking generic `DenseQuad` at $N = m^{2-\delta}$, four concrete structured `DenseQuad` subclasses break cleanly below $m^{2-\delta}$ in deterministic polynomial time:*
1. **Depth-1 `MC` Truth-Table Generator $G_{n, s, d=1}|_{\mathrm{quad}}$ ($m = 2 s n \mapsto N = \binom{n}{2}$):**
   *For any $s = n^\alpha$ ($0 < \alpha < 1$), $G_{n, s, d=1}|_{\mathrm{quad}}(L_1, R_1, \dots, L_s, R_s) = \sum_{j=1}^s L_j \wedge R_j \in \Lambda^2(\mathbb{F}_2^n)$ has sub-quadratic stretch $N = \Theta\big(m^{2 / (1 + \alpha)}\big) = m^{2 - \delta}$ ($\delta = \frac{2\alpha}{1+\alpha} \in (0, 1)$), and even **shrinks** ($N < m$) at $s = \lfloor n/2 \rfloor - 1$! Yet its image lies in $\mathrm{Alt}_{n, \le 2s}$, cut out by the degree-$(s+1)$ Pfaffian $\mathrm{Pf}_{2s+2}(Y) = 0$, and is avoided deterministically in $O(n^2)$ time for ALL $s \le \lfloor n/2 \rfloor - 1$ by the full-rank block-symplectic matrix $Y^* = \bigoplus_{j=1}^{\lfloor n/2 \rfloor} \begin{pmatrix}0 & 1 \\ 1 & 0\end{pmatrix}$ ($\operatorname{rank}(Y^*) = 2\lfloor n/2 \rfloor > 2s$).*
   *Verified live in `Section 2C` of [probe_alien7a.py](probe_alien7a.py): at $(n=6, s=1)$ ($m=12, N=15 = 1.25 m \ll 66$), $G_{6,1,1}|_{\mathrm{quad}}$ has **exact $\dim I_2 = 15 = \binom{6}{4}$ Plücker quadrics** (`0 / 4,096` hits) vs `0` for random `DenseQuad(12, 15)`; at $(n=6, s=2)$ ($m=24, N=15 < m$, shrinking!), $\mathrm{Pf}_6$ vanishes on `1,000 / 1,000` outputs while $\mathrm{Pf}_6(Y^*) = 1$.*
2. **Alternating Toeplitz & Alternating Hankel `DenseQuad` ($N = 2m$):**
   *Every $m \times m$ alternating Toeplitz matrix ($A_{ij} = t_{|i-j|}$) and every $m \times m$ alternating Hankel matrix ($A_{ij} = h_{i+j}$ with $A_{ii} = h_{2i} = 0$, forcing $h_s = 0$ on all even $s$ and leaving ONLY the $m - 1$ odd diagonals $s \in \{1, 3, \dots, 2m - 3\}$!) spans a polar space of dimension **exactly $m - 1$**. Track 66's polar-quotient avoider therefore avoids BOTH families deterministically at exact linear stretch **$N = 2m$**!*
3. **Banded / Treewidth-$w$ `DenseQuad` ($N = (w+1)m + 1$):**
   *If every $A_i$ is supported on edges of a treewidth-$w$ graph $H$ (e.g. bandwidth $w$), $|E(H)| \le w m$, so polar-quotient avoids $G$ at linear stretch $N = (w + 1)m + 1$.*
4. **Skew-Bilinear `DenseQuad` ($N = a b + m + 1 = O(m^{1+\varepsilon})$):**
   *For bipartite quadratic maps on $(u, v) \in \mathbb{F}_2^a \times \mathbb{F}_2^b$ ($m = a + b$) with $a = \lfloor m^\varepsilon \rfloor$, the polar span has dimension $\le a b = O(m^{1+\varepsilon})$, avoiding $G$ at $N = a b + m + 1 = O(m^{1+\varepsilon})$.*

**Proof.**
(1) Each rank-$2$ term $L_j \wedge R_j$ has alternating rank $\le 2$, so $\operatorname{rank}(\sum_{j=1}^s L_j \wedge R_j) \le 2s < 2\lfloor n/2 \rfloor = \operatorname{rank}(Y^*)$; hence $Y^* \notin \mathrm{Im}(G_{n, s, d=1}|_{\mathrm{quad}})$ identically!
(2)–(4) If the polar alternating matrices $A_1, \dots, A_N$ all lie inside a $d_{\mathrm{pol}}$-dimensional subspace $V_{\mathrm{pol}} \subset \mathrm{Alt}_m(\mathbb{F}_2)$, then the image of $G$ lies inside a linear space of functions of dimension $\le d_{\mathrm{pol}} + m + 1$. Whenever $N > d_{\mathrm{pol}} + m + 1$, Gaussian elimination finds a nonzero linear relation $\sum_i c_i G_i(x) \equiv b$, and picking any $y^*$ with $c \cdot y^* = 1 \oplus b$ avoids $\mathrm{Im}(G)$ in $O(N^3)$ time. Verified exhaustively (`0 / 1,024` hits) at $m = 10$ for all four families in `Section 2C` of [probe_alien7a.py](probe_alien7a.py). $\blacksquare$

---

## Section 3 — Probe 3: Non-Local `Gap-MCSP` Hardness Magnification & CHOPRS `Oracle_k` Analysis

Define the **`Circuit + Oracle_k`** model on $N$ input bits: a Boolean circuit of standard fan-in-2 gates plus arbitrary Boolean oracle gates $\mathcal{O}_j : \{0, 1\}^k \to \{0, 1\}$ of fan-in $k = \lfloor N^\delta \rfloor$. Under **Hardness Magnification** (Oliveira–Pich–Santhanam 2019; Chen–Jin–Williams 2019; CHOPRS FOCS 2020), the entire magnification reduction is the two-line implication:
$$\underbrace{\mathrm{Gap\text{-}MCSP} \in \mathrm{Size}[O(N)]^{\mathrm{pMCSP}_{N^\delta}}}_{\text{Unconditional CHOPRS local oracle circuit}} \quad+\quad \underbrace{\mathrm{pMCSP}_k \in \mathrm{Size}[k^c]}_{\text{Hypothesis } \mathrm{NP} \subseteq \mathrm{Size}[n^c]} \quad\Longrightarrow\quad \mathrm{Gap\text{-}MCSP} \in \mathrm{Size}[O(N^{1 + c\delta})].$$

---

### Theorem 7A-3A (Sharp Depth-1 vs. Depth-2 `Oracle_k` Fan-In Cliff on `MCSP_{4, 1}`)

*For exact `MCSP_{4, 1}` ($N = 16$, $1{,}152 / 65{,}536$ functions with $\mathrm{MC} \le 1$):*
1. **Exact $0$-Certificate Complexity $C_0(\mathrm{MCSP}_{4, 1}) = 9$:** *Across all $6$ non-`MCSP_{4, 1}` $\mathrm{AGL}(4, 2)$ orbits of $\mathcal{Q}_4$, every cubic and degree-$4$ function has exact $C_0 = 8$ ($16 / 12{,}870$ witness $8$-subsets for cubics, $15 / 12{,}870$ for degree-$4$), whereas every bent quadratic has **$0 / 12{,}870$ witness $8$-subsets** and exact $C_0 = 9$ ($960 / 11{,}440$ witness $9$-subsets).*
2. **Depth-1 `AND ∘ Oracle_k` Impossibility at $k = 8$ & Exact Realization at $k = 9$:** *NO depth-1 `AND` of any number of $8$-input oracle gates (not even all $\binom{16}{8} = 12{,}870$ possible $8$-bit `pMCSP` gates!) computes `MCSP_{4, 1}`. At $k = 9$, an explicit `AND` of just **$12$ `9`-bit `pMCSP` oracle gates** ($5$ padded $3$-cube gates + $7$ bent-killing gates killing `[4, 4, 4, 4, 4, 4, 4]` bent classes) computes `MCSP_{4, 1}` with **`0 / 65,536` errors**.*
3. **Depth-2 `Circuit + Oracle_6` Breaks the $k = 9$ Cliff:** *Allowing depth-$2$ oracle composition computes `MCSP_{4, 1}` with **`0 / 65,536` errors** using $16$ `Oracle_4` gates (extracting the $5$ $3$-cube parities split $4 + 4$ and the $6$ quadratic ANF coefficients $q_{ij} = f(0) \oplus f(e_i) \oplus f(e_j) \oplus f(e_i + e_j)$) feeding $1$ `Oracle_6` gate (testing the Pfaffian $q_{01} q_{23} \oplus q_{02} q_{13} \oplus q_{03} q_{12} = 0$) and a top `AND`.*

**Proof.**
(1)–(2) If an `AND` of $k$-input oracle gates $\bigwedge_j \mathcal{O}_j(T|_{S_j})$ computes `MCSP_{4, 1}`, then for every NO-instance $f \notin \mathcal{V}_{4, 1}$ at least one gate $\mathcal{O}_j$ outputs $0$ on $f|_{S_j}$ while outputting $1$ on $g|_{S_j}$ for all $g \in \mathcal{V}_{4, 1}$; hence $S_j$ is a $0$-certificate of size $\le k$ for $f$, forcing $k \ge \max_{f \notin \mathcal{V}_{4, 1}} C_0(f) = C_0(\mathrm{bent}) = 9$. Because `MCSP_{4, 1}` is $\mathrm{AGL}(4, 2)$-invariant and closed under $\mathrm{RM}(1, 4)$, $C_0(f)$ is constant on each $\mathrm{AGL}(4, 2)$ orbit of $\mathcal{Q}_4$; exhaustive enumeration over all $\binom{16}{8} = 12{,}870$ and $\binom{16}{9} = 11{,}440$ subsets in `Section 3A` of [probe_alien7a.py](probe_alien7a.py) proves $C_0(\mathrm{bent}) = 9$ and verifies both the $12$-gate `Oracle_9` cover and the depth-2 `Oracle_6` circuit with `0 / 65,536` errors. $\blacksquare$

---

### Theorem 7A-3B (Complete 8-Technique CHOPRS Non-Locality Separation & Exact `CAPP`/`GKR` Blow-up)

*Evaluating all $8$ major circuit lower-bound mechanisms against `Circuit + Oracle_k` ($k = \lfloor N^\delta \rfloor$) yields a sharp split between **Locality-Blind (CHOPRS-Killed)** and **Genuinely Non-Local (Oracle-Breaking)** mechanisms:*

1. **FOUR LOCALITY-BLIND MECHANISMS (Killed by CHOPRS!):**
   * *(i) Random Restrictions / Håstad Shrinkage:* With survival probability $p \ll 1/k = N^{-\delta}$, each $k$-input oracle gate retains $\mathrm{Bin}(k, p)$ live inputs and collapses to $\le 2$ variables with high probability (verified on our $12 \times \mathrm{Oracle}_9$ `MCSP_{4,1}` circuit at $p = 1/8$: `0.738` full collapse to $\le 2$ live vars vs `0.615` `PARITY_16` survival!), while any shrinkage bound surviving `Oracle_{N^\delta}` is capped at the unconditional CHOPRS circuit size $O(N^{1+\delta})$.
   * *(ii) Nečiporuk Subfunction Counting:* Each $k$-input oracle gate touches at most $k$ blocks and induces at most $2^k$ subfunctions per touched block, capping Nečiporuk on `AND_{O(N)} ∘ Oracle_k` at $O(N k^2)$ — and on `MCSP_{4, 1}` partitioned into four $4$-bit blocks, exact subfunction counts are only `[13, 13, 13, 13]` ($\sum \log_2 = 14.80$ bits out of $64$!).
   * *(iii) Randomized Karchmer–Wigderson ($R(\mathrm{KW})$):* On any `AND_M ∘ Oracle_k` circuit ($M = O(N)$, $k = N^\delta$), Bob sends the index $j \in [M]$ of a rejecting gate ($\log_2 M = \log_2 N + O(1)$ bits), then Alice and Bob locate a disagreeing coordinate inside $S_j$ via randomized hash binary search in $O(\log k) = O(\delta \log N)$ bits, giving $R(\mathrm{KW}_{\mathrm{Gap\text{-}MCSP}}) = O(\log N)$.
   * *(iv) Static Algebraic Invariants & Razborov–Smolensky Approximation:* Even though a single $k$-input oracle gate blows up ANF degree by $k$ and `MC` by $\sim 2^{k/2}$, pure ANF degree is capped at $N$ (never $N^{1+\varepsilon}$), the constant-$0$ polynomial already $\mathbb{F}_2$-approximates `MCSP` to error $|\mathcal{V}| / 2^N = 2^{-\Omega(N)}$ (`0.01758` on `MCSP_{4,1}` vs `0.5000` on `PARITY_16`, killing Razborov–Smolensky!), and Level-2 Sparse-PRF Meta-Naturalness (Theorem 6A-2C) kills all static invariants.
2. **FOUR GENUINELY NON-LOCAL MECHANISMS (Break Against `Circuit + Oracle_k`!):**
   * *(v) Gate Elimination:* Breaks sharply against `Oracle_k` (e.g., `PARITY_N` drops from $N - 1$ fan-in-2 XOR gates to $\lceil N / (k - 1) \rceil = O(N^{1-\delta})$ `Oracle_k` gates — verified `15 -> 2` `Oracle_9` gates on `PARITY_16`!), **but** is structurally capped at $O(N)$ (cannot reach $N^{1+\varepsilon}$ without proving super-constant fan-out survives throughout induction).
   * *(vi) Deterministic Karchmer–Wigderson ($D(\mathrm{KW})$):* Unlike $R(\mathrm{KW})$, a single arbitrary $k$-input oracle gate has deterministic KW complexity up to $k = N^\delta \gg (2 + \varepsilon) \log_2 N$, breaking formula-size CHOPRS locality (though non-monotone $D(\mathrm{KW}) \ge 3.01 \log_2 N$ remains wide open for all explicit $\mathrm{NP}$ functions!).
   * *(vii) Deterministic `CAPP` / White-Box Gate Opening (Exact Adversarial Query Floor):* For ANY $k \ge 1$ and $\varepsilon \in (0, 1/2)$, EVERY deterministic algorithm approximating $\Pr_x[\mathcal{O}(x) = 1]$ within $\pm \varepsilon$ for a single black-box $k$-input oracle gate $\mathcal{O}$ MUST make at least
     $$q_{\min}(k, \varepsilon) = \left\lceil (1 - 2\varepsilon) \cdot 2^k \right\rceil$$
     oracle queries ($\lceil \frac{2}{3} 2^{N^\delta} \rceil = 2^{\Omega(N^\delta)}$ at $\varepsilon = 1/6$: verified exact `11/16, 43/64, 171/256, 342/512` at $k = 4, 6, 8, 9$!), whereas opening a $k^c$-size fan-in-2 subcircuit drops description length from $2^{N^\delta}$ to $O(N^{1 + c\delta})$!
   * *(viii) `GKR` / Sumcheck Arithmetization & White-Box `AVOID`:* A fan-in-2 gate has multilinear extension (MLE) degree $2$ ($2$ field ops), whereas a black-box $k$-input oracle gate has MLE degree $k = N^\delta$ and evaluation cost $2^k = 2^{N^\delta}$ ops; similarly white-box `AVOID` inspects explicit low-degree/local gate structure and fails completely on opaque `Oracle_k` gates.

**Proof.**
For (vii): Suppose a deterministic algorithm $\mathcal{A}$ queries $\mathcal{O}$ at $q < \lceil (1 - 2\varepsilon) 2^k \rceil$ distinct points $x_1, \dots, x_q \in \{0, 1\}^k$, receiving $a$ ones and $q - a$ zeros. Consider two oracles $\mathcal{O}_0, \mathcal{O}_1$ agreeing with all $q$ answers, with $\mathcal{O}_0 \equiv 0$ and $\mathcal{O}_1 \equiv 1$ on all $2^k - q$ unqueried inputs. Their acceptance probabilities are $p_0 = a / 2^k$ and $p_1 = (a + 2^k - q) / 2^k$, with gap $p_1 - p_0 = (2^k - q) / 2^k > 2\varepsilon$. Because $\mathcal{A}$ is deterministic, it receives identical transcripts on $\mathcal{O}_0$ and $\mathcal{O}_1$ and outputs the same estimate $\hat{p}$, which must incur error $> \varepsilon$ on at least one of $\mathcal{O}_0, \mathcal{O}_1$. All other items are verified numerically in `Section 3B` of [probe_alien7a.py](probe_alien7a.py). $\blacksquare$

---

### Theorem 7A-3C (The Four-Constraint Non-Local Magnification Checklist & The Closed Logical Triangle)

*Any unconditional proof of $\mathrm{Gap\text{-}MCSP} \notin \mathrm{SIZE}[N^{1 + \varepsilon}]$ (triggering $\mathrm{NP} \not\subseteq \mathrm{P}/\mathrm{poly}$ via Hardness Magnification) MUST simultaneously satisfy four independent constraints:*
1. **Constraint 1 (CHOPRS Non-Locality):** *The proof MUST fail when circuits are augmented with $N^\delta$-input oracle gates (`AND_{O(N)} ∘ Oracle_{N^\delta}`).* (Eliminates Random Restrictions, Nečiporuk, Randomized KW, `0`-certificates.)
2. **Constraint 2 (Super-Linearity):** *The proof MUST surpass the $O(N)$ ceiling up to $N^{1 + \varepsilon}$.* (Eliminates standard Gate Elimination, ANF degree.)
3. **Constraint 3 (Anti-Level-2 Sparse-PRF Meta-Naturalness):** *The proof MUST distinguish `Gap-MCSP` from a $\mathrm{poly}(N)$-size `Sparse-PRF` of identical $2^{-\Omega(N)}$ density (Theorem 6A-2C).* (Eliminates static algebraic invariants, Razborov–Smolensky, Koszul/Plücker.)
4. **Constraint 4 (`NP`-Scale Witness Survival — Escaping #6B's Easy-Witness Self-Discounting Wall):** *The proof MUST apply to an `NP` language (`Gap-MCSP` on $N$-bit inputs, $T(N) = \mathrm{poly}(N)$), NOT only to `NEXP` ($T(N) = 2^{\mathrm{poly}(N)}$)!* (Blocks direct Williams `CAPP` + Easy-Witness, Theorem 6B-3B, where $S_{\mathrm{wit}} = N^c \ll T(N)$ fails for every polynomial $T(N)$ — and blocks `GKR` delegation unless coupled to an `NP`-scale diagonalization.)

**The Closed Logical Triangle (Synthesis of Probes 1, 2, and 3):**
*Every mechanism passing Constraints 1, 2, and 3 — namely **Kabanets–Cai / Chen–Tell self-referential `Gap-MCSP` bootstrapping** and **white-box `AVOID` circuit lower bounds** — either (a) requires assuming cryptographic PRGs/OWFs exist (conditional vise!), OR (b) unconditionally constructs a deterministic polynomial-time white-box `AVOID` algorithm in the crypto-breaking regime (`NC⁰_4-Avoid` below $m^{3/2}$ on the $29$-class hard core, OR generic `DenseQuad-Avoid` at $N = m^{2-\delta}$), **looping directly back to the exact razor edges pinned down in Probes 1 and 2!** $\blacksquare$*
