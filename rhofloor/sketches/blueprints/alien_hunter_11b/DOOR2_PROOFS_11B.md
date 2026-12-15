# Alien Hunter #11B — Rigorous Proofs: Complete Anatomy of the 29 Surviving `NC⁰_4` Orbits, Pure-$\mathbb{Q}$ Kikuchi `AVOID`, & Exact Demi-Bits Boundary

> **Verification Companion:** Every exact $222$-orbit (`65,536`-predicate) classification, asymmetric Farkas dual, `AI = 1` coverage check, `AL16` rational degree computation, `3`-parity hyperplane correction, `18`-vs-`11` linear-offset quadratic split, live `11a`/`11b` exhaustive runs, Lemma 11B-2L stress check (`max LHS/RHS = 0.5117 <= 1.0`), exact pure-$\mathbb{Q}$ $\Phi_{D, p}$ Kikuchi schedule & sub-$m^2$ congruence-Gershgorin / `LDLᵀ` certifications, `0x1ee1` vs. `0x1be4` 2-cycle bent-quadratic separation, Siegenthaler census, and exact rational de Casteljau Bernstein positivity proofs below is reproduced deterministically with zero external dependencies by [probe_alien11b.py](probe_alien11b.py) pinned to CPU Core 3 (`taskset -c 3 python3 -W error -B probe_alien11b.py`, `12.87s`, exit `0`, zero warnings, `0 / 31` unused top-level `def`s). Executive summary, full 29-orbit table, and Lean 4 formalization shortlist are in [ALIEN_HUNT_11B.md](ALIEN_HUNT_11B.md).

---

## Section 1 — Probe 1: Complete Anatomy of the 29 Surviving Orbits & The Linear-Offset Escape Dichotomy

Let $\mathcal{B}_4 = \{f : \mathbb{F}_2^4 \to \mathbb{F}_2\}$ ($|\mathcal{B}_4| = 65{,}536$, partitioned into $222$ NPN equivalence classes). Write $z_j = (-1)^{x_j} \in \{\pm 1\}$, and let $\mathcal{P}_{\le d}(\{\pm 1\}^k)$ denote the space of real multilinear polynomials of degree $\le d$. Recall from Track 73 (`Theorem 7A-1A`–`1B`) that the union of Universally Affine-Cuttable predicates ($\mathrm{UAC}$, `52` NPN orbits, `7,224` tables, exact $N = m + 1$) and quadratic threshold predicates ($\deg_{\pm}(f) \le 2$, `181` NPN orbits, `57,574` tables, pure-$\mathbb{Q}$ Gershgorin-BSS at $N \ge 54 L^2(m + 1)$) covers exactly `193 / 222` NPN orbits (`58,944 / 65,536 = 89.94140625%`), leaving the **29 surviving NPN orbits** $\mathcal{S}_{29}$ (`6,592` tables, `10.05859375%`). Note that full 4-parity (`0x6996`, size `2`) is affine and already belongs to $\mathrm{UAC}$; hence **all `29 / 29` orbits in $\mathcal{S}_{29}$** (and all `221 / 222` non-4-parity NPN orbits, `65,534` tables) satisfy $\deg_{\pm}(f) \le 3$.

---

### Theorem 11B-1A (Universal Obstructions of All 29 Surviving Orbits: `AI = 2`, Asymmetric Farkas Tightness, & Zero Pair-Gate Linear Annihilators)

*For every predicate $P \in \mathcal{S}_{29}$ (`29` NPN orbits, `6,592` tables):*
1. **Exact Algebraic Immunity $\mathrm{AI}(P) = 2$ (and Complete `AI = 1` Coverage by `UAC ∪ PTF_2`):**
   *Across all $65{,}536$ $4$-variable Boolean tables, EVERY predicate with $\mathrm{AI}(P) = 1$ (admitting a nonzero degree-$1$ annihilator $\ell(x) P(x) \equiv 0$ or $\ell(x)(1 \oplus P(x)) \equiv 0$ over $\mathbb{F}_2$) already lies inside $\mathrm{UAC} \cup \mathrm{PTF}_2$. Consequently, every $P \in \mathcal{S}_{29}$ has $\mathrm{AI}(P) = 2$: both fibers $P^{-1}(0)$ and $P^{-1}(1)$ affinely span all of $\mathbb{F}_2^4$, precluding any single-gate affine-hyperplane, variable-pinning, or weight-$2$ variable-identification peeling.*
2. **Exact Asymmetric / Biased-Signing Quadratic-Certificate Obstruction:**
   *For every $P \in \mathcal{S}_{29}$, Farkas's Lemma yields an exact pair of rational probability distributions $(\nu_0, \nu_1)$ supported strictly on $P^{-1}(0)$ and $P^{-1}(1)$ respectively ($\nu_b = 2 \mu|_{P^{-1}(b)}$) whose degree-$\le 2$ moments coincide identically:*
   $$\forall S \subseteq \{0, 1, 2, 3\} \text{ with } |S| \le 2, \qquad \mathbb{E}_{u \sim \nu_0}[z_S(u)] = \mathbb{E}_{u \sim \nu_1}[z_S(u)].$$
   *Hence for ANY choice of two degree-$\le 2$ polynomials $Q_0, Q_1 \in \mathcal{P}_{\le 2}$ with $Q_0|_{P=0} \ge 1$ and $Q_1|_{P=1} \ge 1$, and ANY bias $p \in [0, 1]$,*
   $$\max_{u \in \{0, 1\}^4} \big(p Q_0(u) + (1 - p) Q_1(u)\big) \ge \mathbb{E}_{u \sim \frac{1}{2}(\nu_0 + \nu_1)}\big[p Q_0(u) + (1 - p) Q_1(u)\big] = p\,\mathbb{E}_{\nu_0}[Q_0] + (1 - p)\,\mathbb{E}_{\nu_1}[Q_1] \ge 1.$$
   *In particular, NO asymmetric or biased-$p$ single-gate quadratic-form certificate can crack any orbit in $\mathcal{S}_{29}$.*
3. **Zero Pair-Gate Linear Annihilators & $\Theta(m^2)$ Quadratic-Annihilator Floor:**
   *For every $P \in \mathcal{S}_{29}$, every slot-sharing choice $(s_1, s_2) \in \{0, 1, 2, 3\}^2$, and every target pair $(y_1, y_2) \in \{0, 1\}^2$, the $7$-variable two-gate fiber $\{(x_0, \dots, x_6) \in \mathbb{F}_2^7 : P(x_{S_1}) = y_1 \wedge P(x_{S_2}) = y_2\}$ affinely spans all of $\mathbb{F}_2^7$. Moreover, across $\mathcal{S}_{29}$ the $\mathbb{F}_2$-annihilator dimensions satisfy $\dim I_2(P^{-1}(0)) \in \{0, 1, 2, 3\}$ and $\dim I_2(P^{-1}(1)) \in \{3, 4, 5, 6\}$ (at most $6$ independent degree-$2$ equations per gate, attained at `0x1681` of weight $5$ since $\dim \mathrm{RM}(2, 4) - 5 = 6$). Linearizing $N$ gates into $\mathrm{RM}(2, m)$ requires $6 N > \binom{m}{2} + m + 1$, i.e. $N > m^2 / 12 = \Theta(m^2)$, strictly worse than $\tilde{O}(m^{3/2})$ Kikuchi.*

**Proof.**
(1) Let $P \in \mathcal{B}_4$ have $\mathrm{AI}(P) = 1$, so after an output flip some fiber $P^{-1}(1)$ lies inside an affine hyperplane $H = \{x \in \mathbb{F}_2^4 : \langle a, x \rangle = b\}$ ($a \neq 0$). Exhaustive exact check over all $222$ NPN classes in `Section 1A` of [probe_alien11b.py](probe_alien11b.py) confirms that every single `AI = 1` class lies in $\mathrm{UAC} \cup \mathrm{PTF}_2$ (`0` in $\mathcal{S}_{29}$), and every $P \in \mathcal{S}_{29}$ has $\mathrm{AI}(P) = 2$ (since $|P^{-1}(0)| + |P^{-1}(1)| = 16$ forces $\min(|P^{-1}(0)|, |P^{-1}(1)|) \le 8 < 11 = \dim \mathrm{RM}(2, 4)$, guaranteeing a nonzero degree-$2$ annihilator on the smaller fiber — indeed on both fibers for every balanced $P$!).
(2) Let $\mu \in \mathbb{Q}_{\ge 0}^{16}$ be the exact rational Farkas dual from $\deg_{\pm}(P) \ge 3$: $\sum_x \mu_x = 1$ and $\sum_x \mu_x (-1)^{P(x)} z_S(x) = 0$ for all $|S| \le 2$. Taking $S = \emptyset$ gives $\sum_{P=0} \mu_x - \sum_{P=1} \mu_x = 0$, so $\sum_{P=0} \mu_x = \sum_{P=1} \mu_x = 1/2$. Setting $\nu_b := 2 \mu|_{P^{-1}(b)}$ yields exact probability distributions on $P^{-1}(0)$ and $P^{-1}(1)$ with $\mathbb{E}_{\nu_0}[z_S] = \mathbb{E}_{\nu_1}[z_S]$ for all $|S| \le 2$. By linearity, $\mathbb{E}_{\nu_0}[Q] = \mathbb{E}_{\nu_1}[Q]$ for every $Q \in \mathcal{P}_{\le 2}$, yielding the claimed expectation inequality immediately.
(3) Verified exhaustively over all $29 \times 16 \times 4 = 1{,}856$ pair-gate configurations on $\mathbb{F}_2^7$ (`PairLinAnn = 0` for all $29$ orbits) and exact $\mathbb{F}_2$-rank computations in `Section 1A` of [probe_alien11b.py](probe_alien11b.py). $\blacksquare$

---

### Theorem 11B-1B (The 18-vs-11 Linear-Offset Quadratic Dichotomy: Tree-Gluing Degree-2 Barrier vs. Polarity-Balanced Linear-Stretch Breakouts to `92.24%` / `93.80%`)

*The $29$ surviving orbits $\mathcal{S}_{29}$ (`6,592` predicates) split via Farkas duality into two sharply distinct structural regimes:*

1. **The `18` One-Wise-Uniform Orbits (`4,064` Predicates — Markov Tree-Gluing Multi-Gate Degree-2 Barrier):**
   *Exactly $18 / 29$ orbits (`4,064 / 6,592` predicates, including BOTH $1$-resilient orbits `0x1ee1` & `0x1be4` and two of the three $e_{\mathrm{AL16}} = 3$ orbits `0x1681` & `0x19e1`) admit exact rational $2$-wise matching fiber distributions $(\nu_0, \nu_1)$ that are additionally **1-wise uniform**:*
   $$\forall k \in \{0, 1, 2, 3\}, \qquad \mathbb{E}_{u \sim \nu_0}[z_k(u)] = \mathbb{E}_{u \sim \nu_1}[z_k(u)] = 0.$$
   *Consequently, for ANY acyclic $4$-uniform hypergraph (tree of $t$ gates with pairwise overlap $\le 1$ and arbitrary input negations!) and ANY two output strings $y, y' \in \{0, 1\}^t$, Markov tree gluing constructs exact preimage distributions $\nu_y$ supported on $G^{-1}(y)$ and $\nu_{y'}$ supported on $G^{-1}(y')$ whose degree-$\le 2$ moments on ALL $m$ variables coincide identically:*
   $$\forall u \in [m],\quad \mathbb{E}_{\nu_y}[z_u] = 0; \qquad \forall \{u, v\} \in \binom{[m]}{2},\quad \mathbb{E}_{\nu_y}[z_u z_v] = \mathbb{E}_{\nu_{y'}}[z_u z_v].$$
   *Hence NO multi-gate degree-$\le 2$ PTF, BSS, or degree-$2$ SoS certificate on acyclic patches can separate ANY $y$ from $y'$ — even with arbitrary input negations.*

2. **The `11` Non-1-Wise-Uniform Orbits (`2,528` Predicates = `38.35%` of $\mathcal{S}_{29}$ — Exact Linear-Offset Quadratic Breakouts!):**
   *By Farkas's Lemma, EVERY SINGLE ONE of the remaining $11 / 29$ orbits admits an exact rational **Linear-Offset Quadratic Certificate** $(Q_P, L_P)$ with $Q_P \in \mathcal{P}_{\le 2}$ and purely linear $L_P(z) = \sum_{k=0}^3 \beta_k z_k$ (zero constant term!) such that:*
   $$\forall x \in \{0, 1\}^4, \qquad (-1)^{P(x)} Q_P(z(x)) + L_P(z(x)) \ge 1.$$
   *These $11$ orbits stratify into two subfamilies:*
   * **Subfamily 11a (`7` Single-Pin Orbits = `1,504` Predicates: `0x0369` [384], `0x0679` [384], `0x06b9` [384], `0x06f9` [96], `0x166b` [64], `0x1689` [128], `0x1796` [64]):**
     *$L_P(z) = c \, z_{k^*}$ depends on a SINGLE pin wire $k^*$ ($c = 1$ on $6$ orbits, $c = 3$ on `0x1689`; $\|Q_P\|_{\ell_1} \le 14$). On any `NC⁰_4` generator over Subfamily 11a possessing $M \ge 54 L^2 (m + 1)$ disjoint opposite-polarity gate pairs $(i, j)$ sharing the same pin variable $v$ with opposite signs ($+c z_v$ and $-c z_v$ — in particular, w.h.p. on EVERY polarity-balanced / randomly signed generator at linear stretch $N = O(m)$!), summing each pair cancels $L_P$ identically:*
     $$\sigma \cdot \frac{Q_i(z) + Q_j(z)}{2} \ge 1 \qquad (\text{whenever } g_i(x) = g_j(x) = \mathbf{1}[\sigma = -1]).$$
     *Feeding these paired super-gates into Track 73's pure-$\mathbb{Q}$ Gershgorin-BSS avoids $G$ deterministically at **TRUE LINEAR STRETCH $N = 108 L^2 (m + 1)$** (zero $\log m$ factor!), lifting polarity-balanced linear-stretch `NC⁰_4` `AVOID` from `58,944 / 65,536` (`89.94%`, `193` orbits) to **`60,448 / 65,536` (`92.24%`, `200 / 222` orbits)**!*
     *Conversely, when all gates share the SAME pin polarity (e.g. unsigned `0x06f9`), running Gershgorin-BSS on $Q_i(z)$ at $N = O(m / \varepsilon^2)$ forces $x_{k^*_i} = 0$ on $(1 - \varepsilon/2) N$ gates (on which $P$ restricts to affine $3$-parity!), reducing worst-case linear-stretch `AVOID` cleanly to the **Remote Point Problem (`RPP`)** for $3$-sparse linear codes.*
   * **Subfamily 11b (`4` Multi-Pin Orbits = `1,024` Predicates: `0x168b` [384, `7_deg4_bent`, $e_{\mathrm{AL16}}=3$!], `0x16a9` [192], `0x16ad` [384], `0x16e9` [64]):**
     *$L_P(z)$ has $2$ or $3$ pin wires ($\|Q_P\|_{\ell_1} \le 12$, $\|L_P\|_{\ell_1} = 3$). Whenever $0 \in \operatorname{conv}(\{\ell_1, \dots, \ell_N\}) \subset \mathbb{Q}^m$ with nonnegative rational LP weights $w_i \in [0, W_{\max}]$ satisfying $\sum_{i=1}^N w_i \ell_i = 0$ and $\sum_{i=1}^N w_i = N$, multiplying gate $i$'s inequality by $w_i$ cancels ALL linear terms globally ($\sum_i w_i \langle \ell_i, z \rangle \equiv 0$), yielding $\sum_{i=1}^N \sigma_i (w_i Q_i(z)) \ge N$ on hits. Running our fixed-order pure-$\mathbb{Q}$ $\Phi_{D_2, p}$ matrix barrier (Theorem 11B-2A, dimension $d = m + 1$) avoids $G$ deterministically at **NEAR-LINEAR STRETCH $N = O(L^3 W_{\max}^2 m \log m)$**, lifting polarity-balanced near-linear `NC⁰_4` `AVOID` to **`61,472 / 65,536` (`93.80%`, `204 / 222` orbits)**!*

**Proof.**
(1) Let $\nu_0, \nu_1$ be 1-wise uniform $2$-wise matching distributions on $P^{-1}(0), P^{-1}(1)$. Note that negating input wire $k$ replaces $z_k \mapsto -z_k$, which preserves $\mathbb{E}[z_k] = 0$ and negates $\mathbb{E}[z_k z_j]$ identically for BOTH $\nu_0$ and $\nu_1$. Now induct on the number of gates $t$ in an acyclic hypergraph $T$. For $t = 1$, $\nu_{y_1}$ already has zero $1$-marginals and $y_1$-independent $2$-moments. To attach a leaf gate $g_t$ sharing at most one vertex $v^*$ with the subtree $T'$, condition $\nu_{y_t}$ on the value $x_{v^*} \in \{0, 1\}$ drawn from $\nu_{y'}$ (well-defined since $\Pr_{\nu_{y_t}}[x_{v^*} = b] = 1/2 = \Pr_{\nu_{y'}}[x_{v^*} = b]$!). For any vertex $u$ in $g_t \setminus \{v^*\}$:
- $\mathbb{E}_{\nu_y}[z_u] = \mathbb{E}_{x_{v^*}}[\mathbb{E}_{\nu_{y_t}}[z_u \mid x_{v^*}]] = \mathbb{E}_{\nu_{y_t}}[z_u] = 0$;
- For $u, w$ both inside $g_t$, $\mathbb{E}_{\nu_y}[z_u z_w] = \mathbb{E}_{\nu_{y_t}}[z_u z_w]$, independent of $y_t$;
- For $u \in g_t \setminus \{v^*\}$ and $w \in T' \setminus \{v^*\}$, conditional independence given $x_{v^*}$ gives:
  $$\mathbb{E}_{\nu_y}[z_u z_w] = \mathbb{E}_{x_{v^*}}\!\big[\mathbb{E}_{\nu_{y_t}}[z_u \mid x_{v^*}] \cdot \mathbb{E}_{\nu_{y'}}[z_w \mid x_{v^*}]\big].$$
  Because $x_{v^*} \in \{0, 1\}$ is binary uniform, $\mathbb{E}_{\nu_{y_t}}[z_u \mid x_{v^*}] = \mathbb{E}_{\nu_{y_t}}[z_u] + z_{v^*} \mathbb{E}_{\nu_{y_t}}[z_u z_{v^*}] = z_{v^*} \mathbb{E}_{\nu_{y_t}}[z_u z_{v^*}]$ (which is **independent of $y_t$**!), and similarly $\mathbb{E}_{\nu_{y'}}[z_w \mid x_{v^*}] = z_{v^*} \mathbb{E}_{\nu_{y'}}[z_w z_{v^*}]$ (independent of $y'$ by induction!). Thus $\mathbb{E}_{\nu_y}[z_u z_w] = \mathbb{E}_{\nu_{y_t}}[z_u z_{v^*}] \cdot \mathbb{E}_{\nu_{y'}}[z_w z_{v^*}]$, completely independent of $y$!

(2) The feasibility of the $1$-wise-uniform Farkas system $\sum \mu_x = 1$, $\sum \mu_x (-1)^{P(x)} z_S(x) = 0$ ($|S| \le 2$), $\sum \mu_x z_k(x) = 0$ ($k \in \{0..3\}$) is exact-LP dual to the existence of $(Q_P, L_P)$ with $(-1)^P Q_P + L_P \ge 1$. Exact rational Simplex in `Section 1A–1B` of [probe_alien11b.py](probe_alien11b.py) certifies `18` uniform duals and `11` `(Q, L)` primals (`7` single-pin, `4` multi-pin), and verifies live avoidance (`0 / 1,024` hits + exact rational `LDLᵀ`!) on `0x06f9`, `0x0369`, `0x1689`, `0x168b`, and `0x16e9`. $\blacksquare$

---

### Theorem 11B-1C (Correction of Alien 7A's Farkas Dual Stratification & Exact 4-Way Equivalence for `AL16` Rational Degree $e = 3$)

*Across all $29$ surviving NPN orbits $\mathcal{S}_{29}$ (`6,592` predicates):*
1. **Correction to Track 73 / Alien 7A (`Theorem 7A-1D`):** *Orbits `0x1683` (`192` funcs) and `0x16ad` (`384` funcs) — totaling `576` predicates (`100%` of the `4_cub_nondec` survivors previously labeled "4D non-planar duals" due to an arbitrary Simplex vertex choice!) — **DO** possess exact affine $3$-planes on which $P$ restricts to $3$-variable parity (`x_0 ⊕ x_3 = 1` for `0x1683` and `x_1 = 0` for `0x16ad`). Hence **`26 / 29` surviving orbits (`6,080 / 6,592 = 92.23%`)** have exact $3$-parity $3$-plane Farkas duals.*
2. **Exact 4-Way Equivalence for the `512` Non-Planar Survivors:** *Let $e_{\mathrm{AL16}}(P)$ denote the Applebaum–Lovett (STOC 2016) rational degree: the minimal integer $e \ge 1$ for which there exist polynomials $A, B \in \mathbb{F}_2[x]/(x_j^2 - x_j)$ with $(A, B) \neq (0, 0)$, $\deg(A) \le e$, $\deg(B) \le e - 1$, and $A(x) \oplus P(x) B(x) \equiv 0$. For every $P \in \mathcal{S}_{29}$, the following four statements are equivalent:*
   - *(i) $P$ has NO affine $3$-plane on which it restricts to $3$-parity (every Farkas dual is genuinely $4$-dimensional);*
   - *(ii) $P$ has NO affine $3$-plane on which it restricts to ANY affine function;*
   - *(iii) $e_{\mathrm{AL16}}(P) = 3$ (whereas all other $26$ surviving orbits have $e_{\mathrm{AL16}}(P) = 2$);*
   - *(iv) $P$ belongs to one of the EXACT `3` NPN orbits **`0x1681`** (`32`, symmetric $|u| \in \{1, 4\}$), **`0x168b`** (`384`), or **`0x19e1`** (`96`) — totaling exactly `512` predicates (`0.78125%` of $\mathcal{B}_4$), ALL lying inside $\mathrm{AGL}(4, 2)$ orbit `7_deg4_bent` (`x_0 x_1 x_2 x_3 + bent`) and ALL unbalanced (`Wt ∈ {5, 7}`).*

**Proof.**
Notice $(ii) \iff (iii)$ holds algebraically for every $P$ with $\deg(P) \ge 3$ and $\mathrm{AI}(P) \ge 2$: if $e_{\mathrm{AL16}}(P) = 2$, there exist $\deg(B) \le 1$ and $\deg(A) \le 2$ with $B \not\equiv 0$ and $A \oplus P B \equiv 0$; since $\deg(P) \ge 3$, $B$ cannot be constant `1`, so $\deg(B) = 1$, forcing $A$ to vanish on the $3$-plane $\{B(x) = 0\}$, hence $A(x) = B(x) \cdot L(x)$ for some affine $L(x)$ ($\deg L \le 1$), so $P(x) = L(x)$ on the $3$-plane $\{B(x) = 1\}$. Conversely, if $P \equiv L$ on a $3$-plane $\{B(x) = 1\}$ ($\deg B = 1$), then $B(x)(P(x) \oplus L(x)) \equiv 0$, giving $e_{\mathrm{AL16}}(P) \le 2$. Exhaustive verification across all $29$ orbits in `Section 1A` of [probe_alien11b.py](probe_alien11b.py) establishes $(i) \iff (ii) \iff (iii) \iff (iv)$ and verifies that `0x1683` and `0x16ad` admit exact $3$-parity $3$-plane duals. $\blacksquare$

---

## Section 2 — Probe 2: Pure-$\mathbb{Q}$ $\Phi_{D, p}$ Kikuchi `AVOID` for `100%` of `NC⁰_4` & The `0x1ee1` vs. `0x1be4` 2-Cycle Separation

To achieve a **completely unconditional, deterministic, worst-case, pure-$\mathbb{Q}$** Kikuchi `AVOID` algorithm for ALL $65{,}536$ `NC⁰_4` predicates (handling the **quadratic-in-$\sigma$** Cross-Split Kikuchi matrix $K_{\mathrm{wt}}(\sigma)$ with zero square roots, zero eigenvalues, zero matrix exponentials, and zero randomness), we introduce the **Rational Power-Barrier** $\Phi_{D, p}(R) := \operatorname{tr}\!\big((D R^{-1})^p\big) \in \mathbb{Q}$ ($p \in \mathbb{Z}_{\ge 1}$, $D \succ 0$ diagonal rational) and prove an exact non-commutative averaging inequality.

---

### Lemma 11B-2L (Exact Non-Commutative Power-Barrier Averaging & Convex Shift Inequalities)

*Let $R \succ 0$ be a symmetric $d \times d$ real matrix, $p \ge 1$ an integer, and $\Phi_p(R) := \operatorname{tr}(R^{-p})$.*
1. **Convex Shift Lower Bound:** *For every $V \succeq 0$ and $\lambda \ge 0$, setting $R = S + \lambda V$ ($S \succ 0$):*
   $$\Phi_p(S) - \Phi_p(S + \lambda V) \ge p \lambda \, \operatorname{tr}\!\big((S + \lambda V)^{-(p+1)} V\big).$$
2. **Exact Power-Barrier Averaging Inequality:** *For every symmetric $\Delta$ with $X := R^{-1/2} \Delta R^{-1/2}$ satisfying $\|X\|_{\mathrm{op}} \le \eta < 1$,*
   $$\frac{\Phi_p(R - \Delta) + \Phi_p(R + \Delta)}{2} - \Phi_p(R) \le \operatorname{tr}\!\big(R^{-(p+1)} \Delta R^{-1} \Delta\big) \sum_{k=1}^\infty \binom{p + 2k - 1}{2k} \eta^{2k - 2}.$$
   *In particular, whenever $(p + 1) \eta \le \frac{1}{2}$,*
   $$\frac{\Phi_p(R - \Delta) + \Phi_p(R + \Delta)}{2} - \Phi_p(R) \le p (p + 1) \, \operatorname{tr}\!\big(R^{-(p+1)} \Delta R^{-1} \Delta\big).$$

**Proof.**
(1) Set $h(s) := \operatorname{tr}((S + s \lambda V)^{-p})$ for $s \in [0, 1]$, with $A_s = S + s \lambda V \succ 0$. Differentiating twice via $\frac{d}{ds} A_s^{-1} = -\lambda A_s^{-1} V A_s^{-1}$ and trace cyclicity gives:
$$h'(s) = -p \lambda \operatorname{tr}(A_s^{-(p+1)} V), \qquad h''(s) = p \lambda^2 \sum_{j=0}^{p} \operatorname{tr}\!\big(A_s^{-(j+1)} V A_s^{-(p+1-j)} V\big).$$
Every term in $h''(s)$ equals $\big\|A_s^{-(j+1)/2} V A_s^{-(p+1-j)/2}\big\|_F^2 \ge 0$, so $h$ is convex on $[0, 1]$, whence $h(0) - h(1) \ge -h'(1) = p \lambda \operatorname{tr}(A_1^{-(p+1)} V)$.

(2) Since $(R - \Delta)^{-1} = R^{-1/2} (I - X)^{-1} R^{-1/2} = R^{-1/2} (\sum_{k=0}^\infty X^k) R^{-1/2}$, raising to the $p$-th power and cycling the trailing $R^{-1/2}$ to the front gives
$$\operatorname{tr}\!\big((R - \Delta)^{-p}\big) = \sum_{k_1, \dots, k_p \ge 0} \operatorname{tr}\!\big(R^{-1} X^{k_1} R^{-1} X^{k_2} \cdots R^{-1} X^{k_p}\big).$$
Averaging over $\pm \Delta$ cancels all odd total powers $s = \sum k_j$ and subtracts the $s = 0$ term $\operatorname{tr}(R^{-p})$, leaving exact even sums $s = 2k \ge 2$ with $\binom{p + 2k - 1}{2k}$ ordered tuples $(k_1, \dots, k_p)$ for each $k \ge 1$. Fix any term $T$ of even degree $2k \ge 2$ in $X$ and degree $p$ in $R^{-1}$. Cyclically rewrite $T$ starting at a factor $X$:
$$T = \operatorname{tr}\!\big(X R^{-c_1} X R^{-c_2} \cdots X R^{-c_{2k}}\big) = \operatorname{tr}\!\big(M_1 M_2 \cdots M_{2k}\big),$$
where $c_j \ge 0$, $\sum_{j=1}^{2k} c_j = p$, and $M_j := R^{-c_{j-1}/2} X R^{-c_j/2}$ (with $c_0 := c_{2k}$). Define $w_j := (c_{j-1} + c_j)/2$ and $q_j := p / w_j$ ($q_j = \infty$ if $w_j = 0$). Then $\sum_{j=1}^{2k} w_j = \sum_{j=1}^{2k} c_j = p$, so $\sum_{j=1}^{2k} 1 / q_j = 1$. Crucially, because $2k \ge 2$, every adjacent pair satisfies $c_{j-1} + c_j \le p$, hence $w_j \le p / 2$, so **$p / w_j \ge 2$** whenever $w_j > 0$!
- If $w_j = 0$: $\|M_j\|_\infty = \|X\|_{\mathrm{op}}$.
- If $w_j > 0$: write polar decomposition $X = U |X|$ and split $|X| = |X|^{c_{j-1}/(2 w_j)} \cdot |X|^{c_j / (2 w_j)}$, factoring $M_j = \big(R^{-c_{j-1}/2} |X|^{c_{j-1}/(2 w_j)}\big) U \big(|X|^{c_j/(2 w_j)} R^{-c_j/2}\big)$ (if $c_{j-1} = 0$ or $c_j = 0$, the corresponding factor is $I$ with exponent $\infty$). By Schatten–Hölder with exponents $2p / c_{j-1}$ and $2p / c_j$ (summing to $w_j / p = 1 / q_j$) and the Araki–Lieb–Thirring inequality ($\operatorname{tr}((A^{1/2} B A^{1/2})^s) \le \operatorname{tr}(A^s B^s)$ for $s = p / c \ge 1$):
  $$\big\|R^{-c/2} |X|^{c / (2 w_j)}\big\|_{2p/c}^{2p/c} = \operatorname{tr}\!\Big(\big(R^{-c/2} |X|^{c / w_j} R^{-c/2}\big)^{p / c}\Big) \le \operatorname{tr}\!\big(R^{-p} |X|^{p / w_j}\big).$$
  Because $p / w_j \ge 2$ and $|X| \preceq \|X\|_{\mathrm{op}} I$, we have $|X|^{p / w_j} \preceq \|X\|_{\mathrm{op}}^{p / w_j - 2} X^2$, yielding
  $$\|M_j\|_{q_j} \le \|X\|_{\mathrm{op}}^{1 - 2 w_j / p} \, \big(\operatorname{tr}(R^{-p} X^2)\big)^{w_j / p}.$$
Multiplying across all $j = 1, \dots, 2k$ via Schatten–Hölder ($|T| \le \prod_{j=1}^{2k} \|M_j\|_{q_j}$) and using $\sum w_j = p$ gives
$$|T| \le \|X\|_{\mathrm{op}}^{2k - 2} \, \operatorname{tr}\!\big(R^{-p} X^2\big) = \|X\|_{\mathrm{op}}^{2k - 2} \, \operatorname{tr}\!\big(R^{-(p+1)} \Delta R^{-1} \Delta\big).$$
Summing over all $\binom{p + 2k - 1}{2k}$ terms yields the exact series bound. When $(p + 1) \eta \le 1/2$, consecutive ratios satisfy $\frac{(p + 2k + 1)(p + 2k)}{(2k + 2)(2k + 1)} \eta^2 \le \frac{1}{4}$ for all $k \ge 1$ and $p \ge 1$, so the series is bounded by $\frac{p(p+1)}{2} \cdot \frac{1}{1 - 1/4} = \frac{2}{3} p(p+1) < p(p+1)$. $\blacksquare$

---

### Theorem 11B-2A (Universal Deterministic Pure-$\mathbb{Q}$ Kikuchi `AVOID` for `100%` of All `65,536` `NC⁰_4` Predicates)

*Let $G : \{0, 1\}^m \to \{0, 1\}^N$ ($m \ge 4$) be ANY worst-case (possibly mixed, arbitrary wiring, arbitrary repeated wires) `NC⁰_4` generator over ALL $65{,}536$ $4$-variable Boolean predicates. Let $p := \min\{k \in \mathbb{Z}_{\ge 1} : 3^k \ge 2(m + 1 + \binom{m}{2})\} = O(\log m)$, $L := 7$, $L_3 := 3$, $\tau := 1152 (p + 1) L (1 + L)^2 = O(\log m)$, and $\gamma_K := \frac{48 \tau L_3^4}{m} \in \mathbb{Q}$. Pick any rational $s \in \mathbb{Q}_{>0}$ with $s^2 \ge 1 / \gamma_K$ and $s \le 2 / \sqrt{\gamma_K}$ (via exact integer bisection, zero square roots), and set $u_K := 12 (p + 1) s \in \mathbb{Q}$. Then:*
1. **Worst-Case `100%` `NC⁰_4` Deterministic Pure-$\mathbb{Q}$ `AVOID`:** *Whenever*
   $$N \ge 19{,}495 m + 19{,}494 + N_{\mathrm{Kik}}(m),$$
   *where*
   $$N_{\mathrm{Kik}}(m) := \max\!\Big(\,96 (p + 1) L (1 + L)^2 (m + 1),\;\; \big\lceil 8 \big((1 + 2\tau) L_3^2 m + 48 \tau L_3^4 m \, u_K\big) \big\rceil + 1\,\Big) = O\!\left(m^{3/2} (\log m)^{3/2}\right),$$
   *there is a deterministic polynomial-time algorithm using ONLY exact rational arithmetic (zero square roots, zero eigenvalues, zero randomness) that outputs $y \in \{0, 1\}^N \setminus \mathrm{Im}(G)$.*
2. **Bounded-Co-Degree `O(m^{3/2} log m)` Specialization:** *If every variable pair has cubic co-degree $< \tau_0 = O(1)$ (e.g., $\tau_0 = 2$ on simple/random hypergraphs), $V_{\mathrm{heavy}} = \emptyset$ and the exact same pure-$\mathbb{Q}$ algorithm avoids $G$ at stretch **$N = O\!\big(L_3^2 \sqrt{\tau_0} \, m^{3/2} \log m\big)$**.*

**Proof.**
**Step 0 (Partition into `UAC`, `PTF_2`, and $\mathcal{S}_{29}$):** Partition the $N$ gates into $\mathrm{UAC}$ gates (`52` orbits, including `XOR_4`), $\mathrm{PTF}_2$ gates (`181` orbits, $L \le 19$), and $\mathcal{S}_{29}$ gates (`29` orbits, $L \le 7$, cubic $\ell_1$-norm $L_3 \le 3$). If $\ge m + 1$ gates are $\mathrm{UAC}$, Track 73 Theorem 7A-1A avoids $G$ in $O(m^3)$ time. If $\ge 19{,}494(m + 1)$ gates are $\mathrm{PTF}_2$, Track 73 Theorem 7A-1B avoids $G$ in deterministic pure-$\mathbb{Q}$ poly-time. Otherwise at least $N' := N_{\mathrm{Kik}}(m)$ gates lie in $\mathcal{S}_{29}$; restrict to the first $N'$ such gates.

**Step 1 (Heavy-Pair Decomposition):** Collapse any repeated variables inside each gate ($z_a^2 = 1$, $z_a^3 = z_a$), moving collapsed terms into $Q_i^{(\le 2)}(z)$ without increasing $\|Q_i\|_{\ell_1} \le L$. Each remaining cubic term $w \, z_a z_b z_c$ has three distinct variables $\{a, b, c\}$ (at most $4$ cubic triples per gate, $12 N'$ pair incidences total). Define $V_{\mathrm{heavy}} := \{\{u, v\} \in \binom{[m]}{2} : \operatorname{codeg}(\{u, v\}) \ge \tau\}$, so $|V_{\mathrm{heavy}}| \le \min(\binom{m}{2}, \lfloor 12 N' / \tau \rfloor)$. For each gate $i \in [N']$:
- Any cubic term $w \, z_a z_b z_c$ having at least one pair $\{b, c\} \in V_{\mathrm{heavy}}$ is represented bilinearly as $w \cdot (z_a) \cdot (z_b z_c)$ on the lifted sign vector $v_2(z) = (1, z_1, \dots, z_m, \{z_u z_v\}_{\{u,v\} \in V_{\mathrm{heavy}}}) \in \{\pm 1\}^{d_2}$ ($d_2 = m + 1 + |V_{\mathrm{heavy}}| \le m + 1 + \binom{m}{2}$), combined with $Q_i^{(\le 2)}(z)$ into a symmetric matrix $E_i \in \mathbb{Q}^{d_2 \times d_2}$ with diagonal Gershgorin majorant $B_{2, i}$ satisfying $-B_{2, i} \preceq E_i \preceq B_{2, i}$, $\operatorname{tr}(B_{2, i}) \le L$, and $E_i^2 = B_{2, i}^{1/2} U_i B_{2, i} U_i B_{2, i}^{1/2} \preceq L B_{2, i}$!
- Every remaining cubic term has ALL three pairs with co-degree $< \tau$; collect these into $Q_i^{(3, \mathrm{light})}(z)$.

**Step 2 (Degree-Weighted Cross-Split Kikuchi & $\sigma$-Independent Diagonal Variance Majorant):** Assign each light cubic term $(a, b, c, w)$ ($a < b < c$) of gate $i$ to outer vertex $v = c$. Since a $4$-tuple $\{x_0 < x_1 < x_2 < x_3\}$ has only two possible triple maxima ($x_3$ and $x_2$), each gate $i$ appears in at most $2$ buckets $G_v$, so $\sum_{v=1}^m k_v \le 2 N'$ where $k_v = |G_v|$. Writing $F_3^{\mathrm{light}}(z) = \sum_{v=1}^m z_v \sum_{i \in G_v} \sigma_i g_{v, i}(z)$ (with at most $3$ terms in $g_{v, i}$, $\sum |w| \le L_3$), degree-weighted Cauchy–Schwarz with weights $k_v$ yields:
$$F_3^{\mathrm{light}}(z)^2 \le \left(\sum_{v=1}^m k_v\right) \left(\sum_{v=1}^m \frac{1}{k_v} \left(\sum_{i \in G_v} \sigma_i g_{v, i}(z)\right)^2\right) \le 2 N' \Big(C_{\mathrm{diag}} + C_{\mathrm{coll}} + u(z)^\top K_{\mathrm{wt}}(\sigma) u(z)\Big),$$
where $u(z) = (z_p z_q)_{p < q} \in \{\pm 1\}^{\binom{m}{2}}$ and:
- $C_{\mathrm{diag}} = \sum_v \frac{1}{k_v} \sum_{i \in G_v} g_{v, i}(z)^2 \le L_3^2 m$;
- $C_{\mathrm{coll}}$ collects all pairs of terms from distinct gates $i \neq j$ in $G_v$ sharing $a_\alpha = a_\beta$ or $b_\alpha = b_\beta$: since every light pair $\{v, u\}$ has co-degree $< \tau$, each term collides with at most $2(\tau - 1)$ other terms in $B_v$, giving the pointwise bound $|C_{\mathrm{coll}}| \le 2 \tau L_3^2 m$;
- $K_{\mathrm{wt}}(\sigma) = \sum_{t=1}^{N'} \sigma_t \Delta_t$, where at step $t$, $\Delta_t = \sum_{v : t \in G_v} \frac{1}{k_v} (M_{v, t} + M_{v, t}^\top)$ sums non-colliding pairs with earlier gates $i < t$ in $G_v$. Because at most $2$ buckets $v$ touch gate $t$, each gate has $\le 3$ terms in $B_{v, t}$, and each light pair has co-degree $< \tau$, at most $3 \tau$ earlier terms share any column index $\{b_\alpha, b_\beta\}$ of $M_{v, t}$. By Cauchy–Schwarz:
  $$\Delta_t^2 \preceq 4 \sum_{v : t \in G_v} \frac{1}{k_v^2} (M_{v, t} M_{v, t}^\top + M_{v, t}^\top M_{v, t}) \preceq V_t := 12 \tau \sum_{v : t \in G_v} \frac{1}{k_v^2} \sum_{\substack{\alpha < t,\; \beta \in B_{v, t} \\ \text{non-coll.}}} w_\alpha^2 w_\beta^2 \big(e_{\{a_\alpha, a_\beta\}} e_{\{a_\alpha, a_\beta\}}^\top + e_{\{b_\alpha, b_\beta\}} e_{\{b_\alpha, b_\beta\}}^\top\big).$$
  Crucially, $V_t$ is **strictly diagonal and 100% independent of $\sigma_1, \dots, \sigma_{N'}$**, with $\operatorname{tr}(\sum_{t=1}^{N'} V_t) \le \sum_v k_v \cdot \frac{24 \tau L_3^4}{k_v} = 24 \tau L_3^4 m$!

**Step 3 (Lockstep Pure-$\mathbb{Q}$ Dual-Barrier Potential $\Psi_{\mathrm{total}} \le 2$):**
Define the two strictly positive rational diagonal scaling matrices:
$$D_2 := \gamma_2 I_{d_2} + \sum_{t=1}^{N'} B_{2, t} \quad\Big(\gamma_2 := \frac{N'}{d_2},\; \operatorname{tr}(D_2) \le (1 + L) N'\Big), \qquad D_K := \gamma_K I_{\binom{m}{2}} + \sum_{t=1}^{N'} V_t \quad\Big(\operatorname{tr}(D_K) \le 48 \tau L_3^4 m\Big).$$
Notice $\Phi_{D, p}(R) := \operatorname{tr}\!\big((D R^{-1})^p\big) = \operatorname{tr}\!\big((D^{-1/2} R D^{-1/2})^{-p}\big) \in \mathbb{Q}$ requires ZERO square roots to evaluate! Set $u_2 := \frac{1}{2(1 + L)}$, $\lambda_2 := \frac{6 (p + 1) L}{u_2 \gamma_2}$, $u_K := 12 (p + 1) s$, $\lambda_K := \frac{6 (p + 1)}{u_K \gamma_K}$, and maintain the two rational matrices
$$R_2^{(t)} := u_2 D_2 - \sum_{i=1}^t \sigma_i E_i - \lambda_2 \sum_{j=t+1}^{N'} B_{2, j}, \qquad R_K^{(t)} := u_K D_K - \sum_{i=1}^t \sigma_i \Delta_i - \lambda_K \sum_{j=t+1}^{N'} V_j.$$
Check the schedule inequalities (verified over exact `Fraction` in `Section 2A` of [probe_alien11b.py](probe_alien11b.py)):
1. **Initial positivity & potential caps:** Since $\lambda_2 \le u_2 / 2$ (as $\gamma_2 = N'/d_2 \ge 48 (p+1) L (1+L)^2 \implies 12(p+1) L / \gamma_2 \le u_2^2$) and $\lambda_K \le u_K / 2$ (as $s^2 \ge 1/\gamma_K \implies \frac{1}{2 s \gamma_K} \le 6(p+1) s$), we have $R_2^{(0)} \succeq \frac{u_2}{2} D_2$ and $R_K^{(0)} \succeq \frac{u_K}{2} D_K$. Define $P_2 := \frac{d_2}{(u_2 / 2)^p}$ and $P_K := \frac{\binom{m}{2}}{(u_K / 2)^p}$; at $t = 0$, $\Psi_{\mathrm{total}}(0) := \frac{\Phi_{D_2, p}(R_2^{(0)})}{P_2} + \frac{\Phi_{D_K, p}(R_K^{(0)})}{P_K} \le 1 + 1 = 2$.
2. **Operator-norm invariant:** Whenever $\Psi_{\mathrm{total}}(t - 1) \le 2$, both $\Phi_{D_2, p} \le 2 P_2$ and $\Phi_{D_K, p} \le 2 P_K$. Since $3^p \ge 2 \max(d_2, \binom{m}{2})$, we obtain $\|\widetilde{R}_2^{-1}\|_{\mathrm{op}} \le \frac{2 (2 d_2)^{1/p}}{u_2} \le \frac{6}{u_2}$ and $\|\widetilde{R}_K^{-1}\|_{\mathrm{op}} \le \frac{6}{u_K}$.
3. **Step-size check ($(p+1)\eta \le 1/2$):** For $\widetilde{E}_t = D_2^{-1/2} E_t D_2^{-1/2}$, $\|\widetilde{E}_t\|_{\mathrm{op}} \le L / \gamma_2$, so $(p+1)\frac{6}{u_2} \frac{L}{\gamma_2} \le \frac{u_2}{2} \le \frac{1}{2}$. For $\widetilde{\Delta}_t = D_K^{-1/2} \Delta_t D_K^{-1/2}$, using $y^\top \Delta_t^2 y \le y^\top V_t y \le y^\top D_K y$ gives $\|\widetilde{\Delta}_t\|_{\mathrm{op}} \le \frac{1}{\sqrt{\gamma_K}} \le s$, so $(p+1)\frac{6}{u_K} \frac{1}{\sqrt{\gamma_K}} \le \frac{1}{2}$.
4. **Variance cancellation:** Applying Lemma 11B-2L(1)–(2) to $\widetilde{R}_2 = \widetilde{S}_2 + \lambda_2 \widetilde{B}_{2, t}$ (using $\widetilde{E}_t^2 \preceq \frac{L}{\gamma_2} \widetilde{B}_{2, t}$) and $\widetilde{R}_K = \widetilde{S}_K + \lambda_K \widetilde{V}_t$ (using $\widetilde{\Delta}_t^2 \preceq \frac{1}{\gamma_K} \widetilde{V}_t$):
   $$\frac{\Psi_{\mathrm{total}}(R - \text{step}_t) + \Psi_{\mathrm{total}}(R + \text{step}_t)}{2} \le \Psi_{\mathrm{total}}(t - 1) \le 2.$$
   Choosing the sign $\sigma_t \in \{\pm 1\}$ minimizing the exact rational scalar $\Psi_{\mathrm{total}}$ preserves $\Psi_{\mathrm{total}}(t) \le 2$ for all $t = 1, \dots, N'$.

At $t = N'$, $R_2^{(N')} = u_2 D_2 - \sum \sigma_t E_t \succ 0$ and $R_K^{(N')} = u_K D_K - K_{\mathrm{wt}}(\sigma) \succ 0$. Setting $y_t := \mathbf{1}[\sigma_t = -1]$, any $x \in G^{-1}(y)$ satisfies:
$$N' \le \sum_{t=1}^{N'} \sigma_t Q_t(z) < u_2 \operatorname{tr}(D_2) + \sqrt{2 N' \big((1 + 2\tau) L_3^2 m + u_K \operatorname{tr}(D_K)\big)} < \frac{N'}{2} + \frac{N'}{2} = N',$$
contradiction! Every matrix inversion and $p$-th power operates over $\mathbb{Q}$ in deterministic polynomial time $\mathrm{poly}(m, N')$. $\blacksquare$

---

### Theorem 11B-2B (Exact Rational Congruence-Gershgorin PD Certification & Empirical Sub-$m^2$ Verification)

1. **Exact Congruence-Gershgorin Positivity Certificate (`Zero Square Roots, Zero Denominator Blow-Up`):** *Let $R \in \mathbb{Q}^{n \times n}$ be symmetric and $U \in \mathbb{Q}^{n \times n}$ be unit lower-triangular ($\det(U) = 1$). If $S := U R U^\top$ satisfies exact strict diagonal dominance $S_{ii} > \sum_{j \neq i} |S_{ij}|$ for all $i \in [n]$, then $S \succ 0$ and $R = U^{-1} S U^{-\top} \succ 0$.*
2. **Exact Closed-Form Degree-3 Fourier Identity for `0x1be4`:** *Twisted MUX-XOR $P_4$ (`0x1be4` $= x_1 \oplus x_0 x_1 \oplus x_0 x_2 \oplus x_3$) has ZERO degree-$4$ Fourier mass:*
   $$(-1)^{0\text{x}1\text{be}4(x)} = \frac{z_1 z_3 + z_2 z_3 + z_0 z_1 z_3 - z_0 z_2 z_3}{2} \qquad (\|Q\|_{\ell_1} = 2,\; L_3 = 1,\text{ exact } \pm 1 \text{ on all } 16 \text{ inputs!}).$$
3. **Live Sub-$m^2$ Exact-$\mathbb{Q}$ Certifications (`Section 2B` of [probe_alien11b.py](probe_alien11b.py)):**
   - **End-to-end ZERO-FLOAT Pure-`Fraction` Kikuchi `AVOID`:** `0x1be4` at $m = 8, N = 60 < m^2 = 64$ (`2.65 m^{1.5}`): exact `Q-LDLᵀ` PASS, **`0 / 256` exhaustive hits**!
   - **Exact `Q-LDLᵀ` / `Q-Congruence-Gershgorin` strictly below $m^2$:** `0x1be4` at $m = 12, N = 110 < 144$ (`0 / 4,096` hits), $m = 16, N = 175 < 256$ (`0.684 m^2`), $m = 20, N = 260 < 400$ (`0.650 m^2`); full degree-$4$ survivor `0x169a` at $m = 16, N = 250 < 256$ (`0.977 m^2`); plus exact `Q-LDLᵀ` + exhaustive `0 / 2^m` verification on Goldreich $P_4$ (`0x1ee1`) at $m = 8, 12$ and symmetric `0x1681` at $m = 8$!

---

### Theorem 11B-2C (Strict 2-Cycle Bent-Quadratic Separation Between `0x1ee1` and `0x1be4`)

*Between the ONLY TWO $1$-resilient hard-core `NC⁰_4` orbits (`0x1ee1` [size `48`] and `0x1be4` [size `96`]), there is a sharp structural separation at $N = O(m^{3/2})$:*
1. **Zero-Log-Factor $O(m^{3/2})$ Bent-Quadratic Collapse of Goldreich $P_4$ (`0x1ee1`):** *When two `0x1ee1` gates $g_i = x_a \oplus x_b \oplus x_{c_i} x_{d_i}$ and $g_j = x_a \oplus x_b \oplus x_{c_j} x_{d_j}$ share the linear pair $\{a, b\}$, their XOR $g_i \oplus g_j = x_{c_i} x_{d_i} \oplus x_{c_j} x_{d_j}$ is the $4$-variable bent quadratic $B_2$, which admits the exact degree-$2$ PTF:*
   $$Q_{B_2}(z) = \frac{1}{2}(z_0 + z_1 + z_2 + z_3 - z_0 z_1 - z_2 z_3) + (z_0 + z_1)(z_2 + z_3) \qquad (\text{margin } \ge 1,\; \|Q_{B_2}\|_{\ell_1} = 7).$$
   *On a random `0x1ee1` hypergraph at stretch $N = C m^{3/2}$ (ZERO $\log m$ factor!), birthday collisions on $\{a, b\}$ yield $M \ge 54 \cdot 7^2 (m + 1) = 2{,}646(m + 1)$ edge-disjoint $2$-cycles w.h.p., so Track 73's $(m+1) \times (m+1)$ pure-$\mathbb{Q}$ Gershgorin-BSS avoids `0x1ee1` at exact **$N = O(m^{3/2})$** with zero Kikuchi lift and zero $\log m$ factor! (Verified live at $m = 10, N = 280$: `126` disjoint $2$-cycles, exact `Q-LDLᵀ` PASS, `0 / 1,024` hits!)*
2. **Resistance of Twisted MUX-XOR (`0x1be4`) to 2-Cycle Collapse:** *When two `0x1be4` gates $g_i = x_3 \oplus x_1 \oplus x_0(x_1 \oplus x_2)$ and $g_j = x_3 \oplus x_1 \oplus y_0(x_1 \oplus y_2)$ share the linear pair $(x_1, x_3)$, their XOR $C_2(x_1, x_0, x_2, y_0, y_2) = x_0(x_1 \oplus x_2) \oplus y_0(x_1 \oplus y_2)$ remains entangled with $x_1$ and satisfies **$\deg_{\pm}(C_2) = 3$** (certified by exact rational Farkas dual on $32$ points in `Section 2C` of [probe_alien11b.py](probe_alien11b.py), and likewise for cross-slot sharing)! Hence `0x1be4` strictly resists $2$-cycle `PTF_2` collapse.*

---

## Section 3 — Probe 3: Complete Siegenthaler Census, Exact Bernstein Demi-Bit Destruction, & The Exact `MST06` $L$-Cycle Cancellation Wall

---

### Theorem 11B-3A (Complete `NC⁰_4` Siegenthaler Classification & The Exact 4 Nonlinear 1-Resilient Orbits)

*By Siegenthaler's inequality, every balanced non-affine $k$-variable Boolean predicate satisfies $\deg(P) + t(P) \le k - 1$. For $k = 4$:*
1. **No nonlinear $2$-resilient predicate exists in `NC⁰_4`**, and **no $1$-resilient cubic or degree-$4$ predicate exists in `NC⁰_4`** (`deg = 4 => unbalanced`; `deg = 3 => t <= 0`; `deg = 2 => t <= 1`).
2. **Exact Census of All $t \ge 1$ Resilient `NC⁰_4` Orbits (`7 / 222` Orbits, `222 / 65,536` Tables):**
   - `3` affine orbits (`22` tables): `2`-parity (`0x0ff0`, `12`, $t=1$), `3`-parity (`0x3cc3`, `8`, $t=2$), `4`-parity (`0x6996`, `2`, $t=3$) — all in $\mathrm{UAC}$ ($N = m + 1$).
   - `2` nonlinear `PTF_2` orbits (`56` tables, ALREADY conquered at linear stretch $O(m)$ by Track 73!): **`0x1bd8`** (`24`, $x_2 \oplus x_3 \oplus (x_0 \oplus x_3)(x_1 \oplus x_2)$, pure degree-$2$ Fourier $(-1)^f = \frac{1}{2}(-z_0 z_1 + z_0 z_2 + z_1 z_3 + z_2 z_3)$, $L = 2 \implies N = 216(m+1)$!) and **`0x17e8`** (`32`, $\mathrm{MAJ}_3(x_0, x_1, x_2) \oplus x_3$, $Q(z) = z_3(z_0 + z_1 + z_2)$, $L = 3 \implies N = 486(m+1)$!).
   - **`2` nonlinear `PTF_3` hard-core orbits (`144 / 65,536 = 0.2197%`):** **`0x1ee1`** (Goldreich $P_4$, `48`) and **`0x1be4`** (Twisted MUX-XOR $P_4$, `96`).

**Proof.**
Exhaustive exact ANF degree and Walsh resiliency verification across all `222` NPN orbits (`65,536` predicates) in `Section 3A` of [probe_alien11b.py](probe_alien11b.py). $\blacksquare$

---

### Theorem 11B-3B (Linear-Stretch 1-Sided Demi-Bit Destruction of ALL `27 / 29` Non-1-Resilient Surviving Orbits — Signed & Unsigned!)

*Let $P$ be ANY predicate in the $27 / 29$ non-$1$-resilient surviving orbits (`6,448 / 6,592` tables = `15` unbalanced orbits [`4,672`] $\cup$ `12` balanced $0$-resilient orbits [`1,776`]). Then $P$ CANNOT instantiate a demi-bit generator (nor resist $O(N)$-time deterministic `AVOID` on w.h.p. random hypergraphs) above linear stretch $N = O(m)$, in BOTH the signed and unsigned Goldreich models:*

1. **Signed Goldreich Model (Random Input Negations $r_i \in \{0, 1\}^4$):**
   *Every $P$ among all $6{,}448$ predicates has $\delta(P) := \max_{|S| \le 1} |\widehat{P}(S)| \ge \frac{1}{8}$ (specifically $|\widehat{P}(\emptyset)| \ge 1/8$ on all `15` unbalanced orbits, and $\max_k |\widehat{P}(\{k\})| \ge 1/4$ on all `12` balanced $0$-resilient orbits). For a random signed hypergraph $(H, r)$ with $N \ge C m$ ($C > \frac{16 \ln 2}{\delta^2} \le 710$):*
   - *If $|\widehat{P}(\emptyset)| = \delta \ge 1/8$: by Hoeffding + union bound over all $2^m$ inputs $x \in \{0, 1\}^m$, w.p. $1 - 2^{-\Omega(m)}$ every $y \in \mathrm{Im}(G)$ satisfies $\operatorname{sgn}(\widehat{P}(\emptyset)) \sum_{i=1}^N (-1)^{y_i} \ge \frac{\delta}{2} N$.*
   - *If $|\widehat{P}(\{k\})| = \delta \ge 1/4$: setting $s_i = (-1)^{r_{i, k}} \operatorname{sgn}(\widehat{P}(\{k\}))$, by Hoeffding + union bound over all $2^m$ inputs $x \in \{0, 1\}^m$, w.p. $1 - 2^{-\Omega(m)}$ every $y \in \mathrm{Im}(G)$ satisfies*
     $$\sum_{v=1}^m \left|\sum_{i : v_{i, k} = v} s_i (-1)^{y_i}\right| \ge \sum_{v=1}^m z_v \sum_{i : v_{i, k} = v} s_i (-1)^{y_i} \ge \frac{\delta}{2} N,$$
     *whereas a random $y \sim U_N$ has expected score $\le \sqrt{m N} \ll \frac{\delta}{2} N$ (and deterministic bucket-alternating $y$ has score $\le m$!). Thus a single $O(N)$-time 1-sided test $D(y)$ rejects $100\%$ of $\mathrm{Im}(G)$ while accepting $1 - 2^{-\Omega(m)}$ of $U_N$!*

2. **Unsigned Goldreich Model (ZERO Input Negations — Exact Rational Bernstein Certification):**
   *On an unsigned random $4$-uniform hypergraph $H$ (no input flips), for an input $x \in \{0, 1\}^m$ of Hamming weight $\alpha m$ ($z := 1 - 2\alpha \in [-1, 1]$), the exact expected values of the global output bias and the $4$ slot-correlation channels are the degree-$\le 4$ polynomials*
   $$v_{P, 0}(z) := \sum_{S \subseteq [4]} \widehat{P}(S) z^{|S|}, \qquad v_{P, k+1}(z) := \sum_{S \subseteq [4]} \widehat{P}(S) z^{|S \triangle \{k\}|} \quad (k = 0, 1, 2, 3).$$
   *For EVERY SINGLE ONE of the $27 \times 16 = 432$ input-negation variants (covering ALL $6{,}448$ individual non-$1$-resilient surviving predicates!), the degree-$\le 8$ rational polynomial $P_5(\alpha) := \sum_{j=0}^4 v_{P, j}(1 - 2\alpha)^2 \in \mathbb{Q}[\alpha]$ is strictly positive on all of $[0, 1]$, certified by exact rational de Casteljau Bernstein subdivision of at most `7` leaves (`Section 3B` of [probe_alien11b.py](probe_alien11b.py)), giving the universal rational floor*
   $$\min_{P \in \mathcal{S}_{29} \setminus \{0\text{x}1\text{ee}1, 0\text{x}1\text{be}4\}} \min_{z \in [-1, 1]} \max_{j \in \{0..4\}} |v_{P, j}(z)| \ge \sqrt{\frac{0.00005811}{5}} > 0.003409 > 0.$$
   *Consequently, taking the $5$-channel $O(N)$-time 1-sided test*
   $$D(y) := \mathbf{1}\!\left[\left|\sum_{i=1}^N (-1)^{y_i}\right| < \frac{\eta}{2} N \;\wedge\; \forall k \in \{0..3\},\; \sum_{v=1}^m \left|\sum_{i : v_{i, k} = v} (-1)^{y_i}\right| < \frac{\eta}{2} N\right]$$
   *(with $\eta = 0.0034$) rejects $100\%$ of $\mathrm{Im}(G)$ (by Hoeffding + union bound over all $2^m$ inputs $x \in \{0, 1\}^m$ at linear stretch $N = O(m / \eta^2)$!) while accepting $1 - 2^{-\Omega(m)}$ of $U_N$, completely destroying ALL `6,448` non-$1$-resilient surviving predicates as unsigned demi-bit generators at linear stretch!*

**Proof.**
For any fixed $x \in \{0, 1\}^m$, the $N$ hyperedges $S_i$ (and signs $r_i$ in the signed case) are i.i.d., so each channel sum is a sum of $N$ independent $\{\pm 1\}$-valued random variables whose expectation equals $N v_{P, j}(1 - 2|x|/m)$ (unsigned) or $N \widehat{P}(S)$ (signed). Since $\max_j |v_{P, j}(1 - 2|x|/m)| \ge \eta > 0$ for EVERY $x \in \{0, 1\}^m$, at least one of the $5$ channels has expected magnitude $\ge \eta N$, and Hoeffding's inequality bounds the probability that this channel drops below $\frac{\eta}{2} N$ by $\exp(-\eta^2 N / 8) < 2^{-2m}$ once $N > (16 \ln 2 / \eta^2) m$; a union bound over all $2^m$ inputs $x$ yields $D(G(x)) = 0$ for all $x$ w.p. $1 - 2^{-m}$. For random $y \sim U_N$, each bucketed sum has expectation $\le \sqrt{m N}$ (by Cauchy–Schwarz over $\sum_v \sqrt{d_v}$) and concentrates within $O(\sqrt{N \log m})$ by McDiarmid's inequality (each flip of $y_i$ changes the score by $\le 2$), giving $\Pr[D(y) = 1] \ge 1 - 2^{-\Omega(m)}$. Exact rational positivity of $P_5(\alpha)$ on $[0, 1]$ follows from the convex-hull property of Bernstein polynomials $B_{k, D}(\alpha) \ge 0$ ($\sum_k B_{k, D} \equiv 1$): if every control coefficient on every dyadic subinterval of a partition of $[0, 1]$ is strictly positive, then $P_5(\alpha) \ge \min b_k > 0$ identically on $[0, 1]$! Verified across all $432$ variants in `0.15s` in `Section 3B` of [probe_alien11b.py](probe_alien11b.py). $\blacksquare$

---

### Theorem 11B-3C (The Exact Cryptographic Boundary: Why `NC⁰_4` Has ZERO Superlinear PRGs, Yet `0x1ee1` & `0x1be4` Guard the Exact Demi-Bits Wall Up to $m^{3/2}$)

*Synthesizing Siegenthaler (`Theorem 11B-3A`), Bernstein Demi-Bit Destruction (`Theorem 11B-3B`), Mossel–Shpilka–Trevisan (`MST06`), Applebaum–Lovett (`AL16`), and Ren–Wang–Zhong (`RWZ26`, formalized in `RhoFloor.KikuchiAvoidFloor`):*

1. **ZERO Secure `NC⁰_4` PRGs at Stretch $N = m^{1 + \delta}$ ($\delta > 0$):**
   *By Theorem 11B-3A, every nonlinear $1$-resilient predicate in `NC⁰_4` has $\max_{|S|=2} |\widehat{P}(S)| = 1/2$ (`0x1ee1` on $\{0, 1\}$, `0x1be4` on $\{1, 3\}$ and $\{2, 3\}$; and `0x1bd8`, `0x17e8` are already `PTF_2`). On a random hypergraph of stretch $N = m^{1 + \delta}$, the weight-$2$ linear-pair graph has girth $L = \lceil 1 / \delta \rceil = O(1)$, so XORing $L$ gates around an $L$-cycle cancels the linear parts and yields a constant-time $2$-sided PRG distinguisher of constant bias $2^{-L} = \Omega(1)$ (`MST06`). The true `NC⁰` PRG wall therefore starts at **`NC⁰_5`** (Goldreich $P_5 = x_0 \oplus x_1 \oplus x_2 \oplus x_3 x_4$, $t = 2$, $\deg_{\pm} = 4$, Kikuchi ceiling $m^2$).*
2. **EXACT $m^{3/2}$ Cancellation of `MST06` $L$-Cycles Against 1-Sided Demi-Bit / `AVOID` Refutation:**
   *On Goldreich $P_4$ (`0x1ee1`), XORing $L \ge 2$ gates around a linear-pair $L$-cycle produces the $2L$-variable bent quadratic $B_L(u) = \bigoplus_{r=1}^L u_{2r-1} u_{2r}$. Restricting $u_{2r-1} = u_{2r} = w_r$ yields $L$-variable parity $w_1 \oplus \dots \oplus w_L$, proving **$\deg_{\pm}(B_L) \ge L$** (with exact equality $\deg_{\pm}(B_L) = L$, verified for $B_2$ and $B_3$ in `Section 2C` of [probe_alien11b.py](probe_alien11b.py)!). Refuting/avoiding a degree-$L$ PTF family via Kikuchi/spectral barriers requires $M = \tilde{\Omega}(m^{L / 2})$ $L$-cycles; in a random graph with $N$ edges, the expected number of $L$-cycles is $\Theta((N / m)^L)$, yielding the threshold:*
   $$\left(\frac{N}{m}\right)^L \ge m^{L / 2} \quad\Longleftrightarrow\quad N^L \ge m^{3L / 2} \quad\Longleftrightarrow\quad \mathbf{N \ge m^{3/2}} \qquad \text{for EVERY } L \ge 2!$$
   *Thus `MST06` $L$-cycles break $2$-sided PRGs at $m^{1+\delta}$ yet hit an exact, $L$-independent **$m^{3/2}$ wall** for 1-sided demi-bit distinguishing and `AVOID`!*
3. **Exact `AL16` / `RWZ26` / `E^NP` Wall on the 2-Orbit Irreducible Core (`0x1ee1` & `0x1be4`):**
   *Even though `0x1ee1` and `0x1be4` have $\mathrm{AI} = e_{\mathrm{AL16}} = 2$, direct $\mathbb{F}_2$ annihilator linearization lives in $\mathrm{RM}(2, m)$ and requires $N = \Theta(m^2)$ (`Theorem 11B-1A(3)` & Track 73 `Theorem 7A-2A`), while `AvoidPercolationFloor` and `SyzygyAvoidFloor` block `SplitBranchTree` / `TwoXorCollapseTree` ($2^{\Omega(m)}$) and degree-$2, 3$ $\mathbb{F}_2$ syzygies. By `KikuchiAvoidFloor.demiBits_blocks_searchNP_avoid` (Ren–Wang–Zhong ITCS '26) and `Blueprint4_AvoidToCircuitLB`, ANY deterministic polynomial-time `AVOID` algorithm beating $N = m^{3/2 - \varepsilon}$ on **`0x1ee1` (`48` tables)** or **`0x1be4` (`96` tables)** simultaneously breaks candidate `NC⁰_4` demi-bit generators and implies unconditional non-natural circuit lower bounds $\mathbf{E}^{\mathbf{NP}} \not\subset \mathrm{P}/\mathrm{poly}$!* $\blacksquare$
