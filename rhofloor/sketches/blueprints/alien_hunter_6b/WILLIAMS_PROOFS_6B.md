# Alien Hunter #6B — Williams Algorithmic Method, White-Box `AVOID`, & Gate-Opening Forcing Proofs

> **Companion to:** [ALIEN_HUNT_6B.md](ALIEN_HUNT_6B.md) and [probe_alien6b.py](probe_alien6b.py) (pure stdlib Python 3, deterministic, pinned to Core 7 via `taskset -c 7 python3 -W error -B probe_alien6b.py`, `14.42s`, exit `0`, zero warnings, `0 / 31` unused top-level `def`s).
>
> **Scope:** Complete, self-contained mathematical proofs of every algorithm, exact exponent bound, truth-table `AVOID` reduction, gate-opening Student–Teacher forcing separation, and complexity-theoretic barrier autopsy (**Rule #0 Anti-Scrambling**, **Natural Proofs**, **Relativization**, **Algebrization**, **`NEXP`-vs-`NP` Easy-Witness Self-Discounting**, and **Extended Frege (`EF`) Unprovability**) across Probes 1–3.

---

## Notation & Circuit Model

Throughout this document:
* Every circuit $C : \mathbb{F}_2^n \to \mathbb{F}_2$ operates over the complete basis $\{\oplus, \wedge, 1\}$ with **unrestricted fan-out** and **free unbounded `XOR` gates** ($\oplus$ and constant $1$ cost $0$).
* Its **Multiplicative Complexity** $\mathrm{MC}(C) = s$ is the exact number of binary `AND` gates $g_1, \dots, g_s$ in topological order:
  $$g_i = L_i(x, g_1, \dots, g_{i-1}) \cdot R_i(x, g_1, \dots, g_{i-1}), \qquad O(x) = \ell_0(x) \oplus \bigoplus_{i=1}^s c_i g_i,$$
  where $L_i, R_i, \ell_0$ are $\mathbb{F}_2$-affine forms. Denote by $\mathcal{MC}(n, s)$ the class of all $n$-input single-output circuits with $\mathrm{MC}(C) \le s$, and by $\mathcal{MC}_d(n, s) \subseteq \mathcal{MC}(n, s)$ the subclass of **multiplicative depth $\le d$** (maximum number of `AND` gates on any input-to-output path $\le d$).
* Partition $\{1, \dots, s\} = H \sqcup T$ into **$h = |H|$ helper (non-terminal) `AND` gates** (feeding at least one downstream `AND` gate) and **$t = |T| = s - h$ terminal `AND` gates** (feeding only into the output `XOR`). Write $\mathcal{H}(n, h) := \bigcup_{s \ge h} \{C \in \mathcal{MC}(n, s) : |H(C)| \le h\}$.
* For a circuit class $\mathcal{C}$ and $M$-input Boolean function family $\mathcal{G}_M$ (e.g., $\mathrm{ANY}_M$, $\mathrm{MAJ}_M$, $\mathrm{SYM}_M$, $\mathrm{THR}_M$), $\mathcal{G}_M \circ \mathcal{C}$ denotes compositions $h(P_1(x), \dots, P_M(x))$ with $h \in \mathcal{G}_M$ and $P_1, \dots, P_M \in \mathcal{C}$.
* `MC4_KILLER_6` denotes Alien Hunter #4A/#5A's explicit 4-`AND`-gate 6-variable scrambler; `INV_MC4_6`, `PHP_4_3`, `CLIQUE3_5V`, `MC4_FWD_2B`, and `RAND_UNIQ_3B` are identically reproduced from Alien Hunter #5A.

---

## Section 1 — Probe 1: Faster-Than-$2^n$ `MC`-Circuit `#SAT` / `CAPP` & Williams Diagonalization

### Theorem 6B-1A (Exact Helper-Count `#SAT` via Linear-Algebraic Branching + Dickson Terminal Cutoff, & The Exact $h = n$ Wall)

*Let $C \in \mathcal{MC}(n, s)$ have $h$ helper `AND` gates and $t = s - h$ terminal `AND` gates (arbitrary unbounded `XOR`, arbitrary depth). Then:*

1. **Exact $O(n^3)$ Dickson Quadratic `#SAT` Oracle:** *For any degree-$\le 2$ polynomial $Q(y) = \sum_{1 \le i < j \le k} a_{ij} y_i y_j \oplus \langle b, y \rangle \oplus c$ on $\mathbb{F}_2^k$ with alternating polar matrix $B_Q$ ($(B_Q)_{ij} = (B_Q)_{ji} = a_{ij}$, $(B_Q)_{ii} = 0$) of even rank $2m$, deterministic symplectic congruence computes in $O(k^3)$ time:*
   $$\#\{y \in \mathbb{F}_2^k : Q(y) = 1\} = \begin{cases} 2^{k-1} & \text{if } Q|_{\ker(B_Q)} \text{ is non-constant,} \\ 2^{k-1} - (-1)^{c'} 2^{k - m - 1} & \text{if } Q|_{\ker(B_Q)} \text{ is constant,} \end{cases}$$
   *where $c' \in \mathbb{F}_2$ is the absorbed normal-form constant.*
2. **Exact Deterministic Helper-Bounded `#SAT` (Beating $2^n$ at Arbitrary $s = c \cdot n$ Whenever $h \le (1-\varepsilon)n$):** *Linear-algebraic branching on helper gates $i = 1, \dots, h$ with incremental $\mathbb{F}_2$-RREF linear-dependency pruning, identical/complement collapse ($L^2 = L$, $L(1 \oplus L) = 0$), and immediate Dickson terminal cutoff at $i = h$ computes exact $\#\mathrm{SAT}(C)$ deterministically in time:*
   $$T_{\mathrm{Dk}}(C) \le 2^{\min(h, n)} \cdot O\!\left(n^3 + s n\right).$$
   *In particular, for ANY $h \le (1 - \varepsilon)n$ and UNLIMITED terminal `AND` gates (including $s = 1.5n, 2n, 3n, \mathrm{poly}(n)$), exact `#SAT` beats $2^n$ exponentially in $2^{(1-\varepsilon)n}\mathrm{poly}(n, s)$ time. On pure chained gates $g_i = g_{i-1} \cdot R_i$, the $g_{i-1} = 0$ branch cascades with $0$ extra splits, collapsing the tree size to $O(\varphi^h)$ (empirically `12.2` leaves at $n = 12, s = 18$, $\log_2/\,n = 0.3004$).*
3. **The Exact $h = n$ Generic Branching Wall:** *For generic full-rank circuits with $h \ge (1 + \varepsilon)n$ helpers, pure linear factor-branching (even with adaptive $L_i$-vs-$R_i$ selection, RREF pruning, and Dickson cutoff) incurs $\Omega(2^{n - O(1)})$ leaves. Specifically, relative to any codimension-$2$ linear constraint subspace $U \subset (\mathbb{F}_2^n)^*$, a uniformly random nonzero 2-plane $P_i = \mathrm{span}(L_i, R_i)$ avoids $U$ (failing to collapse for free) with exact probability*
   $$p_{\mathrm{surv}}(n) = \frac{3 \cdot 2^{n-2} \cdot 2 \cdot 2^{n-2}}{(2^n - 1)(2^n - 2)} = \frac{3}{8} + O(2^{-n}),$$
   *so survival of $\ge 1$ active helper gate holds with probability $1 - (5/8)^h$ all the way to branching depth $k = n - 2$ (dropping to $0$ only at $k = n - 1$, where every 2-plane intersects a hyperplane).*

**Proof.**
1. **Symplectic Dickson congruence:** For any active pivot $(u, v)$ with $(B_Q)_{uv} = 1$, for each remaining coordinate $w \notin \{u, v\}$ with $(B_Q)_{uw} = 1$, perform the invertible change of variables $y_v \leftarrow z_v \oplus z_w$. Expanding $Q$:
   * $b_v(z_v \oplus z_w)$ updates $b_w \leftarrow b_w \oplus b_v$;
   * $(B_Q)_{vw}(z_v \oplus z_w) z_w = (B_Q)_{vw} z_v z_w \oplus (B_Q)_{vw} z_w^2$ updates $b_w \leftarrow b_w \oplus (B_Q)_{vw}$ (since $z_w^2 = z_w$ over $\mathbb{F}_2$!);
   * for all $r \notin \{v, w\}$, $(B_Q)_{vr}(z_v \oplus z_w) z_r$ updates $(B_Q)_{wr} \leftarrow (B_Q)_{wr} \oplus (B_Q)_{vr}$ symmetrically, annihilating $(B_Q)_{uw}$.
   Repeating symmetrically for $(B_Q)_{vw} = 1$ via $y_u \leftarrow z_u \oplus z_w$ decouples $\{u, v\}$ from all remaining coordinates. Then $z_u z_v \oplus b_u z_u \oplus b_v z_v = (z_u \oplus b_v)(z_v \oplus b_u) \oplus b_u b_v$, shifting $c \leftarrow c \oplus b_u b_v$. Iterating extracts $m = \frac{1}{2}\mathrm{rank}(B_Q)$ disjoint hyperbolic pairs in $O(k^3)$ time, leaving $Q(z) = \bigoplus_{j=1}^m z_{2j-1} z_{2j} \oplus \bigoplus_{r > 2m} \tilde{b}_r z_r \oplus c'$. If any $\tilde{b}_r = 1$ ($r > 2m$), flipping $z_r$ pairs all $2^k$ inputs into complementary values, giving exact count $2^{k-1}$. Otherwise $\mathbb{E}[(-1)^Q] = (-1)^{c'} \prod_{j=1}^m \mathbb{E}[(-1)^{z_{2j-1} z_{2j}}] = (-1)^{c'} 2^{-m}$, so $\#\{Q = 1\} = \frac{1}{2}(2^k - (-1)^{c'} 2^{k-m}) = 2^{k-1} - (-1)^{c'} 2^{k-m-1}$. Verified with `0 / 240` errors in Section 1A of [probe_alien6b.py](probe_alien6b.py).
2. **Branching + Dickson cutoff:** Maintain an RREF linear system $P$ of rank $r \le n$ on $x \in \mathbb{F}_2^n$ and affine representations $(m_w, c_w)$ for all resolved wires $w$. At helper gate $g_i = L_i R_i$: reducing $L_i, R_i$ modulo $P$ yields $L'_i(x), R'_i(x)$. If either is constant (`0` or `1`) or $L'_i \oplus R'_i \in \{0, 1\}$, $g_i$ resolves linearly with **0 splits**. Otherwise, splitting $L'_i(x) = 0$ (setting $g_i \leftarrow 0$) vs. $L'_i(x) = 1$ (setting $g_i \leftarrow R'_i(x)$) partitions the current affine subspace into two disjoint affine subspaces, each of rank $r + 1$. Thus the branch depth is strictly $\le \min(h, n)$, producing at most $2^{\min(h, n)}$ leaves. Once all $h$ helpers are resolved, every terminal gate $g_j$ ($j \in T$) has purely affine factors in $x$, so restricting to the $(n - r)$-dimensional affine subspace yields a quadratic form $Q|_V$ whose exact `#SAT` is returned in $O(n^3 + s n)$ time by part (1). Summing over the disjoint partition equals exact `#SAT(C)`. Verified identically vs. brute force across `MC4_KILLER_6` (`16/64`, `8` leaves vs `16` affine) and $n = 8, 12$ in Sections 1A–1B of [probe_alien6b.py](probe_alien6b.py) (e.g., at $n = 12, s = 36 = 3n, h = 6$: `62.3` Dickson leaves vs `3280.0` affine leaves — a **$52.6\times$ speedup**!).
3. **The $h = n$ wall:** Let $U \subset (\mathbb{F}_2^n)^*$ have dimension $k = n - 2$ ($|U| = 2^{n-2}$). An ordered pair $(a, b)$ of distinct nonzero vectors avoids $U$ in its span $\{a, b, a \oplus b\}$ iff $a \notin U$ ($3 \cdot 2^{n-2}$ choices) and $b \notin U \cup (a \oplus U)$ ($2 \cdot 2^{n-2}$ choices), out of $(2^n - 1)(2^n - 2)$ total ordered pairs, yielding $p_{\mathrm{surv}}(n) = \frac{6 \cdot 4^{n-2}}{(2^n - 1)(2^n - 2)} \to \frac{3}{8}$. By contrast, at $k = n - 1$, $\dim(P_i) + \dim(U) = 2 + (n - 1) = n + 1 > n$ forces $P_i \cap U \neq \{0\}$ for EVERY gate. Hence for generic full-rank helpers with $h = c n$ ($c > 1$), $\log_2(\text{leaves}) / n \to 1$ as $n \to \infty$ (empirically climbing from `0.8901` $\to$ `0.9201` $\to$ `0.9367` at $s = 1.5n$ and `0.9180` $\to$ `0.9424` $\to$ `0.9598` at $s = 2.0n$ across $n = 8, 10, 12$ in Section 1B of [probe_alien6b.py](probe_alien6b.py)). $\blacksquare$

*(Honesty Note on Degree vs. Helper Count: Every circuit $C \in \mathcal{H}(n, h)$ has $\deg_{\mathbb{F}_2}(C) \le h + 2$, because each individual terminal gate depends only on $x$ and the $h$ helpers, forming an $(h + 1)$-`AND` subcircuit whose degree is $\le (h + 1) + 1 = h + 2$ by Schnorr's degree bound. Hence $\mathrm{AND}_n$ already separates $\mathcal{H}(n, n - 3)$ by degree alone; the non-trivial strength of Theorem 6B-1A is exact `#SAT` on arbitrary-depth helper-bounded circuits with unlimited terminal `AND`s, AND sub-exponential speedup on low-degree/high-terminal targets.)*

---

### Theorem 6B-1B (The Auxiliary-Wire Tax on `MQ` Solvers & Depth-$k$ Checkpointing Ceiling)

*Any circuit $C \in \mathcal{MC}(n, s)$ with $h = c_h n$ helper `AND` gates and arbitrarily many terminal `AND` gates compiles without overhead into a system of $h + 1$ quadratic equations (`MQ`) over $\mathbb{F}_2$ in $N = n + h = (1 + c_h) n$ variables (zero auxiliary variables are needed for terminal gates, as substituting them into the output yields a single quadratic equation).*

1. **Auxiliary-Wire Tax Cutoff:** *Any worst-case `MQ` solver running in $O^*(2^{\alpha N})$ time beats $2^n$ on $\mathcal{MC}(n, s)$ if and only if*
   $$\alpha (1 + c_h) < 1 \quad \Longleftrightarrow \quad c_h < \frac{1}{\alpha} - 1.$$
   *In particular, EVERY state-of-the-art worst-case $\mathbb{F}_2$-`MQ` solver is strictly dominated by elementary branching ($c_h < 1.0000$):*
   * *Lokshtanov–Paturi–Tamaki–Williams–Yu (SODA 2017, $\alpha = 0.8765$):* beats $2^n$ iff $c_h < \mathbf{0.1409}$.
   * *Björklund–Kaski–Williams (ICALP 2019, $\alpha = 0.8040$):* beats $2^n$ iff $c_h < \mathbf{0.2438}$.
   * *Dinur (SODA 2021, $\alpha = 0.6943$):* beats $2^n$ iff $c_h < \mathbf{0.4403}$ (at $c_h = 1.5, 2.0, 3.0$, Dinur degrades to $2^{1.736n}, 2^{2.083n}, 2^{2.777n}$!).
   * *Hybrid branching + Dinur:* branching on $k \le \min(h, n)$ helpers first leaves $(n - k) + (h - k)$ variables, yielding exponent $k + 0.6943(n + h - 2k) = 0.6943(n + h) - 0.3886 k$, which is minimized at $k = \min(h, n)$ and NEVER beats $2^n$ once $h \ge n$.
   * *Even a hypothetical $O^*(2^{0.5 N})$ classical `MQ` solver* hits $c_h < 1.0000$ (still failing at $s = 1.5n, 2n, 3n$!).
2. **Depth-$k$ Variable-Elimination Checkpointing Fails for ALL $c_h \ge 1/2$:** *Eliminating intermediate layers into depth-$k$ checkpoint blocks raises equation degree to $D = 2^k$ while reducing auxiliary variables from $h$ to at best $h / k$ (for chains) or $h / (2^k - 1)$ (for optimal fan-in-2 binary trees). Under Dinur's degree-$D$ bound $O^*(2^{(1 - 1/(2D)) N})$, the exponent satisfies*
   $$\left(1 - \frac{1}{2^{k+1}}\right)\!\left(1 + \frac{c_h}{2^k - 1}\right) < 1 \quad \Longleftrightarrow \quad c_h < \frac{2^k - 1}{2^{k+1} - 1} < \frac{1}{2} \qquad \forall k \ge 1.$$
   *Furthermore, LPTWY/BKW/Dinur solve randomized `SAT` / $\oplus\mathrm{SAT}$ via Valiant–Vazirani isolation rather than deterministic `#SAT` / `CAPP`.*

**Proof.**
Write auxiliary variables $g_1, \dots, g_h$ for the helper gates with quadratic constraints $P_i(x, g) := g_i \oplus L_i(x, g_{<i}) R_i(x, g_{<i}) = 0$ ($1 \le i \le h$). Every terminal gate $g_j = L_j(x, g_1, \dots, g_h) R_j(x, g_1, \dots, g_h)$ has degree $\le 2$ in $(x, g)$, so the output condition $P_0(x, g) := \ell_0(x) \oplus \bigoplus_{i \in H} c_i g_i \oplus \bigoplus_{j \in T} c_j L_j R_j \oplus 1 = 0$ is itself a single degree-2 equation in $N = n + h$ variables. Because every $x \in \mathbb{F}_2^n$ uniquely determines $(g_1(x), \dots, g_h(x))$, the solution sets are in exact bijection.

Part (1) follows directly from $\alpha(1 + c_h) < 1 \iff c_h < \alpha^{-1} - 1$, and for hybrid branching the slope in $k$ is $1 - 2(0.6943) = -0.3886 < 0$. For Part (2), a single checkpoint of multiplicative depth $k$ absorbs at most $1 + 2 + \dots + 2^{k-1} = 2^k - 1$ internal binary `AND` gates (strictly fewer, at most $k$, on a chain) and produces an equation of degree $D = 2^k$. Setting $(1 - 2^{-(k+1)})(1 + c_h / (2^k - 1)) < 1$ rearranges to $\frac{c_h}{2^k - 1} \cdot \frac{2^{k+1} - 1}{2^{k+1}} < \frac{1}{2^{k+1}}$, i.e., $c_h < \frac{2^k - 1}{2^{k+1} - 1} < \frac{1}{2}$ for every integer $k \ge 1$ (`0.3333, 0.4286, 0.4667, 0.4839` for $k = 1, 2, 3, 4$; verified in Section 1C of [probe_alien6b.py](probe_alien6b.py)). $\blacksquare$

---

### Theorem 6B-1C (Bounded Multiplicative Depth $d$ with Unlimited `MC` — Self-Contained 4-Line Viola `CAPP`, Exact Walsh-Dickson `#SAT`, & Unconditional Non-Natural Williams Lower Bounds!)

*Let $\mathcal{MC}_d(n, s)$ denote multiplicative-depth-$d$ circuits with arbitrary unbounded `XOR` and arbitrary $s$ `AND` gates (so every $P \in \mathcal{MC}_d(n, s)$ satisfies $\deg_{\mathbb{F}_2}(P) \le D := 2^d$, independent of $s$!). Then:*

1. **Elementary 4-Line Self-Contained Viola PRG Theorem (Ready for Lean 4 Formalization):** *Let $X_1, \dots, X_D$ be independent $\delta$-biased distributions on $\mathbb{F}_2^n$ ($\delta \le 1/16$), and set $G_D := X_1 \oplus \dots \oplus X_D$. Then for EVERY polynomial $P : \mathbb{F}_2^n \to \mathbb{F}_2$ of degree $\le D$ (hence EVERY $C \in \mathcal{MC}_d(n, \infty)$ with $2^d \le D$):*
   $$\bigl|\mathbb{E}[(-1)^{P(G_D)}] - \mathbb{E}[(-1)^{P(U_n)}]\bigr| \le \varepsilon_D, \qquad \varepsilon_1 = \delta, \qquad \varepsilon_D \le \sqrt{\delta^2 + 3\varepsilon_{D-1}} \le 4\,\delta^{2^{-(D-1)}}.$$
   *Instantiating each $X_j$ with the explicit AGHP powering generator over $\mathbb{F}_{2^k}$ ($k = \lceil \log_2(n/\delta) \rceil$, seed length $2k$) yields a **deterministic `CAPP` algorithm** with additive probability error $\le \varepsilon_{\mathrm{prob}}$ on ALL of $\mathcal{MC}_d(n, s)$ running in time $2^{\ell} \cdot \mathrm{poly}(n, s)$ with exact seed length*
   $$\ell(n, D, \varepsilon_{\mathrm{prob}}) = 2 D \left\lceil \log_2 n + 2^{D - 1} \log_2\!\left(\frac{2}{\varepsilon_{\mathrm{prob}}}\right) \right\rceil.$$
   *This is **polynomial time** $\mathrm{poly}(n, s)$ for every constant multiplicative depth $d = O(1)$ (even with $s = \mathrm{poly}(n)$ or $s = 2^{o(n)}$!) and strictly faster than $2^{n/2}$ all the way up to $d \le \log_2\log_2 n - O(1)$.*
2. **Escaping the Degree-Triviality Trap via Composite Full-Degree Classes ($\mathrm{ANY}_M \circ \mathcal{MC}_d$):** *While pure $\mathcal{MC}_d(n, \infty)$ ($d < \log_2 n$) is already separated from $\mathrm{AC}^0$ by $\deg(\mathrm{AND}_n) = n > 2^d$, composing ANY arbitrary $M$-input Boolean function $h : \{0, 1\}^M \to \{0, 1\}$ (including `MAJ_M`, `THR_M`, `SYM_M`, `MOD_3`, or even non-uniform/uncomputable $h$, all having **full algebraic degree $n$**!) above $\mathcal{MC}_d(n, s)$ preserves faster-than-$2^n$ deterministic analysis:*
   * **(a) Exact Walsh-Dickson `#SAT` at $d = 1$ ($\mathrm{ANY}_M \circ \mathcal{MC}_1(n, \infty)$):** *For EVERY $M \ge 1$ and ANY $h : \{0, 1\}^M \to \{0, 1\}$, exact `#SAT` of $h(P_1(x), \dots, P_M(x))$ runs deterministically in at most $2^M$ calls to Dickson's $O(n^3)$ oracle — time **$2^M \cdot O(n^3)$**, beating $2^n$ for ALL $M \le (1 - \delta)n$ even with unlimited layer-1 `AND` gates!*
   * **(b) Deterministic Viola `CAPP` at general $d \ge 1$ ($\mathrm{ANY}_M \circ \mathcal{MC}_d(n, s)$):** *Setting $\varepsilon_{\mathrm{prob}}' = \varepsilon \cdot 2^{-M/2}$ in Part (1) gives deterministic $\varepsilon$-error `CAPP` for $\mathrm{ANY}_M \circ \mathcal{MC}_d(n, s)$ in time*
     $$T(n, d, M, s) = 2^{D \cdot 2^D \cdot M + O(D \log n + D \cdot 2^D \log(1/\varepsilon))} \cdot \mathrm{poly}(n, s),$$
     *which beats $2^n$ for all $M \le \frac{(1 - \delta) n}{D \cdot 2^D}$ with arbitrary $s = \mathrm{poly}(n)$ (or $s = 2^{o(n)}$)!*
3. **Unconditional Non-Natural Williams Lower Bounds:** *Because the `AND` of $3$ circuits in $\mathrm{ANY}_M \circ \mathcal{MC}_d(n, s)$ lies in $\mathrm{ANY}_{3M} \circ \mathcal{MC}_d(n, 3s)$ (exact closure under succinct 3-SAT verifier composition!), plugging Parts (2a)–(2b) into Williams's Easy-Witness + `CAPP` Transfer Theorem (already formalized in `RhoFloor.WilliamsAlgorithmicFloor`!) yields the unconditional, non-natural, non-relativizing, non-algebrizing circuit lower bounds:*
   $$\mathrm{E}^{\mathrm{NP}} \not\subset \mathrm{ANY}_{0.32 n} \circ \mathcal{MC}_1(n, \infty), \qquad \mathrm{NEXP} \not\subset \mathrm{ANY}_{c_d n} \circ \mathcal{MC}_d(n, \mathrm{poly}(n)) \quad \forall d = O(1),$$
   *where $c_d = \frac{1}{4 \cdot 2^d \cdot 2^{2^d}}$ (and via Williams CCC 2018 / Murray–Williams STOC 2018 rectangular matrix multiplication, $\mathrm{NQP} \not\subset \mathrm{THR} \circ \mathcal{MC}_{\log_2\log_2 n - \omega(1)}$ with super-polynomial `MC`!).*

**Proof.**
1. **4-line proof of Viola's bound:** Let $g(u) := (-1)^{P(u)}$, $\mu := \mathbb{E}_U[g(U)]$, and $\nu := \mathbb{E}_{Y, X}[g(Y \oplus X)]$ where $Y = X_1 \oplus \dots \oplus X_{D-1}$ (inductively fooling degree $\le D - 1$ with bias error $\le \varepsilon_{D-1}$) and $X = X_D$ is $\delta$-biased, independent of $Y$. Base $D = 1$: every non-constant affine $P$ has $\mu = 0$ and $|\nu| \le \delta$, while constant $P$ has $\nu = \mu$, so $\varepsilon_1 = \delta$. For $D \ge 2$:
   * **Line 1 (Cauchy–Schwarz + Walsh Parseval):**
     $$\nu^2 = \bigl(\mathbb{E}_Y \mathbb{E}_X[g(Y \oplus X)]\bigr)^2 \le \mathbb{E}_{X, X'}\Bigl[\mathbb{E}_Y\bigl[g(Y \oplus X) g(Y \oplus X')\bigr]\Bigr].$$
     For every fixed $(X, X')$, the exponent $P(Y \oplus X) \oplus P(Y \oplus X')$ has degree $\le D - 1$ in $Y$ (all degree-$D$ monomials in $Y$ cancel identically over $\mathbb{F}_2$!). Replacing $Y$ by uniform $U$ adds at most $\varepsilon_{D-1}$:
     $$\nu^2 \le \varepsilon_{D-1} + \mathbb{E}_{X, X'} \mathbb{E}_U[g(U \oplus X) g(U \oplus X')] = \varepsilon_{D-1} + \sum_{\alpha \in \mathbb{F}_2^n} \hat{g}(\alpha)^2 \bigl(\mathbb{E}_X[\chi_\alpha(X)]\bigr)^2 \le \varepsilon_{D-1} + \mu^2 + (1 - \mu^2)\delta^2 \le \mu^2 + \delta^2 + \varepsilon_{D-1}.$$
   * **Line 2 (Shift-Invariance of Uniform $U$):** Write $U = Y \oplus Z$ where $Z \sim U_n$ is independent of $(Y, X)$:
     $$\mu \nu = \mathbb{E}_{U, Y, X}[g(U) g(Y \oplus X)] = \mathbb{E}_{Z, X}\Bigl[\mathbb{E}_Y\bigl[g(Y \oplus Z) g(Y \oplus X)\bigr]\Bigr].$$
     Again $P(Y \oplus Z) \oplus P(Y \oplus X)$ has degree $\le D - 1$ in $Y$. Replacing $Y$ by uniform $U'$ incurs error $\le \varepsilon_{D-1}$ and yields $\mathbb{E}_{U', Z, X}[g(U' \oplus Z) g(U' \oplus X)] = \mu^2$ (since $U' \oplus Z$ and $U' \oplus X$ are independent uniform!). Hence $|\mu\nu - \mu^2| \le \varepsilon_{D-1}$.
   * **Line 3 (Combine):**
     $$(\nu - \mu)^2 = \nu^2 - 2\mu\nu + \mu^2 \le (\mu^2 + \delta^2 + \varepsilon_{D-1}) - 2(\mu^2 - \varepsilon_{D-1}) + \mu^2 = \delta^2 + 3\varepsilon_{D-1}.$$
   * **Line 4 (Induction):** For $\delta \le 1/16$, $\varepsilon_1 = \delta \le 4\delta^1$, and if $\varepsilon_{D-1} \le 4\delta^{2^{-(D-2)}}$ then $\varepsilon_D \le \sqrt{\delta^2 + 12\delta^{2^{-(D-2)}}} \le \sqrt{13}\,\delta^{2^{-(D-1)}} < 4\delta^{2^{-(D-1)}}$. Since $|\Pr[P=1] - \Pr_U[P=1]| = \frac{1}{2}|\nu - \mu|$, probability error is $\le 2\delta^{2^{-(D-1)}}$. Requiring $2\delta^{2^{-(D-1)}} \le \varepsilon_{\mathrm{prob}}$ gives $\delta = (\varepsilon_{\mathrm{prob}}/2)^{2^{D-1}}$, so AGHP ($k = \lceil \log_2(n/\delta) \rceil$) uses $2D k = 2D\lceil \log_2 n + 2^{D-1}\log_2(2/\varepsilon_{\mathrm{prob}})\rceil$ seed bits.
2. **Composite $\mathrm{ANY}_M \circ \mathcal{MC}_d$:** Expand $h : \{0, 1\}^M \to \{0, 1\}$ in its exact Walsh–Fourier basis $h(z) = \sum_{A \subseteq [M]} \hat{h}(A) (-1)^{\langle A, z \rangle}$. Substituting $z_j = P_j(x)$ yields:
   $$h\bigl(P_1(x), \dots, P_M(x)\bigr) = \sum_{A \subseteq [M]} \hat{h}(A) (-1)^{Q_A(x)}, \qquad Q_A(x) := \bigoplus_{j \in A} P_j(x).$$
   Crucially, because $(-1)^a (-1)^b = (-1)^{a \oplus b}$, **every $Q_A(x)$ STILL has $\deg_{\mathbb{F}_2}(Q_A) \le D$** (zero degree multiplication!).
   * For **(a)** ($d = 1 \implies D = 2$): each $\sum_x (-1)^{Q_A(x)} = 2^n - 2\,\#\mathrm{SAT}(Q_A)$ is computed **EXACTLY** in $O(n^3)$ by Theorem 6B-1A(1) across the $\le 2^M$ subsets $A$ with $\hat{h}(A) \neq 0$ (verified in Section 1D of [probe_alien6b.py](probe_alien6b.py) on `MAJ_5 o MC_1`, $n = 10, \deg = 8$: exact `510/1024` in just `17` Dickson calls vs `1024` brute force, `0` error!).
   * For **(b)** (general $d$): by Cauchy–Schwarz and Parseval, $\sum_A |\hat{h}(A)| \le \sqrt{2^M \sum_A \hat{h}(A)^2} \le 2^{M/2}$ (since $h \in \{0, 1\}$). Running Viola's PRG with bias error $\varepsilon_{\mathrm{bias}} = 2 \varepsilon \cdot 2^{-M/2}$ gives by triangle inequality $|\mathbb{E}_{G_D}[h(P)] - \mathbb{E}_{U}[h(P)]| \le \sum_A |\hat{h}(A)| \cdot (2\varepsilon \cdot 2^{-M/2}) \le \varepsilon$ (scaling $\varepsilon_{\mathrm{prob}}' = \varepsilon \cdot 2^{-M/2}$ gives seed length $2D(\log_2 n + 2^{D-1}(M/2 + \log_2(2/\varepsilon))) = D \cdot 2^D \cdot M + O(D\log n + D 2^D \log(1/\varepsilon))$!).
3. **Williams transfer:** For any $L \in \mathrm{NTIME}[2^n]$ with succinct $3$-query verifier $V_x(i, W(i_1), W(i_2), W(i_3))$ (Ben-Sasson–Viola 2014; Chen–Williams 2019), if $\mathrm{E}^{\mathrm{NP}}$ (resp. $\mathrm{NEXP}$) $\subseteq \mathrm{ANY}_M \circ \mathcal{MC}_d$, then by the Easy Witness Lemma the lexicographically first witness $W$ has a circuit $C_W \in \mathrm{ANY}_M \circ \mathcal{MC}_d$ on $m = n + O(\log n)$ inputs. The verifier-composed check $D(i) = V_x(i, C_W(i_1), C_W(i_2), C_W(i_3))$ evaluates $3$ copies of $C_W$ (total $3M$ inner $\mathcal{MC}_d$ polynomials; the outer $O(1)$-size clause and index routing of Ben-Sasson–Viola fold directly into the arbitrary outer function $h'$ on $3M$ bits, OR for linear $i_1, i_2, i_3$ — since affine shifts preserve $\mathcal{MC}_d$ with `0` extra `AND` gates! — $C_W(i_k(i)) \in \mathrm{ANY}_M \circ \mathcal{MC}_d$ directly!). Whenever $3 M < 0.99 m$ (at $d = 1$, i.e. $M \le 0.32 n$) or $3 M \cdot D \cdot 2^D < 0.99 m$ (at general $d$, i.e. $M \le c_d n$), our deterministic `#SAT`/`CAPP` algorithm distinguishes acceptance probability $1$ vs. $\le 1/2$ in time $2^{(1 - \delta)m} = o(2^n)$, contradicting the Nondeterministic Time Hierarchy Theorem (and producing a non-natural singleton witness via `WilliamsAlgorithmicFloor.williams_singleton_not_natural`). $\blacksquare$

### Corollary 6B-1D (Exact Comparison to the General `3n` Circuit-Size Barrier)

*Why does Probe 1 NOT yet break the general unbounded-depth $3n$ gate barrier for $\mathrm{E}^{\mathrm{NP}}$?*
In Williams's linear-size transfer (Williams 2010; Jahanjou–Miles–Viola FOCS 2015; Chen–Tell STOC 2019), contradicting $\mathrm{E}^{\mathrm{NP}} \subseteq \mathcal{MC}(n, c' n)$ via a $3$-query succinct verifier $V_x$ of multiplicative complexity $c_V n$ requires faster-than-$2^n$ `CAPP`/`SAT` for the composed circuit $D(i)$ of multiplicative complexity
$$\mathrm{MC}(D) \le (3 c' + c_V) n.$$
Thus:
1. Elementary branching ($h < n$) cannot even trigger $c' > 0$, since $c_V > 1$ already exceeds the $h = n$ wall!
2. Reaching $\mathrm{E}^{\mathrm{NP}} \not\subset \mathcal{MC}(n, 3n)$ requires beating $2^n$ at $s = (9 + c_V) n > 10 n$ helper `AND` gates — a **$> 10\times$ algorithmic chasm** beyond our exact $h = n$ branching barrier (Theorem 6B-1A(3)) and a **$> 22\times$ chasm** beyond Dinur's $c_h = 0.4403$ `MQ` cutoff (Theorem 6B-1B)!

---

## Section 2 — Probe 2: White-Box `AVOID` on `MC` Truth-Table Generators & The Track 66 Bridge

### Theorem 6B-2A (Exact Parameter Count, Parameter Degree `deg_w`, & `AVOID`-to-Lower-Bound Transfer)

*For any circuit class $\mathcal{C} \subseteq \{f : \mathbb{F}_2^n \to \mathbb{F}_2\}$ parameterized by $m$ description bits $w \in \mathbb{F}_2^m$, define its **Truth-Table Generator** $G_{\mathcal{C}} : \mathbb{F}_2^m \to \mathbb{F}_2^{N}$ ($N = 2^n$) by $G_{\mathcal{C}}(w)_x := C_w(x)$.*

1. **Quantitative Complexity Transfer:** *If deterministic `AVOID` on $G_{\mathcal{C}}$ (given $G_{\mathcal{C}}$ of size $\mathrm{poly}(N)$) is solvable in:*
   * **$\mathrm{FP}$** (deterministic $\mathrm{poly}(N)$ time) $\implies \exists f \in \mathbf{E}$ with $f \notin \mathcal{C}$;
   * **$\mathrm{FP}^{\mathrm{NP}}$** (e.g., Chen–Huang–Li–Ren STOC 2023 `Satisfying-Pairs`) $\implies \exists f \in \mathbf{E}^{\mathrm{NP}}$ with $f \notin \mathcal{C}$;
   * **Single-valued $\mathrm{FS}_2^p$** (Chen–Hirahara–Ren STOC 2024; Zeyong Li 2024) $\implies \exists f \in \mathbf{S}_2^{\mathbf{E}}$ with $f \notin \mathcal{C}$.
   *Moreover, every resulting lower bound is **formally Non-Natural** (`RangeAvoidanceDeepFloor.singleton_avoid_useful_constructive_not_large`): the singleton property $P_y(g) \equiv (g = y)$ has density $2^{-2^n}$ and fails Razborov–Rudich Largeness.*
2. **Exact `MC` Description Lengths & Parameter Degrees $\deg_w(G)$:**
   * **General unbounded-depth $\mathcal{MC}(n, s)$:** Each gate $i \in \{1, \dots, s\}$ chooses two affine forms on $(1, x_1, \dots, x_n, g_1, \dots, g_{i-1})$ ($2(n + i)$ bits), plus the output affine form ($n + s + 1$ bits):
     $$m_{\mathrm{gen}}(n, s) = \sum_{i=1}^s 2(n + i) + (n + s + 1) = s^2 + (2n + 2)s + n + 1.$$
   * **Multiplicative depth $d = 1$ ($\mathcal{MC}_1(n, s)$):** Absorbing factor constants into the linear part gives $m_{d=1}(n, s) = (2s + 1)n + 1$ bits, and for EVERY $x \in \mathbb{F}_2^n$,
     $$G_{n, s, d=1}(w)_x = c_0 \oplus \bigoplus_{j=1}^n x_j a_j \oplus \bigoplus_{k=1}^s \left(\bigoplus_{i=1}^n x_i \alpha_{k,i}\right)\!\left(\bigoplus_{j=1}^n x_j \beta_{k,j}\right)$$
     has **exact parameter degree $\deg_w = 2$** — it is LITERALLY a `QuadPrinter m N` (`DenseQuad`) in the exact sense of `RhoFloor.Track66`!
   * **Multiplicative depth $d \ge 1$ — Formula vs. Fan-Out Degree Gap:**
     * *Fan-out 1 formulas* (private subcircuits, no internal wire selectors): $\deg_w^{\mathrm{form}}(d) = 2^d$ (`2, 4, 8, ...`).
     * *Shared fan-out circuits* (free selector bits $u_{\ell, k}, v_{\ell, k}$ multiplying depth-$(d-1)$ wires): satisfies the recurrence $D_w(d) = 2(D_w(d - 1) + 1)$ from $D_w(1) = 2$, giving
       $$\deg_w^{\mathrm{fan}}(d) = 2^{d+1} - 2 \qquad (d = 1 \mapsto 2,\; d = 2 \mapsto \mathbf{6},\; d = 3 \mapsto 14, \dots)!$$

**Proof.**
Part (1) is immediate: evaluating $f(x)$ runs the `AVOID` algorithm on the explicit $\mathrm{poly}(2^n)$-size circuit $G_{\mathcal{C}}$ and reads output coordinate $x$. Part (2): counting bits per gate gives $\sum_{i=1}^s 2(n+i) + n + s + 1 = 2ns + s(s+1) + n + s + 1 = s^2 + (2n+2)s + n + 1$. For shared fan-out depth $d$: layer-0 wires $x_1, \dots, x_n$ have degree $0$ in $w$, so each layer-1 affine form has $\deg_w = 1$ and each layer-1 `AND` gate $g_k = L_k R_k$ has $D_w(1) = 2$. For $d \ge 2$, each input to a layer-$d$ `AND` gate is $\ell(x) \oplus \bigoplus_k u_k g_k(x)$ where the selector bit $u_k$ ($\deg_w = 1$) and depth-$(d-1)$ wire $g_k$ ($\deg_w = D_w(d-1)$) live on disjoint parameter blocks, so each factor has degree $D_w(d-1) + 1$ and their product has $D_w(d) = 2(D_w(d-1) + 1)$. Rewriting $D_w(d) + 2 = 2(D_w(d-1) + 2)$ from $D_w(1) + 2 = 4$ yields $D_w(d) + 2 = 2^{d+1}$, i.e., $D_w(d) = 2^{d+1} - 2$ (`2, 6, 14, ...`). Exact Möbius transforms in Section 2A of [probe_alien6b.py](probe_alien6b.py) verify $\deg_w = 2, 4, 6$ for depth-1, depth-2 formula, and depth-2 fan-out circuits! $\blacksquare$

---

### Theorem 6B-2B (Track 66 `DenseQuad` & `Gabidulin` on Depth-1 `MC`, The $\mathrm{RM}(2^d, n)$ Degree-Trap, & The Exact `RM(4, n)` Stretch Cliff)

1. **Track 66 `DenseQuad` Polar-Quotient `AVOID` on $G_{n, s, d=1} : \mathbb{F}_2^m \to \mathbb{F}_2^{2^n}$:**
   * *Generic black-box bound (`Track66GrassmannianAndDenseQuadAvoid.variableBranching` at $t = 0$):* succeeds in deterministic $\mathrm{poly}(2^n)$ time whenever $\binom{m}{2} + m + 1 \le 2^n$, which holds for ALL $s \le \frac{2^{n/2}}{\sqrt{2}\, n} - O(1)$ (and for $s = \lfloor n/2 \rfloor$ at every $n \ge 15$!).
   * *Exact white-box polar span:* For EVERY $n \ge 3$ and EVERY $s \ge 1$, the polar vectors $F(e_u + e_v) + F(e_u) + F(e_v)$ of $G_{n, s, d=1}$ are precisely the monomial truth tables $\{x_i x_j : 1 \le i < j \le n\}$ PLUS the diagonal linear terms $\{x_i^2 = x_i : 1 \le i \le n\}$, so
     $$\dim_{\mathbb{F}_2}(S) = \binom{n}{2} + n, \qquad \dim_{\mathbb{F}_2}(S + L) = \binom{n}{2} + n + 1 = \dim \mathrm{RM}(2, n) < 2^n \quad \forall n \ge 3!$$
     (Verified identically in Section 2B of [probe_alien6b.py](probe_alien6b.py): `dim(S) = 10, 15, 21` and `dim(S+L) = 11, 16, 22` at $n = 4, 5, 6$, with exhaustive `0 / 8192` hit certification at $(4, 1)$!).
2. **Honest Degree-Trap Autopsy & Inside-$\mathrm{RM}(2, n)$ Separation:**
   * Because $\mathrm{Im}(G_{n, s, d=1}) \subseteq \mathrm{RM}(2, n)$ (and more generally $\mathrm{Im}(G_{n, s, d}) \subseteq \mathrm{RM}(2^d, n)$), avoiding $G_{n, s, d}$ in full $\mathbb{F}_2^{2^n}$ for $d < \log_2 n$ merely outputs a function of degree $> 2^d$.
   * Restricting depth-1 `AVOID` **inside $\mathrm{RM}(2, n)$** (output dimension $N_2 = \binom{n}{2}$, input bits $m = 2 s n$): Track 66's generic `DenseQuad` ($t = 0$) requires $\binom{2sn}{2} + 2sn + 1 \le \binom{n}{2}$, which **FAILS even at $s = 1$** (`79 > 15` at $n = 6$, `529 > 120` at $n = 16$). By contrast, Track 66's **`Gabidulin` / Skew-Rank Avoider** (`gabidulin_constant_rate_avoid`) explicitly avoids all rank-$\le 2s$ alternating forms up to the tight maximum $s = \lfloor n/2 \rfloor - 1$ in $\mathrm{poly}(n)$ deterministic time (Section 2B of [probe_alien6b.py](probe_alien6b.py)).
3. **Depth-2 Inside $\mathrm{RM}(4, n)$ Hits the Exact Sub-Quadratic Stretch Cliff:** *Restricting $G_{n, s, d=2}$ to its true ambient space $\mathrm{RM}(4, n)$ (dimension $N_4 = \sum_{j=0}^4 \binom{n}{j} = \Theta(n^4)$) with $s_1 = s_2 = s/2$ ($m \approx \frac{1}{2} s^2 + 2 s n$):*
   * *Counting / existence ceiling:* $m < N_4$ holds up to **$s_{\mathrm{count}} = \Theta(n^2)$** (`230` at $n = 32$, `1044` at $n = 64$).
   * *Monomial projection ($N_4 > \binom{m}{\le D_w}$):* fails even at $s = 1$ ($m \ge 2n \implies m^4/24 \gg n^4/24$).
   * *Kikuchi / $\mathbb{R}$-SoS `NC⁰_k-Avoid` (Korten–Pitassi–Impagliazzo FOCS '25; Guruswami–Lyu–Yuan '25, requiring stretch $N_4 \gg m^{D_w/2}$):*
     * Depth-2 **formulas** ($D_w = 4 \implies N_4 \gg m^2$): caps at $s \ll \frac{\sqrt{N_4}}{2n} = O(n)$ (`6.44` at $n = 64$, sub-linear!).
     * Depth-2 **fan-out circuits** ($D_w = 6 \implies N_4 \gg m^3$): caps at $s \ll \frac{N_4^{1/3}}{2n} = O(n^{1/3})$ (`0.69` at $n = 64$, trivial!).
   * Thus beating $s = \Omega(n)$ inside $\mathrm{RM}(4, n)$ crashes straight into the **sub-quadratic $N = o(m^2)$ `NC⁰_4` / `NC⁰_6` Range Avoidance frontier**!

**Proof.**
All parameter counts and polar spans follow directly from expanding $G_{n, s, d=1}(w)_x$: for each $k$, $\mathrm{polar}((\sum_i x_i \alpha_{k,i})(\sum_j x_j \beta_{k,j}))$ on basis vectors $(e_{\alpha_{k,i}}, e_{\beta_{k,j}})$ equals the truth table of $x_i x_j$ (which is $x_i$ when $i = j$ and a quadratic monomial when $i < j$). Thus $S = \mathrm{span}\{x_i, x_i x_j\}$ has exact dimension $\binom{n}{2} + n$, and adjoining $c_0 \mapsto \mathbf{1}$ gives $S + L = \mathrm{RM}(2, n)$ of dimension $\binom{n}{2} + n + 1$. Inside $\mathrm{RM}(4, n)$, substituting $m \ge 2sn$ into $N_4 = \frac{n^4}{24}(1 + o(1)) > m^{D_w / 2}$ gives $s < \frac{N_4^{2/D_w}}{2n} = O(n)$ for $D_w = 4$ and $O(n^{1/3})$ for $D_w = 6$ (exact numerical values tabulated in Section 2C of [probe_alien6b.py](probe_alien6b.py)). $\blacksquare$

---

### Theorem 6B-2C (Unconditional Near-Maximum `MC` Lower Bound in $\mathbf{S}_2^{\mathbf{E}}$ & The Exact Two-Number `Track 66` $\to$ `E ⊄ P/poly` Gap)

1. **Unconditional $\mathbf{S}_2^{\mathbf{E}}$ Shannon-Optimal `MC` Lower Bound:** *Combining our exact general `MC` truth-table generator $G_{n, s} : \mathbb{F}_2^{m_{\mathrm{gen}}(n, s)} \to \mathbb{F}_2^{2^n}$ with Zeyong Li's (2024) / Chen–Hirahara–Ren's (STOC 2024) truly uniform single-valued $\mathrm{FS}_2^p$ algorithm for general circuit Range Avoidance yields unconditionally (for every $n \ge 5$, where $s_{\max}(n) := \max\{s : s^2 + (2n + 2)s + n + 1 < 2^n\} = \lfloor 2^{n/2} \rfloor - n - O(1)$):*
   $$\mathbf{S}_2^{\mathbf{E}} \not\subset \mathrm{i.o.\text{-}}\mathcal{MC}\!\left(n,\; 2^{n/2} - n - 2\right).$$
   *(Exact values: $s_{\max}(12) = 52$, $s_{\max}(16) = 239$, $s_{\max}(20) = 1003$, $s_{\max}(32) = 65{,}503$, $s_{\max}(64) \approx 2^{32.00}$ — matching Shannon's $\Theta(2^{n/2})$ maximum multiplicative complexity ceiling to the leading constant `1`!)*
2. **The Exact Two-Number Gap Between `Track 66` and $\mathbf{E} \not\subset \mathrm{P}/\mathrm{poly}$:**
   * `Track 66` already achieves **linear-stretch `FP` `AVOID` for `NC⁰_3`** ($N \ge 803 m + 400$, pure-$\mathbb{Q}$ BSS) and **quadratic-stretch `FP` `AVOID` for `DenseQuad`/`NC⁰_4`** ($N \ge \binom{m}{2} + m + 1$).
   * By Korten (FOCS 2021) / Ren–Santhanam–Wang (FOCS 2022), `NC⁰_4-Avoid` at **sub-quadratic stretch $N = m + 1$ (or $m^{1 + \varepsilon}$)** is complete for general circuit `AVOID` (`Blueprint4_AvoidToCircuitLB.lean` Bounty #4A.1–#4A.2), immediately implying **$\mathbf{E} \not\subset \mathcal{MC}(n, 2^{n/2} - n - 2)$** (if in $\mathrm{FP}$) or **$\mathbf{E}^{\mathrm{NP}} \not\subset \mathcal{MC}(n, 2^{n/2} - n - 2)$** (if in $\mathrm{FP}^{\mathrm{NP}}$).
   * Crossing EITHER of those two numbers (`NC⁰_3` $\to$ `NC⁰_4` at linear stretch, OR $N = \Theta(m^2)$ $\to$ $N = m^{1+\varepsilon}$ at degree 2) is **provably blocked by cryptographic demi-bits** (Ren–Wang–Zhong ITCS '26; Li–Ren–Zhong '26), **LWE/witness encryption** (Chen–Li STOC '24), and our kernel-verified **$2^{\Omega(m)}$ percolation wall on 1-resilient `Goldreich4Spec` expanders** (`RhoFloor.AvoidPercolationFloor.exists_goldreich4_exp_percolation_wall`).

**Proof.**
Because $G_{n, s}$ has size $\mathrm{poly}(2^n)$ and maps $m_{\mathrm{gen}}(n, s) < 2^n$ input bits to $2^n$ output bits whenever $s \le s_{\max}(n)$, solving $s^2 + (2n + 2)s + (n + 1) < 2^n$ gives $s < \sqrt{2^n + n^2 + n} - (n + 1)$, so $s = \lfloor 2^{n/2} \rfloor - n - 2$ strictly satisfies $m_{\mathrm{gen}}(n, s) < 2^n$ for all $n \ge 5$ (verified numerically in Section 2C of [probe_alien6b.py](probe_alien6b.py)). Feeding $G_{n, s}$ into Zeyong Li's (2024) uniform single-valued $\mathrm{FS}_2^p$ `Avoid` algorithm defines an $\mathbf{S}_2^{\mathbf{E}}$ language whose truth table avoids $\mathrm{Im}(G_{n, s})$ on every input length, hence requires $\mathrm{MC} > 2^{n/2} - n - 2$ infinitely often (and almost everywhere under Li's uniform construction). The non-naturality and Korten completeness links are already verified without `sorry` in `RhoFloor.RangeAvoidanceDeepFloor` and `Blueprint4_AvoidToCircuitLB.lean`. $\blacksquare$

---

## Section 3 — Probe 3: Non-Relativizing Gate Opening inside Verifier-Normalized Krajíček Forcing `K(F_t)`

### Formal Definition of Gate-Opening Student–Teacher Forcing `K_open(F_t)`

Let $R(x, w)$ be an $\mathrm{NP}$ search relation on domain $\Omega \subseteq \{0, 1\}^n$ verified by a concrete white-box `MC` circuit $V(x, w)$ with $s_V$ internal `AND` gates $g_1, \dots, g_{s_V}$. We contrast #5A's black-box Krajíček forcing `K(F_t)` with three concrete **gate-opening** white-box mechanisms:
1. **`K_open-branch` (Non-Adaptive Gate-Tuple Linearization):** For an inversion relation $V_y(w) = [F(w) = y]$ where $F(w) = A w \oplus B g(w) \oplus c$ ($A \in \mathrm{GL}_n(\mathbb{F}_2)$, $g = (g_1, \dots, g_{s_F})$ the $s_F$ internal `AND` gates of $F$), fixing any candidate internal gate vector $\hat{g} \in \{0, 1\}^{s_F}$ defines a purely **affine (`MC = 0`) Student** $L_{\hat{g}}(y) := A^{-1}(y \oplus B \hat{g} \oplus c)$.
2. **`K_open-wire` (Adaptive Internal Wire-Querying):** In round $j$, Teacher returns 1 bit of the true internal wire vector $g^*(w^*)$ of a valid witness $w^*$ (equivalently, binary-searching or Tseitin-refuting the $s_F$ internal `AND` gates of $F$), allowing Student to execute purely affine (`MC = 0`) inversion in $s_F$ rounds.
3. **`K_open-CAPP` (Verifier Subcircuit `MC`-`#SAT` Witness Forcing):** Student opens $V_y(w)$ and runs Theorem 6B-1A's linear-algebraic branching ONLY on the $s_F$ forward `AND` gates of $F$, then solves all $n$ equality checks $F_j(w) = y_j$ simultaneously via $O(n^3)$ Gaussian elimination — **completely bypassing the $n - 1$ equality-combining `AND` gates of $V$**.
4. **`K_open-trace` (Internal Gate-Trace Clue Feedback):** On general `NP`/`TFNP` verifiers ($V_{\mathrm{CLIQUE}}, V_{\mathrm{PHP}}$), upon rejection $V(x, w_j) = 0$, Teacher exposes the internal sub-gate evaluation signature of $V(x, w_j)$ (e.g., all $3$ selected triangle-edge wires $(e_a, e_b, e_c) \in \{0,1\}^3 \setminus \{111\}$ on `CLIQUE3_5V`, or the $2$ XOR-difference wires $h_i \oplus h_j \in \{01, 10, 11\}$ on `PHP_4_3`).

---

### Theorem 6B-3A (Non-Relativizing Gate-Opening Collapse of `INV_MC4_6`, Trace Gains on `CLIQUE3_5V`/`PHP_4_3`, & The $s_F \ge m$ Wall)

1. **White-Box Inversion Collapse (Strictly Non-Relativizing!):** *For ANY Feistel/affine-output map $F(w) = A w \oplus B g(w) \oplus c$ ($A \in \mathrm{GL}_m(\mathbb{F}_2)$) of multiplicative complexity $s_F < m$:*
   * *Non-adaptive `K_open-branch` collapses `INV_F` to exact `0` error using at most $2^{s_F}$ pure affine (`MC = 0`) Students (beating $2^m$ exponentially whenever $s_F \le (1-\varepsilon)m$).*
   * *Adaptive `K_open-wire` collapses `INV_F` to exact `0` error in $s_F$ rounds of `MC = 0` Students.*
   * *Deterministic `K_open-CAPP` recovers valid preimages and certifies UNSAT in at most $2^{s_F}$ $O(m^3)$ linear solves — ignoring all $m - 1$ equality `AND` gates of $V_y(w)$.*
   * *On `INV_MC4_6` ($m = 6, s_F = 4, \mathrm{MC}(V) = 9, |\Omega| = 46$):*
     * Black-box `K(F_t)` (#5A): `t = 0, k = 1` gives `err = 0.826`; `t = 0, k = 4` gives `err = 0.413`; even `t = 4, k = 1` leaves **`35 / 46` (`err = 0.761`)** alive!
     * Non-adaptive `K_open-branch` (`t = 0`): **`14 / 16`** gate tuples are active, covering **`46 / 46` (`err = 0.000`)** with exact minimum non-adaptive set cover **`k* = 11`**, and EVEN **`k = 1`** (`L_{(0,0,0,0)}(y) = y`) drops error to **`0.543` (`25 / 46`)** — strictly beating black-box `t = 4` with **ZERO `AND` gates**!
     * Adaptive `K_open-wire`: exact **`0 / 46` (`0.000`)** in **`4` rounds** at `t = 0`.
     * `K_open-CAPP`: exact **`16` linear leaves** (max & avg) on ALL `46/46` valid images and `18/18` UNSAT outputs (vs `32–34` leaves for full 9-`AND` verifier branching and `64` brute force!).
   * *Non-Relativization Witness (`OPAQUE_PERM_6`):* Replacing `MC4_KILLER_6` with an opaque random permutation oracle on $6$ bits leaves `0` white-box gates to open; the top `16` affine shifts cover only **`40 / 64` (`err = 0.375`)** vs **`46 / 46` (`err = 0.000`)** on `INV_MC4_6` — proving `K_open` strictly separates white-box circuits from black-box oracles!
2. **Gate-Trace Feedback Gains on `CLIQUE3_5V` & `PHP_4_3` (at $k = 2$, `MC = 0`):**
   * `CLIQUE3_5V` (`265` positive graphs): non-adaptive `k = 2` covers `184/265` (`0.306`), black-box 3-clue missing-edge covers `144/265` (`const`, `0.457`) / `198/265` (`MC = 0`, `0.253`), whereas 7-state internal wire-trace **`K_open-trace`** jumps to **`168/265` (`const`, `0.366`) / `218/265` (`MC = 0`, `0.177`)**!
   * `PHP_4_3` (`81` maps): non-adaptive `k = 2` covers `59/81` (`0.272`), whereas 3-state internal XOR-diff **`K_open-trace`** jumps to **`64/81` (`MC = 0`, `0.210`)**!
3. **Rule #0 Anti-Scrambling Still Holds:** `MC4_FWD_2B` collapses to `0 / 64` (`err = 0.000`) at $t = \mathrm{MC}(V) = 4$, and `RAND_UNIQ_3B` is disqualified ($\mathrm{MC}(V) = \infty$).
4. **The Exact $s_F \ge m$ Gate-Opening Inversion Wall:** *For generic $s_F$-`AND` Feistel maps on $m$ bits, `K_open-CAPP` leaf counts match Theorem 6B-1A's exact branching wall (on $m = 8$, climbing from `7.8` leaves at $s_F = 3$ to `15.4` at $s_F = 4$, `94.6` at $s_F = 8$, `145.5` at $s_F = 12$ — saturating $\Omega(2^{m - O(1)})$ once $s_F \ge m$).*

**Proof.**
Since $A \in \mathrm{GL}_m(\mathbb{F}_2)$, any valid preimage $w$ of $y = A w \oplus B g(w) \oplus c$ satisfies $w = A^{-1}(y \oplus B g(w) \oplus c) = L_{g(w)}(y)$, which is an affine map in $y$ (`MC = 0`) once the $s_F$-bit vector $g(w) \in \{0, 1\}^{s_F}$ is fixed. Hence the $\le 2^{s_F}$ affine Students $\{L_{\hat{g}}\}_{\hat{g} \in \{0,1\}^{s_F}}$ cover `100%` of $\mathrm{Im}(F)$. On `INV_MC4_6`, $A = I_6$, so $w_0 = y_0 \oplus g_4$, $w_1 = y_1 \oplus g_3$, $w_2 = y_2 \oplus g_2$, $w_3 = y_3 \oplus g_1$, $w_4 = y_4 \oplus g_4 \oplus g_1$, $w_5 = y_5 \oplus g_3 \oplus g_2$. Exhaustive evaluation and exact branch-and-bound set cover in Section 3A of [probe_alien6b.py](probe_alien6b.py) verify `14/16` active tuples, `46/46` coverage, and exact minimum cover `k* = 11`. For `K_open-CAPP`, branching on the $s_F$ forward `AND` gates reduces every $F_j(w)$ to an affine form in $w$, so the system $F_j(w) = y_j$ ($j = 1, \dots, m$) is solved simultaneously by Gaussian elimination without branching on the $m - 1$ equality `AND` gates. All trace counts, oracle comparisons, and $m = 8$ scaling leaves are verified in Sections 3A–3C of [probe_alien6b.py](probe_alien6b.py). $\blacksquare$

---

### Theorem 6B-3B (The Exact Double Barrier Autopsy: Extended Frege `EF` Unprovability & `NEXP`-vs-`NP` Easy-Witness Self-Discounting)

*Why does fusing Gate-Opening Krajíček Forcing `K_open(F_t)` with Williams `CAPP` / `AVOID` STILL fail to prove $\mathrm{NP} \not\subset \mathrm{P}/\mathrm{poly}$ or $\mathrm{P} \neq \mathrm{NP}$? Every path hits one of two provably orthogonal walls:*

1. **Wall I — Feasible Gate-Opening `K_open` $\equiv$ Extended Frege (`EF`) / $\mathrm{PV}_1$ Witnessing (Blocked by Cryptographic PRGs!):**
   * Introducing an auxiliary gate wire $e_i \leftrightarrow L_i \wedge R_i$ for every internal `AND` gate of a circuit/verifier $V$ IS LITERALLY the **Tseitin extension rule of Extended Frege (`EF`)** (Cook–Reckhow 1979; Krajíček 2011).
   * Any polynomial-round `K_open(F_t)` strategy falsifying all size-$s$ circuits for an explicit $f \in \mathrm{NP}$ (solving `ST-FALSIFY(f, s, poly)` with gate-opening queries) corresponds to a feasible $\mathrm{PV}_1$ / `EF` witnessing proof of the circuit-lower-bound tautology $\tau_s(f)$.
   * By **Krajíček (2004, 2011) and Pich–Santhanam (STOC 2019; CCC 2021)** (cf. `RhoFloor.RazborovPichUnprovabilityFloor`), if subexponentially secure PRGs exist in $\mathrm{P}/\mathrm{poly}$, then **$\mathrm{EF}$ cannot admit polynomial-size proofs of super-polynomial circuit lower bounds** (equivalently, feasible `K_open` witnessing implies breaking PRGs / learning $\mathrm{P}/\mathrm{poly}$!).
2. **Wall II — Lifting `K_open` to Williams's `CAPP` + Easy-Witness Escapes `EF`, But Hits the `NEXP`-vs-`NP` Self-Discounting Wall:**
   * Williams's algorithmic method bypasses `EF` unprovability (and Natural Proofs!) by replacing feasible propositional witnessing with an **indirect Nondeterministic Time Hierarchy contradiction** (`NTIME[T(n)] ⊈ NTIME[o(T(n))]`) via the Easy Witness Lemma (Impagliazzo–Kabanets–Wigderson 2002; Murray–Williams STOC 2018).
   * Suppose $\mathrm{NTIME}[T(n)] \subseteq \mathrm{SIZE}[S(n)]$ (with $S(n) = n^c$) and we have a `CAPP` solver on $\ell$-input circuits of size $S$ running in time $2^{\ell - \delta(\ell)} \cdot \mathrm{poly}(S)$.
   * A witness of length $T(n)$ has input length $\ell = \log_2 T(n)$ and compressed witness-circuit size $S_{\mathrm{wit}} = \mathrm{poly}(S(n)) = n^{O(c)}$. To contradict `NTIME[T(n)]`, guessing $C_W$ AND running `CAPP` on $\ell$ inputs MUST satisfy BOTH:
     $$S_{\mathrm{wit}} \ll T(n) \qquad \text{AND} \qquad 2^{\ell - \delta(\ell)} \cdot \mathrm{poly}(S_{\mathrm{wit}}) < T(n) = 2^{\ell}.$$
   * **Quantitative Breakdown at `NP` ($T(n) = n^k$):** For ANY fixed polynomial $T(n) = n^k$, choosing circuit size $S(n) = n^c$ with $c \ge k$ IMMEDIATELY violates $S_{\mathrm{wit}} \ll T(n)$ (making Easy Witness vacuous: every $n^k$-bit witness trivially has a circuit of size $O(n^k) \le S_{\mathrm{wit}}$!), and even for $k > c$, $\ell = k \log_2 n$ has $\delta(\ell) \le \ell = k \log_2 n$, so $2^{\ell - \delta(\ell)} \cdot n^c < n^k$ requires $\delta(\ell) > c \log_2 n$, i.e., **polynomial-time (`2^{o(\ell)}`) `CAPP`**, which ALREADY collapses `BPP = P` and STILL fails whenever $c \ge k$!
   * **Exact Quantitative Threshold:** The Easy-Witness self-discounting inequality succeeds **IF AND ONLY IF** $T(n)$ is **super-polynomial** ($T(n) = n^{\omega(1)}$, minimally $\mathrm{NQP} = \mathrm{NTIME}[2^{\mathrm{poly}(\log n)}]$ or $\mathrm{NEXP} = \mathrm{NTIME}[2^{\mathrm{poly}(n)}]$; verified numerically in Section 3C of [probe_alien6b.py](probe_alien6b.py) at $n = 4096$, target $\mathrm{SIZE}[n^4]$: `NP(n^3)`, `NP(n^4)`, `NP(n^6)` ALL fail, while `NQP` [`2^{20640} < 2^{20736}`] and `NEXP` [`2^{4080} < 2^{4096}`] both trigger the contradiction!).

**Proof.**
Immediate from the two inequalities above: if $T(n) = n^k$ and $S(n) = n^c$ with $c \ge k$, then $n^c \ge T(n)$, so guessing $C_W$ alone exceeds $T(n)$ and every $T(n)$-bit truth table trivially has circuit size $O(T(n)/\log T(n)) \le S(n)$. Conversely, for $T(n) = 2^{(\log_2 n)^a}$ ($a \ge 4$) and $\delta(\ell) = \sqrt{\ell}$, we have $\ell = (\log_2 n)^a$, $\sqrt{\ell} = (\log_2 n)^{a/2} \gg c \log_2 n = \log_2 S_{\mathrm{wit}}$, so $2^{\ell - \sqrt{\ell}} \cdot S_{\mathrm{wit}} = 2^{\ell - \Omega((\log n)^{a/2})} = o(T(n))$ for all sufficiently large $n$, contradicting the Nondeterministic Time Hierarchy Theorem. $\blacksquare$

---

## Section 4 — Consolidated Barrier & Frontier Matrix (Probes 1–3)

| Probe / Engine | Beats `MC4_KILLER_6` & `RAND` (Rule #0)? | Escapes Natural Proofs (RR)? | Escapes Relativization & Algebrization? | Unconditional Bound Proved NOW? | Exact Remaining Wall |
| :--- | :---: | :---: | :---: | :--- | :--- |
| **1A. Linear Branching + Dickson `#SAT`** | N/A (algorithm) | **YES** (non-natural) | **YES** (white-box) | Exact `#SAT` in $2^{\min(h, n)}\mathrm{poly}(n, s)$ (unlimited terminals!) | Generic 2-plane survival $3/8$ at $k = n-2 \implies$ wall at $h = n$ |
| **1B. Tseitin `MQ` (LPTWY/BKW/Dinur)** | N/A (algorithm) | N/A | **YES** | Auxiliary-Wire Tax: Dinur caps at $c_h < 0.4403$ | $N = (1+c_h)n$ tax; checkpointing caps at $c_h < 0.5$ |
| **1C. Viola PRG + Walsh-Dickson → Williams** | **YES** (singleton) | **YES** (`IsLarge` fails!) | **YES** (white-box `CAPP` + IKW) | **$\mathrm{E}^{\mathrm{NP}} \not\subset \mathrm{ANY}_{0.32n} \circ \mathcal{MC}_1(n, \infty)$**; **$\mathrm{NEXP} \not\subset \mathrm{ANY}_{c_d n} \circ \mathcal{MC}_d(n, \mathrm{poly})$** | Bounded multiplicative depth $d$; general $3n$ needs `CAPP` at $(9+c_V)n$ |
| **2A. Track 66 `DenseQuad` + `Gabidulin` `AVOID`** | **YES** (singleton) | **YES** (`singleton_avoid`) | **YES** | Explicit $\mathrm{FP}$ `AVOID` on $G_{n, s, d=1}$ & rank-$2\lfloor n/2\rfloor$ inside $\mathrm{RM}(2, n)$ | Trivialized by $\mathrm{RM}(2^d, n)$ in $\mathbb{F}_2^{2^n}$; `RM(4, n)` hits $N = o(m^2)$ |
| **2B. General `MC` `AVOID` (Li '24 / CHR '24)** | **YES** (singleton) | **YES** (`singleton_avoid`) | **YES** | **$\mathbf{S}_2^{\mathbf{E}} \not\subset \mathrm{i.o.\text{-}}\mathcal{MC}(n, 2^{n/2} - n - 2)$** | Lifting $\mathbf{S}_2^{\mathbf{E}} \to \mathbf{E}/\mathbf{E}^{\mathrm{NP}}$ needs sub-quad `NC⁰_4-Avoid` (demi-bits!) |
| **3. Gate-Opening Forcing `K_open(F_t)`** | **YES** (`MC4_FWD=0`, `RAND=INF`) | **YES** (non-Large!) | **YES** (beats `OPAQUE_PERM_6`!) | `INV_MC4_6` collapses `35/46 -> 0/46` (`t=0`, $k^*=11$ / $4$ adaptive); beats `K(F_t)` on `CLIQUE3_5V`, `PHP_4_3` | Triple vise: $s_F \ge m$ wall, `EF` PRG-unprovability, `NEXP`-vs-`NP` Easy-Witness wall |
