# Track 57 (`Neon Explorer #15` — Three-Axis Convergence: Leap C) — Complete Mathematical Proofs, Falsifications, & Atomic Frontier Gaps

- **Role & Stage:** Neon Explorer #15 (Track 57 Stage 1 Conceptual Explorer in `Neon Explorer -> Astra Formalizer -> Astra Referee`)
- **Branch:** `track57/neon-leapC-whitebox-avoid-beyond-log2` (Stage 1 pure mathematics + deterministic Python falsification on Core 2; zero `.lean` edits, zero `lake`/`lean` builds)
- **Companion Files:**
  - `SKETCH.md` — Master Truth Inventory, bottleneck diagnosis, and copy-paste-ready **Stage 2 Astra Lean 4 Formalization Spec** (`< 1,200` LOC total)
  - `probe_track57.py` — Deterministic Core-2 verification & falsification suite (`taskset -c 2 python3 -W error -B probe_track57.py`, exit `0`, `5.80s`, zero warnings)

> **Strict Tagging Convention:**
> - **`[PROVED / VERIFIED IN PYTHON]`** — Complete zero-gap proof ready for Stage 2 Astra formalization in pure Mathlib4, cross-checked by deterministic assertions in `probe_track57.py`.
> - **`[FALSIFIED — COUNTEREXAMPLE]`** — Definitively killed by an explicit analytical proof and finite witness reproduced in `probe_track57.py`.
> - **`[OPEN WISH LEMMA]`** — Exact atomic open frontier surviving every ceiling and counterexample filter.

---

## Part I — Front C1: Breaking Explicit `𝔽₂` Matrix Rigidity Beyond `Ω(log² N)` & Exact Universal Ceilings of Alman's `T T*` Engine

### 1.1 Exact Diagnosis: Two Distinct Bottlenecks Behind Track 52's `Ω(log² N)` Wall

Track 52 (`T52.A1`–`T52.A6`) and Alman (`arXiv:2608.06592`) prove constant-fraction matrix rigidity at rank `r = Ω(log² N)` on $F^{(3)}_m = \mathrm{DFT}_{\mathbb{F}_3^m}$ over $\mathbb{F}_4 \to \mathbb{F}_2$ (and $H_n$ over $\mathbb{F}_3$). Careful inspection reveals **TWO** completely separate ceilings — one **specific to abelian DFTs** and one **universal to all linear-probe `T T*` Lemma 2 arguments**:

1. **The Abelian-Subspace Ceiling (Specific to $F^{(3)}_m$ / $H_n$):**
   In $F^{(3)}_m$, $k$ linearly independent column probes span an $\mathbb{F}_3$-subspace $U_\alpha \le \mathbb{F}_3^m$ of dimension $k$, and the intersection tail $\Pr(\dim(U_\alpha \cap U_\beta) \ge t) \le 3^{-(m - 2k)t}$ requires $g = m - 2k \ge 1$, capping $k < m/2 = (\log_3 N)/2$ **EVEN WHEN the error fraction $\delta \to 0$** (e.g., $\delta = N^{-\varepsilon}$)! Consequently, $F^{(3)}_m$ can NEVER surpass $r = O(\log^2 N)$ inside Alman's engine, even at sub-constant sparsity $s = N^{2 - \varepsilon}$.
2. **The Universal Welch + Collision Ceiling (Matrix-Independent, Distribution-Independent, & Nonlinear-Kernel-Independent!):**
   `AlmanSuperlogRigidityFloor.lean` (`alman_lemma2_ksparse_quadratic_ceiling`) proved that **uniform $k$-sparse** probes ($|\Omega| \le S^k$, $b \le e^{-\gamma k}$) inside Lemma 2 cap at $r = O((\log^2 N) / \delta)$. Below, we first upgrade this ceiling to **EVERY** probe distribution $\mu$ on $\mathbb{F}_q^N$ (`T57.A1`) AND **EVERY** shift-invariant nonlinear encoding $\Phi : \mathbb{F}_2^N \to \mathbb{C}^D$ of **ANY** dimension $D \le 2^N$ (`T57.A2`), sealing the constant-fraction $\delta = \Omega(1)$ `T T*` wall completely — and THEN we exploit the exact gap between bottleneck (1) and bottleneck (2) to prove our headline positive breakthrough **`T57.A3`**: explicit **`Ω((p² / r) log² p)`** `𝔽₂` rigidity across the entire polynomial-rank spectrum $r \in [\Theta(\log^2 p),\, p^{1/2 - \varepsilon}]$, beating Friedman (1993) / Shokrollahi–Spielman–Stemann (1997) / Justesen (`Track 50 T1/T3`) by a full **`log N`** factor!

---

### 1.2 Theorem `T57.A1` (Universal Arbitrary-Distribution Linear-Probe `T T*` Ceiling) `[PROVED / VERIFIED IN PYTHON]`

**Statement.**
Let $A \in \mathbb{F}_q^{N \times N}$ be **ANY** matrix ($N \ge 2$, prime power $q \ge 2$), let $\mu$ be **ANY** probability distribution on column probes $a \in \mathbb{F}_q^N$ (uniform, non-uniform, dense, sparse, polynomial, or non-abelian), and let $p_a \in \mathbb{C}^N$ be unit vectors ($\|p_a\|_2 = 1$). Suppose Alman's Lemma 2 at even moment $s = 2t$ ($t \ge 1$) certifies an output-set lower bound
$$M_{\mathrm{cert}} \;:=\; \frac{b^{4t}}{\mathbb{E}_{a, a' \sim \mu}\!\left[|\langle p_a, p_{a'} \rangle|^{2t}\right]} \;>\; 1$$
using ANY correlation signal lower bound $b > 0$ that is sound against all $\delta$-sparse error matrices $\Delta$ ($|\Delta| \le \delta N^2$), hence satisfies the random-noise upper bound
$$b \;\le\; \sum_{a \in \mathbb{F}_q^N} \mu(a)\,(1 - c\delta)^{\mathrm{wt}(a)} \qquad \left(c := \frac{q}{q - 1},\;\; 0 < c\delta < 1\right). \tag{1.1}$$
Then unconditionally:
1. *(Weighted Welch Jaw)* $b > N^{-1/4}$.
2. *(Weight-Split Collision Jaw)* Setting $W := \left\lfloor \dfrac{\ln(2/b)}{c\delta} \right\rfloor < \dfrac{\ln(2 N^{1/4})}{c\delta}$, the light ball $S_W := \{a \in \mathbb{F}_q^N : \mathrm{wt}(a) \le W\}$ carries mass $\mu(S_W) \ge b/2$ and satisfies
   $$M_{\mathrm{cert}} \;\le\; 4 b^{4t - 2}\, |S_W| \;\le\; 4\,(q N)^W,$$
   hence
   $$\log_q M_{\mathrm{cert}} \;<\; \frac{(\ln N + 4 \ln 2)\,\log_q(q N)}{4 c \delta} + \log_q 4 \;=\; O\!\left(\frac{\log^2 N}{\delta}\right).$$

**Proof (5 Lines).**
1. *(Weighted Welch Bound):* Define the $N \times N$ positive semidefinite Gram operator $G_\mu := \sum_a \mu(a)\, p_a p_a^* \in \mathbb{C}^{N \times N}$. Then $\operatorname{Tr}(G_\mu) = \sum_a \mu(a) \|p_a\|_2^2 = 1$ and $\operatorname{Tr}(G_\mu^2) = \sum_{a, a'} \mu(a)\mu(a') |\langle p_a, p_{a'} \rangle|^2$. By Cauchy–Schwarz on the $N$ real eigenvalues $\lambda_1, \dots, \lambda_N$ of $G_\mu$,
   $$\mathbb{E}_{a, a' \sim \mu}\!\left[|\langle p_a, p_{a'} \rangle|^2\right] \;=\; \sum_{i=1}^N \lambda_i^2 \;\ge\; \frac{1}{N}\left(\sum_{i=1}^N \lambda_i\right)^2 \;=\; \frac{1}{N}.$$
   By Jensen for $x \mapsto x^t$ ($t \ge 1$), $\mathbb{E}[|\langle p_a, p_{a'} \rangle|^{2t}] \ge (\mathbb{E}[|\langle p_a, p_{a'} \rangle|^2])^t \ge N^{-t}$. Hence $M_{\mathrm{cert}} > 1 \implies b^{4t} > N^{-t} \implies b > N^{-1/4}$.
2. *(Weight-Split Tail):* For every $a \notin S_W$, $\mathrm{wt}(a) \ge W + 1 > \frac{\ln(2/b)}{c\delta}$, so $(1 - c\delta)^{\mathrm{wt}(a)} \le e^{-c\delta(W + 1)} < b/2$. Splitting (1.1) on $S_W$ vs. $S_W^c$:
   $$b \;\le\; \mu(S_W) \cdot 1 + (1 - \mu(S_W)) \cdot \frac{b}{2} \;\le\; \mu(S_W) + \frac{b}{2} \quad\Longrightarrow\quad \mu(S_W) \ge \frac{b}{2}.$$
3. *(Weighted Diagonal Collision):* Dropping off-diagonal terms $a' \ne a$ and applying Cauchy–Schwarz over $a \in S_W$:
   $$\mathbb{E}_{a, a' \sim \mu}\!\left[|\langle p_a, p_{a'} \rangle|^{2t}\right] \;\ge\; \sum_{a \in S_W} \mu(a)^2 \cdot 1^{2t} \;\ge\; \frac{\mu(S_W)^2}{|S_W|} \;\ge\; \frac{b^2}{4 |S_W|}.$$
4. *(Conclusion):* Since $b \le 1$ and $4t - 2 \ge 2$, $M_{\mathrm{cert}} \le b^{4t} / (b^2 / (4 |S_W|)) = 4 b^{4t - 2} |S_W| \le 4 |S_W|$. Since $|S_W| = \sum_{j=0}^W \binom{N}{j}(q - 1)^j \le (q N)^W$ and $W < \frac{\ln(2 N^{1/4})}{c\delta}$, taking $\log_q$ yields the exact bound. Verified in `probe_track57.py [A1]` on a mixed-weight non-uniform probe distribution over $L_{23}$. $\blacksquare$

---

### 1.3 Theorem `T57.A2` (Universal Shift-Invariant Nonlinear Kernel Welch–Collision Ceiling) `[PROVED / VERIFIED IN PYTHON]`

**Motivation.** To evade `T57.A1`, a natural conceptual leap is to keep $M = 2^r$ (a single probe $L a \in \mathrm{im}(L)$) while replacing the $N$-dimensional phase vector $\mathrm{enc}(v) \in \mathbb{C}^N$ by an arbitrarily **nonlinear, high-dimensional embedding** $\Phi : \mathbb{F}_2^N \to S^{D-1}(\mathbb{C})$ (with $D$ as large as $2^N$, e.g., $B$-tuple Hamming kernels $K(v, v') = (1 - d_H(v, v')/N)^B$, local $B$-coordinate match indicators $\binom{N}{B}^{-1}\sum_{|S|=B}\mathbf{1}[v|_S = v'|_S]$, tensor powers, or exponential kernels $e^{-\lambda d_H(v, v')}$), hoping ambient dimension $D \gg N$ breaks Welch's $1/N$ jaw! We prove in **6 lines** that this fails completely for EVERY shift-invariant positive-definite kernel on $\mathbb{F}_2^N$!

**Statement.**
Let $N \ge 4$, and let $K : \mathbb{F}_2^N \times \mathbb{F}_2^N \to \mathbb{R}$ be **ANY** shift-invariant unit-norm positive-definite kernel ($K(v, v') = f(v + v') = \langle \Phi(v), \Phi(v') \rangle_{\mathbb{C}^D}$ for ANY Hilbert space $\mathbb{C}^D$ of ANY dimension $D$, with $f(0) = 1$). Let $\mu$ be ANY distribution on $k$-sparse probes $a \in \mathbb{F}_2^N$, and let $p_a := A a \in \mathbb{F}_2^N$. Against i.i.d. $\delta$-sparse noise ($e_x \sim \mathrm{Ber}(\frac{1 - \eta}{2})$ independently per row with $\eta := (1 - 2\delta)^k \in [0, 1]$), the expected signal is $b_K := \mathbb{E}_e[f(e)]$.
**If $\eta \le \dfrac{1}{2\sqrt{N}}$** (i.e., $k \ge \dfrac{\ln(4 N)}{4 \delta}$), then for EVERY even moment $s = 2t$ ($t \ge 1$):
$$b_K^{4t} \;\le\; \mathbb{E}_{a, a' \sim \mu}\!\left[|K(p_a, p_{a'})|^{2t}\right] \quad\Longrightarrow\quad M_{\mathrm{cert}} \;\le\; 1 \text{ (completely trivial!)}.$$
Consequently, **EVERY shift-invariant nonlinear encoding $\Phi : \mathbb{F}_2^N \to \mathbb{C}^D$ (of ANY dimension $D$ up to $2^N$) STILL forces $k < \dfrac{\ln(4 N)}{4 \delta}$ and $\log_2 M_{\mathrm{cert}} = O\!\left(\dfrac{\log^2 N}{\delta}\right)$!**

**Proof (6 Lines — Pure Walsh–Fourier Algebra).**
1. *(Bochner / Nonnegative Walsh Spectrum):* Expand $f(u) = \sum_{S \subseteq [N]} w_S \chi_S(u)$ in the Walsh–Fourier basis $\chi_S(u) := (-1)^{\sum_{i \in S} u_i}$. Then $w_S = 2^{-N}\sum_u f(u)\chi_S(u) = 2^{-2N}\sum_{v, v'} \langle \Phi(v), \Phi(v') \rangle \chi_S(v)\chi_S(v') = \bigl\|2^{-N}\sum_v \chi_S(v)\Phi(v)\bigr\|_2^2 \ge 0$, and $\sum_{S \subseteq [N]} w_S = f(0) = 1$. Set $w_j := \sum_{|S| = j} w_S \ge 0$ ($\sum_{j=0}^N w_j = 1$).
2. *(2-Line Diagonal-Drop Welch Lower Bound):* Expanding $K(p_a, p_{a'})^2 = f(p_a + p_{a'})^2$ and swapping expectations over independent $a, a' \sim \mu$:
   $$\mathbb{E}_{a, a' \sim \mu}\!\left[f(p_a + p_{a'})^2\right] \;=\; \sum_{S, T \subseteq [N]} w_S w_T \Bigl(\mathbb{E}_{a \sim \mu}[\chi_{S \triangle T}(p_a)]\Bigr)^2 \;\ge\; \sum_{S \subseteq [N]} w_S^2 \cdot \Bigl(\mathbb{E}_{a \sim \mu}[1]\Bigr)^2 \;=\; \sum_{S \subseteq [N]} w_S^2.$$
   By Cauchy–Schwarz on each level $j = |S|$ (cardinality $\binom{N}{j}$):
   $$\mathbb{E}_{a, a'}\!\left[f(p_a + p_{a'})^2\right] \;\ge\; \sum_{j=0}^N \frac{w_j^2}{\binom{N}{j}} \;=\; w_0^2 + \sum_{j=1}^N \frac{w_j^2}{\binom{N}{j}}. \tag{1.2}$$
3. *(Exact Signal & Geometric-Series Cauchy–Schwarz):* Since $e_x$ are independent with $\mathbb{E}[\chi_S(e)] = \eta^{|S|}$,
   $$b_K \;=\; \sum_{S \subseteq [N]} w_S \eta^{|S|} \;=\; w_0 + u, \qquad u \;:=\; \sum_{j=1}^N w_j \eta^j \;\le\; (1 - w_0)\eta.$$
   Set $R := \sum_{j=1}^N \binom{N}{j} \eta^{2j} = (1 + \eta^2)^N - 1$. By Cauchy–Schwarz over $j = 1, \dots, N$:
   $$u^2 \;=\; \left(\sum_{j=1}^N \frac{w_j}{\sqrt{\binom{N}{j}}} \cdot \sqrt{\binom{N}{j}} \eta^j\right)^2 \;\le\; \left(\sum_{j=1}^N \frac{w_j^2}{\binom{N}{j}}\right) R \quad\Longrightarrow\quad \mathbb{E}[f(p_a + p_{a'})^2] \;\ge\; w_0^2 + \frac{u^2}{R}. \tag{1.3}$$
4. *(2-Case Sharp Algebraic Kill):* When $N \ge 4$ and $\eta \le \frac{1}{2\sqrt{N}}$, we have $\eta \le \frac{1}{4}$ and $N \eta^2 \le \frac{1}{4}$, so $R = (1 + \eta^2)^N - 1 \le e^{N\eta^2} - 1 \le e^{1/4} - 1 < 1$. We prove $(w_0 + u)^4 \le w_0^2 + u^2 / R$ for ALL $w_0 \in [0, 1]$ and $0 \le u \le (1 - w_0)\eta \le (1 - w_0)/4$:
   - **Case 1 ($w_0 \ge 1/9$):** Let $y := 1 - w_0 \in [0, 8/9]$. Then $w_0 + u \le 1 - y + y/4 = 1 - \frac{3}{4} y$, so
     $$(w_0 + u)^2 \;\le\; 1 - \frac{3}{2} y + \frac{9}{16} y^2 \;=\; (1 - y) - \frac{y(8 - 9y)}{16} \;\le\; 1 - y \;=\; w_0,$$
     whence $(w_0 + u)^4 \le w_0^2 \le w_0^2 + u^2 / R$.
   - **Case 2 ($w_0 < 1/9$):** Then $w_0 + u < \frac{1}{9} + \frac{1}{4} = \frac{13}{36}$. Since $R < 1$, $(1 + R)(w_0 + u)^2 < 2 \cdot \frac{169}{1296} = \frac{338}{1296} < 1$. By Cauchy–Schwarz $(w_0 + u)^2 = \bigl(w_0 \cdot 1 + \frac{u}{\sqrt{R}}\cdot\sqrt{R}\bigr)^2 \le (1 + R)(w_0^2 + u^2 / R)$, so
     $$(w_0 + u)^4 \;=\; (w_0 + u)^2 (w_0 + u)^2 \;\le\; (1 + R)(w_0 + u)^2 \left(w_0^2 + \frac{u^2}{R}\right) \;<\; w_0^2 + \frac{u^2}{R}.$$
5. Raising $b_K^4 = (w_0 + u)^4 \le \mathbb{E}[f(p_a + p_{a'})^2]$ to the $t$-th power and applying Jensen yields $b_K^{4t} \le \mathbb{E}[f(p_a + p_{a'})^{2t}]$, forcing $M_{\mathrm{cert}} \le 1$. Verified on $L_{23}$ for $B = 1, 2, 3$ Hamming kernels and across a $1001 \times 101$ grid in `probe_track57.py [A2]`. $\blacksquare$

---

### 1.4 Theorem `T57.A3` (HEADLINE FRONT C1 BREAKTHROUGH — Explicit Polynomial-Rank Weil–Alman `𝔽₂` Rigidity `Ω_M((p² / r) log² p)` up to `r = p^{1/2 - ε}`, Beating Friedman–SSS–Justesen by a Full `log N` Factor!) `[PROVED / VERIFIED IN PYTHON]`

**The Breakthrough Insight:** While `T57.A1` and `T57.A2` prove that no linear-probe `T T*` argument can beat $r \cdot s = O(N^2 \log^2 N)$, `F^{(3)}_m` (Track 52) and `H_n` (Alman) only reach $r = O(\log^2 N)$ at constant $\delta$ and **die completely** past $r > O(\log^2 N)$ because of their abelian-subspace dimension cap $k \le (\log N)/2$. In stark contrast, the Legendre–Hankel matrix $L_p[x, y] = \mathbf{1}[\chi_2(x + y) = -1]$ and circulant binary polynomial-multiplication matrix $T_p[x, y] = \mathbf{1}[\chi_2(x - y) = -1]$ (already formalized in `RhoFloor/AlmanSuperlogRigidityFloor.lean`!) have **NO abelian-subspace cap** — Weil's character-sum bound $2k / \sqrt{p}$ holds all the way up to $k = p^{1/2 - \varepsilon}$! Tuning $t = M k$ ($M \ge 2$) and sub-constant $\delta = B / (128 M k)$ **saturates the exact Welch–Collision ceiling $r \cdot s = \Theta(N^2 \log^2 N)$ across the ENTIRE polynomial-rank spectrum $r \in [\Theta_M(\log^2 p),\, p^{1/2 - \varepsilon}]$**, strictly beating the 33-year-old Friedman (1993) / Shokrollahi–Spielman–Stemann (1997) / Justesen (`Track 50 T1/T3`) bound $\Omega((N^2 / r)\log(N / r))$ by a full **$\log N$** factor!

**Statement (Pure-`ℕ` Dyadic Exponent Form — Zero `rpow`, Zero `Real.log`!).**
Let $M \ge 2$ and $B \ge 64 M$ be integers, and let $p \ge 2^B$ be an odd prime. Set
$$B_k \;:=\; \left\lfloor \frac{B(M - 1)}{2 M - 1} \right\rfloor - 3.$$
Then for **EVERY** even integer $k$ satisfying
$$B \;\le\; 16 M k \qquad \text{and} \qquad k \;\le\; 2^{B_k},$$
setting $r := \lfloor k B / 16 \rfloor$ and $\delta := \dfrac{B}{128 M k} \in (0, 1/4]$, the explicit $p \times p$ binary Legendre–Hankel matrix $L_p$ and circulant matrix $T_p$ satisfy:
$$\mathcal{R}^{\mathbb{F}_2}_{L_p}(r) \;=\; \mathcal{R}^{\mathbb{F}_2}_{T_p}(r) \;>\; \delta \cdot p^2 \;>\; \frac{B^2}{2100 M} \cdot \frac{p^2}{r} \;=\; \Omega_M\!\left(\frac{p^2}{r} \log^2 p\right). \tag{1.4}$$
In particular:
- As $k$ sweeps from $\lceil B / (16 M) \rceil$ up to $2^{B_k}$, the rank $r$ sweeps across the **ENTIRE** polynomial-rank interval
  $$\frac{B^2}{256 M} \;\le\; r \;\le\; \frac{B}{128} \cdot 2^{\lfloor B(M-1)/(2M-1) \rfloor} \quad \left(\text{from } \Theta_M(\log^2 p) \text{ to } \Omega_M\!\left(p^{\frac{M - 1}{2 M - 1}} \log p\right)\right),$$
  covering every fixed exponent $\alpha < 1/2$ via $M = \lceil 1 / (1 - 2\alpha) \rceil$!
- At $r = \log^3 p$ (where Track 52 gives $0$ and Friedman/SSS/Justesen gives $\Omega(p^2 / \log^2 p)$), `T57.A3` gives **$\Omega(p^2 / \log p)$**.
- At $r = p^{1/4}$ ($M = 2$, where Friedman/SSS/Justesen gives $\Omega(p^{7/4} \log p)$), `T57.A3` gives **$\Omega(p^{7/4} \log^2 p)$**!
- *(Degree-$d$ & Subspace Generalization):* For ANY degree-$d$ family of distinct monic irreducible polynomials $P_y \in \mathbb{F}_p[X]$ (e.g., `secp256k1` / `P-521` Weierstrass cubics $d = 3$, or ANY nonzero matrix $M_C \in W_D$ of `T57.B3a` with $d = D$), replacing $k \le 2^{B_k}$ by $d \cdot k \le 2^{B_k}$ yields the identical $\Omega_M((p^2 / r)\log^2 p)$ lower bound!

**Proof (15 Lines — Direct Plug Into `AlmanSuperlogRigidityFloor.f2_weil_overlap_rigidity_master`!).**
Apply `f2_weil_overlap_rigidity_master` (`AlmanSuperlogRigidityFloor.lean:3232`) with $A = L_p$, $\varepsilon = 2k / \sqrt{p}$, $s = 2 M k$ ($t = M k$), $\delta = B / (128 M k)$, and $r = \lfloor k B / 16 \rfloor$. Set the integer exponent $E_{\mathrm{sig}} := 2(\lfloor B / (32 M) \rfloor + 1) \in \mathbb{N}$ (note $E_{\mathrm{sig}} \le B / (16 M) + 2$).
1. *(Weil Overlap & `hsmall`):* Since $B_k \le \frac{B(M - 1)}{2 M - 1} - 3$, we have
   $$2 B_k + 2 \;\le\; \frac{2 B(M - 1)}{2 M - 1} - 4 \;=\; B - \frac{B}{2 M - 1} - 4 \;<\; B,$$
   so $(2 k)^2 \le 2^{2 B_k + 2} < 2^B \le p$, satisfying `hsmall` of `polyLegendreMatrix_overlap_le` (`AlmanSuperlogRigidityFloor.lean:3969`) and yielding $|\langle p_{S_1}, p_{S_2} \rangle| \le 2k / \sqrt{p} = \varepsilon$.
2. *(Pure-`ℕ` Signal Lower Bound $(1 - 2\delta)^k \ge 2^{-E_{\mathrm{sig}}}$ — Zero `rpow`, Zero `Real.log`!):* Since $B \le 16 M k$, $x := 2\delta = \frac{B}{64 M k} \le \frac{1}{4} < \frac{1}{2}$. Hence
   $$\frac{1}{1 - x} \;=\; 1 + \frac{x}{1 - x} \;\le\; 1 + 2 x \;\le\; \exp(2 x)$$
   (using `Real.add_one_le_exp`). Raising to the $k$-th power and using $2 x k = 4\delta k = \frac{B}{32 M} \le \lfloor B / (32 M) \rfloor + 1$ together with $e < 4 = 2^2$ (`Real.exp_one_lt_d9`):
   $$(1 - 2\delta)^{-k} \;\le\; \exp(4\delta k) \;\le\; \exp\!\bigl(\lfloor B / (32 M) \rfloor + 1\bigr) \;=\; e^{\lfloor B/(32M) \rfloor + 1} \;<\; 4^{\lfloor B/(32M) \rfloor + 1} \;=\; 2^{E_{\mathrm{sig}}},$$
   i.e., $(1 - 2\delta)^k > 2^{-E_{\mathrm{sig}}}$.
3. *(Condition `hcond`: $k(k - 1) < p (1 - 2\delta)^k$):* Since $k(k - 1) < k^2 \le 2^{2 B_k}$ and $p (1 - 2\delta)^k > 2^{B - E_{\mathrm{sig}}}$, it suffices to check $2 B_k + E_{\mathrm{sig}} \le B$. Indeed:
   $$2 B_k + E_{\mathrm{sig}} \;\le\; \left(B - \frac{B}{2 M - 1} - 6\right) + \left(\frac{B}{16 M} + 2\right) \;=\; B - B \cdot \frac{14 M + 1}{16 M (2 M - 1)} - 4 \;<\; B.$$
4. *(Tail Dominance $\varepsilon^{2 M k} \le \binom{p}{k}^{-1}$):* For all $1 \le k \le p$, $\binom{p}{k} = \prod_{j=0}^{k-1}\frac{p - j}{k - j} \ge (p / k)^k$ (since $(p - j) k \ge p(k - j)$), so $\binom{p}{k}^{-1} \le (k / p)^k$. Meanwhile $\varepsilon^{2 M k} = (4 k^2 / p)^{M k} \le (k / p)^k \iff 4^M k^{2 M - 1} \le p^{M - 1}$. Taking base-2 exponents:
   $$2 M + (2 M - 1) B_k \;\le\; 2 M + B(M - 1) - 3(2 M - 1) \;=\; B(M - 1) - (4 M - 3) \;<\; B(M - 1),$$
   so $4^M k^{2 M - 1} \le 2^{2 M + (2 M - 1) B_k} < 2^{B(M - 1)} \le p^{M - 1}$.
5. *(Condition `hfinal`):* By (4), $\binom{p}{k}^{-1} + \varepsilon^{2 M k} \le 2 (k / p)^k \le 2 \cdot 2^{-k(B - B_k)}$. By (2), $((1/2)(1 - 2\delta)^k)^{4 M k} \ge 2^{-4 M k - 4 M k E_{\mathrm{sig}}}$. Thus `hfinal` holds whenever the pure-`ℕ` inequality
   $$r + 1 + 4 M k + 4 M k E_{\mathrm{sig}} \;\le\; k(B - B_k)$$
   holds! Using $B - B_k = B - \lfloor B(M-1)/(2M-1) \rfloor + 3 \ge B/2 + 3$, $E_{\mathrm{sig}} \le B/(16 M) + 2$, and $B \ge 64 M \implies 12 M \le \frac{3}{16} B$:
   $$r + 1 + 4 M k + 4 M k E_{\mathrm{sig}} \;\le\; \frac{k B}{16} + 1 + 4 M k + \frac{k B}{4} + 8 M k \;\le\; \left(\frac{1}{16} + \frac{1}{4} + \frac{3}{16}\right) k B + 1 \;=\; \frac{k B}{2} + 1 \;\le\; \frac{k B}{2} + 3 k \;\le\; k(B - B_k).$$
6. *(Final Product Bound):* Since $B \ge 64 M \ge 128$ and $k \ge B / (16 M) \ge 4$, $k B \ge 512$, so $r = \lfloor k B / 16 \rfloor \ge \frac{k B - 15}{16} > \frac{k B}{16.4}$, whence $r \cdot \delta > \frac{k B}{16.4} \cdot \frac{B}{128 M k} = \frac{B^2}{2099.2 M} > \frac{B^2}{2100 M}$.
   Equality for $T_p$ follows from `circulantLegendreToeplitzF2_rigidity_eq`. Verified in exact `Fraction` arithmetic for $M \in \{2, 3, 4, 5, 10\}$ up to $B = 2560$ ($k \approx 2^{1212}$) in `probe_track57.py [A3]`. $\blacksquare$

---

### 1.5 Falsifications `N57.A1` & `N57.A2` (Higher-Degree `RM_3`, `𝔽₄` Kloosterman `L_1`-Blowup, Non-Abelian `SL_2`/`H_3`, & `PG(2, q)`) `[FALSIFIED — COUNTEREXAMPLE]`

1. **`N57.A1a` (Polynomial-Evaluation Collapse on $\mathbb{F}_{3^m}$ and Multivariate `RM_3(2, m)`):**
   Replacing linear $\langle x, y \rangle$ in $F^{(3)}_m$ by higher-degree polynomials $f(x, y)$ over $\mathbb{F}_{3^m}$ fails for structural algebraic reasons (verified on $\mathbb{F}_{27}$ in `probe_track57.py [NA]`):
   - $f(x, y) = \mathrm{Tr}((x + y)^d)$: for $d = 1, 3$ (Frobenius), $\mathrm{rk}_{\mathbb{F}_3} = 2$ and $\mathrm{rk}_{\mathbb{F}_2}(\Phi_2(\omega^f)) = \mathbf{2/54}$; for $d = 2, 4$, the cross-term $2xy$ or $x^3 y + x y^3$ is purely bilinear, so $\omega^{\mathrm{Tr}((x+y)^d)} = D_x \cdot F^{(3)}_3 \cdot D_y$ is **diagonally equivalent** to $F^{(3)}_3$ (zero new geometry!); for $d = 5, 7$, $\mathrm{rk}_{\mathbb{F}_3} = 8/27$ and $\mathrm{rk}_{\mathbb{F}_2}(\Phi_2(\omega^f))$ collapses to **$\mathbf{18/54}$** (because $(x + y)^5$ spans only 6 monomials in $x$, forcing $\mathrm{rk}_{\mathbb{F}_3} \le (d + 1)m$!).
   - Multivariate `RM_3(2, 3)`: linear-in-$y$ degree-2 forms collapse to $\mathrm{rk}_{\mathbb{F}_3} = 3/27$ ($\mathrm{rk}_{\mathbb{F}_2} = 34/54$); biquadratic $(x \cdot y)^2 + \text{skew}$ collapses to $\mathrm{rk}_{\mathbb{F}_3} = 9/27$ ($\mathrm{rk}_{\mathbb{F}_2} = 46/54$) with max $k = 2$ overlap $= 1.0000$.
2. **`N57.A1b` (The `𝔽₄` vs. `𝔽₂` DFT `L_1`-Norm Trap on Kloosterman $A_{\mathrm{Kl}}[x, y] = \omega^{\mathrm{Tr}((x+y)^{-1})}$):**
   - On $\mathbb{F}_{27}$, $A_{\mathrm{Kl}}$ is rank-deficient ($\mathrm{rk}_{\mathbb{F}_3} = 18/27$, $\mathrm{rk}_{\mathbb{F}_2}(\Phi_2(A_{\mathrm{Kl}})) = 34/54$).
   - **Deeper Universal Proof Obstruction:** Over $\mathbb{F}_4$, Track 52's 3-point DFT $\psi(\omega^v) = -\frac{1}{3} + \frac{2}{3}\zeta^v + \frac{2}{3}\zeta^{2v}$ has **$L_2$-norm $1$** (usable ONLY when the characters are **orthonormal**, as in $F^{(3)}_m$!) yet **$L_1$-norm $|-\frac{1}{3}| + \frac{2}{3} + \frac{2}{3} = \mathbf{\frac{5}{3} > 1}$**! Expanding a $k$-column inner product $\langle p_\alpha, p_\beta \rangle$ on any non-orthogonal Bombieri–Weil family over $\mathbb{F}_4$ via triangle inequality incurs an exponential $(5/3)^{2k} = (25/9)^k$ blowup (verified at $N = 27, k = 4$: $(25/9)^4 \cdot (8/\sqrt{27}) = \mathbf{91.66} \gg 1$!), capping $k = O(\log N)$ even for sub-constant $\delta$. By contrast, over $\mathbb{F}_2$, $(-1)^{L_p[x, y]} = \chi_2(x + y)$ is ALREADY a single multiplicative character (**$L_1$-norm $= 1$ exact!**), which is the exact algebraic reason `T57.A3` succeeds up to $k = p^{1/2 - \varepsilon}$!
3. **`N57.A2` (Non-Abelian Groups `SL_2(𝔽_p)` / `H_3(𝔽_p)` & Projective Incidence `PG(2, q)`):**
   - `PG(2, q)` point-line incidence has density $(q + 1)/(q^2 + q + 1) = O(N^{-1/2})$ (rank-$0$ rigidity $O(N^{3/2}) = o(N^2)$ — zero constant-fraction rigidity!), and for $q = 2^t$ suffers Hamada's exact rank collapse $\mathrm{rk}_{\mathbb{F}_2}(\mathrm{PG}(2, 2^t)) = 3^t + 1$ (verified on `PG(2, 4)`: $N = 21$, $\mathrm{rk}_{\mathbb{F}_2} = \mathbf{10}$, $\mathrm{nnz} = 105$).
   - Non-abelian Cayley subsets on $\mathrm{SL}_2(\mathbb{F}_p)$ ($|G| = p(p^2 - 1)$, $D_{\min} = (p - 1)/2 = \Theta(N^{1/3})$) have Gowers spectral bound $O(N / D_{\min}^{1/2}) = O(N^{5/6}) \gg \sqrt{N}$; finite $k = 2$ overlap benchmarks confirm $L_{23}$ ($\max = \mathbf{0.3913}$) strictly beats both $H_3(\mathbb{F}_3)$ ($\max = 0.7037$) and $\mathrm{SL}_2(\mathbb{F}_3)$ ($\max = 1.0000$, $\mathrm{rk} = 14/24$), while all non-abelian families obey `T57.A1`.
4. *(Note on List-Decodability of $D_r$ & `P^{NP}` Semi-Explicit Rigidity):* The set $D_r = \{L \in \mathbb{F}_2^{N \times N} : \mathrm{rk}(L) \le r\}$ has minimum Hamming distance $d_{\min}(D_r) = 1$, preventing direct code-distance list-decodability; its only global separation from $\mathbb{F}_2^{N \times N}$ is volume covering $|D_r + B_s| \le 2^{2Nr + H_2(\delta) N^2} \ll 2^{N^2}$ (giving `P^{NP}` / `E^{NP}` Valiant rigidity via `Blueprint 4`, versus explicit `P` bounds $r \cdot s = \Omega_M(N^2 \log^2 N)$ for $r \le N^{1/2 - \varepsilon}$ in `T57.A3` and $\Omega(N^2 \log(N/r))$ for $r \le N/4$ in `Track 50 T1/T3`).

---

## Part II — Front C2: True White-Box Non-Polynomial Structured `AVOID`

All algorithms below are **100% deterministic**, operate directly on the white-box polynomial/circuit description of $G$, use **ZERO polynomial annihilators $P(y)$** (completely bypassing `T53.C3a`'s $\deg(P) \ge r + s + 1$ wall and `T54.7`'s Natural-Proofs annihilator wall!), and use **ZERO real analysis or eigenvalues** (100% pure $\mathbb{F}_2$ linear algebra + exact `ℕ` arithmetic!).

---

### 2.1 Theorem `T57.B1` (Exact Zero-Annihilator White-Box Peeling for `NC⁰_2` at `N = m + 1` & General Dense `QuadPrinter` at `N = C(m, 2) + 1`) & Sharpness `N57.B3` `[PROVED / VERIFIED IN PYTHON]`

#### Theorem `T57.B1a` (`NC⁰_2-Avoid` at Exact Stretch $N = m + 1$, $O(m^3)$)
*For EVERY $m \ge 1$ and EVERY 2-local Boolean generator $G : \mathbb{F}_2^m \to \mathbb{F}_2^{m + 1}$ (`NC⁰_2`), the deterministic peeling algorithm finds $y^* \notin \mathrm{Range}(G)$ in $O(m^3)$ time.*

**Proof.** Maintain an invariant $N_{\mathrm{act}} > m_{\mathrm{free}}$ (number of remaining active outputs strictly exceeds number of unfixed variables).
1. Substitute all currently fixed variables into all active outputs. Every remaining output still depends on $\le 2$ free variables.
2. If any active output becomes constant $c$, set $y_i^* := c \oplus 1$ (and arbitrary bits elsewhere) — instant avoidance!
3. If any active output $g_i(x_a, x_b)$ is nonlinear (degree 2 on 2 distinct free variables), its 4-bit truth table has weight $1$ or $3$ (odd weight, since $x_a x_b$ has coefficient $1$). Setting $y_i^*$ to its **unique minority value** uniquely forces $(x_a, x_b) = (s_a, s_b) \in \mathbb{F}_2^2$, eliminating **2** free variables while consuming **1** output: $(m_{\mathrm{free}}, N_{\mathrm{act}}) \mapsto (m_{\mathrm{free}} - 2, N_{\mathrm{act}} - 1)$, so $N_{\mathrm{act}} - m_{\mathrm{free}}$ **strictly increases by $+1$**! Repeat.
4. Otherwise every active output is affine ($g_i(x) = \ell_i \cdot x + c_i$) with $N_{\mathrm{act}} > m_{\mathrm{free}}$. By rank-nullity, Gaussian elimination finds a nonempty subset $I$ of active outputs with $\sum_{i \in I} \ell_i = 0$, hence $\sum_{i \in I} g_i(x) \equiv \sum_{i \in I} c_i$ identically for all $x$ consistent with the fixed variables. Setting $y_i^*$ on $I$ so $\sum_{i \in I} y_i^* = 1 \oplus \sum_{i \in I} c_i$ guarantees $y^* \notin \mathrm{Range}(G)$! Verified 125/125 adversarial brute-force trials ($m = 4..12$) in `probe_track57.py [B1]`. $\blacksquare$

#### Theorem `T57.B1b` (General Dense `QuadPrinter` Quadratic-Kernel Elimination Peeling at Exact $N = \binom{m}{2} + 1$, $O(m^5)$)
*For EVERY $m \ge 2$ and EVERY arbitrary dense degree-2 generator $G : \mathbb{F}_2^m \to \mathbb{F}_2^N$ (`QuadPrinter m N`) with $N \ge \binom{m}{2} + 1$ — strictly $m$ outputs below the linear-dependence threshold $\binom{m}{2} + m + 1$, operating cleanly where ZERO degree-1 annihilators exist — deterministic quadratic-kernel peeling outputs $y^* \notin \mathrm{Range}(G)$ in $O(m^5)$ time.*

**Proof.** Maintain a list of $N_t$ active linearly-independent output combinations $h_j(x) = \langle c_j, G(x) \rangle$ on $m_t$ free variables, together with $t$ linearly independent imposed output equations $\langle u_1, y \rangle = b_1, \dots, \langle u_t, y \rangle = b_t$ forcing $x$ onto a codimension-$t$ affine subspace $H_t \cong \mathbb{F}_2^{m_t}$, preserving the invariant $N_t > \binom{m_t}{2}$:
1. At $t = 0$: $m_0 = m$, $N_0 = N \ge \binom{m}{2} + 1 > \binom{m_0}{2}$.
2. Since $N_t > \binom{m_t}{2} = \dim \Lambda^2(\mathbb{F}_2^{m_t})$, the quadratic parts $Q_1, \dots, Q_{N_t}$ have a nonzero left kernel vector $v \in \mathbb{F}_2^{N_t} \setminus \{0\}$. Set $h(x) := \sum_j v_j h_j(x) = \langle u, G(x) \rangle$ (where $u = \sum_j v_j c_j$ is linearly independent of $u_1, \dots, u_t$!). Its quadratic part vanishes identically on $H_t$, leaving $h(x) = \ell \cdot x + b$.
3. **If $\ell = 0$:** Add $\langle u, y \rangle = b \oplus 1$ to the linearly independent system $\{u_1, \dots, u_t, u\}$ and solve for $y^* \in \mathbb{F}_2^N$! Any $x$ with $G(x) = y^*$ lies in $H_t$ (from $u_1, \dots, u_t$), forcing $\langle u, G(x) \rangle = b \ne b \oplus 1 = \langle u, y^* \rangle$, contradiction!
4. **If $\ell \ne 0$:** Add $\langle u, y \rangle = b$ (forcing $\ell \cdot x = 0$, reducing $m_{t+1} = m_t - 1$), drop one active pivot output $j^*$ with $v_{j^*} = 1$ (keeping $\{u_1, \dots, u_t, u\}$ and the remaining $N_{t+1} = N_t - 1$ output combinations jointly linearly independent!), and substitute the pivot variable of $\ell$ out of the remaining $N_{t+1}$ quadratics (preserving degree $\le 2$!). Check the invariant:
   $$N_{t+1} - \binom{m_{t+1}}{2} \;=\; (N_t - 1) - \left(\binom{m_t}{2} - (m_t - 1)\right) \;=\; \left(N_t - \binom{m_t}{2}\right) + (m_t - 2) \;\ge\; 1$$
   for all $m_t \ge 2$ (and at $m_t = 1$, $\binom{1}{2} = 0$, $N_t \ge 2 \implies N_{t+1} \ge 1 > \binom{0}{2} = 0$, forcing $\ell = 0$ at $m_t = 0$!). Hence the loop MUST terminate at Step 3 within $\le m$ iterations! Verified 42/42 brute-force trials ($m = 4..10$, including the zero-deg-1-annihilator adversary $G(x) = (\text{all } x_i x_j, x_1)$) in `probe_track57.py [B1]`. $\blacksquare$

**Sharpness Witness `N57.B3` (`[FALSIFIED — COUNTEREXAMPLE]`):** At $m = 4, N = \binom{4}{2} = 6$, the explicit `QuadPrinter` $G(x) = (x_i x_j + \ell_{ij}(x) + c_{ij})_{i < j}$ in `probe_track57.py [B1]` has quadratic rank $6 = \binom{4}{2}$ (zero quadratic kernel) AND zero degree-1 annihilators, proving `T57.B1b`'s threshold $\binom{m}{2} + 1$ is sharp to the exact integer $+1$ for quadratic-kernel peeling.

---

### 2.2 Theorem `T57.B2` (HEADLINE FRONT C2 BREAKTHROUGH #1 — Sub-Quadratic Pure-`𝔽₂` White-Box `AVOID` at `N = O(m² / log m)` via Greedy `t`-Vertex Linearization-Union & Pure-`ℕ` Conditional Expectation!) `[PROVED / VERIFIED IN PYTHON]`

**Scope:** Applies deterministically to **EVERY** single-`AND` (more generally, every 1-variable-linearizable) `QuadPrinter` $G : \mathbb{F}_2^m \to \mathbb{F}_2^N$, where each output $g_i(x) = x_{a_i} x_{b_i} + \ell_i(x) + c_i$ has an **ARBITRARY dense linear part** $\ell_i : \mathbb{F}_2^m \to \mathbb{F}_2$ (covering ALL `Goldreich4`, ALL `Goldreich5`, ALL 48 1-var-linearizable balanced `NC⁰_3` gates, AND dense-linear+single-`AND` printers where `KikuchiAvoidFloor` / `NC⁰` fails completely!).

**Statement.**
Let $m \ge 2$, $1 \le t \le m - 1$, and let $G : \mathbb{F}_2^m \to \mathbb{F}_2^N$ be ANY single-`AND` `QuadPrinter` with
$$N \cdot t \cdot (2 m - t - 1) \;>\; m^2 (m - 1) \qquad \left(\text{i.e., } N > \frac{m^2(m - 1)}{t(2m - t - 1)} \approx \frac{m^2}{2 t}\right). \tag{2.1}$$
Then the deterministic pure-$\mathbb{F}_2$ **Greedy $t$-Vertex Linearization-Union Algorithm** outputs $y^* \notin \mathrm{Range}(G)$ in time $O(2^t \cdot N \cdot m^2)$ using **ZERO reals, ZERO floats, ZERO eigenvalues, and ZERO polynomial annihilators**. In particular, choosing $t = \lceil c \log_2 m \rceil$ gives **deterministic polynomial-time `AVOID` at strictly sub-quadratic stretch $N = O(m^2 / \log m) = o(m^2)$**, beating EVERY constant-degree $D$ Macaulay syzygy (`SyzygyAvoidFloor`: $N \approx m^2 / (D(D - 1))$) AND beating `KikuchiAvoidFloor` ($N \gg m^2$ for `Goldreich4` / `NC⁰_4`)!

**Proof (Pure-`ℕ` Exact Telescoping + Rank-Nullity Slice Counting + Integer Pigeonhole).**
1. *(Step 1 — Exact Pure-`ℕ` Greedy Telescoping Lemma):* Build $S = \{v_1, \dots, v_t\} \subseteq [m]$ greedily: at step $j \in \{0, \dots, t - 1\}$, let $U_j$ be the set of outputs not yet hit by $\{v_1, \dots, v_j\}$ (with $u_j := |U_j|$, $u_0 = N$). Each $i \in U_j$ has both endpoints $\{a_i, b_i\} \subseteq [m] \setminus \{v_1, \dots, v_j\}$ (size $m - j$), so the sum of degrees of the remaining $m - j$ vertices in $U_j$ is $2 u_j$. By pigeonhole, the maximum-degree vertex $v_{j+1}$ covers at least $\lceil 2 u_j / (m - j) \rceil$ outputs in $U_j$, hence in exact integers:
   $$(m - j)\, u_{j+1} \;\le\; (m - j - 2)\, u_j \qquad (0 \le j \le t - 1).$$
   Multiplying across $j = 0, \dots, t - 1$ telescopes identically to:
   $$m(m - 1)\, u_t \;\le\; (m - t)(m - t - 1)\, N.$$
   Therefore, setting $I(S) := [N] \setminus U_t$ ($e := |I(S)| = N - u_t$), we obtain the exact pure-`ℕ` lower bound:
   $$m(m - 1)\, e \;\ge\; N \cdot \bigl(m(m - 1) - (m - t)(m - t - 1)\bigr) \;=\; N \cdot t(2m - t - 1).$$
   By (2.1), $m(m - 1) e > m^2(m - 1) \implies e > m \implies e \ge m + 1$!
2. *(Step 2 — Affine-Union Decomposition & Exact Rank-Nullity Slice Formula):* Restrict $G$ to the $e \ge m + 1$ linearized outputs $h = (g_i)_{i \in I(S)} : \mathbb{F}_2^m \to \mathbb{F}_2^e$. For each of the $2^t$ assignments $\alpha \in \mathbb{F}_2^t$ to $x_S$, every $i \in I(S)$ has $\{a_i, b_i\} \cap S \ne \emptyset$, so $h(\alpha, x_{\bar{S}}) = M_\alpha x_{\bar{S}} + b_\alpha$ is **purely affine** in the remaining $m - t$ free variables $x_{\bar{S}}$, with image $A_\alpha := \mathrm{im}(M_\alpha) + b_\alpha \subseteq \mathbb{F}_2^e$ of exact cardinality $|A_\alpha| = 2^{\mathrm{rk}(M_\alpha)} \le 2^{m - t}$.
   For any prefix $y_{< j} \in \mathbb{F}_2^j$ ($0 \le j \le e$), let $A_\alpha^{(j)} := \{y \in A_\alpha : y_{< j} = y^*_{< j}\}$ be the surviving slice, and let $M_\alpha[:j]$ be the first $j$ rows of $M_\alpha$.
   - If the linear system $M_\alpha[:j]\, x_{\bar{S}} = y^*_{< j} + b_\alpha[:j]$ is **inconsistent**, then $A_\alpha^{(j)} = \emptyset$ ($|A_\alpha^{(j)}| = 0$).
   - If it is **consistent** with particular solution $x_0$, then the set of solutions is $x_0 + \ker(M_\alpha[:j])$, and its image under $M_\alpha$ is an affine translate of $M_\alpha(\ker(M_\alpha[:j]))$, whose dimension by rank-nullity is
     $$\dim\bigl(M_\alpha(\ker(M_\alpha[:j]))\bigr) \;=\; \dim\ker(M_\alpha[:j]) - \dim\ker(M_\alpha) \;=\; \bigl((m - t) - \mathrm{rk}(M_\alpha[:j])\bigr) - \bigl((m - t) - \mathrm{rk}(M_\alpha)\bigr) \;=\; \mathrm{rk}(M_\alpha) - \mathrm{rk}(M_\alpha[:j])!$$
   Hence $|A_\alpha^{(j)}| = 2^{\mathrm{rk}(M_\alpha) - \mathrm{rk}(M_\alpha[:j])}$ whenever consistent (and $0$ otherwise), computable in $O(m^2)$ incremental RREF per bit!
3. *(Step 3 — Pure-`ℕ` Bit-by-Bit Conditional Expectation):* Define the exact integer potential $\Phi_j := \sum_{\alpha \in \mathbb{F}_2^t} |A_\alpha^{(j)}| \in \mathbb{N}$.
   - **Base ($j = 0$):** $\Phi_0 = \sum_{\alpha \in \mathbb{F}_2^t} 2^{\mathrm{rk}(M_\alpha)} \le 2^t \cdot 2^{m - t} = 2^m < 2^e = 2^{e - 0}$.
   - **Step ($j \to j + 1$):** Each $A_\alpha^{(j)}$ partitions disjointly into $A_\alpha^{(j, 0)} \sqcup A_\alpha^{(j, 1)}$ by bit $y_j \in \{0, 1\}$, so $\Phi_{j+1}(0) + \Phi_{j+1}(1) = \Phi_j < 2^{e - j} = 2^{e - j - 1} + 2^{e - j - 1}$. Setting $y^*_{I(S)_j} := 0$ if $\Phi_{j+1}(0) < 2^{e - j - 1}$ else $1$ strictly maintains $\Phi_{j+1} < 2^{e - j - 1}$!
   - **Termination ($j = e$):** $\Phi_e = \sum_{\alpha \in \mathbb{F}_2^t} |A_\alpha^{(e)}| < 2^0 = 1 \implies \Phi_e = 0 \implies y^*_{I(S)} \notin \bigcup_\alpha A_\alpha = \mathrm{Range}(h) \implies y^* \notin \mathrm{Range}(G)$ (extending $y^*$ by zeros off $I(S)$)!
   Verified 45/45 exact brute-force trials ($m = 10, 12, 14$) across `Goldreich4`, adversarial bipartite `NC⁰_3`, and dense-linear+single-`AND`, plus large-scale runs at $m = 40, 80, 100$ (up to $9.45\times$ strictly below $\binom{m}{2} + 1$) in `probe_track57.py [B2]`. $\blacksquare$

#### Exhaustive 256-Gate `NC⁰_3` Classification & Fixed-Target Kills (`N57.B1`, `N57.B2`) `[FALSIFIED — COUNTEREXAMPLE]`
- **`N57.B1` (Exhaustive 256-Gate `NC⁰_3` Census):** Every 3-bit Boolean function falls into one of four exact classes (`probe_track57.py [B2]`):
  - **16** affine functions ($\deg \le 1$);
  - **184** unbalanced functions ($\mathrm{wt} \in \{1, 2, 3, 5, 6, 7\}$) — **184/184** have their minority fiber contained in a proper affine hyperplane $\ell(x) = b$;
  - **48** balanced degree-2 functions possessing a 1-variable linearizer (covered by `T57.B2`);
  - **Exact 8** balanced degree-2 functions with **ZERO 1-variable linearizers** — namely the 8 signed majority functions $\mathrm{MAJ}_3(\pm x_0, \pm x_1, \pm x_2)$ ($x_0 x_1 + x_0 x_2 + x_1 x_2 + \ell$), falsifying the naive hypothesis that all balanced `NC⁰_3` gates have a 1-variable linearizer! Remarkably, **8/8** of these are `2`-SAT-exact (both fibers closed under coordinatewise $\mathrm{MAJ}_3$).
- **`N57.B2` (Fixed-Target Kills):** (a) The adversarial bipartite `NC⁰_3` generator $g_i(x) = x_{a_i} x_{b_i} + x_{c_i}$ ($a_i, b_i \in R, c_i \in L$) has BOTH $0^N = G(0)$ and $1^N = G(0_L, 1_R)$ in $\mathrm{Range}(G)$ (killing fixed-target heuristics, yet solved 15/15 by `T57.B2`!); (b) On $G(L, R, S) = A \cdot \mathrm{vec}(L R + S) + b$, putting ANY fixed rigid matrix $M^*$ into $\ker(A)$ ($d = 1$) makes $A \cdot \mathrm{vec}(0) = A \cdot \mathrm{vec}(M^*)$, killing every oblivious fixed-witness solver!

---

### 2.3 Theorem `T57.B3` (HEADLINE FRONT C2 BREAKTHROUGH #2 — Explicit Constant-Fraction Rigid Linear Subspaces `W_D` / `W_Code`, Difference-Cancellation, & White-Box Zero-Annihilator `AVOID` for `A · vec(L R + S) + b`) `[PROVED / VERIFIED IN PYTHON]`

Consider a linearly-mixed bilinear/rigidity generator
$$G(L, R, S) \;=\; A \cdot \mathrm{vec}(L R + S) + b \qquad \in \mathbb{F}_2^M, \tag{2.2}$$
where $L \in \mathbb{F}_2^{N \times r}$, $R \in \mathbb{F}_2^{r \times N}$, $|S| \le s$, $A \in \mathbb{F}_2^{M \times N^2}$, and $b \in \mathbb{F}_2^M$. When $A$ is invertible, `T53.C3a` proves that **EVERY** nonzero Boolean polynomial annihilator $P(y)$ of $\mathrm{Range}(G)$ satisfies $\deg(P) \ge r + s + 1$ ($\Omega(N^2)$ at Valiant parameters!). We construct BOTH **exponentially large explicit linear subspaces of rigid matrices** AND **deterministic poly-time zero-annihilator white-box `AVOID` solvers** for (2.2)!

#### Theorem `T57.B3a` (Non-Wrap-Around Shifted-Weil Constant-Fraction Rigid Linear Subspace $W_D$)
*For ANY odd prime $p$ and ANY integer $1 \le D < p/2$, let $\kappa := \{0, 1, \dots, p - D - 1\}$ ($|\kappa| = p - D > p/2$) and define the $D$-dimensional $\mathbb{F}_2$-linear subspace of $p \times (p - D)$ binary matrices*
$$W_D \;:=\; \operatorname{span}_{\mathbb{F}_2}\!\bigl\{\, L_p^{(a)} \;:\; 0 \le a < D \,\bigr\} \;\le\; \mathbb{F}_2^{p \times (p - D)}, \qquad L_p^{(a)}[x, y] := L_p[x, y + a].$$
*Then for **EVERY** nonzero matrix $M_C = \sum_{a \in C} L_p^{(a)} \in W_D \setminus \{0\}$ ($\emptyset \ne C \subseteq \{0, \dots, D - 1\}$) and **EVERY** two distinct $k$-subsets $S_1 \ne S_2 \subseteq \kappa$ with $(2 k D)^2 \le p$:*
1. *(1-Line Unique-Max-Root Non-Square Lemma):* The polynomial $f_{C, T}(X) := \prod_{y \in T}\prod_{a \in C}(X + y + a) \in \mathbb{F}_p[X]$ ($T := S_1 \triangle S_2 \ne \emptyset$) is **NEVER a square in $\mathbb{F}_p[X]$**!
2. *(Uniform Weil Overlap Across All $2^D - 1$ Nonzero Matrices):*
   $$\bigl|\langle \mathrm{enc}_{\mathbb{F}_2}(M_C \mathbf{1}_{S_1}),\, \mathrm{enc}_{\mathbb{F}_2}(M_C \mathbf{1}_{S_2}) \rangle\bigr| \;\le\; \frac{2 k D}{\sqrt{p}}.$$
3. *(Simultaneous Constant-Fraction & Polynomial-Rank Rigidity of Every Nonzero Matrix in $W_D$):* Choosing $D \le p^{1/4}$ (e.g., $D = \lfloor p^{1/4} \rfloor$), **ALL $2^D - 1$ nonzero matrices in $W_D$** are simultaneously $(2r, 2s)$-rigid at constant fraction $2s = \delta p(p - D)$ with $2r = \Omega(\log^2 p)$ AND (for $D \le p^{1/8}$) at polynomial rank $r \cdot s = \Omega(p^2 \log^2 p)$!

**Proof.**
1. Let $a_{\max} := \max(C) \in \{0, \dots, D - 1\}$ and $y_{\max} := \max(T) \in \{0, \dots, p - D - 1\}$. For every $(a, y) \in C \times T$, the integer sum $a + y$ satisfies $0 \le a + y \le a_{\max} + y_{\max} \le (D - 1) + (p - D - 1) = p - 2 < p$ (**zero wrap-around mod $p$!**). Moreover, $a + y = a_{\max} + y_{\max}$ holds **if and only if** $(a, y) = (a_{\max}, y_{\max})$. Hence $r^* := -(a_{\max} + y_{\max}) \bmod p$ is a root of $f_{C, T}(X)$ of **exact multiplicity $1$** (odd!). Since every square in $\mathbb{F}_p[X]$ has even multiplicity at every root, $f_{C, T}$ is NOT a square!
2. Since $\deg(f_{C, T}) = |C| \cdot |T| \le 2 k D$ and $(2 k D)^2 \le p$, `WeilCharSumEngine.norm_sum_quadraticChar_eval_le` gives $|\sum_{x \in \mathbb{F}_p} \chi_2(f_{C, T}(x))| \le (2 k D - 1)\sqrt{p}$, and the $\le 2 k D$ roots contribute at most $2 k D \le \sqrt{p}$, yielding $\le (2 k D)/\sqrt{p}$ (identically to `polyLegendreMatrix_overlap_le`)!
3. Plugging (2) into `f2_weil_overlap_rigidity_master` / `T57.A3` immediately certifies all $2^D - 1$ nonzero matrices in $W_D$ simultaneously! Verified exhaustively on $p \in \{11, 13, 19, 23\}$ ($D = 3, 4$) in `probe_track57.py [B3]`. $\blacksquare$

#### Theorem `T57.B3b` (Field-Action Code-Rigid Linear Subspace $W_{\mathrm{Code}}$ of Dimension $k = \Omega(N)$)
*Let $G \in \mathbb{F}_2^{k \times N}$ be any $[N, k, d_0]_2$ binary linear code (`HasRowCodeDist d_0 G`, e.g., Track 50's Justesen code $k = N/4, d_0 = N/64$). Embedding $\mathbb{F}_{2^k} \hookrightarrow \mathbb{F}_2^{k \times k}$ via its regular representation, define the $k$-dimensional $\mathbb{F}_2$-linear subspace $W_{\mathrm{Code}} := \{\mathrm{stack}_{\lfloor N/k \rfloor}(\alpha G) : \alpha \in \mathbb{F}_{2^k}\} \le \mathbb{F}_2^{N \times N}$. Then EVERY nonzero $M_\alpha \in W_{\mathrm{Code}} \setminus \{0\}$ has identical row-code distance $d_0$ (`HasRowCodeDist d_0 (α G)`), hence is simultaneously $(2r, 2s)$-rigid with $2s = \Omega((N^2 / r)\log(N/r))$!*

**Proof.** $\alpha \mapsto \mathrm{stack}(\alpha G)$ is $\mathbb{F}_2$-linear. For every $\alpha \in \mathbb{F}_{2^k}^\times$, $\alpha$ is invertible in $\mathrm{GL}_k(\mathbb{F}_2)$, so for every $x \ne 0$, $x^T(\alpha G) = (x^T \alpha) G$ has $x^T \alpha \ne 0$, hence $\mathrm{wt}(x^T(\alpha G)) \ge d_0$. Applying Track 50 `T1b` (`stackedCodeMatrix_isRigidMatrix`) certifies every nonzero $M_\alpha$. Verified on $\mathbb{F}_{16}$ acting on the $[15, 4, 8]_2$ Simplex code in `probe_track57.py [B3]`. $\blacksquare$

#### Theorem `T57.B3c`–`d` (3-Line Difference-Cancellation Theorem & White-Box Zero-Annihilator Solvers for $A \cdot \mathrm{vec}(L R + S) + b$)
1. *(3-Line Difference-Cancellation Theorem):* Let $W \le \mathbb{F}_2^{N \times N}$ be ANY $(2r, 2s)$-rigid linear subspace ($\dim W = k_W$), and let $K := \ker(A) \le \mathbb{F}_2^{N \times N}$ have $\dim K = d < k_W$. Then EVERY $Z \in K$ satisfies $|(W + Z) \cap \mathcal{R}_{N, r, s}| \le 1$, so **at least $2^{k_W} - 2^d \ge 1$ matrices $M^* \in W$ satisfy $(M^* + K) \cap \mathcal{R}_{N, r, s} = \emptyset$** (hence $y^* := A \cdot \mathrm{vec}(M^*) + b \notin \mathrm{Range}(G)$!).
   *Proof:* If $M_1, M_2 \in W$ ($M_1 \ne M_2$) both satisfy $M_1 + Z = L_1 + S_1$ and $M_2 + Z = L_2 + S_2$ in $\mathcal{R}_{N, r, s}$, then $M_1 + M_2 = (L_1 + L_2) + (S_1 + S_2) \in \mathcal{R}_{N, 2r, 2s}$, contradicting $(2r, 2s)$-rigidity of $M_1 + M_2 \in W \setminus \{0\}$! $\square$
2. *(Deterministic Poly-Time White-Box Solvers Bypassing `T53.C3a`'s $\deg \ge r + s + 1$ Wall):*
   - **Rank-deficient $A$ ($\mathrm{rk}(A) < M$):** Gaussian elimination finds $u \in \ker(A^T) \setminus \{0\}$ in $O(M^2 N^2)$ time; output $y^*$ with $u^T y^* = u^T b \oplus 1$.
   - **Invertible / full-column-rank $A$ ($d = 0$) OR bounded-rank kernel ($\max_{Z \in K}\mathrm{rk}(Z) \le r_0$):** Pick ANY explicit $(r + r_0, s)$-rigid matrix $M^*$ (via `T52.A6`, `T57.A3`, or `Track 50 T1`) and output $y^* := A \cdot \mathrm{vec}(M^*) + b$ in $O(N^4)$ time! *(Proof: $A \cdot \mathrm{vec}(L R + S) + b = A \cdot \mathrm{vec}(M^*) + b \implies M^* + Z = L R + S$ for some $Z \in K \implies M^* = (L R + Z) + S$ with $\mathrm{rk}(L R + Z) \le r + r_0$, contradiction!)* Verified 40/40 brute-force trials ($N = 4, r = 1, s = 1$, $|R_{4,1,1}| = 2618$) in `probe_track57.py [B3]`.
   - **Arbitrary Full-Rank Kernel $K$ of Dimension $d = O(\log N)$ for $s = 0$ ($G(L, R) = A \cdot \mathrm{vec}(L R) + b$):** Take the explicit Gabidulin MRD subspace $W_{\mathrm{Gab}}(N, 2r + 1)$ of dimension $N(N - 2r)$ ($\{x \mapsto \sum_{j=0}^{N - 2r - 1} c_j x^{2^j}\}$ over $\mathbb{F}_{2^N}$). By Difference-Cancellation, testing the first $2^d + 1$ matrices $M_t \in W_{\mathrm{Gab}}$ against all $2^d$ elements $Z \in K$ via $\mathrm{rk}_{\mathbb{F}_2}(M_t + Z) > r$ is **100% GUARANTEED** to find a winning $M^*$ in deterministic time $O(4^d N^3) = \mathrm{poly}(N)$! Verified 60/60 adversarial trials ($N = 4, r = 1, d = 0..5$, including kernels containing actual Gabidulin matrices!) in `probe_track57.py [B3]`. $\blacksquare$

---

### 2.4 Theorem `T57.B4` (Exact Unifying Reduction: Arbitrary `QuadPrinter m N` = Projected Rank-1 Bilinear `A · vec(u u^T) + b`) `[PROVED / VERIFIED IN PYTHON]`

**Statement.**
Every `QuadPrinter m N` $G(x) = (x^T Q_i x + \ell_i^T x + c_i)_{i=1}^N$ ($Q_i$ strictly upper-triangular) is **identically equal** to the linearly-projected rank-1 bilinear generator $A \cdot \mathrm{vec}(u u^T) + b$ on $u := (x_0, \dots, x_{m-1}, 1)^T \in \mathbb{F}_2^{m + 1}$ with projection matrix $A \in \mathbb{F}_2^{N \times (m + 1)^2}$ (reading $(Q_i)_{j, k}$ from entry $(j, k)$ for $j < k$ and $(\ell_i)_j$ from entry $(j, m)$) and kernel codimension $d = (m + 1)^2 - N$.

**Proof.** $(u u^T)_{j, k} = x_j x_k$ for $j < k < m$ and $(u u^T)_{j, m} = x_j \cdot 1 = x_j$, so $(A \cdot \mathrm{vec}(u u^T) + b)_i = \sum_{j < k} (Q_i)_{jk} x_j x_k + \sum_j (\ell_i)_j x_j + c_i = g_i(x)$ identically for all $x \in \mathbb{F}_2^m$. Verified on all 32/32 inputs of a random `QuadPrinter(5, 8)` in `probe_track57.py [B3]`. This unifies Front C2(a) and Front C2(b), explaining geometrically why small kernel codimension $d = O(\log N)$ falls unconditionally in `P` (`T57.B3`) whereas massive compression $d = (m + 1)^2 - O(m)$ hits Ren–Wang–Zhong's demi-bits wall (`KikuchiAvoidFloor.lean`). $\blacksquare$

---

## Part III — Atomic Open Wish Lemmas (`[OPEN WISH LEMMA]`)

### 3.1 `[OPEN WISH LEMMA 57.1]` (Escaping Linear-Probe `T T*` for Constant-Fraction `r = ω(log² N)` or Valiant `r · s = N^{2 + ε}`)
- **What Track 57 Proved & Sealed:** `T57.A1` and `T57.A2` unconditionally seal **ALL** linear-probe `T T*` Lemma 2 arguments (any matrix $A$, any probe distribution $\mu$, any shift-invariant nonlinear encoding $\Phi : \mathbb{F}_2^N \to \mathbb{C}^D$ up to $D = 2^N$) at $r \cdot s = O(N^2 \log^2 N)$, while `T57.A3` saturates that exact ceiling across the entire polynomial-rank spectrum $r \in [\Theta(\log^2 N),\, N^{1/2 - \varepsilon}]$ on $L_p$ and $T_p$ (beating Friedman–SSS–Justesen by a full $\log N$ factor!).
- **Exact Atomic Gap:** Construct an explicit $\mathbb{F}_2$ matrix family AND a non-`T T*` proof engine (not bounded by single-probe Welch + collision) certifying either (a) constant-fraction $\mathcal{R}^{\mathbb{F}_2}_M(\omega(\log^2 N)) = \Omega(N^2)$, or (b) $r \cdot s = N^{2 + \varepsilon}$ (toward Valiant $(N/4, N^2/16)$).

### 3.2 `[OPEN WISH LEMMA 57.2]` (Breaking `O(m² / log m)` & `m^{k/2}` White-Box `QuadPrinter` / `G_univ` `AVOID` Past Demi-Bits — `Blueprint 4` Leaf `#4A.1`)
- **What Track 57 Proved & Sealed:** `T57.B1` solves `NC⁰_2` at exact $N = m + 1$ and arbitrary dense `QuadPrinter` at exact $N = \binom{m}{2} + 1$; `T57.B2` breaks the quadratic barrier to strictly sub-quadratic $N = O(m^2 / \log m)$ in pure $\mathbb{F}_2$ linear algebra + exact `ℕ` conditional expectation for all single-`AND` / `Goldreich4` / dense-linear+single-`AND` printers; `T57.B3` solves $A \cdot \mathrm{vec}(L R + S) + b$ for invertible / bounded-rank-kernel $A$ and $s = 0, d = O(\log N)$, while constructing explicit rigid linear subspaces $W_D$ ($\dim = p^{1/4}$) and $W_{\mathrm{Code}}$ ($\dim = N/4$).
- **Exact Atomic Gap:** (a) Push deterministic poly-time white-box `AVOID` for `Goldreich4` / `QuadPrinter` / structured `G_univ` strictly below $m^{1 + \varepsilon}$ (either exploiting the non-expanding layered DAG symmetry of `G_univ` without breaking worst-case `NC⁰_4` demi-bits, or breaking demi-bits directly); and (b) convert `T57.B3a`'s existential coset-rigidity in $W_D$ ($d < p^{1/4}$) into a polynomial-time white-box extractor for $s > 0$ at $d = \omega(1)$.
