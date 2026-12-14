# IDEAS AND KILLS #2 — Proofs & Counterexample Autopsies (Alien Hunter #2)

> Every theorem, kill, and counterexample below is proved algebraically and verified deterministically by [`probe_alien2.py`](probe_alien2.py) (`taskset -c 7 python3 -W error -B probe_alien2.py`, exit `0`, zero warnings, `32/32` top-level `def`s used).

---

## Autopsy 1 (Probe 1A — TOTAL KILL): The Relabeling Loophole & The $2n$-Wall Meta-Theorem

### The Hypothesis Tested
In Candidate 7, a genuine $t$-AND Boolean circuit compiles into $(t+1)\times(t+1)$ separated determinants
$$\Psi_k^{(C)}(x, y) = \det_{\mathbb{F}_2}\!\begin{pmatrix} \ell_{0,k} & \boldsymbol{\gamma}^T \\ D_{\mathbf{a}(x)} \boldsymbol{\beta}^{(k)} + D_{\mathbf{b}(y)} \boldsymbol{\alpha}^{(k)} & I - D_{\mathbf{a}(x)} N - D_{\mathbf{b}(y)} M \end{pmatrix}$$
with strictly lower-triangular $M, N \in \mathbb{F}_2^{t \times t}$ and $\mathbf{a}(x), \mathbf{b}(y)$ coupled by the 1-copy fixed-point equations. What happens if we keep strict acyclicity ($M, N$ strictly lower-triangular) but drop the 1-copy coupling, allowing arbitrary maps $\mathbf{a}(x), \mathbf{b}(y) : \{0,1\}^n \to \{0,1\}^t$ (`det_KW^{acyc-free}`), or arbitrary acyclic separated matrices $A_k(x) + B_k(y)$ (`det_KW^{sep-free}`)?

### Exact Proof of Total Collapse ($\Theta(2^{n/2}) \longrightarrow \Theta(n)$!)

> **Theorem 1A (Relabeling Collapse Theorem).** For **every** Boolean function $f : \{0,1\}^n \to \{0,1\}$ (including random functions of multiplicative complexity $\mathrm{MC}(f) = \Omega(2^{n/2})$):
> $$\mathrm{det}_{\mathrm{KW}}^{\mathrm{acyc\text{-}free}}(f) \;\le\; 2n \quad (t = 2n - 1), \qquad \mathrm{det}_{\mathrm{KW}}^{\mathrm{sep\text{-}free}}(f) \;\le\; n + 1.$$
> Conversely, for random $f$, Cauchy–Binet plus Theorem C ($\mathrm{SP}_{\mathbb{F}_2}(f) = \Omega(2^{n/2}/\sqrt{n})$) gives matching linear lower bounds:
> $$\frac{n}{2} - O(\log n) \;\le\; \lceil \log_2 \mathrm{rk}_{\mathrm{KW}}(f)\rceil + 1 \;\le\; \mathrm{det}_{\mathrm{KW}}^{\mathrm{acyc\text{-}free}}(f) \;\le\; 2n, \qquad \frac{n}{4} - O(\log n) \;\le\; \mathrm{det}_{\mathrm{KW}}^{\mathrm{sep\text{-}free}}(f) \;\le\; n + 1.$$

**Proof (Explicit Strictly Lower-Triangular Witness for $t = 2n - 1$).**
Consider the universal telescoping KW solution valid for *any* $f : \{0,1\}^n \to \{0,1\}$:
$$\Psi_k^{\mathrm{cheat}}(x, y) := (f(x) \oplus f(y)) \prod_{j=0}^{k-1} (1 \oplus x_j \oplus y_j).$$
Since $\sum_{k=0}^{n-1} (x_k \oplus y_k)\prod_{j=0}^{k-1}(1 \oplus x_j \oplus y_j) = \mathbf{1}[x \ne y]$, we have $\sum_k (x_k \oplus y_k)\Psi_k^{\mathrm{cheat}}(x, y) = f(x) \oplus f(y)$ identically.

1. **Realization in `det_KW^{acyc-free}` at $t = 2n - 1$:** Label $2n - 1$ nodes in strict ascending order
   $$0 = I_{n-1} < 1 = S_{n-2} < 2 = I_{n-2} < \dots < 2n - 4 = I_1 < 2n - 3 = S_0 < 2n - 2 = T.$$
   Set $\gamma_T = 1$ (all other $\gamma_i = 0$), $\ell_0 = 0$, $\alpha_T^{(0)} = \beta_T^{(0)} = 1$, and $\beta_{I_k}^{(k)} = 1$ for $1 \le k \le n - 1$ (all other $\alpha, \beta = 0$). Set strictly subdiagonal edges:
   - $N_{T, S_0} = M_{T, S_0} = 1$;
   - for $0 \le j \le n - 2$, $N_{S_j, I_{j+1}} = M_{S_j, I_{j+1}} = 1$;
   - for $0 \le j \le n - 3$, $N_{I_{j+1}, S_{j+1}} = 1$ ($M_{I_{j+1}, S_{j+1}} = 0$).
   Assign bit-maps: $a_T(x) = f(x), b_T(y) = f(y)$; $a_{I_k}(x) = 1, b_{I_k}(y) = 0$; $a_{S_j}(x) = 1 \oplus x_j, b_{S_j}(y) = y_j$.
   Then $K = D_{\mathbf{a}(x)} N + D_{\mathbf{b}(y)} M$ is strictly lower-bidiagonal with $K_{T, S_0} = f(x) \oplus f(y)$, $K_{S_j, I_{j+1}} = 1 \oplus x_j \oplus y_j$, and $K_{I_j, S_j} = 1$. Solving $(I - K^T) u = \gamma$ from top to bottom yields $u_T = 1$, $u_{S_0} = f(x) \oplus f(y)$, and inductively $u_{I_k} = (f(x) \oplus f(y))\prod_{j=0}^{k-1}(1 \oplus x_j \oplus y_j)$. Hence $u^T v_0 = a_T(x) \oplus b_T(y) = f(x) \oplus f(y)$ and $u^T v_k = u_{I_k} = \Psi_k^{\mathrm{cheat}}(x, y)$ for all $k \ge 1$. **QED.**

2. **Realization in `det_KW^{sep-free}` at $s = n + 1$:** Let $U(x, y)$ be the $n \times n$ unit upper-bidiagonal matrix with superdiagonal $U_{j, j+1} = (1 \oplus x_j) + y_j$. Then
   $$M_k(x, y) := \begin{pmatrix} 0 & f(x) \oplus f(y) & 0 & \cdots & 0 \\ e_k & \multicolumn{4}{c}{U(x, y)} \end{pmatrix} = A_k(x) + B_k(y)$$
   is $(n + 1) \times (n + 1)$, acyclic, separated, and satisfies $\det_{\mathbb{F}_2}(M_k(x, y)) = (f(x) \oplus f(y))(U^{-1})_{0, k} = \Psi_k^{\mathrm{cheat}}(x, y)$. **QED.**

3. **Lower Bounds:** For diagonal separated matrices (even cyclic!), row $x$ of $[\Psi_0 \mid \dots \mid \Psi_{n-1}]$ depends on $x$ solely through $\mathbf{a}(x) \in \{0,1\}^t$, forcing $\mathrm{rk}_{\mathrm{KW}}(f) \le 2^t$, so $t \ge \lceil \log_2 \mathrm{rk}_{\mathrm{KW}}(f)\rceil$. For arbitrary $s \times s$ separated matrices $A_k(x) + B_k(y)$, Cauchy–Binet gives $\mathrm{rk}(\Psi_k) \le \binom{2s}{s} \le 4^s$, so $\frac{1}{2}\mathrm{SP}_{\mathbb{F}_2}(f) \le n \cdot 4^s \implies s \ge \frac{1}{2}\log_2(\mathrm{SP}_{\mathbb{F}_2}(f)/(2n))$. **QED.**

4. **Why This Doesn't Contradict Theorem B (Fan-Out-1 Rank Bound):** Every transition edge $S_j \to I_{j+1}$ sets *both* $N_{S_j, I_{j+1}} = 1$ and $M_{S_j, I_{j+1}} = 1$ (multi-edge fan-out $2$), giving $P_{\mathrm{out}} = 2^n$ and stacked rank up to $2^{n-1}$ (`probe_alien2.py` `[1A]`: `cheat_stk_rk = 54` on `MOD3_6`, `48` on `rand6_0`). Thus **`rk_KW` is 100% immune to the relabeling cheat**, while **`det_KW^{acyc-free}` collapses completely**.

> **Corollary (The $2n$-Wall Meta-Theorem).** Since $\mathcal{V}_{2n-1}^{\mathrm{acyc\text{-}free}} \cap \mathcal{M}_{\mathrm{KW}}(f) \ne \emptyset$ for every $f : \{0,1\}^n \to \{0,1\}$, **no** geometric, algebraic, tensor, Plücker, or GCT obstruction to the uncoupled variety $\mathcal{V}_t^{\mathrm{acyc\text{-}free}} \cap \mathcal{M}_{\mathrm{KW}}(f)$ can ever prove $t \ge 2n$ for `P/poly`. (Verified on all $n = 4, 5, 6$ benchmarks in `[1A]`, with typical `MC` crossing `n+1` at $n = 8$ (`10 > 9`) and `2n-1` at $n = 10$ (`24 > 19`).)

---

## Autopsy 2 (Probe 1B–1D): Exact Characterization of Affine-Entry & Cyclic `det_KW` Variants

### 2.1 Per-$k$ Affine-Entry Separated Determinant (`det_KW^{sep-aff}`) $\equiv \oplus L / \mathrm{poly}$

> **Theorem 1B.** $\mathrm{det}_{\mathrm{KW}}^{\mathrm{sep\text{-}aff}}(f) = \Theta_{\mathrm{poly}}(\mathrm{det}_{\mathbb{F}_2}(f)) = \Theta_{\mathrm{poly}}(\mathrm{ABP}_{\mathbb{F}_2}(f)) = \Theta_{\mathrm{poly}}(\mathrm{SP}_{\mathbb{F}_2}(f)) \equiv \oplus L/\mathrm{poly}$.

**Proof.**
- *($\det_{\mathbb{F}_2} \le O(n \cdot \mathrm{det}_{\mathrm{KW}}^{\mathrm{sep\text{-}aff}})$):* Fixing $y_0 \in Z(f)$ yields $f(x) = \sum_{k=0}^{n-1} (x_k \oplus y_{0,k})\det(A_k(x) + B_k(y_0))$, a sum of $n$ affine-entry $s \times s$ determinants multiplied by literals — computable by an $O(ns)$-size $\mathbb{F}_2$-ABP / affine determinant.
- *($\mathrm{det}_{\mathrm{KW}}^{\mathrm{sep\text{-}aff}} \le \mathrm{poly}(\det_{\mathbb{F}_2})$):* Given $f(x) = \det(M(x))$ with $s \times s$ affine $M(x) = M_0 + \sum_k x_k M_k$, column-swap telescoping gives
  $$f(x) \oplus f(y) = \sum_{r=0}^{s-1} \sum_{k=0}^{n-1} (x_k \oplus y_k)\,\det\!\big(M(y)_{\bullet, <r} \;\big|\; M_{k, \bullet, r} \;\big|\; M(x)_{\bullet, >r}\big).$$
  Each summand is a separated affine $s \times s$ determinant; summing $s$ of them gives a separated affine determinant of size $\le s^2 + 1$. **QED.**

**Concrete Separations Below `MC(f) + 1` (`probe_alien2.py` `[1B]`):**
- `IP_{2m}` ($\mathrm{MC} = m$, `det_KW^circ = m + 1`): $\Psi_{2i} = x_{2i+1}, \Psi_{2i+1} = y_{2i}$ gives **`det_KW^{sep-aff} = 1`**!
- `AND3_plus_AND3` ($n = 6, \mathrm{MC} = 4$, `det_KW^circ = 5`): $\Psi_0 = \det\mathrm{diag}(x_1, x_2)$, $\Psi_1 = \det\mathrm{diag}(y_0, x_2)$, etc. gives **`det_KW^{sep-aff} = 2`**!
- `DET_m(X)` ($n = m^2$, $\mathrm{MC} = \Omega(m^2)$): column-swap cofactor gives **`det_KW^{sep-aff} = m - 1`** (verified on `DET_3` at size `2`)!

### 2.2 Shared-Core Diagonal Affine-Entry (`det_KW^{cyclic-aff}`) — KILLED (Too Weak!)

> **Theorem 1C (Affine-Linearizer Codimension Lower Bound).** If $\Psi_k(x, y) = \det\begin{pmatrix} \ell_{0,k} & \gamma^T \\ D_{\mathbf{a}(x)} \beta^{(k)} + D_{\mathbf{b}(y)} \alpha^{(k)} & I - D_{\mathbf{a}(x)} N - D_{\mathbf{b}(y)} M \end{pmatrix}$ solves $\mathcal{M}_{\mathrm{KW}}(f)$ with **affine** $\mathbf{a}(x), \mathbf{b}(y)$ and **arbitrary (even cyclic!)** $M, N \in \mathbb{F}_2^{t \times t}$, then fixing $y = y_0$ makes $\Psi_k(x, y_0)$ constant on every coset of $\ker(\mathbf{a})$, so $f$ is affine on every coset of $\ker(\mathbf{a})$ (and symmetrically on every coset of $\ker(\mathbf{b})$). Thus $t \ge \mathrm{linCodim}(f)$.

**Empirical Kill (`probe_alien2.py` `[1C]`):**
- On $n = 3, t = 1$: exhaustive search over all $(M, N, \gamma, \mathbf{a}, \mathbf{b})$ shows cyclic $(M, N)$ gains **0** extra functions (`64 == 64`, max deg `2`; `AND3` unreachable).
- On $n = 4, t = 2$: exhaustive search using Theorem 1C's exact reduction to codim-2 linearizers proves **neither acyclic nor cyclic** $t = 2$ shared-core affine matrices can solve **even `MC2_e3_4` (`MC = 2`!)**, nor any `MC = 3` benchmark (`AND4`, `MAJ4_ge3`, `MOD3` have `0` codim-2 linearizers; `GF16_inv` and `0x0776` have `3` each, all failing exhaustively). Why? Because genuine depth-2 `MC = 2` circuits (like `c_e3_4`) have *nonlinear* $b_1(y) = y_2 \oplus w_0(y)$!

### 2.3 Cyclic Coupled Circuits (`det_KW^{cyclic-circ}`)

- **No 1-AND Cycles:** $w = (a \oplus mw)(b \oplus nw) \iff (1 \oplus an \oplus bm \oplus mn) w = ab$ over $\mathbb{F}_2$ (using $w^2 = w$). Uniqueness forces $an \oplus bm \oplus mn \equiv 0$, collapsing $w = ab$ to an acyclic 1-AND gate.
- **Valid 3-Cycle Witness (`[1D]`):** For $w_0 = x_0(x_2 \oplus w_2), w_1 = x_1(x_3 \oplus w_0), w_2 = (x_0 \oplus x_1)(x_4 \oplus w_1)$, the cycle gain $x_0 x_1 (x_0 \oplus x_1) \equiv 0$ identically, yielding unique fixed points, $\det(I - D_{a(x)} N) \equiv 1$ on all `1024/1024` pairs, and an exact $4 \times 4$ cyclic separated KW determinant computing `MUX_4` (`deg = 3`).
- Across `30,000` random cyclic trials (`(n=4, t=2)` and `(n=5, t=3)`), `417` unique-FP and `318` 2-copy-nonsingular cyclic circuits were found; **zero** exceeded the acyclic degree ceiling $t + 1$.

---

## Autopsy 3 (Probe 2A & 2C): Characteristic-2 $H^1(G, \mathcal{K}_{\mathrm{KW}})$ Obstruction & Decoupled Isotypic Rank Collapse

### 3.1 Theorem 2A — Exact Even-Orbit Obstruction to $\mathcal{M}_{\mathrm{KW}}(f)^G \ne \emptyset$

> **Theorem 2A.** Let $G \le S_n$ preserve $f : \{0,1\}^n \to \{0,1\}$, acting on $\mathcal{M}_{\mathrm{KW}}(f)$ by $(\sigma \cdot \Psi)_j(x, y) = \Psi_{\sigma(j)}(\sigma(x), \sigma(y))$. Then $\mathcal{M}_{\mathrm{KW}}(f)^G \ne \emptyset$ over $\mathbb{F}_2$ **if and only if** for every pair $(x, y) \in \{0,1\}^n \times \{0,1\}^n$ with $f(x) \ne f(y)$, the stabilizer $H = \mathrm{Stab}_G(x, y)$ has at least one **odd-size orbit** in $S(x, y) := \{k \in [n] : x_k \ne y_k\}$.

**Proof.**
- *($\Rightarrow$):* If $\Psi \in \mathcal{M}_{\mathrm{KW}}(f)^G$, then for every $\sigma \in H$ and $k \in S(x, y)$, $\Psi_{\sigma(k)}(x, y) = (\sigma \cdot \Psi)_k(x, y) = \Psi_k(x, y)$, so $\Psi_\bullet(x, y)$ is constant on each $H$-orbit $\mathcal{O} \subseteq S(x, y)$. Summing mod 2 gives $1 = f(x) \oplus f(y) = \sum_{\mathcal{O}} |\mathcal{O}|\,\Psi_{\mathcal{O}}(x, y) \pmod 2$, impossible if every $|\mathcal{O}|$ is even!
- *($\Leftarrow$):* On each $G$-orbit of ordered pairs $(x, y)$, pick a representative $(x_0, y_0)$. If $f(x_0) = f(y_0)$, set $\Psi_k(x_0, y_0) = 0$; if $f(x_0) \ne f(y_0)$, pick one odd-size $H$-orbit $\mathcal{O}^* \subseteq S(x_0, y_0)$ and set $\Psi_k(x_0, y_0) = \mathbf{1}[k \in \mathcal{O}^*]$, then propagate by $G$ (well-defined because $\mathbf{1}[k \in \mathcal{O}^*]$ is $H$-invariant). **QED.**

**Empirical Verification (`probe_alien2.py` `[2A]`):** Over $\mathbb{F}_2$, $\mathcal{M}_{\mathrm{KW}}(f)^G = \emptyset$ for $S_5$ on `MAJ5` (`140` obstructed pairs, e.g. `(00000, 01111)` with orbit `[4]`), `MOD3_5` (`110`, `(00000, 00011)` with `[2]`), `e3_5` (`80`), `e4_5` (`100`), `AND5` (`30`), and for $S_4$ on `CLIQUE3_K4` (`122`, `(000000, 111111)` with `[6]`). Every odd-order subgroup ($C_5$, $C_3$) has `0` obstructed pairs.

### 3.2 Theorem 2B — Universal Kill of Decoupled Isotypic Rank (and Rescue via Coupling!)

For an odd prime $p$ with $2$ primitive mod $p$, $\mathbb{F}_2[C_p] \cong \mathbb{F}_2 \times \mathbb{F}_{2^{p-1}}$ (Maschke's theorem holds since $p$ is odd!). Every $\bar{\Psi} \in \mathcal{M}_{\mathrm{KW}}(f)^{C_p}$ block-diagonalizes into a trivial block $\bar{\Psi}|_{\mathbf{1}}$ over $\mathbb{F}_2$ and a $V_{p-1}$-block $\bar{\Psi}|_{V_{p-1}}$ over $\mathbb{F}_{2^{p-1}}$, with exact total rank $\mathrm{rk}_{\mathbb{F}_2}(\bar{\Psi}) = \mathrm{triv\_rk}(\bar{\Psi}) + (p - 1)\cdot V_{p-1}\text{-rk}(\bar{\Psi})$.

- **Kill (Decoupled Rank Collapse):** If `triv_rk` is left unconstrained (allowing all $2 + (2^p - 2)/p$ orbit indicators in the column space), then:
  - At every non-fixed orbit rep $y = r_b$, multiplying all orbit indicators by the symmetry-breaking masks $\{x_k \oplus y_k\}$ already spans the target on every orbit.
  - At the two fixed points $y \in \{0, \mathbf{1}\}$, orbit indicators solve all odd-weight orbits while at most **one** adapted $V_{p-1}$-vector $v^{(y)} \in \mathbb{F}_{2^{p-1}}^M$ solves all even-weight orbits!
  - Hence $\min_{\bar{\Psi} \in \mathcal{M}_{\mathrm{KW}}(f)^{C_p}} V_{p-1}\text{-rk}(\bar{\Psi}) \le 2$ for *every* odd prime $p$ and *every* $C_p$-invariant $f$ — and on $n = 5$ (`probe_alien2.py` `[2C]`), the **single fixed vector $v = (1, 1, 1, 1, 1, 1)$** solves **all `256 / 256` $C_5$-invariant 5-bit functions** (`V4_F16_rk <= 1`, including Frobenius-symmetric `Tr_GF32_inv` in normal basis!).
  - Symmetrically, forcing `triv_rk == 0` while leaving $V_4$ free only permits the `2 / 256` constant functions (because zero-orbit-sum functions have vanishing odd-weight orbit sums at $y = 0$).

- **Zero-Loss Coupled Rescue (For $\mathrm{NC}^1 / \oplus L/\mathrm{poly}$):** Averaging any rank-$r$ solution $\Psi = \sum_{a=1}^r u_a \otimes v_a \in \mathcal{M}_{\mathrm{KW}}(f)$ over $C_p$ produces $\bar{\Psi} = \sum_{a=1}^r \sum_{g \in C_p} (g\cdot u_a)\otimes(g\cdot v_a)$, where *each* of the $r$ summands projects to rank $\le 1$ on **both** $\mathbf{1}$ (over $\mathbb{F}_2$) and $V_{p-1}$ (over $\mathbb{F}_{2^{p-1}}$)! Hence
  $$\frac{1}{p}\,\mathrm{rk}_{\mathrm{KW}}(f) \;\le\; \mathrm{rk}_{\mathrm{KW}}^{C_p, \max}(f) := \min_{\bar{\Psi} \in \mathcal{M}_{\mathrm{KW}}(f)^{C_p}} \max\!\big(\mathrm{triv\_rk},\; V_{p-1}\text{-rk}\big) \;\le\; \mathrm{rk}_{\mathrm{KW}}(f),$$
  verified cleanly in `[2B]` on `MC3_MAJ5_exact` (`2, 3 <= 4`), `MC4_AND5_fo1` (`5, 4 <= 5`), and `CLIQUE3_K4_fo1` under $C_3/\mathbb{F}_4$ (`11, 9 <= 11`).

### 3.3 Autopsy of Non-Rank $\mathcal{M}_{\mathrm{KW}}(f)$ Invariants (`[2D]`)
- **2D Möbius/ANF Degree & Sparsity:** On heavy fan-out circuits, nonlinear $a_j(x), b_j(y)$ multiply in $(I - K)^{-1}$, blowing `ANF_deg` up to `7` and `ANF_nnz` up to `2433` on `MC4_reconv_n5` ($t = 4$) — *worse* than `CHEAT_MAJ5` (`402`) and `CHEAT_rand5_0` (`326`)!
- **Commutator Rank `rk([Psi_j, Psi_k])`:** The apparent `comm_rk = 0` on `MC3_MAJ5_exact` is an accidental characteristic-2 nilpotency fluke (`0/25` products $\Psi_j \Psi_k$ are nonzero because $V^T U = 0 \pmod 2$), broken immediately by `MC3_AND4_fo1` (`comm_rk = 1`), `MC4_reconv_n5` (`7`), and `CHEAT_MAJ5` (`12`).
- **3-Tensor Rank $\mathrm{trk}_{\mathrm{KW}}(f)$:** Cleanly upgrades Theorem C ($\mathrm{trk}_{\mathrm{KW}}(f) \ge \frac{1}{2}\mathrm{SP}_{\mathbb{F}_2}^{\mathrm{aff}}(f)$ with zero factor-$n$ loss and full $\mathrm{AGL}(n,2)$-invariance), but remains bounded by $2 P_{\mathrm{out}}(C) + 1$ (exponential under general fan-out).

---

## Autopsy 4 (Probe 3): Dual-Number Coupling of Survivors 6 & 7 Over $\mathbb{F}_2[\varepsilon]/(\varepsilon^2)$

### 4.1 Exact Proofs of the Three Structural Unification Theorems

1. **Theorem 3A (Diagonal Unification):** Evaluating Candidate 6's dual-number derivative $\frac{\partial w_j}{\partial x_k} = a_j(x)\frac{\partial b_j}{\partial x_k} \oplus b_j(x)\frac{\partial a_j}{\partial x_k}$ in matrix form gives $(I - D_{\mathbf{a}(x)} N - D_{\mathbf{b}(x)} M)\frac{\partial \mathbf{w}}{\partial x_k} = D_{\mathbf{a}(x)} \boldsymbol{\beta}^{(k)} + D_{\mathbf{b}(x)} \boldsymbol{\alpha}^{(k)}$, which is **identical** to Candidate 7's linear system evaluated at $y = x$! Hence $\Psi_k^{(C)}(x, x) \equiv \frac{\partial C}{\partial x_k}(x)$. Since $\Psi_k^{(C)}(x, x \oplus e_k) \equiv D_{e_k} f(x)$ is uniquely pinned in $\mathcal{M}_{\mathrm{KW}}(f)$, their XOR is Candidate 6's exact input ghost quotient:
   $$\Psi_k^{(C)}(x, x) \oplus \Psi_k^{(C)}(x, x \oplus e_k) \;\equiv\; Q_k^{(C)}(x).$$
   *(Verified 100% identically across all 7 benchmark circuits in `probe_alien2.py` `[3A]`.)*

2. **Theorem 3B (Jacobi Adjugate-Trace 2-Copy Tangent & `psi_anom` Switch):** Because $a(x)b(x) - a(y)b(y) = a(x)(b(x)-b(y)) + b(y)(a(x)-a(y))$ is a universal ring identity (no $v^2 = v$ needed!), Candidate 7's derivation holds identically over $\mathbb{F}_2[\varepsilon]/(\varepsilon^2)$. Since $L = I - K$ is unit lower-triangular ($\det L = 1$, $\mathrm{Tr}(L^{-1}\delta K) = 0$), Schur complement / Jacobi's formula $\det(A + \varepsilon B) = \det(A) + \varepsilon\operatorname{Tr}(\mathrm{adj}(A) B)$ gives
   $$\delta_p \Psi_k^{(C)} = \delta_p \ell_{0,k} + (\delta_p \boldsymbol{\gamma})^T z_k + u^T (\delta_p v_k) + u^T (\delta_p K) z_k, \qquad \sum_{k=0}^{n-1} (x_k \oplus y_k)\,\delta_p \Psi_k^{(C)}(x, y) = \delta_p f_C(x) \oplus \delta_p f_C(y),$$
   where $u^T = \boldsymbol{\gamma}^T L^{-1}$ and $z_k = L^{-1} v_k$. In any circuit without reconvergent nonlinear fan-out (all fan-out-1 circuits AND non-reconvergent fan-out-2 `ISA6_MUX4_fo2`), perturbing any single parameter $p$ reaches each downstream gate along at most one input wire, making $\Psi_k^{(C)}$ multilinear in $p$, so $\delta_p \Psi_k^{(C)} \equiv \Delta_p \Psi_k^{(C)}$ (`psi_anom == 0`). Reconvergent nonlinear fan-out creates quadratic $\delta_p a_r(x)\,\delta_p b_r(y)$ cross-terms killed by $\varepsilon^2 = 0$, switching `psi_anom` sharply nonzero (`22/44` on `MC3_reconv_fo2`, `42/70` on `MC4_reconv_n5`).

3. **Theorem 3C (2-Copy Euler-Integrability & $(4t+1)$-Dimensional Gate-Gauge Lie Algebra):**
   - Perturbing $x_i \mapsto x_i + \varepsilon$ (fixed $y$) in $\sum_k (x_k \oplus y_k)\Psi_k^{(C)}(x, y) = f_C(x) \oplus f_C(y)$ and extracting $\varepsilon^1$ gives $\sum_k (x_k \oplus y_k)\frac{\partial \Psi_k^{(C)}}{\partial x_i}(x, y) = \Psi_i^{(C)}(x, y) \oplus \Psi_i^{(C)}(x, x)$ (verified 100% in `[3B]`).
   - Every $t$-AND circuit has $4t + 1$ independent infinitesimal parameter deformations leaving $\Psi_k^{(C)}(x, y)$ identically unchanged over $\mathbb{F}_2[\varepsilon]/(\varepsilon^2)$: `out_0 -> out_0 + eps` (1), plus at each gate $j \in [t]$: (i) `a_j -> a_j + eps` compensated downstream by `eps * b_j`, (ii) `b_j -> b_j + eps` compensated downstream by `eps * a_j`, (iii) `a_j -> (1 + eps) a_j` compensated by scaling downstream $M_{\bullet, j}, N_{\bullet, j}, \gamma_j$ by $(1+\varepsilon)$, and (iv) `b_j -> (1 + eps) b_j` similarly compensated. Hence
     $$\dim_{\mathbb{F}_2}\!\big(T_C \mathcal{V}_t^{\mathrm{circ}}\big) \;\le\; P(n, t) - (4t + 1) \;=\; t^2 + (2n - 2)t + n.$$

### 4.2 Exact Cause of Death as a `P/poly` Lower Bound (`[3B], [3C]`)

1. **Fatality 3A — Input Ghost Deflection Persists Unchanged in 2 Copies:** Perturbing the input linear layer via $\mathfrak{gl}(n, 2)$ ($x_i \mapsto x_i + \varepsilon x_j, y_i \mapsto y_i + \varepsilon y_j$) produces $x_j \frac{\partial C}{\partial x_i}(x) \oplus y_j \frac{\partial C}{\partial y_i}(y) = x_j(D_{e_i} f \oplus Q_i)(x) \oplus y_j(D_{e_i} f \oplus Q_i)(y)$ because $(x_i + \varepsilon x_j)^2 \ne x_i + \varepsilon x_j$ in $\mathbb{F}_2[\varepsilon]/(\varepsilon^2)$. On `MC3_MAJ5_exact` (`[3B]`), `20/20` dual $\mathfrak{gl}(5,2)$ vectors lie in $\Phi_{\mathrm{KW}}(T_C \mathcal{V}_3^{\mathrm{circ}}) = \Delta(T_C \mathcal{C}_3)$, whereas **`0/20` true Boolean $\mathfrak{gl}(5,2)$ vectors** do!
2. **Fatality 3B — Tangent Dimension & Nilpotency Are Completely Blind to Fan-Out:** In `[3C]`, $\dim(T_C \mathcal{V}_t^{\mathrm{circ}})$ hits the *exact same* polynomial ceiling $t^2 + (2n-2)t + n$ on fan-out-1 chains and heavy reconvergent DAGs (`MC3_AND4_fo1 = 31 == MC3_reconv_fo2 = 31`; `MC4_AND5_fo1 = 53 == MC4_reconv_n5 = 53`), and the nilpotency index $\nu(K) \le \mathrm{depth}_{\mathrm{AND}}(C)$ (`3 == 3`, `4 == 4`) does not distinguish fan-out at all. Meanwhile, the tangent stacked rank `max_dPsi_rk` (`5` vs `27`) still sits inside Cauchy–Binet's exponential doubling envelope ($\le 4^t$), slamming straight back into the Doubling-Ceiling Meta-Law.
