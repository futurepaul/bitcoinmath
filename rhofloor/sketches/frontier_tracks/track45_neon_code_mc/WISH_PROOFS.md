# Track 45 (`Code-MC`) — Complete Proofs of Surviving Theorems & Speculative "Wish Proof" Skeletons

- **Role & Stage:** Neon Explorer #3 (Stage 1 Conceptual Explorer for Track 45: `Code-MC`, branch `track45/neon-code-mc-000067`)
- **Verification Companion:** [`probe_track45.py`](probe_track45.py) (`taskset -c 5 python3 -W error -B probe_track45.py`, exit `0`, `0.61s`, zero warnings)
- **Status Taxonomy:** Every result and proof step is strictly tagged as **`[PROVED / VERIFIED IN PYTHON]`** (complete mathematical proof + verified computationally), **`[FALSIFIED — COUNTEREXAMPLE]`** (killed with an explicit minimal witness), or **`[OPEN WISH LEMMA]`** (exact remaining mathematical gap blocking an unrestricted-depth upgrade).

---

## Part I — Complete Proofs of All Five Surviving Theorems (`[PROVED / VERIFIED IN PYTHON]`)

### Shared Algebraic Setup (Aligned with `000067`, `Track25`, & `ChallengeModel.lean`)

Let $V = \mathbb{F}_2^n$. For any Boolean function $f : V \to \mathbb{F}_2$, the discrete directional derivative along $w \in V$ is $(D_w f)(x) = f(x + w) + f(x)$. If $\deg_{\mathrm{ANF}}(f) \le 3$, then for every $w \in V$, $D_w f$ has $\deg_{\mathrm{ANF}}(D_w f) \le 2$, and its alternating polar bilinear form
$$B_w(u, v) := (D_u D_v D_w f)(0) = T_f(w, u, v)$$
depends only on the symmetric alternating $3$-tensor $T_f : V^3 \to \mathbb{F}_2$ (which vanishes identically whenever two arguments coincide, since $D_u^2 = 0$ over $\mathbb{F}_2$). We write $\mathrm{sympRank}(D_w f) := \mathrm{rank}_{\mathbb{F}_2}(B_w) \in 2\mathbb{N}$.

**Canonical Target Family 1 (Tripartite Division-Algebra Cubics, $n = 3k$):**
Let $T : (\mathbb{F}_2^{3k})^3 \to \mathbb{F}_2$ be any tripartite pure-cubic division-algebra tensor (`IsTripartite k` + `TensorNoZeroDivisors k` as in `PALOMAR-2026-12-11-000067`), specifically $f_k(x, y, z) = \mathrm{tr}_{\mathbb{F}_{2^k}/\mathbb{F}_2}(x y z)$ for $(x, y, z) \in \mathbb{F}_{2^k}^3$. By `000067` (`ParametricCore.lean`, `h_slice_rank`, verified exhaustively in `probe_track45.py` Section 2 for $k = 2, 3$):
$$\forall w \in \mathbb{F}_2^{3k} \setminus \{0\}, \qquad \mathrm{sympRank}(D_w f_k) = 2k.$$

**Canonical Target Family 2 (`tr(det_3)` over $\mathbb{F}_{2^k}$, $n = 9k$):**
Let $g_k(A) = \mathrm{tr}_{\mathbb{F}_{2^k}/\mathbb{F}_2}(\det_3(A))$ on $M_3(\mathbb{F}_{2^k}) \cong \mathbb{F}_2^{9k}$. For any nonzero $W \in M_3(\mathbb{F}_{2^k}) \setminus \{0\}$ of $\mathbb{F}_{2^k}$-rank $r \in \{1, 2, 3\}$:
$$\mathrm{sympRank}(D_W g_k) = \begin{cases} 4k & \text{if } r = 1, \\ 6k & \text{if } r = 2, \\ 8k & \text{if } r = 3. \end{cases}$$
(Indeed, by $\mathrm{GL}_3(\mathbb{F}_{2^k}) \times \mathrm{GL}_3(\mathbb{F}_{2^k})$ invariance, $W$ reduces to $\mathrm{diag}(1,0,0)$ giving $D_W \det_3 = a_{11}a_{22} + a_{12}a_{21}$ of polar rank $4k$; $\mathrm{diag}(1,1,0)$ giving $a_{22}(a_{00}+a_{11}) + a_{02}a_{20} + a_{12}a_{21}$ of polar rank $6k$; or $I_3$ giving $(a_{00}a_{11} + a_{00}a_{22} + a_{11}a_{22}) + a_{01}a_{10} + a_{02}a_{20} + a_{12}a_{21}$ of polar rank $8k$.)

---

### Core Structural Lemma 1 — Universal Maximal-Isotropic Rigidity (`[PROVED / VERIFIED IN PYTHON]`)

**Lemma 1.1 (Maximal-Isotropic Rigidity of High-Slice-Rank 3-Tensors).**
Let $T : V^3 \to \mathbb{F}_2$ be a symmetric alternating $3$-tensor on $V = \mathbb{F}_2^{3k}$ such that $\mathrm{rank}_{\mathbb{F}_2}(B_u) \ge 2k$ for every $u \in V \setminus \{0\}$. Let $U \le V$ be any subspace that is *totally isotropic* for $T$ (i.e., $T(u_1, u_2, u_3) = 0$ for all $u_1, u_2, u_3 \in U$; equivalently $\deg_{\mathrm{ANF}}(f|_U) \le 2$). Then:
1. $\dim_{\mathbb{F}_2}(U) \le 2k$.
2. If $\dim_{\mathbb{F}_2}(U) = 2k$, then for **every** $w \in V \setminus U$, the restricted alternating form $B_w|_{U \times U}$ is nondegenerate:
   $$\mathrm{rank}_{\mathbb{F}_2}(B_w|_{U \times U}) = 2k.$$

**Proof.**
For any alternating bilinear form $B$ of rank $2r$ on a vector space $V$ of dimension $N$, $\dim \ker(B) = N - 2r$, and modulo $\ker(B)$ the induced nondegenerate symplectic form on $\mathbb{F}_2^{2r}$ has maximal totally isotropic dimension $r$; hence every totally isotropic subspace $W \le V$ for $B$ satisfies $\dim W \le (N - 2r) + r = N - r$.

1. If $U \neq \{0\}$, pick any $u \in U \setminus \{0\}$. Since $T|_{U^3} = 0$, $B_u(v_1, v_2) = T(u, v_1, v_2) = 0$ for all $v_1, v_2 \in U$, so $U$ is totally isotropic for $B_u$. Because $\mathrm{rank}(B_u) \ge 2k$, we get $\dim U \le 3k - k = 2k$.
2. Suppose $\dim U = 2k$ and $w \in V \setminus U$. Assume for contradiction that $\mathrm{rank}(B_w|_{U \times U}) < 2k$. Since $\dim U = 2k$, there exists a nonzero $u \in \ker(B_w|_{U \times U}) \le U$, i.e., $T(w, u, v) = B_w(u, v) = 0$ for all $v \in U$. Set $U' := U + \mathbb{F}_2 w$; since $w \notin U$, $\dim U' = 2k + 1$. Check $B_u$ on $U' \times U'$:
   - For $v_1, v_2 \in U$: $B_u(v_1, v_2) = T(u, v_1, v_2) = 0$ (since $T|_{U^3} = 0$).
   - For $v \in U$: $B_u(w, v) = T(u, w, v) = T(w, u, v) = B_w(u, v) = 0$ (by symmetry of $T$ and choice of $u$).
   - $B_u(w, w) = 0$ (since $B_u$ is alternating).
   Thus $U'$ is a $(2k + 1)$-dimensional totally isotropic subspace for $B_u$, contradicting $\dim U' \le 3k - k = 2k$. $\blacksquare$

**Lemma 1.2 (Exact Maximal Isotropic Dimension $6k$ for $\mathrm{tr}(\det_3)$ over $\mathbb{F}_{2^k}$).**
Every totally isotropic subspace $U \le M_3(\mathbb{F}_{2^k}) \cong \mathbb{F}_2^{9k}$ for $T_{g_k}$ satisfies $\dim_{\mathbb{F}_2}(U) \le 6k$.

**Proof.**
Assume for contradiction $\dim_{\mathbb{F}_2}(U) \ge 6k + 1$. For any $u \in U \setminus \{0\}$, $U$ is totally isotropic for $B_u$, so $6k + 1 \le \dim U \le 9k - \frac{1}{2}\mathrm{rank}(B_u)$, forcing $\mathrm{rank}(B_u) \le 6k - 2$. Since $\mathrm{rank}(B_u) \in \{4k, 6k, 8k\}$, every nonzero $u \in U$ must have $\mathbb{F}_{2^k}$-rank $1$. However, the total number of rank-$1$ matrices in $M_3(\mathbb{F}_{2^k})$ is
$$\frac{(2^{3k} - 1)^2}{2^k - 1} = (2^{2k} + 2^k + 1)(2^{3k} - 1) < 2^{5k + 1} \le 2^{6k} < 2^{6k + 1} - 1 \le |U \setminus \{0\}|,$$
a contradiction for every $k \ge 1$. $\blacksquare$

---

### Core Structural Lemma 2 — 10-Line Shortened $q$-ary Plotkin Bound for Additive Codes (`[PROVED / VERIFIED IN PYTHON]`)

**Lemma 2.1 (Shortened Additive $\mathbb{F}_2$-Linear Plotkin Bound in $(\mathbb{F}_2^b)^m$).**
Let $b \ge 1$, $q = 2^b$, and let $\mathcal{C} \le (\mathbb{F}_2^b)^m$ be an $\mathbb{F}_2$-linear subspace of $\mathbb{F}_2$-dimension $K$ such that every nonzero codeword $c \in \mathcal{C} \setminus \{0\}$ has block-Hamming weight $\mathrm{wt}_q(c) := |\{i \in [m] : c_i \neq 0\}| \ge d \ge 1$. Set $n' := \min\big(m, \lfloor (q d - 1)/(q - 1) \rfloor\big)$ and $s := m - n'$. Then:
$$2^{\max(0, K - b s)} \cdot \big(q d - (q - 1) n'\big) \le q d.$$
In particular, since $q d - (q - 1) n' \ge 1$:
$$b m \ge K + b \left\lfloor \frac{q d - 1}{q - 1} \right\rfloor - \lfloor \log_2(q d) \rfloor.$$

**Proof.**
Consider the $\mathbb{F}_2$-linear projection $\pi : \mathcal{C} \to (\mathbb{F}_2^b)^s$ onto the first $s$ block coordinates, and let $\mathcal{C}_0 := \ker(\pi)$ viewed inside $(\mathbb{F}_2^b)^{n'}$. By rank-nullity over $\mathbb{F}_2$, $\dim_{\mathbb{F}_2}(\mathcal{C}_0) \ge \max(0, K - b s)$, so $M_0 := |\mathcal{C}_0| \ge 2^{\max(0, K - b s)}$. Every nonzero codeword in $\mathcal{C}_0$ still has block weight $\ge d$, so
$$\sum_{c \in \mathcal{C}_0} \mathrm{wt}_q(c) \ge (M_0 - 1) d.$$
On the other hand, for each coordinate $i \in [n']$, the evaluation map $e_i : \mathcal{C}_0 \to \mathbb{F}_2^b$ is $\mathbb{F}_2$-linear; its image size divides $q = 2^b$ (so $|e_i(\mathcal{C}_0)| \le q$), whence $|\ker(e_i)| = M_0 / |e_i(\mathcal{C}_0)| \ge M_0 / q$. Thus at most $\frac{q - 1}{q} M_0$ codewords in $\mathcal{C}_0$ are nonzero at block $i$. Summing over $i \in [n']$:
$$(M_0 - 1) d \le \sum_{c \in \mathcal{C}_0} \mathrm{wt}_q(c) \le \frac{q - 1}{q} n' M_0.$$
Multiplying by $q$ and rearranging yields $M_0 (q d - (q - 1) n') \le q d$. Since $q d - (q - 1) n' \ge 1$, this gives $2^{\max(0, K - b s)} \le q d$, whence $K - b s \le \lfloor \log_2(q d) \rfloor$. When $m \ge n' = \lfloor (q d - 1)/(q - 1) \rfloor$, $s = m - n'$ directly yields $b m \ge K + b n' - \lfloor \log_2(q d) \rfloor$. (When $m < n'$, $s = 0$ immediately forces $K \le \lfloor \log_2(q d) \rfloor$, which in our applications either yields $m_2 \ge 3k - \lfloor \log_2(4k) \rfloor$ with $m_1 \ge k$, giving $m_1 + m_2 \ge 4k - \lfloor \log_2(4k) \rfloor$, or in the global $\mathbb{F}_8$ case $3k \le \lfloor \log_2(8k) \rfloor$ which is impossible for all $k \ge 2$ and holds trivially at $k = 1$ since $m_1 \ge 1$.) $\blacksquare$

---

### Theorem 1 — Bilinear-Linear Depth-2 (`Quad × Lin` Depth-2) Single-Output Beyond-`n-1` Theorem (`[PROVED / VERIFIED IN PYTHON]`)

**Model (`BilinearLinearDepth2`).** A depth-$2$ `MCCircuit` with $m_1$ Layer-$1$ gates $g_i = a_i \cdot b_i$ ($a_i, b_i$ affine on $\mathbb{F}_2^n$) and $m_2$ Layer-$2$ gates $h_j = Q_j \cdot \ell_j$ where $Q_j$ is an affine combination of primary inputs and $g_1, \dots, g_{m_1}$ and $\ell_j$ is affine on primary inputs; $m = m_1 + m_2$.

**Theorem 1 (Code-MC Transfer for Bilinear-Linear Depth-2 Cubics).**
Let $f : \mathbb{F}_2^{3k} \to \mathbb{F}_2$ have $\deg_{\mathrm{ANF}}(f) \le 3$ and $\mathrm{sympRank}(D_w f) \ge 2k$ for all $w \in \mathbb{F}_2^{3k} \setminus \{0\}$ (e.g., $f_k(x, y, z) = \mathrm{tr}_{\mathbb{F}_{2^k}/\mathbb{F}_2}(x y z)$ for any $k \ge 1$). Let $C$ be any Bilinear-Linear Depth-2 `MCCircuit` computing $f$ with $(m_1, m_2)$ gates ($m = m_1 + m_2$). Then:
1. **(Slice-Rank Floor & External Code at $m_2 = k$):** $m_2 \ge k$. Moreover, if $m_2 = k$, then $C$ induces a binary linear code $\mathcal{C}_{\mathrm{ext}} \le \mathbb{F}_2^{m_1}$ with parameters $[m_1, k, \ge k]_2$.
2. **(Internal $\mathbb{F}_4$-Additive / Simplex Code):** For every $m_2 \in [k, 3k - 1]$, $C$ induces an injective $\mathbb{F}_2$-linear additive code $\mathcal{C}_4 = \Theta(U) \le (\mathbb{F}_2^2)^{m_1}$ of $\mathbb{F}_2$-dimension $K = \dim U \ge 3k - m_2$ and minimum $\mathbb{F}_4$-block weight $d_4 \ge k$; equivalently, its Simplex lift $\Theta_3(U) \le \mathbb{F}_2^{3 m_1}$ is an even-weight binary linear code with parameters $[3 m_1, \ge 3k - m_2, \ge 2k]_2$.
3. **(10-Line Elementary All-$k$ Beyond-`n-1` Theorem):** For every $k \ge 1$,
   $$2 m_1 + m_2 \ge 3k + 2\left\lfloor \frac{4k - 1}{3} \right\rfloor - \lfloor \log_2 k \rfloor - 2 \ge \frac{17}{3} k - \lfloor \log_2 k \rfloor - 4,$$
   and adding $m_2 \ge k$ gives
   $$m_1 + m_2 \ge \frac{10}{3} k - \frac{1}{2} \lfloor \log_2 k \rfloor - 2 = \frac{10}{9} n - O(\log n) \quad (\text{strictly beating } n - 1 = 3k - 1 \text{ for all } k \ge 5).$$
4. **(Exact Concrete Ladder & Asymptotic Hierarchy):** Combining (1), (2), $\mathbb{F}_4$-Hamming sphere packing, binary residual codes, Elias–Bassalygo, and Aaltonen's $\mathbb{F}_4$-MRRW1 yields:
   - Concrete beyond-$(n - 1)$ for **every $k \ge 3$**: $k = 2 \implies m \ge 5$ (exact); $k = 3 \implies m \ge 9 > 8$ (exact!); $k = 4 \implies m \ge 12 > 11$; $k = 7 \implies m \ge 22 > 20$; $k = 12 \implies m \ge 38 > 35$.
   - Asymptotics: $3.25729 k = 1.08576 n$ ($\mathbb{F}_4$-Hamming), $3.33333 k = 1.11111 n$ (Shortened $\mathbb{F}_4$-Plotkin), $3.35175 k = 1.11725 n$ (Binary MRRW1 on $\Theta_3$), $3.45494 k = 1.15165 n$ ($\mathbb{F}_4$-Elias–Bassalygo), and $3.57114 k = 1.19038 n$ ($\mathbb{F}_4$-MRRW1 / Aaltonen).
5. **(Bonus Corollary on $\mathrm{tr}(\det_3)$ over $\mathbb{F}_{2^k}$, $n = 9k$):** Using Lemma 1.2 ($m_2 \ge 3k$) and $d_4 \ge 2k$, $\mathbb{F}_4$-Elias–Bassalygo yields $m_1 + m_2 \ge 9.02059 k = 1.00229 n > n - 1$ and $\mathbb{F}_4$-MRRW1 yields $m_1 + m_2 \ge 9.16185 k = 1.01798 n > n - 1$.

**Proof.**
Absorb affine constants/linear parts into degree $\le 2$: writing $a_i, b_i, \ell_j$ for the homogeneous linear parts of the gate inputs and $Q_j \equiv \sum_{i=1}^{m_1} M_{j, i} a_i b_i \pmod{\deg \le 1}$, the output $f$ satisfies
$$f \equiv \sum_{j=1}^{m_2} Q_j \ell_j = \sum_{i=1}^{m_1} a_i b_i c_i \pmod{\deg \le 2}, \qquad c_i := \sum_{j=1}^{m_2} M_{j, i} \ell_j \in \mathrm{span}(\ell_1, \dots, \ell_{m_2}).$$
Let $\Lambda : \mathbb{F}_2^{3k} \to \mathbb{F}_2^{m_2}$ be $\Lambda(w) = (\ell_1(w), \dots, \ell_{m_2}(w))$ and set $U := \ker(\Lambda)$, so $\dim U = 3k - \mathrm{rank}(\Lambda) \ge 3k - m_2$.

- **Proof of (1):** On $U$, every $\ell_j|_U = 0$, so $f|_U$ has degree $\le 2$, meaning $T_f|_{U^3} = 0$. By Lemma 1.1(1), $\dim U \le 2k$, hence $m_2 \ge \mathrm{rank}(\Lambda) = 3k - \dim U \ge k$. If $m_2 = k$, then $\dim U = 2k$, and for any $w \in \mathbb{F}_2^{3k}$ and $u, v \in U$, all terms $(D_w Q_j) \ell_j$ vanish on $U \times U$, leaving
  $$B_w(u, v) = \sum_{j=1}^k \ell_j(w) B_{Q_j}(u, v) = \sum_{i=1}^{m_1} c_i(w) B_{g_i}(u, v).$$
  Since $\mathrm{rank}(B_{g_i}|_{U \times U}) \le 2$, Lemma 1.1(2) implies $2k = \mathrm{rank}(B_w|_{U \times U}) \le 2 \cdot \mathrm{wt}(c_1(w), \dots, c_{m_1}(w))$ for every $w \notin U$. As $w \mapsto (c_1(w), \dots, c_{m_1}(w))$ factors through $\mathbb{F}_2^{3k}/U \cong \mathbb{F}_2^k$, its image $\mathcal{C}_{\mathrm{ext}} \le \mathbb{F}_2^{m_1}$ is a $[m_1, k, \ge k]_2$ binary linear code.
- **Proof of (2):** For any $w \in U \setminus \{0\}$, $c_i(w) = 0$ for all $i \in [m_1]$. Differentiating $a_i b_i c_i$ along $w$ yields
  $$D_w(a_i b_i c_i) = (a_i(w) b_i + b_i(w) a_i + a_i(w) b_i(w)) c_i \equiv (a_i(w) b_i + b_i(w) a_i) c_i \pmod{\deg \le 1}.$$
  This quadratic has polar rank $0$ when $(a_i(w), b_i(w)) = (0, 0)$, and polar rank $\le 2$ otherwise. By subadditivity of alternating rank,
  $$2k \le \mathrm{sympRank}(D_w f) \le 2 \cdot \big|\{i \in [m_1] : (a_i(w), b_i(w)) \neq (0, 0)\}\big| = 2 \cdot \mathrm{wt}_4(\Theta(w)),$$
  where $\Theta(w) := ((a_1(w), b_1(w)), \dots, (a_{m_1}(w), b_{m_1}(w))) \in (\mathbb{F}_2^2)^{m_1}$. Hence $\Theta$ is injective on $U$ with $d_4 \ge k$. Lifting each block $(u, v) \in \mathbb{F}_2^2$ via the $[3, 2, 2]_2$ Simplex map $(u, v) \mapsto (u, v, u + v) \in \mathbb{F}_2^3$ maps weight-$0$ blocks to weight $0$ and nonzero blocks to weight $2$, yielding an even-weight $[3 m_1, \dim U, \ge 2k]_2$ binary linear code $\Theta_3(U)$.
- **Proof of (3), (4), (5):** Apply Lemma 2.1 with $b = 2, q = 4, K = 3k - m_2, d = k$ directly to $\Theta(U)$ (note: when $m_2 \ge 3k$, $m_1 + m_2 \ge 3k + m_1$ and the global $\mathbb{F}_8$ bound from Theorem 2 forces $m_1 \ge \frac{15}{7} k - O(\log k)$, so $m_1 + m_2 \ge \frac{36}{7} k \gg \frac{10}{3} k$). Concrete finite-$k$ bounds, $\mathbb{F}_4$-Hamming, $\mathbb{F}_4$-Elias–Bassalygo, $\mathbb{F}_4$-MRRW1 (Aaltonen 1990), and the $\mathrm{tr}(\det_3)$ corollary follow directly by substituting the respective code parameters (verified in `probe_track45.py` Section 4). $\blacksquare$

---

### Theorem 2 — Full `IsDeg3Program` Depth-2 Collapse (`Pf(Q + R) = 0`) & Beyond-`n-1` Theorem (`[PROVED / VERIFIED IN PYTHON]`)

**Model (`IsDeg3Program` Depth-2).** Any depth-$2$ `MCCircuit` (`mcCircuit_multDepth C ≤ 2`) in which every wire has ANF degree $\le 3$ (`IsDeg3Program C.prog`), explicitly allowing **arbitrary quadratic $\times$ quadratic Layer-2 gates** $h_j = (\ell_j + Q_j)(r_j + R_j)$ whenever $\deg_{\mathrm{ANF}}(h_j) \le 3$.

**Lemma 2.2 (Universal `Pf(Q + R) = 0` Gate-Collapse Lemma).**
Let $Q, R : \mathbb{F}_2^n \to \mathbb{F}_2$ be homogeneous quadratic polynomials (viewed in $\Lambda^2((\mathbb{F}_2^n)^*)$) such that $\deg_{\mathrm{ANF}}(Q \cdot R) \le 3$ (equivalently $Q \wedge R = 0 \in \Lambda^4((\mathbb{F}_2^n)^*)$). Then for any affine forms $\ell, r$, the product $h = (\ell + Q)(r + R)$ collapses modulo $\deg \le 2$ as follows:
1. **(Type-A, $\max(\mathrm{rank}(Q), \mathrm{rank}(R)) \ge 6$ or $Q \in \{0, R\}$ or $R = 0$):** Either $R \in \{0, Q\}$ or $Q \in \{0, R\}$, so $h \equiv Q^* \cdot \tilde{\ell} \pmod{\deg \le 2}$ for a single $Q^* \in \{Q, R\}$ and a single linear form $\tilde{\ell} \in \{\ell, r, \ell + r\}$.
2. **(Type-B, $\mathrm{rank}(Q) = \mathrm{rank}(R) = 4$ with $Q \neq R$):** $Q$ and $R$ share the same $4$-dimensional support $S_4 \le (\mathbb{F}_2^n)^*$, their sum satisfies $\mathrm{rank}(Q + R) = 2$ (say $Q + R \equiv a b \pmod{\deg \le 1}$), and there exist linear forms $u, v$ such that
   $$h \equiv Q \cdot (\ell + r) + (Q + R) \cdot (\ell + u + v) \pmod{\deg \le 2}.$$
3. **(Type-B, $\mathrm{rank}(Q) = 2$, $Q = a b$, $R \notin \{0, Q\}$):** $R \equiv c Q + a u + b v \pmod{\deg \le 1}$, and
   $$h \equiv R \cdot \ell + Q \cdot (r + u + v) \pmod{\deg \le 2}.$$

**Proof.**
Since $\deg_{\mathrm{ANF}}(Q R) \le 3$, the degree-$4$ exterior part vanishes: $Q \wedge R = 0 \in \Lambda^4$.
- **Case 1 ($\mathrm{rank}(Q) \ge 6$):** By Cartan/Lefschetz injectivity (`Track 35`, $s = 1$ Koszul rigidity of $\Lambda^2 \wedge \Lambda^2 \to \Lambda^4$), $Q \wedge R = 0 \implies R \in \{0, Q\}$. If $R = 0$, $h = Q r + \ell r$; if $R = Q$, $h = (\ell + Q)(r + Q) = Q(\ell + r + 1) + \ell r$ (using $Q^2 = Q$ over $\mathbb{F}_2$). By symmetry the same holds if $\mathrm{rank}(R) \ge 6$.
- **Case 2 ($\mathrm{rank}(Q) = \mathrm{rank}(R) = 4$):** Write $Q = e_1 \wedge e_2 + e_3 \wedge e_4$ on its $4$-dim support $S_4 = \mathrm{span}(e_1, e_2, e_3, e_4)$, pick a complement $(\mathbb{F}_2^n)^* = S_4 \oplus W$, and decompose $R = R_0 + R_1 + R_2 \in \Lambda^2(S_4) \oplus (S_4 \wedge W) \oplus \Lambda^2(W)$. Since $\Lambda^4(S_4 \oplus W)$ splits as a direct sum across $(S_4, W)$-bidegrees:
  - $Q \wedge R_2 = 0$ in $\Lambda^2(S_4) \wedge \Lambda^2(W) \implies R_2 = 0$ (as $Q \neq 0$).
  - Writing $R_1 = \sum_t \alpha_t \wedge w_t$ with $\{w_t\} \subset W$ linearly independent, $Q \wedge R_1 = 0$ forces $Q \wedge \alpha_t = 0 \in \Lambda^3(S_4)$ for every $t$. Because $Q$ is nondegenerate on $S_4$, $\alpha \mapsto Q \wedge \alpha : S_4 \to \Lambda^3(S_4)$ is an isomorphism (mapping $e_1, e_2, e_3, e_4$ to the $4$ distinct basis $3$-blades), forcing $\alpha_t = 0$, hence $R_1 = 0$.
  Thus $Q, R \in \Lambda^2(S_4)$. On $\Lambda^2(S_4)$, the Pfaffian satisfies the polarization identity
  $$\mathrm{Pf}(Q + R) = \mathrm{Pf}(Q) + \mathrm{Pf}(R) + \mathrm{coeff}_{e_1 \wedge e_2 \wedge e_3 \wedge e_4}(Q \wedge R) = 1 + 1 + 0 = 0 \pmod 2.$$
  Since $Q \neq R$, $P := Q + R$ has $\mathrm{rank}(P) = 2$, so $P \equiv a b \pmod{\deg \le 1}$. Moreover $Q \wedge P = Q \wedge (Q + R) = 0$, so $Q \equiv c' a b + a u + b v \pmod{\deg \le 1}$ (by Case 3 below), whence $Q \cdot P \equiv (a u + b v) a b = a b(u + v) \pmod{\deg \le 2}$. Expanding $h = (\ell + Q)(r + Q + P)$ gives $h \equiv Q(\ell + r) + P(\ell + u + v) \pmod{\deg \le 2}$.
- **Case 3 ($\mathrm{rank}(Q) = 2$, $Q = a b$):** Decompose $R = R_0 + R_1 + R_2$ with respect to $S_2 = \mathrm{span}(a, b) \oplus W$. Then $(a \wedge b) \wedge R_2 = 0 \implies R_2 = 0$, so $R \equiv c Q + a u + b v \pmod{\deg \le 1}$. Multiplying over $\mathbb{F}_2$ gives $Q \cdot R \equiv c a b + a b(u + v) \equiv Q(u + v) \pmod{\deg \le 2}$, hence $h = (\ell + Q)(r + R) \equiv R \ell + Q(r + u + v) \pmod{\deg \le 2}$. $\blacksquare$

**Theorem 2 (Trilinear Collapse & Full `IsDeg3Program` Depth-2 Beyond-`n-1` Bound).**
Let $C$ be **any** `IsDeg3Program` Depth-2 `MCCircuit` computing a cubic $f : \mathbb{F}_2^{3k} \to \mathbb{F}_2$ with $\mathrm{sympRank}(D_w f) \ge 2k$ for all $w \neq 0$, having $m_1$ Layer-$1$ gates and $m_2 = m_{2A} + m_{2B}$ Layer-$2$ gates. Then:
1. **(Zero-Overhead Trilinear Collapse):** Because $Q, R, Q + R \in \mathrm{span}(g_1, \dots, g_{m_1}) \pmod{\deg \le 1}$, Lemma 2.2 yields linear forms $L_1, \dots, L_{m_1}$ lying in a subspace of dimension $\le m_{2A} + 2 m_{2B}$ such that
   $$f \equiv \sum_{i=1}^{m_1} a_i b_i L_i \pmod{\deg \le 2}.$$
2. **(Global $\mathbb{F}_8$-Additive Trilinear-Rank Floor):** The map $\Psi(w) = ((a_i(w), b_i(w), L_i(w)))_{i=1}^{m_1} \in (\mathbb{F}_2^3)^{m_1}$ is an injective $\mathbb{F}_2$-linear additive $\mathbb{F}_8$-code of $\mathbb{F}_2$-dimension $3k$ and minimum $\mathbb{F}_8$-weight $d_8 \ge k$ (equivalently a doubly-even $[7 m_1, 3k, \ge 4k]_2$ binary code). By Lemma 2.1 ($b = 3, q = 8$), $\mathbb{F}_8$-Elias–Bassalygo, and $\mathbb{F}_8$-MRRW1:
   $$m_1 \ge \frac{15}{7} k - O(\log k) \approx 2.14286 k \quad (\text{Plotkin}), \qquad 2.16586 k \quad (\text{EB}), \qquad 2.24134 k \quad (\text{Aaltonen MRRW1}).$$
3. **(Combined Full `IsDeg3Program` Depth-2 Lower Bound):** Setting $s := m_{2A} + 2 m_{2B}$, Lemma 1.1 gives $s \ge k$, and on $U_{\mathrm{full}} := \ker(\{\tilde{\ell}_j\} \cup \{\tilde{c}_j : j \in B\})$ ($\dim U_{\mathrm{full}} \ge 3k - s$), $\Theta(U_{\mathrm{full}}) \le (\mathbb{F}_2^2)^{m_1}$ is an $\mathbb{F}_4$-additive code of dimension $\ge 3k - s$ and distance $d_4 \ge k$. Since $m_2 = m_{2A} + m_{2B} = s - m_{2B} \ge s/2$, minimizing $m_1(s) + s/2$ over $s \in [k, 3k]$ yields:
   - Shortened $\mathbb{F}_4 + \mathbb{F}_8$ Plotkin: $m_1 + m_2 \ge \frac{17}{6} k - O(\log k) \approx 2.83333 k$;
   - $\mathbb{F}_4 + \mathbb{F}_8$ Elias–Bassalygo: $m_1 + m_2 \ge 2.92288 k - O(\log k)$;
   - $\mathbb{F}_4 + \mathbb{F}_8$ MRRW1 (Aaltonen 1990): **$m_1 + m_2 \ge 3.05733 k - o(k) = 1.01911 n - o(n) > n - 1$!**

**Proof.**
In (2), for any $w \neq 0$, $D_w(a_i b_i L_i) \equiv a_i(w) b_i L_i + b_i(w) a_i L_i + L_i(w) a_i b_i \pmod{\deg \le 1}$. If $(a_i(w), b_i(w), L_i(w)) = (0,0,0)$ this is $0$; otherwise, say $a_i(w) = 1$, it equals $(b_i + L_i(w) a_i)(L_i + b_i(w) a_i) \pmod{\deg \le 1}$, which has polar rank $\le 2$. Hence $2k \le \mathrm{sympRank}(D_w f) \le 2 \cdot \mathrm{wt}_8(\Psi(w))$, giving $d_8 \ge k$. Applying Lemma 2.1 with $b = 3, q = 8, K = 3k, d = k$ gives $3 m_1 \ge 3k + 3\lfloor (8k-1)/7 \rfloor - \lfloor \log_2(8k) \rfloor$, i.e., $m_1 \ge \frac{15}{7} k - O(\log k)$. Part (3) combines this global $m_1$ floor with the $\mathbb{F}_4$-code on $U_{\mathrm{full}}$ (verified to 5 digits in `probe_track45.py` Section 4). $\blacksquare$

---

### Theorem 3 — General Depth-2 (`mcCircuit_multDepth C ≤ 2`, Unrestricted Degree / Full Degree-4 Cancellation) (`[PROVED / VERIFIED IN PYTHON]`)

**Theorem 3 (Layer-1 Derivative-Kernel Code & Exact Depth-2 Optimality on `tr_F4(xyz)`).**
Let $C$ be an **arbitrary** depth-$2$ `MCCircuit` (`mcCircuit_multDepth C ≤ 2`, ZERO degree restriction; arbitrary degree-$4$ cancellation $\sum_{j \in O} Q_j \wedge R_j = 0$ allowed!) computing $f : \mathbb{F}_2^{3k} \to \mathbb{F}_2$ with $\mathrm{sympRank}(D_w f) \ge 2k$ for all $w \neq 0$.
1. **(Layer-1 Derivative-Kernel Code):** Let $W_1 := \bigcap_{i=1}^{m_1} (\ker a_i \cap \ker b_i) \le \mathbb{F}_2^{3k}$ ($\dim W_1 \ge 3k - 2 m_1$). For every $w \in W_1$, $D_w g_i = 0$ identically for all $i \in [m_1]$, so $D_w Q_j = D_w R_j = 0$ and **$D_w(Q_j R_j) = 0$ identically** for all $j \in [m_2]$! Consequently,
   $$D_w f \equiv \sum_{j \in O} (\ell_j(w) R_j + r_j(w) Q_j) = \sum_{i=1}^{m_1} \Phi(w)_i \, g_i \pmod{\deg \le 1},$$
   so $\Phi(W_1) \le \mathbb{F}_2^{m_1}$ is a genuine binary linear code with parameters **$[m_1, \ge 3k - 2 m_1, \ge k]_2$**, forcing
   $$m_1 \ge \left\lceil \frac{3k - 1}{2} \right\rceil.$$
2. **(Exact General Depth-2 Optimality at $k = 2$):** Every general depth-$2$ circuit computing $f_2(x, y, z) = \mathrm{tr}_{\mathbb{F}_4/\mathbb{F}_2}(x y z)$ requires $m_1 \ge 3$ and $m_2 \ge 2$, hence **$\mathrm{MC}_{\mathrm{depth} \le 2}(f_2) = 5$ exact**!
3. **(Koszul-Trivial Collapse via `Track 39`):** Whenever $\mathrm{span}(Q_j : j \in O)$ has minimum nonzero symplectic rank $\ge 2|O| + 2$, `Track 39` ($\Lambda^2 \wedge \Lambda^2 \to \Lambda^4$ multi-form Koszul rigidity) forces any degree-$4$ syzygy $\sum_{j \in O} Q_j \wedge R_j = 0$ to be symmetric-Koszul-trivial ($R_j = \sum_{i \in O} A_{j,i} Q_i$ with $A = A^T$), whence $\sum_{j \in O} Q_j R_j = \sum_{j \in O} A_{j,j} Q_j$ has degree $\le 2$ (zero cubic contribution!) and the circuit collapses to Bilinear-Linear Depth-2 (Theorem 1, $\ge 3.571 k$).

**Proof.**
(1) If $m_1 \le \lfloor (3k - 2)/2 \rfloor$, then $3k - 2 m_1 \ge 2$, so the binary code $[m_1, 3k - 2 m_1, \ge k]_2$ violates Griesmer's 2-term bound $m_1 \ge k + \lceil k/2 \rceil = \lceil 3k/2 \rceil > \lfloor (3k - 2)/2 \rfloor$.
(2) At $k = 2$, (1) gives $m_1 \ge 3$. If $m_2 = 1$, then $f_2 \equiv h_1 \pmod{\deg \le 2}$ has $\deg(h_1) \le 3$, so Lemma 2.2 applies to $h_1$: Type-A gives $\deg(f_2|_{\ker \tilde{\ell}_1}) \le 2$ (contradicting `0` 5-dim isotropic subspaces of $f_2$), Type-B rank-$2$ has cubic support in $\le 5$ vars or $\mathrm{rank}(B_w) \le 2$ on $\ker(a, b, \ell)$, and Type-B rank-$4$ has `min_w sympRank(D_w h_1) ≤ 2` across all $256$ affine shifts of $(\ell, r)$ (exhaustively verified in `probe_track45.py` Section 4: at most $56/63$ directions have rank $4$, since $Q + R$ has rank $2$). Thus $m_2 \ge 2$ and $m_1 + m_2 \ge 5$, matching our explicit $5$-AND witness.
(3) Direct expansion over $\mathbb{F}_2$: $\sum_{j} Q_j (\sum_i A_{j,i} Q_i) = \sum_j A_{j,j} Q_j^2 + \sum_{i < j} (A_{i,j} + A_{j,i}) Q_i Q_j = \sum_j A_{j,j} Q_j$. $\blacksquare$

---

### Theorem 4 — Unrestricted Arbitrary-Depth `MC` Upgrades via Walsh 2-Adic Divisibility + Prefix Extraction (`[PROVED / VERIFIED IN PYTHON]`)

**Lemma 4.1 (5-Line Walsh 2-Adic Divisibility for Unrestricted `MCCircuit`).**
For any Boolean function $g : \mathbb{F}_2^n \to \mathbb{F}_2$ computed by an unrestricted `MCCircuit` of size $m$ (or a `B2Circuit` with $m$ nonlinear gates), and every $a \in \mathbb{F}_2^n$:
$$2^{n - m} \;\Big|\; W_g(a) := \sum_{x \in \mathbb{F}_2^n} (-1)^{g(x) + \langle a, x \rangle} \qquad (\text{convention: } 2^t = 1 \text{ if } t \le 0).$$

**Proof.**
Induction on $m$. Base $m = 0$: $g$ is affine, so $W_g(a) \in \{0, \pm 2^n\}$, divisible by $2^n$. Step $m \ge 1$: let Gate $0$ be $g_0 = \ell_0 \cdot r_0$. If $\ell_0$ is constant, Gate $0$ is affine and eliminated in $m - 1$ gates (giving $2^{n - (m - 1)} \mid W_g(a)$, stronger). Otherwise, partitioning $\mathbb{F}_2^n$ into the two affine hyperplanes $H_0 = \{\ell_0 = 0\}$ and $H_1 = \{\ell_0 = 1\}$ (each isomorphic to $\mathbb{F}_2^{n - 1}$), on both $H_0$ and $H_1$ Gate $0$ becomes affine and is eliminated, leaving $(m - 1)$-AND circuits on $n - 1$ variables for $g|_{H_0}$ and $g|_{H_1}$. By the induction hypothesis, $2^{(n - 1) - (m - 1)} = 2^{n - m}$ divides both hyperplane Walsh sums, hence divides their sum $W_g(a)$. $\blacksquare$

**Theorem 4 (Unrestricted Arbitrary-Depth Upgrades on `Track 38`'s `beyondSharpTarget D r` & Single-Output `tr(xyz)`).**
1. **Strictly Beating Track 38 (`D + r - 1`) by $+(r - 2)$ on `beyondSharpTarget D r`:**
   For every $D \ge 2$ and $r \ge 2$, let $F_{D, r} : \mathbb{F}_2^{(D - 2) + 2r} \to \mathbb{F}_2^r$ be Track 38's `beyondSharpTarget D r`: $F_{D, r}(x, u, v) = (\bigwedge_{t < D - 2} x_t) \cdot (u \cdot_{\mathrm{GF}(2^r)} v)$. Then every **unrestricted arbitrary-depth** `MCCircuit` (and `B2Circuit` counting nonlinear gates) computing $F_{D, r}$ satisfies
   $$\mathrm{MC}(F_{D, r}) \ge D + 2r - 3,$$
   strictly beating Boyar–Find ($D + r - 2$) by $+(r - 1)$ and Track 38 ($D + r - 1$) by $+(r - 2)$ for all $r \ge 3$!
2. **Unrestricted Arbitrary-Depth Floor on Single-Output `tr(xyz)`:**
   For every $k \ge 1$, every unrestricted arbitrary-depth `MCCircuit` (and `B2Circuit`) computing $f_k(x, y, z) = \mathrm{tr}_{\mathbb{F}_{2^k}/\mathbb{F}_2}(x y z)$ on $n = 3k$ variables satisfies
   $$\mathrm{MC}(f_k) \ge 2k.$$

**Proof.**
1. For any nonzero output mask $c \in \mathbb{F}_2^r \setminus \{0\}$, $c \cdot F_{D, r}(x, u, v) = 0$ on all $2^{D - 2} - 1$ prefix settings $x \neq (1, \dots, 1)$ (contributing $+2^{2r}$ each to $W_{c \cdot F}(0)$). On $x = (1, \dots, 1)$, $u \cdot v$ is identically $0$ for $u = 0$ (contributing $+2^r$), and for each $u \in \mathbb{F}_{2^r}^\times$, $v \mapsto c \cdot (u v)$ is a nonzero linear functional on $\mathbb{F}_{2^r}$ (contributing $0$). Therefore
   $$W_{c \cdot F_{D, r}}(0) = (2^{D - 2} - 1) 2^{2r} + 2^r = 2^r \cdot \big((2^{D - 2} - 1) 2^r + 1\big).$$
   Since $(2^{D - 2} - 1) 2^r + 1$ is odd for all $r \ge 1$, $v_2(W_{c \cdot F_{D, r}}(0)) = r$. By Lemma 4.1 on $n = (D - 2) + 2r$ inputs, every nonzero output combination satisfies $\mathrm{MC}(c \cdot F_{D, r}) \ge n - r = D + r - 2$.
   Now let $C$ be any $m$-AND `MCCircuit` computing $F_{D, r}$. If $m < r - 1$, $C$ cannot even match $\mathrm{MC}(F_{D, r}) \ge r$. Otherwise, the output mask matrix restricted to the last $r - 1$ AND gates has dimensions $r \times (r - 1)$, so its left kernel contains a nonzero $c \in \mathbb{F}_2^r \setminus \{0\}$. Then $c \cdot F_{D, r}$ is computed by the first $m - (r - 1)$ AND gates, forcing $m - (r - 1) \ge \mathrm{MC}(c \cdot F_{D, r}) \ge D + r - 2$, i.e., $m \ge D + 2r - 3$.
2. For $f_k(x, y, z) = \mathrm{tr}_{\mathbb{F}_{2^k}/\mathbb{F}_2}(x y z)$: when $x y = 0$ ($2 \cdot 2^k - 1$ pairs $(x, y)$), $f_k = 0$ for all $z$ (contributing $+2^k$ each); when $x y \neq 0$, $z \mapsto \mathrm{tr}((xy) z)$ is a nonzero linear functional (contributing $0$). Hence $W_{f_k}(0) = 2^k(2^{k + 1} - 1)$ has exact $2$-adic valuation $v_2 = k$, and Lemma 4.1 gives $3k - m \le k \implies m \ge 2k$. $\blacksquare$

---

### Theorem 5 — Ideal Quotient $R_{1, 1}$ & Symplectic Gram-Rank Interlacing for Depth-2 `GF(2^k)` (`[PROVED / VERIFIED IN PYTHON]`)

**Theorem 5 (Depth-2 `GF(2^k)` Pure-Variable Quotient & Mixed-Gate Gram Interlacing).**
Let $C$ be a depth-$2$ `MCCircuit` computing `GF(2^k)` multiplication $(x, y) \mapsto x \cdot y$ with $m_1$ Layer-$1$ gates $g_i = a_i b_i$ and $m_2$ Layer-$2$ gates $h_j$.
1. **(Pure-$x$/Pure-$y$ Quotient Floor Beyond `2k + 1`):** Let $I_{x, \ge 2} + I_{y, \ge 2} \triangleleft B(x, y) = \mathbb{F}_2[x, y]/(x_a^2 - x_a, y_b^2 - y_b)$ be the ideal generated by all quadratic monomials $x_a x_b$ ($a < b$) and $y_a y_b$ ($a < b$). If every Layer-$1$ gate $g_i$ depends solely on $x$ or solely on $y$, then every $g_i$ vanishes modulo $I_{x, \ge 2} + I_{y, \ge 2}$ (up to linear terms), and every Layer-$2$ gate's $(1, 1)$-bilinear matrix in $R_{1, 1} = B(x, y)/(I_{x, \ge 2} + I_{y, \ge 2})$ has rank $\le 2$. Hence the Layer-$2$ output-mask map $\psi_2 : K^* \to \mathbb{F}_2^{m_2}$ is a binary linear code $[m_2, k, \ge \lceil k/2 \rceil]_2$, forcing:
   $$m_2 \ge 2k - \lceil \log_2 k \rceil - 1 \quad (\text{Griesmer}), \qquad 2.23565 k - O(\log k) \quad (\text{EB}), \qquad 2.31632 k - o(k) \quad (\text{MRRW1}).$$
2. **(Exact Symplectic-Choice Gram-Rank Formula for Arbitrary Layer-1 Gates):** For **any** choice of $w_i \in \{a_i, b_i, a_i + b_i\}$ ($i = 1, \dots, m_1$), let $W := \mathrm{span}(w_1, \dots, w_{m_1}) \le (K \times K)^*$, $t := \dim W \le m_1$, and $V_1 := W^\perp$. On $V_1$, every Layer-$1$ gate is affine, so every Layer-$2$ gate has polar rank $\le 2$, and for every $\lambda \in K^*$:
   $$\mathrm{rank}_{\mathbb{F}_2}(B_\lambda|_{V_1 \times V_1}) = 2k - 2t + \mathrm{rank}_{\mathbb{F}_2}(G_\lambda), \qquad \mathrm{wt}(\psi_2(\lambda)) \ge k - t + \frac{1}{2}\mathrm{rank}_{\mathbb{F}_2}(G_\lambda),$$
   where $(G_\lambda)_{i, j} := B_\lambda^{-1}(w_i, w_j)$ is the $t \times t$ alternating Gram matrix of $B_\lambda^{-1}$ on a basis of $W$.

**Proof.**
(1) $I_{x, \ge 2} + I_{y, \ge 2}$ is the exact vanishing ideal of $\{x : \mathrm{wt}(x) \le 1\} \times \{y : \mathrm{wt}(y) \le 1\}$, so it is a ring ideal of $B(x, y)$. Every pure-$x$ or pure-$y$ quadratic gate (modulo affine part) lies in this ideal, so every Layer-$2$ gate reduces modulo $I_{x, \ge 2} + I_{y, \ge 2}$ to $(\ell_j^{(x)} + \ell_j^{(y)})(r_j^{(x)} + r_j^{(y)})$ whose $(1, 1)$-bilinear component is $\ell_j^{(x)} r_j^{(y)} + r_j^{(x)} \ell_j^{(y)}$ of matrix rank $\le 2$. Because every $\lambda \neq 0$ has full bilinear matrix rank $k$, $k \le 2 \cdot \mathrm{wt}(\psi_2(\lambda))$, giving the $[m_2, k, \ge \lceil k/2 \rceil]_2$ code.
(2) On $V_1 = W^\perp$, $B_\lambda$ is nondegenerate on $K \times K$, inducing $\phi_\lambda : K \times K \xrightarrow{\sim} (K \times K)^*$. The radical of $B_\lambda|_{V_1 \times V_1}$ is $V_1 \cap \phi_\lambda^{-1}(W) \cong \ker(G_\lambda)$, which has dimension $t - \mathrm{rank}(G_\lambda)$. Hence $\mathrm{rank}(B_\lambda|_{V_1 \times V_1}) = \dim V_1 - \dim \ker(G_\lambda) = (2k - t) - (t - \mathrm{rank}(G_\lambda)) = 2k - 2t + \mathrm{rank}(G_\lambda)$. Since every Layer-$2$ gate has polar rank $\le 2$ on $V_1$, dividing by $2$ gives $\mathrm{wt}(\psi_2(\lambda)) \ge k - t + \frac{1}{2}\mathrm{rank}(G_\lambda)$. $\blacksquare$

---

## Part II — "Proof We WISH Was True" Skeletons for Unrestricted Depth (`[OPEN WISH LEMMA]`)

### Wish Proof A — Lifting `Code-MC` Past Depth 2 to Unrestricted `MC(tr_{GF(2^k)}(xyz)) > 3k - 1`

> **Dream Theorem A:** For every $k \ge k_0$, every unrestricted arbitrary-depth `MCCircuit` computing $f_k(x, y, z) = \mathrm{tr}_{\mathbb{F}_{2^k}/\mathbb{F}_2}(x y z)$ on $n = 3k$ variables requires $\mathrm{MC}(f_k) \ge (3 + c) k > n - 1$.

**Proof Skeleton with Exact Gap Tags:**
1. **`[FALSIFIED — COUNTEREXAMPLE]`** *(Kill Test #1 — Naive `|E_0(a)|` or `|E(a)|` Gate-Incidence Code):* Both `sympRank(D_a f) ≤ 2|E_0(a)|` and `sympRank(D_a f) ≤ 2|E(a)|` are FALSE already on the optimal depth-2 circuits for $\mathrm{tr}_{\mathbb{F}_4}(xyz)$ (`|E_0|=|E|=1, sr=4`) and $\mathrm{tr}_{\mathbb{F}_8}(xyz)$ (`|E_0|=|E|=1, sr=6`).
2. **`[PROVED / VERIFIED IN PYTHON]`** *(Theorems 1 & 2 — Depth-2 `Code-MC` Repair):* Splitting by $U = \ker(\Lambda)$ repairs Kill Test #1 completely at depth $2$ (`IsDeg3Program` depth-2 $\ge 3.057 k$, Bilinear-Linear depth-2 $\ge 3.571 k$, exact $9 > 8$ at $k = 3$).
3. **`[FALSIFIED — COUNTEREXAMPLE]`** *(Minimal Depth-3 Obstruction to Layer-1 Coding):* The explicit 3-AND `(1, 1, 1)` depth-3 circuit $g_0 = x_0 x_1$, $g_1 = x_2(g_0 + x_3)$, $g_2 = (x_4 + g_1)(x_0 + x_3 + g_0) = x_0(x_1 x_4 + x_2 x_3) + \text{quad}$ produces $\mathrm{sympRank}(D_{x_0} f) = 4$ from **only $m_1 = 1$ Layer-1 gate** via exact depth-3 degree-4 cancellation. Thus no invariant depending solely on Layer-1 gate count $m_1$ can survive depth $\ge 3$.
4. **`[OPEN WISH LEMMA A1 — Stratified Syzygy-Weighted Derivative Code for Depth $\ge 3$]`:**
   Let $C$ be an unrestricted $m$-AND circuit computing a cubic $f_k$, partitioned by multiplicative depth into layers $L_1, L_2, \dots, L_\Delta$ ($|L_j| = m_j$, $\sum m_j = m$). Notice that in the depth-3 obstruction above, $m_1 = 1$, $m_2 = 1$, $m_3 = 1$, and total $m = 3$ STILL satisfies $m \ge \frac{1}{2}\mathrm{sympRank}(D_{x_0} f) + 1 = 3$ because the depth-2 gate $g_1$ and depth-3 gate $g_2$ introduce **new linear factors** ($x_2, x_3, x_4$).
   *What we WISH were true:* Construct a subspace $U \le \mathbb{F}_2^{3k}$ of codimension $\le \sum_{j \ge 2} \alpha_j m_j$ (killing the top-level linear multipliers across layers $L_2, \dots, L_\Delta$) and an $\mathbb{F}_2$-linear block code $\Theta_{\mathrm{strat}} : U \to \prod_{t \in \mathcal{G}} \mathbb{F}_{q_t}$ of effective block-length $\le c_1 m$ such that every $w \in U \setminus \{0\}$ has weighted active block count $\ge k$ — controlling higher-degree cancellation chains like $(x_4 + g_1)(x_0 + x_3 + g_0)$ by counting the linear input forms of ALL gates $g_t$ ($t = 1, \dots, m$), not just $L_1$!
   *(Concrete falsification test before any formalization: check whether a $4$-AND depth-$3/4$ circuit can compute $f_2 = \mathrm{tr}_{\mathbb{F}_4}(xyz)$, and whether a $8$-AND depth-$3$ circuit can compute $f_3 = \mathrm{tr}_{\mathbb{F}_8}(xyz)$ — our 200-restart SA on $f_2$ hit `best_loss = 2`, never reaching $0$.)*
5. **`[PROVED / VERIFIED IN PYTHON]`** Once Wish Lemma A1 yields a code of length $O(m)$, dimension $(3 - \alpha)k$, and block distance $\ge k$, Lemma 2.1 (Shortened Plotkin) / Aaltonen MRRW1 immediately forces $m > 3k - 1$.

---

### Wish Proof B — Lifting Symplectic-Choice Coding to Beat `2k + 1` on Depth-2 / Unrestricted `MC(GF(2^k))`

> **Dream Theorem B:** For all sufficiently large $k$, every depth-$2$ (and ideally unrestricted) `MCCircuit` computing $\mathrm{GF}(2^k)$ multiplication requires $m \ge (2 + c) k$ for an explicit constant $c > 0$, strictly beating Track 25's $2k + 1$ and `gf2n-aes-gcm-mc`'s `gf2nMul_depth2_layer_bottleneck` (which caps at $2k$).

**Proof Skeleton with Exact Gap Tags:**
1. **`[FALSIFIED — COUNTEREXAMPLE]`** *(Kill Test #2 — Naive Output-Mask Griesmer):* At depth $\ge 3$, $g_{k+2} = (Q + g_{k+1})(g_{k+1} + 1) = Q$ achieves output-wire Hamming weight $1$ for pure-quadratic $Q$ of arbitrary symplectic rank $2k$ (`MC(Q) = k`), killing naive output-mask coding at unrestricted depth.
2. **`[PROVED / VERIFIED IN PYTHON]`** *(Theorem 5(1) — Pure-$x$/Pure-$y$ Depth-2 Beat):* If all Layer-1 gates are pure-$x$ or pure-$y$, ideal quotient $R_{1, 1}$ already proves $m_2 \ge 2.31632 k > 2k + 1$.
3. **`[FALSIFIED — COUNTEREXAMPLE]`** *(Kill Test #3 — Self-Dual Basis Obstruction to Uniform `min_{λ ≠ 0} rank(G_λ)`):* For $g_i = x_i y_i$ ($i = 1, \dots, k$) in a self-dual basis of $\mathrm{GF}(2^k)$ ($M_1 = I_k$), $G_1 = 0$ identically across all $3^k$ choices $w_i \in \{x_i, y_i, x_i + y_i\}$ because $\lambda = 1$ is computed by Layer 1 alone ($\psi_2(1) = 0$).
4. **`[OPEN WISH LEMMA B1 — Probabilistic Subcode Gram-Rank Lower Bound for Depth-2 `GF(2^k)`]`:**
   Let $g_1 = a_1 b_1, \dots, g_{m_1} = a_{m_1} b_{m_1}$ be any $m_1 \in [0.8 k, 1.3 k]$ Layer-1 gates (after peeling pure-$x$/pure-$y$ gates or handling arbitrary mixes). Prove that there exists a choice $w \in \prod_{i=1}^{m_1} \{a_i, b_i, a_i + b_i\}$ and a linear subspace $\Lambda' \le K^*$ of codimension $s = o(k)$ (avoiding the $\le O(1)$ outputs almost-solvable by Layer 1 alone!) such that
   $$\forall \lambda \in \Lambda' \setminus \{0\}, \qquad 2k - 2\dim W + \mathrm{rank}_{\mathbb{F}_2}(G_\lambda) \ge 2 \alpha k$$
   for an explicit constant $\alpha > 0$ (empirical evidence in `probe_track45.py` Section 6: for self-dual $g_i = x_i y_i$, avoiding just $\lambda = 1$ gives $\min_{\lambda \neq 0, 1} \mathrm{rank}(G_\lambda) = 2$ at $k = 4$ and $4$ at $k = 5, 6$, i.e. $\alpha \approx 1/3$!).
5. **`[PROVED / VERIFIED IN PYTHON]`** *(Griesmer / MRRW1 Payoff):* Feeding the resulting $[m_2, k - s, \ge \alpha k]_2$ binary linear code $\psi_2(\Lambda')$ into Griesmer yields $m_2 \ge (1 + 2\alpha) k - s - O(\log k)$; combined with $m_1 + m_2 \ge 3k - (1 - \alpha) m_1 - O(\log k)$ and `gf2nMul_depth2_layer_bottleneck` ($m_2 \ge k - 1$ for $m < 2.5 k$), this immediately gives
   $$m = m_1 + m_2 \ge \frac{4 - \alpha}{2 - \alpha} k - O(\log k) > 2k + 1$$
   (e.g., $\alpha = 1/3 \implies m \ge \frac{11}{5} k = 2.20 k$; $\alpha = 1/2 \implies m \ge \frac{7}{3} k = 2.333 k$)!
6. **`[OPEN WISH LEMMA B2 — Depth $\ge 3$ Output-Cone Coding for `GF(2^k)`]:`** To bypass Kill Test #2 at unrestricted depth, replace raw output-wire Hamming weight $\mathrm{wt}(c M)$ by a *dependency-cone* or *Track-25 simultaneous-flip* weight across all $2^k - 1$ nonzero output masks simultaneously (upgrading Track 25's 2-expression pairing $d + m + 1$ to $r$-expression sphere packing $d + m + \Omega(d)$!).
