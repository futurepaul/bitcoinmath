# Track 48 Mathematical Proofs & Gap Analysis: All-`(s, k)` Partition-Rank Koszul Rigidity, Unstructured Degree-8 `(4, 4)` `MM_n` Collapse, & Nonlinear Variety-Cut Non-Erasure

> **Notation & Setting.** Throughout, $\mathbb{F}_2 = \mathrm{ZMod}\; 2$, $E$ is a finite-dimensional $\mathbb{F}_2$-vector space, $\Lambda^k(E) := \mathrm{AltFormOn}\; E\; k$, and $\wedge := \mathrm{wedgeAlt}$. In characteristic $2$, every alternating map is symmetric under permutations and $\alpha \wedge \alpha = 0$ for every $\alpha \in \Lambda^k(E)$ ($k \ge 1$). For $v = (v_0, \dots, v_{m-1}) \in E^m$ and $\omega \in \Lambda^{n+m}(E)$, let $\iota_v \omega := (\cdots(\omega.\mathrm{curryLeft}\; v_0)\cdots).\mathrm{curryLeft}\; v_{m-1} \in \Lambda^n(E)$ denote iterated left contraction. As in `Track44QuarticPartitionRank.lean`, a $k$-form $\omega \in \Lambda^k(E)$ ($k \ge 2$) is a `ProductForm` if $\omega = \alpha \wedge \beta$ for some $a, b \ge 1$ with $a + b = k$, $\alpha \in \Lambda^a(E)$, $\beta \in \Lambda^b(E)$; $\operatorname{HasPartRankLe}(\omega, r)$ holds if $\omega$ is a sum of $r$ `ProductForm`s; and $\operatorname{partRank}(\omega) := \inf\{r : \operatorname{HasPartRankLe}(\omega, r)\}$.

---

## Section 1: Moonshot 1 — Universal All-`(s, p, k)` & All-`(s, k)` Partition-Rank Koszul Rigidity (Resolving `[OPEN WISH LEMMA 2B.1]`)

### 1.1 Iterated Leibniz Partition-Rank Identities (`T48.1`) `[PROVED / VERIFIED IN PYTHON]`

**Lemma 1.1a (`curryIter_wedge_all_products`).**
*For all $m, a, b \in \mathbb{N}$ with $m < a$ and $m < b$, all $A \in \Lambda^a(E)$, $B \in \Lambda^b(E)$, and all $v \in E^m$:*
$$\operatorname{HasPartRankLe}\!\left(\iota_v(A \wedge B),\; 2^m\right).$$

*Proof.* By induction on $m$.
- **Base $m = 0$:** $a \ge 1$ and $b \ge 1$, so $\iota_{\emptyset}(A \wedge B) = A \wedge B$ is a single `ProductForm`, giving $\operatorname{HasPartRankLe}(A \wedge B, 1 = 2^0)$.
- **Step $m \to m + 1$:** Suppose $m + 1 < a$ and $m + 1 < b$, so $a \ge m + 2 \ge 2$ and $b \ge m + 2 \ge 2$. Write $v = (x, v')$ with $x \in E, v' \in E^m$. By `wedge_deriv` (`Track44SliceRankCore.lean`),
  $$\iota_x(A \wedge B) = (\iota_x A) \wedge B + A \wedge (\iota_x B).$$
  Applying $\iota_{v'}$ linearly:
  - $(\iota_x A) \in \Lambda^{a-1}(E)$ and $B \in \Lambda^b(E)$ satisfy $m < a - 1$ and $m < b$, so by induction hypothesis $\operatorname{HasPartRankLe}(\iota_{v'}((\iota_x A) \wedge B), 2^m)$.
  - $A \in \Lambda^a(E)$ and $(\iota_x B) \in \Lambda^{b-1}(E)$ satisfy $m < a$ and $m < b - 1$, so by induction hypothesis $\operatorname{HasPartRankLe}(\iota_{v'}(A \wedge (\iota_x B)), 2^m)$.
  By `part_add`, $\operatorname{HasPartRankLe}(\iota_v(A \wedge B), 2^m + 2^m = 2^{m+1})$. $\square$

**Lemma 1.1b (`leibniz_partRank_lt` — Strict Lower Degree $1 \le p < k$).**
*For all $p, k \in \mathbb{N}$ with $1 \le p < k$, all $A \in \Lambda^p(E)$, $B \in \Lambda^k(E)$, and all $v \in E^p$:*
$$\operatorname{HasPartRankLe}\!\left(\iota_v(B \wedge A) + A(v) \cdot B,\; 2^p - 1\right).$$

*Proof.* By induction on $p \ge 1$ (holding $k > p$ fixed, or quantifying over all $k > p$). Note that placing $B \in \Lambda^k(E)$ on the left and $A \in \Lambda^p(E)$ on the right makes $k + (p + 1) = (k + p) + 1$ definitionally `succ` in Lean 4, eliminating degree casts.
- **Base $p = 1$, $k \ge 2$:** For $v = (x)$, `wedge_deriv` + `wedge_const_right` give
  $$\iota_x(B \wedge A) + A(x) \cdot B = (\iota_x B) \wedge A + A(x) \cdot B + A(x) \cdot B = (\iota_x B) \wedge A.$$
  Since $\deg(\iota_x B) = k - 1 \ge 1$ and $\deg(A) = 1$, $(\iota_x B) \wedge A$ is a single `ProductForm`, giving $\operatorname{HasPartRankLe}(\dots, 1 = 2^1 - 1)$.
- **Step $p \to p + 1$ ($p + 1 < k$, so $p + 2 \le k$):** Write $v = (x, v')$ with $v' \in E^p$. By `wedge_deriv`,
  $$\iota_x(B \wedge A) = (\iota_x B) \wedge A + B \wedge (\iota_x A).$$
  Applying $\iota_{v'}$ and adding $A(x, v') \cdot B = (\iota_x A)(v') \cdot B$:
  $$\iota_v(B \wedge A) + A(v) \cdot B = \iota_{v'}\!\bigl((\iota_x B) \wedge A\bigr) + \Bigl(\iota_{v'}\!\bigl(B \wedge (\iota_x A)\bigr) + (\iota_x A)(v') \cdot B\Bigr).$$
  - For the first summand: $\iota_x B \in \Lambda^{k-1}(E)$ has $k - 1 \ge p + 1 > p$, and $A \in \Lambda^{p+1}(E)$ has $p + 1 > p$. By Lemma 1.1a with $m = p$, $\operatorname{HasPartRankLe}(\iota_{v'}((\iota_x B) \wedge A), 2^p)$.
  - For the second summand: $\iota_x A \in \Lambda^p(E)$ with $1 \le p < k$. By induction hypothesis, $\operatorname{HasPartRankLe}(\iota_{v'}(B \wedge (\iota_x A)) + (\iota_x A)(v') \cdot B, 2^p - 1)$.
  By `part_add`, the sum has `HasPartRankLe` with bound $2^p + (2^p - 1) = 2^{p+1} - 1$. $\square$

**Lemma 1.1c (`leibniz_partRank_eq` — Equal Degree $p = k \ge 2$).**
*For every $k \ge 2$, all $B, U \in \Lambda^k(E)$, and all $v \in E^k$:*
$$\operatorname{HasPartRankLe}\!\left(\iota_v(B \wedge U) + B(v) \cdot U + U(v) \cdot B,\; 2^k - 2\right).$$

*Proof.* Write $k = p + 1$ with $p \ge 1$ and $v = (x, v')$ with $v' \in E^p$. By `wedge_deriv` and `wedgeAlt_comm_eq`,
$$\iota_x(B \wedge U) = U \wedge (\iota_x B) + B \wedge (\iota_x U).$$
Applying $\iota_{v'}$ and adding $B(v) \cdot U + U(v) \cdot B = (\iota_x B)(v') \cdot U + (\iota_x U)(v') \cdot B$:
$$\iota_v(B \wedge U) + B(v) \cdot U + U(v) \cdot B = \bigl(\iota_{v'}(U \wedge (\iota_x B)) + (\iota_x B)(v') \cdot U\bigr) + \bigl(\iota_{v'}(B \wedge (\iota_x U)) + (\iota_x U)(v') \cdot B\bigr).$$
Since $1 \le p = k - 1 < k$, applying Lemma 1.1b to both summands and combining via `part_add` gives bound $(2^{k-1} - 1) + (2^{k-1} - 1) = 2^k - 2$. $\square$

*(Sanity check: $k = 2 \Rightarrow 2$, $k = 3 \Rightarrow 6$ matching Track 44's `triple_cut_bound`, $k = 4 \Rightarrow 14$ matching Track 44's `two_cubic_quartic_eval`!)*

---

### 1.2 Universal All-`(s, p, k)` Lower-Degree Rigidity & Mixed-Bidegree Decoupling (`T48.2`, `T48.3`) `[PROVED / VERIFIED IN PYTHON]`

**Theorem 1.2 (`all_s_p_k_lower_deg_partRank_rigidity` — `T48.2`).**
*Let $1 \le p < k$ and $s \ge 1$. Suppose $B_1, \dots, B_s \in \Lambda^k(E)$ satisfy*
$$\forall c \in \mathbb{F}_2^s \setminus \{0\}, \qquad \operatorname{partRank}\!\left(\sum_{i=1}^s c_i B_i\right) \;\ge\; (2^p - 1) s + 1.$$
*Then for every $A_1, \dots, A_s \in \Lambda^p(E)$,*
$$\sum_{i=1}^s A_i \wedge B_i = 0 \quad \text{in } \Lambda^{p+k}(E) \qquad \Longrightarrow \qquad \forall i,\; A_i = 0.$$

*Proof.* Fix $v \in E^p$ and set $c_i := A_i(v) \in \mathbb{F}_2$. By `wedgeAlt_comm_eq`, $\sum_{i=1}^s B_i \wedge A_i = 0$, hence $\sum_{i=1}^s \iota_v(B_i \wedge A_i) = 0$. Summing Lemma 1.1b over $i = 1, \dots, s$ via `part_sum` gives
$$\operatorname{HasPartRankLe}\!\left(\sum_{i=1}^s c_i B_i,\; (2^p - 1) s\right) \implies \operatorname{partRank}\!\left(\sum_{i=1}^s c_i B_i\right) \le (2^p - 1) s.$$
By hypothesis this forces $c = 0$, i.e., $A_i(v) = 0$ for all $i$ and all $v \in E^p$, hence $A_i = 0$. $\square$

- **Specializations recovered at once:**
  - $p = 1, k \ge 2$: $s + 1$ (**pointwise sharp** against $s$ for all $s \ge 1$, e.g. Track 44's `galois_lin_wedge_cubic_sharp_s` at $k = 3$, and Galois $\mathbb{F}_{2^s}^2$ at $k = 2$).
  - $p = 2, k \ge 3$: $3s + 1$ (matches Track 44's `quad_wedge_partRank_linear`).
  - $p = 3, k \ge 4$: $7s + 1$ (generalizes Track 44's `WL2A.1` constant $14$ at $s = 2$ to all $s \ge 1$ and all $k \ge 4$).

**Theorem 1.3 (`universal_mixed_bidegree_partRank_decoupling` — `T48.3`).**
*Let $1 \le p < k$, set $D := p + k$, and let $s, r \in \mathbb{N}$. Suppose $B_1, \dots, B_s \in \Lambda^k(E)$ satisfy*
$$\forall c \in \mathbb{F}_2^s \setminus \{0\}, \qquad \operatorname{partRank}\!\left(\sum_{j=1}^s c_j B_j\right) \;\ge\; (2^p - 1) s + 2^p r + 1.$$
*Then for ANY $C_1, \dots, C_s \in \Lambda^p(E)$ and ANY more-balanced terms $X_i \in \Lambda^{a_i}(E), Y_i \in \Lambda^{b_i}(E)$ ($1 \le i \le r$) with $a_i + b_i = D$ and $p < a_i < k$ (equivalently $p < a_i$ and $p < b_i$):*
$$\sum_{j=1}^s C_j \wedge B_j \;+\; \sum_{i=1}^r X_i \wedge Y_i = 0 \quad \text{in } \Lambda^D(E) \qquad \Longrightarrow \qquad \forall j,\; C_j = 0,$$
*with **ZERO** rank or independence assumption on $X_i, Y_i$.*

*Proof.* Fix $v \in E^p$ and apply $\iota_v$ to the syzygy (commuting $C_j \wedge B_j = B_j \wedge C_j$).
- By Lemma 1.1b, each $\iota_v(B_j \wedge C_j) + C_j(v) \cdot B_j$ has `HasPartRankLe` $\le 2^p - 1$.
- For each $i \in \{1, \dots, r\}$, since $a_i > p$ and $b_i = D - a_i = p + (k - a_i) > p$, Lemma 1.1a gives $\operatorname{HasPartRankLe}(\iota_v(X_i \wedge Y_i), 2^p)$ with **zero** scalar term!
Adding all $s + r$ terms cancels $\iota_v(\text{LHS}) = 0$ and leaves
$$\operatorname{partRank}\!\left(\sum_{j=1}^s C_j(v) \cdot B_j\right) \;\le\; (2^p - 1) s + 2^p r.$$
By hypothesis $C_j(v) = 0$ for all $j$ and all $v \in E^p$, so $C_j = 0$. $\square$

*(Corollaries: in $\Lambda^6$, `(2, 4)` decouples from arbitrary `(3, 3)` at $3s + 4r + 1$; in $\Lambda^8$, `(3, 5)` decouples from arbitrary `(4, 4)` at $7s + 8r + 1$, `(2, 6)` decouples from `(3, 5) + (4, 4)` at $3s + 4r + 1$, and `(1, 7)` decouples from all other bidegrees at $s + 2r + 1$.)*

---

### 1.3 Universal All-`(s, k)` Same-Degree Partition-Rank Koszul Rigidity (`T48.4`) `[PROVED / VERIFIED IN PYTHON]`

**Theorem 1.4a (`single_form_all_k_partRank_rigidity` — Sharp Single-Form Bound $2^k - 1$).**
*For every $k \ge 2$ and $B \in \Lambda^k(E)$ with $\operatorname{partRank}(B) \ge 2^k - 1$:*
1. *For every $U \in \Lambda^k(E)$, $B \wedge U = 0 \implies U = 0 \lor U = B$.*
2. *$\dim_{\mathbb{F}_2} \ker(B \wedge \cdot : \Lambda^k(E) \to \Lambda^{2k}(E)) = 1$.*

*Proof.* Suppose $B \wedge U = 0$. For any $v \in E^k$ with $B(v) = 0$, Lemma 1.1c gives
$$\operatorname{partRank}\bigl(U(v) \cdot B\bigr) = \operatorname{partRank}\bigl(\iota_v(B \wedge U) + B(v) \cdot U + U(v) \cdot B\bigr) \le 2^k - 2.$$
Since $\operatorname{partRank}(B) \ge 2^k - 1$, this forces $U(v) = 0$. Thus $\forall v \in E^k, B(v) = 0 \implies U(v) = 0$. By `form_collinear` (`Track44QuarticPartitionRank.lean`, line 432, already proved for ALL $k : \mathbb{N}$!), $U = 0$ or $U = B$. Since $\operatorname{partRank}(B) \ge 2^k - 1 \ge 3 > 0$, $B \ne 0$, and $B \wedge B = 0$, so $\ker(B \wedge \cdot) = \operatorname{span}_{\mathbb{F}_2}\{B\}$ has dimension $1$. $\square$

- **Immediate Bonus Improvement to Track 44 (`k = 3, s = 1`):**
  At $k = 3$, $\operatorname{partRank} = \operatorname{sliceRank}$ and $2^3 - 1 = \mathbf{7}$. Thus **$\operatorname{sliceRank}(\tau) \ge 7$** suffices for single-cubic $\Lambda^3 \wedge \Lambda^3 \to \Lambda^6$ Koszul rigidity, **slashing Track 44's `M₃(1) = 13` down to `7`** and narrowing the exact single-cubic threshold $S^*(1)$ to **$[5, 7]$**!
- At $k = 2$: $2^2 - 1 = 3 \iff \operatorname{rank}(B) \ge 6$ (**exact sharp threshold** of Track 35!).
- At $k = 4$: $2^4 - 1 = 15$ (matching Track 44's `quartic_partition_rigidity`).

**Theorem 1.4b (`universal_all_s_k_partRank_koszul_rigidity` — Resolving `[OPEN WISH LEMMA 2B.1]`!).**
*Let $k \ge 2$ and $s \ge 1$. Suppose $B_1, \dots, B_s \in \Lambda^k(E)$ satisfy*
$$\forall c \in \mathbb{F}_2^s \setminus \{0\}, \qquad \operatorname{partRank}\!\left(\sum_{i=1}^s c_i B_i\right) \;\ge\; (2^k - 2) s (s + 1) + 1.$$
*Then:*
1. *For every $U_1, \dots, U_s \in \Lambda^k(E)$ with $\sum_{i=1}^s B_i \wedge U_i = 0$ in $\Lambda^{2k}(E)$, there exists a (unique) symmetric matrix $C \in \mathbb{F}_2^{s \times s}$ ($C_{ij} = C_{ji}$) such that $U_i = \sum_{j=1}^s C_{ij} B_j$ for all $i \in \{1, \dots, s\}$.*
2. *$\dim_{\mathbb{F}_2} \ker\!\bigl((U_1, \dots, U_s) \mapsto \sum_{i=1}^s B_i \wedge U_i : (\Lambda^k(E))^s \to \Lambda^{2k}(E)\bigr) = \dfrac{s(s + 1)}{2}$.*

*Proof.* The proof directly generalizes Astra's evaluation-basis interpolation (`Track44MultiFormSliceRank.lean`, lines 194–448) from `sliceRank` at $k = 3$ to `partRank` at arbitrary $k \ge 2$, using ONLY the three properties $\operatorname{partRank}(0) = 0$, $\operatorname{partRank}(c \cdot \omega) \le \operatorname{partRank}(\omega)$, and $\operatorname{partRank}(\omega_1 + \omega_2) \le \operatorname{partRank}(\omega_1) + \operatorname{partRank}(\omega_2)$ together with Lemma 1.1c!
1. **Linear independence:** Since $k \ge 2, s \ge 1$, $(2^k - 2) s(s + 1) + 1 \ge 5 > 0 = \operatorname{partRank}(0)$, so $\sum c_i B_i = 0 \implies c = 0$.
2. **Evaluation vectors span $\mathbb{F}_2^s$:** Define $T, U : E^k \to \mathbb{F}_2^s$ by $T(v)_i := B_i(v)$ and $U(v)_i := U_i(v)$. Any linear functional $c \in (\mathbb{F}_2^s)^*$ vanishing on $\mathrm{im}(T)$ satisfies $\sum c_i B_i(v) = 0$ for all $v \in E^k$, hence $\sum c_i B_i = 0$, hence $c = 0$. Thus $\operatorname{span}_{\mathbb{F}_2}(\mathrm{im}(T)) = \mathbb{F}_2^s$.
3. **Basis interpolation:** Choose $v^{(1)}, \dots, v^{(s)} \in E^k$ such that $b_\ell := T(v^{(\ell)})$ ($\ell = 1, \dots, s$) form a basis of $\mathbb{F}_2^s$. Define the linear map $M : \mathbb{F}_2^s \to \mathbb{F}_2^s$ uniquely by $M(b_\ell) := U(v^{(\ell)})$, and define the linear defect operator $D : \mathbb{F}_2^s \to \Lambda^k(E)$ by
   $$D(a) := \operatorname{combine}(U, a) + \operatorname{combine}(B, M(a)) = \sum_{i=1}^s a_i U_i + \sum_{i=1}^s M(a)_i B_i.$$
4. **Uniform defect bound:** For every $w \in E^k$, summing Lemma 1.1c over $i = 1, \dots, s$ on $\sum_{i=1}^s B_i \wedge U_i = 0$ yields
   $$\operatorname{partRank}\!\bigl(\operatorname{combine}(U, T(w)) + \operatorname{combine}(B, U(w))\bigr) \;\le\; (2^k - 2) s. \tag{$\star$}$$
   Evaluating $(\star)$ at $w = v^{(\ell)}$ gives $\operatorname{partRank}(D(b_\ell)) \le (2^k - 2) s$ for every $\ell = 1, \dots, s$. Since any $a \in \mathbb{F}_2^s$ is a sum of at most $s$ basis elements $b_\ell$, subadditivity of `partRank` yields
   $$\forall a \in \mathbb{F}_2^s, \qquad \operatorname{partRank}(D(a)) \;\le\; s \cdot (2^k - 2) s = (2^k - 2) s^2.$$
5. **Exact interpolation $M(T(w)) = U(w)$:** For any $w \in E^k$, adding $D(T(w))$ and $\operatorname{combine}(U, T(w)) + \operatorname{combine}(B, U(w))$ cancels $\operatorname{combine}(U, T(w))$ in char $2$:
   $$\operatorname{combine}\bigl(B,\; M(T(w)) + U(w)\bigr) = D(T(w)) + \bigl(\operatorname{combine}(U, T(w)) + \operatorname{combine}(B, U(w))\bigr).$$
   By subadditivity and $(\star)$,
   $$\operatorname{partRank}\!\Bigl(\operatorname{combine}\bigl(B,\; M(T(w)) + U(w)\bigr)\Bigr) \;\le\; (2^k - 2) s^2 + (2^k - 2) s = (2^k - 2) s(s + 1).$$
   By hypothesis, $M(T(w)) + U(w) = 0$, i.e., $U(w) = M(T(w))$ for all $w \in E^k$.
6. **Symmetry of $C$ and kernel dimension:** Setting $C_{ij} := M(e_j)_i$ gives $U_i(w) = \sum_{j=1}^s C_{ij} B_j(w)$ for all $w \in E^k$, so $U_i = \sum_{j=1}^s C_{ij} B_j$. Then for every $i \in \{1, \dots, s\}$,
   $$D(e_i) = U_i + \sum_{j=1}^s M(e_i)_j B_j = \sum_{j=1}^s (C_{ij} + C_{ji}) B_j.$$
   Since $\operatorname{partRank}(D(e_i)) \le (2^k - 2) s^2 < (2^k - 2) s(s + 1) + 1$, the hypothesis forces $C_{ij} + C_{ji} = 0$, i.e., $C_{ij} = C_{ji}$. Finally, because $B_i \wedge B_i = 0$ and $B_i \wedge B_j = B_j \wedge B_i$ in characteristic $2$ for EVERY $k \ge 2$ (both even and odd $k$!), the linear map sending upper-triangular entries $\{p : \mathrm{Fin}\, s \times \mathrm{Fin}\, s \mid p.1 \le p.2\} \to \mathbb{F}_2$ to $(U_i = \sum_j C_{ij} B_j)$ is a linear isomorphism onto $\ker(\mathrm{multiWedge}_k B)$, whose dimension is $s(s + 1)/2$. $\square$

*(Key instantiations: at $k = 4$, multi-form $\Lambda^4 \wedge \Lambda^4 \to \Lambda^8$ Koszul rigidity holds at **`14 s(s + 1) + 1`**; at $k = 3$, it recovers Track 44's `6 s(s + 1) + 1`; at $k = 2$, it gives `2 s(s + 1) + 1`.)*

---

### 1.4 Elementary All-`(s, k, R)` Non-Vacuity (`T48.5`), $\gamma_2(\Omega_m)$ Upper Bound (`T48.5b`), & Pointwise-Vanishing Negative Control (`N48.1`)

**Lemma 1.5a (Naslund's 8-Line Diagonal-Tensor Partition-Rank Theorem over $\mathbb{F}_2$).**
*For every $k \ge 2$ and $R \ge 1$, the diagonal $k$-tensor $\mathrm{Diag}_{k, R}(x^{(1)}, \dots, x^{(k)}) := \sum_{j=0}^{R-1} x^{(1)}_j \cdots x^{(k)}_j$ on $(\mathbb{F}_2^R)^k$ cannot be written as a sum of fewer than $R$ tensor partition-rank-1 products $f_t(x^{(S_t)}) g_t(x^{([k]\setminus S_t)})$ ($\emptyset \subsetneq S_t \subsetneq [k]$).*

*Proof.* By induction on $k \ge 2$.
- **Base $k = 2$:** $\mathrm{Diag}_{2, R}(x, y) = \sum_{j=0}^{R-1} x_j y_j$ is the $R \times R$ identity bilinear form, whose matrix rank is $R$.
- **Step $k - 1 \to k$ ($k \ge 3$):** Suppose $\mathrm{Diag}_{k, R} = \sum_{t=1}^m f_t(x^{(S_t)}) g_t(x^{([k] \setminus S_t)})$ with $m < R$. By swapping $f_t$ and $g_t$ whenever needed, assume $1 \in S_t$ for all $t$. Partition $[m] = A \sqcup B$ where $A := \{t : S_t = \{1\}\}$ ($|A| = a$) and $B := \{t : |S_t| \ge 2\}$ ($|B| = b = m - a$). For every $t \in A$, $f_t : \mathbb{F}_2^R \to \mathbb{F}_2$ is linear, so $W := \bigcap_{t \in A} \ker(f_t) \le \mathbb{F}_2^R$ has dimension $d := \dim W \ge R - a$.
  **RREF Pivot-Sum Fact:** Put a basis $w^{(1)}, \dots, w^{(d)}$ of $W$ in reduced row echelon form (RREF) with pivot columns $p_1 < \dots < p_d$. In RREF, $w^{(\alpha)}_{p_\beta} = \delta_{\alpha \beta}$, so the single vector $v := \sum_{\alpha=1}^d w^{(\alpha)} \in W$ has $v_{p_\beta} = 1$ for all $\beta = 1, \dots, d$, hence Hamming weight $|\mathrm{supp}(v)| \ge d \ge R - a$.
  Now substitute $x^{(1)} := v$ into the identity:
  - LHS becomes $\sum_{j \in \mathrm{supp}(v)} x^{(2)}_j \cdots x^{(k)}_j = \mathrm{Diag}_{k-1,\; |\mathrm{supp}(v)|}(x^{(2)}|_{\mathrm{supp}(v)}, \dots, x^{(k)}|_{\mathrm{supp}(v)})$.
  - On the RHS, every $t \in A$ vanishes ($f_t(v) = 0$), while every $t \in B$ becomes $f_t(v, x^{(S_t \setminus \{1\})}) \cdot g_t(x^{([k]\setminus S_t)})$, where BOTH $S_t \setminus \{1\} \ne \emptyset$ and $[k] \setminus S_t \ne \emptyset$.
  Hence $\mathrm{Diag}_{k-1, |\mathrm{supp}(v)|}$ is a sum of $b$ tensor partition-rank-1 terms. By induction hypothesis, $b \ge |\mathrm{supp}(v)| \ge R - a$, so $m = a + b \ge R$, contradiction. $\square$

**Theorem 1.5 (`nonvacuity_all_s_k_partRank` — `T48.5`).**
*For every $k \ge 2$, $s \ge 1$, and target threshold $T \ge 1$, there exists a finite-dimensional $\mathbb{F}_2$-vector space $E$ and an explicit $s$-tuple $B_1, \dots, B_s \in \Lambda^k(E)$ such that*
$$\forall c \in \mathbb{F}_2^s \setminus \{0\}, \qquad \operatorname{partRank}\!\left(\sum_{i=1}^s c_i B_i\right) \;\ge\; T.$$

*Proof.* First consider the disjoint sum of $R$ disjoint $k$-blades on $V_R := \mathbb{F}_2^{R \times k}$:
$$\theta_{k, R} := \sum_{j=0}^{R-1} e_{j, 0} \wedge e_{j, 1} \wedge \cdots \wedge e_{j, k-1} \in \Lambda^k(V_R).$$
Define the linear embeddings $\phi_t : \mathbb{F}_2^R \to V_R$ ($t = 0, \dots, k - 1$) by $\phi_t(c) := \sum_{j=0}^{R-1} c_j \delta_{j, t}$ (where $\delta_{j, t}$ is the dual basis vector of $e_{j, t}$). Then $\theta_{k, R}(\phi_0(x^{(0)}), \dots, \phi_{k-1}(x^{(k-1)})) = \mathrm{Diag}_{k, R}(x^{(0)}, \dots, x^{(k-1)})$. Meanwhile, for ANY `ProductForm` $\alpha \wedge \beta$ of degrees $(a, k - a)$ ($1 \le a \le k - 1$), the definition of `wedgeAlt` expresses $(\alpha \wedge \beta)(\phi_0(x^{(0)}), \dots, \phi_{k-1}(x^{(k-1)}))$ as a sum of $\binom{k}{a} \le \binom{k}{\lfloor k/2 \rfloor}$ tensor partition-rank-1 terms! By Lemma 1.5a,
$$\operatorname{partRank}(\theta_{k, R}) \;\ge\; \left\lceil \frac{R}{\binom{k}{\lfloor k/2 \rfloor}} \right\rceil.$$
Now take $r := \bigl\lceil T \cdot \binom{k}{\lfloor k/2 \rfloor} / 2^{s-1} \bigr\rceil$ and $E := \mathbb{F}_2^{\mathbb{F}_2^s \times \mathrm{Fin}\, r \times \mathrm{Fin}\, k}$. Define
$$B_i := \sum_{a \in \mathbb{F}_2^s} \sum_{q=0}^{r-1} a_i \cdot (e_{a, q, 0} \wedge e_{a, q, 1} \wedge \cdots \wedge e_{a, q, k-1}) \in \Lambda^k(E) \qquad (i = 1, \dots, s).$$
For any $c \in \mathbb{F}_2^s \setminus \{0\}$, the linear functional $a \mapsto \sum_{i=1}^s c_i a_i$ takes the value $1$ on a coset of size exactly $2^{s-1}$, so $\sum_{i=1}^s c_i B_i$ restricts on the active blocks to $\theta_{k, r \cdot 2^{s-1}}$ (and pulling back along a linear inclusion can only decrease `partRank`!). Therefore $\operatorname{partRank}(\sum c_i B_i) \ge \lceil r \cdot 2^{s-1} / \binom{k}{\lfloor k/2 \rfloor} \rceil \ge T$. $\square$

*(Remark: replacing the simplex code with a linear code of minimum distance $\ge T \binom{k}{\lfloor k/2 \rfloor}$ gives polynomial ambient dimension $O(k(s + T \binom{k}{\lfloor k/2 \rfloor}))$; the simplex-code proof above is 100% elementary and needs zero coding theory in Lean!)*

**Proposition 1.5b (`gammaTwo_partRank_le_half_m` — `T48.5b`).**
*For every $m \ge 2$, the divided-power 4-form $\gamma_2(\Omega_m) = \sum_{0 \le i < j < m} P_i \wedge P_j \in \Lambda^4(\mathbb{F}_2^{2m})$ (`Track44QuarticPartitionRank.lean`) satisfies $\operatorname{partRank}(\gamma_2(\Omega_m)) \le \lfloor m/2 \rfloor$.*

*Proof.* Set $r := \lfloor m/2 \rfloor$. In $\Lambda^*(E)$ over $\mathbb{F}_2$, $\left(\sum_{s = 2t+2}^{m-1} P_s\right)^{\wedge 2} = 0$, so
$$\sum_{t=0}^{r-1} \left(P_{2t} + \sum_{s = 2t+2}^{m-1} P_s\right) \wedge \left(P_{2t+1} + \sum_{s = 2t+2}^{m-1} P_s\right) = \sum_{t=0}^{r-1}\left(P_{2t} \wedge P_{2t+1} + \sum_{s = 2t+2}^{m-1} (P_{2t} \wedge P_s + P_{2t+1} \wedge P_s)\right) = \sum_{0 \le i < j < m} P_i \wedge P_j = \gamma_2(\Omega_m).$$
Each of the $r = \lfloor m/2 \rfloor$ summands is a `(2, 2)` `ProductForm`. In particular, at $m = 6$ ($N = 12$), $\gamma_2(\Omega_6)$ achieves $\dim \ker(\Lambda^4 \to \Lambda^8) = 1$ ALREADY at $\operatorname{partRank} \le 3$ (compared to the sufficient threshold $15$). $\square$

**Negative Control `N48.1` (`[FALSIFIED — COUNTEREXAMPLE]` for Naive Multi-Form Pointwise-Vanishing Span).**
At $s = 1$, Theorem 1.4a achieved linear threshold $2^k - 1$ via `form_collinear`: $(\forall v, B(v) = 0 \implies U(v) = 0) \implies U \in \operatorname{span}(B)$. One might hope to cut Theorem 1.4b's quadratic threshold $(2^k - 2) s(s + 1) + 1$ down to linear $(2^k - 2) s + 1$ by using $(\forall v, B_1(v) = \dots = B_s(v) = 0 \implies U_i(v) = 0) \implies U_i \in \operatorname{span}(B_1, \dots, B_s)$. **This implication is FALSE for $s \ge 3$:** on $\mathbb{F}_2^4$ ($k = 2$, $s = 3$), the three linearly independent 2-forms $f_1 = e_0 \wedge e_3 + e_1 \wedge e_2$, $f_2 = e_0 \wedge e_2 + e_0 \wedge e_3 + e_1 \wedge e_3$, $f_3 = e_2 \wedge e_3$ vanish simultaneously on ONLY $1$ of the $35$ two-planes of $\mathrm{Gr}(2, 4)$ (namely $\operatorname{span}(e_0, e_1)$); hence the space of 2-forms vanishing on $\{f_1 = f_2 = f_3 = 0\}$ has dimension $5 > 3$ (e.g. $e_0 \wedge e_2 \notin \operatorname{span}(f_1, f_2, f_3)$ vanishes on $\{f_1 = f_2 = f_3 = 0\}$). Thus reducing $(2^k - 2) s(s + 1) + 1$ to linear $O(2^k s)$ requires genuinely exploiting the high partition-rank condition of $B_1, \dots, B_s$.

---

## Section 2: Moonshot 2A — Rim Wall 48A & 100% Unstructured Arbitrary-Quartic `(4, 4)` Degree-8 `MM_n` Collapse Using ONLY Linear Cuts

### 2.1 Rim Wall 48A: Falsification of Abstract Degree-4 Subspace Peeling (`W48A`) `[FALSIFIED — COUNTEREXAMPLE]`

In Track 44 (`chronological_cubic_sliceRank_peeling`), ANY abstract subspace $R \subseteq \mathrm{IsDegLe}\; 3(E)$ and ANY $A_1, \dots, A_n, B_1, \dots, B_n \in R$ with $\sum_{i=1}^n A_i B_i \in \mathrm{IsDegLe}\; 3$ collapsed to an element of $R$ on a linear subspace $K \le E$ of codimension $\le 18 n^2 + n$, with zero assumptions on how $R$ was generated. **For degree 4, this abstract statement is FALSE even at $n = 2$!**

**Theorem 2.1 (Rim Wall 48A — Pure-`(4, 4)` `n = 2` Non-Collapsibility of Abstract Degree-4 Subspaces).**
*For every $R_0 \ge 3$, let $E := (\mathbb{F}_8)^{2 R_0} \cong \mathbb{F}_2^{6 R_0}$, and let $q_0, q_1, q_2 : E \to \mathbb{F}_2$ be three quadratic polynomials whose top 2-forms $\eta_0, \eta_1, \eta_2 \in \Lambda^2(E)$ are the three $\mathbb{F}_2$-components of the standard nondegenerate $\mathbb{F}_8$-symplectic form (Track 39: every nonzero combination of $\eta_0, \eta_1, \eta_2$ has exact symplectic rank $6 R_0$). Define the 4 pure-degree-4 polynomials:*
$$A_1 := q_0 q_1, \qquad B_1 := q_0 q_1, \qquad A_2 := 1 + q_1 + q_2 + q_0 q_2, \qquad B_2 := q_0 + q_1 + q_1 q_2,$$
*and let $R := \operatorname{span}_{\mathbb{F}_2}(1, A_1, B_1, A_2, B_2) \subseteq \mathrm{IsDegLe}\; 4(E)$ (dimension $4$). Then:*
1. $A_1(x) B_1(x) + A_2(x) B_2(x) = q_0(x)$ identically on $E$ (exact degree $2$, high symplectic rank $6 R_0$).
2. *For EVERY linear subspace $K \le E$ of codimension $c \le 3 R_0 - 8$, $q_0|_K \notin R|_K$.*

*Proof.*
1. Using $q_i^2 = q_i$ over $\mathbb{F}_2$: $A_1 B_1 = q_0 q_1$, and
   $$A_2 B_2 = (q_0 + q_1 + q_1 q_2) + (q_0 q_1 + q_1 + q_1 q_2) + (q_0 q_2 + q_1 q_2 + q_1 q_2) + (q_0 q_2 + q_0 q_1 q_2 + q_0 q_1 q_2) = q_0 + q_0 q_1.$$
   Summing gives $A_1 B_1 + A_2 B_2 = q_0$.
2. Suppose $K \le E$ has codimension $c \le 3 R_0 - 8$, and $q_0|_K \in R|_K$, i.e. on $K$ there exist scalars $c_0, d_1, d_2, d_3 \in \mathbb{F}_2$ such that
   $$q_0 + c_0 + d_1(q_0 q_1) + d_2(1 + q_1 + q_2 + q_0 q_2) + d_3(q_0 + q_1 + q_1 q_2) = 0.$$
   On $K$, every nonzero combination of $\eta_0|_K, \eta_1|_K, \eta_2|_K$ retains symplectic rank $\ge 6 R_0 - 2c \ge 16 \ge 2 \cdot 2 \cdot 3 + 2 = 14$. Taking $\operatorname{topForm}_4$ on $K$ yields
   $$d_1 (\eta_0|_K \wedge \eta_1|_K) + d_2 (\eta_0|_K \wedge \eta_2|_K) + d_3 (\eta_1|_K \wedge \eta_2|_K) = 0 \quad \text{in } \Lambda^4(K).$$
   By Track 39 (`s = 3, k = 2`, or Theorem 2.2 below at $(d, p) = (2, 0)$), $\eta_0|_K \wedge \eta_1|_K, \eta_0|_K \wedge \eta_2|_K, \eta_1|_K \wedge \eta_2|_K$ are linearly independent, forcing $d_1 = d_2 = d_3 = 0$. What remains is $q_0|_K = c_0$, contradicting $\operatorname{rank}(\eta_0|_K) \ge 16 > 0$. $\square$

*(Structural Lesson: Rim Wall 48A occurs ONLY because $R$ was handed degree-4 elements $q_0 q_1, q_0 q_2, q_1 q_2$ whose virtual quadratic factor $q_0$ does NOT belong to $R$! In an actual `MCProgram` $P$ built chronologically from good degree-$\le 3$ wires $G$, every degree-4 wire must be synthesized from $G$ — forcing all high-rank quadratic factors $Q_1, \dots, Q_r$ to live **inside $G$**!)*

---

### 2.2 The 7-Line Universal `(d, p)` Square-Free $Q$-Ideal Theorem (`T48.6`) & $4r$ Degree-6 Cut Lemma (`T48.7`) `[PROVED / VERIFIED IN PYTHON]`

For any $Q : \mathrm{Fin}\, r \to \Lambda^2(E)$ and subset $S \subseteq \mathrm{Fin}\, r$, write $Q_S := \bigwedge_{i \in S} Q_i \in \Lambda^{2|S|}(E)$ (well-defined in char $2$ since $\Lambda^*(E)$ is commutative).

**Lemma 2.2a (5-Line Ideal-Pullback Lemma).**
*Let $m, p \in \mathbb{N}$ and $Q_1, \dots, Q_r \in \Lambda^2(E)$ satisfy*
$$\forall c \in \mathbb{F}_2^r \setminus \{0\}, \qquad \operatorname{rank}\!\left(\sum_{i=1}^r c_i Q_i\right) \;\ge\; 2(2m + p - 2) r + 2 \quad (\text{or } \ge 2 \text{ if } 2m + p < 2).$$
*Then for ANY disjoint subsets $S, T \subseteq [r]$ with $|S| = m$ and ANY $\alpha \in \Lambda^p(E)$:*
$$Q_S \wedge \alpha \in \sum_{j \in T} Q_j \wedge \Lambda^{2m + p - 2}(E) \qquad \Longrightarrow \qquad \alpha \in \sum_{j \in S \cup T} Q_j \wedge \Lambda^{p - 2}(E),$$
*where for $p \in \{0, 1\}$, $\sum_{j \in S \cup T} Q_j \wedge \Lambda^{p - 2}(E) := \{0\}$ (so $\alpha = 0$).*

*Proof.* By induction on $m \ge 0$.
- **Base $m = 0$:** $S = \emptyset$ and $Q_\emptyset = 1$, so the hypothesis is literally $\alpha \in \sum_{j \in T} Q_j \wedge \Lambda^{p - 2}(E)$ (and if $p < 2$, $\Lambda^{p - 2} = 0$ gives $\alpha = 0$).
- **Step $m - 1 \to m$ ($m \ge 1$):** Pick $a \in S$ and set $S' := S \setminus \{a\}$ ($|S'| = m - 1$), $T' := T \cup \{a\}$ (so $S' \cap T' = \emptyset$ and $S' \cup T' = S \cup T$). The hypothesis gives $\Theta_j \in \Lambda^{2m + p - 2}(E)$ ($j \in T$) such that
  $$Q_a \wedge (Q_{S'} \wedge \alpha) + \sum_{j \in T} Q_j \wedge \Theta_j = 0 \quad \text{in } \Lambda^{2m + p}(E).$$
  This is a Track 39 syzygy on the $|T| + 1 \le r$ forms $\{Q_a\} \cup \{Q_j : j \in T\}$ at degree $k := 2m + p - 2$.
  - If $k = 0$ (i.e. $m = 1, p = 0$): linear independence of $Q_a, Q_T$ ($\min \operatorname{rank} \ge 2$) immediately forces $\alpha = 0$.
  - If $k = 1$ (i.e. $m = 1, p = 1$): `Track39` (`exterior_kform_koszul_rigidity_all_s_k` at $k = 1$, threshold $2(|T| + 1) + 2 \le 2r + 2$) immediately forces $\alpha = 0$.
  - If $k \ge 2$: since $\min \operatorname{rank} \ge 2 k r + 2 \ge 2 k (|T| + 1) + 2$, `Track39` gives $Q_{S'} \wedge \alpha \in \sum_{j \in T'} Q_j \wedge \Lambda^{k - 2}(E) = \sum_{j \in T'} Q_j \wedge \Lambda^{2(m-1) + p - 2}(E)$.
  Applying the induction hypothesis to $(S', T')$ yields $\alpha \in \sum_{j \in S' \cup T'} Q_j \wedge \Lambda^{p - 2}(E) = \sum_{j \in S \cup T} Q_j \wedge \Lambda^{p - 2}(E)$. $\square$

**Theorem 2.2 (`universal_squarefree_Q_ideal` — `T48.6`, 2-Line Proof!).**
*Let $d \ge 1$, $p \ge 0$, and $Q_1, \dots, Q_r \in \Lambda^2(E)$ satisfy $\min_{c \ne 0} \operatorname{rank}(Q[c]) \ge 2(2d + p - 2) r + 2$ (or $\ge 2$ if $d = 1, p = 0$). If $\alpha_I \in \Lambda^p(E)$ ($I \in \binom{[r]}{d}$) satisfy*
$$\sum_{I \in \binom{[r]}{d}} Q_I \wedge \alpha_I = 0 \quad \text{in } \Lambda^{2d + p}(E),$$
*then for EVERY $I_0 \in \binom{[r]}{d}$, $\alpha_{I_0} \in \sum_{m=1}^r Q_m \wedge \Lambda^{p - 2}(E)$ (and in particular $\alpha_{I_0} = 0$ when $p \in \{0, 1\}$).*

*Proof.* Fix any $I_0 \in \binom{[r]}{d}$. Every $I \in \binom{[r]}{d} \setminus \{I_0\}$ must contain at least one element $j \in T := [r] \setminus I_0$, hence
$$Q_{I_0} \wedge \alpha_{I_0} = \sum_{I \ne I_0} Q_I \wedge \alpha_I \in \sum_{j \in [r] \setminus I_0} Q_j \wedge \Lambda^{2d + p - 2}(E).$$
Apply Lemma 2.2a with $S := I_0$ ($|S| = d$) and $T := [r] \setminus I_0$. $\square$

- **Four Immediate Specializations Used in Degree-8 Collapse:**
  1. **$(d, 0)$ ($d = 2, 3, 4$, thresholds $4r + 2, 8r + 2, 12r + 2$):** $\{Q_I : |I| = d\}$ is linearly independent in $\Lambda^{2d}(E)$.
  2. **$(d, 1)$ ($d = 2$, threshold $6r + 2$):** $\sum_{a<b} Q_a \wedge Q_b \wedge L_{ab} = 0 \implies L_{ab} = 0$.
  3. **$(2, 2)$ (threshold $8r + 2$):** $\sum_{a<b} Q_a \wedge Q_b \wedge q_{ab} = 0 \implies \forall a < b,\; q_{ab} \in \operatorname{span}_{\mathbb{F}_2}(Q_1, \dots, Q_r)$.
  4. **$(2, 3)$ (threshold $10r + 2$):** $\sum_{a<b} Q_a \wedge Q_b \wedge T_{ab} = 0 \implies \forall a < b,\; T_{ab} = \sum_{m=1}^r \ell_{abm} \wedge Q_m$, hence $\operatorname{sliceRank}(T_{ab}) \le r$!

**Lemma 2.3 (`deg6_triple_quad_4r_cut_bound` — `T48.7`).**
*Let $Q_1, \dots, Q_r \in \Lambda^2(E)$, $q_{ab} = q_{ba} \in \Lambda^2(E)$ ($1 \le a < b \le r$), $\delta_J \in \mathbb{F}_2$ ($J \in \binom{[r]}{3}$), and $C_1, \dots, C_n, C'_1, \dots, C'_n \in \Lambda^3(E)$ satisfy*
$$\sum_{J \in \binom{[r]}{3}} \delta_J Q_J \;+\; \sum_{1 \le a < b \le r} Q_a \wedge Q_b \wedge q_{ab} \;+\; \sum_{i=1}^n C_i \wedge C'_i \;=\; 0 \quad \text{in } \Lambda^6(E).$$
*Then for EVERY $v = (x, y, z) \in E^3$,*
$$\operatorname{sliceRank}\!\left(\sum_{i=1}^n C_i(v) \cdot C'_i + \sum_{i=1}^n C'_i(v) \cdot C_i\right) \;\le\; 6 n + 4 r.$$

*Proof.* Fix $v = (x, y, z) \in E^3$. Consider the subspace $K_1 := \bigcap_{m=1}^r (\ker \iota_x Q_m \cap \ker \iota_y Q_m \cap \ker \iota_z Q_m) \le E$ ($\operatorname{codim}_E(K_1) \le 3r$).
- In $\iota_z \iota_y \iota_x(Q_a \wedge Q_b \wedge Q_c)$, every term in the Leibniz expansion distributes $\{x, y, z\}$ among three degree-2 forms as $(1,1,1)$ or $(2,1,0)$, so EVERY term has at least one factor $\iota_u Q_m$ ($u \in \{x,y,z\}$) and vanishes identically on $K_1$.
- In $\iota_z \iota_y \iota_x(Q_a \wedge Q_b \wedge q_{ab})$, every term containing $\iota_u Q_a$ or $\iota_u Q_b$ vanishes on $K_1$. The ONLY surviving terms on $K_1$ occur when two of $\{x, y, z\}$ contract one of $\{Q_a, Q_b\}$ and the third contracts $q_{ab}$:
  $$\bigl(Q_a(x,y)\iota_z q_{ab} + Q_a(x,z)\iota_y q_{ab} + Q_a(y,z)\iota_x q_{ab}\bigr) \wedge Q_b \;+\; \bigl(Q_b(x,y)\iota_z q_{ab} + Q_b(x,z)\iota_y q_{ab} + Q_b(y,z)\iota_x q_{ab}\bigr) \wedge Q_a.$$
  Summing over all $1 \le a < b \le r$ and regrouping by $Q_m$ ($1 \le m \le r$) gives $\sum_{m=1}^r \ell_m \wedge Q_m|_{K_1}$, where
  $$\ell_m := \sum_{a \ne m} \bigl(Q_a(x,y)\iota_z q_{am} + Q_a(x,z)\iota_y q_{am} + Q_a(y,z)\iota_x q_{am}\bigr) \in \Lambda^1(E).$$
- Set $K_2 := K_1 \cap \bigcap_{m=1}^r \ker(\ell_m)$ ($\operatorname{codim}_E(K_2) \le 4r$). Then $\iota_z \iota_y \iota_x\bigl(\sum \delta_J Q_J + \sum Q_a \wedge Q_b \wedge q_{ab}\bigr)\big|_{K_2} = 0$.
- Finally, intersect $K_2$ with Track 44's $6n$ linear cuts `tripleCuts` for $(C_i, C'_i, x, y, z)$ (`Track44SliceRankCore.lean` line 276), yielding $W \le K_2$ of codimension $\le 6n + 4r$ on which $\sum_i (C_i(v) C'_i + C'_i(v) C_i)|_W = \iota_z \iota_y \iota_x(\text{LHS})|_W = 0$. By `sliceRank_eq_minKillCodim`, $\operatorname{sliceRank} \le 6n + 4r$. $\square$

---

### 2.3 Headline: 100% Unstructured Arbitrary-Quartic `(4, 4)` Degree-8 `MM_n` & `f2MatSq` Collapse (`T48.8`) `[PROVED / VERIFIED IN PYTHON]`

Define `IsDeg3OrArbitraryQuarticQuarticProgram t P` identically to Track 44's `IsDeg3OrArbitraryCubicCubicProgram t P` (`Track44UnstructuredDeg6MM.lean` line 520), simply replacing `IsDegLe 3` on the two operands of each non-`IsGoodDeg3Gate` gate by **`IsDegLe 4`** — with **ZERO** contraction-rank, slice-rank, or partition-rank hypothesis!

Set the uniform quadratic-pool threshold and cut budget:
$$R_{\mathrm{peel}}(t) := 12 t^3 + 2 t^2 - 2 t + 2 \quad (t \ge 1), \qquad B_8(t) := 6 t^5 + 9 t^4 + 4 t^3 + 7 t^2 + 4 t.$$

**Theorem 2.4 (`unstructured_deg8_quartic_quartic_collapse_to_deg3` & `track48_unstructured_deg8_mm` — `T48.8`).**
*Let $P : \mathrm{MCProgram}\; N\; m$ satisfy `IsDeg3OrArbitraryQuarticQuarticProgram t P`. Then there exist a linear subspace $W \le \mathbb{F}_2^N$ of codimension $\operatorname{codim}(W) \le B_8(t)$ and a pure `IsDegLe 3` program $P'$ on $W$ satisfying:*
1. $\forall i,\; \mathrm{IsDegLe}\; 3\,(P'.\mathrm{wireZ2}\; i|_W)$,
2. $\forall i,\; (P'.\mathrm{wireZ2}\; i|_W = P.\mathrm{wireZ2}\; i|_W) \lor (P'.\mathrm{wireZ2}\; i|_W = 0)$,
3. $\mathrm{degQuotDimOn}\; P'\; 2\; W \le \mathrm{degQuotDim}\; P\; 2$,
4. *Every globally $\mathrm{IsDegLe}\; 3$ affine wire combination of $P$ agrees on $W$ with an affine wire combination of $P'$.*
*Consequently, for any `MCCircuit` $C$ computing `f2MM n` (resp. `f2MatSq n`) satisfying `IsDeg3OrArbitraryQuarticQuarticProgram t C.program`:*
$$R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n - \lfloor\sqrt{d_2 + B_8(t)}\rfloor}\right) \le 3150 \cdot \mathrm{mcSize}(C), \qquad R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{\lfloor n/2 \rfloor - \lfloor\sqrt{d_2 + B_8(t)}\rfloor}\right) \le 3150 \cdot \mathrm{mcSize}(C),$$
*conquering up to **$t = o(n^{2/5})$ completely unstructured arbitrary-quartic `(4, 4)` degree-8 gates** (and $t = o(n^{2/3})$ for 2-layer `(2, 2) + (4, 4)` circuits, where $r \le 2 t_4$ yields cubic budget $O(t^3)$)!*

*Proof (Chronological Quadratic-Pool Cascade).*
If $t = 0$, take $W = \top$ and $P' = P$ ($B_8(0) = 0$). Assume $t \ge 1$, and order the bad wires `badWires P` strictly chronologically as $b_1 < b_2 < \dots < b_s$ ($s \le t$). Let $G(k)$ denote the subspace of affine combinations of good wires with index $< k$ (every element of $G(k)$ is globally `IsDegLe 3`). Define `Relation4 P b a` to mean: $a_b = 1$, $\forall i, a_i \ne 0 \implies i \in \mathrm{badWires}\; P \land i \le b$, and $\mathrm{IsDegLe}\; 4\,(\mathrm{wires}\; P\; 0\; a)$.

We construct by induction on $j = 0, 1, \dots, s$:
- a decreasing chain of subspaces $\mathbb{F}_2^N = W^{(0)} \ge W^{(1)} \ge \dots \ge W^{(s)}$,
- a chronological quadratic pool $\mathcal{Q}^{(j)} = \{(Q_1, \mathrm{birth}_1), \dots, (Q_{r_j}, \mathrm{birth}_{r_j})\}$ with non-decreasing birth indices $\mathrm{birth}_1 \le \dots \le \mathrm{birth}_{r_j} \le b_j$, such that each $Q_m \in G(\mathrm{birth}_m)$ satisfies `onSpace W^{(j)} 2 Q_m`, and **all** nonzero linear combinations of $\operatorname{topForm}_2(Q_m|_{W^{(j)}})$ have symplectic rank $\ge R_{\mathrm{peel}}(t)$,
- a total count of quadratics born so far $\le j(j + 1)$ (so $r_j \le j(j + 1)$, and in particular $r_{j-1} \le j(j - 1) \le t(t - 1)$),
- for every $i \le j$ for which $\exists a, \mathrm{Relation4}\; P\; b_i\; a$, a chosen relation $a^{(i)}$ and an explicit representation on $W^{(j)}$:
  $$\mathrm{wires}\; P\; 0\; a^{(i)} \;=\; \sum_{\substack{1 \le a < b \le r_j \\ \mathrm{birth}_a, \mathrm{birth}_b \le b_i}} \varepsilon^{(i)}_{ab} Q_a Q_b \;+\; C_i \qquad \text{on } W^{(j)}, \qquad C_i \in G(b_i). \tag{$\dagger_j$}$$

**Chronological Pool-Peeling Subroutine:** Whenever new quadratics with birth index $b_j$ are appended to $\mathcal{Q}$ (preserving non-decreasing $\mathrm{birth}$) and some nonzero combination $\sum_m c_m \operatorname{topForm}_2(Q_m|_W)$ has symplectic rank $< R_{\mathrm{peel}}(t)$ (hence $\le R_{\mathrm{peel}}(t) - 2$, since symplectic rank is even), pick $m^* := \max\{m : c_m = 1\}$ (largest index $\implies$ largest $\mathrm{birth}$!). Cut a maximal isotropic subspace of $\sum_m c_m \operatorname{topForm}_2(Q_m|_W)$ ($\le (R_{\mathrm{peel}}(t) - 2)/2$ cuts) plus $1$ affine-tail cut (`const_on_cut`), reducing $\sum_m c_m Q_m = e \in \mathbb{F}_2$ on the new subspace $W' \le W$. Substitute $Q_{m^*} = \sum_{m < m^*} c_m Q_m + e$ into every existing representation $(\dagger)$: for every $a \ne m^*$, $Q_a Q_{m^*} = \sum_{m < m^*, m \ne a} c_m Q_a Q_m + (c_a + e) Q_a$. Because $m < m^* \implies \mathrm{birth}_m \le \mathrm{birth}_{m^*}$ and $Q_a \in G(\mathrm{birth}_a)$, EVERY surviving product preserves $\mathrm{birth} \le b_i$ and the linear remainder $(c_a + e) Q_a$ absorbs into $C_i \in G(b_i)$! Drop $m^*$ from the pool and repeat until $\min_{c \ne 0} \operatorname{rank}(Q[c]) \ge R_{\mathrm{peel}}(t)$.
*Crucial termination bound:* Each drop removes one quadratic permanently. Since at most $t(t + 1)$ quadratics are ever born across all $s \le t$ steps, **at most $t(t + 1)$ drops occur in total**, costing at most $t(t + 1) \cdot \bigl((R_{\mathrm{peel}}(t) - 2)/2 + 1\bigr) = 6 t^5 + 7 t^4 + t^2 + t$ total linear cuts!

**Inductive Step $j - 1 \to j$ ($1 \le j \le s$):**
If no `Relation4 P b_j a` exists, set $W^{(j)} := W^{(j-1)}$, $\mathcal{Q}^{(j)} := \mathcal{Q}^{(j-1)}$, and move to $j + 1$.
Otherwise, pick a relation $a^{(j)}$ satisfying `Relation4 P b_j a^{(j)}`, let $S := \{i \le j : a^{(j)}_{b_i} = 1\}$ ($|S| = n \le j \le t$), and write $F_j := \mathrm{wires}\; P\; 0\; a^{(j)} = \sum_{i \in S} f_i \cdot h_i$, where $f_i, h_i$ are globally `IsDegLe 4` affine combinations of wires strictly $< b_i \le b_j$.
- **Eliminating earlier bad wires inside $f_i, h_i$:** For each $i \in S$, because $f_i$ is globally `IsDegLe 4` and good wires are globally `IsDegLe 3`, subtracting the good-wire part of $f_i$ leaves a globally `IsDegLe 4` combination of bad wires strictly $< b_i$. Eliminating its leading bad wires downward using the chosen relations $a^{(k)}$ ($k < i$) and substituting $(\dagger_{j-1})$ expresses BOTH $f_i$ and $h_i$ on $W^{(j-1)}$ as:
  $$f_i = P_i(Q) + C_i, \qquad h_i = P'_i(Q) + C'_i, \qquad P_i(Q) = \sum_{a < b} \alpha^{(i)}_{ab} Q_a Q_b,\quad P'_i(Q) = \sum_{a < b} \beta^{(i)}_{ab} Q_a Q_b,$$
  with $C_i, C'_i \in G(b_j)$ and all participating $Q_a, Q_b \in \mathcal{Q}^{(j-1)}$ ($r := r_{j-1} \le j(j - 1)$).
- Expanding $F_j = \sum_{i \in S} (P_i(Q) + C_i)(P'_i(Q) + C'_i)$ pointwise on $W^{(j-1)}$ (using $Q_m^2 = Q_m$):
  $$F_j = \sum_{|I| = 4} \gamma_I Q_I + \sum_{|J| = 3} \delta_J Q_J + \sum_{a < b} \varepsilon_{ab} Q_a Q_b + \sum_{a < b} Q_a Q_b \cdot \tau_{ab} + \sum_{i \in S} C_i C'_i,$$
  where $\tau_{ab} := \sum_{i \in S} (\alpha^{(i)}_{ab} C'_i + \beta^{(i)}_{ab} C_i) \in V_\tau \le \operatorname{span}\{C_i, C'_i : i \in S\} \subseteq G(b_j)$, so **$\dim V_\tau \le 2n$**!
- **Stage Deg 8 $\to$ 7 (0 cuts):** Since $F_j$ is `IsDegLe 4` and all other terms have degree $\le 7$, $\sum_{|I|=4} \gamma_I Q_I = 0$ in $\Lambda^8(W^{(j-1)})$. Since $R_{\mathrm{peel}}(t) \ge 12 r + 2$, Theorem 2.2 at $(4, 0)$ forces $\gamma_I = 0$ for all $|I| = 4$, killing $\sum \gamma_I Q_I \equiv 0$ identically pointwise!
- **Stage Deg 7 $\to$ 6 ($\le 2nr$ cuts):** The degree-7 top form is $\sum_{a < b} Q_a \wedge Q_b \wedge \operatorname{topForm}_3(\tau_{ab}) = 0$ in $\Lambda^7(W^{(j-1)})$. Since $R_{\mathrm{peel}}(t) \ge 10 r + 2$, Theorem 2.2 at $(2, 3)$ gives $\operatorname{sliceRank}(\operatorname{topForm}_3(\tau_{ab})) \le r$ for every $a < b$. Pick a basis $\tau^{(1)}, \dots, \tau^{(d_\tau)}$ ($d_\tau \le 2n$) of $V_\tau$ chosen from $\{\tau_{ab}\}$; cutting $\le r$ hyperplanes per basis element ($\le 2 n r$ cuts total) yields $W_2 \le W^{(j-1)}$ on which EVERY $\tau^{(u)}$ — hence EVERY $\tau_{ab} \in V_\tau$ — has degree $\le 2$ (`onSpace W_2 2`)!
- **Stage Deg 6 $\to$ 5 ($\le 3n(n+1) + 4nr$ cuts):** On $W_2$, the degree-6 top form is
  $$\sum_{|J| = 3} \delta_J Q_J + \sum_{a < b} Q_a \wedge Q_b \wedge \operatorname{topForm}_2(\tau_{ab}) + \sum_{i \in S} \operatorname{topForm}_3(C_i) \wedge \operatorname{topForm}_3(C'_i) = 0 \quad \text{in } \Lambda^6(W_2).$$
  Applying Lemma 2.3 (`T48.7`) iteratively to Track 44's `pivot_identity` for $n$ steps (the $q$-th step cuts at most $6q + 4r$ hyperplanes, summing to $3n(n+1) + 4nr$ cuts) yields $W_3 \le W_2$, $r_1 \in G(b_j)$, and $q'_i, D_i \in G(b_j)$ (`onSpace W_3 2 q'_i`, `onSpace W_3 3 D_i`) such that $\sum_{i \in S} C_i C'_i = r_1 + \sum_{i=1}^n q'_i D_i$ on $W_3$!
  Total cuts from $W^{(j-1)}$ to $W_3$ are $\le 6nr + 3n(n+1)$, so on $W_3$ the pool $\mathcal{Q}^{(j-1)}$ still has
  $$\min_{c \ne 0} \operatorname{rank}(Q|_{W_3}[c]) \;\ge\; R_{\mathrm{peel}}(t) - 2\bigl(6nr + 3n(n+1)\bigr) \;\ge\; 8r + 2.$$
  Now on $W_3$, $\sum q'_i D_i$ has degree $\le 5$, so the degree-6 syzygy on $W_3$ is purely $\sum_{a<b} Q_a \wedge Q_b \wedge \bigl(\operatorname{topForm}_2(\tau_{ab}) + \sum_{c>b} \delta_{abc} Q_c\bigr) = 0$. By Theorem 2.2 at $(2, 2)$ (threshold $8r + 2$), for every $a < b$ (and in particular every basis element $\tau^{(u)}$), $\operatorname{topForm}_2(\tau^{(u)}|_{W_3}) \in \operatorname{span}(Q_1|_{W_3}, \dots, Q_r|_{W_3})$, so $\tau^{(u)}|_{W_3} = \sum_{m=1}^r \lambda^{(u)}_m Q_m|_{W_3} + L^{(u)} + e^{(u)}$ with $L^{(u)} \in \Lambda^1(W_3), e^{(u)} \in \mathbb{F}_2$. Substituting into $\sum Q_a Q_b \tau_{ab}$ (using $Q_a Q_b Q_m = Q_a Q_b$ for $m \in \{a, b\}$) leaves degree-6 part $\sum_{|J|=3} \delta'_J Q_J = 0$ in $\Lambda^6(W_3)$; Theorem 2.2 at $(3, 0)$ (threshold $8r + 2$) forces $\delta'_J = 0$ for all $|J| = 3$, killing all degree-6 $Q_J$ terms identically pointwise!
- **Stage Deg 5 $\to$ 4 ($\le 2n + 6n^2$ cuts):** Cut the $d_\tau \le 2n$ linear forms $L^{(1)} = \dots = L^{(d_\tau)} = 0$ to reach $W_4 \le W_3$, killing EVERY $L_{ab} = 0$ identically! On $W_4$, $\sum_{i=1}^n q'_i D_i$ must have degree $\le 4$ (since $F_j$ and all $Q_a Q_b, Q_m, r_1$ have degree $\le 4$). Apply Track 44's `cascade_step (p := 2, q := 3)` ($\le 6 n^2$ cuts) to obtain $W_5 \le W_4$, $r_2 \in G(b_j)$, and $q''_i, \tilde{q}_i \in G(b_j)$ (`onSpace W_5 2`) such that on $W_5$,
  $$F_j = \sum_{a < b} \varepsilon'_{ab} Q_a Q_b + \sum_{i=1}^n q''_i \tilde{q}_i + C_{\mathrm{new}}, \qquad C_{\mathrm{new}} \in G(b_j).$$
- **Append & Re-Peel:** Append the $\le 2n \le 2j$ new quadratics $\{q''_i, \tilde{q}_i\}$ (all with birth index $b_j$, supported in $G(b_j)$!) to $\mathcal{Q}^{(j-1)}$, and run the Chronological Pool-Peeling Subroutine to restore $\min \operatorname{rank} \ge R_{\mathrm{peel}}(t)$ on $W^{(j)} \le W_5$, closing $(\dagger_j)$!

**Final Degree 4 $\to$ 3 Elimination (0 extra cuts!) & Circuit Rebuild:**
Set $W := W^{(s)}$. The total codimension of $W$ is at most:
$$\underbrace{6 t^5 + 7 t^4 + t^2 + t}_{\text{all } \le t(t+1) \text{ pool drops}} + \underbrace{\sum_{j=1}^t \bigl(6 j^2(j - 1) + 9 j^2 + 5 j\bigr)}_{= \frac{3}{2} t^4 + 4 t^3 + \frac{11}{2} t^2 + 3 t} \;\le\; 6 t^5 + 9 t^4 + 4 t^3 + 7 t^2 + 4 t = B_8(t).$$
Now let $f = \mathrm{wires}\; P\; c\; \alpha$ be ANY globally `IsDegLe 3` wire combination supported on wires $< \mathrm{idx}$. Subtracting its good wires leaves a globally `IsDegLe 3` (hence `IsDegLe 4`) combination of bad wires $< \mathrm{idx}$; eliminating its bad wires downward using the chosen `Relation4`s $a^{(i)}$ and $(\dagger_s)$ expresses $f$ on $W$ as
$$f = \sum_{\substack{1 \le a < b \le r_s \\ \mathrm{birth}_a, \mathrm{birth}_b < \mathrm{idx}}} \eta_{ab} Q_a Q_b + g, \qquad g \in G(\mathrm{idx}).$$
Since both $f$ and $g$ are `IsDegLe 3`, $\sum_{a < b} \eta_{ab} Q_a \wedge Q_b = 0$ in $\Lambda^4(W)$. Because $R_{\mathrm{peel}}(t) \ge 4 t(t + 1) + 2 \ge 4 r_s + 2$, Theorem 2.2 at $(2, 0)$ forces **$\eta_{ab} = 0$ for ALL $a < b$**! Thus $f = g \in G(\mathrm{idx})$ identically on $W$ with **ZERO extra cuts**! Rebuilding $P'$ by zeroing bad gates and rewiring every good gate on $W$ (verbatim from `Track44UnstructuredDeg6MM.lean` lines 763–926) completes the proof and feeds directly into Track 30's `MM_n` and `f2MatSq` tensor-rank extractors. $\square$

---

## Section 3: Moonshot 2B — Nonlinear Variety-Cut Non-Erasure (`Wish Lemma 2C`), Determinantal Minimum Degree, & Rim Wall 48B

### 3.1 Unconditional Zero-Log-Loss Variety-Cut Output-Dimension Non-Erasure (`T48.9`) `[PROVED / VERIFIED IN PYTHON]`

**Lemma 3.1a (3-Line Reed–Muller Minimum-Weight / Warning Theorem over $\mathbb{F}_2$).**
*Every nonzero Boolean function $P : \mathbb{F}_2^N \to \mathbb{F}_2$ of algebraic degree $\le D$ satisfies $|\mathrm{supp}(P)| \ge 2^{N - D}$. Consequently, if $P \not\equiv 0$ is supported inside an affine subspace of codimension $c$ in $\mathbb{F}_2^N$, then $\deg(P) \ge c$; and if $V = V(q_1, \dots, q_r) \subseteq \mathbb{F}_2^N$ is nonempty, then $|V| \ge 2^{N - \sum_{i=1}^r \deg(q_i)}$.*

*Proof.* Induction on $N$. Write $P(x', x_N) = x_N A(x') + B(x')$ ($\deg A \le D - 1, \deg B \le D$). If $A \equiv 0$, $|\mathrm{supp}(P)| = 2 |\mathrm{supp}(B)| \ge 2 \cdot 2^{(N-1)-D} = 2^{N-D}$. If $A \not\equiv 0$, $|\mathrm{supp}(P)| = |\mathrm{supp}(B)| + |\mathrm{supp}(A + B)| \ge |\mathrm{supp}(A)| \ge 2^{(N-1)-(D-1)} = 2^{N-D}$. The variety bound follows immediately from $P := \prod_{i=1}^r (1 + q_i)$ ($\deg P \le \sum \deg q_i$, $\mathrm{supp}(P) = V$). $\square$

**Lemma 3.1b (Elementary $(n - k)^2$ Determinantal Degree Floor).**
*For every $n \ge 1$, $0 \le k \le n$, and nonzero polynomial $g : \mathbb{F}_2^{n \times n} \to \mathbb{F}_2$ vanishing on $\{\operatorname{rank}(A) > k\}$, $\deg(g) \ge (n - k)^2$.*

*Proof.* Pick $A_0 \in \mathrm{supp}(g)$ of **maximum rank** $r \le k$ within $\mathrm{supp}(g)$. By invertible row/column operations ($\mathrm{GL}_n \times \mathrm{GL}_n$, preserving degree and rank), assume $A_0 = \operatorname{diag}(I_r, 0_{(n-r)\times(n-r)})$. Restrict $g$ to the $(n - r)^2$-dimensional affine slice $A(X) := \operatorname{diag}(I_r, X)$ ($X \in \mathbb{F}_2^{(n-r)\times(n-r)}$). For every $X \ne 0$, $\operatorname{rank}(A(X)) = r + \operatorname{rank}(X) > r$, so by maximality of $r$ in $\mathrm{supp}(g)$, $g(A(X)) = 0$ for all $X \ne 0$, while $g(A(0)) = g(A_0) = 1$. Thus $X \mapsto g(A(X))$ is $\delta_0$ on $\mathbb{F}_2^{(n-r)\times(n-r)}$, forcing $\deg(g) \ge (n - r)^2 \ge (n - k)^2$. $\square$

**Theorem 3.2 (`variety_cut_mm_output_non_erasure` — `T48.9`, Zero Log Loss!).**
*Let $n \ge 1$ and let $q_1, \dots, q_r \in \mathbb{F}_2[A, B]$ ($N = 2 n^2$ variables) be ANY polynomials with nonempty common zero set $V := V(q_1, \dots, q_r) \ne \emptyset$. Then the affine output dimension of $\mathrm{MM}_n$ restricted to $V$ satisfies:*
1. **Unconditional (all $n \ge 1$, zero $\log n$ error term!):**
   $$\dim_{\mathbb{F}_2} \operatorname{span}_{\mathbb{F}_2}\!\bigl\{1,\; (A B)_{ij}|_V : 1 \le i, j \le n\bigr\} - 1 \;\ge\; \left\lceil \frac{3}{4} n^2 \right\rceil - \sum_{i=1}^r \deg(q_i).$$
   In particular, NO $r < \frac{3}{8} n^2$ quadratic equations (with $V \ne \emptyset$) can ever force $A B = 0$ (or $A B = \mathrm{const}$) on $V$.
2. **Sharp Upgrade (proved for $n \le 3$; conditional on `[OPEN WISH LEMMA 48.1]` for $n \ge 4$):**
   $$\dim_{\mathbb{F}_2} \operatorname{span}_{\mathbb{F}_2}\!\bigl\{1,\; (A B)_{ij}|_V : 1 \le i, j \le n\bigr\} - 1 \;\ge\; n^2 - \sum_{i=1}^r \deg(q_i).$$

*Proof (7-Line Bi-Degree Reduction).*
Let $s := \dim_{\mathbb{F}_2}\operatorname{span}\{1, (A B)_{ij}|_V\} - 1 \in \{0, \dots, n^2\}$. Then there exist $n^2 - s$ linearly independent affine relations on $(A B)|_V$, i.e. an affine subspace $M_0 + U \subseteq \mathbb{F}_2^{n \times n}$ of dimension $\dim U = s$ such that $A B \in M_0 + U$ for every $(A, B) \in V$. Let $P := \prod_{i=1}^r (1 + q_i) \not\equiv 0$; then $\deg(P) \le \sum_{i=1}^r \deg(q_i)$ and $\mathrm{supp}(P) = V \subseteq \{(A, B) : A B \in M_0 + U\}$.
1. Let $k := \max\{\operatorname{rank}(A) : \exists B,\; P(A, B) = 1\} \in \{0, \dots, n\}$, and pick $(A_0, B_0) \in \mathrm{supp}(P)$ with $\operatorname{rank}(A_0) = k$.
2. Consider the linear map $T_{A_0} : B \mapsto A_0 B$ on $\mathbb{F}_2^{n \times n}$, which has $\dim \mathrm{im}(T_{A_0}) = k n$. Since $B_0 \in T_{A_0}^{-1}(M_0 + U)$, the preimage $\{B : A_0 B \in M_0 + U\}$ is an affine subspace of dimension $\dim \ker(T_{A_0}) + \dim(\mathrm{im}(T_{A_0}) \cap U) \le (n^2 - k n) + \min(k n, s)$, hence of **codimension $\ge \max(0, k n - s)$** in $\mathbb{F}_2^{n \times n}$.
3. By Lemma 3.1a, $B \mapsto P(A_0, B)$ (which is nonzero since $P(A_0, B_0) = 1$) has $\deg_B(P(A_0, \cdot)) \ge \max(0, k n - s)$.
4. Expand $P(A, B) = \sum_M c_M(A) M(B)$ in the $B$-monomial basis. Pick a $B$-monomial $M^*$ of degree $\ge \max(0, k n - s)$ with $c_{M^*}(A_0) = 1$ (so $c_{M^*} \not\equiv 0$).
5. For every $A$ with $\operatorname{rank}(A) > k$, maximality of $k$ gives $P(A, \cdot) \equiv 0$, hence by uniqueness of ANF in $B$, $c_{M^*}(A) = 0$. Thus $\mathrm{supp}(c_{M^*}) \subseteq \{\operatorname{rank}(A) \le k\}$.
6. Because distinct $B$-monomials cannot cancel in the ANF of $P$, $\deg(P) \ge \deg(c_{M^*}) + \deg(M^*)$.
7. **Unconditional bound (Lemma 3.1b):** $\deg(c_{M^*}) \ge (n - k)^2$, so $\deg(P) \ge (n - k)^2 + \max(0, k n - s)$.
   - If $k n \ge s$: $(n - k)^2 + k n - s = n^2 - k(n - k) - s \ge \lceil 3 n^2 / 4 \rceil - s$ (since $k(n - k) \le \lfloor n^2 / 4 \rfloor$).
   - If $k n < s$: $(n - k)^2 - (\frac{3}{4} n^2 - s) > (n - s/n)^2 - \frac{3}{4} n^2 + s = (\frac{n}{2} - \frac{s}{n})^2 \ge 0$, and since LHS is an integer, $(n - k)^2 \ge \lceil 3 n^2 / 4 \rceil - s$.
   Hence $\sum \deg(q_i) \ge \deg(P) \ge \lceil 3 n^2 / 4 \rceil - s$, giving (1).
   **Sharp upgrade:** Whenever $\deg(c_{M^*}) \ge n(n - k)$ (Theorem 3.3 below!), if $k n \ge s$ then $n(n - k) + k n - s = n^2 - s$, and if $k n < s$ then $n(n - k) = n^2 - k n > n^2 - s$; hence $\sum \deg(q_i) \ge n^2 - s$, giving (2)! $\square$

---

### 3.2 Exact Determinantal-Variety Minimum Degree Theorem (`T48.10`) `[PROVED / VERIFIED IN PYTHON]`

Let $D_{\min}(m, n, k) := \min\bigl\{\deg(g) : g : \mathbb{F}_2^{m \times n} \to \mathbb{F}_2,\; g \not\equiv 0,\; \mathrm{supp}(g) \subseteq \{\operatorname{rank}(A) \le k\}\bigr\}$.

**Theorem 3.3 (`determinantal_min_degree_boundary_and_lifting` — `T48.10`).**
*For all $1 \le m \le n$ and $0 \le k < m$:*
1. **Upper bound (all $m, n, k$):** $D_{\min}(m, n, k) \le n(m - k)$, attained both by every $(m - k)$-row-zero subspace indicator AND by the full indicator $\mathbf{1}_{\operatorname{rank}(A) \le k}(A) \equiv \sum_{U \le \mathbb{F}_2^n, \dim U = k} \mathbf{1}_{\operatorname{rowspan}(A) \subseteq U}(A) \pmod 2$.
2. **Exact value at $k = 0$:** $D_{\min}(m, n, 0) = m n$.
3. **Exact value at $k = 1$ (all $2 \le m \le n$):** $D_{\min}(m, n, 1) = n(m - 1)$.
4. **Exact value at $k = m - 1$ (all $1 \le m \le n$, including $\{\det(A) = 0\}$!):** $D_{\min}(m, n, m - 1) = n$.
5. **Rectangular Column-Lifting Step (all $n \ge m + 1$, all $1 \le k < m$):**
   If $D_{\min}(m, n - 1, k) = (n - 1)(m - k)$ and $D_{\min}(m, n - 1, k - 1) = (n - 1)(m - k + 1)$, then $D_{\min}(m, n, k) = n(m - k)$.
6. **Corollary (`n ≤ 3` Exact Sharp `MM_n` Non-Erasure):** For $n \in \{1, 2, 3\}$, EVERY $k \in \{0, \dots, n\}$ falls in $\{0, 1, n - 1, n\}$, so $D_{\min}(n, n, k) = n(n - k)$ unconditionally, proving **$D_{\min}(\{A B = 0\}) = n^2$** and **$\dim_{\mathbb{F}_2}\operatorname{span}\{1, (A B)_{ij}|_V\} - 1 \ge n^2 - \sum_{i=1}^r \deg(q_i)$** for all $n \le 3$!

*Proof.*
1. For any $A$ of rank $r \le k$, the number of $k$-dimensional subspaces $U \le \mathbb{F}_2^n$ containing $\operatorname{rowspan}(A)$ is the Gaussian binomial coefficient $\binom{n - r}{k - r}_2 = \prod_{i=0}^{k-r-1} \frac{2^{n-r-i} - 1}{2^{k-r-i} - 1}$, a ratio of odd integers, hence always odd ($\equiv 1 \pmod 2$). Thus $\mathbf{1}_{\operatorname{rank}(A) \le k} \equiv \sum_{\dim U = k} \mathbf{1}_{\operatorname{rowspan}(A) \subseteq U} \pmod 2$, and each summand is an indicator of a codimension-$n(m - k)$ linear subspace (degree $n(m - k)$).
2. At $k = 0$, $g = \delta_0$ on $\mathbb{F}_2^{m \times n}$ has degree $m n$.
3. **3-Line Proof for $k = 1$ (Reed–Muller Duality + Bipartite Edge Cover):** By Reed–Muller duality on $N = m n$ variables over $\mathbb{F}_2$, $D_{\min}(m, n, 1) \ge m n - n = n(m - 1)$ is equivalent to: every function on $S_{m, n, 1} = \{\operatorname{rank}(A) \le 1\}$ agrees with a polynomial of degree $\le n$. Let $M \subseteq [m] \times [n]$ be ANY monomial, with touched row set $R(M) \subseteq [m]$ and touched column set $C(M) \subseteq [n]$. Any $A \in S_{m, n, 1}$ has $A = u v^T$ ($u \in \mathbb{F}_2^m, v \in \mathbb{F}_2^n$), so $M(A) = 1 \iff (\forall i \in R(M), u_i = 1) \land (\forall j \in C(M), v_j = 1)$. Setting $L := \max(|R(M)|, |C(M)|) \le \max(m, n) = n$, pick $L$ pairs $(i_t, j_t) \in R(M) \times C(M)$ covering both $R(M)$ and $C(M)$; the degree-$L$ monomial $M' := \prod_{t=1}^L A_{i_t, j_t}$ satisfies $M'(A) = M(A)$ identically on $S_{m, n, 1}$! Hence every monomial (and thus every function) on $S_{m, n, 1}$ has degree $\le n$.
4. **6-Line Proof for $k = m - 1$ (Induction on $m \ge 1$, all $n \ge m$):**
   - Base $m = 1, k = 0$: $D_{\min}(1, n, 0) = n$ by (2).
   - Step $m - 1 \to m$ ($m \ge 2$): Suppose for contradiction that $g(r_1, A') \not\equiv 0$ ($r_1 \in \mathbb{F}_2^n$, $A' \in \mathbb{F}_2^{(m-1)\times n}$) vanishes on $\{\operatorname{rank} = m\}$ and has $\deg(g) \le n - 1$.
     - If $g(r_1, \cdot) \equiv 0$ for all $r_1 \ne 0$, then $g(r_1, A') = \delta_0(r_1) h(A')$ with $h \not\equiv 0$, so $\deg(g) \ge n$, contradiction.
     - Hence $\exists r_1^* \ne 0$ with $g(r_1^*, \cdot) \not\equiv 0$. For ANY $r_1 \ne 0$, $A' \mapsto g(r_1, A')$ vanishes whenever $\operatorname{rank}(\pi_{r_1}(A')) = m - 1$ (where $\pi_{r_1} : \mathbb{F}_2^n \to \mathbb{F}_2^n / \langle r_1 \rangle \cong \mathbb{F}_2^{n-1}$). By induction hypothesis on $(m - 1, n - 1, m - 2)$, whenever $g(r_1, \cdot) \not\equiv 0$, we have $\deg_{A'}(g(r_1, \cdot)) \ge n - 1$.
     - Since $\deg(g) \le n - 1$, writing $g(r_1, A') = T(A') + R(r_1, A')$ where $T(A')$ is homogeneous of degree $n - 1$ in $A'$ and $\deg_{A'}(R) \le n - 2$, we see that $T(A')$ is **independent of $r_1$** and $T \not\equiv 0$ (as $g(r_1^*, \cdot)$ has degree $n - 1$ in $A'$).
     - Now fix ANY $j \in \{1, \dots, n\}$ and evaluate at $r_1 = e_j$: for every row $i \in \{2, \dots, m\}$, the directional derivative $\Delta_{i, e_j} g(e_j, A') = \frac{\partial}{\partial A'_{ij}} g(e_j, A')$ STILL vanishes whenever $\operatorname{rank}(\pi_{e_j}(A')) = m - 1$, yet has degree $\le n - 2$ in $A'$! By induction hypothesis on $(m - 1, n - 1, m - 2)$, $\frac{\partial}{\partial A'_{ij}} g(e_j, A') \equiv 0$ for all $i \ge 2$.
     - Thus $g(e_j, A')$ — and hence its degree-$(n - 1)$ top part $T(A')$ — does not depend on ANY variable in column $j$ of $A'$. Since this holds for EVERY $j \in \{1, \dots, n\}$, $T(A')$ depends on zero variables, contradicting $\deg(T) = n - 1 \ge 1$!
5. **6-Line Proof of Rectangular Lifting ($n \ge m + 1$):** Write $A = [A' \mid c]$ ($A' \in \mathbb{F}_2^{m \times (n-1)}$, $c \in \mathbb{F}_2^m$) and expand $g(A', c) = \sum_{S \subseteq [m]} g_S(A') c^S$.
   - If $g(A', \cdot) \equiv 0$ for every $A'$ of rank $k$, then every $g_S(A')$ vanishes on $\{\operatorname{rank}(A') > k - 1\}$, so by hypothesis $\deg(g) \ge \deg(g_S) \ge (n - 1)(m - k + 1) = n(m - k) + (n - m + k - 1) \ge n(m - k)$ (since $n \ge m + 1$ and $k \ge 1$).
   - Otherwise, pick $A'_0$ of rank $k$ with $c \mapsto g(A'_0, c) \not\equiv 0$. Since $\operatorname{rank}([A'_0 \mid c]) \le k \iff c \in \operatorname{colspan}(A'_0)$ (codimension $m - k$ in $\mathbb{F}_2^m$), Lemma 3.1a yields a subset $S^* \subseteq [m]$ with $|S^*| \ge m - k$ and $g_{S^*}(A'_0) = 1$. Since $g_{S^*}(A')$ vanishes on $\{\operatorname{rank}(A') > k\}$, hypothesis gives $\deg(g_{S^*}) \ge (n - 1)(m - k)$, hence $\deg(g) \ge \deg(g_{S^*}) + |S^*| \ge (n - 1)(m - k) + (m - k) = n(m - k)$. $\square$

---

### 3.3 Rim Wall 48B (`W48B`) `[FALSIFIED — COUNTEREXAMPLE]` & Atomic Open Wish Lemmas

**Theorem 3.4 (Rim Wall 48B — OR-Packing Sharpness & Variety-Cut Ceiling at $r = n^2 / 2$).**
*For every $n \ge 1$ and every $0 \le c \le n$, define $r := \lceil c n / 2 \rceil$ quadratic equations by packing consecutive pairs of entries from the first $c$ rows of $A$ into Boolean ORs:*
$$q_t(A) := A_{i_t, j_t} + A_{i'_t, j'_t} + A_{i_t, j_t} A_{i'_t, j'_t} = A_{i_t, j_t} \lor A_{i'_t, j'_t} = 0.$$
*Then $\deg(q_t) \le 2$, $\sum_{t=1}^r \deg(q_t) = c n$ (exact for even $c n$), $V(q_1, \dots, q_r) \ne \emptyset$ sets the first $c$ rows of $A$ to $0$, and erases $c n$ linearly independent outputs of $A \cdot B$ (leaving affine output dimension $n^2 - c n$). At $c = n$, **$r = \lceil n^2 / 2 \rceil$ quadratic equations annihilate $A \cdot B$ identically on $V = \{(0, B)\}$**.*

*Consequence:* Theorem 3.2(2)'s bound $\dim \ge n^2 - \sum d_i$ is **100% pointwise sharp** across all $c = 0, \dots, n$, and pure variety-cut lower bounds on quadratic gates are **provably capped below $r = n^2 / 2$** — confirming that for degree-8 `(4, 4)` `MM_n` circuits, our linear-cut **Chronological Quadratic-Pool Cascade** (`T48.8`, reaching $R_{\mathbb{F}_2}(\mathrm{MM}_{n - o(n)}) \le 3150 \cdot \mathrm{mcSize}(C)$!) is strictly more powerful than cutting quadratic varieties.

---

### 3.4 Exact Atomic Open Wish Lemmas (`WL48.1` & `WL48.2`)

1. **`[OPEN WISH LEMMA 48.1]` (Square Determinantal Minimum Degree for $2 \le k \le n - 2$):**
   > *Prove $D_{\min}(n, n, k) = n(n - k)$ for all $n \ge 4$ and $2 \le k \le n - 2$ (equivalently, via Reed–Muller duality: every Boolean function on $\{A \in \mathbb{F}_2^{n \times n} : \operatorname{rank}(A) \le k\}$ agrees with a polynomial of degree $\le k n$).*
   - **Status:** Proved for all $k \in \{0, 1, n - 1, n\}$ and all rectangular liftings $n \ge m + 1$ (`T48.10`); verified exhaustively at $n = 4, k = 2$ (`D_min = 8`, exact nullity `70 = 35 + 35` spanned by the 35 row-space and 35 column-space indicators!).
   - **Exact gap:** Our row-peeling and column-peeling recurrences drop the square step $m = n$ by $m$ instead of $m - k$ (missing $k$ degrees at $2 \le k \le n - 2$), while our $k = 1$ bipartite edge-cover proof used $A = u v^T$. Closing `WL48.1` immediately upgrades `T48.9` from $\lceil 3 n^2 / 4 \rceil - \sum d_i$ to the exact pointwise-sharp **$n^2 - \sum d_i$** for ALL $n \ge 1$ via our already-proved 7-line reduction!

2. **`[OPEN WISH LEMMA 48.2]` (Degree-10 `(5, 5)` Mixed `(Q, K)` Pool vs Arbitrary-Depth `WL2B.2`):**
   > *Extend `T48.8`'s Chronological Quadratic-Pool Cascade to Degree-10 `(5, 5)` circuits (`IsDeg3OrArbitraryQuinticQuinticProgram`), where chronological degree-5 bad wires generate BOTH high-rank quadratics $Q_1, \dots, Q_r$ AND high-slice-rank cubics $K_1, \dots, K_s$, requiring a joint Koszul-free theorem for $\sum (Q_a \wedge K_b) \wedge \alpha_{ab} = 0$ (combining Track 39 with `T48.2`–`T48.4`).*
   - Meanwhile, the true arbitrary-depth frontier (`MC(MM_n) > (1 + \varepsilon) n^2`) remains Track 44's `[OPEN WISH LEMMA 2B.2]` (Bipartite Nonlinear-Reuse Potential for pure-$A$ nonlinear gates).
