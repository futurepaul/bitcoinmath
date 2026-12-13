# Frontier Track 14 Proof Draft (`Track 10B` — Exact Symplectic Sheet-Cover Tightness & Multilinear (`k`-Tensor) Sharp Adaptive Surjectivity)

Every theorem below is formally verified in Lean 4 in [`RhoFloor/Frontier/Track14.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track14.lean) with zero `sorry`, zero warnings, zero `native_decide`, and standard axioms `[propext, Classical.choice, Quot.sound]`.

---

## Part I — Symplectic Character Machinery & Exact Hyperbolic Thresholds (Sections 0–1)

### 1. Characteristic-Uniform Quadratic Gauss-Sum Bound
Let $K = \mathbb{F}_q$ be any finite field of characteristic $p = \mathrm{ringChar}(K)$. Choose a nonzero $\mathbb{F}_p$-linear functional $\ell : K \to \mathbb{Z}/p\mathbb{Z}$ (extending $1 \mapsto 1$ via a basis of $K/\mathbb{F}_p$) and define the nontrivial additive character $\chi(x) = \exp(2\pi i \, \ell(x)/p)$ (`exists_nontrivialAddChar`).

Let $q : W \to K$ be any map on a finite $K$-vector space $W$ with bilinear polar form $\omega : W \times W \to K$ satisfying
$$q(w + h) - q(w) - q(h) + q(0) = \omega(w, h).$$
Squaring the character sum and changing variables $w' = w + h$ gives:
$$\left|\sum_{w \in W} \chi(q(w))\right|^2 = \sum_{h \in W} \chi(q(h) - q(0)) \sum_{w \in W} \chi(\omega(w, h)) = |W| \sum_{h \in \ker \omega} \chi(q(h) - q(0)) \le |W| \cdot |\ker \omega| = |W| \cdot q^{\dim(\ker \omega)}$$
(`NontrivialAddChar.quad_gauss_sum_sq_le`). If $\mathrm{rank}(\omega) \ge 2r$, rank-nullity gives $|W| \cdot q^{\dim\ker\omega} = |W|^2 q^{-\mathrm{rank}(\omega)} \le |W|^2 q^{-2r}$, hence
$$\left|\sum_{w \in W} \chi(q(w))\right| \cdot q^r \le |W|$$
(`NontrivialAddChar.quad_gauss_sum_norm_mul_pow_le`). Because $\omega$ is defined directly from second differences (never dividing by $2$), this holds identically in **both even and odd characteristic**.

For a bilinear form $\omega : E \times E \to K$ restricted to a subspace $W \le E$ of codimension $k = \dim E - \dim W$, the composition $W \hookrightarrow E \xrightarrow{\omega} E^* \twoheadrightarrow W^*$ drops rank by at most $k$ on each side:
$$\mathrm{rank}(\omega|_W) + 2(\dim E - \dim W) \ge \mathrm{rank}(\omega)$$
(`finrank_range_restrictBilin_add_two_mul_codim`). For $Q_M(x, y) = x^\top M y$ on $K^b \times K^b$, its polar form $\omega_M((x_1, y_1), (x_2, y_2)) = x_1^\top M y_2 + x_2^\top M y_1$ is block-off-diagonal $\begin{pmatrix}0 & M\\ M^\top & 0\end{pmatrix}$ and has exact rank $2\,\mathrm{rank}(M)$ over every field (`finrank_range_matBilinPolar`).

### 2. `[ADVANCE 1]` Exact Hyperbolic Sheet-Dimension Thresholds Over Every $\mathbb{F}_q$
Let $Q_b(x, y) = x \cdot y$ on $\mathbb{F}_q^{2b}$, whose polar form $\omega_b$ is nondegenerate of rank $2b$.

- **Nonzero target ($t \neq 0$, max dim $= b$):** If $\dim W \ge b + 1$, then $\mathrm{codim}(W) \le b - 1$, so $\mathrm{rank}(\omega_b|_W) \ge 2b - 2(b-1) = 2$. For any target $t \in \mathbb{F}_q$ and shift $z_0$, Fourier inversion gives
  $$q \cdot |\{w \in W : Q_b(z_0 + w) = t\}| = |W| + \sum_{a \neq 0} \chi(-at) \sum_{w \in W} \chi(a Q_b(z_0 + w)).$$
  Since $\mathrm{rank}(a\omega_b|_W) \ge 2$ for every $a \neq 0$, each nonzero-frequency term has norm $\le |W|/q$, so the triangle inequality gives error $\le (q - 1)(|W|/q) < |W|$. Hence $Q_b(z_0 + W) = \mathbb{F}_q$ (`hyperbolic_sheet_surjective_of_polar_rank_ge_two`, `hyperbolic_sheet_surjective_of_dim_gt`). Matching witness: $W = \mathbb{F}_q^b \times \{0\}$ ($\dim = b$, $Q_b \equiv 0$, `hyperbolic_nonzero_avoiding_dim_b`).

- **Zero target ($t = 0$, max dim $= b - 1$, both char $2$ and odd char):**
  First, for any $(b - 1)$-dimensional totally singular subspace $W_0 \le \mathbb{F}_q^{2b}$ ($Q_b|_{W_0} \equiv 0$ and $\omega_b|_{W_0} \equiv 0$), we have $\dim(W_0^\perp) = b + 1$ and $\ker(\omega_b|_{W_0^\perp}) = W_0$ (so $\mathrm{rank}(\omega_b|_{W_0^\perp}) = 2$). Fourier inversion computes the exact zero count
  $$|\{z \in W_0^\perp : Q_b(z) = 0\}| = (2q - 1) q^{b-1}$$
  (`totSing_perp_zero_card`). Consequently, if $z_0, w_* \in W_0^\perp$ satisfy $w_* \notin W_0$, $z_0 \notin W_0 + K w_*$, and $Q_b(w_*) \neq 0$, then the affine line $t \mapsto Q_b(z_0 + t w_*)$ cannot avoid $0$: otherwise the $q$ shifts $z_0 + t w_*$ would generate $q$ disjoint nonzero-valued cosets of $W_0$ inside $W_0^\perp$ (and their nonzero scalar multiples / linear combinations in the hyperbolic quotient plane $W_0^\perp / W_0$ contradict the $(2q - 1) q^{b-1}$ zero-point count — proved directly in `totSing_perp_no_avoiding_line`).

  Now suppose for contradiction that $z_0 + W$ avoids $0$ with $\dim W = b$ (`hyperbolic_zero_avoiding_dim_le`). Then $z_0 \notin W$ (else $-z_0 \in W$ hits $0$), and $\mathrm{rank}(\omega_b|_W) \le 1$ (since rank $\ge 2$ implies surjectivity by `hyperbolic_sheet_surjective_of_polar_rank_ge_two`). Split by characteristic:
  1. **Characteristic $2$ (`(2 : K) = 0`):** Since $\omega_b(w, w) = 2 Q_b(w) = 0$, $\omega_b|_W$ is alternating. A rank-$1$ alternating form is impossible (if $\omega_b(u, v) \neq 0$, evaluating $\omega_b(v, \cdot) = c\,\omega_b(u, \cdot)$ at $u$ yields $\omega_b(v, u) = c\,\omega_b(u, u) = 0$, contradiction). Hence $\mathrm{rank}(\omega_b|_W) = 0$, so $W$ is totally isotropic and $Q_b(u + v) = Q_b(u) + Q_b(v)$ on $W$. Because Frobenius $x \mapsto x^2$ is a bijection on the finite field $K$, $\varphi(w) := Q_b(w)^{1/2}$ is a $K$-linear functional $W \to K$.
     - If $\varphi = 0$, then $Q_b|_W \equiv 0$ and $W = W^\perp$ (by dimension $b$). Since $z_0 \notin W = W^\perp$, some $w \in W$ has $\omega_b(z_0, w) \neq 0$, and $Q_b(z_0 + c w) = Q_b(z_0) + c\,\omega_b(z_0, w) = 0$ for $c = -Q_b(z_0)/\omega_b(z_0, w)$, contradiction.
     - If $\varphi \neq 0$, then $W_0 := \ker \varphi \le W$ is a $(b - 1)$-dimensional totally singular subspace. Necessarily $z_0 \in W_0^\perp$ (else $Q_b(z_0 + c u) = 0$ for some $u \in W_0$). Picking $w_* \in W \setminus W_0 \subseteq W_0^\perp$ gives $Q_b(w_*) \neq 0$ and $z_0 \notin W_0 + K w_* = W$, contradicting `totSing_perp_no_avoiding_line`.
  2. **Odd characteristic (`(2 : K) ≠ 0`):** Let $R := \ker(\omega_b|_W) \le W$. Since $2 Q_b(u) = \omega_b(u, u) = 0$, $R$ is totally singular, and again $z_0 \in R^\perp$.
     - If $\mathrm{rank}(\omega_b|_W) = 0$, then $R = W = W^\perp$, contradicting $z_0 \notin W$.
     - If $\mathrm{rank}(\omega_b|_W) = 1$, then $\dim R = b - 1$. Picking $w_* \in W \setminus R \subseteq R^\perp$ forces $Q_b(w_*) \neq 0$ (otherwise $\omega_b(w_*, w_*) = 2 Q_b(w_*) = 0$ and $\omega_b(w_*, R) = 0$ would put $w_* \in R$) and $z_0 \notin R + K w_* = W$, again contradicting `totSing_perp_no_avoiding_line`.

  Therefore every $0$-avoiding affine sheet has $\dim W \le b - 1$. Matching witness: $z_0 = (e_0, e_0)$ and $W = \{(x, 0) : x_0 = 0\}$ ($\dim = b - 1$, $Q_b \equiv 1$, `hyperbolic_zero_avoiding_dim_pred`).

---

## Part II — Exact $\mathbb{F}_2$ Sheet-Cover Tightness, Kerdock Spreads & Asymptotic $4/3$ Separation (Section 2)

Over $\mathbb{F}_2$, $|Q_b^{-1}(1)| = 2^{b-1}(2^b - 1)$ (`ip_f2_fiber1_card`) and $|Q_b^{-1}(0)| = 2^{b-1}(2^b + 1)$ (`ip_f2_fiber0_card`).

1. **Exact cover of $Q_b^{-1}(1)$ (all $b \ge 1$; recovers Cohen & Shinkar 2014, ECCC TR14-099, Theorem 1.5):** Every affine sheet in $Q_b^{-1}(1)$ avoids $0$, hence has size $\le 2^{b-1}$. Therefore any cover has size $\ge \frac{2^{b-1}(2^b - 1)}{2^{b-1}} = 2^b - 1$ (`ip_f2_fiber1_cover_lb`). Fixing each $y \in \mathbb{F}_2^b \setminus \{0\}$ gives the affine hyperplane $\{x : x \cdot y = 1\} \times \{y\}$ of size $2^{b-1}$, forming a pairwise-disjoint partition of size $2^b - 1$ (`ip_f2_fiber1_partition_exact`). Thus one-sided $\mathrm{DNF}_\oplus(\mathrm{IP}_b) = 2^b - 1$.

2. **Exact cover of $Q_{2k}^{-1}(0)$ via Kerdock spreads (every even $b = 2k \ge 2$; following Kantor 1982 & Calderbank–Cameron–Kantor–Seidel 1997):** Every affine sheet in $Q_b^{-1}(0)$ avoids $1$, hence has size $\le 2^b$, forcing cover size $\ge \lceil \frac{2^{b-1}(2^b + 1)}{2^b} \rceil = 2^{b-1} + 1$ (`ip_f2_fiber0_cover_lb`).
   For every even $b = 2k \ge 2$, let $d = 2k - 1$ (odd), $F = \mathrm{GF}(2^d)$, and $\mathrm{Tr} : F \to \mathbb{F}_2$ be the field trace. Since $d$ is odd:
   - $\mathrm{Tr}(1) = 1$ (`trace_one_galoisField_two_odd`), and
   - $\mathrm{Tr}(x^2) = \mathrm{Tr}(x)$ for all $x \in F$ (via `frobeniusEquiv` and `LinearMap.trace_conj'`, `trace_sq_galoisField_two`).
   On $E := F \times \mathbb{F}_2$ ($\dim_{\mathbb{F}_2} E = 2k$), define the nondegenerate symmetric bilinear pairing $\beta((u, a), (v, c)) = \mathrm{Tr}(uv) + ac$, transported isometrically to the standard dot product on $\mathbb{F}_2^{2k} \times \mathbb{F}_2^{2k}$ via a dual basis of $\beta$. For each $t \in F$, define the $\mathbb{F}_2$-linear map $M_t : E \to E$ by
   $$M_t(u, a) = (\mathrm{Tr}(tu) \cdot t + t^2 u + a \cdot t, \; \mathrm{Tr}(tu)).$$
   Direct algebra establishes two exact properties:
   - **Alternating (`hM_alt`):** For every $t \in F$ and $y = (u, a) \in E$,
     $$\beta(M_t(y), y) = \mathrm{Tr}(tu)^2 + \mathrm{Tr}(t^2 u^2) + a \mathrm{Tr}(tu) + a \mathrm{Tr}(tu) = \mathrm{Tr}(tu) + \mathrm{Tr}(tu) = 0.$$
   - **Pairwise non-collision (`hM_diff_inj`):** If $t \neq s$ in $F$ and $M_t(u, a) = M_s(u, a)$, then the second coordinate gives $\mathrm{Tr}(tu) = \mathrm{Tr}(su) =: c$, so $\mathrm{Tr}((t + s)u) = 0$. The first coordinate rearranges in characteristic $2$ to
     $$(t + s)^2 u = (c + a) \cdot (t + s).$$
     Since $t + s \neq 0$, dividing by $t + s$ gives $(t + s)u = (c + a) \cdot 1$. Applying $\mathrm{Tr}$ and using $\mathrm{Tr}(1) = 1$ forces $0 = \mathrm{Tr}((t+s)u) = (c + a)\mathrm{Tr}(1) = c + a$, whence $(t + s)u = 0 \implies u = 0 \implies c = \mathrm{Tr}(tu) = 0 \implies a = 0$.
   - **Full spread (`hM_cover`):** Hence for every nonzero $y \in E$, the map $t \mapsto M_t(y)$ is an **injection** from $F$ (cardinality $2^{2k-1}$) into $y^\perp = \ker(\beta(\cdot, y))$ (cardinality $2^{2k-1}$), and therefore a **bijection**!
   Taking the $2^{2k-1}$ subspaces $\{(M_t(y), y) : y \in E\}$ together with $\{(x, 0) : x \in E\}$ (pulled back via the isometry $\Phi$) yields **$2^{2k-1} + 1$** $b$-dimensional sheets covering **every point** of $Q_{2k}^{-1}(0)$ (`ip_f2_fiber0_kerdock_spread_exact`).

3. **Two-sided monochromatic cover (`3 · 2^{b-1}`) vs. disjoint partition / `⊕`-DT (`2^{b+1} - 1`):**
   - **Two-sided monochromatic full-cube cover ($\mathrm{DNF}_\oplus(Q_b) + \mathrm{DNF}_\oplus(\neg Q_b)$):** Partitioning any cover $\mathcal{C}$ into $1$-avoiding sheets $\mathcal{C}_0$ (covering $Q_b^{-1}(0)$) and $0$-avoiding sheets $\mathcal{C}_1$ (covering $Q_b^{-1}(1)$) gives $|\mathcal{C}| \ge (2^{b-1} + 1) + (2^b - 1) = 3 \cdot 2^{b-1}$ (`ip_f2_full_cube_cover_lb`), achieved **with zero gap** for every even $b = 2k \ge 2$ (`ip_f2_full_cube_cover_exact_even`).
   - **Pairwise non-disjointness of maximal ($b$-dim) affine sheets (`ip_f2_dim_b_sheets_nonempty_inter`):** Let $z_1 + W_1, z_2 + W_2 \subseteq Q_b^{-1}(0)$ be ANY two $b$-dimensional affine sheets (note: maximal zero-sheets need NOT be linear or contain $0$ — e.g., at $b = 1$, $\{(1, 0), (0, 1)\} \subseteq Q_1^{-1}(0)$ does not contain $0$). For each $i \in \{1, 2\}$, second-differencing $Q_b(z_i + u + v) = 0$ shows $\omega_b(u, v) = 0$ for all $u, v \in W_i$, so $W_i \le W_i^\perp$; since $\dim W_i = b = \dim W_i^\perp$, we have $W_i = W_i^\perp$. Next, for every $w \in W_1 \cap W_2$, expanding $0 = Q_b(z_i + w) = Q_b(z_i) + Q_b(w) + \omega_b(z_i, w) = Q_b(w) + \omega_b(z_i, w)$ gives
     $$\omega_b(z_1, w) = -Q_b(w) = \omega_b(z_2, w) \implies \omega_b(z_1 - z_2, w) = 0,$$
     so $z_1 - z_2 \in (W_1 \cap W_2)^\perp$. Since $W_1 + W_2 \le (W_1 \cap W_2)^\perp$ and $\dim(W_1 + W_2) = 2b - \dim(W_1 \cap W_2) = \dim(W_1 \cap W_2)^\perp$, we have $(W_1 \cap W_2)^\perp = W_1 + W_2$. Writing $z_1 - z_2 = w_1 + w_2$ with $w_i \in W_i$ produces $z := z_1 - w_1 = z_2 + w_2 \in (z_1 + W_1) \cap (z_2 + W_2)$!
   - **Disjoint partition & exact `⊕`-DT complexity (`2^{b+1} - 1`):** Consequently, any pairwise-disjoint affine partition of $Q_b^{-1}(0)$ contains at most **one** $b$-dimensional sheet (size $2^b$), while every other sheet has size $\le 2^{b-1}$. Counting points gives $\ge 1 + \frac{2^{b-1}(2^b + 1) - 2^b}{2^{b-1}} = 2^b$ sheets for $Q_b^{-1}(0)$ (`ip_f2_fiber0_disjoint_partition_lb`) and $\ge 2^b + (2^b - 1) = 2^{b+1} - 1$ sheets for all of $\mathbb{F}_2^{2b}$ (`ip_f2_full_cube_disjoint_partition_lb`), matched exactly by fixing $y \in \mathbb{F}_2^b$ (`ip_f2_full_cube_disjoint_partition_exact`).
   - Every parity decision tree (`ParityDT`) induces a pairwise-disjoint constant-label affine partition of size $\le \mathrm{leafCount}(T)$ (`ParityDT.induces_disjoint_affine_partition`), giving $\mathrm{leafCount}(T) \ge 2^{b+1} - 1$ (`parityDT_innerProduct_leafCount_lb`). Conversely, `ipParityTreeFrom` queries the $b$ coordinates of $y$, outputs `0` on the $y = 0$ leaf (`1` leaf), and queries the single parity $x \cdot y$ on each of the $2^b - 1$ nonzero $y$ branches (`2` leaves each), achieving **exact** $\mathrm{leafCount}(T) = 1 + 2(2^b - 1) = 2^{b+1} - 1$ (`parityDT_innerProduct_leafCount_exact`)!
   - **Exact ratios:** For even $b = 2k \ge 2$, the ratio of disjoint partitions / `⊕`-DT leaves to two-sided monochromatic affine covers is $\frac{2^{b+1} - 1}{3 \cdot 2^{b-1}} = \frac{4}{3} - \frac{1}{3 \cdot 2^{b-1}}$ (approaching $4/3$ strictly from below), and the ratio vs. one-sided $\mathrm{DNF}_\oplus(Q_b)$ is $\frac{2^{b+1} - 1}{2^b - 1} = 2 + \frac{1}{2^b - 1}$ (approaching $2$).

---

## Part III — Multi-Output Bilinear Maps & Sharp Matrix Multiplication $X Y^\top$ (Section 3)

### 1. Pencil-Rank-$\rho$ Bilinear Maps
Let $B : \mathbb{F}_q^b \times \mathbb{F}_q^b \to \mathbb{F}_q^m$ have matrices $A_0, \dots, A_{m-1}$ such that $\mathrm{rank}(\sum_i \lambda_i A_i) \ge \rho$ for all $\lambda \neq 0$ ($1 \le m \le \rho \le b$). On an affine sheet $z_0 + W$ of codimension $k \le \rho - m$, every nonzero frequency $\lambda \in \mathbb{F}_q^m \setminus \{0\}$ gives a polar form of rank $\ge 2\rho - 2k$, so `quad_gauss_sum_norm_mul_pow_le` bounds each nonzero Fourier term by $|W| \cdot q^{-(\rho - k)}$. Summing over all $q^m - 1$ nonzero frequencies gives total error $(q^m - 1)|W|q^{-(\rho - k)} \le (q^m - 1)|W|q^{-m} < |W|$, forcing $B(z_0 + W) = \mathbb{F}_q^m$ (`multi_bilinear_surjective_of_codim_le`) and sheet cover $\ge q^{\rho - m + 1}$ (`multi_bilinear_sheet_cover_lb`).

**Exact Tightness Witness for $m = 2$, All $\rho \ge 2$ over $\mathbb{F}_2$ (`multi_bilinear_tight_witness_m2_f2`):**
On $b = \rho + 1$, take $B = \mathbb{F}_4\text{-mult} \oplus \mathrm{Toeplitz}_{\rho - 2}$. All three nonzero combinations $A_0, A_1, A_0 + A_1$ have rank $\ge \rho$. On the codimension-$(\rho - 1)$ affine sheet $\{x_1 + y_1 = 1,\; x_2 = \dots = x_{\rho - 1} = 0\}$, the Toeplitz terms vanish and $(x_0 y_0 + x_1 y_1,\; x_0 y_1 + x_1 y_0 + x_1 y_1)$ never equals $(1, 0)$.

### 2. Matrix Multiplication $X Y^\top$: Finite-Field Gauss-Sum (`b - 2m`) & Sharp Arbitrary-Field Linear-Algebraic Bound (`b - m + 1`)
- **Finite-field rank-stratified Gauss-sum bound (`matmul_symplectic_surjective_of_codim_le`, `matmul_symplectic_sheet_cover_lb`):** For $B(X, Y) = X Y^\top$ over $\mathbb{F}_q$ ($m \ge 1, b \ge 2m + 1$) and any frequency matrix $\Lambda$ of rank $s$, the polar form $\omega_\Lambda$ has exact rank $2 b s$ (`finrank_range_matmulPolar`), and $N_q(m, s) \le q^{2ms}$ via $U V$ factorization (`card_matrix_rank_eq_le`). For codimension $k \le b - 2m - 1$, $\sum_{s=1}^m N_q(m, s) q^{-(bs - k)} \le q^k \sum_{s=1}^m q^{-(b - 2m)s} < 1$, yielding $\mathrm{codim}(W) \ge b - 2m$ and sheet cover $\ge q^{b - 2m}$.
- **Sharp arbitrary-field linear-algebraic bound (`matmul_sharp_surjective_of_codim_le`, `matmul_sharp_sheet_cover_lb`, suggested by Astra-6.3):** Let $K$ be **ANY** field (finite or infinite), $m \le b$, and $S = (X_0, Y_0) + W \subseteq (K^{m\times b})^2$ have codimension $k \le b - m$.
  1. Let $U := \pi_1(W)$ (codimension $a = mb - \dim U$) and $D := \{Y \mid (0, Y) \in W\}$ (codimension $d = mb - \dim D$). By rank-nullity on $\pi_1|_W$, $\dim U + \dim D = \dim W$, so $a + d \le k \le b - m$, hence $m + d \le b - a$.
  2. The Frobenius orthogonal complement $D^\perp \le K^{m\times b}$ has $\dim D^\perp = d$. Filtering $D^\perp$ by vanishing initial rows $F_r = \{M \in D^\perp \mid M_0 = \dots = M_{r-1} = 0\}$ yields row images $H_r = \{M_r \mid M \in F_r\} \le K^b$ with $\dim H_r + \dim F_{r+1} = \dim F_r$. By induction on $r \le m$, $H := \bigsqcup_{r < m} H_r \le K^b$ satisfies $\dim H \le d$ and contains a **nonzero row** of every nonzero $M \in D^\perp$.
  3. For each row $i \in [m]$, the single-row slice $U_{\mathrm{row}}(i) = \{v \in K^b \mid \mathrm{rowEmbed}_i(v) \in U\}$ is the kernel of $K^b \xrightarrow{\mathrm{rowEmbed}_i} K^{m\times b} \twoheadrightarrow K^{m\times b}/U$, hence $\dim U_{\mathrm{row}}(i) \ge b - a \ge m + d$.
  4. Greedily for $r = 0, \dots, m - 1$, $\dim(H + \mathrm{span}\{X_0, \dots, X_{r-1}\}) \le d + r < m + d \le \dim U_{\mathrm{row}}(r)$, so perturbing row $r$ by $v \in U_{\mathrm{row}}(r)$ yields $X \in X_0 + U$ whose $m$ rows are linearly independent modulo $H$.
  5. Lift $X - X_0 \in U$ to $(X - X_0, Y_1) \in W$. If $\Phi : D \to K^{m\times m}, Y \mapsto X Y^\top$ were not surjective, some nonzero $\Lambda \in K^{m\times m}$ would satisfy $0 = \langle \Lambda, X Y^\top \rangle = \langle \Lambda^\top X, Y \rangle_F$ for all $Y \in D$, putting $\Lambda^\top X \in D^\perp$. Linear independence of rows of $X$ modulo $H$ forces $\Lambda^\top X \neq 0$, so step 2 gives a nonzero row $(\Lambda^\top X)_{j_0} = \sum_i \Lambda_{i, j_0} X_i \in H$, contradicting linear independence of rows of $X$ modulo $H$!
  Hence $\Phi$ is surjective and $(X, Y_0 + Y_1 + Y_\Delta)$ hits every $T \in K^{m\times m}$. Over finite fields $\mathbb{F}_q$ ($1 \le m \le b$), any fiber-avoiding sheet cover therefore requires $\ge q^{b - m + 1}$ sheets!
- **Adjugate Hyperplane Wall (`matmul_f2_m2_b2_adjugate_hyperplane_wall`):** At $m = 2, b = 2, q = 2$, $X Y^\top = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ forces $Y_{00} = X_{01}$ via $\det X = 1$ and $Y^\top = \mathrm{adj}(X) T$, so the codimension-$1$ hyperplane $\{X_{01} + Y_{00} = 1\}$ avoids $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ completely — matching `b - m + 1 = 1` on the nose!

---

## Part IV — Multilinear ($k$-Tensor) Adaptive Surjectivity, Exact Slice-Rank & Walls (Sections 4–5)

### 1. Coordinate-Support Lemma & Sharp $k$-Linear Diagonal Surjectivity (`[ADVANCE 4]`)
- **Support lemma (`exists_affine_support_ge`):** Over every field $K$, every affine subspace $u + U \subseteq K^b$ with $\dim U \ge d$ contains $x \in u + U$ with $|\mathrm{supp}(x)| \ge d$ (by inductively building a $d$-element coordinate subset $S$ on which $\pi_S|_U : U \to K^S$ is surjective). Coordinate projection preserves codimension $\le r$ (`coordProj_codim_le`).
- **`[ADVANCE 4A]` Sharp $k$-linear diagonal surjectivity (`klinear_diag_surjective_m1`):** By induction on $k \ge 2$ for weighted diagonal forms $\sum_t w_t \prod_{p < k} X_p(t)$ ($w_t \neq 0$) at $b \ge 1 + kr$, picking $x_0 \in u_0 + U_0$ of support $|S| \ge b - r \ge 1 + (k-1)r$, folding $x_0|_S$ into weights $w'_t = w_t x_0(t)$, and projecting the remaining $k - 1$ modes to $K^S$. Matching sharpness wall at $b = kr$ (`klinear_diag_wall_below`).
- **`[ADVANCE 4B]` Exact zero-slack $(1, m, m)$ lifting reduction (`trilinear_1mm_reduction_to_bilinear`):** At $b \ge m + 3r$, picking a target-independent $x \in u_0 + U_0$ of support $b' \ge m + 2r$ lifts any solution $(Y', Z')$ of the projected nondegenerate $m \times m$ bilinear system in $K^{b'}$ (supplied separately by Track 10's `adaptive_bilinear_surjective_pairing`) to a $(1, m, m)$ trilinear solution. Matching wall at $b = m + 3r - 1$ (`trilinear_1mm_wall_below`).

### 2. `[ADVANCE 5]` Exact Balanced Slice-Rank Characterization & Flattening-Rank Wall
Let $T : E_1 \times E_2 \times E_3 \to K$ be any trilinear form over any field $K$.
- **Theorem (`trilinear_affine_surjective_iff_no_slice_decomp`; builds on Sawin & Tao 2016, Lemma 1(iv)):** $T$ is affinely surjective onto $K$ on every triple of affine subspaces $(u_1 + U_1, u_2 + U_2, u_3 + U_3)$ of codimension $\le (r_1, r_2, r_3)$ **if and only if** $T$ does **not** admit an $(r_1, r_2, r_3)$-balanced slice decomposition
  $$T(x, y, z) = \sum_{i=1}^{r_1} a_i(x) P_i(y, z) + \sum_{j=1}^{r_2} b_j(y) Q_j(x, z) + \sum_{l=1}^{r_3} c_l(z) R_l(x, y).$$
  *Proof:* $(\Rightarrow)$ Killing the slice functionals vanishes $T$ on codim $\le (r_1, r_2, r_3)$. $(\Leftarrow)$ If $(u_1 + U_1, u_2 + U_2, u_3 + U_3)$ misses `target`, then $T|_{U_1 \times U_2 \times U_3} \equiv 0$ (otherwise rescale $z_1 \in U_3$ to $T(x_0, y_0, z_1) = 1$, evaluate $g(a, b) = (a+\beta)(b+\alpha) + (\gamma - \alpha\beta)$ at $(1-\beta, 1-\alpha)$ or $(-\beta, -\alpha)$ to get a nonzero value over any field $K$, and solve linearly in $c \mapsto u_3 + c z_1$). Complementary splittings $E_p = U_p \oplus C_p$ ($\dim C_p \le r_p$) via `Submodule.prodEquivOfIsCompl` yield the exact $(r_1, r_2, r_3)$-balanced slice decomposition.
- **3-Tensor Flattening-Rank Wall (`trilinear_flattening_rank_wall`):** On $K^b$ ($b \ge 2$), $T_{\mathrm{wall}}(x,y,z) = x_0(y\cdot z) + y_0(x\cdot z) + z_0(x\cdot y)$ has all three flattening maps injective (flattening rank $= b$ in every mode), yet has slice rank $\le 3$ and vanishes on $\{x_0 = 0\} \times \{y_0 = 0\} \times \{z_0 = 0\}$.

### 3. Multilinear Walls & 3-Level Ordered-Mode Adaptivity Hierarchy (`[WALLS]`)
- **Universal $k$-linear orthogonality bound (`klinear_orth_dim_sum_le`, `klinear_orth_dim_sum_sharp`; cf. Tao 2016 diagonal slice-rank lemma):** If $W_0, \dots, W_{k-1} \le K^b$ are $k$-orthogonal under a nondegenerate weighted diagonal form ($k \ge 2$), then $\sum_{p=0}^{k-1} \dim W_p \le (k - 1)b$ (inductive support-projection proof; sharp via $W_0 = \{0\}, W_p = K^b$).
- **$(m, m, m)$ zero-target failure walls:** Over any $\mathbb{F}_q$ with $m = q^b - 1, r = 1$ (`trilinear_mmm_zero_target_wall_fq_general`) and over $\mathbb{F}_2$ at $m = 3, r = 1, b = 3$ with normals $\{e_0, e_1, e_0 + e_1\}$ (`trilinear_mmm_zero_target_wall_f2_m3_r1_b3`), $T = 0$ has no solution.
- **Strict 3-level ordered-mode adaptivity hierarchy (`Adaptive ≻ 1-Fixed ≻ 2-Fixed`):**
  - Universal $\mathbb{F}_q$ separation (`trilinear_1mm_pg1q_wall_general`): On $(1, q+1, q+1)$ at $b = q + 4$ ($r = 1$), $\mathrm{PG}(1, q)$ blocks every 2-fixed $(x, Y)$, while 1-fixed $x = \sum_{t < q+3} e_t \in U_0$ hits every $T$ via $Z_j = e_{j+1}$.
  - Full 3-level ordered-mode separation (`trilinear_three_level_adaptivity_separation_f16`): On $B(x, y, z) = (x \cdot y \cdot z \text{ in } \mathbb{F}_{16}) \bmod 4 : (\mathbb{F}_2^4)^3 \to \mathbb{F}_2^2$ with designated first mode $x$, second mode $y$, and 2-dim subspaces $U_1 = \{0,1,2,3\}, U_2 = \{0,1,6,7\}, U_3 = \{0,4,11,15\}$ (all size $4 = |\mathbb{F}_2^2|$), kernel `decide` verifies $\mathbb{F}_2$-trilinearity, subspace closure, `(U₁, U₂, U₃)` = Adaptive PASS / 1-Fixed FAIL, and `(U₂, U₁, U₃)` = 1-Fixed PASS / 2-Fixed FAIL.
