# Track 16 Proof Draft: `ArtinSchreierEllipticRing`, Power-Series Bézout, Twisted Bombieri–Stepanov, & All-$m$ Lang Exact Sequence

## 1. `ArtinSchreierEllipticRing`: Ultrametric Valuation, `IsDomain`, & Exact Genus $2p - 1$

Let $F$ be a field of prime characteristic $p \ge 5$, and let $E_0 = \mathrm{EllipticCoordRing}(F, 1, a, b) = F[X] \times F[X]$ with $H(X) = X^3 + a X + b$ and $\mathrm{deg}_{E_0}(f, g) = \deg(f^2 - H g^2) = \max(2 \deg f, 2 \deg g + 3)$.
Fix $\xi, \eta, c \in F$ with $\eta \ne 0$, and set $\gamma := \langle \xi X + c, \eta \rangle \in E_0$. Then $\mathrm{deg}_{E_0}(\gamma) = 3$.

Define $P_{\mathrm{AS}}(T) := T^p - T - C(\gamma) \in E_0[T]$ (monic of degree $p$), and
$$R := \mathrm{AdjoinRoot}(P_{\mathrm{AS}}).$$
By `AdjoinRoot.powerBasis' hP_monic`, $R$ is a free $E_0$-module of rank $p$ with basis $\{1, \tau, \dots, \tau^{p-1}\}$ ($\tau = \mathrm{AdjoinRoot.root}\, P_{\mathrm{AS}}$). Every $u \in R$ has unique coordinates $u_r \in E_0$ ($r \in \mathrm{Fin}\, p$) such that $u = \sum_{r : \mathrm{Fin}\, p} \mathrm{embed}(u_r) \tau^r$.

### Pole-Order Degree Function
Define $\mathrm{degInf}(u) := \max_{r \in \mathrm{Fin}\, p} \mathrm{termDeg}(u_r, r)$, where
$$\mathrm{termDeg}(a, r) := \begin{cases} \bot & a = 0 \\ p \cdot \mathrm{natDeg}_{E_0}(a) + 3 r & a \ne 0. \end{cases}$$

**Key Lemma 1 (Residue Separation):** Because $p \ge 5$ is prime, $3 \nmid p$, so $(p d_1 + 3 r_1) = (p d_2 + 3 r_2)$ for $r_1, r_2 < p$ implies $3 r_1 \equiv 3 r_2 \pmod p \implies r_1 = r_2 \implies d_1 = d_2$.

**Key Lemma 2 (Exact Multiplicativity & `IsDomain R`):**
For any nonzero $u = \sum_r u_r \tau^r$ and $v = \sum_s v_s \tau^s$, let $r_0, s_0 \in \mathrm{Fin}\, p$ be the unique indices achieving $\mathrm{degInf}(u)$ and $\mathrm{degInf}(v)$.
Expand $u \cdot v = \sum_{r, s} \mathrm{embed}(u_r v_s) \tau^{r + s}$:
- For $r + s < p$: $\mathrm{degInf}(\mathrm{embed}(u_r v_s) \tau^{r+s}) = \mathrm{termDeg}(u_r, r) + \mathrm{termDeg}(v_s, s)$.
- For $p \le r + s = p + k$ ($0 \le k \le p - 2$): $\tau^{r+s} = \tau^p \tau^k = \mathrm{embed}(\gamma) \tau^k + \tau^{k+1}$.
  - Leading part: $\mathrm{embed}(u_r v_s \gamma) \tau^k$ has exact degree $p(\mathrm{deg}_{E_0}(u_r) + \mathrm{deg}_{E_0}(v_s) + 3) + 3 k = \mathrm{termDeg}(u_r, r) + \mathrm{termDeg}(v_s, s)$!
  - Tail part: $\mathrm{embed}(u_r v_s) \tau^{k+1}$ has degree $\mathrm{termDeg}(u_r, r) + \mathrm{termDeg}(v_s, s) - 3(p - 1)$ (strictly smaller!).
- Every pair $(r, s) \ne (r_0, s_0)$ has strictly smaller degree sum than $(r_0, s_0)$.
- Since $E_0$ is an integral domain and $\gamma \ne 0$, the leading term at $(r_0, s_0)$ is nonzero of degree $\mathrm{degInf}(u) + \mathrm{degInf}(v)$, while every other term has strictly smaller degree.
- By ultrametric strict dominance, $u \cdot v \ne 0$ and $\mathrm{degInf}(u \cdot v) = \mathrm{degInf}(u) + \mathrm{degInf}(v)$!
- Hence `NoZeroDivisors R`, and since `R` is nontrivial ($1 \ne 0$), **`IsDomain R`**!

**Key Lemma 3 (`degInf_cancel`):** If $\mathrm{degInf}(u) = \mathrm{degInf}(v) = n$, residue separation forces both $u$ and $v$ to attain degree $n$ at the same unique coordinate $r_0$, with $\mathrm{deg}_{E_0}(u_{r_0}) = \mathrm{deg}_{E_0}(v_{r_0}) = d$. Applying `E_0.degInf_cancel` to $u_{r_0}, v_{r_0}$ gives $c \in F$ with $\mathrm{deg}_{E_0}(u_{r_0} - c \cdot v_{r_0}) < d$, while all $r \ne r_0$ remain $< n$. Thus $\mathrm{degInf}(u - c \cdot v) < n$.

**Key Lemma 4 (Exact Gap Set, Genus $g = 2p - 1$, Largest Gap $4p - 3$, & Riemann–Roch Equality):**
The non-gaps are $S = \{p d + 3 r : d \in \mathbb{N} \setminus \{1\},\; 0 \le r < p\}$.
Every $n \in \mathbb{N}$ has a unique $r \in \mathrm{Fin}\, p$ with $3 r \equiv n \pmod p$. We prove BOTH inclusions (`exists_degInf_eq_of_not_mem_asEllGaps` and `degInf_not_mem_asEllGaps`, combined in `asEll_nonGaps_eq_sdiff`): $n \notin S \iff n \in \mathrm{asEllGaps}\, p$, where
$$\mathrm{asEllGaps}\, p = \{p + 3r : 0 \le r < p\} \;\cup\; \{3r - p : 0 \le r < p,\; p \le 3r\} \;\cup\; \{3r - 2p : 0 \le r < p,\; 2p \le 3r\}.$$
The three sets are pairwise disjoint by mod-$p$ residue separation, and the involution $r \mapsto p - r$ pairs $\{1 \le r < p : 3r < p\}$ with $\{0 \le r < p : 2p \le 3r\}$, giving exact cardinality $|\mathrm{asEllGaps}\, p| = 2p - 1$ (`asEllGaps_card_eq`) and exact maximum element $4p - 3 = p + 3(p - 1) = 2g - 1$ (`asEllGaps_max_eq`).
Hence for ALL $m \in \mathbb{N}$, $\dim_F L(m) = |\mathrm{nonGaps}(m)| \ge (m + 1) - (2p - 1)$ (`asEll_finrank_ge`), with exact equality $\dim_F L(m) = (m + 1) - (2p - 1)$ for ALL $m \ge 4p - 3$ (`asEll_finrank_eq_of_ge`)!

---

## 2. Galois Norm & Formal Power-Series Bézout Zero-Counting

### Galois Automorphisms & Norm to $E_0$ and $F[X]$
For each $j \in \mathrm{ZMod}\, p$, `AdjoinRoot.liftAlgHom` defines $\sigma_j : R \to_{E_0\text{-alg}} R$ sending $\tau \mapsto \tau + \mathrm{algebraMap}\, F\, R\, (j : F)$, valid since $(\tau + j)^p - (\tau + j) = \tau^p + j^p - \tau - j = \tau^p - \tau = \gamma$ (using `CharP F p` and $j^p = j$ in `ZMod p`).
- $\sigma_j(\tau^r) = (\tau + j)^r = \tau^r + \sum_{k < r} \binom{r}{k} j^{r-k} \tau^k$, so $\mathrm{degInf}(\sigma_j(u) - u) < \mathrm{degInf}(u)$ (when $u \ne 0$) and $\mathrm{degInf}(\sigma_j(u)) = \mathrm{degInf}(u)$!
- $\mathrm{Fix}(\sigma_1) = \mathrm{range}(\mathrm{embed})$: if $u = \sum_{r=0}^k u_r \tau^r$ with $1 \le k \le p - 1$ and $u_k \ne 0$, then the $\tau^{k-1}$-coefficient of $\sigma_1(u) - u$ is $k \cdot u_k \ne 0$ (since $p \nmid k$ in `CharP F p`).
- Since $\sigma_1(\prod_{j : \mathrm{ZMod}\, p} \sigma_j(W)) = \prod_{j : \mathrm{ZMod}\, p} \sigma_{j+1}(W) = \prod_{j : \mathrm{ZMod}\, p} \sigma_j(W)$, there is a unique `normToEll W : E_0` with $\mathrm{embed}(\mathrm{normToEll}\, W) = \prod_{j : \mathrm{ZMod}\, p} \sigma_j(W)$.
- Taking `degInf`: $p \cdot \mathrm{deg}_{E_0}(\mathrm{normToEll}\, W) = \sum_{j : \mathrm{ZMod}\, p} \mathrm{degInf}(\sigma_j(W)) = p \cdot \mathrm{degInf}(W)$, so $\mathrm{deg}_{E_0}(\mathrm{normToEll}\, W) = \mathrm{degInf}(W)$!
- Setting `normToX W := EllipticCoordRing.normPoly (normToEll W) : F[X]`, we have `(normToX W).degree = degInf W` and `normToX W ≠ 0` whenever `W ≠ 0`!

### Power-Series Local Embeddings & Exact Root Multiplicity
Let $W \in R \setminus \{0\}$ with $\mathrm{degInf}(W) \le d$. Fix $x_0 \in F$. We show that the number of affine points $(x_0, y, t) \in C_c(F)$ with $W(x_0, y, t) = 0$ is at most `(normToX W).rootMultiplicity x_0`:

**Universal 1-Line Artin–Schreier Power-Series Lift:**
Given ANY $\Gamma(u) \in F[[u]]$ and $t_0 \in F$ with $t_0^p - t_0 = \Gamma(0)$, define $t(u) = \sum_{n \ge 0} t_n u^n \in F[[u]]$ by strong recursion:
$$t_0 = t_0, \qquad t_n = \begin{cases} t_{n/p}^p - [u^n]\Gamma & \text{if } p \mid n \\ -[u^n]\Gamma & \text{if } p \nmid n \end{cases} \quad (n \ge 1).$$
Since `[u^n](t(u)^p) = (if p ∣ n then t_{n/p}^p else 0)` in characteristic $p$, we have $t(u)^p - t(u) = \Gamma(u)$ identically in $F[[u]]$!

**Case 1 ($H(x_0) = y_0^2 \ne 0$, unramified):**
- Define $x(u) = x_0 + u \in F[[u]]$. Since $2 y_0 \ne 0$, strong recursion produces $y(u) \in F[[u]]$ with $y(0) = y_0$ and $y(u)^2 = H(x_0 + u)$.
- This gives $F$-algebra homs $\Phi_+, \Phi_- : E_0 \to F[[u]]$ sending $(X, Y) \mapsto (x_0 + u, \pm y(u))$, satisfying $\Phi_+(w) \Phi_-(w) = \mathrm{aeval}(x_0 + u)(\mathrm{normPoly}\, w)$.
- If $m_+$ distinct $t_i = t_0 + j_i$ ($j_i \in \mathrm{ZMod}\, p$) satisfy $W(x_0, y_0, t_i) = 0$, lift $\Phi_+$ via $t(u)$ to $\widetilde{\Phi}_+ : R \to F[[u]]$; for each $i$, $\mathrm{constantCoeff}(\widetilde{\Phi}_+(\sigma_{j_i} W)) = W(x_0, y_0, t_0 + j_i) = 0$, so $u \mid \widetilde{\Phi}_+(\sigma_{j_i} W)$. Multiplying over all $j \in \mathrm{ZMod}\, p$ gives $u^{m_+} \mid \Phi_+(\mathrm{normToEll}\, W)$.
- Symmetrically $u^{m_-} \mid \Phi_-(\mathrm{normToEll}\, W)$.
- Hence $u^{m_+ + m_-} \mid \mathrm{aeval}(x_0 + u)(\mathrm{normToX}\, W)$, forcing $m_+ + m_- \le (\mathrm{normToX}\, W).\mathrm{rootMultiplicity}\, x_0$!

**Case 2 ($H(x_0) = 0$, 2-torsion, smooth $H'(x_0) \ne 0$):**
- Define $y(u) = u \in F[[u]]$, and by strong recursion construct $\delta(u) = H'(x_0)^{-1} u^2 + O(u^3) \in F[[u]]$ solving $H'(x_0) \delta + 3 x_0 \delta^2 + \delta^3 = u^2$, so $x(u) = x_0 + \delta(u)$ satisfies $H(x(u)) = u^2 = (\pm y(u))^2$!
- Both $\Phi_+ : (X, Y) \mapsto (x(u), u)$ and $\Phi_- : (X, Y) \mapsto (x(u), -u)$ have constant term $(x_0, 0)$, so if $m_0$ distinct $t_i$ satisfy $W(x_0, 0, t_i) = 0$, BOTH $\Phi_+(\mathrm{normToEll}\, W)$ AND $\Phi_-(\mathrm{normToEll}\, W)$ are divisible by $u^{m_0}$!
- Multiplying gives $u^{2 m_0} \mid \mathrm{aeval}(x(u))(\mathrm{normToX}\, W)$. Writing $\mathrm{normToX}\, W = (X - x_0)^k q(X)$ with $q(x_0) \ne 0$, the leading term of $\mathrm{aeval}(x(u))(\mathrm{normToX}\, W)$ is $(H'(x_0)^{-1})^k q(x_0) u^{2k} \ne 0$, forcing $2 m_0 \le 2 k \implies m_0 \le k$!

Summing over all roots $x_0$ of `normToX W` proves `#{P ∈ C_c(F) : W(P) = 0} ≤ (normToX W).natDegree ≤ d`!

---

## 3. All-$m$ Additive Hilbert 90 & Complete Discharge of Fence 2

For ANY finite field $K / \mathbb{F}_p$ of cardinality $|K| = p^m$ ($m \ge 1$, **including $p \mid m$**):
- The trace polynomial $\sum_{i=0}^{m-1} X^{p^i} \in K[X]$ is monic of degree $p^{m-1} < p^m = |K|$, so it cannot vanish on all of $K$. Hence $\mathrm{Tr}_m : K \to \mathbb{F}_p$ is nonzero, hence surjective (since $|\mathbb{F}_p| = p$ is prime!).
- Therefore there exists $\theta \in K$ with $\mathrm{Tr}_m(\theta) = 1$.
- Also $\ker(\wp) = \mathbb{F}_p$ (size $p$), $\mathrm{im}(\wp) \subseteq \ker(\mathrm{Tr}_m)$, and both have cardinality $p^{m-1}$, so $\mathrm{im}(\wp) = \ker(\mathrm{Tr}_m)$!
- Twisting by $c_j := -j \theta \in K$ ($j \in \mathbb{F}_p$) gives $\mathrm{Tr}_m(\xi x + \eta y - j \theta) = \mathrm{Tr}_m(\xi x + \eta y) - j$, so for every $(x, y) \in E_{\mathrm{aff}}(K)$, the fiber $\{t \in K : t^p - t = \xi x + \eta y - j \theta\}$ has size $p$ iff $\mathrm{Tr}_m(\xi x + \eta y) = j$, else $0$.
- Summing over $j \in \mathbb{F}_p$: $\sum_j N_m(j) = p |E_{\mathrm{aff}}(K)|$ and $S_m(\xi, \eta) = p^{-1} \sum_j N_m(j) \psi_p(j)$.
- For $m = 2k$ with $k \ge 3$: $Q = p^k \ge p^3 \ge 5 p^2 > 4 p^2 + 2p - 1 = g^2 + 3g + 1$ ($g = 2p - 1$), so Bombieri gives $N_{2k}(j) \le Q^2 + (4p - 1) Q - 1$, while Bombieri's genus-1 elliptic bound gives $|E_{\mathrm{aff}}(\mathbb{F}_{p^{2k}})| \ge Q^2 - 3 Q$.
- By `galois_twist_upper_to_charSum_and_lower`: $\|S_{2k}(\xi, \eta)\| \le (4 p + 2) p^k$ for ALL $k \ge 3$!

---

## 4. Front 2: Elementary $2q < 2q + 1$ Proof of All-$m$ Lang Exact Sequence (Resolving $n \mid m$)

Let $p \ge 5$ be prime, $W : y^2 = x^3 + a x + b$ smooth over $\mathbb{F}_p$, and $K / \mathbb{F}_p$ finite with $|K| = q = p^m$ ($m \ge 1$).
Let $P_0 = (z, y_z) \in W(K)$ with $y_z \ne 0$, and let $\overline{K} := \mathrm{AlgebraicClosure}\, K$.

Define $U_{z, q}(Y) := H(Y)(H(Y)^{(q-1)/2} + 1)^2 - (z + Y^q + Y)(Y^q - Y)^2 \in K[Y]$.
1. **Exact Degree:** Expanding $H(Y)^q = Y^{3q} + a Y^q + b$ cancels the $Y^{3q}$ term in $(z + Y^q + Y)(Y^q - Y)^2$, leaving $+Y^{2q+1}$ as the unique highest-degree term (since $3(q+1)/2 \le 2q - 1 < 2q + 1$ and $q + 2 < 2q + 1$ for $q \ge 5$). Thus $U_{z, q}$ is **monic of exact degree $2q + 1$**.
2. **Root Multiplicity at $x \in K$:** Expand $U_{z, q}(X + x) \bmod X^3$:
   - If $H(x)$ is a nonzero square: `coeff 0 = 4 H(x) ≠ 0` $\implies \mathrm{mult}_x = 0 \le 2$.
   - If $H(x) = 0$: `coeff 1 = H'(x) ≠ 0` (smoothness!) $\implies \mathrm{mult}_x = 1 \le 2$.
   - If $H(x)$ is a non-square: `coeff 2 = H'(x)^2 / (4 H(x)) - (z + 2 x)`.
     - If `coeff 2 = 0`: pick $W \in \overline{K}$ with $W^2 = H(x)$. Then $W^q = W H(x)^{(q-1)/2} = -W$, so $\mathrm{Frob}_q(x, W) - (x, W) = (x, -W) - (x, W) = 2(x, -W)$, whose $x$-coordinate is $(3x^2 + a)^2 / (4 H(x)) - 2x = z$. Choosing the sign of $W$ gives $\mathrm{Frob}_q(x, W) - (x, W) = (z, y_z)$!
     - If `coeff 2 ≠ 0`: $\mathrm{mult}_x \le 2$!
3. **Pigeonhole $2q < 2q + 1$ & Algebraic Lift (`langPt_q_surjective_over_algClosure`, requiring $y_z \ne 0$):** If the doubling case never occurs, then $\sum_{x \in K} \mathrm{mult}_x(U_{z, q}) \le 2q < 2q + 1 = \deg U_{z, q}$. Since $U_{z, q}$ splits over $\overline{K}$, there exists $Y \in \overline{K}$ with $U_{z, q}(Y) = 0$ and $Y \notin K$ (i.e., $Y^q \ne Y$). Setting (matching `Track16.lean`)
   $$h := Y^3 + a Y + b, \qquad s := h^{(q-1)/2}, \qquad \lambda_0 := \frac{s + 1}{Y^q - Y}, \qquad R := \lambda_0 (Y^q - z) - s,$$
   the universal algebraic identity $h R^2 = H(z) = y_z^2 \ne 0$ forces $R \ne 0$ and produces $W := y_z / R \in \overline{K}$ with $W^2 = h$, $W^q = W s$, and $Q = (Y, W) \in W(\overline{K})$ satisfying $\mathrm{Frob}_q(Q) - Q = (z, y_z)$!
4. **Descent to $W(K)$ (for Base-Field Points $P_0 \in W(\mathbb{F}_p) \hookrightarrow W(K)$):** Now restrict to $P_0 \in \iota(W(\mathbb{F}_p)) \subseteq W(K)$ (so $\mathrm{Frob}_p(P_0) = P_0$), and set $P := \mathrm{Frob}_p(Q) - Q \in W(\overline{K})$. Since $\mathrm{Frob}_p$ commutes with $\mathrm{Frob}_q = \mathrm{Frob}_p^m$ and fixes $P_0$:
   $$\mathrm{Frob}_q(P) - P = \mathrm{Frob}_p(\mathrm{Frob}_q(Q) - Q) - (\mathrm{Frob}_q(Q) - Q) = \mathrm{Frob}_p(P_0) - P_0 = 0.$$
   Hence $P$ is fixed by $\mathrm{Frob}_q$, so $P \in W(K)$ (by `frob_iter_fix_iff_mem_extPt`), and $\mathrm{Tr}_m(P) = \mathrm{Frob}_q(Q) - Q = P_0$!
5. **All-$m$ Exact Sequence (`lang_exact_sequence_all_m`):** Under smoothness ($\Delta \ne 0$) and odd prime base-curve order $|W(\mathbb{F}_p)| = n \ge 3$, every nonzero $P_0 \in W(\mathbb{F}_p)$ has $y_z \ne 0$ (no 2-torsion since $2 \nmid n$), so `im(Tr_m) = W(𝔽_p)` and `im(L) = ker(Tr_m)` for **EVERY $m \ge 1$** (including $n \mid m$ and $p \mid m$), along with a section $R$ obtained by choice, exact $n$-vs-$0$ coset fiber counts, and the all-$m$ Lang-character Fourier identity (all also exported directly for Bitcoin's `secp256k1` in `secp256k1_lang_exact_sequence_all_m`).
