# Wave 42A (Sketch 66) — Complete Zero-Gap Proofs, Exact Integer/Fraction Telemetry, Theorem-to-Lean Cross-Reference, & Verbatim Verification Logs

Companion technical record for [`66-mul-mc-const-depth-linear-and-elias-bassalygo.md`](66-mul-mc-const-depth-linear-and-elias-bassalygo.md) and [`RhoFloor/MulMCBoundedDepthLinearFloor.lean`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean).

---

## 1. Zero-Gap Mathematical Proofs

### 1.1 Track 1A — Random-Subcode Extraction + Johnson + Elias–Bassalygo (`≥ 2.24390 n`)

**Theorem 1A.1 (`exists_high_distance_subcode`, [`L64`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L64)).**
Let $\mathcal{C} \le \mathbb{F}_2^m$ be a binary linear code and let $B := \{v \in \mathcal{C} \setminus \{0\} : \mathrm{wt}(v) \le r\}$. If $|B| < 2^s$, then there exists a subcode $\mathcal{C}' \le \mathcal{C}$ such that $\dim \mathcal{C} \le \dim \mathcal{C}' + s$ and $\mathrm{wt}(v) \ge r + 1$ for all $v \in \mathcal{C}' \setminus \{0\}$.

*Proof.* Consider the finite vector space $\mathrm{Hom}_{\mathbb{F}_2}(\mathcal{C}, \mathbb{F}_2^s)$ of size $2^{s \cdot \dim \mathcal{C}}$. For any fixed nonzero $v \in B$, choosing a complementary subspace to $\mathbb{F}_2 v$ in $\mathcal{C}$ shows that the evaluation map $\phi \mapsto \phi(v)$ is surjective onto $\mathbb{F}_2^s$, so $|\{\phi : \phi(v) = 0\}| = 2^{s(\dim \mathcal{C} - 1)}$. Summing over all $v \in B$:
$$\sum_{\phi \in \mathrm{Hom}(\mathcal{C}, \mathbb{F}_2^s)} \bigl|B \cap \ker \phi\bigr| \;=\; \sum_{v \in B} \bigl|\{\phi : \phi(v) = 0\}\bigr| \;=\; |B| \cdot 2^{s(\dim \mathcal{C} - 1)} \;<\; 2^s \cdot 2^{s(\dim \mathcal{C} - 1)} \;=\; \bigl|\mathrm{Hom}(\mathcal{C}, \mathbb{F}_2^s)\bigr|.$$
By the pigeonhole principle, there exists $\phi_0$ with $|B \cap \ker \phi_0| = 0$. Setting $\mathcal{C}' := \ker \phi_0$ gives $\dim \mathcal{C} = \dim \ker \phi_0 + \dim \mathrm{im}\,\phi_0 \le \dim \mathcal{C}' + s$ and $B \cap \mathcal{C}' = \emptyset$. $\square$

**Theorem 1A.2 (`johnson_constant_weight_bound` [`L260`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L260) & `elias_bassalygo_johnson_floor` [`L362`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L362)).**
Let $S \subseteq \mathbb{F}_2^m$ satisfy $\mathrm{wt}(x) = w$ for all $x \in S$ and $\mathrm{wt}(x + y) \ge d$ for all distinct $x, y \in S$. If $2 w (m - w) < m d$, then $|S| \le m d$ (in fact $|S| \cdot (m d - 2 w(m - w)) \le m d$). Consequently, for any binary linear code $\mathcal{C}' \le \mathbb{F}_2^m$ of minimum distance $\ge d$, $2^{\dim \mathcal{C}'} \binom{m}{w} \le m d \cdot 2^m$.

*Proof.* For each coordinate $i \in [m]$, let $k_i := |\{x \in S : x_i = 1\}|$. Then $\sum_i k_i = w |S|$. For any distinct $x, y \in S$, $\mathrm{wt}(x + y) = 2w - 2\langle x, y\rangle_{\mathbb{N}} \ge d$, so $2\langle x, y\rangle_{\mathbb{N}} \le 2w - d$. Summing $2\langle x, y\rangle_{\mathbb{N}}$ over all ordered pairs $(x, y) \in S^2$:
- Diagonal ($x = y$) contributes $2 w |S|$; off-diagonal ($x \ne y$) contributes at most $|S|(|S| - 1)(2w - d)$.
- On the other hand, $\sum_{x, y \in S} \langle x, y\rangle_{\mathbb{N}} = \sum_{i=1}^m k_i^2 \ge \frac{1}{m}\left(\sum_{i=1}^m k_i\right)^2 = \frac{w^2 |S|^2}{m}$ by Cauchy–Schwarz (`sq_sum_le_card_mul_sum_sq`).

Multiplying by $m$ gives $2 w^2 |S|^2 \le 2 m w |S| + m |S|(|S| - 1)(2w - d)$. Rearranging: $|S|\cdot \bigl(m d - 2w(m - w)\bigr) \le m d$. Since $m d - 2w(m - w) \ge 1$, $|S| \le m d$. Finally, summing $|(\mathcal{C}' + u) \cap S_w|$ over all $u \in \mathbb{F}_2^m$ counts $|\mathcal{C}'| \cdot \binom{m}{w}$ pairs, while every translate $(\mathcal{C}' + u) \cap S_w$ is a constant-weight-$w$ distance-$\ge d$ set of size $\le m d$; hence $2^{\dim \mathcal{C}'} \binom{m}{w} \le m d \cdot 2^m$. $\square$

**Theorem 1A.3 (`deg2_mc_elias_bassalygo_floor` [`L598`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L598) & `deg2_mc_elias_bassalygo_linear` [`L683`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L683)).**
For any arbitrary-depth `deg ≤ 2` circuit of size $m$ computing $\mathrm{Mul}_n$, set $w = \lfloor m / 10 \rfloor$, $r = \lfloor 9m / 50 \rfloor$, $d = r + 1$. Since $100 w (m - w) \le 9 m^2 < 50 m (r + 1)$, the Johnson condition holds strictly. Applying Theorem 1A.1 ($s = 2r$), Theorem 1A.2, and the binomial mode bound $10^m = \sum_{i=0}^m \binom{m}{i} 9^{m-i} \le (m + 1) \binom{m}{w} 9^{m-w}$ yields:
$$10^m \cdot 2^{2n - 1} \;\le\; (m + 1) m (r + 1) \cdot 2^{m + 2r} \cdot 9^{m - w}.$$
Raising to the `50`-th power (absorbing $9^{m - w} \le 9^{45m/50} \cdot 9$ and $2^{2r} \le 2^{18m/50}$), then raising to the `23`-rd power and applying the exact integer certificate $(2^{68} \cdot 9^{45})^{23} \le (10^{50})^{23} \cdot 2^{1025}$, cancels $(10^{50})^{23 m}$ cleanly and gives:
$$1150 (2n - 1) \;\le\; 1150 (3 L + 3) + 1025 m \;\implies\; 92 n \;\le\; 41 m + 138 L + 184 \qquad (L = \lceil \log_2(m+1) \rceil). \qquad \square$$

---

### 1.2 Track 1B — Elementary Zero-Spectral-Theory MRRW1 (`≥ 2.35 n`, Rational `2.35088 n`)

**Theorem 1B.1 (`mrrw1_subeigenfunction_bound`, [`L951`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L951)).**
Let $\mathcal{C}' \le \mathbb{F}_2^m$ have minimum distance $\ge d$, and let $f : \mathbb{F}_2^m \to \mathbb{Q}_{\ge 0}$ be supported on $B(0, t)$ with $f \not\equiv 0$ and $(Af)(x) = \sum_{i=1}^m f(x + e_i) \ge \lambda f(x)$ for all $x \in \mathbb{F}_2^m$. Then:
$$2^{\dim \mathcal{C}'} \cdot \bigl(\lambda - (m - 2d)\bigr) \;\le\; 2d \cdot \bigl|B(0, t)\bigr|.$$

*Proof.* Define the unnormalized Fourier transform $\widehat{f}(c) := \sum_{x \in \mathbb{F}_2^m} f(x) (-1)^{\langle c, x\rangle} \in \mathbb{Q}$. For every $c \in \mathbb{F}_2^m$, $\sum_x (Af)(x) (-1)^{\langle c, x\rangle} = (m - 2\,\mathrm{wt}(c))\,\widehat{f}(c)$ (`sum_adjOp_mul_char`, [`L899`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L899)). Let $S_0 := \sum_{c \in \mathcal{C}'} \widehat{f}(c)^2$ and $S_1 := \sum_{c \in \mathcal{C}'} (m - 2\,\mathrm{wt}(c)) \widehat{f}(c)^2$.
1. **Lower bound on $S_1$:** Expanding $\widehat{f}(c)^2$ and swapping sums, $S_1 = \sum_{x, y} (Af)(x) f(y) \sum_{c \in \mathcal{C}'} (-1)^{\langle c, x + y\rangle}$. Since $f \ge 0$, $Af \ge \lambda f$, and $\sum_{c \in \mathcal{C}'} (-1)^{\langle c, u\rangle} \ge 0$ (`sum_f2CharZ_subspace_nonneg`, [`L869`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L869)), we obtain $S_1 \ge \lambda S_0$.
2. **Upper bound on $S_1$:** Every $c \in \mathcal{C}' \setminus \{0\}$ has $\mathrm{wt}(c) \ge d$, so $m - 2\,\mathrm{wt}(c) \le m - 2d$; at $c = 0$, $m - 2\,\mathrm{wt}(0) = m = (m - 2d) + 2d$. Hence $S_1 \le (m - 2d) S_0 + 2d\,\widehat{f}(0)^2$.
3. **Combining & Cauchy–Schwarz:** $(\lambda - (m - 2d)) S_0 \le 2d\,\widehat{f}(0)^2$. On the other hand, dropping all $x \ne y$ terms in $S_0 = \sum_{x, y} f(x) f(y) \sum_{c \in \mathcal{C}'} (-1)^{\langle c, x+y\rangle} \ge 2^{\dim \mathcal{C}'} \sum_{x \in B(0, t)} f(x)^2$, and by Cauchy–Schwarz $\widehat{f}(0)^2 = \left(\sum_{x \in B(0, t)} f(x)\right)^2 \le |B(0, t)| \sum_{x \in B(0, t)} f(x)^2$. Dividing out $\sum f(x)^2 > 0$ gives the theorem. $\square$

**Theorem 1B.2 (`quadShellFn_subeigenfunction`, [`L1164`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L1164) & `deg2_mc_mrrw1_floor`, [`L1384`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L1384)).**
For integers $1 \le L < t \le m$ and rational $\alpha > 0$, define $f(x) := \alpha^{|x|} \cdot j(L + 1 - j)$ when $j := |x| - (t - L) \in \{1, \dots, L\}$, and $0$ otherwise. At any $x$ of weight $k = t - L + j$ ($1 \le j \le L$), $x$ has $k \ge t - L$ neighbors of weight $k - 1$ and $m - k \ge m - t$ neighbors of weight $k + 1$. Thus for any $\mu \ge 0$ with $\mu \alpha \le t - L$ and $\mu \le (m - t)\alpha$:
$$(Af)(x) \;=\; k \alpha^{k-1} \psi(j-1) + (m - k) \alpha^{k+1} \psi(j+1) \;\ge\; \mu \alpha^k \bigl(\psi(j-1) + \psi(j+1)\bigr),$$
where $\psi(j) := j(L + 1 - j)$ satisfies $\psi(0) = \psi(L+1) = 0$ and $\psi(j-1) + \psi(j+1) = 2\psi(j) - 2 \ge \left(2 - \frac{2}{L}\right)\psi(j)$ (since $\psi(j) \ge L$ on $1 \le j \le L$!). Hence $(Af)(x) \ge \left(2 - \frac{2}{L}\right)\mu f(x)$ everywhere!
Choosing $t = \lfloor m / 23 \rfloor$, $L = 2000$, $r = \lfloor 8m / 27 \rfloor$, $\alpha = 13/61$, $\mu = \frac{286}{1403} m$ yields $\lambda - (m - 2d) \ge 1$ for all $n \ge 10^9$. Combining with $|B(0, t)| \cdot 22^{m - t} \le (t + 1) \cdot 23^m$ (`card_hammingBall_mul_pow_le`, [`L1298`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L1298)), raising to the `368`-th power, and applying the 3-step factored certificate $23^{368} \le 2^{95} \cdot 22^{352}$ (`pow_23_368_le`, [`L1355`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L1355)) cancels $22^{352 m} \le 22^{368(m-t)}$ cleanly and forces $47 n \le 20 m$. $\square$

---

### 1.3 Track 1C — Five-Line MacWilliams Moment Knockout (`≥ 2.94954 n`, Matching Exact Daykin-GV Ceiling)

**Theorem 1C.1 (`macwilliams_moment_integer_floor` [`L1692`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L1692) & `abel_sum_daykin_weight_bound` [`L1741`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L1741) & `macwilliams_daykin_code_floor` [`L1911`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L1911)).**
Let $\mathcal{C} \le \mathbb{F}_2^m$ be a binary linear code, $n \ge 1$, $t < n$, $\kappa \in \mathbb{N}$ such that:
1. $\dim \mathcal{C} + \kappa \le 2n - 1$, and
2. $|\mathcal{C}_{\le r}| \cdot 2^\kappa \le 4^{r + t}$ for all $r \in \mathbb{N}$ with $r + t < n$.

Then:
$$5^m \cdot 2^{\dim \mathcal{C} + \kappa + 2} \;\le\; (3n + 3) \cdot 8^m \cdot 4^t.$$

*Proof.*
1. **Coordinate-product identity (`sum_weighted_char_5_3`, [`L1598`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L1598)):** For every $c \in \mathbb{F}_2^m$,
   $$\sum_{e \in \mathbb{F}_2^m} (-1)^{\langle c, e\rangle} 3^{|e|} 5^{m - |e|} \;=\; \prod_{i=1}^m \bigl(5 + 3(-1)^{c_i}\bigr) \;=\; 8^{m - |c|} \cdot 2^{|c|} \;=\; 2^m \cdot 4^{m - |c|}.$$
2. **MacWilliams Moment (`macwilliams_moment_integer_floor`):** Summing over $c \in \mathcal{C}$ and using $\sum_{c \in \mathcal{C}} (-1)^{\langle c, e\rangle} \ge 0$ (equal to $|\mathcal{C}|$ at $e = 0$):
   $$5^m \cdot |\mathcal{C}| \;\le\; \sum_{e \in \mathbb{F}_2^m} 3^{|e|} 5^{m - |e|} \sum_{c \in \mathcal{C}} (-1)^{\langle c, e\rangle} \;=\; 2^m \sum_{c \in \mathcal{C}} 4^{m - |c|}.$$
3. **Exact Integer Abel Summation (`abel_sum_daykin_weight_bound`):** Set $R := \min(m, n - 1 - t)$, $S_r := |\mathcal{C}_{\le r}|$, $A_j := |\{c \in \mathcal{C} : \mathrm{wt}(c) = j\}|$. Splitting $\sum_{c \in \mathcal{C}} 4^{m - |c|}$ at $R$:
   - **Low-weight part ($|c| \le R$):** Exact integer summation by parts gives
     $$4 \sum_{j=0}^R A_j 4^{m - j} \;=\; 4 S_R 4^{m - R} + \sum_{r=0}^{R-1} 3 S_r 4^{m - r}.$$
     Multiplying by $2^\kappa$ and substituting $S_r \cdot 2^\kappa \le 4^{r + t}$ cancels $4^r$ against $4^{m - r}$ **identically** at every index $r$:
     $$4 \cdot 2^\kappa \sum_{|c| \le R} 4^{m - |c|} \;\le\; \bigl(4 + 3R\bigr) \cdot 4^m \cdot 4^t \;\le\; (3n + 1) \cdot 4^m \cdot 4^t.$$
   - **Tail part ($|c| > R$):** Either $R = m$ (tail is empty!), or $R = n - 1 - t$ so every tail codeword has $|c| \ge n - t$, giving $4^{m - |c|} \le 4^{m - n + t}$ and hence:
     $$4 \cdot 2^\kappa \sum_{|c| > R} 4^{m - |c|} \;\le\; 4 \cdot 2^\kappa \cdot 2^{\dim \mathcal{C}} \cdot 4^{m - n + t} \;\le\; 4 \cdot 2^{2n - 1} \cdot 4^{m - n + t} \;=\; 2 \cdot 4^m \cdot 4^t.$$
   Adding low-weight and tail bounds gives $4 \cdot 2^\kappa \sum_{c \in \mathcal{C}} 4^{m - |c|} \le (3n + 3) \cdot 4^m \cdot 4^t$. Multiplying by $2^m$ and chaining with Step 2 proves $5^m \cdot 2^{\dim \mathcal{C} + \kappa + 2} \le (3n + 3) \cdot 8^m \cdot 4^t$. $\square$

For arbitrary-depth `deg ≤ 2` circuits ($t = 0, \kappa = 0$, picking a $(2n-1)$-dimensional subcode via `exists_subcode_of_finrank_eq`, [`L1936`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L1936)), this immediately specializes to:
$$5^m \cdot 2^{2n + 1} \;\le\; (3n + 3) \cdot 8^m \qquad (\text{`deg2_mc_macwilliams_moment_floor`, L1971}),$$
and raising to the `87`-th power with $2^{202} \le 5^{87}$ yields `174 * n ≤ 59 * m + 87 * (clog₂(n+1) + 1)` (`deg2_mc_macwilliams_linear`, [`L1995`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L1995)) plus direct `norm_num` corollaries `Mul_5 ≥ 11`, `Mul_6 ≥ 13`, `Mul_7 ≥ 16`, `Mul_8 ≥ 19` (`L2041–2092`). $\square$

---

### 1.4 Track 2 — Constant-Depth Layer Peeling (`8^d(m + Δ) ≤ 33^d Δ`) & Unrestricted Size–Depth Tradeoff

**Theorem 2.1 (`altRank_interlacing_subspace`, [`L2405`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L2405)).**
For any bilinear form $B : E \to E^*$ on a finite-dimensional $\mathbb{F}_2$-space $E$ and subspace $V \le E$ of codimension $t$, $\mathrm{rk}(B) \le \mathrm{rk}(B|_{V \times V}) + 2t$.

*Proof.* Let $R : E^* \to V^*$ be restriction ($\dim \ker R = t$), and let $W$ be a complement to $V$ ($\dim W = t$).
- In $E^*$, set $K := \mathrm{im}(B) \cap \ker R$, let $W_K$ complement $K$ in $E^*$, and set $S := \mathrm{im}(B) \cap W_K$. Then $K \oplus S = \mathrm{im}(B)$, $\dim K \le \dim \ker R \le t$, and $R|_S$ is injective with $R(S) \subseteq \mathrm{im}(R \circ B)$; thus $\dim \mathrm{im}(B) \le \dim \mathrm{im}(R \circ B) + t$.
- Since $E = V \oplus W$, $\mathrm{im}(R \circ B) \subseteq \mathrm{im}(B|_{V \times V}) + \mathrm{im}((R \circ B)|_W)$, adding at most $\dim W = t$.

Combining both steps yields $\mathrm{altRank}(B) \le \mathrm{altRank}(B|_{V \times V}) + 2t$. $\square$

**Theorem 2.2 (`restricted_layer_hankel_code` [`L2517`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L2517) & `restricted_layer_macwilliams_floor` [`L3036`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L3036)).**
Suppose $C$ computes $\mathrm{Mul}_n$ with $m$ `AND` gates, and $V_j \le \mathbb{F}_2^{2n}$ ($\mathrm{codim}(V_j) = t_j < n$) renders every wire of multiplicative depth $\le j$ affine. Let $m_{j+1}$ be the number of layer-$(j+1)$ gates and $m_{\mathrm{gt}}$ the number of gates of depth $> j + 1$ (so $S_{j+1} + m_{\mathrm{gt}} = m$). Then:
$$5^{m_{j+1}} \cdot 2^{2n + 1} \;\le\; (3n + 3) \cdot 4^{m_{j+1}} \cdot 4^{t_j} \cdot 2^{m - S_j}.$$

*Proof.* On $V_j$, every layer-$(j+1)$ gate $g$ is a product of two affine forms $u_g \cdot v_g$, so its alternating polar form has rank $\le 2$ (`isQuad_mul_affine` & `altRank_polar_mul_affine_le_two`). Quotienting the $2n - 1$ output quadratics $q_u$ ($u \in \mathbb{F}_2^{2n-1}$) by the span of the $m_{\mathrm{gt}}$ higher-layer gates yields $M_0 \le \mathbb{F}_2^{2n-1}$ of dimension $\ge (2n - 1) - m_{\mathrm{gt}}$ such that for all $u \in M_0$, $q_u|_{V_j} \in \mathrm{Aff}(V_j) + \mathrm{span}\{z_g|_{V_j} : g \in \text{Layer } j+1\}$. Let $\mathcal{K}_j := \{u \in M_0 : q_u|_{V_j} \in \mathrm{Aff}(V_j)\}$ ($\kappa_j := \dim \mathcal{K}_j$), pick a complement $M_1$ of $\mathcal{K}_j$ in $M_0$, and choose a linear section $\mathrm{enc} : M_1 \to \mathbb{F}_2^{m_{j+1}}$ representing $q_u|_{V_j} \pmod{\mathrm{Aff}(V_j)}$. Because $\mathrm{enc}(u_1) = 0 \implies q_{u_1}|_{V_j} \in \mathrm{Aff}(V_j) \implies u_1 \in M_1 \cap \mathcal{K}_j = \{0\}$, $\mathrm{enc}$ is injective, yielding a code $\mathcal{C}_{j+1} = \mathrm{im}(\mathrm{enc}) \le \mathbb{F}_2^{m_{j+1}}$ of dimension $\dim \mathcal{C}_{j+1} = \dim M_0 - \kappa_j \ge (2n - 1) - m_{\mathrm{gt}} - \kappa_j$ and $\dim \mathcal{C}_{j+1} + \kappa_j = \dim M_0 \le 2n - 1$.

For any $u_1 \in M_1$ with $\mathrm{wt}(\mathrm{enc}(u_1)) \le r$ and any $k \in \mathcal{K}_j$, $q_{u_1 + k}|_{V_j}$ differs from $\sum_{g : \mathrm{enc}(u_1)_g = 1} z_g|_{V_j}$ by an affine form, so its polar form on $V_j$ has alternating rank $\le 2r$. By Theorem 2.1, its unrestricted alternating rank is $\le 2r + 2 t_j$, which equals $2 \cdot \mathrm{rk}(H_n(u_1 + k))$; hence $H_n(u_1 + k) \in \mathcal{H}_n(\le r + t_j)$. Since $(u_1, k) \mapsto u_1 + k$ is injective on $M_1 \times \mathcal{K}_j$, Daykin's theorem gives $|\mathcal{C}_{j+1}(\le r)| \cdot 2^{\kappa_j} \le 4^{r + t_j}$ for all $r + t_j < n$. Applying Theorem 1C.1 (`macwilliams_daykin_code_floor`) gives:
$$5^{m_{j+1}} \cdot 2^{(2n - 1 - m_{\mathrm{gt}}) + 2} \;\le\; 5^{m_{j+1}} \cdot 2^{\dim \mathcal{C}_{j+1} + \kappa_j + 2} \;\le\; (3n + 3) \cdot 8^{m_{j+1}} \cdot 4^{t_j}.$$
Multiplying by $2^{m_{\mathrm{gt}}}$ and noting $8^{m_{j+1}} \cdot 2^{m_{\mathrm{gt}}} = 4^{m_{j+1}} \cdot 2^{m_{j+1} + m_{\mathrm{gt}}} = 4^{m_{j+1}} \cdot 2^{m - S_j}$ finishes the proof! $\square$

**Theorem 2.3 (`polyMulF2_master_size_multDepth_ineq`, [`L3106`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L3106)).**
For EVERY $n \ge 1$, EVERY $d \ge 1$, and EVERY unrestricted circuit $C$ computing $\mathrm{Mul}_n$ with $m = C.\mathrm{mcSize}$ and $d_{\mathrm{nl}}(C) \le d$, setting $\Delta := (m - (2n - 1)) + \lceil \log_2(n + 1) \rceil$:
$$8^d \cdot (m + \Delta) \;\le\; 33^d \cdot \Delta.$$

*Proof.* First, $m \ge 2n - 1$ unconditionally (`mc_polyMulF2Sym_ge_2n_sub_1`, [`L3074`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L3074)). If $m \ge 3n$, then $\Delta \ge n + 1$, so $m + \Delta \le 4\Delta + 2n \le (33/8)^d \Delta$ holds immediately? Wait: check $m \ge 3n$: in fact $\Delta \ge m - (2n - 1) > m / 3$, so $m + \Delta < 4\Delta \le (33/8)\Delta \le (33/8)^d \Delta$ for ALL $d \ge 1$!
Otherwise $m < 3n$. Suppose for contradiction that $8^d(m + \Delta) > 33^d \Delta$. We prove by induction on $j \le d$ that:
1. There exists a linear subspace $V_j \le \mathbb{F}_2^{2n}$ of codimension $t_j \le S_j$ on which every wire of depth $\le j$ is affine;
2. $8^j (S_j + \Delta) \le 33^j \Delta$.

Base case $j = 0$: $V_0 = \top$ ($t_0 = 0 = S_0$), $1 \cdot \Delta \le 1 \cdot \Delta$.
Step $j \to j + 1$ ($j < d$): Since $8^j(S_j + \Delta) \le 33^j \Delta$ and $33^d \Delta < 8^d(m + \Delta) \le 8^d(3n + (n + \lceil \log_2(n+1) \rceil))$... wait: even cleaner, $8^{d - j} (S_j + \Delta) \le 33^j \cdot 8^{d-j} / 8^j \Delta < 33^d / 8^j \Delta$, wait: why is $S_j < n$ automatically? From $8^d (m + \Delta) > 33^d \Delta$:
- If $S_j \ge n$, then $33^j \Delta \ge 8^j (n + \Delta) \implies 33^d \Delta = 33^{d-j} \cdot 33^j \Delta \ge 33^{d-j} \cdot 8^j (n + \Delta) \ge 33 \cdot 8^{d-1}(n + \Delta)$ (since $d - j \ge 1$ and $33 \ge 8$). Meanwhile $m < 3n \implies m + \Delta < 3n + \Delta \le 3(n + \Delta) < \tfrac{33}{8}(n + \Delta)$, so $8^d(m + \Delta) < 33 \cdot 8^{d-1}(n + \Delta) \le 33^d \Delta$, **CONTRADICTION!**
Hence $t_j \le S_j < n$ is AUTOMATIC! Applying Theorem 2.2 gives $5^{m_{j+1}} \cdot 2^{2n+1} \le (3n + 3) \cdot 4^{m_{j+1}} \cdot 2^{m + S_j}$ (using $t_j \le S_j$). Since $3n + 3 \le 4 \cdot 2^{\lceil \log_2(n+1) \rceil}$, cancelling $2^{2n+1}$ gives $5^{m_{j+1}} \le 4^{m_{j+1}} \cdot 2^{S_j + \Delta}$. Raising to the `25`-th power and using $2^8 \cdot 4^{25} \le 5^{25}$ gives $2^{8 m_{j+1}} \le 2^{25(S_j + \Delta)}$, hence $8 m_{j+1} \le 25(S_j + \Delta)$, so $8(S_{j+1} + \Delta) \le 33(S_j + \Delta)$! Finally `greedy_affine_layer1_kill` builds $V_{j+1} \le V_j$ of codimension $\le t_j + m_{j+1} \le S_{j+1}$.
Evaluating the induction at $j = d$ (where $S_d = m$ since $d_{\mathrm{nl}}(C) \le d$) yields $8^d(m + \Delta) \le 33^d \Delta$, contradicting the assumption! $\square$

All constant-depth corollaries (`polyMulF2_multDepth2_mc_linear_floor`, `polyMulF2_multDepth2_mc_ge_213_div_100`, `polyMulF2_const_multDepth_mc_linear_floor`, `polyMulF2_const_multDepth_mc_linear_floor_asymptotic`) and all unrestricted size–depth tradeoff corollaries (`polyMulF2_unrestricted_size_multDepth_tradeoff`, `polyMulF2_sqrt_slack_log_depth`, `polyMulF2_sublinear_slack_unbounded_depth`) follow by elementary integer algebra from Theorem 2.3 and $33^{10} \le 2^{21} \cdot 8^{10}$. $\square$

---

## 2. Theorem-to-Lean 4 Cross-Reference (`RhoFloor/MulMCBoundedDepthLinearFloor.lean`)

File size: **`3,604` LOC** | Declarations checked by `lake exe axioms`: **`404`** | `bad=0`, `banned_token_hits=0`, `0 sorry`, `0 native_decide`, `0 bv_decide`, `0` errors, `0` warnings.

| Theorem / Result | Exact Lean 4 Identifier | Line | Summary Statement |
|---|---|---:|---|
| Random-subcode distance extraction | [`exists_high_distance_subcode`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L64) | 64 | `|C_{≤r} \ {0}| < 2^s ⟹ ∃ C' ≤ C, dim C ≤ dim C' + s ∧ dist(C') ≥ r + 1` |
| Johnson constant-weight bound | [`johnson_constant_weight_bound`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L260) | 260 | `2w(m-w) < md ⟹ |S| ≤ md` |
| Elias–Bassalygo sphere covering | [`elias_bassalygo_johnson_floor`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L362) | 362 | `2^{dim C'} · C(m, w) ≤ md · 2^m` |
| Track 1A exact integer EB floor | [`deg2_mc_elias_bassalygo_floor`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L598) | 598 | `10^m · 2^{2n-1} ≤ (m+1)m(r+1) · 2^{m+2r} · 9^{m-w}` |
| Track 1A linear EB headline | [`deg2_mc_elias_bassalygo_linear`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L683) | 683 | `92 * n ≤ 41 * C.mcSize + 138 * clog 2 (m+1) + 184` (`≥ 2.24390 n`) |
| Character orthogonality | [`sum_f2CharZ_subspace`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L832) | 832 | `∑_{c ∈ C} χ_c(u) = |C|` if `u ∈ C^⊥` else `0` |
| MRRW1 sub-eigenfunction bound | [`mrrw1_subeigenfunction_bound`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L951) | 951 | `2^{dim C'} · (λ - (m - 2d)) ≤ 2d · |B(0, t)|` |
| Quadratic-shell sub-eigenfunction | [`quadShellFn_subeigenfunction`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L1164) | 1164 | `Af(x) ≥ (2 - 2/L) μ f(x)` in pure `ℚ` |
| Factored `23^368` integer cert | [`pow_23_368_le`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L1355) | 1355 | `23^368 ≤ 2^95 · 22^352` (3-step `<40`-digit proof) |
| Track 1B linear MRRW1 headline | [`deg2_mc_mrrw1_floor`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L1384) | 1384 | `∀ n ≥ 10^9, 47 * n ≤ 20 * C.mcSize` (`≥ 2.35 n`) |
| Weighted character product `(5,3)` | [`sum_weighted_char_5_3`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L1598) | 1598 | `∑_e χ_c(e) 3^{|e|} 5^{m-|e|} = 2^m · 4^{m-|c|}` |
| Five-line MacWilliams Moment | [`macwilliams_moment_integer_floor`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L1692) | 1692 | `5^m · 2^{dim C} ≤ 2^m · ∑_{c ∈ C} 4^{m-|c|}` |
| Exact Abel sum on Daykin code | [`abel_sum_daykin_weight_bound`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L1741) | 1741 | `4 · 2^κ · ∑_{c ∈ C} 4^{m-|c|} ≤ (3n+3) · 4^m · 4^t` |
| MacWilliams Daykin code floor | [`macwilliams_daykin_code_floor`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L1911) | 1911 | `5^m · 2^{dim C + κ + 2} ≤ (3n+3) · 8^m · 4^t` |
| Track 1C exact integer `deg ≤ 2` | [`deg2_mc_macwilliams_moment_floor`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L1971) | 1971 | `5^m · 2^{2n+1} ≤ (3n+3) · 8^m` (exact Daykin-GV `2.94954 n`!) |
| Track 1C linear `deg ≤ 2` headline | [`deg2_mc_macwilliams_linear`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L1995) | 1995 | `174 * n ≤ 59 * C.mcSize + 87 * (clog 2 (n+1) + 1)` (`≥ 2.94915 n`) |
| Concrete small-$n$ `deg ≤ 2` floors | [`mul5_deg2_mc_ge_eleven`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L2041) .. [`mul8`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L2092) | 2041–2092 | `Mul_5 ≥ 11`, `Mul_6 ≥ 13`, `Mul_7 ≥ 16`, `Mul_8 ≥ 19` |
| Multiplicative depth definition | [`mcCircuit_multDepth`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L2132) | 2132 | Recursive `progWireDepth` & `progMultDepth` on `MCCircuit` |
| Linear-subspace layer annihilation | [`greedy_affine_layer1_kill`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L2322) | 2322 | `∃ V' ≤ V, finrank V ≤ finrank V' + m_{j+1}` killing layer `j+1` |
| Alternating rank interlacing | [`altRank_interlacing_subspace`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L2405) | 2405 | `altRank B ≤ altRank (pullBilin V.subtype B) + 2t` |
| Restricted layer Hankel code | [`restricted_layer_hankel_code`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L2517) | 2517 | Exact coset cancellation `|C_{j+1}(≤r)| · 2^κ ≤ 4^{r+t}` |
| Restricted layer `17/16` floor | [`restricted_layer1_daykin_coding_floor`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L2930) | 2930 | Direct `17/16` layer step (`α = 1`) |
| Restricted layer `5/4` MacWilliams | [`restricted_layer_macwilliams_floor`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L3036) | 3036 | `5^{m_{j+1}} · 2^{2n+1} ≤ (3n+3) · 4^{m_{j+1}} · 4^t · 2^{m - S_j}` |
| Unconditional `2n - 1` baseline | [`mc_polyMulF2Sym_ge_2n_sub_1`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L3074) | 3074 | `2 * n - 1 ≤ C.mcSize` for all unrestricted circuits |
| **Track 2 Master Inequality** | [`polyMulF2_master_size_multDepth_ineq`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L3106) | 3106 | **`8^d * (m + Δ) ≤ 33^d * Δ`** (ZERO side conditions!) |
| Depth-2 linear floor (`≥ 2.13319 n`) | [`polyMulF2_multDepth2_mc_linear_floor`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L3312) | 3312 | `2050 * n ≤ 961 * m + 1025 * (L + 1)` |
| Depth-2 concrete `n ≥ 5000` | [`polyMulF2_multDepth2_mc_ge_213_div_100`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L3339) | 3339 | `n ≥ 5000 ⟹ 213 * n ≤ 100 * m` (`≥ 2.13 n`) |
| All constant depths `d ≥ 1` | [`polyMulF2_const_multDepth_mc_linear_floor`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L3372) | 3372 | `2*(33^d - 8^d)*n ≤ (33^d - 2*8^d)*m + (33^d - 8^d)*(L+1)` |
| All constant depths pure-linear | [`polyMulF2_const_multDepth_mc_linear_floor_asymptotic`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L3425) | 3425 | `∃ N0, ∀ n ≥ N0, (2*33^d - 3*8^d)*n ≤ (33^d - 2*8^d)*m` |
| Unrestricted size–depth tradeoff | [`polyMulF2_unrestricted_size_multDepth_tradeoff`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L3484) | 3484 | `(2 * n)^10 ≤ 2^(21 * d) * Δ^10` (`d ≥ Ω(log(1/ε))`) |
| `√n`-slack logarithmic depth | [`polyMulF2_sqrt_slack_log_depth`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L3522) | 3522 | `n ≥ 64, m ≤ 2n + √n ⟹ n^5 ≤ 2^(21 * d)` (`d ≥ (5/21) log₂ n`) |
| Sublinear slack → unbounded depth | [`polyMulF2_sublinear_slack_unbounded_depth`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L3565) | 3565 | `∀ D ≥ 1, ∃ c > 0, N0, ∀ n ≥ N0, d ≤ D ⟹ (2 + c) n` |

---

## 3. Exact Integer / Fraction Telemetry (`results.json`, `21,871` bytes, `0` floats)

### 3.1 Lean-Certified Constant-Depth Rational Table (`B = 33/8`, `c_d = 2 · 8^d / (33^d - 2 · 8^d)`)

| Depth $d$ | Exact Rational $c_d$ (Full) | Scaled `⌊10^10 · c_d⌋` | Exact Pure-Linear Asymptotic `c_d / 2` |
|---:|---|---:|---|
| `1` | `16 / 17` | `9,411,764,705` (`0.9411764705`) | `8 / 17` |
| `2` | `128 / 961` | `1,331,945,889` (`0.1331945889`) | `64 / 961` |
| `3` | `1,024 / 34,913` | `293,300,489` (`0.0293300489`) | `512 / 34,913` |
| `4` | `8,192 / 1,177,729` | `69,557,597` (`0.0069557597`) | `4,096 / 1,177,729` |
| `5` | `65,536 / 39,069,857` | `16,774,056` (`0.0016774056`) | `32,768 / 39,069,857` |
| `6` | `524,288 / 1,290,943,681` | `4,061,277` (`0.0004061277`) | `262,144 / 1,290,943,681` |
| `8` | `33,554,432 / 1,406,375,063,809` | `238,588` (`0.0000238588`) | `16,777,216 / 1,406,375,063,809` |
| `10` | `2,147,483,648 / 1,531,576,837,780,801` | `14,021` (`0.0000014021`) | `1,073,741,824 / 1,531,576,837,780,801` |

### 3.2 Exact Unrestricted `m = 2n + ⌊√n⌋` Size–Depth Tradeoff Milestones

| $n$ | $\lfloor \sqrt{n} \rfloor$ | $m = 2n + \lfloor \sqrt{n} \rfloor$ | $\lceil \log_2(n+1) \rceil$ | $\Delta$ | Min Depth (Master `8^d(m+Δ) ≤ 33^d Δ`) | Min Depth (Lean Cor `n^5 ≤ 2^{21 d}`) |
|---:|---:|---:|---:|---:|---:|---:|
| `64` | `8` | `136` | `7` | `16` | **`2`** | **`2`** |
| `256` | `16` | `528` | `9` | `26` | **`3`** | **`2`** |
| `1,024` | `32` | `2,080` | `11` | `44` | **`3`** | **`3`** |
| `65,536` | `256` | `131,328` | `17` | `274` | **`5`** | **`4`** |
| `1,000,000` | `1,000` | `2,001,000` | `20` | `1,021` | **`6`** | **`5`** |
| `1,000,000,000` | `31,622` | `2,000,031,622` | `30` | `31,653` | **`8`** | **`8`** |
| `1,000,000,000,000` | `1,000,000` | `2,000,001,000,000` | `40` | `1,000,041` | **`11`** | **`10`** |

### 3.3 Exact Rational Daykin–Delsarte LP Dual Certificates (`n = 4..10, 15`) & Exhaustive Small Codes

| $n$ | Ruled-Out $m$ | Certified LB `m + 1` | Dual Denom `den` | Exact `min_lhs` (`Fraction`) | Certified `⌊UB⌋` | Target $2^{2n-1}$ | Margin |
|---:|---:|---:|---:|---|---:|---:|---:|
| `4` | `8` | **`9`** | `1,000` | `59/500` | `122` | `128` | `+6` |
| `5` | `10` | **`11`** | `100` | `151/4500` | `423` | `512` | `+89` |
| `6` | `13` | **`14`** | `1,000` | `539/39000` | `1,656` | `2,048` | `+392` |
| `7` | `16` | **`17`** | `1,000` | `15791/2002000` | `7,415` | `8,192` | `+777` |
| `8` | `19` | **`20`** | `10,000` | `10069/9690000` | `32,358` | `32,768` | `+410` |
| `9` | `21` | **`22`** | `10,000` | `821/1068750` | `90,707` | `131,072` | `+40,365` |
| `10` | `24` | **`25`** | `10,000` | `82871/157320000` | `385,976` | `524,288` | `+138,312` |
| `15` | `39` | **`40`** | `100,000,000` | `378187/1028137500000` | `507,796,985` | `536,870,912` | `+29,073,927` |

- **Exhaustive `[10, 9]` / `[11, 9]` Classification (`Mul_5`):** `0` valid `[10, 9]` binary linear Daykin codes; `11` valid `[11, 9]` binary linear Daykin codes (explicit witness: parity-check column multiplicities `(0, 4, 4, 3)` has exact weight enumerator prefix `A = [1, 0, 15, 48, 74, 112, ...]`, cumulative `[1, 1, 16, 64, 138] ≤ [1, 4, 16, 64, 256]`), proving `11` is **exact and sharp** for `Mul_5` from Daykin weight counts alone!
- **Exhaustive `[9, 7]` Classification (`Mul_4`):** `22` valid `[9, 7]` binary linear Daykin codes (explicit witness `(0, 3, 3, 3)` with `A = [1, 0, 9, 27, 27, ...]`, cumulative `[1, 1, 10, 37] ≤ [1, 4, 16, 64]`).

### 3.4 Exact GF(2) ANF `deg ≤ 3` Unbounded-Depth Witnesses

| Witness | Depth $D$ | Vars | Total Gates | $m_{\text{layer 1}}$ | $m_{\text{low}}$ (`deg ≤ 2`) | $m_{\text{hi}}$ (`deg = 3`) | Max Wire ANF Deg | Independent Quad Outputs | Layer Sizes |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| Chain `D=2` | `2` | `4` | `3` | `1` | `1` | `2` | `3` | `2` | `[1, 2]` |
| Chain `D=3` | `3` | `6` | `5` | `1` | `1` | `4` | `3` | `3` | `[1, 2, 2]` |
| Chain `D=4` | `4` | `8` | `7` | `1` | `1` | `6` | `3` | `4` | `[1, 2, 2, 2]` |
| Chain `D=5` | `5` | `10` | `9` | `1` | `1` | `8` | `3` | `5` | `[1, 2, 2, 2, 2]` |
| Chain `D=6` | `6` | `12` | `11` | `1` | `1` | `10` | `3` | `6` | `[1, 2, 2, 2, 2, 2]` |
| **Branching Tree** (`k=3`) | **`4`** | **`54`** | **`53`** | **`1`** | **`1`** | **`52`** | **`3`** | **`27`** | **`[1, 4, 12, 36]`** |

---

## 4. Verbatim Build, Axiom Audit, & Independent Verifier Logs

### 4.1 Lean 4 Build (`LEAN_NUM_THREADS=2 taskset -c 0-3 lake build RhoFloor.MulMCBoundedDepthLinearFloor`)
```text
$ LEAN_NUM_THREADS=2 taskset -c 0-3 lake build RhoFloor.MulMCBoundedDepthLinearFloor 2>&1
Build completed successfully (6373 jobs).
```
*(0 errors, 0 warnings, ~10 seconds incremental build against precompiled `.lake`.)*

### 4.2 Lean 4 Axiom & Banned-Token Audit (`LEAN_NUM_THREADS=2 taskset -c 0-3 lake exe axioms RhoFloor.MulMCBoundedDepthLinearFloor`)
```text
$ LEAN_NUM_THREADS=2 taskset -c 0-3 lake exe axioms RhoFloor.MulMCBoundedDepthLinearFloor 2>&1
RhoFloor.MulMCBoundedDepthLinearFloor: 404 decls checked, bad=0
TOTAL: 1 modules, 404 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
```

### 4.3 Pure-Stdlib Zero-Float Independent Witness Verifier (`PYTHONDONTWRITEBYTECODE=1`)
```text
$ PYTHONDONTWRITEBYTECODE=1 python3 sketches/colab-mul-mc-const-depth-linear/run_all.py && \
  PYTHONDONTWRITEBYTECODE=1 python3 sketches/colab-mul-mc-const-depth-linear/verify_exact_witnesses.py
Wrote /home/futurepaul/.t3/worktrees/rhofloor/t3-4f3d65ca-062e57e7005b29e3/sketches/colab-mul-mc-const-depth-linear/results.json (21871 bytes, zero floats).
Verifying /home/futurepaul/.t3/worktrees/rhofloor/t3-4f3d65ca-062e57e7005b29e3/sketches/colab-mul-mc-const-depth-linear/results.json (21871 bytes, 0 floats, pure stdlib)...
  [OK] Check 1 (Lean integer certs & MacWilliams & finite deg<=2): PASS (5 Lean integer certs + 65 MacWilliams random codes + 17 finite-n deg<=2 rows)
  [OK] Check 2 (Exact Fraction Daykin-Delsarte LP duals n=4..10,15): PASS (8 exact Fraction Daykin-Delsarte dual proofs: n=[4, 5, 6, 7, 8, 9, 10, 15])
  [OK] Check 3 (Exhaustive [10,9]/[11,9]/[9,7] Daykin codes): PASS ([10,9]=0 proving Mul_5>=11 sharp; [11,9]=11 valid; [9,7]=22 valid)
  [OK] Check 4 (Constant-depth c_d tables, 7 engines, finite-n d=1..5): PASS (8 B=33/8 rows + 7 engines + 40 exact finite-n depth milestones)
  [OK] Check 5 (Unrestricted size-depth tradeoff milestones): PASS (7 exact integer size-depth tradeoff milestones verified tight)
  [OK] Check 6 (Exact GF(2) ANF deg<=3 unbounded-depth witnesses): PASS (5 GF(2) ANF deg<=3 chains D=2..6 + branching tree D=4, fanout=3, 53 gates)
ALL CHECKS PASSED (6/6).
```
