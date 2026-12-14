# Track 52 Mathematical Proofs, Falsifications, & Gap Analysis: Super-Logarithmic Constant-Fraction `𝔽₂` Rigidity via Coprime `𝔽₄` Transfer (`Track 50 W1` Conquered!) & Square-Free Determinantal Minimum Degree (`Track 48 WL48.1`)

- **Role & Stage:** Neon Explorer #10 (Track 52 Stage 1 Conceptual Explorer in `Neon Explorer -> Astra Formalizer -> Astra Referee`)
- **Branch:** `track52/neon-alman-f4-rigidity-and-det-mindeg` (Stage 1 pure math + Python verification; zero `.lean` edits, zero `lake`/`lean` builds)
- **Companion Files:** `SKETCH.md` (Master Truth Inventory & Stage 2 Astra Formalization Spec), `probe_track52.py` (deterministic Core-4 verification & falsification harness, `taskset -c 4 python3 -W error -B probe_track52.py`, exit `0`, `0` warnings)

> **Strict Tagging Convention:** Every claim below is tagged as one of:
> - **`[PROVED / VERIFIED IN PYTHON]`** — Complete zero-gap proof ready for Stage 2 Astra formalization in pure Mathlib4, cross-checked by assertions in `probe_track52.py`.
> - **`[FALSIFIED — COUNTEREXAMPLE]`** — Killed definitively by an explicit analytical and finite counterexample reproduced in `probe_track52.py`.
> - **`[OPEN WISH LEMMA]`** — Exact isolated atomic gap remaining after all proven reductions.

---

## Part I — Front A (`Track 50 W1` CONQUERED!): First Explicit Super-Logarithmic Constant-Fraction Matrix Rigidity Over `𝔽₄` and `𝔽₂` (Zero Real Analysis, Pure `ℚ[ζ]`!)

### 1.1 Exact Audit of Alman (`arXiv:2608.06592`)

Josh Alman (*Superlogarithmic-Rank Matrix Rigidity for the Walsh–Hadamard Transform*, `arXiv:2608.06592v1`, Aug 6, 2026) proves that for every $n \ge 2000$ ($N = 2^n$), the Walsh–Hadamard matrix $H_n[x, y] = (-1)^{x \cdot y} \in \mathbb{F}_3^{\mathbb{F}_2^n \times \mathbb{F}_2^n}$ satisfies
$$\mathcal{R}^{\mathbb{F}_3}_{H_n}\!\left(\left\lfloor \frac{\log_2^2 N}{80} \right\rfloor\right) \;>\; \frac{N^2}{100}.$$
Crucially, the proof does **NOT** use Smolensky polynomials, slice rank, or unchanged submatrices. Instead, it combines five elementary ingredients:
1. **Lemma 2 (Small output set vs. small average overlap / $T T^*$ method):** For unit vectors $p_\gamma, q_\gamma \in \mathbb{C}^d$ ($\gamma \in \Omega$) where $q_\gamma$ takes $\le M$ values, $|\mathbb{E}_\alpha \langle q_\alpha, p_\alpha \rangle|^{2s} \le M \max_\gamma \mathbb{E}_\beta |\langle p_\gamma, p_\beta \rangle|^s$.
2. **Random signed column probes ($\mathbb{F}_3$):** $a_\alpha = \sum_{j=1}^k \varepsilon_j e_{y_j} \in \mathbb{F}_3^G$ with $(y_1, \dots, y_k)$ linearly independent in $\mathbb{F}_2^n$ and $\varepsilon_j \in \{\pm 1\}$; phase encoding $\mathrm{enc}(v)_x = N^{-1/2} e^{2\pi i v_x / 3}$, giving $M \le 3^r$.
3. **Lemma 3 (Correlation signal):** Averaging $e^{2\pi i \varepsilon \Delta[x, y] / 3}$ over $\varepsilon \in \{\pm 1\}$ yields $1$ if $\Delta[x, y] = 0$ and $-1/2$ otherwise, so even-$k$ Jensen gives $\mathbb{E}[z(a)] \ge (1 - \frac{3}{2}\delta)^k$.
4. **Lemma 4 (Column expansion & subspace weight):** Expanding $e^{2\pi i \sigma / 3} = -\frac{1}{2} + \frac{i\sqrt{3}}{2}\sigma$ ($\sigma \in \{\pm 1\}$) in the orthonormal columns of $H_n$ yields squared Fourier weights $(1/4, 3/4)$ on $\mathbb{F}_2$, so $\|p_{\alpha, W}\|_2^2 \le (3/4)^{k - \dim W}$ by RREF projection.
5. **Lemma 5 & Proposition 6 (Subspace intersection tail & balancing moment $s = 3g$):** $\Pr(\dim(U \cap V) \ge t) \le 2^{-(n-2k)t}$ balances $(3/4)^{3g} = 2^{-g}(27/32)^g$.

**Surprising Discovery of Track 52:** Swapping the coprime pair $(2, \mathbb{F}_3) \longleftrightarrow (3, \mathbb{F}_4)$ not only transfers with **ZERO characteristic-2 obstruction** — it becomes **STRICTLY STRONGER AND PURELY ALGEBRAIC OVER `ℚ[ζ]`**:
- The additive character $\psi : (\mathbb{F}_4, +) \to \{+1, -1\}$ is **real-valued** (rational!), eliminating $\mathbb{C}$ from Lemmas 2 and 3.
- The unit average is $-\frac{1}{3}$ (giving $1 - \frac{4}{3} d_x$ instead of $1 - \frac{3}{2} d_x$).
- The 3-point DFT weights are $(\frac{1}{9}, \frac{4}{9}, \frac{4}{9})$, with max **$\frac{4}{9}$** (strictly better than $\frac{3}{4}$!), lowering the balancing moment from $s = 3 g$ to **$s = 2 g$** with faster geometric decay $\frac{16}{27}$ vs. $\frac{27}{32}$!
- Using the normalized inner product $\langle u, v \rangle_G := \frac{1}{|G|} \sum_{x \in G} \overline{u_x} v_x$ over the **Eisenstein rational field** $\mathbb{Q}[\zeta]$ eliminates **ALL** of $\mathbb{R}$, $\mathbb{C}$, $\sqrt{N}$, $\sqrt{3}$, $\log$, and $\exp$!
- Paired with Track 50's Field-Extension Rigidity Sandwich `T4` ($2 \mathcal{R}^{\mathbb{F}_4}_A(r) \le \mathcal{R}^{\mathbb{F}_2}_{\Phi_2(A)}(r)$), this delivers the **first explicit super-logarithmic constant-fraction rigidity lower bound over $\mathbb{F}_2$**, holding for **every $m \ge 24$** (compared to Alman's $n \ge 2000$)!

---

### 1.2 Algebraic Setup: Concrete `𝔽₄`, Real Character `ψ`, & Eisenstein Rational Field `ℚ[ζ]` (`T52.A1`) `[PROVED / VERIFIED IN PYTHON]`

1. **Concrete `𝔽₄`:** Define $\mathbb{F}_4 := \mathbb{F}_2 \times \mathbb{F}_2$ representing $a + b\omega$ ($\omega^2 = 1 + \omega$, $\omega^3 = 1$) with componentwise addition and multiplication
   $$(a, b) \cdot (c, d) := (ac + bd,\; ad + bc + bd).$$
   Here $0 = (0, 0)$, $1 = (1, 0)$, $\omega = (0, 1)$, $\omega^2 = (1, 1)$, and $\mathbb{F}_4^\times = \{1, \omega, \omega^2\} = \{\omega^0, \omega^1, \omega^2\}$.
2. **Rational additive character $\psi : (\mathbb{F}_4, +) \to \{+1, -1\} \subset \mathbb{Q}$:**
   $$\psi(a, b) := \begin{cases} 1 & \text{if } b = 0, \\ -1 & \text{if } b = 1 \end{cases} \quad \bigl(= (-1)^{\mathrm{Tr}_{\mathbb{F}_4/\mathbb{F}_2}(a + b\omega)}\bigr).$$
   - **Homomorphism:** $\psi((a_1, b_1) + (a_2, b_2)) = (-1)^{b_1 + b_2} = \psi(a_1, b_1)\psi(a_2, b_2)$.
   - **Unit-group average:** For every $z \in \mathbb{F}_4$,
     $$\frac{1}{3} \sum_{\varepsilon \in \mathbb{F}_4^\times} \psi(\varepsilon z) = \begin{cases} 1 & \text{if } z = 0, \\ -\dfrac{1}{3} & \text{if } z \ne 0. \end{cases}$$
     *(Proof: for $z = 0$, $\varepsilon z = 0$ gives $(1+1+1)/3 = 1$; for $z \ne 0$, $\varepsilon \mapsto \varepsilon z$ permutes $\mathbb{F}_4^\times = \{1, \omega, \omega^2\}$, giving $(1 - 1 - 1)/3 = -1/3$.)*
3. **Coprime characteristic-2 Fourier matrix $F^{(3)}_m$:** For $m \in \mathbb{N}$, set $G := (\mathrm{Fin}\, m \to \mathrm{ZMod}\, 3)$ ($N := |G| = 3^m$) and
   $$F^{(3)}_m[x, y] := \omega^{\langle x, y \rangle_{\mathbb{F}_3}} \in \mathbb{F}_4^\times, \qquad \langle x, y \rangle_{\mathbb{F}_3} := \sum_{i=0}^{m-1} x_i y_i \in \mathrm{ZMod}\, 3.$$
   Its regular-representation lift $\Phi_2(F^{(3)}_m) \in \mathbb{F}_2^{(2 \cdot 3^m) \times (2 \cdot 3^m)}$ replaces each entry $(a, b) \in \mathbb{F}_4$ by the $2 \times 2$ binary matrix $\begin{pmatrix} a & b \\ b & a + b \end{pmatrix}$ (representing multiplication by $a + b\omega$ in the $\mathbb{F}_2$-basis $\{1, \omega\}$).
4. **Eisenstein rational field $\mathbb{Q}[\zeta]$ (`EisensteinQ`):** Define $\mathbb{Q}[\zeta] := \mathbb{Q} \times \mathbb{Q}$ representing $a + b\zeta$ ($\zeta^2 + \zeta + 1 = 0$, $\zeta^3 = 1$), with:
   - $(a, b) \cdot (c, d) := (ac - bd,\; ad + bc - bd)$,
   - conjugation $\overline{(a, b)} := (a - b,\; -b)$ (since $\bar{\zeta} = \zeta^2 = -1 - \zeta$),
   - squared norm $\mathrm{normSq}(a, b) := a^2 - ab + b^2 = (a - b/2)^2 + \frac{3}{4} b^2 \in \mathbb{Q}_{\ge 0}$, satisfying $z \bar{z} = (\mathrm{normSq}(z), 0)$, $\mathrm{normSq}(z_1 z_2) = \mathrm{normSq}(z_1)\mathrm{normSq}(z_2)$, and $\mathrm{normSq}(z) = 0 \iff z = 0$.
   - Embed $\mathbb{Q} \hookrightarrow \mathbb{Q}[\zeta]$ via $q \mapsto (q, 0)$. Set $\zeta^0 := (1, 0)$, $\zeta^1 := (0, 1)$, $\zeta^2 := (-1, -1)$.
5. **Exact 3-point DFT of $\psi(\omega^v)$ in $\mathbb{Q}[\zeta]$:**
   Set $c_0 := -\frac{1}{3}$, $c_1 := \frac{2}{3}$, $c_2 := \frac{2}{3} \in \mathbb{Q}$. For every $v \in \mathrm{ZMod}\, 3$:
   $$\psi(\omega^v) \;=\; c_0 + c_1 \zeta^v + c_2 \zeta^{2v} \quad \text{in } \mathbb{Q}[\zeta]. \tag{1.1}$$
   *Proof:* Check all 3 cases: $v = 0 \implies -\frac{1}{3} + \frac{2}{3} + \frac{2}{3} = 1 = \psi(1)$; $v \in \{1, 2\} \implies -\frac{1}{3} + \frac{2}{3}(\zeta + \zeta^2) = -\frac{1}{3} - \frac{2}{3} = -1 = \psi(\omega^v)$. Moreover, $|c_0|^2 = \frac{1}{9}$ and $|c_1|^2 = |c_2|^2 = \frac{4}{9}$ (sum $= 1$, max $= \frac{4}{9}$). $\square$
6. **Normalized Hermitian inner product (zero square roots!):** For any nonempty finite index set $S$ and $u, v : S \to \mathbb{Q}[\zeta]$, define
   $$\langle u, v \rangle_S := \frac{1}{|S|} \sum_{x \in S} \overline{u_x} \cdot v_x \in \mathbb{Q}[\zeta], \qquad \|u\|_S^2 := \frac{1}{|S|} \sum_{x \in S} \mathrm{normSq}(u_x) \in \mathbb{Q}_{\ge 0}.$$
   - **Cauchy–Schwarz in $\mathbb{Q}[\zeta]^S$ (3 lines):** $\mathrm{normSq}(\langle u, v \rangle_S) \le \|u\|_S^2 \cdot \|v\|_S^2$. *(If $\|v\|_S^2 = 0$, then $v = 0$ and LHS $= 0$. Otherwise set $\lambda := \langle v, u \rangle_S / \|v\|_S^2 \in \mathbb{Q}[\zeta]$ and expand $0 \le \|u - \lambda v\|_S^2 = \|u\|_S^2 - \mathrm{normSq}(\langle u, v \rangle_S) / \|v\|_S^2$.)*
   - **Orthonormal Fourier basis on $G = \mathbb{F}_3^m$:** Define $(h_y)_x := \zeta^{\langle x, y \rangle_{\mathbb{F}_3}}$ ($y \in G$). Then $\langle h_y, h_{y'} \rangle_G = \frac{1}{N}\sum_{x \in G} \zeta^{\langle x, y' - y \rangle} = \delta_{y, y'}$ (for $y' \ne y$, pick a coordinate where $(y' - y)_i \ne 0$; summing over $x_i \in \mathrm{ZMod}\, 3$ gives $1 + \zeta + \zeta^2 = 0$).

---

### 1.3 Pure-`ℚ` Small-Output-Set vs. Small-Average-Overlap Inequality (`T52.A2`) `[PROVED / VERIFIED IN PYTHON]`

**Lemma 1.2 (`small_output_overlap_rat` — Pure-`ℚ` Lemma 2).**
*Let $\Omega$ and $G$ be nonempty finite types, and let $p, q : \Omega \to (G \to \mathbb{Q})$ satisfy $\|p_\gamma\|_G^2 = \|q_\gamma\|_G^2 = 1$ for every $\gamma \in \Omega$. Suppose the image $C := \{q_\gamma : \gamma \in \Omega\}$ has cardinality $|C| \le M$ ($M \ge 1$). Then for every integer $s \ge 1$:*
$$\left|\frac{1}{|\Omega|} \sum_{\alpha \in \Omega} \langle q_\alpha, p_\alpha \rangle_G\right|^{2s} \;\le\; M \cdot \max_{\gamma \in \Omega} \left(\frac{1}{|\Omega|} \sum_{\beta \in \Omega} \big|\langle p_\gamma, p_\beta \rangle_G\big|^s\right). \tag{1.2}$$

*Proof (Pure `ℚ`, zero $\mathbb{C}$, zero $\sqrt{\cdot}$).*
For $u : G \to \mathbb{Q}$, define its $s$-fold tensor power $u^{\otimes s} : (\mathrm{Fin}\, s \to G) \to \mathbb{Q}$ by $u^{\otimes s}(\vec{x}) := \prod_{i=0}^{s-1} u(\vec{x}_i)$. By Fubini over the product set $G^s$, $\langle u^{\otimes s}, v^{\otimes s} \rangle_{G^s} = (\langle u, v \rangle_G)^s$ for all $u, v : G \to \mathbb{Q}$. Set $P_\alpha := p_\alpha^{\otimes s}$ and $Q_c := c^{\otimes s}$ ($c \in C$).
1. Set $b := \bigl|\frac{1}{|\Omega|}\sum_{\alpha \in \Omega} \langle q_\alpha, p_\alpha \rangle_G\bigr| \in \mathbb{Q}_{\ge 0}$. By triangle inequality and pure-`ℚ` discrete power-mean / Jensen ($x \mapsto x^s$ is convex on $\mathbb{Q}_{\ge 0}$: $x^s - \mu^s - s\mu^{s-1}(x - \mu) = (x - \mu)^2 \sum_{j=0}^{s-2} (j+1) x^{s-2-j}\mu^j \ge 0$ for all $x, \mu \ge 0$!):
   $$b^s \;\le\; \left(\frac{1}{|\Omega|} \sum_{\alpha \in \Omega} |\langle q_\alpha, p_\alpha \rangle_G|\right)^s \;\le\; \frac{1}{|\Omega|} \sum_{\alpha \in \Omega} |\langle q_\alpha, p_\alpha \rangle_G|^s \;=\; \frac{1}{|\Omega|} \sum_{\alpha \in \Omega} |\langle Q_{q_\alpha}, P_\alpha \rangle_{G^s}|.$$
2. For each $\alpha \in \Omega$, define the sign $\sigma_\alpha := 1$ if $\langle Q_{q_\alpha}, P_\alpha \rangle_{G^s} \ge 0$ and $-1$ otherwise, and set $\widetilde{P}_\alpha := \sigma_\alpha P_\alpha \in \mathbb{Q}^{G^s}$. Then $\langle Q_{q_\alpha}, \widetilde{P}_\alpha \rangle_{G^s} = |\langle Q_{q_\alpha}, P_\alpha \rangle_{G^s}|$.
3. For each $c \in C$, define $S_c := \frac{1}{|\Omega|} \sum_{\alpha \in \Omega} \mathbf{1}_{q_\alpha = c} \widetilde{P}_\alpha \in \mathbb{Q}^{G^s}$. Then $b^s \le \sum_{c \in C} \langle Q_c, S_c \rangle_{G^s}$. Squaring and applying `Finset.sum_mul_sq_le_sq_mul_sq` over $c \in C$ and then Cauchy–Schwarz $\langle Q_c, S_c \rangle_{G^s}^2 \le \|Q_c\|_{G^s}^2 \|S_c\|_{G^s}^2 = \|S_c\|_{G^s}^2$ (since $\|Q_c\|_{G^s}^2 = (\|c\|_G^2)^s = 1$) gives:
   $$b^{2s} \;\le\; |C| \sum_{c \in C} \langle Q_c, S_c \rangle_{G^s}^2 \;\le\; M \sum_{c \in C} \|S_c\|_{G^s}^2.$$
4. Expanding the squared norms over $\alpha, \beta \in \Omega$:
   $$\sum_{c \in C} \|S_c\|_{G^s}^2 \;=\; \frac{1}{|\Omega|^2} \sum_{\alpha, \beta \in \Omega} \mathbf{1}_{q_\alpha = q_\beta} \sigma_\alpha \sigma_\beta \langle P_\alpha, P_\beta \rangle_{G^s} \;\le\; \frac{1}{|\Omega|^2} \sum_{\alpha, \beta \in \Omega} |\langle p_\alpha, p_\beta \rangle_G|^s \;\le\; \max_{\gamma \in \Omega} \left(\frac{1}{|\Omega|} \sum_{\beta \in \Omega} |\langle p_\gamma, p_\beta \rangle_G|^s\right). \qquad \square$$

---

### 1.4 Pure-`ℚ` Correlation Signal Lower Bound & Zero-Convexity Even-Power Jensen (`T52.A3`) `[PROVED / VERIFIED IN PYTHON]`

Suppose $L \in \mathbb{F}_4^{G \times G}$ has $\mathrm{rank}_{\mathbb{F}_4}(L) \le r$ and $\Delta := F^{(3)}_m - L = F^{(3)}_m + L \in \mathbb{F}_4^{G \times G}$ satisfies $|\{(x, y) \in G^2 : \Delta[x, y] \ne 0\}| \le \delta N^2$.
Fix an even integer $k \ge 2$ with $k \le m / 4$. Let $\Omega$ be the set of all pairs $\alpha = (y_1, \dots, y_k;\; \varepsilon_1, \dots, \varepsilon_k)$ where $(y_1, \dots, y_k) \in G^k$ is $\mathbb{F}_3$-linearly independent and $\varepsilon_1, \dots, \varepsilon_k \in \mathbb{F}_4^\times$. For $\alpha \in \Omega$, define the $k$-sparse probe $a_\alpha := \sum_{j=1}^k \varepsilon_j e_{y_j} \in \mathbb{F}_4^G$, and define the real/rational unit vectors (via $\mathrm{enc}(v)_x := \psi(v_x) \in \{+1, -1\} \subset \mathbb{Q}$):
$$p_\alpha := \mathrm{enc}\!\bigl(F^{(3)}_m a_\alpha\bigr), \qquad q_\alpha := \mathrm{enc}(L a_\alpha) \qquad \in \mathbb{Q}^G.$$
Since $\mathrm{im}(L) \le \mathbb{F}_4^G$ has $\mathbb{F}_4$-dimension $\le r$, $|\mathrm{im}(L)| \le 4^r$, so $q_\alpha$ takes at most $M = 4^r$ distinct values.

**Lemma 1.3a (6-Line Pure-`ℚ` Even-Power Tangent / Jensen Inequality — Zero `Analysis.Convex`!).**
*For every even integer $k = 2q \ge 2$ and every $x, \mu \in \mathbb{Q}$:*
$$x^k - \mu^k - k \mu^{k - 1}(x - \mu) \;\ge\; 0.$$
*Consequently, for any nonempty finite set $G$ and $f : G \to \mathbb{Q}$ with $\mu := \frac{1}{|G|} \sum_{x \in G} f(x)$, $\frac{1}{|G|} \sum_{x \in G} f(x)^k \ge \mu^k$.*

*Proof.*
- **Case 1 ($x \mu \le 0$):** Since $k - 1$ is odd, $\mu^{k-1} x = \mu^{k-2}(\mu x) \le 0$, so $x^k - \mu^k - k\mu^{k-1}(x - \mu) = x^k + (k - 1)\mu^k + k(-\mu^{k-1} x) \ge 0$.
- **Case 2 ($x \mu \ge 0$):** By telescoping, $x^k - \mu^k - k\mu^{k-1}(x - \mu) = (x - \mu)^2 \sum_{j=0}^{k-2} (j + 1) x^{k-2-j}\mu^j$. For every $0 \le j \le k - 2$, $(k - 2 - j)$ and $j$ have the same parity, so $x^{k-2-j}\mu^j \ge 0$ (either both exponents are even, or one factor of $x\mu \ge 0$ makes both remaining exponents even). Hence every summand is $\ge 0$.
Averaging over $x = f(v)$ ($v \in G$) cancels $\sum_v (f(v) - \mu) = 0$. $\square$

**Lemma 1.3b (`correlation_lower_bound_f4` — Lemma 3).**
*If $m \ge 8$, $k = 2\lfloor m / 8 \rfloor$ (so $k \ge 2$ is even and $m \ge 4 k$), and $\delta \le \frac{1}{50}$, then:*
$$\frac{1}{|\Omega|} \sum_{\alpha \in \Omega} \langle q_\alpha, p_\alpha \rangle_G \;>\; \frac{9}{10} \left(\frac{73}{75}\right)^k.$$
*(And for $\delta \le \frac{1}{10}$, the identical proof gives $> \frac{9}{10} (13/15)^k$.)*

*Proof.* For any $a \in \mathbb{F}_4^G$, since $\psi$ is an additive homomorphism and $\Delta = F^{(3)}_m + L$ in char $2$:
$$z(a) := \langle \mathrm{enc}(L a), \mathrm{enc}(F^{(3)}_m a) \rangle_G = \frac{1}{N} \sum_{x \in G} \psi((L a)_x)\psi((F^{(3)}_m a)_x) = \frac{1}{N} \sum_{x \in G} \psi((\Delta a)_x).$$
1. **Unconditioned expectation over $\Omega_{\mathrm{all}} := G^k \times (\mathbb{F}_4^\times)^k$:**
   For fixed row $x \in G$, let $d_x := \frac{1}{N} |\{y \in G : \Delta[x, y] \ne 0\}|$. For each $j$, averaging $\psi(\varepsilon_j \Delta[x, Y_j])$ over $(Y_j, \varepsilon_j) \in G \times \mathbb{F}_4^\times$ gives $(1 - d_x) \cdot 1 + d_x \cdot (-\frac{1}{3}) = 1 - \frac{4}{3} d_x$. By independence of the $k$ pairs $(Y_j, \varepsilon_j)$:
   $$\mathbb{E}_{\Omega_{\mathrm{all}}}[z(a)] = \frac{1}{N} \sum_{x \in G} \left(1 - \frac{4}{3} d_x\right)^k \;\ge\; \left(1 - \frac{4}{3}\delta\right)^k \;\ge\; \left(\frac{73}{75}\right)^k,$$
   using Lemma 1.3a (since $k$ is even!) and $\frac{1}{N}\sum_{x \in G} d_x \le \delta \le \frac{1}{50} \implies 1 - \frac{4}{3}\delta \ge \frac{73}{75} > 0$.
2. **Linear-independence failure tail $\eta := \Pr_{\Omega_{\mathrm{all}}}(I^c)$:**
   Counting ordered independent $k$-tuples in $\mathbb{F}_3^m$:
   $$1 - \eta = \prod_{j=0}^{k-1} \left(1 - 3^{j - m}\right) \ge 1 - \sum_{j=0}^{k-1} 3^{j - m} = 1 - \frac{3^k - 1}{2 \cdot 3^m} > 1 - \frac{1}{2} 3^{k - m}.$$
   Since $m \ge 4 k$, $m - k \ge 3 k$, so $\eta < \frac{1}{2} \cdot 3^{-3k} = \frac{1}{2}(1/27)^k$. Because $\frac{1}{27} < \frac{73}{75}$ and $\frac{1}{54} < \frac{73}{750}$, we have $\eta < \frac{1}{10}(73/75)^k$ for EVERY $k \ge 1$!
   *(For $\delta \le 1/10$: $\frac{1}{27} < \frac{13}{15}$ and $\frac{1}{54} < \frac{13}{150}$, so $\eta < \frac{1}{10}(13/15)^k$ for every $k \ge 1$ as well!)*
3. **Conditioning on $I$:** Since $z(a) \le 1$ pointwise, $\mathbb{E}[z(a) \mid I^c] \le 1$, so
   $$(1 - \eta)\mathbb{E}_\Omega[z_\alpha] = \mathbb{E}_{\Omega_{\mathrm{all}}}[z(a)] - \eta \mathbb{E}[z(a) \mid I^c] \ge \left(\frac{73}{75}\right)^k - \eta > \frac{9}{10}\left(\frac{73}{75}\right)^k > 0.$$
   Since $0 < 1 - \eta \le 1$, $\mathbb{E}_\Omega[z_\alpha] \ge (1 - \eta)\mathbb{E}_\Omega[z_\alpha] > \frac{9}{10}(73/75)^k$. $\square$

---

### 1.5 Pure-`EisensteinQ` Subspace Weight, Intersection Tail, & High-Moment Overlap (`T52.A4`, `T52.A5`) `[PROVED / VERIFIED IN PYTHON]`

For $\alpha = (y_1, \dots, y_k;\; \varepsilon_1, \dots, \varepsilon_k) \in \Omega$, let $U_\alpha := \operatorname{span}_{\mathbb{F}_3}\{y_1, \dots, y_k\} \le G$ ($\dim_{\mathbb{F}_3} U_\alpha = k$), and let $\phi_\alpha : \mathbb{F}_3^k \xrightarrow{\sim} U_\alpha$ be the $\mathbb{F}_3$-linear bijection $\phi_\alpha(u) := \sum_{j=1}^k u_j y_j$. Writing $\varepsilon_j = \omega^{e_j}$ ($e_j \in \mathrm{ZMod}\, 3$), expand $p_\alpha$ in the orthonormal basis $\{h_y\}_{y \in G}$ of $\mathbb{Q}[\zeta]^G$:
$$(p_\alpha)_x = \prod_{j=1}^k \psi\!\bigl(\omega^{e_j + \langle x, y_j \rangle}\bigr) = \prod_{j=1}^k \left(\sum_{u_j \in \mathrm{ZMod}\, 3} c_{u_j} \zeta^{u_j e_j} \zeta^{u_j \langle x, y_j \rangle}\right) = \sum_{u \in \mathbb{F}_3^k} \left(\prod_{j=1}^k c_{u_j} \zeta^{u_j e_j}\right) (h_{\phi_\alpha(u)})_x.$$
Hence $p_\alpha = \sum_{y \in U_\alpha} b_{\alpha, y} h_y$ is supported strictly inside $U_\alpha$, with exact rational squared weights:
$$\mathrm{normSq}\!\bigl(b_{\alpha, \phi_\alpha(u)}\bigr) \;=\; \prod_{j=1}^k |c_{u_j}|^2 \;=\; \left(\frac{1}{9}\right)^{|\{j : u_j = 0\}|} \left(\frac{4}{9}\right)^{|\{j : u_j \ne 0\}|}. \tag{1.3}$$

**Lemma 1.4 (`subspace_fourier_weight_f4` — Lemma 4).**
*For every $\alpha \in \Omega$ and every $\mathbb{F}_3$-subspace $W \le U_\alpha$ of dimension $t$, let $p_{\alpha, W} := \sum_{y \in W} b_{\alpha, y} h_y \in \mathbb{Q}[\zeta]^G$. Then:*
$$\|p_{\alpha, W}\|_G^2 \;\le\; \left(\frac{4}{9}\right)^{k - t}.$$
*Consequently, for ALL $\alpha, \beta \in \Omega$ with $t := \dim_{\mathbb{F}_3}(U_\alpha \cap U_\beta)$:*
$$\big|\langle p_\alpha, p_\beta \rangle_G\big| \;\le\; \left(\frac{4}{9}\right)^{k - t}.$$

*Proof.* Let $D := \phi_\alpha^{-1}(W) \le \mathbb{F}_3^k$ ($\dim_{\mathbb{F}_3} D = t$). By Gaussian elimination / basis extension on $\mathbb{F}_3^k$, there is a $t$-element subset $J \subseteq \mathrm{Fin}\, k$ such that the coordinate projection $\pi_J : D \to (\mathrm{Fin}\, k \supseteq J \to \mathrm{ZMod}\, 3)$ is injective (hence bijective). Thus for each $x_J \in \mathbb{F}_3^J$, there is a unique completion $\theta(x_J) \in \mathbb{F}_3^{J^c}$ with $(x_J, \theta(x_J)) \in D$. Using $\mathrm{normSq}(b_{\alpha, \phi_\alpha(u)}) = \prod_{j \in J} w(u_j) \cdot \prod_{j \notin J} w(u_j)$ where $w(0) = \frac{1}{9}, w(1) = w(2) = \frac{4}{9} \le \frac{4}{9}$ and $\sum_{a \in \mathrm{ZMod}\, 3} w(a) = 1$:
$$\|p_{\alpha, W}\|_G^2 = \sum_{u \in D} \prod_{j=0}^{k-1} w(u_j) = \sum_{x_J \in \mathbb{F}_3^J} \left(\prod_{j \in J} w(x_j)\right) \underbrace{\left(\prod_{j \notin J} w(\theta(x_J)_j)\right)}_{\le (4/9)^{k - t}} \le \left(\frac{4}{9}\right)^{k - t} \prod_{j \in J} \left(\sum_{a \in \mathrm{ZMod}\, 3} w(a)\right) = \left(\frac{4}{9}\right)^{k - t}.$$
For any $\alpha, \beta \in \Omega$, setting $W := U_\alpha \cap U_\beta$, orthonormality of $\{h_y\}$ gives $\langle p_\alpha, p_\beta \rangle_G = \langle p_{\alpha, W}, p_{\beta, W} \rangle_G \in \mathbb{Q}$. By Cauchy–Schwarz in $\mathbb{Q}[\zeta]^G$, $(\langle p_\alpha, p_\beta \rangle_G)^2 \le \|p_{\alpha, W}\|_G^2 \|p_{\beta, W}\|_G^2 \le (4/9)^{2(k - t)}$, whence $|\langle p_\alpha, p_\beta \rangle_G| \le (4/9)^{k - t}$. $\square$

**Lemma 1.5 (`subspace_intersection_tail_f3` — Lemma 5) & Proposition 1.6 (`high_moment_overlap_f4` — Prop 6).**
1. *For any fixed $k$-dimensional $\mathbb{F}_3$-subspace $U \le \mathbb{F}_3^m$ and uniformly random $k$-dimensional $V \le \mathbb{F}_3^m$ (equivalently $V = U_\beta$ for uniform $\beta \in \Omega$, since every $k$-subspace has the same number $\prod_{i=0}^{k-1}(3^k - 3^i)$ of ordered bases), for all $0 \le t \le k$:*
   $$\Pr\bigl(\dim_{\mathbb{F}_3}(U \cap V) \ge t\bigr) \;\le\; 3^{-(m - 2k) t}.$$
   *Proof:* Identical double-count over $\mathbb{F}_3$: $U$ contains $\prod_{i=0}^{t-1}(3^k - 3^i) \le 3^{kt}$ ordered independent $t$-tuples; by $\mathrm{GL}_m(\mathbb{F}_3)$-transitivity, any fixed independent $t$-tuple lies in $V$ with probability $\prod_{i=0}^{t-1}\frac{3^k - 3^i}{3^m - 3^i} \le 3^{-(m - k)t}$. Union bound gives $3^{kt} 3^{-(m-k)t} = 3^{-(m-2k)t}$. $\square$
2. *Set $g := m - 2k \ge 1$ and $s := 2g$. Then for EVERY $\alpha \in \Omega$:*
   $$\frac{1}{|\Omega|} \sum_{\beta \in \Omega} \big|\langle p_\alpha, p_\beta \rangle_G\big|^{2g} \;<\; 3 \cdot 3^{-g k}.$$
   *Proof:* Grouping $\beta \in \Omega$ by $t = \dim_{\mathbb{F}_3}(U_\alpha \cap U_\beta)$ and setting $\ell := k - t$:
   $$\frac{1}{|\Omega|} \sum_{\beta \in \Omega} |\langle p_\alpha, p_\beta \rangle_G|^{2g} \;\le\; \sum_{t=0}^k 3^{-gt} \left(\frac{4}{9}\right)^{2g(k - t)} \;=\; 3^{-gk} \sum_{\ell=0}^k \left(\frac{16}{27}\right)^{g\ell} \;\le\; 3^{-gk} \sum_{\ell=0}^k \left(\frac{16}{27}\right)^\ell \;<\; \frac{27}{11} \cdot 3^{-gk} \;<\; 3 \cdot 3^{-gk}. \quad \square$$

---

### 1.6 Headline Breakthrough: Unconditional Explicit Super-Logarithmic Constant-Fraction Rigidity Over `𝔽₄` and `𝔽₂` (`T52.A6`) `[PROVED / VERIFIED IN PYTHON]`

**Theorem 1.7 (`explicit_superlog_rigidity_f4_and_f2` — Resolving Track 50 `W1`!).**
1. **Over $\mathbb{F}_4$ ($N_4 = 3^m$):** For EVERY integer $m \ge 24$,
   $$\mathcal{R}^{\mathbb{F}_4}_{F^{(3)}_m}\!\left(\left\lfloor \frac{m^2}{16} \right\rfloor\right) \;>\; \frac{N_4^2}{50} \qquad \left(\text{rank } \ge \left\lfloor \frac{\log_2^2 N_4}{40.2} \right\rfloor,\;\; \text{error } 2\%\right).$$
2. **Over $\mathbb{F}_2$ ($N_2 = 2 \cdot 3^m$, via Track 50 `T4`):** For EVERY integer $m \ge 24$, the explicit binary matrix $\Phi_2(F^{(3)}_m) \in \mathbb{F}_2^{N_2 \times N_2}$ satisfies
   $$\mathcal{R}^{\mathbb{F}_2}_{\Phi_2(F^{(3)}_m)}\!\left(\left\lfloor \frac{m^2}{16} \right\rfloor\right) \;>\; \frac{N_2^2}{100} \qquad \left(\text{rank } \ge \left\lfloor \frac{\log_2^2 N_2}{42} \right\rfloor,\;\; \text{error } 1\%\right),$$
   unconditionally certifying `RangeAvoidanceDeepFloor.IsRigidMatrix (2 * 3 ^ m) (m ^ 2 / 16) ((2 * 3 ^ m) ^ 2 / 100) (regLiftF4 (dftF3F4 m))` and deterministically avoiding every `ExactRigidityGen` in this super-logarithmic constant-fraction regime!
3. **High-Error Regime (5% over $\mathbb{F}_2$):** For EVERY integer $m \ge 48$,
   $$\mathcal{R}^{\mathbb{F}_4}_{F^{(3)}_m}\!\left(\left\lfloor \frac{m^2}{30} \right\rfloor\right) \;>\; \frac{N_4^2}{10} \qquad \Longrightarrow \qquad \mathcal{R}^{\mathbb{F}_2}_{\Phi_2(F^{(3)}_m)}\!\left(\left\lfloor \frac{m^2}{30} \right\rfloor\right) \;>\; \frac{N_2^2}{20}.$$
4. **All-Integer $N$ Extension (Zero Padding):** For EVERY integer $N \ge 2 \cdot 3^{24}$, letting $m := \lfloor \log_3(N / 2) \rfloor \ge 24$ ($N_0 := 2 \cdot 3^m \in (N/3, N]$), embedding $\Phi_2(F^{(3)}_m)$ into the top-left $N_0 \times N_0$ block of $M_N \in \mathbb{F}_2^{N \times N}$ yields
   $$\mathcal{R}^{\mathbb{F}_2}_{M_N}\!\left(\left\lfloor \frac{m^2}{16} \right\rfloor\right) \;>\; \frac{N_0^2}{100} \;>\; \frac{N^2}{900}.$$

*Proof (Pure `ℚ`/`ℕ` Final Contradiction — ZERO `log`, ZERO `exp`, ZERO `ℝ`!).*
Assume for contradiction that $L \in \mathbb{F}_4^{G \times G}$ has $\mathrm{rank}_{\mathbb{F}_4}(L) \le r := \lfloor m^2 / 16 \rfloor$ and differs from $F^{(3)}_m$ in at most $N_4^2 / 50$ entries ($\delta \le 1/50$). Set $q := \lfloor m / 8 \rfloor \ge 3$, $k := 2q$, $g := m - 2k$, $s := 2g$.
Combining Lemmas 1.2, 1.3b, and Proposition 1.6 with $M = 4^r$:
$$\left(\frac{9}{10}\right)^{4g} \left(\frac{73}{75}\right)^{4gk} \;<\; \left|\mathbb{E}_{\alpha \in \Omega}\langle q_\alpha, p_\alpha \rangle_G\right|^{4g} \;\le\; 4^r \cdot 3 \cdot 3^{-gk}.$$
Rearranging positive rationals:
$$\left(3 \cdot \left(\frac{73}{75}\right)^4\right)^{gk} \;<\; 3 \cdot 4^r \cdot \left(\frac{10}{9}\right)^{4g}.$$
Raise both sides to the $3$rd power and apply three 1-line `norm_num` bounds:
- $\bigl(3 \cdot (73/75)^4\bigr)^3 = \frac{27 \cdot 73^{12}}{75^{12}} > 16 = 2^4$ (numerically $19.521 > 16$), so LHS$^3 > 2^{4gk}$.
- $3^3 = 27 < 32 = 2^5$ and $(10/9)^4 = \frac{10000}{6561} < 2$, so RHS$^3 < 2^5 \cdot 2^{6r} \cdot 2^{3g} = 2^{6r + 3g + 5}$.
Hence $2^{4gk} < 2^{6r + 3g + 5} \implies 4gk < 6r + 3g + 5$.
Write $m = 8q + t$ ($q \ge 3, 0 \le t \le 7$), so $k = 2q$, $g = 4q + t$, and $16r \le (8q + t)^2$:
$$16(4gk - 6r - 3g - 5) \;\ge\; 128 q^2 + 32 q t - 192 q - 48 t - 6 t^2 - 80 \;=\; (128 q^2 - 192 q - 80) + (32 q - 48) t - 6 t^2.$$
For $q \ge 3$ and $0 \le t \le 7$: $128 q^2 - 192 q - 80 \ge 496$ and $(32 q - 48) t - 6 t^2 \ge 48 t - 6 t^2 = 6 t (8 - t) \ge 0$, contradiction! This proves (1).

For (2), suppose $\Phi_2(F^{(3)}_m) = L_2 + S_2$ over $\mathbb{F}_2$ with $\mathrm{rank}_{\mathbb{F}_2}(L_2) \le r$ and $\mathrm{sparsity}_{\mathbb{F}_2}(S_2) \le N_2^2 / 100 = N_4^2 / 25$. By Track 50's Theorem `T4` ($k = 2$), $2 \cdot \mathcal{R}^{\mathbb{F}_4}_{F^{(3)}_m}(r) \le \mathrm{sparsity}_{\mathbb{F}_2}(S_2) \le N_4^2 / 25$, giving $\mathcal{R}^{\mathbb{F}_4}_{F^{(3)}_m}(r) \le N_4^2 / 50$, contradicting (1)!
For (3) ($\delta \le 1/10$, $r = \lfloor m^2/30 \rfloor$, $m \ge 48$): raise to the $4$th power using $(3 \cdot (13/15)^4)^4 > 8 = 2^3$, $3^4 = 81 < 128 = 2^7$, and $(10/9)^4 < 2$, yielding $3gk < 8r + 4g + 7$, which is contradicted for all $m \ge 48$ (`probe_track52.py` Probe 1).
For (4), any rank-$\le r$ matrix on $N \times N$ restricts to a rank-$\le r$ matrix on the top-left $N_0 \times N_0$ submatrix. $\square$

---

### 1.7 General Mersenne-Prime Family (`T52.A7`) & Trace-Collapse Negative Control (`N52.A1`)

- **Proposition 1.8 (`T52.A7` — Mersenne-Prime Gauss-Sum Weight Identity `[PROVED / VERIFIED IN PYTHON]`):**
  Whenever $q = 2^d$ and $p = 2^d - 1$ is prime ($d = 2, p = 3$; $d = 3, p = 7$; $d = 5, p = 31$; $\dots$), $\mathbb{F}_q^\times = \langle \omega \rangle$ has order $p$, and $\psi(z) := (-1)^{\mathrm{Tr}_{\mathbb{F}_q/\mathbb{F}_2}(z)}$ takes $+1$ on $2^{d-1} - 1$ units and $-1$ on $2^{d-1}$ units. The $p$-point DFT of $v \mapsto \psi(\omega^v)$ has $c_0 = -1/p$ ($|c_0|^2 = 1/p^2$) and for every $u \in \mathbb{F}_p^\times$, $c_u = \frac{1}{p} G(\psi, \chi_u^{-1})$ is a normalized Gauss sum with exact squared magnitude $|c_u|^2 = q / p^2 = (p + 1) / p^2$ (verified in `probe_track52.py`: $4/9$ at $q = 4, p = 3$ and $8/49$ at $q = 8, p = 7$). Thus the entire proof transfers to every Mersenne prime $(2^d, 2^d - 1)$, with $(4, 3)$ being uniquely optimal for both `T4` $\mathbb{F}_2$-density loss ($d = 2$) and pure quadratic `EisensteinQ` algebra.
- **Negative Control `N52.A1` (`[FALSIFIED — COUNTEREXAMPLE]` — Non-Primitive Subfield Trace Collapse at $\mathbb{F}_{16}, p = 3$):**
  Attempting to run the construction on $F^{(3)}_m$ over $\mathbb{F}_{16}$ ($p = 3 \mid 15$, $d = 4$) **FAILS COMPLETELY**: because $\mathrm{Tr}_{\mathbb{F}_{16}/\mathbb{F}_4}(x) = x + x^4 = 0$ identically on $\mathbb{F}_4 = \{0, 1, \omega, \omega^2\} \subset \mathbb{F}_{16}$, we have $\mathrm{Tr}_{\mathbb{F}_{16}/\mathbb{F}_2}(\omega^v) \equiv 0$, so at $\varepsilon = 1$, $\psi(\varepsilon \omega^v) \equiv +1$ is constant and $\max_u |c_u|^2 = 1.0$, destroying Lemma 4!

---

## Part II — Front B (`Track 48 WL48.1`): Falsification of Indicator Span, Square-Free Determinantal Vanishing, Unconditional `k = m - 2` Proof, & Affine Rank-Avoiding Subspaces

Recall Track 48's definition (`1 <= m <= n`, `0 <= k < m`):
$$D_{\min}(m, n, k) := \min\bigl\{\deg(g) : g : \mathbb{F}_2^{m \times n} \to \mathbb{F}_2,\; g \not\equiv 0,\; \mathrm{supp}(g) \subseteq \{\operatorname{rank}(A) \le k\}\bigr\}.$$
Track 48 proved $D_{\min}(m, n, k) = n(m - k)$ for $k \in \{0, 1, m - 1\}$ and rectangular lifting ($n > m$), upgrading variety-cut `MM_n` non-erasure to the exact sharp $n^2 - \sum d_i$ for $n \le 3$, and left $2 \le k \le n - 2$ open as `WL48.1`.

---

### 2.1 Falsification of Naive Row+Col Subspace Indicator Span (`N52.B1`) `[FALSIFIED — COUNTEREXAMPLE]`

Track 48 observed that at $(4, 4, 2)$, the space $\mathcal{N}(m, n, k) := \{g : \deg(g) \le n(m - k),\; \mathrm{supp}(g) \subseteq \{\operatorname{rank} \le k\}\}$ has dimension $70 = 35 + 35$, motivating the hypothesis that $\mathcal{N}(n, n, k)$ is spanned by the $\binom{n}{k}_2$ row-space indicators $\mathbf{1}[\operatorname{rowspan}(A) \subseteq W]$ and $\binom{n}{k}_2$ column-space indicators $\mathbf{1}[\operatorname{colspan}(A) \subseteq V]$.

**Theorem 2.1 (`N52.B1` — Exact 1-Dimensional Span Deficit at $k \ge 2$).**
*For every $n \ge 2$ and $1 \le k \le n - 1$, the $2\binom{n}{k}_2$ row-space and column-space indicators always satisfy the nontrivial linear relation*
$$\sum_{\dim W = k} \mathbf{1}[\operatorname{rowspan}(A) \subseteq W] \;=\; \mathbf{1}[\operatorname{rank}(A) \le k] \;=\; \sum_{\dim V = k} \mathbf{1}[\operatorname{colspan}(A) \subseteq V] \pmod 2,$$
*so their span has dimension at most $2\binom{n}{k}_2 - 1$. In `probe_track52.py` Probe 2:*
- *At $(3, 3, 1)$: $\dim(\mathrm{row} + \mathrm{col}) = 13 = \dim \mathcal{N}(3, 3, 1)$ (exact span at $k = 1$; similarly $29 = 29$ at $(4, 4, 1)$).*
- *At $(3, 3, 2)$: $\dim(\mathrm{row} + \mathrm{col}) = \mathbf{13} < \mathbf{14} = \dim \mathcal{N}(3, 3, 2)$!*
- *At $(4, 4, 2)$: $\dim(\mathrm{row} + \mathrm{col}) = \mathbf{69} < \mathbf{70} = \dim \mathcal{N}(4, 4, 2)$!*
- *Moreover, exhaustive weight enumeration over all $2^{14} - 1$ nonzero elements of $\mathcal{N}(3, 3, 2)$ finds **exactly $14$** elements of weight $64 = 2^{9 - 3}$ (namely the $7$ row-space and $7$ column-space linear subspaces), proving that the unique 1-dimensional extra coset $\mathcal{N}(3, 3, 2) / (\mathrm{row} + \mathrm{col})$ contains **NO** codimension-3 affine-subspace indicator whatsoever (its sparsest ANF representative has 39 terms and support size $172 = 344 / 2$).*

---

### 2.2 The Homogeneous Square-Free Determinantal Vanishing Reduction (`T52.B1`–`T52.B4`) `[PROVED / VERIFIED IN PYTHON]`

For any commutative ring $R$ (in particular $R = \mathbb{Z}$ or $R = \mathbb{F}_2$), let
$$\mathcal{R}_R(m, n) := R[X_{ij} : i \in \mathrm{Fin}\, m,\; j \in \mathrm{Fin}\, n] / \langle X_{ij}^2 = 0 \rangle$$
be the graded **square-free polynomial ring** (monomial basis $\{X^E : E \subseteq [m] \times [n]\}$ with $X^A \cdot X^B = X^{A \cup B}$ if $A \cap B = \emptyset$ and $0$ otherwise), and let $I_{k+1}^{\mathrm{sf}}(m, n) \trianglelefteq \mathcal{R}_R(m, n)$ be the homogeneous ideal generated by all $(k + 1) \times (k + 1)$ minors $\det(X_{I, J})$.

**Theorem 2.2 (`squareFree_minor_ideal_implies_Dmin` — `T52.B1`, 3-Line Master Reduction!).**
*Let $1 \le k < m \le n$. If $(I_{k+1}^{\mathrm{sf}}(m, n))_{kn+1} = \mathcal{R}_{\mathbb{F}_2}(m, n)_{kn+1}$ (i.e., every square-free monomial $X^E$ of degree $k n + 1$ lies in $I_{k+1}^{\mathrm{sf}}(m, n)$ over $\mathbb{F}_2$), then $D_{\min}(m, n, k) = n(m - k)$!*

*Proof.* Suppose for contradiction that $g : \mathbb{F}_2^{m \times n} \to \mathbb{F}_2$ is nonzero, vanishes on $\{\operatorname{rank}(A) > k\}$, and has exact degree $D \le n(m - k) - 1$. Let $g_{\mathrm{top}} = \sum_{|F| = D} a_F X^F \in \mathcal{R}_{\mathbb{F}_2}(m, n)_D$ ($g_{\mathrm{top}} \ne 0$) be its top homogeneous ANF part.
1. For every $(k + 1) \times (k + 1)$ minor $\det(A_{I, J})$: whenever $\det(A_{I, J}) = 1$, we have $\operatorname{rank}(A) \ge k + 1 > k$, so $g(A) = 0$. Hence $\det(A_{I, J}) \cdot g(A) \equiv 0$ in the Boolean ring $\mathbb{F}_2[A_{ij}] / \langle A_{ij}^2 - A_{ij} \rangle$.
2. Multiplying a degree-$(k+1)$ monomial $A^\pi$ by a degree-$\le D$ monomial $A^F$ in the Boolean ring yields $A^{\pi \cup F}$ of degree $\le D + k + 1$, with equality **if and only if** $|F| = D$ and $\pi \cap F = \emptyset$. Therefore the homogeneous degree-$(D + k + 1)$ ANF part of $\det(A_{I, J}) \cdot g(A) \equiv 0$ is **identical** to the product $\det(X_{I, J}) \cdot g_{\mathrm{top}} = 0$ in $\mathcal{R}_{\mathbb{F}_2}(m, n)$!
3. Under the perfect complement pairing $\langle X^E, X^F \rangle := \mathbf{1}[E \sqcup F = [m] \times [n]]$ between $\mathcal{R}_{mn - D}$ and $\mathcal{R}_D$, the condition $\det(X_{I, J}) \cdot g_{\mathrm{top}} = 0$ says precisely that $\langle X^Q \cdot \det(X_{I, J}),\; g_{\mathrm{top}} \rangle = 0$ for every $|Q| = mn - D - (k + 1)$, i.e., $g_{\mathrm{top}} \perp (I_{k+1}^{\mathrm{sf}})_{mn - D}$.
4. Since $m n - D \ge m n - (n(m - k) - 1) = k n + 1$ and $I_{k+1}^{\mathrm{sf}}$ is an ideal, $(I_{k+1}^{\mathrm{sf}})_{kn + 1} = \mathcal{R}_{kn + 1} \implies (I_{k+1}^{\mathrm{sf}})_{mn - D} = \mathcal{R}_{mn - D}$, forcing $g_{\mathrm{top}} = 0$, contradiction! $\square$

**Notice the huge structural bonus:** Because $I_{k+1}^{\mathrm{sf}}$ is **multihomogeneous** in row degrees $\mathbf{r} = (r_1, \dots, r_m)$ and column degrees $\mathbf{c} = (c_1, \dots, c_n)$, proving $\mathcal{R}_{kn+1} \subseteq I_{k+1}^{\mathrm{sf}}$ decomposes completely into tiny finite multidegree blocks $(\mathbf{r}, \mathbf{c})$, and proving it over $\mathbb{Z}$ immediately implies it over EVERY field (including $\mathbb{F}_2$)!

**Theorem 2.3 (Elementary Over-`ℤ` Boundary & Lifting Theorems `T52.B2`–`T52.B4`).**
*Over ANY commutative ring $R$ (in particular $\mathbb{Z}$ and $\mathbb{F}_2$):*
1. **2-Line Rectangular Lifting (`T52.B2`):** If $1 \le k < m < n$ and $(I_{k+1}^{\mathrm{sf}}(m, n - 1))_{k(n-1)+1} = \mathcal{R}(m, n - 1)_{k(n-1)+1}$, then $(I_{k+1}^{\mathrm{sf}}(m, n))_{kn+1} = \mathcal{R}(m, n)_{kn+1}$.
   *Proof:* Let $|E| = k n + 1$. Since $n \ge 2$, $\sum_{j=1}^n c_j = k n + 1 < (k + 1) n$, so some column $j^*$ has $c_{j^*} \le k$. Deleting column $j^*$ leaves $E'$ in $m \times (n - 1)$ with $|E'| \ge k(n - 1) + 1$, so $X^{E'} \in I_{k+1}^{\mathrm{sf}}(m, n - 1)$, and multiplying by column $j^*$ puts $X^E \in I_{k+1}^{\mathrm{sf}}(m, n)$. $\square$
2. **5-Line Depth-1 Proof of $k = m - 1$ (`T52.B3`, ALL $1 \le m \le n$):** By `T52.B2`, assume $m = n$. Let $|E| = n(n - 1) + 1$, so the zero set $Z = ([n]\times[n]) \setminus E$ has $|Z| = n - 1$. By induction on $n$, we permute rows and columns so all zeros lie strictly above the diagonal: since $|Z| < n$, pick a row with $0$ zeros (place it last, row $n$); if $|Z| > 0$, pick a column with $\ge 1$ zero (place it last, col $n$); deleting row $n$ and col $n$ leaves an $(n - 1) \times (n - 1)$ matrix with $\le n - 2$ zeros. Once all zeros lie strictly above the diagonal, every off-diagonal permutation $\pi \ne \mathrm{id}$ hits at least one entry strictly below the diagonal (which lies in $E \setminus \mathrm{diag}$!), so $X^{E \setminus \mathrm{diag}} \cdot \det(X) = \pm X^E$ in $\mathcal{R}_R(n, n)$ in **1 step**! $\square$
3. **5-Line Depth-2 Proof of $k = 1$ (`T52.B4`, ALL $2 \le m \le n$):** By `T52.B2`, assume $m = n$. Let $|E| = n + 1$.
   - *Depth-1 (L-shape):* If $E$ contains a path of length 3 — three entries $(i_1, j_1), (i_1, j_2), (i_2, j_2)$ ($i_1 \ne i_2, j_1 \ne j_2$) — then $X_{i_1 j_2} \det(X_{\{i_1, i_2\}, \{j_1, j_2\}}) = \pm X_{i_1 j_1} X_{i_1 j_2} X_{i_2 j_2}$ (since $X_{i_1 j_2}^2 = 0$), so $X^E \in I_2^{\mathrm{sf}}$ in 1 step!
   - *Depth-2 (No L-shape):* Every connected component of the bipartite graph $E$ is a star. Since $|E| = n + 1 > n$, some row $i_1$ has $\ge 2$ edges $(i_1, j_1), (i_1, j_2)$ and some column $j_3$ has $\ge 2$ edges $(i_2, j_3), (i_3, j_3)$ (with $i_1, i_2, i_3$ distinct and $j_1, j_2, j_3$ distinct since no L-shape exists!). Replacing $X_{i_1 j_2} X_{i_2 j_3} \equiv \pm X_{i_1 j_3} X_{i_2 j_2} \pmod{I_2^{\mathrm{sf}}}$ produces the L-shape $(i_1, j_1), (i_1, j_3), (i_3, j_3)$, killing $X^E$ at Depth 2! $\square$

---

### 2.3 Headline Front B Breakthrough: Unconditional `k = m - 2` Proof Over `ℤ` & `𝔽₂` (`T52.B5`) + Exhaustive `n ≤ 5` Sharp `MM_n` Non-Erasure `[PROVED / VERIFIED IN PYTHON]`

First, we establish two general identities in $\mathcal{R}_R(n, n) = R[X_{ij}] / \langle X_{ij}^2 = 0 \rangle$ over **any** commutative ring $R$:

**Lemma 2.4a (`RowMinorReduction` — `(RMR)`, ALL $1 \le k < n$).**
*For any row $i_0 \in [n]$ and column subset $S_0 \subseteq [n]$ with $|S_0| \ge k + 1$:*
$$X_{i_0, S_0} \cdot I_k^{\mathrm{sf}}\!\bigl(([n] \setminus \{i_0\}) \times S_0\bigr) \;\subseteq\; I_{k + 1}^{\mathrm{sf}}(n, n).$$

*Proof.* For any $I' \subseteq [n] \setminus \{i_0\}$ and $J' \subseteq S_0$ with $|I'| = |J'| = k$, since $|S_0| > |J'|$, pick $j \in S_0 \setminus J'$. Expanding $\det(X_{I' \cup \{i_0\},\; J' \cup \{j\}})$ along row $i_0$ and multiplying by $X_{i_0, S_0 \setminus \{j\}}$ kills every $c \in J'$ via $X_{i_0, c}^2 = 0$, leaving $\pm X_{i_0, S_0} \cdot \det(X_{I', J'}) \in I_{k+1}^{\mathrm{sf}}(n, n)$. $\square$

**Lemma 2.4b (`TwoTermSwap` — `(TTS)`, ALL $1 \le k \le n - 2$).**
*Fix $i_0 \in [n]$ and distinct columns $j_0 \ne j^* \in [n]$; set $J_0 := [n] \setminus \{j_0, j^*\}$. For ANY $I' \subseteq [n] \setminus \{i_0\}$ of size $k$ and ANY $J'_0 \subseteq J_0$ of size $k - 1$:*
$$X_{i_0, [n] \setminus \{j_0\}} \cdot \det\!\bigl(X_{I',\; J'_0 \cup \{j_0\}}\bigr) \;\equiv\; \pm X_{i_0, [n] \setminus \{j^*\}} \cdot \det\!\bigl(X_{I',\; J'_0 \cup \{j^*\}}\bigr) \pmod{I_{k + 1}^{\mathrm{sf}}(n, n)}.$$

*Proof.* Set $J := J'_0 \cup \{j_0, j^*\}$ ($|J| = k + 1$). Expand $\det(X_{I' \cup \{i_0\},\; J})$ along row $i_0$ and multiply by $X_{i_0, J_0}$ in $\mathcal{R}_R(n, n)$. Every $c \in J'_0 \subseteq J_0$ is annihilated by $X_{i_0, c}^2 = 0$; the only two surviving columns in row $i_0$ are $c = j^*$ (giving $X_{i_0, J_0 \cup \{j^*\}} = X_{i_0, [n] \setminus \{j_0\}}$ times $\det(X_{I', J'_0 \cup \{j_0\}})$) and $c = j_0$ (giving $X_{i_0, J_0 \cup \{j_0\}} = X_{i_0, [n] \setminus \{j^*\}}$ times $\det(X_{I', J'_0 \cup \{j^*\}})$). $\square$

**Theorem 2.5 (`zrow_le_1_elimination` & `squareFree_det_k_eq_m_minus_2` — `T52.B5`).**
1. *(Universal $z_{\mathrm{row}} \le 1$ Elimination, ALL $1 \le k \le n - 2$):* Set $s := n - k \ge 2$. Assume `SquareFreeDetVanishing` holds for $(n - 1, n - 1, k - 1)$ (hence also for $(n - 1, n, k - 1)$ by `T52.B2`). Then **every** $E \subseteq [n] \times [n]$ with $|E| = k n + 1$ ($|Z| = n s - 1$ zeros) that has at least one row $i_0$ with $z_{\mathrm{row}}(i_0) \le 1$ (or by transpose, one column with $z_{\mathrm{col}}(j_0) \le 1$) satisfies $X^E \in I_{k+1}^{\mathrm{sf}}(n, n)$ over $R$!
2. *(Unconditional All-$(m, n)$ Proof of the Entire Infinite Family $k = m - 2$):* For **ALL** $2 \le m \le n$:
   $$\bigl(I_{m - 1}^{\mathrm{sf}}(m, n)\bigr)_{(m - 2) n + 1} \;=\; \mathcal{R}_R(m, n)_{(m - 2) n + 1}, \qquad \text{and hence} \qquad D_{\min}(m, n, m - 2) \;=\; 2 n!$$
3. *(Immediate Upgrade to Track 48's `MM_n` Nonlinear Variety-Cut Non-Erasure `T48.9`):*
   - For **`n = 4`** (purely algebraically, zero case exhaustion!): every $k \in \{0, 1, 2, 3, 4\}$ is now unconditionally proved ($k = 2 = 4 - 2$ via Theorem 2.5(2)!), proving **$D_{\min}(\{A B = 0\} \subset \mathbb{F}_2^{4 \times 4} \times \mathbb{F}_2^{4 \times 4}) = 16$** and **$\dim_{\mathbb{F}_2}\operatorname{span}\{1, (AB)_{ij}|_V\} - 1 \ge 16 - \sum \deg(q_i)$**!
   - For **`n = 5`**: $k \in \{0, 1, 3, 4, 5\}$ follow purely algebraically from `T52.B3`–`T52.B5`, and the sole remaining case $(5, 5, 2)$ is **100% exhaustively verified over $\mathbb{Z}$** in `probe_track52.py` Probe 3 (all 87 sorted multidegree blocks killed by pure unit propagation at depth $\le 3$!), establishing sharp **$25 - \sum \deg(q_i)$** non-erasure for `MM_5` as well!

*Proof of (1) & (2).*
For (1), fix $E \subseteq [n] \times [n]$ with $|Z| = n s - 1$ ($s = n - k \ge 2$) and a row $i_0$ with $z_{\mathrm{row}}(i_0) \le 1$.
- **Case 1 ($z_{\mathrm{row}}(i_0) = 0$):** Row $i_0$ is full ($S_0 = [n]$). The remaining $(n - 1) \times n$ matrix $E'$ has $|Z(E')| = n s - 1$, i.e. $|E'| = (k - 1) n + 1$. By assumption on $(n - 1, n, k - 1)$, $X^{E'} \in I_k^{\mathrm{sf}}(([n] \setminus \{i_0\}) \times [n])$, so `(RMR)` gives $X^E = X_{i_0, [n]} X^{E'} \in I_{k+1}^{\mathrm{sf}}(n, n)$.
- **Case 2 ($z_{\mathrm{row}}(i_0) = 1$, unique zero $(i_0, j_0)$, AND $z_{\mathrm{col}}(j_0) \ge s$):** Deleting row $i_0$ and column $j_0$ removes exactly $z_{\mathrm{col}}(j_0)$ zeros, leaving an $(n - 1) \times (n - 1)$ matrix $E'_{\mathrm{in}}$ with $|Z(E'_{\mathrm{in}})| = (n s - 1) - z_{\mathrm{col}}(j_0) \le (n - 1) s - 1$. By assumption on $(n - 1, n - 1, k - 1)$, $X^{E'_{\mathrm{in}}} \in I_k^{\mathrm{sf}}(([n] \setminus \{i_0\}) \times ([n] \setminus \{j_0\}))$, so multiplying by $X_{i_0, [n] \setminus \{j_0\}} X^{E \cap (([n] \setminus \{i_0\}) \times \{j_0\})}$ and applying `(RMR)` gives $X^E \in I_{k+1}^{\mathrm{sf}}(n, n)$.
- **Case 3 ($z_{\mathrm{row}}(i_0) = 1$, unique zero $(i_0, j_0)$, AND $z_{\mathrm{col}}(j_0) \le s - 1$):**
  Since $\sum_{j \ne j_0} z_{\mathrm{col}}(j) = (n s - 1) - z_{\mathrm{col}}(j_0) \ge (n - 1) s$, by pigeonhole pick a column $j^* \ne j_0$ with $z_{\mathrm{col}}(j^*) \ge s$. Since $(i_0, j^*) \in E$, all $z_{\mathrm{col}}(j^*)$ zeros of column $j^*$ lie in rows $[n] \setminus \{i_0\}$. Write $X^E = X_{i_0, [n] \setminus \{j_0\}} \cdot X^{C^*} \cdot X^{E''}$, where $C^* := E \cap (([n] \setminus \{i_0\}) \times \{j^*\})$ and $E'' := E \cap (([n] \setminus \{i_0\}) \times ([n] \setminus \{j^*\}))$.
  In rows $[n] \setminus \{i_0\}$ there are $n s - 2$ zeros total, so
  $$|Z(E'')| = (n s - 2) - z_{\mathrm{col}}(j^*) \le (n - 1) s - 2 < (n - 1) s - 1.$$
  By assumption on $(n - 1, n - 1, k - 1)$, write $X^{E''} = \sum_\alpha c_\alpha X^{Q_\alpha} \det(X_{I'_\alpha, J''_\alpha})$ as a homogeneous combination of $k \times k$ minors in $([n] \setminus \{i_0\}) \times ([n] \setminus \{j^*\})$, with $|Q_\alpha| = |E''| - k$. Multiply each summand by $X_{i_0, [n] \setminus \{j_0\}} X^{C^*}$:
  - If $j_0 \notin J''_\alpha$, then $J''_\alpha \subseteq [n] \setminus \{j_0\}$, so `(RMR)` immediately puts $X_{i_0, [n] \setminus \{j_0\}} \det(X_{I'_\alpha, J''_\alpha}) \in I_{k+1}^{\mathrm{sf}}(n, n)$.
  - If $j_0 \in J''_\alpha$, write $J''_\alpha = J'_0 \cup \{j_0\}$ with $J'_0 \subseteq J_0 := [n] \setminus \{j_0, j^*\}$, $|J'_0| = k - 1$. By `(TTS)`, modulo $I_{k+1}^{\mathrm{sf}}(n, n)$:
    $$X_{i_0, [n] \setminus \{j_0\}} X^{C^*} X^{Q_\alpha} \det(X_{I'_\alpha, J''_\alpha}) \;\equiv\; \pm X_{i_0, [n] \setminus \{j^*\}} X^{C^*} X^{Q_\alpha} \det\!\bigl(X_{I'_\alpha,\; J'_0 \cup \{j^*\}}\bigr).$$
    Expanding $\det(X_{I'_\alpha, J'_0 \cup \{j^*\}})$, every surviving bijection $\pi$ contributes $1$ entry in column $j^*$ and $k - 1$ entries $\pi_{\mathrm{in}}$ inside $([n] \setminus \{i_0\}) \times ([n] \setminus \{j^*\})$. Thus $F := Q_\alpha \cup \pi_{\mathrm{in}}$ has size $|F| = |Q_\alpha| + (k - 1) = |E''| - 1$, hence number of zeros inside $([n] \setminus \{i_0\}) \times ([n] \setminus \{j^*\})$ equal to:
    $$|Z(F)| = |Z(E'')| + 1 = (n s - 1) - z_{\mathrm{col}}(j^*) \;\le\; (n - 1) s - 1.$$
    By assumption on $(n - 1, n - 1, k - 1)$, $X^F \in I_k^{\mathrm{sf}}(([n] \setminus \{i_0\}) \times ([n] \setminus \{j^*\}))$; multiplying by $X_{i_0, [n] \setminus \{j^*\}}$ and applying `(RMR)` puts every RHS term into $I_{k+1}^{\mathrm{sf}}(n, n)$!

For (2), induct on $m \ge 2$ (using `T52.B2` to pass from $m = n$ to all $n \ge m$):
- Base $m = 2, k = 0$: $|E| \ge 1 \implies X^E \in I_1^{\mathrm{sf}}(2, n)$ trivially.
- Step $m - 1 \to m$ ($m = n \ge 3$, $s = 2$): Every $E \subseteq [n] \times [n]$ with $|Z| = 2 n - 1 < 2 n$ **automatically** has some row $i_0$ with $z_{\mathrm{row}}(i_0) \le 1$! Part (1) closes the induction immediately, and `T52.B1` yields $D_{\min}(m, n, m - 2) = 2 n$. $\square$

---

### 2.4 Direct Closed-Form Affine Rank-Avoiding Subspaces (`T52.B6`) `[PROVED / VERIFIED IN PYTHON]`

An independent, 5-line zero-duality route to $D_{\min}(m, n, k) = n(m - k)$ is to construct, for each $0 \le r < m \le n$, an explicit $n(m - r)$-dimensional affine subspace $H = A_0 + C \subseteq \mathbb{F}_2^{m \times n}$ such that $\operatorname{rank}(A_0) = r$ and $\operatorname{rank}(A) \ge r + 1$ for every $A \in H \setminus \{A_0\}$. (Indeed, picking $A_0 \in \mathrm{supp}(g)$ of maximum rank $r \le k$ and restricting $g$ to $H$ makes $g|_H = \delta_{A_0}$ on $\mathbb{F}_2^{n(m-r)}$, forcing $\deg(g) \ge n(m - r) \ge n(m - k)$ immediately!)

**Theorem 2.6 (`explicit_affine_rank_avoiding_families` — `T52.B6`).**
1. **Closed-form $r = m - 1$ (ALL $1 \le m \le n$, 3-Line First-One Selector Proof!):**
   Parametrize $H \subseteq \mathbb{F}_2^{m \times m}$ by $(w_1, \dots, w_{m-1}, x) \in \mathbb{F}_2^m$ (and extend $n > m$ by zero columns):
   $$D_m(w_1, \dots, w_{m-1}, x) := \begin{pmatrix}
   1 & w_2 & w_3 & \cdots & w_{m-1} & x + w_1 \\
   0 & 1 & w_3 & \cdots & w_{m-1} & x + w_2 \\
   0 & 0 & 1 & \cdots & w_{m-1} & x + w_3 \\
   \vdots & & & \ddots & \vdots & \vdots \\
   0 & 0 & 0 & \cdots & 1 & x + w_{m-1} \\
   w_1 & w_2 & w_3 & \cdots & w_{m-1} & x
   \end{pmatrix}.$$
   *Proof:* At $(w, x) = 0$, $D_m(0) = \operatorname{diag}(I_{m-1}, 0)$ has rank $m - 1$. If $w = 0, x = 1$, $D_m = I_m$ (rank $m$). If $w \ne 0$, let $a^* := \min\{a : w_a = 1\}$; adding row $a^*$ to row $m$ annihilates every column of row $m$ EXCEPT column $m$, which becomes $x + (x + w_{a^*}) = 1$, producing an upper-triangular matrix with all $1$'s on the diagonal (rank $m$)! *(Gives a 4-line direct proof of $D_{\min}(m, n, m - 1) = n$!)* $\square$
2. **Closed-form $r = 1$ (ALL $2 \le m \le n$, 2-Line Diagonal-OR Proof!):**
   Set $s := m - 1 \le n - 1$, and parametrize $M(z, X) \in \mathbb{F}_2^{m \times n}$ by $z \in \mathbb{F}_2^s$ and $X \in \mathbb{F}_2^{s \times (n - 1)}$ (dimension $s n = n(m - 1)$):
   - Row $0$: $(1,\; X_{1,1} + z_1,\; X_{2,2} + z_2,\; \dots,\; X_{s,s} + z_s,\; 0, \dots, 0)$,
   - Rows $1 \dots s$: $(z \mid X)$.
   *Proof:* Eliminating column $0$ with row $0$ produces Schur complement $S(z, X)$ with diagonal entries $S_{i, i} = X_{i, i} + z_i(X_{i, i} + z_i) = X_{i, i} \lor z_i$ ($1 \le i \le s$). If $z \ne 0$, some $z_i = 1 \implies S_{i, i} = 1 \implies \operatorname{rank}(M) \ge 2$; if $z = 0$ and $X \ne 0$, $S = X \ne 0 \implies \operatorname{rank}(M) \ge 2$; at $(0, 0)$, $\operatorname{rank}(M) = 1$! *(Gives a 3-line direct proof of $D_{\min}(m, n, 1) = n(m - 1)$!)* $\square$
3. **Explicit Verified Interior UT Witnesses:** `probe_track52.py` Probe 4 exhaustively verifies explicit upper-triangular affine rank-avoiding subspaces for $(4, 4, 2)$ ($\dim 8$, all $255$ shifts have $\operatorname{rank} \ge 3$), $(4, 5, 2)$ ($\dim 10$, all $1023$ shifts have $\operatorname{rank} \ge 3$), and $(5, 5, 3)$ ($\dim 10$, all $1023$ shifts have $\operatorname{rank} \ge 4$).
4. **Structural Degree-Slack Diagnosis (Chevalley–Warning):** Fixing top-left $U = I_r$ makes every Schur complement entry $S_{ij} = X_{ij} + (WY)_{ij}$ quadratic, so Chevalley–Warning forbids zero-free shifts whenever $2 s(n - r) < s n \iff n < 2 r$. Allowing upper-triangular top-left $U$ (with $1$'s on the diagonal) raises Schur-complement degree to $r + 1$, giving total degree sum $s(r + 1)(n - r) = s n + s r(n - r - 1) \ge s n$ across ALL $0 \le r < m \le n$!

---

### 2.5 Exact Atomic Open Wish Lemmas (`WL52.1` & `WL52.2`)

1. **`[OPEN WISH LEMMA WL52.1]` (Balanced Square-Free Minor Ideal Vanishing for $n \ge 5$, $2 \le k \le n - 3$):**
   > *Prove that in $\mathcal{R}_{\mathbb{F}_2}(n, n) = \mathbb{F}_2[X_{ij}] / \langle X_{ij}^2 = 0 \rangle$ (or over $\mathbb{Z}$), for every $n \ge 5$ and $2 \le k \le n - 3$, every square-free monomial $X^E$ with $|E| = k n + 1$ whose every row and column has at least $2$ zeros ($z_{\mathrm{row}}(i) \ge 2$ and $z_{\mathrm{col}}(j) \ge 2$ for all $i, j$) lies in $I_{k+1}^{\mathrm{sf}}(n, n)$.*
   - **Empirical Evidence (`probe_track52.py` Probe 3):** **100% verified over $\mathbb{Z}$** at $(5, 5, 2)$ (all 87 sorted multidegree blocks killed by **pure unit propagation** at depth $\le 3$!) and sampled $(6, 6, 2)$ (depth $2$). In every case tested ($2 \le n \le 5$, all $k$), maximum unit-propagation depth is $\le \min(n - k, \dots)$ with **zero** linear combinations required — suggesting a universal half-graph ($H_{k+1}$) / unit-propagation potential proof!
   - **Exact Obstruction Isolated:** Theorem 2.5(1) kills every monomial with $\min_i z_{\mathrm{row}}(i) \le 1$ or $\min_j z_{\mathrm{col}}(j) \le 1$ for ALL $(n, k)$ with zero degree loss. When $\min z_{\mathrm{row}} = t \ge 2$, deleting row $i_0$ and its $t$ zero columns drops columns by $t$ while dropping rows by $1$, incurring a $(k - 1)(t - 1)$ degree shortfall against the single-row induction hypothesis.
   - **Payoff:** Closing `WL52.1` immediately closes Track 48 `WL48.1` for ALL $(m, n, k)$ via `T52.B1` + `T52.B2` + `T52.B5`, upgrading Track 48's unconditional `MM_n` nonlinear variety-cut output-dimension non-erasure from $\lceil 3 n^2 / 4 \rceil - \sum d_i$ to the exact pointwise-sharp **$n^2 - \sum d_i$** for EVERY $n \ge 1$!

2. **`[OPEN WISH LEMMA WL52.2]` (Universal Closed-Form `AffineRankAvoid(n, n, r)` for $2 \le r \le n - 2$):**
   > *Give a closed-form algebraic family of $n(n - r)$-dimensional upper-triangular affine subspaces $H \subseteq \mathbb{F}_2^{n \times n}$ with $H \cap \{\operatorname{rank} \le r\} = \{A_0\}$ ($\operatorname{rank}(A_0) = r$) for all $n \ge 4$ and $2 \le r \le n - 2$.*
   - Proved in closed form for $r \in \{0, 1, n - 1\}$ (`T52.B6`) and explicitly witnessed at $(4, 4, 2)$, $(4, 5, 2)$, $(5, 5, 3)$; closing `WL52.2` would give an alternative 5-line direct proof of `WL48.1` over $\mathbb{F}_2$ without even square-free ideals or Reed–Muller duality.
