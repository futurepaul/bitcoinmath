# Forensic Mathematical Analysis of the October 2026 Li–Li Counterexamples & Amplification Ceilings (`Alien Hunter #10C`)

> **Verification Companion:** Every exact finite-field sparse RREF (`q = 2, 3, 4, 5, 7, 8, 9, 11`), exact `BH26` causal simulation (`157/157` basis vectors), exact primal–dual MCF sandwich, exact Koszul–Hilbert polynomial identity (`q` up to `998,001`), live `ZLL26` reversible CNOT compiler execution on HWZ(`h = 0, q = 5`), exact `log10` recursion trace of `ZLL26` (`h = 3, u = 5^8`), addition-chain optimality ratios, `2×2` transvection bound, and complete exponent table is reproduced deterministically by [probe_alien10c.py](probe_alien10c.py) pinned to CPU Core 2 (`taskset -c 2 python3 -W error -B probe_alien10c.py`, `3.48s`, exit `0`, zero warnings, `0 / 11` unused top-level `def`/`class` symbols). Executive debrief is in [ALIEN_HUNT_10C.md](ALIEN_HUNT_10C.md).
>
> **Read-Only Sources Audited:**
> - **BH26:** M. Braverman & Z. He, *Refuting the Undirected Multiple-Unicast Conjecture* (`arXiv:2610.10108`, Oct 2026), unpacked at `/tmp/wall1_oct2026/braverman_he/`.
> - **ZLL26:** X. Zhang, B. Li, & Z. Li, *Network Coding Can Beat Routing in Undirected Multiple-Unicast Networks: A Formally Verified Counterexample to the Li–Li Conjecture* (`arXiv:2610.09367`, Oct 2026), unpacked at `/tmp/wall1_oct2026/zhang_li_li/`.

---

## 1. Probe 1A: Exact Forensic Audit of Braverman–He (`BH26`, `arXiv:2610.10108`)

### 1.1 Graph Architecture & The `1/6` Girth-6 Threshold
In `3-certificate.tex:51-102` and `4-causal.tex:57-76`, `BH26` starts with the point–line incidence graph $H$ of the Desarguesian projective plane $\mathrm{PG}(2, q)$ over $\mathbb{F}_q$ (with $q = 9$, $\mathbb{F}_9 = \mathbb{F}_3[\theta]/(\theta^2 + 1)$):
- Normalized projective triples $T \subset \mathbb{F}_q^3 \setminus \{0\}$ (first nonzero entry $= 1$): $|T| = q^2 + q + 1$ ($= 91$ for $q = 9$).
- Bipartite incidence graph $H$: point vertices $P_p$ ($p \in T$, labeled $0..90$) and line vertices $L_\ell$ ($\ell \in T$, labeled $91..181$), edge $\{P_p, L_\ell\} \iff p \cdot \ell = 0$.
- Vertex count $|V(H)| = 2(q^2 + q + 1) = 182$, uniform degree $q + 1 = 10$, edge count $|E(H)| = (q + 1)(q^2 + q + 1) = 910$.
- **Girth $6$:** Two distinct points determine a unique line, so $H$ has no $4$-cycles (`3-certificate.tex:100-101`).

Deleting any edge set $R \subset E(H)$ leaves physical graph $G = H \setminus R$ with $|E(G)| = |E(H)| - |R|$. For every demand $e = \{s_e, t_e\} \in B \subseteq R$, any connecting path in $G$ has odd length (bipartiteness), length $\ne 1$ ($e$ deleted), and length $\ne 3$ (else $e$ closes a $4$-cycle in $H$). Hence (`3-certificate.tex:372-380`, `4-causal.tex:155-158`):
$$\operatorname{dist}_G(s_e, t_e) \ge 5 \qquad (\forall e \in B).$$
With unit shared edge capacities and coding rate $R_{\mathrm{code}} \ge 1$ ($1$ symbol per physical edge per pipelined execution), any fractional multicommodity flow of common rate $r$ uses total edge load $\ge 5 |B| r \le |E(G)|$, giving
$$R_{\mathrm{flow}} \le \frac{|E(H)| - |R|}{5 |B|}.$$
For a coding advantage ($R_{\mathrm{flow}} < 1$), we require $|R| + 5 |B| > |E(H)|$. In the nondeterministic case $R = B$, this is the **exact `1/6` threshold**:
$$\frac{|B|}{|E(H)|} > \frac{1}{6} \qquad \left(\text{for } q = 9:\; |B| > \frac{910}{6} = 151.67 \implies |B| \ge 152\right).$$

### 1.2 Local Frobenius-Twisted Reed–Solomon Rules & Exact Dimension
At each vertex $z \in T$, let $u, w$ be the first two triples of $T \cap z^\perp$ and write each neighbor $y \in T \cap z^\perp$ uniquely as $y = \lambda u + \mu w$ (unrenormalized; `3-certificate.tex:105-119`). For local polynomial degree $d$ and Frobenius automorphism $\sigma: x \mapsto x^{r_1}$ ($r_1 = p^s$):
- At a **point vertex** $P_p$: allowed edge assignments are $Q(\lambda, \mu) = \sum_{j=0}^{d} a_j \lambda^{d-j} \mu^j$.
- At a **line vertex** $L_\ell$: allowed edge assignments are $Q(\lambda^{r_1}, \mu^{r_1})$.

For `BH26` ($q = 9, d = 4, r_1 = 3$), any $d + 1 = 5$ incident evaluations uniquely interpolate all $10$ incident edges (`3-certificate.tex:121-135`). Let $W \subset \mathbb{F}_9^{910}$ be the global compatible subspace. Notice the **naive dimension is zero**: $910$ edge variables minus $182 \times 5 = 910$ local parity checks $= 0$. A generic $[10, 5]$ MDS code on a $10$-regular bipartite graph has $\dim W = 0$.

`BH26` (`a1-missing-proof.tex:51-390`) constructs compatible assignments $w_h(p, \ell) = h(p^{(3)}, \ell)$ from bidegree-$(4, 4)$ homogeneous polynomials $h(X, Y)$ avoiding $X_0 Y_0^3$ and $X_1^3 Y_1$, proving $\dim_{\mathbb{F}_9} W \ge 225 - 30 - 30 + 1 = 166$. Our sparse Gaussian elimination in [probe_alien10c.py](probe_alien10c.py) establishes:
- **Exactness:** $\dim_{\mathbb{F}_9} W = \mathbf{166}$ exactly (zero uncounted non-polynomial sections!).
- **Crucial role of Frobenius twist:** Setting $r_1 = 1$ (untwisted $Q(\lambda, \mu)$ at both points and lines) drops $\dim_{\mathbb{F}_9} W$ to **$131 < 152$** (`131/910 = 0.14396 < 1/6`), destroying the separation completely.
- **Nondeterministic separation (`3-certificate.tex:34-44`):** Deleting a $166$-edge information set $I$ leaves $|E(G_{\mathrm{nd}})| = 910 - 166 = 744$ edges, giving
  $$R_{\mathrm{flow}} \le \frac{744}{166 \cdot 5} = \frac{372}{415} \approx 0.896386, \qquad \frac{R_{\mathrm{nd}}}{R_{\mathrm{flow}}} \ge \frac{415}{372} \approx 1.115591.$$
- **Local Self-Orthogonality (`3-certificate.tex:218-302`, Eq. (1)):** Because $2d = 8 = q - 1$, homogeneous scaling $(\gamma \lambda, \gamma \mu)$ multiplies $A(\lambda, \mu) B(\lambda, \mu)$ by $\gamma^8 = 1$, and $\sum_{t \in \mathbb{F}_9} t^j = -\mathbf{1}_{j=8}$ cancels the $(0, 1)$ point-at-infinity term $c_8$, yielding $\sum_{f \ni v} a_f b_f = 0$ for all $a, b \in W$ at every vertex $v$ (verified directly on $8 \times 8$ basis pairs across all $182$ vertices).

### 1.3 From Nondeterministic Certificate to Causal Linear Code (`4-causal.tex`)
To obtain a chronological causal protocol without cycles, `BH26` (`4-causal.tex:78-167`, `a1-missing-proof.tex:5-43`) selects a total vertex order $\pi = (\pi_0, \dots, \pi_{181})$ and partitions $175$ deleted edges $R = B \sqcup C \sqcup J$ with $|C| = |J| = 9$ and $|B| = 157$, orienting every physical edge earlier-to-later and every deleted edge later-to-earlier so that at every vertex $v \in \{0, \dots, 181\}$ (`4-causal.tex:89-93`):
$$d^-(v) = d^+(v) = 5, \qquad d_C^+(v) = d_J^-(v).$$
Pinning all $9$ edges of $C$ to $0$ makes every vertex $v$ know exactly
$$d_{\mathrm{phys}}^-(v) + d_B^-(v) + d_C^-(v) + d_C^+(v) = 5 - d_J^-(v) + d_C^+(v) = 5$$
incident values when reached in $\pi$: it interpolates its unique local quartic, sends evaluations along outgoing physical edges, and decodes outgoing $B$-demands at their sinks $t_q$. Summing the $d + 1$ known-input count over all $|V(H)|$ vertices yields the **Exact Causal Conservation Law**:
$$|E(G)| + |B| + 2|C| = (d + 1)|V(H)| \qquad \text{and} \qquad |C| - |J| = (2d + 1 - q)(q^2 + q + 1).$$
For `BH26` ($q = 9, d = 4$): $735 + 157 + 2(9) = 910 = 5 \times 182$, and $2d + 1 - q = 0 \implies |C| = |J| = 9$. Because $\dim W_C \ge \dim W - |C| = 166 - 9 = 157$ and setting $x|_B = 0, x|_C = 0$ forces every local polynomial to vanish sequentially along $\pi$, restriction $W_C \to \mathbb{F}_9^B$ is an isomorphism ($W_C \cong \mathbb{F}_9^{157}$).

**Independent Numerical Verification ([probe_alien10c.py](probe_alien10c.py)):**
1. Parsed $R$ (`175` edges) and $\pi$ (`182` vertices) directly from `a1-missing-proof.tex`; verified $d^-(v) = d^+(v) = 5$ and $d_C^+(v) = d_J^-(v)$ at all $182$ vertices.
2. Simulated the exact causal protocol along $\pi$ on all $157$ standard basis vectors $e_q \in \mathbb{F}_9^{157}$: **`157/157` exact decodings** in `0.03s`.
3. Exact BFS in $G = H \setminus R$: **all `157` demands have exact shortest-path length `5`** (`33,572` simple length-$5$ paths total, `min = 89`, `max = 344` per demand), giving $R_{\mathrm{flow}} \le 735 / (157 \cdot 5) = 147/157 \approx 0.936306$, coding gap $\ge 157/147 \approx 1.068027$.
4. **Tight True-MCF Sandwich:** Deterministic multiplicative-weights routing over the `33,572` length-$5$ paths constructs an explicit feasible fractional multicommodity flow of common rate $R_{\mathrm{flow}} \ge 0.933333$ (verified by all-path Dijkstra dual), sandwiching the **true** coding gap of `BH26`'s $182$-vertex graph in **`[1.068027, 1.071429]`** (within `0.32%` of `157/147`!). Thus `BH26` has no hidden larger multicommodity-flow gap beyond its hop-distance bound.

---

## 2. Probe 1B: Why $q < 9$ Fails & The Exact Koszul–Hilbert Ceiling for `BH26`

### 2.1 Theorem 10C-1 (Dual-Degree Soundness Ceiling & Uniqueness of $q = 9$)
Let $W(d) \subset \mathbb{F}_q^{E(H)}$ be the space of global edge assignments satisfying local degree-$d$ rules at points and Frobenius-twisted degree-$d$ rules at lines on $\mathrm{PG}(2, q)$.
1. **Duality Bound:** The orthogonal local code at each vertex has degree $d^\perp = q - 1 - d$ (since $d + d^\perp = q - 1$ makes $\sum_{f \ni v} a_f b_f = 0$ for all $a \in W(d)$ and $b \in W(d^\perp)$). Completeness of a nondeterministic certificate on deleted set $I$ requires $|I| \le \dim W(d)$, while soundness via dual test assignments $h^{(e)} \in W(d^\perp)$ requires $|I| \le \dim W(d^\perp)$. Hence:
   $$|I| \le \min\bigl(\dim W(d),\; \dim W(q - 1 - d)\bigr).$$
   Equivalently, in the causal model with $d > \frac{q-1}{2}$, the conservation identity forces $|C| \ge (2d + 1 - q)(q^2 + q + 1)$, which kills the excess dimension of $W(d)$ (e.g., for $q = 2, d = 1$: $\dim W = 8$, $|C| \ge 7 \implies |B| \le 1$; for $q = 4, d = 2$: $\dim W = 30$, $|C| \ge 21 \implies |B| \le 9$; for $q = 8, d = 4$: $\dim W = 155$, $|C| \ge 73 \implies |B| \le 82$, all strictly below $|E|/6$).
2. **Prime Field Failure ($r_1 = 1$):** When $q = p$ is prime, the only field automorphism is $\sigma = \mathrm{id}$ ($r_1 = 1$). On the incidence variety $X \cdot Y = 0$ (bidegree $(1, 1)$), the quotient of bidegree-$(d, d)$ polynomials modulo $(X \cdot Y)$ has exact dimension
   $$\binom{d+2}{2}^2 - \binom{d+1}{2}^2 = (d + 1)^3.$$
   At the optimal self-dual degree $d = \frac{q-1}{2}$, $(d+1)^3 / |E(H)| = \frac{(q+1)^2}{8(q^2+q+1)} \to \frac{1}{8} < \frac{1}{6}$ for **every** odd prime $q$. Sparse RREF verifies $\dim W = (d+1)^3$ **exactly** for $q = 3$ (`8/52 = 0.1538`), $q = 5$ (`27/186 = 0.1452`), $q = 7$ (`64/456 = 0.1404`), and $q = 11$ (`216/1596 = 0.1353`).
3. **Even Prime Powers ($q = 2^m$):** Self-duality $2d = q - 1$ has no integer solution, forcing $\min(d, q-1-d) \le \frac{q-2}{2}$. For $q = 2, 4, 8$, exact RREF gives $\min \dim / |E| = 1/21, 9/105, 82/657 < 1/6$; even at $q = 16$ ($r_1 = r_2 = 4, d^\perp = 7$), $N_{\mathrm{ret}}(4, 4, 7) = 772$ vs $|E| = 4641$ ($772/4641 = 0.166343 < 1/6$!).
4. **Conclusion:** $q = 9 = 3^2$ is the **unique smallest prime power** where the Frobenius-twisted Reed–Solomon construction beats the `1/6` threshold.

### 2.2 Theorem 10C-2 (Exact Koszul–Hilbert Identity & `BH26` `q → ∞` Ceiling)
For any odd composite prime power $q = r_1 r_2$ with Frobenius twist $r_1 = p^s \ge 3$, complementary power $r_2 = q / r_1 \ge 3$, and self-dual degree $d = \frac{q-1}{2}$:
1. Setting $X = p^{(r_1)}$ and $Y = \ell$, the point–line incidence condition $p \cdot \ell = 0$ over $\mathbb{F}_q$ generates the bidegree-$(1, r_1)$ and $(r_2, 1)$ regular sequence $(f_1, f_2) = (X \cdot Y^{(r_1)},\; X^{(r_2)} \cdot Y)$.
2. Pulling back via $Q_h(Z) = h(A(Z), Z^{(r_1)})$ with $A(Z) = Z \times Z^{(q)}$ (`a1-missing-proof.tex:229-376`) yields degree $\deg Q_h = d(q + r_1 + 1) \approx \frac{1}{2} q^2 < q^2 + q + 1 = |T|$, so `BH26`'s leading-monomial independence proof applies verbatim for all $r_1 \le r_2$, excluding monomials divisible by $X_0 Y_0^{r_1}$ or $X_1^{r_2} Y_1$.
3. The count $N_{\mathrm{ret}}(r_1, r_2, d) = \binom{d+2}{2}^2 - \binom{d+1}{2}\binom{d-r_1+2}{2} - \binom{d+1}{2}\binom{d-r_2+2}{2} + \binom{d-r_1+1}{2}\binom{d-r_2+1}{2}$ is the exact Koszul Hilbert function of $k[X, Y]/(f_1, f_2)$ in bidegree $(d, d)$ (matching exact sparse RREF $\dim W$ on the nose for $q = 4, 8, 9$!), and simplifies algebraically to the **exact one-line identity**:
   $$\boxed{N_{\mathrm{ret}}\!\left(r_1, r_2, \frac{q-1}{2}\right) = \frac{|E(\mathrm{PG}(2, q))|}{4} - \frac{(r_1 + r_2)(q^2 + 1)}{8}}$$
   where $|E(\mathrm{PG}(2, q))| = (q + 1)(q^2 + q + 1) = q^3 + 2q^2 + 2q + 1$.

*Proof:* Put $c_2(x) = \frac{(x+1)(x+2)}{2}$ (valid for all $x \ge -2$; since $r_1, r_2 \ge 3$, $d - \max(r_1, r_2) - 1 = \frac{r_1 r_2 - 2\max(r_1, r_2) - 3}{2} \ge 0$). Expanding the four products in $(r_1, r_2)$ with $q = r_1 r_2$ cancels all $q^4$ and $q^3 r_i$ terms identically, leaving $\frac{1}{4}(q^3 + 2q^2 + 2q + 1) - \frac{1}{8}(r_1 + r_2)(q^2 + 1)$. Verified symbolically and numerically for all odd factorizations up to $q = 999^2 = 998{,}001$ in [probe_alien10c.py](probe_alien10c.py). $\blacksquare$

**Immediate Corollaries:**
- **AM-GM Optimality of Square Fields:** For fixed $q = r_1 r_2$, $r_1 + r_2$ is minimized at $r_1 = r_2 = \sqrt{q}$, giving $\frac{N_{\mathrm{ret}}}{|E|} = \frac{1}{4} - \frac{1}{4\sqrt{q}} + O(1/q) < \frac{1}{4}$ strictly for all finite $q$.
- **Exact `BH26` Single-Seed Gap Supremum:**
  $$\gamma_0^{\mathrm{BH,raw}}(q) = \frac{5 N_{\mathrm{ret}}}{|E| - N_{\mathrm{ret}}} < \frac{5 \cdot (1/4)}{3/4} = \mathbf{\frac{5}{3} \approx 1.66667}.$$
- **Leaf-Padded Seed Supremum (required for `BGS17`/`ZLL26` tensoring):** Adding $2|B|$ unit leaf edges so distinct terminals have distance $\ge 2$ gives $|E_{\mathrm{pad}}| = |E| + |B|$, $b_{\mathrm{pad}} = 7$, and
  $$\gamma_0^{\mathrm{BH,pad}}(q) = \frac{7 N_{\mathrm{ret}}}{|E| + N_{\mathrm{ret}}} < \frac{7 \cdot (1/4)}{5/4} = \mathbf{\frac{7}{5} = 1.40000}.$$
  (Subdividing original edges by $L \ge 1$ before adding unit leaves gives $\gamma(L) = \frac{5L + 2}{3L + 2}$ and $b(L) = 5L + 2$; $\frac{\log \gamma(L)}{2\log b(L)}$ is strictly maximized at **$L = 1$** for both $q = 9$ and $q \to \infty$.)
- **Global Self-Orthogonality & Cut Wall on $\mathrm{PG}(2, q)$:** Because every edge of bipartite $H$ touches exactly one point $P_p$, summing `3-certificate.tex` Eq. (1) over all points proves $\sum_{f \in E(H)} a_f b_f = 0$ for all $a, b \in W$. Thus $W$ is a **totally isotropic subspace** of $\mathbb{F}_q^{E(H)}$, enforcing $\dim_{\mathbb{F}_q} W \le \frac{1}{2}|E(H)|$ universally for *any* self-orthogonal local code (matching the single-vertex cut bound $|B| \le |E(G)|$). Even at this hypothetical $|B| = \frac{1}{2}|E(H)|$ ceiling, $\gamma_0^{\mathrm{raw}} \le 5$ and $\gamma_0^{\mathrm{pad}}(L=2) = 3$ ($b = 12$).
- **Higher-Dimensional Spaces & Generalized Polygons:** $\mathrm{PG}(m, q)$ for $m \ge 3$ has **girth $4$** ($b_0 = 3$, worse than $\mathrm{PG}(2, q)$). By the **Feit–Higman Theorem (1964)**, finite thick generalized $s$-gons exist only for $s \in \{3, 4, 6, 8\}$ (girth $2s \in \{6, 8, 12, 16\}$). Even an oracle self-orthogonal code at $|B| = \frac{1}{2}|E(H)|$ on a generalized octagon $\mathrm{GO}(q, q)$ (girth $16$, $b_0 = 15$, leaf-padded $b = 17$) achieves $\gamma_{\mathrm{pad}} \le 17/3$.

---

## 3. Probe 2: Exact Forensic Audit of Zhang–Li–Li (`ZLL26`, `arXiv:2610.09367`)

### 3.1 Architecture of the Lean-4-Verified Construction
`ZLL26` avoids finite projective geometry entirely and works over $\mathbb{Z}$ (hence simultaneously over every finite field and every nontrivial finite abelian group; `main.tex:380-405`). Its four-stage pipeline is:
1. **HWZ Auxiliary Completion-Time Graph $H$ (`lem:input`, `main.tex:160-185`, `sections/input_family.tex`):**
   - Base gadget ($h = 0$, target $u \ge 5$, $q = \lceil u \rceil$): source star $s_i - v$, cut edge $F = \{vw\}$, sink star $w - t_i$, and private $3$-edge side paths $s_i - x_{ij} - y_{ij} - t_j$ ($i \ne j$). Counts: $k = q$, $f = 1$, $m = 3q^2 - q + 1$, full-duplex duration $a = 3$, deleted own-pair distance $b = 5$ (`input_family.tex:15-25`).
   - Level $h \to h+1$ recursive product (`input_family.tex:28-76`): compose outer $H_1 = H(h, 3u)$ with inner $H_2 = H(h, \max\{5, U_1\})$ ($U_1 = m_1/f_1$) via a complementary colored cover of parameters $(d, k_2) = (2(m_1 - f_1), k_2)$ and girth $g = 2 b_1 b_2$ (`lem:cover`: $\phi \le \nu = 2(\max\{d, k_2\} + 1)^g + 1$, $|V_L| = k_2 \phi$, $|V_R| = d \phi$). Exact recurrences (`input_family.tex:39-45`, Eq. (34)):
     $$a_+ = a_1 a_2 = 3^{2^{h+1}}, \quad b_+ = b_1 b_2 = 5^{2^{h+1}}, \quad k_+ = n_L k_1, \quad f_+ = n_L f_1 + n_R f_2, \quad m_+ = a_2 n_L f_1 + n_R m_2.$$
   - One final serialization doubles full-duplex duration to shared-capacity duration $T = 2 \cdot 3^{2^h}$ (`input_family.tex:79`).
   - **Exact Seed Threshold (`main.tex:177-185`, Eq. (9)–(10)):** The reversible wire-graph proof needs $24 T < b_{\mathrm{aux}}$ and $24 T f < k$, i.e.,
     $$48 \cdot 3^{2^h} < 5^{2^h} \iff 2^h > \frac{\log 48}{\log(5/3)} = 7.5767 \implies \mathbf{h_{\min} = 3}.$$
     At $h = 3$ and $u = 5^8 = 390{,}625$:
     $$T = 2 \cdot 3^8 = 13{,}122, \quad b_{\mathrm{aux}} = 5^8 = 390{,}625, \quad 24 T = 314{,}928 < 390{,}625, \quad k \ge 390{,}625 f > 24 T f.$$
2. **Reversible Integer Circuit $C$ (`sec:compiler`, `main.tex:187-233`):**
   - Workspace $Z$: $k$ source proxies plus $2$ fresh registers per event ($N = |Z| + 2k = 3k + 2 E_{\mathrm{ev}}$ registers total, including logical banks $S, Y$).
   - Elementary shear gates $E_{x \to y}(a): y \leftarrow y + ax$ compile $U$ satisfying $LUJ = I_k$ (Eq. (11)).
   - Bennett commutator shear $P = \Delta^{-1} \Theta^{-1} \Delta \Theta$ ($\Theta = U V U^{-1}$) implements $(z, s, y) \mapsto (z, s, y + s)$ for **arbitrary** nonzero workspace $z$.
   - Triple-shear signed swap $C = P, P^{-\mathsf T}, P$ implements $(z, s, y) \mapsto (z, -y, s)$ (Eq. (12)) using $12$ copies of $U^{\pm 1}$, giving $L_C \le 12 T$ contiguous register-disjoint cross phases and $g_F \le 12 T f$ cut-edge cross gates (Eq. (13)).
   - *Live End-to-End Verification:* In [probe_alien10c.py](probe_alien10c.py), we compiled the exact HWZ($h=0, q=5$) base gadget (`52` vertices, `71` edges) through this compiler into $N = 157$ registers, $M = 1{,}932$ elementary gates, $g_F = 12$ cut gates, and verified $L U J = I_5$, exact restoration $(z, s, y) \mapsto (z, -y, s)$ on arbitrary nonzero integer $z$, $\sum \alpha_e = 303{,}481 = N(M+1)$, $\sum \chi_e = 24 = 2 g_F$, and $\max \deg(\text{split}) = 3$.
3. **Wire Graph, Temporal Metric, Gate Splitting, & Hop Normalization (`main.tex:234-344`):**
   - Assigning time labels $0, 1, \dots, M, M+1$ gives $\sum_e \alpha_e = N(M+1)$ and $\ell_e = \alpha_e + 2 \chi_e$ (charging $+2$ at control ports of cut gates):
     $$Q_0 = N(M + 1) + 4 g_F \le N(M + 1) + 48 T f < N(M + 1) + 2 k = H_0.$$
   - Any backward wire adds $\ge 2 B_\tau \ge 2$ to the baseline $M + 1$ (Eq. (14)); any wholly forward path for a designated demand projects to an auxiliary walk of $\le 2 L_C \le 24 T < b_{\mathrm{aux}}$ hops, so it must hit $F$ and pay $+2$ (`main.tex:257-270`).
   - Gate splitting (`sec:split`) yields a simple subcubic graph with $m_* = N + 3M$ edges and a $1$-use-per-edge schedule of duration $1 + 2M$.
   - Positive metric repair (`lem:connected`, scaling by $a = m_* + 1$, selecting a positive-surplus component with $k_{\mathrm{ret}}$ sessions) and source-leaf padding + even subdivision (`lem:normalize`, Eq. (18)–(19), $h_* = \sum_{i=1}^{k_{\mathrm{ret}}} h_i$, $b_0 = 2 h_*$, $m_0 = 2 Q'$) produce a scalar instance $\mathcal{S}_0$ with certified ceiling:
     $$\rho_0 = \frac{m_0}{k_{\mathrm{ret}} b_0} = \frac{Q'}{k_{\mathrm{ret}} h_*} = 1 - \frac{\text{surplus}}{k_{\mathrm{ret}} h_*} < 1.$$
4. **Degree-Preserving Self-Tensoring & Subdivision (`main.tex:427-677`):**
   - $\mathcal{S}_{j+1} = \mathcal{S}_j \otimes \mathcal{S}_j$ with cover parameters $(m_j, k_j)$ and girth $g_j = 2 b_j^2$ squares $\rho_j = \rho_0^{2^j}$ and $b_j = b_0^{2^j}$, with proved edge-growth bound (`main.tex:520-539`, Eq. (24)–(27)):
     $$m_{j+1} \le m_j^2 \bigl(2(m_j + 1)^{2 b_j^2} + 1\bigr) \implies 3 m_{j+1} \le (3 m_j)^{4 b_j^2} \implies 3 m_j \le 2^{\Lambda^{2^j}},$$
     where $\Gamma = \max\{3 m_0, b_0\} + 1$, $\Lambda = 4 \Gamma^2$, and the **exact proved exponent** (`main.tex:533`, Eq. (26)) is:
     $$\boxed{c_{\mathrm{ZLL26\text{-}proved}} = \frac{\log(1/\rho_0)}{\log \Lambda} = \frac{\log(1/\rho_0)}{\log\!\bigl(4(\max\{3 m_0, b_0\} + 1)^2\bigr)}}.$$
   - For fixed $\beta \in (0, 1)$, even subdivision by $\lambda = 2\lceil (2 v_j)^{\beta/(1-\beta)}\rceil$ achieves girth $\ge n_j^\beta$ with the same exponent $c$ (`thm:main`, Eq. (30)). For a single family with girth $n' / (2 \exp \sqrt{\log n'}) = n^{1 - o(1)}$, subdivision by $\lambda = 2\lceil e^{(\log v_j)^2}\rceil$ **halves** the exponent to $c' = c / 2$ (`cor:nearlinear`, Eq. (32)).

### 3.2 Exact Numerical Scale of `ZLL26`'s Seed & True Proved Exponent
Tracing the $3$-level HWZ recursion `sections/input_family.tex` in $\log_{10}$ arithmetic ([probe_alien10c.py](probe_alien10c.py)) yields the true finite-seed magnitudes (note `sections/formalization.tex:26`: Lean 4 proves classical existence of the covers without instantiating their vertices):

| Recursion Level / Seed Quantity | Under Theoretical Moore Cover Lower Bound | Under `ZLL26` Proved `lem:cover` Upper Bound |
| :--- | :---: | :---: |
| $h = 0$ ($u = 5^8$): $\log_{10} m_H$ | $11.66$ ($m \approx 4.58 \times 10^{11}$) | $11.66$ ($m \approx 4.58 \times 10^{11}$) |
| $h = 1$ ($b = 25, g = 50$): $\log_{10} m_H$ | $345.14$ | $684.72$ |
| $h = 2$ ($b = 625, g = 1250$): $\log_{10} m_H$ | $566{,}280.44$ | $3{,}647{,}580.66$ |
| **$h = 3$ ($b = 5^8, g = 781{,}250$): $\log_{10} m_H$** | **$2.0374 \times 10^{12}$** ($m_H \approx 10^{2.04 \times 10^{12}}$) | **$4.9080 \times 10^{13}$** ($m_H \approx 10^{4.91 \times 10^{13}}$) |
| **Wire gap $\frac{H_K}{Q_K} - 1$ (even smallest component $K$!)** | **$\le 10^{-2.0374 \times 10^{12}}$** | **$\le 10^{-4.9080 \times 10^{13}}$** |
| **Normalized gap $1 - \rho_0$ (connected wire graph)** | **$\le 10^{-4.0748 \times 10^{12}}$** | **$\le 10^{-9.8159 \times 10^{13}}$** |
| **Proved exponent $c_{\mathrm{ZLL26}}$ (Eq. (26))** | **$\le 10^{-4.0748 \times 10^{12}}$** (min-comp: $\le 10^{-2.04 \times 10^{12}}$) | **$\le 10^{-9.8159 \times 10^{13}}$** |
| **Near-linear girth $c' = c/2$ (`cor:nearlinear`)** | **$\le 5 \times 10^{-4.0748 \times 10^{12}}$** | **$\le 5 \times 10^{-9.8159 \times 10^{13}}$** |

Even in the smallest conceivable positive-surplus component $K$ with $N_K \ge 2 k_K$ registers, `main.tex:237` assigns the **global** time horizon $M + 1 > 12 m_H$ to every strand, forcing $(H_K / Q_K) - 1 \le \frac{2 k_K}{2 k_K (M + 1)} = \frac{1}{M + 1} < \frac{1}{12 m_H} < 10^{-2.04 \times 10^{12}}$!

---

## 4. Probe 3A: Dissecting the `0.095` Estimate & Universal Girth-Tensor Ceilings

### 4.1 Exact Forensic Autopsy of `#9A`'s `0.09495` Estimate
Alien Hunter `#9A` estimated $c = \log_2(157/147) \approx 0.09495$ by pairing $\log_2 n_k \sim 2^k \log_2 n_0$ (vertex squaring $n_{k+1} = n_k^2$) with $\gamma_k = \gamma_0^{k+1}$ (linear multiplication of the gap). **Both assumptions fail for actual `BGS17`/`ZLL26` self-tensoring:**
1. Under self-tensoring $G_{j+1} = G_j \otimes G_j$, the gap **squares** ($\gamma_j = \gamma_0^{2^j}$), rather than growing linearly ($\gamma_0^j$).
2. If vertex counts merely squared ($n_{j+1} = n_j^2$, so $\log n_j = 2^j \log n_0$) while $\gamma_j = \gamma_0^{2^j}$, we would obtain $\gamma_j = n_j^{\log \gamma_0 / \log n_0}$ — a **polynomial** coding gap, contradicting Leighton–Rao ($\gamma(n) \le O(\log n)$)!
3. Instead, the incidence cover $H_j$ must blow up vertex counts **doubly exponentially** in $j$ (so $\log \log n_j$, NOT $\log n_j$, doubles at each step!), because of two structural lemmas proved below.

### 4.2 Lemma 10C-3 (Terminal-Proximity Invariance & Explicit Cycle-Shortcut Attack)
Let $\mathcal{S}_0$ be any scalar seed with distinct terminals and $\delta_0 := \min_{i \ne i'} \operatorname{dist}_{\mathcal{S}_0}(s_i, s_{i'}) < \infty$. Under iterated tensoring $\mathcal{S}_{j+1} = \mathcal{S}_j \otimes \mathcal{S}_j$:
1. **Proximity Never Grows:** For every $j \ge 0$, $\min_{i \ne i'} \operatorname{dist}_{\mathcal{S}_j}(s_i, s_{i'}) \le \delta_0 = O(1)$.
   *Proof:* By induction on $j$, let $s_1, s_2$ be two sources of $\mathcal{S}_j$ at distance $\le \delta_0$. Pick any inner copy $v$ of $\mathcal{S}_j$ inside $\mathcal{S}_{j+1}$ whose right color is an outer edge $e$ incident to a source $s^*$ of $\mathcal{S}_j$. In $\mathcal{S}_{j+1}$, $s_1^{(v)}$ and $s_2^{(v)}$ are identified with the copied outer sources $(s^*)^{(u_1)}$ and $(s^*)^{(u_2)}$ of two distinct outer copies $u_1 \ne u_2$. Both $(s^*)^{(u_1)}$ and $(s^*)^{(u_2)}$ remain terminals of $\mathcal{S}_{j+1}$, and the internal path inside $v$ joins them with length $\le \delta_0$. $\blacksquare$
2. **Necessity of Girth $\Omega(b_1 b_2 / \delta_0)$:** If the bipartite incidence cover $H$ for $\mathcal{S}_1 \otimes \mathcal{S}_2$ contains a cycle $u_0 - v_0(e_0) - u_1 - v_1(e_1) - \cdots - v_{b_1 - 1}(e_{b_1 - 1}) - u_0$ of length $2 b_1$ aligned with a shortest own-pair path $e_0, \dots, e_{b_1 - 1}$ from $s_i$ to $t_i$ in $\mathcal{S}_1$, then a routing walk can enter each inner copy $v_r$ at session $\mathrm{type}(u_r)$ and exit at session $\mathrm{type}(u_{r+1}) \ne \mathrm{type}(u_r)$ at cost $\delta_0$, transitioning between consecutive edges $e_r, e_{r+1}$ at their shared outer vertex in $u_{r+1}$ for **zero** cost. Total physical path length is $b_1 \delta_0 \ll b_1 b_2$. Hence worst-case girth blocking **requires** $g(H) \ge \frac{2 b_1 b_2}{\delta_0} = \Omega(b_1 b_2)$. $\blacksquare$

### 4.3 Theorem 10C-4 (Optimal Addition-Chain Theorem & Universal $c \le \frac{1}{2}$ Ceiling)
Consider **any** binary DAG (addition chain) of BGS/ZLL tensor products $G_t = G_{p(t)} \otimes G_{q(t)}$ built from a seed $\mathcal{S}_0$ with distance $b_0 \ge 2$ and gap $\gamma_0 = \frac{k_0 b_0}{m_0} > 1$, where each tensor step $t$ producing exponent $E_t = E_{p(t)} + E_{q(t)}$ ($\gamma_t = \gamma_0^{E_t}$, $b_t = b_0^{E_t}$) uses a $(m_{p(t)}, k_{q(t)})$-biregular cover of girth $g_t = \Theta(b_t)$.
1. **Moore Lower Bound Along the Heavy-Parent Spine:** By the bipartite Moore bound on girth $g_t$, $\log m_t \ge \frac{g_t}{4} (\log(m_p - 1) + \log(k_q - 1)) = \Omega(b_0^{E_t}) \cdot \max(\log m_p, \log m_q)$. Tracing the heavier parent $t_{r+1} = \arg\max\{E_{p(t_r)}, E_{q(t_r)}\}$ gives $E_{t_{r+1}} \ge \frac{1}{2} E_{t_r}$ at every step, so:
   $$\log \log m_T \ge \left(\sum_{r \ge 0} E_{t_r}\right) \log b_0 - O(d) \ge \left(E_T + \frac{E_T}{2} + \frac{E_T}{4} + \cdots\right)\log b_0 - O(\log E_T) = \mathbf{2 E_T \log b_0} - O(\log E_T).$$
   Equality holds **uniquely** for balanced self-squaring ($E_p = E_q = E_t / 2$, i.e. $G_{j+1} = G_j \otimes G_j$, giving spine factor $2.000$; compare 3-step $(G_j \otimes G_j) \otimes G_j$ at $5/2 = 2.500$, Fibonacci $G_j \otimes G_{j-1}$ at $\varphi^2 = 2.618$, and fixed-base $G_j \otimes G_0$ at $E_T / 2 \to \infty$, which is sub-polylogarithmic $\exp(\Theta(\sqrt{\log\log n}))$!).
2. **Matched Sharp Asymptotic Exponent:** Combining the `ZLL26` `lem:cover` upper bound ($\log m_{j+1} \le (2 b_j^2 + 2)\log(m_j + 1)$) with the Moore lower bound pins the exact asymptotic exponent of balanced binary self-tensoring **independently of seed size $m_0$ and cover constant $C$**:
   $$\boxed{c_{\mathrm{bin}}(\mathcal{S}_0) = \lim_{j \to \infty} \frac{\log \gamma_j}{\log \log n_j} = \frac{\log \gamma_0}{2 \log b_0}}$$
   (up to $(\log\log n_j)^{O(1)}$ lower-order factors; verified numerically to 6 decimal places across $C \in \{1, 2\}$ in [probe_alien10c.py](probe_alien10c.py)).
3. **Universal Hard Ceiling $c_{\mathrm{bin}} \le \frac{1}{2}$ for ANY Finite Seed:** By the single-vertex cut bound around every vertex $v \in V(\mathcal{S}_0)$, $\sum_{i : v \in \{s_i, t_i\}} R_{\mathrm{code}} d_i \le \sum_{e \ni v} c(e)$. Summing over all $v$ yields $R_{\mathrm{code}} \sum_i d_i \le \sum_e c(e)$, hence $\gamma_0 \le b_0$ (and $\gamma_0 \le D_0 = \max_i \operatorname{dist}_{\ell_0}(s_i, t_i) / \min_e \ell_0(e)$ even for arbitrary weighted LP-dual metrics $\ell_0$!). Substituting $\gamma_0 \le b_0$ yields:
   $$\boxed{c_{\mathrm{bin}}(\mathcal{S}_0) = \frac{\log \gamma_0}{2 \log b_0} \le \frac{\log b_0}{2 \log b_0} = \mathbf{\frac{1}{2}} < 1}$$
   (and for `ZLL26`'s near-linear-girth Corollary `cor:nearlinear`, $c' = c_{\mathrm{bin}}/2 \le \mathbf{\frac{1}{4}}$). $\blacksquare$

### 4.4 Theorem 10C-5 (Flat $r$-Layered Tensoring Upgrade & Random-Cut Seed Ceiling)
Can one beat the binary spine factor $2$? **Yes — by replacing sequential binary self-squaring with a simultaneous $r$-layered multipartite cover $H = (V_1 - V_2 - \cdots - V_r)$ of constant degree $\Delta = m_0 + k_0$:**
- Copies in layer $V_t$ ($1 \le t \le r - 1$) have their $m_0$ edges replaced by sessions of copies in $V_{t+1}$; only layer $V_r$ retains physical edges ($|V_t| = (m_0/k_0)^{t-1} |V_1|$).
- Because all terminals of $\mathcal{S}_0$ are distinct leaves (`def:scalar`), moving between any two distinct terminals of a copy in $V_t$ ($t < r$) requires descending to $V_r$ for at least one physical edge ($\kappa \le 2 r p$). Requiring girth $g(H) \ge 2 r b_0^r$ blocks cyclic traces; tree traces satisfy the nested-excursion induction by layer and path length, proving $p \ge b_0^r$ and $\rho = \rho_0^r$.
- Since $\Delta = m_0 + k_0 = O(1)$, Erdős–Sachs / switching covers have size $\log |V(H)| = \Theta(r b_0^r \log m_0)$, so $\log \log n = r \log b_0 + \log r + O(1)$, **doubling** the exponent to:
  $$\boxed{c_{\mathrm{flat}}(\mathcal{S}_0) = \frac{\log \gamma_0}{\log b_0}}.$$
- **Still Strictly Below $1$ for Every Fixed Seed (Random-Cut Bound):** For any distinct-leaf scalar seed with $b_0 \ge 3$, every demand's leaf endpoints attach to distinct vertices of the core graph $G_{\mathrm{core}}$ ($m_{\mathrm{core}} = m_0 - 2 k_0$ edges). A uniformly random bipartition $(S, \bar{S})$ of $V(G_{\mathrm{core}})$ (keeping leaves with their attached core vertices) has $\mathbb{E}[\mathrm{cap}(S, \bar{S})] = \frac{1}{2} m_{\mathrm{core}}$ and $\mathbb{E}[\mathrm{dem}(S, \bar{S})] = \frac{1}{2} k_0$. By the cut-set bound ($R_{\mathrm{code}} = 1 \le \mathrm{sparsity}$), $m_{\mathrm{core}} \ge k_0 \implies m_0 \ge 3 k_0 \implies \gamma_0 = \frac{k_0 b_0}{m_0} \le \frac{b_0}{3}$, so:
  $$c_{\mathrm{flat}}(\mathcal{S}_0) \le 1 - \frac{\log 3}{\log b_0} < 1.$$
  Reaching $c_{\mathrm{flat}} \to 1$ would require a growing family of seeds whose *own* coding gap already obeys $\gamma_0 \ge b_0^{1 - o(1)} \to \infty$ (with $b_0 \le O((\log n_0)^{1+o(1)})$ by Leighton–Rao) — i.e., solving the $c \to 1$ problem *without* tensor amplification!

---

## 5. Probe 3B: The Four-Tier Structural Ceiling on `ZLL26` Reversible Wire Graphs

Even if we **completely replace HWZ** with a hypothetical magical oracle auxiliary code and optimize `ZLL26`'s compiler to its absolute theoretical limit, `ZLL26`'s temporal-metric mechanism hits four successively tighter walls:

### Theorem 10C-6 (`ZLL26` Four-Tier Reversible-Wire Ceiling)
In `ZLL26` (`main.tex:234-279`, Eq. (13)–(16)), $Q_0 = N(M+1) + 4 g_F$ and $H_0 = N(M+1) + 2 k$:
1. **Tier 1 (Trivial Arithmetic Ceiling):** Since $N \ge 2k$ (the $k$ source and $k$ sink registers), $M \ge 1$, and $g_F \ge 0$:
   $$\frac{H_0}{Q_0} \le \frac{2k(1+1) + 2k}{2k(1+1)} = \mathbf{\frac{3}{2} = 1.5}.$$
2. **Tier 2 ($2 \times 2$ Transvection Gate-Count Ceiling):** Realizing the signed swap $(s_i, y_i) \mapsto (-y_i, s_i)$ via elementary $2$-register shears $E_{x \to y}(a)$ requires at least **$3$ gates per pair**, so $M \ge 3k$ (proof: any product of $\le 2$ elementary shears $\bigl(\begin{smallmatrix} 1 & a \\ 0 & 1 \end{smallmatrix}\bigr)$, $\bigl(\begin{smallmatrix} 1 & 0 \\ b & 1 \end{smallmatrix}\bigr)$ retains a diagonal entry equal to $1$, hence cannot equal $\bigl(\begin{smallmatrix} 0 & -1 \\ 1 & 0 \end{smallmatrix}\bigr)$, whereas 3 shears realize it exactly). Thus, even with zero workspace and $g_F = 0$:
   $$\frac{H_0}{Q_0} \le 1 + \frac{2k}{2k(3k + 1)} = \mathbf{1 + \frac{1}{3k + 1}}.$$
   At `ZLL26`'s minimum threshold $k \ge 314{,}929$, this alone caps $\frac{H_0}{Q_0} - 1 \le 1.058 \times 10^{-6}$ and $c_{\mathrm{bin}} \le 3.85 \times 10^{-8}$.
3. **Tier 3 (Parallel-Depth Upgrade + Backward-Step Bypass Wall):** Even if one replaces `ZLL26`'s sequential gate numbering $1, \dots, M$ by optimal parallel layer numbering $1, \dots, D_{\mathrm{depth}}$ (register-disjoint layers!), the **backward-step bypass** (`main.tex:251-255`, Eq. (14)) caps the excess distance of every designated demand at **$+2$**: any walk taking a single backward unit-span wire avoids the cut set $F$ completely at total cost $(D_{\mathrm{depth}} + 1) + 2(1) = D_{\mathrm{depth}} + 3$ (and scaling all wire spans by $s$ scales baseline and backward penalty equally, leaving the ratio invariant!). Since any $3$-shear signed swap has parallel depth $D_{\mathrm{depth}} \ge 3$, $N \ge 2k$, and $b_0 \ge D_{\mathrm{depth}} + 1 \ge 4$:
   $$\gamma_0 \le 1 + \frac{1}{D_{\mathrm{depth}} + 1} \le \frac{5}{4}, \qquad b_0 \ge D_{\mathrm{depth}} + 1 \ge 4,$$
   yielding the **unbreakable `ZLL26` paradigm ceilings**:
   $$c_{\max}^{\mathrm{ZLL,bin}} \le \frac{\log(5/4)}{2 \log 4} = \mathbf{0.080482}, \qquad c_{\max}^{\mathrm{ZLL,flat}} \le \frac{\log(5/4)}{\log 4} = \mathbf{0.160964}.$$
   With `ZLL26`'s actual $12 T = 157{,}464$ cross phases ($D_{\mathrm{depth}} \ge 157{,}464$), even an infinitely compressed zero-workspace parallel-depth compiler is capped at $c_{\mathrm{bin}} \le \mathbf{2.65 \times 10^{-7}}$ ($c_{\mathrm{flat}} \le 5.30 \times 10^{-7}$).
4. **Tier 4 (Why Pushing HWZ $h \to \infty$ Hurts `ZLL26`):** Increasing the HWZ completion-time level $h \ge 3$ makes $b_{\mathrm{aux}} / T = \frac{1}{2}(5/3)^{2^h} \to \infty$, but $2k - 4g_F$ remains bounded above by $2k$ while $D_{\mathrm{depth}} \ge 12 T = 24 \cdot 3^{2^h}$ and $m_H$ explode doubly exponentially, driving $c_{\mathrm{ZLL26}} \to 0$ even faster!

---

## 6. Probe 3C: Complete Exponent Table & The Grand `AFKL` Verdict

### 6.1 Master Exponent Table ($\gamma(n) = \Omega((\log n)^c)$ vs. `AFKL` Death Line $c = 1$)

| Construction / Regime | Seed $\gamma_0$ | Seed $b_0$ | True Exponent $c$ | Gap to $c = 1$ |
| :--- | :---: | :---: | :---: | :---: |
| `#9A` quick estimate (`log_2(157/147)`, invalid $n \to n^2$) | $157/147$ | — | $0.094948$ | $0.905052$ |
| `ZLL26` actual ($h = 3, u = 5^8$, `lem:cover`, Eq. (26)) | $1 + 10^{-9.82 \times 10^{13}}$ | $10^{1.47 \times 10^{14}}$ | $\mathbf{\le 10^{-9.82 \times 10^{13}}}$ | $1.000000$ |
| `ZLL26` actual ($h = 3, u = 5^8$, Moore LB, min-component) | $1 + 10^{-2.04 \times 10^{12}}$ | $10^{4.07 \times 10^{12}}$ | $\mathbf{\le 10^{-2.04 \times 10^{12}}}$ | $1.000000$ |
| `ZLL26` parallel-depth oracle ($D = 12T = 157{,}464$, binary) | $\le 1 + 6.35 \times 10^{-6}$ | $157{,}465$ | $\le 2.65 \times 10^{-7}$ | $1.000000$ |
| `BH26` $q = 9$ causal, leaf-padded, `ZLL26` Eq. (26) proved | $1099/1049$ | $7$ | **$0.002661$** | $0.997339$ |
| `BH26` $q = 9$ causal, raw, `ZLL26` Eq. (26) proved | $157/147$ | $5$ | $0.003921$ | $0.996079$ |
| `BH26` $q = 9$ causal, leaf-padded, sharp binary | $1099/1049$ | $7$ | **$0.011964$** | $0.988036$ |
| `BH26` $q = 9$ causal, raw, sharp binary | $157/147$ | $5$ | **$0.020446$** | $0.979554$ |
| `BH26` $q = 9$ causal, leaf-padded, flat $r$-layered | $1099/1049$ | $7$ | $0.023929$ | $0.976071$ |
| `BH26` $q = 9$ causal, raw, flat $r$-layered | $157/147$ | $5$ | $0.040892$ | $0.959108$ |
| `ZLL26` theoretical absolute ceiling ($D = 3$ min swap, binary) | $\le 5/4$ | $\ge 4$ | **$0.080482$** | $0.919518$ |
| `BH26` $q \to \infty$ Koszul ceiling (leaf-padded, binary) | $7/5$ | $7$ | **$0.086456$** | $0.913544$ |
| `BH26` $q \to \infty$ Koszul ceiling (raw, binary) | $5/3$ | $5$ | **$0.158697$** | $0.841303$ |
| `ZLL26` theoretical absolute ceiling ($D = 3$ min swap, flat) | $\le 5/4$ | $\ge 4$ | $0.160964$ | $0.839036$ |
| `BH26` $q \to \infty$ Koszul ceiling (leaf-padded, flat) | $7/5$ | $7$ | $0.172913$ | $0.827087$ |
| `PG(2,q)` self-orthogonal ceiling ($|B| = |E|/2$, $L=2$ pad, bin) | $3.0$ | $12$ | $0.221057$ | $0.778943$ |
| `BH26` $q \to \infty$ Koszul ceiling (raw, flat) | $5/3$ | $5$ | $0.317394$ | $0.682606$ |
| Feit–Higman $\mathrm{GO}(q,q)$ girth-16 self-orth (pad, binary) | $17/3$ | $17$ | $0.306119$ | $0.693881$ |
| **UNIVERSAL Binary Self-Tensoring Wall (ANY finite seed!)** | $\le b_0$ | any $b_0$ | **$\mathbf{0.500000}$** | **$\mathbf{0.500000}$** |
| Feit–Higman $\mathrm{GO}(q,q)$ girth-16 self-orth (pad, flat) | $17/3$ | $17$ | $0.612238$ | $0.387762$ |
| **`AFKL` Death Line (Leighton–Rao upper bound)** | — | — | **$\mathbf{1.000000}$** | **$0.000000$** |

### 6.2 Grand `AFKL` Verdict & Wall I Structural Implications
1. **Neither `BH26` nor `ZLL26` — nor *any* `BGS17`-style binary self-tensoring of *any* finite seed — can kill `AFKL`!**
   Under `AFKL19` (Afshani–Freksen–Kamma–Larsen, ICALP 2019), an undirected multiple-unicast upper bound $\alpha(N) = O((\log N)^{1 - \delta})$ for **any** $\delta > 0$ still yields superlinear $\Omega(n (\log n)^\delta) = \omega(n)$ circuit lower bounds for integer multiplication / cyclic shifts. Every `BGS17` binary self-tensoring construction is permanently trapped at $c \le \frac{1}{2}$ ($\delta \ge \frac{1}{2}$), with `BH26` ($q \to \infty$) capped at $0.1587$ (raw) / $0.0865$ (padded) and `ZLL26` capped at $0.0805$ (oracle $D = 3$) and actually realizing $< 10^{-2 \times 10^{12}}$!
2. **Concurrent Work Note (`OpenAI2026Fourier`, cited in `BH26` `1-introduction.tex:42-45`):**
   `BH26` explicitly notes that OpenAI's September 2026 preprint *Finite tensor savings and exact Fourier circuits* gives a *direct* (non-BGS-tensored!) refutation of Li–Li via the `AFKL19` reduction in reverse: an exact linear circuit of size $S(n) = O(n (\log n)^{1 - \delta})$ for DFT/cyclic shifts immediately yields an undirected multiple-unicast graph of size $N = O(S(n))$ with coding gap $\Omega((\log N)^\delta)$ (initial preprint $\delta \approx 10^{-13}$; follow-up finite-Fourier work targeting $N(\log N)^{1/2 + o(1)}$, i.e. $\delta \to 1/2$, still strictly below $c = 1$!). **This is the genuine lesson:** any construction pushing $\alpha(n)$ past $c = 1/2$ toward $\Theta(\log n)$ **cannot** come from `BGS17` finite-seed tensoring — it must come *directly* from a genuinely super-efficient algebraic linear circuit (or an expander-native multi-scale code without constant-size seeds).
3. **Structural Weakness Hinting at $\alpha(n) = O((\log n)^{1 - \delta})$:**
   Both `BH26` and `ZLL26` reveal the **exact same geometric bottleneck**:
   - In `BH26` + `BGS17`/`ZLL26`, pushing the gap from $\gamma_0$ to $\gamma_0^{2^j}$ forces the cover girth to scale as $\Omega(b_j^2)$, because cross-terminal distances inside inner copies do not scale with $b_j$ (Lemma 10C-3).
   - In `ZLL26`, any temporal/DAG-layered circuit wire graph pays a $O(D)$ baseline across all $N$ registers while a single backward step bypasses any cut-set barrier at additive cost $+2$.
   - Even in direct linear circuits (`AFKL19` / `OpenAI2026Fourier`), achieving $c = 1$ ($\alpha(n) = \Theta(\log n)$) on undirected graphs is **logically at least as hard as constructing $O(n)$-size linear circuits for the DFT / cyclic shift** (if restricted to linear butterfly-like instances) — or proving a non-linearizable super-logarithmic coding advantage that breaks all known algebraic-syzygy and reversible-circuit limits. Thus **Wall I remains wide open as a viable path to $\omega(n)$ circuits**, provided our upper-bound target is shifted cleanly from dead exact/constant Li–Li ($\alpha = O(1)$) to **Sub-Logarithmic Li–Li ($\alpha(n) = O((\log n)^{1 - \delta})$ for some $\delta > 0$, or even $o(\log n)$)**!
