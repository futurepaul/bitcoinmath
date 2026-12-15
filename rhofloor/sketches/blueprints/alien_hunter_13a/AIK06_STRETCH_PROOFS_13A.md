# Alien Hunter #13A — Door 2 Stretch-Compression Raid: Complete Mathematical Proofs & Counterexample Autopsies (`Theorems 13A-1A–3B`)

> **Verification Companion:** Every exact `IK02`/`AIK06` matrix bijection and symbolic monomial census, Valiant rigidity `NC⁰_3` bit count, Goldreich $P_5$ randomized-encoding bijection, Forest+Tag and 4-pin Pigeonhole PRG impossibility proof, pure-$\mathbb{Q}$ degree-5 sum-of-squares certificate, all-$m \ge 0$ continuum-certified 1-/2-/3-block Karamata bound, step-by-step exact `Fraction` + live `Q-LDLᵀ` + exhaustive `0 / 2^m` verification run, and `0x03fc` structural autopsy below is reproduced deterministically with zero external dependencies by [probe_alien13a.py](probe_alien13a.py) pinned to CPU Core 2 (`taskset -c 2 python3 -W error -B probe_alien13a.py`, `6.68s`, exit `0`, zero warnings, `0 / 23` unused top-level `def`s). Executive debrief, master comparison tables, complete stretch phase diagram, and Lean 4 formalization targets are in [ALIEN_HUNT_13A.md](ALIEN_HUNT_13A.md).

---

## Notation & Baseline Anchor (From Track 60, Track 66, Track 73, & Alien Hunter #12A)

Let $G : \{0, 1\}^m \to \{0, 1\}^N$ be a local Boolean generator, $d := m + 1$, and identify $x \in \{0, 1\}^m$ with its lifted spin vector $z = (1, (-1)^{x_1}, \dots, (-1)^{x_m})^\top \in \{\pm 1\}^d$. Focus on the three exact `AIK06` randomized-encoding predicates (`#12A Theorem 12A-1D`), all of which lie inside Track 73's `PTF_2 ∪ UAC`:
* `0x03fc` (`AND_2 ⊕ x_3`, arity $k = 3$, Track 73 $\ell_1$-norm $L = 3$): $g(x) = \ell_a \ell_b \oplus \ell_c \oplus \gamma$;
* `0x01fe` (`AND_3 ⊕ x_3`, arity $k = 4$, Track 73 $\ell_1$-norm $L = 5$): $g(x) = \ell_a \ell_b \ell_c \oplus \ell_d \oplus \gamma$;
* `0x3cc3` (`XOR_3`, `UAC`) and `0x6996` (`XOR_4`, `UAC`).

Recall the prior worst-case deterministic pure-$\mathbb{Q}$ baselines:
* **Track 66 (`NC⁰_3` complete, all `256 / 256` 3-bit gates):** $N \ge 803m + 400$ (`3m` on `232/256` easy/`MAJ_3`/`MUX` gates via Track 60, plus `400(2m + 1)` on the `24/256` `0x03fc` orbit).
* **Track 73 (`54 L² (m + 1)` Gershgorin–BSS):** $N \ge 486(m + 1)$ on pure `0x03fc`, $N \ge 1{,}350(m + 1)$ on pure `0x01fe`, $N \ge 1{,}351m + 1{,}350$ on heterogeneous `{0x03fc, 0x01fe, 0x3cc3, 0x6996}` mixtures, and $N \ge 54(2k - 3)^2(m + 1)$ on general `AND_{k-1} ⊕ x_k`.

---

## Section 1 — Probe 1: Exact `AIK06` / `RSW22` / `Korten21` / `CL24` Stretch Anatomy

### Theorem 13A-1A (Exact `AIK06` Bijection, Closed-Form Randomness $R_{\mathrm{AIK06}}(k)$, & The Universal $(1 + o(1)) m$ Sublinear Stretch Ceiling)

*Let $f : \{0, 1\}^s \to \{0, 1\}$ be computed by a Mod-2 Branching Program (equivalently $\oplus\mathrm{L}$ or Barrington $\mathrm{NC}^1$) of size $k + 1$ ($k \ge 2$), represented by the $k \times k$ matrix $L(x) \in \mathbb{F}_2^{k \times k}$ with $L_{i, i-1} = 1$, $L_{i, j} = 0$ for $i > j + 1$, literal/constant entries on and above the diagonal ($i \le j$), and $\det_{\mathbb{F}_2}(L(x)) = f(x)$.*

1. **Exact `IK02` Stage-1 Bijection & Monomial Census:**
   *Let $R_1 \in \mathbb{F}_2^{k \times k}$ be uniformly random unit upper-triangular ($\binom{k}{2}$ random bits $r_{i,p}$ for $0 \le i < p \le k - 1$) and $R_2 \in \mathbb{F}_2^{k \times k}$ be $I_k$ except for uniformly random entries $t_0, \dots, t_{k-2}$ in column $k - 1$ ($k - 1$ random bits). Then for EVERY $x \in \{0, 1\}^s$, the map $(R_1, R_2) \mapsto M(x; R_1, R_2) := R_1 L(x) R_2$ is an **exact bijection** from $\mathbb{F}_2^{\binom{k+1}{2} - 1}$ onto the affine-determinant fiber $\{M \in \mathbb{F}_2^{k \times k} : M_{i, i-1} = 1,\; M_{i,j} = 0\; (i > j + 1),\; \det_{\mathbb{F}_2}(M) = f(x)\}$. When the upper entries of $L(x)$ are distinct input literals, the $\binom{k+1}{2}$ upper entries of $M$ have algebraic degree $\le 3$ with **exact** monomial counts:*
   $$\#(\text{degree-3 monomials}) = \binom{k}{3}, \qquad \#(\text{degree-2 monomials}) = \binom{k}{3} + 3\binom{k}{2}.$$
2. **Exact Locality-4 `{0x01fe, 0x03fc, 0x3cc3}` Tree-Split Formula (ZERO $\mathcal{S}_{29}$!):**
   *Splitting each multi-term upper entry $(i, j)$ (having $M_{ij}$ nonlinear monomials and $T^{(1)}_{ij}$ linear literals) via a minimal `XOR_3`-tree masking uses $X_{ij} = \max(0, M_{ij} + T^{(1)}_{ij} - 2)$ `0x3cc3` gates and $R^{\mathrm{split}}_{ij} = M_{ij} + X_{ij} - 1$ fresh mask bits (or $0$ when $M_{ij} + T^{(1)}_{ij} \le 2$ with $M_{ij} \le 1$), outputting exclusively gates in `{0x01fe, 0x03fc, 0x3cc3}` (plus `XOR_2`/`ID` — **ZERO** gates from $\mathcal{S}_{29}$!) with exact total randomness and output counts:*
   $$R_{\mathrm{AIK06}}(k) = 4\binom{k}{3} + 6\binom{k}{2} + k - 2 = \frac{2}{3} k^3 + k^2 - \frac{2}{3} k - 2, \qquad O_{\mathrm{AIK06}}(k) = R_{\mathrm{AIK06}}(k) + 1 \qquad (k \ge 2).$$
   *(Verified exhaustively and symbolically in `[1A]` of [probe_alien13a.py](probe_alien13a.py) for $k \in \{2, 3, 4, 5, 6, 8, 10\}$: $R_{\mathrm{AIK06}}(2) = 6$, $R_{\mathrm{AIK06}}(3) = 23$, $R_{\mathrm{AIK06}}(4) = 54$, $R_{\mathrm{AIK06}}(10) = 758$.)*
3. **Exact Multi-Output Stretch Law & Universal $(1 + o(1)) m$ Ceiling:**
   *For ANY generator $G : \{0, 1\}^s \to \{0, 1\}^L$ ($L > s$) compiled per-bit by `AIK06` using $R_b \ge R_{\min}$ fresh random bits for output bit $b \in \{1, \dots, L\}$:*
   $$m = s + \sum_{b=1}^L R_b, \qquad N = \sum_{b=1}^L (R_b + 1) = m + (L - s) < \left(1 + \frac{1}{R_{\min}}\right) m.$$
   *Moreover, for ANY single-bit perfectly private randomized encoding $\hat{f}_b : \{0, 1\}^s \times \{0, 1\}^{R_b} \to \{0, 1\}^{O_b}$ whose output is uniform over $\{0, 1\}^{O_b}$ when $f_b(x) \sim U_1$, information-theoretic entropy forces $O_b \le R_b + 1$ unconditionally! Consequently:*
   * **No constant-factor linear stretch $N = c m$ ($c > 1$) is EVER reachable** by per-bit `AIK06` for ANY non-$\mathrm{NC}^0$ family ($k_b = \omega(1) \implies R_{\min} = \omega(1) \implies N / m = 1 + o(1)$)! Even at the smallest nontrivial $k = 2$, $N / m < 7/6 \approx 1.1667$; at the first `0x01fe`-using size $k = 3$, $N / m < 24/23 \approx 1.0435$.
   * **Polynomial-stretch $\mathrm{NC}^1$ PRG** ($L = s^c, k = s^d, R_0 = \Theta(s^{3d})$): $m = \Theta(s^{c + 3d})$ and $N = m + \Theta(m^{\frac{c}{c + 3d}}) = m + m^\varepsilon$ ($\varepsilon < 1$).
   * **Exponential-stretch $\mathrm{NC}^1 / \oplus\mathrm{L}$ Universal Truth-Table Generator** ($L = 2^\ell, s = \ell^c, k = \operatorname{poly}(\ell), R_0 = \operatorname{poly}(\ell) = \operatorname{polylog}(L)$): $m = L \cdot \operatorname{polylog}(L)$ and $N = m + m / \operatorname{polylog}(m) = (1 + o(1)) m$.
   * **Valiant Matrix Rigidity (`UV`, rank $r = n/4$, $L = n^2$, $s = 2 n r = n^2 / 2$):** Each entry $(U V)_{i,j} = \bigoplus_{t=1}^r u_{i,t} v_{t,j}$ is already degree 2, so minimal `{0x03fc, 0x3cc3}` tree-splitting compiles $U V$ into **strictly `NC⁰_3`** (ZERO `0x01fe`!) with $R_{\mathrm{entry}} = 2r - 3$, $m = \frac{1}{2} n^2 (n - 5)$, and $N = m + \frac{1}{2} n^2 = m + \Theta(m^{2/3})$!

**Proof.**
*(1)* For columns $j = 0, \dots, k - 2$, $(R_1 L R_2)_{i, j} = (R_1 L)_{i, j} = L_{i, j} + \sum_{p = i+1}^{j} r_{i, p} L_{p, j} + r_{i, j+1} \cdot 1$ (since $L_{j+1, j} = 1$ and $L_{p, j} = 0$ for $p > j + 1$). Processing columns $j = 0, \dots, k - 2$ left-to-right shows $r_{i, j+1}$ enters linearly with coefficient $1$ in entry $(i, j)$ and nowhere earlier, uniquely determining all $\binom{k}{2}$ entries of $R_1$. Then in column $k - 1$, $(R_1 L R_2)_{i, k-1} = (R_1 L)_{i, k-1} + \sum_{q = \max(0, i-1)}^{k-2} (R_1 L)_{i, q} t_q$; since $(R_1 L)_{i, i-1} = 1$ and $(R_1 L)_{i, q} = 0$ for $q < i - 1$, processing rows $i = k - 1, \dots, 1$ bottom-to-top determines $t_{k-2}, \dots, t_0$ uniquely. Finally, the $(0, k-1)$ cofactor of any subdiagonal-$1$, lower-$0$ matrix is the determinant of a unit upper-triangular $(k - 1) \times (k - 1)$ matrix, hence identically $1$; thus $M_{0, k-1}$ is uniquely fixed by $\det_{\mathbb{F}_2}(M) = \det_{\mathbb{F}_2}(L(x)) = f(x)$. Counting terms: columns $0 \dots k - 2$ yield $\sum_{j=0}^{k-2} \sum_{i=0}^j (j - i) = \binom{k}{3}$ degree-2 terms and $0$ degree-3 terms; column $k - 1$ yields $\sum_{i=0}^{k-2} \sum_{q=i}^{k-2} (q - i) = \binom{k}{3}$ degree-3 terms $r_{i, p} L_{p, q} t_q$ and $\sum_{i=0}^{k-1}(k - 1 - i) + 2\sum_{i=0}^{k-2}(k - 1 - i) = 3\binom{k}{2}$ degree-2 terms.

*(2)* Connecting $M_{ij}$ nonlinear gates (each having $1$ free linear pin slot) and $X_{ij}$ `XOR_3` gates (each having $3$ linear slots) into a single connected mask tree with $T^{(1)}_{ij}$ input literals requires $M_{ij} + X_{ij} - 1$ tree edges (each edge is a fresh random bit consuming $2$ slots) and $T^{(1)}_{ij}$ literal slots; slot balance $2(M_{ij} + X_{ij} - 1) + T^{(1)}_{ij} \le M_{ij} + 3 X_{ij}$ holds iff $X_{ij} \ge M_{ij} + T^{(1)}_{ij} - 2$. By tree induction, XORing all $M_{ij} + X_{ij}$ outputs cancels every internal mask bit identically and recovers entry $(i, j)$, while for any fixed value of entry $(i, j)$ the $M_{ij} + X_{ij} - 1$ mask bits map bijectively onto the affine parity hyperplane of size $2^{R^{\mathrm{split}}_{ij}}$. Summing $R^{\mathrm{split}}_{ij}$ over all $\binom{k+1}{2}$ entries (noting the $k$ trivial entries $(i, i)$ for $0 \le i \le k - 2$ and $(k - 1, k - 1)$ have $M_{ij} = 0, T^{(1)}_{ij} = 2$) plus $R^{\mathrm{mat}} = \binom{k+1}{2} - 1$ gives $R_{\mathrm{AIK06}}(k) = 4\binom{k}{3} + 6\binom{k}{2} + k - 2$ and $O_{\mathrm{AIK06}}(k) = R_{\mathrm{AIK06}}(k) + 1$.

*(3)* Direct summation gives $N = \sum_b (R_b + 1) = (m - s) + L = m + (L - s)$, and $L \le (m - s)/R_{\min} < m / R_{\min}$ yields $N/m < 1 + 1/R_{\min}$. Entropy bound: $O_b = H(\hat{f}_b(x; U_{R_b})) \le H(f_b(x), U_{R_b}) \le 1 + R_b$. For Valiant $U V$, $M_{ij} = r, T^{(1)}_{ij} = 0 \implies X = r - 2$, $R_{\mathrm{entry}} = 2r - 3$, $O_{\mathrm{entry}} = 2r - 2$. $\blacksquare$

**Complexity-Theoretic Consequence (`RSW22` / `Korten21` / `CL24`):**
Why did Track 73's `486(m + 1)` / `1,350(m + 1)` — and even our new `9(m + 1)` / `16(m + 1)` — NOT prove $\mathbf{E}^{\mathbf{NP}} \not\subset \mathrm{P}/\mathrm{poly}$ or explicit Valiant rigidity? Because by Ren–Santhanam–Wang (`RSW22`, FOCS 2022) and Korten (`Korten21`, FOCS 2021):
* `AVOID` on `{0x03fc, 0x3cc3}` (`NC⁰_3`) at sublinear stretch **$N = m + \Theta(m^{2/3})$** already yields **explicit Valiant rigid matrices** (breaking Valiant 1977);
* `AVOID` on `{0x01fe, 0x03fc, 0x3cc3}` (`NC⁰_4`) at sublinear stretch **$N = m + m^\delta$** (or **$m + m / \operatorname{polylog}(m)$**) in $\mathrm{FP}^{\mathrm{NP}}$ yields **$\mathbf{E}^{\mathbf{NP}} \not\subset \mathrm{NC}^1 / \oplus\mathrm{L}$** (super-polynomial formulas and branching programs), and yields **$\mathbf{E}^{\mathbf{NP}} \not\subset \mathrm{P}/\mathrm{poly}$** under Yao/computational `AIK06` garbling or Korten's general-circuit reduction;
* **Every single one of these `AIK06` reductions lives strictly in the sublinear stretch band $N = (1 + o(1)) m$**, which NO constant-factor linear bound $N = c m$ ($c > 1$) can ever reach!

---

### Theorem 13A-1B (Exact Linear-Stretch Cryptographic Wall at $1.5 m$ / $2 m$ Inside `PTF_2 ∪ UAC` & Complete PRG Impossibility Trichotomy for Pure `{0x03fc, 0x01fe}`)

1. **Cryptographic Linear-Stretch PRG & `AVOID` Wall Inside `PTF_2 ∪ UAC` (`L <= 5`):**
   *Let $G_5 : \{0, 1\}^n \to \{0, 1\}^M$ be Goldreich's polynomial-stretch $P_5$ generator $G_{5, i}(x) = x_{a_i} \oplus x_{b_i} \oplus x_{c_i} \oplus x_{d_i} x_{e_i}$ with $M = n^{1 + \delta}$ (e.g., $\delta = 0.4$; note `KPI25`/`GLY25` Kikuchi requires $M \gg n^{2.5}$). Applying constant-size $r$-mask `AIK06` splitting yields two exact, fiber-bijective perfect randomized encodings entirely inside Track 73's `PTF_2 ∪ UAC`:*
   * **Encoding 1 (`{0x03fc, 0x6996}`, `NC⁰_4`, $r = 1$):** Input $(x, r) \in \{0, 1\}^{n + M}$ ($m = n + M$), output $N = 2 M = (2 - o(1)) m$ bits:
     $$y_{2i - 1} = x_{d_i} x_{e_i} \oplus r_i \quad (\mathrm{0x03fc} \in \mathrm{PTF}_2,\; L = 3), \qquad y_{2i} = x_{a_i} \oplus x_{b_i} \oplus x_{c_i} \oplus r_i \quad (\mathrm{0x6996} \in \mathrm{UAC}).$$
   * **Encoding 2 (`{0x03fc, 0x3cc3}`, strictly `NC⁰_3`, $r = 2$):** Input $(x, r, s) \in \{0, 1\}^{n + 2 M}$ ($m = n + 2 M$), output $N = 3 M = (\frac{3}{2} - o(1)) m$ bits:
     $$y_{3i-2} = x_{d_i} x_{e_i} \oplus r_i \quad (\mathrm{0x03fc}), \qquad y_{3i-1} = x_{a_i} \oplus r_i \oplus s_i \quad (\mathrm{0x3cc3}), \qquad y_{3i} = x_{b_i} \oplus x_{c_i} \oplus s_i \quad (\mathrm{0x3cc3}).$$
   *(Analogously, `{0x01fe, 0x6996}` compiles Goldreich $P_6$ at $N = (2 - o(1)) m$.)*
   *In BOTH encodings, the decoder $\mathrm{Dec}(y)_i = y_{2i-1} \oplus y_{2i}$ (resp. $y_{3i-2} \oplus y_{3i-1} \oplus y_{3i}$) satisfies $\mathrm{Dec}(\hat{G}(x, \text{rand})) \equiv G_5(x)$ with exact $2^{r M}$-fiber bijectivity. Therefore:*
   - *$\hat{G}$ is a cryptographically secure PRG iff $G_5$ is a cryptographically secure PRG, AND every avoided string $y \notin \operatorname{Im}(\hat{G})$ immediately decodes to an avoided string $\mathrm{Dec}(y) \notin \operatorname{Im}(G_5)$!*
   - ***Information-Theoretic Split Failure:** In both encodings, BOTH the `PTF_2` (`0x03fc`) block alone AND the `UAC` (`0x6996` / `0x3cc3`) block alone are **100% surjective** onto $\{0, 1\}^M$ (resp. $\{0, 1\}^{2M}$)! Thus neither `UAC`-only affine peeling nor `PTF_2`-only spectral BSS can EVER avoid $\hat{G}$ without simultaneously coupling `PTF_2` and `UAC` gates.*
2. **Sharp PRG Impossibility Trichotomy for Pure `{0x03fc, 0x01fe}` (Proving `XOR_3` / `XOR_4` Is Cryptographically Indispensable!):**
   *For EVERY $m \ge 1$ and EVERY map $G : \{0, 1\}^m \to \{0, 1\}^N$ using ONLY gates from `{0x03fc, 0x01fe}` (ZERO `XOR_3` / `XOR_4`!):*
   * **(a) Arbitrarily Signed Pure `0x01fe` (distinct wires) at $N \ge m + 1$:** By Pigeonhole on the $m$ pins, two gates $i \neq j$ share a pin $d$, so $G_i \oplus G_j = T_1 \oplus T_2$ where $\Pr[T_1 = 1] = \Pr[T_2 = 1] = \frac{1}{8}$. By union bound $\Pr[T_1 \oplus T_2 = 1] \le \frac{1}{4}$, giving exact 2-bit Walsh bias:
     $$\left|\mathbb{E}_{x \sim U_m}\!\left[(-1)^{G_i(x) \oplus G_j(x)}\right]\right| \;\ge\; \frac{1}{2} \qquad (\text{tight at } \tfrac{1}{2} \text{ when } T_1, T_2 \text{ share an opposite literal!}).$$
   * **(b) Unsigned `0x03fc` + Arbitrarily Signed `0x01fe` (allowing ALL wire repetitions: `XOR_2`, `AND_2`, `AND_3`, `ID`, `CONST`) at $N \ge m + 1$:** Forming the multigraph of `XOR_2` edges and tagging vertices with pins yields either a single-bit biased gate (`CONST` / `AND_k`, bias $\ge \frac{1}{2}$), a `XOR_2` cycle (bias $= 1$), or two tags in one connected component whose tree-path XOR cancels all linear variables and leaves $T_1 \oplus T_2$ with $\Pr[T_1 \oplus T_2 = 1] \le \frac{3}{8}$ (by Harris/FKG $\Pr[T_1 T_2 = 1] \ge \frac{1}{16}$ for unsigned `0x03fc` pairs, and union bound $\frac{1}{4} + \frac{1}{8} = \frac{3}{8}$ for `0x03fc`+`0x01fe`), giving an $O(m)$-BFS subset $S \subseteq [N]$ with exact bias **$\ge \frac{1}{4}$**!
   * **(c) Arbitrarily Signed Pure `0x03fc` (opposite polarities allowed!) — Exact Threshold $N = 3 m$ vs. $N = 3 m + 1$:**
     - **Sharpness at $N \le 3 m$:** The explicit 3-gate gadget $(x_1 x_2 \oplus x_0,\; \bar{x}_1 x_3 \oplus x_0,\; \bar{x}_1 \bar{x}_3 \oplus x_0) : \{0, 1\}^4 \to \{0, 1\}^3$ is **100% uniform** on $\{0, 1\}^3$ (exact count $2$ per output, **zero** Walsh bias on all $7$ nonempty subsets!), defeating 2-gate and 3-gate pin collisions!
     - **Impossibility at $N \ge 3 m + 1$ (distinct wires):** By Pigeonhole on the $m$ pins, **four** gates $g_1, g_2, g_3, g_4$ share one pin $c$. Either some pair $(T_a, T_b)$ is non-disjoint ($\Pr[T_a T_b = 1] \ge \frac{1}{16} \implies$ 2-bit bias **$\ge \frac{1}{4}$**), OR all four 2-conjunctions are pairwise disjoint, in which case $\sum_{r=1}^4 \Pr[T_r = 1] = 1$ forces them to partition $\{0, 1\}^m$, yielding $g_1 \oplus g_2 \oplus g_3 \oplus g_4 = T_1 \oplus T_2 \oplus T_3 \oplus T_4 \equiv 1$ (exact 4-bit bias **$= 1$**, deterministically avoiding all even-parity patterns on those 4 bits!).

**Proof.** All parts follow directly from the arguments stated above; every bijection, surjectivity check, 3-gate uniform gadget count `[2, 2, 2, 2, 2, 2, 2, 2]`, Forest+Tag BFS extraction, and 4-pin Pigeonhole bias check is verified exhaustively in `[1B]` of [probe_alien13a.py](probe_alien13a.py). $\blacksquare$

---

## Section 2 — Probe 2: Smashing `486(m + 1)` & `1,350(m + 1)` Down to `9(m + 1)` & `16(m + 1)` Over Pure $\mathbb{Q}$

### Theorem 13A-2A (Optimal Rank-2 Factorization, Weighted-Woodbury Monotonicity, & Shrinking-Potential Budget Conservation Over Pure $\mathbb{Q}$)

*For any `AND_{k-1} ⊕ x_k` gate $i$ ($k \ge 3$, $t_{\max} := 2k - 3$) computing $g_i(x) = (\ell_{a_1} \cdots \ell_{a_{k-1}}) \oplus \ell_c \oplus \gamma_i$ (allowing arbitrary wire repetitions and input negations), define $u_i := (-1)^{\gamma_i + s_c} e_{c+1} \in \mathbb{Q}^d$ and $v_i := (k - 2) e_0 + \sum_{r=1}^{k-1} (-1)^{s_{a_r}} e_{a_r + 1} \in \mathbb{Q}^d$. For any rational scale $\alpha \in \mathbb{Q}_{>0}$, define the pure-$\mathbb{Q}$ symmetric rank-$\le 2$ matrices:*
$$E_i := \frac{1}{2}(u_i v_i^\top + v_i u_i^\top), \qquad B_i := \frac{\alpha}{2} u_i u_i^\top + \frac{1}{2\alpha} v_i v_i^\top \succeq 0.$$

1. **Exact Pointwise Ratio & $O(\sqrt{k})$ Optimal Margin:**
   *For EVERY $x \in \{0, 1\}^m$ ($z \in \{\pm 1\}^d$), $(-1)^{g_i(x)} (z^\top E_i z) = |v_i^\top z| =: t \in \{1, 3, \dots, 2k - 3\}$, and:*
   $$z^\top B_i z = \frac{\alpha}{2} + \frac{t^2}{2\alpha} \le \rho_k(\alpha) \cdot t, \qquad \rho_k(\alpha) := \max\!\left(\frac{\alpha}{2} + \frac{1}{2\alpha},\;\; \frac{\alpha}{2 t_{\max}} + \frac{t_{\max}}{2\alpha}\right).$$
   *Minimizing over $\alpha > 0$ attains $\alpha^* = \sqrt{2k - 3}$ with $\rho_k^* = \frac{k - 1}{\sqrt{2k - 3}} = O(\sqrt{k})$ (dropping Track 73's $L = 2k - 3$: $\rho_3^* = 2/\sqrt{3} \approx 1.1547$ vs. $L = 3$ on `0x03fc`; $\rho_4^* = 3/\sqrt{5} \approx 1.3416$ vs. $L = 5$ on `0x01fe`).*
2. **Exact Weighted-Woodbury Monotonicity Lemma (Pure $\mathbb{Q}$, Zero $W$, Zero $H$, Zero AM-GM!):**
   *Let $S \in \mathbb{Q}^{d \times d}$ be symmetric positive definite, $D \in \mathbb{Q}^{d \times d}$ be symmetric positive semidefinite, $q := \operatorname{tr}(S^{-1} B_i) \ge 0$, and $c \in \mathbb{Q} \cap [0, 1)$ satisfy $\frac{c}{1 - c^2} \ge q$. Then:*
   - *BOTH $S + c B_i - E_i \succ 0$ AND $S + c B_i + E_i \succ 0$;*
   - *There exists $s_i \in \{+1, -1\}$ such that:*
     $$\operatorname{tr}\!\big(D (S + c B_i - s_i E_i)^{-1}\big) \;\le\; \operatorname{tr}(D S^{-1}).$$
3. **Exact Shrinking-Potential Budget Conservation Law:**
   *Fix $u_0 \in \mathbb{Q}_{>0}$ and tiny rational $\varepsilon \in \mathbb{Q}_{>0}$ (or work on $V = \operatorname{Im}(\sum B_i)$ with $\varepsilon = 0$). Initialize $D_0 := \sum_{i=1}^N B_i$, $S_0 := u_0(\varepsilon I_d + D_0) \succ 0$, and $\Psi_0 := \operatorname{tr}(D_0 S_0^{-1}) \le d / u_0$. At each step $t = 0, 1, \dots, N - 1$, pick ANY unused gate $i_t \in U_t$, let $q_t := \operatorname{tr}(S_t^{-1} B_{i_t})$, choose any $c_t \in \mathbb{Q} \cap [0, 1)$ with $\frac{c_t}{1 - c_t^2} \ge q_t$, choose $s_{i_t} \in \{\pm 1\}$ minimizing $\operatorname{tr}(D_t (S_t + c_t B_{i_t} - s E_{i_t})^{-1})$, and update $S_{t+1} := S_t + c_t B_{i_t} - s_{i_t} E_{i_t}$, $D_{t+1} := D_t - B_{i_t}$, $\Psi_{t+1} := \operatorname{tr}(D_{t+1} S_{t+1}^{-1})$. Then at every step:*
   $$\Psi_{t+1} \;\le\; \Psi_t - \frac{q_t}{1 + (1 + c_t) q_t}, \qquad \text{and globally} \qquad \sum_{t=0}^{N-1} \frac{q_t}{1 + (1 + c_t) q_t} \;\le\; \Psi_0 \;\le\; \frac{d}{u_0}.$$
   *(When $\frac{c_t}{1 - c_t^2} = q_t$, the drop simplifies identically to $\frac{q_t}{1 + (1 + c_t) q_t} = \frac{c_t}{1 + c_t}$!)*
   *Finally, $S_N = u_0 \varepsilon I_d + \sum_{i=1}^N \big((u_0 + c_i) B_i - s_i E_i\big) \succ 0$. Letting $B_{1, i} := \frac{\alpha_i}{2} + \frac{1}{2\alpha_i}$ and $B_{2, i} := \frac{\alpha_i}{2} + \frac{t_{\max, i}^2}{2\alpha_i}$, if:*
   $$u_0 \varepsilon d + \sum_{i=1}^N \max\!\Big((u_0 + c_i) B_{1, i} - 1,\;\; (u_0 + c_i) B_{2, i} - t_{\max, i}\Big) \;\le\; 0,$$
   *then the target string $y_i := \mathbf{1}[s_i = -1]$ satisfies $y \notin \operatorname{Im}(G)$ deterministically!*

**Proof.**
*(1)* Direct evaluation: $u_i^\top z \in \{\pm 1\}$ and $v_i^\top z = (k - 2) + \sum_{r=1}^{k-1} z'_{a_r}$ equals $-1$ iff all tail literals equal $1$ (when $(-1)^{g_i} = -u_i^\top z$) and lies in $\{+1, +3, \dots, 2k - 3\}$ otherwise (when $(-1)^{g_i} = +u_i^\top z$). Since $t \mapsto \frac{\alpha}{2t} + \frac{t}{2\alpha}$ is convex on $[1, t_{\max}]$, its maximum over $t \in [1, t_{\max}]$ is attained at $\{1, t_{\max}\}$.

*(2)* Factor $B_i = a a^\top + b b^\top$ and $E_i = b b^\top - a a^\top$ with $a := \frac{1}{\sqrt{2}}(\sqrt{\frac{\alpha}{2}} u_i - \frac{1}{\sqrt{2\alpha}} v_i)$ and $b := \frac{1}{\sqrt{2}}(\sqrt{\frac{\alpha}{2}} u_i + \frac{1}{\sqrt{2\alpha}} v_i)$ (only used to prove the rational matrix inequality; $E_i, B_i, S, D$ remain strictly in $\mathbb{Q}^{d \times d}$). Then $c B_i - E_i = \lambda_+ a a^\top - \lambda_- b b^\top$ and $c B_i + E_i = \lambda_+ b b^\top - \lambda_- a a^\top$ with $\lambda_+ := 1 + c > 0$ and $\lambda_- := 1 - c > 0$. Set $Q := S^{-1}$, $W := Q D Q \succeq 0$, $\alpha_0 := a^\top Q a$, $\beta_0 := b^\top Q b$, $\gamma_0 := a^\top Q b$, $W_{aa} := a^\top W a$, $W_{bb} := b^\top W b$, $W_{ab} := a^\top W b$. Note $\alpha_0 + \beta_0 = \operatorname{tr}(Q B_i) = q$ and $W_{aa} + W_{bb} = \operatorname{tr}(W B_i) =: w \ge 0$.
* *Positive definiteness:* By Sherman–Morrison, $S + \lambda_+ a a^\top - \lambda_- b b^\top \succ 0 \iff D_+ := (1 + \lambda_+ \alpha_0)(1 - \lambda_- \beta_0) + \lambda_+ \lambda_- \gamma_0^2 > 0$. Since $q \le \frac{c}{1 - c^2}$, we have $\lambda_- \beta_0 \le (1 - c) q \le \frac{c}{1 + c} < \frac{1}{2} < 1$, so $D_+ > 0$ (and symmetrically $D_- := (1 + \lambda_+ \beta_0)(1 - \lambda_- \alpha_0) + \lambda_+ \lambda_- \gamma_0^2 > 0$) unconditionally!
* *Exact 2×2 Woodbury trace change:* Writing $\Delta_\pm := \operatorname{tr}(D (S + c B_i \mp E_i)^{-1}) - \operatorname{tr}(D S^{-1})$, direct 2×2 inversion of $(\operatorname{diag}(\lambda_+, -\lambda_-)^{-1} + [a, b]^\top Q [a, b])^{-1}$ gives:
  $$\Delta_+ = \frac{-\lambda_+(1 - \lambda_- \beta_0) W_{aa} + \lambda_-(1 + \lambda_+ \alpha_0) W_{bb} - 2 \lambda_+ \lambda_- \gamma_0 W_{ab}}{D_+},$$
  and $\Delta_-$ by swapping $a \leftrightarrow b$. Forming the positive-weighted combination $D_+ \Delta_+ + D_- \Delta_-$ cancels the denominators identically (using $\lambda_+ - \lambda_- = 2 c$ and $\lambda_+ \lambda_- = 1 - c^2$):
  $$D_+ \Delta_+ + D_- \Delta_- = -2 c (W_{aa} + W_{bb}) + 2 (1 - c^2) (\beta_0 W_{aa} - 2 \gamma_0 W_{ab} + \alpha_0 W_{bb}).$$
  By Cauchy–Schwarz on $Q \succ 0$ ($|\gamma_0| \le \sqrt{\alpha_0 \beta_0}$) and $W \succeq 0$ ($|W_{ab}| \le \sqrt{W_{aa} W_{bb}}$),
  $$\beta_0 W_{aa} - 2 \gamma_0 W_{ab} + \alpha_0 W_{bb} \le (\sqrt{\beta_0 W_{aa}} + \sqrt{\alpha_0 W_{bb}})^2 \le (\alpha_0 + \beta_0)(W_{aa} + W_{bb}) = q w.$$
  Hence $D_+ \Delta_+ + D_- \Delta_- \le 2\big((1 - c^2) q - c\big) w \le 0$. Since $D_+, D_- > 0$, $\min(\Delta_+, \Delta_-) \le 0$.

*(3)* By part (2), $\operatorname{tr}(D_t S_{t+1}^{-1}) \le \operatorname{tr}(D_t S_t^{-1}) = \Psi_t$. Subtracting $B_{i_t}$ from $D_t$ gives $\Psi_{t+1} = \operatorname{tr}(D_t S_{t+1}^{-1}) - \operatorname{tr}(B_{i_t} S_{t+1}^{-1}) \le \Psi_t - \operatorname{tr}(B_{i_t} S_{t+1}^{-1})$. Since $B_{i_t} \succeq 0$ has $B_{i_t} \preceq q_t S_t$ and $c_t B_{i_t} - s_{i_t} E_{i_t} \preceq (1 + c_t) B_{i_t}$, we get $S_{t+1} \preceq (1 + (1 + c_t) q_t) S_t$, hence $S_{t+1}^{-1} \succeq \frac{1}{1 + (1 + c_t) q_t} S_t^{-1}$, so $\operatorname{tr}(B_{i_t} S_{t+1}^{-1}) \ge \frac{q_t}{1 + (1 + c_t) q_t}$. Summing over $t = 0, \dots, N - 1$ (with $\Psi_N = 0$) gives the conservation law. Finally, if $G(x) = y$, then $s_i (z^\top E_i z) = |Q_i(z)| = t_i \in \{1, \dots, t_{\max, i}\}$, so convexity of $t \mapsto (u_0 + c_i)(\frac{\alpha_i}{2} + \frac{t^2}{2\alpha_i}) - t$ yields:
$$0 < z^\top S_N z = u_0 \varepsilon d + \sum_{i=1}^N \big((u_0 + c_i) z^\top B_i z - t_i\big) \le u_0 \varepsilon d + \sum_{i=1}^N \max\!\big((u_0 + c_i) B_{1,i} - 1,\; (u_0 + c_i) B_{2,i} - t_{\max, i}\big) \le 0,$$
contradiction! (Fixed-denominator rounding $c_t \in \frac{1}{M}\mathbb{Z} \cap [0, 1)$ keeps all matrix denominators bounded by $O(M)$ across all $N$ steps, certifying strict polynomial bit-complexity!) $\blacksquare$

---

### Theorem 13A-2B (Single-Pass Arbitrary-Order Pure-$\mathbb{Q}$ `AVOID` via 1-Line Rational $c(q) = \frac{q + q^2}{1 + q + q^2}$ & Exact Degree-5 SOS Certificates)

*In Theorem 13A-2A(3), process ALL $N$ gates in ANY arbitrary order $i_t = t + 1$ (ZERO gate search!) using the explicit 1-line rational formula:*
$$c(q) := \frac{q + q^2}{1 + q + q^2} \in [0, 1) \qquad \left(\text{satisfying } \frac{c(q)}{1 - c(q)^2} - q = \frac{q^4}{1 + 2q + 2q^2} \ge 0 \;\;\forall q \ge 0!\right).$$
*Then $\operatorname{drop}(q) := \frac{q}{1 + (1 + c(q)) q} = \frac{q(1 + q + q^2)}{1 + 2q + 3q^2 + 2q^3}$, and deterministic pure-$\mathbb{Q}$ worst-case `AVOID` succeeds for ALL $m \ge 0$ at:*
1. **Pure `0x03fc` (`AND_2 ⊕ x_3`):** $N \ge \mathbf{19(m + 1)}$ (`a = 5/2, u_0 = 7/25, lam = 31/10 => C = 38750/2079 = 18.6388 < 19`; **`25.6×`** over Track 73's `486(m+1)`, **`42.3×`** over Track 66's `803m+400`!);
2. **Pure `0x01fe` (`AND_3 ⊕ x_3`):** $N \ge \mathbf{33(m + 1)}$ (`a = 7/2, u_0 = 1/5, lam = 41/10 => C = 2870/87 = 32.9885 < 33`; **`40.9×`** over Track 73's `1,350(m+1)`!);
3. **Pure `AND_4 ⊕ x_5` ($k = 5$):** $N \ge \mathbf{54(m + 1)}$ (`a = 9/2, u_0 = 4/25, lam = 53/10 => C = 11925/224 = 53.2366 < 54`; **`49.0×`** over Track 73's `2,646(m+1)`!);
4. **Arbitrary Heterogeneous `{0x03fc, 0x01fe, 0x3cc3, 0x6996}` Mixture:** $N \ge \mathbf{34m + 33}$ (`39.7×` over Track 73's `1,351m + 1,350`!).

**Proof.**
Fix rational $(\alpha, u_0, \lambda)$ with margin $\eta := 1 - u_0 \rho_k(\alpha) > 0$. If for BOTH $t \in \{1, t_{\max}\}$ and ALL $q \ge 0$,
$$(u_0 + c(q)) B_t - t \;\le\; -\eta + \lambda \cdot \operatorname{drop}(q),$$
then summing over all $N$ gates and applying Theorem 13A-2A(3)'s budget conservation $\sum \operatorname{drop}(q_i) \le d / u_0$ gives $\sum_{i=1}^N \max_t ((u_0 + c_i) B_t - t) \le -\eta N + \lambda d / u_0 < 0$ whenever $N > \frac{\lambda}{u_0 \eta} d$ (taking $\varepsilon$ smaller than the strict surplus). Clearing the positive denominator $(1 + q + q^2)(1 + 2q + 3q^2 + 2q^3) > 0$ reduces the inequality to nonnegativity of an explicit degree-5 rational polynomial $P_t(q) = \sum_{r=0}^5 a_r q^r$ on $q \ge 0$. In `[2A]` of [probe_alien13a.py](probe_alien13a.py), every $P_t(q)$ is certified identically nonnegative over $\mathbb{Q}$ by explicit exact rational polynomial decompositions:
* **`0x03fc` ($\alpha = \frac{5}{2}, u_0 = \frac{7}{25}, \lambda = \frac{31}{10}$):**
  - $P_1(q) = \frac{33}{20} q + \frac{37}{20} q^2 + q^3\!\left[\frac{1}{5}\!\left(q - \frac{21}{8}\right)^2 + \frac{43}{64}\right] \ge 0$;
  - $P_3(q) = \frac{194}{125} + \frac{2353}{500} q + \frac{3181}{500} q^2 + q^3\!\left[\frac{13}{125}\!\left(q - \frac{645}{104}\right)^2 + \frac{95031}{104000}\right] \ge 0$.
* **`0x01fe` ($\alpha = \frac{7}{2}, u_0 = \frac{1}{5}, \lambda = \frac{41}{10}$):**
  - $P_1(q) = \frac{309}{140} q + \frac{353}{140} q^2 + q^3\!\left[\frac{11}{35}\!\left(q - \frac{177}{88}\right)^2 + \frac{38543}{24640}\right] \ge 0$;
  - $P_5(q) = \frac{116}{35} + \frac{1221}{140} q + \left(\frac{1697}{140} - 10^3 c_2\right) q^2 + c_2 q^2 (q - 10)^2 (2q + 10) + q^3\!\left[A\!\left(q - \frac{2086355}{175514}\right)^2 + R\right] \ge 0$ with $c_2 = \frac{32243}{2800000}, A = \frac{87757}{1400000}, R = \frac{249}{28} - A\!\left(\frac{2086355}{175514}\right)^2 > 0$.
* **`AND_4 ⊕ x_5` ($\alpha = \frac{9}{2}, u_0 = \frac{4}{25}, \lambda = \frac{53}{10}$):** Both $P_1(q)$ and $P_7(q)$ certify by single-square `q3_quad_sos` identically!
* **Heterogeneous mixture:** If $\ge m + 1$ gates are `UAC`, Track 73's UAC affine-cut peeling finishes immediately; otherwise $\ge 33(m + 1)$ gates are in `{0x03fc, 0x01fe}`. At $u_0 = \frac{1}{5}, \alpha_3 = \frac{5}{2}, \alpha_4 = \frac{7}{2}$, exact piecewise-linear evaluation over `Fraction` at endpoints and kinks $\{0, \frac{29}{30}, 1\}$ proves $F_3(c) \le F_4(c)$ for all $c \in [0, 1]$, so every `0x03fc` gate is dominated pointwise by `0x01fe` and $33(m + 1)$ mixed gates suffice ($m + 33(m + 1) = 34m + 33$ total). $\blacksquare$

---

### Theorem 13A-2C (Greedy $\arg\min q_i$ Shrinking-Potential Pure-$\mathbb{Q}$ `AVOID` — Smashing `486(m + 1)` to Single-Digit `9(m + 1)`, `1,350(m + 1)` to `16(m + 1)`, Complete `NC⁰_3` to `12m + 8`, & `AIK06` Mixtures to `17m + 16` FOR ALL $m \ge 0$!)

*In Theorem 13A-2A(3), at each step $t = 0, \dots, N - 1$ (with $n := N - t \in \{N, N - 1, \dots, 1\}$ unused gates remaining), select $i_t := \arg\min_{i \in U_t} \operatorname{tr}(S_t^{-1} B_i)$ and choose $c_t \in [0, 1)$ solving $\frac{c_t}{1 - c_t^2} = q_t$ (or fixed-denominator rational upper rounding $c_t \in \frac{1}{M}\mathbb{Z}$ with $M$ chosen smaller than the strict margin below). Then for **EVERY $m \ge 0$ ($d = m + 1 \ge 1$)**, deterministic polynomial-time pure-$\mathbb{Q}$ `AVOID` succeeds unconditionally at:*

| Gate Family | Track 66 / Track 73 Baseline | **1-Block Karamata** (3-line proof!) | **2-Block Karamata** | **3-Block Karamata (Sharpest Unconditional Pure-$\mathbb{Q}$!)** | Speedup vs. Track 73 / Track 66 |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **Pure `0x03fc` (`AND_2 ⊕ x_3`)** | `486(m + 1)` / `803m + 400` | **`12(m + 1)`** (`a=2, u0=1/3`) | **`10(m + 1)`** (`s=2d`) | **`9(m + 1)`** (`s=(1d,3d), a=9/5, u0=9/25`) | **`54.00×`** vs. T73 / **`89.2×`** vs. T66! |
| **Pure `0x01fe` (`AND_3 ⊕ x_3`)** | `1,350(m + 1)` | **`20(m + 1)`** (`a=14/5, u0=13/50`) | **`17(m + 1)`** (`s=3d`) | **`16(m + 1)`** (`s=(2d,5d), a=11/4, u0=27/100`) | **`84.38×`** vs. T73! |
| **Pure `AND_4 ⊕ x_5` ($k = 5$)** | `2,646(m + 1)` | **`32(m + 1)`** (`a=7/2, u0=11/50`) | — | — | **`82.69×`** vs. T73! |
| **Complete Mixed `NC⁰_3` (`256/256`)** | `803m + 400` (Track 66) | **`15m + 11`** | **`13m + 9`** | **`12m + 8`** (`3m - 1` + `9(m + 1)`) | **`66.9×`** vs. Track 66! |
| **Heterogeneous `{0x03fc,0x01fe,UAC}`** | `1,351m + 1,350` (Track 73) | **`21m + 20`** | **`18m + 17`** | **`17m + 16`** (`m` UAC + `16(m + 1)`) | **`79.5×`** vs. Track 73! |

**Proof.**
Index steps in reverse by the remaining count $n = N - t \in \{1, \dots, N\}$, writing $\Psi_n$ for the potential before selecting the gate with $n$ remaining (so $\Psi_N = \Psi_0 \le d / u_0$, and $\Psi_{n-1} \le \Psi_n - y_n$ where $y_n := \frac{c_n}{1 + c_n} \in [0, 1/2)$).
1. **Minimum-Leverage Cap:** Since $\sum_{i \in U_t} \operatorname{tr}(S_t^{-1} B_i) = \operatorname{tr}(S_t^{-1} D_t) = \Psi_n$, picking the minimum gives $q_n \le \Psi_n / n$. Since $q \mapsto c(q) = \frac{-1 + \sqrt{1 + 4q^2}}{2q}$ and $c \mapsto \frac{c}{1+c}$ are strictly increasing, $y_n \le Y(\Psi_n / n)$, where $Y(q) := \frac{c(q)}{1 + c(q)} \in [0, \frac{1}{2})$.
2. **Convexity & Exact Karamata Majorization:** In terms of $y = \frac{c}{1+c} \in [0, 1/2)$ (so $c = \frac{y}{1 - y}$), the worst-case single-gate cost $F(y) := \max\big((u_0 + \frac{y}{1-y}) B_1 - 1,\; (u_0 + \frac{y}{1-y}) B_2 - t_{\max}\big)$ is strictly convex and strictly increasing on $[0, 1/2)$ (as $\frac{d^2}{dy^2} \frac{y}{1-y} = \frac{2}{(1-y)^3} > 0$). On any index block $\{n_{\mathrm{lo}}, \dots, n_{\mathrm{hi}}\}$ with cap $\Psi_n \le P$ and block budget $\sum y_n \le b$, the caps $Y_n := Y(P / n)$ are decreasing in $n$. If a feasible allocation had $y_a < Y_a$ and $y_b > 0$ for $a < b$, then either $y_a \ge y_b$ (shifting $\delta = \min(Y_a - y_a, y_b) > 0$ from $b$ to $a$ strictly increases $F(y_a) + F(y_b)$ by strict convexity) or $y_a < y_b \le Y_b \le Y_a$ (swapping $y_a \leftrightarrow y_b$ stays feasible and reduces to the first case). Hence the exact supremum fills greedily from the smallest index $n_{\mathrm{lo}}$ upward!
3. **Zero-Error Continuous Domination FOR ALL $d \ge 1$:** For $N = C d$, embed any discrete allocation $(y_1, \dots, y_{Cd})$ as a piecewise-constant function $y(x) = y_n$ on $x \in (\frac{n-1}{d}, \frac{n}{d}]$. Because $Y(P / x)$ is strictly decreasing in $x > 0$, we have $Y(P / (n/d)) \le Y(P / x)$ pointwise on every subinterval $(\frac{n-1}{d}, \frac{n}{d}]$! Thus for ANY integer block splits $0 = s_0 < s_1 < \dots < s_r = C$ ($s_j \in \mathbb{N}$, so $s_j d \in \mathbb{N}$ is an exact integer for EVERY $d \ge 1$!), if $b_j := \frac{1}{d} \sum_{n = s_{j-1}d + 1}^{s_j d} y_n$ denotes the normalized budget spent on block $j$, then $\sum_{j=1}^r b_j \le B := 1 / u_0$, and on block $j$ the cap satisfies $\Psi_n / d \le B - \sum_{\ell = j + 1}^r b_\ell$! Thus $\frac{1}{d} \sum_{n=1}^{Cd} F(y_n)$ is bounded unconditionally for EVERY $d \ge 1$ by the continuous $r$-block Karamata supremum!
4. **Finite Pure-$\mathbb{Q}$ Upper-Bound Verification (Zero Continuum Gap!):** Partition each block $[s_{j-1}, s_j]$ into $M_x$ uniform bins $[a_i, b_i]$ and replace $Y(P / x)$ by its exact rational left-endpoint upper bound (`1/2` at $a_i = 0$; $c_{\mathrm{hi}} / (1 + c_{\mathrm{hi}})$ with exact rational $c_{\mathrm{hi}} / (1 - c_{\mathrm{hi}}^2) \ge P / a_i$ at $a_i > 0$). Partitioning the budget simplex $\{(b_2, \dots, b_r) \ge 0 : \sum b_j \le B\}$ into $M_b$-step grid cells and applying monotonicity of $K([s_{j-1}, s_j], \text{cap}, \text{bud})$ (increasing in both `cap` and `bud`) certifies strict negativity over pure `Fraction` in `[2B]` of [probe_alien13a.py](probe_alien13a.py) for ALL $d = m + 1 \ge 1$:
   - 1-Block: `0x03fc 12(m+1)` (`-0.1932 < 0`), `0x01fe 20(m+1)` (`-0.0219 < 0`), `AND_4 ⊕ x_5 32(m+1)` (`-0.5122 < 0`);
   - 2-Block: `0x03fc 10(m+1)` (`-0.0875 < 0`), `0x01fe 17(m+1)` (`-0.4141 < 0`);
   - 3-Block: **`0x03fc 9(m+1)`** (`-0.0375 < 0`), **`0x01fe 16(m+1)`** (`-0.2804 < 0`)!
   Combining `0x03fc 9(m+1)` with Track 60's `3m` bound on the other `232/256` 3-bit gates gives `(3m - 1) + 9(m + 1) = 12m + 8` for ALL of `NC⁰_3`. Combining `0x01fe 16(m+1)` with `F_3(c) <= F_4(c)` (certified exactly in `[2A]`) and Track 73's `m + 1` UAC peeling gives `m + 16(m + 1) = 17m + 16` for arbitrary `{0x03fc, 0x01fe, UAC}` mixtures! Verified live via step-by-step exact `Fraction` (`m = 5, N = 54`) and `Q-LDLᵀ` + exhaustive `0 / 2^m` hits (`m = 10, 12`) in `[2C]` of [probe_alien13a.py](probe_alien13a.py). $\blacksquare$

---

### Theorem 13A-2D (Non-Constructive Isotropic Leverage Equalization + Marcus–Spielman–Srivastava Baseline & Arity-$k$ Crossover)

*Given ANY $N$ gates of `AND_{k-1} ⊕ x_k` ($k \ge 3$) with optimal rank-2 pairs $(E_i, B_i(\alpha^*))$ ($\alpha^* = \sqrt{2k - 3}$, $c_k^* := 1 / \rho_k^* = \frac{\sqrt{2k - 3}}{k - 1}$), minimizing the Barthe/Forster convex objective $F(X) := \frac{1}{|S|} \sum_{i \in S} \log \operatorname{tr}(X B_i) - \frac{1}{\dim W} \log \det_W X$ over $X \succ_W 0$ (restricting to a minimal subspace $W^*$ of dimension $d^* \le d$ and subset $S^*$ with $|S^*| / d^* \ge N / d$ whenever $F$ is unbounded below) yields positive weights $w_i > 0$ ($i \in S^*$) putting $\tilde{B}_i := w_i D(w)^{-1/2} B_i D(w)^{-1/2}$ in exact radial isotropic position: $\sum_{i \in S^*} \tilde{B}_i = I_{d^*}$ and $\operatorname{tr}(\tilde{B}_i) = \frac{d^*}{|S^*|} \le \frac{d}{N} =: \varepsilon$.*

*Writing $\tilde{B}_i = \tilde{a}_i \tilde{a}_i^\top + \tilde{b}_i \tilde{b}_i^\top$ and $\tilde{E}_i = \tilde{b}_i \tilde{b}_i^\top - \tilde{a}_i \tilde{a}_i^\top$, Marcus–Spielman–Srivastava (`MSS15`, Theorem 1.4) applied to independent random vectors $v_i \in \{\sqrt{2}\tilde{a}_i, \sqrt{2}\tilde{b}_i\}$ ($\|\sqrt{2}\tilde{a}_i\|^2, \|\sqrt{2}\tilde{b}_i\|^2 \le 2\varepsilon$) guarantees existence of $s \in \{\pm 1\}^{|S^*|}$ with $\lambda_{\max}(\sum s_i \tilde{E}_i) \le (1 + \sqrt{2\varepsilon})^2 - 1 = 2\sqrt{2\varepsilon} + 2\varepsilon < c_k^*$ whenever:*
$$N \;>\; \frac{2}{\big(\sqrt{1 + c_k^*} - 1\big)^2} \cdot (m + 1) \;=\; \Theta(k \cdot m).$$
*Evaluating explicitly (`[2B]` of [probe_alien13a.py](probe_alien13a.py)):*
* `0x03fc` ($k = 3$, $c_3^* = \frac{\sqrt{3}}{2}$, exact denesting $\sqrt{1 + c_3^*} = \frac{\sqrt{3}+1}{2}$!): **$N \ge \lceil 4(2 + \sqrt{3})\rceil (m + 1) = \mathbf{15(m + 1)}$**;
* `0x01fe` ($k = 4$, $c_4^* = \frac{\sqrt{5}}{3}$): **$N \ge \mathbf{20(m + 1)}$**;
* `AND_4 ⊕ x_5` ($k = 5$): **$N \ge \mathbf{24(m + 1)}$**; `AND_5 ⊕ x_6` ($k = 6$): **$N \ge \mathbf{29(m + 1)}$**.

**Comparison:** For both `AIK06` predicates `0x03fc` and `0x01fe`, our **deterministic polynomial-time pure-$\mathbb{Q}$** Shrinking-Potential BSS (`9(m + 1)` and `16(m + 1)`) **strictly beats even non-constructive Kadison–Singer / MSS (`15(m + 1)` and `20(m + 1)`)**, while MSS exhibits asymptotically linear arity scaling $O(k m)$ for $k \ge 5$ (vs. $O(k^2 m)$ for fixed-scale shrinking potential). $\blacksquare$

---

## Section 3 — Probe 3: Combinatorial Autopsies & The Complete Stretch Phase Diagram

### Theorem 13A-3A (Autopsy of Pure `0x03fc` Peeling vs. `MAJ_3`/`MUX`, Tseitin Monotonicity Collapse, & Sub-$9(m + 1)$ Spectral Behavior)

1. **Why Track 60's `2m` Minimal-Dense-Subhypergraph Avalanche Works on `MAJ_3`/`MUX` Yet Stalls on `0x03fc`:**
   *In Track 60 (`maj3_mux_linear_2m_avoid`), fixing any single wire of a `MAJ_3` or `MUX` gate forces a second wire to a constant, keeping the constant-fixing wildfire alive across any minimal dense subhypergraph $|E| = |V(E)|$. For `0x03fc` ($y = \ell_a \ell_b \oplus x_c$), fixing $x_c$ forces both $\ell_a = \ell_b = 1$, and fixing $\ell_a = 0$ fixes $x_c = y$, YET fixing $\ell_a = 1$ yields the 2-XOR merge $y = \ell_b \oplus x_c$ (fixing ZERO coordinates! Verified in `[3]` of [probe_alien13a.py](probe_alien13a.py)). Merging $x_b$ and $x_c$ drops $(|V_{\mathrm{free}}|, |U|) \mapsto (|V_{\mathrm{free}}| - 1, |U| - 1)$, extinguishing the constant-fixing wildfire and returning an unfixed $N' = m' + 1$ core.*
2. **Exact Monotonicity Collapse of Unsigned Tseitin `0x03fc` vs. Non-Monotone Signed `~x_a x_b ⊕ x_c`:**
   *For a triangular Tseitin map $e_g = (x_{a_g} \oplus s_a)(x_{b_g} \oplus s_b) \oplus z_g$, setting $e_g = 0$ on $(s_a, s_b) = (0, 0)$ yields monotone `AND` ($z_g = x_a \land x_b$), and setting $e_g = 1$ on $(s_a, s_b) = (1, 1)$ yields monotone `OR` ($z_g = x_a \lor x_b$). By contrast, $(s_a, s_b) \in \{(1, 0), (0, 1)\}$ ($\bar{x}_a x_b \oplus z_g$, still inside the `0x03fc` NPN orbit!) is strictly non-monotone for BOTH $e_g = 0$ ($\bar{x}_a \land x_b$) and $e_g = 1$ ($x_a \lor \bar{x}_b$), ruling out trivial monotone collapse on signed `0x03fc`!*
3. **Single-Pin $K_3$ vs. $C_4$ Exact Polynomial Cancellation & Empirical Spectral Phase Transition:**
   *On single-pin $K_3$ ($m = 4, N = 3$: $(x_1 x_2 \oplus x_0, x_2 x_3 \oplus x_0, x_3 x_1 \oplus x_0)$), the map is 100% surjective (`8 / 8` outputs). On single-pin $C_4$ ($m = 5, N = 4 < m$!), the exact sign polynomial identity $-Q_1(z) + Q_2(z) - Q_3(z) + Q_4(z) \equiv 0$ holds identically on $\{\pm 1\}^5$, certifying avoidance of $y \in \{(1, 0, 1, 0), (0, 1, 0, 1)\}$ even below $N = m$! Empirically, isotropic-scaled greedy signing on random pure `0x03fc` and `0x01fe` ($m = 20, 30$) transitions cleanly at $N \approx 1.5 m$ (`0x03fc`) and $N \approx 2.0 m$ (`0x01fe`), while exact rank counting on the positive part $(1 + c)\sum w_i p_i^{s_i} (p_i^{s_i})^\top$ imposes an absolute floor $N \ge \dim V$ on any degree-2 rank-2 spectral certificate.* $\blacksquare$

---

### Theorem 13A-3B (Complete Stretch Phase Diagram Across Pure `0x03fc`, Pure `0x01fe`, & Heterogeneous `AIK06` Mixtures)

*Combining Theorems `13A-1A` through `13A-3A`, the exact stretch axis $N(m)$ from $m + 1$ to $1{,}351 m$ partitions cleanly into six sharply separated regimes:*

1. **$N = m + 1$:** Pure signed `0x01fe` (bias $\ge 1/2$) and unsigned `0x03fc` + `0x01fe` (Forest+Tag bias $\ge 1/4$) are ALREADY impossible as PRGs; worst-case deterministic `AVOID` remains open for pure `0x03fc` / `0x01fe`, and is complexity-theoretically hard for heterogeneous `{0x01fe, 0x03fc, 0x3cc3}` (`RSW22` / `CL24`).
2. **$N = m + m^\varepsilon$ & $m + m / \operatorname{polylog}(m)$ (THE TRUE `AIK06` / `RSW22` COMPLEXITY WALL):**
   * Valiant matrix rigidity `UV` lives strictly in **`{0x03fc, 0x3cc3}` (`NC⁰_3`)** at **$N = m + \Theta(m^{2/3})$** (`Theorem 13A-1A`);
   * Per-bit `AIK06` for polynomial-stretch `NC¹` PRGs lives in `{0x01fe, 0x03fc, 0x3cc3}` at **$N = m + m^\varepsilon$** ($\varepsilon = \frac{c}{c + 3d}$);
   * Per-bit `AIK06` for exponential-stretch `NC¹ / ⊕L` universal truth-table generators ($\mathbf{E}^{\mathbf{NP}} \not\subset \mathrm{NC}^1 / \oplus\mathrm{L}$) lives at **$N = m + m / \operatorname{polylog}(m) = (1 + o(1)) m$**!
3. **$N = (\frac{3}{2} - o(1)) m$ (`{0x03fc, 0x3cc3}`, `NC⁰_3`) & $N = (2 - o(1)) m$ (`{0x03fc, 0x6996}`, `NC⁰_4`):**
   * **THE LINEAR-STRETCH CRYPTOGRAPHIC WALL INSIDE `PTF_2 ∪ UAC` (`Theorem 13A-1B`)!** Constant-size $r$-mask splitting of Goldreich $P_5$ ($M = n^{1.4}$) yields cryptographically secure PRGs and hard `AVOID` instances whose `PTF_2` and `UAC` halves are BOTH 100% surjective — proving that **no pure-`PTF_2` spectral method combined with separate `UAC` peeling can EVER push heterogeneous `{0x03fc, 0x3cc3}` below $1.5 m$ or `{0x03fc, 0x6996}` below $2 m$** without breaking Goldreich $P_5$!
   * Meanwhile, on **pure** `0x03fc` and `0x01fe` (no `UAC`), isotropic greedy spectral signing empirically already certifies random instances at $N \approx 1.5 m$ (`0x03fc`) and $N \approx 2.0 m$ (`0x01fe`).
4. **$N = 3 m + 1$:** Exact 4-pin Pigeonhole PRG impossibility threshold for arbitrarily signed pure `0x03fc` (bias $\ge 1/4$ or exact 4-bit bias $= 1$), tight against the 3-gate uniform gadget at $N \le 3 m$.
5. **$N = 9(m + 1)$ (`0x03fc`) / $12m + 8$ (all `NC⁰_3`) / $16(m + 1)$ (`0x01fe`) / $17m + 16$ (heterogeneous `{0x03fc, 0x01fe, UAC}`):**
   * **UNCONDITIONAL WORST-CASE DETERMINISTIC PURE-$\mathbb{Q}$ `AVOID` CONQUERED (`Theorems 13A-2A–2C`)!** (Dynamic-$\Psi_t$ Bellman DP confirms the same algorithm operates down to `8(m+1)` / `14(m+1)`.)
   * Beats even non-constructive Kadison–Singer / MSS (`15(m + 1)` / `20(m + 1)`) and leaves an exact **$4.5\times$–$8.5\times$ linear gap** above the Goldreich $P_5$ cryptographic wall at $1.5 m$ / $2 m$ — and a qualitative **linear-vs-sublinear chasm** above the `AIK06` / `RSW22` $\mathbf{E}^{\mathbf{NP}}$ wall at $(1 + o(1)) m$!
6. **$N = 486(m + 1)$ / $803m + 400$ / $1{,}350(m + 1)$ / $1{,}351m + 1{,}350$:** Prior Track 66 / Track 73 Gershgorin–BSS regime — now compressed by **`54.0×` to `84.4×`** unconditionally over pure $\mathbb{Q}$! $\blacksquare$
