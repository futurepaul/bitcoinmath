# Alien Hunter #12C — Complete Proofs & Counterexamples (`Theorems 12C-1A..3C`)

*Companion to `ALIEN_HUNT_12C.md` and `probe_alien12c.py` (all finite witnesses, reversible circuit restorations, finite-field multipoint evaluations, and exact integer inequalities verified deterministically on CPU Core 2 with `taskset -c 2 python3 -W error -B probe_alien12c.py`).*

---

## Part 1 — Borrowed Dirty Catalysts vs. Track 67 Clean Reversible Toffoli Bounds

### Model Hierarchy for Reversible `{NOT, CNOT, Toffoli}` Circuits

For a permutation $F : \mathbb{F}_2^N \to \mathbb{F}_2^N$, consider four minimum Toffoli counts (where `NOT` and `CNOT` are free, every Toffoli has 3 distinct physical wire indices, and every gate acts uniformly across all inputs):

1. **$T_0(F)$ (Ancilla-free):** $N$ wires, $x \mapsto F(x)$ (finite iff $F$ is even for $N \ge 4$).
2. **$T_{\mathrm{clean}}(F)$ (Track 67 clean-ancilla):** $(x, 0^a) \mapsto (F(x), 0^a)$ for some $a \ge 0$ clean ancillas.
3. **$T_{\mathrm{dirty}}(F)$ (Pure borrowed dirty-catalyst):** $(x, \tau) \mapsto (F(x), \tau)$ for ALL $x \in \mathbb{F}_2^N, \tau \in \mathbb{F}_2^b$ for some $b \ge 0$ dirty wires and **zero** `0`-initialized ancillas.
4. **$T_{\mathrm{mixed}}(F)$ (Mixed clean + dirty):** $(x, 0^a, \tau) \mapsto (F(x), 0^a, \tau)$ for ALL $x \in \mathbb{F}_2^N, \tau \in \mathbb{F}_2^b$ for some $a, b \ge 0$.

---

### Theorem 12C-1A (Four-Model Collapse & Strict Separation of Clean vs. Dirty vs. Ancilla-Free Toffoli)

1. **(Specialization Collapse — Track 67 Kills Arbitrary Borrowed Catalysts):** For every $N$-bit permutation $F$,
   $$T_{\mathrm{clean}}(F) = T_{\mathrm{mixed}}(F) \;\le\; T_{\mathrm{dirty}}(F) \;\le\; T_0(F).$$
   In particular, every clean-ancilla lower bound proved by Track 67's `two_end` prefix-span / Moore-exterior engine applies unchanged to circuits with arbitrarily many borrowed dirty catalyst wires.

2. **(Strict Separation $T_{\mathrm{clean}} < T_{\mathrm{dirty}} < T_0$ for $C^3 X$ with Arbitrarily Many Dirty Catalysts):**
   Let $C^3 X : \mathbb{F}_2^4 \to \mathbb{F}_2^4$ map $(x_1, x_2, x_3, y) \mapsto (x_1, x_2, x_3, y \oplus x_1 x_2 x_3)$. Then for arbitrarily many dirty catalyst wires $b \ge 0$,
   $$T_{\mathrm{clean}}(C^3 X) = 3 \;<\; 4 = T_{\mathrm{dirty}}(C^3 X) \;<\; \infty = T_0(C^3 X).$$

3. **(Strict Separation Even on an Even Permutation $C^3 X^{(2)}$ with $T_0 < \infty$):**
   Let $C^3 X^{(2)} : \mathbb{F}_2^5 \to \mathbb{F}_2^5$ map $(x_1, x_2, x_3, y_1, y_2) \mapsto (x_1, x_2, x_3, y_1 \oplus x_1 x_2 x_3, y_2 \oplus x_1 x_2 x_3)$. Then $C^3 X^{(2)} \in A_{32}$ is even and satisfies
   $$T_{\mathrm{clean}}(C^3 X^{(2)}) = 3 \;<\; 4 = T_{\mathrm{dirty}}(C^3 X^{(2)}) = T_0(C^3 X^{(2)}).$$

4. **(General Multi-Controlled NOT $C^m X$, $m \ge 3$):**
   $T_0(C^m X) = \infty$, $T_{\mathrm{clean}}(C^m X) \le 2m - 3$ (with $m - 2$ clean ancillas), $T_{\mathrm{dirty}}(C^m X) \le 4m - 8$ (with $m - 2$ dirty wires, Barenco Lemma 7.2), and even with a **single** dirty wire (borrowing input controls as dirty catalysts, Barenco Lemma 7.3), $T_{\mathrm{dirty}, 1}(C^m X) \le 8m - 24$ for $m \ge 5$ (and exact verified counts for $C^4 X$: $2$-clean $= 5$, $1$-clean borrowing $x_0$ $= 6$, $2$-dirty $= 8$, $1$-dirty borrowing $x_0$ $= 10$).

#### Proof

**Part (1).** Any clean circuit with $a$ clean ancillas is a mixed circuit with $b = 0$, giving $T_{\mathrm{mixed}}(F) \le T_{\mathrm{clean}}(F)$. Conversely, restricting any mixed circuit $(x, 0^a, \tau) \mapsto (F(x), 0^a, \tau)$ to the slice $\tau := 0^b$ yields a clean circuit with $a + b$ clean ancillas and the exact same Toffoli count (`Track67Circuit.borrowed_mixed`), giving $T_{\mathrm{clean}}(F) \le T_{\mathrm{mixed}}(F)$. Pure dirty circuits are mixed circuits with $a = 0$, and ancilla-free circuits are dirty circuits with $b = 0$, giving $T_{\mathrm{mixed}}(F) \le T_{\mathrm{dirty}}(F) \le T_0(F)$.

**Part (2).**
- *$T_0(C^3 X) = \infty$:* $C^3 X$ swaps $(1, 1, 1, 0) \leftrightarrow (1, 1, 1, 1)$ and fixes the other $14$ states, a single transposition (odd permutation). For $N \ge 4$, every `NOT`, `CNOT`, and `Toffoli` gate acts as an even permutation on $\mathbb{F}_2^N$ ($2^{N-1}$, $2^{N-2}$, and $2^{N-3}$ disjoint transpositions respectively), so the generated group is contained in $A_{2^N}$ and excludes $C^3 X$.
- *$T_{\mathrm{clean}}(C^3 X) = 3$:* Upper bound with 1 clean ancilla $a$: `CCX(x1, x2, a); CCX(a, x3, y); CCX(x1, x2, a)`. Lower bound: let $V_k = \mathrm{aff}(\text{wires after Toffoli } k)$. For a 2-Toffoli clean circuit, $V_1$ has $\max\deg \le 2$ and $V_2 = V_{\mathrm{final}} = \mathrm{aff}(x_1, x_2, x_3, y + x_1 x_2 x_3)$ contains the degree-3 monomial $x_1 x_2 x_3$, so Toffoli #2 must multiply a control $u \in V_1$ of degree $2$ by another control $v \in V_1$. Because Toffoli #2 leaves its control wire $u$ unchanged, $u \in V_2 = V_{\mathrm{final}}$ — impossible since every element of $V_{\mathrm{final}}$ has degree $0$, $1$, or $3$ (never $2$).
- *$T_{\mathrm{dirty}}(C^3 X) \le 4$:* With 1 dirty wire $\tau$: `CCX(x1, x2, tau); CCX(tau, x3, y); CCX(x1, x2, tau); CCX(tau, x3, y)` maps $y \mapsto y \oplus (\tau \oplus x_1 x_2) x_3 \oplus \tau x_3 = y \oplus x_1 x_2 x_3$ and restores $\tau \mapsto \tau$ for all $(x, y, \tau) \in \mathbb{F}_2^5$.
- *$T_{\mathrm{dirty}}(C^3 X) \ge 4$ (arbitrary $b \ge 0$ dirty wires):* Suppose for contradiction a 3-Toffoli pure dirty circuit on $M = 4 + b$ wires computes $(x, y, \tau) \mapsto (x, y + x_1 x_2 x_3, \tau)$. Let $V_k = \mathrm{aff}(\text{wires after Toffoli } k) \subset \mathbb{F}_2^{\mathbb{F}_2^M}$; since every circuit prefix is a bijection on $\mathbb{F}_2^M$, $\dim V_k = M + 1$ for all $k \in \{0, 1, 2, 3\}$.
  - Write $V_0 = \mathrm{aff}(e_1, \dots, e_M)$, where $e_1, \dots, e_M$ are the wire functions immediately **before** Toffoli #1 (a basis of $\mathrm{lin}(x, y, \tau)$ up to constants, since there are **no** `0`-ancillas!). Without loss of generality, Toffoli #1 targets wire $1$ with toggle $p_1 = a_1 b_1$, where $a_1, b_1 \in \mathrm{aff}(e_2, \dots, e_M)$ (controls are distinct from target!).
  - If $\deg(p_1) \le 1$, then $V_1 = V_0$, reducing to a 2-Toffoli clean circuit (on $\tau = 0^b$), contradiction. Thus $\deg_2(p_1) \ne 0$, and $p_1$ has **zero** $e_1$-dependence.
  - Immediately after Toffoli #1, the wires are $(e_1 + p_1, e_2, \dots, e_M)$. Every element of $V_1$ therefore has the form $\lambda_1(e_1 + p_1) + L$, where $\lambda_1 \in \mathbb{F}_2$ and $L \in \mathrm{aff}(e_2, \dots, e_M)$.
  - Toffoli #3 cannot be the first gate to create a degree-3 function: if $\max\deg(V_2) \le 2$, then Toffoli #3 must use a degree-2 control wire $u \in V_2$, which remains unchanged in $V_3 = V_{\mathrm{final}} = \mathrm{aff}(x_1, x_2, x_3, y + x_1 x_2 x_3, \tau)$, impossible since $V_{\mathrm{final}}$ contains **no** nonzero degree-2 polynomial.
  - Hence Toffoli #2 must produce $p_2 = u \cdot v$ ($u, v \in V_1$) with $\deg(p_2) = 3$. Writing $u = \lambda_1(e_1 + p_1) + L$ and $v = \mu_1(e_1 + p_1) + K$ with $L, K \in \mathrm{aff}(e_2, \dots, e_M)$, at least one of $\lambda_1, \mu_1$ is $1$ (otherwise $\deg(p_2) \le 2$):
    - *Case 1 ($\lambda_1 = 1, \mu_1 = 0$):* $p_2 = (e_1 + L + p_1) K = e_1 K + L K + p_1 K$. Since $\deg(p_2) = 3$ and $\deg(e_1 K + LK) \le 2$, we must have $\deg(p_1 K) = 3$, hence $K^{\mathrm{lin}} \ne 0$. The homogeneous degree-2 part of $p_2$ is $e_1 K^{\mathrm{lin}} + \text{(terms free of } e_1\text{)}$.
    - *Case 2 ($\lambda_1 = \mu_1 = 1$):* By Boolean idempotence ($e_1^2 = e_1$, $p_1^2 = p_1$),
      $$p_2 = (e_1 + L + p_1)(e_1 + K + p_1) = e_1(1 + L + K) + p_1(1 + L + K) + LK.$$
      Since $\deg(p_2) = 3$, we must have $(1 + L + K)^{\mathrm{lin}} \ne 0$. Setting $H := 1 + L + K \in \mathrm{aff}(e_2, \dots, e_M)$, the homogeneous degree-2 part of $p_2$ is again $e_1 H^{\mathrm{lin}} + \text{(terms free of } e_1\text{)}$.
  - In **both** cases, $\deg_2(p_2)$ has a **nonzero** $e_1$-component, whereas $\deg_2(p_1) \ne 0$ has **zero** $e_1$-component. Hence $\deg_2(p_1)$ and $\deg_2(p_2)$ are linearly independent in $\Lambda^2(\mathbb{F}_2^M)$!
  - Let $\pi : V_2 \to \mathbb{F}_2[e_1, \dots, e_M] / \mathrm{aff}(e_1, \dots, e_M)$ be the quotient projection. Since $V_2$ contains both $e_1 + p_1$ (wire $u$ or a linear combination preserving $p_1$, as Toffoli #2 cannot overwrite both controls) and the target wire carrying $p_2$, $\mathrm{im}(\pi) = \mathrm{span}([p_1], [p_2])$ has dimension $2$ (as $\deg(p_1) = 2 \ne 3 = \deg(p_2)$). By rank-nullity,
    $$\dim(V_2 \cap \mathrm{aff}) = \dim(V_2) - 2 = (M + 1) - 2 = M - 1.$$
  - Every element $g \in V_2 \cap V_{\mathrm{final}}$ has $\deg_2(g) = 0$ (since every element of $V_{\mathrm{final}}$ has zero degree-2 homogeneous part). Writing $g \equiv \alpha_1 p_1 + \alpha_2 p_2 \pmod{\mathrm{aff}}$, linear independence of $\deg_2(p_1)$ and $\deg_2(p_2)$ forces $\alpha_1 = \alpha_2 = 0$, so $V_2 \cap V_{\mathrm{final}} \subseteq V_2 \cap \mathrm{aff}$, giving $\dim(V_2 \cap V_{\mathrm{final}}) \le M - 1$.
  - On the other hand, Toffoli #3 modifies only $1$ physical wire, fixing the affine span of the other $M - 1$ linearly independent wires and the constant $1$, so $\dim(V_2 \cap V_{\mathrm{final}}) \ge M$. Contradiction ($M \le M - 1$)!

**Part (3).** Conjugating $C^3 X^{(2)}$ by the single free `CNOT(y1 -> y2)` transforms $C^3 X^{(2)}$ into $C^3 X \otimes \mathrm{id}_1$, which is literally $C^3 X$ with 1 dirty wire $y_1 \oplus y_2$. By Part (2), $T_{\mathrm{clean}}(C^3 X^{(2)}) = T_{\mathrm{clean}}(C^3 X) = 3$, and $T_0(C^3 X^{(2)}) \ge T_{\mathrm{dirty}}(C^3 X^{(2)}) = T_{\mathrm{dirty}}(C^3 X) = 4$, matched by the 4-Toffoli ancilla-free circuit borrowing $y_1 \oplus y_2$ as a dirty catalyst. $\blacksquare$

---

### Remark on OpenAI's Borrowed-Catalyst `Tag(h, h)` Gates (`ET24` §§8–10, 15) vs. Track 67

In `euclidean_tensors_nov24.txt` §§8–10 & §15, OpenAI's borrowed-catalyst wires are **NOT** exact reversible Toffoli circuits: a trivalent bit network $X$ approximates $f = \mathrm{Tag}(h, w)$ with gap $D$ on an ordered Euclidean frame $\{0, \pm e_1, \dots, \pm e_k\}$ iff
$$H(X - f \otimes I_X) \le h_X - D \qquad (\text{ET24 Eq. (8.1)}),$$
where $I_X$ is the identity tensor on catalyst pairs from $-e_j$ to $+e_j$ and $h_X = 2\sum_j b_j$ is its through price. Terms that save on catalyst transport are **pruned into the spectral error** (`ET24` §10), and catalyst ports are spliced along grid lines of a lens (`ET24` Lemma 15.2–15.3) to amortize boundary cost across $g^k$ copies. Because Track 67 demands **exact zero-error** restoration ($X = f \otimes I_X$ identically), `Track67Circuit.borrowed_mixed` immediately eliminates all catalyst savings in the exact model.

---

### Theorem 12C-1B (5-Line `2N - 3` Clean Reversible Lower Bound via $\mathbb{F}_{2^N}$ Inversion Degree–Order Duality)

Let $N \ge 3$ and let $\mathrm{Inv}_N : \mathbb{F}_{2^N} \to \mathbb{F}_{2^N}$ be the finite-field inversion permutation $\mathrm{Inv}_N(0) = 0$ and $\mathrm{Inv}_N(x) = x^{-1} = x^{2^N - 2}$ for $x \ne 0$.

1. **(Exact Univariate Frobenius Degree–Order Duality):** Expand any Boolean function $f : \mathbb{F}_{2^N} \to \mathbb{F}_2$ uniquely as $f(x) = \sum_{e=0}^{2^N - 1} c_e x^e \in \mathbb{F}_{2^N}[x]$, and let $g(y) := f(\mathrm{Inv}_N(y))$. Then:
   - $\deg_{\mathrm{ANF}}(f) = \max\{\mathrm{hw}(e) : 0 \le e \le 2^N - 1,\; c_e \ne 0\}$ (where $\mathrm{hw}(e)$ is the binary Hamming weight of $e$).
   - If $c_{2^N - 1} = 1$ (odd Hamming weight), then $\deg_X(f) = \deg_Y(f) = N$.
   - If $c_{2^N - 1} = 0$ (even Hamming weight) and $f$ is nonconstant, then defining the univariate Frobenius order $\mathrm{ord}_{\mathbb{F}_{2^N}}(f) := \min\{\mathrm{hw}(e) : 1 \le e \le 2^N - 2,\; c_e \ne 0\}$, we have
     $$\deg_Y(f) = N - \mathrm{ord}_{\mathbb{F}_{2^N}}(f) \qquad \text{and} \qquad \deg_X(f) + \deg_Y(f) \ge N.$$
2. **(Unconditional `2N - 3` Bound for All $N \ge 3$):** For all $j, k \ge 0$ with $j + k = N - 3$, `Separated(Inv_N, j, k)` holds, and consequently every clean (or borrowed-dirty-catalyst) Toffoli circuit computing $\mathrm{Inv}_N$ satisfies
   $$\dim W \ge 3N - 2, \qquad T_{\mathrm{clean}}(\mathrm{Inv}_N) \ge 2N - 3.$$
3. **(Extremality & Even-Parity Subtlety):** No permutation on $\mathbb{F}_2^N$ can satisfy $\deg_X(f) + \deg_Y(f) \ge N + 1$ for all nonconstant $f$ (take $f(x) = x_1$, which is balanced so $\deg_Y(x_1) \le N - 1$). Furthermore, $\mathrm{Inv}_N$ is always an odd permutation ($2^{N-1} - 1$ transpositions); modifying it to the even permutation $\mathrm{Inv}'_N$ by swapping $0 \leftrightarrow 1$ preserves $\min(\deg_X + \deg_Y) = 4$ at $N = 4$, **but** drops $\deg_X + \deg_Y$ to $N - 1$ for every odd $N \ge 3$ on $f(x) = \mathrm{tr}(x)$ (since $\mathbf{1}_{x \in \{0, 1\}} = \sum_{e=0}^{2^N-2} x^e$ cancels all weight-$(N-1)$ terms of $\mathrm{tr}(x^{-1})$).

#### Proof

**Part (1).** Choosing any $\mathbb{F}_2$-basis $\alpha_0, \dots, \alpha_{N-1}$ of $\mathbb{F}_{2^N}$, the Moore/Frobenius matrix $(\alpha_j^{2^i})_{0 \le i, j < N}$ is invertible over $\mathbb{F}_{2^N}$, so the coordinate monomials $\prod_{j \in S} x_j$ of degree $d$ and the univariate Frobenius powers $x^e$ with $\mathrm{hw}(e) = d$ span the exact same leading graded quotient $\mathrm{RM}(d, N) / \mathrm{RM}(d - 1, N)$ over $\mathbb{F}_{2^N}$. Hence $\deg_{\mathrm{ANF}}(f) = \max\{\mathrm{hw}(e) : c_e \ne 0\}$.

Now substitute $x = y^{2^N - 2}$ into $f(x) = c_0 + \sum_{e=1}^{2^N - 2} c_e x^e + c_{2^N - 1} x^{2^N - 1}$. Since $0^{2^N - 1} = 0$ and $(y^{2^N - 2})^{2^N - 1} = y^{2^N - 1}$, the $e = 0$ and $e = 2^N - 1$ terms are fixed. For every $1 \le e \le 2^N - 2$, $(y^{2^N - 2})^e = y^{(2^N - 1) - e}$ identically on all of $\mathbb{F}_{2^N}$ (including $y = 0$, since both sides vanish at $0$). Thus
$$g(y) = c_0 + \sum_{e=1}^{2^N - 2} c_e y^{(2^N - 1) - e} + c_{2^N - 1} y^{2^N - 1}.$$
Because $e \mapsto (2^N - 1) - e$ is a bijection on $\{1, \dots, 2^N - 2\}$ satisfying $\mathrm{hw}((2^N - 1) - e) = N - \mathrm{hw}(e)$, when $c_{2^N - 1} = 0$ we immediately obtain
$$\deg_Y(f) = \max_{1 \le e \le 2^N - 2,\; c_e \ne 0} \big(N - \mathrm{hw}(e)\big) = N - \mathrm{ord}_{\mathbb{F}_{2^N}}(f).$$
Since $\mathrm{ord}_{\mathbb{F}_{2^N}}(f) \le \deg_X(f)$ whenever $f$ is nonconstant, $\deg_X(f) + \deg_Y(f) \ge N$.

*(Subtlety caught by `probe_alien12c.py`: the multivariate ANF order $\mathrm{ord}_{\mathrm{ANF}}(f)$ can be strictly smaller than $\mathrm{ord}_{\mathbb{F}_{2^N}}(f)$ because $x^3 = (\sum x_i \alpha_i)(\sum x_j \alpha_j^2)$ produces degree-1 terms via $x_i^2 = x_i$; the exact identity holds for univariate Frobenius order $\mathrm{ord}_{\mathbb{F}_{2^N}}$, not multivariate ANF order!)*

**Part (2).** By `Track67Degree.Program.degree`, any $j$-cheap function from $X$ has $\deg_X(f) \le j + 1$, and any $k$-cheap function from $Y$ has $\deg_Y(f) \le k + 1$. If $j + k = N - 3$ and $f$ is nonconstant, then $\deg_X(f) + \deg_Y(f) \le j + k + 2 = N - 1 < N$, contradicting Part (1). Applying `Track67Flags.two_end` yields $\dim W \ge N + 1 + (N + j + k) = 3N - 2$ and $T_{\mathrm{clean}}(\mathrm{Inv}_N) \ge N + j + k = 2N - 3$.

**Part (3).** Immediate from $\mathbf{1}_{x \in \{0, 1\}} = x^{2^N - 1} + (x + 1)^{2^N - 1} = \sum_{e=0}^{2^N - 2} x^e$ and $\mathrm{tr}(x^{-1}) = \sum_{i=0}^{N-1} x^{2^N - 1 - 2^i}$, which cancels all $N$ weight-$(N-1)$ terms when $N$ is odd ($\mathrm{tr}(1) = 1$). $\blacksquare$

---

### Theorem 12C-1C (Explicit Polynomial-Time Uniform Family Tripling Track 67's Excess Above `2N`)

Inside Track 67's exact 3-cycle Moore-exterior permutation architecture (`Track67Prescription.Layout`), replacing Track 67's rate-$1/8$ concatenated tag code and power-of-2 field rounding `width(r+k+2)` with an explicit high-rate Reed–Solomon + greedy binary GV concatenated tag code and exact field degree $u = r + k + 2$ yields two explicit uniform even-permutation families for **every** $N \ge 65{,}536$:

1. **Family $F_N^{(1)}$ (Zero-Stirling, Pure Track-67 `many_rows` + Weighted-Binomial Proof — `2.67×` Track 67):**
   Set $q = \lfloor N / 512 \rfloor$, $r = 3q$, $k = 11q$, $\ell = \lceil \log_2 N \rceil$, $m = \ell + 2$, inner block length $n_{\mathrm{in}} = \lceil 22m / 10 \rceil$, inner distance $d_{\mathrm{in}} = \lfloor n_{\mathrm{in}} / 8 \rfloor + 1$, outer RS rate $R_{\mathrm{out}} = 11/20$, $u = r + k + 2$. Then every clean (or borrowed-dirty-catalyst) Toffoli circuit computing $F_N^{(1)}$ satisfies
   $$T_{\mathrm{clean}}(F_N^{(1)}) \ge 2N + 8\lfloor N / 512 \rfloor - 2 = 2N + \lfloor N / 64 \rfloor - 2 \qquad (\mathbf{132{,}094}\text{ at } N = 65{,}536).$$

2. **Family $F_N^{(2)}$ (Elementary 3-Line Binomial-Mode Row Bound — Exact `3.00×` Track 67):**
   Set $q = \lfloor N / 512 \rfloor$, $r = 3q$, $k = 12q$, $\ell = \lceil \log_2 N \rceil$, $m = \ell + 2$, $n_{\mathrm{in}} = \lceil 5m / 2 \rceil$, $d_{\mathrm{in}} = \lfloor n_{\mathrm{in}} / 7 \rfloor + 1$, outer RS rate $R_{\mathrm{out}} = 29/50$, $u = r + k + 2$. Then every clean (or borrowed-dirty-catalyst) Toffoli circuit computing $F_N^{(2)}$ satisfies
   $$T_{\mathrm{clean}}(F_N^{(2)}) \ge 2N + 9\lfloor N / 512 \rfloor - 2 \qquad (\mathbf{132{,}222}\text{ at } N = 65{,}536\text{ vs. Track 67's } 131{,}454).$$

#### Proof

We verify the four `Layout` obligations (`inner_GV`, `hrows`, `hfar`, `hroom`) uniformly for all $N \ge 65{,}536$ for Family $F_N^{(2)}$ (Family $F_N^{(1)}$ is identical using $a = 7$ via $8^{88} < 7^{77} \cdot 2^{48}$ and `many_rows` with $\lfloor 512/3 \rfloor = 170$):

1. **Inner Greedy Code (`inner_GV` for ALL $m \ge 1$):** Since $d_{\mathrm{in}} - 1 = \lfloor n_{\mathrm{in}} / 7 \rfloor \le n_{\mathrm{in}} / 7$, applying the weighted binomial bound $|\mathcal{B}(n, d)| a^n \le a^d (1 + a)^n$ at $a = 6$ gives
   $$|\mathcal{B}(n_{\mathrm{in}}, d_{\mathrm{in}} - 1)| \le \left(\frac{7}{6^{6/7}}\right)^{n_{\mathrm{in}}} = 2^{n_{\mathrm{in}} H_2(1/7)}.$$
   Since $m \le \frac{2}{5} n_{\mathrm{in}}$ and the exact integer inequality $7^{35} < 6^{30} \cdot 2^{21}$ is equivalent to $H_2(1/7) < \frac{3}{5} = 1 - \frac{2}{5}$, we have $2^m \cdot |\mathcal{B}(n_{\mathrm{in}}, d_{\mathrm{in}} - 1)| < 2^{n_{\mathrm{in}}}$ for **every** $m \ge 1$. Greedy binary scanning in $O(2^{n_{\mathrm{in}}}) = \mathrm{poly}(N)$ time constructs the inner code of minimum distance $\ge d_{\mathrm{in}}$.

2. **Row Capacity (`hrows` via 3-Line Binomial-Mode Bound):** For $p = r/N$, expanding $1 = (p + (1-p))^N = \sum_{j=0}^N \binom{N}{j} p^j (1-p)^{N-j}$ and noting the mode is attained at $j = r$ yields $\binom{N}{r} \ge \frac{1}{N + 1} 2^{N H_2(r/N)}$. Since $N \ge 65{,}536 \implies q \ge 128$, we have $r / N \ge \frac{3 \cdot 128}{512 \cdot 128 + 511} = \frac{384}{66{,}047} > 0.005814$, so $H_2(r/N) > 0.051586$, while $2k/N \le 24/512 = 0.046875$. The linear surplus is $\ge 0.004711 N \ge 308.7$ bits, exceeding $\ell + 1 + \log_2(N + 1) \le 34.0$ bits for all $N \ge 65{,}536$ (verified min margin `293.75` bits across all worst-case remainders `65536..66560` and $2^p \pm 1$ up to $2^{50}$).

3. **Message Budget & Outer RS Code (`htags`, `hpt`):** By the weighted binomial bound, $|\mathrm{ball}(N, k+1)| \le 2^{N H_2((k+1)/N)}$. For all $N \ge 65{,}536$, $(k+1)/N \le \frac{12}{512} + \frac{1}{65536} = 0.0234528$, so $H_2((k+1)/N) \le 0.160215$ and
   $$\log_2 |\mathrm{Label}| \le 2k + \ell + 1 + N H_2((k+1)/N) + \log_2 3 \le 0.207090 N + \ell + 3.$$
   Setting $b := \lfloor (2k + \ell + 1 + N H_2((k+1)/N) + \log_2 3) / m \rfloor + 1$ and $L_{\mathrm{out}} := \lceil 50 b / 29 \rceil$, we have $L_{\mathrm{out}} \le \frac{50}{29} \cdot \frac{0.21 N}{\ell + 2} < 4 N \le 2^m$, so RS evaluation at $L_{\mathrm{out}}$ distinct points of $\mathbb{F}_{2^m}$ is well-defined and polynomial-time.

4. **Distance & Room (`hfar`, `hroom`):** The concatenated distance is $d_{\mathrm{out}} d_{\mathrm{in}} \ge (\frac{21}{29} b)(\frac{n_{\mathrm{in}}}{7}) = \frac{3}{29} b n_{\mathrm{in}} \ge \frac{15}{58} (m b)$. Since $m b \ge 2k + N H_2(k/N) \ge 0.2060 N$ (at worst-case remainder $N = 66{,}047$), $d_{\mathrm{out}} d_{\mathrm{in}} \ge 0.05327 N > 0.04691 N \ge 2(k + 1)$ (verified min margin `570` bits). Finally, $t_{\mathrm{hdr}} = L_{\mathrm{out}} n_{\mathrm{in}} \le \frac{50}{29} \cdot \frac{5}{2} (0.207090 N + \ell + 3 + m) + O(m + N/m) \le 0.89263 N + O(N/\log N)$, and $(k + 1) + 2(r + k + 2) \le \frac{42}{512} N + 5 = 0.08203 N + 5$, leaving $> 0.025 N$ asymptotic room (verified min margin `780` bits across all boundary $N \ge 65{,}536$). Plugging $r = 3q, k = 12q$ into `Track67Flags.moment_bound` gives $T_{\mathrm{clean}}(F_N^{(2)}) \ge 2N + (k - r) - 2 = 2N + 9\lfloor N / 512 \rfloor - 2$. $\blacksquare$

---

### Theorem 12C-1D (Two Exact Structural Ceilings on Track 67 & Falsification of $\dim U_{\mathrm{lead}} \le 2k - d + 2$)

1. **(Universal Ceiling of `Track67Flags.two_end` = `3N - 6`):**
   For **every** permutation $F : \mathbb{F}_2^N \to \mathbb{F}_2^N$ ($N \ge 3$), `Separated(F, N - 3, N - 2)` is **false** (and `Separated(F, N - 2, N - 2)` is false for every $N \ge 2$). Consequently, `Track67Flags.two_end` can **never** prove $T_{\mathrm{clean}}(F) > 3N - 6$ (and never $> 3N - 7$ for any permutation preserving at least one affine 2-plane).

2. **(Information-Theoretic Ceiling of Linearized Subspace / Moore Detection = `(1 + \frac{1}{2}\log_2 5) N \approx 2.160964 N`):**
   - Any symmetric two-sided subspace detector relaxing $j$-cheapness to $\dim U_X \le 2j$ and $k$-cheapness to $\dim U_Y \le 2k$ is vacuous unless $j < N/2$ and $k < N/2$, hence cannot even cross $2N$.
   - Any asymmetric one-sided degree-vs-subspace detector testing degree-$\le r$ moments in $X$ against all $d$-forms in $\bigcup_{\dim U \le 2k} \Lambda^d(U)$ ($1 \le d \le k + 1$) requires $\dim \mathrm{RM}(r, N) \ge \binom{2k}{k}$, forcing $2k \le H_2(r/N) N + o(N)$ and capping the bound at
     $$2N + \max_{\rho \in (0, 1/2)} \!\left(\frac{1}{2} H_2(\rho) - \rho\right) N + o(N) = \left(1 + \frac{1}{2}\log_2 5\right) N + o(N) \approx 2.160964\, N$$
     (uniquely maximized at $\rho = 1/5$, $\kappa = \frac{1}{2} H_2(1/5) \approx 0.360964$).

3. **(Boolean-Idempotence Falsification of the Degree-Shrinking Conjecture $\dim U_{\mathrm{lead}} \le 2k - d + 2$):**
   Over $\mathbb{F}_2[x] / (x_i^2 - x_i)$, a $k$-AND program producing a function $f$ of degree $d \ge 2$ can strictly exceed $2k - d + 2$ essential linear forms in its leading degree-$d$ form $\mathrm{lead}_d(f)$. Specifically:
   - At $(k, d) = (4, 4)$ ($2k - d + 2 = 6$), the explicit 4-AND program on $7$ variables
     $$g_0 = x_0 x_1,\quad g_1 = (g_0 + x_2)(g_0 + x_3),\quad g_2 = (g_0 + x_0 + x_2)(g_0 + x_6),\quad g_3 = (g_1 + g_2 + x_4)(g_0 + g_2 + x_5)$$
     has exact degree $\deg(g_3) = 4$ and essential leading dimension $\dim U_{\mathrm{lead}}(g_3) = \mathbf{7} > 6$.
   - Appending $h_4 = (g_3 + x_7)(g_0 + x_8)$ gives $(k, d) = (5, 5)$ ($2k - d + 2 = 7$) with $\deg(h_4) = 5$ and $\dim U_{\mathrm{lead}}(h_4) = \mathbf{8} > 7$.

#### Proof

**Part (1).** Pick any affine 2-plane $P = \{a_0, a_1, a_2, a_3\} \subset \mathbb{F}_2^N$. Since $P$ is cut out by $N - 2$ affine hyperplanes, its indicator $\mathbf{1}_P(x)$ is a product of $N - 2$ affine forms, so $\mathrm{MC}_X(\mathbf{1}_P) \le N - 3$. Its image $Q = F(P) = \{b_0, b_1, b_2, b_3\}$ consists of $4$ distinct points, so $Q$ lies inside an affine subspace $A$ of dimension $\le 3$ (cut out by $N - 3$ affine hyperplanes, computable in $N - 4$ ANDs). If $\dim A = 2$, $Q = A$ has $\mathrm{MC}_Y(\mathbf{1}_Q) = N - 3$; if $\dim A = 3$, translating $b_0 \mapsto 0$ places $Q$ at $\{000, 100, 010, 001\} \subset \mathbb{F}_2^3$, whose indicator inside $\mathbb{F}_2^3$ is $1 \oplus z_0 z_1 \oplus z_0 z_2 \oplus z_1 z_2 = 1 \oplus z_0 \oplus (z_0 \oplus z_1)(z_0 \oplus z_2)$ (**1 AND**!). Multiplying the indicator of $A$ ($N - 4$ ANDs) by this 1-AND indicator gives $\mathrm{MC}_Y(\mathbf{1}_Q) \le (N - 4) + 1 + 1 = N - 2$. Thus $\mathbf{1}_P = \mathbf{1}_Q \circ F$ is nonconstant, $(N - 3)$-cheap in $X$, and $(N - 2)$-cheap in $Y$, refuting `Separated(F, N - 3, N - 2)`. Similarly every 2-point set $\{a_0, a_1\}$ maps to an affine 1-plane $\{b_0, b_1\}$, refuting `Separated(F, N - 2, N - 2)`. Thus `two_end` can at most achieve $j = k = N - 3 \implies N + (N - 3) + (N - 3) = 3N - 6$.

**Part (2).** For a fixed $2k$-dimensional subspace $U_0 \le \mathbb{F}_2^N$, any linear detector $\Phi : \Lambda^k(\mathbb{F}_2^N) \to \mathbb{F}_2^{R}$ that vanishes on no nonzero element of $\Lambda^k(U_0)$ must be injective on $\Lambda^k(U_0)$, forcing $R \ge \dim_{\mathbb{F}_2} \Lambda^k(U_0) = \binom{2k}{k} = 2^{2k - O(\log k)}$. With degree-$\le r$ tests in $X$, $R \le \dim \mathrm{RM}(r, N) \le 2^{N H_2(r/N)}$, so $2k \le H_2(r/N) N + O(\log k)$. Maximizing $f(\rho) = \frac{1}{2} H_2(\rho) - \rho$ gives $f'(\rho) = \frac{1}{2}\log_2\frac{1-\rho}{\rho} - 1 = 0 \iff \rho = 1/5$, yielding $f(1/5) = \frac{1}{2}\log_2 5 - 1 \approx 0.160964$.

**Part (3).** Because $g_0^2 = g_0$ and $g_2^2 = g_2$ over $\mathbb{F}_2[x]/(x_i^2 - x_i)$, the formal degree-6 product $g_1 g_2$ inside $g_3$ collapses to degree $4$ while preserving all $7$ linearly independent directional derivatives of $\mathrm{lead}_4(g_3)$ (verified directly in `probe_alien12c.py`). $\blacksquare$

---

## Part 2 — Sub-$n^3$ Exact Amortized Boolean & Reversible Batching

### Theorem 12C-2A (Explicit Zero-AKS $O(n^2)$ Amortized `MC` & `T_clean` Collapse via Tellegen-BLS + Frobenius Newton)

Let $n \ge 2$ and $M = 2^n$. For **every** $n$-bit Boolean function $f : \mathbb{F}_2^n \to \mathbb{F}_2$ and **every** $n$-bit map/permutation $F : \mathbb{F}_2^n \to \mathbb{F}_2^n$ (computing all $n$ output bits simultaneously):

1. **(Exact $\mathbb{F}_{2^{n+1}}$-Multiplication Count):** Identifying $\mathbb{F}_2^n$ with an $n$-dimensional $\mathbb{F}_2$-subspace of $\mathbb{F}_{2^{n+1}}$, $F^{\oplus M}$ (on $M = 2^n$ arbitrary, possibly repeated inputs $x^{(0)}, \dots, x^{(M-1)}$) is computed by an explicit algebraic circuit using **at most** (and exactly)
   $$Q(n) = \left(3n + \frac{5}{2}\right) 2^n - 8$$
   variable multiplications in $\mathbb{F}_{2^{n+1}}$, with every other operation (fixed-point evaluation, Vandermonde inversion, characteristic-2 Frobenius squaring, and root multiplication by the fixed interpolating polynomial $P_F$) being purely $\mathbb{F}_2$-linear (`0` `AND` gates).

2. **(Elementary Kronecker–Winograd Recurrence for $\mu_2(m) = \mathrm{MC}(\mathbb{F}_{2^m})$):** For every $m \ge 2$ and every integer $s \ge 1$ and $k \ge 2s - 1$ satisfying $2\lceil m/s \rceil - 1 \le 2^k$,
   $$\mu_2(m) \le (2\lceil m/s \rceil - 1) \cdot \mu_2(k).$$
   Iterating this elementary recurrence yields $\mu_2(m) = O(m \cdot 4^{\log^* m})$ (with zero AKS networks and zero algebraic-geometry codes!).

3. **(Sub-$n^3$ Amortized Ceilings Beating Track 72):** Let $\tilde{M}(F) = \lim_{J \to \infty} \mathrm{MC}(F^{\oplus J})/J$ and $\tilde{T}_{\mathrm{clean}}(F) = \lim_{J \to \infty} T_{\mathrm{clean}}(F^{\oplus J})/J$. Then:
   - **Elementary (Zero-AKS, Zero-AG-codes):**
     $$\tilde{M}(f) \le \tilde{M}(F) \le \left(3n + \frac{5}{2}\right) \mu_2^{\mathrm{KW}}(n+1) = O\!\left(n^2 \cdot 4^{\log^* n}\right), \qquad \tilde{T}_{\mathrm{clean}}(F) \le 4\left(3n + \frac{5}{2}\right) \mu_2^{\mathrm{KW}}(n+1) = O\!\left(n^2 \cdot 4^{\log^* n}\right),$$
     already **strictly beating** Track 72's `T_clean` bound $3n^3 + 13n^2 + 28n$ at **every** $n \ge 29$ (e.g., at $n = 40$: $198{,}450 < 213{,}920$) and Track 72's `MC` bound $(2n^3 + 7n^2 + 23n + 12)/4$ at **every** $n \ge 70$!
   - **With Chudnovsky–Chudnovsky ($\mu_2(m) = O(m)$):**
     $$\tilde{M}(f) \le \tilde{M}(F) = O(n^2), \qquad \tilde{T}_{\mathrm{clean}}(F) = O(n^2),$$
     tightening Track 72's Strassen–Uhlig universal amortized ceiling by a **full factor of $n$**.

#### Proof

**Part (1).** Offline (dependent only on $F$), interpolate the unique polynomial $P_F(X) = \sum_{i=0}^{M-1} f_i X^i \in \mathbb{F}_{2^{n+1}}[X]$ of degree $< M$ agreeing with $F$ on all $M = 2^n$ embedded elements of $\mathbb{F}_2^n \subset \mathbb{F}_{2^{n+1}}$. Fix any ordering $\alpha_0, \dots, \alpha_{2M-1}$ of $\mathbb{F}_{2^{n+1}}$, and for each $d = 2^\ell \le 2M$ let $V_d \in \mathbb{F}_{2^{n+1}}^{d \times d}$ be the Vandermonde matrix at $\alpha_0, \dots, \alpha_{d-1}$, and $V_{d, \mathrm{half}} \in \mathbb{F}_{2^{n+1}}^{d \times (d/2)}$ its first $d/2$ columns. Note that multiplying a variable vector over $\mathbb{F}_{2^{n+1}}$ by any fixed matrix $V_d, V_d^{-1}, (V_d^{-1})^T, V_{d, \mathrm{half}}^T$ is $\mathbb{F}_2$-linear (`0` `AND` gates).

Given arbitrary inputs $a_0, \dots, a_{M-1} \in \mathbb{F}_2^n \subset \mathbb{F}_{2^{n+1}}$:
- **Step 1 (Monic Subproduct Tree):** Set $M_{0, i}(X) = X + a_i$. For level $\ell = 1$, $M_{1, i}(X) = a_{2i} a_{2i+1} + (a_{2i} + a_{2i+1}) X + X^2$ uses $1$ field multiplication per pair ($\frac{1}{2} M$ total). For each level $\ell \in \{2, \dots, n\}$ ($d = 2^\ell$), $M_{\ell, i}(X) = M_{\ell-1, 2i}(X) M_{\ell-1, 2i+1}(X)$ is monic of degree $d$, so $M_{\ell, i}(X) + X^d$ has degree $< d$ and is recovered via $V_d^{-1}\big((V_d M_{\ell-1, 2i}) \odot (V_d M_{\ell-1, 2i+1}) + (\alpha_j^d)_{j < d}\big)$ using exactly $d$ variable field multiplications per node ($M$ total per level). Total up-pass multiplications: $\left(n - \frac{1}{2}\right) M$.
- **Step 2 (Characteristic-2 Frobenius Newton Reciprocal):** Let $A(X) = \mathrm{rev}(M_{n, 0})(X) = \prod_{i=0}^{M-1} (1 + a_i X)$, so $A(0) = 1$ (even when inputs repeat!). Compute $B_k(X) \equiv A(X)^{-1} \pmod{X^k}$ for $k = 1, 2, 4, \dots, M$:
  - $B_1 = 1$, $B_2 = 1 + A_1 X$ (`0` variable multiplications!).
  - For $k = 2h \ge 4$: since $A B_h \equiv 1 \pmod{X^h}$, in characteristic $2$ we have $(A B_h + 1)^2 = A^2 B_h^2 + 1 \equiv 0 \pmod{X^{2h}}$, whence
    $$A(X) \cdot \big(A(X) B_h(X)^2\big) \equiv 1 \pmod{X^{2h}} \implies B_{2h}(X) \equiv A(X) B_h(X)^2 \pmod{X^{2h}}!$$
  - Crucially, $B_h(X)^2 = \sum_{i < h} B_{h, i}^2 X^{2i}$ uses ONLY Frobenius squaring $u \mapsto u^2$ in $\mathbb{F}_{2^{n+1}}$, which is **$\mathbb{F}_2$-linear (`0` `AND` gates)**! Multiplying $(A \bmod X^k)$ (deg $< k$) by $B_h^2$ (deg $\le k - 2$) has degree $< 2k \le 2M = |\mathbb{F}_{2^{n+1}}|$, so evaluating and interpolating via $V_{2k}$ uses exactly $2k$ field multiplications! Summing over $k = 4, 8, \dots, M$ gives $\sum_{j=2}^n 2 \cdot 2^j = 4M - 8$ field multiplications.
- **Step 3 (Fixed-Linear Root Contraction):** In Bostan–Lecerf–Schost (2003), the dual of multipoint evaluation $\mathrm{ev}(P) = (P(a_0), \dots, P(a_{M-1}))$ is $\mathrm{ev}^T(w) = \sum_i w_i / (1 + a_i X) \bmod X^M = T_{B_M}(D(w))$, where $T_{B_M}$ is multiplication by $B_M = A^{-1} \bmod X^M$ and $D$ maps $w$ bottom-up to $N(X) = \sum_i w_i \prod_{j \ne i}(1 + a_j X)$. Taking transposes gives $\mathrm{ev}(P_F) = D^T(T_{B_M}^T(P_F))$. The root vector $c_{\mathrm{root}} = T_{B_M}^T(P_F)$ has entries $(c_{\mathrm{root}})_i = \sum_{k=i}^{M-1} f_k (B_M)_{k-i}$, which is **fixed-linear** in the variable vector $B_M$ (`0` `AND` gates)!
- **Step 4 (Top-Down Exact Tellegen Transpose):** At a level-$\ell$ node ($d = 2^\ell$) with children $L, R$, $D$ maps $(N_L, N_R) \mapsto N_L \cdot \mathrm{rev}(R) + N_R \cdot \mathrm{rev}(L)$ where $\deg(N_L) < d/2$ and $\deg(\mathrm{rev}(R)) \le d/2$, so $\deg(N_L \cdot \mathrm{rev}(R)) < d$. Thus the forward linear map in $N_L$ is $V_d^{-1} \operatorname{diag}(V_d\,\mathrm{rev}(R)) V_{d, \mathrm{half}}$. By Tellegen's principle, its transpose mapping $c \in \mathbb{F}_{2^{n+1}}^d$ to $c_L \in \mathbb{F}_{2^{n+1}}^{d/2}$ is
  $$c_L = V_{d, \mathrm{half}}^T \Big( \big((V_d^{-1})^T c\big) \odot \big(V_d\,\mathrm{rev}(R)\big) \Big),$$
  using exactly $d$ variable field multiplications per child (for $\ell \ge 2$, $2M$ per level), and at $\ell = 1$ simply $c_0 + c_1 a_1$ and $c_0 + c_1 a_0$ ($1$ multiplication per leaf, $M$ total). Total down-pass multiplications: $(2n - 1) M$.
- **Grand Total:** $\left(n - \frac{1}{2}\right) M + (4M - 8) + (2n - 1) M = \left(3n + \frac{5}{2}\right) 2^n - 8$.

**Part (2).** To multiply two degree-$(m-1)$ polynomials $A(X), B(X) \in \mathbb{F}_2[X]$, split each into $r = \lceil m/s \rceil$ chunks of $s$ bits: $A(X) = \sum_{j=0}^{r-1} A_j(X) X^{j s}$ with $\deg(A_j) < s$. View each $A_j(X), B_j(X)$ as an element of $\mathbb{F}_{2^k} = \mathbb{F}_2[X]/(P_k(X))$ where $k \ge 2s - 1$. In $\mathbb{F}_{2^k}[Y]$, the product $\widetilde{A}(Y)\widetilde{B}(Y) = \sum_{c=0}^{2r-2} C_c(X) Y^c$ has exact non-wrapping coefficients $C_c(X) = \sum_{i+j=c} A_i(X) B_j(X)$ because $\deg(A_i B_j) \le 2s - 2 < k$. Since $2r - 1 \le 2^k$, evaluating at $2r - 1$ distinct points of $\mathbb{F}_{2^k}$ and interpolating back are purely $\mathbb{F}_2$-linear (`0` `AND`s), leaving $(2r - 1) \mu_2(k)$ `AND`s. Reducing modulo an irreducible degree-$m$ polynomial over $\mathbb{F}_2$ is also $\mathbb{F}_2$-linear. Choosing $s = \lceil \frac{1}{2}\log_2(2m) \rceil + 1$ gives $\mu_2(m) \le \frac{4m}{\log_2 m} \mu_2(\lceil \log_2 m \rceil + 3)$, whose iteration gives $O(m \cdot 4^{\log^* m})$.

**Part (3).** Dividing Part (1) by $M = 2^n$ bounds $\tilde{M}(f)$ and $\tilde{M}(F)$; applying Bennett cleanup (`Track67Cleanup.bennett`: $T_{\mathrm{clean}}(F^{\oplus M}) \le 2(\mathrm{MC}(F^{\oplus M}) + \mathrm{MC}((F^{-1})^{\oplus M}))$) adds the factor $4$. $\blacksquare$

---

### Theorem 12C-2B (AKS $O(n^2)$ Universal Drop in Unrestricted `B_2` & Two-Butterfly 1-Bit Radix Autopsy)

1. **(AKS Universal Drop in `B_2`, `MC`, `T_clean`):** Replacing Batcher's $O(n^2 \cdot 2^n)$-comparator network in Track 72 by an Ajtai–Komlós–Szemerédi (1983) sorting network of $O(n \cdot 2^n)$ comparators (each comparing $n$-bit keys and swapping $(n+m)$-bit records in $O(n + m)$ `B_2` gates) proves unconditionally for every $n$-bit function $f$ ($m = 1$) and $n$-bit permutation $F$ ($m = n$):
   $$\tilde{C}_{B_2}(f) = O(n^2), \qquad \tilde{C}_{B_2}(F) = O(n^2), \qquad \tilde{M}(F) = O(n^2), \qquad \tilde{T}_{\mathrm{clean}}(F) = O(n^2).$$

2. **(Monotone Two-Butterfly 1-Bit Stable Partition & Why Naive Radix Sort Stalls at $\Theta(n^3)$):**
   For any $M = 2^m$ records with 1-bit keys $k_0, \dots, k_{M-1} \in \{0, 1\}$, let $S = \{i : k_i = 0\}$ receive destinations $y(i) = \mathrm{rank}_S(i) \in \{0, \dots, |S|-1\}$ and $\bar{S} = \{i : k_i = 1\}$ receive $y(i) = |S| + \mathrm{rank}_{\bar{S}}(i)$. Routing $S$ and $\bar{S}$ on two parallel $m$-stage **Inverse Butterfly** networks (stage $t = 0, \dots, m - 1$ fixes destination bit $t$ from LSB to MSB) and XORing their outputs stably partitions all $M$ records with **zero switch conflicts**!
   - *Proof of zero conflicts:* Two active packets $x < x'$ in $S$ meet at a stage-$t$ switch iff their source bits agree above bit $t$ (so $0 < x' - x < 2^{t+1}$) and their destination bits agree below bit $t$ (so $2^t \mid (y(x') - y(x))$). Monotonicity gives $0 < y(x') - y(x) \le x' - x < 2^{t+1}$; the unique multiple of $2^t$ in $(0, 2^{t+1})$ is $2^t$ itself, forcing $y(x')_t = y(x)_t \oplus 1$. The identical inequality holds on $\bar{S}$.
   - *Why naive 1-bit radix stays $\Theta(n^3)$:* Each pass routes $w = n - r + 1$ remaining key bits across $m = n + 1$ stages ($\Theta(M \cdot n \cdot (n - r))$ gates per pass); summing over $r = 1, \dots, n$ passes gives $\Theta(M n^3) \implies \Theta(n^3)$ per copy! Moreover, packing $P$ records of identical digit into $(P n)$-bit packs (as in `ET24` Prop. 10.4) leaves $(M/P) \log(M/P) \cdot (P n) = \Theta(M n^2)$ unchanged unless an oracle sub-linear-overhead `Tag(h, w)` gate is available. $\blacksquare$

---

### Theorem 12C-2C (Amortized `CyclicShift_n` — $\Theta(n)$ in `MC`/`T_clean` vs. Routing Wall in `B_2`)

1. **In `MC` and `T_clean` (Free `XOR`/`CNOT`):** Already at **$J = 1$** copy, `CyclicShift_n` admits an `MC` circuit of size $n - \log_2 n - 1 + \mathrm{MC}(\mathrm{Mul}_n) = \Theta(n)$ (one-hot decode $a \in \{0, 1\}^{\log_2 n}$ into $e_a \in \{0, 1\}^n$ in $n - \log_2 n - 1$ `AND`s, multiply $x(T) \cdot e_a(T)$ in $\mu_2(2n) = O(n)$ `AND`s via Chudnovsky–Chudnovsky, and fold modulo $T^n - 1$ with $n - 1$ free `XOR`s). By Bennett cleanup (using inverse `(y, a) ↦ (shift_{-a}(y), a)`), $T_{\mathrm{clean}}(\mathrm{CyclicShift}_n) = \Theta(n)$ already at $J = 1$.
2. **In Unrestricted `B_2` (Charging `XOR`s):** Any oblivious routing/sorting network that groups $J$ payloads of width $n$ bits by their $(\log_2 n)$-bit shift $a^{(j)}$ into fixed hardwired shift stations either:
   - suffers **adversarial bucket overflow** if stations have fixed capacity $< J$ (an adversary sets $a^{(1)} = \dots = a^{(J)} = a^*$, forcing total station width $\Omega(J n^2)$ if each of $n$ stations has capacity $J$), OR
   - sorts/routes all $J$ payloads of width $n$ contiguously across $\ge \log_2 J$ network stages, costing $\Omega(J n \log J) \ge \Omega(J n \log n)$ for $J \ge n$ — strictly worse than OpenAI Nov 24's single-copy $O_\varepsilon(n (\log n)^{1/2 + \varepsilon})$ (`#11C` Thm. 11C-1D).
   Thus bucketing by $a^{(j)}$ cannot beat $O_\varepsilon(n (\log n)^{1/2 + \varepsilon})$ per copy in `B_2`. $\blacksquare$

---

### Theorem 12C-2D (Exact Amortized `MC` of `Mul_n` & 3-Line Plotkin Polar-Rank Averaging for `qMC`)

1. **(Unrestricted Semantic `MC` Direct-Sum Lower Bound for `Mul_n`):** For every $n \ge 1$ and every $J \ge 1$,
   $$\mathrm{MC}\!\left(\mathrm{Mul}_n^{\oplus J}\right) \ge J(2n - 1) \implies 2n - 1 \le \tilde{M}(\mathrm{Mul}_n) \le \mathrm{MC}(\mathrm{Mul}_n) = O(n).$$
   In particular, for `Mul_2` (where single-copy Karatsuba uses $3$ `AND`s),
   $$\mathrm{MC}\!\left(\mathrm{Mul}_2^{\oplus J}\right) = 3J \quad \forall J \ge 1, \qquad \tilde{M}(\mathrm{Mul}_2) = 3 \text{ (exact)}.$$
   *Proof:* Let $\pi_2 : \mathbb{F}_2[x] \to \Lambda^2(\mathbb{F}_2^{2Jn})$ be the $\mathbb{F}_2$-linear projection extracting the degree-2 ANF coefficients of a Boolean polynomial. Every `AND` gate adds at most $1$ vector to the cumulative wire span $W$, so $\dim \pi_2(W) \le s$ (where $s$ is the total number of `AND` gates, regardless of depth or nonlinear $x_i^2 = x_i$ reuse!). Because $\mathrm{Mul}_n^{\oplus J}$ outputs $J(2n - 1)$ linearly independent homogeneous quadratic forms on disjoint variable blocks, $s \ge \dim \pi_2(W) \ge J(2n - 1)$.

2. **(3-Line Plotkin Polar-Rank Averaging for Non-Bilinear Depth-1 `qMC` of Division Algebras):**
   Let $A$ be any $k$-dimensional division algebra over $\mathbb{F}_2$ (in particular $\mathbb{F}_{2^k}$). For every $J \ge 1$, every depth-1 quadratic circuit (`qMC`, allowing arbitrary **non-bilinear** products $(L_1(x, y))(L_2(x, y))$!) computing $A^{\oplus J}$ satisfies
   $$\mathrm{qMC}\!\left(A^{\oplus J}\right) \ge 2k(1 - 2^{-k})\, J.$$
   In particular, $\mathrm{qMC}(\mathbb{F}_4^{\oplus J}) = 3J$ **exactly** for all $J \ge 1$ (zero amortized non-bilinear savings!) and $\mathrm{qMC}(\mathbb{F}_8^{\oplus J}) \ge \lceil 5.25 J \rceil$.
   *Proof:* Let $q_1, \dots, q_s$ be rank-$\le 2$ quadratic forms spanning the $kJ$-dimensional output space $V = V_1 \oplus \dots \oplus V_J$ of $A^{\oplus J}$, with linear coefficient map $\Phi : V \to \mathbb{F}_2^s$ ($v = \sum_{i=1}^s \Phi(v)_i q_i$). Subadditivity of polar rank gives $\mathrm{wt}(\Phi(v)) \ge \frac{1}{2}\mathrm{rk}(v)$ for every $v \in V$. Taking uniform expectations over $v \in V$: each coordinate $\Phi(v)_i$ is a linear functional on $V$, so $\mathbb{E}_v[\Phi(v)_i] \le 1/2$, whence $\mathbb{E}_v[\mathrm{wt}(\Phi(v))] \le s/2$. Meanwhile, block-diagonality of polar forms gives $\mathrm{rk}(v) = \sum_{j=1}^J \mathrm{rk}(v_j)$, and since $A$ is a division algebra, $\mathrm{rk}(v_j) = 2k$ for all $2^k - 1$ nonzero $v_j \in V_j$, so $\mathbb{E}_v[\frac{1}{2}\mathrm{rk}(v)] = J \cdot k(1 - 2^{-k})$. Combining gives $s/2 \ge J k (1 - 2^{-k})$, i.e. $s \ge 2k(1 - 2^{-k}) J$. $\blacksquare$

---

## Part 3 — Catalytic Replay (`Cook–Mertz`) vs. Track 74's Williams Easy-Witness Wall

### Theorem 12C-3A (Exact 3-Register Cook–Mertz Catalytic `TreeEval` & Time-Blowup Formula)

Consider a complete binary tree of height $h \ge 1$ whose leaves carry $b$-bit labels and whose internal nodes carry arbitrary functions $f_v : \{0, 1\}^{2b} \to \{0, 1\}^b$. Let $q = 2^{\lceil \log_2(2b + 2) \rceil}$ so that $q - 1 > 2b$.

1. **(Finite-Field Catalytic Interpolation Identity):** Viewing each $b$-bit state as a vector in $\{0, 1\}^b \subset \mathbb{F}_q^b$, lift $f_v$ to its multilinear ANF polynomial $P_v : \mathbb{F}_q^{2b} \to \mathbb{F}_q^b$ of total degree $D \le 2b < q - 1$. Then for **all** $x_L, x_R \in \{0, 1\}^b$ and **all** arbitrary dirty register states $\tau_0, \tau_1 \in \mathbb{F}_q^b$,
   $$\sum_{s \in \mathbb{F}_q^\times} P_v(x_L + s\tau_0,\; x_R + s\tau_1) = P_v(x_L, x_R) = f_v(x_L, x_R).$$
2. **(Exact 3-Register Space Compression vs. Exponential Time Blowup):** Using only **three** shared catalytic registers $(R_{\mathrm{out}}, R_0, R_1) \in (\mathbb{F}_q^b)^3$ across all heights (cyclically permuting which register receives output and which two are borrowed as dirty catalysts!), the recursive reversible procedure `CM_Add(v, out, c0, c1, scale)` adds $\mathrm{scale} \cdot \mathrm{val}(v)$ into $R_{\mathrm{out}}$ while **restoring $R_{c0}, R_{c1}$ identically** for all dirty states, using:
   $$\mathrm{Space}_{\mathrm{CM}}(h, b) = 3 b \log_2 q + h \log_2(q - 1) + O(\log h) = O\big(b \log b + h \log b\big)$$
   (further reducible to $O(b + h \log b)$ by packing $\Theta(\log b)$ bits per $\mathbb{F}_q$-coordinate as in Cook–Mertz STOC 2024), while making **exact** recursive call count
   $$T_{\mathrm{CM}}(h, q) = \sum_{i=0}^{h} \big(4(q - 1)\big)^i = \frac{\big(4(q - 1)\big)^{h+1} - 1}{4(q - 1) - 1} = \Theta\!\left(\big(4(q - 1)\big)^h\right) \ge (8b)^h.$$

#### Proof

Write $g(s) := P_v(x_L + s\tau_0, x_R + s\tau_1) = \sum_{j=0}^D g_j s^j \in \mathbb{F}_q^b[s]$, where $g_0 = P_v(x_L, x_R)$ and $D \le 2b < q - 1$. Over $\mathbb{F}_q$ (char $2$), $\sum_{s \in \mathbb{F}_q^\times} 1 = (q - 1) \bmod 2 = 1$, whereas for every $1 \le j \le D < q - 1$, choosing a multiplicative generator $\alpha$ of $\mathbb{F}_q^\times$ gives $\alpha^j \ne 1$ and $\alpha^j \sum_{s \ne 0} s^j = \sum_{s \ne 0} s^j \implies \sum_{s \ne 0} s^j = 0$. Hence $\sum_{s \ne 0} g(s) = g_0 = P_v(x_L, x_R)$. In each iteration $s \in \mathbb{F}_q^\times$, scaling $R_{c0} \gets s R_{c0}$, calling `CM_Add(left, c0, c1, out, 1)`, scaling $R_{c1} \gets s R_{c1}$, calling `CM_Add(right, c1, c0, out, 1)`, adding $\mathrm{scale} \cdot P_v(R_{c0}, R_{c1})$ to $R_{\mathrm{out}}$, and reversing the four child/scale steps restores $R_{c0}, R_{c1}$ identically and makes $4$ child calls per $s$, yielding $T(h) = 1 + 4(q-1) T(h-1)$ with $T(0) = 1$. (Verified to exact equality `29` at $h=1$ and `813` at $h=2$ over $\mathbb{F}_8$ in `probe_alien12c.py`.) $\blacksquare$

---

### Theorem 12C-3B (BCKLS Disjoint-Path Upper Bound & Where Catalytic Compression Gives Real Separations)

1. **(BCKLS 2014 Disjoint-Path Theorem):** For every space-constructible $s(n) \ge \log n$,
   $$\mathrm{CSPACE}(s(n)) \subseteq \mathrm{ZPTIME}\!\left(2^{O(s(n))}\right) \subseteq \mathrm{SIZE}\!\left(2^{O(s(n))}\right).$$
   In particular, $\mathrm{CL} = \mathrm{CSPACE}(O(\log n)) \subseteq \mathrm{ZPP} \subseteq \mathrm{P}/\mathrm{poly}$, so catalytic logspace **cannot** be separated from $\mathrm{P}/\mathrm{poly}$.
   *Proof:* Let $M$ be a deterministic catalytic machine with $K = 2^{O(s)}$ clean configurations and $c$ dirty tape bits. If two distinct initial dirty tapes $\tau_1 \ne \tau_2 \in \{0, 1\}^c$ ever passed through the same full configuration $(q, \sigma)$, determinism would force both runs to halt at the same final configuration, contradicting exact restoration $(\text{halt}, \tau_1) \ne (\text{halt}, \tau_2)$. Hence the $2^c$ computation trajectories are pairwise disjoint inside the size-$(K \cdot 2^c)$ configuration space, giving $\sum_{\tau} T(\tau) \le K \cdot 2^c \implies \mathbb{E}_\tau[T(\tau)] \le K = 2^{O(s)}$. Running $M$ on a uniformly random $\tau$ for $2K$ steps halts with exact answer with probability $\ge 1/2$ (and detects timeout cleanly), placing $L(M) \in \mathrm{ZPTIME}(O(K))$.

2. **(Genuine Non-Relativizing Catalytic Separations):**
   - **Cook–Mertz (STOC 2024) + Williams (STOC 2025):** Compiling any $t$-time deterministic multitape Turing machine into block-respecting `TreeEval` and applying catalytic space compression gives $\mathrm{DTIME}[t] \subseteq \mathrm{DSPACE}[O(\sqrt{t \log t})]$; combining with the Deterministic Space Hierarchy proves the genuine non-relativizing separation
     $$\mathrm{DSPACE}[s] \not\subseteq \mathrm{DTIME}\!\left[o\!\left(s^2 / \log s\right)\right]$$
     (quadratically improving Hopcroft–Paul–Valiant's $t / \log t$!).
   - **BCKLS (2014):** $\mathrm{TC}^1 \subseteq \mathrm{CL}$, giving catalytic logspace simulation of log-depth threshold circuits.

---

### Theorem 12C-3C (Quantitative Proof That Catalytic Space Compression Fails to Break Track 74's Williams Easy-Witness Wall Inside `NP`)

Suppose we attempt to prove $\mathrm{NP} \not\subseteq \mathrm{SIZE}[n^k]$ (i.e. separate $\mathrm{NTIME}[T(n)]$ for $T(n) = n^c$ from $\mathrm{SIZE}[n^k]$) by augmenting Williams's Easy-Witness Lemma with Cook–Mertz catalytic compression or Williams's STOC 2025 time-to-space simulation. Every natural instantiation hits an exact quantitative wall:

1. **(Direct Cook–Mertz Replay Inside `CAPP` — Strictly Worse Time Inequality):**
   Let $T(n) = 2^\ell$ and assume an easy witness circuit $W$ of size $S_{\mathrm{wit}} = n^k$ and depth $d$ ($d \ge \log_2 n$ even for $\mathrm{NC}^1$). Replacing direct gate-by-gate witness evaluation by Cook–Mertz catalytic replay over $\mathbb{F}_q$ ($q - 1 > 2b$) multiplies witness evaluation time by $T_{\mathrm{CM}}(d, q) = \Theta((4(q-1))^d) \ge (8b)^d$. Thus the `CAPP` simulation time satisfies
   $$T_{\mathrm{CM\text{-}CAPP}} \ge 2^{\ell - \sqrt{\ell}} \cdot S_{\mathrm{wit}} \cdot (4(q-1))^d \gg 2^{\ell - \sqrt{\ell}} \cdot S_{\mathrm{wit}} \gg 2^\ell = T(n)$$
   for every polynomial $T(n) = n^c \in \mathrm{NP}$ (and at $n = 4096, S_{\mathrm{wit}} = 2^{48}, d = \log_2 n = 12, q = 8$, the $+57.69$-bit Cook–Mertz tax even breaks `NEXP` at $n = 4096$: $4080.0 + 57.69 = 4137.69 > 4096$!).

2. **(Switching to `NSPACE` via Williams STOC 2025 — Open Diagonalization Loop):**
   Assuming $\mathrm{NTIME}[n^c]$ has easy witness circuits of size $S_{\mathrm{wit}} = n^k$: guessing $W$ ($O(n^k \log n)$ bits) and applying Williams's $\mathrm{DTIME}[t'] \subseteq \mathrm{DSPACE}[\sqrt{t' \log t'}]$ to the deterministic verifier $V(x, W)$ running in time $t' = O(n^c \cdot n^k) = O(n^{c + k})$ yields a **genuine conditional space compression** (whenever $c > k$):
   $$\mathrm{NTIME}[n^c] \subseteq \mathrm{NSPACE}\!\left[\widetilde{O}\!\left(n^k + n^{(c + k)/2}\right)\right] = \mathrm{NSPACE}\!\left[\widetilde{O}\!\left(n^{(c+k)/2}\right)\right].$$
   **However, this fails to contradict ANY hierarchy theorem:**
   - Returning from $\mathrm{NSPACE}[s]$ to $\mathrm{NTIME}$ costs time $2^{O(s)} = 2^{\widetilde{O}(n^{(c+k)/2})} \gg n^c$, so the Nondeterministic Time Hierarchy is never contradicted.
   - Even if one hypothetically assumed a polynomial reverse collapse $\mathrm{NSPACE}[s] \subseteq \mathrm{NTIME}[s^\alpha]$, closing the Nondeterministic Space Hierarchy loop requires $s' = \widetilde{O}(S_{\mathrm{wit}} + \sqrt{s^\alpha \cdot S_{\mathrm{wit}}}) = o(s) \iff S_{\mathrm{wit}} = o(s^{2 - \alpha})$, which is **impossible for all $\alpha \ge 2$** and already sublinear for $\alpha > 1$!
   - Meanwhile, targeting the **Space Hierarchy** directly ($\mathrm{DSPACE}[s] \not\subseteq \mathrm{SIZE}[S_{\mathrm{wit}}]$) requires $S_{\mathrm{wit}} = o(s / \log s)$, which is already achieved unconditionally without Easy-Witness by Kannan's direct diagonalization ($\mathrm{DSPACE}[O(S \log S)] \not\subseteq \mathrm{SIZE}[S]$).

3. **(Conclusion):** Catalytic compression compresses **space** (unlocking $\mathrm{DSPACE}[s] \not\subseteq \mathrm{DTIME}[o(s^2 / \log s)]$) at the exact cost of **blowing up time**; Williams's Easy-Witness Wall inside `NP` is fundamentally a **time-saving vs. witness-size** inequality ($2^{\sqrt{\ell}} \gg S_{\mathrm{wit}}$), so catalytic space replay cannot bypass it. $\blacksquare$
