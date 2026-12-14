# Complete Mathematical Exposition & Theorem Concordance (`mm-beyond-half-rm3`)

All theorems below are **100% formalized and machine-checked** in [`MMBeyondHalfRM3/`](./MMBeyondHalfRM3/) and exported through [`Solution.lean`](./Solution.lean) (zero `sorry` in `Solution.lean` and `MMBeyondHalfRM3/`, zero warnings, pure Mathlib4, axioms strictly `[propext, Classical.choice, Quot.sound]`; [`Challenge.lean`](./Challenge.lean) provides the corresponding 13 headline theorem signatures with intentional `sorry` stubs verified by [`Audit.lean`](./Audit.lean)).

---

## 1. Universal Linear Coefficient `c_{3→2} = 2` for Simultaneous Affine Erasure

### Theorem 1.1 (`deg3_single_gate_resists_one_affine_cut`, `Solution.lean`, `MMBeyondHalfRM3/ExtractionAndWalls.lean`)
Define $f_1 : \mathbb{F}_2^6 \to \mathbb{F}_2$ by
$$f_1(y) = (y_0 y_1 + y_2)(y_0 y_3 + y_1 y_5 + y_4).$$
Then $\deg(y_0 y_1 + y_2) \le 2$, $\deg(y_0 y_3 + y_1 y_5 + y_4) \le 2$, and $\deg(f_1) \le 3$ (a single AND gate multiplying two quadratic functions); $f_1$ drops to degree $\le 2$ on a subspace of codimension $\le 2$ (e.g., $y_0 = y_2 = 0$), yet for **every** linear subspace $H \le \mathbb{F}_2^6$ with $6 - \dim H \le 1$ (equivalently $\dim H \ge 5$) and **every** shift $s \in \mathbb{F}_2^6$, the restriction $x \mapsto f_1(x + s)$ on $H$ is **not** of degree $\le 2$.

**Proof.** Expanding over $\mathbb{F}_2$ (using $y_0^2 = y_0$ and $y_1^2 = y_1$):
$$f_1(y) = y_0 y_1 y_3 + y_0 y_1 y_5 + y_0 y_1 y_4 + y_0 y_2 y_3 + y_1 y_2 y_5 + y_2 y_4.$$
Thus its third discrete derivative is independent of $x$ and equals the symmetric alternating trilinear form
$$T_1(a, b, c) := \Delta_a \Delta_b \Delta_c f_1(x) = \sum_{(i, j, k) \in S} \operatorname{perm}_3(a, b, c; i, j, k),$$
where $S = \{(0, 1, 3), (0, 1, 5), (0, 1, 4), (0, 2, 3), (1, 2, 5)\}$ and, for a fixed triple $(i, j, k)$,
$$\operatorname{perm}_3(a, b, c; i, j, k) := a_i b_j c_k + a_i b_k c_j + a_j b_i c_k + a_j b_k c_i + a_k b_i c_j + a_k b_j c_i$$
is the sum over all $6$ permutations of $(a, b, c)$ evaluated at $(i, j, k)$. On standard basis vectors $e_0, \dots, e_5$, $T_1(e_i, e_j, e_k) = 1$ if and only if $\{i, j, k\} \in S$, and $T_1$ vanishes whenever two arguments coincide. Since $\Delta_a \Delta_b \Delta_c (f_1(\cdot + s))(x) = T_1(a, b, c)$, $f_1(\cdot + s)|_H$ has degree $\le 2$ if and only if $T_1$ vanishes identically on $H^3$.

Suppose $\dim H \ge 5$. Then $\operatorname{codim}(H) \le 1$, so there exists a linear functional $L : \mathbb{F}_2^6 \to \mathbb{F}_2$ with $\ker L \le H$ (taking $L = 0$ if $H = \mathbb{F}_2^6$, or any nonzero functional annihilating $H$ if $\dim H = 5$). Let $w_i := L(e_i) \in \mathbb{F}_2$ for $i \in \{0, \dots, 5\}$. We exhibit an explicit triple $(u, v, t) \in (\ker L)^3$ with $T_1(u, v, t) = 1$ in all cases via an 11-branch split on $(w_4, w_0, w_1, w_2, w_3, w_5)$:

- **Case 1 ($w_4 = 0$, so $e_4 \in \ker L$):**
  - **$(w_0, w_1) = (0, 0)$:** take $(e_0, e_1, e_4)$; $T_1(e_0, e_1, e_4) = 1$ since $(0, 1, 4) \in S$.
  - **$(w_0, w_1) = (0, 1)$:**
    - If $w_2 = 0, w_3 = 0$: take $(e_0, e_2, e_3) \in (\ker L)^3$; $T_1(e_0, e_2, e_3) = 1$ since $(0, 2, 3) \in S$.
    - If $w_2 = 0, w_3 = 1$: take $(e_0, e_1 + e_3, e_4)$; $L(e_1 + e_3) = w_1 + w_3 = 0$, and $T_1(e_0, e_1 + e_3, e_4) = T_1(e_0, e_1, e_4) + T_1(e_0, e_3, e_4) = 1 + 0 = 1$.
    - If $w_2 = 1$: take $(e_0, e_1 + e_2, e_4)$; $L(e_1 + e_2) = w_1 + w_2 = 0$, and $T_1(e_0, e_1 + e_2, e_4) = T_1(e_0, e_1, e_4) + T_1(e_0, e_2, e_4) = 1 + 0 = 1$.
  - **$(w_0, w_1) = (1, 0)$:**
    - If $w_2 = 0, w_5 = 0$: take $(e_1, e_2, e_5) \in (\ker L)^3$; $T_1(e_1, e_2, e_5) = 1$ since $(1, 2, 5) \in S$.
    - If $w_2 = 0, w_5 = 1$: take $(e_0 + e_5, e_1, e_4)$; $L(e_0 + e_5) = w_0 + w_5 = 0$, and $T_1(e_0 + e_5, e_1, e_4) = T_1(e_0, e_1, e_4) + T_1(e_5, e_1, e_4) = 1 + 0 = 1$.
    - If $w_2 = 1$: take $(e_0 + e_2, e_1, e_4)$; $L(e_0 + e_2) = w_0 + w_2 = 0$, and $T_1(e_0 + e_2, e_1, e_4) = T_1(e_0, e_1, e_4) + T_1(e_2, e_1, e_4) = 1 + 0 = 1$.
  - **$(w_0, w_1) = (1, 1)$ (so $e_0 + e_1 \in \ker L$):**
    - If $w_2 = 0, w_3 = 0$: take $(e_0 + e_1, e_2, e_3) \in (\ker L)^3$; $T_1(e_0 + e_1, e_2, e_3) = T_1(e_0, e_2, e_3) + T_1(e_1, e_2, e_3) = 1 + 0 = 1$.
    - If $w_2 = 0, w_3 = 1$: take $(e_0 + e_3, e_0 + e_1, e_4)$; $L(e_0 + e_3) = w_0 + w_3 = 0$, and $T_1(e_0 + e_3, e_0 + e_1, e_4) = T_1(e_0, e_1, e_4) + T_1(e_3, e_0, e_4) + T_1(e_3, e_1, e_4) = 1 + 0 + 0 = 1$.
    - If $w_2 = 1$: take $(e_0 + e_2, e_0 + e_1, e_4)$; $L(e_0 + e_2) = w_0 + w_2 = 0$, and $T_1(e_0 + e_2, e_0 + e_1, e_4) = T_1(e_0, e_1, e_4) + T_1(e_2, e_0, e_4) + T_1(e_2, e_1, e_4) = 1 + 0 + 0 = 1$.

- **Case 2 ($w_4 = 1$):** Set
  $$v_0 := e_0 + w_0 e_4, \qquad v_2 := e_2 + w_2 e_4, \qquad v_3 := e_3 + w_3 e_4.$$
  For each $i \in \{0, 2, 3\}$, $L(v_i) = w_i + w_i w_4 = w_i + w_i = 0$, so $v_0, v_2, v_3 \in \ker L$. Moreover, $(v_0)_1 = (v_2)_1 = (v_3)_1 = 0$, so every triple in $S$ containing index $1$ — namely $(0, 1, 3)$, $(0, 1, 5)$, $(0, 1, 4)$, and $(1, 2, 5)$ — contributes $0$. On the remaining triple $(0, 2, 3) \in S$, $(v_0)_0 = (v_2)_2 = (v_3)_3 = 1$ while all off-diagonal coordinates among $\{0, 2, 3\}$ are $0$, so
  $$T_1(v_0, v_2, v_3) = \operatorname{perm}_3(v_0, v_2, v_3; 0, 2, 3) = 1.$$

In every case we have $u, v, t \in \ker L \le H$ with $T_1(u, v, t) = 1$, so $f_1(\cdot + s)|_H$ cannot have degree $\le 2$. $\square$

### Theorem 1.2 (`deg3_disjoint_copies_resist_lt_2t_affine_cuts`, `Solution.lean`, `MMBeyondHalfRM3/ExtractionAndWalls.lean`)
For every $t \in \mathbb{N}$, take $t$ disjoint copies $f^{(b)}(y) := f_1(\pi_b(y))$ on $\mathbb{F}_2^{6t}$ ($b \in \operatorname{Fin} t$). On any affine subspace $W + s$ of codimension $< 2t$, at least one $f^{(b)}(\cdot + s)|_W$ is not of degree $\le 2$.

**Proof.** Consider the product of projections $\pi = (\pi_0, \dots, \pi_{t-1}) : \mathbb{F}_2^{6t} \xrightarrow{\sim} (\mathbb{F}_2^6)^t$. Writing $W_b := \pi_b(W) \le \mathbb{F}_2^6$, we have $W \le \prod_b W_b$ (under $\pi$), so $\dim W \le \sum_{b < t} \dim W_b$. Hence
$$\sum_{b < t} (6 - \dim W_b) \;\le\; 6t - \dim W \;<\; 2t,$$
so by pigeonhole some block $b$ satisfies $6 - \dim W_b \le 1$, i.e. $\dim W_b \ge 5$. Since $\pi_b$ surjects $W$ onto $W_b$, if $f^{(b)}(\cdot + s)|_W$ had degree $\le 2$, then $f_1(\cdot + \pi_b(s))|_{W_b}$ would have degree $\le 2$, contradicting Theorem 1.1. $\square$

*Scope remark:* Theorem 1.2 establishes optimality of the universal **linear coefficient $2t$** for simultaneous cubic-to-quadratic affine erasure in general ambient dimension ($6t$ variables). Inside the $2n^2$-variable $\mathrm{MM}_n$ input space, $6t \le 2n^2$ accommodates $t \le n^2 / 3$ (not $n^2 / 2$), so this does not assert a dimension-sensitive or $\mathrm{MM}_n$-specific erasure impossibility; also, assembling an `MCProgram` with `cubicSpanDim = t` from the $t$ disjoint copies is an elementary separate step not formalized inside `deg3_disjoint_copies_resist_lt_2t_affine_cuts`.

---

## 2. Arbitrary-Field Bounded-Slice-Rank Alternating 3-Form Kernel Theorem

### Theorem 2.1 (`alternating_trilinear_bounded_slice_rank_codim_le`, `Solution.lean`, `MMBeyondHalfRM3/RM3Dichotomy.lean`)
Let $K$ be **any** field (finite or infinite, any characteristic), $E$ a finite-dimensional $K$-vector space, and $T : E \to E \to E \to K$ a trilinear form satisfying $T(x, x, y) = 0$ and $T(x, y, y) = 0$ for all $x, y \in E$. If $\operatorname{rank}(T(a)) \le M$ for every $a \in E$, then
$$\dim_K E - \dim_K(\ker T) \;\le\; (M + 1)\left(M + \frac{M(M - 1)}{2}\right).$$

*External sharpening remark:* Theorem 2.1 is proved completely self-contained below; externally, Vaughan-Lee's classical breadth bound (as summarized by Skutin, *Sb. Math.*, DOI `10.1070/SM9350`) sharpens this codimension bound to $M(M + 1)/2$ (giving $105$ vs. our $1575$ at $M = 14$).

**Proof.** Alternatingness in slots $(1, 2)$ and $(2, 3)$ implies skew-symmetry under every transposition of $(x, y, z)$. Choose $a_0 \in E$ maximizing $m := \operatorname{rank}(T(a_0)) \le M$. Let $W := \ker(T(a_0))$ (codimension $m$) and choose a complement $U$ of $W$ ($\dim U = m$). Then $T(a_0)$ is nondegenerate on $U \times U$.

Define
$$W_1 := \{w \in W \mid \forall u_1, u_2 \in U,\; T(w, u_1, u_2) = 0\}.$$
Evaluating $w \mapsto (T(w, b_i, b_j))_{i < j}$ on a basis $\{b_1, \dots, b_m\}$ of $U$ gives $\operatorname{codim}_W(W_1) \le \binom{m}{2}$, hence $\operatorname{codim}_E(W_1) \le m + \binom{m}{2}$.

**Schur-Complement Orthogonality Lemma.** For every $w \in W_1$ and $v_2 \in W$ satisfying $T(w, u, v_2) = 0$ for all $u \in U$, we have $T(w, v_1, v_2) = 0$ for all $v_1 \in W$.
*Proof.* Suppose for contradiction $T(w, v_1, v_2) \ne 0$, and set $B := T(a_0 + w)$. On $U \times U$, $B = T(a_0)$ (since $w \in W_1$), so $B|_U : U \to U^*$ is bijective. Choose $u_1 \in U$ with $B(u_1, u') = -B(v_1, u')$ for all $u' \in U$, and set $v_1' := v_1 + u_1$. Then:
- For all $u \in U$, $B(u, v_2) = T(a_0, u, v_2) + T(w, u, v_2) = 0 + 0 = 0$ (as $v_2 \in W$ and by orthogonality).
- $B(v_1', v_2) = B(v_1, v_2) + B(u_1, v_2) = T(w, v_1, v_2) \ne 0$.
Hence $v_1' \notin U$, so $\dim(U \oplus K v_1') = m + 1$, and $B$ is injective on $U \oplus K v_1'$ (evaluating $B(u + c v_1', v_2) = c B(v_1', v_2) = 0$ forces $c = 0$, and then $B(u, \cdot)|_U = T(a_0)(u, \cdot)|_U = 0$ forces $u = 0$). Thus $\operatorname{rank}(T(a_0 + w)) \ge m + 1$, contradicting maximality of $m$. $\square$

Now pick a complement $Z_0$ of $W_1$ inside $W$, set $Z := U \oplus Z_0$ (so $Z \oplus W_1 = E$ and $d_Z := \dim Z \le \operatorname{codim}_E(W_1) \le m + \binom{m}{2}$), and choose a basis $\{z_1, \dots, z_{d_Z}\}$ of $Z$. Let $\pi_Z : E \to (E^*)^{d_Z}$ map $x \mapsto (T(z_i)(x))_i$, and set $W_3 := W_1 \cap \ker \pi_Z$.
- **Kernel inclusion $W_3 \le \ker T$:** For $v_2 \in W_3$, $T(z, v_2, \cdot) = 0$ for all $z \in Z$. Given $x = z_1 + w_1$ and $y = z_2 + w_2$ ($z_i \in Z$, $w_i \in W_1$), skew-symmetry kills $T(v_2, z_1, y)$ and $T(v_2, w_1, z_2)$, while for every $u \in U \le Z$ we have $T(w_1, u, v_2) = T(u, v_2, w_1) = 0$, so the Schur-Complement Lemma gives $T(w_1, w_2, v_2) = 0$, hence $T(v_2, w_1, w_2) = 0$. Thus $T(v_2) = 0$.
- **Codimension bound:** Since $\pi_Z(E) \le \prod_{i=1}^{d_Z} \operatorname{range}(T(z_i))$, we have $\operatorname{codim}_E(\ker \pi_Z) \le d_Z \cdot m$. Therefore
$$\operatorname{codim}_E(\ker T) \le \operatorname{codim}_E(W_3) \le \operatorname{codim}_E(W_1) + d_Z m \le (m + 1)\left(m + \binom{m}{2}\right) \le (M + 1)\left(M + \binom{M}{2}\right). \qquad \square$$

---

## 3. Prefix-Telescoping Two-Argument Polar-Form Rank `≤ 2 d`

### Theorem 3.1 (`MMBeyondHalfRM3.Proofs.deg3_polarForm_separable_rank_le_two_mul_dim`, `MMBeyondHalfRM3/RM3Dichotomy.lean`)
For every $d \in \mathbb{N}$ and every $f : \mathbb{F}_2^d \to \mathbb{F}_2$ with $\deg(f) \le 3$, there exist $G, H : \operatorname{Fin}(2d) \to \mathbb{F}_2^d \to \mathbb{F}_2$ such that for all $x, y \in \mathbb{F}_2^d$, the **two-argument polar form** of $f$ satisfies:
$$\operatorname{polarForm}(f)(x, y) := f(x + y) + f(x) + f(y) + f(0) = \sum_{r=0}^{2d-1} G_r(x) H_r(y).$$
*(Note: for a cubic $f$, $\operatorname{polarForm}(f)$ is generally not bilinear, only separable-rank-bounded; it is bilinear when $\deg(f) \le 2$.)*

**Proof.** Let $T(a, x, y) := \Delta_a \Delta_x \Delta_y f(0) = \operatorname{polarForm}(\Delta_a f)(x, y)$ be the trilinear form of $f$, and let $\operatorname{pref}(x, k) := (x_0, \dots, x_{k-1}, 0, \dots, 0)$ denote the length-$k$ prefix of $x$. Writing $\operatorname{pref}(x, k + 1) = \operatorname{pref}(x, k) + x_k e_k$ and telescoping from $k = 0$ to $d$:
$$\operatorname{polarForm}(f)(x, y) = \sum_{k=0}^{d-1} x_k \Bigl(\bigl(\Delta_{e_k} f(y) + \Delta_{e_k} f(0)\bigr) + T\bigl(e_k, \operatorname{pref}(x, k), y\bigr)\Bigr).$$
The first $d$ summands $x_k \cdot (\Delta_{e_k} f(y) + \Delta_{e_k} f(0))$ are already separable ($G_k(x) = x_k$, $H_k(y) = \Delta_{e_k} f(y) + \Delta_{e_k} f(0)$). Expanding $y = \sum_{j=0}^{d-1} y_j e_j$ in the third slot of $T$ turns the remaining sum into
$$\sum_{j=0}^{d-1} \left(\sum_{k=0}^{d-1} x_k T\bigl(e_k, \operatorname{pref}(x, k), e_j\bigr)\right) y_j,$$
which adds $d$ more separable terms ($G_{d+j}(x) = \sum_k x_k T(e_k, \operatorname{pref}(x, k), e_j)$, $H_{d+j}(y) = y_j$), for total separable rank $\le 2d$. $\square$

---

## 4. Self-Contained `RM(3, N)` Quarter-Weight Dichotomy

### Theorem 4.1 (`rm3_quarter_weight_dichotomy`, `Solution.lean`, `MMBeyondHalfRM3/RM3Dichotomy.lean`)
For every $N \in \mathbb{N}$ and every $f : \mathbb{F}_2^N \to \mathbb{F}_2$ with $\deg(f) \le 3$ and $4 \cdot \operatorname{wt}(f) \le 2^N$:
- **Either** there exists a linear functional $L : \mathbb{F}_2^N \to \mathbb{F}_2$ such that $f|_{\ker L}$ has degree $\le 2$ (1-cut),
- **Or** the two-argument polar form $\operatorname{polarForm}(f)$ has separable rank $\le 3150$ on $\mathbb{F}_2^N$ (0-cut).

*Literature context:* Classically, Kasami–Tokura (1970, *IEEE Trans. Inform. Theory* 16(6):752–759, DOI `10.1109/TIT.1970.1054545`) classifies Reed–Muller codewords of weight **strictly below** $2 d_{\min}$ ($< 2^{N-2}$ for $\mathrm{RM}(3, N)$), while the equality case $\operatorname{wt}(f) = 2^{N-2}$ falls in Kasami–Tokura–Azumi (1976, *Information and Control* 30(4):380–395, DOI `10.1016/S0019-9958(76)90355-7`, covering weights $< 2.5 d_{\min}$); see also Carlet–Feukoua–Sălăgean (2025, Corollary 9, DOI `10.1007/s10623-025-01702-z`) and Dickson (1901). Our proof below is 100% self-contained and invokes neither KT70 nor KTA76. Externally, KT70 + periodicity sharpens the essential-variable bound for 1-cut-resistant quarter-weight cubics to $7$ essential variables (two-argument polar-form rank $\le 14$, attained by $012 + 345 + 036$ of weight $32/128$, which survives all $254$ affine hyperplanes in $\mathbb{F}_2^7$).

**Proof.** Let $T$ be the alternating symmetric trilinear form of $f$ (`deg3_trilinear_form`), and $K_0 := \ker T$.

**Case 2a (Some $a \in K_0$ has $\Delta_a f \ne 0$).** Since $T(a) = 0$, $\operatorname{polarForm}(\Delta_a f) \equiv 0$, so $\Delta_a f(x) = L(x) + c$ is affine (`polarForm_eq_zero_iff_affine`), with $L(a) = \Delta_a \Delta_a f(0) = 0$.
- If $L = 0$, then $c = 1$, so $x \mapsto x + a$ flips $f$ everywhere, forcing $\operatorname{wt}(f) = 2^{N-1} > 2^{N-2}$, contradiction.
- If $L \ne 0$, pick $v$ with $L(v) = 1$. On the affine hyperplane $C_1 := \{x : L(x) + c = 1\}$ (size $2^{N-1}$), $x \mapsto x + a$ preserves $C_1$ and flips $f$, so $f$ takes the value $1$ on exactly $2^{N-2}$ points of $C_1$. Since $\operatorname{wt}(f) \le 2^{N-2}$, $f$ vanishes identically on $C_0 := \{x : L(x) + c = 0\}$.
  - If $c = 0$, then $f|_{\ker L} \equiv 0$ (degree $\le 2$).
  - If $c = 1$, then for $x \in \ker L$, $x + v \in C_0 \implies f(x + v) = 0 \implies f(x) = \Delta_v f(x)$, which has degree $\le 2$.

**Case 2b ($\forall a \in K_0, \Delta_a f = 0$).** Then $f$ is periodic on $K_0$. Choosing a complement $E \cong \mathbb{F}_2^d$ of $K_0$ and linear projection $\pi : \mathbb{F}_2^N \to \mathbb{F}_2^d$ with $f = f_E \circ \pi$, we get $\deg(f_E) \le 3$, $4 \cdot \operatorname{wt}(f_E) \le 2^d$, and $\ker T_E = \{0\}$.

Let $r(a) := \operatorname{rank}(T_E(a))$ (always even by `even_finrank_range_alternating`).

- **Branch 1 ($\forall a, r(a) \le 14$):** By Theorem 2.1 with $M = 14$ and $\ker T_E = \{0\}$,
  $$d \;\le\; 15 \cdot \left(14 + \binom{14}{2}\right) \;=\; 15 \cdot 105 \;=\; 1575.$$
  By Theorem 3.1, $\operatorname{polarForm}(f_E)$ has separable rank $\le 2d \le 3150$. Pulling back along $\pi$ gives separable rank $\le 3150$ for $\operatorname{polarForm}(f)$.

- **Branch 2 ($\exists a^*, r(a^*) \ge 16$):** Then $d \ge 16$ ($2^d \ge 65536$). Let $W(g) := \sum_{x \in \mathbb{F}_2^d} (-1)^{g(x)}$. From $4 \operatorname{wt}(f_E) \le 2^d$, $2 W(f_E) \ge 2^d$, so $128 W(f_E)^2 \ge 32 \cdot (2^d)^2$.
  Define $A := \{w : r(w) \le 4\}$, $S := \{w : r(w) = 2\}$, $B_4 := \{w : r(w) = 4\}$. Since $\ker T_E = \{0\}$ and $r(w)$ is even, $A = \{0\} \sqcup S \sqcup B_4$. By subadditivity $r(a^* + w) \ge 16 - r(w)$, $A$ and $a^* + A$ are disjoint, so $2 |A| \le 2^d$.
  For every $a \in \mathbb{F}_2^d$, the quadratic Walsh bound $W(\Delta_a f_E)^2 \le 2^d \cdot 2^{d - r(a)}$ (`walshZ2_deg2_bound_of_rank_ge`) gives $2^{r(a)/2} W(\Delta_a f_E) \le 2^d$. Summing $128 W(\Delta_a f_E)$ over all $a$ using $W(f_E)^2 = \sum_a W(\Delta_a f_E)$:
  - $a = 0$: $\le 128 \cdot 2^d = (16 + 112) 2^d$;
  - $a \in S$ ($r = 2$): $\le 64 \cdot 2^d = (16 + 48) 2^d$;
  - $a \in B_4$ ($r = 4$): $\le 32 \cdot 2^d = (16 + 16) 2^d$;
  - $a \in a^* + S$ ($r \ge 14$): $\le 1 \cdot 2^d = (16 - 15) 2^d$;
  - $a \in a^* + (\{0\} \cup B_4)$ ($r \ge 12$): $\le 2 \cdot 2^d = (16 - 14) 2^d$;
  - all other $a$ ($r \ge 6$): $\le 16 \cdot 2^d$.
  Canceling $2^d > 0$ and substituting $|B_4| = |A| - |S| - 1$ with $2|A| \le 2^d$ yields:
  $$32 \cdot 2^d \le 16 \cdot 2^d + 96 + 31 |S| + 2 |A| \le 17 \cdot 2^d + 96 + 31 |S| \implies 15 \cdot 2^d \le 96 + 31 |S|.$$
  Since $2^d \ge 65536$, $96 \cdot 52 = 4992 \le 5 \cdot 2^d$, giving **$25 \cdot 2^d \le 52 |S|$**.

  **Walsh–Parseval Convolution Pigeonhole (`walsh1_conv_exists_large_character`):** By subadditivity, $S + S \subseteq A$. Writing $\widehat{1_X}(u) := \sum_{x \in X} (-1)^{u \cdot x}$, Parseval and triple convolution give
  $$\sum_{u \ne 0} \widehat{1_S}(u)^2 = |S|(2^d - |S|) > 0, \qquad \sum_{u \ne 0} \widehat{1_S}(u)^2 \widehat{1_A}(u) = (2^d - |A|)|S|^2 \ge \frac{1}{2} 2^d |S|^2.$$
  By pigeonhole there exists $u_0 \ne 0$ with $2 (2^d - |S|) \widehat{1_A}(u_0) \ge 2^d |S|$. Combining with $25 \cdot 2^d \le 52 |S|$ gives $54 \widehat{1_A}(u_0) \ge 25 \cdot 2^d$.
  Let $H := \ker(x \mapsto u_0 \cdot x)$ ($|H| = 2^{d-1}$). Then $2 |A \setminus H| = |A| - \widehat{1_A}(u_0) \implies 54 |A \setminus H| \le 2^d$, and since $S \subseteq A$:
  $$649 |H| \le 702 |S \cap H| \quad \left(\text{so } |H \setminus (S \cap H)| \le \frac{53}{702} |H|\right).$$

  **Hyperplane Knockout:**
  1. $a^* \notin H$ (otherwise $a^* + (S \cap H) \subseteq H \setminus (S \cap H)$ would force $2 |S \cap H| \le |H|$, contradicting $649/702 > 1/2$).
  2. Letting $B_H := T_E(a^*)|_{H \times H}$, $\ker(B_H) \oplus \operatorname{span}(a^*) \le \ker(T_E(a^*))$ has codim $\ge 16$, so $\dim(\ker B_H) \le \dim H - 16$, i.e. $65536 |\ker B_H| \le |H|$.
  3. **Rank-4 Lemma (`rank4_of_symp_pair_and_perp`):** If $h \in (S \cap H) \setminus \ker B_H$ (pick $e_1 \in H$ with $T_E(h, a^*, e_1) = 1$) and $x, y \in H$ satisfy $B_H(h, x) = B_H(h, y) = 0$, then $T_E(h, x, y) = 0$. (If $T_E(h, x, y) = 1$, setting $x' = x + T_E(h, e_1, x) a^*$, $y' = y + T_E(h, e_1, y) a^*$ makes $T_E(h)$ have the $4 \times 4$ nondegenerate Gram block $J_2 \oplus J_2$ on $(a^*, e_1, x', y')$, forcing $r(h) \ge 4$, contradicting $h \in S$.)
  4. **Majority-Zero Step (`rm3_majority_kill_on_hyperplane`):** For fixed $x, y \in H$, let $K_{x,y} := H \cap \ker(T_E(a^*, x)) \cap \ker(T_E(a^*, y))$ (size $|K_{x,y}| \ge |H|/4$). The linear functional $\varphi(u) := T_E(u, x, y)$ on $K_{x,y}$ can be nonzero only on $(H \setminus (S \cap H)) \cup \ker B_H$, which has size
     $$\le \left(\frac{53}{702} + \frac{1}{65536}\right) |H| < \frac{1}{8} |H| \le \frac{1}{2} |K_{x,y}|.$$
     Hence $\varphi \equiv 0$ on $K_{x,y}$, proving $B_H(h, x) = B_H(h, y) = 0 \implies T_E(h, x, y) = 0$ for **all** $h, x, y \in H$.
  5. **8-Case Symmetry Knockout (`alternating_trilinear_eight_case_knockout`):** Splitting on $(B_H(h, x), B_H(h, y), B_H(x, y)) \in \mathbb{F}_2^3$:
     - $(0, 0, \ast)$: direct on $(h, x, y)$;
     - $(0, 1, 0)$: direct on $(x, h, y)$;
     - $(1, 0, 0)$: direct on $(y, h, x)$;
     - $(0, 1, 1)$: apply to $(h + x, x, y)$ and use $T_E(x, x, y) = 0$;
     - $(1, 0, 1)$: apply to $(h + y, x, y)$ and use $T_E(y, x, y) = 0$;
     - $(1, 1, 0)$: apply to $(x + y, h, x)$ and use $T_E(x, h, x) = 0$;
     - $(1, 1, 1)$: apply to $(h + x + y, h, x)$ and use $T_E(h, h, x) = T_E(x, h, x) = 0$.
     Thus $T_E \equiv 0$ on $H^3$, so $f_E|_H$ has degree $\le 2$, and pulling back $L := L_E \circ \pi$ gives $\deg(f|_{\ker L}) \le 2$. $\square$

---

## 5. End-to-End Peeling & Circuit Tensor-Rank Bounds (`1/2 → 1`, Deg-4 `d₂ + r · d₃`, Factor-2 `IsAffineSteppedAbove 2`)

*(Credit: The degree-quotient dimension invariant `degQuotDim` / `cubicSpanDim` and the four-fiber quarter-weight flattening strategy follow Yuki Obuchi. Our extraction bridge refines Strassen compression [Wigderson–Zuiddam 2025, Theorem 11.12; cf. Alman–Li CCC 2026 §5.4, `LIPIcs.CCC.2026.36`]; compare also Raz–Shpilka's matrix-multiplication lower bounds in the bounded-depth edge-count model, which is distinct from our arbitrary-depth multiplicative-complexity `MCCircuit` model.)*

### Theorem 5.1 (`track23_deg3_mc_f2mm_beyond_half`, `track23_deg3_mc_f2mm_linear_scale`, `deg3_non_erasure_one_cut_peeling`)
For every $n \in \mathbb{N}$ and every arbitrary-depth degree-3 `MCCircuit C` computing `f2MM n` over $\mathbb{F}_2$:
$$R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n - \lfloor \sqrt{\mathrm{cubicSpanDim}(C.\mathrm{program})} \rfloor}\right) \;\le\; 3150 \cdot C.\mathrm{mcSize}.$$
Moreover (**Corollary 5.1a**, `track23_deg3_mc_f2mm_linear_scale`), for every $\mathrm{num} < \mathrm{den}$ with $\mathrm{den} \cdot \mathrm{cubicSpanDim}(C.\mathrm{program}) \le \mathrm{num} \cdot n^2$, we unconditionally obtain
$$\left\lfloor\frac{(\mathrm{den} - \mathrm{num}) \cdot n}{2 \cdot \mathrm{den}}\right\rfloor \;\le\; n - \lfloor \sqrt{\mathrm{cubicSpanDim}(C.\mathrm{program})} \rfloor.$$

*Conditional asymptotic deduction (outside the Lean package):* Under the strictly external tensor-rank lower bound $R_{\mathbb{F}_2}(\mathrm{MM}_c) \ge c^{9/4}$ (not assumed or formalized inside this package), Theorem 5.1 yields $(n - \lfloor\sqrt{t}\rfloor)^{9/4} \le 3150\, m$, hence
$$t \;\ge\; \Bigl(\max\bigl\{0,\; n - (3150\, m)^{4/9}\bigr\}\Bigr)^2,$$
so $\liminf_{n \to \infty} t / n^2 \ge 1$ whenever $m = o(n^{9/4})$ (and more generally whenever $R_{\mathbb{F}_2}(\mathrm{MM}_c) = \omega(m)$ at $c = \Omega(n)$).

**Proof.** Induct on $k = \mathrm{degQuotDimOn}(P, 2, V)$ starting at $V = \top$. On $V$ (where every wire is `IsDegLe 3`), examine each gate $w_g = u_g \cdot v_g$. By `exists_quarter_weight_fiber`, pick $a_g, b_g \in \mathbb{F}_2$ such that $f_g := (u_g + a_g)(v_g + b_g) = w_g + b_g u_g + a_g v_g + a_g b_g$ has $4 \operatorname{wt}_V(f_g) \le 2^{\dim V}$.
- If $\deg(f_g|_V) \le 2$, then `light_deg2_polarForm_rank_le_two` gives $\operatorname{polarForm}(f_g|_V)$ separable rank $\le 2 \le 3150$ (since $4 \operatorname{wt} \le 2^d \implies 2 W \ge 2^d \implies$ alternating rank $< 4 \implies \le 2$).
- Otherwise $\neg\operatorname{IsDegLe}(2, f_g|_V)$, and Theorem 4.1 either yields a hyperplane $V_1 \le V$ ($\operatorname{codim}_V V_1 \le 1$) where $f_g|_{V_1}$ is `IsDegLe 2` — strictly dropping $\mathrm{degQuotDimOn}(P, 2)$ by $\ge 1$ via `degQuotDimOn_strict_drop_span` — or gives the two-argument $\operatorname{polarForm}(f_g|_V)$ separable rank $\le 3150$.
When no gate triggers a cut, we stop at $W$ with $\operatorname{codim}(W) \le \mathrm{cubicSpanDim}(C.\mathrm{program})$, and by induction on wire index every wire's two-argument `polarForm` on $W$ lies in the span of the $3150 \cdot m$ separable factors from the $m$ gate fibers. Feeding $W$ into the universal arbitrary-degree bi-polar bridge `separable_polarForm_span_tensor_rank_le` yields $R_{\mathbb{F}_2}(\mathrm{MM}_{n - \lfloor\sqrt{t}\rfloor}) \le 3150 m$. $\square$

### Theorem 5.2 (`track23_bounded_rank_deg4_beyond_track12` & `track23_affine_stepped_above3_beyond_half`)
For every $n, r \in \mathbb{N}$ and every unbounded-degree `IsRankBoundedAbove3 r` circuit $C$ computing `f2MM n` (where every gate wire exceeding degree $3$ admits an **existential equivalent factorization** through earlier wires $< N + g$ with a quadratic factor of symplectic half-rank $\le r$, strictly broader than restricting physical gate operands):
$$R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n - \lfloor \sqrt{d_2(C) + r \cdot d_3(C)} \rfloor}\right) \;\le\; 3150 \cdot C.\mathrm{mcSize}.$$
This strictly improves Track 12's **codimension budget** $2 d_2 + (r - 1) d_3$ for every $r \ge 1$ and $d_3 < d_2$ (**at rank multiplier `3150` vs `2`**), and breaks $1/2 \to 1$ whenever $r \cdot d_3 = o(n^2)$ (in particular for fixed $r$ and $d_3 = o(n^2)$). At $r = 0$ (`IsAffineSteppedAbove 3`, existential equivalent factorization with an affine factor), `track23_affine_stepped_above3_beyond_half` gives $R_{\mathbb{F}_2}(\mathrm{MM}_{n - \lfloor\sqrt{d_2(C)}\rfloor}) \le 3150 m$.

**Proof.** First, `alternating_exists_isotropic_codim_le` proves by induction on $r$ that any alternating bilinear form on $E$ of rank $\le 2r$ vanishes on a subspace $I \le E$ of codimension $\le r$ (splitting off a hyperbolic pair $(u, v)$ with $B(u, v) = 1$, applying IH on $H = \ker(B u) \cap \ker(B v)$, and taking $I = I_H \oplus \mathbb{F}_2 u$). Hence any `HasSympHalfRankLe r` quadratic becomes constant $c$ on a subspace $K$ of codim $\le r + 1$.

Now induct on the two-level potential $\Phi(V) := d_2(V) + r \cdot d_3(V)$. While some wire fails `IsDegLe 3` on $V$, pick the **first** gate $g_0$ with $\neg\operatorname{IsDegLe}(3, w_{g_0}|_V)$. All wires $< N + g_0$ are `IsDegLe 3` on $V$, so the other factor $v_{\mathrm{op}}$ in the existential equivalent factorization is `IsDegLe 3` on $V$. Cutting the rank-$\le r$ factor to a constant $c$ on $K \le V$ ($\operatorname{codim}_V K \le r + 1$) gives $w_{g_0}|_K = c \cdot v_{\mathrm{op}}|_K$:
1. $w_{g_0}$ drops from $\neg\operatorname{IsDegLe} 3$ on $V$ to $\operatorname{IsDegLe} 3$ on $K$, so $d_3(K) + 1 \le d_3(V)$.
2. $h := w_{g_0} + c \cdot v_{\mathrm{op}}$ vanishes identically on $K$ (hence $\operatorname{IsDegLe} 2$ on $K$), while $h$ cannot be $\operatorname{IsDegLe} 2$ on $V$ (otherwise $w_{g_0} = h + c v_{\mathrm{op}}$ would be $\operatorname{IsDegLe} 3$ on $V$), so $d_2(K) + 1 \le d_2(V)$.
Thus $\Phi(K) + (r + 1) \le \Phi(V)$ while $\operatorname{codim}_V K \le r + 1$. Once all wires are `IsDegLe 3` on $V_{\mathrm{mid}}$, Theorem 5.1 finishes in $\le d_2(V_{\mathrm{mid}})$ additional cuts, for total codimension $\le d_2(\top) + r \cdot d_3(\top)$. $\square$

### Theorem 5.3 (`track23_affine_stepped_above2_sharp` & `deg2_all_wires_polarForm_span_two_mul_m`)
For every arbitrary-depth `IsAffineSteppedAbove 2` circuit $C$ computing `f2MM n` (existential equivalent factorization through earlier wires $< N + g$ with an affine factor):
$$R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n - \lfloor \sqrt{d_2(C)} \rfloor}\right) \;\le\; 2 \cdot C.\mathrm{mcSize}.$$
*(Note: this establishes an unconditional factor-$2$ tensor-rank upper bound matching Track 19's degree-$2$ multiplier, not an optimality claim for the constant $2$ in $\mathrm{MM}$ circuits.)*

**Proof.** Peeling the first non-degree-2 gate in 1 cut drops $d_2$ by $\ge 1$, reaching $W$ ($\operatorname{codim} W \le d_2(C)$) where every wire is `IsDegLe 2`. On $W$, every gate $w_g = u_g v_g$ has a quarter-weight fiber $f_g = (u_g + a_g)(v_g + b_g)$ that is also `IsDegLe 2`, so `light_deg2_polarForm_rank_le_two` bounds the bilinear $\operatorname{polarForm}(f_g|_W)$ by separable rank $\le 2$ (even if $\deg(u_g) = \deg(v_g) = 2$), giving total separable rank $\le 2 m$. $\square$

---

## 6. Coupled & General-Projection Extraction Beyond Sandwich Walls

### 6.1 General Projection Beats Sandwich Wall by $\sqrt{n}$ (`general_proj_beats_sandwich_wall_by_sqrt_n`)
Over every field $K$ and every $n \ge 1$, on $V_{n-1} := \{(A, B) : \forall i < n - 1,\, j < n - 1,\; A_{ij} = 0\} \le \mathrm{Mat}_n(K)^2$ ($\operatorname{codim} = (n - 1)^2$, where sandwich extraction caps at $c = 1$), let $c := \lfloor \sqrt{n} \rfloor$. Embed $\operatorname{vec}(X)$ into the last row $n - 1$ of $A$ and $I_c \otimes Y$ into the top-left $c^2 \times c^2$ block of $B$:
$$\Phi_A(X)_{n - 1,\, r c + k} = X_{r, k}, \qquad \Phi_B(Y)_{r c + k,\, r c + j} = Y_{k, j} \qquad (0 \le r, k, j < c).$$
Then $(\Phi_A(X) \cdot \Phi_B(Y))_{n - 1,\, r c + j} = \sum_{k=0}^{c-1} X_{r, k} Y_{k, j} = (X Y)_{r, j}$. Reading off entry $(n - 1, r c + j)$ via a general linear projection $\pi : \mathrm{Mat}_n(K) \to_K \mathrm{Mat}_c(K)$ extracts exact $\mathrm{MM}_c$ for $c = \lfloor \sqrt{n} \rfloor$ over every field $K$.

### 6.2 Coupled $\mathrm{MM}_{n/2}$ on Codim-$n^2$ Graphs (`coupled_diagonal_extract_half_n`, `coupled_transpose_extract_half_n`)
Over every field $K$ and every $m \in \mathbb{N}$ ($n = 2m$):
- On $W_{\mathrm{diag}} = \{(A, A)\} \le \mathrm{Mat}_{2m}(K)^2$, setting $A_1(X) = \begin{pmatrix}0 & X \\ 0 & 0\end{pmatrix}$ and $A_2(Y) = \begin{pmatrix}0 & 0 \\ Y & 0\end{pmatrix}$ gives cross-term $A_1(X) A_2(Y) + A_2(Y) A_1(X) = \begin{pmatrix}X Y & 0 \\ 0 & Y X\end{pmatrix}$, whose top-left block is $X Y$.
- On $W_{\mathrm{trans}} = \{(A, A^\top)\} \le \mathrm{Mat}_{2m}(K)^2$, setting $A_1(X) = \begin{pmatrix}0 & X \\ 0 & 0\end{pmatrix}$ and $A_2(Y) = \begin{pmatrix}0 & 0 \\ 0 & Y^\top\end{pmatrix}$ gives $A_1(X) A_2(Y)^\top + A_2(Y) A_1(X)^\top = \begin{pmatrix}0 & X Y \\ (X Y)^\top & 0\end{pmatrix}$, whose top-right block is $X Y$.

### 6.3 Coupled Graph Annihilation Characterization (`coupled_graph_annihilation_iff_zero`)
For $n \ge 2$ and any linear $\Phi : \mathrm{Mat}_n(K) \to_K \mathrm{Mat}_n(K)$, suppose $A_1 \Phi(A_2) + A_2 \Phi(A_1) = 0$ for all $A_1, A_2 \in \mathrm{Mat}_n(K)$. Evaluating at $A_1 = E_{rr}$ ($r \ne i$) and $A_2 = E_{ij}$: the $(r, s)$-entry of $E_{rr} \Phi(E_{ij}) + E_{ij} \Phi(E_{rr})$ equals $\Phi(E_{ij})_{rs}$ (since $r \ne i$), forcing $\Phi(E_{ij})_{rs} = 0$ for all $r \ne i$ and all $s$. Applying the same with $A_1 = E_{qi}$ ($q \ne i$): the $(q, s)$-entry of $E_{qi} \Phi(E_{ij}) + E_{ij} \Phi(E_{qi})$ equals $\Phi(E_{ij})_{is}$ (since $q \ne i$), forcing $\Phi(E_{ij})_{is} = 0$ as well. Hence $\Phi(E_{ij}) = 0$ for all $i, j$, so $\Phi = 0$. $\square$

---

## 7. Master Concordance of All 22 Public Theorems

### Headline Theorems Exported in `Solution.lean` (Verified Against `Challenge.lean`)

| Theorem (`MMBeyondHalfRM3.*`) | Proof Module | Summary |
|---|---|---|
| `alternating_trilinear_bounded_slice_rank_codim_le` | `RM3Dichotomy.lean` | Arbitrary-field alternating 3-form kernel codim $\le (M + 1)(M + \binom{M}{2})$ |
| `rm3_quarter_weight_dichotomy` | `RM3Dichotomy.lean` | Self-contained `RM(3, N)` quarter-weight dichotomy (`1`-cut `IsDegLe 2` or `0`-cut polar-form rank `≤ 3150`) |
| `track23_deg3_mc_f2mm_beyond_half` | `CircuitBounds.lean` | Arbitrary-depth deg-3 `f2MM n` circuit: `f2MMTensorRank (n - Nat.sqrt (cubicSpanDim C.program)) ≤ 3150 * C.mcSize` |
| `track23_deg3_mc_f2mm_linear_scale` | `CircuitBounds.lean` | Linear-scale deg-3 extraction for every `num / den < 1` |
| `track23_affine_stepped_above3_beyond_half` | `CircuitBounds.lean` | Unbounded-degree `IsAffineSteppedAbove 3`: `f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2)) ≤ 3150 * C.mcSize` |
| `track23_affine_stepped_above2_sharp` | `CircuitBounds.lean` | Arbitrary-depth `IsAffineSteppedAbove 2` factor-`2` upper bound: `≤ 2 * C.mcSize` |
| `track23_bounded_rank_deg4_beyond_track12` | `CircuitBounds.lean` | Unbounded-degree `IsRankBoundedAbove3 r`: `f2MMTensorRank (n - Nat.sqrt (d₂ + r * d₃)) ≤ 3150 * C.mcSize` |
| `deg3_single_gate_resists_one_affine_cut` | `ExtractionAndWalls.lean` | 6-var single-gate cubic `deg3WallFn` drops in 2 cuts and resists every codim-`≤ 1` affine cut |
| `deg3_disjoint_copies_resist_lt_2t_affine_cuts` | `ExtractionAndWalls.lean` | `t` disjoint copies on `6 t` vars resist every codim-`< 2 t` affine cut |
| `general_proj_beats_sandwich_wall_by_sqrt_n` | `ExtractionAndWalls.lean` | Over every field `K`, general linear output projection extracts `MM_{⌊√n⌋}` on `V_{n-1}` |
| `coupled_diagonal_extract_half_n` | `ExtractionAndWalls.lean` | Over every field `K`, coupled `MM_m` extraction on codim-`(2m)²` diagonal graph `{(A, A)}` |
| `coupled_transpose_extract_half_n` | `ExtractionAndWalls.lean` | Over every field `K`, coupled `MM_m` extraction on codim-`(2m)²` transpose graph `{(A, Aᵀ)}` |
| `coupled_graph_annihilation_iff_zero` | `ExtractionAndWalls.lean` | Over every field `K` (`n ≥ 2`), `{(A, Φ A)}` annihilates cross-term iff `Φ = 0` |

### Public Supporting Theorems (`MMBeyondHalfRM3.Proofs.*`)

| Theorem (`MMBeyondHalfRM3.Proofs.*`) | Module | Summary |
|---|---|---|
| `polarized_rank_nullity_split` | `ExtractionAndWalls.lean` | Dual-free Rank-Nullity split of any coupled subspace `V ≤ Mat_n(K)²` over every field `K` |
| `rect_row_filtration_sharp` | `ExtractionAndWalls.lean` | Exact pointwise-sharp rectangular back-substitution over every field `K` |
| `polarized_sharp_square_extraction` | `ExtractionAndWalls.lean` | Exact pointwise-sharp square polarized extraction `c = n - Nat.sqrt h` over every field `K` |
| `separable_polarForm_span_tensor_rank_le` | `ExtractionAndWalls.lean` | Universal arbitrary-degree bi-polar separable-rank tensor-rank bridge |
| `even_finrank_range_alternating` | `RM3Dichotomy.lean` | Even rank of every alternating bilinear form over every field `K` |
| `deg3_polarForm_separable_rank_le_two_mul_dim` | `RM3Dichotomy.lean` | Prefix-telescoping two-argument polar-form separable rank `≤ 2 d` |
| `deg3_non_erasure_one_cut_peeling` | `CircuitBounds.lean` | Non-erasure 1-cut peeling on arbitrary subspaces for degree-3 `MCProgram`s |
| `alternating_exists_isotropic_codim_le` | `CircuitBounds.lean` | Pure-induction isotropic subspace of codim `≤ r` for rank-`≤ 2r` alternating forms over `𝔽₂` |
| `deg2_all_wires_polarForm_span_two_mul_m` | `CircuitBounds.lean` | Arbitrary-depth quadratic wire two-argument polar-form span of dimension `≤ 2 m` |

---

## 8. Verification Commands

```bash
LEAN_NUM_THREADS=1 lake build Challenge
LEAN_NUM_THREADS=1 lake build --wfail MMBeyondHalfRM3 Solution Audit
LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true Audit.lean
python3 -W error -B verify_track23_proof.py
```
