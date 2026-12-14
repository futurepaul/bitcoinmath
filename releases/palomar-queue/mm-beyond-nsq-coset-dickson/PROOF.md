# Complete Mathematical Exposition & Theorem Concordance (`mm-beyond-nsq-coset-dickson`)

All theorems below are **100% formalized and machine-checked** in [`MMBeyondNSq/`](./MMBeyondNSq/) and exported through [`Solution.lean`](./Solution.lean) (zero `sorry` in `Solution.lean`, `MMBeyondNSq.lean`, and `MMBeyondNSq/`, zero warnings under `--wfail`, pure Mathlib4, axioms strictly `[propext, Classical.choice, Quot.sound]`; [`Challenge.lean`](./Challenge.lean) provides the corresponding 31 headline theorem signatures with intentional `sorry` stubs verified against `Solution.lean` by [`Audit.lean`](./Audit.lean), with zero `sorry` in definitions). Independent algebraic and finite-field cross-checks are provided in [`verify_track30.py`](./verify_track30.py).

---

## Section 1. Coset Dickson Cross-Polar Rank Theorem & Coupled Splits

### Theorem 1.1 (`coset_dickson_cross_polar_rank_le_two`)
Let $E_1, E_2$ be finite-dimensional $\mathbb{F}_2$-vector spaces ($d_i = \dim E_i$), and let $F : E_1 \times E_2 \to \mathbb{F}_2$ satisfy:
1. $F(x, y) = G(x, y) + H(y)$ where $\deg(G) \le 2$ (`IsDegLe 2 G`) and $H : E_2 \to \mathbb{F}_2$ has **arbitrary degree**;
2. Quarter-weight: $4 \cdot \operatorname{wt}(F) \le 2^{d_1 + d_2}$.

Then the cross-polar bilinear form
$$\varphi(x, y) := \operatorname{polarForm}(F)((x, 0), (0, y)) = G(x, y) + G(x, 0) + G(0, y) + G(0, 0)$$
has $\mathbb{F}_2$-bilinear rank $\operatorname{rank}_{\mathbb{F}_2}(\varphi) \le 2$ (hence separable rank $\le 2$ with **zero cuts**).

**Proof.**
1. *Pure-$E_2$ cancellation:* Because $H$ depends only on $y$, $H(y) + H(0) + H(y) + H(0) = 0$, so $\operatorname{polarForm}(F)((x, 0), (0, y)) = \operatorname{polarForm}(G)((x, 0), (0, y)) =: \varphi(x, y)$, which is bilinear in $(x, y)$ since $\deg(G) \le 2$.
2. *Decomposition along $x$:* Define $q(x) := G(x, 0)$ and $B_q(x_1, x_2) := \operatorname{polarForm}(q)(x_1, x_2)$ (alternating bilinear of even rank $2r := \dim \operatorname{range} B_q$ by `MMBeyondNSq.Proofs.even_finrank_range_alternating`). On $K := \ker B_q$, $\ell_q(a) := q(a) + q(0)$ is linear ($\ell_q \in K^*$). For each $y \in E_2$, define $\psi(y) := \varphi(\cdot, y)|_K \in K^*$ (a linear map $\psi : E_2 \to K^*$).
3. *Squared Walsh sum on each fiber $f_y(x) := F(x, y) = q(x) + \varphi(x, y) + c_y$:*
   For fixed $y \in E_2$, letting $W(y) := \sum_{x \in E_1} (-1)^{F(x, y)} \in \mathbb{Z}$,
   $$W(y)^2 = \sum_{a, x \in E_1} (-1)^{F(x + a, y) + F(x, y)} = \sum_{a \in E_1} (-1)^{q(a) + q(0) + \varphi(a, y)} \sum_{x \in E_1} (-1)^{B_q(a, x)}.$$
   The inner sum equals $2^{d_1}$ when $a \in K = \ker B_q$ and $0$ otherwise. For $a \in K$, $q(a) + q(0) + \varphi(a, y) = (\ell_q + \psi(y))(a)$ is linear on $K$, so:
   $$W(y)^2 = \begin{cases} 2^{d_1 + \dim K} = 2^{2 d_1 - 2 r}, & \text{if } \psi(y) = \ell_q, \\ 0, & \text{otherwise.} \end{cases}$$
   In particular, $W(y) \le 2^{d_1 - r}$ on the affine fiber $S := \{y \in E_2 : \psi(y) = \ell_q\}$, and $W(y) = 0$ off $S$.
4. *Counting $S$:* Quarter-weight $4 \operatorname{wt}(F) \le 2^{d_1 + d_2}$ gives $2 \sum_y W(y) = 2(2^{d_1 + d_2} - 2 \operatorname{wt}(F)) \ge 2^{d_1 + d_2} > 0$, so $S$ is nonempty and hence a coset of $\ker \psi$ of cardinality $|S| \le |\ker \psi| = 2^{d_2 - \operatorname{rank} \psi}$.
5. *Quarter-weight squeeze:*
   $$2^{d_1 + d_2} \le 2 \sum_{y \in E_2} W(y) \le 2 \cdot |S| \cdot 2^{d_1 - r} \le 2^{1 + (d_2 - \operatorname{rank} \psi) + (d_1 - r)}.$$
   Comparing exponents gives $r + \operatorname{rank} \psi \le 1$.
6. *Rank bound on $\varphi$:* Restricting linear functionals from $E_1^*$ to $K^*$ gives $\mathrm{res}_K : E_1^* \to K^*$ with $\ker(\mathrm{res}_K) = \operatorname{Ann}(K)$ of dimension $d_1 - \dim K = 2r$ and $\mathrm{res}_K(\operatorname{range} \varphi) = \operatorname{range} \psi$. By rank-nullity on $\mathrm{res}_K|_{\operatorname{range} \varphi}$,
   $$\operatorname{rank} \varphi = \dim(\operatorname{range} \psi) + \dim(\operatorname{range} \varphi \cap \operatorname{Ann}(K)) \le \operatorname{rank} \psi + 2r \le 2(r + \operatorname{rank} \psi) \le 2. \qquad \square$$

### Theorem 1.2 (`coset_dickson_coupled_B`, `coset_dickson_coupled_A`, `pureB_cross_polar_zero`, `pureA_cross_polar_zero`, `aff_mul_pureB_cross_polar_rank_le_one`, `aff_mul_pureA_cross_polar_rank_le_one`)
Let $V \le \operatorname{Mat}_n(\mathbb{F}_2)^2$ be any subspace, and let $(V_A, V_B, \Lambda)$ be any $B$-anchored coupled split with $\dim V_A + \dim V_B = \dim V$, $(A, 0) \in V$ for $A \in V_A$, and $(\Lambda B, B) \in V$ for $B \in V_B$ (obtained for every subspace via `MMBeyondNSq.Proofs.polarized_rank_nullity_split`, with symmetric $A$-anchored counterpart `MMBeyondNSq.Proofs.polarized_rank_nullity_split_A`). The linear isomorphism $e : V_A \times V_B \xrightarrow{\sim} V$ given by $(A_1, B_2) \mapsto (A_1 + \Lambda B_2, B_2)$ satisfies:
- Any arbitrary-degree pure-$B$ function $h(B)$ pulls back along $e$ to a function of $B_2$ alone, hence has cross-polar form identically $0$ (`pureB_cross_polar_zero`).
- Any single gate $u(A, B) \cdot v(B)$ with `IsDegLe 1 u` and arbitrary-degree `IsPureB V v` pulls back along $e$ to $(\ell_A(A_1) + \ell'_B(B_2)) \cdot h(B_2)$, whose cross-polar form is $\ell_A(A_1) \cdot (h(B_2) + h(0))$, of separable rank $\le 1$ (`aff_mul_pureB_cross_polar_rank_le_one`).
- Any quarter-weight function $f \in \operatorname{Deg}_{\le 2}(V) + \operatorname{Pure}_B(V)$ pulls back to $G(A_1, B_2) + H(B_2)$ with $\deg G \le 2$, hence has cross-polar rank $\le 2$ (`coset_dickson_coupled_B`).
Symmetric statements hold for the $A$-anchored split $(A_1, \Lambda' A_1) + (0, B_2)$. $\square$

---

## Section 2. Front A: One-Sided `d_mix` Sharpening & Explicit `≥ n²` Separation Circuit

### Definitions & Peeling (`deg3_pureB_coset_dickson_peeling`, `deg3_pureA_coset_dickson_peeling`, `track30_pureB_prep_mc_f2mm`, `track30_pureA_prep_mc_f2mm`, `track30_deg3_mc_f2mm_d_mix`)
For $V \le \mathbb{F}_2^{2n^2}$, let $\mathcal{Q}_B(V) := \operatorname{Deg}_{\le 2}(V) + \operatorname{Pure}_B(V)$ (`deg2PureBSubmodule V`) and define
$$\mathrm{mixedCubicSpanDimOnB}(P, V) := \dim_{\mathbb{F}_2} \operatorname{span}\bigl\{\, w_i|_V \bmod \mathcal{Q}_B(V) : i < 2n^2 + m \,\bigr\},$$
and symmetrically $\mathrm{mixedCubicSpanDimOnA}(P, V)$ modulo $\mathcal{Q}_A(V) := \operatorname{Deg}_{\le 2}(V) + \operatorname{Pure}_A(V)$, with
$$d_{\mathrm{mix}}(P) := \min\bigl(\mathrm{mixedCubicSpanDimB}(P),\, \mathrm{mixedCubicSpanDimA}(P)\bigr) \le \mathrm{cubicSpanDim}(P).$$

A program satisfies `IsDeg3OrPureBPrepOn P V` if every gate wire $w_g$ ($g < m$) on $V$ satisfies at least one of:
1. $w_g|_V \in \operatorname{Pure}_B(V)$ (arbitrary degree);
2. $w_g|_V = u \cdot v$ with $\deg u \le 1$ and $v \in \operatorname{Pure}_B(V)$ (arbitrary degree); OR
3. $w_g|_V = u_g \cdot v_g$ where $u_g, v_g$ are affine combinations of earlier wires ($< N + g$) and **all three** functions $w_g|_V$, $u_g|_V$, and $v_g|_V$ satisfy `IsDegLe 3`.

*(Scope note: an individual $\mathrm{Aff} \cdot \mathrm{Pure}_B$ gate in Branch 2 has a zero-cut rank-$\le 1$ cross-polar decomposition, even though on $V = \top$ ($n \ge 2$) a mixed cubic such as $a_0 b_0 b_1$ does not lie in $\mathcal{Q}_B(\top)$ and may still contribute to `mixedCubicSpanDimB`.)*

**Peeling proof (strong induction on $k = \mathrm{mixedCubicSpanDimOnB}(P, V)$):**
1. **Drop case:** If there exists $V_1 \le V$ with $\dim V - \dim V_1 \le 1$ and $\mathrm{mixedCubicSpanDimOnB}(P, V_1) + 1 \le \mathrm{mixedCubicSpanDimOnB}(P, V)$, restrict `IsDeg3OrPureBPrepOn` to $V_1$ and recurse on $k' < k$. Total codimension loss is at most $1 + k' \le k$.
2. **Stall case (no 1-cut drops $\mathrm{mixedCubicSpanDimOnB}$):** Keep $W = V$ ($0$ additional cuts). Fix any $B$-anchored coupled split $(W_A, W_B, \Lambda)$ of $V$. For every gate $g < m$:
   - *Branch 1 ($w_g \in \operatorname{Pure}_B$):* `pureB_cross_polar_zero` gives cross-polar rank $0$.
   - *Branch 2 ($w_g = u \cdot v$ with $\deg u \le 1, v \in \operatorname{Pure}_B$):* `aff_mul_pureB_cross_polar_rank_le_one` gives cross-polar rank $\le 1 \le 3150$.
   - *Branch 3 ($w_g = u_g v_g$ with $w_g, u_g, v_g$ all `IsDegLe 3`):* By Yuki Obuchi's four-fiber pigeonhole (`MMBeyondNSq.Proofs.exists_quarter_weight_fiber`), pick $(a, b) \in \mathbb{F}_2^2$ so $f_g := (u_g + a)(v_g + b) = w_g + b u_g + a v_g + a b$ has quarter-weight ($4 \operatorname{wt}(f_g) \le 2^{\dim V}$).
     - If $f_g \in \mathcal{Q}_B(V)$, `coset_dickson_coupled_B` directly gives cross-polar rank $\le 2 \le 3150$.
     - If $f_g \notin \mathcal{Q}_B(V)$, then $f_g$ satisfies `IsDegLe 3` and quarter-weight. Apply the embedded `RM(3)` quarter-weight dichotomy (`MMBeyondNSq.Proofs.rm3_quarter_weight_dichotomy`): the hyperplane-drop branch would yield a codim-$\le 1$ subspace $V_1 = \ker L_V \le V$ on which $f_g|_{V_1} \in \operatorname{Deg}_{\le 2}(V_1) \subseteq \mathcal{Q}_B(V_1)$; because $f_g$ is an affine combination of circuit wires, $[f_g] \ne 0$ in $V$ and $[f_g] = 0$ in $V_1$, forcing $\mathrm{mixedCubicSpanDimOnB}(P, V_1) + 1 \le \mathrm{mixedCubicSpanDimOnB}(P, V)$ and contradicting the stall hypothesis! Hence the rank-$\le 3150$ `polarForm` branch holds, specializing to cross-polar rank $\le 3150$.
3. **Wire-index assembly & end-to-end bounds:** Inducting on wire index places every wire's cross-polar form on $W_A \times W_B$ in a single $3150 m$-dimensional separable span. Composing with Track 23's `polarized_sharp_square_extraction` (`MMBeyondNSq.Proofs.polarized_sharp_square_extraction`) and the cross-polar tensor-rank bridge (`MMBeyondNSq.Proofs.cross_polar_rect_tensor_rank_le_B`) proves `track30_pureB_prep_mc_f2mm`:
   $$R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n - \lfloor \sqrt{\mathrm{mixedCubicSpanDimB}(C)} \rfloor}\right) \;\le\; 3150 \cdot C.\mathrm{mcSize},$$
   and symmetrically `track30_pureA_prep_mc_f2mm` via `polarized_sharp_square_extraction_A` and `cross_polar_rect_tensor_rank_le_A`. Every `IsDegLeProgram 3` circuit satisfies both predicates simultaneously, yielding `track30_deg3_mc_f2mm_d_mix` with $d_{\mathrm{mix}}(C)$. $\square$

### Explicit `≥ n²` Separation Circuit (`track30_pureB_separation_exceeds_nsq`)
For every $n \ge 2$ ($M := n^2 \ge 4$, $N := 2M$), construct `MMBeyondNSq.Proofs.pureBSeparationCircuit n` ($\mathrm{mcSize} = 2M + n^3$):
- **Phase 1 ($2M$ AND gates, unused by outputs):** For $t = 0, \dots, M - 1$, compute $q_t = b_t b_{(t+1)\bmod M}$ and $c_t = q_t \cdot b_{(t+2)\bmod M} = b_t b_{(t+1)\bmod M} b_{(t+2)\bmod M}$.
- **Phase 2 ($n^3$ AND gates):** Schoolbook products $a_{i, r} b_{r, j}$ for $i, j, r \in \operatorname{Fin} n$, summed at outputs to compute `f2MM n`.
- Every wire has degree $\le 3$ (`IsDegLeProgram 3`); Phase-1 wires lie in $\operatorname{Pure}_B$ and Phase-2 wires have degree $\le 2$, so `mixedCubicSpanDimB = 0` $\implies$ `d_mix = 0` $\implies$ `f2MMTensorRank n ≤ 3150 * C.mcSize`.
- Conversely, for $M \ge 4$, the $M$ cyclic triples $\{t, (t+1)\bmod M, (t+2)\bmod M\}$ are pairwise distinct 3-element sets, so the 3rd discrete derivative along $(e_{M+s}, e_{M+(s+1)\bmod M}, e_{M+(s+2)\bmod M})$ evaluates on $c_t$ to $\delta_{s, t}$, proving $n^2 \le \mathrm{cubicSpanDim}$ and $n - \lfloor\sqrt{\mathrm{cubicSpanDim}}\rfloor = 0$ (demonstrating that raw `cubicSpanDim` is fooled by dead/pure-side cubic preprocessing whereas `d_mix` ignores it). *(Stated existentially in `Challenge.lean`/`Solution.lean` so `Challenge.lean` leaks zero circuit witness.)* $\square$

---

## Section 3. Front A Rim Walls (`30A`, `30B`, `30C`)

All cross-polar separable-rank lower bounds use `MMBeyondNSq.Proofs.separable_rank_ge_of_identity_submatrix`: an explicit $k \times k$ identity submatrix in $M(x_i, y_j) = \sum_{r=1}^R G_r(x_i) H_r(y_j)$ forces surjectivity of $\mathbb{F}_2^R \to \mathbb{F}_2^k$, hence $k \le R$.

- **Wall 30A (`wall30A_coupling_asymmetry_pureA`, `wall30A_coupling_asymmetry_quadA_linB`):** At $n_A = n_B = 4$ and $\Lambda = I$:
  - Pure-$A$ cubic $f_A(a, b) = a_0(a_1 a_2 + a_2 a_3) = a_0 a_2(a_1 + a_3)$ has $\operatorname{wt}(f_A) = 32 \le 64$ and coupled cross-polar form $\operatorname{polarForm}(f_A)((a, 0), (b, b))$ containing an explicit $6 \times 6$ identity submatrix at $a \in \{1..6\}$, $b \in \{6..1\}$ (4-bit binary) — Lean lower bound **$\ge 6 > 2$** (`verify_track30.py`: exact rank $= 6$).
  - Mixed $(2, 1)$ cubic $f_{q\ell}(a, b) = (a_0 a_1 + a_2 a_3) b_0$ has $\operatorname{wt}(f_{q\ell}) = 48 \le 64$ and coupled cross-polar form containing an explicit $4 \times 4$ identity submatrix — Lean lower bound **$\ge 4 > 2$** (`verify_track30.py`: exact rank $= 4$).
- **Wall 30B (`wall30B_product_subspace_uncoupled_cut`):** On $\mathbb{F}_2^{k+1} \times \mathbb{F}_2^{k+1}$, $g_k(a, b) = (a_0 + b_0) \sum_{i=1}^k a_i b_i$ has quarter-weight ($4 \operatorname{wt}(g_k) \le 2^{2k+2}$), vanishes on the single coupled hyperplane $a_0 + b_0 = 0$, yet on **any** uncoupled $A$-hyperplane $\ker L_A$, $\ker L_A \cap \{a_0 = 0\}$ has dimension $\ge k - 1$ inside $\{0\} \times \mathbb{F}_2^k$, yielding $(k - 1)$ linearly independent vectors $v_i$ and dual vectors $w_j$ with $v_i \cdot w_j = \delta_{ij}$; testing at $a = (0, v_i)$ and $b = (1, w_j)$ gives a $(k - 1) \times (k - 1)$ identity submatrix ($\mathrm{rank} \ge k - 1$), and symmetrically for any uncoupled $B$-hyperplane (forcing $\ge 2$ uncoupled cuts for any target rank $< k - 1$).
- **Wall 30C (`wall30C_linear_span_trap_affA_quadB`):** On $\mathbb{F}_2^k \times \mathbb{F}_2^{k+1}$, $h_k(a, b) = b_0 \sum_{i=1}^k a_i b_i \in \operatorname{Span}(\mathrm{Aff}_A \cdot \mathrm{Quad}_B)$ satisfies quarter-weight ($4 \operatorname{wt}(h_k) \le 2^{2k+1}$), obvious separable rank $\le k$, and contains a $k \times k$ identity submatrix at $a = e_i$, $b = (1, e_j)$ (exact rank $= k$). $\square$

---

## Section 4. Front B1: Asymmetric `(h_A, h_B)`, Wall `30D`, Off-Diagonal (`5/4 n²`) & Direct (`7/6 n²`) Diagonal Compression, & `f2MatSq`

### 4.1 Asymmetric Extraction & Balanced Product Wall (`asymmetric_rect_extraction_sharp`, `asymmetric_square_extraction_sharp`, `asymmetric_square_exceeds_nsq_at_c1`, `wall30D_balanced_product_annihilation`)
Over every field $K$, applying `MMBeyondNSq.Proofs.rect_row_filtration_sharp` (Track 19 / Track 23 arbitrary-field refinement of Wigderson–Zuiddam Thm 11.12) first to $V_A \le \operatorname{Mat}_{n \times n}(K)$ with parameters $(n, n, w, p)$ and second to $W_C^\top = \{C \in \operatorname{Mat}_{w \times n}(K) : T C \in V_B\}^\top$ with parameters $(n, w, k, q)$ extracts exact $\mathrm{MM}_{p, k, q}$ whenever $h_A < (n - p + 1)(n - w + 1)$ and $h_B < (n - q + 1)(w - k + 1)$. Setting $p = k = q = c$, $D := n - c + 1$, $a := \lfloor h_A / D \rfloor$, $w := n - a$ works whenever $\lfloor h_A / D \rfloor + \lfloor h_B / D \rfloor < D$, allowing $h_A + h_B$ up to $D^2 + D - 2$ ($n^2 + n - 2 > n^2$ at $c = 1$ for $n \ge 3$).

Conversely (`wall30D_balanced_product_annihilation`), over every field $K$ and every $r \le n$, taking $V_A = \{A : A_{\cdot, j} = 0\ \forall j \ge r\}$ ($\operatorname{codim} = (n - r)n$) and $V_B = \{B : B_{i, \cdot} = 0\ \forall i < r\}$ ($\operatorname{codim} = r n$) yields $h_A + h_B = n^2$ (100% balanced $h_A = h_B = n^2 / 2$ when $n = 2m, r = m$) with $A B = 0$ identically. $\square$

### 4.2 Sharp Off-Diagonal Squaring Compression Beyond `h = n²` (`offdiag_diagonal_extraction_beyond_nsq`)
Let $K$ be **any** field and $U \le \operatorname{Mat}_n(K)$ any subspace of codimension $\le h_0$ (so the diagonal embedding $W_{\mathrm{diag}} = \{(A, A) : A \in U\} \le \operatorname{Mat}_n(K)^2$ has total codimension $n^2 + \operatorname{codim}(U) \le n^2 + h_0$, strictly $> n^2$ whenever $U$ is proper). Set $m := \lfloor n / 2 \rfloor$ and $c := m - \lfloor \sqrt{h_0} \rfloor$.
1. **Classical off-diagonal embedding:** Define the injective linear map $J : \operatorname{Mat}_m(K)^2 \hookrightarrow \operatorname{Mat}_n(K)$ by
   $$J(A, B) := \begin{bmatrix} 0 & A & 0 \\ B & 0 & 0 \\ 0 & 0 & 0 \end{bmatrix}$$
   (zero-padded when $n = 2m + 1$ is odd).
2. **Codimension pullback:** Let $V := J^{-1}(U) \le \operatorname{Mat}_m(K)^2$. By injectivity of $J$ and Grassmann's formula,
   $$\operatorname{codim}_{\operatorname{Mat}_m(K)^2}(V) = 2 m^2 - \dim(U \cap \operatorname{range} J) = \dim(U + \operatorname{range} J) - \dim U \le n^2 - \dim U \le h_0.$$
3. **Track 23 polarized extraction & anticommutator cancellation:** Applying `MMBeyondNSq.Proofs.polarized_sharp_square_extraction` (Track 23) to $V$ yields $\Phi_A, \Phi_B, \Lambda, P_0, Q_0$ with $(\Phi_A X, 0) \in V$, $(\Lambda(\Phi_B Y), \Phi_B Y) \in V$, and $P_0(\Phi_A X \cdot \Phi_B Y) Q_0 = X Y$. Setting $\Phi_1(X) := J(\Phi_A X, 0) \in U$, $\Phi_2(Y) := J(\Lambda(\Phi_B Y), \Phi_B Y) \in U$, $P := [P_0 \mid 0]$, $Q := \begin{bmatrix} Q_0 \\ 0 \end{bmatrix}$:
   - Top-left $m \times m$ block of $\Phi_1(X)\Phi_2(Y)$ is $\Phi_A X \cdot \Phi_B Y$;
   - Top-left $m \times m$ block of $\Phi_2(Y)\Phi_1(X)$ is $0$ (since columns $< m$ of $J(\Phi_A X, 0)$ are zero).
   Hence $P \cdot (\Phi_1(X)\Phi_2(Y) + \Phi_2(Y)\Phi_1(X)) \cdot Q = X Y$. Exact finite-$n$ positivity: $c > 0 \iff h_0 < \lfloor n / 2 \rfloor^2$ (asymptotic rate $1/4$, diagonal codimension up to $(5/4) n^2$). $\square$

### 4.3 Companion Direct Block-Orthogonal Compression (`coupled_diagonal_extraction_beyond_nsq`)
As a companion direct geometric extraction without off-diagonal reduction, set $r := \lfloor n / 2 \rfloor$, $s := n - r \ge r$, $c := r - \lfloor \sqrt{3 h_0 / 2} \rfloor$. Strictly positive **iff $3 h_0 < 2 \lfloor n / 2 \rfloor^2$** (note odd-$n$ counterexample to naive $h_0 < n^2 / 6$: at $n = 5, h_0 = 3 < 25/6$, $c = 2 - 2 = 0$; asymptotic rate $1/6$, diagonal codimension up to $(7/6) n^2$). When $c \ge 1$, set $D := \lfloor \sqrt{3 h_0 / 2} \rfloor + 1 = r - c + 1$, $a := \lfloor h_0 / D \rfloor$, $w := s - a$. Projecting $U$ onto the top-right $r \times s$ block ($\operatorname{codim} \le h_0 < D(a + 1)$) yields $(P_0, T_0, \Phi_0)$, lifted to $\Phi_A : \operatorname{Mat}_{c \times w} \to U$ with padded $P := [P_0 \mid 0]$, $T := \begin{bmatrix} 0 \\ T_0 \end{bmatrix}$ satisfying $P T = 0$ identically and $P \Phi_A(X) T = X$. Pulling back $W_C := \{C \in \operatorname{Mat}_{w \times n}(K) : T C \in U\}$ ($\operatorname{codim}(W_C^\top) \le h_0 < (n - c + 1)(w - c + 1)$) yields $(Q, M_{\mathrm{left}}, \Psi_C)$ with $M_{\mathrm{left}} \Psi_C(Y) Q = Y$. Setting $\Phi_1(X) := \Phi_A(X M_{\mathrm{left}}) \in U$ and $\Phi_2(Y) := T \Psi_C(Y) \in U$ gives $P \Phi_2(Y)\Phi_1(X) Q = 0$ via $P T = 0$, leaving $P(\Phi_1(X)\Phi_2(Y) + \Phi_2(Y)\Phi_1(X))Q = X Y$. $\square$

### 4.4 Degree-3 Matrix Squaring & Diagonal Nilpotent Wall (`track30_deg3_matsq_sharp_quarter_nsq`, `track30_deg3_matsq_beyond_nsq`, `wall30D_diagonal_nilpotent_annihilation`)
For `f2MatSq n` ($A \mapsto A^2$), $\operatorname{polarForm}(A \mapsto A^2)(A_1, A_2) = A_1 A_2 + A_2 A_1$. Applying `MMBeyondNSq.Proofs.deg3_non_erasure_one_cut_peeling` to any degree-3 circuit $C$ computing `f2MatSq n` yields $U \le \operatorname{Mat}_n(\mathbb{F}_2)$ of codimension $\le \mathrm{cubicSpanDim}(C)$ and a $3150 m$-dimensional separable `polarForm` span. Feeding this into Section 4.2 (resp. Section 4.3) yields:
$$R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{\lfloor n / 2 \rfloor - \lfloor \sqrt{\mathrm{cubicSpanDim}(C)} \rfloor}\right) \;\le\; 3150 \cdot C.\mathrm{mcSize}$$
(strictly positive iff $\mathrm{cubicSpanDim}(C) < \lfloor n / 2 \rfloor^2$), and the companion `3 * cubicSpanDim / 2` bound (strictly positive iff $3 \cdot \mathrm{cubicSpanDim}(C) < 2 \lfloor n / 2 \rfloor^2$).

Conversely (`wall30D_diagonal_nilpotent_annihilation`), $U_{\mathrm{nil}} = \left\{\begin{bmatrix} 0 & X \\ 0 & 0 \end{bmatrix}\right\} \le \operatorname{Mat}_n(K)$ has exact codimension $n^2 - \lfloor n/2 \rfloor (n - \lfloor n/2 \rfloor) = \lceil 3 n^2 / 4 \rceil$ and satisfies $A_1 A_2 = 0$ and $A_1 A_2 + A_2 A_1 = 0$ identically over every field $K$. *(For $n \ge 1$ in characteristic $2$, adjoining $I_n$ increases dimension by $1$ while keeping $A_1 A_2 + A_2 A_1 = 0$, though $A_1 A_2$ ceases to vanish.)* $\square$

---

## Section 5. Front B2: Tight Radical-Free Degree-4 Peeling (`d₂ + (r - 1) d₃`) & Wall `30E`

### 5.1 Radical-Free Affine Quadratic Collapse (`radical_free_quad_affine_const_codim_le`)
Let $f : E \to \mathbb{F}_2$ have $\deg f \le 2$, alternating polar form $B$ of rank $\le 2r$, and be **radical-free** (`IsRadicalFree f`: $\forall x \in \ker B,\, f(x) = f(0)$). *(This covers both classical Dickson/Arf classes $\mathrm{Arf} = 0$ and $\mathrm{Arf} = 1$, while excluding non-radical-free quadratics such as homogeneous $xy + xz + yz$ or rank-2 $xy + z$. Recall that a radical-free quadratic of half-rank **equal to** $r$ with $\mathrm{Arf} = 1$, such as $uv + u + v$ at $r = 1$, cannot become constant on any linear subspace of codimension $r$.)*
1. By `MMBeyondNSq.Proofs.alternating_exists_isotropic_codim_le`, take isotropic $I_0 \le E$ of codimension $\le r$, and enlarge to $I := I_0 \sqcup \ker B$ (still isotropic, $\operatorname{codim}(I) \le r$, $\ker B \le I$).
2. On $I$, $\operatorname{polarForm}(f|_I) = 0$, so $f(x) = L(x) + f(0)$ for some $L \in I^*$ with $L|_{\ker B} = 0$ (by radical-freeness).
3. Choose a complement $U_I$ of $\ker B$ inside $I$ with basis $u_1, \dots, u_k$. The functionals $B(u_1), \dots, B(u_k) \in E^*$ are linearly independent (if $\sum c_i B(u_i) = 0$ then $\sum c_i u_i \in \ker B \cap U_I = \{0\}$). Hence $s \mapsto (B(u_i)(s))_{i=1}^k : E \to \mathbb{F}_2^k$ is surjective, giving $s \in E$ with $B(s, u_i) = B(u_i, s) = L(u_i)$ for all $i$. Since both $B(s, \cdot)$ and $L$ vanish on $\ker B$, $B(s, x) = L(x)$ for all $x \in I$.
4. For every $x \in I$, $f(x + s) = f(x) + f(s) + B(s, x) + f(0) = f(s)$, so $f$ is constant on the affine subspace $I + s$ of codimension $\le r$. $\square$

### 5.2 Affine Restriction Invariance & Tight Peeling (`tight_symp_half_rank_affine_collapse`, `track30_tight_rank_bounded_deg4_beyond_track23`, `track30_rank2_quad_factor_deg4_zero_d3_penalty`)
For $r \ge 1$, define `HasTightSympHalfRankLe r f` as `HasSympHalfRankLe (r - 1) f ∨ (HasSympHalfRankLe r f ∧ IsRadicalFree f)`. Given any affine subspace $V + s_0$, set $g(z) := f(z + s_0)$ on $V$. Because $s_0$ cancels in the bilinear polar form of a degree-$\le 2$ function, $B_V(x, y) = B(x, y)$ on $V$:
- If $\operatorname{rank}(B_V) < 2r$, then by evenness of alternating rank (`MMBeyondNSq.Proofs.alternating_finrank_range_even`), $\operatorname{rank}(B_V) \le 2(r - 1)$, so linear collapse (`MMBeyondNSq.Proofs.hasSympHalfRankLe_const_on_codim_le`) yields a constant linear subspace of codimension $\le (r - 1) + 1 = r$ (even if radical-freeness is lost!).
- If $\operatorname{rank}(B_V) = 2r$, then $2r = \operatorname{rank}(B_V) \le \operatorname{rank}(B|_V) \le \operatorname{rank}(B) \le 2r$, forcing $\mathrm{res}_V$ to be injective on $\operatorname{range}(B|_V)$. Thus $z \in \ker B_V \implies z \in \ker B$, so $g(z) + g(0) = f(z + s_0) + f(s_0) = f(z) + f(0) + B(z, s_0) = 0$, proving $g$ remains radical-free on $V$, and Theorem 5.1 collapses $g$ on an affine sub-coset of relative codimension $\le r$.

Peeling with potential $\Phi(V, s) = d_2(V, s) + (r - 1) d_3(V, s)$ drops both $d_3$ and $d_2$ by $\ge 1$ at cost $\le r$ cuts per step ($\Delta \Phi \ge 1 + (r - 1) = r$), reaching $(V_{\mathrm{mid}}, s_{\mathrm{mid}})$ where every shifted wire $x \mapsto P.\mathrm{wireZ2}_i(x + s_{\mathrm{mid}})$ has degree $\le 3$. Defining `P_sh := MMBeyondNSq.Proofs.shiftProgram s_mid C.program` (whose input-wire constants are shifted by $s_{\mathrm{mid}}$ so that `P_sh.wireZ2 i x` equals `C.program.wireZ2 i (x + s_mid)` on every gate wire $i \ge N$, and differs from it by the constant `s_mid i` on every input wire $i < N$, via `shiftProgram_wireZ2_diff_const`) ensures:
- `degQuotDimOn P_sh 2 V_mid = degQuotDimOnAffine C.program 2 V_mid s_mid` (`degQuotDimOn_shiftProgram`), and
- for every wire $w$ and $x, y \in W$, `polarForm (P_sh.wireZ2 w) x y = polarForm (fun z => C.program.wireZ2 w (z + s_mid)) x y` (`shiftProgram_polarForm_eq` — comparing the shifted program's polar form with the original wire evaluated at translated inputs; general cubic polar forms change under translation).

Composing with `MMBeyondNSq.Proofs.deg3_non_erasure_one_cut_peeling` on `P_sh` and `MMBeyondNSq.Proofs.separable_polarForm_affine_tensor_rank_le` (where $s_{\mathrm{mid}}$ cancels in the bilinear `f2MM n` output) yields:
$$R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n - \lfloor \sqrt{d_2(C) + (r - 1) \cdot d_3(C)} \rfloor}\right) \;\le\; 3150 \cdot C.\mathrm{mcSize} \qquad (\forall r \ge 1).$$
At $r = 1$, $(r - 1) = 0$ gives **zero $d_3$ penalty** (`track30_rank2_quad_factor_deg4_zero_d3_penalty`). $\square$

### 5.3 Wall 30E (`wall30E_deg4_quarter_weight_dichotomy`)
For any $k \in \mathbb{N}$, define `deg4WallFn k` by $f_k((a, b), (c, d)) := (a \cdot b)(c \cdot d)$ on $(\mathbb{F}_2^k \times \mathbb{F}_2^k)^2$:
1. **Degree $\le 4$:** Product of two degree-2 inner products.
2. **Strictly sub-quarter weight:** $\operatorname{wt}(f_k) = \operatorname{wt}(a \cdot b)^2 = (2^{2k - 1} - 2^{k - 1})^2 < 2^{4k - 2}$, so $4 \operatorname{wt}(f_k) < 2^{4k}$.
3. **Resists every affine subspace $W + s$ of codimension $< k$:** Let $W_1 = W \cap (\mathbb{F}_2^{2k} \times \{0\})$ and $W_2 = W \cap (\{0\} \times \mathbb{F}_2^{2k})$. Both have $\dim W_i > k$, hence neither can be isotropic for the nondegenerate symplectic form $B_{\mathrm{std}}(u, v) = u_1 \cdot v_2 + u_2 \cdot v_1$ (maximal isotropic dimension $= k$). Thus there exist $d_1, d_2 \in W_1$ with $B_{\mathrm{std}}(d_1, d_2) = 1$ and $d_3, d_4 \in W_2$ with $B_{\mathrm{std}}(d_3, d_4) = 1$. The 4th iterated derivative at $s$ along $((d_1, 0), (d_2, 0), (0, d_3), (0, d_4))$ equals $B_{\mathrm{std}}(d_1, d_2) \cdot B_{\mathrm{std}}(d_3, d_4) = 1 \ne 0$, so $f_k|_{W + s}$ fails `IsDegLe 3`.
4. **Two-argument `polarForm` separable rank $\ge k^2$:** Evaluating $\operatorname{polarForm}(f_k)$ at $x_{i, j} = ((e_i, 0), (e_j, 0))$ and $y_{i', j'} = ((0, e_{i'}), (0, e_{j'}))$ produces an exact $k^2 \times k^2$ identity matrix $\delta_{(i, j), (i', j')}$, forcing $k^2 \le R$. $\square$

---

## Theorem Concordance (All 31 Headline Theorems + Supporting Public Infrastructure)

| Section | Lean Declaration | Module | Role |
|---|---|---|---|
| §1 | `MMBeyondNSq.coset_dickson_cross_polar_rank_le_two` | `Solution` | Coset Dickson cross-polar rank `≤ 2` with zero cuts |
| §1 | `MMBeyondNSq.coset_dickson_coupled_B` / `_A` | `Solution` | Coupled `Λ ≠ 0` Coset Dickson on `V ≤ Mat_n(𝔽₂)²` |
| §1 | `MMBeyondNSq.pureB_cross_polar_zero` / `pureA_cross_polar_zero` | `Solution` | Zero cross-polar form for arbitrary-degree pure-side wires |
| §1 | `MMBeyondNSq.aff_mul_pureB_cross_polar_rank_le_one` / `_pureA_` | `Solution` | Rank-`≤ 1` cross-polar form for individual `Aff · Pure` gates |
| §2 | `MMBeyondNSq.deg3_pureB_coset_dickson_peeling` / `_pureA_` | `Solution` | One-sided Coset Dickson peeling (`≤ mixedCubicSpanDimOnB/A` cuts) |
| §2 | `MMBeyondNSq.track30_pureB_prep_mc_f2mm` / `_pureA_` | `Solution` | One-sided arbitrary-degree preprocessing + deg-3 `MM_n` bounds |
| §2 | `MMBeyondNSq.track30_deg3_mc_f2mm_d_mix` | `Solution` | Degree-3 `MM_n` bound via `d_mix ≤ cubicSpanDim` |
| §2 | `MMBeyondNSq.track30_pureB_separation_exceeds_nsq` | `Solution` | Explicit `≥ n²` separation (`cubicSpanDim ≥ n²`, `d_mix = 0`, full `MM_n`) |
| §3 | `MMBeyondNSq.wall30A_coupling_asymmetry_pureA` / `_quadA_linB` | `Solution` | Wall `30A`: coupling asymmetry at `Λ = I` (`rk ≥ 6`, `rk ≥ 4`) |
| §3 | `MMBeyondNSq.wall30B_product_subspace_uncoupled_cut` | `Solution` | Wall `30B`: 1 coupled cut vs. `rk ≥ k - 1` under every single uncoupled cut |
| §3 | `MMBeyondNSq.wall30C_linear_span_trap_affA_quadB` | `Solution` | Wall `30C`: exact rank `= k` inside `Span(Aff_A · Quad_B)` |
| §4 | `MMBeyondNSq.asymmetric_rect_extraction_sharp` / `_square_` / `_exceeds_nsq_at_c1` | `Solution` | Sharp asymmetric `(h_A, h_B)` extraction up to `D² + D - 2` (`n² + n - 2` at `c = 1`) |
| §4 | `MMBeyondNSq.wall30D_balanced_product_annihilation` / `_diagonal_nilpotent_` | `Solution` | Wall `30D`: balanced `h_A = h_B = n²/2` & diagonal nilpotent `⌈3n²/4⌉` annihilation |
| §4 | `MMBeyondNSq.offdiag_diagonal_extraction_beyond_nsq` | `Solution` | Sharp `5/4 n²` off-diagonal diagonal compression (`⌊n/2⌋ - ⌊√h₀⌋`) over every field `K` |
| §4 | `MMBeyondNSq.coupled_diagonal_extraction_beyond_nsq` | `Solution` | Companion `7/6 n²` direct block-orthogonal diagonal compression (`⌊n/2⌋ - ⌊√(3h₀/2)⌋`) |
| §4 | `MMBeyondNSq.track30_deg3_matsq_sharp_quarter_nsq` / `_beyond_nsq` | `Solution` | Arbitrary-depth degree-3 `f2MatSq n` bounds (`5/4 n²` & `7/6 n²`) |
| §5 | `MMBeyondNSq.radical_free_quad_affine_const_codim_le` | `Solution` | Radical-free affine quadratic collapse in codim `≤ r` (Arf 0 & Arf 1) |
| §5 | `MMBeyondNSq.tight_symp_half_rank_affine_collapse` | `Solution` | Affine restriction invariance of `HasTightSympHalfRankLe r` (`r ≥ 1`) |
| §5 | `MMBeyondNSq.track30_tight_rank_bounded_deg4_beyond_track23` / `_zero_d3_penalty` | `Solution` | Tight `d₂ + (r - 1) d₃` degree-4 peeling & zero-`d₃`-penalty `r = 1` corollary |
| §5 | `MMBeyondNSq.wall30E_deg4_quarter_weight_dichotomy` | `Solution` | Wall `30E`: sub-quarter-weight degree-4 `(a · b)(c · d)` (`< k` cut resistance, `polarForm` rank `≥ k²`) |
| Supporting | `MMBeyondNSq.Proofs.{polarized_rank_nullity_split_A, cross_polar_rect_tensor_rank_le_B, cross_polar_rect_tensor_rank_le_A, separable_polarForm_affine_tensor_rank_le, polarized_sharp_square_extraction_A, pureBSeparationCircuit, shiftProgram, shiftProgram_polarForm_eq}` | `MMBeyondNSq.*` | Public bridge theorems, separation circuit witness, and affine-shift infrastructure |
| Embedded | `MMBeyondNSq.Proofs.{polarized_rank_nullity_split, rect_row_filtration_sharp, polarized_sharp_square_extraction, separable_polarForm_span_tensor_rank_le, even_finrank_range_alternating, alternating_trilinear_bounded_slice_rank_codim_le, deg3_polarForm_separable_rank_le_two_mul_dim, rm3_quarter_weight_dichotomy, deg3_non_erasure_one_cut_peeling, alternating_exists_isotropic_codim_le}` | `MMBeyondNSq.{MMBase, RM3Core}` | Self-contained pure-Mathlib4 Track 19 / Track 23 foundations |
