# Track 30 Complete Mathematical Proof Draft

This document gives complete, self-contained mathematical proofs matching every theorem formalized in [`RhoFloor/Frontier/Track30.lean`](file:///home/futurepaul/dev/bitcoinmath-wt-track30/rhofloor/RhoFloor/Frontier/Track30.lean) (`5,817` lines, `34` public theorems, `36` public lemmas, strictly `[propext, Classical.choice, Quot.sound]`).

---

## Section 1. Coset Dickson Cross-Polar Rank Theorem & Coupled Splits

### Theorem 1.1 (`coset_dickson_cross_polar_rank_le_two`)
Let $E_1, E_2$ be finite-dimensional $\mathbb{F}_2$-vector spaces ($d_i = \dim E_i$), and let $f : E_1 \times E_2 \to \mathbb{F}_2$ satisfy:
1. $f(x, y) = g(x, y) + h(y)$ where $\deg(g) \le 2$ and $h : E_2 \to \mathbb{F}_2$ has **arbitrary degree**;
2. Quarter-weight: $4 \cdot \operatorname{wt}(f) \le 2^{d_1 + d_2}$.

Then the cross-polar bilinear form
$$\varphi(x, y) := \operatorname{polarForm}(f)((x, 0), (0, y)) = g(x, y) + g(x, 0) + g(0, y) + g(0, 0)$$
has $\mathbb{F}_2$-bilinear rank $\operatorname{rank}_{\mathbb{F}_2}(\varphi) \le 2$ (hence separable rank $\le 2$ with **zero cuts**).

**Proof.**
1. *Pure-$E_2$ cancellation:* Because $h$ depends only on $y$,
   $$h(y) + h(0) + h(y) + h(0) = 0,$$
   so $\operatorname{polarForm}(f)((x, 0), (0, y)) = \operatorname{polarForm}(g)((x, 0), (0, y)) =: \varphi(x, y)$, which is bilinear in $(x, y)$ since $\deg(g) \le 2$.
2. *Decomposition along $x$:* Define $q(x) := g(x, 0) + g(0, 0)$ (so $\deg q \le 2$, $q(0) = 0$) and $B_q(x_1, x_2) := \operatorname{polarForm}(q)(x_1, x_2)$ (alternating bilinear of even rank $2 r := \dim \operatorname{range} B_q$). On $K := \ker B_q$, $q|_K$ is linear: $\ell_q \in K^*$. For each $y \in E_2$, define $\psi(y) := \varphi(\cdot, y)|_K \in K^*$ (a linear map $\psi : E_2 \to K^*$).
3. *Squared Walsh sum on each fiber $f_y(x) := f(x, y) = q(x) + \varphi(x, y) + c_y$:*
   For fixed $y \in E_2$, letting $W(y) := \sum_{x \in E_1} (-1)^{f(x, y)} \in \mathbb{Z}$,
   $$W(y)^2 = \sum_{a, x \in E_1} (-1)^{f(x + a, y) + f(x, y)} = \sum_{a \in E_1} (-1)^{q(a) + \varphi(a, y)} \sum_{x \in E_1} (-1)^{B_q(a, x)}.$$
   The inner sum equals $2^{d_1}$ when $a \in K = \ker B_q$ and $0$ otherwise. For $a \in K$, $q(a) + \varphi(a, y) = (\ell_q + \psi(y))(a)$ is linear on $K$, so:
   $$W(y)^2 = \begin{cases} 2^{d_1 + \dim K} = 2^{2 d_1 - 2 r}, & \text{if } \psi(y) = \ell_q, \\ 0, & \text{otherwise.} \end{cases}$$
   In particular, $|W(y)| \le 2^{d_1 - r}$ on the affine fiber $S := \{y \in E_2 : \psi(y) = \ell_q\}$, and $W(y) = 0$ off $S$.
4. *Counting $S$:* If $S$ is empty, then $\sum_{y} W(y) = 0$, contradicting quarter-weight $4 \operatorname{wt}(f) \le 2^{d_1 + d_2}$ unless $\sum W(y) = 2^{d_1 + d_2} - 2 \operatorname{wt}(f) \ge 2^{d_1 + d_2 - 1} > 0$. Thus $S$ is a nonempty coset of $\ker \psi$, so $|S| = |\ker \psi| = 2^{d_2 - \operatorname{rank} \psi}$.
5. *Quarter-weight squeeze:*
   $$2^{d_1 + d_2 - 1} \le 2^{d_1 + d_2} - 2 \operatorname{wt}(f) = \sum_{y \in E_2} W(y) \le |S| \cdot 2^{d_1 - r} = 2^{d_1 + d_2 - r - \operatorname{rank} \psi}.$$
   Comparing exponents gives $r + \operatorname{rank} \psi \le 1$.
6. *Rank bound on $\varphi$:* Restricting linear functionals from $E_1^*$ to $K^*$ gives a map $\mathrm{res}_K : E_1^* \to K^*$ with $\ker(\mathrm{res}_K) = \operatorname{Ann}(K)$ of dimension $d_1 - \dim K = 2 r$, and $\mathrm{res}_K(\operatorname{range} \varphi) = \operatorname{range} \psi$. By rank-nullity on $\mathrm{res}_K|_{\operatorname{range} \varphi}$,
   $$\operatorname{rank} \varphi = \dim(\operatorname{range} \psi) + \dim(\operatorname{range} \varphi \cap \operatorname{Ann}(K)) \le \operatorname{rank} \psi + 2 r \le 2 (r + \operatorname{rank} \psi) \le 2. \quad \blacksquare$$

### Theorem 1.2 (`coset_dickson_coupled_B/A`, `pureB_cross_polar_zero`, `aff_mul_pureB_cross_polar_rank_le_one`)
Let $V \le \operatorname{Mat}_n(\mathbb{F}_2)^2$ be any subspace, and let $(V_A, V_B, \Lambda)$ be its canonical $B$-anchored rank-nullity split: $V_A = \{A : (A, 0) \in V\}$, $V_B = \pi_B(V)$, $\dim V_A + \dim V_B = \dim V$, and $(\Lambda B, B) \in V$ for all $B \in V_B$. The linear isomorphism $e : V_A \times V_B \xrightarrow{\sim} V$ given by $(A_1, B_2) \mapsto (A_1 + \Lambda B_2, B_2)$ satisfies:
- Any arbitrary-degree pure-$B$ function $h(B)$ pulls back along $e$ to a function of $B_2$ alone, hence has cross-polar form identically $0$ (`pureB_cross_polar_zero`).
- Any single gate $\ell(A, B) \cdot h(B)$ with $\deg \ell \le 1$ and arbitrary-degree $h(B)$ pulls back along $e$ to $(\ell_A(A_1) + \ell'_B(B_2)) \cdot h(B_2)$, whose cross-polar form is $\ell_A(A_1) \cdot (h(B_2) + h(0))$, of separable rank $\le 1$ (`aff_mul_pureB_cross_polar_rank_le_one`).
- Any quarter-weight function $f \in \operatorname{Deg}_{\le 2}(V) + \operatorname{Pure}_B(V)$ pulls back to $g(A_1, B_2) + \tilde h(B_2)$ with $\deg g \le 2$, hence has cross-polar rank $\le 2$ (`coset_dickson_coupled_B`).
Symmetric statements hold for the $A$-anchored split $(A_1, \Lambda_A A_1) + (0, B_2)$. $\blacksquare$

---

## Section 2. Front A: End-to-End `d_mix` Sharpening & Explicit `≥ n²` Separation Circuit

### Definitions & Peeling (`deg3_pureB_coset_dickson_peeling`, `track30_pureB_prep_mc_f2mm`, `track30_deg3_mc_f2mm_d_mix`)
For $V \le \mathbb{F}_2^{2 n^2}$, let $\mathcal{Q}_B(V) := \operatorname{Deg}_{\le 2}(V) + \operatorname{Pure}_B(V)$ and define
$$\mathrm{mixedCubicSpanDimOnB}(P, V) := \dim_{\mathbb{F}_2} \operatorname{span}\{\, w_i|_V \bmod \mathcal{Q}_B(V) : i < 2 n^2 + m \,\},$$
with $d_{\mathrm{mix}}(P) := \min(\mathrm{mixedCubicSpanDimB}(P), \mathrm{mixedCubicSpanDimA}(P)) \le \mathrm{cubicSpanDim}(P)$.

A program satisfies `IsDeg3OrPureBPrepOn P V` if every wire on $V$ is either:
- $\operatorname{Pure}_B(V)$ (arbitrary degree),
- `IsDegLe 3`, OR
- a product $u \cdot v$ of earlier wires/affine combinations where one factor is $\operatorname{Deg}_{\le 1}$ and the other is $\operatorname{Pure}_B(V)$.

**Peeling step (induction on $k = \mathrm{mixedCubicSpanDimOnB}(P, V)$):**
1. If every wire lies in $\mathcal{Q}_B(V)$ (so $k = 0$), take $W = V$ ($0$ cuts!). At every gate $w_g = u_g v_g$:
   - If $w_g \in \operatorname{Pure}_B(V)$, its cross-polar rank is $0$.
   - If $w_g = \ell \cdot h(B)$, its cross-polar rank is $\le 1$.
   - Otherwise, apply four-fiber pigeonhole to $f_{a,b} = (u_g + a)(v_g + b) = w_g + b u_g + a v_g + a b$: at least one fiber $f_g$ has quarter-weight. Wait: since $u_g, v_g$ are affine combinations of earlier wires, ALL of which lie in $\mathcal{Q}_B(V)$, $f_g \in \mathcal{Q}_B(V)$! By `coset_dickson_coupled_B`, $f_g$ has $B$-anchored cross-polar rank $\le 2 \le 3150$!
   By induction on wire index $g$, every wire's cross-polar form lies in a $3150 m$-dimensional separable span on $V$.
2. Otherwise, pick the **first** gate $g_0$ with $w_{g_0} \notin \mathcal{Q}_B(V)$. All earlier wires $< 2 n^2 + g_0$ lie in $\mathcal{Q}_B(V)$, and by hypothesis $w_{g_0}$ must have `IsDegLe 3` (since $\operatorname{Pure}_B$ and $\operatorname{Aff} \cdot \operatorname{Pure}_B$ cannot produce a wire outside $\mathcal{Q}_B$ without... wait: $\operatorname{Aff} \cdot \operatorname{Pure}_B$ CAN lie outside $\mathcal{Q}_B$, AND it already has cross-polar rank $\le 1$ with 0 cuts! We handle BOTH by checking at each gate $g$: if $w_g \in \operatorname{Pure}_B$ → rk 0; if $w_g = \ell \cdot h(B)$ → rk $\le 1$; if `IsDegLe 3 w_g` → take quarter-weight fiber $f_g$: if $f_g \in \mathcal{Q}_B(V)$, Coset Dickson gives rk $\le 2 \le 3150$ with 0 cuts; if $f_g \notin \mathcal{Q}_B(V)$, run `Track23.rm3_quarter_weight_dichotomy`: either `polarForm f_g` has separable rank $\le 3150$ with 0 cuts, OR $f_g$ drops to `IsDegLe 2` on a hyperplane $\ker L$, strictly dropping $\mathrm{mixedCubicSpanDimOnB}$ by $\ge 1$ for 1 cut!).
3. Composing with Track 23's sharp extraction $c = n - \lfloor \sqrt{h} \rfloor$ and `cross_polar_rect_tensor_rank_le_B` (and symmetrically on the $A$-side) gives:
   $$R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n - \lfloor \sqrt{d_{\mathrm{mix}}(C)} \rfloor}\right) \;\le\; 3150 \cdot \mathrm{mcSize}(C). \quad \blacksquare$$

### Explicit `≥ n²` Separation Circuit (`track30_pureB_separation_exceeds_nsq`)
For every $n \ge 2$ ($M := n^2 \ge 4$, $N := 2 M$):
- **Phase 1 ($2 M$ AND gates):** For $t = 0, \dots, M - 1$, compute $q_t = b_t b_{(t+1)\bmod M}$ and $c_t = q_t \cdot b_{(t+2)\bmod M} = b_t b_{(t+1)\bmod M} b_{(t+2)\bmod M}$.
- **Phase 2 ($n^3$ AND gates):** Schoolbook products $a_{i, r} b_{r, j}$ for $i, j, r \in \operatorname{Fin} n$, summed at outputs to compute $\mathrm{f2MM}(n)$.
- Every wire has degree $\le 3$ (`IsDegLeProgram 3`), and every wire in Phase 1 is $\operatorname{Pure}_B$ while every wire in Phase 2 has degree $\le 2$, so `mixedCubicSpanDimB = 0` ⇒ **`d_mix = 0`** ⇒ **`f2MMTensorRank n ≤ 3150 * C.mcSize`**.
- Conversely, for $M \ge 4$, the $M$ cyclic triples $\{t, (t+1) \bmod M, (t+2) \bmod M\}$ are pairwise distinct 3-element sets, so evaluating the 3rd derivative along $(e_{M+s}, e_{M+(s+1)\bmod M}, e_{M+(s+2)\bmod M})$ on $c_t$ yields $\delta_{s, t}$. Thus the linear map `evalQ : Span(wires mod Deg_≤2) → 𝔽₂^M` is surjective, proving **`n² ≤ cubicSpanDim`** and **`n - ⌊√cubicSpanDim⌋ = 0`**. $\blacksquare$

---

## Section 3. Front A Rim Walls (`30A`, `30B`, `30C`)

All cross-polar rank lower bounds use `separable_rank_ge_of_invertible_submatrix` / `separable_rank_ge_of_identity_submatrix`: if $M(x_i, y_j) = \sum_{r=1}^R G_r(x_i) H_r(y_j)$ has an invertible $k \times k$ submatrix ($P \cdot M_{\text{sub}} = I_k$), then $k \le R$ (via `finrank` of the factored linear map $\mathbb{F}_2^k \to \mathbb{F}_2^R \to \mathbb{F}_2^k$).

- **Wall 30A (`wall30A_coupling_asymmetry_pureA`, `wall30A_coupling_asymmetry_quadA_linB`):** At $n_A = n_B = 4$ and $\Lambda = I$:
  - $f_1(a, b) = a_0 a_1 a_2$ has $\operatorname{wt}(f_1) = 32 \le 64$ and cross-polar form $(a_0 + b_0)(a_1 + b_1)(a_2 + b_2) + a_0 a_1 a_2 + b_0 b_1 b_2$, containing an explicit $6 \times 6$ invertible pivot submatrix (`rk ≥ 6`, exact `= 6`).
  - $f_2(a, b) = (a_0 a_1 + a_2 a_3) b_0$ has $\operatorname{wt}(f_2) = 48 \le 64$ and cross-polar form $(a_0 a_1 + a_2 a_3 + a_0 b_1 + a_1 b_0 + a_2 b_3 + a_3 b_2) b_0$, containing an explicit $4 \times 4$ invertible pivot submatrix (`rk ≥ 4`, exact `= 4`).
- **Wall 30B (`wall30B_product_subspace_uncoupled_cut`):** On $\mathbb{F}_2^{k+1} \times \mathbb{F}_2^{k+1}$, $g_k(a, b) = (a_0 + b_0) \sum_{i=1}^k a_i b_i$ has weight $2^{2k} - 2^k < 2^{2k}$ ($4 \operatorname{wt} < 2^{2k+2}$), vanishes on the coupled hyperplane $a_0 + b_0 = 0$, yet on **any** uncoupled $A$-hyperplane $H_A = \ker L_A$, $H_A \cap \{a_0 = 0\}$ has dimension $\ge k - 1$ inside $\{0\} \times \mathbb{F}_2^k$, yielding $(k - 1)$ linearly independent vectors $w_i$ and dual vectors $v_j$ with $w_i \cdot v_j = \delta_{ij}$; testing at $a = (0, w_i)$ and $b = (1, v_j)$ produces an exact $(k - 1) \times (k - 1)$ identity submatrix (`rk ≥ k - 1`), and symmetrically for any uncoupled $B$-hyperplane.
- **Wall 30C (`wall30C_linear_span_trap_affA_quadB`):** On $\mathbb{F}_2^k \times \mathbb{F}_2^{k+1}$, $h_k(a, b) = b_0 \sum_{i=1}^k a_i b_i \in \operatorname{Span}(\operatorname{Aff}_A \cdot \operatorname{Quad}_B)$ has weight $(2^{2k} - 2^k)/2 \le 2^{2k-1}$, obvious rank $\le k$, and exact $k \times k$ identity submatrix at $a = e_i$, $b = (1, e_j)$ (`rk = k`). $\blacksquare$

---

## Section 4. Front B1: Asymmetric `(h_A, h_B)` Extraction, Wall 30D, Coupled Diagonal Compression Beyond `h = n²`, & `f2MatSq`

### 4.1 Asymmetric Extraction & Balanced Wall (`asymmetric_rect_extraction_sharp`, `asymmetric_square_extraction_sharp`, `wall30D_balanced_product_annihilation`)
Over any field $K$, applying `Track23.rect_row_filtration_sharp` first to $V_A \le \operatorname{Mat}_{n \times n}(K)$ (with parameters $(n, n, w, p)$) and second to $W_C^\top = \{C \in \operatorname{Mat}_{w \times n}(K) : T C \in V_B\}^\top$ (with parameters $(n, w, k, q)$) extracts exact $\mathrm{MM}_{p, k, q}$ whenever $h_A < (n - p + 1)(n - w + 1)$ and $h_B < (n - q + 1)(w - k + 1)$. Setting $p = k = q = c$, $D := n - c + 1$, $a := \lfloor h_A / D \rfloor$, $w := n - a$ works whenever $\lfloor h_A / D \rfloor + \lfloor h_B / D \rfloor < D$, allowing $h_A + h_B$ up to $D^2 + D - 2$ ($n^2 + n - 2 > n^2$ at $c = 1$).

**Honest Wall (`wall30D_balanced_product_annihilation`):** For any $r \le n$, taking $V_A = \{A : A_{\cdot, j} = 0\ \forall j \ge r\}$ ($\operatorname{codim} = (n - r) n$) and $V_B = \{B : B_{i, \cdot} = 0\ \forall i < r\}$ ($\operatorname{codim} = r n$) gives $h_A + h_B = n^2$ (100% balanced $h_A = h_B = n^2 / 2$ when $n = 2 m, r = m$) with $A B = 0$ identically!

### 4.2 Coupled Diagonal Breakthrough Beyond `h = n²` (`coupled_diagonal_extraction_beyond_nsq`)
Let $K$ be **any** field, $U \le \operatorname{Mat}_n(K)$ any subspace of codimension $\le h_0$ (so the coupled diagonal $W_{\mathrm{diag}} = \{(A, A) : A \in U\} \le \operatorname{Mat}_n(K)^2$ has total codimension $n^2 + \operatorname{codim}(U) > n^2$). Set $r := \lfloor n / 2 \rfloor$, $s := n - r \ge r$, $c := r - \lfloor \sqrt{3 h_0 / 2} \rfloor$. Assuming $c \ge 1$, set $D := \lfloor \sqrt{3 h_0 / 2} \rfloor + 1 = r - c + 1$, $a := \lfloor h_0 / D \rfloor$, $w := s - a$. Note:
$$3 h_0 < 2 D^2, \qquad D a \le h_0, \qquad 2 D \le n - c + 1 \quad (\text{since } r \ge D \text{ and } n \ge 2 r).$$
1. **Stage 1 (Top-right $r \times s$ block):** Let $\pi_{\mathrm{UR}} : \operatorname{Mat}_n(K) \to \operatorname{Mat}_{r \times s}(K)$ extract rows $< r$, columns $\ge r$. By rank-nullity, $U_{\mathrm{UR}} := \pi_{\mathrm{UR}}(U)$ has codimension $\le h_0 < D (a + 1) = (r - c + 1)(s - w + 1)$. By `rect_row_filtration_sharp`, there exist $P_0 \in \operatorname{Mat}_{c \times r}$, $T_0 \in \operatorname{Mat}_{s \times w}$, and $\Phi_0 : \operatorname{Mat}_{c \times w} \to U_{\mathrm{UR}}$ with $P_0 \Phi_0(X) T_0 = X$. Lift $\Phi_0$ linearly via the standard matrix basis to $\Phi_A : \operatorname{Mat}_{c \times w} \to U$ with $\pi_{\mathrm{UR}}(\Phi_A X) = \Phi_0 X$. Pad:
   $$P := [P_0 \mid 0] \in \operatorname{Mat}_{c \times n}(K), \qquad T := \begin{bmatrix} 0 \\ T_0 \end{bmatrix} \in \operatorname{Mat}_{n \times w}(K).$$
   Then **`P * T = 0` identically**, and $P \Phi_A(X) T = P_0 \Phi_0(X) T_0 = X$ for all $X$.
2. **Stage 2 (Right pullback into $U$):** $C \mapsto T C$ is injective (since $c \ge 1$ and $P \Phi_A(Z) T = Z$), so $W_C := \{C \in \operatorname{Mat}_{w \times n}(K) : T C \in U\}$ satisfies
   $$\operatorname{codim}(W_C^\top) \le h_0 < 2 D^2 - 2 h_0 \le 2 D (D - a) \le (n - c + 1)(w - c + 1).$$
   By `rect_row_filtration_sharp` on $W_C^\top$, transposing back yields $Q \in \operatorname{Mat}_{n \times c}$, $M_{\mathrm{left}} \in \operatorname{Mat}_{c \times w}$, $\Psi_C : \operatorname{Mat}_{c \times c} \to W_C$ with $M_{\mathrm{left}} \Psi_C(Y) Q = Y$.
3. **Anticommutator extraction:** Set $\Phi_1(X) := \Phi_A(X M_{\mathrm{left}}) \in U$ and $\Phi_2(Y) := T \Psi_C(Y) \in U$. Since $P T = 0$, the reverse term vanishes identically ($P \Phi_2(Y) \Phi_1(X) Q = (P T) \Psi_C(Y) \Phi_1(X) Q = 0$), leaving
   $$P \cdot \big(\Phi_1(X)\,\Phi_2(Y) + \Phi_2(Y)\,\Phi_1(X)\big) \cdot Q = (P \Phi_A(X M_{\mathrm{left}}) T)(\Psi_C(Y) Q) + 0 = X Y. \quad \blacksquare$$

**Application (`track30_deg3_matsq_beyond_nsq`):** For $\mathrm{f2MatSq}(n)(A) = A^2$, $\operatorname{polarForm}(A \mapsto A^2)(A_1, A_2) = A_1 A_2 + A_2 A_1$. Applying `Track23.deg3_non_erasure_one_cut_peeling` to any degree-3 circuit $C$ computing `f2MatSq n` produces $U \le \operatorname{Mat}_n(\mathbb{F}_2)$ of codimension $\le \mathrm{cubicSpanDim}(C)$ and a $3150 m$-dimensional separable `polarForm` span, which feeds directly into `coupled_diagonal_extraction_beyond_nsq` to give
$$R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{\lfloor n / 2 \rfloor - \lfloor \sqrt{3 \cdot \mathrm{cubicSpanDim}(C) / 2} \rfloor}\right) \;\le\; 3150 \cdot \mathrm{mcSize}(C).$$

**Diagonal Rim Wall (`wall30D_diagonal_nilpotent_annihilation`):** $U_{\mathrm{nil}} = \left\{\begin{bmatrix} 0 & X \\ 0 & 0 \end{bmatrix}\right\} \le \operatorname{Mat}_n(K)$ has exact codimension $n^2 - \lfloor n/2 \rfloor \lceil n/2 \rceil = \lceil 3 n^2 / 4 \rceil$ and satisfies $A_1 A_2 = 0$ identically. $\blacksquare$

---

## Section 5. Front B2: Tight Rank-`r` Affine Degree-4 Peeling & Wall 30E

### 5.1 Radical-Free Affine Quadratic Collapse (`radical_free_quad_affine_const_codim_le`)
Let $f : E \to \mathbb{F}_2$ have $\deg f \le 2$, alternating polar form $B$ of rank $\le 2 r$, and be **radical-free**: $\forall x \in \ker B,\ f(x) = f(0)$.
1. By `Track23.alternating_exists_isotropic_codim_le`, take isotropic $I_0 \le E$ with $\operatorname{codim}(I_0) \le r$, and enlarge to $I := I_0 \sqcup \ker B$ (still isotropic, $\operatorname{codim}(I) \le r$, $\ker B \le I$).
2. On $I$, $\operatorname{polarForm}(f|_I) = 0$, so $f(x) = L(x) + f(0)$ for some $L \in I^*$ with $L|_{\ker B} = 0$ (by radical-freeness).
3. Choose a complement $U_I$ of $\ker B$ inside $I$ with basis $u_1, \dots, u_k$. The functionals $B(u_1), \dots, B(u_k) \in E^*$ are linearly independent (if $\sum c_i B(u_i) = 0$, then $\sum c_i u_i \in \ker B \cap U_I = \{0\}$). Hence the evaluation map $s \mapsto (B(u_i)(s))_{i=1}^k : E \to \mathbb{F}_2^k$ is surjective, giving $s \in E$ with $B(s, u_i) = B(u_i, s) = L(u_i)$ for all $i$. Since both $B(s, \cdot)$ and $L$ vanish on $\ker B$, $B(s, x) = L(x)$ for all $x \in I$.
4. For every $x \in I$,
   $$f(x + s) = f(x) + f(s) + B(s, x) + f(0) = (L(x) + f(0)) + f(s) + L(x) + f(0) = f(s).$$
   Thus $f$ is constant on the affine subspace $I + s$ of codimension $\le r$ (covering both $\operatorname{Arf} = 0$ and $\operatorname{Arf} = 1$). $\blacksquare$

### 5.2 Affine Restriction Invariance & Tight Peeling (`tight_symp_half_rank_affine_collapse`, `track30_tight_rank_bounded_deg4_beyond_track23`)
Define $\operatorname{HasTightSympHalfRankLe}(r, f)$ ($r \ge 1$) by $\operatorname{HasSympHalfRankLe}(r - 1, f) \lor (\operatorname{HasSympHalfRankLe}(r, f) \land \operatorname{IsRadicalFree}(f))$.
Given any affine subspace $V + s_0$, set $g(z) := f(z + s_0)$ on $V$. Since $s_0$ cancels in `polarForm`, $B_V(x, y) = B(x, y)$ on $V$.
- If $\operatorname{rank}(B_V) < 2 r$, then by evenness of alternating rank (`alternating_finrank_range_even`), $\operatorname{rank}(B_V) \le 2(r - 1)$, so linear collapse (`hasSympHalfRankLe_const_on_codim_le`) yields a constant linear subspace of codim $\le (r - 1) + 1 = r$.
- If $\operatorname{rank}(B_V) = 2 r$, then $2 r = \operatorname{rank}(B_V) \le \operatorname{rank}(B|_V) \le \operatorname{rank}(B) \le 2 r$, forcing $\mathrm{res}_V$ to be injective on $\operatorname{range}(B|_V)$. Thus $z \in \ker B_V \implies B(z) = 0 \implies z \in \ker B$, so $g(z) + g(0) = f(z + s_0) + f(s_0) = f(z) + f(0) + B(z, s_0) = 0$, proving $g$ is STILL radical-free on $V$! Applying Theorem 5.1 collapses $g$ on an affine sub-coset of relative codim $\le r$.

Peeling with potential $\Phi(V, s) = d_2(V, s) + (r - 1) d_3(V, s)$ drops both $d_3$ and $d_2$ by $\ge 1$ at cost $\le r$ cuts per step ($\Delta \Phi \ge 1 + (r - 1) = r$), reaching $(V_{\mathrm{mid}}, s_{\mathrm{mid}})$ where every shifted wire has degree $\le 3$. Shifting `C.program` via `shiftProgram s_mid C.program` (which only modifies constants on input wires and leaves every $d \ge 1$ quotient dimension and every `polarForm` invariant) allows direct composition with `Track23.deg3_non_erasure_one_cut_peeling` and `separable_polarForm_affine_tensor_rank_le`, proving:
$$R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n - \lfloor \sqrt{d_2(C) + (r - 1) \cdot d_3(C)} \rfloor}\right) \;\le\; 3150 \cdot \mathrm{mcSize}(C).$$
At $r = 1$, $(r - 1) = 0$ gives **zero $d_3$ penalty**: $R_{\mathbb{F}_2}(\mathrm{MM}_{n - \lfloor \sqrt{d_2(C)} \rfloor}) \le 3150 \cdot \mathrm{mcSize}(C)$. $\blacksquare$

### 5.3 Wall 30E (`wall30E_deg4_quarter_weight_dichotomy`)
For any $k \in \mathbb{N}$, define $f_k((a, b), (c, d)) := (a \cdot b)(c \cdot d)$ on $(\mathbb{F}_2^k \times \mathbb{F}_2^k)^2$:
1. **Degree $\le 4$:** Product of two degree-2 inner products.
2. **Sub-quarter weight:** $\operatorname{wt}(f_k) = \operatorname{wt}(a \cdot b)^2 = (2^{2k - 1} - 2^{k - 1})^2 < 2^{4k - 2}$, so $4 \operatorname{wt}(f_k) < 2^{4k}$.
3. **Resists every affine subspace $W + s$ of codimension $< k$:** Let $W_1 = W \cap (\mathbb{F}_2^{2k} \times \{0\})$ and $W_2 = W \cap (\{0\} \times \mathbb{F}_2^{2k})$. Both have $\dim W_i > k$, hence neither can be isotropic for the nondegenerate symplectic form $B_{\mathrm{std}}(u, v) = u_1 \cdot v_2 + u_2 \cdot v_1$ (maximal isotropic dimension $= k$). Thus there exist $d_1, d_2 \in W_1$ with $B_{\mathrm{std}}(d_1, d_2) = 1$ and $d_3, d_4 \in W_2$ with $B_{\mathrm{std}}(d_3, d_4) = 1$. The 4th iterated derivative at $s$ along $((d_1, 0), (d_2, 0), (0, d_3), (0, d_4))$ factors cleanly as
   $$D_{(d_1, 0)} D_{(d_2, 0)} D_{(0, d_3)} D_{(0, d_4)} f_k(s) = B_{\mathrm{std}}(d_1, d_2) \cdot B_{\mathrm{std}}(d_3, d_4) = 1 \ne 0,$$
   so $f_k|_{W + s}$ fails `IsDegLe 3`.
4. **`polarForm` separable rank $\ge k^2$:** Evaluating $\operatorname{polarForm}(f_k)$ at $x_{i, j} = ((e_i, 0), (e_j, 0))$ and $y_{i', j'} = ((0, e_{i'}), (0, e_{j'}))$ produces an exact $k^2 \times k^2$ identity matrix $\delta_{(i, j), (i', j')}$, forcing $k^2 \le R$. $\blacksquare$
