# Track 30 Complete Mathematical Proof Draft

This document gives complete, self-contained mathematical proofs matching every theorem formalized in [`RhoFloor/Frontier/Track30.lean`](../../../RhoFloor/Frontier/Track30.lean) (`5,975` lines, `36` public theorems, `36` public lemmas, `9` private lemmas, strictly `[propext, Classical.choice, Quot.sound]`).

---

## Section 1. Coset Dickson Cross-Polar Rank Theorem & Coupled Splits

### Theorem 1.1 (`coset_dickson_cross_polar_rank_le_two`, [Track30.lean:L155](../../../RhoFloor/Frontier/Track30.lean#L155))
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
4. *Counting $S$:* Quarter-weight $4 \operatorname{wt}(f) \le 2^{d_1 + d_2}$ gives $\sum_y W(y) = 2^{d_1 + d_2} - 2 \operatorname{wt}(f) \ge 2^{d_1 + d_2 - 1} > 0$, so $S$ is nonempty and hence a coset of $\ker \psi$ of cardinality $|S| = |\ker \psi| = 2^{d_2 - \operatorname{rank} \psi}$.
5. *Quarter-weight squeeze:*
   $$2^{d_1 + d_2 - 1} \le 2^{d_1 + d_2} - 2 \operatorname{wt}(f) = \sum_{y \in E_2} W(y) \le |S| \cdot 2^{d_1 - r} = 2^{d_1 + d_2 - r - \operatorname{rank} \psi}.$$
   Comparing exponents gives $r + \operatorname{rank} \psi \le 1$.
6. *Rank bound on $\varphi$:* Restricting linear functionals from $E_1^*$ to $K^*$ gives $\mathrm{res}_K : E_1^* \to K^*$ with $\ker(\mathrm{res}_K) = \operatorname{Ann}(K)$ of dimension $d_1 - \dim K = 2 r$ and $\mathrm{res}_K(\operatorname{range} \varphi) = \operatorname{range} \psi$. By rank-nullity on $\mathrm{res}_K|_{\operatorname{range} \varphi}$,
   $$\operatorname{rank} \varphi = \dim(\operatorname{range} \psi) + \dim(\operatorname{range} \varphi \cap \operatorname{Ann}(K)) \le \operatorname{rank} \psi + 2 r \le 2 (r + \operatorname{rank} \psi) \le 2. \quad \blacksquare$$

### Theorem 1.2 (`coset_dickson_coupled_B/A`, `pureB_cross_polar_zero`, `aff_mul_pureB_cross_polar_rank_le_one`)
Let $V \le \operatorname{Mat}_n(\mathbb{F}_2)^2$ be any subspace, and let $(V_A, V_B, \Lambda)$ be its canonical $B$-anchored rank-nullity split: $V_A = \{A : (A, 0) \in V\}$, $V_B = \pi_B(V)$, $\dim V_A + \dim V_B = \dim V$, and $(\Lambda B, B) \in V$ for all $B \in V_B$. The linear isomorphism $e : V_A \times V_B \xrightarrow{\sim} V$ given by $(A_1, B_2) \mapsto (A_1 + \Lambda B_2, B_2)$ satisfies:
- Any arbitrary-degree pure-$B$ function $h(B)$ pulls back along $e$ to a function of $B_2$ alone, hence has cross-polar form identically $0$ (`pureB_cross_polar_zero`, [L694](../../../RhoFloor/Frontier/Track30.lean#L694)).
- Any single gate $\ell(A, B) \cdot h(B)$ with $\deg \ell \le 1$ and arbitrary-degree $h(B)$ pulls back along $e$ to $(\ell_A(A_1) + \ell'_B(B_2)) \cdot h(B_2)$, whose cross-polar form is $\ell_A(A_1) \cdot (h(B_2) + h(0))$, of separable rank $\le 1$ (`aff_mul_pureB_cross_polar_rank_le_one`, [L737](../../../RhoFloor/Frontier/Track30.lean#L737)).
- Any quarter-weight function $f \in \operatorname{Deg}_{\le 2}(V) + \operatorname{Pure}_B(V)$ pulls back to $g(A_1, B_2) + \tilde h(B_2)$ with $\deg g \le 2$, hence has cross-polar rank $\le 2$ (`coset_dickson_coupled_B`, [L510](../../../RhoFloor/Frontier/Track30.lean#L510)).
Symmetric statements hold for the $A$-anchored split $(A_1, \Lambda_A A_1) + (0, B_2)$. $\blacksquare$

---

## Section 2. Front A: End-to-End `d_mix` Sharpening & Explicit `≥ n²` Separation Circuit

### Definitions & Peeling (`deg3_pureB_coset_dickson_peeling`, [L1580](../../../RhoFloor/Frontier/Track30.lean#L1580); `track30_pureB_prep_mc_f2mm`, [L2350](../../../RhoFloor/Frontier/Track30.lean#L2350); `track30_deg3_mc_f2mm_d_mix`, [L2428](../../../RhoFloor/Frontier/Track30.lean#L2428))
For $V \le \mathbb{F}_2^{2 n^2}$, let $\mathcal{Q}_B(V) := \operatorname{Deg}_{\le 2}(V) + \operatorname{Pure}_B(V)$ and define
$$\mathrm{mixedCubicSpanDimOnB}(P, V) := \dim_{\mathbb{F}_2} \operatorname{span}\{\, w_i|_V \bmod \mathcal{Q}_B(V) : i < 2 n^2 + m \,\},$$
and symmetrically $\mathrm{mixedCubicSpanDimOnA}(P, V)$ modulo $\mathcal{Q}_A(V) := \operatorname{Deg}_{\le 2}(V) + \operatorname{Pure}_A(V)$, with
$$d_{\mathrm{mix}}(P) := \min(\mathrm{mixedCubicSpanDimB}(P), \mathrm{mixedCubicSpanDimA}(P)) \le \mathrm{cubicSpanDim}(P).$$

A program satisfies `IsDeg3OrPureBPrepOn P V` if every gate wire $w_g$ ($g < m$) on $V$ satisfies at least one of:
1. $w_g|_V \in \operatorname{Pure}_B(V)$ (arbitrary degree);
2. $w_g|_V = u \cdot v$ with $\deg u \le 1$ and $v \in \operatorname{Pure}_B(V)$ (arbitrary degree); OR
3. $w_g|_V = u_g \cdot v_g$ where $u_g, v_g$ are affine combinations of earlier wires ($< N + g$) and **all three** functions $w_g|_V$, $u_g|_V$, and $v_g|_V$ satisfy `IsDegLe 3` (matching [Track30.lean:L1444–1454](../../../RhoFloor/Frontier/Track30.lean#L1444-L1454)).

(Note: An individual `Aff · Pure_B` gate in Branch 2 has a zero-cut rank-$\le 1$ cross-polar decomposition, even though on the full ambient space $V = \top$ ($n \ge 2$) a mixed term such as $a_0 b_0 b_1$ does not lie in $\mathcal{Q}_B(\top)$ and may still contribute to $\mathrm{mixedCubicSpanDimOnB}$.)

**Peeling proof (strong induction on $k = \mathrm{mixedCubicSpanDimOnB}(P, V)$, matching `Track30.lean:L1598–1760`):**
1. **Drop case:** If there exists a subspace $V_1 \le V$ with $\dim V - \dim V_1 \le 1$ and $\mathrm{mixedCubicSpanDimOnB}(P, V_1) + 1 \le \mathrm{mixedCubicSpanDimOnB}(P, V)$, restrict `IsDeg3OrPureBPrepOn` to $V_1$ and recurse on $k' = \mathrm{mixedCubicSpanDimOnB}(P, V_1) < k$. Total codimension loss is at most $1 + k' \le k$.
2. **Stall case (no 1-cut drops $\mathrm{mixedCubicSpanDimOnB}$):** Keep $W = V$ ($0$ additional cuts!). Fix any $B$-anchored coupled split $(W_A, W_B, \Lambda)$ of $V$. For every gate $g < m$, consider the three branches of `IsDeg3OrPureBPrepOn`:
   - *Branch 1 ($w_g \in \operatorname{Pure}_B$):* `pureB_cross_polar_zero` gives cross-polar rank $0$.
   - *Branch 2 ($w_g = u \cdot v$ with $\deg u \le 1, v \in \operatorname{Pure}_B$):* `aff_mul_pureB_cross_polar_rank_le_one` gives cross-polar rank $\le 1 \le 3150$.
   - *Branch 3 ($w_g = u_g v_g$ with $w_g, u_g, v_g$ all `IsDegLe 3`):* By Yuki Obuchi's four-fiber pigeonhole (`exists_quarter_weight_fiber`), pick $(a, b) \in \mathbb{F}_2^2$ so $f_g := (u_g + a)(v_g + b) = w_g + b u_g + a v_g + a b$ has quarter-weight ($4 \operatorname{wt}(f_g) \le 2^{\dim V}$).
     - If $f_g \in \mathcal{Q}_B(V)$, `coset_dickson_coupled_B` directly gives cross-polar rank $\le 2 \le 3150$!
     - If $f_g \notin \mathcal{Q}_B(V)$, then because $w_g, u_g, v_g$ all satisfy `IsDegLe 3`, $f_g$ satisfies `IsDegLe 3` and quarter-weight! Apply `Track23.rm3_quarter_weight_dichotomy`: the hyperplane-drop branch would give a codim-$\le 1$ subspace $V_1 = \ker L_V \le V$ on which $f_g|_{V_1} \in \operatorname{Deg}_{\le 2}(V_1) \subseteq \mathcal{Q}_B(V_1)$; since $f_g$ is an affine combination of circuit wires (so $[f_g] \in \operatorname{span}(\text{wires} \bmod \mathcal{Q}_B(V))$ is nonzero in $V$ and zero in $V_1$), this would force $\mathrm{mixedCubicSpanDimOnB}(P, V_1) + 1 \le \mathrm{mixedCubicSpanDimOnB}(P, V)$, contradicting the stall hypothesis! Hence the rank-$\le 3150$ `polarForm` branch holds, specializing to cross-polar rank $\le 3150$!
3. **Wire-index assembly & end-to-end scope:** Input wires have `polarForm = 0`; each gate $g$ either directly has cross-polar rank $\le 3150$ (Branches 1–2) or satisfies $w_g = f_g + b u_g + a v_g + a b$ where the cross-polar form of $f_g$ on $W_A \times W_B$ has rank $\le 3150$ (either $\le 2$ via Coset Dickson when $f_g \in \mathcal{Q}_B(V)$, or $\le 3150$ via Track 23's full `polarForm` bound when $f_g \notin \mathcal{Q}_B(V)$) and $u_g, v_g$ are affine combinations of wires $< N + g$. Inducting on wire index places every wire's cross-polar form in a single $3150 m$-dimensional separable span on $W_A \times W_B$.
   - Composing with `Track23.polarized_sharp_square_extraction` and `cross_polar_rect_tensor_rank_le_B` proves the **one-sided arbitrary-degree theorem** (`track30_pureB_prep_mc_f2mm`):
     $$R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n - \lfloor \sqrt{\mathrm{mixedCubicSpanDimB}(C)} \rfloor}\right) \;\le\; 3150 \cdot \mathrm{mcSize}(C),$$
     and symmetrically `track30_pureA_prep_mc_f2mm` with `mixedCubicSpanDimA`.
   - When the circuit satisfies `IsDegLeProgram 3` (all gates degree $\le 3$), BOTH `IsDeg3OrPureBPrep` and `IsDeg3OrPureAPrep` hold simultaneously, yielding the minimum-$d_{\mathrm{mix}}$ theorem (`track30_deg3_mc_f2mm_d_mix`):
     $$R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n - \lfloor \sqrt{d_{\mathrm{mix}}(C)} \rfloor}\right) \;\le\; 3150 \cdot \mathrm{mcSize}(C). \quad \blacksquare$$

### Explicit `≥ n²` Separation Circuit (`track30_pureB_separation_exceeds_nsq`, [L3198](../../../RhoFloor/Frontier/Track30.lean#L3198))
For every $n \ge 2$ ($M := n^2 \ge 4$, $N := 2 M$):
- **Phase 1 ($2 M$ AND gates, unused by outputs):** For $t = 0, \dots, M - 1$, compute $q_t = b_t b_{(t+1)\bmod M}$ and $c_t = q_t \cdot b_{(t+2)\bmod M} = b_t b_{(t+1)\bmod M} b_{(t+2)\bmod M}$.
- **Phase 2 ($n^3$ AND gates):** Schoolbook products $a_{i, r} b_{r, j}$ for $i, j, r \in \operatorname{Fin} n$, summed at outputs to compute $\mathrm{f2MM}(n)$.
- Every wire has degree $\le 3$ (`IsDegLeProgram 3`), and every Phase-1 wire is $\operatorname{Pure}_B$ while every Phase-2 wire has degree $\le 2$, so `mixedCubicSpanDimB = 0` $\implies$ `d_mix = 0` $\implies$ `f2MMTensorRank n ≤ 3150 * C.mcSize`.
- Conversely, for $M \ge 4$, the $M$ cyclic triples $\{t, (t+1) \bmod M, (t+2) \bmod M\}$ are pairwise distinct 3-element sets, so evaluating the 3rd derivative along $(e_{M+s}, e_{M+(s+1)\bmod M}, e_{M+(s+2)\bmod M})$ on $c_t$ yields $\delta_{s, t}$, proving `n² ≤ cubicSpanDim` and `n - ⌊√cubicSpanDim⌋ = 0` (demonstrating that raw `cubicSpanDim` is fooled by dead/pure-side cubic preprocessing whereas `d_mix` ignores it). $\blacksquare$

---

## Section 3. Front A Rim Walls (`30A`, `30B`, `30C`)

All cross-polar rank lower bounds use `separable_rank_ge_of_invertible_submatrix` / `separable_rank_ge_of_identity_submatrix`: if $M(x_i, y_j) = \sum_{r=1}^R G_r(x_i) H_r(y_j)$ has an invertible $k \times k$ submatrix ($P \cdot M_{\text{sub}} = I_k$), then $k \le R$ (via `finrank` of the factored linear map $\mathbb{F}_2^k \to \mathbb{F}_2^R \to \mathbb{F}_2^k$).

- **Wall 30A (`wall30A_coupling_asymmetry_pureA`, [L3272](../../../RhoFloor/Frontier/Track30.lean#L3272); `wall30A_coupling_asymmetry_quadA_linB`, [L3331](../../../RhoFloor/Frontier/Track30.lean#L3331)):** At $n_A = n_B = 4$ and $\Lambda = I$:
  - Pure-$A$ cubic $f_1(a, b) = a_0 (a_1 a_2 + a_2 a_3) = a_0 a_2 (a_1 + a_3)$ has $\operatorname{wt}(f_1) = 32 \le 64$ and $B$-anchored coupled cross-polar form $\operatorname{polarForm}(f_1)((a, 0), (b, b))$, whose restriction to $a \in \{1,2,3,4,5,6\}$ and $b \in \{6,5,4,3,2,1\}$ (in 4-bit binary) is the exact $6 \times 6$ identity matrix — Lean-proved lower bound **`rk ≥ 6 > 2`** (Python-verified exact rank `= 6`).
  - Mixed $(2, 1)$ cubic $f_2(a, b) = (a_0 a_1 + a_2 a_3) b_0$ has $\operatorname{wt}(f_2) = 48 \le 64$ and coupled cross-polar form containing an explicit $4 \times 4$ identity submatrix — Lean-proved lower bound **`rk ≥ 4 > 2`** (Python-verified exact rank `= 4`).
- **Wall 30B (`wall30B_product_subspace_uncoupled_cut`, [L3438](../../../RhoFloor/Frontier/Track30.lean#L3438)):** On $\mathbb{F}_2^{k+1} \times \mathbb{F}_2^{k+1}$, $g_k(a, b) = (a_0 + b_0) \sum_{i=1}^k a_i b_i$ satisfies $4 \operatorname{wt}(g_k) \le 2^{2k+2}$ (strictly sub-quarter for $k \ge 1$), vanishes on the coupled hyperplane $a_0 + b_0 = 0$, yet on **any** uncoupled $A$-hyperplane $H_A = \ker L_A$, $H_A \cap \{a_0 = 0\}$ has dimension $\ge k - 1$ inside $\{0\} \times \mathbb{F}_2^k$, yielding $(k - 1)$ linearly independent vectors $w_i$ and dual vectors $v_j$ with $w_i \cdot v_j = \delta_{ij}$; testing at $a = (0, w_i)$ and $b = (1, v_j)$ produces an exact $(k - 1) \times (k - 1)$ identity submatrix (`rk ≥ k - 1`), and symmetrically for any uncoupled $B$-hyperplane. (Hence any target rank $< k - 1$, such as $\le 2$ for $k \ge 4$ or $\le 3150$ for $k \ge 3152$, requires $\ge 2$ uncoupled cuts.)
- **Wall 30C (`wall30C_linear_span_trap_affA_quadB`, [L3644](../../../RhoFloor/Frontier/Track30.lean#L3644)):** On $\mathbb{F}_2^k \times \mathbb{F}_2^{k+1}$, $h_k(a, b) = b_0 \sum_{i=1}^k a_i b_i \in \operatorname{Span}(\operatorname{Aff}_A \cdot \operatorname{Quad}_B)$ has quarter-weight ($4 \operatorname{wt} \le 2^{2k+1}$), obvious rank $\le k$, and exact $k \times k$ identity submatrix at $a = e_i$, $b = (1, e_j)$ (`rk = k`). $\blacksquare$

---

## Section 4. Front B1: Asymmetric `(h_A, h_B)` Extraction, Wall 30D, Off-Diagonal (`5/4 n²`) & Direct (`7/6 n²`) Diagonal Compression, & `f2MatSq`

### 4.1 Asymmetric Extraction & Balanced Wall (`asymmetric_rect_extraction_sharp`, [L3828](../../../RhoFloor/Frontier/Track30.lean#L3828); `asymmetric_square_extraction_sharp`, [L3945](../../../RhoFloor/Frontier/Track30.lean#L3945); `wall30D_balanced_product_annihilation`, [L4014](../../../RhoFloor/Frontier/Track30.lean#L4014))
Over any field $K$ (extending Track 19's arbitrary-field bilinear compression rather than Wigderson–Zuiddam Thm 11.12's large-field version), applying `Track23.rect_row_filtration_sharp` first to $V_A \le \operatorname{Mat}_{n \times n}(K)$ (with parameters $(n, n, w, p)$) and second to $W_C^\top = \{C \in \operatorname{Mat}_{w \times n}(K) : T C \in V_B\}^\top$ (with parameters $(n, w, k, q)$) extracts exact $\mathrm{MM}_{p, k, q}$ whenever $h_A < (n - p + 1)(n - w + 1)$ and $h_B < (n - q + 1)(w - k + 1)$. Setting $p = k = q = c$, $D := n - c + 1$, $a := \lfloor h_A / D \rfloor$, $w := n - a$ works whenever $\lfloor h_A / D \rfloor + \lfloor h_B / D \rfloor < D$, allowing $h_A + h_B$ up to $D^2 + D - 2$ ($n^2 + n - 2 > n^2$ at $c = 1$ for $n \ge 3$).

**Honest Wall (`wall30D_balanced_product_annihilation`):** For any $r \le n$, taking $V_A = \{A : A_{\cdot, j} = 0\ \forall j \ge r\}$ ($\operatorname{codim} = (n - r) n$) and $V_B = \{B : B_{i, \cdot} = 0\ \forall i < r\}$ ($\operatorname{codim} = r n$) gives $h_A + h_B = n^2$ (100% balanced $h_A = h_B = n^2 / 2$ when $n = 2 m, r = m$) with $A B = 0$ identically!

### 4.2 Sharp Off-Diagonal Squaring Compression Beyond `h = n²` (`offdiag_diagonal_extraction_beyond_nsq`, [L4347](../../../RhoFloor/Frontier/Track30.lean#L4347))
Let $K$ be **any** field and $U \le \operatorname{Mat}_n(K)$ any subspace of codimension $\le h_0$ (so the diagonal embedding $W_{\mathrm{diag}} = \{(A, A) : A \in U\} \le \operatorname{Mat}_n(K)^2$ has total codimension $n^2 + \operatorname{codim}(U) \le n^2 + h_0$, strictly $> n^2$ whenever $U$ is proper). Set $m := \lfloor n / 2 \rfloor$ and $c := m - \lfloor \sqrt{h_0} \rfloor$.
1. **Classical off-diagonal embedding:** Define the injective linear map $J : \operatorname{Mat}_m(K)^2 \hookrightarrow \operatorname{Mat}_n(K)$ by
   $$J(A, B) := \begin{bmatrix} 0 & A & 0 \\ B & 0 & 0 \\ 0 & 0 & 0 \end{bmatrix}$$
   (with the zero border present when $n = 2m + 1$ is odd).
2. **Codimension pullback:** Let $V := J^{-1}(U) \le \operatorname{Mat}_m(K)^2$. Since $J$ is injective, $V \cong U \cap \operatorname{range} J$, so by Grassmann's formula,
   $$\operatorname{codim}_{\operatorname{Mat}_m(K)^2}(V) = 2 m^2 - \dim(U \cap \operatorname{range} J) = \dim(U + \operatorname{range} J) - \dim U \le n^2 - \dim U \le h_0.$$
3. **Polarized extraction & anticommutator cancellation:** Applying `Track23.polarized_sharp_square_extraction` to $V$ yields $\Phi_A, \Phi_B : \operatorname{Mat}_c(K) \to \operatorname{Mat}_m(K)$, $\Lambda : \operatorname{Mat}_m(K) \to \operatorname{Mat}_m(K)$, $P_0 \in \operatorname{Mat}_{c \times m}(K)$, $Q_0 \in \operatorname{Mat}_{m \times c}(K)$ such that $(\Phi_A X, 0) \in V$, $(\Lambda(\Phi_B Y), \Phi_B Y) \in V$, and $P_0 (\Phi_A X \cdot \Phi_B Y) Q_0 = X Y$. Setting
   $$\Phi_1(X) := J(\Phi_A X, 0) \in U, \quad \Phi_2(Y) := J(\Lambda(\Phi_B Y), \Phi_B Y) \in U, \quad P := [P_0 \mid 0], \quad Q := \begin{bmatrix} Q_0 \\ 0 \end{bmatrix},$$
   direct block multiplication gives:
   - Top-left $m \times m$ block of $\Phi_1(X) \Phi_2(Y) = J(\Phi_A X, 0) J(\Lambda(\Phi_B Y), \Phi_B Y)$ is $\Phi_A X \cdot \Phi_B Y$;
   - Top-left $m \times m$ block of $\Phi_2(Y) \Phi_1(X) = J(\Lambda(\Phi_B Y), \Phi_B Y) J(\Phi_A X, 0)$ is $0$ (since columns $< m$ of $J(\Phi_A X, 0)$ are identically zero!).
   Hence $P \cdot (\Phi_1(X) \Phi_2(Y) + \Phi_2(Y) \Phi_1(X)) \cdot Q = P_0 (\Phi_A X \cdot \Phi_B Y + 0) Q_0 = X Y$.
   Note the exact finite-$n$ positivity threshold: $c = \lfloor n / 2 \rfloor - \lfloor \sqrt{h_0} \rfloor > 0 \iff h_0 < \lfloor n / 2 \rfloor^2$ (asymptotic rate $1/4$, total diagonal codimension up to $(5/4) n^2$). $\blacksquare$

### 4.3 Companion Direct Block-Orthogonal Compression (`coupled_diagonal_extraction_beyond_nsq`, [L4089](../../../RhoFloor/Frontier/Track30.lean#L4089))
As a companion direct geometric proof without off-diagonal reduction, set $r := \lfloor n / 2 \rfloor$, $s := n - r \ge r$, $c := r - \lfloor \sqrt{3 h_0 / 2} \rfloor$. Whenever $c \ge 1$ — i.e., **iff $3 h_0 < 2 \lfloor n / 2 \rfloor^2$** (note that naive $h_0 < n^2 / 6$ fails for odd $n$, e.g. $n = 5, h_0 = 3 < 25/6$ gives $c = 2 - 2 = 0$; the $1/6$ rate is asymptotic as $n \to \infty$) — set $D := \lfloor \sqrt{3 h_0 / 2} \rfloor + 1 = r - c + 1$, $a := \lfloor h_0 / D \rfloor$, $w := s - a$. Note $3 h_0 < 2 D^2$, $D a \le h_0$, and $2 D \le n - c + 1$.
1. Project $U$ onto the top-right $r \times s$ block ($\operatorname{codim} \le h_0 < D(a + 1) = (r - c + 1)(s - w + 1)$), extract $(P_0, T_0, \Phi_0)$ via `rect_row_filtration_sharp`, lift $\Phi_0$ to $\Phi_A : \operatorname{Mat}_{c \times w} \to U$, and pad $P := [P_0 \mid 0]$, $T := \begin{bmatrix} 0 \\ T_0 \end{bmatrix}$ so **`P * T = 0` identically** and $P \Phi_A(X) T = X$.
2. Pull back $W_C := \{C \in \operatorname{Mat}_{w \times n}(K) : T C \in U\}$ ($\operatorname{codim}(W_C^\top) \le h_0 < 2 D^2 - 2 h_0 \le 2 D (D - a) \le (n - c + 1)(w - c + 1)$), extract $(Q, M_{\mathrm{left}}, \Psi_C)$ with $M_{\mathrm{left}} \Psi_C(Y) Q = Y$, and set $\Phi_1(X) := \Phi_A(X M_{\mathrm{left}}) \in U$, $\Phi_2(Y) := T \Psi_C(Y) \in U$. Since $P T = 0$, $P \Phi_2(Y) \Phi_1(X) Q = 0$, leaving $P (\Phi_1(X) \Phi_2(Y) + \Phi_2(Y) \Phi_1(X)) Q = X Y$. $\blacksquare$

### 4.4 Matrix Squaring Application & Diagonal Nilpotent Wall (`track30_deg3_matsq_sharp_quarter_nsq`, [L4672](../../../RhoFloor/Frontier/Track30.lean#L4672); `track30_deg3_matsq_beyond_nsq`, [L4685](../../../RhoFloor/Frontier/Track30.lean#L4685); `wall30D_diagonal_nilpotent_annihilation`, [L4469](../../../RhoFloor/Frontier/Track30.lean#L4469))
For $\mathrm{f2MatSq}(n)(A) = A^2$, $\operatorname{polarForm}(A \mapsto A^2)(A_1, A_2) = A_1 A_2 + A_2 A_1$. Applying `Track23.deg3_non_erasure_one_cut_peeling` to any degree-3 circuit $C$ computing `f2MatSq n` yields $U \le \operatorname{Mat}_n(\mathbb{F}_2)$ of codimension $\le \mathrm{cubicSpanDim}(C)$ and a $3150 m$-dimensional separable `polarForm` span. Feeding this into `matsq_tensor_rank_of_anticomm_extraction` with Section 4.2 (resp. Section 4.3) yields:
$$R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{\lfloor n / 2 \rfloor - \lfloor \sqrt{\mathrm{cubicSpanDim}(C)} \rfloor}\right) \;\le\; 3150 \cdot \mathrm{mcSize}(C)$$
(strictly positive iff $\mathrm{cubicSpanDim}(C) < \lfloor n / 2 \rfloor^2$), and the companion `3 * cubicSpanDim / 2` bound.
Conversely, $U_{\mathrm{nil}} = \left\{\begin{bmatrix} 0 & X \\ 0 & 0 \end{bmatrix}\right\} \le \operatorname{Mat}_n(K)$ has exact codimension $n^2 - \lfloor n/2 \rfloor \lceil n/2 \rceil = \lceil 3 n^2 / 4 \rceil$ and satisfies $A_1 A_2 = 0$ and $A_1 A_2 + A_2 A_1 = 0$ identically over every field $K$. (In characteristic $2$, adjoining $I_n$ increases dimension by $1$ while keeping $A_1 A_2 + A_2 A_1 = 0$, though $A_1 A_2$ no longer vanishes.) $\blacksquare$

---

## Section 5. Front B2: Tight Rank-`r` Affine Degree-4 Peeling & Wall 30E

### 5.1 Radical-Free Affine Quadratic Collapse (`radical_free_quad_affine_const_codim_le`, [L5135](../../../RhoFloor/Frontier/Track30.lean#L5135))
Let $f : E \to \mathbb{F}_2$ have $\deg f \le 2$, alternating polar form $B$ of rank $\le 2 r$, and be **radical-free**: $\forall x \in \ker B,\ f(x) = f(0)$ (so $f(x) + f(0)$ descends to the nonsingular quotient $E / \ker B$, covering both classical Dickson/Arf classes $\operatorname{Arf} = 0$ and $\operatorname{Arf} = 1$, while excluding non-radical-free quadratics such as homogeneous $x y + x z + y z$ or rank-2 $x y + z$).
1. By `Track23.alternating_exists_isotropic_codim_le`, take isotropic $I_0 \le E$ with $\operatorname{codim}(I_0) \le r$, and enlarge to $I := I_0 \sqcup \ker B$ (still isotropic, $\operatorname{codim}(I) \le r$, $\ker B \le I$).
2. On $I$, $\operatorname{polarForm}(f|_I) = 0$, so $f(x) = L(x) + f(0)$ for some $L \in I^*$ with $L|_{\ker B} = 0$ (by radical-freeness).
3. Choose a complement $U_I$ of $\ker B$ inside $I$ with basis $u_1, \dots, u_k$. The functionals $B(u_1), \dots, B(u_k) \in E^*$ are linearly independent (if $\sum c_i B(u_i) = 0$, then $\sum c_i u_i \in \ker B \cap U_I = \{0\}$). Hence $s \mapsto (B(u_i)(s))_{i=1}^k : E \to \mathbb{F}_2^k$ is surjective, giving $s \in E$ with $B(s, u_i) = B(u_i, s) = L(u_i)$ for all $i$. Since both $B(s, \cdot)$ and $L$ vanish on $\ker B$, $B(s, x) = L(x)$ for all $x \in I$.
4. For every $x \in I$,
   $$f(x + s) = f(x) + f(s) + B(s, x) + f(0) = (L(x) + f(0)) + f(s) + L(x) + f(0) = f(s).$$
   Thus $f$ is constant on the affine subspace $I + s$ of codimension $\le r$. $\blacksquare$

### 5.2 Affine Restriction Invariance & Tight Peeling (`tight_symp_half_rank_affine_collapse`, [L5282](../../../RhoFloor/Frontier/Track30.lean#L5282); `track30_tight_rank_bounded_deg4_beyond_track23`, [L5624](../../../RhoFloor/Frontier/Track30.lean#L5624))
Define $\operatorname{HasTightSympHalfRankLe}(r, f)$ ($r \ge 1$) by $\operatorname{HasSympHalfRankLe}(r - 1, f) \lor (\operatorname{HasSympHalfRankLe}(r, f) \land \operatorname{IsRadicalFree}(f))$.
Given any affine subspace $V + s_0$, set $g(z) := f(z + s_0)$ on $V$. Since $s_0$ cancels in the bilinear polar form of a degree-$\le 2$ function, $B_V(x, y) = B(x, y)$ on $V$.
- If $\operatorname{rank}(B_V) < 2 r$, then by evenness of alternating rank (`alternating_finrank_range_even`), $\operatorname{rank}(B_V) \le 2(r - 1)$, so linear collapse (`hasSympHalfRankLe_const_on_codim_le`) yields a constant linear subspace of codim $\le (r - 1) + 1 = r$ (even when radical-freeness is lost!).
- If $\operatorname{rank}(B_V) = 2 r$, then $2 r = \operatorname{rank}(B_V) \le \operatorname{rank}(B|_V) \le \operatorname{rank}(B) \le 2 r$, forcing $\mathrm{res}_V$ to be injective on $\operatorname{range}(B|_V)$. Thus $z \in \ker B_V \implies B(z) = 0 \implies z \in \ker B$, so $g(z) + g(0) = f(z + s_0) + f(s_0) = f(z) + f(0) + B(z, s_0) = 0$, proving $g$ is STILL radical-free on $V$! Applying Theorem 5.1 collapses $g$ on an affine sub-coset of relative codim $\le r$.

Peeling with potential $\Phi(V, s) = d_2(V, s) + (r - 1) d_3(V, s)$ drops both $d_3$ and $d_2$ by $\ge 1$ at cost $\le r$ cuts per step ($\Delta \Phi \ge 1 + (r - 1) = r$), reaching $(V_{\mathrm{mid}}, s_{\mathrm{mid}})$ where every shifted wire $x \mapsto P.\mathrm{wireZ2}_i(x + s_{\mathrm{mid}})$ has degree $\le 3$. Constructing `P_sh := shiftProgram s_mid C.program` (whose input-wire constants are shifted by $s_{\mathrm{mid}}$ so that `P_sh.wireZ2 i x` agrees with `C.program.wireZ2 i (x + s_mid)` on every wire $i \ge N$, and differs from it by a constant on input wires $i < N$) ensures that `degQuotDimOn P_sh 2 V_mid = degQuotDimOnAffine C.program 2 V_mid s_mid` and that for EVERY wire $w$ and $x, y \in W$, `polarForm (P_sh.wireZ2 w) x y = polarForm (fun z => C.program.wireZ2 w (z + s_mid)) x y` (`shiftProgram_polarForm_eq`, comparing the shifted program's polar form with the original wire evaluated at translated inputs — note that general cubic polar forms change under translation). Composing with `Track23.deg3_non_erasure_one_cut_peeling` on `P_sh` and `separable_polarForm_affine_tensor_rank_le` (where `s_mid` cancels in the bilinear `MM_n` output) yields:
$$R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n - \lfloor \sqrt{d_2(C) + (r - 1) \cdot d_3(C)} \rfloor}\right) \;\le\; 3150 \cdot \mathrm{mcSize}(C).$$
At $r = 1$, $(r - 1) = 0$ gives **zero $d_3$ penalty**: $R_{\mathbb{F}_2}(\mathrm{MM}_{n - \lfloor \sqrt{d_2(C)} \rfloor}) \le 3150 \cdot \mathrm{mcSize}(C)$. $\blacksquare$

### 5.3 Wall 30E (`wall30E_deg4_quarter_weight_dichotomy`, [L5771](../../../RhoFloor/Frontier/Track30.lean#L5771))
Extending Track 12's affine degree-resistance (`Track12.lean:3495`), for any $k \in \mathbb{N}$ define $f_k((a, b), (c, d)) := (a \cdot b)(c \cdot d)$ on $(\mathbb{F}_2^k \times \mathbb{F}_2^k)^2$:
1. **Degree $\le 4$:** Product of two degree-2 inner products.
2. **Strictly sub-quarter weight:** $\operatorname{wt}(f_k) = \operatorname{wt}(a \cdot b)^2 = (2^{2k - 1} - 2^{k - 1})^2 < 2^{4k - 2}$, so $4 \operatorname{wt}(f_k) < 2^{4k}$.
3. **Resists every affine subspace $W + s$ of codimension $< k$:** Let $W_1 = W \cap (\mathbb{F}_2^{2k} \times \{0\})$ and $W_2 = W \cap (\{0\} \times \mathbb{F}_2^{2k})$. Both have $\dim W_i > k$, hence neither can be isotropic for the nondegenerate symplectic form $B_{\mathrm{std}}(u, v) = u_1 \cdot v_2 + u_2 \cdot v_1$ (maximal isotropic dimension $= k$). Thus there exist $d_1, d_2 \in W_1$ with $B_{\mathrm{std}}(d_1, d_2) = 1$ and $d_3, d_4 \in W_2$ with $B_{\mathrm{std}}(d_3, d_4) = 1$. The 4th iterated derivative at $s$ along $((d_1, 0), (d_2, 0), (0, d_3), (0, d_4))$ factors cleanly as
   $$D_{(d_1, 0)} D_{(d_2, 0)} D_{(0, d_3)} D_{(0, d_4)} f_k(s) = B_{\mathrm{std}}(d_1, d_2) \cdot B_{\mathrm{std}}(d_3, d_4) = 1 \ne 0,$$
   so $f_k|_{W + s}$ fails `IsDegLe 3`.
4. **Two-argument `polarForm` separable rank $\ge k^2$:** Evaluating $\operatorname{polarForm}(f_k)$ at $x_{i, j} = ((e_i, 0), (e_j, 0))$ and $y_{i', j'} = ((0, e_{i'}), (0, e_{j'}))$ produces an exact $k^2 \times k^2$ identity matrix $\delta_{(i, j), (i', j')}$, forcing $k^2 \le R$. $\blacksquare$
