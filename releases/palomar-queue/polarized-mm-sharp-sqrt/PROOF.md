# Exact Pointwise-Sharp Polarized `MM_n` Compression (`c*(n, h, K) = n - ⌊√h⌋`) Over Every Field `K`

This exposition mirrors the exact structure, definitions, pure-$\mathbb{N}$ inequalities, and theorem statements formalized in [`PolarizedMMSharp/Compression.lean`](./PolarizedMMSharp/Compression.lean), [`PolarizedMMSharp/CircuitBridge.lean`](./PolarizedMMSharp/CircuitBridge.lean), and [`Solution.lean`](./Solution.lean).

---

## 0. Context & Literature Positioning

Classical Strassen compression (see [Wigderson–Zuiddam 2025, Theorem 11.12](https://www.math.ias.edu/~avi/PUBLICATIONS/Wigderson_Zuiddam_Final_2025.pdf#page=111); cf. [Alman–Li, CCC 2026, §5.4](https://drops.dagstuhl.de/storage/00lipics/lipics-vol383-ccc2026/html/LIPIcs.CCC.2026.36/LIPIcs.CCC.2026.36.html)) achieves the single-matrix rectangular codimension threshold
$$\mathrm{codim}_K\,W \;<\; (n - p + 1)(d - k + 1)$$
over **sufficiently large fields** via duality / Zariski-open projections.

This formalization removes the large-field restriction completely — proving the exact threshold over **every field $K$ (finite or infinite, any characteristic, including $\mathbb{F}_2$)** via **1-D line-projection telescoping** on row-filtration pivot spaces — and applies it in a two-stage cascade to determine the exact pointwise extremal polarized matrix-multiplication compression function across all fields:
$$c^*(n, h, K) \;=\; n - \lfloor\sqrt{h}\rfloor \qquad (n \ge 0,\; 0 \le h \le n^2).$$

---

## 1. Dual-Free Rank-Nullity Split (`polarized_rank_nullity_split`)

Let $K$ be any field and $V \le \mathrm{Mat}_n(K) \times \mathrm{Mat}_n(K)$ any subspace. Define $\varphi_2 : V \to_K \mathrm{Mat}_n(K)$ by $\varphi_2(A, B) = B$, and set:
$$V_B := \mathrm{range}(\varphi_2), \qquad V_A := V.\mathrm{comap}(\mathrm{inl}) = \{A \in \mathrm{Mat}_n(K) \mid (A, 0) \in V\}.$$

1. The linear equivalence $A \mapsto ((A, 0), \mathrm{rfl})$ identifies $V_A \simeq_K \ker(\varphi_2)$, so Rank-Nullity gives $\dim_K V_A + \dim_K V_B = \dim_K V$, equivalently $h_A + h_B = \mathrm{codim}\,V$ where $h_A := n^2 - \dim_K V_A$ and $h_B := n^2 - \dim_K V_B$.
2. Picking a linear right-inverse $\mathrm{sec}_B : V_B \to_K V$ of $\varphi_2.\mathrm{rangeRestrict}$ and extending $\mathrm{fst} \circ \mathrm{sec}_B$ to all of $\mathrm{Mat}_n(K)$ via `Submodule.projectionOnto` produces a global linear map $\Lambda : \mathrm{Mat}_n(K) \to_K \mathrm{Mat}_n(K)$ with $(\Lambda(B), B) \in V$ for all $B \in V_B$ and $(A, 0) \in V$ for all $A \in V_A$.

---

## 2. Sharp Single-Stage Compression via 1-D Line-Projection Telescoping (`rect_row_filtration_sharp`)

Let $K$ be **any** field (finite or infinite, any characteristic), $1 \le k \le d$, $p \le n$, and $W \le \mathrm{Mat}_{n \times d}(K)$ with:
$$n d - \dim_K W \;<\; (n - p + 1)(d - k + 1).$$
We construct $P \in \mathrm{Mat}_{p \times n}(K)$, $T \in \mathrm{Mat}_{d \times k}(K)$, and $\Phi : \mathrm{Mat}_{p \times k}(K) \to_K \mathrm{Mat}_{n \times d}(K)$ with $\Phi(X) \in W$ and $P \cdot \Phi(X) \cdot T = X$ identically for all $X$. (If $p = 0$, $(0, 0, 0)$ works vacuously; assume $1 \le p \le n$.)

### 2.1 Row Filtration & Characteristic-Free Back-Substitution

Define the row filtration $F_r := \{A \in W \mid \forall i < r,\, A_i = 0\}$ and pivot row spaces $S_i := \{A_i \mid A \in F_i\} \le K^d$. Telescoping Rank-Nullity (`sum_finrank_rowFiltPivotSpace`) gives $\sum_{i=0}^{n-1} \dim_K S_i = \dim_K W$.

For any $T \in \mathrm{Mat}_{d \times k}(K)$, let $\mathrm{goodSet} := \{i \in \mathrm{Fin}\,n \mid v \mapsto v^\top T : S_i \to K^k \text{ is surjective}\}$. If $p \le |\mathrm{goodSet}|$, choose the $p$ smallest indices $i_0 < \cdots < i_{p-1}$ in $\mathrm{goodSet}$, let $P_{a,j} = \delta_{j, i_a}$ select those rows, pick linear right-inverses $\mathrm{sec}_a : K^k \to_K F_{i_a}$, and inductively build:
$$\mathrm{build}_{r+1}(X) := \mathrm{build}_r(X) + \mathrm{sec}_r\!\bigl(X_r - (\mathrm{build}_r(X))_{i_r} T\bigr).$$
Because subtraction works in every characteristic (`row_filtration_backsub_of_good_T`), $\Phi := W.\mathrm{subtype} \circ \mathrm{build}_p$ satisfies $\Phi(X) \in W$ and $P \cdot \Phi(X) \cdot T = X$ identically.

### 2.2 Single 1-D Line-Projection Step (`exists_linMap_dim_pred_weight_step`)

Define the excess weight $w_k(s) := s + 1 - k$ in $\mathbb{N}$ (equal to $\max(0, s - k + 1)$ for $k \ge 1$). Given $k \le m$, $\dim_K E = m + 1$, and subspaces $S_0, \dots, S_{n-1} \le E$:

For any nonzero $v \in E$, let $L_v := K \cdot v$ ($\dim_K L_v = 1$) and let $\pi_v : E \to_K K^m$ be $L_v.\mathrm{mkQ}$ composed with an isomorphism $(E \mathbin{\!/\!} L_v) \simeq_K K^m$. By Rank-Nullity on $L_v.\mathrm{mkQ}|_{S_i}$, $\dim((S_i).\mathrm{map}\,\pi_v)$ equals $\dim S_i - 1$ if $v \in S_i$ and $\dim S_i$ otherwise, so:
$$w_k\!\bigl(\dim((S_i).\mathrm{map}\,\pi_v)\bigr) + \mathbf{1}[v \in S_i \land k \le \dim S_i] \;=\; w_k(\dim S_i).$$

- **Finite field $K$ ($Q = |K| \ge 2$, $k \le m$):** Average over $\Omega := E \setminus \{0\}$ ($|\Omega| = Q^{m+1} - 1$). For each $i$ with $k \le s := \dim S_i \le m + 1$, exactly $Q^s - 1$ vectors $v \in \Omega$ lie in $S_i$. Setting $r := m + 1 - s \ge 0$ and $a := s + 1 - k \ge 1$ gives $m - k + 2 = r + a$, $s + r = m + 1$, $r + 1 \le 2^r \le Q^r$, $r + a \le a(r + 1) \le a Q^r$, and $Q^r(Q^s - 1) = Q^{m+1} - Q^r \le Q^{m+1} - 1$, yielding:
  $$(m - k + 2)(Q^s - 1) \;\le\; (s + 1 - k)(Q^{m+1} - 1)$$
  (`finfield_line_proj_weight_ineq`). Summing over $i$ and applying pigeonhole over $\Omega$ produces $v \in \Omega$ with:
  $$(m - k + 1) \sum_{i} w_k(\dim S_i) \;\le\; (m - k + 2) \sum_{i} w_k\!\bigl(\dim((S_i).\mathrm{map}\,\pi_v)\bigr). \tag{$\star$}$$
- **Infinite field $K$:** Since no finite union of proper submodules covers $E$ (`exists_notMem_finset_proper_submodules`), pick $v \ne 0$ outside every proper $S_i \ne \top$. Then $w_k$ is unchanged for $S_i \ne \top$ and drops from $m - k + 2$ to $m - k + 1$ for $S_i = \top$, preserving $(\star)$ directly.

### 2.3 Telescoping from $d$ Down to $k$ (`exists_linMap_to_fin_k_weight`)

Inducting on $r := d - k$ and cancelling $r + 1 > 0$ at each step composes the 1-D projections into $\pi : K^d \to_K K^k$ (represented by $T \in \mathrm{Mat}_{d \times k}(K)$) satisfying:
$$\sum_{i=0}^{n-1} w_k(\dim S_i) \;\le\; (d - k + 1) \sum_{i=0}^{n-1} w_k\!\bigl(\dim((S_i).\mathrm{map}\,\pi)\bigr).$$
Since $(S_i).\mathrm{map}\,\pi \le K^k$, the right-hand sum equals $|\mathrm{goodSet}|$. Using $\dim W \le \sum_i w_k(\dim S_i) + n(k - 1)$ and the identity $(n - p + 1)(d - k + 1) + (p - 1)(d - k + 1) + n(k - 1) = n d$ yields $(d - k + 1)(p - 1) < (d - k + 1)|\mathrm{goodSet}|$, hence $p \le |\mathrm{goodSet}|$, completing `rect_row_filtration_sharp`.

*(Note: `PolarizedMMSharp/Compression.lean` also retains the direct finite-field averaging and infinite-field polynomial line-stepping theorems `rect_row_filtration_backsub_finfield`, `rect_row_filtration_backsub_infinite`, and `rect_row_filtration_backsub`.)*

---

## 3. Sharp Square Cascade `c = n - ⌊√h⌋` (`polarized_sharp_square_extraction`)

Let $K$ be any field, $n, h \in \mathbb{N}$, and $V \le \mathrm{Mat}_n(K)^2$ with $2n^2 - \dim_K V \le h$. Set $c := n - \lfloor\sqrt{h}\rfloor$.
- If $c = 0$ ($n \le \lfloor\sqrt{h}\rfloor$), $(0, 0, 0, 0, 0)$ works vacuously on $\mathrm{Fin}\,0$.
- If $c \ge 1$, then $\lfloor\sqrt{h}\rfloor < n$. Set $D := \lfloor\sqrt{h}\rfloor + 1$ (so $D \le n$, $n - c + 1 = D$, and $h < D^2$).
  1. Split $V$ into $(V_A, V_B, \Lambda)$ via Section 1 with $h_A + h_B \le h < D^2$.
  2. Set $a := \lfloor h_A / D \rfloor$ and $w := n - a$. Then $a < D$, $1 \le c \le w \le n$, and:
     - **Stage 1 budget:** $h_A < D(a + 1) = (n - c + 1)(n - w + 1)$. Applying `rect_row_filtration_sharp` to $V_A \le \mathrm{Mat}_{n \times n}(K)$ with $(p, k) = (c, w)$ gives $(P, T, \Phi_A)$ with $P \cdot \Phi_A(Z) \cdot T = Z$. Since $c \ge 1$, $\mathrm{mul}_T : C \mapsto T \cdot C$ is automatically injective (evaluating at $Z = E_{0, r}$ recovers row $r$ of $C$).
     - **Stage 2 budget:** $W_C := V_B.\mathrm{comap}(\mathrm{mul}_T) \le \mathrm{Mat}_{w \times n}(K)$ satisfies $w n \le \dim_K W_C + h_B$. Transposing to $W_C^\top \le \mathrm{Mat}_{n \times w}(K)$ gives $n w - \dim_K W_C^\top \le h_B$. Since $D a \le h_A$ and $h_A + h_B < D^2 = D a + D(D - a)$, we have $h_B < D(D - a) = (n - c + 1)(w - c + 1)$. Applying `rect_row_filtration_sharp` to $W_C^\top$ with $(p, k) = (c, c)$ yields $(Q^\top, M_{\mathrm{left}}^\top, \Psi_C^\top)$.
  3. **Stage 3 assembly:** Set $Q := (Q^\top)^\top$, $M_{\mathrm{left}} := (M_{\mathrm{left}}^\top)^\top$, $\Psi_C(Y) := (\Psi_C^\top(Y^\top))^\top \in W_C$, $\Phi_A'(X) := \Phi_A(X \cdot M_{\mathrm{left}}) \in V_A$, and $\Phi_B'(Y) := T \cdot \Psi_C(Y) \in V_B$. Then $(\Phi_A'(X) + \Lambda(\Phi_B'(Y)), \Phi_B'(Y)) \in V$ and:
     $$P \cdot \bigl(\Phi_A'(X) \cdot \Phi_B'(Y)\bigr) \cdot Q
       = \bigl(P \cdot \Phi_A(X \cdot M_{\mathrm{left}}) \cdot T\bigr) \cdot \Psi_C(Y) \cdot Q
       = X \cdot \bigl(M_{\mathrm{left}} \cdot \Psi_C(Y) \cdot Q\bigr)
       = X \cdot Y.$$

**Linear-scale pure-$\mathbb{N}$ corollary (`sub_sqrt_ge_half_gap`):** For every fixed $\mathrm{num} < \mathrm{den}$ and $\mathrm{den} \cdot h \le \mathrm{num} \cdot n^2$, setting $s := \lfloor ((\mathrm{den} - \mathrm{num}) n) / (2\,\mathrm{den}) \rfloor$ satisfies $(2\,\mathrm{den}(n - s))^2 \ge ((\mathrm{den} + \mathrm{num}) n)^2 \ge 4\,\mathrm{den}\,\mathrm{num}\,n^2 \ge (2\,\mathrm{den})^2 h$, hence $h \le (n - s)^2$ and $s \le n - \lfloor\sqrt{h}\rfloor$ unconditionally for all $n \in \mathbb{N}$.

---

## 4. Exact Matching `D × D` Block Obstruction & `h = n²` Wall

### 4.1 `D × D` Block Obstruction (`polarized_sharp_square_obstruction`)

Let $K$ be any field, $D \le n$, and $c > n - D$. Define $V_D := \ker(\mathrm{res})$ where $\mathrm{res}(A, B) = A|_{[0, D) \times [0, D)}$.
1. Since $\mathrm{res}$ surjects onto $\mathrm{Mat}_D(K)$, Rank-Nullity gives $\mathrm{codim}_K\,V_D = D^2$.
2. Suppose $(\Phi_A, \Phi_B, \Lambda, P, Q)$ extracts polarized $\mathrm{MM}_{c,c,c}$ inside $V_D$. Setting $Y = 0$ yields $(\Phi_A X)_{i, j} = 0$ for all $i, j < D$; setting $Y = 1$ yields $P \cdot \Phi_A(X) \cdot R = X$ for all $X$, where $R := \Phi_B(1) \cdot Q$.
3. The linear maps $u \mapsto (u^\top P)|_{\ge D}$ and $v \mapsto (R v)|_{\ge D}$ map $K^c \to K^{n - D}$; since $n - D < c$, both have nonzero kernel vectors $u, v \in K^c \setminus \{0\}$. Choosing $a_0, b_0$ with $u_{a_0} \ne 0$, $v_{b_0} \ne 0$ and setting $X := E_{a_0, b_0}$ gives
   $$0 \ne u_{a_0} v_{b_0} = u^\top X v = \sum_{i, j} (u^\top P)_i (\Phi_A X)_{i, j} (R v)_j = 0,$$
   a contradiction since every $(i, j)$ has $i \ge D$, $j \ge D$, or $i, j < D$.

### 4.2 Exact `h = n²` Annihilation Threshold (`polarized_annihilation_threshold_exact_any_field`)

If $A \cdot B = 0$ for all $A \in V_A, B \in V_B$, then every row of $V_A$ is orthogonal to the column span $C_B \le K^n$ of $V_B$, giving $\dim V_A + \dim V_B \le n(\dim C_B^\perp + \dim C_B) = n^2$ (`mat_mul_zero_finrank_sum_le_any_field`). Hence every $V$ of codimension $< n^2$ admits $A \in V_A, B \in V_B$ with $A B \ne 0$, yielding both non-annihilation and an explicit polarized $\mathrm{MM}_{1,1,1}$ extraction by isolating a nonzero entry $(A B)_{i_0, j_0}$. Conversely, $V_0 = \{(0, B)\}$ has codimension $n^2$, annihilates $p_1 q_2 + q_1 p_2$, and admits no polarized $\mathrm{MM}_{1,1,1}$ extraction.

---

## 5. Direct Square Arbitrary-Field & `𝔽₂` Circuit Tensor-Rank Bounds

1. **Arbitrary field $K$ (`polarized_sharp_square_tensor_rank_lb_any_field`):** Evaluating any rank-$R$ bilinear decomposition of $p_1.1 \cdot p_2.2 + p_2.1 \cdot p_1.2$ on $V \times V$ at $(\Phi_A(E_{a,b}), 0)$ and $(\Lambda(\Phi_B(E_{c',d})), \Phi_B(E_{c',d}))$ and projecting by $P(\cdot)Q$ directly constructs an `MMRectBilinearDecomp K c c c R` for $c = n - \lfloor\sqrt{h}\rfloor$, proving $R_K(\mathrm{MM}_{n - \lfloor\sqrt{h}\rfloor}) \le R$.
2. **`𝔽₂` Boolean circuits (`PolarizedMMSharp/CircuitBridge.lean`):**
   - For any semantic degree-$\le 2$ product of wires over $\mathbb{F}_2$, pure-$\mathbb{Z}$ Walsh squaring (`deg2_product_polarForm_step`) bounds the range dimension of the alternating polar form by $\le 2$, and `alternating_rank_le_two_decomp` splits any rank-$\le 2$ alternating form as $L_1(x) L_2(y) + L_2(x) L_1(y)$.
   - Inducting over the $m = C.\mathrm{mcSize}$ `AND` gates (`deg2_program_polarForm_span`) places every wire polar form in a single $\le 2m$-dimensional rank-1 bilinear span.
   - Pulling back the circuit along `polarized_sharp_square_extraction` directly yields `f2MMTensorRank (n - Nat.sqrt h) ≤ 2 * C.mcSize` (`track19_subspace_deg2_sharp_square_tensor_rank_le`) and, combined with `sub_sqrt_ge_half_gap`, `track19_subspace_deg2_sharp_linear_scale`.

---

## 6. Headline Theorem Index

| Declaration in `PolarizedMMSharp` (`Solution.lean`) | Statement |
|---|---|
| `rect_row_filtration_sharp` | Over every field $K$, $1 \le k \le d$, $p \le n$, $nd - \dim_K W < (n - p + 1)(d - k + 1)$ yields $(P, T, \Phi)$ into $W$ with $P \cdot \Phi(X) \cdot T = X$ |
| `polarized_sharp_square_extraction` | Over every field $K$ and all $n, h \in \mathbb{N}$, $\mathrm{codim}_K\,V \le h$ yields exact square polarized $\mathrm{MM}_c$ inside $V$ for $c = n - \lfloor\sqrt{h}\rfloor$ |
| `polarized_sharp_square_obstruction` | Over every field $K$, every $D \le n$, and every $c > n - D$, $V_D$ has $\mathrm{codim}\,V_D = D^2$ and admits no polarized $\mathrm{MM}_{c,c,c}$ extraction |
| `polarized_annihilation_threshold_exact_any_field` | Over every field $K$ and every $n \in \mathbb{N}$, $\mathrm{codim}\,V < n^2$ implies non-annihilation and $\mathrm{MM}_{1,1,1}$ extraction; $V_0 = \{(0, B)\}$ has $\mathrm{codim}\,V_0 = n^2$ and annihilates |
| `polarized_sharp_square_tensor_rank_lb_any_field` | Over every field $K$, any rank-$R$ bilinear decomposition of $p_1.1 \cdot p_2.2 + p_2.1 \cdot p_1.2$ on $V \times V$ ($\mathrm{codim}\,V \le h$) forces $R_K(\mathrm{MM}_{n - \lfloor\sqrt{h}\rfloor}) \le R$ |
| `track19_subspace_deg2_sharp_square_tensor_rank_le` | For all $n, h \in \mathbb{N}$, any $\mathrm{F2MM}_n$ `MCCircuit` whose wires drop to `IsDegLe 2` on $V \le \mathbb{F}_2^{2n^2}$ ($\mathrm{codim}\,V \le h$) satisfies $R_{\mathbb{F}_2}(\mathrm{MM}_{n - \lfloor\sqrt{h}\rfloor}) \le 2 \cdot C.\mathrm{mcSize}$ |
| `track19_subspace_deg2_sharp_linear_scale` | For all fixed $\mathrm{num} < \mathrm{den}$, all $n, h \in \mathbb{N}$ with $\mathrm{den} \cdot h \le \mathrm{num} \cdot n^2$, and any $\mathrm{F2MM}_n$ `MCCircuit` $C$ whose wires drop to `IsDegLe 2` on $V \le \mathbb{F}_2^{2n^2}$ ($\mathrm{codim}\,V \le h$), yields $\lfloor((\mathrm{den} - \mathrm{num}) n)/(2\,\mathrm{den})\rfloor \le n - \lfloor\sqrt{h}\rfloor$ and $R_{\mathbb{F}_2}(\mathrm{MM}_{n - \lfloor\sqrt{h}\rfloor}) \le 2 \cdot C.\mathrm{mcSize}$ |

---

## 7. Verification Commands

```bash
LEAN_NUM_THREADS=2 lake build Challenge
LEAN_NUM_THREADS=2 lake build --wfail PolarizedMMSharp Solution Audit
python3 -W error -B verify_track19.py
```
