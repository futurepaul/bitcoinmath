# Wave 43A (Sketch 69) — Technical Proofs, Exact Telemetry, Concrete `F2MM_2/3/4` Audits, & Kernel Verification Logs (`RhoFloor/MatrixMulMCFloor.lean`)

Companion executive synthesis: [`sketches/69-f2-matrix-mul-mc-and-gabidulin-plotkin.md`](69-f2-matrix-mul-mc-and-gabidulin-plotkin.md).  
Lean 4 kernel formalization (`4,979` LOC, `503` declarations checked, `0 sorry`, `0 native_decide`, `0 bv_decide`, `0` errors, `0` warnings): [`RhoFloor/MatrixMulMCFloor.lean`](../RhoFloor/MatrixMulMCFloor.lean).  
Exact witness suite & compact telemetry (`results.json` = `16,338` bytes = `16.0 KB`): [`sketches/colab-f2-matrix-mul-mc/`](colab-f2-matrix-mul-mc/).

---

## 1. Theorem-to-Lean 4 Cross-Reference

| Theorem / Definition | Mathematical Statement | Lean 4 Symbol & Location |
|---|---|---|
| Rectangular & Square `F2MM` | $\mathrm{F2MM}_{p,k,q} : \mathbb{F}_2^{pk+kq} \to \mathbb{F}_2^{pq}$, $\mathrm{F2MM}_n = \mathrm{F2MM}_{n,n,n}$ | [`f2mmRect`](../RhoFloor/MatrixMulMCFloor.lean#L74), `f2mm` |
| Exact Kronecker Polar Rank Law | $\mathrm{quadRank}(\mathrm{mmQuad}\,M) = 2k \cdot \mathrm{rk}_{\mathbb{F}_2}(M)$ (`2n · rk(M)` square) | [`mmQuad_quadRank_eq`](../RhoFloor/MatrixMulMCFloor.lean#L432) |
| Ambient Dimension (`r₁ = pq`) | $\dim_{\mathbb{F}_2}(\mathrm{ambientSubspace}(\mathrm{F2MM}_{p,k,q}) / \mathrm{Aff}) = pq$ ($k \ge 1$) | [`ambientSubspace_f2mmRect_finrank`](../RhoFloor/MatrixMulMCFloor.lean#L655) |
| Universal Affine Pullback Slack Monotonicity | $\mathrm{SlackClosed}_s(\mathrm{pullAff}_0(T)(A)) \implies \mathrm{SlackClosed}_s(A)$ for ANY linear $T$ | [`slackClosed_of_pullAff`](../RhoFloor/MatrixMulMCFloor.lean#L712) |
| Kernel-Supremum Alternating Rank Lemma | $\mathrm{altRank}(B|_K) = \mathrm{altRank}(B|_{K + \ker B})$ | [`altRank_pullBilin_sup_ker`](../RhoFloor/MatrixMulMCFloor.lean#L774) |
| Exact Polar Kernel Characterization | $\ker(\mathrm{polarForm}(\mathrm{mmQuad}\,M)) = \mathrm{mmBlockZero}(\mathrm{col}(M), \mathrm{row}(M))$ | [`ker_polarForm_mmQuad_eq`](../RhoFloor/MatrixMulMCFloor.lean#L846) |
| **Track 1B Headline — Min-Rank Compression** | $s + t + 1 \le (k - 1)\min(p, q) \implies \mathrm{SlackClosed}_s(\mathrm{mmRestrictedAmbient}\,K)$ | [`mm_minRank_compression_slackClosed`](../RhoFloor/MatrixMulMCFloor.lean#L1185) |
| **Track 1B Rectangular Unrestricted Floor** | $\mathrm{MC}(\mathrm{F2MM}_{p,k,q}) \ge pq + (k - 1)\min(p, q)$ ($\forall p,q \ge 1, k \ge 2$) | [`mc_f2mmRect_ge`](../RhoFloor/MatrixMulMCFloor.lean#L1423) |
| **Track 1B Square Unrestricted Floor** | $\mathrm{MC}(\mathrm{F2MM}_n) \ge 2n^2 - n$ ($\forall n \ge 1$, arbitrary depth & degree!) | [`mc_f2mm_ge_two_n2_sub_n`](../RhoFloor/MatrixMulMCFloor.lean#L1466) |
| Concrete Unrestricted Small-$n$ Corollaries | $\mathrm{MC}(\mathrm{F2MM}_2) \ge 6$, $\mathrm{MC}(\mathrm{F2MM}_3) \ge 15$, $\mathrm{MC}(\mathrm{F2MM}_4) \ge 28$ | [`mc_f2mm2_ge_6`](../RhoFloor/MatrixMulMCFloor.lean#L1501), [`mc_f2mm3_ge_15`](../RhoFloor/MatrixMulMCFloor.lean#L1505), [`mc_f2mm4_ge_28`](../RhoFloor/MatrixMulMCFloor.lean#L1509) |
| Track 1A Direct Baseline Floor | $\mathrm{MC}(\mathrm{F2MM}_n) \ge n^2 + n - 1$ ($\forall n \ge 3$) | [`mc_f2mm_ge_n2_add_n_sub_1`](../RhoFloor/MatrixMulMCFloor.lean#L1516) |
| Exact `GL_n(𝔽₂)` Lower Bound | $2^{n^2} \le 4 \cdot |\{M \in \mathbb{F}_2^{n \times n} : \mathrm{rk}(M) = n\}|$ | [`four_mul_card_gl_ge`](../RhoFloor/MatrixMulMCFloor.lean#L1760) |
| Binary Matrix Rank Spectrum Upper Bound | $|\{M \in \mathbb{F}_2^{n \times n} : \mathrm{rk}(M) \le r\}| \le 4 \cdot 2^{2nr - r^2}$ ($\forall r \le n$) | [`card_matrix_rank_le`](../RhoFloor/MatrixMulMCFloor.lean#L1793) |
| Linear-Code Average-Weight & Plotkin Bound | $2 \sum_{x \in S} \mathrm{wt}(\varphi x) \le m|S|$; $2(2^k - 1)d \le m \cdot 2^k$ | [`linear_map_sum_hammingWeight_le`](../RhoFloor/MatrixMulMCFloor.lean#L1931), [`linear_code_plotkin_bound`](../RhoFloor/MatrixMulMCFloor.lean#L1989) |
| `deg ≤ 2` Matrix-Rank Code Extraction | $\exists \varphi : \mathbb{F}_2^{n \times n} \hookrightarrow \mathbb{F}_2^m,\; \forall M,\; n \cdot \mathrm{rk}(M) \le \mathrm{wt}(\varphi M)$ | [`circuit_deg2_to_f2mm_linMap`](../RhoFloor/MatrixMulMCFloor.lean#L2033) |
| **Track 2A Direct Average-Weight Floor** | $8n^2 - 7n + 1 \le 4 \cdot \mathrm{MC}_{\deg \le 2}(\mathrm{F2MM}_n)$ ($\forall n \ge 1$) | [`deg2_mc_f2mm_avg_weight_floor`](../RhoFloor/MatrixMulMCFloor.lean#L2241) |
| **Track 2B Subcode Plotkin Floor** | $2(2^k - 1)(r+1)n \le m \cdot 2^k$ and $2n^2 \le m + 2n(\lfloor\sqrt{\lceil\log_2(4n^2)\rceil + 3}\rfloor + 1)$ | [`deg2_mc_f2mm_plotkin_floor`](../RhoFloor/MatrixMulMCFloor.lean#L2437), [`deg2_mc_f2mm_plotkin_sqrt_log`](../RhoFloor/MatrixMulMCFloor.lean#L2511) |
| Strassen 7-`AND` `F2MM_2` Upper Bound | `strassenCircuit.mcSize = 7 ∧ multDepth = 1 ∧ IsDeg2Program ∧ computes (f2mm 2)` | [`mc_f2mm2_le_7`](../RhoFloor/MatrixMulMCFloor.lean#L2734) |
| 2×2 Block-Rank Obstruction | No 3 rank-$\le 2$ quadratics satisfy $B_{M_1} = G_0 + G_1, B_{M_2} = G_1 + G_2$ for $\mathrm{rk}(M_1)=\mathrm{rk}(M_2)=\mathrm{rk}(M_1+M_2)=1$ | [`f2mm2_no_three_rk2_span_two_rank1`](../RhoFloor/MatrixMulMCFloor.lean#L2962) |
| **Track 2C Exact $\mathrm{MC}_{\deg \le 2}(\mathrm{F2MM}_2) = 7$** | $\mathrm{IsDeg2Program}(C.\mathrm{prog}) \wedge C.\mathrm{computes}(\mathrm{f2mm}\,2) \implies 7 \le C.\mathrm{mcSize}$ | [`mc_f2mm2_deg2_ge_7`](../RhoFloor/MatrixMulMCFloor.lean#L3340) |
| **Track 3A Gabidulin MRD Matrix Code over $\mathbb{F}_2$** | $\exists W_{\mathrm{Gab}} \le \mathbb{F}_2^{n \times n},\; \dim W_{\mathrm{Gab}} = n(n-r) \wedge \forall M \in W_{\mathrm{Gab}} \setminus \{0\},\; \mathrm{rk}(M) \ge r + 1$ | [`gabidulin_mrd_matrix_code`](../RhoFloor/MatrixMulMCFloor.lean#L3814) |
| **Track 3A Matrix-Subspace Theorem over $\mathbb{F}_2$** | $\max\{\dim V : V \le \mathbb{F}_2^{n \times n},\; \forall M \in V, \mathrm{rk}(M) \le r\} = nr$ (sharp!) | [`matrix_rank_le_subspace_finrank_le`](../RhoFloor/MatrixMulMCFloor.lean#L3964), [`matrix_rank_le_subspace_sharp`](../RhoFloor/MatrixMulMCFloor.lean#L3996) |
| **Track 3B Codim-$t$ Restriction Kernel Floor** | $\dim_{\mathbb{F}_2}\ker(\rho_K) \le n \lfloor t/n \rfloor \le t$ on every codim-$t$ subspace $K$ | [`f2mm_codim_t_kernel_le`](../RhoFloor/MatrixMulMCFloor.lean#L4076), [`f2mm_codim_t_kernel_le_t`](../RhoFloor/MatrixMulMCFloor.lean#L4105) |
| Restricted-Layer Coding Step | $m_{\mathrm{hi}} + \lceil\log_2(4n)\rceil \le (n - r)^2 \implies 2nr \le m_{\mathrm{cur}} + 2t$ | [`f2mm_restricted_layer_linMap`](../RhoFloor/MatrixMulMCFloor.lean#L4117), [`f2mm_restricted_layer_avg_weight_floor`](../RhoFloor/MatrixMulMCFloor.lean#L4451) |
| **Track 3C Master All-$n$ All-$d$ Inequality** | $n^2 \le 16^{2^d - 1}((C.\mathrm{mcSize} - n^2) + 2n + \lceil\log_2(4n)\rceil)$ ($\forall n \ge 1$) | [`f2mm_master_size_multDepth_ineq`](../RhoFloor/MatrixMulMCFloor.lean#L4627) |
| Constant-Depth `(1 + c_d) n²` Floor | $(16^{2^d - 1} + 1) n^2 \le 16^{2^d - 1}(C.\mathrm{mcSize} + 2n + \lceil\log_2(4n)\rceil)$ | [`f2mm_const_multDepth_linear_floor`](../RhoFloor/MatrixMulMCFloor.lean#L4769) |
| Direct Depth-2 Cauchy–Schwarz Floor | $1393 n^2 \le 1189\,C.\mathrm{mcSize} + 41(24n + 17n(\lfloor\sqrt{L}\rfloor + 1) + 21 L)$ ($1.17157 n^2$) | [`f2mm_multDepth2_linear_floor`](../RhoFloor/MatrixMulMCFloor.lean#L4798) |
| **Track 3C Unrestricted Size–Depth Tradeoff** | $2^{2^D}((m - n^2) + 2n + \lceil\log_2(4n)\rceil) < n^2 \implies D < d_{\mathrm{nl}}(C) + 2$ (`Ω(log log(1/ε))`) | [`f2mm_size_multDepth_loglog_tradeoff`](../RhoFloor/MatrixMulMCFloor.lean#L4954) |

---

## 2. Full Mathematical Proofs

### 2.1 Exact Kronecker Polar Rank Law (`mmQuad_quadRank_eq`)
Let $E = \mathrm{MMInput}(p, k, q) = \mathbb{F}_2^{p \times k} \times \mathbb{F}_2^{k \times q}$. For $M \in \mathbb{F}_2^{p \times q}$, define
$$q_M(A, B) = \sum_{i \in [p]} \sum_{r \in [k]} \sum_{j \in [q]} M_{ij} A_{ir} B_{rj}.$$
Its discrete polarization $B_M((A, B), (A', B')) = q_M(A + A', B + B') + q_M(A, B) + q_M(A', B') + q_M(0, 0)$ simplifies over $\mathbb{F}_2$ to
$$B_M((A, B), (A', B')) = \sum_{r \in [k]} \sum_{i \in [p]} (M B_{r, \cdot})_i A'_{ir} + \sum_{r \in [k]} \sum_{j \in [q]} (M^T A_{\cdot, r})_j B'_{rj}.$$
Defining the canonical nondegenerate pairing $\mathrm{eD} : E \xrightarrow{\sim} E^*$ via $\mathrm{eD}(U, V)(A', B') = \sum_{r, i} U_{ir} A'_{ir} + \sum_{r, j} V_{rj} B'_{rj}$ (`mmDualEquiv`), we obtain $B_M = \mathrm{eD} \circ \mathrm{mmPolarOp}(M)$ where
$$\mathrm{mmPolarOp}(M)(A, B) = \bigl((i, r) \mapsto (M B_{r, \cdot})_i,\; (r, j) \mapsto (M^T A_{\cdot, r})_j\bigr).$$
Its range decomposes as the direct product $(\mathrm{Fin}\,k \to \mathrm{range}(M)) \times (\mathrm{Fin}\,k \to \mathrm{range}(M^T))$, whose dimension is
$$\mathrm{quadRank}(q_M) = k \cdot \mathrm{rk}(M) + k \cdot \mathrm{rk}(M^T) = 2k \cdot \mathrm{rk}(M).$$
Simultaneously, $\ker(B_M) = \ker(\mathrm{mmPolarOp}(M)) = \{(A, B) : \forall r,\; M^T A_{\cdot, r} = 0 \wedge M B_{r, \cdot} = 0\} = \mathrm{mmBlockZero}(\mathrm{col}(M), \mathrm{row}(M))$, because $M^T u = 0 \iff u \perp \mathrm{col}(M)$ and $M v = 0 \iff v \perp \mathrm{row}(M)$. $\blacksquare$

---

### 2.2 Track 1B — Min-Rank Compression Theorem (`mm_minRank_compression_slackClosed`, `mc_f2mmRect_ge`, `mc_f2mm_ge_two_n2_sub_n`)

**Lemma A (Affine Pullback Monotonicity, `slackClosed_of_pullAff`).** For any $\mathbb{F}_2$-linear map $T : E' \to E$ and subspace $A \le \mathrm{F2Fun}(E)$ with $\mathrm{Aff}(E) \le A \le \mathrm{Quad}(E)$, let $A' := \mathrm{Aff}(E') \sqcup T^*(A)$. If $\mathrm{SlackClosed}_s(A')$, then $\mathrm{SlackClosed}_s(A)$.

*Proof.* By induction on $s$. For $s = 0$: if $A \le \mathrm{rk2Span}(A)$, then every $q \in A$ is a sum of rank-$\le 2$ quadratics $g_i \in A$; since pulling back along $T$ cannot increase alternating rank ($\mathrm{quadRank}(T^* g_i) \le \mathrm{quadRank}(g_i) \le 2$), $T^* q \in \mathrm{rk2Span}(A')$, contradicting $\mathrm{SlackClosed}_0(A')$. For $s + 1$: let $g_1 = u_1 v_1$ ($u_1, v_1 \in V^*(A) = \mathrm{rk2Span}(A)$) be an escape gate for $A$, and let $f \in \mathrm{Aff}(E)$ kill $g_1$ modulo $A$ on its zero locus? More precisely, in the inductive definition of `SlackClosed (s + 1) A`, given ANY $u, v \in V^*(A)$ we must produce $a \in E$ and an affine hyperplane $H$ (equivalently a coset $x_0 + K_1$) on which $uv$ is affine and `SlackClosed s` holds. Wait: our Lean definition of `SlackClosed s A` is *contravariant* in circuits: `SlackClosed (s + 1) A` means `¬ A ≤ rk2Span A` AND for every `g₁ = u₁ v₁` with `u₁, v₁ ∈ rk2Span A` there exists an affine restriction `T₁ : E₁ → E` killing `g₁` into `Aff(E₁)` while preserving `SlackClosed s (A|_{E₁})`. Pulling back `u₁, v₁ ∈ rk2Span(A)` along `T` gives `T* u₁, T* v₁ ∈ rk2Span(A')`, so `SlackClosed (s+1) A'` provides a restriction `T₁' : E₁' → E'` killing `(T* u₁)(T* v₁)` with `SlackClosed s (A'|_{E₁'})`; composing `T ∘ T₁' : E₁' → E` kills `u₁ v₁` with the exact same pulled-back ambient space! $\blacksquare$

**Lemma B (Kernel-Supremum Interlacing, `altRank_pullBilin_sup_ker`).** For any alternating bilinear form $B : E \to E^*$ and subspace $K \le E$, $\mathrm{altRank}(B|_K) = \mathrm{altRank}(B|_{K + \ker B})$.

*Proof.* Since $K \le K + \ker B$, $\mathrm{altRank}(B|_K) \le \mathrm{altRank}(B|_{K + \ker B})$. Conversely, every linear functional $B(x + z)|_{K + \ker B}$ ($x \in K, z \in \ker B$) vanishes identically on $\ker B$ and equals $B(x)$ on $K$, so restriction $K + \ker B \to K$ is injective on $\mathrm{range}(B|_{K + \ker B})$, giving $\mathrm{altRank}(B|_{K + \ker B}) \le \mathrm{altRank}(B|_K)$. $\blacksquare$

**Theorem 69.1 (Min-Rank Compression, `mm_minRank_compression_slackClosed`).** Fix $k \ge 2$. For all $s, p, q, t \in \mathbb{N}$ and every subspace $K \le \mathrm{MMInput}(p, k, q)$ of codimension $t = (pk + kq) - \dim K$:
$$s + t + 1 \;\le\; (k - 1) \cdot \min(p, q) \quad\Longrightarrow\quad \mathrm{SlackClosed}_s(\mathrm{mmRestrictedAmbient}\,K).$$

*Proof.* Lexicographic induction on $s$, then strong induction on $p + q$. Note $p \ge 1, q \ge 1$ from $1 \le (k - 1)\min(p, q)$.
- **Compressible Case:** Suppose $\exists X \le \mathbb{F}_2^p, Y \le \mathbb{F}_2^q$ with $\dim X + \dim Y \ge 1$ such that the joint codimension $c := (pk + kq) - \dim(K + \mathrm{mmBlockZero}(X, Y))$ satisfies $c \ge (k - 1)\max(\dim X, \dim Y)$.
  Write $p' := p - \dim X$, $q' := q - \dim Y$ (so $p' + q' < p + q$). By `exists_mmBlockZero_equiv`, there is an isomorphism $\Phi : \mathrm{MMInput}(p', k, q') \xrightarrow{\sim} \mathrm{mmBlockZero}(X, Y)$ such that for every $M' \in \mathbb{F}_2^{p' \times q'}$, $\Phi^*(q_{\tilde{M}}) = q_{M'}$ for a lifted matrix $\tilde{M} \in \mathbb{F}_2^{p \times q}$, hence $\Phi^*(\mathrm{mmAmbient}(p, k, q)) = \mathrm{mmAmbient}(p', k, q')$.
  Let $K' := \Phi^{-1}(K \cap \mathrm{mmBlockZero}(X, Y)) \le \mathrm{MMInput}(p', k, q')$. Its codimension inside $\mathrm{MMInput}(p', k, q')$ is:
  $$t' = \dim\mathrm{mmBlockZero}(X, Y) - \dim(K \cap \mathrm{mmBlockZero}(X, Y)) = \dim(K + \mathrm{mmBlockZero}(X, Y)) - \dim K = t - c.$$
  Therefore:
  $$s + t' + 1 = s + t + 1 - c \le (k - 1)\min(p, q) - (k - 1)\max(\dim X, \dim Y) \le (k - 1)\min(p', q').$$
  By the inner induction hypothesis on $(p', q')$, $\mathrm{SlackClosed}_s(\mathrm{mmRestrictedAmbient}\,K')$ holds. Applying Lemma A to the inclusion $K' \hookrightarrow K$ yields $\mathrm{SlackClosed}_s(\mathrm{mmRestrictedAmbient}\,K)$!
- **Compressed Case:** For EVERY $(X, Y)$ with $\dim X + \dim Y \ge 1$, $\mathrm{codim}(K + \mathrm{mmBlockZero}(X, Y)) \le (k - 1)\max(\dim X, \dim Y) - 1$.
  Take ANY nonzero $M \in \mathbb{F}_2^{p \times q}$ with $r := \mathrm{rk}(M) \ge 1$. Applying the non-compressibility bound to $X = \mathrm{col}(M), Y = \mathrm{row}(M)$ ($\dim X = \dim Y = r$) and recalling $\ker(B_M) = \mathrm{mmBlockZero}(X, Y)$:
  $$c_M := \mathrm{codim}(K + \ker(B_M)) \le (k - 1)r - 1.$$
  By Lemma B and alternating-rank interlacing on $K + \ker(B_M)$:
  $$\mathrm{quadRank}(q_M|_K) = \mathrm{altRank}(B_M|_{K + \ker(B_M)}) \ge 2kr - 2 c_M \ge 2kr - 2((k - 1)r - 1) = 2r + 2 \ge 4 > 2.$$
  Therefore NO nonzero $M$ produces a rank-$\le 2$ quadratic on $K$, so $\mathrm{rk2Span}(A(K)) = \mathrm{Aff}(K) \subsetneq A(K)$ (since $p, q \ge 1 \implies M = E_{00} \ne 0$ has $\mathrm{quadRank}(q_{E_{00}}|_K) \ge 4 > 0$).
  - If $s = 0$, this directly proves $\mathrm{SlackClosed}_0(A(K))$.
  - If $s = s' + 1$, every escape gate $g = u v$ with $u, v \in \mathrm{rk2Span}(A(K)) = \mathrm{Aff}(K)$ is a product of two **affine** functions on $K$! Setting $u(x) = u(0)$ defines a hyperplane $K_1 \le K$ of codimension $t_1 \le t + 1$ on which $u$ is constant (so $g = uv$ is affine!) and $s' + t_1 + 1 \le s + t + 1 \le (k - 1)\min(p, q)$. By the outer induction hypothesis on $s'$, $\mathrm{SlackClosed}_{s'}(A(K_1))$ holds, completing the step! $\blacksquare$

**Corollary (`mc_f2mmRect_ge` & `mc_f2mm_ge_two_n2_sub_n`).** Taking $K = \top$ ($t = 0$) and $s = (k - 1)\min(p, q) - 1$ gives $\mathrm{MC}(\mathrm{F2MM}_{p,k,q}) \ge r_1 + s + 1 = pq + (k - 1)\min(p, q)$. Setting $p = k = q = n$ ($n \ge 2$, and $n = 1$ trivially has $\mathrm{MC}(\mathrm{F2MM}_1) \ge 1 = 2(1)^2 - 1$) yields **$\mathrm{MC}(\mathrm{F2MM}_n) \ge 2n^2 - n$ for all $n \ge 1$**. $\blacksquare$

---

### 2.3 Track 2 — Binary Matrix-Rank Counting, Direct Average-Weight vs. Plotkin Floors, Random-Code Ceiling, & Exact $\mathrm{MC}_{\deg \le 2}(\mathrm{F2MM}_2) = 7$

1. **Product Bound (`four_mul_prod_pow_two_sub_pow_ge` & `card_matrix_rank_le`):**
   By induction on $r \ge 1$, $(2^r + 2) 2^{r(r-1)/2} \le 4 \prod_{j=0}^{r-1} (2^{j+1} - 1)$, whence $2^{r^2} \le 4 \prod_{i=0}^{r-1} (2^r - 2^i) = 4 |\mathrm{GL}_r(\mathbb{F}_2)|$.
   Counting pairs $(f, C) \in \mathrm{Inj}(\mathbb{F}_2^r, \mathbb{F}_2^n) \times \mathbb{F}_2^{r \times n}$ mapping to $M = f \cdot C$ ($\mathrm{rk}(M) \le r$): every $M$ with $\mathrm{rk}(M) \le r$ extends its column space to an $r$-dimensional subspace $W \le \mathbb{F}_2^n$, yielding at least $|\mathrm{GL}_r(\mathbb{F}_2)|$ distinct factorizations $(f \circ g, g^{-1} C)$. Hence:
   $$|\{M : \mathrm{rk}(M) \le r\}| \cdot |\mathrm{GL}_r(\mathbb{F}_2)| \;\le\; \prod_{i=0}^{r-1}(2^n - 2^i) \cdot 2^{rn} \;\le\; 2^{2nr} \implies |\{M : \mathrm{rk}(M) \le r\}| \;\le\; 4 \cdot 2^{2nr - r^2}.$$
2. **Direct Average-Weight Floor (`deg2_mc_f2mm_avg_weight_floor`):**
   Using $2d \le (2^d - 1) + \mathbf{1}_{d \ge 1}$ for $d = n - \mathrm{rk}(M)$, double-counting $\sum_M (2^{n - \mathrm{rk}(M)} - 1) = \sum_{v \ne 0} |\{M : Mv = 0\}| = (2^n - 1) 2^{n^2 - n}$, and $|\{\text{singular } M\}| = 2^{n^2} - |\mathrm{GL}_n(\mathbb{F}_2)| \le \frac{3}{4} 2^{n^2}$:
   $$8 \sum_M (n - \mathrm{rk}(M)) + 4 \cdot 2^{n^2 - n} \;\le\; 7 \cdot 2^{n^2} \implies 8n \sum_M \mathrm{rk}(M) \;\ge\; (8n^2 - 7n) 2^{n^2} + 4n \cdot 2^{n^2 - n}.$$
   Since $2 \sum_M n\,\mathrm{rk}(M) \le 2 \sum_M \mathrm{wt}(\varphi M) \le m \cdot 2^{n^2}$, we obtain strict inequality $(8n^2 - 7n) 2^{n^2} < 4m \cdot 2^{n^2}$, hence **$8n^2 - 7n + 1 \le 4m$**.
3. **Subcode Plotkin Floor (`deg2_mc_f2mm_plotkin_floor`, `deg2_mc_f2mm_plotkin_sqrt_log`):**
   Avoiding the $< 4 \cdot 2^{2nr - r^2} = 2^{2nr - r^2 + 2}$ nonzero matrices of rank $\le r$ via `exists_high_distance_subcode` yields a linear subcode $C_0$ of dimension $k = n^2 - (2nr - r^2 + 2)$ and minimum distance $\ge (r+1)n$. Applying `linear_code_plotkin_bound` with $r = n - (\lfloor \sqrt{\lceil\log_2(4n^2)\rceil + 3} \rfloor + 1)$ ensures $2(r+1)n < 2^k$, yielding $2(r+1)n \le m$, i.e. $2n^2 \le m + 2n(\lfloor \sqrt{\lceil\log_2(4n^2)\rceil + 3} \rfloor + 1)$.
4. **Exact $\mathrm{MC}_{\deg \le 2}(\mathrm{F2MM}_2) = 7$ (`mc_f2mm2_le_7`, `f2mm2_no_three_rk2_span_two_rank1`, `mc_f2mm2_deg2_ge_7`):**
   As proved in Sketch 69 Section 2.3: padding any $\le 6$-gate `deg ≤ 2` circuit to a $[6,4]$ code with $A_1 = 0$ partitions $\mathrm{Fin}\,6$ by a 2-element basis $(h_1, h_2)$ of $C^\perp$ into $S_{10} \sqcup S_{01} \sqcup S_{11}$. Partition $(2,2,2)$ produces $3 + 8 = 11 > 9 = |\{\mathrm{rk}=1\text{ in }\mathbb{F}_2^{2 \times 2}\}|$ weight-$\le 3$ codewords; any other partition has a bucket of size $\ge 3$, giving $B_{M_1} = G_0 + G_1$ and $B_{M_2} = G_1 + G_2$ with $\mathrm{rk}(M_1) = \mathrm{rk}(M_2) = \mathrm{rk}(M_1 + M_2) = 1$ and $\mathrm{rk}(G_i) \le 2$. Then $\mathrm{range}(G_1) \le \mathrm{range}(B_{M_1}) \cap \mathrm{range}(B_{M_2})$; since $M_1 \ne M_2$ over $\mathbb{F}_2$, either $\mathrm{col}(M_1) \cap \mathrm{col}(M_2) = \{0\}$ (so $G_1(\cdot, (A, 0)) = 0$) or $\mathrm{row}(M_1) \cap \mathrm{row}(M_2) = \{0\}$ (so $G_1(\cdot, (0, B)) = 0$). In the first case, restricting $G_0 = B_{M_1} + G_1$ via $\mathrm{res}_A$ has image dimension $\ge \dim\mathrm{range}(\mathrm{res}_A \circ B_{M_1} \circ \mathrm{inr}) = 2$ and $\ker(\mathrm{res}_A) \cap \mathrm{range}(G_0)$ contains $\mathrm{range}(G_0 \circ \mathrm{inl})$ which projects via $\mathrm{res}_B$ onto $\mathrm{range}(\mathrm{res}_B \circ B_{M_1} \circ \mathrm{inl})$ of dimension $2$, giving $\mathrm{rk}(G_0) \ge 2 + 2 = 4 > 2$ (and symmetrically in the second case). $\blacksquare$

---

### 2.4 Track 3 — Gabidulin MRD over $\mathbb{F}_2$, Codim-$t$ Kernel Floor, & Layer Peeling

1. **Gabidulin MRD & Flanders over $\mathbb{F}_2$ (`gabidulin_mrd_matrix_code`, `matrix_rank_le_subspace_finrank_le`):**
   Over $K = \mathrm{GaloisField}\,2\,n$ ($\mathrm{CharP}\,K\,2$, $\dim_{\mathbb{F}_2} K = n$), for $d = n - r \ge 1$ the $\mathbb{F}_2$-linear maps $L_c(x) = \sum_{i=0}^{d-1} c_i x^{2^i}$ ($c \in K^d$) satisfy $L_c(x + y) = L_c(x) + L_c(y)$ by `add_pow_char_pow`. For $c \ne 0$, the associated polynomial $P(X) = \sum_{i=0}^{d-1} c_i X^{2^i} \in K[X]$ is nonzero (its coefficient of $X^{2^{i_0}}$ is $c_{i_0} \ne 0$ by injectivity of $i \mapsto 2^i$) and has degree $\le 2^{d-1}$. Hence $|\ker(L_c)| \le |P.\mathrm{roots}.\mathrm{toFinset}| \le \deg P \le 2^{d-1}$, giving $\dim\ker(L_c) \le d - 1$ and $\mathrm{rk}(L_c) = n - \dim\ker(L_c) \ge r + 1$. Thus $W_{\mathrm{Gab}}$ has dimension $n(n - r)$ and meets any rank-$\le r$ subspace $V$ trivially, proving $\dim V \le n^2 - n(n - r) = nr$.
2. **Codim-$t$ Kernel Floor (`f2mm_codim_t_kernel_le`):**
   Every $M \in \ker(\rho_K)$ has $\mathrm{quadRank}(q_M|_K) = 0$; interlacing gives $2n\,\mathrm{rk}(M) \le 2t \implies \mathrm{rk}(M) \le \lfloor t/n \rfloor$, so `matrix_rank_le_subspace_finrank_le` immediately yields $\dim\ker(\rho_K) \le n\lfloor t/n \rfloor \le t$.
3. **Restricted-Layer Coding Step (`f2mm_restricted_layer_avg_weight_floor`) & Quadratic Recurrence (`f2mm_layer_quad_step`):**
   On a codim-$t$ subspace $V$ killing depth-$\le j$ wires, let $m_{\mathrm{cur}} = \mathrm{layerCount}(j+1)$, $m_{\mathrm{hi}} = \mathrm{gtLayerCount}(j+1)$, $S_j = \mathrm{leLayerCount}(j)$. Extracting a matrix subspace $M_0$ of dimension $\ge n^2 - m_{\mathrm{hi}}$ and a linear map $\varphi : \mathbb{F}_2^{n \times n} \to \mathbb{F}_2^{m_{\mathrm{cur}}}$ with $n\,\mathrm{rk}(M) \le \mathrm{wt}(\varphi M) + t$ on $M_0$, whenever $m_{\mathrm{hi}} + L \le (n - r)^2$ ($L = \lceil\log_2(4n)\rceil$, $r < n$) we have $|\mathrm{Low}| \cdot (r + 1) \le 4n \cdot 2^{2nr - r^2} \le 2^{(2nr - r^2) + L} \le 2^{\dim M_0} = |M_0|$. Hence:
   $$|M_0| \cdot nr \le (|M_0| - |\mathrm{Low}|) \cdot n(r + 1) \le \sum_{M \in M_0} (\mathrm{wt}(\varphi M) + t) \le \frac{m_{\mathrm{cur}} + 2t}{2}|M_0| \implies 2nr \le m_{\mathrm{cur}} + 2t.$$
   Taking $u = \lfloor \sqrt{m_{\mathrm{hi}} + L} \rfloor$ and $r = n - (u + 1)$ (when $u < n$) gives both:
   $$(n - u)^2 \le S_j + (m - n^2) + 2n + L \qquad\text{and}\qquad S_{j+1} \le 2n(n - u) + (m - n^2) + L.$$
   With $\Delta = (m - n^2) + 2n + L$ (assuming $\Delta < n^2$, else the master inequality is trivial), $(S_{j+1} + \Delta)^2 \le 2(2n(n - u))^2 + 2(2\Delta)^2 \le 16 n^2 (S_j + \Delta)$, solving inductively across $j = 0, \dots, d$ to $(S_d + \Delta)^{2^d} \le (16 n^2)^{2^d - 1} \Delta$. Since $S_d = m \ge n^2$, canceling $(n^2)^{2^d - 1}$ gives **$n^2 \le 16^{2^d - 1} \Delta$**.
4. **Direct Depth-2 Cauchy–Schwarz Optimization (`f2mm_multDepth2_linear_floor`):**
   At $d \le 2$, Layer 1 gives $(n - u)^2 \le (m - n^2) + 2n + L$ and $S_1 + u^2 \le m + L$, while Layer 2 has $m_{\mathrm{hi},2} = 0$, giving $2n(n - s_L) \le m + S_1$ ($s_L = \lfloor\sqrt{L}\rfloor + 1$), hence $u^2 \le 2(m - n^2) + 2n s_L + L$. Applying the exact integer identity $41(24a^2 + 17b^2) - 408(a + b)^2 = (24a - 17b)^2 \ge 0$ to $(a, b) = (n - u, u)$ and dividing by $2$ yields **$1393 n^2 \le 1189 m + 41(24n + 17n s_L + 21 L)$**. $\blacksquare$

---

## 3. Exact Telemetry Tables (from `results.json`)

### 3.1 Gabidulin MRD Matrix Codes Verified over $\mathrm{GF}(2^n)$ (`exp1`)

| $n$ | $r$ | $\mathrm{GF}(2^n)$ Poly Mask | $\dim W_{\mathrm{Gab}} = n(n-r)$ | Basis Rank | Max $\mathrm{rk} \le r$ Subspace $\dim = nr$ | Min Nonzero Rank | Nonzero Codewords Checked |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | 0 | `0b111` (7) | 4 | 4 | 0 | 1 | 15 |
| 2 | 1 | `0b111` (7) | 2 | 2 | 2 | 2 | 3 |
| 3 | 0 | `0b1011` (11) | 9 | 9 | 0 | 1 | 511 |
| 3 | 1 | `0b1011` (11) | 6 | 6 | 3 | 2 | 63 |
| 3 | 2 | `0b1011` (11) | 3 | 3 | 6 | 3 | 7 |
| 4 | 1 | `0b10011` (19) | 12 | 12 | 4 | 2 | 4,095 |
| 4 | 2 | `0b10011` (19) | 8 | 8 | 8 | 3 | 255 |
| 4 | 3 | `0b10011` (19) | 4 | 4 | 12 | 4 | 15 |
| 5 | 3 | `0b100101` (37) | 10 | 10 | 15 | 4 | 1,023 |
| 5 | 4 | `0b100101` (37) | 5 | 5 | 20 | 5 | 31 |
| 6 | 4 | `0b1000011` (67) | 12 | 12 | 24 | 5 | 4,095 |
| 6 | 5 | `0b1000011` (67) | 6 | 6 | 30 | 6 | 63 |

### 3.2 Exact Binary Matrix Rank Spectra (`n = 2..5`) & Bound Comparison (`n = 2..100`)

| $n$ | $2n^2$ Ceiling | Track 1A Baseline $n^2+n-1$ | **Track 1B Unrestricted $2n^2 - n$** | Track 2A `deg ≤ 2` AvgWt Thm $\lceil(8n^2-7n+1)/4\rceil$ | Track 2B `deg ≤ 2` Plotkin Analytic LB | Opt $r$ | $|\mathrm{GL}_n(\mathbb{F}_2)|$ ($4|\mathrm{GL}_n| \ge 2^{n^2}$) |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | 8 | 5 | **6** *(exact `deg ≤ 2`: **7**)* | 5 *(exact spectrum: 6)* | 3 *(exact: 4)* | 0 | 6 (`24 ≥ 16`) |
| 3 | 18 | 11 | **15** | 13 *(exact: 14)* | 9 *(exact: 11)* | 1 | 168 (`672 ≥ 512`) |
| 4 | 32 | 19 | **28** | 26 | 18 *(exact: 21)* | 2 | 20,160 (`80,640 ≥ 65,536`) |
| 5 | 50 | 29 | **45** | 42 | 30 *(exact: 35)* | 2 | 9,999,360 |
| 6 | 72 | 41 | **66** | 62 | 48 | 3 | 20,158,709,760 |
| 8 | 128 | 71 | **120** | 115 | 96 | 5 | 5,348,063,769,211,699,200 |
| 10 | 200 | 109 | **190** | 183 | 159 | 7 | — |
| 15 | 450 | 239 | **435** | 424 | 387 | 12 | — |
| 20 | 800 | 419 | **780** | 766 | 715 | 17 | — |
| 50 | 5,000 | 2,549 | **4,950** | 4,913 | 4,763 | 47 | — |
| 100 | 20,000 | 10,099 | **19,900** | 19,826 | 19,447 | 97 | — |

Exact binary matrix rank counts $|\{M \in \mathbb{F}_2^{n \times n} : \mathrm{rk}(M) = r\}|$ (`n = 2..5`):
- $n=2$: `[1, 9, 6]` ($\sum \mathrm{rk} = 21$).
- $n=3$: `[1, 49, 294, 168]` ($\sum \mathrm{rk} = 1,141$).
- $n=4$: `[1, 225, 7350, 37800, 20160]` ($\sum \mathrm{rk} = 208,965$).
- $n=5$: `[1, 961, 144150, 4036200, 19373760, 9999360]` ($\sum \mathrm{rk} = 139,889,701$).

### 3.3 Random-Code Weight-Spectrum Feasibility (`α = 2` Exact Ceiling)

| Rate Parameter $\alpha = m / n^2$ | Random $[\alpha n^2, n^2]$ Code Feasible? | Max Excess $\max_\delta \bigl(H_2(\delta) - 1 + \tfrac{1}{\alpha} - \tfrac{2\rho - \rho^2}{\alpha}\bigr)$ (millibits) | Worst $\delta$ |
|---:|:---:|---:|---:|
| $1.90$ (`19/10`) | **False** | $+3.840243$ | $0.4500$ |
| $1.99$ (`199/100`) | **False** | $+0.040476$ | $0.4945$ |
| **$2.00$ (`2/1`)** | **True (exact tangent!)** | **$0.000000$** | **$0.5000$** |
| $2.01$ (`201/100`) | **True** | $0.000000$ | $0.5000$ |
| $2.10$ (`21/10`) | **True** | $0.000000$ | $0.5000$ |
| $2.50$ (`5/2`) | **True** | $0.000000$ | $0.5000$ |

### 3.4 Winograd Non-Bilinear `deg ≤ 2` Rectangular Upper Bound vs. Min-Rank Compression (`F2MM_{n,2,n}`)

| Shape $(n, 2, n)$ | Bilinear Tensor Rank LB | Winograd Non-Bilinear `deg ≤ 2` Upper Bound ($n^2 + 2n$) | Track 1B Unrestricted Min-Rank Compression LB ($n^2 + n$) | Trials Verified |
|---:|---:|---:|---:|---:|
| $(2, 2, 2)$ | $7$ | $8$ | $6$ | 256 (exhaustive) |
| $(3, 2, 3)$ | $\ge 14$ | $15$ | $12$ | 64 |
| $(4, 2, 4)$ | $\ge 24$ | $24$ | $20$ | 64 |

### 3.5 Concrete Small-$n$ Audits (`F2MM_2` Exhaustive & `F2MM_3` Structured)

#### `F2MM_2` Exhaustive Audit
- **Kronecker polar rank law:** Verified on all `16/16` binary $2 \times 2$ matrices.
- **Strassen 7-`AND` circuit:** `mc_size = 7`, `mult_depth = 1`, `is_deg2 = true`, verified on all `256/256` Boolean inputs.
- **Codim-1 hyperplanes (`255/255`):** `max dim_ker = 0`, `max dim_rk2Span = 2 < 4` (histogram: `dim 0: 156`, `dim 1: 81`, `dim 2: 18`), confirming `SlackClosed 1` (giving `MC(F2MM_2) ≥ 6`).
- **Codim-2 subspaces (`10,795/10,795`):** `42/10,795` subspaces achieve full `dim_rk2Span = 4` (explicit witness: `K⊥ = span{A00, A10}` = masks `[1, 4]`), proving pure subspace-restriction `SlackClosed` hits its **sharp ceiling** at `t = 2 = n² - n`.
- **Exhaustive `[6, 4]` binary linear code audit (`651` total, `121` with `A₁ = 0`):**

| Dual-Column Partition of $\mathrm{Fin}\,6$ | # Codes | $A_2$ | $A_3$ | $A_2 + A_3$ | Elimination Mechanism |
|---|---:|---:|---:|---:|---|
| `5+1+0` | 6 | 10 | 0 | 10 (`> 9`) | Both $A_2 + A_3 > 9$ AND bucket $\ge 3$ |
| `4+2+0` | 15 | 7 | 0 | 7 (`≤ 9`) | Bucket $\ge 3 \implies$ `f2mm2_no_three_rk2_span_two_rank1` (`0` hits) |
| `4+1+1` | 15 | 6 | 4 | 10 (`> 9`) | Both $A_2 + A_3 > 9$ AND bucket $\ge 3$ |
| `3+3+0` | 10 | 6 | 0 | 6 (`≤ 9`) | Bucket $\ge 3 \implies$ `f2mm2_no_three_rk2_span_two_rank1` (`0` hits) |
| `3+2+1` | 60 | 4 | 6 | 10 (`> 9`) | Both $A_2 + A_3 > 9$ AND bucket $\ge 3$ |
| `2+2+2` | 15 | 3 | 8 | **11 (`> 9`)** | $A_2 + A_3 = 11 > 9 = |\{\mathrm{rk}=1\}|$ |

#### `F2MM_3` Structured Slice Audit (`512/512` Kronecker Verified, Unrestricted LB = `15`)

| Slice Name | Codim $t$ | $\dim\ker(\rho_K)$ | Gabidulin UB $3\lfloor t/3\rfloor$ | $\dim\mathrm{rk2Span}$ (`/9`) | Full `rk2Span`? |
|---|---:|---:|---:|---:|:---:|
| `t=0_full` | 0 | 0 | 0 | 0 | False |
| `t=1_A00` | 1 | 0 | 0 | 0 | False |
| `t=2_row0_partial` | 2 | 0 | 0 | 3 | False |
| `t=3_row0_zero` | 3 | **3** | **3** | 3 | False |
| `t=3_col0_zero` | 3 | 0 | 3 | 0 | False |
| `t=4_two_rows_partial` | 4 | 0 | 3 | 6 | False |
| `t=4_diag_coupling` | 4 | 0 | 3 | 3 | False |
| `t=5_almost_full_rk2` | 5 | 0 | 3 | 6 | False |
| `t=6_cols01_zero_sharp` | 6 | 0 | 6 | **9** | **True** |
| `t=6_rows01_zero` | 6 | **6** | **6** | 6 | False |

### 3.6 Constant-Depth Layer-Peeling Table (`Track 3C` vs. `Track 1B`)

| Depth $d$ | Track 3C Master `1 + 1/16^(2^d - 1)` | Track 3C Direct Cauchy–Schwarz | Track 1B Unrestricted Min-Rank Compression |
|---:|---|---|---|
| 1 | `1 + 1/16` (`1.0625 n²`) | `2 n² - (7/4) n` (`deg ≤ 2` Track 2A) | **`2 n² - n`** |
| 2 | `1 + 1/4096` | **`1393/1189 n² ≈ 1.17157 n²`** (`≈ 4 - 2√2`) | **`2 n² - n`** |
| 3 | `1 + 1/268435456` | — | **`2 n² - n`** |
| 4 | `1 + 1/1152921504606846976` | — | **`2 n² - n`** |

---

## 4. Verbatim Kernel Verification & Exact Witness Logs

### 4.1 Lean 4 Clean Build (`0` errors, `0` warnings)
```text
$ LEAN_NUM_THREADS=2 taskset -c 0-3 lake build RhoFloor.MatrixMulMCFloor
Build completed successfully (6375 jobs).
```

### 4.2 Lean 4 Axiom & Banned-Token Audit (`lake exe axioms`)
```text
$ LEAN_NUM_THREADS=2 taskset -c 0-3 lake exe axioms RhoFloor.MatrixMulMCFloor
RhoFloor.MatrixMulMCFloor: 503 decls checked, bad=0
TOTAL: 1 modules, 503 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
```

### 4.3 Verbatim `#print axioms` on All 22 Headline Theorems
```text
'RhoFloor.MatrixMulMCFloor.mmQuad_quadRank_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.MatrixMulMCFloor.mm_minRank_compression_slackClosed' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.MatrixMulMCFloor.mc_f2mmRect_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.MatrixMulMCFloor.mc_f2mm_ge_two_n2_sub_n' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.MatrixMulMCFloor.mc_f2mm_ge_n2_add_n_sub_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.MatrixMulMCFloor.mc_f2mm2_ge_6' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.MatrixMulMCFloor.mc_f2mm3_ge_15' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.MatrixMulMCFloor.mc_f2mm4_ge_28' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.MatrixMulMCFloor.card_matrix_rank_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.MatrixMulMCFloor.deg2_mc_f2mm_avg_weight_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.MatrixMulMCFloor.deg2_mc_f2mm_plotkin_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.MatrixMulMCFloor.deg2_mc_f2mm_plotkin_sqrt_log' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.MatrixMulMCFloor.mc_f2mm2_le_7' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.MatrixMulMCFloor.mc_f2mm2_deg2_ge_7' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.MatrixMulMCFloor.gabidulin_mrd_matrix_code' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.MatrixMulMCFloor.matrix_rank_le_subspace_finrank_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.MatrixMulMCFloor.matrix_rank_le_subspace_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.MatrixMulMCFloor.f2mm_codim_t_kernel_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.MatrixMulMCFloor.f2mm_master_size_multDepth_ineq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.MatrixMulMCFloor.f2mm_const_multDepth_linear_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.MatrixMulMCFloor.f2mm_multDepth2_linear_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.MatrixMulMCFloor.f2mm_size_multDepth_loglog_tradeoff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 4.4 Pure-Stdlib Zero-Float Python Witness Verifier (`6/6 PASS`)
```text
$ PYTHONDONTWRITEBYTECODE=1 python3 sketches/colab-f2-matrix-mul-mc/verify_exact_witnesses.py
CHECK 1 PASS: Strassen 7-AND F2MM_2 circuit verified exhaustively on all 256 inputs.
CHECK 2 PASS: Exact binary matrix rank / GL_n bounds and Plotkin/AvgWt/Compression comparisons verified.
CHECK 3 PASS: 12 Gabidulin MRD matrix codes verified over GF(2^n).
CHECK 4 PASS: F2MM_2 Kronecker law, codim-2 sharpness witness, and exact MC_{deg<=2}(F2MM_2)=7 verified.
CHECK 5 PASS: F2MM_3 Kronecker law, Gabidulin kernel bounds, and sharp codim-6 threshold verified.
CHECK 6 PASS: Winograd non-bilinear deg<=2 upper bound vs Min-Rank Compression verified.
ALL 6/6 EXACT ZERO-FLOAT WITNESS CHECKS PASSED!
```
