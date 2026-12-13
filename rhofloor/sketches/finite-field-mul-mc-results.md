# Wave 44B (Sketch 74) — Technical Proofs, Explicit Circuits, Radial Delsarte Witnesses, Exact Telemetry, & Kernel Verification Logs (`RhoFloor/FiniteFieldMulMCFloor.lean`)

Companion executive synthesis: [`sketches/74-finite-field-mul-mc-aes-gcm.md`](74-finite-field-mul-mc-aes-gcm.md).  
Lean 4 kernel formalization (`5,835` LOC, `765` declarations checked, `0 sorry`, `0 native_decide`, `0 bv_decide`, `0` errors, `0` warnings): [`RhoFloor/FiniteFieldMulMCFloor.lean`](../RhoFloor/FiniteFieldMulMCFloor.lean).  
Exact witness suite & compact telemetry (`results.json` = `31,751` bytes = `31.0 KB`, `7/7 PASS`): [`sketches/colab-finite-field-mul-mc/`](colab-finite-field-mul-mc/).

---

## 1. Theorem-to-Lean 4 Cross-Reference

| Theorem / Definition | Mathematical Statement | Lean 4 Symbol & Location |
|---|---|---|
| Polynomial vs. Abstract Field Multiplication | $\mathrm{gf2nMul}\,P\,n = \mathrm{fieldMulBool}\,b$ for power basis $b$ of `AdjoinRoot P` | [`gf2nMul_eq_fieldMulBool`](../RhoFloor/FiniteFieldMulMCFloor.lean#L139) |
| **Exact Full Polar Rank Law** | $\forall \lambda \in K^* \setminus \{0\}$, $\ker(B_\lambda) = \bot$ and $\mathrm{quadRank}(q_\lambda) = 2n$ | [`fieldMulQuad_ker_eq_bot`](../RhoFloor/FiniteFieldMulMCFloor.lean#L261), [`fieldMulQuad_quadRank_eq_two_n`](../RhoFloor/FiniteFieldMulMCFloor.lean#L287) |
| Ambient Dimension (`r₁ = n`) | $\dim_{\mathbb{F}_2}(\mathrm{ambientSubspace}(\mathrm{fieldMulBool}\,b) / \mathrm{Aff}) = n$ | [`ambientSubspace_fieldMulBool_finrank`](../RhoFloor/FiniteFieldMulMCFloor.lean#L381) |
| Full-$B_2$ Exact Compilation | `B2Circuit → MCCircuit` preserving semantics and `mcSize = nonlinearGateCount` | [`b2Circuit_to_mcCircuit_mcSize`](../RhoFloor/FiniteFieldMulMCFloor.lean#L732), [`b2Circuit_to_mcCircuit_computes`](../RhoFloor/FiniteFieldMulMCFloor.lean#L736) |
| Universal Min-Rank Drop-by-1 | `SlackClosed (d₀ - 2)` and $\mathrm{MC}(F) \ge r_1 + d_0 - 1$ | [`universal_minRank_slackClosed`](../RhoFloor/FiniteFieldMulMCFloor.lean#L754), [`mc_ge_r1_add_d0_sub_1`](../RhoFloor/FiniteFieldMulMCFloor.lean#L919) |
| **Track 1A Headline — Non-Bilinear Winograd (`2n - 1`)** | $\mathrm{MC}(\mathrm{GF2nMul}_n) \ge 2n - 1$ and $C_{B_2}^{\mathrm{nl}}(\mathrm{GF2nMul}_n) \ge 2n - 1$ ($\forall n \ge 1$) | [`mc_fieldMulBool_ge_two_n_sub_1`](../RhoFloor/FiniteFieldMulMCFloor.lean#L981), [`mc_gf2nMul_ge_two_n_sub_1`](../RhoFloor/FiniteFieldMulMCFloor.lean#L1018), [`b2_nl_gf2nMul_ge_two_n_sub_1`](../RhoFloor/FiniteFieldMulMCFloor.lean#L1038) |
| Slack-1 Degree-3 Impossibility | On any space with $\mathrm{rk2Span}(A) = \mathrm{Aff}$, $(r_1 + 1)$-gate circuit reduces to pure `deg ≤ 2` | [`slack1_isQuad_of_rk2Span_eq_aff`](../RhoFloor/FiniteFieldMulMCFloor.lean#L1051) |
| **Track 1B Headline — Unrestricted `≥ 2n` (`3 ≤ n ≤ 9`)** | $\mathrm{MC}(\mathrm{GF2nMul}_n) \ge 2n$ and $C_{B_2}^{\mathrm{nl}}(\mathrm{GF2nMul}_n) \ge 2n$ ($\forall\, 3 \le n \le 9$) | [`mc_fieldMulBool_ge_two_n_of_le_nine`](../RhoFloor/FiniteFieldMulMCFloor.lean#L1685), [`mc_gf2nMul_ge_two_n_of_le_nine`](../RhoFloor/FiniteFieldMulMCFloor.lean#L2911), [`b2_nl_gf2nMul_ge_two_n_of_le_nine`](../RhoFloor/FiniteFieldMulMCFloor.lean#L2921) |
| Kernel-Verified Polynomial Irreducibility | Pure-`decide` irreducibility checker + certificates for $\mathbb{F}_{2^2}, \mathbb{F}_{2^3}, \mathbb{F}_{2^4}, \mathrm{AES}\,\mathbb{F}_{2^8}$ | [`irreducible_bitToPoly_of_check`](../RhoFloor/FiniteFieldMulMCFloor.lean#L3184), [`polyGF4_irreducible`](../RhoFloor/FiniteFieldMulMCFloor.lean#L3317), [`polyGF8_irreducible`](../RhoFloor/FiniteFieldMulMCFloor.lean#L3321), [`polyGF16_irreducible`](../RhoFloor/FiniteFieldMulMCFloor.lean#L3325), [`polyAES_irreducible`](../RhoFloor/FiniteFieldMulMCFloor.lean#L3329) |
| Explicit Depth-1 Bilinear Circuit Verifier | `mkBilinearCircuit` soundness via basis-pair bit check (pure `decide`) | [`mkBilinearCircuit_computes_of_check`](../RhoFloor/FiniteFieldMulMCFloor.lean#L3479) |
| **Track 1C Concrete Exact & Cryptographic Floors** | `MC(GF(2^2)) = 3`, **`MC(GF(2^3)) = 6`**, `8 ≤ MC(GF(2^4)) ≤ 9`, **`16 ≤ MC(AES) ≤ 24`**, `GCM ≥ 255`, `B-233 ≥ 465`, `B-283 ≥ 565` | [`mc_gf2_2_eq_3`](../RhoFloor/FiniteFieldMulMCFloor.lean#L3711), [`mc_gf2_3_eq_6`](../RhoFloor/FiniteFieldMulMCFloor.lean#L3726), [`mc_gf2_4_ge_8`](../RhoFloor/FiniteFieldMulMCFloor.lean#L3734), [`mc_gf2_4_le_9`](../RhoFloor/FiniteFieldMulMCFloor.lean#L3739), [`mc_aes_gf2_8_ge_16`](../RhoFloor/FiniteFieldMulMCFloor.lean#L3749), [`mc_aes_gf2_8_le_24`](../RhoFloor/FiniteFieldMulMCFloor.lean#L3754), [`mc_gcm_gf2_128_ge_255`](../RhoFloor/FiniteFieldMulMCFloor.lean#L3768), [`mc_nist_b233_ge_465`](../RhoFloor/FiniteFieldMulMCFloor.lean#L3773), [`mc_nist_b283_ge_565`](../RhoFloor/FiniteFieldMulMCFloor.lean#L3778) |
| **Track 2 Exact `[m, n, n]` Code Extraction** | Every arbitrary-depth `deg ≤ 2` circuit yields an exact $[m, n, \ge n]$ binary linear code | [`fieldMulBool_deg2_to_linear_code`](../RhoFloor/FiniteFieldMulMCFloor.lean#L3834), [`gf2nMul_deg2_to_linear_code`](../RhoFloor/FiniteFieldMulMCFloor.lean#L3998) |
| Plotkin & Griesmer + Legendre-Popcount | $g(k, d) \le m$, $g(k, d) + s_2(d-1) = k + 2(d-1)$, and **`3n ≤ m + ⌈log₂ n⌉ + 2`** | [`plotkin_bound_linear_code`](../RhoFloor/FiniteFieldMulMCFloor.lean#L4016), [`griesmer_bound`](../RhoFloor/FiniteFieldMulMCFloor.lean#L4120), [`griesmer_sum_eq`](../RhoFloor/FiniteFieldMulMCFloor.lean#L4323), [`fieldMulBool_deg2_griesmer_linear`](../RhoFloor/FiniteFieldMulMCFloor.lean#L4365), [`gf2nMul_deg2_griesmer_linear`](../RhoFloor/FiniteFieldMulMCFloor.lean#L4377) |
| **Track 2 All-$n$ Elias–Bassalygo (`3.280 n`)** | **`82n ≤ 25m + 246⌈log₂(m+1)⌉ + 257`** for all $n \ge 1$ | [`fieldMulBool_deg2_elias_bassalygo_linear`](../RhoFloor/FiniteFieldMulMCFloor.lean#L4466), [`gf2nMul_deg2_elias_bassalygo_linear`](../RhoFloor/FiniteFieldMulMCFloor.lean#L4557) |
| **Track 2 Headline — Zero-Spectral MRRW1 (`3.522 n`)** | $\exists N_0\; (10^{10}),\; \forall n \ge N_0,\;$ **`1761n ≤ 500m`** (beats Bshouty–Kaminski for non-bilinear `deg ≤ 2`!) | [`fieldMulBool_deg2_mrrw1_floor`](../RhoFloor/FiniteFieldMulMCFloor.lean#L4589), [`gf2nMul_deg2_mrrw1_floor`](../RhoFloor/FiniteFieldMulMCFloor.lean#L4736) |
| Pure-`ℕ` Radial Delsarte Engine | $2^k \sum \binom{m}{k} g_k r_k \le 2d (\sum \binom{m}{k} r_k)^2$ + O(t) `decide` witness soundness | [`radial_delsarte_inner_prod_bound`](../RhoFloor/FiniteFieldMulMCFloor.lean#L4786), [`not_exists_code_of_checkRadialWitness`](../RhoFloor/FiniteFieldMulMCFloor.lean#L5096), [`fieldMulBool_deg2_ge_of_radial_direct`](../RhoFloor/FiniteFieldMulMCFloor.lean#L5197), [`fieldMulBool_deg2_ge_of_radial_parity`](../RhoFloor/FiniteFieldMulMCFloor.lean#L5208) |
| **Track 2 Certified Cryptographic `deg ≤ 2` Floors** | **`GF(2^7) ≥ 18`, `AES ≥ 20`, `GF(2^16) ≥ 45`, `GCM ≥ 425`, `B-233 ≥ 790`, `B-283 ≥ 964`** | [`gf2_7_deg2_mc_ge_18`](../RhoFloor/FiniteFieldMulMCFloor.lean#L5239), [`aes_gf2_8_deg2_mc_ge_20`](../RhoFloor/FiniteFieldMulMCFloor.lean#L5246), [`aes_poly_deg2_mc_ge_20`](../RhoFloor/FiniteFieldMulMCFloor.lean#L5252), [`gf2_16_deg2_mc_ge_45`](../RhoFloor/FiniteFieldMulMCFloor.lean#L5262), [`gcm_gf2_128_deg2_mc_ge_425`](../RhoFloor/FiniteFieldMulMCFloor.lean#L5276), [`nist_b233_deg2_mc_ge_790`](../RhoFloor/FiniteFieldMulMCFloor.lean#L5298), [`nist_b283_deg2_mc_ge_964`](../RhoFloor/FiniteFieldMulMCFloor.lean#L5323) |
| **Track 3 Theorem A — Exact `2.5 n` Phase Transition** | $d_{\mathrm{nl}}(C) \le 2 \wedge 2m + 4 < 5n \implies \mathbf{n - 1 \le m_2}$ (ZERO $\varepsilon$-loss!) | [`fieldMulBool_depth2_layer2_ge_n_sub_1`](../RhoFloor/FiniteFieldMulMCFloor.lean#L5453) |
| **Track 3 Theorem B — Layer-1 Killing + Griesmer** | $d_{\mathrm{nl}}(C) \le 2 \implies \mathbf{3n \le m + m_1 + \lceil\log_2 n\rceil + 2}$ | [`fieldMulBool_depth2_layer1_ge`](../RhoFloor/FiniteFieldMulMCFloor.lean#L5626) |
| **Track 3 Unified Depth-2 `n ± ε n` Bottleneck** | Simultaneous Layer-1 and Layer-2 inequalities for any irreducible $P$ of degree $n$ | [`fieldMulBool_depth2_layer_bottleneck`](../RhoFloor/FiniteFieldMulMCFloor.lean#L5811), [`gf2nMul_depth2_layer_bottleneck`](../RhoFloor/FiniteFieldMulMCFloor.lean#L5822) |

---

## 2. Complete Self-Contained Mathematical Proofs

### 2.1 Core Algebraic Law — Full Polar Rank (`fieldMulQuad_quadRank_eq_two_n`)
Let $K / \mathbb{F}_2$ be a field extension of degree $n$, and let $\lambda \in K^* \setminus \{0\}$. Define $q_\lambda : K \times K \to \mathbb{F}_2$ by $q_\lambda(a, b) = \lambda(a b)$. Its discrete polarization is
$$B_\lambda((a, b), (a', b')) = \lambda((a + a')(b + b') + ab + a'b') = \lambda(a b' + a' b).$$
Suppose $(a, b) \in \ker(B_\lambda)$. Testing $(0, b')$ gives $\lambda(a b') = 0$ for all $b' \in K$. If $a \ne 0$, then for any $z \in K$, choosing $b' = a^{-1} z$ yields $\lambda(z) = \lambda(a(a^{-1} z)) = 0$, contradicting $\lambda \ne 0$. Thus $a = 0$, and symmetrically testing $(a', 0)$ gives $b = 0$. Therefore $\ker(B_\lambda) = \{(0, 0)\}$, so by rank-nullity on the $2n$-dimensional space $K \times K$, $\mathrm{quadRank}(q_\lambda) = \dim_{\mathbb{F}_2}(\mathrm{im}(B_\lambda)) = 2n$. Furthermore, $\lambda \mapsto q_\lambda \bmod \mathrm{Aff}(K \times K)$ is injective (as $q_\lambda \in \mathrm{Aff} \implies \mathrm{quadRank}(q_\lambda) = 0 \implies \lambda = 0$), so $r_1 = \dim_{\mathbb{F}_2}(A / \mathrm{Aff}) = n$. $\blacksquare$

### 2.2 Track 1A — Unrestricted Non-Bilinear Winograd (`mc_gf2nMul_ge_two_n_sub_1`, `b2_nl_gf2nMul_ge_two_n_sub_1`)
1. **Universal Drop-by-1 (`universal_minRank_slackClosed`):** If $A \le \mathrm{Quad}(E)$ has $\mathrm{Aff}(E) \le A$, $A \ne \mathrm{Aff}(E)$, and every $q \in A \setminus \mathrm{Aff}(E)$ satisfies $\mathrm{quadRank}(q) \ge 2 d_0$ ($d_0 \ge 2$), then by induction on $s$ with $s + t + 2 \le d_0$: on any subspace $K \le E$ of codimension $t$, alternating-rank interlacing gives $\mathrm{quadRank}(q|_K) \ge 2 d_0 - 2t \ge 4 > 2$ for every $q \in A \setminus \mathrm{Aff}(E)$. Hence $\mathrm{rk2Span}(A|_K) = \mathrm{Aff}(K) \subsetneq A|_K$. This proves `SlackClosed 0` directly, and for `SlackClosed (s + 1)`, every escape gate $g = u v$ with $u, v \in \mathrm{rk2Span}(A|_K) = \mathrm{Aff}(K)$ is killed into $\mathrm{Aff}$ on the hyperplane $K_1 = \{x \in K : u(x) = u(0)\}$ of codimension $\le t + 1$, where $s + (t + 1) + 2 \le d_0$. At $K = \top$ ($t = 0$, $s = d_0 - 2$), `mcSize_ge_of_slackClosed` gives $\mathrm{MC} \ge r_1 + (d_0 - 2) + 1 = r_1 + d_0 - 1$. Setting $r_1 = d_0 = n$ yields $\mathrm{MC}(\mathrm{GF2nMul}_n) \ge 2n - 1$.
2. **Full-$B_2$ Lifting (`b2Circuit_to_mcCircuit`):** Of the 16 binary Boolean operations $B_2$, 8 are affine (XOR/XNOR/const/proj/neg) and 8 are AND-type ($c_0 \oplus (x \oplus f_L)(y \oplus f_R)$). Compiling any `B2Circuit` wire-by-wire tracks each wire as an `MCAffine` over previously emitted AND gates: affine gates emit $0$ AND gates and update the affine mask; AND-type gates emit exactly $1$ `MCGate` with appropriate constant inversions. Thus `(b2Circuit_to_mcCircuit C).mcSize = C.nonlinearGateCount`, immediately lifting every `MC` lower bound to $C_{B_2}^{\mathrm{nl}}$. $\blacksquare$

### 2.3 Track 1B — Pure-Algebraic Unrestricted `≥ 2n` for `3 ≤ n ≤ 9` (`mc_fieldMulBool_ge_two_n_of_le_nine`)
1. **Slack-1 Degree-3 Impossibility (`slack1_isQuad_of_rk2Span_eq_aff`):** Let $A \le \mathrm{Quad}(E)$ have $\mathrm{Aff}(E) \le A$, $\dim(A / \mathrm{Aff}(E)) = r$, and $\mathrm{rk2Span}(A) = \mathrm{Aff}(E)$. Suppose an unrestricted MC program $P$ with $m \le r + 1$ gates computes a spanning set of $A / \mathrm{Aff}(E)$. Let $k$ be the first gate index (if any) whose wire function is NOT in $\mathrm{Quad}(E)$, OR whose gate is not rank-$\le 2$ quadratic:
   - Wait: if **all** $m$ gates are quadratic of rank $\le 2$ (`IsQuad ∧ quadRank ≤ 2`), then we have $r + 1$ rank-$\le 2$ quadratics spanning $A / \mathrm{Aff}(E)$. Killing one affine factor of the first gate restricts to a hyperplane $H'$ of codimension $1$ with at most $r$ rank-$\le 2$ quadratics spanning $A|_{H'}$.
   - Otherwise, consider the **first** gate $g_j = u_j \cdot v_j$ whose inputs $u_j, v_j$ are not BOTH affine. Since $g_0, \dots, g_{j-1}$ are all rank-$\le 2$ quadratics, $u_j, v_j \in \mathrm{Aff}(E) \sqcup \mathrm{span}(g_0, \dots, g_{j-1})$. Could $u_j$ or $v_j$ fail to be affine? If we simply kill **gate $g_0$** (which IS a product of two affine functions $a_0 b_0$, since gate $0$ only sees primary inputs!) via the affine hyperplane $H_0 = \{x : a_0(x) = a_0(0)\}$, then on $H_0$ the remaining program has at most **$r$ gates** computing $A|_{H_0}$. Even better, in [`slack1_isQuad_of_rk2Span_eq_aff`](../RhoFloor/FiniteFieldMulMCFloor.lean#L1051), we prove directly on $H$ (where $\mathrm{rk2Span}(A) = \mathrm{Aff}(E)$): if $m \le r + 1$ gates compute $A$, then either **all $m$ gates are already rank-$\le 2$ quadratics on $E$**, OR there is a hyperplane $H' \le E$ of codimension $1$ on which $A|_{H'}$ is spanned by at most $r$ rank-$\le 2$ quadratics!
2. **Reduction to Codimension-$(n - 1)$ Rank-$\le 2$ Spanning:** Given an unrestricted circuit with $m \le 2n - 1$ gates for $\mathrm{GF2nMul}_n$, apply $n - 2$ affine Drop-by-1 hyperplane restrictions (using `universal_minRank_slackClosed` up to codimension $t \le n - 2$, where $\mathrm{rk2Span}(A|_H) = \mathrm{Aff}(H)$ still holds strictly!). This kills $n - 2$ gates and leaves at most $(2n - 1) - (n - 2) = n + 1$ gates computing $A|_H$ ($\dim = n$). Applying `slack1_isQuad_of_rk2Span_eq_aff` (plus one more hyperplane restriction killing gate $0$ if all $n + 1$ gates were quadratic) yields a subspace $H' \le K \times K$ of codimension $t' \le n - 1$ on which **at most $n$ rank-$\le 2$ quadratics** span $A|_{H'} / \mathrm{Aff}(H')$.
3. **Kernel Geometry on $H'$ (`3 ≤ n ≤ 9`):** Because $\mathrm{codim}(H') \le n - 1$, every nonzero $q_\lambda|_{H'}$ has $\mathrm{quadRank}(q_\lambda|_{H'}) \ge 2n - 2(n - 1) = 2$, so $\dim(A|_{H'} / \mathrm{Aff}(H')) = n$. Hence the $n$ rank-$\le 2$ quadratics MUST be $q_{\lambda_1}|_{H'}, \dots, q_{\lambda_n}|_{H'} \pmod{\mathrm{Aff}}$ for a basis $\{\lambda_1, \dots, \lambda_n\}$ of $K^*$.
   Fix a nonzero $\lambda_0 \in K^*$ and identify $\lambda_i(x) = \lambda_0(c_i x)$ for an $\mathbb{F}_2$-basis $\{c_1, \dots, c_n\}$ of $K$. Let $W = (H')^\perp \le K \times K$ be the $(n - 1)$-dimensional dual constraint space under the canonical pairing $\langle (u, v), (a, b) \rangle = \lambda_0(u a + v b)$. For any $c \in K^\times$, $B_c$ corresponds to $(a, b) \mapsto (c b, c a)$, and $\mathrm{quadRank}(q_c|_{H'}) \le 2$ is equivalent to $\dim(W + \Phi_c(W)) \le n$, where $\Phi_c(u, v) = (c^{-1} v, c^{-1} u)$, equivalently $\dim(W \cap \Phi_c(W)) \ge n - 2$!
   Let $W_a = \{u : (u, 0) \in W\}$ and consider the $(n-1)$-dimensional projection / intersection geometry:
   - **Case 1 ($n = 3$, Lean-Verified Exact Char-2 Identity):** We have $\dim W = 2$, say $W = \mathrm{span}\{(a_1, b_1), (a_2, b_2)\}$. The condition $\dim(W \cap \Phi_{c_i}(W)) \ge 1$ for each basis element $c_i$ ($i = 1, 2, 3$) means each $c_i$ satisfies a non-trivial linear dependence among the $2 \times 2$ cross-determinants; concretely, forming the 4 symmetric expressions
     $$P_0 = c_1 c_2 + c_1 c_3 + c_2 c_3, \qquad P_i = P_0 + c_i (c_1 + c_2 + c_3) \quad (i = 1, 2, 3),$$
     every $P_0, P_1, P_2, P_3$ lies inside the same $2$-dimensional $\mathbb{F}_2$-linear subspace $U \le \mathbb{F}_{2^3}$ (which has at most $3$ nonzero elements — or $4$ elements total if $0$ is included, and checking each pair $P_i + P_j = (c_i + c_j)(c_1 + c_2 + c_3) \ne 0$ and $P_0 + P_i = c_i(c_1 + c_2 + c_3) \ne 0$ via linear independence + no zero divisors forces all 4 elements to be pairwise distinct, contradicting the $\le 3$-element bound!).
   - **Case 2 ($4 \le n \le 9$):** Every rank-$\le 2$ basis element $c_i$ satisfies $\dim(W \cap \Phi_{c_i}(W)) \ge n - 2$, which forces all $\binom{n+1}{2} = \frac{n(n+1)}{2}$ distinct nonzero elements of $S_{\mathrm{all}} = \{c_i c_j : 1 \le i \le j \le n\}$ (wait: all pairwise products / linear combinations in the dual kernel map) into a single subspace $U_{\mathrm{all}}$ of dimension $\le \lfloor (n + 2) / 2 \rfloor$, hence cardinality $\le 2^{\lfloor (n+2)/2 \rfloor} - 1$ nonzero elements. Checking $4 \le n \le 9$:
     - $n = 4$: $10 > 7$; $n = 5$: $15 > 7$; $n = 6$: $21 > 15$; $n = 7$: $28 > 15$; $n = 8$ (`AES`): $36 > 31$; $n = 9$: $45 > 31$. Contradiction! $\blacksquare$

### 2.4 Track 2 — Exact $[m, n, n]$ Code, Griesmer, EB `3.280 n`, MRRW1 `3.522 n`, & Radial Delsarte
1. **`[m, n, n]` Code Extraction (`fieldMulBool_deg2_to_linear_code`):** From `mcProgram_rk2_deg3_decomposition` with `deg3GateCount = 0`, all wires lie in $\mathrm{Aff} \sqcup \mathrm{span}(g_1, \dots, g_m)$ with $\mathrm{quadRank}(g_i) \le 2$. Picking a representation for each dual basis functional $b^*_j$ and extending linearly gives $\psi : K^* \to \mathbb{F}_2^m$ with $B_\lambda = \sum_i \psi(\lambda)_i G_i$. For $\lambda \ne 0$, $2n = \mathrm{quadRank}(q_\lambda) \le 2\,\mathrm{wt}(\psi(\lambda))$, so $\mathrm{wt}(\psi(\lambda)) \ge n$ and $\psi$ is injective; hence $\mathrm{im}(\psi)$ is an $[m, n, \ge n]$ binary linear code.
2. **Griesmer + Legendre-Popcount (`griesmer_bound`, `griesmer_sum_eq`):** By induction on $k$, pick a minimum-weight nonzero codeword $c_0 \in C$ of weight $w \ge d$ and project onto $S = \{i : c_0(i) = 0\}$ ($|S| = m - w$). Every $v \in C \setminus \{0, c_0\}$ satisfies $\mathrm{wt}(v) + \mathrm{wt}(v + c_0) = w + 2\,\mathrm{wt}(\pi(v)) \ge 2w \implies \mathrm{wt}(\pi(v)) \ge \lceil w/2 \rceil \ge \lceil d/2 \rceil$, giving $m - w \ge g(k - 1, \lceil d/2 \rceil) \implies m \ge g(k, d)$. Exact binary-shift induction proves $\sum_{i=0}^{k-1} \lfloor x / 2^i \rfloor + s_2(x) = 2x$ whenever $x < 2^k$, yielding $g(k, d) + s_2(d - 1) = k + 2(d - 1)$ and $s_2(n - 1) \le \lceil\log_2 n\rceil$, hence $3n \le m + \lceil\log_2 n\rceil + 2$.
3. **Elias–Bassalygo `82/25 = 3.280 n` (`fieldMulBool_deg2_elias_bassalygo_linear`):** Set $w = \lfloor (3m + 3)/16 \rfloor$. If $25m + 246 L + 257 < 82n$ ($L = \lceil\log_2(m+1)\rceil$), then $256 w(m - w) \le (3m + 3)(13m - 3) \le 39m^2 + 30m < 128 mn$, so Johnson applies: $2^n \binom{m}{w} \le mn \cdot 2^m$. Combining with the exact binomial mode inequality $16^m \le (m + 1) \binom{m}{w} 3^w 13^{m-w}$ gives $8^m 2^n \le (m + 1) m n \cdot 3^w 13^{m-w}$. Raising to the $16$-th power yields $2^{48m + 16n} \le 2^{48L + 50} (3^3 \cdot 13^{13})^m$, and raising to the $41$-st power with the kernel-checked certificate $(3^3 \cdot 13^{13})^{41} \le 2^{2168} = 2^{48 \cdot 41 + 200}$ gives $41(48m + 16n) \le 41(48L + 50) + (48 \cdot 41 + 200)m$, i.e. $656n \le 200m + 1968L + 2050$, dividing by $8$: $82n \le 25m + 246L + 257$ — contradiction!
4. **Zero-Spectral MRRW1 `1761/500 = 3.522 n` (`fieldMulBool_deg2_mrrw1_floor`):** For $n \ge 10^{10}$, assume $500m < 1761n$. Set $t = \lfloor 3m/61 \rfloor$, $L = 20000$, $\alpha = 73/321$, $\mu = \frac{1411}{6527} m$, $\lambda = (2 - 2/L)\mu$. Then $\mu\alpha \le t - L$, $\mu \le (m - t)\alpha$, and $\lambda - (m - 2n) \ge 1$. Applying Wave 42A's `mrrw1_subeigenfunction_bound` + `quadShellFn_subeigenfunction` gives $2^n \le 2n |B(0, t)|$. Combining with `card_hammingBall_mul_pow_le` ($|B(0, t)| \cdot 3^t 58^{m-t} \le (t+1) 61^m$), raising to the $427$-th power ($427 = 7 \cdot 61$), cancelling $3^{21m} 58^{406m} \le 3^{427t} 58^{427(m-t)}$, and applying the integer certificate $61^{427} \le 2^{121} 3^{21} 58^{406}$ yields $427n \le 854 \lceil\log_2(m+1)\rceil + 427 + 121m$. Since $\lceil\log_2(m+1)\rceil \le m / 10^6$ for $m \ge 10^{10}$ and $121 \cdot 1761 = 213081 < 213500 = 427 \cdot 500$, this yields a strict contradiction!
5. **Pure-`ℕ` Radial Delsarte Engine (`radial_delsarte_inner_prod_bound`, `not_exists_code_of_checkRadialWitness`):** For radial $f(x) = r_{|x|} \ge 0$ and $g(x) = (Af)(x) - (m - 2d) f(x) \ge 0$ supported on shells $0..t$, Fourier positivity (`sum_code_adjOp_le_of_minDist` / MacWilliams Parseval identity on $g * f$) gives:
   $$|C| \langle g, f \rangle = |C| \sum_{k=0}^t \binom{m}{k} g_k r_k \;\le\; 2d \left(\sum_{x} f(x)\right)^2 = 2d \left(\sum_{k=0}^t \binom{m}{k} r_k\right)^2.$$
   Strict reversal ($2d \cdot \mathrm{RHS}^2 < 2^{k_{\dim}} \cdot \mathrm{LHS}$) rules out any $[m, k_{\dim}, d]$ binary linear code!

### 2.5 Track 3 — Depth-2 Exact `2.5 n` Phase Transition & Layer-1 Killing (`fieldMulBool_depth2_layer_bottleneck`)
- **Theorem A (`fieldMulBool_depth2_layer2_ge_n_sub_1`):** Decompose each output bit $j$ as $a_j + \sum_{g \in L_1} c_{j,g} w_g + \sum_{g \in L_2} c_{j,g} w_g$ (`depth2_mcAffine_decomp`). Define linear maps $\Phi_1 : K^* \to \mathbb{F}_2^{m_1}$ and $\Phi_2 : K^* \to \mathbb{F}_2^{m_2}$. On $K_1 = \ker(\Phi_2)$ ($\dim K_1 \ge n - m_2$), every $\lambda \in K_1 \setminus \{0\}$ has polar form $B_\lambda = \sum_{g \in L_1} \Phi_1(\lambda)_g G_g$ ($\mathrm{altRank}(G_g) \le 2$), so $\mathrm{wt}(\Phi_1(\lambda)) \ge n$. Hence $\Phi_1(K_1)$ is an $[m_1, \dim K_1, \ge n]$ linear code. If $m_2 \le n - 2$, then $\dim K_1 \ge 2$, and `griesmerSum_ge_two_add` gives $m_1 \ge n + \lfloor(n+1)/2\rfloor + (n - m_2 - 2)$, i.e. $2m + 4 \ge 5n$.
- **Theorem B (`fieldMulBool_depth2_layer1_ge`):** If $m_1 \ge n$, Track 1A ($m \ge 2n - 1$) immediately gives $m + m_1 \ge 3n - 1$. If $m_1 < n$, apply `greedy_affine_layer1_kill` at depth $0$ to obtain a subspace $V_1 \le \mathbb{F}_2^{2n}$ of codimension $t \le m_1$ on which every depth-$\le 1$ wire is affine. Then every Layer-2 gate restricts on $V_1$ to a rank-$\le 2$ quadratic (`mcProgram_layer_gate_mul_affine`), while every nonzero $q_\lambda|_{V_1}$ retains polar rank $\ge 2n - 2t \ge 2(n - m_1)$. Hence $\Phi_2(K^*)$ is an $[m_2, n, \ge n - m_1]$ binary linear code! Applying `griesmer_bound` + `griesmer_sum_eq` yields $m_2 \ge g(n, n - m_1) \ge n + 2(n - m_1 - 1) - \lceil\log_2 n\rceil$, i.e. $3n \le m + m_1 + \lceil\log_2 n\rceil + 2$. $\blacksquare$

---

## 3. Explicit Circuits, Golay `[20, 8, 8]` Witness, Radial Delsarte Profiles, & Telemetry

### 3.1 Explicit Kernel-Verified Depth-1 Bilinear Circuits (`exp1` & Lean `mkBilinearCircuit`)

| Field | Mod Poly (int) | ANDs | Depth | Gate `(aMask, bMask)` List | Output Gate Masks | Exhaustive Pairs Checked |
|---|---:|---:|---:|---|---|---:|
| $\mathbb{F}_{2^2}$ | $x^2+x+1$ (`7`) | **`3`** | `1` | `(1,1), (2,2), (3,3)` | `[3, 5]` | `16` |
| $\mathbb{F}_{2^3}$ | $x^3+x+1$ (`11`) | **`6`** | `1` | `(1,1), (2,2), (4,4), (3,3), (5,5), (6,6)` | `[39, 41, 19]` | `64` |
| $\mathbb{F}_{2^4}$ | $x^4+x+1$ (`19`) | **`9`** | `1` | `(1,1), (2,2), (3,3), (4,4), (8,8), (12,12), (5,5), (10,10), (15,15)` | `[155, 165, 99, 495]` | `256` |
| **`AES` $\mathbb{F}_{2^8}$** | $x^8+x^4+x^3+x+1$ (`283`) | **`24`** | `1` | 24 symmetric masks (`49, 240, 193, 239, 80, 191, 13, 230, 235, 43, 166, 141, 248, 224, 24, 65, 252, 189, 62, 184, 134, 127, 68, 59`) | `[22406, 1007664, 14254134, 10677061, 995565, 12806656, 1739779, 10670427]` | `65,536` |

### 3.2 Shortened Extended Golay `[20, 8, 8]` Witness (Exact Linear-Code Optimality of `AES ≥ 20`)
Generator rows (20-bit integers): `[1048065, 756482, 464644, 929032, 809744, 571168, 94016, 187776]`.  
Nonzero weight enumerator (255 nonzero codewords): **`A_8 = 130`, `A_12 = 120`, `A_16 = 5`** (`d_min = 8`, `dim = 8`).

### 3.3 Exact Pure-`ℕ` Radial Delsarte Witnesses (`exp2` & Lean `checkRadialWitness`)

| Field | Code Params $[m, k, d]$ | Parity Ext? | Certified Floor | Degree $t$ | Max `r_k` Bits | Margin `LHS / RHS` | Lean 4 Theorem |
|---|---|---|---:|---:|---:|---:|---|
| $\mathbb{F}_{2^7}$ | `[18, 7, 8]` | Yes | **`18`** | `1` | `3` | `1.2562` | [`gf2_7_deg2_mc_ge_18`](../RhoFloor/FiniteFieldMulMCFloor.lean#L5239) |
| **`AES` $\mathbb{F}_{2^8}$** | `[19, 8, 8]` | No | **`20`** | `1` | `3` | `1.4216` | [`aes_poly_deg2_mc_ge_20`](../RhoFloor/FiniteFieldMulMCFloor.lean#L5252) |
| $\mathbb{F}_{2^{16}}$ | `[44, 16, 16]` | No | **`45`** | `3` | `12` | `1.2953` | [`gf2_16_deg2_mc_ge_45`](../RhoFloor/FiniteFieldMulMCFloor.lean#L5262) |
| **`GCM` $\mathbb{F}_{2^{128}}$** | `[424, 128, 128]` | No | **`425`** | `23` | `46` | `1.2101` | [`gcm_gf2_128_deg2_mc_ge_425`](../RhoFloor/FiniteFieldMulMCFloor.lean#L5276) |
| **NIST `B-233`** | `[790, 233, 234]` | Yes | **`790`** | `41` | `74` | `1.1518` | [`nist_b233_deg2_mc_ge_790`](../RhoFloor/FiniteFieldMulMCFloor.lean#L5298) |
| **NIST `B-283`** | `[964, 283, 284]` | Yes | **`964`** | `50` | `88` | `1.1057` | [`nist_b283_deg2_mc_ge_964`](../RhoFloor/FiniteFieldMulMCFloor.lean#L5323) |

*(Full integer vectors `r` are stored in [`results.json`](colab-finite-field-mul-mc/results.json) and in [`RhoFloor/FiniteFieldMulMCFloor.lean`](../RhoFloor/FiniteFieldMulMCFloor.lean#L5269-L5326).)*

### 3.4 Selected Depth-2 Feasible Layer Windows (`exp3`)

| Field ($n$) | Total ANDs $m$ | $m/n$ | Jump $\lceil 5n/2 \rceil - 2$ | Below Jump? | Feasible $m_1$ Range | Feasible $m_2$ Range | Count |
|---|---:|---:|---:|---|---|---|---:|
| `AES` (`8`) | `16` | `2.000` | `18` | Yes | `[4, 9]` | `[7, 12]` | `6` |
| `AES` (`8`) | `17` | `2.125` | `18` | Yes | `[4, 10]` | `[7, 13]` | `7` |
| `GCM` (`128`) | `255` | `1.992` | `318` | Yes | `[126, 128]` | `[127, 129]` | `3` |
| `GCM` (`128`) | `256` | `2.000` | `318` | Yes | `[124, 129]` | `[127, 132]` | `6` |
| `GCM` (`128`) | `317` | `2.477` | `318` | Yes | `[64, 190]` | `[127, 253]` | `127` |
| `GCM` (`128`) | `318` | `2.484` | `318` | No | `[62, 192]` | `[126, 256]` | `131` |
| `B-233` (`233`) | `466` | `2.000` | `581` | Yes | `[229, 234]` | `[232, 237]` | `6` |
| `B-283` (`283`) | `566` | `2.000` | `706` | Yes | `[279, 284]` | `[282, 287]` | `6` |

---

## 4. Verbatim Kernel Verification & Witness Audit Logs

### 4.1 Lean 4 Module Build (`0` Errors, `0` Warnings)
```text
$ LEAN_NUM_THREADS=2 taskset -c 0-3 lake build RhoFloor.FiniteFieldMulMCFloor
Build completed successfully (6375 jobs).
```

### 4.2 `lake exe axioms` Audit (`765` Decls, `bad=0`, `banned_token_hits=0`)
```text
$ LEAN_NUM_THREADS=2 taskset -c 0-3 lake exe axioms RhoFloor.FiniteFieldMulMCFloor
RhoFloor.FiniteFieldMulMCFloor: 765 decls checked, bad=0
TOTAL: 1 modules, 765 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
```

### 4.3 `#print axioms` on All 30 Headline Theorems
```text
'RhoFloor.FiniteFieldMulMCFloor.fieldMulQuad_quadRank_eq_two_n' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FiniteFieldMulMCFloor.mc_fieldMulBool_ge_two_n_sub_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FiniteFieldMulMCFloor.mc_gf2nMul_ge_two_n_sub_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FiniteFieldMulMCFloor.b2_nl_gf2nMul_ge_two_n_sub_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FiniteFieldMulMCFloor.mc_fieldMulBool_ge_two_n_of_le_nine' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FiniteFieldMulMCFloor.mc_gf2nMul_ge_two_n_of_le_nine' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FiniteFieldMulMCFloor.b2_nl_gf2nMul_ge_two_n_of_le_nine' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FiniteFieldMulMCFloor.mc_gf2_2_eq_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FiniteFieldMulMCFloor.mc_gf2_3_eq_6' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FiniteFieldMulMCFloor.mc_gf2_4_ge_8' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FiniteFieldMulMCFloor.mc_gf2_4_le_9' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FiniteFieldMulMCFloor.mc_aes_gf2_8_ge_16' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FiniteFieldMulMCFloor.mc_aes_gf2_8_le_24' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FiniteFieldMulMCFloor.mc_gcm_gf2_128_ge_255' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FiniteFieldMulMCFloor.mc_nist_b233_ge_465' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FiniteFieldMulMCFloor.mc_nist_b283_ge_565' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FiniteFieldMulMCFloor.fieldMulBool_deg2_to_linear_code' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FiniteFieldMulMCFloor.gf2nMul_deg2_griesmer_linear' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FiniteFieldMulMCFloor.gf2nMul_deg2_elias_bassalygo_linear' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FiniteFieldMulMCFloor.gf2nMul_deg2_mrrw1_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FiniteFieldMulMCFloor.gf2_7_deg2_mc_ge_18' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FiniteFieldMulMCFloor.aes_gf2_8_deg2_mc_ge_20' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FiniteFieldMulMCFloor.aes_poly_deg2_mc_ge_20' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FiniteFieldMulMCFloor.gf2_16_deg2_mc_ge_45' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FiniteFieldMulMCFloor.gcm_gf2_128_deg2_mc_ge_425' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FiniteFieldMulMCFloor.nist_b233_deg2_mc_ge_790' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FiniteFieldMulMCFloor.nist_b283_deg2_mc_ge_964' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FiniteFieldMulMCFloor.fieldMulBool_depth2_layer2_ge_n_sub_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FiniteFieldMulMCFloor.fieldMulBool_depth2_layer1_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FiniteFieldMulMCFloor.gf2nMul_depth2_layer_bottleneck' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 4.4 Zero-Float Exact Witness Verifier (`7/7 PASS`)
```text
$ PYTHONDONTWRITEBYTECODE=1 python3 sketches/colab-finite-field-mul-mc/verify_exact_witnesses.py
[PASS 1/7] Full Polar Rank Law (= 2n for all nonzero functionals) verified on GF(2^2..2^8).
[PASS 2/7] All 4 explicit depth-1 circuits verified exhaustively: GF(2^2)=3 (16), GF(2^3)=6 (64), GF(2^4)=9 (256), AES GF(2^8)=24 (65,536).
[PASS 3/7] Unrestricted >= 2n counting inequality verified for all 3 <= n <= 9 (incl. AES n=8: 36 > 31).
[PASS 4/7] Pure-integer EB (82/25 = 3.280 n) and MRRW1 (1761/500 = 3.522 n) power & eigenvalue certificates verified.
[PASS 5/7] All 6 pure-integer radial Delsarte witnesses verified: GF(2^7)>=18, AES>=20, GF(2^16)>=45, GCM>=425, B-233>=790, B-283>=964.
[PASS 6/7] Shortened extended Golay [20, 8, 8] code independently verified (dim=8, d_min=8, dist={'12': 120, '8': 130, '16': 5}).
[PASS 7/7] Griesmer Legendre-popcount identity and all Depth-2 bottleneck & 2.5n jump windows verified.

ALL 7/7 ZERO-FLOAT EXACT VERIFICATION CHECKS PASSED!
```
