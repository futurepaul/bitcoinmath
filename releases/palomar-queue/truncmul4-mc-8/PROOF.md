# Proof Exposition: Exact Unrestricted $\mathrm{MC}(\operatorname{TruncMul}_4) = \mathrm{MC}(\operatorname{CycMul}_4) = 8$

This document records the complete mathematical proof as formalized (zero `sorry` outside `Challenge.lean`, zero `native_decide`, zero external C++/SAT dependency) in [`TruncMul4MC8/CircuitModel.lean`](./TruncMul4MC8/CircuitModel.lean), [`TruncMul4MC8/Rigidity.lean`](./TruncMul4MC8/Rigidity.lean), [`TruncMul4MC8/LowerBound.lean`](./TruncMul4MC8/LowerBound.lean), and [`Solution.lean`](./Solution.lean).

---

## 1. Circuit Model and Headline Theorems

Let $n = 8$, with inputs $v = (a_0, a_1, a_2, a_3, b_0, b_1, b_2, b_3) \in \mathbb{F}_2^8$. Define
$$\operatorname{TruncMul}_4(a, b) = (c_0, c_1, c_2, c_3) \in \mathbb{F}_2^4, \qquad c_k = \sum_{i + j = k} a_i b_j,$$
representing multiplication in $\mathbb{F}_2[t]/(t^4)$ (`truncMul4`), and
$$\operatorname{CycMul}_4(a, b) = (d_0, d_1, d_2, d_3) \in \mathbb{F}_2^4, \qquad d_k = \sum_{i + j \equiv k \pmod 4} a_i b_j,$$
representing cyclic convolution in $\mathbb{F}_2[x]/(x^4 + 1)$ (`cycMul4`).

An unrestricted XOR–AND circuit `MCCircuit n m` of multiplicative size $k$ computes $g_0, \dots, g_{k-1} : \mathbb{F}_2^n \to \mathbb{F}_2$ sequentially via $g_t = L_t \cdot R_t$ where $L_t, R_t \in D_n + \operatorname{span}\{g_0, \dots, g_{t-1}\}$ ($D_n$ being the space of affine functions), and outputs $m$ elements of $D_n + \operatorname{span}\{g_0, \dots, g_{k-1}\}$. A circuit satisfies `IsDepth1Program` if every gate multiplies two primary-input affine forms; `HasDepth1QMC F k` asserts the existence of such a depth-1 circuit of size $k$ computing $F$.

| Headline Declaration in `TruncMul4MC8` (`Solution.lean`) | Statement |
|---|---|
| `mc_truncMul4_ge_8` | Every unrestricted `MCCircuit 8 4` computing `truncMul4` has `8 ≤ C.mcSize` |
| `mc_truncMul4_le_8` | `HasDepth1QMC truncMul4 8` (explicit separated 8-product bilinear witness) |
| `not_qmc_truncMul4_7` | `¬ HasDepth1QMC truncMul4 7` |
| `mc_cycMul4_ge_8` | Every unrestricted `MCCircuit 8 4` computing `cycMul4` has `8 ≤ C.mcSize` |
| `mc_cycMul4_le_8` | `HasDepth1QMC cycMul4 8` (explicit separated 8-product bilinear witness) |
| `not_qmc_cycMul4_7` | `¬ HasDepth1QMC cycMul4 7` |

Together these establish
$$\mathrm{MC}(\operatorname{TruncMul}_4) = \mathrm{qMC}(\operatorname{TruncMul}_4) = \mathrm{MC}(\operatorname{CycMul}_4) = \mathrm{qMC}(\operatorname{CycMul}_4) = 8.$$

*Literature attribution.* Known bilinear-complexity prior art includes Winograd (1977), Averbuch–Galil–Winograd, Cenk–Özbudak, and Wang (`arXiv:2603.07280`, Tables 5–6, recording exact bilinear rank $R_{\mathbb{F}_2}(\operatorname{TruncMul}_4) = R_{\mathbb{F}_2}(\operatorname{CycMul}_4) = 8$). Prior unrestricted Boolean MC landmarks include Schnorr (1989), Boyar–Find (`arXiv:1407.6169`) / Find–Peralta, **Yuki Obuchi** (`MC(F2MM₂) = 7` with Tulsyan–Obuchi, `MC(GF(16)) = 9` on 8 inputs / 4 outputs, and the $d = 5$ slack-1 separation `ObuchiYuki/quadratic-mc-gap`), **Yu Yoshimuta** (`my-name-is-yu/math`, credited in `CITATION.cff` of the `ObuchiYuki/math` fork: the $d = 4$ slack-2 separation `four-output-gap`, the 5-AND transfer theorem `small-budget/STRUCTURE.md`, and the light-representative / single-high-degree-direction mechanism), Gregory Morse (`arXiv:2608.30238`, 7-output `MC(Mul₄) = 9`), and Alhodali–Morse (`arXiv:2611.15992`, integer low-half multiplication with carries).

---

## 2. Fourier-Collapse & Rigidity Foundation (`TruncMul4MC8/Rigidity.lean`)

For $f : \mathbb{F}_2^n \to \mathbb{F}_2$, the alternating polar form $B_f(x, y) = f(x + y) + f(x) + f(y) + f(0)$ defines the alternating polar matrix `polarMat f`, with rank `quadRank f = (polarMat f).rank`, and the unnormalized bias sum `biasSum f = ∑_x (-1)^{f(x)}`. Quadraticity (`IsQuad f`, vanishing of all third discrete derivatives) implies Weyl's squaring bound `biasSum_sq_mul_two_pow_quadRank_le`.

From this follow five universal Fourier-collapse lemmas (`deg2_product_polar_rank_le_2`, `nested_depth2_polar_rank_le_2`, `nested_depth2_all_variants`, `two_product_sum_polar_rank_le_4`, `strict_bias_colliding_rank_le_2`), strict $> 1/2$ quadratic bias for products of rank-$\le 2$ quadratics (`rank_le_2_product_strict_bias`), and three rigidity theorems:
- **`mc_deg2_eq_qmc`**: Any arbitrary-depth all-wire `deg ≤ 2` circuit of size $k$ computing quadratic $F$ flattens to `HasDepth1QMC F k`.
- **`zero_slack_rigidity`**: Any unrestricted circuit of size $\le \operatorname{outDim}(F)$ computing quadratic $F$ forces `HasDepth1QMC F (outDim F)`.
- **`slack1_rigidity_d_le_4`**: For quadratic $F$ with $\operatorname{outDim}(F) \le 4$, any unrestricted circuit of size $\le \operatorname{outDim}(F) + 1$ forces `HasDepth1QMC F (outDim F + 1)` (implied by Yu Yoshimuta's 5-AND transfer theorem; sharp in $d$ via Yuki Obuchi's $d = 5$ slack-1 separation and sharp in slack via Yu Yoshimuta's $d = 4$ slack-2 separation).

The module also verifies affine pullback (`MCCircuit.substAffine`, `polarMat_comp_affine`) and the explicit 8-gate separated bilinear depth-1 witnesses `Internal.mc_truncMul4_le_8` and `Internal.mc_cycMul4_le_8`.

---

## 3. Two General Unrestricted Circuit-Elimination Lemmas (`TruncMul4MC8/LowerBound.lean`)

### 3.1 Lower-Bound Increment Outside a 2D Dual Span (`circuit_collapse_outside_span2`)
Let $u, v \in \mathbb{F}_2^{n+1}$, $k \ge 2$, and $F : \mathbb{F}_2^{n+1} \to \mathbb{F}_2^m$. Suppose:
1. Every unrestricted circuit for $F$ on $\mathbb{F}_2^{n+1}$ has size $\ge k$.
2. For every nonzero $w \in \mathbb{F}_2^{n+1} \setminus \operatorname{span}\{u, v\}$ and every injective affine hyperplane embedding $H = x_0 + \operatorname{im}(\iota)$ orthogonal to $w$, every unrestricted circuit for $F|_H$ has size $\ge k$.

Then every unrestricted circuit for $F$ has size $\ge k + 1$.

*Proof sketch.* Assume $C$ computes $F$ with size $k \ge 2$. No gate $g_t$ can be redundant (`circuit_elim_redundant_gate`), and any affine form $d + w \cdot x$ forcing a gate $g_t$ into $\operatorname{wireSpan}_t$ on $\{d + w \cdot x = 0\}$ must have $w \in \operatorname{span}\{u, v\}$. Gate 0 is then $g_0 = (u \cdot x)(v \cdot x) + m_0(x)$ (`span2_mul_eq_uv`). Inspecting gate 1 $= (\alpha g_0 + L_1)(\beta g_0 + R_1)$ over $\mathbb{F}_2$ reduces every $(\alpha, \beta)$ case to forcing both remaining linear parts into $\operatorname{span}\{u, v\}$ via $(u \cdot x)(v \cdot x)(w_R \cdot x) = \delta (u \cdot x)(v \cdot x)$ (`span2_uv_mul_eq`), making gate 1 redundant in $D_{n+1} + \operatorname{span}\{g_0\}$—contradiction. $\square$

### 3.2 Multi-Variable Nonlinear Subspace Elimination (`circuit_elim_subspace`)
*(Generalizes the nonlinear variable-substitution step in Lemma 1 of Yuki Obuchi's `F2MM₂ = 7` proof to multi-variable subspace elimination while retaining substituted outputs.)*

Let $F : \mathbb{F}_2^{n + r} \to \mathbb{F}_2^m$ depend affinely on $z \in \mathbb{F}_2^r$:
$$F_j(x, z) = F_{0, j}(x) + \sum_{t = 0}^{r - 1} z_t T_{j, t}(x)$$
and satisfy directional nondegeneracy: for every $v \in \mathbb{F}_2^r \setminus \{0\}$, some output $j_0$ has non-constant $x \mapsto \sum_t v_t T_{j_0, t}(x)$. Then for every circuit $C$ computing $F$, $r \le C.\mathrm{mcSize}$, and there exist $f : \mathbb{F}_2^n \to \mathbb{F}_2^r$ and a circuit $C'$ of size $C.\mathrm{mcSize} - r$ computing $x \mapsto F(x, f(x))$.

*Proof sketch.* By induction on $r$. For $r = r' + 1$, let $t_0$ be the first gate depending on $z$, shear its nonzero $z$-coefficient vector $w_z \mapsto e_{r'}$ (`zShearLin`), and substitute $z_{r'} = p_1(x)$ to annihilate gate $t_0$ (`substLastAndDrop`), preserving affine dependence and directional nondegeneracy in the remaining $r'$ coordinates. $\square$

---

## 4. Unit-and-Swap Subgroup (Order `128`) & 12-Orbit Reduction

Define three invertible linear families on $\mathbb{F}_2^8$ (`Trunc4Aut`): `swapAB` ($(a, b) \mapsto (b, a)$), `mulUnitA p₁ p₂ p₃` ($a(t) \mapsto (1 + p_1 t + p_2 t^2 + p_3 t^3) a(t) \bmod t^4$), and `mulUnitB p₁ p₂ p₃ := swapAB ∘ mulUnitA p₁ p₂ p₃ ∘ swapAB`. They generate a subgroup of order $2 \cdot 8^2 = 128$ preserving `mcSize`, orthogonality, and nonzero $(a_3, b_3)$-support.

**Theorem (`trunc4_orbit_normalize`):** Every non-exceptional dual vector $w \in \mathbb{F}_2^8 \setminus \operatorname{span}\{e_0, e_4\}$ (all 252 normals) maps under an explicit $\Phi \in \operatorname{Trunc4Aut}$ to one of **`3 + 4 + 5 = 12` canonical representatives**:
- **3 `a₁`-orbits (12 normals):** `a₁`, `a₁ + b₀`, `a₁ + b₁`.
- **4 `a₂`-orbits (48 normals):** `a₂`, `a₂ + b₀`, `a₂ + b₁`, `a₂ + b₂`.
- **5 `a₃`-orbits (192 normals):** `a₃`, `a₃ + b₀`, `a₃ + b₁`, `a₃ + b₂`, `a₃ + b₃`.

---

## 5. `MC ≥ 7` on All 3 `a₁`-Orbits & `MC ≥ 6` on `a₁ ∩ a₃`

- **Type I (`a₁ = β b₀`, $\beta \in \mathbb{F}_2$):** Partition into $x = (a_0, a_2, b_0, b_1) \in \mathbb{F}_2^4$ and $z = (b_2, b_3, a_3) \in \mathbb{F}_2^3$. Applying `circuit_elim_subspace` ($r = 3$) eliminates 3 gates; the 4 substituted outputs remain linearly independent modulo $D_4$ for arbitrary nonlinear $f : \mathbb{F}_2^4 \to \mathbb{F}_2^3$ (`a1_type1_indep_mod_affine`), yielding $C'.\mathrm{mcSize} \ge 4$ (`mcSize_ge_of_indep_mod_affine`), hence `MC ≥ 7` (`mc_trunc4_a1_type1_ge_7`).
- **Type II (`a₁ = b₁`):** Substituting $a_2 = w_2 + b_2$ isolates $z = (b_2, b_3, a_3)$, eliminates $r = 3$ gates, and leaves 4 affine-independent outputs (`a1_type2_indep_mod_affine`), yielding `MC ≥ 7` (`mc_trunc4_a1_type2_ge_7`).
- **Codimension-2 (`a₁ ∩ a₃`):** Intersecting with any hyperplane $\alpha a_3 + \gamma b_3 = L(a_0 \dots b_2)$ ($(\alpha, \gamma) \neq (0,0)$) leaves $r = 2$ eliminated variables $\implies$ `MC ≥ 6` (`mc_trunc4_a1_type1_inter_a3_ge_6`, `mc_trunc4_a1_type2_inter_a3_ge_6`).

---

## 6. Analytic Pfaffian Obstruction & `MC ≥ 7` on All 4 `a₂`-Orbits

Eliminating $z = (b_3, a_3)$ ($r = 2$, or $r = 1$ on `a₂ ∩ a₃`) reduces both `mc_trunc4_a2_ge_7` and `mc_trunc4_a2_inter_a3_ge_6` to **`no_4and_a2_subproblem`**: for every $\mathrm{opt} \in \mathrm{Fin}\ 4$ and arbitrary (possibly non-quadratic) $f_1, f_2 : \mathbb{F}_2^5 \to \mathbb{F}_2$, no unrestricted 4-AND circuit computes
$$F = (c_0, c_1, c_2, \tilde{c}_3), \qquad \tilde{c}_3(x) = a_1 b_2 + L_{\mathrm{opt}}(x) b_1 + a_0 f_1(x) + b_0 f_2(x).$$

1. **4×4 Pfaffian Rank-4 Certifier (`pf4_eq_one_imp_rank_ge_4`):** Any alternating matrix $M$ over $\mathbb{F}_2$ with a 4×4 principal Pfaffian $\operatorname{pf}_4(M; i_0, i_1, i_2, i_3) = 1$ has $\operatorname{rank}(M) \ge 4$ (certified via the 64-pattern explicit inverse `pf4_mat_inv`).
2. **Analytic Rank-2 Span Obstruction (`a2_pf4_linear_eq`, `a2_rk2_mask_hyperplane`, `a2_no_4_rk2_span` — incorporating Astra-6.3's simplification):** For any alternating 5×5 matrix $M_3$ with $M_{3,13} = 0$ and $M_{3,14} = 1$, expanding $\operatorname{pf}_4(a M_0 + b M_1 + c M_2 + M_3; 0, 1, 3, 4)$ over $\mathbb{F}_2$ (using $c^2 = c$) yields the exact linear equation
   $$b + (1 + M_{3,04})\,c + (M_{3,03} + M_{3,01} M_{3,34})\,d = 0$$
   on every rank-$\le 2$ mask $(a, b, c, d)$. Because the $b$-coefficient is $1$, no four rank-$\le 2$ matrices can span $(M_0, M_1, M_2, M_3)$.
3. **Hole #1 (`no_4and_a2_hole1`, $\tilde{c}_3$ quadratic):** `zero_slack_rigidity` gives 4 rank-$\le 2$ wedge matrices spanning $\operatorname{polarMat}(F_0 \dots F_3)$, contradicting `a2_no_4_rk2_span`.
4. **Hole #2 (`no_4and_a2_hole2`, $\tilde{c}_3$ non-quadratic):** On $S = D_5 + \operatorname{span}\{F_0, F_1, F_2, F_3\}$, $S \cap Q = D_5 + \operatorname{span}\{c_0, c_1, c_2\}$ has unique nonzero rank-$\le 2$ element **modulo affine functions**, namely $c_0 = a_0 b_0$ (`a2_span3_rk2_eq`). Hence gate 0 is $h_0 = c_0 + m_0$, and gate 1 is non-quadratic $h_1 = a_0 b_0 Q + q_*$ with $\operatorname{quadRank}(q_*) \le 2$ and strict bias $2|\operatorname{biasSum}(h_1 + q_*)| = 48 > 32 = 2^5$ (`biasSum_a2C0_mul_aff`, conceptually overlapping with Yu Yoshimuta's light-representative mechanism). Neither gate 2 nor gate 3 (after basis change $q_2 = h_2 + h_1 \in S \cap Q$) can depend linearly on $h_1$ (`nested_depth2_all_variants`) or be quadratic (`deg2_product_polar_rank_le_2`); both collide with $h_1$, so `strict_bias_colliding_rank_le_2` produces 4 rank-$\le 2$ matrices spanning $(\operatorname{polarMat}(c_0), \operatorname{polarMat}(c_1), \operatorname{polarMat}(c_2), \operatorname{polarMat}(q'))$ for a quadratic $q'$ agreeing with $c_{3,\mathrm{base}}$ on $\{a_0 = b_0 = 0\}$, contradicting `a2_no_4_rk2_span`.

---

## 7. Analytic Resolution of All 5 `a₃`-Orbits (`MC ≥ 7`)

On each of the 5 `a₃`-orbit representatives `repA3 r` ($r \in \mathrm{Fin}\ 5$), the $5 \times 124 = 620$ `(outer rep, inner normal)` pairs outside $\operatorname{span}\{a_0, b_0\}$ split by $w_6$ (the $b_3$-coefficient):
- **$w_6 = 0$ (300 pairs, `mc_trunc4_a3_inter_non_a3_ge_6`):** Lifting $w$ to $w_2 \in \mathbb{F}_2^8$ gives zero $(a_3, b_3)$-support outside $\operatorname{span}\{a_0, b_0\}$; normalizing $w_2$ via `trunc4_orbit_normalize` reduces directly to `a₁ ∩ a₃` or `a₂ ∩ a₃` (`MC ≥ 6`).
- **$w_6 = 1$ (320 pairs, `mc_trunc4_a3_inter_k6_ge_6`):** Solving $b_3 = k \cdot x$ on $x \in \mathbb{F}_2^6$ yields a 4-output quadratic map $F$ where, **independently of both $r$ and $k$**:
  1. $c_0 = a_0 b_0$ is the unique rank-$\le 2$ nonzero linear combination (certified analytically by three $(r, k)$-independent 4×4 Pfaffians `(1,2,4,5)`, `(0,1,4,5)`, `(0,1,3,4)`).
  2. All four combinations $c_2, c_2 + c_0, c_2 + c_1, c_2 + c_1 + c_0$ have polar rank $6$ (certified by four $(r, k)$-independent 6×6 inverses `trunc4_c2_rk6_inv`).
  3. The universal $\mathbb{F}_2^5$ parity theorem (`ker5_no_condA`, `not_qmc5_of_condA`) rules out `HasDepth1QMC F 5`: any 5 rank-$\le 2$ wedge span forces an injective map $L : \mathbb{F}_2^4 \to \ker(p) \subset \mathbb{F}_2^5$ in which $u := L(c_0)$ is the unique possible weight-$1$ vector in $\ker(p)$ (`huniq1 : ∀ i : Fin 5, p i = 0 → Pi.single i 1 = u`, forced because $c_0$ is the unique rank-$\le 2$ nonzero linear combination) and $\{L(c_2), L(c_2+c_0)\}$, $\{L(c_2+c_1), L(c_2+c_1+c_0)\}$ are two distinct weight-$\ge 3$ cosets of $u$, impossible in $\mathbb{F}_2^5$; then `slack1_rigidity_d_le_4` yields `MC ≥ 6`.

Applying `circuit_collapse_outside_span2` at $k = 6$ with $(u, v) = (e_0, e_3)$ yields `MC ≥ 7` on all 5 `a₃`-orbits (`mc_trunc4_a3_ge_7`).

---

## 8. Closing `MC(TruncMul₄) = MC(CycMul₄) = 8`

1. Every non-exceptional affine hyperplane of $\mathbb{F}_2^8$ orthogonal to $w \notin \operatorname{span}\{e_0, e_4\}$ (all 252 normals) drops its affine shift (`circuit_drop_shift_of_isQuad`), normalizes via `trunc4_orbit_normalize` to one of the 12 representatives, and satisfies `MC ≥ 7`.
2. Applying `circuit_collapse_outside_span2` at $k = 7$ with $(u, v) = (e_0, e_4)$ handles the 3 remaining exceptional directions $\{a_0, b_0, a_0 + b_0\}$ and proves **`mc_truncMul4_ge_8`** (and corollary **`not_qmc_truncMul4_7`**).
3. The explicit involutive linear map `truncToCyc` ($t = x + 1$ on each 4-block) satisfies `truncMul4_eq_cycMul4_comp`, pulling any circuit for `cycMul4` back to a circuit of identical `mcSize` for `truncMul4` and proving **`mc_cycMul4_ge_8`** (and corollary **`not_qmc_cycMul4_7`**). $\blacksquare$

---

## 9. Verification

```sh
LEAN_NUM_THREADS=2 lake build Challenge Solution Audit
LEAN_NUM_THREADS=2 lake build --wfail TruncMul4MC8 Solution Audit
```
