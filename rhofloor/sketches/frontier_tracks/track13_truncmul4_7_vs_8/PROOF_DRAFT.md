# Proof Draft: Exact Unrestricted `MC(TruncMul₄) = MC(CycMul₄) = 8`

This document records the complete mathematical proof as formalized (zero `sorry`, zero `native_decide`, zero external C++ dependency, `8,496` lines) in [`RhoFloor/Frontier/Track13.lean`](../../../RhoFloor/Frontier/Track13.lean).

---

## 1. Definitions and Statement

Let $n = 8$, with inputs $v = (a_0, a_1, a_2, a_3, b_0, b_1, b_2, b_3) \in \mathbb{F}_2^8$. Define
$$\operatorname{TruncMul}_4(a, b) = (c_0, c_1, c_2, c_3) \in \mathbb{F}_2^4, \qquad c_k = \sum_{i + j = k} a_i b_j,$$
representing multiplication in $\mathbb{F}_2[t]/(t^4)$, and
$$\operatorname{CycMul}_4(a, b) = (d_0, d_1, d_2, d_3) \in \mathbb{F}_2^4, \qquad d_k = \sum_{i + j \equiv k \pmod 4} a_i b_j,$$
representing multiplication in $\mathbb{F}_2[x]/(x^4 + 1)$.

An unrestricted XOR–AND circuit `MCCircuit n m` of multiplicative size $k$ computes $g_0, \dots, g_{k-1} : \mathbb{F}_2^n \to \mathbb{F}_2$ sequentially via $g_t = L_t \cdot R_t$ where $L_t, R_t \in D_n + \operatorname{span}\{g_0, \dots, g_{t-1}\}$ ($D_n$ being the space of affine functions), and outputs $m$ elements of $D_n + \operatorname{span}\{g_0, \dots, g_{k-1}\}$.

**Main Theorem (`mc_truncMul4_ge_8`, `mc_truncMul4_le_8`, `mc_cycMul4_ge_8`, `mc_cycMul4_le_8`):**
$$MC(\operatorname{TruncMul}_4) = qMC(\operatorname{TruncMul}_4) = MC(\operatorname{CycMul}_4) = qMC(\operatorname{CycMul}_4) = 8.$$

*Novelty & literature context.* To the best of our knowledge, this is the first exact determination of unrestricted Boolean multiplicative complexity for four-term truncated binary polynomial multiplication, equivalently length-four binary cyclic convolution. The matching depth-1 upper bounds `mc_truncMul4_le_8` and `mc_cycMul4_le_8` are explicit separated 8-product bilinear witnesses (matching the known bilinear rank $R = 8$, cf. Winograd; Averbuch–Galil–Winograd; Cenk–Özbudak; Wang `arXiv:2603.07280`, Tables 5–6; note that `Track13.lean` formalizes `HasDepth1QMC` and `MCCircuit`, while equality with bilinear rank follows mathematically from the separated 8-product witnesses and our unrestricted lower bounds). Prior unrestricted Boolean MC landmarks include Boyar–Find (`arXiv:1407.6169`) / Find–Peralta, Yuki Obuchi's `MC(F2MM₂) = 7` (with Tulsyan–Obuchi), `MC(GF(16)) = 9`, and 5-output slack-1 separation (`ObuchiYuki/quadratic-mc-gap`), Yu Yoshimuta's 5-AND transfer theorem (`my-name-is-yu/math/.../small-budget/STRUCTURE.md`) and 4-output slack-2 separation (`four-output-gap`), Morse (`arXiv:2608.30238`, 7-output full product `MC(Mul₄) = 9`), and Alhodali–Morse (`arXiv:2611.15992`, integer low-half multiplication with carries).

Below we prove `8 ≤ C.mcSize` for every unrestricted circuit computing `truncMul4` (and hence `cycMul4`).

---

## 2. Two General Unrestricted Circuit-Elimination Lemmas (Section 1)

### Lemma 1.1 (`circuit_collapse_outside_span2` — Lower-Bound Increment Outside a 2D Dual Span)
Let $u, v \in \mathbb{F}_2^{n+1}$, $k \ge 2$, and $F : \mathbb{F}_2^{n+1} \to \mathbb{F}_2^m$. Suppose:
1. Every unrestricted circuit for $F$ on $\mathbb{F}_2^{n+1}$ has size $\ge k$.
2. For every nonzero $w \in \mathbb{F}_2^{n+1} \setminus \operatorname{span}\{u, v\}$ and every injective affine hyperplane embedding $H = x_0 + \operatorname{im}(\iota)$ orthogonal to $w$, every unrestricted circuit for $F|_H$ has size $\ge k$.

Then every unrestricted circuit for $F$ has size $\ge k + 1$.

*Proof.* Assume $C$ computes $F$ with size $k \ge 2$. First, no gate $g_t$ can be redundant ($g_t \in \operatorname{wireSpan}_t$), else `circuit_elim_redundant_gate` yields a $(k-1)$-AND circuit for $F$, contradicting (1). Second, if some affine form $d + w \cdot x$ forces a gate $g_t$ into $\operatorname{wireSpan}_t$ on every hyperplane embedding satisfying $\{d + w \cdot x = 0\}$, then $w \in \operatorname{span}\{u, v\}$ (else eliminating $g_t$ on $H$ produces a $(k-1)$-AND circuit for $F|_H$, contradicting (2)).

Now inspect gate 0: $g_0 = (d_1 + w_1 \cdot x)(d_2 + w_2 \cdot x)$. Setting either factor to $0$ kills $g_0$, so $w_1, w_2 \in \operatorname{span}\{u, v\}$. Since $g_0 \notin D_{n+1}$, $w_1$ and $w_2$ are nonzero and distinct, hence $\{w_1, w_2\}$ spans $\operatorname{span}\{u, v\}$ and $g_0 = (u \cdot x)(v \cdot x) + m_0(x)$ for some affine $m_0 \in D_{n+1}$ (`span2_mul_eq_uv`). Next inspect gate 1: $g_1 = (\alpha g_0 + L_1)(\beta g_0 + R_1)$ with $L_1, R_1 \in D_{n+1}$.
- If $\alpha = \beta = 0$: $g_1 = L_1 R_1$, so both linear parts lie in $\operatorname{span}\{u, v\}$, forcing $g_1 \in D_{n+1} + \operatorname{span}\{g_0\}$, contradicting non-redundancy of $g_1$.
- If $\alpha = 1, \beta = 0$ (or symmetrically $\alpha = 0, \beta = 1$): setting $R_1 = 0$ kills $g_1$, so $R_1(x) = c_R + w_R \cdot x$ has linear part $w_R \in \operatorname{span}\{u, v\}$. Over $\mathbb{F}_2$, $(u \cdot x)(v \cdot x)(w_R \cdot x) = \delta \cdot (u \cdot x)(v \cdot x)$ for some $\delta \in \mathbb{F}_2$ (`span2_uv_mul_eq`). Setting $\gamma := c_R + \delta$, we have $(u \cdot x)(v \cdot x) R_1(x) = \gamma (u \cdot x)(v \cdot x) = \gamma g_0(x) + \gamma m_0(x)$, and absorbing the affine part $m_0$ of $g_0$ into the remaining operand $L_1$ yields
  $$g_1(x) = \bigl((u \cdot x)(v \cdot x) + m_0(x) + L_1(x)\bigr) R_1(x) = \gamma g_0(x) + \gamma m_0(x) + \bigl(m_0(x) + L_1(x)\bigr) R_1(x)$$
  (matching `Track13.lean:4180–4199`). Setting the affine form $m_0 + L_1 = 0$ (or $R_1 = 0$) makes $g_1 \in D_{n+1} + \operatorname{span}\{g_0\}$, forcing the linear part of $m_0 + L_1$ into $\operatorname{span}\{u, v\}$ as well; hence $(m_0 + L_1) R_1 \in D_{n+1} + \operatorname{span}\{g_0\}$ and $g_1 \in D_{n+1} + \operatorname{span}\{g_0\}$, contradiction.
- If $\alpha = \beta = 1$: over $\mathbb{F}_2$, $(g_0 + L_1)(g_0 + R_1) = (g_0 + L_1)(1 + L_1 + R_1)$, reducing to the previous case. Contradiction! $\square$

### Lemma 1.2 (`circuit_elim_subspace` — Multi-Variable Nonlinear Subspace Elimination)
*(Generalizes the nonlinear variable-substitution step in Lemma 1 of Yuki Obuchi's `F2MM₂ = 7` proof to multi-variable subspace elimination while retaining substituted outputs.)*

Let $F : \mathbb{F}_2^{n + r} \to \mathbb{F}_2^m$ depend affinely on $z \in \mathbb{F}_2^r$:
$$F_j(x, z) = F_{0, j}(x) + \sum_{t = 0}^{r - 1} z_t T_{j, t}(x)$$
and satisfy the directional nondegeneracy condition that for every $v \in \mathbb{F}_2^r \setminus \{0\}$, some output $j_0$ has non-constant directional derivative $x \mapsto \sum_t v_t T_{j_0, t}(x)$ on $\mathbb{F}_2^n$. Then for every circuit $C$ computing $F$: $r \le C.\mathrm{mcSize}$, and there exist $f : \mathbb{F}_2^n \to \mathbb{F}_2^r$ and a circuit $C'$ of size $C.\mathrm{mcSize} - r$ computing the possibly nonlinear graph restriction $x \mapsto F(x, f(x))$.

*Proof.* By induction on $r$. For $r = r' + 1$: by directional nondegeneracy, at least one gate must depend on $z$; let $t_0$ be the **first** such gate, with an operand having nonzero $z$-coefficient vector $w_z \in \mathbb{F}_2^{r'+1} \setminus \{0\}$. Apply an invertible linear shear `zShearLin` on $\mathbb{F}_2^{r'+1}$ sending $w_z \mapsto e_{r'}$. Because no gate before $t_0$ depends on $z$, that operand of gate $t_0$ is $z_{r'} + p_1(x)$ where $p_1(x)$ is an affine combination of $x$ and earlier $x$-only gates. Substituting $z_{r'} = p_1(x)$ annihilates gate $t_0$ and eliminates one AND gate (`substLastAndDrop`), while preserving affine dependence and directional nondegeneracy in the remaining $r'$ variables of $z$. Apply the induction hypothesis! $\square$

---

## 3. Unit-and-Swap Subgroup (Order `128`) & 12-Orbit Reduction (Section 4.1)

Define three families of invertible linear maps on $\mathbb{F}_2^8$:
- `swapAB`: $(a, b) \mapsto (b, a)$ (fixes `truncMul4`).
- `mulUnitA p₁ p₂ p₃`: $a(t) \mapsto (1 + p_1 t + p_2 t^2 + p_3 t^3) a(t) \bmod t^4$, $b$ fixed (`8` elements); inverse is `mulUnitA p₁ (p₁ + p₂) (p₁ + p₃)`, and outputs transform by an invertible lower-triangular matrix (`circuit_lin_outputs`).
- `mulUnitB p₁ p₂ p₃ := swapAB ∘ mulUnitA p₁ p₂ p₃ ∘ swapAB` (`8` elements).

Together these generate the unit-and-swap subgroup of order $2 \cdot 8^2 = 128$. All elements preserve: (i) circuit `mcSize`, (ii) orthogonality $w \cdot (\Phi v) = (\Phi^* w) \cdot v$, and (iii) whether a dual vector $w$ has nonzero $(a_3, b_3)$-support (`w 3 = 1 ∨ w 7 = 1`).

**Theorem (`trunc4_orbit_normalize`):** Every non-exceptional dual vector $w \in \mathbb{F}_2^8 \setminus \operatorname{span}\{e_0, e_4\}$ (all $252$ such normals) is sent by an explicit composition $\Phi$ of at most one `swapAB`, one `mulUnitA`, and one `mulUnitB` to one of **$3 + 4 + 5 = 12$ canonical representatives**:
- **3 `a₁`-orbits (12 normals):** `a₁`, `a₁ + b₀`, `a₁ + b₁`.
- **4 `a₂`-orbits (48 normals):** `a₂`, `a₂ + b₀`, `a₂ + b₁`, `a₂ + b₂`.
- **5 `a₃`-orbits (192 normals):** `a₃`, `a₃ + b₀`, `a₃ + b₁`, `a₃ + b₂`, `a₃ + b₃`.

---

## 4. `MC ≥ 7` on All 3 `a₁`-Orbits & `MC ≥ 6` on `a₁ ∩ a₃` (Section 2)

- **Type I (`a₁ = β b₀`, $\beta \in \mathbb{F}_2$):** Partition variables into $x = (a_0, a_2, b_0, b_1) \in \mathbb{F}_2^4$ and $z = (b_2, b_3, a_3) \in \mathbb{F}_2^3$. On $a_1 = \beta b_0$:
  $$c_0 = a_0 b_0, \quad c_1 = a_0 b_1 + \beta b_0^2, \quad c_2 = a_2 b_0 + \beta b_0 b_1 + a_0 b_2, \quad c_3 = a_2 b_1 + \beta b_0 b_2 + a_0 b_3 + b_0 a_3.$$
  Thus `truncMul4` is affine in $z = (b_2, b_3, a_3)$ with non-degenerate coefficients $T_{2,0} = a_0$, $T_{3,0} = \beta b_0$, $T_{3,1} = a_0$, $T_{3,2} = b_0$ (all other $T_{j,t} = 0$). Applying `circuit_elim_subspace` ($r = 3$) eliminates 3 gates and yields a circuit $C'$ on $\mathbb{F}_2^4$ computing $(c_0, c_1, c_2, c_3)$ at $z = (f_0(x), f_1(x), f_2(x))$; crucially, the $\beta b_0 b_2$ contribution to $c_3$ becomes $\beta b_0 f_0(x)$ and is absorbed into the substituted $a_3$-variable via $b_0(\beta f_0(x) + f_2(x))$. Evaluating polar forms at $(a_2, b_1)$, $(a_2, b_0)$, $(a_0, b_1)$, $(a_0, b_0)$ certifies 4-dimensional linear independence modulo $D_4$ for *arbitrary* nonlinear $f : \mathbb{F}_2^4 \to \mathbb{F}_2^3$ (`a1_type1_indep_mod_affine`). By `mcSize_ge_of_indep_mod_affine`, $C'.\mathrm{mcSize} \ge 4$, hence $C.\mathrm{mcSize} \ge 7$ (`mc_trunc4_a1_type1_ge_7`).
- **Type II (`a₁ = b₁`):** Change coordinates $a_2 = w_2 + b_2$, partitioning into $x = (a_0, w_2, b_0, b_1)$ and $z = (b_2, b_3, a_3)$. Again `truncMul4` is affine in $z$ (`b₂` enters $c_2$ via $(a_0 + b_0) b_2$ and cancels in $c_3$ since $b_1 b_2 + b_2 b_1 = 0$). Eliminating $r = 3$ gates leaves 4 outputs independent mod $D_4$ for arbitrary $f$ (`a1_type2_indep_mod_affine`), yielding `MC ≥ 7` (`mc_trunc4_a1_type2_ge_7`).
- **Codimension-2 (`a₁ ∩ a₃`):** Intersecting any `a₁`-rep with any hyperplane $\alpha a_3 + \gamma b_3 = L(a_0 \dots b_2)$ where $(\alpha, \gamma) \neq (0, 0)$ leaves $r = 2$ free linear variables, eliminating 2 gates and applying the exact same 4-output independence lemma $\implies$ **`MC ≥ 6`** (`mc_trunc4_a1_type1_inter_a3_ge_6`, `mc_trunc4_a1_type2_inter_a3_ge_6`).

---

## 5. `MC ≥ 7` on All 4 `a₂`-Orbits & `MC ≥ 6` on `a₂ ∩ a₃` (Section 3)

On any `a₂`-rep $a_2 = L_{\mathrm{opt}}(a_0, a_1, b_0, b_1, b_2) \in \{0, b_0, b_1, b_2\}$, `truncMul4` is affine in $z = (b_3, a_3)$ with $c_3 = c_{3,\mathrm{base}}(x) + a_0 b_3 + b_0 a_3$. Applying `circuit_elim_subspace` with $r = 2$ (or $r = 1$ on `a₂ ∩ a₃`) reduces both `mc_trunc4_a2_ge_7` and `mc_trunc4_a2_inter_a3_ge_6` to:

### Theorem 3A (`no_4and_a2_subproblem`)
For every $\mathrm{opt} \in \mathrm{Fin}\ 4$ and *arbitrary* (possibly non-quadratic!) $f_1, f_2 : \mathbb{F}_2^5 \to \mathbb{F}_2$, no unrestricted 4-AND circuit computes
$$F = (c_0, c_1, c_2, \tilde{c}_3), \qquad \tilde{c}_3(x) = a_1 b_2 + L_{\mathrm{opt}}(x) b_1 + a_0 f_1(x) + b_0 f_2(x).$$

*Proof.* First, `a2SubMap_indep_mod_affine` proves $F_0, \dots, F_3$ are linearly independent mod $D_5$, so any circuit has size $\ge 4$; assume size $= 4$.

**Analytic Rank-2 Span Obstruction (`a2_pf4_linear_eq`, `a2_rk2_mask_hyperplane`, `a2_no_4_rk2_span`, incorporating Astra-6.3's simplification):**
Let $M_0 = \operatorname{polarMat}(c_0)$, $M_1 = \operatorname{polarMat}(c_1)$, $M_2 = \operatorname{polarMat}(c_2)$, and let $M_3$ be any alternating 5×5 matrix satisfying $M_{3,13} = 0$ and $M_{3,14} = 1$ (which holds for $\operatorname{polarMat}(q)$ whenever a quadratic $q$ agrees with $c_{3,\mathrm{base}} + \text{affine}$ on $\{a_0 = b_0 = 0\}$; no condition on $M_{3,34}$ is even needed!). We claim every mask $(a, b, c, d) \in \mathbb{F}_2^4$ for which $N = a M_0 + b M_1 + c M_2 + d M_3$ has $\operatorname{rank}(N) \le 2$ satisfies the explicit linear equation
$$b + (1 + M_{3,04})\,c + (M_{3,03} + M_{3,01} M_{3,34})\,d = 0.$$
- If $d = 0$, `a2_span3_rk2_eq` forces $b = c = 0$, so the relation holds.
- If $d = 1$, our 4×4 Pfaffian rank-4 certifier `pf4_eq_one_imp_rank_ge_4` forces $\operatorname{pf}_4(N; 0, 1, 3, 4) = 0$. Expanding directly using $M_{3,13} = 0$, $M_{3,14} = 1$, and $c^2 = c$ over $\mathbb{F}_2$ (`a2_pf4_linear_eq`) gives
  $$0 = \operatorname{pf}_4(N; 0, 1, 3, 4) = M_{3,01} M_{3,34} + (b + M_{3,03}) + (c + M_{3,04}) c = b + (1 + M_{3,04}) c + (M_{3,03} + M_{3,01} M_{3,34}).$$

Since the linear functional $v_z = (0, 1, 1 + M_{3,04}, M_{3,03} + M_{3,01} M_{3,34})$ has coefficient $1$ at $b$ (hence $v_z \neq 0$), and $M_0, M_1, M_2, M_3$ are linearly independent, any four rank-$\le 2$ matrices $W_0, \dots, W_3$ whose span contains $M_0, \dots, M_3$ must span the exact same 4D space—forcing every $W_t$ to have coefficient vector in $\ker(v_z)$, contradicting $v_z \neq 0$ (`a2_no_4_rk2_span`)!

**Case 1 — Hole #1 (`no_4and_a2_hole1`, $\tilde{c}_3$ is quadratic):** By `zero_slack_rigidity` (`outDim F = 4`), `HasDepth1QMC F 4` holds, giving 4 wedge matrices of rank $\le 2$ spanning $\operatorname{polarMat}(F_0 \dots F_3)$, contradicting `a2_no_4_rk2_span`.

**Case 2 — Hole #2 (`no_4and_a2_hole2`, $\tilde{c}_3$ is NOT quadratic):**
Let $S = \operatorname{wireSpan}(C, 4) = D_5 + \operatorname{span}\{F_0, F_1, F_2, F_3\}$ and $Q$ be the quadratic subspace.
1. $S \cap Q = D_5 + \operatorname{span}\{c_0, c_1, c_2\}$, whose unique rank-$\le 2$ nonzero element mod $D_5$ is $c_0 = a_0 b_0$ (`a2_span3_rk2_eq`, via two explicit `pf4` minors `(0,1,3,4)` and `(0,1,2,3)`).
2. Gate 0 is quadratic of rank $\le 2$ and non-affine, so $h_0 = c_0 + m_0$ ($m_0 \in D_5$).
3. Gate 1 cannot be quadratic (else `deg2_product_polar_rank_le_2` produces a rank-$\le 2$ combination in $S \cap Q$, forcing $h_1 \in D_5 + \operatorname{span}\{h_0\}$, contradicting linear independence of $\pi h_0 \dots \pi h_3$). Using $(h_0 + P_1)(h_0 + Q_1) = (h_0 + P_1)(1 + P_1 + Q_1)$ over $\mathbb{F}_2$, write
   $$h_1 = (h_0 + P) Q = a_0 b_0 Q + q_*, \qquad q_* := (m_0 + P) Q, \quad \operatorname{quadRank}(q_*) \le 2.$$
   Since $h_1 \notin Q$, the affine form $Q$ depends on at least one of $a_1, b_1, b_2$; an explicit involution pairing (`biasSum_a2C0_mul_aff`) gives $\operatorname{biasSum}(h_1 + q_*) = \operatorname{biasSum}(a_0 b_0 Q) = 24$, hence $2|\operatorname{biasSum}(h_1 + q_*)| = 48 > 32 = 2^5$. *(This strict-bias collision mechanism overlaps substantially with Yu Yoshimuta's light-representative / single-high-degree-direction argument; see also the shorter paper-exposition variant noted in Astra-6.3's referee appendix.)*
4. Since $S \cap Q$ has codimension 1 in $S$, every $g \in S$ has either $g \in Q$ or $g + h_1 \in Q$.
5. Gate 2 cannot use $h_1$ in its inputs (else `nested_depth2_all_variants` yields a rank-$\le 2$ element of $S \cap Q$, forcing $h_2 \in D_5 + \operatorname{span}\{h_0, h_1\}$, contradiction) and cannot be quadratic (`deg2_product_polar_rank_le_2`). Thus $q_2 := h_2 + h_1 \in S \cap Q$, and `strict_bias_colliding_rank_le_2` produces $\alpha_2'$ with $\operatorname{quadRank}(q_* + q_2 + \alpha_2' c_0) \le 2$.
6. **Gate 3 (with basis change $q_2 = h_2 + h_1$):** Because $q_2 = h_2 + h_1 \in S \cap Q$, the wire span before gate 3 rewrites as
   $$\operatorname{wireSpan}(C, 3) = D_5 + \operatorname{span}\{h_0, h_1, h_2\} = D_5 + \operatorname{span}\{h_0, h_1, q_2\}$$
   (via $c_1 h_1 + c_2 h_2 = (c_1 + c_2) h_1 + c_2 q_2$, matching `Track13.lean:6647–6679`). Thus gate 3's two operands have the form $\alpha_3 h_1 + P_3$ and $\beta_3 h_1 + Q_3$ with $P_3, Q_3 \in D_5 + \operatorname{span}\{h_0, q_2\} \subseteq S \cap Q$ (note that an operand using $h_1 + h_2 = q_2$ has $\alpha_3 = 0$ and is legal and quadratic!). By `nested_depth2_all_variants`, $(\alpha_3, \beta_3) = (0, 0)$ is forced—so both operands lie in $D_5 + \operatorname{span}\{h_0, q_2\}$—and gate 3 cannot be quadratic (`deg2_product_polar_rank_le_2`). Hence $q_3 := h_3 + h_1 \in S \cap Q$, and `strict_bias_colliding_rank_le_2` produces $\alpha_3', \beta_3'$ with $\operatorname{quadRank}(q_* + q_3 + \beta_3' q_2 + \alpha_3' c_0) \le 2$.
7. Since $\tilde{c}_3 + h_1 \in S \cap Q$, write $\tilde{c}_3 + h_1 = d_F + u$ ($d_F \in D_5$, $u \in \operatorname{span}\{c_0, c_1, c_2\}$) and set $q' := q_* + u$. On $\{a_0 = b_0 = 0\}$, $q' + d_F = \tilde{c}_3 = c_{3,\mathrm{base}}$ (so $\operatorname{polarMat}(q')$ has entries $(1,3) = 0$ and $(1,4) = 1$), AND the four rank-$\le 2$ matrices
   $$W_0 = \operatorname{polarMat}(c_0), \; W_1 = \operatorname{polarMat}(q_*), \; W_2 = \operatorname{polarMat}(q_* + q_2 + \alpha_2' c_0), \; W_3 = \operatorname{polarMat}(q_* + q_3 + \beta_3' q_2 + \alpha_3' c_0)$$
   span $(\operatorname{polarMat}(c_0), \operatorname{polarMat}(c_1), \operatorname{polarMat}(c_2), \operatorname{polarMat}(q'))$—contradicting `a2_no_4_rk2_span`! $\square$

---

## 6. Analytic Resolution of All 5 `a₃`-Orbits (`MC ≥ 7`) (Section 4.2)

Fix any `a₃`-orbit representative `repA3 r` ($r \in \mathrm{Fin}\ 5$), embedded via `embedA3 r` on $v = (a_0, a_1, a_2, b_0, b_1, b_2, b_3) \in \mathbb{F}_2^7$. Let $K = \{w \cdot v = 0\}$ be any inner hyperplane outside $\operatorname{span}\{e_0, e_3\}$ (`a₀, b₀`), giving $5 \times 124 = 620$ `(outer representative, inner normal)` pairs (some pairs share the same ambient 6D subspace, e.g., $a_3 = b_3 = 0$ lies on both $a_3 = 0$ and $a_3 = b_3$).

- **Case $w_6 = 0$ (300 pairs):** Lift $w$ to $w_2 = (w_0, w_1, w_2, 0, w_3, w_4, w_5, 0) \in \mathbb{F}_2^8$. Then $w_2$ has zero $(a_3, b_3)$-support and lies outside $\operatorname{span}\{e_0, e_4\}$ (explicitly excluding the 3 exceptional directions $\{a_0, b_0, a_0 + b_0\}$), while `repA3 r` has nonzero $(a_3, b_3)$-support. Theorem `mc_trunc4_a3_inter_non_a3_ge_6` applies `trunc4_orbit_normalize` to $w_2$, sending it to one of the 7 `a₁`/`a₂` reps while preserving `repA3 r`'s nonzero $(a_3, b_3)$-support, and invokes Theorems 2C / 3C $\implies$ **`MC ≥ 6`**.
- **Case $w_6 = 1$ (320 pairs):** Solving $b_3 = k \cdot x$ on $x = (a_0, a_1, a_2, b_0, b_1, b_2) \in \mathbb{F}_2^6$ gives a quadratic 4-output map $F : \mathbb{F}_2^6 \to \mathbb{F}_2^4$ with $\operatorname{outDim}(F) = 4$. Crucially, **independently of both $r$ and $k$**:
  1. $c_0 = a_0 b_0$ is the **unique** nonzero linear combination of rank $\le 2$: every mask with $c_3 = 1$ has $\mathrm{pf}_4(1, 2, 4, 5) = 1$ (since $a_0 = b_0 = 0$ on $\{1, 2, 4, 5\}$, killing $a_0 b_3$ and $a_3 b_0$), every mask with $c_3 = 0, c_2 = 1$ has $\mathrm{pf}_4(0, 1, 4, 5) = 1$, and every mask with $c_3 = c_2 = 0, c_1 = 1$ has $\mathrm{pf}_4(0, 1, 3, 4) = 1$.
  2. All four combinations $c_2, c_2 + c_0, c_2 + c_1, c_2 + c_1 + c_0$ have **exact polar rank $6$** (certified by explicit 6×6 inverse `trunc4_c2_rk6_inv`).
  3. **Bridge to the $\mathbb{F}_2^5$ parity obstruction (`not_qmc5_of_condA` + `ker5_no_condA`):** Suppose `HasDepth1QMC F 5` held, giving 5 rank-$\le 2$ wedge matrices $W_0, \dots, W_4$ spanning $\operatorname{polarMat}(F_j) = \sum_{t=0}^4 B_{j,t} W_t$. Define the linear coefficient map $L : \mathbb{F}_2^4 \to \mathbb{F}_2^5$ by $(L c)_t = \sum_j c_j B_{j,t}$, so $\sum_j c_j \operatorname{polarMat}(F_j) = \sum_t (L c)_t W_t$. Linear independence of $\operatorname{polarMat}(F_0 \dots F_3)$ forces $L$ to be **injective**, so $\operatorname{im}(L)$ is a 4D subspace $\ker(p \cdot -)$ for a nonzero $p \in \mathbb{F}_2^5$. By rank subadditivity,
     $$\operatorname{rank}\!\Bigl(\sum_{j=0}^3 c_j \operatorname{polarMat}(F_j)\Bigr) = \operatorname{rank}\!\Bigl(\sum_{t=0}^4 (L c)_t W_t\Bigr) \le \sum_{t : (L c)_t = 1} \operatorname{rank}(W_t) \le 2\,\operatorname{wt}(L c).$$
     Therefore every weight-1 vector $e_i \in \ker(p)$ (i.e., $p_i = 0$) corresponds to a nonzero rank-$\le 2$ combination and must equal $u := L(c_0)$, while the two distinct cosets $\{x, x + u\} = \{L(a), L(a + c_0)\}$ and $\{y, y + u\} = \{L(b), L(b + c_0)\}$ (for $a = (0,0,1,0)$, $b = (0,1,1,0)$) have rank $\ge 6$, hence Hamming weight $\ge 3$! By `ker5_no_condA`, no $\ker(p) \subset \mathbb{F}_2^5$ admits such $(u, x, y)$: if $p_{i_0} = 0$ then $u = e_{i_0}$ is unique and every weight-$\ge 3$ coset $\{z, z + e_{i_0}\}$ forces $z_j = 1$ for all $j \neq i_0$ (leaving only one coset); if $p = \mathbf{1}$ then $\operatorname{wt} \ge 3$ in $\ker(\mathbf{1})$ forces $\operatorname{wt} = 4$, and four distinct weight-4 vectors in $\mathbb{F}_2^5$ cannot form an additive square (`no_four_wt4_square`).
  4. Therefore `¬ HasDepth1QMC F 5`, and `slack1_rigidity_d_le_4` yields **`MC ≥ 6`** (`mc_trunc4_a3_inter_k6_ge_6`).

Applying `circuit_collapse_outside_span2` at $k = 6$ on $\mathbb{F}_2^7$ with $(u, v) = (e_0, e_3)$ yields **`MC ≥ 7`** on all 5 `a₃`-orbits (`mc_trunc4_a3_ge_7`).

---

## 7. Closing `MC(TruncMul₄) = MC(CycMul₄) = 8` (Section 5)

1. For every non-exceptional hyperplane $H$ of $\mathbb{F}_2^8$ orthogonal to $w \notin \operatorname{span}\{e_0, e_4\}$ (all $252$ such normals), `circuit_drop_shift_of_isQuad` drops any affine shift, `trunc4_orbit_normalize` maps $w$ to one of the 12 representatives (`3 a₁ + 4 a₂ + 5 a₃`), and Theorems 2A, 2B, 3B, 4C give **`MC(TruncMul₄|_H) ≥ 7`**.
2. Applying `circuit_collapse_outside_span2` at $k = 7$ on $\mathbb{F}_2^8$ with $(u, v) = (e_0, e_4)$ handles the 3 remaining exceptional directions $\{a_0, b_0, a_0 + b_0\}$ and proves **`mc_truncMul4_ge_8`: `∀ C : MCCircuit 8 4, C.computes truncMul4 → 8 ≤ C.mcSize`**. *(Track 13 does not formalize exact MCs of individual hyperplane restrictions; note for instance that `a₀ = 0` collapses to `t · TruncMul₃` plus a dummy input, which has `MC = 5`.)*
3. The explicit involutive $\mathbb{F}_2$-linear coordinate change `truncToCyc` (corresponding to $t = x + 1$ on both 4-coordinate blocks, with the exact multiplication identity `truncMul4_eq_cycMul4_comp`) pulls any circuit for `cycMul4` back to a circuit of identical `mcSize` for `truncMul4`, proving **`mc_cycMul4_ge_8`: `∀ C : MCCircuit 8 4, C.computes cycMul4 → 8 ≤ C.mcSize`**. $\blacksquare$
