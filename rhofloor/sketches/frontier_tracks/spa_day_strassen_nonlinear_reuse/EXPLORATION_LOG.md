# Spa Day Exploration Log: Unrestricted Boolean Nonlinear Reuse vs. Bilinear & Quadratic Complexity over $\mathbb{F}_2$

**Date:** 2026-12-13  
**Workspace:** `/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/spa_day_strassen_nonlinear_reuse/`  
**Lean 4 Formalization:** `/home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/SpaDay.lean` (5,961 lines; verified with `lake env lean`, exit code `0`, zero errors, zero warnings, zero `sorry`, zero `native_decide`; all audited theorems depend strictly on `[propext, Classical.choice, Quot.sound]`).

---

## 1. Honest Literature Attribution & Positioning

Before presenting our derivations and Lean 4 formalization, we map our results transparently against prior work on multiplicative complexity (`MC`), depth-1 quadratic complexity (`qMC`), and bilinear tensor rank (`R`) over $\mathbb{F}_2$:

### 1.1 Background & Prior Unrestricted/Quadratic Complexity Results
- **Quadratic complexity background:** Mirwald–Schnorr (1992) (quadratic forms & bilinear complexity over $\mathbb{F}_2$); Boyar–Find (`arXiv:1407.6169`) (multiplicative complexity of quadratic Boolean functions and circuit lower bounds).
- **Full polynomial multiplication:** Gregory Morse (`arXiv:2608.30238`, 2026) settles unrestricted `MC(Mul_3) = 6` and `MC(Mul_4) = 9` over $\mathbb{F}_2$.
- **Bilinear tensor ranks of our natural targets:**
  - **Wang (2026, `arXiv:2603.07280`, Tables 5–6)** gives the bilinear ranks over $\mathbb{F}_2$ of `TruncMul_3` ($R = 5$), `TruncMul_4` ($R = 8$), and `CycMul_4` ($R = 8$).
  - **"On the Tensor Rank of the $3 \times 3$ Permanent and Determinant"** (*Electronic Journal of Linear Algebra*) establishes the characteristic-2 rank-5 determinant tensor underlying `Cross_3` ($R = 5$).
- **Matrix multiplication & `GF(16)`:**
  - `MC(F2MM_2) = 7` was originally settled by **Vaibhav Tulsyan**, with an existing computer-free hand proof by **Yuki Obuchi** (`ObuchiYuki/small-open-problems/matmul-2x2-and-count-7-hand-proof`).
  - `MC(F2MM_{2,2,c}) = 3c + 1` (so `<2,2,3> = 10 < R = 11` already at depth 1 via a commutative Waksman-style circuit, which we also independently rediscovered) is settled in `ObuchiYuki/small-open-problems/matmul-2x2-by-2xc-and-count`.
  - `MC(GF(16)) = 9` is settled in `ObuchiYuki/small-open-problems/gf16-multiplication-and-count-9`.

### 1.2 Exact Correspondence with Yuki Obuchi's Structural Rigidity Theorems
We explicitly **do not** claim priority for discovering the structural rigidity theorems or the slack thresholds below. Our contribution in Sections 1–4 of `SpaDay.lean` is an **independent, self-contained Lean 4 formalization** together with **alternative elementary Fourier/Weyl-squaring derivations** (see especially `aff_mul_quad_strict_bias` and `rank_le_2_product_strict_bias`). The exact correspondence with Yuki Obuchi's prior work is:

| Theorem in `SpaDay.lean` | Prior Literature Counterpart |
|---|---|
| `deg2_product_polar_rank_le_2` | Yuki Obuchi's explicit product lemma |
| `mc_deg2_eq_qmc` (`MC_{deg ≤ 2} = qMC`) | Yuki Obuchi's **Lemma F** (`ObuchiYuki/small-open-problems/problems/quadratic-maps-and-count-below-one-level/README.md`, L68–82; `ObuchiYuki/quadratic-mc-gap/PROOF.md §6`) |
| `zero_slack_rigidity` (`MC ≤ d → qMC ≤ d`) | Immediate consequence of existing dimension accounting & flattening |
| `no_rank2_slack1_rigidity` (`MC ≤ d + 1 → qMC ≤ d + 1`, no rank-2) | Exact match to Yuki Obuchi's **Lemma R** (`ObuchiYuki/small-open-problems/.../README.md`) |
| `nested_depth2_all_variants`, `two_product_sum_polar_rank_le_4` | Substantial overlap with Obuchi's rank-one budget results (`ObuchiYuki/math/research/mul5/small-budget/STRUCTURE.md`, `rank-one-budget/CLAIMS.md`, `TRANSFER.md`) |
| `slack1_rigidity_d_le_4` (`d ≤ 4, MC ≤ d + 1 → qMC ≤ d + 1`) | Implied by Obuchi's stronger **5-AND transfer theorem** (whose one-higher-degree-direction argument is analytical in `STRUCTURE.md`) |
| `aff_mul_quad_strict_bias`, `rank_le_2_product_strict_bias`, `strict_bias_colliding_rank_le_2` | Closely parallels Obuchi's **light-representative** mechanism (our Fourier/Weyl-squaring formulation of `aff_mul_quad_strict_bias` is a clean, self-contained alternative derivation) |

### 1.3 Corrected Exact Threshold Table for `MC < qMC` Separations (Crediting Obuchi's Witnesses)
Let $d = \operatorname{outDim}(F) = \dim(\operatorname{span}(\operatorname{polarMat} \circ F))$ and $\text{slack} = \operatorname{MC}(F) - d$.

| Class of Quadratic Maps $F$ over $\mathbb{F}_2$ | Smallest Separating Slack (`MC < qMC`) | Rigidity Lower Bound | Separating Witness (Yuki Obuchi) |
|---|---:|---|---|
| **Arbitrary quadratic maps** | **1** (attained at $d = 5$) | `zero_slack_rigidity` (`slack = 0` impossible) | **Obuchi's 6-variable `F_5`** (`ObuchiYuki/quadratic-mc-gap`): `d = 5, MC = 6 < qMC = 7` |
| **No-rank-2 quadratic maps** | **2** | **Obuchi's Lemma R** / our `no_rank2_slack1_rigidity` (`slack = 1` impossible for all $d$) | **Obuchi's 8-variable no-rank-2 map** (`ObuchiYuki/small-open-problems`): `MC = 7 < qMC = 8` |
| **Quadratic maps with $d \le 4$** | **2** (attained at $d = 4$) | **Obuchi's 5-AND transfer** / our `slack1_rigidity_d_le_4` (`slack = 1` impossible for $d \le 4$) | **Obuchi's 4-output separation** (`ObuchiYuki/math/research/mul5/four-output-gap/README.md`) |

*(Note: Because Obuchi's `F_5` already separates `MC = 6 < qMC = 7` at `d = 5` with slack 1, general slack-1 rigidity for $d \ge 5$ is **FALSE** — `d ≤ 4` in `slack1_rigidity_d_le_4` is literally sharp in $d$!)*

### 1.4 What Is Provisionally New / Distinctly Contributed Here
1. **Independent, self-contained Lean 4 formalization (`SpaDay.lean`)** of the entire pipeline from definitions of `MCCircuit` and `polarMat` through Weyl-squaring Dickson bias, Fourier collapse, rigidity theorems, hyperplane restriction, and exact unrestricted lower bounds—strictly within `[propext, Classical.choice, Quot.sound]` with zero `sorry` and zero `native_decide`.
2. **Alternative elementary Fourier/Weyl-squaring derivations** (all four collapse laws derived from `2χ(ab) = 1 + χ(a) + χ(b) - χ(a+b)` and `S(f)^2 · 2^(quadRank f) ≤ 2^(2n)`, including the general `aff_mul_quad_strict_bias` lemma via Halfspace Parseval).
3. **Provisionally new exact unrestricted Boolean MC theorems (Lean 4-verified):**
   - **`MC(TruncMul_3) = 5`** (`mc_truncMul3_le_5` & `mc_truncMul3_ge_5`) — upgrades the known bilinear rank `5` (Wang 2026) to unrestricted Boolean XOR–AND circuits.
   - **`MC(Cross_3) = 5`** (`mc_cross3_le_5` & `mc_cross3_ge_5`) — upgrades the known characteristic-2 rank-5 determinant tensor (ELA) to unrestricted Boolean XOR–AND circuits.
   *(No directly matching prior unrestricted Boolean MC proofs for `TruncMul_3` or `Cross_3` were found in the checked literature; provisional priority.)*
4. **Self-contained Lean 4 formalization of unrestricted `MC(F2MM_2) = 7`** (`mc_f2mm2_le_7` & `mc_f2mm2_ge_7`), avoiding external exhaustive search (using only small kernel-reduced finite `decide` checks over $\mathbb{F}_2^4$/$\mathbb{F}_2^5$ alongside hyperplane restriction, `slack1_rigidity_d_le_4`, 5-case parity check, and `no_three_wedges_span_two_pairings`).
5. **Provisionally new exact depth-1 quadratic complexity `qMC(TruncMul_4) = qMC(CycMul_4) = 8`** (combining Lean-verified depth-1 upper bounds `mc_truncMul4_le_8` / `mc_cycMul4_le_8` with the exhaustive C++ lower bound `exact_trunc4.cpp`, upgrading Wang 2026's bilinear rank `8` to arbitrary commutative depth-1 quadratic circuits).

---

## 2. The Four Elementary Fourier-Collapse Laws (Lean 4-Verified)

Everything in Sections 1–4 of `SpaDay.lean` grows out of two elementary facts over $\mathbb{F}_2$ (with $\chi(z) = (-1)^z \in \mathbb{Z}$ and $S(f) = \sum_{x \in \mathbb{F}_2^n} \chi(f(x))$):
1. **2-input Fourier identity (`two_mul_chi_mul`):** $2\chi(ab) = 1 + \chi(a) + \chi(b) - \chi(a+b)$.
2. **Weyl-squaring Dickson bias bound (`biasSum_sq_mul_two_pow_quadRank_le`):** for any quadratic $f$,
   $$S(f)^2 \cdot 2^{\operatorname{quadRank}(f)} \le 2^{2n}.$$
   In particular, $\operatorname{quadRank}(f) \ge 4 \implies 4|S(f)| \le 2^n$, and $\operatorname{quadRank}(f) \ge 6 \implies 8|S(f)| \le 2^n$.

From these we derive:
1. **`deg2_product_polar_rank_le_2` (the $1 < 2$ law):** If $A, B, AB$ are quadratic, then $\exists\, a, b \in \mathbb{F}_2,\; \operatorname{quadRank}(AB + aA + bB) \le 2$. Yields **`mc_deg2_eq_qmc`** (Obuchi Lemma F).
2. **`nested_depth2_polar_rank_le_2` & `nested_depth2_all_variants` (the $\frac{3}{4} < 1$ law):** If $P_1, Q_1, P_2, Q_2$ are quadratic, $h = P_1 Q_1$, $(\alpha,\beta) \neq (0,0)$, and $g = (\alpha h + P_2)(\beta h + Q_2) + \gamma h$ is quadratic, then $\operatorname{quadRank}(g + c_1 P_1 + c_2 Q_1 + c_3 P_2 + c_4 Q_2) \le 2$ for some $c_i \in \mathbb{F}_2$.
3. **`two_product_sum_polar_rank_le_4` (the $\frac{1}{4}$ law):** If $P_1, Q_1, P_2, Q_2$ and $P_1 Q_1 + P_2 Q_2$ are quadratic, then $\operatorname{quadRank}(P_1 Q_1 + P_2 Q_2 + c_1 P_1 + c_2 Q_1 + c_3 P_2 + c_4 Q_2) \le 4$ for some $c_i \in \mathbb{F}_2$. *(Tight: `test_slack1_rigidity.cpp` found 6,289 rank-4 examples on $n = 5$, e.g., $x_3(x_2 x_4 + x_0 + x_4) + x_2(x_3 x_4 + x_0 x_2 + x_1)$.)*
4. **`aff_mul_quad_strict_bias`, `rank_le_2_product_strict_bias`, and `strict_bias_colliding_rank_le_2`:**
   - Every product $L \cdot R$ (affine × arbitrary quadratic) and every product $P \cdot Q$ (rank-$\le 2$ × rank-$\le 2$) admits a quadratic shift $q_*$ with strict $> \frac{1}{2}$ bias: $2|S(PQ + q_*)| > 2^n$ (via Halfspace Parseval `exists_affine_strict_bias_on_halfspace`, 4-shift averaging, and `disjoint_two_flats_linear_dep`).
   - *(Note: The naive guess $q_* \in \{0, P, Q, P+Q\}$ fails in the balanced-independent case — `test_case2_n8.cpp` found 1,142 counterexamples on $n=8$; the true shift is $c_1 c_2 + \alpha A + \beta B$ for intersecting flats and $q_0 + Lm$ for disjoint flats.)*
   - By `strict_bias_colliding_rank_le_2`, any $h$ admitting such a strict-$>1/2$ shift $q_*$ forces every colliding factorization $P_t Q_t + h \in Q_2$ to satisfy $\operatorname{quadRank}(P_t Q_t + h + q_* + a P_t + b Q_t) \le 2$.

Combined with the elementary colspace-intersection killer **`no_three_wedges_span_two_pairings`** and **`circuit_restrict_hyperplane`** + **`rank_comp_affine_eq_of_not_mem_range`**, these yield `slack1_rigidity_d_le_4`, `no_rank2_slack1_rigidity`, `mc_truncMul3_ge_5`, `mc_cross3_ge_5`, and `mc_f2mm2_ge_7`.

---

## 3. Experimental Survey Across Natural Algebraic Maps

All scripts live in `/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/spa_day_strassen_nonlinear_reuse/`.

| Target | $(n, m, d)$ | Distinct Nonzero Polar-Rank Spectrum (Coeff-Vector Counts if $d < m$) | Bilinear $R$ | Depth-1 `qMC` | Unrestricted `MC` | Status & Verification |
|---|---:|---|---:|---:|---:|---|
| `TruncMul_3` ($\mathbb{F}_2[t]/(t^3)$) | $(6, 3, 3)$ | `{2: 1, 4: 2, 6: 4}` | **5** (Wang 2026) | **5** | **5** | **PROVED & LEAN-VERIFIED** (`mc_truncMul3_le_5`, `mc_truncMul3_ge_5`) |
| `Cross_3` ($u \times v$) | $(6, 3, 3)$ | `{4: 7}` (no rank-2) | **5** (ELA) | **5** | **5** | **PROVED & LEAN-VERIFIED** (`mc_cross3_le_5`, `mc_cross3_ge_5`) |
| `F2MM_2` ($2 \times 2$ matmul) | $(8, 4, 4)$ | `{4: 9, 8: 6}` (no rank-2) | **7** (Strassen) | **7** | **7** | **PROVED & LEAN-VERIFIED** (`mc_f2mm2_le_7`, `mc_f2mm2_ge_7`; credit Tulsyan/Obuchi) |
| `TruncMul_4 ≅ CycMul_4` ($\mathbb{F}_2[x]/(x^4+1)$) | $(8, 4, 4)$ | `{2: 1, 4: 2, 6: 4, 8: 8}` | **8** (Wang 2026) | **8** | $\in [6, 8]$ (see §4.2) | `qMC = 8` via **Lean upper bound** (`mc_truncMul4_le_8`, `mc_cycMul4_le_8`) + **C++ exhaustive lower bound** (`exact_trunc4.cpp`). Unrestricted `MC` open on 60 `a_2`/`a_1`-type hyperplanes |
| `F2MM_{2,2,3}` | $(10, 6, 6)$ | — | 11 | **10** | **10** | Credit Obuchi (`3c + 1`); depth-1 commutative Waksman circuit beats $R = 11$ |
| `F2MM_{2,3,2}` | $(12, 4, 4)$ | `{6: 9, 12: 6}` (no rank-2) | 11 | $\le 11$ | $\le 11$ | **OPEN** (tensor transpose of `<2,2,3>`) |
| `Sq_3` ($3 \times 3$ matrix square $A^2$) | $(9, 9, 8)$ | Distinct nonzero: **`{4: 49, 6: 206}`** (coeff vectors over $m=9$: `{0: 1, 4: 98, 6: 412}`, since $\operatorname{tr}(A^2) = \operatorname{tr}(A)$ is linear; no rank-2!) | — | — | $\ge 9$ | **OPEN** (by Obuchi Lemma R / `no_rank2_slack1_rigidity`, any `MC < qMC` gap requires slack $\ge 2$) |
| `Adj_3` ($3 \times 3$ adjugate) | $(9, 9, 9)$ | `{4: 49, 6: 294, 8: 168}` (no rank-2) | — | — | $\ge 10$ | **OPEN** (identical spectrum to derivative polar-rank spectrum of `det_3`) |
| `det_3` ($3 \times 3$ det = perm) | $(9, 1)$ (deg 3) | Derivative spectrum `(rk H, rk D_H det_3)`: `{(1,4): 49, (2,6): 294, (3,8): 168}` | 8 (multilin) | — | **$\le 8$** (lower bound open!) | Verified 8-AND upper bound via `Cross_3` (`5 + 3 = 8`) and verified 6-AND `quad × quad` Schur-complement circuit for `det_3|_{a=1}`: `(e+bd)(i+cg) + (f+cd)(h+bg)`. `det3_hunt.cpp` is heuristic search only (not a lower-bound certificate); unrestricted `MC(det_3)` lower bound remains **OPEN** |

### Explicit Bilinear Witnesses Verified in `SpaDay.lean`
*(Note: In `SpaDay.lean`, `HasDepth1QMC F k` asserts depth-1 quadratic complexity $\le k$ without enforcing separated bilinear operands at the type level; all explicit witnesses below in fact have separated bilinear operands `u` on `a`-inputs and `v` on `b`-inputs.)*
1. **`Cross_3` (`mc_cross3_le_5`, 5 gates):**
   - $p_0 = u_0 v_1$, $p_1 = u_1 v_0$, $p_2 = u_2(v_0 + v_1 + v_2)$, $p_3 = (u_0 + u_1 + u_2)v_2$, $p_4 = (u_0 + u_2)(v_1 + v_2)$
   - $c_0 = p_0 + p_3 + p_4$, $c_1 = p_0 + p_2 + p_4$, $c_2 = p_0 + p_1$.
2. **`TruncMul_4` (`mc_truncMul4_le_8`, 8 gates):**
   - $m_0 = a_0 b_0$, $m_1 = a_2 b_0$, $m_2 = a_3 b_0$, $m_3 = a_0 b_3$, $m_4 = (a_0+a_1)b_2$, $m_5 = a_1(b_1+b_2)$, $m_6 = (a_1+a_2)b_1$, $m_7 = (a_0+a_1+a_2)(b_0+b_1)$
   - $c_0 = m_0$, $c_1 = m_0 + m_1 + m_6 + m_7$, $c_2 = m_1 + m_4 + m_5$, $c_3 = m_2 + m_3 + m_5 + m_6$.
3. **`CycMul_4` (`mc_cycMul4_le_8`, 8 gates):** Obtained from `TruncMul_4` via the $\mathbb{F}_2$-algebra isomorphism $t = x + 1$ ($A_0 = a_0+a_1+a_2+a_3, A_1 = a_1+a_3, A_2 = a_2+a_3, A_3 = a_3$).
4. **`det_3|_{a=1}` (6-AND `quad × quad` circuit, verified in `det3_hunt.cpp`):**
   - $Q = (e + bd)(i + cg) + (f + cd)(h + bg)$ (4 gates for $bd, cd, bg, cg$ plus 2 outer `quad × quad` gates = 6 ANDs, improving on the 7-AND cofactor circuit for the slice $a = 1$).

---

## 4. Detailed Qualification of Computational Results & Honest Walls vs. Fences

### 4.1 Exhaustive C++ Proof of `qMC(TruncMul_4) ≥ 8` (`exact_trunc4.cpp`)
- `exact_trunc4.cpp` runs an **exhaustive general depth-1 quadratic search** (all 10,594 nonzero quotient cosets of the 10,795 rank-2 wedges on $n = 8$ mod `span(TruncMul_4)`):
  - **Case A** (3-plane containing a coset of dimension increase $+2$): all 11 dim-$+2$ cosets checked exhaustively → `0` 7-product covers.
  - **Case B** (3-plane containing a full 2-plane of occupied cosets): all 682,578 full quotient 2-planes checked exhaustively → `0` 7-product covers.
  - **Conclusion:** `qMC(TruncMul_4) ≥ 8` (exhaustive C++ computation), which immediately implies bilinear rank $R(\text{TruncMul}_4) \ge 8$ as well. *(The separate bilinear-only pre-screen at lines 174–201 skips 3-occupied-coset cases; the complete lower bound comes from the exhaustive general quadratic search.)*
- Combined with the Lean-verified depth-1 upper bound `mc_truncMul4_le_8` (`HasDepth1QMC truncMul4 8`), this establishes **`qMC(TruncMul_4) = qMC(CycMul_4) = 8`** (Lean upper bound + C++ exhaustive lower bound).

### 4.2 Hybrid Analysis of Hyperplanes of `TruncMul_4` (Computational + `slack1_rigidity_d_le_4`)
We clarify precisely what our C++ orbit computations establish and what remains open for unrestricted `MC(TruncMul_4)`:
- **`trunc4_orbits.py`:** Under the linear automorphism group `(a, b) ↦ (u·a, v·b)` ($u, v \in (\mathbb{F}_2[t]/(t^4))^\times$) plus swap `(a, b) ↦ (b, a)`, the 255 nonzero linear hyperplanes partition into:
  - 3 trivial hyperplanes `{a_0, b_0, a_0 + b_0}` (where $c_0 = a_0 b_0$ collapses to an affine function — zero on $a_0 = 0$ or $b_0 = 0$, and linear $a_0$ on $a_0 + b_0 = 0$ — so `d` drops to 3),
  - **192 `a_3`-type hyperplanes** (5 orbits: `a_3+b_2` [64], `a_3+b_3` [64], `a_3+b_1` [32], `a_3` [16], `a_3+b_0` [16]),
  - **48 `a_2`-type hyperplanes** (4 orbits), and **12 `a_1`-type hyperplanes** (3 orbits).
- **`trunc4_orbit_qmc.cpp`:** Exhaustively certifies **`qMC(TruncMul_4|_H) ≥ 7`** on all 12 non-trivial orbits (all 252 non-trivial hyperplanes $H$). *(Note: this certifies `qMC ≥ 7`, NOT `qMC = 7`, as we did not supply 7-gate upper witnesses on those hyperplanes.)*
- **Complete hybrid argument that unrestricted `MC(TruncMul_4|_H) ≥ 7` on all 192 `a_3`-type hyperplanes:**
  1. By `check_trunc4_codim2_qmc.cpp`, for each of the 5 `a_3`-type orbit representatives $H$, **124/127** codimension-1 hyperplanes $K \subset H$ satisfy `(outDim = 4, qMC ≥ 6)`. Since polar matrices are translation-invariant (`polarMat_comp_affine`), this covers all 248 corresponding affine hyperplanes of $H$, and by Lean-verified `slack1_rigidity_d_le_4`, every such $K$ has unrestricted **`MC(TruncMul_4|_K) ≥ 6`**. The **only 3** exceptions on all 5 `a_3`-type orbits are the 3 nonzero linear forms in $\operatorname{span}(a_0, b_0)$ (verified directly: `a_0, b_0, a_0 + b_0`).
  2. Suppose an unrestricted 6-AND circuit $C$ computes `TruncMul_4|_H`:
     - **Gate 1 (`g_1 = L_1 R_1`):** If `g_1` is affine, dropping it leaves a 5-AND circuit on $H$ (`d = 4`), so `slack1_rigidity_d_le_4` gives `qMC(H) ≤ 5`, contradicting `qMC(H) ≥ 7`. If either `L_1` or `R_1` has linear part outside $\operatorname{span}(a_0, b_0)$, restricting to `{L_1 = 0}` or `{R_1 = 0}` kills `g_1` and leaves a 5-AND circuit on one of the 124/127 hyperplanes $K$ with `MC(K) ≥ 6`, contradiction. Otherwise both `L_1, R_1` have distinct nonzero linear parts in $\operatorname{span}(a_0, b_0)$, forcing $g_1 = a_0 b_0 + (\text{affine})$.
     - **Gate 2 (`g_2 = (α g_1 + L_2)(β g_1 + R_2)`):** If $\alpha = \beta = 0$, either a factor has linear part outside $\operatorname{span}(a_0, b_0)$ (restrict to kill `g_2` → 5-AND circuit on a `MC ≥ 6` hyperplane, contradiction) or $g_2 \in D + \operatorname{span}(g_1)$ is redundant (drop `g_2` → 5-AND circuit on $H$, contradicting `qMC(H) ≥ 7`). If $(\alpha, \beta) \neq (0, 0)$, using $(a+b)(a+c) = (a+b)(1+b+c)$ when $\alpha = \beta = 1$ (or commutativity), write $g_2 = (g_1 + P) Q$ for affine $P, Q$ on $H$. If $Q$ is constant, $g_2$ is redundant; if $Q$ has linear part outside $\operatorname{span}(a_0, b_0)$, restricting to `{Q = 0}` kills `g_2` on a `MC ≥ 6` hyperplane. Finally, if $Q$ has nonzero linear part in $\operatorname{span}(a_0, b_0)$, then $a_0 b_0 \cdot Q \in \operatorname{span}(0, a_0 b_0)$ (since $a_0 b_0 \cdot a_0 = a_0 b_0$, $a_0 b_0 \cdot b_0 = a_0 b_0$, $a_0 b_0 \cdot (a_0 + b_0) = 0$), so $g_2 = P' Q + \gamma g_1 + (\text{affine})$ for some affine $P'$. Then either $P'$ has linear part outside $\operatorname{span}(a_0, b_0)$ (restricting to `{P' = 0}` makes $g_2 \in D + \operatorname{span}(g_1)$, eliminating `g_2` on a `MC ≥ 6` hyperplane) or $P'$ has linear part in $\operatorname{span}(a_0, b_0)$ (making $g_2 \in D + \operatorname{span}(g_1)$ redundant on $H$). Contradiction in all cases!
  3. **Caveat:** This argument for the 192 `a_3`-type hyperplanes is **hybrid computational + analytical** (relying on `trunc4_orbits.py`, `trunc4_orbit_qmc.cpp`, `check_trunc4_codim2_qmc.cpp`, and `slack1_rigidity_d_le_4`; it is not formalized in Lean).
- **Remaining Open Fence on `TruncMul_4`:** On the remaining **60 `a_2`/`a_1`-type hyperplanes**, `check_trunc4_codim2_qmc.cpp` finds codimension-2 subspaces with `(d = 4, qMC = 5)`, so the simple codimension-2 restriction argument does not rule out a 6-AND circuit on those hyperplanes; and on the **3 `{a_0, b_0, a_0 + b_0}` hyperplanes** (where $c_0$ becomes affine and `d` already drops to 3, so no codimension-2 subspace can retain `d = 4`), gate-1 restriction likewise escapes the `d = 4` sieve. Deciding whether unrestricted `MC(TruncMul_4) = 8` or `< 8` (whether a *natural* ring multiplication beats its exact `qMC = 8`) remains genuinely **OPEN**.

### 4.3 Other Genuine Open Fences
- **Unrestricted `MC(det_3)`:** Verified upper bound is `MC(det_3) ≤ 8` (and `MC(det_3|_{a=1}) ≤ 6` via the `quad × quad` Schur-complement circuit). Lower bounds for full unrestricted `det_3` (and even full depth-2 `lin × quad` decompositions without structural restrictions) remain **OPEN** (`det3_hunt.cpp` is heuristic search only).
- **Natural no-rank-2 algebraic targets:** Exact unrestricted MC of `F2MM_{2,3,2}`, `Sq_3`, and `Adj_3` remain **OPEN**.

---

## 5. Complete Lean 4 Verification Audit

Verified by `lake env lean /home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/SpaDay.lean` (exit code `0`, zero errors, zero warnings, zero `sorry`, zero `native_decide`) and `#print axioms`:
- All 17 headline theorems (`deg2_product_polar_rank_le_2`, `nested_depth2_polar_rank_le_2`, `nested_depth2_all_variants`, `two_product_sum_polar_rank_le_4`, `rank_le_2_product_strict_bias`, `mc_deg2_eq_qmc`, `zero_slack_rigidity`, `no_rank2_slack1_rigidity`, `slack1_rigidity_d_le_4`, `mc_truncMul3_le_5`, `mc_truncMul3_ge_5`, `mc_cross3_le_5`, `mc_cross3_ge_5`, `mc_f2mm2_le_7`, `mc_f2mm2_ge_7`, `mc_truncMul4_le_8`, `mc_cycMul4_le_8`) depend strictly on **`[propext, Classical.choice, Quot.sound]`**.

---

## 6. Inventory of Scripts in This Folder

- `survey_targets.py` — polar-rank spectra (reporting both coefficient-vector counts and distinct nonzero polar classes when $d < m$) and derivative polar-rank spectrum of `det_3` (`{(1,4): 49, (2,6): 294, (3,8): 168}`)
- `qmc_exact.cpp` — exhaustive exact `qMC` / bilinear rank checker (`Cross_3`, `TruncMul_3`, `F2MM_2`)
- `exact_trunc4.cpp` — exhaustive C++ proof that `qMC(TruncMul_4) ≥ 8` (implying `R(TruncMul_4) ≥ 8`)
- `qmc_sa.cpp` — ANF/$\Lambda^2$ simulated annealing that discovered the 8-gate bilinear witness for `TruncMul_4`
- `trunc4_orbits.py`, `trunc4_orbit_qmc.cpp`, `trunc4_codim2.py`, `check_trunc4_codim2_qmc.cpp`, `check_f2mm2_and_a1a2.cpp` — hyperplane & codimension-2 orbit computations for `TruncMul_4` and `F2MM_2`
- `test_slack1_rigidity.cpp`, `test_rk6_diff.cpp`, `test_slack1_full.cpp`, `test_slack1_n8.cpp`, `test_static_qstar.cpp`, `test_case2_n8.cpp` — empirical stress tests of the Fourier-collapse laws and shift conjectures
- `mc_search.cpp`, `anf_sa.cpp`, `det3_hunt.cpp` — heuristic search experiments (`det_3`, `det_3|_{a=1}`, `TruncMul_4`)
