# Proof Exposition: Unrestricted $7 \le \mathrm{MC}(\det_3) \le 8$, Exact $\mathrm{MC}(\det_3|_{a=0}) = 6$, and $\mathrm{MC}(\operatorname{TruncMul}_n)$

This document records the complete mathematical proof as formalized (zero `sorry` outside `Challenge.lean`, zero `native_decide`, zero external C++/SAT dependency) in [`Det3MC7/CircuitModel.lean`](./Det3MC7/CircuitModel.lean), [`Det3MC7/Foundation.lean`](./Det3MC7/Foundation.lean), [`Det3MC7/CubicAndOrbits13.lean`](./Det3MC7/CubicAndOrbits13.lean), [`Det3MC7/Orbit2AndMain.lean`](./Det3MC7/Orbit2AndMain.lean), and [`Solution.lean`](./Solution.lean). As noted explicitly in Part II.3, `mc_truncMul5_ge_10_of_truncMul4` and `mc_truncMul_ge_two_mul_of_truncMul4` are proved inside this standalone package **conditionally** on `h4 : ∀ C : MCCircuit 8 4, C.computes (truncMul 4) → 8 ≤ C.mcSize`.

---

## Circuit Model (`Det3MC7/CircuitModel.lean`)

An unrestricted XOR–AND circuit `MCCircuit n m` of multiplicative size $k$ computes $g_0, \dots, g_{k-1} : \mathbb{F}_2^n \to \mathbb{F}_2$ sequentially via $g_t = L_t \cdot R_t$ where $L_t, R_t \in D_n + \operatorname{span}\{g_0, \dots, g_{t-1}\}$ ($D_n$ being the space of affine Boolean functions), and outputs $m$ elements of $D_n + \operatorname{span}\{g_0, \dots, g_{k-1}\}$. A circuit satisfies `IsDepth1Program` if every gate multiplies two primary-input affine forms; `HasDepth1QMC F k` asserts the existence of such a depth-1 circuit of size $k$ computing $F$.

---

## Part I. Target A — Unrestricted $7 \le \mathrm{MC}(\det_3) \le 8$ and All Three $\mathrm{GL}_3(\mathbb{F}_2) \times \mathrm{GL}_3(\mathbb{F}_2)$ Linear-Mask Orbits

### I.1 Explicit Upper Bounds (`Det3MC7/Foundation.lean`)

- **`mc_det3_le_8` ($\mathrm{MC}(\det_3) \le 8$):** Uses the 5-AND bilinear `Cross₃` circuit on rows 2–3 ($p_1 = dh$, $p_2 = eg$, $p_3 = f(g + h + i)$, $p_4 = (d + e + f)i$, $p_5 = (d + f)(h + i)$; cf. Krishna–Makam 2018, `arXiv:1801.00496`) to span the three $2 \times 2$ cofactors, followed by 3 outer multiplications by $a, b, c$.
- **`mc_det3_rk1_a0_le_6` ($\mathrm{MC}(\det_3|_{a=0}) \le 6$):** Factors $\det_3|_{a=0} = d(bi + ch) + g(bf + ce)$ using 4 inner products $bi, ch, bf, ce$ plus 2 outer products by $d, g$.
- **`mc_det3_rk1_a1_le_6` ($\mathrm{MC}(\det_3|_{a=1}) \le 6$):** Uses the Schur-complement identity over $\mathbb{F}_2$:
  $$(e + bd)(i + cg) + (f + cd)(h + bg) = (ei + fh) + b(di + fg) + c(dh + eg) + 2 bcdg = \det_3|_{a=1}$$
  via 4 inner products $bd, cg, cd, bg$ plus 2 `quad × quad` outer products.
- **`mc_det3_rk2_a0_le_7`, `mc_det3_rk2_a1_le_7`, `mc_det3_rk3_tr0_le_7` ($\le 7$):** For Rank-2 ($e = a$ or $e = a + 1$), a 4-AND non-bilinear circuit realizes the three row-1–2 cofactors, followed by 3 outer products by $(g, h, i)$. For Rank-3 traceless $\mathfrak{sl}_3(\mathbb{F}_2)$ ($i = a + e$), the identity $(a + e) a e = 0$ over $\mathbb{F}_2$ lets the witness use $bd$ instead of the ordinary cofactor $ae + bd$, realizing $(bf + ce, af + cd, bd)$ in 4 bilinear AND gates plus 3 outer products by $(g, h, a + e)$.

### I.2 Gate-0 $\mathrm{GL}_3(\mathbb{F}_2) \times \mathrm{GL}_3(\mathbb{F}_2)$ Orbit Reduction (`mc_det3_ge_7`, `Det3MC7/Foundation.lean` & `Det3MC7/Orbit2AndMain.lean`)

Under $\mathrm{GL}_3(\mathbb{F}_2) \times \mathrm{GL}_3(\mathbb{F}_2)$, nonzero linear masks $w \in \mathbb{F}_2^9 \setminus \{0\}$ partition into 3 linear-mask orbits (matrix rank 1, 2, 3) and 6 affine hyperplane orbits (note that $\operatorname{tr}(A) = 0$ has truth-table weight `80` while $\operatorname{tr}(A) = 1$ has weight `88`, so the two cosets are inequivalent).

Let $C$ be any unrestricted $k$-AND circuit computing $\det_3$ with $k \le 6$. By strong induction on $k$:
- $k = 0$: impossible because $\det_3$ is not affine ($D_{e_0} D_{e_4} D_{e_8} \det_3(0) = 1$).
- $k = k' + 1$: let $w \in \mathbb{F}_2^9$ be the linear mask of Gate 0's left input $L_0(A) = c_0 + w \cdot A$.
  - If $w = 0$, Gate 0 is redundant and eliminated directly via `substAffine_elim_gate0` into a $k'$-AND circuit for $\det_3$.
  - If $w \ne 0$, `gl3RowReduce_spec` constructs explicit $P, Q \in \mathrm{GL}_3(\mathbb{F}_2)$ ($\det P = \det Q = 1$) such that $P \cdot \operatorname{mat}(w) \cdot Q \in \{\texttt{matRk1}, \texttt{matRk2}, \texttt{matRk3}\}$. Applying the linear automorphism $T(A) = P^\top A Q^\top$ preserves $\det_3$ (`det3_gl3ActLin`) and transforms $w \cdot T(A) = (P \cdot \operatorname{mat}(w) \cdot Q) \cdot A$ (`dotProduct_gl3ActLin`).
  - Restricting to one strategically chosen canonical affine hyperplane per rank that forces $L_0(T(A))$ constant eliminates Gate 0 via `substAffine_elim_gate0`, yielding an unrestricted $(\le 5)$-AND circuit on 8 variables computing:
    1. **Orbit 1 (`matRk1`):** $a = 0 \to \texttt{det3\_rk1\_a0}$ — refuted by **`mc_det3_rk1_a0_ge_6`**.
    2. **Orbit 2 (`matRk2`):** $a + e = 1 \to \texttt{det3\_rk2\_a1}$ — refuted by **`mc_det3_rk2_a1_ge_6`**.
    3. **Orbit 3 (`matRk3`):** $a + e + i = 0 \to \texttt{det3\_rk3\_tr0}$ — refuted by **`mc_det3_rk3_tr0_ge_6`**.
  - Hence no circuit with $k \le 6$ exists: **`7 ≤ C.mcSize`**.

### I.3 General Cubic Machinery & 5-Way Penultimate-Gate Kernel Dichotomy (`Det3MC7/CubicAndOrbits13.lean`)

For any 8-variable cubic Boolean function $f$ with `HasNoLinStruct f` (no nonzero direction has affine first derivative):
- **`mcSize_ge_half_of_noLinStruct`:** $\mathrm{MC}(f) \ge 4$ (any $(\le 3)$-gate prefix has $\dim(\ker) \ge 2$, forcing a **constant** directional derivative—`0` or `1`, accounting for free affine output terms—for every function in `wireSpan 3`, contradicting `HasNoLinStruct f`).
- **`penultimate_gate_kernel_dichotomy`:** Given an unrestricted 5-AND circuit $C_5$ for $f$, its first 3 gates $P_3$ have 6 affine inputs (at most 6 linear constraints on $\mathbb{F}_2^8$), so $P_3$ has a **2-dimensional invariance subspace** $\{0, h_1, h_2, h_1 + h_2\}$ (`Invariant (P3.gateFun t) h` for $t \in \{0, 1, 2\}$). Analyzing the last two gates $g_3 = L_3 R_3$ and $g_4 = L_4 R_4$ under directional derivatives $D_{h_1}, D_{h_2}$ yields five exhaustive structural outcomes:
  - **Case A (Parallel Last Two Gates):** $f = Q_0 + L_3 R_3 + L_4 R_4$ with $Q_0, L_3, R_3, L_4, R_4 \in \operatorname{wireSpan}(P_3, 3)$ and both $D_{h_1} f, D_{h_2} f \in \operatorname{wireSpan}(P_3, 3)$.
  - **Case B1 (Derivative-Implication Collapse):** There exist distinct nonzero $a, b \in \mathbb{F}_2^8$ and $c_1, c_2 \in \mathbb{F}_2$ such that $D_a f(x) = c_1 \implies D_b f(x) = c_2$ for all $x$.
  - **Case B2 (Constant-1 Second-Derivative Level-Set Collapse):** $D_{h_2} D_{h_1} f = 1$ everywhere, $D_{h_1} f \in \operatorname{wireSpan}(P_3, 3)$, and there exist $c_0 \in \mathbb{F}_2$ and $Q \in \operatorname{wireSpan}(P_3, 3)$ such that $f(x) = Q(x)$ on $\{x : D_{h_1} f(x) = c_0\}$.
  - **Case B3-rk2 (All Three 2-Plane Derivatives Have Rank $\le 2$):** $\operatorname{quadRank}(D_{h_1} f) \le 2$, $\operatorname{quadRank}(D_{h_2} f) \le 2$, and $\operatorname{quadRank}(D_{h_1 + h_2} f) \le 2$.
  - **Case B-rk2 ("Micro-corner #1"):** $\operatorname{quadRank}(D_{h_1} f) \le 2$ and $f = (R_4' + \alpha_3)(L_3 R_3) + L_4' R_4' + Q_0$ with $D_{h_1} R_4' = 0$ and $D_{h_2} R_4' = 1$.

### I.4 Orbit 3 Proof — `mc_det3_rk3_tr0_ge_6` (`Det3MC7/CubicAndOrbits13.lean`)

`det3_rk3_tr0` ($\mathfrak{sl}_3(\mathbb{F}_2)$) has no rank-$\le 2$ nonzero derivatives at all (minimum derivative polar rank is `4` across all 255 nonzero directions), so **Cases B3-rk2 and B-rk2 are vacuously empty**.
- **Case B1:** Compressed via the 336-element $\mathrm{SL}_3(\mathbb{F}_2)$-conjugation/transpose symmetry group to 6 orbit representatives $\{1, 2, 5, 11, 12, 79\}$; every pair $(a, b)$ attains all four values $(D_a f(x), D_b f(x)) \in \{0, 1\}^2$.
- **Case B2:** The $D_{h_2} D_{h_1} f = 1$ condition isolates the single normalized representative `79`, establishes quadraticity of $Q$ on its level set, and refutes it via `dual_witness_refutes_quad_on`.
- **Case A:** Using `rank4_pair_middle_wedge` and `three_gate_all_quad_span3`, any 2-plane $\{h_1, h_2, h_1 + h_2\}$ whose derivatives lie in `wireSpan P3 3` forces an all-quadratic 3-gate prefix whose polar matrices vanish on a 3-dimensional affine subspace where `det3_rk3_tr0` retains a nonzero third derivative.

### I.5 Orbit 1 Proof — `mc_det3_rk1_a0_ge_6` (`Det3MC7/CubicAndOrbits13.lean`, Exact $\mathrm{MC} = 6$)

Because $\det_3|_{a=0} = d(bi + ch) + g(bf + ce)$ is linear in $(d, g)$ with quadratic coefficients in $(b, c, e, f, h, i)$ (trilinear under $(d, g) \times (b, c) \times (e, f, h, i)$), we prove $\mathrm{MC} \ge 6$ via a 3-step inductive descent independent of `penultimate_gate_kernel_dichotomy`:
1. **`mc_rk1G0_ge_4` (6 variables $\to \mathrm{MC} \ge 4$):** Uses `no_pure_x_gate_of_homog_z_coeffs`, 5-variable affine restrictions, and the 2-gate obstruction (`mc2_cubic_has_affine_hyperplane` / `mc2_deriv_rank_le_two`).
2. **`mc_rk1F_ge_5` (7 variables $\to \mathrm{MC} \ge 5$):** Eliminating Gate 0 on the two 7-variable slices `rk1F false` and `rk1F true` lands on 6-variable slices refuted by `mc3StrictKills_sound` (invoking `mc3_6var_obstruction`), except for two exceptional branches handled directly via `mc_rk1G0_ge_4`.
3. **`mc_det3_rk1_a0_ge_6` (8 variables $\to \mathrm{MC} \ge 6$):** Eliminating Gate 0 on `det3_rk1_a0` via its $\mathrm{GL}_2 \times \mathrm{GL}_2$ symmetry group lands on either `rk1F false` or `rk1F true`, forcing $\ge 5 + 1 = 6$ AND gates. Combined with `mc_det3_rk1_a0_le_6`, this establishes exact $\mathrm{MC}(\det_3|_{a=0}) = 6$.

### I.6 Orbit 2 Proof — `mc_det3_rk2_a1_ge_6` (`Det3MC7/Orbit2AndMain.lean`)

`det3_rk2_a1` ($a + e = 1$) has a **unique** rank-2 nonzero derivative direction: $e_7 = \texttt{fin256ToVec 128}$ ($i$-direction), with $D_{e_7} \det_3|_{a+e=1} = b \cdot d$ (polar rank 2). All other 254 nonzero directions have polar rank $\ge 4$, organized into 11 orbits plus $\{128\}$ (12 total orbits with representatives $\{1, 2, 3, 4, 12, 36, 37, 39, 47, 48, 56, 128\}$) under a 5-generator involutive group of affine function symmetries whose induced direction actions (`rk2GenLin 0..4`) are linear and fix $e_7$.

Applying `penultimate_gate_kernel_dichotomy` to any 5-AND circuit for `det3_rk2_a1`:
- **Case B3-rk2:** Impossible immediately since $e_7$ is the unique nonzero direction of polar rank $\le 2$, contradicting $h_1 \ne h_2$.
- **Case B1 (`rk2_B1_all_ok`):** Compressed to the 12 orbit representatives; for each rep $r$ and every $b \notin \{0, r\}$, all four values $(D_r(x), D_b(x)) \in \{0, 1\}^2$ are witnessed inside $x < 128$.
- **Case B2 (`rk2_caseB2_kill`):** Isolates normalized representatives `47` and `48`; rep `47` is refuted via dual cubic witnesses (`dual_witness_refutes_quad_on`), while rep `48` additionally uses rank-4 slice analysis including exceptional masks `8` and `10`.
- **Case A (`rk2_caseA_444_kill`, `rk2_caseA_ei_kill`):**
  - *Non-$e_7$ planes (`rk2_caseA_444_kill`):* Every 2-plane avoiding $e_7$ has all three derivatives of polar rank $\ge 4$, reducing to canonical $(4, 4, 4)$ pairs refuted by Pfaffian rank bounds and 3-variable subspace contradictions (`rk2_caseA_subspace_contradict`).
  - *$e_7$-planes (`rk2_caseA_ei_kill`):* Because $D_h$ and $D_{e_7 + h}$ cannot both have polar rank $\ge 6$ inside a 3-gate span (`hnot_both6`) and every nonzero direction outside $\{128\}$ and the five rank-4 orbits $\{1, 2, 4, 48, 56\}$ has polar rank $\ge 6$ (`hnot_rk4_imp_6`), at least one of $h$ or $e_7 + h$ belongs to a rank-4 orbit (`hex_rk4`). Selecting that rank-4 partner $h'$ before normalizing under the 5-generator group (which fixes $e_7 = 128$) maps $h'$ to $r_2 \in \{1, 2, 4, 48, 56\}$; then `rk2SecondDerivConst 128 r2.val false = true` eliminates $r_2 \in \{2, 56\}$ (whose mixed derivatives with $e_7$ are nonconstant, $d$ and $b$ respectively), leaving only $r_2 \in \{1, 4, 48\}$ whose plane rank triples $(\operatorname{rank} D_{128}, \operatorname{rank} D_{r_2}, \operatorname{rank} D_{128 + r_2})$ are **`(2, 4, 6)`** for $r_2 = 1$ and **`(2, 4, 4)`** for $r_2 \in \{4, 48\}$:
    - $r_2 = 1$ (`rk2_caseA_ei_r1_kill`): rank 6 forces an all-quadratic 3-gate prefix, and a `pf4` identity on $\{2, 4, 5, 6\}$ forces one of three explicit 3-variable subspaces to kill all 3 gates while preserving a nonzero third derivative.
    - $r_2 \in \{4, 48\}$, all-quadratic prefix (`rk2_caseA_ei_448_allq_kill`): `alt_pullback_zero_of_range_le_one_func` kills all four $(r_2, \mathrm{useSum})$ combinations on explicit 3-variable subspaces.
    - $r_2 \in \{4, 48\}$, non-quadratic prefix (`rk2_caseA_ei_nonquad_kill`): quadraticity of $(m_1 + m_2) \cdot bd$ plus 3-variable affine slices in $\{b = 0, d = 0, m_1 = 0\}$ restricts $w_1, w_2$ to $\{0, 1, 3\}$ and kills $r_2 = 4$ on $\iota(b, f, g)$ and $r_2 = 48$ on $\iota(c, d, h)$.
- **Case B-rk2 ("Micro-corner #1", `rk2_caseB_rk2_kill` + `no_3gate_F0_and_Q1`):**
  1. Pin $h_1 = e_7$, differentiate along $e_7$ and $h_2$, and use `rk2GenLin 4` ($b \leftrightarrow d$) to set $h_2[3] = 1$ with $\mathrm{mode} = (h_2[1] == 1) \in \{\mathrm{false}, \mathrm{true}\}$.
  2. Restrict to the 6-variable affine subspace $\{i = 0, b = 1\}$ ($\mathrm{mode} = \mathrm{false}$) or $\{i = 0, b = d\}$ ($\mathrm{mode} = \mathrm{true}$), then restrict further to $d = 0$ (`rk2Emb5`), obtaining a 3-gate, 5-variable program $P_5$ simultaneously computing both the cubic $F_0(a, c, f, g, h) = a(fh + cg) + cg + (\text{if }\mathrm{mode}\text{ then }0\text{ else }fg)$ and the quadratic $Q_1 = (D_{h_6} F_6)|_{d=0}$.
  3. The 64-case finite check `rk2_Q1_4x4_props_dec` confirms that on $\{1..4\}$, $\operatorname{polarMat}(Q_1)$ is nonzero, unequal to $P_T := \operatorname{polarMat}(D_{e_0} F_0)$, and satisfies $\operatorname{pf}_4(Q_1) = 1 \lor \operatorname{pf}_4(Q_1 + P_T) = 1$.
  4. The pure-algebra 5-variable theorem **`no_3gate_F0_and_Q1`** splits into `IsQuad g₁` vs. `¬ IsQuad g₁`, applying `four_aff_mul_isCubic_imp_dep` and `isQuad_rank_le_two_eq_mul_add_aff` to refute every 3-gate 5-variable program spanning both $F_0$ and $Q_1$.

---

## Part II. Target B — `TruncMul₅` ($\mathbb{F}_2[t]/(t^5)$) & Infinite Family `TruncMulₙ` (`Det3MC7/Foundation.lean`)

### II.1 Explicit 11-AND Bilinear Upper Bound (`mc_truncMul5_le_11`)
An explicit 11-gate depth-1 separated bilinear circuit (`HasDepth1QMC (truncMul 5) 11`) over $\mathbb{F}_2$, matching the known bilinear rank $R_{\mathbb{F}_2}(\operatorname{TruncMul}_5) = 11$ (upper bound Cenk–Özbudak 2011; lower bound Covanov 2019, §7.4; tabulated in Chengu Wang 2026, `arXiv:2603.07280`, Table 6).

### II.2 Unrestricted Inductive $+2$ Step (`mc_truncMul_step`)
For any $n \ge 1$ and unrestricted circuit $C$ computing $\operatorname{TruncMul}_{n+1}$:
- Reorder inputs via `truncMulReorderLin n` into $y = (a_0, \dots, a_{n-1}, b_0, \dots, b_{n-1}) \in \mathbb{F}_2^{2n}$ and $z = (a_n, b_n) \in \mathbb{F}_2^2$.
- Outputs $(c_0, \dots, c_{n-1}) = \operatorname{TruncMul}_n(y)$ are independent of $z$, while
  $$c_n(y, z) = a_n b_0 + b_n a_0 + \sum_{i = 1}^{n - 1} a_i b_{n - i}.$$
- Since $b_0(y)$ and $a_0(y)$ are linearly independent nonconstant functions, our general output-retaining elimination theorem `circuit_elim_subspace` (corresponding in this application to **Yuki Obuchi's** unrestricted substitution lemma) produces a possibly nonlinear substitution $z = f(y)$ removing 2 AND gates simultaneously.
- Dropping output $c_n$ leaves $(c_0, \dots, c_{n-1}) = \operatorname{TruncMul}_n(y)$ untouched, giving a $(C.\mathrm{mcSize} - 2)$-AND circuit for $\operatorname{TruncMul}_n$, hence $\mathrm{MC}(\operatorname{TruncMul}_{n+1}) \ge \mathrm{MC}(\operatorname{TruncMul}_n) + 2$.

### II.3 Standalone & Conditional Lift Bounds
- **`mc_truncMul_ge_of_base`:** Induction on $d$ lifts any base bound $\mathrm{MC}(\operatorname{TruncMul}_k) \ge B$ ($k \ge 1$) to $\mathrm{MC}(\operatorname{TruncMul}_{k+d}) \ge B + 2d$.
- **`mc_truncMul3_ge_5`:** Standalone proof of $\mathrm{MC}(\operatorname{TruncMul}_3) \ge 5$ via slack-1 rigidity (`slack1_rigidity_d_le_4` at $d = 3$, 4 quadratic products), polar-span decomposition, explicit $6 \times 6$ left-inverse rank certificates (`matrix_rank_ge_of_left_inv`), and a four-coordinate weight contradiction.
- **`mc_truncMul_ge_two_mul_sub_one` & `mc_truncMul5_ge_9`:** Standalone unconditional $\mathrm{MC}(\operatorname{TruncMul}_n) \ge 2n - 1$ for all $n \ge 3$, and $\mathrm{MC}(\operatorname{TruncMul}_5) \ge 9$ (hence standalone $9 \le \mathrm{MC}(\operatorname{TruncMul}_5) \le 11$).
- **`mc_truncMul5_ge_10_of_truncMul4` & `mc_truncMul_ge_two_mul_of_truncMul4`:** Conditional lift theorems taking `h4 : ∀ C : MCCircuit 8 4, C.computes (truncMul 4) → 8 ≤ C.mcSize` and proving $10 \le \mathrm{MC}(\operatorname{TruncMul}_5) \le 11$ and $\mathrm{MC}(\operatorname{TruncMul}_n) \ge 2n$ for all $n \ge 4$. Composing with the companion `truncmul4-mc-8` package (or `Track13.mc_truncMul4_ge_8`) requires translating both the separate circuit namespaces (`Track13.MCCircuit` / `TruncMul4MC8.MCCircuit` vs. `Det3MC7.MCCircuit`) and explicit 4-coefficient `truncMul4` vs. parameterized finite-sum `Det3MC7.truncMul 4`. $\blacksquare$

---

## Verification Commands

```sh
LEAN_NUM_THREADS=2 lake build Challenge
LEAN_NUM_THREADS=2 lake build --wfail Det3MC7 Solution Audit
lake env lean Audit.lean
```
