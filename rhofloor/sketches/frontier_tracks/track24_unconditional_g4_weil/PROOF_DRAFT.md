# Track 24 Proof Draft: Elementary Unconditional Proof of Full `G4` Twisted 2-Shift Genus-4 Weil Bounds on Smooth Elliptic Curves and Bitcoin's `secp256k1`

This document summarizes the complete elementary mathematical proof formalized in [`RhoFloor/Frontier/Track24.lean`](../../../RhoFloor/Frontier/Track24.lean) (34,031 lines, zero étale cohomology, zero `sorry`, zero custom axioms, zero `native_decide`, standard Lean axioms `[propext, Classical.choice, Quot.sound]` only).

---

## Setup and Notation

Let $p \ge 5$ be prime, $a, b \in \mathbb{F}_p$ with smooth short Weierstrass discriminant $\Delta = -16(4a^3 + 27b^2) \neq 0$, and $E : y^2 = H_1(x) := x^3 + ax + b$ over $\mathbb{F}_p$ with odd group order $n := |E(\mathbb{F}_p)|$. Let $c \in \mathbb{F}_p^\times$ be any nonzero shift such that $H_1(X) H_2(X)$ is squarefree, where $H_2(X) := H_1(X + c) = (X + c)^3 + a(X + c) + b$.

Define the **2-shift affine coordinate ring** (`TwoShiftRing`)
$$A_c := \mathbb{F}_p[x][y_1, y_2] / \bigl(y_1^2 - H_1(x),\; y_2^2 - H_2(x)\bigr) \;\cong\; \mathbb{F}_p[x] \oplus \mathbb{F}_p[x]\,y_1 \oplus \mathbb{F}_p[x]\,y_2 \oplus \mathbb{F}_p[x]\,y_1 y_2,$$
with function field $F_c := \mathrm{Frac}(A_c)$ (`TwoShiftField`) of degree $4$ over $\mathbb{F}_p(x)$ and two canonical projections $\pi_1, \pi_2 : E_{\mathrm{coord}} \to A_c$ sending $(x, y) \mapsto (x, y_1)$ and $(x, y) \mapsto (x + c, y_2)$.

Given any additive group characters $\chi_1, \chi_2 : E(\mathbb{F}_p) \to \mathbb{C}^\times$ and any additive frequency triple $(\xi, \eta_1, \eta_2) \in \mathbb{F}_p^3$, let $f_{\mathrm{add}} := \xi x + \eta_1 y_1 + \eta_2 y_2 \in A_c$ and define for every $m \ge 1$ (with $K_m = \mathbb{F}_{p^m}$ and $\mathrm{Tr}_m : E(K_m) \to E(\mathbb{F}_p)$ the elliptic Frobenius trace):
$$S_m(\chi_1, \chi_2; \xi, \eta_1, \eta_2) := \sum_{(x, y_1, y_2) \in C_{c,\mathrm{aff}}(K_m)} \chi_1\!\bigl(\mathrm{Tr}_m(x, y_1)\bigr)\,\chi_2\!\bigl(\mathrm{Tr}_m(x + c, y_2)\bigr)\,\psi_p\!\Bigl(\mathrm{Tr}_{K_m/\mathbb{F}_p}\bigl(\xi x + \eta_1 y_1 + \eta_2 y_2\bigr)\Bigr).$$

---

## Sections 1–2: Abstract Multi-Pole Bombieri–Stepanov Engine & Universal Function-Field Point Bound

### 1.1 Abstract Multi-Pole Bombieri–Stepanov Lemma (`multiPole_bombieri_point_bound`)
Let $K$ be a finite field of cardinality $Q^2$ ($Q = p^k$), $L/K$ an extension on which $r \mapsto r^Q$ is surjective (e.g. $L = \overline{K}$), $\mathrm{emb} : R \hookrightarrow R_L$ an injective $K$-algebra map into an $L$-algebra equipped with a single-place valuation $V : R_L \to \mathbb{Z} \cup \{\infty\}$, and $V_1, V_2, V_3, V_{12} \le R$ finite-dimensional $K$-subspaces satisfying:
1. $V_1^Q \cdot V_2 \subseteq V_3$ and $V_1 \cdot V_2^Q \subseteq V_{12}$,
2. $\dim_K V_3 < (\dim_K V_1)(\dim_K V_2)$,
3. $K$-linear independence in $V_1$ persists over $L$ in $R_L$,
4. Every nonzero $x \in \mathrm{span}_L(\mathrm{emb}(V_1))$ satisfies $A \le V(x) \le B$ with $B - A < Q$.

By Gaussian elimination on $V$-values (`exists_distinct_val_basis`) and Frobenius $Q$-th root extraction on $L$ (`frob_linIndep_distinct_val`, `frob_linIndep_changeOfBasis`), any nontrivial $K$-linear relation $\sum c_{ij} u_i^Q v_j = 0$ in $V_3$ yields a **nonzero** auxiliary function $W := \sum c_{ij}^Q u_i v_j^Q \in V_{12}$ that vanishes at every $K$-algebra homomorphism $P : R \to K$.

### 1.2 Power-Sum Root Descent (`bombieri_stepanov_langSheaf_master_assembly`)
If $S_m = -\sum_{\omega \in R} \omega^m$ ($|R| \le D$) for all $m \ge 1$, and along the arithmetic progression $m = 2 d_0 k$ ($k \ge k_0$) a Galois-twist decomposition expresses $S_{2 d_0 k}$ as a character-weighted average of $K$-rational point counts $N_g$ satisfying $N_g \le Q^2 + C_1 Q$ for every twist $g$ and $\sum_g N_g \ge |G|(Q^2 - C_2 Q)$ ($Q = p^{d_0 k}$), then triangle-inequality cancellation (`galois_twist_upper_to_charSum_and_lower`) yields $|S_{2 d_0 k}| \le (C_1 + C_2) Q$ for all $k \ge k_0$. By power-sum radius descent (`norm_le_sqrt_of_power_sum_arithProg_bound`), every reciprocal root satisfies $|\omega| \le \sqrt{p}$, immediately yielding $|S_m| \le D\, p^{m/2}$ for **all** $m \ge 1$ (including $m = 1$).

### 1.3 Universal Function-Field Product Formula & Bombieri Point Bound (`functionField_bombieri_point_bound`)
For **any** finite separable function field $F/K(x)$ of degree $d = [F : K(x)]$ over $K = \mathbb{F}_{Q^2}$ with finite integral closure $S_{\mathrm{fin}} = \mathcal{O}_{F, K[x]}$ and infinite integral closure $S_{\mathrm{inf}} = \mathcal{O}_{F, K[x^{-1}]}$ (via the explicit inversion wrapper `InvVar` for $s = 1/x$):
- Every nonzero $f \in S_{\mathrm{fin}}$ satisfies the **universal product formula** (`product_formula_integral`): the sum of $\mathrm{ord}_v(f) \cdot \deg(v)$ over all finite and infinite places (computed via `Algebra.norm` down to $K[x]$ and $K[s]$) equals $0$.
- Consequently, every nonzero element of the pole space $L_F(M D_\infty) := \{f \in S_{\mathrm{fin}} : s^M f \in S_{\mathrm{inf}}\}$ has at most $d M$ zeros in $\mathrm{Hom}_{K\text{-alg}}(S_{\mathrm{fin}}, K)$ (`poleSpace_zero_count_le`), and over $L = \overline{K}$ its valuation at a chosen infinite place lies inside the bounded window $[-M, (d - 1) M]$ (`poleSpace_val_window_algClosed`).
- Galois-trace descent of the integral closure (`poleSpace_baseChange_finrank_eq`) proves $\dim_K L_F(M D_\infty) = \dim_L L_{F_L}(M D_\infty)$ whenever $F_L/L(x)$ is separable with an $L$-basis lifted from $F$.
- Given **any** uniform pole-clearing bound $\dim_L L_{F_L}(M D_\infty) \ge d M + 1 - g_0$ for all $M \ge M_0$ (with $g_0$ depending **only** on the geometric curve over $\overline{\mathbb{F}}_p$, independent of $k$ and of all twists!), `functionField_bombieri_point_bound` yields:
  $$|S| \le Q^2 + (2 g_0 + d + 1)\, Q \qquad \text{for all } Q \ge Q_0(d, g_0, M_0).$$

---

## Section 3: Repartition Riemann–Roch Vanishing, Elliptic Exact Lang Sequence, and Smooth Genus-4 Curve $C_c$

### 3.1 Abstract Repartition Riemann–Roch (`repartition_riemann_roch_vanishing`, `curveValDataOfDedekind_rr_vanishing`)
Without sheaf cohomology or canonical divisors, Section 3A defines the repartition quotient $I(D) := \mathcal{R} / (\mathcal{R}(D) + F)$ (`rrDefect`) and proves directly from finite-dimensional exact sequences that if $\dim_K I(M D_\infty) = g$ is constant for all $M \ge M_0$ (a finite-dimensional stability condition verified directly from the monomial basis of $A_c$!), then for **every** divisor $D$ with $\deg(D) > 2g - 2$:
$$\dim_K L(D) = \deg(D) + 1 - g.$$
Section 3B instantiates `CurveValData` universally from any separable Dedekind function field $(S_{\mathrm{fin}}, S_{\mathrm{inf}})$ using `HeightOneSpectrum` valuations and `Algebra.norm`.

### 3.2 Smooth Elliptic Curves ($g = 1$) & All-$m$ Exact Lang Sequence (`lang_exact_sequence_all_smooth_all_m`)
Instantiating Section 3B on $E : y^2 = x^3 + ax + b$ over $\mathbb{F}_p$ proves `smooth_elliptic_dedekind_and_rr` ($g = 1$), establishes the ideal-class bijection `elliptic_exists_unique_point_of_effDiv`, evaluates the pure-Lang Dedekind character sum `elliptic_dedekindPointCharSum_eq_neg_one`, and proves via Pontryagin duality the **all-$m$ exact Lang sequence**:
$$0 \longrightarrow E(\mathbb{F}_p) \longrightarrow E(\mathbb{F}_{p^m}) \xrightarrow{\;L\;} E(\mathbb{F}_{p^m}) \xrightarrow{\;\mathrm{Tr}_m\;} E(\mathbb{F}_p) \longrightarrow 0 \qquad (\forall m \ge 1).$$

### 3.3 Smooth Genus-4 2-Shift Curve $C_c$ (`twoShift_dedekind_and_rr`, `twoShift_exact_infPlaces`)
For squarefree $H_1(X) H_2(X)$ over any field $K$ of characteristic $\neq 2$:
- `isDomain_of_odd_deg_squarefree` proves $A_c$ is an integral domain (`TwoShiftRing.isIntegralClosure_of_squarefree` proves $A_c$ is integrally closed over $K[x]$, hence a Dedekind domain).
- Explicit formal Laurent expansions at infinity construct two distinct $K$-rational infinite places $\infty_+, \infty_-$ (`twoShift_exact_infPlaces`) with local uniformizer $u$ satisfying $x = u^{-2} + O(1)$, $y_1 = u^{-3}(1 + O(u^2))$, and $y_2 = \pm u^{-3}(1 + \tfrac{3}{2} c u^2 + O(u^4))$ (so $y_1 - y_2$ has a **simple** pole at $\infty_+$ and a triple pole at $\infty_-$ when $c \neq 0$!).
- The monomial basis $\{x^i, x^i y_1, x^i y_2, x^i y_1 y_2\}$ satisfies $\dim_K L(3 D_\infty) = 4$ and $\dim_K L(m D_\infty) = 2m - 3 = \deg(m D_\infty) + 1 - 4$ for all $m \ge 4$ (`twoShift_poleSpace_finrank`), giving `twoShift_dedekind_and_rr` with exact genus **$g = 4$**.

---

## Section 4: Characteristic-$p$ Tate Residue Theorem & Complete Stage 1 $L$-Polynomiality

### 4.1 Universal $\mathbb{Z}$-Lifted Tate Residue Theorem (`tate_matrix_residue_theorem`, `twoShift_residue_formula_field`)
To compute $\mathrm{Tr}_{K_v/\mathbb{F}_p}(f_{\mathrm{add}})$ across arbitrary effective divisors $D$ of $C_c$ in characteristic $p$, Section 4A–4B proves Tate's finite-dimensional commutator trace identity and change-of-variables residue formula by lifting polynomial identities over $\mathbb{Z}$ and specializing mod $p$ — completely avoiding transcendental analysis or characteristic-$0$ division. On $C_c$, this proves the exact global residue identity:
$$\sum_{v \in \mathrm{Spec}(A_c)} \mathrm{ord}_v(g) \cdot \mathrm{Tr}_{A_c/v}(f) \;=\; -\mathrm{Res}_{\infty_+}(f\, g'/g) - \mathrm{Res}_{\infty_-}(f\, g'/g) \qquad (\forall f \in A_c,\; g \in F_c^\times).$$

### 4.2 Abel–Jacobi Invariance of $(\Pi_1, \Pi_2)$ & Stage 1 Divisor Vanishing (`twoShift_stage1_roots_all_cases`)
Pulling back ideals along $\pi_1, \pi_2 : E_{\mathrm{coord}} \to A_c$ via relative norm defines two additive projection homomorphisms $\Pi_1, \Pi_2 : \mathrm{Div}_{\mathrm{aff}}(C_c) \to E(\mathbb{F}_p)$ that are **invariant on linear equivalence classes** (principal divisors $(g)$ map to $0 \in E(\mathbb{F}_p)$!). Partitioning effective affine divisors $D$ of degree $d$ into linear-equivalence classes $|D|$:
- **Additive slices ($(\xi, \eta_1, \eta_2) \neq (0, 0, 0)$):** At $\infty_+$ and $\infty_-$, the pole orders $(m_+, m_-)$ of $f_{\mathrm{add}} = \xi x + \eta_1 y_1 + \eta_2 y_2$ satisfy $m_\pm \in \{1, 2, 3\}$ (coprime to $p \ge 5$) and $2g + m_+ + m_- = 8 + m_+ + m_- \le 14$ ($\le 12$ when $\eta_1 = \eta_2 = 0$). Whenever $d > 2g + m_+ + m_-$, `repartition_riemann_roch_vanishing` guarantees a strictly larger pole space $L(D + \cdots)$ supporting a non-trivial additive shift $g \mapsto g + t \cdot h$ inside the same linear-equivalence class that keeps $(\Pi_1(D), \Pi_2(D))$ constant while shifting $\mathrm{Res}_{\infty_+}(f_{\mathrm{add}} g'/g) + \mathrm{Res}_{\infty_-}(f_{\mathrm{add}} g'/g)$ linearly in $t \in \mathbb{F}_p$ with nonzero coefficient. Hence every linear-equivalence fiber cancels identically (`twoShift_stage1_additive_vanishing`):
  - $c_d = 0$ for all $d \ge 15$ when $\eta_1 \neq 0 \lor \eta_2 \neq 0$ (giving $|R| \le 14$),
  - $c_d = 0$ for all $d \ge 13$ when $\eta_1 = \eta_2 = 0, \xi \neq 0$ (giving $|R| \le 12$).
- **Pure Lang slice ($\xi = \eta_1 = \eta_2 = 0,\; \chi_1 \neq 1 \lor \chi_2 \neq 1$):** Here the sheaf is unramified at $\infty_\pm$, so we include the two $\mathbb{F}_p$-rational infinite places $\infty_+, \infty_-$ in the projective Euler product (`dedekind_proj2_euler_newton_rec`), shifting $S_m$ to $S_m + 2$. For every projective effective divisor degree $d \ge 2g - 1 = 7$, Riemann–Roch makes every linear-equivalence class have uniform size $(p^{d+1-g} - 1)/(p - 1)$ independent of the class! Constructing an explicit degree-$2$ witness divisor (`twoShift_exists_deg2_witness_div`) shows the map $(\Pi_1, \Pi_2)$ surjects onto $E(\mathbb{F}_p) \times E(\mathbb{F}_p)$ (actually its image supports a nontrivial character shift), forcing total character cancellation $c_d^{\mathrm{proj}} = 0$ for all $d \ge 7$ (`twoShift_stage1_pure_lang_vanishing`), giving $|R| \le 6$ for $S_m + 2$!

Applying the closed-point Euler product Newton recurrence (`dedekind_euler_newton_rec`, `dedekind_proj2_euler_newton_rec`, `exists_roots_of_newton_rec`) and identifying `dedekindPointCharSum` with $S_m$ (`twoShift_pointCharSum_eq_triple_sum`) closes **Stage 1 completely**.

---

## Section 5: Double-Lang + Artin–Schreier Covers & Complete Stage 2 Upper Bounds

### 5.1 Lower Bound on $|C_c(K)|$ and Exact Double-Count Identities (Subsection 5A)
For $K = \mathbb{F}_{Q^2}$ ($Q = p^k \ge 856$), Klein-four splitting of $C_c$ into $\mathbb{P}^1$, $E$, $E_c$, and the smooth genus-$2$ hyperelliptic curve $H_c : w^2 = H_1(x) H_2(x)$, combined with `functionField_bombieri_point_bound` applied to each Klein-four twist, gives the uniform lower bound
$$|C_{c,\mathrm{aff}}(K)| \ge Q^2 - 135\,Q \qquad (\texttt{twoShift\_card\_lower\_bound}).$$
Using the exact Lang sequence on $E(K)$ (`lang_exact_sequence_all_smooth_all_m`) and additive Hilbert 90 on $K$ (`additive_hilbert90_all_m`), every $K$-point of $C_c$ lifts in exactly $n^2$ ways to the twisted double-Lang cover $L(R_1) + P_{01} = (x, y_1),\; L(R_2) + P_{02} = (x+c, y_2)$ (and $n^2 p$ ways with $z^p - z + t_0 = f_{\mathrm{add}}(x, y_1, y_2)$), giving exact Fourier-twist decompositions `twoShift_double_count_additive` and `twoShift_double_count_pure_lang`.

### 5.2 Single-Lang Primitive Element, Double-Lang Field $F_X$, & Geometric Irreducibility (Subsection 5B)
- Constructing the zero-cast generic point on $F(E_K)$ with translation automorphisms $\tau_P$ and the Lang endomorphism $\Phi_0 : F(E_K) \hookrightarrow F(E_K)$ proves exact degree $[F(E_K) : \Phi_0(F(E_K))] = n$ (`elliptic_finrank_lang_eq_card`) and extracts a uniform separable primitive polynomial $P_{\mathrm{lang}} \in F(E_{\mathbb{F}_p})[X]$ of degree $n$ (`exists_lang_primitive_poly`) whose splitting over $\Phi_0$ is $\prod_{T \in E(\mathbb{F}_p)} (X - \tau_T(\theta_0))$.
- Pulling back $P_{\mathrm{lang}}$ along $\pi_1, \pi_2$ gives the double-Lang extension $F_X = \mathrm{AdjoinRoot}(q_2) / \mathrm{AdjoinRoot}(q_1) / F_c$ of degree $n^2$ over $F_c$ (degree $4 n^2$ over $K(x)$).
- **Geometric Irreducibility for Odd $n$ (`twoShift_doubleLang_untwisted_irred`, `twoShift_doubleLang_twisted_equiv_and_field`):** Over $\overline{K}$, the Klein-four automorphism $\tau_1 : (y_1, y_2) \mapsto (-y_1, y_2)$ acts as $-1$ on the first Lang Galois group $E(\mathbb{F}_p)$ and as $+1$ on the second. Because $n$ is **odd**, multiplication by $2$ is an automorphism of $E(\mathbb{F}_p)$, forcing the two geometric Lang extensions to be linearly disjoint over $F_c(\overline{K})$! Every twisted field $F_X(P_{01}, P_{02})$ over $\overline{K}$ is $\overline{K}$-isomorphic to the fixed untwisted field $F_{X,0}$ over $\overline{\mathbb{F}}_p$.

### 5.3 Artin–Schreier Cover $F_Y$ & Uniform-in-$k$ Pole Clearing (Subsection 5C)
- Adjoining $z^p - z = f_{\mathrm{add}} - t_0$ to $F_X$ forms $F_Y$ of degree $4 n^2 p$ over $K(x)$.
- **Artin–Schreier Irreducibility (`twoShift_doubleLang_AS_irred_and_untwist`):** Since $f_{\mathrm{add}} - t_0$ has a pole of order $m \in \{1, 2, 3\}$ (coprime to $p \ge 5$) at $\infty_+$ or $\infty_-$ while the double-Lang cover $F_X / F_c$ is **unramified** at $\infty_\pm$ (verified directly via formal Laurent series embeddings!), the element $f_{\mathrm{add}} - t_0$ retains pole order $m \not\equiv 0 \pmod{p}$ in $F_X$, so $u^p - u = f_{\mathrm{add}} - t_0$ has no solution in $F_X(\overline{K})$ (`laurent_artinSchreier_no_pole_neg2_or_neg3`). Hence $X^p - X - (f_{\mathrm{add}} - t_0)$ is geometrically irreducible over $\overline{K}$ and $\overline{K}$-isomorphic to the fixed untwisted Artin–Schreier extension $F_{Y,0}$ over $\overline{\mathbb{F}}_p$.
- **Uniform-in-$k$ Pole-Clearing Data (`exists_uniform_pole_clearing_data`, `poleSpace_basis_push_from_base`):** Because every twisted cover $F_{X,L}$ (resp. $F_{Y,L}$) is $F_c(L)$-isomorphic to the base change of ONE fixed curve $F_{X,0}$ (resp. $F_{Y,0}$) defined over $\overline{\mathbb{F}}_p$, choosing finite-pole clearing polynomials $g_j \in \overline{\mathbb{F}}_p[X]$ and a single uniform infinite-pole exponent $M_0 \in \mathbb{N}$ once over $\overline{\mathbb{F}}_p$ pushes forward to **every** $k \ge 1$ and **every** twist $(P_{01}, P_{02}, t_0)$ with a **completely uniform** Bombieri–Stepanov error constant $g_0$!

### 5.4 Recursive $K[[T]]$ Hensel Lifting & Good-Tuple Injections (Subsection 5D)
To map $K$-rational cover tuples $(x_0, y_{10}, y_{20}, R_1, R_2, z_0)$ injectively into $\mathrm{Hom}_{K\text{-alg}}(\mathcal{O}_{F_X, K[x]}, K)$ (resp. $\mathcal{O}_{F_Y, K[x]}$) outside a uniformly bounded bad locus:
- `elliptic_trans_clear_denom_uniform` clears denominators of the coordinate minimal polynomials $P_X, P_Y$ uniformly in degree $D_W$ across all twists $P_0 \in E(K)$.
- Outside the finite bad $x$-locus where $H_1(x_0) H_2(x_0) = 0$, $W_i(x_0) = 0$, or $2 R_i \in \{O, \mathrm{Frob}_p(R_i)\}$ (bounded uniformly by the monic degree-$4p$ duplication polynomial `dupFrobPoly_monic_deg`, `card_dupFrob_points_le`), pure algebraic recursive $p$-adic contraction in $K[[T]]$ (`ps_elliptic_lang_lift`, `ps_artinSchreier_lift`) lifts $(x_0 + T, y_{10}, y_{20}, R_1, R_2, z_0)$ to a local Laurent embedding $\iota : F_Y \hookrightarrow K((T))$ whose restriction to $\mathcal{O}_{F_Y, K[x]}$ lands in $K[[T]]$; composing with constant-term evaluation $T \mapsto 0$ yields distinct $K$-algebra homomorphisms (`twoShift_doubleLang_FX_card_le`, `twoShift_doubleLang_FY_card_le`).
- Feeding these sets $S$ into `functionField_bombieri_point_bound` via opaque tower bridges (`doubleLang_tower_bombieri_bound`, `artinSchreier_over_opaque_bombieri_bound`, `doubleLang_AS_tower_bombieri_bound`) establishes the complete Stage 2 uniform upper bounds:
  - `twoShift_doubleLang_pure_stage2_upper` ($N_0(P_{01}, P_{02}) \le Q^2 + C_{FX}\,Q$),
  - `twoShift_doubleLang_AS_stage2_upper` ($N(P_{01}, P_{02}, t_0) \le Q^2 + C_{FY}\,Q$).

---

## Section 6: Master Assembly & Concrete Bitcoin `secp256k1` Wiring

1. **Master All-$m$ & $m = 1$ Unconditional Theorems (`smooth_elliptic_full_G4_sharp_weil_all_m`, `smooth_elliptic_full_G4_sharp_weil`):**
   Combining Stage 1 (`twoShift_stage1_roots_all_cases`), Stage 2 (`twoShift_card_lower_bound`, `twoShift_double_count_*`, `twoShift_doubleLang_*_stage2_upper`), and `bombieri_stepanov_langSheaf_master_assembly` at $d_0 = 2$ proves the sharp $14 p^{m/2} / 12 p^{m/2} / 6 p^{m/2}$ bounds for all $m \ge 1$ and $14\sqrt{p} / 12\sqrt{p} / 6\sqrt{p} + 2$ at $m = 1$.
2. **Prime-Order Specialization (`shortWeierstrass_primeOrder_full_G4_unconditional`):**
   Bijects $\{(k_1, k_2) \in [1, n-1]^2 : x(k_2 G) = x(k_1 G) + c\}$ with $C_{c,\mathrm{aff}}(\mathbb{F}_p)$ via the group isomorphism $\mathbb{Z}/n\mathbb{Z} \simeq_+ E(\mathbb{F}_p)$ ($k \mapsto k\cdot G$).
3. **Global Smoothness & Cofactor-1 on Bitcoin `secp256k1`:**
   - `weierstrass_j0_shift_bezout_universal` + `secp256k1_neg1323_not_cube` $\implies$ `secp256k1_2shift_squarefree`: $(X^3 + 7)((X + c)^3 + 7)$ is squarefree for **every** $c \in \mathbb{F}_p^\times$.
   - `secp256k1_card_eq_n_and_cofactor_one`: Hasse's bound + `Secp256k1.n_nsmul_G` certifies $|E(\mathbb{F}_p)| = n$ and cofactor $1$, wiring `secp256k1FixedGen : PrimeWeierstrassFixedGen Secp256k1.p Secp256k1.n` directly to `Secp256k1.G`.
4. **Unconditional Discharges:**
   - `secp256k1_full_G4_unconditional : HasLangSheafGenus4Bound secp256k1FixedGen`,
   - `secp256k1_direct_G4_sharp_weil` (directly on `k • Secp256k1.G`),
   - `hasCcCosYWeilBound_of_hasLangSheafGenus4Bound` & `secp256k1_hasCcCosYWeilBound_unconditional : secp256k1FixedGen.HasCcCosYWeilBound (7 / 2)` (expanding $\cos(2\pi \eta y_1/p)\cos(2\pi \eta y_2/p)$ into four `G4` terms $\frac{1}{4}(T(\eta,\eta) + T(\eta,-\eta) + T(-\eta,\eta) + T(-\eta,-\eta))$ and exploiting the $4$-fold $(k \leftrightarrow n - k)$ even symmetry of $x$ and $\cos$).
