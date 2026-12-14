# Complete Mathematical Exposition & Theorem Concordance (`bias-sharing-gf2n-mc`)

All theorems below are **100% formalized and machine-checked** in [`BiasSharingGF2n/`](./BiasSharingGF2n/) and exported through [`Solution.lean`](./Solution.lean) (zero `sorry` in `Solution.lean` and `BiasSharingGF2n/`, zero warnings, pure Mathlib4, zero `native_decide`, zero `maxHeartbeats` overrides, axioms strictly `[propext, Classical.choice, Quot.sound]`; [`Challenge.lean`](./Challenge.lean) provides the corresponding 30 headline theorem signatures with intentional `sorry` stubs verified by [`Audit.lean`](./Audit.lean)).

The primary mathematical lineage (helper/terminal extraction, modified backward expansion, Key Count formula, rank-$\le 3$ classification, and simultaneous-flip pairing) is credited to the unrefereed `cave-math` notes (`cave-math/stability/rank/README.md` and `cave-math/stability/sharing/README.md`, audited strictly read-only), with two audit tightenings (unified $a < h$ post-first-terminal helper handling and strengthened $r = 3$ short-support impossibility under $\mathrm{score} \ge 1/2$ / $M_1 \ge 5$) and a 100% analytic $m \ge 5$ proof (zero finite replay) formalized directly in Lean 4. See [`README.md`](./README.md) for the full literature context and honest reconciliation with MF-147 / Mirwald–Schnorr (1992, Theorem 4.6).

---

## 1. Setup: Product Programs, Dimension `d` Modulo `V`, `B₂ → MC` Bridge, & Bias Cap

Let $X$ be a nonempty finite type, $V \le S \le (X \to \mathbb{F}_2)$ be $\mathbb{F}_2$-subspaces, and $F : \operatorname{Fin} d \to (X \to \mathbb{F}_2)$ ($d \ge 2$) satisfy:
1. **Dimension $d$ modulo $V$:** $F_i \in S$ for all $i$, and $F$ is $\mathbb{F}_2$-linearly independent modulo $V$:
   $$\forall c : \operatorname{Fin} d \to \mathbb{F}_2, \quad \sum_{i} c_i F_i \in V \implies c = 0,$$
   equivalently $\dim_{\mathbb{F}_2}((V + \operatorname{span}(F)) / V) = d$. *(Essential: without linear independence modulo $V$, constant/affine outputs satisfy the bias bound vacuously on $S \setminus V = \emptyset$ with $0$ nonlinear gates.)*
2. **Uniform Walsh bias cap (`HasBiasBound V S m`):** for every word $w \in S \setminus V$,
   $$\left|\sum_{x \in X} (-1)^{w(x)}\right| \le |X| \cdot 2^{-m}.$$

A **$G$-AND product program above $V$** (`IsProductProgram V p`) is a sequence $p : \operatorname{Fin} G \to (X \to \mathbb{F}_2)$ where each gate $p_t = L_t \cdot R_t$ multiplies two elements of `prefixSpan V p t` $:= V + \operatorname{span}\{p_0, \dots, p_{t-1}\}$, and $S \le \text{\texttt{prefixSpan}}\,V\,p\,G$.

- **Circuit embeddings:** Every unrestricted arbitrary-depth `MCCircuit N d` embeds into a product program of size $G = C.\mathrm{mcSize}$ above $V = \mathrm{affSubspace}\,N$ (`BiasSharingGF2n.Proofs.mcCircuit_to_productProgram`, `ExpansionAndClassify.lean`). Every full 16-gate `B2Circuit N d` translates via `b2Circuit_to_mcCircuit` into an equivalent `MCCircuit N d` with `mcSize = C.nonlinearGateCount` (`BiasSharingGF2n.Proofs.b2Circuit_to_mcCircuit_mcSize`, `b2Circuit_to_mcCircuit_computes`, `SharingAndGF2n.lean`).
- **Pure-$\mathbb{N}$ irreducibility & basis equivalence:** `BiasSharingGF2n.Proofs.gf2nMul_eq_fieldMulBool` identifies polynomial-modulus multiplication `gf2nMul P n` with `fieldMulBool` in the power basis of `AdjoinRoot P` for any irreducible degree-$n$ polynomial $P \in \mathbb{F}_2[X]$. `irreducible_bitToPoly_of_check` verifies irreducibility via pure-$\mathbb{N}$ trial division in the Lean kernel, certifying `polyGF32_irreducible` ($X^5 + X^2 + 1$) and `polyAES_irreducible` ($X^8 + X^4 + X^3 + X + 1$).

---

## 2. Helper / Terminal Extraction (`BiasSharingGF2n.Proofs.helper_terminal_extract`)

Scan the $G$ gates of a product program left to right, maintaining extracted targets $Q \subseteq S$ and helpers $H$, with $W_t := V + \operatorname{span}(Q) + \operatorname{span}(H)$:
- **Redundant ($p_t \in W_t$):** discard.
- **Terminal ($(W_t + \operatorname{span}\{p_t\}) \cap S > V + \operatorname{span}(Q)$):** extract a new target $q \in S \setminus (V + \operatorname{span}(Q))$ written as
  $$q = \gamma + c \cdot g + (\alpha_T + u_T \cdot g)(\beta_T + v_T \cdot g)$$
  using only helpers $g$ collected so far.
- **Helper (otherwise):** append $p_t$ to $H$, preserving $\operatorname{span}(H) \cap S = \{0\}$.

At completion, $S \le V + \operatorname{span}(Q)$, so $\mathbb{F}_2$-linear independence of $F$ modulo $V$ forces $|Q| \ge d \ge 2$. Stopping at the second terminal extraction yields `TwoTargetData V S` with $h$ helper gates ($h + d \le G$), $a \le h$ helpers preceding terminal 1, strictly lower-triangular helper incidence matrices $u, v : \operatorname{Fin} h \to \mathbb{F}_2^h$ ($u_j(k) = v_j(k) = 0$ for $j \le k$), and two target expressions:
- $q_1 \in S \setminus V$ with $c_1, u_{T_1}, v_{T_1}$ supported strictly on coordinates $< a$, $\alpha_j, \beta_j \in V$ for $j < a$, and $\gamma_1, \alpha_{T_1}, \beta_{T_1} \in V$;
- $q_2 \in S \setminus (V + \operatorname{span}\{q_1\})$ using all $h$ helpers, with $\alpha_j, \beta_j, \gamma_2, \alpha_{T_2}, \beta_{T_2} \in V + \operatorname{span}\{q_1\}$.

---

## 3. Master Modified Backward Expansion & Simultaneous-Flip Identities

For any helper flip vector $t \in \mathbb{F}_2^h$, define the modified helper sequence $g_j(t)$ recursively by
$$g_j(t) = t_j + (\alpha_j + u_j \cdot g(t))(\beta_j + v_j \cdot g(t)),$$
so $g(0) = g$ (`gMod_zero_eq`). Using the exact 4-term character identity
$$(-1)^{ab} = \frac{1}{2}\sum_{p \in \mathbb{F}_2^2} \mathrm{pairSign}(p)\, (-1)^{p_1 a + p_2 b}, \qquad \mathrm{pairSign}(p) = (-1)^{p_1 p_2},$$
we expand $(-1)^{m \cdot g(t)}$ backward from gate $h - 1$ down to $0$ (`BiasSharingGF2n.Proofs.master_backward_expansion`, `ExpansionAndClassify.lean`):
$$(-1)^{m \cdot g(t)} = 4^{-h} \sum_{\omega \in (\mathbb{F}_2^2)^h} 2^{|U|} \prod_{j : U_j = 1} \mathrm{pairSign}(\omega_j) \cdot (-1)^{t \cdot U} \cdot (-1)^{\zeta(\omega, U)},$$
where $U = L(\omega)(m)$ (`usedMap u v ω m`) is the **used mask** produced by composing the lower-triangular shears $m \mapsto m + m_j(\omega_{j,1} u_j + \omega_{j,2} v_j)$, and $\zeta(\omega, U) = \sum_{j : U_j = 1} (\omega_{j,1} \alpha_j + \omega_{j,2} \beta_j)$.

Applying the 4-term identity to each terminal gate gives:
- **Single terminal (`terminal_modified_expansion`):** with missing mask $Y = \mathbf{1} + U$ (`missMask`),
  $$\phi_i(t, x) = \sum_{y \in \mathbb{F}_2^h} (-1)^{t \cdot (\mathbf{1} + y)} f_{i, y}(x),$$
  where the grouped subtotal $f_{i, y}(x)$ vanishes whenever $p_i(y) = 0$ and satisfies $|\mathbb{E}_x[\phi_i(0, x) f_{i, y}(x)]| \le 2^{h + 1 - m} p_i(y) 2^{-|y|}$. Crucially, for expression 1, `usedMap_supp_lt` guarantees $U$ is supported strictly on $< a$, so $\zeta(\omega, U) \in V$, hence $q_1 + \text{offset} \in S \setminus V$ even when $a < h$ (and every coordinate $j \ge a$ is forced to $1$ in $Y_1$ — **Audit Tightening 1**, eliminating any $a = h$ assumption).
- **Simultaneous pair (`pair_modified_expansion`, `td_pair_flip_upper`):** coupling independent terminal pairs $(p_1, p_2)$ with ONE shared helper randomness $\omega$ gives $U_1 + U_2 = Y_1 + Y_2$. Averaging $\phi_1(0)\phi_2(0)\phi_1(t)\phi_2(t)$ over $x \in X$ and $t \in \mathrm{flipSet}(U) := \{t : t|_U = 0\}$ annihilates every term with $\operatorname{supp}(Y_1 + Y_2) \not\subseteq U$:
  $$\mathbb{E}_x \mathbb{E}_{t \in \mathrm{flipSet}(U)}[\phi_1(0)\phi_2(0)\phi_1(t)\phi_2(t)] \le 4 \cdot 2^{-m} \, \mathbb{E}_{\mathrm{PairRand}}\!\left[\mathbf{1}_{\operatorname{supp}(Y_1 + Y_2) \subseteq U} \cdot 2^{|Y_1 + Y_2|}\right].$$

Setting $U = \mathrm{Finset.univ}$ ($\mathrm{flipSet} = \{0\}$) yields the **ordinary pair inequality** (`td_pair_ineq`): $1 \le 4 \cdot 2^{-m} \mathbb{E}[2^{|Y_1 + Y_2|}]$. Summing the single-expression bounds over $y$ yields the **single-expression score inequalities**: $1 \le 2^{h + 1 - m} \mathbb{E}[2^{-|Y_i|}]$.

Immediate consequences:
- $h \ge m - 1$ (`td_helpers_ge_m_sub_1`), giving **$G \ge d + m - 1$** (`sharing_program_ge_d_add_m_sub_1`).
- If $h = m - 1$ and $m \ge 3$, then $\mathbb{E}[2^{-|Y_i|}] \ge 1$ forces $Y_1 = Y_2 = 0$ deterministically, so `td_pair_ineq` gives $1 \le 4 \cdot 2^{-m} \le 1/2$, contradiction (`td_helpers_ge_m`), proving **$G \ge d + m$ for ALL $d \ge 2, m \ge 3$** (`sharing_program_ge_d_add_m`, `sharing_mcCircuit_ge_d_add_m`, `sharing_b2Circuit_nl_ge_d_add_m`).

### Pointwise Flip-Indicator Lower Bound
Fix any coordinate subset $U \subseteq \operatorname{Fin} h$ and $t \in \mathrm{flipSet}(U)$ (so $t \cdot y = 0$ whenever $\operatorname{supp}(y) \subseteq U$):
1. **Short-in-$U$:** If every reachable mask $y$ ($p(y) > 0$) has $\operatorname{supp}(y) \subseteq U$, then $(-1)^{t \cdot \mathbf{1}} \phi(t, x) = \phi(0, x)$.
2. **Unique-long-$L$:** If $L$ has $\mathrm{wt}(L) \ge 1$ and every other reachable $y \ne L$ has $\operatorname{supp}(y) \subseteq U$ and is disjoint from $L$, then picking $k \in \operatorname{supp}(L)$ gives $f_L(x) = (\phi(0, x) + \phi(e_k, x)) / 2$, so $E(x) := \phi(0, x) f_L(x) \in \{0, 1\}$, and $(-1)^{t \cdot \mathbf{1}} \phi(t, x) = \phi(0, x) \cdot (-1)^{E(x) \cdot (t \cdot L)}$.
3. **Simultaneous-flip lower bound (`flip_avg_lower`):** Whenever $E_i(x) = 1$ implies $\operatorname{supp}(L_i) \not\subseteq U$ (with $E_i \equiv 0$ in the short-in-$U$ case), summing over $t \in \mathrm{flipSet}(U)$ by character orthogonality gives
   $$\mathbb{E}_x \mathbb{E}_{t \in \mathrm{flipSet}(U)}[\phi_1(0)\phi_2(0)\phi_1(t)\phi_2(t)] \ge 1 - \mathbb{E}_x[E_1] - \mathbb{E}_x[E_2],$$
   and at $h = m$ with $\mathrm{wt}(L_i) \ge 3$, $\mathbb{E}_x[E_i] \le 2 p_i(L_i) 2^{-\mathrm{wt}(L_i)} \le p_i(L_i) / 4$.

---

## 4. Key Count Formula, Strict Singleton Pivot Budget, & Single-Expression Classification

By strict lower-triangularity of $u, v$, for every random draw $\xi \in \mathrm{ExprRand}\,h$, the missing mask $Y(\xi) = \mathbf{1} + U(\xi)$ satisfies the exact affine characterization
$$Y(\xi) = y \iff M_y(\xi) = \mathbf{1} + y + c$$
(`BiasSharingGF2n.Proofs.missMask_eq_iff`, where $M_y := \mathrm{colMap}\,u\,v\,u_T\,v_T\,y$ has active columns $\{u_T, v_T\} \cup \{u_j, v_j : y_j = 0\}$). Consequently, $y$ is reachable ($p(y) > 0$) iff $\mathbf{1} + y + c \in \operatorname{im}(M_y)$, in which case the preimage $\{\xi : Y(\xi) = y\}$ is a coset of $\ker(M_y)$, giving (`BiasSharingGF2n.Proofs.missProb_eq`):
$$p(y) = \begin{cases} 2^{-r_y} & \text{if } \mathbf{1} + y + c \in \operatorname{im}(M_y), \\ 0 & \text{otherwise}, \end{cases} \qquad r_y := \operatorname{rank}_{\mathbb{F}_2}(M_y).$$

Suppose $h = m$, so $\mathrm{score} := \mathbb{E}[2^{-|Y|}] \ge 1/2$. Set $r := r_0 = \operatorname{rank}(M_0)$ and integer multiplicity $\mathrm{mult}(y) := 2^{r - r_y}$ (if $p(y) > 0$, else $0$), so $\sum_y \mathrm{mult}(y) = 2^r$ and $2 M_2 + 3 M_3 \le 4$ (`score_ge_half_nat_ineq`).

### Strict Singleton Pivot Budget (`singleton_pivot_budget`)
Choose a column basis $P$ of $\operatorname{im}(M_0)$ ($|P| = r$), and let $b_j \in \{0, 1, 2\}$ count basis columns from helper gate $j$ ($u_j, v_j$). Deleting gate $j$ preserves independence of $P \setminus P_j$ inside $\operatorname{im}(M_{e_j})$, giving $r_{e_j} \ge r - b_j$, $\mathrm{mult}(e_j) \le 2^{b_j}$, and $\sum_j b_j \le r$. Letting $I := \{j : p(e_j) > 0\}$, whenever $|I| \ge 2$ or ($p(0) > 0$ and $|I| \ge 1$), let $j^* = \max I$. Every column in $\bigcup_{j \in I} P_j$ vanishes at coordinate $j^*$ by strict lower-triangularity, yet $\operatorname{im}(M_0)$ contains a vector with $j^*$-th coordinate $1$ ($e_{j^*}$ or $e_{j^*} + e_{j_1}$), forcing
$$\sum_{j \in I} b_j \le r - 1.$$

Combining this strict budget ($2 \cdot 2^{b_j} \le 2 + 3 b_j$ for $b_j \le 2$) with $2 M_2 + 3 M_3 \le 4$ forces:
1. **`BiasSharingGF2n.Proofs.rank_le_three_of_score`:** $r \le 3$ (and $r \le 2$ with only weight-1 masks if $p(0) = 0$).
2. **Audit Tightening 2 (`r3_short_not_two_singletons`, internal in `ExpansionAndClassify.lean`):** When $r = 3$, $p(0) > 0$, no long mask ($\mathrm{wt} \ge 3$) is reachable, **and combined singleton multiplicity satisfies $M_1 \ge 5$ (forced by $\mathrm{score} \ge 1/2$, since $2 M_2 \le 4 \Rightarrow M_2 \le 2$ and $1 + M_1 + M_2 = 8$)**, $|I| = 2$ is impossible: if $I = \{a < b\}$, projecting onto $(a, b)$ gives $r_{e_a} \ge 2$ ($\mathrm{mult}(e_a) \le 2$), so $M_1 \ge 5$ forces $\mathrm{mult}(e_b) \ge 3$, i.e., $r_{e_b} = 1$, forcing all helper columns below $b$ to vanish, making the 2D plane $\operatorname{span}\{u_b, v_b\}$ reachable, and yielding a third singleton by weight parity, contradiction! *(The $\mathrm{score} \ge 1/2$ / $M_1 \ge 5$ hypothesis is genuinely necessary: without it, $r = 3$ short distributions with $|I| = 2$ exist, e.g., at $h = 5, \mathrm{score} = 13/32$.)* Hence every $r = 3$ short survivor with $\mathrm{score} \ge 1/2$ has $|I| = 3$ and total support size $\le 3$.

Consequently (`BiasSharingGF2n.Proofs.single_expr_classify`), every expression with $\mathrm{score} \ge 1/2$ lies in one of three classes (`ExprClass`):
- **`long`:** unique reachable long mask $L$ ($\mathrm{wt}(L) \ge 3$) with $p(L) = p(0) \le 1/2$; all other reachable masks have $\mathrm{wt} \le 1$, are disjoint from $L$, and their union support $U_{\mathrm{short}}$ has $|U_{\mathrm{short}}| \le 1$.
- **`nonExcShort`:** every reachable mask has $\mathrm{wt} \le 2$, total support size $\le 3$, and $\mathbb{E}[4^{|Y|}] \le 53/8$.
- **`excShort`:** unique reachable doubleton $D$ ($\mathrm{wt}(D) = 2, p(D) = 1/2$), $p(0) > 0$, all other reachable masks have $\mathrm{wt} \le 1$, support size $\le 3$, $\mathbb{E}[4^{|Y|}] \le 37/4$, $\mathbb{E}[2^{|Y|}] \le 11/4$, and either ($r = 1, \operatorname{im}(M_0) = \operatorname{span}\{D\}$) or ($r = 2, r_D = 1, \operatorname{im}(M_0) = \operatorname{span}\{D, e_k\}$).

---

## 5. Analytic Contradiction at `h = m`, `m ≥ 5` (`SharingAndGF2n.lean`)

At $h = m \ge 5$, we have $\mathrm{score}_1 \ge 1/2$, $\mathrm{score}_2 \ge 1/2$, $4 \cdot 2^{-m} \le 1/8$, and $\mathbb{E}[2^{|Y_1 + Y_2|}] \ge 8$. Classifying both expressions via `single_expr_classify` closes all 9 `(ExprClass 1, ExprClass 2)` pairs 100% analytically with **zero finite replay**:

1. **Short vs. Short, at least one `nonExcShort` (3 cases):** By Cauchy–Schwarz,
   $$64 \le \bigl(\mathbb{E}[2^{|Y_1 + Y_2|}]\bigr)^2 \le \mathbb{E}[4^{|Y_1|}] \cdot \mathbb{E}[4^{|Y_2|}] \le \frac{37}{4} \cdot \frac{53}{8} = \frac{1961}{32} < 64. \quad \bot$$
2. **`(excShort, excShort)` (1 case):**
   - **All helper columns zero ($u = v = 0$):** `usedMap = id`, so $Y_1$ and $Y_2$ are independent, yielding $\mathbb{E}[2^{|Y_1 + Y_2|}] \le \mathbb{E}[2^{|Y_1|}]\,\mathbb{E}[2^{|Y_2|}] \le (11/4)^2 = 121/16 < 8$. $\bot$
   - **Some helper column nonzero:** `exc_short_doubletons_overlap` proves $D_1$ and $D_2$ must share a coordinate, so $\mathrm{wt}(D_1 + D_2) \le 2$, hence $\mathrm{wt}(Y_1 + Y_2) \le 3$ everywhere and $\le 2$ whenever $Y_1 = 0$ ($p_1(0) > 0$), giving $\mathbb{E}[2^{|Y_1 + Y_2|}] \le 8 - 4 p_1(0) < 8$. $\bot$
3. **`(long, long)` (1 case):** Take $U := U_1 \cup U_2$ ($|U| \le 2 < 3 \le \mathrm{wt}(L_i)$). Simultaneous-flip averaging gives LHS $\ge 1 - \mathbb{E}[E_1] - \mathbb{E}[E_2] \ge 1 - 1/8 - 1/8 = 3/4$, while `td_pair_flip_upper` gives RHS $\le (1/8) \cdot 2^{|U|} \le 1/2$. $\bot$
4. **`(long, short)` and `(short, long)` (4 cases):** Set $U := U_{\mathrm{long}} \cup U_{\mathrm{short}}$.
   - **If $\operatorname{supp}(L) \not\subseteq U$:** `flip_avg_lower` gives LHS $\ge 1 - p(L)/4$, while $\operatorname{supp}(Y_1 + Y_2) \subseteq U$ forces $Y_{\mathrm{long}} \ne L$, hence $\mathrm{wt}(Y_1 + Y_2) \le 1 + 2 = 3$ and $\Pr[\operatorname{supp} \subseteq U] \le 1 - p(L)$, giving RHS $\le (1/8) \cdot 8 \cdot (1 - p(L)) = 1 - p(L) < 1 - p(L)/4$. $\bot$
   - **If $\operatorname{supp}(L) \subseteq U$:** Disjointness from $U_{\mathrm{long}}$ forces $\operatorname{supp}(L) \subseteq U_{\mathrm{short}}$ ($|U_{\mathrm{short}}| \le 3$), so $\mathrm{wt}(Y_1 + Y_2) \le 3$ everywhere and $\le 2$ whenever $Y_{\mathrm{long}} = 0$, giving $\mathbb{E}[2^{|Y_1 + Y_2|}] \le 8 - 4 p(0) < 8$. $\bot$

Therefore $h \ge m + 1$, giving **$G \ge h + d \ge d + m + 1$** (`sharing_program_ge_d_add_m_add_1`, `sharing_mcCircuit_ge_d_add_m_add_1`, `sharing_b2Circuit_nl_ge_d_add_m_add_1`)!

---

## 6. Quadratic Polar-Rank Walsh-Bias Bridge & `GF(2^n)` Corollaries

For any finite $\mathbb{F}_2$-vector space $E$, any quadratic $f : E \to \mathbb{F}_2$ (`IsQuad f`), and any affine $c + \ell$ (`BiasSharingGF2n.Proofs.isQuad_walsh_sum_sq_eq`):
$$\left(\sum_{x \in E} (-1)^{f(x) + c + \ell(x)}\right)^2 = |E| \sum_{a \in \ker(\mathrm{polarForm}\, f)} (-1)^{f(a) + f(0) + \ell(a)} \le |E| \cdot |\ker(\mathrm{polarForm}\, f)| = \frac{|E|^2}{2^{\mathrm{quadRank}(f)}}.$$
Hence $2m \le \mathrm{quadRank}(f)$ implies Walsh bias $\le 2^{-m}$ (`isQuad_bias_le_of_quadRank`), immediately yielding `quadMap_mcCircuit_ge_d_add_m` ($m \ge 3$) and `quadMap_mcCircuit_ge_d_add_m_add_1` ($m \ge 5$).

For `GF(2^n)` multiplication over any field $K \cong \mathrm{GF}(2^n)$ and any nonzero functional $\lambda : K \to_{\mathbb{F}_2} \mathbb{F}_2$, $\mathrm{polarVal}(\lambda(xy))((a, b), (x, y)) = \lambda(ay) + \lambda(xb)$ has trivial kernel $\ker = \bot$ (`fieldMulQuad_ker_eq_bot`), giving:
- $\mathrm{quadRank} = 2n$ (`fieldMulQuad_quadRank_eq_two_n`);
- Exact bent equality $|\sum_{p \in K \times K} (-1)^{\lambda(p_1 p_2) + c + \ell(p)}| = 2^n$ (`fieldMulQuad_walsh_exact`, `fieldMulBool_walsh_exact`), i.e., constant normalized Walsh bias $2^{-n}$; and
- Linear independence of the $n$ output coordinates modulo `affSubspace (n + n)`.

Applying Section 5 with $d = m = n$ yields unrestricted arbitrary-depth multiplication lower bounds $\ge 2n$ for all $n \ge 3$ and $\ge 2n + 1$ for all $n \ge 5$ across `fieldMulBool`, `gf2nMul`, and `gf2nGaloisMul` (both `MCCircuit` and `B2Circuit`), specializing to `GF(2^5) ≥ 11`, **AES `GF(2^8) ≥ 17`**, **GCM `GF(2^{128}) ≥ 257`**, **NIST B-233 `≥ 467`**, and **NIST B-283 `≥ 567`**.

---

## 7. Formal Threshold Sharpness Witnesses (`m = 2` and `m = 4`)

Let $p_i(x) = x_{2i} \wedge x_{2i+1}$ denote disjoint quadratic products on $2k$ variables (`disjointPairsQuad`), where any sum of $s$ disjoint products has polar rank $\ge 2s$ (`disjointPairsQuad_quadRank_ge`) and hence Walsh bias $\le 2^{-s}$:
- **`sharpness_m2_d2_three_ands` ($m = 2, d = 2$):** On $6$ input bits, the `3`-AND `MCCircuit` computing $F(x) = (p_0 \oplus p_1,\; p_0 \oplus p_2)$ has $C.\mathrm{mcSize} = 3 = d + m - 1$, outputs $\mathbb{F}_2$-linearly independent modulo `affSubspace 6`, and every nonzero linear combination is a sum of $2$ disjoint products (polar rank $4$), achieving **maximum absolute Walsh bias $\le 2^{-2}$** (attained, with vanishing Walsh coefficients on inactive variables; non-bent, which suffices for `HasBiasBound` at $m = 2$).
- **`sharpness_m4_d2_six_ands` ($m = 4, d = 2$):** On $12$ input bits, the `6`-AND `MCCircuit` computing $F(x) = (p_0 \oplus p_1 \oplus p_2 \oplus p_4,\; p_0 \oplus p_1 \oplus p_3 \oplus p_5)$ has $C.\mathrm{mcSize} = 6 = d + m$, outputs $\mathbb{F}_2$-linearly independent modulo `affSubspace 12`, and every nonzero linear combination is a sum of $4$ disjoint products (polar rank $8$), achieving **maximum absolute Walsh bias $\le 2^{-4}$** (attained, with vanishing Walsh coefficients on inactive variables; non-bent, proving $m \ge 5$ is exact for `d + m + 1`).

---

## 8. Theorem Concordance

All 30 headline theorems are exported in [`Solution.lean`](./Solution.lean) against [`Challenge.lean`](./Challenge.lean) and audited in [`Audit.lean`](./Audit.lean); all 30 additional supporting/variant theorems remain public in [`BiasSharingGF2n/ExpansionAndClassify.lean`](./BiasSharingGF2n/ExpansionAndClassify.lean) and [`BiasSharingGF2n/SharingAndGF2n.lean`](./BiasSharingGF2n/SharingAndGF2n.lean) (see [`formalization.yaml`](./formalization.yaml) `alignment` for the complete 60-theorem index).
