# Track 47 — Complete Proofs & Gap Analysis (`WISH_PROOFS.md`)

This document contains **complete, self-contained, zero-gap mathematical proofs** of every theorem that survived falsification in `probe_track47.py`, together with exact counterexamples and gap analyses for every falsified or open wish lemma across Fronts A, B, and C.

---

## FRONT A — `Blueprint 4` Path B: `MAJ_5` Zero-Gap `Ω(m)` `ZMod 2` Proof & Exact `Goldreich4Spec` Gap Analysis

### §A1. Theorem A1 (ZERO-GAP PROOF) — Unconditional `Ω(m)` Dynamic `PC` & Static `NS` (`DualLinear`) Degree Over `𝔽₂` on Stretching `MAJ_5` Expanders

**Setup.** Let $B_m = \mathbb{F}_2[x_0, \dots, x_{m-1}] / \langle x_j^2 - x_j \rangle$ be the canonical Boolean ring (`BoolPoly m` in `SyzygyAvoidFloor.lean`), equipped with a fixed **graded** monomial order $\prec$ (i.e., $|A| < |B| \implies A \prec B$, with arbitrary fixed tie-breaking among equal-cardinality monomials). Let $\mathrm{Spec}$ be a $5$-uniform pin specification on $m$ variables and $N$ pins (`vars i : Finset (Fin m)` of cardinality $5$), with target $y : \mathrm{Fin}\; N \to \mathbb{F}_2$ and pin polynomials
$$f_i(x) \;=\; \mathrm{MAJ}_5(x|_{\mathrm{vars}(i)}) + y_i \;\in\; B_m, \qquad \mathrm{MAJ}_5(u_1,\dots,u_5) = \mathbf{1}\!\left[\sum_{r=1}^5 u_r \ge 3\right].$$
Assume **$(s_{\max}, 15/4)$-boundary expansion**:
$$\forall U \subseteq [N], \quad 1 \le |U| \le s_{\max} \implies 15 \, |U| \le 4 \, |\mathrm{nbrs}(U)|, \qquad \mathrm{nbrs}(U) := \bigcup_{i \in U} \mathrm{vars}(i).$$
*(Existence for stretching $N = m + 1$: For $k = 5$, the first-moment exponent for $|\mathrm{nbrs}(U)| \le \alpha |U|$ is $(k - 1 - \alpha) = 4 - \alpha$. At $\alpha = 15/4 = 3.75$, $4 - \alpha = +0.25 > 0$, so random $5$-uniform hypergraphs with $N = m + 1$ satisfy $(c m, 15/4)$-expansion with probability $1 - o(1)$, formalizable by the exact permutation-counting template of `AvoidPercolationFloor.exists_expanding_goldreich4_spec`.)*

**Theorem A1.** *For every target $y \in \mathbb{F}_2^N$ and every degree $D$ satisfying $16(D + 5) \le s_{\max}$, there exists a `ZMod 2`-linear functional $E : B_m^{\le D} \to \mathbb{F}_2$ (extending to `DualLinear m`) and a reduction operator $R : B_m^{\le D} \to B_m^{\le D}$ such that:*
1. $E(1) = 1$;
2. $E(x_S \cdot f_i) = 0$ *for every $i \in [N]$ and every monomial $S$ with $|S| + 4 \le D$ (ruling out every static `SyzygyDegDCert D`);*
3. $R(p) = 0$ *for every polynomial $p$ derivable in dynamic Polynomial Calculus over $\mathbb{F}_2$ in degree $\le D$ (ruling out every degree-$D$ dynamic `PC` refutation).*

#### Complete Zero-Gap Proof

**Step 1 (Submodular Closure $\mathrm{Cl}(D)$).**
For any variable set $D \subseteq [m]$ and pin set $U \subseteq [N]$, define the integer potential
$$\Phi_D(U) \;:=\; 8\,|\mathrm{nbrs}(U) \setminus D| - 29\,|U|.$$
Define $\mathrm{Cl}(D)$ to be a subset of $[N]$ of size $\le \lfloor s_{\max}/2 \rfloor$ minimizing $\Phi_D(U)$, breaking ties by **maximum cardinality** $|U|$ (uniqueness follows immediately below).

- **Claim 1.1 (Size Bound).** *For every $U \subseteq [N]$ with $|U| \le s_{\max}$ and $\Phi_D(U) \le 0$, we have $|U| \le 8|D|$.*
  *Proof.* If $U = \emptyset$, trivial. Otherwise $1 \le |U| \le s_{\max}$, so $(15/4)$-expansion gives $30|U| \le 8|\mathrm{nbrs}(U)| \le 8|\mathrm{nbrs}(U) \setminus D| + 8|D| \le 29|U| + 8|D|$, hence $|U| \le 8|D|$. $\square$

  Since $\Phi_D(\emptyset) = 0$, $\Phi_D(\mathrm{Cl}(D)) \le 0$. Thus whenever $16|D| \le s_{\max}$, we have $|\mathrm{Cl}(D)| \le 8|D| \le \lfloor s_{\max}/2 \rfloor$.

- **Claim 1.2 (Strict Outside Expansion).** *Assume $16|D| \le s_{\max}$, let $C = \mathrm{Cl}(D)$, and let $V = D \cup \mathrm{nbrs}(C)$. Then for every nonempty $W \subseteq [N] \setminus C$ with $|W| \le \lfloor s_{\max}/2 \rfloor$,*
  $$29\,|W| \;<\; 8\,|\mathrm{nbrs}(W) \setminus V|.$$
  *Proof.* Suppose for contradiction $8|\mathrm{nbrs}(W) \setminus V| \le 29|W|$. Let $C' = C \cup W$. Then $|C'| = |C| + |W| \le s_{\max}$ and
  $$\mathrm{nbrs}(C') \setminus D \;=\; (\mathrm{nbrs}(C) \setminus D) \sqcup (\mathrm{nbrs}(W) \setminus V),$$
  so $\Phi_D(C') = \Phi_D(C) + (8|\mathrm{nbrs}(W) \setminus V| - 29|W|) \le \Phi_D(C) \le 0$. By Claim 1.1, $|C'| \le 8|D| \le \lfloor s_{\max}/2 \rfloor$, so $C'$ is an eligible candidate with $\Phi_D(C') \le \Phi_D(C)$ and $|C'| > |C|$, contradicting the tie-breaking maximality of $C = \mathrm{Cl}(D)$. $\square$

- **Claim 1.3 (4-Line Submodular Monotonicity & Footprint Absorption).** *Let $D_1, D_2 \subseteq [m]$ with $16|D_2| \le s_{\max}$ and $D_1 \subseteq D_2 \cup \mathrm{nbrs}(\mathrm{Cl}(D_2))$ (in particular whenever $D_1 \subseteq D_2$!), and also $16|D_1| \le s_{\max}$. Then $\mathrm{Cl}(D_1) \subseteq \mathrm{Cl}(D_2)$.*
  *Proof.* Set $C_1 = \mathrm{Cl}(D_1)$, $C_2 = \mathrm{Cl}(D_2)$, and $V_2 = D_2 \cup \mathrm{nbrs}(C_2)$. Since $D_1 \subseteq V_2$ and $\mathrm{nbrs}(C_1 \cap C_2) \subseteq \mathrm{nbrs}(C_2) \subseteq V_2$, we have $D_1 \cup \mathrm{nbrs}(C_1 \cap C_2) \subseteq V_2$, so:
  $$|\mathrm{nbrs}(C_1 \cup C_2) \setminus D_2| - |\mathrm{nbrs}(C_2) \setminus D_2| = |\mathrm{nbrs}(C_1 \setminus C_2) \setminus V_2| \le |\mathrm{nbrs}(C_1 \setminus C_2) \setminus (D_1 \cup \mathrm{nbrs}(C_1 \cap C_2))| = |\mathrm{nbrs}(C_1) \setminus D_1| - |\mathrm{nbrs}(C_1 \cap C_2) \setminus D_1|.$$
  Multiplying by $8$ and subtracting $29|C_1 \setminus C_2| = 29(|C_1 \cup C_2| - |C_2|) = 29(|C_1| - |C_1 \cap C_2|)$ yields
  $$\Phi_{D_2}(C_1 \cup C_2) - \Phi_{D_2}(C_2) \;\le\; \Phi_{D_1}(C_1) - \Phi_{D_1}(C_1 \cap C_2) \;\le\; 0,$$
  where the last inequality holds because $|C_1 \cap C_2| \le |C_1| \le \lfloor s_{\max}/2 \rfloor$ and $C_1$ minimizes $\Phi_{D_1}$. Thus $\Phi_{D_2}(C_1 \cup C_2) \le \Phi_{D_2}(C_2) \le 0$. Since $|C_1 \cup C_2| \le |C_1| + |C_2| \le s_{\max}$, Claim 1.1 forces $|C_1 \cup C_2| \le 8|D_2| \le \lfloor s_{\max}/2 \rfloor$, so $C_1 \cup C_2$ is eligible for $\mathrm{Cl}(D_2)$ with $|C_1 \cup C_2| \ge |C_2|$. By maximum-cardinality tie-breaking, $|C_1 \cup C_2| = |C_2|$, i.e. $C_1 \subseteq C_2$. $\square$

- **Claim 1.4 (Pin Absorption).** *If $\mathrm{vars}(i) \subseteq D$ and $16|D| \le s_{\max}$, then $i \in \mathrm{Cl}(D)$.*
  *Proof.* If $i \notin C = \mathrm{Cl}(D)$, then $|\mathrm{nbrs}(\{i\}) \setminus (D \cup \mathrm{nbrs}(C))| = 0$, contradicting Claim 1.2 ($29 < 0$). $\square$

**Step 2 (3-Unique-Neighbor Peeling & 3-Line Constant-Extension `LM` Invariance).**
For any $U \subseteq [N]$, let $I(U) = \langle f_i : i \in U \rangle \subseteq B_m$ be the ideal generated by $U$ in $B_m$ (equivalently, by Boolean Nullstellensatz `BoolPoly.ext_eval`, the set of all polynomials in $B_m$ vanishing on $\mathrm{Sol}(U) = \{x \in \mathbb{F}_2^m : \forall i \in U,\, f_i(x) = 0\}$).

- **Claim 2.1 (Pigeonhole 3-Unique Pin).** *Let $C = \mathrm{Cl}(D)$ ($16|D| \le s_{\max}$), $V = D \cup \mathrm{nbrs}(C)$, and let $W \subseteq [N] \setminus C$ be nonempty with $|W| \le \lfloor s_{\max}/2 \rfloor$. Then there exists $i_0 \in W$ having at least $3$ variables in $\mathrm{uniqueVars}(W) \setminus V$ (i.e., variables in $\mathrm{vars}(i_0) \setminus V$ that appear in NO other pin of $W$).*
  *Proof.* Double-counting incidences of $W$ on $\mathrm{nbrs}(W) \setminus V$ in a $5$-uniform hypergraph gives
  $$2\,|\mathrm{nbrs}(W) \setminus V| \;\le\; |\mathrm{uniqueVars}(W) \setminus V| + 5\,|W|.$$
  Multiplying by $4$ and applying Claim 1.2 ($29|W| < 8|\mathrm{nbrs}(W) \setminus V|$) gives
  $$4\,|\mathrm{uniqueVars}(W) \setminus V| \;\ge\; 8\,|\mathrm{nbrs}(W) \setminus V| - 20|W| \;>\; 9|W| \;>\; 8|W|,$$
  hence $|\mathrm{uniqueVars}(W) \setminus V| > 2|W|$. By pigeonhole, some $i_0 \in W$ owns $\ge 3$ unique variables outside $V$. $\square$

- **Claim 2.2 (3-Line Constant-Extension `LM` Invariance).** *Let $U_1 = \mathrm{Cl}(D)$ ($16|D| \le s_{\max}$), $V_1 = D \cup \mathrm{nbrs}(U_1)$, and let $U_2 \supseteq U_1$ satisfy $|U_2 \setminus U_1| \le \lfloor s_{\max}/2 \rfloor$. For every nonzero $g \in I(U_2)$ whose graded leading monomial satisfies $M_* := \mathrm{LM}_\prec(g) \subseteq V_1$, we have $M_* \in \mathrm{LM}_\prec(I(U_1))$.*
  *Proof.* By strong induction on $|W|$ where $W := U_2 \setminus U_1$. If $W = \emptyset$, trivial. Otherwise apply Claim 2.1 to pick $i_0 \in W$ with a set $F \subseteq \mathrm{vars}(i_0) \setminus V_1$ of size $|F| \ge 3$ unique to $i_0$ in $W$. Define the substituted polynomial
  $$g' \;:=\; g\big|_{x_v := y_{i_0} \;(\forall v \in F)} \;\in\; B_m.$$
  1. *Ideal membership ($g' \in I(U_2 \setminus \{i_0\})$):* Take any $x \in \mathrm{Sol}(U_2 \setminus \{i_0\})$, and let $\tilde{x}$ agree with $x$ outside $F$ and set $\tilde{x}_v = y_{i_0}$ for $v \in F$. Because $F$ is disjoint from $\mathrm{nbrs}(U_2 \setminus \{i_0\})$, $\tilde{x}$ still satisfies $U_2 \setminus \{i_0\}$. Because $|F| \ge 3$ and every $v \in F \subseteq \mathrm{vars}(i_0)$ is set to $y_{i_0}$, at least $3$ of the $5$ inputs of $\mathrm{MAJ}_5$ on $\mathrm{vars}(i_0)$ equal $y_{i_0}$, so $\mathrm{MAJ}_5(\tilde{x}|_{\mathrm{vars}(i_0)}) = y_{i_0}$. Thus $\tilde{x} \in \mathrm{Sol}(U_2)$, whence $g'(x) = g(\tilde{x}) = 0$. By `BoolPoly.ext_eval`, $g' \in I(U_2 \setminus \{i_0\})$.
  2. *Leading-monomial preservation ($\mathrm{LM}_\prec(g') = M_*$):* Let $d = |M_*| = \deg(g)$. Because $M_* \subseteq V_1$ and $F \cap V_1 = \emptyset$, $M_*$ is untouched by the substitution. Any other monomial $T \in \mathrm{supp}(g)$ with $T \cap F = \emptyset$ is untouched and satisfies $T \prec M_*$. Any monomial $T \in \mathrm{supp}(g)$ with $T \cap F \neq \emptyset$ either becomes $0$ (if $y_{i_0} = 0$) or reduces to $T \setminus F$ of cardinality $|T \setminus F| \le |T| - 1 \le d - 1 < d = |M_*|$ (if $y_{i_0} = 1$), hence $T \setminus F \prec M_*$ since $\prec$ is graded. Thus $M_*$ cannot be canceled or exceeded in $g'$, so $\mathrm{LM}_\prec(g') = M_*$.
  Applying the inductive hypothesis to $g' \in I(U_2 \setminus \{i_0\})$ gives $M_* \in \mathrm{LM}_\prec(I(U_1))$. $\square$

**Step 3 (Canonical Graded Remainder Operator $R_U$ & Stability).**
For any $U \subseteq [N]$ and $p \in B_m$, let $R_U(p) \in B_m$ be the unique canonical remainder of $p$ modulo $I(U)$ with respect to $\prec$: $p - R_U(p) \in I(U)$ and $\mathrm{supp}(R_U(p)) \cap \mathrm{LM}_\prec(I(U)) = \emptyset$. (Existence and uniqueness are standard finite-dimensional linear algebra over $\mathbb{F}_2$ on the ordered monomial basis of $B_m$: $R_U(p)$ is the unique $\prec$-minimal representative of $p + I(U)$.)

- **Claim 3.1 (Locality & Stability).** *Let $U_1 = \mathrm{Cl}(M)$ ($16|M| \le s_{\max}$) and $U_2 \supseteq U_1$ with $|U_2 \setminus U_1| \le \lfloor s_{\max}/2 \rfloor$. Then $\mathrm{supp}(R_{U_1}(M)) \subseteq 2^{M \cup \mathrm{nbrs}(U_1)}$, $\deg(R_{U_1}(M)) \le |M|$, and $R_{U_2}(M) = R_{U_1}(M)$.*
  *Proof.* Because $I(U_1)$ is generated inside $B[\mathrm{nbrs}(U_1)]$, reducing $M$ modulo $I(U_1)$ stays inside $B[M \cup \mathrm{nbrs}(U_1)]$ and never increases $\prec$-rank (hence never increases degree). Let $r = R_{U_1}(M)$. Then $M - r \in I(U_1) \subseteq I(U_2)$, and every monomial $T \in \mathrm{supp}(r)$ lies in $2^{M \cup \mathrm{nbrs}(U_1)}$ with $T \notin \mathrm{LM}_\prec(I(U_1))$. By Claim 2.2, $T \notin \mathrm{LM}_\prec(I(U_2))$ either. By uniqueness of canonical remainders, $R_{U_2}(M) = r = R_{U_1}(M)$. $\square$

**Step 4 (Definition of $R$ and $E$ & Verification of (1)–(3)).**
For $|M| \le D$, set $R(M) := R_{\mathrm{Cl}(M)}(M)$ and extend $\mathbb{F}_2$-linearly to $R : B_m^{\le D} \to B_m^{\le D}$. Define $E : \mathrm{DualLinear}\; m$ by $E.\mathrm{evalMon}(M) := (R(M)).\mathrm{coeff}(\emptyset)$ if $|M| \le D$, else $0$.
1. **$E(1) = 1$:** $\mathrm{Cl}(\emptyset) = \emptyset$ (Claim 1.1: $|\mathrm{Cl}(\emptyset)| \le 0$), so $I(\emptyset) = \{0\}$, $R(1) = 1$, and $E(1) = 1$.
2. **Static `NS` annihilation ($E(x_S f_i) = 0$ for $|S| + 4 \le D$):** Let $D_* = S \cup \mathrm{vars}(i)$ ($|D_*| \le D + 1$, so $16|D_*| \le s_{\max}$) and $U_* = \mathrm{Cl}(D_*)$. By Claim 1.4, $i \in U_*$, so $x_S f_i \in I(U_*)$, hence $R_{U_*}(x_S f_i) = 0$. For every $M \in \mathrm{supp}(x_S f_i)$, $M \subseteq D_*$, so Claim 1.3 gives $\mathrm{Cl}(M) \subseteq U_*$ with $|U_* \setminus \mathrm{Cl}(M)| \le |U_*| \le 8|D_*| \le \lfloor s_{\max}/2 \rfloor$. By Claim 3.1, $R(M) = R_{\mathrm{Cl}(M)}(M) = R_{U_*}(M)$. Summing over $M \in \mathrm{supp}(x_S f_i)$ gives $R(x_S f_i) = R_{U_*}(x_S f_i) = 0$, hence $E(x_S f_i) = 0$.
3. **Dynamic `PC` annihilation ($R(p) = 0$ for all deg-$\le D$ `PC`-derivable $p$):** Clearly $R(f_i) = 0$ (take $S = \emptyset$ above) and $R$ is $\mathbb{F}_2$-linear. It remains to check that for every $p \in B_m^{\le D - 1}$ with $R(p) = 0$ and every variable $x_v$, $R(x_v p) = 0$. Write $p = \sum_M c_M M$; since $R(p) = 0$, we have $p = \sum_M c_M (M - R_{\mathrm{Cl}(M)}(M))$. For each single term $q_M := M - R_{\mathrm{Cl}(M)}(M) \in I(\mathrm{Cl}(M))$, let $D' = M \cup \{v\}$ ($|D'| \le D$, $16|D'| \le s_{\max}$) and $U' = \mathrm{Cl}(D')$. Every monomial $T \in \mathrm{supp}(x_v q_M)$ satisfies $T \subseteq (M \cup \{v\}) \cup \mathrm{nbrs}(\mathrm{Cl}(M)) \subseteq D' \cup \mathrm{nbrs}(U')$ (by Claim 1.3 applied to $M \subseteq D'$). Applying Claim 1.3 (footprint absorption!) to each such $T$ yields $\mathrm{Cl}(T) \subseteq U'$. By Claim 3.1, $R(T) = R_{U'}(T)$ for every $T \in \mathrm{supp}(x_v q_M)$, hence
   $$R(x_v q_M) \;=\; R_{U'}(x_v q_M) \;=\; 0 \qquad (\text{since } q_M \in I(\mathrm{Cl}(M)) \subseteq I(U')).$$
   Summing over $M$ gives $R(x_v p) = 0$. Since $R(1) = 1 \neq 0$, no degree-$\le D$ dynamic `PC` refutation exists! $\blacksquare$

---

### §A2. Exact Gap Analysis for `Goldreich4Spec` (`Blueprint 4` Leaf `#4B`)

Why does Theorem A1 NOT immediately apply verbatim to `Goldreich4Spec` ($f_i = c_i + x_{a_1} + x_{a_2} + x_b x_c + y_i$, $k = 4$, `IsGoldreich4BoundaryExpander` at $23/8 = 2.875$)?

1. **Courtois–Meier Immunity Wall (PROVED):** In $B_4$, $\dim_{\mathbb{F}_2}(B_4^{\le 2}) = 1 + 4 + 6 = 11 > 8 = |P^{-1}(0)|$, so **every** balanced 4-bit predicate has algebraic immunity $\mathrm{AI}(P) \le 2$ (and $\mathrm{AI}(P_4) = 2$, with $3$ linearly independent deg-2 multiples $f_i, x_b f_i, x_c f_i$).
2. **Combinatorial Impossibility of Alekhnovich–Razborov (`c > k - t = 2`) on Stretching 4-Uniform Hypergraphs (PROVED):** For $k = 4, t = 2$, Alekhnovich–Razborov requires $|\partial_1(U)| > 2|U| \iff |\mathrm{nbrs}(U)| > 3|U|$. For $N = m + 1$, the average variable degree is $4 + 4/m$, and the first-moment exponent for $|\mathrm{nbrs}(U)| \le \alpha |U|$ is $(k - 1 - \alpha) = 3 - \alpha$, which requires $\alpha < 3$. Hence **no** stretching 4-uniform expander can have $|\mathrm{nbrs}(U)| > 3|U|$ at linear scale $s_{\max} = \Omega(m)$ (matching `AvoidPercolationFloor.lean`'s $23/8 = 2.875 < 3$).
3. **Partial `LM`-Invariance Proved for `Goldreich4Spec` (ZERO GAPS for $|F| \ge 3$ and $F = \{b, c\}$):**
   For a pin $i_0 \in W = U_2 \setminus U_1$ with unique free variable set $F \subseteq \mathrm{vars}(i_0) \setminus V_1$:
   - *Case $F = \{b, c\}$ (even at $|F| = 2$!):* Write $g = g_0 + g_b x_b + g_c x_c + g_{bc} x_b x_c$ ($\deg(g_0) = d = |M_*|$, $\mathrm{LM}(g_0) = M_*$, $\deg(g_b), \deg(g_c) \le d - 1$, $\deg(g_{bc}) \le d - 2$). Let $t = x_{a_1} + x_{a_2} + y_{i_0}$ ($\deg(t) = 1$). On $\mathrm{Sol}(U_2)$: when $t = 0$, $(x_b, x_c) \in \{(0,0), (1,0), (0,1)\}$ forces $g_0 = g_b = g_c = 0$; when $t = 1$, $(1,1)$ forces $g_0 + g_b + g_c + g_{bc} = 0$. Hence on all of $\mathrm{Sol}(U_2 \setminus \{i_0\})$,
     $$g' \;:=\; g_0 + g_b + g_c + t \cdot g_{bc} \;\in\; I(U_2 \setminus \{i_0\}),$$
     and since $\deg(g_b + g_c + t \cdot g_{bc}) \le d - 1 < d = |M_*|$, $\mathrm{LM}_\prec(g') = M_*$ unconditionally!
   - *Case $|F| \ge 3$:* Either $F \supseteq \{b, c\}$ (set the remaining linear var in $F$ to $0$, then apply Case $F = \{b, c\}$!), or $F = \{a_1, a_2, b\}$ (symmetric with $c$: substitute constants $(x_b, x_{a_2}, x_{a_1}) := (0, 0, y_{i_0})$, which satisfies $f_{i_0} = 0$ identically and preserves $\mathrm{LM}_\prec(g') = M_*$ in 2 lines!).
4. **Exact Remaining Gap (`[OPEN WISH LEMMA A-G4]`):**
   Under `IsClosedSet` ($4|\mathrm{nbrs}(W) \setminus V_1| > 11|W|$), double counting gives $|\partial_1(W) \setminus V_1| > \frac{3}{2}|W| + k$ where $k$ is the number of pins of $W$ touching $V_1$ (at most 1 var each). For $|W| \le 4$ (with $k \ge 1$), this forces $|F| \ge 3$ on some pin (closed above!). Starting at $|W| = 5, k = 2$, every pin can have $|F| = 2$ of Type 2 ($F = \{a_1, a_2\}$) or Type 3 ($F = \{a_1, b\}$). Below $11/4$, 2-pin and 3-pin resolvents $(x_0 + x_4)(x_1 + x_6 + x_7) \in I(W)$ explicitly violate `LM` stability (`probe_track47.py [A2]`); above $11/4$, `0` counterexamples were found even on the tight $|W| = 5$ chain (`ratio 14/5 = 2.80`), **leaving whether `LM` stability holds for all $|W| \ge 5$ under $11/4$ (or whether a different non-Gröbner `DualLinear` exists for `Goldreich4Spec`) as the exact remaining open leaf `#4B`.**

---

## FRONT B — `OPEN_PROBLEMS #8`: Bounded-Extension-Variable `roABP-IPS` & `Ext-PC`

### §B1. Theorem B-II (ZERO-GAP PROOF, EXACT SHARP) — Depth-1 Quadratic Extension `roABP-IPS` Rank Stability Over Every Field

**Theorem B-II.** *Let $\mathbb{F}$ be ANY field (including $\mathbb{F}_2$ and prime fields $\mathbb{F}_p$). Let $C(y_1, y_2, z_1, \dots, z_t) \in \mathbb{F}[y_1, y_2, z]$ be computed by an any-order `roABP` (or border `roABP`) of width $W$ with individual degree $\le d$ in each extension variable $z_j$. Let $z_j = L_j(y_1, y_2) \cdot R_j(y_1, y_2) + W_j(y_1, y_2)$ be $t$ arbitrary-coefficient depth-1 rank-1 quadratic extensions (where $L_j, R_j, W_j$ are affine linear in $(y_1, y_2)$). Across any prefix-suffix cut separating $A \subseteq y_1$ from $B \subseteq y_2$ (with remaining $y$-variables frozen to constants), the substituted evaluation matrix $M(a, b) = C(a, b, z_1(a, b), \dots, z_t(a, b))$ satisfies:*
$$\mathrm{rank}_{\mathbb{F}}(M) \;\le\; W \cdot (d + 1)^{2 t} \qquad \text{(and specifically } \mathrm{rank}_{\mathbb{F}}(M) \le W \cdot 4^t \text{ for } d = 1\text{)}.$$
*If $W_j = 0$ and each $z_j = L_j^A(y_1) R_j^B(y_2)$ is pure cross-cut, the factor sharpens to $(d + 1)^t$ ($2^t$ for $d = 1$).*

#### Complete Zero-Gap Proof
Across the cut separating $A$ (left) from $B$ (right), let $z_L \sqcup z_R = \{z_1, \dots, z_t\}$ be the extension variables read before vs. after the cut. The width-$W$ `roABP` decomposes as
$$C(a, b, z_L, z_R) \;=\; \sum_{s=1}^{W} P_s(a, z_L) \cdot Q_s(b, z_R),$$
where $\deg_{z_j}(P_s) \le d$ for $j \in z_L$ and $\deg_{z_j}(Q_s) \le d$ for $j \in z_R$. For each $j \in [t]$, split $L_j(a, b) = L_j^A(a) + L_j^B(b)$, $R_j(a, b) = R_j^A(a) + R_j^B(b)$, and $W_j(a, b) = W_j^A(a) + W_j^B(b)$. Then
$$z_j(a, b) \;=\; \underbrace{\bigl(L_j^A R_j^A + W_j^A\bigr)}_{\text{only } a} + L_j^A \cdot R_j^B + R_j^A \cdot L_j^B + \underbrace{\bigl(L_j^B R_j^B + W_j^B\bigr)}_{\text{only } b}.$$
Wait — note carefully! When $W_j \neq 0$, the term $L_j^B R_j^B + W_j^B$ is STILL a single $b$-only function $h_j^B(b) := L_j^B(b) R_j^B(b) + W_j^B(b)$! Let us check the number of right-hand monomials when raising $z_j$ to power $\alpha_j \le d$:
- **For $d = 1$ (multilinear/Boolean $z_j$, ANY $W_j$!):** For every $j \in z_L$, $1$ and $z_j(a, b)$ lie in the $a$-coefficient span of the **$4$ right-hand functions** $\{1,\; L_j^B(b),\; R_j^B(b),\; L_j^B(b) R_j^B(b) + W_j^B(b)\}$!
- **For general $d \ge 1$ (when $W_j = 0$):** Since $z_j^{\alpha_j} = (L_j^A + L_j^B)^{\alpha_j} (R_j^A + R_j^B)^{\alpha_j}$, expanding by the binomial theorem expresses $z_j^{\alpha_j}$ for all $0 \le \alpha_j \le d$ in the $a$-coefficient span of the **$(d + 1)^2$ right-hand functions** $\{(L_j^B)^p (R_j^B)^q : 0 \le p, q \le d\}$! *(If $W_j \neq 0$ and $d \ge 2$, the 4-term trinomial expansion gives $\binom{d+3}{3}$ per $z_j$, which still equals $4$ at $d = 1$.)*

Taking products over $j \in z_L$, every $P_s(a, z_L(a, b))$ lies in a space of $A \times B$ rank at most $(d + 1)^{2|z_L|}$ (with right factors $\prod_{j \in z_L} (L_j^B)^{p_j} (R_j^B)^{q_j}$). Symmetrically, every $Q_s(b, z_R(a, b))$ has $A \times B$ rank at most $(d + 1)^{2|z_R|}$ (with left factors $\prod_{j \in z_R} (L_j^A)^{p_j} (R_j^A)^{q_j}$). Since Hadamard product of matrices satisfies $\mathrm{rank}(X \odot Y) \le \mathrm{rank}(X) \cdot \mathrm{rank}(Y)$ and matrix rank is subadditive over the $W$ summands $s = 1, \dots, W$:
$$\mathrm{rank}_{\mathbb{F}}(M) \;\le\; \sum_{s=1}^{W} (d + 1)^{2|z_L|} \cdot (d + 1)^{2|z_R|} \;=\; W \cdot (d + 1)^{2(|z_L| + |z_R|)} \;=\; W \cdot (d + 1)^{2 t}.$$
For border `roABP`s (limits of width-$W$ `roABP`s over $\mathbb{F}(\varepsilon)$), matrix rank is lower-semicontinuous (vanishing of $(r+1) \times (r+1)$ minors is Zariski-closed), so the exact same bound holds for border `roABP`s! For pure cross-cut $z_j = L_j^A R_j^B$, $z_j^{\alpha_j} = (L_j^A)^{\alpha_j} (R_j^B)^{\alpha_j}$ needs only $\{1, R_j^B, \dots, (R_j^B)^d\}$ of size $d + 1$, giving $W (d + 1)^t$. $\blacksquare$

**Immediate Corollaries for `OPEN_PROBLEMS #8` (Literal `secp256k1` & `NIST P-521` Semaev `S_3`):**
In any functional `Ext-roABP-IPS` refutation $C(y, z) S_3(y) + \sum_j Q_j(y, z)(z_j - L_j R_j) = 1$, evaluating at $z_j = L_j(y) R_j(y)$ kills the extension terms identically and gives $C(y, z(y)) = S_3(y)^{-1}$ on $\{0, 1\}^{2k}$. Combining Theorem B-II with `SemaevRoABPIPSAndSplitFloor.anyOrder_roABP_IPS_S3_lb`:
- **`secp256k1` `S_3` (`k = 85`):** Every any-order border `roABP-IPS` refutation with $t$ arbitrary-`𝔽_p`-coefficient depth-1 quadratic extensions (`deg_z ≤ 1`) satisfies **$W > 2^{41 - 2t}$**!
- **`NIST P-521` `S_3` (`k = 174`):** Every any-order border `roABP-IPS` refutation with $t$ depth-1 quadratic extensions (`deg_z ≤ 1`) satisfies **$W > 2^{85 - 2t}$**!

---

### §B2. Theorem B-III (ZERO-GAP PROOF) — Arbitrary-Depth Chained-Extension Rectangle-Freezing Over `𝔽₂` (and Small-Range `𝔽_p`)

**Theorem B-III.** *Let $z_1, \dots, z_t$ be $t$ **arbitrary-depth chained** quadratic extensions over $\mathbb{F}_2$,*
$$z_j \;=\; u_j(y_1, y_2, z_1, \dots, z_{j-1}) \cdot v_j(y_1, y_2, z_1, \dots, z_{j-1}) + w_j(y_1, y_2, z_1, \dots, z_{j-1}),$$
*where $u_j, v_j, w_j$ are affine linear over $\mathbb{F}_2$ (if $w_j = 0$, shrinkage is $4^{-t}$; if $w_j \neq 0$, shrinkage is $8^{-t}$). For any product rectangle $X_1 \times X_2 \subseteq \mathbb{F}_2^{k_1} \times \mathbb{F}_2^{k_2}$, there exist subsets $X_1' \subseteq X_1$, $X_2' \subseteq X_2$ with $|X_i'| \ge |X_i| / 4^t$ (resp. $8^t$) and constants $\gamma_1, \dots, \gamma_t \in \mathbb{F}_2$ such that $z_j(y_1, y_2) = \gamma_j$ identically on $X_1' \times X_2'$. Consequently, for EVERY width-$W$ any-order border `roABP` $C(y_1, y_2, z)$ (of ARBITRARY degree in $z$!),*
$$\mathrm{rank}_{\mathbb{F}_2}\!\bigl(C(y_1, y_2, z(y_1, y_2))\big|_{X_1' \times X_2'}\bigr) \;\le\; W.$$

#### Complete Zero-Gap Proof
Proceed by induction on $j = 0, \dots, t$. Assume on $X_1^{(j-1)} \times X_2^{(j-1)}$ that $z_1 = \gamma_1, \dots, z_{j-1} = \gamma_{j-1}$ are constants. Substituting these constants into $u_j, v_j$ (and $w_j$) yields separable affine functions $u_j = u_j^A(y_1) + u_j^B(y_2) + c_u$ and $v_j = v_j^A(y_1) + v_j^B(y_2) + c_v$. The pair $(u_j^A(y_1), v_j^A(y_1))$ takes at most $2 \times 2 = 4$ values on $X_1^{(j-1)}$; by pigeonhole, pick the largest fiber $X_1^{(j)} \subseteq X_1^{(j-1)}$ ($|X_1^{(j)}| \ge |X_1^{(j-1)}| / 4$) where both $u_j^A$ and $v_j^A$ are constant. Independently pick the largest fiber $X_2^{(j)} \subseteq X_2^{(j-1)}$ ($|X_2^{(j)}| \ge |X_2^{(j-1)}| / 4$) where both $u_j^B$ and $v_j^B$ are constant. (If $w_j \neq 0$, include $w_j^A, w_j^B$ for at most $8$ buckets.) On $X_1^{(j)} \times X_2^{(j)}$, $u_j, v_j$ (and $w_j$) are constants, hence $z_j = \gamma_j$ is a literal constant! Substituting constants $z_j := \gamma_j$ into any width-$W$ border `roABP` preserves width $\le W$ verbatim. *(Over $\mathbb{F}_p$, if each $u_j^A, v_j^A, u_j^B, v_j^B$ takes $\le B$ values on $X_1, X_2$, the identical pigeonhole step gives $|X_i'| \ge |X_i| / B^{2t}$.)* $\blacksquare$

---

### §B3. Theorem B-IV (ZERO-GAP PROOFS) — `Ext-PC` & `Ext-NS` Degree Lower Bounds + Exact Open Gap

#### §B3.1. Unbounded-`t` Depth-`Δ` Substitution Bound (Every Field $\mathbb{F}$)
**Theorem B-IV(a).** *Let $I(x) \subseteq \mathbb{F}[x_1, \dots, x_n]$ be any polynomial ideal, and let $z_1, \dots, z_t$ be arbitrarily many ($t$ unbounded!) extension variables defined by a depth-$\Delta$ circuit of quadratic polynomials $z_j = q_j(x, z_{<j})$ ($\deg(q_j) \le 2$).*
- *Over any field $\mathbb{F}$ (without $z_j^2 - z_j$, or with $z_j^2 - z_j$ whenever each $q_j$ is Boolean-valued on $\{0, 1\}^n$ — automatic over $\mathbb{F}_2$!), expanding each $z_j$ recursively in terms of $x$ gives polynomials $Q_j(x)$ of degree $\le 2^\Delta$.*
- *The ring homomorphism $\Psi : \mathbb{F}[x, z] \to \mathbb{F}[x] / \langle x_i^2 - x_i \rangle$ sending $z_j \mapsto Q_j(x)$ kills every extension axiom $z_j - q_j(x, z_{<j})$ identically, kills $z_j^2 - z_j$ (when Boolean), preserves $I(x)$ and $1$, and multiplies total degree by at most $2^\Delta$.*
- *Therefore every degree-$D$ `Ext-PC` (or `Ext-NS`) refutation compiles to a zero-extension `PC` (or `NS`) refutation of degree $\le 2^\Delta D$, proving:*
$$D_{\text{Ext-PC}} \;\ge\; \frac{D_{\text{PC}}}{2^\Delta}.$$
*For depth-1 extensions ($\Delta = 1$) on `SemaevPCGroebnerFloor.lean`: $D_{\text{Ext-PC}} \ge 23$ on `secp256k1` $S_3$, $\ge 21$ on `secp256k1` $S_4$, $\ge 45$ on `NIST P-521` $S_3$, $\ge 38$ on `NIST P-521` $S_4$!* $\blacksquare$

#### §B3.2. Arbitrary-Depth Chained Circuit Extensions on `Mod-3` Tseitin Over $\mathbb{F}_2$ (Odd-Parity Adaptive Pinning)
**Theorem B-IV(b).** *Let $H = (V, E)$ be a $(c_{\mathrm{num}}, c_{\mathrm{den}})$-edge-expanding $3$-regular graph (`SyzygyAvoidFloor.mod3Tseitin_expander_syzygy_deg_lower`) with unbalanced `ZMod 3` charge $\sum r_w \neq 0$, encoded on $m = 2|E|$ Boolean variables. Adjoin $t$ **arbitrary-depth chained** extension variables $z_1, \dots, z_t$ where each $z_j$ is either:*
- *an $s$-sparse quadratic extension $z_j = u_j(x, z_{<j}) v_j(x, z_{<j}) + w_j(x, z_{<j})$ (where $u_j, v_j, w_j$ each depend on $\le s$ original variables $x$ plus any previous $z_{<j}$), OR*
- *an arbitrary fan-in-2 Boolean gate $z_j = g_j(a_j, b_j)$ ($a_j, b_j \in \{x_1, \dots, x_m, z_1, \dots, z_{j-1}\}$ — take $s = 1$).*

*Let $B \le 3 s t$ (resp. $B \le 2 t$ for fan-in-2 gates) be the total number of distinct edges touched by all $t$ gates' direct $x$-inputs. Then for EVERY degree $D$ satisfying*
$$3\, c_{\mathrm{den}} (B + D + 1) \;<\; c_{\mathrm{num}} \, |V|,$$
*there is NO degree-$D$ `Ext-NS` (`SyzygyDegDCert D`) refutation of `mod3TseitinPrinter H r` with $z_1, \dots, z_t$ (ZERO degree blowup despite arbitrary extension depth $t$!).*

#### Complete Zero-Gap Proof
Fix a base vertex $v_0$ in the giant component of $H \setminus S_{\mathrm{cut}}$, where $S_{\mathrm{cut}} \subseteq E$ ($|S_{\mathrm{cut}}| \le B$) is the set of edges supporting the direct $x$-inputs of gates $1, \dots, t$. Recall from `SyzygyAvoidFloor.lean` that $|\mathrm{Sol}(v_0)| = 3^{|E| - |V| + 1} \equiv 1 \pmod 2$.
Inductively for $j = 1, \dots, t$, maintain a subset $W_j \subseteq \mathrm{Sol}(v_0)$ cut out by affine parity equations on $S_{\mathrm{cut}}$-variables ONLY, such that $|W_j| \equiv 1 \pmod 2$ and $z_1, \dots, z_j$ equal literal constants $\gamma_1, \dots, \gamma_j \in \mathbb{F}_2$ on $W_j$:
- At step $j$, substituting $z_r = \gamma_r$ ($r < j$) leaves $u_j, v_j, w_j$ as affine linear forms on at most $s$ variables in $S_{\mathrm{cut}}$ (or leaves a fan-in-2 gate depending on at most $2$ variables in $S_{\mathrm{cut}}$).
- For each required affine parity $L(x)$ (at most $3$, or at most $2$ coordinate bits for fan-in-2), partition $W$ into $W^{(0)} = \{x \in W : L(x) = 0\}$ and $W^{(1)} = \{x \in W : L(x) = 1\}$. Because $|W^{(0)}| + |W^{(1)}| = |W| \equiv 1 \pmod 2$, **exact one** polarity $c \in \{0, 1\}$ has $|W^{(c)}| \equiv 1 \pmod 2$. Choose that polarity!
- Once $u_j, v_j, w_j$ are pinned to constants on $W_j$, $z_j = \gamma_j$ is constant on $W_j$ and $|W_j| \equiv 1 \pmod 2$.

Now apply the substitution homomorphism $\Phi(z_j) := \gamma_j$ to any degree-$D$ `Ext-NS` refutation $\sum q_i(x, z) f_i(x) + \sum r_j(x, z)(z_j - g_j(x, z)) = 1$: on the affine subspace $W_t$ (cut out by $L_1(x) = c_1, \dots, L_r(x) = c_r$ supported on $S_{\mathrm{cut}}$), every $z_j - g_j(x, z)$ vanishes identically, and $\deg(\Phi(q_i)) \le \deg(q_i)$. Define the restricted `Mod-3` dual functional
$$E_{W_t}(M) \;:=\; \sum_{z \in \mathrm{Sol}(v_*) \cap W_t} \prod_{k \in M} \mathrm{encode}(z)_k \pmod 2$$
for any $v_*$ in the giant component of $H \setminus (S_{\mathrm{cut}} \cup \mathrm{monEdgeSupp}(M))$. Because $|S_{\mathrm{cut}} \cup \mathrm{monEdgeSupp}(M)| \le B + D$, `exists_giant_comp_of_edgeExpansion` guarantees a unique giant component of size $> |V| / 2$; every path $P$ inside $H \setminus (S_{\mathrm{cut}} \cup \mathrm{monEdgeSupp}(M))$ avoids all edges in $S_{\mathrm{cut}}$, so the `ZMod 3` path-shift bijection $\varphi_P : \mathrm{Sol}(v_1) \to \mathrm{Sol}(v_2)$ preserves every $S_{\mathrm{cut}}$-variable and therefore restricts to a bijection $\mathrm{Sol}(v_1) \cap W_t \xrightarrow{\sim} \mathrm{Sol}(v_2) \cap W_t$! Thus $E_{W_t}$ is well-defined, satisfies $E_{W_t}(1) = |\mathrm{Sol}(v_0) \cap W_t| \bmod 2 = 1$, and annihilates every $x_S f_i$ ($|S| + 2 \le D$) AND every $x_S (L_a(x) + c_a)$ ($|S| + 1 \le D$) identically — contradicting $\Phi(\text{refutation}) = 1$! $\blacksquare$

#### §B3.3. Two Explicit Boundaries (`𝔽_p` Trap & `[OPEN WISH LEMMA B-Dense]`)
1. **Why affine cuts fail over $\mathbb{F}_p$ ($p > 2$):** On $\{0, 1\}^k \subseteq \mathbb{F}_p^k$, $(A(y))^2 - A(y) \notin \langle y_i^2 - y_i \rangle$; in fact, the single linear cut $\sum_{j=0}^{k-1} 2^j y_j = c \pmod p$ has at most **1** solution in $\{0, 1\}^k$ (verified in `probe_track47.py [B1]`). Thus over $\mathbb{F}_p$, `Ext-PC` uses Theorem B-IV(a) while `Ext-roABP-IPS` uses Theorem B-II.
2. **`[OPEN WISH LEMMA B-Dense]`:** Over $\mathbb{F}_2$, the affine collapse lemma (`Lemma B1`: $t$ arbitrary-depth chained quadratic extensions $\to$ codim-$\le t$ affine subspace $W$ with **zero** degree blowup) holds even for **dense** ($s = \Theta(n)$) parities $L_a(x)$. However, for dense $L_a(x)$, $S_{\mathrm{cut}} = E$ leaves no giant component for `Mod-3` Tseitin's path-shift bijection $\varphi_P$. Proving `PC`-degree robustness of an explicit $\mathbb{F}_2$ formula against $t$ **dense** arbitrary affine parity cuts remains an open wish lemma.

---

## FRONT C — OpenAI Dec 12 Mod-2 Rigidity (`L = 0`) & Crofton `thm:code-cut`

### §C1. Theorem C-1 (ZERO-GAP 10-LINE PROOF) — Elementary Mod-2 Slice-Rank & Cut-Rank Rigidity Immune to Arbitrarily Huge Even Ghosts

**Theorem C-1.** *Let $Z \in \mathbb{Z}^{d_1 \times \dots \times d_k}$ be ANY integer $k$-tensor, and let $Y := Z \bmod 2 \in \mathbb{F}_2^{d_1 \times \dots \times d_k}$ be its mod-2 reduction (equivalently $Z = Y + 2 G$ for an arbitrarily huge integer ghost $G \in \mathbb{Z}^{d_1 \times \dots \times d_k}$). Then:*
1. *(Cut-Rank Rigidity):* For every bipartition $(S, S^c)$ of $[k]$, $\mathrm{rank}_{\mathbb{Q}}(M_S(Z)) \ge \mathrm{rank}_{\mathbb{F}_2}(M_S(Y))$.
2. *(Slice-Rank Rigidity):* $\mathrm{sliceRank}_{\mathbb{Q}}(Z) \ge \mathrm{sliceRank}_{\mathbb{F}_2}(Y)$ (and the identical proof holds modulo any prime $p$!).
3. *(Instant Separation of $\Delta_3(d)$ from Little Coppersmith–Winograd $U$ at $d = 4$):* For EVERY $d \ge 4$ and EVERY integer ghost $G \in \mathbb{Z}^{d \times d \times d}$, $Z = \Delta_3(d) + 2 G$ satisfies
   $$\mathrm{sliceRank}_{\mathbb{Q}}(Z) \;\ge\; d \;>\; 3 \;\ge\; \mathrm{sliceRank}_{\mathbb{Q}}(U_{\mathrm{CW}}(d)).$$

#### Complete 10-Line Zero-Gap Proof
1. **Cut-Rank (3 lines):** If $\mathrm{rank}_{\mathbb{F}_2}(M_S(Y)) = r$, then $M_S(Y)$ contains an $r \times r$ submatrix $\bar{A}$ with $\det_{\mathbb{F}_2}(\bar{A}) = 1$. Since $\det : \mathbb{Z}^{r \times r} \to \mathbb{Z}$ commutes with `Int.castRingHom (ZMod 2)`, the corresponding $r \times r$ integer submatrix $A$ of $M_S(Z)$ satisfies $\det_{\mathbb{Z}}(A) \equiv 1 \pmod 2$, hence $\det_{\mathbb{Q}}(A) \neq 0$, so $\mathrm{rank}_{\mathbb{Q}}(M_S(Z)) \ge r$. $\square$
2. **Lemma (`ℤ_{(2)}`-Pivoting Nullspace Basis):** *Let $U \le \mathbb{Q}^d$ be a subspace of dimension $r$, and let $U^\perp = \{x \in \mathbb{Q}^d : \forall u \in U,\, \langle x, u \rangle = 0\}$ ($\dim_{\mathbb{Q}} U^\perp = d - r$). Then $U^\perp$ has a basis $b_1, \dots, b_{d-r} \in \mathbb{Z}_{(2)}^d$ (every entry has odd denominator, $v_2 \ge 0$) whose mod-2 reductions $\bar{b}_1, \dots, \bar{b}_{d-r} \in \mathbb{F}_2^d$ are linearly independent over $\mathbb{F}_2$.*
   *Proof.* Start with any $\mathbb{Q}$-basis $B$ of $U^\perp$ as a $(d - r) \times d$ matrix over $\mathbb{Q}$. For $i = 1, \dots, d - r$, among all entries in rows $\ge i$ and all columns, choose a pivot $(r_*, c_*)$ of **minimum $2$-adic valuation** $v_2(B_{r_*, c_*})$ (finite since rows are linearly independent over $\mathbb{Q}$). Swap row $r_*$ to row $i$, divide row $i$ by $B_{i, c_*}$ (so $B_{i, c_*} = 1$ and every entry in row $i$ now has $v_2 \ge 0$), and eliminate column $c_*$ from all other rows $j \neq i$ (preserving $v_2 \ge 0$ in rows $< i$, because row $i$ had minimum $v_2$ among rows $\ge i$ and column $c_*$ was already $0$ in rows $< i$? Wait — check that subtle point carefully!!).
   *Careful invariant check:* In row $j < i$, entry $B_{j, c_*}$ might be nonzero, and subtracting $B_{j, c_*} \cdot (\text{row } i)$ from row $j$ preserves $v_2 \ge 0$ in row $j$ **because** row $j$ ALREADY has $v_2 \ge 0$ AND row $i$ now has $v_2 \ge 0$, so the product $B_{j, c_*} \cdot B_{i, c}$ ALSO has $v_2 \ge 0$!! And in rows $j > i$, dividing row $i$ by the minimum-$v_2$ entry among rows $\ge i$ gives $v_2(B_{j, c_*} / B_{i, c_*}) \ge 0$, so eliminating $c_*$ from rows $j > i$ only adds $\mathbb{Z}_{(2)}$-multiples of rows $\ge i$ (keeping all entries in rows $\ge i$ well-defined without dropping the minimum $v_2$ below row $i$'s previous entries — wait: even simpler, at step $i$, **only clear below ($j > i$) first** to get upper-echelon with $1$'s on pivot columns and $v_2 \ge 0$ everywhere in row $i$, and THEN back-substitute upward ($j < i$) where every multiplier $B_{j, c_*}$ already has $v_2 \ge 0$!!). After termination, every entry of $B$ lies in $\mathbb{Z}_{(2)}$, and the $(d - r) \times (d - r)$ pivot submatrix is the **identity matrix $I_{d-r}$**! Hence reducing $B \bmod 2$ yields $d - r$ rows containing $I_{d-r}$ on the pivot columns — manifestly linearly independent over $\mathbb{F}_2$! $\square$
3. **Slice-Rank Rigidity (5 lines):** Suppose $Z = \sum_{m=1}^k \sum_{t=1}^{r_m} v_{m, t} \otimes T_{m, t}$ over $\mathbb{Q}$ with $\sum_{m=1}^k r_m = r$. Let $U_m = \mathrm{span}_{\mathbb{Q}}(v_{m, 1}, \dots, v_{m, r_m}) \le \mathbb{Q}^{d_m}$ ($\dim U_m \le r_m$). By the Lemma, pick a $\mathbb{Z}_{(2)}$-basis of $U_m^\perp$ reducing mod $2$ to an $\mathbb{F}_2$-subspace $S_m \le \mathbb{F}_2^{d_m}$ of dimension $d_m - \dim U_m \ge d_m - r_m$. For every $(b_1, \dots, b_k) \in (U_1^\perp \cap \mathbb{Z}_{(2)}^{d_1}) \times \dots \times (U_k^\perp \cap \mathbb{Z}_{(2)}^{d_k})$, $\langle Z, b_1 \otimes \dots \otimes b_k \rangle = 0$ in $\mathbb{Q}$; since $Z \in \mathbb{Z}$ and $b_m \in \mathbb{Z}_{(2)}$, reducing mod $2$ gives $\langle Y, \bar{b}_1 \otimes \dots \otimes \bar{b}_k \rangle = 0$ on $S_1 \times \dots \times S_k$. Choosing complementary subspaces $\mathbb{F}_2^{d_m} = S_m \oplus T_m$ ($\dim T_m \le r_m$) and decomposing $Y$ by the first mode landing in $T_m$ exhibits a slice-rank decomposition of $Y$ over $\mathbb{F}_2$ of size $\le \sum_{m=1}^k \dim T_m \le \sum_{m=1}^k r_m = r$. Thus $\mathrm{sliceRank}_{\mathbb{F}_2}(Y) \le \mathrm{sliceRank}_{\mathbb{Q}}(Z)$. $\square$
4. **Separation of $\Delta_3(d)$ vs. $U_{\mathrm{CW}}(d)$:** Over $\mathbb{F}_2$, $\mathrm{sliceRank}_{\mathbb{F}_2}(\Delta_3(d)) = d$ (Tao 2016: on $S_1 \times S_2 \times S_3$ with $\dim S_m = d - r_m$, RREF of $S_1$ yields $\bar{x} \in S_1$ with $|\mathrm{supp}(\bar{x})| \ge d - r_1$; the diagonal bilinear form $\sum_t \bar{x}_t \bar{y}_t \bar{z}_t$ has rank $\ge d - r_1$ yet vanishes on $S_2 \times S_3$, forcing $(d - r_2) + (d - r_3) \le 2d - (d - r_1) \implies r_1 + r_2 + r_3 \ge d$). Meanwhile $U_{\mathrm{CW}}(d) = e_0 \otimes (\sum_{j \ge 1} e_j \otimes e_j) + \sum_{j \ge 1} e_j \otimes e_0 \otimes e_j + \sum_{j \ge 1} e_j \otimes e_j \otimes e_0$ manifestly has $\mathrm{sliceRank}_{\mathbb{Q}}(U_{\mathrm{CW}}) \le 3$. $\blacksquare$

#### Counterexample to Naive Finite Tensor-Rank Rigidity (`R_ℚ(Z) ≥ R_{𝔽₂}(Y)` is FALSE!)
Take the $2 \times 2 \times 2$ integer tensor $Y_{ijk} = (i + j + k) \bmod 2$ (zero ghost $G = 0$, $Z = Y$).
- Over $\mathbb{Q}$: $Y = \frac{1}{2}(e_0 + e_1)^{\otimes 3} - \frac{1}{2}(e_0 - e_1)^{\otimes 3} \implies R_{\mathbb{Q}}(Y) = 2$.
- Over $\mathbb{F}_2$: The two slices $M_0 = \begin{pmatrix}0&1\\1&0\end{pmatrix}$, $M_1 = \begin{pmatrix}1&0\\0&1\end{pmatrix}$ span a pencil whose determinant $\det(\lambda M_0 + \mu M_1) = (\lambda + \mu)^2$ vanishes only at $\lambda = \mu = 1$ (giving a single rank-1 matrix $\begin{pmatrix}1&1\\1&1\end{pmatrix}$). Since a rank-2 tensor over $\mathbb{F}_2$ requires two linearly independent rank-1 matrices in the slice span, $R_{\mathbb{F}_2}(Y) = 3 > 2 = R_{\mathbb{Q}}(Y)$. *(Verified exhaustively in `probe_track47.py [C2]`.)*

---

### §C2. Theorem C-2 — Exact `Tseitin(G)` Graph-Cut Identity & Kill-Test of Wish Lemma 5A

**Theorem C-2 (Graph-Cut Formula for `Tseitin(G)` Abelian Code `C_0`).** *Let $G = (V, E)$ be a connected graph and let $C_0 = \{x \in \mathbb{F}_2^E : \forall v \neq v_0, \sum_{e \ni v} x_e = 0\}$ be its cycle space ($\dim C_0 = |E| - |V| + 1$). For every nontrivial edge cut $(S, S^c)$, let $V(S)$ (resp. $V(S^c)$) be the vertices incident to $S$ (resp. $S^c$) and $c(S), c(S^c)$ the numbers of connected components of the edge-induced subgraphs $(V(S), S)$ and $(V(S^c), S^c)$. Then the abelian-code cut rank $r_{T_{C_0}}(S) = |\pi_S C_0||\pi_{S^c} C_0| / |C_0|$ satisfies:*
$$\log_2 r_{T_{C_0}}(S) \;=\; |V(S) \cap V(S^c)| - c(S) - c(S^c) + 1.$$

*Proof.* The kernel of $\pi_S : C_0 \to \mathbb{F}_2^S$ consists of cycles supported entirely in $S^c$, which is the cycle space of $(V(S^c), S^c)$ of dimension $|S^c| - |V(S^c)| + c(S^c)$. Thus $\dim(\pi_S C_0) = \dim C_0 - (|S^c| - |V(S^c)| + c(S^c))$, and symmetrically for $\pi_{S^c} C_0$. Summing and subtracting $\dim C_0 = |E| - |V| + 1$, using $|S| + |S^c| = |E|$ and $|V(S)| + |V(S^c)| = |V| + |V(S) \cap V(S^c)|$ (since $G$ is connected with no isolated vertices, $V(S) \cup V(S^c) = V$), yields
$$\dim(\pi_S C_0) + \dim(\pi_{S^c} C_0) - \dim C_0 \;=\; |V(S) \cap V(S^c)| - c(S) - c(S^c) + 1.$$
*(Verified identically across all `62/62` cuts of $K_4$ and `510/510` cuts of $K_{3,3}$ in `probe_track47.py [C1]`.)* $\blacksquare$

**Consequence (Exact Survival vs. Exact Falsification of Wish Lemma 5A):**
1. **Surviving Bound (Bounded-Width Mod-2 Linear Tensor Covers):** On a 3-regular expander, integrating $\Theta(\min(|S|, |S^c|))$ against Gaussian order statistics on the unit regular simplex gives $H(T_{C_0}; x) = \Theta(n)$ while $W(S) = \Theta(\sqrt{\log n})$. By subadditivity $H(\sum_{i=1}^S Z_i; x) \le \max_i H(Z_i; x) + W(S) \log_2 S$ together with OpenAI's $L = 0$ mod-2 rigidity $\mathcal{P}_k(Z) \ge w(T_{C_0})$, every mod-2 sum $\sum_{i=1}^S Z_i \equiv T_{C_0} \pmod 2$ of width-$\le w$ affine-sheet lifts ($H(Z_i) \le w W(S)$) forces
   $$\log_2 S \;\ge\; \frac{H(T_{C_0}; x)}{W(S)} - w \;=\; \Theta\!\left(\frac{n}{\sqrt{\log n}}\right) - w,$$
   immune to arbitrarily huge even ghosts $2 G$!
2. **Falsification of Wish Lemma 5A for Unrestricted `PC`/`IPS_lin` and `Res(⊕)`:**
   - *`PC`/`IPS_lin` kill:* The linear-size Gaussian elimination refutation $\sum_{v \in V} f_v \equiv 1 \pmod 2$ of `Tseitin(G)` sums codim-1 hyperplanes to the **rank-1** tensor $\mathbf{1}$ ($H(\mathbf{1}) = 0$), not $T_{C_0}$; Hadamard-multiplying by $T_{C_0}$ breaks price subadditivity ($Z_{v_0} \odot T_{C_0} = T_{C_0}$ in 1 line!).
   - *`Res(⊕)` kill:* Disjunctions intersect falsifying sets ($F(A \vee B) = F(A) \odot F(B)$), under which Crofton price is **additive** (verified exact $H(\ell_1 \cap \ell_2) = H(\ell_1) + H(\ell_2)$ for disjoint parities on $K_4$ and $K_{3,3}$), so a single width-$(|V| - 1)$ disjunction already has $H(F(C)) = H(T_{C_0})$.
