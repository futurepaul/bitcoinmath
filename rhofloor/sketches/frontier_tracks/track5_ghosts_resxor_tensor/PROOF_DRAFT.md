# Track 5 — Revised Technical Draft (Post-Astra 6.3 Referee Revision): The Pang–`Goldreich4` `Res(⊕)` Corollary, Sharp Inner-Product Extension Sections, $I_{\mathrm{bool}}$-Adic Hasse Calculus, & Pseudo-Boolean Dipole Audit

> **Revision Note (12 December 2026):** This draft incorporates **every** mathematical, bibliographic, scope, and experimental correction from [`ASTRA_REFEREE_REPORT.md`](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track5_ghosts_resxor_tensor/ASTRA_REFEREE_REPORT.md). In particular:
> 1. **Major Literature Correction (Section 0):** Unrestricted General-DAG `Res(⊕)` size is **no longer open** — it was resolved in Sept–Nov 2026 by **Braun (`arXiv:2609.23015`, Sept 2026; v2 revised Nov 3, 2026)**, **Pang (`arXiv:2610.00837v2`, Oct 2026)**, and **Alekseev–Gryaznov–Itsykson–Pitassi–Robere–Tzameret (`ECCC TR26-316`, Nov 2026)**. As Astra's report pointed out, combining Pang's Corollary 1.3 with our own Lean-verified `Goldreich4` PC-degree lower bound immediately yields a paper corollary of **$\exp(\Omega(m))$ unrestricted General-DAG `Res(⊕)` size** on our hard `Goldreich4` family!
> 2. **Theorem Repairs & Honest Attribution:** All overstated novelty claims ("breakthrough", "referee-ready") are withdrawn; Theorems 1–7 are repaired to exact hypotheses, credited to prior art (Cohen–Shinkar 2014, Augot–Levy-dit-Vehel–Ngô 2015, Kopparty 2015, Grabisch–Marichal–Roubens 1999), and every invalid consequence from Draft 1 (Theorem 2's inference-node claim, Theorem 6's line-225 diagnostic claim, Theorem 7's loop-certification claim) is explicitly withdrawn alongside its exact counterexample.
> 3. **Experimental Audit Fixes:** All sampled-vs-global cut maxima, non-bijective $\chi$-map counts, skipped zero denominators, selected `Goldreich4` targets, and Astra's exponential acyclic inner-product rank-gap control ($2^h - 1 - h$) are reported verbatim. New revision checks are verified in [`verify_pang_goldreich4_and_fixes.py`](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track5_ghosts_resxor_tensor/verify_pang_goldreich4_and_fixes.py).

---

## Section 0 — Updated December 2026 Frontier & The Direct Pang–`Goldreich4` Corollary

### 0.1 Corrected December 2026 State of Play for `Res(⊕)`

Earlier Track 5 documents ([`SKETCH.md`](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track5_ghosts_resxor_tensor/SKETCH.md), Draft 1) missed three decisive Sept–Nov 2026 preprints that **settled unrestricted General-DAG `Res(⊕)` size**:

1. **Braun (`arXiv:2609.23015`, initial submission Sept 2026; v2 revised Nov 3, 2026, Thm. 1.1 & §1.2):** Proved an unrestricted General-DAG `Res(⊕)` lower bound of $2^{\Omega(n / \log^2 n)}$ proof lines for bit-PHP ($n + 1$ pigeons, $n = 2^\ell$ holes, $\ell \ge 32$), covering both semantic weakening and arbitrary sound two-premise inference (Lean-verified).
2. **Pang (`arXiv:2610.00837v2`, Oct 2026, Thm. 1.1, Rem. 1.2 & Cor. 1.3):** Proved that for any linear-CNF formula over $\mathbb{F}_2$ of clause width $\le w$ on $n$ variables whose multilinearized clause falsity products plus Boolean axioms $\{x_i^2 - x_i\}$ have no Polynomial Calculus (`PC`) refutation of degree $\le D$ with $D \ge 32w$, every unrestricted General-DAG `Res(⊕)` refutation has size
   $$S \;\ge\; \exp\!\left(\Omega\!\left(\frac{D^2}{n}\right)\right)$$
   (using syntactic inference, with semantic-weakening simulation noted in footnote 1).
3. **Alekseev, Gryaznov, Itsykson, Pitassi, Robere & Tzameret (`ECCC TR26-316`, Nov 2026, §§2.3 & 3):** Explicitly credit Braun's resolution of unrestricted DAG `Res(⊕)`, reprove it, and obtain stronger bounds via semantic depth-3 PC. *(Scope note: their fixed-depth Frege results involve depth-dependent hard inputs.)*
4. **Separate Parameter Regime:** **Itsykson, Podolskii & Shekhovtsov (CCC 2026)** (depth $\Omega(w^2 / \log S)$ and size $\Omega(w^2)$ from *base resolution width* + 1-stifling gadget) and **Li & Zhong (`ECCC TR26-241`)** study base-width lifting and size–depth tradeoffs rather than PC-degree-to-DAG-size transfer.

**True Remaining 4D-Ghost Open Frontiers (Post-Nov 2026):**
- **Proof Complexity (5B):** Full constant-depth **`AC⁰[2]`-Frege** (with depth-independent hard tautologies beyond depth-3.5 / `TR26-316`), **`TC⁰`-Frege**, and general **`VP-IPS`** over $\mathbb{F}_2$.
- **Circuit Complexity (5A):** Super-polylogarithmic **$\Omega(N^{1+\varepsilon})$** lower bounds for unrestricted fan-in-2 Boolean circuits / trivalent $\mathbb{F}_2$-tensor networks (beyond OpenAI's Nov 24, 2026 $\Omega(N(\log N)^\sigma)$ bound on Element Distinctness, without assuming $\mathbb{F}_2$-Ports).

---

### 0.2 Direct Paper Corollary: $\exp(\Omega(m))$ Unrestricted General-DAG `Res(⊕)` Size for Our Lean-Verified `Goldreich4` Family

*(Attribution & Status: This deduction was identified by Astra 6.3 in [`ASTRA_REFEREE_REPORT.md` §1](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track5_ghosts_resxor_tensor/ASTRA_REFEREE_REPORT.md). It is a **paper corollary** combining our repository's existing Lean-verified PC degree theorem with Pang's external Corollary 1.3. The PC degree lower bound is formally verified in Lean 4; the application of Pang below is a paper deduction and is not formalized in Lean in this repository. It is completely independent of Theorem 3 below.)*

**Corollary 0 (Exponential Unrestricted DAG `Res(⊕)` Size on the Hard Stretching `Goldreich4` Family).**
*For every sufficiently large $k$ (specifically $k \ge 97 \cdot 2^{99}$, ensuring $k \ge 2^{103}$ and $\lfloor k / 2^{99} \rfloor - 1 \ge 96$), there exist a stretching `Goldreich4` expander specification `spec : Goldreich4Spec (2 * k) (2 * k + 1) 3` on $m = 2k$ variables and an avoided output $y \in \mathbb{F}_2^{2k+1}$ such that:*
1. *In the standard width-$\le 3$ linear-CNF encoding $\mathcal{C}_{\mathrm{G4}}(\mathrm{spec}, y)$ (3 clauses per pin, $3(2k+1)$ clauses total), every Polynomial Calculus refutation over $\mathbb{F}_2$ of the multilinearized clause falsity polynomials plus $\{X_v^2 - X_v\}$ requires total degree $\ge \lfloor k / 2^{99} \rfloor$.*
2. *By **Pang (`arXiv:2610.00837v2`, Corollary 1.3)** with $w = 3$, $n = m = 2k$, and $D = \lfloor k / 2^{99} \rfloor - 1 = \Theta(m)$, every unrestricted General-DAG `Res(⊕)` refutation of $\mathcal{C}_{\mathrm{G4}}(\mathrm{spec}, y)$ requires size $\exp(\Omega(D^2 / m)) = \exp(\Omega(m))$.*
3. *Under standard line-count conventions, the same $\exp(\Omega(m))$ bound extends (up to polynomial overhead) to semantic weakening, arbitrary sound two-premise inference (`Sem-Lin`), and the extended pin-implied axiom class of [`ResXorEntropyLiftingFloor.ResXorStep`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/ResXorEntropyLiftingFloor.lean#L3091).*

*Proof.*
*(Note carefully the quantifier: [`ResXorEntropyLiftingFloor.bounty4b_goldreich4_pcr_and_pc_size_exp_unconditional`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/ResXorEntropyLiftingFloor.lean#L2972) establishes the existence of a hard stretching family for each $k \ge 2^{103}$ via a counting argument in [`AvoidPercolationFloor.lean:5766`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/AvoidPercolationFloor.lean#L5766), NOT an explicit construction or a bound over every stretching `Goldreich4` instance!)*

Fix such `(spec, y)` for $k \ge 97 \cdot 2^{99}$. By the Lean-verified theorem (matching the `PCStep` rules of [`ProofComplexityFloor.lean:273`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/ProofComplexityFloor.lean#L273) and Boolean axioms `X v * X v - X v` of [`ResXorEntropyLiftingFloor.lean:1464`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/ResXorEntropyLiftingFloor.lean#L1464)), every PC refutation `pf` of `goldreich4PCAxioms spec y` over $\mathbb{F}_2$ satisfies
$$\left\lfloor \frac{k}{2^{99}} \right\rfloor \;\le\; \mathrm{pf.varDegree} \;\le\; \mathrm{pf.degree}$$
via [`ProofComplexityFloor.polyVarDegree_le_totalDegree`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/ProofComplexityFloor.lean#L339).

For each pin $i \in \mathrm{Fin}(2k + 1)$, set $A := X_{a_1(i)} + X_{a_2(i)} + (\mathrm{constBit}_i + y_i)$, $c := X_{b(i)}$, $d := X_{c(i)}$, and $P_i := A + cd \in \mathbb{F}_2[X_1, \dots, X_m]$. The three width-$\le 3$ linear clauses encoding $P_i = 0$ are
$$C_{i,1} = \{(c, 1),\, (A', \beta_i)\}, \qquad C_{i,2} = \{(d, 1),\, (A', \beta_i)\}, \qquad C_{i,3} = \{(c, 0),\, (d, 0),\, (A', \beta_i \oplus 1)\}$$
(where $A' = X_{a_1(i)} + X_{a_2(i)}$ and $\beta_i = \mathrm{constBit}_i + y_i$), with falsity polynomials
$$(1 + c)A, \qquad (1 + d)A, \qquad cd(A + 1).$$
In the formal ring $\mathbb{F}_2[X_1, \dots, X_m]$, these follow from $P_i$, $c^2 + c$, and $d^2 + d$ by three exact polynomial identities (verified in [`verify_pang_goldreich4_and_fixes.py`](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track5_ghosts_resxor_tensor/verify_pang_goldreich4_and_fixes.py)):
$$(1 + c)P_i + d(c^2 + c) \;=\; (1 + c)A, \qquad (1 + d)P_i + c(d^2 + d) \;=\; (1 + d)A,$$
$$cd P_i + d^2(c^2 + c) + c(d^2 + d) \;=\; cd(A + 1).$$
Every intermediate multiplication stays at total degree $\le 4$ (and multilinearizing any repeated variable within a degree-$\le 3$ product likewise uses $X_v^2 + X_v$ at total degree $\le 4$). Hence any degree-$D$ PC refutation of the multilinearized clause falsity polynomials plus $\{X_v^2 + X_v\}$ transforms into a PC refutation of `goldreich4PCAxioms spec y` of total degree $\le \max(D, 4)$. Choosing $D := \lfloor k / 2^{99} \rfloor - 1 \ge 96 = 32 \cdot 3$ gives $\max(D, 4) = D < \lfloor k / 2^{99} \rfloor$, so no degree-$D$ PC refutation of the clause system exists. Applying Pang's Corollary 1.3 ($w = 3$, $n = m = 2k$, $D = \Theta(m)$) yields unrestricted DAG size $\exp(\Omega(D^2 / m)) = \exp(\Omega(m))$.

For Part (3): compressing each affine clause to at most $m + 1$ equations and invoking **Braun (`arXiv:2609.23015v2`, Lemmas 6.5–6.7)** and **Itsykson–Sokolov (2014, §6, Prop. 6.2)** simulates semantic weakening and arbitrary sound two-premise inference with polynomial overhead. Moreover, any extra axiom $C$ permitted by `ResXorStep` (whose Boolean falsity polynomial is a multiple of one pin $P_i$) is semantically implied by $P_i$: for each of the 16 local assignments to the 4 pin variables $(a_1, a_2, b, c)$, adjoining the 4-literal clause excluding that assignment to $C$ produces a clause that either weakens a violated input clause among $\{C_{i,1}, C_{i,2}, C_{i,3}\}$ (when the assignment violates $P_i$) or is tautological (when it satisfies $P_i$); resolving out the 4 local bits derives $C$ in constant size. Hence allowing all `ResXorStep` axioms preserves the $\exp(\Omega(m))$ lower bound. $\blacksquare$

---

## Part I — 4D-Ghost Seam Geometry & Sharp Inner-Product Extension Sections

### I.1 Proof Systems & $\mathbb{K}$-Falsifier Sheets

Let $n \ge 1$. A **linear literal** over $\mathbb{F}_2$ is $(L, b)$ with $L \in (\mathbb{F}_2^n)^*$ and $b \in \mathbb{F}_2$; a **linear clause** $C$ is a finite set of linear literals, falsified by $x \in \mathbb{F}_2^n$ iff $\forall (L, b) \in C$, $L(x) = b \oplus 1$. The **affine rank** $\mathrm{rk}(C)$ is $\dim_{\mathbb{F}_2}\mathrm{span}\{L : (L, b) \in C\}$.

We explicitly distinguish **two proof-system presentations**:
1. **Standard Itsykson–Sokolov `Res(⊕)` / `Sem-Lin`** (Itsykson–Sokolov 2014 §6, 2020 *APAL*, CCC 2026 §2): complementary resolution on a linear form $L$ plus **one-premise semantic weakening** ($C_p \models C_u$), or more generally arbitrary sound **two-premise semantic implication** ($C_p \wedge C_q \models C_u$).
2. **Our Custom 5-Rule Syntactic Fragment** (used by [`eraser_test_a_resxor_ghosts.py`](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track5_ghosts_resxor_tensor/eraser_test_a_resxor_ghosts.py)):
   - `axiom`: $C_u \in \mathcal{C}$;
   - `em`: $C_u = \{(L, 0), (L, 1)\}$;
   - `res`: from $C_p = C_1 \sqcup \{(L, 0)\}$ and $C_q = C_2 \sqcup \{(L, 1)\}$ (pivot literals absent from side clauses $C_1, C_2$, matching the Python checker's literal deletion!), infer $C_u = C_1 \cup C_2$;
   - `lin`: from $C_p = C_1 \sqcup \{(L_1, b_1)\}$ and $C_q = C_2 \sqcup \{(L_2, b_2)\}$ (disjoint from $C_1, C_2$), infer $C_u = C_1 \cup C_2 \cup \{(L_1 \oplus L_2, b_1 \oplus b_2)\}$;
   - `drop_false`: from $C_p = C_1 \sqcup \{(0, 1)\}$, infer $C_u = C_1$.
   *(Note: every inference in this 5-rule fragment is a sound rule of Itsykson–Sokolov `Res(⊕)`/`Sem-Lin`, though it omits arbitrary literal weakening and differs from Itsykson–Sokolov's unary row operation.)*

**Definition 1.1 ($\mathbb{K}$-Falsifier Sheet & $\mathbb{K}$-Sound Encoding).**
Let $\mathbb{K} \supseteq \mathbb{F}_2$ be any field extension.
1. For any linear clause $C$, its **$\mathbb{K}$-falsifier sheet** is the **affine or empty** subset
   $$S_{\mathbb{K}}(C) \;:=\; \bigl\{z \in \mathbb{K}^n \;:\; \forall (L, b) \in C,\; L(z) = b + 1\bigr\},$$
   defined by the exact same $\mathbb{F}_2$-linear equations over $\mathbb{K}$. Note $S_{\mathbb{K}}(\emptyset) = \mathbb{K}^n$ and $S_{\mathbb{K}}(\{(L,0),(L,1)\}) = \emptyset$.
2. For $F \subset \mathbb{F}_2[x_1, \dots, x_n]$ with zero set $V_{\mathbb{K}}(F) = \{z \in \mathbb{K}^n : \forall f \in F,\, f(z) = 0\}$, a linear-CNF $\mathcal{C}_F$ is a **$\mathbb{K}$-sound encoding of $F$** if $S_{\mathbb{K}}(A) \cap V_{\mathbb{K}}(F) = \emptyset$ for every $A \in \mathcal{C}_F$.
   *(Honesty note: $\mathbb{K}$-soundness says nothing about completeness or Boolean unsatisfiability — even $\mathcal{C} = \emptyset$ is sound. All refutation statements below are conditional on a refutation of $\mathcal{C}_F$ existing. For a full-support truth-table encoding of a formal constraint $f_i \in F$, "support" means the variables appearing in the formal polynomial $f_i$, since Boolean simplification can drop variables.)*

---

### I.2 Theorem 1 — Universal $\mathbb{K}$-Ghost Tape-Seam Conservation Law (Upgraded to Equalities & Semantic Rules)

**Theorem 1 ($\mathbb{K}$-Ghost Tape-Seam Conservation Law — Folklore-Elementary).**
*Let $\mathbb{K} \supseteq \mathbb{F}_2$ be any field extension, let $\mathcal{C}_F$ be a $\mathbb{K}$-sound encoding of $F \subset \mathbb{F}_2[x_1, \dots, x_n]$, and let $\Pi = (C_0, \dots, C_{S-1})$ with $C_{S-1} = \emptyset$ be a DAG refutation of $\mathcal{C}_F$ in either our 5-rule fragment OR standard Itsykson–Sokolov `Res(⊕)` (resolution + one-premise semantic weakening) OR `Sem-Lin` (arbitrary sound two-premise inference). For any binary step $u$ with parents $p, q < u$, define its $\mathbb{K}$-leak set $\mathrm{Leak}_{\mathbb{K}}(u) := (V_{\mathbb{K}}(F) \cap S_{\mathbb{K}}(C_u)) \setminus (S_{\mathbb{K}}(C_p) \cup S_{\mathbb{K}}(C_q))$. Then:*
1. **Exact Local Equalities:**
   - *For a `res` step with pivot $L$:* $\mathrm{Leak}_{\mathbb{K}}(u) = \{z \in V_{\mathbb{K}}(F) \cap S_{\mathbb{K}}(C_u) : L(z) \notin \mathbb{F}_2\}$.
   - *For a `lin` step with pivots $(L_1, b_1), (L_2, b_2)$:* $\mathrm{Leak}_{\mathbb{K}}(u) = \{z \in V_{\mathbb{K}}(F) \cap S_{\mathbb{K}}(C_u) : L_1(z) \notin \mathbb{F}_2\} = \{z \in V_{\mathbb{K}}(F) \cap S_{\mathbb{K}}(C_u) : L_2(z) \notin \mathbb{F}_2\}$.
   - *For one-premise semantic weakening ($C_p \models C_u$):* $S_{\mathbb{K}}(C_u) \subseteq S_{\mathbb{K}}(C_p)$, so weakening introduces **ZERO** leaks!
   - *For sound two-premise semantic inference ($C_p \wedge C_q \models C_u$):* either $S_{\mathbb{K}}(C_u) \subseteq S_{\mathbb{K}}(C_p) \cup S_{\mathbb{K}}(C_q)$ (zero leaks!), or else $S_{\mathbb{F}_2}(C_p) \cap S_{\mathbb{F}_2}(C_u)$ and $S_{\mathbb{F}_2}(C_q) \cap S_{\mathbb{F}_2}(C_u)$ are complementary parallel hyperplanes of $S_{\mathbb{F}_2}(C_u)$ separated by an implicit linear form $L_u$ (as in Braun Lemmas 6.5–6.6), in which case $\mathrm{Leak}_{\mathbb{K}}(u) = \{z \in V_{\mathbb{K}}(F) \cap S_{\mathbb{K}}(C_u) : L_u(z) \notin \mathbb{F}_2\}$.
2. **Global Conservation Cover:**
   $$V_{\mathbb{K}}(F) \;\subseteq\; \bigcup_{u \text{ binary}} \mathrm{Leak}_{\mathbb{K}}(u).$$

*Proof.*
For `res` ($C_p = C_1 \sqcup \{(L,0)\}, C_q = C_2 \sqcup \{(L,1)\} \vdash C_u = C_1 \cup C_2$): for any $z \in V_{\mathbb{K}}(F) \cap S_{\mathbb{K}}(C_u)$, $z \in S_{\mathbb{K}}(C_p) \iff L(z) = 1$ and $z \in S_{\mathbb{K}}(C_q) \iff L(z) = 0$. Hence $z \notin S_{\mathbb{K}}(C_p) \cup S_{\mathbb{K}}(C_q) \iff L(z) \notin \{0, 1\} = \mathbb{F}_2$ (exact equality!).

For `lin` ($C_p = C_1 \sqcup \{(L_1,b_1)\}, C_q = C_2 \sqcup \{(L_2,b_2)\} \vdash C_u = C_1 \cup C_2 \cup \{(L_1 \oplus L_2, b_1 \oplus b_2)\}$): on $S_{\mathbb{K}}(C_u)$, $L_1(z) + L_2(z) = b_1 + b_2 + 1$. Thus $z \in S_{\mathbb{K}}(C_p) \iff L_1(z) = b_1 + 1$, and $z \in S_{\mathbb{K}}(C_q) \iff L_2(z) = b_2 + 1 \iff L_1(z) = b_1$. Since $\{b_1, b_1+1\} = \mathbb{F}_2$, $z \notin S_{\mathbb{K}}(C_p) \cup S_{\mathbb{K}}(C_q) \iff L_1(z) \notin \mathbb{F}_2 \iff L_2(z) \notin \mathbb{F}_2$ (exact equality!).

For one-premise semantic weakening ($C_p \models C_u$ on $\mathbb{F}_2^n$): equivalently $S_{\mathbb{F}_2}(C_u) \subseteq S_{\mathbb{F}_2}(C_p)$. By $\mathbb{F}_2$ Gaussian elimination, either the system defining $S_{\mathbb{F}_2}(C_u)$ is inconsistent (so $0 = 1$ is an $\mathbb{F}_2$-linear combination of its equations, hence $S_{\mathbb{K}}(C_u) = \emptyset \subseteq S_{\mathbb{K}}(C_p)$), or every equation of $C_p$ is an $\mathbb{F}_2$-linear combination of the equations of $C_u$, which remains valid over $\mathbb{K}$, giving $S_{\mathbb{K}}(C_u) \subseteq S_{\mathbb{K}}(C_p)$.

For sound two-premise semantic inference ($C_p \wedge C_q \models C_u$ on $\mathbb{F}_2^n$): $S_{\mathbb{F}_2}(C_u) = (S_{\mathbb{F}_2}(C_p) \cap S_{\mathbb{F}_2}(C_u)) \cup (S_{\mathbb{F}_2}(C_q) \cap S_{\mathbb{F}_2}(C_u))$. If $S_{\mathbb{F}_2}(C_u) = \emptyset$ or one of the two intersections equals $S_{\mathbb{F}_2}(C_u)$, scalar extension as above gives $S_{\mathbb{K}}(C_u) \subseteq S_{\mathbb{K}}(C_p) \cup S_{\mathbb{K}}(C_q)$ (zero leaks). Otherwise, both intersections are proper affine subspaces of $S_{\mathbb{F}_2}(C_u)$ whose union covers $S_{\mathbb{F}_2}(C_u)$; by counting over $\mathbb{F}_2$ (each proper subspace has size $\le \frac{1}{2}|S_{\mathbb{F}_2}(C_u)|$), both must have codimension $1$ inside $S_{\mathbb{F}_2}(C_u)$ and be disjoint complementary parallel hyperplanes $\{L_u = 0\} \cap S_{\mathbb{F}_2}(C_u)$ and $\{L_u = 1\} \cap S_{\mathbb{F}_2}(C_u)$ for a single linear form $L_u$. By row reduction over $\mathbb{F}_2$, the equations defining $S_{\mathbb{K}}(C_p) \cap S_{\mathbb{K}}(C_u)$ and $S_{\mathbb{K}}(C_q) \cap S_{\mathbb{K}}(C_u)$ are literally $S_{\mathbb{K}}(C_u) \cap \{L_u = 0\}$ and $S_{\mathbb{K}}(C_u) \cap \{L_u = 1\}$, giving the exact equality $\mathrm{Leak}_{\mathbb{K}}(u) = \{z \in V_{\mathbb{K}}(F) \cap S_{\mathbb{K}}(C_u) : L_u(z) \notin \mathbb{F}_2\}$.

Part (2) follows by taking $u^* := \min\{u : z \in S_{\mathbb{K}}(C_u)\}$ for any $z \in V_{\mathbb{K}}(F)$: $u^*$ exists since $S_{\mathbb{K}}(C_{S-1}) = \mathbb{K}^n$, cannot be `axiom`, `em`, `drop_false`, or one-premise semantic weakening, hence is a binary step with $z \in \mathrm{Leak}_{\mathbb{K}}(u^*)$. $\blacksquare$

---

### I.3 Theorem 2 — Coordinate Pivot-Label Cover (Repaired; Inference-Node Claim Withdrawn!)

**Theorem 2 (Coordinate Pivot-Label Cover — Folklore-Elementary).**
*For any field extension $\mathbb{K} \supseteq \mathbb{F}_2$ and any Boolean-UNSAT system $F \subset \mathbb{F}_2[x_1, \dots, x_n]$ ($V_{\mathbb{F}_2}(F) = \emptyset$), the $n$ off-floor coordinate sets $O_i := \{z \in \mathbb{K}^n : z_i \notin \mathbb{F}_2\}$ satisfy*
$$V_{\mathbb{K}}(F) \;\subseteq\; \bigcup_{i=1}^n O_i.$$
*(Proof: $z \in V_{\mathbb{K}}(F) \implies z \notin \mathbb{F}_2^n \implies \exists i,\, z_i \notin \mathbb{F}_2$. $\blacksquare$)*

**Explicit Withdrawal & Astra's $n = 2$ Counterexample (Why Draft 1's Inference-Node Bound Was False!):**
Draft 1 erroneously concluded that "at most $n$ leaky inference nodes suffice." That fails because each inference node $u$'s leak is restricted to its conclusion sheet $S_{\mathbb{K}}(C_u)$!
- **Counterexample (Astra 6.3, verified in [`verify_pang_goldreich4_and_fixes.py`](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track5_ghosts_resxor_tensor/verify_pang_goldreich4_and_fixes.py)):** Take $n = 2$, $\mathbb{K} = \mathbb{F}_4$, and $F = \{x^2 + x + y^2 + y + 1\}$, with the four sound clauses $(x = s) \vee (y = t)$ ($s, t \in \{0, 1\}$). Resolving on $y$ for each $s \in \{0, 1\}$ yields unit clauses $(x = 0)$ and $(x = 1)$, and resolving those on $x$ yields $\emptyset$. In $\mathbb{F}_4$, $a^2 + a = 1 \iff a \in \{\omega, \omega + 1\}$, so $|V_{\mathbb{F}_4}(F)| = 8$, partitioned into **three disjoint nonempty leaks** of sizes $2$ (on $S = \{x = 1\}$), $2$ (on $S = \{x = 0\}$), and $4$ (on $S = \mathbb{F}_4^2$). Only $2$ distinct pivot *labels* ($x, y$) appear, yet **no 2 inference nodes suffice** (a complete ordered tree can have up to $2^n - 1$ leaky nodes!).
- **Multi-field caveat:** Even when a single final pivot catches all roots over $\mathbb{F}_4$, it can fail over a proper extension such as $\mathbb{F}_{64} \supsetneq \mathbb{F}_4$: for $(x^2 + x + 1)(y^3 + y + 1) = 0$, every $\mathbb{F}_4$ root has $x \notin \mathbb{F}_2$, yet $\mathbb{F}_{64}$ (containing both $\mathbb{F}_4$ and $\mathbb{F}_8$) admits roots with $x = 0$ and $y \in \mathbb{F}_8 \setminus \mathbb{F}_2$.

---

### I.4 Theorem 3 — Sharp Blockwise Inner-Product Extension Section ($r_j < b$) & Honest Encoding-Size Disclosure

**Theorem 3 (Sharp Blockwise Inner-Product Affine Section — Modest Refinement of Cohen–Shinkar 2014).**
*Let $\mathbb{K} \supseteq \mathbb{F}_2$ be any field extension, let $b \ge 1$, and let $F \subset \mathbb{F}_2[x_1, \dots, x_m]$ admit a point $z = (z_1, \dots, z_m) \in V_{\mathbb{K}}(F)$. Lift $F$ to $F \circ \mathrm{IP}_b$ on $N = 2bm$ variables partitioned into $m$ disjoint blocks $B_1, \dots, B_m \cong \mathbb{K}^{2b}$ via $x_j \mapsto \mathrm{IP}_b(u_j, v_j) = \sum_{t=1}^b u_{j,t} v_{j,t}$.*

*Let $W = \{x \in \mathbb{F}_2^N : A x = c\}$ ($A \in \mathbb{F}_2^{r \times N}, c \in \mathbb{F}_2^r$) be ANY nonempty $\mathbb{F}_2$-affine subspace, with defining linear equations $E_W := \{(Ax)_i + c_i : i \in [r]\} \subset \mathbb{F}_2[x_1, \dots, x_N]$ and scalar extension $W_{\mathbb{K}} := \{w \in \mathbb{K}^N : A w = c\}$. Let $A_j \in \mathbb{F}_2^{r \times 2b}$ be the columns of $A$ on block $B_j$. If*
$$r_j \;:=\; \mathrm{rank}_{\mathbb{F}_2}(A_j) \;<\; b \qquad \text{for every } j \in \{1, \dots, m\}$$
*(note: this threshold is **sharp** for every $b \ge 1$ — at $r_j = b$, the equations $u_j = 0$ force $\mathrm{IP}_b \equiv 0$, obstructing any $z_j \neq 0$!), then:*
1. **Explicit $\mathbb{F}_2$-Affine Section & Formal Non-Refutability:** *There exist $a' \in W$ and block-supported vectors $q_1, \dots, q_m \in \ker_{\mathbb{F}_2}(A)$ ($q_j \in B_j$) such that the affine map $\psi : \mathbb{K}^m \to W_{\mathbb{K}}$, $\psi(t_1, \dots, t_m) := a' + \sum_{j=1}^m t_j q_j$, satisfies $\mathrm{IP}_b(\psi(t)_j) = \mathrm{IP}_b(a'_j) + t_j$ for every $j \in [m]$ and every $t \in \mathbb{K}^m$. Setting $t_j = z_j + \mathrm{IP}_b(a'_j)$ yields $w^* \in W_{\mathbb{K}} \cap V_{\mathbb{K}}(F \circ \mathrm{IP}_b) \neq \emptyset$. Directly by evaluating at the common zero $w^*$ (no Nullstellensatz converse or algebraic closure needed!), $1 \notin \langle (F \circ \mathrm{IP}_b) \cup E_W \rangle_{\mathbb{F}_2[x]}$.*
2. **Consequence for Any $\mathbb{K}$-Sound Encoding $\mathcal{C}_{F \circ \mathrm{IP}_b}$ (Input-Axiom Counting Bound):** *Every Boolean-falsifiable input axiom $A \in \mathcal{C}_{F \circ \mathrm{IP}_b}$ MUST satisfy $\max_j \mathrm{rank}_{\mathbb{F}_2}(A_j) \ge b$ (hence $\mathrm{rk}(A) \ge b$). Consequently, every used axiom excludes at most $2^{N - b}$ Boolean assignments, so any sound refutation (even a General DAG!) must contain at least **$2^b$ distinct input axioms** (and maximum clause rank $\ge b$).*

*Proof.*
**Part (1) (Astra's Sharp Proof, Verified `200/200` for $b = 1..4$ in [`verify_pang_goldreich4_and_fixes.py`](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track5_ghosts_resxor_tensor/verify_pang_goldreich4_and_fixes.py)).**
Pick $a_0 \in W$ over $\mathbb{F}_2$. Fix any block $j \in [m]$, let $U := \ker_{\mathbb{F}_2}(A_j) \subseteq \mathbb{F}_2^{2b}$ ($\dim U = 2b - r_j$), let $P := \pi_u(U) \subseteq \mathbb{F}_2^b$ be its projection onto the first $b$ coordinates, and let $R := \{v \in \mathbb{F}_2^b : (0, v) \in U\}$. Since $\ker(\pi_u|_U) = \{0\} \times R$, rank–nullity gives
$$\dim_{\mathbb{F}_2}(P) + \dim_{\mathbb{F}_2}(R) \;=\; \dim_{\mathbb{F}_2}(U) \;=\; 2b - r_j \;>\; b.$$
Hence $\dim(R) > b - \dim(P) = \dim(P^\perp)$, so there exists $v \in R \setminus P^\perp$. Define the symplectic polarization of $\mathrm{IP}_b$ on block $B_j$ by $\omega_j((u, v'), (u', v'')) := u \cdot v'' + v' \cdot u'$ (so $\mathrm{IP}_b(y + z) = \mathrm{IP}_b(y) + \mathrm{IP}_b(z) + \omega_j(y, z)$ over $\mathbb{K}$). Take $q_j := (0, v) \in U$ and pick $p_j = (p_u, p_v) \in U$ with $p_u \cdot v = 1$ over $\mathbb{F}_2$ (note $\omega_j(p_j, q_j) = p_u \cdot v = 1$ and $\mathrm{IP}_b(q_j) = 0$). Set $a'_j := a_{0,j} + (1 + \omega_j(a_{0,j}, q_j)) p_j \in \mathbb{F}_2^{2b}$; then $\omega_j(a'_j, q_j) = \omega_j(a_{0,j}, q_j) + 1 + \omega_j(a_{0,j}, q_j) = 1$, so for every $t \in \mathbb{K}$,
$$\mathrm{IP}_b(a'_j + t q_j) \;=\; \mathrm{IP}_b(a'_j) + t^2 \underbrace{\mathrm{IP}_b(q_j)}_{=\, 0} + t \underbrace{\omega_j(a'_j, q_j)}_{=\, 1} \;=\; \mathrm{IP}_b(a'_j) + t.$$
Embedding each $p_j, q_j$ into block $B_j$ (zeros elsewhere) keeps them inside $\ker_{\mathbb{F}_2}(A)$ even when rows of $A$ couple distinct blocks! Thus $a' := a_0 + \sum_{j=1}^m (1 + \omega_j(a_{0,j}, q_j)) p_j \in W$ and $\psi(t) = a' + \sum_j t_j q_j \in W_{\mathbb{K}}$ satisfy Part (1).

**Part (2).** Let $A \in \mathcal{C}_{F \circ \mathrm{IP}_b}$ be any Boolean-falsifiable axiom ($S_{\mathbb{F}_2}(A) \neq \emptyset$). By $\mathbb{K}$-soundness, $S_{\mathbb{K}}(A) \cap V_{\mathbb{K}}(F \circ \mathrm{IP}_b) = \emptyset$, so by Part (1) $S_{\mathbb{F}_2}(A)$ cannot satisfy $r_j < b$ on all blocks; hence $\mathrm{rk}(A) \ge \max_j r_j \ge b$ and $|S_{\mathbb{F}_2}(A)| \le 2^{N - b}$. In any sound refutation, the falsifier sheets of the distinct used axioms must cover all $2^N$ Boolean assignments, requiring at least $2^N / 2^{N - b} = 2^b$ distinct input axioms! $\blacksquare$

**Honest Scope & Prior-Art Disclosure (Critical!):**
1. **No Proof-Hardness Beyond Encoding Size:** As Part (2) makes completely transparent, Theorem 3's width ($\ge b$) and size ($\ge 2^b$) bounds merely reflect the **necessary input axiom count** of any $\mathbb{K}$-sound encoding of $F \circ \mathrm{IP}_b$ (for full block truth-table clauses one already has width $2b$ and $2^{2b}$ axioms, and e.g. $x_1^2 + x_1 + 1 = 0$ with arbitrarily many unused base variables is refuted by a binary decision tree in $2^{2b}$ leaves independent of $m$!). The genuine contribution of Theorem 3 is purely the sharp $r_j < b$ affine-section construction over arbitrary extensions $\mathbb{K}$ under coupled block constraints.
2. **Prior Work:** **Cohen & Shinkar (`ECCC TR14-099`, §6 & Appendix A)** already use the fact that binary inner product on $2b$ bits takes both values on every affine subspace of dimension $> b$, together with this cover count. Real proof-complexity lifting transfers *base hardness* (growing with $m$, not just gadget width $b$): see Garlík–Kołodziejczyk (Thm. 18), Part–Tzameret (ITCS 2020, Thm. 44), Chattopadhyay–Mande–Sanyal–Sherif (2022, Thm. 1.2), Beame–Koroth (`TR22-173`), Alekseev–Itsykson (`TR24-128`), Efremenko–Itsykson (CCC 2025), Itsykson–Podolskii–Shekhovtsov (CCC 2026), Li–Zhong (`TR26-241`), and Pitassi–Robere (STOC 2018). *(Erratum from Draft 1: we also withdraw Draft 1's inaccurate attribution of a full $2^{\Omega(w\log n)}$ tree lower bound to [`ResXorEntropyLiftingFloor.lean:1220/3802`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/ResXorEntropyLiftingFloor.lean#L1220), which proves an arithmetic potential drop under two explicit inequalities rather than a standalone $2^{\Omega(w\log n)}$ tree theorem.)*

---

## Part II — Multiplicity-Code / $I_{\mathrm{bool}}$-Adic Jet Decomposition & Hasse Floor-Lift

*(Prior-Art Attribution: Theorems 4–6 are specialized $q = 2$ instances of the classical finite-field multiplicity-code decomposition and triangular Hasse calculus in **Augot, Levy-dit-Vehel & Ngô (`arXiv:1509.00279`, Lemmas 1–2)** and **Kopparty (2015, *Theory of Computing*, §6, eqs. 6.1–6.3)**.)*

### II.1 Theorem 4 — Canonical $I_{\mathrm{bool}}$-Adic Free-Module Decomposition

**Theorem 4 (Augot–Levy-dit-Vehel–Ngô 2015 / Kopparty 2015, $q = 2$ Specialization — Folklore-Elementary).**
*Let $u_i := x_i^2 + x_i \in \mathbb{F}_2[x_1, \dots, x_n]$. With this fixed choice of generators $\{u_i\}$ and multilinear representatives $\{x^S : S \subseteq [n]\}$, $\mathbb{F}_2[x_1, \dots, x_n]$ is a free $\mathbb{F}_2[u_1, \dots, u_n]$-module of rank $2^n$: every $C(x) \in \mathbb{F}_2[x_1, \dots, x_n]$ expands uniquely as*
$$C(x) \;=\; \sum_{\gamma \in \mathbb{N}^n} g_\gamma^{\mathrm{ML}}(x)\, u^\gamma, \qquad g_\gamma^{\mathrm{ML}} \text{ multilinear.}$$
*Moreover:*
1. $g_{\mathbf{0}}^{\mathrm{ML}}(x)$ is the unique multilinear Boolean ANF of $C$ on $\{0, 1\}^n$.
2. *For $C = 0$, every $g_\gamma^{\mathrm{ML}} = 0$; for $C \neq 0$, if $\max_i \deg_{x_i}(C) \le 2d + 1$, then $g_\gamma^{\mathrm{ML}} = 0$ whenever $\exists i$ with $\gamma_i > d$.*

*Proof.*
For $n = 1$, monic division by $u = x^2 + x$ spans $\mathbb{F}_2[x]$ over $\mathbb{F}_2[u]$ with basis $\{1, x\}$, and distinct leading degrees $2k + \mathbf{1}_{x}$ prevent cancellation of the highest-degree term, giving freeness. Tensoring over $\mathbb{F}_2$ across $i = 1, \dots, n$ proves freeness and uniqueness for all $n$. Part (1) holds by reducing mod $\langle u_1, \dots, u_n \rangle$ (evaluation on $\{0, 1\}^n$ is injective on multilinear polynomials by Möbius inversion). For Part (2), each basis product $x^S u^\gamma$ has distinctive leading multi-exponent $2\gamma + \mathbf{1}_S \in \mathbb{N}^n$ (in the product partial order, hence in any monomial order): grouping by $(\gamma_i, \mathbf{1}_{i \in S})$ cannot cancel the maximal $x_i$-degree term because the remaining variables form independent basis elements, so $\deg_{x_i}(C) = \max\{2\gamma_i + \deg_{x_i}(g_\gamma^{\mathrm{ML}}) : g_\gamma^{\mathrm{ML}} \neq 0\}$. $\blacksquare$

---

### II.2 Theorem 5 — Exact $k$-mm Floor-Lift Recovery & 2mm Mixed-Curvature Curl Identity

Define the Hasse–Schmidt hyperderivative $D^{(\alpha)}$ on $\mathbb{F}_2[x_1, \dots, x_n]$ linearly by
$$D^{(\alpha)}(x^\beta) \;:=\; \begin{cases} \left(\prod_{i=1}^n \binom{\beta_i}{\alpha_i} \bmod 2\right) x^{\beta - \alpha} & \text{if } \alpha_i \le \beta_i \text{ for all } i \in [n], \\ 0 & \text{otherwise.} \end{cases}$$
Let $R_k := \mathbb{F}_2[\varepsilon_1, \dots, \varepsilon_n] / \langle \varepsilon_1, \dots, \varepsilon_n \rangle^k$ (truncating by **total** degree $\ge k$), so $C(b + \varepsilon) = \sum_{|\alpha| < k} (D^{(\alpha)} C)(b)\,\varepsilon^\alpha \in R_k$. For multilinear $h$, $\Delta_i h(b) = h(b \oplus e_i) \oplus h(b) = (D^{(e_i)} h)(b)$ and $\Delta_S h = D^{(e_S)} h$.

**Theorem 5 (Triangular Hasse Recovery for Squarefree & Order-2 Diagonal Layers — Kopparty 2015 Specialization).**
*Write $C(x) = \sum_\gamma g_\gamma^{\mathrm{ML}}(x) u^\gamma$ with $f := g_{\mathbf{0}}^{\mathrm{ML}}$, $H_i := g_{e_i}^{\mathrm{ML}}$, $q_{ij} := g_{e_i+e_j}^{\mathrm{ML}}$ ($i < j$), and $r_i := g_{2e_i}^{\mathrm{ML}}$. For every $b \in \{0, 1\}^n$:*
1. **1mm Tangent ($R_2$):** $H_i(b) = (D^{(e_i)} C)(b) \oplus \Delta_i f(b)$.
2. **2mm Mixed-Curvature Curl ($R_3$):** $q_{ij}(b) = \bigl((D^{(e_i + e_j)} C)(b) \oplus \Delta_i \Delta_j f(b)\bigr) \oplus \Delta_j H_i(b) \oplus \Delta_i H_j(b)$ ($1 \le i < j \le n$).
3. **2mm Diagonal ($R_3$):** $r_i(b) = (D^{(2e_i)} C)(b) \oplus H_i(b) \oplus \Delta_i H_i(b)$.
4. **Squarefree Subset Recursion ($R_k$, $|S| < k$):** $(D^{(e_S)} C)(b) = \sum_{T \subseteq S} (\Delta_{S \setminus T}\, g_{e_T}^{\mathrm{ML}})(b)$.

*Proof.*
Substituting $x_i = b_i + \varepsilon_i$ ($b_i \in \{0, 1\}$) into $u_i = x_i^2 + x_i$ gives $u_i(b + \varepsilon) = \varepsilon_i + \varepsilon_i^2 \in \langle \varepsilon \rangle$.
- For any squarefree $\varepsilon^S$ ($|S| < k$), any $\gamma$ with $\gamma_i \ge 2$ contributes a factor $(\varepsilon_i + \varepsilon_i^2)^2 = \varepsilon_i^2 + \varepsilon_i^4$ (zero squarefree part), and any $\gamma = e_T$ with $T \not\subseteq S$ introduces a variable outside $S$. Each $T \subseteq S$ contributes $\varepsilon^T$ from $u^{e_T}(b+\varepsilon)$ times $(\Delta_{S \setminus T} g_{e_T}^{\mathrm{ML}})(b)\,\varepsilon^{S \setminus T}$ from multilinear $g_{e_T}^{\mathrm{ML}}(b + \varepsilon)$, proving (4) (and specializing $|S| = 1, 2$ gives (1) and (2)).
- For $\varepsilon_i^2$, only $\gamma \in \{\mathbf{0}, e_i, 2e_i\}$ contribute: $0$ from multilinear $f$, $H_i(b) \oplus \Delta_i H_i(b)$ from $H_i(b+\varepsilon)(\varepsilon_i + \varepsilon_i^2)$, and $r_i(b)$ from $r_i(b+\varepsilon)(\varepsilon_i^2 + \varepsilon_i^4)$, proving (3). $\blacksquare$

*(Scope caveats noted by Astra 6.3: (a) Theorem 5 treats squarefree indices plus the separate order-2 diagonal formula — it is not a full all-multi-index algorithm; (b) recovering $q_{ij}(b)$ requires evaluating $\Delta_j H_i, \Delta_i H_j$ at **neighboring corners** — a single corner's order-2 jet does NOT determine $q_{12}$ even if the full Boolean shadow is known, e.g. $C = u_1 x_2^2 = u_1 x_2 + u_1 u_2$ and $0$ have identical jets through order 2 at the origin and identical zero shadows, yet $q_{12}(C) = 1$!)*

---

### II.3 Theorem 6 — Formal Frobenius Diagonalization, Square Expansion, & Withdrawn Diagnostic Claim

**Theorem 6 (Formal Frobenius Hasse Identities & Additive Erasure — Folklore-Elementary).**
1. **Formal Iterated Frobenius Identity:** *For every $C \in \mathbb{F}_2[X_1, \dots, X_n]$, every $r \ge 1$ ($s := 2^r$), and every $\alpha \in \mathbb{N}^n$, the formal identity in $\mathbb{F}_2[X_1, \dots, X_n]$ holds:*
   $$D^{(\alpha)}(C^s)(X) \;=\; \begin{cases} \bigl(D^{(\alpha / s)} C(X)\bigr)^s & \text{if } s \mid \alpha_i \text{ for all } i \in [n], \\ 0 & \text{otherwise.} \end{cases}$$
   *Specializing $X \mapsto b \in \{0, 1\}^n$ drops the outer $s$-th power ($v^s = v$ in $\mathbb{F}_2$): $(D^{(\alpha)}(C^s))(b) = (D^{(\alpha/s)} C)(b)$ when $s \mid \alpha_i$ for all $i$, and $0$ otherwise. In particular: for all $r \ge 1$, every squarefree derivative $D^{(e_S)}(C^s) \equiv 0$ ($S \neq \emptyset$) and every odd-degree derivative (including all 1mm and 3mm derivatives) vanishes identically; at order 2, $D^{(e_i + e_j)}(C^s) \equiv 0$ for all $i \neq j$ and all $r \ge 1$, while $D^{(2e_i)}(C^2)(b) = (D^{(e_i)} C)(b)$ for $r = 1$ (and $D^{(2e_i)}(C^s) \equiv 0$ for $r > 1$).*
2. **Multilinear Square Expansion:** *For every multilinear $f \in \mathbb{F}_2[x_1, \dots, x_n]$, $f(x)^2 = f(x + u) = \sum_{S \subseteq [n]} (\Delta_S f)(x)\, u^S$.*
3. **Additive Erasure:** *For any $h \in \mathbb{F}_2[x]$ and any finite sum $\sum_{t=1}^q g_t^{2^{r_t}}$ ($r_t \ge 1$), $D^{(\alpha)}\bigl(\sum_t g_t^{2^{r_t}} + h\bigr) = D^{(\alpha)}(h)$ for every $\alpha$ containing at least one odd coordinate $\alpha_i$.*

*Proof.*
For (1), expand at **formal indeterminates** $X = (X_1, \dots, X_n)$ in $\mathbb{F}_2[X][\varepsilon]$: because Frobenius $(\cdot)^s$ is a ring endomorphism in characteristic 2,
$$C(X + \varepsilon)^s \;=\; \left(\sum_\beta (D^{(\beta)} C)(X)\, \varepsilon^\beta\right)^s \;=\; \sum_\beta (D^{(\beta)} C)(X)^s\, \varepsilon^{s\beta}.$$
Comparing coefficients of $\varepsilon^\alpha$ proves the formal identity in $\mathbb{F}_2[X]$; specializing to $b \in \{0, 1\}^n$ then uses $v^s = v$ in $\mathbb{F}_2$. For (2), $f(x)^2 = \sum_T c_T \prod_{i \in T}(x_i + u_i) = f(x + u) = \sum_S (\Delta_S f)(x)\, u^S$ by multilinear Taylor expansion. Part (3) follows immediately from $\mathbb{F}_2$-linearity of $D^{(\alpha)}$ and Part (1). $\blacksquare$

**Explicit Withdrawal of Draft 1's Line-225 Diagnostic Claim (Astra's Two Counterexamples, Verified in [`verify_pang_goldreich4_and_fixes.py`](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track5_ghosts_resxor_tensor/verify_pang_goldreich4_and_fixes.py)):**
Draft 1 falsely claimed that matching $f$'s 2mm mixed curvature on top of $f^2$ forces $q_{ij} = \Delta_i \Delta_j f$, and that $k$-mm jets diagnose whether a square was added. **Both claims are false and are withdrawn:**
1. **Cancellation of $q_{12}$:** Take $f = x_1 x_2$ and $C = f^2 + u_1 u_2$. Then $C$ matches $f$'s shadow AND matches $f$'s mixed derivative (`1` everywhere), yet $f^2$'s own $u_1 u_2$ term cancels the added $u_1 u_2$, giving **total $q_{12}(C) = 0$**! In general, matching $f$'s mixed derivative forces only $q_{ij}(C) = \Delta_j H_i \oplus \Delta_i H_j$ (by Theorem 5(2)).
2. **Jet-Cutoff Blindness:** For *any* fixed order cutoff $k$, $C = f^2 + u_1^j$ with odd $j \ge k$ has **identical jets to $f^2$ modulo $\langle \varepsilon \rangle^k$ at every Boolean corner**, yet its formal derivative $D^{(e_1)} C = u_1^{j-1} \neq 0$, so $C$ is NOT a square! Moreover, odd-coordinate derivatives are *invariant* under adding squares, so they cannot detect whether a square was added.

---

## Part III — Pseudo-Boolean Möbius Dipole Law & Track 5A Experimental Audit

### III.1 Theorem 7 — Outside-vs.-Inside Dipole Law (Repaired Hypotheses & Acyclic Counterexample)

*(Prior-Art Attribution: Part (1) is the classical discrete derivative in Möbius coordinates of **Grabisch, Marichal & Roubens (1999, Def. 2.1 & eq. 9)**; Part (4) is elementary Euler weighting.)*

For $T : \{0, 1\}^n \to \mathbb{Z}$ with integer Möbius expansion $T(x) = \sum_{S \subseteq x} c_S(T)$, define at every $x$ with $T(x) \neq 0$:
$$\mathrm{CoM}_i(T; x) := \frac{1}{T(x)} \sum_{S \subseteq x,\; i \in S} c_S(T), \qquad \mathrm{CoM}_{\deg}(T; x) := \frac{1}{T(x)} \sum_{S \subseteq x} |S|\, c_S(T) = \sum_{i=1}^n \mathrm{CoM}_i(T; x).$$

**Theorem 7 (Pseudo-Boolean Möbius Balance Point & Formal Euler Shift — Folklore-Elementary).**
1. **General Identity:** *For every $T : \{0, 1\}^n \to \mathbb{Z}$ and every $x \in \{0, 1\}^n$ with $T(x) \neq 0$ (even if $T(x) < 0$),*
   $$\mathrm{CoM}_i(T; x) \;=\; \mathbf{1}_{x_i = 1} \cdot \left(1 - \frac{T(x \oplus e_i)}{T(x)}\right), \qquad \mathrm{CoM}_{\deg}(T; x) \;=\; |x| - \frac{1}{T(x)} \sum_{i : x_i = 1} T(x \oplus e_i).$$
   *(At $x = \mathbf{0}$, $\mathrm{CoM}_{\deg}(T; \mathbf{0}) = 0$ whenever $T(\mathbf{0}) \neq 0$.)*
2. **Outside Wall (Boolean 1-Inputs):** *For every $f : \{0, 1\}^n \to \{0, 1\}$ and every $x \in f^{-1}(1)$, $\mathrm{CoM}_i(f; x) \in \{0, 1\}$ and $\mathrm{CoM}_{\deg}(f; x) = s_1^{\downarrow}(f, x) \in [0, |x|] \subseteq [0, n]$.*
3. **Positive Counting-Lift Overshoot:** *Suppose $T : \{0, 1\}^n \to \mathbb{N}$ satisfies $T(x) > 0$ at some $x$ with $w = |x| \ge 1$ and $\mathrm{CoM}_{\deg}(T; x) = -\Delta < 0$. Then*
   $$\max_{i : x_i = 1} T(x \oplus e_i) \;\ge\; \left(1 + \frac{\Delta}{w}\right) T(x) \;>\; T(x) \qquad\text{and}\qquad \sum_{S \subseteq x} |c_S(T)| \;>\; T(x).$$
   *If $T$ is a **0/1-weighted counting contraction** (every local tensor entry in $\{0, 1\}$), this forces **some downward neighbor** $x \oplus e_i$ to have at least $2$ distinct valid internal assignments.*
4. **Formal Signed Polynomial Shift (Distinct Observable!):** *For $P(x) = f(x) + \sum_{i=1}^n (x_i^2 - x_i) H_i(x) \in \mathbb{Z}[x]$ with $f$ multilinear $\{0, 1\}$-valued, the formal Euler degree sum at any $x \in f^{-1}(1)$ equals $\mathrm{CoM}_{\deg}^{\mathrm{formal}}(P; x) = s_1^{\downarrow}(f, x) + \sum_{i : x_i = 1} H_i(x)$.*

*Proof.* Identical to Draft 1: Part (1) subtracts $\sum_{S \subseteq x \oplus e_i} c_S = T(x \oplus e_i)$ from $T(x)$; Part (2) sets $T = f \in \{0, 1\}$ at $f(x) = 1$; Part (3) averages $\sum_{x_i=1} T(x \oplus e_i) = (w + \Delta) T(x)$ over the $w \ge 1$ downward neighbors (using $T(x) > 0$) and notes nonnegative $c_S$ would force $\mathrm{CoM}_{\deg} \ge 0$; Part (4) applies Euler's operator $\sum_i x_i \partial_i$ using $x_i(2x_i - 1) = x_i$ on $\{0, 1\}^n$. $\blacksquare$

**Honest Caveats & Astra's Acyclic Negative-Dipole Counterexample (Loop Claim Withdrawn!):**
1. **Cycles/Loops Are NOT Needed for Negative Dipoles:** Even with 0/1-entry trivalent gates, an **acyclic** tree can produce arbitrarily negative balance points! Take 1 exterior bit $x$, make $d$ copies via a tree of `COPY_3` equality gates, and at each leaf attach a private internal bit allowed $\{0, 1\}$ when $x = 0$ and only $\{0\}$ when $x = 1$. This acyclic trivalent network realizes $T(0) = 2^d$, $T(1) = 1$, Boolean shadow $x$, and $\mathrm{CoM}_{\deg}(T; 1) = 1 - 2^d$! Likewise, weighted factors with entry `2` give negative moments with a single assignment.
2. **Two Distinct Observables:** Part (3) measures integer values of a counting contraction, whereas Part (4) measures the scalar contraction $\sum_{x_i=1} H_i(x)$ of a signed polynomial (which discards inactive coordinates $x_i = 0$ and internal cancellations across $i$, so it does NOT recover the full tangent vector $(H_1, \dots, H_n)$!).

---

### III.2 Corrected Track 5A Experimental Audit ($N = 10, 12$) & Astra's Acyclic Inner-Product Control

*(Corrections to Draft 1 & [`overnight_deep_push_tests.py`](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track5_ghosts_resxor_tensor/overnight_deep_push_tests.py) per Astra's §3 audit:)*
- **Exact Global Maxima Across ALL Balanced Cuts:** Draft 1's table reported maxima over only 5 of 126 (`N = 10`) and 4 of 462 (`N = 12`) cuts, and used dual-prime ranks at $N = 12$. Below we report **exact global maxima across all 126 / 462 balanced cuts** (independently computed over $\mathbb{Z}$ and $\mathbb{F}_2$ by Astra using FLINT across all 4,326 matrices!) alongside our sampled maxima. Here `gap := rk_Q - rk_{F_2}` counts the number of nonzero even Smith invariant factors (not the sum of 2-adic valuations).
- **Non-Bijectivity & Non-Expander Disclaimers:** The 6-bit $\chi$-inspired map in `overnight_deep_push_tests.py` is **NOT a bijection** (only 56 distinct outputs out of 64; inputs `0, 21, 42` all map to `0`; the 5-bit variant has 22 outputs) and supplies no trivalent wiring; likewise, the fixed 16-vertex and 20-vertex trivalent networks are concrete finite networks without an expansion-constant or family proof.
- **Exact Nonzero-Denominator Counts in Experiment 3:** `overnight_deep_push_tests.py` skips zero denominators (`T_Z(x) = 0`), so the exact verified input counts in Experiment 3 are **`256`** (`ExpLoop_Collapse_8`), **`238`** (`ExpRouter_Nonlin_8`), and **`16`** (`ExpRouter_Linear_8`) — not "256/256" on all three!
- **Selected `Goldreich4` Targets:** In Experiment 1, the three tested targets (`21, 36, 45` for $m = 5, 6, 7$) were specifically *selected* for having $\mathbb{F}_4$ roots (on the same wiring, target `5` for $m = 5$ has **no** $\mathbb{F}_4$ root, and target `64` for $m = 6$ has root $(0, \omega, 1, \omega, \omega, \omega)$ surviving $x_0 = 0$; Astra's lexicographic Gröbner bases confirm Krull dimension `0` for the three selected ideals and the unit ideal upon adjoining $x_0^2 + x_0$).

| Size $N$ | Fixed Finite Function / Network | Sample `max rk_F2` | **Exact Global `max rk_F2`** | Sample `max gap` | **Exact Global `max gap`** | `Z` Min `CoM_deg` (`max Z`) |
|---:|---|---:|---:|---:|---:|---|
| `10` | `G6_10e` `ExistsPM` | `13` | `15` | `0` | `0` | `0` (`1`) |
| `10` | `G6_10e` `Exists2F` | `10` | `10` | `0` | `0` | `0` (`1`) |
| `10` | `G6_10e` `ExistsHC` | `7` | `7` | `1` | `1` | `0` (`1`) |
| `10` | 16-vertex trivalent net (`|supp|=232`) | `7` | `7` | `3` | **`5`** (`{0,1,2,5,9}`: `11` vs `6`) | `-10` (`84`) |
| `10` | 5-bit $\chi$-inspired map (`22` outputs) | `24` | `24` | `0` | `0` | `0` (`1`) |
| `10` | **Acyclic $\mathrm{IP}_5$ control (Astra)** | — | **`5`** | — | **`26`** (`31` vs `5`!) | `2` (`1`, unique!) |
| `12` | `Octahedron_6` `ExistsPM` | `31` | `34` | `0` | `0` | `0` (`1`) |
| `12` | `Octahedron_6` `Exists2F` | `35` | `35` | `0` | **`1`** | `0` (`1`) |
| `12` | `Octahedron_6` `ExistsHC` | `32` | `32` | `2` | **`4`** | `0` (`1`) |
| `12` | `Cube_8` `ExistsPM` / `2F` / `HC` | `22`/`13`/`8` | `37`/`14`/`8` | `0`/`1`/`0` | `0`/`1`/`0` | `0` (`1`) |
| `12` | 20-vertex trivalent net (`|supp|=2048`) | `2` | `2` | `0` | `0` | `-6` (`130`) |
| `12` | 6-bit $\chi$-inspired map (`56` outputs) | `56` | `56` | `1` | `1` (`34` vs `33`) | `0` (`1`) |
| `12` | **Acyclic $\mathrm{IP}_6$ control (Astra)** | — | **`6`** | — | **`57`** (`63` vs `6`!) | `2` (`1`, unique!) |

**Stronger Elementary Control (Astra 6.3, Verified in [`verify_pang_goldreich4_and_fixes.py`](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track5_ghosts_resxor_tensor/verify_pang_goldreich4_and_fixes.py)):**
Take the binary inner product $\mathrm{IP}_h(x, y) = \sum_{t=1}^h x_t y_t \bmod 2$ on $N = 2h$ exterior bits, realized by an **acyclic linear-size trivalent network** ($h$ AND gates, an XOR tree, and an output pin `1`, with unique internal assignment per supported input, so $T_{\mathbb{Z}} = T_{\mathbb{F}_2}$). Across the $x \mid y$ cut:
- $\mathrm{rk}_{\mathbb{F}_2}(M_{xy}) = h$ (via factorization $M = X Y^\top$ and an $h \times h$ identity minor),
- $\mathrm{rk}_{\mathbb{Q}}(M_{xy}) = 2^h - 1$ (since the $2^h - 1$ nonzero rows $(1 - \chi_x)/2$ are linearly independent by Walsh character orthogonality!).
Hence the single-cut rank gap is **$2^h - 1 - h$** — already **`26`** at $N = 10$ and **`57`** at $N = 12$ on an acyclic linear-size network! This cleanly falsifies using a large single-cut rank gap $\mathrm{rk}_{\mathbb{Q}} - \mathrm{rk}_{\mathbb{F}_2}$ as a sufficient condition for circuit hardness (while making no overstated universal claim about arbitrary invariants of one cut or about [`Cat0TrivalentTransfers.lean:413`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Cat0TrivalentTransfers.lean#L413), which specifically assumes a star-bounded metric price and all-pairs walks of normalized congestion $\le 1$).

---

## Revision Audit Summary

| Result | Revised Status | Honest Novelty / Scope Assessment |
|---|---|---|
| **Corollary 0** (Pang + Lean `Goldreich4` PC deg $\implies \exp(\Omega(m))$ DAG `Res(⊕)` size) | **Paper Deduction (External Cor. 1.3 + Lean PC Thm)** | Most consequential addition for this repo (credited to Astra 6.3); not yet formalized in Lean. |
| **Theorem 1** ($\mathbb{K}$-Seam Conservation, Equalities + Semantic Weakening / `Sem-Lin`) | **Valid** | Folklore-Elementary; clean geometric view of off-floor pivots. |
| **Theorem 2** (Coordinate Pivot-Label Cover; Inference-Node Bound Withdrawn) | **Repaired** | Folklore-Elementary; Astra's $n=2$ counterexample documented verbatim. |
| **Theorem 3** (Sharp $r_j < b$ Blockwise $\mathrm{IP}_b$ Extension Section) | **Valid & Sharpened** | Modest refinement of Cohen–Shinkar (2014); proof bounds only match necessary $2^b$ input-axiom count! |
| **Theorems 4–6** ($I_{\mathrm{bool}}$-Adic Free Module, Hasse Recovery, Frobenius Identities) | **Valid & Repaired** | Folklore-Elementary ($q=2$ case of Augot et al. 2015 / Kopparty 2015); line-225 diagnostic claim withdrawn with both counterexamples. |
| **Theorem 7** (Pseudo-Boolean Möbius Dipole & Formal Euler Shift) | **Valid & Repaired** | Folklore-Elementary (Grabisch et al. 1999); loop-certification claim withdrawn via Astra's acyclic $1 - 2^d$ tree. |
| **Track 5A Audit** ($N = 10, 12$ Global Cuts + Acyclic $\mathrm{IP}_h$ Control) | **Audited Exact** | Acyclic $\mathrm{IP}_h$ achieves exponential single-cut gap $2^h - 1 - h$ (`26, 57`) in linear size! |
