# Erasing Cubic Wires from Boolean Matrix Multiplication Circuits (and the Exact Degree-4 Guitar-Harmonics Wall)

**Track 8 Standalone Proof Draft — Audited by Astra-6.3 (`xhigh`) & Formally Verified in Lean 4**  
**Formal Artifact:** [Track8.lean](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean) (`5,667` lines, Lean `v4.36.0` + Mathlib4 `v4.36.0`, zero `sorry`, zero custom axioms, zero `native_decide`; full index and `#print axioms` audit in [TRACK8_LEAN_STATUS.md](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/TRACK8_LEAN_STATUS.md)).  
**Computational Audits:** [audit_steps_a_and_b.py](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track8_cubic_wires_mm/audit_steps_a_and_b.py), [guitar_harmonics_deg4.py](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track8_cubic_wires_mm/guitar_harmonics_deg4.py), [check_deg4_cases32_33.py](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track8_cubic_wires_mm/check_deg4_cases32_33.py).

---

## Abstract & Main Results

We prove an unconditional reduction from arbitrary-depth Boolean circuits over $\mathbb{F}_2$ (with free $\mathrm{XOR}$ and constants, arbitrary nonlinear wire reuse, idempotence $x_i^2 = x_i$, and arbitrary $A \oplus B$ input mixing) whose intermediate wires have algebraic degree at most $3$ to bilinear tensor decompositions of a smaller matrix multiplication tensor $\mathrm{MM}_k$, extend it cleanly to **unbounded-degree** circuits that are semantically affine-stepped above degree $3$, and pinpoint the exact algebraic boundary at degree $4$ where uniform per-direction parity-cut peeling hits a sharp wall.

1. **Theorem B (Standalone Matrix Multiplication Extraction Under Linear Constraints — locally Lean-verified).**  
   Let $n, h \ge 0$ and $\ell \ge \lceil \sqrt{h} \rceil$, and set $k = \max(0, n - 2\ell)$. For *any* $h$ homogeneous linear functionals $f_1, \dots, f_h : \mathbb{F}_2^{n\times n} \times \mathbb{F}_2^{n\times n} \to \mathbb{F}_2$ (arbitrarily coupling entries of $A$ and $B$), there exist linear embeddings $\Phi_A, \Phi_B : \mathbb{F}_2^{k\times k} \to \mathbb{F}_2^{n\times n}$ and matrices $P \in \mathbb{F}_2^{k\times n}$, $Q \in \mathbb{F}_2^{n\times k}$ such that for all $X, Y \in \mathbb{F}_2^{k\times k}$:
   $$f_s(\Phi_A(X), \Phi_B(Y)) = 0 \quad (1 \le s \le h), \qquad P \cdot \big(\Phi_A(X)\,\Phi_B(Y)\big) \cdot Q = X Y.$$

2. **Theorem A (Two-Cut Cubic Erasure — Tight, locally Lean-verified).**  
   For every Boolean straight-line program $P$ over $\mathbb{F}_2^N$ whose wires all have algebraic degree $\le 3$, let $t = \dim_{\mathbb{F}_2} \mathrm{span}\{\,w \bmod \mathcal{P}_{\le 2} : w \text{ a wire of } P\,\}$ be the dimension of the span of all cubic parts. Then there exists a linear subspace $V \le \mathbb{F}_2^N$ of codimension at most $2t$ on which *every* wire of $P$ simultaneously has algebraic degree $\le 2$. Moreover, the constant $2$ is exact: on $\mathbb{F}_2^6$, the single gate $u \cdot v = (x_0 x_1 + x_2 x_3 + x_4)(x_0 x_2 + x_1 x_3 + x_5)$ has degree $3$, resists every single homogeneous parity cut, and drops to degree $\le 2$ under two cuts.

3. **Theorem 1 (Degree-3 $\mathrm{MM}_n$ Tensor-Rank Lower Bound — locally Lean-verified; Act I consequence external).**  
   Let $C$ be *any* arbitrary-depth Boolean circuit over $\mathbb{F}_2$ computing $\mathrm{MM}_n$ with $m$ $\mathrm{AND}$ gates such that every wire has algebraic degree $\le 3$, and let $t$ be the dimension of the span of cubic parts of its wires. Setting $k = \max(0, n - 2\lceil\sqrt{2t}\rceil)$, we have unconditionally (verified in [Track8.lean:4436](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L4436)):
   $$R_{\mathbb{F}_2}(\mathrm{MM}_k) \;\le\; 2m.$$
   By monotonicity of bilinear tensor rank ($k_1 \le k_2 \implies R_{\mathbb{F}_2}(\mathrm{MM}_{k_1}) \le R_{\mathbb{F}_2}(\mathrm{MM}_{k_2})$, verified in [Track8.lean:405](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L405)), whenever $1 \le q \le n$ and $2m < R_{\mathbb{F}_2}(\mathrm{MM}_q)$, we obtain the **exact** finite-$n$ lower bound (with exact ceiling correction):
   $$t \;>\; \frac{1}{2}\left\lfloor \frac{n - q}{2} \right\rfloor^2.$$
   *(External plug-in consequence, NOT imported into `Track8.lean`):* Combining Theorem 1 (via transitivity wrapper `track8_deg3_mc_f2mm_of_tensor_rank_lb` at [Track8.lean:4448](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L4448)) with the external OpenAI Act I lower bound $R_{\mathbb{F}_2}(\mathrm{MM}_k) \ge k^{9/4}$ (more generally any $R_{\mathbb{F}_2}(\mathrm{MM}_k) = \Omega(k^{9/4 - o(1)})$), any family of arbitrary-depth degree-$\le 3$ Boolean circuits computing $\mathrm{MM}_n$ with $m = o(n^{9/4})$ (in particular $m = O(n^2)$) must satisfy
   $$\liminf_{n \to \infty} \frac{t}{n^2} \;\ge\; \frac{1}{8}.$$

4. **Theorems 2 & 3 (Guitar-Harmonics Investigation: Unbounded-Degree Affine-Stepped Peeling vs. Exact Sharp Degree-4 Wall — locally Lean-verified).**  
   - *Stronger Unbounded-Degree Peeling (Theorem 2):* Call a program $P$ **semantically affine-stepped above degree $3$** (`IsAffineSteppedAbove3 P`, [Track8.lean:4545](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L4545)) if every gate wire whose global degree exceeds $3$ admits a factorization through earlier wires in which at least one factor is globally affine ($\deg \le 1$) — strictly more general than requiring one of the syntactic gate operands to be affine, while degree-$\le 3$ wires remain completely unrestricted. With **no global degree cap $d$** and **no sum over higher levels**, peeling directly modulo quadratics yields ([Track8.lean:4579](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L4579)):
     $$R_{\mathbb{F}_2}\!\big(\mathrm{MM}_{n - 2\lceil\sqrt{2\,t_{\ge 3}}\rceil}\big) \;\le\; 2m, \qquad t_{\ge 3} := \dim_{\mathbb{F}_2} \mathrm{span}\{\,w_i \bmod \mathcal{P}_{\le 2}\,\}.$$
   - *Exact Sharp Degree-4 Wall (Theorem 3):* A **uniform constant number of parity cuts per independent quartic direction** fails at $4 = 2 + 2$. For every $r \ge 1$, the single quartic wire $w_r(z) = A_r(z) \cdot B_r(z)$ on $\mathbb{F}_2^{4r}$ ($A_r = \sum_{i=0}^{r-1} z_{2i} z_{2i+1}$, $B_r = \sum_{i=0}^{r-1} z_{2r+2i} z_{2r+2i+1}$, computable by $2r + 1$ $\mathrm{AND}$ gates of depth $2$ with $t_4 = 1$) resists *every* linear *and* affine subspace $K + s \subseteq \mathbb{F}_2^{4r}$ of codimension $< r$, while exact codimension $r$ kills it identically ($c^*(w_r) = r$). Moreover, **all three** exact nonlinear degree-4 operand pairs — exact $(2,2)$, exact $(3,2)$, and exact $(3,3)$ — realize $u \cdot v = w_r$ identically on the **same $4r$ variables** ([Track8.lean:5393](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L5393)). *(Scope caveat: this wall rules out uniform constant cuts per independent quartic direction, NOT all parity-cut or output-sensitive restriction methods; see Section 5.2.)*

---

## Prior Work & Literature Context

| Reference | Contribution & Relation to Track 8 |
|---|---|
| **Strassen's Compression Theorem** (Wigderson–Zuiddam, *Asymptotic Spectra*, Part III Thm 11.8; CCC 2026 *Asymptotic Rank Speedup Theorems, Revisited* §5.4) | Classical tensor-compression paradigm bounding how many linear cuts / projections preserve a large sub-tensor. Our Step B is a direct, constructive, self-contained $\mathbb{F}_2$ matrix-multiplication extraction theorem yielding $k = \max(0, n - 2\lceil\sqrt{h}\rceil)$ with explicit Frobenius duality and zero characteristic assumption. *(Future direction noted by Astra-6.3: applying Strassen's large-field basis-shifting after polarizing is a candidate route toward improving our $\liminf t/n^2 \ge 1/8$ constant toward $1/4$.)* |
| **Boyar–Find** (`arXiv:1407.6169`) | Foundational study of multiplicative complexity of quadratic Boolean functions and the structural gap between quadratic-wire circuits and unrestricted multiplicative-complexity circuits. |
| **Yuki Obuchi** (`ObuchiYuki/math`: `Flatten.lean` & `ADDITIVE.md`; `ObuchiYuki/f2-matmul-and-complexity`) | Introduced the quotient-space invariant and the sleek 4-fiber light-weight proof of the degree-2 quadratic-product dichotomy (which we formalize cleanly in Section 4.1 of [Track8.lean](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L3634-L4060)), and separately proved unrestricted $> 2n^2$ lower bounds in the same underlying XOR–AND circuit model with unrestricted intermediate degree (`ObuchiYuki/f2-matmul-and-complexity`, whereas Track 8 restricts intermediate wire degree to $\le 3$ or affine-stepped above degree $3$). |
| **Carlet–Feukoua–Sălăgean (2025, Prop 8 & Thm 9)** (`doi:10.1007/s10623-025-01702-z`) | Systematic theory of algebraic degree-drop stability of Boolean functions under affine subspace restrictions; Prop 8 & Thm 9 give stability index $r - 1$ (minimum degree-dropping codimension $r$) for direct sums of $r$ disjoint monomials such as each factor $A_r$ and $B_r$ individually (Section 5.2). |
| **OpenAI Act I (`ω_{𝔽₂} = 9/4`)** *(external)* | External formalization of $R_{\mathbb{F}_2}(\mathrm{MM}_k) \ge k^{9/4}$ (asymptotically $\Omega(k^{9/4 - o(1)})$). **Not imported** into `Track8.lean`; combines externally with our locally verified `track8_deg3_mc_f2mm_of_tensor_rank_lb` to force $\liminf t / n^2 \ge 1/8$ for $m = o(n^{9/4})$. |

---

## 1. Circuit Model, Algebraic Degree, and Tensor Rank

We work over $\mathbb{F}_2$ (`ZMod 2`). Let $\mathcal{F}(E)$ be the algebra of functions $f : E \to \mathbb{F}_2$ on an $\mathbb{F}_2$-vector space $E$.

- **Discrete derivatives and algebraic degree:** For $a \in E$, define $(D_a f)(x) = f(x + a) + f(x)$. Iterating gives $D_{a_1,\dots,a_k} f = D_{a_1} \cdots D_{a_k} f$. A function $f : E \to \mathbb{F}_2$ has **algebraic degree $\le d$** (`IsDegLe d f`) iff $D_{a_0,\dots,a_d} f \equiv 0$ for all $a_0,\dots,a_d \in E$. On $\mathbb{F}_2^N$, this coincides with having a multilinear polynomial representation of degree $\le d$. Set $\mathcal{P}_{\le d}(E) := \{f \in \mathcal{F}(E) : \deg(f) \le d\}$.
  - *Coordinate-free closure:* $\deg(f + g) \le \max(\deg f, \deg g)$, $\deg(f \cdot g) \le \deg f + \deg g$, and for any affine map $\phi : E' \to E$, $\deg(f \circ \phi) \le \deg(f)$.
- **Multiplicative-complexity circuit (`MCCircuit`):** An $m$-$\mathrm{AND}$ straight-line program $P$ on $N$ inputs defines wires $w_0, \dots, w_{N+m-1} : \mathbb{F}_2^N \to \mathbb{F}_2$, where $w_0, \dots, w_{N-1}$ are the input coordinates and each gate wire $w_{N+g} = L_{g,1}(w_0,\dots,w_{N+g-1}) \cdot L_{g,2}(w_0,\dots,w_{N+g-1})$ multiplies two arbitrary affine combinations of earlier wires. Outputs are arbitrary affine combinations of all $N+m$ wires. There is **no restriction** on multiplicative depth, nonlinear wire reuse, idempotence ($x_i^2 = x_i$), or $A \oplus B$ input mixing.
- **Degree-quotient dimension:** For any program $P$ and integer $d$, define
  $$t_{\ge d+1}(P) \;:=\; \dim_{\mathbb{F}_2} \mathrm{span}_{\mathbb{F}_2}\!\big\{\, w_i \bmod \mathcal{P}_{\le d}(\mathbb{F}_2^N) : 0 \le i < N + m \,\big\}.$$
  When $P$ has degree $\le 3$ (`IsDegLeProgram 3 P`), $t := t_{\ge 3}(P)$ (`cubicSpanDim P`) is the $\mathbb{F}_2$-dimension of the span of the cubic parts of all wires of $P$ (always $t \le m$).
- **Bilinear tensor rank & monotonicity:** $R_{\mathbb{F}_2}(\mathrm{MM}_k)$ (`f2MMTensorRank k`) is the minimum $R \in \mathbb{N}$ such that there exist $U_r, V_r, W_r \in \mathbb{F}_2^{k\times k}$ ($1 \le r \le R$) with
  $$(X Y)_{i,j} = \sum_{r=1}^R (W_r)_{i,j} \, \langle U_r, X \rangle \, \langle V_r, Y \rangle \qquad \forall X, Y \in \mathbb{F}_2^{k\times k},$$
  where $\langle M, A \rangle := \sum_{a,b} M_{a,b} A_{a,b} \in \mathbb{F}_2$ is the Frobenius entrywise dot product. Restricting any rank-$R$ decomposition of $\mathrm{MM}_{k_2}$ to the leading $k_1 \times k_1$ subblock immediately yields a rank-$R$ decomposition of $\mathrm{MM}_{k_1}$, giving monotonicity $k_1 \le k_2 \implies R_{\mathbb{F}_2}(\mathrm{MM}_{k_1}) \le R_{\mathbb{F}_2}(\mathrm{MM}_{k_2})$ (`f2MMTensorRank_mono` at [Track8.lean:405](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L405)).

---

## 2. Standalone Step B: Matrix Multiplication Extraction Under Linear Constraints

The Frobenius pairing $\langle M, A \rangle = \sum_{i,j} M_{i,j} A_{i,j}$ on $\mathbb{F}_2^{n\times n}$ is symmetric and **nondegenerate** (equivalently, the standard dot product on $\mathbb{F}_2^{n^2}$). Consequently, for every subspace $S \le \mathbb{F}_2^{n\times n}$, $\dim S + \dim S^\perp = n^2$, $(S^\perp)^\perp = S$, and $(S_1 \cap S_2)^\perp = S_1^\perp + S_2^\perp$, even though subspaces over $\mathbb{F}_2$ can be self-orthogonal ($S \cap S^\perp \neq \{0\}$). Likewise, for the standard dot product on $\mathbb{F}_2^n$, $\dim U + \dim U^\perp = n$ and $(U^\perp)^\perp = U$.

For any subspaces $U, W \le \mathbb{F}_2^n$, define the **column-in-$U$ correction space** and **row-in-$W^\perp$ data space**:
$$\mathcal{C}_U := \{\, C \in \mathbb{F}_2^{n\times n} : \mathrm{colspace}(C) \subseteq U \,\}, \qquad \mathcal{D}_{W^\perp} := \{\, A_0 \in \mathbb{F}_2^{n\times n} : \mathrm{rowspace}(A_0) \subseteq W^\perp \,\}.$$
Since $\mathcal{C}_U = \mathrm{span}\{u v^\top : u \in U,\; v \in \mathbb{F}_2^n\}$ and $\langle M, u v^\top \rangle = u^\top M v = (M^\top u)^\top v$, we have
$$\mathcal{C}_U^\perp = \{\, M \in \mathbb{F}_2^{n\times n} : \forall u \in U,\; M^\top u = 0 \,\}. \tag{1}$$

### Lemma B.1 (Integer Double-Counting for Low-Rank Cut Subspace)
*Let $H \le \mathbb{F}_2^{n\times n}$ satisfy $\dim H \le \ell^2$ ($\ell \in \mathbb{N}$). Then there exists a tuple $(u_1,\dots,u_\ell) \in (\mathbb{F}_2^n)^\ell$ such that every $M \in H$ satisfying $M^\top u_a = 0$ for all $1 \le a \le \ell$ has $\mathrm{rank}(M) \le \ell$.*

**Proof.**
- *Case $\ell = 0$:* Then $\dim H = 0$, so $H = \{0\}$; the empty tuple works vacuously since $\mathrm{rank}(0) = 0$.
- *Case $\ell \ge 1$:* Let $H_{\mathrm{bad}} = \{M \in H : \mathrm{rank}(M) \ge \ell + 1\}$ and $\Omega = (\mathbb{F}_2^n)^\ell$ ($|\Omega| = 2^{\ell n}$). For each fixed $M \in H_{\mathrm{bad}}$, $\mathrm{rank}(M^\top) = \mathrm{rank}(M) \ge \ell + 1$ implies $\dim \ker(M^\top) = n - \mathrm{rank}(M) \le n - \ell - 1$ (and $H_{\mathrm{bad}} = \emptyset$ whenever $n < \ell + 1$). Hence the number of tuples $\mathbf{u} \in \Omega$ with $M^\top u_a = 0$ for all $a$ is $|\ker(M^\top)|^\ell \le 2^{\ell(n - \ell - 1)}$. Since $|H_{\mathrm{bad}}| \le |H| \le 2^{\ell^2}$ (in fact $\le 2^{\ell^2} - 1$ since $0 \notin H_{\mathrm{bad}}$), double counting yields
  $$\sum_{\mathbf{u} \in \Omega} \big|\{M \in H_{\mathrm{bad}} : \forall a,\; M^\top u_a = 0\}\big| \;\le\; 2^{\ell^2} \cdot 2^{\ell(n - \ell - 1)} \;=\; 2^{\ell n - \ell} \;<\; 2^{\ell n} \;=\; |\Omega|,$$
  where strict inequality holds unconditionally for every $\ell \ge 1$ (zero off-by-one ambiguity). By pigeonhole, some $\mathbf{u} \in \Omega$ annihilates no matrix in $H_{\mathrm{bad}}$. $\square$

*(Lean: `stepB_exists_row_cuts_max_rank_le` at [Track8.lean:903](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L903).)*

### Lemma B.2 (One-Sided Linear Correction Over $\mathbb{F}_2$)
*Let $H \le \mathbb{F}_2^{n\times n}$ satisfy $\dim H \le \ell^2$. Then there exist subspaces $U, W \le \mathbb{F}_2^n$ with $\dim U \le 2\ell$, $\dim W \le \ell$, and a linear map $\Gamma : \mathcal{D}_{W^\perp} \to \mathcal{C}_U$ such that*
$$\forall A_0 \in \mathcal{D}_{W^\perp},\; \forall M \in H,\qquad \langle M,\, A_0 + \Gamma(A_0) \rangle = 0.$$

**Proof.**
1. Apply Lemma B.1 to obtain $u_1,\dots,u_\ell \in \mathbb{F}_2^n$ such that $H' := \{M \in H : \forall a,\; M^\top u_a = 0\}$ has maximum rank $r := \max_{M \in H'} \mathrm{rank}(M) \le \ell$. Set $U_1 := \mathrm{span}\{u_1,\dots,u_\ell\}$ ($\dim U_1 \le \ell$).
2. Pick $M_* \in H'$ achieving $\mathrm{rank}(M_*) = r$, and let $W := \mathrm{rowspace}(M_*) = \mathrm{im}(M_*^\top) \le \mathbb{F}_2^n$, so $\dim W = r \le \ell$. Choose $v_1,\dots,v_r \in \mathbb{F}_2^n$ whose images $M_*^\top v_1, \dots, M_*^\top v_r$ form a basis of $W$, and set $U_2 := \mathrm{span}\{v_1,\dots,v_r\}$ ($\dim U_2 \le r \le \ell$). Define the **augmented** correction subspace
   $$U := U_1 + U_2 \le \mathbb{F}_2^n, \qquad \dim U \le \dim U_1 + \dim U_2 \le \ell + r \le 2\ell.$$
3. **Rowspace containment (immune-constraint trap — valid over any field):** Let $N \in H \cap \mathcal{C}_U^\perp$. By (1):
   - Since $U_1 \subseteq U$, $N^\top u_a = 0$ for all $a$, so $N \in H'$ and hence $M_* + N \in H'$, giving $\mathrm{rank}(M_* + N) \le r$.
   - Since $U_2 \subseteq U$, $N^\top v_i = 0$ for all $1 \le i \le r$. Thus $(M_* + N)^\top v_i = M_*^\top v_i + 0 = M_*^\top v_i$ for every $i$.
   - Therefore $W = \mathrm{span}\{M_*^\top v_1,\dots,M_*^\top v_r\} \subseteq \mathrm{im}((M_* + N)^\top)$. Comparing dimensions, $\dim \mathrm{im}((M_* + N)^\top) = \mathrm{rank}(M_* + N) \le r = \dim W$, forcing exact equality $\mathrm{im}((M_* + N)^\top) = W$.
   - Consequently, for every $x$, $N^\top x = (M_* + N)^\top x - M_*^\top x \in W$ (which equals $(M_* + N)^\top x + M_*^\top x$ over $\mathbb{F}_2$), i.e. $\mathrm{rowspace}(N) \subseteq W$.
4. **Duality & linear lift:** For every $A_0 \in \mathcal{D}_{W^\perp}$ and every $N \in H \cap \mathcal{C}_U^\perp$, each row of $A_0$ lies in $W^\perp$ while each row of $N$ lies in $W$, so $\langle N, A_0 \rangle = \sum_{i=1}^n \langle N_{i,\cdot}, (A_0)_{i,\cdot} \rangle = 0$. Hence
   $$\mathcal{D}_{W^\perp} \;\subseteq\; (H \cap \mathcal{C}_U^\perp)^\perp \;=\; H^\perp + (\mathcal{C}_U^\perp)^\perp \;=\; H^\perp + \mathcal{C}_U.$$
   Therefore, for each basis element $E_t$ of $\mathcal{D}_{W^\perp}$, we can write $E_t = A'_t + C_t$ with $A'_t \in H^\perp$ and $C_t \in \mathcal{C}_U$; over $\mathbb{F}_2$, this means $E_t + C_t = A'_t \in H^\perp$. Extending $E_t \mapsto C_t$ linearly defines $\Gamma : \mathcal{D}_{W^\perp} \to \mathcal{C}_U$ with $A_0 + \Gamma(A_0) \in H^\perp$ for all $A_0 \in \mathcal{D}_{W^\perp}$. $\square$

*(Remark: Augmenting $U_1$ by $U_2$ is essential over $\mathbb{F}_2$ — without forcing $N^\top v_i = 0$, two rank-1 matrices like $M_* = e_1 e_1^\top$ and $N = e_1 (e_1 + e_2)^\top$ can have $\mathrm{rank}(M_* + N) = 1$ with $\mathrm{rowspace}(N) \not\subseteq \mathrm{rowspace}(M_*)$. Lean: `stepB_one_sided_correction` at [Track8.lean:1081](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L1081).)*

### Lemma B.3 (Outer Projections and Inner Dual Lists Over $\mathbb{F}_2$)
*Let $k = \max(0, n - 2\ell)$.*
1. *(Outer projection):* If $U \le \mathbb{F}_2^n$ has $\dim U \le 2\ell$, then $\dim U^\perp = n - \dim U \ge \max(0, n - 2\ell) = k$, so choosing $k$ linearly independent vectors in $U^\perp$ as the rows of $P \in \mathbb{F}_2^{k\times n}$ yields a full-row-rank matrix with a right inverse $L \in \mathbb{F}_2^{n\times k}$ satisfying $P L = I_k$ and $P C = 0$ for every $C \in \mathcal{C}_U$.
2. *(Inner dual lists despite $\mathbb{F}_2$ self-orthogonality):* If $W_A, W_B \le \mathbb{F}_2^n$ satisfy $\dim W_A \le \ell$ and $\dim W_B \le \ell$, then there exist $S \in \mathbb{F}_2^{k\times n}$ (rows in $W_A^\perp$) and $T \in \mathbb{F}_2^{n\times k}$ (columns in $W_B^\perp$) such that $S T = I_k$.

**Proof of (2).** Consider the linear map $\psi : W_A^\perp \to (W_B^\perp)^*$ given by $\psi(x)(y) = x^\top y$. Its kernel is $W_A^\perp \cap (W_B^\perp)^\perp = W_A^\perp \cap W_B$, which has dimension $\le \dim W_B \le \ell$. By rank-nullity,
$$\dim \mathrm{im}(\psi) = \dim W_A^\perp - \dim(W_A^\perp \cap W_B) \ge \max(0, (n - \ell) - \ell) = \max(0, n - 2\ell) = k.$$
Choose $s_1, \dots, s_k \in W_A^\perp$ whose images $\psi(s_1), \dots, \psi(s_k) \in (W_B^\perp)^*$ are linearly independent. Then the evaluation map $y \mapsto (s_1^\top y, \dots, s_k^\top y) : W_B^\perp \to \mathbb{F}_2^k$ is surjective, so we may choose preimages $t_1, \dots, t_k \in W_B^\perp$ of the standard basis of $\mathbb{F}_2^k$. Placing $s_1,\dots,s_k$ as rows of $S$ and $t_1,\dots,t_k$ as columns of $T$ gives $S T = I_k$. $\square$

*(Lean: `exists_outer_proj_right_inv` at [Track8.lean:1243](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L1243) and `exists_inner_dual_lists` at [Track8.lean:1297](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L1297).)*

### Proof of Theorem B
Write each homogeneous linear functional as $f_s(A, B) = \langle M_{A,s}, A \rangle + \langle M_{B,s}, B \rangle = \langle M_{A,s}, A \rangle + \langle M_{B,s}^\top, B^\top \rangle$. Set $H_A := \mathrm{span}\{M_{A,s} : 1 \le s \le h\}$ and $H_{B^\top} := \mathrm{span}\{M_{B,s}^\top : 1 \le s \le h\}$; both have dimension $\le h \le \ell^2$.

Apply Lemma B.2 to $H_A$ and $H_{B^\top}$ independently to obtain $(U_A, W_A, \Gamma_A)$ and $(U_B, W_B, \Gamma_B)$ with $\dim U_A, \dim U_B \le 2\ell$ and $\dim W_A, \dim W_B \le \ell$. Apply Lemma B.3(1) to $U_A$ to get $(P, L)$ with $P L = I_k$ and $P \mathcal{C}_{U_A} = 0$, and to $U_B$ to get $(Q^\top, R^\top)$ with $Q^\top R^\top = I_k$ (so $R Q = I_k$) and $Q^\top \mathcal{C}_{U_B} = 0$ (so $\mathcal{C}_{U_B}^\top Q = 0$). Apply Lemma B.3(2) to $(W_A, W_B)$ to get $(S, T)$ with rows of $S$ in $W_A^\perp$, columns of $T$ in $W_B^\perp$, and $S T = I_k$.

For any $X, Y \in \mathbb{F}_2^{k\times k}$, set $A_0(X) := L X S \in \mathcal{D}_{W_A^\perp}$ and $B_0(Y) := T Y R$ (so $B_0(Y)^\top = R^\top Y^\top T^\top \in \mathcal{D}_{W_B^\perp}$), and define the linear embeddings
$$\Phi_A(X) := A_0(X) + \Gamma_A(A_0(X)), \qquad \Phi_B(Y) := B_0(Y) + \big(\Gamma_B(B_0(Y)^\top)\big)^\top.$$
1. **Constraint satisfaction:** For every $s$, $\langle M_{A,s}, \Phi_A(X) \rangle = 0$ and $\langle M_{B,s}, \Phi_B(Y) \rangle = \langle M_{B,s}^\top, B_0(Y)^\top + \Gamma_B(B_0(Y)^\top) \rangle = 0$, so $f_s(\Phi_A(X), \Phi_B(Y)) = 0 + 0 = 0$.
2. **Exact $\mathrm{MM}_k$ recovery (all correction and cross-correction terms vanish):** Since $P\,\Gamma_A(A_0(X)) = 0$ and $\Gamma_B(B_0(Y)^\top)^\top Q = 0$,
   $$P\,\Phi_A(X) = P L X S = X S, \qquad \Phi_B(Y)\,Q = T Y R Q = T Y,$$
   and hence
   $$P \cdot \big(\Phi_A(X)\,\Phi_B(Y)\big) \cdot Q = \big(P\,\Phi_A(X)\big)\big(\Phi_B(Y)\,Q\big) = (X S)(T Y) = X (S T) Y = X Y. \qquad \square$$

*(Lean: `stepB_mm_extraction` at [Track8.lean:1406](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L1406) and `stepB_mm_extraction_ceilSqrt` at [Track8.lean:1575](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L1575).)*

---

## 3. Step A: Purely Linear Symplectic Basis & Two-Cut Cubic Erasure

### Lemma A.1 (Purely Linear Symplectic Normal Form)
*For every quadratic function $u : \mathbb{F}_2^N \to \mathbb{F}_2$ ($\deg u \le 2$), there exist $r \in \mathbb{N}$ with $2r \le N$, a **linear** automorphism $\Phi \in \mathrm{GL}_N(\mathbb{F}_2)$ (no affine shift), a linear functional $\alpha : \mathbb{F}_2^N \to \mathbb{F}_2$, and $c \in \mathbb{F}_2$ such that*
$$u(\Phi y) = A_r(y) + \alpha(y) + c, \qquad A_r(y) := \sum_{i=0}^{r-1} y_{2i} y_{2i+1}.$$

**Proof.** The polar form $\beta_u(x, y) := u(x + y) + u(x) + u(y) + u(0)$ is symmetric, alternating ($\beta_u(x, x) = 0$), and bilinear (since $D_{x,y,z} u \equiv 0$). Standard symplectic Gram-Schmidt yields a linear basis $\Phi$ in which $\beta_u(\Phi y, \Phi z) = \sum_{i=0}^{r-1} (y_{2i} z_{2i+1} + y_{2i+1} z_{2i}) = \beta_{A_r}(y, z)$. Therefore $u(\Phi y) + A_r(y)$ has zero polar form, hence is affine: $\alpha(y) + c$. $\square$

*(Lean: `symplectic_linear_basis` at [Track8.lean:1924](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L1924). Using a purely linear $\Phi$ guarantees that all cuts pulled back via $\Phi^{-1}$ remain strictly homogeneous.)*

### Lemma A.2 (Degree-4 Wedge Classification & Exact Rank-4 Pointwise Identity)
*Let $A = A_r(y) = \sum_{i=0}^{r-1} y_{2i} y_{2i+1}$ on $\mathbb{F}_2^N$ ($2r \le N$), and let $B(y) = \sum_{0 \le s < t < N} b_{s,t} y_s y_t$ be a purely quadratic polynomial such that $\deg(A \cdot B) \le 3$ (equivalently $D_{e_i, e_j, e_k, e_m}(A \cdot B) = 0$ for all distinct $i, j, k, m$).*
1. *If $r \ge 3$, then $B = 0$ or $B = A$.*
2. *If $r = 2$ (so $A = y_0 y_1 + y_2 y_3$), then $b_{s,t} = 0$ whenever $\max(s,t) \ge 4$, and $b_{0,1} = b_{2,3}$. Consequently, there are exactly $2^5 = 32$ such $B$'s, and every one satisfies the **exact pointwise identity** over $\mathbb{F}_2$:*
   $$A(y) \cdot B(y) \;=\; \big(\ell_B(y) + c_B\big) \cdot A(y), \tag{2}$$
   *where*
   $$\ell_B(y) := (b_{02}+b_{03}) y_0 + (b_{12}+b_{13}) y_1 + (b_{02}+b_{12}) y_2 + (b_{03}+b_{13}) y_3, \qquad c_B := b_{01} + b_{02} + b_{03} + b_{12} + b_{13}.$$

**Proof.**
Evaluating $D_{e_i, e_j, e_k, e_m}(A \cdot B) = 0$ on pairwise distinct indices $(i, j, k, m)$ extracts the degree-4 multilinear coefficient of $y_i y_j y_k y_m$ in $A \cdot B$:
- **If $r = 2$:**
  - Taking $\{i,j,k,m\} = \{0,1,s,t\}$ for $4 \le s < t$ yields $b_{s,t} = 0$.
  - Taking $\{0,1,2,s\}$ for $s \ge 4$ yields $b_{2,s} = 0$; symmetrically $\{0,1,3,s\}$, $\{2,3,0,s\}$, $\{2,3,1,s\}$ yield $b_{3,s} = b_{0,s} = b_{1,s} = 0$.
  - Taking $\{0,1,2,3\}$ yields $b_{01} + b_{23} = 0$, i.e. $b_{01} = b_{23}$.
  - With $B = b_{01}(y_0 y_1 + y_2 y_3) + b_{02} y_0 y_2 + b_{03} y_0 y_3 + b_{12} y_1 y_2 + b_{13} y_1 y_3$, direct expansion over $\mathbb{F}_2$ using $y_i^2 = y_i$ gives for the cross term $y_0 y_2$:
    $$(y_0 + y_2 + 1)(y_0 y_1 + y_2 y_3) = (y_0 y_1 + y_0 y_2 y_3) + (y_0 y_1 y_2 + y_2 y_3) + (y_0 y_1 + y_2 y_3) = y_0 y_1 y_2 + y_0 y_2 y_3 = (y_0 y_1 + y_2 y_3)(y_0 y_2).$$
    By exact symmetry of the 4 cross pairs $(0,2), (0,3), (1,2), (1,3)$, each cross term $y_a y_b$ satisfies $A \cdot (y_a y_b) = (y_a + y_b + 1) A$, while $A \cdot A = A = 1 \cdot A$. Summing with coefficients $b_{01}, b_{02}, b_{03}, b_{12}, b_{13}$ proves the exact pointwise identity (2).
- **If $r \ge 3$:**
  - Taking $\{2p, 2p+1, s, t\}$ for any pair $(s,t)$ disjoint from $\{2p, 2p+1\}$:
    - If $s, t$ do not form a symplectic pair $\{2q, 2q+1\}$ ($q < r$), no other pair inside $\{2p, 2p+1, s, t\}$ appears in $A$, so $D = b_{s,t} = 0$.
    - For any distinct $p, q < r$, taking $\{2p, 2p+1, 2q, 2q+1\}$ gives $b_{2p, 2p+1} + b_{2q, 2q+1} = 0$, so all symplectic pairs share a single constant $c = b_{0,1} \in \mathbb{F}_2$.
    - For a cross pair $(s, t)$ where $s \in \{2p, 2p+1\}$ and $t \in \{2q, 2q+1\}$ ($p \neq q$), since $r \ge 3$, pick a third symplectic pair $\{2w, 2w+1\}$ disjoint from $p, q$ and take $\{2w, 2w+1, s, t\}$: the unique pair from $A$ inside this 4-set is $\{2w, 2w+1\}$, forcing $b_{s,t} = 0$.
  - Hence $B = c \cdot A \in \{0, A\}$. $\square$

*(Lean: `sympQuad_wedge_zero_extract` at [Track8.lean:2378](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L2378) and the pointwise rank-4 identity embedded inside `stepA_single_cubic_two_cuts` at [Track8.lean:2613](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L2613).)*

### Lemma A.3 (Core Single-Gate Two-Cut Erasure)
*If $u, v : \mathbb{F}_2^N \to \mathbb{F}_2$ satisfy $\deg u \le 2$, $\deg v \le 2$, and $\deg(u \cdot v) \le 3$, then there exist two homogeneous linear functionals $\lambda_1, \lambda_2 : \mathbb{F}_2^N \to \mathbb{F}_2$ such that $\deg\big((u \cdot v)|_{\ker \lambda_1 \cap \ker \lambda_2}\big) \le 2$.*

**Proof.** Apply Lemma A.1 to write $u(\Phi y) = A_r(y) + \alpha(y) + c_1$, and decompose $v(\Phi y) = B(y) + \beta(y) + c_2$ with $B$ purely quadratic and $\beta$ linear. Since $\deg(u \cdot v) \le 3$ and all terms other than $A_r \cdot B$ have degree $\le 3$, we have $\deg(A_r \cdot B) \le 3$. We choose two homogeneous linear functionals $\mu_1, \mu_2$ in $y$-coordinates (and pull back via $\lambda_i = \mu_i \circ \Phi^{-1}$):
- **Case $r = 0$ ($A_0 = 0$):** Take $\mu_1 = \alpha$, $\mu_2 = 0$. On $\ker \alpha$, $u(\Phi y) = c_1$, so $u(\Phi y) v(\Phi y) = c_1 v(\Phi y)$ has degree $\le 2$ (1 cut suffices).
- **Case $r = 1$ ($A_1 = y_0 y_1$):** Take $\mu_1 = y_0$, $\mu_2 = \alpha$. On $\{y_0 = 0, \alpha(y) = 0\}$, $u(\Phi y) = c_1$, so $u(\Phi y) v(\Phi y) = c_1 v(\Phi y)$ has degree $\le 2$ (2 cuts).
- **Case $r \ge 3$:** By Lemma A.2(1), $B = 0$ or $B = A_r$.
  - If $B = 0$: take $\mu_1 = \beta$, $\mu_2 = 0$. On $\ker \beta$, $v(\Phi y) = c_2$, so $u \cdot v = c_2 u$ has degree $\le 2$ (1 cut).
  - If $B = A_r$: take $\mu_1 = \alpha + \beta$, $\mu_2 = 0$. On $\ker(\alpha + \beta)$, $v(\Phi y) = u(\Phi y) + (c_1 + c_2)$, so over $\mathbb{F}_2$ (using $u^2 = u$), $u(\Phi y) v(\Phi y) = (1 + c_1 + c_2) u(\Phi y)$, which has degree $\le 2$ (1 cut).
- **Case $r = 2$ ($A_2 = y_0 y_1 + y_2 y_3$):** By Lemma A.2(2), $A_2 \cdot B = (\ell_B + c_B) A_2$ pointwise. Take the two homogeneous cuts
  $$\mu_1 := \alpha, \qquad \mu_2 := \beta + \ell_B.$$
  On $\ker \mu_1 \cap \ker \mu_2$, we have $\alpha(y) = 0$ and $\beta(y) = \ell_B(y)$, so:
  $$\begin{aligned}
  u(\Phi y) \cdot v(\Phi y) &= (A_2 + c_1)(B + \ell_B + c_2) \\
  &= (\ell_B + c_B) A_2 + \ell_B A_2 + c_2 A_2 + c_1 B + c_1 \ell_B + c_1 c_2 \\
  &= (c_B + c_2) A_2 + c_1 B + c_1 \ell_B + c_1 c_2,
  \end{aligned}$$
  which has degree $\le 2$ unconditionally for every $(c_1, c_2) \in \mathbb{F}_2^2$. $\square$

*(Lean: `stepA_single_cubic_two_cuts` at [Track8.lean:2613](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L2613).)*

### Proof of Theorem A (and Exact Sharpness Witness)
For any subspace $V \le \mathbb{F}_2^N$, define $t(V) := \dim_{\mathbb{F}_2} \mathrm{span}\{w_i|_V \bmod \mathcal{P}_{\le 2}(V) : 0 \le i < N + m\}$. Initially $t(\mathbb{F}_2^N) = t$. We induct on $t(V)$:
- If $t(V) = 0$, every wire already has degree $\le 2$ on $V$.
- If $t(V) > 0$, pick the **first** wire index $k_0$ with $\deg(w_{k_0}|_V) > 2$. Since input wires are linear, $k_0 = N + g$ is an $\mathrm{AND}$ gate $w_{N+g} = u \cdot v$ whose operands $u, v$ are affine combinations of wires $< k_0$, hence satisfy $\deg(u|_V) \le 2$ and $\deg(v|_V) \le 2$, while $\deg(w_{N+g}|_V) \le \deg(w_{N+g}) \le 3$.
- Transporting $V \cong \mathbb{F}_2^{\dim V}$ and applying Lemma A.3 gives a subspace $V_1 \le V$ with $\dim V - \dim V_1 \le 2$ on which $\deg(w_{k_0}|_{V_1}) \le 2$.
- Since the restriction map $\mathrm{span}\{w_i|_V \bmod \mathcal{P}_{\le 2}(V)\} \to \mathrm{span}\{w_i|_{V_1} \bmod \mathcal{P}_{\le 2}(V_1)\}$ is linear and surjective with **nontrivial kernel** (it sends the nonzero class $[w_{k_0}|_V]$ to $0$), rank-nullity gives $t(V_1) \le t(V) - 1$.
- By induction, $V$ drops to $V_* \le V_1$ of codimension $\le 2 + 2(t(V) - 1) = 2 t(V)$ on which every wire has degree $\le 2$.

**Exactness of the constant $2$ (`Test 8`):** On $\mathbb{F}_2^6$, take $u = x_0 x_1 + x_2 x_3 + x_4$ and $v = x_0 x_2 + x_1 x_3 + x_5$. Using (2), $u \cdot v = x_4 (x_0 x_2 + x_1 x_3) + (x_5 + x_0 + x_1 + x_2 + x_3)(x_0 x_1 + x_2 x_3) + x_4 x_5$ has degree $3$. Every nonzero homogeneous hyperplane $\ker \lambda \le \mathbb{F}_2^6$ still retains a nonzero 3rd discrete derivative of $u \cdot v$ (all $63$ nonzero $\lambda$'s fail — verified by kernel reduction in `stepA_two_cuts_sharp_witness` at [Track8.lean:3427](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L3427)), whereas the two cuts $x_4 = 0$ and $x_5 + x_0 + x_1 + x_2 + x_3 = 0$ reduce $u \cdot v$ to $0$. $\square$

*(Lean: `stepA_deg3_program_erasure` at [Track8.lean:3258](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L3258).)*

---

## 4. Main Theorem: Degree-3 $\mathrm{MM}_n$ Tensor-Rank Lower Bound

To compose Step A and Step B into a clean tensor-rank lower bound, we combine three locally verified ingredients:

1. **Free-XOR linear pullback:** For any linear map $\Psi : \mathbb{F}_2^{N'} \to \mathbb{F}_2^N$ and any $m$-$\mathrm{AND}$ program $P$ on $\mathbb{F}_2^N$, replacing every input-coordinate wire in each gate's affine combinations by the corresponding linear combination of $\mathbb{F}_2^{N'}$ inputs produces an $m$-$\mathrm{AND}$ program $P \circ \Psi$ on $\mathbb{F}_2^{N'}$ with **identical $\mathrm{AND}$ count $m$** whose gate wires satisfy $(P \circ \Psi)_{N'+g}(z) = P_{N+g}(\Psi(z))$ identically (`mcProgram_pullback_wires` at [Track8.lean:4172](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L4172)).
2. **Obuchi 4-fiber proof of the Degree-2 Quadratic Product Step:** If $u, v, u \cdot v : \mathbb{F}_2^N \to \mathbb{F}_2$ all have degree $\le 2$, then the four disjoint level sets (fibers) of $(u, v)$ have indicator functions
   $$f_{11} = u v, \quad f_{10} = u v + u, \quad f_{01} = u v + v, \quad f_{00} = u v + u + v + 1,$$
   all of degree $\le 2$, whose Hamming weights sum to $2^N$. Since every quadratic function of symplectic rank $2r \ge 4$ has Hamming weight $\ge 6 \cdot 2^{N-4} > 2^N / 4$ (`sympQuad_weight_gt_quarter` at [Track8.lean:3634](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L3634)), at least one of the four fibers must have symplectic rank $\le 2$, yielding $c_u, c_v \in \mathbb{F}_2$ and linear functionals $L_1, L_2$ with
   $$\beta_{u v}(x, y) = c_u \beta_u(x, y) + c_v \beta_v(x, y) + \big(L_1(x) L_2(y) + L_2(x) L_1(y)\big)$$
   (`deg2_product_polarForm_step` at [Track8.lean:3799](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L3799)). By induction on $m$, every wire of an $m$-$\mathrm{AND}$ degree-$\le 2$ program has polar form in the span of $m$ rank-$\le 2$ alternating forms, each splitting into $2$ bilinear rank-$1$ cross terms on $(X, Y)$ — giving $R_{\mathbb{F}_2}(\mathrm{MM}_k) \le 2m$ (`deg2_mc_f2mm_ge_half_tensor_rank` at [Track8.lean:4006](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L4006)).
3. **Degree-agnostic Subspace-to-$\mathrm{MM}_k$ Reduction:** Suppose $C$ is *any* $m$-$\mathrm{AND}$ circuit computing $\mathrm{MM}_n$ (of arbitrary global degree) whose wires all restrict to degree $\le 2$ on a linear subspace $V \le \mathbb{F}_2^{2n^2}$ of codimension $\le h$. Write $V = \bigcap_{s=1}^h \ker f_s$. Apply Theorem B with $\ell = \lceil \sqrt{h} \rceil$ and $k = \max(0, n - 2\ell)$ to obtain $(\Phi_A, \Phi_B, P, Q)$. Pulling $C$ back along the linear embedding $(X, Y) \mapsto (\Phi_A(X), \Phi_B(Y))$ (which lands inside $V$) and applying the linear post-processing $Z \mapsto P Z Q$ (free $\mathrm{XOR}$ on outputs) yields an $m$-$\mathrm{AND}$ **degree-$\le 2$** circuit computing $\mathrm{MM}_k$. By Ingredient 2, $R_{\mathbb{F}_2}(\mathrm{MM}_k) \le 2m$ (`mm_circuit_deg2_on_codim_subspace_ceilSqrt` at [Track8.lean:4416](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L4416)).

### Proof of Theorem 1
Apply Theorem A to $C$'s degree-$\le 3$ program to obtain a subspace $V \le \mathbb{F}_2^{2n^2}$ of codimension $\le 2t$ on which every wire has degree $\le 2$. Apply Ingredient 3 with $h = 2t$ to conclude
$$R_{\mathbb{F}_2}\!\big(\mathrm{MM}_{\max(0,\, n - 2\lceil\sqrt{2t}\rceil)}\big) \;\le\; 2m. \qquad \square$$

*(Lean: `track8_deg3_mc_f2mm_ge_half_tensor_rank` at [Track8.lean:4436](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L4436) and transitivity wrapper `track8_deg3_mc_f2mm_of_tensor_rank_lb` at [Track8.lean:4448](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L4448).)*

### Exact Finite-$n$ Cubic-Wire Lower Bound & External Act I Consequence
- **Exact finite-$n$ bound (follows directly from Theorem 1 + `f2MMTensorRank_mono`):** For any integer $1 \le q \le n$, if $2m < R_{\mathbb{F}_2}(\mathrm{MM}_q)$, then rank monotonicity forces $k = n - 2\lceil\sqrt{2t}\rceil < q$, hence $2\lceil\sqrt{2t}\rceil \ge n - q + 1$, so $\lceil\sqrt{2t}\rceil \ge \lfloor (n - q)/2 \rfloor + 1$ and therefore
  $$t \;>\; \frac{1}{2}\left\lfloor \frac{n - q}{2} \right\rfloor^2.$$
  *(Indeed, $2t \le \lfloor (n-q)/2 \rfloor^2 \implies 2\lceil\sqrt{2t}\rceil \le 2\lfloor (n-q)/2 \rfloor \le n - q \implies k \ge q \implies R_{\mathbb{F}_2}(\mathrm{MM}_q) \le R_{\mathbb{F}_2}(\mathrm{MM}_k) \le 2m$, contradiction.)*
- **External Act I ($\omega_{\mathbb{F}_2} = 9/4$) plug-in consequence (external to `Track8.lean`):** Plugging in the external OpenAI Act I bound $R_{\mathbb{F}_2}(\mathrm{MM}_q) \ge q^{9/4}$ (more generally $R_{\mathbb{F}_2}(\mathrm{MM}_q) = \Omega(q^{9/4 - o(1)})$), for any fixed $\varepsilon \in (0, 1)$, every degree-$\le 3$ circuit with $2m < R_{\mathbb{F}_2}(\mathrm{MM}_{\lceil \varepsilon n \rceil})$ satisfies $t > \tfrac{1}{2}\lfloor (n - \lceil \varepsilon n \rceil)/2 \rfloor^2 = \tfrac{1}{8}(1 - \varepsilon)^2 n^2 - O(n)$. Letting $\varepsilon \to 0$ shows that any sequence of arbitrary-depth degree-$\le 3$ multipliers with $m = o(n^{9/4})$ (in particular $m = O(n^2)$) obeys
  $$\liminf_{n \to \infty} \frac{t}{n^2} \;\ge\; \frac{1}{8}.$$

---

## 5. Paul's Guitar-Harmonics Investigation: Unbounded Peeling vs. Exact Sharp Degree-4 Wall

> *"When you play harmonics on a guitar you eventually run out of halvings."* — Paul

Does the Step A + Step B mechanism iterate beyond degree $3$ — peeling higher-degree wires before "running out of string" ($k = n - 2\lceil\sqrt{h}\rceil < 2$)? We establish both the exact positive generalization and the exact boundary where uniform per-direction parity-cut peeling hits a wall.

### 5.1 Stronger Unbounded-Degree Peeling Theorem (Theorem 2)
The subspace-to-$\mathrm{MM}_k$ reduction (Ingredient 3) is completely degree-agnostic, and Step A's quotient-dimension induction generalizes to any level $d \ge 1$:

- **General Single-Level Peeling Lemma (`guitar_harmonics_peel_one_level`, [Track8.lean:4466](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L4466)):** If on $V_0 \le \mathbb{F}_2^N$, every first wire exceeding degree $d$ on any $V \le V_0$ drops to degree $\le d$ in $\le c$ homogeneous cuts, then *all* wires drop simultaneously to degree $\le d$ on a subspace $V_* \le V_0$ of codimension drop $\le c \cdot t_{\ge d+1}(P|_{V_0})$.
- **Semantic affine-stepped condition (`IsAffineSteppedAbove3`, [Track8.lean:4545](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L4545)):** Call a program $P$ *semantically affine-stepped above degree $3$* if every gate wire $w_{N+g}$ whose global degree exceeds $3$ admits *some* factorization $w_{N+g} = u \cdot v$ where $u, v$ are affine combinations of earlier wires $< N + g$ and at least one of $u, v$ is globally affine ($\deg \le 1$). *(Note: this semantic formulation is strictly more general than requiring one of the syntactic gate operands to be affine, while degree-$\le 3$ wires remain completely unrestricted.)*
- **Theorem 2 (`guitar_harmonics_affine_stepped_unbounded_tensor_rank_le`, [Track8.lean:4579](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L4579)):** *For EVERY arbitrary-depth $m$-$\mathrm{AND}$ circuit $C$ computing $\mathrm{MM}_n$ that satisfies `IsAffineSteppedAbove3 C.program` — with **NO global degree bound $d$** and **NO sum over higher degree levels** — setting $t_{\ge 3} := t_{\ge 3}(C.\mathrm{program}) = \dim_{\mathbb{F}_2}\mathrm{span}\{w_i \bmod \mathcal{P}_{\le 2}\}$ gives unconditionally:*
  $$R_{\mathbb{F}_2}\!\big(\mathrm{MM}_{\max(0,\, n - 2\lceil\sqrt{2\,t_{\ge 3}}\rceil)}\big) \;\le\; 2m.$$
  **Proof.** Apply `guitar_harmonics_peel_one_level` directly at $d = 2, c = 2$ starting from $V_0 = \mathbb{F}_2^{2n^2}$. On any current subspace $V$, let $N + g$ be the first wire exceeding degree $2$ on $V$ (so all earlier wires have degree $\le 2$ on $V$):
  - If $\deg(w_{N+g}) \le 3$ globally, then $w_{N+g}|_V$ is the product of two degree-$\le 2$ operands with restricted degree $\le 3$, so Step A (Lemma A.3) drops $w_{N+g}$ to degree $\le 2$ on a sub-subspace $V_1 \le V$ of codimension drop $\le 2$.
  - If $\deg(w_{N+g}) > 3$ globally, then `IsAffineSteppedAbove3` supplies a factorization $w_{N+g} = u \cdot v$ through earlier wires with one operand globally affine (say $\deg u \le 1$) and the other operand having $\deg(v|_V) \le 2$ by minimality. Killing the linear part of $u|_V$ takes $\le 1 \le 2$ cut, reducing $w_{N+g}|_{V_1} = c_0 \cdot v|_{V_1}$ to degree $\le 2$!
  Hence all wires collapse simultaneously to degree $\le 2$ on a subspace $V_2$ of codimension $\le 2 t_{\ge 3}$, and Ingredient 3 yields $R_{\mathbb{F}_2}(\mathrm{MM}_{n - 2\lceil\sqrt{2 t_{\ge 3}}\rceil}) \le 2m$. $\square$

  *(Corollary: for bounded-degree-$d$ circuits, the weaker bound with $h = \sum_{j=4}^d t_{\ge j} + 2 t_{\ge 3}$ follows immediately via `f2MMTensorRank_mono` and `ceilSqrt_mono`; preserved as `guitar_harmonics_affine_stepped_deg_d_tensor_rank_le` at [Track8.lean:4719](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L4719).)*

### 5.2 Exact Sharp Degree-4 Wall (Theorem 3)
Why did degree $3$ enjoy a uniform $2$-cut-per-direction erasure bound? Because $3 = 2 + 1$ has *no* way to multiply two degree-$2$ wires without tripping the degree-overflow constraint $A \wedge B = 0$ in degree $4$. At degree $4$, however, $4 = 2 + 2$ allows **two arbitrary high-rank quadratics to multiply with zero overflow constraint**.

For any $r \ge 1$, define on $\mathbb{F}_2^{4r}$ the two disjoint rank-$2r$ symplectic quadratics and their single degree-$4$ product:
$$A_r(z) := \sum_{i=0}^{r-1} z_{2i} z_{2i+1}, \qquad B_r(z) := \sum_{i=0}^{r-1} z_{2r+2i} z_{2r+2i+1}, \qquad w_r(z) := A_r(z) \cdot B_r(z).$$
Computing $w_r$ takes only $2r + 1$ $\mathrm{AND}$ gates (depth $2$) and has $t_4 = 1$.

**Theorem 3 (Exact Sharp Degree-4 Wall — Linear AND Affine Cuts, Three-Way Exact Realizability).**  
*For every $r \ge 1$:*
1. **Resistance to ALL $< r$ affine cuts (`deg4_wall_affine_subspace_resists_lt_r_cuts`, [Track8.lean:4833](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L4833)):** *For every linear subspace $K \le \mathbb{F}_2^{4r}$ of codimension $4r - \dim K < r$ and every shift $s \in \mathbb{F}_2^{4r}$, the restricted function $x \mapsto w_r(x + s)$ on $K$ STILL has exact algebraic degree $4$ ($\deg(w_r|_{K+s}) = 4 > 3$).*
2. **Exact upper match (`deg4_wall_killed_by_r_cuts`, [Track8.lean:5359](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L5359)):** *Setting $z_{2i} = 0$ for $0 \le i < r$ gives a linear subspace $K \le \mathbb{F}_2^{4r}$ of exact codimension $r$ on which $w_r|_K \equiv 0$. Thus $c^*(w_r) = r$ exactly.*
3. **Exact three-way operand realizability on the SAME $4r$ variables (`deg4_wall_three_operand_types`, [Track8.lean:5393](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L5393)):** *ALL THREE exact nonlinear degree-$4$ $\mathrm{AND}$-gate operand pairs realize the **identical** product $u \cdot v = w_r$ on $\mathbb{F}_2^{4r}$ (with verified exact operand degrees $\deg = 2$ or $\deg = 3$, zero degree-$\ge 5$ leak, and resistance to every affine subspace of codimension $< r$):*
   - *Exact $(2,2)$:* $u = A_r$, $v = B_r$ ($\deg u = \deg v = 2$, $u \cdot v = w_r$).
   - *Exact $(3,2)$:* $u = A_r + z_0 (1 + B_r)$, $v = B_r$ ($\deg u = 3$ via $D_{e_0, e_{2r}, e_{2r+1}} u(0) = 1$, $\deg v = 2$, and $u \cdot v = A_r B_r + z_0(B_r + B_r^2) = w_r$).
   - *Exact $(3,3)$:* $u = A_r + z_0 (A_r + B_r)$, $v = B_r + z_0 (A_r + B_r)$ ($\deg u = \deg v = 3$ via $D_{e_0, e_{2r}, e_{2r+1}} u(0) = D_{e_0, e_{2r}, e_{2r+1}} v(0) = 1$, and $u \cdot v = A_r B_r + (z_0 + z_0^2)(A_r + B_r)^2 = w_r$).

**Proof of (1) (symplectic isotropy + Lemma A.2).**
Let $K \le \mathbb{F}_2^{4r}$ have dimension $d := \dim K > 3r$ (i.e. $4r - d < r$), and suppose for contradiction $\deg\big(w_r|_{K+s}\big) \le 3$.

1. **Symplectic isotropic bounds on $\mathbb{F}_2^{4r}$:** For the standard nondegenerate symplectic form on $\mathbb{F}_2^{2m}$, every isotropic subspace $I$ satisfies $I \subseteq I^{\perp_\omega}$, hence $\dim I \le m$ (`isotropic_finrank_le_half`, [Track8.lean:4812](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean#L4812)). Applying this to $A_r$, $B_r$, and $A_r + B_r$:
   - Any $Z \le \mathbb{F}_2^{4r}$ isotropic for $\beta_{A_r}$ (or for $\beta_{B_r}$) satisfies $\dim Z \le 3r$ (its projection $\pi_L(Z)$ is isotropic in $\mathbb{F}_2^{2r}$, hence $\dim \pi_L(Z) \le r$, while $\ker(\pi_L|_Z) \subseteq \{0\} \times \mathbb{F}_2^{2r}$ has dimension $\le 2r$).
   - Any $Z \le \mathbb{F}_2^{4r}$ isotropic for $\beta_{A_r + B_r}$ (the nondegenerate symplectic form of $A_{2r}$ on $\mathbb{F}_2^{4r}$) satisfies $\dim Z \le 2r$; in particular, any $Z$ isotropic for *both* $\beta_{A_r}$ and $\beta_{B_r}$ satisfies $\dim Z \le 2r$.
2. **Base case $r = 1$:** Here $d > 3 \implies K = \mathbb{F}_2^4$, and $D_{e_0,e_1,e_2,e_3}(w_1(\cdot + s)) = 1 \neq 0$ for every $s \in \mathbb{F}_2^4$, contradiction.
3. **General case $r \ge 2$:** Transport $K \cong \mathbb{F}_2^d$ via a linear isomorphism $\psi : \mathbb{F}_2^d \xrightarrow{\sim} K$ putting $x \mapsto A_r(\psi(x) + s)$ into purely linear symplectic form $A_\rho(y) + \alpha(y) + c_1$ (Lemma A.1), and write $B_r(\psi(y) + s) = B(y) + \beta(y) + c_2$. Since polar forms are shift-invariant ($\beta_{f(\cdot+s)} = \beta_f$), we have $\beta_{A_r}(\psi y_1, \psi y_2) = \beta_{A_\rho}(y_1, y_2)$ and $\beta_{B_r}(\psi y_1, \psi y_2) = \beta_B(y_1, y_2)$, while $\deg(A_\rho \cdot B) \le 3$ triggers Lemma A.2:
   - *Case $\rho = 0$:* $K$ is isotropic for $\beta_{A_r}$, forcing $d \le 3r$, contradiction.
   - *Case $\rho = 1$:* Set $Z := \psi(\{y \in \mathbb{F}_2^d : y_0 = y_1 = 0\}) \le K$, so $\dim Z \ge d - 2$. For every $2 \le i < j < d$, $D_{e_0,e_1,e_i,e_j}(y_0 y_1 B) = b_{i,j} = 0$, so $Z$ is isotropic for *both* $\beta_{A_r}$ and $\beta_{B_r}$. Hence $d - 2 \le \dim Z \le 2r$; combining with $d \ge 3r + 1$ gives $3r - 1 \le 2r \implies r \le 1$, contradicting $r \ge 2$.
   - *Case $\rho = 2$:* Set $Z := \psi(\{y \in \mathbb{F}_2^d : y_0 = y_1 = y_2 = y_3 = 0\}) \le K$, so $\dim Z \ge d - 4$. By Lemma A.2(2), $B$ has zero polar matrix entries outside $\{0, 1, 2, 3\}$, so *every* $z \in Z$ satisfies $\beta_{A_r + B_r}(z, w) = 0$ for *all* $w \in K$, i.e. $Z \subseteq K^{\perp_{\beta_{A_r + B_r}}}$. By nondegeneracy of $\beta_{A_r + B_r}$ on $\mathbb{F}_2^{4r}$, $\dim Z \le 4r - d$. Hence $d - 4 \le 4r - d \implies 2d \le 4r + 4$; combining with $d \ge 3r + 1$ gives $6r + 2 \le 4r + 4 \implies r \le 1$, contradicting $r \ge 2$.
   - *Case $\rho \ge 3$:* By Lemma A.2(1), $B = c_0 A_\rho$ for some $c_0 \in \{0, 1\}$, hence $\beta_{B_r}|_K = c_0 \beta_{A_r}|_K$. If $c_0 = 0$, then $K$ is isotropic for $\beta_{B_r}$ ($d \le 3r$, contradiction); if $c_0 = 1$, then $K$ is isotropic for $\beta_{A_r + B_r}$ ($d \le 2r \le 3r$, contradiction).

Every case ($\rho = 0, 1, 2, \ge 3$) yields an immediate algebraic contradiction. $\square$

*(Related literature: in the degree-drop stability framework of Carlet–Feukoua–Sălăgean (2025, Prop 8 & Thm 9), each direct sum of $r$ disjoint quadratic monomials $A_r$ and $B_r$ individually has stability index $r - 1$ — i.e., minimum degree-dropping codimension $r$ — under affine restrictions; Theorem 3(1) proves the corresponding codimension-$r$ threshold directly for their degree-$4$ product $w_r = A_r \cdot B_r$.)*

**Exact Scope of the Degree-4 Wall:**  
Theorem 3 **definitively rules out any uniform constant number of parity cuts per independent quartic direction** (the degree-4 analogue of Step A's $2$ cuts per cubic direction): setting $r = \lceil n^2 / 4 \rceil$, a single depth-$2$ quartic wire $w_r$ ($2r + 1 = \tfrac{1}{2}n^2 + O(1)$ $\mathrm{AND}$ gates, $t_4 = 1$) requires at least $r \ge n^2/4$ linear or affine cuts to reduce its degree, which exceeds Step B's generic $h$-constraint budget ($2\lceil\sqrt{r}\rceil \ge n$).

However, Theorem 3 does **NOT** rule out all parity-cut or output-sensitive restriction arguments on structured circuits: for example, when $n = 2s$ ($s \ge 2$), if a wall gate $w_r$ depends only on the top $s$ rows of $A$ (using $4r \le 2s^2$ variables of $A$, e.g., $r = \lfloor s^2/2 \rfloor$), setting those $s$ rows of $A$ to zero kills $w_r$ identically while still leaving an intact $\mathrm{MM}_s$ on the bottom $s$ rows of $A$! Thus the wall sharply separates **generic per-direction degree peeling** (which ends at degree $3$ unless gates above degree $3$ are affine-stepped) from **structured / output-sensitive restriction methods** that exploit how high-degree gates couple to the matrix indices.

---

## 6. Computational Audit & Formal Verification Summary

1. **Python Adversarial Audits (all passed with exit code `0`):**
   - [audit_steps_a_and_b.py](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track8_cubic_wires_mm/audit_steps_a_and_b.py):
     - *Step B:* 132 adversarial constraint suites spanning 20 $(n, h)$ parameter pairs from $(3,0)$ to $(8,10)$ — specifically **97 suites testing nontrivial $k \ge 1$** (verifying exact bilinearity on all $k^2 \times k^2$ basis pairs and exact satisfaction of all $h$ constraints across random dense, rank-1 packed, cyclic full-rank, rank $\le \ell$, boundary rank $\ell+1$, dependent duplicates, and self-orthogonal/isotropic $\mathbb{F}_2$ families) and **35 boundary suites with $k = 0$** (returning early as vacuous $0 \times 0$ cases).
     - *Step A:* Exhaustive check over all $2^{15} = 32{,}768$ quadratics $B$ on $6$ variables against rank-4 $A_2$ (exact kernel size $32$, exact pointwise identity (2) verified for all $32$) and rank-6 $A_3$ (exact kernel $\{0, A_3\}$); exhaustive verification of all $32{,}768$ tuples $(B, \alpha, \beta, c_1, c_2)$ on $4$ vars + $6{,}400$ tuples on $6$ vars with external linear terms + $1{,}000$ rank-6 and $1{,}000$ rank-2 trials; zero discrepancies.
   - [guitar_harmonics_deg4.py](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track8_cubic_wires_mm/guitar_harmonics_deg4.py) & [check_deg4_cases32_33.py](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track8_cubic_wires_mm/check_deg4_cases32_33.py):
     - Exhaustively checked $c^*(A_r \cdot B_r) = r$ for $r = 1$ and $r = 2$ ($0/255$ 1-cuts succeed), ran a non-exhaustive sanity probe of $10{,}000$ random 2-cuts at $r = 3$ ($0$ succeeded), mapped $\ker(C \mapsto C \wedge B : \Lambda^3 \to \Lambda^5)$ for ranks $4, 6, 8, 10$, and sanity-checked the $(2,2)$, $(3,2)$, and $(3,3)$ operand constructions. **Universal exactness of $c^*(A_r \cdot B_r) = r$ for ALL $r \ge 1$ (and all three exact operand types on $4r$ variables) is established unconditionally by the Lean 4 proof** (`deg4_wall_affine_subspace_resists_lt_r_cuts`, `deg4_wall_killed_by_r_cuts`, and `deg4_wall_three_operand_types`), not by sampling.
2. **Lean 4 Formal Verification:**
   - [Track8.lean](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean) (`5,667` lines, self-contained importing only Mathlib4 `v4.36.0`) compiles cleanly via `lake env lean RhoFloor/Frontier/Track8.lean` with exit code `0`, ZERO errors, ZERO warnings, ZERO `sorry`, ZERO custom `axiom`, ZERO `native_decide`.
   - All **26** headline theorems audited via `#print axioms` depend strictly on `[propext, Classical.choice, Quot.sound]` (recorded verbatim in [TRACK8_LEAN_STATUS.md](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/TRACK8_LEAN_STATUS.md)).
