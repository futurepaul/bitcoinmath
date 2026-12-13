# Tightened $4n - 8d$ Full-$B_2$ Circuit Lower Bounds, Computable Explicit $4N - O(N^{4/5})$ Affine Dispersers, and Exact Universal Beyond-$4n$ Farkas Barriers

This document provides a self-contained mathematical exposition of the theorems mechanized in the standalone Lean 4 package `b2-4n-floor`, together with explicit provenance attribution, a Theorem-to-Lean Concordance table, and full bibliographic references.

---

## 1. Main Results, Provenance, and Scope

Let $B_2$ denote the full 16-gate binary Boolean basis (every binary operation $\mathrm{Bool} \times \mathrm{Bool} \to \mathrm{Bool}$ has unit cost $1$). A Boolean function $f : \{0,1\}^n \to \{0,1\}$ is a **$d$-dimensional affine disperser** (`IsAffineDisperser f d`) if $f$ is non-constant on every affine subspace $x_0 + W \subseteq \mathbb{F}_2^n$ with $\dim_{\mathbb{F}_2} W \ge d$.

### Main Theorems Mechanized in `Challenge.lean` and `Solution.lean`

**Theorem 1 (Demenkov–Kulikov $3n - 4d$ [DK11]).** *For every $d$-dimensional affine disperser $f : \{0,1\}^n \to \{0,1\}$ and every full-$B_2$ circuit $C$ computing $f$,*
$$3n \;\le\; |C| + 4d, \qquad \text{i.e.,} \qquad |C| \;\ge\; 3n - 4d.$$
*(Active for all $d < \frac{3}{4}n$, including explicit Inner Product $\mathrm{IP}_k$ at $d = k + 1 = \frac{n}{2} + 1$, giving $|C| \ge 2k - 4$.)*

**Theorem 2 (Tightened LP-Optimal $4n - 8d$ & Mishra–Santhanam $4n - 10d$ [MS26]).** *For every $d$-dimensional affine disperser $f : \{0,1\}^n \to \{0,1\}$ and every full-$B_2$ circuit $C$ computing $f$,*
$$4n \;\le\; |C| + 8d \qquad (\text{hence } 4n \;\le\; |C| + 10d).$$
*Moreover, within the pairing-promise potential framework, the penalty coefficient $8$ on $d$ is LP-optimal (Theorem 6 below).*

**Theorem 3 (Probabilistic $4n - O(\log n)$ Existence).** *For every $n \ge 1$, letting $d(n) = \lfloor\log_2 n\rfloor + \lfloor\log_2(\lfloor\log_2 n\rfloor + 2)\rfloor + 3$, there exists a $d(n)$-dimensional affine disperser $f : \{0,1\}^n \to \{0,1\}$ whose every full-$B_2$ circuit satisfies*
$$4n \;\le\; |C| + 8\,d(n) \;=\; |C| + O(\log n).$$

**Theorem 4 (Walsh–Hadamard Parseval Barrier).** *For every Boolean function $f : \{0,1\}^n \to \{0,1\}$, the integer Walsh–Hadamard transform $W_f(\alpha) = \sum_{x \in \{0,1\}^n} (-1)^{f(x) + \alpha \cdot x}$ satisfies Parseval's identity $\sum_{\alpha \in \mathbb{F}_2^n} W_f(\alpha)^2 = 4^n$; consequently,*
$$\exists\,\alpha \in \mathbb{F}_2^n,\qquad W_f(\alpha)^2 \;\ge\; 2^n \quad \bigl(\max_\alpha |W_f(\alpha)| \ge 2^{n/2}\bigr).$$
*Paired with the Fourier affine-disperser criterion (`isAffineDisperser_of_walshBound`: $\forall \alpha,\, |W_f(\alpha)| < 2^d \implies \mathrm{IsAffineDisperser}(f, d)$), this specific certificate $\max_\alpha |W_f(\alpha)| < 2^d$ can never certify integer $d < \lfloor n/2 \rfloor + 1$ and therefore cannot unlock positive $4n - 8d$ bounds (which require $d < n/2$).*

**Theorem 5 (Computable Bit-Vector BSK Variant Achieving $4N - 2^{15}N^{4/5}$ [BSK12]).** *For every prime $n$, integers $1 \le t \le r \le n$, and every bit-vector $p_{\mathrm{low}} : \mathrm{Fin}\;n \to \mathrm{Bool}$ such that $p(X) = X^n + \sum_{j=0}^{n-1} (p_{\mathrm{low}})_j X^j \in \mathbb{F}_2[X]$ is irreducible, the computable bit-vector evaluator `bskFnBits pLow r t` (a reversed-block, shifted-exponent variant of Ben-Sasson–Kopparty using exponents $2^r - 1, \dots, 3, 1$ in place of $3, 7, \dots, 2^{r+1} - 1$) on $N = r \cdot n$ bits is a $D_{\mathrm{tight}}(n, r, t)$-dimensional affine disperser, and every full-$B_2$ circuit $C$ computing it satisfies*
$$4N \;\le\; |C| + 8\,D_{\mathrm{tight}}(n, r, t),$$
*where*
$$D_{\mathrm{tight}}(n, r, t) \;=\; \max\!\left((t - 1)n + \left\lfloor\frac{(r - t + 1)(r + t - 2)}{2}\right\rfloor,\;\; \frac{r(r + 1)}{2} + (n - 2) + (r - t)\left\lfloor\frac{n - 2}{t}\right\rfloor\right) + 1.$$
*Furthermore:*
1. *For every $n \ge 1$, an irreducible modulus $p_{\mathrm{low}}$ exists (`exists_irred_monicPolyOfBits`).*
2. *Concrete milestones (valid for every admissible irreducible modulus `pLow`): at $(n, r, t) = (1801, 90, 10)$ ($N = 162{,}090$), $|C| \ge 486{,}640 > 3N$; at $(22027, 306, 18)$ ($N = 6{,}740{,}262$), $|C| \ge 23{,}591{,}280 > 3.5N$ (alongside $> 2N$ at $N = 3{,}980$ and $> 3.125N$ at $N = 329{,}890$).*
3. *Explicit $O(N^{4/5})$ deficit & $(4 - 1/K)N$ family: for every $N \ge 2^{50}$, there exist prime $n$, parameters $r, t \in \mathbb{N}$ ($r n \le N$; the proof witnesses $1 \le t \le r \le n$, though those inequalities are not exported as conjuncts in the theorem statement), and irreducible $p_{\mathrm{low}}$ such that padded `bskFnBits` satisfies $4N \le |C| + 2^{15} \cdot 2^{4\lfloor\log_2 N / 5\rfloor}$ with $(2^{4\lfloor\log_2 N / 5\rfloor})^5 \le N^4$ (`explicit_computable_bskBits_4n_sub_n45`), and consequently $(4K - 1)N \le K\,|C|$ for every $K \ge 1$ and $N \ge N_0(K)$ (`explicit_computable_bskBits_asymptotic_4n_sub_4_5`). (We do not formalize a uniform polynomial-time selector for $(n, p_{\mathrm{low}})$ or a formal Turing-machine running-time proof in Lean.)*

**Theorem 6 (Exact Rational Farkas Optima for the Pairing, Tuple, and Extended Local-Potential Transition Systems).**
1. *Universal $c$-invariance:* For every rational parameter $c \in \mathbb{Q}$ (including affine dispersers at $c = 1$, rational brackets $[0.415, 0.416]$ around the irrational quadratic-variety cost $\log_2(4/3) \approx 0.4150375$, and even $c = 0$), every feasible solution to the rational inequality system `UniversalPairPotential c γ α β` satisfies $\gamma \le 4$; at $\gamma = 4$, $\alpha \ge 4$ and $\Gamma = \gamma + \alpha \ge 8$; and the closed-form primal $(\gamma, \alpha, \beta) = (4, 4, 10 - 8c)$ is feasible for all $c \in \mathbb{Q}$.
2. *Pure-`AND`-chain vs. full-$B_2$ tuple-LP dichotomy:* For the formalized rational transition systems `PureANDChainTripletPotential` and `PureANDChainQuadPotential`, the exact LP optima are $(\gamma, \alpha, \beta_3) = (5, 5, 8)$ ($\Gamma = 10$, `triplet_pure_and_chain_5n_tight`) and $(\gamma, \alpha, \beta_4) = (6, 6, 16)$ ($\Gamma = 12$, `quad_pure_and_chain_6n_tight`). Connecting these pure-`AND` tuple LPs to a separate pure-`AND` circuit gate-elimination induction is not formalized in this package. By contrast, adjoining `XOR`-child Case 4 in `FullB2HybridPairTripletPotential` locks the hybrid pair+triplet LP back at $\gamma \le 4$ (`full_b2_hybrid_triplet_barrier_4n`).
3. *Extended local-potential LP double-lock:* In `ExtendedLocalPotential` (split gate weights $w_A, w_X \le 1$, degree-1 input bonus $\delta \le \alpha$, and simultaneous pair+triplet credits $\beta_2, \beta_3$), two independent Farkas duals (`XOR`-gadget dual and asymmetric `AND`-gadget dual) prove $\gamma \le 4$.

### Challenge Provenance & Separation of Contributions

* **Prior literature formalized here:** Demenkov–Kulikov [DK11] ($3n - 4d$), Mishra–Santhanam [MS26] ($4n - 10d$ undirected fair semi-circuit & pairing-promise paradigm; their Theorem 4.1 gives $4n - 10d$ and the counterexample algorithm, while Theorem 1.1 obtains an explicit $4n - O(\log n)$ bound in $\mathsf{P}$ via Xin Li's affine disperser, whereas our separate $4n - O(\log n)$ theorem `exists_func_b2_size_ge_4n_sub_log` uses probabilistic existence), a reversed-block shifted-exponent variant of Ben-Sasson–Kopparty [BSK12] (proved directly via linear Cauchy–Davenport, Moore determinants, and discrete derivatives), plus standard probabilistic counting, Parseval's identity, and $\mathrm{IP}_k$.
* **Tightenings proved here:**
  1. Improving Mishra–Santhanam's $4n - 10d$ penalty by $+2d$ to the LP-optimal **$4n - 8d$** via the potential $W = s + 2q + 4I$ ($\Gamma = 8$) and the inductive **Constant-Wire Collision Lemma** (`simplifyAcyc_collision`) in Case 5 ($k = 1$: $\Delta s \le -3$; $k = 2$: $\Delta s \le -4$).
  2. Tightening the quadratic term in the Ben-Sasson–Kopparty dimension estimate by a factor of $2$ (`bskDimTight` using exact triangular weight sums $\sum_{i=0}^{r-1} (r - i) = r(r+1)/2$).
* **New theorems proved and mechanized here:**
  1. The executable `Vector Bool n` bit-vector evaluator `bskFnBits` with full semantic equivalence to `AdjoinRoot (monicPolyOfBits pLow)`, prime-degree Rabin irreducibility certification (`irreducible_of_prime_deg_rabin`, kernel-certified witnesses $X^5 + X^2 + 1$ and $X^7 + X + 1$), concrete milestones ($> 2N, > 3N, > 3.125N, > 3.5N$), explicit $4N - 2^{15}N^{4/5}$ deficit (`explicit_computable_bskBits_4n_sub_n45`), and $(4 - 1/K)N$ bounds directly on `bskFnBits`.
  2. The exact rational Farkas LP duality theorems for `UniversalPairPotential`, `PureANDChainTripletPotential`, `PureANDChainQuadPotential`, `FullB2HybridPairTripletPotential`, and `ExtendedLocalPotential`.
* **Scope disclosure on uniformity:** While `bskFnBits pLow r t` is executable (zero `noncomputable`, zero `Classical.choose`) given $(n, r, t, p_{\mathrm{low}})$, neither a uniform polynomial-time algorithm for finding $(n, p_{\mathrm{low}})$ nor a formal running-time bound is formalized in Lean: with $q = \lfloor \log_2 N / 5 \rfloor$, `explicit_computable_bskBits_4n_sub_n45` and `explicit_computable_bskBits_asymptotic_4n_sub_4_5` prove existence of prime $n \in (2^{3q}, 2^{3q+1}]$ and irreducible $p_{\mathrm{low}}$ via Bertrand's postulate and cyclic unit generators of $\mathbb{F}_{2^n}^\times$.

---

## 2. Undirected Fair Semi-Circuits and the Constant-Wire Collision Lemma

Following [MS26], rather than rewriting a circuit DAG in place under quadratic substitutions, we represent intermediate gate-elimination states by an **undirected fair semi-circuit** `S : FairState n` (`B2FourNFloor/FairState.lean`):

* **Parameters and auxiliary linear wires:** Disjoint finite sets `S.params`, `S.auxs : Finset ℕ`.
* **Invertible weight-$\le 3$ affine system:** `S.eqs : List AffEq`, with $|S.\mathrm{eqs}| = |S.\mathrm{auxs}|$, uniquely determining every auxiliary wire as an affine $\mathbb{F}_2$-function of `S.params` (`affMatLin_bijective`, `solAuxVal_affine`).
* **Disjoint polarized pairing promise:** `S.pairs : List PairEntry` of length $q$, where each entry $(p, r, a, b)$ imposes the quadratic constraint $(u_p + a)(u_r + b) = 0$ on distinct parameters $p \ne r$ across pairwise-disjoint pairs (`PairsValid`).
* **Acyclic $B_2$ suffix:** `S.acyc : List AcycGate` reading from `S.params ∪ S.auxs` and computing output wire `S.outWire` (up to polarity `S.outNeg`).
* **Affine embedding:** `S.phiMap : (ℕ → ZMod 2) → (Fin n → ZMod 2)` depends only on coordinates in `S.params` (ignoring all other indices of `ℕ → ZMod 2`) and is injective on parameter assignments, with active dimension $a(S) = |S.\mathrm{params}| - q$.

**Affine Subspace Extraction:** Pinning $u_p = a$ in every pair $(p, r, a, b) \in S.\mathrm{pairs}$ leaves $u_r$ unconstrained and satisfies all $q$ pairing promises simultaneously, carving out an affine subspace of $\mathbb{F}_2^n$ of dimension exactly $a(S) = |S.\mathrm{params}| - q$. Consequently, for any state `S` computing a $d$-dimensional affine disperser `f`, whenever $a(S) \ge d$, `S.outWire` cannot be constant (`const_output_contradiction`), and whenever $a(S) > d$, `S.outWire` cannot be a constant, a wire in `S.params ∪ S.auxs`, or a single gate in `S.acyc` whose wire inputs lie in `S.params ∪ S.auxs` (`simple_output_contradiction`, `IsSimpleOutput`).

**Lemma 2.1 (Constant-Wire Collision Lemma, `simplifyAcyc_collision`, `CircuitCore.lean`).** *Suppose `gs` is a topologically valid acyclic suffix with fresh gate IDs and no dead non-output gates, and `simplifyAcyc` evaluates `gs` under a symbolic environment `env` that marks no future gate ID of `gs` as constant (`hfresh : ∀ g' ∈ gs, (env g'.id).isConst = false`) and maps $k$ distinct wires read by `gs` to constants (`activeConstSources env gs`). Then either `simplifyAcyc` collapses the output wire `outId` to a constant, or at least $k$ gates are deleted from `gs`.*

*Proof mechanism.* By induction on `gs`: each gate reading a constant wire is deleted. If two distinct constant wires collide at the *same* gate $g'$, then $g'$ has both inputs constant, so $g'$ itself becomes a **new constant wire** entering the pool to compensate for the collision. Because `gs` has no dead non-output gates, either $g'$ is later consumed (restoring the gate-deletion count to $k$) or $g'$ is `outId` (collapsing `outId` to a constant). $\square$

---

## 3. Gate Elimination: Demenkov–Kulikov $3n - 4d$ and Tightened $4n - 8d$

Let $s(S) = |S.\mathrm{eqs}| + |S.\mathrm{acyc}|$ be the total gate count, $q(S) = |S.\mathrm{pairs}|$, and $I(S) = |S.\mathrm{unpairedUsed}|$ be the number of active unpaired parameters actually read by `S.eqs`, `S.acyc`, or `S.outWire`.

### 3.1 Demenkov–Kulikov $3n - 4d$ (`DemenkovKulikov.lean`)
With $S.\mathrm{pairs} = []$ ($q = 0$), set $W_{\mathrm{DK}}(S) = s + I$, inducting lexicographically on $(|S.\mathrm{params}| + s(S),\, |S.\mathrm{acyc}|)$. Every normalized state with $a(S) > d$ has a topmost `AND`-type gate $g(u, v)$ whose wire IDs are distinct. Invoking `promoteHeadInputs` yields two cases:
* **Semantic collapse (unchanged dimension):** If the affine linear parts of $u$ and $v$ have $\mathbb{F}_2$-rank $< 2$ (covering constant, identical, or complementary affine functions—e.g. $a = x + z$ and $b = 1 + x + z$, whose `AND` is constant), `promoteHeadInputs` collapses them and strictly decreases `|S.params| + s(S)` (or `|S.acyc|` at equal measure) with $\Delta a = 0$ and $\Delta W_{\mathrm{DK}} \le 0$.
* **Simultaneous parameter promotion:** Otherwise both $u, v$ are promoted to distinct parameters via affine-row exchange (`AR`), and setting a controlling input to its killing constant gives:
  * If $u$ or $v$ appears in `eqs` (`DK1a`) or has another read in `acyc` (`DK1b`, via `simplifyAcyc_collision`): $\Delta a = -1$, $\Delta s \le -3$, $\Delta I \le -1$, so $\Delta W_{\mathrm{DK}} \le -4$.
  * If both $u, v$ have unique read at $g$ (`DK2`): $\Delta a = -1$, $\Delta s \le -2$, $\Delta I \le -2$, so $\Delta W_{\mathrm{DK}} \le -4$.

Since $W_{\mathrm{DK}}(S_0) \le |C| + n$ and $a(S_0) = n$, lexicographic induction yields $4(n - d) \le |C| + n$, i.e., $3n \le |C| + 4d$.

### 3.2 Tightened LP-Optimal $4n - 8d$ (`FourNMinus8d.lean`)
Define the tightened potential
$$W(S) \;=\; s + 2q + 4I, \qquad \text{maintaining } 8\bigl(a(S) - d\bigr) \le W(S)$$
(tightening Mishra–Santhanam's $s + 4q + 6I$ with step target $10$ down to step target $8$), inducting lexicographically on $(|S.\mathrm{params}| + s(S),\, |S.\mathrm{acyc}|)$. Every transition satisfies $\Delta W \le 8\,\Delta a$:

| Case | Structural Trigger & Action | $\Delta a$ | $\Delta s$ | $\Delta q$ | $\Delta I$ | $\Delta W$ | Target $8\Delta a$ | Slack |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| Normalization (`D1/D2a/D3/MoveAff`) | Degenerate/dead gate, trivial eq, or linear head gate | $0$ | $\le 0$ | $0$ | $\le 0$ | $\le 0$ | $0$ | $\ge 0$ |
| `Case 1a` | Unused paired partner $r$ (fix $p = a$ to release $r$ and remove pair) | $0$ | $\le 0$ | $-1$ | $\le 0$ | $\le -2$ | $0$ | $\ge 2$ |
| `Case 1b` | Paired parameter $p$ with $\deg(p) \ge 2$ (`SubstConst` $p=a$, release $r$, plus optional `D3` cleanup) | $0$ | $\le -2$ | $-1$ | $\le +1$ | $\le 0$ | $0$ | $\ge 0$ |
| `Case 2a` | Both partners $(p, r)$ appear in the same `eq` with unique reads (`applyPFXor` + `D3`) | $0$ | $\le -1$ | $-1$ | $\le 0$ | $\le -3$ | $0$ | $\ge 3$ |
| `Case 2b` | Both partners $(p, r)$ feed the same `acyc` gate with unique reads (`b2Op_pair_collapse`) | $0$ | $\le -1$ | $-1$ | $\le 0$ | $\le -3$ | $0$ | $\ge 3$ |
| `Case 3` | Paired parameter $r$ occurs in an `eq` (fix $p = a$ to release $r$, optional `applyD3`, then `applyD4`) | $0$ | $\le -2$ | $-1$ | $\le +1$ | $\le 0$ | $0$ | $\ge 0$ |
| Head semantic collapse | `promoteHeadInputs` detects head inputs whose affine linear parts have rank $< 2$ (constant, equal, or complementary; collapse & recurse) | $0$ | $\le 0$ | $0$ | $\le 0$ | $\le 0$ | $0$ | $\ge 0$ |
| `Case 4` | Top `AND` gate $g(u, v)$ with both $u, v$ promoted to unpaired parameters (`PC` pair + kill $g$ & child) | $-1$ | $\le -2$ | $+1$ | $\le -2$ | $\le -8$ | $-8$ | $\ge 0$ |
| `Case 5 (k=1)` | Top `AND` gate $g(u, v)$ with 1 promoted paired input (`SubstConstSet` + Collision) | $-1$ | $\le -3$ | $-1$ | $\le -1$ | $\le -9$ | $-8$ | $\ge 1$ |
| `Case 5 (k=2)` | Top `AND` gate $g(u, v)$ with 2 promoted paired inputs (`SubstConstSet` + Collision) | $-1$ | $\le -4$ | $-2$ | $\le 0$ | $\le -8$ | $-8$ | $\ge 0$ |

Summing from $S_0$ ($a_0 = n$, $q_0 = 0$, $I_0 \le n$, $W(S_0) \le |C| + 4n$) to termination $a \le d$ ($W \ge 0$) gives
$$8(n - d) \;\le\; W(S_0) \;\le\; |C| + 4n \;\implies\; \mathbf{4n \;\le\; |C| + 8d}. \qquad \square$$

---

## 4. Existence, Walsh–Hadamard Parseval Barrier, and Explicit $\mathrm{IP}_k$

All three results are mechanized in `B2FourNFloor/ExistenceAndWalsh.lean`:
1. **Probabilistic existence (`exists_affineDisperser_of_budget`, `exists_func_b2_size_ge_4n_sub_log`):** Each $d$-dimensional affine subspace is spanned by an offset $x_0$ and $d$ linearly independent vectors (so the total number of such subspaces is upper-bounded by the $2^{n(d+1)}$ choices of all offset/vector tuples), and at most $2 \cdot 2^{2^n - 2^d}$ Boolean functions are constant on a fixed subspace of size $2^d$. Whenever $n(d+1) + 1 < 2^d$—which holds for $d = \mathtt{logDisperserDim}\;n$ for every $n \ge 1$—the union bound leaves a $d$-dimensional affine disperser, yielding $4n \le |C| + 8\,\mathtt{logDisperserDim}\;n$.
2. **Parseval barrier (`walsh_parseval`, `walsh_parseval_barrier`, `isAffineDisperser_of_walshBound`):** Orthogonality of characters over $\mathbb{F}_2^n$ yields $\sum_\alpha W_f(\alpha)^2 = 4^n$, forcing some $\alpha$ with $W_f(\alpha)^2 \ge 2^n$. While $\max_\alpha |W_f(\alpha)| < 2^d$ certifies `IsAffineDisperser f d`, Parseval forces $d \ge \lfloor n/2 \rfloor + 1$ (ruling out every integer $d < \lfloor n/2 \rfloor + 1$, and in particular every $d < n/2$ needed for positive $4n - 8d$ bounds; for odd $n = 2k + 1$, $d = k + 1$ is not ruled out by Parseval alone).
3. **Explicit Inner Product (`innerProd_isAffineDisperser`, `innerProd_b2_size_ge`):** Polarization of $\mathrm{IP}_k(x, y) = \sum_{i=1}^k x_i y_i \pmod 2$ shows that any subspace $V$ on which $\mathrm{IP}_k$ is constant is totally isotropic for the symplectic swap $J$, forcing $\dim V \le k$. Thus $\mathrm{IP}_k$ is a $(k + 1)$-dimensional affine disperser, and Theorem 1 gives $2k \le |C| + 4$.

---

## 5. Computable Bit-Vector Ben-Sasson–Kopparty Affine Disperser Variant

For prime $n$, integers $1 \le t \le r \le n$, and $N = r \cdot n$, assign strictly decreasing weights $w(i) = r - i$ ($i \in \{0, \dots, r-1\}$), identify $\{0,1\}^{r \cdot n} \cong K^r$ where $K = \mathbb{F}_2[X]/(p(X)) \cong \mathbb{F}_{2^n}$, and define
$$f_{n,r,t}(x_0, \dots, x_{r-1}) \;=\; \pi\!\left(\mathrm{Sym}_t^r\!\left(x_0^{2^r - 1},\; x_1^{2^{r-1} - 1},\; \dots,\; x_{r-1}^{2^1 - 1}\right)\right),$$
where $\pi : K \to \mathbb{F}_2$ extracts the constant-term coordinate (bit 0).

### Four-Pillar Self-Contained Algebraic Proof (`FiniteFieldAlgebra.lean` & `ExplicitBSK.lean`)
1. **Linear Cauchy–Davenport (`linear_cauchy_davenport`, `subspaceProd_eq_top_of_sum_ge`):** For prime $[K : \mathbb{F}_2] = n$ and nonzero $\mathbb{F}_2$-subspaces $A, B \le K$, letting $A \cdot B = \mathtt{subspaceMul}\;A\;B$ denote the $\mathbb{F}_2$-**linear span** of pairwise products $\{a b : a \in A, b \in B\}$ (with `subspaceProd` iterating `subspaceMul` across an indexed family of subspaces), the Dyson $e$-transform with $e = b_0 a_0^{-1}$ chosen from nonzero $a_0 \in A$, $b_0 \in B$ with $e A \not\subseteq B$ (giving $A' = A \cap e^{-1} B$ with $0 < \dim A' < \dim A$ and $B' = B + e A$) and the prime-degree subfield tower law (the stabilizer subfield of any nonzero proper subspace $0 \ne B \ne K$ is $\mathbb{F}_2$) prove $\dim(A \cdot B) \ge \min(n, \dim A + \dim B - 1)$. Iterating across $t$ **nonzero** subspaces $Z_1, \dots, Z_t$ yields $\prod_{k=1}^t Z_k = K$ whenever $\sum_{k=1}^t (\dim Z_k - 1) + 1 \ge n$.
2. **Characteristic-2 Moore Determinant Kernel (`mooreDet_ne_zero_and_ker`, `exists_moore_image_subspace`):** Given $w_k - 1$ **linearly independent** prefix vectors $u_0, \dots, u_{w_k - 2}$ chosen inside $Y_k \le K$ (where $d_k = \dim Y_k \ge w_k$), expanding $\det_{\mathrm{Moore}}(u_0, \dots, u_{w_k - 2}, z)$ along the last row gives an $\mathbb{F}_2$-linearized polynomial of degree $2^{w_k - 1}$ with leading coefficient $\det_{\mathrm{Moore}}(u) \ne 0$ and exact root space $\mathrm{span}_{\mathbb{F}_2}(u)$. Thus the image $Z_k = \{ \det_{\mathrm{Moore}}(u_k, z) : z \in Y_k \}$ has dimension exactly $d_k - w_k + 1$.
3. **Monotone Tail-Dominance & Exact $W$-Fold Discrete Derivative (`monotone_tail_dominance`, `bskSymDP_eq_bskSym`, `wfold_deriv_bskSym`):** On any lower-triangular decomposition (`subspace_lower_triangular`) of a subspace $V \le K^r$, taking the $W$-fold discrete derivative along $w(k)$ independent directions $v_k$ in each block $k \in S$ ($|S| = t$, $W = \sum_{k \in S} w(k)$) annihilates every $t$-subset $I \ne S$ by strictly decreasing weight dominance and reduces the unique surviving $I = S$ term to $\prod_{k \in S} \det_{\mathrm{Moore}}(v_k)$.
4. **Tightened Dimension Pigeonhole & Computable Semantic Equivalence (`exists_good_subset_of_bskDimTight`, `bskFnBits_isAffineDisperser`):** Using $\sum_{i=0}^{r-1} w(i) = r(r+1)/2$, any subspace of dimension $\ge D_{\mathrm{tight}}(n, r, t)$ yields a $t$-subset $S$ with $d_k \ge w(k)$ and $\sum_{k \in S}(d_k - w(k)) + 1 \ge n$. Constancy of the projected Boolean function $f = \pi \circ \mathrm{bskSym}$ on $x_0 + V$ forces its projected $W$-fold discrete derivative (namely $\pi$ applied to the field-valued $W$-fold derivative) to vanish identically in characteristic $2$, forcing $\pi$ to vanish on $\prod_{k \in S} Z_k = K$ and contradicting $\pi \ne 0$. Finally, `bskFnBits` implements the DP directly on strict `Array`-backed `Vector Bool n` polynomials modulo $X^n + p_{\mathrm{low}}$ ($O(r \cdot t)$ field operations in the DP on precomputed Frobenius powers, separate from $O(r^2)$ field operations for bit-evaluator powering; no machine runtime or uniform parameter selector is formalized) and is proved pointwise identical to `bskFn` over `AdjoinRoot (monicPolyOfBits pLow)`.

### Prime-Degree Rabin Irreducibility Criterion & Asymptotic $4N - 2^{15}N^{4/5}$ Bound
`irreducible_of_prime_deg_rabin` proves that a monic degree-$n$ polynomial $p \in \mathbb{F}_2[X]$ ($n$ prime) is irreducible whenever $p(0) \ne 0$, $p(1) \ne 0$, and $p \mid X^{2^n} + X$, certified inside the Lean kernel for $X^5 + X^2 + 1$ (`irreducible_pLow5`) and $X^7 + X + 1$ (`irreducible_pLow7`). Combining `exists_irred_monicPolyOfBits`, Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`) at scale $m = 2^{3q}$ (with $q = \lfloor \log_2 N / 5 \rfloor$), $r = \lfloor N/n \rfloor$, $t = \lfloor \sqrt{r} \rfloor$, and padding (`isAffineDisperser_pad`) proves `explicit_computable_bskBits_asymptotic_4n_sub_4_5`: for every $K \ge 1$ and all sufficiently large $N$, padded computable `bskFnBits` requires at least $(4 - 1/K)N$ full-$B_2$ gates.

---

## 6. Exact Universal $c$-Invariant Beyond-$4n$ Farkas Barrier

All LP duality theorems are proved over exact $\mathbb{Q}$ in `B2FourNFloor/FarkasBarrier.lean`, extending Mishra–Santhanam Remark 4.3's observation that their potential caps at slope $4$ to the $c$-invariant pairing, tuple, and extended local-potential rational transition systems:

1. **Universal $c$-invariance (`universal_pair_farkas_le_4`, `universal_pair_farkas_alpha_ge_4`, `universal_pair_primal_optimal`):** Consider the rational inequality system `UniversalPairPotential c γ α β` parametrized by $c \in \mathbb{Q}$ (modeling $c = 1$ for affine dispersers, rational brackets $c \in [0.415, 0.416]$ around the irrational quadratic-variety cost $\log_2(4/3) \approx 0.4150375$, and $c = 0$ for a zero-cost pairing oracle):
   * `Case 1b`: $(1 - c)\gamma + (2 - c)\alpha - \beta \le 2$,
   * `Case 4`: $c\gamma - (2 - c)\alpha + \beta \le 2$,
   * `Case 5 (k=2)`: $(3 - 2c)\gamma + (3 - 2c)\alpha - 2\beta \le 4$.

   Adding `1 · Case1b + 1 · Case4` cancels $c$, $\alpha$, and $\beta$ identically to yield **$\gamma \le 4$**. Adding `2 · Case4 + 1 · Case5(k=2)` cancels $c$ and $\beta$ identically to yield $3\gamma - \alpha \le 8$, forcing **$\alpha \ge 4$** and **$\Gamma = \gamma + \alpha \ge 8$** at $\gamma = 4$. Conversely, $(\gamma, \alpha, \beta) = (4, 4, 10 - 8c)$ satisfies all 7 constraints for every $c \in \mathbb{Q}$.
2. **Triplet ($k = 3$) & 4-Tuple ($k = 4$) LP Dichotomy:** For the formalized pure-`AND`-chain rational LP systems, `PureANDChainTripletPotential` attains its exact Farkas optimum at $(\gamma, \alpha, \beta_3) = (5, 5, 8)$ (`triplet_pure_and_chain_5n_tight`) and `PureANDChainQuadPotential` attains $(6, 6, 16)$ (`quad_pure_and_chain_6n_tight`). Connecting these tuple LPs to a separate pure-`AND` circuit gate-elimination proof is left outside this package. Adjoining `XOR`-child Case 4 (`γ - α + β₂ ≤ 2`) plus `p2_case1b` (`α - β₂ ≤ 2`) in `FullB2HybridPairTripletPotential` locks the hybrid pair+triplet LP back at **$\gamma \le 4$**, tight at $(4, 4, 2, 6)$ (`full_b2_hybrid_triplet_barrier_4n`).
3. **Extended Local Potential LP Double-Lock (`extended_local_potential_barrier_4n`, `extended_local_potential_barrier_4n_and_dual`):** For `ExtendedLocalPotential` ($w_A, w_X \le 1$, $\delta \le \alpha$), TWO independent Farkas duals lock $\gamma \le 4$:
   * `XOR`-gadget dual: `case4_xor_deg3 + case1b_2eqs_deg2 + norm_wA + 3 * norm_wX` $\implies \gamma \le 4$.
   * Asymmetric `AND`-gadget dual: `case4_oppAND_deg3 + case1b_1eq_1AND_deg2 + 3 * norm_wA + norm_wX` $\implies \gamma \le 4$.

   Within the formalized full-$B_2$ rational transition-inequality models (`UniversalPairPotential`, `FullB2HybridPairTripletPotential`, and `ExtendedLocalPotential`), no feasible choice of pair, hybrid pair+triplet, split-weight, or degree-1-bonus potential coefficients can cross $\gamma = 4$ (in contrast to the pure-`AND`-chain tuple LPs `PureANDChainTripletPotential` and `PureANDChainQuadPotential`, which attain $\gamma = 5$ and $\gamma = 6$ respectively).

---

## 7. Theorem-to-Lean Concordance

| Mathematical Object / Result | Lean 4 Declaration (`namespace B2FourNFloor`) | File |
|---|---|---|
| Full-$B_2$ circuit model & affine disperser | `B2Op`, `B2Circuit`, `B2Circuit.eval`, `inAff`, `IsAffineDisperser` | [`B2FourNFloor/Defs.lean`](./B2FourNFloor/Defs.lean) & [`Challenge.lean`](./Challenge.lean) |
| Constant-Wire Collision Lemma | `simplifyAcyc`, `simplifyAcyc_collision` | [`B2FourNFloor/CircuitCore.lean`](./B2FourNFloor/CircuitCore.lean) |
| Fair semi-circuit, affine solver, & embedding | `FairState`, `affMatLin_bijective`, `b2CircuitToFairState` | [`B2FourNFloor/FairState.lean`](./B2FourNFloor/FairState.lean) |
| Core `FairState` primitives (`MoveAff`, `AR`, `PC`, `PF`) | `FairState.applyMoveAff`, `FairState.applyAR`, `FairState.applyPC`, `FairState.applyPFXor` | [`B2FourNFloor/FairPrimitives.lean`](./B2FourNFloor/FairPrimitives.lean) |
| Normalization & Head-AR promotion | `FairState.exists_normalize_step`, `FairState.promoteHeadInputs` | [`B2FourNFloor/Normalization.lean`](./B2FourNFloor/Normalization.lean) |
| **Theorem 1:** Demenkov–Kulikov $3n - 4d$ | `affineDisperser_b2_size_ge_3n` | [`B2FourNFloor/DemenkovKulikov.lean`](./B2FourNFloor/DemenkovKulikov.lean) |
| **Theorem 2:** Tightened LP-optimal $4n - 8d$ & $4n - 10d$ | `affineDisperser_b2_size_ge_4n_minus_8d`, `mishra_santhanam_4n_minus_10d` | [`B2FourNFloor/FourNMinus8d.lean`](./B2FourNFloor/FourNMinus8d.lean) |
| **Theorem 3:** Probabilistic $4n - O(\log n)$ existence | `exists_affineDisperser_of_budget`, `exists_func_b2_size_ge_4n_sub_log` | [`B2FourNFloor/ExistenceAndWalsh.lean`](./B2FourNFloor/ExistenceAndWalsh.lean) |
| **Theorem 4:** Walsh–Hadamard Parseval barrier & `IP_k` | `walsh_parseval`, `walsh_parseval_barrier`, `isAffineDisperser_of_walshBound`, `innerProd_b2_size_ge` | [`B2FourNFloor/ExistenceAndWalsh.lean`](./B2FourNFloor/ExistenceAndWalsh.lean) |
| Linear Cauchy–Davenport & Char-2 Moore determinant | `linear_cauchy_davenport`, `subspaceProd_eq_top_of_sum_ge`, `mooreDet_ne_zero_and_ker` | [`B2FourNFloor/FiniteFieldAlgebra.lean`](./B2FourNFloor/FiniteFieldAlgebra.lean) |
| Monotone tail-dominance & exact $W$-fold derivative | `monotone_tail_dominance`, `bskSymDP_eq_bskSym`, `wfold_deriv_bskSym` | [`B2FourNFloor/FiniteFieldAlgebra.lean`](./B2FourNFloor/FiniteFieldAlgebra.lean) |
| Tightened dimension pigeonhole & lower-triangular basis | `exists_good_subset_of_bskDimTight`, `subspace_lower_triangular` | [`B2FourNFloor/ExplicitBSK.lean`](./B2FourNFloor/ExplicitBSK.lean) |
| **Theorem 5:** Computable `bskFnBits` $4N - 8D$ | `bskFnBits_isAffineDisperser`, `bskFnBits_b2_size_ge_4n_minus_8d`, `exists_irred_monicPolyOfBits` | [`B2FourNFloor/ExplicitBSK.lean`](./B2FourNFloor/ExplicitBSK.lean) |
| Concrete computable milestones ($> 2N, > 3N, > 3.125N, > 3.5N$) | `explicit_bsk_milestone_gt_2n`, `explicit_bsk_milestone_gt_3n`, `explicit_bsk_milestone_gt_3_125n`, `explicit_bsk_milestone_gt_3_5n` | [`B2FourNFloor/ExplicitBSK.lean`](./B2FourNFloor/ExplicitBSK.lean) |
| Prime-degree Rabin criterion, explicit $4N - 2^{15}N^{4/5}$, & $(4 - 1/K)N$ | `irreducible_of_prime_deg_rabin`, `irreducible_pLow5`, `irreducible_pLow7`, `explicit_computable_bskBits_4n_sub_n45`, `explicit_computable_bskBits_asymptotic_4n_sub_4_5` | [`B2FourNFloor/ExplicitBSK.lean`](./B2FourNFloor/ExplicitBSK.lean) |
| **Theorem 6:** Universal $c$-invariant Beyond-$4n$ Farkas barrier | `universal_pair_farkas_le_4`, `universal_pair_farkas_alpha_ge_4`, `universal_pair_primal_optimal`, `quadratic_disperser_farkas_barrier_4n` | [`B2FourNFloor/FarkasBarrier.lean`](./B2FourNFloor/FarkasBarrier.lean) |
| Triplet $5n$/$6n$ vs. full-$B_2$ $4n$ & extended-potential lock | `triplet_pure_and_chain_5n_tight`, `quad_pure_and_chain_6n_tight`, `full_b2_hybrid_triplet_barrier_4n`, `extended_local_potential_barrier_4n`, `extended_local_potential_barrier_4n_and_dual` | [`B2FourNFloor/FarkasBarrier.lean`](./B2FourNFloor/FarkasBarrier.lean) |

---

## 8. References

* **[Blu84]** Norbert Blum. *A Boolean function requiring $3n$ network size.* Theoretical Computer Science **28**(3):337–345, 1984.
* **[BSK12]** Eli Ben-Sasson and Swastik Kopparty. *Affine dispersers from subspace polynomials.* In Proc. 41st Annual ACM Symposium on Theory of Computing (STOC 2009), pp. 65–74, 2009; journal version: *SIAM Journal on Computing* **41**(4):880–914, 2012.
* **[DK11]** Evgeny Demenkov and Alexander S. Kulikov. *An elementary proof of a $3n - o(n)$ lower bound on the circuit complexity of affine dispersers.* In Proc. 36th International Symposium on Mathematical Foundations of Computer Science (MFCS 2011), LNCS 6907, pp. 256–265, 2011.
* **[FGHK16]** Magnus Gausdal Find, Alexander Golovnev, Edward A. Hirsch, and Alexander S. Kulikov. *A better-than-$3n$ lower bound for the circuit complexity of an explicit function.* In Proc. 57th IEEE Symposium on Foundations of Computer Science (FOCS 2016), pp. 89–98, 2016; journal version: *Improving $3N$ Circuit Complexity Lower Bounds*, *computational complexity* **32**, article 13, 2023 (doi:10.1007/s00037-023-00246-9).
* **[LY22]** Jiatu Li and Tianqi Yang. *$3.1n - o(n)$ circuit lower bounds for explicit functions.* In Proc. 54th Annual ACM Symposium on Theory of Computing (STOC 2022), pp. 1180–1193, 2022 (ECCC Technical Report TR21-023, 2021).
* **[MS26]** Om Swostik Mishra and Rahul Santhanam. *An Explicit $4n - O(\log(n))$ Size Lower Bound against General Boolean Circuits* (Theorem 4.1: $4n - 10d$ for $d$-dimensional affine dispersers; Theorem 1.1: explicit $4n - O(\log n)$ in $\mathsf{P}$ via Xin Li's construction). ECCC Technical Report TR26-260, rev. 1, November 3, 2026.
* **[Pau77]** Wolfgang J. Paul. *A $2.5n$-lower bound on the combinational complexity of Boolean functions.* SIAM Journal on Computing **6**(3):427–443, 1977.
* **[Sch74]** Claus-Peter Schnorr. *Zwei lineare untere Schranken für die Komplexität Boolescher Funktionen.* Computing **13**(2):155–171, 1974.
* **[Sho90]** Victor Shoup. *New algorithms for finding irreducible polynomials over finite fields.* Mathematics of Computation **54**(189):435–447, 1990.
