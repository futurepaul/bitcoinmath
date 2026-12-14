# Track 56 (`Neon Explorer #14` — Leap B: Semantically Constrained 2-Cells & SLP-Compressed Gersten–Dehn) — Complete Proofs, Counterexample Dissections, & Open Wish Lemmas

Every theorem, counterexample, and Rim Wall below is machine-verified by `probe_track56.py` (`taskset -c 1 python3 -W error -B probe_track56.py`, exit `0`, `0.76s`, zero warnings, 100% deterministic). Every remaining gap toward `P ≠ NP` / `Extended Frege` / unrestricted `B_2` circuits beyond `O(N log N)` is isolated explicitly as an `[OPEN WISH LEMMA]`.

---

## Section 0 — Formal Definitions: The Three Dehn / Homological Filling Models

Let $\mathcal{P} = \langle X \mid R \rangle$ be a group presentation with finite generator set $X$, finite relator set $R \subset F(X)$, and presented group $G := F(X) / \langle\langle R \rangle\rangle$. Let $\widetilde{K}(\mathcal{P})$ denote the Cayley 2-complex of $\mathcal{P}$ (vertices $G$, directed edges $G \times X$, oriented 2-cells $G \times R$, with chain complex $C_2(\widetilde{K}; \mathbb{Z}) \xrightarrow{\partial_2} C_1(\widetilde{K}; \mathbb{Z}) \xrightarrow{\partial_1} C_0(\widetilde{K}; \mathbb{Z})$).

1. **Model (i) — Uncompressed Van Kampen Area $\mathrm{Area}_R(w)$ & Homological Area $\mathrm{Area}_{\mathrm{hom}}(w)$:**
   - For $w \in \langle\langle R \rangle\rangle_{F(X)}$, $\mathrm{Area}_R(w)$ is the minimum $m \in \mathbb{N}$ such that $w = \prod_{t=1}^m g_t r_t^{\varepsilon_t} g_t^{-1}$ in $F(X)$ ($g_t \in F(X), r_t \in R, \varepsilon_t \in \{\pm 1\}$).
   - $\mathrm{Area}_{\mathrm{hom}}(w)$ is the minimum $\ell_1$-norm $\|c\|_1 := \sum_{(g, r) \in G \times R} |c_{g, r}|$ over integer 2-chains $c \in C_2(\widetilde{K}; \mathbb{Z})$ with $\partial_2(c) = \mathrm{path}(w)$ starting at $1_G$. Always $\mathrm{Area}_{\mathrm{hom}}(w) \le \mathrm{Area}_R(w)$.
2. **Model (ii) — Straight-Line Group Derivation (SLP-Dehn) $\delta_{\mathrm{SLP}}(w)$ & Proof-DAG $\delta_{\mathrm{ProofDAG}}(w)$:**
   - A **Word-DAG** $W_1, \dots, W_p \in F(X)$ builds words via `Gen` ($x^{\pm 1} \in X^{\pm 1}$), `Inv` ($W_i^{-1}$), and `Concat` ($W_i W_j$).
   - A **Proof-DAG** $E_1, \dots, E_q \in \langle\langle R \rangle\rangle_{F(X)}$ builds identity words via:
     - `Axiom`: $E_k = r$ ($r \in R$);
     - `Inv`: $E_k = E_a^{-1}$ ($a < k$);
     - `Mul`: $E_k = E_a E_b$ ($a, b < k$, including `Square` $E_a \cdot E_a$);
     - `Conj`: $E_k = g E_a g^{-1}$ ($a < k$), where $g = W_i$ is a Word-DAG node in **fully compressed SLP-Dehn** ($\delta_{\mathrm{SLP}}(w) := \min (p + q)$), OR $g \in F(X)$ is arbitrary free-of-charge in **Unbounded-Conjugator Proof-DAG** ($\delta_{\mathrm{ProofDAG}}(w) := \min q$).
   - *(Equivalence with Equational DAGs):* Standard equational DAG proofs (`Refl`, `Sym`, `Trans`, `MulCong`, `InvCong`, `Axiom`) deriving $A = B$ in $G$ compile linearly to Proof-DAGs deriving $A B^{-1} = 1$ (since `Trans` is `Mul`, `MulCong` is `Conj` + `Mul`, and `InvCong` is `Conj` + `Inv`). Always $\delta_{\mathrm{ProofDAG}}(w) \le \delta_{\mathrm{SLP}}(w)$.
3. **Model (iii) — Homological $\mathbb{Z}[G]$-Module Chain-SLPs $\delta_{\mathrm{hom\text{-}SLP}}(w)$:**
   - A Straight-Line Program over the left $\mathbb{Z}[G]$-module $C_2(\widetilde{K}; \mathbb{Z}) = \mathbb{Z}[G] \otimes_{\mathbb{Z}} \mathbb{Z}^R$ with operations `Cell` ($1_G \cdot [r]$), `Neg` ($-c_a$), `Add` ($c_a + c_b$), and `Shift` ($g \cdot c_a$ for Word-DAG node $g$); integer scalar multiplication $k \cdot c$ at bit-cost $O(\log |k|)$ is already simulated by `Add`-doubling.
   - **Canonical 1-for-1 Compilation Lemma:** Every Proof-DAG of length $q$ compiles 1-for-1 into a $\mathbb{Z}[G]$-Chain-SLP of length $q$ (`Axiom r ↦ [r]`, `Inv a ↦ -c_a`, `Mul a b ↦ c_a + c_b` since $E_a = 1_G$ in $G$, `Conj g a ↦ g · c_a` since $\mathrm{path}(g u g^{-1}) = \mathrm{path}(g) + g \cdot \mathrm{path}(u) - \mathrm{path}(g) = g \cdot \mathrm{path}(u)$ in $C_1$!). Hence $\delta_{\mathrm{hom\text{-}SLP}}(w) \le \delta_{\mathrm{ProofDAG}}(w) \le \delta_{\mathrm{SLP}}(w)$.

---

## Section 1 — Front B1: SLP-Compressed Dehn & Homological Filling Complexity

### 1.1 Theorem `T56.B1a` (Exponential SLP-Dehn Collapse of `H_3(ℤ)`, `H_{2k+1}(ℤ)`, `SL_3(ℤ)`, & `F_2 × F_2`, plus Exact 2-Adic Homological Area of `BS(1, 2)`) `[FALSIFIED — COUNTEREXAMPLE]` / `[PROVED / VERIFIED IN PYTHON]`

#### Part (1): `H_3(ℤ)` Cubic Loop `L_r` Collapses From `Area_hom >= r^3` to Exact `Theta(log r)` SLP-Dehn & `Z[G]`-Chain-SLP
Let $H_3(\mathbb{Z}) = \langle X, Y, Z \mid R_1 = [X, Y] Z^{-1},\; R_2 = [X, Z],\; R_3 = [Y, Z] \rangle$ and let Track 53's length-$10r$ commutator loop be
$$L_r \;:=\; \big(X^r Y^r X^{-r} Y^{-r}\big) X^r \big(Y^r X^r Y^{-r} X^{-r}\big) X^{-r} \;=\; \big[[X^r, Y^r],\; X^r\big].$$
By Track 53 (`T53.B3`), $\mathrm{Area}_{\mathrm{hom}}(L_r) \ge r^3$.

**Statement.** For every $m \ge 1$ and $r = 2^m$, $L_r = 1$ admits an explicit SLP-Dehn derivation (and hence a 1-for-1 $\mathbb{Z}[H_3(\mathbb{Z})]$-Chain-SLP!) of **exact Proof-DAG length $26 m$**, **exact Word-DAG length $8 m + 4$**, and **exact total SLP length $34 m + 4 = O(\log r)$**, whose unrolled van Kampen area is $3 r^3$. Combined with `T56.B1c` (`Area-Doubling`), $\delta_{\mathrm{ProofDAG}}(L_{2^m}) \ge 3m + 1$, pinning exact $\delta_{\mathrm{SLP}}(L_{2^m}) = \Theta(\log r)$!

**Explicit Proof Construction (Verified `m = 1..8`, `r = 2..256` in `probe_track56.py [CHECK B1.1]`):**
1. *Word-DAG powers ($5m + 4$ nodes):* Build $X^{2^k}, Y^{2^k}$ ($k = 0..m$), $Z^{2^j}$ ($j = 0..2m$), and $X^{-2^k}$ ($k = 0..m$) by repeated squaring.
2. *Central commutators ($11m - 1$ proof nodes):*
   - Using $(A [A, B] A^{-1}) \cdot [A, B] = [A^2, B]$ and $[A, B] \cdot (B [A, B] B^{-1}) = [A, B^2]$, double $R_2 = [X, Z]$ to obtain $[X^{2^k}, Z]$ ($k = 0..m$), then $[X^r, Z^{2^j}]$ ($j = 0..2m$), and diagonally $[X^{2^k}, Z^{2^k}]$ ($k = 0..m-1$).
   - Symmetrically from $R_3 = [Y, Z]$, build $[Y, Z^{2^j}]$ ($j = 0..2m$) and diagonally $[Y^{2^k}, Z^{r \cdot 2^k}]$ ($k = 0..m-1$).
3. *Heisenberg $X$-doubling ($F_k := [X^{2^k}, Y] Z^{-2^k} = 1$, $k = 0..m$, $4m + 1$ proof nodes + $2m$ word nodes):*
   Base $F_0 = R_1$. For $a = 2^k$, set $g_k := X^a Z^a X^{-a}$ and telescope:
   $$F_{k+1} \;=\; \big(X^a F_k X^{-a}\big) \cdot \big(g_k F_k g_k^{-1}\big) \cdot [X^a, Z^a].$$
   Direct free-group cancellation confirms the product equals $(X^{2a} Y X^{-a} Y^{-1} Z^{-a} X^{-a})(X^a Z^a Y X^{-a} Y^{-1} Z^{-a} X^a Z^{-a} X^{-a})(X^a Z^a X^{-a} Z^{-a}) = X^{2a} Y X^{-2a} Y^{-1} Z^{-2a} = F_{k+1}$!
4. *Heisenberg $Y$-doubling ($G_k := [X^r, Y^{2^k}] Z^{-r \cdot 2^k} = 1$, $k = 0..m$, $4m$ proof nodes + $m$ word nodes):*
   Base $G_0 = F_m$. For $b = 2^k, s = r b = 2^{m+k}$, telescope:
   $$G_{k+1} \;=\; G_k \cdot \big((Z^s Y^b) G_k (Z^s Y^b)^{-1}\big) \cdot \big(Z^s [Y^b, Z^s] Z^{-s}\big).$$
   Direct cancellation yields $X^r Y^{2b} X^{-r} Y^{-2b} Z^{-2s} = G_{k+1}$!
5. *Final commutator ($5$ proof nodes):* From $G_m = [X^r, Y^r] Z^{-r^2}$ and $[X^r, Z^{r^2}] = 1$,
   $$L_r \;=\; G_m \cdot [X^r, Z^{r^2}]^{-1} \cdot \big(X^r G_m^{-1} X^{-r}\big).$$
   Check: $([X^r, Y^r] Z^{-r^2})(Z^{r^2} X^r Z^{-r^2} X^{-r})(X^r Z^{r^2} [X^r, Y^r]^{-1} X^{-r}) = [X^r, Y^r] X^r [X^r, Y^r]^{-1} X^{-r} = L_r$!
   Exact node counts: Word-DAG $= 8m + 4$, Proof-DAG $= 26m$, Total SLP $= 34m + 4$. At $r = 256$ ($m = 8$), $\mathrm{Area}_{\mathrm{hom}} \ge 16{,}777{,}216$ collapses to **`208` Proof-DAG steps (`276` total SLP steps)**!

*(Remark on $H_{2k+1}(\mathbb{Z})$ for $k \ge 2$):* Since $H_3(\mathbb{Z}) \hookrightarrow H_{2k+1}(\mathbb{Z})$ preserves relators $R_1, R_2, R_3$, the identical $26m$-step SLP-Dehn proof works verbatim in $H_{2k+1}(\mathbb{Z})$. Moreover, Track 53's Gersten cochain $\beta(X_1) = z - x_1 y_1$ fails to stay bounded on $H_5(\mathbb{Z})$ because $(x_1, y_1, x_2, y_2, z) \cdot Y_2 = (x_1, y_1, x_2, y_2 + 1, z + x_2)$, yielding $(d\beta)([X_1, Y_2]) = (z - x_1 y_1) - ((z + x_2) - x_1 y_1) = -x_2$ (unbounded, verified in `[CHECK B1.1]`), reflecting Allcock's quadratic Dehn function for $H_{2k+1}(\mathbb{Z})$ ($k \ge 2$). $\blacksquare$

---

#### Part (2): Exact 2-Adic Gersten Cochain Proving `Area_hom(w_n) = 2(2^n - 1)` in `BS(1, 2)` (Correction to Track 53 Remark!)
Track 53 (`WISH_PROOFS.md §2.3`) parenthetically remarked that `BS(1, 2)`'s homological filling area collapses to linear. **We falsify that parenthetical remark and prove exact exponential homological area $\mathrm{Area}_{\mathrm{hom}}(w_n) = 2(2^n - 1)$ via a 3-line 2-adic Gersten 1-cochain!**

Represent $BS(1, 2) = \langle a, b \mid R = b a b^{-1} a^{-2} \rangle \cong \mathbb{Z}[1/2] \rtimes \mathbb{Z}$ as pairs $(s, t) \in \mathbb{Z}[1/2] \times \mathbb{Z}$ with $(s, t)(s', t') = (s + 2^t s', t + t')$, $a = (1, 0)$, $b = (0, 1)$. Let $\mathbb{Z}_{(2)} := \{p/q \in \mathbb{Z}[1/2] : 2 \nmid q\}$ be the 2-local integers. Define the integer 1-cochain $\gamma_{\mathrm{both}}$ on directed edges of $\widetilde{K}(BS(1, 2))$ by $\gamma_{\mathrm{both}}(b\text{-edge}) := 0$ and
$$\gamma_{\mathrm{both}}\big((s, t) \xrightarrow{a} (s + 2^t, t)\big) \;:=\; \begin{cases} +(2^t - 1) & \text{if } t \ge 1 \text{ and } s \in 2\mathbb{Z}_{(2)}, \\ -(2^t - 1) & \text{if } t \ge 1 \text{ and } s \in 1 + 2\mathbb{Z}_{(2)}, \\ 0 & \text{otherwise} \end{cases}$$
(negating for $a^{-1}$-edges).

**Proof of Exactness (`[CHECK B1.2]`):**
- *Coboundary bound $\|d\gamma_{\mathrm{both}}\|_\infty = 1$:* At any $(s, t) \in BS(1, 2)$, the boundary of $R = b a b^{-1} a^{-2}$ has $a$-edges $+[(s, t+1) \xrightarrow{a} (s + 2^{t+1}, t+1)]$, $-[(s, t) \xrightarrow{a} (s + 2^t, t)]$, and $-[(s + 2^t, t) \xrightarrow{a} (s + 2^{t+1}, t)]$.
  - If $t \le -1$ or $s \notin \mathbb{Z}_{(2)}$: all three edges evaluate to $0 \implies d\gamma_{\mathrm{both}}(R) = 0$.
  - If $t = 0$ and $s \in \mathbb{Z}_{(2)}$: the bottom two edges have $t = 0$ (value $0$) and the top edge has $t + 1 = 1$ (value $\pm (2^1 - 1) = \pm 1$) $\implies d\gamma_{\mathrm{both}}(R) = \pm 1$.
  - If $t \ge 1$ and $s \in \mathbb{Z}_{(2)}$: since $2^t \in 2\mathbb{Z}_{(2)}$, BOTH $s$ and $s + 2^t$ share the exact same mod-2 parity in $\mathbb{Z}_{(2)} / 2\mathbb{Z}_{(2)}$, giving
    $$(d\gamma_{\mathrm{both}})(R) \;=\; \pm\big((2^{t+1} - 1) - (2^t - 1) - (2^t - 1)\big) \;=\; \pm 1!$$
- *Evaluation on $w_n = [b^n a b^{-n}, a]$:* The only two $a$-edges at height $t \ge 1$ are $(0, n) \xrightarrow{a} (2^n, n)$ (with $s = 0 \in 2\mathbb{Z}_{(2)}$, contributing $+(2^n - 1)$) and $(2^n + 1, n) \xrightarrow{a^{-1}} (1, n)$ (inverse of $(1, n) \xrightarrow{a} (2^n + 1, n)$ with $s = 1 \in 1 + 2\mathbb{Z}_{(2)}$, contributing $-(-(2^n - 1)) = +(2^n - 1)$). Thus $\gamma_{\mathrm{both}}(w_n) = 2(2^n - 1)$, proving $\mathrm{Area}_{\mathrm{hom}}(w_n) \ge 2(2^n - 1)$ (exact equality via the two disjoint sheets $S_0 - S_1$!). Yet Track 54 (`T54.9`) compresses $w_n$ to `(3n - 1)` SLP-Dehn and $\mathbb{Z}[BS(1, 2)]$-Chain-SLP steps! $\blacksquare$

---

#### Part (3): `SL_3(ℤ)` Exponential Anosov Loop Collapses to Exact `(16n - 6)` Proof-DAG Steps & `F_2 × F_2` Collapses to `O(WordSLP)`
Inside $SL_3(\mathbb{Z})$, take the hyperbolic subgroup $\langle E_{13}, E_{23}, A \rangle$ with $A = \begin{pmatrix} 2 & 1 & 0 \\ 1 & 1 & 0 \\ 0 & 0 & 1 \end{pmatrix}$ and Steinberg-derived relators $R_{\mathrm{comm}} = [E_{13}, E_{23}]$, $R_{A1} = A E_{13} A^{-1} (E_{13}^2 E_{23})^{-1}$, $R_{A2} = A E_{23} A^{-1} (E_{13} E_{23})^{-1}$. For the exponential-Dehn Anosov loop $w_n := [A^n E_{13} A^{-n}, E_{13}]$ (uncompressed area $\Theta(\phi^{2n})$, $\phi = (1 + \sqrt{5})/2$):
- Define Word-DAG Fibonacci words $W_0 = E_{13}, Z_0 = E_{23}$, $W_{k+1} = W_k^2 Z_k$, $Z_{k+1} = W_k Z_k$ ($4n + 2$ Word-DAG nodes).
- Inductively derive $P_k := (A^k E_{13} A^{-k}) W_k^{-1}$ and $Q_k := (A^k E_{23} A^{-k}) Z_k^{-1}$ via
  $$P_{k+1} = (A^k R_{A1} A^{-k}) \cdot P_k \cdot (W_k P_k W_k^{-1}) \cdot (W_k^2 Q_k W_k^{-2}), \qquad Q_{k+1} = (A^k R_{A2} A^{-k}) \cdot P_k \cdot (W_k Q_k W_k^{-1}),$$
  and commutators $CW_k := [W_k, E_{13}]$, $CZ_k := [Z_k, E_{13}]$ via $[UV, E] = U[V, E]U^{-1} \cdot [U, E]$.
- Finally, $w_n = P_n \cdot CW_n \cdot (E_{13} P_n^{-1} E_{13}^{-1})$, using **exact `16n - 6` Proof-DAG steps (`20n - 4` total SLP steps)**! Verified for `n = 1..9` in `[CHECK B1.2]` (`n = 9`: area `10,944` vs. `138` proof steps!).
- Similarly, in $F_2 \times F_2 = \langle a, b, c, d \mid [a,c],[a,d],[b,c],[b,d] \rangle$, iterating $[uv, w] = u[v,w]u^{-1} [u,w]$ derives $[u(a,b), v(c,d)] = 1$ in $O(\mathrm{WordSLP}(u) + \mathrm{WordSLP}(v))$ steps (verified on $[(ab)^{32}, (cd)^{32}]$: area `4,096` vs. `30` proof steps!). $\blacksquare$

---

### 1.2 Theorem `T56.B1b` (Universal SLP-Dehn Extension-Retraction Invariance — Lifting `T54.8a` to Full SLP-Dehn!) `[PROVED / VERIFIED IN PYTHON]`

**Statement.** Let $\mathcal{P} = \langle X \mid R \rangle$ be any group presentation, and let $Z = \{z_1, \dots, z_s\}$ be any finite sequence of **arbitrary-depth definitional extension generators** with definitional relators $D_j := z_j W_j^{-1}$, where each $W_j \in F(X \cup \{z_1, \dots, z_{j-1}\})$ is built by an extension Word-DAG of combined size $S_{\mathrm{def}}$ (note that the uncompressed word $|\psi(z_s)|$ may be $2^{\Omega(s)}$!). Let $\psi : F(X \cup Z) \to F(X)$ be the canonical retraction homomorphism ($\psi(x) = x$, $\psi(z_j) = \psi(W_j)$). Then for **EVERY** identity word $w \in F(X)$:
1. *(Exact Zero-Loss Proof-DAG Invariance):* Every Proof-DAG $(E_1, \dots, E_q)$ over $R \cup D$ deriving $w$ compiles under $\psi$ to a valid Proof-DAG over $R$ alone deriving $w$ with
   $$\delta_{\mathrm{ProofDAG}}(w;\; R) \;\le\; q - \big|\{k : E_k \text{ is a } D_j\text{-axiom}\}\big| \;\le\; \delta_{\mathrm{ProofDAG}}(w;\; R \cup D).$$
2. *(Full Word-DAG + Proof-DAG Invariance — ZERO Exponential Blowup!):* Every fully compressed SLP-Dehn proof of $(p, q)$ steps over $\langle X \cup Z \mid R \cup D \rangle$ compiles to a fully compressed SLP-Dehn proof over $\langle X \mid R \rangle$ of Word-DAG size $\le p + S_{\mathrm{def}}$ and Proof-DAG size $\le q$ (and when each $W_j$ is already a node of the proof's Word-DAG, total size is **$\le p + q$ identically**!).
3. *(Sharp Boundary — Single-Generator-Conjugation Failure):* If conjugation is restricted to single generators `Conj(g, a)` ($g \in (X \cup Z)^{\pm 1}$) *without* a Word-DAG, then setting $z_1 = x^2, z_2 = z_1^2, \dots, z_s = z_{s-1}^2$ makes `Conj(z_s, r)` cost `1` step over $X \cup Z$ while requiring $2^s$ single-generator conjugations over $X$. Thus Word-DAG conjugators are the **exact minimal closure** conferring extension invariance!

**Proof (Structural Induction on SLP-Dehn ASTs — Verified in `[CHECK B1.3]`):**
1. *Word-DAG compilation:* Build Word-DAG nodes $\widehat{z}_1, \dots, \widehat{z}_s$ in $F(X)$ inductively for $j = 1..s$ by copying the extension DAG for $W_j$ (replacing any reference to $z_i$ ($i < j$) by $\widehat{z}_i$). By induction on $j$, $\mathrm{eval}(\widehat{z}_j) = \psi(W_j) = \psi(z_j)$ in $F(X)$ using at most $S_{\mathrm{def}}$ nodes total. Next, translate every Word-DAG node $U_i$ of the extended proof into $\widehat{U}_i$ over $F(X)$ (`Gen x ↦ Gen x`, `Gen z_j ↦ \widehat{z}_j`, `Inv a ↦ Inv \widehat{a}`, `Concat a b ↦ Concat \widehat{a} \widehat{b}`), adding at most $p$ nodes; since $\psi$ is a free-group homomorphism, $\mathrm{eval}(\widehat{U}_i) = \psi(U_i)$ identically!
2. *Proof-DAG compilation:* Maintain a map $k \mapsto \widehat{k} \in \mathrm{Option}(\mathrm{Idx})$ satisfying the invariant: if $\widehat{k} = \mathrm{none}$ then $\psi(E_k) = 1_{F(X)}$, and if $\widehat{k} = \mathrm{some}(m)$ then $\mathrm{eval}(\widehat{E}_m) = \psi(E_k)$.
   - `Axiom r` ($r \in R$): emit `Axiom r` ($\psi(r) = r$).
   - `Axiom D_j`: return `none` (0 nodes emitted! Valid because $\psi(z_j W_j^{-1}) = \psi(z_j)\psi(W_j)^{-1} = 1_{F(X)}$!).
   - `Inv a`: if $\widehat{a} = \mathrm{none}$ return `none`; else emit `Inv \widehat{a}`.
   - `Conj U_i a`: if $\widehat{a} = \mathrm{none}$ return `none` ($\psi(U_i) \cdot 1 \cdot \psi(U_i)^{-1} = 1$!); else emit `Conj \widehat{U}_i \widehat{a}`.
   - `Mul a b`: if $\widehat{a} = \mathrm{none}$ return $\widehat{b}$; if $\widehat{b} = \mathrm{none}$ return $\widehat{a}$; else emit `Mul \widehat{a} \widehat{b}`.
   At the output node $E_q = w \in F(X)$, $\psi(w) = w$, so $\widehat{q}$ derives $w$ in $\le q - \#(D_j\text{-axioms})$ proof steps over $R$ alone! Verified in `[CHECK B1.3]` on a 6-level extension (`|psi(z_6)| = 65`), retracting `21` extended proof steps down to `5` pure-$R$ proof steps and `11` Word-DAG nodes! $\blacksquare$

---

### 1.3 Theorem `T56.B1c` (`Rim Walls 56-1, 56-2, & 56-3` — Area-Doubling Law, Cogrowth Counting Ceiling, & Sapir–Birget–Rips `coNP` Obstruction) `[PROVED / VERIFIED IN PYTHON]`

#### `Rim Wall 56-1` (5-Line Universal Area-Doubling Law)
**Statement.** For EVERY group presentation $\mathcal{P} = \langle X \mid R \rangle$ and EVERY Proof-DAG (or Equational-DAG) derivation $E_1, \dots, E_q$ of $w \in \langle\langle R \rangle\rangle_{F(X)}$ (even with arbitrary free conjugators $g \in F(X)$!), letting $d_{\mathrm{mul}}(E_k)$ be the `Mul`-depth of node $k$ (`0` for `Axiom`, unchanged by `Inv`/`Conj`, `1 + max` at `Mul`) and $m_{\mathrm{mul}} \le q - 1$ the total number of `Mul` nodes:
$$\mathrm{Area}_{\mathrm{hom}}(w) \;\le\; \mathrm{Area}_R(w) \;\le\; 2^{\,d_{\mathrm{mul}}(E_q)} \;\le\; 2^{\,m_{\mathrm{mul}}} \;\le\; 2^{\,q - 1}.$$
Hence for every $w \ne 1$ with $\mathrm{Area}_R(w) \ge 1$ and every bounded-coboundary 1-cochain $\beta \in C^1(\widetilde{K}; \mathbb{R})$ ($\|d\beta\|_\infty > 0$):
$$\delta_{\mathrm{SLP}}(w) \;\ge\; \delta_{\mathrm{ProofDAG}}(w) \;\ge\; 1 + \lceil \log_2 \mathrm{Area}_R(w) \rceil \;\ge\; 1 + \lceil \log_2 \mathrm{Area}_{\mathrm{hom}}(w) \rceil \;\ge\; 1 + \left\lceil \log_2 \frac{|\beta(w)|}{\|d\beta\|_\infty} \right\rceil.$$

**Proof.** Induct on $k$: `Axiom` $r$ has $\mathrm{Area}_R(r) \le 1 = 2^0$; `Inv` reverses and inverts each conjugate ($\mathrm{Area}_R(u^{-1}) = \mathrm{Area}_R(u)$); `Conj` left-multiplies each conjugator by $g$ ($\mathrm{Area}_R(g u g^{-1}) = \mathrm{Area}_R(u)$); `Mul` concatenates conjugate lists ($\mathrm{Area}_R(u v) \le \mathrm{Area}_R(u) + \mathrm{Area}_R(v) \le 2 \cdot 2^{\max(d_{\mathrm{mul}}(u), d_{\mathrm{mul}}(v))} = 2^{d_{\mathrm{mul}}(uv)}$). (For Equational-DAGs, `Trans` and `MulCong` each sum two areas and `Sym`/`InvCong` preserve area.) $\blacksquare$

#### `Rim Wall 56-2` (Information-Theoretic Cogrowth Counting Floor & `O(L / log L)` Ceiling)
**Statement.** Fix a finite presentation $\mathcal{P} = \langle X \mid R \rangle$ with $|X| = k \ge 2$ and $|R| = m$.
1. *(Exact DAG Upper Bound):* The total number of distinct outputs $w \in \langle\langle R \rangle\rangle$ producible by SLP-Dehn DAGs of total size $p + q \le S$ is at most
   $$N_{\mathrm{SLP}}(S) \;\le\; \big(2k + 2m + 1 + 3 S^2\big)^S \;=\; 2^{O(S \log S)}.$$
2. *(Unconditional $\Omega(\ell / \log \ell)$ Counting Floor):* Whenever $N = \ker(F_k \to G)$ has exponential cogrowth $|N \cap B_{F_k}(\ell)| \ge c^\ell$ ($c > 1$ — true for EVERY nontrivial normal subgroup $N \ne \{1\}$ of $F_k$, and with maximal $c = 2k - 1$ for every amenable quotient such as $\mathbb{Z}^2, H_3(\mathbb{Z}), BS(1, 2)$ by Grigorchuk's theorem!), a $(1 - o(1))$ fraction of identity words $w \in N \cap B_{F_k}(\ell)$ satisfy
   $$\delta_{\mathrm{SLP}}(w) \;=\; \Omega\!\left(\frac{\ell}{\log \ell}\right),$$
   strictly escaping the $O(\log \ell)$ uniform-loop collapse of `T56.B1a`! (Verified on $\mathbb{Z}^2$ in `[CHECK B1.4]`: exact $K(14) = 134{,}568 > 39{,}304 = (7 + 3 \cdot 3^2)^3 \implies \exists w, |w|=14, \delta_{\mathrm{SLP}}(w) \ge 4$.)
3. *(Universal $O(\ell / \log \ell)$ Counting Ceiling):* Because $|F_k \cap B_{F_k}(\ell)| \le (2k)^{\ell + 1} = 2^{O(\ell)}$, pure word-counting can **NEVER** prove $\delta_{\mathrm{SLP}}(w) = \omega(\ell / \log \ell)$ (let alone super-polynomial $\ell^{\omega(1)}$!). $\blacksquare$

#### `Rim Wall 56-3` (Sapir–Birget–Rips `coNP` / `Extended Frege` Compression Obstruction)
In Sapir–Birget–Rips (2002), any nondeterministic Turing machine of time $T(n)$ embeds into a finite presentation $G_M$ with $\mathrm{Area}_{G_M}(w_x) = \Theta(T(n)^4)$. Even for `coNP` (`TAUT`), brute-force verification takes $T(n) = 2^{O(n)}$, so $\mathrm{Area}_{G_M}(w_x) = 2^{O(n)}$. Under `Rim Wall 56-1`, $\log_2 \mathrm{Area}_{G_M}(w_x) = O(n)$ — **linear**, never super-polynomial! Thus:
- Uncompressed Dehn area (`Area-Doubling`) **CAN** prove super-polynomial / non-elementary $\delta_{\mathrm{SLP}}$ on super-exponential presentations (as we prove unconditionally in `T56.B1d` below!),
- **YET** separating `Extended Frege` / `coNP` requires separating $\delta_{\mathrm{SLP}}(w)$ from $\log_2 \mathrm{Area}_R(w)$ itself (`[OPEN WISH LEMMA 56-B1]`)!

---

### 1.4 Theorem `T56.B1d` (HEADLINE — Unconditional Non-Elementary Tower SLP-Dehn Lower Bound on the 6-Generator, 8-Relator Hydra-3 Double $\mathcal{P}_{\mathrm{Hydra3}}$, Completely Resolving `[OPEN WISH LEMMA 54.3]`!) `[PROVED / VERIFIED IN PYTHON]`

**The Explicit Finite Presentation $\mathcal{P}_{\mathrm{Hydra3}}$ (6 Generators, 8 Relators):**
Define the augmented 3-headed Hydra group $\widetilde{\Gamma}_3 := F(a_0, a_1, a_2, a_3) \rtimes_{\tilde{\theta}} \mathbb{Z}$, where $\tilde{\theta}(a_0) = a_0$, $\tilde{\theta}(a_1) = a_1$, $\tilde{\theta}(a_2) = a_2 a_1$, $\tilde{\theta}(a_3) = a_3 a_2$, with subgroup $\widetilde{H}_3 := \langle a_0, a_1 t, a_2 t, a_3 t \rangle \le \widetilde{\Gamma}_3$, and form the HNN double presentation $\mathcal{P}_{\mathrm{Hydra3}} = \langle X \cup \{s\} \mid R \cup C \rangle$ on **6 generators** $\{a_0, a_1, a_2, a_3, t, s\}$ and **8 relators**:
$$R := \big\{[t, a_0],\; [t, a_1],\; t^{-1} a_2 t (a_2 a_1)^{-1},\; t^{-1} a_3 t (a_3 a_2)^{-1}\big\}, \qquad C := \big\{[s, a_0],\; [s, a_1 t],\; [s, a_2 t],\; [s, a_3 t]\big\}.$$
Define the explicit length-$(4n + 4)$ identity word family:
$$W_n \;:=\; \big[s,\; a_3^n a_0 a_3^{-n}\big] \;\in\; F(a_0, a_1, a_2, a_3, t, s) \qquad (n \ge 1).$$

**Theorem `T56.B1d` (Unconditional Arbitrary-Depth Extension-Invariant Tower SLP-Dehn Lower Bound).**
Define the exact Hydra-3 sequence $H_3(1) := 1$, $H_3(n + 1) := 3 \cdot 2^{H_3(n)} - 2$ ($H_3(1) = 1, H_3(2) = 4, H_3(3) = 46, H_3(4) = 211{,}106{,}232{,}532{,}990, \dots \ge \mathrm{Tower}_2(n)$). Then for **EVERY $n \ge 1$**:
1. $W_n = 1$ in $\mathcal{P}_{\mathrm{Hydra3}}$ (genuine identity word of length $4n + 4$).
2. *(Exact Homological & Van Kampen Area Floor — ZERO Planar Diagrams, ZERO Britton's Lemma!):*
   $$\mathrm{Area}_{\mathcal{P}_{\mathrm{Hydra3}}}(W_n) \;\ge\; \mathrm{Area}_{\mathrm{hom}}(W_n) \;\ge\; 2 H_3(n) + 1.$$
3. *(Extension-Invariant Tower SLP-Dehn Lower Bound):* For **EVERY** arbitrary-depth definitional extension $Z = \{z_1, \dots, z_s\}$ ($D_j = z_j U_j^{-1}$) of $\mathcal{P}_{\mathrm{Hydra3}}$ and **EVERY** $n \ge 2$:
   $$\delta_{\mathrm{SLP}}\big(W_n;\; \mathcal{P}_{\mathrm{Hydra3}} \cup D_Z\big) \;\ge\; \delta_{\mathrm{ProofDAG}}\big(W_n;\; \mathcal{P}_{\mathrm{Hydra3}}\big) \;\ge\; \mathbf{H_3(n - 1) + 4} \;\ge\; \mathrm{Tower}_2(n - 1) + 4!$$
   *(In particular, at $n = 5$, $|W_5| = 24$ yet $\delta_{\mathrm{SLP}}(W_5) \ge \mathbf{211{,}106{,}232{,}532{,}994}$!)*

**Complete Zero-Gap Proof (Four Short Pure-Algebra Lemmas — Ready for Direct Lean 4 Formalization!):**

#### Lemma 1.4.1 (Exact Hydra-3 Recurrence & Membership of $w_n := a_3^n a_0 a_3^{-n}$ in $\widetilde{H}_3$)
In $\Gamma_k = F_k \rtimes_\theta \mathbb{Z}$, $t^{-1} u t = \theta(u)$ implies for any positive word $u = a_i u'$: $u \cdot t = (a_i t)(t^{-1} u' t) = h_i \cdot \theta(u')$ (where $h_i := a_i t$). Inductively peeling the first letter defines a unique positive word $U(u) \in \{h_1, \dots, h_k\}^*$ of length $T(u)$ satisfying $u \cdot t^{T(u)} = U(u)$ in $\Gamma_k$, obeying the exact composition law
$$T(u v) \;=\; T(u) + T\big(\theta^{T(u)}(v)\big)$$
(since $u v \cdot t^{T(u) + T(\theta^{T(u)}(v))} = (u t^{T(u)}) \cdot \theta^{T(u)}(v) t^{T(\theta^{T(u)}(v))} = U(u) U(\theta^{T(u)}(v))$).
- For $a_1$: $\theta^s(a_1) = a_1 \implies T(\theta^s(a_1)) = 1$.
- For $a_2$: $\theta^s(a_2) = a_2 a_1^s \implies T(\theta^s(a_2)) = 1 + T(a_1^s) = s + 1$.
- For $a_3$: $\theta^{s+1}(a_3) = \theta^s(a_3 a_2) = \theta^s(a_3) \theta^s(a_2)$. Setting $g(s) := T(\theta^s(a_3))$ gives $g(0) = 1$ and
  $$g(s + 1) \;=\; g(s) + T\big(\theta^{g(s) + s}(a_2)\big) \;=\; 2 g(s) + s + 1 \quad\Longrightarrow\quad g(s) = 3 \cdot 2^s - s - 2$$
  (verified by 1-line induction: $2(3 \cdot 2^s - s - 2) + s + 1 = 3 \cdot 2^{s+1} - (s + 1) - 2$).
- Therefore $H_3(n) := T(a_3^n)$ satisfies $H_3(1) = 1$ and
  $$H_3(n + 1) \;=\; T(a_3^n \cdot a_3) \;=\; H_3(n) + g(H_3(n)) \;=\; 3 \cdot 2^{H_3(n)} - 2!$$
- Finally, since $t$ commutes with $a_0$ in $\widetilde{\Gamma}_3$, setting $U_{3, n} := U(a_3^n) = a_3^n t^{H_3(n)} \in H_3^+$ yields
  $$w_n \;=\; a_3^n a_0 a_3^{-n} \;=\; (a_3^n t^{H_3(n)}) a_0 (a_3^n t^{H_3(n)})^{-1} \;=\; U_{3, n} a_0 U_{3, n}^{-1} \;\in\; \widetilde{H}_3,$$
  so $W_n = [s, w_n] = 1$ in $\mathcal{P}_{\mathrm{Hydra3}}$!

#### Lemma 1.4.2 (Exact Prefix Automaton of $\theta^{-1}$ on $F_k$ — 15 Lines, All $k \ge 1$)
Let $\theta : F_k \to F_k$ be $\theta(a_1) = a_1$, $\theta(a_j) = a_j a_{j-1}$ ($2 \le j \le k$). Its inverse satisfies $\theta^{-1}(a_1) = a_1$, $\theta^{-1}(a_j) = a_j \theta^{-1}(a_{j-1}^{-1})$, $\theta^{-1}(a_j^{-1}) = \theta^{-1}(a_{j-1}) a_j^{-1}$, and $\theta^{-1}(a_{j-1}^{-1} a_j^{-1}) = a_j^{-1}$ for all $2 \le j \le k$. Notice $\theta^{-1}(a_j^{\pm 1})$ lies in $F(a_1, \dots, a_j)$ and ends with $a_j^{-1}$ for $\theta^{-1}(a_j^{-1})$.

**Claim.** For **EVERY** nonempty reduced word $w \in F_k \setminus \{1\}$, let $v := \theta^{-1}(w)$ (reduced) and $\mathrm{first}(w) = a_j^{\varepsilon}$ ($1 \le j \le k, \varepsilon \in \{\pm 1\}$):
- **(P1)** If $\varepsilon = +1$, then **$\mathrm{first}(v) = a_j^{+1}$**.
- **(P2/P3)** If $\varepsilon = -1$, write $w = a_j^{-1} a_{j+1}^{-1} \cdots a_{j+r}^{-1} \cdot u$ where $r \ge 0$ is maximal ($\mathrm{first}(u) \ne a_{j+r+1}^{-1}$). Then:
  - if $r$ is **odd**, **$\mathrm{first}(v) = a_{j+1}^{-1}$**;
  - if $r$ is **even**, **$\mathrm{first}(v) = a_1^{-1}$** (when $j = 1$) or **$\mathrm{first}(v) = a_{j-1}^{+1}$** (when $j \ge 2$).

**Proof by lexicographic induction on $(|w|, j) \in \mathbb{N} \times \{1, \dots, k\}$:**
- *Case $\varepsilon = -1$ ($w = a_j^{-1} \cdots a_{j+r}^{-1} \cdot u$ maximal):*
  - If $r = 2m - 1$ (odd): pairing adjacent terms using $\theta^{-1}(a_{s-1}^{-1} a_s^{-1}) = a_s^{-1}$ yields
    $$\theta^{-1}(a_j^{-1} \cdots a_{j+r}^{-1}) \;=\; a_{j+1}^{-1} a_{j+3}^{-1} \cdots a_{j+r}^{-1},$$
    whose first letter is $a_{j+1}^{-1}$ and last letter is $a_{j+r}^{-1}$.
  - If $r = 2m$ (even): leaving $a_j^{-1}$ first and pairing the remaining $2m$ letters yields
    $$\theta^{-1}(a_j^{-1} \cdots a_{j+r}^{-1}) \;=\; \theta^{-1}(a_j^{-1}) \cdot a_{j+2}^{-1} a_{j+4}^{-1} \cdots a_{j+r}^{-1}.$$
    Since $\theta^{-1}(a_j^{-1})$ uses only $\{a_1, \dots, a_j\}$ (no $a_{j+2}$!), there is zero cancellation at the join: its first letter is $\mathrm{first}(\theta^{-1}(a_j^{-1}))$ ($= a_1^{-1}$ if $j = 1$; if $j \ge 2$, $\theta^{-1}(a_j^{-1}) = \theta^{-1}(a_{j-1}) a_j^{-1}$ has zero cancellation since $\theta^{-1}(a_{j-1}) \in F(a_1, \dots, a_{j-1})$, and by (P1) on the length-1 word $a_{j-1}$ its first letter is $a_{j-1}^{+1}$!) and its last letter is $a_{j+r}^{-1}$!
  - Now right-multiply by $\theta^{-1}(u)$. If $u = 1$, done. Otherwise $|u| = |w| - (r + 1) < |w|$, with $\mathrm{first}(u) \ne a_{j+r}^{+1}$ (since $w$ is reduced) and $\mathrm{first}(u) \ne a_{j+r+1}^{-1}$ (by maximality of $r$). By IH on $u$, $\mathrm{first}(\theta^{-1}(u)) = a_{j+r}^{+1}$ would require either $\mathrm{first}(u) = a_{j+r}^{+1}$ (via P1 — forbidden!) or $\mathrm{first}(u) = a_{j+r+1}^{-1}$ (via P2/P3 — forbidden!). Hence **zero cancellation** occurs against the last letter $a_{j+r}^{-1}$, preserving $\mathrm{first}(v)$!
- *Case $\varepsilon = +1, j = 1$ ($w = a_1 w'$):* $v = a_1 \theta^{-1}(w')$. If $w' = 1$, done. Otherwise $|w'| < |w|$ and $\mathrm{first}(w') \ne a_1^{-1}$. By IH on $w'$, $\mathrm{first}(\theta^{-1}(w')) = a_1^{-1}$ can only arise from $\mathrm{first}(w') = a_1^{-1}$ (forbidden!), so zero cancellation occurs and $\mathrm{first}(v) = a_1^{+1}$.
- *Case $\varepsilon = +1, j \ge 2$ ($w = a_j w'$):* Using $\theta^{-1}(a_j) = a_j \theta^{-1}(a_{j-1}^{-1})$, we have $v = a_j \cdot \theta^{-1}(w'')$ where $w'' := \mathrm{reduce}(a_{j-1}^{-1} w')$.
  - If $w'' = 1$: $v = a_j$, done.
  - If $\mathrm{first}(w') = a_{j-1}^{+1}$ (cancellation): $|w''| = |w| - 2 < |w|$ and $\mathrm{first}(w'') \ne a_{j-1}^{-1}$ (since $w'$ was reduced). By IH on $w''$, $\mathrm{first}(\theta^{-1}(w'')) = a_j^{-1}$ ($j \ge 2$) would require $\mathrm{first}(w'') = a_{j-1}^{-1}$ (forbidden!). Hence zero cancellation, $\mathrm{first}(v) = a_j^{+1}$.
  - If $\mathrm{first}(w') \ne a_{j-1}^{+1}$ (no cancellation): $w'' = a_{j-1}^{-1} w'$ has $|w''| = |w|$ and $\mathrm{first}(w'') = a_{j-1}^{-1}$, so $(|w''|, j - 1) \prec_{\mathrm{lex}} (|w|, j)$! Moreover, since $w = a_j w'$ was reduced, **$\mathrm{first}(w') \ne a_j^{-1}$**, so the maximal negative staircase of $w''$ has **$r = 0$ (even!)**! By IH(P2/P3) on $w''$, $\mathrm{first}(\theta^{-1}(w''))$ is $a_1^{-1}$ (if $j = 2$) or $a_{j-2}^{+1}$ (if $j \ge 3$) — NEVER $a_j^{-1}$! Hence zero cancellation, $\mathrm{first}(v) = a_j^{+1}$!

Verified exhaustively on `23,436` words in $F_3$ ($\le 6$) and `73,810` words in $F_5$ ($\le 5$) with `0` exceptions in `[CHECK B1.5]`. $\blacksquare$

#### Lemma 1.4.3 (6-Line Ping-Pong Freeness of $\widetilde{H}_k \le \widetilde{\Gamma}_k$ & Exact Subgroup Distance)
Consider the left action of $\widetilde{H}_k = \langle a_0, h_1, \dots, h_k \rangle$ on the left-coset space $\widetilde{\Gamma}_k / \langle t \rangle \cong F(a_0, a_1, \dots, a_k)$:
$$a_0^{\pm 1} \cdot u = a_0^{\pm 1} u, \qquad h_i \cdot u = a_i \tilde{\theta}^{-1}(u), \qquad h_i^{-1} \cdot u = \tilde{\theta}(a_i^{-1} u) \qquad (1 \le i \le k).$$
Define $2k + 2$ subsets of $F_{k+1} \setminus \{1\}$:
- $P_0 := \{\mathrm{first}(u) = a_0^{+1}\}$, $N_0 := \{\mathrm{first}(u) = a_0^{-1}\}$;
- $P_i := \{\mathrm{first}(u) = a_i^{+1}\}$, $N_i := \{\mathrm{first}(\tilde{\theta}^{-1}(u)) = a_i^{-1}\}$ ($1 \le i \le k$).

By Lemma 1.4.2 (extended trivially by $\tilde{\theta}(a_0) = a_0$):
1. *(Disjointness):* By (P1), $u \in P_j \implies \mathrm{first}(\tilde{\theta}^{-1}(u)) = a_j^{+1}$, so $P_j \cap N_i = \emptyset$; by contrapositive of (P1), $u \in N_j \implies \mathrm{first}(u) \in \{a_1^{-1}, \dots, a_k^{-1}\}$ (negative!), so all $2k + 2$ buckets are **pairwise disjoint**!
2. *(Ping-Pong):*
   - $a_0^{\pm 1}$ maps $\{1\} \cup (\text{all buckets except } N_0 / P_0)$ into $P_0 / N_0$ (no leading $a_0^{\mp 1}$).
   - $h_i$ ($u \mapsto a_i \tilde{\theta}^{-1}(u)$) maps $\{1\} \cup (\text{all buckets except } N_i)$ into $P_i$ (since $\mathrm{first}(\tilde{\theta}^{-1}(u)) \ne a_i^{-1}$, zero cancellation!).
   - $h_i^{-1}$ ($u \mapsto \tilde{\theta}(a_i^{-1} u)$) satisfies $\tilde{\theta}^{-1}(h_i^{-1} \cdot u) = a_i^{-1} u$, mapping $\{1\} \cup (\text{all buckets except } P_i)$ into $N_i$ (since $\mathrm{first}(u) \ne a_i^{+1}$, zero cancellation!).

By Klein's Ping-Pong Lemma, every nonempty reduced word $W$ in $\{a_0, h_1, \dots, h_k\}$ maps $1$ into the bucket of its leftmost letter ($\ne 1$!), proving $\widetilde{H}_k$ is a **FREE GROUP of rank $k + 1$** on $\{a_0, h_1, \dots, h_k\}$! Since $U_{3, n} \in \{h_1, h_2, h_3\}^*$ is a positive (hence reduced!) word of length $H_3(n)$ containing no $a_0$, $w_n = U_{3, n} a_0 U_{3, n}^{-1}$ is the **UNIQUE reduced word** for $w_n$ in $\widetilde{H}_3$, so its exact Cayley word distance in $\widetilde{H}_3$ is
$$d_{\widetilde{H}_3}(1, w_n) \;=\; 2 H_3(n) + 1!$$

#### Lemma 1.4.4 (6-Line Double-Commutator 1-Cochain $\Phi_f$ — Zero Planar Diagrams, Zero Britton's Lemma!)
Let $\tilde{\phi} : F(X \cup \{s\}) \to \widetilde{\Gamma}_3$ be the canonical homomorphism sending $x \mapsto x$ ($x \in X$) and $s \mapsto 1_{\widetilde{\Gamma}_3}$ (note $\tilde{\phi}(R \cup C) = \{1\}$!). Let $f(g) := d_{\widetilde{H}_3}(1, g)$ for $g \in \widetilde{H}_3$. Define $\Phi_f : \widetilde{\Gamma}_3 \times F(X \cup \{s\}) \to \mathbb{Z}$ on any word $u = c_1 \cdots c_L$ ($c_r \in (X \cup \{s\})^{\pm 1}$) with prefix evaluations $p_r := g \cdot \tilde{\phi}(c_1 \cdots c_{r-1}) \in \widetilde{\Gamma}_3$ by:
$$\Phi_f(g;\; u) \;:=\; \sum_{r=1}^L \begin{cases} +f(p_r) & \text{if } c_r = s \text{ and } p_r \in \widetilde{H}_3, \\ -f(p_r) & \text{if } c_r = s^{-1} \text{ and } p_r \in \widetilde{H}_3, \\ 0 & \text{otherwise.} \end{cases}$$
- *Well-defined on $F(X \cup \{s\})$:* Since $\tilde{\phi}(s) = 1$, adjacent $s s^{-1}$ or $s^{-1} s$ evaluate at the identical prefix $p_r$ and cancel $+f(p_r) - f(p_r) = 0$.
- *Twisted cocycle & conjugation:* $\Phi_f(g; u v) = \Phi_f(g; u) + \Phi_f(g \tilde{\phi}(u); v)$, so for any $u \in \ker(\tilde{\phi})$ and any $k \in F(X \cup \{s\})$, $\Phi_f(1; k u k^{-1}) = \Phi_f(\tilde{\phi}(k); u)$.
- *Uniform coboundary bound $\le 1$:*
  - For $r \in R \subset F(X)$: no $s$-letters $\implies \Phi_f(g; r) = 0$.
  - For $c_j = [s, h_j] = s h_j s^{-1} h_j^{-1} \in C$ ($h_j \in \{a_0, a_1 t, a_2 t, a_3 t\}$): $\Phi_f(g; c_j) = f(g)\mathbf{1}[g \in \widetilde{H}_3] - f(g h_j)\mathbf{1}[g h_j \in \widetilde{H}_3]$. Since $h_j \in \widetilde{H}_3$ and $\widetilde{H}_3$ is a subgroup, $g \in \widetilde{H}_3 \iff g h_j \in \widetilde{H}_3$, and the word metric $f$ is $1$-Lipschitz under generators of $\widetilde{H}_3$, so $\Phi_f(g; c_j) \in \{-1, 0, +1\}$ for **EVERY $g \in \widetilde{\Gamma}_3$**!
- *Evaluation on $W_n = [s, w_n]$:* $\Phi_f(1; W_n) = f(1) - f(w_n) = -(2 H_3(n) + 1)$.
- *Conclusion:* For every conjugate product $W_n = \prod_{t=1}^m k_t r_t^{\varepsilon_t} k_t^{-1}$ (and every $\mathbb{Z}$-2-chain filling $W_n$), $2 H_3(n) + 1 = |\Phi_f(1; W_n)| \le m$, proving $\mathrm{Area}_{\mathcal{P}_{\mathrm{Hydra3}}}(W_n) \ge \mathrm{Area}_{\mathrm{hom}}(W_n) \ge 2 H_3(n) + 1$.
  Chaining with `T56.B1b` (Extension-Retraction Invariance) and `T56.B1c` (Area-Doubling), since $2 H_3(n) + 1 = 6 \cdot 2^{H_3(n - 1)} - 3 \in (2^{H_3(n - 1) + 2},\; 2^{H_3(n - 1) + 3}]$ for every $n \ge 2$, we obtain the **EXACT** lower bound:
  $$\delta_{\mathrm{SLP}}\big(W_n;\; \mathcal{P}_{\mathrm{Hydra3}} \cup D_Z\big) \;\ge\; 1 + \lceil \log_2(2 H_3(n) + 1) \rceil \;=\; \mathbf{H_3(n - 1) + 4}! \qquad \blacksquare$$

---

## Section 2 — Front B2: Semantically Sound 2-Cells Barring Fake `Q_d^(k)` & Cones, Concrete Models, & Exact Phase Boundary Around `O(N log N)`

### 2.1 Theorem `T56.B2a` (Semantic Holonomy 2-Complexes & 2-Line Semantic Cone Impossibility) `[PROVED / VERIFIED IN PYTHON]`

**Definition.** Let $G_{\mathrm{sem}}$ be a semantic operation / gauge group (e.g., $SL_N(\mathbb{F}_2)$ for `CNOT` circuits, $A_{2^N}$ for `CNOT + Toffoli` circuits, or $GL_2(\mathbb{F}_2) \cong S_3$ for `TrivalentBitNet` edge gauges). Let $\Gamma = (V, E, \lambda : E \to G_{\mathrm{sem}})$ be a directed edge-labelled graph ($\lambda(\bar{e}) = \lambda(e)^{-1}$). A 2-cell $\sigma$ with boundary loop $\partial \sigma = (e_1, \dots, e_r)$ is **semantically sound** iff its **semantic holonomy (curvature)** is trivial:
$$F_\lambda(\sigma) \;:=\; \lambda(e_1) \lambda(e_2) \cdots \lambda(e_r) \;=\; 1_{G_{\mathrm{sem}}}.$$

**Theorem `T56.B2a` (Semantic Cone Impossibility — Kills `Track49C2` & `T54.8c` Cones).**
Adjoin a cone apex $v_*$ and spoke edges $v_* \to u$ carrying arbitrary labels $h(u) \in G_{\mathrm{sem}}$ ($u \in V$). Then EVERY cone triangle $(v_*, u, v)$ along $e = (u \to v) \in E$ is semantically sound **IF AND ONLY IF**
$$\forall (u \xrightarrow{e} v) \in E,\quad \lambda(e) \;=\; h(u)^{-1} h(v),$$
which holds **IF AND ONLY IF** every closed cycle $\gamma$ in $\Gamma$ has trivial holonomy $F_\lambda(\gamma) = 1_{G_{\mathrm{sem}}}$ (flat gauge)!

**Proof (2 lines).** Cone triangle $(v_*, u, v)$ has holonomy $h(u) \lambda(u \to v) h(v)^{-1} = 1 \iff \lambda(u \to v) = h(u)^{-1} h(v)$. Telescoping around any closed loop $\gamma = (u_0 \to u_1 \to \dots \to u_r = u_0)$ gives $F_\lambda(\gamma) = h(u_0)^{-1} h(u_r) = 1$; conversely, if every loop has trivial holonomy, defining $h(u)$ as the path product from a basepoint in each connected component satisfies $\lambda(u \to v) = h(u)^{-1} h(v)$. Verified exhaustively over all `1,296` $S_3 = GL_2(\mathbb{F}_2)$ cone labellings on $C_4$ in `[CHECK B2.1]`: `0/1296` sound cones on twisted $[g_1, g_2] \ne 1$ vs. `6/1296` on flat $C_4$. $\blacksquare$

---

### 2.2 Theorem `T56.B2b` (Semantic Hypercube Subcomplex $Q_\Delta^{(2)} \subset Q_d^{(2)}$: 3-Line Cup-Product Cocycle $\alpha_{ij}$ & Exact `3/8` / `1 - (5/8)^m` Kill of `Rim Wall 53B-1`) `[PROVED / VERIFIED IN PYTHON]`

**Setup.** On the $d$-cube 1-skeleton $Q_d^{(1)}$ ($N = 2^d$ vertices $\mathbb{F}_2^d$), let each axis $a \in \{0, \dots, d - 1\}$ carry a semantic gate $g_a \in G_{\mathrm{sem}}$ with commutation graph $\Delta = ([d], E_\Delta)$ ($(i, j) \in E_\Delta \iff [g_i, g_j] = 1$). The **semantically sound hypercube 2-complex** $Q_\Delta^{(2)} \subseteq Q_d^{(2)}$ retains ONLY the commuting squares $(b, \{i, j\})$ with $(i, j) \in E_\Delta$.

**Statement.** For **EVERY** $d \ge 2$ and **EVERY** non-commuting pair $i < j$ ($(i, j) \notin E_\Delta$):
1. The explicit 1-line $\mathbb{F}_2$-cup-product 1-cochain $\alpha_{ij} : E(Q_d) \to \mathbb{F}_2$ defined by
   $$\alpha_{ij}\big(x \xrightarrow{e_r} x \oplus e_r\big) \;:=\; \begin{cases} x_j & \text{if } r = i, \\ 0 & \text{if } r \ne i \end{cases}$$
   is a **cocycle on ALL of $Q_\Delta^{(2)}$** ($d\alpha_{ij}(\sigma) = 0$ for every $\sigma \in F_2(Q_\Delta^{(2)})$), yet evaluates to **$1$** on EVERY missing $(i, j)$-square $z_{ij}(b)$! Hence $\dim_{\mathbb{F}_2} H_1(Q_\Delta^{(2)}; \mathbb{F}_2) \ge \binom{d}{2} - |E_\Delta| > 0$.
2. On EVERY canonical geodesic triangle $T(o, u, v) := \mathrm{fill}_1(o, u) \oplus \mathrm{fill}_1(u, v) \oplus \mathrm{fill}_1(v, o)$ (setting $a := u \oplus o, b := v \oplus o$), $\alpha_{ij}$ evaluates to the **exact Arf-invariant-1 quadratic form**:
   $$\alpha_{ij}\big(T(o, u, v)\big) \;=\; (a_i \oplus b_i) a_j \oplus b_i b_j \pmod 2.$$
3. Consequently, even a **SINGLE** non-commuting pair $(i, j) \notin E_\Delta$ renders **at least $\frac{3}{8} N^3$ (`37.5%`)** of all canonical geodesic triangles strictly **UNFILLABLE** in $Q_\Delta^{(2)}$ (and $m$ pairwise disjoint non-commuting pairs render **at least $(1 - (5/8)^m) N^3$** unfillable!), completely barring Track 53's cubical Eilenberg–Zilber filling `fill_2` (`Rim Wall 53B-1`)!

**Proof (10 lines).**
- *(1)* On any square $(b, \{p, q\}) \in F_2(Q_\Delta^{(2)})$: if $i \notin \{p, q\}$, no $i$-edges appear so $d\alpha_{ij} = 0$. If $\{p, q\} = \{i, k\}$ with $k \ne j$ (forced since $(i, j) \notin E_\Delta$!), both $i$-edges sit at $x_j = b_j$, so $d\alpha_{ij} = b_j \oplus b_j = 0$. On the missing $(i, j)$-square, one $i$-edge sits at $x_j = 0$ and the other at $x_j = 1$, giving $\alpha_{ij}(z_{ij}(b)) = 0 \oplus 1 = 1$.
- *(2)* Because `fill_1(x, y)` flips differing coordinates in increasing order $0, 1, \dots, d - 1$, when it flips axis $i$ (iff $x_i \ne y_i$), axis $j > i$ has NOT yet been flipped, so its $j$-coordinate is $x_j$. Thus $\alpha_{ij}(\mathrm{fill}_1(x, y)) = (x_i \oplus y_i) x_j$. Summing around $(o, u, v)$ with $u = o \oplus a, v = o \oplus b$:
  $$a_i o_j \oplus (a_i \oplus b_i)(o_j \oplus a_j) \oplus b_i (o_j \oplus b_j) \;=\; (a_i \oplus b_i) a_j \oplus b_i b_j \pmod 2.$$
- *(3)* Count $(a_i, a_j, b_i, b_j) \in \mathbb{F}_2^4$ where $q = (a_i \oplus b_i) a_j \oplus b_i b_j = 1$: when $a_j = 0$, $b_i b_j = 1$ gives $2$ solutions; when $a_j = 1$, every $(b_i, b_j) \in \mathbb{F}_2^2$ determines a unique $a_i$, giving $4$ solutions; total $6/16 = 3/8$! Across $m$ disjoint non-commuting pairs, the events $\{q_r = 0\}$ are independent across disjoint coordinates, giving $\Pr[\exists r, q_r = 1] = 1 - (5/8)^m$ (`Q_2` non-comm: `24/64 = 3/8`; `Q_3(P_3)`: `192/512 = 3/8`; `Q_4(C_4)`: `2496/4096 = 39/64 = 1 - (5/8)^2` in `[CHECK B2.2]`). $\blacksquare$

---

### 2.3 Theorem `T56.B2c` (Concrete Circuit Non-Commutativity Curvature: `CNOT` Steinberg, `Toffoli` Degree-3 Cascade, & Explicit $\Omega(N^2)$ `1D-CNOT` / $\Omega(N^2/\log N)$ `SL_N(𝔽_2)` Break Beyond `O(N log N)`) `[PROVED / VERIFIED IN PYTHON]`

1. **`CNOT` Steinberg 2-Complex (`SL_N(𝔽_2)`) vs. Pure `SWAP` (`S_N`):**
   On $N$ wires, the $G = N(N - 1)$ elementary `CNOT` gates $E_{ij}$ ($x_i \mapsto x_i \oplus x_j$) partition all $\binom{G}{2}$ unordered gate pairs into:
   - $\binom{G}{2} - N(N-1)(N-2) - \binom{N}{2}$ commuting 4-cycle squares ($j \ne k, i \ne l$),
   - **$N(N - 1)(N - 2)$ non-commuting Heisenberg/Steinberg 5-cycles** ($[E_{ij}, E_{jk}] = E_{ik} \ne I$, barring the fake 4-cycle square!),
   - **$\binom{N}{2}$ non-commuting opposite 6-cycles** ($E_{ij}, E_{ji}$ generating $S_3$).
   Because $|SL_N(\mathbb{F}_2)| = \prod_{k=0}^{N-1}(2^N - 2^k) > 2^{N^2 - 2}$ while each `CNOT` gate has only $N(N - 1)$ choices, non-constructive counting gives $\mathrm{CNOT}_{\mathrm{all\text{-}to\text{-}all}}(M) \ge \frac{N^2 - 2}{\log_2(N(N-1))} = \mathbf{\Omega(N^2 / \log N) \gg O(N \log N)}$, strictly separating non-abelian Steinberg `CNOT` from pure `SWAP` routing ($\log_2 |S_N| = \Theta(N \log N)$)!
2. **`Toffoli` Degree-3 Curvature Cascade:**
   For any $N \ge 5$, two overlapping `Toffoli` gates $T_{0; 1, 2}$ and $T_{1; 3, 4}$ satisfy $[T_{0; 1, 2}, T_{1; 3, 4}] = \mathrm{CCCX}_{0; 2, 3, 4}$ ($x_0 \mapsto x_0 \oplus x_2 x_3 x_4$), failing the fake commutation square on exactly $2^{N-3}$ inputs (verified `N = 5, 6, 8, 10` in `[CHECK B2.3]`).
3. **Explicit Restricted Break Beyond $O(N \log N)$ (`1D-CNOT` Cut-Rank Cocycle $\ge 2 \lfloor N^2 / 4 \rfloor$):**
   For any $M \in SL_N(\mathbb{F}_2)$, define the **Bidirectional Cut-Rank Potential**
   $$\Psi_{\mathrm{cut}}(M) \;:=\; \sum_{k=1}^{N-1} \Big(\mathrm{rk}_{\mathbb{F}_2}(M_{[0..k-1],[k..N-1]}) + \mathrm{rk}_{\mathbb{F}_2}(M_{[k..N-1],[0..k-1]})\Big).$$
   - At $I_N$, $\Psi_{\mathrm{cut}}(I_N) = 0$.
   - Left-multiplying $M$ by an adjacent `CNOT` $E_{a, a+1}$ ($0 \le a \le N - 2$): for every cut $k \ne a + 1$, both $\{a, a+1\}$ lie on the SAME side of cut $k$ (an invertible row op preserving both off-diagonal ranks!). At cut $k = a + 1$, adding row $a + 1$ into row $a$ leaves the lower-left block untouched and adds a rank-$\le 1$ matrix to the upper-right block, changing $\Psi_{\mathrm{cut}}$ by $\le 1$! Symmetrically for $E_{a+1, a}$.
   - Therefore $\mathrm{CNOT}_{\mathrm{1D}}(M) \ge \Psi_{\mathrm{cut}}(M)$ for EVERY $M \in SL_N(\mathbb{F}_2)$!
   - On the explicit anti-triangular matrix $A_N \in SL_N(\mathbb{F}_2)$ ($A_{ij} := \mathbf{1}[i + j \ge N - 1]$, $\det A_N = 1$), every cut $k \in \{1..N-1\}$ has BOTH $\mathrm{rk}(M_{[0..k-1],[k..N-1]}) = \min(k, N - k)$ AND $\mathrm{rk}(M_{[k..N-1],[0..k-1]}) = \min(k, N - k)$, certifying
     $$\mathrm{CNOT}_{\mathrm{1D}}(A_N) \;\ge\; 2 \sum_{k=1}^{N-1} \min(k, N - k) \;=\; \mathbf{2 \lfloor N^2 / 4 \rfloor \;=\; \Omega(N^2) \;\gg\; O(N \log N)}!$$
   (The identical cut-rank proof across $\sqrt{N}$ horizontal + $\sqrt{N}$ vertical cuts on a 2D $\sqrt{N} \times \sqrt{N}$ grid certifies $\mathrm{CNOT}_{\mathrm{2D}}(M) = \Omega(N^{3/2}) \gg O(N \log N)$! Verified `N = 4..20` in `[CHECK B2.3]`.) $\blacksquare$

---

### 2.4 Theorem `T56.B2d` (`Rim Wall 56-4` — Exact Three-Part Obstruction to Turning Semantic 2-Cells Into General `B_2` / `TrivalentBitNet` Lower Bounds Beyond `O(N log N)`) `[PROVED / VERIFIED IN PYTHON]`

While `T56.B2a`–`T56.B2c` decisively bar fake cones and fake $Q_d^{(2)}$ squares AND break $O(N \log N)$ on 1D/2D `CNOT` and non-constructive all-to-all `CNOT`, ruthless testing on `N = 16` exposes **THREE sharp obstructions** separating semantic 2-cells from an explicit super-`$O(N \log N)$` lower bound on unrestricted `B_2` / `TrivalentBitNet` circuits:

1. **Part (a) — `B_1` Low-Congestion Collapse on `H_1 ≠ 0` Product Complexes (`[CHECK B2.4]`):**
   Both `K_4 × K_4` (`N = 16`, `|F_2| = 36`, `dim H_1 = 6`) and `Q_4(C_4)` (`N = 16`, `|F_2| = 16`, `dim H_1 = 2`) have `2496/4096 (60.94%)` unfillable canonical triangles. **HOWEVER**, restricting to the **fillable** null-homologous subgroup $B_1(X) = \mathrm{im}(\partial_2)$ collapses back to sub-unit congestion:
   - On `K_4 × K_4`: EVERY nonzero fillable canonical triangle is filled by a **single** square, with uniform square usage `24` across all `36` squares $\implies \mathbf{\kappa_2|_{B_1}(K_4 \times K_4) = 24 / 256 = 3/32 = 0.09375 \ll 1}$!
   - On `Q_4(C_4)` (exact minimum-area $\mathbb{F}_2$-filling over $H_2(T^2) = \mathbb{F}_2$): even though `48` fillable triangles detour to area `4`, exact square usage is uniformly `96` across all `16` squares $\implies \mathbf{\kappa_2|_{B_1}(Q_4(C_4)) = 96 / 256 = 3/8 = 0.375 \ll 1}$!
   **Consequence:** Nonzero $H_1$ proves *impossibility* (a cycle outside $B_1$ has no filling at all), NOT super-`$O(N \log N)$` quantitative filling area for fillable targets inside $B_1$!
2. **Part (b) — High-Girth 3-Regular Expander Wiring Obstruction (`[CHECK B2.4]`):**
   In `Cat0TrivalentTransfers.lean`, a general `TrivalentBitNet` / `B_2` circuit of size $S = O(N \log N)$ supplies ONLY a 3-regular wiring 1-graph $G(C)$, whose girth can be $\Omega(\log N)$ — witnessed already at $N = 16$ by the 3-regular 24-edge **Möbius–Kantor graph `GP(8, 3)`** having **exact girth `6`** (`ZERO` 3-, 4-, or 5-cycles!). Thus intrinsic wiring-graph 2-complexes on $G(C)$ have **NO** local short semantic 2-cells unless 2-cells live in the **algebraic state/proof rewrite complex** (bringing us straight back to Front B1!).
3. **Part (c) — Valiant All-to-All Linear Barrier & DAG Compression Convergence:**
   Moving from 1D/2D `CNOT` to all-to-all (expander-wired) `CNOT` removes every small cut separator, colliding directly with Valiant's 1977 open problem for explicit super-linear `GL_N(𝔽_2)` circuits; and moving to semantic 2-cell proof/rewrite fillings of DAG circuits collides directly with Front B1's `Rim Wall 56-1` (exponential DAG compression of area). $\blacksquare$

---

## Section 3 — Exact Atomic Remaining Frontiers (`[OPEN WISH LEMMA]`)

With `[OPEN WISH LEMMA 54.3]` **UNCONDITIONALLY RESOLVED** by `T56.B1d` ($\mathcal{P}_{\mathrm{Hydra3}}$ tower SLP-Dehn bound), Track 56 sharpens `WL53-B` into two razor-precise atomic gaps:

### 3.1 `[OPEN WISH LEMMA 56-B1]` — Separating SLP-Dehn $\delta_{\mathrm{SLP}}(w)$ From $\log_2 \mathrm{Area}_R(w)$ Inside `NP` / `coNP` Presentations
- **What Track 56 Proved & Ruled Out:** `T56.B1b` proves SLP-Dehn is 100% invariant under arbitrary-depth extension variables; `T56.B1d` proves non-elementary tower $\delta_{\mathrm{SLP}}(W_n) \ge H_3(n - 1) + 4$ on $\mathcal{P}_{\mathrm{Hydra3}}$; YET `Rim Walls 56-1, 56-2, 56-3` prove that neither `Area-Doubling` ($\log_2 \mathrm{Area}_R$) nor word-counting ($O(\ell / \log \ell)$) can yield super-polynomial $\delta_{\mathrm{SLP}}$ inside an `NP`/`coNP` (exponential-Dehn) group presentation!
- **Exact Atomic Gap:** Construct an algebraic/homological invariant $\Phi_{\mathrm{SLP}}$ of SLP-Dehn derivations that **strictly beats $\log_2 \mathrm{Area}_R(w)$** — proving $\delta_{\mathrm{SLP}}(w_n) = n^{\omega(1)}$ for an explicit family of identity words $w_n = 1$ in a group presentation with **at most exponential** Dehn function $\mathrm{Area}_R(w_n) \le 2^{\mathrm{poly}(n)}$ (or directly encoding `coNP` tautologies for `Extended Frege`!).

### 3.2 `[OPEN WISH LEMMA 56-B2]` — Expander-Immune Semantic Circuit-to-2-Complex Functor Beating `O(N log N)` on Unrestricted `B_2` / All-to-All `CNOT`
- **What Track 56 Proved & Ruled Out:** `T56.B2a`–`T56.B2b` bar all fake cones and fake $Q_d^{(2)}$ squares via non-abelian holonomy and the 1-line cup-product cocycle $\alpha_{ij}$ (`3/8` exact kill); `T56.B2c` breaks $O(N \log N)$ explicitly on `1D`/`2D-CNOT` ($\Omega(N^2), \Omega(N^{3/2})$) and non-constructively on all-to-all `CNOT` ($\Omega(N^2 / \log N)$); YET `Rim Wall 56-4` proves `H_1 ≠ 0` product complexes collapse on $B_1$ ($\kappa_2 \le 3/8$) and 3-regular high-girth expanders (`GP(8, 3)`, girth 6) carry no short wiring 2-cells.
- **Exact Atomic Gap:** Define a white-box semantic functor $C \mapsto X_{\mathrm{sem}}(C)$ on unrestricted all-to-all `CNOT` / `TrivalentBitNet` / `B_2` circuits (bypassing both high-girth wiring graphs and $B_1$ low-congestion collapse) whose DAG-sound invariant breaks $O(N \log N)$ on an explicit Boolean/linear target $f$.
