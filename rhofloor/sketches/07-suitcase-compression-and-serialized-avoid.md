# Sketch 07 — The Suitcase Compression & Serialized Anti-Printer Laws *(Single-Curve Tensor Folding, GLV Cohn–Umans TPP Packing & Step-by-Step Bit-Freezing `Avoid`)*

- **Status:** `TESTING` (Eraser Test #5 implemented in [`tools/rhofloor-miner/src/compress_eraser.rs`](../tools/rhofloor-miner/src/compress_eraser.rs); empirical log in [`compress-eraser-results.md`](compress-eraser-results.md))
- **Target Barriers:**
  1. **Sketch 7A (Suitcase Compression):** Does a **single** elliptic curve's arithmetic — its 3-way addition/scalar-mul tensors, sequential scalar-mul MPS/Tensor-Train chains, and its own **non-abelian GLV semidirect product** $G_{\text{GLV}} = E_p \rtimes \mu_6$ — exhibit compressible tensor-network structure or nontrivial Cohn–Umans matrix-multiplication packing?
  2. **Sketch 7B (Serialized Anti-Printer):** Can Range Avoidance (`Avoid`) for weak circuit "printers" $G : \{0,1\}^m \to \{0,1\}^N$ ($N > m$) be **serialized bit-by-bit** so the surviving dial set collapses to $\emptyset$ early ($S_{k^*} = \emptyset$) — and where is the exact complexity boundary between poly-time algebraic freezing and `#SAT`-hard nonlinear barriers?
- **Grand-Sketch Anchors:**
  - **OpenAI (Nov 24, 2026), $\omega = \frac{9}{4}$** (*"The Matrix Multiplication Exponent Is Nine Fourths"*): tensor-network compression by contradiction + our formalized [`BitTensorGauge.lean`](../RhoFloor/BitTensorGauge.lean).
  - **Cohn–Umans (2003) & Cohn–Kleinberg–Szegedy–Umans (2005):** Group-theoretic matrix multiplication via the **Triple Product Property (TPP)** in non-abelian group algebras $\mathbb{C}[G]$.
  - **Korten (2021), Ren–Santhanam–Wang (2022), Chen–Li (2024) + Ryan Williams's Algorithmic Method:** `Avoid` $\leftrightarrow$ explicit circuit lower bounds + `#SAT`/`CAPP` $\to$ non-natural lower bounds ([`RangeAvoidanceDeepFloor.lean`](../RhoFloor/RangeAvoidanceDeepFloor.lean), [`WilliamsAlgorithmicFloor.lean`](../RhoFloor/WilliamsAlgorithmicFloor.lean)).

---

## PART A — Sketch 7A: *"Make the Curve Circuit Compress!"* (Single-Curve Group-Algebra & Tensor-Network Folding)

### 1A. Intuition

In [Sketch 03](03-curve-tensor-compression.md) and [`eraser-results.md`](eraser-results.md), we established two sharp facts:
- Raw $\mathbb{F}_2$ flattening ranks of $T_{\text{chord}}$ and $T_{\text{add}}$ are trivially $|G|$ for *every* group (so Sketch 03B was `ERASED`).
- Variable-base $(k, P) \mapsto k\cdot P$ has maximal per-key bit-routing entropy (`99.5%`), motivating a **batch** $m$-point routing bound in `BitTensorGauge.lean` — leaving open whether a **single curve** (not an $N$-point batch!) has hidden **low-bond-dimension tensor-network (MPS/TT) compressibility** or **non-abelian Cohn–Umans group-algebra packing** via `secp256k1`'s special GLV endomorphism!

Push the question to its extreme: **try to make a single curve compress!** Look at three progressively sharper lenses:

1. **Lens 1 — Exact 3-Mode Singular Spectra & $\varepsilon$-Approximate Ranks of Curve Arithmetic Tensors:**
   Even when exact $\mathbb{F}_2$ or $\mathbb{R}$ rank is full, a tensor network only needs **approximate** low rank (fast singular-value decay / low von Neumann entanglement entropy $S_{\text{vN}}$) to compress into a tiny suitcase!
   Form the spin-encoded ($\pm 1$) bit-projected 3-tensors over canonical $x$-coordinates $X = \{x_0 < \dots < x_{|X|-1}\}$ (canonical low-$y$ point $P_i = (x_i, y_{\min}(x_i))$):
   - **Addition 3-tensors:**
     - One-hot LSB addition tensor $T_{\text{bit}} \in \{0,1\}^{|X| \times |X| \times 2}$ with $T_{\text{bit}}[i, j, b] = \mathbf{1}[\text{bit}_0(x(P_i + P_j)) = b]$.
     - Full multi-bit spin addition tensor $T_{\text{add}} \in \{0, \pm 1\}^{|X| \times |X| \times b}$ with $T_{\text{add}}[i, j, t] = (-1)^{\text{bit}_t(x(P_i + P_j))}$ (and $0$ at $\mathcal{O}$).
   - **Scalar-multiplication 3-tensor:**
     - $M_{\text{bit}} \in \{\pm 1\}^{|X| \times |X| \times b}$ with $M_{\text{bit}}[k, j, t] = (-1)^{\text{bit}_t(x(k \cdot P_j))}$ for $k \in \{1, \dots, |X|\}$ (noting that full $k \in \{1, \dots, n-1\}$ has exact $2\times$ mode-1 folding from $x((n-k)P) = x(kP)$).
   For every mode-$r$ flattening $M_{(r)}$ with singular values $\sigma_1 \ge \dots \ge \sigma_m \ge 0$, measure:
   - Exact real rank $\operatorname{rank}_{\mathbb{R}}$,
   - Normalized Schmidt weights $p_i = \sigma_i^2 / \|M\|_F^2$, **von Neumann entanglement entropy** $S_{\text{vN}} = -\sum_i p_i \log_2 p_i$, and **effective bond dimension** $\chi_{\text{eff}} = 2^{S_{\text{vN}}}$,
   - **$\varepsilon$-approximate Frobenius bond dimension** $\chi_\varepsilon = \min\{r : \sqrt{\sum_{i>r} \sigma_i^2}/\|M\|_F \le \varepsilon\}$ at $\varepsilon \in \{10^{-2}, 10^{-4}, 10^{-6}\}$.

2. **Lens 2 — Matrix Product State (MPS / Tensor-Train) Bond Dimension Across Binary Bit Cuts & Sequential Scalar-Mul Chains $C_L$:**
   - **Binary MPS Cuts ($b = 5 \dots 11$):** Reshape $b$-bit spin truth tables of forward scalar-mul `F_LSB(k)`, `F_MSB(k)`, curve membership `isValidX(x)`, and $(b+1)$-bit ECDLP `D_LSB(x, y_0)` across **every** bit bipartition $(x_0 \dots x_{c-1} \mid x_c \dots x_{b-1})$ for $c = 1, \dots, b - 1$.
     - A single-clock pure shift $k \mapsto (k + c) \bmod p$ only propagates an $O(1)$-state carry bit across cut $c$, collapsing to **constant bond dimension $\chi \le 4$** ($S_{\text{vN}} \le 2$ bits) even at $b = 11$!
     - Does `Smooth` ($n = 2^r \cdot 3$) drop at subgroup-aligned bit cuts? Does `k1` (GLV) drop relative to `r1` or `Anom` or `RandSym`?
   - **Sequential Scalar-Mul Chain $C_L$ ($L = 2, 3$):**
     $$C_L(x_P, k_1, \dots, k_L) := (-1)^{\text{bit}_0(x(k_L \cdots k_1 \cdot P))}$$
     treated as an $(L+1)$-site Tensor Train `(x_P | k_1 | ... | k_L)`.
     - **Subtle algebraic trap flagged upfront:** Unlike an unstructured random 4-tensor `Rand4D` (whose middle cut `(x_P, k_1) | (k_2, k_3)` has maximal bond dimension $K^2$), *every* curve chain factors through the intermediate point $Q_1 = k_1 \cdot P$, structurally capping its middle-cut bond dimension at $\le |X|$! Furthermore, on **Smooth** curves ($n$ composite), non-unit scalars $k_i$ with $\gcd(k_i, n) > 1$ contract $Q_t$ into proper subgroups — potentially compressing $C_L$'s entanglement entropy below prime-order curves (`k1`, `r1`, `Anom`)! We therefore benchmark against **both** `Rand4D` (unstructured) AND `RandGroup` (group-bottlenecked random map) AND unit-only scalars $(\mathbb{Z}/n\mathbb{Z})^*$.

3. **Lens 3 — Cohn–Umans Triple Product Property (TPP) Inside the Curve's Own Symmetry Group (`E_p` vs. `E_p ⋊ μ_2` vs. GLV `E_p ⋊ μ_6`):**
   Three nonempty subsets $S, T, U \subseteq G$ satisfy the **Triple Product Property (TPP)** iff:
   $$\forall s_1, s_2 \in S,\; t_1, t_2 \in T,\; u_1, u_2 \in U:\quad (s_1 s_2^{-1})(t_1 t_2^{-1})(u_1 u_2^{-1}) = 1_G \implies s_1 = s_2 \wedge t_1 = t_2 \wedge u_1 = u_2.$$
   By Cohn–Umans (2003), any TPP triple embeds $\langle |S|, |T|, |U| \rangle$ matrix multiplication into $\mathbb{C}[G] \cong \bigoplus_\rho \mathbb{C}^{d_\rho \times d_\rho}$, yielding the exponent bound $\omega_{\text{CU}}$ solving $(|S||T||U|)^{\omega/3} = \sum_\rho d_\rho^\omega$ (and beating $\omega = 3$ requires $|S||T||U| > \sum_\rho d_\rho^3$).

   Compare the **curve's own intrinsic automorphism semidirect products**:
   - **Abelian curve group $E_p$** (order $n$, irreps $1^n$): $(s, t, u) \mapsto s + t + u$ must be injective, so **$|S||T||U| \le n = |E_p|$** (exact abelian ceiling; $\sum d_\rho^3 = n$, so $\omega_{\text{CU}} \ge 3$ always).
   - **NIST `r1` dihedral symmetry group $G_2 = E_p \rtimes \mu_2$** (order $2n$, generated by translation $+P$ and negation $-P$): for odd prime $n$, irreps are $1^2$ and $2^{(n-1)/2}$, so $\sum d_\rho^3 = 4n - 2$.
     - *Explicit coset lower bound:* Taking $S = \{0..a-1\} \times \mu_2$, $T = \{(0,1), (\delta_T, -1)\}$, $U = \{(0,1), (\delta_U, -1)\}$ with $a = \lfloor n/3 \rfloor$ ALREADY beats the abelian ceiling by $\mathbf{\frac{4}{3}\times}$: $|S||T||U| = 8 \lfloor n/3 \rfloor \approx \frac{4}{3}|G_2|$!
   - **Koblitz `k1` GLV symmetry group $G_{\text{GLV}} = E_p \rtimes \mu_6$** (order $6n$, generated by translation $+P$, negation $-P$, and the GLV endomorphism $\phi(x, y) = (\beta x, y) = \lambda P$): for prime $n \equiv 1 \pmod 3$, irreps are $1^6$ and $6^{(n-1)/6}$, so $\sum d_\rho^3 = 36n - 30 = 6|G_{\text{GLV}}| - 30$!
     - *Abelian-index coset ceiling (exact 4-line theorem):* Partitioning $S, T, U$ by $E_p$-cosets, the largest cosets satisfy $|S_{g^*}||T_{h^*}||U_{\ell^*}| \le n$, giving the universal upper bound:
       $$|S| \cdot |T| \cdot |U| \le k^3 \cdot n = k^2 |G| \qquad (k = 2 \Rightarrow 8n;\quad k = 6 \Rightarrow 216n).$$
     - *Eisenstein-lattice GLV packing:* Unlike an interval $\{0..a-1\}$ (which explodes quadratically under $x - \lambda y \bmod n$), a 2D **Eisenstein-integer ball** $\{c_1 + c_2 \lambda : |c_1|, |c_2| \le R\}$ stays compact under $\mu_6$, potentially unlocking dramatically higher non-abelian TPP packing $|S||T||U| / |G|$ inside `k1`'s $E_p \rtimes \mu_6$ than inside `r1`'s $E_p \rtimes \mu_2$!
   - **Smooth $j = 0$ GLV group $\text{Smooth} \rtimes \mu_6$:** Smooth curves with $p \equiv 1 \pmod 3$ also admit $\phi(x, y) = (\beta x, y)$ (even when $E_p$ is non-cyclic $\mathbb{Z}_{d_1} \times \mathbb{Z}_{d_2}$!), giving a direct test of whether non-cyclic / subgroup-rich $E_p$ boosts TPP packing over prime-order `k1`.

### 2A. Conjectured Laws (Sketch 7A)

- **Conjecture 7A-1 (MPS / Tensor-Train Incompressibility of Elliptic Curves):**
  Across all binary bipartition cuts $c = 1 \dots b-1$ ($b = 5 \dots 11$) and all 3-mode flattenings of $T_{\text{add}}, M_{\text{bit}}$, prime-order curves (`k1`, `r1`) saturate maximal entanglement entropy $S_{\text{vN}} = \min(c, b-c) - O(1)$ and maximal $\varepsilon$-approximate bond dimension $\chi_{10^{-2}} = \Theta(2^{\min(c, b-c)})$, cleanly separating elliptic curves from `Affine(shift a=1)` ($\chi \le 4 = O(1)$) and `Affine(full a)` on MSB ($\chi_{10^{-2}} = O(1)$).
- **Conjecture 7A-2 (Subgroup-Contraction Gap in Sequential Chains $C_L$):**
  In the sequential scalar-mul chain $C_L(x_P, k_1, \dots, k_L)$, all curves exhibit the algebraic group-state bottleneck $\chi \le |X|$ (versus $K^2$ for unstructured `Rand4D`), and composite **Smooth** curves drop strictly below prime-order curves (`k1`, `r1`, `Anom`) when scalars include non-units mod $n$, while `k1` vs `r1` vs `Anom` remain indistinguishable.
- **Conjecture 7A-3 (GLV Non-Abelian TPP Capacity Separation):**
  Inside the curve's own symmetry group, Koblitz `k1`'s non-abelian $G_{\text{GLV}} = E_p \rtimes \mu_6$ achieves strictly larger normalized TPP packing volume $|S||T||U| / |G|$ than both abelian $E_p$ ($\le 1.00$) and NIST `r1`'s dihedral $E_p \rtimes \mu_2$ ($\approx \frac{4}{3}$). However, we **explicitly test** whether $E_p \rtimes \mu_6$ can ever cross the Cohn–Umans matrix-multiplication threshold $|S||T||U| > \sum d_\rho^3 = 36n - 30$ (achieving $\omega_{\text{CU}} < 3$), OR whether cyclic $\mu_6$ prevents breaking $\omega = 3$ despite beating $|G|$!

### 3A. Compass Test (Anti-Natural-Proofs Check)

- **Conjectures 7A-1 (Binary MPS / Flattening Spectra):** **CAUTION — PARTIAL NATURAL-PROOFS EXPOSURE.** Maximal entanglement entropy and maximal $\varepsilon$-rank also hold for Haar-random Boolean functions (`RandPerm`/`RandSym`)! Thus 7A-1 is an **empirical stress-test against low-bond-dimension tensor attacks** (not a standalone general-circuit lower-bound engine).
- **Conjectures 7A-2 & 7A-3 (Group-Chain Bottleneck & GLV TPP):** **PASSES THE COMPASS TEST!** Both depend on the **exact algebraic group law** ($Q_t = k_t Q_{t-1}$ and the non-abelian semidirect product $E_p \rtimes \mu_6$), which vanishes completely for random permutations.

### 4A. Quantitative Predictions & Eraser Kill Conditions (Sketch 7A)

- **Prediction 7A-1:** At $b = 8..11$, `Affine(shift a=1)` collapses to $\chi_{\text{exact}} \le 4$ ($S_{\text{vN}} \le 2.0$ bits), `Affine(full a)` collapses on `F_MSB` ($\chi_{\text{eff}} \ll 2^{\lfloor b/2 \rfloor}$), while `k1`, `r1`, `Anom` match `RandSym` within $\pm 15\%$ on `F_LSB`, `F_MSB`, `D_LSB`, `isValidX`, `T_add`, and `M_bit`.
  - **Kill Condition:** If `k1` drops $> 15\%$ below `r1` or `RandSym` in $S_{\text{vN}}$ or $\chi_{10^{-2}}$ at $b = 8..11$ (indicating a GLV tensor-network shortcut!), flag an immediate cryptographic compression signal; conversely, if `k1`, `r1`, `Anom`, and `Smooth` are all statistically indistinguishable from `RandSym` on binary MPS cuts, **ERASE** single-curve binary MPS as a curve-selective hardness measure.
- **Prediction 7A-3:** On TPP capacity across $b = 5..8$, $|S||T||U| / |G|$ strictly increases from $E_p$ ($= 1.00$) to $E_p \rtimes \mu_2$ ($\ge 1.20$) to $E_p \rtimes \mu_6$ ($\ge 1.50$), **but** stays below $\sum d_\rho^3 = 36n - 30$ (so $\omega_{\text{CU}} \ge 3$ for abelian quotient $\mu_6$).
  - **Kill Condition for GLV $\omega < 3$ Moonshot:** If best-found $|S||T||U| / \sum d_\rho^3 < 1$ across all $b = 5..8$ (and declines or stalls as $b$ grows), **ERASE** single-curve $E_p \rtimes \mu_6$ as a standalone $\omega < 3$ Cohn–Umans engine (while recording the exact non-abelian TPP advantage $E_p \rtimes \mu_6 > E_p \rtimes \mu_2 > E_p$!).

---

## PART B — Sketch 7B: *"Serialized Anti-Printer"* (Step-by-Step Bit-Freezing `Avoid`)

### 1B. Intuition

A weak circuit family (e.g. `NC⁰`, low-degree `GF(2)` polynomials, or shallow `B_2` circuits with $m$ parameter/input dials) acts as a **stretching printer** $G : \{0, 1\}^m \to \{0, 1\}^N$ ($N > m$). Proving that a string $y \in \{0, 1\}^N$ is **unprintable** ($y \notin \operatorname{Im}(G)$) is Korten's **Range Avoidance (`Avoid`)** problem.

Naive avoidance enumerates all $2^m$ dial settings to verify $y \notin \operatorname{Im}(G)$. **Paul's Serialized Anti-Printer Insight** flips this into a sequential game played one pixel at a time:
> Start with all dials alive: $S_0 = \{0, 1\}^m$. At step $t = 1, 2, \dots, N$, choose a single output bit $y_t \in \{0, 1\}$ to **freeze** the constraint $G_t(x) = y_t$, shrinking the surviving dial set to
> $$S_t = \{ x \in S_{t-1} : G_t(x) = y_t \}.$$
> Keep freezing bits until **$S_{k^*} = \emptyset$** — the exact **stall step $k^*$** where the printer gets provably stuck! Every extension of $(y_1, \dots, y_{k^*})$ to $\{0, 1\}^N$ is **guaranteed unprintable**.

### 2B. Exact Mathematical Theorems & Conjectured Law

1. **Exact Halving Theorem (Information-Theoretic Stall Limit):**
   If at each step $t$ we pick the **rarer bit** $y_t = \arg\min_{b \in \{0,1\}} |\{x \in S_{t-1} : G_t(x) = b\}|$ (**Exact Greedy Conditional-Expectation Bit-Freezer**), then $|S_t| \le \lfloor |S_{t-1}| / 2 \rfloor$, guaranteeing:
   $$k^*_{\text{greedy}} \le m + 1 \qquad \text{for EVERY stretching circuit } G : \{0,1\}^m \to \{0,1\}^N \;(N \ge m+1).$$
   Furthermore, computing $\arg\min_b |\{x \in S_{t-1} : G_t(x) = b\}|$ reduces to **at most $m + 1$ calls to `#SAT` / `CAPP`** on $G$ — giving a direct, constructive serialized bridge between **Williams's Algorithmic Method** and **Korten's `Avoid`**!

2. **Zero-Enumeration Poly-Time Algebraic Serialized Freezing:**
   Instead of enumerating $2^m$ dials, maintain a **symbolic constraint state** (frozen dials + $\mathbb{F}_2$ Gaussian-elimination store + linearized degree-$d$ monomial system + unit/clause propagation). At step $t$:
   - On **`NC⁰_2` printers** (2-local gates: AND, OR, XOR, etc.): every AND/OR gate freezes **2 dials in 1 step** ($k^* \approx m/2 < m+1$!) and every XOR gate enters the $\mathbb{F}_2$ linear store ($k^* \le m + 1$ in $O(m^2)$ time — zero $2^m$ enumeration even at $m = 64$!).
   - On **degree-$d$ `GF(2)` polynomial printers**: linearized monomial elimination guarantees a certified zero-enumeration algebraic contradiction (`0 = 1` in $\mathbb{F}_2[x]$) by step $k^*_{\text{alg}} \le D_d(m) + 1 = \sum_{j=1}^d \binom{m}{j} + 1 = O(m^d)$ — trading stretch ($N = O(m^d)$ vs $m + 1$) to eliminate the $2^m$ cost completely!
   - **Conjectured Phase-Transition Boundary (Conjecture 7B-1):**
     Poly-time algebraic serialized freezing stalls rapidly on `NC⁰_2`, `GF(2)` degree-1 ($k^* \le m + 1$), and dense degree-2/3 at polynomial stretch ($k^* \le D_d(m) + 1$), **AND** adaptive min-arity ordering accelerates local-gate freezing over fixed order — **WHEREAS balanced nonlinear `NC⁰_3` / `NC⁰_4` Goldreich-style printers** ($x_a \oplus (x_b \wedge x_c)$) defeat pure unit+linear propagation at linear stretch $N = O(m)$ (requiring either quadratic stretch $N = \Omega(m^2)$ for degree-2 linearization or nonlinear `#SAT`!).
   - **Conjecture 7B-2 (Target-Guided Curve Freezing):**
     When forcing a weak circuit printer (parametric ANF degree-$d$ or trained nonlinear shallow `B_2` gate network) to print real truth-table prefixes bit-by-bit, elliptic curves (`k1`, `r1`, `Anom`, `Smooth`) stall the printer near the information limit $m + 1$ (or at $O(2^d)$ in sequential cube order!), sharply separating them from low-complexity `Affine(shift a=1)` / linear targets — while we explicitly test whether `k1` stalls weak printers any earlier or later than `r1`, `Anom`, `Smooth`, or `RandSym`!

### 3B. Compass Test (Anti-Natural-Proofs Check)

- **For Conjecture 7B-1 (Serialized `Avoid` Engine):** **PASSES!** Range Avoidance (`Avoid`) is **non-natural** — a deterministic `Avoid` solver for circuit class $\mathcal{C}$ directly yields explicit lower bounds via Korten's theorem (`RangeAvoidance.avoid_truthTableGen_gives_circuit_floor`) without needing a large/constructive property on truth tables!
- **For Conjecture 7B-2 (Target-Guided Curve Freezing):** Testing whether `k1` stalls earlier than `RandSym` is a **direct empirical Compass Test** — if `k1` matches `RandSym`, then target-guided stall speed is pseudorandomly indistinguishable (as predicted by `RazborovPichUnprovabilityFloor.lean`).

### 4B. Quantitative Predictions & Eraser Kill Conditions (Sketch 7B)

- **Prediction 7B-1:**
  - Exact Greedy Minority achieves $k^* \le m + 1$ on **100%** of tested printers (`NC⁰_{2,3,4}`, `GF(2)` $d=1,2,3$, nonlinear `B_2`) with 100% verified unprintable witnesses ($y_{\text{avoid}} \notin \operatorname{Im}(G)$).
  - Poly-time Algebraic Serialized Freezing succeeds with **0 enumeration** at $m = 32, 64$ on `NC⁰_2` ($k^* \le m + 1$, and $k^* \approx m/2$ on AND-heavy `NC⁰_2`) and `GF(2)` $d = 1$ ($k^* \le m + 1$) and $d = 2, 3$ ($k^* \le D_d(m) + 1$), while **explicitly stalling/failing at linear stretch $N = 4m$** on balanced nonlinear Goldreich `NC⁰_3`/`NC⁰_4` (exposing the exact algebraic-vs-`#SAT` wall!).
- **Prediction 7B-2:**
  - In **basis-first / random order**, parametric ANF degree-$d$ printers stall at $k^* = m + O(1)$ on `k1`, `r1`, `Anom`, `Smooth`, and `RandSym`, with **zero statistically significant gap** between `k1`, `r1`, `Anom`, and `Smooth` (whereas in **sequential integer order**, premature low-dim Boolean cubes stall all nonlinear functions at $k^* = O(2^d) \ll m + 1$!).
  - **Kill Condition:** If `k1` stalls weak `B_2`/ANF printers *later* than `RandSym` (meaning weak circuits fit longer `k1` prefixes!) → cryptographic warning; if `k1` matches `r1`, `Anom`, `Smooth`, and `RandSym` within $\pm 1\sigma$, **ERASE** curve-specific stall-step advantage while **PROMOTING** the verified Serialized Bit-Freezing Halving Theorem (`k* ≤ m + 1` via `#SAT` / algebraic linearization) to Lean!
