# Sketch 02 — The Equivariant Cut Law *(Group-Symmetry & GLV Bottleneck)*

- **Status:** `TESTING` (Eraser Test queued in `tools/rhofloor-miner toy-eraser`)
- **Target Barrier:** Moving past local 2-deep gate elimination (`516` $B_2$ / `784` $U_2$) by exploiting `secp256k1`'s **global group symmetry** and **GLV endomorphism** — structure that random Boolean functions completely lack.
- **Origin:** `RhoFloor` homegrown conjecture.

---

## 1. Intuition

Every concrete Boolean lower bound in `ConcreteCircuitPush1..8` treats `secp256k1` like a bag of local input-output witnesses (`all16`, `all32`). It throws away the single loudest mathematical fact about elliptic curves: **global equivariance**.

For `secp256k1` (and every toy curve $E_p : y^2 = x^3 + 7 \pmod p$ with $p \equiv 1 \pmod 3$):
1. **Translation Equivariance:** The discrete log map $D : E_p(\mathbb{F}_p) \to \mathbb{Z}_n$ satisfies
   $$D(P + Q) = D(P) + D(Q) \pmod n, \qquad D(-P) = -D(P) \pmod n.$$
2. **GLV Cube-Root Endomorphism:** Because $p \equiv 1 \pmod 3$ and $a = 0$, there is a non-trivial cube root of unity $\beta \in \mathbb{F}_p^*$ ($\beta^3 = 1, \beta \ne 1$) and corresponding scalar eigenvalue $\lambda \in \mathbb{Z}_n^*$ ($\lambda^2 + \lambda + 1 \equiv 0 \pmod n$) such that
   $$D(\beta x, y) = \lambda \cdot D(x, y) \pmod n.$$
   Notice that **on the coordinate side**, $(x, y) \mapsto (\beta x, y)$ is a single constant multiplication by $\beta$ in $\mathbb{F}_p$ (and fixes $y$ completely!). **On the scalar side**, it is multiplication by a 128-bit unstructured constant $\lambda \pmod n$!
3. **Self-Reducibility Across Every Coset:** If a circuit $C$ computes $D$ on *one* point $P$, shifting by any fixed $a \cdot G$ via one elliptic-curve addition gadget gives $D(P + a G) = D(P) + a$.

A random Boolean function has **trivial automorphism group** (size 1). `secp256k1` has an automorphism/equivariance action of order **$6n \approx 2^{258.6}$** (group translations + negation + GLV)!

---

## 2. Conjectured Law (Pencil Statement)

Let $C$ be any Boolean (or arithmetic) circuit computing $D : E_p(\mathbb{F}_p) \to \mathbb{Z}_n$ (or the forward map $F : \mathbb{Z}_n \to E_p(\mathbb{F}_p)$). Partition the intermediate wires of $C$ by a **balanced cut** $W = (w_1, \dots, w_s)$ separating inputs from outputs (or separating input half $X_L$ from input half $X_R$ + outputs).

- **Conjecture 2A (GLV Orbit-Mixing Cut Law):**
  For any small set of Boolean observables $W : E_p \to \{0,1\}^s$ computable by the first $d$ layers (or bottom half) of a circuit, consider the **GLV-coupled equivalence classes** induced by $W(P)$ and $W(\phi(P))$, where $\phi(x, y) = (\beta x, y)$.
  Because $y$ is *fixed* by $\phi$ while $x \mapsto \beta x \pmod p$ scrambles all $b$ bits of $x$, **any** small-cut representation $W(x, y)$ that factors weakly between $x$-bits and $y$-bits cannot preserve the linear relation $D(\beta x, y) = \lambda D(x, y) \pmod n$:
  - Specifically, look at the **GLV Difference Map**
    $$\Delta_{\text{GLV}}(x, y) := D(\beta x, y) \oplus D(x, y) \quad \text{or} \quad D(\beta x, y) - D(x, y) \pmod n = (\lambda - 1) D(x, y) \pmod n.$$
  - Even if a circuit computes *only a single bit* (say LSB of $D(P)$), composing it with the trivial coordinate map $\phi$ gives the LSB of $\lambda \cdot D(P) \pmod n$ — which acts like a **pseudorandom linear combination of ALL $b$ bits of $D(P)$**!
  - **Pencil Conjecture (GLV-Amplified Sensitivity / Cut-Width):** For every prime-order curve $E_p : y^2 = x^3 + 7$ ($p \equiv 1 \pmod 3$), the **joint function** $P \mapsto (\text{LSB}(D(P)),\, \text{LSB}(D(\phi(P))),\, \text{LSB}(D(\phi^2(P))))$ — which has circuit size $\le 3 \cdot \text{size}(C_{\text{LSB}}) + O(\text{mul}_\beta)$ — forces strictly higher multi-output coordination / wire-cut rank than 3 independent random functions of the same $y$-coordinate, because all three share the **exact same $y$** while coupling three linearly independent projections of $k \pmod n$!

- **Conjecture 2B (Equivariant Circuit-Collapse Law):**
  Suppose a circuit $C$ of size $s$ computes $D$ on $E_p$. Consider the **equivariance defect** of any *sub-circuit* (a cut of $r$ internal wires $h : E_p \to \{0,1\}^r$):
  $$\text{EquivInfo}(h) := I\big(h(P + Q);\; h(P), h(Q)\big).$$
  If $h$ is a genuine cut of a circuit for $D$, can $h$ ever stay *homomorphic* (high $\text{EquivInfo}$) on small cuts $r \ll b$?
  **Conjecture:** Because $\mathbb{Z}_n$ is **simple** (prime order $n$ — **zero non-trivial proper subgroups!**), there are NO non-trivial homomorphic quotients of $E_p$ of size $< n$! Therefore, **no intermediate wire-cut $h$ of width $r < \log_2 n$ can compute a non-trivial group-equivariant summary of $P$** — every sub-logarithmic-entropy wire-cut is forced to destroy group equivariance completely (zero non-trivial subgroup quotients!), forcing the circuit to carry full-precision coordinate state until the final nonlinear collapse!

---

## 3. Compass Test (Anti-Natural-Proofs Check)

**STRONG PASS!**
- A random permutation on $\{0, \dots, n-1\}$ has **no group law** $D(P+Q) = D(P)+D(Q)$, **no prime-order simplicity obstruction** (no subgroups to quotient), and **no GLV endomorphism** $\phi(x,y) = (\beta x, y)$ fixing $y$!
- Even better: Conjecture 2B directly explains **Pohlig–Hellman** in one sentence!
  - When $n = \prod q_i$ is **composite / smooth**, $E_p$ *does* have small proper homomorphic quotients $E_p \to \mathbb{Z}_{q_i}$ — so small wire-cuts *can* preserve equivariance, and Pohlig–Hellman breaks ECDLP cleanly!
  - When $n$ is **prime** (like `secp256k1`), $\mathbb{Z}_n$ has **ZERO proper non-trivial quotients**, closing the equivariant-cut escape hatch!
- **Built-in Sanity Check:** Just as Sketch 01 must distinguish $n = p$ from $n \ne p$, Sketch 02 MUST visibly distinguish **prime-order $n$** from **smooth-order $n$**!

---

## 4. Eraser Test Plan (`tools/rhofloor-miner toy-eraser`)

Compare **prime-order `secp256k1`-shaped curves** ($p \equiv 1 \pmod 3$, $y^2 = x^3 + 7$, prime $n$) against **smooth-order curves** ($y^2 = x^3 + 7$ with composite smooth $n$) and **random permutations**:

1. **Equivariance Defect of Low-Complexity Cuts:** For all single-bit / small-subset observables $h(x, y)$ (individual bits, low-degree $\mathbb{F}_2$ polynomials, and small `B_2` sub-circuits of depth $\le 2$), measure the **group-addition predictability** $I(h(P+Q);\, h(P), h(Q))$ and **GLV correlation** $I(h(\beta x, y);\, h(x, y))$.
   - On smooth-order curves, verify whether low-cost subgroup-quotient cuts show a spike in $I(h(P+Q); h(P), h(Q))$.
   - On prime-order curves, check whether *every* low-depth observable has near-zero equivariant predictability (quantifying how sharply simplicity kills intermediate equivariant summaries!).
2. **GLV Fixed-$y$ Triple Coordination:** For every valid $y$ with 3 distinct $x$-roots $(x, \beta x, \beta^2 x)$ (remember `ec-setcover` already found `15,720` GLV triples on `secp256k1`!), measure the exact joint $\mathbb{F}_2$-rank and mutual information of $(D(x,y), D(\beta x,y), D(\beta^2 x,y))$ vs. fixed-$y$ triples on curves without GLV.
3. **Exact Small-Curve Circuit Synthesis ($b = 4, 5, 6$ bits):** Check whether prime-order curves require more gates than smooth-order curves of the same bitwidth!

### Survival Criteria
- **Survives** if prime-order simplicity produces a sharp, clean separation from smooth-order curves in equivariant-cut information flow (e.g., proving a formal **Subgroup-Free Equivariant Cut Lemma**: any low-defect approximate homomorphism $h : E_p \to \{0,1\}^r$ on a prime-order group must either be nearly constant or have $2^r = \Omega(n)$ — echoing Gowers's quasirandom groups / Freiman–Ruzsa!).
- **Erase / Pivot** if an arbitrary non-equivariant Boolean circuit can easily compute $D(P)$ through wildly non-equivariant intermediate wires without paying any penalty for breaking equivariance (which would tell us *how* circuits dodge equivariant-cut barriers!).
