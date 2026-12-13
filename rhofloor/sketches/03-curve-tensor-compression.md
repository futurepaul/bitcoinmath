# Sketch 03 — The Curve-Tensor Compression Law

- **Status:** `TESTING` (Eraser Test queued in `tools/rhofloor-miner toy-eraser`)
- **Target Barrier:** Superlinear **arithmetic** and **trivalent bit-tensor** circuit lower bounds ($\Omega(n^{1+\varepsilon})$) for elliptic-curve arithmetic and batch curve operations.
- **Grand-Sketch Anchor:** OpenAI's Nov 24, 2026 preprint *"The Matrix Multiplication Exponent Is Nine Fourths"* ($\omega = \frac{9}{4}$, proving $\ge \lceil n^{9/4}/2 \rceil$ nonscalar mult/div gates via tensor-network compression by contradiction) + our already-formalized [`RhoFloor/BitTensorGauge.lean`](../RhoFloor/BitTensorGauge.lean) and [`RhoFloor/ArithmeticVPFloor.lean`](../RhoFloor/ArithmeticVPFloor.lean)!

---

## 1. Intuition

In November 2026, OpenAI proved an unconditional superlinear lower bound $\omega \ge \frac{9}{4}$ for square matrix multiplication over *every* field by showing that:
1. Any formal arithmetic circuit computing $\langle n, n, n \rangle$ compiles into a structured tensor network, and
2. If that tensor network were strictly smaller than $n^{9/4}$, **tensor-network compression** would cascade into compressing multi-stream distinctness / routing problems past an independent information-theoretic lower bound!

Look at what we **already** have machine-checked in [`RhoFloor/BitTensorGauge.lean`](../RhoFloor/BitTensorGauge.lean):
- An exact, characteristic-free compiler from **every** `Cslib` Boolean circuit `BoolCircuit n m` into a trivalent bit-tensor network `TrivalentBitNet K (n + m)` over both $\mathbb{F}_2$ and $\mathbb{F}_p$, with linear volume!
- OpenAI's monoidal tensor-cover gauge engine (`Cover`, `IsPre`, `Keeps`) and uniform-demand metric wire-contraction lower bound (`uniform_demand_edge_lower_bound`)!
- The exact `Tag(h, h)` → two-call `D_w` identity and pullback to **batch `secp256k1` public-key distinctness**!

Look at the **Scope & Integrity Note** at the top of `BitTensorGauge.lean` (lines 64–73):
> Single-instance fixed-permutation `secp256k1` ECDLP (`P ↦ k`) has a fixed input-output bijection without runtime key-controlled routing and does **not** by itself trigger `lem:uniform-demand` unless embedded into a keyed or multi-instance batch routing family.

**THIS IS THE EXACT GAP SKETCH 03 ATTACKS!**
What if we look directly at the **Elliptic-Curve Addition Tensor** and **Scalar-Multiplication Bilinear Tensor**:
$$T_{\text{add}}(P, Q, R) := \mathbf{1}[P + Q = R], \qquad T_{\text{smul}}(k, P, Q) := \mathbf{1}[k \cdot P = Q],$$
which **ARE** keyed, 3-way tensors — the exact elliptic-curve analogue of the matrix-multiplication tensor $\langle n, n, n \rangle$?!

---

## 2. Conjectured Law (Pencil Statement)

Let $E_p$ be a prime-order elliptic curve of size $n = |E_p(\mathbb{F}_p)|$ over $\mathbb{F}_p$. Consider three natural 3-tensors associated with $E_p$:

1. **The Group-Law Tensor** $T_{\text{add}} \in K^{n \times n \times n}$: $(T_{\text{add}})_{P,Q,R} = \mathbf{1}[P + Q = R]$.
   - Over $\mathbb{C}$ (or any field containing $n$-th roots of unity), the discrete Fourier transform diagonalizes $\mathbb{Z}_n$-convolution! So $T_{\text{add}}$ in the *group* basis has tensor rank $n$!
   - **WAIT — THAT'S HUGE!** Over $\mathbb{C}$, $T_{\text{add}}$ has rank $n$ in the *group-index* basis — **BUT** what happens when the indices are **affine coordinates** $(x_P, y_P) \in \mathbb{F}_p^2$ (so the circuit does NOT have free access to the discrete log $k$)?!
2. **The Point-Incidence / Chord-Collinearity Tensor** $T_{\text{chord}} \in K^{|E_p| \times |E_p| \times |E_p|}$:
   - Over $\mathbb{F}_2$ (bit-tensor on $3b$-bit affine coordinate tuples), $(T_{\text{chord}})_{x_1, x_2, x_3} = 1$ iff $\exists y_1, y_2, y_3$ on $E_p$ with $(x_1, y_1) + (x_2, y_2) + (x_3, y_3) = \mathcal{O}$ (i.e., the three points are collinear!).
   - Unlike $\mathbb{Z}_n$-addition in scalar coordinates (where FFT diagonalizes it in $O(n \log n)$), **diagonalizing $T_{\text{chord}}$ in affine $x$-coordinates IS solving ECDLP** (computing the group characters $\chi(P) = \zeta_n^{D(P)}$ from affine coordinates)!
3. **The Scalar-Point Bilinear Tensor** $T_{\text{smul}}(k, P, Q) = \mathbf{1}[k \cdot P = Q]$:
   - Here $P$ is a runtime input and $k$ is a runtime **key** routing $P$ to a uniform destination $k \cdot P$ across $n - 1$ non-zero points!
   - **WAIT A SECOND!** Look at `T_smul(k, P, Q)`: for a **fixed runtime key $k$**, $P \mapsto k \cdot P$ IS a **key-controlled permutation** on $E_p \setminus \{\mathcal{O}\}$!

### The Conjecture
- **Conjecture 3A (Keyed Scalar-Mul Uniform-Demand Routing):** Unlike single-generator `k ↦ k·G` (which fixes $G$), **variable-base scalar multiplication `(k, P) ↦ k·P`** (and its inverse, variable-base ECDLP `(P, Q) ↦ k` with $k \cdot P = Q$, AND multi-scalar multiplication $\sum k_i P_i$) **IS** a runtime key-controlled routing family! Does variable-base `k·P` (or batched `m`-point scalar mul `(k, P_1, ..., P_m) ↦ (k·P_1, ..., k·P_m)`) embed a uniform-demand permutation routing family directly triggering `BitTensorGauge.uniform_demand_edge_lower_bound` — giving an **unconditional $\Omega(m \cdot \sqrt{\log n})$ or superlinear trivalent bit-tensor volume lower bound**?!
- **Conjecture 3B (Affine-Coordinate Tensor Rank vs. Group-Basis Rank):** When restricted to low-degree / bit-coordinate factorizations (without precomputing the discrete log change-of-basis!), the **bit-tensor flattening rank** and **hypergraph cut rank** of $T_{\text{chord}}$ and $T_{\text{smul}}$ stay near-maximal across bit-partitions, preventing tensor-network compression of multi-point curve distinctness / collision detection!

---

## 3. Compass Test (Anti-Natural-Proofs Check)

- **For Conjecture 3A (Variable-Base Keyed Routing):** **PASSES!** It uses the exact **algebraic action** $(k, P) \mapsto k \cdot P$ (a transitive, regular action of $\mathbb{Z}_n^*$ on $E_p \setminus \{\mathcal{O}\}$!), and OpenAI's `uniform_demand_edge_lower_bound` is a *structural tensor-network routing theorem*, NOT a Razborov–Rudich Natural Proof!
- **Crucial Caution (Our Own Eraser Check!):** In `BitTensorGauge.lean`, `uniform_demand_edge_lower_bound` requires routing **$r$ independent data items** (a batch of $m$ payloads) under a runtime permutation $\pi$, whereas a single call $(k, P) \mapsto k \cdot P$ only routes *one* point ($r = 1$)! So the sharpest test is:
  - Does a **single** variable-base `(k, P) ↦ k·P` tensor already defeat naive compression via its **bit-level routing** (each bit of $P$ routed to outputs depending on $k$)?
  - Or does the tensor-compression lower bound kick in specifically for **batch multi-point scalar multiplication / Taproot batch verification** (giving a genuine superlinear $\Omega(N \sqrt{\log N})$ floor on batch `secp256k1` verification)?

---

## 4. Eraser Test Plan (`tools/rhofloor-miner toy-eraser`)

On toy `secp256k1`-shaped curves $E_p$ ($b = 4..10$ bits):

1. **Matrix Flattening Ranks of $T_{\text{chord}}$ & $T_{\text{smul}}$:**
   - Compute exact $\mathbb{F}_2$-rank and $\mathbb{R}$-rank of the 2D flattenings of $T_{\text{smul}}(k, x_P)$ (both bit-level and coordinate-level) and $T_{\text{chord}}(x_1, x_2)$!
   - Compare against the single-clock modular multiplication tensor $(k, x) \mapsto k \cdot x \pmod p$!
2. **Bit-Level Routing Demand of Variable-Base `(k, P) ↦ k·P`:**
   - For each input bit $i$ of $P$ and each output bit $j$ of $k \cdot P$, measure the **key-conditioned influence** $\text{Inf}_k(i \to j)$ as $k$ varies over $\mathbb{Z}_n^*$!
   - Check whether the induced routing matrix $R_{ij} = \mathbb{E}_k[\text{Inf}_k(i \to j)]$ is **doubly uniform / high-entropy** (showing that varying $k$ genuinely routes *every* input bit of $P$ across *every* output bit of $k \cdot P$!) vs. single-clock bit-shifts (which only shift along diagonals!).
3. **Tensor-Network Contraction Check:** Test whether `T_chord` on toy curves $p = 31, 43, 67, 127$ admits *any* low-rank CP / Tucker / bit-tensor decomposition over $\mathbb{F}_2$!

### Survival Criteria
- **Survives** if either (a) variable-base `(k, P) ↦ k·P` yields a clean bit-level or batch-level uniform-demand routing reduction into `BitTensorGauge.lean` (giving a brand-new unconditional superlinear floor for batch `secp256k1` verification / variable-base scalar mul!), OR (b) $T_{\text{chord}}$ shows a clean provable rank gap over $\mathbb{F}_2$ vs. single-clock arithmetic.
- **Erase / Pivot** if single-instance `(k, P) ↦ k·P` bit-routing reduces strictly to $r = 1$ (in which case we immediately pivot Sketch 03 to **batch $m$-point `secp256k1` scalar-mul / Taproot batch-verify tensor compression**, where $r = m \gg 1$!).
