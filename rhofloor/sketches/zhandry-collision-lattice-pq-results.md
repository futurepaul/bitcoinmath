# Wave 42B (Sketch 68) — Complete Proofs, Compressed-Oracle / Multi-Target UTXO / Lattice `SIS` Telemetry, & Verbatim Lean 4 Audit Logs (`RhoFloor/ZhandryCollisionAndLatticePQFloor.lean`)

- **Executive Summary:** [`68-zhandry-collision-utxo-multitarget-and-lattice-pq.md`](68-zhandry-collision-utxo-multitarget-and-lattice-pq.md)
- **Lean 4 Module:** [`RhoFloor/ZhandryCollisionAndLatticePQFloor.lean`](../RhoFloor/ZhandryCollisionAndLatticePQFloor.lean) (`4,320` lines, `556` kernel-checked declarations, `bad=0`, `banned_token_hits=0`, `0` errors, `0` warnings)
- **Reproducible Workbench:** [`colab-zhandry-collision-lattice-pq/`](colab-zhandry-collision-lattice-pq/) (`exp1`: `0.084s`, `exp2`: `0.080s`, `exp3`: `0.048s`, compact [`results.json`](colab-zhandry-collision-lattice-pq/results.json) `36,787 B = 35.92 KB < 500 KB`, pure-stdlib zero-float [`verify_exact_witnesses.py`](colab-zhandry-collision-lattice-pq/verify_exact_witnesses.py): **`4/4` exact suites `100% PASS` in `0.333s`**).

---

## 1. Part 1 — Complete Proofs & Telemetry for Zhandry's (2019) Compressed-Oracle $\Omega(N^{1/3})$ Quantum Collision & $k$-Collision Lower Bounds

### 1.1 Exact Finite-Dimensional Compressed-Oracle Construction & Unitary Equivalence

Let $X \ge 1$, $N \ge 2$, and ancilla dimension $A \ge 1$. A **phase oracle character system** `PhaseOracleChar N` consists of a matrix $\chi : \mathrm{Fin}\; N \times \mathrm{Fin}\; N \to \mathbb{C}$ satisfying:
1. Unit modulus: $|\chi(u, y)| = 1$ for all $u, y$;
2. Trivial zero character: $\chi(0, y) = 1$ for all $y$;
3. Uniform orthogonality: $\sum_{y \in \mathrm{Fin}\; N} \chi(u, y) = 0$ for all $u \ne 0$.

We instantiate `PhaseOracleChar N` concretely for **both**:
- **Cyclic $\mathbb{Z}_N$ phase oracle (`cyclicChar`):** $\chi(u, y) = e^{2\pi i u y / N}$ for arbitrary $N \ge 1$.
- **Bitwise-XOR $\mathbb{F}_2^n$ `SHA-256` phase oracle (`xorChar n`):** $\chi(u, y) = (-1)^{\langle u, y \rangle_{\mathbb{F}_2}}$ on $N = 2^n$ (proved from `bitDotCount` parity flip via `Finset.insert`/`erase`, matching real quantum circuits implementing $|x, u\rangle \mapsto |x, u \oplus H(x)\rangle$ in the Hadamard Fourier basis!).

On a single oracle slot $\mathcal{H}_{\mathrm{slot}} = \mathbb{C}^{\mathrm{Option}(\mathrm{Fin}\; N)}$ (`none = |⊥⟩`, `some y = |y⟩`), Zhandry's standard decompression operator `stdDecompMat` is the $(N + 1) \times (N + 1)$ symmetric real orthogonal reflection:
$$|\bot\rangle \;\longleftrightarrow\; |\text{unif}\rangle = \frac{1}{\sqrt{N}} \sum_{y=0}^{N-1} |y\rangle, \qquad \mathrm{StdDecomp}(|y\rangle) = |y\rangle + \frac{1}{\sqrt{N}}|\bot\rangle - \frac{1}{N}\sum_{y'=0}^{N-1}|y'\rangle.$$
In Lean 4:
- **`stdDecompApply_involutive`:** $\mathrm{StdDecomp}^2 = I$.
- **`stdDecompApply_preserves_l2Sq`:** $\|\mathrm{StdDecomp}(v)\|_2^2 = \|v\|_2^2$ (unitary).
- **`compAll` / `compAllState`:** tensoring `stdDecompApply` across all $X$ slots of `DB X N := Fin X → Option (Fin N)` is involutive (`compAllState_involutive`), unitary (`compAllState_preserves_l2Sq`), and maps the empty database $|D_\emptyset\rangle$ to the uniform superposition over all $N^X$ truth tables (`compAll_emptyDB_eq_unif`).
- **Compressed Oracle Query (`cO`):** defined by conjugating the purified phase oracle `phO'` (which leaves $|\bot\rangle$ fixed and multiplies $|y\rangle$ by $\chi(u, y)$) with `compAllState`:
  $$\mathrm{cO} \;:=\; \mathrm{CompAll} \circ \mathrm{phO}' \circ \mathrm{CompAll}.$$
- **Exact Unitary Equivalence (`compressed_equiv_purified`):** For any $T$-query algorithm `alg : CompressedOracleAlgo X N A T` alternating arbitrary unitary algorithm steps $U_t$ (acting only on `AlgReg X N A := Fin X × Fin N × Fin A`) and oracle queries, induction on $t \le T$ proves identically:
  $$\mathrm{CompAll}\bigl(|\psi_t^{\mathrm{comp}}\rangle\bigr) \;=\; |\psi_t^{\mathrm{pur}}\rangle \qquad \forall t \le T.$$
- **Support-Size & Zero-Sum Invariants (`compressed_db_size_le_queries`, `compressed_zero_sum_invariant`):**
  1. Every database $D$ in the support of $|\psi_t^{\mathrm{comp}}\rangle$ has $|\mathrm{supp}(D)| \le t$.
  2. Every reachable state satisfies `HasZeroSum`: for every $(r, D, x_0)$, $\sum_{y \in \mathrm{Fin}\; N} \psi_t^{\mathrm{comp}}(r, D[x_0 \mapsto \mathrm{some}\; y]) = 0$.

### 1.2 Exact Closed Form of `cO_u` & Sharp Constants ($\sqrt{2}$ on $\mathcal{H}_{\mathrm{comp}}$, $\sqrt{6 - 9/N}$ Unrestricted)

For $u \ne 0$, direct expansion of $\mathrm{StdDecomp} \circ \mathrm{phO}_u' \circ \mathrm{StdDecomp}$ yields the exact closed form (`cOSlot_closed_form_some`):
$$(\mathrm{cO}_u v)(\mathrm{some}\; y') \;=\; \chi(u, y')\,v(\mathrm{some}\; y') \;+\; \frac{\chi(u, y')}{\sqrt{N}}\,v(\bot) \;-\; \frac{\chi(u, y') + 1}{N} A \;+\; \frac{1}{N}\sum_{y} \chi(u, y)\,v(\mathrm{some}\; y),$$
where $A := \sum_{y \in \mathrm{Fin}\; N} v(\mathrm{some}\; y)$.
For any target set $T \subseteq \mathrm{Fin}\; N$ and any vector $v$ supported **outside** $T$ ($v(\mathrm{some}\; y) = 0$ for all $y \in T$), projecting $(\mathrm{cO}_u v)$ onto $T$ yields:
- **On Zhandry's invariant subspace $\mathcal{H}_{\mathrm{comp}}$ ($A = 0$, `cOSlot_sharp_target_bound`):** The cross-term involving $A$ vanishes identically, leaving only $\frac{\chi(u, y')}{\sqrt{N}} v(\bot) + \frac{1}{N} B$ (where $B = \sum_y \chi(u, y) v(\mathrm{some}\; y)$ satisfies $|B|^2 \le N \sum_y |v(\mathrm{some}\; y)|^2$). By $|a + b|^2 \le 2(|a|^2 + |b|^2)$:
  $$\sum_{y' \in T} \bigl|(\mathrm{cO}_u v)(\mathrm{some}\; y')\bigr|^2 \;\le\; \frac{2 |T|}{N}\,\|v\|_2^2 \qquad \bigl(\text{EXACT sharp constant } C = \sqrt{2}!\bigr)$$
- **Unrestricted off-block bound without $A = 0$ (`cOSlot_unrestricted_target_bound`):** $|A|^2 \le N \sum_y |v(\mathrm{some}\; y)|^2$, giving $\le \frac{6 |T|}{N} \|v\|_2^2$ (matching the exact singular-value supremum $(6 - 9/N)/N$ at $|T| = 1$!).

### 1.3 Purely Algebraic Half-Integer Binomial Telescoping & General $k$-Collision Suppression

For any multiplicity threshold $k \ge 2$, let $\Pi_{\ge k}$ project onto databases containing some value $y$ with multiplicity $\ge k$. For any database $D$ with $|\mathrm{supp}(D)| \le s$ and no $k$-collision, the set $T_D$ of values appearing $k - 1$ times outside slot $x$ satisfies $(k - 1)|T_D| \le s$, i.e. $|T_D| \le s / (k - 1)$! Moreover, a transition into $\Pi_{\ge k}$ can ONLY occur from a database already in $\Pi_{\ge k-1}$ (or from any database when $k = 2$). Summing `cOSlot_sharp_target_bound` across fibers proves `zhandry_k_collision_step`:
$$\bigl\|\Pi_{\ge k} \circ \mathrm{cO}\,(\Pi_{< k} |\psi\rangle)\bigr\|_2 \;\le\; \sqrt{\frac{2s}{(k - 1) N}}\,\|\Pi_{\ge k-1} |\psi\rangle\|_2.$$

Using the purely algebraic power-sum inequality (proved by induction with zero calculus via $(j+1)^{d+1} - j^{d+1} \ge (d+1) j^d$):
$$\sum_{j=0}^{T-1} j^{\alpha/2} \;\le\; \frac{2}{\alpha + 2}\,T^{(\alpha+2)/2} \qquad (\alpha \in \mathbb{N}),$$
double induction over $k \ge 2$ and $t \le T$ yields **`zhandry_k_collision_prob_le`** and **`zhandry_compressed_coll_prob_le`**:
$$\bigl\|\Pi_{\mathrm{coll}} |\psi_T^{\mathrm{comp}}\rangle\bigr\|_2^2 \;\le\; \frac{8}{9}\,\frac{T^3}{N}, \qquad \bigl\|\Pi_{\ge k} |\psi_T^{\mathrm{comp}}\rangle\bigr\|_2^2 \;\le\; \frac{1}{((k-1)!)^3}\left(\frac{8}{9}\,\frac{T^3}{N}\right)^{k-1}.$$

### 1.4 Two-Slot Decompression Extraction (`two_slot_stdDecomp_extraction_bound`) — Zero Extra Queries

Given any output-pair map `outPair(r) = (x₁, x₂)` with $x_1 \ne x_2$, measuring a true random-oracle collision on $|\psi_T^{\mathrm{pur}}\rangle = \mathrm{CompAll}|\psi_T^{\mathrm{comp}}\rangle$ commutes with $\mathrm{StdDecomp}$ on every slot $x \notin \{x_1, x_2\}$, reducing directly to the 2-slot operator $\mathrm{StdDecomp} \otimes \mathrm{StdDecomp}$ acting on the diagonal-zero subspace ($W(\mathrm{some}\; y, \mathrm{some}\; y) = 0$). Writing $d_{y_1, y_2} := (\mathrm{StdDecomp} \otimes \mathrm{StdDecomp} W)(\mathrm{some}\; y_1, \mathrm{some}\; y_2)$, exact algebraic decomposition of the diagonal $y_1 = y_2 = y$ gives:
$$\sum_{y \in \mathrm{Fin}\; N} \bigl|d_{y, y}\bigr|^2 \;\le\; \frac{4}{N}\,\|W\|_2^2 \qquad \bigl(\text{exact supremum } \frac{4 - 4/N}{N}!\bigr)$$
Combining with $\Pi_{\mathrm{coll}}$ via triangle inequality (`zhandry_true_collision_sqrt_le`, `zhandry_true_collision_prob_le`, `zhandry_quantum_collision_query_lb`):
$$\sqrt{\Pr[\text{valid collision}]} \;\le\; \frac{2\sqrt{2}}{3}\sqrt{\frac{T^3}{N}} + \frac{2}{\sqrt{N}} \;\;\Longrightarrow\;\; \Pr[\text{valid collision}] \;\le\; \frac{4(T+1)^3}{N}, \qquad T + 1 \;\ge\; \left(\frac{p N}{4}\right)^{1/3}.$$

### 1.5 Exp 1 Live Numerical Simulation Tables (`exp1_zhandry_compressed_oracle.py`, `0.084s`)

#### Table 1A — Single-Slot `StdDecomp` / `cO_u` Sharpness (`cyclic` & `XOR`) & Two-Slot Extraction Supremum

| $N$ | Mode | $\|\mathrm{StdDecomp}^2 - I\|_F$ | $\|\mathrm{cO}_u - \mathrm{cO}_u^{\mathrm{cf}}\|_F$ | Sharp $\mathcal{H}_{\mathrm{comp}}$ Const ($N \cdot \sigma_{\max}^2$) | Unrestricted Const ($N \cdot \sigma_{\max}^2$) | Exact $6 - 9/N$ | 2-Slot Extraction ($N \cdot \sigma_{\max}^2$) | Exact $4 - 4/N$ |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| `2` | `cyclic` / `xor` | `2.22e-16` | `1.15e-16` | **`2.000000`** | `1.500000` | `1.500000` | **`2.000000`** | `2.000000` |
| `3` | `cyclic` | `2.22e-16` | `1.24e-16` | **`2.000000`** | `2.666667` | *(odd $N$: $8/3$)* | **`2.666667`** | `2.666667` |
| `4` | `cyclic` / `xor` | `0.00e+00` | `7.20e-17` | **`2.000000`** | `3.750000` | `3.750000` | **`3.000000`** | `3.000000` |
| `6` | `2-slot` | — | — | — | — | — | **`3.333333`** | `3.333333` |
| `8` | `cyclic` / `xor` | `1.11e-16` | `1.57e-16` | **`2.000000`** | `4.875000` | `4.875000` | **`3.500000`** | `3.500000` |
| `12` | `2-slot` | — | — | — | — | — | **`3.666667`** | `3.666667` |
| `16` | `cyclic` / `xor` | `0.00e+00` | `1.39e-16` | **`2.000000`** | `5.437500` | `5.437500` | **`3.750000`** | `3.750000` |
| `32` | `cyclic` / `xor` | `1.11e-16` | `3.34e-16` | **`2.000000`** | `5.718750` | `5.718750` | — | — |

#### Table 1B — Full Multi-Step Quantum Circuit Equivalence, Invariant Subspace, & $k$-Collision Verification

| Circuit $(X, N, A, T)$ | Mode | Max Equiv Err $\|\mathrm{CompAll}\psi^{\mathrm{comp}} - \psi^{\mathrm{pur}}\|_2$ | Max Supp Leak ($|D|>t$) | Max Zero-Sum Err | Final $p_{\mathrm{coll}, 2}^{\mathrm{comp}}$ | Bound $\frac{8T^3}{9N}$ | Final $p_{\mathrm{coll}, 3}^{\mathrm{comp}}$ | Bound $\frac{1}{8}(\frac{8T^3}{9N})^2$ | Final $p_{\mathrm{true}}$ |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `(3, 2, 2, 4)` | `cyclic` | `7.45e-16` | `0.00e+00` | `3.54e-17` | `0.138878` | `28.4444` | `0.009615` | `101.1358` | `0.480071` |
| `(3, 4, 1, 4)` | `cyclic` | `4.29e-16` | `0.00e+00` | `5.14e-17` | `0.230276` | `14.2222` | `0.013334` | `25.2840` | `0.248532` |
| `(3, 4, 1, 4)` | `xor` | `4.25e-16` | `0.00e+00` | `5.68e-17` | `0.210140` | `14.2222` | `0.011593` | `25.2840` | `0.268295` |
| `(4, 3, 1, 4)` | `cyclic` | `6.40e-16` | `0.00e+00` | `5.59e-17` | `0.330764` | `18.9630` | `0.031230` | `44.9492` | `0.334708` |

#### Table 1C — Adversarial BHT-Style Grover Collision-Amplification Circuits (Querying $x_0 = 0$ + Grover Search for $H(x) = H(0)$)

| Config $(X, N)$ | Query $t$ | Equiv Err | Compressed DB $p_{\mathrm{coll}}$ | Compressed Bound $\frac{8t^3}{9N}$ | True BHT Hit $\Pr[H(x^*) = H(0)]$ | Sharp True Bound $(\frac{2\sqrt{2}}{3}\sqrt{t^3/N} + \frac{2}{\sqrt{N}})^2$ |
|---|---:|---:|---:|---:|---:|---:|
| `(4, 3)` | `0` | `0.00e+00` | `0.000000` | `0.0000` | `0.000000` | `1.3333` |
| `(4, 3)` | `1` | `2.54e-16` | `0.000000` | `0.2963` | `0.333333` | `2.8867` |
| `(4, 3)` | `3` *(1 BHT iter)* | `5.83e-16` | `0.296296` | `8.0000` | **`0.465021`** | `15.8653` |
| `(4, 3)` | `5` *(2 BHT iters)* | `7.51e-16` | `0.621044` | `37.0370` | `0.260174` | `52.4249` |
| `(4, 4)` | `0` | `0.00e+00` | `0.000000` | `0.0000` | `0.000000` | `1.0000` |
| `(4, 4)` | `1` | `1.50e-16` | `0.000000` | `0.2222` | `0.250000` | `2.1650` |
| `(4, 4)` | `3` *(1 BHT iter)* | `2.83e-16` | `0.328125` | `6.0000` | **`0.416667`** | `11.8990` |
| `(4, 4)` | `5` *(2 BHT iters)* | `3.64e-16` | `0.630208` | `27.7778` | `0.157407` | `39.3187` |

#### Table 1D — Concrete Bitcoin Core `#3338` Merkle Collision Query Floors (`p = 1/2`, Bitwise-XOR `SHA-256`)

| Hash Width / Scheme | Output Bits | BHT $N^{1/3}$ Exponent | Zhandry Sharp $\log_2 T$ (`p = 1/2`) | Lean 4 Certified Unconditional Floor |
|---|---:|---:|---:|---|
| `SHRINCS-128` / `SLH-DSA-128` *(unsalted raw)* | `128` | `42.667 b` | **`42.390 b`** | **`T > 2^{42}`** (`bitcoin_shrincs_zhandry_collision_floors_128`) |
| `SLH-DSA-192` *(unsalted raw)* | `192` | `64.000 b` | **`63.723 b`** | **`T > 2^{63}`** (`bitcoin_shrincs_zhandry_collision_floors_192`) |
| `SHA-256` / `SHRINCS-256` *(raw Merkle)* | `256` | `85.333 b` | **`85.057 b`** | **`T > 2^{85}`** (`bitcoin_shrincs_zhandry_collision_floors_256`) |

---

## 2. Part 2 — Multi-Target BBBV ($\Omega(\sqrt{N/M})$) & QROM `PK.seed || ADRS` Salting Restoration

### 2.1 Sharp Multi-Target BBBV Proof (`multitarget_bbbv_average_sq_dist_le`)

For any $1 \le M \le N$, any subset $S \subseteq \mathrm{Fin}\; N$ with $|S| = M$, and any $T$-query unitary oracle algorithm `alg : MultiTargetBBBVAlgo N A T`:
1. **Hybrid Telescoping (`multitarget_hybrid_telescoping`):**
   $$\|\psi_T^{(S)} - \psi_T^{(\emptyset)}\|_2 \;\le\; 2 \sum_{j=0}^{T-1} \sqrt{\sum_{x \in S} W_j(x)},$$
   where $W_j(x) = \sum_{a \in \mathrm{Fin}\; A} |\psi_j^{(\emptyset)}(x, a)|^2$ satisfies $\sum_{x \in \mathrm{Fin}\; N} W_j(x) = 1$.
2. **Cauchy–Schwarz + Exact Binomial Double-Counting (`multitarget_bbbv_average_sq_dist_le`):**
   $$\sum_{|S|=M} \|\psi_T^{(S)} - \psi_T^{(\emptyset)}\|_2^2 \;\le\; 4 T \sum_{j=0}^{T-1} \sum_{x \in \mathrm{Fin}\; N} W_j(x) \cdot \binom{N - 1}{M - 1} \;=\; 4 T^2 \binom{N - 1}{M - 1} \;=\; \frac{4 M T^2}{N} \binom{N}{M}.$$
   Dividing by $\binom{N}{M}$ yields the exact sharp bound $\mathbb{E}_{|S|=M}[\|\psi_T^{(S)} - \psi_T^{(\emptyset)}\|_2^2] \le \frac{4 M T^2}{N}$, forcing $T \ge \frac{\delta}{2}\sqrt{N/M}$ (`multitarget_quantum_preimage_lb`) and $T \ge \frac{\varepsilon}{4}\sqrt{N/M}$ for any projective measurement gap $\varepsilon$ (`multitarget_acceptProb_query_lb`).

### 2.2 Unified QROM Per-Input Target-Map & `PK.seed || ADRS` Salting Proof

Let `tgt : Fin X → Finset (Fin N)` assign an arbitrary target subset to each domain input $x$, with uniform cardinality cap $\forall x,\; |\mathrm{tgt}(x)| \le B$.
- **One-step progression (`zhandry_targetMap_step`):** Using `cOSlot_sharp_target_bound` on slot $x$ with target set $\mathrm{tgt}(x)$, the database hit amplitude grows by at most $\sqrt{2 B / N}$ per query, so after $T$ queries $\|\Pi_{\mathrm{hit}} |\psi_T^{\mathrm{comp}}\rangle\|_2 \le T \sqrt{2 B / N}$.
- **One-slot decompression extraction (`one_slot_stdDecomp_extraction_bound`):** Decompressing slot $x^* = \mathrm{outX}(r)$ maps hit-free databases into $H(x^*) \in \mathrm{tgt}(x^*)$ with norm at most $\sqrt{2 B / N}$ (in fact $\sqrt{B / N}$ on $\mathcal{H}_{\mathrm{comp}}$!).
- **Combined QROM Bound (`zhandry_targetMap_true_prob_le`):**
  $$\sqrt{\Pr\bigl[H(x^*) \in \mathrm{tgt}(x^*)\bigr]} \;\le\; (T + 1)\sqrt{\frac{2 B}{N}} \;\;\Longrightarrow\;\; \Pr\bigl[H(x^*) \in \mathrm{tgt}(x^*)\bigr] \;\le\; \frac{2 B (T + 1)^2}{N}.$$
- **Specialization 1 — Unsalted Multi-Target (`zhandry_unsalted_multitarget_preimage_le`):** Setting `tgt _ := Y_tgt` ($|Y_{\mathrm{tgt}}| = M$) gives $B = M \implies \Pr \le \frac{2 M (T + 1)^2}{N}$.
- **Specialization 2 — `PK.seed || ADRS`-Salted (`zhandry_salted_adrs_multitarget_preimage_le`):** Setting `tgt x := { y_target i | salt i = tag x }` where `Function.Injective salt` implies $|\mathrm{tgt}(x)| \le 1$ for every $x$, so $B = 1 \implies \Pr \le \frac{2 (T + 1)^2}{N}$ (**zero $M$-dependence**!).

### 2.3 Exp 2 Live Numerical Verification Tables (`exp2_multitarget_utxo_and_salting.py`, `0.080s`)

#### Table 2A — Exhaustive Multi-Target Grover BBBV Saturation Across All $\binom{N}{M}$ Subsets

| $(N, M)$ | $\binom{N}{M}$ | $T=1$ Avg $d^2$ | Bound $\frac{4M}{N}$ | **$T=1$ Ratio** | $T=2$ Avg $d^2$ | $T=2$ Ratio | $T=1$ Grover $p_{\mathrm{succ}}$ | $T=2$ Grover $p_{\mathrm{succ}}$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `(8, 1)` | `8` | `0.5000` | `0.5000` | **`1.000000`** | `1.7500` | `0.875000` | `0.781250` | `0.945313` |
| `(8, 2)` | `28` | `1.0000` | `1.0000` | **`1.000000`** | `3.0000` | `0.750000` | `1.000000` | `0.250000` |
| `(8, 3)` | `56` | `1.5000` | `1.5000` | **`1.000000`** | `3.7500` | `0.625000` | `0.843750` | `0.023438` |
| `(12, 3)` | `220` | `1.0000` | `1.0000` | **`1.000000`** | `3.0000` | `0.750000` | `1.000000` | `0.250000` |
| `(16, 4)` | `1,820` | `1.0000` | `1.0000` | **`1.000000`** | `3.0000` | `0.750000` | `1.000000` | `0.250000` |

#### Table 2B — Exact QROM Unsalted vs. `ADRS`-Salted Single-Step & Extraction Operator Norms

| $(N, M, T)$ | Unsalted Step $\sigma_{\max}^2$ | Unsalted Bound $\frac{2M}{N}$ | **Salted Step $\sigma_{\max}^2$** | **Salted Bound $\frac{2}{N}$** | Unsalted Extract $\sigma_{\max}^2$ | Salted Extract $\sigma_{\max}^2$ | Salting Query Gain ($\sqrt{M}$) |
|---|---:|---:|---:|---:|---:|---:|---:|
| `(16, 2, 2)` | `0.247598` | `0.250000` | **`0.125000`** | `0.125000` | `0.234375` | `0.121094` | `1.414×` |
| `(16, 4, 2)` | `0.476532` | `0.500000` | **`0.125000`** | `0.125000` | `0.437500` | `0.121094` | `2.000×` |
| `(32, 4, 3)` | `0.247008` | `0.250000` | **`0.062500`** | `0.062500` | `0.234375` | `0.061523` | `2.000×` |
| `(32, 8, 3)` | `0.475441` | `0.500000` | **`0.062500`** | `0.062500` | `0.437500` | `0.061523` | `2.828×` |

#### Table 2C — Full Bitcoin UTXO Multi-Target Security Budget (`p = 1/2`, Exact `4 M T² = N`)

| Scheme | Hash Bits | Target Pool $M$ | Context | Unsalted $\log_2 T$ Floor | Salted `ADRS` $\log_2 T$ Floor | Bits Lost Unsalted | Critical Break? |
|---|---:|---:|---|---:|---:|---:|:---:|
| `SHRINCS-128` | `128` | `1` | Single target | `63.0` | `63.0` | `0.0` | No |
| `SHRINCS-128` | `128` | `2^{20}` | Small batch (~1M) | `53.0` | `63.0` | `10.0` | **YES** |
| `SHRINCS-128` | `128` | `2^{32}` | Global Bitcoin UTXO set (~4.3B) | **`47.0`** | **`63.0`** | **`16.0`** | **YES** |
| `SHRINCS-128` | `128` | `2^{48}` | Large tree/node pool | `39.0` | `63.0` | `24.0` | **YES** |
| `SHRINCS-128` | `128` | `2^{64}` | Lifetime `WOTS+`/`FORS` calls | **`31.0`** | **`63.0`** | **`32.0`** | **CATASTROPHIC** |
| `SLH-DSA-192` | `192` | `1` / `2^{32}` / `2^{64}` | Single / UTXO / Lifetime | `95.0` / `79.0` / `63.0` | **`95.0`** | `0 / 16 / 32` | No |
| `SHRINCS-256` | `256` | `1` / `2^{32}` / `2^{64}` | Single / UTXO / Lifetime | `127.0` / `111.0` / **`95.0`** | **`127.0`** | `0 / 16 / 32` | No |

---

## 3. Part 3 — Lattice `SIS`, Negacyclic `Module-SIS`, Kernel-Verified Primes/NTT, & Discrete Minkowski First Theorem

### 3.1 Key Formalized Lattice Theorems (`Section3LatticeSISAndMinkowski`)

1. **Exact Bidirectional Ajtai `SIS` $\iff$ Collision (`sis_collision_iff_short_kernel`):**
   - Forward (`ajtai_collision_to_sis`): $u \ne v \in [-B, B]^m$ with $A u = A v \implies z := u - v \ne 0$, $\|z\|_\infty \le 2B$, $A z = 0$.
   - Converse (`sis_to_ajtai_collision`): $z \ne 0$ with $\|z\|_\infty \le 2B$ and $A z = 0 \implies u_j := (z_j + 1)/2$ (integer floor div), $v_j := u_j - z_j$ satisfy $u \ne v$, $u, v \in [-B, B]^m$, and $A u = A v$!
   - Non-triviality (`sis_nontrivial_mod_q`): whenever $2\beta < q$ (in fact $\beta < q$ suffices for integer $\ne 0$ mod $q$), any `SIS` solution with $\|z\|_\infty \le \beta$ is nonzero modulo $q$.
   - Norm conversion (`sis_linf_to_l2_sq`): $\|z\|_\infty \le \beta \implies \|z\|_2^2 \le m \beta^2$.
2. **Negacyclic Ring $\mathbb{Z}_q[X]/(X^N + 1)$ & `Module-SIS` Flattening (`negacyclicMul_comm`, `negacyclicMul_X_pow_N`, `module_sis_iff_flattened_ajtai_sis`):**
   - Defined exact negacyclic matrix `negacyclicMat a` with $(M_a)_{i, j} = a_{i - j}$ ($j \le i$) and $-a_{N + i - j}$ ($j > i$).
   - Proved commutativity (`negacyclicMul_comm`), additivity (`negacyclicMul_add`), exact $X$-shift (`negacyclicMul_X_apply`), and exact **$X^N = -1$ (`negacyclicMul_X_pow_N`)**.
   - Proved exact equivalence `module_sis_iff_flattened_ajtai_sis` between `Module-SIS` over $R_{N, q}^{k \times \ell}$ and flattened $(kN) \times (\ell N)$ Ajtai `SIS` over $\mathbb{Z}_q$!
3. **Kernel-Verified NIST Lattice Primes & NTT Primitive Roots:**
   - `mldsa_q = 8380417 = 2^23 - 2^13 + 1`: proved `Nat.Prime` (`mldsa_q_prime`) via Lucas certificate (`g = 10`, $q - 1 = 2^{13} \cdot 3 \cdot 11 \cdot 31$); FIPS 204 512th root $\zeta = 1753$ certified $\zeta^{256} = -1, \zeta^{512} = 1$ (`mldsa_ntt_512th_root`).
   - `falcon_q = 12289 = 3 · 2^12 + 1`: proved `Nat.Prime` (`falcon_q_prime`) via Lucas certificate (`g = 11`, $q - 1 = 2^{12} \cdot 3$); 2048th root $\zeta = 7$ certified $\zeta^{1024} = -1, \zeta^{2048} = 1$ (`falcon_ntt_2048th_root`).
4. **Discrete Minkowski First Theorem / Dirichlet Pigeonhole (`pigeonhole_sis_solution_exists`):**
   - Mapping $\{0, \dots, B\}^m \to (\mathrm{ZMod}\; q)^n$ via `ajtaiHash A`: whenever $q^n < (B + 1)^m$, `Fintype.exists_ne_map_eq_of_card_lt` yields distinct $x_1 \ne x_2 \in \{0, \dots, B\}^m$ with $A x_1 = A x_2$, so $z := x_1 - x_2$ is a nonzero `SIS` vector with $\|z\|_\infty \le B$!
   - **Concrete Lean 4 Instantiations:**
     - `falcon512_minkowski_sis_guaranteed`: EVERY $512 \times 1024$ matrix over $\mathbb{Z}_{12289}$ has a nontrivial modular kernel vector with $\|z\|_\infty \le 110$ (since $12289 < 111^2 = 12321$).
     - `mldsa44_minkowski_sis_guaranteed`: EVERY $1024 \times 2048$ matrix over $\mathbb{Z}_{8380417}$ has a nontrivial modular kernel vector with $\|z\|_\infty \le 2894$ (since $8380417 < 2895^2 = 8381025$).

### 3.2 Exp 3 Lattice Witnesses & NIST Parameter Audit Table (`exp3_lattice_sis_minkowski_and_scorecard.py`, `0.048s`)

- **Toy Ajtai Pigeonhole & Converse Witness (`q=17, n=2, m=4, B=4`):** $(B+1)^m = 625 > 289 = q^n$; for $A = \begin{pmatrix}1 & 3 & 5 & 11\\ 2 & 7 & 13 & 4\end{pmatrix}$, $x_1 = [0, 0, 2, 3] \ne x_2 = [0, 3, 0, 0]$ collide at $[9, 4] \pmod{17}$, giving kernel $z = [0, -3, 2, 3]$ ($\|z\|_\infty = 3, \|z\|_2^2 = 22$), and midpoint splitting recovers $u = [0, -2, 2, 2], v = [0, 1, 0, -1] \in [-2, 2]^4$ with $u - v = z$ and $A u = A v \pmod{17}$!
- **Toy `Module-SIS` Negacyclic Flattening (`q=17, N=4, k=2, ℓ=3`):** Exact matrix-vector identity verified across random ring matrices and integer vectors.

| NIST Lattice Parameter Set | $q$ | $(N, k, \ell)$ | Witness (`pk` + `sig`) | Minkowski $\lfloor q^{k/(k+\ell)} \rfloor$ (`\|z\|_\infty`) | Spec BKZ $\beta$ (MSIS / MLWE) | Classical Core-SVP (`0.292 β`) | Quantum Core-SVP (`0.265 β`) |
|---|---:|---|---:|---:|---:|---:|---:|
| **`ML-DSA-44`** *(FIPS 204 Cat 2)* | `8380417` | `(256, 4, 4)` | `1,312 + 2,420 = 3,732 B` | **`2,894`** *(Lean-certified!)* | `423` / `466` | `123.5 b` | `112.1 b` |
| **`ML-DSA-65`** *(FIPS 204 Cat 3)* | `8380417` | `(256, 6, 5)` | `1,952 + 3,309 = 5,261 B` | `5,974` | `622` / `660` | `181.6 b` | `164.8 b` |
| **`ML-DSA-87`** *(FIPS 204 Cat 5)* | `8380417` | `(256, 8, 7)` | `2,592 + 4,627 = 7,219 B` | `4,925` | `859` / `864` | `250.8 b` | `227.6 b` |
| **`Falcon-512`** *(FN-DSA Cat 1)* | `12289` | `(512, 1, 2)` | `897 + 666 = 1,563 B` | **`110`** *(Lean-certified!)* | `411` *(est. `412`)* | `120.0 b` | `108.9 b` |
| **`Falcon-1024`** *(FN-DSA Cat 5)* | `12289` | `(1024, 1, 2)` | `1,793 + 1,280 = 3,073 B` | **`110`** *(Lean-certified!)* | `950` *(est. `954`)* | `277.4 b` | `251.8 b` |

---

## 4. Pure-Stdlib Zero-Float Exact Witness Verifier Log

```text
$ PYTHONDONTWRITEBYTECODE=1 python3 sketches/colab-zhandry-collision-lattice-pq/verify_exact_witnesses.py
[PASS] 1. Exact rational StdDecomp, cO_u (XOR), sharp constants (2, 6-9/N, 4-4/N)
[PASS] 2. Exact rational multi-target BBBV saturation (ratio == 1) & binomial identities
[PASS] 3. Exact integer Bitcoin Core #3338 Zhandry collision & UTXO multi-target floors
[PASS] 4. Exact ML-DSA/Falcon primes, NTT roots, Ajtai SIS witnesses & Minkowski thresholds

ALL 4/4 EXACT ZERO-FLOAT WITNESS SUITES PASSED 100%.
```

- **Script wall-clock timings:** `exp1 = 0.084s`, `exp2 = 0.080s`, `exp3 = 0.048s`, `verify_exact_witnesses = 0.333s`; `results.json = 36,787 bytes (35.92 KB < 500 KB)`.

---

## 5. Verbatim Lean 4 Build, `lake exe axioms`, & `#print axioms` Audit Logs

### 5.1 Verbatim `lake build` & `lake exe axioms` Output

```text
$ LEAN_NUM_THREADS=2 taskset -c 0-3 lake build RhoFloor.ZhandryCollisionAndLatticePQFloor
Build completed successfully (4377 jobs).

$ LEAN_NUM_THREADS=2 taskset -c 0-3 lake exe axioms RhoFloor.ZhandryCollisionAndLatticePQFloor
RhoFloor.ZhandryCollisionAndLatticePQFloor: 556 decls checked, bad=0
TOTAL: 1 modules, 556 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
```

### 5.2 Verbatim `#print axioms` on All 51 Headline Theorems

```text
'RhoFloor.ZhandryCollisionAndLatticePQFloor.stdDecompApply_involutive' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ZhandryCollisionAndLatticePQFloor.stdDecompApply_preserves_l2Sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ZhandryCollisionAndLatticePQFloor.cOSlot_preserves_l2Sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ZhandryCollisionAndLatticePQFloor.cOSlot_closed_form_some' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ZhandryCollisionAndLatticePQFloor.cOSlot_sharp_target_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ZhandryCollisionAndLatticePQFloor.cOSlot_unrestricted_target_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ZhandryCollisionAndLatticePQFloor.compAll_emptyDB_eq_unif' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ZhandryCollisionAndLatticePQFloor.compAllState_cO_eq_phO'_compAllState' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ZhandryCollisionAndLatticePQFloor.compressed_equiv_purified' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ZhandryCollisionAndLatticePQFloor.compressed_db_size_le_queries' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ZhandryCollisionAndLatticePQFloor.compressed_zero_sum_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ZhandryCollisionAndLatticePQFloor.zhandry_k_collision_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ZhandryCollisionAndLatticePQFloor.zhandry_collision_step_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ZhandryCollisionAndLatticePQFloor.zhandry_collision_step_general' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ZhandryCollisionAndLatticePQFloor.zhandry_k_collision_prob_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ZhandryCollisionAndLatticePQFloor.zhandry_compressed_coll_prob_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ZhandryCollisionAndLatticePQFloor.zhandry_one_query_zero_coll' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ZhandryCollisionAndLatticePQFloor.two_slot_stdDecomp_extraction_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ZhandryCollisionAndLatticePQFloor.zhandry_two_slot_extraction_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ZhandryCollisionAndLatticePQFloor.zhandry_true_collision_sqrt_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ZhandryCollisionAndLatticePQFloor.zhandry_true_collision_prob_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ZhandryCollisionAndLatticePQFloor.zhandry_quantum_collision_query_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ZhandryCollisionAndLatticePQFloor.bitcoin_shrincs_zhandry_collision_floors_256' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ZhandryCollisionAndLatticePQFloor.bitcoin_shrincs_zhandry_collision_floors_192' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ZhandryCollisionAndLatticePQFloor.bitcoin_shrincs_zhandry_collision_floors_128' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ZhandryCollisionAndLatticePQFloor.multitarget_hybrid_telescoping' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ZhandryCollisionAndLatticePQFloor.multitarget_bbbv_average_sq_dist_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ZhandryCollisionAndLatticePQFloor.multitarget_quantum_preimage_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ZhandryCollisionAndLatticePQFloor.multitarget_acceptProb_query_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ZhandryCollisionAndLatticePQFloor.one_slot_stdDecomp_extraction_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ZhandryCollisionAndLatticePQFloor.zhandry_targetMap_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ZhandryCollisionAndLatticePQFloor.zhandry_targetMap_true_prob_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ZhandryCollisionAndLatticePQFloor.zhandry_unsalted_multitarget_preimage_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ZhandryCollisionAndLatticePQFloor.zhandry_salted_adrs_multitarget_preimage_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ZhandryCollisionAndLatticePQFloor.bitcoin_utxo_multitarget_shrincs_audit' depends on axioms: [propext]
'RhoFloor.ZhandryCollisionAndLatticePQFloor.shrincs_128_salted_utxo_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ZhandryCollisionAndLatticePQFloor.sha256_256_unsalted_2_64_utxo_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ZhandryCollisionAndLatticePQFloor.sis_collision_iff_short_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ZhandryCollisionAndLatticePQFloor.negacyclicMul_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ZhandryCollisionAndLatticePQFloor.negacyclicMul_X_pow_N' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ZhandryCollisionAndLatticePQFloor.module_sis_iff_flattened_ajtai_sis' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ZhandryCollisionAndLatticePQFloor.mldsa_q_prime' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ZhandryCollisionAndLatticePQFloor.mldsa_ntt_512th_root' depends on axioms: [propext, Quot.sound]
'RhoFloor.ZhandryCollisionAndLatticePQFloor.falcon_q_prime' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ZhandryCollisionAndLatticePQFloor.falcon_ntt_2048th_root' depends on axioms: [propext, Quot.sound]
'RhoFloor.ZhandryCollisionAndLatticePQFloor.pigeonhole_sis_solution_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ZhandryCollisionAndLatticePQFloor.pigeonhole_symbox_collision_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ZhandryCollisionAndLatticePQFloor.nist_lattice_minkowski_thresholds' depends on axioms: [propext]
'RhoFloor.ZhandryCollisionAndLatticePQFloor.falcon512_minkowski_sis_guaranteed' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ZhandryCollisionAndLatticePQFloor.mldsa44_minkowski_sis_guaranteed' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ZhandryCollisionAndLatticePQFloor.bitcoin_3338_five_way_security_comparison' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 5.3 Complete Public Declaration Inventory (`RhoFloor/ZhandryCollisionAndLatticePQFloor.lean`, `4,320` lines, `556` kernel-checked decls)

- **Section 0 — Finite-Dimensional Quantum Primitives & Oracle Character Systems (`7` public defs/structures):**
  `l2Sq`, `l2Norm`, `measProb`, `PhaseOracleChar`, `cyclicChar`, `bitDotCount`, `xorChar` (plus helper norms, Cauchy–Schwarz, triangle inequality, and unitary invariance lemmas).
- **Section 1 — Zhandry (2019) Compressed-Oracle $\Omega(N^{1/3})$ Quantum Collision & $k$-Collision Lower Bounds (`68` public decls):**
  `stdDecompMat`, `stdDecompApply`, `stdDecompApply_involutive`, `stdDecompApply_preserves_l2Sq`, `phOSlot`, `cOSlot`, `cOSlot_preserves_l2Sq`, `cOSlot_zero_eq_id`, `cOSlot_preserves_sum_some`, `cOSlot_closed_form_some`, `cOSlot_sharp_target_bound`, `cOSlot_unrestricted_target_bound`, `DB`, `AlgReg`, `FullState`, `emptyDB`, `dbSupportSize`, `dbMult`, `dbHasKCollision`, `dbHasCollision`, `applySlotOp`, `compList`, `compAll`, `compAll_involutive`, `compAll_preserves_l2Sq`, `compAllState`, `compAllState_involutive`, `compAllState_preserves_l2Sq`, `emptyDBVec`, `unifDBVec`, `compAll_emptyDB_eq_unif`, `cO`, `phO'`, `cO_preserves_l2Sq`, `compAllState_cO_eq_phO'_compAllState`, `algMatrixStep`, `CompressedOracleAlgo`, `CompressedOracleAlgo.compState`, `CompressedOracleAlgo.purifiedState`, `compressed_equiv_purified`, `compState_l2Sq`, `compressed_db_size_le_queries`, `HasZeroSum`, `compressed_zero_sum_invariant`, `projDB`, `projKColl`, `projColl`, `projNoColl`, `restMult`, `restSupportSize`, `zhandry_k_collision_step`, `zhandry_collision_step_sharp`, `zhandry_collision_step_general`, `zhandry_k_collision_norm_le`, `zhandry_k_collision_prob_le`, `zhandry_compressed_coll_norm_le`, `zhandry_compressed_coll_prob_le`, `zhandry_one_query_zero_coll`, `two_slot_stdDecomp_extraction_bound`, `dbValidPairCollision`, `trueCollisionProb`, `zhandry_two_slot_extraction_bound`, `zhandry_true_collision_sqrt_le`, `zhandry_true_collision_prob_le`, `zhandry_quantum_collision_query_lb`, `bitcoin_shrincs_zhandry_collision_floors_256`, `bitcoin_shrincs_zhandry_collision_floors_192`, `bitcoin_shrincs_zhandry_collision_floors_128`.
- **Section 2 — Multi-Target BBBV ($\Omega(\sqrt{N/M})$) & QROM `PK.seed || ADRS` Salting Restoration (`19` public decls):**
  `phaseOracleSet`, `MultiTargetBBBVAlgo`, `MultiTargetBBBVAlgo.markedState`, `MultiTargetBBBVAlgo.emptyState`, `multitarget_hybrid_telescoping`, `multitarget_bbbv_average_sq_dist_le`, `multitarget_quantum_preimage_lb`, `multitarget_acceptProb_query_lb`, `dbHitsTargetMap`, `one_slot_stdDecomp_extraction_bound`, `zhandry_targetMap_step`, `trueTargetMapProb`, `zhandry_targetMap_true_prob_le`, `zhandry_unsalted_multitarget_preimage_le`, `saltedTargetMap`, `zhandry_salted_adrs_multitarget_preimage_le`, `bitcoin_utxo_multitarget_shrincs_audit`, `shrincs_128_salted_utxo_floor`, `sha256_256_unsalted_2_64_utxo_floor`.
- **Section 3 — Ajtai `SIS`, Negacyclic `Module-SIS`, Kernel-Verified NIST Lattice Primes & NTT Roots, & Discrete Minkowski First Theorem (`33` public decls):**
  `ajtaiHash`, `InSymBox`, `IsSISSolution`, `ajtai_collision_to_sis`, `sis_to_ajtai_collision`, `sis_collision_iff_short_kernel`, `sis_nontrivial_mod_q`, `sis_linf_to_l2_sq`, `negacyclicMat`, `negacyclicMul`, `negacyclicMul_comm`, `negacyclicMul_add`, `negacyclicX`, `negacyclicOne`, `negacyclicMul_X_apply`, `negacyclicMul_X_pow_N`, `moduleSisEval`, `moduleSisFlattenMat`, `module_sis_iff_flattened_ajtai_sis`, `mldsa_q`, `falcon_q`, `mldsa_q_form`, `falcon_q_form`, `mldsa_q_prime`, `mldsa_ntt_512th_root`, `falcon_q_prime`, `falcon_ntt_2048th_root`, `pigeonhole_sis_solution_exists`, `pigeonhole_symbox_collision_exists`, `nist_lattice_minkowski_thresholds`, `falcon512_minkowski_sis_guaranteed`, `mldsa44_minkowski_sis_guaranteed`, `bitcoin_3338_five_way_security_comparison`.
