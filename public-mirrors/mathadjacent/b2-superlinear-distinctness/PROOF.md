# Mathematical Proof & Lean 4 Concordance: `b2-superlinear-distinctness`

This document gives a self-contained mathematical exposition of the formalization in [`b2-superlinear-distinctness`](./README.md) and maps every step to its exact Lean 4 declaration.

---

## 1. Circuit Model and Explicit Boolean Functions

### 1.1 Unrestricted Full-`B_2` Circuits

Let $B_2 = \{\mathrm{op} : \{0,1\}^2 \to \{0,1\}\}$ be the full basis of all 16 binary Boolean operations (`B2Op`). A straight-line circuit $C \in \mathrm{B2Circuit}\;n\;m$ of size $S = |C|$ consists of:

- $n$ primary input wires (`B2Wire.input i`, $i \in \mathrm{Fin}\;n$),
- free Boolean constant wires (`B2Wire.const b`, $b \in \{0,1\}$),
- $S$ sequential gates (`B2Program n S`), where gate $u \in \mathrm{Fin}\;S$ computes $\mathrm{op}_u(\mathrm{val}(l_u), \mathrm{val}(r_u))$ on two strictly earlier wires $l_u, r_u \in \mathrm{B2Wire}\;n\;u$ (arbitrary fan-out and arbitrary depth),
- $m$ designated output wires (`C.outputs : Fin m → B2Wire n S`).

### 1.2 Element Distinctness and All-Lengths Padding

For $w \in \mathbb{N}$, define the block bit-length
$$\mathrm{listBits}(w) := 2w \cdot 2^w.$$
Given $x \in \{0,1\}^{\mathrm{listBits}(w)}$, partition $x$ into $2^w$ consecutive records of $2w$ bits each:
$$\mathrm{record}_w(x)(j)(k) := x_{j \cdot (2w) + k} \qquad (j \in \mathrm{Fin}\;2^w,\; k \in \mathrm{Fin}\;2w).$$
Then `elementDistinctness w x : Bool` returns `true` iff $\mathrm{record}_w(x) : \mathrm{Fin}\;2^w \to (\mathrm{Fin}\;2w \to \{0,1\})$ is injective (all $2^w$ records are pairwise distinct).

For an arbitrary input length $n \in \mathbb{N}$, let $w = \mathrm{maxDistinctnessW}(n)$ be the largest $w \in \mathbb{N}$ such that $\mathrm{listBits}(w) \le n$ (computed directly by bounded downward search from $n$, since $w \le \mathrm{listBits}(w)$ for all $w$). Then `paddedDistinctness n x` evaluates `elementDistinctness w` on the prefix $(x_0, \dots, x_{\mathrm{listBits}(w)-1})$ and ignores the remaining $n - \mathrm{listBits}(w)$ bits.

For $t \in \mathbb{N}$ and $x \in \{0,1\}^{t \cdot \mathrm{listBits}(w)}$, `batchSlice w t x j` extracts the $j$-th consecutive block of $\mathrm{listBits}(w)$ bits; `batchElementDistinctness w t x : Fin t → Bool` evaluates `elementDistinctness w` on every block; and `batchElementDistinctnessAnd w t x : Bool` is their conjunction.

---

## 2. Linear-Size Compiler: Unrestricted `B2Circuit N 1` → Trivalent `Net F`

### 2.1 Trivalent Directed Multigraph (`circuitDiagram F C`)

Let $F$ be any field and let $C : \mathrm{B2Circuit}\;N\;1$ have size $S = C.\mathrm{size}$. We construct a trivalent directed multigraph $G = \mathrm{circuitDiagram}\;F\;C : \mathrm{Diagram}\;F\;(\mathrm{word}\;N)\;\mathrm{.unit}$ (from `OAI.LinearAlgebra.MatrixExponent.Diagram.Basic`) as follows.

Let $W := \mathrm{B2Wire}\;N\;S$ (cardinality $N + S + 2$) be the finite set of all wire identifiers, and let
$$\mathrm{Consumers}(S) := (\mathrm{Fin}\;S \times \{0,1\}) \sqcup \{\star\}$$
(cardinality $2S + 1$) index all wire-consumer slots: the left input $(u, \mathrm{false})$ and right input $(u, \mathrm{true})$ of every gate $u \in \mathrm{Fin}\;S$, plus the single circuit output $\star$. Each consumer $c$ reads a unique wire $\mathrm{readWire}(c) \in W$.

For each wire $w \in W$, let $d(w) := |\{c \in \mathrm{Consumers}(S) \mid \mathrm{readWire}(c) = w\}|$ be its fan-out, and fix a bijection $\mathrm{useEquiv}_w : \{c \mid \mathrm{readWire}(c) = w\} \simeq \mathrm{Fin}\;d(w)$. Equivalently, $\mathrm{CopyIdx} := \Sigma_{w \in W} \mathrm{Fin}\;d(w) \simeq \mathrm{Consumers}(S)$ has cardinality $2S + 1$.

**Vertices $V$ (total arity $\le 3$ at every vertex):**
1. **Producers** ($w \in W$, $|W| = N + S + 2$ vertices):
   - Input buffer ($w = \mathrm{input}\;i$): `bit → bit` (arity $2$), table $\mathbf{1}[a = b]$.
   - Constant source ($w = \mathrm{const}\;b$): `unit → bit` (arity $1$), table $\mathbf{1}[c = b]$.
   - Binary gate ($w = \mathrm{gate}\;u$): `pair bit bit → bit` (arity $3$), table $\mathbf{1}[\mathrm{op}_u(a, b) = c]$.
2. **Fan-out copy chain** ($\langle w, k \rangle \in \mathrm{CopyIdx}$, $2S + 1$ vertices):
   - Copy node: `bit → pair bit bit` (arity $3$), table $\mathbf{1}[a = b \land a = c]$.
3. **Terminal chain discards** ($w \in W$, $N + S + 2$ vertices):
   - Discard node: `bit → unit` (arity $1$), constant table $1$.
4. **Output pin** ($1$ vertex):
   - Pin node: `bit → unit` (arity $1$), table $\mathbf{1}[b = \mathrm{true}]$.

**Total vertex count (`circuitDiagram_card_V`):**
$$|V| = (N + S + 2) + (2S + 1) + (N + S + 2) + 1 = 4S + 2N + 6.$$

**Internal edges $E := \mathrm{ChainEdge} \sqcup \mathrm{Consumers}(S)$,** where $\mathrm{ChainEdge} := \Sigma_{w \in W} \mathrm{Fin}(d(w) + 1)$:
- Every producer $w$ outputs onto $\mathrm{chain}(w, 0)$.
- Copy vertex $\langle w, k \rangle$ reads $\mathrm{chain}(w, k)$, delivers one copy to consumer edge $\mathrm{copyEquiv}\langle w, k \rangle$, and forwards the second copy to $\mathrm{chain}(w, k + 1)$.
- Discard vertex $w$ absorbs $\mathrm{chain}(w, d(w))$.
- Exterior input slot $i$ connects to input buffer $\mathrm{input}\;i$; consumer edges $(u, \mathrm{false})$ and $(u, \mathrm{true})$ connect to gate $u$; consumer edge $\star$ connects to the output pin.

### 2.2 Exact Tensor Evaluation (`circuitDiagram_eval` & `net_of_b2Circuit`)

For any exterior input $x \in \mathrm{Val}(\mathrm{word}\;N)$, define the canonical edge assignment $z_0(x) : E \to \{0,1\}$ by assigning every edge originating from wire $w$ its true circuit value $C.\mathrm{program}.\mathrm{trace}\;(\mathrm{wordToFin}\;x)\;w$.

- **Uniqueness (`prod_eq_zero_of_ne_canonical`):** Suppose $z : E \to \{0,1\}$ has nonzero vertex product $\prod_{v \in V} G.\mathrm{vertex}(x, (), z, v) \ne 0$. Then every vertex weight is nonzero. Input buffers and constant sources pin $\mathrm{chain}(w, 0)$ for inputs and constants; along any wire $w$, once $\mathrm{chain}(w, 0)$ matches $\mathrm{trace}(w)$, induction on $k < d(w)$ through the copy chain pins every $\mathrm{chain}(w, k)$ and every consumer edge reading $w$ to $\mathrm{trace}(w)$. Strong induction on gate index $u < S$ (using acyclicity `B2Program.getGate_lt`) pins every gate's output $\mathrm{chain}(\mathrm{gate}\;u, 0)$ and hence its entire fan-out chain. Thus $z = z_0(x)$.
- **Value at $z_0(x)$:** Every producer, copy, and discard vertex evaluates to $1$, while the output pin evaluates to $\mathbf{1}[C.\mathrm{eval}(\mathrm{wordToFin}\;x)\;0 = \mathrm{true}]$.

Therefore $G.\mathrm{eval}(x, ()) = \sum_z \prod_v G.\mathrm{vertex}(x, (), z, v) = \mathbf{1}[C.\mathrm{eval}(\mathrm{wordToFin}\;x)\;0 = \mathrm{true}]$. Applying `OAI.LinearAlgebra.MatrixExponent.Diagram.net` yields:
$$\mathrm{Net}\;F\;(\mathrm{word}\;N)\;\mathrm{.unit}\;(\lambda x\, \_ \mapsto \mathbf{1}[C.\mathrm{eval}(\mathrm{wordToFin}\;x)\;0 = \mathrm{true}])\;(4S + 2N + 6).$$

### 2.3 Structural Rewiring to `lists w t` (`realizes_of_b2Circuit_batchAnd`)

We construct an explicit bit-slot bijection `listsFlatEquiv w t : slots (word (t * listBits w)) ≃ slots (lists w t)` composing row-major flattening (`flatProdEquiv`) with left-to-right leaf indexing of `tree w` (`treeSlotEquiv`) and list indexing (`listsSlotEquiv`). We prove `flatten w y = List.ofFn (treeLeaf w y)` (`flatten_eq_ofFn`), whence `distinctPower F w t x` agrees identically with $\mathbf{1}[\mathrm{batchElementDistinctnessAnd}\;w\;t\;(\mathrm{wordToFin}(\mathrm{reindex}(\mathrm{listsFlatEquiv}\;w\;t)\;x)) = \mathrm{true}]$ (`distinctPower_eq_batchAnd`).

Pre-composing `net_of_b2Circuit F C` with the zero-vertex rewiring `rewire_reindex (listsFlatEquiv w t)` yields (`realizes_of_b2Circuit_batchAnd`): whenever a single-output circuit $C : \mathrm{B2Circuit}\;(t \cdot \mathrm{listBits}\;w)\;1$ computes `batchElementDistinctnessAnd w t` (i.e., `∀ x, C.eval x 0 = batchElementDistinctnessAnd w t x`),
$$\mathrm{Realizes}\;F\;w\;t\;(4|C| + 3t \cdot \mathrm{listBits}(w) + 6).$$

---

## 3. Superlinear Full-`B_2` Lower Bounds (`SuperlinearBound.lean`)

1. **Upstream Engine (`OAI.LinearAlgebra.MatrixExponent.BatchDescent.manyList_full (ZMod 2)`):**
   There exists an existential $\eta > 0$ such that for all sufficiently large widths $w$ and all $1 \le t \le 2^{w^{1+\eta}}$, every $m$ satisfying `Realizes (ZMod 2) w t m` obeys
   $$t \cdot \mathrm{listBits}(w) \cdot w^\eta < m.$$
2. **Batch Conjunction & Multi-Output Bounds (Theorems 4 & 5):**
   We derive $\sigma := \eta / 2 > 0$ and a corresponding threshold $W_0$ (combining the upstream threshold with $w \ge 1$, $w^\eta \ge 12$ or $14$, and $w^\sigma \ge 8$). For any $C : \mathrm{B2Circuit}\;(t \cdot \mathrm{listBits}\;w)\;1$ computing `batchElementDistinctnessAnd w t`, plugging $m = 4|C| + 3t \cdot \mathrm{listBits}(w) + 6$ gives:
   $$t \cdot \mathrm{listBits}(w) \cdot w^\eta < 4|C| + 5t \cdot \mathrm{listBits}(w) \implies 4|C| > \tfrac{1}{2} t \cdot \mathrm{listBits}(w) \cdot w^\eta \implies |C| \ge t \cdot \mathrm{listBits}(w) \cdot w^\sigma.$$
   For a $t$-output circuit $C : \mathrm{B2Circuit}\;(t \cdot \mathrm{listBits}\;w)\;t$ computing `batchElementDistinctness w t`, appending $t$ AND gates (`B2Circuit.conjOutputs`, exact size $|C| + t$) reduces to the single-output conjunction with $m = 4(|C| + t) + 3t \cdot \mathrm{listBits}(w) + 6 \le 4|C| + 6t \cdot \mathrm{listBits}(w)$, giving the same bound once $w^\eta \ge 14$ and $w^\sigma \ge 8$.
3. **Single-Output Element Distinctness (Theorem 1):**
   Specializing Theorem 4 at $t = 1$ (remapping inputs along `Fin (1 * listBits w) ≃ Fin (listBits w)`) yields $\mathrm{listBits}(w) \cdot w^\sigma \le |C|$ for all $w \ge W_0$ (with $\sigma = \eta / 2$).
4. **All-Input-Lengths `paddedDistinctness n` (Theorems 2 & 3):**
   Let $w = \mathrm{maxDistinctnessW}(n)$. For $n \ge 16$, we have $w \ge 2$ and $n < \mathrm{listBits}(w + 1)$ (`n_lt_listBits_succ_maxW`), giving two elementary inequalities:
   - $\mathrm{listBits}(w + 1) = 4(w + 1)2^w \le 4 \cdot \mathrm{listBits}(w)$, hence $\mathrm{listBits}(w) \ge n / 4$.
   - $\mathrm{listBits}(w + 1) \le 2^{2w + 2}$ (using $w + 1 \le 2^w$), hence $\ln n < (2w + 2)\ln 2 < 4w$, so $w \ge (\ln n)/4$.

   Restricting any circuit $C : \mathrm{B2Circuit}\;n\;1$ computing `paddedDistinctness n` to its first $\mathrm{listBits}(w)$ inputs by substituting `.const false` on padding inputs (`B2Circuit.restrictPrefix`) yields a circuit of the **same size $|C|$** computing `elementDistinctness w`. Halving the exponent again to $\sigma := \sigma_1 / 2 = \eta / 4 > 0$ and deriving a threshold $N_0$ ensuring $n \ge 16$, $(\ln n)^\sigma \ge 4 \cdot 4^{\sigma_1}$, and $w \ge \max(2, W_0)$, we obtain
   $$|C| \ge \mathrm{listBits}(w) \cdot w^{\sigma_1} \ge \frac{n}{4} \cdot \left(\frac{\ln n}{4}\right)^{\sigma_1} \ge n \cdot (\ln n)^\sigma.$$
   For any $c \in \mathbb{R}$, since $(\ln n)^\sigma \to \infty$, choosing a $c$-dependent threshold $N_0(c)$ where $(\ln n)^\sigma > c$ yields Theorem 3 ($c \cdot n < |C|$ for all $n \ge N_0(c)$).

---

## 4. Explicit Quadratic `B_2` Upper Bounds & Non-Constancy (`UpperBound.lean`)

- **Pairwise record inequality (`exists_circuit_record_ne`):** For any two record indices $j_1, j_2 \in \mathrm{Fin}(2^w)$, computing the $2w$ bit-wise XORs (`1` gate each) and folding OR across them (`exists_circuit_any_list`) produces a circuit of size $\le 4w$ deciding $\mathrm{record}_w(x)(j_1) \ne \mathrm{record}_w(x)(j_2)$.
- **Distinctness circuits (Theorems 6 & 7):** For $w = 0$, a $0$-gate `.const true` circuit succeeds (since $|\mathrm{Fin}\;2^0| = 1$). For $w \ge 1$, folding AND over all ordered pairs $(j_1, j_2)$ with $j_1 \ne j_2$ (at most $(2^w)^2$ pairs) costs at most $(2^w)^2 (4w + 1) \le 16 w^2 (2^w)^2 = 4 (\mathrm{listBits}\;w)^2$ gates. Lifting inputs via `B2Circuit.liftPrefix` yields size $\le 4n^2$ for `paddedDistinctness n`. Theorems 6–7 directly witness non-vacuity of Theorems 1–3 (batch witnesses of sizes $\le 4 t (\mathrm{listBits}\;w)^2$ and $\le t(4 (\mathrm{listBits}\;w)^2 + 1)$ for Theorems 4–5 follow by parallel juxtaposition / conjunction, though not exported as separate headline theorems in `Challenge.lean`).
- **Non-constancy (Theorem 8):** For $n \ge 4$, $w = \mathrm{maxDistinctnessW}(n) \ge 1$, so $2^w \ge 2$. Encoding record $j$ as the binary expansion of $j$ (`Nat.testBit`) gives $2^w$ distinct $2w$-bit records (`true`), while the all-`false` vector gives identical records $0$ and $1$ (`false`).

---

## 5. Theorem-to-Lean Concordance

| Headline Theorem | Lean Declaration | Module |
|---|---|---|
| Theorem 1 (Single-output Element Distinctness) | `B2SuperlinearDistinctness.elementDistinctness_b2_size_superlinear` | `B2SuperlinearDistinctness/SuperlinearBound.lean` |
| Theorem 2 (All-input-lengths superlinear bound) | `B2SuperlinearDistinctness.paddedDistinctness_b2_size_superlinear_all_n` | `B2SuperlinearDistinctness/SuperlinearBound.lean` |
| Theorem 3 (Beats every linear constant `c * n`) | `B2SuperlinearDistinctness.paddedDistinctness_b2_size_beats_every_linear_constant` | `B2SuperlinearDistinctness/SuperlinearBound.lean` |
| Theorem 4 (Batch conjunction superlinear bound) | `B2SuperlinearDistinctness.batchElementDistinctnessAnd_b2_size_superlinear` | `B2SuperlinearDistinctness/SuperlinearBound.lean` |
| Theorem 5 (Multi-output batch superlinear bound) | `B2SuperlinearDistinctness.batchElementDistinctness_b2_size_superlinear` | `B2SuperlinearDistinctness/SuperlinearBound.lean` |
| Theorem 6 (Quadratic `B_2` upper bound, `w`) | `B2SuperlinearDistinctness.elementDistinctness_b2_size_upper_bound` | `B2SuperlinearDistinctness/UpperBound.lean` |
| Theorem 7 (Quadratic `B_2` upper bound, `n`) | `B2SuperlinearDistinctness.paddedDistinctness_b2_size_upper_bound` | `B2SuperlinearDistinctness/UpperBound.lean` |
| Theorem 8 (Non-constancy for all `n ≥ 4`) | `B2SuperlinearDistinctness.paddedDistinctness_nonconstant` | `B2SuperlinearDistinctness/UpperBound.lean` |
| Linear `B2Circuit` → `Net F` compiler | `B2SuperlinearDistinctness.net_of_b2Circuit` | `B2SuperlinearDistinctness/B2ToNet.lean` |
| `B2Circuit` → `Realizes F w t` bridge | `B2SuperlinearDistinctness.realizes_of_b2Circuit_batchAnd` | `B2SuperlinearDistinctness/B2ToNet.lean` |
