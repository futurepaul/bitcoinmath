# STRASSEN_UHLIG_PROOFS_7C — Rigorous Proofs of the Strassen–Uhlig Direct-Sum Collapse Theorem, Clean Reversible & Algebraic Analyses, and Non-Planar Tensor Spectra

Complete mathematical companion to `ALIEN_HUNT_7C.md` and `probe_alien7c.py` (`taskset -c 2 python3 -W error -B probe_alien7c.py`: `0.19s`, `36` top-level functions, `0` unused, `0` errors).

---

## 0. Preliminaries: Strassen's 1988 Asymptotic Spectrum & General DAG Models

Let $(S, \oplus, \otimes, \le)$ be a commutative preordered semiring with $0, 1 \in S$, where:
- $\oplus$ is an associative, commutative addition ($a^{\oplus k} := \underbrace{a \oplus \dots \oplus a}_{k}$),
- $\otimes$ is an associative, commutative multiplication distributing over $\oplus$ ($a^{\otimes k} := \underbrace{a \otimes \dots \otimes a}_{k}$),
- $\le$ is a preorder compatible with $\oplus$ and $\otimes$ and admitting a power-universal element $u$ (standardly $2 = 1 \oplus 1$).

By **Strassen's Asymptotic Spectrum Theorem (1988, Theorem 2.4)** (and its modern exposition by Wigderson–Zuiddam 2023), the **asymptotic spectrum** $\Delta(S)$ is the compact Hausdorff space of all monotone semiring homomorphisms $\phi : S \to \mathbb{R}_{\ge 0}$:
$$\phi(0) = 0, \qquad \phi(1) = 1, \qquad \phi(a \oplus b) = \phi(a) + \phi(b), \qquad \phi(a \otimes b) = \phi(a)\phi(b), \qquad a \le b \implies \phi(a) \le \phi(b).$$
In Alpöge–Anonymous–Claude (`project-zeros/src/P/M64375.lean:124-170`, `v412880` and `Flat`), the exact same object appears in **logarithmic coordinates** $V = \log \phi$, where `mul` is $V(S \otimes T) = V(S) + V(T)$ and `add` is logarithmic subadditivity $V(S + T) \le \max(V(S), V(T)) + V(\mathbf{1}_2)$.

For a complexity measure $R : S \to \mathbb{R}_{\ge 0}$ (such as tensor rank, planar bond dimension, Boolean circuit size $C$, Multiplicative Complexity $\mathrm{MC}$, clean reversible Toffoli complexity $T_{\mathrm{clean}}$, or algebraic circuit size $L$), define:
- **Amortized (direct-sum) complexity:** $\widetilde{R}(a) := \lim_{k\to\infty} \frac{R(a^{\oplus k})}{k} = \inf_{k \ge 1} \frac{R(a^{\oplus k})}{k}$ (by Fekete's lemma whenever $R(a \oplus b) \le R(a) + R(b)$).
- **Asymptotic (tensor-power) complexity:** $\underset{\sim}{R}(a) := \lim_{k\to\infty} \bigl(R(a^{\otimes k})\bigr)^{1/k}$ (whenever $R$ is submultiplicative).

For **any** $\phi \in \Delta(S)$ upper-bounded by $R$ (i.e., $\phi(x) \le R(x)$ for all $x \in S$), we simultaneously have the two fundamental spectral ceilings:
$$\phi(a) \;=\; \frac{\phi(a^{\oplus k})}{k} \;\le\; \frac{R(a^{\oplus k})}{k} \xrightarrow{\;k\to\infty\;} \widetilde{R}(a), \qquad \phi(a) \;=\; \bigl(\phi(a^{\otimes k})\bigr)^{1/k} \;\le\; \bigl(R(a^{\otimes k})\bigr)^{1/k} \xrightarrow{\;k\to\infty\;} \underset{\sim}{R}(a).$$

We prove below that when the preorder $\le$ is widened from 2D planar tensor networks (`w026558`) to **general unrestricted DAG circuits** (`MC`, `P/poly`, `T_clean`, monotone DAGs, and `VP`), **three independent structural walls** collapse or blind every Strassen asymptotic spectrum.

---

## 1. Theorem 1 — Universal Semiring-Size Incompatibility (Pillar 1)

This theorem requires **zero** finite-domain assumptions: it hits **every** general DAG model simultaneously, including Boolean circuits $C$, Multiplicative Complexity $\mathrm{MC}$, clean reversible Toffoli circuits $T_{\mathrm{clean}}$, monotone DAGs $C^+$, and algebraic circuits `VP` over $\mathbb{C}$ or any field $\mathbb{F}$.

### Theorem 1.1 (Multiplicative & Composition Collapse of General DAGs)
Let $\mathcal{M}$ be any DAG circuit complexity measure (general Boolean circuit size $C$, Multiplicative Complexity $\mathrm{MC}$, monotone DAG size $C^+$, or algebraic circuit size $L$ / nonscalar complexity $L_{\mathrm{ns}}$ over any field $\mathbb{F}$). For $f$ on $n$ variables and $g$ on $m$ variables, consider the three natural candidate semiring products:

1. **Pointwise / Kronecker Product** $(f \otimes g)(x, y) := f(x) \cdot g(y)$ (on disjoint inputs $x \in D^n, y \in D^m$; truth-table Kronecker product $\mathrm{tt}(f \otimes g) = \mathrm{tt}(f) \otimes \mathrm{tt}(g)$):
   For every $k \ge 1$,
   $$\mathcal{M}(f^{\otimes k}) \;\le\; \mathcal{M}(f^{\oplus k}) + (k - 1) \;\le\; k\,\mathcal{M}(f) + k - 1.$$
   Consequently, **every** multiplicative functional $\phi(f \otimes g) = \phi(f)\phi(g)$ bounded above by ANY polynomial of $\mathcal{M}$ (i.e., $\phi(h) \le c \cdot (\mathcal{M}(h) + 1)^d$ for fixed $c, d > 0$) collapses **identically to $\le 1$**:
   $$\phi(f) \;=\; \bigl(\phi(f^{\otimes k})\bigr)^{1/k} \;\le\; \Bigl(c\bigl(k\,\mathcal{M}(f) + k\bigr)^d\Bigr)^{1/k} \xrightarrow{\;k\to\infty\;} 1.$$
   *(Even for clean reversible Toffoli circuits on permutations $F \in S_{2^N}$, the parallel tensor action $F^{\oplus k}$ satisfies $T_{\mathrm{clean}}(F^{\oplus k}) \le k\,T_{\mathrm{clean}}(F)$, forcing any multiplicative bound $\phi \le \mathrm{poly}(T_{\mathrm{clean}})$ to satisfy $\phi(F) \le 1$.)*

2. **Block-Composition** $(f \diamond g)(y^{(1)}, \dots, y^{(n)}) := f\bigl(g(y^{(1)}), \dots, g(y^{(n)})\bigr)$ (on $nm$ disjoint inputs):
   Because DAG wires have unbounded fan-out, substituting $g$ into the $n$ input ports of a circuit for $f$ evaluates $g$ only $n$ times (NOT $\mathcal{M}(f)$ times!). Hence:
   $$\mathcal{M}(f \diamond g) \;\le\; \mathcal{M}(f) + n\,\mathcal{M}(g) \implies \mathcal{M}(f^{\diamond k}) \;\le\; \left(\sum_{j=0}^{k-1} n^j\right)\mathcal{M}(f) \;=\; \frac{n^k - 1}{n - 1}\,\mathcal{M}(f).$$
   Taking $k$-th roots kills $\mathcal{M}(f)$ completely:
   $$\lim_{k\to\infty} \bigl(\mathcal{M}(f^{\diamond k})\bigr)^{1/k} \;\le\; \lim_{k\to\infty} \left(\frac{n^k - 1}{n - 1}\,\mathcal{M}(f)\right)^{1/k} \;=\; n \qquad (\text{trivial arity of } f!).$$
   *(Contrast with fan-out-1 **formulas**, where $L_{\mathrm{form}}(f \diamond g) \le L_{\mathrm{form}}(f)\,L_{\mathrm{form}}(g)$ makes $L_{\mathrm{form}}$ genuinely multiplicative under $\diamond$, enabling the Karchmer–Raz–Wigderson (KRW) program.)*

3. **Failure of Exponentiated Size $R'(f) := 2^{\mathcal{M}(f)}$:**
   Defining $R'(f) := 2^{\mathcal{M}(f)}$ restores submultiplicativity under $\otimes$ (up to a factor $2$: $2^{\mathcal{M}(f \otimes g)} \le 2 \cdot 2^{\mathcal{M}(f)} 2^{\mathcal{M}(g)}$), **but**:
   - **(a) Destroys $\oplus$-subadditivity:** For any non-affine $f$, $\mathrm{MC}(f^{\oplus k}) \ge k$ (Theorem 2.1 below), so $R'(f^{\oplus k}) \ge 2^k$, which is exponential in $k$ and incompatible with $R'(a \oplus b) \le R'(a) + R'(b)$ or linear growth on $k \cdot 1$;
   - **(b) Logarithmic reduction to amortized additive complexity:** Even ignoring $\oplus$, any multiplicative $\phi \le 2^{\mathcal{M}}$ satisfies
     $$\log_2 \phi(f) \;=\; \frac{1}{k}\log_2 \phi(f^{\otimes k}) \;\le\; \frac{\mathcal{M}(f^{\otimes k})}{k} \;\le\; \frac{\mathcal{M}(f^{\oplus k}) + k - 1}{k} \xrightarrow{\;k\to\infty\;} \widetilde{\mathcal{M}}(f) + 1,$$
     reducing directly to Pillar 2 (Theorem 2.3 & Theorem 3.1 below), where $\widetilde{\mathrm{MC}}(f)$ and $\widetilde{C}(f)$ collapse to $O(n^2)$! $\blacksquare$

*Structural Root Cause:* In 2D planar tensor networks (Alpöge–Claude `w026558`) and fixed-order $d$-tensors (Strassen 1988), the native complexity parameter (bond dimension / tensor rank) is **subadditive under $\oplus$ AND genuinely multiplicative under $\otimes$**. In every DAG circuit model, gate count is **additive under BOTH $\oplus$ and $\otimes$**. No rescaling can make a doubly-additive measure simultaneously subadditive under $\oplus$ and non-trivially submultiplicative under $\otimes$.

---

## 2. Theorem 2 — The Exact Sandwich Theorem for Amortized `MC` & `T_clean` (Pillar 2)

We now drop $\otimes$ completely and determine the exact behavior of the **amortized direct-sum complexities**
$$\widetilde{\mathrm{MC}}(F) := \lim_{k\to\infty} \frac{\mathrm{MC}(F^{\oplus k})}{k}, \qquad \widetilde{C}(f) := \lim_{k\to\infty} \frac{C(f^{\oplus k})}{k}, \qquad \widetilde{T}_{\mathrm{clean}}(F) := \lim_{k\to\infty} \frac{T_{\mathrm{clean}}(F^{\oplus k})}{k}$$
for arbitrary Boolean functions $f : \{0,1\}^n \to \{0,1\}$, multi-output maps $F : \{0,1\}^n \to \{0,1\}^m$, and permutations $F \in S_{2^N}$.

### Theorem 2.1 (Universal Lower Bounds & Exact Zero-Savings Families)
1. **Degree Lower Bound for ALL Boolean Functions:** For every $f : \{0,1\}^n \to \{0,1\}$ and every $k \ge 1$,
   $$\mathrm{MC}(f^{\oplus k}) \;\ge\; k\cdot \max\!\bigl(\deg(f) - 1,\; \mathbf{1}_{\deg(f) \ge 2}\bigr) \implies \widetilde{\mathrm{MC}}(f) \;\ge\; \max\!\bigl(\deg(f) - 1,\; \mathbf{1}_{\deg(f) \ge 2}\bigr).$$
   *Proof.*
   - First, if $\deg(f) \ge 2$, the $k$ coordinate functions $f(x^{(1)}), \dots, f(x^{(k)})$ depend on disjoint variable blocks and are each non-affine, so they are linearly independent in $\mathbb{F}_2^{\{0,1\}^{kn}} / \mathrm{Aff}(X)$. Every circuit with $M$ AND gates computes outputs inside $\mathrm{Aff}(X) + \mathrm{span}\{w_1, \dots, w_M\}$, forcing $M \ge k$.
   - Second, from any circuit computing $f^{\oplus k}(x^{(1)}, \dots, x^{(k)}) = (f(x^{(1)}), \dots, f(x^{(k)}))$ with $M$ AND gates, combining the $k$ outputs via a chain of $k - 1$ additional AND gates computes the single-output function $f^{\otimes k}(x^{(1)}, \dots, x^{(k)}) = \prod_{j=1}^k f(x^{(j)})$ using $M + k - 1$ AND gates. By the Boolean degree bound $\deg(g) \le \mathrm{MC}(g) + 1$ (Boyar–Peralta–Pochuev 2000; already formalized in this repo as `Program.power` in `RhoFloor/Frontier/Track67Degree.lean`),
     $$k\,\deg(f) \;=\; \deg(f^{\otimes k}) \;\le\; \mathrm{MC}(f^{\otimes k}) + 1 \;\le\; \bigl(\mathrm{MC}(f^{\oplus k}) + k - 1\bigr) + 1 \;=\; \mathrm{MC}(f^{\oplus k}) + k,$$
     giving $\mathrm{MC}(f^{\oplus k}) \ge k(\deg(f) - 1)$. $\blacksquare$

2. **Exact Zero-Savings Direct Sum for Tight-Degree Functions:** Whenever $\mathrm{MC}(f) = \deg(f) - 1$, Theorem 2.1 immediately forces $\mathrm{MC}(f^{\oplus k}) = k\,\mathrm{MC}(f)$ for ALL $k \ge 1$ and $\widetilde{\mathrm{MC}}(f) = \mathrm{MC}(f)$. This holds verbatim for:
   - $\mathrm{AND}_n$ ($\deg = n, \mathrm{MC} = n - 1$),
   - Alpöge–Claude's crossing tensor `w747749 N` on $4N$ bits ($\deg = 2N, \mathrm{MC} = 2N - 1$),
   - `MAJ_5` ($\deg = 4, \mathrm{MC} = 3$; explicit 3-AND circuit verified on all $32/32$ inputs in `probe_alien7c.py`),
   - `MC4_KILLER_6` ($\deg = 5, \mathrm{MC} = 4$).

3. **Exact Zero-Savings Direct Sum for ALL Quadratic Functions (Mirwald–Schnorr Transfer):** For every quadratic Boolean function $f : \{0,1\}^n \to \{0,1\}$ ($\deg(f) = 2$) with alternating bilinear form $A_f \in \mathbb{F}_2^{n \times n}$,
   $$\mathrm{MC}(f^{\oplus k}) \;=\; k\,\mathrm{MC}(f) \;=\; \frac{k}{2}\operatorname{rank}_{\mathbb{F}_2}(A_f) \qquad \forall k \ge 1.$$
   *Proof.* XORing all $k$ outputs of any circuit for $f^{\oplus k}$ costs **zero** AND gates and computes the single quadratic function $Q_k(x^{(1)}, \dots, x^{(k)}) = \bigoplus_{j=1}^k f(x^{(j)})$, whose alternating matrix is the block-diagonal sum $A_f^{\oplus k}$ of rank $k\operatorname{rank}_{\mathbb{F}_2}(A_f)$. By Mirwald–Schnorr (1992), $\mathrm{MC}(Q_k) = \frac{1}{2}\operatorname{rank}_{\mathbb{F}_2}(A_f^{\oplus k}) = k\,\mathrm{MC}(f)$. $\blacksquare$

4. **Linear Lower Bound for Non-Degenerate Permutations & Clean Reversible Toffoli:** If $F \in S_{2^N}$ has no non-constant affine linear combination of outputs ($\dim(\mathrm{Aff}(X) \cap \mathrm{Aff}(F(X))) = 1$), then $\mathrm{Aff}(F^{\oplus k}(X)) / \mathrm{Aff}(X^{\oplus k})$ has dimension $kN$, so
   $$T_{\mathrm{clean}}(F^{\oplus k}) \;\ge\; \mathrm{MC}(F^{\oplus k}) \;\ge\; kN \implies \widetilde{T}_{\mathrm{clean}}(F) \;\ge\; \widetilde{\mathrm{MC}}(F) \;\ge\; N.$$
   Similarly, for the universal $n$-bit minterm map $M_n(x) = (\mathbf{1}_{x=a})_{a \in \{0,1\}^n}$, $\mathrm{MC}(M_n^{\oplus k}) = k(2^n - n - 1)$ exactly because all $k(2^n - n - 1)$ non-linear monomial outputs are linearly independent modulo $\mathrm{Aff}(X^{\oplus k})$. $\blacksquare$

---

### Theorem 2.2 (Explicit Batcher Odd-Even & Bitonic Batch-Lookup Upper Bound)
Let $n \ge 2$, $m \ge 1$, $B = 2^n$, and let $F : \{0,1\}^n \to \{0,1\}^m$ be **ANY** Boolean map (of arbitrary single-copy complexity up to $2^n - n - 1$). For any power of two $k = 2^r \le 2^n$, there exists an explicit, uniform AND/XOR circuit computing $F^{\oplus k}(x^{(0)}, \dots, x^{(k-1)})$ with **exact** AND-gate count:
$$\mathrm{MC}_{\mathrm{OE}}(n, r, m) \;=\; S_{\mathrm{OE}}(r)\cdot (2n + m) \;+\; M_{\mathrm{OE}}(n)\cdot (2n + 2 + 2m) \;+\; (2^{n+1} - 1)m,$$
where $S_{\mathrm{OE}}(r) = 2^{r-2}(r^2 - r + 4) - 1$ for $r \ge 2$ ($S_{\mathrm{OE}}(1) = 1$, $S_{\mathrm{OE}}(0) = 0$) is the exact comparator count of Batcher's odd-even mergesort on $2^r$ wires, and $M_{\mathrm{OE}}(n) = n\cdot 2^n + 1$ is the exact comparator count of Batcher's odd-even merge of two sorted halves of size $2^n$.

*Proof (5-Phase Explicit Construction, Verified Gate-for-Gate in `probe_alien7c.py` Section 1).*

- **Primitive 1 (`cmp_gt_circuit` — Exactly $L$ AND gates):** For two $L$-bit unsigned integers $A = (A_{L-1}, \dots, A_0)$ and $B = (B_{L-1}, \dots, B_0)$, define $c_0 := A_0 \land (1 \oplus B_0)$ and for $i = 1, \dots, L - 1$:
  $$c_i \;:=\; c_{i-1} \;\oplus\; (A_i \oplus B_i) \land (A_i \oplus c_{i-1}).$$
  When $A_i = B_i$, $c_i = c_{i-1}$; when $A_i \neq B_i$, $c_i = A_i = [A_i > B_i]$. By induction, $c_{L-1} = [A > B]$ using **exactly $L$ AND gates**.
- **Primitive 2 (`cswap_vec_circuit` — Exactly $W$ AND gates):** Given a control bit $s \in \{0,1\}$ and two $W$-bit vectors $U, V$, compute $d_i := s \land (U_i \oplus V_i)$ ($W$ AND gates) and set $U'_i := U_i \oplus d_i$, $V'_i := V_i \oplus d_i$.
- **Phase 1A (Query Sort — $S_{\mathrm{OE}}(r)\cdot 2n$ ANDs):** Apply Batcher odd-even mergesort in ascending order to the $k = 2^r$ input queries $x^{(0)}, \dots, x^{(k-1)} \in \{0,1\}^n$ ($n$-bit keys only, NO payload). Each of the $S_{\mathrm{OE}}(r)$ compare-and-swap (CAS) gates computes swap bit $s_g = [A > B]$ ($n$ ANDs) and swaps the $n$-bit keys ($n$ ANDs), retaining the wire $s_g$ inside the DAG for Phase 3B.
- **Phase 1B (Table–Query Merge — $M_{\mathrm{OE}}(n)\cdot (2n + 2 + m)$ ANDs):** Form two **already-sorted** sequences of length $B = 2^n$ carrying $(n+1)$-bit keys $(a, q)$ (where LSB $q \in \{0,1\}$ is `is_query`, ensuring every table entry $(a, 0)$ sorts strictly before every query $(a, 1)$ with the same $a$) and $m$-bit value payloads:
  - Left half ($B$ wires): the fixed sorted truth table $\bigl((a, 0),\, F(a)\bigr)$ for $a = 0, 1, \dots, 2^n - 1$.
  - Right half ($B$ wires): $B - k$ constant dummy queries $\bigl((0, 1),\, 0^m\bigr)$ prepended before the $k$ sorted real queries $\bigl((x'^{(j)}, 1),\, 0^m\bigr)$ — guaranteed sorted in ascending order!
  Apply Batcher's odd-even merge on $2B$ wires ($M_{\mathrm{OE}}(n) = n\cdot 2^n + 1$ CAS gates). Each CAS gate computes swap bit $t_e$ on $(n+1)$-bit keys ($n + 1$ ANDs) and conditionally swaps $(n + 1 + m)$ bits ($n + 1 + m$ ANDs), retaining $t_e$ for Phase 3A.
- **Phase 2 (Single Linear Scan — $(2B - 1)m$ ANDs):** Because $(0, 0)$ is the unique minimum key, wire $0$ holds table entry $\bigl((0, 0),\, F(0)\bigr)$. Set $\mathrm{ans}_0 := \mathrm{val}_0 = F(0)$. For $i = 1, \dots, 2B - 1$, let $q_i$ be the `is_query` LSB of wire $i$'s sorted key and update:
  $$\mathrm{ans}_i \;:=\; \mathrm{val}_i \;\oplus\; q_i \land (\mathrm{ans}_{i-1} \oplus \mathrm{val}_i) \qquad (\text{componentwise on } m \text{ bits}).$$
  Because all $2^n$ table entries $(a, 0)$ are present and sort immediately before all queries $(a, 1)$, by induction every query wire with key $(a, 1)$ receives $\mathrm{ans}_i = F(a)$!
- **Phase 3A & 3B (Reverse Un-Routing on $m$-bit Answers ONLY — $(M_{\mathrm{OE}}(n) + S_{\mathrm{OE}}(r)) m$ ANDs):** Replay the merge swaps $t_e$ in reverse order on the $m$-bit vector `ans` ONLY (zero re-sorting, $m$ ANDs per gate!), extract the last $k$ wires (the $k$ sorted real queries), and replay the sort swaps $s_g$ in reverse order on those $k$ wires ($m$ ANDs per gate!). Because each swap is an involution controlled by the identical forward swap bit, wire $j$ receives **exact** $F(x^{(j)})$ for every $j \in \{0, \dots, k - 1\}$.

Summing all five phases gives the exact closed form $\mathrm{MC}_{\mathrm{OE}}(n, r, m)$. *(Replacing Batcher odd-even sort/merge with Bitonic sort + merge yields the equally elementary exact formula $\mathrm{MC}_{\mathrm{Bitonic}}(n, n, m) = 2^{n-2}n(n+1)(2n+m) + 2^n(n+1)(2n+2+2m) + (2^{n+1}-1)m$; replacing Batcher with the Ajtai–Komlós–Szemerédi (AKS 1983) $O(B \log B)$-comparator network yields $O(2^n \cdot n(n + m))$ AND gates and $O(2^n \cdot n(n + m))$ total Boolean gates.)* $\blacksquare$

---

### Corollary 2.3 (Exact Amortized Upper Bounds & Clean Reversible Toffoli Transfer)
Evaluating $k = q\cdot 2^n + r'$ copies via $q$ independent batches of size $B = 2^n$ plus $r' < 2^n$ single copies and letting $k \to \infty$ gives:

1. **Single-output Boolean functions $f : \{0,1\}^n \to \{0,1\}$ ($m = 1$):**
   $$\max\!\bigl(\deg(f) - 1,\; \mathbf{1}_{\deg(f) \ge 2}\bigr) \;\le\; \widetilde{\mathrm{MC}}(f) \;\le\; \frac{\mathrm{MC}_{\mathrm{OE}}(n, n, 1)}{2^n} \;<\; \frac{1}{2}n^3 + \frac{7}{4}n^2 + \frac{23}{4}n + 3,$$
   and via AKS sorting networks: $\widetilde{\mathrm{MC}}(f) \le O(n^2)$ and $\widetilde{C}(f) \le O(n^2)$.
2. **Multi-output maps $F : \{0,1\}^n \to \{0,1\}^m$:**
   $$\widetilde{\mathrm{MC}}(F) \;\le\; \frac{1}{4}(n^2 - n + 4)(2n + m) + n(2n + 2 + 2m) + 2m \qquad \text{(and } O(n(n+m)) \text{ via AKS)}.$$
3. **Clean Reversible Toffoli Permutations $F \in S_{2^N}$ (Direct Transfer via `Track67Cleanup.cleanup`):**
   Because $(F^{\oplus 2^N})^{-1} = (F^{-1})^{\oplus 2^N}$ and `RhoFloor/Frontier/Track67Cleanup.lean:75-78` (`cleanup`) proves unconditionally that $T_{\mathrm{clean}}(G) \le 2(\mathrm{MC}(G) + \mathrm{MC}(G^{-1}))$ for every bijection $G$, applying Theorem 2.2 ($m = N$) to both $F$ and $F^{-1}$ immediately yields:
   $$N \;\le\; \widetilde{T}_{\mathrm{clean}}(F) \;\le\; \frac{4\,\mathrm{MC}_{\mathrm{OE}}(N, N, N)}{2^N} \;<\; 3N^3 + 13N^2 + 28N + 8 \qquad \text{(and } O(N^2) \text{ via AKS)}!!$$
4. **Non-Asymptotic Strict Subadditivity Witnesses (Verified in `probe_alien7c.py` Section 1D):**
   Comparing $\mathrm{MC}_{\mathrm{OE}}$ against the exact counting lower bounds $\mathrm{MC}_{\mathrm{LB}}(\mathrm{RAND}_n)$ (where $\sum_{i=1}^M 2(n+i) + (n+M+1) - \log_2(M!) \ge 2^n$) and $\mathrm{MC}_{\mathrm{LB}}(\mathrm{perm}_N)$ (using $\log_2((2^N)!)$):
   - **Single-output `MC`:** Strict subadditivity $\mathrm{MC}(f^{\oplus 2^n}) < 2^n\,\mathrm{MC}(f)$ holds unconditionally for hard $f$ at **all $n \ge 27$** (`11,275.5 < 11,564` at $n = 27$; `15,250.5 < 32,744` at $n = 30$; `35,033.0 < 1,048,545` at $n = 40$, a `29.9x` collapse!). At $n = 30$, padded Odd-Even ALREADY beats $\mathrm{MC}_{\mathrm{LB}}(\mathrm{RAND}_{30})$ at $k = 2^{27} < 2^{30}$ (`26,142.5 < 32,744`).
   - **Permutation `MC`:** Holds for **all $N \ge 23$** (`11,005.5 < 13,419` at $N = 23$; `53,480.0 < 6,511,034` at $N = 40$, a `121.7x` collapse!).
   - **Clean Reversible Toffoli `T_clean`:** Holds for **all $N \ge 28$** (`76,832.0 < 84,398` at $N = 28$; `213,920.0 < 6,511,034` at $N = 40$, a `30.4x` collapse!). $\blacksquare$

---

## 3. Theorem 3 — The Strassen–Uhlig Direct-Sum Collapse Meta-Barrier

Combining Theorem 1.1 and Corollary 2.3 seals off the entire Strassen asymptotic-spectrum framework from super-quadratic (or super-cubic, completely elementary) lower bounds on general DAGs:

### Theorem 3.1 (Strassen–Uhlig Direct-Sum Collapse Theorem)
Let $\phi$ be **any** real-valued functional on Boolean functions (or $N$-bit permutations) that satisfies **solely** the additive Strassen axiom under disjoint direct sum (even weak superadditivity $\phi(f^{\oplus k}) \ge k\,\phi(f)$ for all $k \ge 1$) and is bounded above by $\mathrm{MC}$, general Boolean circuit size $C$, or clean reversible Toffoli complexity $T_{\mathrm{clean}}$. Then:
1. If $\phi \le \mathrm{MC}$, then for **every** $f : \{0,1\}^n \to \{0,1\}$ ($n \ge 2$),
   $$\phi(f) \;\le\; \widetilde{\mathrm{MC}}(f) \;\le\; \min\!\Bigl(\frac{1}{2}n^3 + \frac{7}{4}n^2 + \frac{23}{4}n + 3,\; O(n^2)\Bigr).$$
2. If $\phi \le C$, then $\phi(f) \le O(n^2)$ for every $f : \{0,1\}^n \to \{0,1\}$.
3. If $\phi \le T_{\mathrm{clean}}$, then for **every** $F \in S_{2^N}$ ($N \ge 2$),
   $$\phi(F) \;\le\; \widetilde{T}_{\mathrm{clean}}(F) \;\le\; \min\!\Bigl(3N^3 + 13N^2 + 28N + 8,\; O(N^2)\Bigr).$$
4. If $V = \log \phi$ is a **logarithmic** Strassen spectral functional (as in Alpöge–Claude's `P/M64375.lean: v412880`) satisfying $V(f^{\oplus k}) \ge V(f) + \log k$ and $V(f) \le \log \mathrm{MC}(f)$, then $V(f) \le \log \widetilde{\mathrm{MC}}(f) \le 2\log n + O(1)$ for every Boolean function $f$.

*Proof.* For any $k = q\cdot 2^n$, $\phi(f) \le \frac{1}{k}\phi(f^{\oplus k}) \le \frac{1}{k}\mathrm{MC}(f^{\oplus k}) \to \widetilde{\mathrm{MC}}(f)$, and similarly for $C$, $T_{\mathrm{clean}}$, and $V = \log \phi$. Applying Corollary 2.3 completes the proof. $\blacksquare$

**The Erased-Hierarchy Paradox:** On easy functions (`AND_n`, `ALPOGE_CROSS_4N`, `QUAD_MAX_n`, `MC4_KILLER_6`, `MAJ_5`), $\widetilde{\mathrm{MC}}$ equals $\mathrm{MC}$ with zero amortization loss ($\widetilde{\mathrm{MC}}(\mathrm{AND}_n) = n - 1$). On maximally hard random functions (`RAND_n`, with $\mathrm{MC} = \Omega(2^{n/2})$ and $C = \Omega(2^n / n)$), $\widetilde{\mathrm{MC}}(\mathrm{RAND}_n)$ collapses into $[n - 2,\, O(n^2)]$. The Strassen limit compresses an exponential separation $[n-1,\, 2^{n/2}]$ into a linear-factor band $[n-2,\, O(n^2)]$.

---

## 4. Theorem 4 — Classical Uhlig (1974) Recursion & the `C` vs `MC` Divergence

Why did we need **Batch-Lookup** at $k = 2^n$ to prove Corollary 2.3 for `MC`, rather than directly invoking Uhlig's 1974 linear-combination recursion? This section proves an exact structural divergence between general Boolean circuit size $C(f) \sim 2^n / n$ and Multiplicative Complexity $\mathrm{MC}(f) \sim 2^{n/2}$.

### Theorem 4.1 (Uhlig's $M$-Block Splitting & the `MC` Blowup Obstruction)
Split each input $x^{(j)} = (a^{(j)}, v^{(j)}) \in \{0,1\}^s \times \{0,1\}^{n-s}$ with $M = 2^s$, defining $M$ subfunctions $f_b(v) := f(b, v)$ ($0 \le b < M$) plus ONE parity sum $f_\Sigma(v) := \bigoplus_{b=0}^{M-1} f_b(v)$.

1. **Exact $k = 2$ Reduction (Verified Exhaustively for $s = 1$, $n = 4, 5, 6$ in `probe_alien7c.py` Section 2A):**
   Given two inputs $(a_1, v_1)$ and $(a_2, v_2)$, define the $M + 1$ routed $(n - s)$-bit inputs:
   $$u^{(b)} \;:=\; \begin{cases} v_1 & \text{if } b = a_1, \\ v_2 & \text{if } b \neq a_1 \end{cases} \quad (0 \le b < M), \qquad u^{(M)} \;:=\; v_2.$$
   Evaluate $y_b := f_b(u^{(b)})$ ($0 \le b < M$) and $y_M := f_\Sigma(v_2)$. Then:
   - $f(a_1, v_1) = y_{a_1}$ always;
   - If $a_1 \neq a_2$, then $u^{(a_2)} = v_2$, so $f(a_2, v_2) = y_{a_2}$;
   - If $a_1 = a_2$, then $u^{(b)} = v_2$ for all $b \neq a_1$ and $b = M$, so
     $$\bigoplus_{b \neq a_1} y_b \;\oplus\; y_M \;=\; \bigoplus_{b \neq a_1} f_b(v_2) \;\oplus\; \bigoplus_{b=0}^{M-1} f_b(v_2) \;=\; f_{a_1}(v_2) \;=\; f(a_2, v_2).$$
   For $s = 1$ ($M = 2$), this simplifies to $u = v_1 \oplus a_1(v_1 \oplus v_2)$, $v = v_1 \oplus v_2 \oplus u$, $w = v_2$, $t = a_1(y_0 \oplus y_1)$, $f(x^{(1)}) = y_0 \oplus t$, $f(x^{(2)}) = y_1 \oplus t \oplus (1 \oplus a_1 \oplus a_2) y_2$, costing **exactly $n + 1$ routing AND gates**!
2. **$r$-Level Recursion for $k = 2^r$ Copies:** Applying the $k = 2$ step $r$ times reduces $k = 2^r$ evaluations of ONE $n$-bit function to single evaluations of $(2^s + 1)^r$ functions on $m = n - rs$ bits, plus $O(n \cdot (2^s + 1)^r)$ routing gates.
3. **Why Classical Uhlig Works for $C$ (Linear in $2^n$) Yet FAILS for `MC` (Square-Root $2^{n/2}$):**
   - **Under $C(g) \sim 2^m / m$:** Total leaf cost is
     $$(2^s + 1)^r \cdot \frac{2^{n - rs}}{n - rs} \;=\; (1 + 2^{-s})^r \cdot \frac{2^n}{n - rs}.$$
     Choosing $s = \lceil \log_2(r/\varepsilon) \rceil$ gives $C(f^{\oplus k}) = (1 + O(\varepsilon)) 2^n / n$ for all $k = 2^r = 2^{o(n / \log n)}$ (improved to $2^{o(n)}$ by Uhlig 1992).
   - **Under $\mathrm{MC}(g) \sim c\cdot 2^{m/2}$:** Total leaf cost is
     $$(2^s + 1)^r \cdot c\cdot 2^{(n - rs)/2} \;=\; \left(\frac{2^s + 1}{2^{s/2}}\right)^r \cdot c\cdot 2^{n/2} \;\ge\; \bigl(2^{s/2}\bigr)^r \cdot \mathrm{MC}(f).$$
     Dividing by $k = 2^r$ gives $\bigl(\frac{2^s + 1}{2 \cdot 2^{s/2}}\bigr)^r$: since $\frac{2^s + 1}{2 \cdot 2^{s/2}} = \frac{1}{2}(2^{s/2} + 2^{-s/2}) > 1$ for **every integer $s \ge 1$** (minimum $3/(2\sqrt{2}) \approx 1.0607$ at $s = 1$; $8.03$ at $s = 8$!), naive recursive Uhlig **strictly loses** to $k\cdot \mathrm{MC}(f)$ for every $s \ge 1$ and $r \ge 1$!
   - **Resolution:** Only when $k$ reaches $\Theta(2^{n/2}\cdot \mathrm{poly}(n))$ (specifically $k = 2^n$ via Theorem 2.2's Batch-Lookup, or padded $k = 2^{27}$ at $n = 30$) does the $O(2^n\cdot \mathrm{poly}(n))$ table amortization drop below $k\cdot 2^{n/2}$, crashing $\widetilde{\mathrm{MC}}(f)$ all the way down to $O(n^2)$! $\blacksquare$

*(In `probe_alien7c.py` Section 2, we verify Uhlig's $k=2$ circuit exhaustively on all $4096/4096$ pairs of `MC4_KILLER_6` and `RAND_6` with 0 errors — showing `0.746x` savings against the $2^n$-scale minterm decoder — while documenting the `268,348x` blowup against $2^{n/2}$-scale `MC` at $n = 200, s = 8, r = 6$.)*

---

## 5. Theorem 5 — 4-Model Phase Diagram Proofs (Tensor Spectra, `VP`/`VNP`, Track 67, & Restricted Models)

### 5.1 Non-Planar Fixed-Order $d$-Tensors (`MM_2`, `W_3`, `PERM_m`, `DET_m`, `ALPOGE_CROSS`)

Let $\mathcal{T}_d$ denote the semiring of order-$d$ tensors over $\mathbb{C}$ under $\oplus, \otimes$ and restriction $\le_{\mathrm{res}}$. Here tensor rank $R$ IS genuinely multiplicative under $\otimes$ ($R(S \otimes T) \le R(S) R(T)$) and subadditive under $\oplus$, so the Strassen asymptotic spectrum $\Delta(\mathcal{T}_d)$ **survives non-trivially**! Specifically, for every $\theta \in \Delta_{d-1}$, the **Christandl–Vrana–Zuiddam (2018) quantum functional**
$$F_\theta(T) \;:=\; \sup_{S \le_{\mathrm{res}} T,\; \|S\|_2 = 1} 2^{\sum_{a=1}^d \theta_a S(\rho_a(S))}$$
(where $\rho_a(S)$ is the 1-mode reduced density matrix of $|S\rangle$ and $S(\rho) = -\operatorname{tr}(\rho \log_2 \rho)$ is von Neumann entropy) is an exact point in $\Delta(\mathcal{T}_d)$ satisfying $\underset{\sim}{Q}(T) \le F_\theta(T) \le \mathrm{SR}(T) \le \underset{\sim}{R}(T)$.

#### Proposition 5.1 (Exact 3-Tensor Spectral Separations & `PERM_m` vs `DET_m` Blindness)
1. **Non-Triviality of $\Delta(\mathcal{T}_3)$ on $W_3 = e_{100} + e_{010} + e_{001}$:**
   The entanglement polytope of $W_3$ is $\{(a, b, c) \in [0, 1/2]^3 : a + b + c \le 1\}$ (eigenvalues $(1-a, a)$ on mode 1, etc.). Thus:
   $$F_{(1/3,1/3,1/3)}(W_3) \;=\; \max_{a+b+c=1} 2^{\frac{1}{3}(h(a)+h(b)+h(c))} \;=\; 2^{h(1/3)} \;=\; \frac{3}{2^{2/3}} \;\approx\; 1.889882 \;<\; 2 \;=\; F_{(1,0,0)}(W_3) \;=\; \operatorname{rank}_i(W_3).$$
   Thus $F_{(1/3,1/3,1/3)}$ and $F_{(1,0,0)}$ are **distinct** points in $\Delta(\mathcal{T}_3)$ separating $W_3$ from $\langle 2 \rangle$.
2. **Complete Spectral Blindness on `PERM_m` vs `DET_m` ($\forall m \ge 2$):**
   Viewed as order-$m$ tensors in $(\mathbb{C}^m)^{\otimes m}$, both $\mathrm{PERM}_m$ and $\mathrm{DET}_m$ have support $\Phi_m = \{(\sigma(1), \dots, \sigma(m)) : \sigma \in S_m\}$.
   - **Tightness:** Setting $\alpha_a(i) = i$ ($1 \le a < m$) and $\alpha_m(i) = i - \frac{m(m+1)}{2}$ gives injective maps summing identically to $0$ on all $m!$ support points.
   - **Maximally Mixed Marginals:** For every mode $a \in [m]$, the normalized states $\frac{1}{\sqrt{m!}}\mathrm{PERM}_m$ and $\frac{1}{\sqrt{m!}}\mathrm{DET}_m$ both have $\rho_a = \frac{1}{m} I_m$ (because fixing $\sigma(a) = i$ leaves $(m-1)!$ permutations with zero off-diagonal overlap when $\sigma(a) \neq \sigma'(a)$).
   - **Consequence:** By Strassen (1991, Theorem 2.13) and Christandl–Vrana–Zuiddam (2018), for **every** $m \ge 2$ and **every** $\theta \in \Delta_{m-1}$:
     $$m \;=\; \underset{\sim}{Q}(\mathrm{PERM}_m) \;=\; \underset{\sim}{Q}(\mathrm{DET}_m) \;=\; F_\theta(\mathrm{PERM}_m) \;=\; F_\theta(\mathrm{DET}_m) \;=\; \zeta^\theta(\mathrm{PERM}_m) \;=\; \zeta^\theta(\mathrm{DET}_m) \;=\; \mathrm{SR}(\mathrm{PERM}_m) \;=\; \mathrm{SR}(\mathrm{DET}_m).$$
   - **Balanced Bipartition Flattenings:** Across every bipartition $(S | S^c)$ with $|S| = r$, both $\mathrm{PERM}_m$ and $\mathrm{DET}_m$ have exact $\mathbb{Q}$-rank $\binom{m}{r}$ (verified for $m = 2, 3, 4$ in `probe_alien7c.py` Section 4C) — exponential even for $\mathrm{DET}_m \in \mathsf{VP}$!
3. **Exact Rank Inversion at $m = 3$ ($R_{\mathbb{Q}}(\mathrm{PERM}_3) = 4 < 5 = R_{\mathbb{Q}}(\mathrm{DET}_3)$) and $\mathrm{DET}_3 \le_{\mathrm{res}} \mathrm{MM}_2$:**
   - **Upper bound $R_{\mathbb{Q}}(\mathrm{PERM}_3) \le 4$ (Glynn's Formula):**
     $$\mathrm{PERM}_3(x, y, z) \;=\; \frac{1}{4}\sum_{\varepsilon_1, \varepsilon_2 \in \{\pm 1\}} \varepsilon_1 \varepsilon_2 (x_0 + \varepsilon_1 x_1 + \varepsilon_2 x_2)(y_0 + \varepsilon_1 y_1 + \varepsilon_2 y_2)(z_0 + \varepsilon_1 z_1 + \varepsilon_2 z_2).$$
   - **Lower bound $R_{\mathbb{F}}(\mathrm{PERM}_3) \ge 4$ ($\operatorname{char}\mathbb{F} \neq 2$):** If a concise $3\times 3\times 3$ tensor has rank $3$, its three slices $S_0, S_1, S_2$ are simultaneously diagonalizable ($S_i = P D_i Q$), so for any invertible $M \in \mathrm{span}(S_0, S_1, S_2)$ the matrices $M^{-1} S_0$ and $M^{-1} S_1$ must commute. For $\mathrm{PERM}_3$, $M = S_0 + S_1 + S_2$ has $\det M = 2 \neq 0$, yet $(2M^{-1}S_0)(2M^{-1}S_1) \neq (2M^{-1}S_1)(2M^{-1}S_0)$ (verified in `probe_alien7c.py` Section 4B).
   - **Upper bound $R_{\mathbb{Z}}(\mathrm{DET}_3) \le 5$ (Explicit $\{-1,0,+1\}$-Integer Formula):**
     $$\det(x, y, z) \;=\; -(x_1+x_2)y_0 z_2 + (x_0-x_2)y_1(z_0+z_1+z_2) + (x_0+x_1)y_2 z_0 + x_2(y_0+y_1)(z_1+z_2) - x_0(y_1+y_2)(z_0+z_1).$$
     (Verified identically on all $27/27$ tensor coordinates in `probe_alien7c.py` Section 4B.)
   - **Lower bound $R_{\mathbb{F}}(\mathrm{DET}_3) \ge 5$ ($\operatorname{char}\mathbb{F} \neq 2$):** The three slices $S_0, S_1, S_2$ of $\mathrm{DET}_3$ span $\mathfrak{so}_3(\mathbb{F})$ (every nonzero element has rank $2$). Eliminating one rank-1 term from $\mathrm{span}(P_1, \dots, P_r)$ leaves a 2D subspace $W \subset \mathfrak{so}_3(\mathbb{F})$ inside $\mathrm{span}(P_2, \dots, P_r)$. If $r = 4$, dimension counting yields a nonzero $M \in W \cap \mathrm{span}(P_3, P_4)$; since $\operatorname{rk}(M) = 2$, both $P_3$ and $P_4$ annihilate $v_0 \in \ker(M) \setminus \{0\}$ on both left and right. For any $M' \in W \setminus \langle M \rangle$, write $M' = c_2 a b^T + c_3 P_3 + c_4 P_4$; since $\ker(M') \neq \ker(M)$, we have $M' v_0 = c_2 (b^T v_0) a \neq 0$ and $v_0^T M' = c_2 (v_0^T a) b^T \neq 0$, contradicting skew-symmetry $0 = v_0^T M' v_0 = c_2 (v_0^T a)(b^T v_0) \neq 0$! Hence $r \ge 5$.
   - **Restriction $\mathrm{DET}_3 \le_{\mathrm{res}} \mathrm{MM}_2$:** Restricting $2\times 2$ matrix multiplication $\mathrm{tr}(ABC)$ to traceless matrices $\mathfrak{sl}_2(\mathbb{C}) = \mathrm{span}(\sigma_1, \sigma_2, \sigma_3)$ gives $\mathrm{tr}(\sigma_i \sigma_j \sigma_k) = 2i\,\varepsilon_{ijk}$ (verified on $27/27$ coordinates).
4. **Alpöge Crossing Tensor `w747749 N` as an Order-4 Tensor:** In $(\mathbb{C}^{2^N})^{\otimes 4}$, $T = \mathrm{EPR}_{2^N}^{(0,2)} \otimes \mathrm{EPR}_{2^N}^{(1,3)}$ has $F_\theta(T) = \mathrm{SR}(T) = 2^N$, $\operatorname{rank}_{(01|23)}(T) = R(T) = \underset{\sim}{R}(T) = 2^{2N}$, and $\operatorname{rank}_{(02|13)}(T) = 1$ — yet as a $4N$-bit Boolean function its general-DAG complexity is linear: $\mathrm{MC} = \widetilde{\mathrm{MC}} = 2N - 1$. $\blacksquare$

### 5.2 Algebraic DAG Circuits (`VP` vs `VNP`) Over $\mathbb{C}$ vs $\mathbb{F}_q$
- **Over finite fields $\mathbb{F}_q$ (functional evaluation on $\mathbb{F}_q^n$):** Inputs come from a finite domain of size $q^n$, and equality/order predicates are degree-$(q-1)$ polynomials over $\mathbb{F}_q$. Our Batch-Lookup construction transfers verbatim (batch size $B = q^n$), collapsing $\widetilde{L}_{\mathbb{F}_q}(f) \le O(n^2 \mathrm{poly}(q))$.
- **Over $\mathbb{C}$ (formal polynomials in $\mathbb{C}[x_1, \dots, x_n]$):**
  1. **Pillar 1 STILL KILLS EVERY MULTIPLICATIVE SPECTRUM:** By Theorem 1.1, $L(f^{\otimes k}) \le k\,L(f) + k - 1$ forces every multiplicative $\phi \le \mathrm{poly}(L)$ to collapse identically to $\phi \equiv 1$, and composition $L(f^{\diamond k})^{1/k} \le n$.
  2. **No Boolean Uhlig Collapse for Additive $L_{\mathrm{ns}}$:** Because inputs $x^{(j)} \in \mathbb{C}^n$ are formal indeterminates (no finite lookup table), Bitonic/AKS Batch-Lookup does NOT apply over $\mathbb{C}$.
  3. **Partial Collapse of Total Operations $L_{\mathrm{tot}}$ via Fast Matrix Multiplication:** Writing a generic degree-$d$ polynomial with $M = \binom{n+d}{d}$ monomials in baby-step/giant-step bilinear form $f(x) = u(x)^T C v(x)$ ($u, v \in \mathbb{C}^S$, $S = O(\sqrt{M})$), evaluating $k = S$ independent copies stacks $U, V \in \mathbb{C}^{S \times S}$ and computes $W = C V$ in $O(S^\omega)$ operations — reducing amortized total operations from $\Theta(M)$ to $O(M^{(\omega - 1)/2}) \approx O(M^{0.686})$ (still exponential in $n$ when $M$ is exponential, and using zero nonscalar multiplications for $C V$, so $L_{\mathrm{ns}}$ stays $O(\sqrt{M})$).
  4. **Why Additive $\widetilde{L}_{\mathrm{ns}}(f)$ Still Yields No Strassen Spectrum:** Without a genuinely multiplicative $\otimes$, $(S_{\mathrm{VP}}, \oplus, \le)$ is only a subadditive semigroup (yielding Fekete infima, not Strassen spectra, ring homomorphisms, or Alpöge-style Liouville/CAT(0) geometry).

### 5.3 Clean Reversible Toffoli & Track 67's Linear-Slope Bound Under Direct Sum
- **Asymptotic Collapse (Corollary 2.3):** Despite reversibility and clean ancillas, `Track67Cleanup.cleanup` transfers Odd-Even/AKS Batch-Lookup directly from `MC` to `T_clean` with a constant factor of $4$, crushing $\widetilde{T}_{\mathrm{clean}}(F)$ for **every** $F \in S_{2^N}$ from $\Omega(\sqrt{N}\, 2^{N/2})$ down to $O(N^2)$ (and $< 3N^3 + 13N^2 + 28N + 8$ via explicit Odd-Even, beating random permutations for all $N \ge 28$).
- **Why Track 67's $2N + 3\lfloor N/512\rfloor - 2$ Does NOT Contradict the Collapse Theorem:**
  1. $2N + 3\lfloor N/512\rfloor - 2 \approx 2.00586 N$ is **linear in $N$**, sitting strictly inside the surviving sub-quadratic window $[N,\, O(N^2)]$.
  2. Moreover, Track 67's global two-prefix intersection argument (`Track67Flags.lean`, $t \ge mN + j + k$ on $F_N^{\oplus m}$) **loses its $2N$ slope** under direct sum: any global forward prefix budget $j \ge N$ can spend all $j$ gates inside Block 1 alone, reaching degree $N$ on $X^{(1)}$ and defeating the parity moment test! Thus the global prefix bound only gives $t \ge mN + (N - r - 2) + 4r = (m + 1)N + 3r - 2$ (asymptotic slope $1 \cdot N$ as $m \to \infty$, matching the rank-nullity baseline $t \ge mN$).

### 5.4 Restricted Non-Planar Models (Communication, Formulas / KRW, Monotone Circuits)
1. **2-Party Communication Complexity ($D$, $R_\varepsilon$):** Direct sum **SURVIVES**! Alice holds $(x^{(1)}, \dots, x^{(k)})$ and Bob holds $(y^{(1)}, \dots, y^{(k)})$ separately, blocking shared Batch-Lookup. Feder–Kushilevitz–Naor–Nisan (1995) proved $\widetilde{D}(f) \ge \Omega(\sqrt{D(f)} - \log n)$, and Braverman–Rao (2011) proved $\lim_{k\to\infty} R_\varepsilon(f^{\oplus k}) / k = \mathrm{IC}(f)$ (exact information complexity, e.g. $\Omega(n)$ for $\mathrm{IP}_n$). Moreover, $2^{D(f)}$ IS submultiplicative under Kronecker matrix product ($M_{f \otimes g} = M_f \otimes M_g$), with $\operatorname{rank}_{\mathbb{F}}(M_f)$ an explicit Strassen spectral functional!
2. **Formulas (Fan-Out 1) & KRW:** Fan-out 1 prohibits gate sharing across disjoint outputs, enforcing **exact** direct sum $L_{\mathrm{form}}(f^{\oplus k}) = k\,L_{\mathrm{form}}(f)$ for all $k \ge 1$. Under block composition $\diamond$, $L_{\mathrm{form}}(f \diamond g) \le L_{\mathrm{form}}(f)\,L_{\mathrm{form}}(g)$ is genuinely multiplicative (the KRW regime). This pinpoints **unbounded DAG fan-out** as the exact architectural culprit behind both Pillar 1 and Pillar 2.
3. **Monotone Circuits ($C^+$):**
   - **Monotone formulas:** Exact direct sum $L^+_{\mathrm{form}}(f^{\oplus k}) = k\,L^+_{\mathrm{form}}(f)$.
   - **Monotone DAGs on promised slices** ($\{|x^{(j)}| = w\;\forall j\}$): By Berkowitz's (1982) monotone negation $\neg x^{(j)}_i = T_w(x^{(j)}_{-i})$, dual-rail simulation of Theorem 2.2 collapses $\widetilde{C}^+_{\mathrm{slice}}(f_w) \le O(n^3)$ (Odd-Even) and $O(n^2)$ (AKS)!
   - **Unpromised monotone DAGs (e.g. `CLIQUE`):** Off-slice blocks produce invalid dual-rail states $(0,0)$ or $(1,1)$ that poison comparator networks on valid blocks, so dual-rail Batch-Lookup does NOT transfer unconditionally to unpromised monotone DAGs (where $\widetilde{C}^+(\mathrm{CLIQUE})$ remains open). **However**, Pillar 1 STILL applies verbatim: $C^+(f^{\otimes k}) \le k(C^+(f) + 1)$ and $C^+(f^{\diamond k}) \le \frac{n^k-1}{n-1}C^+(f)$ collapse every multiplicative/composition Strassen spectrum on monotone DAGs to $1$ / $n$.
4. **Branching Programs (OBDD / Read-Once vs General):** Read-once / fixed-order OBDDs mirror planar cut-rank (multiplicative under $\otimes$, exact direct sum for disjoint layers); general branching programs (`L/poly`) simulate Batch-Lookup in polynomial width per copy via sorting/routing, suffering the same Pillar 1 multiplicative collapse ($\phi \equiv 1$ since $\mathrm{BP}(f^{\otimes k}) \le k\,\mathrm{BP}(f)$!).
