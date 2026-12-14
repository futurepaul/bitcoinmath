# Alien Hunter #3 — Foreign Mathematical Autopsies

> **Purpose:** Every analogy stolen from a foreign pure-math or physics domain breaks somewhere when forced into contact with Boolean fan-out circuits. This document records the **exact mathematical mechanism** of every collapse, leak, invariance failure, and asymptotic ceiling observed in [probe_alien3.py](probe_alien3.py) (summarized in [STEAL_FIRE_3.md](STEAL_FIRE_3.md)), together with the **exact missing bridge** required to seal each leak.

---

## Autopsy 1 — Operator Algebras & Popa's Deformation-Rigidity Theory (Pantheon 1)

### 1.1 Why Naive Malleable Deformations Collapse to Walsh Noise Stability
A natural first attempt to port Sorin Popa's s-malleable deformation $\alpha_t : M \to M \otimes M$ to $M = M_2(\mathbb{C})^{\otimes n}$ applies the wire-by-wire swap rotation $V_t^{\otimes n} = \bigotimes_{j=1}^n (\cos t \, I_j + i \sin t \, \mathrm{SWAP}_j)$. On any Pauli string $P$ of Hamming weight $w = |P|$, the conditional expectation back onto $M \otimes I$ is:
$$E_{M \otimes I}\big( V_t^{\otimes n} (P \otimes I) (V_t^{\otimes n})^* \big) = (\cos^2 t)^w \, P.$$
Thus the single-element deformation defect $\|D_f - E_{M \otimes I}(\alpha_t(D_f))\|_2^2$ reduces identically to $1 - \sum_a \hat{f}(a)^2 \rho^{2|a|}$ ($\rho = \cos^2 t$) — ordinary Bonami–Beckner noise stability, which is neither $\mathrm{GL}_n$-invariant nor capable of separating small fan-out circuits from hard functions.

Similarly, forming the $\mathrm{GL}_n$-invariant 2-cocycle matrix $(M_f)_{x,y} = (-1)^{f(x \oplus y) \oplus f(x) \oplus f(y)}$ satisfies $M_f = D_f H_f D_f$ with $D_f^T = D_f = D_f^{-1}$, so $M_f$ is orthogonally similar to the convolution matrix $H_f$, collapsing its entire spectrum to the Walsh coefficients $\{\hat{f}(\alpha)\}$.

### 1.2 Autopsy of Prototype 1A — Popa Commutator Schrödinger Gap (`PopE0`)
Restricting Popa's commutator Laplacian $\mathcal{L}_f(A) = \frac{1}{2}\sum_{i=1}^n [X_{e_i}, [X_{e_i}, A]] + \frac{1}{2}[D_f, [D_f, A]]$ to each shift fiber $V_d = \mathrm{span}\{|x\rangle\langle x \oplus d|\}$ yields the exact non-commuting Schrödinger operator $\mathcal{L}_f|_{V_d} = L_Q + 2 \cdot \mathbf{1}_{\{\Delta_d f = 1\}}$. It broke in **three** independent ways:

1. **Linear-function inversion:** For `LIN_PARITY`, $\Delta_d f(x) \equiv |d| \bmod 2$ is constant `1` on half of all fibers $d$, giving ground-state energy $E_0(d) = 2$ (maximal!). Hence `LIN_PARITY` achieved the *highest* score of the entire benchmark (`1.556` at $n = 6$, `1.500` at $n = 7$ vs. `GF_INV_7 = 0.856`).
2. **Coordinate-basis leakage (`GL_n` non-invariance):** On a single linear derivative $\Delta_d f(x) = a_d \cdot x$ of Hamming weight $w = |a_d|$, projecting onto the 2-dimensional parity subspace yields the exact $2 \times 2$ effective Hamiltonian $\begin{pmatrix} w & -w \\ -w & w + 2 \end{pmatrix}$, whose ground-state energy is
   $$E_0(d) = w + 1 - \sqrt{w^2 + 1} = 1 - \frac{1}{w + \sqrt{w^2 + 1}} \xrightarrow{w \to \infty} 1.$$
   Thus a mere **quadratic** or 2-`AND` function (`FANOUT_MC2`: `0.930` at $n = 7$) outscores `GF_INV_7` (`0.856`) and `RAND_1` (`0.722`) simply by using high-weight linear forms! In Section 2 of [probe_alien3.py](probe_alien3.py), `GF_INV_6` shifts from `0.829` to `0.790` (`+LINEAR`) and `0.808` (`o GL_6`).
3. **Constant ceiling:** For every fiber $d$, the Rayleigh quotient on the constant vector $\mathbf{1}$ bounds $E_0(d) \le 2 \Pr_x[\Delta_d f(x) = 1] \le 2 = O(1)$.

### 1.3 Autopsy of Prototype 1B — Popa Intertwining & Primeness (`Prm2`, `OptPrime`)
We proved an exact operator-algebraic reduction: for the twisted shift MASA $\mathcal{B}_f = D_f \mathcal{X} D_f^*$ and tensor factor $B_S = M_{2^{|S|}} \otimes I_{\bar{S}}$,
$$\mathrm{Int}(\mathcal{B}_f \prec B_S) = \mathbb{E}_{b \in \mathbb{F}_2^n} \|E_{B_S}(D_f X_b D_f^*)\|_2^2 = 2^{-|\bar{S}|} \mathbb{E}_{x_S, y_S}\!\left(\mathbb{E}_{x_{\bar{S}}} (-1)^{f(x_S, x_{\bar{S}}) \oplus f(y_S, x_{\bar{S}})}\right)^2 = 2^{-|\bar{S}|} \mathrm{Tr}(\rho_S^2).$$
Even after optimizing over $\mathrm{GL}_n(\mathbb{F}_2)$ via greedy CNOT hill-climbing (`Section 5A`), three leaks remain:
1. **Parity-of-cut quadratic trap:** On any balanced cut with **odd** $|S| = \lfloor n / 2 \rfloor$ ($k = 3$ for $n = 6, 7$), a bent quadratic $x_0 x_1 \oplus x_2 x_3 \oplus x_4 x_5$ *must* split at least one symplectic pair across $S \sqcup \bar{S}$, trapping `OptPrime(QUAD_MAX) = 0.500` (above `FANOUT_MC2 = 0.375` and `MAJ_7 = 0.352`!). Allowing even-sized cuts $|S| = 2$ fixes `QUAD_MAX -> 0.000` (`Prm2` in Section 1), but `FANOUT_MC4` (`0.562` at $n = 7$) still overtakes `MAJ_7` (`0.547`) and `MOD3_7` (`0.553`).
2. **Fundamental $O(n)$ ceiling:** Since $\rho_S$ is a $2^{|S|} \times 2^{|S|}$ density matrix, $\mathrm{Tr}(\rho_S^2) \ge 2^{-|S|}$, so $-\log_2 \mathrm{Tr}(\rho_S^2) \le \lfloor n / 2 \rfloor$.
3. **Why Popa's true infinite-dimensional engine was lost:** Popa's $\mathrm{II}_1$-factor proofs exploit the fact that an infinite-dimensional group algebra $L(\Gamma)$ has **no finite-dimensional trace bound** on its Jones basic construction $\langle M, e_B \rangle$ and separates *amenable* from *non-amenable* subalgebras. In finite dimension $M_{2^n}(\mathbb{C})$, **every** subalgebra is hyperfinite/amenable, erasing the qualitative amenable/non-amenable phase transition!

* **Missing Bridge to Seal Pantheon 1:** Replace the finite-$n$ matrix algebra $M_{2^n}(\mathbb{C})$ by an **inductive-limit $\mathrm{II}_1$ factor** built from a *family* $\{f_n\}$ (or replace single-output $D_f$ with the non-commutative algebra of **all $s$-gate circuit transition unitaries** acting on the $2^{n+s}$-dimensional ancilla-inclusive Hilbert space) so that small-circuit families remain asymptotically amenable (hyperfinitely intertwinable) while hard families exhibit uniform spectral gap independent of $n$.

---

## Autopsy 2 — Symplectic Topology, Gromov Nonsqueezing & Marsden–Weinstein Reduction (Pantheon 2)

### 2.1 Exact Obstruction Theorem: Why 2-Point Symplectic Area Collapses & 3-Point Symplectic Curvature Vanishes Identically
Two natural symplectic-area invariants died by exact algebraic theorems:

* **Theorem 2A (2-Point Symplectic Area Collapse):** Because the Pauli probability distribution $\mu_f(u) = 2^{-n}|\Xi_f(u)|^2$ of any pure state $|\psi_f\rangle$ is **self-dual** under the symplectic Fourier transform, $|\Xi_f(u)|^2 = 2^{-n}\sum_v (-1)^{\omega(u,v)} |\Xi_f(v)|^2$, we have identically:
  $$\mathbb{E}_{u, v \sim \mu_f}[\omega(u, v)] = \frac{1}{2}\!\left(1 - 2^{-n}\sum_u |\Xi_f(u)|^4\right) = \frac{1}{2}\!\left(1 - 2^{-M_2(|\psi_f\rangle)}\right).$$
  Hence 2-point symplectic area carries zero information beyond the additive 2-Stabilizer Rényi Entropy $M_2$.

* **Theorem 2B (Quadratic-Form Triangle Isotropy Obstruction — $\mathcal{D}_3^{\mathrm{symp}} \equiv 0$):** For *any* real state $|\psi_f\rangle \in \mathbb{R}^{2^n}$ (including every Boolean phase state), a Pauli operator $W_{a, b} = i^{a \cdot b} X_a Z_b$ is purely imaginary skew-symmetric whenever $a \cdot b \equiv 1 \pmod 2$, forcing $\Xi_f(a, b) = 0$. Therefore $\mathrm{supp}(\Xi_f)$ lies entirely on the **Arf-zero quadratic hypersurface** $Q_0 = \{(a, b) \in \mathbb{F}_2^{2n} : a \cdot b = 0\}$. Since the symplectic form is the polarization of $Q_0$,
  $$\omega(u, v) = Q_0(u \oplus v) \oplus Q_0(u) \oplus Q_0(v),$$
  *every* closed phase-space triangle $(u, v, u \oplus v)$ supported in $\mathrm{supp}(\Xi_f) \subset Q_0$ satisfies $\omega(u, v) = 0 \oplus 0 \oplus 0 = 0$! Consequently, the 3-point symplectic holonomy defect vanishes identically ($\mathcal{D}_3^{\mathrm{symp}}(f) = 0$) for every Boolean function — verified to **`0.00e+00`** across all 50 benchmark functions in [probe_alien3.py](probe_alien3.py) Section 1. *(Moving to 4-point closed quadrilaterals `Q4sym` bypasses $Q_0$ because $Q_0(u \oplus v \oplus w) = \omega(u,v) \oplus \omega(v,w) \oplus \omega(u,w)$ allows two pairs with $\omega = 1$; however, `Q4sym` vanishes on symmetric functions `MAJ_7` and `MOD3_7` because their heavy Paulis commute pairwise.)*

### 2.2 Autopsy of Prototype 2A — Exact Ceiling & Proof Analysis of $c_{\mathrm{Gromov, MW}}(f)$
Prototype 2A (**Marsden–Weinstein Boolean Gromov Nonsqueezing Capacity**) is our **#1 Glowing Ember**:
1. **Why unreduced `cGrRaw` leaked — and how Marsden–Weinstein sealed it:** Any global symmetry (like $x \mapsto x \oplus 1^n$ on `MAJ_7` or `MOD3_6`, or adding a dummy wire $n \to n + 1$) creates a stabilizer $p \in S$ with $|\Xi_f(p)|^2 = 1$, immediately collapsing unreduced $c_{\mathrm{Gromov, raw}}$ to `0.0000` (`Section 2`). Restricting to the Marsden–Weinstein symplectic quotient $S^\perp / S$ completely seals this leak (`GF_INV_6` stays `0.6094` across all 5 transformations including `+DUMMY`).
2. **Why `MC <= 3` is trapped at $c_{\mathrm{Gromov, MW}} \le 1/2$ (and why `MC = 4` breaks it):**
   * On $n = 4$, exhaustive enumeration of all $65{,}536$ Boolean functions (`Section 3A`) proves every degree-3 function satisfies $\max_b |\hat{h}(b)|^2 \ge \frac{1}{4}$.
   * On $n = 5$, every derivative $\Delta_a f$ lives on $a^\perp / \langle a \rangle \cong \mathbb{F}_2^4$. If $\deg f \ge 4$, some $\Delta_a f$ has degree 3 or 4 on 4 bits ($\max |\hat{h}|^2 \ge \frac{1}{4}$); if $\deg f = 3$, the alternating trilinear 3-form $T(a, x, y) = \Delta_a \Delta_x \Delta_y f$ on odd-dimensional $\mathbb{F}_2^5$ is dual to a 2-form of even rank $\le 4$, forcing a nonzero direction whose contraction has rank $\le 2$ (hence $\max |\hat{h}|^2 \ge \frac{1}{4}$). Thus every 5-variable Boolean function obeys $c_{\mathrm{Gromov, MW}}(f) \le \frac{1}{2}$ (`0 / 500` random + all `GF(32)` power maps in `Section 3C`).
   * For any $MC \le 3$ DAG on $n \ge 6$ wires, after Marsden–Weinstein reduction $n_{\mathrm{red}} \le 6$. If $n_{\mathrm{red}} \le 5$, the 5-variable ceiling applies; if $n_{\mathrm{red}} = 6$, the 6 linear inputs $(u_1, v_1, u_2, v_2, u_3, v_3)$ form a basis, and choosing shifts $a \in \ker(u_1, v_1, u_2, v_2, u_3)$ and $a' \in \ker(u_1, v_1, u_2, v_2, v_3)$ forces at least one derivative to have $MC \le 2$ with non-bent rank $\le 2$ or degree 3 (or else $u_3, v_3$ share the same $(g_1, g_2)$ linear combination, creating a stabilizer along $a \oplus a'$!). Hence $c_{\mathrm{Gromov, MW}} \le \frac{1}{2}$ (`0 / 500` unrestricted 3-AND DAGs at $n = 6, 7$ in `Section 3D`).
   * At $MC = 4$, all 4 `AND` gates can interleave dense fan-out across 6+ wires with *no* direction collapsing $\Delta_a f$ to a rank-2 quadratic — first breaking `0.500` in `1 / 300` random DAGs at $n = 6$ (`0.546875`).
3. **The Fatal Asymptotic Ceiling (`O(n)` Cap on Single-Cylinder Log-Capacity):**
   Since $\sum_{u \in Q_0 \setminus \{0\}} |\Xi_f(u)|^2 = 2^n - 1$ and $|Q_0| = 2^{2n-1} + 2^{n-1}$, averaging gives $\max_{u \neq 0} |\Xi_f(u)|^2 \ge \frac{2^n - 1}{2^{2n-1} + 2^{n-1} - 1} \approx 2^{1-n}$. Therefore, for *every* Boolean function $f : \mathbb{F}_2^n \to \mathbb{F}_2$:
   $$\mathcal{G}(f) = -\log_2\big(1 - c_{\mathrm{Gromov, MW}}(f)\big) \le n - 2.$$
   Worse, `GF_INV_n` ($\mathrm{Tr}(x^{-1})$ on $\mathbb{F}_{2^n}$) has Weil-bounded Kloosterman derivatives $|\Xi(a, b)| \le 4 \cdot 2^{-n/2}$, so `GF_INV_n` ALREADY achieves $\mathcal{G}(\mathrm{GF\_INV}_n) \ge n - 5$ (nearly saturating the absolute maximum!) using only $MC = O(n \log n)$ (or $O(n)$ via Chudnovsky multiplication!). Thus **no single-cylinder symplectic capacity $\mathcal{G}(f)$ can ever prove super-linear ($\omega(n)$) circuit lower bounds**!

* **Missing Bridge to Seal Pantheon 2:** Single-cylinder Gromov width $c_1$ only sees the *largest single derivative spike* (dimension $2$ inside $\mathbb{F}_2^{2n}$). Breaking past $O(n)$ requires replacing the 1-plane maximum by a **higher symplectic invariant of the entire heavy support** — either the **persistent homology of the $\varepsilon$-filtered isotropic building** on $S^\perp / S$ (fusing Pantheon 2 + Pantheon 3!) or a **circuit-tube Hofer displacement metric** on the $2(n+s)$-dimensional ancilla-lifted phase space that tracks how fan-out wires cannot be uncomputed cheaply.

---

## Autopsy 3 — Knot Theory, Khovanov Categorification & Clifford-Flat Buildings (Pantheon 3)

### 3.1 Autopsy of Prototype 3B — Boolean Khovanov-Chromatic Frobenius Homology (`Kh^{*, q=1}`)
We built a genuine Frobenius-merge chain complex ($d^2 = 0$ identically) on the $n$-cube $\{0, 1\}^n$ of coordinate subsets $S \subseteq [n]$ with $C^k(f) = \bigoplus_{|S|=k} \mathbb{F}_2[\pi_0(G_f(S))]$.
* **Theorem 3A (Exact Linear-Variable Contraction & Stabilization):**
  1. Adding a dummy wire $x_n$ ($f(x, x_n) = f(x)$) tensors the complex with the 2-term complex $(\mathbb{F}_2^2 \xrightarrow{+} \mathbb{F}_2)$ whose homology is $\mathbb{F}_2$ in degree $0$ and $0$ in degree $1$ — giving **exact stabilization invariance** (confirmed on `MOD3_5` and `GF_INV_5` in `Section 2`).
  2. XORing any single coordinate variable ($f(x) = x_i \oplus g(x_{-i})$) deletes 100% of monochromatic direction-$i$ edges, turning $d_i : C(S) \to C(S \cup \{i\})$ into the identity isomorphism and contracting **all** homology to `0` (`MOD3_5 + x_0 -> [0,0,0,0,0,0]`).
* **The Fatal Leak (Reidemeister I without Reidemeister II/III):**
  Because the hypercube edges $x \leftrightarrow x \oplus e_i$ are hardcoded to the standard coordinate basis $\{e_1, \dots, e_n\}$, applying an invertible free-`XOR` basis change $M \in \mathrm{GL}_n(\mathbb{F}_2)$ destroys the homology (`MOD3_5 o GL_5 -> [0,0,0,0,0,0]`, `GF_INV_5 o GL_5 -> [0,0,0,0,0,0]`). Furthermore, only `7 / 30` random 5-bit functions have nonzero `Kh^{*,1}` at all (`Section 4`). It behaves like a knot invariant obeying Reidemeister I (stabilization) while failing Reidemeister II and III!

### 3.2 Autopsy of Prototype 3A — Affine-Flat ($\Sigma_{\mathrm{flat}}$) & Clifford-Flat ($\mathcal{N}_{\mathrm{quad}}$) Nerve Homology
Replacing coordinate-cube edges by the **affine subspace poset** completely fixes `AGL_n` and free-`XOR` invariance — and breaks the $O(n)$ ceiling completely (super-exponential Betti numbers!). Yet **two sharp leaks** appeared in `Section 4`:
1. **In $\Sigma_{\mathrm{flat}}(f)$ ($\deg \le 1$ flatness), bent quadratics already explode $\beta_2$:** On $n = 4$, `QUAD_MAX` ($MC = 2$, degree 2) already hits `Betti = [1, 1, 76, 0]` — nearly matching `MAJ_4` and `MOD3_4` (`[1, 0, 90, 0]`)! Reason: a bent quadratic has *zero* flat 3-planes, so its maximal flat subspaces are the isotropic 2-planes of the symplectic polar space $W(3, 2)$ (a Solomon–Tits spherical building with massive $\beta_2$!). Meanwhile, at $n = 5, 6$, $\beta_1(\Sigma_{\mathrm{flat}})$ collapses to `0` on `GF_INV`, `MOD3`, `MAJ`, and `RAND` because half of all 2-planes are flat, filling every 1-cycle and pushing all topology up into higher Betti numbers $\beta_2, \beta_3, \dots$.
2. **In $\mathcal{N}_{\mathrm{quad}}(f)$ ($\deg \le 2$ flatness), `AND_n` explodes top-dimensional $\beta_{n-1}$ for the *wrong* reason:** Upgrading to degree-$\le 2$ flatness kills `QUAD_MAX` cleanly to `[1, 0, 0, 0]` and cleanly separates degree 3 (`[1, 0, 21, 0]`) from degree 4 (`[1, 0, 0, 91]`) at $n = 4$. **However**, `AND_n` ($MC = n - 1$) ALSO achieves `[1, 0, 0, 91]` at $n = 4$ — and for general $n$, `AND_n` vanishes on *all* $2^n - 1$ affine hyperplanes avoiding $1^n$, making $\mathcal{N}_{\mathrm{quad}}(\mathrm{AND}_n)$ the full punctured affine hyperplane building with $\tilde{\beta}_{n-1} \sim 2^{\binom{n}{2}}$! Conversely, a truly complex function like `GF_INV_n` ($n \ge 5$) has **zero** Clifford-flat hyperplanes, pushing its homology *down* into lower dimensions!

* **Missing Bridge to Seal Pantheon 3:** Raw top Betti number measures the *abundance* of flat hyperplanes (inverting `AND_n` vs. `GF_INV_n`). Just as Knot Theory extracts the **Rasmussen $s$-invariant** (or Lee spectral sequence) from bi-graded Khovanov homology rather than summing raw Betti numbers, Boolean flatness homology needs a **bi-graded persistence filtration** by `(flatness degree d, subspace codimension c)` — measuring the **minimum codimension $c$** at which non-trivial homology survives (homological amplitude), where `AND_n` collapses at $c = 1$ while hard functions force homology down to large codimension $c$!

---

## Autopsy 4 — Quantum Many-Body Physics: Kitaev–Preskill $I_3$ & Nielsen Curvature (Pantheon 4)

### 4.1 Autopsy of Prototype 4A — Kitaev–Preskill Tripartite Mutual Information (`I3min`)
First, note a subtle trap we caught before coding: for a **3-way** partition $A \sqcup B \sqcup C = [n]$ of a pure state $|\psi_f\rangle$, $S(AB) = S(C)$, $S(BC) = S(A)$, $S(AC) = S(B)$, and $S(ABC) = 0$, so $I_3(A:B:C) \equiv 0$ identically! One *must* use a **4-way** partition $A \sqcup B \sqcup C \sqcup D = [n]$ with an unmeasured bath $D$.

With the proper 4-way partition, `Section 5B` delivered a **lethal two-sided autopsy**:
1. **Single-`AND` (`MC = 1`) saturation:** At both $n = 6$ and $n = 7$, a **single `AND` gate** $g_1 = u_1(x) v_1(x)$ (zero magic `M2 = 0.00`!) with dense `XOR` fan-in already achieves **`I3min = -1.000`** — virtually matching `GF_INV_6` (`-1.014`)! Reason: a quadratic function with dense cross-partition couplings defines a 4-party **stabilizer graph state** (the exact finite-size analog of the 2D toric code!), which is *already* topologically ordered with $I_3 = -1$ bit!
2. **Sign inversion on hard symmetric functions:** `MAJ_7` (`+0.407`), `MOD3_7` (`+0.766`), and `EXACT_2` (`+0.542`) all flip strictly **positive** because permutation-symmetric functions depend only on the additive Hamming weight $|x| = |x_A| + |x_B| + |x_C| + |x_D|$, creating GHZ-like classical multi-party redundancy ($I_3 > 0$). Plus $I_3$ breaks `GL_n` invariance (`GF_INV_6`: `-1.014 -> -1.256` under `o GL_6`, `Section 2`).

### 4.2 Autopsy of Prototype 4B — Nielsen–Milnor Geodesic Curvature on $SU(2^n)$
Evaluating Milnor's exact sectional curvature formula $K_q(Z_a, Y) = \frac{1}{\lambda_a \lambda_Y}\!\left(-\frac{3}{4}\lambda_R + \frac{1}{2}(\lambda_a + \lambda_Y) + \frac{(\lambda_a - \lambda_Y)^2}{4\lambda_R}\right)$ along $H_f = \pi \sum_a \hat{f}(a) Z_a$ against all 2-local easy Paulis $Y \in \mathcal{P}_2$ ($\lambda_Y = 1$, penalty $q = 100$ on weight $> 2$) revealed three exact regimes:
* Weight-$2$ terms lifted to weight $3$: **negative** saddle curvature $-\frac{3}{4}q$.
* Weight-$3$ terms lowered to weight $2$: **positive** ridge curvature $+\frac{1}{4}q$.
* Weight-$\ge 4$ terms staying at weight $\ge 3$: **flat high-penalty desert** $O(1/q^2)$.

This collapses cleanly on Boolean circuits for **two fundamental reasons**:
1. **Pure Walsh weight-class collapse & `LIN_PARITY` pathology:** Because $H_f$ is diagonal in the $Z$-basis, the Ricci sum depends *only* on the fraction of Walsh energy at weights $|a| = 1, 2, 3, \ge 4$. Thus `AND_2` (`MC = 1`) maximizes negative curvature (`-1475.0` at $n = 7$), `LIN_PARITY` (`MC = 0`) hits `Desert = 1.00` (its single Walsh spike sits at weight $n \ge 4$!), and `GF_INV_7` has net *positive* curvature (`+116.1`).
2. **The Classical Ancilla-Uncomputation Loophole:** Nielsen's Riemannian distance on $SU(2^n)$ bounds circuits operating *strictly on $n$ qubits with no ancillas* trying to synthesize the exact diagonal unitary $D_f$. A classical fan-out circuit with $s$ `AND` gates instead acts on $n + s$ wires, entangles inputs with $s$ ancillas, applies a single `Z` phase on the output wire, and **uncomputes** the $s$ ancillas — a massive geodesic shortcut through $SU(2^{n+s})$ that bypasses the flat desert of $SU(2^n)$ entirely!

* **Missing Bridge to Seal Pantheon 4:** Any quantum geometric lower bound for classical circuits MUST be **ancilla-stabilized** — lower-bounding $\inf_{m \ge 0} d_{\mathrm{Nielsen}}(I_{n+m}, D_f \otimes I_m)$ over *all* ancilla dimensions $m$ AND invariant under `CNOT` (`GL_n`) re-encodings, rather than measuring curvature along the single ancilla-free tangent vector $H_f \in \mathfrak{su}(2^n)$.

---

## Autopsy 5 — Voiculescu Free Probability & Random Matrix Floquet Chaos (Pantheon 5)

### 5.1 Autopsy of Prototype 5A — Voiculescu Free-Pair Floquet Unitary $U_f = D_f H_n D_f H_n$
Since $A_f = D_f$ and $B_f = H_n D_f H_n$ are real symmetric involutions ($A_f^2 = B_f^2 = I$), the real symmetric average $S_f = \frac{1}{2}(U_f + U_f^T)$ has exact eigenvalues $\cos \theta_j$ where $e^{\pm i \theta_j}$ are the eigenvalues of $U_f$. On the Clifford group:
* Linear $f(x) = a \cdot x$ gives $U_f = Z_a X_a$, so $U_f^2 = (-1)^{|a|} I$ ($\theta \in \{0, \pi, \pi/2\}$).
* Bent quadratic $f(x) = x^T Q x$ ($Q^2 = I$) acts on $\mathbb{F}_2^{2n}$ by $\begin{pmatrix} I & Q \\ Q & 0 \end{pmatrix}$, whose cube is $I$, proving **$U_f^3 = \pm I$** (all eigenangles collapse to cube roots of unity: `uAng = 0.02`, `ChiFr = -1.224` at $n = 7$!).

Yet Prototype 5A suffered **three fatal leaks**:
1. **Hyper-fast chaos at `MC <= 3` (`Section 5C`):** Boolean fan-out circuits scramble *explosively* fast! On $n = 7$, just **3 `AND` gates** already hit `uAng = 0.922`, `ChiFr = +0.022`, and `FrDef = 0.0062`; **4 `AND` gates** hit `uAng = 1.000`, `ChiFr = +0.029`, `FrDef = 0.0020` — completely saturating Voiculescu asymptotic freeness and matching `GF_INV_7` (`uAng = 1.000`, `ChiFr = +0.030`, `FrDef = 0.006`)!
2. **Symmetry freezing on hard symmetric targets:** Any permutation $\pi \in S_n$ commutes with $H_n$. Whenever $f$ is symmetric (`MAJ_7`, `MOD3_7`, `EXACT_2`), $U_f$ block-diagonalizes into tiny $S_n$-irreps with huge degeneracies (`uAng = 0.05–0.14`, `ChiFr = -0.27` to `-2.04`), scoring *worse* than `MC <= 2` circuits!
3. **Only $\mathrm{O}_n(\mathbb{F}_2)$-invariant, not $\mathrm{GL}_n(\mathbb{F}_2)$-invariant:** Under $x \mapsto M x$, $H_n P_M H_n = P_{(M^T)^{-1}}$, so $D_{f \circ M}$ and $H_n D_{f \circ M} H_n$ conjugate by the same permutation only when $M^T M = I$. Section 2 confirms `uAng` jumps `0.91 -> 0.97` under `o GL_6` and halves `0.91 -> 0.45` under `+DUMMY`.

### 5.2 Autopsy of Prototype 5B — $\mathrm{GL}_n$-Invariant Free Commutator $C_f = \frac{i}{2}[D_f, \widetilde{H}_f]$
Pairing $D_f$ with the convolution matrix $(\widetilde{H}_f)_{x,y} = 2^{-n/2}(-1)^{f(x \oplus y)}$ makes $C_f = \frac{i}{2}[D_f, \widetilde{H}_f]$ **100% $\mathrm{GL}_n(\mathbb{F}_2)$-equivariant** and yields a breathtaking coincidence on `GF_INV_7`: its 4th free cumulant excess hits **`k4C = -0.02`** (exact Wigner Semicircle Law $\kappa_4^{\mathrm{free}} = 0$!) with effective spectral rank **`rkC = 64.5`** ($N/2 = 64$).

**Exact algebraic cause of the fatal leak (`QUAD_MAX: rkC = 42.0`):**
Note that $(K_f)_{x, y} = \frac{1}{2\sqrt{N}}\big((-1)^{f(x)} - (-1)^{f(y)}\big)(-1)^{f(x \oplus y)}$ vanishes whenever $f(x) = f(y)$, so $C_f$ is literally the **off-diagonal block of $\widetilde{H}_f$ between $S_0 = f^{-1}(0)$ and $S_1 = f^{-1}(1)$**. For *any* bent function (including degree-2 quadratic `QUAD_MAX`!), every Walsh coefficient satisfies $|\hat{f}(\alpha)| = 2^{-n/2}$, making $\widetilde{H}_f$ **orthogonal/unitary**! By the **Cosine–Sine (CS) decomposition** of a $2^n \times 2^n$ orthogonal matrix partitioned into $(|S_0|, |S_1|)$ blocks, the off-diagonal block inherits nearly maximal singular rank $\approx 2 \min(|S_0|, |S_1|)$ — instantly giving `QUAD_MAX` (`deg = 2`) an effective rank of `42.0` at $n = 6, 7$, beating `RAND_1 = 24.0` at $n = 6$ and `MOD3_7 = 32.3` at $n = 7$! (Additionally, adding a linear shift $f \mapsto f \oplus a \cdot x$ inserts an asymmetric $Z_a$ factor, breaking `+LINEAR` invariance in `Section 2`: `33.6 -> 32.1`.)

* **Missing Bridge to Seal Pantheon 5:** Free-probability / RMT invariants on a *single* $2^n \times 2^n$ operator scramble to Haar/Wigner statistics after only $O(1)$ nonlinear fan-out gates (analogous to 3-layer quantum circuits forming approximate unitary designs!). To resist fast scrambling, Voiculescu's free entropy $\chi^*(X_1, \dots, X_m)$ must be evaluated not on a single oracle pair $(D_f, H_n D_f H_n)$, but on a **multi-variable non-commutative tuple of higher-order Clifford-invariant derivative operators** whose *joint* non-crossing cumulants vanish only when $f$ escapes all low-MC algebraic factorizations — a genuinely open free-probability construction.

---

## Summary Table of Exact Leaks & Missing Bridges

| Pantheon | Exact Structural Mechanism of Failure / Ceiling | Exact Missing Bridge for Round 4 |
| :--- | :--- | :--- |
| **1. Popa $\mathrm{II}_1$ Factors** | Finite-dim $M_{2^n}$ makes every subalgebra hyperfinite; $\mathrm{Int}(\mathcal{B}_f \prec B_S) = 2^{-|\bar{S}|}\mathrm{Tr}(\rho_S^2)$ caps log-purity at $\lfloor n/2 \rfloor$. | Inductive-limit $\mathrm{II}_1$ factor of a circuit *family* $\{f_n\}$, or ancilla-inclusive transition algebra separating uniform spectral gap from hyperfinite circuits. |
| **2. Gromov Nonsqueezing** | Real states sit on $Q_0 = \{a \cdot b = 0\} \implies \mathcal{D}_3^{\mathrm{symp}} \equiv 0$; single 2-plane log-capacity capped at $\mathcal{G}(f) \le n - 2$ (saturated by `GF_INV_n`). | Lift from 1-plane Gromov width to **$\varepsilon$-filtered persistent homology of the isotropic building** on $S^\perp / S$, or ancilla-lifted Hofer displacement capacity. |
| **3. Khovanov & Buildings** | `Kh^{*,1}` fails `GL_n` & `+x_0` (R1 without R2/R3); raw $\tilde{\beta}_{n-1}(\mathcal{N}_{\mathrm{quad}})$ explodes on `AND_n` via excess flat hyperplanes. | **Persistent Flatness Filtration** by `(degree d, codimension c)` extracting **Homological Amplitude** (Boolean Rasmussen $s$-invariant) to invert `AND_n` vs. `GF_INV_n`. |
| **4. Quantum Many-Body** | 1 `AND` gate (`MC = 1`) creates a 4-party stabilizer code saturating $I_3 = -1.000$; Nielsen curvature on $SU(2^n)$ ignores ancilla-uncomputation shortcuts. | Ancilla-stabilized geodesic distance $\inf_m d_{\mathrm{Nielsen}}(I_{n+m}, D_f \otimes I_m)$ quotiented by `CNOT`/`GL_n` gauge transformations. |
| **5. Voiculescu Free Prob.** | 3–4 `AND` gates already trigger full Floquet quantum chaos (`uAng = 1.00`); CS-decomposition lets bent quadratics saturate `rkC = 42.0`. | Joint Voiculescu free entropy $\chi^*$ on a Clifford-invariant tuple of multi-order derivative operators resistant to $O(1)$-gate unitary design scrambling. |
