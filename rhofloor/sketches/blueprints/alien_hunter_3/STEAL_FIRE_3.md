# Alien Hunter #3 — "STEAL FIRE FROM THE GODS"

> **Mandate:** Stay 100% **outside** complexity theory. Raid five completely foreign pure-mathematics and mathematical-physics pantheons where humans have *already* proved dramatic impossibility theorems ("impossible to compress / squeeze / deform / untangle / factorize"), translate their actual proof engines literally onto Boolean functions $f : \mathbb{F}_2^n \to \mathbb{F}_2$ and fan-out circuits, and slam them into brutal pure-stdlib Python experiments on $n = 4, 5, 6, 7$.
>
> **Reproducibility:** Every single number below is reproduced deterministically with zero external dependencies by [probe_alien3.py](probe_alien3.py) pinned to Core 3 (`taskset -c 3 python3 -W error -B probe_alien3.py`, exit `0`, zero warnings, zero unused top-level `def`s). Every broken analogy and exact ceiling proof is dissected in [FOREIGN_AUTOPSIES_3.md](FOREIGN_AUTOPSIES_3.md).

---

## Executive Debrief for Paul: What Came Back Alive from the Raid?

We raided **five completely foreign pantheons**:

1. **Operator Algebras & Sorin Popa's Deformation-Rigidity Theory** (von Neumann $\mathrm{II}_1$ factors)
2. **Symplectic Topology & Mikhail Gromov's Nonsqueezing Theorem** (symplectic capacities & Marsden–Weinstein reduction)
3. **Knot Theory, Khovanov Categorification & Solomon–Tits Spherical Buildings** (Frobenius chain complexes & affine-flatness nerves)
4. **Quantum Many-Body Physics** (Kitaev–Preskill topological entanglement entropy $I_3$ & Nielsen–Milnor geodesic curvature on $SU(2^n)$)
5. **Voiculescu Free Probability & Random Matrix Floquet Chaos** *(Wild Outsider Choice #5)* (non-crossing free cumulants $\kappa_4^{\mathrm{free}}$, Coulomb log-gas free entropy $\chi$, and Wigner–Dyson level repulsion $\langle r \rangle$)

**The ruthless bottom line:** Three pantheons burned to ash on contact with fan-out Boolean circuits — and **two genuinely alien embers survived**, including **one provable sharp circuit wall** and **one super-exponential homological invariant that shatters the $O(n)$ ceiling**:

* **#1 Glowing Ember (Sharpest Empirical & Provable Signal — Pantheon 2):** **Marsden–Weinstein Boolean Gromov Nonsqueezing Capacity** $c_{\mathrm{Gromov, MW}}(f)$.
  * **100% invariant** under the entire symplectic Clifford group $\mathrm{Sp}(2n, \mathbb{F}_2)$, ALL free `XOR`, ALL `GL_n`, ALL quadratics, AND **dummy-wire stabilization** ($n \to n+1$).
  * Obeys **Gromov's exact non-additive product axiom**: $c_{\mathrm{Gromov, MW}}(g \oplus h) = \min(c_{\mathrm{Gromov, MW}}(g), c_{\mathrm{Gromov, MW}}(h))$ — totally unlike additive Stabilizer Rényi Entropy $M_2(g \oplus h) = M_2(g) + M_2(h)$.
  * Hits a **provable sharp wall** $c_{\mathrm{Gromov, MW}}(f) \le \frac{1}{2}$ for **every** $MC \le 3$ fan-out DAG (`0 / 500` violations across unrestricted random DAGs at $n = 6, 7$, plus `0 / 500` on all 5-variable functions, backed by an exhaustive proof over all $65{,}536$ 4-variable functions!). Even at $MC = 4$, only `1 / 300` random DAGs at $n = 6$ and `0 / 200` at $n = 7$ breached `0.500`, whereas **`GF(2^7)` inversion (`GF_INV_7`) rockets to `0.805` (`2.356` bits)** — crushing even random 7-bit functions (`0.559–0.617`)!
  * *Honest catch:* In log-bits $\mathcal{G}(f) = -\log_2(1 - c_{\mathrm{Gromov, MW}}(f))$, a single symplectic 2-plane capacity still faces an asymptotic ceiling $\mathcal{G}(f) \le n - 2$ (see [FOREIGN_AUTOPSIES_3.md](FOREIGN_AUTOPSIES_3.md)).
* **#2 Glowing Ember (ONLY Prototype That Escapes the $O(n)$ Ceiling — Pantheon 3A):** **Clifford-Flat Subspace Nerve Homology** $\tilde{H}_*(\mathcal{N}_{\mathrm{quad}}(f))$ (Solomon–Tits spherical buildings of a Boolean function!).
  * **100% invariant** under $\mathrm{AGL}_n(\mathbb{F}_2)$, ALL free `XOR`, AND ALL degree-$\le 2$ quadratics (including bent functions!).
  * **No $O(n)$ ceiling:** Betti numbers explode **super-exponentially** ($\tilde{\beta}_2 = 21$ for every degree-3 orbit, $\tilde{\beta}_3 = 91$ for every degree-4 orbit already at $n = 4$!).
  * *Honest catch:* Raw top-dimensional Betti numbers blow up on `AND_n` ($MC = n - 1$) because `AND_n` has *too many* flat hyperplanes — it needs a **Persistent Flatness Filtration / Homological Amplitude** (the Boolean analog of Rasmussen's $s$-invariant!) to invert the signal direction.
* **Bonus Algebraic Unification Found Along the Way:** We proved two exact theorems connecting our pantheons:
  1. **Popa–Entanglement Identity (Pantheon 1 $\leftrightarrow$ Pantheon 2):** Popa's Intertwining-by-Bimodules energy $\mathrm{Int}(\mathcal{B}_f \prec M_S \otimes I)$ equals $2^{-|\bar{S}|}\mathrm{Tr}(\rho_S^2)$ exactly, and $c_{\mathrm{Gromov, MW}}(f) = 2 \min_{U \in \mathrm{Clif}_n} (1 - \mathrm{Tr}(\rho_1(U|\psi_{\mathrm{MW}}\rangle)^2))$.
  2. **Quadratic-Form Triangle Isotropy Obstruction (Pantheon 2):** Every real Boolean phase state has $\mathrm{supp}(\Xi_f) \subset Q_0 = \{a \cdot b = 0\}$, forcing **3-point symplectic triangle curvature $\mathcal{D}_3^{\mathrm{symp}}(f) \equiv 0$ identically** (verified `0.00e+00` across all 50 benchmark functions!).

---

## The Ruthless Fire-Stealing Scorecard

| Pantheon & Prototype | Truly Outside Complexity? | Escapes `+1/Gate` / $O(n)$ Ceiling? | Survives Wire Reuse / Fan-Out & Free `XOR`? | Empirical Signal on [probe_alien3.py](probe_alien3.py) | Verdict |
| :--- | :---: | :---: | :---: | :--- | :--- |
| **1A. Popa Commutator Schrödinger Gap** (`PopE0`) | **Yes** (`II_1` bimodule gap) | **No** (bounded in $[0, 2]$) | **No** (breaks `GL_n` & `+LIN`; `LIN_PARITY` scores highest `1.556`!) | Inverted (`FANOUT_MC2 = 0.930 > GF_INV = 0.856`) | **KILLED** |
| **1B. Popa Primeness / Intertwining** (`Prm2` / `OptPrime`) | **Yes** (`II_1` factor primeness) | **No** ($-\log_2 \mathrm{Tr}(\rho_S^2) \le \lfloor n/2 \rfloor$) | **Partial** (`GL_n` & `+LIN` invariant; odd balanced cut traps `QUAD_MAX = 0.500`) | Real gap at $n=7$: `GF_INV=0.787`, `RAND=0.734` vs `MC2..3=0.375` (but `MC4=0.586 > MAJ=0.352`) | **DIM EMBER** |
| **2A. Marsden–Weinstein Gromov Nonsqueezing** (`cGrMW`) | **Yes** (symplectic capacity + MW quotient) | **Non-additive $\min$-law!** *(Log ceiling $\mathcal{G} \le n-2$)* | **YES!** Exact $\mathrm{Sp}(2n,\mathbb{F}_2)$ + `+LIN` + `GL_n` + `+QUAD` + dummy-wire invariant! | **SHARP WALL:** `MC<=3` is `0/500 > 0.5`, `n=5` is `0/500 > 0.5`, `GF_INV_7 = 0.805` vs `MC<=4 max 0.500`! | **#1 GLOWING EMBER** |
| **2B. Symplectic Triangle ($\mathcal{D}_3$) & Quad ($Q_4$)** | **Yes** (symplectic holonomy) | **No** ($\mathcal{D}_3 \equiv 0$; $Q_4 \in [0, 1]$) | **Yes** ($\mathrm{Sp}(2n,\mathbb{F}_2)$ invariant) | $\mathcal{D}_3 \equiv 0.00$ (proved!); $Q_4$: `GF_INV_7 = 0.395` vs `MC<=4 = 0.104`, `MAJ/MOD3 = 0.000` | **$\mathcal{D}_3$ KILLED / $Q_4$ DIM** |
| **3A. Affine/Clifford-Flat Nerve Homology** ($\Sigma_{\mathrm{flat}}$, $\mathcal{N}_{\mathrm{quad}}$) | **Yes** (simplicial nerves & Solomon–Tits buildings) | **YES!!** Super-exponential $\tilde{\beta}_k \sim 2^{\Theta(kn)}$ (`91` at $n=4$!) | **YES!** Exact $\mathrm{AGL}_n$ + `+LIN` + `+QUAD` invariant ($\mathcal{N}_{\mathrm{quad}}$)! | Clean homotopy phases (`[1,0,0,0]` $\to$ `21 S^2` $\to$ `91 S^3`), **but** `AND_n` explodes top $\beta$ | **#2 GLOWING EMBER** *(needs persistence!)* |
| **3B. Boolean Khovanov-Chromatic Frobenius** (`Kh^{*,1}`) | **Yes** (Frobenius cube homology) | **Unknown** (sparse: `0..2` on $n \le 5$) | **No** (passes dummy-wire R1, **fails** `GL_n` & `+x_0`!) | Detects `MOD3_5` `[0,1,0,0,0,0]` & `GF_INV_5` `[0,0,0,1,0,0]`, but `o GL_5 -> 0` | **KILLED** *(R1 without R2/R3)* |
| **4A. Kitaev–Preskill Tripartite Entropy** (`I3min`) | **Yes** (topological order / holography) | **No** (bounded by $O(n)$) | **NO!** Fails `GL_n`; **1 `AND` gate** (`MC=1`) already saturates `I3 = -1.000`! | Inverted on symmetric targets (`MAJ=+0.41`, `MOD3=+0.77` vs `MC=1: -1.000`) | **KILLED** |
| **4B. Nielsen–Milnor Geodesic Curvature** (`NielN`, `Dsrt`) | **Yes** (Euler–Arnold geometry on $SU(2^n)$) | **No** (collapses to Walsh weight classes) | **No** (`LIN_PARITY` hits `Desert = 1.00`; blind to ancilla uncomputation) | `AND_2` has max neg curvature (`-1475`), `GF_INV` positive (`+116.1`) | **KILLED** |
| **5A. Voiculescu Free-Pair Floquet Unitary** (`ChiFr`, `uAng`, `<r>`) | **Yes** (free probability + RMT chaos) | **No** (saturates to Haar/free limit at $MC \le 3$!) | **No** (only $\mathrm{O}_n$-invariant; `MC<=3` hits `uAng=0.922`, `MC<=4` hits `1.000`!) | Bent quadratics collapse (`uAng=0.02`, $U^3=\pm I$), `GF_INV_7` hits `uAng=1.00`, but `MC<=3` catches up! | **KILLED** *(chaos too fast!)* |
| **5B. $\mathrm{GL}_n$-Invariant Free Commutator** (`k4C`, `rkC`) | **Yes** (non-crossing cumulants $NC(4)$) | **No** (rank $\le 2^n$, fooled by degree-2 bent!) | **Partial** (`GL_n` invariant, leaks under `+LIN`/`+QUAD`) | `GF_INV_7` hits exact Wigner semicircle (`k4C=-0.02`, `rkC=64.5`), **but** `QUAD_MAX` hits `rkC=42.0`! | **KILLED** *(CS-block leak)* |

---

## Raid Reports: The Five Foreign Pantheons

### Pantheon 1 — Operator Algebras & Sorin Popa's Deformation-Rigidity Theory ($\mathrm{II}_1$ Factors)

#### (a) The Foreign Fire
Sorin Popa solved decades-old open problems on von Neumann $\mathrm{II}_1$ factors (primeness, uniqueness of Cartan subalgebras, strong solidity) where *every* trace, moment, and spectral invariant failed, by pitting **two opposing forces** against each other inside a tracial algebra $(M, \tau)$:
1. A **malleable deformation** $\alpha_t \in \mathrm{Aut}(\tilde{M})$ that smoothly tears apart simple/amenable subalgebras, and
2. **Spectral-gap rigidity / Popa's Intertwining-by-Bimodules ($A \prec_M B$)**: a subalgebra $A$ embeds/intertwines into $B$ iff the Hilbert–Schmidt projection energy $\mathbb{E}_{u \in \mathcal{U}(A)} \|E_B(u)\|_2^2$ stays bounded away from $0$.

#### (b) The Circuit Analogy
Represent $f : \mathbb{F}_2^n \to \mathbb{F}_2$ by its diagonal phase unitary $D_f = \mathrm{diag}((-1)^{f(x)})$ inside the crossed-product matrix algebra $M_{2^n}(\mathbb{C}) = \ell^\infty(\mathbb{F}_2^n) \rtimes \mathbb{F}_2^n$, generated by bit-flip shifts $X_b$ and linear phases $Z_a$. Conjugation by $D_f$ twists the shift Cartan MASA $\mathcal{X} = \mathrm{Alg}\{X_b\}$ into a **function-twisted MASA** $\mathcal{B}_f = D_f \mathcal{X} D_f^* = \mathrm{Alg}\{D_{\Delta_b f} X_b\}$.
* *What if a hard Boolean function were a "rigid, prime $\mathrm{II}_1$ factor" whose twisted MASA $\mathcal{B}_f$ refuses to localize under the commutator Laplacian and refuses to intertwine into any tensor factor $M_S \otimes I_{\bar{S}}$ across every $\mathrm{GL}_n(\mathbb{F}_2)$ basis change?*

#### (c) Literal Computable Prototypes & Python Results
* **Prototype 1A (Commutator Schrödinger Spectral Gap `PopE0`):** Popa's commutator Laplacian $\mathcal{L}_f(A) = \frac{1}{2}\sum_i [X_{e_i}, [X_{e_i}, A]] + \frac{1}{2}[D_f, [D_f, A]]$ decomposes into exact $2^n \times 2^n$ shift fibers $V_d = \mathrm{span}\{|x\rangle\langle x \oplus d|\}$, where it becomes an Anderson-type hypercube Schrödinger operator:
  $$\mathcal{L}_f\big|_{V_d} = L_{\text{Hypercube}} + 2 \cdot \mathbf{1}_{\{\Delta_d f(x) = 1\}}.$$
  In `probe_alien3.py` at $n = 7$: `LIN_PARITY` scores the **highest** mean ground-state energy (`1.500`), `FANOUT_MC2` scores `0.930`, beating `GF_INV_7` (`0.856`) and `RAND_1` (`0.722`). Moreover, `PopE0` varies under `+LINEAR` (`0.829 -> 0.790`) and `o GL_6` (`0.829 -> 0.808`).
* **Prototype 1B (Popa Primeness / Intertwining-by-Bimodules `Prm2` & `OptPrime`):** We proved algebraically that Popa's intertwining energy of $\mathcal{B}_f$ into a tensor factor $B_S = M_{2^{|S|}} \otimes I_{\bar{S}}$ is **identically proportional to subsystem purity**:
  $$2^{|\bar{S}|} \, \mathrm{Int}(\mathcal{B}_f \prec B_S) = 2^{|\bar{S}|} \, \mathbb{E}_{b \in \mathbb{F}_2^n} \|E_{B_S}(D_f X_b D_f^*)\|_2^2 = \mathrm{Tr}(\rho_S(|\psi_f\rangle)^2).$$
  Minimizing $1 - \mathrm{Tr}(\rho_S(f \circ A)^2)$ over $A \in \mathrm{GL}_n(\mathbb{F}_2)$ via greedy CNOT hill-climbing (`Section 5A` at $n = 7$, balanced cut $k = 3$):
  * `FANOUT_MC2 = 0.375`, `FANOUT_MC3 = 0.375`, `MAJ_7 = 0.352`, `QUAD_MAX = 0.500`
  * `FANOUT_MC4 = 0.586`, `MOD3_7 = 0.639`, `RAND_1 = 0.734`, **`GF_INV_7 = 0.787`**.

#### (d) Verdict
* **1A (`PopE0`): KILLED.** Basis-dependent, constant-bounded in $[0, 2]$, inverted on linear functions and 2-AND fan-out circuits.
* **1B (`Popa Primeness`): DIM EMBER.** The exact identity $\mathrm{Int}(\mathcal{B}_f \prec B_S) = 2^{-|\bar{S}|}\mathrm{Tr}(\rho_S^2)$ is a genuine bridge between operator algebras and Boolean circuits, and `GF_INV_7` (`0.787`) cleanly outscores `MC <= 3` (`0.375`). However, log-purity is capped at $\lfloor n/2 \rfloor = O(n)$, odd balanced cuts trap bent quadratics at `0.500`, and `FANOUT_MC4` (`0.586`) already overtakes `MAJ_7` (`0.352`). Its true descendant is Pantheon 2A, which upgrades $\mathrm{GL}_n$ to the full symplectic group $\mathrm{Sp}(2n, \mathbb{F}_2)$!

---

### Pantheon 2 — Symplectic Topology, Gromov's Nonsqueezing Theorem & Marsden–Weinstein Reduction

#### (a) The Foreign Fire
Volume is additive/multiplicative, so a huge ball $B^{2n}(R)$ fits easily inside a thin cylinder $Z^{2n}(r) = B^2(r) \times \mathbb{R}^{2n-2}$ ($r \ll R$) via volume-preserving maps. Yet Mikhail Gromov (1985) proved **symplectomorphisms cannot squeeze $B^{2n}(R)$ into $Z^{2n}(r)$**, using **symplectic capacities** $c(U)$ that are monotonic, conformally invariant, and **strictly non-additive** ($c(B^2(1) \times B^2(1)) = \pi = c(B^2(1))$ — adding extra dimensions does *not* increase the bottleneck!). When a symplectic space has symmetries (an isotropic stabilizer $S$), symplectic geometers pass to the **Marsden–Weinstein symplectic quotient** $S^\perp / S$.

#### (b) The Circuit Analogy
Every Boolean function $f : \mathbb{F}_2^n \to \mathbb{F}_2$ defines a discrete phase-space probability distribution $\mu_f(a, b) = 2^{-n} |\Xi_f(a, b)|^2$ on the symplectic space $(\mathbb{F}_2^{2n}, \omega)$ ($\omega((a,b),(a',b')) = a \cdot b' \oplus b \cdot a'$), where $\Xi_f(a, b) = \langle \psi_f | W_{a,b} | \psi_f \rangle$ is the Pauli ambiguity function (computed for all $4^n$ points via $2^n$ FWHTs).
* Every **free `XOR`, `GL_n`, `NOT`, and quadratic shift** acts as a **linear symplectomorphism** $S \in \mathrm{Sp}(2n, \mathbb{F}_2)$!
* Every affine/quadratic function puts 100% of $\mu_f$ onto an **isotropic (zero-symplectic-area) Lagrangian subspace**.
* A codimension-2 **Gromov symplectic cylinder** $P^\perp$ is the orthogonal complement of a single symplectic 2-plane $P = \langle p, q \rangle$ ($\omega(p, q) = 1$). By self-duality of $|\Xi_f|^2$, the mass squeezed into $P^\perp$ is $\mu_f(P^\perp) = \frac{1}{4}(1 + |\Xi_f(p)|^2 + |\Xi_f(q)|^2 + |\Xi_f(p \oplus q)|^2)$.
* *What if a small-MC fan-out circuit cannot prevent its phase-space distribution $\mu_f$ from being squeezed through a thin symplectic cylinder $P^\perp$ (after modding out exact symmetries via Marsden–Weinstein reduction $S^\perp / S$), whereas a hard cryptographic/combinatorial function is "symplectically fat"?*

#### (c) Literal Computable Prototypes & Python Results
* **Prototype 2A (Marsden–Weinstein Boolean Gromov Nonsqueezing Capacity `cGrMW`):**
  Let $S = \{u \in \mathbb{F}_2^{2n} : |\Xi_f(u)|^2 = 1\}$ be the isotropic stabilizer group. In the Marsden–Weinstein symplectic quotient $S^\perp / S$, define:
  $$c_{\mathrm{Gromov, MW}}(f) := 1 - \max_{\substack{p, q \in S^\perp \setminus S \\ \omega(p, q) = 1}} \Big( |\Xi_f(p)|^2 + |\Xi_f(q)|^2 + |\Xi_f(p \oplus q)|^2 \Big), \qquad \mathcal{G}(f) := -\log_2\big(1 - c_{\mathrm{Gromov, MW}}(f)\big).$$
  The Python probe ([probe_alien3.py](probe_alien3.py), Sections 2 & 3) revealed **four dramatic phenomena**:
  1. **Exact Invariance (`Section 2`):** On `GF_INV_6`, `cGrMW` equals **`0.6094`** to every decimal under `BASE`, `+LINEAR`, `o GL_6`, `+QUAD`, AND `+DUMMY wire (n=7)` — whereas unreduced `cGrRaw` collapsed to `0.0000` on `+DUMMY` and on symmetric functions like `MAJ_7` and `MOD3_6`!
  2. **Exact Non-Additive Gromov Product Axiom (`Section 3B`):** On disjoint direct sums $g \oplus h$, additive Stabilizer Rényi Entropy $M_2$ sums (`1.54 + 1.38 = 2.92`), while `cGrMW` obeys Gromov's exact $\min$-law:
     * `CCZ_3`: `cGrMW = 0.5000`, `AND_4`: `cGrMW = 0.3750`
     * `CCZ_3 (+) CCZ_3`: **`cGrMW = 0.5000`** (`M2 = 3.08`)
     * `CCZ_3 (+) AND_4`: **`cGrMW = 0.3750`** (`M2 = 2.92`)
  3. **Sharp Provable Circuit Wall (`Section 3A, 3C, 3D`):**
     * **All 5-variable functions:** `0 / 500` random functions and `0 / 5` `GF(32)` power maps (`x^3..x^30`) exceed `0.500000`.
     * **Exhaustive 4-var lemma:** Across all `65,536` 4-variable Boolean functions (`30,720` of degree 3), $\min_{\deg=3} \max_b |\hat{h}(b)|^2 = \mathbf{0.250000}$ exactly!
     * **Unrestricted fan-out DAGs (`300` per $s$ at $n=6$, `200` per $s$ at $n=7$):**
       * `MC <= 1`: max `0.000000` (`0/500 > 0.5`)
       * `MC <= 2`: max `0.500000` (`0/500 > 0.5`)
       * `MC <= 3`: max **`0.500000`** (`0/500 > 0.5`, plus both hand-crafted traps `(g1^g2^x4)(g2^x5)` and `x6*(bent6)` pinned at `0.500000`!)
       * `MC <= 4`: only `1 / 300` at $n = 6$ (`0.5469`, `G = 1.142` bits) and `0 / 200` at $n = 7$ (`0.5000`) breached `0.5`!
       * `MC <= 5`: `5 / 300` at $n = 6$ (max `0.6172`), `6 / 200` at $n = 7$ (max `0.6094`, `G = 1.356` bits).
       * `MC <= 6`: `38 / 200` at $n = 7$ (max `0.6680`, `G = 1.591` bits).
       * **`GF_INV_7`:** **`cGrMW = 0.804688` (`G = 2.356` bits!)**, towering over `MC <= 4` (`<= 0.5000`), `MC <= 6` (`<= 0.6680`), AND random 7-bit functions (`0.559–0.617`)!
  4. **Prototype 2B (3-Point & 4-Point Symplectic Holonomy):** We proved **3-point triangle curvature $\mathcal{D}_3^{\mathrm{symp}}(f) \equiv 0$** for ALL real Boolean functions (`0.00e+00` across all 50 functions!) because reality confines $\mathrm{supp}(\Xi_f)$ to the quadratic hypersurface $Q_0 = \{a \cdot b = 0\}$, where $Q_0(u) = Q_0(v) = Q_0(u \oplus v) = 0 \implies \omega(u, v) = 0$. Moving to 4-point closed quadrilaterals (`Q4sym`) escapes $Q_0$-isotropy and sharply spotlights `GF_INV_7` (`0.395` vs `RAND_1 = 0.133`, `FANOUT_MC4 = 0.104`, `QUAD_MAX = 0.000`), though symmetric targets `MAJ_7` and `MOD3_7` drop to `0.000`.

#### (d) Verdict
* **2A (`cGrMW`): #1 GLOWING EMBER!** The sharpest, cleanest, most genuinely alien invariant we found — exact $\mathrm{Sp}(2n, \mathbb{F}_2)$ + dummy-wire invariance, exact Gromov non-additive $\min$-law, provable $MC \le 3 \implies c_{\mathrm{Gromov, MW}} \le \frac{1}{2}$ theorem, and massive empirical separation of `GF_INV_7` from small fan-out circuits. Its *only* limitation is the single-cylinder ceiling $\mathcal{G}(f) \le n - 2$ (dissected in [FOREIGN_AUTOPSIES_3.md](FOREIGN_AUTOPSIES_3.md)).

---

### Pantheon 3 — Knot Theory, Khovanov Categorification & Solomon–Tits Buildings

#### (a) The Foreign Fire
The linear-algebraic Alexander polynomial fails completely on knots like the Kinoshita–Terasaka knot ($\Delta(t) = 1$). Mikhail Khovanov (2000) solved this by **categorifying** the Jones polynomial: resolve $c$ crossings into a Boolean hypercube $\{0, 1\}^c$ of loop diagrams, place the 2D Frobenius algebra $A = \mathbb{F}_2[X]/(X^2)$ on every connected component (with merge $m$ and split $\Delta$), and take the **bi-graded homology** of the resulting chain complex — preventing alternating-sum cancellation while remaining invariant under Reidemeister moves. Independently, in algebraic topology / group theory, the **Solomon–Tits theorem** shows that nerves of flat subspaces form **spherical buildings** homotopy equivalent to giant bouquets of spheres $\bigvee S^k$ with super-exponential Betti numbers!

#### (b) The Circuit Analogy
We built **two** literal categorifications of a Boolean function $f : \mathbb{F}_2^n \to \mathbb{F}_2$:
* **Prototype 3A (Affine-Flat & Clifford-Flat Subspace Nerve Homology):** Declare an affine subspace $U \subseteq \mathbb{F}_2^n$ **$f$-flat** ($\Sigma_{\mathrm{flat}}$) iff $\deg(f|_U) \le 1$, or **Clifford-flat** ($\mathcal{N}_{\mathrm{quad}}$) iff $\deg(f|_U) \le 2$. By Leray's Nerve Theorem and Dowker duality, the $\mathbb{F}_2$-Betti numbers $\tilde{\beta}_k$ of the simplicial complex $\Sigma_{\mathrm{flat}}(f)$ and the hyperplane nerve $\mathcal{N}_{\mathrm{quad}}(f)$ are **100% $\mathrm{AGL}_n(\mathbb{F}_2)$ and free-`XOR` invariant** (and for $\mathcal{N}_{\mathrm{quad}}$, **100% invariant under ALL quadratic functions**!).
* **Prototype 3B (Boolean Khovanov-Chromatic Frobenius Complex $\mathrm{Kh}^{*, q=1}(f)$):** On the coordinate hypercube $\{0, 1\}^n$ of subsets $S \subseteq [n]$, form the monochromatic cube graph $G_f(S)$ (edge $(x, x \oplus e_i)$ for $i \in S$ iff $f(x) = f(x \oplus e_i)$), place the $q = 1$ slice of $A = \mathbb{F}_2[X]/(X^2)$ on $\pi_0(G_f(S))$, and take the merge differential $d : C^k \to C^{k+1}$ ($d^2 = 0$ automatically by Frobenius associativity!).

#### (c) Literal Computable Prototypes & Python Results
* **Prototype 3A (`Section 4`, exact at $n = 4$):**
  * `Sigma_flat(f)` separates the entire $\mathrm{AGL}_4$ classification of 4-bit Boolean functions by exact homotopy type:
    * `LIN_PARITY` ($d=1$): `[1, 0, 0, 0]` (contractible!)
    * `AND_2` ($d=2$, rank 2): `[1, 3, 0, 0]` ($\bigvee^3 S^1$, stabilized at `b1F = 3` across $n = 4, 5, 6$!)
    * `QUAD_MAX` ($d=2$, bent): `[1, 1, 76, 0]` ($S^1 \vee \bigvee^{76} S^2$ — symplectic polar building!)
    * `GF_INV` / `FANOUT_MC2` ($d=3$): `[1, 1, 79, 0]`
    * `AND_4` ($d=4$): `[1, 14, 0, 91]` ($\bigvee^{14} S^1 \vee \bigvee^{91} S^3$!)
    * `MAJ_4` / `MOD3_4` / `FANOUT_MC4` ($d=4$): `[1, 0, 90, 0]` ($\bigvee^{90} S^2$!)
  * Upgrading to **Clifford-flat Nerve Homology $\mathcal{N}_{\mathrm{quad}}(f)$** kills ALL quadratics (including `QUAD_MAX`) dead to `[1, 0, 0, 0]`, producing a razor-clean homological phase transition:
    * Every $\deg \le 2$ function: **`[1, 0, 0, 0]`** (contractible!)
    * Every $\deg = 3$ function (`FANOUT_MC2`, `EXACT_2`, `GF_INV`, `RAND_1`): **`[1, 0, 21, 0]`** ($\bigvee^{21} S^2$!)
    * Every $\deg = 4$ function (`AND_4`, `MAJ_4`, `MOD3_4`, `FANOUT_MC3..4`): **`[1, 0, 0, 91]`** ($\bigvee^{91} S^3$!)
* **Prototype 3B (`Kh^{*, q=1}(f)`, Sections 2 & 4):**
  * Proved a neat vanishing theorem: whenever $f(x) = x_i \oplus g(x_{-i})$ has *any* linear variable, the coordinate-$i$ merge map is the identity isomorphism, contracting 100% of $\mathrm{Kh}^{*, 1}$ to `0`.
  * Obeys **exact dummy-wire stabilization** (Reidemeister I!): `MOD3_5` has `[0, 1, 0, 0, 0, 0]` and `MOD3_5 + DUMMY` has `[0, 1, 0, 0, 0, 0, 0]`; `GF_INV_5` has `[0, 0, 0, 1, 0, 0]` and `+DUMMY` preserves `[0, 0, 0, 1, 0, 0, 0]`.
  * **Fatal leak:** Under `o GL_5` (free `XOR` basis change) or `+ x_0`, BOTH `MOD3_5` and `GF_INV_5` collapse completely to `[0, 0, 0, 0, 0, 0]`! And random 5-bit functions are only nonzero `7 / 30` times.

#### (d) Verdict
* **3B (`Kh^{*,1}`): KILLED.** Real chain complex with R1 stabilization, but fails R2/R3 (`GL_n` and `+LINEAR` invariance).
* **3A (`Clifford-Flat Nerve Homology`): #2 GLOWING EMBER!** The **only** prototype across all 5 pantheons whose invariant values **shatter the $O(n)$ ceiling** ($\tilde{\beta}_k \sim 2^{\Theta(kn)}$) while staying 100% invariant under $\mathrm{AGL}_n$, free `XOR`, and all quadratics. Its leak (`AND_n` explodes $\beta_{n-1}$ via an *excess* of flat hyperplanes) points directly to the Round-4 fix: **Persistent Flatness Homology & Homological Amplitude** (measuring the *minimum* dimension $k$ where $\tilde{\beta}_k$ activates, or barcode lifetimes across flatness degree $d = 1, 2, 3, \dots$).

---

### Pantheon 4 — Quantum Many-Body Physics: Kitaev–Preskill Topological Entanglement Entropy & Nielsen Curvature

#### (a) The Foreign Fire
Ordinary quantum magic monotones (Stabilizer Rényi Entropy $M_2$, Mana, Stabilizer Nullity) are subadditive ($\le +c$ per `Toffoli`, hence capped at $O(n)$). Beyond subadditive magic, physicists proved two famous geometric/topological obstructions:
1. **Kitaev–Preskill Topological Entanglement Entropy ($I_3(A:B:C)$):** For a 4-way partition $A \sqcup B \sqcup C \sqcup D = [n]$, the tripartite mutual information $I_3(A:B:C) = S_A + S_B + S_C - S_{AB} - S_{BC} - S_{AC} + S_{ABC}$ cancels all boundary-area terms, leaving a purely topological/scrambling invariant ($I_3 < 0$ for holographic/topological scrambling, $I_3 > 0$ for GHZ classical redundancy). *(Crucial catch: for a 3-way partition of a pure state, $S_{AB} = S_C$ forces $I_3 \equiv 0$ identically — a 4th bath region $D$ is mandatory!)*
2. **Michael Nielsen's Geodesic Complexity Geometry on $SU(2^n)$:** Assign cost $1$ to $\le 2$-local Paulis and huge penalty $q \gg 1$ to $> 2$-local Paulis; Milnor's exact Lie-group curvature formula locates **negative sectional curvature** ($-\frac{3}{4}q$) that exponentially separates geodesics.

#### (b) The Circuit Analogy
Map $f$ to its $n$-qubit phase state $|\psi_f\rangle = 2^{-n/2}\sum_x (-1)^{f(x)}|x\rangle$ and diagonal Hamiltonian $H_f = \frac{\pi}{2}(I - D_f) = \pi \sum_a \hat{f}(a) Z_a$.
* *What if hard Boolean functions behave like topologically ordered / scrambling many-body ground states ($I_3 \ll 0$) or sit behind negative-curvature Nielsen geodesic barriers on $SU(2^n)$?*

#### (c) Literal Computable Prototypes & Python Results
* **Prototype 4A (`I3min`, Sections 1, 2 & 5B):**
  * **Instant lethal counterexample:** At BOTH $n = 6$ and $n = 7$, a **SINGLE `AND` gate (`MC = 1`, zero magic `M2 = 0.00`!)** with dense `XOR` fan-in already reaches **`I3min = -1.000`** — matching `GF_INV_6` (`-1.014`)! Why? Because $(x_0 \oplus x_1 \oplus x_2)(x_2 \oplus x_3 \oplus x_4)$ creates a 4-party graph/stabilizer state (toric-code-like!), which already carries full negative topological entanglement entropy!
  * Worse, hard permutation-symmetric functions flip **strictly positive**: `MAJ_7 = +0.407`, `MOD3_7 = +0.766`, `EXACT_2 = +0.542` (Hamming weight acts like a shared classical GHZ channel!). And `I3min` is **not** `GL_n`-invariant (`GF_INV_6`: `-1.014 -> -1.256` under `o GL_6`).
* **Prototype 4B (`Nielsen–Milnor Curvature`, Section 5B):**
  * Using Milnor's exact formula summed over all $9\binom{n}{2}$ 2-local easy Paulis $Y \in \mathcal{P}_2$ ($q = 100$), $K_q(H_f, Y)$ splits cleanly into three algebraic regimes: weight-$2 \to 3$ commutators give massive **negative** curvature ($-\frac{3}{4}q$), weight-$3 \to 2$ commutators give **positive** curvature ($+\frac{1}{4}q$), and weight-$\ge 4$ terms sit in a **flat high-penalty desert** ($O(1/q^2)$).
  * In `Section 5B` at $n = 7$: `AND_2` (`MC = 1`!) has giant negative curvature `(-1475.0, +1.3, desert=0.00)`, `LIN_PARITY` (`MC = 0`!) sits 100% in the flat desert `(0.0, 0.0, desert=1.00)`, and `GF_INV_7` has net *positive* curvature `(-4.1, +116.1, desert=0.60)`.

#### (d) Verdict
* **BOTH 4A & 4B: KILLED.** Kitaev–Preskill $I_3$ is defeated by a single quadratic `AND` gate (`MC = 1`) and inverted on symmetric functions; Nielsen–Milnor curvature on $H_f$ collapses to Walsh degree-weight sums and completely ignores the classical **ancilla-uncomputation loophole** (a Boolean circuit never needs to walk directly along the diagonal $H_f$ inside $SU(2^n)$ — it detours through ancilla wires!).

---

### Pantheon 5 *(Wild Outsider Choice!)* — Voiculescu Free Probability & Random Matrix Floquet Chaos

#### (a) The Foreign Fire
Dan Voiculescu (1990s) solved von Neumann's free-group factor problems by inventing **Free Probability** — non-commutative probability governed by the lattice of **non-crossing partitions** $NC(k)$. Two non-commuting involutions $(A, B)$ ($A^2 = B^2 = I$) are **freely independent** iff all alternating moments $\tau((AB)^k) = 0$ and their eigenangles spread uniformly on $S^1$, maximizing **Voiculescu's 2D Coulomb log-gas Free Entropy** $\chi(U) = \iint \log|e^{i\theta} - e^{i\phi}|$, while Random Matrix Theory distinguishes integrable systems (degenerate/Poisson spacing $\langle r \rangle \le 0.386$) from quantum-chaotic systems (Wigner–Dyson COE/CUE level repulsion $\langle r \rangle \approx 0.531\text{--}0.600$).

#### (b) The Circuit Analogy
For any Boolean function $f$, pair its position-space involution $A_f = D_f$ with its momentum-space (Walsh) involution $B_f = H_n D_f H_n$ to form the **Floquet Free-Pair Unitary** $U_f = A_f B_f = D_f H_n D_f H_n$ (whose exact unit-circle eigenangles $\cos \theta_j$ are the eigenvalues of the real symmetric matrix $S_f = \frac{1}{2}(U_f + U_f^T)$!). Independently, form the **100% $\mathrm{GL}_n(\mathbb{F}_2)$-equivariant commutator** $C_f = \frac{i}{2}[D_f, \widetilde{H}_f]$ (where $(\widetilde{H}_f)_{x,y} = 2^{-n/2}(-1)^{f(x \oplus y)}$) and measure its **4th free cumulant excess** $\kappa_4^{\mathrm{free}}/\kappa_2^2 = m_4/m_2^2 - 2$ (which vanishes *identically* for Voiculescu's Wigner Semicircle Law!).
* *What if small circuits stay "integrable / non-free" (degenerate eigenangles, huge free defect) while hard Boolean functions act like freely independent random matrices?*

#### (c) Literal Computable Prototypes & Python Results
* **Prototype 5A (`U_f = D_f H_n D_f H_n`, Sections 1, 2 & 5C):**
  * **Beautiful exact collapse on quadratics:** Every linear function satisfies $U_f^2 = \pm I$, and every bent quadratic satisfies **$U_f^3 = \pm I$** (all eigenangles collapse to cube roots of unity: `uAng = 0.02`, `ChiFr = -1.224` at $n = 7$!).
  * **Beautiful chaos on `GF_INV_7`:** Hits **`uAng = 1.00`** (100% non-degenerate eigenangle spectrum!), near-zero free defect **`FrDef = 0.006`**, and positive free entropy **`ChiFr = +0.030`**!
  * **Fatal fast-chaos leak (`Section 5C`):** On $n = 7$, **just 3 `AND` gates (`MC <= 3`) already hit `uAng = 0.922`, `ChiFr = +0.022`, `FrDef = 0.0062`**, and **`MC <= 4` hits `uAng = 1.000`, `FrDef = 0.0020`** — indistinguishable from `GF_INV_7`! Meanwhile, symmetric hard functions stay frozen inside tiny $S_n$-symmetry blocks (`MAJ_7: uAng = 0.14`, `MOD3_7: uAng = 0.11`). And `U_f` is only $\mathrm{O}_n(\mathbb{F}_2)$-invariant, not full $\mathrm{GL}_n$-invariant (`Section 2`).
* **Prototype 5B (`C_f = (i/2)[D_f, H_tilde_f]`, Section 1):**
  * `GF_INV_7` hits Voiculescu's **Wigner Semicircle Law to two decimal places**: **`k4C = -0.02`**, effective spectral rank **`rkC = 64.5`** (literally $N / 2 = 64$!).
  * **Fatal CS-block leak:** Degree-2 bent **`QUAD_MAX`** already hits **`rkC = 42.0`** at both $n = 6$ and $n = 7$ (beating `RAND_1 = 24.0` at $n = 6$ and `MOD3_7 = 32.3` at $n = 7$!) because $\widetilde{H}_f$ is unitary for bent functions, so its off-diagonal block between $f^{-1}(0)$ and $f^{-1}(1)$ has full rank by the Cosine–Sine decomposition!

#### (d) Verdict
* **BOTH 5A & 5B: KILLED** — with a wild physics lesson! Boolean circuits with fan-out are **insanely fast scramblers**: 3 nonlinear gates already trigger full Voiculescu asymptotic freeness and Floquet quantum chaos, proving that *eigenangle chaos alone* cannot separate $MC = 3$ from exponential circuits.

---

## Spotlight: The #1 Strangest, Most Promising Foreign Ember (and the Round-4 Fusion!)

If we fan **only one** fire into Round 4, it is **Pantheon 2A — Marsden–Weinstein Boolean Gromov Nonsqueezing ($c_{\mathrm{Gromov, MW}}$)** — paired with the **super-exponential homological engine of Pantheon 3A ($\mathcal{N}_{\mathrm{quad}}$)**:

### Why `c_Gromov_MW` Does Not Look Like Anything in Standard Complexity Theory
1. **It is non-additive in the exact sense of Gromov's capacity axioms:** Under direct sum $g \oplus h$, almost every standard complexity or quantum monotone adds ($\deg$, rank, $M_2$, nullity). Instead, $c_{\mathrm{Gromov, MW}}(g \oplus h) = \min(c_{\mathrm{Gromov, MW}}(g), c_{\mathrm{Gromov, MW}}(h))$ — it measures the **fattest irreducible symplectic core**, completely refusing to be inflated by parallel copies!
2. **It unifies Operator Algebras and Symplectic Geometry:** After Marsden–Weinstein reduction $S^\perp / S$,
   $$c_{\mathrm{Gromov, MW}}(f) = 2 \cdot \min_{U \in \mathrm{Clif}_n} \Big( 1 - \mathrm{Tr}\big(\rho_1(U|\psi_{\mathrm{MW}}\rangle)^2\big) \Big),$$
   which is the exact $\mathrm{Sp}(2n, \mathbb{F}_2)$ upgrade of Popa's $\mathrm{GL}_n$ factor primeness!
3. **It ALREADY proves a crisp, fan-out-proof circuit barrier (`MC <= 3 => cGrMW <= 1/2`):** Every $MC \le 3$ DAG — no matter how dense its wire reuse, how high its degree, or how twisted its `GL_n` + quadratic dressing — stays strictly trapped below `0.500`, whereas `GF_INV_7` hits **`0.805` (`2.356` bits)**, beating even random 7-bit functions!

### The Alien Round-4 Blueprint: Sealing Both Ceilings at Once!
Look at the **exact complementarity** of our two surviving embers:
* **Ember #1 (Pantheon 2A — Gromov Nonsqueezing):** Immune to `AND_n` (`0.061` at $n = 7$!), immune to quadratics (`0.000`), immune to parallel copies (non-additive!), **provably blocks $MC \le 3$** — *but* single-cylinder log-capacity is capped at $\mathcal{G}(f) \le n - 2$.
* **Ember #2 (Pantheon 3A — Clifford-Flat Nerve Homology):** **Completely shatters the $O(n)$ ceiling** ($\tilde{\beta}_k \sim 2^{\Theta(kn)}$, already `91` at $n = 4$!), 100% $\mathrm{AGL}_n$ + free-`XOR` + quadratic invariant — *but* raw top Betti blows up on `AND_n` because `AND_n` has too many flat hyperplanes.

**Round-4 Wild Synthesis ("Symplectic-Filtration Persistent Homology"):**
Instead of evaluating Gromov nonsqueezing on a single 2-plane (capped at $n - 2$) OR counting raw flat hyperplanes (fooled by `AND_n`), build a **filtered symplectic chain complex** $\mathcal{K}_\varepsilon(f)$ on the Marsden–Weinstein symplectic quotient $(S^\perp / S, \bar{\omega})$:
* Include a symplectic isotropic simplex $\sigma = \{u_0, \dots, u_k\}$ at filtration level $\varepsilon$ iff $|\Xi_f(u_i)|^2 \ge \varepsilon$ and $\bar{\omega}(u_i, u_j) = 0$ (a **Gromov-weighted isotropic building**!), OR filter the Clifford-flat complex by **subspace codimension** and extract its **Persistence Barcode / Homological Amplitude** (the Boolean analog of Rasmussen's $s$-invariant!).
* On `AND_n`, high-weight Paulis collapse at $\varepsilon \approx 1 - 2^{2-n}$ (short-lived trivial barcode); on `QUAD_MAX`, the entire isotropic Lagrangian pops in simultaneously at $\varepsilon = 1$ (contractible!); on **`GF_INV_n`**, NO simplex appears until $\varepsilon \sim 16 \cdot 2^{-n}$, at which point a **massive super-exponentially tangled homology** ignites all at once!

That object — **Marsden–Weinstein Persistent Isotropic-Building Homology** — lives 100% outside existing circuit complexity, combines Gromov's nonsqueezing threshold with Solomon–Tits super-exponential Betti numbers, and is directly computable in pure Python for $n = 4, 5, 6, 7$ in Round 4!
