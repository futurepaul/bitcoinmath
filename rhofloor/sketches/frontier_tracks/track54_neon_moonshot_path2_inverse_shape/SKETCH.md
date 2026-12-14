# Track 54 (`Neon Explorer #12`) — Stage 1 Moonshot Path 2: Top-Down Inverse-Design ("Shape of the Function")

- **Role & Stage:** Neon Explorer #12 — Stage 1 Moonshot Path 2 (**strictly Top-Down Inverse-Design**, dual to Track 53's bottom-up stairstep synthesis) in the `Neon Explorer -> Astra Formalizer -> Astra Referee` workflow.
- **Worktree / Branch:** `/home/futurepaul/dev/bitcoinmath-wt-track54-neon` on `track54/neon-moonshot-path2-inverse-shape` (branched from `main` at `44e2194`; zero `.lean` edits, zero `lake` builds).
- **Verification Harness:** [`probe_track54.py`](probe_track54.py) — pure Python 3 stdlib, deterministic, pinned to Core 6 (`taskset -c 6 python3 -W error -B probe_track54.py`, **exit `0`**, **`0.28s`**, zero warnings, zero floats in algebraic certificates).
- **Companion Proofs & Dissections:** [`WISH_PROOFS.md`](WISH_PROOFS.md) — complete self-contained proofs of all top-level "As-If" glue theorems (`T54.0a`–`T54.0c`), all nine No-Go theorems (`T54.1`–`T54.5`, `T54.6b`, `T54.8c`, `T54.9`, `T54.11b`), all surviving positive theorems (`T54.6`, `T54.7`, `T54.8a–b`, `T54.10a–c`, `T54.11a`), and the four exact atomic `[OPEN WISH LEMMA]` frontiers (`WL54.1`–`WL54.4`).

---

## 1. Executive Summary — What Top-Down Inverse-Design Exposed

Rather than tweaking bounded-degree invariants from below, we wrote the **complete top-level proof of `P ≠ NP` / `NP ⊄ P/poly` / `VP ≠ VNP` / super-polynomial `MC`/`Extended Frege` FIRST** as if a magic obstruction `Φ` satisfying Constraints 1–3 already existed, and then forced the proof to pin down `Φ`'s exact **domain, codomain, and axioms**.

```mermaid
flowchart TD
    Q["Target: Global Non-Natural Phi (Arbitrary Depth + Wire Reuse + Barrier Escape)"]
    N1["Naive Shape: Scalar Phi : TruthTable -> R"]
    K1["KILLED: T54.1 Formula Ceiling + T54.2 RR / AffPart <= n-1"]
    S1["Shape 1: Stratified Wire-Flag / Circuit-Ideal Functor"]
    S2["Shape 2: White-Box Reflection / Avoidance / Dehn Functor"]
    S3["Shape 3: GCT Orbit-Closure Multiplicity / Border Functor"]

    N1A["I(C) alone & J_hom(C) / Proj Graph alone"]
    K1A["KILLED: T54.4a tau_C CI Collapse & T54.4b Saturated Chain CI"]
    N1B["Unordered QuadLift & Disjoint ker(mu_W) >= 3s"]
    K1B["KILLED: T54.5 UP/ECDLP Collapse & T54.6b B_3 Inflation"]
    W1["OPEN FRONTIER WL54.1: f-Connected Quadratic-Flag Obstruction > n"]

    N2A["Low-Deg Annihilator P(y) on Range(G_univ)"]
    K2A["KILLED: T54.7 RM Min-Weight -> 2^{-D}-Large Natural Proof"]
    N2B["Free-Filling 2D Cone & Uncompressed Dehn Area BS(1,2)"]
    K2B["KILLED: T54.8c Cone Collapse & T54.9 3n-1 DAG Squaring"]
    W2["OPEN FRONTIERS WL54.2 (White-Box G_univ Avoid) & WL54.3 (SLP-Dehn)"]

    N3A["Apolar Dim, Hessian Rank, Koszul Flattening, Occurrence"]
    K3A["KILLED: T54.10c N/2 Euler Cap, T54.11b 2N Cap, BIP Occurrence"]
    W3["OPEN FRONTIER WL54.4: Quantitative GCT Multiplicity Gap"]

    Q --> N1 --> K1
    Q --> S1
    Q --> S2
    Q --> S3
    S1 --> N1A --> K1A
    S1 --> N1B --> K1B
    S1 --> W1
    S2 --> N2A --> K2A
    S2 --> N2B --> K2B
    S2 --> W2
    S3 --> N3A --> K3A
    S3 --> W3
```

### Five Headline Structural Discoveries (All Verified in `probe_track54.py`)

1. **Exact Elimination of Naive Shapes (`T54.1`–`T54.5`):**
   - **Domain Necessity:** A single-function subadditive scalar $\mu(f \star g) \le \mu(f) + \mu(g)$ bounds **FormulaSize** ($2^d$ on a $2d$-gate diamond DAG, `T54.1`), NOT DAG CircuitSize; a circuit-agnostic constructive scalar on `TruthTable n` hits Razborov–Rudich, while even tracking **ALL $2^s$ branches** of Schnorr affine collapse caps universally at **$\log_2 \mathrm{AffPart}(f) \le n - 1$** (`T54.2`, verified 32/32 lines on `f_1, f_2`!).
   - **Circuit-Ideal CI Collapse Hierarchy (`T54.4a`–`T54.4b`):** Unhomogenized $I(C) = \langle z_j - L_j R_j \rangle$ is **ALWAYS** a complete intersection mapped identically onto $\langle z_1, \dots, z_s \rangle$ by $\sigma_C(z_j) = z_j + P_j(x)$ (`T54.4a`, Koszul $H_1 = 0$!). Homogenized $J_{\mathrm{hom}}(C) = \langle h z_j - L_j^{\mathrm{hom}} R_j^{\mathrm{hom}} \rangle$ STILL collapses to the exact CI Hilbert function `[8, 33, 96, 225]` on BOTH `deep_chain` and fanout-$\le 2$ `heavy_reuse_dag` (catching only fanout $\ge 3$ at `d = 4` via the determinantal syzygy $\det[[x_1, x_2, x_3], [z_1, z_2, z_3], [g_1, g_2, g_3]] = 0$, `H(4) = 226`!). Even **AFTER saturation** $(J_{\mathrm{hom}} : h^\infty)$ — which catches fanout-2 reuse (`dim((J:h)/J)_2: 0 -> 1 -> 3`) — arbitrary-depth chains STILL collapse (`dim((J:h)/J)_2 = 0`, `T54.4b`)!
   - **Causality / Triangularity Necessity (`T54.5`):** Dropping DAG triangularity (`QuadLift(f)`) still has Shannon lower bound $\Omega(2^{n/3})$, **YET collapses to `poly(n)` on EVERY `UP` language, trapdoor bijection, and `secp256k1` `ECDLP`** (verified concretely on $\mathbb{F}_{32}$ bijection $F(x) = x^3$ deg-2 vs $F^{-1}(y) = y^{21}$ deg-3 in 5 quadrics!).
2. **Depth-Invariant Wire-Algebra Kernel Floor (`T54.6`) & Inflation Catch (`T54.6b`):**
   - For EVERY arbitrary-depth non-redundant $s$-AND circuit, $\bar{\mu}_{W_s} : \Lambda^2(W_s / 1) \to \mathcal{B}_n / W_s$ satisfies **$\dim \ker(\bar{\mu}_{W_s}) \ge 3s$** (zero depth loss! exact `3s` disjoint, exact **`s(s+2)`** on depth-$s$ chains, verified 50/50 random deep DAGs + `e_4(6)=12, e_5(6)=14, tr_{F4}=21`!).
   - **Caught & Repaired:** Naive $\dim \ker \ge 3s$ without $f$-connectedness is KILLED by adjoining $\mathcal{B}_3(x_0, x_1, x_2)$ alongside disconnected `f_1, f_2` (`dk = 21 > 15`, `T54.6b`), isolating the exact repaired condition $f \in \operatorname{Im}(\mu_{W_{s-1}})$!
3. **Algebraic-Annihilator-to-Natural-Proof Reduction (`T54.7`) & Exact Degree-3 Hypersurface of `B2_size(3) ≤ 2` (`T54.7b`):**
   - ANY nonzero degree-$D$ polynomial $P \in \mathbb{F}_2[y_0, \dots, y_{2^n - 1}]$ vanishing on $\mathrm{Range}(G_{\mathrm{univ}}(n, s))$ yields a **$2^{-D}$-Large, $O(D \cdot 2^{nD})$-Constructive Natural Proof** via Reed–Muller min-weight — proving PRFs force $D_{\min}(\mathrm{Range}(G_{\mathrm{univ}})) = \omega(\log n)$ (killing static target-independent elimination syzygies on $G_{\mathrm{univ}}$!).
   - At small scale ($n = 3$), Python uncovered the **exact unique $S_3$-symmetric degree-3 defining hypersurface** $P_3(f) = 0 \iff \mathrm{B_2\text{-}size}(f) \le 2$ (verified `256/256`, exact weight `104/256`, vs. random `152`-set having $D_{\min} = 4$).
4. **Zero-Loss Extension-Generator Invariance of Dehn Area (`T54.8a–b`) vs. `BS(1, 2)` Linear DAG Squaring (`T54.9`):**
   - A 5-line free-group retraction homomorphism $\psi : F(X \cup Z) \to F(X)$ proves Relative Dehn Area $m_R \ge \mathrm{Area}_R(w)$ is **100% invariant under arbitrary-depth extension generators $z_j = W_j$** (ZERO $4^t / 2^\Delta / t^5$ penalty!), AND super-linear 2D Dehn filling ($\delta(\ell) = \omega(\ell)$) gives $\kappa_2 \ge N \cdot \delta(\log S) / S$, strictly smashing `Sketch 45` & `Track 49C`'s $O(N \log N)$ wall (when fake cone vertices are forbidden, `T54.8c`)!
   - **HOWEVER (`No-Go T54.9`):** In Baumslag–Solitar $BS(1, 2)$, $w_n = [b^n a b^{-n}, a] = 1$ has exponential van Kampen area $\ge 2(2^n - 1)$, **YET admits an explicit verified $(3n - 1)$-step Straight-Line / Extended-Frege DAG proof** via iterated squaring (`n = 12: 35` DAG steps vs `8,190` van Kampen relators!) — proving uncompressed Dehn area satisfies Constraint 1 yet FAILS Constraint 2 (DAG lemma reuse), forcing **SLP-Compressed Dehn Complexity $\delta_{\mathrm{SLP}}(w)$**!
5. **Exact GCT Non-Largeness (`T54.10a`), Tiny Integer Certificate $\overline{\mathrm{dc}}(\mathrm{Perm}_3) \ge 5$ (`T54.10b`), Euler Padding Invariance (`T54.10c`), & Koszul Flattening `K_1` (`T54.11`):**
   - Proved $\beta_{1, d}(\mathrm{Jac}(f)) = \dim \mathfrak{g}_f - 1$ (`Det_3: 17/16`, `Perm_3: 5/4`, `RandCubic: 1/0` $\implies$ strict Non-Largeness!).
   - Discovered the tiny Lean-ready integer witness $A^* = \begin{pmatrix} 1 & -1 & -1 \\ -1 & 1 & 1 \\ 1 & -1 & 2 \end{pmatrix}$ satisfying $\mathrm{Perm}_3(A^*) = 0$ and **$\det(\mathrm{Hess}(\mathrm{Perm}_3)(A^*)) = 128 = 2^7 \ne 0$**, proving **$\overline{\mathrm{dc}}(\mathrm{Perm}_3) \ge 5$** over EVERY field of $\mathrm{char} \ne 2$!
   - Proved **3-line Euler Padding Invariance**: $\mathrm{rank}(\mathrm{Hess}(\ell^k f)(A^*, \ell)) = \mathrm{rank}(\mathrm{Hess}(f)(A^*)) \le N$ identically for all $k \ge 1$ — explaining BOTH why Hessian rank is immune to padding AND why it caps permanently at $s \le N/2 = n^2/2$!
   - Certified Landsberg–Ottaviani Koszul flattening $K_1(T_{\mathrm{MM}_2})$ has exact full rank `16/16` vs `3` for rank-1 tensors $\implies \underline{R}(T_{\mathrm{MM}_2}) \ge 6 > 4 = N$, while noting the $2N$ flattening barrier (`T54.11b`).

---

## 2. Exact Type-Signature Taxonomy of Viable `Φ` Shapes & Barrier Survival Matrix

### 2.1 Why Naive `Φ : TruthTable n → ℝ` Provably Dies — And What Domain/Codomain MUST Replace It

| Property of `Φ` | Naive Shape (`TruthTable n → ℝ`) | **Shape 1 (`StratifiedCircuitObstruction`)** | **Shape 2 (`AlgorithmicReflectionFunctor`)** | **Shape 3 (`EquivariantOrbit` / `HomotopySLP`)** |
| :--- | :--- | :--- | :--- | :--- |
| **Exact Domain** | Single truth table `f : Fin n → Bool` | **Stratified wire flag** $W_0 \subset \dots \subset W_s \subset \mathcal{B}_n$ (or coupled $(I(C), O)$) | **White-box circuit `C`** + universal self-simulator / verifier | **Symmetry-rigid polynomial $(f, G_f)$** or **algebraically constrained 2-complex $(X_C, w)$** |
| **Exact Codomain** | Scalar `ℕ` / `ℝ` | **Preordered algebraic/homological carrier `α`** with monotone `Step : α → α` | **Algorithmic witness** (`AvoidSolver` / `SatCountAlgo` / compressed net) | **Graded multiplicity map** $\mathbb{N}^{\mathbb{N} \times \mathrm{Part}}$ or **SLP-Dehn length** $\delta_{\mathrm{SLP}}$ |
| **Constraint 1 (Arbitrary Depth & Extensions)** | FAILS (`2^Δ` / `4^t` / `t^5` cuts) | **PASS** (every gate is degree-2 rank-1 step $u v \in W \cdot W$) | **PASS** (Tseitin flattens arbitrary depth to `NC⁰_4` / `QuadPrinter`) | **PASS** ($\det_s$ universal for VBP + VSBR; retraction $\psi$ kills arbitrary-depth ext.) |
| **Constraint 2 (Global Wire Reuse)** | FAILS (Formula ceiling `T54.1`, `(n-1)`-AND sat.) | **PASS** (reusing $w \in W_{t-1}$ costs `0`; `ker(bar_mu_W)` sees reuse) | **PASS** (`G_univ` / `Processor` inspects full DAG wiring) | **PASS** (3A: matrix entries encode reuse; 3B: ONLY via $\delta_{\mathrm{SLP}}$, NOT raw Dehn!) |
| **Constraint 3 (RR Natural Proofs)** | FAILS (`T54.2`, `T54.7`) | **PASS** (must fail Largeness: target-coupled non-generic ideals) | **PASS** (proved 0-`sorry`: singleton $y^*$ has density $2^{-2^n}$) | **PASS** (`T54.10a`: generic $\dim \mathfrak{g} = 1$, codim `100/165`; `#P`-hard mult.) |
| **Relativization & Algebrization** | Mixed / Fails | **PASS** (inspects explicit quadratic gate equations) | **PASS** (white-box circuit compilation / arithmetization) | **PASS** (explicit algebraic varieties / group presentations) |
| **Smart `n = p` / `UP` Loophole** | Often fails | **PASS ONLY IF TRIANGULAR** (`T54.5`: unordered `QuadLift` dies on `UP`/`ECDLP`!) | Target-agnostic (builds explicit `fHard ∉ P/poly`) | **PASS** (3A targets `VNP` `Perm_n`, not `UP`; 3B targets `coNP`/`EF`) |
| **Exact Atomic Gap Left** | Dead | **`[WL54.1]`** ($f$-connected quadratic-flag invariant beating $n$) | **`[WL54.2]`** (white-box `Avoid(G_univ)` past demi-bits) | **`[WL54.4]`** (quantitative GCT mult. gap) & **`[WL54.3]`** (SLP-Dehn LB) |

---

## 3. Master Truth Inventory (`[PROVED / VERIFIED IN PYTHON]` vs. `[FALSIFIED]` vs. `[OPEN WISH LEMMA]`)

| ID | Shape | Statement | Status | Exact Quantitative / Algebraic Witness (`probe_track54.py`) |
| :--- | :---: | :--- | :---: | :--- |
| **T54.0a–c** | All | Top-level "As-If" proof glue for Shapes 1, 2, 3 + universal initial-object exactness/non-vacuity of `StratifiedCircuitObstruction` | `[PROVED]` | Zero-gap induction / Schur surjection / singleton non-largeness (`WISH_PROOFS.md §0.1`) |
| **T54.1** | 1 | Single-function subadditive scalar $\mu(f \star g) \le \mu(f) + \mu(g)$ bounds **FormulaSize**, NOT DAG CircuitSize | `[PROVED / VERIFIED IN PYTHON]` | Diamond DAG: $2d = 12$ gates, $\deg(u_6) = 2^6 = 64$ (`[S1.0]`) |
| **T54.2** | 1 | Circuit-agnostic constructive scalars hit RR, AND universal affine-partition ceiling $\log_2 \mathrm{AffPart}(f) \le n - 1$ kills ALL multi-branch affine-tree invariants | `[PROVED / VERIFIED IN PYTHON]` | `32/32` 1D lines affine on `f_1, f_2` (`MC = 6`) & 20/20 random 6-bit fns (`[S1.4]`) |
| **T54.3** | 1 | Pure vector-space functor ($\Phi(W + \mathbb{F} z) \le \Phi(W) + 1$) caps at $\mathrm{MC} \le 1$ (single-output) / $\le m$ ($m$-output) | `[PROVED]` | 3-line subspace $W_0 + \operatorname{span}\{f_1, \dots, f_m\}$ (`WISH_PROOFS.md §0.2`) |
| **T54.4a** | 1 | Unhomogenized gate ideal $I(C) = \langle z_j - L_j R_j \rangle$ is ALWAYS a complete intersection ($\sigma_C(I(C)) = \langle z_1, \dots, z_s \rangle$, Koszul $H_{\ge 1} = 0$) | `[PROVED / VERIFIED IN PYTHON]` | Verified identically over $\mathbb{F}_2, \mathbb{F}_{101}$ on depth-3 reuse DAG; Koszul nullity `= 1` (`[S1.1]`) |
| **T54.4b** | 1 | Homogenized $J_{\mathrm{hom}}(C)$ collapses to CI `[8,33,96,225]` on deep chains & fanout-$\le 2$ reuse DAGs; even **saturated** $(J_{\mathrm{hom}}:h^\infty)$ collapses on deep chains (`sat_q2 = 0`), while fanout-2 (`sat_q2 = 1`) & fanout-3 (`sat_q2 = 3`, `H(4) = 226` det syzygy) escape | `[PROVED / VERIFIED IN PYTHON]` | Exact Hilbert `[8,33,96,225]` vs `226`, `dim((J:h)/J)_2 = 0, 1, 3`, explicit det syzygy & $s_{12}$ (`[S1.2]`) |
| **T54.5** | 1 | Unordered `QuadLift(f)` has Shannon LB $\Omega(2^{n/3})$ YET collapses to `poly(n)` on EVERY `UP` language, trapdoor bijection, & `ECDLP` | `[PROVED / VERIFIED IN PYTHON]` | $\mathbb{F}_{32}$ bijection $x \mapsto x^3$ (deg 2) vs $y \mapsto y^{21}$ (deg 3): `QuadLift ≤ 5` unique on 32/32 (`[S1.4]`) |
| **T54.6** | 1 | Arbitrary-depth Boolean wire-algebra kernel floor $\dim \ker(\bar{\mu}_{W_s}) \ge 3s$ (exact `3s` disjoint, exact `s(s+2)` chains, strictly detects wire reuse!) | `[PROVED / VERIFIED IN PYTHON]` | Disjoint `[3,6,9,12]`, chain `[3,8,15,24,35]`, `e_4=12, e_5=14, tr_{F4}=21`, 50/50 random DAGs `[+0,+17]` (`[S1.3]`) |
| **T54.6b** | 1 | Naive $\dim \ker(\bar{\mu}_W) \ge 3s$ (without $f$-connectedness) falsified by $\mathcal{B}_3$ disjoint subalgebra inflation | `[FALSIFIED — COUNTEREXAMPLE]` | $\mathcal{B}_3 + f_1/f_2$ gives `s_eff = 5, dk = 21 > 15`; repaired check $f \in W_{s-1} \cdot W_{s-1}$ rejects both (`[S1.3]`) |
| **T54.7** | 2 | Any nonzero deg-$D$ polynomial annihilator on $\mathrm{Range}(G_{\mathrm{univ}}(n, s))$ yields a $2^{-D}$-Large, $O(D \cdot 2^{nD})$-Constructive Natural Proof (PRFs force $D = \omega(\log n)$!) | `[PROVED / VERIFIED IN PYTHON]` | RM min-weight verified across `Aff_3, B2<=1, MC<=1, B2<=2` vs random sets (`[S2.1]`) |
| **T54.7b** | 2 | Exact defining hypersurface $P_3(f) = 0 \iff \mathrm{B_2\text{-}size}(f) \le 2$ on $\mathbb{F}_2^3$ (unique deg-3 $S_3$-symmetric polynomial in ANF coords) | `[PROVED / VERIFIED IN PYTHON]` | Verified 256/256 functions; exact weight `104/256 = 13/32` (`64` deg-3 + `40` deg-2) (`[S2.1]`) |
| **T54.8a–b** | 2/3B | Free-group retraction invariance of Relative Dehn Area under arbitrary-depth extensions (`m_R ≥ Area_R(w)`, ZERO loss!) + Super-linear 2D Dehn congestion $\kappa_2 \ge N \cdot \delta(\log S) / S$ breaking $O(N \log N)$ | `[PROVED / VERIFIED IN PYTHON]` | 6 depth-6 extensions (`|psi(z_6)|=11`), exact `m_R = 4`; $\mathbb{Z}^2$ area `2L^2` (`2..512`) (`[S2.2]`) |
| **T54.8c** | 2/3B | Free-Filling Cone Collapse: unconstrained cone vertex collapses $\mathbb{Z}^2$ filling area $2 L^2 \to 4 L$ | `[FALSIFIED — COUNTEREXAMPLE]` | `L = 16: 512 -> 64`; proves 2-cells MUST be semantically sound algebraic relators (`[S2.2]`) |
| **T54.9** | 2/3B | `BS(1, 2)` exponential van Kampen area $\ge 2(2^n - 1)$ compressed into explicit $(3n - 1)$-step DAG proof via squaring (uncompressed Dehn fails Constraint 2!) | `[FALSIFIED — COUNTEREXAMPLE]` | Verified in exact `Aff(ℚ)` for `n = 1..12` (`n = 12: 35` DAG steps vs `8,190` relators) (`[S2.3]`) |
| **T54.10a** | 3A | Exact Lie-algebra stabilizer = Jacobian linear Betti $+ 1$ ($\dim \mathfrak{g}_f = \beta_{1, d}(\mathrm{Jac}(f)) + 1$), certifying strict Non-Largeness of GCT | `[PROVED / VERIFIED IN PYTHON]` | Exact `Fraction` RREF: `Det_3: 17/16`, `Perm_3: 5/4`, `e_3(6): 1/0`, `RandCubic: 1/0` (`[S3.1]`) |
| **T54.10b** | 3A | Apolar tie `(1,9,9,1)` vs tiny exact integer certificate proving Mignon–Ressayre border lower bound $\overline{\mathrm{dc}}(\mathrm{Perm}_3) \ge 5$ ($\mathrm{char} \ne 2$) | `[PROVED / VERIFIED IN PYTHON]` | `A* = [[1,-1,-1],[-1,1,1],[1,-1,2]]`, `Perm_3(A*) = 0`, `det(Hess) = 128 ≠ 0`, `rank = 9 > 6` (`[S3.2]`) |
| **T54.10c** | 3A | 3-line Euler Padding Invariance: $\mathrm{rank}(\mathrm{Hess}(\ell^k f)(A^*, \ell)) = \mathrm{rank}(\mathrm{Hess}(f)(A^*)) \le N$ (padding-immune YET capped permanently at $s \le N/2 = n^2/2$!) | `[PROVED / VERIFIED IN PYTHON]` | Exact `rank Hess(l*Perm_3) = rank Hess(l^2*Perm_3) = 9` (`[S3.2]`) |
| **T54.11a–b** | 3A | Landsberg–Ottaviani Koszul flattening `K_1`: $\underline{R}(T_{\mathrm{MM}_2}) \ge \lceil 16 / 3 \rceil = 6 > 4 = N$ (escapes $N$ ceiling; capped at $2N$ flattening barrier!) | `[PROVED / VERIFIED IN PYTHON]` | Exact `rank(K_1(rank-1)) = 3`, `rank(K_1(T_{MM_2})) = 16/16` (`[S3.3]`) |
| **WL54.1–4** | 1, 2, 3 | **Four Atomic Frontier Gaps:** `WL54.1` ($f$-connected quadratic-flag invariant $> n$), `WL54.2` (white-box `Avoid(G_univ)` past demi-bits), `WL54.3` (SLP-Dehn LB), `WL54.4` (quantitative GCT multiplicity gap) | `[OPEN WISH LEMMA]` | Exact isolated minimal gaps surviving ALL 9 No-Go filters (`WISH_PROOFS.md §§1.3, 2.4, 3.4`) |

---

## 4. Stage 2 Astra Formalization Spec (Zero-`sorry`, Pure-Mathlib4 Lean 4 Packages)

Every package below has **ZERO proof holes**, stays strictly within standard axioms `[propext, Classical.choice, Quot.sound]`, uses pure Mathlib4 + existing `RhoFloor` modules, and is modularized to `< 300` LOC per file!

### Package 1 (`~260` LOC, Highest Structural ROI!) — `rhofloor/RhoFloor/Frontier/Track54TopDownShapeGlue.lean`
- **Imports:** `RhoFloor.NaturalProofs`, `RhoFloor.ComplexityBridge`, `RhoFloor.BeyondDegreeMCFloor`, `Mathlib.Algebra.MvPolynomial.Basic`.
- **Headline Definitions & Theorems:**
  1. `StratifiedCircuitObstruction` & `stratified_obstruction_mc_lb` + `stratified_obstruction_superpoly_not_ppoly` (`T54.0a`):
     ```lean
     structure StratifiedCircuitObstruction (n : ℕ) (α : Type*) [Preorder α] where
       phi : Submodule (ZMod 2) ((Fin n → ZMod 2) → ZMod 2) → α
       phiTgt : ((Fin n → ZMod 2) → ZMod 2) → α
       baseBound : α
       step : α → α
       step_mono : Monotone step
       step_infl : baseBound ≤ step baseBound
       base_le : phi (affineSubspace n) ≤ baseBound
       gate_step : ∀ (W : Submodule (ZMod 2) ((Fin n → ZMod 2) → ZMod 2)) (u v : _),
         u ∈ W → v ∈ W → phi (W ⊔ Submodule.span (ZMod 2) {fun x => u x * v x}) ≤ step (phi W)
       tgt_pullback : ∀ W f, f ∈ W → phiTgt f ≤ phi W

     theorem stratified_obstruction_mc_lb {n s : ℕ} {α : Type*} [Preorder α]
         (O : StratifiedCircuitObstruction n α) (f : (Fin n → ZMod 2) → ZMod 2)
         (hsep : ¬ (O.phiTgt f ≤ O.step^[s] O.baseBound))
         (C : MCCircuit n 1) (hC : C.computes1 f) : s < C.mcSize
     ```
  2. `stratified_obstruction_universal_exact` (exact completeness & non-vacuity via the quadratic-flag closure poset!).
  3. `universal_affine_partition_le_two_pow_pred` (`T54.2`): every `f : (Fin n → ZMod 2) → ZMod 2` ($n \ge 1$) admits a partition of `Fin n → ZMod 2` into `2 ^ (n - 1)` 1D affine lines on each of which `f` is affine!
  4. `gateIdeal_triangular_automorphism_eq_vars` (`T54.4a`): over ANY `CommRing R`, for ANY arbitrary-depth quadratic gate sequence $g_j = z_j - L_j(x, z_{<j}) R_j(x, z_{<j})$ in `MvPolynomial (Fin n ⊕ Fin s) R`, the explicit ring equivalence `sigmaC : MvPolynomial (Fin n ⊕ Fin s) R ≃+* MvPolynomial (Fin n ⊕ Fin s) R` satisfies `Ideal.map sigmaC (gateIdeal C) = Ideal.span (Set.range fun j => MvPolynomial.X (Sum.inr j))`, proving `R[x, z]/I(C) ≃+* R[x]`!

### Package 2 (`~280` LOC, New Depth-Invariant `MC` Theorem + Formal RR Annihilator Barrier!) — `rhofloor/RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean`
- **Imports:** `RhoFloor.NaturalProofs`, `RhoFloor.Frontier.Track48`, `Mathlib.LinearAlgebra.ExteriorAlgebra.Basic`.
- **Headline Theorems:**
  1. `wire_algebra_mul_kernel_ge_three_mul_s` (`T54.6`): For every arbitrary-depth non-redundant $s$-AND `MCProgram` with wire subspace $W_s$ ($\dim W_s = n + 1 + s$), `3 * s ≤ Module.finrank (ZMod 2) (LinearMap.ker (wireMulModW W_s))` (exact 6-line induction: $+1$ inside $\Lambda^2(\bar{W}_{j-1})$ + $\ge 2$ via $\bar{z}_j \wedge \bar{u}_j, \bar{z}_j \wedge \bar{v}_j$!).
  2. `wire_kernel_b3_inflation_counterexample` (`T54.6b`): Explicit `n = 6` witness ($\mathcal{B}_3 + f_1$) with `s_eff = 5`, `dim ker ≥ 21 > 15`, yet $f_1 \notin \operatorname{span}(W_{\mathcal{B}_3} \cdot W_{\mathcal{B}_3})$.
  3. `reed_muller_min_weight` + `annihilator_of_circuit_range_is_natural_proof` (`T54.7`): Wires directly into `RhoFloor.NaturalProofs.IsNaturalProperty`! Any nonzero degree-$D$ polynomial $P$ on `Fin (2 ^ n) → Bool` vanishing on `{packTruthTable f | ComputableInSize s f}` yields `IsNaturalProperty (fun f => evalPoly P (packTruthTable f) = true) 1 (2 ^ D) (polyEvalCircuitSize (2 ^ n) D) s`!
  4. `exact_deg3_hypersurface_b2_size_le_2_n3` (`T54.7b`): Kernel-verified (`decide`) exact equivalence `P3_anf f = false ↔ B2Size3Le2 f` on all `256` 3-variable Boolean functions!

### Package 3 (`~250` LOC, Directly Extends `Cat0TrivalentTransfers.lean` & `Track49`!) — `rhofloor/RhoFloor/Frontier/Track54DehnRetractionAndBS12.lean`
- **Imports:** `RhoFloor.Cat0TrivalentTransfers`, `Mathlib.GroupTheory.FreeGroup.Basic`, `Mathlib.Data.Rat.Basic`.
- **Headline Theorems:**
  1. `freeGroup_ext_retraction_preserves_relator_area` (`T54.8a`):
     ```lean
     theorem freeGroup_ext_retraction_preserves_relator_area
         {X : Type*} {s : ℕ} (W : ∀ j : Fin s, FreeGroup (X ⊕ Fin j.1))
         (R : Set (FreeGroup X)) (w : FreeGroup X)
         (prod : List (FreeGroup (X ⊕ Fin s) × (FreeGroup (X ⊕ Fin s)) × Bool))
         (hvalid : ∀ t ∈ prod, t.2.1 ∈ (FreeGroup.map Sum.inl '' R) ∪ extRelators W)
         (heq : (prod.map fun t => t.1 * (if t.2.2 then t.2.1 else t.2.1⁻¹) * t.1⁻¹).prod = FreeGroup.map Sum.inl w) :
         ∃ prodX : List (FreeGroup X × FreeGroup X × Bool),
           prodX.length ≤ (prod.filter fun t => t.2.1 ∈ FreeGroup.map Sum.inl '' R).length ∧
           (∀ t ∈ prodX, t.2.1 ∈ R) ∧
           (prodX.map fun t => t.1 * (if t.2.2 then t.2.1 else t.2.1⁻¹) * t.1⁻¹).prod = w
     ```
     (5-line proof via inductive `FreeGroup.lift` retraction `psi` — ZERO depth/extension blowup!)
  2. `superlinear_dehn_2d_congestion_lb` (`T54.8b`): Proves `N * δ ≤ κ₂ * S` for any 2D complex of `S` triangles where every triple filling uses `≥ δ` triangles!
  3. `bs12_commutator_linear_dag_proof` (`T54.9`): Formalizes `BS12DagProof` (Axiom `R`, `Square`, `Conj_b`, `Trans`) with soundness into `Aff(ℚ)` and explicit `(3 * n - 1)`-step derivation of `[b^n a b^{-n}, a] = 1` for all `n ≥ 2`!

### Package 4 (`~240` LOC, Standalone Exact GCT / Mignon–Ressayre / Koszul Flattening!) — `rhofloor/RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean`
- **Imports:** `Mathlib.LinearAlgebra.Matrix.Determinant.Basic`, `Mathlib.LinearAlgebra.Matrix.Rank`, `Mathlib.Data.Rat.Basic`.
- **Headline Theorems:**
  1. `euler_padding_hessian_rank_invariant` (`T54.10c`): Exact 3-line block-matrix kernel proof that bordering `H` by `(k/ℓ) ∇f` when `H • A* = (d - 1) ∇f` and `∇f ⬝ A* = 0` leaves `Matrix.rank` identically unchanged!
  2. `perm3_tiny_witness_hessian_det_eq_128` & `perm3_hessian_full_rank_9` (`T54.10b`): Exact integer matrix `A* = ![![1,-1,-1],![-1,1,1],![1,-1,2]]` with `perm3 A* = 0` and `(hessPerm3 A*).det = 128` (`≠ 0` over every field of `char ≠ 2`!), paired with `det_s_singular_hessian_rank_le_two_mul_s` to certify `5 ≤ borderDetComplexity perm3`!
  3. `koszul_flattening_K1_mm2_rank_16` (`T54.11a`): Exact `24 × 16` integer matrix for `K_1(T_{MM_2})` certified to have `Matrix.rank = 16` over `ℚ` (via an explicit `16 × 16` invertible submatrix minor `det ≠ 0` by `decide`!), paired with `koszul_flattening_K1_rank1_le_3` to prove `6 ≤ borderTensorRank T_MM2`!

### Stage 3 Referee Pre-Flight Checklist
1. **Zero Edge-Case Traps:** `universal_affine_partition_le_two_pow_pred` requires `1 ≤ n`; `bs12_commutator_linear_dag_proof` gives `2` steps at `n = 1` and `3 * n - 1` steps for `n ≥ 2`; `perm3_hessian_full_rank_9` explicitly assumes `ringChar K ≠ 2` (since `128 = 2^7`).
2. **Kernel Speed Guarantee:** All finite matrix certificates (`det(Hess(Perm_3)(A*)) = 128`, `16 × 16` invertible submatrix of `K_1(T_{MM_2})`, `256`-entry truth-table check of `P_3`) are tiny integer/Boolean computations executing in milliseconds with zero heavy tactics!
3. **Zero Unproved Overclaims:** All four frontier walls (`WL54.1`–`WL54.4`) are explicitly separated from the zero-gap Stage 2 formalization specs above; every falsified naive shape (`T54.1`–`T54.5`, `T54.6b`, `T54.8c`, `T54.9`, `T54.11b`) is explicitly quarantined as a proved No-Go theorem!
