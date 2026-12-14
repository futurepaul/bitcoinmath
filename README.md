# Bitcoin Math

Open-source Lean 4 (`v4.36.0`, Mathlib4) research monorepo containing machine-checked lower bounds, structural obstructions, and self-contained formalizations across **multiplicative & Boolean circuit complexity**, **algebraic & geometric complexity**, **proof complexity & range avoidance**, and **elliptic-curve / Bitcoin cryptographic complexity** (`secp256k1`, `NIST P-521`, `secp384k1`).

Every theorem states its circuit, proof, or cryptographic model explicitly and is kernel-verified in Lean 4 with zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, and strictly standard foundations (`[propext, Classical.choice, Quot.sound]`). **Nothing in this repository breaks deployed cryptography.**

---

## Frontier Results & Formalizations

### 1. Boolean & Multiplicative Circuit Complexity

#### New or Strengthened Unconditional Lower Bounds
- **Exact Multiplicative Complexity of Small Binary Algebras & Multiplication (`Mul_n`, `TruncMul`, `CycMul`, `GF(16)`, `det₃`):**
  - All-$n$ multiplicative complexity lower bounds for binary polynomial multiplication `Mul_n` (bounded-depth linear, super-$\log^*$, and algebraic-degree regimes) plus the exact finite ladder `MC(Mul₂) = 3`, `MC(Mul₃) = 6`, `MC(Mul₄) = 9`, `MC(Mul_{4×5}) = 11`, and unconditional `MC(Mul₅) ≥ 12` ([`releases/mul-mc-all-n/`](releases/mul-mc-all-n/), [`releases/mul-mc-finite-ladder/`](releases/mul-mc-finite-ladder/), 33-page [`paper.pdf`](releases/paper/paper.pdf)).
  - Unrestricted exact bounds `MC(TruncMul₄) = MC(CycMul₄) = 8` via an analytic Pfaffian proof ([`Track13.lean`](rhofloor/RhoFloor/Frontier/Track13.lean)), `MC(CycMul₅) = B₂.nlCount = 10`, `MC(GF(16)) = B₂.nlCount = 9`, universal `MC, B₂.nlCount ≥ 9` for **every** 4-dimensional binary division algebra (associative or non-associative), `MC(CycMul_{2^k}) = MC(TruncMul_{2^k})` for all $k \in \mathbb{N}$ via the involutive binary Pascal matrix ([`Track40.lean`](rhofloor/RhoFloor/Frontier/Track40.lean)), and unrestricted `7 ≤ MC(det₃) ≤ 8` with exact `MC(det₃|_{a=0}) = 6` ([`Track15.lean`](rhofloor/RhoFloor/Frontier/Track15.lean)).
- **Breaking the Degree-Filtration (`D + r - 2`) Barrier for Arbitrary-Depth `MC` & Full-Basis `B₂`:**
  - Analytic bias-sharing lower bounds yielding `MC(GF(2^n)) ≥ 2n + 1` for $n \ge 5$ without Mirwald–Schnorr ([`Track25.lean`](rhofloor/RhoFloor/Frontier/Track25.lean)).
  - Universal Plücker/Hodge `MC, B₂ NL ≥ D + r - 1` and pure-kernel modular-multiplication bounds on literal **`NIST P-521` (`≥ 1,053`)** and **`secp256k1` (`≥ 518`)** over canonical pairs $0 \le x, y < p$ ([`Track38.lean`](rhofloor/RhoFloor/Frontier/Track38.lean), [`Track28.lean`](rhofloor/RhoFloor/Frontier/Track28.lean)).
  - Degree-limit mixed-difference & bivector-contraction engine and universal $s = 1$, $s = 2$, and all-$s$ spare-gate exterior dichotomies yielding `MC, B₂ NL ≥ D + m` (minimal shared-input `GF(2^m)` Hodge dual `≥ 4m - 3 = (4/3)N - 3`), `MC, B₂ NL(x ↦ x⁷) ≥ ⌊(3n - 1)/2⌋`, `★μ₅ ≥ 2n - 4`, and unrestricted Walsh upgrade `MC, B₂ NL ≥ D + 2r - 3` ([`Track43.lean`](rhofloor/RhoFloor/Frontier/Track43.lean), [`Track45.lean`](rhofloor/RhoFloor/Frontier/Track45.lean), [`Track51.lean`](rhofloor/RhoFloor/Frontier/Track51.lean)).
  - Exact `MC(e_{n-2}) = n - 2` ($n \ge 6,\; n \equiv 2, 3 \pmod 4$) via Legendre–Lucas–Hodge, and unrestricted Walsh 2-adic element-distinctness bounds `MC, B₂ NL(D_{M,w}) ≥ (M - 1)(w - 1) + s₂(M - 1) - 1` ([`Track49.lean`](rhofloor/RhoFloor/Frontier/Track49.lean)).
- **Arbitrary-Depth Degree-Bounded, Hybrid, & Unrestricted Analytic-Rank Floors:**
  - Pure-$\mathbb{Q}$ Gowers monotonicity and Fourier-positivity bias multiplicativity proving `m ≥ r + ⌈A / 2^d⌉ - 1` for **every** $d \ge 2$ at arbitrary depth (zero $2^\Delta$ depth loss) on `IsDegDProgram` circuits, together with a linear-excess ($> N$) code construction and exact `Abs_f ≥ 2` last-gate absorption ([`Track55.lean`](rhofloor/RhoFloor/Frontier/Track55.lean)).
  - Arbitrary-position hybrid degree-$d$ circuits with wild gates (`h < r + ρ`), `PostDegD` suffix conditioning (`≥ 2^{-h}` correlation, `≥ 2^{-h·2^d}` bias), completely unrestricted single-output `MC ≥ ⌈A / d⌉`, completely unrestricted multi-output `MC ≥ r + d - 3 + ⌈A / d⌉` (all $d \ge 2$, zero internal degree cap; `≥ 2n - 1` for $\mathbb{F}_{2^n}$ multiplication), wire degree-capacity floors (`dim(span / RM(d - 1)) ≤ max(0, t + 2 - d)`), guarded $k$-step suffix teleportation absorption, and explicit `h - ρ = r` / wire-span counterexamples ([`Track58.lean`](rhofloor/RhoFloor/Frontier/Track58.lean), [`Track61.lean`](rhofloor/RhoFloor/Frontier/Track61.lean)).
  - Depth-2 coding-theoretic `MC` bounds exceeding $n - 1$ (`GF(8) = 9 > 8`, $\ge 3k$) ([`Track45.lean`](rhofloor/RhoFloor/Frontier/Track45.lean)), plus full-basis `4n` affine dispersers ([`b2-4n-floor-full/`](b2-4n-floor-full/)).

---

### 2. Algebraic & Geometric Complexity (Matrix Multiplication, Permanent vs. Determinant, Matrix Rigidity)

- **Matrix Multiplication Over $\mathbb{F}_2$ & Exterior / Partition-Rank Koszul Rigidity:**
  - Pointwise-sharp polarized compression `c*(n, h, K) = n - ⌊√h⌋` over every field $K$ with matching block obstruction ([`Track19.lean`](rhofloor/RhoFloor/Frontier/Track19.lean)).
  - Self-contained `RM(3, N)` quarter-weight dichotomy lifting the degree-3 / affine-stepped `MM_n` ceiling from `1/2` to `1` ([`Track23.lean`](rhofloor/RhoFloor/Frontier/Track23.lean)), and Coset Dickson / coupled diagonal compression moving past codimension $n^2$ to $(5/4) n^2$ ([`Track30.lean`](rhofloor/RhoFloor/Frontier/Track30.lean)).
  - Universal all-$(s, k)$ exterior symplectic Koszul rigidity (`2ks + 2` vs. exact `(GaloisField 2 s)^{2k}` obstruction at `2ks`) and universal all-$(s, k)$ partition-rank Koszul rigidity (`(2^k - 2)s(s + 1) + 1`), enabling linear-cut lower bounds for completely unstructured degree-4, degree-6 `(3, 3)`, and degree-8 `(4, 4)` circuits computing `MM_n` and `f2MatSq` ([`Track35.lean`](rhofloor/RhoFloor/Frontier/Track35.lean), [`Track36.lean`](rhofloor/RhoFloor/Frontier/Track36.lean), [`Track39.lean`](rhofloor/RhoFloor/Frontier/Track39.lean), [`Track42.lean`](rhofloor/RhoFloor/Frontier/Track42.lean), [`Track44.lean`](rhofloor/RhoFloor/Frontier/Track44.lean), [`Track48.lean`](rhofloor/RhoFloor/Frontier/Track48.lean)).
  - Nonlinear variety-cut output non-erasure for `MM_n` (`⌈3n²/4⌉ - ∑ d_i`, sharp `n² - ∑ d_i` for $n \le 4$) and exact all-$(m, n)$ square-free determinantal minimum degree `D_min(m, n, m - 2) = 2n` over any commutative ring ([`Track48VarietyMM.lean`](rhofloor/RhoFloor/Frontier/Track48VarietyMM.lean), [`Track52SquareFreeDetMinDeg.lean`](rhofloor/RhoFloor/Frontier/Track52SquareFreeDetMinDeg.lean)).
- **Border Rank, Permanent vs. Determinant, & Geometric Complexity Theory:**
  - Pure-algebraic DVR minor-valuation proof that `borderSliceRank = sliceRank` over **every** field $K$, paired with an explicit all-field Plücker separation `borderPartRank = 3 < 4 = partRank = sliceRank` ([`Track53BorderPartRank.lean`](rhofloor/RhoFloor/Frontier/Track53BorderPartRank.lean)).
  - Exact-$\mathbb{Z}$ GCT highest-weight evaluation gaps on $3 \times 3 \times 3$ and `MM_2` (`borderTensorRank(MM_2) ≥ 5` via Cramer identities and exact Jacobian rank certificates), a universal $s \ge 3$ associative-algebra commutator kernel for `Sym-K_1` proving `Perm_3 ∉ GL_9 · Det_3` (`rank 26 > 24`, degree-13 Pfaffian witness `Pf_26 = ±2`, alongside Mignon–Ressayre Hessian `border_dc ≥ 5`), `m = 5` `Jac_4(Perm_3|_{ℂ^5}) ≥ 65 > 64` (six singular points with surjective quartic evaluation), Grassmannian compactness proving `border_dc ≥ N - α_lin` past the Mignon–Ressayre $N / 2$ barrier on real `Perm_n` (`border_dc_ℝ(Perm_n) ≥ (n - 1)² + 1` for all $n \ge 2$: `2, 5, 10, 17, 26, ...`), asymptotic complex Fermat forms (`border_dc_ℂ(F_{d, N}) ≥ min(N - 1, ⌈d N / (d + 2)⌉) → N` for all $d, N \ge 3$), Lorentz forms (`L_{2k, N} ≥ N - 1`), and dual-kernel / Lagrangian Hessian-algebra obstructions, plus `K_2(MM_3) = 90/90` yielding `borderTensorRank(MM_3) ≥ 15` ([`Track61.lean`](rhofloor/RhoFloor/Frontier/Track61.lean), [`Track55.lean`](rhofloor/RhoFloor/Frontier/Track55.lean), [`Track58.lean`](rhofloor/RhoFloor/Frontier/Track58.lean), [`Track54BorderPerm3AndKoszulMM2.lean`](rhofloor/RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean)).
- **Explicit $\mathbb{F}_2$ Matrix Rigidity & Depth-2 Linear Circuits:**
  - Pure-rational ($\mathbb{Q}[\zeta]$) explicit super-logarithmic constant-fraction $\mathbb{F}_2$ matrix rigidity (`> N²/900` at rank $\Omega(\log^2 N)$) with zero real/complex analytic dependencies ([`Track52SuperLogF2Rigidity.lean`](rhofloor/RhoFloor/Frontier/Track52SuperLogF2Rigidity.lean)), plus stacked binary Justesen $\Omega((N^2 / r) \log(N / r))$, pure-$\mathbb{Z}$ Hadamard, and pure-`Nat` Cauchy/SSS rigidity ([`Track50.lean`](rhofloor/RhoFloor/Frontier/Track50.lean)).
  - **Polynomial-rank Weil–Alman and Swapped-Sum $\mathbb{F}_2$ rigidity:** $\Omega((p^2 / r) \log^2 p)$ across all integer ranks $r \le p^{1/2 - \varepsilon}$ on Legendre Hankel/Toeplitz matrices $L_p, T_p$ (improving Friedman/SSS/Justesen by a full $\log N$ factor), plus an elementary $(2m)$-wise $\varepsilon$-biased Swapped-Sum rigidity transfer with zero-padding and expander-walk composition, paired with universal arbitrary-distribution, shift-invariant nonlinear-kernel, MacWilliams–Krawtchouk all-$m$, and $\gamma$-$\chi^2$-CP `T T*` ceilings alongside the $V$-dependent Ball-Indicator inequality ([`Track57.lean`](rhofloor/RhoFloor/Frontier/Track57.lean), [`Track63SwappedSumAndMacWilliamsRigidity.lean`](rhofloor/RhoFloor/Frontier/Track63SwappedSumAndMacWilliamsRigidity.lean)).
  - **Explicit $\Omega(p \log^2 p)$ depth-2 all-to-all linear circuit wire lower bound** on `CNOT`-realizable $L_p, T_p \in SL_p(\mathbb{F}_2)$ via multi-scale dyadic bucketing (`> p B² / 1000` for $p \in [2^B, 2^{B+1}), B \ge 128$, and `> ⌊B/4⌋ B p / 92` for $p \ge 2^B, B \ge 256$), improving Friedman–Pudlák–SSS by $\sqrt{\log N}$ and removing the $(\log\log N)^2$ denominator from GHKPV, paired with the exact $m$-subspace $\chi^2$-Welch Master Ceiling sealing all disjoint-$k$-sparse $m$-tuple and $O(\log N)$-dim `T T*` probes at $O(N^2 \log^2 N)$ ([`Track59Depth2LinearViaWeil.lean`](rhofloor/RhoFloor/Frontier/Track59Depth2LinearViaWeil.lean), [`Track60Depth2DyadicAndSubspaceWalls.lean`](rhofloor/RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean)).

---

### 3. Proof Complexity, Group-Theoretic Filling, & White-Box Range Avoidance

- **Rectangular Avoidance, Hyperbolic Sheet Covers, & `Res(⊕)`:**
  - Complete classification of the $b = m + 1$ rectangular matrix-avoidance diagonal: `minAvoidCodim(m, m + 1, K) = min(m + 1, 6)` for every $m \ge 2$ over every field $K$ (pinning the exact break point at $m = 6$), plus `minAvoidCodim(5, b, K) = b` for all $b \ge 6$ ([`Track46Rect.lean`](rhofloor/RhoFloor/Frontier/Track46Rect.lean), [`Track41.lean`](rhofloor/RhoFloor/Frontier/Track41.lean), [`Track37.lean`](rhofloor/RhoFloor/Frontier/Track37.lean), [`Track20.lean`](rhofloor/RhoFloor/Frontier/Track20.lean)).
  - Exact $\Omega(2^k)$ linear and $2^{2k} + \Omega(2^{2k/3})$ all-affine odd-$b$ hyperbolic cover growth over $\mathbb{F}_2$, narrowing the 19-sheet $Q_5$ multiplicity window to `[6, 9]`, together with non-vacuous $\mathbb{F}_4$-sound `Res(⊕)` lower bounds ([`Track46Hyperbolic.lean`](rhofloor/RhoFloor/Frontier/Track46Hyperbolic.lean), [`Track51.lean`](rhofloor/RhoFloor/Frontier/Track51.lean), [`Track31.lean`](rhofloor/RhoFloor/Frontier/Track31.lean)).
- **Extension-Invariant SLP-Dehn Filling, Group Proof DAGs, & Reversible Circuits:**
  - Zero-blowup extension-retraction invariance for register-sharing group proof DAGs (`WordDag`/`ProofDag`), an unconditional Hydra-3 Tower-of-2 extension-invariant SLP-Dehn lower bound (`H_3(n - 1) + 4 ≤ proofSize`, zero planar diagrams / Britton's Lemma), and semantic holonomy hypercube `3/8` detection bounds ([`Track56.lean`](rhofloor/RhoFloor/Frontier/Track56.lean)).
  - **First explicit exponential separation between unbounded-conjugator `δ_ProofDAG` / `δ_hom-SLP` and `log₂ Area_R`** on polynomial-length uncompressed words inside quadratic-Dehn $F_2 \times F_2$ (`n + 1 ≤ proofSize = Ω((ℓ/log ℓ)^{1/3})` via defect-1 Brooks quasimorphisms, Tree-Cut Delta 1-cochains, and pure-$\mathbb{Q}$ Gershgorin; sharpened to `Ω((ℓ/log ℓ)^{2/5})` via Cauchy–Schwarz trace), plus explicit $\mathbb{Z}^2$ De Bruijn $\Omega(\ell / \log \ell)$ separation ([`Track59SlpVsLogAreaF2xF2.lean`](rhofloor/RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean)).
  - General-topology `G`-`CNOT` dual-cut-rank bounds (`Θ(d N^{1+1/d})` on $d$-dimensional grids, paired with exact edge-expansion $O(N)$ expander ceilings) and a 3-line `Toffoli` ANF-degree law (`deg ≤ t + 1`) with reversible degree ceiling (`< N`) ([`Track59TopologyCnotAndToffoli.lean`](rhofloor/RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean)).
- **White-Box Range Avoidance (`AVOID`) & Algebraic Proof Systems:**
  - Pure-$\mathbb{F}_2$/pure-$\mathbb{Q}$ zero-annihilator white-box `AVOID`: linear stretch across `232/256` `NC⁰_3` gates (`N = m + 1` for 200 affine+unbalanced, `N = 2m` via minimal-dense-subhypergraph avalanche for 32 `MAJ_3`+`MUX`, `N = 3m` mixed), upgraded via pure-$\mathbb{Q}$ rank-2 Woodbury/BSS rational signing to **true linear stretch `N ≥ 803 m + 400` across all `256/256` mixed `NC⁰_3` gates (including odd `N`)** (improving upon pure-$\mathbb{Q}$ trace/walk $O_q(m^{1+1/q})$ and sub-quadratic $O(m^2 / \log m)$ on single-`AND`/`Goldreich4` quadratic printers), alongside explicit Grassmannian strip (`d = Ω_r(N log N)`), Gabidulin rank-distance quotient (`dim = N(N - 2r)`), and dense quadratic printer avoidance (`k ≥ C(m - t, 2) + m + 1`), deterministic `s > 0` whole-coset avoidance (`W_D`, `W_Code`, `d ≤ N - r - 2`), the dense bilinear $H(L R)$ equivalence, and the Gale–Berlekamp $\equiv$ Rank-1 $\mathbb{F}_2$ rigidity identity — paired with parity-sensitive Boolean Welch–Rao, Ball-Indicator collision/Walsh-expansion, `Goldreich5` Kikuchi even-cover girth / degree-3 sign-obstruction, polynomial-annihilator degree ($\ge r + s + 1$), and Razborov–Rudich natural-proof barriers ([`Track66.lean`](rhofloor/RhoFloor/Frontier/Track66.lean), [`Track63.lean`](rhofloor/RhoFloor/Frontier/Track63.lean), [`Track60.lean`](rhofloor/RhoFloor/Frontier/Track60.lean), [`Track57.lean`](rhofloor/RhoFloor/Frontier/Track57.lean), [`Track53Deg3AndAvoidWalls.lean`](rhofloor/RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean), [`Track54WireKernelAndAnnihilator.lean`](rhofloor/RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean)).
  - Bounded quadratic-extension `Ext-roABP-IPS` ($W \cdot 4^t$) and depth-$\Delta$ `Ext-PC` ($2^\Delta D$) lower bounds, `Mod-3` Tseitin sequential extension floors, unconditional `MAJ_5` quartic $\Omega(m)$ dynamic `PC`/`NS` bounds over $\mathbb{F}_2$, and $\mathbb{Z}_{(2)}$-pivoting mod-2 slice-rank rigidity separating `Δ_3(d) + 2G` at $d = 4$ ([`Track47.lean`](rhofloor/RhoFloor/Frontier/Track47.lean)).
  - Exact tropical APSP / SETH $n^3$ bounds ([`releases/apsp-seth-tropical-n3/`](releases/apsp-seth-tropical-n3/)).

---

### 4. Elliptic-Curve & Bitcoin Cryptographic Complexity (`secp256k1`, `NIST P-521`, `secp384k1`)

#### Self-Contained Formalizations of Classic & Modern Number-Theoretic Machinery
- **Unconditional Genus-1 (`E1`, All-$r$-Pole) and Genus-4 (`G4`, 2-Shift) Lang-Twisted Sharp Weil Bounds Without Étale Cohomology:**
  - Complete elementary proofs of the sharp Weil bounds ($\le 4\sqrt{p},\; \le 3\sqrt{p}$ for `E1`; $\le 14 p^{m/2},\; 12 p^{m/2},\; 6 p^{m/2}$ for `G4`, all $m \ge 1$) on smooth short Weierstrass curves over $\mathbb{F}_p$ ($p \ge 5$) and literal `secp256k1` via multi-pole Bombieri–Stepanov, repartition Riemann–Roch, char-$p$ Tate residues, double-Lang/Artin–Schreier Galois untwisting, and $T$-adic Frobenius contraction in $K[[T]]$ ([`Track24.lean`](rhofloor/RhoFloor/Frontier/Track24.lean), [`Track21.lean`](rhofloor/RhoFloor/Frontier/Track21.lean), [`Track18.lean`](rhofloor/RhoFloor/Frontier/Track18.lean), [`Track32.lean`](rhofloor/RhoFloor/Frontier/Track32.lean), [`P521UnconditionalWeil.lean`](rhofloor/RhoFloor/P521UnconditionalWeil.lean)).
  - Unconditionally discharges the analytic Weil-sheaf hypotheses behind concrete non-generic discrete-log, Taproot, BIP-32, and MuSig2 circuit lower bounds (`signRank > 2^{124}` / `> 2^{257}`, `MAJ ∘ RealLTF > 2^{117}`, `THR_s ∘ THR ≥ 57` / `≥ 102`, `SYM ∘ AND₂ ≥ 166`) ([`Track6.lean`](rhofloor/RhoFloor/Frontier/Track6.lean), [`Track22.lean`](rhofloor/RhoFloor/Frontier/Track22.lean), [`Track26.lean`](rhofloor/RhoFloor/Frontier/Track26.lean), [`Track27.lean`](rhofloor/RhoFloor/Frontier/Track27.lean)).
- **Unconditional Primality (Goldwasser–Kilian ECPP), MOV Degrees, & Endomorphism/Isogeny Rigidity:**
  - Self-contained Goldwasser–Kilian ECPP verifier certifying all giant `NIST P-521` primes (`76 + 8` steps) and all `18` giant `279–384`-bit primes across five `secp384k1` candidates, proving exact conductor $f = 1$, `Aut = {±1}`, non-scalar endomorphism and isogeny cycle degree $> 2^{520}$ on `NIST P-521`, exact 519-bit / 383-bit MOV orders, 1997 `srand48` seed provenance, and RFC 9380 SSWU `Z = -4` *(in collaboration with Ben Carman)* ([`ECPP.lean`](bitcoin-3338-pq-suite/RhoFloor/ECPP.lean), [`P521UnconditionalECPP.lean`](rhofloor/RhoFloor/P521UnconditionalECPP.lean), [`P521EndomorphismAndIsogenyRigidity.lean`](rhofloor/RhoFloor/P521EndomorphismAndIsogenyRigidity.lean), [`Track29.lean`](rhofloor/RhoFloor/Frontier/Track29.lean)).
- **Semaev `S₃`/`S₄`/`S₅` Index-Calculus Proof-Complexity Fortress & Xedni/ABC Lifting Barriers:**
  - Dynamic Polynomial Calculus / Gröbner degree and exponential sparse-size lower bounds directly on literal `semaevS3`/`semaevS4` via characteristic-$p$ mixed-radix Hard Lefschetz (zero Fröberg conjectures), arbitrary-order `roABP-IPS` and sums of 2–3 `roABP`s, unrestricted-mix $\Sigma\Pi^{[d]}\Sigma$-IPS, constant-depth LST `IPS_lin`, 4-way border CP tensor rank on universal Semaev `S₅`, and explicit `ABC` $\to$ Szpiro integral Weierstrass lift height barriers *(contributed by Ben Carman)* ([`SemaevPCGroebnerFloor.lean`](rhofloor/RhoFloor/SemaevPCGroebnerFloor.lean), [`SemaevRoABPIPSAndSplitFloor.lean`](rhofloor/RhoFloor/SemaevRoABPIPSAndSplitFloor.lean), [`SemaevConstDepthLSTFloor.lean`](rhofloor/RhoFloor/SemaevConstDepthLSTFloor.lean), [`SemaevAdvancedIPSAndS5Floor.lean`](rhofloor/RhoFloor/SemaevAdvancedIPSAndS5Floor.lean), [`XedniLiftingAndERHRigidity.lean`](rhofloor/RhoFloor/XedniLiftingAndERHRigidity.lean), [`P521AndSecp256k1UnifiedFortress.lean`](rhofloor/RhoFloor/P521AndSecp256k1UnifiedFortress.lean)).
- **Zero-Hypothesis Riesz–Weil Arbitrary-Depth `MC` & `Poly₂`/`Poly₃` Circuit Floors on Literal Curves:**
  - Discrete trapezoidal reproducing kernels and Bernstein-certified Lyapunov weights proving zero-hypothesis arbitrary-depth `MCCircuit` bounds on literal `secp256k1` and `NIST P-521` (`isValidX MC ≥ 21 / 46`, Taproot ECDLP `≥ 19 / 44`, even-$y$ BIP-340 `lift_x ≥ 18 / 43`), plus block-squaring non-correlation against all degree-$\le 2$ and degree-$\le 3$ $\mathbb{F}_2$ polynomials (`MAJ/THR_W ∘ Poly₂ ≥ 79 / 19,929`, `Poly₃ ≥ 5 / 48`, and `≥ 7 / 15` helper ANDs with unlimited free terminal ANDs) ([`Track33.lean`](rhofloor/RhoFloor/Frontier/Track33.lean), [`Track34.lean`](rhofloor/RhoFloor/Frontier/Track34.lean)).

---

## Navigation & Repository Map

| Path | Contents |
| --- | --- |
| [**`PORTFOLIO.md`**](PORTFOLIO.md) | Complete index of verified modules, active research fronts, standalone export queue, and open backlog |
| [**`OPEN_PROBLEMS.md`**](OPEN_PROBLEMS.md) | Scoped, self-contained Lean 4 research targets open for external PRs |
| [**`PROOF.md`**](PROOF.md) | Proof boundaries and standalone `Challenge` / `Solution` / `Audit` verification procedure |
| [**`HISTORY.md`**](HISTORY.md) | Chronological development log and verified false leads / negative controls |
| [**`periodic_table_of_circuits.html`**](periodic_table_of_circuits.html) | Interactive map of circuit classes, thresholds, and verified bounds across the repository |
| [**`rhofloor/`**](rhofloor/) | Core Lean 4 monorepo (`RhoFloor/` modules, `RhoFloor/Frontier/` developments, `sketches/` mathematical drafts & Python verifiers) |
| [**`releases/`**](releases/) | Standalone publication packages (`mul-mc-all-n`, `mul-mc-finite-ladder`, `apsp-seth-tropical-n3`, [`paper.pdf`](releases/paper/paper.pdf)) and 21 standalone audited exports in [`releases/palomar-queue/`](releases/palomar-queue/) |
| [**`bitcoin-3338-pq-suite/`**](bitcoin-3338-pq-suite/) | Standalone Lean 4 package for `secp256k1` / `NIST P-521` arithmetic, ECPP primality, MOV orders, and post-quantum query bounds |
| [**`gf2n-aes-gcm-mc/`**](gf2n-aes-gcm-mc/), [**`b2-4n-floor-full/`**](b2-4n-floor-full/), [**`packages/`**](packages/) | Standalone Lean 4 packages (AES/GCM/B-233/B-283 `MC`, `4n` affine dispersers, free-fermion crossing width, algebraic rigidity/IPS, Razborov–Smolensky) |

> **Note on [`futurepaul/math`](https://github.com/futurepaul/math):** `futurepaul/bitcoinmath` is the live working research monorepo (including cryptographic formalizations, active developments, and collaborator PRs). `futurepaul/math` mirrors only polished standalone papers and registry packages for general mathematical publication.

---

## Building, Auditing, & Contributing

### Standalone Packages
Each standalone package (`bitcoin-3338-pq-suite/`, `gf2n-aes-gcm-mc/`, `b2-4n-floor-full/`, `packages/*`, `releases/*`) pins its Lean toolchain and Mathlib revision:

```sh
cd bitcoin-3338-pq-suite
lake exe cache get
LEAN_NUM_THREADS=2 lake build Challenge Solution Audit
```

### Individual Monorepo Modules (`rhofloor/`)
Check any individual module cleanly without rebuilding the full monorepo:

```sh
cd rhofloor && lake env lean RhoFloor/Frontier/Track59.lean
```

### Contributing (PRs Welcome)
See [**`OPEN_PROBLEMS.md`**](OPEN_PROBLEMS.md) for scoped Lean 4 targets. All Lean PRs must pass:
- Zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero `unsafe`/`extern`, and zero compiler warnings.
- `#print axioms` strictly within `[propext, Classical.choice, Quot.sound]`.
