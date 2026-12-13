# Sketch 49: Beyond the $O(N \log N)$ Expander Ceiling — Ports vs. No-Ports over $\mathbb{F}_2$, Non-Metric Cycle-Sensitive Invariants, and Native Lean 4 Promotion

> **Wave 36C (Path C) — Executive Synthesis**
> **Status:** Lean 4 module [Cat0TrivalentTransfers.lean](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-bd82951b-6b692c9c4399854e/RhoFloor/Cat0TrivalentTransfers.lean) compiled cleanly (**29 public theorems, 0 `sorry`, 0 warnings, 0 errors**, standard axioms `[propext, Classical.choice, Quot.sound]` only); pure-stdlib zero-float witness verifier [verify_exact_witnesses.py](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-bd82951b-6b692c9c4399854e/sketches/colab-beyond-nlogn/verify_exact_witnesses.py) passed **10/10 (`[W1]..[W10]`)**; full verbatim telemetry & proofs in [beyond-nlogn-results.md](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-bd82951b-6b692c9c4399854e/sketches/beyond-nlogn-results.md).

---

## Executive Summary & Brutally Honest Scorecard

Wave 35A ([Sketch 45](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-bd82951b-6b692c9c4399854e/sketches/45-cat0-trivalent-tensor-boolean-lb.md)) proved that the CAT(0) metric-price framework of `openai/math` Family 379 hits a **universal $O(N \log N)$ expander-congestion ceiling** for every star-bounded metric price over every metric space $(X, d)$ (Theorem 45.2(a)), while still leaving two sharply defined theoretical escape hatches for climbing past $O(N \log N)$ on unrestricted Boolean circuits / trivalent $\mathbb{F}_2$-tensor networks:

1. **Escape Hatch (i) — Ports vs. No-Ports over $\mathbb{F}_2$:** Do *port graphs* (`Euclidean` Def. 11.1, `def:ports`) exist in characteristic $2$, allowing `HC/Perm` Thm 12.1 (`thm:batches`) to jump past $O(N \log N)$ to $\Omega(N^{1+\delta})$? Or does `CubeGadget.lean:238` Enflo type-2 fall strictly short of Ports, leaving No-Ports (`HC/Perm` Thm 4.2, `thm:loggraph`) as the true regime?
2. **Escape Hatch (ii) — Non-Metric Cycle-Sensitive Invariants on Trivalent $\mathbb{F}_2$-Tensor Networks:** Can a *non-metric* algebraic, topological, or homological invariant simultaneously (A) beat the **Triple Loophole** (`ExistsHC` strictly harder than both `Exists2Factor` and `ExistsPM`) AND (B) survive the **$O(N \log N)$ Expander Router Test** (not saturate on linear-size $O(N)$ expander networks)?

Wave 36C completes **three deliverables**: (1) promoting Wave 35A's theorems plus three brand-new Escape-Hatch theorems (Theorems 49.1–49.3) to a `0 sorry` native Linux Lean 4.36.0 module [Cat0TrivalentTransfers.lean](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-bd82951b-6b692c9c4399854e/RhoFloor/Cat0TrivalentTransfers.lean); (2) conducting a primary-source + quantitative stress-test of Escape Hatch (i); and (3) subjecting four concrete non-metric invariants to both mandatory falsification gates (Test A + Test B) at matched input size $m = 12$ (`Cube_8`).

### Master Verdict Scorecard

| Track / Candidate | Test A: Triple Loophole (`ExistsHC > Exists2F, ExistsPM`) | Test B: Expander Router ($O(N)$ / $O(N \log N)$ resistance) | Lean / Exact Witness Status | Brutally Honest Verdict |
| :--- | :---: | :---: | :--- | :--- |
| **Part 1: Lean 4 Promotion** ([Cat0TrivalentTransfers.lean](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-bd82951b-6b692c9c4399854e/RhoFloor/Cat0TrivalentTransfers.lean)) | N/A (certified theorems + `n=4` split) | N/A (`Thm 45.2a` formalizes ceiling) | **29 public theorems**, `0 sorry`, `0 warnings`, `[propext, Classical.choice, Quot.sound]` | **COMPLETE & KERNEL-CERTIFIED** |
| **Escape Hatch (i): Ports in $\mathrm{char}\,2$** | Bypasses metric ceiling via `HC/Perm` Thm 12.1 ($\Omega(N^{1+\delta})$) | **WOULD REFUTE WEAK $\oplus$-ETH** (`HC/Perm` Thm 13.1) | **Thms 49.1–49.3** in Lean + `[W3]–[W5]` | **OVERWHELMINGLY NO PORTS.** Enflo type-2 $\not\Rightarrow$ Ports (3-layer gap); CAT(0) cones blow up $\Theta((\log n)^2)$. |
| **Candidate 1: Tripartite Flattening / Lovett $\mathbb{F}_2$ Analytic Rank / Partition Rank** | **FAILS** (`Prism_6`: `1.25 < 1.66 < 2.91`; `Cube_8`: `2.96 > 2.49 < 6.17`; `Prism_10`: `2.49 < 4.57 < 12.76`) | **FAILS AT $S = N/3$** (`COPY_3^{\otimes 4}` has 0 internal wires yet `arank = 6.63 > 2.96`; `Exp3Reg_Net_12` hits `7.82`) | Exact `Fraction` witness `[W6]`: $\Pr = (3/4)^{16} < 1/64$ vs `1055/8192 > 1/8` | **KILLED (BOTH TESTS).** Even a disconnected tensor product of $N/3$ `COPY_3` gates crushes `ExistsHC(Cube_8)`. |
| **Candidate 2: Non-Abelian $\mathrm{GL}_2(\mathbb{F}_2) \cong S_3$ Gauge Loop Holonomy** | **FAILS** (internal gauge = exact redundancy; external $Z_g$: `ExistsPM` $\gg$ `Exists2F` $\ge$ `ExistsHC`) | **FAILS AT $S = 1.7N$** (`Exp3Reg_Net_12`: $Z_{R^2} = 346{,}929$ vs `Cube_8 HC`: `0`; $Z_R = 63{,}276$ vs `4,027`) | Exact witness `[W7]` (`Prism_6` 5/5 exact invariance; Eulerian `Tr(R)=1` vs `0 mod 2`) | **KILLED (BOTH TESTS).** Native $W_2$ edge twist splits `#2F` into $\{e_0\text{-in}\} + \{e_0\text{-out}\}$; only sees circuit topology, not computed function's cycles. |
| **Candidate 3: Multi-Copy Gluing $\mathrm{Tr}(T^{\otimes 2})$ & Matchgate/Plücker Defect `MGI_F2`** | **FAILS** (`Prism_6`: `180 < 276 < 5928`; `Cube_8`: `2712 < 3288 < 114408`; `IsHC`: `0 < Is2F = IsPM`!) | **FAILS AT $S = N/2$ & $1.7N$** (`COPY_4^{\otimes 3}` has `MGI_F2 = 48 > 0`; `Exp3Reg_Net_12` hits `197,436 = 72.8× Cube_8 HC`) | Exact witness `[W8]` (both `Exists*` and exact indicators `IsHC/Is2F/IsPM`) | **KILLED (BOTH TESTS).** `ExistsHC` is *sparser* than `Exists2F`/`ExistsPM` so it violates *fewer* Plücker identities, while a linear-size expander explodes them. |
| **Candidate 4: Conditioned Crossing-Cut Rank & 2-Adic SNF Torsion** | **PARTIAL PASS** (even halves `Cube_8`: `7` vs `1` vs `1`; **FAILS** odd halves `Prism_10`: `5 < 11`, `Petersen_10`: `0 < 7`) | **FAILS AT $S = 1.7N$** (`Exp3Reg_Net_12` hits `CondRk_F2 = 11 > 7` AND `uncond_tor2 = 10 > 0`!) | Exact witness `[W9]` + exhaustive all-balanced-cuts min-cut (`6/12` across all `462` cuts of `3RegExp_N12`) | **KILLED BY EXPANDER ROUTER.** Best static separator for `ExistsHC` vs `Exists2F` on even halves, but a single linear-size 3-regular expander saturates every balanced cut simultaneously. |

> **Bottom Line (Zero Spin):**
> 1. **Metric prices** hit an unconditional $O(N \log N)$ ceiling across **all** metric spaces (Theorem 45.2(a), now kernel-verified in Lean 4).
> 2. **All four static non-metric invariants** (tripartite analytic/partition rank, $S_3$ holonomy, 2-copy/matchgate Plücker defect, and conditioned crossing-cut rank / 2-adic SNF torsion) **fail already at linear size $O(N)$** on an explicit 3-regular expander network (`Exp3Reg_Net_12`, 20 gates $= 1.7 N$).
> 3. **Ports in characteristic 2** is the ONLY known algebraic route past $O(N \log N)$ in Family 379 (`HC/Perm` Thm 12.1), and our primary-source forensics + CAT(0) cone blowup theorem (Theorem 49.2) + Grassmannian Hilbert gap show why **No-Ports is overwhelmingly likely** — proving Ports would refute **Weak $\oplus$-ETH** (`HC/Perm` Thm 13.1).

---

## 1. Mission Part 1 — Lean 4 Promotion (`RhoFloor/Cat0TrivalentTransfers.lean`)

We promoted all certified Wave 35A theorems (Theorems 45.1, 45.2(a), 45.3, 45.4) plus three brand-new Wave 36C theorems (Theorems 49.1, 49.2, 49.3) into a single self-contained, zero-`sorry`, zero-warning, 1,904-line Lean 4.36.0 module: [RhoFloor/Cat0TrivalentTransfers.lean](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-bd82951b-6b692c9c4399854e/RhoFloor/Cat0TrivalentTransfers.lean).

### Highlights of the Certified Formalization

1. **Theorem 45.1 — Exact Six-Site Hilbert Constant, Equality Witness, $b_{\min} = 8$, and $L_\infty$ Collapse (`lines 88–323`):**
   - Defines `sixPair` matching `openai/math` `Spectral/CubeGadget.lean:17` verbatim (`[(0,2),(0,4),(2,4),(3,5),(1,2),(1,5),(2,5),(3,4)]`).
   - Proves a **brand-new dimension-free 3-square Hilbert identity** (`six_site_hilbert_sq_identity`) valid in *every* real `InnerProductSpace ℝ E` without coordinates or trigonometry:
     $$2(2+\sqrt{3})\Bigl[(\sqrt{3}+1)(\|a\|^2+\|b\|^2) + (\|m\|^2+\|n\|^2) + \sqrt{3}(\|d-m\|^2+\|d-n\|^2) + (\|a-m\|^2+\|b-n\|^2) - \sqrt{3}(\|a-b\|^2 + \|d\|^2)\Bigr]$$
     $$= 2\sqrt{3}(2+\sqrt{3})\|d - (m+n)\|^2 + \|(a-b) - (2+\sqrt{3})(m-n)\|^2 + \|(2+\sqrt{3})(a+b) - (m+n)\|^2 \ge 0.$$
   - Deduces the exact sharp Hilbert bound $\|A - B\| + \|C - D\| \le \sqrt{6} + \sqrt{2}$ (`six_site_hilbert_sharp_bound`), exhibits the exact $\mathbb{R}^2$ equality witness (`six_site_hilbert_equality_witness`), proves the pure-integer brackets $\frac{27}{7} < \sqrt{6} + \sqrt{2} < \frac{31}{8}$ (`six_site_hilbert_rational_brackets`) and $b_{\min} = 8$ (`six_site_hilbert_min_b_eq_eight`), and certifies the non-CAT(0) $(\mathbb{R}^2, L_\infty)$ ratio-$4$ collapse witness (`six_site_linfty_hits_four`), proving that midpoint uniqueness / CAT(0) strict convexity is genuinely necessary.

2. **Theorem 45.2(a) — Universal Expander-Congestion $O(N \log N)$ Ceiling & Möbius-16 Witness (`lines 327–502`):**
   - Proves `universal_expander_congestion_ceiling`: for **any** `PseudoMetricSpace X`, **any** vertex placement `q : V → X`, **any** all-to-all walk family on $N > 0$ terminals with maximum edge congestion $\le \kappa$, and **any** star-bounded tensor price $H \le \sum_j d(o, q(\mathrm{term}(j)))$ for all $o \in X$,
     $$H \le \kappa \sum_{e \in E} d(q(e_1), q(e_2)).$$
   - Proves the corollary at $\kappa \le 1$ (`universal_expander_ceiling_at_cong_le_one`: $O(N \log N)$ expander router caps EVERY metric price below $\sum_e d(e)$) and certifies the concrete 16-vertex 24-edge 3-regular Möbius ladder `M_16` (`mobius16_all_to_all_congestion_le_two`: all 256 walks valid, every edge usage $\le 32 = 2 \cdot 16$, edge `0` attains `32`; `mobius16_universal_price_ceiling`: $H \le 2 \sum_{e \in M_{16}} d(e)$ universally across all metric spaces).

3. **Theorem 45.3 — Exact `1/12` `BitTensorGauge.lean` Bridge & Zero-Gate Unconditional Reductions (`lines 506–1015`):**
   - Bridges directly onto `RhoFloor.BitTensorGauge.boolCircuit1_to_trivalentBitNet` (zero edits to existing files!), proving `boolCircuit1_to_trivalentBitNet_vertices_le` (`vertices.length ≤ n + 4 * C.size + 2`) and `boolCircuit_distinctness_superlinear`: `HasManyListDistinctLowerBound (ZMod 2)` implies every unrestricted full-$B_2$ `BoolCircuit` deciding `ElementDistinctness` on $N = 2^w \cdot 2w$ bits has size $> (N w^\eta - 6N - 18)/12 = \Omega(N (\log N)^\eta)$.
   - Formalizes the exact **1-call `TaggedPerm → ListDisj` identity** over any `CommRing K` (`taggedPerm_eq_oneCall_listDisj`), instantiated over $\mathbb{Z}$ (`taggedPerm_eq_oneCall_listDisj_int`) and $\mathbb{F}_2$ (`taggedPerm_eq_oneCall_listDisj_f2`).
   - Formalizes exact zero-gate reductions from `ElementDistinctness` to **`3SUM`** (`listDistinct_iff_not_threeSum_bitPrefix`, `boolCircuit_3sum_superlinear` — using `pinLastBit ... false` for zero-gate negation!) and **`k-Distinctness` / `Tri-Distinctness`** (`listDistinct_iff_kDistinct_dup`, `listDistinct_iff_triDistinct_dup`, `boolCircuit_kDistinct_superlinear`).

4. **Theorem 45.4 — Deterministic 3-Call `PermTag → ParityPM_SimpleEdgeList` & `n = 4` `ExistsHC` Split (`lines 1017–1462`):**
   - Proves `permTag_eq_threeCall_parityPM_simple`: for every $n \ge 1$ and $a, q, x : \mathrm{Fin}\,n \to \mathrm{Fin}\,n$, the exact tagged-permutation indicator equals `parityPM(G₁) * parityPM(G₂) * parityPM(G₃)` on three deterministic simple graphs on $2n$ vertices (bipartite matchings of $a$, $q$, and $(a, x) \leftrightarrow (q, \mathrm{id})$).
   - Proves `existsHC_simpleEdgeList_splits_at_n4`: the explicit 20-vertex 20-edge simple gadget `n4SplitGraph` for $n=4, a=x=(0,1,2,3), q=(1,0,3,2)$ is 2-regular (`HasTwoFactor n4SplitGraph`) yet splits into two disjoint 10-cycles (`{0,1,4,5,8,9,10,11,12,13}` and its complement), certifying `¬ HasHamiltonianCycle _ n4SplitGraph`.

5. **Wave 36C Escape-Hatch Theorems 49.1, 49.2, 49.3 (`lines 1464–1904`):**
   - **Theorem 49.1** (`metric_tree_poincare_le_four_hilbert`, `metric_tree_product_poincare_le_four_hilbert`): every centroid-rooted metric tree (and every $\ell_2$-product of $k$ metric trees) has nonlinear Poincaré constant at most $4\gamma_{\ell_2}(G)$ on any graph $G$!
   - **Theorem 49.2** (`berestovskii_cone_poincare_lower_bound`): on any $d$-regular graph $G$ of girth $g \ge 3$ embedded at radius $1$ into its complete CAT(0) Berestovskii Euclidean cone $C_0(G)$ (edge length $2\pi/g$),
     $$\mathcal{V}_{C_0}(G) \ge \frac{g^2}{\pi^2}\cdot \frac{|\{(u, v) : d_G(u,v) \ge \lceil g/2\rceil\}|}{n^2}\cdot \mathcal{E}_{C_0}(G).$$
   - **Theorem 49.3** (`and3_gl2_f2_equiv_copy3`, `xor3_gl2_f2_equiv_W_state`, `xor3_not_gl2_f2_equiv_copy3`): exact $\mathrm{GL}_2(\mathbb{F}_2)^3$ orbit classification proving $\mathrm{AND}_3 \sim \mathrm{COPY}_3$ while $\mathrm{XOR}_3 \sim W \not\sim \mathrm{COPY}_3$ over $\mathbb{F}_2$.

Every single one of the **29 public theorems** passed `#print axioms` strictly inside `[propext, Classical.choice, Quot.sound]` (verbatim log in [beyond-nlogn-results.md §6](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-bd82951b-6b692c9c4399854e/sketches/beyond-nlogn-results.md)).

---

## 2. Escape Hatch (i): Ports vs. No-Ports Over $\mathbb{F}_2$

### 2.1 Exact Primary-Source Forensics (`openai/math` Family 379)

Reading the primary LaTeX sources of Family 379's two preprints (*Euclidean geometry in the asymptotic spectrum of tensors* [`Euclidean`] and *Circuit lower bounds for Hamiltonian cycle and the permanent* [`HC/Perm`]) pins down the exact logical structure of **Ports**:

- **Definition of Ports (`Euclidean` Def. 11.1, `port-graphs.tex:20`, `def:ports`):** A field $F$ *has ports* iff there exist $d \ge 3$, $\gamma < \infty$, and a sequence of $d$-regular symmetric multigraphs $\{G_m\}$ of unbounded order such that for **every** complete CAT(0) spectral space $X \in \mathcal{X}_F$ and **every** placement $x : V(G_m) \to X$,
  $$\mathcal{V}(x) \le \gamma\,\mathcal{E}_{G_m}(x),$$
  where $\mathcal{V}(x) = \frac{1}{n^2}\sum_{u,v} d(x_u, x_v)^2$ and $\mathcal{E}_{G_m}(x) = \frac{1}{dn}\sum_{u \sim v} d(x_u, x_v)^2$. By `Euclidean` Lemma `lem:transfer` (`ports.tex:12`), this property depends **only on the characteristic $\chi = \mathrm{char}(F)$**.
- **What Ports Would Give (`HC/Perm` Thms 12.1 & 13.1):**
  - `HC/Perm` Thm 12.1 (`model.tex:82`, `thm:batches`) & Thm `thm:stretch` (`model.tex:90`): If characteristic $\chi$ has ports, then $\mathrm{vol}((U_n^*)^{\otimes k}) > k n^{1+\delta}$ ($\Omega(N^{1+\delta})$!), climbing **strictly over** the $O(N \log N)$ expander ceiling!
  - `HC/Perm` Thm 13.1 (`compress.tex:82`, `thm:closed`, *Enumerable contraction*): **HOWEVER**, Ports in characteristic $\chi$ ALSO implies a deterministic $2^{O(s^{1-\eta})}$ contraction algorithm for **every** closed volume-$s$ tensor network over $\mathbb{F}_\chi$ (or $\mathbb{Q}$ for $\chi=0$). For $\chi = 0$ this refutes **Weak ETH** ($2^{O(n^{1-\eta})}$ for 3-SAT); for $\chi = 2$ this refutes **Weak $\oplus$-ETH** (deterministic $2^{O(n^{1-\eta})}$ parity counting `#3-SAT mod 2` / sparse $\oplus$3-SAT)!
  - *(Critical nuance verified from the literature)*: Subexponential $2^{O(n/\sqrt{\log n})} = 2^{o(n)}$ algorithms (such as the `falseeth` / `Anthropic`-style subexponential reductions) do **not** refute Weak ETH, because Weak ETH forbids a polynomial power-saving $2^{O(v^{1-\eta})}$ for fixed $\eta > 0$. `HC/Perm` Thm 13.1 achieves full $2^{O(s^{1-\eta})}$, making Ports an **extraordinarily strong algorithmic consequence**.
- **What No-Ports Gives (`HC/Perm` Thm 4.2, `entropy.tex:54`, `thm:loggraph`):** If characteristic $\chi$ has *no ports*, then on **every** $n$-vertex $d$-regular multigraph, there is a space $X \in \mathcal{X}_F$ forcing $\gamma(G, X) \ge c \frac{\log n}{\log(d+1)}$, locking static graph-placement prices to $\Theta(\log n)$ overhead and leaving only the $O(N \log N)$ regime accessible without port-based compression.

### 2.2 Why Lean's Enflo Type-2 (`CubeGadget.lean:238`) Does NOT Imply Ports: The 3-Layer Structural Gap

It is tempting to ask: *Since `CubeGadget.lean:238` already formalizes a uniform Enflo type-2 / martingale cotype-type inequality ($\kappa = 2 - \frac{1}{80 b^2}$) for spectral spaces over ANY field $K$, doesn't Pisier / Mendel–Naor nonlinear spectral calculus immediately produce ports over $\mathbb{F}_2$?*

**No.** There is a **three-layer mathematical obstruction**:

1. **Layer 1 — Enflo Type-2 & Markov Type-2 Are Already Free in Every Hadamard Space (Yet Do Not Yield Superexpanders!):**
   Every complete CAT(0) (Hadamard) space *automatically* has Enflo type $2$ with constant $1$, Markov type $2$ with constant $1$ (Ohta 2009; Mendel–Naor 2013), and metric cotype $2$ (Eskenazis–Mendel–Naor 2019, *Invent. Math.*). Yet Mendel–Naor's nonlinear spectral calculus construction of superexpanders (*IHÉS* 2014) via the Zig-Zag / balanced replacement product requires **superreflexive Banach spaces** (specifically Pisier's martingale type $p > 1$ AND **linear / affine / barycentric homogeneity** via Lafforgue 2008 / Liao 2014 strong property (T) or Pisier's $K$-convexity / complex interpolation). For general *nonlinear* CAT(0) Hadamard spaces, the existence of bounded-degree universal expanders is **Gromov / Naor's famous open problem**; indeed, **Mendel–Naor (2015, *Duke Math. J.*, Thm 1.1)** proved that *random $d$-regular graphs fail badly* as Hadamard expanders, incurring Poincaré blowup $\gamma(G_n, X) \ge c (\log_d n)^2$!
2. **Layer 2 — `Euclidean` Prop. 11.2 (`lem:ports`) Dies Precisely Because of `Euclidean` Thm 1.2 (`thm:flats`):**
   `Euclidean` Prop. 11.2 (`port-graphs.tex:56`) + Lemma `lem:grassmann-gap` (`ports-appendix.tex:43`) derives ports from a Grassmannian gap $B_m \le (m - \eta) B_1$ **ONLY under the auxiliary hypothesis that $\mathcal{X}_F$ has finite maximal flat dimension $k$** (i.e., excludes the $(k+1)$-cube $Q_{k+1} \notin \mathcal{X}_F$). Once `Euclidean` Thm 1.2 (`intro.tex:174`, `thm:flats`) establishes Euclidean flats $\mathbb{R}^d \hookrightarrow \mathcal{X}_F$ for **every** $d \ge 1$, the hypothesis of Prop. 11.2 is **falsified**!
3. **Layer 3 — Quantitative Split Between Safe CAT(0) Spaces (Trees, $\mathbb{H}^2$) and Adversarial CAT(0) Cones ($C_0(G)$):**
   Exp 1 ([exp1_ports_poincare_probe.py](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-bd82951b-6b692c9c4399854e/sketches/colab-beyond-nlogn/exp1_ports_poincare_probe.py)) + Lean Theorems 49.1–49.3 expose the exact geometric mechanism of Hadamard Poincaré failure:

   - **Metric Trees & Tree Products Are Poincaré-Safe (Theorem 49.1):** In Lean (`metric_tree_poincare_le_four_hilbert`, `metric_tree_product_poincare_le_four_hilbert`), we proved that for **any** graph $G$ and **any** finite $\ell_2$-product of centroid-rooted metric trees $T_1 \times \cdots \times T_k$,
     $$\gamma(G, T_1 \times \cdots \times T_k) \le 4\,\gamma(G, \mathbb{R}).$$
     Across all 12 benchmark graphs (cages up to $n=126$, LPS Ramanujan graphs up to $n=660$, random 3-regular expanders up to $n=128$, replacement products), $T_3$, $T_3 \times T_3$, and hyperbolic $\mathbb{H}^2$ NEVER exceed $1.006\times \gamma_{\ell_2}(G)$!
   - **Berestovskii CAT(0) Euclidean Cones Blow Up as $\Theta(g^2) = \Theta((\log n)^2)$ (Theorem 49.2):** For any $d$-regular graph $G$ of girth $g \ge 3$, its metric Euclidean cone $C_0(G)$ with link edge length $\ell = 2\pi / g$ has $\mathrm{CAT}(1)$ link (all simple cycles have length $\ge 2\pi$) and is therefore a **complete CAT(0) Hadamard space** by Berestovskii's theorem! Embedding $G$ at radius $r = 1$ forces every edge to have squared distance $4\sin^2(\pi/g) \le 4\pi^2/g^2$ while every pair at graph distance $\ge \lceil g/2\rceil$ has squared distance $4$, yielding Theorem 49.2 (`berestovskii_cone_poincare_lower_bound`):
     $$\frac{\mathcal{V}_{C_0}(G)}{\mathcal{E}_{C_0}(G)} \ge \frac{g^2}{\pi^2}\cdot \frac{|\{(u,v): d_G(u,v) \ge \lceil g/2\rceil\}|}{n^2} = \Theta(g^2).$$
     On high-girth Ramanujan cages, $\gamma_{C_0}$ climbs monotonically past $\gamma_{\ell_2}$:

| Graph | $n$ | $d$ | Girth $g$ | $\gamma_{\ell_2}$ | $\max T_3$ | $\max T_3{\times}T_3$ | $\max \mathbb{H}^2$ | $\gamma_{C_0(G)}$ | $\gamma_{C_0}/\gamma_{\ell_2}$ | Thm 49.2 LB |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `Petersen_10` | 10 | 3 | 5 | 1.500 | 1.500 | 1.315 | 1.503 | **1.871** | **1.25×** | 0.000 |
| `Heawood_14` | 14 | 3 | 6 | 1.892 | 1.901 | 1.528 | 1.892 | **2.643** | **1.40×** | 1.042 |
| `McGee_24` | 24 | 3 | 7 | 3.000 | 2.924 | 2.071 | 3.000 | **3.904** | **1.30×** | 0.414 |
| `TutteCoxeter_30` | 30 | 3 | 8 | 3.000 | 3.008 | 1.858 | 3.000 | **4.935** | **1.65×** | 1.729 |
| `Tutte12Cage_126` ($H(2)$) | 126 | 3 | 12 | 5.449 | 5.177 | 3.515 | 5.449 | **12.142** | **2.23×** | **3.705** |
| `LPS_X_5_7` | 336 | 6 | 6 | 3.000 | 2.899 | 2.214 | 3.000 | **3.845** | **1.28×** | 3.246 |
| `LPS_X_5_11` | 660 | 6 | 6 | 3.686 | 3.548 | 2.696 | 3.686 | **3.921** | **1.06×** | 3.443 |
| `ReplProd_TC30_x_K3` | 90 | 4 | 3 | 13.403 | 12.021 | 6.507 | 13.403 | 1.307 | 0.10× | 0.871 |

   Notice the crucial twist on `ReplProd_TC30_x_K3`: introducing short cycles ($g = 3$, as RVW balanced replacement products do!) kills the *single-graph* Berestovskii cone $C_0(G)$, **not** the Mendel–Naor Hadamard obstruction (because a replacement product still has bounded-degree subgraphs/cones on its macro-graph `TC30` at $g=8$, and Lafforgue-type spaces act on the replacement product's base!).

   - **Exact Grassmannian $\mathcal{G}(\mathbb{F}_2^{2m})$ Hilbert Gap (`[W4]`):** Across every Hilbert space $\ell_2$, exact spectral diagonalization of the Grassmannian adjacency ($B_1$, $\dim(U \cap V)=m-1$) vs. complementarity ($B_m$, $U \cap V = 0$) operators on $\mathcal{G}(\mathbb{F}_2^{2m})$ gives the exact closed-form ceiling:
     $$\sup_{f : \mathcal{G}(\mathbb{F}_2^{2m}) \to \ell_2} \frac{B_m(f)}{B_1(f)} = 2 - 2^{1-m} = \begin{cases} 3/2 & (m=2,\; 35\text{ subspaces}) \\ 7/4 & (m=3,\; 1395\text{ subspaces}), \end{cases}$$
     leaving a massive Hilbert gap $m - (2 - 2^{1-m}) \to m - 2$! In contrast, the non-Hilbertian square-root Grassmann metric $d(U,V) = \sqrt{\dim(U+V) - m}$ saturates $B_m / B_1 = m$ (`2.0` at $m=2$), passes `50,000/50,000` CAT(0) quadrilateral checks, and is provably **non-Hilbertian** (exact integer negative-type witness $Q = 2600 > 0$, `min_Gram_eval = -0.5`!). Thus any port obstruction over $\mathbb{F}_2$ lives strictly in the **non-Hilbertian** geometry of $\mathcal{X}_{\mathbb{F}_2}$.

   - **Exact Finite Strassen $\mathbb{F}_2$-Tensor Spectrum (`[W5]`, Theorem 49.3):** Exhaustive audit over all $6^3 = 216$ triples in $\mathrm{GL}_2(\mathbb{F}_2)^3 \cong S_3^3$ proves:
     - $\mathrm{AND}_3 \sim \mathrm{COPY}_3$ (GHZ orbit: rank $2$, subrank $2$, slice rank $2$, $|\mathrm{Stab}| = 2$, symmetric support functional $\zeta = 2.0$),
     - $\mathrm{XOR}_3 \sim W \sim W_2$ ($W$-state orbit: rank $3$, subrank $1$, slice rank $2$, $|\mathrm{Stab}| = 4$, symmetric support functional $\zeta = 3/2^{2/3} \approx 1.8899$),
     - $\mathrm{XOR}_3 \not\sim \mathrm{COPY}_3$ over $\mathbb{F}_2$ (Lean `xor3_not_gl2_f2_equiv_copy3`).
     Yet *every* currently explicit Strassen spectral point (flattening ranks, Strassen support functionals $\zeta^\theta$, quantum functionals) induces an additive / star-tree metric — bounded by $4\gamma_{\ell_2}$ via Theorem 49.1! The *only* source of non-Hilbertian curvature in $\mathcal{X}_{\mathbb{F}_2}$ is the **non-explicit Zorn's-lemma Strassen spectrum** (which contains arbitrary flats $\mathbb{R}^d$ by `thm:flats` and is blocked from having ports by Weak $\oplus$-ETH via `thm:closed`).

**Verdict on Escape Hatch (i):** **NO PORTS** over $\mathbb{F}_2$ (and $\mathbb{Q}$) is overwhelmingly supported by both complexity theory (`HC/Perm` Thm 13.1 $\Rightarrow$ refutes Weak $\oplus$-ETH) and metric geometry (Enflo type-2 $\not\Rightarrow$ Hadamard superexpanders; `thm:flats` breaks `lem:ports`; Berestovskii cones blow up as $\Theta((\log n)^2)$).

---

## 3. Escape Hatch (ii): Four Non-Metric Cycle-Sensitive Invariants on Trivalent $\mathbb{F}_2$-Tensor Networks

Could we abandon metric prices altogether and prove a super-$O(N \log N)$ lower bound on `ExistsHC` via a *non-metric* algebraic/topological invariant of the $2^m$-entry $\mathbb{F}_2$-tensor $T_f$?

Any viable invariant $\Phi(T_f)$ must pass **TWO mandatory tests** simultaneously:
- **Test A (Triple Loophole):** $\Phi(\mathrm{ExistsHC}_G)$ must strictly beat $\Phi(\mathrm{Exists2F}_G)$ and $\Phi(\mathrm{ExistsPM}_G)$ (since `Exists2F` and `ExistsPM` are in $\mathbf{P}$ via Tutte/Edmonds matching and `ExistsHC` requires global cycle connectivity).
- **Test B ($O(N \log N)$ Expander Router Test):** $\Phi$ must **NOT** already saturate on linear-size $O(N)$ or $O(N \log N)$ trivalent $\mathbb{F}_2$-tensor networks! At $m = 12$ edges (matched to `Cube_8`), we evaluate four explicit linear-size controls:
  1. `COPY3_x4` (size $4 = N/3$, **zero internal wires** — four disjoint $\mathrm{COPY}_3$ tensors),
  2. `COPY4_x3` (size $6 = N/2$, three disjoint $\mathrm{COPY}_4$ tensors),
  3. `Exp3Reg_Net_12` (size $20$ trivalent gates $= 1.7 N$, a concrete 3-regular expander network of $\mathrm{XOR}_3$ and $\mathrm{AND}_3$ gates with 12 external boundary wires),
  4. `Rand_Unif_12` (uniform random truth table — the Razborov–Rudich natural-proofs ceiling).

### 3.1 Master Benchmark Comparison at Matched Size $m = 12$ (`Cube_8` vs. Linear-Size Controls)

| Function / Control ($m = 12$) | Gate Size | Flat. $\mathbb{F}_2$ | Lovett $\mathrm{arank}_{\mathbb{F}_2}$ | `MGI_F2` Violations | `CondRk_F2` ($c=\vec{1}$) | `UncRk_F2` | 2-Adic `UncTor2` | Ext. $S_3$ $Z_R$ |
| :--- | :---: | :---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `Cube_8` — **`ExistsHC`** | target | `[7, 7, 6]` | 2.9570 | 2,712 | **7** | 8 | 0 | 4,027 |
| `Cube_8` — `Exists2F` | in $\mathbf{P}$ | `[6, 6, 6]` | 2.4902 | 3,288 | 1 | 10 | 1 | 6,133 |
| `Cube_8` — `ExistsPM` | in $\mathbf{P}$ | `[14, 14, 10]` | **6.1718** | **114,408** | 1 | 21 | 0 | **254,839** |
| `COPY3_x4` (0 internal wires!) | **$4 = N/3$** | `[16, 16, 16]` | **6.6342** | 0 | 1 | 16 | 0 | 81 |
| `COPY4_x3` (0 internal wires!) | **$6 = N/2$** | `[8, 8, 8]` | **3.3203** | **48** | 1 | 8 | 0 | 27 |
| **`Exp3Reg_Net_12`** | **$20 = 1.7N$** | `[16, 14, 14]` | **7.8249** | **197,436** | **11** | **23** | **10** | **63,276** |
| `Rand_Unif_12` (Natural ceiling) | exp | `[16, 16, 16]` | 14.9946 | 468,980 | 15 | 64 | 0 | 117,132 |

### 3.2 Candidate-by-Candidate Diagnosis

#### Candidate 1 — Tripartite Flattening, Lovett $\mathbb{F}_2$ Analytic Rank, Slice & Partition Rank: **FAILS BOTH**
- **Test A (Triple Loophole):** Fails catastrophically across graph families. On `Prism_6`, `arank`: `1.2451 (HC) < 1.6602 (2F) < 2.9053 (PM)`; on `Prism_10`, `2.4902 < 4.5654 < 12.7568`; even on `Cube_8`, `ExistsPM` (`6.1718`) more than doubles `ExistsHC` (`2.9570`).
- **Test B (Expander Router):** Fails at **sub-linear size $S = N/3$ with ZERO internal wires**! For `COPY_3^{\otimes 4}` (`m = 12`, partitioned into 4 bits per mode with one bit of each $\mathrm{COPY}_3$ in each mode), the exact 3-linear bias probability over $\mathbb{F}_2^4 \times \mathbb{F}_2^4$ is $\Pr = (3/4)^{16} = \frac{43{,}046{,}721}{4{,}294{,}967{,}296} < \frac{1}{64}$ (`arank = 6.6342`, `flat_F2 = [16, 16, 16]`), whereas `ExistsHC(Cube_8)` has exact bias $\frac{1055}{8192} > \frac{1}{8}$ (`arank = 2.9570`, witness `[W6]`). Worse still, `Exp3Reg_Net_12` ($1.7 N$ gates) hits `arank = 7.8249` ($2.65\times$ `ExistsHC`). Tripartite rank measures *parallel fan-out / tensor product multiplicity*, which is $\Omega(N)$ at constant depth!

#### Candidate 2 — Non-Abelian $\mathrm{GL}_2(\mathbb{F}_2) \cong S_3$ Gauge Loop Holonomy: **FAILS BOTH**
- **Internal Gauge = Exact Redundancy:** Inserting $g \in \mathrm{GL}_2(\mathbb{F}_2)$ and $g^{-1}$ on any internal edge leaves the contracted tensor strictly invariant (`Prism_6` 5/5 random $S_3$ gauge trials exact, witness `[W7]`).
- **Single-Edge Twist on Native $W_2$ 3-Regular Networks:** Twisting a single edge $e_0$ of a 3-regular graph with $W_2$ (degree-2) vertices by the order-3 rotation $R = \begin{pmatrix}0&1\\1&1\end{pmatrix}$ or $R^2$ simply splits the unweighted 2-factor count `#2F` into `{2-factors containing e_0}` + `{2-factors avoiding e_0}` (`Prism_6`: `4 = 3 + 1`, `Cube_8`: `9 = 6 + 3`, `Petersen_10`: `6 = 4 + 2`, `Prism_10`: `11 = 8 + 3`).
- **Why Eulerian Cycle Holonomy Does Not Lift to Circuits:** On a single-cycle Eulerian network $C_k$, inserting $R$ on one edge yields $\mathrm{Tr}(R) \equiv 1 \pmod 2$, whereas on two disjoint cycles $C_a \sqcup C_b$ it yields $\mathrm{Tr}(R)\cdot \mathrm{Tr}(I) = 2 \equiv 0 \pmod 2$. **Crucial Trap:** This detects connectedness of the *tensor-network graph itself*, NOT whether an arbitrary circuit computes a connected-cycle predicate! Any general circuit has an arbitrary expander wiring graph, and exterior $S_3$ holonomy $Z_g(T)$ fails both Test A (`Cube_8` $Z_R$: `4,027 < 6,133 < 254,839`) and Test B (`Exp3Reg_Net_12`: $Z_R = 63{,}276$, $Z_{R^2} = 346{,}929$).

#### Candidate 3 — Multi-Copy Gluing $\mathrm{Tr}(T^{\otimes 2})$ & Matchgate/Plücker Defect `MGI_F2`: **FAILS BOTH**
- **Test A (Triple Loophole):** Fails on **every** benchmark where `HC ≠ 2F`, and fails in the **wrong direction**! Because every Hamiltonian cycle is a 2-factor and every even 2-factor is a union of two perfect matchings, `ExistsHC` has *strictly smaller support* than `Exists2F` and `ExistsPM`, so it violates **strictly fewer** weight-4 Matchgate/Plücker identities (`Prism_6`: `180 < 276 < 5,928`; `Cube_8`: `2,712 < 3,288 < 114,408`; `Prism_10`: `7,020 < 13,260 < 904,620`). Even on the exact subgraph indicators (`IsHC`, `Is2F`, `IsPM`), `IsHC` has **0** MGI violations on `Prism_6`, `Cube_8`, and `Prism_10`, while `Is2F` and `IsPM` have `12`, `48`, and `60` respectively (witness `[W8]`)!
- **Test B (Expander Router):** Fails at size $S = N/2$ (`COPY_4^{\otimes 3}` has `MGI_F2 = 48 > 0`, because $\mathrm{COPY}_4$ itself is non-matchgate!) and explodes by **$72.8\times$** at linear size $S = 1.7 N$ (`Exp3Reg_Net_12`: `197,436` violations vs `Cube_8 ExistsHC`: `2,712`).

#### Candidate 4 — Conditioned Crossing-Cut Rank & 2-Adic SNF Torsion (Wave 30C Lift): **PARTIAL PASS ON TEST A, KILLED BY TEST B**
- **Test A (Triple Loophole — Sharp Even/Odd Split!):** Fixing the crossing cut edges $C$ to all-ones (`c = 1...1`) isolates whether left-half and right-half path pairings fuse into a single global cycle rather than disconnected loops (the exact Wave 30C Catalan/crossing-matching mechanism!). On **even halves** (`Cube_8`, $4+4$ vertices, 4 crossing edges), this achieves a **clean 7-to-1 separation**:
  - `ExistsHC(Cube_8)`: `CondRk_F2 = 7` (and asymptotically $\binom{2k-2}{k-1}$ on $H_k$!),
  - `Exists2F(Cube_8)`: `CondRk_F2 = 1` (each half independently forms a 4-cycle!),
  - `ExistsPM(Cube_8)`: `CondRk_F2 = 1` (each half independently has a perfect matching!).
  However, on **odd halves** (`Prism_10`, $5+5$ vertices; `Petersen_10`), an odd vertex half cannot form an independent 2-factor without crossing, so `Exists2F` also inherits crossing constraints and **beats** `ExistsHC` (`Prism_10`: `5 < 11`; `Petersen_10`: `0 < 7`).
- **Test B (Expander Router — KILLED AT $S = O(N)$!):** Even restricting to even-half cuts where Candidate 4 beats `Exists2F` and `ExistsPM`, **a single linear-size 3-regular expander defeats BOTH conditioned $\mathbb{F}_2$ cut rank AND 2-adic SNF torsion simultaneously**:
  - `Exp3Reg_Net_12` ($20$ gates $= 1.7 N$) achieves `CondRk_F2 = 11 > 7` AND `uncond_tor2 = 10` (vs `Cube_8 ExistsHC` `0`)!
  - Worse, exhaustive enumeration over **ALL** balanced bipartitions of concrete 3-regular expanders proves that no "adversarial cut choice" can rescue cut rank:
    - `3RegExp_N12` ($12$ vertices, $18$ edges): **minimum** balanced cut across ALL $\binom{12}{6}/2 = 462$ bipartitions is **`6 = 0.50 N`** (witness `[W9]`).
    - `3RegExp_N16` ($16$ vertices, $24$ edges): **minimum** balanced cut across ALL $\binom{16}{8}/2 = 6{,}435$ bipartitions is **`6 = 0.375 N`**.
  Because a linear-size 3-regular expander carries $\Omega(N)$ crossing wires across **every** balanced cut simultaneously, the maximum rank supported by an $O(N)$-gate network across every cut is $2^{\Omega(N)}$ — matching the full truth-table ceiling and capping *every* cut-rank / SNF-torsion lower bound at $\Omega(N)$!

---

## 4. Unifying Diagnosis: The Exact Boundary Between Static Invariants and Beyond-$O(N \log N)$ Lower Bounds

Putting Mission Part 1 and Mission Part 2 together yields a razor-sharp architectural map of why $O(N \log N)$ is a genuine wall for static trivalent-network invariants:

1. **Static Cut / Algebraic Invariants (Candidates 1–4) Die at $\Omega(N)$:** A single $O(N)$-gate 3-regular expander network simultaneously has $\Omega(N)$ wire-cut across every balanced bipartition, full tripartite rank, huge Plücker defect, and nontrivial 2-adic torsion. Any invariant bounded only by the cut-width of a partition or local algebraic rank saturates at $O(N)$ gates.
2. **Global Metric Prices (Family 379 `Euclidean` + Theorem 45.2(a)) Climb to $O(N \log N)$ — and Stop There:** Unlike single-cut invariants, a metric price sums over *all* edges simultaneously against an all-to-all demand graph. This beats $O(N)$ expanders (which have diameter $\Theta(\log N)$ and congestion $\Theta(\log N)$, not $O(1)$!), reaching $\Omega(N \log^\eta N)$ if a metric gap exists — **but stops dead at $O(N \log N)$** because an $O(N \log N)$-gate Benes / butterfly / expander router achieves all-to-all congestion $\kappa \le 1$ (Theorem 45.2(a), `universal_expander_ceiling_at_cong_le_one`).
3. **Why `HC/Perm` Thm 12.1 Breaks $O(N \log N)$ — and Its Exact Cost:** Family 379's ONLY mechanism that exceeds $O(N \log N)$ is **not** a static invariant at all; it is *algorithmic compression + diagonalization* via **Ports** (`HC/Perm` Thm 12.1 & Thm 13.1), which requires uniform nonlinear Poincaré constants $\gamma(G_m, X) \le \gamma < \infty$ across all $X \in \mathcal{X}_F$. That route is inextricably coupled to refuting **Weak $\oplus$-ETH** ($\chi = 2$) / **Weak ETH** ($\chi = 0$).

**What Remains Open (Honest Research Frontier):**
- **Sub-$O(N \log N)$ superlinear Boolean circuit lower bounds ($\Omega(N (\log N)^\eta)$):** Still *alive* under No-Ports via `BitTensorGauge.lean` + Theorem 45.3 (`boolCircuit_distinctness_superlinear`, `boolCircuit_3sum_superlinear`, `boolCircuit_kDistinct_superlinear`) — **provided** a genuine $\Omega(N (\log N)^\eta)$ lower bound on `ManyListDistinct` over $\mathbb{F}_2$ is established in the No-Ports regime (note that Wave 35A / 36C proved the *bridge* from `HasManyListDistinctLowerBound (ZMod 2)` to unrestricted `BoolCircuit`, while proving `HasManyListDistinctLowerBound (ZMod 2)` itself remains open!).
- **Super-$O(N \log N)$ lower bounds ($\Omega(N^{1+\delta})$) without refuting Weak $\oplus$-ETH:** Requires an invariant that is **simultaneously** (a) sensitive to *multicommodity routing congestion* (to beat $O(N)$ expanders, unlike Candidates 1–4) AND (b) **NOT** bounded by the sum of edge distances in any metric space (to escape Theorem 45.2(a)'s $O(N \log N)$ butterfly/expander-router ceiling). No static invariant tested here satisfies both (a) and (b).

---

## 5. Artifact & Verification Index

- **Lean 4.36.0 Module (0 `sorry`, 0 warnings, 29 public theorems, standard axioms only):** [RhoFloor/Cat0TrivalentTransfers.lean](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-bd82951b-6b692c9c4399854e/RhoFloor/Cat0TrivalentTransfers.lean)
- **Full Verbatim Telemetry, Proofs & Axiom Audit:** [sketches/beyond-nlogn-results.md](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-bd82951b-6b692c9c4399854e/sketches/beyond-nlogn-results.md)
- **Experiment 1 Script (Ports / CAT(0) Poincaré / Grassmannian / $\mathbb{F}_2$ Strassen Spectrum):** [exp1_ports_poincare_probe.py](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-bd82951b-6b692c9c4399854e/sketches/colab-beyond-nlogn/exp1_ports_poincare_probe.py)
- **Experiment 2 Script (Four Non-Metric Cycle-Sensitive Invariants + Expander Router Controls):** [exp2_nonmetric_cycle_invariants.py](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-bd82951b-6b692c9c4399854e/sketches/colab-beyond-nlogn/exp2_nonmetric_cycle_invariants.py)
- **Compact Telemetry Bundle (`144,266 B < 500 KB`):** [results.json](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-bd82951b-6b692c9c4399854e/sketches/colab-beyond-nlogn/results.json)
- **Pure-Stdlib Zero-Float Exact Verifier (`10/10 PASS`):** [verify_exact_witnesses.py](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-bd82951b-6b692c9c4399854e/sketches/colab-beyond-nlogn/verify_exact_witnesses.py)
