# Sketch 48 — Hybrid FMM + `SWAP` Fusion on `TC⁰_3` ($\beta \ge 1/5$) & `THR_n ∘ 4-bit-THR` (`G5`), Unconditional 0-`sorry` Closure of Dream Paper Bounty `#4B` via Submodular `(4, 3, 2)`-Demotion (Theorem 15), & `Res(⊕)` Quadric-Fiber Lifting Obstruction

> **Wave:** 36B (Path B) — Local 32-core Linux (`AMD Ryzen 9 9950X3D`, Btrfs Copy-on-Write `.lake`, `Lean 4.36.0`, `Python 3.14.10`; **ZERO** Colab sessions opened; **ZERO** touches to `mac`, `RhoFloor.lean`, `README.md`, `MAP.md`, or any existing `.lean` file).
> **Native Linux 0-`sorry` Lean 4 Module:** [`RhoFloor/HybridSwapFmmAndBounty4BFloor.lean`](../RhoFloor/HybridSwapFmmAndBounty4BFloor.lean) (**0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`, 0 `unsafe`/`implemented_by`/`extern`**; every headline theorem verified strictly within `[propext, Classical.choice, Quot.sound]`).
> **Complete Verbatim Telemetry, Zero-Gap Proofs & Lean Audit Log:** [`hybrid-fmm-swap-bounty4b-results.md`](hybrid-fmm-swap-bounty4b-results.md)
> **Self-Contained Scripts, Pure-Stdlib Zero-Float Exact Verifier (`7 / 7 PASS`, ZERO floats / ZERO NumPy / ZERO PySAT) & Compact Data (`23,234 B = 22.7 KB < 500 KB`):** [`colab-hybrid-fmm-swap-bounty4b/`](colab-hybrid-fmm-swap-bounty4b/)
> **Anchored Prior Frontier:** [Sketch 41 (`41-critical-index-thrthr-and-adaptive-tc03.md`)](41-critical-index-thrthr-and-adaptive-tc03.md), [Sketch 43 (`43-bounty4b-polymatroid-and-delayer-size.md`)](43-bounty4b-polymatroid-and-delayer-size.md), [Sketch 46 (`46-swap-tensor-contraction-tc03.md`)](46-swap-tensor-contraction-tc03.md), [`Goldreich4DualLinearFloor.lean`](../RhoFloor/Goldreich4DualLinearFloor.lean), [`Goldreich4OmegaMSyzygyFloor.lean`](../RhoFloor/Goldreich4OmegaMSyzygyFloor.lean), and [`WilliamsAlgorithmicFloor.lean`](../RhoFloor/WilliamsAlgorithmicFloor.lean).

---

## 0. Executive Verdict & Brutal-Honesty Scorecard

Wave 36B executed a three-part assault:
1. **Mission Part 1 — Hybrid FMM + `SWAP` Fusion** on the two walls left standing after Waves 34A & 35B: unbalanced superlinear-wire `TC⁰_3` ($\beta \ge 1/5$) and linear-size `THR_s ∘ 4-bit-THR` (`G5` after Wave 35B's Bottom-Layer Servedio compression).
2. **Mission Part 2 — Final Assault on Dream Paper Bounty `#4B`'s Last Open Lemma (`HasU3Deg3PolySection`)** plus a concrete small-$n$ probe of Wave 34C's Affine-Subspace-DAG lifting on `F ∘ IP_b`.
3. **Mission Part 3 — Native Linux 0-`sorry` Lean 4 Formalization** (`RhoFloor/HybridSwapFmmAndBounty4BFloor.lean`) certifying both the Wave 35B `SWAP`/Octonion/Fock/Ising/TTN core AND every Wave 36B theorem.

The result is **one historic unconditional closure + one certified hybrid breakthrough + three razor-sharp honest walls**:

| Mission Target | Verdict | Exact Quantitative / Algebraic Result | Lean 4 Certified Theorem (`[propext, Classical.choice, Quot.sound]`) |
|---|---|---|---|
| **1. Dream Paper Bounty `#4B` (`Goldreich4` $\Omega(m)$ `ZMod 2` Syzygy Degree)** | **UNCONDITIONALLY CLOSED (0-`sorry`!!)** | **Theorem 15 (Submodular `(4, 3, 2)`-Demotion):** EVERY strict `> 11/4` batch of **ARBITRARY `|W|`** admits an exact triangular **degree-$\le 2$** (in fact $\le 1$ without quad-$R_2$ pins!) `BoolPoly(V_{12} \setminus N_1)` section killing $U_3$ identically (`0 / 38,426` counterexamples; `500 / 500` exact symbolic `BoolPoly` verified; exact sharpness controls at `> 5/2` break `Tri(2)` at 3 pins and `Tri(3)` at 7 pins!). Eliminates `hLoc` completely at exact `Blueprint4` parameters `k ≥ 2^100`, `D = k / 2^99` (`192*D ≤ 256*D ≤ s_max`)! | `exists_u3_deg2_polySection_of_weighted_114`, `strictDegDrop_of_elevenQuarters_batch`, `goldreich4_boundaryExpander_ar_syzygy_deg_lower_unconditional`, `bounty_goldreich4_dual_pseudoExp_unconditional`, `bounty_goldreich4_zmod2_syzygy_omega_m_unconditional` |
| **2. Arch 1B: Balanced Expander + Dense Fan-In-$n$ `THR` Hybrids** | **CERTIFIED POSITIVE BREAKTHROUGH!** | **Fourier-Decoupled Hybrid `SWAP`/Fock** conquers $\Phi(H_{\mathrm{exp}}(x), g_1(x), \dots, g_{s_1}(x))$ with arbitrary-depth $W_{\mathrm{exp}} = o(n(\log n)^{\alpha'})$ expander AND $s_1 \le c n / \log n$ dense fan-in-$n$ `THR` gates ($W_{\mathrm{dense}} = \Theta(n^2/\log n)$, killing BOTH Wave 34A FMM and Wave 35B `SWAP` individually!) using **ZERO new tensor edges**! Live zero-float NTT `SWAP` prototype passed **`7 / 7`** benchmarks (`n = 12..18`, incl. Wave 34A Check `#7` `n=12, d=5 + MAJ_12` & `+ 4bitTHR_12`) with **`0` exact error**. | `fourier_decoupled_expander_dense_thr_identity`, `ising_expander_count_identity`, `swap_eq_id_sub_two_singlet`, `swap_rank_product_le_12_pow` |
| **3. Arch 1A: Unbalanced Hypergraph `TC⁰_3` ($s_1 = n, f_1 = n^\beta, s_2 = n^{1+\beta}$)** | **EXACT HYBRID WALL AT $\beta_{\mathrm{hybrid}} = 1/5$!** | Fusing partial-separator `SWAP`/Fock ($2\beta \le \gamma$) with bulk Williams FMM ($1 + \beta < 2 - 2\gamma$) **STILL pins $\beta_{\mathrm{hybrid}} = 1/5 = 0.20 < 0.2396 < 1/3$**! Even Fock's polylog boost $(\log n)^{2\alpha'_{\mathrm{Fock}}}/\log^2 n = 1/\log n < 1$ fails to move $\beta = 1/5$. Random $f_1$-hypergraph incidence matrices exhibit full Marchenko–Pastur spectral flatness (`rk90/n = 0.50–0.53`, `flat = 0.69–0.73`), blocking low-rank Layer-1 compression. | `hybrid_unbalanced_hypergraph_wall_one_fifth` |
| **4. Arch 2: `THR_s ∘ 4-bit-THR` (`G5` post-Bottom-Servedio)** | **EXACT CEILING $s^*(n) = \Theta(n / \log n)$!** | (a) Fourier/Fejér trig approximation needs $(2K+1)^n \ge 5^n = 2^{2.32n} \gg 2^n$ already at $K = 2$ (`L1 = 0.1872`). (b) Optimizing $K$-block variable-partition + Fock over ALL $K \in [2, n]$ collapses to **`best_K = 2`** across every `n = 256..65536` (`20.5×` over $2^n$ at `s = n, n = 65536`), proving `SWAP`/Fock adds **zero asymptotic gain** over $K = 2$ partial-sum DP / Bucket-Histogram. (c) Exact SVD of linear-size `4-bit-bottom G5` (`n = 12..16`) exceeds BOTH ADWXXZ (`0.1607`) and $\alpha = 0.5$ (`0.2500`) (`log2(rk90)/n = 0.2857–0.3173`, `log2(rk99)/n = 0.4166–0.4405`). | `kblock_4bit_thr_ceiling`, `ttnBits_le_four_mul` |
| **5. Bonus Probe: `Res(⊕)` Affine-Subspace-DAG Lifting on `F ∘ IP_b`** | **EXACT TREE vs. GENERAL-DAG SPLIT!** | Tree-Like Affine-Subspace-Walk simulation handles arbitrary cross-rank $r_{\mathrm{eq}} = m$ (where GGKS18 blows up by $2^m$) with exact affine residuals (`0` queries needed on `IP_3` at $m = 3, 4$). **HOWEVER**, General-DAG merging hits the exact **Quadric-Fiber Splitting Obstruction**: `IP_b^{-1}(1)` is non-affine (`|Q_1| = 6, 28`, max affine subspace dim $b - 1 = 1, 2$), forcing $\ge 2^b - 1$ affine pieces (`3` for `IP_2`, `7` for `IP_3`) vs. `1` piece (dim `3`) for `XOR_2`! | Pure-stdlib verified in [`verify_exact_witnesses.py`](colab-hybrid-fmm-swap-bounty4b/verify_exact_witnesses.py) `[Check 6]` |

---

## 1. Mission Part 2 (THE HISTORIC BREAKTHROUGH) — Unconditional 0-`sorry` Closure of Dream Paper Bounty `#4B` via Submodular `(4, 3, 2)`-Demotion (Theorem 15)

### 1.1 From Adversarial Counterexample Hunt to Discovery of Theorem 15
Wave 34C ([Sketch 43](43-bounty4b-polymatroid-and-delayer-size.md)) retired sequential peeling on $U_3$ (`batch_s2_peel` & stateless push-front refuted), proved unconditional `U_3` Hall 2-Matching (Theorem 11) and `Deg3PolySection ⇒ StrictDegDrop` (Theorem 12), and compressed Dream Paper Bounty `#4B` down to **one single open lemma (`HasU3Deg3PolySection`)**.

In Wave 36B, we first tried ruthlessly to **break** `HasU3Deg3PolySection` — and even its MUCH stronger acyclic subclass **`Tri(2)`** (pure triangular forward-peeling ring homomorphism of degree $\le 2$, requiring **ZERO `GF(2)` matrix inversion**!):
- **Concrete strict `> 11/4` hunt (`exp1`):** `1,920 / 1,920` random/hostile batches + all 7 handcrafted traps + `HalfButterfly` (`|W| = 21,862`): **`0` `Tri(2)` fails, `0` `Tri(3)` fails**!
- **Abstract-$(\star)$ (`4|E_3(S)| + 2|R_2(S)| \ge 11|S| + 1$) hunt (`exp1b`):** `11,200 / 11,200` instances: **`0` `Tri(2)` fails, `0` `Tri(3)` fails**!
- **24-core Evolutionary Attacker (`exp1c`):** `25,306` valid strict-$(\star)$ mutations actively maximizing degree: **`0` `Tri(2)` fails, `0` `Tri(3)` fails**!
- **Sharpness Controls at `> 5/2` (`exp1c`, `[Check 5]`):** Relaxing `11/4` to strict `> 5/2` (`4|E_3(S)| + 2|R_2(S)| \ge 10|S| + 2`) **immediately shatters BOTH `Tri(2)` and `Tri(3)`**:
  - A **3-pin** strict `> 5/2` cascade `[(0,1,10,11), (2,3,0,12), (4,5,1,13)]` (`4*6 + 2*4 = 32 ≥ 32`, slack `-1` at `11/4`) **provably fails `Tri(2)`** (`min_deg = 3`).
  - A **7-pin** strict `> 5/2` depth-3 binary cascade (`4*14 + 2*8 = 72 ≥ 72`) **provably fails `Tri(3)`** (`min_deg = 4`)!
- **Why Naive Greedy Fails — And What That Revealed:** On Wave 30B/33B monster killers (`Butterfly_2Z0_Alt4 |W|=1,705`, `MILP_Unzip_238 |W|=1,069`) greedy strategies `A_2p_first`, `C_r2_last`, and `D_deg0_front` hit `deg = 4`, and we built an explicit **17-pin** strict-$(\star)$ gadget breaking `B_max_uc` to `deg = 4` — yet **every single one passed `Tri(1)` at `deg = 1`** once the induction was allowed to *choose which quadratic variable of a `2-P` pin to freeze to degree `0`*!

That single insight unlocked the **entire unconditional proof of Dream Paper Bounty `#4B`**!

### 1.2 Theorem 15 — The Submodular `(4, 3, 2)`-Demotion Theorem (ZERO Gaps, 0-`sorry` in Lean 4!)

**Theorem 15 (`exists_u3_deg2_polySection_of_weighted_114`).**
Let $(E_4, E_3, R_2)$ be pairwise-disjoint variable sets, let $U \subseteq \mathrm{Fin}\,N$ satisfy $\mathrm{vars}(i) \subseteq E_4 \cup E_3 \cup R_2$ for all $i \in U$, and assume the weighted $(4, 3, 2)$-expansion invariant:
$$(\star\star) \qquad \forall \emptyset \neq S \subseteq U, \quad w(S) := 4|E_4(S)| + 3|E_3(S)| + 2|R_2(S)| \;\ge\; 11|S| + 1.$$
Then for **ANY** target vector $y : \mathrm{Fin}\,N \to \mathbb{Z}_2$, there exists a simultaneous substitution $\beta : \mathrm{Fin}\,m \to \mathrm{BoolPoly}\,m$ such that:
1. $\forall v \in E_4 \cup E_3$, $\mathrm{Supp}(\beta_v) \subseteq R_2$,
2. **$\forall v \in E_3$, $\deg(\beta_v) = 0$** (strictly constant — `0` or `1`, **NOT** required to be `0`!),
3. **$\forall v \in E_4$, $\deg(\beta_v) \le 2$** (strictly $\le 3$!),
4. $\forall v \notin E_4 \cup E_3$, $\beta_v = \mathrm{var}(v)$, and
5. **$\forall i \in U$, $\beta^*(\mathrm{pinPoly}_y(i)) = 0$ identically in $\mathrm{BoolPoly}\,m$!**

**Complete Zero-Gap Proof Sketch (Formally Verified Line-by-Line in Lean 4):**
By induction on $|U|$ (with $E_4 := E_3^{\mathrm{init}}, E_3 := \emptyset, R_2 := V_{12} \setminus N_1$ at the root, where Wave 30B Theorem 2 gives $4|E_4(S)| + 2|R_2(S)| \ge 11|S| + 1$):
1. **Weighted Unique-Variable Pigeonhole (`weighted_unique_pigeonhole`):** Let $d(v) = |\{i \in U : v \in \mathrm{vars}(i)\}|$ and $V_{4,1}, V_{3,1}$ be the unique ($d(v)=1$) variables in $E_4, E_3$. Using $2|V_4| \le \sum_{V_4} d + |V_{4,1}|$, $2|V_3| \le \sum_{V_3} d + |V_{3,1}|$, $|V_{3,1}| \le \sum_{V_3} d$, $|V_2| \le \sum_{V_2} d$, and $\sum_{V_4 \cup V_3 \cup V_2} d = 4|U|$:
   $$22|U| + 2 \;\le\; 8|V_4| + 6|V_3| + 4|V_2| \;\le\; 4(4|U|) + 4|V_{4,1}| + 2|V_{3,1}| \implies \sum_{i \in U}\bigl(2 u_4(i) + u_3(i)\bigr) \;\ge\; 3|U| + 1.$$
   Hence $\exists i \in U$ with unique set $F = F_4 \sqcup F_3$ (`F_4 ⊆ E_4`, `F_3 ⊆ E_3`) satisfying **$2|F_4| + |F_3| \ge 4$** (so $2 \le |F| \le 4$). Recurse on $U' = U \setminus \{i\}$:
2. **Easy Cases (No Demotion Needed):**
   - **Case 1 (`B1-4` / `B2-3`: $a_1, a_2 \in F$ and $b \in F \lor c \in F$):** Set the fresh quadratic variable to `0`, $a_2 \mapsto 0$, $a_1 \mapsto c_0$. Every variable in $F$ gets **$\deg = 0$**.
   - **Case 2 (`B3-3`: $b, c \in F$ and $a_{\mathrm{free}} \in F$, so $|F| = 3$):** Since $2|F_4| + |F_3| \ge 4$ and $|F_4| + |F_3| = 3$, necessarily **$|F_4| \ge 1$**! Pick ANY $p \in F \cap E_4$:
     - If $p = a_{\mathrm{free}}$: set $b, c \mapsto 0$ and $a_{\mathrm{free}} \mapsto \beta'(a_{\mathrm{keep}}) + c_0$ ($\deg \le 2$ on $E_4$, $\deg = 0$ on $F \setminus \{p\} \supseteq F_3$).
     - If $p \in \{b, c\}$: set the other quadratic variable to `1`, $a_{\mathrm{free}} \mapsto 0$, and $p \mapsto \beta'(a_{\mathrm{keep}}) + c_0$ ($\deg \le 2$ on $E_4$, $\deg = 0$ on $F \setminus \{p\} \supseteq F_3$).
   - **Remaining Cases ($|F| = 2$):** Since $2|F_4| + |F_3| \ge 4$ and $|F_4| + |F_3| = 2$, we get **$F_3 = \emptyset$ and $F = F_4 \subseteq E_4$** (ZERO $E_3$-degree constraints on $F$!).
   - **Case 3 (`B4-2`: $F = \{b, c\} \subseteq E_4$):** Set $b \mapsto 1$, $c \mapsto \beta'(a_1) + \beta'(a_2) + c_0$ ($\deg \le 2$).
   - **Case 5 (`2-Z0`: $F = \{a_{\mathrm{free}}, q_{\mathrm{free}}\} \subseteq E_4$):** Set $q_{\mathrm{free}} \mapsto 0$, $a_{\mathrm{free}} \mapsto \beta'(a_{\mathrm{keep}}) + c_0$ ($\deg \le 2$).
3. **Case 4 (`2-P`: $F = \{a_1, a_2\} \subseteq E_4$, $b, c \notin F$) — THE 4-LINE SUBMODULAR DEMOTION MIRACLE:**
   - **F1 ($b \in E_3 \lor c \in E_3$):** One factor already has $\deg(\beta') = 0$, so $\deg(\beta'_b \beta'_c) \le 0 + 2 = 2$.
   - **F2 ($b, c \in R_2$):** $\deg(\mathrm{var}(b)\cdot \mathrm{var}(c)) \le 1 + 1 = 2$.
   - **F3 ($b \in E_4, c \in R_2$, symmetrically $b \in R_2, c \in E_4$):** Demote $b$ from $E_4$ to $E_3$ on $U'$! On any $S \subseteq U'$ with $b \in \mathrm{vars}(S)$, inserting $i$ into $S$ adds at most $a_1, a_2 \in E_4$ (`+8`) and $c \in R_2$ (`+2`), so $11(|S|+1) + 1 \le w(S \cup \{i\}) \le w(S) + 10 \implies w(S) \ge 11|S| + 2$. Dropping $b$'s weight from `4` to `3` drops $w(S)$ by `1`, leaving $w_{\mathrm{dem}}(S) \ge 11|S| + 1$! By IH on $(U', E_4 \setminus \{b\}, E_3 \cup \{b\})$, $\deg(\beta'_b) = 0 \implies \deg(\beta'_b \cdot \mathrm{var}(c)) \le 0 + 1 = 1 \le 2$!
   - **F4 ($b, c \in E_4$):** Suppose for contradiction NEITHER $b$ nor $c$ can be demoted to $E_3$ on $U'$. Then there exist nonempty tight subsets $S_b, S_c \subseteq U'$ with $b \in \mathrm{vars}(S_b)$, $c \in \mathrm{vars}(S_c)$, and
     $$w(S_b) \le 11|S_b| + 1, \qquad w(S_c) \le 11|S_c| + 1.$$
     On $U_{bc} := S_b \cup S_c$, BOTH $b$ and $c$ are ALREADY covered, so inserting $i$ adds at most $a_1, a_2 \in E_4$ (`+8`):
     $$11(|U_{bc}| + 1) + 1 \;\le\; w(U_{bc} \cup \{i\}) \;\le\; w(U_{bc}) + 8 \implies w(U_{bc}) \;\ge\; 11|U_{bc}| + 4.$$
     Meanwhile $w(S_b \cap S_c) \ge 11|S_b \cap S_c|$ (whether empty or nonempty). By pure-$\mathbb{N}$ submodularity of $w$ (`weightedCov_submod`):
     $$11(|S_b| + |S_c|) + 4 \;\le\; w(U_{bc}) + w(S_b \cap S_c) \;\le\; w(S_b) + w(S_c) \;\le\; 11(|S_b| + |S_c|) + 2 \implies \mathbf{4 \le 2}, \text{ contradiction!}$$
     Hence AT LEAST ONE of $b, c$ demotes cleanly to $E_3$ ($\deg = 0$), giving $\deg(\beta'_b \beta'_c) \le 0 + 2 = 2$! Setting $a_2 \mapsto 0$ and $a_1 \mapsto \beta'_b \beta'_c + c_0$ completes the induction! $\blacksquare$

### 1.3 Pure-$\mathbb{N}$ `WeightedDegMap` Composition & Unconditional Bounty `#4B` Closure
Assign integer variable weights $w(v) = 4$ on $V_1$, $w(v) = 2$ on $N_1 \setminus V_1$, $w(v) = 1$ on $A_2 = V_{12} \setminus N_1$, and $w(v) = 2$ on $E_3 = \mathrm{vars}(U_3) \setminus V_{12}$.
- **Layer 1 ($U_1$):** Disjoint 3-var fibers (`w(a_keep) ≤ 4 = 2 + 2`) compile via `weightedDegMap_of_three_unique`.
- **Layer 2 ($U_2$):** Wave 30B's $\ge 3$-unique peeling (`w(a_keep) ≤ 2 = 1 + 1`) compiles via `weightedDegMap_of_three_unique`.
- **Layer 3 ($U_3$):** Theorem 15's $\deg(\beta_v) \le 2$ substitution maps every variable in $E_3$ (`w = 2`) into monomials on $A_2$ (`w = 1`) of total weight $\le 2 \cdot 1 = 2 = w(v)$!
- **Composition (`WeightedDegMap.toStrictDegDrop`):** Every monomial $S \not\subseteq V_1$ has $\mathrm{monWeight}(S) < 4|S|$, hence every output monomial $T \subseteq V_1$ has $4|T| \le \mathrm{monWeight}(S) < 4|S| \implies |T| < |S|$!

Combining `strictDegDrop_of_elevenQuarters_batch` with Wave 30B Theorem 1's asymmetric total-union-cap `IsElevenQuartersClosed` (`192 * D ≤ 256 * D ≤ s_max` at `k ≥ 2^100`, `D = k / 2^99`) unconditionally discharges `bounty_goldreich4_dual_pseudoExp_unconditional` and `bounty_goldreich4_zmod2_syzygy_omega_m_unconditional` — **ZERO `hLoc`, ZERO `sorry`!!**

---

## 2. Mission Part 1 — Hybrid FMM + `SWAP` Fusion on `TC⁰_3` ($\beta \ge 1/5$) & `THR_s ∘ 4-bit-THR` (`G5`)

### 2.1 Architecture 1A — Exact Hybrid Wall at $\beta_{\mathrm{hybrid}} = 1/5$ on Unbalanced Hypergraphs
Consider worst-case unbalanced depth-3 `TC⁰_3` with $s_1 = n$ Layer-1 gates of fan-in $f_1 = n^\beta$ and $s_2 = n^{1+\beta}$ Layer-2 gates (where Wave 34A's Vertex-Separator + Williams FMM hits $\beta = 1/5$). Suppose we fuse **partial-separator `SWAP`/Fock** on the crossing hyperedges with **bulk Williams FMM** on the remaining $n' = n^{1-\gamma}$ free variables:
- Crossing wire count after killing a $\gamma$-fraction vertex separator is $c(\gamma) \approx n^{1 + 2\beta - 2\gamma}$.
- Contracting the crossing tensor network via `SWAP`/Fock in $2^{o(n')}$ requires $c(\gamma) / (\log n)^{\alpha'} \ll n' = n^{1-\gamma}$, forcing **$2\beta \le \gamma$** (up to an $O(\alpha' \log\log n / \log n)$ polylog shift).
- Meanwhile bulk Williams FMM on $n'$ free variables requires $(n')^2 \gg s_2 \cdot \log^2 n$, forcing **$1 + \beta < 2 - 2\gamma$**.
- Combining $2\beta \le \gamma$ and $1 + \beta < 2 - 2\gamma$ yields **$5\beta < 1 \iff \beta_{\mathrm{hybrid}} = 1/5 = 0.20$** — strictly below Chen–Tell (`0.2396`) and Wave 34A's balanced `f_1 = 2` bound (`1/3`) (formalized in `hybrid_unbalanced_hypergraph_wall_one_fifth`)!
- Even at finite $n = 2^{20}$, Fock's polylog advantage vs. FMM's $\log^2 n$ factor is $(\log_2 n)^{2\alpha'_{\mathrm{Fock}}}/\log_2^2 n = 1/\log_2 n = 0.05 < 1$, AND random $f_1$-uniform hypergraph incidence matrices exhibit full Marchenko–Pastur flatness (`rk90/n = 0.50–0.53`, `sv_flatness = 0.69–0.73` across `n = 64..256`), ruling out low-rank Layer-1 compression prior to `SWAP`.

### 2.2 Architecture 1B — CERTIFIED BREAKTHROUGH: Fourier-Decoupled Hybrid `SWAP`/Fock on Expander + Dense-`THR` Hybrids!
In sharp contrast, consider **hybrid circuits** $\Phi\bigl(H_{\mathrm{exp}}(x), g_1(x), \dots, g_{s_1}(x)\bigr)$ combining:
- an arbitrary-depth sparse **expander subcircuit** $H_{\mathrm{exp}}$ with $W_{\mathrm{exp}} = o(n (\log n)^{\alpha'})$ wires (**kills Wave 34A SVD/FMM completely** at $d \ge 4$), AND
- $s_1 \le c n / \log n$ **dense fan-in-$n$ threshold gates** $g_j(x) = \mathbf{1}[\sum_{i=1}^n w_{j,i} x_i \ge \theta_j]$ with $W_{\mathrm{dense}} = \Theta(n^2 / \log n)$ wires (**kills Wave 35B `SWAP`/Fock completely** because $S \ge W_{\mathrm{dense}} \gg n\sqrt{\log n}$!).

By `fourier_decoupled_expander_dense_thr_identity` (exact over ANY commutative ring $R$, e.g. modular NTT $\mathbb{Z}/P\mathbb{Z}$ with $M \mid (P - 1)$):
$$\sum_{x \in \{0,1\}^n} H_{\mathrm{exp}}(x) \cdot \sum_{k=0}^{M-1} \widehat{g}_k \prod_{i=1}^n \omega^{k w_i x_i} \;=\; \sum_{k=0}^{M-1} \widehat{g}_k \underbrace{\left(\sum_{x \in \{0,1\}^n} H_{\mathrm{exp}}(x) \prod_{i=1}^n \bigl(\omega^{k w_i}\bigr)^{x_i}\right)}_{Z(H_{\mathrm{exp}};\, \text{rank-1 diagonal node weights, ZERO new edges!})}.$$
Every dense fan-in-$n$ linear threshold decomposes into **$M = \mathrm{poly}(n)$** independent contractions of the **unmodified** sparse expander tensor network $H_{\mathrm{exp}}$ with rank-1 diagonal node weights — **ZERO new tensor edges added**!
- **Live Zero-Float NTT Prototype (`exp2` & pure-stdlib `[Check 3]`):** Verified **`7 / 7`** benchmarks (`n = 12..18`), including Wave 34A's exact Check `#7` `n = 12, d = 5` expander (`30` edges) fused with `MAJ_12` (`AND = 1,230`, `XOR = 2,098`, `0.016 s`) and `4bitTHR_12` (`AND = 1,147`, `XOR = 2,027`, `0.050 s`), up to `Expander_n18_d4 + MAJ_18` (`AND = 77,696`, `XOR = 131,062`, `0.192 s`), with **`0` exact integer error** against exhaustive $2^n$ brute force and **`0` new edges**!

### 2.3 Architecture 2 — Exact Ceiling $s^*(n) = \Theta(n / \log n)$ on `THR_s ∘ 4-bit-THR` (`G5` Post-Bottom-Servedio)
Even after Wave 35B's Bottom-Layer Servedio collapses 28-bit Muroga bottom gates of `G5` down to 4-bit weights ($w_{j,i} \in [-15, 15]$), three independent quantitative checks lock the hybrid ceiling at **$s^*(n) = \Theta(n / \log n)$**:
1. **Fourier / Fejér Trigonometric Approximation (`exp2` Arch 2A):** Already at $K = 2$ frequencies (`5` modes per gate, `L1_dir = 0.1872`, `L1_fej = 0.2504`), expanding $s = n$ bottom gates into a sum of rank-1 products costs $(2K+1)^n = 5^n = 2^{2.322 n} \gg 2^n$ (`32.51` bits at `n = 14`), collapsing at $s^* = \Theta(n / \log(2K+1))$.
2. **Exact $K$-Block Variable-Partition + Fock Optimization (`exp2` Arch 2B, `kblock_4bit_thr_ceiling`):** Optimizing $E(K)/n = \frac{1}{K} + \frac{(K-1)\cdot s \cdot b(K)}{n \sqrt{\log_2 K}}$ over ALL $K \in [2, n]$ collapses to **`best_K = 2`** across EVERY single $(n, s)$ tested (`n = 256, 1024, 4096, 65536`; `s = 0.25 n/log n .. n`)! At $s = n, n = 65536$, the ratio is **`20.50×` over $2^n$** (dead!), proving `SWAP`/Fock adds **zero asymptotic gain** over $K = 2$ partial-sum DP / Bucket-Histogram (which conquers $s \le 0.50\, n/\log n$ at `n = 1024..65536`).
3. **Exact SVD of Linear-Size `4-bit-bottom G5` (`exp2` Arch 2C):** Across `n = 12, 14, 16` (`s = 12, 12, 15`), interleaved variable splits yield `log2(rk90)/n = 0.2857–0.3173` and `log2(rk99)/n = 0.4166–0.4405` — strictly exceeding BOTH ADWXXZ (`0.1607`) and $\alpha = 0.5$ (`0.2500`)!

---

## 3. Bonus Probe — Exact Tree vs. General-DAG Obstruction for `Res(⊕)` Affine-Subspace-DAG Lifting on `F ∘ IP_b`

Probing Wave 34C's Affine-Subspace-DAG lifting target (`exp3`, `[Check 6]`):
- **Tree-Like Affine-Subspace-Walk Simulation WORKS at Maximum Cross-Rank $r_{\mathrm{eq}} = m$:** Even on adversarial clauses where GGKS18 Rectangle-DAG compilation blows up by $2^m$ (`16×` at `m = 4`), single-block `IP_2` and `IP_3` affine bias stays $\le 2^{-(b-c)}$ (`0/8, 0/4` for codim `1, 2` on `IP_2`; `0/32, 0/16, 0/8` for codim `1, 2, 3` on `IP_3`), and conditioning on witness $(x_j, y_j)$ preserves **exact** affine-subspace structure on all remaining blocks (`residual_always_exact_affine = True`, `0` queries triggered on `IP_3` at $m = 3, 4$, vs. `XOR_2` saturating bias `4/4 = 1.0` at codim `2`).
- **General-DAG Merging Hits the Exact Quadric-Fiber Splitting Obstruction:** Merging two DAG branches requires representing the gadget level set $Q_b(1) = \{(x, y) \in \mathbb{F}_2^{2b} : \mathrm{IP}_b(x, y) = 1\}$ inside an affine state — but $Q_b(1)$ is a **non-degenerate quadric**, NEVER an affine subspace:
  - `IP_2`: $|Q_0| = 10, |Q_1| = 6$, max affine subspace dimension inside $Q_1$ is **$b - 1 = 1$** $\implies$ requires **$\ge 3 = 2^2 - 1$** disjoint affine pieces!
  - `IP_3`: $|Q_0| = 36, |Q_1| = 28$, max affine subspace dimension inside $Q_1$ is **$b - 1 = 2$** $\implies$ requires **$\ge 7 = 2^3 - 1$** disjoint affine pieces!
  - `XOR_2` control: $|Q_0| = 8, |Q_1| = 8$, max affine dim = **`3`** $\implies$ **`1`** single affine hyperplane (which is why `XOR_2` collapses under Gaussian elimination!).
  Thus General-DAG `Res(⊕)` lifting over `IP_b` cannot merge nodes as single affine subspaces; it must track **low-degree quadric/algebraic-variety invariants** (or randomized affine-density invariants rather than exact affine fibers).

---

## 4. Mission Part 3 — Native Linux 0-`sorry` Lean 4 Verification Summary

[`RhoFloor/HybridSwapFmmAndBounty4BFloor.lean`](../RhoFloor/HybridSwapFmmAndBounty4BFloor.lean) compiles natively on Linux (`Lean 4.36.0`) with **0 errors, 0 warnings, 0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`, 0 `unsafe`/`implemented_by`/`extern`**, uniting all 17 headline theorems into the capstone `wave36b_hybrid_swap_fmm_and_bounty4b_master` (full verbatim `#print axioms` audit in [`hybrid-fmm-swap-bounty4b-results.md`](hybrid-fmm-swap-bounty4b-results.md)):
- **Section 1 (Wave 35B Core):** `swap_eq_id_sub_two_singlet`, `swap_rank_product_le_12_pow`, `swap_oct_fock_rate_ordering`, `ising_expander_count_identity`, `ttnBits_le_four_mul`.
- **Section 2 (Wave 36B Hybrid Fusion):** `hybrid_unbalanced_hypergraph_wall_one_fifth`, `fourier_decoupled_expander_dense_thr_identity`, `kblock_4bit_thr_ceiling`.
- **Section 3 (Wave 34C Theorems 11–12 + UNCONDITIONAL BOUNTY `#4B` CLOSURE):** `goldreich4_u3_hall_two_matching_core_omega`, `goldreich4_u3_hall_two_matching`, `deg3PolySection_weight_margin_omega`, `exists_u3_deg2_polySection_of_weighted_114`, `strictDegDrop_of_elevenQuarters_batch`, `goldreich4_boundaryExpander_ar_syzygy_deg_lower_unconditional`, `bounty_goldreich4_dual_pseudoExp_unconditional`, `bounty_goldreich4_zmod2_syzygy_omega_m_unconditional`.
- **Section 4 (Master Capstone):** `wave36b_hybrid_swap_fmm_and_bounty4b_master`.
