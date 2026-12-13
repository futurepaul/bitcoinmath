# Wave 43C (Sketch 72) — Full Technical Results, Proof Map, Telemetry, & Audit Logs

- **Lean 4 Formalization:** [RhoFloor/FineGrainedApspSethAndTropicalFloor.lean](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-13ef5b2f-d562bfa826d7a607/RhoFloor/FineGrainedApspSethAndTropicalFloor.lean) (`6,178` lines, `1,325` audited declarations)
- **Executive Synthesis:** [sketches/72-fine-grained-apsp-seth-and-tropical-n3.md](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-13ef5b2f-d562bfa826d7a607/sketches/72-fine-grained-apsp-seth-and-tropical-n3.md)
- **Python Workbench:** [sketches/colab-fine-grained-apsp-seth/](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-13ef5b2f-d562bfa826d7a607/sketches/colab-fine-grained-apsp-seth)
  - [exp1_monotone_tropical_vs_strassen.py](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-13ef5b2f-d562bfa826d7a607/sketches/colab-fine-grained-apsp-seth/exp1_monotone_tropical_vs_strassen.py)
  - [exp2_vww10_apsp_subcubic_web.py](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-13ef5b2f-d562bfa826d7a607/sketches/colab-fine-grained-apsp-seth/exp2_vww10_apsp_subcubic_web.py)
  - [exp3_seth_ov_diameter.py](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-13ef5b2f-d562bfa826d7a607/sketches/colab-fine-grained-apsp-seth/exp3_seth_ov_diameter.py)
  - [run_all.py](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-13ef5b2f-d562bfa826d7a607/sketches/colab-fine-grained-apsp-seth/run_all.py)
  - [results.json](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-13ef5b2f-d562bfa826d7a607/sketches/colab-fine-grained-apsp-seth/results.json) (`9,186` bytes)
  - [verify_exact_witnesses.py](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-13ef5b2f-d562bfa826d7a607/sketches/colab-fine-grained-apsp-seth/verify_exact_witnesses.py) (pure-stdlib, zero-float)

---

## 1. Complete Lean 4 Theorem & Proof Architecture

### Section 1 — Exact `n³` Tropical `(min, +)` & Monotone Arithmetic `(+, ×)` Lower Bounds, Monotone Boolean Bounds, & Strassen `7^k < 8^k` Separation

| Theorem / Lemma | Line | Statement Summary |
|---|---|---|
| `TropicalCircuit.out_suppExp_eq` | [L836](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-13ef5b2f-d562bfa826d7a607/RhoFloor/FineGrainedApspSethAndTropicalFloor.lean#L836) | Any `TropicalCircuit n` computing `MinPlusMM_n` over `ℤ` has exact output tropical-monomial support $\{(A_{ij}, B_{jk}) : j \in \mathrm{Fin}\ n\}$ at every $(i, k)$ (proved via asymptotic ray probes separating every non-bilinear or mismatched exponent vector!). |
| `minPlusMM_tropical_add_ge_cube` | [L1245](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-13ef5b2f-d562bfa826d7a607/RhoFloor/FineGrainedApspSethAndTropicalFloor.lean#L1245) | **Unrestricted exact lower bound:** $n^3 \le C.\mathrm{addCount}$ for every tropical `(min, +)` DAG (arbitrary fan-out/depth/constants + free unary shifts `w + c`). |
| `minPlusMM_tropical_min_ge` | [L1427](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-13ef5b2f-d562bfa826d7a607/RhoFloor/FineGrainedApspSethAndTropicalFloor.lean#L1427) | **Unrestricted exact lower bound:** $n^2(n - 1) \le C.\mathrm{minCount}$ (via connected-component / spanning-tree potential on gate monomial supports). |
| `minPlusMM_tropical_total_ge` | [L1684](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-13ef5b2f-d562bfa826d7a607/RhoFloor/FineGrainedApspSethAndTropicalFloor.lean#L1684) | $2n^3 - n^2 \le C.\mathrm{addCount} + C.\mathrm{minCount}$. |
| `schoolbookTropicalCircuit_{addCount,minCount,computes}` | [L1791](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-13ef5b2f-d562bfa826d7a607/RhoFloor/FineGrainedApspSethAndTropicalFloor.lean#L1791) | **Exact sharpness:** explicit straight-line DAG computing `MinPlusMM_n` with $= n^3$ adds and $= n^2(n - 1)$ mins. |
| `MonoArithCircuit.out_suppExp_eq` | [L2299](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-13ef5b2f-d562bfa826d7a607/RhoFloor/FineGrainedApspSethAndTropicalFloor.lean#L2299) | Exact polynomial monomial-support identity for monotone arithmetic `(+, ×)` circuits over `ℕ`. |
| `mm_monotone_arith_mul_ge_cube` | [L2561](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-13ef5b2f-d562bfa826d7a607/RhoFloor/FineGrainedApspSethAndTropicalFloor.lean#L2561) | **Unrestricted exact lower bound:** $n^3 \le C.\mathrm{mulCount}$. |
| `mm_monotone_arith_add_ge` / `_total_ge` | [L2694](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-13ef5b2f-d562bfa826d7a607/RhoFloor/FineGrainedApspSethAndTropicalFloor.lean#L2694) | **Unrestricted exact lower bounds:** $n^2(n - 1) \le C.\mathrm{addCount}$ and $2n^3 - n^2 \le C.\mathrm{mulCount} + C.\mathrm{addCount}$. |
| `boolVecMat_monotone_and_ge_general` / `_ge` | [L3309](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-13ef5b2f-d562bfa826d7a607/RhoFloor/FineGrainedApspSethAndTropicalFloor.lean#L3309), [L3845](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-13ef5b2f-d562bfa826d7a607/RhoFloor/FineGrainedApspSethAndTropicalFloor.lean#L3845) | **Unrestricted monotone Boolean `(∨, ∧)` lower bound:** $\sum_k |J_k| \le C.\mathrm{andCount}$ (hence $pq \le C.\mathrm{andCount}$ for $1 \times p \times q$ `VecMat`, even with free pure-$a$ and pure-$B$ monotone oracles!). |
| `boolIP_monotone_and_ge` / `bmm_monotone_and_ge_sq` | [L3857](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-13ef5b2f-d562bfa826d7a607/RhoFloor/FineGrainedApspSethAndTropicalFloor.lean#L3857), [L3870](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-13ef5b2f-d562bfa826d7a607/RhoFloor/FineGrainedApspSethAndTropicalFloor.lean#L3870) | Unrestricted $n \le C.\mathrm{andCount}$ for `IP_n` and $n^2 \le C.\mathrm{andCount}$ for `BMM_n`. |
| `bmm_formal_monomial_and_ge_cube` / `_or_ge` | [L4042](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-13ef5b2f-d562bfa826d7a607/RhoFloor/FineGrainedApspSethAndTropicalFloor.lean#L4042) | Exact $n^3 \le C.\mathrm{andCount}$ and $n^2(n - 1) \le C.\mathrm{orCount}$ for formal-monomial-faithful monotone Boolean circuits. |
| `strassen_2x2_correct` / `strassen_f2mm2_correct` | [L4079](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-13ef5b2f-d562bfa826d7a607/RhoFloor/FineGrainedApspSethAndTropicalFloor.lean#L4079) | Exact 7-multiplication Strassen identity over any `CommRing R` and over `ZMod 2`. |
| `strassen_7_lt_tropical_and_monotone_8` | [L4095](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-13ef5b2f-d562bfa826d7a607/RhoFloor/FineGrainedApspSethAndTropicalFloor.lean#L4095) | Strict separation $7 < 8 \le C_t.\mathrm{addCount}$ and $7 < 8 \le C_m.\mathrm{mulCount}$ for all $2 \times 2$ tropical & monotone arithmetic circuits. |
| `strassenRecMulCount_eq` / `strassenRec_correct` / `strassen_recursive_beats_monotone_cube` | [L4152](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-13ef5b2f-d562bfa826d7a607/RhoFloor/FineGrainedApspSethAndTropicalFloor.lean#L4152), [L4229](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-13ef5b2f-d562bfa826d7a607/RhoFloor/FineGrainedApspSethAndTropicalFloor.lean#L4229), [L4250](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-13ef5b2f-d562bfa826d7a607/RhoFloor/FineGrainedApspSethAndTropicalFloor.lean#L4250) | Full recursive $2^k \times 2^k$ Strassen correctness over any `CommRing R` with exact multiplication count $7^k < 8^k = (2^k)^3$ for every $k \ge 1$. |

### Section 2 — VWW10 Subcubic Equivalence Web (`APSP ↔ MinPlusMM ↔ NegativeTriangle`)

| Theorem | Line | Statement Summary |
|---|---|---|
| `dwalk_shortcut_noNegCycle` / `distAtMost_stabilizes` | [L4482](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-13ef5b2f-d562bfa826d7a607/RhoFloor/FineGrainedApspSethAndTropicalFloor.lean#L4482), [L4601](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-13ef5b2f-d562bfa826d7a607/RhoFloor/FineGrainedApspSethAndTropicalFloor.lean#L4601) | Cycle-shortening lemma and exact Bellman–Ford stabilization `distAtMost W k = apspDist W` for all $k \ge |V| - 1$ under `NoNegCycle W`. |
| `tripartiteWeight_noNegCycle` / `minPlusMM_from_apsp_tripartite` | [L4670](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-13ef5b2f-d562bfa826d7a607/RhoFloor/FineGrainedApspSethAndTropicalFloor.lean#L4670), [L4685](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-13ef5b2f-d562bfa826d7a607/RhoFloor/FineGrainedApspSethAndTropicalFloor.lean#L4685) | Exact $3n$-vertex tripartite reduction (`MinPlusMM ≤_3 APSP`): zero negative cycles and `apspDist (0, i) (2, k) = (A ⋆ B)_{ik}`. |
| `apsp_subcubic_implies_minPlusMM_subcubic` | [L4728](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-13ef5b2f-d562bfa826d7a607/RhoFloor/FineGrainedApspSethAndTropicalFloor.lean#L4728) | $T_{\mathrm{APSP}}(N) \le C N^{3-\varepsilon} \implies T_{\mathrm{MM}}(n) \le (27 C + c_0) n^{3-\varepsilon}$. |
| `apsp_from_minPlusMM_repeated_squaring` | [L4812](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-13ef5b2f-d562bfa826d7a607/RhoFloor/FineGrainedApspSethAndTropicalFloor.lean#L4812) | Repeated squaring: `tropicalSqPow (tropLoop W) r = apspDist W` whenever $|V| - 1 \le 2^r$. |
| `block_apsp_exact_identity` | [L4857](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-13ef5b2f-d562bfa826d7a607/RhoFloor/FineGrainedApspSethAndTropicalFloor.lean#L4857) | **Exact $2 \times 2$ block-Schur identity (`2` APSP + `6` MM):** `blockAPSP W = apspDist W` under `NoNegCycle W`, proved cleanly via 8 left-step closure inequalities on $\alpha \oplus \beta$. |
| `block_apsp_subcubic_from_minPlusMM` | [L5095](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-13ef5b2f-d562bfa826d7a607/RhoFloor/FineGrainedApspSethAndTropicalFloor.lean#L5095) | Exact $O(1)$-factor master theorem (`ZERO log n loss!`): $T(2^k) \le \max(C_1, \frac{6C + 4c_0}{2^\alpha - 2}) (2^k)^\alpha$ for all $\alpha \ge 2$. |
| `negTriangle_iff_minPlusMM` / `minPlusMM_subcubic_implies_negTriangle_subcubic` | [L5147](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-13ef5b2f-d562bfa826d7a607/RhoFloor/FineGrainedApspSethAndTropicalFloor.lean#L5147), [L5162](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-13ef5b2f-d562bfa826d7a607/RhoFloor/FineGrainedApspSethAndTropicalFloor.lean#L5162) | Easy direction `NegativeTriangle ≤_3 MinPlusMM` and exact subcubic exponent preservation. |
| `vww10_block_negTriangle_iff` / `vww10_mask_peels_witness` | [L5193](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-13ef5b2f-d562bfa826d7a607/RhoFloor/FineGrainedApspSethAndTropicalFloor.lean#L5193), [L5209](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-13ef5b2f-d562bfa826d7a607/RhoFloor/FineGrainedApspSethAndTropicalFloor.lean#L5209) | Exact VWW10 block-partition midpoint test and sentinel mask (`2M + 1`) peeling cell `(u₀, w₀)` without perturbing any other cell. |
| `vww10_binary_search_round_correct` / `_exact_convergence` | [L5235](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-13ef5b2f-d562bfa826d7a607/RhoFloor/FineGrainedApspSethAndTropicalFloor.lean#L5235), [L5272](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-13ef5b2f-d562bfa826d7a607/RhoFloor/FineGrainedApspSethAndTropicalFloor.lean#L5272) | Exact interval halving and guaranteed singleton convergence `L = U = (A ⋆ B)_{ik}` once $4M < 2^R$. |
| `vww10_witness_self_reduction_work` / `negTriangle_subcubic_implies_minPlusMM_subcubic` | [L5302](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-13ef5b2f-d562bfa826d7a607/RhoFloor/FineGrainedApspSethAndTropicalFloor.lean#L5302), [L5352](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-13ef5b2f-d562bfa826d7a607/RhoFloor/FineGrainedApspSethAndTropicalFloor.lean#L5352) | Exact 8-octant witness self-reduction work recurrence $T_{\mathrm{find}}(2^r) \le K (2^r)^{3-\delta}$ and VWW10 subcubic transfer $R(b^3 + n^2) K s^{3-\delta} \le K(c_b + 1)c_s^{3-\delta} R n^{3 - \delta/3}$. |
| `apsp_minPlusMM_negTriangle_subcubic_web` | [L5394](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-13ef5b2f-d562bfa826d7a607/RhoFloor/FineGrainedApspSethAndTropicalFloor.lean#L5394) | Unified VWW10 equivalence web theorem bundling all 5 exact combinatorial identities. |

### Section 3 & Section 4 — `SETH → OV → Diameter(2 vs 3)` & Wave 43C Master Capstone

| Theorem | Line | Statement Summary |
|---|---|---|
| `seth_to_ov_exact_equivalence` / `seth_to_ov_balanced_exact` | [L5513](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-13ef5b2f-d562bfa826d7a607/RhoFloor/FineGrainedApspSethAndTropicalFloor.lean#L5513), [L5564](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-13ef5b2f-d562bfa826d7a607/RhoFloor/FineGrainedApspSethAndTropicalFloor.lean#L5564) | Exact Williams (2005) split-and-list `SAT ↔ OV` equivalence (including equal-size `N = 2^{n₂}` padding via `padIndex`). |
| `ov_subquadratic_refutes_seth` | [L5581](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-13ef5b2f-d562bfa826d7a607/RhoFloor/FineGrainedApspSethAndTropicalFloor.lean#L5581) | $T_{\mathrm{OV}}(N, m) \le C N^{2-\varepsilon} m^d \implies T_{\mathrm{SAT}}(n, m) \le 2C \cdot 2^{(1 - \varepsilon/2)n} m^d$. |
| `ovVert_card` / `ovGraph_edgeFinset_card_le` | [L5658](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-13ef5b2f-d562bfa826d7a607/RhoFloor/FineGrainedApspSethAndTropicalFloor.lean#L5658), [L5681](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-13ef5b2f-d562bfa826d7a607/RhoFloor/FineGrainedApspSethAndTropicalFloor.lean#L5681) | Exact vertex count $2N + m + 2$ and edge bound $|\mathrm{edgeFinset}| \le 2Nm + 2N + 2m + 1$. |
| `ovGraph_edist_le_three` / `ovGraph_AB_edist_le_two_iff` | [L5780](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-13ef5b2f-d562bfa826d7a607/RhoFloor/FineGrainedApspSethAndTropicalFloor.lean#L5780), [L5865](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-13ef5b2f-d562bfa826d7a607/RhoFloor/FineGrainedApspSethAndTropicalFloor.lean#L5865) | Universal distance bound $\le 3$ and exact length-$2$ characterization $\mathrm{edist}(v_A(a), v_B(b)) \le 2 \iff \exists c, U_{ac} \land V_{bc}$. |
| `ov_iff_diameter_eq_three` / `not_ov_iff_diameter_eq_two` | [L5982](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-13ef5b2f-d562bfa826d7a607/RhoFloor/FineGrainedApspSethAndTropicalFloor.lean#L5982), [L5998](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-13ef5b2f-d562bfa826d7a607/RhoFloor/FineGrainedApspSethAndTropicalFloor.lean#L5998) | Exact Roditty–Vassilevska Williams `SimpleGraph.diam` dichotomy: `diam = 3 ↔ OV` and `diam = 2 ↔ ¬OV` (for $N \ge 1$). |
| `sat_iff_ovGraph_diameter_eq_three` / `diameter_2_vs_3_subquadratic_refutes_seth` | [L6034](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-13ef5b2f-d562bfa826d7a607/RhoFloor/FineGrainedApspSethAndTropicalFloor.lean#L6034), [L6044](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-13ef5b2f-d562bfa826d7a607/RhoFloor/FineGrainedApspSethAndTropicalFloor.lean#L6044) | End-to-end `SAT ↔ (ovGraph).diam = 3` (`UNSAT ↔ diam = 2`) and conditional $O(M^{2-\varepsilon}) \implies 98 C \cdot 2^{(1-\varepsilon/2)n} m^2$ SETH refutation. |
| `wave43c_fine_grained_apsp_seth_and_tropical_master` | [L6124](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-13ef5b2f-d562bfa826d7a607/RhoFloor/FineGrainedApspSethAndTropicalFloor.lean#L6124) | Unified Wave 43C Master Capstone bundling all three pillars in one verified statement. |

---

## 2. Live Python Experimental Telemetry (`results.json`, `9,186` bytes)

### Experiment 1 — Tropical Schoolbook Sharpness & Strassen `7^k < 8^k` Separation

| $n$ | Schoolbook `+` Gates | Tropical Floor $n^3$ | Schoolbook `min` Gates | Tropical Floor $n^2(n-1)$ | Total Gates ($2n^3 - n^2$) | Exact Match |
|---:|---:|---:|---:|---:|---:|:---:|
| 1 | 1 | 1 | 0 | 0 | 1 | `true` |
| 2 | 8 | 8 | 4 | 4 | 12 | `true` |
| 3 | 27 | 27 | 18 | 18 | 45 | `true` |
| 4 | 64 | 64 | 48 | 48 | 112 | `true` |
| 5 | 125 | 125 | 100 | 100 | 225 | `true` |
| 6 | 216 | 216 | 180 | 180 | 396 | `true` |

| $k$ | Dimension $2^k$ | Strassen Muls ($7^k$) | Tropical/Monotone Floor ($8^k$) | Strict Gap ($8^k - 7^k$) | Exact on $\mathbb{Z}$ | Exact on $\mathbb{F}_2$ |
|---:|---:|---:|---:|---:|:---:|:---:|
| 1 | $2 \times 2$ | 7 | 8 | 1 | `true` | `true` |
| 2 | $4 \times 4$ | 49 | 64 | 15 | `true` | `true` |
| 3 | $8 \times 8$ | 343 | 512 | 169 | `true` | `true` |
| 4 | $16 \times 16$ | 2,401 | 4,096 | 1,695 | `true` | `true` |

Boolean absorption counterexamples verified exhaustively:
- Bounded-weight $|A|, |B| \le 1$ ($n = 3$): `21 < 27` AND gates, **exact on all `100/100` pairs**.
- `CNF(IP_2)`: **exact on all `16/16` Boolean inputs** with zero gate computing $A_{00} \land B_{00}$ alone.
- Shared gate $g = (A_{00} \lor B_{11}) \land (B_{00} \lor A_{11})$: **exact on all `16/16` inputs**, producing both $A_{00} B_{00}$ and $A_{11} B_{11}$ in a single AND gate.

### Experiment 2 — VWW10 `APSP ↔ MinPlusMM ↔ NegativeTriangle` Live Execution

| $n$ | Tripartite `MM→APSP` | Repeated Sq. Calls | Repeated Sq. Exact | Block-Schur APSP Calls | Block-Schur MM Calls | Block-Schur Exact | Neg. Edges Tested |
|---:|:---:|---:|:---:|---:|---:|:---:|---:|
| 4 | `true` | 2 | `true` | 7 | 18 | `true` | 6 |
| 8 | `true` | 3 | `true` | 15 | 42 | `true` | 43 |
| 12 | `true` | 4 | `true` | 23 | 66 | `true` | 106 |
| 16 | `true` | 4 | `true` | 31 | 90 | `true` | 169 |

Live **VWW10 Theorem 1.1** (`MinPlusMM` computed strictly via `NegativeTriangle` decision oracle + 8-octant self-reduction + parallel binary search + witness-peeling mask):

| $n$ | Block Size $s$ | Blocks $b$ | Entry Bound $M$ | Rounds $R$ | Max `find` Calls / Round | Theoretical Budget $b^3 + n^2$ | Total Decision Oracle Calls | Exact Matrix Match |
|---:|---:|---:|---:|---:|---:|---:|---:|:---:|
| 4 | 2 | 2 | 10 | 6 | 24 | 24 | 276 | `true` |
| 8 | 2 | 4 | 15 | 6 | 128 | 128 | 1,616 | `true` |
| 8 | 4 | 2 | 15 | 6 | 72 | 72 | 2,095 | `true` |
| 12 | 4 | 3 | 20 | 7 | 171 | 171 | 5,682 | `true` |
| 16 | 4 | 4 | 25 | 7 | 320 | 320 | 10,876 | `true` |

### Experiment 3 — Live `3-SAT → OV → Unweighted Graph Diameter (2 vs 3)` Verification

| $n$ | Clauses $m$ | Balanced $N = 2^{\lceil n/2 \rceil}$ | Trials (SAT / UNSAT) | `OV == SAT` | `Diam(2 vs 3) == SAT` | $|V| = 2N + m + 2$ | Max Edges Observed / Ceiling |
|---:|---:|---:|:---:|:---:|:---:|---:|---:|
| 6 | 26 | 8 | 8 (8 / 0) | 8/8 | 8/8 | 44 | 237 / 485 |
| 8 | 34 | 16 | 8 (7 / 1) | 8/8 | 8/8 | 68 | 557 / 1,189 |
| 10 | 43 | 32 | 6 (4 / 2) | 6/6 | 6/6 | 109 | 1,267 / 2,903 |
| 12 | 52 | 64 | 4 (2 / 2) | 4/4 | 4/4 | 182 | 3,065 / 6,889 |

Total: **26/26** live random 3-CNF formulas (plus explicit deterministic SAT and UNSAT witnesses in `verify_exact_witnesses.py`) verified with `100%` exact agreement across `SAT ↔ OV ↔ diam = 3` and `UNSAT ↔ ¬OV ↔ diam = 2`.

---

## 3. Verbatim Verification & Audit Logs

### 3.1 Single-Module Lean 4 Build (`0` errors, `0` warnings)

```text
$ LEAN_NUM_THREADS=2 taskset -c 0-3 lake build RhoFloor.FineGrainedApspSethAndTropicalFloor
Build completed successfully (4201 jobs).
```

### 3.2 `lake exe axioms` Module-Wide Kernel Audit

```text
$ LEAN_NUM_THREADS=2 taskset -c 0-3 lake exe axioms RhoFloor.FineGrainedApspSethAndTropicalFloor
RhoFloor.FineGrainedApspSethAndTropicalFloor: 1325 decls checked, bad=0
TOTAL: 1 modules, 1325 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
```

### 3.3 Verbatim `#print axioms` on All 35 Headline Theorems

```text
'RhoFloor.FineGrainedApspSethAndTropicalFloor.minPlusMM_tropical_add_ge_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FineGrainedApspSethAndTropicalFloor.minPlusMM_tropical_min_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FineGrainedApspSethAndTropicalFloor.minPlusMM_tropical_total_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FineGrainedApspSethAndTropicalFloor.mm_monotone_arith_mul_ge_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FineGrainedApspSethAndTropicalFloor.mm_monotone_arith_add_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FineGrainedApspSethAndTropicalFloor.boolVecMat_monotone_and_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FineGrainedApspSethAndTropicalFloor.boolIP_monotone_and_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FineGrainedApspSethAndTropicalFloor.bmm_monotone_and_ge_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FineGrainedApspSethAndTropicalFloor.bmm_formal_monomial_and_ge_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FineGrainedApspSethAndTropicalFloor.strassen_2x2_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FineGrainedApspSethAndTropicalFloor.strassen_f2mm2_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FineGrainedApspSethAndTropicalFloor.strassen_7_lt_tropical_and_monotone_8' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FineGrainedApspSethAndTropicalFloor.strassenRec_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FineGrainedApspSethAndTropicalFloor.strassen_recursive_beats_monotone_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FineGrainedApspSethAndTropicalFloor.minPlusMM_from_apsp_tripartite' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FineGrainedApspSethAndTropicalFloor.apsp_subcubic_implies_minPlusMM_subcubic' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FineGrainedApspSethAndTropicalFloor.apsp_from_minPlusMM_repeated_squaring' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FineGrainedApspSethAndTropicalFloor.block_apsp_exact_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FineGrainedApspSethAndTropicalFloor.block_apsp_subcubic_from_minPlusMM' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FineGrainedApspSethAndTropicalFloor.negTriangle_iff_minPlusMM' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FineGrainedApspSethAndTropicalFloor.vww10_block_negTriangle_iff' depends on axioms: [propext, Quot.sound]
'RhoFloor.FineGrainedApspSethAndTropicalFloor.vww10_mask_peels_witness' depends on axioms: [propext, Quot.sound]
'RhoFloor.FineGrainedApspSethAndTropicalFloor.vww10_binary_search_exact_convergence' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FineGrainedApspSethAndTropicalFloor.vww10_witness_self_reduction_work' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FineGrainedApspSethAndTropicalFloor.negTriangle_subcubic_implies_minPlusMM_subcubic' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FineGrainedApspSethAndTropicalFloor.apsp_minPlusMM_negTriangle_subcubic_web' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FineGrainedApspSethAndTropicalFloor.seth_to_ov_exact_equivalence' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FineGrainedApspSethAndTropicalFloor.seth_to_ov_balanced_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FineGrainedApspSethAndTropicalFloor.ov_subquadratic_refutes_seth' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FineGrainedApspSethAndTropicalFloor.ovGraph_edgeFinset_card_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FineGrainedApspSethAndTropicalFloor.ov_iff_diameter_eq_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FineGrainedApspSethAndTropicalFloor.not_ov_iff_diameter_eq_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FineGrainedApspSethAndTropicalFloor.sat_iff_ovGraph_diameter_eq_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FineGrainedApspSethAndTropicalFloor.diameter_2_vs_3_subquadratic_refutes_seth' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FineGrainedApspSethAndTropicalFloor.wave43c_fine_grained_apsp_seth_and_tropical_master' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 3.4 Pure-Stdlib Zero-Float Independent Witness Verifier

```text
$ PYTHONDONTWRITEBYTECODE=1 python3 sketches/colab-fine-grained-apsp-seth/verify_exact_witnesses.py
PASS: verify_exact_witnesses.py — 60/60 exact zero-float checks passed (100%)
  Part 1 (Tropical/Monotone/Strassen/Boolean absorption): 19 checks PASS
  Part 2 (VWW10 APSP <-> MinPlusMM <-> NegTriangle):      10 checks PASS
  Part 3 (SETH -> OV -> Unweighted Diameter 2 vs 3):      6 checks PASS
  Part 4 (results.json integrity & size audit):           25 checks PASS
```
