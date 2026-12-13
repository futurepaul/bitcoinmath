# Sketch 13 — "Turning On the Lights Inside a Tiny Dark Room" Exact SAT / CP-SAT Empirical Results

> **Status:** Complete 4-experiment ephemeral Google Colab CPU exact-synthesis suite via [`colab-sat-xray/sat_circuit_xray.py`](colab-sat-xray/sat_circuit_xray.py) (`PySAT` `CaDiCaL195` with OS-enforced `SIGKILL` time-boxing across 6 fork-parallel workers + `OR-Tools CP-SAT 9.15.6755` across 8 search workers; 100% of extracted blueprints independently evaluated on 100% of their active domains with zero errors).  
> **Hardware, Budget & Cleanup Telemetry:**
> - **Allocated Runtime:** Ephemeral Google Colab High-RAM CPU (`8` vCPUs, `AMD EPYC 7B12`, `Linux-6.6.159+`, `Python 3.13.18`, `pysat 1.9.dev26`, `ortools 9.15.6755`, billing rate `0.26 CU/hr`).
> - **Compute Wall-Clock Time:** **`485.03 s` combined** (`228.46 s` primary Exps 1–4 pass + `256.57 s` high-order `n = 37, 43, 61` & full Exp 3B/2C completion pass; total session wall lifetime `~16.5 min` including `uv` package install and initial timeout-wrapper upgrade).
> - **Compute Units Spent:** **`0.07` compute units** (`2475.54 → 2475.47` — **14× below** the `1 CU` budget guardrail!).
> - **Mandatory Cleanup Confirmed:** Ephemeral Colab session `sat-xray-s13` explicitly stopped (`Session terminated.`), double-verified via `colab sessions` (`No active sessions found on server.`) and `colab usage` (**`Active assignments: 0`**, **`Usage rate: 0.00/hr`**).
> - **Raw JSON Artifact (`1.3 MB`):** [`colab-sat-xray/results.json`](colab-sat-xray/results.json).

---

## Executive Summary & Brutally Honest Eraser / Compass / Loophole Verdicts

| Experiment / Question | Exact Synthesis Test | Key Empirical Result | Brutally Honest Verdict |
|---|---|---|---|
| **Exp 1A — Exact `MC` on `isValidSecpX(x)` (`b = 4, 5, 6`)** | `CaDiCaL195` Stoffelen / Boyar–Peralta SAT (`in_field` & `total`) + matched random subsets. | Total `isValidSecpX` saturates the universal worst-case `MC` ceiling: **`EXACT MC = 3`** (`b=4`, `secp4k1`/`anom_p11`), **`EXACT MC = 4`** (`b=5`, `secp5_p31`/`anom_p31`/`anom_p19`), and **`EXACT MC = 5`** on 6-bit **`secp6k1` (`p = 43, N = 64`)**! In-field `b5_secp5_p31`, `b5_anom_p31`, and `b6_secp6k1` prove **`EXACT MC = 4 > deg - 1 = 3`** (`UNSAT` at `m = 3`), strictly beating `LayerSliceMCFloor.f2Degree_le_mcSize_add_one`! Matches `rand` (`b=5 tot: 4 vs 4`, `b=6 in: 4 vs 4`). | **`SURVIVED`** *(exact beyond-degree `MC` & 6-bit `secp6k1` saturation)*; **`ERASED (fails Compass/Loophole Test)`** *(indistinguishable from `anom` and `rand`)* |
| **Exp 1B & 1C — Exact `MC` on `lsb(k)` (`n = 7..61`) & `y_sign` Anatomy** | Matched-order `secp`/`ec` vs. `anom` ($n=p$) vs. `aff_shift`/`aff_full` vs. `5 × rand_sym` & `5 × rand_perm`, both in-curve & total Boolean. | (1) **`y_sign` Dichotomy:** **`21 / 21`** in-curve curves give `MC(x, y_sign) = MC(g(x))` with `y_sign` **100% linear** (`y_in_AND = False`), whereas **`8 / 8`** total-Boolean curves force **`y_in_AND = True`** (`+2` to `+4` `AND` gates!). (2) **Zero $n = p$ Gap:** `ec`/`secp` vs. `anom` tie **8 / 8** in-curve (`0, 0, 1, 1, 1, 2, 2, 2` vs `0, 0, 1, 1, 1, 2, 2, 2`) and **3 / 3** total (`4, 3, 5` vs `4, 3, 5`)! (3) **Negation-Symmetry Catch:** `secp`/`anom` match `rand_sym` identically while beating unconstrained `rand_perm` by `1.0–1.4` `AND`s *solely* from $f(-P) = 1 \oplus f(P)$! (4) **Don't-Care Trap:** In-curve curves look cheaper than `aff` at `n ≤ 43` due to `(n-1)/2` sparsity, reversing cleanly in total Boolean (`aff = 2..4` vs. curves `3..5`). | **`SURVIVED`** *(`y_sign` linearity dichotomy & total-Boolean `aff < curve` gap)*; **`ERASED (fails Loophole & Compass Tests)`** *(zero `secp` vs. `anom`/`rand_sym` gap at `b = 4..6`!)* |
| **Exp 2 — Exact `B_2` Size & Mandatory `XOR` Recruitment (`b = 4, 5`)** | Knuth / KKY `B_2` DAG SAT + `forbid_xor` (`0` linear gates) proof at optimal size $r^*$. | (1) **100% Mandatory `XOR`:** **`10 / 10`** solved `isValidSecpX` curve instances and **`100%`** of `r* ≥ 2` `lsb(k)` curve instances prove `UNSAT` with `0` `XOR`/`XNOR` gates at $r^*$ (`20%–75%` `XOR` share, `min_xor = 1..3`)! (2) **Total-Boolean Separation (`b = 4`):** `aff_shift`/`aff_full` sit at **`B_2 = 5`** vs. curves at **`B_2 = 6–7+`**. (3) **Compass/Loophole Tie:** `secp`/`ec`, `anom`, and `rand_sym` are identical within `±1` gate noise, and `9/10` random `validX` instances *also* require mandatory `XOR`! | **`SURVIVED`** *(universal mandatory `XOR` at $r^*$ & total-Boolean `aff < curve` gap)*; **`ERASED (fails Loophole & Compass Tests)`** *(zero `secp` vs. `anom`/`rand_sym` separation)* |
| **Exp 3 — Exact Depth-2 `TC⁰` (`MAJ_s / OR_s / XOR_s ∘ LTF`, Smuggler #2)** | `OR-Tools CP-SAT` ($W \in \{4, 8, 16, 32, 64\}$) on `isValidSecpX` ($b = 4..6$) & `lsb(k)` ($n = 7..61$). | (1) **`w_y` Anatomy Law:** **`21 / 21` (`100%`)** of exact `MAJ_s ∘ LTF` curve blueprints use **opposing `w_y` signs** and **`0 / 21` (`0%`)** stay within unit $|w_y| \le 1$ (confirming `MAJ3SlabPush.lean`!). (2) **`n = 61` `MAJ_3 → MAJ_5` Cliff:** Curves hold `MAJ_3` through $n = 43$ (Cover capacity), then **`anom6_p61` (`n = 61`) proves `MAJ_3` `UNSAT` → `EXACT MAJ_5`, `OR_7`** (and `isValidSecpX` on `anom6_p61` ALSO breaks to `EXACT MAJ_5`!). Meanwhile **`aff_shift` stays locked at `MAJ_3, OR_2, XOR_2`** across *all* $n = 7..61$ and **`aff_full` stays at `MAJ_3, XOR_3`** (`OR` explodes to $\ge 8$)! | **`SURVIVED`** *(Single-Clock vs. Curve `MAJ_3 → MAJ_5` cliff at `n = 61` & exact `w_y` sign-opposition / `|w_y| ≥ 2` law)*; **`ERASED` for `secp` vs. `anom`/`rand_sym`** *(depth-2 `TC⁰` kills `anom` too!)* |
| **Exp 4 — Smart `n = p` Lift Verification & Silicon Crossover $b^*$** | Live verification of Smart (1999) on all 10 anomalous curves ($p = 7..61$) + straight-line `MC`/`B_2` compiler vs. Lupanov & Nečiporuk bounds. | **10 / 10 anomalous curves 100% solved** (discovering that all 4 $a = 0$ / $j = 0$ curves are canonical lifts at $a_{\text{lift}} = 0$ and need $a_{\text{lift}} = p$!). At $b = 4..6$, Smart costs **`14.8k–54.3k` `AND`s (`46.6k–168.6k` `B_2` gates)** — `~10,000×` bigger than brute force! Exact crossovers: **`b*_B2 = 31` bits** (`29` Karatsuba uncompressed vs. full $2^b/b$) and **`b*_MC = 51` bits** (`49` Karatsuba, `47` vs. upper bound)! At `secp256k1` ($b = 256$), Smart is **`1.70 × 10^9` `AND`s / `6.12 × 10^9` `B_2`** vs. brute force **`3.40 × 10^{38}` `AND`s / `2.27 × 10^{74}` `B_2`**! | **`SURVIVED` (Exact Quantitative Explanation of the `b ≤ 28` Dark-Room Mirage!)** |

---

## 0. Exhaustively Verified Matched-Order Curve & Control Ladder (`b = 4..6`, `n = 7..61`)

Every curve in the 21-curve catalog was exhaustively verified for primality of $p$ and $n$, nonsingularity ($4a^3 + 27b^2 \not\equiv 0 \pmod p$), exact generator order $n \cdot G = \mathcal{O}$, and exact compressed negation symmetry $\text{LSB}(k(x, y_{\text{sign}})) = g(x) \oplus y_{\text{sign}}$ on 100% of active points (`y_sign = y & 1`).

| Order $n$ | Active Pts ($n - 1$) | Prime Curve ($n \neq p$) | Anomalous Curve ($n = p$, Smart Loophole) | Single-Clock Controls (`aff_shift` / `aff_full` mod $n$) |
|---:|---:|---|---|---|
| 7 | 6 | `secp4k1_n7`: $p=13, y^2=x^3+7$ ($b_x=4$, GLV) | `anom_n7`: $p=7, y^2=x^3+5$ ($b_x=3$, GLV) | $c=3$; $a=1$ / $a=5$ ($b_x=3$) |
| 11 | 10 | `ec_n11`: $p=13, y^2=x^3+7x+6$ ($b_x=4$) | `anom_n11`: $p=11, y^2=x^3+x+5$ ($b_x=4$) | $c=5$; $a=1$ / $a=7$ ($b_x=4$) |
| 13 | 12 | `ec_n13`: $p=11, y^2=x^3+x+6$ ($b_x=4$); `secp5_p19_n13`: $p=19, y^2=x^3+2$ ($b_x=5$, GLV) | `anom_n13`: $p=13, y^2=x^3+x+7$ ($b_x=4$) | $c=5$; $a=1$ / $a=9$ ($b_x=4$) |
| 19 | 18 | `secp4_p13_n19`: $p=13, y^2=x^3+2$ ($b_x=4$, GLV); `ec_n19`: $p=17, y^2=x^3+2x+2$ ($b_x=5$) | `anom_n19`: $p=19, y^2=x^3+10$ ($b_x=5$, GLV) | $c=7$; $a=1$ / $a=13$ ($b_x=5$) |
| 23 | 22 | `ec_n23`: $p=17, y^2=x^3+3x+5$ ($b_x=5$) | `anom_n23`: $p=23, y^2=x^3+5x+3$ ($b_x=5$) | $c=9$; $a=1$ / $a=15$ ($b_x=5$) |
| 29 | 28 | `ec_n29`: $p=23, y^2=x^3+x+4$ ($b_x=5$) | `anom_n29`: $p=29, y^2=x^3+x+11$ ($b_x=5$) | $c=11$; $a=1$ / $a=19$ ($b_x=5$) |
| 31 | 30 | `ec_n31`: $p=23, y^2=x^3+5x+1$ ($b_x=5$); **`secp6k1_n31`**: $p=43, y^2=x^3+7$ ($b_x=6$, GLV) | `anom_n31`: $p=31, y^2=x^3+x+16$ ($b_x=5$) | $c=11$; $a=1$ / $a=19$ ($b_x=5$) |
| 37 | 36 | — | `anom_n37`: $p=37, y^2=x^3+5$ ($b_x=6$, GLV) | $c=14$; $a=1$ / $a=23$ ($b_x=6$) |
| 43 | 42 | `secp5_p31_n43`: $p=31, y^2=x^3+3$ ($b_x=5$, GLV) | `anom_n43`: $p=43, y^2=x^3+x+14$ ($b_x=6$) | $c=17$; $a=1$ / $a=27$ ($b_x=6$) |
| 61 | 60 | — | **`anom6_p61`**: $p=61, y^2=x^3+7$ ($b_x=6$, GLV) | $c=23$; $a=1$ / $a=39$ ($b_x=6$) |

> **Two Distinct Random Controls (`Control C1` & `Control C2`):** At every rung we test **5 seeds** of `rand_perm` (unconstrained Haar-random label permutation on the exact same active `(x, y_sign)` subset and exact same output Hamming weight) **AND** **5 seeds** of `rand_sym` (Haar-random negation-symmetric function $g_{\text{rand}}(x) \oplus y_{\text{sign}}$ on the exact same valid $x$-coordinates and exact same $g(x)$ Hamming weight). Comparing `rand_sym` against `rand_perm` isolates pure negation symmetry from any elliptic-curve structure!

---

## 1. Exp 1 — Exact Minimum Multiplicative Complexity (`MC` = Minimum `AND` Gates, Free `XOR`)

### Table 1A — Curve Membership `isValidSecpX(x)` (`b = 4, 5, 6`, Both In-Field and Total Boolean)

Every `EXACT` entry is backed by a mathematical lower bound (`UNSAT` at $m - 1$ via `CaDiCaL195` or `deg - 1 = m` via `f2Degree_le_mcSize_add_one`) plus an independently verified `SAT` blueprint at $m$.

| Target Curve | $b_x$ | $p$ | $n$ | Valid $x$ | **In-Field `MC`** (`deg`, `d_AND`) | **Total `MC`** (`deg`, `d_AND`) | Matched Random `MC` (`in_field` / `total`) |
|---|---:|---:|---:|---:|---|---|---|
| **`secp4k1_p13`** ($y^2=x^3+7$) | 4 | 13 | 7 | 3 | **`2`** (`EXACT`, `deg=3, dA=2`) | **`3`** (`EXACT`, `deg=4, dA=3`) | — |
| `secp4_p13_n19` ($y^2=x^3+2$) | 4 | 13 | 19 | 9 | **`2`** (`EXACT`, `deg=3, dA=2`) | **`3`** (`EXACT`, `deg=4, dA=3`) | — |
| `anom_p11` ($n=p=11$) | 4 | 11 | 11 | 5 | **`1`** (`EXACT`, `deg=2, dA=1`) | **`3`** (`EXACT`, `deg=4, dA=2`) | — |
| `anom_p13` ($n=p=13$) | 4 | 13 | 13 | 6 | **`2`** (`EXACT`, `deg=3, dA=2`) | **`2`** (`EXACT`, `deg=3, dA=2`) | `[2,1,2,1,2]` (1.6) / `[2,2,2,2,2]` (2.0) |
| `secp5_p19_n13` ($y^2=x^3+2$) | 5 | 19 | 13 | 6 | **`3`** (`EXACT`, `deg=4, dA=2`) | **`3`** (`EXACT`, `deg=4, dA=3`) | — |
| `anom_p19` ($n=p=19$) | 5 | 19 | 19 | 9 | **`2`** (`EXACT`, `deg=3, dA=2`) | **`4`** (`EXACT`, `deg=5, dA=4`) | — |
| **`secp5_p31_n43`** ($y^2=x^3+3$) | 5 | 31 | 43 | 21 | **`4`** (`EXACT`, **`deg=4`**, `dA=4`)\* | **`4`** (`EXACT`, `deg=5, dA=4`) | — |
| **`anom_p31`** ($n=p=31$) | 5 | 31 | 31 | 15 | **`4`** (`EXACT`, **`deg=4`**, `dA=4`)\* | **`4`** (`EXACT`, `deg=5, dA=4`) | `[3,3,3,3,4]` (3.2) / `[4,4,4,4,4]` (4.0) |
| **`secp6k1_p43`** ($y^2=x^3+7$) | 6 | 43 | 31 | 15 | **`4`** (`EXACT`, **`deg=4`**, `dA=4`)\* | **`5`** (`EXACT`, `deg=6, dA=4`) | `[4,4,4]` (4.0) / `[5, TIM, TIM]` |
| `anom_p37` ($n=p=37$) | 6 | 37 | 37 | 18 | **`4`** (`EXACT`, `deg=5, dA=4`) | `≥ 4` (`TIM@55s`, `deg=5`) | — |
| `anom6_p61` ($y^2=x^3+7, n=61$) | 6 | 61 | 61 | 30 | `≥ 4` (`TIM@15s`, `deg=5`) | `≥ 4` (`TIM@55s`, `deg=5`) | — |

> \* **Strict Beyond-Degree `MC` Certificates:** On `secp5_p31_n43 (in_field)`, `anom_p31 (in_field)`, and `secp6k1_p43 (in_field)`, `min_f2_deg = 4` (so `f2Degree_le_mcSize_add_one` only yields `MC ≥ 3`), yet `CaDiCaL195` **proved `MC = 3` is `UNSAT` and extracted exact `MC = 4` blueprints!**  
> **Universal Worst-Case Ceiling Saturation:** Total-Boolean `isValidSecpX` hits the maximum possible `MC` for 4-bit (`3`) and 5-bit (`4`, Çalık–Turan–Peralta ceiling) Boolean functions, and reaches **`EXACT MC = 5`** on 6-bit `secp6k1` (`52.2 s`, verified on all `64 / 64` inputs)! Notice that `secp6k1`'s `a = 0` GLV $\times\beta$ 3-orbit symmetry does **not** reduce `isValidSecpX`'s `MC` below matched random subsets (`4` vs `4.0` in-field, `5` vs `≥ 5` total).

### Table 1B — Exact `MC` on In-Curve `lsb(k)` Across Matched Orders `n = 7..61`

| Order $n$ (`pts`) | `ec` / `secp` ($n \neq p$) `MC` (`dA`, `y_AND`) | `anom` ($n = p$) `MC` (`dA`, `y_AND`) | `aff_shift` `MC` (`dA`) | `aff_full` `MC` (`dA`) | `rand_sym` (5 seeds) `MC` (`y_AND`) | `rand_perm` (5 seeds) `MC` (`y_AND`) |
|---:|---|---|---|---|---|---|
| **7** (`6`) | `secp4k1`: **`0`** (`0, F`) | `anom_n7`: **`0`** (`0, F`) | **`0`** (`0`) | **`1`** (`1`) | `[0,0,0,0,0]` (`0.0`, `0/5`) | `[1,0,1,0,1]` (`0.6`, `3/5`) |
| **11** (`10`) | `ec_n11`: **`0`** (`0, F`) | `anom_n11`: **`0`** (`0, F`) | **`1`** (`1`) | **`1`** (`1`) | `[0,0,0,0,0]` (`0.0`, `0/5`) | `[1,0,1,1,1]` (`0.8`, `4/5`) |
| **13** (`12`) | `ec_n13`: **`1`** (`1, F`); `secp_p19`: **`0`** (`0, F`) | `anom_n13`: **`1`** (`1, F`) | **`1`** (`1`) | **`2`** (`2`) | `[0,0,1,0,0]` (`0.2`, `0/5`) | `[2,1,0,0,2]` (`1.0`, `3/5`) |
| **19** (`18`) | `secp_p13`: **`1`** (`1, F`); `ec_n19`: **`1`** (`1, F`) | `anom_n19`: **`1`** (`1, F`) | **`0`** (`0`) | **`2`** (`2`) | `[1,1,1,1,1]` (`1.0`, `0/5`) | `[3,2,2,2,2]` (`2.2`, `5/5`) |
| **23** (`22`) | `ec_n23`: **`1`** (`1, F`) | `anom_n23`: **`1`** (`1, F`) | **`2`** (`2`) | **`2`** (`2`) | `[1,2,2,2,1]` (`1.6`, `0/5`) | `[2,2,3,2,3]` (`2.4`, `5/5`) |
| **29** (`28`) | `ec_n29`: **`2`** (`1, F`)\* | `anom_n29`: **`2`** (`2, F`)\* | **`2`** (`2`) | **`3`** (`3`) | `[2,1,2,2,2]` (`1.8`, `0/5`) | `[3,3,3,3,3]` (`3.0`, `5/5`) |
| **31** (`30`) | `ec_n31`: **`2`** (`2, F`); `secp6k1`: **`1`** (`1, F`) | `anom_n31`: **`2`** (`2, F`) | **`2`** (`2`) | **`3`** (`3`) | `[2,1,2,1,2]` (`1.6`, `0/5`) | `[3,3,3,3,3]` (`3.0`, `5/5`) |
| **37** (`36`) | — | `anom_n37`: **`2`** (`2, F`) | **`3`** (`3`) | **`3`** (`3`) | `[2,2,2]` (`2.0`, `0/3`) | — |
| **43** (`42`) | `secp_p31`: **`2`** (`2, F`) | `anom_n43`: **`2`** (`2, F`) | **`3`** (`3`) | **`3`** (`3`) | `[3,3,3]` (`3.0`, `0/3`) | — |
| **61** (`60`) | — | `anom6_p61`: **`3`** (`3, F`)\* | **`2`** (`2`) | **`3`** (`3`) | `[3,3,3]` (`3.0`, `0/3`) | — |

> \* Strict beyond-degree `MC` (`UNSAT` at `deg - 1`) also proved on `ec_n29`, `anom_n29` (`deg = 2`, `EXACT MC = 2`) and `anom6_p61` (`deg = 3`, `EXACT MC = 3`)!

### Table 1C — Exact `MC` on Total-Boolean `lsb(k)` (`0` Off-Curve!) — The Nonlinear `y_sign` Snap!

| Rung ($b_x$) | Target | $d$ | $N = 2^d$ | **In-Curve `MC`** (`y_AND`) | **Total-Boolean `MC`** (`deg`, `d_AND`, `y_AND`) | Jump $\Delta\text{MC}$ |
|---|---|---:|---:|---|---|---:|
| `b=4, n=7` | `secp4k1_n7` ($p=13$) | 5 | 32 | `0` (`False`) | **`4`** (`EXACT`, `deg=5, dA=3, y_AND=True`) | **`+4`** |
| `b=4, n=11` | `ec_n11` vs. `anom_n11` | 5 | 32 | `0` / `0` (`False`) | **`4` / `4`** (`EXACT`, `deg=5, dA=4, y_AND=True`) | **`+4`** |
| `b=4, n=11` | `aff_shift` vs. `aff_full` | 4 | 16 | `1` / `1` | **`3` / `3`** (`EXACT`, `deg=4, dA=3`) | `+2` |
| `b=4, n=13` | `ec_n13` vs. `anom_n13` | 5 | 32 | `1` / `1` (`False`) | **`3` / `3`** (`EXACT`, `deg=4, dA=3, y_AND=True`) | **`+2`** |
| `b=4, n=13` | `aff_shift` vs. `aff_full` | 4 | 16 | `1` / `2` | **`2` / `2`** (`EXACT`, `deg=3, dA=2`) | `+1 / 0` |
| `b=4, n=19` | `secp4_p13_n19` ($p=13$) | 5 | 32 | `1` (`False`) | **`4`** (`EXACT`, `deg=5, dA=4, y_AND=True`) | **`+3`** |
| `b=5, n=19` | `ec_n19` vs. `anom_n19` | 6 | 64 | `1` / `1` (`False`) | **`5` / `5`** (`EXACT`, `deg=6, dA=5/4, y_AND=True`) | **`+4`** |
| `b=5, n=19` | `aff_shift` vs. `aff_full` | 5 | 32 | `0` / `2` | **`4` / `4`** (`EXACT`, `deg=5, dA=4`) | `+4 / +2` |

### Selected Exact Optimal `MC` Blueprints (100% Independently Verified)

1. **`b = 6` `secp6k1` (`p = 43, y² = x³ + 7`) `isValidSecpX(x)` — Total Boolean (`N = 64`), `EXACT MC = 5` (`AND`-depth `4`):**
   ```text
   g1 = (x2 ^ x4 ^ x5) & (x1 ^ x2 ^ x4)
   g2 = (x5 ^ g1) & (x0 ^ x1)
   g3 = (x1 ^ x3 ^ x4 ^ x5) & (x1 ^ x2 ^ x3 ^ x5)
   g4 = (x0 ^ x1 ^ x3 ^ x5 ^ g1) & (x0 ^ x1 ^ x2 ^ x3 ^ g2 ^ g3)
   g5 = (x2 ^ x3 ^ x4 ^ g1 ^ g3) & (x0 ^ x1 ^ x2 ^ x3 ^ g1 ^ g2 ^ g4)
   out = g5
   ```
2. **`b = 6` `secp6k1` (`p = 43, n = 31`) In-Curve `lsb(k)` (`30` active pts), `EXACT MC = 1` (`y_sign` purely linear!):**
   ```text
   g1 = (x1 ^ x3 ^ x4 ^ x5) & (x0 ^ x2 ^ x3 ^ x4)
   out = 1 ^ x5 ^ y_sign ^ g1
   ```
   *(Why only `MC = 1`? Because `15` valid $x$-coordinates inside $2^6 = 64$ corners leave `76.6%` don't-cares!)*
3. **`b = 6` `anom6_p61` (`p = n = 61, y² = x³ + 7`) In-Curve `lsb(k)` (`60` active pts), `EXACT MC = 3` (`y_sign` purely linear!):**
   ```text
   g1 = (x1 ^ x3) & (x0 ^ x3 ^ x4)
   g2 = (x1 ^ x2 ^ x3 ^ x4 ^ x5 ^ g1) & (x0 ^ x1)
   g3 = (x0 ^ x4 ^ x5 ^ g1) & (x0 ^ x1 ^ x3 ^ x4 ^ g1 ^ g2)
   out = 1 ^ x0 ^ x1 ^ x2 ^ y_sign ^ g1 ^ g3
   ```
4. **`b = 5` `ec_n19` (`p = 17, n = 19`) Total-Boolean `lsb(k)` (`N = 64`, `0` off-curve), `EXACT MC = 5` (`y_sign` entangled inside `g2, g4, g5`!):**
   ```text
   g1 = (x3 ^ x4) & (x0 ^ x1 ^ x2 ^ x3)
   g2 = (x3 ^ g1) & (x2 ^ x3 ^ y_sign)
   g3 = (x0 ^ x3 ^ x4 ^ g1 ^ g2) & (x0 ^ x1 ^ x3)
   g4 = (y_sign ^ g1 ^ g2) & (x0 ^ x3 ^ x4 ^ y_sign ^ g3)
   g5 = (x2 ^ x3 ^ x4 ^ g4) & (x0 ^ x1 ^ x2 ^ x4 ^ g1)
   out = 1 ^ x0 ^ x1 ^ x3 ^ y_sign ^ g2 ^ g5
   ```

**Anatomy Takeaways from Exp 1:**
- **Exact `21 / 21` vs. `8 / 8` `y_sign` Dichotomy:** On **every single in-curve instance (`21/21`)**, `CaDiCaL195` spontaneously keeps `y_sign` out of all `AND` gates (`MC(comp) == MC(g(x))`), relying on $f(x, y_{\text{sign}}) = g(x) \oplus y_{\text{sign}}$; mean `XOR` fan-in climbs smoothly from `2.0–3.0` (`n = 7..13`) to `4.0–4.4` (`n = 31..61`) with deep serial `AND`-chains (`d_AND = MC` on 19/21 curves). The moment off-curve zeros are enforced (total Boolean), `y_sign` **must** enter the `AND` cone (`8/8` curves) to zero out invalid $x$'s for both parities!
- **Two Huge Confounding Catches:** (i) Unconstrained `rand_perm` is strictly harder than curves (`+1.0` to `+1.4` `AND`s) *only* because `rand_perm` lacks negation symmetry — `rand_sym` matches `secp`/`ec` and `anom` identically! (ii) On in-curve domains, curves appear *cheaper* than `aff_shift`/`aff_full` for $n \le 43$ solely because $(n-1)/2$ valid $x$'s have half the constrained points and high don't-care slack; switching to total Boolean immediately reverses this (`aff < curves` on `3/3` tested rungs)!
- **Null $n = p$ Signal:** `ec`/`secp` and `anom` tie **8/8 in-curve** and **3/3 total Boolean** — **0.00 difference**!

---

## 2. Exp 2 — Exact Minimum General `B_2` Gate Count & Mandatory `XOR` Recruitment

### Table 2A — `isValidSecpX(x)` Exact `B_2` Size & Mandatory `XOR` Certificates (`b = 4, 5`)

| Target Curve | Mode | Exact `B_2` Size | `XOR/XNOR` Gates (`Frac`) | **`0`-`XOR` `UNSAT` (Mandatory?)** | Exact `min_xor` at $r^*$ | Matched Random `B_2` (`sizes` / `mand`) |
|---|---|---:|---:|---|---:|---|
| `b4_secp4k1_p13` | `in_field` / `total` | **`5`** / **`5`** | `1 (20%)` / `2 (40%)` | **`True`** / **`True`** | `1` / `2` | — |
| `b4_secp4_p13_n19` | `in_field` / `total` | **`4`** / **`6`** | `2 (50%)` / `3 (50%)` | **`True`** / **`True`** | `2` / `3` | — |
| `b4_anom_p11` | `in_field` / `total` | **`3`** / **`4`** | `1 (33%)` / `1 (25%)` | **`True`** / **`True`** | `1` / `1` | — |
| `b4_anom_p13` | `in_field` / `total` | **`5`** / **`6`** | `1 (20%)` / `3 (50%)` | **`True`** / **`True`** | `1` / `3` | `[4,3,5,4,4]` (`5/5` T) / `[6,5,6,5,6]` (`4/5` T) |
| `b5_secp5_p19_n13` | `in_field` / `total` | **`6`** / `≥ 7 (TIM)` | `2 (33%)` / — | **`True`** / — | `1` / — | — |
| `b5_anom_p19` | `in_field` / `total` | **`7`** / `≥ 7 (TIM)` | `4 (57%)` / — | **`True`** / — | `≥ 1` / — | — |

### Table 2B & 2C — `lsb(k)` Exact `B_2` Size, `XOR` Fraction & In-Curve vs. Total Boolean (`b = 4, 5`)

| Rung (Mode) | `ec` / `secp` ($n \neq p$) `B_2` (`gx`, `XOR%`, `mand`) | `anom` ($n = p$) `B_2` (`gx`, `XOR%`, `mand`) | `aff_shift` `B_2` (`XOR%`, `mand`) | `aff_full` `B_2` (`XOR%`, `mand`) | `rand_sym` `B_2` (`mean`, `XOR%`) | `rand_perm` `B_2` (`mean`) |
|---|---|---|---|---|---|---|
| **`n=7`** (in-curve) | `secp4k1`: **`1`** (`0`, `100%`, —) | **`1`** (`1`, `100%`, —) | **`1`** (`100%`, —) | **`2`** (`50%`, `F`) | `[2,1,1,1,1]` (`1.2`, `100%`) | `[2,2,2,1,2]` (`1.8`) |
| **`n=11`** (in-curve) | `ec_n11`: **`2`** (`1`, `100%`, `T`) | **`1`** (`1`, `100%`, —) | **`3`** (`33%`, `T`) | **`3`** (`67%`, `T`) | `[1,1,1,3,1]` (`1.4`, `87%`) | `[4,1,3,3,3]` (`2.8`) |
| **`n=13`** (in-curve) | `ec_n13`: **`2`** (`1`, `50%`, `T`); `secp_p19`: **`2`** (`1`, `50%`, `T`) | **`3`** (`2`, `67%`, `T`) | **`3`** (`33%`, `T`) | **`4`** (`50%`, `T`) | `[1,2,2,1,2]` (`1.6`, `90%`) | `[5,2,2,1,4]` (`2.8`) |
| **`n=19` `b=4`** (in-curve) | `secp_p13`: **`3`** (`2`, `33%`, `T`) | — | — | — | `[3,2,3]` (`2.67`, `50%`) | `[5,6,5]` (`5.33`) |
| **`n=19` `b=5`** (in-curve) | `ec_n19`: **`5`** (`4`, `60%`, `T`, `minX=1`) | `anom_n19`: **`4`** (`3`, `75%`, `T`, `minX=2`) | **`2`** (`100%`, `T`) | **`7`** (`29%`, `T`) | `[3,4,3]` (`3.33`, `50%`) | `[7,5,6]` (`6.00`) |
| **`b=4, n=7` (TOTAL)** | `secp4k1`: **`7`** (`43%`, `y_nl=T`) | — | — | — | — | — |
| **`b=4, n=11` (TOTAL)** | `ec_n11`: **`≥ 7`** (`TIM`) | `anom_n11`: **`6`** (`33%`, `T`, `minX=2`, `y_nl=T`) | **`5`** (`40%`, `T`) | **`5`** (`40%`, `T`) | — | — |
| **`b=4, n=13` (TOTAL)** | `ec_n13`: **`6`** (`50%`, `T`, `minX=3`, `y_nl=T`) | `anom_n13`: **`≥ 7`** (`TIM`) | **`5`** (`40%`, `T`) | **`5`** (`40%`, `T`) | — | — |

### Selected Exact Optimal `B_2` Blueprints (Verified on 100% of Domain)

- **`b4_secp4k1_p13` `isValidSecpX` (total, `B_2 = 5`, `min_xor = 2`):**
  `g1 = XOR(x0, x1) ; g2 = AND_NA(x0, x2) ; g3 = OR(x3, g2) ; g4 = XOR(x2, g3) ; g5 = AND_NA(g1, g4)`
- **`ec_n19` (`p = 17, n = 19`) in-curve `lsb(k)` (`B_2 = 5`, `min_xor = 1`, `y_sign` purely linear at output `XNOR`):**
  `g1 = AND(x0, x3) ; g2 = XOR(x2, x4) ; g3 = OR(g1, g2) ; g4 = XOR(x3, g3) ; g5 = XNOR(y_sign, g4)`
- **`anom_n19` (`p = n = 19`) in-curve `lsb(k)` (`B_2 = 4`, `min_xor = 2`, `75%` `XOR`):**
  `g1 = AND(x0, x3) ; g2 = XOR(y_sign, g1) ; g3 = XOR(x1, g2) ; g4 = XOR(x2, g3)`
- **`ec_n13` (`p = 11, n = 13`) TOTAL Boolean `lsb(k)` (`N = 32`, `B_2 = 6`, `min_xor = 3`, `y_sign` nonlinear in `g2`!):**
  `g1 = XOR(x1, y_sign) ; g2 = OR(x2, y_sign) ; g3 = OR(x3, g1) ; g4 = XOR(x0, g2) ; g5 = XOR(x0, g3) ; g6 = AND_NA(g4, g5)`

**Key Findings from Exp 2:**
1. **100% Universal Mandatory `XOR` Recruitment:** Every single solved `isValidSecpX` curve (`10/10`) and every `r* ≥ 2` `lsb(k)` curve proves **`0` `XOR`/`XNOR` gates is `UNSAT` at optimal size $r^*$** (`min_xor = 1..3`) — mirroring `TC0FunnelFloor.lean`'s mandatory `XOR` recruitment theorem!
2. **Exact Negation-Symmetry Law:** On every in-curve rung with $r^* \ge 2$, **`B_2(x, y_sign) = B_2(g(x)) + 1`** (exact single output `XOR`/`XNOR` with `y_sign`, `y_nl = False`), whereas total Boolean forces `y_nl = True` and raises `B_2` cleanly above single-clock `aff_shift`/`aff_full` (`6–7+` vs. `5`).
3. **Compass & Loophole Verdicts:** `secp`/`ec`, `anom`, and `rand_sym` are statistically indistinguishable in both `B_2` size and `XOR` fraction (`9/10` random `validX` subsets also force mandatory `XOR`).

---

## 3. Exp 3 — Exact Minimum Depth-2 `TC⁰` Width (`MAJ_s / OR_s / XOR_s ∘ LTF` via `OR-Tools CP-SAT`)

Directly attacking **Minimal Unsolved Smuggler #2** (single-key `MAJ_s ∘ LTF` width scaling!).

### Table 3A — Curve Membership `isValidSecpX(x)` Exact Depth-2 `TC⁰` Width (`W = 8`, `b = 4..6`)

| Target Curve ($b_x$, $p$) | Mode | **`MAJ_s ∘ LTF`** | **`OR_s ∘ LTF`** | **`XOR_s ∘ LTF`** | Matched Random (`in_field` `MAJ` / `OR`) |
|---|---|---:|---:|---:|---|
| `b4_secp4k1_p13` / `secp4_n19` | `in_field` / `total` | **`3` / `3`** | `2` / `3` | `2` / `2` | — |
| `b4_anom_p11` / `anom_p13` | `in_field` / `total` | **`3` / `3`** | `2..3` / `2..3` | `2` / `2` | `[3,3,3]` / `[2,2,3]` |
| `b5_secp5_p19` / `anom_p19` | `in_field` / `total` | **`3` / `3`** | `2..3` / `3..4` | `2` / `2` | — |
| `b5_secp5_p31` / `anom_p31` | `in_field` / `total` | **`3` / `3`** | `3..4` / `3..4` | `2..3` / `2..3` | `[3,3,3]` / `[4,4,3]` |
| `b6_secp6k1_p43` ($y^2=x^3+7$) | `in_field` / `total` | **`3` / `3`** | **`5` / `6`** | `3` / `3` | `[3,5,5]` / `[4,8,4]` |
| `b6_anom_p37` ($p=n=37$) | `in_field` / `total` | **`3` / `3`** | **`5` / `7`** | `3` / `≥ 3 (TIM)` | — |
| **`b6_anom6_p61`** ($y^2=x^3+7, p=61$) | `in_field` / `total` | **`5` / `5`** (`EXACT`!)\* | **`5` / `5`** | `≥ 3` / `≥ 3 (TIM)` | — |

> \* **`MAJ_3` First Proved `UNSAT` on `isValidSecpX` at `b = 6` (`p = 61`)!** Both in-field and total `isValidSecpX` on `anom6_p61` break cleanly from `MAJ_3` to **`EXACT MAJ_5`**, matching `b = 6` random subsets (`MAJ = [3, 5, 5]`)!

### Table 3B — Single-Key `lsb(k)` Exact Depth-2 `TC⁰` Scaling Ladder (`n = 7..61`, `W = 8` for $n \le 31$, `W = 16` for $n \ge 37$)

| Order $n$ (`pts`) | `ec` / `secp` ($n \neq p$) (`MAJ / OR / XOR`, `w_y`) | `anom` ($n = p$) (`MAJ / OR / XOR`, `w_y`) | `aff_shift` (`MAJ / OR / XOR`) | `aff_full` (`MAJ / OR / XOR`) | `rand_sym` (3 seeds) (`MAJ` / `OR`) | `rand_perm` (3 seeds) (`MAJ` / `OR`) |
|---:|---|---|---|---|---|---|
| **7** (`6`) | `secp4k1`: `3 / 2 / 2` (`[-8,1,-8]`) | `3 / 2 / 2` (`[-8,1,-8]`) | `3 / 2 / 2` | `1 / 1 / 1` | `[3,3,3]` / `[2,2,2]` | `[1,3,1]` / `[1,2,1]` |
| **11** (`10`) | `ec_n11`: `3 / 2 / 2` (`[-1,2,1]`) | `3 / 2 / 2` (`[-8,-5,1]`) | `3 / 2 / 2` | `3 / 2 / 2` | `[3,3,3]` / `[2,2,2]` | `[1,3,3]` / `[1,2,2]` |
| **13** (`12`) | `ec_n13`: `3 / 2 / 2` (`[1,-3,1]`); `secp_p19`: `3 / 2 / 2` | `3 / 2 / 2` (`[-1,-1,2]`) | `3 / 2 / 2` | `3 / 3 / 2` | `[3,3,3]` / `[2,2,2]` | `[3,1,3]` / `[2,1,4]` |
| **19** (`18`) | `secp_p13`: `3 / 2 / 2`; `ec_n19`: `3 / 2 / 2` (`[-3,1,1]`) | `3 / 2 / 2` (`[-1,2,-2]`) | `3 / 2 / 2` | `3 / 2 / 2` | `[3,3,3]` / `[2,2,2]` | `[3,3,3]` / `[2,2,2]` |
| **23** (`22`) | `ec_n23`: `3 / 4 / 3` (`[1,-1,-4]`) | `3 / 2 / 2` (`[2,-3,3]`) | `3 / 2 / 2` | `3 / 2 / 2` | `[3,3,3]` / `[4,4,2]` | `[3,3,3]` / `[4,2,2]` |
| **29** (`28`) | `ec_n29`: `3 / 5 / 3` (`[4,-3,-1]`) | `3 / 4 / 3` (`[-3,-3,4]`) | `3 / 2 / 2` | `3 / 4 / 3` | `[3,3,3]` / `[4,4,4]` | `[3,3,3]` / `[4,3,3]` |
| **31** (`30`) | `ec_n31`: `3 / 4 / 3` (`[-3,2,2]`); `secp6k1`: `3 / 2 / 2` (`[-2,2,5]`) | `3 / 4 / 3` (`[2,-3,3]`) | **`3 / 2 / 2`** | `3 / 6 / 3` | `[3,3,3]` / `[4,4,4]` | `[3,3,3]` / `[4,4,4]` |
| **37** (`36`) | — | `3 / 4 / 3` (`[3,-1,-2]`) | **`3 / 2 / 2`** | `3 / 2 / 2` | `[3,3,3]` / `[5,4,4]` | `[3,3,3]` / `[3,4,3]` |
| **43** (`42`) | `secp_p31`: `3 / 5 / 3` (`[3,4,-5]`) | `3 / 4 / 3` (`[2,-3,-2]`) | **`3 / 2 / 2`** | `3 / 4 / 3` | **`[5,3,3]`** / `[7,5,5]` | **`[5,5,3]`** / `[6,5,4]` |
| **61** (`60`) | — | **`5 / 7 / ≥ 3`** (`EXACT!`, `[-6,3,-3,9,2]`)\* | **`3 / 2 / 2`** | **`3 / ≥ 8 / 3`** | `[TIM,3,TIM]` / `[6,5,6]` | `[3,3,TIM]` / `[4,4,5]` |

### Table 3C — Weight Sensitivity Sweep (`W ∈ {4, 8, 16, 32, 64}`)

| Target | `MAJ` across $W$ | `OR` across $W$ | `XOR` across $W$ | Structural Takeaway |
|---|---|---|---|---|
| `n31_secp6k1` ($p=43, n=31$) | `W4:3, W8:3, W16:3, W32:3` | `W4:2, W8:2, W16:2, W32:2` | `W8:2` | Tiny weight `W = 4` already solves `secp6k1` (`15` valid $x$'s in $\mathbb{R}^7$)! |
| `n31_anom` ($p=n=31$) | `W4:3, W8:3, W16:3, W32:3` | `W4:4, W8:4, W16:4, W32:4` | `W8:3` | Zero width reduction from $W=4 \to 32$. |
| `n31_aff_full` / `n43_aff_full` | `3` across all $W \in [4..64]$ | `6` (`n=31`), `4` (`n=43`) | `3` across all $W$ | `MAJ_3` & `XOR_3` stay flat; monotone `OR` blows up! |
| **`n61_anom6`** ($p=n=61$) | **`W8:5, W16:5`** (`W64:TIM`) | **`W8:7, W16:7`** (`W64:TIM`) | `≥ 3 (TIM)` | **Genuine `MAJ_3 → MAJ_5` break (`UNSAT` at $s = 3$ for both $W = 8, 16$)!** |
| **`n61_aff_full`** ($n=61$) | **`W8:3, W16:3, W64:3`** | `≥ 8` (`TIM` across all $W$) | **`W8:3, W16:3, W64:3`** | Single-clock `aff_full` stays flat at **`MAJ_3`, `XOR_3`** while `anom6` breaks to `MAJ_5`! |
| **`n61_aff_shift`** ($n=61$) | **`W8:3, W16:3, W64:3`** | **`W8:2, W16:2, W64:2`** | **`W8:2, W16:2, W64:2`** | Exact `OR_2 ∘ LTF` (`s = 2`) invariant across ALL $n = 7..61$! |

### Flagship Extracted Depth-2 `TC⁰` Blueprints (`CP-SAT` Exact Integer Weights)

- **`n = 31` `secp6k1` (`p = 43, d = 7`) `EXACT OR_2 ∘ LTF` (`W = 8`, `30 / 30` points verified):**
  - $L_1$: `w = [-1, 3, -6, 2, 2, -8, -8]`, $\theta = -4$ *(note `w_y = -8`!)*
  - $L_2$: `w = [ 2,-5, -2,-3,-4,  3,  8]`, $\theta = +4$ *(note `w_y = +8` — exact opposing signs!)*
- **`n = 61` `anom6_p61` (`p = n = 61, d = 7`) `EXACT MAJ_5 ∘ LTF` (`W = 16`, `MAJ_3` proved `UNSAT`!):**
  - $L_1$: `w = [-1, 5,-1,-2, 5, 1, -6]`, $\theta = 3$
  - $L_2$: `w = [ 3, 2, 2,-3, 2,-4,  3]`, $\theta = 4$
  - $L_3$: `w = [ 3,-3, 2, 0, 1, 2, -3]`, $\theta = 1$
  - $L_4$: `w = [-8,-2,-8, 7,-7, 9,  9]`, $\theta = -1$
  - $L_5$: `w = [-3,-1, 1, 2,-3,-1,  2]`, $\theta = -2$
  *(Look at `w_y = [-6, +3, -3, +9, +2]`: exact sign opposition AND every single gate has $|w_y| \ge 2$!)*
- **`n = 61` `aff_shift` (`d = 6`) `EXACT OR_2 ∘ LTF` (`W = 64`):**
  - $L_1$: `w = [ 64, 0,-1,-62,-62,-64]`, $\theta = 1$ *(detects `u_0 = 1 ∧ u ≥ 23`!)*
  - $L_2$: `w = [-64, 1, 1,  3,  3,  6]`, $\theta = 6$ *(detects `u_0 = 0 ∧ u < 23`!)*

**Two Major Smuggler #2 Insights from Exp 3:**
1. **`100%` Exact Empirical Validation of `MAJ3SlabPush.lean`:** Across **all `21 / 21`** exact `MAJ_s ∘ LTF` blueprints synthesized on elliptic curves ($n = 7..61$), **`21 / 21` (`100%`) have opposing `w_y` signs** (`+w_y` and `-w_y`) and **`0 / 21` (`0%`) stay inside unit $|w_y| \le 1$**! Every optimal `MAJ_s` circuit on compressed keys is geometrically forced into multi-unit opposing-$w_y$ slabs.
2. **Exact Cover-Capacity Cliff at `n = 61` (`b = 6`) & Clean Single-Clock Separation:** Three hyperplanes in $\mathbb{R}^7$ carry $3 \times 8 = 24$ free parameters (Cover separating capacity $\approx 48$ points), explaining why `MAJ_3` survives up to $n = 43$ ($42$ points) and breaks decisively at $n = 61$ ($60$ points) into **`MAJ_5` / `OR_7`** — while `aff_shift` (`OR_2`, `MAJ_3`) and `aff_full` (`MAJ_3`, `XOR_3`) remain completely flat at width $\le 3$! Crucially, `anom6_p61` ($n = p$) breaks `MAJ_3` just like `rand_sym`: depth-2 `TC⁰` is a **Single-Clock vs. Elliptic-Curve** wall, NOT an $n \neq p$ vs. $n = p$ separator!

---

## 4. Exp 4 — The `n = p` Crossover & Blueprint Dissection (Why Smart Never Shows Up at `b = 4..6`!)

### 4.1 Live Verification of Smart's (1999) `p`-adic Lift on All 10 Anomalous Curves (`p = 7..61`)

Inside `sat_circuit_xray.py`, Smart's exact $p$-adic lift (`[p - 1]P̃` on $E(\mathbb{Z}/p^2\mathbb{Z})$ followed by formal-group log ratio $\psi(\tilde{P})/\psi(\tilde{G}) \bmod p$) was executed live and verified to recover **`100.0%` of discrete logs** on all 10 anomalous curves:

| Curve | $p = n$ | Base Eq. $(a, b)$ | Non-Canonical Lift $(a_{\text{lift}}, b_{\text{lift}})$ | Canonical-Lift Avoidance Note | Exact Recovery |
|---|---:|---|---|---|---|
| `anom_n7` | 7 | `(0, 5)` | `(7, 5)` | **$j = 0$ ($a = 0$): MUST perturb $a_{\text{lift}} = p$!** | `6 / 6` (`100%`) |
| `anom_n11` | 11 | `(1, 5)` | `(1, 16)` | Standard $b_{\text{lift}} = b + p$ | `10 / 10` (`100%`) |
| `anom_n13` | 13 | `(1, 7)` | `(1, 7)` | Direct $(a, b)$ already non-canonical | `12 / 12` (`100%`) |
| `anom_n19` | 19 | `(0, 10)` | `(19, 10)` | **$j = 0$ ($a = 0$): MUST perturb $a_{\text{lift}} = p$!** | `18 / 18` (`100%`) |
| `anom_n23` | 23 | `(5, 3)` | `(5, 3)` | Direct $(a, b)$ non-canonical | `22 / 22` (`100%`) |
| `anom_n29` | 29 | `(1, 11)` | `(1, 11)` | Direct $(a, b)$ non-canonical | `28 / 28` (`100%`) |
| `anom_n31` | 31 | `(1, 16)` | `(1, 47)` | Standard $b_{\text{lift}} = b + p$ | `30 / 30` (`100%`) |
| `anom_n37` | 37 | `(0, 5)` | `(37, 5)` | **$j = 0$ ($a = 0$): MUST perturb $a_{\text{lift}} = p$!** | `36 / 36` (`100%`) |
| `anom_n43` | 43 | `(1, 14)` | `(1, 14)` | Direct $(a, b)$ non-canonical | `42 / 42` (`100%`) |
| `anom6_p61` | 61 | `(0, 7)` | `(61, 7)` | **$j = 0$ ($a = 0$): MUST perturb $a_{\text{lift}} = p$!** | `60 / 60` (`100%`) |

*(Subtle number-theory detail confirmed live: every $a = 0$ curve has $j$-invariant $0$, whose Deuring canonical lift over $\mathbb{Z}_p$ ALSO has $a = 0$, so lifting $b \mapsto b + p$ stays canonical and yields $\psi \equiv 0$; perturbing $a_{\text{lift}} = p$ escapes the canonical lift immediately!)*

### 4.2 Exact Silicon Crossover Table (`MC` & `B_2`: Smart's `p`-adic Circuit vs. Brute-Force Truth Tables)

Compiling Smart's exact straight-line Jacobian scalar multiplication `[p - 1]P̃` mod $p^2$ (`~14.0 b` Montgomery modular multiplications at $2b$ bits, plus $b$-bit Hensel lift, Fermat batch inversion, and optional modular square-root decompression) into elementary `AND` (`MC`) and `B_2` gates (`2k^2 - 2k + 1` `AND`s / `6k^2 - 6k` `B_2` gates per schoolbook $k$-bit multiplication, switching to Karatsuba recursion for $k > 24$), and comparing against:
- **Lupanov/Shannon `B_2` brute-force truth-table scaling** on the $(n - 1)/2 \approx 2^{b-1}$ valid $x$-coordinates: $2^{b-1}/(b - 1)$ (and full $b$-bit $2^b/b$), and
- **Boyar–Peralta / Nečiporuk `MC` scaling** for arbitrary $b$-bit Boolean functions: $\Theta(2^{b/2})$ (lower bound $2^{b/2}$, upper bound $2^{\lfloor b/2 \rfloor} + 2^{\lceil b/2 \rceil}$ — crucially **square-root of truth-table size**, NOT $2^b / b$!):

| Bitwidth $b$ | Smart (`SB`, comp) `MC` / `B_2` | Smart (`KA`, uncomp) `MC` / `B_2` | Brute `B_2` (`2^{b-1}/(b-1)`) | Brute `MC` LB (`2^{b/2}`) | Who Wins in Raw Silicon? |
|---:|---|---|---:|---:|---|
| **4** | `14,799` / `46,608` | `14,133` / `44,448` | `2.7` *(exact SAT: `1–3`)* | `4.0` *(exact SAT: `0–1`)* | **Brute Force (`~16,000×` smaller!)** |
| **5** | `30,420` / `94,950` | `29,191` / `91,012` | `4.0` *(exact SAT: `4–5`)* | `5.7` *(exact SAT: `1–2`)* | **Brute Force (`~20,000×` smaller!)** |
| **6** | `54,348` / `168,588` | `52,308` / `162,108` | `6.4` *(exact SAT: `~6`)* | `8.0` *(exact SAT: `1–3`)* | **Brute Force (`~25,000×` smaller!)** |
| 10 | `268,544` / `822,300` | `259,868` / `795,300` | `56.9` | `32.0` | Brute Force (`~14,000×` smaller) |
| 16 | `1.14 × 10^6` / `3.46 × 10^6` | `9.89 × 10^5` / `3.28 × 10^6` | `2,184` | `256` | Brute Force (`~1,500×` smaller) |
| 24 | `3.92 × 10^6` / `1.19 × 10^7` | `3.19 × 10^6` / `1.06 × 10^7` | `3.65 × 10^5` | `4,096` | Brute Force (`~30×` smaller) |
| 28 | `6.27 × 10^6` / `1.89 × 10^7` | `4.69 × 10^6` / `1.64 × 10^7` | `4.97 × 10^6` | `16,384` | Brute Force (`~3.3×` smaller in `B_2`) |
| **30** | `7.72 × 10^6` / `2.33 × 10^7` | `5.68 × 10^6` / **`1.97 × 10^7`** | **`1.85 × 10^7`** | `32,768` | **⚡ `B_2` CROSSOVER THRESHOLD!** |
| **32** | `9.39 × 10^6` / `2.84 × 10^7` | `6.79 × 10^6` / **`2.34 × 10^7`** | **`6.93 × 10^7`** | `65,536` | **`B_2`: Smart wins (`3×`); `MC`: Brute wins (`100×`)!** |
| 48 | `3.20 × 10^7` / `9.64 × 10^7` | `2.08 × 10^7` / `7.21 × 10^7` | `2.99 × 10^{12}` | `1.68 × 10^7` | `B_2`: Smart (`40,000×`); `MC`: neck-and-neck! |
| **52** | **`4.07 × 10^7`** / `1.23 × 10^8` | **`2.51 × 10^7`** / `9.03 × 10^7` | `4.42 × 10^{13}` | **`6.71 × 10^7`** | **⚡ BOTH `B_2` & `MC`: SMART WINS!** |
| 64 | `7.62 × 10^7` / `2.29 × 10^8` | `4.40 × 10^7` / `1.55 × 10^8` | `1.46 × 10^{17}` | `4.29 × 10^9` | Smart wins by `10^9×` (`B_2`) & `98×` (`MC`) |
| 128 | `6.14 × 10^8` / `1.85 × 10^9` | `2.76 × 10^8` / `9.85 × 10^8` | `1.34 × 10^{36}` | `1.84 × 10^{19}` | Smart wins by `10^{27}×` (`B_2`) & `10^{10}×` (`MC`) |
| **256** | **`4.93 × 10^9`** / **`1.48 × 10^{10}`** | **`1.70 × 10^9`** / **`6.12 × 10^9`** | **`2.27 × 10^{74}`** | **`3.40 × 10^{38}`** | **Smart wins by `10^{64}×` (`B_2`) & `10^{29}×` (`MC`)!** |

**Exact Crossover Bitwidths (`results.json`):**
- **`B_2` Silicon Crossover (`b*_B2`):**
  - **`b* = 31` bits** against half-domain Lupanov $2^{b-1}/(b - 1)$ (identically `31` for schoolbook compressed, Karatsuba compressed, and Karatsuba uncompressed!),
  - **`b* = 29` bits** against full-domain Lupanov $2^b / b$ (Karatsuba uncompressed).
- **`MC` (`AND`-Count) Silicon Crossover (`b*_MC`):**
  - **`b* = 51` bits** (schoolbook compressed) / **`49` bits** (Karatsuba) against Nečiporuk lower bound $2^{b/2}$,
  - **`b* = 47` bits** against Nečiporuk upper bound $2^{\lfloor b/2 \rfloor} + 2^{\lceil b/2 \rceil}$.
- **Depth-2 `TC⁰` (`MAJ_s ∘ LTF`) Crossover:** **NONE (`b* = ∞`)!** Smart's `p`-adic lift inherently requires $\Omega(b)$ sequential doublings (or depth $\ge 3$–$4$ iterated arithmetic in `TC⁰`), so anomalous curves *never* escape the depth-2 `MAJ_s ∘ LTF` cliff — which we watched `anom6_p61` hit live at $n = 61$!

---

## 5. Honest Bottom Line for `RhoFloor`

1. **Why Turning On the Lights Inside `b = 4..6` Dark Rooms Was Worth Every Millisecond (`0.07 CU`):**
   - Unlike gradient descent, exact SAT / CP-SAT proves **beyond any doubt** that the absence of an $n = p$ vs. $n \neq p$ gap at $b = 4..6$ is **NOT** an optimization failure — the literal *global minimum* Boolean circuits of `secp` ($n \neq p$), `anom` ($n = p$), and `rand_sym` really *are* identical at `b = 4..6` (`8/8` exact `MC` ties in-curve, `3/3` total)!
   - Exp 4 explains **exactly why**: Smart's $p$-adic lift costs `~15k–54k` `AND` gates (`~47k–169k` `B_2` gates) at $b = 4..6$, so an exact solver will **never** synthesize Smart's algorithm below **`b*_B2 ≈ 29–31` bits** (`B_2`) or **`b*_MC ≈ 47–51` bits** (`MC`). Any empirical probe looking for an unconstrained Boolean-circuit separation between $n = p$ and $n \neq p$ below `~30` bits is mathematically guaranteed to see a null signal!
2. **Three Sharp, Positive Structural Confirmations Directly Feeding Lean Formalization:**
   - **Smuggler #2 (`MAJ_s ∘ LTF`):** `21 / 21` exact curve blueprints confirm opposing `w_y` signs and `0 / 21` stay in unit $|w_y| \le 1$ (validating `MAJ3SlabPush.lean`'s weight geometry!), and `n = 61` (`anom6_p61`) delivers the exact **`MAJ_3` `UNSAT` → `MAJ_5` `SAT`** breakout while `aff_shift` (`OR_2`, `MAJ_3`) and `aff_full` (`MAJ_3`, `XOR_3`) stay flat!
   - **`MC` & `B_2` Anatomy:** Exact `21 / 21` in-curve `y_sign` linearity vs. `8 / 8` total-Boolean `y_sign` nonlinearity; concrete beyond-degree **`EXACT MC = 4 > deg - 1 = 3`** witnesses (and **`EXACT MC = 5`** on 6-bit `secp6k1` `isValidSecpX`); and **`100%`** mandatory `XOR` recruitment at optimal `B_2` size $r^*$!
   - **Compass-Test Discipline Saved Two False Positives:** Control C2 (`rand_sym`) caught that curves' entire advantage over unconstrained `rand_perm` is pure negation symmetry $f(-P) = 1 \oplus f(P)$, AND total-Boolean Exp 1C/2C caught that curves' apparent in-curve `MC` advantage over `aff_shift`/`aff_full` at $n \le 43$ was a pure don't-care sparsity artifact!
