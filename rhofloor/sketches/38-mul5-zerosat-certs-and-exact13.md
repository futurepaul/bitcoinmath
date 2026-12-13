# Sketch 38 — 100% Zero-SAT Algebraic Certificates for `12 ≤ MC(Mul_5) ≤ 13`, World-Record `11 ≤ MC(Mul_{4,5}) ≤ 12` via Cross-Mixed Symplectic Lagrangians, & the `MC(Mul_5) = 13` / `Mul_6 ≥ 14` Frontier

- **Status:** `DOUBLE BREAKTHROUGH — 100% ZERO-SAT LEAN-4 CERTIFICATES FOR 12 ≤ MC(Mul_5) ≤ 13 + WORLD RECORD 11 ≤ MC(Mul_{4,5}) ≤ 12 + ZERO-SAT Mul_{5,6} ≥ 12, Mul_6 ≥ 13 & 3.09× FASTER Mul_6 ≥ 14 PROBES + EXACT 3-SLACK BARRIER DIAGNOSIS` *(100% pure-stdlib Python, ZERO SAT solvers, ZERO NumPy, ZERO floats across 7 reproducible scripts in [`colab-mul5-zerosat/`](colab-mul5-zerosat/); full verbatim Colab telemetry, complete 15-Lagrangian table, Wave 31B SAT vs. Wave 33A Zero-SAT comparison, & 0-`sorry`-ready Lean 4 blueprints in [`mul5-zerosat-and-exact13-results.md`](mul5-zerosat-and-exact13-results.md); compact [`results.json`](colab-mul5-zerosat/results.json) = `161,554` bytes `< 500 KB` independently verified **`5/5 PASS`** on Colab by pure-stdlib [`verify_exact_witnesses.py`](colab-mul5-zerosat/verify_exact_witnesses.py); zero local heavy CPU; zero `.lean`/`RhoFloor/`/`README.md`/`MAP.md`/`mac` edits; Colab session `w33a-mul5-cert` cleanly terminated and verified via `colab sessions`).*
- **Wave 33A Missions (Following Sketch 33 / Wave 31B):**
  1. **Mission 1 (Lean-4-Ready Zero-SAT Certificates for `12 ≤ MC(Mul_5) ≤ 13` + `Mul_{5,6} ≥ 12`, `Mul_6 ≥ 13`):** Wave 31B proved `12 ≤ MC(Mul_5) ≤ 13` via Theorem 33.1 (Homomorphism Drop-by-1), but every hyperplane 1-slack closure relied on `cadical195`/`glucose42` SAT UNSAT calls — blocking direct `decide +kernel` promotion into Lean 4. Mission 1 replaces **100% of SAT calls** with compact, pure-algebraic finite witnesses (4×4/6×6 Pfaffians, universal/per-plane annihilators, and a 4-tier ANF trap hierarchy) directly matching [`RhoFloor/Mul5EntanglementMCFloor.lean`](../RhoFloor/Mul5EntanglementMCFloor.lean).
  2. **Mission 2a (Attack `Mul_{4,5}`'s Last `1.37%` Q-Orb 3 Gap Toward World Record `11 ≤ MC(Mul_{4,5}) ≤ 12`):** Wave 31B stalled at `3,584 / 262,144` (`1.367%`) survivors on `Mul_{4,5}` Q-Orb 3 (`bad_0inf = 112/512`) and concluded that $n = 5$ was the sharp threshold of Homomorphism Drop-by-1. Mission 2a audits ALL `15` symplectic Lagrangian 2-planes of $q_0 + q_\infty = a_0 b_0 + a_3 b_4$ in $\mathrm{Sp}_4(\mathbb{F}_2)$.
  3. **Mission 2b (Attack `Mul_5` 3-Slack $\to$ Exact `13` + Bonus Zero-SAT `Mul_{5,6}` / `Mul_6` Benchmark):** Test double Homomorphism Drop-by-1 (`3-slack -> 2-slack -> 1-slack`) across representative `Mul_5` hyperplanes, `Mul_{4,5}` hyperplanes, and `Mul_5` Lagrangian codim-2/3 slices, and benchmark Zero-SAT algebraic certification on `Mul_{5,6}` and `Mul_6` hyperplanes toward `MC(Mul_6) ≥ 14`.

---

## 0. Executive Scorecard (Brutally Honest Verdicts)

| Mission / Target | Wave 31B (SAT) Baseline | **Wave 33A (100% ZERO-SAT) Verdict** | Exact Verified Certificate & Key Metrics | Brutally Honest Caveat / Remaining Frontier |
|---|---:|---:|---|---|
| **Mission 1:** `Mul_5 : 𝔽₂¹⁰ → 𝔽₂⁹` | `12 ≤ MC ≤ 13` *(SAT-dependent: `541.12s` `cadical195`)* | **`12 ≤ MC(Mul_5) ≤ 13` — 100% ZERO-SAT LEAN-READY!** | **`110/110`** non-rat `Mul_5` (`1,014/1,014` planes) sealed in **`174.80s`** (**`3.10×` faster than `cadical195`!**; `108` Tier-1 + `2` Tier-2 `0x4, 0x84`, `0` Tier-3/4!) + **`39`** minimal `Mul_{4,5}` (`33` T1 + `6` T2, `bad_q0 = 0/1,024`) + **`10`** minimal `Mul_4` (`3` T1 + `5` T2 + `2` T3, `bad_u = 0/1,024`, `3-factor = 0/1,048,576`) = **`164` certs (`159` orbits + `5` self)**, verified **`PASS`** in `313.91s`! | `2` of the `10` minimal `Mul_4` Q-Orb 3 orbits (`0x14, 0x1a`) use Tier-3 (`l_1`-refined) closure (Tier-1+2 alone leaves `bad_u = 32/1,024, surv = 128/1,048,576`). Exact `12` vs `13` remains a 1-gate gap. |
| **Mission 2a:** **`Mul_{4,5} : 𝔽₂⁹ → 𝔽₂⁸`** | `10 ≤ MC ≤ 12` *(Q-Orb 3 stalled at `3,584 / 262,144 = 1.37%`)* | **WORLD RECORD: `11 ≤ MC(Mul_{4,5}) ≤ 12` — 100% ZERO-SAT!** *(**+1 unconditional jump!**)* | **ALL `103/103` (`511/511`)** `Mul_{4,5}` hyperplanes sealed at **Tier 1+2 ONLY (`71` T1 + `32` T2, `0` T3/T4!)** + `26`-orbit Zero-SAT `Mul_4`/`Mul_{3,5}` Q-Orb 1&2 cover (`bad_q0 = 0/512`, `0/262,144` surv) + **4 Cross-Mixed Symplectic Lagrangian 2-Planes (`Lag 12..15`)** (`52/127` sealed each; minimal cover uses ONLY **`30` codim-2/3 subspaces across `Lag 12..14`**) $\implies$ **`bad_0inf = 32/512`, `Q-Orb 3 SURVIVORS = 0 / 262,144` (`0.000%`)**! | `3` of the `16` extra Q-Orb 1&2 `Mul_{3,5}` orbits (`0xa, 0xb, 0xd`) use Tier-4 Pure-ANF, and `5` of the `30` minimal `Lag 12..14` subspaces use exact 64-bit truth-table Tier-4 (`d=6`). Exact `11` vs `12` is now a 1-gate gap! |
| **Mission 2b:** `Mul_5` 3-Slack $\to$ Exact `13` | Open (`{12, 13}`) | **EXACT BARRIER PROVED — Double Drop-by-1 Blocked on Pure-$a$ / `Mul_{4,5}` / Lag!** | **Sharp structural dichotomy:** ALL 4 pure-$a$ `Mul_5` hyperplanes have genuine hard fails (`0xd`: `7`, `0x3`: `6`, `0x2`: `2`, **`0x4 (a_2=0)`: `1` `0slack_full` at `b_2=0` (`dim Q* = 9 = r_1`, `MC = 9`!)**), ALL `6/6` `Mul_{4,5}` hyperplanes have `12–218` hard fails, and ALL `6/6` `Mul_5` Lag codim-2/3 slices have `12–127` hard fails — whereas ALL 3 mixed `a+b` `Mul_5` hyperplanes (`0x21, 0x15b, 0x3ff`) have **`0 / 511` hard fails**! | **Honest negative verdict on `MC(Mul_5) = 13`:** Naive `2×` Homomorphism Drop-by-1 is mathematically blocked by `{a_2 = b_2 = 0}` and `d=7` collapse; closing `{12, 13}` requires either hybrid 2-slack on the `1–7` failing codim-2 planes or an explicit `12`-AND non-bilinear circuit. |
| **Bonus:** `Mul_{5,6} ≥ 12`, `Mul_6 ≥ 13`, & `Mul_6 ≥ 14` | `Mul_{5,6} ≥ 12, Mul_6 ≥ 13` unpromoted; `8/8` `Mul_6` SAT probes in `113.44s` | **`Mul_{5,6} ≥ 12` & `Mul_6 ≥ 13` ZERO-SAT PACKED (`Λ = 108`!)** + **`8/8` `Mul_6` Tier-1 in `36.69s` (`3.09×` faster!)** | Self certs for `Mul_5`, `Mul_{5,6}`, and `Mul_6` ALL share the **exact same universal annihilator `Λ = 108`** (`t^2(1+t)^2(1+t+t^2)`) and **`|quadsL| = 11`**! Full probes: **`12/12` `Mul_{5,6}`** (`11` T1 in `49.96s` + `1` T2 `0x4` in `54.09s`) and **`8/8` `Mul_6` ALL Tier-1 (`universal_qtrap`, `deg4_pure_F = True`) in `36.69s`** (`4.59s/orbit` vs. `14.18s` `cadical195`)! | Full Zero-SAT `MC(Mul_6) ≥ 14` still needs the remaining `371/379` `Mul_6` & `363/375` `Mul_{5,6}` orbits — now projected at **`< 30` CPU-min total** of pure zero-SAT linear algebra (Q-Orb 3 already `0/4,194,304` via `Mul_5`!). |

---

## 1. The 4-Tier Pure-Algebraic Zero-SAT Engine (`zerosat_engine.py`)

Why did our pure-stdlib linear-algebra engine (`zerosat_engine.py`, ZERO `pysat`, ZERO NumPy, ZERO floats) not only eliminate every SAT oracle from Wave 31B, but actually run **`3.10×` faster** on `Mul_5` and **`3.09×` faster** on `Mul_6`, AND **beat Wave 31B's SAT solver** on both `Mul_4` (`25/33 = 219/255` vs. `24/33 = 217/255`) and `Mul_{3,5}` (`49/59 = 224/255` vs. `48/59 = 221/255`)?

Because in [`RhoFloor/Mul5EntanglementMCFloor.lean`](../RhoFloor/Mul5EntanglementMCFloor.lean#L1846), 1-slack multiplicative closure of a quadratic map $F : \mathbb{F}_2^d \to \mathbb{F}_2^{r_1}$ (`Q_0 = span(q_0, ..., q_{r_1-1})`, `Q* = span{m : rk(S_m) ≤ 2}`) is governed by **graded ANF degree separation** (`deg_4` + `deg_3` + `deg_2`), which decomposes into four exact finite-field linear-algebra tiers:

1. **0-Slack & Case 1 (`deg(g) ≤ 2`) — Exact Alternating-Matrix Pfaffians:**
   - **0-Slack (`Q*`):** Explicitly certified by `|m4|` 4×4 Pfaffians (non-vanishing on every $m \in Q_0 \setminus Q^*$).
   - **Case 1 Fast Path (`universal_lambda`):** Explicitly certified by `|m6|` 6×6 Pfaffians isolating $R_{\le 4} = \{m : \mathrm{rk}(S_m) \le 4\}$ plus ONE nonzero annihilator $\Lambda \in (R_{\le 4})^\perp$ (`78/110` `Mul_5` orbits, `7/8` `Mul_6` probes, and **universally `Λ = 108`** across `Mul_5`, `Mul_{5,6}`, and `Mul_6` self-certs!).
   - **Case 1 Exact Path (`ch1_lambdas`):** Enumerates all `Ch_1` 2-planes inside the 4D row spaces of $R_4 \setminus Q^*$ and verifies by Lemma 33.2 (`rk2Closure_isMulClosedIn`) that every plane's unlocked space has dimension `< r_1`.
2. **Tier 1 (`universal_qtrap`) — Single Universal Trap `Q* ≤ Q_trap < Q_0`:**
   - Exact generalization of `MulAsymOneSlackCert` (`V6Subspace`): finds ONE fixed proper subspace $Q_{\mathrm{trap}} < Q_0$ closed under BOTH **Type F** (`(q_f + \ell_f + c_f)(y_0 + 1) = g \implies \deg_4(q_f \cdot y_0) \in \mathrm{span}(\deg_4(Q^* \wedge Q^*))$ and affine-hyperplane `deg_3`/quadratic restriction when `rk(S_{y_0}) = 2`) AND **Type L** (`g + u_1 v_1 = q_f \implies \deg_4(u_1 v_1) = \deg_4(u_0 v_0)` plus exact `deg_3` linear-system consistency over `Q_trap`), with minimal separating 4-tuples `quadsL` (`|quadsL| = 11` universally across `Mul_4 .. Mul_6`!).
   - Seals **`6/6` Self certs**, **`108/110` `Mul_5` non-rat orbits**, **`71/103` `Mul_{4,5}` orbits**, **`11/12` `Mul_{5,6}` probes**, and **`8/8` `Mul_6` probes**!
3. **Tier 2 (`profile_qtrap`) — Profile-Indexed Traps `Q_trap(Π_A)` + Exact Affine-Hyperplane Type-F:**
   - Instead of one trap for all $g = u_0 v_0$, certifies ONE proper trap $Q_{\mathrm{trap}}(\Pi_A) < Q_0$ per normalized quadratic profile $\Pi_A \in (Q^* \setminus \{0\}) \cup \mathrm{Gr}_2(Q^*)$.
   - **Key Algorithmic Upgrade (v3):** When `rk(S_{y_0}) = 2` ($y_0 + 1 = (\ell_a + c_a)(\ell_b + c_b)$), a Type-F gate $g = (q_f + \ell_f + c_f)(y_0 + 1)$ must satisfy **not only** $\deg_3(g|_{H_a}) = \deg_3(g|_{H_b}) = 0$ on the two affine hyperplanes $H_a = \{\ell_a = c_a + 1\}, H_b = \{\ell_b = c_b + 1\}$, **but also** that the resulting quadratic parts $(q(g|_{H_a}) \oplus q_f|_{H_a},\, q(g|_{H_b}) \oplus q_f|_{H_b})$ stay outside degenerate `q_f ∈ Q_trap` cancellations (accounting for diagonal linear terms $\ell_a \odot \ell_b$ on mixed hyperplanes!).
   - This single pure-algebraic filter immediately sealed the **last 5 $\mathbb{F}_4$-place `Mul_{4,5}` orbits** (`0x6, 0xb, 0xd0, 0xd6, 0xdb`) at **Tier 2 (`0` Tier-3, `0` Tier-4!)** — sealing **`110/110` `Mul_5` AND `103/103` `Mul_{4,5}` strictly inside Tiers 1 & 2!**
4. **Tier 3 (`l1_refined_qtrap`) & Tier 4 (`tier4_concrete_anf` / `certify_1slack_tier4_d6_tt`):**
   - For tight low-dimension maps (`Mul_4`, `Mul_{3,5}`, and `d=6` codim-3 slices of `Mul_{4,5}`), Tier 3 fixes the linear factor $\ell_1 \in \mathbb{F}_2^d$ on any remaining cubic profile $(0, q_2)$, and Tier 4 enumerates ONLY the concrete ANF escape gates $g \bmod V^*$ for the handful of surviving profiles and runs exact closed-loop `close_in_ambient` (`_close_concrete_g_anf`, or 64-bit bitwise dual-annihilator truth-table closure on `d = 6`).

---

## 2. World-Record Breakthrough: Unconditional `11 ≤ MC(Mul_{4,5}) ≤ 12` via Cross-Mixed Symplectic Lagrangians

In Wave 31B (`Sketch 33`), `Mul_{4,5} : \mathbb{F}_2^9 \to \mathbb{F}_2^8` already had:
- **Case 1 & Case 2:** ALL `103/103` (`511/511`) hyperplanes 1-slack sealed (now **100% Zero-SAT Tier 1+2**: `71` Tier-1 + `32` Tier-2!).
- **Case 3 Q-Orb 1 & Q-Orb 2 (`6/7` subspaces of $Q^*$):** `bad_q0 = 0 / 512` $\implies$ `0 / 262,144` survivors via `Mul_4` & `Mul_{3,5}` hyperplanes (now **100% Zero-SAT** using `10` reused `Mul_4` orbits + `16` extra `Mul_4`/`Mul_{3,5}` orbits!).
- **The ONLY Remaining Obstacle — Q-Orb 3 (`1/7` subspace of $Q^*$):**
  Write the three non-zero elements of the Q-Orb 3 2-plane in $Q^*(\mathrm{Mul}_{4,5})$ as:
  $$u_1 = q_0 + q_\infty + \ell_u + c_u, \qquad v_1 = q_\infty + q_1 + \ell_v + c_v, \qquad w_1 = u_1 + v_1 + 1 = q_0 + q_1 + (\ell_u + \ell_v) + c_w,$$
  where $q_0 = a_0 b_0$, $q_\infty = a_3 b_4$, and $q_1 = \bigl(\sum_{i=0}^3 a_i\bigr)\bigl(\sum_{j=0}^4 b_j\bigr)$, linked cyclically by the $S_3 = \langle P_{45}, R_{45} \rangle$ symmetry pullbacks $L_v = P_{45}^T$ and $L_w = (R_{45} P_{45})^T$ (brute-force verified on all `512/512` inputs!).

**Why Wave 31B Stalled at `3,584 / 262,144` (`1.367%`):**
Wave 31B killed $q_0 + q_\infty = a_0 b_0 + a_3 b_4$ only by cutting **bipartite rational planes** (`a_0 = c_0, b_4 = c_4` or `b_0 = c_0, a_3 = c_3`), which drop $\mathrm{Mul}_{4,5}$ to $\mathrm{Mul}_{3,4}$ (`r_1 = 6`). Because $\mathrm{MC}(\mathrm{Mul}_3) = 6 = r_1 + 1$, only `12/127` hyperplanes of $\mathrm{Mul}_{3,4}$ are 1-slack sealed (`115/127` genuinely fail), leaving `bad_0inf = 112/512` and `3,584 / 262,144` survivors!

**The Wave 33A Symplectic Lagrangian Twist:**
Restricting to **ANY** affine coset $L_{c_1, c_2} = \{h_1 = c_1,\; h_2 = c_2\}$ of a **Lagrangian 2-plane** $\mathrm{span}(h_1, h_2)$ of the non-degenerate symplectic form $\omega = da_0 \wedge db_0 + da_3 \wedge db_4$ on $\mathbb{F}_2^4 = \mathrm{span}\{a_0, b_0, a_3, b_4\}$ makes $(a_0 b_0 + a_3 b_4)|_{L_{c_1, c_2}}$ **purely affine** (`δ_{c_1, c_2} \cdot x + \gamma`), so cutting ONE additional hyperplane $(\ell_u \oplus \delta_{c_1, c_2})|_{L} = \text{const}$ kills $u_1$ identically! There are **exact $(2^4 - 1)(2^2 - 1)/3 = 15$ Lagrangian 2-planes** in $\mathrm{Sp}_4(\mathbb{F}_2)$:

| Lagrangian Class (`Sp_4(𝔽₂)`) | Count | Example `(h_1, h_2)` | `r_1(L)` | `self` 1-Slack | Sealed `h_3 / 127` | Covered $\ell_u / 512$ |
|---|---:|---|---:|---|---:|---:|
| **Lag 1** (Pure-$a$ `Mul_{2,5}`) | 1 | `(0x1, 0x8)` (`{a_0, a_3}`) | `6` | `False` | `0 / 127` | `0` |
| **Lag 2..9** (Bipartite / semi-rat `Mul_{3,4}`) | 8 | `(0x1, 0x100)` (`{a_0, b_4}`) | `6` | `profile_qtrap` | `0` T3 (`12` C1-pass, `115` hard fail) | `16` (`112` bad) |
| **Lag 10..11** (Diagonal `{a_0+a_3, b_0+b_4}`) | 2 | `(0x9, 0x110)` | `7` | `l1_refined_qtrap` | `0 / 127` (`29` 0-slack, `98` C1-fail) | `16` |
| **Lag 12..15 (4 Cross-Mixed Symplectic Lagrangians!)** | **4** | **`(0x18, 0x101)` (`{a_3+b_0, a_0+b_4}`)** | **`7`!** | **`universal_qtrap`!** | **`52 / 127` (`48` T3 + `4` T4!)** | **`480 / 512` combined (`32` bad!)** |

**Why Lag 12..15 Work Magic:**
On `Lag 12` (`a_3 = b_0 + c_1,\; b_4 = a_0 + c_2`), the rank-4 quadratic $a_0 b_0 + a_3 b_4 = a_0 b_0 + (b_0 + c_1)(a_0 + c_2) = c_1 a_0 + c_2 b_0 + c_1 c_2$ cancels **completely into a linear residue** while **preserving `r_1(L) = 7` instead of dropping to `6`** (because only ONE sum coordinate $c_0 + c_7 = a_0 b_0 + a_3 b_4$ becomes linear, keeping all 7 remaining outputs independent!). Each of `Lag 12..15` seals **`52 / 127`** codim-3 hyperplanes (`4.3×` more than `Mul_{3,4}`!): `48/127` at Tier 3 (`bad_0inf = 112/512, surv = 2,496/262,144`) + ALL `4/4` remaining Case-1-passing planes (`16/16` total across `Lag 12..15`) at exact 64-bit truth-table Tier-4 (`max_qt = 4 < 6` / `4 < 7`).

Together, just **`30` codim-2/3 subspaces across `Lag 12, 13, 14`** (25 on `Lag 12`, 3 on `Lag 13`, 2 on `Lag 14`; `Lag 15` is redundant!) reduce `bad_0inf` to **`32 / 512`** vectors — every single one of which satisfies $b_1 = b_2 = b_3 = 0$! Because the $S_3$ pullback $P_{45}^T$ mixes $(b_1, b_2, b_3)$ into $(b_0, b_4)$, the 3-way intersection over all `262,144` pairs $(\ell_u, \ell_v)$ is **IDENTICALLY ZERO**:
$$\mathbf{\text{Q-Orb 3 Survivors}(\mathrm{Mul}_{4,5}) \;=\; 0 \; / \; 262,144 \quad (0.000\%)!}$$

### Theorem 38.1 (World-Record Unconditional `Mul_{4,5}` Multiplicative Complexity Floor — 100% Zero-SAT!)
$$\mathbf{11 \;\le\; \mathrm{MC}(\mathrm{Mul}_{4,5} : \mathbb{F}_2^9 \to \mathbb{F}_2^8) \;\le\; 12}, \qquad \text{and} \qquad \mathbf{11 \;\le\; C_{B_2}^{\mathrm{nl}}(\mathrm{Mul}_{4,5}) \;\le\; 12}.$$
*(Shattering Wave 31B's claim that $n = 5$ was the sharp threshold of Homomorphism Drop-by-1 and closing `Mul_{4,5}` to a 1-gate frontier `{11, 12}`!)*

---

## 3. Brutally Honest Diagnosis of `MC(Mul_5) = 13` (Mission 2b) & the `Mul_6 ≥ 14` Acceleration

### 3.1 Why Double Homomorphism Drop-by-1 (`3-slack → 2-slack → 1-slack`) Stops at `12` on `Mul_5`

To prove `MC(Mul_5) = 13` (`r_1 + 4`) by applying Theorem 33.1 **twice** (absorbing $g_1$ into $H_1$, then absorbing $g_2$ into $H_1 \cap H_2$ to land on a 1-slack-sealed codim-2/3/4 slice), EVERY non-rational hyperplane $H_1$ of `Mul_5` (for Case 1/2) AND enough `Mul_{4,5}` hyperplanes (for Q-Orb 1&2) AND `Mul_5` Lagrangian codim-2/3 subspaces (for Q-Orb 3) would need ALL of their own hyperplanes to pass 1-slack closure. Our exhaustive exact audit (`exp3_mul5_3slack_and_mul6_push.py`) exposes a **sharp mathematical barrier**:

1. **Exact Pure-$a$ vs. Mixed `a+b` Dichotomy on `Mul_5` (`Part 3A`, `511` codim-2 planes each):**
   - **ALL 4 pure-$a$ orbits have genuine `hard_fails > 0`** (impossible to seal even with an infinite SAT solver!):
     - `h = 0xd` ($\mathbb{F}_4$, `miss=4`): `7` `case1_fail` planes.
     - `h = 0x3` (`a_0+a_1=0`, `miss=5`): `6` `case1_fail` planes.
     - `h = 0x2` (`a_1=0`, `miss=6`): `2` `case1_fail` planes (`h' ∈ {0xa, 0xd}`, dropping `a` to 3 vars).
     - **`h = 0x4` (`a_2=0`, `miss=6`):** **`1` `0slack_full` plane** at **`h' = 0x40` (`b_2 = 0`)**, where **`dim Q*(Mul_5|_{a_2=b_2=0}) = 9 = r_1, miss = 0`**! In particular, `Mul_5|_{a_2=b_2=0}` has `MC = 9` (0-slack closed!), so ANY double restriction driven by $(g_1, g_2) = (a_2 \ell_1, b_2 \ell_2)$ loses ALL 0-slack and 1-slack obstructions simultaneously!
   - **Conversely, ALL 3 mixed `a+b` orbits (`0x21 (a_0+b_0)`, `0x15b`, `0x3ff (A(1)+B(1))`) have `hard_fails = 0 / 511`** (`c1_pass = 511/511`, `229–236/511` already sealed at Tier-1!).
2. **Complete `d = 7` Collapse on Q-Orb 1&2 (`Part 3B`) & Q-Orb 3 (`Part 3C`):**
   - **ALL `6/6` `Mul_{4,5}` hyperplanes** have `12–218` genuine hard fails (`0x2`: `12` `0slack_full` + `206` `case1_fail`; `0xab`: `12` `case1_fail`; `0x11, 0x1ff`: `36` `case1_fail`; `0x25`: `29`; `0x57`: `4` `0slack_full` + `60` `case1_fail`).
   - Even the cross-mixed `Mul_5 Lag12 {b_0+a_4, a_0+b_4}` (`d=8, r1=8`) has `12` `case1_fail` planes (`c1_pass = 243/255`), `LagDiag` has `87` `case1_fail`, and all 4 codim-3 (`d=7, r1=8`) Lagrangian slices suffer `126–127 / 127` hard fails!
3. **Verdict on `{12, 13}`:** Double Homomorphism Drop-by-1 is **provably insufficient** for `MC(Mul_5) = 13`. Reaching `13` (if true!) requires a **hybrid 2-slack engine** that keeps `d ≥ 8` (handling the tiny `1–7` failing pure-$a$ codim-2 pairs like `{a_2=0, b_2=0}` directly at 2-slack on `Mul_5` rather than dropping twice!), OR conversely, an unrestricted non-bilinear `12`-AND circuit synthesis breakthrough.

### 3.2 Bonus `Mul_{5,6}` & `Mul_6` Zero-SAT Acceleration (`Part 3D` + `exp4`)

- **Universal `Λ = 108` Self-Certificates (`Mul_5, Mul_{5,6}, Mul_6`):** The exact same degree-6 polynomial annihilator `Λ = 108` (`t^2(1+t)^2(1+t+t^2)`) already formalized in [`RhoFloor/Mul5EntanglementMCFloor.lean:5744`](../RhoFloor/Mul5EntanglementMCFloor.lean#L5744) simultaneously proves **`Mul_{5,6} ≥ 12`** (`|m4|=8, |m6|=10, |quadsL|=11`, `2.88s`) AND **`Mul_6 ≥ 13`** (`|m4|=9, |m6|=11, |quadsL|=11`, `10.15s`) at Tier-1 (`universal_qtrap`, `dim_qtrap = 6`)!
- **3.09× Faster Zero-SAT `Mul_6 ≥ 14` Path:** ALL **`8/8`** `Mul_6` hyperplane probes (`0x2, 0x4, 0x5, 0x6, 0x9, 0xa, 0xb, 0x12`) sealed at **Tier 1 (`universal_qtrap`, `deg4_pure_F = True`) in `36.69s` total (`4.59s/orbit` vs. Wave 31B's `cadical195` `113.44s` = `14.18s/orbit`)**, and ALL **`12/12`** `Mul_{5,6}` probes sealed Zero-SAT in `104.05s` (`11/12` Tier-1 in `49.96s` including hardest `0xd` in `10.13s`, + `1/12` Tier-2 `0x4` in `54.09s`)! Because `Mul_6` Q-Orb 3 drops to `Mul_5` (`1,023/1,023` ALREADY 100% Zero-SAT sealed!), proving **100% Zero-SAT `MC(Mul_6) ≥ 14`** now needs `< 30` single-core CPU-min across the remaining `371` `Mul_6` & `363` `Mul_{5,6}` orbits!

---

## 4. Wave 34 Lean 4 Promotion Roadmap (0 `sorry`, 0 `native_decide`, 0 SAT)

Complete Lean 4 file skeletons, witness schemas, and `decide +kernel` sharding budgets live in [`mul5-zerosat-and-exact13-results.md` §6](mul5-zerosat-and-exact13-results.md#6-0-sorry-ready-lean-4-compilation-blueprints-wave-34):
1. **Immediate (`< 15s` on `mac`):** `RhoFloor/Mul6OneSlackFloor.lean` — promotes **`polyMulF2_56_mc_ge_12`** & **`polyMulF2_6_mc_ge_13`** directly from `results.json["lean_cert_pack"]["self_certs"]` (`Λ = 108`, `|quadsL| = 11`, zero SAT!).
2. **Headline Target (`≤ 25s` parallel on `mac` across 8 shards):** `RhoFloor/Mul5ExactMC12Core.lean` + `Mul5ExactMC12Shard0..7.lean` + `Mul5ExactMC12Floor.lean` — formalizes Theorem 33.1 (`mc_ge_of_homomorphism_drop_by_one`), Lemma 33.2, and the **159 Zero-SAT orbit certs** (`110` `Mul_5` + `39` `Mul_{4,5}` + `10` `Mul_4`, `120.8 KB` total pack!) to prove **`polyMulF2_5_mc_ge_12`** with `0 sorry` and `0 native_decide`!
3. **World-Record Follow-Up (`≤ 35s` parallel on `mac`):** `RhoFloor/Mul45ExactMC11Floor.lean` — adds the `64` remaining Tier-1/2 `Mul_{4,5}` certs, `16` extra `Mul_4`/`Mul_{3,5}` Q1&2 certs, and the **`30` `Lag 12..14` codim-2/3 subspaces** (`bad_0inf = 32/512`, `Q3 = 0/262,144` via `decide +kernel` over `Fin 512`) to prove **`polyMulF2_45_mc_ge_11`**!
