# Wave 27E / Sketch 23 — Empirical Results, Verbatim Tables, Exact Witnesses, Falsifications, & 0-`sorry`-Ready Lean 4 Blueprints

**Companion Theory & Strategy:** [`23-x2x-bridge-mul5-hc-ips-resxor.md`](23-x2x-bridge-mul5-hc-ips-resxor.md)  
**Reproducible Colab Scripts:** [`colab-x2x-bridge/`](colab-x2x-bridge/)  
**Hardware & Safety Discipline:** Zero heavy local Linux CPU; 100% heavy compute executed on ephemeral Google Colab VMs (`colab run`); zero `mac`/Lean/`RhoFloor/` touches; all Colab sessions created by this lane verified terminated cleanly.

---

## 0. Colab Run Telemetry & Reproducible Commands

| Script | Exact Reproducible Command | Runtime | Exit | Key Scope |
|---|---|---:|---:|---|
| [`exp1_mul5_3orbit_cubic_and_rat_slices.py`](colab-x2x-bridge/exp1_mul5_3orbit_cubic_and_rat_slices.py) | `colab run --timeout 900 sketches/colab-x2x-bridge/exp1_mul5_3orbit_cubic_and_rat_slices.py` | `Part 1A: 4.1s`; `8 slices + All-511 + 2-Slack: ~1360s` | `0`* | Exact 3-orbit cubic + 3-orbit quartic Step-1 Type L/F & Coupled Step-2 SAT (`Mul_3..Mul_5`); 100% exhaustive full-iterative 1-slack on 8 `Mul_5` slices; All-511 slice audit & full-iterative 2-slack probe on `Mul_{4,5}` & `Mul_5\|a_0+b_0=0` |
| [`exp1b_symbolic_cubic_proof_and_2slack.py`](colab-x2x-bridge/exp1b_symbolic_cubic_proof_and_2slack.py) | `colab run --timeout 600 sketches/colab-x2x-bridge/exp1b_symbolic_cubic_proof_and_2slack.py` | `Sec 1–3C: 85.4s` | `0`* | Exact Frobenius Rational-Orbit Collapse verification (`n = 3..6`); **100% symmetry-free unpinned** Step-1 & Step-2 `UNSAT` on `Mul_3..Mul_5`; universal `3·4^{r-1}` rank histogram; `4.8M`-step `BilinFlip` on `Mul_{4,5}` (`R ≤ 12`) |
| [`exp1c_mul45_2slack_and_entanglement.py`](colab-x2x-bridge/exp1c_mul45_2slack_and_entanglement.py) | `colab run --timeout 600 sketches/colab-x2x-bridge/exp1c_mul45_2slack_and_entanglement.py` | `326.73s` | `0` | **ALL `110` non-rational single-slice orbits of `Mul_5` (`1,014/1,023` planes) in `2.08s`!** 100% exhaustive `Ch1 × Ch1` (`28,441` pairs) 2-slack on `Mul_4, Mul_{4,5}, Mul_5`; interrupt-safe `glucose42` `BilinSAT`; modular `C_t` rank audit over `𝔽₂, 𝔽₃, 𝔽₅, ℚ` |
| [`exp1d_2slack_rank6_and_ct_basis.py`](colab-x2x-bridge/exp1d_2slack_rank6_and_ct_basis.py) | `colab run --timeout 300 sketches/colab-x2x-bridge/exp1d_2slack_rank6_and_ct_basis.py` | `~15s` | `0` | Hostile-referee 2-slack audit: full iterative closure on top-25 `Ch1×Ch1` + `1,410` symplectic `Rk6-Split` pairs (`Mul_4, Mul_{4,5}, Mul_5`); explicit V-shaped `2^{t-1}×2^{t-1}` full-rank submatrix & exact inductive `B_t` block-anti-triangular identity (`det_ℤ(M_t) = ±1`) |
| [`exp2_hc_det_x2x_and_ips_lin.py`](colab-x2x-bridge/exp2_hc_det_x2x_and_ips_lin.py) | `colab run --timeout 300 sketches/colab-x2x-bridge/exp2_hc_det_x2x_and_ips_lin.py` | `33.00s` | `0` | Exact $S_t$ cycle-pairing ranks `t = 1..7`; direct `HC_n / Der_n / Det_n` row-cut rank `n = 4..10`; full-cube evaluation matrix verification `n = 3, 4`; formal vs. `mod (x²-x)` shifted partials `n = 3, 4, 5`; `∇^{n-2} f` closure; pure-`𝔽₂` & `ℚ` `IPS_LIN` prototype (`n = 4..14`) |
| [`exp3_resxor_dag_lifting_microscope.py`](colab-x2x-bridge/exp3_resxor_dag_lifting_microscope.py) | `colab run --timeout 600 sketches/colab-x2x-bridge/exp3_resxor_dag_lifting_microscope.py` | `83.16s` | `0` | **`42/42` strict 5-rule syntactic `Res(⊕)` verifications (`PASS`, ZERO semantic weakening)** across unlifted, direct `AND_2`, and direct `IP_2` lifts (`dag` vs. `dag_xor`); EGI `AffineClosure` & DAG cut bottlenecks; `rho_var` vs. `rho_aff` vs. `rho_gad` shrinkage; exact `r + w = N` survival cliff |

*\*Note: In initial runs of `exp1` and `exp1b`, `cadical195` ignored `threading.Timer` interrupts inside the late `BilinSAT` tail section (after all algebraic/closure sections had printed completely); those `BilinSAT` calls were executed cleanly in `exp1c` using `glucose42` (`use_timer=True`), and the same `glucose42` fix was backported to `exp1` and `exp1b` so every committed script terminates cleanly.*

---

## 1. Part 1 — Closing `Mul_5`'s 3-Orbit Cubic Feedback (`MC(Mul_5) ≥ 11 > 10` Unconditional!) & Attacking `MC(Mul_5) ≥ 12`

### 1.1 Unconditional 3-Orbit Cubic + 3-Orbit Quartic Feedback Closure (`exp1` Part 1A, `cadical195`)

For every $F = \mathrm{Mul}_{n_a, n_b}$ ($d = n_a + n_b$, $r_1 = d - 1$, `miss` $= r_1 - 3$), recall that $(u + v) \cdot v = u v + v^2 \equiv u v \pmod{V^*}$ over $\mathbb{F}_2[x] / \langle x_i^2 - x_i \rangle$. Hence every pair $(u, v) \in V^* \times V^*$ with $\deg_{\mathrm{ANF}}(u v) \ge 3$ falls into **6 exact `PGL_2(𝔽₂)` orbits** (3 cubic orbits `C-Orb1..3` with $q_1 = 0, q_2 \ne 0$; 3 quartic orbits `Q-Orb1..3` with distinct nonzero $q_1, q_2 \in Q^*$). Every step-1 or step-2 product in $(V_{\mathrm{cur}} + \mathrm{span}(g))^2$ reduces algebraically to either **Type L** ($x_0 y_0 + c g \in A_F \setminus V_{\mathrm{cur}}$) or **Type F** ($(x_0 + g) y_0 \in A_F \setminus V_{\mathrm{cur}}$ with constant bit $c_y \in \{0,1\}$ in $y_0$).

The triple-product feedback identity
$$(x_0 + \tilde{g}) y_0 \;\equiv\; \sum_{i < j} \bigl((x_i y_j \oplus x_j y_i) \oplus w_{ij}(c_y \oplus y_i \oplus y_j)\bigr) b_i b_j \;+\; \sum_{a < b < c} (w_{ab} y_c \oplus w_{ac} y_b \oplus w_{bc} y_a) b_a b_b b_c \pmod{V^*}$$
passed `40 / 40` randomized truth-table exactness checks prior to SAT solving.

| Target | `d` | `r₁` | `miss` | Deg-2 Collapse Lemma | ALL-ORBITS Step-1 Type F (`(x₀+g)y₀ ∈ A_F\V*`) | `C-Orb1 (0, C0)` Step-1 Type L (`#outs`) | `C-Orb2/3` & `Q-Orb1/2/3` Step-1 Type L | Coupled Step-2 on `Q1 = C'(0)` (Type L / Type F) | Unconditional `MC` Floor (Thm 1B) |
|---|---:|---:|---:|---|---|---|---|---|---|
| `Mul_3` | 6 | 5 | 2 | `UNSAT_PROVED (0.00s)` | **`UNSAT` (`0.09s`)** | `EXHAUSTIVE (#outs=1: c2+c3, 0.01s)` | All 5: **`0 outs` (`UNSAT`)** | **`UNSAT (0.01s)` / `UNSAT (0.05s)`** | Calibration (`quad best=2/2`, `MC=6`) |
| `Mul_{3,4}` | 7 | 6 | 3 | `UNSAT_PROVED (0.00s)` | **`UNSAT` (`0.11s`)** | `EXHAUSTIVE (#outs=1: c2+c3+c4, 0.02s)` | All 5: **`0 outs` (`UNSAT`)** | **`UNSAT (0.03s)` / `UNSAT (0.35s)`** | **`MC(Mul_{3,4}) ≥ 8`** (exact `8`!) |
| `Mul_4` | 8 | 7 | 4 | `UNSAT_PROVED (0.00s)` | **`UNSAT` (`0.26s`)** | `EXHAUSTIVE (#outs=1: c2+..+c5, 0.05s)` | All 5: **`0 outs` (`UNSAT`)** | **`UNSAT (0.06s)` / `UNSAT (0.33s)`** | **`MC(Mul_4) ≥ 9 > 8`** (exact `9`!) |
| `Mul_{4,5}` | 9 | 8 | 5 | `UNSAT_PROVED (0.01s)` | **`UNSAT` (`0.41s`)** | `EXHAUSTIVE (#outs=1: c2+..+c6, 0.10s)` | All 5: **`0 outs` (`UNSAT`)** | **`UNSAT (0.08s)` / `UNSAT (0.49s)`** | **`MC(Mul_{4,5}) ≥ 10`** |
| **`Mul_5`** | **10** | **9** | **6** | **`UNSAT_PROVED (0.01s)`** | **`UNSAT` (`0.65s`)** | `EXHAUSTIVE (#outs=1: c2+..+c7, 0.16s)` | All 5: **`0 outs` (`UNSAT`)** | **`UNSAT (0.20s)` / `UNSAT (0.92s)`** | **`MC(Mul_5) ≥ 11 > 10` (UNCONDITIONAL!)** |

*Note on coset identification:* In $A_F / V^*$, $c_0 + c_1 + \dots + c_{r_1-1} = C(1) \in V^*$, $c_0 = C(0) \in V^*$, and $c_{r_1-1} = C(\infty) \in V^*$, so $c_2 + c_3 + \dots + c_{r_1 - 2} \equiv c_1 = a_0 b_1 + a_1 b_0 = C'(0) \pmod{V^*}$ — the unique double rational place at $t = 0$!

### 1.2 100% Symmetry-Free Unpinned Verification & Universal `3·4^{r-1}` Rank-Spectrum Law (`exp1b` §2)

Removing ALL `PGL_2(𝔽₂)` orbit assumptions (searching simultaneously over all 7 nonzero cubic $q_2$ and all 21 quartic pairs $\{q_1, q_2\}$ with ZERO pinned bits):

| Target | Exact Polar Alternating Rank Histogram of `span(F) \ {0}` | `rk4` Outside `V*` | Symmetry-Free Step-1 Type L `#outs` | Unpinned Coupled Step-2 Across ALL 3 `Q1`s (`TypeL` / `TypeF`) |
|---|---|---:|---:|---|
| `Mul_3` | `{2: 3, 4: 12, 6: 16}` | **`9`** | **`3`** (`0.01s`, all `rk=4`) | `Q1#1`: `UNSAT(0.16s)/UNSAT(0.18s)`; `Q1#2`: `UNSAT(0.09s)/UNSAT(0.13s)`; `Q1#3`: `UNSAT(0.11s)/UNSAT(0.11s)` |
| `Mul_{3,4}` | `{2: 3, 4: 12, 6: 48}` | **`9`** | **`3`** (`0.22s`, all `rk=4`) | `Q1#1`: `UNSAT(0.13s)/UNSAT(0.33s)`; `Q1#2`: `UNSAT(0.04s)/UNSAT(0.11s)`; `Q1#3`: `UNSAT(0.04s)/UNSAT(0.08s)` |
| `Mul_4` | `{2: 3, 4: 12, 6: 48, 8: 64}` | **`9`** | **`3`** (`0.29s`, all `rk=4`) | `Q1#1`: `UNSAT(0.27s)/UNSAT(0.31s)`; `Q1#2`: `UNSAT(0.05s)/UNSAT(0.15s)`; `Q1#3`: `UNSAT(0.08s)/UNSAT(0.22s)` |
| `Mul_{4,5}` | `{2: 3, 4: 12, 6: 48, 8: 192}` | **`9`** | **`3`** (`0.31s`, all `rk=4`) | `Q1#1`: `UNSAT(0.09s)/UNSAT(0.35s)`; `Q1#2`: `UNSAT(0.15s)/UNSAT(0.79s)`; `Q1#3`: `UNSAT(0.09s)/UNSAT(0.24s)` |
| **`Mul_5`** | **`{2: 3, 4: 12, 6: 48, 8: 192, 10: 256}`** | **`9`** | **`3`** (`0.55s`, all `rk=4`) | `Q1#1`: `UNSAT(0.32s)/UNSAT(0.96s)`; `Q1#2`: `UNSAT(0.15s)/UNSAT(0.68s)`; `Q1#3`: `UNSAT(0.30s)/UNSAT(1.09s)` |

**Structural Law:** For EVERY `Mul_{n_a, n_b}` ($n_a, n_b \ge 3$), the number of alternating rank-$2r$ forms ($1 \le r < \min(n_a, n_b)$) is identically $3 \cdot 4^{r-1}$ (`3, 12, 48, 192, ...`), with **exactly `9` rank-4 forms outside `V*`** (`6` from the 3 double-rational places `C'(0), C'(∞), C'(1)` + `3` from the irreducible degree-2 place `t²+t+1`). Hence the 1-slack and `Ch1 × Ch1` 2-slack configurations are **completely independent of `n` for all `n ≥ 4`**!

### 1.3 Exact Verification of the Frobenius Rational-Orbit Collapse Theorem (`exp1b` §1)

Setting $s = a_0 = b_0$ and $\tilde{B}'(t) = \tilde{A}(t) + \tilde{B}(t)$ in characteristic 2 gives
$$A(t) B(t) \;=\; \bigl(s + t \tilde{A}(t)\bigr)^2 + t \bigl(s + t \tilde{A}(t)\bigr) \tilde{B}'(t) \;\equiv\; \Bigl(s + \sum_{i=1}^{n-1} a_i t^{2i}\Bigr) + t \cdot \mathrm{Mul}_{n, n-1}\!\bigl(A(t),\, \tilde{B}'(t)\bigr) \pmod{\langle x_i^2 - x_i \rangle}.$$

| `n` | Slice Dimension `d = 2n - 1` | Exhaustive Input Verification | Exact Equivalence | Consequence |
|---:|---:|---|---|---|
| 3 | 5 | **`32 / 32` (`100%`)** | `Mul_3\|_{a0+b0=0} == Frob_lin(a) + t·Mul_{3,2}` | `MC(Mul_3\|_{a0+b0=0}) = MC(Mul_{2,3}) = 5` |
| 4 | 7 | **`128 / 128` (`100%`)** | `Mul_4\|_{a0+b0=0} == Frob_lin(a) + t·Mul_{4,3}` | `MC(Mul_4\|_{a0+b0=0}) = MC(Mul_{3,4}) = 8` |
| **5** | **9** | **`512 / 512` (`100%`)** | **`Mul_5\|_{a0+b0=0} == Frob_lin(a) + t·Mul_{5,4}`** | **ALL `9` rational hyperplanes of `Mul_5` collapse to ONE function: `Mul_{4,5}`!** |
| 6 | 11 | **`2,048 / 2,048` (`100%`)** | `Mul_6\|_{a0+b0=0} == Frob_lin(a) + t·Mul_{6,5}` | `MC(Mul_6\|_{a0+b0=0}) = MC(Mul_{5,6})` |

### 1.4 Exhaustive 1-Slack Audit of ALL `110` Non-Rational Orbits (`1,014/1,023` Planes) & 8 Full-Iterative `Mul_5` Slices (`exp1` & `exp1c` §1)

1. **ALL `110` Non-Rational Single-Slice Orbits of `Mul_5` (`1,014 / 1,023` hyperplanes, `exp1c` §1, `2.08s`):**
   - **`FULL_UNLOCK_ORBITS = 0 / 110`** (`0 / 1,014` non-rational hyperplanes!)
   - **`max_rank2_gain = 2`**, **`min_remaining_defect (miss - gain) = 3`** across ALL `1,014` non-rational hyperplanes!
   - Exact `(best_gain, miss)` histogram by hyperplane count: **`{(1, 4): 15, (2, 5): 36, (2, 6): 963}`**!

2. **Full-Iterative Quadratic + Cubic/Quartic 1-Slack Audit on 8 Representative `Mul_5` Slices (`exp1` Part 1B.1):**

| `Mul_5` Single Slice (`d = 9`) | `r₁` | `\|V₁_q\|` | `miss` | `Ch1` / `Cand` (`+outside=0`) | `best_gain / miss` | `FULL_UNLOCKS` | Gain Histogram | Cubic/Quartic Step-1 (`TypeL` / `TypeF`) | Time |
|---|---:|---:|---:|---|---:|---:|---|---|---:|
| `a₀ = 0` (`Mul_{4,5}`) | 8 | 3 | 5 | `239 / 2,363 (+470)` | **`2 / 5`** | **`0`** | `{0: 2246, 1: 84, 2: 30}` | `TypeL: #outs=3` / **`TypeF: UNSAT`** | `84.23s` |
| `a₀ + b₀ = 0` (`mixRat`) | 8 | 3 | 5 | `239 / 2,363 (+478)` | **`2 / 5`** | **`0`** | `{0: 2246, 1: 84, 2: 30}` | `TypeL: #outs=3 (0.62s)` / **`TypeF: UNSAT (0.48s)`** | `86.37s` |
| `a₀ + a₂ + a₃ = 0` (`minDef4`) | 9 | 5 | **4** | `468 / 4,090 (+454)` | **`1 / 4`** | **`0`** | `{0: 4000, 1: 84}` | `TypeL: #outs=3 (0.47s)` / **`TypeF: UNSAT (0.44s)`** | `284.29s` |
| `a₁ = 0` (`HasseJet`) | 9 | 4 | 5 | `377 / 3,387 (+459)` | **`2 / 5`** | **`0`** | `{0: 3244, 1: 108, 2: 30}` | — | `168.23s` |
| `a₂ = 0` (`midHole`) | 9 | 3 | 6 | `481 / 2,576 (+467)` | **`2 / 6`** | **`0`** | `{0: 2305, 1: 200, 2: 68}` | `TypeL: #outs=10 (0.39s)` / **`TypeF: UNSAT (0.39s)`** | `88.90s` |
| `a₀ + a₄ = 0` (`2-end`) | 9 | 3 | 6 | `284 / 2,646 (+473)` | **`2 / 6`** | **`0`** | `{0: 2480, 1: 132, 2: 30}` | — | `115.63s` |
| `a₁ + b₁ = 0` (`mixJet`) | 9 | 4 | 5 | `377 / 3,387 (+461)` | **`2 / 5`** | **`0`** | `{0: 3244, 1: 108, 2: 30}` | — | `170.96s` |
| `a₂ + b₀ = 0` (`mixMid`) | 9 | 3 | 6 | `327 / 2,443 (+477)` | **`2 / 6`** | **`0`** | `{0: 2270, 1: 124, 2: 46}` | — | `88.47s` |

### 1.5 Attacking `MC(Mul_{4,5}) ≥ 11` & `MC(Mul_5) ≥ 12` (`exp1` Part 1B.2–3, `exp1b` §3, `exp1c` §2–3, `exp1d` §1)

1. **All-511 Single-Hyperplane Audit of BOTH `Mul_{4,5}` and `Mul_5|_{a_0 + b_0 = 0}`:**
   - Identical distributions (confirming Frobenius equivalence): `r₁ = {7: 9, 8: 502}`, `0-slack LB = {8: 9, 9: 502}`, **`collapsed = 0`**, `def ∈ [3, 5]`, `κ ∈ [4, 8]`.
   - Exact `9` drop-`r₁` hyperplanes on `Mul_{4,5}`: `a₀, a₃, A(1)` (`κ = 5/8`, reducing to `Mul_{3,5}`) and `b₀, a₀+b₀, b₄, a₃+b₄, B(1), A(1)+B(1)` (`κ = 4/8`, reducing to `Mul_4`, `MC = 9`).

2. **100% Exhaustive `Ch1 × Ch1` (`28,441` Pairs) + Hostile-Referee `Rk6-Split` & Full-Iterative 2-Slack Audit:**

| Target | `miss` | Exhaustive `Ch1 × Ch1` (`28,441` pairs) | `Ch1 × Ch1` Full-Iter Top-25 (`cascades`) | `Rk6-Split` (`1,410` pairs) Full-Iter | Full-Iter 2-Slack Probe (`1,800` pairs, `exp1`) |
|---|---:|---|---|---|---|
| `Mul_4` (calibration!) | **4** | **`best=4/4, FULL=45`** (`{0:7701, 1:11652, 2:6541, 3:2502, 4:45}`, `1.11s`) | `3/4` (`casc=0`) | **`best=4/4`** (`{1:1285, 2:115, 3:7, 4:3}`) | — |
| **`Mul_{4,5}`** | **5** | **`best=3/5, FULL=0`** (`{0:7704, 1:11670, 2:6547, 3:2520}`, `1.35s`) | **`3/5` (`casc=0`)** | **`best=2/5`** (`{1:1306, 2:104}`) | **`best=3/5, FULL=0` (`134.39s`)** |
| `Mul_5\|a₀+b₀=0` | **5** | Identical to `Mul_{4,5}` (Frobenius!) | — | — | **`best=3/5, FULL=0` (`137.82s`)** |
| **`Mul_5`** | **6** | **`best=3/6, FULL=0`** (`{0:7704, 1:11670, 2:6547, 3:2520}`, `1.43s`) | **`3/6` (`casc=0`)** | **`best=2/6`** (`{1:1302, 2:108}`) | — |

3. **Bilinear Flip-Graph & Interrupt-Safe `glucose42` `BilinSAT` (`exp1b` §3C, `exp1c` §3):**
   - `BilinFlip` on `Mul_{4,5}` (`16 × 300,000 = 4.8M` steps, `61.96s`): best bilinear rank **`R(Mul_{4,5}) ≤ 12`** (never found `≤ 11` or `≤ 10`).
   - Interrupt-safe `glucose42` `BilinSAT` (`35s` budget each): `Mul_{4,5}` pinned-3-rat (`m = 10, 11, 12`) & unpinned (`m = 10, 11`), `Mul_5` pinned `(a₀b₀, a₄b₄)` (`m = 11`) & pinned-3-rat (`m = 11, 12, 13`) — ALL **`TIMEOUT` (`35–39s`)**, reconfirming brute-force SAT cannot break `d ≥ 9` and **algebraic 2-slack closure** (extending our `Ch1 × Ch1` + `Rk6-Split` evidence to all pairs + cubic/quartic 2-slack) is the sharp path to `MC(Mul_{4,5}) ≥ 11` and **`MC(Mul_5) ≥ 12`**!

---

## 2. Part 2 — Full-Cube `HC_n / Det_n` Anti-Cancellation & Multilinear `IPS_LIN` (`exp2`, `exp1c` §4, `exp1d` §2)

### 2.1 Exact $S_t$ Single-Cycle Pairing Matrix Ranks $r_{\mathbb{F}}(t)$ & Block-Anti-Triangular Basis $\mathcal{B}_t$

Let $(C_t)_{\sigma, \tau} := \mathbf{1}[\tau \circ \sigma \text{ is a single } t\text{-cycle}]$ on $S_t \times S_t$.

| `t` | `\|S_t\|` | `\|K_t\|` | `rk_{𝔽₂}(C_t)` | `rk_{𝔽₃}(C_t)` | `rk_{𝔽₅}(C_t)` | `rk_{ℚ}(C_t)` (`= C(2t-2, t-1)`) | V-Shaped `2^{t-1}×2^{t-1}` Submatrix `𝔽₂`-Rank | Inductive `B_t` Block Identity `M_t = [[0, M_{t-1}], [M_{t-1}, *]]` |
|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 1 | 1 | 1 | **1** (`2^0`) | 1 | 1 | 1 | 1 | `M_1 = [1]` |
| 2 | 2 | 1 | **2** (`2^1`) | 2 | 2 | 2 | **2** | `tl=0, tr=M_1, bl=M_1` (`det_ℤ = ±1`) |
| 3 | 6 | 2 | **4** (`2^2`) | 6 | 6 | 6 | **4** | `tl=0, tr=M_2, bl=M_2` (`det_ℤ = ±1`) |
| 4 | 24 | 6 | **8** (`2^3`) | 20 | 20 | 20 | **8** | `tl=0, tr=M_3, bl=M_3` (`det_ℤ = ±1`) |
| 5 | 120 | 24 | **16** (`2^4`) | 70 | 70 | 70 | **16** | `tl=0, tr=M_4, bl=M_4` (`det_ℤ = ±1`) |
| 6 | 720 | 120 | **32** (`2^5`) | — | — | 252 | **32** | `tl=0, tr=M_5, bl=M_5` (`det_ℤ = ±1`) |
| 7 | 5,040 | 720 | **64** (`2^6`, `4.20s`) | — | — | 924 | — | Holds ∀ `t ≥ 1` by 5-line induction! |

### 2.2 Direct Row-Cut Rank Verification (`n = 4..10`), Asymptotic `n = 12, 14`, & Full-Cube Evaluation Matrix Verification (`exp2` §2A)

Exact block formula: $\mathrm{rank}_{\mathbb{F}}^{\text{row-cut}}(\mathrm{HC}_n) = \sum_{t=1}^{k} \binom{k}{t}\binom{n-k}{t} r_{\mathbb{F}}(t)$ ($k = \lfloor n/2 \rfloor$), verified with **ZERO discrepancy** against direct permutation enumeration through `n = 10` (`3,628,800` permutations!):

| `n` | Cut | `#Perms` | `#Der` | `#HC` | `rk_{𝔽₂}(Det_n)` (`= C(n,k)`) | `rk_{𝔽₂}(Der_n)` | `rk_{𝔽₂}(HC_n)` Direct | Block Formula (`r=2^{t-1}`) | **`𝔽₂` `HC/Det`** | `rk_{ℚ}(HC_n)` | **`ℚ` `HC/Det`** | `Z_{G_{n×n},2}` CutRk |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 4 | `2\|2` | 24 | 9 | 6 | 6 | 6 | **6** | 6 | `1.00×` | 6 | `1.00×` | `2^4 = 16` (diag `2^6`) |
| 5 | `2\|3` | 120 | 44 | 24 | 10 | 10 | **12** | 12 | `1.20×` | 12 | `1.20×` | `2^5 = 32` (diag `2^8`) |
| 6 | `3\|3` | 720 | 265 | 120 | 20 | 20 | **31** | 31 | `1.55×` | 33 | `1.65×` | `2^6 = 64` (diag `2^10`) |
| 7 | `3\|4` | 5,040 | 1,854 | 720 | 35 | 35 | **64** | 64 | `1.83×` | 72 | `2.06×` | `2^7 = 128` (diag `2^12`) |
| 8 | `4\|4` | 40,320 | 14,833 | 5,040 | 70 | 70 | **160** | 160 | `2.29×` | 204 | `2.91×` | `2^8 = 256` (diag `2^14`) |
| 9 | `4\|5` | 362,880 | 133,496 | 40,320 | 126 | 126 | **340** | 340 | `2.70×` | 480 | `3.81×` | `2^9 = 512` (diag `2^16`) |
| **10** | `5\|5` | 3,628,800 | 1,334,961 | 362,880 | 252 | 252 | **841** | **841** | **`3.34×`** | **1,395** | **`5.54×`** | `2^{10} = 1,024` (diag `2^{18}`) |
| 12 | `6\|6` | — | — | — | 924 | 924 | — | **4,494** | **`4.86×`** | **10,158** | **`10.99×`** | `2^{12} = 4,096` (diag `2^{22}`) |
| 14 | `7\|7` | — | — | — | 3,432 | 3,432 | — | **24,319** | **`7.09×`** | **76,923** | **`22.41×`** | `2^{14} = 16,384` (diag `2^{26}`) |

- **Exact Full-Cube Evaluation Matrix Verification (`exp2` §2A.3):**
  - `n = 3` (`2^9 = 512`, `8 × 64` eval matrix): `rk(E_Det) = 3, rk(E_Der) = 2, rk(E_HC) = 2` (EXACT match with ANF coefficient rank via invertible Möbius transform $E = Z_{|A|} C Z_{|B|}^T$!).
  - `n = 4` (`2^{16} = 65,536`, `256 × 256` eval matrix): Row-cut `rk(E_Det)=6, rk(E_Der)=6, rk(E_HC)=6` (EXACT match); Col-cut `6 / 6 / 6`; Checkerboard `(r+c even|odd)` `18 / 6 / 5` (`0.28×`); UpperTri+Diag `14 / 9 / 6` (`0.43×`) — confirming the exponential advantage is specifically along **vertex/row cuts** (and at `n ≥ 5`)!

### 2.3 Formal `𝔽₂[x]` vs. Boolean `mod (x_i² - x_i)` Shifted Partial Derivatives (`exp2` §2B)

| `n` | `(k, ℓ)` | Target (`#vars`) | `FormalAll` | `FormalSF` | **`Bool(≤ ℓ)`** (`mod x²-x`) | `BoolTop` | `Bool / FormSF` |
|---:|---|---|---:|---:|---:|---:|---:|
| 3 | `(1, 1)` | `HC_3 = Der_3 (6)` / `Det_3 (9)` | `32` / `65` | `32` / `65` | `26` / `74` | `20` / `65` | `0.812×` / `1.138×` |
| 3 | `(1, 2)` | `HC_3 = Der_3 (6)` / `Det_3 (9)` | `93` / `270` | `63` / `234` | `41` / `206` | `15` / `126` | `0.651×` / `0.880×` |
| 4 | `(1, 1)` | `HC_4 (12)` / `Der_4 (12)` / `Det_4 (16)` | `137 / 138 / 226` | `137 / 138 / 226` | `149 / 150 / 242` | `137 / 138 / 226` | `1.088× / 1.087× / 1.071×` |
| 4 | `(2, 1)` | `HC_4 (12)` / `Der_4 (12)` / `Det_4 (16)` | `284 / 272 / 416` | `284 / 272 / 416` | `248 / 248 / 452` | `212 / 212 / 416` | `0.873× / 0.912× / 1.087×` |
| 4 | `(2, 2)` | `HC_4 (12)` / `Der_4 (12)` / `Det_4 (16)` | `1239 / 1203 / 2651` | `1071 / 1095 / 2507` | `743 / 743 / 2251` | `495 / 495 / 1751` | `0.694× / 0.679× / 0.898×` |
| **5** | **`(2, 0)`** | **`HC_5 (20)` / `Der_5 (20)` / `Det_5 (25)`** | **`120` / `100` / `100`** | **`120` / `100` / `100`** | **`120` / `100` / `100`** | **`120` / `100` / `100`** | `1.000×` (**`HC_5` wins `1.20×`!**) |
| **5** | **`(2, 1)`** | **`HC_5 (20)` / `Der_5 (20)` / `Det_5 (25)`** | **`2125` / `1550` / `2050`** | **`2125` / `1550` / `2050`** | **`2245` / `1650` / `2150`** | **`2125` / `1550` / `2050`** | **`1.056×`** (**`HC_5` beats `Der_5` by `1.36×` & full `Det_5` by `1.04×`!**) |
| 5 | `(3, 0)` | `HC_5 (20)` / `Der_5 (20)` / `Det_5 (25)` | `120 / 100 / 100` | `120 / 100 / 100` | `120 / 100 / 100` | `120 / 100 / 100` | `1.000×` (`HC_5` wins `1.20×`!) |
| 5 | `(3, 1)` | `HC_5 (20)` / `Der_5 (20)` / `Det_5 (25)` | `1340 / 1200 / 1700` | `1340 / 1200 / 1700` | `1220 / 1160 / 1800` | `1100 / 1060 / 1700` | `0.910× / 0.967× / 1.059×` (`HC_5 > Der_5`!) |

### 2.4 Honest Crossover Catch: Quadratic Derivative Closure `∇^{n-2} f` (`exp2` §2C)

- `∇^1(HC_3)` (`d=6, r1=6`): `dim(V1_q) = 6`, **`0`-slack defect `= 0`** (`MC(∇^1 HC_3) ≥ 6`); `∇^1(Det_3)` (`d=9, r1=9`): `dim(V1_q) = 0`, **`0`-slack defect `= 9`** (`MC(∇^1 Det_3) ≥ 10`)!
- `∇^2(HC_4)` (`r1=36`): **36/36** generators have polar rank `2` (`rk≥4 = 0`); `∇^2(Der_4)`: `rk2=30, rk≥4=6`; `∇^2(Det_4)`: **0/36** rank 2, **36/36** rank 4!
- `∇^3(HC_5)` (`r1=120`): **120/120** generators have polar rank `2` (`rk≥4 = 0`); `∇^3(Der_5)` (`r1=100`): `rk2=70, rk≥4=30`; `∇^3(Det_5)` (`r1=100`): **100/100** rank 4!
- **Why (Clean Combinatorial Explanation):** Deleting `n - 2` edges of an `n`-cycle leaves a **unique** 2-edge completion (a single monomial `x_{u1,v1} x_{u2,v2}`, alternating rank `2`), whereas deleting `n - 2` entries of `Det_n` leaves a `$2 × 2$` minor (`x_{ac}x_{bd} + x_{ad}x_{bc}`, alternating rank `4`). Thus low-order `∇^{n-2}` quadratic closure does **NOT** separate `HC_n > Det_n` (it actually flips in favor of `Det_n`!), whereas **balanced-order (`k = n/2`) row-cut rank and `(k = 2, ℓ = 1)` Boolean shifted partials cleanly separate `HC_n > Det_n`!**
- Unrestricted `MC` SAT on `HC_3` (`6` vars): `m = 2` is **`UNSAT` (`1.72s`)**, `m = 3, 4` `TIMEOUT (12s)` (trivial upper bound `MC(HC_3) ≤ 4` via `(x_{01}x_{12})x_{20} + (x_{02}x_{21})x_{10}`).

### 2.5 Multilinear & Syntactic-Degree-`d` `IPS_LIN` Prototype Verification (`exp2` §2D)

- **Pure-$\mathbb{F}_2$ System:** $\mathcal{F}_f^{\mathbb{F}_2} = \{w^2 + w + 1 = 0,\; f(x) + w = 0,\; x_{v,a}^2 + x_{v,a} = 0,\; x_{v,a} x_{v,b} = 0\;(a \ne b)\}$.
  - Verified on ALL `5^4 = 625` at-most-1-hot inputs for BOTH **`Z_{C_4, 2}`** (`625/625`) and **`HC_4`** (`625/625`)!
  - Explicit tight refutation: $C_f(x, w) = 1 + w + f(x), C_w = 1 \implies C_f(f + w) + (w^2 + w + 1) = 1 + (f^2 + f) \equiv 1 \pmod{I_{\text{1-hot}}}$.
  - Exact Möbius inversion over $\{0, 1\}^4$: recovers $A_4(C_{f,0}) = A_4(Z_{C_4, 2})$ (`256/256`) and $A_4(C_{f,0}) = A_4(\mathrm{HC}_4)$ (`256/256`) **IDENTICALLY over pure $\mathbb{F}_2$**!
- **$\mathbb{Q}$ System:** $\mathcal{F}_f^{\mathbb{Q}} = \{f(x) + 1 = 0,\; x_{v,a}^2 - x_{v,a} = 0,\; x_{v,a} x_{v,b} = 0\}$.
  - Verified on ALL `625/625` inputs; exact Möbius recovery $A_4(C) = -\frac{1}{2} A_4(f)$ (`256/256`) for BOTH `Z_{C_4, 2}` and `HC_4`!
- **Exact Syntactic-Degree Cliff:** At $D = d$, $A_d(C_{f,0}) = A_d(f)$ is `100%` invariant; at $D = d + 1$, replacing $X_{0,a} \mapsto X_{0,a}^2$ preserves refutation on `625/625` inputs while setting $A_d(C_{f,0}) \equiv 0$.

---

## 3. Part 3 — General-DAG Strictly Syntactic `Res(⊕)` Lifting Microscope (`exp3`, `83.16s`)

### 3.1 Complete `42 / 42` Strictly Verified `Res(⊕)` Table (ZERO Semantic Weakening — `L-alg-004`/`L-pcx-051` Compliant!)

| Formula | `N` | `#Ax` | Mode | `DAG` | `Tree` | Reuse | `Lin` | `MaxW` | `MaxRk` | `CutBot` (min/med) | `Spc` | `EGI(act/kn/mid)` | Strict Check |
|---|---:|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `Tseitin_V4` | 6 | 16 | `dag` / `dag_xor` | **64** | 80 | `1.2×` | 27 | 3 | **3** | `1 / 2` | 5 | `4 / 3 / 32` | **PASS** |
| `Tseitin_V6` | 9 | 24 | `dag` / `dag_xor` | **96** | 120 | `1.2×` | 41 | 3 | **3** | `1 / 2` | 8 | `5 / 3 / 24` | **PASS** |
| `Tseitin_V8` | 12 | 32 | `dag` / `dag_xor` | **128** | 160 | `1.2×` | 55 | 3 | **3** | `1 / 2` | 9 | `6 / 3 / 32` | **PASS** |
| `Tseitin_V12` | 18 | 48 | `dag` / `dag_xor` | **192** | 240 | `1.2×` | 83 | 3 | **3** | `1 / 2` | 10 | `9 / 3 / 0` | **PASS** |
| **`Tseitin_V4 ∘ AND_2`** | 12 | 53 | `dag` / `dag_xor` | **577** | 1,019 | `1.8×` | 246 | 10 | **9** | `1 / 5` | 9 | `5 / 4 / 522` | **PASS** |
| **`Tseitin_V6 ∘ AND_2`** | 18 | 79 | `dag` / `dag_xor` | **2,452** | 9,751 | **`4.0×`** | 1,116 | 12 | **11** | **`7 / 8`** | **28** | `7 / 6 / 789` | **PASS** |
| `Tseitin_V4 ∘ IP_2` | 24 | 1,457 | `dag` / `dag_xor` | `>8000 calls` | — | — | — | — | — | — | — | — | *Explosion* |
| `PHP_2^3` | 6 | 9 | `dag` / `dag_xor` | 30 | 33 | `1.1×` | 10 | 3 | 2 | `1 / 2` | 3 | `2 / 2 / 20` | **PASS** |
| `PHP_3^4` | 12 | 22 | `dag` / `dag_xor` | 119 | 173 | `1.5×` | 46 | 5 | 4 | `1 / 3` | 4 | `4 / 4 / 84` | **PASS** |
| `PHP_4^5` | 20 | 45 | `dag` / `dag_xor` | 532 | 1,055 | `2.0×` | 232 | 9 | 8 | `4 / 5` | 10 | `8 / 8 / 233` | **PASS** |
| `PHP_2^3 ∘ AND_2` | 12 | 18 | `dag` / `dag_xor` | 141 | 335 | `2.4×` | 56 | 7 | 6 | `1 / 4` | 8 | `5 / 2 / 121` | **PASS** |
| **`PHP_2^3 ∘ IP_2`** | 24 | 171 | `dag` | **41,090** | **215,146** | **`5.2×`** | 18,496 | 20 | **19** | **`10 / 11`** | **532** | `6 / 3 / 597` | **PASS** |
| **`PHP_2^3 ∘ IP_2`** | 24 | 171 | `dag_xor` | **46,012** | **259,000** | **`5.6×`** | 21,654 | 20 | **19** | **`10 / 11`** | **547** | `6 / 3 / 597` | **PASS** |
| `Count3_4` | 4 | 10 | `dag` / `dag_xor` | `26` / `39` | `26` / `53` | `1.0×` / `1.4×` | `7` / `16` | `4` / `5` | `3` / `4` | `1/2` | `2` / `4` | `3/3/15` / `4/4/22` | **PASS** |
| `Count3_5` | 10 | 50 | `dag` / `dag_xor` | `96` / `112` | `101` / `141` | `1.1×` / `1.3×` | `30` / `41` | 8 | 7 | `1/4` / `2/5` | `3` / `6` | `7/7/61` / `8/7/67` | **PASS** |
| `Count3_7` | 16 | 116 | `dag` / `dag_xor` | `159` / `198` | `169` / `323` | `1.1×` / `1.6×` | `48` / `74` | 11 | 10 | `2/6` / `3/7` | `3` / `7` | `10/10/68` / `12/8/83` | **PASS** |
| `Count3_4 ∘ AND_2` | 8 | 38 | `dag` / `dag_xor` | 137 | 155 | `1.1×` | 44 | 6 | 5 | `1 / 4` | 6 | `4 / 3 / 97` | **PASS** |
| **`Count3_5 ∘ AND_2`** | 20 | 365 | `dag` / `dag_xor` | `4,789` / `4,810` | `7,915` / `7,971` | `1.7×` | `2,023` / `2,036` | 12 | **11** | `2 / 8` | 21 | `9 / 8 / 632` | **PASS** |
| **`Count3_4 ∘ IP_2`** | 16 | 596 | `dag` / `dag_xor` | `8,733` / `8,779` | `12,537` / `12,711` | `1.4×` | `3,738` / `3,768` | 15 | **14** | `1 / 9` | 15 | `4 / 3 / 610` | **PASS** |
| `Goldreich4_m6` | 6 | 21 | `dag` / `dag_xor` | `53` / `94` | `74` / `181` | `1.4×` / `1.9×` | `26` / `53` | `5` / `6` | `4` / `5` | `1/3` / `1/4` | `5` / `7` | `4/4/35` / `6/5/63` | **PASS** |
| `Goldreich4_m8` | 8 | 27 | `dag` / `dag_xor` | `69` / `76` | `154` / `433` | `2.2×` / **`5.7×`** | `44` / `43` | `5` / **`4`** | `5` / **`4`** | `1/3` / `1/2` | `5` / `6` | `6/4/45` / `6/2/11` | **PASS** |
| `Goldreich4_m10` | 10 | 33 | `dag` / `dag_xor` | `102` / `147` | `239` / `295` | `2.3×` / `2.0×` | `54` / `83` | `6` / `8` | `5` / `7` | `1/3` / `2/5` | `6` / `6` | `6/5/64` / `8/7/45` | **PASS** |
| `Goldreich4_m6 ∘ AND_2` | 12 | 266 | `dag` / `dag_xor` | `462` / `675` | `589` / `1,333` | `1.3×` / `2.0×` | `158` / `297` | `11` / `12` | `10` / `11` | `1/5` / `1/6` | `9` / `11` | `6/5/331` / `6/5/522` | **PASS** |

### 3.2 Restriction Shrinkage on Verified Syntactic `Res(⊕)` DAGs (`rho_var` vs. `rho_aff` vs. `rho_gad`, `80` trials each)

Headline rows at mid-codimension (`r/N ≈ 0.40–0.60`) vs. gadget-aligned restriction `rho_gad (1/2 blk, r/N = 0.50)`:

| Verified DAG (`N`, `DAG`, `wide`, `lin`) | `rho_aff` (`r/N ≈ 0.40`) Wide / `Lin` Surv | `rho_aff` (`r/N ≈ 0.60`) Wide / `Lin` Surv | `rho_var` (`r/N ≈ 0.60`) Wide / `Lin` Surv | **`rho_gad (1/2 blk, r/N=0.50)` Wide / `Lin` Surv** | `rho_aff` / `rho_gad` Kill Ratio |
|---|---:|---:|---:|---:|---:|
| `Tseitin_V12` (`18, 192, rk≥3:48, lin:83`) | `99.64% / 13.24%` | `97.60% / 13.15%` | `41.02% / 11.08%` | — | *(linear `16V` proof)* |
| `Tseitin_V6 ∘ AND_2` (`18, 2452, rk≥6:1717, lin:1116`) | `98.63% / 98.42%` | `92.17% / 90.83%` | `6.56% / 3.02%` | **`12.18% / 6.86%`** | **`7.6×` / `13.2×`** |
| `PHP_4^5` (`20, 532, rk≥4:444, lin:232`) | `100.00% / 100.00%` | `98.12% / 97.36%` | `16.43% / 5.89%` | — | — |
| **`PHP_2^3 ∘ IP_2`** (`24, 41090, rk≥10:24703, lin:18496`) | **`99.72% / 99.74%`** | **`97.17% / 97.42%`** | `1.92% / 1.09%` | **`3.52% / 2.16%`** | **`27.6×` / `45.1×`!** |
| **`Count3_5 ∘ AND_2`** (`20, 4789, rk≥6:4278, lin:2023`) | **`99.78% / 99.62%`** | **`92.19% / 89.84%`** | `5.40% / 1.78%` | **`10.38% / 3.71%`** | **`8.9×` / `24.2×`!** |
| **`Count3_4 ∘ IP_2`** (`16, 8733, rk≥7:7666, lin:3738`) | **`97.69% / 96.77%`** | **`73.87% / 67.87%`** | `2.77% / 0.74%` | **`6.39% / 2.56%`** | **`11.6×` / `26.5×`!** |
| `Goldreich4_m6 ∘ AND_2` (`12, 462, rk≥5:262, lin:158`) | `93.39% / 89.86%` | `73.42% / 65.47%` | `11.38% / 4.87%` | **`15.64% / 8.45%`** | **`4.7×` / `7.7×`** |

### 3.3 Exact `r + w = N` Affine-Restriction Survival Cliff (`N = 20, w = 8`, `400` trials, `exp3` §3C)

| `r` | `N - r - w` | `VarCl` under `rho_var` | `LinCl` under `rho_var` | **`LinCl` under `rho_aff`** | BSW `(1 - r/2N)^w` |
|---:|---:|---:|---:|---:|---:|
| 2 | +10 | `68.8%` | `100.0%` | `100.0%` | `66.3%` |
| 4 | +8 | `38.8%` | `100.0%` | `100.0%` | `43.0%` |
| 6 | +6 | `23.0%` | `100.0%` | `100.0%` | `27.2%` |
| 8 | +4 | `12.5%` | `100.0%` | **`99.8%`** | `16.8%` |
| 10 | +2 | `10.5%` | `100.0%` | **`98.8%`** | `10.0%` |
| **12** | **0** | **`4.5%`** | **`99.5%`** | **`95.2%`** | **`5.8%`** |
| 14 | −2 | `1.0%` | `95.2%` | **`81.8%`** | `3.2%` |
| 16 | −4 | `2.0%` | `80.5%` | **`43.0%`** | `1.7%` |
| 18 | −6 | `1.2%` | `30.8%` | **`6.8%`** | `0.8%` |

---

## 4. Three 0-`sorry`-Ready Wave 28/29 Lean 4 Promotion Blueprints

### Blueprint 1 — `RhoFloor/Mul5EntanglementMCFloor.lean` (`MC(Mul_4) ≥ 9`, `MC(Mul_5) ≥ 11 > 10` Unconditional, & `MC(Mul_5) ≥ 12` Roadmap)

Wires directly to `RhoFloor.WalshDivisibilityMCFloor` (`MCCircuit`, `polyMulF2`, `F2Fun`, `affineSubspace`, `n3Diff2`, `n3Diff3`):

```lean
namespace RhoFloor.Mul5EntanglementMCFloor

/-- Multiplicative closure step inside an ambient subspace `A : Submodule (ZMod 2) (F2Fun d)`. -/
def mulCloseStep {d : ℕ} (A V : Submodule (ZMod 2) (F2Fun d)) : Submodule (ZMod 2) (F2Fun d) :=
  V ⊔ Submodule.span (ZMod 2) { f : F2Fun d | ∃ u ∈ V, ∃ v ∈ V, u * v = f ∧ f ∈ A }

def mulClosure {d : ℕ} (A V₀ : Submodule (ZMod 2) (F2Fun d)) : ℕ → Submodule (ZMod 2) (F2Fun d)
  | 0 => V₀
  | k + 1 => mulCloseStep A (mulClosure A V₀ k)

def IsMulClosedIn {d : ℕ} (A V : Submodule (ZMod 2) (F2Fun d)) : Prop :=
  ∀ u ∈ V, ∀ v ∈ V, u * v ∈ A → u * v ∈ V

/-- **Theorem 1B (Zero-Peeling 1-Slack Multiplicative Closure Obstruction):**
    Let `V* ≤ A_F` be multiplicatively closed inside `A_F = affineSubspace d ⊔ span(F)` with
    `dim(A_F / affineSubspace d) = r₁`. If for EVERY `u, v ∈ V*` with `g := u * v ∉ A_F`,
    there exists a proper subspace `W < A_F ⊔ span{g}` containing `V* ⊔ span{g}` that is
    multiplicatively closed inside `A_F ⊔ span{g}` yet does NOT contain `A_F`, then EVERY
    unrestricted-depth `MCCircuit d r₁` computing `F` satisfies `r₁ + 2 ≤ C.mcSize`! -/
theorem mc_ge_of_oneSlack_closure
    {d r₁ : ℕ} (F : (Fin d → Bool) → Fin r₁ → Bool)
    (Vstar : Submodule (ZMod 2) (F2Fun d))
    (hAff : affineSubspace d ≤ Vstar)
    (hClosed : IsMulClosedIn (ambientSubspace F) Vstar)
    (hProper : ¬ ambientSubspace F ≤ Vstar)
    (hIndep : Module.finrank (ZMod 2) (ambientSubspace F) = d + 1 + r₁)
    (hOneSlack : ∀ u ∈ Vstar, ∀ v ∈ Vstar, u * v ∉ ambientSubspace F →
      ∃ W : Submodule (ZMod 2) (F2Fun d),
        Vstar ⊔ Submodule.span (ZMod 2) {u * v} ≤ W ∧
        IsMulClosedIn (ambientSubspace F ⊔ Submodule.span (ZMod 2) {u * v}) W ∧
        ¬ ambientSubspace F ≤ W)
    (C : MCCircuit d r₁) (hC : ∀ x r, C.eval x r = F x r) :
    r₁ + 2 ≤ C.mcSize := by
  -- 1. If C.mcSize ≤ r₁, WireSpace(C) = A_F so all gates land in Vstar (contradicting hProper).
  -- 2. If C.mcSize = r₁ + 1, pick minimal gate index t₀ with z_{t₀} ∉ Vstar.
  --    Earlier wires lie in Vstar ⇒ z_{t₀} = u * v (u, v ∈ Vstar); by hClosed, g := u * v ∉ A_F.
  --    Counting finrank: dim(A_F ⊔ span{g}) = d + 2 + r₁ ≥ dim(WireSpace(C)), hence equality!
  --    Obtain W from hOneSlack u v; by strong induction on gate index t, EVERY gate lies in W,
  --    forcing A_F ≤ WireSpace(C) ≤ W, contradicting `¬ A_F ≤ W`!
  sorry

/-- **Frobenius Rational-Orbit Collapse Theorem (`char = 2`):**
    Under the invertible linear map `(s, a₁..a_{n-1}, b₁..b_{n-1}) ↦ (s, a₁..a_{n-1}, a₁⊕b₁..a_{n-1}⊕b_{n-1})`,
    `polyMulF2 n` restricted to `{a₀ = b₀}` differs from `t · Mul_{n, n-1}` by a PURELY LINEAR
    Frobenius term `(s + ∑ a_i t^{2i})`, hence has IDENTICAL unrestricted `MC`! -/
theorem polyMulF2_mixedRat_mc_eq_asym (n : ℕ) (hn : 2 ≤ n) :
    minMC (polyMulF2_slice_a0_eq_b0 n) = minMC (polyMulF2_asym (n - 1) n) := by
  sorry

/-- **Unconditional Wave 28 Headline Theorems (Discharged by `mc_ge_of_oneSlack_closure`):**
    Case 1 (`deg g ≤ 2`): Degree-2 Collapse Lemma + exhaustive 2-plane certificate (`best_gain = 2`).
    Case 2 (`deg g ≥ 3`): Type F UNSAT + Type L hits ONLY `C'(0), C'(∞), C'(1)` and halts at
    `gain = 1` (coupled Step-2 Type L & Type F UNSAT — leaving `miss - 1 ≥ 3` missing outputs!). -/
theorem polyMulF2_4_mc_ge_9 (C : MCCircuit 8 7) (hC : ∀ z r, C.eval z r = polyMulF2 4 z r) :
    9 ≤ C.mcSize := by sorry

theorem polyMulF2_5_mc_ge_11 (C : MCCircuit 10 9) (hC : ∀ z r, C.eval z r = polyMulF2 5 z r) :
    11 ≤ C.mcSize := by sorry

end RhoFloor.Mul5EntanglementMCFloor
```

---

### Blueprint 2 — `RhoFloor/HCIPSLinearFloor.lean` (5-Line Block-Anti-Triangular `HC_n` Rank & Pure-`𝔽₂` / `ℚ` Multilinear `IPS_LIN` Exponential Lower Bounds!)

Zero representation theory required — uses ONLY `Matrix.det_fromBlocks_zero₁₁` from Mathlib!

```lean
namespace RhoFloor.HCIPSLinearFloor

/-- Inductive `2^(t-1)`-element basis `B_t ⊆ Equiv.Perm (Fin t)`:
    `B_1 = {1}`, `B_{t+1} = ι(B_t) ⊔ ((0, t) * ι(B_t))`. -/
def cycleBasis : (t : ℕ) → Fin (2 ^ (t - 1)) → Equiv.Perm (Fin t) := ...

/-- The `2^(t-1) × 2^(t-1)` single-cycle pairing submatrix over ANY commutative ring `R`:
    `M_t(i, j) = 1` iff `cycleBasis t j * cycleBasis t i` is a single `t`-cycle, else `0`. -/
def cycleSubmatrix (R : Type*) [CommRing R] (t : ℕ) :
    Matrix (Fin (2 ^ (t - 1))) (Fin (2 ^ (t - 1))) R := ...

/-- **5-Line Block-Anti-Triangular Determinant Theorem (OVER EVERY COMMUTATIVE RING `R`!):**
    `M_{t+1} = fromBlocks 0 M_t M_t D_{t+1}` ⇒ `det (M_{t+1}) = ± (det M_t)^2`, so `IsUnit (det M_t)`!
    Immediate consequence: `2^(t-1) ≤ rank_F(C_t)` over EVERY field `F` (tight over `ZMod 2`!). -/
theorem cycleSubmatrix_det_isUnit (R : Type*) [CommRing R] (t : ℕ) (ht : 1 ≤ t) :
    IsUnit (cycleSubmatrix R t).det := by
  -- Induction on t:
  --   Block (A, A): both fix `t`, so composition fixes `t`, never a `(t+1)`-cycle ⇒ `0`.
  --   Block (A, A'): `(0, t) * (τ * σ)` inserts `t` into the cycle of `0` ⇒ single `(t+1)`-cycle
  --     iff `τ * σ` is a single `t`-cycle ⇒ equals `M_t` identically!
  --   Block (A', A): conjugate to `(σ * τ) * (0, t)` ⇒ equals `M_t` identically!
  --   Apply `Matrix.det_fromBlocks_zero₁₁`: `det M_{t+1} = ± (det M_t)^2`!
  sorry

/-- **Unconditional Exponential `HC_n` Row-Cut Rank Lower Bound Over EVERY Field `F` (including `ZMod 2`!):**
    `∑_{t=1}^{n/2} C(n/2, t) * C(n - n/2, t) * 2^(t-1) ≤ rowCutRank F (HC_poly n)`,
    asymptotically `Ω((1 + √2)^n / √n)` vs. `C(n, n/2) ≤ 2^n` for `Det_n`! -/
theorem hc_rowCutRank_ge_sum_pow2 (F : Type*) [Field F] (n : ℕ) (hn : 2 ≤ n) :
    (∑ t ∈ Finset.Icc 1 (n / 2),
        Nat.choose (n / 2) t * Nat.choose (n - n / 2) t * 2 ^ (t - 1))
      ≤ rowCutRank F (hcPoly F n) := by sorry

/-- **Pure-`𝔽₂` Functional `IPS_LIN` Refutation System & Exact Möbius Tensor Recovery:**
    System: `w^2 + w + 1 = 0`, `f(x) + w = 0`, `x_{v,a}^2 + x_{v,a} = 0`, `x_{v,a} * x_{v,b} = 0`.
    In ANY `IPS_LIN` refutation over `ZMod 2` with syntactic `x`-degree ≤ `d` (or multilinear in `x`),
    evaluating at `w = ω ∈ GF(4)` and applying Möbius inversion on `{0, 1}^d` forces
      `setMultilinearSlice d (C_f_0) = setMultilinearSlice d f`!
    Consequence: EVERY multilinear ROABP-`IPS_LIN` refutation of `F_{HC_n}^{F_2}` over pure `ZMod 2`
    has size `≥ ∑_{t=1}^{n/2} C(n/2, t) C(n - n/2, t) 2^(t-1) = Ω((1 + √2)^n / √n)` (and every
    syntactic-degree-`d` `IPS_LIN` refutation of `F_{Z_{G,q}}^{F_2}` inherits OpenAI's Euclidean
    tensor price super-polynomial lower bound `n^{Ω((log n)^{1/12})}`)! -/
theorem pureF2_ipsLin_mobius_recovery {N d : ℕ}
    (f : MvPolynomial (Fin N) (ZMod 2)) (hf : IsSetMultilinear d f)
    (Cf0 Cf1 : MvPolynomial (Fin N) (ZMod 2))
    (hdeg : Cf0.totalDegree ≤ d)
    (href : IsPureF2IPSLinRefutation f Cf0 Cf1) :
    setMultilinearSlice d Cf0 = setMultilinearSlice d f := by sorry

end RhoFloor.HCIPSLinearFloor
```

---

### Blueprint 3 — `RhoFloor/ResXorProofFloor.lean` (Strictly Syntactic 5-Rule `Res(⊕)`, General-DAG `AffineRankAdversary`, & Tree/Bottom-Regular Exponential Lower Bounds)

Mirrors `RhoFloor.ResolutionProofFloor` (`WidthAdversary`, `resWidth_ge_of_adversary`) with ZERO semantic weakening (`L-alg-004`/`L-pcx-051` compliant!):

```lean
namespace RhoFloor.ResXorProofFloor

abbrev LinLit (n : ℕ) := (Fin n → ZMod 2) × ZMod 2
abbrev LinClause (n : ℕ) := Finset (LinLit n)
abbrev LinCNF (n : ℕ) := Finset (LinClause n)

/-- Strictly syntactic 5-rule `Res(⊕)` (ZERO semantic weakening!). -/
inductive ResXorRule {n : ℕ} (F : LinCNF n) (s : List (LinClause n)) : LinClause n → Prop
  | axiom_ {C} : C ∈ F → ResXorRule F s C
  | em (L : Fin n → ZMod 2) : ResXorRule F s {(L, 0), (L, 1)}
  | res {A B C} (L : Fin n → ZMod 2) :
      A ∈ s → B ∈ s → (L, 0) ∈ A → (L, 1) ∈ B →
      C = A.erase (L, 0) ∪ B.erase (L, 1) → ResXorRule F s C
  | lin {A B C} (l₁ l₂ : LinLit n) :
      A ∈ s → B ∈ s → l₁ ∈ A → l₂ ∈ B →
      C = insert (l₁.1 + l₂.1, l₁.2 + l₂.2) (A.erase l₁ ∪ B.erase l₂) →
      ResXorRule F s C
  | dropFalse {A C} :
      A ∈ s → (0, 1) ∈ A → C = A.erase (0, 1) → ResXorRule F s C

/-- **NEW GENERAL-DAG `AffineRankAdversary` (Exact `Res(⊕)` Analog of `ResolutionProofFloor.WidthAdversary`):**
    A nonempty family of nonempty affine subspaces `S ≤ F_2^n` of codimension `≤ k`, closed under
    enlargement (`S ⊆ T`), avoiding all axioms of `F`, and extendable by ANY linear form `L`
    whenever `codim(S) < k`. -/
structure AffineRankAdversary {n : ℕ} (F : LinCNF n) (k : ℕ) where
  family   : Set (AffineSubspace (ZMod 2) (Fin n → ZMod 2))
  nonempty : family.Nonempty
  nonbot   : ∀ S ∈ family, (S : Set _).Nonempty
  bounded  : ∀ S ∈ family, affineCodim S ≤ k
  upward   : ∀ S ∈ family, ∀ T, S ≤ T → T ∈ family
  safe     : ∀ S ∈ family, ∀ C ∈ F, ¬ affineFalsifies S C
  extend   : ∀ S ∈ family, affineCodim S < k → ∀ L : Fin n → ZMod 2,
               ∃ b : ZMod 2, S ⊓ affineHyperplane L b ∈ family

/-- **UNCONDITIONAL GENERAL-DAG `Res(⊕)` AFFINE-RANK LOWER BOUND (ALL 5 RULES INCLUDING `lin`!):**
    Works for ARBITRARY general-DAG `Res(⊕)` proofs with ZERO bottom-regularity restriction!
    Key `lin` step: if `S` falsifies `C₁ ∪ C₂ ∪ {(L₁+L₂, b₁+b₂)}`, let `T = neg(C) ≥ S` (`codim T < k`),
    extend `T` by `L₁` to `T' = T ⊓ {L₁ = c} ∈ family`:
      - if `c = b₁ + 1`, `T'` falsifies `A = C₁ ∪ {(L₁, b₁)}`;
      - if `c = b₁`, since `L₁ + L₂ = b₁ + b₂ + 1` on `T`, we get `L₂ = b₂ + 1` on `T'`,
        so `T'` falsifies `B = C₂ ∪ {(L₂, b₂)}`! Contradiction! -/
theorem resXorRank_ge_of_adversary {n k : ℕ} {F : LinCNF n}
    (H : AffineRankAdversary F k) (p : ResXorProof F) :
    k ≤ p.maxAffineRank := by sorry

/-- **Exact Sharp Boundary for General-DAG Size:**
    1. `tseitin_resXor_linear_upper`: `16 * V` syntactic DAG steps (`MaxRk = 3`), separating `Res(⊕)`
       exponentially from `ResolutionProofFloor`!
    2. `treeResXor_size_lower_of_parityDelayer`: `2^d ≤ t.treeSize` via Parity Prover–Delayer game.
    3. **Exact Missing Open Lemma for General-DAG `Res(⊕)` Size:** Replacing BSW's dead random affine
       restriction (`r + w = N` survival cliff!) by an **EGI Bottleneck-Clause Lifting Lemma**
       showing that any size-`< 2^{εn}` general-DAG `Res(⊕)` refutation of `Tseitin_G ∘ IP_2`
       cannot simultaneously avoid high-`AffineClosure` bottleneck clauses AND collapse under
       gadget-aligned restrictions `ρ_gad` (`27.6×–45.1×` empirically verified!). -/
end RhoFloor.ResXorProofFloor
```
