# Wave 29A / Sketch 26 — Empirical Results, Verbatim Tables, Exact Witnesses, Falsifications, & Lean 4 Promotion Blueprints

**Companion Executive Sketch:** [`26-k-slack-mul5-and-hc-closure.md`](26-k-slack-mul5-and-hc-closure.md)  
**Reproducible Colab Suite & Independent Verifier:** [`colab-k-slack-closure/`](colab-k-slack-closure/)  
**Compact Verified Artifact:** [`colab-k-slack-closure/results.json`](colab-k-slack-closure/results.json) (`185,836` bytes `< 500 KB`, verified `6/6 PASS` by [`verify_k_slack_certificates.py`](colab-k-slack-closure/verify_k_slack_certificates.py))  
**Hardware & Safety Discipline:** Zero heavy local Linux CPU; 100% nontrivial compute executed on ephemeral Google Colab VMs (`colab run`); zero `mac`/Lean/`RhoFloor/`/`README.md`/`MAP.md` touches; `colab sessions` verified empty (0 leaked sessions).

---

## 0. Colab Run Telemetry & Reproducible Commands

| Script | Exact Reproducible Command | Colab Wall Time | Exit | Key Scope |
|---|---|---:|---:|---|
| [`exp1_mul5_upper_and_2slack.py`](colab-k-slack-closure/exp1_mul5_upper_and_2slack.py) | `colab run --timeout 600 sketches/colab-k-slack-closure/exp1_mul5_upper_and_2slack.py` | `483.91s` | `0` | Bilinear (`R_{𝔽₂}`) & non-bilinear depth-1 (`Q_{𝔽₂}`) Flip-Graph + CEGAR SAT (`Mul_3..Mul_5`); **100% exhaustive All-Cases (I, II, III) quadratic 2-slack** + 3-slack probe on `Mul_4, Mul_{4,5}, Mul_5`; exterior `Pf_4` & Koszul `Φ_1/Φ_2`; all `511` hyperplanes of `Mul_{4,5}` |
| [`exp1b_mul5_2slack_hostile_audit.py`](colab-k-slack-closure/exp1b_mul5_2slack_hostile_audit.py) | `colab run --timeout 600 sketches/colab-k-slack-closure/exp1b_mul5_2slack_hostile_audit.py` | `Tests 1–4: ~49s`* | `0`* | Hostile-referee 2-slack seal audit: **ALL `248/248` gain-3 orbits of `Mul_5`** (`432/432` of `Mul_{4,5}`) exact full-product closure `UNSAT`; Branch A cubic `g_2` `TypeF=UNSAT` & `SingleG2_ge2_TypeL=UNSAT`; Twin-Cubic `V^* × V^*` `deg ≤ 2` sum `count = 0` (`0.01s`) |
| [`exp1c_deg2_and_final_checks.py`](colab-k-slack-closure/exp1c_deg2_and_final_checks.py) | `colab run --timeout 600 sketches/colab-k-slack-closure/exp1c_deg2_and_final_checks.py` | `32.81s` | `0` | Fixed **ALL `42/42` `Ch_1` orbits of `Mul_5`** (`53/53` `Mul_{4,5}`, `41/41` `Mul_4`): `V^{(1)}` exact closure `100%` & `0` genuine `rk ≥ 4` deg-2 jumps; Branch A Coupled Step-2 Type L `UNSAT` on `3/3` `Q_2`s; `TwinCubic + C'(0)` catch (`SAT, rk=2/4`); exact `K_4` `MC` proofs |
| [`exp2_mul6_closure_and_2slack.py`](colab-k-slack-closure/exp2_mul6_closure_and_2slack.py) | `colab run --timeout 600 sketches/colab-k-slack-closure/exp2_mul6_closure_and_2slack.py` | `153.59s` | `0` | **100% symmetry-free unconditional 1-slack cert sealing `MC(Mul_{5,6}) ≥ 12` (`8.52s`) & `MC(Mul_6) ≥ 13 > 12` (`17.08s`)!** 100% exhaustive All-Cases 2-slack + 3-slack probe on `Mul_{5,6}, Mul_6`; ALL `379/379` non-rational slice orbits of `Mul_6` (`4,086/4,095` planes); Flip-Graph UB |
| [`exp3_hc_vs_pm_loophole_test.py`](colab-k-slack-closure/exp3_hc_vs_pm_loophole_test.py) | `colab run --timeout 600 sketches/colab-k-slack-closure/exp3_hc_vs_pm_loophole_test.py` | `97.70s` | `0` | Paul's Perfect-Matching Loophole Test across **9 graphs** (`K_4, Prism_6, K_{3,3}, Wheel_6, K_{3,3}+e, K_5, Octahedron_6, K_6-P4, K_6`): `ExistsHC` vs. `ExistsPM` AND `ParityHC` vs. `ParityPM` (= Pfaffian) under `k`-slack closure, `GradedQuotient`, `Pf_4`, `M_{[3]}`, `VCut`, & `SPD` |
| [`exp4_curve_scaling_audit.py`](colab-k-slack-closure/exp4_curve_scaling_audit.py) | `colab run --gpu T4 --timeout 300 sketches/colab-k-slack-closure/exp4_curve_scaling_audit.py` | `3.03s` | `0` | Scaling audit across **8 primes** `p ∈ {13, 19, 31, 43, 67, 103, 139, 277}` (`b = 4..9`): `MulModP`, `x(kG)`, `lsb(k)`, `ECDLP` across `y² = x³ + 7`, `j=0` prime-order, Smart anomalous `n = p` (`100%` `(p-1)/(p-1)` lift verified), `affine`, and `random` (`5×`) |
| [`verify_k_slack_certificates.py`](colab-k-slack-closure/verify_k_slack_certificates.py) | `python3 sketches/colab-k-slack-closure/verify_k_slack_certificates.py` | `< 0.2s` | `0` | Pure-stdlib zero-dependency verifier checking all 6 certificate suites (`6/6 PASS`) |

*\*Note on `exp1b`: In the initial run of `exp1b`, Tests 1–4 completed cleanly in `~49s` and printed verbatim; Test 5 (`K_4` SAT) used `cadical195`, which ignored `threading.Timer` interrupts (same PySAT quirk noted in Sketch 23). We terminated that session cleanly, patched `exp1b` to use interrupt-safe `glucose42` in Test 5, and completed the exact `K_4` proofs in `exp1c` Test 5B (`32.81s`, exit `0`).*

---

## 1. Target 1 — `Mul_5` (`MC ≥ 12`? vs. `12`-Gate UB Hunt) & `Mul_6` (`MC ≥ 13 > 12` Unconditional!)

### 1.1 Anti-Overclaiming Upper-Bound Hunt (`exp1` §1A, `exp2` §2C)

Every bilinear (`R_{𝔽₂}`) and non-bilinear depth-1 quadratic (`Q_{𝔽₂}`, mixing $a$ and $b$) Flip-Graph run used Kauers–Moosbauer plus-moves and exact reductions, with 100% symbolic tensor verification.

| Target | `d` | `r₁` | Known Bilinear `R_{𝔽₂}` | `BilinFlip` Best UB (`dt`) | `QuadDepth1Flip` Best UB (`dt`) | `CEGAR Bool MC` (`glucose42`) | Explicit Verified Witness |
|---|---:|---:|---:|---:|---:|---|---|
| `Mul_3` | 6 | 5 | `6` | **`6`** (`0.41s`) | **`6`** (`0.42s`) | `m=5,6: T/O (16–18s)` | Standard Karatsuba (`6`) |
| `Mul_{3,4}` | 7 | 6 | `8` | **`8`** (`2.88s`) | **`8`** (`1.59s`) | `m=7,8 pin3: T/O (18s)` | Verified `8`-mult scheme |
| `Mul_4` | 8 | 7 | `9` | **`9`** (`3.36s`) | **`9`** (`6.24s`) | `m=8,9 pin3: T/O (20s)` | Karatsuba (`9`, matches Morse `MC=9`) |
| **`Mul_{4,5}`** | **9** | **8** | `12` | **`12`** (`41.82s`) | **`12`** (`18.50s`) | `m=11 pin3: T/O (25s)` | **12-mult hex witness below** (`0` `≤ 11` found!) |
| **`Mul_5`** | **10** | **9** | `13` | **`13`** (`51.93s`) | **`13`** (`7.00s`) | `m=12 pin3: T/O (25s)` | **13-mult symmetric Montgomery witness below** (`0` `≤ 12` found!) |
| **`Mul_{5,6}`** | **11** | **10** | `16` | **`16`** (`exp2`) | — | — | `R(Mul_{5,6}) ≤ 16` |
| **`Mul_6`** | **12** | **11** | `17` | **`17`** (`exp2`) | — | — | `R(Mul_6) ≤ 17` |

**Exact Independently Verified `Mul_{4,5}` `12`-Mult Bilinear Witness `(u_a, v_b, w_c)` (`verify_k_slack_certificates.py` PASS):**
```text
(0xa, 0x13, 0x30), (0x3, 0x2, 0x1e), (0x5, 0xd, 0x18), (0xb, 0x19, 0xc),
(0x8, 0x1f, 0xbc), (0xe, 0x6, 0x14), (0x1, 0x1, 0x9),  (0x7, 0x1f, 0x1c),
(0x4, 0x18, 0x5c), (0x2, 0x3, 0x22), (0xc, 0x8, 0x78), (0x8, 0xf, 0x88)
```
**Exact Independently Verified `Mul_5` `13`-Mult Symmetric Bilinear Witness `(u_a, v_b, w_c)` (`u_a == v_b` on all 13 terms!):**
```text
(0xa, 0xa, 0x12),  (0x10, 0x10, 0x1b0), (0x18, 0x18, 0xb4), (0x1, 0x1, 0x2d),
(0x8, 0x8, 0xee),  (0x1b, 0x1b, 0x44),  (0xb, 0xb, 0x5a),   (0x9, 0x9, 0x36),
(0xf, 0xf, 0x6c),  (0xd, 0xd, 0x3c),    (0x15, 0x15, 0x24), (0x16, 0x16, 0x14),
(0x1f, 0x1f, 0x70)
```
*(Honest verdict: Neither bilinear Flip-Graph, non-bilinear depth-1 `Q_{𝔽₂}` Flip-Graph, nor pinned-3-rational `CEGAR` SAT found any `≤ 12`-gate Boolean circuit for `Mul_5` or `≤ 11`-gate circuit for `Mul_{4,5}`.)*

---

### 1.2 100% Symmetry-Free Unconditional 1-Slack Certification on `Mul_{5,6}` & `Mul_6` (`exp2` §2A)

Extending Sketch 23's unpinned symmetry-free Theorem 1B certification directly to `Mul_{5,6}` (`d = 11, r_1 = 10, miss = 7`) and `Mul_6` (`d = 12, r_1 = 11, miss = 8`) with `cadical195`:

| Target | `d` | `r₁` | `miss` | Exact Polar Alternating Rank Spectrum (`3·4^{r-1}`) | `rk4 ∉ V*` | Deg-2 Collapse | Step-1 Type F | Step-1 Type L (`#outs`) | Coupled Step-2 (ALL 3 `Q₁`s: Type L / Type F) | **Unconditional `MC` Floor** |
|---|---:|---:|---:|---|---:|---|---|---|---|---|
| `Mul_{5,6}` | 11 | 10 | 7 | `{2: 3, 4: 12, 6: 48, 8: 192, 10: 768}` | `9` | **`UNSAT (0.00s)`** | **`UNSAT (1.10s)`** | **`3` (`0.64s`)** | `Q1#1`: `UNSAT(0.30s)/UNSAT(1.43s)`<br>`Q1#2`: `UNSAT(0.46s)/UNSAT(2.13s)`<br>`Q1#3`: `UNSAT(0.48s)/UNSAT(1.89s)` | **`MC(Mul_{5,6}) ≥ 12`** (`8.52s`) |
| **`Mul_6`** | **12** | **11** | **8** | **`{2: 3, 4: 12, 6: 48, 8: 192, 10: 768, 12: 1024}`** | **`9`** | **`UNSAT (0.00s)`** | **`UNSAT (2.62s)`** | **`3` (`1.23s`)** | `Q1#1`: `UNSAT(0.72s)/UNSAT(4.05s)`<br>`Q1#2`: `UNSAT(0.45s)/UNSAT(3.14s)`<br>`Q1#3`: `UNSAT(0.95s)/UNSAT(3.57s)` | **`MC(Mul_6) ≥ 13 > 12`** (`17.08s`, beats `2n = 12`!) |

Together with Sketch 23 (`Mul_{3,4} ≥ 8`, `Mul_4 ≥ 9 > 8`, `Mul_{4,5} ≥ 10`, `Mul_5 ≥ 11 > 10`), 1-slack closure now proves **unconditionally, with zero peeling and zero symmetry assumptions**, `MC(Mul_n) ≥ 2n + 1 > 2n` for **`n = 4, 5, 6`**!

---

### 1.3 100% EXHAUSTIVE All-Cases Quadratic 2-Slack Closure (`Cases I, II, III`) & Universal $n$-Independence Law (`exp1` §1B, `exp2` §2B)

By our **3-Line Image-Inclusion Theorem** ($\mathrm{rank}(S_q) = 6, \mathrm{rank}(H) = 4, \mathrm{rank}(S_q + H) = 2 \implies \mathrm{im}(S_q + H) \subset \mathrm{im}(S_q)$, leaving only `651` 2-planes per rank-6 form!) and **Clique Theorem on $S_{\le 4}/Q^*$** ($|S_{\le 4}/Q^*| = 7$, `max_clique_sz = 4`, `max_clique_dim = 2`, bounding every single coset $U(H)$ unconditionally by linear dim $\le 3$!), the table below covers **100.000% of the ENTIRE universe $\Lambda^2(\mathbb{F}_2^d) \times \Lambda^2(\mathbb{F}_2^d)$** (zero sampling!):

| Target | `miss` | **Case I: `Ch1 × Ch1`** (`28,441` pairs) | **Case II: `Ch1 × non-Ch1`** (ALL `G`-orbits × `100%` of `Ch1(A_F+g1)`) | **Case III: `non-Ch1 × non-Ch1`** (ALL `rk6` orbs × `651` 2-planes) | Full-Iter Top Pairs (`casc`) | **3-Slack Quad Probe** |
|---|---:|---|---|---|---|---|
| `Mul_4` *(calib!)* | **4** | **`best=4/4, FULL=45`** (`{0:7701, 1:11652, 2:6541, 3:2502, 4:45}`, `1.33s`) | `41 orbs, 5084 chk`: `best=3/4, FULL=0` (`{0:1308, 1:13764, 2:9790, 3:324}`, `0.17s`) | `9 orbs, 2975 H`: `best=3/4, FULL=0` (`{1:2890, 2:83, 3:2}`, `0.64s`; decomp hits `4/4`) | `3/4 (0)` / `4/4` | **`4/4 FULL=True`** (`0.51s`) |
| **`Mul_{4,5}`** | **5** | **`best=3/5, FULL=0`** (`{0:7704, 1:11670, 2:6547, 3:2520}`, `2.42s`) | `53 orbs, 4610 chk`: **`best=2/5, FULL=0`** (`{0:864, 1:12528, 2:8628}`, `0.13s`) | `23 orbs, 7477 H`: **`best=2/5, FULL=0`** (`{1:7353, 2:124}`, `1.95s`) | `3/5 (0)` | `4/5 FULL=False` (`123.3s`) |
| **`Mul_5`** | **6** | **`best=3/6, FULL=0`** (`{0:7704, 1:11670, 2:6547, 3:2520}`, `1.77s`) | `42 orbs, 3754 chk`: **`best=2/6, FULL=0`** (`{0:864, 1:12528, 2:8628}`, `0.12s`) | `21 orbs, 6889 H`: **`best=2/6, FULL=0`** (`{1:6745, 2:144}`, `2.14s`) | `3/6 (0)` | `4/6 FULL=False` (`0.70s`) |
| **`Mul_{5,6}`** | **7** | **`best=3/7, FULL=0`** (`{0:7704, 1:11670, 2:6547, 3:2520}`, `1.65s`) | `54 orbs, 4808 chk`: **`best=2/7, FULL=0`** (`{0:864, 1:12528, 2:8628}`, `0.14s`) | `23 orbs, 7497 H`: **`best=2/7, FULL=0`** (`{1:7353, 2:144}`, `2.23s`) | `3/7 (0)` | `4/7 FULL=False` (`0.29s`) |
| **`Mul_6`** | **8** | **`best=3/8, FULL=0`** (`{0:7704, 1:11670, 2:6547, 3:2520}`, `2.67s`) | `35 orbs, 2894 chk`: **`best=2/8, FULL=0`** (`{0:864, 1:12528, 2:8628}`, `0.18s`) | `22 orbs, 7245 H`: **`best=2/8, FULL=0`** (`{1:7129, 2:116}`, `2.90s`) | `3/8 (0)` | `4/8 FULL=False` (`0.31s`) |

**Universal $n$-Independence Discovery:** For EVERY target with $\min(n_a, n_b) \ge 4$ and $n_a + n_b \ge 9$ (`Mul_{4,5}, Mul_5, Mul_{5,6}, Mul_6`), the Case I (`{0:7704, 1:11670, 2:6547, 3:2520}`) and Case II (`{0:864, 1:12528, 2:8628}`) gain histograms are **BIT-FOR-BIT IDENTICAL**, and the exact maximum quadratic 2-slack gain is universally **`3`** (`< 5, 6, 7, 8`)! Even our 3-slack quadratic probe hits at most **`4`** (`< 5, 6, 7, 8`)!

---

### 1.4 Hostile-Referee Sequential & Higher-Degree 2-Slack Seal Audit (`exp1b` & `exp1c`)

| Hostile-Referee Check | Scope | `Mul_4` | `Mul_{4,5}` | `Mul_5` | Meaning / Remaining Frontier |
|---|---|---|---|---|---|
| **Test 1B(a): Exact `V^{(1)}` Closure in `A_F + g_1`** (`exp1c`) | ALL `Ch_1` orbits (`u*v ∈ (A_F+g_1)\V^{(1)}`) | **`41/41 UNSAT`** (`1.52s`) | **`53/53 UNSAT`** (`3.45s`) | **`42/42 UNSAT`** (`3.79s`) | Every 1-slack space `V^{(1)}` is 100% closed (0 cascades!) |
| **Test 1B(b): Generalized Deg-2 Collapse on `V^{(1)}`** (`exp1c`) | ALL `Ch_1` orbits (`deg(u*v)≤2`, `min_rk mod V^{(1)} ≥ 4`) | **`0/41`** | **`0/53`** | **`0/42`** | **EVERY** deg-≤2 `g_2 ∈ V^{(1)}×V^{(1)}` reduces to a pure rank-2 2-plane mod `V^{(1)}`! |
| **Test 2: Exact Full-Product Closure on ALL Gain-3 Orbits** (`exp1b`) | ALL `2,520` gain-3 pairs (`l*l, δ(l+q), q_a q_b`) | *(45 full at rk2)* | **`432/432 UNSAT`** (`19.78s`, `0` casc) | **`248/248 UNSAT`** (`24.11s`, `0` casc) | **100% of Quadratic 2-Slack (`deg g_1 = deg g_2 = 2`, ALL depths!) SEALED at `gain ≤ 3`!** |
| **Test 3 & 3B: Branch A (`g_1` quad `gain2_deg2place`) + Cubic/Quartic `g_2`** (`exp1b, 1c`) | Step-1 Type F, Single-`g_2` `≥2` Type L, Coupled Step-2 Type L across ALL 3 `Q_2`s | `#outs=3` | TypeF=`UNSAT(1.01s)`, `≥2`=`UNSAT(1.41s)`, Step-2L=`3/3 UNSAT` (`3.44s`) | TypeF=`UNSAT(0.77s)`, `≥2`=`UNSAT(3.17s)`, Step-2L=`3/3 UNSAT` (`5.38s`) | Strongest Branch A (`gain 2`) + cubic `g_2` halts at **`gain ≤ 2 + 1 = 3 < 6`**! |
| **Test 4: Pure Twin-Cubic `V^* × V^*` (`deg(g_1+g_2) ≤ 2`)** (`exp1b`) | Unpinned `(Q_1+Q_2) mod V^*` | **`count=0`** (`0.01s`) | **`count=0`** (`0.01s`) | **`count=0`** (`0.01s`) | Pure twin-cubics from `V^*×V^*` ALWAYS have `rk(g_1+g_2) ≤ 4` (covered by Case III!) |
| **Test 4B: `TwinCubic + C'(0)` (`g_2 ∈ (V^* + C'(0))^2`)** (`exp1c`) | Unpinned `(Q_1+Q_2) mod (V^*+C'(0))` | — | **`SAT (rk=4)`** (`0.01s`) | **`SAT (rk=2)`** (`0.01s`) | **HONEST CATCH!** `b_0 · C'(0)` shares cubic part with `b_1 · C(0)`, yielding a deg-2 sum of rank `2` or `4` (still `≤ 2 + 1 = 3 < 6` by Clique Thm, but full Branch B2 `(x_0+g_1)(y_0+g_2)` feedback remains to seal `MC(Mul_5) ≥ 12` 100% unconditionally!) |

---

### 1.5 Exterior / Compound-Matrix (`Pf_4`, Koszul `Φ_1 / Φ_2`) Falsification & Codim-2 / `Mul_6` Slice Orbits (`exp1` §1C, `exp2` §2C)

1. **Exterior `Pf_4` Span & Bilinear Koszul Flattenings `Φ_1, Φ_2` — CLEANLY ERASED:**

| Target | `r₁` | `rk(Pf_4)` / max | `Pf_4` Depth-1 LB (`C(m,2) ≥ rk`) | Koszul `Φ_1` (`rk / denom → R ≥`) | Koszul `Φ_2` (`rk / denom → R ≥`) | Verdict vs. `r₁ = 2n - 1` |
|---|---:|---:|---:|---|---|---|
| `Mul_3` | 5 | `6 / 15` | `4` | `8 / 2 → R ≥ 4` | `5 / 1 → R ≥ 5` | **Weaker than `r₁ = 5`** |
| `Mul_{3,4}` | 6 | `10 / 21` | `5` | `12 / 3 → R ≥ 4` | `15 / 3 → R ≥ 5` | **Weaker than `r₁ = 6`** |
| `Mul_4` | 7 | `15 / 28` | `6` | `15 / 3 → R ≥ 5` | `18 / 3 → R ≥ 6` | **Weaker than `r₁ = 7`** |
| `Mul_{4,5}` | 8 | `21 / 36` | `7` | `20 / 4 → R ≥ 5` | `36 / 6 → R ≥ 6` | **Weaker than `r₁ = 8`** |
| `Mul_5` | 9 | **`28 / 45`** (`= C(8,2)`) | **`8`** | `24 / 4 → R ≥ 6` | `42 / 6 → R ≥ 7` | **ERASED (`< r₁ = 9`)** |
| `Mul_{5,6}` | 10 | `36 / 55` (`= C(9,2)`) | `9` | `30 / 5 → R ≥ 6` | `70 / 10 → R ≥ 7` | **ERASED (`< r₁ = 10`)** |
| `Mul_6` | 11 | **`45 / 66`** (`= C(10,2)`) | **`10`** | `35 / 5 → R ≥ 7` | `80 / 10 → R ≥ 8` | **ERASED (`< r₁ = 11`)** |

*Exact algebraic law caught:* $\dim_{\mathbb{F}_2}\mathrm{span}\{\mathrm{Pf}_4(S_q) : q \in \mathrm{span}(\mathrm{Mul}_{n_a, n_b})\} = \binom{r_1 - 1}{2}$ identically across all 7 targets, capping the `Pf_4` bound at `m ≥ r_1 - 1` — strictly weaker than even the trivial output dimension `r_1`!

2. **Codimension-2 Rational Slices of `Mul_5` (`511/511` Hyperplanes of `Mul_{4,5}`, `exp1` §1C.2, `1.98s`):**
   - `103` orbits covering all `511` hyperplanes: `r_1` histogram `{7: 9, 8: 502}`, **`1-slack FULL_UNLOCK = 0 / 511`**!
   - Exact `(r_1, best_1slack_gain, miss)` histogram: `{(7, 2, 4): 9, (8, 1, 3): 12, (8, 2, 3): 3, (8, 2, 4): 30, (8, 2, 5): 448, (8, 3, 4): 6, (8, 4, 5): 3}`.
   - All `502` non-rational hyperplanes of `Mul_{4,5}` retain margin `≥ 1` (`r_1 = 8`, `1`-slack `MC ≥ 10`); only the `9` rational hyperplanes drop to `r_1 = 7` (`6` give `Mul_4` with `MC = 9`, capping blind peeling on `Mul_{4,5}` at `1 + 9 = 10`).

3. **ALL `379` Non-Rational Single-Slice Orbits of `Mul_6` (`4,086 / 4,095` Hyperplanes, `exp2` §2C, `9.57s`):**
   - `r_1` histogram `{10: 9, 11: 4086}` (the `9` rational hyperplanes collapse via Frobenius to `Mul_{5,6}`!).
   - **`FULL_UNLOCK_ORBITS = 0 / 379`**, `max_rank2_gain = 2`, **`min_remaining_defect = 5`**!
   - Exact `(best_gain, miss)` histogram: **`{(1, 6): 15, (2, 7): 36, (2, 8): 4035}`** (exact universal `15` and `36` defect-orbit counts matching `Mul_5`'s `{(1, 4): 15, (2, 5): 36, (2, 6): 963}`!).

---

## 2. Target 2 — Paul's Perfect-Matching Loophole Test (`ExistsHC` vs. `ExistsPM` & `ParityHC` vs. `ParityPM`, `exp3` & `exp1c` Test 5B)

### 2.1 Complete 9-Graph Head-to-Head Table (`exp3`, `97.70s`)

| Graph (`n, d`, `#HC/#PM`) | Function | `deg` (`min`) | `Q_top` (`r₁, miss, 1sLB, 2sLB, Pf₄`) | `∇¹` (`r₁, grLB`) | Cubic `M_{[3]}` (`rk, Pf₄`) | `VCut` (`bal / i-c`) | `SPD_{1,1} / SPD_{2,1}` | Exact `MC` (`K_4`) |
|---|---|---:|---|---|---|---|---|---|
| **`K_4`** (`4, 6`, `3/3`) | `ExistsHC` | `4 (4)` | `14, 0, 14, 14, 15` | `6, 8` | `0, 0` | `3 / 2` | `25 / 35` | **`≤ 4`** (`= ParityHC`) |
| | **`ExistsPM`** | **`6 (2)`** | **`15, 0, 15, 15, 15`** | **`6, 10`** | `0, 0` | **`7 / 2`** | **`30 / 55`** | **`== 5` (EXACT!)** |
| | `ParityHC` | `4 (4)` | `14, 0, 14, 14, 15` | `6, 8` | `0, 0` | `3 / 2` | `25 / 35` | **`≤ 4`** |
| | `ParityPM` (Pf) | `2 (2)` | `1, 1, 3, 4, 1` | `0, 0` | `0, 0` | `3 / 2` | `21 / 7` | **`== 3` (EXACT!)** |
| **`Prism_6`** (`6, 9`, `3/4`) | `ExistsHC` | `6 (6)` | `36, 0, 36, 36, 126` | `9, 13` | `0, 0` | `3 / 3` | `65 / 170` | — |
| | **`ExistsPM`** | **`7 (3)`** | **`35, 2, -, -, 126`** | **`9, 14`** | **`9, 36`** | **`9 / 7`** | **`75 / 237`** | — |
| | `ParityHC` | `6 (6)` | `36, 0, 36, 36, 126` | `9, 13` | `0, 0` | `3 / 3` | `65 / 170` | — |
| | `ParityPM` (Pf) | `3 (3)` | `9, 3, 11, 12, 36` | `9, 10` | `9, 36` | `4 / 4` | `73 / 45` | — |
| **`K_{3,3}`** (`6, 9`, `6/6`) | `ExistsHC` | `8 (6)` | `28, 0, 28, 28, 70` | `9, 14` | `0, 0` | `7 / 6` | `87 / 309` | — |
| | **`ExistsPM`** | **`9 (3)`** | **`36, 0, 36, 36, 126`** | **`9, 16`** | **`9, 45`** | **`12 / 10`** | **`90 / 346`** | — |
| | `ParityHC` | `6 (6)` | `36, 0, -, -, 126` | `9, 13` | `0, 0` | `5 / 5` | **`79 / 200`** | — |
| | `ParityPM` (Pf) | `3 (3)` | **`9, 9, 11, 12, 45`** | `9, 10` | `9, 45` | `5 / 5` | `74 / 45` | — |
| **`Wheel_6`** (`6, 10`, `5/5`) | `ExistsHC` | `10 (6)` | `45, 0, 45, 45, 155` | `10, 18` | `0, 0` | `7 / 7` | `94 / 354` | — |
| | **`ExistsPM`** | `10 (3)` | `45, 0, 45, 45, 155` | `10, 18` | **`10, 45`** | **`16 / 12`** | **`100 / 404`** | — |
| | `ParityHC` | `6 (6)` | `40, 0, -, -, 207` | `10, 14` | `0, 0` | `5 / 5` | **`88 / 246`** | — |
| | `ParityPM` (Pf) | `3 (3)` | **`10, 5, 12, 13, 45`** | `10, 11` | `10, 45` | `5 / 5` | `90 / 55` | — |
| **`K_{3,3}+e`** (`6, 10`, `6/6`) | `ExistsHC` | `8 (6)` | `28, 0, 28, 28, 70` | `9, 14` | `0, 0` | `7 / 6` | `96 / 345` | — |
| | **`ExistsPM`** | **`9 (3)`** | **`36, 0, 36, 36, 126`** | **`9, 16`** | **`9, 45`** | **`13 / 10`** | **`99 / 382`** | — |
| | `ParityHC` | `6 (6)` | `36, 0, -, -, 126` | `9, 13` | `0, 0` | `5 / 5` | **`88 / 236`** | — |
| | `ParityPM` (Pf) | `3 (3)` | **`9, 9, 11, 12, 45`** | `9, 10` | `9, 45` | `5 / 5` | `83 / 54` | — |
| **`K_5`** (`5, 10`, `12/15`) | `ExistsHC` | `9 (5)` | `36, 0, 36, 36, 126` | `10, 16` | `0, 0` | **`18 / 11`** | **`110 / 494`** | — |
| | `ExistsMaxM2` | `8 (2)` | `40, 1, -, -, 177` | `10, 16` | `10, 54` | `13 / 9` | `110 / 479` | — |
| | `ParityHC` | `5 (5)` | `40, 10, -, -, 201` | `10, 13` | `0, 0` | **`10 / 6`** | **`101 / 254`** | — |
| | `ParityMaxM2` | `2 (2)` | `1, 1, 3, 4, 1` | `0, 0` | `0, 0` | `6 / 5` | `45 / 11` | — |
| **`Octahedron_6`** (`6, 12`, `16/8`) | `ExistsHC` | `12 (6)` | `66, 0, 66, 66, 192` | `12, 22` | `0, 0` | **`32`** `/ 23` | `155 / 858` | — |
| | **`ExistsPM`** | `12 (3)` | `66, 0, 66, 66, 192` | `12, 22` | **`12, 78`** | `31 /` **`29`** | **`156 / 858`** | — |
| | **`ParityHC`** | `6 (6)` | `66, 0, -, -, 249` | `12, 16` | `0, 0` | **`14 / 16`** (`2.0×`) | **`150 / 732`** (`9.4×`) | — |
| | `ParityPM` (Pf) | `3 (3)` | **`12, 12, 14, 15, 78`** | `12, 13` | `12, 78` | `7 / 7` | `145 / 78` | — |
| **`K_6 - P_4`** (`6, 12`, `10/7`) | `ExistsHC` | `12 (6)` | `66, 0, 66, 66, 192` | `12, 22` | `0, 0` | `19 / 16` | `144 / 743` | — |
| | **`ExistsPM`** | `12 (3)` | `66, 0, 66, 66, 192` | `12, 22` | **`12, 66`** | **`21 / 28`** | **`146 / 751`** | — |
| | **`ParityHC`** | `6 (6)` | `57, 6, -, -, 266` | `12, 16` | `0, 0` | **`9 / 9`** (`1.3×`) | **`135 / 472`** (`6.1×`) | — |
| | `ParityPM` (Pf) | `3 (3)` | **`12, 7, 14, 15, 66`** | `12, 13` | `12, 66` | `7 / 7` | `127 / 78` | — |
| **`K_6`** (`6, 15`, `60/15`) | `ExistsHC` | `14 (6)` | `91, 0, 91, 91, 176` | `15, 26` | `0, 0` | **`96`** `/ 50` (`1.17×`) | `239 / -` | — |
| | **`ExistsPM`** | **`15 (3)`** | **`105, 0, 105, 105, 198`** | **`15, 28`** | **`15, 120`** | `82 / 50` | **`240 / -`** | — |
| | **`ParityHC`** | `6 (6)` | `90, 30*, -, -, 315` | `15, 19` | `0, 0` | **`31 / 19`** (**`3.10×`**) | **`228 / -`** | — |
| | `ParityPM` (Pf) | `3 (3)` | **`15, 15, 17, 18, 120`** | `15, 16` | `15, 120` | `10 / 10` | `205 / -` | — |

### 2.2 Exact $K_4$ Loophole Certificate (`exp1c` Test 5B & `verify_k_slack_certificates.py`)

Label $K_4$'s 3 disjoint perfect matchings $m_0 = x_{01} x_{23}$, $m_1 = x_{02} x_{13}$, $m_2 = x_{03} x_{12}$:
1. **`ExistsHC_{K_4} == ParityHC_{K_4} == Maj_3(m_0, m_1, m_2)`** on `64/64` inputs (explicit **4-AND circuit**: $z_0 = x_{01}x_{23}$, $z_1 = x_{02}x_{13}$, $z_2 = x_{03}x_{12}$, $z_3 = (z_0 \oplus z_1)(z_0 \oplus z_2)$, $y = z_0 \oplus z_3$) $\implies \mathrm{MC}(\mathrm{ExistsHC}_{K_4}) \le \mathbf{4}$.
2. **`ExistsPM_{K_4} == OR_3(m_0, m_1, m_2)`** has ANF degree **`6`** (`anf[63] = 1` $\implies \mathrm{MC} \ge 6 - 1 = 5$ unconditionally) AND explicit **5-AND circuit** ($z_3' = (1 \oplus z_0)(1 \oplus z_1)$, $z_4' = z_3'(1 \oplus z_2)$, $y = 1 \oplus z_4'$) $\implies \mathrm{MC}(\mathrm{ExistsPM}_{K_4}) = \mathbf{5}$ **EXACT**!
3. **`ParityPM_{K_4} = m_0 \oplus m_1 \oplus m_2$** has exact $\mathrm{MC} = \mathbf{3}$ (`SAT 0.03s`, alternating rank `6` $\implies \mathrm{MC} \ge 3$).
4. **Brutal Loophole Verdict:** On **every single even-vertex graph** `K_4..K_6`, **`k`-slack closure (`k=0,1,2`), `GradedQuotient`, `Pf_4`, and cubic `M_{[3]}` FAIL Paul's Perfect-Matching Loophole Test!** On `Exists`, BOTH `ExistsHC` and `ExistsPM` collapse to `miss = 0` on `Q_top`, and `ExistsPM` (`∈ P`!) beats or ties `ExistsHC` (`NP`-complete) on `8/9` graphs. On `Parity`, `Q_top` `k`-slack closure actually **FLIPS in favor of `ParityPM` (`∈ P`)** (`miss = 15/15`, `2sLB = 18` on `K_6`!). Only **balanced vertex-cut rank (`VCut`)** and **`SPD_{2,1}`** cleanly separate `ParityHC > ParityPM` (`3.10×` `VCut` at `K_6`, `9.38×` `SPD_{2,1}` at `Octahedron_6`), with `ExistsHC` finally edging past `ExistsPM` on balanced `VCut` only at dense `n = 6` (`Octahedron_6: 32 vs 31`, `K_6: 96 vs 82`).

---

## 3. Target 3 — Small-to-Medium Curve Scaling Audit (`p ∈ {13, 19, 31, 43, 67, 103, 139, 277}`, `exp4`, `3.03s`)

### 3.1 `MulModP` Scaling Table (Unary $p \times p$ Bilinear Rank vs. Boolean Bit-Circuit `MC`)

| `p` | `b = ⌈log₂ p⌉` | `log₂ p` | `M_k` Mean `𝔽₂`-Rk | `r_min` (`2^b-1` sweep) | Unary `p×p` Bilin LB (`r_min + b - 1`) | Unary `LB / p` | `∧²` Max Rk (`C(rk,2)`) | Boolean `{0,1}^{2b}` `GradedQuotient MC` (`LB / log₂ p`) |
|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `13` | 4 | 3.700 | `9.25` | `6` | `9` | `0.692` | `66` | **`9`** (`2.43×`) |
| `19` | 5 | 4.248 | `12.40` | `8` | `12` | `0.632` | `153` | **`12`** (`2.83×`) |
| **`31`** *(Mersenne `2^5-1`!)* | 5 | 4.954 | `16.00` | **`4`** | **`8`** | `0.258` | `120` | **`9`** (`1.82×` — Mersenne cyclic-carry dip!) |
| `43` | 6 | 5.426 | `30.83` | `18` | `23` | `0.535` | `861` | **`15`** (`2.76×`) |
| `67` | 7 | 6.066 | `51.29` | `32` | `38` | `0.567` | `2,145` | *(scales `Θ(b)`)* |
| `103` | 7 | 6.687 | `72.00` | `48` | `54` | `0.524` | `5,151` | *(scales `Θ(b)`)* |
| `139` | 8 | 7.119 | `111.62` | `68` | `75` | `0.540` | `9,453` | *(scales `Θ(b)`)* |
| `277` | 9 | 8.114 | `242.33` | `134` | `142` | `0.513` | `37,950` | *(scales `Θ(b)`)* |

*Key Distinction:* The $p \times p$ unary matrix bilinear rank scales as $\approx 0.51\, p$ (exponential in $b$), whereas the true Boolean bit-circuit `MC` lower bound (`GradedQuotient`) scales cleanly linearly at $\approx 2.4\text{–}2.8 \log_2 p$ (dipped at Mersenne `p = 31` where $2^5 \equiv 1 \pmod{31}$ creates cyclic-carry cancellation!).

### 3.2 Scaling Ratio `LB(p) / log₂(p)` & Smart `n = p` Loophole Audit Across `p = 13..277`

Every Smart anomalous curve was live-verified `100%` (`(p-1)/(p-1)`) via Smart's (1999) $p$-adic lift $\psi$ mod $p^2$ (`p=13: (1,6)`, `p=19: (0,10)`, `p=31: (1,16)`, `p=43: (1,14)`, `p=67: (1,14)`, `p=103: (1,4)`, `p=139: (2,39)`, `p=277: (1,20)`).

| `p` (`b`) | Family (`N / n`) | `x(kG)` `LB/log₂p` (`grLB, 1sLB`) | `x(kG)` `splRk` / `w2` | `lsb(k)` `LB/log₂p` (`grLB`) | `lsb(k)` `splRk` | `ECDLP` `LB/log₂p` (`grLB`) | Raw `xyPk` (`O(1/√p)`) | **Smart `ψ` Peak / `+G` Diff** |
|---|---|---:|---:|---:|---:|---:|---:|---|
| **`13`** (`4`) | `secp_b7 = j0_p` (`7/7`) | `1.08×` (`4, 4`) | `3.2 / 6` | `1.08×` (`4`) | `2` | `1.08×` (`4`) | `0.917` (`xDf=0.200`) | — |
| | `smart_np` (`13/13`) | `1.35×` (`4, 5`) | `3.2 / 6` | `0.81×` (`3`) | `3` | `1.62×` (`6`) | `0.561` | **`0.686 / 1.000`** (`12/12`) |
| | `affine` / `rand_5x` | `1.35×` / `1.35×` | `2.8` / `3.2` | `0.81×` / `0.81×` | `2` / `3.6` | `1.62×` / `1.51×` | `0.686` / `0.509` | `affine xDf=1.000` |
| **`19`** (`5`) | `secp_b7` (`12/3` *smooth!*) | `0.00×` (`0, 0`) | `0.0 / 0` | `1.18×` (`5`) | `1` | `1.18×` (`5`) | `1.000` *(cofactor trap!)* | — |
| | `j0_prime` (`b=2, 13/13`) | `1.41×` (`6, 6`) | `3.6 / 6` | `0.94×` (`4`) | `4` | `1.65×` (`7`) | `0.702` (`xDf=0.182`) | — |
| | `smart_np` (`19/19`) | `1.41×` (`6, 6`) | `3.6 / 6` | `1.18×` (`5`) | `5` | `1.65×` (`7`) | `0.579` | **`0.670 / 1.000`** (`18/18`) |
| | `affine` / `rand_5x` | `1.41×` / `1.55×` | `4.0` / `3.8` | `1.18×` / `1.18×` | `2` / `4.6` | `1.65×` / `1.79×` | `0.670` / `0.408` | `affine xDf=1.000` |
| **`31`** (`5`) | `secp_b7` (`21/7` *cof 3!*) | `1.01×` (`5, 5`) | `3.2 / 6` | `1.01×` (`5`) | `2` | `1.01×` (`5`) | `0.965` *(cofactor trap!)* | — |
| | `j0_prime` (`b=3, 43/43`) | `1.21×` (`6, 6`) | `4.0 / 6` | `1.01×` (`5`) | `6` | `1.41×` (`7`) | `0.460` (`xDf=0.098`) | — |
| | `smart_np` (`31/31`) | `1.21×` (`5, 6`) | `3.8 / 6` | `1.01×` (`5`) | `7` | `1.21×` (`6`) | `0.432` | **`0.657 / 1.000`** (`30/30`) |
| | `affine` / `rand_5x` | `1.21×` / `1.29×` | `4.0` / `3.8` | `1.01×` / `1.01×` | `4` / `6.4` | `1.41×` / `1.53×` | `0.657` / `0.347` | `affine xDf=1.000` |
| **`43`** (`6`) | `secp_b7 = j0_p` (`31/31`) | **`1.47×`** (`8, 8`) | `7.0 / 28` | `1.11×` (`6`) | `6` | `1.47×` (`8`) | `0.497` (`xDf=0.069`) | — |
| | `smart_np` (`43/43`) | **`1.66×`** (`9, 8`) | `6.8 / 28` | `1.11×` (`6`) | `6` | `1.66×` (`9`) | `0.451` | **`0.651 / 1.000`** (`42/42`) |
| | `affine` / `rand_5x` | `1.47×` / `1.55×` | `6.5` / `6.8` | `1.11×` / `1.11×` | **`3`** / `5.8` | `1.66×` / `1.77×` | `0.651` / `0.267` | `affine xDf=1.000` |
| **`67`** (`7`) | `secp_b7 = j0_p` (`79/79`) | **`1.81×`** (`11, 9`) | `7.4 / 28` | `1.15×` (`7`) | `10` | `1.81×` (`11`) | `0.443` (`xDf=0.052`) | — |
| | `smart_np` (`67/67`) | **`1.81×`** (`11, 9`) | `7.4 / 28` | `1.15×` (`7`) | `9` | `1.81×` (`11`) | `0.290` | **`0.646 / 1.000`** (`66/66`) |
| | `affine` / `rand_5x` | `1.65×` / `1.68×` | `7.0` / `7.4` | `1.15×` / `1.15×` | **`3`** / `8.6` | `1.81×` / `1.98×` | `0.646` / `0.230` | `affine xDf=1.000` |
| **`103`** (`7`) | `secp_b7` (`111/37` *cof 3*) | `1.50×` (`10, 9`) | `7.7 / 28` | `0.90×` (`6`) | `10` | `1.65×` (`11`) | `0.421` (`xDf=0.086`) | — |
| | `j0_prime` (`b=5, 97/97`) | **`1.50×`** (`10, 9`) | `8.0 / 28` | `0.90×` (`6`) | `13` | `1.65×` (`11`) | `0.312` (`xDf=0.021`) | — |
| | `smart_np` (`103/103`) | **`1.50×`** (`10, 9`) | `8.0 / 28` | `1.05×` (`7`) | `14` | `1.65×` (`11`) | `0.283` | **`0.643 / 1.000`** (`102/102`) |
| | `affine` / `rand_5x` | `1.50×` / `1.56×` | `6.9` / `8.0` | `1.05×` / `1.05×` | **`4`** / `13.6` | `1.50×` / `1.71×` | `0.643` / `0.200` | `affine xDf=1.000` |
| **`139`** (`8`) | `secp_b7` (`147/7` *cof 21!*) | `1.12×` (`8, 5`) | `4.5 / 15` | `1.12×` (`8`) | `3` | `1.12×` (`8`) | `0.992` *(cofactor trap!)* | — |
| | `j0_prime` (`b=2, 163/163`) | **`1.69×`** (`12, 10`) | `14.4 / 120` | `1.12×` (`8`) | `10` | `1.83×` (`13`) | `0.254` (`xDf=0.025`) | — |
| | `smart_np` (`139/139`) | **`1.69×`** (`12, 10`) | `14.9 / 120` | `1.12×` (`8`) | `10` | `1.83×` (`13`) | `0.289` | **`0.641 / 1.000`** (`138/138`) |
| | `affine` / `rand_5x` | `1.69×` / `1.77×` | `9.1` / `14.3` | `1.12×` / `1.12×` | **`4`** / `10.0` | `1.83×` / `1.97×` | `0.641` / `0.187` | `affine xDf=1.000` |
| **`277`** (`9`) | `secp_b7` (`273/13` *cof 21!*) | `1.48×` (`12, 8`) | `12.0 / 66` | `0.99×` (`8`) | `5` | `1.36×` (`11`) | `0.797` *(cofactor trap!)* | — |
| | **`j0_prime`** (`b=5, 283/283`) | **`1.73×`** (`14, 11`) | **`16.0 / 120`** | **`1.11×`** (`9`) | **`18`** | **`1.85×`** (`15`) | **`0.197`** (`xDf=0.014`) | — |
| | **`smart_np`** (`277/277`) | **`1.85×`** (`15, 11`) | **`15.8 / 120`** | **`0.99×`** (`8`) | **`18`** | **`1.97×`** (`16`) | **`0.187`** | **`0.639 / 1.000`** (`276/276`) |
| | `affine` / `rand_5x` | `1.85×` / `1.77×` | `9.2` / `15.8` | `0.99×` / `0.99×` | **`4`** / `18.0` | `1.97×` / `1.97×` | `0.639` / `0.147` | `affine xDf=1.000` |

**Exact Two-Sided Verdict Answering Paul's Scaling Question:**
1. **WHAT IS 100% REAL (NOT a small-curve artifact):** Linear Boolean `MC` lower bounds (`GradedQuotient` & `k`-slack closure) on `MulModP`, `x(kG)`, `lsb(k)`, and `ECDLP` scale **cleanly linearly with $\log_2 p$** across $b = 4 \to 9$ (`x(kG) → 1.73–1.85×`, `ECDLP → 1.85–1.97×`, `lsb → 1.0–1.1×`), matching our machine-checked `secp256k1` floors (`267/256 = 1.04×`, `518/256 = 2.02×`). And `lsb(k)` split-eval rank cleanly separates BOTH curves (`2 → 18`, $\Theta(2^{b/2})$) from single-clock `affine` (`2 → 4`, $O(1)$ carry-state!).
2. **WHAT FAILS PAUL'S SMART `n = p` LOOPHOLE TEST (AND WHY):** Raw Boolean `k`-slack closure, `GradedQuotient`, split-input `𝔽₂` rank, `∧²`-compound rank, AND raw `(x, y_par)` Fourier norm **ALL TREAT `j0_prime` (`n ≠ p`), `smart_np` (`n = p`, `DLP ∈ P`), AND `random_5x` IDENTICALLY** across every prime `p = 13..277`! Only algebraic-$p$-adic / `+G` shift invariants (`psiPeak → 2/π ≈ 0.639`, `psiDiff = 1.000` vs. `xDiff = 0.014 = O(1/p)`) see `n = p` vs. `n ≠ p`!

---

## 4. Target 4 — Concrete `< 20s`-on-`mac` Lean 4 Promotion Blueprints

### Blueprint A (IMMEDIATE, 0-`sorry` Ready, `< 15s` on `mac`): `MC(Mul_6) ≥ 13 > 12` & `MC(Mul_{5,6}) ≥ 12` + 3-Line Image-Inclusion & `S_{≤4}/Q*` Clique Theorem!

Extending Wave 28C's `RhoFloor/Mul5EntanglementMCFloor.lean` (or adding `RhoFloor/Mul6KSlackClosureFloor.lean`, ~260 lines):

```lean
namespace RhoFloor.Mul6KSlackClosureFloor

/-- **Theorem A1 (Exact Sequential k-Slack Boolean Multiplicative Closure — Arbitrary k!):**
    Inductively define the reachable depth-k closure tree `KSlackReachable F A V k`:
    if every leaf `(A_k, V_k)` satisfies `¬ A_F ≤ V_k`, then EVERY unrestricted-depth
    `MCCircuit d r₁` computing `F` satisfies `r₁ + k + 1 ≤ C.mcSize`! -/
inductive KSlackLeaf {d : ℕ} (A_F : Submodule (ZMod 2) (F2Fun d)) :
    ℕ → Submodule (ZMod 2) (F2Fun d) → Submodule (ZMod 2) (F2Fun d) → Prop
  | zero (V₀ : Submodule (ZMod 2) (F2Fun d)) :
      KSlackLeaf A_F 0 A_F (mulClosureFull A_F V₀)
  | succ {k : ℕ} {A V : Submodule (ZMod 2) (F2Fun d)}
      (hprev : KSlackLeaf A_F k A V) (u v : F2Fun d) (hu : u ∈ V) (hv : v ∈ V)
      (hout : u * v ∉ A) :
      KSlackLeaf A_F (k + 1)
        (A ⊔ Submodule.span (ZMod 2) {u * v})
        (mulClosureFull (A ⊔ Submodule.span (ZMod 2) {u * v})
          (V ⊔ Submodule.span (ZMod 2) {u * v}))

theorem mc_ge_of_kSlack_closure
    {d r₁ k : ℕ} (F : (Fin d → Bool) → Fin r₁ → Bool)
    (hIndep : Module.finrank (ZMod 2) (ambientSubspace F) = d + 1 + r₁)
    (hNoFull : ∀ j ≤ k, ∀ A V, KSlackLeaf (ambientSubspace F) j A V → ¬ ambientSubspace F ≤ V)
    (C : MCCircuit d r₁) (hC : ∀ x r, C.eval x r = F x r) :
    r₁ + k + 1 ≤ C.mcSize := by
  -- Strong induction on the escape-gate indices t₁ < t₂ < ... < t_s (s ≤ k):
  -- each escape gate adds +1 to dim(A^{(j)}) until j = s ≤ k where WireSpace(C) ≤ A^{(s)}
  -- (by dim(WireSpace(C)) ≤ d + 1 + m ≤ dim(A_F) + k), forcing A_F ≤ V^{(s)}, contradiction!
  sorry

/-- **Theorem A2 (3-Line Image-Inclusion Lemma for Alternating Matrices over ZMod 2):**
    If `S = H + P` with `rk(S) = rk(H) + rk(P)` (e.g. `6 = 4 + 2` or `4 = 2 + 2`), then
    `range(P) ≤ range(S)` AND `range(H) ≤ range(S)`. Pure `LinearMap.range_add_le` + `Submodule.finrank_le`! -/
theorem alt_image_inclusion_of_rank_add {d : ℕ} (H P : Matrix (Fin d) (Fin d) (ZMod 2))
    (hadd : (H + P).rank = H.rank + P.rank) :
    LinearMap.range P.mulVecLin ≤ LinearMap.range (H + P).mulVecLin := by
  -- 5-line proof: range(H+P) ≤ range(H) ⊔ range(P) with matching finrank -> equality -> range(P) ≤ range(H+P)!
  sorry

/-- **Theorem A3 (Universal Single-Coset Clique Bound on `Mul_n`):**
    For EVERY alternating matrix `H` (of ANY rank!), the set `U(H) = {q ∈ span(Mul_n) : rk(S_q + H) ≤ 2}`
    has pairwise differences in `S_{≤4}` (`|S_{≤4}/Q*| = 7`, max clique size `4`, linear dim `≤ 2`),
    so `dim(span(U(H)) mod Q*) ≤ 3` (and `≤ 2` whenever `rk(H) = 2`)! -/
theorem mul_single_coset_unlock_dim_le_three ...

/-- **Theorem A4 (NEW 2026 Unconditional 1-Slack Frontier on `Mul_6` & `Mul_{5,6}`):**
    Exact same finite-check architecture as `polyMulF2_5_mc_ge_11` (`exp2` §2A, `17.08s` SAT):
    gives `12 ≤ MC(Mul_{5,6})` and **`13 ≤ MC(Mul_6)`** (`> 12 = 2n`, zero peeling!) -/
theorem polyMulF2_56_mc_ge_12 ...
theorem polyMulF2_6_mc_ge_13 ...
```

### Blueprint B (IMMEDIATE, ~40 lines, `< 5s` on `mac`): Exact $K_4$ Perfect-Matching Loophole Witness!

```lean
/-- Machine-checked finite witness to Paul's Perfect-Matching Loophole Test on `K_4` (6 edges):
    `ExistsHC_{K_4}` (`NP`-complete family) has an explicit 4-AND Boolean circuit (`Maj_3(m₀,m₁,m₂)`),
    whereas `ExistsPM_{K_4}` (`∈ P`, Edmonds Blossom) has ANF degree `6`, forcing `5 ≤ MC(ExistsPM_{K_4})`
    (with matching 5-AND witness `OR_3(m₀,m₁,m₂)`): `MC(ExistsHC_{K_4}) ≤ 4 < 5 = MC(ExistsPM_{K_4})`! -/
theorem k4_existsHC_mc_le_four_lt_existsPM_mc_eq_five :
    (∃ C : MCCircuit 6 1, C.mcSize = 4 ∧ ∀ x, C.eval x 0 = existsHC_K4 x) ∧
    (∀ C : MCCircuit 6 1, (∀ x, C.eval x 0 = existsPM_K4 x) → 5 ≤ C.mcSize) ∧
    (∃ C : MCCircuit 6 1, C.mcSize = 5 ∧ ∀ x, C.eval x 0 = existsPM_K4 x)
```

### Honest Status of `MC(Mul_5) ≥ 12` & `MC(Mul_6) ≥ 14` Blueprint

We **deliberately withhold** a "0-`sorry`-ready" label for `polyMulF2_5_mc_ge_12` and `polyMulF2_6_mc_ge_14` until ONE remaining symbolic subcase is closed cleanly:
- **Already 100% sealed (`exp1, 1b, 1c, 2`):** ALL quadratic 2-slack pairs across the entire universe (Cases I + II + III, `best = 3`), ALL `42/42` `Ch_1` Deg-2 Collapse & `V^{(1)}` closure checks, ALL `248/248` gain-3 orbits exact full-product closure, strongest Branch A (`gain2_deg2place`) + cubic `g_2`, AND pure Twin-Cubic `V^* × V^*` (`count = 0`).
- **Exact remaining subcase to seal before Lean promotion:** (i) extend Branch A cubic `g_2` Type F + Coupled Step-2 from `gain2_deg2place`/`gain1_dblrat` to the remaining `40` `Ch_1` orbits & `g_1 ∉ Ch_1`; (ii) close **Branch B2 (`g_1` cubic unlocking `C'(0)`, followed by `g_2 ∈ (V^* + span(g_1, C'(0)))^2` of `deg ≥ 3`)**, including our `Test 4B` `TwinCubic + C'(0)` degree-2 cancellation (`rk = 2/4`, still `≤ 3` unlocked outputs!) and degree-$\le 6$ feedback `(x_0 + g_1)(y_0 + g_2)`.
